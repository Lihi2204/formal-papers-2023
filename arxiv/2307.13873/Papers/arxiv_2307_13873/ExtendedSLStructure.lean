module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruslan Skuratovskii, "Extended Special
   Linear group $ESL_2(\mathbb{F})$ and square roots in matrix groups $SL_2(\mathbb{F})$,
   $SL_2(\mathbb{Z})$, $ESL_2(\mathbb{F})$, $GL_2(\mathbb{F}_p)$", arXiv:2307.13873,
   https://arxiv.org/abs/2307.13873. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2307_13873/README.md.
-/

public import PaperLib.GroupTheory.Subgroup.TrivialIntersection
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
public import Mathlib.LinearAlgebra.SymplecticGroup
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2307_13873.Defs
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ModularGroup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Structural Properties and Subgroups of `ESL_2`

Formalizes the structural remarks, generators and relations, and subgroup decompositions of
`ESL_2(R)` from Section 2 (Preliminaries and topological applications) of `arXiv:2307.13873`:

1. **Reflection subgroup `C_2 = ⟨diag(-1, 1)⟩`** (Remark 1): TI-subgroup property, coincidence
   of normalizer and centralizer with the diagonal subgroup of `ESL_2(R)`, non-normality and
   trivial normal core, and the counterexample showing `!![0, 1; 1, 0]` does not normalize `C_2`
   when `2 ≠ 0`.
2. **Orthogonal subgroup `O_2(R) ≤ ESL_2(R)`** (Remark 2 and Section 2.1): canonical embedding,
   non-normality over every nontrivial commutative ring, and `O_2(R) ≃* SO_2(R) ⋊ C_2`.
3. **Automorphisms, generators, and relations of `ESL_2(ℤ)`**: contragredient and diagonal
   automorphisms of `SL_2(R)`, generation of `ESL_2(ℤ)` by `s`, `t`, `i`, and all stated
   conjugation and order relations.
4. **Torus foliation subgroup `𝒢 < ESL_2(ℤ)`**: explicit matrix and eigenvector characterizations,
   three-generator presentation, conjugation and order relations, and `𝒢 ≃* ℤ ⋊ (C_2 × C_2)`.
5. **Extended symplectic group `ESp_2(R)`**: coincidence with `ESL_{Fin 1 ⊕ Fin 1}(R)`,
   isomorphisms `Sp_2(R) ≃* SL_2(R)` and `ESp_2(R) ≃* ESL_2(R)`, and `ESp_2(R) ≃* Sp_2(R) ⋊ C_2`.

## Source correspondence

- `main.tex` (`arXiv:2307.13873v1`):
  - Contragredient & diagonal automorphisms (lines 296–299): `contragredientAut`,
    `diagonalConjAut`, `diagonalConjAut_eq_reflectionConjAut`.
  - Remark 1 (lines 301–318): `reflectionSubgroup`, `eslDiagonalSubgroup`,
    `reflectionSubgroup_isTrivialIntersection`, `normalizer_reflectionSubgroup_eq_centralizer`,
    `normalizer_reflectionSubgroup_eq_eslDiagonalSubgroup`, `not_normal_reflectionSubgroup`,
    `normalCore_reflectionSubgroup_eq_bot`, `swapMat_notMem_normalizer_reflectionSubgroup`.
  - Remark 2 (lines 331–333): `orthogonalSubgroupESL`, `orthogonalGroupToESL`,
    `orthogonalGroupToESL_injective`, `not_normal_orthogonalSubgroupESL`.
  - Generators & relations of `ESL_2(ℤ)` (lines 335–363): `esl2Z_s`, `esl2Z_t`, `esl2Z_i`,
    `closure_esl2Z_generators_eq_top`, `esl2Z_i_conj_s`, `esl2Z_i_conj_t`, `esl2Z_t_pow_four`,
    `esl2Z_i_sq`, `esl2Z_t_sq_eq_neg_one`, `esl2Z_t_sq_comm_s`, `orderOf_esl2Z_s`.
  - Torus foliation subgroup `𝒢` (lines 233–253, 377–446): `torusFoliationSubgroup`,
    `torusShift`, `torusParallelRefl`, `torusMeridianRefl`, `torusFoliationSubgroup_ne_top`,
    `torusFoliationSubgroup_eq_closure`, `torusFoliationSubgroupEquivSemidirectProduct`.
  - Orthogonal decomposition (lines 487–493): `orthogonalGroup2EquivSemidirectProduct`.
  - Extended symplectic group (lines 495–522): `extendedSymplecticGroup`,
    `extendedSymplecticGroup_eq_extendedSpecialLinearGroup`, `symplecticGroupFinOneEquivSL2`,
    `extendedSymplecticGroupEquivESL2`, `extendedSymplecticGroupEquivSemidirectProduct`.
-/

public section

namespace Papers.arxiv_2307_13873

open Matrix

/-! ### Private Helpers -/

private theorem neg_one_ne_one {R : Type*} [CommRing R] (h2 : (2 : R) ≠ 0) : (-1 : R) ≠ 1 := by
  intro h; apply h2
  have h0 : (1 : R) + 1 = 0 := by
    calc (1 : R) + 1 = -1 + 1 := congrArg (· + (1 : R)) h.symm
      _ = 0 := neg_add_cancel 1
  rwa [one_add_one_eq_two] at h0

private theorem zmod2_one_ne_one : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by
  intro h; exact (by decide : (1 : ZMod 2) ≠ 0) (congrArg Multiplicative.toAdd h)

private theorem zmod2_cases (c : Multiplicative (ZMod 2)) :
    c = 1 ∨ c = Multiplicative.ofAdd (1 : ZMod 2) := by
  rcases c with c; fin_cases c <;> [exact Or.inl rfl; exact Or.inr rfl]

private theorem zmod2_one_mul_one :
    Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 := by
  rw [← ofAdd_add]; have h : (1 : ZMod 2) + 1 = 0 := by decide
  rw [h, ofAdd_zero]

private theorem esl_ext {n : Type*} [DecidableEq n] [Fintype n] {R : Type*} [CommRing R]
    {a b : extendedSpecialLinearGroup n R}
    (h : ((a : GL n R) : Matrix n n R) = ((b : GL n R) : Matrix n n R)) : a = b :=
  Subtype.ext (Units.ext h)

private theorem esl_mul_coe {n : Type*} [DecidableEq n] [Fintype n] {R : Type*} [CommRing R]
    (a b : extendedSpecialLinearGroup n R) :
    (((a * b : extendedSpecialLinearGroup n R) : GL n R) : Matrix n n R) =
      ((a : GL n R) : Matrix n n R) * ((b : GL n R) : Matrix n n R) := rfl

private theorem esl_one_coe {n : Type*} [DecidableEq n] [Fintype n] {R : Type*} [CommRing R] :
    (((1 : extendedSpecialLinearGroup n R) : GL n R) : Matrix n n R) = 1 := rfl

private def mkESL2 {R : Type*} [CommRing R] (M N : Matrix (Fin 2) (Fin 2) R)
    (hMN : M * N = 1) (hNM : N * M = 1) (hd : M.det = 1 ∨ M.det = -1) :
    extendedSpecialLinearGroup (Fin 2) R :=
  ⟨⟨M, N, hMN, hNM⟩, by
    rw [mem_extendedSpecialLinearGroup_iff, Matrix.GeneralLinearGroup.val_det_apply]; exact hd⟩

private theorem coe_mkESL2_inv {R : Type*} [CommRing R] (M N : Matrix (Fin 2) (Fin 2) R)
    (hMN : M * N = 1) (hNM : N * M = 1) (hd : M.det = 1 ∨ M.det = -1) :
    (((mkESL2 M N hMN hNM hd)⁻¹ : extendedSpecialLinearGroup (Fin 2) R) : GL (Fin 2) R).1 = N := rfl

private def shearMat (R : Type*) [CommRing R] : extendedSpecialLinearGroup (Fin 2) R :=
  mkESL2 !![1, 1; 0, 1] !![1, -1; 0, 1]
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
    (Or.inl (by rw [Matrix.det_fin_two]; simp))

private theorem shearMat_conj_reflectionMat_01 (R : Type*) [CommRing R] :
    (((shearMat R * reflectionMat R * (shearMat R)⁻¹ :
      extendedSpecialLinearGroup (Fin 2) R) : GL (Fin 2) R) :
        Matrix (Fin 2) (Fin 2) R) 0 1 = 2 := by
  rw [esl_mul_coe, esl_mul_coe, coe_reflectionMat]
  have hs : ((shearMat R : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) = !![1, 1; 0, 1] := rfl
  have hsi : ((((shearMat R)⁻¹ : extendedSpecialLinearGroup (Fin 2) R) : GL (Fin 2) R) :
      Matrix (Fin 2) (Fin 2) R) = !![1, -1; 0, 1] := rfl
  rw [hs, hsi]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, reflectionMatrix_00, reflectionMatrix_01,
    reflectionMatrix_10, reflectionMatrix_11]
  ring

private theorem mul_refl_conj_inv {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) :
    reflectionMatrix R * (reflectionMatrix R * M * reflectionMatrix R) *
      reflectionMatrix R = M := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, reflectionMatrix_mul_self, Matrix.mul_one,
    ← Matrix.mul_assoc, reflectionMatrix_mul_self, Matrix.one_mul]

private theorem mul_refl_conj_mul {R : Type*} [CommRing R] (A B : Matrix (Fin 2) (Fin 2) R) :
    reflectionMatrix R * (A * B) * reflectionMatrix R =
      (reflectionMatrix R * A * reflectionMatrix R) *
        (reflectionMatrix R * B * reflectionMatrix R) := by
  calc reflectionMatrix R * (A * B) * reflectionMatrix R
      = reflectionMatrix R * A * ((reflectionMatrix R * reflectionMatrix R) * B) *
          reflectionMatrix R := by
        rw [reflectionMatrix_mul_self, Matrix.one_mul]; simp only [Matrix.mul_assoc]
    _ = (reflectionMatrix R * A * reflectionMatrix R) *
          (reflectionMatrix R * B * reflectionMatrix R) := by simp only [Matrix.mul_assoc]

/-! ### Section 1: Reflection Subgroup `C_2`, TI Property, and Normalizer (Remark 1) -/

section ReflectionSubgroup

variable (R : Type*) [CommRing R]

/-- The cyclic subgroup `C_2 = ⟨diag(-1, 1)⟩` of `ESL_2(R)` generated by `reflectionMat R`. -/
def reflectionSubgroup : Subgroup (extendedSpecialLinearGroup (Fin 2) R) :=
  Subgroup.zpowers (reflectionMat R)

theorem reflectionSubgroup_def :
    reflectionSubgroup R = Subgroup.zpowers (reflectionMat R) := by rfl

/-- The subgroup of diagonal matrices in `ESL_2(R)`. -/
def eslDiagonalSubgroup : Subgroup (extendedSpecialLinearGroup (Fin 2) R) where
  carrier := {g : extendedSpecialLinearGroup (Fin 2) R |
    ((g : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 0 1 = 0 ∧
    ((g : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 0 = 0}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    change (((a : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) *
        ((b : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R)) 0 1 = 0 ∧
      (((a : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) *
        ((b : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R)) 1 0 = 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, ha.1, ha.2, hb.1, hb.2]
  inv_mem' := by
    intro a ha
    have h01 : (((a⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) *
        ((a : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R)) 0 1 = 0 := by rw [Units.inv_mul a.1]; simp
    have h10 : (((a⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) *
        ((a : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R)) 1 0 = 0 := by rw [Units.inv_mul a.1]; simp
    simp only [Matrix.mul_apply, Fin.sum_univ_two, ha.1, ha.2, mul_zero, zero_add, add_zero]
      at h01 h10
    have hdet := det_coe_eq_one_or_neg_one a
    rw [Matrix.det_fin_two, ha.1, ha.2, zero_mul, sub_zero] at hdet
    change (((a⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 0 1 = 0) ∧
      (((a⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 0 = 0)
    constructor
    · have h1 := congrArg (· * ((a : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 0 0) h01
      simp only [zero_mul] at h1
      rcases hdet with hd | hd
      · linear_combination h1 - (((a⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 0 1) * hd
      · linear_combination -h1 + (((a⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 0 1) * hd
    · have h2 := congrArg (· * ((a : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 1) h10
      simp only [zero_mul] at h2
      rcases hdet with hd | hd
      · linear_combination h2 - (((a⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 0) * hd
      · linear_combination -h2 + (((a⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 0) * hd

theorem eslDiagonalSubgroup_def :
    (eslDiagonalSubgroup R : Set (extendedSpecialLinearGroup (Fin 2) R)) =
      {g : extendedSpecialLinearGroup (Fin 2) R |
        ((g : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 0 1 = 0 ∧
        ((g : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 0 = 0} := by rfl

end ReflectionSubgroup

section ReflectionSubgroupIff

variable {R : Type*} [CommRing R]

@[simp]
theorem mem_reflectionSubgroup_iff (g : extendedSpecialLinearGroup (Fin 2) R) :
    g ∈ reflectionSubgroup R ↔ g = 1 ∨ g = reflectionMat R := by
  rw [reflectionSubgroup_def, Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨z, rfl⟩
    rcases Int.even_or_odd z with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · left; rw [← two_mul, _root_.zpow_mul, zpow_two, reflectionMat_mul_self, _root_.one_zpow]
    · right; rw [_root_.zpow_add, _root_.zpow_mul, zpow_two, reflectionMat_mul_self,
        _root_.one_zpow, one_mul, zpow_one]
  · rintro (rfl | rfl)
    · exact ⟨0, zpow_zero _⟩
    · exact ⟨1, zpow_one _⟩

@[simp]
theorem mem_eslDiagonalSubgroup_iff (g : extendedSpecialLinearGroup (Fin 2) R) :
    g ∈ eslDiagonalSubgroup R ↔
      ((g : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 0 1 = 0 ∧
      ((g : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 := by rfl

/-- Over an integral domain with `(2 : R) ≠ 0`, an element of `ESL_2(R)` centralizes
`reflectionSubgroup R` if and only if it is diagonal. -/
theorem mem_centralizer_reflectionSubgroup_iff_mem_eslDiagonalSubgroup
    [IsDomain R] (h2 : (2 : R) ≠ 0) (g : extendedSpecialLinearGroup (Fin 2) R) :
    g ∈ Subgroup.centralizer (reflectionSubgroup R : Set (extendedSpecialLinearGroup (Fin 2) R)) ↔
      g ∈ eslDiagonalSubgroup R := by
  rw [Subgroup.mem_centralizer_iff]
  constructor
  · intro hg
    have hconj : reflectionMat R * g * reflectionMat R = g := by
      rw [hg (reflectionMat R) (by simp), mul_assoc, reflectionMat_mul_self, mul_one]
    have hmat : reflectionMatrix R * ((g : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) *
        reflectionMatrix R = ((g : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) := by
      simpa [esl_mul_coe] using congrArg (fun u : extendedSpecialLinearGroup (Fin 2) R ↦
        ((u : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R)) hconj
    rw [reflectionMatrix_conj] at hmat
    have h01 : -((g : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 0 1 =
        ((g : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 0 1 := by
      simpa using congrFun (congrFun hmat 0) 1
    have h10 : -((g : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 0 =
        ((g : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 0 := by
      simpa using congrFun (congrFun hmat 1) 0
    exact ⟨(mul_eq_zero.mp (by linear_combination -h01 :
        (2 : R) * ((g : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 0 1 = 0)).resolve_left h2,
      (mul_eq_zero.mp (by linear_combination -h10 :
        (2 : R) * ((g : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 0 = 0)).resolve_left h2⟩
  · intro hg x hx
    rw [SetLike.mem_coe, mem_reflectionSubgroup_iff] at hx
    rcases hx with rfl | rfl
    · simp
    · apply esl_ext; rw [esl_mul_coe, esl_mul_coe, coe_reflectionMat]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hg.1, hg.2]

end ReflectionSubgroupIff

section ReflectionSubgroup

variable (R : Type*) [CommRing R]

/-- `C_2 = ⟨reflectionMat R⟩` is a trivial-intersection (TI) subgroup of `ESL_2(R)`
(Remark 1, `main.tex:303-318`). -/
theorem reflectionSubgroup_isTrivialIntersection :
    (reflectionSubgroup R).IsTrivialIntersection := by
  rw [Subgroup.isTrivialIntersection_iff_eq_one_of_notMem_normalizer]
  intro g x hg hx hgx
  rw [mem_reflectionSubgroup_iff] at hx hgx
  rcases hx with rfl | rfl
  · rfl
  · exfalso
    apply hg; rw [Subgroup.mem_normalizer_iff]; intro y
    rcases hgx with h1 | hr
    · have hr1 : reflectionMat R = 1 := by
        simpa [mul_assoc] using congrArg (fun u ↦ g⁻¹ * u * g) h1
      simp only [mem_reflectionSubgroup_iff, hr1, or_self]
      exact ⟨fun h ↦ by simp [h],
        fun hy ↦ by simpa [mul_assoc] using congrArg (fun u ↦ g⁻¹ * u * g) hy⟩
    · simp only [mem_reflectionSubgroup_iff]
      refine ⟨fun h ↦ h.elim (fun h ↦ Or.inl (by simp [h])) (fun h ↦ Or.inr (h ▸ hr)), ?_⟩
      rintro (h1 | h2)
      · exact Or.inl (by simpa [mul_assoc] using congrArg (fun u ↦ g⁻¹ * u * g) h1)
      · exact Or.inr (mul_left_cancel (mul_right_cancel (h2.trans hr.symm)))

/-- The normalizer of `C_2 = ⟨reflectionMat R⟩` in `ESL_2(R)` equals its centralizer. -/
theorem normalizer_reflectionSubgroup_eq_centralizer :
    Subgroup.normalizer (reflectionSubgroup R : Set (extendedSpecialLinearGroup (Fin 2) R)) =
      Subgroup.centralizer (reflectionSubgroup R : Set (extendedSpecialLinearGroup (Fin 2) R)) := by
  apply le_antisymm
  · intro g hg; rw [Subgroup.mem_centralizer_iff]; intro x hx
    rw [SetLike.mem_coe, mem_reflectionSubgroup_iff] at hx
    rcases hx with rfl | rfl
    · simp
    · have hconj : g * reflectionMat R * g⁻¹ ∈ reflectionSubgroup R :=
        (Subgroup.mem_normalizer_iff.mp hg (reflectionMat R)).mp (by simp)
      rw [mem_reflectionSubgroup_iff] at hconj
      rcases hconj with h1 | h2
      · have hr1 : reflectionMat R = 1 := by
          simpa [mul_assoc] using congrArg (fun u ↦ g⁻¹ * u * g) h1
        rw [hr1, mul_one, one_mul]
      · simpa [mul_assoc] using (congrArg (· * g) h2).symm
  · intro g hg; rw [Subgroup.mem_normalizer_iff]; have hcomm := Subgroup.mem_centralizer_iff.mp hg
    intro x
    exact ⟨fun hx ↦ by rw [← hcomm x hx, mul_inv_cancel_right]; exact hx,
      fun hx ↦ by
        have hEq : g * x * g⁻¹ = x :=
          mul_left_cancel (by rw [← hcomm (g * x * g⁻¹) hx, inv_mul_cancel_right])
        rwa [← hEq]⟩

/-- Over an integral domain with `(2 : R) ≠ 0`, the normalizer of `C_2 = ⟨diag(-1, 1)⟩`
in `ESL_2(R)` is precisely `eslDiagonalSubgroup R`. -/
theorem normalizer_reflectionSubgroup_eq_eslDiagonalSubgroup [IsDomain R] (h2 : (2 : R) ≠ 0) :
    Subgroup.normalizer (reflectionSubgroup R : Set (extendedSpecialLinearGroup (Fin 2) R)) =
      eslDiagonalSubgroup R := by
  rw [normalizer_reflectionSubgroup_eq_centralizer]
  ext g; exact mem_centralizer_reflectionSubgroup_iff_mem_eslDiagonalSubgroup h2 g

/-- The permutation (swap) matrix `!![0, 1; 1, 0]` as an element of `ESL_2(R)`. -/
def swapMat : extendedSpecialLinearGroup (Fin 2) R :=
  mkESL2 !![0, 1; 1, 0] !![0, 1; 1, 0]
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
    (Or.inr (by rw [Matrix.det_fin_two]; simp))

@[simp]
theorem coe_swapMat :
    ((swapMat R : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) = !![0, 1; 1, 0] := by rfl

@[simp]
theorem swapMat_inv : (swapMat R)⁻¹ = swapMat R :=
  esl_ext (coe_mkESL2_inv _ _ _ _ _)

/-- Conjugating `reflectionMat R` by `swapMat R` yields `diag(1, -1) = -reflectionMatrix R`. -/
theorem coe_swapMat_conj_reflectionMat :
    (((swapMat R * reflectionMat R * (swapMat R)⁻¹ :
      extendedSpecialLinearGroup (Fin 2) R) : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) =
      -reflectionMatrix R := by
  rw [swapMat_inv, esl_mul_coe, esl_mul_coe, coe_swapMat, coe_reflectionMat]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]

/-- Erratum counterexample to the proof of Remark 1 (`main.tex:310-314`): whenever `(2 : R) ≠ 0`,
the swap matrix `!![0, 1; 1, 0]` does not lie in the normalizer of `C_2 = ⟨diag(-1, 1)⟩`
in `ESL_2(R)`, because it conjugates `diag(-1, 1)` to `diag(1, -1) ∉ {I, diag(-1, 1)}`. -/
theorem swapMat_notMem_normalizer_reflectionSubgroup (h2 : (2 : R) ≠ 0) :
    swapMat R ∉ Subgroup.normalizer
      (reflectionSubgroup R : Set (extendedSpecialLinearGroup (Fin 2) R)) := by
  intro hmem
  have hconj : swapMat R * reflectionMat R * (swapMat R)⁻¹ ∈ reflectionSubgroup R :=
    (Subgroup.mem_normalizer_iff.mp hmem (reflectionMat R)).mp (by simp)
  rw [mem_reflectionSubgroup_iff] at hconj
  have hneg1 : (-1 : R) ≠ 1 := neg_one_ne_one h2
  rcases hconj with h1 | hr
  · have hmat := congrArg (fun u : extendedSpecialLinearGroup (Fin 2) R ↦
      (((u : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 1)) h1
    rw [coe_swapMat_conj_reflectionMat] at hmat
    exact hneg1 (by simpa using hmat)
  · have hmat := congrArg (fun u : extendedSpecialLinearGroup (Fin 2) R ↦
      (((u : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 0 0)) hr
    rw [coe_swapMat_conj_reflectionMat] at hmat
    have h1 : (1 : R) = -1 := by simpa using hmat
    exact hneg1 h1.symm

/-- `C_2 = ⟨reflectionMat R⟩` is not normal in `ESL_2(R)` whenever `(2 : R) ≠ 0`
(Remark 1, `main.tex:304`). -/
theorem not_normal_reflectionSubgroup (h2 : (2 : R) ≠ 0) :
    ¬ (reflectionSubgroup R).Normal := by
  intro hnorm
  have hconj : shearMat R * reflectionMat R * (shearMat R)⁻¹ ∈ reflectionSubgroup R :=
    hnorm.conj_mem (reflectionMat R) (by simp) (shearMat R)
  rw [mem_reflectionSubgroup_iff] at hconj
  rcases hconj with h1 | hr
  · have := congrArg (fun u : extendedSpecialLinearGroup (Fin 2) R ↦
      (((u : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 0 1)) h1
    rw [shearMat_conj_reflectionMat_01] at this; exact h2 (by simpa using this)
  · have := congrArg (fun u : extendedSpecialLinearGroup (Fin 2) R ↦
      (((u : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 0 1)) hr
    rw [shearMat_conj_reflectionMat_01] at this; exact h2 (by simpa using this)

/-- The normal core of `C_2 = ⟨reflectionMat R⟩` in `ESL_2(R)` is trivial whenever `(2 : R) ≠ 0`
(Remark 1, `main.tex:304`). -/
theorem normalCore_reflectionSubgroup_eq_bot (h2 : (2 : R) ≠ 0) :
    (reflectionSubgroup R).normalCore = ⊥ := by
  rw [eq_bot_iff]; intro g hg
  rcases (mem_reflectionSubgroup_iff g).mp (Subgroup.normalCore_le _ hg) with rfl | rfl
  · exact one_mem _
  · exfalso
    have hconj : shearMat R * reflectionMat R * (shearMat R)⁻¹ ∈ reflectionSubgroup R :=
      Subgroup.normalCore_le _
        ((Subgroup.normalCore_normal _).conj_mem (reflectionMat R) hg (shearMat R))
    rcases (mem_reflectionSubgroup_iff _).mp hconj with h1 | hr
    · have := congrArg (fun u : extendedSpecialLinearGroup (Fin 2) R ↦
        (((u : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 0 1)) h1
      rw [shearMat_conj_reflectionMat_01] at this; exact h2 (by simpa using this)
    · have := congrArg (fun u : extendedSpecialLinearGroup (Fin 2) R ↦
        (((u : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 0 1)) hr
      rw [shearMat_conj_reflectionMat_01] at this; exact h2 (by simpa using this)

end ReflectionSubgroup

/-! ### Section 2: Orthogonal Subgroup `O_2(R) ≤ ESL_2(R)` and `O_2(R) ≃* SO_2(R) ⋊ C_2` -/

section OrthogonalSubgroup

variable (R : Type*) [CommRing R]

/-- The orthogonal subgroup `O_2(R)` viewed as a subgroup of `ESL_2(R)`. -/
def orthogonalSubgroupESL : Subgroup (extendedSpecialLinearGroup (Fin 2) R) where
  carrier := {g : extendedSpecialLinearGroup (Fin 2) R |
    ((g : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) ∈ Matrix.orthogonalGroup (Fin 2) R}
  one_mem' := by
    change (((1 : extendedSpecialLinearGroup (Fin 2) R) : GL (Fin 2) R) :
      Matrix (Fin 2) (Fin 2) R) ∈ Matrix.orthogonalGroup (Fin 2) R
    rw [esl_one_coe]; exact Submonoid.one_mem _
  mul_mem' := by
    intro a b ha hb
    change (((a : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) *
      ((b : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R)) ∈ Matrix.orthogonalGroup (Fin 2) R
    exact Submonoid.mul_mem _ ha hb
  inv_mem' := by
    intro a ha
    have hmul : ((a : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) *
        ((a : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R)ᵀ = 1 :=
      (Matrix.mem_orthogonalGroup_iff (A := ((a : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R))).mp ha
    have hmul' : ((a : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R)ᵀ *
        ((a : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) = 1 :=
      (Matrix.mem_orthogonalGroup_iff' (A := ((a : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R))).mp ha
    have hinv_eq : (((a⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R)) =
        ((a : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R)ᵀ := by
      have hleft : (((a⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) *
          ((a : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R)) = 1 := Units.inv_mul a.1
      calc (((a⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R))
          = (((a⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R)) *
              (((a : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) *
                ((a : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R)ᵀ) := by
            rw [hmul, Matrix.mul_one]
        _ = ((a : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R)ᵀ := by
            rw [← Matrix.mul_assoc, hleft, Matrix.one_mul]
    change (((a⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R)) ∈ Matrix.orthogonalGroup (Fin 2) R
    rw [hinv_eq, Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]; exact hmul'

theorem orthogonalSubgroupESL_def :
    (orthogonalSubgroupESL R : Set (extendedSpecialLinearGroup (Fin 2) R)) =
      {g : extendedSpecialLinearGroup (Fin 2) R |
        ((g : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) ∈
          Matrix.orthogonalGroup (Fin 2) R} := by rfl

end OrthogonalSubgroup

section OrthogonalSubgroupIff

variable {R : Type*} [CommRing R]

@[simp]
theorem mem_orthogonalSubgroupESL_iff (g : extendedSpecialLinearGroup (Fin 2) R) :
    g ∈ orthogonalSubgroupESL R ↔
      ((g : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) ∈
        Matrix.orthogonalGroup (Fin 2) R := by rfl

private theorem det_eq_one_or_neg_one_of_mem_orthogonalGroup
    [IsDomain R] {A : Matrix (Fin 2) (Fin 2) R}
    (hA : A ∈ Matrix.orthogonalGroup (Fin 2) R) : A.det = 1 ∨ A.det = -1 := by
  have hdet := congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff (A := A)).mp hA)
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← sq] at hdet
  exact sq_eq_one_iff.mp hdet

end OrthogonalSubgroupIff

section OrthogonalSubgroup

variable (R : Type*) [CommRing R]

/-- Canonical group homomorphism `O_2(R) →* ESL_2(R)` over any integral domain `R`
(Remark 2, `main.tex:331`). -/
def orthogonalGroupToESL [IsDomain R] :
    Matrix.orthogonalGroup (Fin 2) R →* extendedSpecialLinearGroup (Fin 2) R where
  toFun A :=
    mkESL2 (A : Matrix (Fin 2) (Fin 2) R) (A : Matrix (Fin 2) (Fin 2) R)ᵀ
      ((Matrix.mem_orthogonalGroup_iff (A := A.1)).mp A.2)
      ((Matrix.mem_orthogonalGroup_iff' (A := A.1)).mp A.2)
      (det_eq_one_or_neg_one_of_mem_orthogonalGroup A.2)
  map_one' := esl_ext rfl
  map_mul' _ _ := esl_ext rfl

@[simp]
theorem coe_orthogonalGroupToESL [IsDomain R] (A : Matrix.orthogonalGroup (Fin 2) R) :
    ((orthogonalGroupToESL R A : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) =
      (A : Matrix (Fin 2) (Fin 2) R) := by rfl

theorem orthogonalGroupToESL_injective [IsDomain R] :
    Function.Injective (orthogonalGroupToESL R) :=
  fun _ _ hAB ↦ Subtype.ext (congrArg (fun u : extendedSpecialLinearGroup (Fin 2) R ↦
    ((u : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R)) hAB)

theorem range_orthogonalGroupToESL [IsDomain R] :
    (orthogonalGroupToESL R).range = orthogonalSubgroupESL R := by
  ext g; simp only [MonoidHom.mem_range, mem_orthogonalSubgroupESL_iff]
  exact ⟨fun ⟨A, hA⟩ ↦ hA ▸ A.2,
    fun hg ↦ ⟨⟨((g : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R), hg⟩, esl_ext rfl⟩⟩

/-- Remark 2 (`main.tex:331-333`): `O_2(R)` is not a normal subgroup of `ESL_2(R)` over any
nontrivial commutative ring `R` (in particular, over every field `K`). -/
theorem not_normal_orthogonalSubgroupESL [Nontrivial R] :
    ¬ (orthogonalSubgroupESL R).Normal := by
  intro hnorm
  let rot : extendedSpecialLinearGroup (Fin 2) R :=
    mkESL2 !![0, -1; 1, 0] !![0, 1; -1, 0]
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
      (Or.inl (by rw [Matrix.det_fin_two]; simp))
  have hrot : rot ∈ orthogonalSubgroupESL R := by
    rw [mem_orthogonalSubgroupESL_iff, Matrix.mem_orthogonalGroup_iff]
    change !![(0 : R), -1; 1, 0] * !![0, -1; 1, 0]ᵀ = 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hconj : shearMat R * rot * (shearMat R)⁻¹ ∈ orthogonalSubgroupESL R :=
    hnorm.conj_mem rot hrot (shearMat R)
  rw [mem_orthogonalSubgroupESL_iff, Matrix.mem_orthogonalGroup_iff] at hconj
  have h11 := congrFun (congrFun hconj 1) 1
  have hM : (((shearMat R * rot * (shearMat R)⁻¹ :
      extendedSpecialLinearGroup (Fin 2) R) : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) =
      !![1, -2; 1, -1] := by
    rw [esl_mul_coe, esl_mul_coe]
    have hs : ((shearMat R : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) = !![1, 1; 0, 1] := rfl
    have hsi : ((((shearMat R)⁻¹ : extendedSpecialLinearGroup (Fin 2) R) : GL (Fin 2) R) :
        Matrix (Fin 2) (Fin 2) R) = !![1, -1; 0, 1] := rfl
    have hr : ((rot : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) = !![0, -1; 1, 0] := rfl
    rw [hs, hsi, hr]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    ring
  rw [hM] at h11
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply_eq,
    mul_one, mul_neg, neg_neg] at h11
  exact one_ne_zero (by linear_combination h11 : (1 : R) = 0)

/-- Remark 2 (`main.tex:331`): `O_2(R)` is a proper subgroup of `ESL_2(R)` over any nontrivial
commutative ring `R`. -/
theorem orthogonalSubgroupESL_ne_top [Nontrivial R] :
    orthogonalSubgroupESL R ≠ ⊤ := by
  intro htop
  exact not_normal_orthogonalSubgroupESL R (htop ▸ inferInstance)

private theorem reflectionMatrix_mem_orthogonalGroup :
    reflectionMatrix R ∈ Matrix.orthogonalGroup (Fin 2) R := by
  rw [Matrix.mem_orthogonalGroup_iff]
  have htr : (reflectionMatrix R)ᵀ = reflectionMatrix R := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [htr, reflectionMatrix_mul_self]

/-- Conjugation automorphism of `SO_2(R)` induced by `diag(-1, 1)`. -/
def reflectionConjSO2Aut : MulAut (Matrix.specialOrthogonalGroup (Fin 2) R) where
  toFun A :=
    ⟨reflectionMatrix R * (A : Matrix (Fin 2) (Fin 2) R) * reflectionMatrix R, by
      rw [Matrix.mem_specialOrthogonalGroup_iff]
      refine ⟨Submonoid.mul_mem _ (Submonoid.mul_mem _
        (reflectionMatrix_mem_orthogonalGroup R) A.2.1)
        (reflectionMatrix_mem_orthogonalGroup R), ?_⟩
      rw [Matrix.det_mul, Matrix.det_mul, det_reflectionMatrix,
        (Matrix.mem_specialOrthogonalGroup_iff.mp A.2).2]; ring⟩
  invFun A :=
    ⟨reflectionMatrix R * (A : Matrix (Fin 2) (Fin 2) R) * reflectionMatrix R, by
      rw [Matrix.mem_specialOrthogonalGroup_iff]
      refine ⟨Submonoid.mul_mem _ (Submonoid.mul_mem _
        (reflectionMatrix_mem_orthogonalGroup R) A.2.1)
        (reflectionMatrix_mem_orthogonalGroup R), ?_⟩
      rw [Matrix.det_mul, Matrix.det_mul, det_reflectionMatrix,
        (Matrix.mem_specialOrthogonalGroup_iff.mp A.2).2]; ring⟩
  left_inv A := Subtype.ext (mul_refl_conj_inv A.1)
  right_inv A := Subtype.ext (mul_refl_conj_inv A.1)
  map_mul' A B := Subtype.ext (mul_refl_conj_mul A.1 B.1)

@[simp]
theorem coe_reflectionConjSO2Aut (A : Matrix.specialOrthogonalGroup (Fin 2) R) :
    ((reflectionConjSO2Aut R A : Matrix.specialOrthogonalGroup (Fin 2) R) :
      Matrix (Fin 2) (Fin 2) R) =
      reflectionMatrix R * (A : Matrix (Fin 2) (Fin 2) R) * reflectionMatrix R := by rfl

/-- Action homomorphism `C_2 →* MulAut (SO_2(R))` sending the nontrivial element to
conjugation by `diag(-1, 1)`. -/
def reflectionConjSO2Hom :
    Multiplicative (ZMod 2) →* MulAut (Matrix.specialOrthogonalGroup (Fin 2) R) where
  toFun c := if c = 1 then 1 else reflectionConjSO2Aut R
  map_one' := by simp
  map_mul' a b := by
    have hsq : reflectionConjSO2Aut R * reflectionConjSO2Aut R = 1 := by
      ext A i j; exact congrFun (congrFun (mul_refl_conj_inv A.1) i) j
    rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
      simp [zmod2_one_mul_one, hsq]

/-- Semidirect product decomposition `O_2(R) ≃* SO_2(R) ⋊ C_2` (`main.tex:487-493`), valid over
any integral domain `R` with `(2 : R) ≠ 0` (in particular over `ℝ`). -/
noncomputable def orthogonalGroup2EquivSemidirectProduct [IsDomain R] (h2 : (2 : R) ≠ 0) :
    Matrix.orthogonalGroup (Fin 2) R ≃*
      Matrix.specialOrthogonalGroup (Fin 2) R ⋊[reflectionConjSO2Hom R]
        Multiplicative (ZMod 2) := by
  classical
  have hneg1 : (-1 : R) ≠ 1 := neg_one_ne_one h2
  let reflO : Matrix.orthogonalGroup (Fin 2) R :=
    ⟨reflectionMatrix R, reflectionMatrix_mem_orthogonalGroup R⟩
  let fSO : Matrix.specialOrthogonalGroup (Fin 2) R →* Matrix.orthogonalGroup (Fin 2) R :=
    { toFun := fun A ↦ ⟨A.1, (Matrix.mem_specialOrthogonalGroup_iff.mp A.2).1⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ ↦ Subtype.ext rfl }
  let fC2 : Multiplicative (ZMod 2) →* Matrix.orthogonalGroup (Fin 2) R :=
    { toFun := fun c ↦ if c = 1 then 1 else reflO
      map_one' := by simp
      map_mul' := fun a b ↦ by
        have hsq : reflO * reflO = 1 := Subtype.ext (reflectionMatrix_mul_self R)
        rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
          simp [zmod2_one_mul_one, hsq] }
  let liftHom : Matrix.specialOrthogonalGroup (Fin 2) R ⋊[reflectionConjSO2Hom R]
      Multiplicative (ZMod 2) →* Matrix.orthogonalGroup (Fin 2) R :=
    SemidirectProduct.lift fSO fC2 fun c ↦ by
      apply MonoidHom.ext; intro A; apply Subtype.ext
      rcases zmod2_cases c with rfl | rfl
      · simp [fSO, fC2]
      · simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
          fSO, fC2, MonoidHom.coe_mk, OneHom.coe_mk, zmod2_one_ne_one, ↓reduceIte,
          reflectionConjSO2Hom, coe_reflectionConjSO2Aut]
        have hinv : reflO⁻¹ = reflO :=
          inv_eq_of_mul_eq_one_right (Subtype.ext (reflectionMatrix_mul_self R))
        rw [hinv]; rfl
  have happly : ∀ A c, liftHom ⟨A, c⟩ = fSO A * fC2 c := fun A c ↦ by
    rw [SemidirectProduct.mk_eq_inl_mul_inr, map_mul, SemidirectProduct.lift_inl,
      SemidirectProduct.lift_inr]
  let toFun : Matrix.orthogonalGroup (Fin 2) R →
      Matrix.specialOrthogonalGroup (Fin 2) R ⋊[reflectionConjSO2Hom R]
        Multiplicative (ZMod 2) := fun g ↦
    if h : (g : Matrix (Fin 2) (Fin 2) R).det = 1 then
      ⟨⟨g.1, Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨g.2, h⟩⟩, 1⟩
    else
      ⟨⟨g.1 * reflectionMatrix R, Matrix.mem_specialOrthogonalGroup_iff.mpr
        ⟨Submonoid.mul_mem _ g.2 (reflectionMatrix_mem_orthogonalGroup R), by
          have hneg := (det_eq_one_or_neg_one_of_mem_orthogonalGroup g.2).resolve_left h
          rw [Matrix.det_mul, hneg, det_reflectionMatrix]; ring⟩⟩,
        Multiplicative.ofAdd (1 : ZMod 2)⟩
  have hleft : Function.LeftInverse toFun liftHom := by
    rintro ⟨A, c⟩
    rw [happly]
    rcases zmod2_cases c with rfl | rfl
    · simp only [map_one, mul_one, toFun, fSO, MonoidHom.coe_mk, OneHom.coe_mk]
      have hd : (A : Matrix (Fin 2) (Fin 2) R).det = 1 :=
        (Matrix.mem_specialOrthogonalGroup_iff.mp A.2).2
      simp only [hd, ↓reduceDIte]
    · have hd : ((A : Matrix (Fin 2) (Fin 2) R) * reflectionMatrix R).det ≠ 1 := by
        rw [Matrix.det_mul, (Matrix.mem_specialOrthogonalGroup_iff.mp A.2).2,
          det_reflectionMatrix, one_mul]
        exact hneg1
      have hd' : ((fSO A * fC2 (Multiplicative.ofAdd 1) :
          Matrix.orthogonalGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R).det ≠ 1 := by
        change ((A : Matrix (Fin 2) (Fin 2) R) *
          ((if Multiplicative.ofAdd (1 : ZMod 2) = 1 then 1 else reflO :
            Matrix.orthogonalGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R)).det ≠ 1
        simp only [zmod2_one_ne_one, ↓reduceIte]
        exact hd
      simp only [toFun, hd', ↓reduceDIte]
      apply SemidirectProduct.ext
      · apply Subtype.ext
        change ((fSO A * fC2 (Multiplicative.ofAdd 1) : Matrix.orthogonalGroup (Fin 2) R) :
          Matrix (Fin 2) (Fin 2) R) * reflectionMatrix R = A.1
        simp only [Submonoid.coe_mul, fSO, fC2, MonoidHom.coe_mk, OneHom.coe_mk,
          zmod2_one_ne_one, ↓reduceIte]
        change (A.1 * reflectionMatrix R) * reflectionMatrix R = A.1
        rw [Matrix.mul_assoc, reflectionMatrix_mul_self, Matrix.mul_one]
      · rfl
  have hright : Function.RightInverse toFun liftHom := by
    intro g
    by_cases h : (g : Matrix (Fin 2) (Fin 2) R).det = 1
    · simp only [toFun, h, ↓reduceDIte, happly]
      simp [fSO]
    · simp only [toFun, h, ↓reduceDIte, happly]
      apply Subtype.ext
      simp only [Submonoid.coe_mul, fSO, fC2, MonoidHom.coe_mk, OneHom.coe_mk,
        zmod2_one_ne_one, ↓reduceIte]
      change (g.1 * reflectionMatrix R) * reflectionMatrix R = g.1
      rw [Matrix.mul_assoc, reflectionMatrix_mul_self, Matrix.mul_one]
  exact (MulEquiv.ofBijective liftHom ⟨hleft.injective, hright.surjective⟩).symm

end OrthogonalSubgroup

/-! ### Section 3: Automorphisms of `SL_2(R)` and Generators/Relations of `ESL_2(ℤ)` -/

private def slTranspose {R : Type*} [CommRing R] (A : Matrix.SpecialLinearGroup (Fin 2) R) :
    Matrix.SpecialLinearGroup (Fin 2) R :=
  ⟨(A : Matrix (Fin 2) (Fin 2) R)ᵀ, by rw [Matrix.det_transpose, A.prop]⟩

private theorem slTranspose_inv_transpose_mul {R : Type*} [CommRing R]
    (A : Matrix.SpecialLinearGroup (Fin 2) R) :
    slTranspose (slTranspose A)⁻¹ * A = 1 := by
  apply Subtype.ext
  have h1 : ((slTranspose A : Matrix (Fin 2) (Fin 2) R)) *
      (((slTranspose A)⁻¹ : Matrix.SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) = 1 :=
    congrArg Subtype.val (mul_inv_cancel (slTranspose A))
  have ht := congrArg Matrix.transpose h1
  rw [Matrix.transpose_mul, Matrix.transpose_one] at ht
  exact ht

section GeneratorsAndRelations

variable (R : Type*) [CommRing R]

/-- The contragredient (transpose-inverse) automorphism `M ↦ (Mᵀ)⁻¹` of `SL_2(R)`
(`main.tex:296`). -/
def contragredientAut : MulAut (Matrix.SpecialLinearGroup (Fin 2) R) where
  toFun A := (slTranspose A)⁻¹
  invFun A := (slTranspose A)⁻¹
  left_inv A := inv_eq_of_mul_eq_one_right (slTranspose_inv_transpose_mul A)
  right_inv A := inv_eq_of_mul_eq_one_right (slTranspose_inv_transpose_mul A)
  map_mul' A B := by
    have htr : slTranspose (A * B) = slTranspose B * slTranspose A :=
      Subtype.ext (Matrix.transpose_mul A.1 B.1)
    rw [htr, _root_.mul_inv_rev]

theorem contragredientAut_mul_self : contragredientAut R * contragredientAut R = 1 := by
  ext A i j
  exact congrFun (congrFun (congrArg Subtype.val ((contragredientAut R).left_inv A)) i) j

/-- The diagonal automorphism `M ↦ D⁻¹ M D` of `SL_2(R)` with `D = diag(1, -1)`
(`main.tex:296-299`). -/
def diagonalConjAut : MulAut (Matrix.SpecialLinearGroup (Fin 2) R) where
  toFun A :=
    ⟨(-reflectionMatrix R) * (A : Matrix (Fin 2) (Fin 2) R) * (-reflectionMatrix R), by
      simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
      rw [Matrix.det_mul, Matrix.det_mul, det_reflectionMatrix, A.prop]; ring⟩
  invFun A :=
    ⟨(-reflectionMatrix R) * (A : Matrix (Fin 2) (Fin 2) R) * (-reflectionMatrix R), by
      simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
      rw [Matrix.det_mul, Matrix.det_mul, det_reflectionMatrix, A.prop]; ring⟩
  left_inv A := Subtype.ext (by
    change (-reflectionMatrix R) * ((-reflectionMatrix R) * A.1 * (-reflectionMatrix R)) *
        (-reflectionMatrix R) = A.1
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg]; exact mul_refl_conj_inv A.1)
  right_inv A := Subtype.ext (by
    change (-reflectionMatrix R) * ((-reflectionMatrix R) * A.1 * (-reflectionMatrix R)) *
        (-reflectionMatrix R) = A.1
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg]; exact mul_refl_conj_inv A.1)
  map_mul' A B := Subtype.ext (by
    change (-reflectionMatrix R) * (A.1 * B.1) * (-reflectionMatrix R) =
      ((-reflectionMatrix R) * A.1 * (-reflectionMatrix R)) *
        ((-reflectionMatrix R) * B.1 * (-reflectionMatrix R))
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg]; exact mul_refl_conj_mul A.1 B.1)

/-- Conjugation by `diag(1, -1)` coincides with conjugation by `diag(-1, 1)` on `SL_2(R)`
because `-I` is central. -/
theorem diagonalConjAut_eq_reflectionConjAut :
    diagonalConjAut R = reflectionConjAut R := by
  ext A i j
  rw [coe_reflectionConjAut]
  change ((-reflectionMatrix R) * (A : Matrix (Fin 2) (Fin 2) R) * (-reflectionMatrix R)) i j =
    (reflectionMatrix R * (A : Matrix (Fin 2) (Fin 2) R) * reflectionMatrix R) i j
  simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg]

/-- The shift generator `s = !![1, 1; 0, 1]` of `ESL_2(ℤ)` (`main.tex:336-342`). -/
def esl2Z_s : extendedSpecialLinearGroup (Fin 2) ℤ :=
  slToExtendedSL (Fin 2) ℤ ModularGroup.T

/-- The order-4 rotation generator `t = !![0, -1; 1, 0]` of `ESL_2(ℤ)` (`main.tex:344-350`). -/
def esl2Z_t : extendedSpecialLinearGroup (Fin 2) ℤ :=
  slToExtendedSL (Fin 2) ℤ ModularGroup.S

/-- The reflection generator `i = !![-1, 0; 0, 1]` of `ESL_2(ℤ)` (`main.tex:351-357`). -/
def esl2Z_i : extendedSpecialLinearGroup (Fin 2) ℤ :=
  reflectionMat ℤ

theorem esl2Z_s_def : esl2Z_s = slToExtendedSL (Fin 2) ℤ ModularGroup.T := by rfl
theorem esl2Z_t_def : esl2Z_t = slToExtendedSL (Fin 2) ℤ ModularGroup.S := by rfl
theorem esl2Z_i_def : esl2Z_i = reflectionMat ℤ := by rfl

@[simp]
theorem coe_esl2Z_s :
    ((esl2Z_s : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 1; 0, 1] := by
  rw [esl2Z_s_def, coe_slToExtendedSL]; rfl

@[simp]
theorem coe_esl2Z_t :
    ((esl2Z_t : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) = !![0, -1; 1, 0] := by
  rw [esl2Z_t_def, coe_slToExtendedSL]; rfl

@[simp]
theorem coe_esl2Z_i :
    ((esl2Z_i : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) = reflectionMatrix ℤ := by
  rw [esl2Z_i_def, coe_reflectionMat]

/-- The three matrices `s`, `t`, `i` generate `ESL_2(ℤ)` (`main.tex:335-357`). -/
theorem closure_esl2Z_generators_eq_top :
    Subgroup.closure ({esl2Z_s, esl2Z_t, esl2Z_i} : Set (extendedSpecialLinearGroup (Fin 2) ℤ)) =
      ⊤ := by
  have hsl : ∀ A : Matrix.SpecialLinearGroup (Fin 2) ℤ,
      slToExtendedSL (Fin 2) ℤ A ∈
        Subgroup.closure ({esl2Z_s, esl2Z_t, esl2Z_i} :
          Set (extendedSpecialLinearGroup (Fin 2) ℤ)) := by
    intro A
    have hA : A ∈ Subgroup.closure ({ModularGroup.S, ModularGroup.T} :
        Set (Matrix.SpecialLinearGroup (Fin 2) ℤ)) := by
      rw [SpecialLinearGroup.SL2Z_generators]; trivial
    refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hA
    · rintro x (rfl | rfl)
      · exact Subgroup.subset_closure (by simp [esl2Z_t_def])
      · exact Subgroup.subset_closure (by simp [esl2Z_s_def])
    · rw [map_one]; exact one_mem _
    · intro x y _ _ hx hy; rw [map_mul]; exact mul_mem hx hy
    · intro x _ hx; rw [map_inv]; exact inv_mem hx
  rw [eq_top_iff]; intro g _
  rcases det_coe_eq_one_or_neg_one g with hd | hd
  · let A : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
      ⟨((g : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ), hd⟩
    have hEq : g = slToExtendedSL (Fin 2) ℤ A := esl_ext (coe_slToExtendedSL A).symm
    rw [hEq]; exact hsl A
  · have hgi : (((g * esl2Z_i : extendedSpecialLinearGroup (Fin 2) ℤ) : GL (Fin 2) ℤ) :
        Matrix (Fin 2) (Fin 2) ℤ).det = 1 := by
      rw [esl_mul_coe, coe_esl2Z_i, Matrix.det_mul, hd, det_reflectionMatrix]; ring
    have hmem : g * esl2Z_i ∈ Subgroup.closure ({esl2Z_s, esl2Z_t, esl2Z_i} :
        Set (extendedSpecialLinearGroup (Fin 2) ℤ)) := by
      let A : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
        ⟨(((g * esl2Z_i : extendedSpecialLinearGroup (Fin 2) ℤ) : GL (Fin 2) ℤ) :
          Matrix (Fin 2) (Fin 2) ℤ), hgi⟩
      have hEq : g * esl2Z_i = slToExtendedSL (Fin 2) ℤ A := esl_ext (coe_slToExtendedSL A).symm
      rw [hEq]; exact hsl A
    have hi : esl2Z_i ∈ Subgroup.closure ({esl2Z_s, esl2Z_t, esl2Z_i} :
        Set (extendedSpecialLinearGroup (Fin 2) ℤ)) := Subgroup.subset_closure (by simp)
    have hmul := mul_mem hmem hi
    rwa [mul_assoc, esl2Z_i_def, reflectionMat_mul_self, mul_one] at hmul

theorem esl2Z_i_conj_s : esl2Z_i * esl2Z_s * esl2Z_i⁻¹ = esl2Z_s⁻¹ := by
  rw [eq_inv_iff_mul_eq_one]; apply esl_ext
  rw [esl2Z_i_def, reflectionMat_inv, esl_mul_coe, esl_mul_coe, esl_mul_coe,
    coe_reflectionMat, coe_esl2Z_s, esl_one_coe]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem esl2Z_i_conj_t : esl2Z_i * esl2Z_t * esl2Z_i⁻¹ = esl2Z_t⁻¹ := by
  rw [eq_inv_iff_mul_eq_one]; apply esl_ext
  rw [esl2Z_i_def, reflectionMat_inv, esl_mul_coe, esl_mul_coe, esl_mul_coe,
    coe_reflectionMat, coe_esl2Z_t, esl_one_coe]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem esl2Z_t_pow_four : esl2Z_t ^ 4 = 1 := by
  rw [esl2Z_t_def, ← map_pow, TauCeti.ModularGroup.S_pow_four, map_one]

theorem esl2Z_i_sq : esl2Z_i ^ 2 = 1 := reflectionMat_sq ℤ

theorem esl2Z_t_sq_eq_neg_one :
    (((esl2Z_t ^ 2 : extendedSpecialLinearGroup (Fin 2) ℤ) : GL (Fin 2) ℤ) :
      Matrix (Fin 2) (Fin 2) ℤ) = -1 := by
  rw [esl2Z_t_def, ← map_pow, TauCeti.ModularGroup.S_sq, coe_slToExtendedSL]; rfl

theorem esl2Z_t_sq_comm_s : esl2Z_t⁻¹ ^ 2 * esl2Z_s * esl2Z_t ^ 2 = esl2Z_s := by
  apply esl_ext
  have hti2 : esl2Z_t⁻¹ ^ 2 = esl2Z_t ^ 2 := by
    rw [inv_pow, inv_eq_iff_mul_eq_one, ← pow_add]; exact esl2Z_t_pow_four
  rw [hti2, esl_mul_coe, esl_mul_coe, esl2Z_t_sq_eq_neg_one]; simp

theorem coe_esl2Z_s_pow (n : ℕ) :
    (((esl2Z_s ^ n : extendedSpecialLinearGroup (Fin 2) ℤ) : GL (Fin 2) ℤ) :
      Matrix (Fin 2) (Fin 2) ℤ) = !![1, (n : ℤ); 0, 1] := by
  induction n with
  | zero => rw [pow_zero, esl_one_coe]; ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
    rw [pow_succ, esl_mul_coe, ih, coe_esl2Z_s]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]; ring

theorem esl2Z_s_pow_ne_one {n : ℕ} (hn : 0 < n) : esl2Z_s ^ n ≠ 1 := by
  intro h
  have h01 := congrArg (fun u : extendedSpecialLinearGroup (Fin 2) ℤ ↦
    (((u : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 0 1)) h
  rw [coe_esl2Z_s_pow, esl_one_coe] at h01
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)] at h01
  exact Nat.ne_of_gt hn (Int.ofNat_eq_zero.mp h01)

/-- The shift generator `s` has infinite order in `ESL_2(ℤ)` (`main.tex:359`). -/
theorem orderOf_esl2Z_s : orderOf esl2Z_s = 0 := by
  rw [orderOf_eq_zero_iff, isOfFinOrder_iff_pow_eq_one]
  rintro ⟨n, hn, hpow⟩
  exact esl2Z_s_pow_ne_one hn hpow

end GeneratorsAndRelations

/-! ### Section 4: Torus Foliation Subgroup `𝒢 < ESL_2(ℤ)` -/

section TorusFoliation

/-- The torus foliation subgroup `𝒢 < ESL_2(ℤ)` consisting of lower-triangular integer matrices
with determinant `±1` (`main.tex:233-253, 377-446`). -/
def torusFoliationSubgroup : Subgroup (extendedSpecialLinearGroup (Fin 2) ℤ) where
  carrier := {g : extendedSpecialLinearGroup (Fin 2) ℤ |
    ((g : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 0}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    have ha' : ((a : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 0 := ha
    have hb' : ((b : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 0 := hb
    change (((a : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) *
      ((b : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ)) 0 1 = 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, ha', hb']
  inv_mem' := by
    intro a ha
    have ha' : ((a : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 0 := ha
    have hmul : (((a⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) *
        ((a : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ)) 0 1 = 0 := by
      rw [Units.inv_mul a.1]; simp
    simp only [Matrix.mul_apply, Fin.sum_univ_two, ha', mul_zero, zero_add] at hmul
    have hdet := det_coe_eq_one_or_neg_one a
    rw [Matrix.det_fin_two, ha', zero_mul, sub_zero] at hdet
    have h1 := congrArg (· * ((a : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 0 0) hmul
    simp only [zero_mul] at h1
    change (((a⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 0)
    rcases hdet with hd | hd
    · linear_combination h1 - (((a⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 0 1) * hd
    · linear_combination -h1 + (((a⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 0 1) * hd

theorem torusFoliationSubgroup_def :
    (torusFoliationSubgroup : Set (extendedSpecialLinearGroup (Fin 2) ℤ)) =
      {g : extendedSpecialLinearGroup (Fin 2) ℤ |
        ((g : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 0} := by rfl

@[simp]
theorem mem_torusFoliationSubgroup_iff (g : extendedSpecialLinearGroup (Fin 2) ℤ) :
    g ∈ torusFoliationSubgroup ↔
      ((g : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 0 := by rfl

private theorem int_mul_eq_pm_one {a b : ℤ} (h : a * b = 1 ∨ a * b = -1) :
    (a = 1 ∨ a = -1) ∧ (b = 1 ∨ b = -1) := by
  have hab : a.natAbs * b.natAbs = 1 := by
    rw [← Int.natAbs_mul]; rcases h with h | h <;> simp [h]
  exact ⟨Int.natAbs_eq_iff.mp (Nat.eq_one_of_mul_eq_one_right hab),
    Int.natAbs_eq_iff.mp (Nat.eq_one_of_mul_eq_one_left hab)⟩

/-- Explicit matrix characterization of `𝒢` (`main.tex:378-381`). -/
theorem mem_torusFoliationSubgroup_iff_exists (g : extendedSpecialLinearGroup (Fin 2) ℤ) :
    g ∈ torusFoliationSubgroup ↔
      ∃ (m ε δ : ℤ), (ε = 1 ∨ ε = -1) ∧ (δ = 1 ∨ δ = -1) ∧
        ((g : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) = !![ε, 0; m, δ] := by
  rw [mem_torusFoliationSubgroup_iff]
  constructor
  · intro h01
    have hdet := det_coe_eq_one_or_neg_one g
    rw [Matrix.det_fin_two, h01, zero_mul, sub_zero] at hdet
    obtain ⟨hε, hδ⟩ := int_mul_eq_pm_one hdet
    refine ⟨((g : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 1 0,
      ((g : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 0 0,
      ((g : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 1 1, hε, hδ, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [h01]
  · rintro ⟨_, _, _, _, _, hmat⟩; rw [hmat]; simp

/-- Eigenvector characterization of `𝒢`: `(0, 1)` is an eigenvector with eigenvalue `±1`
(`main.tex:377`). -/
theorem mem_torusFoliationSubgroup_iff_eigenvector (g : extendedSpecialLinearGroup (Fin 2) ℤ) :
    g ∈ torusFoliationSubgroup ↔
      ∃ δ : ℤ, (δ = 1 ∨ δ = -1) ∧
        ((g : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ).mulVec ![0, 1] = δ • ![0, 1] := by
  rw [mem_torusFoliationSubgroup_iff_exists]
  constructor
  · rintro ⟨m, ε, δ, _, hδ, hmat⟩
    refine ⟨δ, hδ, ?_⟩
    rw [hmat]; ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · rintro ⟨_, _, heig⟩
    have h0 : ((g : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun heig 0
    exact (mem_torusFoliationSubgroup_iff_exists g).mp h0

/-- The torus shift generator `!![1, 0; 1, 1]` of `𝒢` (`main.tex:236-239, 403-409`). -/
def torusShift : extendedSpecialLinearGroup (Fin 2) ℤ :=
  mkESL2 !![1, 0; 1, 1] !![1, 0; -1, 1]
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
    (Or.inl (by rw [Matrix.det_fin_two]; simp))

/-- The parallel reflection generator `!![1, 0; 0, -1]` of `𝒢` (`main.tex:244-247, 394-397`). -/
def torusParallelRefl : extendedSpecialLinearGroup (Fin 2) ℤ :=
  mkESL2 !![1, 0; 0, -1] !![1, 0; 0, -1]
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
    (Or.inr (by rw [Matrix.det_fin_two]; simp))

/-- The meridian reflection generator `!![-1, 0; 0, 1]` of `𝒢` (`main.tex:248-251, 397-400`). -/
def torusMeridianRefl : extendedSpecialLinearGroup (Fin 2) ℤ := reflectionMat ℤ

@[simp]
theorem coe_torusShift :
    ((torusShift : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; 1, 1] := by rfl

@[simp]
theorem coe_torusParallelRefl :
    ((torusParallelRefl : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; 0, -1] := by rfl

@[simp]
theorem coe_torusMeridianRefl :
    ((torusMeridianRefl : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) = reflectionMatrix ℤ :=
  coe_reflectionMat ℤ

theorem coe_torusParallelRefl_eq_neg_meridian :
    ((torusParallelRefl : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
      -((torusMeridianRefl : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) := by
  rw [coe_torusParallelRefl, coe_torusMeridianRefl]
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem coe_torusShift_zpow (k : ℤ) :
    (((torusShift ^ k : extendedSpecialLinearGroup (Fin 2) ℤ) : GL (Fin 2) ℤ) :
      Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; k, 1] := by
  have hnat : ∀ n : ℕ, (((torusShift ^ n : extendedSpecialLinearGroup (Fin 2) ℤ) : GL (Fin 2) ℤ) :
      Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; (n : ℤ), 1] := by
    intro n
    induction n with
    | zero => rw [pow_zero, esl_one_coe]; ext i j; fin_cases i <;> fin_cases j <;> simp
    | succ m ih =>
      rw [pow_succ, esl_mul_coe, ih, coe_torusShift]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  cases k with
  | ofNat n => simpa using hnat n
  | negSucc n =>
    rw [zpow_negSucc]
    have hmul : (((torusShift ^ (n + 1) : extendedSpecialLinearGroup (Fin 2) ℤ) : GL (Fin 2) ℤ) :
        Matrix (Fin 2) (Fin 2) ℤ) * !![1, 0; Int.negSucc n, 1] = 1 := by
      rw [hnat (n + 1)]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Int.negSucc_eq]
    have hinv_mat : ((((torusShift ^ (n + 1))⁻¹ : extendedSpecialLinearGroup (Fin 2) ℤ) :
        GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) *
        (((torusShift ^ (n + 1) : extendedSpecialLinearGroup (Fin 2) ℤ) : GL (Fin 2) ℤ) :
        Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
      rw [← esl_mul_coe, inv_mul_cancel, esl_one_coe]
    calc
      ((((torusShift ^ (n + 1))⁻¹ : extendedSpecialLinearGroup (Fin 2) ℤ) :
          GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ)
          = ((((torusShift ^ (n + 1))⁻¹ : extendedSpecialLinearGroup (Fin 2) ℤ) :
              GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) *
            ((((torusShift ^ (n + 1) : extendedSpecialLinearGroup (Fin 2) ℤ) : GL (Fin 2) ℤ) :
              Matrix (Fin 2) (Fin 2) ℤ) * !![1, 0; Int.negSucc n, 1]) := by
            rw [hmul, Matrix.mul_one]
      _ = !![1, 0; Int.negSucc n, 1] := by rw [← Matrix.mul_assoc, hinv_mat, Matrix.one_mul]

/-- `𝒢` is a proper subgroup of `ESL_2(ℤ)` (`main.tex:252, 390`). -/
theorem torusFoliationSubgroup_ne_top : torusFoliationSubgroup ≠ ⊤ := by
  intro h
  have hmem : esl2Z_s ∈ torusFoliationSubgroup := by rw [h]; trivial
  rw [mem_torusFoliationSubgroup_iff, coe_esl2Z_s] at hmem; simp at hmem

@[simp]
theorem torusParallelRefl_sq : torusParallelRefl ^ 2 = 1 := by
  rw [sq]; apply esl_ext; rw [esl_mul_coe, coe_torusParallelRefl, esl_one_coe]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

@[simp]
theorem torusParallelRefl_inv : torusParallelRefl⁻¹ = torusParallelRefl :=
  inv_eq_of_mul_eq_one_right (by simpa [sq] using torusParallelRefl_sq)

@[simp]
theorem torusMeridianRefl_sq : torusMeridianRefl ^ 2 = 1 := reflectionMat_sq ℤ

@[simp]
theorem torusMeridianRefl_inv : torusMeridianRefl⁻¹ = torusMeridianRefl := reflectionMat_inv ℤ

theorem torusParallelRefl_mul_meridian :
    torusParallelRefl * torusMeridianRefl = torusMeridianRefl * torusParallelRefl := by
  apply esl_ext; rw [esl_mul_coe, esl_mul_coe, coe_torusParallelRefl, coe_torusMeridianRefl]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem torusMeridianRefl_conj_shift :
    torusMeridianRefl * torusShift * torusMeridianRefl⁻¹ = torusShift⁻¹ := by
  rw [eq_inv_iff_mul_eq_one]; apply esl_ext
  rw [torusMeridianRefl_inv, esl_mul_coe, esl_mul_coe, esl_mul_coe,
    coe_torusMeridianRefl, coe_torusShift, esl_one_coe]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem torusMeridianRefl_mul_shift_mul :
    torusMeridianRefl * torusShift * torusMeridianRefl = torusShift⁻¹ := by
  simpa [torusMeridianRefl_inv] using torusMeridianRefl_conj_shift

theorem torusParallelRefl_conj_shift :
    torusParallelRefl * torusShift * torusParallelRefl⁻¹ = torusShift⁻¹ := by
  rw [eq_inv_iff_mul_eq_one]; apply esl_ext
  rw [torusParallelRefl_inv, esl_mul_coe, esl_mul_coe, esl_mul_coe,
    coe_torusParallelRefl, coe_torusShift, esl_one_coe]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem torusParallelRefl_mul_shift_mul :
    torusParallelRefl * torusShift * torusParallelRefl = torusShift⁻¹ := by
  simpa [torusParallelRefl_inv] using torusParallelRefl_conj_shift

/-- The shift generator of `𝒢` has infinite order (in particular `torusShift ^ 2 ≠ 1`,
clarifying the typographical slip `t^2 = s^2 = e` at `main.tex:446`). -/
theorem torusShift_sq_ne_one : torusShift ^ 2 ≠ 1 := by
  intro h
  have h10 := congrArg (fun u : extendedSpecialLinearGroup (Fin 2) ℤ ↦
    (((u : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 1 0)) h
  have hpow' : (((torusShift ^ 2 : extendedSpecialLinearGroup (Fin 2) ℤ) : GL (Fin 2) ℤ) :
      Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; 2, 1] := by simpa using coe_torusShift_zpow 2
  rw [hpow', esl_one_coe] at h10; simp at h10

theorem orderOf_torusShift : orderOf torusShift = 0 := by
  rw [orderOf_eq_zero_iff, isOfFinOrder_iff_pow_eq_one]
  rintro ⟨n, hn, hpow⟩
  have h10 := congrArg (fun u : extendedSpecialLinearGroup (Fin 2) ℤ ↦
    (((u : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 1 0)) hpow
  have hz : (((torusShift ^ n : extendedSpecialLinearGroup (Fin 2) ℤ) : GL (Fin 2) ℤ) :
      Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; (n : ℤ), 1] := by
    simpa using coe_torusShift_zpow (n : ℤ)
  rw [hz, esl_one_coe] at h10
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)] at h10
  exact Nat.ne_of_gt hn (Int.ofNat_eq_zero.mp h10)

/-- The three generators `torusShift`, `torusParallelRefl`, `torusMeridianRefl` generate `𝒢`
(`main.tex:244-252, 393-446`). -/
theorem torusFoliationSubgroup_eq_closure :
    torusFoliationSubgroup =
      Subgroup.closure ({torusShift, torusParallelRefl, torusMeridianRefl} :
        Set (extendedSpecialLinearGroup (Fin 2) ℤ)) := by
  apply le_antisymm
  · intro g hg
    rcases (mem_torusFoliationSubgroup_iff_exists g).mp hg with ⟨m, ε, δ, hε, hδ, hmat⟩
    have hs : torusShift ∈ Subgroup.closure ({torusShift, torusParallelRefl, torusMeridianRefl} :
        Set (extendedSpecialLinearGroup (Fin 2) ℤ)) := Subgroup.subset_closure (by simp)
    have hp : torusParallelRefl ∈ Subgroup.closure
        ({torusShift, torusParallelRefl, torusMeridianRefl} :
          Set (extendedSpecialLinearGroup (Fin 2) ℤ)) := Subgroup.subset_closure (by simp)
    have hm : torusMeridianRefl ∈ Subgroup.closure
        ({torusShift, torusParallelRefl, torusMeridianRefl} :
          Set (extendedSpecialLinearGroup (Fin 2) ℤ)) := Subgroup.subset_closure (by simp)
    let d : extendedSpecialLinearGroup (Fin 2) ℤ :=
      (if ε = 1 then 1 else torusMeridianRefl) * (if δ = 1 then 1 else torusParallelRefl)
    have hd_mem : d ∈ Subgroup.closure ({torusShift, torusParallelRefl, torusMeridianRefl} :
        Set (extendedSpecialLinearGroup (Fin 2) ℤ)) := by
      dsimp only [d]
      exact mul_mem (by split_ifs <;> [exact one_mem _; exact hm])
        (by split_ifs <;> [exact one_mem _; exact hp])
    have hg_eq : g = torusShift ^ (m * ε) * d := by
      apply esl_ext; rw [hmat, esl_mul_coe, coe_torusShift_zpow]; dsimp only [d]
      rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl <;>
      · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [hg_eq]; exact mul_mem (zpow_mem hs (m * ε)) hd_mem
  · rw [Subgroup.closure_le]
    rintro x (rfl | rfl | rfl) <;> simp

private def multIntNegAut : MulAut (Multiplicative ℤ) where
  toFun x := x⁻¹
  invFun x := x⁻¹
  left_inv := inv_inv
  right_inv := inv_inv
  map_mul' a b := by rw [_root_.mul_inv_rev, mul_comm]

/-- Action of `C_2 × C_2` on `ℤ` in `𝒢 ≃* ℤ ⋊ (C_2 × C_2)`: each generator `(1, 0)` and `(0, 1)`
inverts `ℤ`, while their product `(1, 1)` acts trivially (`main.tex:409-442`). -/
def torusKleinAction :
    (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) →* MulAut (Multiplicative ℤ) where
  toFun p := if p.1 * p.2 = 1 then 1 else multIntNegAut
  map_one' := by simp
  map_mul' := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    have hsq : multIntNegAut * multIntNegAut = 1 := by ext x; exact inv_inv x
    rcases zmod2_cases a₁ with rfl | rfl <;> rcases zmod2_cases b₁ with rfl | rfl <;>
      rcases zmod2_cases a₂ with rfl | rfl <;> rcases zmod2_cases b₂ with rfl | rfl <;>
      simp [zmod2_one_mul_one, hsq]

private def kleinDiag (p : Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) :
    extendedSpecialLinearGroup (Fin 2) ℤ :=
  (if p.1 = 1 then 1 else torusMeridianRefl) * (if p.2 = 1 then 1 else torusParallelRefl)

private theorem coe_kleinDiag (p : Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) :
    ((kleinDiag p : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![if p.1 = 1 then (1 : ℤ) else -1, 0; 0, if p.2 = 1 then (1 : ℤ) else -1] := by
  rcases p with ⟨a, b⟩
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
  · ext i j; fin_cases i <;> fin_cases j <;> simp [kleinDiag, Matrix.mul_apply, Fin.sum_univ_two]

private def torusShiftHom : Multiplicative ℤ →* torusFoliationSubgroup where
  toFun k := ⟨torusShift ^ (Multiplicative.toAdd k), by
    rw [mem_torusFoliationSubgroup_iff, coe_torusShift_zpow]; simp⟩
  map_one' := Subtype.ext (zpow_zero _)
  map_mul' a b := Subtype.ext (by simp [_root_.zpow_add])

private def torusKleinHom :
    Multiplicative (ZMod 2) × Multiplicative (ZMod 2) →* torusFoliationSubgroup where
  toFun p := ⟨kleinDiag p, by rw [mem_torusFoliationSubgroup_iff, coe_kleinDiag]; simp⟩
  map_one' := Subtype.ext (esl_ext (by
    rw [coe_kleinDiag]; ext i j; fin_cases i <;> fin_cases j <;> simp))
  map_mul' := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ↦ Subtype.ext (esl_ext (by
    change ((kleinDiag ((a₁, b₁) * (a₂, b₂)) : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
      (((kleinDiag (a₁, b₁) * kleinDiag (a₂, b₂) : extendedSpecialLinearGroup (Fin 2) ℤ) :
        GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ)
    rw [esl_mul_coe, coe_kleinDiag, coe_kleinDiag, coe_kleinDiag]
    rcases zmod2_cases a₁ with rfl | rfl <;> rcases zmod2_cases b₁ with rfl | rfl <;>
      rcases zmod2_cases a₂ with rfl | rfl <;> rcases zmod2_cases b₂ with rfl | rfl <;>
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [zmod2_one_mul_one, Matrix.mul_apply, Fin.sum_univ_two]))

private def torusFoliationLiftHom :
    Multiplicative ℤ ⋊[torusKleinAction]
      (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) →* torusFoliationSubgroup :=
  SemidirectProduct.lift torusShiftHom torusKleinHom fun ⟨a, b⟩ ↦ by
    apply MonoidHom.ext; intro k
    apply Subtype.ext; apply esl_ext
    have hk_inv : (kleinDiag (a, b))⁻¹ = kleinDiag (a, b) := by
      apply inv_eq_of_mul_eq_one_right; apply esl_ext
      rw [esl_mul_coe, coe_kleinDiag, esl_one_coe]
      rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
      · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    change (((torusShift ^ (Multiplicative.toAdd (torusKleinAction (a, b) k)) :
        extendedSpecialLinearGroup (Fin 2) ℤ) : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
      (((kleinDiag (a, b) * torusShift ^ (Multiplicative.toAdd k) * (kleinDiag (a, b))⁻¹ :
        extendedSpecialLinearGroup (Fin 2) ℤ) : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ)
    rw [hk_inv, esl_mul_coe, esl_mul_coe, coe_torusShift_zpow, coe_torusShift_zpow, coe_kleinDiag]
    rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    · simp only [torusKleinAction, MonoidHom.coe_mk, OneHom.coe_mk, mul_one, one_mul,
        zmod2_one_mul_one, zmod2_one_ne_one, ↓reduceIte, MulAut.one_apply, multIntNegAut,
        MulEquiv.coe_mk, Equiv.coe_fn_mk, toAdd_inv]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem torusFoliationLiftHom_apply (k : Multiplicative ℤ)
    (p : Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) :
    torusFoliationLiftHom ⟨k, p⟩ = torusShiftHom k * torusKleinHom p := by
  rw [torusFoliationLiftHom, SemidirectProduct.mk_eq_inl_mul_inr, map_mul,
    SemidirectProduct.lift_inl, SemidirectProduct.lift_inr]

private def torusFoliationToSemidirect (g : torusFoliationSubgroup) :
    Multiplicative ℤ ⋊[torusKleinAction]
      (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) :=
  let M : Matrix (Fin 2) (Fin 2) ℤ := ((g.1 : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ)
  ⟨Multiplicative.ofAdd (M 1 0 * M 0 0),
    (if M 0 0 = 1 then 1 else Multiplicative.ofAdd (1 : ZMod 2),
     if M 1 1 = 1 then 1 else Multiplicative.ofAdd (1 : ZMod 2))⟩

private theorem torusFoliation_leftInverse :
    Function.LeftInverse torusFoliationToSemidirect torusFoliationLiftHom := by
  rintro ⟨k, ⟨a, b⟩⟩
  rw [torusFoliationLiftHom_apply]
  have hM : (((torusShiftHom k * torusKleinHom (a, b)).1 : GL (Fin 2) ℤ) :
      Matrix (Fin 2) (Fin 2) ℤ) =
      !![if a = 1 then (1 : ℤ) else -1, 0;
        Multiplicative.toAdd k * (if a = 1 then (1 : ℤ) else -1),
        if b = 1 then (1 : ℤ) else -1] := by
    change (((torusShift ^ (Multiplicative.toAdd k) * kleinDiag (a, b) :
      extendedSpecialLinearGroup (Fin 2) ℤ) : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) = _
    rw [esl_mul_coe, coe_torusShift_zpow, coe_kleinDiag]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  dsimp only [torusFoliationToSemidirect]
  rw [hM]
  apply SemidirectProduct.ext
  · rcases zmod2_cases a with rfl | rfl <;> simp
  · rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;> simp

private theorem torusFoliation_rightInverse :
    Function.RightInverse torusFoliationToSemidirect torusFoliationLiftHom := by
  intro g
  obtain ⟨m, ε, δ, hε, hδ, hmat⟩ := (mem_torusFoliationSubgroup_iff_exists g.1).mp g.2
  have h00 : ((g.1 : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = ε := by rw [hmat]; rfl
  have h10 : ((g.1 : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = m := by rw [hmat]; rfl
  have h11 : ((g.1 : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = δ := by rw [hmat]; rfl
  dsimp only [torusFoliationToSemidirect]
  rw [torusFoliationLiftHom_apply, h00, h10, h11]
  apply Subtype.ext; apply esl_ext
  change (((torusShift ^ (m * ε) *
      kleinDiag (if ε = 1 then 1 else Multiplicative.ofAdd 1,
        if δ = 1 then 1 else Multiplicative.ofAdd 1) :
      extendedSpecialLinearGroup (Fin 2) ℤ) : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
      ((g.1 : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ)
  rw [esl_mul_coe, coe_torusShift_zpow, coe_kleinDiag, hmat]
  rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl <;>
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Structural isomorphism `𝒢 ≃* ℤ ⋊ (C_2 × C_2)` (`main.tex:441-442`). -/
noncomputable def torusFoliationSubgroupEquivSemidirectProduct :
    torusFoliationSubgroup ≃*
      Multiplicative ℤ ⋊[torusKleinAction]
        (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) :=
  (MulEquiv.ofBijective torusFoliationLiftHom
    ⟨torusFoliation_leftInverse.injective, torusFoliation_rightInverse.surjective⟩).symm

end TorusFoliation

/-! ### Section 5: Extended Symplectic Group `ESp_2(R)` -/

section ExtendedSymplectic

variable (R : Type*) [CommRing R]

/-- The extended symplectic group `ESp_2(R)` of `2 × 2` matrices preserving the standard
symplectic form `J` up to sign (`main.tex:495-522`). -/
def extendedSymplecticGroup : Subgroup (GL (Fin 1 ⊕ Fin 1) R) where
  carrier := {g : GL (Fin 1 ⊕ Fin 1) R |
    ((g : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) R) * Matrix.J (Fin 1) R *
        (g : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) R)ᵀ = Matrix.J (Fin 1) R) ∨
    ((g : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) R) * Matrix.J (Fin 1) R *
        (g : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) R)ᵀ = -Matrix.J (Fin 1) R)}
  one_mem' := Or.inl (by simp)
  mul_mem' := by
    intro a b ha hb
    change ((a.1 * b.1) * Matrix.J (Fin 1) R * (a.1 * b.1)ᵀ = Matrix.J (Fin 1) R) ∨
      ((a.1 * b.1) * Matrix.J (Fin 1) R * (a.1 * b.1)ᵀ = -Matrix.J (Fin 1) R)
    have hrew : (a.1 * b.1) * Matrix.J (Fin 1) R * (a.1 * b.1)ᵀ =
        a.1 * (b.1 * Matrix.J (Fin 1) R * b.1ᵀ) * a.1ᵀ := by
      rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    rw [hrew]
    rcases hb with hb | hb
    · rw [hb]; exact ha
    · rw [hb, Matrix.mul_neg, Matrix.neg_mul]
      rcases ha with ha | ha
      · exact Or.inr (congrArg Neg.neg ha)
      · exact Or.inl (by rw [ha, neg_neg])
  inv_mem' := by
    intro a ha
    change ((a⁻¹ : GL (Fin 1 ⊕ Fin 1) R).1 * Matrix.J (Fin 1) R *
        (a⁻¹ : GL (Fin 1 ⊕ Fin 1) R).1ᵀ = Matrix.J (Fin 1) R) ∨
      ((a⁻¹ : GL (Fin 1 ⊕ Fin 1) R).1 * Matrix.J (Fin 1) R *
        (a⁻¹ : GL (Fin 1 ⊕ Fin 1) R).1ᵀ = -Matrix.J (Fin 1) R)
    have hl : (a⁻¹ : GL (Fin 1 ⊕ Fin 1) R).1 * a.1 = 1 := Units.inv_mul a
    have hr : a.1ᵀ * (a⁻¹ : GL (Fin 1 ⊕ Fin 1) R).1ᵀ = 1 := by
      rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
    have hstep : (a⁻¹ : GL (Fin 1 ⊕ Fin 1) R).1 * (a.1 * Matrix.J (Fin 1) R * a.1ᵀ) *
        (a⁻¹ : GL (Fin 1 ⊕ Fin 1) R).1ᵀ = Matrix.J (Fin 1) R := by
      calc (a⁻¹ : GL (Fin 1 ⊕ Fin 1) R).1 * (a.1 * Matrix.J (Fin 1) R * a.1ᵀ) *
            (a⁻¹ : GL (Fin 1 ⊕ Fin 1) R).1ᵀ
          = ((a⁻¹ : GL (Fin 1 ⊕ Fin 1) R).1 * a.1) * Matrix.J (Fin 1) R *
              (a.1ᵀ * (a⁻¹ : GL (Fin 1 ⊕ Fin 1) R).1ᵀ) := by simp only [Matrix.mul_assoc]
        _ = Matrix.J (Fin 1) R := by rw [hl, hr, Matrix.one_mul, Matrix.mul_one]
    rcases ha with ha | ha
    · left; rwa [ha] at hstep
    · right
      rw [ha, Matrix.mul_neg, Matrix.neg_mul] at hstep
      exact neg_eq_iff_eq_neg.mp hstep

theorem extendedSymplecticGroup_def :
    (extendedSymplecticGroup R : Set (GL (Fin 1 ⊕ Fin 1) R)) =
      {g : GL (Fin 1 ⊕ Fin 1) R |
        ((g : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) R) * Matrix.J (Fin 1) R *
            (g : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) R)ᵀ = Matrix.J (Fin 1) R) ∨
        ((g : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) R) * Matrix.J (Fin 1) R *
            (g : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) R)ᵀ = -Matrix.J (Fin 1) R)} := by rfl

end ExtendedSymplectic

section ExtendedSymplecticHelpers

variable {R : Type*} [CommRing R]

@[simp]
theorem mem_extendedSymplecticGroup_iff (g : GL (Fin 1 ⊕ Fin 1) R) :
    g ∈ extendedSymplecticGroup R ↔
      ((g : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) R) * Matrix.J (Fin 1) R *
          (g : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) R)ᵀ = Matrix.J (Fin 1) R) ∨
      ((g : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) R) * Matrix.J (Fin 1) R *
          (g : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) R)ᵀ = -Matrix.J (Fin 1) R) := by rfl

private theorem finSumFinEquiv_symm_zero :
    (finSumFinEquiv (m := 1) (n := 1)).symm 0 = Sum.inl 0 := by decide

private theorem finSumFinEquiv_symm_one :
    (finSumFinEquiv (m := 1) (n := 1)).symm 1 = Sum.inr 0 := by decide

private theorem det_finOneSum (M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) R) :
    M.det = M (Sum.inl 0) (Sum.inl 0) * M (Sum.inr 0) (Sum.inr 0) -
      M (Sum.inl 0) (Sum.inr 0) * M (Sum.inr 0) (Sum.inl 0) := by
  have hre : (Matrix.reindex finSumFinEquiv finSumFinEquiv M).det = M.det :=
    Matrix.det_reindex_self finSumFinEquiv M
  rw [← hre, Matrix.det_fin_two]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply,
    finSumFinEquiv_symm_zero, finSumFinEquiv_symm_one]

private theorem mul_J_mul_transpose_eq_det_smul_J
    (M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) R) :
    M * Matrix.J (Fin 1) R * Mᵀ = M.det • Matrix.J (Fin 1) R := by
  rw [det_finOneSum]; ext i j
  rcases i with i | i <;> rcases j with j | j <;>
  · rw [Fin.eq_zero i, Fin.eq_zero j]
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one, Matrix.J,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.one_apply_eq, Matrix.neg_apply,
      Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul]
    ring

private theorem smul_J_eq_iff (c d : R) :
    c • Matrix.J (Fin 1) R = d • Matrix.J (Fin 1) R ↔ c = d :=
  ⟨fun h ↦ by simpa [Matrix.J] using congrFun (congrFun h (Sum.inl 0)) (Sum.inr 0),
    fun h ↦ by rw [h]⟩

end ExtendedSymplecticHelpers

section ExtendedSymplectic

variable (R : Type*) [CommRing R]

/-- Over any commutative ring `R`, `ESp_2(R) = ESL_{Fin 1 ⊕ Fin 1}(R)` (`main.tex:501-515`). -/
theorem extendedSymplecticGroup_eq_extendedSpecialLinearGroup :
    extendedSymplecticGroup R = extendedSpecialLinearGroup (Fin 1 ⊕ Fin 1) R := by
  ext g
  simp only [mem_extendedSymplecticGroup_iff, mem_extendedSpecialLinearGroup_iff,
    Matrix.GeneralLinearGroup.val_det_apply, mul_J_mul_transpose_eq_det_smul_J]
  have h1 : (g : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) R).det • Matrix.J (Fin 1) R =
      Matrix.J (Fin 1) R ↔ (g : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) R).det = 1 := by
    simpa using smul_J_eq_iff (R := R) (g : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) R).det 1
  have h2 : (g : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) R).det • Matrix.J (Fin 1) R =
      -Matrix.J (Fin 1) R ↔ (g : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) R).det = -1 := by
    simpa using smul_J_eq_iff (R := R) (g : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) R).det (-1)
  rw [h1, h2]

/-- Canonical isomorphism `Sp_2(R) ≃* SL_2(R)` via `finSumFinEquiv`. -/
def symplecticGroupFinOneEquivSL2 :
    Matrix.symplecticGroup (Fin 1) R ≃* Matrix.SpecialLinearGroup (Fin 2) R where
  toFun A :=
    ⟨Matrix.reindexRingEquiv R (finSumFinEquiv (m := 1) (n := 1))
      (A : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) R), by
      rw [Matrix.coe_reindexRingEquiv, Matrix.det_reindex_self]
      exact SymplecticGroup.det_eq_one A.2⟩
  invFun A :=
    ⟨Matrix.reindexRingEquiv R (finSumFinEquiv (m := 1) (n := 1)).symm
      (A : Matrix (Fin 2) (Fin 2) R), by
      rw [SymplecticGroup.mem_iff, mul_J_mul_transpose_eq_det_smul_J,
        Matrix.coe_reindexRingEquiv, Matrix.det_reindex_self, A.2, one_smul]⟩
  left_inv A := by apply Subtype.ext; simp [Matrix.coe_reindexRingEquiv]
  right_inv A := by apply Subtype.ext; simp [Matrix.coe_reindexRingEquiv]
  map_mul' A B := Subtype.ext
    (map_mul (Matrix.reindexRingEquiv R (finSumFinEquiv (m := 1) (n := 1))) A.1 B.1)

/-- Canonical isomorphism `ESp_2(R) ≃* ESL_2(R)` via `finSumFinEquiv`. -/
def extendedSymplecticGroupEquivESL2 :
    extendedSymplecticGroup R ≃* extendedSpecialLinearGroup (Fin 2) R where
  toFun g :=
    ⟨Units.map (Matrix.reindexRingEquiv R (finSumFinEquiv (m := 1) (n := 1))).toMonoidHom g.1, by
      have hg : g.1 ∈ extendedSpecialLinearGroup (Fin 1 ⊕ Fin 1) R := by
        rw [← extendedSymplecticGroup_eq_extendedSpecialLinearGroup]; exact g.2
      rw [mem_extendedSpecialLinearGroup_iff, Matrix.GeneralLinearGroup.val_det_apply] at hg ⊢
      simpa [Matrix.coe_reindexRingEquiv, Matrix.det_reindex_self] using hg⟩
  invFun g :=
    ⟨Units.map (Matrix.reindexRingEquiv R (finSumFinEquiv (m := 1) (n := 1)).symm).toMonoidHom g.1,
      by
        rw [extendedSymplecticGroup_eq_extendedSpecialLinearGroup,
          mem_extendedSpecialLinearGroup_iff, Matrix.GeneralLinearGroup.val_det_apply]
        simpa [Matrix.coe_reindexRingEquiv, Matrix.det_reindex_self] using
          det_coe_eq_one_or_neg_one g⟩
  left_inv g := Subtype.ext (Units.ext (by
    change Matrix.reindexRingEquiv R (finSumFinEquiv (m := 1) (n := 1)).symm
      (Matrix.reindexRingEquiv R (finSumFinEquiv (m := 1) (n := 1)) g.1.1) = g.1.1
    simp [Matrix.coe_reindexRingEquiv]))
  right_inv g := esl_ext (by
    change Matrix.reindexRingEquiv R (finSumFinEquiv (m := 1) (n := 1))
      (Matrix.reindexRingEquiv R (finSumFinEquiv (m := 1) (n := 1)).symm g.1.1) = g.1.1
    simp [Matrix.coe_reindexRingEquiv])
  map_mul' a b := esl_ext
    (map_mul (Matrix.reindexRingEquiv R (finSumFinEquiv (m := 1) (n := 1))) a.1.1 b.1.1)

/-- Reflection conjugation action `C_2 →* MulAut (Sp_2(R))` transported from `SL_2(R)`. -/
def symplecticReflectionConjHom :
    Multiplicative (ZMod 2) →* MulAut (Matrix.symplecticGroup (Fin 1) R) where
  toFun c :=
    ((symplecticGroupFinOneEquivSL2 R).trans (reflectionConjHom R c)).trans
      (symplecticGroupFinOneEquivSL2 R).symm
  map_one' := by ext A; simp
  map_mul' a b := by ext A; simp [MulEquiv.trans_apply]

/-- Semidirect product decomposition `ESp_2(R) ≃* Sp_2(R) ⋊ C_2` for every commutative ring `R`
with `(2 : R) ≠ 0`, covering `ℝ`, `ℤ`, and `ZMod d` (`main.tex:501-516`). -/
noncomputable def extendedSymplecticGroupEquivSemidirectProduct (h2 : (2 : R) ≠ 0) :
    extendedSymplecticGroup R ≃*
      Matrix.symplecticGroup (Fin 1) R ⋊[symplecticReflectionConjHom R]
        Multiplicative (ZMod 2) :=
  (extendedSymplecticGroupEquivESL2 R).trans <|
    (extendedSL2EquivSemidirectProduct R h2).trans
      { toFun := fun p ↦ ⟨(symplecticGroupFinOneEquivSL2 R).symm p.left, p.right⟩
        invFun := fun p ↦ ⟨symplecticGroupFinOneEquivSL2 R p.left, p.right⟩
        left_inv := fun ⟨_, _⟩ ↦ SemidirectProduct.ext (by simp) rfl
        right_inv := fun ⟨_, _⟩ ↦ SemidirectProduct.ext (by simp) rfl
        map_mul' := fun ⟨A, c⟩ ⟨B, d⟩ ↦ SemidirectProduct.ext (by
          change (symplecticGroupFinOneEquivSL2 R).symm (A * reflectionConjHom R c B) =
            (symplecticGroupFinOneEquivSL2 R).symm A *
              symplecticReflectionConjHom R c ((symplecticGroupFinOneEquivSL2 R).symm B)
          simp [symplecticReflectionConjHom]) rfl }

end ExtendedSymplectic

end Papers.arxiv_2307_13873

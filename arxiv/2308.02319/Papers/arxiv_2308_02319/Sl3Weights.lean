module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walter Bridges, Kathrin Bringmann, Johann
   Franke, "On the number of irreducible representations of $\mathfrak{su}(3)$",
   arXiv:2308.02319, https://arxiv.org/abs/2308.02319, DOI:
   https://doi.org/10.4064/aa230813-9-4. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.CartanCriterion
public import Mathlib.Algebra.Lie.Weights.RootSystem
public import Mathlib.LinearAlgebra.RootSystem.Base
public import TauCeti.Algebra.Lie.GeneralLinear.Radical
public import TauCeti.Algebra.Lie.HighestWeight.Basic
public import TauCeti.Algebra.Lie.HighestWeight.FiniteDimensional
public import TauCeti.Algebra.Lie.SpecialLinear.Character
public import TauCeti.Algebra.Lie.SpecialLinear.Diagonal
public import TauCeti.LinearAlgebra.RootSystem.Positive
import TauCeti.Algebra.Lie.HighestWeight.Irreducible
import TauCeti.Algebra.Lie.HighestWeight.Weight.Lattice
import TauCeti.Algebra.Lie.HighestWeight.Weyl.Dimension
import TauCeti.Algebra.Lie.Sl2.Basic
import TauCeti.Algebra.Lie.SpecialLinear.Root.Basis
import TauCeti.Algebra.Lie.Weights.Basis
import TauCeti.Algebra.Lie.Weights.WeightLattice
import TauCeti.LinearAlgebra.RootSystem.Weyl.Vector

/-!
# Highest-weight theory and Weyl dimension formula for $\mathfrak{sl}_3$

This module develops the root system, positive base, dominant integral weights, Weyl dimension
formula, and classification of finite-dimensional irreducible modules for
`LieAlgebra.SpecialLinear.sl (Fin 3) K` relative to the diagonal Cartan subalgebra
`TauCeti.specialLinearDiagonalCartan 2 K`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2308_02319.instIsTriangularizableSlThreeDiagonalCartan`: triangularizability of
  `sl (Fin 3) K` for the diagonal Cartan subalgebra over any field.
- `Papers.arxiv_2308_02319.slThreeRoot01`, `Papers.arxiv_2308_02319.slThreeRoot12`,
  `Papers.arxiv_2308_02319.slThreeRoot02`: the three positive root weights and
  `Papers.arxiv_2308_02319.eq_slThreeRoot_of_isNonZero` classifying all six roots.
- `Papers.arxiv_2308_02319.slThreeRoot01Idx`, `Papers.arxiv_2308_02319.slThreeRoot12Idx`,
  `Papers.arxiv_2308_02319.slThreeRoot02Idx` and `coroot_slThreeRoot01`,
  `coroot_slThreeRoot12`, `coroot_slThreeRoot02`: root indices and explicit coroots.
- `Papers.arxiv_2308_02319.slThreePositiveBase` and `posRootsFinset_slThreePositiveBase`: the
  positive base `{α₀₁, α₁₂}` and positive root finset `{α₀₁, α₁₂, α₀₂}`.
- `Papers.arxiv_2308_02319.isDominantIntegral_slThreePositiveBase_iff`,
  `Papers.arxiv_2308_02319.finrank_irreducibleQuotient_slThree`, and
  `Papers.arxiv_2308_02319.existsUnique_equiv_irreducibleQuotient_slThree`: dominant integral
  parameterization, the $\mathfrak{sl}_3$ Weyl dimension formula
  $(m_0 + 1)(m_1 + 1)(m_0 + m_1 + 2)/2$, and highest-weight classification.
-/

public section

namespace Papers.arxiv_2308_02319

open LieAlgebra LieModule Module TauCeti

section Field

variable {K : Type*} [Field K]

/-- The adjoint action of the diagonal Cartan subalgebra `specialLinearDiagonalCartan 2 K` on
`sl (Fin 3) K` is triangularizable over every field, via `specialLinearRootBasis 2 K`. -/
scoped instance instIsTriangularizableSlThreeDiagonalCartan :
    LieModule.IsTriangularizable K (specialLinearDiagonalCartan 2 K)
      (SpecialLinear.sl (Fin 3) K) :=
  (specialLinearRootBasis 2 K).isTriangularizable_of_weight_basis fun p h ↦
    lie_specialLinearDiagonalCartan_specialLinearRootBasis h p

/-- Triangularizability of `sl (Fin (2 + 1)) K` under `specialLinearDiagonalCartan 2 K`,
matching the unreduced `Fin (2 + 1)` index type of `specialLinearDiagonalCartan 2 K`. -/
scoped instance instIsTriangularizableSlTwoAddOneDiagonalCartan :
    LieModule.IsTriangularizable K (specialLinearDiagonalCartan 2 K)
      (SpecialLinear.sl (Fin (2 + 1)) K) :=
  instIsTriangularizableSlThreeDiagonalCartan

variable (K) in
/-- Helper constructing the root weight `εᵢ - εⱼ` of `sl (Fin 3) K` for `i ≠ j`. -/
private noncomputable def slThreeWeightOf (i j : Fin 3) (hij : i ≠ j) :
    Weight K (specialLinearDiagonalCartan 2 K) (SpecialLinear.sl (Fin 3) K) where
  toFun := ⇑(specialLinearEpsilon 2 K i - specialLinearEpsilon 2 K j)
  genWeightSpace_ne_bot' :=
    ((specialLinearRootBasis 2 K).genWeightSpace_ne_bot_iff_of_weight_basis
      (fun p h ↦ lie_specialLinearDiagonalCartan_specialLinearRootBasis h p) _).mpr
      ⟨.inr ⟨(i, j), hij⟩, by simp⟩

private theorem slThreeWeightOf_apply (i j : Fin 3) (hij : i ≠ j)
    (x : specialLinearDiagonalCartan 2 K) :
    slThreeWeightOf K i j hij x =
      (x : Matrix (Fin 3) (Fin 3) K) i i - (x : Matrix (Fin 3) (Fin 3) K) j j := by
  rw [slThreeWeightOf]
  change (specialLinearEpsilon 2 K i - specialLinearEpsilon 2 K j) x = _
  rw [LinearMap.sub_apply, specialLinearEpsilon_apply, specialLinearEpsilon_apply]

private theorem single_mem_rootSpace_slThreeWeightOf {i j : Fin 3} (hij : i ≠ j) (c : K) :
    SpecialLinear.single i j hij c ∈
      rootSpace (specialLinearDiagonalCartan 2 K) (slThreeWeightOf K i j hij) := by
  refine weightSpace_le_genWeightSpace _ _ ((mem_weightSpace _ _).mpr fun x ↦ ?_)
  rw [LieSubalgebra.coe_bracket_of_module,
    SpecialLinear.lie_single_of_isDiag ((mem_specialLinearDiagonalCartan_iff 2 K x).mp x.2),
    slThreeWeightOf_apply]

private theorem single_neg_mem_rootSpace_slThreeWeightOf {i j : Fin 3} (hij : i ≠ j) (c : K) :
    SpecialLinear.single j i hij.symm c ∈
      rootSpace (specialLinearDiagonalCartan 2 K) (-slThreeWeightOf K i j hij) := by
  refine weightSpace_le_genWeightSpace _ _ ((mem_weightSpace _ _).mpr fun x ↦ ?_)
  rw [LieSubalgebra.coe_bracket_of_module,
    SpecialLinear.lie_single_of_isDiag ((mem_specialLinearDiagonalCartan_iff 2 K x).mp x.2)]
  congr 1
  rw [Pi.neg_apply, slThreeWeightOf_apply, neg_sub]

variable (K) in
/-- The first simple root weight `α₀₁ = ε₀ - ε₁` of `sl (Fin 3) K`. -/
noncomputable def slThreeRoot01 :
    Weight K (specialLinearDiagonalCartan 2 K) (SpecialLinear.sl (Fin 3) K) :=
  slThreeWeightOf K 0 1 (by decide)

variable (K) in
/-- The second simple root weight `α₁₂ = ε₁ - ε₂` of `sl (Fin 3) K`. -/
noncomputable def slThreeRoot12 :
    Weight K (specialLinearDiagonalCartan 2 K) (SpecialLinear.sl (Fin 3) K) :=
  slThreeWeightOf K 1 2 (by decide)

variable (K) in
/-- The highest root weight `α₀₂ = ε₀ - ε₂` of `sl (Fin 3) K`. -/
noncomputable def slThreeRoot02 :
    Weight K (specialLinearDiagonalCartan 2 K) (SpecialLinear.sl (Fin 3) K) :=
  slThreeWeightOf K 0 2 (by decide)

@[simp]
theorem slThreeRoot01_apply (x : specialLinearDiagonalCartan 2 K) :
    slThreeRoot01 K x =
      (x : Matrix (Fin 3) (Fin 3) K) 0 0 - (x : Matrix (Fin 3) (Fin 3) K) 1 1 := by
  rw [slThreeRoot01, slThreeWeightOf_apply]

@[simp]
theorem slThreeRoot12_apply (x : specialLinearDiagonalCartan 2 K) :
    slThreeRoot12 K x =
      (x : Matrix (Fin 3) (Fin 3) K) 1 1 - (x : Matrix (Fin 3) (Fin 3) K) 2 2 := by
  rw [slThreeRoot12, slThreeWeightOf_apply]

@[simp]
theorem slThreeRoot02_apply (x : specialLinearDiagonalCartan 2 K) :
    slThreeRoot02 K x =
      (x : Matrix (Fin 3) (Fin 3) K) 0 0 - (x : Matrix (Fin 3) (Fin 3) K) 2 2 := by
  rw [slThreeRoot02, slThreeWeightOf_apply]

private theorem slThreeDiagonalCartanBasis_val (i : Fin 2) (a : Fin 3) :
    ((specialLinearDiagonalCartanBasis 2 K i : specialLinearDiagonalCartan 2 K) :
      Matrix (Fin 3) (Fin 3) K) a a =
      (if a = i.castSucc then 1 else 0) - if a = i.succ then 1 else 0 := by
  have h := congrArg (fun X : SpecialLinear.sl (Fin 3) K ↦ X.val a a)
    (specialLinearDiagonalCartanBasis_apply 2 K i)
  rw [SpecialLinear.val_singleSubSingle, Matrix.sub_apply, Matrix.single_apply,
    Matrix.single_apply] at h
  simpa [eq_comm] using h

theorem slThreeRoot01_basis_zero :
    slThreeRoot01 K (specialLinearDiagonalCartanBasis 2 K 0) = 2 := by
  rw [slThreeRoot01_apply, slThreeDiagonalCartanBasis_val, slThreeDiagonalCartanBasis_val]
  norm_num

theorem slThreeRoot01_basis_one :
    slThreeRoot01 K (specialLinearDiagonalCartanBasis 2 K 1) = -1 := by
  rw [slThreeRoot01_apply, slThreeDiagonalCartanBasis_val, slThreeDiagonalCartanBasis_val]
  norm_num

theorem slThreeRoot12_basis_zero :
    slThreeRoot12 K (specialLinearDiagonalCartanBasis 2 K 0) = -1 := by
  rw [slThreeRoot12_apply, slThreeDiagonalCartanBasis_val, slThreeDiagonalCartanBasis_val]
  norm_num

theorem slThreeRoot12_basis_one :
    slThreeRoot12 K (specialLinearDiagonalCartanBasis 2 K 1) = 2 := by
  rw [slThreeRoot12_apply, slThreeDiagonalCartanBasis_val, slThreeDiagonalCartanBasis_val]
  norm_num

theorem slThreeRoot02_basis_zero :
    slThreeRoot02 K (specialLinearDiagonalCartanBasis 2 K 0) = 1 := by
  rw [slThreeRoot02_apply, slThreeDiagonalCartanBasis_val, slThreeDiagonalCartanBasis_val]
  norm_num

theorem slThreeRoot02_basis_one :
    slThreeRoot02 K (specialLinearDiagonalCartanBasis 2 K 1) = 1 := by
  rw [slThreeRoot02_apply, slThreeDiagonalCartanBasis_val, slThreeDiagonalCartanBasis_val]
  norm_num

/-- `α₀₁` is a nonzero weight (root) of `sl (Fin 3) K` over every field. -/
theorem slThreeRoot01_isNonZero : (slThreeRoot01 K).IsNonZero := fun h ↦ by
  have h1 := congrFun h (specialLinearDiagonalCartanBasis 2 K 1)
  rw [slThreeRoot01_basis_one, Pi.zero_apply] at h1
  exact neg_ne_zero.mpr one_ne_zero h1

/-- `α₁₂` is a nonzero weight (root) of `sl (Fin 3) K` over every field. -/
theorem slThreeRoot12_isNonZero : (slThreeRoot12 K).IsNonZero := fun h ↦ by
  have h0 := congrFun h (specialLinearDiagonalCartanBasis 2 K 0)
  rw [slThreeRoot12_basis_zero, Pi.zero_apply] at h0
  exact neg_ne_zero.mpr one_ne_zero h0

/-- `α₀₂` is a nonzero weight (root) of `sl (Fin 3) K` over every field. -/
theorem slThreeRoot02_isNonZero : (slThreeRoot02 K).IsNonZero := fun h ↦ by
  have h0 := congrFun h (specialLinearDiagonalCartanBasis 2 K 0)
  rw [slThreeRoot02_basis_zero, Pi.zero_apply] at h0
  exact one_ne_zero h0

end Field

section CharZero

variable {K : Type*} [Field K] [CharZero K]

/-- The linear functional underlying `slThreeRoot01 K` is `ε₀ - ε₁`. -/
theorem toLinear_slThreeRoot01 :
    (slThreeRoot01 K).toLinear = specialLinearEpsilon 2 K 0 - specialLinearEpsilon 2 K 1 := by
  ext x
  rw [Weight.toLinear_apply, slThreeRoot01_apply, LinearMap.sub_apply,
    specialLinearEpsilon_apply, specialLinearEpsilon_apply]

/-- The linear functional underlying `slThreeRoot12 K` is `ε₁ - ε₂`. -/
theorem toLinear_slThreeRoot12 :
    (slThreeRoot12 K).toLinear = specialLinearEpsilon 2 K 1 - specialLinearEpsilon 2 K 2 := by
  ext x
  rw [Weight.toLinear_apply, slThreeRoot12_apply, LinearMap.sub_apply,
    specialLinearEpsilon_apply, specialLinearEpsilon_apply]

/-- The linear functional underlying `slThreeRoot02 K` is `ε₀ - ε₂`. -/
theorem toLinear_slThreeRoot02 :
    (slThreeRoot02 K).toLinear = specialLinearEpsilon 2 K 0 - specialLinearEpsilon 2 K 2 := by
  ext x
  rw [Weight.toLinear_apply, slThreeRoot02_apply, LinearMap.sub_apply,
    specialLinearEpsilon_apply, specialLinearEpsilon_apply]

/-- `α₀₂ = α₀₁ + α₁₂` as linear functionals on the diagonal Cartan subalgebra. -/
theorem toLinear_slThreeRoot02_eq_add :
    (slThreeRoot02 K).toLinear = (slThreeRoot01 K).toLinear + (slThreeRoot12 K).toLinear := by
  ext x
  simp only [LinearMap.add_apply, Weight.toLinear_apply, slThreeRoot02_apply,
    slThreeRoot01_apply, slThreeRoot12_apply]
  ring

/-- Classification of the six nonzero weights of `sl (Fin 3) K` under the diagonal Cartan
subalgebra: every nonzero weight is `±α₀₁`, `±α₁₂`, or `±α₀₂`. -/
theorem eq_slThreeRoot_of_isNonZero
    {χ : Weight K (specialLinearDiagonalCartan 2 K) (SpecialLinear.sl (Fin 3) K)}
    (hχ : χ.IsNonZero) :
    χ = slThreeRoot01 K ∨ χ = slThreeRoot12 K ∨ χ = slThreeRoot02 K ∨
      χ = -slThreeRoot01 K ∨ χ = -slThreeRoot12 K ∨ χ = -slThreeRoot02 K := by
  obtain ⟨p, hp⟩ := ((specialLinearRootBasis 2 K).genWeightSpace_ne_bot_iff_of_weight_basis
    (fun q h ↦ lie_specialLinearDiagonalCartan_specialLinearRootBasis h q)
    (χ : specialLinearDiagonalCartan 2 K → K)).mp χ.genWeightSpace_ne_bot
  rcases p with i | ⟨⟨a, b⟩, hab⟩
  · exfalso
    apply hχ
    ext x
    have hx := congrFun hp x
    simpa only [specialLinearRootBasisWeight_inl, LinearMap.zero_apply, Pi.zero_apply]
      using hx.symm
  · have hχ_apply : ∀ x, χ x =
        (x : Matrix (Fin 3) (Fin 3) K) a a - (x : Matrix (Fin 3) (Fin 3) K) b b := fun x ↦ by
      have hx := congrFun hp x
      simpa only [specialLinearRootBasisWeight_inr, LinearMap.sub_apply,
        specialLinearEpsilon_apply] using hx.symm
    fin_cases a <;> fin_cases b <;> simp at hab
    · exact .inl (Weight.ext fun x ↦ by simp [hχ_apply])
    · exact .inr <| .inr <| .inl (Weight.ext fun x ↦ by simp [hχ_apply])
    · exact .inr <| .inr <| .inr <| .inl
        (Weight.ext fun x ↦ by simp [hχ_apply, Weight.coe_neg, neg_sub])
    · exact .inr <| .inl (Weight.ext fun x ↦ by simp [hχ_apply])
    · exact .inr <| .inr <| .inr <| .inr <| .inr
        (Weight.ext fun x ↦ by simp [hχ_apply, Weight.coe_neg, neg_sub])
    · exact .inr <| .inr <| .inr <| .inr <| .inl
        (Weight.ext fun x ↦ by simp [hχ_apply, Weight.coe_neg, neg_sub])

variable (K) in
/-- The root index of `α₀₁ = ε₀ - ε₁` in `LieSubalgebra.root`. -/
noncomputable def slThreeRoot01Idx :
    (LieSubalgebra.root : Finset
      (Weight K (specialLinearDiagonalCartan 2 K) (SpecialLinear.sl (Fin 3) K))) :=
  ⟨slThreeRoot01 K, by simpa [LieSubalgebra.root] using slThreeRoot01_isNonZero⟩

variable (K) in
/-- The root index of `α₁₂ = ε₁ - ε₂` in `LieSubalgebra.root`. -/
noncomputable def slThreeRoot12Idx :
    (LieSubalgebra.root : Finset
      (Weight K (specialLinearDiagonalCartan 2 K) (SpecialLinear.sl (Fin 3) K))) :=
  ⟨slThreeRoot12 K, by simpa [LieSubalgebra.root] using slThreeRoot12_isNonZero⟩

variable (K) in
/-- The root index of `α₀₂ = ε₀ - ε₂` in `LieSubalgebra.root`. -/
noncomputable def slThreeRoot02Idx :
    (LieSubalgebra.root : Finset
      (Weight K (specialLinearDiagonalCartan 2 K) (SpecialLinear.sl (Fin 3) K))) :=
  ⟨slThreeRoot02 K, by simpa [LieSubalgebra.root] using slThreeRoot02_isNonZero⟩

omit [CharZero K] in
@[simp]
theorem coe_slThreeRoot01Idx :
    (slThreeRoot01Idx K :
      Weight K (specialLinearDiagonalCartan 2 K) (SpecialLinear.sl (Fin 3) K)) =
      slThreeRoot01 K := by
  rw [slThreeRoot01Idx]

omit [CharZero K] in
@[simp]
theorem coe_slThreeRoot12Idx :
    (slThreeRoot12Idx K :
      Weight K (specialLinearDiagonalCartan 2 K) (SpecialLinear.sl (Fin 3) K)) =
      slThreeRoot12 K := by
  rw [slThreeRoot12Idx]

omit [CharZero K] in
@[simp]
theorem coe_slThreeRoot02Idx :
    (slThreeRoot02Idx K :
      Weight K (specialLinearDiagonalCartan 2 K) (SpecialLinear.sl (Fin 3) K)) =
      slThreeRoot02 K := by
  rw [slThreeRoot02Idx]

/-- The positive root indices `α₀₁` and `α₁₂` are distinct. -/
theorem slThreeRoot01Idx_ne_slThreeRoot12Idx :
    slThreeRoot01Idx K ≠ slThreeRoot12Idx K := by
  intro h
  have hv := congrArg (fun i : (LieSubalgebra.root : Finset (Weight K
    (specialLinearDiagonalCartan 2 K) (SpecialLinear.sl (Fin 3) K))) ↦
      (i : Weight K (specialLinearDiagonalCartan 2 K) (SpecialLinear.sl (Fin 3) K))
        (specialLinearDiagonalCartanBasis 2 K 0)) h
  rw [coe_slThreeRoot01Idx, coe_slThreeRoot12Idx, slThreeRoot01_basis_zero,
    slThreeRoot12_basis_zero] at hv
  have h3 : (3 : K) = 0 := by linear_combination hv
  exact absurd h3 (by norm_num)

/-- The positive root indices `α₀₁` and `α₀₂` are distinct. -/
theorem slThreeRoot01Idx_ne_slThreeRoot02Idx :
    slThreeRoot01Idx K ≠ slThreeRoot02Idx K := by
  intro h
  have hv := congrArg (fun i : (LieSubalgebra.root : Finset (Weight K
    (specialLinearDiagonalCartan 2 K) (SpecialLinear.sl (Fin 3) K))) ↦
      (i : Weight K (specialLinearDiagonalCartan 2 K) (SpecialLinear.sl (Fin 3) K))
        (specialLinearDiagonalCartanBasis 2 K 0)) h
  rw [coe_slThreeRoot01Idx, coe_slThreeRoot02Idx, slThreeRoot01_basis_zero,
    slThreeRoot02_basis_zero] at hv
  have h1 : (1 : K) = 0 := by linear_combination hv
  exact one_ne_zero h1

/-- The positive root indices `α₁₂` and `α₀₂` are distinct. -/
theorem slThreeRoot12Idx_ne_slThreeRoot02Idx :
    slThreeRoot12Idx K ≠ slThreeRoot02Idx K := by
  intro h
  have hv := congrArg (fun i : (LieSubalgebra.root : Finset (Weight K
    (specialLinearDiagonalCartan 2 K) (SpecialLinear.sl (Fin 3) K))) ↦
      (i : Weight K (specialLinearDiagonalCartan 2 K) (SpecialLinear.sl (Fin 3) K))
        (specialLinearDiagonalCartanBasis 2 K 0)) h
  rw [coe_slThreeRoot12Idx, coe_slThreeRoot02Idx, slThreeRoot12_basis_zero,
    slThreeRoot02_basis_zero] at hv
  have h2 : (2 : K) = 0 := by linear_combination -hv
  exact two_ne_zero h2

/-- The coroot of `α₀₁` is the first simple coroot basis vector `E₀₀ - E₁₁`. -/
@[simp]
theorem coroot_slThreeRoot01 :
    IsKilling.coroot (slThreeRoot01 K) = specialLinearDiagonalCartanBasis 2 K 0 := by
  apply Subtype.ext
  rw [specialLinearDiagonalCartanBasis_apply 2 K 0]
  exact ((isSl2Triple_single (R := K) (by decide : (0 : Fin 3) ≠ 1)).h_eq_coroot
    slThreeRoot01_isNonZero
    (single_mem_rootSpace_slThreeWeightOf (by decide : (0 : Fin 3) ≠ 1) 1)
    (single_neg_mem_rootSpace_slThreeWeightOf (by decide : (0 : Fin 3) ≠ 1) 1)).symm

/-- The coroot of `α₁₂` is the second simple coroot basis vector `E₁₁ - E₂₂`. -/
@[simp]
theorem coroot_slThreeRoot12 :
    IsKilling.coroot (slThreeRoot12 K) = specialLinearDiagonalCartanBasis 2 K 1 := by
  apply Subtype.ext
  rw [specialLinearDiagonalCartanBasis_apply 2 K 1]
  exact ((isSl2Triple_single (R := K) (by decide : (1 : Fin 3) ≠ 2)).h_eq_coroot
    slThreeRoot12_isNonZero
    (single_mem_rootSpace_slThreeWeightOf (by decide : (1 : Fin 3) ≠ 2) 1)
    (single_neg_mem_rootSpace_slThreeWeightOf (by decide : (1 : Fin 3) ≠ 2) 1)).symm

omit [CharZero K] in
variable (K) in
private theorem coe_basis_zero_add_one :
    ((specialLinearDiagonalCartanBasis 2 K 0 +
        specialLinearDiagonalCartanBasis 2 K 1 :
          specialLinearDiagonalCartan 2 K) : SpecialLinear.sl (Fin 3) K) =
      SpecialLinear.singleSubSingle (0 : Fin 3) 2 1 := by
  apply Subtype.ext
  change ((specialLinearDiagonalCartanBasis 2 K 0 : specialLinearDiagonalCartan 2 K) :
      SpecialLinear.sl (Fin 3) K).val +
    ((specialLinearDiagonalCartanBasis 2 K 1 : specialLinearDiagonalCartan 2 K) :
      SpecialLinear.sl (Fin 3) K).val = _
  rw [specialLinearDiagonalCartanBasis_apply 2 K 0,
    specialLinearDiagonalCartanBasis_apply 2 K 1]
  ext a b
  simp only [Matrix.add_apply, SpecialLinear.val_singleSubSingle]
  fin_cases a <;> fin_cases b <;> simp

/-- The coroot of `α₀₂` is the sum `h₀ + h₁ = E₀₀ - E₂₂` of the two simple coroots. -/
@[simp]
theorem coroot_slThreeRoot02 :
    IsKilling.coroot (slThreeRoot02 K) =
      specialLinearDiagonalCartanBasis 2 K 0 + specialLinearDiagonalCartanBasis 2 K 1 := by
  apply Subtype.ext
  rw [coe_basis_zero_add_one]
  exact ((isSl2Triple_single (R := K) (by decide : (0 : Fin 3) ≠ 2)).h_eq_coroot
    slThreeRoot02_isNonZero
    (single_mem_rootSpace_slThreeWeightOf (by decide : (0 : Fin 3) ≠ 2) 1)
    (single_neg_mem_rootSpace_slThreeWeightOf (by decide : (0 : Fin 3) ≠ 2) 1)).symm

/-- Coercing the coroot of `α₀₁` to `sl (Fin 3) K` yields `E₀₀ - E₁₁`. -/
theorem coe_coroot_slThreeRoot01 :
    ((IsKilling.coroot (slThreeRoot01 K) : specialLinearDiagonalCartan 2 K) :
      SpecialLinear.sl (Fin 3) K) = SpecialLinear.singleSubSingle (0 : Fin 3) 1 1 := by
  rw [coroot_slThreeRoot01]
  exact specialLinearDiagonalCartanBasis_apply 2 K 0

/-- Coercing the coroot of `α₁₂` to `sl (Fin 3) K` yields `E₁₁ - E₂₂`. -/
theorem coe_coroot_slThreeRoot12 :
    ((IsKilling.coroot (slThreeRoot12 K) : specialLinearDiagonalCartan 2 K) :
      SpecialLinear.sl (Fin 3) K) = SpecialLinear.singleSubSingle (1 : Fin 3) 2 1 := by
  rw [coroot_slThreeRoot12]
  exact specialLinearDiagonalCartanBasis_apply 2 K 1

/-- Coercing the coroot of `α₀₂` to `sl (Fin 3) K` yields `E₀₀ - E₂₂`. -/
theorem coe_coroot_slThreeRoot02 :
    ((IsKilling.coroot (slThreeRoot02 K) : specialLinearDiagonalCartan 2 K) :
      SpecialLinear.sl (Fin 3) K) = SpecialLinear.singleSubSingle (0 : Fin 3) 2 1 := by
  rw [coroot_slThreeRoot02, coe_basis_zero_add_one]

private theorem root_closure_aux {M : Type*} [AddCommGroup M]
    (f : (specialLinearDiagonalCartan 2 K).root → M)
    (s : Finset (specialLinearDiagonalCartan 2 K).root)
    (hf01 : f (slThreeRoot01Idx K) ∈ AddSubmonoid.closure (f '' (s : Set _)))
    (hf12 : f (slThreeRoot12Idx K) ∈ AddSubmonoid.closure (f '' (s : Set _)))
    (hf02 : f (slThreeRoot02Idx K) = f (slThreeRoot01Idx K) + f (slThreeRoot12Idx K))
    (hf_neg : ∀ j,
      f ((IsKilling.rootSystem (specialLinearDiagonalCartan 2 K)).reflectionPerm j j) = -f j)
    (i : (specialLinearDiagonalCartan 2 K).root) :
    f i ∈ AddSubmonoid.closure (f '' (s : Set _)) ∨
      -f i ∈ AddSubmonoid.closure (f '' (s : Set _)) := by
  let S := AddSubmonoid.closure (f '' (s : Set _))
  have hf02' : f (slThreeRoot02Idx K) ∈ S := hf02 ▸ S.add_mem hf01 hf12
  have hneg_eq : ∀ {j : (specialLinearDiagonalCartan 2 K).root},
      (i : Weight K (specialLinearDiagonalCartan 2 K) (SpecialLinear.sl (Fin 3) K)) = -(j : _) →
        i = (IsKilling.rootSystem (specialLinearDiagonalCartan 2 K)).reflectionPerm j j := by
    intro j hj
    apply Subtype.ext
    rw [hj]
    have hr := congrArg Subtype.val
      (IsKilling.rootSystem_reflectionPerm_self_eq_neg (H := specialLinearDiagonalCartan 2 K) j)
    simpa using hr.symm
  rcases eq_slThreeRoot_of_isNonZero (LieSubalgebra.isNonZero_coe_root i) with
    h | h | h | h | h | h
  · obtain rfl : i = slThreeRoot01Idx K := Subtype.ext h
    exact .inl hf01
  · obtain rfl : i = slThreeRoot12Idx K := Subtype.ext h
    exact .inl hf12
  · obtain rfl : i = slThreeRoot02Idx K := Subtype.ext h
    exact .inl hf02'
  · rw [hneg_eq (j := slThreeRoot01Idx K) h, hf_neg (slThreeRoot01Idx K), neg_neg]
    exact .inr hf01
  · rw [hneg_eq (j := slThreeRoot12Idx K) h, hf_neg (slThreeRoot12Idx K), neg_neg]
    exact .inr hf12
  · rw [hneg_eq (j := slThreeRoot02Idx K) h, hf_neg (slThreeRoot02Idx K), neg_neg]
    exact .inr hf02'

variable (K) in
/-- The standard positive base `{α₀₁, α₁₂}` of the root system of `sl (Fin 3) K` relative to
the diagonal Cartan subalgebra. -/
noncomputable def slThreePositiveBase :
    (IsKilling.rootSystem (specialLinearDiagonalCartan 2 K)).Base where
  support := Finset.cons (slThreeRoot01Idx K) {slThreeRoot12Idx K}
    (Finset.notMem_singleton.mpr slThreeRoot01Idx_ne_slThreeRoot12Idx)
  linearIndepOn_root := by
    rw [linearIndepOn_finset_iff]
    intro f hf i hi
    rw [Finset.sum_cons, Finset.sum_singleton] at hf
    have h0 := congrArg (fun φ : Dual K (specialLinearDiagonalCartan 2 K) ↦
      φ (specialLinearDiagonalCartanBasis 2 K 0)) hf
    have h1 := congrArg (fun φ : Dual K (specialLinearDiagonalCartan 2 K) ↦
      φ (specialLinearDiagonalCartanBasis 2 K 1)) hf
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply,
      IsKilling.rootSystem_root_apply, Weight.toLinear_apply, coe_slThreeRoot01Idx,
      coe_slThreeRoot12Idx, smul_eq_mul] at h0 h1
    rw [slThreeRoot01_basis_zero, slThreeRoot12_basis_zero] at h0
    rw [slThreeRoot01_basis_one, slThreeRoot12_basis_one] at h1
    have hf01 : f (slThreeRoot01Idx K) = 0 := by
      have h3 : (3 : K) * f (slThreeRoot01Idx K) = 0 := by linear_combination 2 * h0 + h1
      exact (mul_eq_zero.mp h3).resolve_left (by norm_num)
    have hf12 : f (slThreeRoot12Idx K) = 0 := by
      have h3 : (3 : K) * f (slThreeRoot12Idx K) = 0 := by linear_combination h0 + 2 * h1
      exact (mul_eq_zero.mp h3).resolve_left (by norm_num)
    simp only [Finset.mem_cons, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> assumption
  linearIndepOn_coroot := by
    rw [linearIndepOn_finset_iff]
    intro f hf i hi
    rw [Finset.sum_cons, Finset.sum_singleton] at hf
    simp only [IsKilling.rootSystem_coroot_apply, coe_slThreeRoot01Idx, coe_slThreeRoot12Idx,
      coroot_slThreeRoot01, coroot_slThreeRoot12] at hf
    have h0 := congrArg (fun x ↦ (specialLinearDiagonalCartanBasis 2 K).repr x 0) hf
    have h1 := congrArg (fun x ↦ (specialLinearDiagonalCartanBasis 2 K).repr x 1) hf
    simp only [map_add, map_smul, map_zero, Basis.repr_self, Finsupp.coe_add, Finsupp.coe_smul,
      Finsupp.coe_zero, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, Finsupp.single_apply,
      smul_eq_mul] at h0 h1
    norm_num at h0 h1
    simp only [Finset.mem_cons, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> assumption
  root_mem_or_neg_mem := by
    refine root_closure_aux (IsKilling.rootSystem (specialLinearDiagonalCartan 2 K)).root _
      (AddSubmonoid.subset_closure ⟨_, by simp, rfl⟩)
      (AddSubmonoid.subset_closure ⟨_, by simp, rfl⟩) ?_ (fun j ↦ by
        rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self])
    simp only [IsKilling.rootSystem_root_apply, coe_slThreeRoot02Idx, coe_slThreeRoot01Idx,
      coe_slThreeRoot12Idx]
    exact toLinear_slThreeRoot02_eq_add
  coroot_mem_or_neg_mem := by
    refine root_closure_aux (IsKilling.rootSystem (specialLinearDiagonalCartan 2 K)).coroot _
      (AddSubmonoid.subset_closure ⟨_, by simp, rfl⟩)
      (AddSubmonoid.subset_closure ⟨_, by simp, rfl⟩) ?_ (fun j ↦ by
        rw [RootPairing.coroot_reflectionPerm, RootPairing.coreflection_apply_self])
    simp only [IsKilling.rootSystem_coroot_apply, coe_slThreeRoot02Idx, coe_slThreeRoot01Idx,
      coe_slThreeRoot12Idx, coroot_slThreeRoot02, coroot_slThreeRoot01, coroot_slThreeRoot12]

/-- The support of `slThreePositiveBase K` consists of the two simple roots `α₀₁` and `α₁₂`. -/
@[simp]
theorem slThreePositiveBase_support
    [DecidableEq ↥(LieSubalgebra.root : Finset (Weight K (specialLinearDiagonalCartan 2 K)
      (SpecialLinear.sl (Fin 3) K)))] :
    (slThreePositiveBase K).support = {slThreeRoot01Idx K, slThreeRoot12Idx K} := by
  ext i
  rw [slThreePositiveBase]
  simp

/-- `α₀₁` belongs to the support of `slThreePositiveBase K`. -/
theorem slThreeRoot01Idx_mem_support : slThreeRoot01Idx K ∈ (slThreePositiveBase K).support := by
  rw [slThreePositiveBase]
  simp

/-- `α₁₂` belongs to the support of `slThreePositiveBase K`. -/
theorem slThreeRoot12Idx_mem_support : slThreeRoot12Idx K ∈ (slThreePositiveBase K).support := by
  rw [slThreePositiveBase]
  simp

/-- The positive roots of `sl (Fin 3) K` for `slThreePositiveBase K` are precisely
`α₀₁`, `α₁₂`, and `α₀₂`. -/
theorem posRootsFinset_slThreePositiveBase
    [DecidableEq ↥(LieSubalgebra.root : Finset (Weight K (specialLinearDiagonalCartan 2 K)
      (SpecialLinear.sl (Fin 3) K)))] :
    posRootsFinset (IsKilling.rootSystem (specialLinearDiagonalCartan 2 K))
        (slThreePositiveBase K) =
      {slThreeRoot01Idx K, slThreeRoot12Idx K, slThreeRoot02Idx K} := by
  have h01 : slThreeRoot01Idx K ∈
      posRoots (IsKilling.rootSystem (specialLinearDiagonalCartan 2 K))
        (slThreePositiveBase K) :=
    support_subset_posRoots _ _ slThreeRoot01Idx_mem_support
  have h12 : slThreeRoot12Idx K ∈
      posRoots (IsKilling.rootSystem (specialLinearDiagonalCartan 2 K))
        (slThreePositiveBase K) :=
    support_subset_posRoots _ _ slThreeRoot12Idx_mem_support
  have h02 : slThreeRoot02Idx K ∈
      posRoots (IsKilling.rootSystem (specialLinearDiagonalCartan 2 K))
        (slThreePositiveBase K) :=
    add_mem_posRoots _ _ h01 h12 (by
      simp only [IsKilling.rootSystem_root_apply, coe_slThreeRoot02Idx, coe_slThreeRoot01Idx,
        coe_slThreeRoot12Idx]
      exact toLinear_slThreeRoot02_eq_add)
  have hnotneg : ∀ {i j : (specialLinearDiagonalCartan 2 K).root},
      j ∈ posRoots (IsKilling.rootSystem (specialLinearDiagonalCartan 2 K))
        (slThreePositiveBase K) →
      i ∈ posRoots (IsKilling.rootSystem (specialLinearDiagonalCartan 2 K))
        (slThreePositiveBase K) →
      (i : Weight K (specialLinearDiagonalCartan 2 K) (SpecialLinear.sl (Fin 3) K)) ≠
        -(j : _) := by
    intro i j hj hi heq
    have href :
        i = (IsKilling.rootSystem (specialLinearDiagonalCartan 2 K)).reflectionPerm j j := by
      apply Subtype.ext
      rw [heq]
      have hr := congrArg Subtype.val
        (IsKilling.rootSystem_reflectionPerm_self_eq_neg
          (H := specialLinearDiagonalCartan 2 K) j)
      simpa using hr.symm
    exact reflectionPerm_self_notMem_posRoots _ _ hj (href ▸ hi)
  ext i
  rw [mem_posRootsFinset]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hi
    rcases eq_slThreeRoot_of_isNonZero (LieSubalgebra.isNonZero_coe_root i) with
      h | h | h | h | h | h
    · exact .inl (Subtype.ext h)
    · exact .inr (.inl (Subtype.ext h))
    · exact .inr (.inr (Subtype.ext h))
    · exact absurd h (hnotneg h01 hi)
    · exact absurd h (hnotneg h12 hi)
    · exact absurd h (hnotneg h02 hi)
  · rintro (rfl | rfl | rfl)
    · exact h01
    · exact h12
    · exact h02

/-- Dominant integral weights of `sl (Fin 3) K` for `slThreePositiveBase K` are precisely
nonnegative integer linear combinations `m₀ • ω₀ + m₁ • ω₁` of the fundamental weights. -/
theorem isDominantIntegral_slThreePositiveBase_iff
    {lam : Dual K (specialLinearDiagonalCartan 2 K)} :
    IsDominantIntegral (slThreePositiveBase K) lam ↔
      ∃ m₀ m₁ : ℕ,
        lam = (m₀ : K) • specialLinearFundamentalWeight 2 K 0 +
          (m₁ : K) • specialLinearFundamentalWeight 2 K 1 := by
  classical
  constructor
  · intro hlam
    rw [isDominantIntegral_iff] at hlam
    obtain ⟨m₀, hm₀⟩ := hlam (slThreeRoot01Idx K) slThreeRoot01Idx_mem_support
    obtain ⟨m₁, hm₁⟩ := hlam (slThreeRoot12Idx K) slThreeRoot12Idx_mem_support
    simp only [IsKilling.rootSystem_coroot_apply, coe_slThreeRoot01Idx, coe_slThreeRoot12Idx,
      coroot_slThreeRoot01, coroot_slThreeRoot12] at hm₀ hm₁
    refine ⟨m₀, m₁, (specialLinearDiagonalCartanBasis 2 K).ext fun j ↦ ?_⟩
    fin_cases j <;> simp [hm₀, hm₁]
  · rintro ⟨m₀, m₁, rfl⟩
    rw [isDominantIntegral_iff]
    intro i hi
    rw [slThreePositiveBase_support] at hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · refine ⟨m₀, ?_⟩
      simp
    · refine ⟨m₁, ?_⟩
      simp

/-- Every weight `m₀ • ω₀ + m₁ • ω₁` with `m₀, m₁ : ℕ` is dominant integral for
`slThreePositiveBase K`. -/
theorem isDominantIntegral_slThreeWeight (m₀ m₁ : ℕ) :
    IsDominantIntegral (slThreePositiveBase K)
      ((m₀ : K) • specialLinearFundamentalWeight 2 K 0 +
        (m₁ : K) • specialLinearFundamentalWeight 2 K 1) :=
  isDominantIntegral_slThreePositiveBase_iff.mpr ⟨m₀, m₁, rfl⟩

/-- The fundamental-weight parameterization `(m₀, m₁) ↦ m₀ • ω₀ + m₁ • ω₁` is injective over any
characteristic-zero field. -/
theorem slThreeWeight_injective {m₀ m₁ n₀ n₁ : ℕ}
    (h : (m₀ : K) • specialLinearFundamentalWeight 2 K 0 +
        (m₁ : K) • specialLinearFundamentalWeight 2 K 1 =
      (n₀ : K) • specialLinearFundamentalWeight 2 K 0 +
        (n₁ : K) • specialLinearFundamentalWeight 2 K 1) :
    m₀ = n₀ ∧ m₁ = n₁ := by
  have h0 := congrArg (fun φ : Dual K (specialLinearDiagonalCartan 2 K) ↦
    φ (specialLinearDiagonalCartanBasis 2 K 0)) h
  have h1 := congrArg (fun φ : Dual K (specialLinearDiagonalCartan 2 K) ↦
    φ (specialLinearDiagonalCartanBasis 2 K 1)) h
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    specialLinearFundamentalWeight_apply_specialLinearDiagonalCartanBasis] at h0 h1
  norm_num at h0 h1
  exact ⟨Nat.cast_injective h0, Nat.cast_injective h1⟩

section IsAlgClosed

variable [IsAlgClosed K]

/-- Division-free form of the $\mathfrak{sl}_3$ Weyl dimension formula:
`2 * dim L(m₀ ω₀ + m₁ ω₁) = (m₀ + 1) * (m₁ + 1) * (m₀ + m₁ + 2)`. -/
theorem two_mul_finrank_irreducibleQuotient_slThree (m₀ m₁ : ℕ) :
    2 * Module.finrank K (irreducibleQuotient (slThreePositiveBase K)
        ((m₀ : K) • specialLinearFundamentalWeight 2 K 0 +
          (m₁ : K) • specialLinearFundamentalWeight 2 K 1)) =
      (m₀ + 1) * (m₁ + 1) * (m₀ + m₁ + 2) := by
  classical
  let H := specialLinearDiagonalCartan 2 K
  let b := slThreePositiveBase K
  let lam : Dual K H :=
    (m₀ : K) • specialLinearFundamentalWeight 2 K 0 +
      (m₁ : K) • specialLinearFundamentalWeight 2 K 1
  have hlam : IsDominantIntegral b lam := isDominantIntegral_slThreeWeight m₀ m₁
  have _ : FiniteDimensional K (irreducibleQuotient b lam) :=
    finiteDimensional_irreducibleQuotient_of_isDominantIntegral hlam
  let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  let ρ := weylVector (IsKilling.rootSystem H) b
  have hρ_int : IsIntegralWeight ρ := isDominantIntegral_weylVector.isIntegralWeight
  have hlam_int : IsIntegralWeight lam := hlam.isIntegralWeight
  have hweyl := finrank_mul_prod_coweightPairing_weylVector_eq
    (isHighestWeightVector_irreducibleQuotientGenerator b lam)
    (lieSpan_irreducibleQuotientGenerator_eq_top b lam)
  have hprod : ∀ g : H.root → ℤ,
      ∏ i ∈ posRootsFinset (IsKilling.rootSystem H) b, g i =
        g (slThreeRoot01Idx K) * g (slThreeRoot12Idx K) * g (slThreeRoot02Idx K) := by
    intro g
    rw [posRootsFinset_slThreePositiveBase,
      Finset.prod_insert (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨slThreeRoot01Idx_ne_slThreeRoot12Idx, slThreeRoot01Idx_ne_slThreeRoot02Idx⟩),
      Finset.prod_insert (Finset.notMem_singleton.mpr slThreeRoot12Idx_ne_slThreeRoot02Idx),
      Finset.prod_singleton, ← mul_assoc]
  have hcρ01 : coweightPairing ρ (slThreeRoot01Idx K) = 1 :=
    coweightPairing_weylVector slThreeRoot01Idx_mem_support
  have hcρ12 : coweightPairing ρ (slThreeRoot12Idx K) = 1 :=
    coweightPairing_weylVector slThreeRoot12Idx_mem_support
  have hρ0 : ρ (specialLinearDiagonalCartanBasis 2 K 0) = 1 := by
    have hc := coroot'_weylVector (IsKilling.rootSystem H) b slThreeRoot01Idx_mem_support
    rw [rootSystem_coroot'_apply, IsKilling.rootSystem_coroot_apply, coe_slThreeRoot01Idx,
      coroot_slThreeRoot01] at hc
    exact hc
  have hρ1 : ρ (specialLinearDiagonalCartanBasis 2 K 1) = 1 := by
    have hc := coroot'_weylVector (IsKilling.rootSystem H) b slThreeRoot12Idx_mem_support
    rw [rootSystem_coroot'_apply, IsKilling.rootSystem_coroot_apply, coe_slThreeRoot12Idx,
      coroot_slThreeRoot12] at hc
    exact hc
  have hcρ02 : coweightPairing ρ (slThreeRoot02Idx K) = 2 := by
    apply coweightPairing_eq_of_apply_coroot_eq_intCast
    rw [IsKilling.rootSystem_coroot_apply, coe_slThreeRoot02Idx, coroot_slThreeRoot02, map_add,
      hρ0, hρ1]
    norm_num
  have hclam01 : coweightPairing lam (slThreeRoot01Idx K) = (m₀ : ℤ) := by
    apply coweightPairing_eq_of_apply_coroot_eq_intCast
    simp [H, lam]
  have hclam12 : coweightPairing lam (slThreeRoot12Idx K) = (m₁ : ℤ) := by
    apply coweightPairing_eq_of_apply_coroot_eq_intCast
    simp [H, lam]
  have hclam02 : coweightPairing lam (slThreeRoot02Idx K) = (m₀ : ℤ) + (m₁ : ℤ) := by
    apply coweightPairing_eq_of_apply_coroot_eq_intCast
    simp [H, lam]
  rw [hprod, hprod, hcρ01, hcρ12, hcρ02,
    coweightPairing_add hlam_int hρ_int, coweightPairing_add hlam_int hρ_int,
    coweightPairing_add hlam_int hρ_int,
    hcρ01, hcρ12, hcρ02, hclam01, hclam12, hclam02] at hweyl
  have hint : ((2 * Module.finrank K (irreducibleQuotient b lam) : ℕ) : ℤ) =
      (((m₀ + 1) * (m₁ + 1) * (m₀ + m₁ + 2) : ℕ) : ℤ) := by
    push_cast
    linear_combination hweyl
  exact Int.ofNat.inj hint

/-- **Weyl dimension formula for $\mathfrak{sl}_3$**: the irreducible highest-weight module
`L(m₀ ω₀ + m₁ ω₁)` has dimension `(m₀ + 1) * (m₁ + 1) * (m₀ + m₁ + 2) / 2`. -/
theorem finrank_irreducibleQuotient_slThree (m₀ m₁ : ℕ) :
    Module.finrank K (irreducibleQuotient (slThreePositiveBase K)
        ((m₀ : K) • specialLinearFundamentalWeight 2 K 0 +
          (m₁ : K) • specialLinearFundamentalWeight 2 K 1)) =
      (m₀ + 1) * (m₁ + 1) * (m₀ + m₁ + 2) / 2 :=
  Nat.eq_div_of_mul_eq_right (by decide)
    (two_mul_finrank_irreducibleQuotient_slThree (K := K) m₀ m₁)

/-- **Highest-weight classification of finite-dimensional irreducible $\mathfrak{sl}_3$-modules**:
every finite-dimensional irreducible `sl (Fin 3) K`-module is isomorphic to `L(p.1 ω₀ + p.2 ω₁)`
for a unique pair `p : ℕ × ℕ`. -/
theorem existsUnique_equiv_irreducibleQuotient_slThree
    {M : Type*} [AddCommGroup M] [Module K M]
    [LieRingModule (SpecialLinear.sl (Fin 3) K) M]
    [LieModule K (SpecialLinear.sl (Fin 3) K) M]
    [LieModule.IsIrreducible K (SpecialLinear.sl (Fin 3) K) M]
    [FiniteDimensional K M] :
    ∃! p : ℕ × ℕ,
      Nonempty (M ≃ₗ⁅K, SpecialLinear.sl (Fin 3) K⁆
        irreducibleQuotient (slThreePositiveBase K)
          ((p.1 : K) • specialLinearFundamentalWeight 2 K 0 +
            (p.2 : K) • specialLinearFundamentalWeight 2 K 1)) := by
  obtain ⟨lam, hlam, ⟨e⟩⟩ :=
    exists_isDominantIntegral_nonempty_lieModuleEquiv_irreducibleQuotient
      (M := M) (slThreePositiveBase K)
  obtain ⟨m₀, m₁, rfl⟩ := isDominantIntegral_slThreePositiveBase_iff.mp hlam
  refine ⟨(m₀, m₁), ⟨e⟩, ?_⟩
  rintro ⟨n₀, n₁⟩ ⟨e'⟩
  have heq : Nonempty (irreducibleQuotient (slThreePositiveBase K)
      ((m₀ : K) • specialLinearFundamentalWeight 2 K 0 +
        (m₁ : K) • specialLinearFundamentalWeight 2 K 1) ≃ₗ⁅K, SpecialLinear.sl (Fin 3) K⁆
      irreducibleQuotient (slThreePositiveBase K)
        ((n₀ : K) • specialLinearFundamentalWeight 2 K 0 +
          (n₁ : K) • specialLinearFundamentalWeight 2 K 1)) :=
    ⟨e.symm.trans e'⟩
  have hwt := (nonempty_lieModuleEquiv_iff_eq_of_isHighestWeightVector
    (isHighestWeightVector_irreducibleQuotientGenerator (slThreePositiveBase K) _)
    (isHighestWeightVector_irreducibleQuotientGenerator (slThreePositiveBase K) _)).mp heq
  obtain ⟨h0, h1⟩ := slThreeWeight_injective hwt
  exact Prod.ext h0.symm h1.symm

end IsAlgClosed

end CharZero

end Papers.arxiv_2308_02319

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masahico Saito, Emanuele Zappala,
   "Yang-Baxter Hochschild Cohomology", arXiv:2305.04173v3, https://arxiv.org/abs/2305.04173v3.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2305_04173.HopfToBraidedCohomology

import Mathlib.Tactic.Ring

/-!
# Positive-Characteristic Examples for Hopf and Yang–Baxter Hochschild Cohomology

This module formalizes Examples 5.2 and 5.3 of Masahico Saito and Emanuele Zappala,
*Yang-Baxter Hochschild Cohomology* (`arXiv:2305.04173v3`, Section 5), together with their
iterated braided multiplication consequences via Corollary 4.2, under standard Lean axioms:

1. **Symmetric-braiding section for commutative Hopf algebras and Example 5.2**:
   - `hochschildToYBHCommH2` and `hochschildToYBHCommH2_injective`: for any commutative Hopf
     algebra `A`, `ψ ↦ (0, ψ)` induces an injective `k`-linear section
     `H²_H(A, A) →ₗ[k] H²_YBH(A, A)` of `ybhToHochschildH2`.
   - `nontrivial_H2YBH_groupAlgebra_of_nontrivial_hochschildH2`: general abelian group algebra
     principle of Example 5.2.
   - `nontrivial_hochH2_groupAlgebra_zmod2`, `nontrivial_H2YBH_groupAlgebra_zmod2`, and
     `nontrivial_H2YBH_iterated_groupAlgebra_zmod2`: explicit non-coboundary 2-cocycle witness on
     the characteristic-2 group algebra `𝔽₂[C₂] = MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2))`.
2. **Coordinate ring of `α₂` and Example 5.3**:
   - `AlphaTwoCoordRing`: commutative Hopf algebra `𝔽₂[ε]/(ε²)` with primitive generator
     `Δ(ε) = ε ⊗ 1 + 1 ⊗ ε`, counit `ε_counit(a + b ε) = a`, and involutory antipode `S = id`.
   - `alphaTwoHopfCocycle`: normalized Hopf 2-cocycle `(ξ, 0)` with trivial coalgebra deformation
     (`ζ = 0`) and algebra cocycle `ξ((a₁ + b₁ ε) ⊗ (a₂ + b₂ ε)) = (b₁ b₂) ε`.
   - `hopfToHochschildH2_alphaTwo_ne_zero`, `hopfToYBHH2_alphaTwo_ne_zero`,
     `nontrivial_H2YBH_alphaTwo`, and `nontrivial_H2YBH_iterated_alphaTwo`: application of
     Theorem 5.1 (`hopfToYBHH2_ne_zero_of_hochschild_ne_zero`) and Corollary 4.2
     (`nontrivial_H2YBH_iteratedBraidedMul`).

## Source correspondence

- `YBHoch_arXiv_v3.tex`, Section 5 (`\label{sec:Hopf_cohomology}`, lines 1240–1265) and
  Section 4, Corollary 4.2 (`\label{cor:VRn}`, lines 1047–1058):
  - Example 5.2 (`\label{ex:group_algebra}`, lines 1240–1253):
    `hochschildToYBHCommH2`, `hochschildToYBHCommH2_injective`,
    `nontrivial_H2YBH_groupAlgebra_of_nontrivial_hochschildH2`, `groupAlgZMod2DeformMul`,
    `nontrivial_H2YBH_groupAlgebra_zmod2`, `nontrivial_H2YBH_iterated_groupAlgebra_zmod2`
  - Example 5.3 (`\label{ex:Hopf_algebra}`, lines 1257–1264):
    `AlphaTwoCoordRing`, `alphaTwoHopfCocycle`, `hopfToHochschildH2_alphaTwo_ne_zero`,
    `hopfToYBHH2_alphaTwo_ne_zero`, `nontrivial_H2YBH_alphaTwo`,
    `nontrivial_H2YBH_iterated_alphaTwo`

## Formalization Notes

None.
-/

@[expose] public section

open scoped TensorProduct

namespace Papers.arxiv_2305_04173

section Example5_2

/-- The Yang–Baxter 1-differential vanishes identically for the symmetric tensor flip
`TensorProduct.comm k V V`. -/
theorem d1YB_comm_eq_zero (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V] :
    d1YB (TensorProduct.comm k V V).toLinearMap = 0 := by
  ext f : 1
  apply ext2; intro x y
  simp only [d1YB_def, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.coe_comp,
    Function.comp_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, LinearEquiv.coe_coe,
    TensorProduct.comm_tmul, LinearMap.zero_apply]
  abel

/-- On any commutative Hopf algebra `A`, `ψ ↦ (0, ψ)` embeds Hochschild 2-cocycles into
Yang–Baxter Hochschild 2-cocycles of `(A, μ, R_A)`. -/
def hochschildToYBHCommCocycles (k A : Type*) [CommRing k] [CommRing A] [HopfAlgebra k A] :
    hochschildTwoCocycles (LinearMap.mul' k A) →ₗ[k]
      ybhTwoCocycles (LinearMap.mul' k A) (hopfAdjointYB k A) where
  toFun ψ := ⟨⟨0, ψ.1⟩, by
    rw [mem_ybhTwoCocycles_iff, isYBHTwoCocycle_iff_components, hopfAdjointYB_of_comm k A]
    refine ⟨map_zero _, ?_, ?_, ψ.2⟩
    · apply ext3; intro x y z; simp [d2YI_mk]
    · apply ext3; intro x y z; simp [d2IY_mk]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- On any commutative Hopf algebra `A`, `ψ ↦ (0, ψ)` induces a `k`-linear section
`H²_H(A, A) →ₗ[k] H²_YBH(A, A)` of the forgetful map `ybhToHochschildH2`. -/
def hochschildToYBHCommH2 (k A : Type*) [CommRing k] [CommRing A] [HopfAlgebra k A] :
    HochschildH2 (LinearMap.mul' k A) →ₗ[k]
      H2YBH (LinearMap.mul' k A) (hopfAdjointYB k A) :=
  Submodule.mapQ
    ((hochschildTwoCoboundaries (LinearMap.mul' k A)).comap
      (hochschildTwoCocycles (LinearMap.mul' k A)).subtype)
    (ybhTwoCoboundariesSub (LinearMap.mul' k A) (hopfAdjointYB k A))
    (hochschildToYBHCommCocycles k A) fun c hc ↦ by
      rw [Submodule.mem_comap, mem_hochschildTwoCoboundaries_iff] at hc
      obtain ⟨f, hf⟩ := hc
      rw [Submodule.mem_comap, mem_ybhTwoCoboundariesSub_iff]
      refine ⟨f, YBHTwoCochain.ext ?_ hf⟩
      change d1YB (hopfAdjointYB k A) f = 0
      rw [hopfAdjointYB_of_comm k A, d1YB_comm_eq_zero, LinearMap.zero_apply]

@[simp]
theorem ybhToHochschildH2_comp_hochschildToYBHCommH2
    (k A : Type*) [CommRing k] [CommRing A] [HopfAlgebra k A] :
    ybhToHochschildH2 (LinearMap.mul' k A) (hopfAdjointYB k A) ∘ₗ hochschildToYBHCommH2 k A =
      LinearMap.id := by
  ext c; rfl

/-- `hochschildToYBHCommH2` is injective on every commutative Hopf algebra `A`. -/
theorem hochschildToYBHCommH2_injective
    (k A : Type*) [CommRing k] [CommRing A] [HopfAlgebra k A] :
    Function.Injective (hochschildToYBHCommH2 k A) :=
  Function.LeftInverse.injective fun q ↦
    LinearMap.congr_fun (ybhToHochschildH2_comp_hochschildToYBHCommH2 k A) q

/-- **Example 5.2 (`\label{ex:group_algebra}`, general abelian case, TeX lines 1240–1253)**:
whenever an abelian group algebra `MonoidAlgebra k G` has nontrivial second Hochschild cohomology,
the associated braided algebra has nontrivial second Yang–Baxter Hochschild cohomology. -/
theorem nontrivial_H2YBH_groupAlgebra_of_nontrivial_hochschildH2
    (k G : Type*) [CommRing k] [CommGroup G]
    [Nontrivial (HochschildH2 (LinearMap.mul' k (MonoidAlgebra k G)))] :
    Nontrivial (H2YBH (groupAlgebraBraidedAlgebra k G).mul
      (groupAlgebraBraidedAlgebra k G).yb) :=
  (hochschildToYBHCommH2_injective k (MonoidAlgebra k G)).nontrivial

/-- Abbreviation for the characteristic-2 cyclic group algebra `𝔽₂[C₂]`. -/
abbrev GroupAlgZMod2 := MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2))

/-- Generator `g₀` of `Multiplicative (ZMod 2)`. -/
def zmod2Gen : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)

/-- Nilpotent augmentation generator `t = 1 + g₀` in `GroupAlgZMod2`. -/
noncomputable def groupAlgZMod2Nilp : GroupAlgZMod2 :=
  1 + MonoidAlgebra.single zmod2Gen (1 : ZMod 2)

private lemma zmod2_two_eq_zero : (1 : ZMod 2) + 1 = 0 := by decide

private lemma zmod2_add_self (r : ZMod 2) : r + r = 0 := by
  have h : r + r = ((1 : ZMod 2) + 1) * r := by ring
  rw [h, zmod2_two_eq_zero, zero_mul]

private lemma zmod2_smul_add_self {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (m : M) :
    m + m = 0 := by
  calc m + m = (1 : ZMod 2) • m + (1 : ZMod 2) • m := by simp
    _ = ((1 : ZMod 2) + 1) • m := (add_smul 1 1 m).symm
    _ = 0 := by rw [zmod2_two_eq_zero, zero_smul]

private lemma zmod2Gen_mul_self : zmod2Gen * zmod2Gen = 1 := by
  change Multiplicative.ofAdd ((1 : ZMod 2) + 1) = Multiplicative.ofAdd 0
  rw [zmod2_two_eq_zero]

private lemma groupAlgZMod2Nilp_sq : groupAlgZMod2Nilp * groupAlgZMod2Nilp = 0 := by
  dsimp [groupAlgZMod2Nilp]
  have h1 : (1 : GroupAlgZMod2) = MonoidAlgebra.single 1 1 := MonoidAlgebra.one_def
  rw [add_mul, mul_add, mul_add, one_mul, mul_one, h1, MonoidAlgebra.single_mul_single,
    MonoidAlgebra.single_mul_single, one_mul, mul_one, zmod2Gen_mul_self, ← h1]
  calc (1 : GroupAlgZMod2) + MonoidAlgebra.single zmod2Gen 1 +
        (MonoidAlgebra.single zmod2Gen 1 + 1) =
      (1 + MonoidAlgebra.single zmod2Gen 1) + (1 + MonoidAlgebra.single zmod2Gen 1) := by abel
    _ = 0 := zmod2_smul_add_self _

private lemma coeff_add_apply (u v : GroupAlgZMod2) (g : Multiplicative (ZMod 2)) :
    (u + v).coeff g = u.coeff g + v.coeff g := rfl

private lemma coeff_smul_apply (r : ZMod 2) (u : GroupAlgZMod2) (g : Multiplicative (ZMod 2)) :
    (r • u).coeff g = r * u.coeff g := rfl

private lemma coeff_single_apply (a g : Multiplicative (ZMod 2)) (r : ZMod 2) :
    (MonoidAlgebra.single a r).coeff g = if a = g then r else 0 := by
  rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]

private lemma coeff_sub_apply (u v : GroupAlgZMod2) (g : Multiplicative (ZMod 2)) :
    (u - v).coeff g = u.coeff g - v.coeff g := rfl

private lemma mulZMod2_eq_one_or_gen (g : Multiplicative (ZMod 2)) :
    g = 1 ∨ g = zmod2Gen := by
  revert g; decide

private lemma groupAlgZMod2_decomp (x : GroupAlgZMod2) :
    x = (x.coeff 1 + x.coeff zmod2Gen) • (1 : GroupAlgZMod2) +
      x.coeff zmod2Gen • groupAlgZMod2Nilp := by
  ext g
  have h1 : (1 : GroupAlgZMod2) = MonoidAlgebra.single 1 1 := MonoidAlgebra.one_def
  have hne : (1 : Multiplicative (ZMod 2)) ≠ zmod2Gen := by decide
  rw [groupAlgZMod2Nilp, h1, coeff_add_apply, coeff_smul_apply, coeff_smul_apply, coeff_add_apply,
    coeff_single_apply, coeff_single_apply]
  rcases mulZMod2_eq_one_or_gen g with rfl | rfl
  · simp only [hne.symm, ↓reduceIte, mul_one, add_zero]
    calc x.coeff 1 = x.coeff 1 + 0 := (add_zero _).symm
      _ = x.coeff 1 + (x.coeff zmod2Gen + x.coeff zmod2Gen) := by rw [zmod2_add_self]
      _ = (x.coeff 1 + x.coeff zmod2Gen) + x.coeff zmod2Gen := by ring
  · simp only [hne, ↓reduceIte, mul_zero, zero_add, mul_one]

private lemma groupAlgZMod2_coeff_mul_gen (x y : GroupAlgZMod2) :
    (x * y).coeff zmod2Gen =
      (x.coeff 1 + x.coeff zmod2Gen) * y.coeff zmod2Gen +
        x.coeff zmod2Gen * (y.coeff 1 + y.coeff zmod2Gen) := by
  conv_lhs => rw [groupAlgZMod2_decomp x, groupAlgZMod2_decomp y]
  simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
    one_mul, mul_one, groupAlgZMod2Nilp_sq, smul_zero, add_zero]
  have hne : (1 : Multiplicative (ZMod 2)) ≠ zmod2Gen := by decide
  have h1 : (1 : GroupAlgZMod2).coeff zmod2Gen = 0 := by
    rw [MonoidAlgebra.one_def, coeff_single_apply]; simp [hne]
  have ht : groupAlgZMod2Nilp.coeff zmod2Gen = 1 := by
    rw [groupAlgZMod2Nilp, coeff_add_apply, h1, zero_add, coeff_single_apply]; simp
  simp only [coeff_add_apply, coeff_smul_apply, h1, ht, mul_zero, mul_one, zero_add]
  ring

/-- Linear functional extracting the `g₀`-coefficient on `GroupAlgZMod2`. -/
def groupAlgZMod2Proj : GroupAlgZMod2 →ₗ[ZMod 2] ZMod 2 where
  toFun x := x.coeff zmod2Gen
  map_add' x y := by simp
  map_smul' r x := by simp

/-- Explicit Hochschild 2-cocycle `x ⊗ y ↦ (x.coeff g₀ * y.coeff g₀) • 1` on `GroupAlgZMod2`. -/
noncomputable def groupAlgZMod2DeformMul :
    T2 (ZMod 2) GroupAlgZMod2 →ₗ[ZMod 2] GroupAlgZMod2 :=
  TensorProduct.lift
    (LinearMap.mk₂ (ZMod 2)
      (fun x y ↦ (groupAlgZMod2Proj x * groupAlgZMod2Proj y) • (1 : GroupAlgZMod2))
      (fun _ _ _ ↦ by simp [map_add, add_mul, add_smul])
      (fun _ _ _ ↦ by simp [map_smul, mul_assoc, mul_smul])
      (fun _ _ _ ↦ by simp [map_add, mul_add, add_smul])
      (fun _ _ _ ↦ by simp [map_smul, mul_left_comm, mul_smul]))

@[simp]
theorem groupAlgZMod2DeformMul_tmul (x y : GroupAlgZMod2) :
    groupAlgZMod2DeformMul (x ⊗ₜ[ZMod 2] y) = (x.coeff zmod2Gen * y.coeff zmod2Gen) • 1 := rfl

theorem d2H_groupAlgZMod2DeformMul :
    d2H (LinearMap.mul' (ZMod 2) GroupAlgZMod2) groupAlgZMod2DeformMul = 0 := by
  apply ext3; intro x y z; ext g
  have hne : (1 : Multiplicative (ZMod 2)) ≠ zmod2Gen := by decide
  simp only [d2H_apply_tmul, LinearMap.mul'_apply, groupAlgZMod2DeformMul_tmul,
    Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one, one_mul, LinearMap.zero_apply,
    groupAlgZMod2_coeff_mul_gen, coeff_sub_apply, coeff_add_apply, coeff_smul_apply]
  have hzero : (0 : GroupAlgZMod2).coeff g = 0 := rfl
  rw [hzero, MonoidAlgebra.one_def, coeff_single_apply]
  rcases mulZMod2_eq_one_or_gen g with rfl | rfl
  · simp only [↓reduceIte]; ring
  · simp only [hne, ↓reduceIte]; ring

/-- Second Hochschild cohomology of `𝔽₂[C₂]` is nontrivial. -/
theorem nontrivial_hochH2_groupAlgebra_zmod2 :
    Nontrivial (HochschildH2 (LinearMap.mul' (ZMod 2) GroupAlgZMod2)) := by
  let c : hochschildTwoCocycles (LinearMap.mul' (ZMod 2) GroupAlgZMod2) :=
    ⟨groupAlgZMod2DeformMul, d2H_groupAlgZMod2DeformMul⟩
  refine ⟨⟨Submodule.Quotient.mk c, 0, fun h0 ↦ ?_⟩⟩
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, mem_hochschildTwoCoboundaries_iff] at h0
  obtain ⟨f, hf⟩ := h0
  have ht := congr_arg (fun ψ : C2H (ZMod 2) GroupAlgZMod2 ↦
      (ψ (groupAlgZMod2Nilp ⊗ₜ[ZMod 2] groupAlgZMod2Nilp)).coeff 1) hf
  have hlhs : d1H (LinearMap.mul' (ZMod 2) GroupAlgZMod2) f
      (groupAlgZMod2Nilp ⊗ₜ[ZMod 2] groupAlgZMod2Nilp) = 0 := by
    rw [d1H_apply_tmul, LinearMap.mul'_apply, LinearMap.mul'_apply, LinearMap.mul'_apply,
      groupAlgZMod2Nilp_sq, map_zero, sub_zero, mul_comm (f groupAlgZMod2Nilp)]
    exact zmod2_smul_add_self _
  have hrhs : (groupAlgZMod2DeformMul
      (groupAlgZMod2Nilp ⊗ₜ[ZMod 2] groupAlgZMod2Nilp)).coeff 1 = 1 := by
    have hne : (1 : Multiplicative (ZMod 2)) ≠ zmod2Gen := by decide
    have ht_gen : groupAlgZMod2Nilp.coeff zmod2Gen = 1 := by
      rw [groupAlgZMod2Nilp, MonoidAlgebra.one_def, coeff_add_apply, coeff_single_apply,
        coeff_single_apply]
      simp [hne]
    rw [groupAlgZMod2DeformMul_tmul, ht_gen, mul_one, one_smul, MonoidAlgebra.one_def,
      coeff_single_apply]
    simp
  change (d1H (LinearMap.mul' (ZMod 2) GroupAlgZMod2) f
      (groupAlgZMod2Nilp ⊗ₜ[ZMod 2] groupAlgZMod2Nilp)).coeff 1 =
    (groupAlgZMod2DeformMul (groupAlgZMod2Nilp ⊗ₜ[ZMod 2] groupAlgZMod2Nilp)).coeff 1 at ht
  have hzero : (0 : GroupAlgZMod2).coeff 1 = 0 := rfl
  rw [hlhs, hzero, hrhs] at ht
  exact absurd ht (by decide)

/-- **Example 5.2 (`\label{ex:group_algebra}`, concrete positive-characteristic witness)**:
`H²_YBH(𝔽₂[C₂], 𝔽₂[C₂])` is nontrivial. -/
theorem nontrivial_H2YBH_groupAlgebra_zmod2 :
    Nontrivial (H2YBH
      (groupAlgebraBraidedAlgebra (ZMod 2) (Multiplicative (ZMod 2))).mul
      (groupAlgebraBraidedAlgebra (ZMod 2) (Multiplicative (ZMod 2))).yb) :=
  @nontrivial_H2YBH_groupAlgebra_of_nontrivial_hochschildH2
    (ZMod 2) (Multiplicative (ZMod 2)) _ _ nontrivial_hochH2_groupAlgebra_zmod2

/-- Iterated braided multiplications `(𝔽₂[C₂])_{R^n}` have nontrivial `H²_YBH` for all `n : ℕ`
(Example 5.2 + Corollary 4.2). -/
theorem nontrivial_H2YBH_iterated_groupAlgebra_zmod2 (n : ℕ) :
    let A := groupAlgebraBraidedAlgebra (ZMod 2) (Multiplicative (ZMod 2))
    Nontrivial (H2YBH (A.iteratedBraidedMul n).mul (A.iteratedBraidedMul n).yb) :=
  @nontrivial_H2YBH_iteratedBraidedMul (ZMod 2) GroupAlgZMod2 _ _ _
    (groupAlgebraBraidedAlgebra (ZMod 2) (Multiplicative (ZMod 2)))
    nontrivial_H2YBH_groupAlgebra_zmod2 n

end Example5_2

section Example5_3

/-- Coordinate ring `𝒪(α₂) = 𝔽₂[ε]/(ε²)` of the Frobenius kernel `α₂` over `𝔽₂`, wrapped to
carry its primitive Hopf algebra structure without orphan instances on `DualNumber`. -/
@[ext]
structure AlphaTwoCoordRing where
  /-- Underlying dual number over `ZMod 2`. -/
  raw : DualNumber (ZMod 2)

namespace AlphaTwoCoordRing

instance : Zero AlphaTwoCoordRing := ⟨⟨0⟩⟩
instance : One AlphaTwoCoordRing := ⟨⟨1⟩⟩
instance : Add AlphaTwoCoordRing := ⟨fun x y ↦ ⟨x.raw + y.raw⟩⟩
instance : Neg AlphaTwoCoordRing := ⟨fun x ↦ ⟨-x.raw⟩⟩
instance : Sub AlphaTwoCoordRing := ⟨fun x y ↦ ⟨x.raw - y.raw⟩⟩
instance : Mul AlphaTwoCoordRing := ⟨fun x y ↦ ⟨x.raw * y.raw⟩⟩
instance : SMul ℕ AlphaTwoCoordRing := ⟨fun n x ↦ ⟨n • x.raw⟩⟩
instance : SMul ℤ AlphaTwoCoordRing := ⟨fun z x ↦ ⟨z • x.raw⟩⟩
instance : SMul (ZMod 2) AlphaTwoCoordRing := ⟨fun r x ↦ ⟨r • x.raw⟩⟩

@[simp] theorem zero_raw : (0 : AlphaTwoCoordRing).raw = 0 := rfl
@[simp] theorem one_raw : (1 : AlphaTwoCoordRing).raw = 1 := rfl
@[simp] theorem add_raw (x y : AlphaTwoCoordRing) : (x + y).raw = x.raw + y.raw := rfl
@[simp] theorem neg_raw (x : AlphaTwoCoordRing) : (-x).raw = -x.raw := rfl
@[simp] theorem sub_raw (x y : AlphaTwoCoordRing) : (x - y).raw = x.raw - y.raw := rfl
@[simp] theorem mul_raw (x y : AlphaTwoCoordRing) : (x * y).raw = x.raw * y.raw := rfl
@[simp] theorem smul_raw (r : ZMod 2) (x : AlphaTwoCoordRing) : (r • x).raw = r • x.raw := rfl

instance : CommRing AlphaTwoCoordRing where
  add_assoc a b c := AlphaTwoCoordRing.ext (add_assoc a.raw b.raw c.raw)
  zero_add a := AlphaTwoCoordRing.ext (zero_add a.raw)
  add_zero a := AlphaTwoCoordRing.ext (add_zero a.raw)
  neg_add_cancel a := AlphaTwoCoordRing.ext (neg_add_cancel a.raw)
  sub_eq_add_neg a b := AlphaTwoCoordRing.ext (sub_eq_add_neg a.raw b.raw)
  add_comm a b := AlphaTwoCoordRing.ext (add_comm a.raw b.raw)
  nsmul := (· • ·)
  nsmul_zero a := AlphaTwoCoordRing.ext (zero_nsmul a.raw)
  nsmul_succ n a := AlphaTwoCoordRing.ext (succ_nsmul a.raw n)
  zsmul := (· • ·)
  zsmul_zero' a := AlphaTwoCoordRing.ext (zero_zsmul a.raw)
  zsmul_succ' n a := AlphaTwoCoordRing.ext (SubNegMonoid.zsmul_succ' n a.raw)
  zsmul_neg' n a := AlphaTwoCoordRing.ext (SubNegMonoid.zsmul_neg' n a.raw)
  left_distrib a b c := AlphaTwoCoordRing.ext (left_distrib a.raw b.raw c.raw)
  right_distrib a b c := AlphaTwoCoordRing.ext (right_distrib a.raw b.raw c.raw)
  zero_mul a := AlphaTwoCoordRing.ext (zero_mul a.raw)
  mul_zero a := AlphaTwoCoordRing.ext (mul_zero a.raw)
  mul_assoc a b c := AlphaTwoCoordRing.ext (mul_assoc a.raw b.raw c.raw)
  one_mul a := AlphaTwoCoordRing.ext (one_mul a.raw)
  mul_one a := AlphaTwoCoordRing.ext (mul_one a.raw)
  mul_comm a b := AlphaTwoCoordRing.ext (mul_comm a.raw b.raw)

instance : Algebra (ZMod 2) AlphaTwoCoordRing where
  algebraMap :=
    { toFun := fun r ↦ ⟨algebraMap (ZMod 2) (DualNumber (ZMod 2)) r⟩
      map_one' := AlphaTwoCoordRing.ext (map_one _)
      map_mul' := fun r s ↦ AlphaTwoCoordRing.ext (map_mul _ r s)
      map_zero' := AlphaTwoCoordRing.ext (map_zero _)
      map_add' := fun r s ↦ AlphaTwoCoordRing.ext (map_add _ r s) }
  commutes' r x := AlphaTwoCoordRing.ext (Algebra.commutes r x.raw)
  smul_def' r x := AlphaTwoCoordRing.ext (Algebra.smul_def r x.raw)

/-- Nilpotent generator `ε` of `AlphaTwoCoordRing`. -/
def eps : AlphaTwoCoordRing := ⟨DualNumber.eps⟩

@[simp] theorem eps_raw : eps.raw = DualNumber.eps := rfl
@[simp] theorem eps_mul_eps : eps * eps = 0 := AlphaTwoCoordRing.ext DualNumber.eps_mul_eps

/-- Constant-term projection `a + b ε ↦ a`. -/
def fstHom : AlphaTwoCoordRing →ₗ[ZMod 2] ZMod 2 where
  toFun x := x.raw.fst
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `ε`-coefficient projection `a + b ε ↦ b`. -/
def sndHom : AlphaTwoCoordRing →ₗ[ZMod 2] ZMod 2 where
  toFun x := x.raw.snd
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem fstHom_one : fstHom 1 = 1 := rfl
@[simp] theorem fstHom_eps : fstHom eps = 0 := rfl
@[simp] theorem sndHom_one : sndHom 1 = 0 := rfl
@[simp] theorem sndHom_eps : sndHom eps = 1 := rfl
@[simp] theorem fstHom_mul {a b : AlphaTwoCoordRing} : fstHom (a * b) = fstHom a * fstHom b := rfl
@[simp] theorem sndHom_mul (a b : AlphaTwoCoordRing) :
    sndHom (a * b) = fstHom a * sndHom b + sndHom a * fstHom b :=
  DualNumber.snd_mul a.raw b.raw

theorem ext_fst_snd {x y : AlphaTwoCoordRing} (h1 : fstHom x = fstHom y)
    (h2 : sndHom x = sndHom y) : x = y :=
  AlphaTwoCoordRing.ext (TrivSqZeroExt.ext h1 h2)

theorem decomp (x : AlphaTwoCoordRing) : x = fstHom x • 1 + sndHom x • eps :=
  ext_fst_snd (by simp) (by simp)

theorem ext_linear {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    {f g : AlphaTwoCoordRing →ₗ[ZMod 2] W} (h1 : f 1 = g 1) (he : f eps = g eps) : f = g := by
  ext x; rw [decomp x, map_add, map_smul, map_smul, map_add, map_smul, map_smul, h1, he]

theorem ext2_linear {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    {f g : T2 (ZMod 2) AlphaTwoCoordRing →ₗ[ZMod 2] W}
    (h11 : f (1 ⊗ₜ 1) = g (1 ⊗ₜ 1)) (h1e : f (1 ⊗ₜ eps) = g (1 ⊗ₜ eps))
    (he1 : f (eps ⊗ₜ 1) = g (eps ⊗ₜ 1)) (hee : f (eps ⊗ₜ eps) = g (eps ⊗ₜ eps)) : f = g := by
  apply ext2; intro x y
  have hx : TensorProduct.curry f x = TensorProduct.curry g x := by
    refine LinearMap.congr_fun (ext_linear ?_ ?_) x
    · exact ext_linear h11 h1e
    · exact ext_linear he1 hee
  exact LinearMap.congr_fun hx y

/-- Primitive comultiplication `Δ(a + b ε) = a (1 ⊗ 1) + b (ε ⊗ 1 + 1 ⊗ ε)` on
`AlphaTwoCoordRing`. -/
noncomputable def comulMap :
    AlphaTwoCoordRing →ₗ[ZMod 2] T2 (ZMod 2) AlphaTwoCoordRing where
  toFun x := fstHom x • (1 ⊗ₜ[ZMod 2] 1) + sndHom x • (eps ⊗ₜ[ZMod 2] 1 + 1 ⊗ₜ[ZMod 2] eps)
  map_add' x y := by simp only [map_add, add_smul]; abel
  map_smul' r x := by simp only [map_smul, RingHom.id_apply, smul_eq_mul, mul_smul, smul_add]

@[simp] theorem comulMap_one : comulMap 1 = 1 ⊗ₜ[ZMod 2] 1 := by simp [comulMap]
@[simp] theorem comulMap_eps : comulMap eps = eps ⊗ₜ[ZMod 2] 1 + 1 ⊗ₜ[ZMod 2] eps := by
  simp [comulMap]

noncomputable instance : Coalgebra (ZMod 2) AlphaTwoCoordRing where
  comul := comulMap
  counit := fstHom
  coassoc := by
    refine ext_linear ?_ ?_ <;>
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
        comulMap_one, comulMap_eps, map_add, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul,
        TensorProduct.tmul_add, TensorProduct.add_tmul, TensorProduct.assoc_tmul]
    abel
  rTensor_counit_comp_comul := by
    refine ext_linear ?_ ?_ <;>
      simp [comulMap_one, comulMap_eps]
  lTensor_counit_comp_comul := by
    refine ext_linear ?_ ?_ <;>
      simp [comulMap_one, comulMap_eps]

theorem comulMap_one_eq : Coalgebra.comul (R := ZMod 2) (1 : AlphaTwoCoordRing) = 1 := by
  change comulMap 1 = 1 ⊗ₜ[ZMod 2] 1
  exact comulMap_one

theorem comulMap_mul {a b : AlphaTwoCoordRing} :
    Coalgebra.comul (R := ZMod 2) (a * b) =
      Coalgebra.comul (R := ZMod 2) a * Coalgebra.comul (R := ZMod 2) b := by
  let lhs : T2 (ZMod 2) AlphaTwoCoordRing →ₗ[ZMod 2] T2 (ZMod 2) AlphaTwoCoordRing :=
    comulMap ∘ₗ LinearMap.mul' (ZMod 2) AlphaTwoCoordRing
  let rhs : T2 (ZMod 2) AlphaTwoCoordRing →ₗ[ZMod 2] T2 (ZMod 2) AlphaTwoCoordRing :=
    LinearMap.mul' (ZMod 2) (T2 (ZMod 2) AlphaTwoCoordRing) ∘ₗ TensorProduct.map comulMap comulMap
  have heq : lhs = rhs := by
    refine ext2_linear ?_ ?_ ?_ ?_
    · simp [lhs, rhs, Algebra.TensorProduct.tmul_mul_tmul]
    · simp [lhs, rhs, ← Algebra.TensorProduct.one_def]
    · simp [lhs, rhs, ← Algebra.TensorProduct.one_def]
    · simp only [lhs, rhs, LinearMap.coe_comp, Function.comp_apply, LinearMap.mul'_apply,
        TensorProduct.map_tmul, eps_mul_eps, map_zero, comulMap_eps, add_mul, mul_add,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, TensorProduct.zero_tmul,
        TensorProduct.tmul_zero, zero_add, add_zero]
      exact (zmod2_smul_add_self (eps ⊗ₜ[ZMod 2] eps)).symm
  exact LinearMap.congr_fun heq (a ⊗ₜ[ZMod 2] b)

noncomputable instance : Bialgebra (ZMod 2) AlphaTwoCoordRing :=
  Bialgebra.mk' (ZMod 2) AlphaTwoCoordRing fstHom_one (fun {_ _} ↦ fstHom_mul)
    comulMap_one_eq (fun {_ _} ↦ comulMap_mul)

noncomputable instance : HopfAlgebra (ZMod 2) AlphaTwoCoordRing where
  antipode := LinearMap.id
  mul_antipode_rTensor_comul := by
    refine ext_linear ?_ ?_
    · change (1 : AlphaTwoCoordRing) * 1 = algebraMap (ZMod 2) AlphaTwoCoordRing (fstHom 1)
      simp
    · change eps * 1 + 1 * eps = algebraMap (ZMod 2) AlphaTwoCoordRing (fstHom eps)
      simp [zmod2_smul_add_self]
  mul_antipode_lTensor_comul := by
    refine ext_linear ?_ ?_
    · change (1 : AlphaTwoCoordRing) * 1 = algebraMap (ZMod 2) AlphaTwoCoordRing (fstHom 1)
      simp
    · change eps * 1 + 1 * eps = algebraMap (ZMod 2) AlphaTwoCoordRing (fstHom eps)
      simp [zmod2_smul_add_self]

end AlphaTwoCoordRing

/-- Explicit algebra 2-cocycle `ξ((a₁ + b₁ ε) ⊗ (a₂ + b₂ ε)) = (b₁ b₂) • ε` on
`AlphaTwoCoordRing`. -/
noncomputable def alphaTwoXi :
    T2 (ZMod 2) AlphaTwoCoordRing →ₗ[ZMod 2] AlphaTwoCoordRing :=
  TensorProduct.lift
    (LinearMap.mk₂ (ZMod 2)
      (fun x y ↦ (AlphaTwoCoordRing.sndHom x * AlphaTwoCoordRing.sndHom y) • AlphaTwoCoordRing.eps)
      (fun _ _ _ ↦ by simp [map_add, add_mul, add_smul])
      (fun _ _ _ ↦ by simp [map_smul, mul_assoc, mul_smul])
      (fun _ _ _ ↦ by simp [map_add, mul_add, add_smul])
      (fun _ _ _ ↦ by simp [map_smul, mul_left_comm, mul_smul]))

@[simp]
theorem alphaTwoXi_tmul (x y : AlphaTwoCoordRing) :
    alphaTwoXi (x ⊗ₜ[ZMod 2] y) =
      (AlphaTwoCoordRing.sndHom x * AlphaTwoCoordRing.sndHom y) • AlphaTwoCoordRing.eps := rfl

/-- Hopf 2-cochain `(alphaTwoXi, 0)` on `AlphaTwoCoordRing` with trivial coalgebra deformation
(`ζ = 0`), as in Example 5.3 (TeX lines 1259–1262). -/
noncomputable def alphaTwoCochain : HopfTwoCochain (ZMod 2) AlphaTwoCoordRing :=
  ⟨alphaTwoXi, 0⟩

@[simp] theorem alphaTwoCochain_xi : alphaTwoCochain.xi = alphaTwoXi := rfl
@[simp] theorem alphaTwoCochain_zeta : alphaTwoCochain.zeta = 0 := rfl

theorem isNormalizedHopfTwoCocycle_alphaTwoCochain :
    IsNormalizedHopfTwoCocycle alphaTwoCochain := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro x y z
    refine AlphaTwoCoordRing.ext_fst_snd ?_ ?_
    · simp
    · simp only [alphaTwoCochain_xi, alphaTwoXi_tmul, map_add, map_smul,
        AlphaTwoCoordRing.sndHom_mul, AlphaTwoCoordRing.fstHom_eps, AlphaTwoCoordRing.sndHom_eps,
        smul_eq_mul, mul_one, mul_zero, zero_mul, zero_add, add_zero]
      ring
  · rw [isCoalgTwoCocycle_iff]; intro x; simp
  · intro x y
    let lhs : T2 (ZMod 2) AlphaTwoCoordRing →ₗ[ZMod 2] T2 (ZMod 2) AlphaTwoCoordRing :=
      AlphaTwoCoordRing.comulMap ∘ₗ alphaTwoXi
    let rhs : T2 (ZMod 2) AlphaTwoCoordRing →ₗ[ZMod 2] T2 (ZMod 2) AlphaTwoCoordRing :=
      (TensorProduct.map (LinearMap.mul' (ZMod 2) AlphaTwoCoordRing) alphaTwoXi +
        TensorProduct.map alphaTwoXi (LinearMap.mul' (ZMod 2) AlphaTwoCoordRing)) ∘ₗ
        (TensorProduct.tensorTensorTensorComm (ZMod 2) AlphaTwoCoordRing AlphaTwoCoordRing
          AlphaTwoCoordRing AlphaTwoCoordRing).toLinearMap ∘ₗ
        TensorProduct.map AlphaTwoCoordRing.comulMap AlphaTwoCoordRing.comulMap
    have heq : lhs = rhs := by
      refine AlphaTwoCoordRing.ext2_linear ?_ ?_ ?_ ?_
      · simp [lhs, rhs]
      · simp [lhs, rhs, TensorProduct.tmul_add]
      · simp [lhs, rhs, TensorProduct.add_tmul]
      · simp only [lhs, rhs, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
          alphaTwoXi_tmul, AlphaTwoCoordRing.sndHom_eps, AlphaTwoCoordRing.sndHom_one, mul_one,
          mul_zero, one_smul, zero_smul, AlphaTwoCoordRing.comulMap_eps,
          TensorProduct.map_tmul, TensorProduct.add_tmul, TensorProduct.tmul_add, map_add,
          TensorProduct.tensorTensorTensorComm_tmul, LinearMap.add_apply, LinearMap.mul'_apply,
          AlphaTwoCoordRing.eps_mul_eps, one_mul, TensorProduct.tmul_zero, TensorProduct.zero_tmul,
          add_zero, zero_add]
    simp only [alphaTwoCochain_xi, alphaTwoCochain_zeta, LinearMap.zero_apply, zero_mul,
      mul_zero, add_zero]
    exact LinearMap.congr_fun heq (x ⊗ₜ[ZMod 2] y)
  · intro x; simp [alphaTwoCochain_xi]
  · intro x; simp [alphaTwoCochain_xi]
  · ext x; simp
  · ext x; simp

/-- Normalized Hopf 2-cocycle `(alphaTwoXi, 0)` in `Ẑ²_Hf(𝒪(α₂), 𝒪(α₂))`. -/
noncomputable def alphaTwoHopfCocycle :
    normalizedHopfTwoCocycles (ZMod 2) AlphaTwoCoordRing :=
  ⟨alphaTwoCochain, isNormalizedHopfTwoCocycle_alphaTwoCochain⟩

@[simp] theorem alphaTwoHopfCocycle_zeta : alphaTwoHopfCocycle.1.zeta = 0 := rfl

/-- The algebra deformation class `[alphaTwoXi] ∈ H²_H(𝒪(α₂), 𝒪(α₂))` is non-zero. -/
theorem hopfToHochschildH2_alphaTwo_ne_zero :
    hopfToHochschildH2 (ZMod 2) AlphaTwoCoordRing (Submodule.Quotient.mk alphaTwoHopfCocycle) ≠
      0 := by
  intro h0
  change Submodule.Quotient.mk (hopfToHochschildCocycles (ZMod 2) AlphaTwoCoordRing
      alphaTwoHopfCocycle) = 0 at h0
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, mem_hochschildTwoCoboundaries_iff] at h0
  obtain ⟨f, hf⟩ := h0
  have heps := congr_arg
    (fun ψ : C2H (ZMod 2) AlphaTwoCoordRing ↦
      AlphaTwoCoordRing.sndHom (ψ (AlphaTwoCoordRing.eps ⊗ₜ[ZMod 2] AlphaTwoCoordRing.eps))) hf
  have hlhs : d1H (LinearMap.mul' (ZMod 2) AlphaTwoCoordRing) f
      (AlphaTwoCoordRing.eps ⊗ₜ[ZMod 2] AlphaTwoCoordRing.eps) = 0 := by
    rw [d1H_apply_tmul, LinearMap.mul'_apply, LinearMap.mul'_apply, LinearMap.mul'_apply,
      AlphaTwoCoordRing.eps_mul_eps, map_zero, sub_zero, mul_comm (f AlphaTwoCoordRing.eps)]
    exact zmod2_smul_add_self _
  change AlphaTwoCoordRing.sndHom
      (d1H (LinearMap.mul' (ZMod 2) AlphaTwoCoordRing) f
        (AlphaTwoCoordRing.eps ⊗ₜ[ZMod 2] AlphaTwoCoordRing.eps)) =
    AlphaTwoCoordRing.sndHom
      (alphaTwoXi (AlphaTwoCoordRing.eps ⊗ₜ[ZMod 2] AlphaTwoCoordRing.eps)) at heps
  rw [hlhs, map_zero, alphaTwoXi_tmul, AlphaTwoCoordRing.sndHom_eps, mul_one, one_smul,
    AlphaTwoCoordRing.sndHom_eps] at heps
  exact absurd heps (by decide)

/-- **Example 5.3 (`\label{ex:Hopf_algebra}`, TeX lines 1257–1264)**: applying Theorem 5.1
(`hopfToYBHH2_ne_zero_of_hochschild_ne_zero`) to `alphaTwoHopfCocycle` yields a non-zero
Yang–Baxter Hochschild cohomology class in `H²_YBH(𝒪(α₂), 𝒪(α₂))` even though the coalgebra
deformation vanishes (`alphaTwoHopfCocycle.1.zeta = 0`). -/
theorem hopfToYBHH2_alphaTwo_ne_zero :
    alphaTwoHopfCocycle.1.zeta = 0 ∧
      hopfToYBHH2 (ZMod 2) AlphaTwoCoordRing (Submodule.Quotient.mk alphaTwoHopfCocycle) ≠ 0 :=
  ⟨alphaTwoHopfCocycle_zeta,
    hopfToYBHH2_ne_zero_of_hochschild_ne_zero hopfToHochschildH2_alphaTwo_ne_zero⟩

/-- Both `Ĥ²_Hf(𝒪(α₂), 𝒪(α₂))` and `H²_YBH(𝒪(α₂), 𝒪(α₂))` are nontrivial. -/
theorem nontrivial_H2YBH_alphaTwo :
    Nontrivial (NormalizedHopfH2 (ZMod 2) AlphaTwoCoordRing) ∧
      Nontrivial (H2YBH (hopfBraidedAlgebraOfComm (ZMod 2) AlphaTwoCoordRing).mul
        (hopfBraidedAlgebraOfComm (ZMod 2) AlphaTwoCoordRing).yb) := by
  have hne := hopfToYBHH2_alphaTwo_ne_zero.2
  refine ⟨⟨⟨Submodule.Quotient.mk alphaTwoHopfCocycle, 0, fun h ↦ hne (by rw [h, map_zero])⟩⟩,
    ⟨⟨hopfToYBHH2 (ZMod 2) AlphaTwoCoordRing (Submodule.Quotient.mk alphaTwoHopfCocycle), 0, hne⟩⟩⟩

/-- **Corollary 4.2 + Example 5.3**: for every `n : ℕ`, the `n`-th iterated braided multiplication
`(𝒪(α₂))_{R^n}` has nontrivial second Yang–Baxter Hochschild cohomology. -/
theorem nontrivial_H2YBH_iterated_alphaTwo (n : ℕ) :
    let A := hopfBraidedAlgebraOfComm (ZMod 2) AlphaTwoCoordRing
    Nontrivial (H2YBH (A.iteratedBraidedMul n).mul (A.iteratedBraidedMul n).yb) :=
  @nontrivial_H2YBH_iteratedBraidedMul (ZMod 2) AlphaTwoCoordRing _ _ _
    (hopfBraidedAlgebraOfComm (ZMod 2) AlphaTwoCoordRing) nontrivial_H2YBH_alphaTwo.2 n

end Example5_3

end Papers.arxiv_2305_04173

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Asrorov, U. Bekbaev, I. Rakhimov,
   "Classification of Frobenius algebra structures on two-dimensional vector space over any base
   field", arXiv:2308.05246, https://arxiv.org/abs/2308.05246. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.TwoDimAlgebra.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Equiv.Defs
public import Papers.arxiv_2308_05246.CanonicalModels
public import Papers.arxiv_2308_05246.Defs

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Papers.arxiv_2308_05246.AssocProperties

/-!
# Automorphism Groups of Two-Dimensional Associative Algebras

Inverse-free stabilizer characterizations, `AlgAut M ≃* autSubgroup M`, exact matrix automorphism
groups across all characteristics, and finite-field counterexamples over `GF(4)`, `ZMod 2`, and
`ZMod 3` for `arXiv:2308.05246`, proved under standard Lean axioms.

## Main declarations and source correspondence

- Stabilizer API, `algAutEquivSubgroup`, `structMatrixAutEquiv`, `mem_autSubgroup_fix_unit`,
  `algPairOrbit_iff_of_autSubgroup`, `isInG1_iff_exists`–`isInAutA11_2_iff_exists`, and subgroup
  equivalences (`isInG5_gl2Neg_iff`, `isInAutA11_2_*_iff`).
- `main.tex` Section 2 (`AutChar0`, `AutChar2`, `AutChar3`):
  `mem_autSubgroup_algA3_100_iff` through `mem_autSubgroup_algA3_3_2a42_iff` and counterexamples
  `erratum_aut_algA4_2_zero_gf4` through `erratum_aut_algA13_3_zmod3`.
-/

public section

open scoped NonUnitalAlgEquiv

namespace Papers.arxiv_2308_05246

open TwoDimAlgebra TwoDimAlgebra.StructMatrix

section AutomorphismSubgroup
variable {F : Type*} [Field F]

/-- Matrix `g` stabilizes `M` under `changeBasis` iff its columns `u₁, u₂` satisfy the same
multiplication table as `(M.e₁, M.e₂)`. -/
theorem mem_autSubgroup_iff_basis (M : StructMatrix F) (g : GL (Fin 2) F) :
    g ∈ autSubgroup M ↔
      let u₁ : M.Alg := M.mkVec (g 0 0) (g 1 0); let u₂ : M.Alg := M.mkVec (g 0 1) (g 1 1)
      u₁ * u₁ = M.α₁ • u₁ + M.β₁ • u₂ ∧ u₁ * u₂ = M.α₂ • u₁ + M.β₂ • u₂ ∧
      u₂ * u₁ = M.α₃ • u₁ + M.β₃ • u₂ ∧ u₂ * u₂ = M.α₄ • u₁ + M.β₄ • u₂ := by
  let N := M.changeBasis g; let e := M.changeBasisAlgEquiv g
  let u₁ : M.Alg := M.mkVec (g 0 0) (g 1 0); let u₂ : M.Alg := M.mkVec (g 0 1) (g 1 1)
  obtain ⟨hi00, hi01, hi10, hi11⟩ := gl2_inv_mul_entries g
  have hu1 : e u₁ = N.e₁ := by
    ext <;> simp only [N, e, u₁, changeBasisAlgEquiv_apply_fst, changeBasisAlgEquiv_apply_snd,
      mkVec_fst, mkVec_snd, e₁_fst, e₁_snd] <;>
      first | linear_combination hi00 | linear_combination hi10
  have hu2 : e u₂ = N.e₂ := by
    ext <;> simp only [N, e, u₂, changeBasisAlgEquiv_apply_fst, changeBasisAlgEquiv_apply_snd,
      mkVec_fst, mkVec_snd, e₂_fst, e₂_snd] <;>
      first | linear_combination hi01 | linear_combination hi11
  have hlin (a b : F) : e (a • u₁ + b • u₂) = N.mkVec a b := by
    rw [map_add e, map_smul e, map_smul e, hu1, hu2]; ext <;> simp
  have heq (p : M.Alg) (a b : F) : p = a • u₁ + b • u₂ ↔ (e p).fst = a ∧ (e p).snd = b :=
    ⟨fun hp ↦ by rw [hp, hlin]; exact ⟨mkVec_fst _ a b, mkVec_snd _ a b⟩,
     fun ⟨h1, h2⟩ ↦ EquivLike.injective e (by rw [hlin]; ext <;> simp [h1, h2])⟩
  rw [mem_autSubgroup_iff, StructMatrix.ext_iff]
  change _ ↔ u₁ * u₁ = M.α₁ • u₁ + M.β₁ • u₂ ∧ u₁ * u₂ = M.α₂ • u₁ + M.β₂ • u₂ ∧
    u₂ * u₁ = M.α₃ • u₁ + M.β₃ • u₂ ∧ u₂ * u₂ = M.α₄ • u₁ + M.β₄ • u₂
  rw [heq (u₁ * u₁), heq (u₁ * u₂), heq (u₂ * u₁), heq (u₂ * u₂)]
  simp only [map_mul, hu1, hu2, e₁_mul_e₁, e₁_mul_e₂, e₂_mul_e₁, e₂_mul_e₂, mkVec_fst, mkVec_snd]
  tauto

/-- Explicit eight scalar polynomial equations characterizing `g ∈ autSubgroup M`. -/
theorem mem_autSubgroup_iff_coords (M : StructMatrix F) (g : GL (Fin 2) F) :
    g ∈ autSubgroup M ↔
      let a := g 0 0; let b := g 0 1; let c := g 1 0; let d := g 1 1
      (M.α₁ * a * a + M.α₂ * a * c + M.α₃ * c * a + M.α₄ * c * c = M.α₁ * a + M.β₁ * b ∧
       M.β₁ * a * a + M.β₂ * a * c + M.β₃ * c * a + M.β₄ * c * c = M.α₁ * c + M.β₁ * d) ∧
      (M.α₁ * a * b + M.α₂ * a * d + M.α₃ * c * b + M.α₄ * c * d = M.α₂ * a + M.β₂ * b ∧
       M.β₁ * a * b + M.β₂ * a * d + M.β₃ * c * b + M.β₄ * c * d = M.α₂ * c + M.β₂ * d) ∧
      (M.α₁ * b * a + M.α₂ * b * c + M.α₃ * d * a + M.α₄ * d * c = M.α₃ * a + M.β₃ * b ∧
       M.β₁ * b * a + M.β₂ * b * c + M.β₃ * d * a + M.β₄ * d * c = M.α₃ * c + M.β₃ * d) ∧
      (M.α₁ * b * b + M.α₂ * b * d + M.α₃ * d * b + M.α₄ * d * d = M.α₄ * a + M.β₄ * b ∧
       M.β₁ * b * b + M.β₂ * b * d + M.β₃ * d * b + M.β₄ * d * d = M.α₄ * c + M.β₄ * d) := by
  rw [mem_autSubgroup_iff_basis]
  simp only [Alg.ext_iff, mul_fst, mul_snd, smul_fst, smul_snd, add_fst, add_snd,
    mkVec_fst, mkVec_snd]
  constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩, ⟨h7, h8⟩⟩ <;>
    exact ⟨⟨by linear_combination h1, by linear_combination h2⟩,
      ⟨by linear_combination h3, by linear_combination h4⟩,
      ⟨by linear_combination h5, by linear_combination h6⟩,
      ⟨by linear_combination h7, by linear_combination h8⟩⟩

private theorem alg_map_decomp {M : StructMatrix F} (φ : M.Alg ≃ₙₐ[F] M.Alg) (u : M.Alg) :
    φ u = u.fst • φ M.e₁ + u.snd • φ M.e₂ := by
  conv_lhs => rw [show u = u.fst • M.e₁ + u.snd • M.e₂ by ext <;> simp]
  simp [map_add, map_smul]

private theorem alg_aut_mat_mul {M : StructMatrix F} (φ ψ : M.Alg ≃ₙₐ[F] M.Alg)
    (h1 : φ (ψ M.e₁) = M.e₁) (h2 : φ (ψ M.e₂) = M.e₂) :
    mat2 (φ M.e₁).fst (φ M.e₂).fst (φ M.e₁).snd (φ M.e₂).snd *
      mat2 (ψ M.e₁).fst (ψ M.e₂).fst (ψ M.e₁).snd (ψ M.e₂).snd = 1 := by
  rw [alg_map_decomp] at h1 h2; ext i j; fin_cases i <;> fin_cases j <;> first
    | simpa [Matrix.mul_apply, Fin.sum_univ_two, mul_comm] using congrArg Alg.fst h1
    | simpa [Matrix.mul_apply, Fin.sum_univ_two, mul_comm] using congrArg Alg.fst h2
    | simpa [Matrix.mul_apply, Fin.sum_univ_two, mul_comm] using congrArg Alg.snd h1
    | simpa [Matrix.mul_apply, Fin.sum_univ_two, mul_comm] using congrArg Alg.snd h2

/-- Bijection between algebra automorphisms `M.Alg ≃ₙₐ[F] M.Alg` and `autSubgroup M`, sending
`φ` to the matrix whose columns are `φ(M.e₁)` and `φ(M.e₂)`. -/
def algAutEquivSubgroup (M : StructMatrix F) : (M.Alg ≃ₙₐ[F] M.Alg) ≃ autSubgroup M where
  toFun φ :=
    let g : GL (Fin 2) F := ⟨mat2 (φ M.e₁).fst (φ M.e₂).fst (φ M.e₁).snd (φ M.e₂).snd,
      mat2 (φ.symm M.e₁).fst (φ.symm M.e₂).fst (φ.symm M.e₁).snd (φ.symm M.e₂).snd,
      alg_aut_mat_mul φ φ.symm (φ.apply_symm_apply M.e₁) (φ.apply_symm_apply M.e₂),
      alg_aut_mat_mul φ.symm φ (φ.symm_apply_apply M.e₁) (φ.symm_apply_apply M.e₂)⟩
    ⟨g, (mem_autSubgroup_iff_basis M g).mpr <| by
      rw [show M.mkVec (g 0 0) (g 1 0) = φ M.e₁ by ext <;> simp [g],
        show M.mkVec (g 0 1) (g 1 1) = φ M.e₂ by ext <;> simp [g]]
      exact ⟨by rw [← map_mul φ, M.e₁_mul_e₁, alg_map_decomp]; simp,
        by rw [← map_mul φ, M.e₁_mul_e₂, alg_map_decomp]; simp,
        by rw [← map_mul φ, M.e₂_mul_e₁, alg_map_decomp]; simp,
        by rw [← map_mul φ, M.e₂_mul_e₂, alg_map_decomp]; simp⟩⟩
  invFun g :=
    { toFun := fun v ↦ M.mkVec (g.1 0 0 * v.fst + g.1 0 1 * v.snd)
        (g.1 1 0 * v.fst + g.1 1 1 * v.snd)
      invFun := fun u ↦ M.mkVec (g.1⁻¹ 0 0 * u.fst + g.1⁻¹ 0 1 * u.snd)
        (g.1⁻¹ 1 0 * u.fst + g.1⁻¹ 1 1 * u.snd)
      left_inv := fun v ↦ by
        obtain ⟨h00, h01, h10, h11⟩ := gl2_inv_mul_entries g.1
        ext <;> simp only [mkVec_fst, mkVec_snd] <;>
          first | linear_combination v.fst * h00 + v.snd * h01
                | linear_combination v.fst * h10 + v.snd * h11
      right_inv := fun u ↦ by
        obtain ⟨h00, h01, h10, h11⟩ := gl2_mul_inv_entries g.1
        ext <;> simp only [mkVec_fst, mkVec_snd] <;>
          first | linear_combination u.fst * h00 + u.snd * h01
                | linear_combination u.fst * h10 + u.snd * h11
      map_mul' := fun u v ↦ by
        obtain ⟨h11, h12, h21, h22⟩ := (mem_autSubgroup_iff_basis M g.1).mp g.2
        have hdec (w : M.Alg) :
            M.mkVec (g.1 0 0 * w.fst + g.1 0 1 * w.snd) (g.1 1 0 * w.fst + g.1 1 1 * w.snd) =
              w.fst • M.mkVec (g.1 0 0) (g.1 1 0) + w.snd • M.mkVec (g.1 0 1) (g.1 1 1) := by
          ext <;> simp [mul_comm]
        rw [hdec u, hdec v]
        simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, h11, h12, h21, h22]
        ext <;> simp <;> ring
      map_add' := fun _ _ ↦ by ext <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext <;> simp <;> ring }
  left_inv φ := NonUnitalAlgEquiv.ext fun u ↦ by rw [alg_map_decomp φ u]; ext <;> simp <;> ring
  right_inv g := Subtype.ext <| Units.ext <| by ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `algAutEquivSubgroup` maps the identity automorphism to `1`. -/
theorem algAutEquivSubgroup_refl (M : StructMatrix F) :
    algAutEquivSubgroup M (NonUnitalAlgEquiv.refl F M.Alg) = 1 := by
  apply Subtype.ext; apply Units.ext
  ext i j; fin_cases i <;> fin_cases j <;> simp [algAutEquivSubgroup]

/-- `algAutEquivSubgroup` reverses `NonUnitalAlgEquiv.trans` into matrix multiplication. -/
theorem algAutEquivSubgroup_trans (M : StructMatrix F) (φ ψ : M.Alg ≃ₙₐ[F] M.Alg) :
    algAutEquivSubgroup M (ψ.trans φ) = algAutEquivSubgroup M φ * algAutEquivSubgroup M ψ := by
  have h00 (θ) : (algAutEquivSubgroup M θ).1.1 0 0 = (θ M.e₁).fst := mat2_0_0 _ _ _ _
  have h01 (θ) : (algAutEquivSubgroup M θ).1.1 0 1 = (θ M.e₂).fst := mat2_0_1 _ _ _ _
  have h10 (θ) : (algAutEquivSubgroup M θ).1.1 1 0 = (θ M.e₁).snd := mat2_1_0 _ _ _ _
  have h11 (θ) : (algAutEquivSubgroup M θ).1.1 1 1 = (θ M.e₂).snd := mat2_1_1 _ _ _ _
  apply Subtype.ext; apply Units.ext
  ext i j; simp only [Subgroup.coe_mul, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one,
    h00, h01, h10, h11, NonUnitalAlgEquiv.trans_apply] <;>
    first | (rw [alg_map_decomp φ (ψ M.e₁)]; simp; ring)
          | (rw [alg_map_decomp φ (ψ M.e₂)]; simp; ring)

/-- `algAutEquivSubgroup` maps inverse automorphisms to matrix inverses. -/
theorem algAutEquivSubgroup_symm (M : StructMatrix F) (φ : M.Alg ≃ₙₐ[F] M.Alg) :
    algAutEquivSubgroup M φ.symm = (algAutEquivSubgroup M φ)⁻¹ := by
  have htr : φ.symm.trans φ = NonUnitalAlgEquiv.refl F M.Alg :=
    NonUnitalAlgEquiv.ext fun x ↦ φ.apply_symm_apply x
  apply mul_left_cancel (a := algAutEquivSubgroup M φ)
  rw [mul_inv_cancel, ← algAutEquivSubgroup_trans, htr, algAutEquivSubgroup_refl]

/-- Group isomorphism `AlgAut M ≃* autSubgroup M` between automorphisms and `autSubgroup`. -/
def structMatrixAutEquiv (M : StructMatrix F) : AlgAut M ≃* autSubgroup M where
  toFun φ := algAutEquivSubgroup M φ.toEquiv
  invFun g := ⟨(algAutEquivSubgroup M).symm g⟩
  left_inv φ := AlgAut.ext ((algAutEquivSubgroup M).left_inv φ.toEquiv)
  right_inv g := (algAutEquivSubgroup M).right_inv g
  map_mul' φ ψ := algAutEquivSubgroup_trans M φ.toEquiv ψ.toEquiv

/-- Every matrix in `autSubgroup M` fixes any two-sided multiplicative unit of `M.Alg`. -/
theorem mem_autSubgroup_fix_unit {M : StructMatrix F} {u : M.Alg} (hu : IsTwoSidedUnit u)
    {g : GL (Fin 2) F} (hg : g ∈ autSubgroup M) :
    M.mkVec (g 0 0 * u.fst + g 0 1 * u.snd) (g 1 0 * u.fst + g 1 1 * u.snd) = u := by
  let φ := (algAutEquivSubgroup M).symm ⟨g, hg⟩
  exact eq_of_isTwoSidedUnit ((isTwoSidedUnit_map_iff φ u).mpr hu) hu

/-- Bridge `AlgPairOrbit M` to `BilinOrbitEquiv P` from a characterization of `autSubgroup M`. -/
theorem algPairOrbit_iff_of_autSubgroup {M : StructMatrix F} {P : GL (Fin 2) F → Prop}
    (hAut : ∀ g : GL (Fin 2) F, g ∈ autSubgroup M ↔ P g) (S T : Matrix (Fin 2) (Fin 2) F) :
    AlgPairOrbit M S T ↔ BilinOrbitEquiv P S T :=
  algPairOrbit_iff_bilinOrbitEquiv (fun g ↦ (mem_autSubgroup_iff M g).symm.trans (hAut g)) S T
end AutomorphismSubgroup

section SubgroupCharacterizations
variable {F : Type*} [Field F]

private theorem gl2_det_nz (g : GL (Fin 2) F) : g 0 0 * g 1 1 - g 0 1 * g 1 0 ≠ 0 := by
  simpa [Matrix.det_fin_two] using Matrix.GeneralLinearGroup.det_ne_zero g

/-- Explicit matrix parameterization of `G₁`. -/
theorem isInG1_iff_exists (g : GL (Fin 2) F) :
    isInG1 g ↔ ∃ t : F, ∃ ht : t ≠ 0, g = gl2Mk 1 0 0 t (by simpa using ht) := by
  rw [isInG1_iff]; refine ⟨fun ⟨h00, h01, h10⟩ ↦ ⟨g 1 1,
    by simpa [h00, h01, h10] using gl2_det_nz g, gl2_eq_mk_entries h00 h01 h10 rfl⟩,
    fun ⟨t, ht, hg⟩ ↦ by subst hg; simp⟩
/-- Explicit matrix parameterization of `G₂`. -/
theorem isInG2_iff_exists (g : GL (Fin 2) F) :
    isInG2 g ↔ ∃ s t : F, ∃ ht : t ≠ 0, g = gl2Mk 1 0 s t (by simpa using ht) := by
  rw [isInG2_iff]; refine ⟨fun ⟨h00, h01⟩ ↦ ⟨g 1 0, g 1 1, by simpa [h00, h01] using gl2_det_nz g,
    gl2_eq_mk_entries h00 h01 rfl rfl⟩, fun ⟨s, t, ht, hg⟩ ↦ by subst hg; simp⟩
/-- Explicit matrix parameterization of `G₃`. -/
theorem isInG3_iff_exists (g : GL (Fin 2) F) :
    isInG3 g ↔ ∃ s : F, g = gl2Mk 1 0 s 1 (by simp) := by
  rw [isInG3_iff]; exact ⟨fun ⟨h00, h01, h11⟩ ↦ ⟨g 1 0, gl2_eq_mk_entries h00 h01 rfl h11⟩,
    fun ⟨s, hg⟩ ↦ by subst hg; simp⟩
/-- Explicit matrix parameterization of `G₄`. -/
theorem isInG4_iff_exists (g : GL (Fin 2) F) :
    isInG4 g ↔ ∃ p s : F, ∃ hp : p ≠ 0, g = gl2Mk p 0 s (p ^ 2) (by simp [hp]) := by
  rw [isInG4_iff]; refine ⟨fun ⟨h01, h11⟩ ↦ ?_, fun ⟨p, s, hp, hg⟩ ↦ by subst hg; simp⟩
  exact ⟨g 0 0, g 1 0, fun h0 ↦ gl2_det_nz g (by simp [h0, h01, h11]),
    gl2_eq_mk_entries rfl h01 rfl h11⟩
/-- Explicit matrix parameterization of `G₅`. -/
theorem isInG5_iff_exists (g : GL (Fin 2) F) :
    isInG5 g ↔ ∃ p s : F, ∃ hp : (2 : F) ≠ 0 ∧ p ≠ 0,
      g = gl2Mk p 0 s (2 * p ^ 2) (by simp [hp.1, hp.2]) := by
  rw [isInG5_iff]; refine ⟨fun ⟨h01, h11⟩ ↦ ?_, fun ⟨p, s, hp, hg⟩ ↦ by subst hg; simp⟩
  exact ⟨g 0 0, g 1 0, ⟨fun h0 ↦ gl2_det_nz g (by simp [h0, h01, h11]),
    fun h0 ↦ gl2_det_nz g (by simp [h0, h01, h11])⟩, gl2_eq_mk_entries rfl h01 rfl h11⟩
/-- Explicit matrix parameterization of `G_{6, β₁}`. -/
theorem isInG6_iff_exists (β₁ : F) (g : GL (Fin 2) F) :
    isInG6 β₁ g ↔ ∃ p : F, ∃ hp : p ≠ 0, g = gl2Mk p 0 (β₁ * (p - 1)) 1 (by simpa using hp) := by
  rw [isInG6_iff]; refine ⟨fun ⟨h01, h10, h11⟩ ↦ ⟨g 0 0, by simpa [h01, h11] using gl2_det_nz g,
    gl2_eq_mk_entries rfl h01 h10 h11⟩, fun ⟨p, hp, hg⟩ ↦ by subst hg; simp⟩
/-- Explicit matrix parameterization of `G₇`. -/
theorem isInG7_iff_exists (g : GL (Fin 2) F) :
    isInG7 g ↔ ∃ t : F, ∃ ht : t ≠ 0, g = gl2Mk 1 0 (1 + 2 * t) t (by simpa using ht) := by
  rw [isInG7_iff]; refine ⟨fun ⟨h00, h01, h10⟩ ↦ ⟨g 1 1, by simpa [h00, h01] using gl2_det_nz g,
    gl2_eq_mk_entries h00 h01 h10 rfl⟩, fun ⟨t, ht, hg⟩ ↦ by subst hg; simp⟩
/-- Explicit matrix parameterization of `G₈`. -/
theorem isInG8_iff_exists (g : GL (Fin 2) F) :
    isInG8 g ↔ ∃ t : F, ∃ ht : t = 1 ∨ t = -1,
      g = gl2Mk 1 0 0 t (by rcases ht with rfl | rfl <;> simp) := by
  rw [isInG8_iff]; exact ⟨fun ⟨h00, h01, h10, h11⟩ ↦ ⟨g 1 1, h11,
    gl2_eq_mk_entries h00 h01 h10 rfl⟩, fun ⟨t, ht, hg⟩ ↦ by subst hg; simp [ht]⟩
/-- Over any field, `isInAutA4_2 g` holds iff `g` is `[[1, 0], [0, 1]]` or `[[1, 0], [1, 1]]`. -/
theorem isInAutA4_2_iff_exists_or (g : GL (Fin 2) F) :
    isInAutA4_2 g ↔ g = gl2Mk 1 0 0 1 (by simp) ∨ g = gl2Mk 1 0 1 1 (by simp) := by
  rw [isInAutA4_2_iff]
  refine ⟨fun ⟨h00, h01, hsq, h11⟩ ↦ ?_, fun h ↦ by rcases h with h | h <;> (subst h; simp)⟩
  rcases mul_eq_zero.mp (show g 1 0 * (g 1 0 - 1) = 0 by linear_combination hsq) with h0 | h1
  · exact Or.inl (gl2_eq_mk_entries h00 h01 h0 h11)
  · exact Or.inr (gl2_eq_mk_entries h00 h01 (sub_eq_zero.mp h1) h11)
/-- Explicit matrix parameterization of `isInAutA11_2 β₁`. -/
theorem isInAutA11_2_iff_exists (β₁ : F) (g : GL (Fin 2) F) :
    isInAutA11_2 β₁ g ↔ ∃ p s : F, ∃ hp : p ≠ 0, s ^ 2 = β₁ * (p - 1) ^ 2 ∧
      g = gl2Mk p 0 s 1 (by simpa using hp) := by
  rw [isInAutA11_2_iff]; refine ⟨fun ⟨h01, hsq, h11⟩ ↦ ⟨g 0 0, g 1 0,
    by simpa [h01, h11] using gl2_det_nz g, hsq, gl2_eq_mk_entries rfl h01 rfl h11⟩,
    fun ⟨p, s, hp, hsq, hg⟩ ↦ by subst hg; simp [hsq]⟩
/-- In characteristic `3`, negating `g` identifies `G₅` with `G₄`. -/
theorem isInG5_gl2Neg_iff (h3 : (3 : F) = 0) (g : GL (Fin 2) F) :
    isInG5 (gl2Neg g) ↔ isInG4 g := by
  simp only [isInG5_iff, isInG4_iff, gl2Neg_0_1, gl2Neg_1_1, gl2Neg_0_0, neg_eq_zero, neg_sq]
  constructor <;> rintro ⟨h01, h11⟩ <;> exact ⟨h01, by linear_combination -h11 - g 0 0 ^ 2 * h3⟩
/-- For `β₁ = 0`, `isInAutA11_2 β₁` coincides with `G_{6, 0}`. -/
theorem isInAutA11_2_eq_zero_iff {β₁ : F} (hβ : β₁ = 0) (g : GL (Fin 2) F) :
    isInAutA11_2 β₁ g ↔ isInG6 0 g := by subst hβ; simp [isInAutA11_2_iff, isInG6_iff]
/-- In characteristic `2`, when `γ ^ 2 = β₁`, `isInAutA11_2 β₁` coincides with `G_{6, γ}`. -/
theorem isInAutA11_2_sq_iff (h2 : (2 : F) = 0) {β₁ γ : F} (hγ : γ ^ 2 = β₁)
    (g : GL (Fin 2) F) : isInAutA11_2 β₁ g ↔ isInG6 γ g := by
  simp only [isInAutA11_2_iff, isInG6_iff, ← hγ]
  refine ⟨fun ⟨hb, hc, hd⟩ ↦ ⟨hb, sub_eq_zero.mp (sq_eq_zero_iff.mp
    (by linear_combination hc + (γ ^ 2 * (g 0 0 - 1) ^ 2 - g 1 0 * γ * (g 0 0 - 1)) * h2)), hd⟩,
    fun ⟨hb, hc, hd⟩ ↦ ⟨hb, by rw [hc]; ring, hd⟩⟩
/-- When `β₁` is not a square in `F`, `isInAutA11_2 β₁` collapses to `{1}`. -/
theorem isInAutA11_2_nonsquare_iff {β₁ : F} (hns : ¬ ∃ γ : F, γ ^ 2 = β₁)
    (g : GL (Fin 2) F) : isInAutA11_2 β₁ g ↔ g = 1 := by
  rw [isInAutA11_2_iff]; refine ⟨fun ⟨hb, hc, hd⟩ ↦ ?_, fun h ↦ by subst h; simp⟩
  have ha : g 0 0 = 1 := by
    by_contra ha1; refine hns ⟨g 1 0 * (g 0 0 - 1)⁻¹, ?_⟩
    field_simp [sub_ne_zero.mpr ha1]; linear_combination hc
  have hc0 : g 1 0 = 0 := by
    rw [ha, sub_self, zero_pow (by decide), mul_zero] at hc; exact sq_eq_zero_iff.mp hc
  apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hb, hc0, hd]
end SubgroupCharacterizations

section AutTheorems
variable {F : Type*} [Field F]

/-- The automorphism subgroup of `A_3(1, 0, 0)` is `G₁`. -/
theorem mem_autSubgroup_algA3_100_iff (g : GL (Fin 2) F) :
    g ∈ autSubgroup (algA3_100 F) ↔ isInG1 g := by
  rw [mem_autSubgroup_iff_coords, isInG1_iff]
  simp only [algA3_100_entries, one_mul, zero_mul, add_zero]
  refine ⟨fun ⟨⟨ha1, hc1⟩, ⟨ha2, _⟩, _, _⟩ ↦ ?_, fun ⟨h00, h01, h10⟩ ↦ by simp [h00, h01, h10]⟩
  have ha0 : g 0 0 ≠ 0 := fun h0 ↦
    gl2_det_nz g (by simp [h0, (by simpa [h0] using hc1.symm : g 1 0 = 0)])
  have ha : g 0 0 = 1 := mul_left_cancel₀ ha0 (by simpa using ha1)
  exact ⟨ha, by simpa [ha] using ha2, by simpa [ha] using hc1.symm⟩
/-- The automorphism subgroup of `A_3(1, 0, 1)` is `G₂`. -/
theorem mem_autSubgroup_algA3_101_iff (g : GL (Fin 2) F) :
    g ∈ autSubgroup (algA3_101 F) ↔ isInG2 g := by
  rw [mem_autSubgroup_iff_coords, isInG2_iff]
  simp only [algA3_101_entries, one_mul, zero_mul, add_zero, zero_add]
  refine ⟨fun ⟨⟨ha1, hc1⟩, _, ⟨hb1, _⟩, _⟩ ↦ ?_, fun ⟨h00, h01⟩ ↦ by simp [h00, h01]⟩
  have ha0 : g 0 0 ≠ 0 := fun h0 ↦
    gl2_det_nz g (by simp [h0, (by simpa [h0] using hc1.symm : g 1 0 = 0)])
  have ha : g 0 0 = 1 := mul_left_cancel₀ ha0 (by simpa using ha1)
  exact ⟨ha, by simpa [ha] using hb1⟩
/-- In characteristic `≠ 2`, the automorphism subgroup of `A_3(1/2, 0, 0)` is `G₂`. -/
theorem mem_autSubgroup_algA3_half00_iff (h2 : (2 : F) ≠ 0) (g : GL (Fin 2) F) :
    g ∈ autSubgroup (algA3_half00 F) ↔ isInG2 g := by
  rw [mem_autSubgroup_iff_coords, isInG2_iff]
  simp only [algA3_half00_entries, zero_mul, add_zero, zero_add]
  refine ⟨fun ⟨⟨ha1, hc1⟩, ⟨hb1, _⟩, _, _⟩ ↦ ?_, fun ⟨h00, h01⟩ ↦ by simp [h00, h01]⟩
  have ha0 : g 0 0 ≠ 0 := fun h0 ↦ by
    simp only [h0, mul_zero] at hc1
    exact gl2_det_nz g (by simp [h0, (mul_eq_zero.mp hc1.symm).resolve_left (inv_ne_zero h2)])
  have ha : g 0 0 = 1 :=
    mul_left_cancel₀ ha0 (mul_left_cancel₀ (inv_ne_zero h2) (by linear_combination ha1))
  exact ⟨ha, mul_left_cancel₀ (inv_ne_zero h2)
    (by rw [ha, mul_one] at hb1; linear_combination hb1)⟩
/-- General characterization of `autSubgroup (algA3_half_a4_half α₄)` when `2 ≠ 0` in `F`. -/
theorem mem_autSubgroup_algA3_half_a4_half_gen_iff (h2 : (2 : F) ≠ 0) (α₄ : F)
    (g : GL (Fin 2) F) :
    g ∈ autSubgroup (algA3_half_a4_half α₄) ↔
      g 0 0 = 1 ∧ g 0 1 = 0 ∧ g 1 0 = 0 ∧ α₄ * (g 1 1) ^ 2 = α₄ := by
  constructor
  · intro hg
    have hfix := mem_autSubgroup_fix_unit (isTwoSidedUnit_algA3_half_a4_half h2 α₄) hg
    have h0 := congrArg Alg.fst hfix; simp only [mkVec_fst, mkVec_snd, mul_zero, add_zero] at h0
    have ha : g 0 0 = 1 := mul_left_cancel₀ h2 (by linear_combination h0)
    have h1 := congrArg Alg.snd hfix; simp only [mkVec_fst, mkVec_snd, mul_zero, add_zero] at h1
    have hc : g 1 0 = 0 := (mul_eq_zero.mp h1).resolve_right h2
    have hbas := (mem_autSubgroup_iff_coords (algA3_half_a4_half α₄) g).mp hg
    simp only [algA3_half_a4_half_entries] at hbas
    have hd0 : g 1 1 ≠ 0 := by simpa [ha, hc] using gl2_det_nz g
    have hb : g 0 1 = 0 := by
      have hsnd := hbas.2.2.2.2; simp only [hc, zero_mul, add_zero, zero_add] at hsnd
      have h2bd : (2⁻¹ * 2) * (g 0 1 * g 1 1) = 0 := by linear_combination hsnd
      rw [inv_mul_cancel₀ h2, one_mul, mul_eq_zero] at h2bd; exact h2bd.resolve_right hd0
    have hfst := hbas.2.2.2.1
    simp only [ha, hb, mul_zero, zero_mul, add_zero, zero_add, mul_one] at hfst
    exact ⟨ha, hb, hc, by linear_combination hfst⟩
  · rintro ⟨ha, hb, hc, hsq⟩; rw [mem_autSubgroup_iff_coords]
    simp only [algA3_half_a4_half_entries, ha, hb, hc, mul_one, mul_zero, zero_mul, add_zero,
      zero_add, and_self, true_and]
    exact ⟨by linear_combination hsq, trivial⟩
/-- In characteristic `≠ 2`, the automorphism subgroup of `A_3(1/2, 0, 1/2)` is `G₁`. -/
theorem mem_autSubgroup_algA3_half_0_half_iff (h2 : (2 : F) ≠ 0) (g : GL (Fin 2) F) :
    g ∈ autSubgroup (algA3_half_a4_half (0 : F)) ↔ isInG1 g := by
  rw [mem_autSubgroup_algA3_half_a4_half_gen_iff h2 0 g, isInG1_iff]; simp
/-- In characteristic `≠ 2`, `Aut(A_3(1/2, α₄, 1/2))` is `G₈` whenever `α₄ ≠ 0`. -/
theorem mem_autSubgroup_algA3_half_a4_half_iff (h2 : (2 : F) ≠ 0) {α₄ : F} (hα : α₄ ≠ 0)
    (g : GL (Fin 2) F) : g ∈ autSubgroup (algA3_half_a4_half α₄) ↔ isInG8 g := by
  rw [mem_autSubgroup_algA3_half_a4_half_gen_iff h2 α₄ g, isInG8_iff]
  have hsq : α₄ * g 1 1 ^ 2 = α₄ ↔ g 1 1 = 1 ∨ g 1 1 = -1 := by
    refine ⟨fun h ↦ ?_, fun h ↦ by rcases h with h | h <;> simp [h]⟩
    have h1 : g 1 1 ^ 2 = 1 := mul_left_cancel₀ hα (by simpa using h)
    rcases mul_eq_zero.mp (show (g 1 1 - 1) * (g 1 1 + 1) = 0 by linear_combination h1) with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  simp [hsq]
/-- Over any field, the automorphism subgroup of `A_{13}` (`A_{12,2}`, `A_{13,3}`) is `G₄`. -/
theorem mem_autSubgroup_algA13_iff (g : GL (Fin 2) F) :
    g ∈ autSubgroup (algA13 F) ↔ isInG4 g := by
  rw [mem_autSubgroup_iff_coords, isInG4_iff]
  simp only [algA13_entries, one_mul, zero_mul, add_zero, zero_add]
  exact ⟨fun ⟨⟨hb1, hd1⟩, _, _, _⟩ ↦ ⟨hb1.symm, by linear_combination -hd1⟩,
    fun ⟨hb, hd⟩ ↦ by simp [hb, hd, sq]⟩
/-- Over any field, the automorphism subgroup of `A_{6,2}(1, 0)` is `G₂`. -/
theorem mem_autSubgroup_algA6_2_iff (g : GL (Fin 2) F) :
    g ∈ autSubgroup (algA6_2 F) ↔ isInG2 g := by
  rw [mem_autSubgroup_iff_coords, isInG2_iff]
  simp only [algA6_2_entries, one_mul, zero_mul, add_zero, zero_add]
  refine ⟨fun ⟨⟨ha1, hc1⟩, ⟨hb1, _⟩, _, _⟩ ↦ ?_, fun ⟨h00, h01⟩ ↦ by simp [h00, h01]⟩
  have ha0 : g 0 0 ≠ 0 := fun h0 ↦
    gl2_det_nz g (by simp [h0, (by simpa [h0] using hc1.symm : g 1 0 = 0)])
  have ha : g 0 0 = 1 := mul_left_cancel₀ ha0 (by simpa using ha1)
  exact ⟨ha, by simpa [ha] using hb1⟩
/-- In characteristic `2`, the automorphism subgroup of `A_{4,2}(1, β₁, 0)` is `isInAutA4_2`. -/
theorem mem_autSubgroup_algA4_2_iff (h2 : (2 : F) = 0) (β₁ : F) (g : GL (Fin 2) F) :
    g ∈ autSubgroup (algA4_2 β₁) ↔ isInAutA4_2 g := by
  rw [isInAutA4_2_iff]; constructor
  · intro hg
    have hfix := mem_autSubgroup_fix_unit (isTwoSidedUnit_algA4_2 β₁) hg
    have hb : g 0 1 = 0 := by simpa using congrArg Alg.fst hfix
    have hd : g 1 1 = 1 := by simpa using congrArg Alg.snd hfix
    have ha0 : g 0 0 ≠ 0 := by simpa [hb, hd] using gl2_det_nz g
    have hbas := (mem_autSubgroup_iff_coords (algA4_2 β₁) g).mp hg
    simp only [algA4_2_entries] at hbas
    have ha : g 0 0 = 1 := by
      have hfst := hbas.1.1; simp only [hb, one_mul, zero_mul, mul_zero, add_zero] at hfst
      exact mul_left_cancel₀ ha0
        (by linear_combination hfst - (g 0 0 * g 1 0) * h2 + mul_one (g 0 0))
    have hsnd := hbas.1.2; simp only [ha, hd, mul_one, one_mul, zero_mul, add_zero] at hsnd
    exact ⟨ha, hb, by linear_combination hsnd, hd⟩
  · rintro ⟨ha, hb, hsq, hd⟩; rw [mem_autSubgroup_iff_coords]
    simp only [algA4_2_entries, ha, hb, hd, one_mul, mul_one, zero_mul, mul_zero, add_zero,
      zero_add, and_self, and_true]
    exact ⟨by linear_combination g 1 0 * h2, by linear_combination hsq⟩
/-- In characteristic `2`, the automorphism subgroup of `A_{11,2}(β₁)` is `isInAutA11_2 β₁`. -/
theorem mem_autSubgroup_algA11_2_iff (h2 : (2 : F) = 0) (β₁ : F) (g : GL (Fin 2) F) :
    g ∈ autSubgroup (algA11_2 β₁) ↔ isInAutA11_2 β₁ g := by
  rw [isInAutA11_2_iff]; constructor
  · intro hg
    have hfix := mem_autSubgroup_fix_unit (isTwoSidedUnit_algA11_2 β₁) hg
    have hb : g 0 1 = 0 := by simpa using congrArg Alg.fst hfix
    have hd : g 1 1 = 1 := by simpa using congrArg Alg.snd hfix
    have hbas := (mem_autSubgroup_iff_coords (algA11_2 β₁) g).mp hg
    simp only [algA11_2_entries] at hbas
    have hsnd := hbas.1.2; simp only [hd, one_mul, mul_one, zero_mul, add_zero, zero_add] at hsnd
    exact ⟨hb, by linear_combination hsnd + (β₁ * g 0 0 - β₁ * g 0 0 ^ 2) * h2, hd⟩
  · rintro ⟨hb, hsq, hd⟩; rw [mem_autSubgroup_iff_coords]
    simp only [algA11_2_entries, hb, hd, one_mul, mul_one, zero_mul, mul_zero, add_zero, zero_add,
      and_self, and_true]
    exact ⟨by linear_combination g 0 0 * g 1 0 * h2,
      by linear_combination hsq + (β₁ * g 0 0 ^ 2 - β₁ * g 0 0) * h2⟩
/-- In characteristic `3`, the automorphism subgroup of `A_{3,3}(2, 0, 0)` is `G₂`. -/
theorem mem_autSubgroup_algA3_3_200_iff (h3 : (3 : F) = 0) (g : GL (Fin 2) F) :
    g ∈ autSubgroup (algA3_3_200 F) ↔ isInG2 g := by
  rw [algA3_3_200_eq_algA3_half00 h3]
  exact mem_autSubgroup_algA3_half00_iff (two_ne_zero_of_three_eq_zero h3) g
/-- In characteristic `3`, the automorphism subgroup of `A_{3,3}(2, 0, 2)` is `G₁`. -/
theorem mem_autSubgroup_algA3_3_2_0_2_iff (h3 : (3 : F) = 0) (g : GL (Fin 2) F) :
    g ∈ autSubgroup (algA3_3_2a42 (0 : F)) ↔ isInG1 g := by
  rw [algA3_3_2a42_eq_algA3_half_a4_half h3]
  exact mem_autSubgroup_algA3_half_0_half_iff (two_ne_zero_of_three_eq_zero h3) g
/-- In characteristic `3`, `Aut(A_{3,3}(2, α₄, 2))` is `G₈` whenever `α₄ ≠ 0`. -/
theorem mem_autSubgroup_algA3_3_2a42_iff (h3 : (3 : F) = 0) {α₄ : F} (hα : α₄ ≠ 0)
    (g : GL (Fin 2) F) : g ∈ autSubgroup (algA3_3_2a42 α₄) ↔ isInG8 g := by
  rw [algA3_3_2a42_eq_algA3_half_a4_half h3]
  exact mem_autSubgroup_algA3_half_a4_half_iff (two_ne_zero_of_three_eq_zero h3) hα g
end AutTheorems

section Counterexamples

/-- Over `GF(4)`, the scaling `[[t, 0], [0, 1]]` does not stabilize `A_{4,2}(1, 0, 0)`. -/
theorem erratum_aut_algA4_2_zero_gf4 :
    let g := gl2Mk gf4Root 0 0 1 (by simp [gf4Root_ne_zero])
    (g 0 0 ≠ 0 ∧ g 0 1 = 0 ∧ g 1 1 = 1) ∧ g ∉ autSubgroup (algA4_2 (0 : GF4)) := by
  refine ⟨⟨by simp [gf4Root_ne_zero], rfl, rfl⟩, fun hg ↦ ?_⟩
  rw [mem_autSubgroup_algA4_2_iff gf4_two_eq_zero, isInAutA4_2_iff] at hg
  exact gf4Root_ne_one hg.1
/-- Over `GF(4)`, the shear `[[1, 0], [t, 1]]` does not stabilize `A_{4,2}(1, 0, 0)`. -/
theorem erratum_aut_algA4_2_zero_gf4_shear :
    let g := gl2Mk 1 0 gf4Root 1 (by simp)
    (g 0 0 = 1 ∧ g 0 1 = 0 ∧ g 1 1 = 1) ∧ g ∉ autSubgroup (algA4_2 (0 : GF4)) := by
  refine ⟨⟨rfl, rfl, rfl⟩, fun hg ↦ ?_⟩
  rw [mem_autSubgroup_algA4_2_iff gf4_two_eq_zero, isInAutA4_2_iff] at hg
  exact gf4Root_sq_ne hg.2.2.1
/-- Over `GF(4)`, the shear `[[1, 0], [t, 1]]` lies in `G₃` but not in `Aut(A_{4,2}(1, t, 0))`. -/
theorem erratum_aut_algA4_2_nonzero_gf4 :
    let g := gl2Mk 1 0 gf4Root 1 (by simp)
    isInG3 g ∧ g ∉ autSubgroup (algA4_2 gf4Root) := by
  refine ⟨by simp [isInG3_iff], fun hg ↦ ?_⟩
  rw [mem_autSubgroup_algA4_2_iff gf4_two_eq_zero, isInAutA4_2_iff] at hg
  exact gf4Root_sq_ne hg.2.2.1
/-- Over `ZMod 2`, `[[1, 0], [1, 1]]` is a non-identity automorphism of `A_{6,2}(1, 0)`. -/
theorem erratum_aut_algA6_2_zmod2 :
    let g : GL (Fin 2) (ZMod 2) := gl2Mk 1 0 1 1 one_ne_zero
    g ∈ autSubgroup (algA6_2 (ZMod 2)) ∧ g ≠ 1 := by
  refine ⟨(mem_autSubgroup_algA6_2_iff _).mpr (by simp [isInG2_iff]), fun h ↦ ?_⟩
  have h10 : (1 : ZMod 2) = 0 := by simpa using congrArg (fun x : GL (Fin 2) (ZMod 2) ↦ x 1 0) h
  revert h10; decide
/-- Over `GF(4)`, `[[t, 0], [t*(t-1), 1]]` lies in `G_{6, t} \ Aut(A_{11,2}(t))`, whereas
`[[t, 0], [t, 1]]` lies in `Aut(A_{11,2}(t)) \ G_{6, t}`. -/
theorem erratum_aut_algA11_2_gf4 :
    let gBad := gl2Mk gf4Root 0 (gf4Root * (gf4Root - 1)) 1 (by simp [gf4Root_ne_zero])
    let gGood := gl2Mk gf4Root 0 gf4Root 1 (by simp [gf4Root_ne_zero])
    (isInG6 gf4Root gBad ∧ gBad ∉ autSubgroup (algA11_2 gf4Root)) ∧
      (gGood ∈ autSubgroup (algA11_2 gf4Root) ∧ ¬ isInG6 gf4Root gGood) := by
  have hprod : gf4Root * (gf4Root - 1) = 1 := by
    linear_combination gf4Root_sq - (gf4Root + 1) * gf4_two_eq_zero
  have hcube : gf4Root * (gf4Root - 1) ^ 2 = gf4Root + 1 := by
    linear_combination (gf4Root - 1) * hprod - gf4_two_eq_zero
  have hsq : gf4Root ^ 2 = gf4Root + 1 := by
    linear_combination gf4Root_sq - gf4Root * gf4_two_eq_zero - gf4_two_eq_zero
  refine ⟨⟨by simp [isInG6_iff], fun hg ↦ ?_⟩, ⟨?_, fun hg ↦ ?_⟩⟩
  · rw [mem_autSubgroup_algA11_2_iff gf4_two_eq_zero, isInAutA11_2_iff] at hg
    have hs := hg.2.1; simp only [gl2Mk_0_0, gl2Mk_1_0] at hs
    rw [hprod, one_pow, hcube] at hs; exact gf4Root_ne_zero (by linear_combination -hs)
  · rw [mem_autSubgroup_algA11_2_iff gf4_two_eq_zero, isInAutA11_2_iff]
    refine ⟨by simp, ?_, by simp⟩; simp only [gl2Mk_0_0, gl2Mk_1_0]; rw [hsq, hcube]
  · simp only [isInG6_iff, gl2Mk_0_0, gl2Mk_1_0] at hg; rw [hprod] at hg
    exact gf4Root_ne_one hg.2.1
/-- Over `ZMod 3`, `[[1, 0], [1, 1]]` lies in `Aut(A_{3,3}(2, 0, 0)) \ G₇`. -/
theorem erratum_aut_algA3_3_200_zmod3 :
    let g : GL (Fin 2) (ZMod 3) := gl2Mk 1 0 1 1 one_ne_zero
    g ∈ autSubgroup (algA3_3_200 (ZMod 3)) ∧ ¬ isInG7 g := by
  have h3 : (3 : ZMod 3) = 0 := by decide
  refine ⟨(mem_autSubgroup_algA3_3_200_iff h3 _).mpr (by simp [isInG2_iff]), fun hg ↦ ?_⟩
  simp only [isInG7_iff, gl2Mk_1_0, gl2Mk_1_1] at hg; revert hg; decide
/-- Over `ZMod 3`, `[[1, 0], [0, 2]]` is a non-identity automorphism of `A_{3,3}(2, 0, 2)`. -/
theorem erratum_aut_algA3_3_2_0_2_zmod3 :
    let g : GL (Fin 2) (ZMod 3) := gl2Mk 1 0 0 2 (by decide)
    g ∈ autSubgroup (algA3_3_2a42 (0 : ZMod 3)) ∧ g ≠ 1 := by
  have h3 : (3 : ZMod 3) = 0 := by decide
  refine ⟨(mem_autSubgroup_algA3_3_2_0_2_iff h3 _).mpr (by simp [isInG1_iff]), fun h ↦ ?_⟩
  have h11 : (2 : ZMod 3) = 1 := by simpa using congrArg (fun x : GL (Fin 2) (ZMod 3) ↦ x 1 1) h
  revert h11; decide
/-- Over `ZMod 3`, `[[1, 0], [1, 1]]` lies in `G₃ \ Aut(A_{3,3}(2, 1, 2))`, whereas
`[[1, 0], [0, 2]]` lies in `Aut(A_{3,3}(2, 1, 2)) \ G₃`. -/
theorem erratum_aut_algA3_3_2a42_zmod3 :
    let gBad : GL (Fin 2) (ZMod 3) := gl2Mk 1 0 1 1 one_ne_zero
    let gGood : GL (Fin 2) (ZMod 3) := gl2Mk 1 0 0 2 (by decide)
    (isInG3 gBad ∧ gBad ∉ autSubgroup (algA3_3_2a42 (1 : ZMod 3))) ∧
      (gGood ∈ autSubgroup (algA3_3_2a42 (1 : ZMod 3)) ∧ ¬ isInG3 gGood) := by
  have h3 : (3 : ZMod 3) = 0 := by decide
  refine ⟨⟨by simp [isInG3_iff], fun hg ↦ ?_⟩, ⟨?_, fun hg ↦ ?_⟩⟩
  · rw [mem_autSubgroup_algA3_3_2a42_iff h3 one_ne_zero, isInG8_iff] at hg
    simp only [gl2Mk_1_0] at hg; exact one_ne_zero hg.2.2.1
  · rw [mem_autSubgroup_algA3_3_2a42_iff h3 one_ne_zero, isInG8_iff]
    exact ⟨by simp, by simp, by simp, Or.inr (by decide)⟩
  · simp only [isInG3_iff, gl2Mk_1_1] at hg; revert hg; decide
/-- Over `ZMod 3`, `[[1, 0], [0, 2]]` lies in `G₅ \ Aut(A_{13,3})`, whereas `1` lies in
`Aut(A_{13,3}) \ G₅`. -/
theorem erratum_aut_algA13_3_zmod3 :
    let gBad : GL (Fin 2) (ZMod 3) := gl2Mk 1 0 0 2 (by decide)
    (isInG5 gBad ∧ gBad ∉ autSubgroup (algA13_3 (ZMod 3))) ∧
      ((1 : GL (Fin 2) (ZMod 3)) ∈ autSubgroup (algA13_3 (ZMod 3)) ∧
        ¬ isInG5 (1 : GL (Fin 2) (ZMod 3))) := by
  refine ⟨⟨by simp [isInG5_iff], fun hg ↦ ?_⟩, ⟨Subgroup.one_mem _, fun hg ↦ ?_⟩⟩
  · rw [mem_autSubgroup_algA13_iff, isInG4_iff] at hg
    simp only [gl2Mk_0_0, gl2Mk_1_1] at hg; revert hg; decide
  · simp only [isInG5_iff, Units.val_one, Matrix.one_apply_eq, one_pow, mul_one] at hg
    revert hg; decide
end Counterexamples

end Papers.arxiv_2308_05246

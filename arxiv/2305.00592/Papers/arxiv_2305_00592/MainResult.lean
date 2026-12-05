module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. A. Kurdachenko, O. O. Pypka, M. M.
   Semko, "Automorphism groups of some 3-dimensional Leibniz algebras", arXiv:2305.00592 (v1),
   https://arxiv.org/abs/2305.00592v1. Original paper copyright (c) 2023 L. A. Kurdachenko,
   O. O. Pypka, M. M. Semko, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2305_00592.Classification
public import Papers.arxiv_2305_00592.MatrixSubgroups
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Automorphism Group Structure of `Lei3` (`Theorem 3.1`)

This module completes Section 3 of L. A. Kurdachenko, O. O. Pypka, and M. M. Semko, *Automorphism
groups of some 3-dimensional Leibniz algebras* (`main.tex`,
lines 274–376 and , `arXiv:2305.00592v1`): subgroups `S`, `D`, `T`, and `J` of
`Aut_{[,]}(Lei3 F)`, sharp membership equivalence for `S`, normality of `S` and `T`, semidirect
decompositions `Aut(Lei3 F) ≅ S ⋊ D` and `S ≅ T ⋊ J`, factor isomorphisms `D ≅ Fˣ`,
`T ≅ Multiplicative (F × F)`, and `J ≅ Fˣ`, the combined theorem `Lei3.autLei3_structure`, and
rational non-commutativity witnesses.

## Main declarations

- `Lei3.autSubgroupS`, `Lei3.autSubgroupD`, `Lei3.autSubgroupT`, `Lei3.autSubgroupJ`,
  `Lei3.mem_autSubgroupS_iff_a1`, `Lei3.map_xiAutHom_autSubgroupS`,
  `Lei3.map_xiAutHom_autSubgroupD`, `Lei3.map_xiAutHom_autSubgroupT`,
  `Lei3.map_xiAutHom_autSubgroupJ`.
- `Lei3.autSubgroupS_normal`, `Lei3.s3InG_normal`, `Lei3.autSubgroupT_normal`, `Lei3.t3InG_normal`,
  `Lei3.tInS_normal`, `Lei3.t3InS3_normal`, `Lei3.isComplement_autSubgroupS_autSubgroupD`,
  `Lei3.autSemidirectEquivSD`, `Lei3.isComplement_s3InG_d3InG`, `Lei3.matrixGSemidirectEquivS3D3`,
  `Lei3.isComplement_tInS_jInS`, `Lei3.autSSemidirectEquivTJ`, `Lei3.isComplement_t3InS3_j3InS3`,
  `Lei3.matrixS3SemidirectEquivT3J3`.
- `Lei3.matrixSubgroupD3MulEquivUnits`, `Lei3.autSubgroupDMulEquivUnits`,
  `Lei3.matrixSubgroupT3MulEquivAddProd`, `Lei3.autSubgroupTMulEquivAddProd`,
  `Lei3.matrixSubgroupJ3MulEquivUnits`, `Lei3.autSubgroupJMulEquivUnits`,
  `Lei3.autLei3_structure`, `Lei3.exists_aut_mul_ne_comm_rat`,
  `Lei3.exists_nontrivial_autSubgroupJ_rat`, `Lei3.exists_nontrivial_autSubgroupD_rat`.

## Source correspondence

- `main.tex`,  and lines 211–376 (`arXiv:2305.00592v1`):
  `Lei3.autSubgroupS`, `Lei3.autSubgroupT`, `Lei3.autSubgroupJ`, `Lei3.autSubgroupD`,
  `Lei3.autSubgroupS_normal`, `Lei3.autSubgroupT_normal`, `Lei3.autSSemidirectEquivTJ`,
  `Lei3.matrixS3SemidirectEquivT3J3`, `Lei3.autSemidirectEquivSD`,
  `Lei3.matrixGSemidirectEquivS3D3`, `Lei3.autSubgroupDMulEquivUnits`,
  `Lei3.autSubgroupTMulEquivAddProd`, `Lei3.autSubgroupJMulEquivUnits`,
  `Lei3.autLei3_structure`.

## Formalization Notes

- On $\mathrm{Aut}_{[,]}(L_3)$, `Lei3.autSubgroupS` satisfies
  `f ∈ autSubgroupS F ↔ f a₁ - a₁ ∈ leftCenter F (Lei3 F)` (`Lei3.mem_autSubgroupS_iff_a1`),
  repairing the unrestricted endomorphism claim at line 212.
-/

@[expose] public section

namespace Papers.arxiv_2305_00592

universe u

namespace Lei3

section AutSubgroupsAndSemidirect
variable {F : Type u} [Field F]

private theorem matrix3_ext' {α : Type*} {A B : Matrix (Fin 3) (Fin 3) α}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h02 : A 0 2 = B 0 2) (h10 : A 1 0 = B 1 0)
    (h11 : A 1 1 = B 1 1) (h12 : A 1 2 = B 1 2) (h20 : A 2 0 = B 2 0) (h21 : A 2 1 = B 2 1)
    (h22 : A 2 2 = B 2 2) : A = B := by
  ext i j; fin_cases i <;> fin_cases j <;> assumption

private theorem mem_leftCenter_iff_c₁' {z : Lei3 F} :
    z ∈ LeftLeibnizAlgebra.leftCenter F (Lei3 F) ↔ z.c₁ = 0 := by
  rw [LeftLeibnizAlgebra.mem_leftCenter_iff]
  exact ⟨fun hz ↦ by simpa using congrArg c₃ (hz a₁), fun h₁ y ↦ by ext <;> simp [h₁]⟩

private theorem mem_derived_iff_c₁_c₂' {z : Lei3 F} :
    z ∈ LeftLeibnizAlgebra.bracketSubmodule F (Lei3 F) ⊤ ⊤ ↔ z.c₁ = 0 ∧ z.c₂ = 0 := by
  rw [derived_eq F, Submodule.mem_span_singleton]
  exact ⟨by rintro ⟨r, rfl⟩; simp, fun ⟨h₁, h₂⟩ ↦ ⟨z.c₃, by ext <;> simp [h₁, h₂]⟩⟩

private def dAutFun' (σ : F) (x : Lei3 F) : Lei3 F := ⟨σ * x.c₁, σ * x.c₂, σ ^ 2 * x.c₃⟩

private def dAut' (σ : Fˣ) : LeftLeibnizAlgebra.Aut F (Lei3 F) where
  toFun := dAutFun' σ
  invFun := dAutFun' ↑σ⁻¹
  left_inv x := Lei3.ext (by simp [dAutFun']) (by simp [dAutFun'])
    (by dsimp [dAutFun']; rw [← mul_assoc, ← mul_pow, Units.inv_mul, one_pow, one_mul])
  right_inv x := Lei3.ext (by simp [dAutFun']) (by simp [dAutFun'])
    (by dsimp [dAutFun']; rw [← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul])
  map_add' _ _ := Lei3.ext (by simp [dAutFun', mul_add]) (by simp [dAutFun', mul_add])
    (by simp [dAutFun', mul_add])
  map_smul' _ _ := Lei3.ext (by simp [dAutFun']; ring) (by simp [dAutFun']; ring)
    (by simp [dAutFun']; ring)
  map_lie' _ _ := Lei3.ext (by simp [dAutFun']) (by simp [dAutFun']) (by simp [dAutFun']; ring)

private noncomputable def vAut (lam μ ν : F) (h : 1 + lam ≠ 0) :
    LeftLeibnizAlgebra.Aut F (Lei3 F) :=
  LeibnizEquiv.ofBijective (vEnd lam μ ν) ((bijective_vEnd_iff lam μ ν).mpr h)

private noncomputable def zAut (lam μ : F) : LeftLeibnizAlgebra.Aut F (Lei3 F) :=
  LeibnizEquiv.ofBijective (zEnd lam μ) (bijective_zEnd lam μ)

private theorem xiAutHom_vAut (lam μ ν : F) (h : 1 + lam ≠ 0) :
    xiAutHom F (vAut lam μ ν h) = sMatrixGL lam μ ν h :=
  Units.ext <| by rw [coe_xiAutHom, vAut, LeibnizEquiv.toLeibnizHom_ofBijective, xiHom_vEnd]; rfl

private theorem xiAutHom_zAut (lam μ : F) : xiAutHom F (zAut lam μ) = tMatrixGL lam μ :=
  Units.ext <| by rw [coe_xiAutHom, zAut, LeibnizEquiv.toLeibnizHom_ofBijective, xiHom_zEnd]; rfl

private theorem xiAutHom_dAut' (σ : Fˣ) : xiAutHom F (dAut' σ) = dMatrixGL σ := by
  apply Units.ext
  rw [coe_xiAutHom, xiHom_def, val_dMatrixGL, dMatrix_def, autMatrix_def]
  refine matrix3_ext' ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp [LinearMap.toMatrix_apply, dAut', dAutFun']

private theorem xiAutHom_matrix (e : LeftLeibnizAlgebra.Aut F (Lei3 F)) :
    (xiAutHom F e : Matrix (Fin 3) (Fin 3) F) = Matrix.of ![![(e a₁).c₁, (e a₂).c₁, (e a₃).c₁],
      ![(e a₁).c₂, (e a₂).c₂, (e a₃).c₂], ![(e a₁).c₃, (e a₂).c₃, (e a₃).c₃]] := by
  rw [coe_xiAutHom, xiHom_def]
  refine matrix3_ext' ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [LinearMap.toMatrix_apply]

private theorem s3_le_G : matrixSubgroupS3 F ≤ matrixSubgroupG F := fun _ hg ↦
  let ⟨α₂, α₃, β₃, h, hg⟩ := mem_matrixSubgroupS3.mp hg
  mem_matrixSubgroupG.mpr ⟨1, α₂, α₃, β₃, one_ne_zero, h, hg⟩

private theorem d3_le_G : matrixSubgroupD3 F ≤ matrixSubgroupG F := fun _ hg ↦
  let ⟨σ, hσ, hg⟩ := mem_matrixSubgroupD3.mp hg
  mem_matrixSubgroupG.mpr ⟨σ, 0, 0, 0, hσ, by simpa [add_zero] using hσ, hg⟩

private theorem t3_le_S3 : matrixSubgroupT3 F ≤ matrixSubgroupS3 F := fun _ hg ↦
  let ⟨α₃, β₃, hg⟩ := mem_matrixSubgroupT3.mp hg; mem_matrixSubgroupS3.mpr ⟨0, α₃, β₃, by simp, hg⟩

private theorem j3_le_S3 : matrixSubgroupJ3 F ≤ matrixSubgroupS3 F := fun _ hg ↦
  let ⟨lam, h, hg⟩ := mem_matrixSubgroupJ3.mp hg; mem_matrixSubgroupS3.mpr ⟨lam, 0, 0, h, hg⟩

/-- Any automorphism scaling `a₁` by `σ` satisfies `σ ≠ 0` and `f a₃ = (σ ^ 2) • a₃`. -/
theorem autSubgroupD_apply_a3 {f : LeftLeibnizAlgebra.Aut F (Lei3 F)} {σ : F}
    (hf₁ : f a₁ = σ • a₁) : σ ≠ 0 ∧ f a₃ = (σ ^ 2) • a₃ :=
  ⟨fun h0 ↦ by
      have ha : f a₁ = f 0 := by rw [hf₁, h0, zero_smul, map_zero]
      exact one_ne_zero (a₁_c₁ (F := F) ▸ congrArg c₁ (f.injective ha)),
    by rw [← lie_a₁_a₁, f.map_lie, hf₁, LeftLeibnizAlgebra.smul_lie, LeftLeibnizAlgebra.lie_smul,
        lie_a₁_a₁, smul_smul, sq]⟩

private theorem dPred_iff_mem_D3 (f : LeftLeibnizAlgebra.Aut F (Lei3 F)) :
    (∃ σ : F, f a₁ = σ • a₁ ∧ f a₂ = σ • a₂) ↔ xiAutHom F f ∈ matrixSubgroupD3 F := by
  rw [mem_matrixSubgroupD3]; refine ⟨fun ⟨σ, hf₁, hf₂⟩ ↦ ?_, fun ⟨σ, hσ, hg⟩ ↦ ?_⟩
  · obtain ⟨hσ, hf₃⟩ := autSubgroupD_apply_a3 hf₁; refine ⟨σ, hσ, ?_⟩
    rw [xiAutHom_matrix, hf₁, hf₂, hf₃, dMatrix_def, autMatrix_def]
    refine matrix3_ext' ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp
  · have hf : f = dAut' (Units.mk0 σ hσ) := xiAutHom_injective F (Units.ext <| by
      rw [hg, xiAutHom_dAut', val_dMatrixGL, Units.val_mk0])
    exact ⟨σ, by ext <;> simp [hf, dAut', dAutFun'], by ext <;> simp [hf, dAut', dAutFun']⟩

private theorem jPred_iff_mem_J3 (f : LeftLeibnizAlgebra.Aut F (Lei3 F)) :
    (∃ lam : F, f a₁ = a₁ + lam • a₂ ∧ f a₂ = (1 + lam) • a₂ ∧ f a₃ = (1 + lam) • a₃) ↔
      xiAutHom F f ∈ matrixSubgroupJ3 F := by
  rw [mem_matrixSubgroupJ3]; refine ⟨fun ⟨lam, hf₁, hf₂, hf₃⟩ ↦ ?_, fun ⟨lam, hlam, hg⟩ ↦ ?_⟩
  · have hlam : 1 + lam ≠ 0 := fun h0 ↦ by
      have ha : f a₂ = f 0 := by rw [hf₂, h0, zero_smul, map_zero]
      exact one_ne_zero (a₂_c₂ (F := F) ▸ congrArg c₂ (f.injective ha))
    refine ⟨lam, hlam, ?_⟩; rw [xiAutHom_matrix, hf₁, hf₂, hf₃, jMatrix_def, autMatrix_def]
    refine matrix3_ext' ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp
  · have hf : f = vAut lam 0 0 hlam := xiAutHom_injective F (Units.ext <| by
      rw [hg, xiAutHom_vAut, val_sMatrixGL, sMatrix_def, jMatrix_def])
    exact ⟨lam, by ext <;> simp [hf, vAut], by ext <;> simp [hf, vAut, add_comm],
      by ext <;> simp [hf, vAut]⟩

variable (F)

/-- Normal subgroup `S = C_G(Lei3 F / ζ^{left}(Lei3 F))` centralizing the left-center quotient. -/
def autSubgroupS : Subgroup (LeftLeibnizAlgebra.Aut F (Lei3 F)) :=
  centralizerQuotient F (Lei3 F) (LeftLeibnizAlgebra.leftCenter F (Lei3 F)).toSubmodule
    (isAutInvariant_leftCenter F)

theorem autSubgroupS_def : autSubgroupS F = centralizerQuotient F (Lei3 F)
    (LeftLeibnizAlgebra.leftCenter F (Lei3 F)).toSubmodule (isAutInvariant_leftCenter F) := rfl

/-- Normal subgroup `T = C_G(Lei3 F / [Lei3 F, Lei3 F])` centralizing the derived quotient. -/
def autSubgroupT : Subgroup (LeftLeibnizAlgebra.Aut F (Lei3 F)) :=
  centralizerQuotient F (Lei3 F) (LeftLeibnizAlgebra.bracketSubmodule F (Lei3 F) ⊤ ⊤)
    (isAutInvariant_derived F)

theorem autSubgroupT_def : autSubgroupT F = centralizerQuotient F (Lei3 F)
    (LeftLeibnizAlgebra.bracketSubmodule F (Lei3 F) ⊤ ⊤) (isAutInvariant_derived F) := rfl

/-- Diagonal subgroup `D = {f ∈ Aut(Lei3 F) | ∃ σ : F, f a₁ = σ • a₁ ∧ f a₂ = σ • a₂}`. -/
def autSubgroupD : Subgroup (LeftLeibnizAlgebra.Aut F (Lei3 F)) where
  carrier := {f | ∃ σ : F, f a₁ = σ • a₁ ∧ f a₂ = σ • a₂}
  one_mem' := ⟨1, by simp, by simp⟩
  mul_mem' := by
    rintro f g hf hg; rw [Set.mem_ofPred_eq, dPred_iff_mem_D3] at hf hg ⊢
    rw [map_mul]; exact (matrixSubgroupD3 F).mul_mem hf hg
  inv_mem' := by
    rintro f hf; rw [Set.mem_ofPred_eq, dPred_iff_mem_D3] at hf ⊢
    rw [map_inv]; exact (matrixSubgroupD3 F).inv_mem hf

/-- Complement subgroup `J ≤ Aut(Lei3 F)` with `f a₁ = a₁ + lam • a₂` and
`f a₂ = (1 + lam) • a₂`, `f a₃ = (1 + lam) • a₃`. -/
def autSubgroupJ : Subgroup (LeftLeibnizAlgebra.Aut F (Lei3 F)) where
  carrier := {f | ∃ lam : F,
    f a₁ = a₁ + lam • a₂ ∧ f a₂ = (1 + lam) • a₂ ∧ f a₃ = (1 + lam) • a₃}
  one_mem' := ⟨0, by simp, by simp, by simp⟩
  mul_mem' := by
    rintro f g hf hg; rw [Set.mem_ofPred_eq, jPred_iff_mem_J3] at hf hg ⊢
    rw [map_mul]; exact (matrixSubgroupJ3 F).mul_mem hf hg
  inv_mem' := by
    rintro f hf; rw [Set.mem_ofPred_eq, jPred_iff_mem_J3] at hf ⊢
    rw [map_inv]; exact (matrixSubgroupJ3 F).inv_mem hf

variable {F}

@[simp, grind =] theorem mem_autSubgroupS {f : LeftLeibnizAlgebra.Aut F (Lei3 F)} :
    f ∈ autSubgroupS F ↔ ∀ x : Lei3 F, f x - x ∈ LeftLeibnizAlgebra.leftCenter F (Lei3 F) :=
  Iff.rfl

@[simp, grind =] theorem mem_autSubgroupT {f : LeftLeibnizAlgebra.Aut F (Lei3 F)} :
    f ∈ autSubgroupT F ↔
      ∀ x : Lei3 F, f x - x ∈ LeftLeibnizAlgebra.bracketSubmodule F (Lei3 F) ⊤ ⊤ := Iff.rfl

@[simp, grind =] theorem mem_autSubgroupD {f : LeftLeibnizAlgebra.Aut F (Lei3 F)} :
    f ∈ autSubgroupD F ↔ ∃ σ : F, f a₁ = σ • a₁ ∧ f a₂ = σ • a₂ := Iff.rfl

@[simp, grind =] theorem mem_autSubgroupJ {f : LeftLeibnizAlgebra.Aut F (Lei3 F)} :
    f ∈ autSubgroupJ F ↔ ∃ lam : F,
      f a₁ = a₁ + lam • a₂ ∧ f a₂ = (1 + lam) • a₂ ∧ f a₃ = (1 + lam) • a₃ := Iff.rfl

/-- On `Aut(Lei3 F)`, membership in `autSubgroupS F` is equivalent to `f a₁ - a₁ ∈ leftCenter`. -/
theorem mem_autSubgroupS_iff_a1 {f : LeftLeibnizAlgebra.Aut F (Lei3 F)} :
    f ∈ autSubgroupS F ↔ f a₁ - a₁ ∈ LeftLeibnizAlgebra.leftCenter F (Lei3 F) := by
  refine ⟨fun hf ↦ hf a₁, fun hf x ↦ ?_⟩
  let z : Lei3 F := x.c₂ • a₂ + x.c₃ • a₃
  have hz : z ∈ LeftLeibnizAlgebra.leftCenter F (Lei3 F) := by
    rw [mem_leftCenter_iff_c₁']; simp [z]
  have hfz : f z ∈ LeftLeibnizAlgebra.leftCenter F (Lei3 F) :=
    (LeftLeibnizAlgebra.Aut.apply_mem_leftCenter_iff f).mpr hz
  have hx : x = x.c₁ • a₁ + z := by dsimp only [z]; rw [← add_assoc, ← eq_smul_basis x]
  have hsub : f x - x = x.c₁ • (f a₁ - a₁) + (f z - z) := by
    conv_lhs => rw [hx]
    rw [map_add, map_smul, smul_sub]; abel
  rw [hsub]; exact Submodule.add_mem _ (Submodule.smul_mem _ _ hf) (Submodule.sub_mem _ hfz hz)

variable (F)

/-- Image of `autSubgroupS F` under `xiAutHom F` equals `matrixSubgroupS3 F`. -/
theorem map_xiAutHom_autSubgroupS : (autSubgroupS F).map (xiAutHom F) = matrixSubgroupS3 F := by
  ext g; simp only [Subgroup.mem_map, mem_matrixSubgroupS3]; constructor
  · rintro ⟨f, hf, rfl⟩
    have hmem : xiAutHom F f ∈ matrixSubgroupG F := xiAutHom_range F ▸ ⟨f, rfl⟩
    obtain ⟨α₁, α₂, α₃, β₃, _, h₁₂, hmat⟩ := mem_matrixSubgroupG.mp hmem
    have hmat' := hmat.symm.trans (xiAutHom_matrix f)
    have hc₁ : α₁ = 1 := by
      have ha1 : (f a₁).c₁ = 1 := sub_eq_zero.mp (by
        simpa using mem_leftCenter_iff_c₁'.mp (mem_autSubgroupS.mp hf a₁))
      have h00 := congrFun (congrFun hmat' 0) 0
      simpa [autMatrix_def, ha1] using h00
    subst hc₁
    exact ⟨α₂, α₃, β₃, h₁₂, by rw [hmat, sMatrix_def]⟩
  · rintro ⟨α₂, α₃, β₃, h, hg⟩
    refine ⟨vAut α₂ α₃ β₃ h, mem_autSubgroupS.mpr fun x ↦ ?_, Units.ext ?_⟩
    · rw [vAut, LeibnizEquiv.ofBijective_apply, mem_leftCenter_iff_c₁']; simp
    · rw [xiAutHom_vAut, val_sMatrixGL, hg]

/-- Image of `autSubgroupD F` under `xiAutHom F` equals `matrixSubgroupD3 F`. -/
theorem map_xiAutHom_autSubgroupD : (autSubgroupD F).map (xiAutHom F) = matrixSubgroupD3 F := by
  ext g; simp only [Subgroup.mem_map, mem_autSubgroupD]
  refine ⟨fun ⟨f, hf, hfg⟩ ↦ hfg ▸ (dPred_iff_mem_D3 f).mp hf, fun hg ↦ ?_⟩
  obtain ⟨σ, hσ, hmat⟩ := mem_matrixSubgroupD3.mp hg
  refine ⟨dAut' (Units.mk0 σ hσ), (dPred_iff_mem_D3 _).mpr ?_,
    Units.ext (by rw [xiAutHom_dAut', val_dMatrixGL, Units.val_mk0, hmat])⟩
  rw [xiAutHom_dAut']; exact mem_matrixSubgroupD3.mpr ⟨σ, hσ, rfl⟩

/-- Image of `autSubgroupT F` under `xiAutHom F` equals `matrixSubgroupT3 F`. -/
theorem map_xiAutHom_autSubgroupT : (autSubgroupT F).map (xiAutHom F) = matrixSubgroupT3 F := by
  ext g; simp only [Subgroup.mem_map, mem_matrixSubgroupT3]; constructor
  · rintro ⟨f, hf, rfl⟩
    have hmem : xiAutHom F f ∈ matrixSubgroupG F := xiAutHom_range F ▸ ⟨f, rfl⟩
    obtain ⟨α₁, α₂, α₃, β₃, _, _, hmat⟩ := mem_matrixSubgroupG.mp hmem
    have hmat' := hmat.symm.trans (xiAutHom_matrix f)
    obtain ⟨ha₁₁, ha₁₂⟩ := mem_derived_iff_c₁_c₂'.mp (mem_autSubgroupT.mp hf a₁)
    have hc₁ : α₁ = 1 := by
      have ha1 : (f a₁).c₁ = 1 := sub_eq_zero.mp (by simpa using ha₁₁)
      have h00 := congrFun (congrFun hmat' 0) 0
      simpa [autMatrix_def, ha1] using h00
    have hc₂ : α₂ = 0 := by
      have ha2 : (f a₁).c₂ = 0 := by simpa using ha₁₂
      have h10 := congrFun (congrFun hmat' 1) 0
      simpa [autMatrix_def, ha2] using h10
    exact ⟨α₃, β₃, by rw [hmat, hc₁, hc₂, tMatrix_def]⟩
  · rintro ⟨α₃, β₃, hg⟩
    refine ⟨zAut α₃ β₃, mem_autSubgroupT.mpr fun x ↦ ?_, Units.ext ?_⟩
    · rw [zAut, LeibnizEquiv.ofBijective_apply, mem_derived_iff_c₁_c₂']; simp
    · rw [xiAutHom_zAut, val_tMatrixGL, hg]

/-- Image of `autSubgroupJ F` under `xiAutHom F` equals `matrixSubgroupJ3 F`. -/
theorem map_xiAutHom_autSubgroupJ : (autSubgroupJ F).map (xiAutHom F) = matrixSubgroupJ3 F := by
  ext g; simp only [Subgroup.mem_map, mem_autSubgroupJ]
  refine ⟨fun ⟨f, hf, hfg⟩ ↦ hfg ▸ (jPred_iff_mem_J3 f).mp hf, fun hg ↦ ?_⟩
  obtain ⟨lam, hlam, hmat⟩ := mem_matrixSubgroupJ3.mp hg
  refine ⟨vAut lam 0 0 hlam, (jPred_iff_mem_J3 _).mpr ?_,
    Units.ext (by rw [xiAutHom_vAut, val_sMatrixGL, sMatrix_def, ← jMatrix_def, hmat])⟩
  rw [xiAutHom_vAut]; exact mem_matrixSubgroupJ3.mpr ⟨lam, hlam, rfl⟩

/-- Group isomorphism `autSubgroupS F ≃* matrixSubgroupS3 F` induced by `xiAutHom F`. -/
noncomputable def autSubgroupSMulEquivS3 : autSubgroupS F ≃* matrixSubgroupS3 F :=
  ((autSubgroupS F).equivMapOfInjective (xiAutHom F) (xiAutHom_injective F)).trans
    (MulEquiv.subgroupCongr (map_xiAutHom_autSubgroupS F))

/-- Group isomorphism `autSubgroupD F ≃* matrixSubgroupD3 F` induced by `xiAutHom F`. -/
noncomputable def autSubgroupDMulEquivD3 : autSubgroupD F ≃* matrixSubgroupD3 F :=
  ((autSubgroupD F).equivMapOfInjective (xiAutHom F) (xiAutHom_injective F)).trans
    (MulEquiv.subgroupCongr (map_xiAutHom_autSubgroupD F))

/-- Group isomorphism `autSubgroupT F ≃* matrixSubgroupT3 F` induced by `xiAutHom F`. -/
noncomputable def autSubgroupTMulEquivT3 : autSubgroupT F ≃* matrixSubgroupT3 F :=
  ((autSubgroupT F).equivMapOfInjective (xiAutHom F) (xiAutHom_injective F)).trans
    (MulEquiv.subgroupCongr (map_xiAutHom_autSubgroupT F))

/-- Group isomorphism `autSubgroupJ F ≃* matrixSubgroupJ3 F` induced by `xiAutHom F`. -/
noncomputable def autSubgroupJMulEquivJ3 : autSubgroupJ F ≃* matrixSubgroupJ3 F :=
  ((autSubgroupJ F).equivMapOfInjective (xiAutHom F) (xiAutHom_injective F)).trans
    (MulEquiv.subgroupCongr (map_xiAutHom_autSubgroupJ F))

/-- `S₃(L, F)` viewed as a subgroup of `matrixSubgroupG F`. -/
def s3InG : Subgroup (matrixSubgroupG F) := (matrixSubgroupS3 F).subgroupOf (matrixSubgroupG F)
/-- `D₃(L, F)` viewed as a subgroup of `matrixSubgroupG F`. -/
def d3InG : Subgroup (matrixSubgroupG F) := (matrixSubgroupD3 F).subgroupOf (matrixSubgroupG F)
/-- `T₃(L, F)` viewed as a subgroup of `matrixSubgroupG F`. -/
def t3InG : Subgroup (matrixSubgroupG F) := (matrixSubgroupT3 F).subgroupOf (matrixSubgroupG F)
/-- `autSubgroupT F` viewed as a subgroup of `autSubgroupS F`. -/
def tInS : Subgroup (autSubgroupS F) := (autSubgroupT F).subgroupOf (autSubgroupS F)
/-- `autSubgroupJ F` viewed as a subgroup of `autSubgroupS F`. -/
def jInS : Subgroup (autSubgroupS F) := (autSubgroupJ F).subgroupOf (autSubgroupS F)
/-- `T₃(L, F)` viewed as a subgroup of `matrixSubgroupS3 F`. -/
def t3InS3 : Subgroup (matrixSubgroupS3 F) := (matrixSubgroupT3 F).subgroupOf (matrixSubgroupS3 F)
/-- `J₃(L, F)` viewed as a subgroup of `matrixSubgroupS3 F`. -/
def j3InS3 : Subgroup (matrixSubgroupS3 F) := (matrixSubgroupJ3 F).subgroupOf (matrixSubgroupS3 F)

private theorem mem_autMulEquivG_iff {H : Subgroup (LeftLeibnizAlgebra.Aut F (Lei3 F))}
    {M : Subgroup (Matrix.GeneralLinearGroup (Fin 3) F)} (hM : H.map (xiAutHom F) = M)
    (x : LeftLeibnizAlgebra.Aut F (Lei3 F)) :
    x ∈ H ↔ autMulEquivMatrixG F x ∈ M.subgroupOf (matrixSubgroupG F) := by
  rw [Subgroup.mem_subgroupOf, coe_autMulEquivMatrixG_apply, ← hM,
    Subgroup.mem_map_iff_mem (xiAutHom_injective F)]

private theorem mem_autSMulEquiv_iff {H : Subgroup (LeftLeibnizAlgebra.Aut F (Lei3 F))}
    {M : Subgroup (Matrix.GeneralLinearGroup (Fin 3) F)} (hM : H.map (xiAutHom F) = M)
    (x : autSubgroupS F) : x ∈ H.subgroupOf (autSubgroupS F) ↔
      autSubgroupSMulEquivS3 F x ∈ M.subgroupOf (matrixSubgroupS3 F) := by
  have hval : (autSubgroupSMulEquivS3 F x : Matrix.GeneralLinearGroup (Fin 3) F) = xiAutHom F x.1 :=
    rfl
  rw [Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf, hval, ← hM,
    Subgroup.mem_map_iff_mem (xiAutHom_injective F)]

private theorem normal_of_mulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂)
    {H₁ : Subgroup G₁} {H₂ : Subgroup G₂} (hiff : ∀ x : G₁, x ∈ H₁ ↔ e x ∈ H₂)
    (hN : H₁.Normal) : H₂.Normal where
  conj_mem n hn g := by
    simpa [map_mul, map_inv] using (hiff _).mp
      (hN.conj_mem _ ((hiff (e.symm n)).mpr (by simpa using hn)) (e.symm g))

private theorem isComplement'_of_mulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂)
    {H₁ K₁ : Subgroup G₁} {H₂ K₂ : Subgroup G₂} (hH : ∀ x : G₁, x ∈ H₁ ↔ e x ∈ H₂)
    (hK : ∀ x : G₁, x ∈ K₁ ↔ e x ∈ K₂) (hc : H₂.IsComplement' K₂) : H₁.IsComplement' K₁ := by
  refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ ?_ ?_
  · rw [disjoint_iff_inf_le]; intro x ⟨hxH, hxK⟩
    exact e.injective (((disjoint_iff_inf_le.mp hc.disjoint)
      ⟨(hH x).mp hxH, (hK x).mp hxK⟩).trans (map_one e).symm)
  · rw [Set.eq_univ_iff_forall]; intro g; obtain ⟨⟨h₂, k₂⟩, hmul⟩ := hc.2 (e g)
    refine Set.mem_mul.mpr ⟨e.symm h₂.1, (hH _).mpr (by simp), e.symm k₂.1,
      (hK _).mpr (by simp), ?_⟩
    rw [← map_mul]; exact (congrArg e.symm hmul).trans (e.symm_apply_apply g)

/-- `autSubgroupS F` is normal in `Aut(Lei3 F)`. -/
theorem autSubgroupS_normal : (autSubgroupS F).Normal :=
  (normal_centralizers_of_autInvariant F (Lei3 F) (LeftLeibnizAlgebra.leftCenter F (Lei3 F))
    (isAutInvariant_leftCenter F)).2

/-- `Normal` instance on `autSubgroupS F`. -/
instance instNormalAutSubgroupS : (autSubgroupS F).Normal := autSubgroupS_normal F

/-- `autSubgroupT F` is normal in `Aut(Lei3 F)`. -/
theorem autSubgroupT_normal : (autSubgroupT F).Normal :=
  (normal_centralizers_of_autInvariant F (Lei3 F)
    { toSubmodule := LeftLeibnizAlgebra.bracketSubmodule F (Lei3 F) ⊤ ⊤
      lie_mem' := fun _ _ ↦
        LeftLeibnizAlgebra.lie_mem_bracketSubmodule Submodule.mem_top Submodule.mem_top }
    (isAutInvariant_derived F)).2

/-- `Normal` instance on `autSubgroupT F`. -/
instance instNormalAutSubgroupT : (autSubgroupT F).Normal := autSubgroupT_normal F

/-- `tInS F` is normal in `autSubgroupS F`. -/
theorem tInS_normal : (tInS F).Normal := Subgroup.normal_subgroupOf
/-- `Normal` instance on `tInS F`. -/
instance instNormalTInS : (tInS F).Normal := tInS_normal F

/-- `s3InG F` is normal in `matrixSubgroupG F`. -/
theorem s3InG_normal : (s3InG F).Normal :=
  normal_of_mulEquiv (autMulEquivMatrixG F) (mem_autMulEquivG_iff F (map_xiAutHom_autSubgroupS F))
    (autSubgroupS_normal F)
/-- `Normal` instance on `s3InG F`. -/
instance instNormalS3InG : (s3InG F).Normal := s3InG_normal F

/-- `t3InG F` is normal in `matrixSubgroupG F`. -/
theorem t3InG_normal : (t3InG F).Normal :=
  normal_of_mulEquiv (autMulEquivMatrixG F) (mem_autMulEquivG_iff F (map_xiAutHom_autSubgroupT F))
    (autSubgroupT_normal F)
/-- `Normal` instance on `t3InG F`. -/
instance instNormalT3InG : (t3InG F).Normal := t3InG_normal F

/-- `t3InS3 F` is normal in `matrixSubgroupS3 F`. -/
theorem t3InS3_normal : (t3InS3 F).Normal :=
  normal_of_mulEquiv (autSubgroupSMulEquivS3 F)
    (mem_autSMulEquiv_iff F (map_xiAutHom_autSubgroupT F)) (tInS_normal F)
/-- `Normal` instance on `t3InS3 F`. -/
instance instNormalT3InS3 : (t3InS3 F).Normal := t3InS3_normal F

/-- `s3InG F` and `d3InG F` are complementary subgroups inside `matrixSubgroupG F`. -/
theorem isComplement_s3InG_d3InG : (s3InG F).IsComplement' (d3InG F) := by
  refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ ?_ ?_
  · rw [disjoint_iff_inf_le]; rintro ⟨g, _⟩ ⟨hs, hd⟩
    obtain ⟨α₂, α₃, β₃, -, hs⟩ := mem_matrixSubgroupS3.mp hs
    obtain ⟨σ, -, hd⟩ := mem_matrixSubgroupD3.mp hd
    have hσ : σ = 1 := by
      simpa [sMatrix_def, dMatrix_def] using (congrFun (congrFun (hs.symm.trans hd) 0) 0).symm
    exact Subtype.ext (Units.ext (hd.trans (hσ ▸ dMatrix_one)))
  · rw [Set.eq_univ_iff_forall]; rintro ⟨g, hgG⟩
    obtain ⟨α₁, α₂, α₃, β₃, h₁, h₁₂, hg⟩ := mem_matrixSubgroupG.mp hgG
    have hq : 1 + α₂ * α₁⁻¹ ≠ 0 := by
      rw [show 1 + α₂ * α₁⁻¹ = (α₁ + α₂) * α₁⁻¹ by field_simp]
      exact mul_ne_zero h₁₂ (inv_ne_zero h₁)
    have hsS := mem_matrixSubgroupS3.mpr ⟨α₂ * α₁⁻¹, α₃ * α₁⁻¹, β₃ * α₁⁻¹, hq,
      val_sMatrixGL _ _ _ hq⟩
    have hdD := mem_matrixSubgroupD3.mpr ⟨α₁, h₁, val_dMatrixGL (Units.mk0 α₁ h₁)⟩
    refine Set.mem_mul.mpr ⟨⟨_, s3_le_G hsS⟩, hsS, ⟨_, d3_le_G hdD⟩, hdD,
      Subtype.ext (Units.ext ?_)⟩
    change sMatrix (α₂ * α₁⁻¹) (α₃ * α₁⁻¹) (β₃ * α₁⁻¹) * dMatrix α₁ = g
    rw [sMatrix_def, dMatrix_def, autMatrix_mul, hg]; congr 1 <;> field_simp <;> ring

/-- `autSubgroupS F` and `autSubgroupD F` are complementary inside `Aut(Lei3 F)`. -/
theorem isComplement_autSubgroupS_autSubgroupD :
    (autSubgroupS F).IsComplement' (autSubgroupD F) :=
  isComplement'_of_mulEquiv (autMulEquivMatrixG F)
    (mem_autMulEquivG_iff F (map_xiAutHom_autSubgroupS F))
    (mem_autMulEquivG_iff F (map_xiAutHom_autSubgroupD F)) (isComplement_s3InG_d3InG F)

/-- Semidirect product decomposition `autSubgroupS F ⋊ autSubgroupD F ≃* Aut(Lei3 F)`. -/
noncomputable def autSemidirectEquivSD :
    autSubgroupS F ⋊[(autSubgroupS F).normalizerMonoidHom.comp
      (Subgroup.inclusion ((autSubgroupS F).normalizer_eq_top ▸ le_top))]
      autSubgroupD F ≃* LeftLeibnizAlgebra.Aut F (Lei3 F) :=
  SemidirectProduct.mulEquivSubgroup (isComplement_autSubgroupS_autSubgroupD F)

/-- Semidirect product decomposition `s3InG F ⋊ d3InG F ≃* matrixSubgroupG F`. -/
noncomputable def matrixGSemidirectEquivS3D3 :
    s3InG F ⋊[(s3InG F).normalizerMonoidHom.comp
      (Subgroup.inclusion ((s3InG F).normalizer_eq_top ▸ le_top))] d3InG F ≃* matrixSubgroupG F :=
  SemidirectProduct.mulEquivSubgroup (isComplement_s3InG_d3InG F)

/-- `t3InS3 F` and `j3InS3 F` are complementary subgroups inside `matrixSubgroupS3 F`. -/
theorem isComplement_t3InS3_j3InS3 : (t3InS3 F).IsComplement' (j3InS3 F) := by
  refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ ?_ ?_
  · rw [disjoint_iff_inf_le]; rintro ⟨g, _⟩ ⟨ht, hj⟩
    obtain ⟨α₃, β₃, ht⟩ := mem_matrixSubgroupT3.mp ht
    obtain ⟨lam, -, hj⟩ := mem_matrixSubgroupJ3.mp hj
    have hlam : lam = 0 := by
      simpa [tMatrix_def, jMatrix_def] using (congrFun (congrFun (ht.symm.trans hj) 1) 0).symm
    exact Subtype.ext (Units.ext (hj.trans (hlam ▸ jMatrix_zero)))
  · rw [Set.eq_univ_iff_forall]; rintro ⟨g, hgS⟩
    obtain ⟨α₂, α₃, β₃, h, hg⟩ := mem_matrixSubgroupS3.mp hgS
    let x : F := α₃ - β₃ * (1 + α₂)⁻¹ * α₂; let y : F := β₃ * (1 + α₂)⁻¹
    have htT : tMatrixGL x y ∈ matrixSubgroupT3 F := mem_matrixSubgroupT3.mpr ⟨x, y, rfl⟩
    have hjJ : jMatrixGL α₂ h ∈ matrixSubgroupJ3 F := mem_matrixSubgroupJ3.mpr ⟨α₂, h, rfl⟩
    refine Set.mem_mul.mpr ⟨⟨_, t3_le_S3 htT⟩, htT, ⟨_, j3_le_S3 hjJ⟩, hjJ,
      Subtype.ext (Units.ext ?_)⟩
    change tMatrix x y * jMatrix α₂ = g
    rw [tMatrix_def, jMatrix_def, autMatrix_mul, hg, sMatrix_def]
    congr 1; · exact mul_one 1
    · ring
    · dsimp only [x, y]; field_simp; ring
    · dsimp only [y]; field_simp; ring

/-- `tInS F` and `jInS F` are complementary subgroups inside `autSubgroupS F`. -/
theorem isComplement_tInS_jInS : (tInS F).IsComplement' (jInS F) :=
  isComplement'_of_mulEquiv (autSubgroupSMulEquivS3 F)
    (mem_autSMulEquiv_iff F (map_xiAutHom_autSubgroupT F))
    (mem_autSMulEquiv_iff F (map_xiAutHom_autSubgroupJ F)) (isComplement_t3InS3_j3InS3 F)

/-- Semidirect product decomposition `tInS F ⋊ jInS F ≃* autSubgroupS F`. -/
noncomputable def autSSemidirectEquivTJ :
    tInS F ⋊[(tInS F).normalizerMonoidHom.comp
      (Subgroup.inclusion ((tInS F).normalizer_eq_top ▸ le_top))] jInS F ≃* autSubgroupS F :=
  SemidirectProduct.mulEquivSubgroup (isComplement_tInS_jInS F)

/-- Semidirect product decomposition `t3InS3 F ⋊ j3InS3 F ≃* matrixSubgroupS3 F`. -/
noncomputable def matrixS3SemidirectEquivT3J3 :
    t3InS3 F ⋊[(t3InS3 F).normalizerMonoidHom.comp
      (Subgroup.inclusion ((t3InS3 F).normalizer_eq_top ▸ le_top))]
      j3InS3 F ≃* matrixSubgroupS3 F :=
  SemidirectProduct.mulEquivSubgroup (isComplement_t3InS3_j3InS3 F)

end AutSubgroupsAndSemidirect

/-! ### Factor group isomorphisms, combined structure theorem, and rational witnesses -/

section FactorGroupsAndMainTheorem
variable (F : Type u) [Field F]

/-- Group isomorphism `D₃(L, F) ≃* Fˣ` projecting a diagonal matrix `dMatrix σ` to `σ`. -/
def matrixSubgroupD3MulEquivUnits : matrixSubgroupD3 F ≃* Fˣ where
  toFun g := Units.mk0 ((g.1 : Matrix (Fin 3) (Fin 3) F) 0 0)
    (by obtain ⟨σ, hσ, hg⟩ := mem_matrixSubgroupD3.mp g.2; rw [hg, dMatrix_zero_zero]; exact hσ)
  invFun u := ⟨dMatrixGL u, mem_matrixSubgroupD3.mpr ⟨u, u.ne_zero, rfl⟩⟩
  left_inv g := by
    obtain ⟨σ, -, hg⟩ := mem_matrixSubgroupD3.mp g.2; apply Subtype.ext; apply Units.ext; simp [hg]
  right_inv _ := by ext; rfl
  map_mul' g₁ g₂ := by
    obtain ⟨σ, -, hg₁⟩ := mem_matrixSubgroupD3.mp g₁.2
    obtain ⟨τ, -, hg₂⟩ := mem_matrixSubgroupD3.mp g₂.2
    ext; simp only [Units.val_mul, Units.val_mk0, Subgroup.coe_mul]
    change (Units.val g₁.1 * Units.val g₂.1) 0 0 = _
    rw [hg₁, hg₂, dMatrix_mul, dMatrix_zero_zero, dMatrix_zero_zero, dMatrix_zero_zero]

/-- Group isomorphism `autSubgroupD F ≃* Fˣ`. -/
noncomputable def autSubgroupDMulEquivUnits : autSubgroupD F ≃* Fˣ :=
  (autSubgroupDMulEquivD3 F).trans (matrixSubgroupD3MulEquivUnits F)

/-- Group isomorphism `T₃(L, F) ≃* Multiplicative (F × F)` sending `tMatrix α₃ β₃` to `(α₃, β₃)`. -/
def matrixSubgroupT3MulEquivAddProd : matrixSubgroupT3 F ≃* Multiplicative (F × F) where
  toFun g := Multiplicative.ofAdd
    ((g.1 : Matrix (Fin 3) (Fin 3) F) 2 0, (g.1 : Matrix (Fin 3) (Fin 3) F) 2 1)
  invFun p := ⟨tMatrixGL (Multiplicative.toAdd p).1 (Multiplicative.toAdd p).2,
    mem_matrixSubgroupT3.mpr ⟨_, _, rfl⟩⟩
  left_inv g := by
    obtain ⟨α₃, β₃, hg⟩ := mem_matrixSubgroupT3.mp g.2
    apply Subtype.ext; apply Units.ext; simp [hg, tMatrix_def]
  right_inv _ := rfl
  map_mul' g₁ g₂ := by
    obtain ⟨α₃, β₃, hg₁⟩ := mem_matrixSubgroupT3.mp g₁.2
    obtain ⟨γ₃, δ₃, hg₂⟩ := mem_matrixSubgroupT3.mp g₂.2
    apply Multiplicative.toAdd.injective
    simp only [toAdd_mul, toAdd_ofAdd, Subgroup.coe_mul, Prod.mk_add_mk]
    change ((Units.val g₁.1 * Units.val g₂.1) 2 0, (Units.val g₁.1 * Units.val g₂.1) 2 1) = _
    rw [hg₁, hg₂, tMatrix_mul]; simp [tMatrix_def]

/-- Group isomorphism `autSubgroupT F ≃* Multiplicative (F × F)`. -/
noncomputable def autSubgroupTMulEquivAddProd : autSubgroupT F ≃* Multiplicative (F × F) :=
  (autSubgroupTMulEquivT3 F).trans (matrixSubgroupT3MulEquivAddProd F)

/-- `matrixSubgroupT3 F` is an abelian group. -/
instance instCommGroupMatrixSubgroupT3 : CommGroup (matrixSubgroupT3 F) where
  mul_comm _ _ := (matrixSubgroupT3MulEquivAddProd F).injective
    (by rw [map_mul, map_mul, mul_comm])

/-- `autSubgroupT F` is an abelian group. -/
noncomputable instance instCommGroupAutSubgroupT : CommGroup (autSubgroupT F) where
  mul_comm f₁ f₂ := (autSubgroupTMulEquivT3 F).injective (by rw [map_mul, map_mul, mul_comm])

/-- Group isomorphism `J₃(L, F) ≃* Fˣ` sending `jMatrix lam` to `1 + lam`. -/
def matrixSubgroupJ3MulEquivUnits : matrixSubgroupJ3 F ≃* Fˣ where
  toFun g := Units.mk0 ((g.1 : Matrix (Fin 3) (Fin 3) F) 1 1)
    (by obtain ⟨lam, hlam, hg⟩ := mem_matrixSubgroupJ3.mp g.2; rw [hg, jMatrix_def]; exact hlam)
  invFun u := ⟨jMatrixGL ((u : F) - 1) (by simp),
    mem_matrixSubgroupJ3.mpr ⟨(u : F) - 1, by simp, rfl⟩⟩
  left_inv g := by
    obtain ⟨lam, -, hg⟩ := mem_matrixSubgroupJ3.mp g.2
    apply Subtype.ext; apply Units.ext; simp [hg, jMatrix_def]
  right_inv _ := by ext; simp [jMatrix_def]
  map_mul' g₁ g₂ := by
    obtain ⟨lam, -, hg₁⟩ := mem_matrixSubgroupJ3.mp g₁.2
    obtain ⟨μ, -, hg₂⟩ := mem_matrixSubgroupJ3.mp g₂.2
    ext; simp only [Units.val_mul, Units.val_mk0, Subgroup.coe_mul]
    change (Units.val g₁.1 * Units.val g₂.1) 1 1 = _
    rw [hg₁, hg₂, jMatrix_mul]; simp only [jMatrix_def, autMatrix_one_one]; ring

/-- Group isomorphism `autSubgroupJ F ≃* Fˣ`. -/
noncomputable def autSubgroupJMulEquivUnits : autSubgroupJ F ≃* Fˣ :=
  (autSubgroupJMulEquivJ3 F).trans (matrixSubgroupJ3MulEquivUnits F)

/-- Complete structure theorem for `Aut(Lei3 F)` over any field `F`: matrix image in `GL₃(F)`,
normality of `S` and `T` in `Aut(Lei3 F)`, semidirect decompositions `Aut(Lei3 F) ≅ S ⋊ D` and
`S ≅ T ⋊ J`, and factor isomorphisms `D ≅ Fˣ`, `T ≅ Multiplicative (F × F)`, and `J ≅ Fˣ`. -/
theorem autLei3_structure :
    (xiAutHom F).range = matrixSubgroupG F ∧
      Nonempty (LeftLeibnizAlgebra.Aut F (Lei3 F) ≃* matrixSubgroupG F) ∧
      (autSubgroupS F).Normal ∧ (s3InG F).Normal ∧
      (autSubgroupS F).map (xiAutHom F) = matrixSubgroupS3 F ∧
      (autSubgroupD F).map (xiAutHom F) = matrixSubgroupD3 F ∧
      (autSubgroupS F).IsComplement' (autSubgroupD F) ∧ (s3InG F).IsComplement' (d3InG F) ∧
      Nonempty (autSubgroupS F ⋊[(autSubgroupS F).normalizerMonoidHom.comp
        (Subgroup.inclusion ((autSubgroupS F).normalizer_eq_top ▸ le_top))]
        autSubgroupD F ≃* LeftLeibnizAlgebra.Aut F (Lei3 F)) ∧
      Nonempty (s3InG F ⋊[(s3InG F).normalizerMonoidHom.comp
        (Subgroup.inclusion ((s3InG F).normalizer_eq_top ▸ le_top))] d3InG F ≃* matrixSubgroupG F) ∧
      Nonempty (matrixSubgroupD3 F ≃* Fˣ) ∧ Nonempty (autSubgroupD F ≃* Fˣ) ∧
      (autSubgroupT F).Normal ∧ (t3InG F).Normal ∧
      (autSubgroupT F).map (xiAutHom F) = matrixSubgroupT3 F ∧
      (autSubgroupJ F).map (xiAutHom F) = matrixSubgroupJ3 F ∧
      (tInS F).IsComplement' (jInS F) ∧ (t3InS3 F).IsComplement' (j3InS3 F) ∧
      Nonempty (tInS F ⋊[(tInS F).normalizerMonoidHom.comp
        (Subgroup.inclusion ((tInS F).normalizer_eq_top ▸ le_top))] jInS F ≃* autSubgroupS F) ∧
      Nonempty (t3InS3 F ⋊[(t3InS3 F).normalizerMonoidHom.comp
        (Subgroup.inclusion ((t3InS3 F).normalizer_eq_top ▸ le_top))]
        j3InS3 F ≃* matrixSubgroupS3 F) ∧
      Nonempty (matrixSubgroupT3 F ≃* Multiplicative (F × F)) ∧
      Nonempty (autSubgroupT F ≃* Multiplicative (F × F)) ∧
      Nonempty (matrixSubgroupJ3 F ≃* Fˣ) ∧ Nonempty (autSubgroupJ F ≃* Fˣ) :=
  ⟨xiAutHom_range F, ⟨autMulEquivMatrixG F⟩, autSubgroupS_normal F, s3InG_normal F,
    map_xiAutHom_autSubgroupS F, map_xiAutHom_autSubgroupD F,
    isComplement_autSubgroupS_autSubgroupD F, isComplement_s3InG_d3InG F, ⟨autSemidirectEquivSD F⟩,
    ⟨matrixGSemidirectEquivS3D3 F⟩, ⟨matrixSubgroupD3MulEquivUnits F⟩,
    ⟨autSubgroupDMulEquivUnits F⟩, autSubgroupT_normal F, t3InG_normal F,
    map_xiAutHom_autSubgroupT F, map_xiAutHom_autSubgroupJ F, isComplement_tInS_jInS F,
    isComplement_t3InS3_j3InS3 F, ⟨autSSemidirectEquivTJ F⟩, ⟨matrixS3SemidirectEquivT3J3 F⟩,
    ⟨matrixSubgroupT3MulEquivAddProd F⟩, ⟨autSubgroupTMulEquivAddProd F⟩,
    ⟨matrixSubgroupJ3MulEquivUnits F⟩, ⟨autSubgroupJMulEquivUnits F⟩⟩

/-- Concrete non-commutativity witness over `ℚ`: `Aut(Lei3 ℚ)` is genuinely non-abelian. -/
theorem exists_aut_mul_ne_comm_rat :
    ∃ f g : LeftLeibnizAlgebra.Aut ℚ (Lei3 ℚ), f * g ≠ g * f := by
  refine ⟨zAut 1 0, dAut' (Units.mk0 2 (by norm_num)), fun hcomm ↦ ?_⟩
  have h := congrArg (fun k : LeftLeibnizAlgebra.Aut ℚ (Lei3 ℚ) ↦ (k a₁).c₃) hcomm
  norm_num [zAut, dAut', dAutFun'] at h

/-- Explicit non-identity element in `autSubgroupJ ℚ` corresponding to `lam = 1 ≠ 0`. -/
theorem exists_nontrivial_autSubgroupJ_rat : ∃ f : LeftLeibnizAlgebra.Aut ℚ (Lei3 ℚ),
    f ∈ autSubgroupJ ℚ ∧ f a₁ = a₁ + (1 : ℚ) • a₂ ∧ f ≠ 1 := by
  let f : LeftLeibnizAlgebra.Aut ℚ (Lei3 ℚ) := vAut 1 0 0 (by norm_num)
  refine ⟨f, mem_autSubgroupJ.mpr ⟨1, by ext <;> simp [f, vAut], by ext <;> norm_num [f, vAut],
    by ext <;> norm_num [f, vAut]⟩, by ext <;> simp [f, vAut], fun h1 ↦ ?_⟩
  have h := congrArg (fun k : LeftLeibnizAlgebra.Aut ℚ (Lei3 ℚ) ↦ (k a₁).c₂) h1
  simp [f, vAut] at h

/-- Explicit non-identity element in `autSubgroupD ℚ` corresponding to `σ = 2 ≠ 1`. -/
theorem exists_nontrivial_autSubgroupD_rat : ∃ f : LeftLeibnizAlgebra.Aut ℚ (Lei3 ℚ),
    f ∈ autSubgroupD ℚ ∧ f a₁ = (2 : ℚ) • a₁ ∧ f a₂ = (2 : ℚ) • a₂ ∧ f ≠ 1 := by
  let f : LeftLeibnizAlgebra.Aut ℚ (Lei3 ℚ) := dAut' (Units.mk0 2 (by norm_num))
  refine ⟨f, mem_autSubgroupD.mpr ⟨2, by ext <;> simp [f, dAut', dAutFun'],
    by ext <;> simp [f, dAut', dAutFun']⟩, by ext <;> simp [f, dAut', dAutFun'],
    by ext <;> simp [f, dAut', dAutFun'], fun h1 ↦ ?_⟩
  have h := congrArg (fun k : LeftLeibnizAlgebra.Aut ℚ (Lei3 ℚ) ↦ (k a₁).c₁) h1
  norm_num [f, dAut', dAutFun'] at h

end FactorGroupsAndMainTheorem

end Lei3

end Papers.arxiv_2305_00592

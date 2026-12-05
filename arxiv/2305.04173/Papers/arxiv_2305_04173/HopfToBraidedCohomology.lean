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

public import Papers.arxiv_2305_04173.HopfBraidedAlgebra
public import Papers.arxiv_2305_04173.HopfCohomologyDefs
public import Papers.arxiv_2305_04173.InfinitesimalDeformations
public import Papers.arxiv_2305_04173.BraidedMulCohomology

/-!
# Hopf Algebra Cohomology to Yang–Baxter Hochschild Cohomology

This module formalizes the infinitesimal Hopf algebra deformation associated with a normalized
Hopf algebra 2-cocycle and proves Theorem 5.1 of Masahico Saito and Emanuele Zappala,
*Yang-Baxter Hochschild Cohomology* (`arXiv:2305.04173v3`, Section 5), under standard Lean
axioms:

1. **Normalized Hopf 2-cocycle identities and infinitesimal Hopf algebra deformation**:
   `IsNormalizedHopfTwoCocycle.zeta_one`, `IsNormalizedHopfTwoCocycle.counit_xi`,
   `IsHopfTwoCocycle.d2H_xi_eq_zero`, and the `HopfAlgebra (TruncSeries k 1)` structure on
   `HopfInfDeform c` for `c : normalizedHopfTwoCocycles k H`.
2. **Adjoint Yang–Baxter deformation cochain `Ψ_ζ(ξ)`**:
   `psiHopfLinear`, `psiHopf`, `psiHopf_tmul`, `hopfAdjointYB_hopfInfDeform`,
   `hopfToYBHCochain`, and `isYBHTwoCocycle_psiHopf`.
3. **Coboundary compatibility and Theorem 5.1**:
   `hopfAdjointYB_intertwine`, `psiHopf_hopfCoboundary1`, `hopfToYBHCochain_hopfCoboundary1`,
   `hopfToYBHH2`, `ybhToHochschildH2`, `hopfToHochschildH2`,
   `ybhToHochschildH2_comp_hopfToYBHH2`, `hopfToYBHH2_ne_zero_of_hochschild_ne_zero`, and
   `hopfAdjointYB_of_comm`.

Concrete positive-characteristic witnesses for Examples 5.2 and 5.3 and Corollary 4.2 are
formalized in `Papers.arxiv_2305_04173.HopfToBraidedExamples`.

## Source correspondence

- `YBHoch_arXiv_v3.tex`, Section 5 (`\label{sec:Hopf_cohomology}`, lines 1072–1238):
  - Infinitesimal Hopf algebra deformation on `H ⊗ k[ℏ]/(ℏ²)` (lines 1096–1156):
    `IsNormalizedHopfTwoCocycle.zeta_one`, `IsNormalizedHopfTwoCocycle.counit_xi`,
    `HopfInfDeform`, `hopfInfDeformComul`, `hopfInfDeformCounit`, `hopfInfDeformAntipode`
  - Five-term Yang–Baxter cochain `Ψ_ζ(ξ)` and relation `R_{\tilde H} = R_H + ℏ Ψ_ζ(ξ)`
    (lines 1159–1198): `psiHopfLinear`, `psiHopf`, `psiHopf_tmul`,
    `hopfAdjointYB_hopfInfDeform`, `hopfToYBHCochain`, `isYBHTwoCocycle_psiHopf`
  - Theorem 5.1 (`\label{thm:Hopf_mono}`, lines 1178–1238):
    `hopfAdjointYB_intertwine`, `psiHopf_hopfCoboundary1`, `hopfToYBHCochain_hopfCoboundary1`,
    `hopfToYBHCocycles`, `hopfToYBHH2`, `ybhToHochschildH2`, `hopfToHochschildH2`,
    `ybhToHochschildH2_comp_hopfToYBHH2`, `hopfToYBHH2_ne_zero_of_hochschild_ne_zero`

## Formalization Notes

None.
-/

@[expose] public section

open scoped TensorProduct

namespace Papers.arxiv_2305_04173

section NormalizedCocycleLemmas

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]

/-- Every normalized Hopf algebra 2-cocycle vanishes on `1` in its coalgebra component:
`ζ(1) = 0`. -/
@[simp]
theorem IsNormalizedHopfTwoCocycle.zeta_one {c : HopfTwoCochain k H}
    (hc : IsNormalizedHopfTwoCocycle c) :
    c.zeta 1 = 0 := by
  have hb := hc.isHopfTwoCocycle.bialg 1 1
  have h1 : Coalgebra.comul (R := k) (1 : H) = (1 : H ⊗[k] H) := Bialgebra.comul_one
  rw [hc.xi_one_tmul 1, map_zero, zero_add, mul_one, h1, mul_one, one_mul,
    Algebra.TensorProduct.one_def, TensorProduct.tensorTensorTensorComm_tmul,
    LinearMap.add_apply, TensorProduct.map_tmul, TensorProduct.map_tmul,
    LinearMap.mul'_apply, mul_one, hc.xi_one_tmul 1, TensorProduct.tmul_zero,
    TensorProduct.zero_tmul, add_zero, zero_add] at hb
  have hsub := congr_arg (· - c.zeta 1) hb.symm
  simpa using hsub

/-- Every normalized Hopf algebra 2-cocycle takes values in `ker ε` on its algebra component:
`ε(ξ(x ⊗ y)) = 0`. -/
@[simp]
theorem IsNormalizedHopfTwoCocycle.counit_xi {c : HopfTwoCochain k H}
    (hc : IsNormalizedHopfTwoCocycle c) (x y : H) :
    Coalgebra.counit (R := k) (c.xi (x ⊗ₜ[k] y)) = 0 := by
  let ε : H →ₗ[k] k := Coalgebra.counit (R := k)
  let E : H ⊗[k] H →ₐ[k] k :=
    (Algebra.TensorProduct.lid k k).toAlgHom.comp
      (Algebra.TensorProduct.map (Bialgebra.counitAlgHom k H) (Bialgebra.counitAlgHom k H))
  have hE_tmul : ∀ a b : H, E (a ⊗ₜ[k] b) = ε a * ε b := fun a b ↦ by simp [E, ε]
  have hE_lin : E.toLinearMap =
      (TensorProduct.lid k k).toLinearMap ∘ₗ ε.rTensor k ∘ₗ ε.lTensor H := by
    ext a b; exact hE_tmul a b
  have hE_zeta : ∀ z : H, E (c.zeta z) = 0 := fun z ↦ by
    have hz : E.toLinearMap ∘ₗ c.zeta = 0 := by
      rw [hE_lin, LinearMap.comp_assoc, LinearMap.comp_assoc, hc.lTensor_counit_comp_zeta,
        LinearMap.comp_zero, LinearMap.comp_zero]
    exact LinearMap.congr_fun hz z
  have hE_comul : ∀ z : H, E (Coalgebra.comul z) = ε z := fun z ↦ by
    change E.toLinearMap (Coalgebra.comul z) = ε z
    rw [hE_lin]
    simp only [LinearMap.coe_comp, Function.comp_apply, ε, Coalgebra.lTensor_counit_comul,
      LinearMap.rTensor_tmul, LinearEquiv.coe_coe, TensorProduct.lid_tmul, smul_eq_mul, mul_one]
  let L : H ⊗[k] H →ₗ[k] H := (TensorProduct.lid k H).toLinearMap ∘ₗ ε.rTensor H
  let Rc : H ⊗[k] H →ₗ[k] H := (TensorProduct.rid k H).toLinearMap ∘ₗ ε.lTensor H
  have hm1 : E.toLinearMap ∘ₗ TensorProduct.map (LinearMap.mul' k H) c.xi ∘ₗ
      (TensorProduct.tensorTensorTensorComm k H H H H).toLinearMap =
        ε ∘ₗ c.xi ∘ₗ TensorProduct.map L L := by
    apply TensorProduct.ext'; intro u v
    induction u using TensorProduct.inductionOn with
    | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]
    | tmul x₁ x₂ =>
      induction v using TensorProduct.inductionOn with
      | add a b ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb]
      | tmul y₁ y₂ =>
        change E ((x₁ * y₁) ⊗ₜ[k] c.xi (x₂ ⊗ₜ[k] y₂)) = ε (c.xi ((ε x₁ • x₂) ⊗ₜ[k] (ε y₁ • y₂)))
        rw [hE_tmul, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul,
          map_smul, map_smul, smul_eq_mul, Bialgebra.counit_mul]
  have hm2 : E.toLinearMap ∘ₗ TensorProduct.map c.xi (LinearMap.mul' k H) ∘ₗ
      (TensorProduct.tensorTensorTensorComm k H H H H).toLinearMap =
        ε ∘ₗ c.xi ∘ₗ TensorProduct.map Rc Rc := by
    apply TensorProduct.ext'; intro u v
    induction u using TensorProduct.inductionOn with
    | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]
    | tmul x₁ x₂ =>
      induction v using TensorProduct.inductionOn with
      | add a b ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb]
      | tmul y₁ y₂ =>
        change E (c.xi (x₁ ⊗ₜ[k] y₁) ⊗ₜ[k] (x₂ * y₂)) = ε (c.xi ((ε x₂ • x₁) ⊗ₜ[k] (ε y₂ • y₁)))
        rw [hE_tmul, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul,
          map_smul, map_smul, smul_eq_mul, Bialgebra.counit_mul, mul_comm]
  have hb := congr_arg E (hc.isHopfTwoCocycle.bialg x y)
  rw [map_add, map_add, map_add, hE_comul, hE_zeta, add_zero, map_mul, map_mul,
    hE_zeta x, hE_zeta y, zero_mul, mul_zero, add_zero, add_zero, LinearMap.add_apply,
    map_add] at hb
  change ε (c.xi (x ⊗ₜ[k] y)) =
    (E.toLinearMap ∘ₗ TensorProduct.map (LinearMap.mul' k H) c.xi ∘ₗ
        (TensorProduct.tensorTensorTensorComm k H H H H).toLinearMap)
      (Coalgebra.comul x ⊗ₜ[k] Coalgebra.comul y) +
    (E.toLinearMap ∘ₗ TensorProduct.map c.xi (LinearMap.mul' k H) ∘ₗ
        (TensorProduct.tensorTensorTensorComm k H H H H).toLinearMap)
      (Coalgebra.comul x ⊗ₜ[k] Coalgebra.comul y) at hb
  rw [hm1, hm2] at hb
  simp only [LinearMap.coe_comp, Function.comp_apply, TensorProduct.map_tmul, L, Rc, ε,
    Coalgebra.rTensor_counit_comul, Coalgebra.lTensor_counit_comul, LinearEquiv.coe_coe,
    TensorProduct.lid_tmul, TensorProduct.rid_tmul, one_smul] at hb
  simpa [ε] using congr_arg (· - ε (c.xi (x ⊗ₜ[k] y))) hb.symm

/-- For any Hopf 2-cocycle `c`, its algebra component `c.xi` is a Hochschild 2-cocycle for
`LinearMap.mul' k H`. -/
theorem IsHopfTwoCocycle.d2H_xi_eq_zero {c : HopfTwoCochain k H} (hc : IsHopfTwoCocycle c) :
    d2H (LinearMap.mul' k H) c.xi = 0 := by
  apply ext3
  intro x y z
  simp only [d2H_apply_tmul, LinearMap.mul'_apply, LinearMap.zero_apply]
  rw [sub_sub, sub_eq_zero]
  exact hc.alg x y z

end NormalizedCocycleLemmas

section InfinitesimalHopfDeformation

/-- Dedicated module wrapper around `DeformMod k H 1 = TruncSeries k 1 ⊗[k] H` carrying the
infinitesimal Hopf algebra deformation over `TruncSeries k 1` associated with a normalized
Hopf algebra 2-cocycle `c`. -/
@[ext]
structure HopfInfDeform {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]
    (c : normalizedHopfTwoCocycles k H) where
  /-- Underlying element of `DeformMod k H 1`. -/
  raw : DeformMod k H 1

section CarrierInstances

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]
  (c : normalizedHopfTwoCocycles k H)

namespace HopfInfDeform

noncomputable instance : Zero (HopfInfDeform c) := ⟨⟨0⟩⟩
noncomputable instance : Add (HopfInfDeform c) := ⟨fun a b ↦ ⟨a.raw + b.raw⟩⟩
noncomputable instance : Neg (HopfInfDeform c) := ⟨fun a ↦ ⟨-a.raw⟩⟩
noncomputable instance : Sub (HopfInfDeform c) := ⟨fun a b ↦ ⟨a.raw - b.raw⟩⟩
noncomputable instance : SMul ℕ (HopfInfDeform c) := ⟨fun n a ↦ ⟨n • a.raw⟩⟩
noncomputable instance : SMul ℤ (HopfInfDeform c) := ⟨fun z a ↦ ⟨z • a.raw⟩⟩
noncomputable instance : SMul (TruncSeries k 1) (HopfInfDeform c) := ⟨fun r a ↦ ⟨r • a.raw⟩⟩

@[simp] theorem zero_raw : (0 : HopfInfDeform c).raw = 0 := rfl
@[simp] theorem add_raw (a b : HopfInfDeform c) : (a + b).raw = a.raw + b.raw := rfl
@[simp] theorem neg_raw (a : HopfInfDeform c) : (-a).raw = -a.raw := rfl
@[simp] theorem sub_raw (a b : HopfInfDeform c) : (a - b).raw = a.raw - b.raw := rfl
@[simp] theorem nsmul_raw (n : ℕ) (a : HopfInfDeform c) : (n • a).raw = n • a.raw := rfl
@[simp] theorem zsmul_raw (z : ℤ) (a : HopfInfDeform c) : (z • a).raw = z • a.raw := rfl
@[simp] theorem smul_raw (r : TruncSeries k 1) (a : HopfInfDeform c) :
    (r • a).raw = r • a.raw := rfl

noncomputable instance : AddCommGroup (HopfInfDeform c) where
  add_assoc a b d := HopfInfDeform.ext (add_assoc a.raw b.raw d.raw)
  zero_add a := HopfInfDeform.ext (zero_add a.raw)
  add_zero a := HopfInfDeform.ext (add_zero a.raw)
  neg_add_cancel a := HopfInfDeform.ext (neg_add_cancel a.raw)
  sub_eq_add_neg a b := HopfInfDeform.ext (sub_eq_add_neg a.raw b.raw)
  add_comm a b := HopfInfDeform.ext (add_comm a.raw b.raw)
  nsmul := (· • ·)
  nsmul_zero a := HopfInfDeform.ext (zero_nsmul a.raw)
  nsmul_succ n a := HopfInfDeform.ext (succ_nsmul a.raw n)
  zsmul := (· • ·)
  zsmul_zero' a := HopfInfDeform.ext (zero_zsmul a.raw)
  zsmul_succ' n a := HopfInfDeform.ext (SubNegMonoid.zsmul_succ' n a.raw)
  zsmul_neg' n a := HopfInfDeform.ext (SubNegMonoid.zsmul_neg' n a.raw)

noncomputable instance : Module (TruncSeries k 1) (HopfInfDeform c) where
  one_smul a := HopfInfDeform.ext (one_smul _ a.raw)
  mul_smul r s a := HopfInfDeform.ext (mul_smul r s a.raw)
  smul_zero r := HopfInfDeform.ext (smul_zero r)
  smul_add r a b := HopfInfDeform.ext (smul_add r a.raw b.raw)
  add_smul r s a := HopfInfDeform.ext (add_smul r s a.raw)
  zero_smul a := HopfInfDeform.ext (zero_smul _ a.raw)

end HopfInfDeform

/-- Canonical `TruncSeries k 1`-linear equivalence between `HopfInfDeform c` and
`DeformMod k H 1`. -/
noncomputable def hopfInfDeformLinearEquiv :
    HopfInfDeform c ≃ₗ[TruncSeries k 1] DeformMod k H 1 where
  toFun := HopfInfDeform.raw
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun := HopfInfDeform.mk
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem hopfInfDeformLinearEquiv_apply (a : HopfInfDeform c) :
    hopfInfDeformLinearEquiv c a = a.raw := rfl

@[simp] theorem hopfInfDeformLinearEquiv_symm_apply (u : DeformMod k H 1) :
    (hopfInfDeformLinearEquiv c).symm u = ⟨u⟩ := rfl

/-- Canonical `TruncSeries k 1`-linear equivalence between
`T2 (TruncSeries k 1) (HopfInfDeform c)` and `TruncSeries k 1 ⊗[k] (H ⊗[k] H)`. -/
noncomputable def hopfInfDeformTensor2Equiv :
    T2 (TruncSeries k 1) (HopfInfDeform c) ≃ₗ[TruncSeries k 1]
      TruncSeries k 1 ⊗[k] (H ⊗[k] H) :=
  (TensorProduct.congr (hopfInfDeformLinearEquiv c) (hopfInfDeformLinearEquiv c)).trans
    (TensorProduct.AlgebraTensorModule.distribBaseChange k (TruncSeries k 1) H H).symm

@[simp] theorem hopfInfDeformTensor2Equiv_tmul (r s : TruncSeries k 1) (x y : H) :
    hopfInfDeformTensor2Equiv c (⟨r ⊗ₜ[k] x⟩ ⊗ₜ[TruncSeries k 1] ⟨s ⊗ₜ[k] y⟩) =
      (r * s) ⊗ₜ[k] (x ⊗ₜ[k] y) := by simp [hopfInfDeformTensor2Equiv]

@[simp] theorem hopfInfDeformTensor2Equiv_symm_one_tmul (x y : H) :
    (hopfInfDeformTensor2Equiv c).symm ((1 : TruncSeries k 1) ⊗ₜ[k] (x ⊗ₜ[k] y)) =
      ⟨(1 : TruncSeries k 1) ⊗ₜ[k] x⟩ ⊗ₜ[TruncSeries k 1] ⟨(1 : TruncSeries k 1) ⊗ₜ[k] y⟩ := by
  apply (hopfInfDeformTensor2Equiv c).injective; simp

@[simp] theorem hopfInfDeformTensor2Equiv_symm_hbar_tmul (x y : H) :
    (hopfInfDeformTensor2Equiv c).symm (hbar k 1 ⊗ₜ[k] (x ⊗ₜ[k] y)) =
      hbar k 1 •
        (⟨(1 : TruncSeries k 1) ⊗ₜ[k] x⟩ ⊗ₜ[TruncSeries k 1] ⟨(1 : TruncSeries k 1) ⊗ₜ[k] y⟩) := by
  apply (hopfInfDeformTensor2Equiv c).injective; rw [map_smul]; simp [TensorProduct.smul_tmul']

/-- Canonical `TruncSeries k 1`-linear equivalence between right-associated three-fold tensor
products of `HopfInfDeform c` and `TruncSeries k 1 ⊗[k] (H ⊗[k] (H ⊗[k] H))`. -/
noncomputable def hopfInfDeformTensor3RightEquiv :
    HopfInfDeform c ⊗[TruncSeries k 1] T2 (TruncSeries k 1) (HopfInfDeform c) ≃ₗ[TruncSeries k 1]
      TruncSeries k 1 ⊗[k] (H ⊗[k] (H ⊗[k] H)) :=
  (TensorProduct.congr (hopfInfDeformLinearEquiv c) (hopfInfDeformTensor2Equiv c)).trans
    (TensorProduct.AlgebraTensorModule.distribBaseChange k (TruncSeries k 1) H (H ⊗[k] H)).symm

@[simp] theorem hopfInfDeformTensor3RightEquiv_tmul (r s t : TruncSeries k 1) (x y z : H) :
    hopfInfDeformTensor3RightEquiv c
        (⟨r ⊗ₜ[k] x⟩ ⊗ₜ[TruncSeries k 1] (⟨s ⊗ₜ[k] y⟩ ⊗ₜ[TruncSeries k 1] ⟨t ⊗ₜ[k] z⟩)) =
      (r * (s * t)) ⊗ₜ[k] (x ⊗ₜ[k] (y ⊗ₜ[k] z)) := by simp [hopfInfDeformTensor3RightEquiv]

/-- Extensionality for `TruncSeries k 1`-linear maps out of `HopfInfDeform c` on generators
`⟨1 ⊗ₜ[k] x⟩`. -/
theorem ext1_hopfInfDeform {W : Type*} [AddCommMonoid W] [Module (TruncSeries k 1) W]
    {f g : HopfInfDeform c →ₗ[TruncSeries k 1] W}
    (h : ∀ x : H, f ⟨(1 : TruncSeries k 1) ⊗ₜ[k] x⟩ = g ⟨(1 : TruncSeries k 1) ⊗ₜ[k] x⟩) :
    f = g := by
  have h' : f ∘ₗ (hopfInfDeformLinearEquiv c).symm.toLinearMap =
      g ∘ₗ (hopfInfDeformLinearEquiv c).symm.toLinearMap := ext1_deformMod h
  exact LinearMap.ext fun a ↦ LinearMap.congr_fun h' a.raw

/-- Extensionality for `TruncSeries k 1`-linear maps out of
`T2 (TruncSeries k 1) (HopfInfDeform c)` on generators `⟨1 ⊗ₜ[k] x⟩ ⊗ₜ ⟨1 ⊗ₜ[k] y⟩`. -/
theorem ext2_hopfInfDeform {W : Type*} [AddCommMonoid W] [Module (TruncSeries k 1) W]
    {f g : T2 (TruncSeries k 1) (HopfInfDeform c) →ₗ[TruncSeries k 1] W}
    (h : ∀ x y : H,
      f (⟨(1 : TruncSeries k 1) ⊗ₜ[k] x⟩ ⊗ₜ[TruncSeries k 1] ⟨(1 : TruncSeries k 1) ⊗ₜ[k] y⟩) =
      g (⟨(1 : TruncSeries k 1) ⊗ₜ[k] x⟩ ⊗ₜ[TruncSeries k 1] ⟨(1 : TruncSeries k 1) ⊗ₜ[k] y⟩)) :
    f = g := by
  let e := TensorProduct.congr (hopfInfDeformLinearEquiv c) (hopfInfDeformLinearEquiv c)
  have h' : f ∘ₗ e.symm.toLinearMap = g ∘ₗ e.symm.toLinearMap := ext2_deformMod h
  refine LinearMap.ext fun z ↦ ?_
  simpa only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply] using LinearMap.congr_fun h' (e z)

noncomputable instance : One (HopfInfDeform c) := ⟨⟨(1 : TruncSeries k 1) ⊗ₜ[k] (1 : H)⟩⟩

@[simp] theorem HopfInfDeform.one_raw :
    (1 : HopfInfDeform c).raw = (1 : TruncSeries k 1) ⊗ₜ[k] (1 : H) := rfl

noncomputable instance : Mul (HopfInfDeform c) where
  mul a b := ⟨infDeformMul (LinearMap.mul' k H) c.1.xi (a.raw ⊗ₜ[TruncSeries k 1] b.raw)⟩

theorem HopfInfDeform.mul_raw (a b : HopfInfDeform c) :
    (a * b).raw = infDeformMul (LinearMap.mul' k H) c.1.xi (a.raw ⊗ₜ[TruncSeries k 1] b.raw) := rfl

private lemma infDeformMul_eq_add (μ ψ : T2 k H →ₗ[k] H) :
    infDeformMul μ ψ = baseChangeBilinear μ + hbar k 1 • baseChangeBilinear ψ := rfl

@[simp] theorem HopfInfDeform.tmul_mul_tmul (r s : TruncSeries k 1) (x y : H) :
    (⟨r ⊗ₜ[k] x⟩ : HopfInfDeform c) * ⟨s ⊗ₜ[k] y⟩ =
      ⟨(r * s) ⊗ₜ[k] (x * y) + (hbar k 1 * (r * s)) ⊗ₜ[k] c.1.xi (x ⊗ₜ[k] y)⟩ := by
  apply HopfInfDeform.ext
  simp [HopfInfDeform.mul_raw, infDeformMul_eq_add, TensorProduct.smul_tmul', smul_eq_mul]

noncomputable instance : Ring (HopfInfDeform c) where
  left_distrib a b d := by
    apply HopfInfDeform.ext; simp [HopfInfDeform.mul_raw, TensorProduct.tmul_add]
  right_distrib a b d := by
    apply HopfInfDeform.ext; simp [HopfInfDeform.mul_raw, TensorProduct.add_tmul]
  zero_mul a := by apply HopfInfDeform.ext; simp [HopfInfDeform.mul_raw]
  mul_zero a := by apply HopfInfDeform.ext; simp [HopfInfDeform.mul_raw]
  mul_assoc a b d := by
    have hassoc : IsAssociativeMul (infDeformMul (LinearMap.mul' k H) c.1.xi) :=
      (isAssociativeMul_infDeform_iff (isAssociativeMul_mul' k H) c.1.xi).mpr
        c.2.isHopfTwoCocycle.d2H_xi_eq_zero
    exact HopfInfDeform.ext ((isAssociativeMul_iff_tmul _).mp hassoc a.raw b.raw d.raw)
  one_mul a := by
    apply HopfInfDeform.ext; rw [HopfInfDeform.mul_raw, HopfInfDeform.one_raw]
    induction a.raw using TensorProduct.inductionOn with
    | add u v hu hv => rw [TensorProduct.tmul_add, map_add, hu, hv]
    | tmul r x => simp [infDeformMul_eq_add, c.2.xi_one_tmul x]
  mul_one a := by
    apply HopfInfDeform.ext; rw [HopfInfDeform.mul_raw, HopfInfDeform.one_raw]
    induction a.raw using TensorProduct.inductionOn with
    | add u v hu hv => rw [TensorProduct.add_tmul, map_add, hu, hv]
    | tmul r x => simp [infDeformMul_eq_add, c.2.xi_tmul_one x]

noncomputable abbrev instAlgebraHopfInfDeform : Algebra (TruncSeries k 1) (HopfInfDeform c) :=
  Algebra.ofModule
    (fun r a b ↦ HopfInfDeform.ext (by
      rw [HopfInfDeform.mul_raw, HopfInfDeform.smul_raw, ← TensorProduct.smul_tmul', map_smul,
        HopfInfDeform.smul_raw, HopfInfDeform.mul_raw]))
    (fun r a b ↦ HopfInfDeform.ext (by
      rw [HopfInfDeform.mul_raw, HopfInfDeform.smul_raw, TensorProduct.tmul_smul, map_smul,
        HopfInfDeform.smul_raw, HopfInfDeform.mul_raw]))

attribute [instance] instAlgebraHopfInfDeform

@[simp] theorem HopfInfDeform.algebraMap_apply (r : TruncSeries k 1) :
    algebraMap (TruncSeries k 1) (HopfInfDeform c) r = ⟨r ⊗ₜ[k] (1 : H)⟩ := by
  rw [Algebra.algebraMap_eq_smul_one]; apply HopfInfDeform.ext; simp [TensorProduct.smul_tmul']

theorem HopfInfDeform.mul'_eq :
    (LinearMap.mul' (TruncSeries k 1) (HopfInfDeform c)) =
      (hopfInfDeformLinearEquiv c).symm.toLinearMap ∘ₗ
        infDeformMul (LinearMap.mul' k H) c.1.xi ∘ₗ
        (TensorProduct.congr (hopfInfDeformLinearEquiv c)
          (hopfInfDeformLinearEquiv c)).toLinearMap := by
  apply ext2_hopfInfDeform; intro x y; apply HopfInfDeform.ext
  simp [infDeformMul_eq_add, TensorProduct.smul_tmul']

/-- Deformed comultiplication `Δ + ℏ ζ` on `HopfInfDeform c`. -/
noncomputable def hopfInfDeformComul :
    HopfInfDeform c →ₗ[TruncSeries k 1] T2 (TruncSeries k 1) (HopfInfDeform c) :=
  (hopfInfDeformTensor2Equiv c).symm.toLinearMap ∘ₗ
    ((Coalgebra.comul (R := k) (A := H)).baseChange (TruncSeries k 1) +
      hbar k 1 • c.1.zeta.baseChange (TruncSeries k 1)) ∘ₗ
    (hopfInfDeformLinearEquiv c).toLinearMap

/-- Undeformed counit `ε` extended to `HopfInfDeform c →ₗ[TruncSeries k 1] TruncSeries k 1`. -/
noncomputable def hopfInfDeformCounit :
    HopfInfDeform c →ₗ[TruncSeries k 1] TruncSeries k 1 :=
  (TensorProduct.AlgebraTensorModule.rid k (TruncSeries k 1) (TruncSeries k 1)).toLinearMap ∘ₗ
    (Coalgebra.counit (R := k) (A := H)).baseChange (TruncSeries k 1) ∘ₗ
    (hopfInfDeformLinearEquiv c).toLinearMap

@[simp] theorem hopfInfDeformComul_tmul (r : TruncSeries k 1) (x : H) :
    hopfInfDeformComul c ⟨r ⊗ₜ[k] x⟩ =
      (hopfInfDeformTensor2Equiv c).symm
        (r ⊗ₜ[k] Coalgebra.comul x + (hbar k 1 * r) ⊗ₜ[k] c.1.zeta x) := by
  simp [hopfInfDeformComul, TensorProduct.smul_tmul', smul_eq_mul]

@[simp] theorem hopfInfDeformCounit_tmul (r : TruncSeries k 1) (x : H) :
    hopfInfDeformCounit c ⟨r ⊗ₜ[k] x⟩ = Coalgebra.counit (R := k) x • r := by
  simp [hopfInfDeformCounit]

@[simp] theorem HopfInfDeform.mk_zero : (⟨0⟩ : HopfInfDeform c) = 0 := rfl
@[simp] theorem HopfInfDeform.mk_add (u v : DeformMod k H 1) :
    (⟨u + v⟩ : HopfInfDeform c) = ⟨u⟩ + ⟨v⟩ := rfl
@[simp] theorem HopfInfDeform.mk_sub (u v : DeformMod k H 1) :
    (⟨u - v⟩ : HopfInfDeform c) = ⟨u⟩ - ⟨v⟩ := rfl

private lemma hbar_tmul_eq_smul {M : Type*} [AddCommGroup M] [Module k M] (v : M) :
    hbar k 1 ⊗ₜ[k] v = hbar k 1 • ((1 : TruncSeries k 1) ⊗ₜ[k] v) := by
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

private lemma lTensor_comul_symm_one_tmul (u : H ⊗[k] H) :
    hopfInfDeformTensor3RightEquiv c
        ((hopfInfDeformComul c).lTensor (HopfInfDeform c)
          ((hopfInfDeformTensor2Equiv c).symm ((1 : TruncSeries k 1) ⊗ₜ[k] u))) =
      (1 : TruncSeries k 1) ⊗ₜ[k] (Coalgebra.comul (R := k)).lTensor H u +
        hbar k 1 ⊗ₜ[k] c.1.zeta.lTensor H u := by
  induction u using TensorProduct.inductionOn with
  | add u₁ u₂ hu₁ hu₂ => simp only [TensorProduct.tmul_add, map_add, hu₁, hu₂]; abel
  | tmul a b =>
    rw [hopfInfDeformTensor2Equiv_symm_one_tmul, LinearMap.lTensor_tmul, hopfInfDeformComul_tmul,
      mul_one, map_add, TensorProduct.tmul_add, map_add]
    have h1 : ∀ v : H ⊗[k] H, ∀ r : TruncSeries k 1,
        hopfInfDeformTensor3RightEquiv c
          (⟨(1 : TruncSeries k 1) ⊗ₜ[k] a⟩ ⊗ₜ[TruncSeries k 1]
            (hopfInfDeformTensor2Equiv c).symm (r ⊗ₜ[k] v)) = r ⊗ₜ[k] (a ⊗ₜ[k] v) := by
      intro v r
      induction v using TensorProduct.inductionOn with
      | add v₁ v₂ hv₁ hv₂ => simp only [TensorProduct.tmul_add, map_add, hv₁, hv₂]
      | tmul b₁ b₂ =>
        have hr : r ⊗ₜ[k] (b₁ ⊗ₜ[k] b₂) = r • ((1 : TruncSeries k 1) ⊗ₜ[k] (b₁ ⊗ₜ[k] b₂)) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [hr, map_smul, hopfInfDeformTensor2Equiv_symm_one_tmul, TensorProduct.tmul_smul,
          map_smul, hopfInfDeformTensor3RightEquiv_tmul, one_mul, mul_one,
          TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [h1, h1, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul]

private lemma assoc_rTensor_comul_symm_one_tmul (u : H ⊗[k] H) :
    hopfInfDeformTensor3RightEquiv c
        (TensorProduct.assoc (TruncSeries k 1) (HopfInfDeform c) (HopfInfDeform c)
          (HopfInfDeform c)
          ((hopfInfDeformComul c).rTensor (HopfInfDeform c)
            ((hopfInfDeformTensor2Equiv c).symm ((1 : TruncSeries k 1) ⊗ₜ[k] u)))) =
      (1 : TruncSeries k 1) ⊗ₜ[k]
          TensorProduct.assoc k H H H ((Coalgebra.comul (R := k)).rTensor H u) +
        hbar k 1 ⊗ₜ[k] TensorProduct.assoc k H H H (c.1.zeta.rTensor H u) := by
  induction u using TensorProduct.inductionOn with
  | add u₁ u₂ hu₁ hu₂ => simp only [TensorProduct.tmul_add, map_add, hu₁, hu₂]; abel
  | tmul a b =>
    rw [hopfInfDeformTensor2Equiv_symm_one_tmul, LinearMap.rTensor_tmul, hopfInfDeformComul_tmul,
      mul_one, map_add, TensorProduct.add_tmul, map_add, map_add]
    have h1 : ∀ v : H ⊗[k] H, ∀ r : TruncSeries k 1,
        hopfInfDeformTensor3RightEquiv c
          (TensorProduct.assoc (TruncSeries k 1) (HopfInfDeform c) (HopfInfDeform c)
            (HopfInfDeform c)
            ((hopfInfDeformTensor2Equiv c).symm (r ⊗ₜ[k] v) ⊗ₜ[TruncSeries k 1]
              ⟨(1 : TruncSeries k 1) ⊗ₜ[k] b⟩)) =
          r ⊗ₜ[k] TensorProduct.assoc k H H H (v ⊗ₜ[k] b) := by
      intro v r
      induction v using TensorProduct.inductionOn with
      | add v₁ v₂ hv₁ hv₂ =>
        simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, hv₁, hv₂]
      | tmul a₁ a₂ =>
        have hr : r ⊗ₜ[k] (a₁ ⊗ₜ[k] a₂) = r • ((1 : TruncSeries k 1) ⊗ₜ[k] (a₁ ⊗ₜ[k] a₂)) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [hr, map_smul, hopfInfDeformTensor2Equiv_symm_one_tmul, ← TensorProduct.smul_tmul',
          map_smul, map_smul, TensorProduct.assoc_tmul, hopfInfDeformTensor3RightEquiv_tmul,
          one_mul, mul_one, TensorProduct.assoc_tmul, TensorProduct.smul_tmul', smul_eq_mul,
          mul_one]
    rw [h1, h1, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul]

private lemma rTensor_counit_symm_one_tmul (u : H ⊗[k] H) :
    (hopfInfDeformCounit c).rTensor (HopfInfDeform c)
        ((hopfInfDeformTensor2Equiv c).symm ((1 : TruncSeries k 1) ⊗ₜ[k] u)) =
      (1 : TruncSeries k 1) ⊗ₜ[TruncSeries k 1]
        ⟨(1 : TruncSeries k 1) ⊗ₜ[k]
          (TensorProduct.lid k H) ((Coalgebra.counit (R := k)).rTensor H u)⟩ := by
  induction u using TensorProduct.inductionOn with
  | add u₁ u₂ hu₁ hu₂ =>
    rw [TensorProduct.tmul_add, map_add, map_add, hu₁, hu₂, map_add, map_add,
      TensorProduct.tmul_add, HopfInfDeform.mk_add, TensorProduct.tmul_add]
  | tmul a b =>
    let s := Coalgebra.counit (R := k) a
    let r : TruncSeries k 1 := s • 1
    have hr : r = r • (1 : TruncSeries k 1) := by simp
    have hsmul : r • (⟨(1 : TruncSeries k 1) ⊗ₜ[k] b⟩ : HopfInfDeform c) =
        ⟨(1 : TruncSeries k 1) ⊗ₜ[k] (s • b)⟩ := by
      apply HopfInfDeform.ext
      change r • ((1 : TruncSeries k 1) ⊗ₜ[k] b) = (1 : TruncSeries k 1) ⊗ₜ[k] (s • b)
      rw [TensorProduct.smul_tmul']
      change ((s • (1 : TruncSeries k 1)) * 1) ⊗ₜ[k] b = (1 : TruncSeries k 1) ⊗ₜ[k] (s • b)
      rw [mul_one]; exact TensorProduct.smul_tmul (R := k) s (1 : TruncSeries k 1) b
    rw [hopfInfDeformTensor2Equiv_symm_one_tmul, LinearMap.rTensor_tmul, hopfInfDeformCounit_tmul,
      LinearMap.rTensor_tmul, TensorProduct.lid_tmul]
    change r ⊗ₜ[TruncSeries k 1] (⟨(1 : TruncSeries k 1) ⊗ₜ[k] b⟩ : HopfInfDeform c) = _
    rw [hr, TensorProduct.smul_tmul, hsmul]

private lemma lTensor_counit_symm_one_tmul (u : H ⊗[k] H) :
    (hopfInfDeformCounit c).lTensor (HopfInfDeform c)
        ((hopfInfDeformTensor2Equiv c).symm ((1 : TruncSeries k 1) ⊗ₜ[k] u)) =
      ⟨(1 : TruncSeries k 1) ⊗ₜ[k]
        (TensorProduct.rid k H) ((Coalgebra.counit (R := k)).lTensor H u)⟩ ⊗ₜ[TruncSeries k 1]
        (1 : TruncSeries k 1) := by
  induction u using TensorProduct.inductionOn with
  | add u₁ u₂ hu₁ hu₂ =>
    rw [TensorProduct.tmul_add, map_add, map_add, hu₁, hu₂, map_add, map_add,
      TensorProduct.tmul_add, HopfInfDeform.mk_add, TensorProduct.add_tmul]
  | tmul a b =>
    let s := Coalgebra.counit (R := k) b
    let r : TruncSeries k 1 := s • 1
    have hr : r = r • (1 : TruncSeries k 1) := by simp
    have hsmul : r • (⟨(1 : TruncSeries k 1) ⊗ₜ[k] a⟩ : HopfInfDeform c) =
        ⟨(1 : TruncSeries k 1) ⊗ₜ[k] (s • a)⟩ := by
      apply HopfInfDeform.ext
      change r • ((1 : TruncSeries k 1) ⊗ₜ[k] a) = (1 : TruncSeries k 1) ⊗ₜ[k] (s • a)
      rw [TensorProduct.smul_tmul']
      change ((s • (1 : TruncSeries k 1)) * 1) ⊗ₜ[k] a = (1 : TruncSeries k 1) ⊗ₜ[k] (s • a)
      rw [mul_one]; exact TensorProduct.smul_tmul (R := k) s (1 : TruncSeries k 1) a
    rw [hopfInfDeformTensor2Equiv_symm_one_tmul, LinearMap.lTensor_tmul, hopfInfDeformCounit_tmul,
      LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
    change (⟨(1 : TruncSeries k 1) ⊗ₜ[k] a⟩ : HopfInfDeform c) ⊗ₜ[TruncSeries k 1] r = _
    rw [hr, ← TensorProduct.smul_tmul, hsmul]

noncomputable instance : Coalgebra (TruncSeries k 1) (HopfInfDeform c) where
  comul := hopfInfDeformComul c
  counit := hopfInfDeformCounit c
  coassoc := by
    apply ext1_hopfInfDeform; intro x; apply (hopfInfDeformTensor3RightEquiv c).injective
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
      hopfInfDeformComul_tmul, mul_one, map_add]
    rw [hbar_tmul_eq_smul (c.1.zeta x)]
    simp only [map_smul, lTensor_comul_symm_one_tmul, assoc_rTensor_comul_symm_one_tmul]
    simp only [smul_add, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
      hbar_one_mul_hbar_one, TensorProduct.zero_tmul, add_zero]
    rw [Coalgebra.coassoc_apply x, add_assoc, ← TensorProduct.tmul_add, add_assoc,
      ← TensorProduct.tmul_add, ← map_add,
      ← (isCoalgTwoCocycle_iff c.1.zeta).mp c.2.isHopfTwoCocycle.coalg x]
  rTensor_counit_comp_comul := by
    apply ext1_hopfInfDeform; intro x
    simp only [LinearMap.coe_comp, Function.comp_apply, hopfInfDeformComul_tmul, mul_one,
      map_add, TensorProduct.mk_apply]
    have hz : (Coalgebra.counit (R := k)).rTensor H (c.1.zeta x) = 0 :=
      LinearMap.congr_fun c.2.rTensor_counit_comp_zeta x
    rw [hbar_tmul_eq_smul (c.1.zeta x), map_smul, map_smul, rTensor_counit_symm_one_tmul,
      rTensor_counit_symm_one_tmul, hz, Coalgebra.rTensor_counit_comul, TensorProduct.lid_tmul,
      one_smul, map_zero, TensorProduct.tmul_zero, HopfInfDeform.mk_zero,
      TensorProduct.tmul_zero, smul_zero, add_zero]
  lTensor_counit_comp_comul := by
    apply ext1_hopfInfDeform; intro x
    simp only [LinearMap.coe_comp, Function.comp_apply, hopfInfDeformComul_tmul, mul_one,
      map_add, LinearMap.flip_apply, TensorProduct.mk_apply]
    have hz : (Coalgebra.counit (R := k)).lTensor H (c.1.zeta x) = 0 :=
      LinearMap.congr_fun c.2.lTensor_counit_comp_zeta x
    rw [hbar_tmul_eq_smul (c.1.zeta x), map_smul, map_smul, lTensor_counit_symm_one_tmul,
      lTensor_counit_symm_one_tmul, hz, Coalgebra.lTensor_counit_comul, TensorProduct.rid_tmul,
      one_smul, map_zero, TensorProduct.tmul_zero, HopfInfDeform.mk_zero,
      TensorProduct.zero_tmul, smul_zero, add_zero]

private lemma tensor2_mul_symm_one_tmul (u v : H ⊗[k] H) :
    hopfInfDeformTensor2Equiv c
        ((hopfInfDeformTensor2Equiv c).symm ((1 : TruncSeries k 1) ⊗ₜ[k] u) *
          (hopfInfDeformTensor2Equiv c).symm ((1 : TruncSeries k 1) ⊗ₜ[k] v)) =
      (1 : TruncSeries k 1) ⊗ₜ[k] (u * v) +
        hbar k 1 ⊗ₜ[k]
          ((TensorProduct.map (LinearMap.mul' k H) c.1.xi +
            TensorProduct.map c.1.xi (LinearMap.mul' k H))
            (TensorProduct.tensorTensorTensorComm k H H H H (u ⊗ₜ[k] v))) := by
  induction u using TensorProduct.inductionOn with
  | add u₁ u₂ hu₁ hu₂ =>
    simp only [TensorProduct.tmul_add, map_add, add_mul, TensorProduct.add_tmul, hu₁, hu₂]; abel
  | tmul x₁ x₂ =>
    induction v using TensorProduct.inductionOn with
    | add v₁ v₂ hv₁ hv₂ => simp only [TensorProduct.tmul_add, map_add, mul_add, hv₁, hv₂]; abel
    | tmul y₁ y₂ =>
      rw [hopfInfDeformTensor2Equiv_symm_one_tmul, hopfInfDeformTensor2Equiv_symm_one_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, HopfInfDeform.tmul_mul_tmul,
        HopfInfDeform.tmul_mul_tmul, mul_one, mul_one, HopfInfDeform.mk_add, HopfInfDeform.mk_add]
      simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add,
        hopfInfDeformTensor2Equiv_tmul, one_mul, mul_one, hbar_one_mul_hbar_one,
        TensorProduct.zero_tmul, add_zero, Algebra.TensorProduct.tmul_mul_tmul,
        TensorProduct.tensorTensorTensorComm_tmul, LinearMap.add_apply, TensorProduct.map_tmul,
        LinearMap.mul'_apply]
      abel

private lemma hopfInfDeform_counit_mul (a b : HopfInfDeform c) :
    hopfInfDeformCounit c (a * b) = hopfInfDeformCounit c a * hopfInfDeformCounit c b := by
  let lhs : T2 (TruncSeries k 1) (HopfInfDeform c) →ₗ[TruncSeries k 1] TruncSeries k 1 :=
    hopfInfDeformCounit c ∘ₗ LinearMap.mul' (TruncSeries k 1) (HopfInfDeform c)
  let rhs : T2 (TruncSeries k 1) (HopfInfDeform c) →ₗ[TruncSeries k 1] TruncSeries k 1 :=
    LinearMap.mul' (TruncSeries k 1) (TruncSeries k 1) ∘ₗ
      TensorProduct.map (hopfInfDeformCounit c) (hopfInfDeformCounit c)
  have heq : lhs = rhs := by
    apply ext2_hopfInfDeform; intro x y
    simp only [lhs, rhs, LinearMap.coe_comp, Function.comp_apply, LinearMap.mul'_apply,
      TensorProduct.map_tmul, HopfInfDeform.tmul_mul_tmul, mul_one, HopfInfDeform.mk_add,
      map_add, hopfInfDeformCounit_tmul, c.2.counit_xi x y, zero_smul, add_zero,
      Bialgebra.counit_mul, ← Algebra.algebraMap_eq_smul_one, map_mul]
  exact LinearMap.congr_fun heq (a ⊗ₜ[TruncSeries k 1] b)

private lemma hopfInfDeform_comul_mul (a b : HopfInfDeform c) :
    hopfInfDeformComul c (a * b) = hopfInfDeformComul c a * hopfInfDeformComul c b := by
  let lhs : T2 (TruncSeries k 1) (HopfInfDeform c) →ₗ[TruncSeries k 1]
      T2 (TruncSeries k 1) (HopfInfDeform c) :=
    hopfInfDeformComul c ∘ₗ LinearMap.mul' (TruncSeries k 1) (HopfInfDeform c)
  let rhs : T2 (TruncSeries k 1) (HopfInfDeform c) →ₗ[TruncSeries k 1]
      T2 (TruncSeries k 1) (HopfInfDeform c) :=
    LinearMap.mul' (TruncSeries k 1) (T2 (TruncSeries k 1) (HopfInfDeform c)) ∘ₗ
      TensorProduct.map (hopfInfDeformComul c) (hopfInfDeformComul c)
  have heq : lhs = rhs := by
    apply ext2_hopfInfDeform; intro x y; apply (hopfInfDeformTensor2Equiv c).injective
    simp only [lhs, rhs, LinearMap.coe_comp, Function.comp_apply, LinearMap.mul'_apply,
      TensorProduct.map_tmul, HopfInfDeform.tmul_mul_tmul, mul_one]
    have hsmul_one : ∀ v w : H ⊗[k] H,
        hbar k 1 • ((1 : TruncSeries k 1) ⊗ₜ[k] v + hbar k 1 ⊗ₜ[k] w) = hbar k 1 ⊗ₜ[k] v :=
      fun v w ↦ by
        rw [smul_add, TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, mul_one,
          smul_eq_mul, hbar_one_mul_hbar_one, TensorProduct.zero_tmul, add_zero]
    rw [HopfInfDeform.mk_add, map_add, hopfInfDeformComul_tmul, hopfInfDeformComul_tmul,
      hopfInfDeformComul_tmul, hopfInfDeformComul_tmul, mul_one, hbar_one_mul_hbar_one,
      TensorProduct.zero_tmul, add_zero, ← map_add, LinearEquiv.apply_symm_apply,
      hbar_tmul_eq_smul (c.1.zeta x), hbar_tmul_eq_smul (c.1.zeta y),
      map_add, map_add, map_smul, map_smul, add_mul, mul_add, mul_add,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, smul_smul, hbar_one_mul_hbar_one, zero_smul, add_zero,
      map_add, map_add, map_smul, map_smul,
      tensor2_mul_symm_one_tmul, tensor2_mul_symm_one_tmul, tensor2_mul_symm_one_tmul,
      hsmul_one, hsmul_one, ← Bialgebra.comul_mul]
    rw [add_assoc, ← TensorProduct.tmul_add, add_comm (c.1.zeta (x * y)),
      c.2.isHopfTwoCocycle.bialg x y]
    simp only [TensorProduct.tmul_add]; abel
  exact LinearMap.congr_fun heq (a ⊗ₜ[TruncSeries k 1] b)

/-- Bialgebra compatibility theorems on `HopfInfDeform c` exposed for the `Bialgebra` instance. -/
theorem HopfInfDeform.counit_one_eq : hopfInfDeformCounit c 1 = 1 := by
  change hopfInfDeformCounit c ⟨(1 : TruncSeries k 1) ⊗ₜ[k] (1 : H)⟩ = 1
  rw [hopfInfDeformCounit_tmul, Bialgebra.counit_one, one_smul]

theorem HopfInfDeform.counit_mul_eq {a b : HopfInfDeform c} :
    hopfInfDeformCounit c (a * b) = hopfInfDeformCounit c a * hopfInfDeformCounit c b :=
  hopfInfDeform_counit_mul c a b

theorem HopfInfDeform.comul_one_eq : hopfInfDeformComul c 1 = 1 := by
  change hopfInfDeformComul c ⟨(1 : TruncSeries k 1) ⊗ₜ[k] (1 : H)⟩ = 1
  rw [hopfInfDeformComul_tmul, mul_one, c.2.zeta_one, TensorProduct.tmul_zero, add_zero,
    Bialgebra.comul_one, Algebra.TensorProduct.one_def, hopfInfDeformTensor2Equiv_symm_one_tmul]
  rfl

theorem HopfInfDeform.comul_mul_eq {a b : HopfInfDeform c} :
    hopfInfDeformComul c (a * b) = hopfInfDeformComul c a * hopfInfDeformComul c b :=
  hopfInfDeform_comul_mul c a b

noncomputable instance : Bialgebra (TruncSeries k 1) (HopfInfDeform c) :=
  Bialgebra.mk' (TruncSeries k 1) (HopfInfDeform c)
    (HopfInfDeform.counit_one_eq c) (HopfInfDeform.counit_mul_eq c)
    (HopfInfDeform.comul_one_eq c) (HopfInfDeform.comul_mul_eq c)

/-- Deformed antipode `S + ℏ S'` on `HopfInfDeform c`. -/
noncomputable def hopfInfDeformAntipode :
    HopfInfDeform c →ₗ[TruncSeries k 1] HopfInfDeform c :=
  (hopfInfDeformLinearEquiv c).symm.toLinearMap ∘ₗ
    ((HopfAlgebra.antipode k (A := H)).baseChange (TruncSeries k 1) +
      hbar k 1 • (antipodeDeformDeriv c.1).baseChange (TruncSeries k 1)) ∘ₗ
    (hopfInfDeformLinearEquiv c).toLinearMap

@[simp] theorem hopfInfDeformAntipode_tmul (r : TruncSeries k 1) (x : H) :
    hopfInfDeformAntipode c ⟨r ⊗ₜ[k] x⟩ =
      ⟨r ⊗ₜ[k] HopfAlgebra.antipode k x + (hbar k 1 * r) ⊗ₜ[k] antipodeDeformDeriv c.1 x⟩ := by
  apply HopfInfDeform.ext; simp [hopfInfDeformAntipode, TensorProduct.smul_tmul', smul_eq_mul]

private lemma mul_lTensor_antipode_symm_one_tmul (u : H ⊗[k] H) :
    LinearMap.mul' (TruncSeries k 1) (HopfInfDeform c)
        ((hopfInfDeformAntipode c).lTensor (HopfInfDeform c)
          ((hopfInfDeformTensor2Equiv c).symm ((1 : TruncSeries k 1) ⊗ₜ[k] u))) =
      ⟨(1 : TruncSeries k 1) ⊗ₜ[k] LinearMap.mul' k H ((HopfAlgebra.antipode k).lTensor H u) +
        hbar k 1 ⊗ₜ[k] (c.1.xi ((HopfAlgebra.antipode k).lTensor H u) +
          LinearMap.mul' k H ((antipodeDeformDeriv c.1).lTensor H u))⟩ := by
  induction u using TensorProduct.inductionOn with
  | add u₁ u₂ hu₁ hu₂ =>
    rw [TensorProduct.tmul_add, map_add, map_add, map_add, hu₁, hu₂]
    apply HopfInfDeform.ext; simp only [HopfInfDeform.add_raw, map_add, TensorProduct.tmul_add]
    abel
  | tmul a b =>
    rw [hopfInfDeformTensor2Equiv_symm_one_tmul, LinearMap.lTensor_tmul,
      hopfInfDeformAntipode_tmul, mul_one, HopfInfDeform.mk_add, TensorProduct.tmul_add, map_add,
      LinearMap.mul'_apply, LinearMap.mul'_apply, HopfInfDeform.tmul_mul_tmul,
      HopfInfDeform.tmul_mul_tmul, one_mul, mul_one, one_mul, hbar_one_mul_hbar_one,
      TensorProduct.zero_tmul, add_zero]
    apply HopfInfDeform.ext
    simp only [HopfInfDeform.add_raw, LinearMap.lTensor_tmul, LinearMap.mul'_apply,
      TensorProduct.tmul_add]; abel

private lemma mul_rTensor_antipode_symm_one_tmul (u : H ⊗[k] H) :
    LinearMap.mul' (TruncSeries k 1) (HopfInfDeform c)
        ((hopfInfDeformAntipode c).rTensor (HopfInfDeform c)
          ((hopfInfDeformTensor2Equiv c).symm ((1 : TruncSeries k 1) ⊗ₜ[k] u))) =
      ⟨(1 : TruncSeries k 1) ⊗ₜ[k] LinearMap.mul' k H ((HopfAlgebra.antipode k).rTensor H u) +
        hbar k 1 ⊗ₜ[k] (c.1.xi ((HopfAlgebra.antipode k).rTensor H u) +
          LinearMap.mul' k H ((antipodeDeformDeriv c.1).rTensor H u))⟩ := by
  induction u using TensorProduct.inductionOn with
  | add u₁ u₂ hu₁ hu₂ =>
    rw [TensorProduct.tmul_add, map_add, map_add, map_add, hu₁, hu₂]
    apply HopfInfDeform.ext; simp only [HopfInfDeform.add_raw, map_add, TensorProduct.tmul_add]
    abel
  | tmul a b =>
    rw [hopfInfDeformTensor2Equiv_symm_one_tmul, LinearMap.rTensor_tmul,
      hopfInfDeformAntipode_tmul, mul_one, HopfInfDeform.mk_add, TensorProduct.add_tmul, map_add,
      LinearMap.mul'_apply, LinearMap.mul'_apply, HopfInfDeform.tmul_mul_tmul,
      HopfInfDeform.tmul_mul_tmul, mul_one, mul_one, hbar_one_mul_hbar_one,
      TensorProduct.zero_tmul, add_zero]
    apply HopfInfDeform.ext
    simp only [HopfInfDeform.add_raw, LinearMap.rTensor_tmul, LinearMap.mul'_apply,
      TensorProduct.tmul_add]; abel

theorem HopfInfDeform.mul_antipode_rTensor_comul_eq :
    LinearMap.mul' (TruncSeries k 1) (HopfInfDeform c) ∘ₗ
      (hopfInfDeformAntipode c).rTensor (HopfInfDeform c) ∘ₗ Coalgebra.comul =
      Algebra.linearMap (TruncSeries k 1) (HopfInfDeform c) ∘ₗ Coalgebra.counit := by
  apply ext1_hopfInfDeform; intro x
  simp only [LinearMap.coe_comp, Function.comp_apply, Algebra.linearMap_apply]
  change LinearMap.mul' (TruncSeries k 1) (HopfInfDeform c)
    ((hopfInfDeformAntipode c).rTensor (HopfInfDeform c)
      (hopfInfDeformComul c ⟨(1 : TruncSeries k 1) ⊗ₜ[k] x⟩)) =
    algebraMap (TruncSeries k 1) (HopfInfDeform c)
      (hopfInfDeformCounit c ⟨(1 : TruncSeries k 1) ⊗ₜ[k] x⟩)
  rw [hopfInfDeformComul_tmul, mul_one, hbar_tmul_eq_smul (c.1.zeta x), map_add, map_add, map_add,
    map_smul, map_smul, map_smul, mul_rTensor_antipode_symm_one_tmul,
    mul_rTensor_antipode_symm_one_tmul, hopfInfDeformCounit_tmul, HopfInfDeform.algebraMap_apply]
  apply HopfInfDeform.ext
  simp only [HopfInfDeform.add_raw, HopfInfDeform.smul_raw, smul_add,
    TensorProduct.smul_tmul', smul_eq_mul, mul_one, hbar_one_mul_hbar_one,
    TensorProduct.zero_tmul, add_zero, HopfAlgebra.mul_antipode_rTensor_comul_apply]
  have hsum :
      c.1.xi ((HopfAlgebra.antipode k).rTensor H (Coalgebra.comul x)) +
        LinearMap.mul' k H ((antipodeDeformDeriv c.1).rTensor H (Coalgebra.comul x)) +
        LinearMap.mul' k H ((HopfAlgebra.antipode k).rTensor H (c.1.zeta x)) = 0 := by
    rw [← antipodeDeformDeriv_left_apply_eq_zero c.2 x]; abel
  rw [add_assoc, ← TensorProduct.tmul_add, hsum, TensorProduct.tmul_zero, add_zero,
    Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul']

theorem HopfInfDeform.mul_antipode_lTensor_comul_eq :
    LinearMap.mul' (TruncSeries k 1) (HopfInfDeform c) ∘ₗ
      (hopfInfDeformAntipode c).lTensor (HopfInfDeform c) ∘ₗ Coalgebra.comul =
      Algebra.linearMap (TruncSeries k 1) (HopfInfDeform c) ∘ₗ Coalgebra.counit := by
  apply ext1_hopfInfDeform; intro x
  simp only [LinearMap.coe_comp, Function.comp_apply, Algebra.linearMap_apply]
  change LinearMap.mul' (TruncSeries k 1) (HopfInfDeform c)
    ((hopfInfDeformAntipode c).lTensor (HopfInfDeform c)
      (hopfInfDeformComul c ⟨(1 : TruncSeries k 1) ⊗ₜ[k] x⟩)) =
    algebraMap (TruncSeries k 1) (HopfInfDeform c)
      (hopfInfDeformCounit c ⟨(1 : TruncSeries k 1) ⊗ₜ[k] x⟩)
  rw [hopfInfDeformComul_tmul, mul_one, hbar_tmul_eq_smul (c.1.zeta x), map_add, map_add, map_add,
    map_smul, map_smul, map_smul, mul_lTensor_antipode_symm_one_tmul,
    mul_lTensor_antipode_symm_one_tmul, hopfInfDeformCounit_tmul, HopfInfDeform.algebraMap_apply]
  apply HopfInfDeform.ext
  simp only [HopfInfDeform.add_raw, HopfInfDeform.smul_raw, smul_add,
    TensorProduct.smul_tmul', smul_eq_mul, mul_one, hbar_one_mul_hbar_one,
    TensorProduct.zero_tmul, add_zero, HopfAlgebra.mul_antipode_lTensor_comul_apply]
  have hsum :
      c.1.xi ((HopfAlgebra.antipode k).lTensor H (Coalgebra.comul x)) +
        LinearMap.mul' k H ((antipodeDeformDeriv c.1).lTensor H (Coalgebra.comul x)) +
        LinearMap.mul' k H ((HopfAlgebra.antipode k).lTensor H (c.1.zeta x)) = 0 := by
    rw [← antipodeDeformDeriv_right_apply_eq_zero c.1 x]; abel
  rw [add_assoc, ← TensorProduct.tmul_add, hsum, TensorProduct.tmul_zero, add_zero,
    Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul']

noncomputable instance : HopfAlgebra (TruncSeries k 1) (HopfInfDeform c) where
  antipode := hopfInfDeformAntipode c
  mul_antipode_rTensor_comul := HopfInfDeform.mul_antipode_rTensor_comul_eq c
  mul_antipode_lTensor_comul := HopfInfDeform.mul_antipode_lTensor_comul_eq c

end CarrierInstances

end InfinitesimalHopfDeformation

section PsiHopfAndCocycle

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]

/-- Additivity of the degree-1 antipode deformation `antipodeDeformDeriv` in the 2-cochain. -/
@[simp]
theorem antipodeDeformDeriv_add (c d : HopfTwoCochain k H) :
    antipodeDeformDeriv (c + d) = antipodeDeformDeriv c + antipodeDeformDeriv d := by
  refine (eq_antipodeDeformDeriv_of_right (c := c + d) ?_).symm
  have hsum := congr_arg₂ (· + ·)
    (antipodeDeformDeriv_right_eq_zero c) (antipodeDeformDeriv_right_eq_zero d)
  simp only [HopfTwoCochain.add_xi, HopfTwoCochain.add_zeta, LinearMap.lTensor_add,
    LinearMap.add_comp, LinearMap.comp_add, add_zero] at hsum ⊢
  rw [← hsum]
  abel

/-- Scalar-multiplication linearity of `antipodeDeformDeriv` in the 2-cochain. -/
@[simp]
theorem antipodeDeformDeriv_smul (r : k) (c : HopfTwoCochain k H) :
    antipodeDeformDeriv (r • c) = r • antipodeDeformDeriv c := by
  refine (eq_antipodeDeformDeriv_of_right (c := r • c) ?_).symm
  have hsmul := congr_arg (r • ·) (antipodeDeformDeriv_right_eq_zero c)
  simp only [HopfTwoCochain.smul_xi, HopfTwoCochain.smul_zeta, LinearMap.lTensor_smul,
    LinearMap.smul_comp, LinearMap.comp_smul, smul_add, smul_zero] at hsmul ⊢
  exact hsmul

variable (k H) in
/-- `antipodeDeformDeriv` packaged as a `k`-linear map on `HopfTwoCochain k H`. -/
def antipodeDeformDerivLinear :
    HopfTwoCochain k H →ₗ[k] (H →ₗ[k] H) where
  toFun := antipodeDeformDeriv
  map_add' := antipodeDeformDeriv_add
  map_smul' := antipodeDeformDeriv_smul

/-- Right-factor trilinear contraction `(B, Γ) ↦ (x ⊗ y ↦ (1 ⊗ lift (B x)) (Γ y))`. -/
def hopfRightContract :
    (H →ₗ[k] H →ₗ[k] H →ₗ[k] H) →ₗ[k]
      (H →ₗ[k] H ⊗[k] (H ⊗[k] H)) →ₗ[k] C2YB k H where
  toFun B :=
    { toFun := fun Γ ↦
        TensorProduct.lift
          { toFun := fun x ↦ (TensorProduct.lift (B x)).lTensor H ∘ₗ Γ
            map_add' := fun x₁ x₂ ↦ by
              have hlift : TensorProduct.lift (B (x₁ + x₂)) =
                  TensorProduct.lift (B x₁) + TensorProduct.lift (B x₂) := by ext u v; simp
              rw [hlift, LinearMap.lTensor_add, LinearMap.add_comp]
            map_smul' := fun r x ↦ by
              have hlift : TensorProduct.lift (B (r • x)) = r • TensorProduct.lift (B x) := by
                ext u v; simp
              rw [hlift, LinearMap.lTensor_smul, LinearMap.smul_comp, RingHom.id_apply] }
      map_add' := fun _ _ ↦ by apply ext2; intro x y; simp
      map_smul' := fun _ _ ↦ by apply ext2; intro x y; simp }
  map_add' B₁ B₂ := by
    ext Γ : 1; apply ext2; intro x y
    have hlift : TensorProduct.lift (B₁ x + B₂ x) =
        TensorProduct.lift (B₁ x) + TensorProduct.lift (B₂ x) := by ext u v; simp
    change ((TensorProduct.lift (B₁ x + B₂ x)).lTensor H) (Γ y) =
      ((TensorProduct.lift (B₁ x)).lTensor H) (Γ y) +
        ((TensorProduct.lift (B₂ x)).lTensor H) (Γ y)
    rw [hlift, LinearMap.lTensor_add, LinearMap.add_apply]
  map_smul' r B := by
    ext Γ : 1; apply ext2; intro x y
    have hlift : TensorProduct.lift (r • B x) = r • TensorProduct.lift (B x) := by ext u v; simp
    change ((TensorProduct.lift (r • B x)).lTensor H) (Γ y) =
      r • ((TensorProduct.lift (B x)).lTensor H) (Γ y)
    rw [hlift, LinearMap.lTensor_smul, LinearMap.smul_apply]

@[simp]
theorem hopfRightContract_tmul (B : H →ₗ[k] H →ₗ[k] H →ₗ[k] H)
    (Γ : H →ₗ[k] H ⊗[k] (H ⊗[k] H)) (x y : H) :
    hopfRightContract B Γ (x ⊗ₜ[k] y) = ((TensorProduct.lift (B x)).lTensor H) (Γ y) :=
  rfl

/-- Trilinear family `x u v ↦ S u * ξ(x ⊗ v)` depending `k`-linearly on `ξ`. -/
def hopfTrilinXiRight : C2H k H →ₗ[k] H →ₗ[k] H →ₗ[k] H →ₗ[k] H where
  toFun ξ :=
    { toFun := fun x ↦
        LinearMap.mk₂ k (fun u v ↦ HopfAlgebra.antipode k u * ξ (x ⊗ₜ[k] v))
          (fun _ _ _ ↦ by simp [map_add, add_mul]) (fun _ _ _ ↦ by simp [map_smul])
          (fun _ _ _ ↦ by simp [TensorProduct.tmul_add, mul_add])
          (fun _ _ _ ↦ by simp [TensorProduct.tmul_smul])
      map_add' := fun _ _ ↦ by ext u v; simp [TensorProduct.add_tmul, mul_add]
      map_smul' := fun _ _ ↦ by ext u v; simp [TensorProduct.smul_tmul] }
  map_add' _ _ := by ext x u v; simp [mul_add]
  map_smul' _ _ := by ext x u v; simp

/-- Trilinear family `x u v ↦ ξ(S u ⊗ (x * v))` depending `k`-linearly on `ξ`. -/
def hopfTrilinXiLeft : C2H k H →ₗ[k] H →ₗ[k] H →ₗ[k] H →ₗ[k] H where
  toFun ξ :=
    { toFun := fun x ↦
        LinearMap.mk₂ k (fun u v ↦ ξ (HopfAlgebra.antipode k u ⊗ₜ[k] (x * v)))
          (fun _ _ _ ↦ by simp [map_add, TensorProduct.add_tmul])
          (fun _ _ _ ↦ by simp [map_smul, TensorProduct.smul_tmul])
          (fun _ _ _ ↦ by simp [mul_add, TensorProduct.tmul_add])
          (fun _ _ _ ↦ by simp [TensorProduct.tmul_smul])
      map_add' := fun _ _ ↦ by ext u v; simp [add_mul, TensorProduct.tmul_add]
      map_smul' := fun _ _ ↦ by ext u v; simp [TensorProduct.tmul_smul] }
  map_add' _ _ := by ext x u v; simp
  map_smul' _ _ := by ext x u v; simp

/-- Trilinear family `x u v ↦ T u * x * v` depending `k`-linearly on `T : H →ₗ[k] H`. -/
def hopfTrilinAntipode : (H →ₗ[k] H) →ₗ[k] H →ₗ[k] H →ₗ[k] H →ₗ[k] H where
  toFun T :=
    { toFun := fun x ↦
        LinearMap.mk₂ k (fun u v ↦ T u * x * v)
          (fun _ _ _ ↦ by simp [map_add, add_mul]) (fun _ _ _ ↦ by simp [map_smul])
          (fun _ _ _ ↦ by simp [mul_add]) (fun _ _ _ ↦ by simp)
      map_add' := fun _ _ ↦ by ext u v; simp [mul_add, add_mul]
      map_smul' := fun _ _ ↦ by ext u v; simp }
  map_add' _ _ := by ext x u v; simp [add_mul]
  map_smul' _ _ := by ext x u v; simp

variable (k H) in
/-- `k`-linear map `HopfTwoCochain k H →ₗ[k] C2YB k H` sending a Hopf 2-cochain `c = (ξ, ζ)` to
the five-term Yang–Baxter 2-cochain `Ψ_ζ(ξ)` of Section 5 (TeX lines 1171–1174). -/
def psiHopfLinear :
    HopfTwoCochain k H →ₗ[k] C2YB k H :=
  let Δ₂ : H →ₗ[k] H ⊗[k] (H ⊗[k] H) :=
    (Coalgebra.comul (R := k)).lTensor H ∘ₗ Coalgebra.comul
  let projXi : HopfTwoCochain k H →ₗ[k] C2H k H :=
    { toFun := HopfTwoCochain.xi, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let zetaTerm1 : HopfTwoCochain k H →ₗ[k] (H →ₗ[k] H ⊗[k] (H ⊗[k] H)) :=
    { toFun := fun c ↦ (Coalgebra.comul (R := k)).lTensor H ∘ₗ c.zeta
      map_add' := fun _ _ ↦ by simp [LinearMap.comp_add]
      map_smul' := fun _ _ ↦ by simp [LinearMap.comp_smul] }
  let zetaTerm2 : HopfTwoCochain k H →ₗ[k] (H →ₗ[k] H ⊗[k] (H ⊗[k] H)) :=
    { toFun := fun c ↦ c.zeta.lTensor H ∘ₗ Coalgebra.comul
      map_add' := fun _ _ ↦ by simp [LinearMap.lTensor_add, LinearMap.add_comp]
      map_smul' := fun _ _ ↦ by simp [LinearMap.lTensor_smul, LinearMap.smul_comp] }
  (hopfRightContract.flip Δ₂) ∘ₗ hopfTrilinXiRight ∘ₗ projXi +
  (hopfRightContract.flip Δ₂) ∘ₗ hopfTrilinXiLeft ∘ₗ projXi +
  hopfRightContract (hopfTrilinAntipode (HopfAlgebra.antipode k)) ∘ₗ zetaTerm1 +
  hopfRightContract (hopfTrilinAntipode (HopfAlgebra.antipode k)) ∘ₗ zetaTerm2 +
  (hopfRightContract.flip Δ₂) ∘ₗ hopfTrilinAntipode ∘ₗ antipodeDeformDerivLinear k H

/-- The Yang–Baxter 2-cochain `Ψ_ζ(ξ) : H ⊗[k] H →ₗ[k] H ⊗[k] H` associated with a Hopf
2-cochain `c = (ξ, ζ)` (Section 5, TeX lines 1171–1174). -/
abbrev psiHopf (c : HopfTwoCochain k H) : C2YB k H :=
  psiHopfLinear k H c

/-- Explicit five-term formula for `psiHopf c (x ⊗ₜ[k] y)` matching TeX lines 1172–1173. -/
theorem psiHopf_tmul (c : HopfTwoCochain k H) (x y : H) :
    psiHopf c (x ⊗ₜ[k] y) =
      ((TensorProduct.lift (hopfTrilinXiRight c.xi x)).lTensor H)
        ((Coalgebra.comul (R := k)).lTensor H (Coalgebra.comul y)) +
      ((TensorProduct.lift (hopfTrilinXiLeft c.xi x)).lTensor H)
        ((Coalgebra.comul (R := k)).lTensor H (Coalgebra.comul y)) +
      ((TensorProduct.lift (hopfTrilinAntipode (HopfAlgebra.antipode k) x)).lTensor H)
        ((Coalgebra.comul (R := k)).lTensor H (c.zeta y)) +
      ((TensorProduct.lift (hopfTrilinAntipode (HopfAlgebra.antipode k) x)).lTensor H)
        (c.zeta.lTensor H (Coalgebra.comul y)) +
      ((TensorProduct.lift (hopfTrilinAntipode (antipodeDeformDeriv c) x)).lTensor H)
        ((Coalgebra.comul (R := k)).lTensor H (Coalgebra.comul y)) := by
  simp only [psiHopf, psiHopfLinear, LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.flip_apply, hopfRightContract_tmul, antipodeDeformDerivLinear, LinearMap.coe_mk,
    AddHom.coe_mk]

private lemma hopfInfDeformTensor3RightEquiv_symm_one_tmul (c : normalizedHopfTwoCocycles k H)
    (y₁ u v : H) :
    (hopfInfDeformTensor3RightEquiv c).symm
        ((1 : TruncSeries k 1) ⊗ₜ[k] (y₁ ⊗ₜ[k] (u ⊗ₜ[k] v))) =
      ⟨(1 : TruncSeries k 1) ⊗ₜ[k] y₁⟩ ⊗ₜ[TruncSeries k 1]
        (⟨(1 : TruncSeries k 1) ⊗ₜ[k] u⟩ ⊗ₜ[TruncSeries k 1]
          ⟨(1 : TruncSeries k 1) ⊗ₜ[k] v⟩) := by
  apply (hopfInfDeformTensor3RightEquiv c).injective
  simp

private lemma lift_adjoint_hopfInfDeform_symm_one_tmul (c : normalizedHopfTwoCocycles k H)
    (x : H) (w : H ⊗[k] (H ⊗[k] H)) :
    hopfInfDeformTensor2Equiv c
        (((TensorProduct.lift
          (LinearMap.mk₂ (TruncSeries k 1)
            (fun u v : HopfInfDeform c ↦
              HopfAlgebra.antipode (TruncSeries k 1) u *
                ⟨(1 : TruncSeries k 1) ⊗ₜ[k] x⟩ * v)
            (fun _ _ _ ↦ by simp [map_add, add_mul])
            (fun _ _ _ ↦ by simp [map_smul])
            (fun _ _ _ ↦ by simp [mul_add])
            (fun _ _ _ ↦ by simp))).lTensor (HopfInfDeform c))
          ((hopfInfDeformTensor3RightEquiv c).symm ((1 : TruncSeries k 1) ⊗ₜ[k] w))) =
      (1 : TruncSeries k 1) ⊗ₜ[k]
        ((TensorProduct.lift (hopfTrilinAntipode (HopfAlgebra.antipode k) x)).lTensor H w) +
      hbar k 1 ⊗ₜ[k]
        (((TensorProduct.lift (hopfTrilinXiRight c.1.xi x)).lTensor H +
          (TensorProduct.lift (hopfTrilinXiLeft c.1.xi x)).lTensor H +
          (TensorProduct.lift (hopfTrilinAntipode (antipodeDeformDeriv c.1) x)).lTensor H) w) := by
  induction w using TensorProduct.inductionOn with
  | add w₁ w₂ hw₁ hw₂ =>
    simp only [TensorProduct.tmul_add, map_add, LinearMap.add_apply, hw₁, hw₂]; abel
  | tmul y₁ y₂₃ =>
    induction y₂₃ using TensorProduct.inductionOn with
    | add z₁ z₂ hz₁ hz₂ =>
      simp only [TensorProduct.tmul_add, map_add, LinearMap.add_apply, hz₁, hz₂]; abel
    | tmul u v =>
      rw [hopfInfDeformTensor3RightEquiv_symm_one_tmul, LinearMap.lTensor_tmul,
        TensorProduct.lift.tmul, LinearMap.mk₂_apply]
      change hopfInfDeformTensor2Equiv c
        (⟨(1 : TruncSeries k 1) ⊗ₜ[k] y₁⟩ ⊗ₜ[TruncSeries k 1]
          (hopfInfDeformAntipode c ⟨(1 : TruncSeries k 1) ⊗ₜ[k] u⟩ *
            ⟨(1 : TruncSeries k 1) ⊗ₜ[k] x⟩ * ⟨(1 : TruncSeries k 1) ⊗ₜ[k] v⟩)) = _
      rw [hopfInfDeformAntipode_tmul, mul_one, HopfInfDeform.mk_add, add_mul,
        HopfInfDeform.tmul_mul_tmul, HopfInfDeform.tmul_mul_tmul, mul_one, mul_one,
        hbar_one_mul_hbar_one, TensorProduct.zero_tmul, add_zero, HopfInfDeform.mk_add,
        add_mul, add_mul, HopfInfDeform.tmul_mul_tmul, HopfInfDeform.tmul_mul_tmul,
        HopfInfDeform.tmul_mul_tmul]
      simp only [mul_one, one_mul, hbar_one_mul_hbar_one, TensorProduct.zero_tmul, add_zero,
        HopfInfDeform.mk_add, TensorProduct.tmul_add, map_add, hopfInfDeformTensor2Equiv_tmul,
        LinearMap.add_apply, LinearMap.lTensor_tmul, TensorProduct.lift.tmul,
        hopfTrilinAntipode, hopfTrilinXiRight, hopfTrilinXiLeft, LinearMap.coe_mk,
        AddHom.coe_mk, LinearMap.mk₂_apply]
      have halg := c.2.isHopfTwoCocycle.alg (HopfAlgebra.antipode k u) x v
      simp only [add_assoc, ← TensorProduct.tmul_add]
      refine congr_arg _ (congr_arg (fun z : H ⊗[k] H ↦ hbar k 1 ⊗ₜ[k] z)
        (congr_arg (fun z : H ↦ y₁ ⊗ₜ[k] z) ?_))
      calc _ = (c.1.xi (HopfAlgebra.antipode k u ⊗ₜ[k] x) * v +
            c.1.xi ((HopfAlgebra.antipode k u * x) ⊗ₜ[k] v)) +
            antipodeDeformDeriv c.1 u * x * v := by abel
        _ = _ := by rw [halg]; abel

/-- Identification `R_{\tilde H} = R_H + ℏ Ψ_ζ(ξ)` of the adjoint Yang–Baxter operator on the
infinitesimal Hopf algebra deformation `HopfInfDeform c` (TeX lines 1186–1190). -/
theorem hopfAdjointYB_hopfInfDeform (c : normalizedHopfTwoCocycles k H) :
    (TensorProduct.congr (hopfInfDeformLinearEquiv c) (hopfInfDeformLinearEquiv c)).toLinearMap ∘ₗ
        hopfAdjointYB (TruncSeries k 1) (HopfInfDeform c) ∘ₗ
        (TensorProduct.congr (hopfInfDeformLinearEquiv c)
          (hopfInfDeformLinearEquiv c)).symm.toLinearMap =
      infDeformYB (hopfAdjointYB k H) (psiHopf c.1) := by
  let d2 := TensorProduct.AlgebraTensorModule.distribBaseChange k (TruncSeries k 1) H H
  apply ext2_deformMod; intro x y; apply d2.symm.injective
  have hd2 : ∀ z : T2 (TruncSeries k 1) (HopfInfDeform c),
      d2.symm ((TensorProduct.congr (hopfInfDeformLinearEquiv c) (hopfInfDeformLinearEquiv c)) z) =
        hopfInfDeformTensor2Equiv c z := fun _ ↦ rfl
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    TensorProduct.congr_symm, TensorProduct.congr_tmul, hopfInfDeformLinearEquiv_symm_apply, hd2]
  have hYB_add : infDeformYB (hopfAdjointYB k H) (psiHopf c.1) =
      baseChangeTensorEnd (hopfAdjointYB k H) + hbar k 1 • baseChangeTensorEnd (psiHopf c.1) := rfl
  have hrhs : d2.symm (infDeformYB (hopfAdjointYB k H) (psiHopf c.1)
      (((1 : TruncSeries k 1) ⊗ₜ[k] x) ⊗ₜ[TruncSeries k 1] ((1 : TruncSeries k 1) ⊗ₜ[k] y))) =
      (1 : TruncSeries k 1) ⊗ₜ[k] hopfAdjointYB k H (x ⊗ₜ[k] y) +
        hbar k 1 ⊗ₜ[k] psiHopf c.1 (x ⊗ₜ[k] y) := by
    simp [hYB_add, d2, TensorProduct.smul_tmul', smul_eq_mul]
  let L := (TensorProduct.lift (LinearMap.mk₂ (TruncSeries k 1)
    (fun u v : HopfInfDeform c ↦
      HopfAlgebra.antipode (TruncSeries k 1) u * ⟨(1 : TruncSeries k 1) ⊗ₜ[k] x⟩ * v)
    (fun _ _ _ ↦ by simp [map_add, add_mul]) (fun _ _ _ ↦ by simp [map_smul])
    (fun _ _ _ ↦ by simp [mul_add]) (fun _ _ _ ↦ by simp))).lTensor (HopfInfDeform c)
  rw [hrhs, hopfAdjointYB_tmul (TruncSeries k 1) (HopfInfDeform c)]
  change hopfInfDeformTensor2Equiv c
    (L ((hopfInfDeformComul c).lTensor (HopfInfDeform c)
      (hopfInfDeformComul c ⟨(1 : TruncSeries k 1) ⊗ₜ[k] y⟩))) = _
  have hbar_rw : ∀ v : H ⊗[k] H,
      hbar k 1 ⊗ₜ[k] v = hbar k 1 • ((1 : TruncSeries k 1) ⊗ₜ[k] v) := fun v ↦ by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hstep3 : (hopfInfDeformComul c).lTensor (HopfInfDeform c)
        (hopfInfDeformComul c ⟨(1 : TruncSeries k 1) ⊗ₜ[k] y⟩) =
      (hopfInfDeformTensor3RightEquiv c).symm
        ((1 : TruncSeries k 1) ⊗ₜ[k] ((Coalgebra.comul (R := k)).lTensor H (Coalgebra.comul y))) +
      hbar k 1 • (hopfInfDeformTensor3RightEquiv c).symm
        ((1 : TruncSeries k 1) ⊗ₜ[k]
          (c.1.zeta.lTensor H (Coalgebra.comul y) +
            (Coalgebra.comul (R := k)).lTensor H (c.1.zeta y))) := by
    apply (hopfInfDeformTensor3RightEquiv c).injective
    rw [hopfInfDeformComul_tmul, mul_one, hbar_rw (c.1.zeta y), map_add, map_smul,
      map_add, map_smul, map_add, map_smul, lTensor_comul_symm_one_tmul,
      lTensor_comul_symm_one_tmul, map_add, map_smul, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]
    simp only [smul_add, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
      hbar_one_mul_hbar_one, TensorProduct.zero_tmul, add_zero, TensorProduct.tmul_add]
    abel
  have hYB0 : hopfAdjointYB k H (x ⊗ₜ[k] y) =
      ((TensorProduct.lift (hopfTrilinAntipode (HopfAlgebra.antipode k) x)).lTensor H)
        ((Coalgebra.comul (R := k)).lTensor H (Coalgebra.comul y)) := rfl
  rw [hstep3, map_add, map_smul, map_add, map_smul]
  dsimp only [L]
  rw [lift_adjoint_hopfInfDeform_symm_one_tmul, lift_adjoint_hopfInfDeform_symm_one_tmul, hYB0]
  simp only [smul_add, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
    hbar_one_mul_hbar_one, TensorProduct.zero_tmul, add_zero, map_add, LinearMap.add_apply,
    psiHopf_tmul, TensorProduct.tmul_add]
  abel

section ConjEquivHelpers

variable {R₀ U V : Type*} [CommRing R₀] [AddCommGroup U] [Module R₀ U]
  [AddCommGroup V] [Module R₀ V] (e : U ≃ₗ[R₀] V)

private lemma leg12_conj (Φ : T2 R₀ U →ₗ[R₀] T2 R₀ U) :
    leg12 ((TensorProduct.congr e e).toLinearMap ∘ₗ Φ ∘ₗ
        (TensorProduct.congr e e).symm.toLinearMap) =
      (TensorProduct.congr (TensorProduct.congr e e) e).toLinearMap ∘ₗ leg12 Φ ∘ₗ
        (TensorProduct.congr (TensorProduct.congr e e) e).symm.toLinearMap := by
  apply ext3; intro x y z; simp [leg12_tmul]

private lemma leg23_conj (Φ : T2 R₀ U →ₗ[R₀] T2 R₀ U) :
    leg23 ((TensorProduct.congr e e).toLinearMap ∘ₗ Φ ∘ₗ
        (TensorProduct.congr e e).symm.toLinearMap) =
      (TensorProduct.congr (TensorProduct.congr e e) e).toLinearMap ∘ₗ leg23 Φ ∘ₗ
        (TensorProduct.congr (TensorProduct.congr e e) e).symm.toLinearMap := by
  apply ext3; intro x y z
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    TensorProduct.congr_symm, TensorProduct.congr_tmul, leg23_tmul]
  induction Φ (e.symm y ⊗ₜ[R₀] e.symm z) using TensorProduct.inductionOn with
  | add a b ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb]
  | tmul a b => simp

private lemma mul12_conj (M : T2 R₀ U →ₗ[R₀] U) :
    mul12 (e.toLinearMap ∘ₗ M ∘ₗ (TensorProduct.congr e e).symm.toLinearMap) =
      (TensorProduct.congr e e).toLinearMap ∘ₗ mul12 M ∘ₗ
        (TensorProduct.congr (TensorProduct.congr e e) e).symm.toLinearMap := by
  apply ext3; intro x y z; simp [mul12_tmul]

private lemma mul23_conj (M : T2 R₀ U →ₗ[R₀] U) :
    mul23 (e.toLinearMap ∘ₗ M ∘ₗ (TensorProduct.congr e e).symm.toLinearMap) =
      (TensorProduct.congr e e).toLinearMap ∘ₗ mul23 M ∘ₗ
        (TensorProduct.congr (TensorProduct.congr e e) e).symm.toLinearMap := by
  apply ext3; intro x y z; simp [mul23_tmul]

private lemma isYangBaxter_conj_linearEquiv {Φ : T2 R₀ U →ₗ[R₀] T2 R₀ U} (hΦ : IsYangBaxter Φ) :
    IsYangBaxter ((TensorProduct.congr e e).toLinearMap ∘ₗ Φ ∘ₗ
      (TensorProduct.congr e e).symm.toLinearMap) := by
  rw [isYangBaxter_iff] at hΦ ⊢; rw [leg12_conj e Φ, leg23_conj e Φ]
  refine LinearMap.ext fun z ↦ ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]
  exact congr_arg (TensorProduct.congr (TensorProduct.congr e e) e)
    (LinearMap.congr_fun hΦ ((TensorProduct.congr (TensorProduct.congr e e) e).symm z))

private lemma isYICond_conj_linearEquiv {M : T2 R₀ U →ₗ[R₀] U} {Φ : T2 R₀ U →ₗ[R₀] T2 R₀ U}
    (hYI : IsYICond M Φ) :
    IsYICond (e.toLinearMap ∘ₗ M ∘ₗ (TensorProduct.congr e e).symm.toLinearMap)
      ((TensorProduct.congr e e).toLinearMap ∘ₗ Φ ∘ₗ
        (TensorProduct.congr e e).symm.toLinearMap) := by
  rw [isYICond_iff] at hYI ⊢; rw [mul12_conj e M, leg23_conj e Φ, leg12_conj e Φ, mul23_conj e M]
  refine LinearMap.ext fun z ↦ ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]
  exact congr_arg (TensorProduct.congr e e)
    (LinearMap.congr_fun hYI ((TensorProduct.congr (TensorProduct.congr e e) e).symm z))

private lemma isIYCond_conj_linearEquiv {M : T2 R₀ U →ₗ[R₀] U} {Φ : T2 R₀ U →ₗ[R₀] T2 R₀ U}
    (hIY : IsIYCond M Φ) :
    IsIYCond (e.toLinearMap ∘ₗ M ∘ₗ (TensorProduct.congr e e).symm.toLinearMap)
      ((TensorProduct.congr e e).toLinearMap ∘ₗ Φ ∘ₗ
        (TensorProduct.congr e e).symm.toLinearMap) := by
  rw [isIYCond_iff] at hIY ⊢; rw [mul23_conj e M, leg12_conj e Φ, leg23_conj e Φ, mul12_conj e M]
  refine LinearMap.ext fun z ↦ ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]
  exact congr_arg (TensorProduct.congr e e)
    (LinearMap.congr_fun hIY ((TensorProduct.congr (TensorProduct.congr e e) e).symm z))

end ConjEquivHelpers

variable (k H) in
/-- Cochain map `HopfTwoCochain k H →ₗ[k] YBHTwoCochain k H` sending `(ξ, ζ) ↦ (Ψ_ζ(ξ), ξ)`. -/
def hopfToYBHCochain :
    HopfTwoCochain k H →ₗ[k] YBHTwoCochain k H where
  toFun c := ⟨psiHopf c, c.xi⟩
  map_add' c₁ c₂ := YBHTwoCochain.ext (map_add (psiHopfLinear k H) c₁ c₂) rfl
  map_smul' r c := YBHTwoCochain.ext (map_smul (psiHopfLinear k H) r c) rfl

@[simp] theorem hopfToYBHCochain_yb (c : HopfTwoCochain k H) :
    (hopfToYBHCochain k H c).yb = psiHopf c := rfl
@[simp] theorem hopfToYBHCochain_mul (c : HopfTwoCochain k H) :
    (hopfToYBHCochain k H c).mul = c.xi := rfl

/-- For every normalized Hopf algebra 2-cocycle `c = (ξ, ζ)`, the pair `(Ψ_ζ(ξ), ξ)` is a
Yang–Baxter Hochschild 2-cocycle of `(H, μ, R_H)` (Theorem 5.1, first half of proof,
TeX lines 1181–1198). -/
theorem isYBHTwoCocycle_psiHopf {c : HopfTwoCochain k H} (hc : IsNormalizedHopfTwoCocycle c) :
    IsYBHTwoCocycle (LinearMap.mul' k H) (hopfAdjointYB k H) ⟨psiHopf c, c.xi⟩ := by
  let c' : normalizedHopfTwoCocycles k H := ⟨c, hc⟩
  let e := hopfInfDeformLinearEquiv c'
  have hmul_conj : e.toLinearMap ∘ₗ LinearMap.mul' (TruncSeries k 1) (HopfInfDeform c') ∘ₗ
        (TensorProduct.congr e e).symm.toLinearMap = infDeformMul (LinearMap.mul' k H) c.xi := by
    refine LinearMap.ext fun z ↦ ?_
    rw [HopfInfDeform.mul'_eq c']
    simp only [e, c', LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply]
  have hyb_conj := hopfAdjointYB_hopfInfDeform c'
  have hYB : IsYangBaxter (infDeformYB (hopfAdjointYB k H) (psiHopf c)) := by
    rw [← hyb_conj]
    exact isYangBaxter_conj_linearEquiv e
      (isYangBaxter_hopfAdjointYB (TruncSeries k 1) (HopfInfDeform c'))
  have hYI : IsYICond (infDeformMul (LinearMap.mul' k H) c.xi)
      (infDeformYB (hopfAdjointYB k H) (psiHopf c)) := by
    rw [← hmul_conj, ← hyb_conj]
    exact isYICond_conj_linearEquiv e
      (isYICond_hopfAdjointYB (TruncSeries k 1) (HopfInfDeform c'))
  have hIY : IsIYCond (infDeformMul (LinearMap.mul' k H) c.xi)
      (infDeformYB (hopfAdjointYB k H) (psiHopf c)) := by
    rw [← hmul_conj, ← hyb_conj]
    exact isIYCond_conj_linearEquiv e
      (isIYCond_hopfAdjointYB (TruncSeries k 1) (HopfInfDeform c'))
  rw [isYBHTwoCocycle_iff_components]
  exact ⟨(isYangBaxter_infDeform_iff (isYangBaxter_hopfAdjointYB k H) _).mp hYB,
    (isYICond_infDeform_iff (isYICond_hopfAdjointYB k H) _ _).mp hYI,
    (isIYCond_infDeform_iff (isIYCond_hopfAdjointYB k H) _ _).mp hIY,
    hc.isHopfTwoCocycle.d2H_xi_eq_zero⟩

end PsiHopfAndCocycle

section Theorem5_1

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]

/-- Any `R₀`-linear map between Hopf algebras that preserves multiplication, comultiplication,
and the antipode intertwines their left-adjoint Yang–Baxter operators `hopfAdjointYB`. -/
theorem hopfAdjointYB_intertwine {R₀ H₁ H₂ : Type*} [CommRing R₀]
    [Ring H₁] [HopfAlgebra R₀ H₁] [Ring H₂] [HopfAlgebra R₀ H₂]
    (g : H₁ →ₗ[R₀] H₂)
    (hmul : ∀ a b : H₁, g (a * b) = g a * g b)
    (hcomul : Coalgebra.comul (R := R₀) ∘ₗ g = TensorProduct.map g g ∘ₗ Coalgebra.comul)
    (hantipode : HopfAlgebra.antipode R₀ ∘ₗ g = g ∘ₗ HopfAlgebra.antipode R₀) :
    TensorProduct.map g g ∘ₗ hopfAdjointYB R₀ H₁ =
      hopfAdjointYB R₀ H₂ ∘ₗ TensorProduct.map g g := by
  have hcomul2 : ∀ u : H₁ ⊗[R₀] H₁,
      (Coalgebra.comul (R := R₀)).lTensor H₂ (TensorProduct.map g g u) =
        TensorProduct.map g (TensorProduct.map g g)
          ((Coalgebra.comul (R := R₀)).lTensor H₁ u) := by
    intro u
    induction u using TensorProduct.inductionOn with
    | add u₁ u₂ hu₁ hu₂ => simp only [map_add, hu₁, hu₂]
    | tmul a b =>
      simp only [TensorProduct.map_tmul, LinearMap.lTensor_tmul]
      rw [← LinearMap.comp_apply (Coalgebra.comul (R := R₀)) g b, hcomul, LinearMap.comp_apply]
  have hlift : ∀ (x : H₁) (w : H₁ ⊗[R₀] (H₁ ⊗[R₀] H₁)),
      TensorProduct.map g g
          (((TensorProduct.lift
            (LinearMap.mk₂ R₀ (fun u v ↦ HopfAlgebra.antipode R₀ u * x * v)
              (fun _ _ _ ↦ by simp [map_add, add_mul]) (fun _ _ _ ↦ by simp [map_smul])
              (fun _ _ _ ↦ by simp [mul_add]) (fun _ _ _ ↦ by simp))).lTensor H₁) w) =
        ((TensorProduct.lift
          (LinearMap.mk₂ R₀ (fun u v ↦ HopfAlgebra.antipode R₀ u * g x * v)
            (fun _ _ _ ↦ by simp [map_add, add_mul]) (fun _ _ _ ↦ by simp [map_smul])
            (fun _ _ _ ↦ by simp [mul_add]) (fun _ _ _ ↦ by simp))).lTensor H₂)
          (TensorProduct.map g (TensorProduct.map g g) w) := by
    intro x w
    induction w using TensorProduct.inductionOn with
    | add w₁ w₂ hw₁ hw₂ => simp only [map_add, hw₁, hw₂]
    | tmul y₁ y₂₃ =>
      induction y₂₃ using TensorProduct.inductionOn with
      | add z₁ z₂ hz₁ hz₂ => simp only [TensorProduct.tmul_add, map_add, hz₁, hz₂]
      | tmul u v =>
        simp only [LinearMap.lTensor_tmul, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
          TensorProduct.map_tmul]
        rw [hmul, hmul]
        have hS := LinearMap.congr_fun hantipode u
        simp only [LinearMap.coe_comp, Function.comp_apply] at hS
        rw [hS]
  apply ext2; intro x y
  simp only [LinearMap.coe_comp, Function.comp_apply, TensorProduct.map_tmul, hopfAdjointYB_tmul]
  have hy := LinearMap.congr_fun hcomul y
  simp only [LinearMap.coe_comp, Function.comp_apply] at hy
  rw [hy, hcomul2, hlift]

/-- For a normalized Hopf 1-coboundary `δ¹_Hf(f)`, the Yang–Baxter cochain `Ψ_ζ(ξ)` equals the
Yang–Baxter 1-coboundary `δ¹_YB(-f)` (TeX lines 1224–1235). -/
theorem psiHopf_hopfCoboundary1 (f : H →ₗ[k] H)
    (hc : IsNormalizedHopfTwoCocycle (hopfCoboundary1 k H f)) :
    psiHopf (hopfCoboundary1 k H f) = d1YB (hopfAdjointYB k H) (-f) := by
  let c₁ : normalizedHopfTwoCocycles k H := ⟨hopfCoboundary1 k H f, hc⟩
  let c₀ : normalizedHopfTwoCocycles k H := 0
  let G : DeformMod k H 1 →ₗ[TruncSeries k 1] DeformMod k H 1 :=
    LinearMap.id - hbar k 1 • f.baseChange (TruncSeries k 1)
  let g : HopfInfDeform c₁ →ₗ[TruncSeries k 1] HopfInfDeform c₀ :=
    (hopfInfDeformLinearEquiv c₀).symm.toLinearMap ∘ₗ G ∘ₗ
      (hopfInfDeformLinearEquiv c₁).toLinearMap
  have hg_one : ∀ x : H, g ⟨(1 : TruncSeries k 1) ⊗ₜ[k] x⟩ =
      ⟨(1 : TruncSeries k 1) ⊗ₜ[k] x - hbar k 1 ⊗ₜ[k] f x⟩ := fun x ↦ by
    apply HopfInfDeform.ext; simp [g, G, TensorProduct.smul_tmul', smul_eq_mul]
  have hg_hbar : ∀ x : H, g ⟨hbar k 1 ⊗ₜ[k] x⟩ = ⟨hbar k 1 ⊗ₜ[k] x⟩ := fun x ↦ by
    apply HopfInfDeform.ext; simp [g, G, TensorProduct.smul_tmul', smul_eq_mul]
  have hmul : ∀ a b : HopfInfDeform c₁, g (a * b) = g a * g b := fun a b ↦ by
    let lhs := g ∘ₗ LinearMap.mul' (TruncSeries k 1) (HopfInfDeform c₁)
    let rhs := LinearMap.mul' (TruncSeries k 1) (HopfInfDeform c₀) ∘ₗ TensorProduct.map g g
    have heq : lhs = rhs := by
      apply ext2_hopfInfDeform; intro x y
      simp only [lhs, rhs, LinearMap.coe_comp, Function.comp_apply, LinearMap.mul'_apply,
        TensorProduct.map_tmul, HopfInfDeform.tmul_mul_tmul, mul_one, HopfInfDeform.mk_add,
        map_add, hg_one, hg_hbar, HopfInfDeform.mk_sub, mul_sub, sub_mul]
      apply HopfInfDeform.ext
      simp only [c₀, ZeroMemClass.coe_zero, HopfTwoCochain.zero_xi, LinearMap.zero_apply,
        TensorProduct.tmul_zero, add_zero, one_mul, hbar_one_mul_hbar_one,
        TensorProduct.zero_tmul, HopfInfDeform.add_raw, HopfInfDeform.sub_raw,
        c₁, hopfCoboundary1_xi_tmul, TensorProduct.tmul_sub]
      abel
    exact LinearMap.congr_fun heq (a ⊗ₜ[TruncSeries k 1] b)
  have hcomul : Coalgebra.comul (R := TruncSeries k 1) ∘ₗ g =
      TensorProduct.map g g ∘ₗ Coalgebra.comul := by
    apply ext1_hopfInfDeform; intro x; apply (hopfInfDeformTensor2Equiv c₀).injective
    simp only [LinearMap.coe_comp, Function.comp_apply]
    change hopfInfDeformTensor2Equiv c₀
        (hopfInfDeformComul c₀ (g ⟨(1 : TruncSeries k 1) ⊗ₜ[k] x⟩)) =
      hopfInfDeformTensor2Equiv c₀ (TensorProduct.map g g
        (hopfInfDeformComul c₁ ⟨(1 : TruncSeries k 1) ⊗ₜ[k] x⟩))
    have hmap_symm : ∀ u : H ⊗[k] H,
        hopfInfDeformTensor2Equiv c₀ (TensorProduct.map g g
          ((hopfInfDeformTensor2Equiv c₁).symm ((1 : TruncSeries k 1) ⊗ₜ[k] u))) =
          (1 : TruncSeries k 1) ⊗ₜ[k] u - hbar k 1 ⊗ₜ[k] (f.rTensor H u + f.lTensor H u) := by
      intro u
      induction u using TensorProduct.inductionOn with
      | add u₁ u₂ hu₁ hu₂ => simp only [TensorProduct.tmul_add, map_add, hu₁, hu₂]; abel
      | tmul a b =>
        rw [hopfInfDeformTensor2Equiv_symm_one_tmul, TensorProduct.map_tmul, hg_one, hg_one,
          HopfInfDeform.mk_sub, HopfInfDeform.mk_sub, TensorProduct.sub_tmul,
          TensorProduct.tmul_sub, TensorProduct.tmul_sub]
        simp only [map_sub, hopfInfDeformTensor2Equiv_tmul, one_mul, mul_one,
          hbar_one_mul_hbar_one, TensorProduct.zero_tmul, sub_zero, LinearMap.rTensor_tmul,
          LinearMap.lTensor_tmul, TensorProduct.tmul_add]
        abel
    have hbar_rw : ∀ v : H ⊗[k] H,
        hbar k 1 ⊗ₜ[k] v = hbar k 1 • ((1 : TruncSeries k 1) ⊗ₜ[k] v) := fun v ↦ by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hg_one, HopfInfDeform.mk_sub, map_sub, hopfInfDeformComul_tmul, hopfInfDeformComul_tmul,
      hopfInfDeformComul_tmul, mul_one, hbar_one_mul_hbar_one, TensorProduct.zero_tmul,
      add_zero, map_sub, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
      hbar_rw (c₁.1.zeta x), map_add, map_smul, map_add, map_smul, map_add, map_smul,
      hmap_symm, hmap_symm]
    simp only [c₀, ZeroMemClass.coe_zero, HopfTwoCochain.zero_zeta, LinearMap.zero_apply,
      TensorProduct.tmul_zero, add_zero, smul_sub, smul_add, TensorProduct.smul_tmul',
      smul_eq_mul, mul_one, hbar_one_mul_hbar_one, TensorProduct.zero_tmul, sub_zero,
      c₁, hopfCoboundary1_zeta, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
      TensorProduct.tmul_sub, TensorProduct.tmul_add]
    abel
  have hantipode : HopfAlgebra.antipode (TruncSeries k 1) ∘ₗ g =
      g ∘ₗ HopfAlgebra.antipode (TruncSeries k 1) := by
    apply ext1_hopfInfDeform; intro x; simp only [LinearMap.coe_comp, Function.comp_apply]
    change hopfInfDeformAntipode c₀ (g ⟨(1 : TruncSeries k 1) ⊗ₜ[k] x⟩) =
      g (hopfInfDeformAntipode c₁ ⟨(1 : TruncSeries k 1) ⊗ₜ[k] x⟩)
    rw [hg_one, HopfInfDeform.mk_sub, map_sub, hopfInfDeformAntipode_tmul,
      hopfInfDeformAntipode_tmul, hopfInfDeformAntipode_tmul, mul_one, hbar_one_mul_hbar_one,
      TensorProduct.zero_tmul, add_zero, HopfInfDeform.mk_add c₁, map_add, hg_one, hg_hbar]
    apply HopfInfDeform.ext
    simp only [c₀, ZeroMemClass.coe_zero, antipodeDeformDeriv_zero, LinearMap.zero_apply,
      TensorProduct.tmul_zero, add_zero, HopfInfDeform.sub_raw, HopfInfDeform.add_raw,
      c₁, antipodeDeformDeriv_hopfCoboundary1 f hc, LinearMap.sub_apply, LinearMap.comp_apply,
      TensorProduct.tmul_sub]
    abel
  have hinter := hopfAdjointYB_intertwine g hmul hcomul hantipode
  let e₁ := hopfInfDeformLinearEquiv c₁
  let e₀ := hopfInfDeformLinearEquiv c₀
  have hG2 : TensorProduct.map G G = (TensorProduct.congr e₀ e₀).toLinearMap ∘ₗ
      TensorProduct.map g g ∘ₗ (TensorProduct.congr e₁ e₁).symm.toLinearMap := by
    apply ext2_deformMod; intro x y; simp [g, e₁, e₀, TensorProduct.congr_symm]
  have hdeform : TensorProduct.map G G ∘ₗ infDeformYB (hopfAdjointYB k H) (psiHopf c₁.1) =
      infDeformYB (hopfAdjointYB k H) (psiHopf c₀.1) ∘ₗ TensorProduct.map G G := by
    rw [← hopfAdjointYB_hopfInfDeform c₁, ← hopfAdjointYB_hopfInfDeform c₀, hG2]
    refine LinearMap.ext fun z ↦ ?_
    simp only [e₁, e₀, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply]
    exact congr_arg (TensorProduct.congr e₀ e₀)
      (LinearMap.congr_fun hinter ((TensorProduct.congr e₁ e₁).symm z))
  let d2 := TensorProduct.AlgebraTensorModule.distribBaseChange k (TruncSeries k 1) H H
  have hG2_eq : TensorProduct.map G G = baseChangeTensorEnd (n := 1) LinearMap.id -
      hbar k 1 • baseChangeTensorEnd (n := 1) (f.rTensor H + f.lTensor H) := by
    apply ext2_deformMod; intro x y; apply d2.symm.injective
    simp only [G, d2, TensorProduct.map_tmul, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.smul_apply, LinearMap.baseChange_tmul, TensorProduct.sub_tmul,
      TensorProduct.tmul_sub, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul',
      smul_sub, smul_smul, hbar_one_mul_hbar_one, zero_smul, sub_zero, map_sub, map_smul,
      TensorProduct.AlgebraTensorModule.distribBaseChange_symm_tmul, mul_one,
      baseChangeTensorEnd_tmul, LinearEquiv.symm_apply_apply, LinearMap.add_apply,
      LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.tmul_add]
    abel
  have hpsi0 : psiHopf c₀.1 = 0 := map_zero (psiHopfLinear k H)
  have hYB_add : infDeformYB (hopfAdjointYB k H) (psiHopf c₁.1) =
      baseChangeTensorEnd (hopfAdjointYB k H) + hbar k 1 • baseChangeTensorEnd (psiHopf c₁.1) := rfl
  rw [hpsi0, infDeformYB_zero_right, hG2_eq, hYB_add] at hdeform
  simp only [baseChangeTensorEnd_id, LinearMap.sub_comp, LinearMap.comp_sub,
    LinearMap.comp_add, LinearMap.id_comp, LinearMap.comp_id, LinearMap.smul_comp,
    LinearMap.comp_smul, ← baseChangeTensorEnd_comp] at hdeform
  simp only [smul_sub, smul_smul, hbar_one_mul_hbar_one, zero_smul, sub_zero] at hdeform
  have heq1 := congr_arg (fun Φ ↦ deformTensorEndEquiv Φ 1) hdeform
  simp only [map_add, map_sub, Pi.add_apply, Pi.sub_apply,
    deformTensorEndEquiv_baseChangeTensorEnd, deformTensorEndEquiv_hbar_smul,
    Fin.val_one, one_ne_zero, ↓reduceIte, zero_sub] at heq1
  have hpsi_eq : psiHopf c₁.1 = (f.rTensor H + f.lTensor H) ∘ₗ hopfAdjointYB k H -
      (hopfAdjointYB k H ∘ₗ f.rTensor H + hopfAdjointYB k H ∘ₗ f.lTensor H) := by
    have hadd := congr_arg ((f.rTensor H + f.lTensor H) ∘ₗ hopfAdjointYB k H + ·) heq1
    have hlhs : (f.rTensor H + f.lTensor H) ∘ₗ hopfAdjointYB k H +
        (-(f.rTensor H + f.lTensor H) ∘ₗ hopfAdjointYB k H + psiHopf c₁.1) = psiHopf c₁.1 := by
      abel
    rw [hlhs] at hadd; rw [hadd]; abel
  change psiHopf c₁.1 = d1YB (hopfAdjointYB k H) (-f)
  simp only [hpsi_eq, d1YB_def, LinearMap.rTensor_neg, LinearMap.lTensor_neg,
    LinearMap.comp_neg, LinearMap.neg_comp, LinearMap.add_comp]
  abel

/-- On any normalized Hopf 1-coboundary `δ¹_Hf(f)`, `hopfToYBHCochain` equals `δ¹_YBH(-f)`. -/
theorem hopfToYBHCochain_hopfCoboundary1 (f : H →ₗ[k] H)
    (hc : IsNormalizedHopfTwoCocycle (hopfCoboundary1 k H f)) :
    hopfToYBHCochain k H (hopfCoboundary1 k H f) =
      d1YBH (LinearMap.mul' k H) (hopfAdjointYB k H) (-f) := by
  apply YBHTwoCochain.ext
  · exact psiHopf_hopfCoboundary1 f hc
  · apply ext2; intro x y
    rw [d1YBH_mul, d1H_apply_tmul]
    simp only [hopfToYBHCochain_mul, hopfCoboundary1_xi_tmul, LinearMap.neg_apply,
      TensorProduct.neg_tmul, TensorProduct.tmul_neg, map_neg, LinearMap.mul'_apply]
    abel

variable (k H) in
/-- Restriction of `hopfToYBHCochain` to normalized Hopf 2-cocycles
`Ẑ²_Hf(H, H) →ₗ[k] Z²_YBH(H, H)`. -/
def hopfToYBHCocycles :
    normalizedHopfTwoCocycles k H →ₗ[k]
      ybhTwoCocycles (LinearMap.mul' k H) (hopfAdjointYB k H) :=
  ((hopfToYBHCochain k H).comp (normalizedHopfTwoCocycles k H).subtype).codRestrict
    (ybhTwoCocycles (LinearMap.mul' k H) (hopfAdjointYB k H)) fun c ↦
      (mem_ybhTwoCocycles_iff _ _ _).mpr (isYBHTwoCocycle_psiHopf c.2)

@[simp]
theorem coe_hopfToYBHCocycles (c : normalizedHopfTwoCocycles k H) :
    (hopfToYBHCocycles k H c : YBHTwoCochain k H) = hopfToYBHCochain k H c.1 := rfl

theorem normalizedHopfTwoCoboundaries_le_comap_hopfToYBHCocycles :
    normalizedHopfTwoCoboundaries k H ≤
      (ybhTwoCoboundariesSub (LinearMap.mul' k H) (hopfAdjointYB k H)).comap
        (hopfToYBHCocycles k H) := by
  rintro c ⟨f, hf⟩
  rw [Submodule.mem_comap, mem_ybhTwoCoboundariesSub_iff]
  refine ⟨-f, ?_⟩
  rw [coe_hopfToYBHCocycles]
  change hopfCoboundary1 k H f = c.1 at hf
  have hc' : IsNormalizedHopfTwoCocycle (hopfCoboundary1 k H f) := hf.symm ▸ c.2
  rw [← hf, hopfToYBHCochain_hopfCoboundary1 f hc']

variable (k H) in
/-- **Theorem 5.1 (`\label{thm:Hopf_mono}`, part 1)**: `Ψ` induces a well-defined `k`-linear
homomorphism `Ψ : Ĥ²_Hf(H, H) →ₗ[k] H²_YBH(H, H)` sending `[(ξ, ζ)] ↦ [(Ψ_ζ(ξ), ξ)]`. -/
def hopfToYBHH2 :
    NormalizedHopfH2 k H →ₗ[k] H2YBH (LinearMap.mul' k H) (hopfAdjointYB k H) :=
  Submodule.mapQ (normalizedHopfTwoCoboundaries k H)
    (ybhTwoCoboundariesSub (LinearMap.mul' k H) (hopfAdjointYB k H))
    (hopfToYBHCocycles k H) normalizedHopfTwoCoboundaries_le_comap_hopfToYBHCocycles

@[simp] theorem hopfToYBHH2_mk (c : normalizedHopfTwoCocycles k H) :
    hopfToYBHH2 k H (Submodule.Quotient.mk c) = H2YBH.mk (hopfToYBHCocycles k H c) := rfl

/-- Forgetful `k`-linear map on cocycles `Z²_YBH(V, V) →ₗ[k] Z²_H(V, V)` projecting onto the
multiplication component `(φ, ψ) ↦ ψ`. -/
def ybhToHochschildCocycles {V : Type*} [AddCommGroup V] [Module k V]
    (μ : T2 k V →ₗ[k] V) (R : T2 k V →ₗ[k] T2 k V) :
    ybhTwoCocycles μ R →ₗ[k] hochschildTwoCocycles μ where
  toFun c := ⟨c.1.mul, ((isYBHTwoCocycle_iff_components μ R c.1).mp c.2).2.2.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Forgetful `k`-linear map `H²_YBH(V, V) →ₗ[k] H²_H(V, V)` induced by `(φ, ψ) ↦ ψ`. -/
def ybhToHochschildH2 {V : Type*} [AddCommGroup V] [Module k V]
    (μ : T2 k V →ₗ[k] V) (R : T2 k V →ₗ[k] T2 k V) :
    H2YBH μ R →ₗ[k] HochschildH2 μ :=
  Submodule.mapQ (ybhTwoCoboundariesSub μ R)
    ((hochschildTwoCoboundaries μ).comap (hochschildTwoCocycles μ).subtype)
    (ybhToHochschildCocycles μ R) fun c ⟨f, hf⟩ ↦ by
      rw [Submodule.mem_comap, Submodule.mem_comap, mem_hochschildTwoCoboundaries_iff]
      exact ⟨f, congr_arg YBHTwoCochain.mul hf⟩

variable (k H) in
/-- Forgetful `k`-linear map on normalized Hopf 2-cocycles `Ẑ²_Hf(H, H) →ₗ[k] Z²_H(H, H)`
projecting onto the algebra deformation component `(ξ, ζ) ↦ ξ`. -/
def hopfToHochschildCocycles :
    normalizedHopfTwoCocycles k H →ₗ[k] hochschildTwoCocycles (LinearMap.mul' k H) where
  toFun c := ⟨c.1.xi, c.2.isHopfTwoCocycle.d2H_xi_eq_zero⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (k H) in
/-- Forgetful `k`-linear map `Ĥ²_Hf(H, H) →ₗ[k] H²_H(H, H)` sending `[(ξ, ζ)] ↦ [ξ]`. -/
def hopfToHochschildH2 :
    NormalizedHopfH2 k H →ₗ[k] HochschildH2 (LinearMap.mul' k H) :=
  Submodule.mapQ (normalizedHopfTwoCoboundaries k H)
    ((hochschildTwoCoboundaries (LinearMap.mul' k H)).comap
      (hochschildTwoCocycles (LinearMap.mul' k H)).subtype)
    (hopfToHochschildCocycles k H) fun c ⟨f, hf⟩ ↦ by
      rw [Submodule.mem_comap, Submodule.mem_comap, mem_hochschildTwoCoboundaries_iff]
      refine ⟨-f, ext2 fun x y ↦ ?_⟩
      change d1H (LinearMap.mul' k H) (-f) (x ⊗ₜ[k] y) = c.1.xi (x ⊗ₜ[k] y)
      have hxy : c.1.xi (x ⊗ₜ[k] y) = (hopfCoboundary1 k H f).xi (x ⊗ₜ[k] y) :=
        congr_arg (fun d : HopfTwoCochain k H ↦ d.xi (x ⊗ₜ[k] y)) hf.symm
      rw [hxy, hopfCoboundary1_xi_tmul, d1H_apply_tmul]
      simp only [LinearMap.neg_apply, TensorProduct.neg_tmul, TensorProduct.tmul_neg, map_neg,
        LinearMap.mul'_apply]
      abel

/-- The forgetful Hochschild map `Ĥ²_Hf(H, H) → H²_H(H, H)` factors through `hopfToYBHH2`. -/
@[simp] theorem ybhToHochschildH2_comp_hopfToYBHH2 :
    ybhToHochschildH2 (LinearMap.mul' k H) (hopfAdjointYB k H) ∘ₗ hopfToYBHH2 k H =
      hopfToHochschildH2 k H := by
  ext c; rfl

/-- **Theorem 5.1 (`\label{thm:Hopf_mono}`, part 2)**: if `[(ξ, ζ)] ∈ Ĥ²_Hf(H, H)` has
non-zero algebra cohomology class `[ξ] ≠ 0` in `H²_H(H, H)`, then its image `Ψ([(ξ, ζ)])` is
non-zero in `H²_YBH(H, H)` (TeX lines 1179–1180, 1237–1238). -/
theorem hopfToYBHH2_ne_zero_of_hochschild_ne_zero {q : NormalizedHopfH2 k H}
    (hq : hopfToHochschildH2 k H q ≠ 0) : hopfToYBHH2 k H q ≠ 0 := fun h0 ↦
  hq (by rw [← ybhToHochschildH2_comp_hopfToYBHH2, LinearMap.comp_apply, h0, map_zero])

end Theorem5_1

/-- On any commutative Hopf algebra `A`, the left-adjoint Yang–Baxter operator `hopfAdjointYB k A`
reduces to the tensor flip `TensorProduct.comm k A A`. -/
theorem hopfAdjointYB_of_comm (k A : Type*) [CommRing k] [CommRing A] [HopfAlgebra k A] :
    hopfAdjointYB k A = (TensorProduct.comm k A A).toLinearMap := by
  apply ext2; intro x y
  let f : A ⊗[k] A →ₗ[k] A :=
    TensorProduct.lift (LinearMap.mk₂ k (fun u v ↦ HopfAlgebra.antipode k u * x * v)
      (fun _ _ _ ↦ by simp [map_add, add_mul]) (fun _ _ _ ↦ by simp [map_smul])
      (fun _ _ _ ↦ by simp [mul_add]) (fun _ _ _ ↦ by simp))
  have hf : f = LinearMap.mulRight k x ∘ₗ LinearMap.mul' k A ∘ₗ
      (HopfAlgebra.antipode k).rTensor A := by
    apply ext2; intro u v; simp [f, mul_right_comm]
  have hf_comul : f ∘ₗ Coalgebra.comul =
      LinearMap.mulRight k x ∘ₗ Algebra.linearMap k A ∘ₗ Coalgebra.counit := by
    rw [hf, LinearMap.comp_assoc, LinearMap.comp_assoc, HopfAlgebra.mul_antipode_rTensor_comul]
  rw [hopfAdjointYB_tmul]
  change (f.lTensor A ∘ₗ (Coalgebra.comul (R := k)).lTensor A) (Coalgebra.comul y) = y ⊗ₜ[k] x
  have hl : f.lTensor A ∘ₗ (Coalgebra.comul (R := k)).lTensor A =
      (f ∘ₗ Coalgebra.comul).lTensor A := by ext a b; rfl
  have hr : (LinearMap.mulRight k x ∘ₗ Algebra.linearMap k A ∘ₗ
      Coalgebra.counit (R := k) (A := A)).lTensor A =
      (LinearMap.mulRight k x ∘ₗ Algebra.linearMap k A).lTensor A ∘ₗ
        (Coalgebra.counit (R := k) (A := A)).lTensor A := by ext a b; rfl
  rw [hl, hf_comul, hr]
  simp [Algebra.algebraMap_eq_smul_one]

end Papers.arxiv_2305_04173

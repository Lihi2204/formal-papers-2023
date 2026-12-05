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

public import Papers.arxiv_2305_04173.BraidedAlgebra
public import Papers.arxiv_2305_04173.Cohomology2
public import Papers.arxiv_2305_04173.InfinitesimalDeformations

import Mathlib.Tactic.Ring

/-!
# Braided Multiplication and Deformation Cohomology

This module formalizes the cohomological monomorphism induced by braided multiplication
$V \mapsto V_R = (V, \mu \circ R, R)$ and its iterates $V_{R^n} = (V, \mu \circ R^n, R)$
(Section 4 of Masahico Saito and Emanuele Zappala, *Yang-Baxter Hochschild Cohomology*,
`arXiv:2305.04173v3`), under standard Lean axioms:

1. **Cochain map $\iota_R$**: `iotaRCochain` sending
   $(\varphi, \psi) \mapsto (\varphi, \mu \circ \varphi + \psi \circ R)$,
   its $k$-linear automorphism structure `iotaRCochainEquiv` for invertible $R$, and the iterated
   cochain map `iteratedIotaRCochain`.
2. **Deformation-theoretic cocycle preservation**: functoriality of braided multiplication on
   infinitesimal deformations (`InfDeformation.braidedMul`, `InfDeformationHom.braidedMul`,
   `InfDeformationEquiv.braidedMul`, `InfDeformationClass.braidedMul`) and the resulting 2-cocycle
   preservation theorem `isYBHTwoCocycle_iotaRCochain` following the proof in Section 4.
3. **Coboundary compatibility and Theorem 4.1**: `iotaRCochain_d1YBH`, `iotaR_d1YBH`, the induced
   linear map `iotaR : H2YBH A.mul A.yb →ₗ[k] H2YBH A.braidedMul.mul A.braidedMul.yb`, its
   injectivity `iotaR_injective` (Theorem 4.1), and naturality with respect to the Theorem 3.8
   classification bijection `infDeformationClassEquivH2YBH`.
4. **Iterated braided multiplication and Corollary 4.2**: `iteratedIotaR`,
   `iteratedIotaR_injective`, `nontrivial_H2YBH_iteratedBraidedMul`,
   `exists_ne_zero_H2YBH_iteratedBraidedMul`, and a concrete non-vacuity witness on
   `flipBraidedAlgebra k (DualNumber k)` over any nontrivial commutative ring $k$.

## Source correspondence

- `YBHoch_arXiv_v3.tex`, Section 4:
  - Cochain map $(\varphi, \psi) \mapsto (\varphi, \mu \varphi + \psi R)$ and coboundary
    compatibility (lines 983–1027): `iotaRCochain`, `InfDeformation.braidedMul`,
    `isYBHTwoCocycle_iotaRCochain`, `iotaRCocycles`, `iotaRCochain_d1YBH`, `iotaR_d1YBH`
  - Theorem 4.1 (lines 977–1043): `iotaR`, `iotaR_injective`
  - Corollary 4.2 (`\label{cor:VRn}`, lines 1047–1050): `iteratedIotaR`,
    `iteratedIotaR_injective`, `nontrivial_H2YBH_braidedMul`,
    `nontrivial_H2YBH_iteratedBraidedMul`, `exists_ne_zero_H2YBH_iteratedBraidedMul`

## Formalization Notes

None.
-/

@[expose] public section

open scoped TensorProduct

namespace Papers.arxiv_2305_04173

section CochainMap

variable {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]

/-- Section 4 cochain map $\iota_R : C^2_{\mathrm{YBH}}(V, V) \to_k C^2_{\mathrm{YBH}}(V_R, V_R)$
sending $(\varphi, \psi) \mapsto (\varphi, \mu \circ \varphi + \psi \circ R)$. -/
def iotaRCochain (μ : T2 k V →ₗ[k] V) (R : T2 k V →ₗ[k] T2 k V) :
    YBHTwoCochain k V →ₗ[k] YBHTwoCochain k V where
  toFun c := ⟨c.yb, μ ∘ₗ c.yb + c.mul ∘ₗ R⟩
  map_add' c₁ c₂ := by
    apply YBHTwoCochain.ext
    · rfl
    · simp only [YBHTwoCochain.add_yb, YBHTwoCochain.add_mul, LinearMap.comp_add,
        LinearMap.add_comp]
      abel
  map_smul' r c := by
    apply YBHTwoCochain.ext
    · rfl
    · simp only [YBHTwoCochain.smul_yb, YBHTwoCochain.smul_mul, LinearMap.comp_smul,
        LinearMap.smul_comp, RingHom.id_apply, smul_add]

theorem iotaRCochain_def (μ : T2 k V →ₗ[k] V) (R : T2 k V →ₗ[k] T2 k V)
    (c : YBHTwoCochain k V) :
    iotaRCochain μ R c = ⟨c.yb, μ ∘ₗ c.yb + c.mul ∘ₗ R⟩ :=
  rfl

theorem iotaRCochain_apply (μ : T2 k V →ₗ[k] V) (R : T2 k V →ₗ[k] T2 k V)
    (c : YBHTwoCochain k V) :
    iotaRCochain μ R c = ⟨c.yb, μ ∘ₗ c.yb + c.mul ∘ₗ R⟩ :=
  rfl

@[simp]
theorem iotaRCochain_yb (μ : T2 k V →ₗ[k] V) (R : T2 k V →ₗ[k] T2 k V)
    (c : YBHTwoCochain k V) :
    (iotaRCochain μ R c).yb = c.yb :=
  rfl

@[simp]
theorem iotaRCochain_mul (μ : T2 k V →ₗ[k] V) (R : T2 k V →ₗ[k] T2 k V)
    (c : YBHTwoCochain k V) :
    (iotaRCochain μ R c).mul = μ ∘ₗ c.yb + c.mul ∘ₗ R :=
  rfl

theorem iotaRCochain_mk (μ : T2 k V →ₗ[k] V) (R : T2 k V →ₗ[k] T2 k V)
    (φ : C2YB k V) (ψ : C2H k V) :
    iotaRCochain μ R ⟨φ, ψ⟩ = ⟨φ, μ ∘ₗ φ + ψ ∘ₗ R⟩ :=
  rfl

/-- Inverse cochain map
$(\varphi, \psi') \mapsto (\varphi, (\psi' - \mu \circ \varphi) \circ R^{-1})$
associated to a braided algebra $A = (V, \mu, R)$. -/
def iotaRCochainInv (A : BraidedAlgebra k V) :
    YBHTwoCochain k V →ₗ[k] YBHTwoCochain k V where
  toFun c := ⟨c.yb, (c.mul - A.mul ∘ₗ c.yb) ∘ₗ A.ybInv⟩
  map_add' c₁ c₂ := by
    apply YBHTwoCochain.ext
    · rfl
    · simp only [YBHTwoCochain.add_yb, YBHTwoCochain.add_mul, LinearMap.comp_add,
        LinearMap.add_comp, LinearMap.sub_comp]
      abel
  map_smul' r c := by
    apply YBHTwoCochain.ext
    · rfl
    · simp only [YBHTwoCochain.smul_yb, YBHTwoCochain.smul_mul, LinearMap.comp_smul,
        LinearMap.sub_comp, LinearMap.smul_comp, RingHom.id_apply, smul_sub]

/-- For a braided algebra $A$, `iotaRCochain A.mul A.yb` is a $k$-linear automorphism of
`YBHTwoCochain k V`. -/
def iotaRCochainEquiv (A : BraidedAlgebra k V) :
    YBHTwoCochain k V ≃ₗ[k] YBHTwoCochain k V :=
  LinearEquiv.ofLinearMap (iotaRCochain A.mul A.yb) (iotaRCochainInv A)
    (by
      refine LinearMap.ext fun c ↦ ?_
      apply YBHTwoCochain.ext
      · rfl
      · simp only [LinearMap.coe_comp, Function.comp_apply, iotaRCochain_mul,
          iotaRCochainInv, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sub_comp,
          LinearMap.comp_assoc, A.ybInv_comp_yb, LinearMap.comp_id, LinearMap.id_apply]
        abel)
    (by
      refine LinearMap.ext fun c ↦ ?_
      apply YBHTwoCochain.ext
      · rfl
      · simp only [LinearMap.coe_comp, Function.comp_apply, iotaRCochainInv, LinearMap.coe_mk,
          AddHom.coe_mk, iotaRCochain_yb, iotaRCochain_mul, add_sub_cancel_left,
          LinearMap.comp_assoc, A.yb_comp_ybInv, LinearMap.comp_id, LinearMap.id_apply])

theorem iotaRCochain_injective (A : BraidedAlgebra k V) :
    Function.Injective (iotaRCochain A.mul A.yb) :=
  (iotaRCochainEquiv A).injective

end CochainMap

section CocycleAndDeformationFunctoriality

variable {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]

/-- Braided multiplication on infinitesimal deformations: sending an infinitesimal deformation
$\tilde V = (\tilde V, \tilde\mu, \tilde R)$ of $A = (V, \mu, R)$ to
$\tilde V_R = (\tilde V, \tilde\mu \circ \tilde R, \tilde R)$ produces an infinitesimal
deformation of $A_R = A.\mathrm{braidedMul}$ (Section 4, lines 997–1006). -/
noncomputable def InfDeformation.braidedMul {A : BraidedAlgebra k V} (D : InfDeformation A) :
    InfDeformation A.braidedMul where
  toBraidedAlgebra := D.toBraidedAlgebra.braidedMul
  mul_zero := by
    rw [BraidedAlgebra.braidedMul_mul, D.mul_eq_infDeformMul A, D.yb_eq_infDeformYB A,
      infDeformMul_comp_infDeformYB, deformBilinearEquiv_infDeformMul_zero]
    rfl
  yb_zero := D.yb_zero

@[simp]
theorem InfDeformation.braidedMul_toBraidedAlgebra {A : BraidedAlgebra k V}
    (D : InfDeformation A) :
    D.braidedMul.toBraidedAlgebra = D.toBraidedAlgebra.braidedMul :=
  rfl

/-- Under `InfDeformation.braidedMul`, the associated first-order 2-cochain transforms by
`iotaRCochain A.mul A.yb`. -/
@[simp]
theorem cochainOfInfDeformation_braidedMul (A : BraidedAlgebra k V) (D : InfDeformation A) :
    cochainOfInfDeformation A.braidedMul D.braidedMul =
      iotaRCochain A.mul A.yb (cochainOfInfDeformation A D) := by
  apply YBHTwoCochain.ext
  · rfl
  · rw [cochainOfInfDeformation_mul, InfDeformation.braidedMul_toBraidedAlgebra,
      BraidedAlgebra.braidedMul_mul, D.mul_eq_infDeformMul A, D.yb_eq_infDeformYB A,
      infDeformMul_comp_infDeformYB, deformBilinearEquiv_infDeformMul_one, iotaRCochain_mul]

/-- Section 4 (lines 994–1006): `iotaRCochain A.mul A.yb` maps Yang–Baxter Hochschild 2-cocycles
of $A$ to Yang–Baxter Hochschild 2-cocycles of $A.\mathrm{braidedMul}$. -/
theorem isYBHTwoCocycle_iotaRCochain (A : BraidedAlgebra k V) (c : YBHTwoCochain k V)
    (hc : IsYBHTwoCocycle A.mul A.yb c) :
    IsYBHTwoCocycle A.braidedMul.mul A.braidedMul.yb (iotaRCochain A.mul A.yb c) := by
  let D := infDeformationOfCocycle A c hc
  have hD : cochainOfInfDeformation A D = c := by
    apply YBHTwoCochain.ext <;> simp [D]
  rw [← hD, ← cochainOfInfDeformation_braidedMul]
  exact isYBHTwoCocycle_cochainOfInfDeformation A.braidedMul D.braidedMul

/-- Restriction of `iotaRCochain A.mul A.yb` to the submodule of 2-cocycles
$Z^2_{\mathrm{YBH}}(V, V) \to_k Z^2_{\mathrm{YBH}}(V_R, V_R)$. -/
def iotaRCocycles (A : BraidedAlgebra k V) :
    ybhTwoCocycles A.mul A.yb →ₗ[k] ybhTwoCocycles A.braidedMul.mul A.braidedMul.yb :=
  ((iotaRCochain A.mul A.yb).comp (ybhTwoCocycles A.mul A.yb).subtype).codRestrict
    (ybhTwoCocycles A.braidedMul.mul A.braidedMul.yb) fun c ↦
      (mem_ybhTwoCocycles_iff _ _ _).mpr
        (isYBHTwoCocycle_iotaRCochain A c.1 ((mem_ybhTwoCocycles_iff _ _ _).mp c.2))

theorem coe_iotaRCocycles (A : BraidedAlgebra k V) (c : ybhTwoCocycles A.mul A.yb) :
    (iotaRCocycles A c : YBHTwoCochain k V) = iotaRCochain A.mul A.yb c :=
  rfl

@[simp]
theorem cocycleOfInfDeformation_braidedMul (A : BraidedAlgebra k V) (D : InfDeformation A) :
    cocycleOfInfDeformation A.braidedMul D.braidedMul =
      iotaRCocycles A (cocycleOfInfDeformation A D) := by
  apply Subtype.ext
  rw [coe_cocycleOfInfDeformation, coe_iotaRCocycles, coe_cocycleOfInfDeformation,
    cochainOfInfDeformation_braidedMul]

/-- Functoriality of braided multiplication on homomorphisms of infinitesimal deformations. -/
noncomputable def InfDeformationHom.braidedMul {A : BraidedAlgebra k V} {D₁ D₂ : InfDeformation A}
    (φ : InfDeformationHom D₁ D₂) :
    InfDeformationHom D₁.braidedMul D₂.braidedMul where
  toBraidedAlgHom := φ.toBraidedAlgHom.braidedMul
  zero_eq_id := φ.zero_eq_id

/-- Functoriality of braided multiplication on isomorphisms of infinitesimal deformations. -/
noncomputable def InfDeformationEquiv.braidedMul {A : BraidedAlgebra k V}
    {D₁ D₂ : InfDeformation A} (e : InfDeformationEquiv D₁ D₂) :
    InfDeformationEquiv D₁.braidedMul D₂.braidedMul where
  toLinearEquiv := e.toLinearEquiv
  map_mul' := e.toBraidedAlgHom.braidedMul.map_mul'
  map_yb' := e.map_yb'
  zero_eq_id := e.zero_eq_id

/-- Induced map on isomorphism classes of infinitesimal deformations from $A$ to
$A.\mathrm{braidedMul}$. -/
noncomputable def InfDeformationClass.braidedMul {A : BraidedAlgebra k V} :
    InfDeformationClass A → InfDeformationClass A.braidedMul :=
  Quotient.map InfDeformation.braidedMul fun _ _ ⟨e⟩ ↦ ⟨InfDeformationEquiv.braidedMul e⟩

@[simp]
theorem InfDeformationClass.braidedMul_mk {A : BraidedAlgebra k V} (D : InfDeformation A) :
    InfDeformationClass.braidedMul (Quotient.mk (InfDeformationSetoid A) D) =
      Quotient.mk (InfDeformationSetoid A.braidedMul) D.braidedMul :=
  rfl

end CocycleAndDeformationFunctoriality

section Theorem4_1

variable {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]

/-- Coboundary compatibility of `iotaRCochain` for arbitrary $(\mu, R)$ (Section 4, lines
1014–1026): $\iota_R(\delta^1_{\mathrm{YBH}}(f)) = \delta^1_{\mathrm{YBH}, \mu \circ R, R}(f)$. -/
theorem iotaRCochain_d1YBH (μ : T2 k V →ₗ[k] V) (R : T2 k V →ₗ[k] T2 k V) (f : C1YBH k V) :
    iotaRCochain μ R (d1YBH μ R f) = d1YBH (μ ∘ₗ R) R f := by
  apply YBHTwoCochain.ext
  · rfl
  · simp only [iotaRCochain_mul, d1YBH_yb, d1YBH_mul, d1YB_def, d1H_def,
      LinearMap.comp_sub, LinearMap.comp_add, LinearMap.sub_comp, LinearMap.add_comp,
      LinearMap.comp_assoc]
    abel

/-- Coboundary compatibility of `iotaRCochain` for a braided algebra $A = (V, \mu, R)$. -/
theorem iotaR_d1YBH (A : BraidedAlgebra k V) (f : C1YBH k V) :
    iotaRCochain A.mul A.yb (d1YBH A.mul A.yb f) = d1YBH A.braidedMul.mul A.braidedMul.yb f :=
  iotaRCochain_d1YBH A.mul A.yb f

theorem ybhTwoCoboundariesSub_le_comap_iotaRCocycles (A : BraidedAlgebra k V) :
    ybhTwoCoboundariesSub A.mul A.yb ≤
      (ybhTwoCoboundariesSub A.braidedMul.mul A.braidedMul.yb).comap (iotaRCocycles A) := by
  rintro c ⟨f, hf⟩
  simp only [Submodule.subtype_apply] at hf
  rw [Submodule.mem_comap, mem_ybhTwoCoboundariesSub_iff]
  exact ⟨f, by rw [coe_iotaRCocycles, ← hf, iotaR_d1YBH]⟩

/-- Exact coboundary preimage identity: a 2-cocycle $c$ of $A$ is a coboundary if and only if
$\iota_R(c)$ is a coboundary of $A.\mathrm{braidedMul}$ (proved via right-cancellation of $R$). -/
theorem comap_iotaRCocycles_ybhTwoCoboundariesSub (A : BraidedAlgebra k V) :
    (ybhTwoCoboundariesSub A.braidedMul.mul A.braidedMul.yb).comap (iotaRCocycles A) =
      ybhTwoCoboundariesSub A.mul A.yb := by
  apply le_antisymm _ (ybhTwoCoboundariesSub_le_comap_iotaRCocycles A)
  rintro c ⟨f, hf⟩
  simp only [Submodule.subtype_apply, coe_iotaRCocycles] at hf
  rw [← iotaR_d1YBH] at hf
  rw [mem_ybhTwoCoboundariesSub_iff]
  exact ⟨f, iotaRCochain_injective A hf⟩

/-- Induced $k$-linear map $\iota_R : H^2_{\mathrm{YBH}}(V, V) \to_k H^2_{\mathrm{YBH}}(V_R, V_R)$
on second Yang–Baxter Hochschild cohomology (Section 4). -/
def iotaR (A : BraidedAlgebra k V) :
    H2YBH A.mul A.yb →ₗ[k] H2YBH A.braidedMul.mul A.braidedMul.yb :=
  Submodule.mapQ
    (ybhTwoCoboundariesSub A.mul A.yb)
    (ybhTwoCoboundariesSub A.braidedMul.mul A.braidedMul.yb)
    (iotaRCocycles A)
    (ybhTwoCoboundariesSub_le_comap_iotaRCocycles A)

theorem iotaR_mk (A : BraidedAlgebra k V) (c : ybhTwoCocycles A.mul A.yb) :
    iotaR A (H2YBH.mk c) = H2YBH.mk (iotaRCocycles A c) :=
  rfl

/-- Theorem 4.1 (lines 977–1043): $\iota_R : H^2_{\mathrm{YBH}}(V, V) \to_k
H^2_{\mathrm{YBH}}(V_R, V_R)$ is injective. -/
theorem iotaR_injective (A : BraidedAlgebra k V) :
    Function.Injective (iotaR A) := by
  refine (injective_iff_map_eq_zero (iotaR A)).mpr fun q hq ↦ ?_
  induction q using Submodule.Quotient.induction_on with
  | H c =>
    rw [iotaR_mk, H2YBH.mk_eq_zero_iff] at hq
    obtain ⟨f, hf⟩ := hq
    rw [coe_iotaRCocycles, YBHTwoCochain.ext_iff, d1YBH_yb, d1YBH_mul,
      BraidedAlgebra.braidedMul_yb, BraidedAlgebra.braidedMul_mul, iotaRCochain_yb,
      iotaRCochain_mul] at hf
    obtain ⟨hφ, hψR⟩ := hf
    have hd1 := congr_arg YBHTwoCochain.mul (iotaR_d1YBH A f)
    simp only [iotaRCochain_mul, d1YBH_yb, d1YBH_mul, BraidedAlgebra.braidedMul_mul, hφ] at hd1
    have hEqR : d1H A.mul f ∘ₗ A.yb = c.1.mul ∘ₗ A.yb := by
      have hsub : A.mul ∘ₗ c.1.yb + d1H A.mul f ∘ₗ A.yb =
          A.mul ∘ₗ c.1.yb + c.1.mul ∘ₗ A.yb := hd1.trans hψR
      exact add_left_cancel hsub
    have hψ : d1H A.mul f = c.1.mul := A.cancel_yb_right hEqR
    rw [H2YBH.mk_eq_zero_iff]
    exact ⟨f, YBHTwoCochain.ext hφ hψ⟩

/-- Compatibility between `InfDeformationClass.braidedMul` and `iotaR` under the Theorem 3.8
classification bijection `infDeformationClassEquivH2YBH`. -/
theorem infDeformationClassEquivH2YBH_braidedMul (A : BraidedAlgebra k V)
    (q : InfDeformationClass A) :
    infDeformationClassEquivH2YBH A.braidedMul (InfDeformationClass.braidedMul q) =
      iotaR A (infDeformationClassEquivH2YBH A q) := by
  induction q using Quotient.inductionOn with
  | h D =>
    change H2YBH.mk (cocycleOfInfDeformation A.braidedMul D.braidedMul) =
      iotaR A (H2YBH.mk (cocycleOfInfDeformation A D))
    rw [iotaR_mk, cocycleOfInfDeformation_braidedMul]

/-- Injectivity of braided multiplication on isomorphism classes of infinitesimal deformations. -/
theorem InfDeformationClass.braidedMul_injective (A : BraidedAlgebra k V) :
    Function.Injective (@InfDeformationClass.braidedMul k V _ _ _ A) := by
  intro q₁ q₂ h
  apply (infDeformationClassEquivH2YBH A).injective
  apply iotaR_injective A
  rw [← infDeformationClassEquivH2YBH_braidedMul, ← infDeformationClassEquivH2YBH_braidedMul, h]

end Theorem4_1

section IteratedBraidedMul

variable {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]

/-- Iterated cochain map $C^2_{\mathrm{YBH}}(V, V) \to_k C^2_{\mathrm{YBH}}(V_{R^n}, V_{R^n})$. -/
def iteratedIotaRCochain (A : BraidedAlgebra k V) :
    ℕ → (YBHTwoCochain k V →ₗ[k] YBHTwoCochain k V)
  | 0 => LinearMap.id
  | n + 1 =>
      iotaRCochain (A.iteratedBraidedMul n).mul (A.iteratedBraidedMul n).yb ∘ₗ
        iteratedIotaRCochain A n

@[simp]
theorem iteratedIotaRCochain_zero (A : BraidedAlgebra k V) :
    iteratedIotaRCochain A 0 = LinearMap.id :=
  rfl

@[simp]
theorem iteratedIotaRCochain_succ (A : BraidedAlgebra k V) (n : ℕ) :
    iteratedIotaRCochain A (n + 1) =
      iotaRCochain (A.iteratedBraidedMul n).mul (A.iteratedBraidedMul n).yb ∘ₗ
        iteratedIotaRCochain A n :=
  rfl

@[simp]
theorem iteratedIotaRCochain_yb (A : BraidedAlgebra k V) (n : ℕ) (c : YBHTwoCochain k V) :
    (iteratedIotaRCochain A n c).yb = c.yb := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih]

/-- Iterated cohomology monomorphism
$\iota_R^{(n)} : H^2_{\mathrm{YBH}}(V, V) \to_k H^2_{\mathrm{YBH}}(V_{R^n}, V_{R^n})$ for every
$n \in \mathbb{N}$. -/
def iteratedIotaR (A : BraidedAlgebra k V) :
    (n : ℕ) → H2YBH A.mul A.yb →ₗ[k]
      H2YBH (A.iteratedBraidedMul n).mul (A.iteratedBraidedMul n).yb
  | 0 => LinearMap.id
  | n + 1 => iotaR (A.iteratedBraidedMul n) ∘ₗ iteratedIotaR A n

@[simp]
theorem iteratedIotaR_zero (A : BraidedAlgebra k V) :
    iteratedIotaR A 0 = LinearMap.id :=
  rfl

@[simp]
theorem iteratedIotaR_succ (A : BraidedAlgebra k V) (n : ℕ) :
    iteratedIotaR A (n + 1) = iotaR (A.iteratedBraidedMul n) ∘ₗ iteratedIotaR A n :=
  rfl

theorem iteratedIotaR_one (A : BraidedAlgebra k V) :
    iteratedIotaR A 1 = iotaR A :=
  LinearMap.comp_id (iotaR A)

/-- Injectivity of the iterated cohomology map $\iota_R^{(n)}$ for all $n \in \mathbb{N}$. -/
theorem iteratedIotaR_injective (A : BraidedAlgebra k V) :
    ∀ n : ℕ, Function.Injective (iteratedIotaR A n)
  | 0 => Function.injective_id
  | n + 1 => (iotaR_injective (A.iteratedBraidedMul n)).comp (iteratedIotaR_injective A n)

/-- Single-step non-triviality transfer from $H^2_{\mathrm{YBH}}(V, V)$ to
$H^2_{\mathrm{YBH}}(V_R, V_R)$. -/
theorem nontrivial_H2YBH_braidedMul (A : BraidedAlgebra k V) [Nontrivial (H2YBH A.mul A.yb)] :
    Nontrivial (H2YBH A.braidedMul.mul A.braidedMul.yb) :=
  (iotaR_injective A).nontrivial

/-- Corollary 4.2: if $H^2_{\mathrm{YBH}}(V, V) \neq 0$, then for every
$n \in \mathbb{N}$ (in particular for all $n > 0$),
$H^2_{\mathrm{YBH}}(V_{R^n}, V_{R^n}) \neq 0$. -/
theorem nontrivial_H2YBH_iteratedBraidedMul (A : BraidedAlgebra k V)
    [Nontrivial (H2YBH A.mul A.yb)] (n : ℕ) :
    Nontrivial (H2YBH (A.iteratedBraidedMul n).mul (A.iteratedBraidedMul n).yb) :=
  (iteratedIotaR_injective A n).nontrivial

/-- Elementwise form of Corollary 4.2: a non-zero cohomology class in $H^2_{\mathrm{YBH}}(V, V)$
maps to a non-zero cohomology class in $H^2_{\mathrm{YBH}}(V_{R^n}, V_{R^n})$ for every $n$. -/
theorem exists_ne_zero_H2YBH_iteratedBraidedMul (A : BraidedAlgebra k V)
    (h : ∃ c : H2YBH A.mul A.yb, c ≠ 0) (n : ℕ) :
    ∃ c' : H2YBH (A.iteratedBraidedMul n).mul (A.iteratedBraidedMul n).yb, c' ≠ 0 := by
  obtain ⟨c, hc⟩ := h
  refine ⟨iteratedIotaR A n c, fun h0 ↦ hc ?_⟩
  exact iteratedIotaR_injective A n (h0.trans (map_zero (iteratedIotaR A n)).symm)

end IteratedBraidedMul

section NonVacuityWitness

/-- Explicit Hochschild 2-cochain on `DualNumber k` deforming $\varepsilon^2 = 0$ toward
$\varepsilon^2 = \hbar$: $(a_1 + b_1 \varepsilon) \otimes (a_2 + b_2 \varepsilon) \mapsto
b_1 b_2 \cdot 1$. -/
def dualNumberDeformMul (k : Type*) [CommRing k] :
    T2 k (DualNumber k) →ₗ[k] DualNumber k :=
  Algebra.linearMap k (DualNumber k) ∘ₗ LinearMap.mul' k k ∘ₗ
    TensorProduct.map (TrivSqZeroExt.sndHom k k) (TrivSqZeroExt.sndHom k k)

@[simp]
theorem dualNumberDeformMul_tmul {k : Type*} [CommRing k] (x y : DualNumber k) :
    dualNumberDeformMul k (x ⊗ₜ[k] y) = algebraMap k (DualNumber k) (x.snd * y.snd) :=
  rfl

/-- Explicit Yang–Baxter Hochschild 2-cochain `(0, dualNumberDeformMul k)` on
`flipBraidedAlgebra k (DualNumber k)`. -/
def dualNumberDeformCochain (k : Type*) [CommRing k] : YBHTwoCochain k (DualNumber k) :=
  ⟨0, dualNumberDeformMul k⟩

theorem isYBHTwoCocycle_dualNumberDeformCochain (k : Type*) [CommRing k] :
    IsYBHTwoCocycle (flipBraidedAlgebra k (DualNumber k)).mul
      (flipBraidedAlgebra k (DualNumber k)).yb (dualNumberDeformCochain k) := by
  rw [isYBHTwoCocycle_iff_components]
  refine ⟨by simp [dualNumberDeformCochain], ?_, ?_, ?_⟩
  · apply ext3
    intro x y z
    simp [dualNumberDeformCochain, d2YI_mk]
  · apply ext3
    intro x y z
    simp [dualNumberDeformCochain, d2IY_mk]
  · apply ext3
    intro x y z
    simp only [dualNumberDeformCochain, d2H_apply_tmul, flipBraidedAlgebra_mul,
      LinearMap.mul'_apply, dualNumberDeformMul_tmul, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, mul_smul_comm, mul_one, LinearMap.zero_apply]
    ext
    · simp only [TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_smul,
        TrivSqZeroExt.fst_one, DualNumber.snd_mul, TrivSqZeroExt.fst_zero, smul_eq_mul]
      ring
    · simp only [TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_smul,
        TrivSqZeroExt.snd_one, TrivSqZeroExt.snd_zero, smul_eq_mul]
      ring

/-- Non-vacuity witness for Theorem 3.8, Theorem 4.1, and Corollary 4.2: over any nontrivial
commutative ring $k$, `A = flipBraidedAlgebra k (DualNumber k)` has non-zero multiplication,
non-identity Yang–Baxter operator, and non-trivial $H^2_{\mathrm{YBH}}(V_{R^n}, V_{R^n})$ for
all $n \in \mathbb{N}$. -/
theorem nontrivial_H2YBH_flipBraidedAlgebra_dualNumber (k : Type*) [CommRing k] [Nontrivial k] :
    let A := flipBraidedAlgebra k (DualNumber k);
    A.mul ≠ 0 ∧ A.yb ≠ LinearMap.id ∧ Nontrivial (H2YBH A.mul A.yb) ∧
      ∀ n : ℕ, Nontrivial (H2YBH (A.iteratedBraidedMul n).mul (A.iteratedBraidedMul n).yb) := by
  intro A
  have hmul : A.mul ≠ 0 := by
    intro h
    have h1 := congr_arg TrivSqZeroExt.fst
      (LinearMap.congr_fun h ((1 : DualNumber k) ⊗ₜ[k] (1 : DualNumber k)))
    simp [A] at h1
  have hyb : A.yb ≠ LinearMap.id := by
    intro h
    have h1 := LinearMap.congr_fun h ((1 : DualNumber k) ⊗ₜ[k] (DualNumber.eps : DualNumber k))
    let proj : DualNumber k →ₗ[k] DualNumber k →ₗ[k] k :=
      LinearMap.mk₂ k (fun x y ↦ x.fst * y.snd)
        (fun _ _ _ ↦ by simp [add_mul])
        (fun _ _ _ ↦ by simp [mul_assoc])
        (fun _ _ _ ↦ by simp [mul_add])
        (fun _ _ _ ↦ by simp [mul_left_comm])
    have h2 := congr_arg (TensorProduct.lift proj) h1
    simp [A, proj] at h2
  have hH2 : Nontrivial (H2YBH A.mul A.yb) := by
    let c : ybhTwoCocycles A.mul A.yb :=
      ⟨dualNumberDeformCochain k,
        (mem_ybhTwoCocycles_iff _ _ _).mpr (isYBHTwoCocycle_dualNumberDeformCochain k)⟩
    refine ⟨⟨H2YBH.mk c, 0, fun h0 ↦ ?_⟩⟩
    rw [H2YBH.mk_eq_zero_iff] at h0
    obtain ⟨f, hf⟩ := h0
    have hε := congr_arg
      (fun ψ : T2 k (DualNumber k) →ₗ[k] DualNumber k ↦
        (ψ ((DualNumber.eps : DualNumber k) ⊗ₜ[k] (DualNumber.eps : DualNumber k))).fst)
      (congr_arg YBHTwoCochain.mul hf)
    have heps_sq : (DualNumber.eps : DualNumber k) * DualNumber.eps = 0 := DualNumber.eps_mul_eps
    simp [c, A, dualNumberDeformCochain, heps_sq] at hε
  exact ⟨hmul, hyb, hH2,
    fun n ↦ @nontrivial_H2YBH_iteratedBraidedMul k (DualNumber k) _ _ _ A hH2 n⟩

end NonVacuityWitness

end Papers.arxiv_2305_04173

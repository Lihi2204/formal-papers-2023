module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masahiko Miyamoto, "Rationality of
   holomorphic vertex operator algebras", arXiv:2303.12268, https://arxiv.org/abs/2303.12268,
   DOI: https://doi.org/10.1016/j.jalgebra.2024.06.036. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Vertex.LocalSystem
public import PaperLib.Algebra.Vertex.Unitary.Basic
public import PaperLib.Algebra.Vertex.Unitary.Heisenberg
public import PaperLib.Algebra.Vertex.Unitary.LiDelta
public import Mathlib.LinearAlgebra.Eigenspace.Basic

import PaperLib.Algebra.Vertex.Borcherds.Basic
import PaperLib.Algebra.Vertex.Borcherds.LieQuotient

/-!
# Non-Split Extensions of Unitary CFT-Type Vertex Operator Algebras

Formalizes Section 2 of Masahiko Miyamoto, *"Rationality of holomorphic vertex operator algebras"*
(`arXiv:2303.12268`, DOI `10.1016/j.jalgebra.2024.06.036`): a unitary CFT-type VOA admitting a
non-split self-extension $0 \to V \to \tilde{V} \to V \to 0$ splits off a rank-$1$ Heisenberg
subalgebra $\langle w \rangle$ as $V \simeq \langle w \rangle \otimes \mathrm{Com}(\langle w
\rangle, V)$ and therefore cannot be holomorphic.

## Main declarations

- `sesquilinearOfBilin`, `isUnitary_sesquilinearOfBilin_iff`: Hermitian form $(u, v)_V =
  \langle u, \phi(v) \rangle$ from an invariant bilinear form and positivity unitarity criterion.
- `exists_section_iff_exists_isCompl_ker`, `exists_genEigenspace_preimage_vacuum`: splitting
  equivalence and existence of a vacuum preimage $\tilde{\mathbf{1}} \in \tilde{V}_{[0]}$.
- `extensionVector`, `extensionVector_ne_zero`, `extensionVector_mem_weight_one`,
  `ncoeff_zero_conformal_eq_zero_of_weight_one`, `extensionVector_locallyNilpotent`,
  `extensionVector_restrict_isNilpotent`, `nonSplit_extension_weight_one_nilpotent`:
  nonzero weight-$1$ vector $u = L(-1)\tilde{\mathbf{1}}$ with locally nilpotent $u_{(0)}$.
- `extensionVector_mem_center_weight_one`, `involution_extensionVector_properties`,
  `exists_heisenbergVector_of_nonSplit_extension`: centrality of $u, \phi(u)$ in $V_1$ and
  normalized Heisenberg vector $w \in \mathbb{C}(u - \phi(u)) \cup \mathbb{C}(u + \phi(u))$.
- `not_isHolomorphic_of_heisenberg`, `unitary_heisenberg_decomposition_of_nilpotent`,
  `unitary_nonSplit_extension_heisenberg_decomposition`, `not_isHolomorphic_of_nonSplit_extension`:
  vanishing $w_{(0)} = 0$, conformal splitting $\omega = \omega^1 + (\omega - \omega^1)$,
  tensor decomposition $\langle w \rangle \otimes_{\mathbb{C}} \mathrm{Com}(\langle w \rangle, V)
  \simeq_{\mathbb{C}} V$, and non-holomorphicity.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2303.12268`, Section 2,
lines 213–360):
- Definition 1 (lines 215–226): `TauCeti.FormalVertexAxioms.AntiLinearInvolution`, `IsUnitary`.
- Bilinear-to-Hermitian remark (lines 228–231): `sesquilinearOfBilin`,
  `isUnitary_sesquilinearOfBilin_iff`.
- Definition 2 (lines 237–246): `VertexAlgebra.IsVacuumLike`, `IsVacuumLike.toHom`.
- Proposition 1 (lines 258–305): `extensionVector`, `extensionVector_ne_zero`,
  `extensionVector_mem_weight_one`, `ncoeff_zero_conformal_eq_zero_of_weight_one`,
  `extensionVector_locallyNilpotent`, `extensionVector_restrict_isNilpotent`,
  `nonSplit_extension_weight_one_nilpotent`.
- Centrality & Heisenberg vector (lines 307–321): `extensionVector_mem_center_weight_one`,
  `involution_extensionVector_properties`, `exists_heisenbergVector_of_nonSplit_extension`.
- Proposition 2 (lines 324–359): `not_isHolomorphic_of_heisenberg`,
  `unitary_heisenberg_decomposition_of_nilpotent`,
  `unitary_nonSplit_extension_heisenberg_decomposition`, `not_isHolomorphic_of_nonSplit_extension`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_12268

open Finset PaperLib.Algebra.Vertex TauCeti VertexOperator
open PaperLib.Algebra.Vertex.FormalVertexAxioms (selfModule IsVertexSubalgebra)
open scoped DirectSum TensorProduct VertexOperator

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Hermitian Form from an Invariant Bilinear Form -/

section BilinearToUnitary

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The sesquilinear form `(u, v) ↦ B₀ u (φ v)` obtained by twisting a `ℂ`-bilinear form `B₀` by an
anti-linear involution `φ`. -/
def sesquilinearOfBilin {A : FormalVertexAxioms ℂ V} {ω : V} (φ : A.AntiLinearInvolution ω)
    (B₀ : V →ₗ[ℂ] V →ₗ[ℂ] ℂ) : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ where
  toFun u :=
    { toFun := fun v ↦ B₀ u (φ v)
      map_add' := fun x y ↦ by rw [φ.map_add, map_add]
      map_smul' := fun r x ↦ by rw [φ.map_smul, map_smul]; rfl }
  map_add' x y := LinearMap.ext fun v ↦ by simp
  map_smul' r x := LinearMap.ext fun v ↦ by simp

/-- Definitional equation for `sesquilinearOfBilin`. -/
lemma sesquilinearOfBilin_def {A : FormalVertexAxioms ℂ V} {ω : V} (φ : A.AntiLinearInvolution ω)
    (B₀ : V →ₗ[ℂ] V →ₗ[ℂ] ℂ) (u v : V) : sesquilinearOfBilin φ B₀ u v = B₀ u (φ v) := by rfl

/-- Evaluating `sesquilinearOfBilin φ B₀` at `(u, v)` yields `B₀ u (φ v)`. -/
@[simp, grind =] theorem sesquilinearOfBilin_apply {A : FormalVertexAxioms ℂ V} {ω : V}
    (φ : A.AntiLinearInvolution ω) (B₀ : V →ₗ[ℂ] V →ₗ[ℂ] ℂ) (u v : V) :
    sesquilinearOfBilin φ B₀ u v = B₀ u (φ v) := by rfl

/-- Given a `ℂ`-bilinear form `B₀` satisfying the bilinear invariance law with respect to
`(ω, weight)` and an anti-linear involution `φ`, the twisted sesquilinear form
`(u, v) ↦ B₀ u (φ v)` makes `A` unitary iff `B₀ v (φ v)` is real and strictly positive for all
`v ≠ 0`. -/
theorem isUnitary_sesquilinearOfBilin_iff {A : FormalVertexAxioms ℂ V} {ω : V}
    {weight : ℤ → Submodule ℂ V} (φ : A.AntiLinearInvolution ω) (B₀ : V →ₗ[ℂ] V →ₗ[ℂ] ℂ)
    (hinv : ∀ (k : ℤ) ⦃a : V⦄, a ∈ weight k → ∀ (n : ℤ) (u v : V),
      B₀ (∑ᶠ j : ℕ, (((-1 : ℂ) ^ k) / (j.factorial : ℂ)) •
          ((A.field (((A.virasoroMode ω 1) ^ j) a))[[2 * k - n - j - 2]]) u) v =
        B₀ u (((A.field a)[[n]]) v)) :
    A.IsUnitary ω weight φ (sesquilinearOfBilin φ B₀) ↔
      ∀ v : V, v ≠ 0 → (B₀ v (φ v)).im = 0 ∧ 0 < (B₀ v (φ v)).re := by
  refine ⟨fun hU v hv ↦ ⟨hU.im_self_eq_zero v, hU.posDef v hv⟩, fun hpos ↦ ?_⟩
  let B := sesquilinearOfBilin φ B₀
  have him : ∀ x : V, (B x x).im = 0 := fun x ↦ by
    rcases eq_or_ne x 0 with rfl | hx; · simp [B]
    · exact (hpos x hx).1
  refine ⟨fun u v ↦ ?_, fun v hv ↦ (hpos v hv).2, fun k a ha n u v ↦ ?_⟩
  · have h1 := him (u + v)
    have h2 := him (Complex.I • u + v)
    have h1' : (B u v).im + (B v u).im = 0 := by
      have hexp : B (u + v) (u + v) = B u u + B u v + (B v u + B v v) := by
        simp only [map_add, LinearMap.add_apply]; abel
      rw [hexp] at h1
      simpa only [Complex.add_im, him u, him v, zero_add, add_zero] using h1
    have h2' : (B u v).re - (B v u).re = 0 := by
      have hexp : B (Complex.I • u + v) (Complex.I • u + v) =
          B u u + Complex.I * B u v + (-Complex.I * B v u + B v v) := by
        simp only [map_add, map_smul, map_smulₛₗ, LinearMap.add_apply, LinearMap.smul_apply,
          smul_eq_mul, Complex.conj_I]
        ring_nf; simp only [Complex.I_sq]; ring
      rw [hexp] at h2
      simp only [Complex.add_im, Complex.mul_im, Complex.neg_im, Complex.I_re, Complex.I_im,
        him u, him v, zero_mul, one_mul, add_zero, zero_add, neg_mul] at h2
      linarith
    exact Complex.ext (by simp only [Complex.star_def, Complex.conj_re]; linarith)
      (by simp only [Complex.star_def, Complex.conj_im]; linarith)
  · simp only [sesquilinearOfBilin_apply]
    rw [hinv k ha n u (φ v), ← φ.involutive a, ← φ.map_ncoeff, φ.involutive]

end BilinearToUnitary

/-! ### 2. Splitting Equivalence and Generalized Eigenspace Vacuum Preimage -/

section GenEigenspacePreimage

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {A : FormalVertexAxioms ℂ V}
  {ω : V} {weight : ℤ → Submodule ℂ V}
  {M : Type*} [AddCommGroup M] [Module ℂ M] {W : FormalVertexModule A M}

/-- A surjective vertex module homomorphism `ψ : W → A.selfModule` admits a right-inverse section
if and only if `ker ψ` admits a complementary vertex submodule in `W`. -/
theorem exists_section_iff_exists_isCompl_ker {ψ : FormalVertexModuleHom W (selfModule A)}
    (hψ : Function.Surjective ψ) :
    (∃ s : FormalVertexModuleHom (selfModule A) W,
        ψ.comp s = FormalVertexModuleHom.id (selfModule A)) ↔
      ∃ U : Submodule ℂ M, W.IsSubmodule U ∧ IsCompl (LinearMap.ker ψ.toLinearMap) U := by
  constructor
  · rintro ⟨s, hs⟩
    have hψs : ∀ v : V, ψ (s v) = v := fun v ↦ by
      simpa [FormalVertexModuleHom.comp_apply, FormalVertexModuleHom.id_apply] using
        DFunLike.congr_fun hs v
    refine ⟨LinearMap.range s.toLinearMap, s.isSubmodule_range, ?_, ?_⟩
    · rw [Submodule.disjoint_def]; rintro _ hx ⟨v, rfl⟩
      rw [LinearMap.mem_ker, FormalVertexModuleHom.coe_toLinearMap,
        FormalVertexModuleHom.coe_toLinearMap, hψs] at hx
      simp [hx]
    · rw [codisjoint_iff, eq_top_iff]; intro x _
      rw [show x = (x - s (ψ x)) + s (ψ x) by abel]
      refine Submodule.add_mem_sup ?_ ⟨ψ x, rfl⟩
      rw [LinearMap.mem_ker, FormalVertexModuleHom.coe_toLinearMap, map_sub, hψs, sub_self]
  · rintro ⟨U, hU, hC⟩
    let f : FormalVertexModuleHom hU.submodule (selfModule A) := ψ.comp hU.subtypeHom
    have hf : ∀ u : U, f u = ψ u.1 := fun u ↦ by
      rw [FormalVertexModuleHom.comp_apply, hU.subtypeHom_apply]
    have hbij : Function.Bijective f := by
      refine ⟨fun u₁ u₂ h ↦ Subtype.ext ?_, fun v ↦ ?_⟩
      · have hker : u₁.1 - u₂.1 ∈ LinearMap.ker ψ.toLinearMap := by
          rw [LinearMap.mem_ker, FormalVertexModuleHom.coe_toLinearMap, map_sub, sub_eq_zero]
          simpa [hf] using h
        have hmem : u₁.1 - u₂.1 ∈ LinearMap.ker ψ.toLinearMap ⊓ U := ⟨hker, U.sub_mem u₁.2 u₂.2⟩
        rw [hC.inf_eq_bot, Submodule.mem_bot, sub_eq_zero] at hmem; exact hmem
      · obtain ⟨x, rfl⟩ := hψ v
        have hx : x ∈ LinearMap.ker ψ.toLinearMap ⊔ U := by rw [hC.sup_eq_top]; trivial
        obtain ⟨k, hk, u, hu, rfl⟩ := Submodule.mem_sup.mp hx
        refine ⟨⟨u, hu⟩, ?_⟩
        rw [LinearMap.mem_ker, FormalVertexModuleHom.coe_toLinearMap] at hk
        rw [hf, map_add, hk, zero_add]
    let e := FormalVertexModuleEquiv.ofBijective f hbij
    refine ⟨hU.subtypeHom.comp e.symm.toFormalVertexModuleHom, ?_⟩
    ext v
    rw [FormalVertexModuleHom.comp_apply, FormalVertexModuleHom.comp_apply,
      FormalVertexModuleHom.id_apply, FormalVertexModuleEquiv.coe_toFormalVertexModuleHom,
      hU.subtypeHom_apply, ← hf, FormalVertexModuleEquiv.apply_ofBijective_symm_apply]

private lemma ncoeff_one_eq_virasoroMode_zero (v : V) :
    ((A.field ω)[[1]]) v = A.virasoroMode ω 0 v := by rw [A.virasoroMode_apply, zero_add]

private lemma coe_ncoeff_equiv_symm {ψ : FormalVertexModuleHom W (selfModule A)}
    (eW : FormalVertexModuleEquiv ψ.isSubmodule_ker.submodule (selfModule A))
    (a : V) (n : ℤ) (v : V) :
    ((W.field a)[[n]]) (eW.symm v).1 = (eW.symm (((A.field a)[[n]]) v)).1 := by
  simpa [FormalVertexAxioms.selfModule_field] using
    (congrArg Subtype.val (eW.symm.map_ncoeff a n v)).symm

private lemma ncoeff_one_conformal_mem_ker (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight)
    {ψ : FormalVertexModuleHom W (selfModule A)} {x : M} (hx : ψ x = A.vacuum) :
    ((W.field ω)[[1]]) x ∈ LinearMap.ker ψ.toLinearMap := by
  rw [LinearMap.mem_ker, FormalVertexModuleHom.coe_toLinearMap, ψ.map_ncoeff, hx,
    FormalVertexAxioms.selfModule_field, ncoeff_one_eq_virasoroMode_zero, hgr.L0_vacuum]

/-- For any grading-restricted complex VOA `(A, ω, weight)` and any extension
`0 → V ≃ ker ψ → W →[ψ] V → 0` with `ψ` surjective, there exists a preimage `v₁` of `A.vacuum`
lying in `Module.End.maxGenEigenspace ((W.field ω)[[1]]) 0` (annihilated by `L(0)^2`). -/
theorem exists_genEigenspace_preimage_vacuum
    (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight)
    {ψ : FormalVertexModuleHom W (selfModule A)} (hψ : Function.Surjective ψ)
    (eW : FormalVertexModuleEquiv ψ.isSubmodule_ker.submodule (selfModule A)) :
    ∃ v₁ : M, v₁ ∈ Module.End.maxGenEigenspace ((W.field ω)[[1]]) 0 ∧ ψ v₁ = A.vacuum := by
  classical
  obtain ⟨x, hx⟩ := hψ A.vacuum
  let _ : DirectSum.Decomposition weight := hgr.isInternal.chooseDecomposition
  have hxK := ncoeff_one_conformal_mem_ker hgr hx
  let y : V := eW ⟨((W.field ω)[[1]]) x, hxK⟩
  let d := DirectSum.decomposeLinearEquiv weight y
  let v₁ : M := x - ∑ n ∈ d.support.erase 0, (n : ℂ)⁻¹ • (eW.symm (d n : V)).1
  have hψ_symm : ∀ z : V, ψ (eW.symm z).1 = 0 := fun z ↦ (eW.symm z).2
  have hL0_symm : ∀ (n : ℤ) {z : V}, z ∈ weight n →
      ((W.field ω)[[1]]) (eW.symm z).1 = (n : ℂ) • (eW.symm z).1 := fun n {z} hz ↦ by
    rw [coe_ncoeff_equiv_symm eW ω 1 z, ncoeff_one_eq_virasoroMode_zero, hgr.eigenspace n hz,
      map_smul, Submodule.coe_smul]
  have hy_sum : y = ∑ n ∈ d.support, (d n : V) := by
    have hcoe := (DirectSum.decomposeLinearEquiv weight).symm_apply_apply y
    rw [DirectSum.decomposeLinearEquiv_symm_apply] at hcoe
    change DirectSum.coeAddMonoidHom weight d = y at hcoe
    rw [DirectSum.coeAddMonoidHom_eq_dfinsuppSum, DFinsupp.sum] at hcoe; exact hcoe.symm
  have hx_eq : ((W.field ω)[[1]]) x = ∑ n ∈ d.support, (eW.symm (d n : V)).1 := by
    have h1 : (eW.symm y).1 = ((W.field ω)[[1]]) x :=
      congrArg Subtype.val (eW.symm_apply_apply ⟨((W.field ω)[[1]]) x, hxK⟩)
    rw [← h1, hy_sum, map_sum, Submodule.coe_sum]
  have hL0_v₁ : ((W.field ω)[[1]]) v₁ = (eW.symm (d 0 : V)).1 := by
    have hsum : ((W.field ω)[[1]]) (∑ n ∈ d.support.erase 0, (n : ℂ)⁻¹ • (eW.symm (d n : V)).1) =
        ∑ n ∈ d.support.erase 0, (eW.symm (d n : V)).1 := by
      rw [map_sum]; refine sum_congr rfl fun n hn ↦ ?_
      rw [map_smul, hL0_symm n (d n).2, inv_smul_smul₀ (Int.cast_ne_zero.mpr (mem_erase.mp hn).1)]
    rw [map_sub, hsum, hx_eq]
    by_cases h0 : (0 : ℤ) ∈ d.support
    · rw [← add_sum_erase _ _ h0, add_sub_cancel_right]
    · rw [erase_eq_of_notMem h0, sub_self, DFinsupp.notMem_support_iff.mp h0, Submodule.coe_zero,
        map_zero, Submodule.coe_zero]
  refine ⟨v₁, (Module.End.mem_maxGenEigenspace _ _ _).mpr ⟨2, ?_⟩, ?_⟩
  · simp only [zero_smul, sub_zero, pow_two, mul_apply_eq_comp, hL0_v₁, hL0_symm 0 (d 0).2,
      Int.cast_zero, zero_smul]
  · simp only [v₁, map_sub, map_sum, map_smul, hψ_symm, smul_zero, sum_const_zero, sub_zero, hx]

end GenEigenspacePreimage

/-! ### 3. Non-Split Extensions and Local Nilpotency -/

section NonSplitExtension

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {A : FormalVertexAxioms ℂ V}
  {ω : V} {c : ℂ} {weight : ℤ → Submodule ℂ V}
  {M : Type*} [AddCommGroup M] [Module ℂ M] {W : FormalVertexModule A M}

/-- If `ψ v₁ = A.vacuum`, then `((W.field ω)[[0]]) v₁` belongs to `ker ψ`. -/
theorem ncoeff_zero_conformal_mem_ker (ω : V) {ψ : FormalVertexModuleHom W (selfModule A)}
    {v₁ : M} (hv₁ : ψ v₁ = A.vacuum) : ((W.field ω)[[0]]) v₁ ∈ LinearMap.ker ψ.toLinearMap := by
  rw [LinearMap.mem_ker, FormalVertexModuleHom.coe_toLinearMap, ψ.map_ncoeff, hv₁,
    FormalVertexAxioms.selfModule_field, A.ncoeff_field_apply_vacuum_of_nonneg ω 0 le_rfl]

/-- The vector `u ∈ V` extracted from a vacuum preimage `v₁ : M` in a self-extension
`0 → V ≃ ker ψ → W →[ψ] V → 0` by applying `((W.field ω)[[0]])` and identifying `ker ψ ≃ V`. -/
def extensionVector (ω : V) {ψ : FormalVertexModuleHom W (selfModule A)}
    (eW : FormalVertexModuleEquiv ψ.isSubmodule_ker.submodule (selfModule A))
    {v₁ : M} (hv₁ : ψ v₁ = A.vacuum) : V :=
  eW ⟨((W.field ω)[[0]]) v₁, ncoeff_zero_conformal_mem_ker ω hv₁⟩

/-- Definitional equation for `extensionVector`. -/
lemma extensionVector_def (ω : V) {ψ : FormalVertexModuleHom W (selfModule A)}
    (eW : FormalVertexModuleEquiv ψ.isSubmodule_ker.submodule (selfModule A))
    {v₁ : M} (hv₁ : ψ v₁ = A.vacuum) :
    extensionVector ω eW hv₁ = eW ⟨((W.field ω)[[0]]) v₁, ncoeff_zero_conformal_mem_ker ω hv₁⟩ :=
  by rfl

private lemma coe_symm_extensionVector (ω : V) {ψ : FormalVertexModuleHom W (selfModule A)}
    (eW : FormalVertexModuleEquiv ψ.isSubmodule_ker.submodule (selfModule A))
    {v₁ : M} (hv₁ : ψ v₁ = A.vacuum) :
    (eW.symm (extensionVector ω eW hv₁)).1 = ((W.field ω)[[0]]) v₁ :=
  congrArg Subtype.val (eW.symm_apply_apply ⟨((W.field ω)[[0]]) v₁, _⟩)

private lemma virasoroMode_zero_eq_zero_of_pow_eq_zero
    (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight) :
    ∀ (m : ℕ) {z : V}, ((A.virasoroMode ω 0) ^ m) z = 0 → A.virasoroMode ω 0 z = 0 := by
  let L0 := A.virasoroMode ω 0
  have hsq : ∀ y : V, L0 (L0 y) = 0 → L0 y = 0 := by
    intro y hy
    let _ : DirectSum.Decomposition weight := hgr.isInternal.chooseDecomposition
    have hdec : ∀ (x : V) (n : ℤ), (DirectSum.decomposeLinearEquiv weight (L0 x) n : V) =
        (n : ℂ) • (DirectSum.decomposeLinearEquiv weight x n : V) := fun x n ↦
      DirectSum.Decomposition.inductionOn (ℳ := weight) (motive := fun z ↦
        (DirectSum.decomposeLinearEquiv weight (L0 z) n : V) =
          (n : ℂ) • (DirectSum.decomposeLinearEquiv weight z n : V)) (by simp)
        (fun {i} z ↦ by
          rw [hgr.eigenspace i z.2, map_smul, DirectSum.decomposeLinearEquiv_apply_coe weight i z]
          by_cases hin : i = n
          · subst hin
            rw [DirectSum.smul_apply, DirectSum.lof_eq_of, DirectSum.of_eq_same, Submodule.coe_smul]
          · rw [DirectSum.smul_apply, DirectSum.lof_eq_of,
              DirectSum.of_eq_of_ne _ _ _ (Ne.symm hin), smul_zero, Submodule.coe_zero, smul_zero])
        (fun _ _ hz₁ hz₂ ↦ by simp [map_add, hz₁, hz₂, smul_add]) x
    apply (DirectSum.decomposeLinearEquiv weight).injective; ext n : 1; apply Subtype.ext
    rw [map_zero, DirectSum.zero_apply, Submodule.coe_zero, hdec y n]
    have h2 : (DirectSum.decomposeLinearEquiv weight (L0 (L0 y)) n : V) = 0 := by
      rw [hy, map_zero, DirectSum.zero_apply, Submodule.coe_zero]
    rw [hdec (L0 y) n, hdec y n, smul_smul] at h2
    by_cases hn : n = 0; · subst hn; simp
    · rw [(smul_eq_zero.mp h2).resolve_left
        (mul_ne_zero (Int.cast_ne_zero.mpr hn) (Int.cast_ne_zero.mpr hn)), smul_zero]
  intro m; induction m with
  | zero => intro z hz; simp at hz; simp [hz]
  | succ m ih =>
    rcases m with _ | m; · intro z hz; simpa using hz
    · intro z hz; exact hsq z (ih (by rwa [← mul_apply_eq_comp, ← pow_succ]))

private lemma ncoeff_zero_ncoeff_one_conformal_eq_zero
    (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight)
      (hcft : VertexAlgebra.IsCftType A weight)
    {ψ : FormalVertexModuleHom W (selfModule A)}
    (eW : FormalVertexModuleEquiv ψ.isSubmodule_ker.submodule (selfModule A))
    {v₁ : M} (hv₁_gen : v₁ ∈ Module.End.maxGenEigenspace ((W.field ω)[[1]]) 0)
    (hv₁_vac : ψ v₁ = A.vacuum) (a : V) :
    ((W.field a)[[0]]) (((W.field ω)[[1]]) v₁) = 0 := by
  obtain ⟨_, _, hwt0⟩ := VertexAlgebra.isCftType_iff.mp hcft
  let x : LinearMap.ker ψ.toLinearMap :=
    ⟨((W.field ω)[[1]]) v₁, ncoeff_one_conformal_mem_ker hgr hv₁_vac⟩
  obtain ⟨m, hm⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp hv₁_gen
  simp only [zero_smul, sub_zero] at hm
  have hx_wt0 : eW x ∈ weight 0 := by
    cases m with
    | zero =>
      simp only [pow_zero, one_apply_eq_self] at hm
      rw [show x = 0 from Subtype.ext (by simp [x, hm]), map_zero]; exact (weight 0).zero_mem
    | succ m' =>
      have hpow : ∀ k : ℕ, ∃ y : LinearMap.ker ψ.toLinearMap,
          y.1 = (((W.field ω)[[1]]) ^ k) x.1 ∧ eW y = ((A.virasoroMode ω 0) ^ k) (eW x) := by
        intro k; induction k with
        | zero => exact ⟨x, rfl, rfl⟩
        | succ k ih =>
          obtain ⟨y, hy1, hy2⟩ := ih
          refine ⟨((ψ.isSubmodule_ker.submodule.field ω)[[1]]) y,
            by rw [FormalVertexModule.IsSubmodule.coe_ncoeff_submodule_field_apply, hy1,
              pow_succ', mul_apply_eq_comp],
            by rw [eW.map_ncoeff, hy2, FormalVertexAxioms.selfModule_field,
              ncoeff_one_eq_virasoroMode_zero, pow_succ', mul_apply_eq_comp]⟩
      obtain ⟨y, hy1, hy2⟩ := hpow m'
      have hy0 : y = 0 := Subtype.ext (by
        rw [hy1, show x.1 = ((W.field ω)[[1]]) v₁ from rfl, ← mul_apply_eq_comp, ← pow_succ]
        exact hm)
      rw [hy0, map_zero] at hy2
      exact (hgr.mem_weight_iff 0 (eW x)).mpr
        (by simpa using virasoroMode_zero_eq_zero_of_pow_eq_zero hgr m' hy2.symm)
  rw [hwt0, Submodule.mem_span_singleton] at hx_wt0
  obtain ⟨r, hr⟩ := hx_wt0
  have hx_eq : ((W.field ω)[[1]]) v₁ = r • (eW.symm A.vacuum).1 :=
    congrArg Subtype.val (eW.injective (by simp [hr]) : x = r • eW.symm A.vacuum)
  rw [hx_eq, map_smul, coe_ncoeff_equiv_symm eW a 0 A.vacuum,
    A.ncoeff_field_apply_vacuum_of_nonneg a 0 le_rfl, map_zero, Submodule.coe_zero, smul_zero]

/-- In a non-split self-extension `0 → V ≃ ker ψ → W →[ψ] V → 0`, the vector
`extensionVector ω eW hv₁` is nonzero (otherwise `v₁` is vacuum-like and splits `ψ`). -/
theorem extensionVector_ne_zero (hω : A.IsConformalVector ω c)
    {ψ : FormalVertexModuleHom W (selfModule A)}
    (eW : FormalVertexModuleEquiv ψ.isSubmodule_ker.submodule (selfModule A))
    (hns : ¬ ∃ s : FormalVertexModuleHom (selfModule A) W,
      ψ.comp s = FormalVertexModuleHom.id (selfModule A))
    {v₁ : M} (hv₁ : ψ v₁ = A.vacuum) : extensionVector ω eW hv₁ ≠ 0 := by
  intro hu0
  have hv₁_vl : VertexAlgebra.IsVacuumLike W ω v₁ := by
    rw [VertexAlgebra.isVacuumLike_iff]
    exact congrArg Subtype.val (eW.injective (by rw [map_zero]; exact hu0) :
      (⟨((W.field ω)[[0]]) v₁, ncoeff_zero_conformal_mem_ker ω hv₁⟩ :
        LinearMap.ker ψ.toLinearMap) = 0)
  exact hns ⟨hv₁_vl.toHom hω, hv₁_vl.comp_toHom_eq_id hω ψ hv₁⟩

/-- In a CFT-type VOA, `extensionVector ω eW hv₁_vac` lies in `weight 1` whenever `v₁` lies in the
generalized `0`-eigenspace of `L(0)`. -/
theorem extensionVector_mem_weight_one (hω : A.IsConformalVector ω c)
    (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight)
      (hcft : VertexAlgebra.IsCftType A weight)
    {ψ : FormalVertexModuleHom W (selfModule A)}
    (eW : FormalVertexModuleEquiv ψ.isSubmodule_ker.submodule (selfModule A))
    {v₁ : M} (hv₁_gen : v₁ ∈ Module.End.maxGenEigenspace ((W.field ω)[[1]]) 0)
    (hv₁_vac : ψ v₁ = A.vacuum) : extensionVector ω eW hv₁_vac ∈ weight 1 := by
  rw [hgr.mem_weight_iff, Int.cast_one, one_smul]
  apply eW.symm.injective; apply Subtype.ext
  change (eW.symm (A.virasoroMode ω 0 (extensionVector ω eW hv₁_vac))).1 =
    (eW.symm (extensionVector ω eW hv₁_vac)).1
  rw [← ncoeff_one_eq_virasoroMode_zero,
    ← coe_ncoeff_equiv_symm eW ω 1 (extensionVector ω eW hv₁_vac),
    coe_symm_extensionVector ω eW hv₁_vac]
  have hcomm := LinearMap.congr_fun (W.lie_ncoeff_zero ω ω 1) v₁
  rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
    hω.ncoeff_zero_eq_translation, W.ncoeff_field_translation,
    show (1 : ℤ) - 1 = 0 by omega, LinearMap.smul_apply, neg_one_smul,
    ncoeff_zero_ncoeff_one_conformal_eq_zero hgr hcft eW hv₁_gen hv₁_vac ω, zero_sub] at hcomm
  exact neg_inj.mp hcomm

/-- For any homogeneous `ρ ∈ weight n`, `ρ_{(0)} u = A.translation y` for some
`y ∈ weight (n - 1)` where `u = extensionVector ω eW hv₁_vac`. -/
theorem ncoeff_zero_extensionVector_eq_translation (hω : A.IsConformalVector ω c)
    (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight)
      (hcft : VertexAlgebra.IsCftType A weight)
    {ψ : FormalVertexModuleHom W (selfModule A)}
    (eW : FormalVertexModuleEquiv ψ.isSubmodule_ker.submodule (selfModule A))
    {v₁ : M} (hv₁_gen : v₁ ∈ Module.End.maxGenEigenspace ((W.field ω)[[1]]) 0)
    (hv₁_vac : ψ v₁ = A.vacuum) {n : ℤ} {ρ : V} (hρ : ρ ∈ weight n) :
    ∃ y ∈ weight (n - 1),
      ((A.field ρ)[[0]]) (extensionVector ω eW hv₁_vac) = A.translation y := by
  have hρK : ((W.field ρ)[[0]]) v₁ ∈ LinearMap.ker ψ.toLinearMap := by
    rw [LinearMap.mem_ker, FormalVertexModuleHom.coe_toLinearMap, ψ.map_ncoeff, hv₁_vac,
      FormalVertexAxioms.selfModule_field, A.ncoeff_field_apply_vacuum_of_nonneg ρ 0 le_rfl]
  let y : V := eW ⟨((W.field ρ)[[0]]) v₁, hρK⟩
  have hy_coe : (eW.symm y).1 = ((W.field ρ)[[0]]) v₁ :=
    congrArg Subtype.val (eW.symm_apply_apply ⟨((W.field ρ)[[0]]) v₁, hρK⟩)
  have hy_wt : y ∈ weight (n - 1) := by
    rw [hgr.mem_weight_iff]; apply eW.symm.injective; apply Subtype.ext
    change (eW.symm (A.virasoroMode ω 0 y)).1 = (eW.symm (((n - 1 : ℤ) : ℂ) • y)).1
    rw [← ncoeff_one_eq_virasoroMode_zero, ← coe_ncoeff_equiv_symm eW ω 1 y, hy_coe, map_smul,
      Submodule.coe_smul, hy_coe]
    have hcomm := LinearMap.congr_fun (W.lie_ncoeff_natCast ω ρ 1 0) v₁
    rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, Nat.cast_one,
      ncoeff_zero_ncoeff_one_conformal_eq_zero hgr hcft eW hv₁_gen hv₁_vac ρ, sub_zero,
      LinearMap.sum_apply, sum_range_succ, sum_range_one] at hcomm
    simp only [Nat.cast_zero, Nat.cast_one, Nat.choose_zero_right, Nat.choose_self, one_smul,
      add_zero, sub_zero, sub_self, hω.ncoeff_zero_eq_translation, W.ncoeff_field_translation,
      neg_one_smul, LinearMap.neg_apply] at hcomm
    rw [ncoeff_one_eq_virasoroMode_zero, hgr.eigenspace n hρ, map_smul, map_smul, Pi.smul_apply,
      LinearMap.smul_apply] at hcomm
    rw [hcomm, Int.cast_sub, Int.cast_one, sub_smul, one_smul]; abel
  refine ⟨y, hy_wt, ?_⟩
  apply eW.symm.injective; apply Subtype.ext
  change (eW.symm (((A.field ρ)[[0]]) (extensionVector ω eW hv₁_vac))).1 =
    (eW.symm (A.translation y)).1
  rw [← hω.ncoeff_zero_eq_translation,
    ← coe_ncoeff_equiv_symm eW ρ 0 (extensionVector ω eW hv₁_vac),
    ← coe_ncoeff_equiv_symm eW ω 0 y, coe_symm_extensionVector ω eW hv₁_vac, hy_coe]
  have hcomm := W.ncoeff_zero_ncoeff_apply ω ρ v₁ 0
  rw [hω.ncoeff_zero_eq_translation, W.ncoeff_zero_field_translation, LinearMap.zero_apply,
    zero_add] at hcomm
  exact hcomm.symm

private lemma ncoeff_zero_pow_ncoeff_apply (u a b : V) (k : ℤ) (m : ℕ) :
    (((A.field u)[[0]]) ^ m) (((A.field a)[[k]]) b) =
      ∑ j ∈ range (m + 1), m.choose j •
        ((A.field ((((A.field u)[[0]]) ^ (m - j)) a))[[k]]) ((((A.field u)[[0]]) ^ j) b) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_sum]
    have hsplit : ∀ j ∈ range (m + 1),
        ((A.field u)[[0]]) (m.choose j •
          ((A.field ((((A.field u)[[0]]) ^ (m - j)) a))[[k]]) ((((A.field u)[[0]]) ^ j) b)) =
        m.choose j • ((A.field ((((A.field u)[[0]]) ^ (m + 1 - j)) a))[[k]])
            ((((A.field u)[[0]]) ^ j) b) +
        m.choose j • ((A.field ((((A.field u)[[0]]) ^ (m - j)) a))[[k]])
            ((((A.field u)[[0]]) ^ (j + 1)) b) := fun j hj ↦ by
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
      rw [map_nsmul, A.ncoeff_zero_ncoeff_apply, nsmul_add,
        show m + 1 - j = (m - j) + 1 by omega, pow_succ', mul_apply_eq_comp,
        pow_succ' ((A.field u)[[0]]) j, mul_apply_eq_comp]
    rw [sum_congr rfl hsplit, sum_add_distrib, sum_range_succ' (f := fun j ↦
        m.choose j • ((A.field ((((A.field u)[[0]]) ^ (m + 1 - j)) a))[[k]])
          ((((A.field u)[[0]]) ^ j) b)),
      sum_range_succ (f := fun j ↦ m.choose j • ((A.field ((((A.field u)[[0]]) ^ (m - j)) a))[[k]])
        ((((A.field u)[[0]]) ^ (j + 1)) b)), sum_range_succ', sum_range_succ]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.sub_zero, Nat.sub_self,
      Nat.add_sub_add_right]
    have hmid : (∑ x ∈ range m, m.choose (x + 1) •
          ((A.field ((((A.field u)[[0]]) ^ (m - x)) a))[[k]]) ((((A.field u)[[0]]) ^ (x + 1)) b)) +
        (∑ x ∈ range m, m.choose x •
          ((A.field ((((A.field u)[[0]]) ^ (m - x)) a))[[k]]) ((((A.field u)[[0]]) ^ (x + 1)) b)) =
        ∑ x ∈ range m, (m + 1).choose (x + 1) •
          ((A.field ((((A.field u)[[0]]) ^ (m - x)) a))[[k]])
            ((((A.field u)[[0]]) ^ (x + 1)) b) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun x _ ↦ by
        rw [← add_smul, add_comm (m.choose (x + 1)), ← Nat.choose_succ_succ]
    rw [← hmid]; abel

/-- In a CFT-type VOA, the `0`-mode of any weight-`1` vector annihilates the conformal vector
`ω`. -/
theorem ncoeff_zero_conformal_eq_zero_of_weight_one (hω : A.IsConformalVector ω c)
    (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight)
      (hcft : VertexAlgebra.IsCftType A weight)
    {u : V} (hu : u ∈ weight 1) : ((A.field u)[[0]]) ω = 0 := by
  obtain ⟨_, hneg, hwt0⟩ := VertexAlgebra.isCftType_iff.mp hcft
  have hω_wt : ω ∈ weight 2 := by
    rw [hgr.mem_weight_iff, A.virasoroMode_apply, show (0 : ℤ) + 1 = 1 by omega]
    simpa using hω.ncoeff_one_apply_self
  have htrunc : ∀ j : ℕ, 3 ≤ j → ((A.field ω)[[(0 : ℤ) + j]]) u = 0 := fun j hj ↦ by
    have hm := hgr.ncoeff_mem ((0 : ℤ) + j) hω_wt hu
    rwa [show (2 : ℤ) + 1 - (0 + j) - 1 = 2 - j by omega, hneg (2 - j) (by omega),
      Submodule.mem_bot] at hm
  rw [A.ncoeff_apply_eq_sum_translation_pow u ω 0 htrunc, sum_range_succ, sum_range_succ,
    sum_range_one]
  have h2 : A.translation (((A.field ω)[[2]]) u) = 0 := by
    have hm := hgr.ncoeff_mem 2 hω_wt hu
    rw [show (2 : ℤ) + 1 - 2 - 1 = 0 by omega, hwt0, Submodule.mem_span_singleton] at hm
    obtain ⟨r, hr⟩ := hm; rw [← hr, map_smul, A.translation_vacuum, smul_zero]
  have hL0 : ((A.field ω)[[1]]) u = u := by simpa [A.virasoroMode_apply] using hgr.eigenspace 1 hu
  have h2pow : ((2 : ℤ).negOnePow : ℤ) = 1 := by decide
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_add, Nat.factorial_zero,
    Nat.factorial_one, inv_one, map_one, pow_zero, pow_one, pow_two, one_apply_eq_self, one_smul,
    mul_apply_eq_comp, h2, map_zero, smul_zero, add_zero, hω.ncoeff_zero_eq_translation, hL0,
    Int.negOnePow_one, Units.val_neg, Units.val_one, neg_one_smul]
  rw [show (1 : ℤ) + 1 = 2 by omega, h2pow, one_smul, neg_add_cancel]

/-- The `0`-mode of `u = extensionVector ω eW hv₁_vac` acts locally nilpotently on `V`. -/
theorem extensionVector_locallyNilpotent (hω : A.IsConformalVector ω c)
    (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight)
      (hcft : VertexAlgebra.IsCftType A weight)
    {ψ : FormalVertexModuleHom W (selfModule A)}
    (eW : FormalVertexModuleEquiv ψ.isSubmodule_ker.submodule (selfModule A))
    {v₁ : M} (hv₁_gen : v₁ ∈ Module.End.maxGenEigenspace ((W.field ω)[[1]]) 0)
    (hv₁_vac : ψ v₁ = A.vacuum) :
    ∀ v : V, ∃ m : ℕ, (((A.field (extensionVector ω eW hv₁_vac))[[0]]) ^ m) v = 0 := by
  obtain ⟨_, hneg, _⟩ := VertexAlgebra.isCftType_iff.mp hcft
  let u : V := extensionVector ω eW hv₁_vac
  have hu_wt : u ∈ weight 1 := extensionVector_mem_weight_one hω hgr hcft eW hv₁_gen hv₁_vac
  have hpow_ge : ∀ {v : V} {m k : ℕ}, (((A.field u)[[0]]) ^ m) v = 0 → m ≤ k →
      (((A.field u)[[0]]) ^ k) v = 0 := fun {v m k} hm hmk ↦ by
    rw [show k = (k - m) + m by omega, pow_add, mul_apply_eq_comp, hm, map_zero]
  let P : Submodule ℂ V :=
    { carrier := { v : V | ∃ m : ℕ, (((A.field u)[[0]]) ^ m) v = 0 }
      zero_mem' := ⟨0, rfl⟩
      add_mem' := fun {a b} ⟨p, hp⟩ ⟨q, hq⟩ ↦ ⟨max p q, by
        rw [map_add, hpow_ge hp (le_max_left p q), hpow_ge hq (le_max_right p q), add_zero]⟩
      smul_mem' := fun r {a} ⟨p, hp⟩ ↦ ⟨p, by rw [map_smul, hp, smul_zero]⟩ }
  have hP_sub : IsVertexSubalgebra A P := by
    rw [FormalVertexAxioms.isVertexSubalgebra_iff]
    refine ⟨⟨1, by simp [A.ncoeff_field_apply_vacuum_of_nonneg u 0 le_rfl]⟩,
      fun a ⟨p, hp⟩ b ⟨q, hq⟩ k ↦ ⟨p + q, ?_⟩⟩
    rw [ncoeff_zero_pow_ncoeff_apply]; refine sum_eq_zero fun j _ ↦ ?_
    by_cases hj : q ≤ j
    · rw [hpow_ge hq hj, map_zero, smul_zero]
    · rw [hpow_ge hp (by omega), map_zero, map_zero, Pi.zero_apply, LinearMap.zero_apply, smul_zero]
  have hP_trans_pow : ∀ (k : ℕ) {x : V}, x ∈ P → (A.translation ^ k) x ∈ P := fun k ↦ by
    induction k with
    | zero => intro x hx; simpa using hx
    | succ k ih =>
      intro x hx; rw [pow_succ', mul_apply_eq_comp]; exact hP_sub.translation_mem (ih hx)
  have hwt_le : ∀ n : ℕ, weight (n : ℤ) ≤ P := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro ρ hρ
      suffices huρ : ((A.field u)[[0]]) ρ ∈ P by
        obtain ⟨m, hm⟩ := huρ; exact ⟨m + 1, by rwa [pow_succ, mul_apply_eq_comp]⟩
      have htrunc : ∀ j : ℕ, n + 1 ≤ j → ((A.field ρ)[[(0 : ℤ) + j]]) u = 0 := fun j hj ↦ by
        have hm := hgr.ncoeff_mem ((0 : ℤ) + j) hρ hu_wt
        rwa [show (n : ℤ) + 1 - (0 + j) - 1 = (n : ℤ) - j by omega,
          hneg ((n : ℤ) - j) (by omega), Submodule.mem_bot] at hm
      rw [A.ncoeff_apply_eq_sum_translation_pow u ρ 0 htrunc, sum_range_succ']
      refine P.add_mem (Submodule.sum_mem P fun k hk ↦ ?_) ?_
      · have hkn : k < n := mem_range.mp hk
        have hm := hgr.ncoeff_mem ((0 : ℤ) + ((k + 1 : ℕ) : ℤ)) hρ hu_wt
        rw [show (n : ℤ) + 1 - (0 + ((k + 1 : ℕ) : ℤ)) - 1 = ((n - (k + 1) : ℕ) : ℤ) by omega]
          at hm
        exact zsmul_mem (P.smul_mem _ (hP_trans_pow (k + 1) (ih (n - (k + 1)) (by omega) hm))) _
      · obtain ⟨y, hy_wt, hy_eq⟩ :=
          ncoeff_zero_extensionVector_eq_translation hω hgr hcft eW hv₁_gen hv₁_vac hρ
        have hy_eq' : ((A.field ρ)[[0]]) u = A.translation y := hy_eq
        have hyP : y ∈ P := by
          rcases n with _ | n'
          · rw [show ((0 : ℕ) : ℤ) - 1 = -1 by omega, hneg (-1) (by omega),
              Submodule.mem_bot] at hy_wt; rw [hy_wt]; exact P.zero_mem
          · rw [show ((n' + 1 : ℕ) : ℤ) - 1 = (n' : ℤ) by omega] at hy_wt
            exact ih n' (Nat.lt_succ_self n') hy_wt
        simp only [Nat.cast_zero, add_zero, Nat.factorial_zero, Nat.cast_one, inv_one, map_one,
          pow_zero, one_apply_eq_self, one_smul, hy_eq']
        exact zsmul_mem (hP_sub.translation_mem hyP) _
  have htop : (⊤ : Submodule ℂ V) ≤ P := by
    rw [← hgr.isInternal.submodule_iSup_eq_top]; refine iSup_le fun k ↦ ?_
    rcases lt_or_ge k 0 with hk | hk
    · rw [hneg k hk]; exact bot_le
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk; exact hwt_le n
  exact fun v ↦ htop Submodule.mem_top

/-- The `0`-mode of any weight-`1` state preserves every weight subspace `weight k`. -/
theorem ncoeff_zero_mem_weight_of_weight_one
    (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight)
    {u : V} (hu : u ∈ weight 1) (k : ℤ) : ∀ x ∈ weight k, ((A.field u)[[0]]) x ∈ weight k :=
  fun _ hx ↦ by
    have hm := hgr.ncoeff_mem 0 hu hx; rwa [show (1 : ℤ) + k - 0 - 1 = k by omega] at hm

/-- For every `k : ℤ`, the restriction of `(A.field (extensionVector ω eW hv₁_vac))[[0]]` to the
finite-dimensional weight subspace `weight k` is nilpotent. -/
theorem extensionVector_restrict_isNilpotent (hω : A.IsConformalVector ω c)
    (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight)
      (hcft : VertexAlgebra.IsCftType A weight)
    {ψ : FormalVertexModuleHom W (selfModule A)}
    (eW : FormalVertexModuleEquiv ψ.isSubmodule_ker.submodule (selfModule A))
    {v₁ : M} (hv₁_gen : v₁ ∈ Module.End.maxGenEigenspace ((W.field ω)[[1]]) 0)
    (hv₁_vac : ψ v₁ = A.vacuum) (k : ℤ) :
    IsNilpotent (((A.field (extensionVector ω eW hv₁_vac))[[0]]).restrict
      (ncoeff_zero_mem_weight_of_weight_one hgr
        (extensionVector_mem_weight_one hω hgr hcft eW hv₁_gen hv₁_vac) k)) := by
  classical
  let u := extensionVector ω eW hv₁_vac
  let f : Module.End ℂ (weight k) := ((A.field u)[[0]]).restrict
    (ncoeff_zero_mem_weight_of_weight_one hgr
      (extensionVector_mem_weight_one hω hgr hcft eW hv₁_gen hv₁_vac) k)
  have hnilp := extensionVector_locallyNilpotent hω hgr hcft eW hv₁_gen hv₁_vac
  have hpow_coe : ∀ (m : ℕ) (x : weight k), ((f ^ m) x : V) = (((A.field u)[[0]]) ^ m) x.1 := by
    intro m; induction m with
    | zero => intro x; rfl
    | succ m ih =>
      intro x; rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp]; exact ih x ▸ rfl
  have _ : Module.Finite ℂ (weight k) := hgr.finiteDim k
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℂ) (M := weight k)
  choose deg hdeg using fun x : weight k ↦ hnilp x.1
  refine ⟨s.sup deg, LinearMap.ext fun x ↦ ?_⟩
  refine Submodule.span_induction (p := fun y _ ↦ (f ^ s.sup deg) y = 0) ?_ (by simp)
    (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
    (fun r _ _ ha ↦ by rw [map_smul, ha, smul_zero])
    (show x ∈ Submodule.span ℂ _ by rw [hs]; trivial)
  intro y hy; apply Subtype.ext; rw [hpow_coe, Submodule.coe_zero]
  have hle : deg y ≤ s.sup deg := Finset.le_sup hy
  rw [show s.sup deg = (s.sup deg - deg y) + deg y by omega, pow_add, mul_apply_eq_comp, hdeg y,
    map_zero]

/-- Combined characterization of `u = extensionVector ω eW hv₁_vac` for a non-split self-extension
`0 → V ≃ ker ψ → W →[ψ] V → 0` of a CFT-type VOA: `u ≠ 0`, `u ∈ weight 1`, `(A.field u)[[0]]` is
locally nilpotent on `V`, and its restriction to every weight subspace `weight k` is nilpotent. -/
theorem nonSplit_extension_weight_one_nilpotent (hω : A.IsConformalVector ω c)
    (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight)
      (hcft : VertexAlgebra.IsCftType A weight)
    {ψ : FormalVertexModuleHom W (selfModule A)}
    (eW : FormalVertexModuleEquiv ψ.isSubmodule_ker.submodule (selfModule A))
    (hns : ¬ ∃ s : FormalVertexModuleHom (selfModule A) W,
      ψ.comp s = FormalVertexModuleHom.id (selfModule A))
    {v₁ : M} (hv₁_gen : v₁ ∈ Module.End.maxGenEigenspace ((W.field ω)[[1]]) 0)
    (hv₁_vac : ψ v₁ = A.vacuum) :
    let u := extensionVector ω eW hv₁_vac
    u ≠ 0 ∧ u ∈ weight 1 ∧ (∀ v : V, ∃ m : ℕ, (((A.field u)[[0]]) ^ m) v = 0) ∧
      ∀ k : ℤ, IsNilpotent (((A.field u)[[0]]).restrict (ncoeff_zero_mem_weight_of_weight_one hgr
        (extensionVector_mem_weight_one hω hgr hcft eW hv₁_gen hv₁_vac) k)) :=
  ⟨extensionVector_ne_zero hω eW hns hv₁_vac,
    extensionVector_mem_weight_one hω hgr hcft eW hv₁_gen hv₁_vac,
    extensionVector_locallyNilpotent hω hgr hcft eW hv₁_gen hv₁_vac,
    extensionVector_restrict_isNilpotent hω hgr hcft eW hv₁_gen hv₁_vac⟩

end NonSplitExtension

/-! ### 4. Weight-One Centrality and Heisenberg Vector Construction -/

section CentralityAndHeisenberg

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {A : FormalVertexAxioms ℂ V}
  {ω : V} {c : ℂ} {weight : ℤ → Submodule ℂ V}
  {M : Type*} [AddCommGroup M] [Module ℂ M] {W : FormalVertexModule A M}

/-- The vector `u = extensionVector ω eW hv₁_vac` lies in the center of the weight-`1` Lie algebra:
`v_{(0)} u = 0` and `u_{(0)} v = 0` for every `v ∈ weight 1`. -/
theorem extensionVector_mem_center_weight_one (hω : A.IsConformalVector ω c)
    (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight)
      (hcft : VertexAlgebra.IsCftType A weight)
    {ψ : FormalVertexModuleHom W (selfModule A)}
    (eW : FormalVertexModuleEquiv ψ.isSubmodule_ker.submodule (selfModule A))
    {v₁ : M} (hv₁_gen : v₁ ∈ Module.End.maxGenEigenspace ((W.field ω)[[1]]) 0)
    (hv₁_vac : ψ v₁ = A.vacuum) {v : V} (hv : v ∈ weight 1) :
    ((A.field v)[[0]]) (extensionVector ω eW hv₁_vac) = 0 ∧
      ((A.field (extensionVector ω eW hv₁_vac))[[0]]) v = 0 := by
  obtain ⟨_, hneg, hwt0⟩ := VertexAlgebra.isCftType_iff.mp hcft
  let u := extensionVector ω eW hv₁_vac
  have hu_wt : u ∈ weight 1 := extensionVector_mem_weight_one hω hgr hcft eW hv₁_gen hv₁_vac
  have hvu : ((A.field v)[[0]]) u = 0 := by
    obtain ⟨y, hy_wt, hy_eq⟩ :=
      ncoeff_zero_extensionVector_eq_translation hω hgr hcft eW hv₁_gen hv₁_vac hv
    rw [sub_self, hwt0, Submodule.mem_span_singleton] at hy_wt
    obtain ⟨r, hr⟩ := hy_wt; rw [hy_eq, ← hr, map_smul, A.translation_vacuum, smul_zero]
  refine ⟨hvu, ?_⟩
  have htrunc : ∀ j : ℕ, 2 ≤ j → ((A.field v)[[(0 : ℤ) + j]]) u = 0 := fun j hj ↦ by
    have hm := hgr.ncoeff_mem ((0 : ℤ) + j) hv hu_wt
    rwa [show (1 : ℤ) + 1 - (0 + j) - 1 = 1 - j by omega, hneg (1 - j) (by omega),
      Submodule.mem_bot] at hm
  rw [A.ncoeff_apply_eq_sum_translation_pow u v 0 htrunc, sum_range_succ, sum_range_one]
  have h1 : A.translation (((A.field v)[[1]]) u) = 0 := by
    have hm := hgr.ncoeff_mem 1 hv hu_wt
    rw [show (1 : ℤ) + 1 - 1 - 1 = 0 by omega, hwt0, Submodule.mem_span_singleton] at hm
    obtain ⟨r, hr⟩ := hm; rw [← hr, map_smul, A.translation_vacuum, smul_zero]
  simp only [Nat.cast_zero, Nat.cast_one, zero_add, hvu, map_zero, smul_zero, h1, pow_one, add_zero]

/-- Under an anti-linear involution `φ`, `φ u` also lies in the center of `weight 1`, its `0`-mode
commutes with `(A.field u)[[0]]`, and `(A.field (φ u))[[0]]` is locally nilpotent on `V`. -/
theorem involution_extensionVector_properties (hω : A.IsConformalVector ω c)
    (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight)
      (hcft : VertexAlgebra.IsCftType A weight)
    (φ : A.AntiLinearInvolution ω) {ψ : FormalVertexModuleHom W (selfModule A)}
    (eW : FormalVertexModuleEquiv ψ.isSubmodule_ker.submodule (selfModule A))
    {v₁ : M} (hv₁_gen : v₁ ∈ Module.End.maxGenEigenspace ((W.field ω)[[1]]) 0)
    (hv₁_vac : ψ v₁ = A.vacuum) :
    let u := extensionVector ω eW hv₁_vac
    φ u ∈ weight 1 ∧ (∀ v ∈ weight 1, ((A.field v)[[0]]) (φ u) = 0) ∧
      Commute ((A.field u)[[0]]) ((A.field (φ u))[[0]]) ∧
      ∀ v : V, ∃ m : ℕ, (((A.field (φ u))[[0]]) ^ m) v = 0 := by
  let u := extensionVector ω eW hv₁_vac
  have hφu_wt : φ u ∈ weight 1 :=
    φ.map_mem_weight hgr (extensionVector_mem_weight_one hω hgr hcft eW hv₁_gen hv₁_vac)
  refine ⟨hφu_wt, fun v hv ↦ ?_, ?_, fun v ↦ ?_⟩
  · simpa [φ.map_ncoeff, φ.involutive] using congrArg φ
      (extensionVector_mem_center_weight_one hω hgr hcft eW hv₁_gen hv₁_vac
        (φ.map_mem_weight hgr hv)).1
  · rw [commute_iff_eq, ← sub_eq_zero, ← Ring.lie_def, A.lie_ncoeff_zero,
      (extensionVector_mem_center_weight_one hω hgr hcft eW hv₁_gen hv₁_vac hφu_wt).2]; simp
  · obtain ⟨m, hm⟩ := extensionVector_locallyNilpotent hω hgr hcft eW hv₁_gen hv₁_vac (φ v)
    exact ⟨m, by simpa [φ.map_ncoeff_zero_pow, φ.involutive] using congrArg φ hm⟩

private lemma locallyNilpotent_linear_comb {f g : Module.End ℂ V} (hcomm : Commute f g)
    (hf : ∀ v : V, ∃ m : ℕ, (f ^ m) v = 0) (hg : ∀ v : V, ∃ m : ℕ, (g ^ m) v = 0) (α β : ℂ) :
    ∀ v : V, ∃ m : ℕ, ((α • f + β • g) ^ m) v = 0 := fun v ↦ by
  obtain ⟨p, hp⟩ := hf v; obtain ⟨q, hq⟩ := hg v
  refine ⟨p + q, ?_⟩
  have hpow_le : ∀ {h : Module.End ℂ V} {a b : ℕ}, (h ^ a) v = 0 → a ≤ b → (h ^ b) v = 0 :=
    fun {h a b} ha hab ↦ by
      rw [show b = (b - a) + a by omega, pow_add, mul_apply_eq_comp, ha, map_zero]
  have hp' : ((α • f) ^ p) v = 0 := by rw [smul_pow, LinearMap.smul_apply, hp, smul_zero]
  have hq' : ((β • g) ^ q) v = 0 := by rw [smul_pow, LinearMap.smul_apply, hq, smul_zero]
  have hc' : Commute (α • f) (β • g) := (hcomm.smul_left α).smul_right β
  rw [hc'.add_pow, LinearMap.sum_apply]; refine sum_eq_zero fun j _ ↦ ?_
  have hnat : (((α • f) ^ j * (β • g) ^ (p + q - j) * ((p + q).choose j : Module.End ℂ V)) v) =
      (p + q).choose j • (((α • f) ^ j * (β • g) ^ (p + q - j)) v) := by
    rw [mul_apply_eq_comp, show (((p + q).choose j : Module.End ℂ V) v) = (p + q).choose j • v by
      rw [← nsmul_one, LinearMap.smul_apply, one_apply_eq_self], map_nsmul]
  rw [hnat]
  by_cases hj : p ≤ j
  · rw [(hc'.pow_pow j (p + q - j)).eq, mul_apply_eq_comp, hpow_le hp' hj, map_zero, smul_zero]
  · rw [mul_apply_eq_comp, hpow_le hq' (by omega), map_zero, smul_zero]

private lemma herm_smul_norm_eq {φ : A.AntiLinearInvolution ω} {B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ}
    (hU : A.IsUnitary ω weight φ B) {x : V} (hx0 : x ≠ 0)
    {α : ℂ} (hα : α * star α = (((B A.vacuum A.vacuum).re / (B x x).re : ℝ) : ℂ)) :
    B (α • x) (α • x) = B A.vacuum A.vacuum := by
  have hBx_pos : 0 < (B x x).re := hU.posDef x hx0
  have hBx_eq : B x x = ((B x x).re : ℂ) := Complex.ext rfl (by simpa using hU.im_self_eq_zero x)
  have hBvac_eq : B A.vacuum A.vacuum = ((B A.vacuum A.vacuum).re : ℂ) :=
    Complex.ext rfl (by simpa using hU.im_self_eq_zero A.vacuum)
  rw [B.map_smul, LinearMap.smul_apply, (B x).map_smulₛₗ, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    ← Complex.star_def, hα]
  conv_lhs => arg 2; rw [hBx_eq]
  rw [← Complex.ofReal_mul, div_mul_cancel₀ _ hBx_pos.ne', ← hBvac_eq]

/-- Under unitarity, a non-split self-extension produces a normalized weight-`1` Heisenberg vector
`w` in `ℂ • (u - φ u)` or `ℂ • (u + φ u)` satisfying `φ w = -w`, `B w w = B A.vacuum A.vacuum`,
`w_{(1)} w = A.vacuum`, `w_{(n)} w = 0` for `n ≥ 2`, and local nilpotency of `w_{(0)}`. -/
theorem exists_heisenbergVector_of_nonSplit_extension (hω : A.IsConformalVector ω c)
    (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight)
      (hcft : VertexAlgebra.IsCftType A weight)
    {φ : A.AntiLinearInvolution ω} {B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hU : A.IsUnitary ω weight φ B)
    {ψ : FormalVertexModuleHom W (selfModule A)}
    (eW : FormalVertexModuleEquiv ψ.isSubmodule_ker.submodule (selfModule A))
    (hns : ¬ ∃ s : FormalVertexModuleHom (selfModule A) W,
      ψ.comp s = FormalVertexModuleHom.id (selfModule A))
    {v₁ : M} (hv₁_gen : v₁ ∈ Module.End.maxGenEigenspace ((W.field ω)[[1]]) 0)
    (hv₁_vac : ψ v₁ = A.vacuum) :
    let u := extensionVector ω eW hv₁_vac
    ∃ w : V, (w ∈ Submodule.span ℂ {u - φ u} ∨ w ∈ Submodule.span ℂ {u + φ u}) ∧
      w ∈ weight 1 ∧ φ w = -w ∧ B w w = B A.vacuum A.vacuum ∧
      ((A.field w)[[1]]) w = A.vacuum ∧ (∀ n : ℤ, 2 ≤ n → ((A.field w)[[n]]) w = 0) ∧
      ∀ v : V, ∃ m : ℕ, (((A.field w)[[0]]) ^ m) v = 0 := by
  obtain ⟨hvac, hneg, hwt0⟩ := VertexAlgebra.isCftType_iff.mp hcft
  let u := extensionVector ω eW hv₁_vac
  have hu_ne : u ≠ 0 := extensionVector_ne_zero hω eW hns hv₁_vac
  have hu_wt : u ∈ weight 1 := extensionVector_mem_weight_one hω hgr hcft eW hv₁_gen hv₁_vac
  have hu_nilp := extensionVector_locallyNilpotent hω hgr hcft eW hv₁_gen hv₁_vac
  obtain ⟨hφu_wt, _, hcomm, hφu_nilp⟩ :=
    involution_extensionVector_properties hω hgr hcft φ eW hv₁_gen hv₁_vac
  have hBvac_pos : 0 < (B A.vacuum A.vacuum).re := hU.posDef A.vacuum hvac
  have hpair : ∃ w : V, (w ∈ Submodule.span ℂ {u - φ u} ∨ w ∈ Submodule.span ℂ {u + φ u}) ∧
      w ∈ weight 1 ∧ φ w = -w ∧ B w w = B A.vacuum A.vacuum ∧ ∃ α β : ℂ, w = α • u + β • φ u := by
    by_cases hsub : u - φ u ≠ 0
    · let x := u - φ u
      let r : ℝ := Real.sqrt ((B A.vacuum A.vacuum).re / (B x x).re)
      have hr_sq : (r : ℂ) * star (r : ℂ) = (((B A.vacuum A.vacuum).re / (B x x).re : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← sq,
          Real.sq_sqrt (div_nonneg hBvac_pos.le (hU.posDef x hsub).le)]
      refine ⟨(r : ℂ) • x, Or.inl (Submodule.mem_span_singleton.mpr ⟨(r : ℂ), rfl⟩),
        (weight 1).smul_mem _ ((weight 1).sub_mem hu_wt hφu_wt), ?_,
        herm_smul_norm_eq hU hsub hr_sq, (r : ℂ), -(r : ℂ), by simp [x, sub_eq_add_neg]⟩
      rw [φ.map_smul, Complex.star_def, Complex.conj_ofReal,
        show φ x = -x by simp [x, map_sub, φ.involutive, neg_sub], smul_neg]
    · push Not at hsub
      have hadd : u + φ u ≠ 0 := fun h0 ↦ hu_ne <| (smul_eq_zero.mp (show (2 : ℂ) • u = 0 by
        calc (2 : ℂ) • u = (u + φ u) + (u - φ u) := by rw [two_smul]; abel
          _ = 0 := by rw [h0, hsub, add_zero])).resolve_left two_ne_zero
      let x := u + φ u
      let r : ℝ := Real.sqrt ((B A.vacuum A.vacuum).re / (B x x).re)
      let α : ℂ := (r : ℂ) * Complex.I
      have hα_sq : α * star α = (((B A.vacuum A.vacuum).re / (B x x).re : ℝ) : ℂ) := by
        have hsq : r ^ 2 = (B A.vacuum A.vacuum).re / (B x x).re :=
          Real.sq_sqrt (div_nonneg hBvac_pos.le (hU.posDef x hadd).le)
        rw [← hsq, Complex.ofReal_pow]
        simp only [α, Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_I]
        ring_nf; simp only [Complex.I_sq]; ring
      refine ⟨α • x, Or.inr (Submodule.mem_span_singleton.mpr ⟨α, rfl⟩),
        (weight 1).smul_mem _ ((weight 1).add_mem hu_wt hφu_wt), ?_,
        herm_smul_norm_eq hU hadd hα_sq, α, α, by simp [x, smul_add]⟩
      rw [φ.map_smul, show star α = -α by
        simp only [α, Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg],
        show φ x = x by simp [x, φ.map_add, φ.involutive, add_comm], neg_smul]
  obtain ⟨w, hspan, hw_wt, hφw, hnorm, α, β, hw_lin⟩ := hpair
  refine ⟨w, hspan, hw_wt, hφw, hnorm,
    hU.ncoeff_one_self_eq_vacuum hω hgr hvac hwt0 hw_wt hφw hnorm, fun n hn ↦ ?_, ?_⟩
  · have hm := hgr.ncoeff_mem n hw_wt hw_wt
    rwa [show (1 : ℤ) + 1 - n - 1 = 1 - n by omega, hneg (1 - n) (by omega), Submodule.mem_bot]
      at hm
  · have hmode : (A.field w)[[0]] = α • (A.field u)[[0]] + β • (A.field (φ u))[[0]] := by
      rw [hw_lin, map_add, map_smul, map_smul, map_add, map_smul, map_smul]; rfl
    rw [hmode]; exact locallyNilpotent_linear_comb hcomm hu_nilp hφu_nilp α β

end CentralityAndHeisenberg

/-! ### 5. Heisenberg–Commutant Tensor Decomposition and Non-Holomorphicity -/

section PropositionTwo

universe u v

variable {V : Type u} [AddCommGroup V] [Module ℂ V] {A : FormalVertexAxioms ℂ V}
  {ω : V} {c : ℂ} {weight : ℤ → Submodule ℂ V}

/-- A grading-restricted CFT-type VOA containing a weight-`1` Heisenberg vector `w` with
`w_{(0)} = 0` is never holomorphic, since `A.liShiftedModule ... 1` yields a non-isomorphic
irreducible `ℕ`-gradable module. -/
theorem not_isHolomorphic_of_heisenberg (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight)
    (hcft : VertexAlgebra.IsCftType A weight) {w : V} (hw_wt : w ∈ weight 1)
      (hw0 : (A.field w)[[0]] = 0)
    (hw1 : ((A.field w)[[1]]) w = A.vacuum) (hw2 : ∀ n : ℤ, 2 ≤ n → ((A.field w)[[n]]) w = 0) :
    ¬ VertexAlgebra.IsHolomorphic A weight := by
  intro hHol
  obtain ⟨_, hneg, _⟩ := VertexAlgebra.isCftType_iff.mp hcft
  obtain ⟨hIrr, hUnique⟩ := VertexAlgebra.isHolomorphic_iff.mp hHol
  let W' := A.liShiftedModule hgr hw_wt hw0 (1 : ℂ)
  have hW'_grad : VertexAlgebra.IsNatGradable W' weight (fun n : ℕ ↦ weight (n : ℤ)) := by
    refine ⟨(hcft.selfModule_isNatGradable hgr).isInternal, fun {k a} ha {n x} hx m ↦ ?_⟩
    have hmem := A.liShiftedModule_ncoeff_mem_weight hgr hw_wt hw0 (1 : ℂ) m ha hx
    exact ⟨fun hlt ↦ by rwa [hneg _ hlt, Submodule.mem_bot] at hmem, fun r hr ↦ hr ▸ hmem⟩
  have hne := hUnique V W' (fun n : ℕ ↦ weight (n : ℤ)) hW'_grad
    ((A.liShiftedModule_isIrreducible_iff hgr hw_wt hw0 hw1 hw2 (1 : ℂ)).mpr hIrr)
  have : Nontrivial V := hcft.nontrivial
  exact (A.not_nonempty_equiv_selfModule_liShiftedModule hgr hw_wt hw0 hw1 hw2 one_ne_zero).elim
    (Classical.choice hne)

/-- In a unitary CFT-type VOA, a normalized weight-`1` Heisenberg vector `w` with `φ w = -w` and
locally nilpotent `0`-mode satisfies `w_{(0)} = 0`, splits off a central-charge-`1` Heisenberg
conformal factor `⟨w⟩ ⊗[ℂ] Com(⟨w⟩, V) ≃ₗ[ℂ] V` intertwining all vertex modes with
`ω - (2 : ℂ)⁻¹ • w_{(-1)} w ∈ Com(⟨w⟩, V)`, and precludes holomorphicity. -/
theorem unitary_heisenberg_decomposition_of_nilpotent (hω : A.IsConformalVector ω c)
    (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight)
      (hcft : VertexAlgebra.IsCftType A weight)
    {φ : A.AntiLinearInvolution ω} {B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hU : A.IsUnitary ω weight φ B)
    {w : V} (hw_wt : w ∈ weight 1) (hφw : φ w = -w) (hnorm : B w w = B A.vacuum A.vacuum)
    (hw2 : ∀ n : ℤ, 2 ≤ n → ((A.field w)[[n]]) w = 0)
    (hnilp : ∀ v : V, ∃ m : ℕ, (((A.field w)[[0]]) ^ m) v = 0) :
    (A.field w)[[0]] = 0 ∧
      ω - (2 : ℂ)⁻¹ • ((A.field w)[[-1]]) w ∈ A.commutant (A.generatedSubalgebra {w}) ∧
      (A.isVertexSubalgebra_generatedSubalgebra {w}).formalVertexAxioms.IsConformalVector
        ⟨(2 : ℂ)⁻¹ • ((A.field w)[[-1]]) w, A.heisenbergConformal_mem w⟩ 1 ∧
      (∃ e : (A.generatedSubalgebra {w}) ⊗[ℂ] (A.commutant (A.generatedSubalgebra {w})) ≃ₗ[ℂ] V,
        (∀ α b, e (α ⊗ₜ[ℂ] b) = ((A.field α.1)[[-1]]) b.1) ∧
        ∀ α β b b' m,
          ((A.field (e (α ⊗ₜ[ℂ] b)))[[m]]) (e (β ⊗ₜ[ℂ] b')) =
            ∑ᶠ k : ℤ, e (⟨((A.field α.1)[[k]]) β.1,
                (A.isVertexSubalgebra_generatedSubalgebra {w}).ncoeff_mem α.2 β.2 k⟩ ⊗ₜ[ℂ]
              ⟨((A.field b.1)[[m - k - 1]]) b'.1,
                (A.isVertexSubalgebra_commutant _).ncoeff_mem b.2 b'.2 (m - k - 1)⟩)) ∧
      ¬ VertexAlgebra.IsHolomorphic A weight := by
  obtain ⟨hvac, hneg, hwt0⟩ := VertexAlgebra.isCftType_iff.mp hcft
  have hwL1 : A.virasoroMode ω 1 w = 0 := hU.L1_eq_zero_of_weight_one hω hgr hvac hwt0 hw_wt
  have hw0 : (A.field w)[[0]] = 0 :=
    hU.ncoeff_zero_eq_zero_of_nilpotent hw_wt hwL1 (Or.inl hφw) hnilp
  have hw0w : ((A.field w)[[0]]) w = 0 := by rw [hw0]; rfl
  have hw1 : ((A.field w)[[1]]) w = A.vacuum :=
    hU.ncoeff_one_self_eq_vacuum hω hgr hvac hwt0 hw_wt hφw hnorm
  refine ⟨hw0, A.conformal_sub_heisenberg_mem_commutant hω hgr hneg hw_wt hwL1 hw0w hw1 hw2,
    A.isConformalVector_heisenbergSubalgebra hw0w hw1 hw2,
    ⟨A.heisenbergCommutantEquiv hω hgr hU hvac hw_wt hwL1 hw0 hw1 hw2 hφw,
      A.heisenbergCommutantEquiv_tmul hω hgr hU hvac hw_wt hwL1 hw0 hw1 hw2 hφw,
      A.heisenbergCommutantEquiv_ncoeff_tmul hω hgr hU hvac hw_wt hwL1 hw0 hw1 hw2 hφw⟩,
    not_isHolomorphic_of_heisenberg hgr hcft hw_wt hw0 hw1 hw2⟩

/-- If a unitary CFT-type VOA admits a non-split self-extension `0 → V ≃ ker ψ → W →[ψ] V → 0`
with a generalized `0`-eigenspace preimage `v₁` of `A.vacuum`, then there exists a normalized
weight-`1` Heisenberg vector `w` yielding the tensor decomposition
`⟨w⟩ ⊗[ℂ] Com(⟨w⟩, V) ≃ₗ[ℂ] V` with conformal splitting `ω = ω¹ + (ω - ω¹)`, and `A` is not
holomorphic. -/
theorem unitary_nonSplit_extension_heisenberg_decomposition {M : Type v}
    [AddCommGroup M] [Module ℂ M] {W : FormalVertexModule A M} (hω : A.IsConformalVector ω c)
    (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight)
      (hcft : VertexAlgebra.IsCftType A weight)
    {φ : A.AntiLinearInvolution ω} {B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hU : A.IsUnitary ω weight φ B)
    {ψ : FormalVertexModuleHom W (selfModule A)}
    (eW : FormalVertexModuleEquiv ψ.isSubmodule_ker.submodule (selfModule A))
    (hns : ¬ ∃ s : FormalVertexModuleHom (selfModule A) W,
      ψ.comp s = FormalVertexModuleHom.id (selfModule A))
    {v₁ : M} (hv₁_gen : v₁ ∈ Module.End.maxGenEigenspace ((W.field ω)[[1]]) 0)
    (hv₁_vac : ψ v₁ = A.vacuum) :
    ∃ w : V, w ∈ weight 1 ∧ φ w = -w ∧ B w w = B A.vacuum A.vacuum ∧
      ((A.field w)[[0]]) = 0 ∧ ((A.field w)[[1]]) w = A.vacuum ∧
      ω - (2 : ℂ)⁻¹ • ((A.field w)[[-1]]) w ∈ A.commutant (A.generatedSubalgebra {w}) ∧
      (A.isVertexSubalgebra_generatedSubalgebra {w}).formalVertexAxioms.IsConformalVector
        ⟨(2 : ℂ)⁻¹ • ((A.field w)[[-1]]) w, A.heisenbergConformal_mem w⟩ 1 ∧
      (∃ e : (A.generatedSubalgebra {w}) ⊗[ℂ] (A.commutant (A.generatedSubalgebra {w})) ≃ₗ[ℂ] V,
        (∀ α b, e (α ⊗ₜ[ℂ] b) = ((A.field α.1)[[-1]]) b.1) ∧
        ∀ α β b b' m,
          ((A.field (e (α ⊗ₜ[ℂ] b)))[[m]]) (e (β ⊗ₜ[ℂ] b')) =
            ∑ᶠ k : ℤ, e (⟨((A.field α.1)[[k]]) β.1,
                (A.isVertexSubalgebra_generatedSubalgebra {w}).ncoeff_mem α.2 β.2 k⟩ ⊗ₜ[ℂ]
              ⟨((A.field b.1)[[m - k - 1]]) b'.1,
                (A.isVertexSubalgebra_commutant _).ncoeff_mem b.2 b'.2 (m - k - 1)⟩)) ∧
      ¬ VertexAlgebra.IsHolomorphic A weight := by
  obtain ⟨w, _, hw_wt, hφw, hnorm, hw1, hw2, hnilp⟩ :=
    exists_heisenbergVector_of_nonSplit_extension hω hgr hcft hU eW hns hv₁_gen hv₁_vac
  obtain ⟨hw0, hcom, hconf, he, hnotHol⟩ :=
    unitary_heisenberg_decomposition_of_nilpotent hω hgr hcft hU hw_wt hφw hnorm hw2 hnilp
  exact ⟨w, hw_wt, hφw, hnorm, hw0, hw1, hcom, hconf, he, hnotHol⟩

/-- A unitary CFT-type VOA admitting any non-split self-extension `0 → V ≃ ker ψ → W →[ψ] V → 0`
cannot be holomorphic. -/
theorem not_isHolomorphic_of_nonSplit_extension {M : Type v}
    [AddCommGroup M] [Module ℂ M] {W : FormalVertexModule A M} (hω : A.IsConformalVector ω c)
    (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight)
      (hcft : VertexAlgebra.IsCftType A weight)
    {φ : A.AntiLinearInvolution ω} {B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hU : A.IsUnitary ω weight φ B)
    {ψ : FormalVertexModuleHom W (selfModule A)} (hψ : Function.Surjective ψ)
    (eW : FormalVertexModuleEquiv ψ.isSubmodule_ker.submodule (selfModule A))
    (hns : ¬ ∃ s : FormalVertexModuleHom (selfModule A) W,
      ψ.comp s = FormalVertexModuleHom.id (selfModule A))
        : ¬ VertexAlgebra.IsHolomorphic A weight := by
  obtain ⟨v₁, hv₁_gen, hv₁_vac⟩ := exists_genEigenspace_preimage_vacuum hgr hψ eW
  obtain ⟨_, _, _, _, _, _, _, _, _, hnotHol⟩ :=
    unitary_nonSplit_extension_heisenberg_decomposition hω hgr hcft hU eW hns hv₁_gen hv₁_vac
  exact hnotHol

end PropositionTwo

end Papers.arxiv_2303_12268

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathaniel Gallup, "The Grothendieck Ring of
   Certain Non-Noetherian Group-Graded Algebras via $K$-Series", arXiv:2304.06932 (v2),
   https://arxiv.org/abs/2304.06932. Original paper copyright (c) 2023 Nathaniel Gallup, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Papers.arxiv_2304_06932.GradedModules
import Mathlib.Algebra.Module.Submodule.Bilinear
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.DirectSum.TensorProduct
import Mathlib.LinearAlgebra.TensorProduct.Decomposition
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.RingTheory.Finiteness.Bilinear
import TauCeti.Algebra.DirectSum.Internal
import TauCeti.LinearAlgebra.TensorProduct.Decomposition
import TauCeti.Order.Hom.PowersetCard

/-!
# Graded Tensor Products, Iterated Tensor Powers, and Graded Exterior Powers

This file formalizes the group-graded tensor-product and exterior-power constructions from
Sections 5.2 and 7.1 of Nathaniel Gallup, *The Grothendieck Ring of Certain Non-Noetherian
Group-Graded Algebras via $K$-Series* (`arXiv:2304.06932v2`), proved under standard Lean axioms.

## Main definitions and results

* `kTensorPieces` and `kTensorPiecesEquiv`: the `Γ`-grading on `M ⊗[k] N` given in degree `u` by
  `⨁_{g + h = u} M_g ⊗_k N_h`, together with its internal direct-sum decomposition and explicit
  piecewise `k`-linear equivalence.
* `tensorPieces`, `kTensorToRTensor`, and `kTensorBalancingSubmodule`: the `Γ`-grading on
  `M ⊗[R] N` spanned over `k` by homogeneous pure tensors, constructed as the quotient of
  `M ⊗[k] N` by the homogeneous `R`-balancing subspace, yielding `DirectSum.Decomposition`,
  `SetLike.GradedSMul`, piecewise surjectivity, `Module.Finite` transfer, and support inclusions.
* `isHomogeneous_tensorProduct_map` and `shiftRegularTensorEquiv`: degree-zero homogeneity of
  tensor products of graded `R`-linear maps and of the canonical structural equivalences
  (`TensorProduct.lid`, `TensorProduct.rid`, `TensorProduct.comm`, `TensorProduct.assoc`, and
  `GradedShift g R ⊗[R] M ≃ₗ[R] GradedShift g M`).
* `piTensorPieces`, `alternatingPiSubmodule`, and `homogAlternatingPiSubmodule`: the `Γ`-grading on
  iterated tensor powers `⨂[R]^i : Fin n, M` and the equality between the repeated-entry submodule
  and the homogeneous alternating-sum submodule, showing that `alternatingPiSubmodule` is graded.
* `piTensorQuotAlternatingEquiv`, `exteriorPowerPieces`, and
  `basis_exteriorPower_mem_exteriorPowerPieces`: the canonical `R`-linear equivalence
  `(⨂[R]^n M) ⧸ alternatingPiSubmodule R M n ≃ₗ[R] ⋀[R]^n M`, the induced `Γ`-grading on
  `⋀[R]^n M`, homogeneity of `exteriorPower.map`, `exteriorPower.zeroEquiv`, and
  `exteriorPower.oneEquiv`, and homogeneity of the exterior-power basis of a graded free module.
-/

public section

namespace Papers.arxiv_2304_06932

open scoped DirectSum Pointwise TensorProduct

private theorem mem_of_mem_span_map {k A B : Type*} [CommSemiring k] [AddCommMonoid A] [Module k A]
    [AddCommMonoid B] [Module k B] {S : Set A} {Q : Submodule k B} (f : A →ₗ[k] B)
    (hf : ∀ a ∈ S, f a ∈ Q) {z : A} (hz : z ∈ Submodule.span k S) : f z ∈ Q :=
  Submodule.span_le.mpr (fun a ha ↦ Submodule.mem_comap.mpr (hf a ha)) hz

private theorem finite_of_map_eq {k A B : Type*} [Semiring k] [AddCommMonoid A] [Module k A]
    [AddCommMonoid B] [Module k B] {P : Submodule k A} {Q : Submodule k B} (f : A →ₗ[k] B)
    (h : P.map f = Q) [Module.Finite k P] : Module.Finite k Q := by
  refine Module.Finite.of_surjective
    ((f.comp P.subtype).codRestrict Q fun x ↦ h ▸ Submodule.mem_map_of_mem x.2) ?_
  rintro ⟨y, hy⟩; obtain ⟨x, hx, rfl⟩ := h ▸ hy; exact ⟨⟨x, hx⟩, rfl⟩

private theorem multilinear_span_smul_eq_span_of_pos {k Γ R M P : Type*} [CommRing k]
    [AddCommGroup Γ] [DecidableEq Γ] [CommRing R] [Algebra k R] [AddCommGroup M] [Module R M]
    [Module k M] [AddCommGroup P] [Module R P] [Module k P] (𝒜 : Γ → Submodule k R)
    [GradedAlgebra 𝒜] (ℳ : Γ → Submodule k M) [SetLike.GradedSMul 𝒜 ℳ] {n : ℕ} (hn : 0 < n)
    (f : (Fin n → M) →ₘₗ[R] P) (g : Γ) :
    Submodule.span k {z : P | ∃ (p : Γ) (r : R) (h : Fin n → Γ) (x : Fin n → M),
      r ∈ 𝒜 p ∧ (∀ i, x i ∈ ℳ (h i)) ∧ p + ∑ i, h i = g ∧ r • f x = z} =
      Submodule.span k {z : P | ∃ (h : Fin n → Γ) (x : Fin n → M),
        (∀ i, x i ∈ ℳ (h i)) ∧ ∑ i, h i = g ∧ f x = z} := by
  classical
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨p, r, h, x, hr, hx, rfl, rfl⟩
    let i₀ : Fin n := ⟨0, hn⟩
    let h' : Fin n → Γ := Function.update h i₀ (p + h i₀)
    let x' : Fin n → M := Function.update x i₀ (r • x i₀)
    have hx' : ∀ i, x' i ∈ ℳ (h' i) := fun i ↦ by
      by_cases hi : i = i₀
      · subst hi; simp only [h', x', Function.update_self]
        exact SetLike.GradedSMul.smul_mem hr (hx i₀)
      · simp only [h', x', Function.update_of_ne hi]; exact hx i
    have hsum' : ∑ i, h' i = p + ∑ i, h i := by
      have h1 := Finset.add_sum_erase Finset.univ h' (Finset.mem_univ i₀)
      have h2 := Finset.add_sum_erase Finset.univ h (Finset.mem_univ i₀)
      have herase : ∑ i ∈ Finset.univ.erase i₀, h' i = ∑ i ∈ Finset.univ.erase i₀, h i :=
        Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
      dsimp only [h'] at h1
      rw [← h1, Function.update_self, herase, add_assoc, h2]
    have hf' : f x' = r • f x :=
      (f.map_update_smul x i₀ r (x i₀)).trans (by rw [Function.update_eq_self]; rfl)
    exact Submodule.subset_span ⟨h', x', hx', hsum', hf'⟩
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨h, x, hx, rfl, rfl⟩
    exact Submodule.subset_span ⟨0, 1, h, x, SetLike.one_mem_graded 𝒜, hx, zero_add _, one_smul R _⟩

/-! ### Graded Tensor Product over `k` and over `R` -/

section KTensorProduct

variable {k Γ M N : Type*} [CommRing k] [AddCommGroup Γ]
  [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]

/-- Homogeneous pieces of `M ⊗[k] N`, defined in degree `u` as `⨆_{g + h = u} M_g ⊗_k N_h`. -/
def kTensorPieces (ℳ : Γ → Submodule k M) (𝒩 : Γ → Submodule k N) (u : Γ) :
    Submodule k (M ⊗[k] N) :=
  ⨆ p : {p : Γ × Γ // p.1 + p.2 = u},
    LinearMap.range (TensorProduct.map (ℳ p.1.1).subtype (𝒩 p.1.2).subtype)

theorem kTensorPieces_def (ℳ : Γ → Submodule k M) (𝒩 : Γ → Submodule k N) :
    kTensorPieces ℳ 𝒩 = fun u ↦
      ⨆ p : {p : Γ × Γ // p.1 + p.2 = u},
        LinearMap.range (TensorProduct.map (ℳ p.1.1).subtype (𝒩 p.1.2).subtype) := by rfl

/-- Span characterization of `kTensorPieces ℳ 𝒩 u` over homogeneous pure tensors. -/
theorem kTensorPieces_eq_span (ℳ : Γ → Submodule k M) (𝒩 : Γ → Submodule k N) (u : Γ) :
    kTensorPieces ℳ 𝒩 u =
      Submodule.span k {z : M ⊗[k] N |
        ∃ g h : Γ, g + h = u ∧ ∃ x ∈ ℳ g, ∃ y ∈ 𝒩 h, x ⊗ₜ[k] y = z} := by
  have hpiece : ∀ p : {p : Γ × Γ // p.1 + p.2 = u},
      LinearMap.range (TensorProduct.map (ℳ p.1.1).subtype (𝒩 p.1.2).subtype) =
        Submodule.span k (Set.image2 (· ⊗ₜ[k] ·) (ℳ p.1.1 : Set M) (𝒩 p.1.2 : Set N)) := fun p ↦ by
    rw [TensorProduct.range_mapIncl (ℳ p.1.1) (𝒩 p.1.2), Submodule.map₂_eq_span_image2]; rfl
  rw [kTensorPieces_def]; dsimp only
  simp_rw [hpiece, ← Submodule.span_iUnion]
  congr 1; ext z
  simp only [Set.mem_iUnion, Set.mem_image2, SetLike.mem_coe, Subtype.exists, Prod.exists,
    exists_prop]
  rfl

/-- Pure tensors of homogeneous elements lie in the summed-degree piece of `M ⊗[k] N`. -/
theorem tmul_mem_kTensorPieces (ℳ : Γ → Submodule k M) (𝒩 : Γ → Submodule k N) {g h : Γ}
    {x : M} {y : N} (hx : x ∈ ℳ g) (hy : y ∈ 𝒩 h) :
    x ⊗ₜ[k] y ∈ kTensorPieces ℳ 𝒩 (g + h) := by
  rw [kTensorPieces_eq_span]; exact Submodule.subset_span ⟨g, h, rfl, x, hx, y, hy, rfl⟩

/-- Internal direct-sum decomposition of `M ⊗[k] N` into `kTensorPieces ℳ 𝒩`. -/
theorem isInternal_kTensorPieces [DecidableEq Γ] (ℳ : Γ → Submodule k M)
    [DirectSum.Decomposition ℳ] (𝒩 : Γ → Submodule k N) [DirectSum.Decomposition 𝒩] :
    DirectSum.IsInternal (kTensorPieces ℳ 𝒩) := by
  have hprod := DirectSum.IsInternal.tensorProduct ℳ 𝒩
    (DirectSum.Decomposition.isInternal ℳ) (DirectSum.Decomposition.isInternal 𝒩)
  have hfun : kTensorPieces ℳ 𝒩 = fun u ↦
      ⨆ p : Γ × Γ, ⨆ _ : p.1 + p.2 = u,
        Submodule.map₂ (TensorProduct.mk k M N) (ℳ p.1) (𝒩 p.2) :=
    funext fun u ↦ by
      rw [kTensorPieces_def]; dsimp only; rw [iSup_subtype]
      exact iSup_congr fun p ↦ iSup_congr fun _ ↦ TensorProduct.range_mapIncl (ℳ p.1) (𝒩 p.2)
  rw [hfun]
  exact hprod.iSup_fiber (fun p : Γ × Γ ↦ p.1 + p.2)

/-- Canonical `DirectSum.Decomposition` instance on `M ⊗[k] N` from `kTensorPieces ℳ 𝒩`. -/
noncomputable instance instDecompositionKTensorPieces [DecidableEq Γ] (ℳ : Γ → Submodule k M)
    [DirectSum.Decomposition ℳ] (𝒩 : Γ → Submodule k N) [DirectSum.Decomposition 𝒩] :
    DirectSum.Decomposition (kTensorPieces ℳ 𝒩) :=
  (isInternal_kTensorPieces ℳ 𝒩).chooseDecomposition

omit [AddCommGroup Γ] in
private theorem mapIncl_injective_of_decomposition [DecidableEq Γ] (ℳ : Γ → Submodule k M)
    [DirectSum.Decomposition ℳ] (𝒩 : Γ → Submodule k N) [DirectSum.Decomposition 𝒩] (g h : Γ) :
    Function.Injective (TensorProduct.map (ℳ g).subtype (𝒩 h).subtype) :=
  LinearMap.injective_of_comp_eq_id _
    (TensorProduct.map
      (DirectSum.component k Γ (fun i ↦ ℳ i) g ∘ₗ (DirectSum.decomposeLinearEquiv ℳ).toLinearMap)
      (DirectSum.component k Γ (fun j ↦ 𝒩 j) h ∘ₗ (DirectSum.decomposeLinearEquiv 𝒩).toLinearMap))
    (by ext; simp)

/-- Explicit `k`-linear equivalence `(⨁_{g + h = u} M_g ⊗_k N_h) ≃ₗ[k] (M ⊗_k N)_u`. -/
noncomputable def kTensorPiecesEquiv [DecidableEq Γ] (ℳ : Γ → Submodule k M)
    [DirectSum.Decomposition ℳ] (𝒩 : Γ → Submodule k N) [DirectSum.Decomposition 𝒩] (u : Γ) :
    (⨁ p : {p : Γ × Γ // p.1 + p.2 = u}, ↥(ℳ p.1.1) ⊗[k] ↥(𝒩 p.1.2)) ≃ₗ[k]
      kTensorPieces ℳ 𝒩 u := by
  let P : Γ × Γ → Submodule k (M ⊗[k] N) :=
    fun q ↦ LinearMap.range (TensorProduct.map (ℳ q.1).subtype (𝒩 q.2).subtype)
  let Q : {p : Γ × Γ // p.1 + p.2 = u} → Submodule k (M ⊗[k] N) := fun p ↦ P p.1
  have hP : DirectSum.IsInternal P := by
    have hP_eq : P = fun q : Γ × Γ ↦ Submodule.map₂ (TensorProduct.mk k M N) (ℳ q.1) (𝒩 q.2) :=
      funext fun q ↦ TensorProduct.range_mapIncl (ℳ q.1) (𝒩 q.2)
    rw [hP_eq]
    exact DirectSum.IsInternal.tensorProduct ℳ 𝒩
      (DirectSum.Decomposition.isInternal ℳ) (DirectSum.Decomposition.isInternal 𝒩)
  let emb : (⨁ p : {p : Γ × Γ // p.1 + p.2 = u}, Q p) →ₗ[k] ⨁ q : Γ × Γ, P q :=
    DirectSum.toModule k _ _ fun p ↦ DirectSum.lof k (Γ × Γ) (fun q ↦ P q) p.1
  let ret : (⨁ q : Γ × Γ, P q) →ₗ[k] ⨁ p : {p : Γ × Γ // p.1 + p.2 = u}, Q p :=
    DirectSum.toModule k _ _ fun q ↦
      if hq : q.1 + q.2 = u then DirectSum.lof k _ (fun p ↦ Q p) ⟨q, hq⟩ else 0
  have hemb_inj : Function.Injective emb :=
    LinearMap.injective_of_comp_eq_id emb ret <|
      DirectSum.linearMap_ext k fun p ↦ LinearMap.ext fun x ↦ by simp [emb, ret, p.2]
  have hcoe_eq : (DirectSum.coeLinearMap P).comp emb = DirectSum.coeLinearMap Q :=
    DirectSum.linearMap_ext k fun p ↦ LinearMap.ext fun x ↦ by simp [emb]
  have hQ_inj : Function.Injective (DirectSum.coeLinearMap Q) := hcoe_eq ▸ hP.1.comp hemb_inj
  let ePiece : ∀ p : {p : Γ × Γ // p.1 + p.2 = u},
      (↥(ℳ p.1.1) ⊗[k] ↥(𝒩 p.1.2)) ≃ₗ[k] Q p := fun p ↦
    LinearEquiv.ofInjective (TensorProduct.map (ℳ p.1.1).subtype (𝒩 p.1.2).subtype)
      (mapIncl_injective_of_decomposition ℳ 𝒩 p.1.1 p.1.2)
  exact (DirectSum.congrLinearEquiv ePiece).trans
    ((LinearEquiv.ofInjective (DirectSum.coeLinearMap Q) hQ_inj).trans
      (LinearEquiv.ofEq _ (kTensorPieces ℳ 𝒩 u)
        (DirectSum.range_coeLinearMap.trans (congrFun (kTensorPieces_def ℳ 𝒩) u).symm)))

/-- Evaluation of `kTensorPiecesEquiv` on a single summand `x ⊗ₜ[k] y`. -/
@[simp] theorem coe_kTensorPiecesEquiv_lof [DecidableEq Γ] (ℳ : Γ → Submodule k M)
    [DirectSum.Decomposition ℳ] (𝒩 : Γ → Submodule k N) [DirectSum.Decomposition 𝒩] (u : Γ)
    (p : {p : Γ × Γ // p.1 + p.2 = u}) (x : ℳ p.1.1) (y : 𝒩 p.1.2) :
    (kTensorPiecesEquiv ℳ 𝒩 u
      (DirectSum.lof k {p : Γ × Γ // p.1 + p.2 = u}
        (fun q ↦ ↥(ℳ q.1.1) ⊗[k] ↥(𝒩 q.1.2)) p (x ⊗ₜ[k] y)) : M ⊗[k] N) =
      (x : M) ⊗ₜ[k] (y : N) := by
  simp [kTensorPiecesEquiv, DirectSum.coe_congrLinearEquiv]

/-- Support of `kTensorPieces ℳ 𝒩` lies in the pointwise sum of the supports of `ℳ` and `𝒩`. -/
theorem support_kTensorPieces_subset_add (ℳ : Γ → Submodule k M) (𝒩 : Γ → Submodule k N) :
    {u : Γ | kTensorPieces ℳ 𝒩 u ≠ ⊥} ⊆ {g : Γ | ℳ g ≠ ⊥} + {h : Γ | 𝒩 h ≠ ⊥} := by
  intro u hu; by_contra hnot; apply hu
  rw [kTensorPieces_def]; dsimp only; rw [iSup_eq_bot]; intro p; rw [TensorProduct.range_mapIncl]
  by_cases hg : ℳ p.1.1 = ⊥
  · rw [hg, Submodule.map₂_bot_left]
  · have hh : 𝒩 p.1.2 = ⊥ := by by_contra hh'; exact hnot ⟨p.1.1, hg, p.1.2, hh', p.2⟩
    rw [hh, Submodule.map₂_bot_right]

/-- Finiteness of active degree pairs summing to `u` implies `Module.Finite k` of `(M ⊗_k N)_u`. -/
theorem finite_kTensorPieces_of_finite_addFiber (ℳ : Γ → Submodule k M)
    [∀ g, Module.Finite k (ℳ g)] (𝒩 : Γ → Submodule k N) [∀ h, Module.Finite k (𝒩 h)] (u : Γ)
    (hfin : Set.Finite {p : Γ × Γ | ℳ p.1 ≠ ⊥ ∧ 𝒩 p.2 ≠ ⊥ ∧ p.1 + p.2 = u}) :
    Module.Finite k (kTensorPieces ℳ 𝒩 u) := by
  let F : {p : Γ × Γ // p.1 + p.2 = u} → Submodule k (M ⊗[k] N) :=
    fun p ↦ LinearMap.range (TensorProduct.map (ℳ p.1.1).subtype (𝒩 p.1.2).subtype)
  have hfin' : ({p : {p : Γ × Γ // p.1 + p.2 = u} | ℳ p.1.1 ≠ ⊥ ∧ 𝒩 p.1.2 ≠ ⊥}).Finite :=
    (hfin.preimage Subtype.val_injective.injOn).subset fun p hp ↦ ⟨hp.1, hp.2, p.2⟩
  obtain ⟨S, hS⟩ := hfin'.exists_finset_coe
  have heq : kTensorPieces ℳ 𝒩 u = ⨆ p ∈ S, F p := by
    rw [kTensorPieces_def]; dsimp only
    refine le_antisymm (iSup_le fun p ↦ ?_) (iSup₂_le fun p _ ↦ le_iSup F p)
    by_cases hp : ℳ p.1.1 ≠ ⊥ ∧ 𝒩 p.1.2 ≠ ⊥
    · have hpS : p ∈ S := by
        have hp' : p ∈ (S : Set {p : Γ × Γ // p.1 + p.2 = u}) := by rw [hS]; exact hp
        exact hp'
      exact le_biSup F hpS
    · rw [not_and_or, not_ne_iff, not_ne_iff] at hp
      have hbot : F p = ⊥ := by
        dsimp only [F]; rw [TensorProduct.range_mapIncl]
        rcases hp with hg | hh
        · rw [hg, Submodule.map₂_bot_left]
        · rw [hh, Submodule.map₂_bot_right]
      change F p ≤ _
      rw [hbot]; exact bot_le
  have hfg : (kTensorPieces ℳ 𝒩 u).FG := by
    rw [heq]
    refine Submodule.fg_biSup S F fun p _ ↦ ?_
    dsimp only [F]; rw [TensorProduct.range_mapIncl]
    exact (Module.Finite.iff_fg.mp inferInstance).map₂ _ (Module.Finite.iff_fg.mp inferInstance)
  exact Module.Finite.iff_fg.mpr hfg

end KTensorProduct

section RTensorProduct

variable {k Γ R M N : Type*} [CommRing k] [AddCommGroup Γ] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]
  [AddCommGroup N] [Module R N] [Module k N] [IsScalarTower k R N]

/-- Homogeneous pieces of `M ⊗[R] N`, spanned over `k` by homogeneous pure tensors. -/
def tensorPieces (𝒜 : Γ → Submodule k R) (ℳ : Γ → Submodule k M) (𝒩 : Γ → Submodule k N)
    (u : Γ) : Submodule k (M ⊗[R] N) :=
  Submodule.span k {z : M ⊗[R] N |
    ∃ p g h : Γ, p + g + h = u ∧ ∃ r ∈ 𝒜 p, ∃ x ∈ ℳ g, ∃ y ∈ 𝒩 h, r • (x ⊗ₜ[R] y) = z}

omit [IsScalarTower k R N] in
theorem tensorPieces_def (𝒜 : Γ → Submodule k R) (ℳ : Γ → Submodule k M)
    (𝒩 : Γ → Submodule k N) :
    tensorPieces 𝒜 ℳ 𝒩 = fun u ↦
      Submodule.span k {z : M ⊗[R] N |
        ∃ p g h : Γ, p + g + h = u ∧
          ∃ r ∈ 𝒜 p, ∃ x ∈ ℳ g, ∃ y ∈ 𝒩 h, r • (x ⊗ₜ[R] y) = z} := by rfl

/-- Canonical `k`-linear surjection `M ⊗[k] N →ₗ[k] M ⊗[R] N` sending `x ⊗ₜ[k] y ↦ x ⊗ₜ[R] y`. -/
def kTensorToRTensor : M ⊗[k] N →ₗ[k] M ⊗[R] N :=
  TensorProduct.lift <| LinearMap.mk₂ k (fun (x : M) (y : N) ↦ x ⊗ₜ[R] y)
    TensorProduct.add_tmul
    (fun c x y ↦ by rw [← algebraMap_smul R c x, TensorProduct.smul_tmul', algebraMap_smul])
    TensorProduct.tmul_add
    (fun c x y ↦ by rw [← algebraMap_smul R c y, TensorProduct.tmul_smul, algebraMap_smul])

theorem kTensorToRTensor_def :
    (kTensorToRTensor : M ⊗[k] N →ₗ[k] M ⊗[R] N) =
      TensorProduct.lift (LinearMap.mk₂ k (fun (x : M) (y : N) ↦ x ⊗ₜ[R] y)
        TensorProduct.add_tmul
        (fun c x y ↦ by rw [← algebraMap_smul R c x, TensorProduct.smul_tmul', algebraMap_smul])
        TensorProduct.tmul_add
        (fun c x y ↦ by
          rw [← algebraMap_smul R c y, TensorProduct.tmul_smul, algebraMap_smul])) := by rfl

@[simp] theorem kTensorToRTensor_tmul (x : M) (y : N) :
    kTensorToRTensor (k := k) (R := R) (x ⊗ₜ[k] y) = x ⊗ₜ[R] y := by rfl

/-- Surjectivity of `kTensorToRTensor : M ⊗[k] N →ₗ[k] M ⊗[R] N`. -/
theorem kTensorToRTensor_surjective :
    Function.Surjective (kTensorToRTensor : M ⊗[k] N →ₗ[k] M ⊗[R] N) := by
  intro z; induction z using TensorProduct.inductionOn with
  | tmul x y => exact ⟨x ⊗ₜ[k] y, rfl⟩
  | add z₁ z₂ ih₁ ih₂ =>
    obtain ⟨w₁, rfl⟩ := ih₁; obtain ⟨w₂, rfl⟩ := ih₂; exact ⟨w₁ + w₂, map_add _ _ _⟩

/-- Homogeneous `k`-subspace of `M ⊗[k] N` spanned by `(r • x) ⊗ₜ[k] y - x ⊗ₜ[k] (r • y)`. -/
def kTensorBalancingSubmodule (𝒜 : Γ → Submodule k R) (ℳ : Γ → Submodule k M)
    (𝒩 : Γ → Submodule k N) : Submodule k (M ⊗[k] N) :=
  Submodule.span k {z : M ⊗[k] N | ∃ (p g h : Γ) (r : R) (x : M) (y : N),
    r ∈ 𝒜 p ∧ x ∈ ℳ g ∧ y ∈ 𝒩 h ∧ (r • x) ⊗ₜ[k] y - x ⊗ₜ[k] (r • y) = z}

omit [AddCommGroup Γ] [IsScalarTower k R M] [IsScalarTower k R N] in
theorem kTensorBalancingSubmodule_def (𝒜 : Γ → Submodule k R) (ℳ : Γ → Submodule k M)
    (𝒩 : Γ → Submodule k N) :
    kTensorBalancingSubmodule 𝒜 ℳ 𝒩 =
      Submodule.span k {z : M ⊗[k] N | ∃ (p g h : Γ) (r : R) (x : M) (y : N),
        r ∈ 𝒜 p ∧ x ∈ ℳ g ∧ y ∈ 𝒩 h ∧ (r • x) ⊗ₜ[k] y - x ⊗ₜ[k] (r • y) = z} := by rfl

omit [IsScalarTower k R M] [IsScalarTower k R N] in
/-- Each homogeneous balancing generator lies in `kTensorPieces ℳ 𝒩 (p + g + h)`. -/
theorem sub_tmul_mem_kTensorPieces (𝒜 : Γ → Submodule k R) (ℳ : Γ → Submodule k M)
    [SetLike.GradedSMul 𝒜 ℳ] (𝒩 : Γ → Submodule k N) [SetLike.GradedSMul 𝒜 𝒩]
    {p g h : Γ} {r : R} {x : M} {y : N} (hr : r ∈ 𝒜 p) (hx : x ∈ ℳ g) (hy : y ∈ 𝒩 h) :
    (r • x) ⊗ₜ[k] y - x ⊗ₜ[k] (r • y) ∈ kTensorPieces ℳ 𝒩 (p + g + h) := by
  have h1 := tmul_mem_kTensorPieces ℳ 𝒩 (SetLike.GradedSMul.smul_mem hr hx) hy
  have h2 : x ⊗ₜ[k] (r • y) ∈ kTensorPieces ℳ 𝒩 (p + g + h) := by
    have heq : g + (p + h) = p + g + h := by abel
    exact heq ▸ tmul_mem_kTensorPieces ℳ 𝒩 hx (SetLike.GradedSMul.smul_mem hr hy)
  exact Submodule.sub_mem _ h1 h2

section GradedAlgebraRTensor

variable [DecidableEq Γ] (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜]

omit [IsScalarTower k R N] in
/-- Pure tensors of homogeneous elements lie in the summed-degree piece of `M ⊗[R] N`. -/
theorem tmul_mem_tensorPieces (ℳ : Γ → Submodule k M) (𝒩 : Γ → Submodule k N) {g h : Γ}
    {x : M} {y : N} (hx : x ∈ ℳ g) (hy : y ∈ 𝒩 h) :
    x ⊗ₜ[R] y ∈ tensorPieces 𝒜 ℳ 𝒩 (g + h) := by
  rw [tensorPieces_def]
  exact Submodule.subset_span ⟨0, g, h, by simp, 1, SetLike.one_mem_graded 𝒜, x, hx, y, hy,
    one_smul R _⟩

omit [IsScalarTower k R N] in
/-- Pure-tensor `k`-span description of `tensorPieces 𝒜 ℳ 𝒩 u`. -/
theorem tensorPieces_eq_span (ℳ : Γ → Submodule k M) [SetLike.GradedSMul 𝒜 ℳ]
    (𝒩 : Γ → Submodule k N) (u : Γ) :
    tensorPieces 𝒜 ℳ 𝒩 u = Submodule.span k {z : M ⊗[R] N |
      ∃ g h : Γ, g + h = u ∧ ∃ x ∈ ℳ g, ∃ y ∈ 𝒩 h, x ⊗ₜ[R] y = z} := by
  apply le_antisymm
  · rw [tensorPieces_def]; refine Submodule.span_le.mpr ?_
    rintro _ ⟨p, g, h, rfl, r, hr, x, hx, y, hy, rfl⟩
    rw [TensorProduct.smul_tmul']
    exact Submodule.subset_span
      ⟨p + g, h, rfl, r • x, SetLike.GradedSMul.smul_mem hr hx, y, hy, rfl⟩
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨g, h, rfl, x, hx, y, hy, rfl⟩; exact tmul_mem_tensorPieces 𝒜 ℳ 𝒩 hx hy

omit [IsScalarTower k R N] in
/-- Graded `R`-scalar multiplication on `M ⊗[R] N` with respect to `tensorPieces 𝒜 ℳ 𝒩`. -/
instance instGradedSMulTensorPieces (ℳ : Γ → Submodule k M) (𝒩 : Γ → Submodule k N) :
    SetLike.GradedSMul 𝒜 (tensorPieces 𝒜 ℳ 𝒩) where
  smul_mem q u s z hs hz := by
    rw [tensorPieces_def] at hz
    change ((LinearMap.lsmul R (M ⊗[R] N) s).restrictScalars k) z ∈ tensorPieces 𝒜 ℳ 𝒩 (q + u)
    refine mem_of_mem_span_map ((LinearMap.lsmul R (M ⊗[R] N) s).restrictScalars k) ?_ hz
    rintro _ ⟨p, g, h, rfl, r, hr, x, hx, y, hy, rfl⟩
    rw [tensorPieces_def]
    exact Submodule.subset_span ⟨q + p, g, h, by abel, s * r,
      SetLike.GradedMul.mul_mem hs hr, x, hx, y, hy, mul_smul s r _⟩

omit [GradedAlgebra 𝒜] [IsScalarTower k R M] [IsScalarTower k R N] in
/-- `kTensorBalancingSubmodule 𝒜 ℳ 𝒩` is a graded `k`-submodule of `M ⊗[k] N`. -/
theorem isGradedSubmodule_kTensorBalancingSubmodule
    (ℳ : Γ → Submodule k M) [DirectSum.Decomposition ℳ] [SetLike.GradedSMul 𝒜 ℳ]
    (𝒩 : Γ → Submodule k N) [DirectSum.Decomposition 𝒩] [SetLike.GradedSMul 𝒜 𝒩] :
    IsGradedSubmodule (kTensorPieces ℳ 𝒩) (kTensorBalancingSubmodule 𝒜 ℳ 𝒩) := by
  rw [isGradedSubmodule_def, kTensorBalancingSubmodule_def]
  intro z hz
  induction hz using Submodule.span_induction with
  | mem w hw =>
    intro u; obtain ⟨p, g, h, r, x, y, hr, hx, hy, rfl⟩ := hw
    have hw_deg := sub_tmul_mem_kTensorPieces 𝒜 ℳ 𝒩 hr hx hy
    by_cases hdeg : p + g + h = u
    · subst hdeg; rw [DirectSum.decompose_of_mem_same (kTensorPieces ℳ 𝒩) hw_deg]
      exact Submodule.subset_span ⟨p, g, h, r, x, y, hr, hx, hy, rfl⟩
    · rw [DirectSum.decompose_of_mem_ne (kTensorPieces ℳ 𝒩) hw_deg hdeg]; exact Submodule.zero_mem _
  | zero => simp
  | add a b _ _ iha ihb =>
    intro u; rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add]
    exact Submodule.add_mem _ (iha u) (ihb u)
  | smul c a _ iha =>
    intro u; rw [DirectSum.decompose_smul, DirectSum.smul_apply, Submodule.coe_smul_of_tower]
    exact Submodule.smul_mem _ c (iha u)

omit [IsScalarTower k R M] [IsScalarTower k R N] in
/-- Every balancing difference `(r • x) ⊗ₜ[k] y - x ⊗ₜ[k] (r • y)` lies in
`kTensorBalancingSubmodule 𝒜 ℳ 𝒩`. -/
theorem sub_tmul_mem_kTensorBalancingSubmodule
    (ℳ : Γ → Submodule k M) [DirectSum.Decomposition ℳ]
    (𝒩 : Γ → Submodule k N) [DirectSum.Decomposition 𝒩] (r : R) (x : M) (y : N) :
    (r • x) ⊗ₜ[k] y - x ⊗ₜ[k] (r • y) ∈ kTensorBalancingSubmodule 𝒜 ℳ 𝒩 := by
  classical
  have step1 : ∀ {p g : Γ} {rp : R} {xg : M}, rp ∈ 𝒜 p → xg ∈ ℳ g → ∀ y' : N,
      (rp • xg) ⊗ₜ[k] y' - xg ⊗ₜ[k] (rp • y') ∈ kTensorBalancingSubmodule 𝒜 ℳ 𝒩 := by
    intro p g rp xg hrp hxg y'
    have heq : (rp • xg) ⊗ₜ[k] y' - xg ⊗ₜ[k] (rp • y') =
        ∑ h ∈ (DirectSum.decompose 𝒩 y').support,
          ((rp • xg) ⊗ₜ[k] (DirectSum.decompose 𝒩 y' h : N) -
            xg ⊗ₜ[k] (rp • (DirectSum.decompose 𝒩 y' h : N))) := by
      conv_lhs => rw [← DirectSum.sum_support_decompose 𝒩 y']
      rw [TensorProduct.tmul_sum, Finset.smul_sum, TensorProduct.tmul_sum, ← Finset.sum_sub_distrib]
    rw [heq]
    refine Submodule.sum_mem _ fun h _ ↦ ?_
    rw [kTensorBalancingSubmodule_def]
    exact Submodule.subset_span ⟨p, g, h, rp, xg, _, hrp, hxg, (DirectSum.decompose 𝒩 y' h).2, rfl⟩
  have step2 : ∀ {p : Γ} {rp : R}, rp ∈ 𝒜 p → ∀ x' : M,
      (rp • x') ⊗ₜ[k] y - x' ⊗ₜ[k] (rp • y) ∈ kTensorBalancingSubmodule 𝒜 ℳ 𝒩 := by
    intro p rp hrp x'
    have heq : (rp • x') ⊗ₜ[k] y - x' ⊗ₜ[k] (rp • y) =
        ∑ g ∈ (DirectSum.decompose ℳ x').support,
          ((rp • (DirectSum.decompose ℳ x' g : M)) ⊗ₜ[k] y -
            (DirectSum.decompose ℳ x' g : M) ⊗ₜ[k] (rp • y)) := by
      conv_lhs => rw [← DirectSum.sum_support_decompose ℳ x']
      rw [Finset.smul_sum, TensorProduct.sum_tmul, TensorProduct.sum_tmul, ← Finset.sum_sub_distrib]
    rw [heq]
    exact Submodule.sum_mem _ fun g _ ↦ step1 hrp (DirectSum.decompose ℳ x' g).2 y
  have heq : (r • x) ⊗ₜ[k] y - x ⊗ₜ[k] (r • y) =
      ∑ p ∈ (DirectSum.decompose 𝒜 r).support,
        (((DirectSum.decompose 𝒜 r p : R) • x) ⊗ₜ[k] y -
          x ⊗ₜ[k] ((DirectSum.decompose 𝒜 r p : R) • y)) := by
    conv_lhs => rw [← DirectSum.sum_support_decompose 𝒜 r]
    rw [Finset.sum_smul, Finset.sum_smul, TensorProduct.sum_tmul, TensorProduct.tmul_sum,
      ← Finset.sum_sub_distrib]
  rw [heq]
  exact Submodule.sum_mem _ fun p _ ↦ step2 (DirectSum.decompose 𝒜 r p).2 x

/-- The kernel of `kTensorToRTensor` equals `kTensorBalancingSubmodule 𝒜 ℳ 𝒩`. -/
theorem ker_kTensorToRTensor_eq_kTensorBalancingSubmodule
    (ℳ : Γ → Submodule k M) [DirectSum.Decomposition ℳ] [SetLike.GradedSMul 𝒜 ℳ]
    (𝒩 : Γ → Submodule k N) [DirectSum.Decomposition 𝒩] :
    LinearMap.ker (kTensorToRTensor : M ⊗[k] N →ₗ[k] M ⊗[R] N) =
      kTensorBalancingSubmodule 𝒜 ℳ 𝒩 := by
  classical
  apply le_antisymm
  · let _ : SMulCommClass k R M := IsScalarTower.to_smulCommClass
    have hR_smul : ∀ (s : R), ∀ w ∈ kTensorBalancingSubmodule 𝒜 ℳ 𝒩,
        s • w ∈ kTensorBalancingSubmodule 𝒜 ℳ 𝒩 := by
      intro s w hw
      rw [← DirectSum.sum_support_decompose 𝒜 s, Finset.sum_smul]
      refine Submodule.sum_mem _ fun q _ ↦ ?_
      let sq : R := (DirectSum.decompose 𝒜 s q : R)
      let smulSq : M ⊗[k] N →ₗ[k] M ⊗[k] N :=
        { toFun z := sq • z, map_add' := smul_add sq, map_smul' c z := smul_comm sq c z }
      rw [kTensorBalancingSubmodule_def] at hw
      refine mem_of_mem_span_map smulSq ?_ hw
      rintro _ ⟨p, g, h, r, x, y, hr, hx, hy, rfl⟩
      change sq • ((r • x) ⊗ₜ[k] y - x ⊗ₜ[k] (r • y)) ∈ kTensorBalancingSubmodule 𝒜 ℳ 𝒩
      rw [smul_sub, TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_smul, mul_comm sq r,
        ← smul_smul, kTensorBalancingSubmodule_def]
      exact Submodule.subset_span ⟨p, q + g, h, r, sq • x, y, hr,
        SetLike.GradedSMul.smul_mem (DirectSum.decompose 𝒜 s q).2 hx, hy, rfl⟩
    let LR : Submodule R (M ⊗[k] N) :=
      { carrier := kTensorBalancingSubmodule 𝒜 ℳ 𝒩
        add_mem' := (kTensorBalancingSubmodule 𝒜 ℳ 𝒩).add_mem
        zero_mem' := (kTensorBalancingSubmodule 𝒜 ℳ 𝒩).zero_mem
        smul_mem' := hR_smul }
    let ψBilin : M →ₗ[R] N →ₗ[R] (M ⊗[k] N) ⧸ LR :=
      { toFun x :=
          { toFun y := Submodule.Quotient.mk (p := LR) (x ⊗ₜ[k] y)
            map_add' y₁ y₂ := by rw [TensorProduct.tmul_add, Submodule.Quotient.mk_add]
            map_smul' r y := by
              dsimp
              rw [← Submodule.Quotient.mk_smul, TensorProduct.smul_tmul', Submodule.Quotient.eq]
              change x ⊗ₜ[k] (r • y) - (r • x) ⊗ₜ[k] y ∈ kTensorBalancingSubmodule 𝒜 ℳ 𝒩
              rw [← neg_sub]
              exact Submodule.neg_mem _ (sub_tmul_mem_kTensorBalancingSubmodule 𝒜 ℳ 𝒩 r x y) }
        map_add' x₁ x₂ := by ext y; dsimp; rw [TensorProduct.add_tmul, Submodule.Quotient.mk_add]
        map_smul' r x := by
          ext y; dsimp; rw [← Submodule.Quotient.mk_smul, TensorProduct.smul_tmul'] }
    let ψ : M ⊗[R] N →ₗ[R] (M ⊗[k] N) ⧸ LR := TensorProduct.lift ψBilin
    have hcomp : (ψ.restrictScalars k).comp kTensorToRTensor = LR.mkQ.restrictScalars k :=
      TensorProduct.ext' fun _ _ ↦ rfl
    intro w hw; rw [LinearMap.mem_ker] at hw
    have hmk : LR.mkQ w = 0 := by simpa [hw] using (LinearMap.congr_fun hcomp w).symm
    exact (Submodule.Quotient.mk_eq_zero LR).mp hmk
  · rw [kTensorBalancingSubmodule_def]; refine Submodule.span_le.mpr ?_
    rintro _ ⟨p, g, h, r, x, y, _, _, _, rfl⟩
    change kTensorToRTensor ((r • x) ⊗ₜ[k] y - x ⊗ₜ[k] (r • y)) = 0
    rw [map_sub, kTensorToRTensor_tmul, kTensorToRTensor_tmul, TensorProduct.smul_tmul, sub_self]

/-- `kTensorToRTensor` maps `kTensorPieces ℳ 𝒩 u` onto `tensorPieces 𝒜 ℳ 𝒩 u`. -/
theorem map_kTensorToRTensor_kTensorPieces (ℳ : Γ → Submodule k M) [SetLike.GradedSMul 𝒜 ℳ]
    (𝒩 : Γ → Submodule k N) (u : Γ) :
    (kTensorPieces ℳ 𝒩 u).map (kTensorToRTensor : M ⊗[k] N →ₗ[k] M ⊗[R] N) =
      tensorPieces 𝒜 ℳ 𝒩 u := by
  rw [kTensorPieces_eq_span, tensorPieces_eq_span 𝒜 ℳ 𝒩 u, Submodule.map_span]
  congr 1; ext z; simp only [Set.mem_image]
  constructor
  · rintro ⟨_, ⟨g, h, rfl, x, hx, y, hy, rfl⟩, rfl⟩
    exact ⟨g, h, rfl, x, hx, y, hy, kTensorToRTensor_tmul (k := k) (R := R) x y⟩
  · rintro ⟨g, h, rfl, x, hx, y, hy, rfl⟩
    exact ⟨x ⊗ₜ[k] y, ⟨g, h, rfl, x, hx, y, hy, rfl⟩,
      kTensorToRTensor_tmul (k := k) (R := R) x y⟩

/-- Canonical `k`-linear equivalence
`(M ⊗[k] N) ⧸ kTensorBalancingSubmodule 𝒜 ℳ 𝒩 ≃ₗ[k] M ⊗[R] N`. -/
noncomputable def kTensorQuotBalancingEquiv
    (ℳ : Γ → Submodule k M) [DirectSum.Decomposition ℳ] [SetLike.GradedSMul 𝒜 ℳ]
    (𝒩 : Γ → Submodule k N) [DirectSum.Decomposition 𝒩] :
    ((M ⊗[k] N) ⧸ kTensorBalancingSubmodule 𝒜 ℳ 𝒩) ≃ₗ[k] M ⊗[R] N :=
  (Submodule.quotEquivOfEq _ _
    (ker_kTensorToRTensor_eq_kTensorBalancingSubmodule 𝒜 ℳ 𝒩).symm).trans
    (kTensorToRTensor.quotKerEquivOfSurjective kTensorToRTensor_surjective)

@[simp] theorem kTensorQuotBalancingEquiv_mk
    (ℳ : Γ → Submodule k M) [DirectSum.Decomposition ℳ] [SetLike.GradedSMul 𝒜 ℳ]
    (𝒩 : Γ → Submodule k N) [DirectSum.Decomposition 𝒩] (w : M ⊗[k] N) :
    kTensorQuotBalancingEquiv 𝒜 ℳ 𝒩 (Submodule.Quotient.mk w) = kTensorToRTensor w := by rfl

/-- Internal direct-sum decomposition of `M ⊗[R] N` into `tensorPieces 𝒜 ℳ 𝒩`. -/
theorem isInternal_tensorPieces
    (ℳ : Γ → Submodule k M) [DirectSum.Decomposition ℳ] [SetLike.GradedSMul 𝒜 ℳ]
    (𝒩 : Γ → Submodule k N) [DirectSum.Decomposition 𝒩] [SetLike.GradedSMul 𝒜 𝒩] :
    DirectSum.IsInternal (tensorPieces 𝒜 ℳ 𝒩) := by
  have hL := isGradedSubmodule_kTensorBalancingSubmodule 𝒜 ℳ 𝒩
  have hquot := isInternal_quotientPieces (kTensorPieces ℳ 𝒩) (kTensorBalancingSubmodule 𝒜 ℳ 𝒩) hL
  have hcomp : (kTensorQuotBalancingEquiv 𝒜 ℳ 𝒩).toLinearMap.comp
      ((kTensorBalancingSubmodule 𝒜 ℳ 𝒩).mkQ.restrictScalars k) = kTensorToRTensor := by ext; rfl
  have hfun : tensorPieces 𝒜 ℳ 𝒩 = fun u ↦
      (quotientPieces (kTensorPieces ℳ 𝒩) (kTensorBalancingSubmodule 𝒜 ℳ 𝒩) hL u).map
        (kTensorQuotBalancingEquiv 𝒜 ℳ 𝒩).toLinearMap :=
    funext fun u ↦ by
      rw [quotientPieces_def]; dsimp only
      rw [← Submodule.map_comp, hcomp, map_kTensorToRTensor_kTensorPieces 𝒜 ℳ 𝒩 u]
  rw [hfun]
  exact hquot.map_linearEquiv (kTensorQuotBalancingEquiv 𝒜 ℳ 𝒩)

/-- Canonical `DirectSum.Decomposition` instance on `M ⊗[R] N` from `tensorPieces 𝒜 ℳ 𝒩`. -/
noncomputable instance instDecompositionTensorPieces
    (ℳ : Γ → Submodule k M) [DirectSum.Decomposition ℳ] [SetLike.GradedSMul 𝒜 ℳ]
    (𝒩 : Γ → Submodule k N) [DirectSum.Decomposition 𝒩] [SetLike.GradedSMul 𝒜 𝒩] :
    DirectSum.Decomposition (tensorPieces 𝒜 ℳ 𝒩) :=
  (isInternal_tensorPieces 𝒜 ℳ 𝒩).chooseDecomposition

/-- Piece-level `k`-linear map `kTensorPieces ℳ 𝒩 u →ₗ[k] tensorPieces 𝒜 ℳ 𝒩 u`. -/
def kTensorToRTensorPiece (ℳ : Γ → Submodule k M) [SetLike.GradedSMul 𝒜 ℳ]
    (𝒩 : Γ → Submodule k N) (u : Γ) : kTensorPieces ℳ 𝒩 u →ₗ[k] tensorPieces 𝒜 ℳ 𝒩 u :=
  (kTensorToRTensor.comp (kTensorPieces ℳ 𝒩 u).subtype).codRestrict (tensorPieces 𝒜 ℳ 𝒩 u)
    fun w ↦ by
      rw [← map_kTensorToRTensor_kTensorPieces 𝒜 ℳ 𝒩 u]
      exact Submodule.mem_map_of_mem w.2

theorem kTensorToRTensorPiece_def (ℳ : Γ → Submodule k M) [SetLike.GradedSMul 𝒜 ℳ]
    (𝒩 : Γ → Submodule k N) (u : Γ) :
    kTensorToRTensorPiece 𝒜 ℳ 𝒩 u =
      (kTensorToRTensor.comp (kTensorPieces ℳ 𝒩 u).subtype).codRestrict (tensorPieces 𝒜 ℳ 𝒩 u)
        (fun w ↦ by
          rw [← map_kTensorToRTensor_kTensorPieces 𝒜 ℳ 𝒩 u]
          exact Submodule.mem_map_of_mem w.2) := by rfl

@[simp] theorem coe_kTensorToRTensorPiece_apply (ℳ : Γ → Submodule k M)
    [SetLike.GradedSMul 𝒜 ℳ] (𝒩 : Γ → Submodule k N) (u : Γ) (w : kTensorPieces ℳ 𝒩 u) :
    (kTensorToRTensorPiece 𝒜 ℳ 𝒩 u w : M ⊗[R] N) = kTensorToRTensor (w : M ⊗[k] N) := by rfl

/-- Surjectivity of `kTensorToRTensorPiece 𝒜 ℳ 𝒩 u`. -/
theorem kTensorToRTensorPiece_surjective (ℳ : Γ → Submodule k M) [SetLike.GradedSMul 𝒜 ℳ]
    (𝒩 : Γ → Submodule k N) (u : Γ) :
    Function.Surjective (kTensorToRTensorPiece 𝒜 ℳ 𝒩 u) := by
  intro z
  have hz : (z : M ⊗[R] N) ∈ (kTensorPieces ℳ 𝒩 u).map kTensorToRTensor := by
    rw [map_kTensorToRTensor_kTensorPieces 𝒜 ℳ 𝒩 u]; exact z.2
  obtain ⟨w, hw, hwz⟩ := hz
  exact ⟨⟨w, hw⟩, Subtype.ext hwz⟩

/-- Finiteness over `k` passes from `kTensorPieces ℳ 𝒩 u` to `tensorPieces 𝒜 ℳ 𝒩 u`. -/
theorem finite_tensorPieces_of_finite_kTensorPieces (ℳ : Γ → Submodule k M)
    [SetLike.GradedSMul 𝒜 ℳ] (𝒩 : Γ → Submodule k N) (u : Γ)
    [Module.Finite k (kTensorPieces ℳ 𝒩 u)] : Module.Finite k (tensorPieces 𝒜 ℳ 𝒩 u) :=
  Module.Finite.of_surjective (kTensorToRTensorPiece 𝒜 ℳ 𝒩 u)
    (kTensorToRTensorPiece_surjective 𝒜 ℳ 𝒩 u)

/-- Degree support of `M ⊗[R] N` is contained in that of `M ⊗[k] N`. -/
theorem support_tensorPieces_subset_kTensorPieces (ℳ : Γ → Submodule k M)
    [SetLike.GradedSMul 𝒜 ℳ] (𝒩 : Γ → Submodule k N) :
    {u : Γ | tensorPieces 𝒜 ℳ 𝒩 u ≠ ⊥} ⊆ {u : Γ | kTensorPieces ℳ 𝒩 u ≠ ⊥} := fun u hu hbot ↦
  hu (by rw [← map_kTensorToRTensor_kTensorPieces 𝒜 ℳ 𝒩 u, hbot, Submodule.map_bot])

/-- Degree support of `M ⊗[R] N` lies in `{g | ℳ g ≠ ⊥} + {h | 𝒩 h ≠ ⊥}`. -/
theorem support_tensorPieces_subset_add (ℳ : Γ → Submodule k M) [SetLike.GradedSMul 𝒜 ℳ]
    (𝒩 : Γ → Submodule k N) :
    {u : Γ | tensorPieces 𝒜 ℳ 𝒩 u ≠ ⊥} ⊆ {g : Γ | ℳ g ≠ ⊥} + {h : Γ | 𝒩 h ≠ ⊥} :=
  (support_tensorPieces_subset_kTensorPieces 𝒜 ℳ 𝒩).trans (support_kTensorPieces_subset_add ℳ 𝒩)

end GradedAlgebraRTensor

end RTensorProduct

/-! ### Graded Homogeneity of Tensor-Product Maps and Structural Equivalences -/

section TensorHomogeneity

/-- Canonical `R`-linear equivalence `GradedShift g R ⊗[R] M ≃ₗ[R] GradedShift g M`. -/
def shiftRegularTensorEquiv {Γ₀ R₀ M₀ : Type*} [CommSemiring R₀] [AddCommMonoid M₀] [Module R₀ M₀]
    (g : Γ₀) : GradedShift g R₀ ⊗[R₀] M₀ ≃ₗ[R₀] GradedShift g M₀ :=
  (TensorProduct.congr (GradedShift.equiv g R₀ (R := R₀)).symm (LinearEquiv.refl R₀ M₀)).trans
    ((TensorProduct.lid R₀ M₀).trans (GradedShift.equiv g M₀ (R := R₀)))

theorem shiftRegularTensorEquiv_def {Γ₀ R₀ M₀ : Type*} [CommSemiring R₀] [AddCommMonoid M₀]
    [Module R₀ M₀] (g : Γ₀) :
    shiftRegularTensorEquiv (R₀ := R₀) (M₀ := M₀) g =
      (TensorProduct.congr (GradedShift.equiv g R₀ (R := R₀)).symm (LinearEquiv.refl R₀ M₀)).trans
        ((TensorProduct.lid R₀ M₀).trans (GradedShift.equiv g M₀ (R := R₀))) := by rfl

@[simp] theorem shiftRegularTensorEquiv_tmul {Γ₀ R₀ M₀ : Type*} [CommSemiring R₀]
    [AddCommMonoid M₀] [Module R₀ M₀] (g : Γ₀) (x : GradedShift g R₀) (m : M₀) :
    shiftRegularTensorEquiv g (x ⊗ₜ[R₀] m) = GradedShift.of (g := g) (x.val • m) := by
  simp [shiftRegularTensorEquiv]

@[simp] theorem shiftRegularTensorEquiv_symm_apply {Γ₀ R₀ M₀ : Type*} [CommSemiring R₀]
    [AddCommMonoid M₀] [Module R₀ M₀] (g : Γ₀) (y : GradedShift g M₀) :
    (shiftRegularTensorEquiv (R₀ := R₀) g).symm y =
      GradedShift.of (g := g) (1 : R₀) ⊗ₜ[R₀] y.val := by
  simp [shiftRegularTensorEquiv]

section UnindexedHomogeneity

variable {k Γ R M M' N N' : Type*} [CommRing k] [AddCommGroup Γ] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]
  [AddCommGroup M'] [Module R M'] [Module k M'] [IsScalarTower k R M']
  [AddCommGroup N] [Module R N] [Module k N]
  [AddCommGroup N'] [Module R N'] [Module k N']

/-- `TensorProduct.map φ ψ` of two degree-zero graded `R`-linear maps has degree `0`. -/
theorem isHomogeneous_tensorProduct_map (𝒜 : Γ → Submodule k R)
    {ℳ : Γ → Submodule k M} {ℳ' : Γ → Submodule k M'}
    {𝒩 : Γ → Submodule k N} {𝒩' : Γ → Submodule k N'}
    {φ : M →ₗ[R] M'} {ψ : N →ₗ[R] N'}
    (hφ : TauCeti.LinearMap.IsHomogeneous φ ℳ ℳ' 0)
    (hψ : TauCeti.LinearMap.IsHomogeneous ψ 𝒩 𝒩' 0) :
    TauCeti.LinearMap.IsHomogeneous (TensorProduct.map φ ψ)
      (tensorPieces 𝒜 ℳ 𝒩) (tensorPieces 𝒜 ℳ' 𝒩') 0 := by
  rw [isHomogeneous_zero_iff]; intro u z hz; rw [tensorPieces_def] at hz
  refine mem_of_mem_span_map ((TensorProduct.map φ ψ).restrictScalars k) ?_ hz
  rintro _ ⟨p, g, h, rfl, r, hr, x, hx, y, hy, rfl⟩
  change TensorProduct.map φ ψ (r • (x ⊗ₜ[R] y)) ∈ tensorPieces 𝒜 ℳ' 𝒩' (p + g + h)
  rw [map_smul, TensorProduct.map_tmul, tensorPieces_def]
  exact Submodule.subset_span ⟨p, g, h, rfl, r, hr,
    φ x, (isHomogeneous_zero_iff.mp hφ) g x hx, ψ y, (isHomogeneous_zero_iff.mp hψ) h y hy, rfl⟩

/-- `TensorProduct.comm R M N` is homogeneous of degree `0`. -/
theorem isHomogeneous_tensorProduct_comm [IsScalarTower k R N] (𝒜 : Γ → Submodule k R)
    (ℳ : Γ → Submodule k M) (𝒩 : Γ → Submodule k N) :
    TauCeti.LinearMap.IsHomogeneous (TensorProduct.comm R M N).toLinearMap
      (tensorPieces 𝒜 ℳ 𝒩) (tensorPieces 𝒜 𝒩 ℳ) 0 := by
  rw [isHomogeneous_zero_iff]; intro u z hz; rw [tensorPieces_def] at hz
  refine mem_of_mem_span_map ((TensorProduct.comm R M N).toLinearMap.restrictScalars k) ?_ hz
  rintro _ ⟨p, g, h, rfl, r, hr, x, hx, y, hy, rfl⟩
  change TensorProduct.comm R M N (r • (x ⊗ₜ[R] y)) ∈ tensorPieces 𝒜 𝒩 ℳ (p + g + h)
  rw [map_smul, TensorProduct.comm_tmul, tensorPieces_def]
  exact Submodule.subset_span ⟨p, h, g, by abel, r, hr, y, hy, x, hx, rfl⟩

/-- `(TensorProduct.comm R M N).symm` is homogeneous of degree `0`. -/
theorem isHomogeneous_tensorProduct_comm_symm [IsScalarTower k R N] (𝒜 : Γ → Submodule k R)
    (ℳ : Γ → Submodule k M) (𝒩 : Γ → Submodule k N) :
    TauCeti.LinearMap.IsHomogeneous (TensorProduct.comm R M N).symm.toLinearMap
      (tensorPieces 𝒜 𝒩 ℳ) (tensorPieces 𝒜 ℳ 𝒩) 0 :=
  isHomogeneous_tensorProduct_comm 𝒜 𝒩 ℳ

end UnindexedHomogeneity

section GradedAlgebraHomogeneity

variable {k Γ R L M N : Type*} [CommRing k] [AddCommGroup Γ] [DecidableEq Γ] [CommRing R]
  [Algebra k R] (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜]
  [AddCommGroup L] [Module R L] [Module k L] [IsScalarTower k R L]
  [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]
  [AddCommGroup N] [Module R N] [Module k N]

/-- `TensorProduct.lid R M` is homogeneous of degree `0`. -/
theorem isHomogeneous_tensorProduct_lid (ℳ : Γ → Submodule k M) [SetLike.GradedSMul 𝒜 ℳ] :
    TauCeti.LinearMap.IsHomogeneous (TensorProduct.lid R M).toLinearMap
      (tensorPieces 𝒜 𝒜 ℳ) ℳ 0 := by
  rw [isHomogeneous_zero_iff]; intro u z hz; rw [tensorPieces_def] at hz
  refine mem_of_mem_span_map ((TensorProduct.lid R M).toLinearMap.restrictScalars k) ?_ hz
  rintro _ ⟨p, g, h, rfl, r, hr, a, ha, m, hm, rfl⟩
  change TensorProduct.lid R M (r • (a ⊗ₜ[R] m)) ∈ ℳ (p + g + h)
  rw [map_smul, TensorProduct.lid_tmul, smul_smul]
  exact SetLike.GradedSMul.smul_mem (SetLike.GradedMul.mul_mem hr ha) hm

omit [IsScalarTower k R M] in
/-- `(TensorProduct.lid R M).symm` is homogeneous of degree `0`. -/
theorem isHomogeneous_tensorProduct_lid_symm (ℳ : Γ → Submodule k M) :
    TauCeti.LinearMap.IsHomogeneous (TensorProduct.lid R M).symm.toLinearMap
      ℳ (tensorPieces 𝒜 𝒜 ℳ) 0 := by
  rw [isHomogeneous_zero_iff]; intro u m hm
  simpa using tmul_mem_tensorPieces 𝒜 𝒜 ℳ (SetLike.one_mem_graded 𝒜) hm

/-- `TensorProduct.rid R M` is homogeneous of degree `0`. -/
theorem isHomogeneous_tensorProduct_rid (ℳ : Γ → Submodule k M) [SetLike.GradedSMul 𝒜 ℳ] :
    TauCeti.LinearMap.IsHomogeneous (TensorProduct.rid R M).toLinearMap
      (tensorPieces 𝒜 ℳ 𝒜) ℳ 0 := by
  rw [isHomogeneous_zero_iff]; intro u z hz; rw [tensorPieces_def] at hz
  refine mem_of_mem_span_map ((TensorProduct.rid R M).toLinearMap.restrictScalars k) ?_ hz
  rintro _ ⟨p, g, h, rfl, r, hr, m, hm, a, ha, rfl⟩
  change TensorProduct.rid R M (r • (m ⊗ₜ[R] a)) ∈ ℳ (p + g + h)
  rw [map_smul, TensorProduct.rid_tmul, smul_smul]
  have heq : (p + h) + g = p + g + h := by abel
  exact heq ▸ SetLike.GradedSMul.smul_mem (SetLike.GradedMul.mul_mem hr ha) hm

/-- `(TensorProduct.rid R M).symm` is homogeneous of degree `0`. -/
theorem isHomogeneous_tensorProduct_rid_symm (ℳ : Γ → Submodule k M) :
    TauCeti.LinearMap.IsHomogeneous (TensorProduct.rid R M).symm.toLinearMap
      ℳ (tensorPieces 𝒜 ℳ 𝒜) 0 := by
  rw [isHomogeneous_zero_iff]; intro u m hm
  simpa using tmul_mem_tensorPieces 𝒜 ℳ 𝒜 hm (SetLike.one_mem_graded 𝒜)

/-- `TensorProduct.assoc R L M N` is homogeneous of degree `0`. -/
theorem isHomogeneous_tensorProduct_assoc (ℒ : Γ → Submodule k L) (ℳ : Γ → Submodule k M)
    (𝒩 : Γ → Submodule k N) :
    TauCeti.LinearMap.IsHomogeneous (TensorProduct.assoc R L M N).toLinearMap
      (tensorPieces 𝒜 (tensorPieces 𝒜 ℒ ℳ) 𝒩) (tensorPieces 𝒜 ℒ (tensorPieces 𝒜 ℳ 𝒩)) 0 := by
  rw [isHomogeneous_zero_iff]; intro u z hz; rw [tensorPieces_def] at hz
  refine mem_of_mem_span_map ((TensorProduct.assoc R L M N).toLinearMap.restrictScalars k) ?_ hz
  rintro _ ⟨p, g, h, rfl, r, hr, w, hw, n, hn, rfl⟩
  let φ : L ⊗[R] M →ₗ[k] L ⊗[R] (M ⊗[R] N) :=
    { toFun v := TensorProduct.assoc R L M N (r • (v ⊗ₜ[R] n))
      map_add' v₁ v₂ := by rw [TensorProduct.add_tmul, smul_add, map_add]
      map_smul' c v := by
        dsimp
        rw [← algebraMap_smul R c v, ← TensorProduct.smul_tmul', smul_comm r, map_smul,
          algebraMap_smul] }
  rw [tensorPieces_def] at hw; refine mem_of_mem_span_map φ ?_ hw
  rintro _ ⟨q, a, b, rfl, s, hs, l, hl, m, hm, rfl⟩
  change TensorProduct.assoc R L M N (r • ((s • (l ⊗ₜ[R] m)) ⊗ₜ[R] n)) ∈
    tensorPieces 𝒜 ℒ (tensorPieces 𝒜 ℳ 𝒩) (p + (q + a + b) + h)
  rw [← TensorProduct.smul_tmul', smul_smul, map_smul, TensorProduct.assoc_tmul, tensorPieces_def]
  exact Submodule.subset_span ⟨p + q, a, b + h, by abel, r * s, SetLike.GradedMul.mul_mem hr hs,
    l, hl, m ⊗ₜ[R] n, tmul_mem_tensorPieces 𝒜 ℳ 𝒩 hm hn, rfl⟩

/-- `(TensorProduct.assoc R L M N).symm` is homogeneous of degree `0`. -/
theorem isHomogeneous_tensorProduct_assoc_symm (ℒ : Γ → Submodule k L) (ℳ : Γ → Submodule k M)
    (𝒩 : Γ → Submodule k N) :
    TauCeti.LinearMap.IsHomogeneous (TensorProduct.assoc R L M N).symm.toLinearMap
      (tensorPieces 𝒜 ℒ (tensorPieces 𝒜 ℳ 𝒩)) (tensorPieces 𝒜 (tensorPieces 𝒜 ℒ ℳ) 𝒩) 0 := by
  rw [isHomogeneous_zero_iff]; intro u z hz; rw [tensorPieces_def] at hz
  refine mem_of_mem_span_map
    ((TensorProduct.assoc R L M N).symm.toLinearMap.restrictScalars k) ?_ hz
  rintro _ ⟨p, a, g, rfl, r, hr, l, hl, w, hw, rfl⟩
  let φ : M ⊗[R] N →ₗ[k] (L ⊗[R] M) ⊗[R] N :=
    { toFun v := (TensorProduct.assoc R L M N).symm (r • (l ⊗ₜ[R] v))
      map_add' v₁ v₂ := by rw [TensorProduct.tmul_add, smul_add, map_add]
      map_smul' c v := by
        dsimp
        rw [← algebraMap_smul R c v, TensorProduct.tmul_smul, smul_comm r, map_smul,
          algebraMap_smul] }
  rw [tensorPieces_def] at hw; refine mem_of_mem_span_map φ ?_ hw
  rintro _ ⟨q, b, h, rfl, s, hs, m, hm, n, hn, rfl⟩
  change (TensorProduct.assoc R L M N).symm (r • (l ⊗ₜ[R] (s • (m ⊗ₜ[R] n)))) ∈
    tensorPieces 𝒜 (tensorPieces 𝒜 ℒ ℳ) 𝒩 (p + a + (q + b + h))
  rw [TensorProduct.tmul_smul, smul_smul, map_smul, TensorProduct.assoc_symm_tmul,
    tensorPieces_def]
  exact Submodule.subset_span ⟨p + q, a + b, h, by abel, r * s, SetLike.GradedMul.mul_mem hr hs,
    l ⊗ₜ[R] m, tmul_mem_tensorPieces 𝒜 ℒ ℳ hl hm, n, hn, rfl⟩

/-- `shiftRegularTensorEquiv g` is homogeneous of degree `0`. -/
theorem isHomogeneous_shiftRegularTensorEquiv (ℳ : Γ → Submodule k M) [SetLike.GradedSMul 𝒜 ℳ]
    (g : Γ) :
    TauCeti.LinearMap.IsHomogeneous (shiftRegularTensorEquiv (R₀ := R) (M₀ := M) g).toLinearMap
      (tensorPieces 𝒜 (shiftPieces 𝒜 g) ℳ) (shiftPieces ℳ g) 0 := by
  rw [isHomogeneous_zero_iff]; intro u z hz; rw [tensorPieces_def] at hz
  refine mem_of_mem_span_map
    ((shiftRegularTensorEquiv (R₀ := R) (M₀ := M) g).toLinearMap.restrictScalars k) ?_ hz
  rintro _ ⟨p, q, h, rfl, r, hr, x, hx, m, hm, rfl⟩
  change shiftRegularTensorEquiv g (r • (x ⊗ₜ[R] m)) ∈ shiftPieces ℳ g (p + q + h)
  rw [map_smul, shiftRegularTensorEquiv_tmul, mem_shiftPieces_iff, GradedShift.val_smul,
    smul_smul]
  rw [mem_shiftPieces_iff] at hx
  have heq : (p + (g + q)) + h = g + (p + q + h) := by abel
  exact heq ▸ SetLike.GradedSMul.smul_mem (SetLike.GradedMul.mul_mem hr hx) hm

omit [IsScalarTower k R M] in
/-- `(shiftRegularTensorEquiv g).symm` is homogeneous of degree `0`. -/
theorem isHomogeneous_shiftRegularTensorEquiv_symm (ℳ : Γ → Submodule k M) (g : Γ) :
    TauCeti.LinearMap.IsHomogeneous
      (shiftRegularTensorEquiv (R₀ := R) (M₀ := M) g).symm.toLinearMap
      (shiftPieces ℳ g) (tensorPieces 𝒜 (shiftPieces 𝒜 g) ℳ) 0 := by
  rw [isHomogeneous_zero_iff]; intro u y hy; rw [mem_shiftPieces_iff] at hy
  have hone : GradedShift.of (g := g) (1 : R) ∈ shiftPieces 𝒜 g (-g) := by
    rw [mem_shiftPieces_iff, add_neg_cancel]; exact SetLike.one_mem_graded 𝒜
  have hmem := tmul_mem_tensorPieces 𝒜 (shiftPieces 𝒜 g) ℳ hone hy
  have heq : -g + (g + u) = u := by abel
  simpa [heq] using hmem

end GradedAlgebraHomogeneity

end TensorHomogeneity

/-! ### Iterated Tensor Powers `⨂[R]^i : Fin n, M` -/

section IteratedTensorPower

/-- Canonical `R`-linear equivalence
`(⨂[R]^i : Fin n, M) ⊗[R] M ≃ₗ[R] (⨂[R]^i : Fin (n + 1), M)`. -/
noncomputable def piTensorSuccEquiv (R₀ M₀ : Type*) [CommSemiring R₀] [AddCommMonoid M₀]
    [Module R₀ M₀] (n : ℕ) :
    (PiTensorProduct R₀ (fun _ : Fin n ↦ M₀)) ⊗[R₀] M₀ ≃ₗ[R₀]
      PiTensorProduct R₀ (fun _ : Fin (n + 1) ↦ M₀) :=
  (TensorProduct.congr (LinearEquiv.refl R₀ _)
    (PiTensorProduct.subsingletonEquiv (s := fun _ : Fin 1 ↦ M₀) 0).symm).trans
    TensorPower.mulEquiv

@[simp] theorem piTensorSuccEquiv_tprod_tmul {R₀ M₀ : Type*} [CommSemiring R₀]
    [AddCommMonoid M₀] [Module R₀ M₀] (n : ℕ) (a : Fin n → M₀) (m : M₀) :
    piTensorSuccEquiv R₀ M₀ n (PiTensorProduct.tprod R₀ a ⊗ₜ[R₀] m) =
      PiTensorProduct.tprod R₀ (Fin.append a (fun _ : Fin 1 ↦ m)) := by
  simp only [piTensorSuccEquiv, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    LinearEquiv.refl_apply, PiTensorProduct.subsingletonEquiv_symm_apply']
  rw [← TensorPower.gMul_def, TensorPower.tprod_mul_tprod]

section PiTensorPieces

variable {k Γ R M : Type*} [CommRing k] [AddCommGroup Γ] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M] [Module k M]

/-- Homogeneous pieces of the `n`-fold tensor power `PiTensorProduct R (fun _ : Fin n ↦ M)`. -/
def piTensorPieces (𝒜 : Γ → Submodule k R) (ℳ : Γ → Submodule k M) (n : ℕ) (g : Γ) :
    Submodule k (PiTensorProduct R (fun _ : Fin n ↦ M)) :=
  Submodule.span k {z | ∃ (p : Γ) (r : R) (h : Fin n → Γ) (x : Fin n → M),
    r ∈ 𝒜 p ∧ (∀ i, x i ∈ ℳ (h i)) ∧ p + ∑ i, h i = g ∧ r • PiTensorProduct.tprod R x = z}

theorem piTensorPieces_def (𝒜 : Γ → Submodule k R) (ℳ : Γ → Submodule k M) (n : ℕ) :
    piTensorPieces 𝒜 ℳ n = fun g ↦
      Submodule.span k {z | ∃ (p : Γ) (r : R) (h : Fin n → Γ) (x : Fin n → M),
        r ∈ 𝒜 p ∧ (∀ i, x i ∈ ℳ (h i)) ∧ p + ∑ i, h i = g ∧
          r • PiTensorProduct.tprod R x = z} := by rfl

/-- In tensor degree `n = 0`, `piTensorPieces 𝒜 ℳ 0 g` is the image of `𝒜 g`. -/
theorem map_isEmptyEquiv_symm_eq_piTensorPieces_zero (𝒜 : Γ → Submodule k R)
    (ℳ : Γ → Submodule k M) (g : Γ) :
    (𝒜 g).map
      ((PiTensorProduct.isEmptyEquiv (Fin 0)
        (R := R) (s := fun _ : Fin 0 ↦ M)).symm.restrictScalars k).toLinearMap =
      piTensorPieces 𝒜 ℳ 0 g := by
  apply le_antisymm
  · rintro _ ⟨r, hr, rfl⟩; rw [piTensorPieces_def]
    exact Submodule.subset_span
      ⟨g, r, Fin.elim0, isEmptyElim, hr, fun i ↦ Fin.elim0 i, by simp, rfl⟩
  · rw [piTensorPieces_def]; refine Submodule.span_le.mpr ?_
    rintro _ ⟨p, r, h, x, hr, _, hsum, rfl⟩
    have hp : p = g := by simpa using hsum
    subst hp; rw [Subsingleton.elim x isEmptyElim]; exact ⟨r, hr, rfl⟩

/-- Support of `piTensorPieces 𝒜 ℳ 0` equals the support of `𝒜`. -/
theorem support_piTensorPieces_zero (𝒜 : Γ → Submodule k R) (ℳ : Γ → Submodule k M) :
    {g : Γ | piTensorPieces 𝒜 ℳ 0 g ≠ ⊥} = {g : Γ | 𝒜 g ≠ ⊥} := by
  ext g
  let e := (PiTensorProduct.isEmptyEquiv (Fin 0)
    (R := R) (s := fun _ : Fin 0 ↦ M)).symm.restrictScalars k
  have hbot : piTensorPieces 𝒜 ℳ 0 g = ⊥ ↔ 𝒜 g = ⊥ := by
    rw [← map_isEmptyEquiv_symm_eq_piTensorPieces_zero 𝒜 ℳ g]
    refine ⟨fun h ↦ (Submodule.eq_bot_iff _).mpr fun r hr ↦ ?_,
      fun h ↦ by rw [h, Submodule.map_bot]⟩
    exact e.injective (((Submodule.mem_bot k).mp (h ▸ Submodule.mem_map_of_mem hr)).trans
      (map_zero e).symm)
  exact not_congr hbot

/-- Finiteness over `k` of `piTensorPieces 𝒜 ℳ 0 g` transfers from `𝒜 g`. -/
theorem finite_piTensorPieces_zero (𝒜 : Γ → Submodule k R) (ℳ : Γ → Submodule k M) (g : Γ)
    [Module.Finite k (𝒜 g)] : Module.Finite k (piTensorPieces 𝒜 ℳ 0 g) :=
  finite_of_map_eq _ (map_isEmptyEquiv_symm_eq_piTensorPieces_zero 𝒜 ℳ g)

section GradedPiTensorPieces

variable [DecidableEq Γ] [IsScalarTower k R M] (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜]

omit [IsScalarTower k R M] in
/-- Pure tensors `tprod R x` of homogeneous elements belong to `piTensorPieces 𝒜 ℳ n (∑ i, h i)`. -/
theorem tprod_mem_piTensorPieces (ℳ : Γ → Submodule k M) (n : ℕ) {h : Fin n → Γ}
    {x : Fin n → M} (hx : ∀ i, x i ∈ ℳ (h i)) :
    PiTensorProduct.tprod R x ∈ piTensorPieces 𝒜 ℳ n (∑ i, h i) := by
  rw [piTensorPieces_def]
  exact Submodule.subset_span ⟨0, 1, h, x, SetLike.one_mem_graded 𝒜, hx, zero_add _, one_smul R _⟩

omit [IsScalarTower k R M] in
/-- Pure-tensor `k`-span characterization of `piTensorPieces 𝒜 ℳ n g` for `0 < n`. -/
theorem piTensorPieces_eq_span_of_pos (ℳ : Γ → Submodule k M) [SetLike.GradedSMul 𝒜 ℳ] {n : ℕ}
    (hn : 0 < n) (g : Γ) :
    piTensorPieces 𝒜 ℳ n g = Submodule.span k {z | ∃ (h : Fin n → Γ) (x : Fin n → M),
      (∀ i, x i ∈ ℳ (h i)) ∧ ∑ i, h i = g ∧ PiTensorProduct.tprod R x = z} := by
  rw [piTensorPieces_def]
  exact multilinear_span_smul_eq_span_of_pos 𝒜 ℳ hn (PiTensorProduct.tprod R) g

omit [IsScalarTower k R M] in
/-- Graded `R`-scalar multiplication on `PiTensorProduct R (fun _ : Fin n ↦ M)`. -/
instance instGradedSMulPiTensorPieces (ℳ : Γ → Submodule k M) (n : ℕ) :
    SetLike.GradedSMul 𝒜 (piTensorPieces 𝒜 ℳ n) where
  smul_mem q g s z hs hz := by
    rw [piTensorPieces_def] at hz
    change ((LinearMap.lsmul R _ s).restrictScalars k) z ∈ piTensorPieces 𝒜 ℳ n (q + g)
    refine mem_of_mem_span_map ((LinearMap.lsmul R _ s).restrictScalars k) ?_ hz
    rintro _ ⟨p, r, h, x, hr, hx, rfl, rfl⟩
    rw [piTensorPieces_def]
    exact Submodule.subset_span
      ⟨q + p, s * r, h, x, SetLike.GradedMul.mul_mem hs hr, hx, by abel, mul_smul s r _⟩

omit [IsScalarTower k R M] in
/-- Inductive step identifying `piTensorPieces 𝒜 ℳ (n + 1) g` via `piTensorSuccEquiv R M n`. -/
theorem map_piTensorSuccEquiv_tensorPieces (ℳ : Γ → Submodule k M) [SetLike.GradedSMul 𝒜 ℳ]
    (n : ℕ) (g : Γ) :
    (tensorPieces 𝒜 (piTensorPieces 𝒜 ℳ n) ℳ g).map
      ((piTensorSuccEquiv R M n).restrictScalars k).toLinearMap =
      piTensorPieces 𝒜 ℳ (n + 1) g := by
  apply le_antisymm
  · rintro _ ⟨z, hz, rfl⟩
    rw [tensorPieces_eq_span 𝒜 (piTensorPieces 𝒜 ℳ n) ℳ g] at hz
    refine mem_of_mem_span_map ((piTensorSuccEquiv R M n).restrictScalars k).toLinearMap ?_ hz
    rintro _ ⟨u, v, rfl, w, hw, m, hm, rfl⟩
    let φ : PiTensorProduct R (fun _ : Fin n ↦ M) →ₗ[k]
        PiTensorProduct R (fun _ : Fin (n + 1) ↦ M) :=
      { toFun a := piTensorSuccEquiv R M n (a ⊗ₜ[R] m)
        map_add' a₁ a₂ := by rw [TensorProduct.add_tmul, map_add]
        map_smul' c a := by
          dsimp
          rw [← algebraMap_smul R c a, ← TensorProduct.smul_tmul', map_smul, algebraMap_smul] }
    rw [piTensorPieces_def] at hw; refine mem_of_mem_span_map φ ?_ hw
    rintro _ ⟨p, r, h₀, a, hr, ha, rfl, rfl⟩
    change piTensorSuccEquiv R M n ((r • PiTensorProduct.tprod R a) ⊗ₜ[R] m) ∈
      piTensorPieces 𝒜 ℳ (n + 1) ((p + ∑ i, h₀ i) + v)
    rw [← TensorProduct.smul_tmul', map_smul, piTensorSuccEquiv_tprod_tmul]
    let h' : Fin (n + 1) → Γ := Fin.append h₀ (fun _ : Fin 1 ↦ v)
    let x' : Fin (n + 1) → M := Fin.append a (fun _ : Fin 1 ↦ m)
    have hx' : ∀ j : Fin (n + 1), x' j ∈ ℳ (h' j) := fun j ↦
      Fin.addCases (fun i ↦ by simp only [x', h', Fin.append_left]; exact ha i)
        (fun _ ↦ by simp only [x', h', Fin.append_right]; exact hm) j
    have hsum' : p + ∑ j : Fin (n + 1), h' j = (p + ∑ i : Fin n, h₀ i) + v := by
      rw [Fin.sum_univ_castSucc]
      have hcast : ∀ i : Fin n, h' i.castSucc = h₀ i := fun i ↦ Fin.append_left h₀ _ i
      have hlast : h' (Fin.last n) = v := by
        have hl : Fin.last n = Fin.natAdd n (0 : Fin 1) := Fin.ext (Nat.add_zero n).symm
        dsimp only [h']; rw [hl, Fin.append_right]
      simp_rw [hcast, hlast]; abel
    rw [piTensorPieces_def]; exact Submodule.subset_span ⟨p, r, h', x', hr, hx', hsum', rfl⟩
  · rw [piTensorPieces_eq_span_of_pos 𝒜 ℳ (Nat.succ_pos n) g]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨h, x, hx, rfl, rfl⟩
    let iLast : Fin (n + 1) := Fin.natAdd n (0 : Fin 1)
    let a : Fin n → M := fun i ↦ x (Fin.castAdd 1 i)
    let h₀ : Fin n → Γ := fun i ↦ h (Fin.castAdd 1 i)
    have hx_eq : Fin.append a (fun _ : Fin 1 ↦ x iLast) = x := by
      have hm_eq : (fun i : Fin 1 ↦ x (Fin.natAdd n i)) = (fun _ : Fin 1 ↦ x iLast) := by
        ext i; rw [Subsingleton.elim i 0]
      rw [← hm_eq, Fin.append_castAdd_natAdd]
    have hsum : (∑ i : Fin n, h₀ i) + h iLast = ∑ j : Fin (n + 1), h j := by
      rw [Fin.sum_univ_castSucc]
      have hl : iLast = Fin.last n := Fin.ext (Nat.add_zero n)
      simp only [h₀, hl]; rfl
    refine ⟨PiTensorProduct.tprod R a ⊗ₜ[R] x iLast, ?_, ?_⟩
    · rw [← hsum]
      exact tmul_mem_tensorPieces 𝒜 (piTensorPieces 𝒜 ℳ n) ℳ
        (tprod_mem_piTensorPieces 𝒜 ℳ n fun i ↦ hx (Fin.castAdd 1 i)) (hx iLast)
    · change piTensorSuccEquiv R M n (PiTensorProduct.tprod R a ⊗ₜ[R] x iLast) =
        PiTensorProduct.tprod R x
      rw [piTensorSuccEquiv_tprod_tmul, hx_eq]

/-- Internal direct-sum decomposition of `⨂[R]^i : Fin n, M` into `piTensorPieces 𝒜 ℳ n`. -/
theorem isInternal_piTensorPieces (ℳ : Γ → Submodule k M) [DirectSum.Decomposition ℳ]
    [SetLike.GradedSMul 𝒜 ℳ] (n : ℕ) : DirectSum.IsInternal (piTensorPieces 𝒜 ℳ n) := by
  induction n with
  | zero =>
    have hfun : piTensorPieces 𝒜 ℳ 0 = fun g ↦ (𝒜 g).map
        ((PiTensorProduct.isEmptyEquiv (Fin 0)
          (R := R) (s := fun _ : Fin 0 ↦ M)).symm.restrictScalars k).toLinearMap :=
      funext fun g ↦ (map_isEmptyEquiv_symm_eq_piTensorPieces_zero 𝒜 ℳ g).symm
    rw [hfun]
    exact (DirectSum.Decomposition.isInternal 𝒜).map_linearEquiv
      ((PiTensorProduct.isEmptyEquiv (Fin 0)
        (R := R) (s := fun _ : Fin 0 ↦ M)).symm.restrictScalars k)
  | succ n ih =>
    let _ : DirectSum.Decomposition (piTensorPieces 𝒜 ℳ n) := ih.chooseDecomposition
    have hfun : piTensorPieces 𝒜 ℳ (n + 1) = fun g ↦
        (tensorPieces 𝒜 (piTensorPieces 𝒜 ℳ n) ℳ g).map
          ((piTensorSuccEquiv R M n).restrictScalars k).toLinearMap :=
      funext fun g ↦ (map_piTensorSuccEquiv_tensorPieces 𝒜 ℳ n g).symm
    rw [hfun]
    exact (isInternal_tensorPieces 𝒜 (piTensorPieces 𝒜 ℳ n) ℳ).map_linearEquiv
      ((piTensorSuccEquiv R M n).restrictScalars k)

/-- Canonical `DirectSum.Decomposition` instance on `⨂[R]^i : Fin n, M`. -/
noncomputable instance instDecompositionPiTensorPieces (ℳ : Γ → Submodule k M)
    [DirectSum.Decomposition ℳ] [SetLike.GradedSMul 𝒜 ℳ] (n : ℕ) :
    DirectSum.Decomposition (piTensorPieces 𝒜 ℳ n) :=
  (isInternal_piTensorPieces 𝒜 ℳ n).chooseDecomposition

/-- Inductive support containment for `piTensorPieces 𝒜 ℳ (n + 1)`. -/
theorem support_piTensorPieces_succ_subset (ℳ : Γ → Submodule k M) [SetLike.GradedSMul 𝒜 ℳ]
    (n : ℕ) :
    {g : Γ | piTensorPieces 𝒜 ℳ (n + 1) g ≠ ⊥} ⊆
      {g : Γ | piTensorPieces 𝒜 ℳ n g ≠ ⊥} + {h : Γ | ℳ h ≠ ⊥} := fun g hg ↦
  support_tensorPieces_subset_add 𝒜 (piTensorPieces 𝒜 ℳ n) ℳ fun hbot ↦
    hg (by rw [← map_piTensorSuccEquiv_tensorPieces 𝒜 ℳ n g, hbot, Submodule.map_bot])

omit [IsScalarTower k R M] in
/-- Finiteness over `k` of `piTensorPieces 𝒜 ℳ (n + 1) g` transfers from `tensorPieces`. -/
theorem finite_piTensorPieces_succ (ℳ : Γ → Submodule k M) [SetLike.GradedSMul 𝒜 ℳ]
    (n : ℕ) (g : Γ) [Module.Finite k (tensorPieces 𝒜 (piTensorPieces 𝒜 ℳ n) ℳ g)] :
    Module.Finite k (piTensorPieces 𝒜 ℳ (n + 1) g) :=
  finite_of_map_eq _ (map_piTensorSuccEquiv_tensorPieces 𝒜 ℳ n g)

end GradedPiTensorPieces

end PiTensorPieces

end IteratedTensorPower

/-! ### Alternating Tensor Submodules and Graded Exterior Powers -/

section ExteriorPower

/-- The `R`-submodule of `⨂[R]^i : Fin n, M` spanned by pure tensors with a repeated entry. -/
def alternatingPiSubmodule (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M] [Module R M]
    (n : ℕ) : Submodule R (PiTensorProduct R (fun _ : Fin n ↦ M)) :=
  Submodule.span R {z | ∃ (x : Fin n → M) (i j : Fin n),
    i ≠ j ∧ x i = x j ∧ PiTensorProduct.tprod R x = z}

theorem alternatingPiSubmodule_def (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M]
    [Module R M] (n : ℕ) :
    alternatingPiSubmodule R M n = Submodule.span R {z | ∃ (x : Fin n → M) (i j : Fin n),
      i ≠ j ∧ x i = x j ∧ PiTensorProduct.tprod R x = z} := by rfl

section HomogeneousAlternating

variable {k Γ R M : Type*} [CommRing k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M] [Module k M]

/-- The `R`-submodule of `⨂[R]^i : Fin n, M` spanned by homogeneous repeated-entry pure tensors
together with homogeneous swap sums `tprod R x + tprod R (x ∘ Equiv.swap j ℓ)`. -/
def homogAlternatingPiSubmodule (𝒜 : Γ → Submodule k R) (ℳ : Γ → Submodule k M) (n : ℕ) :
    Submodule R (PiTensorProduct R (fun _ : Fin n ↦ M)) :=
  Submodule.span R
    ({z | ∃ (p : Γ) (r : R) (h : Fin n → Γ) (x : Fin n → M) (i j : Fin n),
        r ∈ 𝒜 p ∧ (∀ m, x m ∈ ℳ (h m)) ∧ i ≠ j ∧ x i = x j ∧
        r • PiTensorProduct.tprod R x = z} ∪
     {z | ∃ (p : Γ) (r : R) (h : Fin n → Γ) (x : Fin n → M) (j ℓ : Fin n),
        r ∈ 𝒜 p ∧ (∀ m, x m ∈ ℳ (h m)) ∧ j ≠ ℓ ∧
        r • (PiTensorProduct.tprod R x + PiTensorProduct.tprod R (x ∘ Equiv.swap j ℓ)) = z})

theorem homogAlternatingPiSubmodule_def (𝒜 : Γ → Submodule k R) (ℳ : Γ → Submodule k M)
    (n : ℕ) :
    homogAlternatingPiSubmodule 𝒜 ℳ n = Submodule.span R
      ({z | ∃ (p : Γ) (r : R) (h : Fin n → Γ) (x : Fin n → M) (i j : Fin n),
          r ∈ 𝒜 p ∧ (∀ m, x m ∈ ℳ (h m)) ∧ i ≠ j ∧ x i = x j ∧
          r • PiTensorProduct.tprod R x = z} ∪
       {z | ∃ (p : Γ) (r : R) (h : Fin n → Γ) (x : Fin n → M) (j ℓ : Fin n),
          r ∈ 𝒜 p ∧ (∀ m, x m ∈ ℳ (h m)) ∧ j ≠ ℓ ∧
          r • (PiTensorProduct.tprod R x + PiTensorProduct.tprod R (x ∘ Equiv.swap j ℓ)) = z}) := by
  rfl

/-- Pure-generator span characterization of `homogAlternatingPiSubmodule 𝒜 ℳ n`. -/
theorem homogAlternatingPiSubmodule_eq_span [AddCommGroup Γ] [DecidableEq Γ]
    (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜] (ℳ : Γ → Submodule k M) (n : ℕ) :
    homogAlternatingPiSubmodule 𝒜 ℳ n = Submodule.span R
      ({z | ∃ (h : Fin n → Γ) (x : Fin n → M) (i j : Fin n),
          (∀ m, x m ∈ ℳ (h m)) ∧ i ≠ j ∧ x i = x j ∧ PiTensorProduct.tprod R x = z} ∪
       {z | ∃ (h : Fin n → Γ) (x : Fin n → M) (j ℓ : Fin n),
          (∀ m, x m ∈ ℳ (h m)) ∧ j ≠ ℓ ∧
          PiTensorProduct.tprod R x + PiTensorProduct.tprod R (x ∘ Equiv.swap j ℓ) = z}) := by
  apply le_antisymm
  · rw [homogAlternatingPiSubmodule_def]; refine Submodule.span_le.mpr ?_
    rintro z (⟨_, r, h, x, i, j, _, hx, hij, hxij, rfl⟩ | ⟨_, r, h, x, j, ℓ, _, hx, hjℓ, rfl⟩)
    · exact Submodule.smul_mem _ r (Submodule.subset_span (Or.inl ⟨h, x, i, j, hx, hij, hxij, rfl⟩))
    · exact Submodule.smul_mem _ r (Submodule.subset_span (Or.inr ⟨h, x, j, ℓ, hx, hjℓ, rfl⟩))
  · refine Submodule.span_le.mpr ?_
    rintro z (⟨h, x, i, j, hx, hij, hxij, rfl⟩ | ⟨h, x, j, ℓ, hx, hjℓ, rfl⟩)
    · rw [homogAlternatingPiSubmodule_def]
      exact Submodule.subset_span
        (Or.inl ⟨0, 1, h, x, i, j, SetLike.one_mem_graded 𝒜, hx, hij, hxij, one_smul R _⟩)
    · rw [homogAlternatingPiSubmodule_def]
      exact Submodule.subset_span
        (Or.inr ⟨0, 1, h, x, j, ℓ, SetLike.one_mem_graded 𝒜, hx, hjℓ, one_smul R _⟩)

/-- Equality between `alternatingPiSubmodule R M n` and `homogAlternatingPiSubmodule 𝒜 ℳ n`. -/
theorem alternatingPiSubmodule_eq_homogAlternatingPiSubmodule [AddCommGroup Γ] [DecidableEq Γ]
    (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜] (ℳ : Γ → Submodule k M) [DirectSum.Decomposition ℳ]
    (n : ℕ) : alternatingPiSubmodule R M n = homogAlternatingPiSubmodule 𝒜 ℳ n := by
  classical
  rw [homogAlternatingPiSubmodule_eq_span 𝒜 ℳ n]
  apply le_antisymm
  · rw [alternatingPiSubmodule_def]; refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, i, j, hij, hxij, rfl⟩
    let S : Finset Γ :=
      (Finset.univ : Finset (Fin n)).biUnion fun r ↦ (DirectSum.decompose ℳ (x r)).support
    have hx_sum : ∀ r : Fin n, x r = ∑ g ∈ S, (DirectSum.decompose ℳ (x r) g : M) := fun r ↦ by
      conv_lhs => rw [← DirectSum.sum_support_decompose ℳ (x r)]
      have hsub : (DirectSum.decompose ℳ (x r)).support ⊆ S :=
        Finset.subset_biUnion_of_mem (fun a : Fin n ↦ (DirectSum.decompose ℳ (x a)).support)
          (Finset.mem_univ r)
      refine Finset.sum_subset hsub fun g _ hg ↦ ?_
      have hz : DirectSum.decompose ℳ (x r) g = 0 := DFinsupp.notMem_support_iff.mp hg
      rw [hz, Submodule.coe_zero]
    let y : (Fin n → Γ) → (Fin n → M) := fun h r ↦ (DirectSum.decompose ℳ (x r) (h r) : M)
    have hy_deg : ∀ (h : Fin n → Γ) (r : Fin n), y h r ∈ ℳ (h r) :=
      fun h r ↦ (DirectSum.decompose ℳ (x r) (h r)).2
    have htprod_expand : PiTensorProduct.tprod R x =
        ∑ h ∈ Fintype.piFinset (fun _ : Fin n ↦ S), PiTensorProduct.tprod R (y h) := by
      conv_lhs => rw [funext hx_sum]
      exact (PiTensorProduct.tprod R).map_sum_finset
        (fun r g ↦ (DirectSum.decompose ℳ (x r) g : M)) (fun _ : Fin n ↦ S)
    rw [htprod_expand]
    let T := Fintype.piFinset (fun _ : Fin n ↦ S)
    let T_off := T.filter fun h : Fin n → Γ ↦ h i ≠ h j
    rw [← Finset.sum_filter_add_sum_filter_not T (fun h : Fin n → Γ ↦ h i = h j)]
    refine Submodule.add_mem _ ?_ ?_
    · refine Submodule.sum_mem _ fun h hh ↦ ?_
      have hhij : h i = h j := (Finset.mem_filter.mp hh).2
      have hyij : y h i = y h j := by dsimp only [y]; rw [hxij, hhij]
      exact Submodule.subset_span (Or.inl ⟨h, y h, i, j, hy_deg h, hij, hyij, rfl⟩)
    · have hswap_mem : ∀ h ∈ T_off, h ∘ Equiv.swap i j ∈ T_off := fun h hh ↦ by
        rcases Finset.mem_filter.mp hh with ⟨hhT, hhne⟩
        refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun r ↦
          (Fintype.mem_piFinset.mp hhT) (Equiv.swap i j r), ?_⟩
        simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
        exact hhne.symm
      let τ : ↥T_off ≃ ↥T_off :=
        { toFun u := ⟨u.1 ∘ Equiv.swap i j, hswap_mem u.1 u.2⟩
          invFun u := ⟨u.1 ∘ Equiv.swap i j, hswap_mem u.1 u.2⟩
          left_inv u := Subtype.ext <| by ext r; simp
          right_inv u := Subtype.ext <| by ext r; simp }
      have hττ : ∀ u : ↥T_off, τ (τ u) = u := τ.left_inv
      let e : ↥T_off ≃ Fin (Fintype.card ↥T_off) := Fintype.equivFin ↥T_off
      let Upos := (Finset.univ : Finset ↥T_off).filter fun u ↦ e u < e (τ u)
      let Uneg := (Finset.univ : Finset ↥T_off).filter fun u ↦ ¬ e u < e (τ u)
      rw [← Finset.sum_coe_sort T_off,
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u : ↥T_off ↦ e u < e (τ u))]
      have hbij : ∑ u ∈ Uneg, PiTensorProduct.tprod R (y u.1) =
          ∑ u ∈ Upos, PiTensorProduct.tprod R (y (τ u).1) := by
        refine (Finset.sum_bij (fun u _ ↦ τ u) ?_ (fun _ _ _ _ h ↦ τ.injective h) ?_
          fun _ _ ↦ rfl).symm
        · intro u hu; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [hττ u]; exact not_lt_of_gt (Finset.mem_filter.mp hu).2
        · intro v hv
          have hnlt : ¬ e v < e (τ v) := (Finset.mem_filter.mp hv).2
          have hv_ne : v ≠ τ v := fun hveq ↦ (Finset.mem_filter.mp v.2).2 <| by
            simpa [τ] using congrArg (fun w : ↥T_off ↦ w.1 i) hveq
          exact ⟨τ v, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by rw [hττ v]; exact lt_of_le_of_ne (le_of_not_gt hnlt) (e.injective.ne hv_ne.symm)⟩,
            hττ v⟩
      rw [hbij, ← Finset.sum_add_distrib]
      refine Submodule.sum_mem _ fun u _ ↦ ?_
      have hy_swap : y (τ u).1 = y u.1 ∘ Equiv.swap i j := by
        ext r
        by_cases hri : r = i
        · subst hri; simp [τ, y, hxij]
        · by_cases hrj : r = j
          · subst hrj; simp [τ, y, hxij]
          · simp [τ, y, Equiv.swap_apply_of_ne_of_ne hri hrj]
      rw [hy_swap]; exact Submodule.subset_span (Or.inr ⟨u.1, y u.1, i, j, hy_deg u.1, hij, rfl⟩)
  · refine Submodule.span_le.mpr ?_
    rintro z (⟨h, x, i, j, _, hij, hxij, rfl⟩ | ⟨h, x, j, ℓ, _, hjℓ, rfl⟩)
    · rw [alternatingPiSubmodule_def]; exact Submodule.subset_span ⟨x, i, j, hij, hxij, rfl⟩
    · let w := Function.update (Function.update x j (x j + x ℓ)) ℓ (x j + x ℓ)
      have hw : PiTensorProduct.tprod R w ∈ alternatingPiSubmodule R M n := by
        rw [alternatingPiSubmodule_def]
        exact Submodule.subset_span ⟨w, j, ℓ, hjℓ, by simp [w, Function.update_of_ne hjℓ], rfl⟩
      have hexp : PiTensorProduct.tprod R w =
          (PiTensorProduct.tprod R (Function.update (Function.update x ℓ (x j)) j (x j)) +
            PiTensorProduct.tprod R (x ∘ Equiv.swap j ℓ)) +
          (PiTensorProduct.tprod R x +
            PiTensorProduct.tprod R (Function.update (Function.update x ℓ (x ℓ)) j (x ℓ))) := by
        have ht2 : Function.update (Function.update x ℓ (x j)) j (x ℓ) = x ∘ Equiv.swap j ℓ := by
          ext r; by_cases hrj : r = j
          · subst hrj; simp
          · by_cases hrℓ : r = ℓ
            · subst hrℓ; simp [Function.update_of_ne hjℓ.symm]
            · simp [Function.update_of_ne hrj, Function.update_of_ne hrℓ,
                Equiv.swap_apply_of_ne_of_ne hrj hrℓ]
        have ht3 : Function.update (Function.update x ℓ (x ℓ)) j (x j) = x := by
          rw [Function.update_eq_self, Function.update_eq_self]
        dsimp only [w]
        rw [(PiTensorProduct.tprod R).map_update_add, Function.update_comm hjℓ _ _ x,
          Function.update_comm hjℓ _ _ x, (PiTensorProduct.tprod R).map_update_add,
          (PiTensorProduct.tprod R).map_update_add, ht2, ht3]
      have ht1 : PiTensorProduct.tprod R (Function.update (Function.update x ℓ (x j)) j (x j)) ∈
          alternatingPiSubmodule R M n := by
        rw [alternatingPiSubmodule_def]
        exact Submodule.subset_span ⟨_, j, ℓ, hjℓ, by simp [Function.update_of_ne hjℓ.symm], rfl⟩
      have ht4 : PiTensorProduct.tprod R (Function.update (Function.update x ℓ (x ℓ)) j (x ℓ)) ∈
          alternatingPiSubmodule R M n := by
        rw [alternatingPiSubmodule_def]
        exact Submodule.subset_span ⟨_, j, ℓ, hjℓ, by simp [Function.update_of_ne hjℓ.symm], rfl⟩
      have heq : PiTensorProduct.tprod R x + PiTensorProduct.tprod R (x ∘ Equiv.swap j ℓ) =
          PiTensorProduct.tprod R w -
            PiTensorProduct.tprod R (Function.update (Function.update x ℓ (x j)) j (x j)) -
            PiTensorProduct.tprod R (Function.update (Function.update x ℓ (x ℓ)) j (x ℓ)) := by
        rw [hexp]; abel
      rw [heq]; exact Submodule.sub_mem _ (Submodule.sub_mem _ hw ht1) ht4

/-- `alternatingPiSubmodule R M n` is a graded `R`-submodule of `⨂[R]^i : Fin n, M`. -/
theorem isGradedSubmodule_alternatingPiSubmodule [AddCommGroup Γ] [DecidableEq Γ]
    [IsScalarTower k R M] (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜]
    (ℳ : Γ → Submodule k M) [DirectSum.Decomposition ℳ] [SetLike.GradedSMul 𝒜 ℳ] (n : ℕ) :
    IsGradedSubmodule (piTensorPieces 𝒜 ℳ n) (alternatingPiSubmodule R M n) := by
  rw [alternatingPiSubmodule_eq_homogAlternatingPiSubmodule 𝒜 ℳ n,
    homogAlternatingPiSubmodule_eq_span 𝒜 ℳ n]
  refine isGradedSubmodule_span 𝒜 (piTensorPieces 𝒜 ℳ n) _ ?_
  rintro z (⟨h, x, i, j, hx, _, _, rfl⟩ | ⟨h, x, j, ℓ, hx, _, rfl⟩)
  · exact ⟨∑ r, h r, tprod_mem_piTensorPieces 𝒜 ℳ n hx⟩
  · refine ⟨∑ r, h r, Submodule.add_mem _ (tprod_mem_piTensorPieces 𝒜 ℳ n hx) ?_⟩
    rw [← Equiv.sum_comp (Equiv.swap j ℓ) h]
    exact tprod_mem_piTensorPieces 𝒜 ℳ n fun r ↦ hx (Equiv.swap j ℓ r)

end HomogeneousAlternating

private noncomputable def piTensorQuotToExterior (R : Type*) [CommRing R] (M : Type*)
    [AddCommGroup M] [Module R M] (n : ℕ) :
    (PiTensorProduct R (fun _ : Fin n ↦ M) ⧸ alternatingPiSubmodule R M n) →ₗ[R] ⋀[R]^n M :=
  Submodule.liftQ (alternatingPiSubmodule R M n)
    (PiTensorProduct.lift (exteriorPower.ιMulti R n).toMultilinearMap) <| by
      rw [alternatingPiSubmodule_def]; refine Submodule.span_le.mpr ?_
      rintro _ ⟨x, i, j, hij, hxij, rfl⟩
      exact (PiTensorProduct.lift.tprod x).trans
        ((exteriorPower.ιMulti R n).map_eq_zero_of_eq x hxij hij)

private noncomputable def exteriorToPiTensorQuot (R : Type*) [CommRing R] (M : Type*)
    [AddCommGroup M] [Module R M] (n : ℕ) :
    ⋀[R]^n M →ₗ[R] (PiTensorProduct R (fun _ : Fin n ↦ M) ⧸ alternatingPiSubmodule R M n) :=
  exteriorPower.alternatingMapLinearEquiv
    { toMultilinearMap :=
        (alternatingPiSubmodule R M n).mkQ.compMultilinearMap (PiTensorProduct.tprod R)
      map_eq_zero_of_eq' x i j hxij hij := by
        change Submodule.Quotient.mk (p := alternatingPiSubmodule R M n)
          (PiTensorProduct.tprod R x) = 0
        rw [Submodule.Quotient.mk_eq_zero, alternatingPiSubmodule_def]
        exact Submodule.subset_span ⟨x, i, j, hij, hxij, rfl⟩ }

/-- Canonical `R`-linear equivalence `(⨂[R]^n M) ⧸ alternatingPiSubmodule R M n ≃ₗ[R] ⋀[R]^n M`. -/
noncomputable def piTensorQuotAlternatingEquiv (R : Type*) [CommRing R] (M : Type*)
    [AddCommGroup M] [Module R M] (n : ℕ) :
    (PiTensorProduct R (fun _ : Fin n ↦ M) ⧸ alternatingPiSubmodule R M n) ≃ₗ[R] ⋀[R]^n M :=
  LinearEquiv.ofLinearMap (piTensorQuotToExterior R M n) (exteriorToPiTensorQuot R M n)
    (exteriorPower.linearMap_ext <| by
      ext x; simp [piTensorQuotToExterior, exteriorToPiTensorQuot])
    (Submodule.linearMap_qext _ <| PiTensorProduct.ext <| MultilinearMap.ext fun x ↦ by
      simp [piTensorQuotToExterior, exteriorToPiTensorQuot])

@[simp] theorem piTensorQuotAlternatingEquiv_mk_tprod (R : Type*) [CommRing R] (M : Type*)
    [AddCommGroup M] [Module R M] (n : ℕ) (x : Fin n → M) :
    piTensorQuotAlternatingEquiv R M n
      (Submodule.Quotient.mk (PiTensorProduct.tprod R x)) = exteriorPower.ιMulti R n x := by
  simp [piTensorQuotAlternatingEquiv, piTensorQuotToExterior]

@[simp] theorem piTensorQuotAlternatingEquiv_symm_ιMulti (R : Type*) [CommRing R] (M : Type*)
    [AddCommGroup M] [Module R M] (n : ℕ) (x : Fin n → M) :
    (piTensorQuotAlternatingEquiv R M n).symm (exteriorPower.ιMulti R n x) =
      Submodule.Quotient.mk (PiTensorProduct.tprod R x) := by
  exact exteriorPower.alternatingMapLinearEquiv_apply_ιMulti _ x

section GradedExteriorPower

variable {k Γ R M N : Type*} [CommRing k] [AddCommGroup Γ] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]
  [AddCommGroup N] [Module R N] [Module k N] [IsScalarTower k R N]

/-- Homogeneous pieces of `⋀[R]^n M` spanned over `k` by homogeneous exterior products. -/
def exteriorPowerPieces (𝒜 : Γ → Submodule k R) (ℳ : Γ → Submodule k M) (n : ℕ) (g : Γ) :
    Submodule k (⋀[R]^n M) :=
  Submodule.span k {z : ⋀[R]^n M | ∃ (p : Γ) (r : R) (h : Fin n → Γ) (x : Fin n → M),
    r ∈ 𝒜 p ∧ (∀ i, x i ∈ ℳ (h i)) ∧ p + ∑ i, h i = g ∧
      r • exteriorPower.ιMulti R n x = z}

theorem exteriorPowerPieces_def (𝒜 : Γ → Submodule k R) (ℳ : Γ → Submodule k M) (n : ℕ) :
    exteriorPowerPieces 𝒜 ℳ n = fun g ↦
      Submodule.span k {z : ⋀[R]^n M | ∃ (p : Γ) (r : R) (h : Fin n → Γ) (x : Fin n → M),
        r ∈ 𝒜 p ∧ (∀ i, x i ∈ ℳ (h i)) ∧ p + ∑ i, h i = g ∧
          r • exteriorPower.ιMulti R n x = z} := by rfl

/-- `exteriorPower.map n φ` of a degree-zero graded `R`-linear map `φ` has degree `0`. -/
theorem isHomogeneous_exteriorPower_map (𝒜 : Γ → Submodule k R)
    {ℳ : Γ → Submodule k M} {𝒩 : Γ → Submodule k N} {φ : M →ₗ[R] N}
    (hφ : TauCeti.LinearMap.IsHomogeneous φ ℳ 𝒩 0) (n : ℕ) :
    TauCeti.LinearMap.IsHomogeneous (exteriorPower.map n φ)
      (exteriorPowerPieces 𝒜 ℳ n) (exteriorPowerPieces 𝒜 𝒩 n) 0 := by
  rw [isHomogeneous_zero_iff]; intro g z hz; rw [exteriorPowerPieces_def] at hz
  refine mem_of_mem_span_map ((exteriorPower.map n φ).restrictScalars k) ?_ hz
  rintro _ ⟨p, r, h, x, hr, hx, rfl, rfl⟩
  change exteriorPower.map n φ (r • exteriorPower.ιMulti R n x) ∈
    exteriorPowerPieces 𝒜 𝒩 n (p + ∑ i, h i)
  rw [map_smul, exteriorPower.map_apply_ιMulti, exteriorPowerPieces_def]
  exact Submodule.subset_span
    ⟨p, r, h, φ ∘ x, hr, fun i ↦ (isHomogeneous_zero_iff.mp hφ) (h i) (x i) (hx i), rfl, rfl⟩

/-- `exteriorPower.zeroEquiv R M : ⋀[R]^0 M ≃ₗ[R] R` is homogeneous of degree `0`. -/
theorem isHomogeneous_exteriorPower_zeroEquiv (𝒜 : Γ → Submodule k R) (ℳ : Γ → Submodule k M) :
    TauCeti.LinearMap.IsHomogeneous (exteriorPower.zeroEquiv R M).toLinearMap
      (exteriorPowerPieces 𝒜 ℳ 0) 𝒜 0 := by
  rw [isHomogeneous_zero_iff]; intro g z hz; rw [exteriorPowerPieces_def] at hz
  refine mem_of_mem_span_map ((exteriorPower.zeroEquiv R M).toLinearMap.restrictScalars k) ?_ hz
  rintro _ ⟨p, r, h, x, hr, _, hsum, rfl⟩
  have hp : p = g := by simpa using hsum
  subst hp; change exteriorPower.zeroEquiv R M (r • exteriorPower.ιMulti R 0 x) ∈ 𝒜 p
  rw [map_smul, exteriorPower.zeroEquiv_ιMulti, smul_eq_mul, mul_one]; exact hr

/-- `(exteriorPower.zeroEquiv R M).symm : R ≃ₗ[R] ⋀[R]^0 M` is homogeneous of degree `0`. -/
theorem isHomogeneous_exteriorPower_zeroEquiv_symm (𝒜 : Γ → Submodule k R)
    (ℳ : Γ → Submodule k M) :
    TauCeti.LinearMap.IsHomogeneous (exteriorPower.zeroEquiv R M).symm.toLinearMap
      𝒜 (exteriorPowerPieces 𝒜 ℳ 0) 0 := by
  rw [isHomogeneous_zero_iff]; intro g r hr; rw [exteriorPowerPieces_def]
  exact Submodule.subset_span
    ⟨g, r, Fin.elim0, fun i ↦ Fin.elim0 i, hr, fun i ↦ Fin.elim0 i, by simp,
      (exteriorPower.zeroEquiv_symm_apply R M r).symm⟩

/-- `exteriorPower.oneEquiv R M : ⋀[R]^1 M ≃ₗ[R] M` is homogeneous of degree `0`. -/
theorem isHomogeneous_exteriorPower_oneEquiv (𝒜 : Γ → Submodule k R)
    (ℳ : Γ → Submodule k M) [SetLike.GradedSMul 𝒜 ℳ] :
    TauCeti.LinearMap.IsHomogeneous (exteriorPower.oneEquiv R M).toLinearMap
      (exteriorPowerPieces 𝒜 ℳ 1) ℳ 0 := by
  rw [isHomogeneous_zero_iff]; intro g z hz; rw [exteriorPowerPieces_def] at hz
  refine mem_of_mem_span_map ((exteriorPower.oneEquiv R M).toLinearMap.restrictScalars k) ?_ hz
  rintro _ ⟨p, r, h, x, hr, hx, hsum, rfl⟩
  have hsum' : p + h 0 = g := by simpa using hsum
  subst hsum'; change exteriorPower.oneEquiv R M (r • exteriorPower.ιMulti R 1 x) ∈ ℳ (p + h 0)
  rw [map_smul, exteriorPower.oneEquiv_ιMulti]; exact SetLike.GradedSMul.smul_mem hr (hx 0)

section GradedAlgebraExteriorPower

variable [DecidableEq Γ] (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜]

/-- Pure wedge products of homogeneous elements belong to `exteriorPowerPieces 𝒜 ℳ n (∑ i, h i)`. -/
theorem ιMulti_mem_exteriorPowerPieces (ℳ : Γ → Submodule k M) (n : ℕ) {h : Fin n → Γ}
    {x : Fin n → M} (hx : ∀ i, x i ∈ ℳ (h i)) :
    exteriorPower.ιMulti R n x ∈ exteriorPowerPieces 𝒜 ℳ n (∑ i, h i) := by
  rw [exteriorPowerPieces_def]
  exact Submodule.subset_span ⟨0, 1, h, x, SetLike.one_mem_graded 𝒜, hx, zero_add _, one_smul R _⟩

/-- `(exteriorPower.oneEquiv R M).symm : M ≃ₗ[R] ⋀[R]^1 M` is homogeneous of degree `0`. -/
theorem isHomogeneous_exteriorPower_oneEquiv_symm (ℳ : Γ → Submodule k M) :
    TauCeti.LinearMap.IsHomogeneous (exteriorPower.oneEquiv R M).symm.toLinearMap
      ℳ (exteriorPowerPieces 𝒜 ℳ 1) 0 := by
  rw [isHomogeneous_zero_iff]; intro g m hm
  simpa [exteriorPower.oneEquiv_symm_apply] using
    ιMulti_mem_exteriorPowerPieces 𝒜 ℳ 1 (h := fun _ : Fin 1 ↦ g) (x := fun _ ↦ m) fun _ ↦ hm

/-- Pure-wedge `k`-span characterization of `exteriorPowerPieces 𝒜 ℳ n g` for `0 < n`. -/
theorem exteriorPowerPieces_eq_span_of_pos (ℳ : Γ → Submodule k M) [SetLike.GradedSMul 𝒜 ℳ]
    {n : ℕ} (hn : 0 < n) (g : Γ) :
    exteriorPowerPieces 𝒜 ℳ n g = Submodule.span k {z : ⋀[R]^n M |
      ∃ (h : Fin n → Γ) (x : Fin n → M),
        (∀ i, x i ∈ ℳ (h i)) ∧ ∑ i, h i = g ∧ exteriorPower.ιMulti R n x = z} := by
  rw [exteriorPowerPieces_def]
  exact multilinear_span_smul_eq_span_of_pos 𝒜 ℳ hn (exteriorPower.ιMulti R n).toMultilinearMap g

/-- Graded `R`-scalar multiplication on `⋀[R]^n M` with respect to `exteriorPowerPieces 𝒜 ℳ n`. -/
instance instGradedSMulExteriorPowerPieces (ℳ : Γ → Submodule k M) (n : ℕ) :
    SetLike.GradedSMul 𝒜 (exteriorPowerPieces 𝒜 ℳ n) where
  smul_mem q g s z hs hz := by
    rw [exteriorPowerPieces_def] at hz
    change ((LinearMap.lsmul R _ s).restrictScalars k) z ∈ exteriorPowerPieces 𝒜 ℳ n (q + g)
    refine mem_of_mem_span_map ((LinearMap.lsmul R _ s).restrictScalars k) ?_ hz
    rintro _ ⟨p, r, h, x, hr, hx, rfl, rfl⟩
    rw [exteriorPowerPieces_def]
    exact Submodule.subset_span
      ⟨q + p, s * r, h, x, SetLike.GradedMul.mul_mem hs hr, hx, by abel, mul_smul s r _⟩

/-- Transporting `quotientPieces` along `piTensorQuotAlternatingEquiv` recovers
`exteriorPowerPieces 𝒜 ℳ n`. -/
theorem map_piTensorQuotAlternatingEquiv_quotientPieces
    (ℳ : Γ → Submodule k M) [DirectSum.Decomposition ℳ] [SetLike.GradedSMul 𝒜 ℳ]
    (n : ℕ) (g : Γ) :
    (quotientPieces (piTensorPieces 𝒜 ℳ n) (alternatingPiSubmodule R M n)
      (isGradedSubmodule_alternatingPiSubmodule 𝒜 ℳ n) g).map
      ((piTensorQuotAlternatingEquiv R M n).restrictScalars k).toLinearMap =
      exteriorPowerPieces 𝒜 ℳ n g := by
  rw [quotientPieces_def]; dsimp only
  rw [← Submodule.map_comp, piTensorPieces_def, exteriorPowerPieces_def, Submodule.map_span]
  congr 1; ext z
  simp only [Set.mem_image, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.restrictScalars_apply, LinearMap.restrictScalars_apply, Submodule.mkQ_apply]
  constructor
  · rintro ⟨_, ⟨p, r, h, x, hr, hx, rfl, rfl⟩, rfl⟩
    rw [Submodule.Quotient.mk_smul, map_smul, piTensorQuotAlternatingEquiv_mk_tprod]
    exact ⟨p, r, h, x, hr, hx, rfl, rfl⟩
  · rintro ⟨p, r, h, x, hr, hx, rfl, rfl⟩
    refine ⟨r • PiTensorProduct.tprod R x, ⟨p, r, h, x, hr, hx, rfl, rfl⟩, ?_⟩
    rw [Submodule.Quotient.mk_smul, map_smul, piTensorQuotAlternatingEquiv_mk_tprod]

/-- Internal direct-sum decomposition of `⋀[R]^n M` into `exteriorPowerPieces 𝒜 ℳ n`. -/
theorem isInternal_exteriorPowerPieces
    (ℳ : Γ → Submodule k M) [DirectSum.Decomposition ℳ] [SetLike.GradedSMul 𝒜 ℳ] (n : ℕ) :
    DirectSum.IsInternal (exteriorPowerPieces 𝒜 ℳ n) := by
  have hquot := isInternal_quotientPieces (piTensorPieces 𝒜 ℳ n)
    (alternatingPiSubmodule R M n) (isGradedSubmodule_alternatingPiSubmodule 𝒜 ℳ n)
  have hfun : exteriorPowerPieces 𝒜 ℳ n = fun g ↦
      (quotientPieces (piTensorPieces 𝒜 ℳ n) (alternatingPiSubmodule R M n)
        (isGradedSubmodule_alternatingPiSubmodule 𝒜 ℳ n) g).map
        ((piTensorQuotAlternatingEquiv R M n).restrictScalars k).toLinearMap :=
    funext fun g ↦ (map_piTensorQuotAlternatingEquiv_quotientPieces 𝒜 ℳ n g).symm
  rw [hfun]
  exact hquot.map_linearEquiv ((piTensorQuotAlternatingEquiv R M n).restrictScalars k)

/-- Canonical `DirectSum.Decomposition` instance on `⋀[R]^n M`. -/
noncomputable instance instDecompositionExteriorPowerPieces
    (ℳ : Γ → Submodule k M) [DirectSum.Decomposition ℳ] [SetLike.GradedSMul 𝒜 ℳ] (n : ℕ) :
    DirectSum.Decomposition (exteriorPowerPieces 𝒜 ℳ n) :=
  (isInternal_exteriorPowerPieces 𝒜 ℳ n).chooseDecomposition

/-- Support of `exteriorPowerPieces 𝒜 ℳ n` is contained in that of `piTensorPieces 𝒜 ℳ n`. -/
theorem support_exteriorPowerPieces_subset_piTensorPieces
    (ℳ : Γ → Submodule k M) [DirectSum.Decomposition ℳ] [SetLike.GradedSMul 𝒜 ℳ] (n : ℕ) :
    {g : Γ | exteriorPowerPieces 𝒜 ℳ n g ≠ ⊥} ⊆ {g : Γ | piTensorPieces 𝒜 ℳ n g ≠ ⊥} := by
  intro g hg hbot; apply hg
  rw [← map_piTensorQuotAlternatingEquiv_quotientPieces 𝒜 ℳ n g, quotientPieces_def]; dsimp only
  rw [hbot, Submodule.map_bot, Submodule.map_bot]

/-- Finiteness over `k` passes from `piTensorPieces 𝒜 ℳ n g` to `exteriorPowerPieces 𝒜 ℳ n g`. -/
theorem finite_exteriorPowerPieces_of_finite_piTensorPieces
    (ℳ : Γ → Submodule k M) [DirectSum.Decomposition ℳ] [SetLike.GradedSMul 𝒜 ℳ] (n : ℕ) (g : Γ)
    [Module.Finite k (piTensorPieces 𝒜 ℳ n g)] :
    Module.Finite k (exteriorPowerPieces 𝒜 ℳ n g) := by
  have hmap : (piTensorPieces 𝒜 ℳ n g).map
      (((piTensorQuotAlternatingEquiv R M n).restrictScalars k).toLinearMap.comp
        ((alternatingPiSubmodule R M n).mkQ.restrictScalars k)) =
      exteriorPowerPieces 𝒜 ℳ n g := by
    rw [Submodule.map_comp, ← map_piTensorQuotAlternatingEquiv_quotientPieces 𝒜 ℳ n g,
      quotientPieces_def]
  exact finite_of_map_eq _ hmap

/-- For a homogeneous `R`-basis `b : Module.Basis I R F` with `b i ∈ ℱ (deg i)` over a linearly
ordered index type `I`, each exterior-power basis element `b.exteriorPower n s` is homogeneous of
degree `∑ i ∈ s.1, deg i`. -/
theorem basis_exteriorPower_mem_exteriorPowerPieces {I F : Type*} [LinearOrder I]
    [AddCommGroup F] [Module R F] [Module k F] [IsScalarTower k R F]
    (ℱ : Γ → Submodule k F) {deg : I → Γ} (b : Module.Basis I R F)
    (hb : ∀ i : I, b i ∈ ℱ (deg i)) (n : ℕ) (s : Set.powersetCard I n) :
    b.exteriorPower n s ∈ exteriorPowerPieces 𝒜 ℱ n (∑ i ∈ s.1, deg i) := by
  rw [exteriorPower.basis_apply]
  have hmem := ιMulti_mem_exteriorPowerPieces 𝒜 ℱ n
    (h := fun a : Fin n ↦ deg (Set.powersetCard.ofFinEmbEquiv.symm s a))
    (x := b ∘ Set.powersetCard.ofFinEmbEquiv.symm s)
    (fun a ↦ hb (Set.powersetCard.ofFinEmbEquiv.symm s a))
  rwa [Set.powersetCard.sum_comp_ofFinEmbEquiv_symm s deg] at hmem

end GradedAlgebraExteriorPower

end GradedExteriorPower

end ExteriorPower

end Papers.arxiv_2304_06932

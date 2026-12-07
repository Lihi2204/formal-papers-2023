module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. V. Talalov, "The turbulence development
   at its initial stage: a scenario based on the idea of vortices decay", arXiv:2303.05908 (v3),
   https://arxiv.org/abs/2303.05908, DOI: https://doi.org/10.1063/5.0145537. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_05908.SingleVortexSpace
public import PaperLib.Analysis.SymmetricFock.CreationAnnihilation
public import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Many-Vortex Covering Fock Space and Factor Ladder Operators

Formalization of the symmetric $N$-vortex sectors $\boldsymbol{H}_N$, bosonic Fock space
$\mathfrak{H}$, covering Fock space $\mathfrak{H}' = \mathfrak{H}_{pq} \widehat{\otimes}
\mathfrak{H}_{int}$, unbounded tensor-product operators $A \otimes B$, and covering-space creation
and annihilation operators from Section 3 of S. V. Talalov, *The turbulence development at its
initial stage: a scenario based on the idea of vortices decay* (`arXiv:2303.05908v3`,
https://arxiv.org/abs/2303.05908), verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2303_05908.VortexSector`, `Papers.arxiv_2303_05908.VortexFockSpace`,
  `Papers.arxiv_2303_05908.CoveringFockSpace`: symmetric $N$-vortex sectors $\boldsymbol{H}_N$,
  many-vortex Fock space $\mathfrak{H}$, and covering Fock space
  $\mathfrak{H}' = \mathfrak{H}_{pq} \widehat{\otimes} \mathfrak{H}_{int}$.
* `Papers.arxiv_2303_05908.idPMap`, `Papers.arxiv_2303_05908.tensorPMapDomIncl`,
  `Papers.arxiv_2303_05908.tensorPMapDomain`,
  `Papers.arxiv_2303_05908.tmul_mem_tensorPMapDomain`,
  `Papers.arxiv_2303_05908.tensorPMap`, `Papers.arxiv_2303_05908.tensorPMap_tmul`,
  `Papers.arxiv_2303_05908.tensorPMap_isFormalAdjoint`,
  `Papers.arxiv_2303_05908.dense_tensorPMapDomain`: unbounded tensor product $A \otimes B$ on
  completed Hilbert tensor products.
* `Papers.arxiv_2303_05908.coveringCreatePQ`, `Papers.arxiv_2303_05908.coveringAnnihilPQ`,
  `Papers.arxiv_2303_05908.coveringCreateInt`, `Papers.arxiv_2303_05908.coveringAnnihilInt`,
  `Papers.arxiv_2303_05908.coveringCreateMode`, `Papers.arxiv_2303_05908.coveringAnnihilMode`,
  `Papers.arxiv_2303_05908.coveringVacuum`, `Papers.arxiv_2303_05908.coveringCommutatorPQ_tmul`,
  `Papers.arxiv_2303_05908.coveringCommutatorInt_tmul`,
  `Papers.arxiv_2303_05908.coveringAnnihilPQ_comm_coveringCreateInt_tmul`: factor and combined
  mode creation/annihilation operators on $\mathfrak{H}'$, vacuum identities, formal adjointness,
  and canonical commutation relations.

## Source correspondence

Corresponds to `Talalov_2023_revised2.tex` (`arXiv:2303.05908v3`),
Section 3 (covering space $\mathfrak{H}' = \mathfrak{H}_{pq} \otimes \mathfrak{H}_{int}$ and
mode operators $\hat{a}_{pq}^+, \hat{a}_{pq}, \hat{a}_{int}^+, \hat{a}_{int},
\hat{\boldsymbol{\mathfrak{a}}}^+, \hat{\boldsymbol{\mathfrak{a}}}$).

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory PaperLib Set Submodule
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap NNReal TensorProduct Topology

namespace Papers.arxiv_2303_05908

/-- Symmetric $N$-vortex Hilbert sector $\boldsymbol{H}_N = \mathrm{Sym}^N(\boldsymbol{H}_1)$ for
$N \in \mathbb{N}$. -/
abbrev VortexSector (N : ℕ) : Type :=
  SymmetricFock.SymSector SingleVortexHilbert N

/-- Many-vortex bosonic Fock space $\mathfrak{H} = \bigoplus_{N=0}^\infty \boldsymbol{H}_N$. -/
abbrev VortexFockSpace : Type :=
  SymmetricFock.SymFock SingleVortexHilbert

/-- Covering Fock space $\mathfrak{H}' = \mathfrak{H}_{pq} \widehat{\otimes} \mathfrak{H}_{int} =
\overline{\mathcal{F}_s(\boldsymbol{H}_{pq}) \otimes_{\mathbb{C}} \mathcal{F}_s(\boldsymbol{H}_b)}$.
-/
abbrev CoveringFockSpace : Type :=
  UniformSpace.Completion
    (SymmetricFock.SymFock MomentumHilbert ⊗[ℂ] SymmetricFock.SymFock OscillatorHilbert)

/-! #### Tensor Product of Unbounded Operators and Covering-Space Ladder Operators -/

section CoveringOperators

/-- Globally defined identity operator as a partial linear map on `⊤`. -/
def idPMap (H : Type*) [AddCommGroup H] [Module ℂ H] : H →ₗ.[ℂ] H :=
  (LinearMap.id : H →ₗ[ℂ] H).toPMap ⊤

/-- Unfolding lemma for `idPMap`. -/
theorem idPMap_def (H : Type*) [AddCommGroup H] [Module ℂ H] :
    idPMap H = (LinearMap.id : H →ₗ[ℂ] H).toPMap ⊤ := by rfl

/-- The domain of `idPMap H` is the entire space `⊤`. -/
@[simp] theorem idPMap_domain (H : Type*) [AddCommGroup H] [Module ℂ H] :
    (idPMap H).domain = ⊤ := by rfl

/-- Action of `idPMap H` on any element of its domain. -/
@[simp] theorem idPMap_apply (H : Type*) [AddCommGroup H] [Module ℂ H] (x : (idPMap H).domain) :
    idPMap H x = (x : H) := by rfl

/-- Formal self-adjointness of `idPMap`. -/
theorem idPMap_isFormalAdjoint (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    (idPMap H).IsFormalAdjoint (idPMap H) := by
  intro _ _
  rfl

section TensorPMapDef

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

/-- Isometric inclusion of `A.domain ⊗[ℂ] B.domain` into `UniformSpace.Completion (H₁ ⊗[ℂ] H₂)`. -/
def tensorPMapDomIncl (A : H₁ →ₗ.[ℂ] H₁) (B : H₂ →ₗ.[ℂ] H₂) :
    A.domain ⊗[ℂ] B.domain →ₗᵢ[ℂ] UniformSpace.Completion (H₁ ⊗[ℂ] H₂) :=
  UniformSpace.Completion.toComplₗᵢ.comp (TensorProduct.mapInclIsometry A.domain B.domain)

/-- Unfolding lemma for `tensorPMapDomIncl`. -/
theorem tensorPMapDomIncl_def (A : H₁ →ₗ.[ℂ] H₁) (B : H₂ →ₗ.[ℂ] H₂) :
    tensorPMapDomIncl A B =
      UniformSpace.Completion.toComplₗᵢ.comp
        (TensorProduct.mapInclIsometry A.domain B.domain) := by rfl

/-- Action of `tensorPMapDomIncl` on a pure tensor of domain elements. -/
@[simp] theorem tensorPMapDomIncl_tmul (A : H₁ →ₗ.[ℂ] H₁) (B : H₂ →ₗ.[ℂ] H₂)
    (x : A.domain) (y : B.domain) :
    tensorPMapDomIncl A B (x ⊗ₜ[ℂ] y) =
      (((x : H₁) ⊗ₜ[ℂ] (y : H₂) : H₁ ⊗[ℂ] H₂) : UniformSpace.Completion (H₁ ⊗[ℂ] H₂)) := by rfl

/-- Algebraic tensor-product domain inside `UniformSpace.Completion (H₁ ⊗[ℂ] H₂)`. -/
abbrev tensorPMapDomain (A : H₁ →ₗ.[ℂ] H₁) (B : H₂ →ₗ.[ℂ] H₂) :
    Submodule ℂ (UniformSpace.Completion (H₁ ⊗[ℂ] H₂)) :=
  LinearMap.range (tensorPMapDomIncl A B).toLinearMap

/-- Unfolding lemma for `tensorPMapDomain`. -/
theorem tensorPMapDomain_def (A : H₁ →ₗ.[ℂ] H₁) (B : H₂ →ₗ.[ℂ] H₂) :
    tensorPMapDomain A B = LinearMap.range (tensorPMapDomIncl A B).toLinearMap := by rfl

/-- Pure tensors of domain elements belong to `tensorPMapDomain A B`. -/
theorem tmul_mem_tensorPMapDomain (A : H₁ →ₗ.[ℂ] H₁) (B : H₂ →ₗ.[ℂ] H₂)
    {x : H₁} (hx : x ∈ A.domain) {y : H₂} (hy : y ∈ B.domain) :
    (((x ⊗ₜ[ℂ] y : H₁ ⊗[ℂ] H₂) : UniformSpace.Completion (H₁ ⊗[ℂ] H₂))) ∈
      tensorPMapDomain A B := by
  exact ⟨⟨x, hx⟩ ⊗ₜ[ℂ] ⟨y, hy⟩, rfl⟩

/-- Tensor product $A \otimes B$ of two unbounded operators on
`UniformSpace.Completion (H₁ ⊗[ℂ] H₂)`, defined on `tensorPMapDomain A B`. -/
def tensorPMap (A : H₁ →ₗ.[ℂ] H₁) (B : H₂ →ₗ.[ℂ] H₂) :
    UniformSpace.Completion (H₁ ⊗[ℂ] H₂) →ₗ.[ℂ] UniformSpace.Completion (H₁ ⊗[ℂ] H₂) where
  domain := tensorPMapDomain A B
  toFun :=
    (UniformSpace.Completion.toComplₗᵢ.toLinearMap.comp (TensorProduct.map A.toFun B.toFun)).comp
      (tensorPMapDomIncl A B).equivRange.symm.toLinearEquiv.toLinearMap

/-- Unfolding lemma for `tensorPMap`. -/
theorem tensorPMap_def (A : H₁ →ₗ.[ℂ] H₁) (B : H₂ →ₗ.[ℂ] H₂) :
    tensorPMap A B =
      { domain := tensorPMapDomain A B
        toFun :=
          (UniformSpace.Completion.toComplₗᵢ.toLinearMap.comp
            (TensorProduct.map A.toFun B.toFun)).comp
              (tensorPMapDomIncl A B).equivRange.symm.toLinearEquiv.toLinearMap } := by rfl

/-- The domain of `tensorPMap A B` is `tensorPMapDomain A B`. -/
@[simp] theorem tensorPMap_domain (A : H₁ →ₗ.[ℂ] H₁) (B : H₂ →ₗ.[ℂ] H₂) :
    (tensorPMap A B).domain = tensorPMapDomain A B := by rfl

/-- Pure tensors of domain elements belong to `(tensorPMap A B).domain`. -/
theorem tmul_mem_tensorPMap_domain (A : H₁ →ₗ.[ℂ] H₁) (B : H₂ →ₗ.[ℂ] H₂)
    {x : H₁} (hx : x ∈ A.domain) {y : H₂} (hy : y ∈ B.domain) :
    (((x ⊗ₜ[ℂ] y : H₁ ⊗[ℂ] H₂) : UniformSpace.Completion (H₁ ⊗[ℂ] H₂))) ∈
      (tensorPMap A B).domain := by
  exact tmul_mem_tensorPMapDomain A B hx hy

/-- Action of `tensorPMap A B` on a pure tensor of domain elements. -/
@[simp] theorem tensorPMap_tmul (A : H₁ →ₗ.[ℂ] H₁) (B : H₂ →ₗ.[ℂ] H₂)
    {x : H₁} (hx : x ∈ A.domain) {y : H₂} (hy : y ∈ B.domain) :
    tensorPMap A B
        ⟨((x ⊗ₜ[ℂ] y : H₁ ⊗[ℂ] H₂) : UniformSpace.Completion (H₁ ⊗[ℂ] H₂)),
          tmul_mem_tensorPMap_domain A B hx hy⟩ =
      (((A ⟨x, hx⟩ ⊗ₜ[ℂ] B ⟨y, hy⟩ : H₁ ⊗[ℂ] H₂) : UniformSpace.Completion (H₁ ⊗[ℂ] H₂))) := by
  have hsym : (tensorPMapDomIncl A B).equivRange.symm
      ⟨tensorPMapDomIncl A B (⟨x, hx⟩ ⊗ₜ[ℂ] ⟨y, hy⟩),
        tmul_mem_tensorPMap_domain A B hx hy⟩ = ⟨x, hx⟩ ⊗ₜ[ℂ] ⟨y, hy⟩ :=
    (tensorPMapDomIncl A B).equivRange.symm_apply_apply (⟨x, hx⟩ ⊗ₜ[ℂ] ⟨y, hy⟩)
  change (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (E := H₁ ⊗[ℂ] H₂))
    (TensorProduct.map A.toFun B.toFun
      ((tensorPMapDomIncl A B).equivRange.symm
        ⟨tensorPMapDomIncl A B (⟨x, hx⟩ ⊗ₜ[ℂ] ⟨y, hy⟩),
          tmul_mem_tensorPMap_domain A B hx hy⟩)) = _
  rw [hsym, TensorProduct.map_tmul]
  rfl

/-- Formal adjointness of `tensorPMap`: if `A` is formally adjoint to `A'` and `B` is formally
adjoint to `B'`, then `tensorPMap A B` is formally adjoint to `tensorPMap A' B'`. -/
theorem tensorPMap_isFormalAdjoint {A A' : H₁ →ₗ.[ℂ] H₁} {B B' : H₂ →ₗ.[ℂ] H₂}
    (hA : A.IsFormalAdjoint A') (hB : B.IsFormalAdjoint B') :
    (tensorPMap A B).IsFormalAdjoint (tensorPMap A' B') := by
  intro u v
  let u₀ := (tensorPMapDomIncl A B).equivRange.symm u
  let v₀ := (tensorPMapDomIncl A' B').equivRange.symm v
  have hu : (u : UniformSpace.Completion (H₁ ⊗[ℂ] H₂)) = tensorPMapDomIncl A B u₀ := by
    simpa [u₀] using
      congrArg Subtype.val ((tensorPMapDomIncl A B).equivRange.apply_symm_apply u).symm
  have hv : (v : UniformSpace.Completion (H₁ ⊗[ℂ] H₂)) = tensorPMapDomIncl A' B' v₀ := by
    simpa [v₀] using
      congrArg Subtype.val ((tensorPMapDomIncl A' B').equivRange.apply_symm_apply v).symm
  have hTu : tensorPMap A B u =
      ((TensorProduct.map A.toFun B.toFun u₀ : H₁ ⊗[ℂ] H₂) :
        UniformSpace.Completion (H₁ ⊗[ℂ] H₂)) := rfl
  have hTv : tensorPMap A' B' v =
      ((TensorProduct.map A'.toFun B'.toFun v₀ : H₁ ⊗[ℂ] H₂) :
        UniformSpace.Completion (H₁ ⊗[ℂ] H₂)) := rfl
  rw [hu, hv, hTu, hTv]
  clear hu hv hTu hTv
  induction u₀ using TensorProduct.inductionOn with
  | tmul x₁ y₁ =>
    induction v₀ using TensorProduct.inductionOn with
    | tmul x₂ y₂ =>
      change ⟪(((A x₁ ⊗ₜ[ℂ] B y₁ : H₁ ⊗[ℂ] H₂) : UniformSpace.Completion (H₁ ⊗[ℂ] H₂))),
          (((x₂ : H₁) ⊗ₜ[ℂ] (y₂ : H₂) : H₁ ⊗[ℂ] H₂) :
            UniformSpace.Completion (H₁ ⊗[ℂ] H₂))⟫_ℂ =
        ⟪(((x₁ : H₁) ⊗ₜ[ℂ] (y₁ : H₂) : H₁ ⊗[ℂ] H₂) :
            UniformSpace.Completion (H₁ ⊗[ℂ] H₂)),
          (((A' x₂ ⊗ₜ[ℂ] B' y₂ : H₁ ⊗[ℂ] H₂) : UniformSpace.Completion (H₁ ⊗[ℂ] H₂)))⟫_ℂ
      rw [UniformSpace.Completion.inner_coe, UniformSpace.Completion.inner_coe,
        TensorProduct.inner_tmul, TensorProduct.inner_tmul, hA x₁ x₂, hB y₁ y₂]
    | add a b ha hb =>
      simp only [map_add, UniformSpace.Completion.coe_add, inner_add_right, ha, hb]
  | add a b ha hb =>
    simp only [map_add, UniformSpace.Completion.coe_add, inner_add_left, ha, hb]

/-- Density of `tensorPMapDomain A B` when `A` and `B` are densely defined. -/
theorem dense_tensorPMapDomain {A : H₁ →ₗ.[ℂ] H₁} {B : H₂ →ₗ.[ℂ] H₂}
    (hdA : Dense (A.domain : Set H₁)) (hdB : Dense (B.domain : Set H₂)) :
    Dense (tensorPMapDomain A B : Set (UniformSpace.Completion (H₁ ⊗[ℂ] H₂))) := by
  let K : Submodule ℂ (UniformSpace.Completion (H₁ ⊗[ℂ] H₂)) :=
    (tensorPMapDomain A B).topologicalClosure
  rw [Submodule.dense_iff_topologicalClosure_eq_top, eq_top_iff]
  intro z _
  refine UniformSpace.Completion.induction_on z (Submodule.isClosed_topologicalClosure _) ?_
  intro w
  induction w using TensorProduct.inductionOn with
  | tmul x y =>
    have hu_ex : ∀ k : ℕ, ∃ u ∈ (A.domain : Set H₁), dist u x < 1 / (k + 1 : ℝ) := fun k ↦ by
      obtain ⟨u, hu, hd⟩ := Metric.mem_closure_iff.mp (hdA x) (1 / (k + 1 : ℝ)) (by positivity)
      exact ⟨u, hu, by simpa [dist_comm] using hd⟩
    have hv_ex : ∀ k : ℕ, ∃ v ∈ (B.domain : Set H₂), dist v y < 1 / (k + 1 : ℝ) := fun k ↦ by
      obtain ⟨v, hv, hd⟩ := Metric.mem_closure_iff.mp (hdB y) (1 / (k + 1 : ℝ)) (by positivity)
      exact ⟨v, hv, by simpa [dist_comm] using hd⟩
    choose u hu_dom hu_dist using hu_ex
    choose v hv_dom hv_dist using hv_ex
    have hu_lim : Tendsto u atTop (𝓝 x) :=
      tendsto_iff_dist_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ dist_nonneg)
        (fun k ↦ (hu_dist k).le) tendsto_one_div_add_atTop_nhds_zero_nat
    have hv_lim : Tendsto v atTop (𝓝 y) :=
      tendsto_iff_dist_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ dist_nonneg)
        (fun k ↦ (hv_dist k).le) tendsto_one_div_add_atTop_nhds_zero_nat
    have hcont : Continuous fun p : H₁ × H₂ ↦
        (((p.1 ⊗ₜ[ℂ] p.2 : H₁ ⊗[ℂ] H₂) : UniformSpace.Completion (H₁ ⊗[ℂ] H₂))) :=
      (UniformSpace.Completion.continuous_coe (α := H₁ ⊗[ℂ] H₂)).comp
        (TensorProduct.continuous_tmul (𝕜 := ℂ))
    have hlim : Tendsto
        (fun k : ℕ ↦
          (((u k ⊗ₜ[ℂ] v k : H₁ ⊗[ℂ] H₂) : UniformSpace.Completion (H₁ ⊗[ℂ] H₂))))
        atTop (𝓝 (((x ⊗ₜ[ℂ] y : H₁ ⊗[ℂ] H₂) : UniformSpace.Completion (H₁ ⊗[ℂ] H₂)))) :=
      (hcont.tendsto (x, y)).comp (hu_lim.prodMk_nhds hv_lim)
    refine (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hlim
      (Filter.Eventually.of_forall fun k ↦ Submodule.le_topologicalClosure _ ?_)
    exact tmul_mem_tensorPMapDomain A B (hu_dom k) (hv_dom k)
  | add w₁ w₂ hw₁ hw₂ =>
    rw [UniformSpace.Completion.coe_add]
    exact K.add_mem hw₁ hw₂

private lemma tensorPMap_tmul_pair_eq (A : H₁ →ₗ.[ℂ] H₁) (B : H₂ →ₗ.[ℂ] H₂)
    {x x' : H₁} {y y' : H₂} (hx : x ∈ A.domain) (hy : y ∈ B.domain)
    (hx' : A ⟨x, hx⟩ = x') (hy' : B ⟨y, hy⟩ = y') :
    ∃ h : (((x ⊗ₜ[ℂ] y : H₁ ⊗[ℂ] H₂) : UniformSpace.Completion (H₁ ⊗[ℂ] H₂))) ∈
        (tensorPMap A B).domain,
      tensorPMap A B
          ⟨(((x ⊗ₜ[ℂ] y : H₁ ⊗[ℂ] H₂) : UniformSpace.Completion (H₁ ⊗[ℂ] H₂))), h⟩ =
        (((x' ⊗ₜ[ℂ] y' : H₁ ⊗[ℂ] H₂) : UniformSpace.Completion (H₁ ⊗[ℂ] H₂))) := by
  refine ⟨tmul_mem_tensorPMap_domain A B hx hy, ?_⟩
  rw [tensorPMap_tmul A B hx hy, hx', hy']

private lemma tensorPMap_tmul_left_zero (A : H₁ →ₗ.[ℂ] H₁) (B : H₂ →ₗ.[ℂ] H₂)
    {x : H₁} (hx : x ∈ A.domain) (hAx : A ⟨x, hx⟩ = 0) {y : H₂} (hy : y ∈ B.domain) :
    ∃ h : (((x ⊗ₜ[ℂ] y : H₁ ⊗[ℂ] H₂) : UniformSpace.Completion (H₁ ⊗[ℂ] H₂))) ∈
        (tensorPMap A B).domain,
      tensorPMap A B
        ⟨(((x ⊗ₜ[ℂ] y : H₁ ⊗[ℂ] H₂) : UniformSpace.Completion (H₁ ⊗[ℂ] H₂))), h⟩ = 0 := by
  refine ⟨tmul_mem_tensorPMap_domain A B hx hy, ?_⟩
  rw [tensorPMap_tmul A B hx hy, hAx, TensorProduct.zero_tmul, UniformSpace.Completion.coe_zero]

/-- Annihilation of a pure tensor when the second-factor operator vanishes on `y`. -/
theorem tensorPMap_tmul_right_zero (A : H₁ →ₗ.[ℂ] H₁) (B : H₂ →ₗ.[ℂ] H₂)
    {x : H₁} (hx : x ∈ A.domain) {y : H₂} (hy : y ∈ B.domain) (hBy : B ⟨y, hy⟩ = 0) :
    ∃ h : (((x ⊗ₜ[ℂ] y : H₁ ⊗[ℂ] H₂) : UniformSpace.Completion (H₁ ⊗[ℂ] H₂))) ∈
        (tensorPMap A B).domain,
      tensorPMap A B
        ⟨(((x ⊗ₜ[ℂ] y : H₁ ⊗[ℂ] H₂) : UniformSpace.Completion (H₁ ⊗[ℂ] H₂))), h⟩ = 0 := by
  refine ⟨tmul_mem_tensorPMap_domain A B hx hy, ?_⟩
  rw [tensorPMap_tmul A B hx hy, hBy, TensorProduct.tmul_zero, UniformSpace.Completion.coe_zero]

private lemma tensorPMap_commutator_left (A C : H₁ →ₗ.[ℂ] H₁)
    {x : H₁} (hxC : x ∈ C.domain) (hxCA : C ⟨x, hxC⟩ ∈ A.domain)
    (hxA : x ∈ A.domain) (hxAC : A ⟨x, hxA⟩ ∈ C.domain) (y : H₂)
    {c : ℂ} (hcomm : A ⟨C ⟨x, hxC⟩, hxCA⟩ - C ⟨A ⟨x, hxA⟩, hxAC⟩ = c • x) :
    let u : UniformSpace.Completion (H₁ ⊗[ℂ] H₂) :=
      (((x ⊗ₜ[ℂ] y : H₁ ⊗[ℂ] H₂) : UniformSpace.Completion (H₁ ⊗[ℂ] H₂)))
    ∃ (hC : u ∈ (tensorPMap C (idPMap H₂)).domain)
      (hCA : tensorPMap C (idPMap H₂) ⟨u, hC⟩ ∈ (tensorPMap A (idPMap H₂)).domain)
      (hA : u ∈ (tensorPMap A (idPMap H₂)).domain)
      (hAC : tensorPMap A (idPMap H₂) ⟨u, hA⟩ ∈ (tensorPMap C (idPMap H₂)).domain),
      tensorPMap A (idPMap H₂) ⟨tensorPMap C (idPMap H₂) ⟨u, hC⟩, hCA⟩ -
        tensorPMap C (idPMap H₂) ⟨tensorPMap A (idPMap H₂) ⟨u, hA⟩, hAC⟩ = c • u := by
  intro u
  have hy : y ∈ (idPMap H₂).domain := trivial
  have hC : u ∈ (tensorPMap C (idPMap H₂)).domain :=
    tmul_mem_tensorPMap_domain C (idPMap H₂) hxC hy
  have hA : u ∈ (tensorPMap A (idPMap H₂)).domain :=
    tmul_mem_tensorPMap_domain A (idPMap H₂) hxA hy
  have hC_val : tensorPMap C (idPMap H₂) ⟨u, hC⟩ =
      (((C ⟨x, hxC⟩ ⊗ₜ[ℂ] y : H₁ ⊗[ℂ] H₂) : UniformSpace.Completion (H₁ ⊗[ℂ] H₂))) :=
    tensorPMap_tmul C (idPMap H₂) hxC hy
  have hA_val : tensorPMap A (idPMap H₂) ⟨u, hA⟩ =
      (((A ⟨x, hxA⟩ ⊗ₜ[ℂ] y : H₁ ⊗[ℂ] H₂) : UniformSpace.Completion (H₁ ⊗[ℂ] H₂))) :=
    tensorPMap_tmul A (idPMap H₂) hxA hy
  have hCA : tensorPMap C (idPMap H₂) ⟨u, hC⟩ ∈ (tensorPMap A (idPMap H₂)).domain := by
    rw [hC_val]; exact tmul_mem_tensorPMap_domain A (idPMap H₂) hxCA hy
  have hAC : tensorPMap A (idPMap H₂) ⟨u, hA⟩ ∈ (tensorPMap C (idPMap H₂)).domain := by
    rw [hA_val]; exact tmul_mem_tensorPMap_domain C (idPMap H₂) hxAC hy
  refine ⟨hC, hCA, hA, hAC, ?_⟩
  have hsub1 : (⟨tensorPMap C (idPMap H₂) ⟨u, hC⟩, hCA⟩ : (tensorPMap A (idPMap H₂)).domain) =
      ⟨(((C ⟨x, hxC⟩ ⊗ₜ[ℂ] y : H₁ ⊗[ℂ] H₂) : UniformSpace.Completion (H₁ ⊗[ℂ] H₂))),
        tmul_mem_tensorPMap_domain A (idPMap H₂) hxCA hy⟩ := Subtype.ext hC_val
  have hsub2 : (⟨tensorPMap A (idPMap H₂) ⟨u, hA⟩, hAC⟩ : (tensorPMap C (idPMap H₂)).domain) =
      ⟨(((A ⟨x, hxA⟩ ⊗ₜ[ℂ] y : H₁ ⊗[ℂ] H₂) : UniformSpace.Completion (H₁ ⊗[ℂ] H₂))),
        tmul_mem_tensorPMap_domain C (idPMap H₂) hxAC hy⟩ := Subtype.ext hA_val
  rw [hsub1, hsub2, tensorPMap_tmul A (idPMap H₂) hxCA hy, tensorPMap_tmul C (idPMap H₂) hxAC hy]
  change (((A ⟨C ⟨x, hxC⟩, hxCA⟩ ⊗ₜ[ℂ] y : H₁ ⊗[ℂ] H₂) :
      UniformSpace.Completion (H₁ ⊗[ℂ] H₂))) -
    (((C ⟨A ⟨x, hxA⟩, hxAC⟩ ⊗ₜ[ℂ] y : H₁ ⊗[ℂ] H₂) :
      UniformSpace.Completion (H₁ ⊗[ℂ] H₂))) = c • u
  rw [← UniformSpace.Completion.coe_sub, ← TensorProduct.sub_tmul, hcomm]
  exact UniformSpace.Completion.toComplₗᵢ.map_smul c (x ⊗ₜ[ℂ] y)

/-- Commutator identity for second-factor unbounded operators `I ⊗ B` and `I ⊗ D` on pure
tensors. -/
theorem tensorPMap_commutator_right (B D : H₂ →ₗ.[ℂ] H₂)
    (x : H₁) {y : H₂} (hyD : y ∈ D.domain) (hyDB : D ⟨y, hyD⟩ ∈ B.domain)
    (hyB : y ∈ B.domain) (hyBD : B ⟨y, hyB⟩ ∈ D.domain)
    {c : ℂ} (hcomm : B ⟨D ⟨y, hyD⟩, hyDB⟩ - D ⟨B ⟨y, hyB⟩, hyBD⟩ = c • y) :
    let u : UniformSpace.Completion (H₁ ⊗[ℂ] H₂) :=
      (((x ⊗ₜ[ℂ] y : H₁ ⊗[ℂ] H₂) : UniformSpace.Completion (H₁ ⊗[ℂ] H₂)))
    ∃ (hD : u ∈ (tensorPMap (idPMap H₁) D).domain)
      (hDB : tensorPMap (idPMap H₁) D ⟨u, hD⟩ ∈ (tensorPMap (idPMap H₁) B).domain)
      (hB : u ∈ (tensorPMap (idPMap H₁) B).domain)
      (hBD : tensorPMap (idPMap H₁) B ⟨u, hB⟩ ∈ (tensorPMap (idPMap H₁) D).domain),
      tensorPMap (idPMap H₁) B ⟨tensorPMap (idPMap H₁) D ⟨u, hD⟩, hDB⟩ -
        tensorPMap (idPMap H₁) D ⟨tensorPMap (idPMap H₁) B ⟨u, hB⟩, hBD⟩ = c • u := by
  intro u
  have hx : x ∈ (idPMap H₁).domain := trivial
  have hD : u ∈ (tensorPMap (idPMap H₁) D).domain :=
    tmul_mem_tensorPMap_domain (idPMap H₁) D hx hyD
  have hB : u ∈ (tensorPMap (idPMap H₁) B).domain :=
    tmul_mem_tensorPMap_domain (idPMap H₁) B hx hyB
  have hD_val : tensorPMap (idPMap H₁) D ⟨u, hD⟩ =
      (((x ⊗ₜ[ℂ] D ⟨y, hyD⟩ : H₁ ⊗[ℂ] H₂) : UniformSpace.Completion (H₁ ⊗[ℂ] H₂))) :=
    tensorPMap_tmul (idPMap H₁) D hx hyD
  have hB_val : tensorPMap (idPMap H₁) B ⟨u, hB⟩ =
      (((x ⊗ₜ[ℂ] B ⟨y, hyB⟩ : H₁ ⊗[ℂ] H₂) : UniformSpace.Completion (H₁ ⊗[ℂ] H₂))) :=
    tensorPMap_tmul (idPMap H₁) B hx hyB
  have hDB : tensorPMap (idPMap H₁) D ⟨u, hD⟩ ∈ (tensorPMap (idPMap H₁) B).domain := by
    rw [hD_val]; exact tmul_mem_tensorPMap_domain (idPMap H₁) B hx hyDB
  have hBD : tensorPMap (idPMap H₁) B ⟨u, hB⟩ ∈ (tensorPMap (idPMap H₁) D).domain := by
    rw [hB_val]; exact tmul_mem_tensorPMap_domain (idPMap H₁) D hx hyBD
  refine ⟨hD, hDB, hB, hBD, ?_⟩
  have hsub1 : (⟨tensorPMap (idPMap H₁) D ⟨u, hD⟩, hDB⟩ : (tensorPMap (idPMap H₁) B).domain) =
      ⟨(((x ⊗ₜ[ℂ] D ⟨y, hyD⟩ : H₁ ⊗[ℂ] H₂) : UniformSpace.Completion (H₁ ⊗[ℂ] H₂))),
        tmul_mem_tensorPMap_domain (idPMap H₁) B hx hyDB⟩ := Subtype.ext hD_val
  have hsub2 : (⟨tensorPMap (idPMap H₁) B ⟨u, hB⟩, hBD⟩ : (tensorPMap (idPMap H₁) D).domain) =
      ⟨(((x ⊗ₜ[ℂ] B ⟨y, hyB⟩ : H₁ ⊗[ℂ] H₂) : UniformSpace.Completion (H₁ ⊗[ℂ] H₂))),
        tmul_mem_tensorPMap_domain (idPMap H₁) D hx hyBD⟩ := Subtype.ext hB_val
  rw [hsub1, hsub2, tensorPMap_tmul (idPMap H₁) B hx hyDB, tensorPMap_tmul (idPMap H₁) D hx hyBD]
  change (((x ⊗ₜ[ℂ] B ⟨D ⟨y, hyD⟩, hyDB⟩ : H₁ ⊗[ℂ] H₂) :
      UniformSpace.Completion (H₁ ⊗[ℂ] H₂))) -
    (((x ⊗ₜ[ℂ] D ⟨B ⟨y, hyB⟩, hyBD⟩ : H₁ ⊗[ℂ] H₂) :
      UniformSpace.Completion (H₁ ⊗[ℂ] H₂))) = c • u
  rw [← UniformSpace.Completion.coe_sub, ← TensorProduct.tmul_sub, hcomm, ← TensorProduct.smul_tmul]
  exact UniformSpace.Completion.toComplₗᵢ.map_smul c (x ⊗ₜ[ℂ] y)

/-- Commutativity of operators `A ⊗ I` and `I ⊗ B` acting on opposite tensor factors on pure
tensors. -/
theorem tensorPMap_comm_swap (A : H₁ →ₗ.[ℂ] H₁) (B : H₂ →ₗ.[ℂ] H₂)
    {x : H₁} (hx : x ∈ A.domain) {y : H₂} (hy : y ∈ B.domain) :
    let u : UniformSpace.Completion (H₁ ⊗[ℂ] H₂) :=
      (((x ⊗ₜ[ℂ] y : H₁ ⊗[ℂ] H₂) : UniformSpace.Completion (H₁ ⊗[ℂ] H₂)))
    ∃ (hB : u ∈ (tensorPMap (idPMap H₁) B).domain)
      (hBA : tensorPMap (idPMap H₁) B ⟨u, hB⟩ ∈ (tensorPMap A (idPMap H₂)).domain)
      (hA : u ∈ (tensorPMap A (idPMap H₂)).domain)
      (hAB : tensorPMap A (idPMap H₂) ⟨u, hA⟩ ∈ (tensorPMap (idPMap H₁) B).domain),
      tensorPMap A (idPMap H₂) ⟨tensorPMap (idPMap H₁) B ⟨u, hB⟩, hBA⟩ =
        tensorPMap (idPMap H₁) B ⟨tensorPMap A (idPMap H₂) ⟨u, hA⟩, hAB⟩ := by
  intro u
  have hxid : x ∈ (idPMap H₁).domain := trivial
  have hyid : y ∈ (idPMap H₂).domain := trivial
  have hB : u ∈ (tensorPMap (idPMap H₁) B).domain :=
    tmul_mem_tensorPMap_domain (idPMap H₁) B hxid hy
  have hA : u ∈ (tensorPMap A (idPMap H₂)).domain :=
    tmul_mem_tensorPMap_domain A (idPMap H₂) hx hyid
  have hB_val : tensorPMap (idPMap H₁) B ⟨u, hB⟩ =
      (((x ⊗ₜ[ℂ] B ⟨y, hy⟩ : H₁ ⊗[ℂ] H₂) : UniformSpace.Completion (H₁ ⊗[ℂ] H₂))) :=
    tensorPMap_tmul (idPMap H₁) B hxid hy
  have hA_val : tensorPMap A (idPMap H₂) ⟨u, hA⟩ =
      (((A ⟨x, hx⟩ ⊗ₜ[ℂ] y : H₁ ⊗[ℂ] H₂) : UniformSpace.Completion (H₁ ⊗[ℂ] H₂))) :=
    tensorPMap_tmul A (idPMap H₂) hx hyid
  have hBA : tensorPMap (idPMap H₁) B ⟨u, hB⟩ ∈ (tensorPMap A (idPMap H₂)).domain := by
    rw [hB_val]; exact tmul_mem_tensorPMap_domain A (idPMap H₂) hx trivial
  have hAB : tensorPMap A (idPMap H₂) ⟨u, hA⟩ ∈ (tensorPMap (idPMap H₁) B).domain := by
    rw [hA_val]; exact tmul_mem_tensorPMap_domain (idPMap H₁) B trivial hy
  refine ⟨hB, hBA, hA, hAB, ?_⟩
  have hsub1 : (⟨tensorPMap (idPMap H₁) B ⟨u, hB⟩, hBA⟩ : (tensorPMap A (idPMap H₂)).domain) =
      ⟨(((x ⊗ₜ[ℂ] B ⟨y, hy⟩ : H₁ ⊗[ℂ] H₂) : UniformSpace.Completion (H₁ ⊗[ℂ] H₂))),
        tmul_mem_tensorPMap_domain A (idPMap H₂) hx trivial⟩ := Subtype.ext hB_val
  have hsub2 : (⟨tensorPMap A (idPMap H₂) ⟨u, hA⟩, hAB⟩ : (tensorPMap (idPMap H₁) B).domain) =
      ⟨(((A ⟨x, hx⟩ ⊗ₜ[ℂ] y : H₁ ⊗[ℂ] H₂) : UniformSpace.Completion (H₁ ⊗[ℂ] H₂))),
        tmul_mem_tensorPMap_domain (idPMap H₁) B trivial hy⟩ := Subtype.ext hA_val
  rw [hsub1, hsub2, tensorPMap_tmul A (idPMap H₂) hx trivial,
    tensorPMap_tmul (idPMap H₁) B trivial hy]
  rfl

end TensorPMapDef

/-- Momentum-space creation operator $\hat{a}_{pq}^+(\varphi) \otimes I_{int}$ on
`CoveringFockSpace`. -/
def coveringCreatePQ (φ : MomentumHilbert) : CoveringFockSpace →ₗ.[ℂ] CoveringFockSpace :=
  tensorPMap (SymmetricFock.createOp φ) (idPMap (SymmetricFock.SymFock OscillatorHilbert))

/-- Unfolding lemma for `coveringCreatePQ`. -/
theorem coveringCreatePQ_def (φ : MomentumHilbert) :
    coveringCreatePQ φ =
      tensorPMap (SymmetricFock.createOp φ)
        (idPMap (SymmetricFock.SymFock OscillatorHilbert)) := by rfl

/-- Momentum-space annihilation operator $\hat{a}_{pq}(\varphi) \otimes I_{int}$ on
`CoveringFockSpace`. -/
def coveringAnnihilPQ (φ : MomentumHilbert) : CoveringFockSpace →ₗ.[ℂ] CoveringFockSpace :=
  tensorPMap (SymmetricFock.annihilOp φ) (idPMap (SymmetricFock.SymFock OscillatorHilbert))

/-- Unfolding lemma for `coveringAnnihilPQ`. -/
theorem coveringAnnihilPQ_def (φ : MomentumHilbert) :
    coveringAnnihilPQ φ =
      tensorPMap (SymmetricFock.annihilOp φ)
        (idPMap (SymmetricFock.SymFock OscillatorHilbert)) := by rfl

/-- Internal-oscillator creation operator $I_{pq} \otimes \hat{a}_{int}^+(n)$ on
`CoveringFockSpace`. -/
def coveringCreateInt (n : ℕ) : CoveringFockSpace →ₗ.[ℂ] CoveringFockSpace :=
  tensorPMap (idPMap (SymmetricFock.SymFock MomentumHilbert)) (SymmetricFock.createOp (oscKet n))

/-- Unfolding lemma for `coveringCreateInt`. -/
theorem coveringCreateInt_def (n : ℕ) :
    coveringCreateInt n =
      tensorPMap (idPMap (SymmetricFock.SymFock MomentumHilbert))
        (SymmetricFock.createOp (oscKet n)) := by rfl

/-- Internal-oscillator annihilation operator $I_{pq} \otimes \hat{a}_{int}(n)$ on
`CoveringFockSpace`. -/
def coveringAnnihilInt (n : ℕ) : CoveringFockSpace →ₗ.[ℂ] CoveringFockSpace :=
  tensorPMap (idPMap (SymmetricFock.SymFock MomentumHilbert)) (SymmetricFock.annihilOp (oscKet n))

/-- Unfolding lemma for `coveringAnnihilInt`. -/
theorem coveringAnnihilInt_def (n : ℕ) :
    coveringAnnihilInt n =
      tensorPMap (idPMap (SymmetricFock.SymFock MomentumHilbert))
        (SymmetricFock.annihilOp (oscKet n)) := by rfl

/-- Combined vortex-mode creation operator
$\hat{\boldsymbol{\mathfrak{a}}}^+(\varphi; n) = \hat{a}_{pq}^+(\varphi) \otimes \hat{a}_{int}^+(n)$
on `CoveringFockSpace`. -/
def coveringCreateMode (φ : MomentumHilbert) (n : ℕ) :
    CoveringFockSpace →ₗ.[ℂ] CoveringFockSpace :=
  tensorPMap (SymmetricFock.createOp φ) (SymmetricFock.createOp (oscKet n))

/-- Unfolding lemma for `coveringCreateMode`. -/
theorem coveringCreateMode_def (φ : MomentumHilbert) (n : ℕ) :
    coveringCreateMode φ n =
      tensorPMap (SymmetricFock.createOp φ) (SymmetricFock.createOp (oscKet n)) := by rfl

/-- Combined vortex-mode annihilation operator
$\hat{\boldsymbol{\mathfrak{a}}}(\varphi; n) = \hat{a}_{pq}(\varphi) \otimes \hat{a}_{int}(n)$
on `CoveringFockSpace`. -/
def coveringAnnihilMode (φ : MomentumHilbert) (n : ℕ) :
    CoveringFockSpace →ₗ.[ℂ] CoveringFockSpace :=
  tensorPMap (SymmetricFock.annihilOp φ) (SymmetricFock.annihilOp (oscKet n))

/-- Unfolding lemma for `coveringAnnihilMode`. -/
theorem coveringAnnihilMode_def (φ : MomentumHilbert) (n : ℕ) :
    coveringAnnihilMode φ n =
      tensorPMap (SymmetricFock.annihilOp φ) (SymmetricFock.annihilOp (oscKet n)) := by rfl

/-- Formal adjointness between `coveringAnnihilPQ φ` and `coveringCreatePQ φ`. -/
theorem coveringAnnihilPQ_isFormalAdjoint_coveringCreatePQ (φ : MomentumHilbert) :
    (coveringAnnihilPQ φ).IsFormalAdjoint (coveringCreatePQ φ) := by
  exact tensorPMap_isFormalAdjoint (SymmetricFock.inner_annihilOp_eq_inner_createOp φ)
    (idPMap_isFormalAdjoint _)

/-- Formal adjointness between `coveringAnnihilInt n` and `coveringCreateInt n`. -/
theorem coveringAnnihilInt_isFormalAdjoint_coveringCreateInt (n : ℕ) :
    (coveringAnnihilInt n).IsFormalAdjoint (coveringCreateInt n) := by
  exact tensorPMap_isFormalAdjoint (idPMap_isFormalAdjoint _)
    (SymmetricFock.inner_annihilOp_eq_inner_createOp (oscKet n))

/-- Formal adjointness between `coveringAnnihilMode φ n` and `coveringCreateMode φ n`. -/
theorem coveringAnnihilMode_isFormalAdjoint_coveringCreateMode (φ : MomentumHilbert) (n : ℕ) :
    (coveringAnnihilMode φ n).IsFormalAdjoint (coveringCreateMode φ n) := by
  exact tensorPMap_isFormalAdjoint (SymmetricFock.inner_annihilOp_eq_inner_createOp φ)
    (SymmetricFock.inner_annihilOp_eq_inner_createOp (oscKet n))

/-- Product vacuum state $|0\rangle_{\mathfrak{H}'} = |0\rangle_{pq} \otimes |0\rangle_{int} \in
\mathfrak{H}'$. -/
def coveringVacuum : CoveringFockSpace :=
  (((SymmetricFock.vacuum : SymmetricFock.SymFock MomentumHilbert) ⊗ₜ[ℂ]
      (SymmetricFock.vacuum : SymmetricFock.SymFock OscillatorHilbert) :
      SymmetricFock.SymFock MomentumHilbert ⊗[ℂ] SymmetricFock.SymFock OscillatorHilbert) :
    CoveringFockSpace)

/-- Unfolding lemma for `coveringVacuum`. -/
theorem coveringVacuum_def :
    coveringVacuum =
      (((SymmetricFock.vacuum : SymmetricFock.SymFock MomentumHilbert) ⊗ₜ[ℂ]
          (SymmetricFock.vacuum : SymmetricFock.SymFock OscillatorHilbert) :
          SymmetricFock.SymFock MomentumHilbert ⊗[ℂ] SymmetricFock.SymFock OscillatorHilbert) :
        CoveringFockSpace) := by rfl

private lemma createOp_vacuum_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (f : H) :
    SymmetricFock.createOp f
        ⟨SymmetricFock.vacuum, SymmetricFock.vacuum_mem_numberOpSqrt_domain⟩ =
      SymmetricFock.sectorIncl 1 (SymmetricFock.symPow 1 f) := by
  refine lp.ext (funext fun k ↦ ?_)
  cases k with
  | zero =>
    change (0 : SymmetricFock.SymSector H 0) =
      SymmetricFock.sectorIncl 1 (SymmetricFock.symPow 1 f) 0
    rw [SymmetricFock.sectorIncl_apply_of_ne (Nat.succ_ne_zero 0).symm]
  | succ m =>
    cases m with
    | zero =>
      change SymmetricFock.createSector 0 f (SymmetricFock.vacuum 0) =
        SymmetricFock.sectorIncl 1 (SymmetricFock.symPow 1 f) 1
      rw [SymmetricFock.vacuum_zero, SymmetricFock.symPow_zero_eq_const (0 : H) f,
        SymmetricFock.createSector_symPow_self, SymmetricFock.sectorIncl_apply_same]
      simp
    | succ r =>
      change SymmetricFock.createSector (r + 1) f (SymmetricFock.vacuum (r + 1)) =
        SymmetricFock.sectorIncl 1 (SymmetricFock.symPow 1 f) (r + 2)
      rw [SymmetricFock.vacuum_succ, map_zero, SymmetricFock.sectorIncl_apply_of_ne (by omega)]

/-- Annihilation of `coveringVacuum` by `coveringAnnihilPQ φ`. -/
theorem coveringAnnihilPQ_vacuum (φ : MomentumHilbert) :
    ∃ h : coveringVacuum ∈ (coveringAnnihilPQ φ).domain,
      coveringAnnihilPQ φ ⟨coveringVacuum, h⟩ = 0 := by
  exact tensorPMap_tmul_left_zero (SymmetricFock.annihilOp φ)
    (idPMap (SymmetricFock.SymFock OscillatorHilbert))
    SymmetricFock.vacuum_mem_numberOpSqrt_domain (SymmetricFock.annihilOp_vacuum φ) trivial

/-- Annihilation of `coveringVacuum` by `coveringAnnihilInt n`. -/
theorem coveringAnnihilInt_vacuum (n : ℕ) :
    ∃ h : coveringVacuum ∈ (coveringAnnihilInt n).domain,
      coveringAnnihilInt n ⟨coveringVacuum, h⟩ = 0 := by
  exact tensorPMap_tmul_right_zero (idPMap (SymmetricFock.SymFock MomentumHilbert))
    (SymmetricFock.annihilOp (oscKet n))
    trivial SymmetricFock.vacuum_mem_numberOpSqrt_domain
    (SymmetricFock.annihilOp_vacuum (oscKet n))

/-- Annihilation of `coveringVacuum` by the combined mode annihilation operator
`coveringAnnihilMode φ n`. -/
theorem coveringAnnihilMode_vacuum (φ : MomentumHilbert) (n : ℕ) :
    ∃ h : coveringVacuum ∈ (coveringAnnihilMode φ n).domain,
      coveringAnnihilMode φ n ⟨coveringVacuum, h⟩ = 0 := by
  exact tensorPMap_tmul_left_zero (SymmetricFock.annihilOp φ)
    (SymmetricFock.annihilOp (oscKet n))
    SymmetricFock.vacuum_mem_numberOpSqrt_domain (SymmetricFock.annihilOp_vacuum φ)
    SymmetricFock.vacuum_mem_numberOpSqrt_domain

/-- Creation of a single-vortex product state from `coveringVacuum` by
`coveringCreateMode φ n`. -/
theorem coveringCreateMode_vacuum (φ : MomentumHilbert) (n : ℕ) :
    ∃ h : coveringVacuum ∈ (coveringCreateMode φ n).domain,
      coveringCreateMode φ n ⟨coveringVacuum, h⟩ =
        (((SymmetricFock.sectorIncl 1 (SymmetricFock.symPow 1 φ) ⊗ₜ[ℂ]
            SymmetricFock.sectorIncl 1 (SymmetricFock.symPow 1 (oscKet n)) :
            SymmetricFock.SymFock MomentumHilbert ⊗[ℂ] SymmetricFock.SymFock OscillatorHilbert) :
          CoveringFockSpace)) := by
  exact tensorPMap_tmul_pair_eq (SymmetricFock.createOp φ) (SymmetricFock.createOp (oscKet n))
    SymmetricFock.vacuum_mem_numberOpSqrt_domain SymmetricFock.vacuum_mem_numberOpSqrt_domain
    (createOp_vacuum_eq φ) (createOp_vacuum_eq (oscKet n))

/-- Momentum-factor canonical commutation relation
$[\hat{a}_{pq}(\varphi_1), \hat{a}_{pq}^+(\varphi_2)] (\Psi \otimes \Phi) =
\langle \varphi_1, \varphi_2 \rangle (\Psi \otimes \Phi)$ for
$\Psi \in \mathcal{D}(\hat{N}_{pq})$. -/
theorem coveringCommutatorPQ_tmul (φ₁ φ₂ : MomentumHilbert)
    {Ψ : SymmetricFock.SymFock MomentumHilbert}
    (hΨ : Ψ ∈ (SymmetricFock.numberOp (H := MomentumHilbert)).domain)
    (Φ : SymmetricFock.SymFock OscillatorHilbert) :
    let u : CoveringFockSpace :=
      (((Ψ ⊗ₜ[ℂ] Φ :
          SymmetricFock.SymFock MomentumHilbert ⊗[ℂ] SymmetricFock.SymFock OscillatorHilbert) :
        CoveringFockSpace))
    ∃ (hcr : u ∈ (coveringCreatePQ φ₂).domain)
      (hcr_an : coveringCreatePQ φ₂ ⟨u, hcr⟩ ∈ (coveringAnnihilPQ φ₁).domain)
      (han : u ∈ (coveringAnnihilPQ φ₁).domain)
      (han_cr : coveringAnnihilPQ φ₁ ⟨u, han⟩ ∈ (coveringCreatePQ φ₂).domain),
      coveringAnnihilPQ φ₁ ⟨coveringCreatePQ φ₂ ⟨u, hcr⟩, hcr_an⟩ -
        coveringCreatePQ φ₂ ⟨coveringAnnihilPQ φ₁ ⟨u, han⟩, han_cr⟩ =
        ⟪φ₁, φ₂⟫_ℂ • u := by
  exact tensorPMap_commutator_left (H₂ := SymmetricFock.SymFock OscillatorHilbert)
    (SymmetricFock.annihilOp φ₁) (SymmetricFock.createOp φ₂)
    (SymmetricFock.numberOp_domain_le_numberOpSqrt_domain hΨ)
    (SymmetricFock.createOp_mem_numberOpSqrt_domain φ₂ hΨ)
    (SymmetricFock.numberOp_domain_le_numberOpSqrt_domain hΨ)
    (SymmetricFock.annihilOp_mem_numberOpSqrt_domain φ₁ hΨ) Φ
    (SymmetricFock.annihilOp_createOp_sub_createOp_annihilOp φ₁ φ₂ hΨ)

/-- Internal-factor canonical commutation relation
$[\hat{a}_{int}(m), \hat{a}_{int}^+(n)] (\Psi \otimes \Phi) =
\delta_{mn} (\Psi \otimes \Phi)$ for $\Phi \in \mathcal{D}(\hat{N}_{int})$. -/
theorem coveringCommutatorInt_tmul (m n : ℕ)
    (Ψ : SymmetricFock.SymFock MomentumHilbert)
    {Φ : SymmetricFock.SymFock OscillatorHilbert}
    (hΦ : Φ ∈ (SymmetricFock.numberOp (H := OscillatorHilbert)).domain) :
    let u : CoveringFockSpace :=
      (((Ψ ⊗ₜ[ℂ] Φ :
          SymmetricFock.SymFock MomentumHilbert ⊗[ℂ] SymmetricFock.SymFock OscillatorHilbert) :
        CoveringFockSpace))
    ∃ (hcr : u ∈ (coveringCreateInt n).domain)
      (hcr_an : coveringCreateInt n ⟨u, hcr⟩ ∈ (coveringAnnihilInt m).domain)
      (han : u ∈ (coveringAnnihilInt m).domain)
      (han_cr : coveringAnnihilInt m ⟨u, han⟩ ∈ (coveringCreateInt n).domain),
      coveringAnnihilInt m ⟨coveringCreateInt n ⟨u, hcr⟩, hcr_an⟩ -
        coveringCreateInt n ⟨coveringAnnihilInt m ⟨u, han⟩, han_cr⟩ =
        (if m = n then (1 : ℂ) else 0) • u := by
  have hccr :
      SymmetricFock.annihilOp (oscKet m) ⟨SymmetricFock.createOp (oscKet n)
          ⟨Φ, SymmetricFock.numberOp_domain_le_numberOpSqrt_domain hΦ⟩,
          SymmetricFock.createOp_mem_numberOpSqrt_domain (oscKet n) hΦ⟩ -
        SymmetricFock.createOp (oscKet n) ⟨SymmetricFock.annihilOp (oscKet m)
          ⟨Φ, SymmetricFock.numberOp_domain_le_numberOpSqrt_domain hΦ⟩,
          SymmetricFock.annihilOp_mem_numberOpSqrt_domain (oscKet m) hΦ⟩ =
        (if m = n then (1 : ℂ) else 0) • Φ := by
    rw [SymmetricFock.annihilOp_createOp_sub_createOp_annihilOp (oscKet m) (oscKet n) hΦ,
      inner_oscKet m n]
  exact tensorPMap_commutator_right (H₁ := SymmetricFock.SymFock MomentumHilbert)
    (SymmetricFock.annihilOp (oscKet m)) (SymmetricFock.createOp (oscKet n))
    Ψ (SymmetricFock.numberOp_domain_le_numberOpSqrt_domain hΦ)
    (SymmetricFock.createOp_mem_numberOpSqrt_domain (oscKet n) hΦ)
    (SymmetricFock.numberOp_domain_le_numberOpSqrt_domain hΦ)
    (SymmetricFock.annihilOp_mem_numberOpSqrt_domain (oscKet m) hΦ) hccr

/-- Commutativity of momentum-space annihilation with internal-oscillator creation on
`CoveringFockSpace`: $[\hat{a}_{pq}(\varphi), \hat{a}_{int}^+(n)] (\Psi \otimes \Phi) = 0$. -/
theorem coveringAnnihilPQ_comm_coveringCreateInt_tmul (φ : MomentumHilbert) (n : ℕ)
    {Ψ : SymmetricFock.SymFock MomentumHilbert}
    (hΨ : Ψ ∈ (SymmetricFock.numberOpSqrt (H := MomentumHilbert)).domain)
    {Φ : SymmetricFock.SymFock OscillatorHilbert}
    (hΦ : Φ ∈ (SymmetricFock.numberOpSqrt (H := OscillatorHilbert)).domain) :
    let u : CoveringFockSpace :=
      (((Ψ ⊗ₜ[ℂ] Φ :
          SymmetricFock.SymFock MomentumHilbert ⊗[ℂ] SymmetricFock.SymFock OscillatorHilbert) :
        CoveringFockSpace))
    ∃ (hcr : u ∈ (coveringCreateInt n).domain)
      (hcr_an : coveringCreateInt n ⟨u, hcr⟩ ∈ (coveringAnnihilPQ φ).domain)
      (han : u ∈ (coveringAnnihilPQ φ).domain)
      (han_cr : coveringAnnihilPQ φ ⟨u, han⟩ ∈ (coveringCreateInt n).domain),
      coveringAnnihilPQ φ ⟨coveringCreateInt n ⟨u, hcr⟩, hcr_an⟩ =
        coveringCreateInt n ⟨coveringAnnihilPQ φ ⟨u, han⟩, han_cr⟩ := by
  exact tensorPMap_comm_swap (SymmetricFock.annihilOp φ) (SymmetricFock.createOp (oscKet n)) hΨ hΦ

end CoveringOperators

end Papers.arxiv_2303_05908

end

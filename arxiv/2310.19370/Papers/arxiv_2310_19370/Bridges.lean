module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liao Qianfen, Liu Weijun, Zhang Pengli,
   "Some properties of generalized Cayley graphs", arXiv:2310.19370,
   https://arxiv.org/abs/2310.19370. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.CubicIntegral
public import Papers.arxiv_2310_19370.GenCayleyGraph

/-!
# Conjugation, Tensor-Product, Isomorphism-Transport, and Graph-Recognition Bridges

This module establishes the shared structural bridges used in the spectral and connectivity
classifications of generalized Cayley graphs:

1. Conjugation invariance `genCayleyConjIso` and `omegaElem_conj` / `genCayleyOmega_conj` /
   `genCayleyBigOmega_conj`.
2. Tensor-product connectivity and direct-product generalized Cayley graph decomposition
   `connected_of_tensorProd`, `IsGenCayleySet.prod`, and `tensorProd_genCayleyGraph_eq`.
3. Multiplicative-equivalence (`MulEquiv`) transport of generalized Cayley graphs, existence of
   cubic generalized Cayley graphs, and the universal connected-and-integral property.
4. Bridge from `SimpleGraph.card_mem_bussemakerCvetkovicOrders_of_connected_cubic_isIntegral`
   to the finite group order constraint `Nat.card G ∈ SimpleGraph.bussemakerCvetkovicOrders`.
5. Canonical reference-graph recognition: `4 + 4` bipartite `3`-regular graphs are isomorphic to
   `hypercubeGraph 3`, and `3`-element partition elimination
   `exists_bool_part_disjoint_of_card_three`.

## Main declarations

* `Papers.«arxiv-2310.19370».genCayleyConjIso`,
  `Papers.«arxiv-2310.19370».IsGenCayleySet.conj`.
* `Papers.«arxiv-2310.19370».connected_of_tensorProd`,
  `Papers.«arxiv-2310.19370».IsGenCayleySet.prod`,
  `Papers.«arxiv-2310.19370».IsGenCayleySet.tensorProd_genCayleyGraph_eq`.
* `Papers.«arxiv-2310.19370».mulAutCongr`,
  `Papers.«arxiv-2310.19370».genCayleyMulEquivIso`,
  `Papers.«arxiv-2310.19370».exists_cubic_genCayleyGraph_of_mulEquiv`,
  `Papers.«arxiv-2310.19370».forall_cubic_genCayleyGraph_connected_isIntegral_of_mulEquiv`,
  `Papers.«arxiv-2310.19370».exists_cubic_genCayleyGraph_set_iff_finset`,
  `Papers.«arxiv-2310.19370».forall_cubic_genCayleyGraph_set_iff_finset`.
* `Papers.«arxiv-2310.19370».natCard_mem_bussemakerCvetkovicOrders_of_all_cubic_genCayley`.
* `Papers.«arxiv-2310.19370».nonempty_iso_hypercube_three_of_bipartite_four`,
  `Papers.«arxiv-2310.19370».exists_bool_part_disjoint_of_card_three`.

## Source correspondence

Corresponds to Q. Liao, W. Liu, and P.-L. Zhang, *Some properties of generalized Cayley graphs*,
`arXiv:2310.19370v1`, Section 4:

* Section 4, Lemma 4.1 (`\label{lem4.0}`): `genCayleyOmega_conj`, `genCayleyBigOmega_conj`,
  `genCayleyMho_conj`, `IsGenCayleySet.conj`, `genCayleyConjIso`.
* Section 4, Lemma 4.2 (`\label{lem4.2}`, via `CubicIntegral`):
  `natCard_mem_bussemakerCvetkovicOrders_of_all_cubic_genCayley`.
* Section 4, Lemma 4.4 (`\label{lem4.11}`): `connected_of_tensorProd`.
* Section 4, Lemma 4.5 (`\label{lem4.12}`): `IsGenCayleySet.prod`,
  `IsGenCayleySet.tensorProd_genCayleyGraph_eq`.
-/

public section

namespace Papers.arxiv_2310_19370

open SimpleGraph

/-! ### 1. Automorphism Conjugation Invariance -/

section ConjBridge

variable {G : Type*} [Group G]

/-- Equivariance of `omegaElem` under conjugation in `MulAut G`. -/
theorem omegaElem_conj (α β : MulAut G) (g : G) :
    omegaElem (β * α * β⁻¹) (β g) = β (omegaElem α g) := by
  simp [omegaElem_def, map_mul]

/-- Conjugating `α` by `β` in `MulAut G` transports `genCayleyOmega` by the image under `β`. -/
theorem genCayleyOmega_conj (α β : MulAut G) :
    genCayleyOmega (β * α * β⁻¹) = β '' genCayleyOmega α := by
  ext y
  constructor
  · rintro ⟨h, rfl⟩
    refine ⟨omegaElem α (β⁻¹ h), omegaElem_mem_genCayleyOmega α (β⁻¹ h), ?_⟩
    simpa using (omegaElem_conj α β (β⁻¹ h)).symm
  · rintro ⟨x, ⟨g, rfl⟩, rfl⟩
    exact ⟨β g, omegaElem_conj α β g⟩

/-- Conjugating `α` by `β` in `MulAut G` transports `genCayleyBigOmega` by the image under
`β`. -/
theorem genCayleyBigOmega_conj (α β : MulAut G) :
    genCayleyBigOmega (β * α * β⁻¹) = β '' genCayleyBigOmega α := by
  ext y
  rw [mem_genCayleyBigOmega, genCayleyOmega_conj]
  constructor
  · rintro ⟨hnot, hinv⟩
    refine ⟨β⁻¹ y, ⟨fun hx ↦ hnot ⟨β⁻¹ y, hx, β.apply_symm_apply y⟩, ?_⟩, β.apply_symm_apply y⟩
    apply β.injective
    simpa [map_inv] using hinv
  · rintro ⟨x, ⟨hnot, hinv⟩, rfl⟩
    refine ⟨?_, by simp [hinv]⟩
    rintro ⟨z, hz, hEq⟩
    exact hnot (β.injective hEq ▸ hz)

/-- Conjugating `α` by `β` in `MulAut G` transports `genCayleyMho` by the image under `β`. -/
theorem genCayleyMho_conj (α β : MulAut G) :
    genCayleyMho (β * α * β⁻¹) = β '' genCayleyMho α := by
  ext y
  constructor
  · intro hy
    refine ⟨β⁻¹ y, fun hinv ↦ hy ?_, β.apply_symm_apply y⟩
    simpa [hinv] using congrArg β hinv
  · rintro ⟨x, hx, rfl⟩ hinv
    apply hx
    apply β.injective
    simpa using hinv

/-- Conjugating `(α, S)` by any `β : MulAut G` yields a generalized Cayley subset `β '' S` induced
by `β * α * β⁻¹`. -/
theorem IsGenCayleySet.conj {α : MulAut G} {S : Set G} (hS : IsGenCayleySet α S) (β : MulAut G) :
    IsGenCayleySet (β * α * β⁻¹) (β '' S) := by
  have hsq : (β * α * β⁻¹) * (β * α * β⁻¹) = 1 := by
    calc (β * α * β⁻¹) * (β * α * β⁻¹)
        = β * (α * (β⁻¹ * β) * α) * β⁻¹ := by group
      _ = β * (α * α) * β⁻¹ := by simp
      _ = 1 := by simp [hS.mul_self]
  refine (isGenCayleySet_iff_disjoint_and_image_inv hsq).mpr ⟨?_, ?_⟩
  · rw [genCayleyOmega_conj]
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨s, hs, rfl⟩ ⟨x, hx, hEq⟩
    exact Set.disjoint_left.mp hS.disjoint_genCayleyOmega hs (β.injective hEq ▸ hx)
  · ext y
    simp only [Set.mem_image, Set.mem_inv]
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨s, hs, hEq⟩ := hz
      have hs' : α s⁻¹ ∈ S := hS.apply_inv_mem hs
      refine ⟨α s⁻¹, hs', ?_⟩
      have hβz : β⁻¹ z = s⁻¹ :=
        β.injective (by rw [MulAut.apply_inv_self, map_inv, hEq, inv_inv])
      simp [hβz]
    · rintro ⟨s, hs, rfl⟩
      have hs' : α s⁻¹ ∈ S := hS.apply_inv_mem hs
      refine ⟨(β (α s⁻¹))⁻¹, ⟨α s⁻¹, hs', by simp⟩, ?_⟩
      simp [hS.apply_apply]

/-- Graph isomorphism `genCayleyGraph α S ≃g genCayleyGraph (β * α * β⁻¹) (β '' S)` given by
applying `β : MulAut G` to vertices. -/
@[expose] def genCayleyConjIso (α β : MulAut G) (S : Set G) :
    genCayleyGraph α S ≃g genCayleyGraph (β * α * β⁻¹) (β '' S) where
  toEquiv := β.toEquiv
  map_rel_iff' := by
    intro g h
    change (genCayleyGraph (β * α * β⁻¹) (β '' S)).Adj (β g) (β h) ↔
      (genCayleyGraph α S).Adj g h
    have hrel : ∀ x y : G, (β * α * β⁻¹) (β x)⁻¹ * β y ∈ β '' S ↔ α x⁻¹ * y ∈ S := by
      intro x y
      have hcalc : (β * α * β⁻¹) (β x)⁻¹ * β y = β (α x⁻¹ * y) := by
        simp [map_mul]
      rw [hcalc]
      exact ⟨fun ⟨s, hs, hEq⟩ ↦ β.injective hEq ▸ hs, fun hmem ↦ ⟨_, hmem, rfl⟩⟩
    simp only [genCayleyGraph_adj', ne_eq, β.injective.eq_iff, hrel]

/-- Definitional formula for `genCayleyConjIso`. -/
theorem genCayleyConjIso_def (α β : MulAut G) (S : Set G) :
    (genCayleyConjIso α β S : G → G) = β := rfl

@[simp, grind =]
theorem genCayleyConjIso_apply (α β : MulAut G) (S : Set G) (g : G) :
    genCayleyConjIso α β S g = β g := rfl

@[simp, grind =]
theorem genCayleyConjIso_symm_apply (α β : MulAut G) (S : Set G) (g : G) :
    (genCayleyConjIso α β S).symm g = β⁻¹ g := rfl

end ConjBridge

/-! ### 2. Tensor-Product Bridges -/

section TensorProdBridges

/-- If the tensor (direct) product `X.tensorProd Y` of two simple graphs is connected, then both
factors `X` and `Y` are connected. -/
theorem connected_of_tensorProd {V W : Type*} {X : SimpleGraph V} {Y : SimpleGraph W}
    (h : (X.tensorProd Y).Connected) : X.Connected ∧ Y.Connected := by
  have hne : Nonempty (V × W) := h.nonempty
  have : Nonempty V := hne.map Prod.fst
  have : Nonempty W := hne.map Prod.snd
  exact ⟨h.map (X.tensorProdFst Y) Prod.fst_surjective,
    h.map (X.tensorProdSnd Y) Prod.snd_surjective⟩

/-- Product of two generalized Cayley subsets: if `IsGenCayleySet α₁ S₁` and
`IsGenCayleySet α₂ S₂`, then `S₁ ×ˢ S₂` is a generalized Cayley subset of `G₁ × G₂` induced by
`prodCongr α₁ α₂`. -/
theorem IsGenCayleySet.prod {G₁ G₂ : Type*} [Group G₁] [Group G₂] {α₁ : MulAut G₁}
    {α₂ : MulAut G₂} {S₁ : Set G₁} {S₂ : Set G₂} (h₁ : IsGenCayleySet α₁ S₁)
    (h₂ : IsGenCayleySet α₂ S₂) : IsGenCayleySet (prodCongr α₁ α₂) (S₁ ×ˢ S₂) := by
  refine ⟨prodCongr_mul_self_eq_one h₁.mul_self h₂.mul_self, ?_, ?_⟩
  · rintro ⟨g₁, g₂⟩ ⟨hg₁, _⟩
    exact h₁.notMem_omega g₁ hg₁
  · rintro ⟨g₁, g₂⟩ ⟨h₁', h₂'⟩ ⟨hp₁, hp₂⟩
    exact ⟨h₁.symm_mem hp₁, h₂.symm_mem hp₂⟩

/-- The tensor (direct) product of two generalized Cayley graphs coincides with
`genCayleyGraph (prodCongr α₁ α₂) (S₁ ×ˢ S₂)`. -/
theorem IsGenCayleySet.tensorProd_genCayleyGraph_eq {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    {α₁ : MulAut G₁} {α₂ : MulAut G₂} {S₁ : Set G₁} {S₂ : Set G₂}
    (h₁ : IsGenCayleySet α₁ S₁) (h₂ : IsGenCayleySet α₂ S₂) :
    (genCayleyGraph α₁ S₁).tensorProd (genCayleyGraph α₂ S₂) =
      genCayleyGraph (prodCongr α₁ α₂) (S₁ ×ˢ S₂) := by
  ext ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
  rw [tensorProd_adj, h₁.genCayleyGraph_adj, h₂.genCayleyGraph_adj,
    (h₁.prod h₂).genCayleyGraph_adj]
  rfl

end TensorProdBridges

/-! ### 3. `MulEquiv` Transport, `Set`/`Finset` Equivalence, and Bussemaker–Cvetković Bridge -/

section MulEquivTransport

variable {G H : Type*} [Group G] [Group H]

/-- Transport of group automorphisms along a multiplicative equivalence `e : G ≃* H`, sending `α`
to `e.toMulEquiv ∘ α ∘ e.symm`. -/
@[expose] def mulAutCongr (e : G ≃* H) : MulAut G ≃* MulAut H where
  toFun α := e.symm.trans (α.trans e)
  invFun β := e.trans (β.trans e.symm)
  left_inv α := by ext g; simp
  right_inv β := by ext h; simp
  map_mul' α₁ α₂ := by ext h; simp

@[simp]
theorem mulAutCongr_apply (e : G ≃* H) (α : MulAut G) (h : H) :
    mulAutCongr e α h = e (α (e.symm h)) := rfl

@[simp]
theorem mulAutCongr_symm_apply (e : G ≃* H) (β : MulAut H) (g : G) :
    (mulAutCongr e).symm β g = e.symm (β (e g)) := rfl

/-- Transport of `IsInvolutory` along `mulAutCongr e`. -/
theorem isInvolutory_mulAutCongr_iff (e : G ≃* H) {α : MulAut G} :
    IsInvolutory (mulAutCongr e α) ↔ IsInvolutory α := by
  rw [isInvolutory_iff, isInvolutory_iff, ← map_one (mulAutCongr e),
    ← (mulAutCongr e).map_mul α α, (mulAutCongr e).injective.eq_iff,
    (mulAutCongr e).injective.ne_iff]

/-- Transport of `IsGenCayleySet` along a multiplicative equivalence `e : G ≃* H`. -/
theorem IsGenCayleySet.image_mulEquiv (e : G ≃* H) {α : MulAut G} {S : Set G}
    (hS : IsGenCayleySet α S) : IsGenCayleySet (mulAutCongr e α) (e '' S) := by
  refine ⟨by rw [← map_mul, hS.mul_self, map_one], fun h ⟨s, hs, hsEq⟩ ↦ ?_,
    fun h₁ h₂ ⟨s, hs, hsEq⟩ ↦ ?_⟩
  · apply hS.notMem_omega (e.symm h)
    have hcalc : e (α (e.symm h)⁻¹ * e.symm h) = e s := by
      simpa [map_mul, map_inv] using hsEq.symm
    exact e.injective hcalc ▸ hs
  · refine ⟨α (e.symm h₁)⁻¹ * e.symm h₂, hS.symm_mem ?_, ?_⟩
    · have hcalc : e (α (e.symm h₂)⁻¹ * e.symm h₁) = e s := by
        simpa [map_mul, map_inv] using hsEq.symm
      exact e.injective hcalc ▸ hs
    · simp [map_mul, map_inv]

/-- Graph isomorphism between `genCayleyGraph α S` and
`genCayleyGraph (mulAutCongr e α) (e '' S)` induced by `e : G ≃* H`. -/
@[expose] def genCayleyMulEquivIso (e : G ≃* H) (α : MulAut G) (S : Set G) :
    genCayleyGraph α S ≃g genCayleyGraph (mulAutCongr e α) (e '' S) where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro x y
    change (genCayleyGraph (mulAutCongr e α) (e '' S)).Adj (e x) (e y) ↔
      (genCayleyGraph α S).Adj x y
    have hrel : ∀ u v : G, (mulAutCongr e α) (e u)⁻¹ * e v ∈ e '' S ↔ α u⁻¹ * v ∈ S := by
      intro u v
      have hcalc : (mulAutCongr e α) (e u)⁻¹ * e v = e (α u⁻¹ * v) := by
        simp [map_mul, map_inv]
      rw [hcalc]
      exact ⟨fun ⟨s, hs, hEq⟩ ↦ e.injective hEq ▸ hs, fun hmem ↦ ⟨_, hmem, rfl⟩⟩
    simp only [genCayleyGraph_adj', ne_eq, e.injective.eq_iff, hrel]

/-- Transfer of existence of a cubic generalized Cayley graph along `e : G ≃* H`. -/
theorem exists_cubic_genCayleyGraph_of_mulEquiv [Fintype G] [DecidableEq G] [Fintype H]
    [DecidableEq H] (e : G ≃* H)
    (hex : ∃ (α : MulAut G) (S : Finset G), IsInvolutory α ∧ IsGenCayleySet α (S : Set G) ∧
      (genCayleyGraph α (S : Set G)).IsRegularOfDegree 3) :
    ∃ (β : MulAut H) (T : Finset H), IsInvolutory β ∧ IsGenCayleySet β (T : Set H) ∧
      (genCayleyGraph β (T : Set H)).IsRegularOfDegree 3 := by
  obtain ⟨α, S, hα, hS, hReg⟩ := hex
  let T : Finset H := S.map e.toEquiv.toEmbedding
  have hTcoe : (T : Set H) = e '' (S : Set G) := by simp [T]
  have hTgen : IsGenCayleySet (mulAutCongr e α) (T : Set H) := by
    rw [hTcoe]; exact hS.image_mulEquiv e
  refine ⟨mulAutCongr e α, T, (isInvolutory_mulAutCongr_iff e).mpr hα, hTgen, ?_⟩
  rw [hTgen.isRegularOfDegree_coe_iff, Finset.card_map]
  exact hS.isRegularOfDegree_coe_iff.mp hReg

/-- Transfer of the property "all cubic generalized Cayley graphs are connected and integral"
along `e : G ≃* H`. -/
theorem forall_cubic_genCayleyGraph_connected_isIntegral_of_mulEquiv [Fintype G] [DecidableEq G]
    [Fintype H] [DecidableEq H] (e : G ≃* H)
    (hall : ∀ (α : MulAut G) (S : Finset G), IsInvolutory α → IsGenCayleySet α (S : Set G) →
      (genCayleyGraph α (S : Set G)).IsRegularOfDegree 3 →
      (genCayleyGraph α (S : Set G)).Connected ∧ (genCayleyGraph α (S : Set G)).IsIntegral) :
    ∀ (β : MulAut H) (T : Finset H), IsInvolutory β → IsGenCayleySet β (T : Set H) →
      (genCayleyGraph β (T : Set H)).IsRegularOfDegree 3 →
      (genCayleyGraph β (T : Set H)).Connected ∧ (genCayleyGraph β (T : Set H)).IsIntegral := by
  intro β T hβ hT hRegT
  let S : Finset G := T.map e.symm.toEquiv.toEmbedding
  have hS_img : e '' (S : Set G) = (T : Set H) := by
    ext y
    simp only [S, Finset.coe_map, Equiv.coe_toEmbedding, Set.mem_image, Finset.mem_coe]
    exact ⟨fun ⟨x, ⟨y', hy', hxy⟩, hxEq⟩ ↦ by subst hxy; simpa [← hxEq] using hy',
      fun hy ↦ ⟨e.symm y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩⟩
  have hSgen : IsGenCayleySet ((mulAutCongr e).symm β) (S : Set G) := by
    have hinv := hT.image_mulEquiv e.symm
    have heq1 : mulAutCongr e.symm β = (mulAutCongr e).symm β := rfl
    have heq2 : (e.symm '' (T : Set H)) = (S : Set G) := by
      ext x; simp [S, MulEquiv.symm_apply_eq]
    rwa [heq1, heq2] at hinv
  have hα : IsInvolutory ((mulAutCongr e).symm β) := by
    rwa [← isInvolutory_mulAutCongr_iff e, MulEquiv.apply_symm_apply]
  have hRegS : (genCayleyGraph ((mulAutCongr e).symm β) (S : Set G)).IsRegularOfDegree 3 := by
    rw [hSgen.isRegularOfDegree_coe_iff, Finset.card_map]
    exact hT.isRegularOfDegree_coe_iff.mp hRegT
  obtain ⟨hConnS, hIntS⟩ := hall _ S hα hSgen hRegS
  have hiso0 := genCayleyMulEquivIso e ((mulAutCongr e).symm β) (S : Set G)
  rw [MulEquiv.apply_symm_apply, hS_img] at hiso0
  exact ⟨hiso0.connected_iff.mp hConnS, hiso0.isIntegral_iff.mp hIntS⟩

/-- Equivalence between `Finset G` and `Set G` formulations of admitting a cubic generalized
Cayley graph on a finite group `G`. -/
theorem exists_cubic_genCayleyGraph_set_iff_finset [Fintype G] [DecidableEq G] :
    (∃ (α : MulAut G) (S : Set G) (_ : DecidablePred (· ∈ S)),
        IsInvolutory α ∧ IsGenCayleySet α S ∧ (genCayleyGraph α S).IsRegularOfDegree 3) ↔
      (∃ (α : MulAut G) (S : Finset G),
        IsInvolutory α ∧ IsGenCayleySet α (S : Set G) ∧
          (genCayleyGraph α (S : Set G)).IsRegularOfDegree 3) := by
  classical
  constructor
  · rintro ⟨α, S, inst, hα, hS, hReg⟩
    let T : Finset G := S.toFinset
    have hTcoe : (T : Set G) = S := Set.coe_toFinset S
    have hncard : (T : Set G).ncard = 3 := by
      rw [hTcoe]; exact hS.isRegularOfDegree_iff.mp hReg
    have hTgen : IsGenCayleySet α (T : Set G) := hTcoe.symm ▸ hS
    exact ⟨α, T, hα, hTgen, hTgen.isRegularOfDegree_iff.mpr hncard⟩
  · rintro ⟨α, S, hα, hS, hReg⟩
    exact ⟨α, (S : Set G), inferInstance, hα, hS, hReg⟩

/-- Equivalence between `Finset G` and `Set G` formulations of having all cubic generalized Cayley
graphs connected and integral on a finite group `G`. -/
theorem forall_cubic_genCayleyGraph_set_iff_finset [Fintype G] [DecidableEq G] :
    (∀ (α : MulAut G) (S : Set G) [DecidablePred (· ∈ S)],
        IsInvolutory α → IsGenCayleySet α S → (genCayleyGraph α S).IsRegularOfDegree 3 →
        (genCayleyGraph α S).Connected ∧ (genCayleyGraph α S).IsIntegral) ↔
      (∀ (α : MulAut G) (S : Finset G),
        IsInvolutory α → IsGenCayleySet α (S : Set G) →
          (genCayleyGraph α (S : Set G)).IsRegularOfDegree 3 →
          (genCayleyGraph α (S : Set G)).Connected ∧
            (genCayleyGraph α (S : Set G)).IsIntegral) := by
  classical
  constructor
  · intro h α S hα hS hReg
    exact h α (S : Set G) hα hS hReg
  · intro h α S inst hα hS hReg
    let T : Finset G := S.toFinset
    have hTcoe : (T : Set G) = S := Set.coe_toFinset S
    have hTgen : IsGenCayleySet α (T : Set G) := hTcoe.symm ▸ hS
    have hRegT : (genCayleyGraph α (T : Set G)).IsRegularOfDegree 3 := by
      rw [hTgen.isRegularOfDegree_iff, hTcoe]
      exact hS.isRegularOfDegree_iff.mp hReg
    obtain ⟨hConn, hInt⟩ := h α T hα hTgen hRegT
    exact ⟨hTcoe ▸ hConn, by convert hInt using 2; exact hTcoe.symm⟩

/-- Bussemaker–Cvetković order constraint for generalized Cayley graphs: if a finite group `G`
admits a cubic generalized Cayley graph and all cubic generalized Cayley graphs of `G` are
connected and integral, then `Nat.card G ∈ SimpleGraph.bussemakerCvetkovicOrders`. -/
theorem natCard_mem_bussemakerCvetkovicOrders_of_all_cubic_genCayley
    [Fintype G] [DecidableEq G]
    (hex : ∃ (α : MulAut G) (S : Finset G), IsInvolutory α ∧ IsGenCayleySet α (S : Set G) ∧
      (genCayleyGraph α (S : Set G)).IsRegularOfDegree 3)
    (hall : ∀ (α : MulAut G) (S : Finset G), IsInvolutory α → IsGenCayleySet α (S : Set G) →
      (genCayleyGraph α (S : Set G)).IsRegularOfDegree 3 →
      (genCayleyGraph α (S : Set G)).Connected ∧ (genCayleyGraph α (S : Set G)).IsIntegral) :
    Nat.card G ∈ SimpleGraph.bussemakerCvetkovicOrders := by
  obtain ⟨α, S, hα, hS, hReg⟩ := hex
  obtain ⟨hConn, hInt⟩ := hall α S hα hS hReg
  rw [Nat.card_eq_fintype_card]
  exact card_mem_bussemakerCvetkovicOrders_of_connected_cubic_isIntegral hConn hReg hInt

end MulEquivTransport

/-! ### 4. Bipartite `4 + 4` Hypercube Rigidity and `3`-Element Partition Helper -/

section HypercubeRigidity

private def boolParity3 (x : Fin 3 → Bool) : Bool :=
  bne (bne (x 0) (x 1)) (x 2)

private def boolNeg3 (x : Fin 3 → Bool) : Fin 3 → Bool :=
  fun i ↦ !x i

private lemma boolNeg3_involutive (x : Fin 3 → Bool) : boolNeg3 (boolNeg3 x) = x := by
  ext i; simp [boolNeg3]

private lemma boolParity3_neg (x : Fin 3 → Bool) :
    boolParity3 (boolNeg3 x) = !boolParity3 x := by
  cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;> simp [boolParity3, boolNeg3, h0, h1, h2]

private lemma card_boolParity3_false :
    Fintype.card {x : Fin 3 → Bool // boolParity3 x = false} = 4 := by
  decide

private lemma hypercube3_not_adj_same_parity (x y : Fin 3 → Bool)
    (h : boolParity3 x = boolParity3 y) : ¬ (hypercubeGraph 3).Adj x y := by
  revert x y h
  decide

private lemma hypercube3_adj_false_true (x y : Fin 3 → Bool)
    (hx : boolParity3 x = false) (hy : boolParity3 y = true) :
    (hypercubeGraph 3).Adj x y ↔ boolNeg3 y ≠ x := by
  revert x y hx hy
  decide

/-- Every `3`-regular bipartite simple graph on `8` vertices with `4 + 4` bipartition parts `A` and
`Aᶜ` is isomorphic to the `3`-dimensional binary hypercube `hypercubeGraph 3`. -/
theorem nonempty_iso_hypercube_three_of_bipartite_four {V : Type*} [Fintype V]
    {Γ : SimpleGraph V} [DecidableRel Γ.Adj] (hCardV : Fintype.card V = 8)
    (hReg : Γ.IsRegularOfDegree 3) (A : Finset V) (hCardA : A.card = 4)
    (hNoA : ∀ x ∈ A, ∀ y ∈ A, ¬ Γ.Adj x y)
    (hNoCompl : ∀ x ∉ A, ∀ y ∉ A, ¬ Γ.Adj x y) :
    Nonempty (Γ ≃g hypercubeGraph 3) := by
  classical
  let B : Finset V := Aᶜ
  have hCardB : B.card = 4 := by rw [Finset.card_compl, hCardV, hCardA]
  have hSubB (a : A) : Γ.neighborFinset a.1 ⊆ B := fun y hy ↦
    Finset.mem_compl.mpr fun hyA ↦ hNoA a.1 a.2 y hyA ((Γ.mem_neighborFinset a.1 y).mp hy)
  have hSubA (b : B) : Γ.neighborFinset b.1 ⊆ A := fun x hx ↦ by
    by_contra hxA
    exact hNoCompl b.1 (Finset.mem_compl.mp b.2) x hxA ((Γ.mem_neighborFinset b.1 x).mp hx)
  have hUniqueB (a : A) : ∃ b : B, ∀ b' : B, ¬ Γ.Adj a.1 b'.1 ↔ b' = b := by
    have hcard1 : (B \ Γ.neighborFinset a.1).card = 1 := by
      rw [Finset.card_sdiff_of_subset (hSubB a), hCardB, card_neighborFinset_eq_degree, hReg a.1]
    obtain ⟨b₀, hb₀⟩ := Finset.card_eq_one.mp hcard1
    have hb₀_mem : b₀ ∈ B \ Γ.neighborFinset a.1 := hb₀ ▸ Finset.mem_singleton_self b₀
    refine ⟨⟨b₀, (Finset.mem_sdiff.mp hb₀_mem).1⟩, fun b' ↦ ?_⟩
    have hiff : b'.1 ∈ B \ Γ.neighborFinset a.1 ↔ b'.1 = b₀ := by rw [hb₀, Finset.mem_singleton]
    rw [Finset.mem_sdiff, Γ.mem_neighborFinset] at hiff
    exact ⟨fun hn ↦ Subtype.ext (hiff.mp ⟨b'.2, hn⟩),
      fun heq ↦ (hiff.mpr (congrArg Subtype.val heq)).2⟩
  have hUniqueA (b : B) : ∃ a : A, ∀ a' : A, ¬ Γ.Adj a'.1 b.1 ↔ a' = a := by
    have hcard1 : (A \ Γ.neighborFinset b.1).card = 1 := by
      rw [Finset.card_sdiff_of_subset (hSubA b), hCardA, card_neighborFinset_eq_degree, hReg b.1]
    obtain ⟨a₀, ha₀⟩ := Finset.card_eq_one.mp hcard1
    have ha₀_mem : a₀ ∈ A \ Γ.neighborFinset b.1 := ha₀ ▸ Finset.mem_singleton_self a₀
    refine ⟨⟨a₀, (Finset.mem_sdiff.mp ha₀_mem).1⟩, fun a' ↦ ?_⟩
    have hiff : a'.1 ∈ A \ Γ.neighborFinset b.1 ↔ a'.1 = a₀ := by rw [ha₀, Finset.mem_singleton]
    rw [Finset.mem_sdiff, Γ.mem_neighborFinset, adj_comm] at hiff
    exact ⟨fun hn ↦ Subtype.ext (hiff.mp ⟨a'.2, hn⟩),
      fun heq ↦ (hiff.mpr (congrArg Subtype.val heq)).2⟩
  let oppFun : A → B := fun a ↦ Classical.choose (hUniqueB a)
  have hopp_spec (a : A) (b' : B) : ¬ Γ.Adj a.1 b'.1 ↔ b' = oppFun a :=
    Classical.choose_spec (hUniqueB a) b'
  let oppInv : B → A := fun b ↦ Classical.choose (hUniqueA b)
  have hoppInv_spec (b : B) (a' : A) : ¬ Γ.Adj a'.1 b.1 ↔ a' = oppInv b :=
    Classical.choose_spec (hUniqueA b) a'
  let oppEquiv : A ≃ B :=
    { toFun := oppFun
      invFun := oppInv
      left_inv := fun a ↦ ((hoppInv_spec (oppFun a) a).mp ((hopp_spec a (oppFun a)).mpr rfl)).symm
      right_inv := fun b ↦
        ((hopp_spec (oppInv b) b).mp ((hoppInv_spec b (oppInv b)).mpr rfl)).symm }
  have hadj_AB (a : A) (b : B) : Γ.Adj a.1 b.1 ↔ b ≠ oppEquiv a :=
    (not_iff_comm.mp (hopp_spec a b)).symm
  let E₀ := {x : Fin 3 → Bool // boolParity3 x = false}
  let eA : E₀ ≃ A :=
    Fintype.equivOfCardEq (by rw [card_boolParity3_false, Fintype.card_coe, hCardA])
  have hneg_false {x : Fin 3 → Bool} (hx : ¬ boolParity3 x = false) :
      boolParity3 (boolNeg3 x) = false := by
    rw [boolParity3_neg]; cases hp : boolParity3 x <;> [exact absurd hp hx; rfl]
  let φ : (Fin 3 → Bool) → V := fun x ↦
    if h : boolParity3 x = false then (eA ⟨x, h⟩).1
    else (oppEquiv (eA ⟨boolNeg3 x, hneg_false h⟩)).1
  let ψ : V → (Fin 3 → Bool) := fun v ↦
    if h : v ∈ A then (eA.symm ⟨v, h⟩).1
    else boolNeg3 (eA.symm (oppEquiv.symm ⟨v, Finset.mem_compl.mpr h⟩)).1
  have hleft : Function.LeftInverse ψ φ := fun x ↦ by
    by_cases hx : boolParity3 x = false
    · have hφ : φ x = (eA ⟨x, hx⟩).1 := dite_eq_left_of_eq_true (eq_true hx)
      have hmem : φ x ∈ A := hφ ▸ (eA ⟨x, hx⟩).2
      have hψ : ψ (φ x) = (eA.symm ⟨φ x, hmem⟩).1 := dite_eq_left_of_eq_true (eq_true hmem)
      have hsub : (⟨φ x, hmem⟩ : A) = eA ⟨x, hx⟩ := Subtype.ext hφ
      rw [hψ, hsub, Equiv.symm_apply_apply]
    · have hφ : φ x = (oppEquiv (eA ⟨boolNeg3 x, hneg_false hx⟩)).1 :=
        dite_eq_right_of_eq_false (eq_false hx)
      have hnotA : φ x ∉ A := hφ ▸ Finset.mem_compl.mp (oppEquiv _).2
      have hψ : ψ (φ x) =
          boolNeg3 (eA.symm (oppEquiv.symm ⟨φ x, Finset.mem_compl.mpr hnotA⟩)).1 :=
        dite_eq_right_of_eq_false (eq_false hnotA)
      have hsub : (⟨φ x, Finset.mem_compl.mpr hnotA⟩ : B) =
          oppEquiv (eA ⟨boolNeg3 x, hneg_false hx⟩) := Subtype.ext hφ
      rw [hψ, hsub, Equiv.symm_apply_apply, Equiv.symm_apply_apply, boolNeg3_involutive]
  have hright : Function.RightInverse ψ φ := fun v ↦ by
    by_cases hv : v ∈ A
    · have hψ : ψ v = (eA.symm ⟨v, hv⟩).1 := dite_eq_left_of_eq_true (eq_true hv)
      have hp : boolParity3 (ψ v) = false := hψ ▸ (eA.symm ⟨v, hv⟩).2
      have hφ : φ (ψ v) = (eA ⟨ψ v, hp⟩).1 := dite_eq_left_of_eq_true (eq_true hp)
      have hsub : (⟨ψ v, hp⟩ : E₀) = eA.symm ⟨v, hv⟩ := Subtype.ext hψ
      rw [hφ, hsub, Equiv.apply_symm_apply]
    · let x₀ : E₀ := eA.symm (oppEquiv.symm ⟨v, Finset.mem_compl.mpr hv⟩)
      have hψ : ψ v = boolNeg3 x₀.1 := dite_eq_right_of_eq_false (eq_false hv)
      have hp : ¬ boolParity3 (ψ v) = false := by rw [hψ, boolParity3_neg, x₀.2]; decide
      have hφ : φ (ψ v) = (oppEquiv (eA ⟨boolNeg3 (ψ v), hneg_false hp⟩)).1 :=
        dite_eq_right_of_eq_false (eq_false hp)
      have hsub : (⟨boolNeg3 (ψ v), hneg_false hp⟩ : E₀) = x₀ := by
        apply Subtype.ext
        dsimp only
        rw [hψ, boolNeg3_involutive]
      calc φ (ψ v) = (oppEquiv (eA ⟨boolNeg3 (ψ v), hneg_false hp⟩)).1 := hφ
        _ = (oppEquiv (eA x₀)).1 := congrArg (fun z ↦ (oppEquiv (eA z)).1) hsub
        _ = v := by simp [x₀]
  refine ⟨SimpleGraph.Iso.symm ⟨⟨φ, ψ, hleft, hright⟩, ?_⟩⟩
  intro x y
  change Γ.Adj (φ x) (φ y) ↔ (hypercubeGraph 3).Adj x y
  by_cases hx : boolParity3 x = false <;> by_cases hy : boolParity3 y = false
  · have hφx : φ x = (eA ⟨x, hx⟩).1 := dite_eq_left_of_eq_true (eq_true hx)
    have hφy : φ y = (eA ⟨y, hy⟩).1 := dite_eq_left_of_eq_true (eq_true hy)
    rw [hφx, hφy]
    exact iff_of_false (hNoA _ (eA ⟨x, hx⟩).2 _ (eA ⟨y, hy⟩).2)
      (hypercube3_not_adj_same_parity x y (hx.trans hy.symm))
  · have hy_true : boolParity3 y = true := Bool.eq_true_of_not_eq_false hy
    have hφx : φ x = (eA ⟨x, hx⟩).1 := dite_eq_left_of_eq_true (eq_true hx)
    have hφy : φ y = (oppEquiv (eA ⟨boolNeg3 y, hneg_false hy⟩)).1 :=
      dite_eq_right_of_eq_false (eq_false hy)
    rw [hφx, hφy, hadj_AB, hypercube3_adj_false_true x y hx hy_true, oppEquiv.injective.ne_iff,
      eA.injective.ne_iff, ne_eq]
    constructor
    · intro h heq; apply h; apply Subtype.ext; exact heq
    · intro h heq; apply h; exact congrArg Subtype.val heq
  · have hx_true : boolParity3 x = true := Bool.eq_true_of_not_eq_false hx
    have hφx : φ x = (oppEquiv (eA ⟨boolNeg3 x, hneg_false hx⟩)).1 :=
      dite_eq_right_of_eq_false (eq_false hx)
    have hφy : φ y = (eA ⟨y, hy⟩).1 := dite_eq_left_of_eq_true (eq_true hy)
    rw [hφx, hφy, adj_comm, hadj_AB, adj_comm (hypercubeGraph 3),
      hypercube3_adj_false_true y x hy hx_true, oppEquiv.injective.ne_iff,
      eA.injective.ne_iff, ne_eq]
    constructor
    · intro h heq; apply h; apply Subtype.ext; exact heq
    · intro h heq; apply h; exact congrArg Subtype.val heq
  · have hx_true : boolParity3 x = true := Bool.eq_true_of_not_eq_false hx
    have hy_true : boolParity3 y = true := Bool.eq_true_of_not_eq_false hy
    have hφx : φ x = (oppEquiv (eA ⟨boolNeg3 x, hneg_false hx⟩)).1 :=
      dite_eq_right_of_eq_false (eq_false hx)
    have hφy : φ y = (oppEquiv (eA ⟨boolNeg3 y, hneg_false hy⟩)).1 :=
      dite_eq_right_of_eq_false (eq_false hy)
    rw [hφx, hφy]
    exact iff_of_false
      (hNoCompl _ (Finset.mem_compl.mp (oppEquiv _).2) _ (Finset.mem_compl.mp (oppEquiv _).2))
      (hypercube3_not_adj_same_parity x y (hx_true.trans hy_true.symm))

/-- Three-subset cover lemma on `3`-element sets `S` respecting a paired pair `p ∈ S ↔ q ∈ S`:
if `P₁` and `P₂` vanish on `{p, q}` while every remaining element satisfies `(P₁ z = false ∨
P₂ z = false) ∧ P₃ z = false`, then at least one of `P₁, P₂, P₃` vanishes identically on `S`. -/
theorem exists_bool_part_disjoint_of_card_three {G : Type*}
    (S : Finset G) (hcard : S.card = 3) {p q : G} (hpq : p ≠ q) (hpair : p ∈ S ↔ q ∈ S)
    (P₁ P₂ P₃ : G → Bool)
    (hp₁ : P₁ p = false ∧ P₁ q = false) (hp₂ : P₂ p = false ∧ P₂ q = false)
    (hrest : ∀ z ∈ S, z ≠ p → z ≠ q → (P₁ z = false ∨ P₂ z = false) ∧ P₃ z = false) :
    (∀ s ∈ S, P₁ s = false) ∨ (∀ s ∈ S, P₂ s = false) ∨ (∀ s ∈ S, P₃ s = false) := by
  classical
  by_cases hp : p ∈ S
  · have hq_er : q ∈ S.erase p := Finset.mem_erase.mpr ⟨hpq.symm, hpair.mp hp⟩
    have hc1 : (S.erase p).card + 1 = S.card := Finset.card_erase_add_one hp
    have hc2 : ((S.erase p).erase q).card + 1 = (S.erase p).card := Finset.card_erase_add_one hq_er
    obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp (by omega : ((S.erase p).erase q).card = 1)
    have hz_er : z ∈ (S.erase p).erase q := hz_eq ▸ Finset.mem_singleton_self z
    have hz_ne_q : z ≠ q := (Finset.mem_erase.mp hz_er).1
    have hz_ne_p : z ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hz_er).2).1
    have hz_S : z ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hz_er).2).2
    have hS_sub (s : G) (hs : s ∈ S) : s = p ∨ s = q ∨ s = z := by
      by_cases hsp : s = p; · exact Or.inl hsp
      by_cases hsq : s = q; · exact Or.inr (Or.inl hsq)
      have hs_er : s ∈ (S.erase p).erase q :=
        Finset.mem_erase.mpr ⟨hsq, Finset.mem_erase.mpr ⟨hsp, hs⟩⟩
      rw [hz_eq, Finset.mem_singleton] at hs_er
      exact Or.inr (Or.inr hs_er)
    rcases (hrest z hz_S hz_ne_p hz_ne_q).1 with hz1 | hz2
    · refine Or.inl fun s hs ↦ ?_
      rcases hS_sub s hs with rfl | rfl | rfl <;> simp [hp₁.1, hp₁.2, hz1]
    · refine Or.inr (Or.inl fun s hs ↦ ?_)
      rcases hS_sub s hs with rfl | rfl | rfl <;> simp [hp₂.1, hp₂.2, hz2]
  · have hq : q ∉ S := fun hqS ↦ hp (hpair.mpr hqS)
    exact Or.inr (Or.inr fun s hs ↦
      (hrest s hs (fun h ↦ hp (h ▸ hs)) (fun h ↦ hq (h ▸ hs))).2)

end HypercubeRigidity

end Papers.arxiv_2310_19370

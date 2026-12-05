module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Legat, Julien M. Hendrickx,
   "Combinatorial Characterization for Global Identifiability of Separable Networks with Partial
   Excitation and Measurement", arXiv:2309.14892 (v1), https://arxiv.org/abs/2309.14892v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_14892.Network

/-!
# Decoupled Identifiability and the Decoupled Network

This module formalizes decoupled identifiability, the bilinear decoupled sensitivity matrix, the
`2n`-node decoupled network construction on `V ⊕ V`, and the block upper-triangular closed-loop
transfer formulas under standard Lean axioms.

## Main declarations

* `DynamicalNetwork.IsDecoupledIdentifiableAt`: decoupled identifiability at `(G, G')`.
* `DynamicalNetwork.IsGenericallyDecoupledIdentifiable`: generic decoupled identifiability on
  `stableParamSet ×ˢ stableParamSet`.
* `DynamicalNetwork.decoupledSensitivityMatrix`: bilinear sensitivity matrix
  `(Bᵀ T(G')ᵀ ⊗ C T(G)) I_{G^∘}` and its rank characterization.
* `DynamicalNetwork.decoupledNetwork`, `decoupledMatrix`: the `2n`-node decoupled network on
  `V ⊕ V` and its block upper-triangular network matrix `[[G, G_unk], [0, G']]`.

## Source correspondence

From `arXiv:2309.14892v1`:

* Section II (`2-identif.tex`), decoupled identifiability (`eq:CTDeltaT'B_bili`):
  `DynamicalNetwork.IsDecoupledIdentifiableAt`,
  `DynamicalNetwork.IsGenericallyDecoupledIdentifiable`,
  `DynamicalNetwork.decoupledSensitivityMatrix`,
  `DynamicalNetwork.isDecoupledIdentifiableAt_iff_rank_eq`.
* Section II (`2-identif.tex`), decoupled network construction:
  `DynamicalNetwork.decoupledNetwork`, `decoupledMatrix`,
  `DynamicalNetwork.isSupported_decoupledMatrix`,
  `DynamicalNetwork.isStableMatrix_decoupledMatrix_iff`,
  `DynamicalNetwork.closedLoopMatrix_decoupledMatrix`,
  `DynamicalNetwork.globalTransferMatrix_decoupledNetwork_apply`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix MeasureTheory
open scoped Kronecker

namespace Papers.arxiv_2309_14892

namespace DynamicalNetwork

section Decoupled

variable {V : Type*} [Fintype V] [DecidableEq V] (net : DynamicalNetwork V)

/-- A network `net` is decoupled-identifiable at `(G, G')` if
`C T(G) Δ T(G') B = 0 → Δ = 0` for all unknown-supported matrices `Δ`. -/
def IsDecoupledIdentifiableAt (G G' : Matrix V V ℂ) : Prop :=
  ∀ Δ, net.IsUnknownSupported Δ →
    net.measurementMatrix * closedLoopMatrix G * Δ * closedLoopMatrix G' *
      net.excitationMatrix = 0 → Δ = 0

theorem isDecoupledIdentifiableAt_def (G G' : Matrix V V ℂ) :
    net.IsDecoupledIdentifiableAt G G' ↔
      ∀ Δ, net.IsUnknownSupported Δ →
        net.measurementMatrix * closedLoopMatrix G * Δ * closedLoopMatrix G' *
          net.excitationMatrix = 0 → Δ = 0 := Iff.rfl

/-- A network `net` is generically decoupled-identifiable if it is decoupled-identifiable at
almost all pairs `(G, G')` of stable parameter matrices. -/
def IsGenericallyDecoupledIdentifiable : Prop :=
  ∀ᵐ pq ∂(volume.restrict (net.stableParamSet ×ˢ net.stableParamSet)),
    net.IsDecoupledIdentifiableAt (net.matrixOfParam pq.1) (net.matrixOfParam pq.2)

theorem isGenericallyDecoupledIdentifiable_def :
    net.IsGenericallyDecoupledIdentifiable ↔
      ∀ᵐ pq ∂(volume.restrict (net.stableParamSet ×ˢ net.stableParamSet)),
        net.IsDecoupledIdentifiableAt (net.matrixOfParam pq.1) (net.matrixOfParam pq.2) :=
  Iff.rfl

/-- The decoupled sensitivity matrix `(Bᵀ T(G')ᵀ ⊗ C T(G)) I_{G^∘}`. -/
noncomputable def decoupledSensitivityMatrix (G G' : Matrix V V ℂ) :
    Matrix (net.excitedNodes × net.measuredNodes) net.unknownEdges ℂ :=
  ((net.excitationMatrixᵀ * (closedLoopMatrix G')ᵀ) ⊗ₖ
    (net.measurementMatrix * closedLoopMatrix G)) * net.unknownSelectionMatrix

theorem decoupledSensitivityMatrix_def (G G' : Matrix V V ℂ) :
    net.decoupledSensitivityMatrix G G' =
      ((net.excitationMatrixᵀ * (closedLoopMatrix G')ᵀ) ⊗ₖ
        (net.measurementMatrix * closedLoopMatrix G)) * net.unknownSelectionMatrix := rfl

@[simp]
theorem decoupledSensitivityMatrix_self (G : Matrix V V ℂ) :
    net.decoupledSensitivityMatrix G G = net.sensitivityMatrix G := rfl

@[simp, grind =]
theorem decoupledSensitivityMatrix_apply (G G' : Matrix V V ℂ)
    (b : net.excitedNodes) (c : net.measuredNodes) (α : net.unknownEdges) :
    net.decoupledSensitivityMatrix G G' (b, c) α =
      closedLoopMatrix G' α.1.1 b.1 * closedLoopMatrix G c.1 α.1.2 := by
  simp only [decoupledSensitivityMatrix_def, Matrix.mul_apply, unknownSelectionMatrix_apply]
  rw [Finset.sum_eq_single α.1]
  · simp only [kroneckerMap_apply, Matrix.mul_apply, Matrix.transpose_apply,
      excitationMatrix_apply, measurementMatrix_apply, ite_mul, one_mul, zero_mul,
      mul_one, ↓reduceIte]
    have h1 : (∑ v : V, if v = b.1 then closedLoopMatrix G' α.1.1 v else 0) =
        closedLoopMatrix G' α.1.1 b.1 := by simp
    have h2 : (∑ v : V, if v = c.1 then closedLoopMatrix G v α.1.2 else 0) =
        closedLoopMatrix G c.1 α.1.2 := by simp
    rw [h1, h2]
  · intro e _ he; simp [he]
  · simp

theorem decoupledSensitivityMatrix_mulVec (G G' : Matrix V V ℂ) (x : net.unknownEdges → ℂ) :
    net.decoupledSensitivityMatrix G G' *ᵥ x =
      Matrix.vec (net.measurementMatrix * closedLoopMatrix G * net.unknownEmbed x *
        closedLoopMatrix G' * net.excitationMatrix) := by
  rw [decoupledSensitivityMatrix_def, ← Matrix.mulVec_mulVec, ← net.vec_unknownEmbed x,
    Matrix.kronecker_mulVec_vec]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

theorem isDecoupledIdentifiableAt_iff_rank_eq (G G' : Matrix V V ℂ) :
    net.IsDecoupledIdentifiableAt G G' ↔
      (net.decoupledSensitivityMatrix G G').rank = net.numUnknown := by
  have hrank_inj : (net.decoupledSensitivityMatrix G G').rank = net.numUnknown ↔
      Function.Injective (net.decoupledSensitivityMatrix G G').mulVecLin := by
    have hbal := (net.decoupledSensitivityMatrix G G').mulVecLin.finrank_range_add_finrank_ker
    rw [← Matrix.rank, Module.finrank_fintype_fun_eq_card, Fintype.card_coe,
      ← numUnknown_def] at hbal
    rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
    omega
  rw [hrank_inj, injective_iff_map_eq_zero, isDecoupledIdentifiableAt_def]
  constructor
  · intro hdec x hx
    have hmul : net.measurementMatrix * closedLoopMatrix G * net.unknownEmbed x *
        closedLoopMatrix G' * net.excitationMatrix = 0 := by
      rw [← Matrix.vec_eq_zero_iff, ← net.decoupledSensitivityMatrix_mulVec]
      exact hx
    have hemb := hdec (net.unknownEmbed x) (net.isUnknownSupported_unknownEmbed x) hmul
    exact net.unknownEmbed_injective (hemb.trans (map_zero net.unknownEmbed).symm)
  · intro hinj Δ hΔ hmul
    have hx0 : net.decoupledSensitivityMatrix G G' *ᵥ net.unknownExtract Δ = 0 := by
      change (net.decoupledSensitivityMatrix G G').mulVecLin (net.unknownExtract Δ) = 0
      rw [Matrix.coe_mulVecLin, net.decoupledSensitivityMatrix_mulVec,
        net.unknownEmbed_unknownExtract hΔ, hmul, Matrix.vec_zero]
    have hx := hinj (net.unknownExtract Δ) hx0
    rw [← net.unknownEmbed_unknownExtract hΔ, hx, map_zero]

theorem isDecoupledIdentifiableAt_self_iff (G : Matrix V V ℂ) :
    net.IsDecoupledIdentifiableAt G G ↔ (net.sensitivityMatrix G).rank = net.numUnknown := by
  simpa using net.isDecoupledIdentifiableAt_iff_rank_eq G G

/-- The `2n`-node decoupled network on `V ⊕ V`. -/
def decoupledNetwork : DynamicalNetwork (V ⊕ V) where
  knownEdges :=
    net.allEdges.map ⟨fun e ↦ (Sum.inl e.1, Sum.inl e.2), by
      rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
      simp only [Prod.mk.injEq, Sum.inl.injEq] at h
      exact Prod.ext h.1 h.2⟩ ∪
    net.allEdges.map ⟨fun e ↦ (Sum.inr e.1, Sum.inr e.2), by
      rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
      simp only [Prod.mk.injEq, Sum.inr.injEq] at h
      exact Prod.ext h.1 h.2⟩
  unknownEdges :=
    net.unknownEdges.map ⟨fun e ↦ (Sum.inr e.1, Sum.inl e.2), by
      rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
      simp only [Prod.mk.injEq, Sum.inr.injEq, Sum.inl.injEq] at h
      exact Prod.ext h.1 h.2⟩
  disjoint_edges := by
    rw [Finset.disjoint_left]
    intro e hek heu
    simp only [Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk] at hek heu
    rcases heu with ⟨⟨j, i⟩, _, rfl⟩
    rcases hek with ⟨⟨a, b⟩, _, h⟩ | ⟨⟨a, b⟩, _, h⟩ <;> simp at h
  excitedNodes := net.excitedNodes.image Sum.inr
  measuredNodes := net.measuredNodes.image Sum.inl

/-- The block upper-triangular network matrix `[[G, G_unk], [0, G']]` on `V ⊕ V`. -/
def decoupledMatrix (G G' G_unk : Matrix V V ℂ) : Matrix (V ⊕ V) (V ⊕ V) ℂ :=
  Matrix.fromBlocks G G_unk 0 G'

omit [Fintype V] [DecidableEq V] in
theorem decoupledMatrix_def (G G' G_unk : Matrix V V ℂ) :
    decoupledMatrix G G' G_unk = Matrix.fromBlocks G G_unk 0 G' := rfl

@[simp]
theorem numUnknown_decoupledNetwork : net.decoupledNetwork.numUnknown = net.numUnknown := by
  rw [numUnknown_def, numUnknown_def, decoupledNetwork]
  simp [Finset.card_map]

@[simp]
theorem numExcited_decoupledNetwork : net.decoupledNetwork.numExcited = net.numExcited := by
  rw [numExcited_def, numExcited_def, decoupledNetwork]
  simp [Finset.card_image_of_injective _ Sum.inr_injective]

@[simp]
theorem numMeasured_decoupledNetwork : net.decoupledNetwork.numMeasured = net.numMeasured := by
  rw [numMeasured_def, numMeasured_def, decoupledNetwork]
  simp [Finset.card_image_of_injective _ Sum.inl_injective]

theorem isSupported_decoupledMatrix {G G' G_unk : Matrix V V ℂ}
    (hG : net.IsSupported G) (hG' : net.IsSupported G') (hunk : net.IsUnknownSupported G_unk) :
    net.decoupledNetwork.IsSupported (decoupledMatrix G G' G_unk) := by
  rintro (i | i) (j | j) hij
  · apply hG i j
    intro he
    apply hij
    rw [decoupledNetwork, allEdges_def]
    simp only [Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk]
    exact Or.inl (Or.inl ⟨(j, i), he, rfl⟩)
  · apply hunk i j
    intro he
    apply hij
    rw [decoupledNetwork, allEdges_def]
    simp only [Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk]
    exact Or.inr ⟨(j, i), he, rfl⟩
  · simp [decoupledMatrix]
  · apply hG' i j
    intro he
    apply hij
    rw [decoupledNetwork, allEdges_def]
    simp only [Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk]
    exact Or.inl (Or.inr ⟨(j, i), he, rfl⟩)

theorem isStableMatrix_decoupledMatrix_iff (G G' G_unk : Matrix V V ℂ) :
    IsStableMatrix (decoupledMatrix G G' G_unk) ↔ IsStableMatrix G ∧ IsStableMatrix G' :=
  isStableMatrix_fromBlocks_iff G G_unk G'

theorem closedLoopMatrix_decoupledMatrix {G G' G_unk : Matrix V V ℂ}
    (hG : IsUnit (1 - G)) (hG' : IsUnit (1 - G')) :
    closedLoopMatrix (decoupledMatrix G G' G_unk) =
      Matrix.fromBlocks (closedLoopMatrix G)
        (closedLoopMatrix G * G_unk * closedLoopMatrix G') 0 (closedLoopMatrix G') :=
  closedLoopMatrix_fromBlocks_zero₂₁ hG hG'

theorem globalTransferMatrix_decoupledNetwork_apply {G G' G_unk : Matrix V V ℂ}
    (hG : IsUnit (1 - G)) (hG' : IsUnit (1 - G'))
    (c : net.measuredNodes) (b : net.excitedNodes) :
    net.decoupledNetwork.globalTransferMatrix (decoupledMatrix G G' G_unk)
        ⟨Sum.inl c.1, Finset.mem_image_of_mem Sum.inl c.2⟩
        ⟨Sum.inr b.1, Finset.mem_image_of_mem Sum.inr b.2⟩ =
      (net.measurementMatrix * closedLoopMatrix G * G_unk * closedLoopMatrix G' *
        net.excitationMatrix) c b := by
  simp only [globalTransferMatrix_def, Matrix.mul_apply, measurementMatrix_apply,
    excitationMatrix_apply, closedLoopMatrix_decoupledMatrix hG hG']
  have hL : (∑ x : V ⊕ V,
      (∑ x₁ : V ⊕ V, (if x₁ = Sum.inl c.1 then (1 : ℂ) else 0) *
        Matrix.fromBlocks (closedLoopMatrix G) (closedLoopMatrix G * G_unk * closedLoopMatrix G')
          0 (closedLoopMatrix G') x₁ x) *
      (if x = Sum.inr b.1 then 1 else 0)) =
      (closedLoopMatrix G * G_unk * closedLoopMatrix G') c.1 b.1 := by
    simp only [mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single (Sum.inr b.1)]
    · simp only [↓reduceIte]
      rw [Finset.sum_eq_single (Sum.inl c.1)]
      · simp
      · intro x _ hx; simp [hx]
      · simp
    · intro x _ hx; simp [hx]
    · simp
  have hR : (∑ x : V,
      (∑ x₁ : V,
        (∑ x₂ : V,
          (∑ x₃ : V, (if x₃ = c.1 then (1 : ℂ) else 0) * closedLoopMatrix G x₃ x₂) *
          G_unk x₂ x₁) *
        closedLoopMatrix G' x₁ x) *
      (if x = b.1 then 1 else 0)) =
      (closedLoopMatrix G * G_unk * closedLoopMatrix G') c.1 b.1 := by
    simp [Matrix.mul_apply]
  rw [hL, hR]

end Decoupled

end DynamicalNetwork

end Papers.arxiv_2309_14892

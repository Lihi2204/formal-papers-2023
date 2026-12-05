module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyung-Su Kim, Hosho Katsura, "Exact
   hole-induced $SU(N)$ flavor-singlets in certain $U=\infty$ $SU(N)$ Hubbard models",
   arXiv:2307.09500 (v1), https://arxiv.org/abs/2307.09500v1, DOI:
   https://doi.org/10.1103/PhysRevResearch.6.013307. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.MetzlerSpectral
public import Papers.arxiv_2307_09500.SubgraphTree.GroundState
public import Papers.arxiv_2307_09500.TJModel.Symmetry

/-!
# Reduced Hubbard Plus Intra-Block Singlet Hopping on a Subgraph Tree

This module formalizes the `SU(N)^{N_SG}`-invariant part `hubbardOp G params +
totalSingletHoppingOp G K` of the `SU(N)` `t`-`J` Hamiltonian on a subgraph tree `T` when each
nonzero three-site singlet hopping amplitude `K i j k` acts within a single subgraph block
(Section IV, Proof of Corollary 2, lines 396–412 of Kim and Katsura, `arXiv:2307.09500v1`):

1. **Subgraph tree block geometry**: proves `SubgraphTree.existsUnique_block_of_ne`,
   `SubgraphTree.notMem_nMer_of_mem_block_of_ne`, and `SubgraphTree.nMer_eq_of_mem_block_of_ne`.
2. **Invariance and Metzler/block-irreducible spectral ground state on `TreeBalancedSubspace`**:
   proves that intra-block `singletHoppingOp K i j k` preserves `TreeBalancedSubspace T` and
   `SectorSubspace T κ`, gives nonpositive off-diagonal entries bounded above by
   `hubbardTreeMatrix`, preserves `S_N^{N_SG}` symmetry under `actTreePerm`, and commutes with
   `treeFlavorRaiseLower` on `SingleHoleSubspace`.
3. **Full `SingleHoleSubspace` reduced ground-state theorem**: proves
   `reducedTree_ground_state_fsc`.

## Main declarations

* `SubgraphTree.existsUnique_block_of_ne`, `SubgraphTree.notMem_nMer_of_mem_block_of_ne`,
  `SubgraphTree.nMer_eq_of_mem_block_of_ne`: tree-incidence disjointness helpers.
* `reducedTreeOp`, `reducedTreeOp_def`, `reducedTreeMatrix`: reduced operator and matrix.
* `treeFlavorRaiseLower_comm_singletHoppingOp_singleHole`: block-local `SU(N)` commutation.
* `reducedTree_ground_state_fsc`: unique strictly positive FSC ground state of
  `hubbardOp G params + totalSingletHoppingOp G K` across `SingleHoleSubspace`.

## Source correspondence

* `main.tex` (`arXiv:2307.09500v1`), Section
  (Corollary 2 and proof, lines 369–412).

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2307_09500

section BlockGeometry

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {N : ℕ}

/-- Distinct vertices `u ≠ v` belong to at most one common subgraph block of `T`. -/
theorem SubgraphTree.existsUnique_block_of_ne (T : SubgraphTree G N) {u v : V} (huv : u ≠ v)
    {s₁ s₂ : Fin T.numSubgraphs} (hu₁ : u ∈ T.block s₁) (hv₁ : v ∈ T.block s₁)
    (hu₂ : u ∈ T.block s₂) (hv₂ : v ∈ T.block s₂) : s₁ = s₂ := by
  let p₁ : (incidenceGraph T.block).Walk (Sum.inr u) (Sum.inr v) :=
    SimpleGraph.Walk.cons ((incidenceGraph_adj_inr_inl T.block u s₁).mpr hu₁)
      (SimpleGraph.Walk.cons ((incidenceGraph_adj_inl_inr T.block s₁ v).mpr hv₁)
        SimpleGraph.Walk.nil)
  let p₂ : (incidenceGraph T.block).Walk (Sum.inr u) (Sum.inr v) :=
    SimpleGraph.Walk.cons ((incidenceGraph_adj_inr_inl T.block u s₂).mpr hu₂)
      (SimpleGraph.Walk.cons ((incidenceGraph_adj_inl_inr T.block s₂ v).mpr hv₂)
        SimpleGraph.Walk.nil)
  have hp₁ : p₁.IsPath := by simp [p₁, SimpleGraph.Walk.cons_isPath_iff, huv]
  have hp₂ : p₂.IsPath := by simp [p₂, SimpleGraph.Walk.cons_isPath_iff, huv]
  have heq := (T.incidence_isTree.existsUnique_path (Sum.inr u) (Sum.inr v)).unique hp₁ hp₂
  have h1 := congr_arg (fun p : (incidenceGraph T.block).Walk (Sum.inr u) (Sum.inr v) ↦
    p.getVert 1) heq
  simpa [p₁, p₂] using h1

/-- If `h, x ∈ T.block s` and `s' ≠ s`, then `x` cannot lie in `T.nMer h s'`. -/
theorem SubgraphTree.notMem_nMer_of_mem_block_of_ne (T : SubgraphTree G N) [DecidableEq V]
    {h x : V} {s s' : Fin T.numSubgraphs} (hss : s' ≠ s) (hh : h ∈ T.block s)
    (hx : x ∈ T.block s) : x ∉ T.nMer h s' := by
  intro hx_nmer
  obtain ⟨hne_root, hx_s'⟩ := T.mem_nMer_iff.mp hx_nmer
  by_cases hxh : x = h
  · subst hxh; exact hne_root (T.rootSite_of_mem_block hx_s').symm
  · let p : (incidenceGraph T.block).Walk (Sum.inr h) (Sum.inl s') :=
      SimpleGraph.Walk.cons ((incidenceGraph_adj_inr_inl T.block h s).mpr hh)
        (SimpleGraph.Walk.cons ((incidenceGraph_adj_inl_inr T.block s x).mpr hx)
          (SimpleGraph.Walk.cons ((incidenceGraph_adj_inr_inl T.block x s').mpr hx_s')
            SimpleGraph.Walk.nil))
    have hp : p.IsPath := by
      simp [p, SimpleGraph.Walk.cons_isPath_iff, Ne.symm hxh, hss.symm]
    have hpen := T.penultimate_eq_rootSite hp
    simp only [p, SimpleGraph.Walk.penultimate_cons_cons,
      SimpleGraph.Walk.penultimate_cons_nil] at hpen
    exact hne_root (Sum.inr.inj hpen)

/-- If `u, v ∈ T.block s` and `s' ≠ s`, then `T.nMer u s' = T.nMer v s'`. -/
theorem SubgraphTree.nMer_eq_of_mem_block_of_ne (T : SubgraphTree G N) [DecidableEq V]
    {u v : V} {s s' : Fin T.numSubgraphs} (hss : s' ≠ s) (hu : u ∈ T.block s)
    (hv : v ∈ T.block s) : T.nMer u s' = T.nMer v s' := by
  simp only [SubgraphTree.nMer_def, T.rootSite_eq_of_mem_block_of_ne hu hv hss]

end BlockGeometry

section ReducedTreeOperators

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} {N : ℕ}

/-- Reduced `SU(N)^{N_SG}`-invariant Hamiltonian `hubbardOp G params + totalSingletHoppingOp G K`
acting on `FockSpace V N`. -/
@[expose] noncomputable def reducedTreeOp (G : SimpleGraph V) (params : HubbardParams G)
    (K : V → V → V → ℝ) : Module.End ℝ (FockSpace V N) :=
  hubbardOp G params + totalSingletHoppingOp G K

/-- Definitional expansion of `reducedTreeOp`. -/
theorem reducedTreeOp_def (G : SimpleGraph V) (params : HubbardParams G) (K : V → V → V → ℝ) :
    (reducedTreeOp G params K : Module.End ℝ (FockSpace V N)) =
      hubbardOp G params + totalSingletHoppingOp G K := rfl

private lemma fockInner_totalSingletHoppingOp_symm (G : SimpleGraph V) (K : V → V → V → ℝ)
    (hK_symm : ∀ i j k : V, K i j k = K k j i) (ψ φ : FockSpace V N) :
    fockInner (totalSingletHoppingOp G K ψ) φ =
      fockInner ψ (totalSingletHoppingOp G K φ) := by
  rw [totalSingletHoppingOp_def]
  simp_rw [LinearMap.sum_apply]
  rw [fockInner_sum_left, fockInner_sum_right]
  simp_rw [fockInner_sum_left, fockInner_sum_right]
  conv_lhs =>
    rw [Finset.sum_comm]
    arg 2; ext j
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun i _ ↦ ?_
  have hwalk : (G.Adj i j ∧ G.Adj j k ∧ i ≠ k) ↔ (G.Adj k j ∧ G.Adj j i ∧ k ≠ i) :=
    ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2.symm, h1.symm, h3.symm⟩,
     fun ⟨h1, h2, h3⟩ ↦ ⟨h2.symm, h1.symm, h3.symm⟩⟩
  by_cases hw : G.Adj i j ∧ G.Adj j k ∧ i ≠ k
  · have hw' : G.Adj k j ∧ G.Adj j i ∧ k ≠ i := hwalk.mp hw
    rw [ite_eq_left hw, ite_eq_left hw', hK_symm i j k]
    exact fockInner_singletHoppingOp (K k j i) (G.ne_of_adj hw.1) (G.ne_of_adj hw.2.1) ψ φ
  · have hw' : ¬ (G.Adj k j ∧ G.Adj j i ∧ k ≠ i) := fun h ↦ hw (hwalk.mpr h)
    simp [hw, hw']

/-- Self-adjointness of `reducedTreeOp G params K` under `fockInner` when `K` is reversal
symmetric. -/
theorem fockInner_reducedTreeOp_symm (G : SimpleGraph V) (params : HubbardParams G)
    (K : V → V → V → ℝ) (hK_symm : ∀ i j k : V, K i j k = K k j i) (ψ φ : FockSpace V N) :
    fockInner (reducedTreeOp G params K ψ) φ =
      fockInner ψ (reducedTreeOp G params K φ) := by
  rw [reducedTreeOp_def, LinearMap.add_apply, LinearMap.add_apply,
    fockInner_add_left, fockInner_add_right, fockInner_hubbardOp_symm,
    fockInner_totalSingletHoppingOp_symm G K hK_symm]

private lemma isTreeBlockBalanced_mul_of_block (T : SubgraphTree G N)
    (e : Fin (N * T.numSubgraphs + 1) ≃o V) (τ : TreePerm T e)
    {s₀ : Fin T.numSubgraphs} {i k : V} (hi_blk : i ∈ T.block s₀) (hk_blk : k ∈ T.block s₀)
    (hhole : e (τ.1.symm 0) = k) (π : Equiv.Perm (Fin (N * T.numSubgraphs + 1)))
    (hπ0 : π.symm (τ.1.symm 0) = e.symm i)
    (hπ_out : ∀ x, e x ∉ T.block s₀ → π.symm x = x)
    (hπ_in : ∀ x, e x ∈ T.block s₀ → e (π.symm x) ∈ T.block s₀) :
    IsTreeBlockBalanced T e (τ.1 * π) := by
  intro s c
  have h0 : (τ.1 * π).symm 0 = e.symm i := by
    rw [Equiv.Perm.mul_def, Equiv.symm_trans_apply, hπ0]
  have he0 : e ((τ.1 * π).symm 0) = i := by rw [h0, e.apply_symm_apply]
  have hp : (τ.1 * π).symm (treeParticleIdx s c) = π.symm (τ.1.symm (treeParticleIdx s c)) := rfl
  rw [he0, hp]
  set x := τ.1.symm (treeParticleIdx s c)
  have hx_nmer : e x ∈ T.nMer k s := by simpa [x, ← hhole] using τ.2 s c
  by_cases hs : s = s₀
  · subst hs
    have hx_blk : e x ∈ T.block s := T.mem_block_of_mem_nMer hx_nmer
    have hne_i : e (π.symm x) ≠ i := fun h ↦ by
      have hx0 : π.symm x = π.symm (τ.1.symm 0) :=
        (e.injective (h.trans (e.apply_symm_apply i).symm)).trans hπ0.symm
      exact treeParticleIdx_ne_zero s c (τ.1.symm.injective (π.symm.injective hx0))
    exact T.mem_nMer_iff.mpr ⟨by rw [T.rootSite_of_mem_block hi_blk]; exact hne_i, hπ_in x hx_blk⟩
  · have hx_out : e x ∉ T.block s₀ := fun hmem ↦
      T.notMem_nMer_of_mem_block_of_ne hs hk_blk hmem hx_nmer
    rw [hπ_out x hx_out, T.nMer_eq_of_mem_block_of_ne hs hi_blk hk_blk]
    exact hx_nmer

private lemma singletHoppingOp_signedPermState_treePerm (T : SubgraphTree G N)
    (e : Fin (N * T.numSubgraphs + 1) ≃o V) (K : ℝ) {s₀ : Fin T.numSubgraphs} {i j k : V}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hi_blk : i ∈ T.block s₀) (hj_blk : j ∈ T.block s₀) (hk_blk : k ∈ T.block s₀)
    (τ : TreePerm T e) (hk : e (τ.1.symm 0) = k) :
    ∃ σ₁ σ₂ : TreePerm T e,
      e (σ₁.1.symm 0) = i ∧ e (σ₂.1.symm 0) = i ∧ σ₁ ≠ σ₂ ∧
      singletHoppingOp K i j k (signedPermState e (treeFlavor N T.numSubgraphs) τ.1) =
        (-K / 2) • signedPermState e (treeFlavor N T.numSubgraphs) σ₁.1 +
          (-K / 2) • signedPermState e (treeFlavor N T.numSubgraphs) σ₂.1 := by
  let i₀ := e.symm i
  let j₀ := e.symm j
  let k₀ := e.symm k
  have hij0 : i₀ ≠ j₀ := fun h ↦ hij (e.symm.injective h)
  have hjk0 : j₀ ≠ k₀ := fun h ↦ hjk (e.symm.injective h)
  have hik0 : i₀ ≠ k₀ := fun h ↦ hik (e.symm.injective h)
  have hk0 : τ.1 k₀ = 0 :=
    ((Equiv.symm_apply_eq τ.1).mp (e.injective (by simpa [k₀] using hk))).symm
  have hi_nmer : i ∈ T.nMer (e (τ.1.symm 0)) s₀ := by
    rw [hk]; exact T.mem_nMer_iff.mpr ⟨by rw [T.rootSite_of_mem_block hk_blk]; exact hik, hi_blk⟩
  have hj_nmer : j ∈ T.nMer (e (τ.1.symm 0)) s₀ := by
    rw [hk]; exact T.mem_nMer_iff.mpr ⟨by rw [T.rootSite_of_mem_block hk_blk]; exact hjk, hj_blk⟩
  obtain ⟨a, ha⟩ := (blockEquivOfTreePerm T e τ s₀).surjective ⟨i, hi_nmer⟩
  obtain ⟨b, hb⟩ := (blockEquivOfTreePerm T e τ s₀).surjective ⟨j, hj_nmer⟩
  have hab : a ≠ b := fun h ↦ hij (by
    have ha' := congr_arg Subtype.val ha; have hb' := congr_arg Subtype.val hb
    dsimp only at ha' hb'; rw [← ha', ← hb', h])
  have hτi : τ.1 i₀ = (treeParticlePred s₀ a).succ := ((Equiv.symm_apply_eq τ.1).mp
    (e.injective (by
      have ha' := congr_arg Subtype.val ha; rw [blockEquivOfTreePerm_apply] at ha'
      dsimp only at ha'; exact ha'.trans (e.apply_symm_apply i).symm))).symm
  have hτj : τ.1 j₀ = (treeParticlePred s₀ b).succ := ((Equiv.symm_apply_eq τ.1).mp
    (e.injective (by
      have hb' := congr_arg Subtype.val hb; rw [blockEquivOfTreePerm_apply] at hb'
      dsimp only at hb'; exact hb'.trans (e.apply_symm_apply j).symm))).symm
  have hflav : treeFlavor N T.numSubgraphs (treeParticlePred s₀ a) ≠
      treeFlavor N T.numSubgraphs (treeParticlePred s₀ b) := by
    change treeFlavor N T.numSubgraphs ⟨(s₀ : ℕ) * N + (a : ℕ), _⟩ ≠
      treeFlavor N T.numSubgraphs ⟨(s₀ : ℕ) * N + (b : ℕ), _⟩
    rw [treeFlavor_treeParticleIdx_pred, treeFlavor_treeParticleIdx_pred]
    exact hab
  have hk_eq : τ.1.symm 0 = k₀ := (Equiv.symm_apply_eq _).mpr hk0.symm
  have hi_in : e i₀ ∈ T.block s₀ := by simpa [i₀] using hi_blk
  have hj_in : e j₀ ∈ T.block s₀ := by simpa [j₀] using hj_blk
  have hk_in : e k₀ ∈ T.block s₀ := by simpa [k₀] using hk_blk
  have hbal1 : IsTreeBlockBalanced T e (τ.1 * Equiv.swap i₀ k₀) :=
    isTreeBlockBalanced_mul_of_block T e τ hi_blk hk_blk hk (Equiv.swap i₀ k₀)
      (by simp [hk_eq]; rfl)
      (fun x hx ↦ Equiv.swap_apply_of_ne_of_ne (fun h ↦ hx (h ▸ hi_in)) (fun h ↦ hx (h ▸ hk_in)))
      (fun x hx ↦ by
        simp only [Equiv.symm_swap, Equiv.swap_apply_def]
        split_ifs <;> simp [i₀, k₀, hi_blk, hk_blk, hx])
  have hbal2 : IsTreeBlockBalanced T e (τ.1 * (Equiv.swap j₀ k₀ * Equiv.swap i₀ j₀)) :=
    isTreeBlockBalanced_mul_of_block T e τ hi_blk hk_blk hk (Equiv.swap j₀ k₀ * Equiv.swap i₀ j₀)
      (by rw [Equiv.Perm.mul_def, Equiv.symm_trans_apply, hk_eq]; simp; rfl)
      (fun x hx ↦ by
        have hxi : x ≠ i₀ := fun h ↦ hx (h ▸ hi_in)
        have hxj : x ≠ j₀ := fun h ↦ hx (h ▸ hj_in)
        have hxk : x ≠ k₀ := fun h ↦ hx (h ▸ hk_in)
        rw [Equiv.Perm.mul_def, Equiv.symm_trans_apply, Equiv.symm_swap, Equiv.symm_swap,
          Equiv.swap_apply_of_ne_of_ne hxj hxk, Equiv.swap_apply_of_ne_of_ne hxi hxj])
      (fun x hx ↦ by
        rw [Equiv.Perm.mul_def, Equiv.symm_trans_apply, Equiv.symm_swap, Equiv.symm_swap]
        simp only [Equiv.swap_apply_def]
        split_ifs <;> simp [i₀, j₀, k₀, hi_blk, hj_blk, hk_blk, hx])
  let σ₁ : TreePerm T e := ⟨τ.1 * Equiv.swap i₀ k₀, hbal1⟩
  let σ₂ : TreePerm T e := ⟨τ.1 * (Equiv.swap j₀ k₀ * Equiv.swap i₀ j₀), hbal2⟩
  have hσ10 : σ₁.1.symm 0 = i₀ := (Equiv.symm_apply_eq _).mpr (by simp [σ₁, hk0])
  have hσ20 : σ₂.1.symm 0 = i₀ := (Equiv.symm_apply_eq _).mpr (by
    simp [σ₂, Equiv.Perm.mul_apply, hk0])
  have hne12 : σ₁ ≠ σ₂ := fun h ↦ by
    have hev := Equiv.congr_fun (mul_left_cancel (congr_arg Subtype.val h)) j₀
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hij0.symm hjk0,
      Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hij0 hik0] at hev
    exact hij0 hev.symm
  refine ⟨σ₁, σ₂, by rw [hσ10, e.apply_symm_apply], by rw [hσ20, e.apply_symm_apply], hne12, ?_⟩
  have hact := singletHoppingOp_signedPermState e (treeFlavor N T.numSubgraphs) K hij0 hjk0 hik0
    τ.1 hk0 hτi hτj hflav
  rw [e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply] at hact
  simpa [σ₁, σ₂, mul_assoc] using hact

/-- Intra-block `totalSingletHoppingOp G K` leaves `TreeBalancedSubspace T` invariant. -/
theorem totalSingletHoppingOp_mem_treeBalancedSubspace (T : SubgraphTree G N)
    (e : Fin (N * T.numSubgraphs + 1) ≃o V) (K : V → V → V → ℝ)
    (hK_block : ∀ {i j k : V}, G.Adj i j → G.Adj j k → i ≠ k → K i j k ≠ 0 →
      ∃ s : Fin T.numSubgraphs, i ∈ T.block s ∧ j ∈ T.block s ∧ k ∈ T.block s)
    {ψ : FockSpace V N} (hψ : ψ ∈ TreeBalancedSubspace T) :
    totalSingletHoppingOp G K ψ ∈ TreeBalancedSubspace T := by
  classical
  let : Fintype (TreePerm T e) := Fintype.ofFinite _
  have hsp : TreeBalancedSubspace T = Submodule.span ℝ
      (Set.range (fun τ : TreePerm T e ↦ (treeBalancedBasis T e τ : FockSpace V N))) := by
    refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
    · intro x hx
      have h1 := congr_arg Subtype.val ((treeBalancedBasis T e).sum_repr ⟨x, hx⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower] at h1
      rw [← h1]
      exact Submodule.sum_mem _ fun τ _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨τ, rfl⟩)
    · rintro _ ⟨τ, rfl⟩; exact (treeBalancedBasis T e τ).2
  rw [hsp] at hψ ⊢
  refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ha hb ↦ by
      rw [map_add]; exact Submodule.add_mem _ ha hb)
    (fun r _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ r ha) hψ
  rintro _ ⟨τ, rfl⟩; dsimp only
  rw [treeBalancedBasis_apply, totalSingletHoppingOp_def]
  simp only [LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
    Submodule.sum_mem _ fun k _ ↦ ?_
  split_ifs with hw
  · by_cases hK0 : K i j k = 0
    · rw [hK0, singletHoppingOp_def, neg_zero, zero_smul, LinearMap.zero_apply]
      exact Submodule.zero_mem _
    · obtain ⟨s, hi_blk, hj_blk, hk_blk⟩ := hK_block hw.1 hw.2.1 hw.2.2 hK0
      by_cases hhole : e (τ.1.symm 0) = k
      · obtain ⟨σ₁, σ₂, _, _, _, hact⟩ := singletHoppingOp_signedPermState_treePerm T e (K i j k)
          (G.ne_of_adj hw.1) (G.ne_of_adj hw.2.1) hw.2.2 hi_blk hj_blk hk_blk τ hhole
        rw [hact]
        exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨σ₁, by simp⟩))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨σ₂, by simp⟩))
      · have hc_hole : (permSingleHoleState e (treeFlavor N T.numSubgraphs) τ.1).hole ≠ k := by
          rwa [permSingleHoleState_hole]
        rw [signedPermState_def, map_smul, (singletHoppingOp_fockBasis_singleHole_span (K i j k)
          (G.ne_of_adj hw.1) (G.ne_of_adj hw.2.1) hw.2.2 _).1 hc_hole, smul_zero]
        exact Submodule.zero_mem _
  · exact Submodule.zero_mem _

private lemma treeBlockFlavorCount_hop_of_mem_block (T : SubgraphTree G N) {c : SingleHoleState V N}
    {s₀ : Fin T.numSubgraphs} {u v : V} (hu_blk : u ∈ T.block s₀) (hv_blk : v ∈ T.block s₀)
    (huv : u ≠ v) (hv : c.occ v ≠ none) (hhole : c.hole = u)
    (s : Fin T.numSubgraphs) (a : Fin N) :
    treeBlockFlavorCount T (c.hop hv hhole) s a = treeBlockFlavorCount T c s a := by
  classical
  subst hhole
  have hv_nmer₀ : v ∈ T.nMer c.hole s₀ :=
    T.mem_nMer_iff.mpr ⟨by rw [T.rootSite_of_mem_block hu_blk]; exact huv.symm, hv_blk⟩
  simp only [treeBlockFlavorCount_def, c.hole_hop hv rfl]
  by_cases hs : s = s₀
  · subst hs
    have hnm_eq : T.nMer v s = insert c.hole ((T.nMer c.hole s).erase v) := by
      simp only [SubgraphTree.nMer_def, T.rootSite_of_mem_block hu_blk,
        T.rootSite_of_mem_block hv_blk]
      ext w; simp only [Finset.mem_erase, Finset.mem_insert]
      refine ⟨fun ⟨hwv, hws⟩ ↦ ?_, fun h ↦ ?_⟩
      · by_cases hwu : w = c.hole <;> [exact Or.inl hwu; exact Or.inr ⟨hwv, hwu, hws⟩]
      · rcases h with rfl | ⟨hwv, _, hws⟩ <;> [exact ⟨huv, hu_blk⟩; exact ⟨hwv, hws⟩]
    rw [hnm_eq]
    refine Finset.card_bij (fun w _ ↦ if w = c.hole then v else w) ?_ ?_ ?_
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase] at hw ⊢
      rcases hw.1 with rfl | ⟨hwv, hwn⟩
      · rw [c.occ_hop_target hv rfl] at hw
        simp only [↓reduceIte]; exact ⟨hv_nmer₀, hw.2⟩
      · have hwh : w ≠ c.hole := fun h ↦ T.hole_notMem_nMer c.hole s (by subst h; exact hwn)
        rw [ite_eq_right hwh]
        rw [c.occ_hop_of_ne hv rfl hwh hwv] at hw
        exact ⟨hwn, hw.2⟩
    · intro w₁ hw₁ w₂ hw₂ heq
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase] at hw₁ hw₂
      split_ifs at heq with h1 h2
      · exact h1.trans h2.symm
      · exfalso; rcases hw₂.1 with rfl | ⟨hw₂v, _⟩ <;> [exact h2 rfl; exact hw₂v heq.symm]
      · exfalso; rcases hw₁.1 with rfl | ⟨hw₁v, _⟩ <;> [exact h1 rfl; exact hw₁v heq]
      · exact heq
    · intro w hw
      simp only [Finset.mem_filter] at hw
      by_cases hwv : w = v
      · subst hwv; exact ⟨c.hole, by simp [hw.2], ite_eq_left rfl⟩
      · have hwh : w ≠ c.hole := fun h ↦ T.hole_notMem_nMer c.hole s (by subst h; exact hw.1)
        refine ⟨w, ?_, ite_eq_right hwh⟩
        simp [Finset.mem_erase, hwv, hw.1, c.occ_hop_of_ne hv rfl hwh hwv, hw.2]
  · rw [← T.nMer_eq_of_mem_block_of_ne hs hu_blk hv_blk]
    congr 1; ext w; simp only [Finset.mem_filter]
    refine and_congr_right fun hw ↦ ?_
    have hwh : w ≠ c.hole := fun h ↦ T.hole_notMem_nMer c.hole s (by subst h; exact hw)
    have hwv : w ≠ v := fun h ↦ T.notMem_nMer_of_mem_block_of_ne hs hu_blk hv_blk (h ▸ hw)
    rw [c.occ_hop_of_ne hv rfl hwh hwv]

private lemma treeBlockFlavorCount_swapSites_of_mem_block (T : SubgraphTree G N)
    {c : SingleHoleState V N} {s₀ : Fin T.numSubgraphs} {j k : V}
    (hc_blk : c.hole ∈ T.block s₀) (hj_blk : j ∈ T.block s₀) (hk_blk : k ∈ T.block s₀)
    (hcj : c.hole ≠ j) (hck : c.hole ≠ k) (s : Fin T.numSubgraphs) (a : Fin N) :
    treeBlockFlavorCount T (c.swapSites j k) s a = treeBlockFlavorCount T c s a := by
  classical
  have hhole : (c.swapSites j k).hole = c.hole := by
    rw [SingleHoleState.hole_swapSites, Equiv.swap_apply_of_ne_of_ne hcj hck]
  simp only [treeBlockFlavorCount_def, hhole]
  by_cases hs : s = s₀
  · subst hs
    have hj_nmer : j ∈ T.nMer c.hole s :=
      T.mem_nMer_iff.mpr ⟨by rw [T.rootSite_of_mem_block hc_blk]; exact hcj.symm, hj_blk⟩
    have hk_nmer : k ∈ T.nMer c.hole s :=
      T.mem_nMer_iff.mpr ⟨by rw [T.rootSite_of_mem_block hc_blk]; exact hck.symm, hk_blk⟩
    have hsw : ∀ w ∈ T.nMer c.hole s, Equiv.swap j k w ∈ T.nMer c.hole s := fun w hw ↦ by
      by_cases hwj : w = j
      · simpa [hwj] using hk_nmer
      · by_cases hwk : w = k
        · simpa [hwk] using hj_nmer
        · rwa [Equiv.swap_apply_of_ne_of_ne hwj hwk]
    refine Finset.card_bij (fun w _ ↦ Equiv.swap j k w)
      (fun w hw ↦ Finset.mem_filter.mpr ⟨hsw w (Finset.mem_filter.mp hw).1,
        (Finset.mem_filter.mp hw).2⟩)
      (fun _ _ _ _ h ↦ (Equiv.swap j k).injective h)
      (fun w hw ↦ ⟨Equiv.swap j k w, Finset.mem_filter.mpr ⟨hsw w (Finset.mem_filter.mp hw).1,
        by simp [(Finset.mem_filter.mp hw).2]⟩, by simp⟩)
  · refine Finset.card_bij (fun w _ ↦ w)
      (fun w hw ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1, by
        have hw1 := (Finset.mem_filter.mp hw).1
        have hwj : w ≠ j := fun h ↦ T.notMem_nMer_of_mem_block_of_ne hs hc_blk hj_blk (h ▸ hw1)
        have hwk : w ≠ k := fun h ↦ T.notMem_nMer_of_mem_block_of_ne hs hc_blk hk_blk (h ▸ hw1)
        have h2 := (Finset.mem_filter.mp hw).2
        rwa [SingleHoleState.occ_swapSites, Equiv.swap_apply_of_ne_of_ne hwj hwk] at h2⟩)
      (fun _ _ _ _ h ↦ h)
      (fun w hw ↦ ⟨w, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1, by
        have hw1 := (Finset.mem_filter.mp hw).1
        have hwj : w ≠ j := fun h ↦ T.notMem_nMer_of_mem_block_of_ne hs hc_blk hj_blk (h ▸ hw1)
        have hwk : w ≠ k := fun h ↦ T.notMem_nMer_of_mem_block_of_ne hs hc_blk hk_blk (h ▸ hw1)
        rw [SingleHoleState.occ_swapSites, Equiv.swap_apply_of_ne_of_ne hwj hwk]
        exact (Finset.mem_filter.mp hw).2⟩, rfl⟩)

private lemma totalSingletHoppingOp_mem_sectorSubspace (T : SubgraphTree G N)
    (K : V → V → V → ℝ)
    (hK_block : ∀ {i j k : V}, G.Adj i j → G.Adj j k → i ≠ k → K i j k ≠ 0 →
      ∃ s : Fin T.numSubgraphs, i ∈ T.block s ∧ j ∈ T.block s ∧ k ∈ T.block s)
    (κ : Fin T.numSubgraphs → Fin N → ℕ) {ψ : FockSpace V N} (hψ : ψ ∈ SectorSubspace T κ) :
    totalSingletHoppingOp G K ψ ∈ SectorSubspace T κ := by
  classical
  refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ha hb ↦ by
      rw [map_add]; exact Submodule.add_mem _ ha hb)
    (fun r _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ r ha) hψ
  rintro _ ⟨c, hκ, rfl⟩
  rw [totalSingletHoppingOp_def]
  simp only [LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
    Submodule.sum_mem _ fun k _ ↦ ?_
  split_ifs with hw
  · by_cases hK0 : K i j k = 0
    · rw [hK0, singletHoppingOp_def, neg_zero, zero_smul, LinearMap.zero_apply]
      exact Submodule.zero_mem _
    · obtain ⟨s₀, hi_blk, hj_blk, hk_blk⟩ := hK_block hw.1 hw.2.1 hw.2.2 hK0
      have hsp := singletHoppingOp_fockBasis_singleHole_span (K i j k)
        (G.ne_of_adj hw.1) (G.ne_of_adj hw.2.1) hw.2.2 c
      by_cases hck : c.hole = k
      · obtain ⟨r₁, r₂, hEq⟩ := hsp.2 hck
        rw [hEq]
        refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, fun s a ↦ by
            rw [treeBlockFlavorCount_hop_of_mem_block T hk_blk hi_blk hw.2.2.symm _ hck, hκ s a],
            rfl⟩))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, fun s a ↦ by
            rw [treeBlockFlavorCount_swapSites_of_mem_block T
              (by simpa [c.hole_hop _ hck] using hi_blk) hj_blk hk_blk
              (by simpa [c.hole_hop _ hck] using G.ne_of_adj hw.1)
              (by simpa [c.hole_hop _ hck] using hw.2.2),
              treeBlockFlavorCount_hop_of_mem_block T hk_blk hi_blk hw.2.2.symm _ hck, hκ s a],
            rfl⟩))
      · rw [hsp.1 hck]; exact Submodule.zero_mem _
  · exact Submodule.zero_mem _

/-- Matrix of `reducedTreeOp G params K` restricted to `TreeBalancedSubspace T` in
`treeBalancedBasis T e`. -/
@[expose] noncomputable def reducedTreeMatrix (T : SubgraphTree G N) (params : HubbardParams G)
    (e : Fin (N * T.numSubgraphs + 1) ≃o V) [Fintype (TreePerm T e)] [DecidableEq (TreePerm T e)]
    (K : V → V → V → ℝ)
    (hK_block : ∀ {i j k : V}, G.Adj i j → G.Adj j k → i ≠ k → K i j k ≠ 0 →
      ∃ s : Fin T.numSubgraphs, i ∈ T.block s ∧ j ∈ T.block s ∧ k ∈ T.block s) :
    Matrix (TreePerm T e) (TreePerm T e) ℝ :=
  LinearMap.toMatrix (treeBalancedBasis T e) (treeBalancedBasis T e)
    ((reducedTreeOp G params K).restrict fun _ hψ ↦
      Submodule.add_mem _ (hubbardOp_mem_treeBalancedSubspace T params hψ)
        (totalSingletHoppingOp_mem_treeBalancedSubspace T e K hK_block hψ))

private lemma reducedTreeMatrix_eq_fockInner (T : SubgraphTree G N) (params : HubbardParams G)
    (e : Fin (N * T.numSubgraphs + 1) ≃o V) [Fintype (TreePerm T e)] [DecidableEq (TreePerm T e)]
    (K : V → V → V → ℝ)
    (hK_block : ∀ {i j k : V}, G.Adj i j → G.Adj j k → i ≠ k → K i j k ≠ 0 →
      ∃ s : Fin T.numSubgraphs, i ∈ T.block s ∧ j ∈ T.block s ∧ k ∈ T.block s)
    (σ τ : TreePerm T e) :
    reducedTreeMatrix T params e K hK_block σ τ =
      hubbardTreeMatrix T params e σ τ +
      fockInner (signedPermState e (treeFlavor N T.numSubgraphs) σ.1)
        (totalSingletHoppingOp G K (signedPermState e (treeFlavor N T.numSubgraphs) τ.1)) := by
  classical
  have hinv : ∀ x ∈ TreeBalancedSubspace T,
      reducedTreeOp G params K x ∈ TreeBalancedSubspace T := fun _ hψ ↦
    Submodule.add_mem _ (hubbardOp_mem_treeBalancedSubspace T params hψ)
      (totalSingletHoppingOp_mem_treeBalancedSubspace T e K hK_block hψ)
  have h1 := (congr_arg Subtype.val ((treeBalancedBasis T e).sum_repr
    (((reducedTreeOp G params K).restrict hinv) (treeBalancedBasis T e τ)))).trans
    (congr_arg (reducedTreeOp G params K) (treeBalancedBasis_apply T e τ))
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, treeBalancedBasis_apply] at h1
  have hcoeff : fockInner (signedPermState e (treeFlavor N T.numSubgraphs) σ.1)
      (reducedTreeOp G params K (signedPermState e (treeFlavor N T.numSubgraphs) τ.1)) =
      reducedTreeMatrix T params e K hK_block σ τ := by
    rw [← h1, fockInner_sum_right, Finset.sum_eq_single σ]
    · simp [fockInner_smul_right, fockInner_signedPermState, reducedTreeMatrix,
        LinearMap.toMatrix_apply]
    · intro ρ _ hρσ; simp [fockInner_smul_right, fockInner_signedPermState, Ne.symm hρσ]
    · exact fun h ↦ absurd (Finset.mem_univ σ) h
  rw [← hcoeff, reducedTreeOp_def, LinearMap.add_apply, fockInner_add_right,
    hubbardTreeMatrix_eq_fockInner]

private lemma reducedTreeMatrix_symm (T : SubgraphTree G N) (params : HubbardParams G)
    (e : Fin (N * T.numSubgraphs + 1) ≃o V) [Fintype (TreePerm T e)] [DecidableEq (TreePerm T e)]
    (K : V → V → V → ℝ)
    (hK_block : ∀ {i j k : V}, G.Adj i j → G.Adj j k → i ≠ k → K i j k ≠ 0 →
      ∃ s : Fin T.numSubgraphs, i ∈ T.block s ∧ j ∈ T.block s ∧ k ∈ T.block s)
    (hK_symm : ∀ i j k : V, K i j k = K k j i) (σ τ : TreePerm T e) :
    reducedTreeMatrix T params e K hK_block σ τ =
      reducedTreeMatrix T params e K hK_block τ σ := by
  rw [reducedTreeMatrix_eq_fockInner, reducedTreeMatrix_eq_fockInner,
    hubbardTreeMatrix_symm, fockInner_symm,
    fockInner_totalSingletHoppingOp_symm G K hK_symm, fockInner_symm]

private lemma fockInner_totalSingletHoppingOp_nonpos (T : SubgraphTree G N)
    (e : Fin (N * T.numSubgraphs + 1) ≃o V) (K : V → V → V → ℝ)
    (hK_block : ∀ {i j k : V}, G.Adj i j → G.Adj j k → i ≠ k → K i j k ≠ 0 →
      ∃ s : Fin T.numSubgraphs, i ∈ T.block s ∧ j ∈ T.block s ∧ k ∈ T.block s)
    (hK_nonneg : ∀ {i j k : V}, G.Adj i j → G.Adj j k → i ≠ k → 0 ≤ K i j k)
    (σ τ : TreePerm T e) :
    fockInner (signedPermState e (treeFlavor N T.numSubgraphs) σ.1)
      (totalSingletHoppingOp G K (signedPermState e (treeFlavor N T.numSubgraphs) τ.1)) ≤ 0 := by
  rw [totalSingletHoppingOp_def]
  simp only [LinearMap.sum_apply]
  rw [fockInner_sum_right]
  refine Finset.sum_nonpos fun i _ ↦ ?_
  rw [fockInner_sum_right]
  refine Finset.sum_nonpos fun j _ ↦ ?_
  rw [fockInner_sum_right]
  refine Finset.sum_nonpos fun k _ ↦ ?_
  split_ifs with hw
  · by_cases hK0 : K i j k = 0
    · rw [hK0, singletHoppingOp_def, neg_zero, zero_smul, LinearMap.zero_apply,
        fockInner_zero_right]
    · obtain ⟨s, hi_blk, hj_blk, hk_blk⟩ := hK_block hw.1 hw.2.1 hw.2.2 hK0
      by_cases hhole : e (τ.1.symm 0) = k
      · obtain ⟨σ₁, σ₂, _, _, _, hact⟩ := singletHoppingOp_signedPermState_treePerm T e (K i j k)
          (G.ne_of_adj hw.1) (G.ne_of_adj hw.2.1) hw.2.2 hi_blk hj_blk hk_blk τ hhole
        rw [hact, fockInner_add_right, fockInner_smul_right, fockInner_smul_right,
          fockInner_signedPermState T e σ σ₁, fockInner_signedPermState T e σ σ₂]
        have hKnn := hK_nonneg hw.1 hw.2.1 hw.2.2
        split_ifs <;> linarith
      · have hc_hole : (permSingleHoleState e (treeFlavor N T.numSubgraphs) τ.1).hole ≠ k := by
          rwa [permSingleHoleState_hole]
        rw [signedPermState_def (σ := τ.1), map_smul,
          (singletHoppingOp_fockBasis_singleHole_span (K i j k)
            (G.ne_of_adj hw.1) (G.ne_of_adj hw.2.1) hw.2.2 _).1 hc_hole,
          smul_zero, fockInner_zero_right]
  · simp

private lemma neg_reducedTreeMatrix_isMetzler (T : SubgraphTree G N) (params : HubbardParams G)
    (e : Fin (N * T.numSubgraphs + 1) ≃o V) [Fintype (TreePerm T e)] [DecidableEq (TreePerm T e)]
    (K : V → V → V → ℝ)
    (hK_block : ∀ {i j k : V}, G.Adj i j → G.Adj j k → i ≠ k → K i j k ≠ 0 →
      ∃ s : Fin T.numSubgraphs, i ∈ T.block s ∧ j ∈ T.block s ∧ k ∈ T.block s)
    (hK_nonneg : ∀ {i j k : V}, G.Adj i j → G.Adj j k → i ≠ k → 0 ≤ K i j k) :
    (-reducedTreeMatrix T params e K hK_block).IsMetzler := by
  rw [Matrix.isMetzler_iff]
  intro σ τ hne
  have h1 := Matrix.isMetzler_iff.mp (neg_hubbardTreeMatrix_isMetzler T params e) σ τ hne
  have h2 := fockInner_totalSingletHoppingOp_nonpos T e K hK_block hK_nonneg σ τ
  simp only [Matrix.neg_apply, reducedTreeMatrix_eq_fockInner] at h1 ⊢
  linarith

private lemma neg_reducedTreeMatrix_isBlockIrreducible (T : SubgraphTree G N)
    (params : HubbardParams G) (e : Fin (N * T.numSubgraphs + 1) ≃o V)
    [Fintype (TreePerm T e)] [DecidableEq (TreePerm T e)] (K : V → V → V → ℝ)
    (hK_block : ∀ {i j k : V}, G.Adj i j → G.Adj j k → i ≠ k → K i j k ≠ 0 →
      ∃ s : Fin T.numSubgraphs, i ∈ T.block s ∧ j ∈ T.block s ∧ k ∈ T.block s)
    (hK_nonneg : ∀ {i j k : V}, G.Adj i j → G.Adj j k → i ≠ k → 0 ≤ K i j k) :
    (-reducedTreeMatrix T params e K hK_block).IsBlockIrreducible := by
  refine ⟨inferInstance, fun ⟨S, hSne_nonempty, hSne, hzero⟩ ↦ ?_⟩
  refine (neg_hubbardTreeMatrix_isBlockIrreducible T params e).2 ⟨S, hSne_nonempty, hSne, ?_⟩
  intro σ hσ τ hτ
  have hne : σ ≠ τ := fun h ↦ hσ (h ▸ hτ)
  have hmetz := Matrix.isMetzler_iff.mp (neg_hubbardTreeMatrix_isMetzler T params e) σ τ hne
  have hK := fockInner_totalSingletHoppingOp_nonpos T e K hK_block hK_nonneg σ τ
  have hr0 := hzero σ hσ τ hτ
  simp only [Matrix.neg_apply, reducedTreeMatrix_eq_fockInner] at hmetz hr0 ⊢
  linarith

private lemma fockInner_singletHoppingOp_actTreePerm (T : SubgraphTree G N)
    (e : Fin (N * T.numSubgraphs + 1) ≃o V) (hN : 0 < N)
    (π : Fin T.numSubgraphs → Equiv.Perm (Fin N)) (K : ℝ) {s₀ : Fin T.numSubgraphs} {i j k : V}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hi_blk : i ∈ T.block s₀) (hj_blk : j ∈ T.block s₀) (hk_blk : k ∈ T.block s₀)
    (σ τ : TreePerm T e) :
    fockInner (signedPermState e (treeFlavor N T.numSubgraphs) (actTreePerm T e hN π σ).1)
      (singletHoppingOp K i j k
        (signedPermState e (treeFlavor N T.numSubgraphs) (actTreePerm T e hN π τ).1)) =
    fockInner (signedPermState e (treeFlavor N T.numSubgraphs) σ.1)
      (singletHoppingOp K i j k (signedPermState e (treeFlavor N T.numSubgraphs) τ.1)) := by
  set g := multiBlockFlavorPerm T hN π
  have hg0 : g.symm 0 = 0 := (Equiv.symm_apply_eq g).mpr (multiBlockFlavorPerm_zero T hN π).symm
  have hτ0 : (actTreePerm T e hN π τ).1.symm 0 = τ.1.symm 0 := by
    rw [actTreePerm_coe, Equiv.Perm.mul_def, Equiv.symm_trans_apply, hg0]
  by_cases hhole : e (τ.1.symm 0) = k
  · have hhole' : e ((actTreePerm T e hN π τ).1.symm 0) = k := by rw [hτ0, hhole]
    let i₀ := e.symm i; let j₀ := e.symm j; let k₀ := e.symm k
    have hij0 : i₀ ≠ j₀ := fun h ↦ hij (e.symm.injective h)
    have hjk0 : j₀ ≠ k₀ := fun h ↦ hjk (e.symm.injective h)
    have hik0 : i₀ ≠ k₀ := fun h ↦ hik (e.symm.injective h)
    have hk0 : τ.1 k₀ = 0 :=
      ((Equiv.symm_apply_eq τ.1).mp (e.injective (by simpa [k₀] using hhole))).symm
    have hk0' : (actTreePerm T e hN π τ).1 k₀ = 0 := by
      rw [actTreePerm_coe, Equiv.Perm.mul_apply, hk0, multiBlockFlavorPerm_zero]
    have hi_nmer : i ∈ T.nMer (e (τ.1.symm 0)) s₀ := by
      rw [hhole]
      exact T.mem_nMer_iff.mpr ⟨by rw [T.rootSite_of_mem_block hk_blk]; exact hik, hi_blk⟩
    have hj_nmer : j ∈ T.nMer (e (τ.1.symm 0)) s₀ := by
      rw [hhole]
      exact T.mem_nMer_iff.mpr ⟨by rw [T.rootSite_of_mem_block hk_blk]; exact hjk, hj_blk⟩
    obtain ⟨a, ha⟩ := (blockEquivOfTreePerm T e τ s₀).surjective ⟨i, hi_nmer⟩
    obtain ⟨b, hb⟩ := (blockEquivOfTreePerm T e τ s₀).surjective ⟨j, hj_nmer⟩
    have hab : a ≠ b := fun h ↦ hij (by
      have ha' := congr_arg Subtype.val ha; have hb' := congr_arg Subtype.val hb
      dsimp only at ha' hb'; rw [← ha', ← hb', h])
    have hτi : τ.1 i₀ = (treeParticlePred s₀ a).succ := ((Equiv.symm_apply_eq τ.1).mp
      (e.injective (by
        have ha' := congr_arg Subtype.val ha; rw [blockEquivOfTreePerm_apply] at ha'
        dsimp only at ha'; exact ha'.trans (e.apply_symm_apply i).symm))).symm
    have hτj : τ.1 j₀ = (treeParticlePred s₀ b).succ := ((Equiv.symm_apply_eq τ.1).mp
      (e.injective (by
        have hb' := congr_arg Subtype.val hb; rw [blockEquivOfTreePerm_apply] at hb'
        dsimp only at hb'; exact hb'.trans (e.apply_symm_apply j).symm))).symm
    have hgτi : (actTreePerm T e hN π τ).1 i₀ = (treeParticlePred s₀ (π s₀ a)).succ := by
      rw [actTreePerm_coe, Equiv.Perm.mul_apply, hτi, show (treeParticlePred s₀ a).succ =
        treeParticleIdx s₀ a from rfl, multiBlockFlavorPerm_particle]; rfl
    have hgτj : (actTreePerm T e hN π τ).1 j₀ = (treeParticlePred s₀ (π s₀ b)).succ := by
      rw [actTreePerm_coe, Equiv.Perm.mul_apply, hτj, show (treeParticlePred s₀ b).succ =
        treeParticleIdx s₀ b from rfl, multiBlockFlavorPerm_particle]; rfl
    have hflav1 : treeFlavor N T.numSubgraphs (treeParticlePred s₀ a) ≠
        treeFlavor N T.numSubgraphs (treeParticlePred s₀ b) := by
      change treeFlavor N T.numSubgraphs ⟨(s₀ : ℕ) * N + (a : ℕ), _⟩ ≠
        treeFlavor N T.numSubgraphs ⟨(s₀ : ℕ) * N + (b : ℕ), _⟩
      rw [treeFlavor_treeParticleIdx_pred, treeFlavor_treeParticleIdx_pred]; exact hab
    have hflav2 : treeFlavor N T.numSubgraphs (treeParticlePred s₀ (π s₀ a)) ≠
        treeFlavor N T.numSubgraphs (treeParticlePred s₀ (π s₀ b)) := by
      change treeFlavor N T.numSubgraphs ⟨(s₀ : ℕ) * N + (π s₀ a : ℕ), _⟩ ≠
        treeFlavor N T.numSubgraphs ⟨(s₀ : ℕ) * N + (π s₀ b : ℕ), _⟩
      rw [treeFlavor_treeParticleIdx_pred, treeFlavor_treeParticleIdx_pred]
      exact (π s₀).injective.ne hab
    have hact_base := singletHoppingOp_signedPermState e (treeFlavor N T.numSubgraphs) K
      hij0 hjk0 hik0 τ.1 hk0 hτi hτj hflav1
    have hact_act := singletHoppingOp_signedPermState e (treeFlavor N T.numSubgraphs) K
      hij0 hjk0 hik0 (actTreePerm T e hN π τ).1 hk0' hgτi hgτj hflav2
    rw [e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply] at hact_base hact_act
    have hk_eq : τ.1.symm 0 = k₀ := (Equiv.symm_apply_eq _).mpr hk0.symm
    have hi_in : e i₀ ∈ T.block s₀ := by simpa [i₀] using hi_blk
    have hj_in : e j₀ ∈ T.block s₀ := by simpa [j₀] using hj_blk
    have hk_in : e k₀ ∈ T.block s₀ := by simpa [k₀] using hk_blk
    have hbase_eq :
        singletHoppingOp K i j k (signedPermState e (treeFlavor N T.numSubgraphs) τ.1) =
        (-K / 2) • signedPermState e (treeFlavor N T.numSubgraphs) (τ.1 * Equiv.swap i₀ k₀) +
        (-K / 2) • signedPermState e (treeFlavor N T.numSubgraphs)
          (τ.1 * (Equiv.swap j₀ k₀ * Equiv.swap i₀ j₀)) := by
      simpa [mul_assoc] using hact_base
    have hbal_1b : IsTreeBlockBalanced T e (τ.1 * Equiv.swap i₀ k₀) :=
      isTreeBlockBalanced_mul_of_block T e τ hi_blk hk_blk hhole (Equiv.swap i₀ k₀)
        (by simp [hk_eq]; rfl)
        (fun x hx ↦ Equiv.swap_apply_of_ne_of_ne (fun h ↦ hx (h ▸ hi_in)) (fun h ↦ hx (h ▸ hk_in)))
        (fun x hx ↦ by
          simp only [Equiv.symm_swap, Equiv.swap_apply_def]
          split_ifs <;> simp [i₀, k₀, hi_blk, hk_blk, hx])
    have hbal_2b : IsTreeBlockBalanced T e (τ.1 * (Equiv.swap j₀ k₀ * Equiv.swap i₀ j₀)) :=
      isTreeBlockBalanced_mul_of_block T e τ hi_blk hk_blk hhole
        (Equiv.swap j₀ k₀ * Equiv.swap i₀ j₀)
        (by rw [Equiv.Perm.mul_def, Equiv.symm_trans_apply, hk_eq]; simp; rfl)
        (fun x hx ↦ by
          have hxi : x ≠ i₀ := fun h ↦ hx (h ▸ hi_in)
          have hxj : x ≠ j₀ := fun h ↦ hx (h ▸ hj_in)
          have hxk : x ≠ k₀ := fun h ↦ hx (h ▸ hk_in)
          rw [Equiv.Perm.mul_def, Equiv.symm_trans_apply, Equiv.symm_swap, Equiv.symm_swap,
            Equiv.swap_apply_of_ne_of_ne hxj hxk, Equiv.swap_apply_of_ne_of_ne hxi hxj])
        (fun x hx ↦ by
          rw [Equiv.Perm.mul_def, Equiv.symm_trans_apply, Equiv.symm_swap, Equiv.symm_swap]
          simp only [Equiv.swap_apply_def]
          split_ifs <;> simp [i₀, j₀, k₀, hi_blk, hj_blk, hk_blk, hx])
    let τ₁ : TreePerm T e := ⟨τ.1 * Equiv.swap i₀ k₀, hbal_1b⟩
    let τ₂ : TreePerm T e := ⟨τ.1 * (Equiv.swap j₀ k₀ * Equiv.swap i₀ j₀), hbal_2b⟩
    have hact_τ1 : (actTreePerm T e hN π τ₁).1 = (actTreePerm T e hN π τ).1 * Equiv.swap i₀ k₀ := by
      rw [actTreePerm_coe, actTreePerm_coe]; dsimp only [τ₁]; rw [mul_assoc]
    have hact_τ2 : (actTreePerm T e hN π τ₂).1 =
        (actTreePerm T e hN π τ).1 * Equiv.swap j₀ k₀ * Equiv.swap i₀ j₀ := by
      rw [actTreePerm_coe, actTreePerm_coe]; dsimp only [τ₂]; rw [mul_assoc, mul_assoc]
    rw [hact_act, ← hact_τ1, ← hact_τ2, hbase_eq, fockInner_add_right, fockInner_add_right,
      fockInner_smul_right, fockInner_smul_right, fockInner_smul_right, fockInner_smul_right,
      fockInner_signedPermState T e (actTreePerm T e hN π σ) (actTreePerm T e hN π τ₁),
      fockInner_signedPermState T e (actTreePerm T e hN π σ) (actTreePerm T e hN π τ₂),
      fockInner_signedPermState T e σ τ₁, fockInner_signedPermState T e σ τ₂]
    have hbij := (actTreePerm_bijective T e hN π).injective
    simp_rw [hbij.eq_iff]
  · have hc1 : (permSingleHoleState e (treeFlavor N T.numSubgraphs)
        (actTreePerm T e hN π τ).1).hole ≠ k := by rwa [permSingleHoleState_hole, hτ0]
    have hc2 : (permSingleHoleState e (treeFlavor N T.numSubgraphs) τ.1).hole ≠ k := by
      rwa [permSingleHoleState_hole]
    rw [signedPermState_def (σ := (actTreePerm T e hN π τ).1), map_smul,
      (singletHoppingOp_fockBasis_singleHole_span K hij hjk hik _).1 hc1,
      smul_zero, fockInner_zero_right,
      signedPermState_def (σ := τ.1), map_smul,
      (singletHoppingOp_fockBasis_singleHole_span K hij hjk hik _).1 hc2,
      smul_zero, fockInner_zero_right]

private lemma reducedTreeMatrix_actTreePerm (T : SubgraphTree G N) (params : HubbardParams G)
    (e : Fin (N * T.numSubgraphs + 1) ≃o V) [Fintype (TreePerm T e)] [DecidableEq (TreePerm T e)]
    (K : V → V → V → ℝ)
    (hK_block : ∀ {i j k : V}, G.Adj i j → G.Adj j k → i ≠ k → K i j k ≠ 0 →
      ∃ s : Fin T.numSubgraphs, i ∈ T.block s ∧ j ∈ T.block s ∧ k ∈ T.block s)
    (hN : 0 < N) (π : Fin T.numSubgraphs → Equiv.Perm (Fin N)) (σ τ : TreePerm T e) :
    reducedTreeMatrix T params e K hK_block (actTreePerm T e hN π σ) (actTreePerm T e hN π τ) =
      reducedTreeMatrix T params e K hK_block σ τ := by
  rw [reducedTreeMatrix_eq_fockInner, reducedTreeMatrix_eq_fockInner,
    hubbardTreeMatrix_actTreePerm T params e hN π σ τ]
  congr 1
  rw [totalSingletHoppingOp_def]
  simp only [LinearMap.sum_apply]
  rw [fockInner_sum_right, fockInner_sum_right]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [fockInner_sum_right, fockInner_sum_right]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [fockInner_sum_right, fockInner_sum_right]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs with hw
  · by_cases hK0 : K i j k = 0
    · simp_rw [hK0, singletHoppingOp_def, neg_zero, zero_smul, LinearMap.zero_apply,
        fockInner_zero_right]
    · obtain ⟨s₀, hi_blk, hj_blk, hk_blk⟩ := hK_block hw.1 hw.2.1 hw.2.2 hK0
      exact fockInner_singletHoppingOp_actTreePerm T e hN π (K i j k)
        (G.ne_of_adj hw.1) (G.ne_of_adj hw.2.1) hw.2.2 hi_blk hj_blk hk_blk σ τ
  · simp

private lemma treeFlavorRaiseLower_eq_blockFlavorOp_on_singleHole (T : SubgraphTree G N)
    (s : Fin T.numSubgraphs) (a b : Fin N) (c : SingleHoleState V N) :
    treeFlavorRaiseLower T s a b (fockBasis c.toModeSet) =
      blockFlavorOp (T.nMer c.hole s) a b (fockBasis c.toModeSet) := by
  rw [treeFlavorRaiseLower_fockBasis, blockFlavorOp_def, LinearMap.sum_apply]; rfl

private lemma createOp_annihilateOp_hole_eq_zero (c : SingleHoleState V N) (a b : Fin N) :
    createOp c.hole a (annihilateOp c.hole b (fockBasis c.toModeSet)) = 0 := by
  classical
  rw [annihilateOp_fockBasis, ite_eq_right, map_zero]
  intro hm; rw [SingleHoleState.mem_toModeSet] at hm
  change c.occ c.hole = some b at hm; rw [c.occ_hole] at hm; cases hm

/-- Block-local `SU(N)` operators `treeFlavorRaiseLower T s a b` commute with intra-block
`singletHoppingOp K i j k` on `SingleHoleSubspace`. -/
theorem treeFlavorRaiseLower_comm_singletHoppingOp_singleHole (T : SubgraphTree G N)
    (s : Fin T.numSubgraphs) {s₀ : Fin T.numSubgraphs} {K : ℝ} {i j k : V}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hi_blk : i ∈ T.block s₀) (hj_blk : j ∈ T.block s₀) (hk_blk : k ∈ T.block s₀)
    {a b : Fin N} {ψ : FockSpace V N} (hψ : ψ ∈ SingleHoleSubspace (V := V) (N := N)) :
    treeFlavorRaiseLower T s a b (singletHoppingOp K i j k ψ) =
      singletHoppingOp K i j k (treeFlavorRaiseLower T s a b ψ) := by
  classical
  refine Submodule.span_induction (p := fun x _ ↦
      treeFlavorRaiseLower T s a b (singletHoppingOp K i j k x) =
        singletHoppingOp K i j k (treeFlavorRaiseLower T s a b x))
    ?_ (by simp) (fun _ _ _ _ hx hy ↦ by simp only [map_add, hx, hy])
    (fun r _ _ hx ↦ by simp only [map_smul, hx]) hψ
  rintro _ ⟨S, hS, rfl⟩
  obtain ⟨c, rfl, _⟩ := existsUnique_singleHoleState_of_isSingleHoleConfig hS
  have hsp := singletHoppingOp_fockBasis_singleHole_span K hij hjk hik c
  by_cases hck : c.hole = k
  · obtain ⟨r₁, r₂, hEq⟩ := hsp.2 hck
    set hi_ne : c.occ i ≠ none := c.occ_ne_none_of_ne (fun h ↦ hik (h.trans hck))
    set c₁ := c.hop hi_ne hck
    set c₂ := c₁.swapSites j k
    have hc1_hole : c₁.hole = i := c.hole_hop hi_ne hck
    have hc2_hole : c₂.hole = i := by
      rw [SingleHoleState.hole_swapSites, hc1_hole, Equiv.swap_apply_of_ne_of_ne hij hik]
    by_cases hs : s = s₀
    · subst hs
      have hcomm := LinearMap.congr_fun (blockFlavorOp_comm_singletHoppingOp (T.block s) K
        (Or.inl ⟨hi_blk, hj_blk, hk_blk⟩) a b) (fockBasis c.toModeSet)
      have hrl_of_hole : ∀ (st : SingleHoleState V N), st.hole ∈ T.block s →
          treeFlavorRaiseLower T s a b (fockBasis st.toModeSet) =
            blockFlavorOp (T.block s) a b (fockBasis st.toModeSet) := fun st hst ↦ by
        rw [treeFlavorRaiseLower_eq_blockFlavorOp_on_singleHole, SubgraphTree.nMer_def,
          T.rootSite_of_mem_block hst, blockFlavorOp_def, blockFlavorOp_def,
          LinearMap.sum_apply, LinearMap.sum_apply, ← Finset.add_sum_erase (T.block s) _ hst,
          LinearMap.comp_apply, createOp_annihilateOp_hole_eq_zero, zero_add]
      simp only [LinearMap.comp_apply] at hcomm
      rw [hEq, map_add, map_smul, map_smul,
        hrl_of_hole c₁ (hc1_hole ▸ hi_blk), hrl_of_hole c₂ (hc2_hole ▸ hi_blk),
        hrl_of_hole c (hck ▸ hk_blk), ← hcomm, hEq, map_add, map_smul, map_smul]
    · have hnm1 : T.nMer c₁.hole s = T.nMer c.hole s := by
        rw [hc1_hole, hck]; exact T.nMer_eq_of_mem_block_of_ne hs hi_blk hk_blk
      have hnm2 : T.nMer c₂.hole s = T.nMer c.hole s := by
        rw [hc2_hole, hck]; exact T.nMer_eq_of_mem_block_of_ne hs hi_blk hk_blk
      have hdisj : i ∉ T.nMer c.hole s ∧ j ∉ T.nMer c.hole s ∧ k ∉ T.nMer c.hole s := by
        rw [hck]
        exact ⟨T.notMem_nMer_of_mem_block_of_ne hs hk_blk hi_blk,
          T.notMem_nMer_of_mem_block_of_ne hs hk_blk hj_blk, T.hole_notMem_nMer k s⟩
      have hcomm := LinearMap.congr_fun (blockFlavorOp_comm_singletHoppingOp (T.nMer c.hole s) K
        (Or.inr hdisj) a b) (fockBasis c.toModeSet)
      simp only [LinearMap.comp_apply] at hcomm
      rw [hEq, map_add, map_smul, map_smul, treeFlavorRaiseLower_eq_blockFlavorOp_on_singleHole,
        treeFlavorRaiseLower_eq_blockFlavorOp_on_singleHole, hnm1, hnm2,
        treeFlavorRaiseLower_eq_blockFlavorOp_on_singleHole, ← hcomm, hEq, map_add, map_smul,
        map_smul]
  · rw [hsp.1 hck, map_zero, treeFlavorRaiseLower_eq_blockFlavorOp_on_singleHole,
      blockFlavorOp_def, LinearMap.sum_apply, map_sum]
    symm; refine Finset.sum_eq_zero fun v _ ↦ ?_
    rw [LinearMap.comp_apply]
    by_cases hab : a = b
    · subst hab
      rw [createOp_annihilateOp_sameSite_fockBasis v a a c.isSingleHoleConfig_toModeSet.1]
      split_ifs with hv
      · have hmem := mem_of_siteFlavorOpt_eq_some hv
        rw [Finset.insert_erase hmem,
          (singletHoppingOp_fockBasis_singleHole_span K hij hjk hik c).1 hck]
      · exact map_zero _
    · rw [createOp_annihilateOp_same_site c v hab]
      split_ifs with hv
      · have hne' : (c.setFlavor (c.ne_hole_of_occ_eq_some hv) a).hole ≠ k := by
          rwa [SingleHoleState.hole_setFlavor]
        exact (singletHoppingOp_fockBasis_singleHole_span K hij hjk hik _).1 hne'
      · exact map_zero _

/-- Block-local `SU(N)` operators `treeFlavorRaiseLower T s a b` commute with `reducedTreeOp G
params K` on `SingleHoleSubspace`. -/
theorem treeFlavorRaiseLower_comm_reducedTreeOp_singleHole (T : SubgraphTree G N)
    (params : HubbardParams G) (K : V → V → V → ℝ)
    (hK_block : ∀ {i j k : V}, G.Adj i j → G.Adj j k → i ≠ k → K i j k ≠ 0 →
      ∃ s : Fin T.numSubgraphs, i ∈ T.block s ∧ j ∈ T.block s ∧ k ∈ T.block s)
    (s : Fin T.numSubgraphs) {a b : Fin N} (hab : a ≠ b) {ψ : FockSpace V N}
    (hψ : ψ ∈ SingleHoleSubspace (V := V) (N := N)) :
    treeFlavorRaiseLower T s a b (reducedTreeOp G params K ψ) =
      reducedTreeOp G params K (treeFlavorRaiseLower T s a b ψ) := by
  rw [reducedTreeOp_def, LinearMap.add_apply, LinearMap.add_apply, map_add,
    treeFlavorRaiseLower_comm_hubbardOp_singleHole T params s hab hψ]
  congr 1
  rw [totalSingletHoppingOp_def, LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs with hw
  · by_cases hK0 : K i j k = 0
    · rw [hK0, singletHoppingOp_def, neg_zero, zero_smul, LinearMap.zero_apply,
        LinearMap.zero_apply, map_zero]
    · obtain ⟨s₀, hi_blk, hj_blk, hk_blk⟩ := hK_block hw.1 hw.2.1 hw.2.2 hK0
      exact treeFlavorRaiseLower_comm_singletHoppingOp_singleHole T s (G.ne_of_adj hw.1)
        (G.ne_of_adj hw.2.1) hw.2.2 hi_blk hj_blk hk_blk hψ
  · simp

private lemma reducedTree_balanced_var (T : SubgraphTree G N) (params : HubbardParams G)
    (K : V → V → V → ℝ) (e : Fin (N * T.numSubgraphs + 1) ≃o V) [Fintype (TreePerm T e)]
    [DecidableEq (TreePerm T e)]
    (hK_block : ∀ {i j k : V}, G.Adj i j → G.Adj j k → i ≠ k → K i j k ≠ 0 →
      ∃ s : Fin T.numSubgraphs, i ∈ T.block s ∧ j ∈ T.block s ∧ k ∈ T.block s)
    (hK_nonneg : ∀ {i j k : V}, G.Adj i j → G.Adj j k → i ≠ k → 0 ≤ K i j k)
    (hK_symm : ∀ i j k : V, K i j k = K k j i)
    {v : TreePerm T e → ℝ} (hv_pos : ∀ σ, 0 < v σ) {E₀ : ℝ}
    (hHv : reducedTreeMatrix T params e K hK_block *ᵥ v = E₀ • v) :
    let ψ_tree : FockSpace V N :=
      ∑ σ : TreePerm T e, v σ • signedPermState e (treeFlavor N T.numSubgraphs) σ.1
    ∀ φ ∈ TreeBalancedSubspace T,
      E₀ * fockInner φ φ ≤ fockInner φ (reducedTreeOp G params K φ) ∧
      (φ ≠ 0 → E₀ * fockInner φ φ = fockInner φ (reducedTreeOp G params K φ) →
        ∃ c : ℝ, c ≠ 0 ∧ φ = c • ψ_tree) := by
  intro ψ_tree φ hφ
  have hMetz := neg_reducedTreeMatrix_isMetzler T params e K hK_block hK_nonneg
  let w : TreePerm T e → ℝ := fun σ ↦ (treeBalancedBasis T e).repr ⟨φ, hφ⟩ σ
  have hφ_exp :
      φ = ∑ σ : TreePerm T e, w σ • signedPermState e (treeFlavor N T.numSubgraphs) σ.1 := by
    have h1 := congr_arg Subtype.val ((treeBalancedBasis T e).sum_repr ⟨φ, hφ⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, treeBalancedBasis_apply] at h1
    exact h1.symm
  have hnorm : fockInner φ φ = ∑ σ : TreePerm T e, w σ ^ 2 := by
    conv_lhs => rw [hφ_exp]; rw [fockInner_sum_left]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [fockInner_smul_left, fockInner_sum_right, Finset.sum_eq_single σ (fun τ _ hne ↦ by
        rw [fockInner_smul_right, fockInner_signedPermState T e σ τ, ite_eq_right hne.symm,
          mul_zero]) (fun h ↦ absurd (Finset.mem_univ σ) h),
      fockInner_smul_right, fockInner_signedPermState T e σ σ, ite_eq_left rfl, mul_one, sq]
  have hexp : fockInner φ (reducedTreeOp G params K φ) = ∑ σ : TreePerm T e, ∑ τ : TreePerm T e,
      w σ * reducedTreeMatrix T params e K hK_block σ τ * w τ := by
    conv_lhs => rw [hφ_exp]; rw [fockInner_sum_left]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [fockInner_smul_left, map_sum, fockInner_sum_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [map_smul, fockInner_smul_right, reducedTreeOp_def, LinearMap.add_apply,
      fockInner_add_right, ← hubbardTreeMatrix_eq_fockInner,
      ← reducedTreeMatrix_eq_fockInner T params e K hK_block σ τ]; ring
  have hdir : fockInner φ (reducedTreeOp G params K φ) - E₀ * fockInner φ φ =
      (1 / 2) * ∑ σ : TreePerm T e, ∑ τ : TreePerm T e,
        (-reducedTreeMatrix T params e K hK_block σ τ) * v σ * v τ *
          (w σ / v σ - w τ / v τ) ^ 2 := by
    rw [hexp, hnorm]; have hsymm := reducedTreeMatrix_symm T params e K hK_block hK_symm
    have hexp1 : ∀ σ τ, (-reducedTreeMatrix T params e K hK_block σ τ) * v σ * v τ *
        (w σ / v σ - w τ / v τ) ^ 2 =
        (-reducedTreeMatrix T params e K hK_block σ τ * v τ / v σ) * w σ ^ 2 +
        (-reducedTreeMatrix T params e K hK_block τ σ * v σ / v τ) * w τ ^ 2 +
        2 * (w σ * reducedTreeMatrix T params e K hK_block σ τ * w τ) := fun σ τ ↦ by
      have h1 := (hv_pos σ).ne'; have h2 := (hv_pos τ).ne'; rw [hsymm τ σ]; field_simp; ring
    have hs1 : (∑ σ, ∑ τ, (-reducedTreeMatrix T params e K hK_block σ τ * v τ / v σ) *
        w σ ^ 2) = -E₀ * ∑ σ, w σ ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ ↦ ?_; rw [← Finset.sum_mul]; congr 1
      have hrow := congr_fun hHv σ; simp only [Matrix.mulVec, dotProduct, Pi.smul_apply,
        smul_eq_mul] at hrow; have hvσ := (hv_pos σ).ne'
      rw [← Finset.sum_div, show (∑ τ, -reducedTreeMatrix T params e K hK_block σ τ * v τ) =
        -(∑ τ, reducedTreeMatrix T params e K hK_block σ τ * v τ) by
          simp [Finset.sum_neg_distrib, neg_mul], hrow]; field_simp
    have hs2 : (∑ σ, ∑ τ, (-reducedTreeMatrix T params e K hK_block τ σ * v σ / v τ) *
        w τ ^ 2) = -E₀ * ∑ τ, w τ ^ 2 := by rw [Finset.sum_comm]; exact hs1
    simp_rw [hexp1, Finset.sum_add_distrib, ← Finset.mul_sum]; rw [hs1, hs2]; ring
  have hnonneg : ∀ σ ∈ (Finset.univ : Finset (TreePerm T e)), 0 ≤ ∑ τ : TreePerm T e,
      (-reducedTreeMatrix T params e K hK_block σ τ) * v σ * v τ *
        (w σ / v σ - w τ / v τ) ^ 2 :=
    fun σ _ ↦ Finset.sum_nonneg fun τ _ ↦ by
      by_cases hστ : σ = τ
      · subst hστ; simp
      · exact mul_nonneg (mul_nonneg (mul_nonneg (Matrix.isMetzler_iff.mp hMetz σ τ hστ)
          (hv_pos σ).le) (hv_pos τ).le) (sq_nonneg _)
  refine ⟨by have hnn := mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (Finset.sum_nonneg hnonneg)
             rw [← hdir] at hnn; linarith, fun hφ0 heq ↦ ?_⟩
  have hsub0 : fockInner φ (reducedTreeOp G params K φ) - E₀ * fockInner φ φ = 0 := by linarith
  rw [hdir, mul_eq_zero] at hsub0
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp (hsub0.resolve_left (by norm_num))
  have hstep_eq : ∀ {σ τ : TreePerm T e}, TreeHopStep T e σ τ → w σ / v σ = w τ / v τ := by
    intro σ τ hstep; have hne : σ ≠ τ := by
      rintro rfl; obtain ⟨u, hadj, hτ_eq⟩ := hstep
      have h1 := Equiv.congr_fun (mul_left_cancel (by simpa using hτ_eq.symm :
        σ.1 * 1 = σ.1 * Equiv.swap (e.symm u) (σ.1.symm 0))) (σ.1.symm 0)
      rw [Equiv.Perm.one_apply, Equiv.swap_apply_right] at h1
      exact G.ne_of_adj hadj (by simpa using congr_arg e h1)
    have hτ0 := (Finset.sum_eq_zero_iff_of_nonneg (fun τ' _ ↦ by
      by_cases h : σ = τ'
      · subst h; simp
      · exact mul_nonneg (mul_nonneg (mul_nonneg (Matrix.isMetzler_iff.mp hMetz σ τ' h)
          (hv_pos σ).le) (hv_pos τ').le) (sq_nonneg _))).mp
      (hz σ (Finset.mem_univ σ)) τ (Finset.mem_univ τ)
    have hnegH : 0 < -reducedTreeMatrix T params e K hK_block σ τ := by
      have hhub : 0 < -hubbardTreeMatrix T params e σ τ := by
        rw [hubbardTreeMatrix_of_ne T params e hne, ite_eq_left hstep.symm, neg_neg]
        obtain ⟨u, hadj, hσ_eq⟩ := hstep.symm
        have hσ0 : e (σ.1.symm 0) = u := by rw [hσ_eq, Equiv.Perm.mul_def]; simp
        rw [hσ0]; exact params.t_pos hadj
      have hK_le := fockInner_totalSingletHoppingOp_nonpos T e K hK_block hK_nonneg σ τ
      have hr := reducedTreeMatrix_eq_fockInner T params e K hK_block σ τ
      have hhub' : 0 < -hubbardTreeMatrix T params e σ τ := by simpa [Matrix.neg_apply] using hhub
      linarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hτ0).resolve_left
      (mul_pos (mul_pos hnegH (hv_pos σ)) (hv_pos τ)).ne'))
  obtain ⟨σ₀⟩ := (inferInstance : Nonempty (TreePerm T e)); let c : ℝ := w σ₀ / v σ₀
  have hw_eq : ∀ σ : TreePerm T e, w σ = c * v σ := fun σ ↦ (div_eq_iff (hv_pos σ).ne').mp (by
    induction treeHopStep_reflTransGen T e σ₀ σ with
    | refl => rfl
    | @tail _ _ _ hstep ih => exact (hstep_eq hstep).symm.trans ih)
  have hφ_c : φ = c • ψ_tree := by
    rw [hφ_exp]; simp_rw [hw_eq, mul_smul, ← Finset.smul_sum]; rfl
  exact ⟨c, fun h ↦ hφ0 (by rw [hφ_c, h, zero_smul]), hφ_c⟩

private lemma hubbardOp_mem_sectorSubspace' (T : SubgraphTree G N) (params : HubbardParams G)
    (κ : Fin T.numSubgraphs → Fin N → ℕ) {x : FockSpace V N} (hx : x ∈ SectorSubspace T κ) :
    hubbardOp G params x ∈ SectorSubspace T κ := by
  classical
  refine Submodule.span_induction (p := fun x _ ↦ hubbardOp G params x ∈ SectorSubspace T κ)
    ?_ (by simp) (fun _ _ _ _ h1 h2 ↦ by rw [map_add]; exact Submodule.add_mem _ h1 h2)
    (fun r _ _ h1 ↦ by rw [map_smul]; exact Submodule.smul_mem _ r h1) hx
  rintro _ ⟨c, hκ, rfl⟩; rw [hubbardOp_def, LinearMap.add_apply]
  refine Submodule.add_mem _ ?_ ?_
  · rw [totalHoppingOp_def, LinearMap.smul_apply, LinearMap.sum_apply]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun u _ ↦ ?_)
    rw [LinearMap.sum_apply]; refine Submodule.sum_mem _ fun w _ ↦ ?_
    split_ifs with hadj
    · rw [projHoppingOp_fockBasis_singleHole params.t (G.ne_of_adj hadj) c]
      split_ifs with h1 h2
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨c.hop _ h1, fun s d ↦ by
          rw [treeBlockFlavorCount_hop T (h1 ▸ hadj) _ h1, hκ s d], rfl⟩)
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨c.hop _ h2, fun s d ↦ by
          rw [treeBlockFlavorCount_hop T (h2 ▸ hadj.symm) _ h2, hκ s d], rfl⟩)
      · exact Submodule.zero_mem _
    · exact Submodule.zero_mem _
  · dsimp only [LinearMap.comp_apply]; have hsingle := c.isSingleHoleConfig_toModeSet.1
    rw [gutzwillerProj_fockBasis, ite_eq_left hsingle, densityInteractionOp_fockBasis,
      map_smul, gutzwillerProj_fockBasis, ite_eq_left hsingle]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, hκ, rfl⟩)

private lemma reduced_sector_var_ind (T : SubgraphTree G N) (params : HubbardParams G)
    (K : V → V → V → ℝ)
    (hK_block : ∀ {i j k : V}, G.Adj i j → G.Adj j k → i ≠ k → K i j k ≠ 0 →
      ∃ s : Fin T.numSubgraphs, i ∈ T.block s ∧ j ∈ T.block s ∧ k ∈ T.block s)
    (e : Fin (N * T.numSubgraphs + 1) ≃o V) (E₀ : ℝ) (A : Fin (N * T.numSubgraphs + 1) → ℝ)
    (ψ_tree : FockSpace V N) (hψ_eq : (∑ i, A i • flavorSingletCovering T e i) = ψ_tree)
    (hbal_var : ∀ φ ∈ TreeBalancedSubspace T,
      E₀ * fockInner φ φ ≤ fockInner φ (reducedTreeOp G params K φ) ∧
      (φ ≠ 0 → E₀ * fockInner φ φ = fockInner φ (reducedTreeOp G params K φ) →
        ∃ c : ℝ, c ≠ 0 ∧ φ = c • ψ_tree)) :
    let κ_bal : Fin T.numSubgraphs → Fin N → Fin (N + 1) := fun _ _ ↦
      ⟨1, by have := T.two_le_flavors; omega⟩
    ∀ (M : ℕ) (κ : Fin T.numSubgraphs → Fin N → Fin (N + 1)),
      (∑ s : Fin T.numSubgraphs, ∑ a : Fin N, (κ s a).val ^ 2) = M →
      ∀ φ ∈ SectorSubspace T (fun s a ↦ (κ s a).val),
        E₀ * fockInner φ φ ≤ fockInner φ (reducedTreeOp G params K φ) ∧
        (φ ≠ 0 → E₀ * fockInner φ φ = fockInner φ (reducedTreeOp G params K φ) →
          κ = κ_bal ∧ ∃ c : ℝ, c ≠ 0 ∧ φ = c • ψ_tree) := by
  classical
  intro κ_bal M; induction M using Nat.strong_induction_on with
  | ind M ih =>
    intro κ hM φ hφ; by_cases hκ_bal : κ = κ_bal
    · subst hκ_bal
      have hbal : φ ∈ TreeBalancedSubspace T := (Submodule.span_le.mpr (by
        rintro _ ⟨c, hκ, rfl⟩
        exact Submodule.subset_span ⟨c, (isTreeBalancedConfig_iff_count T c).mpr hκ, rfl⟩)) hφ
      obtain ⟨hle, heq⟩ := hbal_var φ hbal; exact ⟨hle, fun hφ0 h0 ↦ ⟨rfl, heq hφ0 h0⟩⟩
    · by_cases hφ0 : φ = 0
      · subst hφ0; simp
      · obtain ⟨c₀, hc₀⟩ : ∃ c : SingleHoleState V N,
            ∀ s a, treeBlockFlavorCount T c s a = (κ s a).val := by
          by_contra hnone; push Not at hnone
          rw [SectorSubspace_def, show {fockBasis c.toModeSet | (c : SingleHoleState V N)
            (_ : ∀ s a, treeBlockFlavorCount T c s a = (κ s a).val)} = ∅ from
              Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨c, hc, _⟩ ↦ by
                obtain ⟨s, a, hsa⟩ := hnone c; exact hsa (hc s a),
            Submodule.span_empty, Submodule.mem_bot] at hφ; exact hφ0 hφ
        obtain ⟨s₀, a₀, ha₀⟩ : ∃ s₀ a₀, (κ s₀ a₀).val ≠ 1 := by
          by_contra hall; push Not at hall
          exact hκ_bal (funext fun s ↦ funext fun a ↦ Fin.ext (hall s a))
        have hsum := treeBlockFlavorCount_sum T c₀ s₀; simp_rw [hc₀ s₀] at hsum
        obtain ⟨a, ha0⟩ : ∃ a : Fin N, (κ s₀ a).val = 0 := by
          by_contra hall; push Not at hall
          have hlt := Finset.sum_lt_sum (f := fun _ : Fin N ↦ 1) (g := fun a ↦ (κ s₀ a).val)
            (fun a _ ↦ Nat.pos_of_ne_zero (hall a))
            ⟨a₀, Finset.mem_univ a₀, lt_of_le_of_ne (Nat.pos_of_ne_zero (hall a₀)) ha₀.symm⟩
          simp [hsum] at hlt
        obtain ⟨b, hb2⟩ : ∃ b : Fin N, 2 ≤ (κ s₀ b).val := by
          by_contra hall2; push Not at hall2
          have hle : ∑ b : Fin N, (κ s₀ b).val ≤ (Finset.univ.erase a : Finset (Fin N)).card := by
            rw [← Finset.insert_erase (Finset.mem_univ a),
              Finset.sum_insert (Finset.notMem_erase a _), ha0, zero_add]
            exact (Finset.sum_le_sum (g := fun _ : Fin N ↦ 1) fun b _ ↦ by
              have := hall2 b; omega).trans (by simp)
          rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
            Fintype.card_fin] at hle; have := Fin.pos a; omega
        have hab : a ≠ b := fun h ↦ by subst h; omega
        let κ' : Fin T.numSubgraphs → Fin N → Fin (N + 1) := fun s d ↦
          if s = s₀ ∧ d = a then ⟨1, by have := T.two_le_flavors; omega⟩
          else if s = s₀ ∧ d = b then ⟨(κ s d).val - 1, by omega⟩ else κ s d
        have hκ'_val : (fun s d ↦ (κ' s d).val) = fun s d ↦ if s = s₀ ∧ d = a then (κ s d).val + 1
            else if s = s₀ ∧ d = b then (κ s d).val - 1 else (κ s d).val := by
          ext s d; dsimp only [κ']; split_ifs with h1 _ <;> [rw [h1.1, h1.2, ha0]; rfl; rfl]
        have hraise_mem : ∀ x ∈ SectorSubspace T (fun s d ↦ (κ s d).val),
            treeFlavorRaiseLower T s₀ a b x ∈ SectorSubspace T (fun s d ↦ (κ' s d).val) ∧
              treeFlavorRaiseLower T s₀ b a (treeFlavorRaiseLower T s₀ a b x) =
                ((κ s₀ b).val : ℝ) • x := by
          intro x hx; rw [hκ'_val]
          refine Submodule.span_induction ?_ (by simp)
            (fun _ _ _ _ h1 h2 ↦ ⟨by rw [map_add]; exact Submodule.add_mem _ h1.1 h2.1,
              by rw [map_add, map_add, h1.2, h2.2, smul_add]⟩)
            (fun r _ _ h1 ↦ ⟨by rw [map_smul]; exact Submodule.smul_mem _ r h1.1,
              by rw [map_smul, map_smul, h1.2, smul_comm]⟩) hx
          rintro _ ⟨c, hκ, rfl⟩
          have hno_a : ∀ w ∈ T.nMer c.hole s₀, c.occ w ≠ some a := fun w hwn hwa ↦ by
            have hpos : 0 < ((T.nMer c.hole s₀).filter fun w ↦ c.occ w = some a).card :=
              Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hwn, hwa⟩⟩
            change 0 < treeBlockFlavorCount T c s₀ a at hpos
            have hka : treeBlockFlavorCount T c s₀ a = (κ s₀ a).val := hκ s₀ a
            rw [hka, ha0] at hpos; omega
          have hrl_eq : treeFlavorRaiseLower T s₀ a b (fockBasis c.toModeSet) =
              ∑ v ∈ T.nMer c.hole s₀, if hv : c.occ v = some b then
                fockBasis (c.setFlavor (c.ne_hole_of_occ_eq_some hv) a).toModeSet else 0 := by
            rw [treeFlavorRaiseLower_eq_blockFlavorOp_on_singleHole, blockFlavorOp_def,
              LinearMap.sum_apply]
            refine Finset.sum_congr rfl fun v _ ↦ createOp_annihilateOp_same_site c v hab
          refine ⟨?_, ?_⟩
          · rw [hrl_eq]; refine Submodule.sum_mem _ fun v hv_nmer ↦ ?_
            split_ifs with hvb
            · refine Submodule.subset_span
                ⟨c.setFlavor (c.ne_hole_of_occ_eq_some hvb) a, fun s d ↦ ?_, rfl⟩
              have hκsd : treeBlockFlavorCount T c s d = (κ s d).val := hκ s d
              dsimp only; rw [← hκsd]; let cv := c.setFlavor (c.ne_hole_of_occ_eq_some hvb) a
              have hcv_hole : cv.hole = c.hole := SingleHoleState.hole_setFlavor c _ a
              by_cases hs : s = s₀
              · subst hs
                have hsp : ∀ st : SingleHoleState V N, st.hole = c.hole →
                    treeBlockFlavorCount T st s d = (if st.occ v = some d then 1 else 0) +
                      (((T.nMer c.hole s).erase v).filter (fun w ↦ st.occ w = some d)).card :=
                  fun st hst ↦ by
                    change ((T.nMer st.hole s).filter _).card = _
                    rw [hst, ← Finset.insert_erase hv_nmer, Finset.filter_insert]
                    split_ifs <;> simp [add_comm]
                have hrest : (((T.nMer c.hole s).erase v).filter (fun w ↦ cv.occ w = some d)).card =
                    (((T.nMer c.hole s).erase v).filter (fun w ↦ c.occ w = some d)).card := by
                  congr 1; ext w; simp only [Finset.mem_filter, Finset.mem_erase]
                  exact and_congr_right fun h ↦ by rw [SingleHoleState.occ_setFlavor_of_ne c _ h.1]
                rw [hsp cv hcv_hole, hsp c rfl, hrest, SingleHoleState.occ_setFlavor_self, hvb]
                by_cases hda : d = a <;> by_cases hdb : d = b <;>
                  simp [hda, hdb, hab, Ne.symm, add_comm]
              · change ((T.nMer cv.hole s).filter _).card = _
                rw [hcv_hole, ite_eq_right (fun h ↦ hs h.1), ite_eq_right (fun h ↦ hs h.1)]
                change _ = ((T.nMer c.hole s).filter _).card; congr 1; ext w
                simp only [Finset.mem_filter]; exact and_congr_right fun hwn ↦ by
                  rw [SingleHoleState.occ_setFlavor_of_ne c _ fun h ↦ by
                    subst h; exact Finset.disjoint_left.mp (T.disjoint_nMer c.hole hs) hwn hv_nmer]
            · exact Submodule.zero_mem _
          · rw [hrl_eq, map_sum]
            have hterm : ∀ v ∈ T.nMer c.hole s₀, treeFlavorRaiseLower T s₀ b a
                (if hv : c.occ v = some b then
                  fockBasis (c.setFlavor (c.ne_hole_of_occ_eq_some hv) a).toModeSet else 0) =
                if c.occ v = some b then fockBasis c.toModeSet else 0 := fun v hv_nmer ↦ by
              by_cases hvb : c.occ v = some b
              · rw [dite_eq_left hvb, ite_eq_left hvb]
                set cv := c.setFlavor (c.ne_hole_of_occ_eq_some hvb) a
                rw [treeFlavorRaiseLower_eq_blockFlavorOp_on_singleHole, blockFlavorOp_def,
                  LinearMap.sum_apply, SingleHoleState.hole_setFlavor,
                  ← Finset.insert_erase hv_nmer, Finset.sum_insert (Finset.notMem_erase v _),
                  LinearMap.comp_apply, createOp_annihilateOp_same_site cv v hab.symm,
                  dite_eq_left (SingleHoleState.occ_setFlavor_self c _ a),
                  Finset.sum_eq_zero (fun w hw_er ↦ by
                    rw [LinearMap.comp_apply, createOp_annihilateOp_same_site cv w hab.symm,
                      dite_eq_right (by
                        rw [SingleHoleState.occ_setFlavor_of_ne c _ (Finset.mem_erase.mp hw_er).1]
                        exact hno_a w (Finset.mem_of_mem_erase hw_er))]), add_zero]
                congr 2; ext w; by_cases hwv : w = v
                · subst hwv; rw [SingleHoleState.occ_setFlavor_self, hvb]
                · rw [SingleHoleState.occ_setFlavor_of_ne cv _ hwv,
                    SingleHoleState.occ_setFlavor_of_ne c _ hwv]
              · rw [dite_eq_right hvb, ite_eq_right hvb, map_zero]
            rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const,
              ← Nat.cast_smul_eq_nsmul ℝ, show ((T.nMer c.hole s₀).filter _).card =
                (κ s₀ b).val from hκ s₀ b]
        let φ' := treeFlavorRaiseLower T s₀ a b φ
        obtain ⟨hφ'_mem, hstep⟩ := hraise_mem φ hφ
        have hκb_pos : (0 : ℝ) < ((κ s₀ b).val : ℝ) := Nat.cast_pos.mpr (by omega)
        have hφ'_ne : φ' ≠ 0 := fun h0 ↦ by
          have h0' : treeFlavorRaiseLower T s₀ a b φ = 0 := h0
          rw [h0', map_zero] at hstep
          exact hφ0 ((smul_eq_zero.mp hstep.symm).resolve_left hκb_pos.ne')
        have hM'_lt : (∑ s : Fin T.numSubgraphs, ∑ d : Fin N, (κ' s d).val ^ 2) < M := by
          rw [← hM]
          have hlt₀ : ∑ d : Fin N, (κ' s₀ d).val ^ 2 < ∑ d : Fin N, (κ s₀ d).val ^ 2 := by
            have hb_er : b ∈ Finset.univ.erase a :=
              Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
            have hrest : ∑ d ∈ (Finset.univ.erase a).erase b, (κ' s₀ d).val ^ 2 =
                ∑ d ∈ (Finset.univ.erase a).erase b, (κ s₀ d).val ^ 2 :=
              Finset.sum_congr rfl fun d hd ↦ congr_arg (· ^ 2) (by
                have hda : d ≠ a := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hd)).1
                have hdb : d ≠ b := (Finset.mem_erase.mp hd).1
                simp [κ', hda, hdb])
            rw [← Finset.insert_erase (Finset.mem_univ a),
              Finset.sum_insert (Finset.notMem_erase a _),
              Finset.sum_insert (Finset.notMem_erase a _), ← Finset.insert_erase hb_er,
              Finset.sum_insert (Finset.notMem_erase b _),
              Finset.sum_insert (Finset.notMem_erase b _), hrest, ha0]
            simp only [κ', and_self, ↓reduceIte, hab.symm, and_false]
            have hk : 1 ≤ (κ s₀ b).val := by omega
            have hk2 : (2 : ℤ) ≤ (κ s₀ b).val := Nat.cast_le.mpr hb2; zify [hk]; nlinarith
          exact Finset.sum_lt_sum (fun s _ ↦ by
            by_cases hs : s = s₀
            · subst hs; exact hlt₀.le
            · exact le_of_eq (Finset.sum_congr rfl fun d _ ↦ by simp [κ', hs]))
            ⟨s₀, Finset.mem_univ s₀, hlt₀⟩
        obtain ⟨hle', heq'⟩ := ih _ hM'_lt κ' rfl φ' hφ'_mem
        have hsec_le : ∀ (κ₁ : Fin T.numSubgraphs → Fin N → ℕ) {x : FockSpace V N},
            x ∈ SectorSubspace T κ₁ → x ∈ SingleHoleSubspace (V := V) (N := N) := fun _ _ hx ↦
          (Submodule.span_le.mpr (by
            rintro _ ⟨c, _, rfl⟩
            exact Submodule.subset_span ⟨c.toModeSet, c.isSingleHoleConfig_toModeSet, rfl⟩)) hx
        have hφ_s := hsec_le _ hφ
        have hφ'_s := hsec_le _ hφ'_mem
        have hnorm' : fockInner φ' φ' = ((κ s₀ b).val : ℝ) * fockInner φ φ := by
          rw [fockInner_treeFlavorRaiseLower T s₀ hab hφ_s hφ'_s, hstep, fockInner_smul_right]
        have hRmem : reducedTreeOp G params K φ' ∈ SectorSubspace T (fun s d ↦ (κ' s d).val) := by
          rw [reducedTreeOp_def, LinearMap.add_apply]
          exact Submodule.add_mem _ (hubbardOp_mem_sectorSubspace' T params _ hφ'_mem)
            (totalSingletHoppingOp_mem_sectorSubspace T K hK_block _ hφ'_mem)
        have hexp' : fockInner φ' (reducedTreeOp G params K φ') =
            ((κ s₀ b).val : ℝ) * fockInner φ (reducedTreeOp G params K φ) := by
          rw [fockInner_treeFlavorRaiseLower T s₀ hab hφ_s (hsec_le _ hRmem),
            treeFlavorRaiseLower_comm_reducedTreeOp_singleHole T params K hK_block s₀ hab.symm
              hφ'_s,
            hstep, map_smul, fockInner_smul_right]
        rw [hnorm', hexp'] at hle'; refine ⟨by nlinarith, fun _ h0 ↦ ?_⟩
        obtain ⟨_, c, _, hφ'c⟩ := heq' hφ'_ne (by
          rw [hnorm', hexp', ← mul_assoc, mul_comm E₀, mul_assoc, h0])
        have hann : treeFlavorRaiseLower T s₀ b a φ' = 0 := by
          rw [hφ'c, map_smul, ← hψ_eq, map_sum, Finset.sum_eq_zero fun i _ ↦ by
            rw [map_smul, treeFlavorRaiseLower_flavorSingletCovering_eq_zero T e i s₀ hab.symm,
              smul_zero], smul_zero]
        rw [hstep] at hann; exact absurd ((smul_eq_zero.mp hann).resolve_left hκb_pos.ne') hφ0

private lemma span_singleHole_eq' {p : FockSpace V N → Prop} (hp0 : p 0)
    (hpadd : ∀ x y, p x → p y → p (x + y)) (hpsmul : ∀ (r : ℝ) x, p x → p (r • x))
    (hpbasis : ∀ c : SingleHoleState V N, p (fockBasis c.toModeSet))
    {ψ : FockSpace V N} (hψ : ψ ∈ SingleHoleSubspace (V := V) (N := N)) : p ψ :=
  Submodule.span_induction (fun _ ⟨_, hS', heq⟩ ↦ heq ▸ by
    obtain ⟨c, rfl, _⟩ := existsUnique_singleHoleState_of_isSingleHoleConfig hS'; exact hpbasis c)
    hp0 (fun _ _ _ _ hx hy ↦ hpadd _ _ hx hy) (fun r _ _ hx ↦ hpsmul r _ hx) hψ

/-- **Reduced subgraph-tree $t$-$J$ ground-state theorem** (Section IV, Proof of Corollary 2):
for `reducedTreeOp G params K = hubbardOp G params + totalSingletHoppingOp G K` on a subgraph tree
`T`, where `K` acts only within single subgraph blocks (`hK_block`), satisfies `0 ≤ K i j k` along
length-2 walks (`hK_nonneg`), and is reversal symmetric (`K i j k = K k j i`), the ground state in
`SingleHoleSubspace` is unique and is a strictly positive superposition `∑ i, A i • |i, FSC⟩` of
`SU(N)` flavor-singlet covering states. -/
theorem reducedTree_ground_state_fsc (T : SubgraphTree G N) (params : HubbardParams G)
    (K : V → V → V → ℝ)
    (hK_block : ∀ {i j k : V}, G.Adj i j → G.Adj j k → i ≠ k → K i j k ≠ 0 →
      ∃ s : Fin T.numSubgraphs, i ∈ T.block s ∧ j ∈ T.block s ∧ k ∈ T.block s)
    (hK_nonneg : ∀ {i j k : V}, G.Adj i j → G.Adj j k → i ≠ k → 0 ≤ K i j k)
    (hK_symm : ∀ i j k : V, K i j k = K k j i)
    (e : Fin (N * T.numSubgraphs + 1) ≃o V) :
    ∃ (E₀ : ℝ) (A : Fin (N * T.numSubgraphs + 1) → ℝ),
      (∀ i, 0 < A i) ∧
      (let ψ₀ := ∑ i, A i • flavorSingletCovering T e i
       ψ₀ ∈ TreeBalancedSubspace T ∧
       ψ₀ ∈ SingleHoleSubspace ∧
       ψ₀ ≠ 0 ∧
       reducedTreeOp G params K ψ₀ = E₀ • ψ₀ ∧
       (∀ ψ ∈ SingleHoleSubspace (V := V) (N := N),
         E₀ * fockInner ψ ψ ≤ fockInner ψ (reducedTreeOp G params K ψ)) ∧
       (∀ ψ ∈ SingleHoleSubspace (V := V) (N := N),
         E₀ * fockInner ψ ψ = fockInner ψ (reducedTreeOp G params K ψ) →
           ∃ c : ℝ, ψ = c • ψ₀) ∧
       (∀ ψ ∈ SingleHoleSubspace (V := V) (N := N),
         reducedTreeOp G params K ψ = E₀ • ψ → ∃ c : ℝ, ψ = c • ψ₀)) := by
  classical
  have hN : 0 < N := Nat.lt_of_lt_of_le (by omega) T.two_le_flavors
  have hMetz := neg_reducedTreeMatrix_isMetzler T params e K hK_block hK_nonneg
  have hIrr := neg_reducedTreeMatrix_isBlockIrreducible T params e K hK_block hK_nonneg
  obtain ⟨_, _, v, hv_pos, hv_eig, _⟩ :=
    hMetz.exists_pos_mulVec_eq_smul_spectralBound_of_isBlockIrreducible hIrr
  let E₀ : ℝ := -(-reducedTreeMatrix T params e K hK_block).spectralBound
  have hHv : reducedTreeMatrix T params e K hK_block *ᵥ v = E₀ • v := by
    simpa [E₀, Matrix.neg_mulVec, neg_smul] using congr_arg Neg.neg hv_eig
  have hex_hole : ∀ i : Fin (N * T.numSubgraphs + 1), ∃ σ : TreePerm T e, σ.1 i = 0 := fun i ↦ by
    obtain ⟨τ₀⟩ := (inferInstance : Nonempty (TreePerm T e))
    obtain ⟨p⟩ := T.incidence_isTree.connected (Sum.inr (e (τ₀.1.symm 0))) (Sum.inr (e i))
    obtain ⟨τ₁, _, hτ₁0, _⟩ := treeHopStep_walk_hole p rfl
    exact ⟨τ₁, by rw [← e.injective hτ₁0, τ₁.1.apply_symm_apply]⟩
  have hv_hole_eq : ∀ (i : Fin (N * T.numSubgraphs + 1)) (σ₁ σ₂ : TreePerm T e),
      σ₁.1 i = 0 → σ₂.1 i = 0 → v σ₁ = v σ₂ := fun i σ₁ σ₂ h1 h2 ↦ by
    have h1s : σ₁.1.symm 0 = i := (Equiv.symm_apply_eq _).mpr h1.symm
    have h2s : σ₂.1.symm 0 = i := (Equiv.symm_apply_eq _).mpr h2.symm
    have hnm : ∀ s, T.nMer (e (σ₁.1.symm 0)) s = T.nMer (e (σ₂.1.symm 0)) s := fun s ↦ by
      rw [h1s, h2s]
    let eNmer (s : Fin T.numSubgraphs) :
        T.nMer (e (σ₁.1.symm 0)) s ≃ T.nMer (e (σ₂.1.symm 0)) s :=
      ⟨fun x ↦ ⟨x.1, hnm s ▸ x.2⟩, fun x ↦ ⟨x.1, (hnm s).symm ▸ x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    let p : Fin T.numSubgraphs → Equiv.Perm (Fin N) := fun s ↦
      (blockEquivOfTreePerm T e σ₁ s).trans ((eNmer s).trans (blockEquivOfTreePerm T e σ₂ s).symm)
    have hp : actTreePerm T e hN p σ₁ = σ₂ := Subtype.ext (Equiv.symm_bijective.injective
        (Equiv.ext fun j ↦ by
      obtain ⟨u, rfl⟩ := (treeIdxEquiv N T.numSubgraphs hN).surjective j
      rcases u with ⟨⟩ | ⟨s, a⟩
      · rw [treeIdxEquiv_inl, actTreePerm_coe, Equiv.Perm.mul_def, Equiv.symm_trans_apply,
          (Equiv.symm_apply_eq _).mpr (multiBlockFlavorPerm_zero T hN p).symm, h1s, h2s]
      · have hmp : (multiBlockFlavorPerm T hN p).symm (treeParticleIdx s a) =
            treeParticleIdx s ((p s).symm a) := (Equiv.symm_apply_eq _).mpr (by
          rw [multiBlockFlavorPerm_particle, Equiv.apply_symm_apply])
        rw [treeIdxEquiv_inr, actTreePerm_coe, Equiv.Perm.mul_def, Equiv.symm_trans_apply, hmp]
        have h1v := congr_arg Subtype.val ((blockEquivOfTreePerm T e σ₁ s).apply_symm_apply
          ((eNmer s).symm (blockEquivOfTreePerm T e σ₂ s a)))
        change (blockEquivOfTreePerm T e σ₁ s ((p s).symm a)).1 = _ at h1v
        rw [blockEquivOfTreePerm_apply] at h1v
        exact e.injective (h1v.trans (blockEquivOfTreePerm_apply T e σ₂ s a))))
    let ep : TreePerm T e ≃ TreePerm T e := Equiv.ofBijective _ (actTreePerm_bijective T e hN p)
    have hw_eig : (-reducedTreeMatrix T params e K hK_block) *ᵥ (v ∘ ep) =
        (-reducedTreeMatrix T params e K hK_block).spectralBound • (v ∘ ep) := by
      ext σ'; simp only [Matrix.mulVec, dotProduct, Matrix.neg_apply, Pi.smul_apply, smul_eq_mul,
        Function.comp_apply]
      rw [Finset.sum_congr rfl (fun τ _ ↦ by
          change -(reducedTreeMatrix T params e K hK_block σ' τ) * v (ep τ) =
            -(reducedTreeMatrix T params e K hK_block (ep σ') (ep τ)) * v (ep τ)
          rw [show ep σ' = actTreePerm T e hN p σ' from rfl,
            show ep τ = actTreePerm T e hN p τ from rfl,
            reducedTreeMatrix_actTreePerm T params e K hK_block hN p]),
        ep.sum_comp (fun τ ↦ -(reducedTreeMatrix T params e K hK_block (ep σ') τ) * v τ)]
      simpa [Matrix.mulVec, dotProduct] using congr_fun hv_eig (ep σ')
    obtain ⟨a, ha⟩ := hMetz.exists_pos_eq_smul_of_mulVec_eq_smul_of_isBlockIrreducible
      hIrr hv_pos hv_eig hw_eig
    have ha1 : a = 1 := mul_right_cancel₀
      (Finset.sum_pos (fun σ' _ ↦ hv_pos σ') Finset.univ_nonempty).ne' (by
        have hsum_a : (∑ σ' : TreePerm T e, v (ep σ')) = a * ∑ σ' : TreePerm T e, v σ' := by
          simp_rw [show ∀ σ', v (ep σ') = a * v σ' from fun σ' ↦ congr_fun ha σ',
            ← Finset.mul_sum]
        exact hsum_a.symm.trans ((ep.sum_comp v).trans (one_mul _).symm))
    have heq := congr_fun ha σ₁; dsimp [ep] at heq; rw [hp, ha1, one_mul] at heq; exact heq.symm
  let cHole : Fin (N * T.numSubgraphs + 1) → ℝ := fun i ↦ v (Classical.choose (hex_hole i))
  have hcHole_eq : ∀ i (σ : TreePerm T e), σ.1 i = 0 → v σ = cHole i := fun i σ hσ ↦
    hv_hole_eq i σ (Classical.choose (hex_hole i)) hσ (Classical.choose_spec (hex_hole i))
  let fac : ℝ := Real.sqrt ((Nat.factorial N : ℝ) ^ T.numSubgraphs)
  have hfac_pos : 0 < fac := Real.sqrt_pos.mpr (pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos N)) _)
  let A : Fin (N * T.numSubgraphs + 1) → ℝ := fun i ↦ cHole i * fac
  let ψ_tree : FockSpace V N :=
    ∑ σ : TreePerm T e, v σ • signedPermState e (treeFlavor N T.numSubgraphs) σ.1
  have hψ_eq : (∑ i, A i • flavorSingletCovering T e i) = ψ_tree := by
    have hterm : ∀ i : Fin (N * T.numSubgraphs + 1), A i • flavorSingletCovering T e i =
        ∑ σ : TreePerm T e, if σ.1 i = 0 then
          v σ • signedPermState e (treeFlavor N T.numSubgraphs) σ.1 else 0 := fun i ↦ by
      rw [flavorSingletCovering_def, smul_smul, show A i * fac⁻¹ = cHole i by
        simp only [A]; rw [mul_assoc, mul_inv_cancel₀ hfac_pos.ne', mul_one], Finset.smul_sum]
      simp_rw [smul_ite, smul_zero, ite_and]
      rw [← Finset.sum_filter (p := fun σ ↦ IsTreeBlockBalanced T e σ),
        Finset.sum_subtype (Finset.univ.filter (fun σ ↦ IsTreeBlockBalanced T e σ))
          (p := IsTreeBlockBalanced T e)
          (fun _ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and]) (fun σ ↦
            if σ i = 0 then cHole i • signedPermState e (treeFlavor N T.numSubgraphs) σ else 0)]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      by_cases hσi : σ.1 i = 0
      · rw [ite_eq_left hσi, ite_eq_left hσi, hcHole_eq i σ hσi]
      · rw [ite_eq_right hσi, ite_eq_right hσi]
    simp_rw [hterm]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Finset.sum_eq_single (σ.1.symm 0)
      (fun i _ hne ↦ ite_eq_right fun h ↦ hne ((Equiv.symm_apply_eq _).mpr h.symm).symm)
      (fun hnot ↦ absurd (Finset.mem_univ _) hnot), ite_eq_left (σ.1.apply_symm_apply 0)]
  have hψ_bal : ψ_tree ∈ TreeBalancedSubspace T := Submodule.sum_mem _ fun σ _ ↦ by
    rw [signedPermState_def, smul_smul]; exact Submodule.smul_mem _ _
      (Submodule.subset_span ⟨_, isTreeBalancedConfig_permSingleHoleState T e σ, rfl⟩)
  have hψ_ne : ψ_tree ≠ 0 := fun h0 ↦ by
    obtain ⟨σ₀⟩ := (inferInstance : Nonempty (TreePerm T e))
    have hfin := congr_arg
      (fun x ↦ fockInner (signedPermState e (treeFlavor N T.numSubgraphs) σ₀.1) x) h0
    rw [fockInner_zero_right, fockInner_sum_right, Finset.sum_eq_single σ₀ (fun τ _ hne ↦ by
        rw [fockInner_smul_right, fockInner_signedPermState T e σ₀ τ,
          ite_eq_right hne.symm, mul_zero]) (fun hnot ↦ absurd (Finset.mem_univ σ₀) hnot),
      fockInner_smul_right, fockInner_signedPermState T e σ₀ σ₀, ite_eq_left rfl, mul_one] at hfin
    exact (hv_pos σ₀).ne' hfin
  have hψ_eig : reducedTreeOp G params K ψ_tree = E₀ • ψ_tree := by
    have hbasis_act : ∀ τ : TreePerm T e,
        reducedTreeOp G params K (signedPermState e (treeFlavor N T.numSubgraphs) τ.1) =
          ∑ ρ : TreePerm T e, reducedTreeMatrix T params e K hK_block ρ τ •
            signedPermState e (treeFlavor N T.numSubgraphs) ρ.1 := fun τ ↦ by
      have h1 := (congr_arg Subtype.val ((treeBalancedBasis T e).sum_repr
        (((reducedTreeOp G params K).restrict fun _ hψ ↦
          Submodule.add_mem _ (hubbardOp_mem_treeBalancedSubspace T params hψ)
            (totalSingletHoppingOp_mem_treeBalancedSubspace T e K hK_block hψ))
          (treeBalancedBasis T e τ)))).trans
        (congr_arg (reducedTreeOp G params K) (treeBalancedBasis_apply T e τ))
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, treeBalancedBasis_apply] at h1
      rw [← h1]; exact Finset.sum_congr rfl fun ρ _ ↦ by
        rw [reducedTreeMatrix, LinearMap.toMatrix_apply]
    simp only [ψ_tree, map_sum, map_smul, hbasis_act, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    rw [← Finset.sum_smul, mul_comm E₀]; have h := congr_fun hHv ρ
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h
    rw [show (∑ σ : TreePerm T e, v σ * reducedTreeMatrix T params e K hK_block ρ σ) = v ρ * E₀ by
      simpa [mul_comm] using h]
  have hsector_ind := reduced_sector_var_ind T params K hK_block e E₀ A ψ_tree hψ_eq
    (reducedTree_balanced_var T params K e hK_block hK_nonneg hK_symm hv_pos hHv)
  let κ_bal : Fin T.numSubgraphs → Fin N → Fin (N + 1) := fun _ _ ↦
    ⟨1, by have := T.two_le_flavors; omega⟩
  have hdecomp : ∀ {ψ : FockSpace V N}, ψ ∈ SingleHoleSubspace →
      let φ : (Fin T.numSubgraphs → Fin N → Fin (N + 1)) → FockSpace V N := fun κ ↦
        sectorProj T (fun s a ↦ (κ s a).val) ψ
      ψ = ∑ κ, φ κ ∧ fockInner ψ ψ = ∑ κ, fockInner (φ κ) (φ κ) ∧
        fockInner ψ (reducedTreeOp G params K ψ) =
          ∑ κ, fockInner (φ κ) (reducedTreeOp G params K (φ κ)) := by
    intro ψ hψ φ
    have hsum : (∑ κ : Fin T.numSubgraphs → Fin N → Fin (N + 1), φ κ) = ψ :=
      span_singleHole_eq' (p := fun x ↦ (∑ κ : Fin T.numSubgraphs → Fin N → Fin (N + 1),
          sectorProj T (fun s a ↦ (κ s a).val) x) = x) (by simp)
        (fun _ _ hx hy ↦ by simp_rw [map_add, Finset.sum_add_distrib, hx, hy])
        (fun r _ hx ↦ by simp_rw [map_smul, ← Finset.smul_sum, hx]) (fun c ↦ by
          let κ₀ : Fin T.numSubgraphs → Fin N → Fin (N + 1) := fun s a ↦
            ⟨treeBlockFlavorCount T c s a,
              Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq (T.card_nMer c.hole s))⟩
          rw [Finset.sum_eq_single κ₀ (fun κ _ hne ↦ (sectorProj_fockBasis_singleHole _ _ _).trans
              (ite_eq_right fun h ↦ hne (funext fun s ↦ funext fun a ↦ Fin.ext (h s a).symm)))
            (fun hnot ↦ absurd (Finset.mem_univ κ₀) hnot), sectorProj_fockBasis_singleHole]
          exact ite_eq_left fun _ _ ↦ rfl) hψ
    have hdiag : ∀ (f : (Fin T.numSubgraphs → Fin N → Fin (N + 1)) → FockSpace V N),
        (∀ κ, f κ ∈ SectorSubspace T (fun s a ↦ (κ s a).val)) →
        fockInner (∑ κ, φ κ) (∑ κ, f κ) = ∑ κ, fockInner (φ κ) (f κ) := fun f hf ↦ by
      rw [fockInner_sum_left]; refine Finset.sum_congr rfl fun κ₁ _ ↦ ?_
      rw [fockInner_sum_right]; refine Finset.sum_eq_single κ₁ (fun κ₂ _ hne ↦ ?_)
        (fun hnot ↦ absurd (Finset.mem_univ κ₁) hnot)
      have hsec : ∀ {x y : FockSpace V N}, x ∈ SectorSubspace T (fun s a ↦ (κ₁ s a).val) →
          y ∈ SectorSubspace T (fun s a ↦ (κ₂ s a).val) → fockInner x y = 0 := fun {x y} hx hy ↦
        Submodule.span_induction (p := fun x _ ↦ fockInner x y = 0) (fun x hx' ↦ by
            obtain ⟨c₁, hκ₁, rfl⟩ := hx'
            refine Submodule.span_induction (p := fun y _ ↦
                fockInner (fockBasis c₁.toModeSet) y = 0) (fun y hy' ↦ by
              obtain ⟨c₂, hκ₂, rfl⟩ := hy'
              rw [fockInner_fockBasis, ite_eq_right]; intro hset
              obtain rfl := c₁.toModeSet_injective hset
              exact hne (funext fun s ↦ funext fun a ↦ Fin.ext ((hκ₂ s a).symm.trans (hκ₁ s a))))
              (by simp) (fun _ _ _ _ h1 h2 ↦ by rw [fockInner_add_right, h1, h2, add_zero])
              (fun r _ _ h1 ↦ by rw [fockInner_smul_right, h1, mul_zero]) hy)
          (by simp) (fun _ _ _ _ h1 h2 ↦ by rw [fockInner_add_left, h1, h2, add_zero])
          (fun r _ _ h1 ↦ by rw [fockInner_smul_left, h1, mul_zero]) hx
      exact hsec (sectorProj_mem_sectorSubspace T _ ψ) (hf κ₂)
    refine ⟨hsum.symm, ?_, ?_⟩
    · conv_lhs => rw [← hsum]; exact hdiag φ (fun _ ↦ sectorProj_mem_sectorSubspace T _ ψ)
    · conv_lhs => rw [← hsum]; rw [map_sum]
      refine hdiag _ fun κ ↦ ?_
      rw [reducedTreeOp_def, LinearMap.add_apply]
      exact Submodule.add_mem _ (hubbardOp_mem_sectorSubspace' T params _
          (sectorProj_mem_sectorSubspace T _ ψ))
        (totalSingletHoppingOp_mem_sectorSubspace T K hK_block _
          (sectorProj_mem_sectorSubspace T _ ψ))
  have huniq_of_diff : ∀ {ψ : FockSpace V N}, ψ ∈ SingleHoleSubspace →
      (∑ κ : Fin T.numSubgraphs → Fin N → Fin (N + 1),
        (fockInner (sectorProj T (fun s a ↦ (κ s a).val) ψ)
          (reducedTreeOp G params K (sectorProj T (fun s a ↦ (κ s a).val) ψ)) -
          E₀ * fockInner (sectorProj T (fun s a ↦ (κ s a).val) ψ)
            (sectorProj T (fun s a ↦ (κ s a).val) ψ))) = 0 →
      ∃ c : ℝ, ψ = c • ψ_tree := fun {ψ} hψ hdiff ↦ by
    obtain ⟨hψ_dec, _, _⟩ := hdecomp hψ
    set φ : (Fin T.numSubgraphs → Fin N → Fin (N + 1)) → FockSpace V N := fun κ ↦
      sectorProj T (fun s a ↦ (κ s a).val) ψ
    have hterm_eq :
        ∀ κ, fockInner (φ κ) (reducedTreeOp G params K (φ κ)) - E₀ * fockInner (φ κ) (φ κ) = 0 :=
      fun κ ↦ (Finset.sum_eq_zero_iff_of_nonneg (fun κ' _ ↦
        sub_nonneg.mpr (hsector_ind _ κ' rfl (φ κ')
          (sectorProj_mem_sectorSubspace T _ ψ)).1)).mp hdiff κ (Finset.mem_univ κ)
    have hother0 : ∀ κ ≠ κ_bal, φ κ = 0 := fun κ hne ↦ by
      by_contra hφκ0
      exact hne ((hsector_ind _ κ rfl (φ κ) (sectorProj_mem_sectorSubspace T _ ψ)).2
        hφκ0 (sub_eq_zero.mp (hterm_eq κ)).symm).1
    rw [hψ_dec, Finset.sum_eq_single κ_bal (fun κ _ hne ↦ hother0 κ hne)
      (fun hnot ↦ absurd (Finset.mem_univ κ_bal) hnot)]
    by_cases hbal0 : φ κ_bal = 0
    · exact ⟨0, by rw [hbal0, zero_smul]⟩
    · obtain ⟨_, c, _, hc⟩ := (hsector_ind _ κ_bal rfl (φ κ_bal)
        (sectorProj_mem_sectorSubspace T _ ψ)).2 hbal0 (sub_eq_zero.mp (hterm_eq κ_bal)).symm
      exact ⟨c, hc⟩
  refine ⟨E₀, A, fun _ ↦ mul_pos (hv_pos _) hfac_pos, ?_⟩
  dsimp only; rw [hψ_eq]
  refine ⟨hψ_bal, TreeBalancedSubspace.le_singleHoleSubspace T hψ_bal, hψ_ne, hψ_eig, ?_, ?_, ?_⟩
  · intro ψ hψ; obtain ⟨_, hnorm_sum, hexp_sum⟩ := hdecomp hψ
    rw [hnorm_sum, hexp_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun κ _ ↦
      (hsector_ind _ κ rfl _ (sectorProj_mem_sectorSubspace T _ ψ)).1
  · intro ψ hψ heq; obtain ⟨_, hnorm_sum, hexp_sum⟩ := hdecomp hψ
    refine huniq_of_diff hψ ?_
    rw [Finset.sum_sub_distrib, ← hexp_sum, ← Finset.mul_sum, ← hnorm_sum, heq, sub_self]
  · intro ψ hψ heig; obtain ⟨_, hnorm_sum, hexp_sum⟩ := hdecomp hψ
    refine huniq_of_diff hψ ?_
    rw [Finset.sum_sub_distrib, ← hexp_sum, ← Finset.mul_sum, ← hnorm_sum, heig,
      fockInner_smul_right, sub_self]

end ReducedTreeOperators

end Papers.arxiv_2307_09500

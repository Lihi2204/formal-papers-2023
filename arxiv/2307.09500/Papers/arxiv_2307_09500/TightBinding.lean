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
public import Papers.arxiv_2307_09500.SingleSubgraph.GroundState
public import Papers.arxiv_2307_09500.SubgraphTree.GroundState

/-!
# Effective Tight-Binding Correspondence for Single-Hole Flavor-Singlet States

This module establishes the exact tight-binding equivalence when `params.Vpot = 0` on both a
single connected subgraph (Section II & Fig. 1(d)) and a subgraph tree `T : SubgraphTree G N`
(Section III & Fig. 3, Eqs. (14)–(15) of Kim and Katsura, `arXiv:2307.09500v1`):

1. **Single-subgraph tight-binding action**: proves that for `params.Vpot = 0`, `hubbardOp G params`
   acts on `{|i, FS⟩}` via `tightBindingMatrix G params.t e`.
2. **Orthonormality of `|i, FSC⟩` states**: proves `flavorSingletCovering_inner` (`δ_{ij}`) and
   `linearIndependent_flavorSingletCovering`.
3. **Subgraph-tree tight-binding correspondence**: proves that for `params.Vpot = 0`,
   `hubbardOp G params` acts on `{|i, FSC⟩}` via `tightBindingMatrix G params.t e`, shows
   `T`'s underlying graph `G` is connected (`SubgraphTree.graph_connected`), verifies that
   `-tightBindingMatrix G params.t e` is Metzler and block-irreducible, and equates the Hubbard
   ground-state energy `E₀` to `-(-tightBindingMatrix G params.t e).spectralBound`.

## Main declarations

* `tightBindingMatrix`, `tightBindingMatrix_def`, `tightBindingMatrix_apply`: effective single-hole
  tight-binding matrix `(T_{ij}) = (if G.Adj (e i) (e j) then -t (e i) (e j) else 0)`.
* `hubbardOp_flavorSingletState_of_Vpot_zero`, `hubbardOp_sum_flavorSingletState_of_Vpot_zero`:
  single-subgraph `|i, FS⟩` tight-binding identity when `Vpot = 0`.
* `flavorSingletCovering_inner`, `linearIndependent_flavorSingletCovering`: orthonormality and
  linear independence of `{|i, FSC⟩}`.
* `hubbardOp_flavorSingletCovering_of_Vpot_zero`, `SubgraphTree.graph_connected`,
  `neg_tightBindingMatrix_isMetzler`, `neg_tightBindingMatrix_isBlockIrreducible`,
  `subgraphTree_ground_energy_eq_tightBinding`: subgraph-tree tight-binding equivalence.

## Source correspondence

* `main.tex` (`arXiv:2307.09500v1`), Section
  (Fig. 1(d)) and Section  (Eqs. (14)–(15) and Fig. 3).

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2307_09500

section TightBindingMatrix

/-- Effective single-hole tight-binding hopping matrix on `Fin (M + 1)` with entries
`-t (e i) (e j)` on edges `G.Adj (e i) (e j)` and `0` elsewhere. -/
@[expose] noncomputable def tightBindingMatrix {V : Type*} [LE V] {M : ℕ} (G : SimpleGraph V)
    (t : V → V → ℝ) (e : Fin (M + 1) ≃o V) : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ :=
  Matrix.of fun i j ↦ @ite _ (G.Adj (e i) (e j)) (Classical.propDecidable _) (-t (e i) (e j)) 0

/-- Definitional expansion of `tightBindingMatrix`. -/
theorem tightBindingMatrix_def {V : Type*} [LE V] {M : ℕ} (G : SimpleGraph V) (t : V → V → ℝ)
    (e : Fin (M + 1) ≃o V) :
    tightBindingMatrix G t e =
      Matrix.of fun i j ↦
        @ite _ (G.Adj (e i) (e j)) (Classical.propDecidable _) (-t (e i) (e j)) 0 := rfl

/-- Entrywise evaluation of `tightBindingMatrix`. -/
@[simp]
theorem tightBindingMatrix_apply {V : Type*} [LE V] {M : ℕ} (G : SimpleGraph V) (t : V → V → ℝ)
    (e : Fin (M + 1) ≃o V) (i j : Fin (M + 1)) :
    tightBindingMatrix G t e i j =
      @ite _ (G.Adj (e i) (e j)) (Classical.propDecidable _) (-t (e i) (e j)) 0 := rfl

/-- Negated tight-binding matrix `-tightBindingMatrix G params.t e` is Metzler for any
`params : HubbardParams G`. -/
theorem neg_tightBindingMatrix_isMetzler {V : Type*} [LE V] {M : ℕ}
    (G : SimpleGraph V) (params : HubbardParams G) (e : Fin (M + 1) ≃o V) :
    (-tightBindingMatrix G params.t e).IsMetzler := by
  classical
  intro i j _
  rw [Matrix.neg_apply, tightBindingMatrix_apply]
  split_ifs with hadj
  · rw [neg_neg]; exact (params.t_pos hadj).le
  · simp

/-- If `G` is connected, `-tightBindingMatrix G params.t e` is block-irreducible. -/
theorem neg_tightBindingMatrix_isBlockIrreducible {V : Type*} [LE V] {M : ℕ}
    (G : SimpleGraph V) (hconn : G.Connected) (params : HubbardParams G) (e : Fin (M + 1) ≃o V) :
    (-tightBindingMatrix G params.t e).IsBlockIrreducible := by
  classical
  refine ⟨inferInstance, ?_⟩
  rintro ⟨S, ⟨i₀, hi₀⟩, hSne, hzero⟩
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin (M + 1), j₀ ∉ S := by
    by_contra hall; push Not at hall; exact hSne (Finset.eq_univ_iff_forall.mpr hall)
  have hreach : ∀ {u v : V}, G.Reachable u v → e.symm u ∈ S → e.symm v ∈ S := by
    intro u v huv hu
    obtain ⟨w⟩ := huv
    induction w with
    | nil => exact hu
    | @cons x y z hadj _ ih =>
      apply ih
      by_cases hy : e.symm y ∈ S
      · exact hy
      · exfalso
        have hpos : 0 < (-tightBindingMatrix G params.t e) (e.symm y) (e.symm x) := by
          rw [Matrix.neg_apply, tightBindingMatrix_apply, e.apply_symm_apply, e.apply_symm_apply,
            ite_eq_left hadj.symm, neg_neg]
          exact params.t_pos hadj.symm
        exact hpos.ne' (hzero (e.symm y) hy (e.symm x) hu)
  have heq_j0 := hreach (hconn (e i₀) (e j₀)) (by simpa using hi₀)
  rw [e.symm_apply_apply] at heq_j0
  exact hj₀ heq_j0

end TightBindingMatrix

section SingleSubgraphTightBinding

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} {N : ℕ}

private lemma diag_flavorBalancedHamiltonianMatrix_of_Vpot_zero (params : HubbardParams G)
    (hV : ∀ n, params.Vpot n = 0) (e : Fin (N + 1) ≃o V) (τ : Equiv.Perm (Fin (N + 1))) :
    flavorBalancedHamiltonianMatrix G params e τ τ = 0 := by
  classical
  set c := permSingleHoleState e id τ
  have hsingle : IsSingleOccupancy c.toModeSet := c.isSingleHoleConfig_toModeSet.1
  rw [flavorBalancedHamiltonianMatrix_apply, hubbardOp_def, LinearMap.add_apply,
    fockInner_add_right]
  have hpot : fockInner (signedPermState e id τ)
      ((gutzwillerProj ∘ₗ densityInteractionOp params.Vpot ∘ₗ gutzwillerProj)
        (signedPermState e id τ)) = 0 := by
    dsimp only [LinearMap.comp_apply]
    rw [signedPermState_def, map_smul, gutzwillerProj_fockBasis, ite_eq_left hsingle, map_smul,
      densityInteractionOp_fockBasis, hV, zero_smul, smul_zero, map_zero]
    exact fockInner_zero_right _
  rw [hpot, add_zero, totalHoppingOp_def, LinearMap.smul_apply, fockInner_smul_right,
    LinearMap.sum_apply, fockInner_sum_right]
  suffices h0 : ∀ u : V, fockInner (signedPermState e id τ)
      ((∑ w : V, @ite _ (G.Adj u w) (Classical.propDecidable _)
        (projHoppingOp params.t u w) 0) (signedPermState e id τ)) = 0 by
    rw [Finset.sum_eq_zero fun u _ ↦ h0 u, mul_zero]
  intro u
  rw [LinearMap.sum_apply, fockInner_sum_right]
  refine Finset.sum_eq_zero fun w _ ↦ ?_
  by_cases hadj : G.Adj u w
  · rw [ite_eq_left hadj, signedPermState_def, map_smul, fockInner_smul_left, fockInner_smul_right,
      projHoppingOp_fockBasis_singleHole params.t (G.ne_of_adj hadj) c]
    split_ifs with h1 h2
    · rw [fockInner_smul_right, fockInner_fockBasis, ite_eq_right]
      · simp
      · intro hset
        have hhole := congr_arg SingleHoleState.hole (SingleHoleState.toModeSet_injective hset)
        rw [SingleHoleState.hole_hop, h1] at hhole
        exact G.ne_of_adj hadj hhole
    · rw [fockInner_smul_right, fockInner_fockBasis, ite_eq_right]
      · simp
      · intro hset
        have hhole := congr_arg SingleHoleState.hole (SingleHoleState.toModeSet_injective hset)
        rw [SingleHoleState.hole_hop, h2] at hhole
        exact G.ne_of_adj hadj hhole.symm
    · simp
  · rw [ite_eq_right hadj, LinearMap.zero_apply, fockInner_zero_right]

private lemma hubbardOp_signedPermState_Vpot_zero (params : HubbardParams G)
    (hV : ∀ n, params.Vpot n = 0) (e : Fin (N + 1) ≃o V) (τ : Equiv.Perm (Fin (N + 1)))
    {j : Fin (N + 1)} (hj : τ j = 0) :
    hubbardOp G params (signedPermState e id τ) =
      ∑ i : Fin (N + 1), @ite _ (G.Adj (e i) (e j)) (Classical.propDecidable _)
        ((-params.t (e i) (e j)) • signedPermState e id (τ * Equiv.swap i j)) 0 := by
  classical
  have hj_symm : τ.symm 0 = j := (Equiv.symm_apply_eq τ).mpr hj.symm
  let δ : Equiv.Perm (Fin (N + 1)) → ℝ := fun ρ ↦ if ρ = τ then 1 else 0
  have h1 := hubbardOp_sum_signedPermState G params e δ
  have hL : (∑ ρ : Equiv.Perm (Fin (N + 1)), δ ρ • signedPermState e id ρ) =
      signedPermState e id τ := by
    rw [Finset.sum_eq_single τ]
    · simp [δ]
    · intro ρ _ hne; simp [δ, hne]
    · intro hnot; exact absurd (Finset.mem_univ τ) hnot
  have hR_entry : ∀ σ : Equiv.Perm (Fin (N + 1)),
      (flavorBalancedHamiltonianMatrix G params e *ᵥ δ) σ =
        flavorBalancedHamiltonianMatrix G params e σ τ := fun σ ↦ by
    simp only [Matrix.mulVec, dotProduct, δ]
    rw [Finset.sum_eq_single τ]
    · simp
    · intro ρ _ hne; simp [hne]
    · intro hnot; exact absurd (Finset.mem_univ τ) hnot
  rw [hL] at h1
  simp_rw [hR_entry] at h1
  rw [h1]
  have hsum_τ : (∑ σ : Equiv.Perm (Fin (N + 1)),
      flavorBalancedHamiltonianMatrix G params e σ τ • signedPermState e id σ) =
      ∑ σ : Equiv.Perm (Fin (N + 1)),
        ∑ i : Fin (N + 1), if G.Adj (e i) (e j) ∧ σ = τ * Equiv.swap i j then
          (-params.t (e i) (e j)) • signedPermState e id (τ * Equiv.swap i j) else 0 := by
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    by_cases hστ : σ = τ
    · subst hστ
      rw [diag_flavorBalancedHamiltonianMatrix_of_Vpot_zero params hV e σ, zero_smul]
      symm
      refine Finset.sum_eq_zero fun i _ ↦ ite_eq_right fun ⟨hadj, hswap⟩ ↦ ?_
      have hsw1 : Equiv.swap i j = 1 := mul_left_cancel (hswap.symm.trans (mul_one σ).symm)
      have happ := Equiv.congr_fun hsw1 i
      rw [Equiv.swap_apply_left, Equiv.Perm.one_apply] at happ
      exact G.ne_of_adj hadj (congr_arg e happ.symm)
    · rw [flavorBalancedHamiltonianMatrix_of_ne G params e hστ]
      by_cases hex : ∃ i₀ : Fin (N + 1), G.Adj (e i₀) (e j) ∧ σ = τ * Equiv.swap i₀ j
      · obtain ⟨i₀, hadj₀, hσ_eq⟩ := hex
        have hi₀_ne : i₀ ≠ j := fun heq ↦ G.loopless.irrefl (e j) (heq ▸ hadj₀)
        have hex_full : ∃ i' j' : Fin (N + 1), i' ≠ j' ∧ G.Adj (e i') (e j') ∧
            τ j' = 0 ∧ σ = τ * Equiv.swap i' j' :=
          ⟨i₀, j, hi₀_ne, hadj₀, hj, hσ_eq⟩
        have hσ0 : σ.symm 0 = i₀ := by rw [hσ_eq, Equiv.symm_apply_eq]; simp [hj]
        rw [ite_eq_left hex_full, hσ0, hj_symm, Finset.sum_eq_single i₀]
        · rw [ite_eq_left ⟨hadj₀, hσ_eq⟩, hσ_eq]
        · intro i _ hi_ne
          refine ite_eq_right fun ⟨_, hσi⟩ ↦ ?_
          have hsw := mul_left_cancel (hσi.symm.trans hσ_eq)
          have happ := Equiv.congr_fun hsw j
          rw [Equiv.swap_apply_right, Equiv.swap_apply_right] at happ
          exact hi_ne happ
        · intro hnot; exact absurd (Finset.mem_univ i₀) hnot
      · have hnot_full : ¬ ∃ i' j' : Fin (N + 1), i' ≠ j' ∧ G.Adj (e i') (e j') ∧
            τ j' = 0 ∧ σ = τ * Equiv.swap i' j' := by
          rintro ⟨i', j', _, hadj', hj', hσ'⟩
          have hj'_eq : j' = j := τ.injective (hj'.trans hj.symm)
          exact hex ⟨i', hj'_eq ▸ hadj', hj'_eq ▸ hσ'⟩
        rw [ite_eq_right hnot_full, zero_smul]
        symm
        exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right fun h ↦ hex ⟨i, h⟩
  rw [hsum_τ, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hadj : G.Adj (e i) (e j)
  · rw [ite_eq_left hadj, Finset.sum_eq_single (τ * Equiv.swap i j)]
    · rw [ite_eq_left ⟨hadj, rfl⟩]
    · intro σ _ hne; exact ite_eq_right fun h ↦ hne h.2
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · rw [ite_eq_right hadj]
    exact Finset.sum_eq_zero fun σ _ ↦ ite_eq_right fun h ↦ hadj h.1

/-- For `params.Vpot = 0` on a single `(N + 1)`-site subgraph, `hubbardOp G params` acts on
`flavorSingletState e j` via the effective tight-binding matrix `tightBindingMatrix G params.t e`.
-/
theorem hubbardOp_flavorSingletState_of_Vpot_zero (params : HubbardParams G)
    (hV : ∀ n, params.Vpot n = 0) (e : Fin (N + 1) ≃o V) (j : Fin (N + 1)) :
    hubbardOp G params (flavorSingletState e j) =
      ∑ i : Fin (N + 1), tightBindingMatrix G params.t e i j • flavorSingletState e i := by
  classical
  rw [flavorSingletState_def, map_smul, map_sum]
  have hterm : ∀ τ : Equiv.Perm (Fin (N + 1)),
      hubbardOp G params (if τ j = 0 then signedPermState e id τ else 0) =
        ∑ i : Fin (N + 1),
          if G.Adj (e i) (e j) then
            if τ j = 0 then
              (-params.t (e i) (e j)) • signedPermState e id (τ * Equiv.swap i j)
            else 0
          else 0 := fun τ ↦ by
    by_cases hj : τ j = 0
    · rw [ite_eq_left hj, hubbardOp_signedPermState_Vpot_zero params hV e τ hj]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hadj : G.Adj (e i) (e j)
      · rw [ite_eq_left hadj, ite_eq_left hadj, ite_eq_left hj]
      · rw [ite_eq_right hadj, ite_eq_right hadj]
    · rw [ite_eq_right hj, map_zero]
      symm
      exact Finset.sum_eq_zero fun i _ ↦ by
        by_cases hadj : G.Adj (e i) (e j)
        · rw [ite_eq_left hadj, ite_eq_right hj]
        · rw [ite_eq_right hadj]
  simp_rw [hterm]
  rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [tightBindingMatrix_apply, flavorSingletState_def, smul_smul, mul_comm, ← smul_smul]
  congr 1
  by_cases hadj : G.Adj (e i) (e j)
  · rw [ite_eq_left hadj, Finset.sum_congr rfl fun τ _ ↦ ite_eq_left hadj, Finset.smul_sum]
    symm
    refine Fintype.sum_equiv (Equiv.mulRight (Equiv.swap i j)) _ _ fun τ ↦ ?_
    simp [smul_ite]
  · rw [ite_eq_right hadj, Finset.sum_congr rfl fun τ _ ↦ ite_eq_right hadj, zero_smul]
    simp

/-- Linear combination form of `hubbardOp_flavorSingletState_of_Vpot_zero`. -/
theorem hubbardOp_sum_flavorSingletState_of_Vpot_zero (params : HubbardParams G)
    (hV : ∀ n, params.Vpot n = 0) (e : Fin (N + 1) ≃o V) (A : Fin (N + 1) → ℝ) :
    hubbardOp G params (∑ j : Fin (N + 1), A j • flavorSingletState e j) =
      ∑ i : Fin (N + 1), (tightBindingMatrix G params.t e *ᵥ A) i • flavorSingletState e i := by
  rw [map_sum]
  simp_rw [map_smul, hubbardOp_flavorSingletState_of_Vpot_zero params hV e, Finset.smul_sum,
    smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_smul]
  congr 1
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

end SingleSubgraphTightBinding

section SubgraphTreeTightBinding

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} {N : ℕ}

private lemma exists_treePerm_hole (T : SubgraphTree G N)
    (e : Fin (N * T.numSubgraphs + 1) ≃o V) (i : Fin (N * T.numSubgraphs + 1)) :
    ∃ σ : TreePerm T e, σ.1 i = 0 := by
  obtain ⟨τ₀⟩ := (inferInstance : Nonempty (TreePerm T e))
  obtain ⟨p⟩ := T.incidence_isTree.connected (Sum.inr (e (τ₀.1.symm 0))) (Sum.inr (e i))
  obtain ⟨τ₁, _, hτ₁0, _⟩ := treeHopStep_walk_hole p rfl
  exact ⟨τ₁, by rw [← e.injective hτ₁0, τ₁.1.apply_symm_apply]⟩

private lemma card_treePerm_hole (T : SubgraphTree G N)
    (e : Fin (N * T.numSubgraphs + 1) ≃o V) [DecidablePred (IsTreeBlockBalanced T e)]
    (i : Fin (N * T.numSubgraphs + 1)) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin (N * T.numSubgraphs + 1)) ↦
      IsTreeBlockBalanced T e σ ∧ σ i = 0).card = (Nat.factorial N) ^ T.numSubgraphs := by
  classical
  have hN : 0 < N := Nat.lt_of_lt_of_le (by omega) T.two_le_flavors
  obtain ⟨σ₀, hσ₀⟩ := exists_treePerm_hole T e i
  have h0_s : σ₀.1.symm 0 = i := (Equiv.symm_apply_eq _).mpr hσ₀.symm
  let φ : (Fin T.numSubgraphs → Equiv.Perm (Fin N)) →
      {σ : Equiv.Perm (Fin (N * T.numSubgraphs + 1)) // IsTreeBlockBalanced T e σ ∧ σ i = 0} :=
    fun p ↦ ⟨(actTreePerm T e hN p σ₀).1, (actTreePerm T e hN p σ₀).2, by
      rw [actTreePerm_coe, Equiv.Perm.mul_apply, hσ₀, multiBlockFlavorPerm_zero]⟩
  have hbij : Function.Bijective φ := by
    refine ⟨fun p₁ p₂ heq ↦ ?_, fun ⟨σ, hbal, hσi⟩ ↦ ?_⟩
    · have hperm : multiBlockFlavorPerm T hN p₁ = multiBlockFlavorPerm T hN p₂ := by
        have h1 := congr_arg Subtype.val heq
        simp only [φ, actTreePerm_coe] at h1
        exact mul_right_cancel h1
      funext s
      refine Equiv.ext fun a ↦ ?_
      have hpa := congr_arg (fun q : Equiv.Perm (Fin (N * T.numSubgraphs + 1)) ↦
        q (treeParticleIdx s a)) hperm
      rw [multiBlockFlavorPerm_particle, multiBlockFlavorPerm_particle] at hpa
      exact (Prod.ext_iff.mp (treeParticleIdx_injective (a₁ := (s, p₁ s a))
        (a₂ := (s, p₂ s a)) hpa)).2
    · have hσ_s : σ.symm 0 = i := (Equiv.symm_apply_eq _).mpr hσi.symm
      have hnm : ∀ s, T.nMer (e (σ₀.1.symm 0)) s = T.nMer (e (σ.symm 0)) s := fun s ↦ by
        rw [h0_s, hσ_s]
      let eNmer (s : Fin T.numSubgraphs) : T.nMer (e (σ₀.1.symm 0)) s ≃ T.nMer (e (σ.symm 0)) s :=
        ⟨fun x ↦ ⟨x.1, hnm s ▸ x.2⟩, fun x ↦ ⟨x.1, (hnm s).symm ▸ x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      let σ' : TreePerm T e := ⟨σ, hbal⟩
      let p : Fin T.numSubgraphs → Equiv.Perm (Fin N) := fun s ↦
        (blockEquivOfTreePerm T e σ₀ s).trans ((eNmer s).trans (blockEquivOfTreePerm T e σ' s).symm)
      refine ⟨p, Subtype.ext (Equiv.symm_bijective.injective (Equiv.ext fun j ↦ ?_))⟩
      obtain ⟨u, rfl⟩ := (treeIdxEquiv N T.numSubgraphs hN).surjective j
      rcases u with ⟨⟩ | ⟨s, a⟩
      · rw [treeIdxEquiv_inl]
        dsimp only [φ]
        rw [actTreePerm_coe, Equiv.Perm.mul_def, Equiv.symm_trans_apply,
          (Equiv.symm_apply_eq _).mpr (multiBlockFlavorPerm_zero T hN p).symm, h0_s, hσ_s]
      · dsimp only [φ]
        have hmp : (multiBlockFlavorPerm T hN p).symm (treeParticleIdx s a) =
            treeParticleIdx s ((p s).symm a) := (Equiv.symm_apply_eq _).mpr (by
          rw [multiBlockFlavorPerm_particle, Equiv.apply_symm_apply])
        rw [treeIdxEquiv_inr, actTreePerm_coe, Equiv.Perm.mul_def, Equiv.symm_trans_apply, hmp]
        have h1v := congr_arg Subtype.val ((blockEquivOfTreePerm T e σ₀ s).apply_symm_apply
          ((eNmer s).symm (blockEquivOfTreePerm T e σ' s a)))
        change (blockEquivOfTreePerm T e σ₀ s ((p s).symm a)).1 = _ at h1v
        rw [blockEquivOfTreePerm_apply] at h1v
        exact e.injective (h1v.trans (blockEquivOfTreePerm_apply T e σ' s a))
  have hcard1 : (Finset.univ.filter fun σ : Equiv.Perm (Fin (N * T.numSubgraphs + 1)) ↦
      IsTreeBlockBalanced T e σ ∧ σ i = 0).card =
      Fintype.card {σ : Equiv.Perm (Fin (N * T.numSubgraphs + 1)) //
        IsTreeBlockBalanced T e σ ∧ σ i = 0} :=
    (Fintype.card_subtype _).symm
  rw [hcard1, ← Fintype.card_congr (Equiv.ofBijective φ hbij), Fintype.card_fun,
    Fintype.card_fin, Fintype.card_perm, Fintype.card_fin]

/-- Orthonormality of the `SU(N)` flavor-singlet covering states `|i, FSC⟩` (Eq. (14)). -/
theorem flavorSingletCovering_inner (T : SubgraphTree G N)
    (e : Fin (N * T.numSubgraphs + 1) ≃o V) (i j : Fin (N * T.numSubgraphs + 1)) :
    fockInner (flavorSingletCovering T e i) (flavorSingletCovering T e j) =
      if i = j then 1 else 0 := by
  classical
  rw [flavorSingletCovering_def, flavorSingletCovering_def, fockInner_smul_left,
    fockInner_smul_right, fockInner_sum_left]
  simp_rw [fockInner_sum_right]
  have hterm : ∀ σ τ : Equiv.Perm (Fin (N * T.numSubgraphs + 1)),
      fockInner
        (@ite _ (IsTreeBlockBalanced T e σ ∧ σ i = 0) (Classical.propDecidable _)
          (signedPermState e (treeFlavor N T.numSubgraphs) σ) 0)
        (@ite _ (IsTreeBlockBalanced T e τ ∧ τ j = 0) (Classical.propDecidable _)
          (signedPermState e (treeFlavor N T.numSubgraphs) τ) 0) =
        if IsTreeBlockBalanced T e σ ∧ σ i = 0 ∧ τ j = 0 ∧ σ = τ then 1 else 0 := fun σ τ ↦ by
    by_cases hσ : IsTreeBlockBalanced T e σ ∧ σ i = 0
    · rw [ite_eq_left hσ]
      by_cases hτ : IsTreeBlockBalanced T e τ ∧ τ j = 0
      · rw [ite_eq_left hτ]
        by_cases hστ : σ = τ
        · rw [ite_eq_left ⟨hσ.1, hσ.2, hτ.2, hστ⟩]
          exact (fockInner_signedPermState T e ⟨σ, hσ.1⟩ ⟨τ, hτ.1⟩).trans
            (ite_eq_left (Subtype.ext hστ))
        · rw [ite_eq_right (fun h ↦ hστ h.2.2.2)]
          exact (fockInner_signedPermState T e ⟨σ, hσ.1⟩ ⟨τ, hτ.1⟩).trans
            (ite_eq_right (fun h ↦ hστ (congr_arg Subtype.val h)))
      · have hn : ¬(IsTreeBlockBalanced T e σ ∧ σ i = 0 ∧ τ j = 0 ∧ σ = τ) :=
          fun h ↦ hτ ⟨h.2.2.2 ▸ h.1, h.2.2.1⟩
        rw [ite_eq_right hτ, ite_eq_right hn, fockInner_zero_right]
    · have hn : ¬(IsTreeBlockBalanced T e σ ∧ σ i = 0 ∧ τ j = 0 ∧ σ = τ) :=
        fun h ↦ hσ ⟨h.1, h.2.1⟩
      rw [ite_eq_right hσ, ite_eq_right hn, fockInner_zero_left]
  simp_rw [hterm]
  by_cases hij : i = j
  · subst hij; rw [ite_eq_left rfl]
    have hinner : ∀ σ : Equiv.Perm (Fin (N * T.numSubgraphs + 1)),
        (∑ τ : Equiv.Perm (Fin (N * T.numSubgraphs + 1)),
          if IsTreeBlockBalanced T e σ ∧ σ i = 0 ∧ τ i = 0 ∧ σ = τ then (1 : ℝ) else 0) =
          if IsTreeBlockBalanced T e σ ∧ σ i = 0 then 1 else 0 := fun σ ↦ by
      by_cases hσ : IsTreeBlockBalanced T e σ ∧ σ i = 0
      · rw [ite_eq_left hσ, Finset.sum_eq_single σ]
        · rw [ite_eq_left ⟨hσ.1, hσ.2, hσ.2, rfl⟩]
        · intro τ _ hτσ
          exact ite_eq_right fun h ↦ hτσ h.2.2.2.symm
        · intro hnot; exact absurd (Finset.mem_univ σ) hnot
      · rw [ite_eq_right hσ]
        exact Finset.sum_eq_zero fun τ _ ↦ ite_eq_right fun h ↦ hσ ⟨h.1, h.2.1⟩
    simp_rw [hinner, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
      card_treePerm_hole T e i]
    have hfac_pos : (0 : ℝ) < (Nat.factorial N : ℝ) ^ T.numSubgraphs :=
      pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos N)) _
    have hsqrt : Real.sqrt ((Nat.factorial N : ℝ) ^ T.numSubgraphs) *
        Real.sqrt ((Nat.factorial N : ℝ) ^ T.numSubgraphs) =
        (Nat.factorial N : ℝ) ^ T.numSubgraphs :=
      Real.mul_self_sqrt hfac_pos.le
    rw [Nat.cast_pow]
    calc
      (Real.sqrt ((Nat.factorial N : ℝ) ^ T.numSubgraphs))⁻¹ *
          ((Real.sqrt ((Nat.factorial N : ℝ) ^ T.numSubgraphs))⁻¹ *
            ((Nat.factorial N : ℝ) ^ T.numSubgraphs))
        = (Real.sqrt ((Nat.factorial N : ℝ) ^ T.numSubgraphs) *
            Real.sqrt ((Nat.factorial N : ℝ) ^ T.numSubgraphs))⁻¹ *
            ((Nat.factorial N : ℝ) ^ T.numSubgraphs) := by ring
      _ = ((Nat.factorial N : ℝ) ^ T.numSubgraphs)⁻¹ *
            ((Nat.factorial N : ℝ) ^ T.numSubgraphs) := by rw [hsqrt]
      _ = 1 := inv_mul_cancel₀ hfac_pos.ne'
  · rw [ite_eq_right hij]
    have hzero : (∑ σ : Equiv.Perm (Fin (N * T.numSubgraphs + 1)),
        ∑ τ : Equiv.Perm (Fin (N * T.numSubgraphs + 1)),
          if IsTreeBlockBalanced T e σ ∧ σ i = 0 ∧ τ j = 0 ∧ σ = τ then (1 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun σ _ ↦ Finset.sum_eq_zero fun τ _ ↦ ?_
      exact ite_eq_right fun ⟨_, hi, hj, rfl⟩ ↦ hij (σ.injective (hi.trans hj.symm))
    rw [hzero, mul_zero, mul_zero]

/-- Linear independence of the flavor-singlet covering states `|i, FSC⟩`. -/
theorem linearIndependent_flavorSingletCovering (T : SubgraphTree G N)
    (e : Fin (N * T.numSubgraphs + 1) ≃o V) :
    LinearIndependent ℝ (flavorSingletCovering T e) := by
  classical
  exact linearIndependent_of_fockInner_orthonormal _ (flavorSingletCovering_inner T e)

/-- For `params.Vpot = 0` on a subgraph tree `T`, `hubbardOp G params` maps `|j, FSC⟩` to the
tight-binding combination `∑ i, tightBindingMatrix G params.t e i j • |i, FSC⟩`. -/
theorem hubbardOp_flavorSingletCovering_of_Vpot_zero (T : SubgraphTree G N)
    (params : HubbardParams G) (hV : ∀ n, params.Vpot n = 0)
    (e : Fin (N * T.numSubgraphs + 1) ≃o V) (j : Fin (N * T.numSubgraphs + 1)) :
    hubbardOp G params (flavorSingletCovering T e j) =
      ∑ i : Fin (N * T.numSubgraphs + 1),
        tightBindingMatrix G params.t e i j • flavorSingletCovering T e i := by
  classical
  rw [flavorSingletCovering_def, map_smul, map_sum]
  have hterm : ∀ τ : Equiv.Perm (Fin (N * T.numSubgraphs + 1)),
      hubbardOp G params
        (@ite _ (IsTreeBlockBalanced T e τ ∧ τ j = 0) (Classical.propDecidable _)
          (signedPermState e (treeFlavor N T.numSubgraphs) τ) 0) =
        ∑ i : Fin (N * T.numSubgraphs + 1),
          if G.Adj (e i) (e j) then
            (@ite _ (IsTreeBlockBalanced T e τ ∧ τ j = 0) (Classical.propDecidable _)
              ((-params.t (e i) (e j)) •
                signedPermState e (treeFlavor N T.numSubgraphs) (τ * Equiv.swap i j)) 0)
          else 0 := fun τ ↦ by
    by_cases hτ : IsTreeBlockBalanced T e τ ∧ τ j = 0
    · rw [ite_eq_left hτ]
      have hj_symm : τ.symm 0 = j := (Equiv.symm_apply_eq _).mpr hτ.2.symm
      rw [hubbardOp_signedPermState T params e ⟨τ, hτ.1⟩, hV, zero_smul, zero_add,
        ← Fintype.sum_equiv e (fun i ↦ @ite _ (G.Adj (e (τ.symm 0)) (e i))
          (Classical.propDecidable _) ((-params.t (e (τ.symm 0)) (e i)) •
            signedPermState e (treeFlavor N T.numSubgraphs)
              (τ * Equiv.swap (e.symm (e i)) (τ.symm 0))) 0)
          (fun u ↦ @ite _ (G.Adj (e (τ.symm 0)) u) (Classical.propDecidable _)
            ((-params.t (e (τ.symm 0)) u) •
              signedPermState e (treeFlavor N T.numSubgraphs)
                (τ * Equiv.swap (e.symm u) (τ.symm 0))) 0)
          (fun _ ↦ rfl)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hj_symm, e.symm_apply_apply]
      by_cases hadj : G.Adj (e i) (e j)
      · rw [ite_eq_left hadj.symm, ite_eq_left hadj, ite_eq_left hτ, params.t_symm]
      · rw [ite_eq_right (fun h ↦ hadj h.symm), ite_eq_right hadj]
    · rw [ite_eq_right hτ, map_zero]
      symm
      exact Finset.sum_eq_zero fun i _ ↦ by
        by_cases hadj : G.Adj (e i) (e j)
        · rw [ite_eq_left hadj, ite_eq_right hτ]
        · rw [ite_eq_right hadj]
  simp_rw [hterm]
  rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  conv_rhs =>
    rw [tightBindingMatrix_apply, flavorSingletCovering_def, smul_smul, mul_comm, ← smul_smul]
  congr 1
  by_cases hadj : G.Adj (e i) (e j)
  · rw [ite_eq_left hadj, Finset.sum_congr rfl fun τ _ ↦ ite_eq_left hadj, Finset.smul_sum]
    refine Fintype.sum_equiv (Equiv.mulRight (Equiv.swap i j)) _ _ fun τ ↦ ?_
    have hcond : (IsTreeBlockBalanced T e (τ * Equiv.swap i j) ∧
        (τ * Equiv.swap i j) i = 0) ↔ (IsTreeBlockBalanced T e τ ∧ τ j = 0) := by
      have hi_eq : (τ * Equiv.swap i j) i = τ j := by simp
      rw [hi_eq]
      refine ⟨fun ⟨hbal, hj⟩ ↦ ⟨?_, hj⟩, fun ⟨hbal, hj⟩ ↦ ⟨?_, hj⟩⟩
      · have hsymm : (τ * Equiv.swap i j).symm 0 = i := by
          rw [Equiv.symm_apply_eq]; simp [hj]
        have hadj' : G.Adj (e ((τ * Equiv.swap i j).symm 0)) (e j) := by
          rw [hsymm]; exact hadj
        have hbal' := isTreeBlockBalanced_mul_swap_of_adj ⟨τ * Equiv.swap i j, hbal⟩ hadj'
        dsimp only at hbal'
        rwa [e.symm_apply_apply, hsymm, Equiv.swap_comm, mul_assoc, Equiv.swap_mul_self,
          mul_one] at hbal'
      · have hsymm : τ.symm 0 = j := (Equiv.symm_apply_eq _).mpr hj.symm
        have hadj' : G.Adj (e (τ.symm 0)) (e i) := by rw [hsymm]; exact hadj.symm
        have hbal' := isTreeBlockBalanced_mul_swap_of_adj ⟨τ, hbal⟩ hadj'
        rwa [e.symm_apply_apply, hsymm] at hbal'
    simp only [Equiv.coe_mulRight, hcond, smul_ite, smul_zero]
    split_ifs <;> rfl
  · rw [ite_eq_right hadj, Finset.sum_congr rfl fun τ _ ↦ ite_eq_right hadj, zero_smul]
    simp

/-- Linear combination form of `hubbardOp_flavorSingletCovering_of_Vpot_zero`. -/
theorem hubbardOp_sum_flavorSingletCovering_of_Vpot_zero (T : SubgraphTree G N)
    (params : HubbardParams G) (hV : ∀ n, params.Vpot n = 0)
    (e : Fin (N * T.numSubgraphs + 1) ≃o V) (A : Fin (N * T.numSubgraphs + 1) → ℝ) :
    hubbardOp G params (∑ j : Fin (N * T.numSubgraphs + 1), A j • flavorSingletCovering T e j) =
      ∑ i : Fin (N * T.numSubgraphs + 1),
        (tightBindingMatrix G params.t e *ᵥ A) i • flavorSingletCovering T e i := by
  rw [map_sum]
  simp_rw [map_smul, hubbardOp_flavorSingletCovering_of_Vpot_zero T params hV e, Finset.smul_sum,
    smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_smul]
  congr 1
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

omit [LinearOrder V] in
/-- Every subgraph tree `T : SubgraphTree G N` has a connected underlying graph `G`. -/
theorem SubgraphTree.graph_connected (T : SubgraphTree G N) : G.Connected := by
  have hblk_reach : ∀ (s : Fin T.numSubgraphs) {u v : V},
      u ∈ T.block s → v ∈ T.block s → G.Reachable u v := by
    intro s u v hu hv
    let f : Fin (N + 1) ≃ T.block s :=
      (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans (T.block_card s))).symm
    let f₀ : Fin (N + 1) ≃ T.block s := (Equiv.swap 0 (f.symm ⟨u, hu⟩)).trans f
    let g₀ : Fin (N + 1) ≃ T.block s := (Equiv.swap 0 (f₀.symm ⟨v, hv⟩)).trans f₀
    have hf₀ : (f₀ 0).1 = u := by simp [f₀]
    have hg₀ : (g₀ 0).1 = v := by simp [g₀]
    have hreach_step : ∀ {f₁ f₂ : Fin (N + 1) ≃ T.block s},
        Relation.ReflTransGen (BlockHopStep G N (T.block s)) f₁ f₂ →
        G.Reachable (f₁ 0).1 (f₂ 0).1 := by
      intro f₁ f₂ hr
      induction hr with
      | refl => exact SimpleGraph.Reachable.refl _
      | @tail x y _ hstep ih =>
        obtain ⟨a, hadj, rfl⟩ := hstep
        refine ih.trans (SimpleGraph.Adj.reachable ?_)
        simpa using hadj
    simpa [hf₀, hg₀] using hreach_step (T.block_connected s f₀ g₀)
  have hs0 : Fin T.numSubgraphs := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one T.one_le_numSubgraphs⟩
  obtain ⟨v₀, _⟩ := Finset.card_pos.mp (by rw [T.block_card hs0]; omega)
  refine @SimpleGraph.Connected.mk _ G (fun u v ↦ ?_) ⟨v₀⟩
  obtain ⟨w⟩ := T.incidence_isTree.connected (Sum.inr u) (Sum.inr v)
  suffices hwalk : ∀ (n : ℕ) {u' v' : V}
      (p : (incidenceGraph T.block).Walk (Sum.inr u') (Sum.inr v')),
      p.length = n → G.Reachable u' v' from
    hwalk w.length w rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u' v' p hlen
    cases p with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons _ z _ h₁ q =>
      rcases z with s | w₁
      · cases q with
        | @cons _ z₂ _ h₂ q' =>
          rcases z₂ with s₂ | u₂
          · simp at h₂
          · have hlt : q'.length < n := by simp [← hlen]
            exact (hblk_reach s h₁ h₂).trans (ih q'.length hlt q' rfl)
      · simp at h₁

/-- **Subgraph-tree tight-binding eigenvalue equivalence**: for `params.Vpot = 0`, the unique
ground-state energy `E₀` and amplitudes `A` of `hubbardOp G params` satisfy
`tightBindingMatrix G params.t e *ᵥ A = E₀ • A` and
`E₀ = -(-tightBindingMatrix G params.t e).spectralBound`, and any strictly positive eigenvector
`w` of `-tightBindingMatrix G params.t e` with eigenvalue `μ` determines `E₀ = -μ` and `A` up to
a positive scalar multiple. -/
theorem subgraphTree_ground_energy_eq_tightBinding (T : SubgraphTree G N)
    (params : HubbardParams G) (hV : ∀ n, params.Vpot n = 0)
    (e : Fin (N * T.numSubgraphs + 1) ≃o V) {E₀ : ℝ}
    {A : Fin (N * T.numSubgraphs + 1) → ℝ} (hA_pos : ∀ i, 0 < A i)
    (heig : hubbardOp G params (∑ i, A i • flavorSingletCovering T e i) =
      E₀ • ∑ i, A i • flavorSingletCovering T e i) :
    tightBindingMatrix G params.t e *ᵥ A = E₀ • A ∧
      E₀ = -(-tightBindingMatrix G params.t e).spectralBound ∧
      ∀ {μ : ℝ} {w : Fin (N * T.numSubgraphs + 1) → ℝ}, (∀ i, 0 < w i) →
        (-tightBindingMatrix G params.t e) *ᵥ w = μ • w →
        E₀ = -μ ∧ ∃ c : ℝ, 0 < c ∧ w = c • A := by
  have htb : tightBindingMatrix G params.t e *ᵥ A = E₀ • A := by
    rw [hubbardOp_sum_flavorSingletCovering_of_Vpot_zero T params hV e A, Finset.smul_sum] at heig
    simp_rw [smul_smul] at heig
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at heig
    have hcoeff := Fintype.linearIndependent_iff.mp (linearIndependent_flavorSingletCovering T e)
      (fun i ↦ (tightBindingMatrix G params.t e *ᵥ A) i - E₀ * A i) (by
        convert heig using 1; exact Finset.sum_congr rfl fun i _ ↦ sub_smul _ _ _)
    ext i
    exact sub_eq_zero.mp (hcoeff i)
  have hMetz := neg_tightBindingMatrix_isMetzler G params e
  have hIrr := neg_tightBindingMatrix_isBlockIrreducible G T.graph_connected params e
  have hnegA : (-tightBindingMatrix G params.t e) *ᵥ A = (-E₀) • A := by
    rw [Matrix.neg_mulVec, htb, neg_smul]
  have hspec := hMetz.exists_pos_mulVec_eq_smul_spectralBound_of_isBlockIrreducible hIrr
  obtain ⟨_, _, v, hv_pos, hv_eig, hv_uniq⟩ := hspec
  have hAne : A ≠ 0 := fun h ↦ (hA_pos 0).ne' (congrFun h 0)
  have hA_uniq := hv_uniq A (-E₀) (fun i ↦ (hA_pos i).le) hAne hnegA
  have hE₀ : E₀ = -(-tightBindingMatrix G params.t e).spectralBound := by linarith [hA_uniq.1]
  refine ⟨htb, hE₀, fun {μ w} hw_pos hw_eig ↦ ?_⟩
  have hwne : w ≠ 0 := fun h ↦ (hw_pos 0).ne' (congrFun h 0)
  have hw_uniq := hv_uniq w μ (fun i ↦ (hw_pos i).le) hwne hw_eig
  obtain ⟨a, ha_pos, rfl⟩ := hA_uniq.2
  obtain ⟨b, hb_pos, rfl⟩ := hw_uniq.2
  refine ⟨by linarith [hw_uniq.1], b / a, div_pos hb_pos ha_pos, ?_⟩
  ext i
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp [ha_pos.ne']

end SubgraphTreeTightBinding

end Papers.arxiv_2307_09500

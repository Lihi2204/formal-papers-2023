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
public import Papers.arxiv_2307_09500.SubgraphTree.BlockBalanced

/-!
# Metzler Property, Block Irreducibility, and Flavor Symmetry on `TreePerm`

This module verifies the Perron–Frobenius hypotheses for the negated block-balanced Hamiltonian
matrix `-hubbardTreeMatrix T params e` and establishes its `S_N^{N_SG}` flavor-permutation
symmetry (Section III, , lines 285–325 and Eq. (15)):

1. **Off-diagonal matrix elements and Metzler property**: defines `TreeHopStep`, computes the
   off-diagonal entries `hubbardTreeMatrix_of_ne` (`H_P σ τ = -t_{h,u} < 0` on single-hole hops),
   and proves `neg_hubbardTreeMatrix_isMetzler`.
2. **Global ergodicity and block irreducibility**: lifts single-block hole connectivity along
   paths in `incidenceGraph T.block` and sweeps subgraphs in reverse distance order from the
   target hole site (`treeHopStep_reflTransGen`), deducing
   `neg_hubbardTreeMatrix_isBlockIrreducible`.
3. **Block-wise flavor permutation symmetry**: defines `multiBlockFlavorPerm` and `actTreePerm`
   and proves invariance `hubbardTreeMatrix_actTreePerm`.

## Main declarations

* `TreeHopStep`, `treeHopStep_def`, `TreeHopStep.symm`: single-hole hop relation on `TreePerm T e`.
* `hubbardTreeMatrix_of_ne`, `neg_hubbardTreeMatrix_isMetzler`: off-diagonal formula and Metzler
  property of `-H_P`.
* `treeHopStep_walk_hole`, `treeHopStep_reflTransGen`, `neg_hubbardTreeMatrix_isBlockIrreducible`:
  global hole-hop connectivity and block irreducibility of `-H_P`.
* `multiBlockFlavorPerm`, `actTreePerm`, `actTreePerm_bijective`,
  `hubbardTreeMatrix_actTreePerm`: block-local `S_N^{N_SG}` flavor-permutation symmetry of `H_P`.

## Source correspondence

* `main.tex` (`arXiv:2307.09500v1`), Section
   (lines 285–325 and Eq. (15)).

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2307_09500

section TreePerronFrobenius

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} {N : ℕ}

/-- Single-hole hop step between block-balanced permutations `τ, σ : TreePerm T e` along an edge
of `G` (Eqs. (7) and (15)). -/
@[expose] def TreeHopStep (T : SubgraphTree G N) (e : Fin (N * T.numSubgraphs + 1) ≃o V)
    (τ σ : TreePerm T e) : Prop :=
  ∃ u : V, G.Adj (e (τ.1.symm 0)) u ∧ σ.1 = τ.1 * Equiv.swap (e.symm u) (τ.1.symm 0)

/-- Definitional expansion of `TreeHopStep`. -/
theorem treeHopStep_def (T : SubgraphTree G N) (e : Fin (N * T.numSubgraphs + 1) ≃o V)
    (τ σ : TreePerm T e) :
    TreeHopStep T e τ σ ↔
      ∃ u : V, G.Adj (e (τ.1.symm 0)) u ∧ σ.1 = τ.1 * Equiv.swap (e.symm u) (τ.1.symm 0) :=
  Iff.rfl

/-- `TreeHopStep T e` is symmetric. -/
theorem TreeHopStep.symm {T : SubgraphTree G N} {e : Fin (N * T.numSubgraphs + 1) ≃o V}
    {τ σ : TreePerm T e} (h : TreeHopStep T e τ σ) : TreeHopStep T e σ τ := by
  rcases h with ⟨u, hadj, hσ⟩
  have hσ0 : σ.1.symm 0 = e.symm u := by rw [hσ, Equiv.Perm.mul_def]; simp
  refine ⟨e (τ.1.symm 0), ?_, ?_⟩
  · rw [hσ0, e.apply_symm_apply]; exact hadj.symm
  · rw [hσ0, e.symm_apply_apply, hσ, mul_assoc, Equiv.swap_comm, Equiv.swap_mul_self, mul_one]

/-- Swapping the hole with an adjacent site preserves `IsTreeBlockBalanced`. -/
theorem isTreeBlockBalanced_mul_swap_of_adj {T : SubgraphTree G N}
    {e : Fin (N * T.numSubgraphs + 1) ≃o V} (τ : TreePerm T e) {u : V}
    (hadj : G.Adj (e (τ.1.symm 0)) u) :
    IsTreeBlockBalanced T e (τ.1 * Equiv.swap (e.symm u) (τ.1.symm 0)) := by
  classical
  set j := τ.1.symm 0; set h := e j
  have huj : u ≠ h := (G.ne_of_adj hadj).symm
  set σ := τ.1 * Equiv.swap (e.symm u) j
  have heσ0 : e (σ.symm 0) = u := by
    rw [show σ.symm 0 = e.symm u from (Equiv.symm_apply_eq _).mpr (by simp [σ, j]),
      e.apply_symm_apply]
  obtain ⟨s₀, hs₀, huniq₀⟩ := T.edge_unique_block hadj
  have hu_nmer₀ : u ∈ T.nMer h s₀ :=
    T.mem_nMer_iff.mpr ⟨by rw [T.rootSite_of_mem_block hs₀.1]; exact huj, hs₀.2⟩
  obtain ⟨a₀, ha₀_eq⟩ := (blockEquivOfTreePerm T e τ s₀).surjective ⟨u, hu_nmer₀⟩
  have ha₀_val : τ.1.symm (treeParticleIdx s₀ a₀) = e.symm u :=
    e.injective (((blockEquivOfTreePerm_apply T e τ s₀ a₀).symm.trans
      (congr_arg Subtype.val ha₀_eq)).trans (e.apply_symm_apply u).symm)
  intro s a
  have hne2 : τ.1.symm (treeParticleIdx s a) ≠ j := fun heq ↦
    treeParticleIdx_ne_zero s a (τ.1.symm.injective heq)
  rw [heσ0, show σ.symm (treeParticleIdx s a) =
      Equiv.swap (e.symm u) j (τ.1.symm (treeParticleIdx s a)) from
    (Equiv.symm_apply_eq _).mpr (by simp [σ])]
  by_cases hs : s = s₀
  · subst hs; rw [T.nMer_eq_of_adj_self hadj hs₀]
    by_cases ha : a = a₀
    · subst ha; rw [ha₀_val, Equiv.swap_apply_left]; exact Finset.mem_insert_self _ _
    · have hne1 : τ.1.symm (treeParticleIdx s a) ≠ e.symm u := fun heq ↦
        ha ((blockEquivOfTreePerm T e τ s).injective (Subtype.ext (by
          rw [blockEquivOfTreePerm_apply, blockEquivOfTreePerm_apply, heq, ← ha₀_val])))
      rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
        ⟨fun heq ↦ hne1 (e.injective (heq.trans (e.apply_symm_apply u).symm)), τ.2 s a⟩)
  · rw [← T.nMer_eq_of_adj_of_ne hadj (fun hmem ↦ hs (huniq₀ s hmem))]
    have hne1 : τ.1.symm (treeParticleIdx s a) ≠ e.symm u := fun heq ↦
      Finset.disjoint_left.mp (T.disjoint_nMer h hs) (τ.2 s a)
        ((by rw [heq, e.apply_symm_apply] : e (τ.1.symm (treeParticleIdx s a)) = u) ▸ hu_nmer₀)
    rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]; exact τ.2 s a

/-- Action of `hubbardOp G params` on a block-balanced signed permutation state. -/
theorem hubbardOp_signedPermState (T : SubgraphTree G N) (params : HubbardParams G)
    (e : Fin (N * T.numSubgraphs + 1) ≃o V) (τ : TreePerm T e) :
    hubbardOp G params (signedPermState e (treeFlavor N T.numSubgraphs) τ.1) =
      params.Vpot (occProfile
        (permSingleHoleState e (treeFlavor N T.numSubgraphs) τ.1).toModeSet) •
        signedPermState e (treeFlavor N T.numSubgraphs) τ.1 +
      ∑ u : V, @ite _ (G.Adj (e (τ.1.symm 0)) u) (Classical.propDecidable _)
        ((-params.t (e (τ.1.symm 0)) u) •
          signedPermState e (treeFlavor N T.numSubgraphs)
            (τ.1 * Equiv.swap (e.symm u) (τ.1.symm 0))) 0 := by
  classical
  let j : Fin (N * T.numSubgraphs + 1) := τ.1.symm 0
  have hj : τ.1 j = 0 := τ.1.apply_symm_apply 0
  let c := permSingleHoleState e (treeFlavor N T.numSubgraphs) τ.1
  have hhole_c : c.hole = e j := permSingleHoleState_hole _ _ _
  have hsingle_c : IsSingleOccupancy c.toModeSet := c.isSingleHoleConfig_toModeSet.1
  have hdiag : gutzwillerProj (densityInteractionOp params.Vpot
      (gutzwillerProj (signedPermState e (treeFlavor N T.numSubgraphs) τ.1))) =
      params.Vpot (occProfile c.toModeSet) •
        signedPermState e (treeFlavor N T.numSubgraphs) τ.1 := by
    rw [signedPermState_def, map_smul, gutzwillerProj_fockBasis, ite_eq_left hsingle_c,
      map_smul, densityInteractionOp_fockBasis, smul_smul, map_smul, gutzwillerProj_fockBasis,
      ite_eq_left hsingle_c, smul_smul, mul_comm]
  have hhop_term : ∀ u w : V, G.Adj u w →
      projHoppingOp params.t u w (signedPermState e (treeFlavor N T.numSubgraphs) τ.1) =
        (if u = e j ∧ G.Adj (e j) w then (-params.t (e j) w) •
            signedPermState e (treeFlavor N T.numSubgraphs) (τ.1 * Equiv.swap (e.symm w) j)
         else 0) +
        (if w = e j ∧ G.Adj (e j) u then (-params.t (e j) u) •
            signedPermState e (treeFlavor N T.numSubgraphs) (τ.1 * Equiv.swap (e.symm u) j)
         else 0) := by
    intro u w hadj; have huw : u ≠ w := G.ne_of_adj hadj
    by_cases huj : u = e j
    · subst huj; have hwj : w ≠ e j := huw.symm
      have hne : e.symm w ≠ j := fun h' ↦ hwj (e.symm.injective (by simpa using h'))
      rw [ite_eq_left ⟨rfl, hadj⟩, ite_eq_right (fun h ↦ hwj h.1), add_zero,
        projHoppingOp_comm params.t_symm (e j) w]
      simpa [e.apply_symm_apply w, params.t_symm w (e j)] using
        projHoppingOp_signedPermState_of_hole params.t e (treeFlavor N T.numSubgraphs) τ.1 hne hj
    · by_cases hwj : w = e j
      · subst hwj
        have hne : e.symm u ≠ j := fun h' ↦ huj (e.symm.injective (by simpa using h'))
        rw [ite_eq_right (fun h ↦ huj h.1), ite_eq_left ⟨rfl, hadj.symm⟩, zero_add]
        simpa [e.apply_symm_apply u, params.t_symm u (e j)] using
          projHoppingOp_signedPermState_of_hole params.t e (treeFlavor N T.numSubgraphs) τ.1 hne hj
      · rw [ite_eq_right (fun h ↦ huj h.1), ite_eq_right (fun h ↦ hwj h.1), add_zero,
          signedPermState_def, map_smul, projHoppingOp_fockBasis_singleHole params.t huw c,
          dite_eq_right (fun h' ↦ huj (h'.symm.trans hhole_c)),
          dite_eq_right (fun h' ↦ hwj (h'.symm.trans hhole_c)), smul_zero]
  rw [hubbardOp_def, LinearMap.add_apply]; dsimp only [LinearMap.comp_apply]
  rw [hdiag, add_comm]; congr 1
  rw [totalHoppingOp_def, LinearMap.smul_apply]
  simp only [LinearMap.sum_apply,
    apply_ite (fun f : Module.End ℝ (FockSpace V N) ↦
      f (signedPermState e (treeFlavor N T.numSubgraphs) τ.1)), LinearMap.zero_apply]
  have hsplit : ∀ u w : V, @ite _ (G.Adj u w) (Classical.propDecidable _)
        (projHoppingOp params.t u w (signedPermState e (treeFlavor N T.numSubgraphs) τ.1)) 0 =
      (if u = e j ∧ G.Adj (e j) w then (-params.t (e j) w) •
          signedPermState e (treeFlavor N T.numSubgraphs) (τ.1 * Equiv.swap (e.symm w) j)
       else 0) +
      (if w = e j ∧ G.Adj (e j) u then (-params.t (e j) u) •
          signedPermState e (treeFlavor N T.numSubgraphs) (τ.1 * Equiv.swap (e.symm u) j)
       else 0) := fun u w ↦ by
    by_cases hadj : G.Adj u w
    · rw [ite_eq_left hadj, hhop_term u w hadj]
    · rw [ite_eq_right hadj, ite_eq_right (fun h : u = e j ∧ G.Adj (e j) w ↦ hadj (h.1 ▸ h.2)),
        ite_eq_right (fun h : w = e j ∧ G.Adj (e j) u ↦ hadj (h.1 ▸ h.2).symm), add_zero]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have h1 : (∑ u : V, ∑ w : V, if u = e j ∧ G.Adj (e j) w then (-params.t (e j) w) •
        signedPermState e (treeFlavor N T.numSubgraphs) (τ.1 * Equiv.swap (e.symm w) j)
      else 0) = ∑ w : V, @ite _ (G.Adj (e j) w) (Classical.propDecidable _) ((-params.t (e j) w) •
        signedPermState e (treeFlavor N T.numSubgraphs) (τ.1 * Equiv.swap (e.symm w) j)) 0 := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun w' _ ↦ by
      by_cases h : G.Adj (e j) w' <;> simp [h]
  have h2 : (∑ u : V, ∑ w : V, if w = e j ∧ G.Adj (e j) u then (-params.t (e j) u) •
        signedPermState e (treeFlavor N T.numSubgraphs) (τ.1 * Equiv.swap (e.symm u) j)
      else 0) = ∑ u : V, @ite _ (G.Adj (e j) u) (Classical.propDecidable _) ((-params.t (e j) u) •
        signedPermState e (treeFlavor N T.numSubgraphs) (τ.1 * Equiv.swap (e.symm u) j)) 0 :=
    Finset.sum_congr rfl fun u' _ ↦ by by_cases h : G.Adj (e j) u' <;> simp [h]
  rw [h1, h2, ← two_smul ℝ, smul_smul, show ((1 / 2 : ℝ) * 2) = 1 by norm_num, one_smul]

/-- Off-diagonal entries of `hubbardTreeMatrix T params e`: for `σ ≠ τ`, `H_P σ τ = -t_{h,u} < 0`
when `σ` and `τ` differ by a single hole hop along an edge `{h, u}` of `G`, and `0` otherwise. -/
theorem hubbardTreeMatrix_of_ne (T : SubgraphTree G N) (params : HubbardParams G)
    (e : Fin (N * T.numSubgraphs + 1) ≃o V) [Fintype (TreePerm T e)] [DecidableEq (TreePerm T e)]
    {σ τ : TreePerm T e} (hne : σ ≠ τ) :
    hubbardTreeMatrix T params e σ τ =
      @ite _ (TreeHopStep T e τ σ) (Classical.propDecidable _)
        (-params.t (e (τ.1.symm 0)) (e (σ.1.symm 0))) 0 := by
  classical
  let j : Fin (N * T.numSubgraphs + 1) := τ.1.symm 0
  rw [hubbardTreeMatrix_eq_fockInner, hubbardOp_signedPermState, fockInner_add_right,
    fockInner_smul_right, fockInner_signedPermState, ite_eq_right hne, mul_zero, zero_add,
    fockInner_sum_right]
  have hterm : ∀ u : V, (hadj : G.Adj (e j) u) →
      fockInner (signedPermState e (treeFlavor N T.numSubgraphs) σ.1)
        ((-params.t (e j) u) • signedPermState e (treeFlavor N T.numSubgraphs)
          (τ.1 * Equiv.swap (e.symm u) j)) =
        if σ.1 = τ.1 * Equiv.swap (e.symm u) j then -params.t (e j) u else 0 := by
    intro u hadj
    let τu : TreePerm T e := ⟨_, isTreeBlockBalanced_mul_swap_of_adj τ hadj⟩
    change fockInner (signedPermState e (treeFlavor N T.numSubgraphs) σ.1)
      ((-params.t (e j) u) • signedPermState e (treeFlavor N T.numSubgraphs) τu.1) = _
    rw [fockInner_smul_right, fockInner_signedPermState]
    by_cases hσu : σ.1 = τ.1 * Equiv.swap (e.symm u) j
    · rw [ite_eq_left (Subtype.ext hσu), ite_eq_left hσu, mul_one]
    · rw [ite_eq_right (fun h ↦ hσu (congr_arg Subtype.val h)), ite_eq_right hσu, mul_zero]
  by_cases hhop : TreeHopStep T e τ σ
  · rw [ite_eq_left hhop]
    obtain ⟨u₀, hadj₀, hσ_eq⟩ := hhop
    have hσ0_eq : e (σ.1.symm 0) = u₀ := by rw [hσ_eq, Equiv.Perm.mul_def]; simp
    rw [Finset.sum_eq_single u₀, ite_eq_left hadj₀, hterm u₀ hadj₀, ite_eq_left hσ_eq, hσ0_eq]
    · intro u _ hu_ne
      by_cases hadj_u : G.Adj (e (τ.1.symm 0)) u
      · rw [ite_eq_left hadj_u, hterm u hadj_u, ite_eq_right]
        rw [hσ_eq]; intro heq
        have happ := Equiv.congr_fun (mul_left_cancel heq) j
        rw [Equiv.swap_apply_right, Equiv.swap_apply_right] at happ
        exact hu_ne (e.symm.injective happ.symm)
      · rw [ite_eq_right hadj_u]; simp
    · exact fun h ↦ absurd (Finset.mem_univ u₀) h
  · rw [ite_eq_right hhop]; refine Finset.sum_eq_zero fun u _ ↦ ?_
    by_cases hadj_u : G.Adj (e (τ.1.symm 0)) u
    · rw [ite_eq_left hadj_u, hterm u hadj_u, ite_eq_right fun hσ_eq ↦ hhop ⟨u, hadj_u, hσ_eq⟩]
    · rw [ite_eq_right hadj_u]; simp

/-- Negated block-balanced Hamiltonian matrix `-hubbardTreeMatrix T params e` is a Metzler
matrix (all off-diagonal entries are nonnegative). -/
theorem neg_hubbardTreeMatrix_isMetzler (T : SubgraphTree G N) (params : HubbardParams G)
    (e : Fin (N * T.numSubgraphs + 1) ≃o V) [Fintype (TreePerm T e)] [DecidableEq (TreePerm T e)] :
    (-hubbardTreeMatrix T params e).IsMetzler := by
  classical
  rw [Matrix.isMetzler_iff]
  intro σ τ hne
  rw [Matrix.neg_apply, hubbardTreeMatrix_of_ne T params e hne]
  split_ifs with hhop
  · obtain ⟨u, hadj, hτ_eq⟩ := hhop
    have hσ0 : e (σ.1.symm 0) = u := by rw [hτ_eq, Equiv.Perm.mul_def]; simp
    rw [hσ0, neg_neg]; exact le_of_lt (params.t_pos hadj)
  · simp

private theorem treeHopStep_of_blockHopStep {T : SubgraphTree G N}
    {e : Fin (N * T.numSubgraphs + 1) ≃o V} {s : Fin T.numSubgraphs}
    {f g : Fin (N + 1) ≃ T.block s} (hfg : BlockHopStep G N (T.block s) f g)
    {τ : TreePerm T e} (hτ0 : e (τ.1.symm 0) = (f 0).1)
    (hτp : ∀ a : Fin N, e (τ.1.symm (treeParticleIdx s a)) = (f a.succ).1) :
    ∃ τ' : TreePerm T e, TreeHopStep T e τ τ' ∧
      e (τ'.1.symm 0) = (g 0).1 ∧
      (∀ a : Fin N, e (τ'.1.symm (treeParticleIdx s a)) = (g a.succ).1) ∧
      (∀ s' ≠ s, ∀ a : Fin N,
        τ'.1.symm (treeParticleIdx s' a) = τ.1.symm (treeParticleIdx s' a)) := by
  rcases hfg with ⟨a, hadj_f, rfl⟩
  set u := (f a.succ).1
  have hadj : G.Adj (e (τ.1.symm 0)) u := hτ0 ▸ hadj_f
  let τ' : TreePerm T e :=
    ⟨τ.1 * Equiv.swap (e.symm u) (τ.1.symm 0), isTreeBlockBalanced_mul_swap_of_adj τ hadj⟩
  have hτ'0 : τ'.1.symm 0 = e.symm u := (Equiv.symm_apply_eq _).mpr (by simp [τ'])
  have hτ'x : ∀ x, τ'.1.symm x = Equiv.swap (e.symm u) (τ.1.symm 0) (τ.1.symm x) := fun x ↦
    (Equiv.symm_apply_eq _).mpr (by simp [τ'])
  have hu_nmer : u ∈ T.nMer (e (τ.1.symm 0)) s :=
    T.mem_nMer_iff.mpr
      ⟨by rw [T.rootSite_of_mem_block (hτ0 ▸ (f 0).2)]; exact (G.ne_of_adj hadj).symm,
       (f a.succ).2⟩
  refine ⟨τ', ⟨u, hadj, rfl⟩, ?_, fun b ↦ ?_, fun s' hs' b ↦ ?_⟩
  · rw [hτ'0, e.apply_symm_apply]; simp [u]
  · rw [hτ'x]; by_cases hb : b = a
    · rw [hb]
      have hba : τ.1.symm (treeParticleIdx s a) = e.symm u :=
        e.injective ((hτp a).trans (e.apply_symm_apply u).symm)
      rw [hba, Equiv.swap_apply_left, hτ0]; simp
    · have hne1 : τ.1.symm (treeParticleIdx s b) ≠ e.symm u := fun heq ↦
        hb (Fin.succ_inj.mp (f.injective (Subtype.ext ((hτp b).symm.trans
          ((congr_arg e heq).trans (e.apply_symm_apply u))))))
      have hne2 : τ.1.symm (treeParticleIdx s b) ≠ τ.1.symm 0 := fun heq ↦
        treeParticleIdx_ne_zero s b (τ.1.symm.injective heq)
      rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, hτp b]
      simp [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero b) ((Iff.ne Fin.succ_inj).mpr hb)]
  · rw [hτ'x]
    have hne1 : τ.1.symm (treeParticleIdx s' b) ≠ e.symm u := fun heq ↦
      Finset.disjoint_left.mp (T.disjoint_nMer _ hs') (τ.2 s' b)
        ((by rw [heq, e.apply_symm_apply] : e (τ.1.symm (treeParticleIdx s' b)) = u) ▸ hu_nmer)
    have hne2 : τ.1.symm (treeParticleIdx s' b) ≠ τ.1.symm 0 := fun heq ↦
      treeParticleIdx_ne_zero s' b (τ.1.symm.injective heq)
    rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]

private noncomputable def blockFullEquiv (T : SubgraphTree G N)
    (e : Fin (N * T.numSubgraphs + 1) ≃o V) (τ : TreePerm T e) (s : Fin T.numSubgraphs)
    (hh : e (τ.1.symm 0) ∈ T.block s) : Fin (N + 1) ≃ T.block s :=
  Equiv.ofBijective
    (Fin.cases ⟨e (τ.1.symm 0), hh⟩
      (fun a ↦ ⟨e (τ.1.symm (treeParticleIdx s a)), T.mem_block_of_mem_nMer (τ.2 s a)⟩))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun x y heq ↦ by
      have hval := congr_arg Subtype.val heq
      cases x using Fin.cases <;> cases y using Fin.cases <;>
        simp only [Fin.cases_zero, Fin.cases_succ] at hval
      · rfl
      · rename_i a; exact absurd hval (fun h ↦ T.hole_notMem_nMer _ s (h ▸ τ.2 s a))
      · rename_i a; exact absurd hval.symm (fun h ↦ T.hole_notMem_nMer _ s (h ▸ τ.2 s a))
      · rename_i a₁ a₂
        have h1 := treeParticleIdx_injective (a₁ := (s, a₁)) (a₂ := (s, a₂))
          (τ.1.symm.injective (e.injective hval))
        exact congr_arg Fin.succ (congr_arg Prod.snd h1),
      (Fintype.card_fin (N + 1)).trans ((Fintype.card_coe _).trans (T.block_card s)).symm⟩)

private theorem treeHopStep_block_reach {T : SubgraphTree G N}
    {e : Fin (N * T.numSubgraphs + 1) ≃o V} {s : Fin T.numSubgraphs}
    {f g : Fin (N + 1) ≃ T.block s}
    (hreach : Relation.ReflTransGen (BlockHopStep G N (T.block s)) f g)
    {τ : TreePerm T e} (hτ0 : e (τ.1.symm 0) = (f 0).1)
    (hτp : ∀ a : Fin N, e (τ.1.symm (treeParticleIdx s a)) = (f a.succ).1) :
    ∃ τ' : TreePerm T e, Relation.ReflTransGen (TreeHopStep T e) τ τ' ∧
      e (τ'.1.symm 0) = (g 0).1 ∧
      (∀ a : Fin N, e (τ'.1.symm (treeParticleIdx s a)) = (g a.succ).1) ∧
      (∀ s' ≠ s, ∀ a : Fin N,
        τ'.1.symm (treeParticleIdx s' a) = τ.1.symm (treeParticleIdx s' a)) := by
  induction hreach generalizing τ with
  | refl => exact ⟨τ, Relation.ReflTransGen.refl, hτ0, hτp, fun _ _ _ ↦ rfl⟩
  | @tail f₁ f₂ _ hstep ih =>
    obtain ⟨τ₁, hrt₁, h10, h1p, h1o⟩ := ih hτ0 hτp
    obtain ⟨τ₂, hstep₂, h20, h2p, h2o⟩ := treeHopStep_of_blockHopStep hstep h10 h1p
    exact ⟨τ₂, hrt₁.tail hstep₂, h20, h2p, fun s' hs' a ↦ (h2o s' hs' a).trans (h1o s' hs' a)⟩

/-- Moving the hole along a walk `p` in `incidenceGraph T.block` via `TreeHopStep` without
disturbing `N`-mers outside `p.support`. -/
theorem treeHopStep_walk_hole {T : SubgraphTree G N}
    {e : Fin (N * T.numSubgraphs + 1) ≃o V} {u w : V}
    (p : (incidenceGraph T.block).Walk (Sum.inr u) (Sum.inr w))
    {τ : TreePerm T e} (hτ0 : e (τ.1.symm 0) = u) :
    ∃ τ' : TreePerm T e, Relation.ReflTransGen (TreeHopStep T e) τ τ' ∧
      e (τ'.1.symm 0) = w ∧
      (∀ s' : Fin T.numSubgraphs, Sum.inl s' ∉ p.support →
        ∀ a : Fin N, τ'.1.symm (treeParticleIdx s' a) = τ.1.symm (treeParticleIdx s' a)) := by
  suffices hgen : ∀ (n : ℕ) (u₀ : V)
      (q : (incidenceGraph T.block).Walk (Sum.inr u₀) (Sum.inr w)), q.length = n →
      ∀ {τ₀ : TreePerm T e}, e (τ₀.1.symm 0) = u₀ →
      ∃ τ' : TreePerm T e, Relation.ReflTransGen (TreeHopStep T e) τ₀ τ' ∧
        e (τ'.1.symm 0) = w ∧
        (∀ s' : Fin T.numSubgraphs, Sum.inl s' ∉ q.support →
          ∀ a : Fin N, τ'.1.symm (treeParticleIdx s' a) = τ₀.1.symm (treeParticleIdx s' a)) from
    hgen p.length u p rfl hτ0
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u₀ q hlen τ₀ h0
    cases q with
    | nil => exact ⟨τ₀, Relation.ReflTransGen.refl, h0, fun _ _ _ ↦ rfl⟩
    | @cons _ z _ h1 q' =>
      rcases z with s | v'
      · cases q' with
        | @cons _ z' _ h2 q'' =>
          rcases z' with s' | u₂
          · simp at h2
          · have hu_blk : e (τ₀.1.symm 0) ∈ T.block s := h0 ▸ h1
            let f := blockFullEquiv T e τ₀ s hu_blk
            let g := (Equiv.swap 0 (f.symm ⟨u₂, h2⟩)).trans f
            obtain ⟨τ₁, hrt₁, h10, _, h1o⟩ :=
              treeHopStep_block_reach (T.block_connected s f g) rfl (fun _ ↦ rfl)
            have h10' : e (τ₁.1.symm 0) = u₂ := by
              rw [h10]; simp [g, f, blockFullEquiv]
            obtain ⟨τ₂, hrt₂, h20, h2o⟩ := ih q''.length (by simp [← hlen]) u₂ q'' rfl h10'
            refine ⟨τ₂, hrt₁.trans hrt₂, h20, fun s_other hnot a ↦ ?_⟩
            simp only [SimpleGraph.Walk.support_cons, List.mem_cons, Sum.inl.injEq, not_or] at hnot
            exact (h2o s_other hnot.2.2 a).trans (h1o s_other hnot.2.1 a)
      · simp at h1

/-- **Global ergodicity of single-hole hops on `TreePerm T e`**: any two block-balanced
permutations `τ, σ` are connected by a sequence of single-hole hops `TreeHopStep T e`. -/
theorem treeHopStep_reflTransGen (T : SubgraphTree G N)
    (e : Fin (N * T.numSubgraphs + 1) ≃o V) (τ σ : TreePerm T e) :
    Relation.ReflTransGen (TreeHopStep T e) τ σ := by
  classical
  have hN : 0 < N := Nat.lt_of_lt_of_le (by omega) T.two_le_flavors
  set h_t : V := e (σ.1.symm 0)
  obtain ⟨p₀⟩ := T.incidence_isTree.connected (Sum.inr (e (τ.1.symm 0))) (Sum.inr h_t)
  obtain ⟨τ₀, hrt₀, hτ₀0, _⟩ := treeHopStep_walk_hole p₀ rfl
  refine hrt₀.trans ?_
  let distFn (s : Fin T.numSubgraphs) : ℕ :=
    (incidenceGraph T.block).dist (Sum.inr h_t) (Sum.inl s)
  have hmain : ∀ k : ℕ, ∀ τ₁ : TreePerm T e, e (τ₁.1.symm 0) = h_t →
      (∀ s', k ≤ distFn s' →
        ∀ a, τ₁.1.symm (treeParticleIdx s' a) = σ.1.symm (treeParticleIdx s' a)) →
      Relation.ReflTransGen (TreeHopStep T e) τ₁ σ := by
    intro k
    induction k with
    | zero =>
      intro τ₁ hτ₁0 hagree
      have heq : τ₁ = σ := Subtype.ext (Equiv.symm_bijective.injective (Equiv.ext fun x ↦ by
        obtain ⟨u, rfl⟩ := (treeIdxEquiv N T.numSubgraphs hN).surjective x
        rcases u with ⟨⟩ | ⟨s', a⟩
        · rw [treeIdxEquiv_inl]; exact e.injective hτ₁0
        · rw [treeIdxEquiv_inr]; exact hagree s' (Nat.zero_le _) a))
      subst heq; exact Relation.ReflTransGen.refl
    | succ k ih =>
      intro τ₁ hτ₁0 hagree
      suffices hcnt : ∀ n : ℕ, ∀ τ₂ : TreePerm T e, e (τ₂.1.symm 0) = h_t →
          (∀ s', k + 1 ≤ distFn s' →
            ∀ a, τ₂.1.symm (treeParticleIdx s' a) = σ.1.symm (treeParticleIdx s' a)) →
          (Finset.univ.filter fun s : Fin T.numSubgraphs ↦
            distFn s = k ∧ ∃ a : Fin N, τ₂.1.symm (treeParticleIdx s a) ≠
              σ.1.symm (treeParticleIdx s a)).card ≤ n →
          Relation.ReflTransGen (TreeHopStep T e) τ₂ σ from
        hcnt _ τ₁ hτ₁0 hagree le_rfl
      intro n
      induction n with
      | zero =>
        intro τ₂ hτ₂0 hagree₂ hcard
        refine ih τ₂ hτ₂0 fun s' hle a ↦ ?_
        rcases Nat.eq_or_lt_of_le hle with h_eq | hgt
        · by_contra hne
          have hmem : s' ∈ Finset.univ.filter fun s : Fin T.numSubgraphs ↦
              distFn s = k ∧ ∃ b : Fin N, τ₂.1.symm (treeParticleIdx s b) ≠
                σ.1.symm (treeParticleIdx s b) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, h_eq.symm, a, hne⟩
          exact absurd (Finset.card_eq_zero.mp (Nat.le_zero.mp hcard) ▸ hmem)
            (Finset.notMem_empty _)
        · exact hagree₂ s' hgt a
      | succ n ih_n =>
        intro τ₂ hτ₂0 hagree₂ hcard
        by_cases hzero : (Finset.univ.filter fun s : Fin T.numSubgraphs ↦
            distFn s = k ∧ ∃ a : Fin N, τ₂.1.symm (treeParticleIdx s a) ≠
              σ.1.symm (treeParticleIdx s a)).card = 0
        · exact ih_n τ₂ hτ₂0 hagree₂ (hzero ▸ Nat.zero_le _)
        · obtain ⟨s, hs⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hzero)
          have hs_dist : distFn s = k := (Finset.mem_filter.mp hs).2.1
          obtain ⟨p, hp, huniq_p⟩ := T.incidence_isTree.existsUnique_path (Sum.inr h_t) (Sum.inl s)
          obtain ⟨w, hw⟩ := T.incidence_isTree.connected.exists_walk_length_eq_dist
            (Sum.inr h_t) (Sum.inl s)
          have hplen : p.length = k := by
            rw [← huniq_p w (w.isPath_of_length_eq_dist hw), hw]; exact hs_dist
          set r : V := T.rootSite h_t s
          let q : (incidenceGraph T.block).Walk (Sum.inr h_t) (Sum.inr r) :=
            p.dropLast.copy rfl (T.penultimate_eq_rootSite hp)
          have hq_dist : ∀ s' : Fin T.numSubgraphs, Sum.inl s' ∈ q.support → distFn s' < k := by
            intro s' hmem
            have hmem' : (Sum.inl s' : Fin T.numSubgraphs ⊕ V) ∈ p.dropLast.support := by
              simpa [q] using hmem
            have hle1 : distFn s' ≤ (p.dropLast.takeUntil (Sum.inl s') hmem').length :=
              SimpleGraph.dist_le _
            have hle2 : (p.dropLast.takeUntil (Sum.inl s') hmem').length ≤ p.dropLast.length :=
              SimpleGraph.Walk.length_takeUntil_le_length _ _
            have hp_pos : 1 ≤ p.length := by
              cases p with
              | cons _ _ => simp
            rw [SimpleGraph.Walk.length_dropLast, hplen] at hle2
            omega
          obtain ⟨τ₃, hrt₃, h30, h3o⟩ := treeHopStep_walk_hole q hτ₂0
          let f := blockFullEquiv T e τ₃ s (h30 ▸ T.rootSite_mem_block h_t s)
          let g : Fin (N + 1) ≃ T.block s :=
            Equiv.ofBijective
              (Fin.cases ⟨r, T.rootSite_mem_block h_t s⟩
                (fun a ↦ ⟨e (σ.1.symm (treeParticleIdx s a)), T.mem_block_of_mem_nMer (σ.2 s a)⟩))
              ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun x y heq ↦ by
                have hval := congr_arg Subtype.val heq
                cases x using Fin.cases <;> cases y using Fin.cases <;>
                  simp only [Fin.cases_zero, Fin.cases_succ] at hval
                · rfl
                · rename_i a
                  exact False.elim ((T.mem_nMer_iff.mp
                    (hval.symm ▸ σ.2 s a : r ∈ T.nMer (e (σ.1.symm 0)) s)).1 rfl)
                · rename_i a
                  exact False.elim ((T.mem_nMer_iff.mp
                    (hval ▸ σ.2 s a : r ∈ T.nMer (e (σ.1.symm 0)) s)).1 rfl)
                · rename_i a₁ a₂
                  exact congr_arg Fin.succ (congr_arg Prod.snd
                    (treeParticleIdx_injective (a₁ := (s, a₁)) (a₂ := (s, a₂))
                      (σ.1.symm.injective (e.injective hval)))),
                (Fintype.card_fin (N + 1)).trans
                  ((Fintype.card_coe _).trans (T.block_card s)).symm⟩)
          obtain ⟨τ₄, hrt₄, h40, h4p, h4o⟩ :=
            treeHopStep_block_reach (T.block_connected s f g) rfl (fun _ ↦ rfl)
          have h40' : e (τ₄.1.symm 0) = r := by
            rw [h40]; simp [g, Equiv.ofBijective_apply]
          obtain ⟨τ₅, hrt₅, h50, h5o⟩ := treeHopStep_walk_hole q.reverse h40'
          refine (hrt₃.trans (hrt₄.trans hrt₅)).trans (ih_n τ₅ h50 (fun s' hle a ↦ ?_) ?_)
          · have hnot_q : Sum.inl s' ∉ q.support := fun hm ↦ by linarith [hq_dist s' hm]
            have hnot_qr : Sum.inl s' ∉ q.reverse.support := by
              rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse]
            have hs_ne : s' ≠ s := fun heq ↦ by subst heq; omega
            rw [h5o s' hnot_qr a, h4o s' hs_ne a, h3o s' hnot_q a, hagree₂ s' hle a]
          · have hsub : (Finset.univ.filter fun s' : Fin T.numSubgraphs ↦
                distFn s' = k ∧ ∃ a : Fin N, τ₅.1.symm (treeParticleIdx s' a) ≠
                  σ.1.symm (treeParticleIdx s' a)) ⊆
              (Finset.univ.filter fun s' : Fin T.numSubgraphs ↦
                distFn s' = k ∧ ∃ a : Fin N, τ₂.1.symm (treeParticleIdx s' a) ≠
                  σ.1.symm (treeParticleIdx s' a)).erase s := by
              intro s' hs'
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hs' ⊢
              have hs_ne : s' ≠ s := fun heq ↦ by
                subst heq; obtain ⟨a, ha⟩ := hs'.2
                have hnot_qr : Sum.inl s' ∉ q.reverse.support := by
                  rw [SimpleGraph.Walk.support_reverse, List.mem_reverse]
                  intro hm; linarith [hq_dist s' hm]
                apply ha; rw [h5o s' hnot_qr a]; apply e.injective
                rw [h4p a]; simp [g, Equiv.ofBijective_apply]
              refine ⟨hs_ne, hs'.1, ?_⟩
              have hnot_q : Sum.inl s' ∉ q.support := fun hm ↦ by linarith [hq_dist s' hm]
              have hnot_qr : Sum.inl s' ∉ q.reverse.support := by
                rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse]
              obtain ⟨a, ha⟩ := hs'.2
              refine ⟨a, ?_⟩; rwa [h5o s' hnot_qr a, h4o s' hs_ne a, h3o s' hnot_q a] at ha
            have hle_er := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem hs] at hle_er
            omega
  refine hmain (Fintype.card (Fin T.numSubgraphs ⊕ V)) τ₀ hτ₀0 fun s' hle _ ↦ ?_
  obtain ⟨w, hw⟩ :=
    T.incidence_isTree.connected.exists_walk_length_eq_dist (Sum.inr h_t) (Sum.inl s')
  have hlt : distFn s' < Fintype.card (Fin T.numSubgraphs ⊕ V) := by
    dsimp only [distFn]; rw [← hw]; exact (w.isPath_of_length_eq_dist hw).length_lt
  omega

/-- Negated block-balanced Hamiltonian matrix `-hubbardTreeMatrix T params e` is
block-irreducible (Section III, lines 320–322). -/
theorem neg_hubbardTreeMatrix_isBlockIrreducible (T : SubgraphTree G N) (params : HubbardParams G)
    (e : Fin (N * T.numSubgraphs + 1) ≃o V) [Fintype (TreePerm T e)] [DecidableEq (TreePerm T e)] :
    (-hubbardTreeMatrix T params e).IsBlockIrreducible := by
  classical
  refine ⟨inferInstance, fun ⟨S, ⟨σ₀, hσ₀⟩, hSne, hzero⟩ ↦ ?_⟩
  obtain ⟨τ₀, hτ₀⟩ : ∃ τ₀ : TreePerm T e, τ₀ ∉ S := by
    by_contra hall; push Not at hall; exact hSne (Finset.eq_univ_iff_forall.mpr hall)
  have hclosed : ∀ x, Relation.ReflTransGen (TreeHopStep T e) σ₀ x → x ∈ S := by
    intro x hreach
    induction hreach with
    | refl => exact hσ₀
    | @tail a b _ hstep ih =>
      by_cases hb : b ∈ S
      · exact hb
      · exfalso
        have hne : b ≠ a := fun heq ↦ hb (heq ▸ ih)
        have h0 : (-hubbardTreeMatrix T params e) b a = 0 := hzero b hb a ih
        rw [Matrix.neg_apply, hubbardTreeMatrix_of_ne T params e hne, ite_eq_left hstep,
          neg_neg] at h0
        obtain ⟨u, hadj, hb_eq⟩ := hstep
        have hb0 : e (b.1.symm 0) = u := by rw [hb_eq, Equiv.Perm.mul_def]; simp
        rw [hb0] at h0
        exact (ne_of_gt (params.t_pos hadj)) h0
  exact hτ₀ (hclosed τ₀ (treeHopStep_reflTransGen T e σ₀ τ₀))

/-- Permutation of `Fin (N * T.numSubgraphs + 1)` fixing `0` and permuting flavors within each
block `s` by `π s : Equiv.Perm (Fin N)`. -/
noncomputable def multiBlockFlavorPerm (T : SubgraphTree G N) (hN : 0 < N)
    (π : Fin T.numSubgraphs → Equiv.Perm (Fin N)) :
    Equiv.Perm (Fin (N * T.numSubgraphs + 1)) :=
  (treeIdxEquiv N T.numSubgraphs hN).symm.trans
    ((Equiv.sumCongr (Equiv.refl Unit) (Equiv.prodCongrRight π)).trans
      (treeIdxEquiv N T.numSubgraphs hN))

omit [LinearOrder V] in
/-- `multiBlockFlavorPerm` fixes the hole index `0`. -/
@[simp]
theorem multiBlockFlavorPerm_zero (T : SubgraphTree G N) (hN : 0 < N)
    (π : Fin T.numSubgraphs → Equiv.Perm (Fin N)) :
    multiBlockFlavorPerm T hN π 0 = 0 := by
  change treeIdxEquiv N T.numSubgraphs hN
    (Equiv.sumCongr (Equiv.refl Unit) (Equiv.prodCongrRight π)
      ((treeIdxEquiv N T.numSubgraphs hN).symm 0)) = 0
  rw [treeIdxEquiv_symm_zero]; exact treeIdxEquiv_inl N T.numSubgraphs hN

omit [LinearOrder V] in
/-- `multiBlockFlavorPerm` maps `treeParticleIdx s a` to `treeParticleIdx s (π s a)`. -/
@[simp]
theorem multiBlockFlavorPerm_particle (T : SubgraphTree G N) (hN : 0 < N)
    (π : Fin T.numSubgraphs → Equiv.Perm (Fin N)) (s : Fin T.numSubgraphs) (a : Fin N) :
    multiBlockFlavorPerm T hN π (treeParticleIdx s a) = treeParticleIdx s (π s a) := by
  change treeIdxEquiv N T.numSubgraphs hN
    (Equiv.sumCongr (Equiv.refl Unit) (Equiv.prodCongrRight π)
      ((treeIdxEquiv N T.numSubgraphs hN).symm (treeParticleIdx s a))) = _
  rw [treeIdxEquiv_symm_particle]; exact treeIdxEquiv_inr N T.numSubgraphs hN s (π s a)

/-- Action of `π : Fin T.numSubgraphs → Equiv.Perm (Fin N)` on `TreePerm T e`. -/
noncomputable def actTreePerm (T : SubgraphTree G N)
    (e : Fin (N * T.numSubgraphs + 1) ≃o V) (hN : 0 < N)
    (π : Fin T.numSubgraphs → Equiv.Perm (Fin N)) (σ : TreePerm T e) : TreePerm T e :=
  ⟨multiBlockFlavorPerm T hN π * σ.1, fun s a ↦ by
    set g := multiBlockFlavorPerm T hN π
    have hg0 : g.symm 0 = 0 := (Equiv.symm_apply_eq g).mpr (multiBlockFlavorPerm_zero T hN π).symm
    have hgp : g.symm (treeParticleIdx s a) = treeParticleIdx s ((π s).symm a) :=
      (Equiv.symm_apply_eq g).mpr (by rw [multiBlockFlavorPerm_particle, Equiv.apply_symm_apply])
    rw [Equiv.Perm.mul_def, Equiv.symm_trans_apply, Equiv.symm_trans_apply, hg0, hgp]
    exact σ.2 s ((π s).symm a)⟩

/-- Underlying permutation of `actTreePerm T e hN π σ`. -/
@[simp]
theorem actTreePerm_coe (T : SubgraphTree G N) (e : Fin (N * T.numSubgraphs + 1) ≃o V)
    (hN : 0 < N) (π : Fin T.numSubgraphs → Equiv.Perm (Fin N)) (σ : TreePerm T e) :
    (actTreePerm T e hN π σ).1 = multiBlockFlavorPerm T hN π * σ.1 := by
  unfold actTreePerm; rfl

/-- `actTreePerm T e hN π` is a bijection on `TreePerm T e`. -/
theorem actTreePerm_bijective (T : SubgraphTree G N)
    (e : Fin (N * T.numSubgraphs + 1) ≃o V) (hN : 0 < N)
    (π : Fin T.numSubgraphs → Equiv.Perm (Fin N)) :
    Function.Bijective (actTreePerm T e hN π) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨actTreePerm T e hN (fun s ↦ (π s).symm),
    fun σ ↦ Subtype.ext (Equiv.ext fun x ↦ ?_), fun σ ↦ Subtype.ext (Equiv.ext fun x ↦ ?_)⟩
  · obtain ⟨u, hu⟩ := (treeIdxEquiv N T.numSubgraphs hN).surjective (σ.1 x)
    change multiBlockFlavorPerm T hN (fun s ↦ (π s).symm)
      (multiBlockFlavorPerm T hN π (σ.1 x)) = σ.1 x
    rw [← hu]; rcases u with _ | ⟨s, a⟩
    · rw [treeIdxEquiv_inl, multiBlockFlavorPerm_zero, multiBlockFlavorPerm_zero]
    · rw [treeIdxEquiv_inr, multiBlockFlavorPerm_particle, multiBlockFlavorPerm_particle,
        Equiv.symm_apply_apply]
  · obtain ⟨u, hu⟩ := (treeIdxEquiv N T.numSubgraphs hN).surjective (σ.1 x)
    change multiBlockFlavorPerm T hN π
      (multiBlockFlavorPerm T hN (fun s ↦ (π s).symm) (σ.1 x)) = σ.1 x
    rw [← hu]; rcases u with _ | ⟨s, a⟩
    · rw [treeIdxEquiv_inl, multiBlockFlavorPerm_zero, multiBlockFlavorPerm_zero]
    · rw [treeIdxEquiv_inr, multiBlockFlavorPerm_particle, multiBlockFlavorPerm_particle,
        Equiv.apply_symm_apply]

/-- Invariance of `hubbardTreeMatrix T params e` under `actTreePerm T e hN π`. -/
theorem hubbardTreeMatrix_actTreePerm (T : SubgraphTree G N) (params : HubbardParams G)
    (e : Fin (N * T.numSubgraphs + 1) ≃o V) [Fintype (TreePerm T e)] [DecidableEq (TreePerm T e)]
    (hN : 0 < N) (π : Fin T.numSubgraphs → Equiv.Perm (Fin N)) (σ τ : TreePerm T e) :
    hubbardTreeMatrix T params e (actTreePerm T e hN π σ) (actTreePerm T e hN π τ) =
      hubbardTreeMatrix T params e σ τ := by
  classical
  set g := multiBlockFlavorPerm T hN π
  have hg0 : g.symm 0 = 0 := (Equiv.symm_apply_eq g).mpr (multiBlockFlavorPerm_zero T hN π).symm
  have hσ0 : (actTreePerm T e hN π σ).1.symm 0 = σ.1.symm 0 := by
    change (g * σ.1).symm 0 = _; rw [Equiv.Perm.mul_def, Equiv.symm_trans_apply, hg0]
  by_cases hστ : σ = τ
  · subst hστ
    rw [hubbardTreeMatrix_eq_fockInner, hubbardTreeMatrix_eq_fockInner, hubbardOp_signedPermState,
      hubbardOp_signedPermState]
    have hprof : occProfile (permSingleHoleState e (treeFlavor N T.numSubgraphs)
          (actTreePerm T e hN π σ).1).toModeSet =
        occProfile (permSingleHoleState e (treeFlavor N T.numSubgraphs) σ.1).toModeSet := by
      ext v; rw [occProfile_permSingleHoleState, occProfile_permSingleHoleState, hσ0]
    rw [hprof, fockInner_add_right, fockInner_add_right, fockInner_smul_right,
      fockInner_smul_right, fockInner_signedPermState, fockInner_signedPermState, ite_eq_left rfl,
      ite_eq_left rfl, fockInner_sum_right, fockInner_sum_right]
    congr 1; refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [hσ0]; by_cases hadj : G.Adj (e (σ.1.symm 0)) u
    · rw [ite_eq_left hadj, ite_eq_left hadj, fockInner_smul_right, fockInner_smul_right]
      congr 1
      have hbal1 : IsTreeBlockBalanced T e
          ((actTreePerm T e hN π σ).1 * Equiv.swap (e.symm u) (σ.1.symm 0)) :=
        hσ0 ▸ isTreeBlockBalanced_mul_swap_of_adj (actTreePerm T e hN π σ) (hσ0.symm ▸ hadj)
      have hbal2 : IsTreeBlockBalanced T e (σ.1 * Equiv.swap (e.symm u) (σ.1.symm 0)) :=
        isTreeBlockBalanced_mul_swap_of_adj σ hadj
      rw [fockInner_signedPermState T e (actTreePerm T e hN π σ) ⟨_, hbal1⟩,
        fockInner_signedPermState T e σ ⟨_, hbal2⟩]
      have hne1 : actTreePerm T e hN π σ ≠ ⟨_, hbal1⟩ := fun heq ↦ by
        have h1 := Equiv.congr_fun (congr_arg Subtype.val heq) (σ.1.symm 0)
        have h2 := (actTreePerm T e hN π σ).1.injective h1
        simp only [Equiv.swap_apply_right] at h2
        exact (G.ne_of_adj hadj) ((congr_arg e h2).trans (e.apply_symm_apply u))
      have hne2 : σ ≠ ⟨_, hbal2⟩ := fun heq ↦ by
        have h1 := Equiv.congr_fun (congr_arg Subtype.val heq) (σ.1.symm 0)
        have h2 := σ.1.injective h1
        simp only [Equiv.swap_apply_right] at h2
        exact (G.ne_of_adj hadj) ((congr_arg e h2).trans (e.apply_symm_apply u))
      rw [ite_eq_right hne1, ite_eq_right hne2]
    · rw [ite_eq_right hadj, ite_eq_right hadj, fockInner_zero_right, fockInner_zero_right]
  · have hne' : actTreePerm T e hN π σ ≠ actTreePerm T e hN π τ := fun h ↦
      hστ ((actTreePerm_bijective T e hN π).injective h)
    have hτ0 : (actTreePerm T e hN π τ).1.symm 0 = τ.1.symm 0 := by
      change (g * τ.1).symm 0 = _; rw [Equiv.Perm.mul_def, Equiv.symm_trans_apply, hg0]
    rw [hubbardTreeMatrix_of_ne T params e hne', hubbardTreeMatrix_of_ne T params e hστ, hσ0, hτ0]
    have hiff : TreeHopStep T e (actTreePerm T e hN π τ) (actTreePerm T e hN π σ) ↔
        TreeHopStep T e τ σ := by
      simp only [TreeHopStep, hτ0]
      refine ⟨fun ⟨u, hadj, heq⟩ ↦ ⟨u, hadj, mul_left_cancel (a := g) ?_⟩,
        fun ⟨u, hadj, heq⟩ ↦ ⟨u, hadj, ?_⟩⟩
      · simpa [actTreePerm, g, mul_assoc] using heq
      · change g * σ.1 = (g * τ.1) * Equiv.swap (e.symm u) (τ.1.symm 0)
        rw [heq, mul_assoc]
    by_cases hh : TreeHopStep T e τ σ
    · rw [ite_eq_left (hiff.mpr hh), ite_eq_left hh]
    · rw [ite_eq_right (fun h ↦ hh (hiff.mp h)), ite_eq_right hh]

end TreePerronFrobenius

end Papers.arxiv_2307_09500

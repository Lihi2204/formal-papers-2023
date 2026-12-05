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

public import Mathlib.Data.Finset.NoncommProd
public import Papers.arxiv_2307_09500.SubgraphTree.GroundState

/-!
# Non-Local Fermionic Representation of Block-Local `SU(2)` Operators

This module formalizes the non-local fermionic representation of the block-local `SU(2)` raising
and lowering operators on a subgraph tree `T : SubgraphTree G 2` and their commutation relations
in the single-hole sector:

1. **Branch partition**: `branchSites T s v` collects all sites `i` whose unique path to subgraph
   `s` enters through `v ∈ T.block s`, partitioning `V`.
2. **Non-local operators**: defines `holeNumOp`, `pairRaiseLowerOp`, `prodNumExcept`, and the
   non-local operator `scriptSOp T s a b` on `FockSpace V 2`.
3. **Single-hole projection and commutators**: defines the single-hole projector `singleHoleProj`,
   proves `scriptSOp T s a b ψ = treeFlavorRaiseLower T s a b ψ` on `SingleHoleSubspace`, and
   verifies vanishing of the single-hole projected commutators of `scriptSOp T s a b` with
   `hoppingOp`, `siteNumOp`, and `hubbardOp`.

## Main declarations

* `branchSites`, `mem_branchSites_iff`, `mem_branchSites_of_hole_notMem`,
  `nMer_eq_erase_of_mem_branchSites`: branch site partition around a subgraph block.
* `holeNumOp`, `pairRaiseLowerOp`, `commute_siteNumOp`, `prodNumExcept`, `scriptSOp`:
  non-local fermionic expression for block-local `SU(2)` spin raising/lowering operators.
* `singleHoleProj`, `singleHoleProj_fockBasis`, `singleHoleProj_comp_self`,
  `singleHoleProj_eq_self_iff`: orthogonal projector onto `SingleHoleSubspace`.
* `scriptSOp_eq_treeFlavorRaiseLower_singleHole`: equivalence on `SingleHoleSubspace`.
* `singleHoleProj_comp_commutator_hoppingOp`, `singleHoleProj_comp_commutator_siteNumOp`,
  `singleHoleProj_comp_commutator_hubbardOp`: single-hole projected commutator identities.

## Source correspondence

* `main.tex` (`arXiv:2307.09500v1`), Appendix B.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2307_09500

/-! ### 1. Branch site partition around a subgraph block -/

section BranchSites

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {N : ℕ}

/-- Set of sites in the `v`-branch of subgraph `s` in `T`, i.e., sites `i` whose root site in
`T.block s` is `v`. -/
noncomputable def branchSites (T : SubgraphTree G N) (s : Fin T.numSubgraphs) (v : V) :
    Finset V :=
  Finset.univ.filter fun i ↦ T.rootSite i s = v

/-- Definitional expansion of `branchSites`. -/
theorem branchSites_def (T : SubgraphTree G N) (s : Fin T.numSubgraphs) (v : V) :
    branchSites T s v = Finset.univ.filter fun i ↦ T.rootSite i s = v := by
  unfold branchSites; rfl

/-- Membership characterization for `branchSites`. -/
@[simp]
theorem mem_branchSites_iff (T : SubgraphTree G N) (s : Fin T.numSubgraphs) (v i : V) :
    i ∈ branchSites T s v ↔ T.rootSite i s = v := by
  simp [branchSites_def]

/-- Every site `i` belongs to `branchSites T s (T.rootSite i s)`. -/
theorem mem_branchSites_rootSite (T : SubgraphTree G N) (s : Fin T.numSubgraphs) (i : V) :
    i ∈ branchSites T s (T.rootSite i s) :=
  (mem_branchSites_iff T s (T.rootSite i s) i).mpr rfl

/-- If `branchSites T s v` is nonempty (contains some `i`), then `v ∈ T.block s`. -/
theorem mem_block_of_mem_branchSites (T : SubgraphTree G N) {s : Fin T.numSubgraphs} {v i : V}
    (hi : i ∈ branchSites T s v) : v ∈ T.block s := by
  rw [← (mem_branchSites_iff T s v i).mp hi]
  exact T.rootSite_mem_block i s

/-- If `v ∈ T.block s` and `v ∉ T.nMer h s`, then the hole site `h` lies in
`branchSites T s v`. -/
theorem mem_branchSites_of_hole_notMem (T : SubgraphTree G N) (s : Fin T.numSubgraphs) {h v : V}
    (hv : v ∈ T.block s) (hnot : v ∉ T.nMer h s) : h ∈ branchSites T s v := by
  rw [mem_branchSites_iff]
  by_contra hne
  exact hnot (T.mem_nMer_iff.mpr ⟨Ne.symm hne, hv⟩)

/-- For every site `i ∈ branchSites T s v`, the `N`-mer `T.nMer i s` equals
`(T.block s).erase v`. -/
theorem nMer_eq_erase_of_mem_branchSites (T : SubgraphTree G N) (s : Fin T.numSubgraphs) {v i : V}
    (hi : i ∈ branchSites T s v) : T.nMer i s = (T.block s).erase v := by
  rw [T.nMer_def, (mem_branchSites_iff T s v i).mp hi]

/-- Branch sets attached to distinct vertices `v₁ ≠ v₂` are disjoint. -/
theorem disjoint_branchSites (T : SubgraphTree G N) (s : Fin T.numSubgraphs) {v₁ v₂ : V}
    (hne : v₁ ≠ v₂) : Disjoint (branchSites T s v₁) (branchSites T s v₂) := by
  refine Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ ?_
  rw [mem_branchSites_iff] at hi₁ hi₂
  exact hne (hi₁.symm.trans hi₂)

/-- The branch sets `branchSites T s v` for `v ∈ T.block s` cover all sites `V`. -/
theorem biUnion_branchSites (T : SubgraphTree G N) (s : Fin T.numSubgraphs) :
    (T.block s).biUnion (branchSites T s) = Finset.univ := by
  ext i
  simp only [Finset.mem_biUnion, mem_branchSites_iff, Finset.mem_univ, iff_true]
  exact ⟨T.rootSite i s, T.rootSite_mem_block i s, rfl⟩

end BranchSites

/-! ### 2. Non-local raising/lowering operators -/

section NonlocalOperators

section BasicOps

variable {V : Type*} [DecidableEq V] {N : ℕ}

/-- On-site hole number operator `1 - siteNumOp i` at site `i`. -/
noncomputable def holeNumOp (i : V) : Module.End ℝ (FockSpace V N) :=
  1 - siteNumOp i

/-- Definitional expansion of `holeNumOp`. -/
theorem holeNumOp_def (i : V) :
    (holeNumOp (V := V) (N := N) i : Module.End ℝ (FockSpace V N)) = 1 - siteNumOp i := by
  unfold holeNumOp; rfl

/-- Evaluation of `holeNumOp i` on a Fock state `ψ`. -/
theorem holeNumOp_apply (i : V) (ψ : FockSpace V N) :
    holeNumOp i ψ = ψ - siteNumOp i ψ := by
  simp [holeNumOp_def]

/-- Flavor raising/lowering operator `∑ x ∈ B, c†_{x,a} c_{x,b}` supported on site subset `B`. -/
noncomputable def pairRaiseLowerOp (B : Finset V) (a b : Fin N) : Module.End ℝ (FockSpace V N) :=
  ∑ x ∈ B, createOp x a ∘ₗ annihilateOp x b

/-- Definitional expansion of `pairRaiseLowerOp`. -/
theorem pairRaiseLowerOp_def (B : Finset V) (a b : Fin N) :
    (pairRaiseLowerOp (V := V) (N := N) B a b : Module.End ℝ (FockSpace V N)) =
      ∑ x ∈ B, createOp x a ∘ₗ annihilateOp x b := by
  unfold pairRaiseLowerOp; rfl

/-- Evaluation of `pairRaiseLowerOp B a b` on a Fock state `ψ`. -/
@[simp]
theorem pairRaiseLowerOp_apply (B : Finset V) (a b : Fin N) (ψ : FockSpace V N) :
    pairRaiseLowerOp B a b ψ = ∑ x ∈ B, createOp x a (annihilateOp x b ψ) := by
  simp [pairRaiseLowerOp_def]

private lemma commute_numOp (j₁ j₂ : V) (a₁ a₂ : Fin N) :
    Commute (numOp (V := V) (N := N) j₁ a₁) (numOp j₂ a₂) := by
  by_cases h : (j₁, a₁) = (j₂, a₂)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact Commute.refl _
  · refine LinearMap.ext fun ψ ↦ ?_
    change createOp j₁ a₁ (annihilateOp j₁ a₁ (createOp j₂ a₂ (annihilateOp j₂ a₂ ψ))) =
      createOp j₂ a₂ (annihilateOp j₂ a₂ (createOp j₁ a₁ (annihilateOp j₁ a₁ ψ)))
    have hca1 := annihilateOp_createOp_of_ne h (annihilateOp j₂ a₂ ψ)
    have haa := LinearMap.congr_fun (annihilateOp_comp_annihilateOp_anticomm j₁ j₂ a₁ a₂) ψ
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply] at haa
    have hcc := LinearMap.congr_fun
      (createOp_comp_createOp_anticomm j₁ j₂ a₁ a₂) (annihilateOp j₂ a₂ (annihilateOp j₁ a₁ ψ))
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply] at hcc
    have hca2 := annihilateOp_createOp_of_ne (Ne.symm h) (annihilateOp j₁ a₁ ψ)
    rw [hca1, eq_neg_of_add_eq_zero_left haa, hca2]
    simp only [map_neg, neg_neg]
    rw [eq_neg_of_add_eq_zero_left hcc]

/-- On-site number operators at any two sites commute: `[n_{j₁}, n_{j₂}] = 0`. -/
theorem commute_siteNumOp (j₁ j₂ : V) :
    Commute (siteNumOp (V := V) (N := N) j₁) (siteNumOp j₂) := by
  rw [siteNumOp_def, siteNumOp_def]
  exact Commute.sum_left Finset.univ _ _ fun a₁ _ ↦
    Commute.sum_right Finset.univ _ _ fun a₂ _ ↦ commute_numOp j₁ j₂ a₁ a₂

end BasicOps

section TreeNonlocalOps

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {N : ℕ}

/-- Product of on-site number operators `siteNumOp j` over all sites `j` outside
`{i} ∪ ((T.block s).erase v)`. -/
noncomputable def prodNumExcept (T : SubgraphTree G N) (s : Fin T.numSubgraphs) (v i : V) :
    Module.End ℝ (FockSpace V N) :=
  ((Finset.univ \ (T.block s).erase v).erase i).noncommProd siteNumOp
    fun x _ y _ _ ↦ commute_siteNumOp x y

/-- Definitional expansion of `prodNumExcept`. -/
theorem prodNumExcept_def (T : SubgraphTree G N) (s : Fin T.numSubgraphs) (v i : V) :
    (prodNumExcept (V := V) (N := N) T s v i : Module.End ℝ (FockSpace V N)) =
      ((Finset.univ \ (T.block s).erase v).erase i).noncommProd siteNumOp
        fun x _ y _ _ ↦ commute_siteNumOp x y := by
  unfold prodNumExcept; rfl

/-- Non-local fermionic representation of the block-local `SU(2)` raising/lowering operator on
subgraph `s` of a `2`-flavor subgraph tree `T : SubgraphTree G 2`. -/
noncomputable def scriptSOp (T : SubgraphTree G 2) (s : Fin T.numSubgraphs) (a b : Fin 2) :
    Module.End ℝ (FockSpace V 2) :=
  ∑ v ∈ T.block s, (∑ i ∈ branchSites T s v, holeNumOp i ∘ₗ prodNumExcept T s v i) ∘ₗ
    pairRaiseLowerOp ((T.block s).erase v) a b

/-- Definitional expansion of `scriptSOp`. -/
theorem scriptSOp_def (T : SubgraphTree G 2) (s : Fin T.numSubgraphs) (a b : Fin 2) :
    (scriptSOp (V := V) T s a b : Module.End ℝ (FockSpace V 2)) =
      ∑ v ∈ T.block s, (∑ i ∈ branchSites T s v, holeNumOp i ∘ₗ prodNumExcept T s v i) ∘ₗ
        pairRaiseLowerOp ((T.block s).erase v) a b := by
  unfold scriptSOp; rfl

/-- Evaluation of `scriptSOp T s a b` on a Fock state `ψ`. -/
theorem scriptSOp_apply (T : SubgraphTree G 2) (s : Fin T.numSubgraphs) (a b : Fin 2)
    (ψ : FockSpace V 2) :
    scriptSOp T s a b ψ = ∑ v ∈ T.block s, ∑ i ∈ branchSites T s v,
      holeNumOp i (prodNumExcept T s v i (pairRaiseLowerOp ((T.block s).erase v) a b ψ)) := by
  simp only [scriptSOp_def, LinearMap.sum_apply, LinearMap.comp_apply]

end TreeNonlocalOps

end NonlocalOperators

/-! ### 3. Orthogonal projector onto the single-hole subspace -/

section SingleHoleProjector

variable {V : Type*} [Fintype V] [LinearOrder V] {N : ℕ}

/-- Orthogonal projector onto `SingleHoleSubspace` in the occupation-subset basis `fockBasis`. -/
noncomputable def singleHoleProj : Module.End ℝ (FockSpace V N) :=
  fockBasis.constr ℝ fun S ↦ @ite _ (IsSingleHoleConfig S) (Classical.propDecidable _)
    (fockBasis S) 0

/-- Action of `singleHoleProj` on a Fock basis vector `fockBasis S`. -/
@[simp]
theorem singleHoleProj_fockBasis (S : Finset (V ×ₗ Fin N)) [Decidable (IsSingleHoleConfig S)] :
    singleHoleProj (fockBasis S) = if IsSingleHoleConfig S then fockBasis S else 0 := by
  simp only [singleHoleProj, Module.Basis.constr_basis]
  congr 1

/-- Action of `singleHoleProj` on a single-hole Fock basis vector `fockBasis c.toModeSet`. -/
theorem singleHoleProj_fockBasis_singleHole (c : SingleHoleState V N) :
    singleHoleProj (fockBasis c.toModeSet) = fockBasis c.toModeSet := by
  classical
  rw [singleHoleProj_fockBasis,
    ite_eq_left_iff.mpr fun hn ↦ absurd c.isSingleHoleConfig_toModeSet hn]

/-- `singleHoleProj` is idempotent: `singleHoleProj ∘ₗ singleHoleProj = singleHoleProj`. -/
theorem singleHoleProj_comp_self :
    (singleHoleProj : Module.End ℝ (FockSpace V N)) ∘ₗ singleHoleProj = singleHoleProj := by
  classical
  refine fockBasis.ext fun S ↦ ?_
  rw [LinearMap.comp_apply, singleHoleProj_fockBasis]
  by_cases h : IsSingleHoleConfig S
  · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h hn, singleHoleProj_fockBasis,
      ite_eq_left_iff.mpr fun hn ↦ absurd h hn]
  · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp h, map_zero]

/-- Idempotence of `singleHoleProj` on vectors. -/
theorem singleHoleProj_apply_idem (ψ : FockSpace V N) :
    singleHoleProj (singleHoleProj ψ) = singleHoleProj ψ := by
  rw [← LinearMap.comp_apply, singleHoleProj_comp_self]

/-- Every image vector `singleHoleProj ψ` lies in `SingleHoleSubspace`. -/
theorem singleHoleProj_mem_singleHoleSubspace (ψ : FockSpace V N) :
    singleHoleProj ψ ∈ SingleHoleSubspace (V := V) (N := N) := by
  classical
  rw [← fockBasis.sum_repr ψ, map_sum]
  refine Submodule.sum_mem _ fun S _ ↦ ?_
  rw [map_smul, singleHoleProj_fockBasis]
  by_cases h : IsSingleHoleConfig S
  · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h hn]
    exact Submodule.smul_mem _ _ (fockBasis_mem_singleHoleSubspace h)
  · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp h, smul_zero]
    exact Submodule.zero_mem _

/-- A state `ψ` lies in `SingleHoleSubspace` if and only if `singleHoleProj ψ = ψ`. -/
theorem singleHoleProj_eq_self_iff {ψ : FockSpace V N} :
    singleHoleProj ψ = ψ ↔ ψ ∈ SingleHoleSubspace (V := V) (N := N) := by
  refine ⟨fun h ↦ h ▸ singleHoleProj_mem_singleHoleSubspace ψ, fun hψ ↦ ?_⟩
  refine Submodule.span_induction (fun _ ⟨S, hS, heq⟩ ↦ heq ▸ by
      classical rw [singleHoleProj_fockBasis, ite_eq_left_iff.mpr fun hn ↦ absurd hS hn])
    (by simp) (fun _ _ _ _ hx hy ↦ by rw [map_add, hx, hy])
    (fun r _ _ hx ↦ by rw [map_smul, hx]) hψ

end SingleHoleProjector

/-! ### 4. Single-hole equivalence and projected commutator identities -/

section EquivalenceAndCommutation

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} {N : ℕ}

private lemma span_singleHole_eq {p : FockSpace V N → Prop} (hp0 : p 0)
    (hpadd : ∀ x y, p x → p y → p (x + y)) (hpsmul : ∀ (r : ℝ) x, p x → p (r • x))
    (hpbasis : ∀ c : SingleHoleState V N, p (fockBasis c.toModeSet))
    {ψ : FockSpace V N} (hψ : ψ ∈ SingleHoleSubspace (V := V) (N := N)) : p ψ :=
  Submodule.span_induction (fun _ ⟨_, hS', heq⟩ ↦ heq ▸ by
    obtain ⟨c, rfl, _⟩ := existsUnique_singleHoleState_of_isSingleHoleConfig hS'; exact hpbasis c)
    hp0 (fun _ _ _ _ hx hy ↦ hpadd _ _ hx hy) (fun r _ _ hx ↦ hpsmul r _ hx) hψ

private lemma occProfile_singleHoleState (c : SingleHoleState V N) (w : V) :
    occProfile c.toModeSet w = if w = c.hole then 0 else 1 := by
  classical
  change (c.toModeSet.filter (fun p ↦ (ofLex p).1 = w)).card = _
  by_cases hw : w = c.hole
  · subst hw
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn), Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    intro p hp hpw
    rw [SingleHoleState.mem_toModeSet, hpw, c.occ_hole] at hp
    cases hp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hw]
    obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.mp (c.occ_ne_none_of_ne hw)
    have hfilt : c.toModeSet.filter (fun p ↦ (ofLex p).1 = w) = {modeIdx w d} := by
      ext p
      simp only [Finset.mem_filter, SingleHoleState.mem_toModeSet, Finset.mem_singleton]
      refine ⟨fun ⟨hp, hpw⟩ ↦ ?_, fun h ↦ h ▸ ⟨hd, rfl⟩⟩
      rw [hpw, hd] at hp
      exact ofLex_inj.mp (Prod.ext hpw (Option.some.inj hp.symm))
    rw [hfilt, Finset.card_singleton]

/-- Action of `siteNumOp i` on a single-hole Fock basis vector `fockBasis c.toModeSet`. -/
theorem siteNumOp_fockBasis_singleHole (i : V) (c : SingleHoleState V N) :
    siteNumOp i (fockBasis c.toModeSet) = if i = c.hole then 0 else fockBasis c.toModeSet := by
  rw [siteNumOp_fockBasis]
  change (occProfile c.toModeSet i : ℝ) • fockBasis c.toModeSet = _
  rw [occProfile_singleHoleState]
  split_ifs with h <;> simp

/-- Action of `holeNumOp i` on a single-hole Fock basis vector `fockBasis c.toModeSet`. -/
theorem holeNumOp_fockBasis_singleHole (i : V) (c : SingleHoleState V N) :
    holeNumOp i (fockBasis c.toModeSet) = if i = c.hole then fockBasis c.toModeSet else 0 := by
  rw [holeNumOp_apply, siteNumOp_fockBasis_singleHole]
  split_ifs with h <;> simp

private lemma noncommProd_siteNumOp_fockBasis (A : Finset V) (S : Finset (V ×ₗ Fin N)) :
    A.noncommProd siteNumOp (fun x _ y _ _ ↦ commute_siteNumOp x y) (fockBasis S) =
      (∏ j ∈ A, (occProfile S j : ℝ)) • fockBasis S := by
  induction A using Finset.cons_induction_on with
  | empty =>
    have h0 : (∅ : Finset V).noncommProd (siteNumOp (V := V) (N := N))
        (fun x _ y _ _ ↦ commute_siteNumOp x y) = 1 := Finset.noncommProd_empty _ _
    rw [h0]; simp
  | @cons a s ha ih =>
    have hcons : (Finset.cons a s ha).noncommProd (siteNumOp (V := V) (N := N))
        (fun x _ y _ _ ↦ commute_siteNumOp x y) =
        siteNumOp a * s.noncommProd (siteNumOp (V := V) (N := N))
          (fun x _ y _ _ ↦ commute_siteNumOp x y) :=
      Finset.noncommProd_cons s a _ ha _
    rw [hcons, mul_apply_eq_comp, ih, map_smul, siteNumOp_fockBasis]
    change _ • ((occProfile S a : ℝ) • fockBasis S) = _
    rw [smul_smul, Finset.prod_cons, mul_comm]

/-- Action of `prodNumExcept T s v i` on a single-hole Fock basis vector
`fockBasis c.toModeSet`. -/
theorem prodNumExcept_fockBasis_singleHole (T : SubgraphTree G N) (s : Fin T.numSubgraphs)
    (v i : V) (c : SingleHoleState V N) :
    prodNumExcept T s v i (fockBasis c.toModeSet) =
      if c.hole ∈ (Finset.univ \ (T.block s).erase v).erase i then 0
      else fockBasis c.toModeSet := by
  rw [prodNumExcept_def, noncommProd_siteNumOp_fockBasis]
  set A := (Finset.univ \ (T.block s).erase v).erase i
  by_cases hmem : c.hole ∈ A
  · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hmem hn]
    have hprod : (∏ j ∈ A, (occProfile c.toModeSet j : ℝ)) = 0 :=
      Finset.prod_eq_zero hmem (by simp [occProfile_singleHoleState])
    rw [hprod, zero_smul]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmem]
    have hprod : (∏ j ∈ A, (occProfile c.toModeSet j : ℝ)) = 1 :=
      Finset.prod_eq_one fun j hj ↦ by
        have hne : j ≠ c.hole := fun heq ↦ hmem (heq ▸ hj)
        simp [occProfile_singleHoleState, hne]
    rw [hprod, one_smul]

/-- On `SingleHoleSubspace`, the non-local operator `scriptSOp T s a b` equals the block-local
operator `treeFlavorRaiseLower T s a b`. -/
theorem scriptSOp_eq_treeFlavorRaiseLower_singleHole (T : SubgraphTree G 2)
    (s : Fin T.numSubgraphs) {a b : Fin 2} {ψ : FockSpace V 2}
    (hψ : ψ ∈ SingleHoleSubspace (V := V) (N := 2)) :
    scriptSOp T s a b ψ = treeFlavorRaiseLower T s a b ψ := by
  classical
  refine span_singleHole_eq (p := fun x ↦ scriptSOp T s a b x = treeFlavorRaiseLower T s a b x)
    (by simp) (fun _ _ hx hy ↦ by simp only [map_add, hx, hy])
    (fun r _ hx ↦ by simp only [map_smul, hx]) (fun c ↦ ?_) hψ
  let h := c.hole
  let v₀ := T.rootSite h s
  have hv₀_blk : v₀ ∈ T.block s := T.rootSite_mem_block h s
  have hh_br : h ∈ branchSites T s v₀ := mem_branchSites_rootSite T s h
  have hterm : ∀ v ∈ T.block s, ∀ i ∈ branchSites T s v, ∀ x ∈ (T.block s).erase v,
      holeNumOp i (prodNumExcept T s v i
          (createOp x a (annihilateOp x b (fockBasis c.toModeSet)))) =
        if v = v₀ ∧ i = h then createOp x a (annihilateOp x b (fockBasis c.toModeSet))
        else 0 := by
    intro v _ i hi x _
    have eval_single : ∀ c' : SingleHoleState V 2, c'.hole = h →
        holeNumOp i (prodNumExcept T s v i (fockBasis c'.toModeSet)) =
          if v = v₀ ∧ i = h then fockBasis c'.toModeSet else 0 := fun c' hc' ↦ by
      rw [prodNumExcept_fockBasis_singleHole, hc']
      by_cases hvi : v = v₀ ∧ i = h
      · have hnot : h ∉ (Finset.univ \ (T.block s).erase v).erase i := by
          rw [hvi.2]; exact Finset.notMem_erase _ _
        rw [ite_eq_right_iff.mpr fun hm ↦ absurd hm hnot, holeNumOp_fockBasis_singleHole,
          hc', ite_eq_left_iff.mpr fun hn ↦ absurd hvi.2 hn,
          ite_eq_left_iff.mpr fun hn ↦ absurd hvi hn]
      · have hine : i ≠ h := fun heq ↦ hvi ⟨by
          have h1 := (mem_branchSites_iff T s v i).mp hi
          rw [heq] at h1; exact h1.symm, heq⟩
        rw [ite_eq_right_iff.mpr fun hm ↦ absurd hm hvi]
        split_ifs
        · exact map_zero _
        · rw [holeNumOp_fockBasis_singleHole, hc', ite_eq_right_iff.mpr fun heq ↦ absurd heq hine]
    by_cases hab : a = b
    · subst hab
      change holeNumOp i (prodNumExcept T s v i (numOp x a (fockBasis c.toModeSet))) =
        if v = v₀ ∧ i = h then numOp x a (fockBasis c.toModeSet) else 0
      rw [numOp_fockBasis]
      by_cases hx_mem : modeIdx x a ∈ c.toModeSet
      · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hx_mem hn]; exact eval_single c rfl
      · rw [ite_eq_right_iff.mpr fun hm ↦ absurd hm hx_mem, map_zero, map_zero]
        split_ifs <;> rfl
    · rw [createOp_annihilateOp_same_site c x hab]
      by_cases hxb : c.occ x = some b
      · have hd : (if hv : c.occ x = some b then
            fockBasis (c.setFlavor (c.ne_hole_of_occ_eq_some hv) a).toModeSet else 0) =
            fockBasis (c.setFlavor (c.ne_hole_of_occ_eq_some hxb) a).toModeSet := by
          split_ifs; rfl
        rw [hd]
        exact eval_single (c.setFlavor (c.ne_hole_of_occ_eq_some hxb) a)
          (SingleHoleState.hole_setFlavor c _ a)
      · have hd : (if hv : c.occ x = some b then
            fockBasis (c.setFlavor (c.ne_hole_of_occ_eq_some hv) a).toModeSet else 0) = 0 := by
          split_ifs; rfl
        rw [hd, map_zero, map_zero]
        split_ifs <;> rfl
  rw [scriptSOp_apply, treeFlavorRaiseLower_fockBasis]
  have hrew : ∀ v ∈ T.block s, (∑ i ∈ branchSites T s v,
      holeNumOp i (prodNumExcept T s v i (pairRaiseLowerOp ((T.block s).erase v) a b
        (fockBasis c.toModeSet)))) =
      if v = v₀ then ∑ x ∈ T.nMer h s, createOp x a (annihilateOp x b (fockBasis c.toModeSet))
      else 0 := fun v hv ↦ by
    simp only [pairRaiseLowerOp_apply, map_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ x ∈ (T.block s).erase v,
        (∑ i ∈ branchSites T s v, holeNumOp i (prodNumExcept T s v i
          (createOp x a (annihilateOp x b (fockBasis c.toModeSet))))) =
          if v = v₀ then createOp x a (annihilateOp x b (fockBasis c.toModeSet)) else 0 := by
      intro x hx
      rw [Finset.sum_congr rfl fun i hi ↦ hterm v hv i hi x hx]
      by_cases hvv : v = v₀
      · subst hvv
        rw [ite_eq_left_iff.mpr fun hn ↦ absurd rfl hn, Finset.sum_eq_single h
          (fun i _ hine ↦ ite_eq_right_iff.mpr fun hcnd ↦ absurd hcnd.2 hine)
          (fun hnot ↦ absurd hh_br hnot), ite_eq_left_iff.mpr fun hn ↦ absurd ⟨rfl, rfl⟩ hn]
      · rw [ite_eq_right_iff.mpr fun hcnd ↦ absurd hcnd hvv]
        exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun hcnd ↦ absurd hcnd.1 hvv
    rw [Finset.sum_congr rfl hinner]
    by_cases hvv : v = v₀
    · subst hvv
      simp only [↓reduceIte, nMer_eq_erase_of_mem_branchSites T s hh_br]
    · simp only [hvv, ↓reduceIte, Finset.sum_const_zero]
  rw [Finset.sum_congr rfl hrew, Finset.sum_ite_eq',
    ite_eq_left_iff.mpr fun hnot ↦ absurd hv₀_blk hnot]

omit [Fintype V] in
private lemma occProfile_insert_erase {S : Finset (V ×ₗ Fin N)} {x : V} {a b : Fin N}
    (hxb : modeIdx x b ∈ S) (hxa : modeIdx x a ∉ S) :
    occProfile (insert (modeIdx x a) (S.erase (modeIdx x b))) = occProfile S := by
  classical
  ext w
  change ((insert (modeIdx x a) (S.erase (modeIdx x b))).filter (fun p ↦ (ofLex p).1 = w)).card =
    (S.filter (fun p ↦ (ofLex p).1 = w)).card
  by_cases hwx : w = x
  · subst hwx
    set F := S.filter (fun p ↦ (ofLex p).1 = w)
    have hmem_b : modeIdx w b ∈ F := Finset.mem_filter.mpr ⟨hxb, rfl⟩
    have hnot_a : modeIdx w a ∉ F.erase (modeIdx w b) := fun hm ↦
      hxa (Finset.mem_filter.mp (Finset.mem_of_mem_erase hm)).1
    have hfilt : (insert (modeIdx w a) (S.erase (modeIdx w b))).filter (fun p ↦ (ofLex p).1 = w) =
        insert (modeIdx w a) (F.erase (modeIdx w b)) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase, F]
      refine ⟨?_, ?_⟩
      · rintro ⟨rfl | ⟨hne, hpS⟩, hpw⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hne, hpS, hpw⟩
      · rintro (rfl | ⟨hne, hpS, hpw⟩)
        · exact ⟨Or.inl rfl, rfl⟩
        · exact ⟨Or.inr ⟨hne, hpS⟩, hpw⟩
    rw [hfilt, Finset.card_insert_of_notMem hnot_a, Finset.card_erase_add_one hmem_b]
  · congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
    refine ⟨?_, ?_⟩
    · rintro ⟨rfl | ⟨_, hpS⟩, hpw⟩
      · exact absurd hpw.symm hwx
      · exact ⟨hpS, hpw⟩
    · rintro ⟨hpS, hpw⟩
      have hne : p ≠ modeIdx x b := fun h ↦
        hwx (hpw.symm.trans (congr_arg (fun q ↦ (ofLex q).1) h))
      exact ⟨Or.inr ⟨hne, hpS⟩, hpw⟩

private lemma commute_densityInteractionOp_create_annihilate (Vpot : (V → ℕ) → ℝ) (x : V)
    (a b : Fin N) :
    Commute (densityInteractionOp (V := V) (N := N) Vpot) (createOp x a ∘ₗ annihilateOp x b) := by
  classical
  refine fockBasis.ext fun S ↦ ?_
  simp only [mul_apply_eq_comp, LinearMap.comp_apply, densityInteractionOp_fockBasis, map_smul]
  by_cases hab : a = b
  · subst hab
    change densityInteractionOp Vpot (numOp x a (fockBasis S)) =
      Vpot (occProfile S) • numOp x a (fockBasis S)
    rw [numOp_fockBasis]
    split_ifs
    · rw [densityInteractionOp_fockBasis]
    · simp
  · rw [annihilateOp_fockBasis]
    by_cases hxb : modeIdx x b ∈ S
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hxb hn, map_smul, map_smul, createOp_fockBasis]
      by_cases hxa : modeIdx x a ∈ S.erase (modeIdx x b)
      · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hxa hn, smul_zero, map_zero, smul_zero, smul_zero]
      · have hxaS : modeIdx x a ∉ S := fun hm ↦
          hxa (Finset.mem_erase.mpr ⟨fun heq ↦ hab (congr_arg (fun q ↦ (ofLex q).2) heq), hm⟩)
        rw [ite_eq_right_iff.mpr fun hm ↦ absurd hm hxa, map_smul,
          densityInteractionOp_fockBasis, occProfile_insert_erase hxb hxaS,
          smul_comm _ (Vpot (occProfile S)), smul_comm _ (Vpot (occProfile S))]
    · rw [ite_eq_right_iff.mpr fun hm ↦ absurd hm hxb, map_zero, map_zero, smul_zero]

private lemma commute_densityInteractionOp (w₁ w₂ : (V → ℕ) → ℝ) :
    Commute (densityInteractionOp (V := V) (N := N) w₁) (densityInteractionOp w₂) := by
  refine fockBasis.ext fun S ↦ ?_
  simp only [mul_apply_eq_comp, densityInteractionOp_fockBasis, map_smul, smul_smul, mul_comm]

private lemma siteNumOp_eq_densityInteractionOp (i : V) :
    (siteNumOp i : Module.End ℝ (FockSpace V N)) =
      densityInteractionOp fun p ↦ (p i : ℝ) := by
  refine fockBasis.ext fun S ↦ ?_
  rw [siteNumOp_fockBasis, densityInteractionOp_fockBasis]; rfl

private lemma holeNumOp_eq_densityInteractionOp (i : V) :
    (holeNumOp i : Module.End ℝ (FockSpace V N)) =
      densityInteractionOp fun p ↦ 1 - (p i : ℝ) := by
  refine fockBasis.ext fun S ↦ ?_
  rw [holeNumOp_apply, siteNumOp_fockBasis, densityInteractionOp_fockBasis, sub_smul, one_smul]
  rfl

private lemma prodNumExcept_eq_densityInteractionOp (T : SubgraphTree G N)
    (s : Fin T.numSubgraphs) (v i : V) :
    (prodNumExcept T s v i : Module.End ℝ (FockSpace V N)) =
      densityInteractionOp fun p ↦
        ∏ j ∈ (Finset.univ \ (T.block s).erase v).erase i, (p j : ℝ) := by
  refine fockBasis.ext fun S ↦ ?_
  rw [prodNumExcept_def, noncommProd_siteNumOp_fockBasis, densityInteractionOp_fockBasis]

private lemma singleHoleProj_eq_densityInteractionOp :
    (singleHoleProj : Module.End ℝ (FockSpace V N)) =
      densityInteractionOp fun p ↦ @ite _ ((∀ w, p w ≤ 1) ∧ (∑ w, p w) + 1 = Fintype.card V)
        (Classical.propDecidable _) 1 0 := by
  classical
  refine fockBasis.ext fun S ↦ ?_
  have hpart : S.card = ∑ w : V, occProfile S w := by
    change S.card = ∑ w : V, (S.filter (fun p ↦ (ofLex p).1 = w)).card
    rw [← Finset.card_biUnion]
    · congr 1; ext p; simp
    · intro i _ j _ hij
      refine Finset.disjoint_left.mpr fun p hpi hpj ↦ ?_
      simp only [Finset.mem_filter] at hpi hpj
      exact hij (hpi.2.symm.trans hpj.2)
  have hiff : IsSingleHoleConfig S ↔
      (∀ w, occProfile S w ≤ 1) ∧ (∑ w, occProfile S w) + 1 = Fintype.card V := by
    rw [isSingleHoleConfig_def, isSingleOccupancy_def, hpart]; rfl
  rw [singleHoleProj_fockBasis, densityInteractionOp_fockBasis]
  simp only [hiff]
  split_ifs <;> simp

private lemma commute_densityInteractionOp_scriptSOp (T : SubgraphTree G 2)
    (s : Fin T.numSubgraphs) (a b : Fin 2) (Vpot : (V → ℕ) → ℝ) :
    Commute (densityInteractionOp (V := V) (N := 2) Vpot) (scriptSOp T s a b) := by
  rw [scriptSOp_def]
  refine Commute.sum_right _ _ _ fun v _ ↦ Commute.mul_right ?_ ?_
  · refine Commute.sum_right _ _ _ fun i _ ↦ Commute.mul_right ?_ ?_
    · rw [holeNumOp_eq_densityInteractionOp]; exact commute_densityInteractionOp _ _
    · rw [prodNumExcept_eq_densityInteractionOp]; exact commute_densityInteractionOp _ _
  · rw [pairRaiseLowerOp_def]
    exact Commute.sum_right _ _ _ fun x _ ↦
      commute_densityInteractionOp_create_annihilate Vpot x a b

/-- On a `2`-flavor subgraph tree `T`, `scriptSOp T s a b` commutes with every site number
operator `siteNumOp i` on the whole Fock space. -/
theorem scriptSOp_comm_siteNumOp (T : SubgraphTree G 2) (s : Fin T.numSubgraphs) (i : V)
    (a b : Fin 2) :
    scriptSOp T s a b ∘ₗ siteNumOp i = siteNumOp i ∘ₗ scriptSOp T s a b := by
  rw [siteNumOp_eq_densityInteractionOp]
  exact (commute_densityInteractionOp_scriptSOp T s a b _).symm.eq

/-- On a `2`-flavor subgraph tree `T`, `scriptSOp T s a b` commutes with `singleHoleProj` on the
whole Fock space. -/
theorem scriptSOp_comm_singleHoleProj (T : SubgraphTree G 2) (s : Fin T.numSubgraphs)
    (a b : Fin 2) :
    scriptSOp T s a b ∘ₗ singleHoleProj = singleHoleProj ∘ₗ scriptSOp T s a b := by
  rw [singleHoleProj_eq_densityInteractionOp]
  exact (commute_densityInteractionOp_scriptSOp T s a b _).symm.eq

/-- Single-hole projected commutator of `scriptSOp T s a b` with `siteNumOp i` vanishes. -/
theorem singleHoleProj_comp_commutator_siteNumOp (T : SubgraphTree G 2) (s : Fin T.numSubgraphs)
    (i : V) (a b : Fin 2) :
    singleHoleProj ∘ₗ (scriptSOp T s a b ∘ₗ siteNumOp i - siteNumOp i ∘ₗ scriptSOp T s a b) ∘ₗ
      singleHoleProj = 0 := by
  rw [scriptSOp_comm_siteNumOp, sub_self, LinearMap.zero_comp, LinearMap.comp_zero]

private lemma singleHoleProj_hoppingOp_singleHole (t : V → V → ℝ) {i j : V} (hij : i ≠ j)
    (c : SingleHoleState V N) :
    singleHoleProj (hoppingOp t i j (fockBasis c.toModeSet)) =
      projHoppingOp t i j (fockBasis c.toModeSet) := by
  classical
  have hsingle : IsSingleOccupancy c.toModeSet := c.isSingleHoleConfig_toModeSet.1
  have hstep : ∀ (u w : V) (d : Fin N), u ≠ w →
      singleHoleProj (createOp u d (annihilateOp w d (fockBasis c.toModeSet))) =
        gutzwillerProj (createOp u d (annihilateOp w d (fockBasis c.toModeSet))) :=
    fun u w d _ ↦ by
      rw [annihilateOp_fockBasis]
      by_cases hmem_w : modeIdx w d ∈ c.toModeSet
      · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hmem_w hn, map_smul, createOp_fockBasis]
        by_cases hmem_u : modeIdx u d ∈ c.toModeSet.erase (modeIdx w d)
        · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hmem_u hn, smul_zero, map_zero, map_zero]
        · rw [ite_eq_right_iff.mpr fun hm ↦ absurd hm hmem_u, map_smul, map_smul, map_smul,
            map_smul, singleHoleProj_fockBasis, gutzwillerProj_fockBasis]
          have hcard : (insert (modeIdx u d) (c.toModeSet.erase (modeIdx w d))).card + 1 =
              Fintype.card V := by
            rw [Finset.card_insert_of_notMem hmem_u, Finset.card_erase_add_one hmem_w]
            exact c.isSingleHoleConfig_toModeSet.2
          have hiff :
              IsSingleHoleConfig (insert (modeIdx u d) (c.toModeSet.erase (modeIdx w d))) ↔
              IsSingleOccupancy (insert (modeIdx u d) (c.toModeSet.erase (modeIdx w d))) :=
            ⟨fun h ↦ h.1, fun h ↦ ⟨h, hcard⟩⟩
          simp only [hiff]
      · rw [ite_eq_right_iff.mpr fun hm ↦ absurd hm hmem_w, map_zero, map_zero, map_zero]
  rw [projHoppingOp_def, LinearMap.comp_apply, LinearMap.comp_apply, gutzwillerProj_fockBasis,
    ite_eq_left_iff.mpr fun hn ↦ absurd hsingle hn, hoppingOp_apply, map_smul, map_smul, map_sum,
    map_sum]
  congr 1; refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [map_add, map_add, hstep i j d hij, hstep j i d hij.symm]

omit [LinearOrder V] in
private lemma card_toModeSet_filter (st : SingleHoleState V N) (S : Finset V) (hS : st.hole ∉ S)
    {P : V ×ₗ Fin N → Prop} [DecidablePred P]
    (hP : ∀ w d, st.occ w = some d → (P (modeIdx w d) ↔ w ∈ S)) :
    (st.toModeSet.filter P).card = S.card := by
  classical
  refine Finset.card_bij (fun p _ ↦ (ofLex p).1)
    (fun p hp ↦ (hP _ _ ((SingleHoleState.mem_toModeSet st p).mp
      (Finset.mem_filter.mp hp).1)).mp (Finset.mem_filter.mp hp).2)
    (fun p₁ hp₁ p₂ hp₂ heq ↦ ofLex_inj.mp (Prod.ext heq (Option.some.inj
      (((heq ▸ (SingleHoleState.mem_toModeSet st p₁).mp (Finset.mem_filter.mp hp₁).1)).symm.trans
        ((SingleHoleState.mem_toModeSet st p₂).mp (Finset.mem_filter.mp hp₂).1)))))
    (fun w hw ↦ by
      obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.mp (st.occ_ne_none_of_ne fun h ↦ hS (h ▸ hw))
      exact ⟨modeIdx w d, Finset.mem_filter.mpr
        ⟨(SingleHoleState.mem_toModeSet _ _).mpr hd, (hP w d hd).mpr hw⟩, rfl⟩)

private lemma hop_sign_setFlavor (c : SingleHoleState V N) {y v : V} (hxy : c.hole ≠ y)
    {a : Fin N} (hv_ne : v ≠ c.hole) :
    let cv := c.setFlavor hv_ne a; let hy := c.occ_ne_none_of_ne hxy.symm
    let hy_cv := cv.occ_ne_none_of_ne (i := y)
      (by rw [SingleHoleState.hole_setFlavor]; exact hxy.symm)
    let d := (c.occ y).get (Option.isSome_iff_ne_none.mpr hy)
    let d' := (cv.occ y).get (Option.isSome_iff_ne_none.mpr hy_cv)
    ((-1 : ℝ) ^ ((cv.toModeSet.filter (· < modeIdx y d')).card +
      ((cv.toModeSet.erase (modeIdx y d')).filter (· < modeIdx c.hole d')).card)) =
    ((-1 : ℝ) ^ ((c.toModeSet.filter (· < modeIdx y d)).card +
      ((c.toModeSet.erase (modeIdx y d)).filter (· < modeIdx c.hole d)).card)) := by
  classical
  intro cv hy hy_cv d d'
  have hlt : ∀ (st : SingleHoleState V N) {z w : V} {g d₀ : Fin N},
      st.occ z = some g → st.occ w = some d₀ → (modeIdx w d₀ < modeIdx z g ↔ w < z) :=
    fun st {z w g d₀} hzg hw ↦ ⟨fun h ↦ (Prod.lex_iff.mp h).elim id fun ⟨hwz, hdg⟩ ↦ by
      change w = z at hwz; subst hwz; rw [hzg] at hw
      exact absurd (Option.some.inj hw.symm) (ne_of_lt hdg), fun h ↦ Prod.Lex.left _ _ h⟩
  have hc1 : ∀ (st : SingleHoleState V N), st.hole = c.hole → ∀ {g : Fin N}, st.occ y = some g →
      (st.toModeSet.filter (· < modeIdx y g)).card =
        ((Finset.univ.erase c.hole).filter (· < y)).card :=
    fun st hh {g} hg ↦ card_toModeSet_filter st _ (by rw [hh]; simp) fun w d₀ hw ↦ by
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun h ↦ ⟨hh ▸ st.ne_hole_of_occ_eq_some hw, (hlt st hg hw).mp h⟩,
        fun h ↦ (hlt st hg hw).mpr h.2⟩
  have hc2 : ∀ (st : SingleHoleState V N), st.hole = c.hole → ∀ {g : Fin N}, st.occ y = some g →
      ((st.toModeSet.erase (modeIdx y g)).filter (· < modeIdx c.hole g)).card =
        (((Finset.univ.erase y).erase c.hole).filter (· < c.hole)).card := fun st hh {g} hg ↦ by
    rw [show (st.toModeSet.erase (modeIdx y g)).filter (· < modeIdx c.hole g) =
        st.toModeSet.filter (fun p ↦ p ≠ modeIdx y g ∧ p < modeIdx c.hole g) from by
      ext p; simp only [Finset.mem_filter, Finset.mem_erase]; tauto]
    refine card_toModeSet_filter st _ (by rw [hh]; simp) fun w d₀ hw ↦ ?_
    have hw_ne : w ≠ c.hole := hh ▸ st.ne_hole_of_occ_eq_some hw
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, and_assoc]
    exact ⟨fun ⟨hne, h⟩ ↦ ⟨hw_ne, fun hwy ↦ hne (by
        subst hwy; rw [hg] at hw; exact congr_arg (modeIdx w) (Option.some.inj hw.symm)),
      (Prod.lex_iff.mp h).elim id fun h' ↦ absurd h'.1 hw_ne⟩,
      fun ⟨_, hwy, h⟩ ↦ ⟨fun heq ↦ hwy (congr_arg (fun q ↦ (ofLex q).1) heq),
        Prod.Lex.left _ _ h⟩⟩
  rw [hc1 cv (SingleHoleState.hole_setFlavor c hv_ne a) (Option.some_get _).symm,
    hc2 cv (SingleHoleState.hole_setFlavor c hv_ne a) (Option.some_get _).symm,
    hc1 c rfl (Option.some_get _).symm, hc2 c rfl (Option.some_get _).symm]

private lemma treeFlavorRaiseLower_comm_projHoppingOp_singleHole (T : SubgraphTree G N)
    (s : Fin T.numSubgraphs) (t : V → V → ℝ) {i j : V} (hadj : G.Adj i j)
    {a b : Fin N} (hab : a ≠ b) (c : SingleHoleState V N) :
    treeFlavorRaiseLower T s a b (projHoppingOp t i j (fockBasis c.toModeSet)) =
      projHoppingOp t i j (treeFlavorRaiseLower T s a b (fockBasis c.toModeSet)) := by
  classical
  have hmap : ∀ f : Module.End ℝ (FockSpace V N),
      f (treeFlavorRaiseLower T s a b (fockBasis c.toModeSet)) = ∑ v ∈ T.nMer c.hole s,
        if hv : c.occ v = some b then
          f (fockBasis (c.setFlavor (c.ne_hole_of_occ_eq_some hv) a).toModeSet) else 0 :=
      fun f ↦ by
    rw [treeFlavorRaiseLower_fockBasis, map_sum]; refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [createOp_annihilateOp_same_site c v hab]; split_ifs <;> simp
  have hhop : ∀ (x y : V) (t₀ : V → V → ℝ) (hxy_adj : G.Adj x y) (hx : c.hole = x),
      treeFlavorRaiseLower T s a b (projHoppingOp t₀ x y (fockBasis c.toModeSet)) =
        projHoppingOp t₀ x y (treeFlavorRaiseLower T s a b (fockBasis c.toModeSet)) := by
    intro x y t₀ hxy_adj hx; subst hx
    have hxy : c.hole ≠ y := G.ne_of_adj hxy_adj
    have hy : c.occ y ≠ none := c.occ_ne_none_of_ne hxy.symm
    set d := (c.occ y).get (Option.isSome_iff_ne_none.mpr hy); set c' := c.hop hy rfl
    rw [projHoppingOp_fockBasis_singleHole t₀ hxy c]
    split_ifs with hself
    swap
    · exact absurd rfl hself
    rw [show c.hop (c.occ_ne_none_of_ne (hself ▸ hxy.symm)) hself = c' from rfl,
      map_smul, treeFlavorRaiseLower_fockBasis, c.hole_hop hy rfl, hmap]
    simp_rw [createOp_annihilateOp_same_site c' _ hab]
    obtain ⟨s₀, hs₀, huniq₀⟩ := T.edge_unique_block hxy_adj
    have hy₀ : y ∈ T.nMer c.hole s₀ :=
      T.mem_nMer_iff.mpr ⟨by rw [T.rootSite_of_mem_block hs₀.1]; exact hxy.symm, hs₀.2⟩
    have hm : ∀ (v v' : V) (hv_ne : v ≠ c.hole) (hv'_ne : v' ≠ c'.hole)
        (_ : c'.occ v' = some b ↔ c.occ v = some b)
        (_ : (v = y ∧ v' = c.hole) ∨ (v = v' ∧ v ≠ c.hole ∧ v ≠ y)),
        ((-t₀ c.hole y) * ((-1 : ℝ) ^ ((c.toModeSet.filter (· < modeIdx y d)).card +
          ((c.toModeSet.erase (modeIdx y d)).filter (· < modeIdx c.hole d)).card))) •
          (if hv' : c'.occ v' = some b then
            fockBasis (c'.setFlavor (c'.ne_hole_of_occ_eq_some hv') a).toModeSet else 0) =
        (if hv : c.occ v = some b then projHoppingOp t₀ c.hole y
          (fockBasis (c.setFlavor hv_ne a).toModeSet) else 0) := by
      intro v v' hv_ne hv'_ne hocc hcases
      rw [smul_dite, smul_zero]; by_cases hv : c.occ v = some b
      · have hv' : c'.occ v' = some b := hocc.mpr hv
        split_ifs
        rw [projHoppingOp_fockBasis_singleHole t₀ hxy (c.setFlavor hv_ne a)]
        split_ifs with hset
        · dsimp only; rw [hop_sign_setFlavor c hxy hv_ne,
            SingleHoleState.toModeSet_setFlavor_hop c hxy hy hv_ne _ hcases]
        all_goals exact absurd (SingleHoleState.hole_setFlavor c hv_ne a) hset
      · rw [dite_eq_right_iff.mpr fun h ↦ absurd (hocc.mp h) hv,
          dite_eq_right_iff.mpr fun h ↦ absurd h hv]
    have hs_eq : ∀ {v : V} (hvx : v ≠ c.hole) (hvy : v ≠ y), _ = _ := fun {v} hvx hvy ↦
      hm v v hvx (by rw [c.hole_hop hy rfl]; exact hvy)
        (by rw [SingleHoleState.occ_hop_of_ne c hy rfl hvx hvy]) (Or.inr ⟨rfl, hvx, hvy⟩)
    by_cases hs : s = s₀
    · subst hs; rw [T.nMer_eq_of_adj_self hxy_adj hs₀,
        Finset.sum_insert (fun h ↦ T.hole_notMem_nMer c.hole s (Finset.mem_of_mem_erase h)),
        ← Finset.insert_erase hy₀, Finset.sum_insert (Finset.notMem_erase y _), smul_add,
        Finset.smul_sum, Finset.erase_insert (Finset.notMem_erase y _)]
      exact congr_arg₂ (· + ·) (hm y c.hole hxy.symm (by rw [c.hole_hop hy rfl]; exact hxy)
          (by simp [c', SingleHoleState.occ_hop_target]) (Or.inl ⟨rfl, rfl⟩))
        (Finset.sum_congr rfl fun v hv ↦ hs_eq (fun h ↦ T.hole_notMem_nMer _ s
          (h ▸ Finset.mem_of_mem_erase hv)) (Finset.mem_erase.mp hv).1)
    · have hnm := T.nMer_eq_of_adj_of_ne hxy_adj (fun hm ↦ hs (huniq₀ s hm))
      rw [← hnm, Finset.smul_sum]; exact Finset.sum_congr rfl fun v hv ↦ hs_eq
        (fun h ↦ by rw [h] at hv; exact T.hole_notMem_nMer _ s hv)
        (fun h ↦ by
          rw [h] at hv; exact Finset.disjoint_left.mp (T.disjoint_nMer c.hole hs) hv hy₀)
  have hij := G.ne_of_adj hadj
  by_cases hci : c.hole = i
  · exact hhop i j t hadj hci
  · by_cases hcj : c.hole = j
    · let t' : V → V → ℝ := fun _ _ ↦ t i j
      have hpeq : projHoppingOp (N := N) t i j = projHoppingOp t' j i := by
        have h1 : hoppingOp (N := N) t i j = hoppingOp t' i j := by simp [hoppingOp_def, t']
        rw [projHoppingOp_def, h1, ← projHoppingOp_def]
        exact projHoppingOp_comm (fun _ _ ↦ rfl) i j
      rw [hpeq]
      exact hhop j i t' hadj.symm hcj
    · rw [projHoppingOp_fockBasis_singleHole t hij c, dite_eq_right_iff.mpr fun h ↦ absurd h hci,
        dite_eq_right_iff.mpr fun h ↦ absurd h hcj, map_zero, hmap]
      symm; refine Finset.sum_eq_zero fun v _ ↦ ?_
      split_ifs with hv
      · rw [projHoppingOp_fockBasis_singleHole t hij _,
          dite_eq_right_iff.mpr
            fun h ↦ absurd ((SingleHoleState.hole_setFlavor c _ a).symm.trans h) hci,
          dite_eq_right_iff.mpr
            fun h ↦ absurd ((SingleHoleState.hole_setFlavor c _ a).symm.trans h) hcj]
      · rfl

/-- Single-hole projected commutator of `scriptSOp T s a b` (`a ≠ b`) with `hoppingOp t i j`
vanishes along any edge `G.Adj i j`. -/
theorem singleHoleProj_comp_commutator_hoppingOp_of_adj (T : SubgraphTree G 2) (t : V → V → ℝ)
    (s : Fin T.numSubgraphs) {i j : V} (hadj : G.Adj i j) {a b : Fin 2} (hab : a ≠ b) :
    singleHoleProj ∘ₗ (scriptSOp T s a b ∘ₗ hoppingOp t i j -
      hoppingOp t i j ∘ₗ scriptSOp T s a b) ∘ₗ singleHoleProj = 0 := by
  classical
  have hij : i ≠ j := G.ne_of_adj hadj
  refine fockBasis.ext fun S ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.zero_apply,
    singleHoleProj_fockBasis]
  by_cases hS : IsSingleHoleConfig S
  · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hS hn]
    obtain ⟨c, rfl, _⟩ := existsUnique_singleHoleState_of_isSingleHoleConfig hS
    have hcomm := LinearMap.congr_fun (scriptSOp_comm_singleHoleProj T s a b)
      (hoppingOp t i j (fockBasis c.toModeSet))
    simp only [LinearMap.comp_apply] at hcomm
    rw [map_sub, ← hcomm, singleHoleProj_hoppingOp_singleHole t hij c,
      scriptSOp_eq_treeFlavorRaiseLower_singleHole T s
        (singleHoleProj_hoppingOp_singleHole t hij c ▸
        singleHoleProj_mem_singleHoleSubspace (hoppingOp t i j (fockBasis c.toModeSet))),
      scriptSOp_eq_treeFlavorRaiseLower_singleHole T s
        (fockBasis_mem_singleHoleSubspace c.isSingleHoleConfig_toModeSet),
      treeFlavorRaiseLower_comm_projHoppingOp_singleHole T s t hadj hab c,
      treeFlavorRaiseLower_fockBasis, map_sum, map_sum, map_sum]
    have h2 : ∑ v ∈ T.nMer c.hole s, projHoppingOp t i j
          (createOp v a (annihilateOp v b (fockBasis c.toModeSet))) =
        ∑ v ∈ T.nMer c.hole s, singleHoleProj (hoppingOp t i j
          (createOp v a (annihilateOp v b (fockBasis c.toModeSet)))) := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [createOp_annihilateOp_same_site c v hab]
      split_ifs with hvb
      · exact (singleHoleProj_hoppingOp_singleHole t hij _).symm
      · simp
    rw [h2, sub_self]
  · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hS,
      map_zero, map_zero, map_zero, sub_self, map_zero]

/-- Single-hole projected commutator of `scriptSOp T s a b` (`a ≠ b`) with
`hoppingOp params.t i j` vanishes for all sites `i, j : V`. -/
theorem singleHoleProj_comp_commutator_hoppingOp (T : SubgraphTree G 2) (params : HubbardParams G)
    (s : Fin T.numSubgraphs) (i j : V) {a b : Fin 2} (hab : a ≠ b) :
    singleHoleProj ∘ₗ (scriptSOp T s a b ∘ₗ hoppingOp params.t i j -
      hoppingOp params.t i j ∘ₗ scriptSOp T s a b) ∘ₗ singleHoleProj = 0 := by
  by_cases hadj : G.Adj i j
  · exact singleHoleProj_comp_commutator_hoppingOp_of_adj T params.t s hadj hab
  · have hzero : hoppingOp (N := 2) params.t i j = 0 := by
      rw [hoppingOp_def, params.t_zero_of_not_adj hadj, neg_zero, zero_smul]
    rw [hzero, LinearMap.comp_zero, LinearMap.zero_comp, sub_self,
      LinearMap.zero_comp, LinearMap.comp_zero]

/-- Single-hole projected commutator of `scriptSOp T s a b` (`a ≠ b`) with the full `U = ∞`
Hubbard Hamiltonian `hubbardOp G params` vanishes. -/
theorem singleHoleProj_comp_commutator_hubbardOp (T : SubgraphTree G 2) (params : HubbardParams G)
    (s : Fin T.numSubgraphs) {a b : Fin 2} (hab : a ≠ b) :
    singleHoleProj ∘ₗ (scriptSOp T s a b ∘ₗ hubbardOp G params -
      hubbardOp G params ∘ₗ scriptSOp T s a b) ∘ₗ singleHoleProj = 0 := by
  refine LinearMap.ext fun ψ ↦ ?_
  have hφ : singleHoleProj ψ ∈ SingleHoleSubspace (V := V) (N := 2) :=
    singleHoleProj_mem_singleHoleSubspace ψ
  have hHφ : hubbardOp G params (singleHoleProj ψ) ∈ SingleHoleSubspace (V := V) (N := 2) :=
    hubbardOp_mem_singleHoleSubspace G params hφ
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.zero_apply]
  rw [scriptSOp_eq_treeFlavorRaiseLower_singleHole T s hφ,
    scriptSOp_eq_treeFlavorRaiseLower_singleHole T s hHφ,
    treeFlavorRaiseLower_comm_hubbardOp_singleHole T params s hab hφ, sub_self, map_zero]

end EquivalenceAndCommutation

end Papers.arxiv_2307_09500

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

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2307_09500.FockInner
public import Papers.arxiv_2307_09500.SubgraphTree.Covering

/-!
# Block-Balanced Permutations, Flavor-Singlet Coverings, and Restricted Hamiltonian

This module formalizes the block-balanced permutation sector `P`, the `SU(N)` flavor-singlet
covering states `|i, FSC⟩`, and the restricted `U = ∞` Hubbard Hamiltonian on a subgraph tree
`T : SubgraphTree G N` (Section III, , Eqs. (11)–(14)):

1. **Block-balanced permutations `P` and `|i, FSC⟩` states**: defines `treeParticleIdx`,
   `treeFlavor`, `IsTreeBlockBalanced`, and `flavorSingletCovering`, proves the cardinality
   formula `(N * T.numSubgraphs + 1) * (N!) ^ T.numSubgraphs` (`card_isTreeBlockBalanced`), and
   shows `flavorSingletCovering T e i ∈ SingleHoleSubspace`.
2. **Tree-block-balanced subspace and invariance**: defines `treeBlockFlavorCount`,
   `IsTreeBalancedConfig`, and `TreeBalancedSubspace T`, and proves invariance under
   `hubbardOp G params` (`hubbardOp_mem_treeBalancedSubspace`).
3. **Orthonormal basis and matrix `H_P`**: constructs the bijection `treePermConfigEquiv`
   between `TreePerm T e` and tree-block-balanced configurations, the orthonormal basis
   `treeBalancedBasis T e`, and the symmetric matrix `hubbardTreeMatrix T params e`.

## Main declarations

* `treeParticleIdx`, `treeFlavor`, `IsTreeBlockBalanced`, `isTreeBlockBalanced_one_of_canonical`,
  `card_isTreeBlockBalanced`: block-balanced permutations `P` (Eqs. (11)–(13)).
* `flavorSingletCovering`, `flavorSingletCovering_mem_singleHoleSubspace`: `SU(N)` flavor-singlet
  covering states `|i, FSC⟩` (Eq. (14)).
* `treeBlockFlavorCount`, `IsTreeBalancedConfig`, `TreeBalancedSubspace`,
  `hubbardOp_mem_treeBalancedSubspace`: tree-block-balanced subspace and `H`-invariance.
* `TreePerm`, `treePermConfigEquiv`, `treeBalancedBasis`, `hubbardTreeOp`, `hubbardTreeMatrix`:
  restricted Hamiltonian operator and matrix `H_P` on `TreeBalancedSubspace T`.

## Source correspondence

* `main.tex` (`arXiv:2307.09500v1`), Section
   (Eqs. (11)–(14)).

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2307_09500

section TreeBlockPermutations

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} {N : ℕ}

/-- Particle label `(s * N + a) + 1` in `Fin (N * numSubgraphs + 1)` corresponding to flavor `a`
in the `s`-th `N`-mer (Eqs. (11)–(12)). -/
@[expose] def treeParticleIdx {N numSubgraphs : ℕ} (s : Fin numSubgraphs) (a : Fin N) :
    Fin (N * numSubgraphs + 1) :=
  ⟨(s : ℕ) * N + (a : ℕ) + 1, by
    have hs : (s : ℕ) + 1 ≤ numSubgraphs := s.isLt
    have ha : (a : ℕ) < N := a.isLt; nlinarith⟩

/-- Zero-indexed particle offset `s * N + a` in `Fin (N * numSubgraphs)`. -/
@[expose] def treeParticlePred {N numSubgraphs : ℕ} (s : Fin numSubgraphs) (a : Fin N) :
    Fin (N * numSubgraphs) :=
  ⟨(s : ℕ) * N + (a : ℕ), by
    have hs : (s : ℕ) + 1 ≤ numSubgraphs := s.isLt
    have ha : (a : ℕ) < N := a.isLt; nlinarith⟩

/-- Injectivity of `(s, a) ↦ treeParticleIdx s a`. -/
theorem treeParticleIdx_injective {N numSubgraphs : ℕ} :
    Function.Injective (fun p : Fin numSubgraphs × Fin N ↦ treeParticleIdx p.1 p.2) := by
  rintro ⟨s₁, a₁⟩ ⟨s₂, a₂⟩ heq
  have hval : (s₁ : ℕ) * N + (a₁ : ℕ) = (s₂ : ℕ) * N + (a₂ : ℕ) := by
    have h := congr_arg Fin.val heq; simp only [treeParticleIdx] at h; omega
  have ha₁ : (a₁ : ℕ) < N := a₁.isLt; have ha₂ : (a₂ : ℕ) < N := a₂.isLt
  have hs_eq : s₁ = s₂ := Fin.ext (by
    have hdiv := congr_arg (· / N) hval
    have hN : 0 < N := Nat.zero_lt_of_lt ha₁
    rw [Nat.mul_comm _ N, Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.mul_add_div hN,
      Nat.div_eq_of_lt ha₁, Nat.div_eq_of_lt ha₂, add_zero, add_zero] at hdiv
    exact hdiv)
  subst hs_eq
  have ha_eq : (a₁ : ℕ) = (a₂ : ℕ) := by omega
  exact Prod.ext rfl (Fin.ext ha_eq)

@[simp]
theorem treeParticleIdx_ne_zero {N numSubgraphs : ℕ} (s : Fin numSubgraphs) (a : Fin N) :
    treeParticleIdx s a ≠ 0 := by
  intro h; have := congr_arg Fin.val h; simp [treeParticleIdx] at this

/-- Flavor projection `Fin (N * numSubgraphs) → Fin N` mapping `(s * N + a) ↦ a` (renaming
flavors `(s - 1) N + a` of Eq. (12) back to physical flavors `Fin N`). -/
@[expose] def treeFlavor (N numSubgraphs : ℕ) (m : Fin (N * numSubgraphs)) : Fin N :=
  ⟨(m : ℕ) % N, Nat.mod_lt _ (by
    by_cases hN : N = 0
    · subst hN; exact absurd m.isLt (by simp)
    · exact Nat.pos_of_ne_zero hN)⟩

@[simp]
theorem treeFlavor_treeParticleIdx_pred {N numSubgraphs : ℕ} (s : Fin numSubgraphs) (a : Fin N) :
    treeFlavor N numSubgraphs ⟨(s : ℕ) * N + (a : ℕ), by
      have hs : (s : ℕ) + 1 ≤ numSubgraphs := s.isLt
      have ha : (a : ℕ) < N := a.isLt; nlinarith⟩ = a := by
  ext; simp [treeFlavor, Nat.mod_eq_of_lt a.isLt]

/-- Decomposition `Unit ⊕ (Fin numSubgraphs × Fin N) ≃ Fin (N * numSubgraphs + 1)` separating the
hole index `0` from block-flavor pairs `(s, a)`. -/
noncomputable def treeIdxEquiv (N numSubgraphs : ℕ) (hN : 0 < N) :
    Unit ⊕ (Fin numSubgraphs × Fin N) ≃ Fin (N * numSubgraphs + 1) :=
  Equiv.ofBijective
    (Sum.elim (fun _ ↦ (0 : Fin (N * numSubgraphs + 1))) (fun p ↦ treeParticleIdx p.1 p.2))
    ⟨by rintro (⟨⟩ | ⟨s₁, a₁⟩) (⟨⟩ | ⟨s₂, a₂⟩) heq
        · rfl
        · exact absurd heq.symm (treeParticleIdx_ne_zero s₂ a₂)
        · exact absurd heq (treeParticleIdx_ne_zero s₁ a₁)
        · exact congr_arg Sum.inr (treeParticleIdx_injective heq),
     by intro x; cases x using Fin.cases with
        | zero => exact ⟨Sum.inl (), rfl⟩
        | succ m =>
          let s : Fin numSubgraphs := ⟨(m : ℕ) / N, by
            rw [Nat.div_lt_iff_lt_mul hN]; exact Nat.mul_comm N numSubgraphs ▸ m.isLt⟩
          let a : Fin N := ⟨(m : ℕ) % N, Nat.mod_lt _ hN⟩
          refine ⟨Sum.inr (s, a), Fin.ext ?_⟩
          simp only [Sum.elim_inr, treeParticleIdx, Fin.val_succ, s, a]
          exact Nat.succ_inj.mpr (Nat.div_add_mod' (m : ℕ) N)⟩

/-- Value of `treeIdxEquiv` on `Sum.inl ()`. -/
theorem treeIdxEquiv_inl (N numSubgraphs : ℕ) (hN : 0 < N) :
    treeIdxEquiv N numSubgraphs hN (Sum.inl ()) = 0 := by
  unfold treeIdxEquiv; rfl

/-- Value of `treeIdxEquiv` on `Sum.inr (s, a)`. -/
theorem treeIdxEquiv_inr (N numSubgraphs : ℕ) (hN : 0 < N) (s : Fin numSubgraphs) (a : Fin N) :
    treeIdxEquiv N numSubgraphs hN (Sum.inr (s, a)) = treeParticleIdx s a := by
  unfold treeIdxEquiv; rfl

/-- Inverse of `treeIdxEquiv` at `0`. -/
theorem treeIdxEquiv_symm_zero (N numSubgraphs : ℕ) (hN : 0 < N) :
    (treeIdxEquiv N numSubgraphs hN).symm 0 = Sum.inl () :=
  (treeIdxEquiv N numSubgraphs hN).symm_apply_eq.mpr (treeIdxEquiv_inl N numSubgraphs hN).symm

/-- Inverse of `treeIdxEquiv` at `treeParticleIdx s a`. -/
theorem treeIdxEquiv_symm_particle (N numSubgraphs : ℕ) (hN : 0 < N)
    (s : Fin numSubgraphs) (a : Fin N) :
    (treeIdxEquiv N numSubgraphs hN).symm (treeParticleIdx s a) = Sum.inr (s, a) :=
  (treeIdxEquiv N numSubgraphs hN).symm_apply_eq.mpr (treeIdxEquiv_inr N numSubgraphs hN s a).symm

/-- A permutation `σ : Equiv.Perm (Fin (N * T.numSubgraphs + 1))` belongs to the block-balanced
set `P` (Section III, line 286) with respect to site ordering `e` if, letting `h = e (σ.symm 0)`
be the hole site, every particle `(s * N + a) + 1` occupies a site in `T.nMer h s`. -/
@[expose] def IsTreeBlockBalanced (T : SubgraphTree G N)
    (e : Fin (N * T.numSubgraphs + 1) ≃o V)
    (σ : Equiv.Perm (Fin (N * T.numSubgraphs + 1))) : Prop :=
  ∀ (s : Fin T.numSubgraphs) (a : Fin N),
    e (σ.symm (treeParticleIdx s a)) ∈ T.nMer (e (σ.symm 0)) s

/-- Definitional expansion of `IsTreeBlockBalanced`. -/
theorem isTreeBlockBalanced_def (T : SubgraphTree G N)
    (e : Fin (N * T.numSubgraphs + 1) ≃o V)
    (σ : Equiv.Perm (Fin (N * T.numSubgraphs + 1))) :
    IsTreeBlockBalanced T e σ ↔
      ∀ (s : Fin T.numSubgraphs) (a : Fin N),
        e (σ.symm (treeParticleIdx s a)) ∈ T.nMer (e (σ.symm 0)) s :=
  Iff.rfl

/-- Characterization of `IsTreeBlockBalanced`. -/
@[simp]
theorem isTreeBlockBalanced_iff (T : SubgraphTree G N)
    {e : Fin (N * T.numSubgraphs + 1) ≃o V}
    {σ : Equiv.Perm (Fin (N * T.numSubgraphs + 1))} :
    IsTreeBlockBalanced T e σ ↔
      ∀ (s : Fin T.numSubgraphs) (a : Fin N),
        e (σ.symm (treeParticleIdx s a)) ∈ T.nMer (e (σ.symm 0)) s :=
  Iff.rfl

/-- Under a canonical site ordering `e` with `e 0 = h₀` and `e (treeParticleIdx s a) ∈ T.nMer h₀ s`
(Eq. (11)), the identity permutation `1` belongs to `P` (Eq. (12)). -/
theorem isTreeBlockBalanced_one_of_canonical (T : SubgraphTree G N)
    {e : Fin (N * T.numSubgraphs + 1) ≃o V} {h₀ : V} (he0 : e 0 = h₀)
    (he_nmer : ∀ (s : Fin T.numSubgraphs) (a : Fin N), e (treeParticleIdx s a) ∈ T.nMer h₀ s) :
    IsTreeBlockBalanced T e 1 := by
  intro s a; change e (treeParticleIdx s a) ∈ T.nMer (e 0) s; rw [he0]; exact he_nmer s a

private noncomputable def siteEquivOf (T : SubgraphTree G N) (h : V)
    (blk : ∀ s : Fin T.numSubgraphs, Fin N ≃ T.nMer h s) :
    Unit ⊕ (Fin T.numSubgraphs × Fin N) ≃ V :=
  Equiv.ofBijective (Sum.elim (fun _ ↦ h) (fun p ↦ (blk p.1 p.2).1))
    ⟨by rintro (⟨⟩ | ⟨s₁, a₁⟩) (⟨⟩ | ⟨s₂, a₂⟩) heq
        · rfl
        · have h1 : h = (blk s₂ a₂).1 := heq
          have hm := (blk s₂ a₂).2; rw [← h1] at hm; exact absurd hm (T.hole_notMem_nMer h s₂)
        · have h1 : (blk s₁ a₁).1 = h := heq
          have hm := (blk s₁ a₁).2; rw [h1] at hm; exact absurd hm (T.hole_notMem_nMer h s₁)
        · have h1 : (blk s₁ a₁).1 = (blk s₂ a₂).1 := heq
          have hs : s₁ = s₂ := by
            by_contra hne
            have hm := (blk s₂ a₂).2; rw [← h1] at hm
            exact Finset.disjoint_left.mp (T.disjoint_nMer h hne) (blk s₁ a₁).2 hm
          subst hs
          exact congr_arg Sum.inr (congr_arg (Prod.mk s₁) ((blk s₁).injective (Subtype.ext h1))),
     by intro v; by_cases hvh : v = h
        · exact ⟨Sum.inl (), hvh.symm⟩
        · obtain ⟨s, hs, _⟩ := T.existsUnique_nMer h hvh
          exact ⟨Sum.inr (s, (blk s).symm ⟨v, hs⟩), by simp⟩⟩

private noncomputable def stdBlockEquiv (T : SubgraphTree G N) (h : V)
    (s : Fin T.numSubgraphs) : Fin N ≃ T.nMer h s :=
  (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans (T.card_nMer h s))).symm

private noncomputable def buildTreePerm (T : SubgraphTree G N)
    (e : Fin (N * T.numSubgraphs + 1) ≃o V) (hN : 0 < N)
    (k : Fin (N * T.numSubgraphs + 1)) (blk : ∀ s : Fin T.numSubgraphs, Fin N ≃ T.nMer (e k) s) :
    Equiv.Perm (Fin (N * T.numSubgraphs + 1)) :=
  ((treeIdxEquiv N T.numSubgraphs hN).symm.trans
    ((siteEquivOf T (e k) blk).trans e.toEquiv.symm)).symm

private lemma buildTreePerm_symm_zero (T : SubgraphTree G N)
    (e : Fin (N * T.numSubgraphs + 1) ≃o V) (hN : 0 < N)
    (k : Fin (N * T.numSubgraphs + 1)) (blk : ∀ s : Fin T.numSubgraphs, Fin N ≃ T.nMer (e k) s) :
    (buildTreePerm T e hN k blk).symm 0 = k := by
  change e.symm (siteEquivOf T (e k) blk ((treeIdxEquiv N T.numSubgraphs hN).symm 0)) = k
  rw [treeIdxEquiv_symm_zero]; exact e.symm_apply_apply k

private lemma buildTreePerm_symm_particle (T : SubgraphTree G N)
    (e : Fin (N * T.numSubgraphs + 1) ≃o V) (hN : 0 < N)
    (k : Fin (N * T.numSubgraphs + 1)) (blk : ∀ s : Fin T.numSubgraphs, Fin N ≃ T.nMer (e k) s)
    (s : Fin T.numSubgraphs) (a : Fin N) :
    (buildTreePerm T e hN k blk).symm (treeParticleIdx s a) = e.symm (blk s a).1 := by
  change e.symm (siteEquivOf T (e k) blk
    ((treeIdxEquiv N T.numSubgraphs hN).symm (treeParticleIdx s a))) = _
  rw [treeIdxEquiv_symm_particle]; rfl

private lemma isTreeBlockBalanced_buildTreePerm (T : SubgraphTree G N)
    (e : Fin (N * T.numSubgraphs + 1) ≃o V) (hN : 0 < N)
    (k : Fin (N * T.numSubgraphs + 1)) (blk : ∀ s : Fin T.numSubgraphs, Fin N ≃ T.nMer (e k) s) :
    IsTreeBlockBalanced T e (buildTreePerm T e hN k blk) := by
  intro s a
  rw [buildTreePerm_symm_zero, buildTreePerm_symm_particle, e.apply_symm_apply]
  exact (blk s a).2

/-- **Cardinality of the block-balanced permutation set `P` (Section III, line 282)**:
there are `(N * T.numSubgraphs + 1) * (N!) ^ T.numSubgraphs` block-balanced permutations. -/
theorem card_isTreeBlockBalanced (T : SubgraphTree G N)
    (e : Fin (N * T.numSubgraphs + 1) ≃o V) [DecidablePred (IsTreeBlockBalanced T e)] :
    (Finset.univ.filter (IsTreeBlockBalanced T e)).card =
      (N * T.numSubgraphs + 1) * (Nat.factorial N) ^ T.numSubgraphs := by
  classical
  rw [show (Finset.univ.filter (IsTreeBlockBalanced T e)).card = Fintype.card
      {σ : Equiv.Perm (Fin (N * T.numSubgraphs + 1)) // IsTreeBlockBalanced T e σ} from
    (Fintype.card_subtype _).symm]
  have hN : 0 < N := Nat.lt_of_lt_of_le (by omega) T.two_le_flavors
  let blkOf {σ : Equiv.Perm (Fin (N * T.numSubgraphs + 1))}
      (hσ : IsTreeBlockBalanced T e σ) (s : Fin T.numSubgraphs) : Fin N ≃ T.nMer (e (σ.symm 0)) s :=
    Equiv.ofBijective (fun a ↦ ⟨e (σ.symm (treeParticleIdx s a)), hσ s a⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a₁ a₂ heq ↦ by
        have h1 : (fun p : Fin T.numSubgraphs × Fin N ↦ treeParticleIdx p.1 p.2) (s, a₁) =
            (fun p : Fin T.numSubgraphs × Fin N ↦ treeParticleIdx p.1 p.2) (s, a₂) :=
          σ.symm.injective (e.injective (congr_arg Subtype.val heq))
        exact congr_arg Prod.snd (treeParticleIdx_injective h1),
        (Fintype.card_fin N).trans ((Fintype.card_coe _).trans (T.card_nMer _ s)).symm⟩)
  let bigEquiv :
      (Fin (N * T.numSubgraphs + 1) × (Fin T.numSubgraphs → Equiv.Perm (Fin N))) ≃
        {σ : Equiv.Perm (Fin (N * T.numSubgraphs + 1)) // IsTreeBlockBalanced T e σ} :=
    { toFun := fun ⟨k, π⟩ ↦ ⟨buildTreePerm T e hN k (fun s ↦ (π s).trans (stdBlockEquiv T (e k) s)),
        isTreeBlockBalanced_buildTreePerm T e hN k _⟩
      invFun := fun ⟨σ, hσ⟩ ↦ ⟨σ.symm 0, fun s ↦ (blkOf hσ s).trans (stdBlockEquiv T _ s).symm⟩
      left_inv := fun ⟨k, π⟩ ↦ Prod.ext (buildTreePerm_symm_zero _ _ _ _ _)
        (funext fun s ↦ Equiv.ext fun a ↦ by
          simp only [Equiv.trans_apply, blkOf, Equiv.ofBijective_apply,
            buildTreePerm_symm_particle, e.apply_symm_apply]
          have h0 := buildTreePerm_symm_zero T e hN k
            (fun s' ↦ (π s').trans (stdBlockEquiv T (e k) s'))
          exact (Equiv.symm_apply_eq _).mpr (Subtype.ext
            (congr_arg (fun w ↦ ((stdBlockEquiv T (e w) s) ((π s) a)).1) h0.symm)))
      right_inv := fun ⟨σ, hσ⟩ ↦ Subtype.ext (Equiv.symm_bijective.injective (Equiv.ext fun x ↦ by
        obtain ⟨u, rfl⟩ := (treeIdxEquiv N T.numSubgraphs hN).surjective x
        rcases u with ⟨⟩ | ⟨s, a⟩
        · rw [treeIdxEquiv_inl]; exact buildTreePerm_symm_zero _ _ _ _ _
        · rw [treeIdxEquiv_inr, buildTreePerm_symm_particle]; simp [blkOf])) }
  rw [← Fintype.card_congr bigEquiv, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_perm, Fintype.card_fin]

/-- Symmetry of `projHoppingOp t` when `t` is symmetric. -/
theorem projHoppingOp_comm {t : V → V → ℝ} (hsymm : ∀ u v, t u v = t v u) (u w : V) :
    projHoppingOp (N := N) t u w = projHoppingOp (N := N) t w u := by
  refine LinearMap.ext fun ψ ↦ ?_
  simp only [projHoppingOp_def, LinearMap.comp_apply, hoppingOp_apply, hsymm u w]
  congr 2
  exact Finset.sum_congr rfl fun _ _ ↦ add_comm _ _

/-- **The `SU(N)` flavor-singlet covering state `|i, FSC⟩` (Eq. (14))**: the uniform
antisymmetrized superposition over all block-balanced permutations `σ ∈ P` having the hole at
site `e i` (`σ i = 0`). -/
@[expose] noncomputable def flavorSingletCovering (T : SubgraphTree G N)
    (e : Fin (N * T.numSubgraphs + 1) ≃o V)
    (i : Fin (N * T.numSubgraphs + 1)) : FockSpace V N :=
  (Real.sqrt ((Nat.factorial N : ℝ) ^ T.numSubgraphs))⁻¹ •
    ∑ σ : Equiv.Perm (Fin (N * T.numSubgraphs + 1)),
      @ite _ (IsTreeBlockBalanced T e σ ∧ σ i = 0) (Classical.propDecidable _)
        (signedPermState e (treeFlavor N T.numSubgraphs) σ) 0

/-- Definitional expansion of `flavorSingletCovering`. -/
theorem flavorSingletCovering_def (T : SubgraphTree G N)
    (e : Fin (N * T.numSubgraphs + 1) ≃o V) (i : Fin (N * T.numSubgraphs + 1)) :
    flavorSingletCovering T e i =
      (Real.sqrt ((Nat.factorial N : ℝ) ^ T.numSubgraphs))⁻¹ •
        ∑ σ : Equiv.Perm (Fin (N * T.numSubgraphs + 1)),
          @ite _ (IsTreeBlockBalanced T e σ ∧ σ i = 0) (Classical.propDecidable _)
            (signedPermState e (treeFlavor N T.numSubgraphs) σ) 0 :=
  rfl

/-- Every `|i, FSC⟩` lies in `SingleHoleSubspace`. -/
theorem flavorSingletCovering_mem_singleHoleSubspace (T : SubgraphTree G N)
    (e : Fin (N * T.numSubgraphs + 1) ≃o V)
    (i : Fin (N * T.numSubgraphs + 1)) :
    flavorSingletCovering T e i ∈ SingleHoleSubspace (V := V) (N := N) := by
  rw [flavorSingletCovering_def]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun σ _ ↦ ?_)
  split_ifs
  · exact signedPermState_mem_singleHoleSubspace e (treeFlavor N T.numSubgraphs) σ
  · exact Submodule.zero_mem _

end TreeBlockPermutations

section TreeBalancedHamiltonian

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} {N : ℕ}

/-- Number of fermions of flavor `a` in the `s`-th `N`-mer `T.nMer c.hole s` of `c`. -/
@[expose] noncomputable def treeBlockFlavorCount (T : SubgraphTree G N)
    (c : SingleHoleState V N) (s : Fin T.numSubgraphs) (a : Fin N) : ℕ :=
  by classical exact ((T.nMer c.hole s).filter (fun v ↦ c.occ v = some a)).card

/-- Definitional expansion of `treeBlockFlavorCount`. -/
theorem treeBlockFlavorCount_def (T : SubgraphTree G N) (c : SingleHoleState V N)
    (s : Fin T.numSubgraphs) (a : Fin N) [DecidablePred (fun v ↦ c.occ v = some a)] :
    treeBlockFlavorCount T c s a =
      ((T.nMer c.hole s).filter (fun v ↦ c.occ v = some a)).card := by
  dsimp only [treeBlockFlavorCount]; convert rfl

/-- Per-block flavor counts sum to `N` on every `N`-mer `T.nMer c.hole s`. -/
theorem treeBlockFlavorCount_sum (T : SubgraphTree G N) (c : SingleHoleState V N)
    (s : Fin T.numSubgraphs) : ∑ a : Fin N, treeBlockFlavorCount T c s a = N := by
  classical
  simp only [treeBlockFlavorCount]
  rw [← Finset.card_biUnion (fun a _ b _ hab ↦ Finset.disjoint_left.mpr fun v ha hb ↦ by
    simp only [Finset.mem_filter] at ha hb
    exact hab (Option.some.inj (ha.2.symm.trans hb.2)))]
  convert T.card_nMer c.hole s
  ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
  refine ⟨fun ⟨_, h, _⟩ ↦ h, fun hv ↦ ?_⟩
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp
    (c.occ_ne_none_of_ne (i := v) (fun heq ↦ T.hole_notMem_nMer c.hole s (heq ▸ hv)))
  exact ⟨a, hv, ha⟩

/-- Hopping the hole along an edge `G.Adj u v` preserves all per-block flavor counts
`treeBlockFlavorCount T c s a`. -/
theorem treeBlockFlavorCount_hop (T : SubgraphTree G N) {c : SingleHoleState V N}
    {u v : V} (hadj : G.Adj u v) (hv : c.occ v ≠ none) (hhole : c.hole = u)
    (s : Fin T.numSubgraphs) (a : Fin N) :
    treeBlockFlavorCount T (c.hop hv hhole) s a = treeBlockFlavorCount T c s a := by
  classical
  subst hhole
  obtain ⟨s₀, hs₀, huniq₀⟩ := T.edge_unique_block hadj
  have hne : c.hole ≠ v := G.ne_of_adj hadj
  have hv_nmer₀ : v ∈ T.nMer c.hole s₀ :=
    T.mem_nMer_iff.mpr ⟨by rw [T.rootSite_of_mem_block hs₀.1]; exact hne.symm, hs₀.2⟩
  simp only [treeBlockFlavorCount, c.hole_hop hv rfl]
  by_cases hs : s = s₀
  · subst hs
    rw [T.nMer_eq_of_adj_self hadj hs₀]
    refine Finset.card_bij (fun w _ ↦ if w = c.hole then v else w) ?_ ?_ ?_
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase] at hw ⊢
      rcases hw.1 with rfl | ⟨hwv, hwn⟩
      · rw [c.occ_hop_target hv rfl] at hw
        simp only [↓reduceIte]
        exact ⟨hv_nmer₀, hw.2⟩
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
      · subst hwv
        exact ⟨c.hole, by simp [hw.2], ite_eq_left rfl⟩
      · have hwh : w ≠ c.hole := fun h ↦ T.hole_notMem_nMer c.hole s (by subst h; exact hw.1)
        refine ⟨w, ?_, ite_eq_right hwh⟩
        simp [Finset.mem_erase, hwv, hw.1, c.occ_hop_of_ne hv rfl hwh hwv, hw.2]
  · have hnot : ¬ (c.hole ∈ T.block s ∧ v ∈ T.block s) := fun hm ↦ hs (huniq₀ s hm)
    rw [← T.nMer_eq_of_adj_of_ne hadj hnot]
    congr 1; ext w; simp only [Finset.mem_filter]
    refine and_congr_right fun hw ↦ ?_
    have hwh : w ≠ c.hole := fun h ↦ T.hole_notMem_nMer c.hole s (by subst h; exact hw)
    have hwv : w ≠ v := fun h ↦
      Finset.disjoint_left.mp (T.disjoint_nMer c.hole hs) hw (h ▸ hv_nmer₀)
    rw [c.occ_hop_of_ne hv rfl hwh hwv]

/-- A single-hole configuration `c : SingleHoleState V N` is *tree-block-balanced* with respect to
`T : SubgraphTree G N` if every `N`-mer `T.nMer c.hole s` contains each flavor `a : Fin N`
uniquely. -/
@[expose] def IsTreeBalancedConfig (T : SubgraphTree G N) (c : SingleHoleState V N) : Prop :=
  ∀ (s : Fin T.numSubgraphs) (a : Fin N), ∃! v ∈ T.nMer c.hole s, c.occ v = some a

/-- Definitional expansion of `IsTreeBalancedConfig`. -/
theorem isTreeBalancedConfig_def (T : SubgraphTree G N) (c : SingleHoleState V N) :
    IsTreeBalancedConfig T c ↔
      ∀ (s : Fin T.numSubgraphs) (a : Fin N), ∃! v ∈ T.nMer c.hole s, c.occ v = some a :=
  Iff.rfl

/-- Characterization of `IsTreeBalancedConfig`. -/
@[simp]
theorem isTreeBalancedConfig_iff (T : SubgraphTree G N) {c : SingleHoleState V N} :
    IsTreeBalancedConfig T c ↔
      ∀ (s : Fin T.numSubgraphs) (a : Fin N), ∃! v ∈ T.nMer c.hole s, c.occ v = some a :=
  Iff.rfl

/-- Characterization of `IsTreeBalancedConfig` by unit per-block flavor counts. -/
theorem isTreeBalancedConfig_iff_count (T : SubgraphTree G N) (c : SingleHoleState V N) :
    IsTreeBalancedConfig T c ↔ ∀ s a, treeBlockFlavorCount T c s a = 1 := by
  classical
  constructor
  · intro hc s a
    obtain ⟨v, hv, huniq⟩ := hc s a
    have hfilt : (T.nMer c.hole s).filter (fun w ↦ c.occ w = some a) = {v} := by
      ext w; simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun hw ↦ huniq w hw, fun hw ↦ hw ▸ hv⟩
    simp [treeBlockFlavorCount, hfilt]
  · intro h s a
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp (h s a)
    refine ⟨v, ?_, fun w hw ↦ ?_⟩
    · have := hv ▸ Finset.mem_singleton_self v; exact (Finset.mem_filter.mp this)
    · have : w ∈ ({v} : Finset V) := hv ▸ Finset.mem_filter.mpr hw
      exact Finset.mem_singleton.mp this

/-- The tree-block-balanced subspace of `FockSpace V N` (Section III, line 258), spanned by
`fockBasis c.toModeSet` for configurations `c` flavor-balanced on every `N`-mer
`T.nMer c.hole s`. -/
@[expose] noncomputable def TreeBalancedSubspace (T : SubgraphTree G N) :
    Submodule ℝ (FockSpace V N) :=
  Submodule.span ℝ
    {fockBasis c.toModeSet | (c : SingleHoleState V N) (_ : IsTreeBalancedConfig T c)}

/-- `TreeBalancedSubspace T` is a submodule of `SingleHoleSubspace`. -/
theorem TreeBalancedSubspace.le_singleHoleSubspace (T : SubgraphTree G N) :
    TreeBalancedSubspace T ≤ SingleHoleSubspace (V := V) (N := N) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨c, _, rfl⟩
  exact fockBasis_mem_singleHoleSubspace c.isSingleHoleConfig_toModeSet

/-- Hopping the hole from `c.hole` to an adjacent site `v` (`G.Adj c.hole v`) preserves
`IsTreeBalancedConfig T` (Section III, line 252). -/
theorem IsTreeBalancedConfig.hop {T : SubgraphTree G N} {c : SingleHoleState V N}
    (hc : IsTreeBalancedConfig T c) {u v : V} (hadj : G.Adj u v)
    (hv : c.occ v ≠ none) (hhole : c.hole = u) :
    IsTreeBalancedConfig T (c.hop hv hhole) := by
  rw [isTreeBalancedConfig_iff_count] at hc ⊢
  intro s a; rw [treeBlockFlavorCount_hop T hadj hv hhole, hc s a]

/-- `hubbardOp G params` leaves `TreeBalancedSubspace T` invariant. -/
theorem hubbardOp_mem_treeBalancedSubspace (T : SubgraphTree G N) (params : HubbardParams G)
    {ψ : FockSpace V N} (hψ : ψ ∈ TreeBalancedSubspace T) :
    hubbardOp G params ψ ∈ TreeBalancedSubspace T := by
  classical
  refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ha hb ↦ by
      rw [map_add]; exact Submodule.add_mem _ ha hb)
    (fun r _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ r ha) hψ
  rintro _ ⟨c, hc, rfl⟩
  have hsingle : IsSingleOccupancy c.toModeSet := c.isSingleHoleConfig_toModeSet.1
  rw [hubbardOp_def, LinearMap.add_apply]
  refine Submodule.add_mem _ ?_ ?_
  · rw [totalHoppingOp_def, LinearMap.smul_apply]
    simp only [LinearMap.sum_apply]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun u _ ↦ Submodule.sum_mem _ fun v _ ↦ ?_)
    split_ifs with hadj
    · have huv : u ≠ v := G.ne_of_adj hadj
      rw [projHoppingOp_fockBasis_singleHole params.t huv c]
      split_ifs with h1 h2
      · exact Submodule.smul_mem _ _
          (Submodule.subset_span ⟨c.hop _ h1, hc.hop hadj _ h1, rfl⟩)
      · exact Submodule.smul_mem _ _
          (Submodule.subset_span ⟨c.hop _ h2, hc.hop hadj.symm _ h2, rfl⟩)
      · exact Submodule.zero_mem _
    · exact Submodule.zero_mem _
  · dsimp only [LinearMap.comp_apply]
    rw [gutzwillerProj_fockBasis, ite_eq_left hsingle,
      densityInteractionOp_fockBasis, map_smul, gutzwillerProj_fockBasis,
      ite_eq_left hsingle]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, hc, rfl⟩)

/-- Subtype of block-balanced permutations `P` for `(T, e)`. -/
abbrev TreePerm (T : SubgraphTree G N) (e : Fin (N * T.numSubgraphs + 1) ≃o V) :=
  {σ : Equiv.Perm (Fin (N * T.numSubgraphs + 1)) // IsTreeBlockBalanced T e σ}

instance (T : SubgraphTree G N) (e : Fin (N * T.numSubgraphs + 1) ≃o V) :
    Nonempty (TreePerm T e) := by
  classical
  have hpos : 0 < (Finset.univ.filter (IsTreeBlockBalanced T e)).card := by
    rw [card_isTreeBlockBalanced]
    exact Nat.mul_pos (Nat.succ_pos _) (pow_pos (Nat.factorial_pos N) _)
  obtain ⟨σ, hσ⟩ := Finset.card_pos.mp hpos
  exact ⟨⟨σ, (Finset.mem_filter.mp hσ).2⟩⟩

/-- Bijection `Fin N ≃ T.nMer (e (σ.1.symm 0)) s` induced by a block-balanced permutation `σ`. -/
noncomputable def blockEquivOfTreePerm (T : SubgraphTree G N)
    (e : Fin (N * T.numSubgraphs + 1) ≃o V) (σ : TreePerm T e) (s : Fin T.numSubgraphs) :
    Fin N ≃ T.nMer (e (σ.1.symm 0)) s :=
  Equiv.ofBijective (fun a : Fin N ↦ ⟨e (σ.1.symm (treeParticleIdx s a)), σ.2 s a⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a₁ a₂ heq ↦ by
      have h1 : (fun p : Fin T.numSubgraphs × Fin N ↦ treeParticleIdx p.1 p.2) (s, a₁) =
          (fun p : Fin T.numSubgraphs × Fin N ↦ treeParticleIdx p.1 p.2) (s, a₂) :=
        σ.1.symm.injective (e.injective (congr_arg Subtype.val heq))
      exact congr_arg Prod.snd (treeParticleIdx_injective h1),
      (Fintype.card_fin N).trans ((Fintype.card_coe _).trans (T.card_nMer _ s)).symm⟩)

/-- Evaluation of `blockEquivOfTreePerm`. -/
@[simp]
theorem blockEquivOfTreePerm_apply (T : SubgraphTree G N)
    (e : Fin (N * T.numSubgraphs + 1) ≃o V) (σ : TreePerm T e) (s : Fin T.numSubgraphs)
    (a : Fin N) :
    (blockEquivOfTreePerm T e σ s a).1 = e (σ.1.symm (treeParticleIdx s a)) := by
  unfold blockEquivOfTreePerm; rfl

/-- The single-hole configuration induced by `σ : TreePerm T e` is tree-block-balanced. -/
theorem isTreeBalancedConfig_permSingleHoleState (T : SubgraphTree G N)
    (e : Fin (N * T.numSubgraphs + 1) ≃o V) (σ : TreePerm T e) :
    IsTreeBalancedConfig T (permSingleHoleState e (treeFlavor N T.numSubgraphs) σ.1) := by
  intro s a
  set c := permSingleHoleState e (treeFlavor N T.numSubgraphs) σ.1
  have hhole : c.hole = e (σ.1.symm 0) := permSingleHoleState_hole _ _ _
  refine ⟨e (σ.1.symm (treeParticleIdx s a)), ⟨hhole ▸ σ.2 s a, ?_⟩, fun w hw ↦ ?_⟩
  · have hm₀ : (treeParticlePred s a).succ = treeParticleIdx s a := rfl
    simp only [c, permSingleHoleState_occ, e.symm_apply_apply, σ.1.apply_symm_apply, ← hm₀,
      Fin.cases_succ]
    exact congr_arg some (treeFlavor_treeParticleIdx_pred s a)
  · rw [hhole] at hw
    have hwh : w ≠ e (σ.1.symm 0) := fun h' ↦ T.hole_notMem_nMer _ s (h' ▸ hw.1)
    have hocc_w := hw.2; rw [permSingleHoleState_occ] at hocc_w
    cases hval : σ.1 (e.symm w) using Fin.cases with
    | zero =>
      exact absurd
        (e.symm.injective (by simpa using ((Equiv.symm_apply_eq σ.1).mpr hval.symm).symm)) hwh
    | succ m =>
      rw [hval] at hocc_w; simp only [Fin.cases_succ, Option.some.injEq] at hocc_w
      have hN : 0 < N := Nat.lt_of_lt_of_le (by omega) T.two_le_flavors
      let s' : Fin T.numSubgraphs := ⟨(m : ℕ) / N, by
        rw [Nat.div_lt_iff_lt_mul hN]; exact Nat.mul_comm N T.numSubgraphs ▸ m.isLt⟩
      have hm_eq : m.succ = treeParticleIdx s' a := Fin.ext (by
        simp only [Fin.val_succ, treeParticleIdx, s', ← hocc_w, treeFlavor]
        exact Nat.succ_inj.mpr (Nat.div_add_mod' (m : ℕ) N).symm)
      have hw_eq : w = e (σ.1.symm (treeParticleIdx s' a)) := by
        rw [← hm_eq, ← hval, σ.1.symm_apply_apply, e.apply_symm_apply]
      obtain ⟨_, _, huniq⟩ := T.existsUnique_nMer (e (σ.1.symm 0)) hwh
      exact ((huniq s' (hw_eq ▸ σ.2 s' a)).trans (huniq s hw.1).symm) ▸ hw_eq

/-- Bijection between block-balanced permutations `TreePerm T e` and tree-block-balanced
single-hole configurations `{c : SingleHoleState V N // IsTreeBalancedConfig T c}`. -/
noncomputable def treePermConfigEquiv (T : SubgraphTree G N)
    (e : Fin (N * T.numSubgraphs + 1) ≃o V) :
    TreePerm T e ≃ {c : SingleHoleState V N // IsTreeBalancedConfig T c} :=
  have hN : 0 < N := Nat.lt_of_lt_of_le (by omega) T.two_le_flavors
  let blockEq (c : {c : SingleHoleState V N // IsTreeBalancedConfig T c})
      (s : Fin T.numSubgraphs) : Fin N ≃ T.nMer (e (e.symm c.1.hole)) s :=
    Equiv.ofBijective
      (fun a ↦ ⟨Classical.choose (c.2 s a),
        by rw [e.apply_symm_apply]; exact (Classical.choose_spec (c.2 s a)).1.1⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a₁ a₂ heq ↦ by
        have h1 := (Classical.choose_spec (c.2 s a₁)).1.2
        have h2 := (Classical.choose_spec (c.2 s a₂)).1.2
        have hv : Classical.choose (c.2 s a₁) = Classical.choose (c.2 s a₂) :=
          congr_arg Subtype.val heq
        rw [hv, h2] at h1; exact Option.some.inj h1.symm,
        (Fintype.card_fin N).trans ((Fintype.card_coe _).trans (T.card_nMer _ s)).symm⟩)
  { toFun := fun σ ↦ ⟨permSingleHoleState e (treeFlavor N T.numSubgraphs) σ.1,
      isTreeBalancedConfig_permSingleHoleState T e σ⟩
    invFun := fun c ↦ ⟨buildTreePerm T e hN (e.symm c.1.hole) (blockEq c),
      isTreeBlockBalanced_buildTreePerm T e hN _ _⟩
    left_inv := fun σ ↦ Subtype.ext (Equiv.symm_bijective.injective (Equiv.ext fun x ↦ by
      have hc := isTreeBalancedConfig_permSingleHoleState T e σ
      obtain ⟨u, rfl⟩ := (treeIdxEquiv N T.numSubgraphs hN).surjective x
      rcases u with ⟨⟩ | ⟨s, a⟩
      · rw [treeIdxEquiv_inl]
        exact (buildTreePerm_symm_zero T e hN _ _).trans (by
          rw [permSingleHoleState_hole, e.symm_apply_apply])
      · rw [treeIdxEquiv_inr, buildTreePerm_symm_particle]
        have hchoose : Classical.choose (hc s a) = e (σ.1.symm (treeParticleIdx s a)) := by
          refine ((Classical.choose_spec (hc s a)).2 _
            ⟨permSingleHoleState_hole e (treeFlavor N T.numSubgraphs) σ.1 ▸ σ.2 s a, ?_⟩).symm
          have hm₀ : (treeParticlePred s a).succ = treeParticleIdx s a := rfl
          rw [permSingleHoleState_occ, e.symm_apply_apply, σ.1.apply_symm_apply, ← hm₀,
            Fin.cases_succ]
          exact congr_arg some (treeFlavor_treeParticleIdx_pred s a)
        dsimp only [blockEq]; rw [Equiv.ofBijective_apply]; dsimp only
        rw [hchoose, e.symm_apply_apply]))
    right_inv := fun ⟨c, hc⟩ ↦ Subtype.ext (SingleHoleState.ext (funext fun v ↦ by
      rw [permSingleHoleState_occ]
      by_cases hvh : v = c.hole
      · subst hvh
        have h0 : buildTreePerm T e hN (e.symm c.hole) (blockEq ⟨c, hc⟩) (e.symm c.hole) = 0 :=
          ((Equiv.symm_apply_eq _).mp (buildTreePerm_symm_zero T e hN _ _)).symm
        rw [h0]; exact c.occ_hole.symm
      · obtain ⟨s, hs, _⟩ := T.existsUnique_nMer c.hole hvh
        obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp (c.occ_ne_none_of_ne hvh)
        have hchoose : Classical.choose (hc s a) = v :=
          ((Classical.choose_spec (hc s a)).2 v ⟨hs, ha⟩).symm
        have hp : buildTreePerm T e hN (e.symm c.hole) (blockEq ⟨c, hc⟩) (e.symm v) =
            treeParticleIdx s a :=
          ((Equiv.symm_apply_eq _).mp ((buildTreePerm_symm_particle T e hN _ _ s a).trans (by
            dsimp only [blockEq]; rw [Equiv.ofBijective_apply]; dsimp only
            rw [hchoose]))).symm
        have htp : treeParticleIdx s a = (treeParticlePred s a).succ := rfl
        rw [hp, htp, Fin.cases_succ]; dsimp only [treeParticlePred]
        rw [treeFlavor_treeParticleIdx_pred, ← ha])) }

private lemma permSignFactor_sq {M : ℕ} (σ : Equiv.Perm (Fin (M + 1))) :
    permSignFactor σ * permSignFactor σ = 1 := by
  rw [permSignFactor_def]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;>
    simp [h1, ← pow_add, ← two_mul, pow_mul]

/-- Orthonormality of block-balanced signed permutation states under `fockInner`. -/
theorem fockInner_signedPermState (T : SubgraphTree G N)
    (e : Fin (N * T.numSubgraphs + 1) ≃o V) (σ τ : TreePerm T e) :
    fockInner (signedPermState e (treeFlavor N T.numSubgraphs) σ.1)
      (signedPermState e (treeFlavor N T.numSubgraphs) τ.1) = if σ = τ then 1 else 0 := by
  classical
  rw [signedPermState_def, signedPermState_def, fockInner_smul_left, fockInner_smul_right,
    fockInner_fockBasis]
  by_cases hστ : σ = τ
  · subst hστ; simp [permSignFactor_sq]
  · have hne : (permSingleHoleState e (treeFlavor N T.numSubgraphs) σ.1).toModeSet ≠
        (permSingleHoleState e (treeFlavor N T.numSubgraphs) τ.1).toModeSet := fun h ↦
      hστ ((treePermConfigEquiv T e).injective
        (Subtype.ext (SingleHoleState.toModeSet_injective h)))
    simp [hστ, hne]

/-- Signed permutation basis of `TreeBalancedSubspace T` indexed by `TreePerm T e`. -/
noncomputable def treeBalancedBasis (T : SubgraphTree G N)
    (e : Fin (N * T.numSubgraphs + 1) ≃o V) [Fintype (TreePerm T e)] :
    Module.Basis (TreePerm T e) ℝ (TreeBalancedSubspace T) := by
  classical
  let b : TreePerm T e → TreeBalancedSubspace T := fun σ ↦
    ⟨signedPermState e (treeFlavor N T.numSubgraphs) σ.1,
      Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨(treePermConfigEquiv T e σ).1, (treePermConfigEquiv T e σ).2, rfl⟩)⟩
  refine Module.Basis.mk (v := b) ?_ ?_
  · rw [Fintype.linearIndependent_iff]; intro g hg σ
    have h0 := congr_arg (fun x : TreeBalancedSubspace T ↦ fockInner (b σ).1 x.1) hg
    rw [ZeroMemClass.coe_zero, Submodule.coe_sum, fockInner_sum_right, Finset.sum_eq_single σ] at h0
    · simpa [b, fockInner_smul_right, fockInner_signedPermState] using h0
    · intro τ _ hτσ; simp [b, fockInner_smul_right, fockInner_signedPermState, Ne.symm hτσ]
    · exact fun h ↦ absurd (Finset.mem_univ σ) h
  · rintro ⟨ψ, hψ⟩ _
    refine Submodule.span_induction (p := fun x hx ↦
        (⟨x, hx⟩ : TreeBalancedSubspace T) ∈ Submodule.span ℝ (Set.range b))
      ?_ (Submodule.zero_mem _) (fun _ _ _ _ ↦ Submodule.add_mem _)
      (fun r _ _ ↦ Submodule.smul_mem _ r) hψ
    rintro _ ⟨c, hc, rfl⟩
    obtain ⟨σ, hσ⟩ := (treePermConfigEquiv T e).surjective ⟨c, hc⟩
    have hc_eq :
        (permSingleHoleState e (treeFlavor N T.numSubgraphs) σ.1).toModeSet = c.toModeSet :=
      congr_arg (fun z ↦ z.1.toModeSet) hσ
    have hvec : (⟨fockBasis c.toModeSet, Submodule.subset_span ⟨c, hc, rfl⟩⟩ :
        TreeBalancedSubspace T) = permSignFactor σ.1 • b σ := by
      apply Subtype.ext; simp only [b, Submodule.coe_smul_of_tower, signedPermState_def, hc_eq,
        smul_smul, permSignFactor_sq σ.1, one_smul]
    rw [hvec]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨σ, rfl⟩)

/-- Underlying Fock vector of `treeBalancedBasis T e σ`. -/
@[simp]
theorem treeBalancedBasis_apply (T : SubgraphTree G N)
    (e : Fin (N * T.numSubgraphs + 1) ≃o V) [Fintype (TreePerm T e)] (σ : TreePerm T e) :
    ((treeBalancedBasis T e σ : TreeBalancedSubspace T) : FockSpace V N) =
      signedPermState e (treeFlavor N T.numSubgraphs) σ.1 := by
  unfold treeBalancedBasis; simp

/-- The `U = ∞` Hubbard Hamiltonian restricted to `TreeBalancedSubspace T`. -/
@[expose] noncomputable def hubbardTreeOp (T : SubgraphTree G N) (params : HubbardParams G) :
    Module.End ℝ (TreeBalancedSubspace T) :=
  (hubbardOp G params).restrict (fun _ hψ ↦ hubbardOp_mem_treeBalancedSubspace T params hψ)

/-- Underlying Fock action of `hubbardTreeOp`. -/
@[simp]
theorem hubbardTreeOp_apply (T : SubgraphTree G N) (params : HubbardParams G)
    (ψ : TreeBalancedSubspace T) :
    ((hubbardTreeOp T params ψ : TreeBalancedSubspace T) : FockSpace V N) =
      hubbardOp G params ψ.1 :=
  rfl

/-- Matrix `H_P` of `hubbardTreeOp T params` in the block-balanced signed permutation basis. -/
@[expose] noncomputable def hubbardTreeMatrix (T : SubgraphTree G N)
    (params : HubbardParams G) (e : Fin (N * T.numSubgraphs + 1) ≃o V)
    [Fintype (TreePerm T e)] [DecidableEq (TreePerm T e)] :
    Matrix (TreePerm T e) (TreePerm T e) ℝ :=
  LinearMap.toMatrix (treeBalancedBasis T e) (treeBalancedBasis T e) (hubbardTreeOp T params)

/-- Definitional expansion of `hubbardTreeMatrix`. -/
theorem hubbardTreeMatrix_def (T : SubgraphTree G N)
    (params : HubbardParams G) (e : Fin (N * T.numSubgraphs + 1) ≃o V)
    [Fintype (TreePerm T e)] [DecidableEq (TreePerm T e)] :
    hubbardTreeMatrix T params e =
      LinearMap.toMatrix (treeBalancedBasis T e) (treeBalancedBasis T e) (hubbardTreeOp T params) :=
  rfl

/-- Matrix elements of `hubbardTreeMatrix T params e` expressed via `fockInner`. -/
theorem hubbardTreeMatrix_eq_fockInner (T : SubgraphTree G N) (params : HubbardParams G)
    (e : Fin (N * T.numSubgraphs + 1) ≃o V) [Fintype (TreePerm T e)] [DecidableEq (TreePerm T e)]
    (σ τ : TreePerm T e) :
    hubbardTreeMatrix T params e σ τ =
      fockInner (signedPermState e (treeFlavor N T.numSubgraphs) σ.1)
        (hubbardOp G params (signedPermState e (treeFlavor N T.numSubgraphs) τ.1)) := by
  classical
  have h1 := congr_arg Subtype.val
    ((treeBalancedBasis T e).sum_repr (hubbardTreeOp T params (treeBalancedBasis T e τ)))
  rw [hubbardTreeOp_apply, treeBalancedBasis_apply] at h1
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, treeBalancedBasis_apply] at h1
  rw [hubbardTreeMatrix_def, LinearMap.toMatrix_apply, ← h1, fockInner_sum_right,
    Finset.sum_eq_single σ]
  · simp [fockInner_smul_right, fockInner_signedPermState]
  · intro ρ _ hρσ; simp [fockInner_smul_right, fockInner_signedPermState, Ne.symm hρσ]
  · exact fun h ↦ absurd (Finset.mem_univ σ) h

/-- Real symmetry of `hubbardTreeMatrix T params e`. -/
theorem hubbardTreeMatrix_symm (T : SubgraphTree G N) (params : HubbardParams G)
    (e : Fin (N * T.numSubgraphs + 1) ≃o V) [Fintype (TreePerm T e)] [DecidableEq (TreePerm T e)]
    (σ τ : TreePerm T e) :
    hubbardTreeMatrix T params e σ τ = hubbardTreeMatrix T params e τ σ := by
  rw [hubbardTreeMatrix_eq_fockInner, hubbardTreeMatrix_eq_fockInner, fockInner_symm,
    fockInner_hubbardOp_symm]

/-- On-site occupation profile of a single-hole permutation state. -/
theorem occProfile_permSingleHoleState {M : ℕ} (e : Fin (M + 1) ≃o V)
    (flavor : Fin M → Fin N) (σ : Equiv.Perm (Fin (M + 1))) (v : V) :
    occProfile (permSingleHoleState e flavor σ).toModeSet v =
      if v = e (σ.symm 0) then 0 else 1 := by
  classical
  set c := permSingleHoleState e flavor σ
  have hhole : c.hole = e (σ.symm 0) := permSingleHoleState_hole _ _ _
  change (c.toModeSet.filter (fun p ↦ (ofLex p).1 = v)).card = _
  by_cases hvh : v = e (σ.symm 0)
  · rw [ite_eq_left hvh, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p hp; simp only [SingleHoleState.mem_toModeSet] at hp
    intro hfst; rw [hfst, hvh, ← hhole, c.occ_hole] at hp; cases hp
  · rw [ite_eq_right hvh]
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp (c.occ_ne_none_of_ne (hhole ▸ hvh))
    have hfilt : c.toModeSet.filter (fun p ↦ (ofLex p).1 = v) = {modeIdx v a} := by
      refine Finset.ext fun p ↦ ?_
      simp only [Finset.mem_filter, SingleHoleState.mem_toModeSet, Finset.mem_singleton]
      refine ⟨fun ⟨hp, hfst⟩ ↦ ?_, fun hp ↦ by subst hp; exact ⟨ha, rfl⟩⟩
      rw [hfst, ha] at hp; exact ofLex_inj.mp (Prod.ext hfst (Option.some.inj hp.symm))
    simp [hfilt]

end TreeBalancedHamiltonian

end Papers.arxiv_2307_09500

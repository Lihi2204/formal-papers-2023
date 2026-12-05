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

public import Papers.arxiv_2307_09500.TJModel.Bounds
public import Papers.arxiv_2307_09500.TJModel.ReducedTree

/-!
# Subgraph-Tree `SU(N)` `t`-`J` Ground-State Theorem (Section IV, Corollary 2)

This module proves Corollary 2 of Section IV (, lines 369–412 and Eqs.
(19)–(20)) of Kim and Katsura (`arXiv:2307.09500v1`):

1. **Block Heisenberg decomposition**: shows that when `params.J` takes uniform value `J_s s ≥ 0`
   within each subgraph block `T.block s`, `totalHeisenbergOp G params.J` decomposes into
   `∑ s, blockHeisenbergOp (J_s s) (T.block s)`, rewriting `tjOp G params` on `SingleHoleSubspace`
   as `reducedTreeOp G params' params.K + ∑ s, ((1 / 2) * J_s s) • blockCasimirDiffOp
   gellMannGenerators (T.block s)` with density-pair interactions absorbed into `params'.Vpot`.
2. **Casimir eigenvalue on FSC states (Eq. (20))**: proves
   `blockCasimirDiffOp_flavorSingletCovering`, establishing that every
   `flavorSingletCovering T e i` is an eigenstate of every subgraph Casimir difference
   `blockCasimirDiffOp gen (T.block s)` with eigenvalue `-((N^2 - 1) / 2)`.
3. **Subgraph-tree `t`-`J` ground-state theorem (Corollary 2)**: combines the Appendix C Casimir
   lower bound `blockCasimirDiffOp_lower_bound` with `reducedTree_ground_state_fsc` to prove
   `tjModel_subgraphTree_ground_state`.

## Main declarations

* `totalHeisenbergOp_eq_sum_blockHeisenbergOp`: decomposition of `totalHeisenbergOp G params.J`
  into per-block Heisenberg sums.
* `blockCasimirDiffOp_flavorSingletCovering`: Eq. (20) eigenvalue `-((N^2 - 1) / 2)` on `|i, FSC⟩`.
* `tjModel_subgraphTree_ground_state`: Section IV Corollary 2 on `SingleHoleSubspace`.

## Source correspondence

* `main.tex` (`arXiv:2307.09500v1`), Section
  (Corollary 2 and proof, Eqs. (19)–(20), lines 369–412) and Appendix .

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2307_09500

section SubgraphTreeTJGroundState

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} {N : ℕ}

private lemma heisenbergBondOp_zero (i j : V) :
    heisenbergBondOp (V := V) (N := N) 0 i j = 0 := by
  rw [heisenbergBondOp_def, mul_zero, zero_smul]

/-- When `params.J u v = J_s s` on every distinct pair `u ≠ v` inside `T.block s`, the total
Heisenberg interaction splits into the sum of block Heisenberg sums
`∑ s, blockHeisenbergOp (J_s s) (T.block s)`. -/
theorem totalHeisenbergOp_eq_sum_blockHeisenbergOp (T : SubgraphTree G N) (params : TJParams G)
    (J_s : Fin T.numSubgraphs → ℝ)
    (hJ_match : ∀ s, ∀ {u v : V}, u ∈ T.block s → v ∈ T.block s → u ≠ v → params.J u v = J_s s) :
    (totalHeisenbergOp G params.J : Module.End ℝ (FockSpace V N)) =
      ∑ s : Fin T.numSubgraphs, blockHeisenbergOp (J_s s) (T.block s) := by
  classical
  rw [totalHeisenbergOp_def]
  simp_rw [blockHeisenbergOp_def]
  rw [← Finset.smul_sum]
  congr 1
  have hL : (∑ i : V, ∑ j : V,
        @ite _ (G.Adj i j) (Classical.propDecidable _)
          (heisenbergBondOp (V := V) (N := N) (params.J i j) i j) 0) =
      ∑ i : V, ∑ j : V, ∑ s : Fin T.numSubgraphs,
        @ite _ (i ∈ T.block s ∧ j ∈ T.block s ∧ G.Adj i j) (Classical.propDecidable _)
          (heisenbergBondOp (V := V) (N := N) (J_s s) i j) 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hadj : G.Adj i j
    · obtain ⟨s₀, hs₀, huniq₀⟩ := T.edge_unique_block hadj
      rw [ite_eq_left hadj, Finset.sum_eq_single s₀]
      · rw [ite_eq_left ⟨hs₀.1, hs₀.2, hadj⟩, hJ_match s₀ hs₀.1 hs₀.2 (G.ne_of_adj hadj)]
      · intro s _ hs
        exact ite_eq_right fun ⟨hi, hj, _⟩ ↦ hs (huniq₀ s ⟨hi, hj⟩)
      · exact fun h ↦ absurd (Finset.mem_univ s₀) h
    · rw [ite_eq_right hadj]
      symm
      exact Finset.sum_eq_zero fun s _ ↦ ite_eq_right fun h ↦ hadj h.2.2
  have hR : (∑ s : Fin T.numSubgraphs, ∑ i ∈ T.block s, ∑ j ∈ T.block s,
        @ite _ (i ≠ j) (Classical.propDecidable _)
          (heisenbergBondOp (V := V) (N := N) (J_s s) i j) 0) =
      ∑ s : Fin T.numSubgraphs, ∑ i : V, ∑ j : V,
        @ite _ (i ∈ T.block s ∧ j ∈ T.block s ∧ G.Adj i j) (Classical.propDecidable _)
          (heisenbergBondOp (V := V) (N := N) (J_s s) i j) 0 := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    trans ∑ i ∈ T.block s, ∑ j : V,
        @ite _ (i ∈ T.block s ∧ j ∈ T.block s ∧ G.Adj i j) (Classical.propDecidable _)
          (heisenbergBondOp (V := V) (N := N) (J_s s) i j) 0
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      trans ∑ j ∈ T.block s,
          @ite _ (i ∈ T.block s ∧ j ∈ T.block s ∧ G.Adj i j) (Classical.propDecidable _)
            (heisenbergBondOp (V := V) (N := N) (J_s s) i j) 0
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        by_cases hij : i ≠ j
        · rw [ite_eq_left hij]
          by_cases hadj : G.Adj i j
          · rw [ite_eq_left ⟨hi, hj, hadj⟩]
          · rw [ite_eq_right (fun h ↦ hadj h.2.2), ← hJ_match s hi hj hij,
              params.J_zero_of_not_adj hadj, heisenbergBondOp_zero]
        · rw [ite_eq_right hij, ite_eq_right (fun h ↦ hij (G.ne_of_adj h.2.2))]
      · exact Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ite_eq_right fun h ↦ hj h.2.1
    · exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦
        Finset.sum_eq_zero fun j _ ↦ ite_eq_right fun h ↦ hi h.1
  rw [hL, hR]
  conv_lhs =>
    arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

omit [Fintype V] in
private lemma createOp_annihilateOp_comm_ne {v r : V} (hvr : v ≠ r) (a b c d : Fin N)
    (ψ : FockSpace V N) :
    createOp v a (annihilateOp v b (createOp r c (annihilateOp r d ψ))) =
      createOp r c (annihilateOp r d (createOp v a (annihilateOp v b ψ))) := by
  have h1 := LinearMap.congr_fun (annihilateOp_comp_annihilateOp_anticomm v r b d) ψ
  have h2 := LinearMap.congr_fun (createOp_comp_createOp_anticomm v r a c)
    (annihilateOp r d (annihilateOp v b ψ))
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply] at h1 h2
  rw [annihilateOp_createOp_of_ne (by simp [hvr]), map_neg, eq_neg_of_add_eq_zero_left h1,
    map_neg, map_neg, neg_neg, eq_neg_of_add_eq_zero_left h2,
    annihilateOp_createOp_of_ne (by simp [hvr.symm]), map_neg]

omit [Fintype V] in
private lemma blockFlavorOp_comm_siteNumOp_notMem {M : Finset V} {r : V} (hr : r ∉ M)
    (a b : Fin N) (ψ : FockSpace V N) :
    blockFlavorOp M a b (siteNumOp r ψ) = siteNumOp r (blockFlavorOp M a b ψ) := by
  rw [blockFlavorOp_def]
  conv_lhs => rw [LinearMap.sum_apply]
  conv_rhs => rw [LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  have hvr : v ≠ r := fun h ↦ hr (h ▸ hv)
  conv_lhs => rw [LinearMap.comp_apply, siteNumOp_apply, map_sum, map_sum]
  conv_rhs => rw [siteNumOp_apply, LinearMap.comp_apply]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [numOp_apply, numOp_apply]
  exact createOp_annihilateOp_comm_ne hvr a b c c ψ

private lemma siteNumOp_nMer_singleHole (T : SubgraphTree G N)
    (e : Fin (N * T.numSubgraphs + 1) ≃o V) (i : Fin (N * T.numSubgraphs + 1))
    (s : Fin T.numSubgraphs) (v : V) (hv : v ∈ T.nMer (e i) s) :
    siteNumOp v (flavorSingletCovering T e i) = flavorSingletCovering T e i := by
  classical
  rw [flavorSingletCovering_def, map_smul, map_sum]; congr 1
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  split_ifs with hσ
  · rw [signedPermState_def, map_smul, siteNumOp_fockBasis]
    set c := permSingleHoleState e (treeFlavor N T.numSubgraphs) σ
    have hc_hole : c.hole = e i := by
      rw [permSingleHoleState_hole, (Equiv.symm_apply_eq σ).mpr hσ.2.symm]
    have hv_ne : v ≠ c.hole := fun h ↦ T.hole_notMem_nMer (e i) s ((h.trans hc_hole) ▸ hv)
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp (c.occ_ne_none_of_ne hv_ne)
    have hfilt : c.toModeSet.filter (fun p ↦ (ofLex p).1 = v) = {modeIdx v a} := by
      ext p; simp only [Finset.mem_filter, SingleHoleState.mem_toModeSet, Finset.mem_singleton]
      refine ⟨fun ⟨hp, hpv⟩ ↦ ?_, fun hp ↦ by rw [hp]; exact ⟨ha, rfl⟩⟩
      rw [hpv, ha] at hp
      exact ofLex_inj.mp (Prod.ext hpv (Option.some.inj hp.symm))
    rw [hfilt, Finset.card_singleton, Nat.cast_one, one_smul]
  · simp

private lemma blockFlavorOp_nMer_flavorSingletCovering (T : SubgraphTree G N)
    (e : Fin (N * T.numSubgraphs + 1) ≃o V) (i : Fin (N * T.numSubgraphs + 1))
    (s : Fin T.numSubgraphs) (a b : Fin N) :
    blockFlavorOp (T.nMer (e i) s) a b (flavorSingletCovering T e i) =
      if a = b then flavorSingletCovering T e i else 0 := by
  classical
  have htree_eq :
      blockFlavorOp (T.nMer (e i) s) a b (flavorSingletCovering T e i) =
        treeFlavorRaiseLower T s a b (flavorSingletCovering T e i) := by
    rw [flavorSingletCovering_def, map_smul, map_smul]; congr 1
    rw [map_sum, map_sum]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
    split_ifs with hσ
    · rw [signedPermState_def, map_smul, map_smul]; congr 1
      rw [treeFlavorRaiseLower_fockBasis, blockFlavorOp_def, LinearMap.sum_apply]
      have hhole : (permSingleHoleState e (treeFlavor N T.numSubgraphs) σ).hole = e i := by
        rw [permSingleHoleState_hole, (Equiv.symm_apply_eq σ).mpr hσ.2.symm]
      rw [hhole]; rfl
    · simp
  by_cases hab : a = b
  · subst hab; rw [ite_eq_left rfl, flavorSingletCovering_def, map_smul]; congr 1
    rw [map_sum]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
    split_ifs with hσ
    · rw [signedPermState_def, map_smul]; congr 1
      set c := permSingleHoleState e (treeFlavor N T.numSubgraphs) σ
      have hhole : c.hole = e i := by
        rw [permSingleHoleState_hole, (Equiv.symm_apply_eq σ).mpr hσ.2.symm]
      have hc_bal : IsTreeBalancedConfig T c :=
        isTreeBalancedConfig_permSingleHoleState T e ⟨σ, hσ.1⟩
      obtain ⟨v₀, hv₀, huniq₀⟩ := hc_bal s a
      rw [hhole] at hv₀ huniq₀
      rw [blockFlavorOp_def, LinearMap.sum_apply, Finset.sum_eq_single v₀]
      · simp only [LinearMap.comp_apply, ← numOp_apply, numOp_fockBasis,
          SingleHoleState.mem_toModeSet]
        change (if c.occ v₀ = some a then fockBasis c.toModeSet else 0) = fockBasis c.toModeSet
        rw [ite_eq_left hv₀.2]
      · intro w hw hne
        simp only [LinearMap.comp_apply, ← numOp_apply, numOp_fockBasis,
          SingleHoleState.mem_toModeSet]
        change (if c.occ w = some a then fockBasis c.toModeSet else 0) = 0
        exact ite_eq_right fun hwa ↦ hne (huniq₀ w ⟨hw, hwa⟩)
      · exact fun hnot ↦ absurd hv₀.1 hnot
    · simp
  · rw [ite_eq_right hab, htree_eq]
    exact treeFlavorRaiseLower_flavorSingletCovering_eq_zero T e i s hab

private lemma heisenbergDotOp_self_flavorSingletCovering (T : SubgraphTree G N)
    (e : Fin (N * T.numSubgraphs + 1) ≃o V) (i : Fin (N * T.numSubgraphs + 1))
    (gen : SUNGenerators N) (v : V) :
    heisenbergDotOp gen v v (flavorSingletCovering T e i) =
      (((N : ℝ) ^ 2 - 1) / (2 * (N : ℝ))) • siteNumOp v (flavorSingletCovering T e i) := by
  rw [flavorSingletCovering_def, map_smul, map_smul, smul_comm]; congr 1
  rw [map_sum, map_sum, Finset.smul_sum]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
  split_ifs with hσ
  · rw [signedPermState_def, map_smul, map_smul, smul_comm]; congr 1
    exact heisenbergDotOp_self_fockBasis gen v
      (permSingleHoleState e (treeFlavor N T.numSubgraphs) σ).isSingleHoleConfig_toModeSet.1
  · simp

/-- **Subgraph Casimir eigenvalue on FSC states (Appendix C & Eq. (20))**: every `|i, FSC⟩` is an
exact eigenstate of `blockCasimirDiffOp gen (T.block s)` with eigenvalue `-((N^2 - 1) / 2)` for
every subgraph `s : Fin T.numSubgraphs`. -/
theorem blockCasimirDiffOp_flavorSingletCovering (T : SubgraphTree G N)
    (e : Fin (N * T.numSubgraphs + 1) ≃o V) (i : Fin (N * T.numSubgraphs + 1))
    (s : Fin T.numSubgraphs) (gen : SUNGenerators N) :
    blockCasimirDiffOp gen (T.block s) (flavorSingletCovering T e i) =
      -(((N : ℝ) ^ 2 - 1) / 2) • flavorSingletCovering T e i := by
  classical
  have hN1 : 1 ≤ N := le_trans (by omega) T.two_le_flavors
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let h := e i
  let r := T.rootSite h s
  let M := T.nMer h s
  let B := T.block s
  let ψ := flavorSingletCovering T e i
  have hrB : r ∈ B := T.rootSite_mem_block h s
  have hrM : r ∉ M := by
    change r ∉ T.nMer h s
    rw [T.nMer_def h s]
    exact Finset.notMem_erase r B
  have hB : B = insert r M := by
    change B = insert r (T.nMer h s)
    rw [T.nMer_def h s]
    exact (Finset.insert_erase hrB).symm
  let Er : Fin N → Fin N → Module.End ℝ (FockSpace V N) :=
    fun a b ↦ createOp r a ∘ₗ annihilateOp r b
  have hsplit_op : ∀ a b x, blockFlavorOp B a b x = blockFlavorOp M a b x + Er a b x := by
    intro a b x
    rw [blockFlavorOp_def, blockFlavorOp_def, hB, Finset.sum_insert hrM, LinearMap.add_apply,
      add_comm]
  have hEr_single : blockFlavorOp ({r} : Finset V) = Er := by
    funext a b; ext x
    simp [blockFlavorOp_def, Er]
  have hsum_Er : (∑ a : Fin N, Er a a) = siteNumOp r := by
    have hdiag : ∀ a : Fin N, Er a a = numOp r a := fun a ↦ (numOp_def r a).symm
    simp_rw [hdiag]; exact (siteNumOp_def r).symm
  have hsum_Er_apply : ∀ x : FockSpace V N, (∑ a : Fin N, Er a a x) = siteNumOp r x := fun x ↦ by
    rw [← LinearMap.sum_apply, hsum_Er]
  have hM_comm : ∀ a b c d x,
      blockFlavorOp M a b (Er c d x) = Er c d (blockFlavorOp M a b x) := by
    intro a b c d x
    simp only [blockFlavorOp_def, LinearMap.sum_apply, map_sum, LinearMap.comp_apply]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hvr : v ≠ r := fun h ↦ hrM (h ▸ hv)
    exact createOp_annihilateOp_comm_ne hvr a b c d x
  have hM_psi : ∀ a b, blockFlavorOp M a b ψ = if a = b then ψ else 0 :=
    blockFlavorOp_nMer_flavorSingletCovering T e i s
  have hquad : (∑ a : Fin N, ∑ b : Fin N, blockFlavorOp B a b (blockFlavorOp B b a ψ)) =
      (N : ℝ) • ψ + (2 : ℝ) • siteNumOp r ψ + ∑ a : Fin N, ∑ b : Fin N, Er a b (Er b a ψ) := by
    have hterm : ∀ a b : Fin N,
        blockFlavorOp B a b (blockFlavorOp B b a ψ) =
          (if b = a then ψ else 0) +
          Er b a (if a = b then ψ else 0) +
          Er a b (if b = a then ψ else 0) +
          Er a b (Er b a ψ) := fun a b ↦ by
      rw [hsplit_op b a ψ, map_add, hsplit_op a b (blockFlavorOp M b a ψ),
        hsplit_op a b (Er b a ψ), hM_psi b a, hM_comm a b b a ψ, hM_psi a b]
      by_cases h1 : a = b
      · subst h1
        simp only [↓reduceIte, hM_psi a a]
        abel
      · have h2 : b ≠ a := Ne.symm h1
        simp only [h1, h2, ↓reduceIte, map_zero, zero_add, add_zero]
    simp_rw [hterm, Finset.sum_add_distrib]
    have s1 : (∑ a : Fin N, ∑ b : Fin N, if b = a then ψ else 0) = (N : ℝ) • ψ := by
      simp [Finset.sum_ite_eq', ← Nat.cast_smul_eq_nsmul ℝ]
    have s2 : (∑ a : Fin N, ∑ b : Fin N, Er b a (if a = b then ψ else 0)) = siteNumOp r ψ := by
      have hi : ∀ a b : Fin N,
          Er b a (if a = b then ψ else 0) = if a = b then Er a a ψ else 0 := fun a b ↦ by
        split_ifs with h <;> simp [h]
      simp_rw [hi, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _), hsum_Er_apply]
    have s3 : (∑ a : Fin N, ∑ b : Fin N, Er a b (if b = a then ψ else 0)) = siteNumOp r ψ := by
      have hi : ∀ a b : Fin N,
          Er a b (if b = a then ψ else 0) = if b = a then Er a a ψ else 0 := fun a b ↦ by
        split_ifs with h <;> simp [h]
      simp_rw [hi, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _), hsum_Er_apply]
    rw [s1, s2, s3, two_smul]; abel
  have hdiag1 : (∑ a : Fin N, blockFlavorOp B a a) ψ = (N : ℝ) • ψ + siteNumOp r ψ := by
    simp only [LinearMap.sum_apply, hsplit_op, Finset.sum_add_distrib, hM_psi, ↓reduceIte,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
    rw [hsum_Er_apply]
  have hdiag2 : (∑ a : Fin N, blockFlavorOp B a a) ((∑ a : Fin N, blockFlavorOp B a a) ψ) =
      ((N : ℝ) ^ 2) • ψ + (2 * (N : ℝ)) • siteNumOp r ψ + siteNumOp r (siteNumOp r ψ) := by
    rw [hdiag1, map_add, map_smul, hdiag1, smul_add, smul_smul, ← sq]
    simp only [LinearMap.sum_apply, hsplit_op, Finset.sum_add_distrib]
    have hm_r : (∑ a : Fin N, blockFlavorOp M a a (siteNumOp r ψ)) = (N : ℝ) • siteNumOp r ψ := by
      simp_rw [blockFlavorOp_comm_siteNumOp_notMem hrM, ← map_sum]
      have hs : (∑ a : Fin N, blockFlavorOp M a a ψ) = (N : ℝ) • ψ := by
        simp [hM_psi, ← Nat.cast_smul_eq_nsmul ℝ]
      rw [hs, map_smul]
    have her_r : (∑ a : Fin N, Er a a (siteNumOp r ψ)) = siteNumOp r (siteNumOp r ψ) :=
      hsum_Er_apply (siteNumOp r ψ)
    rw [hm_r, her_r, two_mul, add_smul]; abel
  have hr_cas : blockCasimirOp gen {r} ψ = heisenbergDotOp gen r r ψ := by
    rw [blockCasimirOp_def, heisenbergDotOp_def]
    simp [blockGenReOp_def, blockGenImOp_def]
  have hr_cas_exp : blockCasimirOp gen {r} ψ =
      (1 / 2 : ℝ) • (∑ a : Fin N, ∑ b : Fin N, Er a b (Er b a ψ)) -
        (1 / (2 * (N : ℝ))) • siteNumOp r (siteNumOp r ψ) := by
    rw [blockCasimirOp_eq_blockFlavorOp gen hN1 {r} ψ, hEr_single]
    simp_rw [LinearMap.sum_apply, hsum_Er_apply]
  have hr_cas_val : blockCasimirOp gen {r} ψ =
      (((N : ℝ) ^ 2 - 1) / (2 * (N : ℝ))) • siteNumOp r ψ := by
    rw [hr_cas, heisenbergDotOp_self_flavorSingletCovering]
  have htot_cas : blockCasimirOp gen B ψ =
      (((N : ℝ) ^ 2 - 1) / (2 * (N : ℝ))) • siteNumOp r ψ := by
    rw [blockCasimirOp_eq_blockFlavorOp gen hN1 B ψ, hquad, hdiag2]
    have hEr_quad : (1 / 2 : ℝ) • (∑ a : Fin N, ∑ b : Fin N, Er a b (Er b a ψ)) =
        blockCasimirOp gen {r} ψ + (1 / (2 * (N : ℝ))) • siteNumOp r (siteNumOp r ψ) :=
      eq_add_of_sub_eq hr_cas_exp.symm
    rw [smul_add, smul_add, hEr_quad, hr_cas_val, smul_add, smul_add]
    have h1 : (1 / 2 : ℝ) * (N : ℝ) - (1 / (2 * (N : ℝ))) * (N : ℝ) ^ 2 = 0 := by
      field_simp; ring
    have h2 : (1 / 2 : ℝ) * 2 - (1 / (2 * (N : ℝ))) * (2 * (N : ℝ)) = 0 := by
      field_simp; ring
    simp only [smul_smul]
    calc
      ((1 / 2 : ℝ) * (N : ℝ)) • ψ + ((1 / 2 : ℝ) * 2) • siteNumOp r ψ +
          ((((N : ℝ) ^ 2 - 1) / (2 * (N : ℝ))) • siteNumOp r ψ +
            (1 / (2 * (N : ℝ))) • siteNumOp r (siteNumOp r ψ)) -
          ((1 / (2 * (N : ℝ)) * (N : ℝ) ^ 2) • ψ +
            (1 / (2 * (N : ℝ)) * (2 * (N : ℝ))) • siteNumOp r ψ +
            (1 / (2 * (N : ℝ))) • siteNumOp r (siteNumOp r ψ))
          = (((1 / 2 : ℝ) * (N : ℝ) - 1 / (2 * (N : ℝ)) * (N : ℝ) ^ 2) • ψ) +
            (((1 / 2 : ℝ) * 2 - 1 / (2 * (N : ℝ)) * (2 * (N : ℝ))) • siteNumOp r ψ) +
            (((N : ℝ) ^ 2 - 1) / (2 * (N : ℝ))) • siteNumOp r ψ := by
          simp only [sub_smul]; abel
      _ = (((N : ℝ) ^ 2 - 1) / (2 * (N : ℝ))) • siteNumOp r ψ := by
          rw [h1, h2, zero_smul, zero_smul, zero_add, zero_add]
  have hsingle_sum : blockSingleCasimirSumOp gen B ψ =
      (((N : ℝ) ^ 2 - 1) / (2 * (N : ℝ))) • ((N : ℝ) • ψ + siteNumOp r ψ) := by
    rw [blockSingleCasimirSumOp_def, hB, LinearMap.sum_apply, Finset.sum_insert hrM, add_comm]
    have hM_sum : (∑ v ∈ M, heisenbergDotOp gen v v ψ) =
        (((N : ℝ) ^ 2 - 1) / (2 * (N : ℝ))) • ((N : ℝ) • ψ) := by
      have hterm : ∀ v ∈ M,
          heisenbergDotOp gen v v ψ = (((N : ℝ) ^ 2 - 1) / (2 * (N : ℝ))) • ψ := fun v hv ↦ by
        rw [heisenbergDotOp_self_flavorSingletCovering, siteNumOp_nMer_singleHole T e i s v hv]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, T.card_nMer h s,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_comm]
    rw [hM_sum, heisenbergDotOp_self_flavorSingletCovering, ← smul_add, add_comm]
  rw [blockCasimirDiffOp_def, LinearMap.sub_apply, htot_cas, hsingle_sum, smul_add,
    sub_add_eq_sub_sub_swap, sub_self, zero_sub, smul_smul, ← neg_smul]
  congr 1; field_simp

private lemma singleHole_block_card_split (B : Finset V) (hB : B.card = N + 1)
    {ψ : FockSpace V N} (hψ : ψ ∈ SingleHoleSubspace (V := V) (N := N)) :
    ∃ ψN ψSucc : FockSpace V N, ψ = ψN + ψSucc ∧
      ψN ∈ Submodule.span ℝ {v : FockSpace V N | ∃ S : Finset (V ×ₗ Fin N),
        IsSingleOccupancy S ∧ (B.filter (fun i ↦ siteFlavorOpt S i ≠ none)).card = N ∧
        v = fockBasis S} ∧
      ψSucc ∈ fullBlockSubspace V N B := by
  classical
  refine Submodule.span_induction ?_ ⟨0, 0, by simp, Submodule.zero_mem _, Submodule.zero_mem _⟩
    (fun _ _ _ _ ⟨xN, xS, hx, hxN, hxS⟩ ⟨yN, yS, hy, hyN, hyS⟩ ↦
      ⟨xN + yN, xS + yS, by rw [hx, hy]; abel, Submodule.add_mem _ hxN hyN,
        Submodule.add_mem _ hxS hyS⟩)
    (fun r _ _ ⟨xN, xS, hx, hxN, hxS⟩ ↦
      ⟨r • xN, r • xS, by rw [hx, smul_add], Submodule.smul_mem _ r hxN,
        Submodule.smul_mem _ r hxS⟩) hψ
  rintro _ ⟨S, hS, rfl⟩
  obtain ⟨c, rfl, _⟩ := existsUnique_singleHoleState_of_isSingleHoleConfig hS
  have hfilt : B.filter (fun i ↦ siteFlavorOpt c.toModeSet i ≠ none) = B.erase c.hole := by
    ext v; simp only [Finset.mem_filter, Finset.mem_erase, ne_eq]
    refine ⟨fun ⟨hvB, hvne⟩ ↦ ⟨fun heq ↦ hvne ?_, hvB⟩, fun ⟨hne, hvB⟩ ↦ ⟨hvB, ?_⟩⟩
    · subst heq; by_contra hsome
      obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp hsome
      have hm := (SingleHoleState.mem_toModeSet c (modeIdx c.hole a)).mp
        (mem_of_siteFlavorOpt_eq_some ha)
      change c.occ c.hole = some a at hm; rw [c.occ_hole] at hm; cases hm
    · intro hnone
      obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp (c.occ_ne_none_of_ne hne)
      have hsome := siteFlavorOpt_of_isSingleOccupancy c.isSingleHoleConfig_toModeSet.1
        ((SingleHoleState.mem_toModeSet c (modeIdx v a)).mpr ha)
      rw [hnone] at hsome; cases hsome
  by_cases hhole : c.hole ∈ B
  · refine ⟨fockBasis c.toModeSet, 0, by simp,
      Submodule.subset_span ⟨c.toModeSet, c.isSingleHoleConfig_toModeSet.1, ?_, rfl⟩,
      Submodule.zero_mem _⟩
    rw [hfilt, Finset.card_erase_of_mem hhole, hB]; omega
  · refine ⟨0, fockBasis c.toModeSet, by simp, Submodule.zero_mem _,
      Submodule.subset_span ⟨c.toModeSet, c.isSingleHoleConfig_toModeSet.1, ?_, rfl⟩⟩
    rw [hfilt, Finset.erase_eq_of_notMem hhole, hB]

/-- **Section IV Corollary 2 (`tjModel_subgraphTree_ground_state`, lines 369–412)**:
For an `SU(N)` `t`-`J` Hamiltonian `tjOp G params` on a subgraph tree `T : SubgraphTree G N`
(`N ≥ 2`), suppose `params.J u v = J_s s ≥ 0` is uniform within each subgraph block `T.block s`
and `params.K i j k ≥ 0` vanishes unless `{i, j, k} ⊆ T.block s` for some block `s`. Then the
ground state of `tjOp G params` in `SingleHoleSubspace` is unique (up to scaling) and is a
strictly positive superposition `∑ i, A i • |i, FSC⟩` of the `SU(N)` flavor-singlet covering
states. -/
theorem tjModel_subgraphTree_ground_state (T : SubgraphTree G N) (params : TJParams G)
    (e : Fin (N * T.numSubgraphs + 1) ≃o V) (J_s : Fin T.numSubgraphs → ℝ)
    (hJ_s_nonneg : ∀ s, 0 ≤ J_s s)
    (hJ_match : ∀ s, ∀ {u v : V}, u ∈ T.block s → v ∈ T.block s → u ≠ v → params.J u v = J_s s)
    (hK_block : ∀ {i j k : V}, G.Adj i j → G.Adj j k → i ≠ k → params.K i j k ≠ 0 →
      ∃ s : Fin T.numSubgraphs, i ∈ T.block s ∧ j ∈ T.block s ∧ k ∈ T.block s) :
    ∃ (E₀ : ℝ) (A : Fin (N * T.numSubgraphs + 1) → ℝ),
      (∀ i, 0 < A i) ∧
      (let ψ₀ := ∑ i, A i • flavorSingletCovering T e i
       ψ₀ ∈ TreeBalancedSubspace T ∧
       ψ₀ ∈ SingleHoleSubspace ∧
       ψ₀ ≠ 0 ∧
       tjOp G params ψ₀ = E₀ • ψ₀ ∧
       (∀ ψ ∈ SingleHoleSubspace (V := V) (N := N),
         E₀ * fockInner ψ ψ ≤ fockInner ψ (tjOp G params ψ)) ∧
       (∀ ψ ∈ SingleHoleSubspace (V := V) (N := N),
         E₀ * fockInner ψ ψ = fockInner ψ (tjOp G params ψ) → ∃ c : ℝ, ψ = c • ψ₀) ∧
       (∀ ψ ∈ SingleHoleSubspace (V := V) (N := N),
         tjOp G params ψ = E₀ • ψ → ∃ c : ℝ, ψ = c • ψ₀)) := by
  classical
  have hN1 : 1 ≤ N := le_trans (by omega) T.two_le_flavors
  let gen : SUNGenerators N := gellMannGenerators N
  let shiftV (n : V → ℕ) : ℝ :=
    ∑ s : Fin T.numSubgraphs, ((1 / 2 : ℝ) * J_s s * (((N : ℝ) - 1) / (2 * (N : ℝ)))) *
      ∑ i ∈ T.block s, ∑ j ∈ T.block s, if i ≠ j then (n i : ℝ) * (n j : ℝ) else 0
  let params' : HubbardParams G :=
    { t := params.t
      t_symm := params.t_symm
      t_pos := params.t_pos
      t_zero_of_not_adj := params.t_zero_of_not_adj
      Vpot := fun n ↦ params.Vpot n - shiftV n }
  have hdecomp : ∀ {ψ : FockSpace V N}, ψ ∈ SingleHoleSubspace (V := V) (N := N) →
      tjOp G params ψ = reducedTreeOp G params' params.K ψ +
        ∑ s : Fin T.numSubgraphs, ((1 / 2 : ℝ) * J_s s) •
          blockCasimirDiffOp gen (T.block s) ψ := by
    intro ψ hψ
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ ha hb ↦ by simp only [map_add, ha, hb, smul_add, Finset.sum_add_distrib]; abel)
      (fun r _ _ ha ↦ by
        simp only [map_smul, ha, smul_add, Finset.smul_sum]
        congr 1; exact Finset.sum_congr rfl fun s _ ↦ smul_comm _ _ _) hψ
    rintro _ ⟨S, hS, rfl⟩
    have hocc : IsSingleOccupancy S := hS.1
    have hden_pair : ∀ (s : Fin T.numSubgraphs),
        blockDensityPairOp (J_s s) (T.block s) (fockBasis S) =
          (((1 / 2 : ℝ) * J_s s * (((N : ℝ) - 1) / (2 * (N : ℝ)))) *
            ∑ i ∈ T.block s, ∑ j ∈ T.block s,
              if i ≠ j then (occProfile S i : ℝ) * (occProfile S j : ℝ) else 0) •
            fockBasis S := fun s ↦ by
      rw [blockDensityPairOp_def, LinearMap.smul_apply, LinearMap.sum_apply, Finset.smul_sum,
        Finset.mul_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [LinearMap.sum_apply, Finset.smul_sum, Finset.mul_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hij
      · rw [LinearMap.comp_apply, siteNumOp_fockBasis, map_smul, siteNumOp_fockBasis, smul_smul,
          smul_smul,
          show (S.filter (fun p ↦ (ofLex p).1 = j)).card = occProfile S j from rfl,
          show (S.filter (fun p ↦ (ofLex p).1 = i)).card = occProfile S i from rfl]
        congr 1; ring
      · simp
    have hheis_sum : totalHeisenbergOp G params.J (fockBasis S) =
        ∑ s : Fin T.numSubgraphs, ((1 / 2 : ℝ) * J_s s) •
          blockCasimirDiffOp gen (T.block s) (fockBasis S) -
        (shiftV (occProfile S)) • fockBasis S := by
      rw [totalHeisenbergOp_eq_sum_blockHeisenbergOp T params J_s hJ_match, LinearMap.sum_apply]
      simp_rw [blockHeisenbergOp_eq_casimir gen _ _ hocc, Finset.sum_sub_distrib, hden_pair,
        ← Finset.sum_smul]
      rfl
    have hpot : gutzwillerProj (densityInteractionOp params'.Vpot (gutzwillerProj (fockBasis S))) =
        gutzwillerProj (densityInteractionOp params.Vpot (gutzwillerProj (fockBasis S))) -
        (shiftV (occProfile S)) • fockBasis S := by
      rw [gutzwillerProj_fockBasis, ite_eq_left hocc, densityInteractionOp_fockBasis,
        densityInteractionOp_fockBasis, map_smul, map_smul, gutzwillerProj_fockBasis,
        ite_eq_left hocc, sub_smul]
    rw [tjOp_def, LinearMap.add_apply, LinearMap.add_apply, hheis_sum, reducedTreeOp_def,
      LinearMap.add_apply, hubbardOp_def, hubbardOp_def, LinearMap.add_apply, LinearMap.add_apply,
      LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, hpot]
    change _ + _ + (_ - _) + _ = _
    abel
  obtain ⟨E_red, A, hA_pos, hbal, hsingle, hne, heig_red, hray_red, huniq_ray, huniq_eig⟩ :=
    reducedTree_ground_state_fsc T params' params.K hK_block
      (fun {i j k} hij hjk hik ↦ params.K_nonneg hij hjk hik) params.K_symm e
  let ψ₀ : FockSpace V N := ∑ i, A i • flavorSingletCovering T e i
  let E_cas : ℝ := - ∑ s : Fin T.numSubgraphs,
    ((1 / 2 : ℝ) * J_s s) * (((N : ℝ) ^ 2 - 1) / 2)
  let E₀ : ℝ := E_red + E_cas
  have hcas_ψ₀ : (∑ s : Fin T.numSubgraphs, ((1 / 2 : ℝ) * J_s s) •
      blockCasimirDiffOp gen (T.block s) ψ₀) = E_cas • ψ₀ := by
    have hterm : ∀ s : Fin T.numSubgraphs, ((1 / 2 : ℝ) * J_s s) •
        blockCasimirDiffOp gen (T.block s) ψ₀ =
        (-(((1 / 2 : ℝ) * J_s s) * (((N : ℝ) ^ 2 - 1) / 2))) • ψ₀ := fun s ↦ by
      simp only [ψ₀, map_sum, map_smul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [blockCasimirDiffOp_flavorSingletCovering T e i s gen, smul_smul, smul_smul, smul_smul]
      congr 1; ring
    rw [Finset.sum_congr rfl fun s _ ↦ hterm s, ← Finset.sum_smul, Finset.sum_neg_distrib]
  have heig₀ : tjOp G params ψ₀ = E₀ • ψ₀ := by
    rw [hdecomp hsingle, heig_red, hcas_ψ₀, ← add_smul]
  have hcas_ray : ∀ {ψ : FockSpace V N}, ψ ∈ SingleHoleSubspace (V := V) (N := N) →
      E_cas * fockInner ψ ψ ≤
        fockInner ψ (∑ s : Fin T.numSubgraphs, ((1 / 2 : ℝ) * J_s s) •
          blockCasimirDiffOp gen (T.block s) ψ) := by
    intro ψ hψ
    rw [fockInner_sum_right, show E_cas * fockInner ψ ψ =
        ∑ s : Fin T.numSubgraphs, (-(((1 / 2 : ℝ) * J_s s) * (((N : ℝ) ^ 2 - 1) / 2))) *
          fockInner ψ ψ by
      rw [← Finset.sum_mul, Finset.sum_neg_distrib]]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    obtain ⟨ψN, ψSucc, rfl, hN_mem, hS_mem⟩ :=
      singleHole_block_card_split (T.block s) (T.block_card s) hψ
    have hlb := (blockCasimirDiffOp_lower_bound gen hN1 (T.block s) hN_mem hS_mem).1
    rw [fockInner_smul_right]
    have hcoef : 0 ≤ (1 / 2 : ℝ) * J_s s := mul_nonneg (by norm_num) (hJ_s_nonneg s)
    linarith [mul_le_mul_of_nonneg_left hlb hcoef]
  have hray₀ : ∀ ψ ∈ SingleHoleSubspace (V := V) (N := N),
      E₀ * fockInner ψ ψ ≤ fockInner ψ (tjOp G params ψ) := by
    intro ψ hψ
    rw [hdecomp hψ, fockInner_add_right, add_mul]
    exact add_le_add (hray_red ψ hψ) (hcas_ray hψ)
  have huniq_ray₀ : ∀ ψ ∈ SingleHoleSubspace (V := V) (N := N),
      E₀ * fockInner ψ ψ = fockInner ψ (tjOp G params ψ) → ∃ c : ℝ, ψ = c • ψ₀ := by
    intro ψ hψ heq
    rw [hdecomp hψ, fockInner_add_right, add_mul] at heq
    have hle1 := hray_red ψ hψ
    have hle2 := hcas_ray hψ
    exact huniq_ray ψ hψ (by linarith)
  refine ⟨E₀, A, hA_pos, hbal, hsingle, hne, heig₀, hray₀, huniq_ray₀, fun ψ hψ heig ↦ ?_⟩
  exact huniq_ray₀ ψ hψ (by rw [heig, fockInner_smul_right])

end SubgraphTreeTJGroundState

end Papers.arxiv_2307_09500

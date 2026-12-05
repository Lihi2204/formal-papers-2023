module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dekui Peng, "The Lattice of Group
   Topologies", arXiv:2310.08269, https://arxiv.org/abs/2310.08269. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.DirectSum.Basic
public import Mathlib.Data.Rat.Denumerable
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.Topology.Instances.ZMod
public import Papers.arxiv_2310_08269.ComfortRossDuality

/-!
# Infinite Non-Refinable Chains of Distinct Cardinalities in Group Topology Lattices

This module formalizes the infinite-chain cardinality results from Section 2 (lines 609–627 and
647–652) of Dekui Peng, *"On The Lattice of Group Topologies"* (`arXiv:2310.08269`), proving that
two infinite non-refinable chains sharing the same endpoints in $\mathcal{L}_G$ need not share
the same cardinality even when $G$ is abelian.

## Main declarations

- `zmodAddSubgroupOrderIso`, `finSuppSubgroup`, `dense_finSuppSubgroup`, `blockSubgroupEmb`,
  `exists_nonRefinableChains_dense_addSubgroup_nat_zmod`: construction of two non-refinable chains
  of dense subgroups between common endpoints in $\mathbb{Z}(p)^\omega$ ($p$ prime) of
  cardinalities $\aleph_0$ and $\mathfrak{c} = 2^{\aleph_0}$ (`\label{Le:Densub}`).
- `zmodToUnitAddCircle`, `pontryaginDualDirectSumZModEquiv`,
  `exists_nonRefinableChains_hausdorff_precompact_directSum_zmod`: topological isomorphism
  $\widehat{\bigoplus_\omega \mathbb{Z}(p)} \simeqₜ+ \mathbb{Z}(p)^\omega$ and transport of
  the two chains to Hausdorff precompact topologies in
  $\mathcal{L}_{\bigoplus_\omega \mathbb{Z}(p)}$ (`Corollary`).

## Source correspondence

In `lattice.tex` (Section 2, lines 609–627 and 647–652):

- Dense subgroup chains of cardinalities $\omega$ and $2^\omega$ in $\mathbb{Z}(p)^\omega$
  (`\label{Le:Densub}`, lines 611–627): `exists_nonRefinableChains_dense_addSubgroup_nat_zmod`.
- Hausdorff precompact topology chains of cardinalities $\omega$ and $2^\omega$ in
  $\mathcal{L}_{\bigoplus_\omega \mathbb{Z}(p)}$ (`Corollary`, lines 649–651):
  `pontryaginDualDirectSumZModEquiv`,
  `exists_nonRefinableChains_hausdorff_precompact_directSum_zmod`.
-/

@[expose] public section

noncomputable section

open Filter Function Set Topology
open scoped Cardinal Pointwise Real

namespace Papers.arxiv_2310_08269

/-! ### Non-Refinable Chains of Dense Subgroups in $(\mathbb{Z}/p\mathbb{Z})^\omega$ -/

section DenseSubgroupChains

/-- Over a prime field `ZMod p`, additive subgroups of `ℕ → ZMod p` coincide order-isomorphically
with `ZMod p`-submodules. -/
def zmodAddSubgroupOrderIso (p : ℕ) [Fact p.Prime] :
    AddSubgroup (ℕ → ZMod p) ≃o Submodule (ZMod p) (ℕ → ZMod p) where
  toFun S :=
    { carrier := S
      add_mem' := S.add_mem
      zero_mem' := S.zero_mem
      smul_mem' := fun c {x} hx ↦ by
        rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul]
        exact S.nsmul_mem hx c.val }
  invFun W := W.toAddSubgroup
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Standard `n`-th coordinate vector in `ℕ → ZMod p`. -/
def stdBasisVec (p : ℕ) (n : ℕ) : ℕ → ZMod p :=
  Pi.single n 1

/-- The subgroup of finitely supported sequences in `ℕ → ZMod p`. -/
def finSuppSubgroup (p : ℕ) [Fact p.Prime] : AddSubgroup (ℕ → ZMod p) :=
  (Submodule.span (ZMod p) (Set.range (stdBasisVec p))).toAddSubgroup

lemma eventually_eq_zero_of_mem_finSuppSubgroup {p : ℕ} [Fact p.Prime]
    {x : ℕ → ZMod p} (hx : x ∈ finSuppSubgroup p) :
    ∃ N : ℕ, ∀ n ≥ N, x n = 0 := by
  have hx' : x ∈ Submodule.span (ZMod p) (Set.range (stdBasisVec p)) := hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨k, rfl⟩
    refine ⟨k + 1, fun n hn ↦ ?_⟩
    simp [stdBasisVec, Pi.single_eq_of_ne (by omega : n ≠ k)]
  | zero => exact ⟨0, fun _ _ ↦ rfl⟩
  | add u v _ _ hu hv =>
    rcases hu with ⟨N₁, hN₁⟩
    rcases hv with ⟨N₂, hN₂⟩
    exact ⟨max N₁ N₂, fun n hn ↦ by
      simp [hN₁ n (le_trans (le_max_left _ _) hn), hN₂ n (le_trans (le_max_right _ _) hn)]⟩
  | smul c u _ hu =>
    rcases hu with ⟨N, hN⟩
    exact ⟨N, fun n hn ↦ by simp [hN n hn]⟩

/-- The finitely supported subgroup `finSuppSubgroup p` is dense in `ℕ → ZMod p`. -/
theorem dense_finSuppSubgroup (p : ℕ) [Fact p.Prime] :
    Dense (finSuppSubgroup p : Set (ℕ → ZMod p)) := by
  rw [dense_iff_inter_open]
  intro U hU ⟨f, hfU⟩
  rw [isOpen_pi_iff] at hU
  rcases hU f hfU with ⟨I, u, hfu, hsub⟩
  let g : ℕ → ZMod p := ∑ i ∈ I, f i • stdBasisVec p i
  have hg_mem : g ∈ finSuppSubgroup p := by
    change g ∈ Submodule.span (ZMod p) (Set.range (stdBasisVec p))
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hgU : g ∈ U := by
    refine hsub fun i hi ↦ ?_
    have hgi : g i = f i := by
      dsimp [g]
      rw [Finset.sum_apply, Finset.sum_eq_single i]
      · simp [stdBasisVec]
      · intro b _ hbi
        simp [stdBasisVec, Pi.single_eq_of_ne (Ne.symm hbi)]
      · intro hi'
        exact (hi' hi).elim
    rw [hgi]
    exact (hfu i hi).2
  exact ⟨g, hgU, hg_mem⟩

/-- Injective pairing encoding `ℕ × ℕ → ℕ`. -/
def pairCode (k m : ℕ) : ℕ :=
  Encodable.encode (k, m)

lemma pairCode_inj {k₁ m₁ k₂ m₂ : ℕ} (h : pairCode k₁ m₁ = pairCode k₂ m₂) :
    k₁ = k₂ ∧ m₁ = m₂ :=
  Prod.mk.inj (Encodable.encode_injective h)

/-- Indicator vector of the `k`-th infinite block `{pairCode k m | m : ℕ}` in `ℕ → ZMod p`. -/
def blockVec (p : ℕ) (k : ℕ) : ℕ → ZMod p :=
  fun n ↦ @ite _ (n ∈ Set.range (fun m : ℕ ↦ pairCode k m)) (Classical.propDecidable _) 1 0

lemma blockVec_apply_pairCode_self (p : ℕ) (k m : ℕ) :
    blockVec p k (pairCode k m) = 1 := by
  simp [blockVec]

lemma blockVec_apply_pairCode_of_ne (p : ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≠ k₂) (m : ℕ) :
    blockVec p k₁ (pairCode k₂ m) = 0 := by
  simp only [blockVec, Set.mem_range, ite_eq_right_iff]
  rintro ⟨x, hx⟩
  exact (hk (pairCode_inj hx).1).elim

lemma subset_of_finSupp_sup_blockSpan_le {p : ℕ} [Fact p.Prime] {A B : Set ℕ}
    (hAB : finSuppSubgroup p ⊔ (Submodule.span (ZMod p) (blockVec p '' A)).toAddSubgroup ≤
      finSuppSubgroup p ⊔ (Submodule.span (ZMod p) (blockVec p '' B)).toAddSubgroup) :
    A ⊆ B := by
  intro k hk
  have hvk : blockVec p k ∈
      finSuppSubgroup p ⊔ (Submodule.span (ZMod p) (blockVec p '' B)).toAddSubgroup :=
    hAB (AddSubgroup.mem_sup_right (Submodule.subset_span ⟨k, hk, rfl⟩))
  rw [AddSubgroup.mem_sup] at hvk
  rcases hvk with ⟨u, hu, y, hy, huy⟩
  have hy' : y ∈ Submodule.span (ZMod p) (blockVec p '' B) := hy
  by_contra hkB
  have hy_zero : ∀ m : ℕ, y (pairCode k m) = 0 := by
    clear hy huy
    intro m
    induction hy' using Submodule.span_induction with
    | mem z hz =>
      rcases hz with ⟨j, hjB, rfl⟩
      exact blockVec_apply_pairCode_of_ne p (fun hjk ↦ by subst hjk; exact hkB hjB) m
    | zero => rfl
    | add a b _ _ ha hb => simp [ha, hb]
    | smul c a _ ha => simp [ha]
  rcases eventually_eq_zero_of_mem_finSuppSubgroup hu with ⟨N, hN⟩
  have hfin : {m : ℕ | pairCode k m < N}.Finite :=
    (Set.finite_lt_nat N).preimage fun m₁ _ m₂ _ h ↦ (pairCode_inj h).2
  obtain ⟨m, hm⟩ := (Set.infinite_univ.sdiff hfin).nonempty
  have hm_ge : N ≤ pairCode k m := Nat.not_lt.mp hm.2
  have hval := congrFun huy (pairCode k m)
  rw [Pi.add_apply, hN _ hm_ge, hy_zero m, zero_add, blockVec_apply_pairCode_self] at hval
  exact zero_ne_one hval

/-- Order embedding `Set ℕ ↪o AddSubgroup (ℕ → ZMod p)` sending `S` to
`finSuppSubgroup p ⊔ span {blockVec p k | k ∈ S}`. -/
def blockSubgroupEmb (p : ℕ) [Fact p.Prime] : Set ℕ ↪o AddSubgroup (ℕ → ZMod p) where
  toFun S := finSuppSubgroup p ⊔ (Submodule.span (ZMod p) (blockVec p '' S)).toAddSubgroup
  inj' _ _ h := Subset.antisymm
    (subset_of_finSupp_sup_blockSpan_le h.le)
    (subset_of_finSupp_sup_blockSpan_le h.ge)
  map_rel_iff' :=
    ⟨subset_of_finSupp_sup_blockSpan_le,
     fun hST ↦ sup_le_sup_left (Submodule.span_mono (Set.image_mono hST)) _⟩

lemma blockSubgroupEmb_apply_empty (p : ℕ) [Fact p.Prime] :
    blockSubgroupEmb p ∅ = finSuppSubgroup p := by
  change finSuppSubgroup p ⊔ (Submodule.span (ZMod p) (blockVec p '' ∅)).toAddSubgroup =
    finSuppSubgroup p
  simp

lemma blockSubgroupEmb_covBy_insert (p : ℕ) [Fact p.Prime] {S : Set ℕ} {k : ℕ} (hk : k ∉ S) :
    blockSubgroupEmb p S ⋖ blockSubgroupEmb p (insert k S) := by
  have hlt : blockSubgroupEmb p S < blockSubgroupEmb p (insert k S) :=
    (blockSubgroupEmb p).lt_iff_lt.mpr (Set.ssubset_insert hk)
  refine ⟨hlt, fun P hSP hPS ↦ ?_⟩
  have hIns : blockSubgroupEmb p (insert k S) =
      blockSubgroupEmb p S ⊔ (Submodule.span (ZMod p) {blockVec p k}).toAddSubgroup := by
    change finSuppSubgroup p ⊔
        (Submodule.span (ZMod p) (blockVec p '' insert k S)).toAddSubgroup =
      (finSuppSubgroup p ⊔ (Submodule.span (ZMod p) (blockVec p '' S)).toAddSubgroup) ⊔
        (Submodule.span (ZMod p) {blockVec p k}).toAddSubgroup
    rw [Set.image_insert_eq, Submodule.span_insert]
    ext x
    simp only [AddSubgroup.mem_sup, Submodule.mem_toAddSubgroup, Submodule.mem_sup]
    refine ⟨?_, ?_⟩
    · rintro ⟨u, hu, _, ⟨w, hw, v, hv, rfl⟩, rfl⟩
      exact ⟨u + v, ⟨u, hu, v, hv, rfl⟩, w, hw, by abel⟩
    · rintro ⟨_, ⟨u, hu, v, hv, rfl⟩, w, hw, rfl⟩
      exact ⟨u, hu, w + v, ⟨w, hw, v, hv, rfl⟩, by abel⟩
  obtain ⟨y, hyP, hyS⟩ := IsConcreteLE.exists_of_lt hSP
  have hyIns : y ∈ blockSubgroupEmb p S ⊔ (Submodule.span (ZMod p) {blockVec p k}).toAddSubgroup :=
    hIns ▸ hPS.le hyP
  rw [AddSubgroup.mem_sup] at hyIns
  rcases hyIns with ⟨u, huS, w, hw, huw⟩
  have hw' : w ∈ Submodule.span (ZMod p) {blockVec p k} := hw
  rw [Submodule.mem_span_singleton] at hw'
  rcases hw' with ⟨c, rfl⟩
  have hc : c ≠ 0 := by
    rintro rfl
    simp only [zero_smul, add_zero] at huw
    exact hyS (huw ▸ huS)
  have hvk : blockVec p k ∈ P := by
    have hcy : c • blockVec p k ∈ P := by
      have heq : c • blockVec p k = y - u := eq_sub_of_add_eq' huw
      rw [heq]
      exact P.sub_mem hyP (hSP.le huS)
    have hsmul : c⁻¹ • (c • blockVec p k) ∈ P :=
      ((zmodAddSubgroupOrderIso p) P).smul_mem c⁻¹ hcy
    rw [smul_smul, inv_mul_cancel₀ hc, one_smul] at hsmul
    exact hsmul
  have hle : blockSubgroupEmb p (insert k S) ≤ P := by
    rw [hIns]
    refine sup_le hSP.le ?_
    change Submodule.span (ZMod p) {blockVec p k} ≤ zmodAddSubgroupOrderIso p P
    rw [Submodule.span_singleton_le_iff_mem]
    exact hvk
  exact hPS.not_ge hle

/-- Every maximal chain in `Set ℕ` maps under `blockSubgroupEmb p` to a non-refinable chain
between `blockSubgroupEmb p ∅` and `blockSubgroupEmb p Set.univ` in `AddSubgroup (ℕ → ZMod p)`. -/
theorem isNonRefinableChainBetween_image_blockSubgroupEmb (p : ℕ) [Fact p.Prime]
    {𝒟 : Set (Set ℕ)} (h𝒟 : IsMaxChain (· ⊆ ·) 𝒟) :
    Order.IsNonRefinableChainBetween (blockSubgroupEmb p ∅) (blockSubgroupEmb p Set.univ)
      (blockSubgroupEmb p '' 𝒟) := by
  have hemp : (∅ : Set ℕ) ∈ 𝒟 :=
    h𝒟.2 (h𝒟.1.insert fun D _ _ ↦ Or.inl (Set.empty_subset D))
      (Set.subset_insert _ _) ▸ Set.mem_insert _ _
  have huniv : (Set.univ : Set ℕ) ∈ 𝒟 :=
    h𝒟.2 (h𝒟.1.insert fun D _ _ ↦ Or.inr (Set.subset_univ D))
      (Set.subset_insert _ _) ▸ Set.mem_insert _ _
  have hchain : IsChain (· ≤ ·) (blockSubgroupEmb p '' 𝒟) :=
    h𝒟.1.image_of_map_rel _ _ (blockSubgroupEmb p) fun _ _ h ↦ (blockSubgroupEmb p).monotone h
  refine ⟨⟨∅, hemp, rfl⟩, ⟨Set.univ, huniv, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨D, -, rfl⟩
    exact ⟨(blockSubgroupEmb p).monotone (Set.empty_subset D),
      (blockSubgroupEmb p).monotone (Set.subset_univ D)⟩
  · rw [Order.isNonRefinableChain_iff_insert]
    refine ⟨hchain, fun P ⟨_, ⟨D₀, _, rfl⟩, hP_lo⟩ ⟨_, ⟨D₁, _, rfl⟩, hP_hi⟩ hins ↦ ?_⟩
    have hP_le_univ : P ≤ blockSubgroupEmb p Set.univ :=
      hP_hi.trans ((blockSubgroupEmb p).monotone (Set.subset_univ D₁))
    let 𝒟_le : Set (Set ℕ) := {D ∈ 𝒟 | blockSubgroupEmb p D ≤ P}
    let 𝒟_ge : Set (Set ℕ) := {D ∈ 𝒟 | P ≤ blockSubgroupEmb p D}
    have hsplit : ∀ D ∈ 𝒟, D ∈ 𝒟_le ∨ D ∈ 𝒟_ge := by
      intro D hD
      by_cases hEq : blockSubgroupEmb p D = P
      · exact Or.inl ⟨hD, hEq.le⟩
      · rcases hins (Set.mem_insert P _) (Set.mem_insert_of_mem P ⟨D, hD, rfl⟩)
            (Ne.symm hEq) with hPD | hDP
        · exact Or.inr ⟨hD, hPD⟩
        · exact Or.inl ⟨hD, hDP⟩
    let D_lo : Set ℕ := ⋃₀ 𝒟_le
    let D_hi : Set ℕ := ⋂₀ 𝒟_ge
    have hD_lo_mem : D_lo ∈ 𝒟 := by
      have hchain_lo : IsChain (· ⊆ ·) (insert D_lo 𝒟) :=
        h𝒟.1.insert fun D hD _ ↦ (hsplit D hD).elim
          (fun hD_le ↦ Or.inr (Set.subset_sUnion_of_mem hD_le))
          (fun hD_ge ↦ Or.inl (Set.sUnion_subset fun D' hD' ↦
            (blockSubgroupEmb p).le_iff_le.mp (hD'.2.trans hD_ge.2)))
      exact h𝒟.2 hchain_lo (Set.subset_insert _ _) ▸ Set.mem_insert _ _
    have hD_hi_mem : D_hi ∈ 𝒟 := by
      have hchain_hi : IsChain (· ⊆ ·) (insert D_hi 𝒟) :=
        h𝒟.1.insert fun D hD _ ↦ (hsplit D hD).elim
          (fun hD_le ↦ Or.inr (Set.subset_sInter fun D' hD' ↦
            (blockSubgroupEmb p).le_iff_le.mp (hD_le.2.trans hD'.2)))
          (fun hD_ge ↦ Or.inl (Set.sInter_subset_of_mem hD_ge))
      exact h𝒟.2 hchain_hi (Set.subset_insert _ _) ▸ Set.mem_insert _ _
    have hD_lo_le_P : blockSubgroupEmb p D_lo ≤ P := by
      dsimp [blockSubgroupEmb]
      refine sup_le ((blockSubgroupEmb_apply_empty p ▸
        (blockSubgroupEmb p).monotone (Set.empty_subset D₀)).trans hP_lo) ?_
      change Submodule.span (ZMod p) (blockVec p '' D_lo) ≤ zmodAddSubgroupOrderIso p P
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨k, ⟨D, hD_le, hkD⟩, rfl⟩
      exact hD_le.2 (AddSubgroup.mem_sup_right (Submodule.subset_span ⟨k, hkD, rfl⟩))
    have hP_le_D_hi : P ≤ blockSubgroupEmb p D_hi := by
      intro x hxP
      have hx_univ : x ∈ blockSubgroupEmb p Set.univ := hP_le_univ hxP
      rw [show blockSubgroupEmb p Set.univ =
          finSuppSubgroup p ⊔ (Submodule.span (ZMod p) (blockVec p '' Set.univ)).toAddSubgroup
        from rfl, AddSubgroup.mem_sup] at hx_univ
      rcases hx_univ with ⟨u, hu, y, hy, huy⟩
      have hy' : y ∈ Submodule.span (ZMod p) (blockVec p '' Set.univ) := hy
      have hy_mem : y ∈ Submodule.span (ZMod p) (blockVec p '' D_hi) := by
        rcases (Finsupp.mem_span_image_iff_linearCombination (ZMod p)).mp hy' with ⟨l, _, rfl⟩
        refine Submodule.sum_mem _ fun k hk_supp ↦ Submodule.smul_mem _ _ ?_
        refine Submodule.subset_span ⟨k, fun D hD_ge ↦ ?_, rfl⟩
        by_contra hkD
        have hxD : x ∈ blockSubgroupEmb p D := hD_ge.2 hxP
        rw [show blockSubgroupEmb p D =
            finSuppSubgroup p ⊔ (Submodule.span (ZMod p) (blockVec p '' D)).toAddSubgroup
          from rfl, AddSubgroup.mem_sup] at hxD
        rcases hxD with ⟨u', hu', y', hy', hu'y'⟩
        have hy'_mem : y' ∈ Submodule.span (ZMod p) (blockVec p '' D) := hy'
        have hy'_zero : ∀ m : ℕ, y' (pairCode k m) = 0 := by
          clear hy' huy hu'y'
          intro m
          induction hy'_mem using Submodule.span_induction with
          | mem z hz =>
            rcases hz with ⟨j, hjD, rfl⟩
            exact blockVec_apply_pairCode_of_ne p (fun hjk ↦ by subst hjk; exact hkD hjD) m
          | zero => rfl
          | add a b _ _ ha hb => simp [ha, hb]
          | smul c a _ ha => simp [ha]
        have hsum_val : ∀ m : ℕ,
            (Finsupp.linearCombination (ZMod p) (blockVec p) l) (pairCode k m) = l k := by
          intro m
          rw [Finsupp.linearCombination_apply, Finsupp.sum]
          change (∑ j ∈ l.support, l j • blockVec p j) (pairCode k m) = l k
          rw [Finset.sum_apply, Finset.sum_eq_single k]
          · simp [blockVec_apply_pairCode_self]
          · intro j _ hjk
            simp [blockVec_apply_pairCode_of_ne p hjk m]
          · intro hk'
            exact (hk' hk_supp).elim
        rcases eventually_eq_zero_of_mem_finSuppSubgroup hu with ⟨N₁, hN₁⟩
        rcases eventually_eq_zero_of_mem_finSuppSubgroup hu' with ⟨N₂, hN₂⟩
        have hfin : {m : ℕ | pairCode k m < max N₁ N₂}.Finite :=
          (Set.finite_lt_nat (max N₁ N₂)).preimage fun m₁ _ m₂ _ h ↦ (pairCode_inj h).2
        obtain ⟨m, hm⟩ := (Set.infinite_univ.sdiff hfin).nonempty
        have hm_ge : max N₁ N₂ ≤ pairCode k m := Nat.not_lt.mp hm.2
        have heq := congrFun (huy.trans hu'y'.symm) (pairCode k m)
        simp only [Pi.add_apply, hN₁ _ (le_trans (le_max_left _ _) hm_ge),
          hN₂ _ (le_trans (le_max_right _ _) hm_ge), hsum_val m, hy'_zero m, zero_add] at heq
        exact Finsupp.mem_support_iff.mp hk_supp heq
      rw [← huy]
      exact AddSubgroup.add_mem_sup hu hy_mem
    have hlo_sub_hi : D_lo ⊆ D_hi :=
      (blockSubgroupEmb p).le_iff_le.mp (hD_lo_le_P.trans hP_le_D_hi)
    by_cases hEq_D : D_lo = D_hi
    · exact ⟨D_lo, hD_lo_mem, (le_antisymm (hEq_D ▸ hP_le_D_hi) hD_lo_le_P).symm⟩
    · obtain ⟨k, hk_hi, hk_lo⟩ := Set.exists_of_ssubset (lt_of_le_of_ne hlo_sub_hi hEq_D)
      have hD_hi_eq : D_hi = insert k D_lo := by
        refine Subset.antisymm (fun j hj_hi ↦ ?_) (Set.insert_subset hk_hi hlo_sub_hi)
        by_contra hj_ins
        have hM_mem : insert k D_lo ∈ 𝒟 := by
          have hchain_M : IsChain (· ⊆ ·) (insert (insert k D_lo) 𝒟) :=
            h𝒟.1.insert fun D hD _ ↦ (hsplit D hD).elim
              (fun hD_le ↦
                Or.inr ((Set.subset_sUnion_of_mem hD_le).trans (Set.subset_insert k D_lo)))
              (fun hD_ge ↦ Or.inl (Set.insert_subset ((Set.sInter_subset_of_mem hD_ge) hk_hi)
                (hlo_sub_hi.trans (Set.sInter_subset_of_mem hD_ge))))
          exact h𝒟.2 hchain_M (Set.subset_insert _ _) ▸ Set.mem_insert _ _
        rcases hsplit (insert k D_lo) hM_mem with hM_le | hM_ge
        · exact hk_lo (Set.subset_sUnion_of_mem hM_le (Set.mem_insert k D_lo))
        · exact hj_ins ((Set.sInter_subset_of_mem hM_ge) hj_hi)
      have hcov : blockSubgroupEmb p D_lo ⋖ blockSubgroupEmb p D_hi :=
        hD_hi_eq ▸ blockSubgroupEmb_covBy_insert p hk_lo
      rcases hcov.wcovBy.eq_or_eq hD_lo_le_P hP_le_D_hi with h1 | h2
      · exact ⟨D_lo, hD_lo_mem, h1.symm⟩
      · exact ⟨D_hi, hD_hi_mem, h2.symm⟩

/-- The standard maximal chain `{Finset.range n | n : ℕ} ∪ {Set.univ}` of cardinality `ℵ₀`
in `Set ℕ`. -/
def aleph0SetChain : Set (Set ℕ) :=
  Set.range (fun n : ℕ ↦ (Finset.range n : Set ℕ)) ∪ {Set.univ}

lemma isMaxChain_aleph0SetChain : IsMaxChain (· ⊆ ·) aleph0SetChain := by
  refine ⟨?_, fun M hM hsub ↦ Subset.antisymm hsub fun x hx ↦ ?_⟩
  · rintro A (⟨m, rfl⟩ | rfl) B (⟨n, rfl⟩ | rfl) _
    · rcases le_total m n with hmn | hnm
      · exact Or.inl (Finset.coe_subset.mpr (Finset.range_mono hmn))
      · exact Or.inr (Finset.coe_subset.mpr (Finset.range_mono hnm))
    · exact Or.inl (Set.subset_univ _)
    · exact Or.inr (Set.subset_univ _)
    · exact Or.inl Subset.rfl
  · by_cases hx_univ : x = Set.univ
    · exact Or.inr hx_univ
    · left
      have hex : ∃ k, k ∉ x := by
        by_contra h; push Not at h; exact hx_univ (Set.eq_univ_of_forall h)
      obtain ⟨k, hk⟩ := hex
      have hx_sub : x ⊆ (Finset.range (k + 1) : Set ℕ) := by
        have hcomp := hM hx (hsub (Or.inl ⟨k + 1, rfl⟩))
          (fun heq ↦ hk (heq ▸ Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_self k))))
        refine hcomp.resolve_right fun hsup ↦ hk (hsup (Finset.mem_coe.mpr
          (Finset.mem_range.mpr (Nat.lt_succ_self k))))
      have hx_fin : x.Finite := (Finset.finite_toSet _).subset hx_sub
      by_cases hx_emp : x = ∅
      · exact ⟨0, by simp [hx_emp]⟩
      · have hx_ne : hx_fin.toFinset.Nonempty :=
          Finset.nonempty_iff_ne_empty.mpr fun h0 ↦ hx_emp (hx_fin.toFinset_eq_empty.mp h0)
        let m := hx_fin.toFinset.max' hx_ne
        have hm_mem : m ∈ x := hx_fin.mem_toFinset.mp (Finset.max'_mem _ hx_ne)
        refine ⟨m + 1, Set.ext fun i ↦ ?_⟩
        simp only [Finset.mem_coe, Finset.mem_range]
        refine ⟨fun hi ↦ ?_,
          fun hi ↦ Nat.lt_succ_of_le (Finset.le_max' _ i (hx_fin.mem_toFinset.mpr hi))⟩
        by_contra hi_not
        have hi_sub : x ⊆ (Finset.range (i + 1) : Set ℕ) := by
          have hcomp := hM hx (hsub (Or.inl ⟨i + 1, rfl⟩))
            (fun heq ↦ hi_not (heq ▸ Finset.mem_coe.mpr
              (Finset.mem_range.mpr (Nat.lt_succ_self i))))
          exact hcomp.resolve_right fun hsup ↦ hi_not (hsup (Finset.mem_coe.mpr
            (Finset.mem_range.mpr (Nat.lt_succ_self i))))
        have hm_lt : m < i + 1 := Finset.mem_range.mp (Finset.mem_coe.mp (hi_sub hm_mem))
        have hmi : m ≠ i := fun h ↦ hi_not (h ▸ hm_mem)
        omega

lemma mk_aleph0SetChain : #aleph0SetChain = Cardinal.aleph0 := by
  have hinj : Function.Injective (fun n : ℕ ↦ (Finset.range n : Set ℕ)) := fun m n h ↦ by
    simpa using congrArg Finset.card (Finset.coe_inj.mp h)
  have huniv_notMem : (Set.univ : Set ℕ) ∉ Set.range (fun n : ℕ ↦ (Finset.range n : Set ℕ)) := by
    rintro ⟨n, hn⟩
    have hn_mem : n ∈ (Set.univ : Set ℕ) := Set.mem_univ n
    rw [← hn, Finset.mem_coe, Finset.mem_range] at hn_mem
    omega
  rw [aleph0SetChain, Set.union_comm, Set.singleton_union, Cardinal.mk_insert huniv_notMem,
    Cardinal.mk_range_eq _ hinj, Cardinal.mk_denumerable]
  exact Cardinal.add_one_eq le_rfl

/-- Dedekind-cut maximal chain in `Set ℚ` of cardinality `continuum`. -/
def continuumRatChain : Set (Set ℚ) :=
  {∅, Set.univ} ∪ Set.range (fun r : ℝ ↦ {q : ℚ | (q : ℝ) < r}) ∪
    Set.range (fun r : ℝ ↦ {q : ℚ | (q : ℝ) ≤ r})

lemma isMaxChain_continuumRatChain : IsMaxChain (· ⊆ ·) continuumRatChain := by
  let cutLt : ℝ → Set ℚ := fun r ↦ {q : ℚ | (q : ℝ) < r}
  let cutLe : ℝ → Set ℚ := fun r ↦ {q : ℚ | (q : ℝ) ≤ r}
  have hmem_elim : ∀ {A : Set ℚ}, A ∈ continuumRatChain →
      A = ∅ ∨ A = Set.univ ∨ (∃ r : ℝ, cutLt r = A) ∨ (∃ r : ℝ, cutLe r = A) := by
    rintro A ((h0 | ⟨r, rfl⟩) | ⟨r, rfl⟩)
    · rcases h0 with rfl | h1
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (Set.mem_singleton_iff.mp h1))
    · exact Or.inr (Or.inr (Or.inl ⟨r, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨r, rfl⟩))
  refine ⟨?_, fun M hM hsub ↦ Subset.antisymm hsub fun Q hQ ↦ ?_⟩
  · intro A hA B hB _
    rcases hmem_elim hA with rfl | rfl | ⟨r₁, rfl⟩ | ⟨r₁, rfl⟩
    · exact Or.inl (Set.empty_subset B)
    · exact Or.inr (Set.subset_univ B)
    · rcases hmem_elim hB with rfl | rfl | ⟨r₂, rfl⟩ | ⟨r₂, rfl⟩
      · exact Or.inr (Set.empty_subset _)
      · exact Or.inl (Set.subset_univ _)
      · rcases le_total r₁ r₂ with h | h
        · exact Or.inl fun q (hq : (q : ℝ) < r₁) ↦ lt_of_lt_of_le hq h
        · exact Or.inr fun q (hq : (q : ℝ) < r₂) ↦ lt_of_lt_of_le hq h
      · rcases lt_or_ge r₂ r₁ with h | h
        · exact Or.inr fun q (hq : (q : ℝ) ≤ r₂) ↦ lt_of_le_of_lt hq h
        · exact Or.inl fun q (hq : (q : ℝ) < r₁) ↦ le_trans (le_of_lt hq) h
    · rcases hmem_elim hB with rfl | rfl | ⟨r₂, rfl⟩ | ⟨r₂, rfl⟩
      · exact Or.inr (Set.empty_subset _)
      · exact Or.inl (Set.subset_univ _)
      · rcases lt_or_ge r₁ r₂ with h | h
        · exact Or.inl fun q (hq : (q : ℝ) ≤ r₁) ↦ lt_of_le_of_lt hq h
        · exact Or.inr fun q (hq : (q : ℝ) < r₂) ↦ le_trans (le_of_lt hq) h
      · rcases le_total r₁ r₂ with h | h
        · exact Or.inl fun q (hq : (q : ℝ) ≤ r₁) ↦ le_trans hq h
        · exact Or.inr fun q (hq : (q : ℝ) ≤ r₂) ↦ le_trans hq h
  · by_cases hQ_emp : Q = ∅
    · exact Or.inl (Or.inl (Or.inl hQ_emp))
    · by_cases hQ_univ : Q = Set.univ
      · exact Or.inl (Or.inl (Or.inr hQ_univ))
      · have hQ_ne : Q.Nonempty := Set.nonempty_iff_ne_empty.mpr hQ_emp
        have hex0 : ∃ q₀, q₀ ∉ Q := by
          by_contra h; push Not at h; exact hQ_univ (Set.eq_univ_of_forall h)
        obtain ⟨q₀, hq₀⟩ := hex0
        have hdown : ∀ a ∈ Q, cutLt (a : ℝ) ⊆ Q := by
          intro a ha
          have hne : Q ≠ cutLt (a : ℝ) := fun heq ↦
            lt_irrefl (a : ℝ) (by change a ∈ cutLt (a : ℝ); rwa [← heq])
          have hcomp := hM hQ (hsub (Or.inl (Or.inr ⟨(a : ℝ), rfl⟩))) hne
          exact hcomp.resolve_left fun hsub' ↦ lt_irrefl (a : ℝ) (hsub' ha)
        let S : Set ℝ := Rat.cast '' Q
        have hS_ne : S.Nonempty := hQ_ne.image _
        have hS_bdd : BddAbove S := by
          refine ⟨(q₀ : ℝ), ?_⟩
          rintro _ ⟨a, ha, rfl⟩
          by_contra hlt; push Not at hlt
          exact hq₀ (hdown a ha hlt)
        let r : ℝ := sSup S
        have hlt_sub : cutLt r ⊆ Q := by
          intro a (ha : (a : ℝ) < r)
          obtain ⟨_, ⟨b, hb, rfl⟩, hab⟩ := exists_lt_of_lt_csSup hS_ne ha
          exact hdown b hb hab
        have hsub_le : Q ⊆ cutLe r := fun a ha ↦ le_csSup hS_bdd ⟨a, ha, rfl⟩
        by_cases hQ_lt : Q = cutLt r
        · exact Or.inl (Or.inr ⟨r, hQ_lt.symm⟩)
        · right
          refine ⟨r, Subset.antisymm (fun a (ha : (a : ℝ) ≤ r) ↦ ?_) hsub_le⟩
          rcases lt_or_eq_of_le ha with hlt | heq
          · exact hlt_sub hlt
          · obtain ⟨b, hbQ, hb_not⟩ :=
              Set.exists_of_ssubset (lt_of_le_of_ne hlt_sub (Ne.symm hQ_lt))
            have hbr : (b : ℝ) = r := le_antisymm (hsub_le hbQ) (not_lt.mp hb_not)
            exact (Rat.cast_injective (hbr.trans heq.symm)) ▸ hbQ

lemma mk_continuumRatChain : #continuumRatChain = Cardinal.continuum := by
  let cutLt : ℝ → Set ℚ := fun r ↦ {q : ℚ | (q : ℝ) < r}
  have hinj : Function.Injective cutLt := by
    intro r₁ r₂ h
    rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
    · obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn hlt
      exact (lt_asymm hq₁ (by change q ∈ cutLt r₁; rw [h]; exact hq₂)).elim
    · rfl
    · obtain ⟨q, hq₂, hq₁⟩ := exists_rat_btwn hgt
      exact (lt_asymm hq₂ (by change q ∈ cutLt r₂; rw [← h]; exact hq₁)).elim
  refine le_antisymm ?_ ?_
  · calc #continuumRatChain ≤ #(Set ℚ) := Cardinal.mk_set_le _
      _ = (2 : Cardinal) ^ #ℚ := Cardinal.mk_set
      _ = (2 : Cardinal) ^ Cardinal.aleph0 := by simp
      _ = Cardinal.continuum := Cardinal.two_power_aleph0.symm
  · calc Cardinal.continuum = #ℝ := Cardinal.mk_real.symm
      _ = #(Set.range cutLt) := (Cardinal.mk_range_eq cutLt hinj).symm
      _ ≤ #continuumRatChain := Cardinal.mk_le_mk_of_subset
        (Set.subset_union_right.trans Set.subset_union_left)

/-- Order isomorphism `Set α ≃o Set β` induced by an equivalence `e : α ≃ β`. -/
def equivSetOrderIso {α β : Type*} (e : α ≃ β) : Set α ≃o Set β where
  toFun S := e '' S
  invFun T := e.symm '' T
  left_inv S := by ext x; simp
  right_inv T := by ext y; simp
  map_rel_iff' {S₁ S₂} := by
    refine ⟨fun h x hx ↦ ?_, fun h ↦ Set.image_mono h⟩
    rcases h ⟨x, hx, rfl⟩ with ⟨y, hy, hyx⟩
    exact e.injective hyx ▸ hy

/-- Transport `continuumRatChain` along `Denumerable.eqv ℚ : ℚ ≃ ℕ` to obtain a maximal chain in
`Set ℕ` of cardinality `continuum`. -/
def continuumSetChain : Set (Set ℕ) :=
  (equivSetOrderIso (Denumerable.eqv ℚ)) '' continuumRatChain

lemma isMaxChain_continuumSetChain : IsMaxChain (· ⊆ ·) continuumSetChain :=
  isMaxChain_continuumRatChain.image (equivSetOrderIso (Denumerable.eqv ℚ))

lemma mk_continuumSetChain : #continuumSetChain = Cardinal.continuum := by
  rw [continuumSetChain, Cardinal.mk_image_eq (equivSetOrderIso (Denumerable.eqv ℚ)).injective,
    mk_continuumRatChain]

/-- **Lemma `\label{Le:Densub}`** (`lattice.tex`, lines 611–627): for any prime $p$, the product
group $(\mathbb{Z}/p\mathbb{Z})^\omega$ admits two subgroups $H_0 < H_1$ and two non-refinable
chains of dense subgroups between $H_0$ and $H_1$, one of cardinality $\aleph_0$ and the other of
cardinality $\mathfrak{c} = 2^{\aleph_0}$. -/
theorem exists_nonRefinableChains_dense_addSubgroup_nat_zmod (p : ℕ) [Fact p.Prime] :
    ∃ (H₀ H₁ : AddSubgroup (ℕ → ZMod p)) (C_omega C_cont : Set (AddSubgroup (ℕ → ZMod p))),
      H₀ < H₁ ∧
      Order.IsNonRefinableChainBetween H₀ H₁ C_omega ∧
      Order.IsNonRefinableChainBetween H₀ H₁ C_cont ∧
      (∀ P ∈ C_omega ∪ C_cont, Dense (P : Set (ℕ → ZMod p))) ∧
      #C_omega = Cardinal.aleph0 ∧
      #C_cont = Cardinal.continuum := by
  let H₀ := blockSubgroupEmb p ∅
  let H₁ := blockSubgroupEmb p Set.univ
  let C_omega := blockSubgroupEmb p '' aleph0SetChain
  let C_cont := blockSubgroupEmb p '' continuumSetChain
  have hlt : H₀ < H₁ :=
    (blockSubgroupEmb p).lt_iff_lt.mpr (Set.ssubset_iff_subset_ne.mpr ⟨Set.empty_subset _,
      fun h ↦ Set.not_nonempty_empty (h ▸ (Set.univ_nonempty : (Set.univ : Set ℕ).Nonempty))⟩)
  have hnr_omega := isNonRefinableChainBetween_image_blockSubgroupEmb p isMaxChain_aleph0SetChain
  have hnr_cont := isNonRefinableChainBetween_image_blockSubgroupEmb p isMaxChain_continuumSetChain
  refine ⟨H₀, H₁, C_omega, C_cont, hlt, hnr_omega, hnr_cont, ?_, ?_, ?_⟩
  · intro P hP
    have hH₀_le : blockSubgroupEmb p ∅ ≤ P := by
      rcases hP with hP | hP
      · exact (hnr_omega.2.2.1 hP).1
      · exact (hnr_cont.2.2.1 hP).1
    rw [blockSubgroupEmb_apply_empty] at hH₀_le
    exact (dense_finSuppSubgroup p).mono hH₀_le
  · rw [Cardinal.mk_image_eq (blockSubgroupEmb p).injective, mk_aleph0SetChain]
  · rw [Cardinal.mk_image_eq (blockSubgroupEmb p).injective, mk_continuumSetChain]

end DenseSubgroupChains


/-! ### Non-Refinable Chains of Hausdorff Precompact Topologies on Direct Sums -/

section DirectSumCorollary

/-- Canonical injective homomorphism `ZMod p →+ AddCircle (1 : ℝ)` sending `a` to `a.val / p`. -/
def zmodToUnitAddCircle (p : ℕ) [Fact p.Prime] : ZMod p →+ AddCircle (1 : ℝ) :=
  let u : AddCircle (1 : ℝ) := ((1 / (p : ℝ) : ℝ) : AddCircle (1 : ℝ))
  have hpu : (p : ℤ) • u = 0 := by
    have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    rw [natCast_zsmul, ← AddCircle.coe_nsmul, nsmul_eq_mul, mul_one_div_cancel hp_ne,
      AddCircle.coe_period]
  ZMod.lift p ⟨zmultiplesHom (AddCircle (1 : ℝ)) u, hpu⟩

lemma zmodToUnitAddCircle_apply (p : ℕ) [Fact p.Prime] (a : ZMod p) :
    zmodToUnitAddCircle p a = (((a.val : ℕ) : ℝ) / (p : ℝ) : AddCircle (1 : ℝ)) := by
  have ha : ((a.val : ℤ) : ZMod p) = a := by rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [← ha, zmodToUnitAddCircle, ZMod.lift_coe]
  dsimp only [zmultiplesHom_apply]
  rw [natCast_zsmul, ← AddCircle.coe_nsmul, nsmul_eq_mul, mul_one_div, ha]

lemma zmodToUnitAddCircle_injective (p : ℕ) [Fact p.Prime] :
    Function.Injective (zmodToUnitAddCircle p) := by
  refine (injective_iff_map_eq_zero (zmodToUnitAddCircle p)).mpr fun a ha ↦ ?_
  rw [zmodToUnitAddCircle_apply, AddCircle.coe_eq_zero_iff] at ha
  rcases ha with ⟨k, hk⟩; simp only [zsmul_eq_mul, mul_one] at hk
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hlt : ((a.val : ℕ) : ℝ) < (p : ℝ) := Nat.cast_lt.mpr a.val_lt
  have hnonneg : (0 : ℝ) ≤ ((a.val : ℕ) : ℝ) / (p : ℝ) := div_nonneg (Nat.cast_nonneg _) hp_pos.le
  have hlt1 : ((a.val : ℕ) : ℝ) / (p : ℝ) < 1 := (div_lt_one hp_pos).mpr hlt
  have hk0 : (0 : ℤ) ≤ k := by exact_mod_cast hk.symm ▸ hnonneg
  have hk1 : k < (1 : ℤ) := by exact_mod_cast hk.symm ▸ hlt1
  have hk_eq : k = 0 := by omega
  subst hk_eq; simp only [Int.cast_zero] at hk
  have hval0 : ((a.val : ℕ) : ℝ) = 0 := (div_eq_zero_iff.mp hk.symm).resolve_right hp_pos.ne'
  exact (ZMod.val_eq_zero a).mp (Nat.cast_eq_zero.mp hval0)

lemma exists_zmodToUnitAddCircle_eq_of_nsmul_eq_zero (p : ℕ) [Fact p.Prime]
    {u : AddCircle (1 : ℝ)} (hu : p • u = 0) :
    ∃ a : ZMod p, zmodToUnitAddCircle p a = u := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective u
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul, AddCircle.coe_eq_zero_iff] at hu
  rcases hu with ⟨m, hm⟩; simp only [zsmul_eq_mul, mul_one] at hm
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hpz : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr hp_pos
  have hrem_nonneg : 0 ≤ m % (p : ℤ) := Int.emod_nonneg m hpz.ne'
  have hrem_lt : m % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos m hpz
  let rem : ℕ := (m % (p : ℤ)).toNat
  have hrem_cast : (rem : ℤ) = m % (p : ℤ) := Int.toNat_of_nonneg hrem_nonneg
  have hrem_lt_p : rem < p := by omega
  refine ⟨(rem : ZMod p), ?_⟩
  rw [zmodToUnitAddCircle_apply, ZMod.val_natCast, Nat.mod_eq_of_lt hrem_lt_p]
  have hdiv : (m : ℝ) = (p : ℝ) * ((m / (p : ℤ) : ℤ) : ℝ) + (rem : ℝ) := by
    have hInt : m = (p : ℤ) * (m / (p : ℤ)) + (rem : ℤ) := by rw [hrem_cast, Int.mul_ediv_add_emod]
    exact_mod_cast hInt
  have hpr : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hr : r = (rem : ℝ) / (p : ℝ) + (m / (p : ℤ)) • (1 : ℝ) := by
    have hmul : (p : ℝ) * r = (p : ℝ) * ((rem : ℝ) / (p : ℝ) + (m / (p : ℤ)) • (1 : ℝ)) := by
      rw [← hm, hdiv, zsmul_eq_mul, mul_one, mul_add, mul_div_cancel₀ _ hpr, add_comm]
    exact mul_left_cancel₀ hpr hmul
  rw [hr, AddCircle.coe_add, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]

/-- Coordinate evaluation homomorphism from `DirectSum ℕ (fun _ : ℕ ↦ ZMod p)` to
`AddCircle (1 : ℝ)` associated to `f : ℕ → ZMod p`. -/
def directSumZModEvalHom (p : ℕ) [Fact p.Prime] (f : ℕ → ZMod p) :
    DirectSum ℕ (fun _ : ℕ ↦ ZMod p) →+ AddCircle (1 : ℝ) :=
  DirectSum.toAddMonoid fun n : ℕ ↦
    { toFun := fun a ↦ zmodToUnitAddCircle p (a * f n)
      map_zero' := by simp
      map_add' := fun a b ↦ by simp [add_mul] }

lemma directSumZModEvalHom_of (p : ℕ) [Fact p.Prime] (f : ℕ → ZMod p)
    (n : ℕ) (a : ZMod p) :
    directSumZModEvalHom p f (DirectSum.of (fun _ : ℕ ↦ ZMod p) n a) =
      zmodToUnitAddCircle p (a * f n) := by
  simp [directSumZModEvalHom]

/-- View `f : ℕ → ZMod p` as a character in `PontryaginDual (DirectSum ℕ (fun _ : ℕ ↦ ZMod p))`.
-/
def seqToPontryaginDualDirectSumZMod (p : ℕ) [Fact p.Prime] (f : ℕ → ZMod p) :
    PontryaginDual (DirectSum ℕ (fun _ : ℕ ↦ ZMod p)) :=
  let _ : TopologicalSpace (DirectSum ℕ (fun _ : ℕ ↦ ZMod p)) := ⊥
  have _ : DiscreteTopology (DirectSum ℕ (fun _ : ℕ ↦ ZMod p)) := ⟨rfl⟩
  ⟨PointwiseContinuousMap.ofContinuousMap
      ⟨directSumZModEvalHom p f, continuous_of_discreteTopology⟩,
    ⟨map_zero (directSumZModEvalHom p f), map_add (directSumZModEvalHom p f)⟩⟩

/-- Topological additive group isomorphism
`PontryaginDual (DirectSum ℕ (fun _ : ℕ ↦ ZMod p)) ≃ₜ+ (ℕ → ZMod p)` for a prime `p`. -/
def pontryaginDualDirectSumZModEquiv (p : ℕ) [Fact p.Prime] :
    PontryaginDual (DirectSum ℕ (fun _ : ℕ ↦ ZMod p)) ≃ₜ+ (ℕ → ZMod p) := by
  let H := DirectSum ℕ (fun _ : ℕ ↦ ZMod p)
  have hspec : ∀ (χ : PontryaginDual H) (n : ℕ),
      ∃ a : ZMod p, zmodToUnitAddCircle p a = χ.1 (DirectSum.of (fun _ : ℕ ↦ ZMod p) n 1) := by
    intro χ n
    refine exists_zmodToUnitAddCircle_eq_of_nsmul_eq_zero p ?_
    let χHom : H →+ AddCircle (1 : ℝ) :=
      { toFun := fun y ↦ χ.1 y, map_zero' := χ.2.1, map_add' := χ.2.2 }
    change p • χHom (DirectSum.of (fun _ : ℕ ↦ ZMod p) n 1) = 0
    rw [← map_nsmul, ← map_nsmul]
    have hp1 : p • (1 : ZMod p) = 0 := by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    rw [hp1, map_zero, map_zero]
  let toFun : PontryaginDual H → (ℕ → ZMod p) := fun χ n ↦ (hspec χ n).choose
  let eAlg : PontryaginDual H ≃+ (ℕ → ZMod p) :=
    { toFun := toFun
      invFun := seqToPontryaginDualDirectSumZMod p
      left_inv := fun χ ↦ by
        let _ : TopologicalSpace (DirectSum ℕ (fun _ : ℕ ↦ ZMod p)) := ⊥
        refine Subtype.ext (PointwiseContinuousMap.ext fun x ↦ ?_)
        let g₂ : DirectSum ℕ (fun _ : ℕ ↦ ZMod p) →+ AddCircle (1 : ℝ) :=
          { toFun := fun y ↦ χ.1 y, map_zero' := χ.2.1, map_add' := χ.2.2 }
        change directSumZModEvalHom p (toFun χ) x = g₂ x
        congr 1
        refine DirectSum.addHom_ext fun n a ↦ ?_
        have ha : a = (a.val : ℕ) • (1 : ZMod p) := by
          rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
        rw [directSumZModEvalHom_of, ha, nsmul_eq_mul, mul_assoc, one_mul,
          ← nsmul_eq_mul, ← nsmul_eq_mul, map_nsmul, (hspec χ n).choose_spec,
          map_nsmul, map_nsmul]
        rfl
      right_inv := fun f ↦ by
        funext n; apply zmodToUnitAddCircle_injective p
        rw [(hspec (seqToPontryaginDualDirectSumZMod p f) n).choose_spec]
        change directSumZModEvalHom p f (DirectSum.of (fun _ : ℕ ↦ ZMod p) n 1) =
          zmodToUnitAddCircle p (f n)
        rw [directSumZModEvalHom_of, one_mul]
      map_add' := fun χ₁ χ₂ ↦ by
        funext n; apply zmodToUnitAddCircle_injective p
        rw [(hspec (χ₁ + χ₂) n).choose_spec]
        have hadd_pt : (χ₁ + χ₂).1 (DirectSum.of (fun _ : ℕ ↦ ZMod p) n 1) =
            χ₁.1 (DirectSum.of (fun _ : ℕ ↦ ZMod p) n 1) +
              χ₂.1 (DirectSum.of (fun _ : ℕ ↦ ZMod p) n 1) := rfl
        rw [hadd_pt, ← (hspec χ₁ n).choose_spec, ← (hspec χ₂ n).choose_spec, ← map_add]
        rfl }
  have hinv_cont : Continuous eAlg.symm := by
    dsimp [eAlg, seqToPontryaginDualDirectSumZMod]
    refine (@PointwiseContinuousMap.continuous_iff_forall_eval
      (DirectSum ℕ (fun _ : ℕ ↦ ZMod p)) (AddCircle (1 : ℝ)) (ℕ → ZMod p) ⊥ _ _ _ |>.mpr
      fun x ↦ ?_).subtype_mk _
    induction x using DirectSum.induction_on with
    | zero =>
      simp only [PointwiseContinuousMap.ofContinuousMap_apply, ContinuousMap.coe_mk, map_zero]
      exact continuous_const
    | of n a =>
      simp only [PointwiseContinuousMap.ofContinuousMap_apply, ContinuousMap.coe_mk,
        directSumZModEvalHom_of]
      have hmul_cont : Continuous (fun f : ℕ → ZMod p ↦ a * f n) :=
        continuous_const.mul (continuous_apply n)
      exact continuous_of_discreteTopology.comp hmul_cont
    | add x y ihx ihy =>
      simp only [PointwiseContinuousMap.ofContinuousMap_apply, ContinuousMap.coe_mk, map_add]
      exact ihx.add ihy
  let hHomeo : (ℕ → ZMod p) ≃ₜ PontryaginDual H :=
    hinv_cont.homeoOfEquivCompactToT2 (f := eAlg.symm.toEquiv)
  exact
    { toAddEquiv := eAlg
      continuous_toFun := hHomeo.symm.continuous
      continuous_invFun := hinv_cont }

private def addEquivMapAddSubgroupOrderIso {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) : AddSubgroup A ≃o AddSubgroup B where
  toFun S := S.map e.toAddMonoidHom
  invFun T := T.map e.symm.toAddMonoidHom
  left_inv S := by
    ext x; simp only [AddSubgroup.mem_map, AddEquiv.coe_toAddMonoidHom]
    refine ⟨?_, fun hx ↦ ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩⟩
    rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩; rwa [e.symm_apply_apply]
  right_inv T := by
    ext y; simp only [AddSubgroup.mem_map, AddEquiv.coe_toAddMonoidHom]
    refine ⟨?_, fun hy ↦ ⟨e.symm y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩⟩
    rintro ⟨x, ⟨z, hz, rfl⟩, rfl⟩; rwa [e.apply_symm_apply]
  map_rel_iff' {S₁ S₂} := by
    refine ⟨fun h x hx ↦ ?_, fun h ↦ AddSubgroup.map_mono h⟩
    rcases h ⟨x, hx, rfl⟩ with ⟨y, hy, hyx⟩
    exact e.injective hyx ▸ hy

private lemma isNonRefinableChainBetween_coe_precompact {G : Type*} [AddGroup G]
    {τ₀ τ₁ : PrecompactAddGroupTopologyLattice G}
    {C : Set (PrecompactAddGroupTopologyLattice G)}
    (hC : Order.IsNonRefinableChainBetween τ₀ τ₁ C) :
    Order.IsNonRefinableChainBetween τ₀.1 τ₁.1 (Subtype.val '' C) := by
  refine ⟨⟨τ₀, hC.1, rfl⟩, ⟨τ₁, hC.2.1, rfl⟩, (fun _ ⟨_, hτ, hx⟩ ↦ hx ▸ hC.2.2.1 hτ), ?_⟩
  rw [Order.isNonRefinableChain_iff_insert]
  refine ⟨hC.isChain.image_of_map_rel _ _ Subtype.val fun _ _ h ↦ h,
    fun σ ⟨_, ⟨α, hαC, rfl⟩, hασ⟩ ⟨_, ⟨β, hβC, rfl⟩, hσβ⟩ hins ↦ ?_⟩
  let σ' : PrecompactAddGroupTopologyLattice G := ⟨σ, β.2.of_le hσβ⟩
  have hσ'_mem : σ' ∈ C := by
    refine ((Order.isNonRefinableChain_iff_insert).mp hC.2.2.2).2 σ' ⟨α, hαC, hασ⟩ ⟨β, hβC, hσβ⟩ ?_
    intro x hx y hy hxy
    rcases hx with rfl | hxC <;> rcases hy with rfl | hyC
    · exact (hxy rfl).elim
    · exact hins (Set.mem_insert σ _) (Set.mem_insert_of_mem σ ⟨y, hyC, rfl⟩)
        (fun h ↦ hxy (Subtype.ext h))
    · exact hins (Set.mem_insert_of_mem σ ⟨x, hxC, rfl⟩) (Set.mem_insert σ _)
        (fun h ↦ hxy (Subtype.ext h))
    · exact hC.isChain hxC hyC hxy
  exact ⟨σ', hσ'_mem, rfl⟩

private lemma isNonRefinableChainBetween_orderIso_image {α β : Type*} [PartialOrder α]
    [PartialOrder β] (e : α ≃o β) {a b : α} (hab : a ≤ b) {C : Set α}
    (hC : Order.IsNonRefinableChainBetween a b C) :
    Order.IsNonRefinableChainBetween (e a) (e b) (e '' C) := by
  rw [Order.isNonRefinableChainBetween_iff_isMaxChain_preimage hab] at hC
  rw [Order.isNonRefinableChainBetween_iff_isMaxChain_preimage (e.monotone hab)]
  refine ⟨by rintro _ ⟨x, hx, rfl⟩; exact ⟨e.monotone (hC.1 hx).1, e.monotone (hC.1 hx).2⟩, ?_⟩
  let eIcc : Set.Icc a b ≃o Set.Icc (e a) (e b) :=
    { toFun := fun x ↦ ⟨e x.1, e.monotone x.2.1, e.monotone x.2.2⟩
      invFun := fun y ↦ ⟨e.symm y.1,
        by simpa using e.symm.monotone y.2.1, by simpa using e.symm.monotone y.2.2⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
      map_rel_iff' := e.map_rel_iff }
  have hpre_eq : ((Subtype.val : Set.Icc (e a) (e b) → β) ⁻¹' (e '' C)) =
      eIcc '' ((Subtype.val : Set.Icc a b → α) ⁻¹' C) := by
    ext x; simp only [Set.mem_preimage, Set.mem_image, Subtype.exists]
    refine ⟨?_, ?_⟩
    · rintro ⟨p, hpC, hpx⟩; exact ⟨p, hC.1 hpC, hpC, Subtype.ext hpx⟩
    · rintro ⟨p, _, hpC, hpx⟩; exact ⟨p, hpC, congrArg Subtype.val hpx⟩
  rw [hpre_eq]
  exact hC.2.image eIcc

/-- **Corollary** (`lattice.tex`, lines 649–651): for any prime $p$ and
$H = \bigoplus_\omega \mathbb{Z}(p)$, the lattice $\mathcal{L}_H$ of additive group topologies on
$H$ contains two non-refinable chains of Hausdorff precompact group topologies sharing the same
endpoints, one of cardinality $\aleph_0$ and the other of cardinality $\mathfrak{c} = 2^{\aleph_0}$.
-/
theorem exists_nonRefinableChains_hausdorff_precompact_directSum_zmod (p : ℕ) [Fact p.Prime] :
    ∃ (τ₀ τ₁ : AddGroupTopologyLattice (DirectSum ℕ (fun _ : ℕ ↦ ZMod p)))
      (C_omega C_cont : Set (AddGroupTopologyLattice (DirectSum ℕ (fun _ : ℕ ↦ ZMod p)))),
      τ₀ < τ₁ ∧
      Order.IsNonRefinableChainBetween τ₀ τ₁ C_omega ∧
      Order.IsNonRefinableChainBetween τ₀ τ₁ C_cont ∧
      (∀ τ ∈ C_omega ∪ C_cont, τ.IsHausdorff ∧ τ.IsPrecompact) ∧
      #C_omega = Cardinal.aleph0 ∧
      #C_cont = Cardinal.continuum := by
  let H := DirectSum ℕ (fun _ : ℕ ↦ ZMod p)
  obtain ⟨K₀, K₁, D_omega, D_cont, hK_lt, hnr_omega, hnr_cont, hdense, hcard_omega, hcard_cont⟩ :=
    exists_nonRefinableChains_dense_addSubgroup_nat_zmod p
  let eDual := pontryaginDualDirectSumZModEquiv p
  let Ψ : AddSubgroup (ℕ → ZMod p) ≃o PrecompactAddGroupTopologyLattice H :=
    (addEquivMapAddSubgroupOrderIso eDual.symm.toAddEquiv).trans (comfortRossSubgroupOrderIso H)
  refine ⟨(Ψ K₀).1, (Ψ K₁).1, Subtype.val '' (Ψ '' D_omega), Subtype.val '' (Ψ '' D_cont),
    Ψ.lt_iff_lt.mpr hK_lt,
    isNonRefinableChainBetween_coe_precompact
      (isNonRefinableChainBetween_orderIso_image Ψ hK_lt.le hnr_omega),
    isNonRefinableChainBetween_coe_precompact
      (isNonRefinableChainBetween_orderIso_image Ψ hK_lt.le hnr_cont), ?_, ?_, ?_⟩
  · intro τ hτ
    have hhex : ∃ P ∈ D_omega ∪ D_cont, (Ψ P).1 = τ := by
      rcases hτ with ⟨_, ⟨P, hP, rfl⟩, rfl⟩ | ⟨_, ⟨P, hP, rfl⟩, rfl⟩
      · exact ⟨P, Or.inl hP, rfl⟩
      · exact ⟨P, Or.inr hP, rfl⟩
    rcases hhex with ⟨P, hP, rfl⟩
    refine ⟨?_, (Ψ P).2⟩
    change ((comfortRossSubgroupOrderIso H)
      ((addEquivMapAddSubgroupOrderIso eDual.symm.toAddEquiv) P)).1.IsHausdorff
    rw [← dense_iff_isHausdorff_comfortRossSubgroupOrderIso]
    have hmap_dense : Dense (eDual.symm '' (P : Set (ℕ → ZMod p))) :=
      eDual.symm.surjective.denseRange.dense_image eDual.symm.continuous (hdense P hP)
    change Dense ((P.map eDual.symm.toAddEquiv.toAddMonoidHom :
      AddSubgroup (PontryaginDual H)) : Set (PontryaginDual H))
    rw [AddSubgroup.coe_map]
    exact hmap_dense
  · rw [Cardinal.mk_image_eq Subtype.val_injective,
      Cardinal.mk_image_eq Ψ.injective, hcard_omega]
  · rw [Cardinal.mk_image_eq Subtype.val_injective,
      Cardinal.mk_image_eq Ψ.injective, hcard_cont]

end DirectSumCorollary

end Papers.arxiv_2310_08269

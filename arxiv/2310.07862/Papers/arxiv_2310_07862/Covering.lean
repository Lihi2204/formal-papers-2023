module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Chen, Zihan Tan, "An
   $\tilde\Omega\big(\sqrt{\log |T|}\big)$ Lower Bound for Steiner Point Removal",
   arXiv:2310.07862, https://arxiv.org/abs/2310.07862. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_07862.DirPaths

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.ENat.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Path Covering Number, Observation 5, and the Covering Lemma (`arXiv:2310.07862`, Section 3)

This module formalizes the covering number `covDirPath` of paths by short image paths `𝒬`,
**Observation 5**, and **Lemma 2** from Section 3 of
Yu Chen and Zihan Tan, *"An $\tilde\Omega\big(\sqrt{\log |T|}\big)$ Lower Bound for Steiner Point
Removal"* (`arXiv:2310.07862`, `main.tex`, lines 362–434).

## Main definitions and results

* `SimplePathObj`: bundled simple path in `G'`.
* `CoversDirPath`, `covDirPath`: edge-covering predicate and minimum cover size in `ℕ∞`.
* `isInterval_inter_dirPath`: when `M + |Q| < girth(G')`, `Q ∩ P` is a contiguous subpath of `P`.
* `blockSubpath`, `obs_cov`: **Observation 5**,
  `∑ j : Fin (M / S), (cov(P_j) - 1) ≤ cov(P)`.
* `lem_cover`: **Lemma 2**, existence of a length-`M` path `P` in `G'` with
  `9 * (M / S - 1) ≤ 10 * cov(P)` (giving `cov(P) = Ω(M / log log k)`).
-/

public section

namespace Papers.arxiv_2310_07862

open SimpleGraph

section CoveringDefs

variable {V' : Type*}

/-- A bundled simple path in `G'` with unspecified endpoints, used to collect elements of `𝒬`. -/
structure SimplePathObj (G' : SimpleGraph V') where
  /-- Starting vertex of the path. -/
  src : V'
  /-- Ending vertex of the path. -/
  dst : V'
  /-- The underlying walk from `src` to `dst`. -/
  walk : G'.Walk src dst
  /-- Simplicity witness. -/
  isPath : walk.IsPath

variable {G' : SimpleGraph V'}

/-- A finite collection `𝒬'` of simple paths in `G'` covers a directed path `P : DirPath G' L`
iff every edge of `P` belongs to at least one path `Q ∈ 𝒬'`. -/
def CoversDirPath {L : ℕ} (𝒬' : Finset (SimplePathObj G')) (P : DirPath G' L) : Prop :=
  ∀ i : Fin L, ∃ Q ∈ 𝒬', P.edge i ∈ Q.walk.edges

/-- Characterization of `CoversDirPath`. -/
theorem coversDirPath_iff {L : ℕ} {𝒬' : Finset (SimplePathObj G')} {P : DirPath G' L} :
    CoversDirPath 𝒬' P ↔ ∀ i : Fin L, ∃ Q ∈ 𝒬', P.edge i ∈ Q.walk.edges :=
  Iff.rfl

/-- The covering number `cov(P) ∈ ℕ∞`: minimum cardinality of a subcollection `𝒬' ⊆ 𝒬`
covering `P` (`⊤` if no subcollection of `𝒬` covers `P`). -/
noncomputable def covDirPath {L : ℕ} (𝒬 : Finset (SimplePathObj G'))
    (P : DirPath G' L) : ℕ∞ :=
  ⨅ (𝒬' : Finset (SimplePathObj G')) (_ : 𝒬' ⊆ 𝒬) (_ : CoversDirPath 𝒬' P),
    (𝒬'.card : ℕ∞)

/-- Any covering subcollection `𝒬' ⊆ 𝒬` upper-bounds `covDirPath 𝒬 P`. -/
theorem covDirPath_le {L : ℕ} {𝒬 𝒬' : Finset (SimplePathObj G')} {P : DirPath G' L}
    (hsub : 𝒬' ⊆ 𝒬) (hcov : CoversDirPath 𝒬' P) :
    covDirPath 𝒬 P ≤ (𝒬'.card : ℕ∞) :=
  iInf_le_of_le 𝒬' (iInf_le_of_le hsub (iInf_le _ hcov))

/-- Lower bound characterization of `covDirPath`. -/
theorem le_covDirPath_iff {L : ℕ} {𝒬 : Finset (SimplePathObj G')} {P : DirPath G' L}
    {n : ℕ∞} :
    n ≤ covDirPath 𝒬 P ↔
      ∀ 𝒬' : Finset (SimplePathObj G'),
        𝒬' ⊆ 𝒬 → CoversDirPath 𝒬' P → n ≤ (𝒬'.card : ℕ∞) := by
  simp [covDirPath]

/-- Any path of length `L ≥ 1` has covering number at least `1`. -/
theorem one_le_covDirPath {L : ℕ} (hL : 1 ≤ L) (𝒬 : Finset (SimplePathObj G'))
    (P : DirPath G' L) : (1 : ℕ∞) ≤ covDirPath 𝒬 P := by
  rw [le_covDirPath_iff]
  intro 𝒬' _ hcov
  obtain ⟨Q, hQ, _⟩ := hcov ⟨0, by omega⟩
  have hpos : 1 ≤ 𝒬'.card := Finset.one_le_card.mpr ⟨Q, hQ⟩
  exact Nat.cast_le.mpr hpos

/-- A path of length `L ≥ 1` has `cov(P) ≥ 2` iff no single `Q ∈ 𝒬` covers all its edges. -/
theorem two_le_covDirPath_of_not_single {L : ℕ} (hL : 1 ≤ L) (𝒬 : Finset (SimplePathObj G'))
    (P : DirPath G' L) (hno : ∀ Q ∈ 𝒬, ¬ ∀ i : Fin L, P.edge i ∈ Q.walk.edges) :
    (2 : ℕ∞) ≤ covDirPath 𝒬 P := by
  rw [le_covDirPath_iff]
  intro 𝒬' hsub hcov
  by_contra hlt
  have hcard : 𝒬'.card ≤ 1 := by
    have : (𝒬'.card : ℕ∞) < 2 := lt_of_not_ge hlt
    have hnat : 𝒬'.card < 2 := Nat.cast_lt.mp this
    omega
  obtain ⟨Q₀, hQ₀, _⟩ := hcov ⟨0, by omega⟩
  have hcard_eq : 𝒬'.card = 1 := by
    have hpos : 1 ≤ 𝒬'.card := Finset.one_le_card.mpr ⟨Q₀, hQ₀⟩
    omega
  obtain ⟨Q, hQeq⟩ := Finset.card_eq_one.mp hcard_eq
  subst hQeq
  have hQmem : Q ∈ 𝒬 := hsub (Finset.mem_singleton_self Q)
  apply hno Q hQmem
  intro i
  obtain ⟨Q', hQ', hi⟩ := hcov i
  rw [Finset.mem_singleton] at hQ'
  rwa [← hQ']

end CoveringDefs

section IntervalAndObsCov

variable {V' : Type*} {G' : SimpleGraph V'}

/-- Contiguous intersection lemma (`main.tex:398-399`): if `P : DirPath G' M` and a simple path
`Q : SimplePathObj G'` satisfy `M + Q.walk.length < G'.egirth`, then the indices of edges of `P`
belonging to `Q` form a contiguous interval in `Fin M`. -/
theorem isInterval_inter_dirPath {M : ℕ} (P : DirPath G' M) (Q : SimplePathObj G')
    (hgir : ((M + Q.walk.length : ℕ) : ℕ∞) < G'.egirth)
    {i j k : Fin M} (hij : i ≤ j) (hjk : j ≤ k)
    (hi : P.edge i ∈ Q.walk.edges) (hk : P.edge k ∈ Q.walk.edges) :
    P.edge j ∈ Q.walk.edges := by
  by_cases hik : i = k
  · have hjeq : j = i := le_antisymm (hik ▸ hjk) hij
    rwa [hjeq]
  have hik_lt : i.val < k.val := lt_of_le_of_ne (le_trans hij hjk) (Fin.val_ne_of_ne hik)
  have hx_sup : P.verts i.castSucc ∈ Q.walk.support :=
    P.castSucc_mem_support_of_edge_mem Q.walk hi
  have hy_sup : P.verts k.succ ∈ Q.walk.support :=
    P.succ_mem_support_of_edge_mem Q.walk hk
  obtain ⟨a, ha_lt, ha_eq⟩ := List.mem_iff_getElem.mp hx_sup
  obtain ⟨b, hb_lt, hb_eq⟩ := List.mem_iff_getElem.mp hy_sup
  have ha : a ≤ Q.walk.length := by rw [Walk.length_support] at ha_lt; omega
  have hb : b ≤ Q.walk.length := by rw [Walk.length_support] at hb_lt; omega
  rw [Walk.support_getElem_eq_getVert] at ha_eq hb_eq
  let Lseg : ℕ := k.val + 1 - i.val
  let psub : DirPath G' Lseg := P.subpath i.val Lseg (by omega)
  have hp_gir : (Lseg : ℕ∞) < G'.egirth :=
    lt_of_le_of_lt (Nat.cast_le.mpr (by omega)) hgir
  have hp_path : psub.toWalk.IsPath := psub.isPath_toWalk_of_lt_egirth hp_gir
  have hpsub0 : psub.verts 0 = P.verts i.castSucc := by
    simp only [psub, DirPath.verts_subpath, Fin.val_zero, Nat.add_zero]
    congr 1
  have hpsub1 : psub.verts (Fin.last Lseg) = P.verts k.succ := by
    simp only [psub, DirPath.verts_subpath, Fin.val_last, Fin.succ]
    congr 1; ext; dsimp only [Lseg]; omega
  let p_seg : G'.Walk (P.verts i.castSucc) (P.verts k.succ) :=
    psub.toWalk.copy hpsub0 hpsub1
  have hp_seg_path : p_seg.IsPath :=
    Walk.IsPath.mk' (by simpa [p_seg] using hp_path.support_nodup)
  have hp_seg_len : p_seg.length ≤ M := by
    simp only [p_seg, Walk.length_copy, DirPath.length_toWalk]; omega
  -- Build a simple path `q_seg` along `Q.walk` from `P.verts i.castSucc` to `P.verts k.succ`.
  have hq_exists : ∃ q_seg : G'.Walk (P.verts i.castSucc) (P.verts k.succ),
      q_seg.IsPath ∧ q_seg.length ≤ Q.walk.length ∧
      ∀ e ∈ q_seg.edges, e ∈ Q.walk.edges := by
    by_cases hab : a ≤ b
    · let qd : DirPath G' (b - a) := subpathOfWalk Q.walk Q.isPath a (b - a) (by omega)
      have hq_gir : ((b - a : ℕ) : ℕ∞) < G'.egirth :=
        lt_of_le_of_lt (Nat.cast_le.mpr (by omega)) hgir
      have hq0 : qd.verts 0 = P.verts i.castSucc := by
        simpa [qd] using ha_eq
      have hq1 : qd.verts (Fin.last (b - a)) = P.verts k.succ := by
        simpa [qd, show a + (b - a) = b by omega] using hb_eq
      refine ⟨qd.toWalk.copy hq0 hq1,
        Walk.IsPath.mk' (by simpa using (qd.isPath_toWalk_of_lt_egirth hq_gir).support_nodup),
        by simp [qd]; omega, ?_⟩
      intro e he
      rw [Walk.edges_copy, qd.mem_edges_toWalk_iff] at he
      obtain ⟨idx, rfl⟩ := he
      exact edge_subpathOfWalk_mem Q.walk Q.isPath a (b - a) (by omega) idx
    · let qd : DirPath G' (a - b) := subpathOfWalk Q.walk Q.isPath b (a - b) (by omega)
      have hq_gir : ((a - b : ℕ) : ℕ∞) < G'.egirth :=
        lt_of_le_of_lt (Nat.cast_le.mpr (by omega)) hgir
      have hq0 : qd.reverse.verts 0 = P.verts i.castSucc := by
        have hidx : b + (a - b) = a := by omega
        simpa [qd, Fin.rev, hidx] using ha_eq
      have hq1 : qd.reverse.verts (Fin.last (a - b)) = P.verts k.succ := by
        simpa [qd, Fin.rev] using hb_eq
      refine ⟨qd.reverse.toWalk.copy hq0 hq1,
        Walk.IsPath.mk'
          (by simpa using (qd.reverse.isPath_toWalk_of_lt_egirth hq_gir).support_nodup),
        by simp [qd]; omega, ?_⟩
      intro e he
      rw [Walk.edges_copy, qd.reverse.mem_edges_toWalk_iff] at he
      obtain ⟨idx, rfl⟩ := he
      rw [DirPath.edge_reverse]
      exact edge_subpathOfWalk_mem Q.walk Q.isPath b (a - b) (by omega) idx.rev
  obtain ⟨q_seg, hq_path, hq_len, hq_edges⟩ := hq_exists
  have heq : p_seg = q_seg := by
    by_contra hne
    obtain ⟨_, _, p', q', hp'sub, hq'sub, hcyc⟩ :=
      Walk.IsPath.exists_isCycle_of_ne hp_seg_path hq_path hne
    have hp'_len : p'.length ≤ p_seg.length := by
      have := hp'sub.edges_isInfix.sublist.length_le
      simpa [Walk.length_edges] using this
    have hq'_len : q'.length ≤ q_seg.length := by
      have := hq'sub.edges_isInfix.sublist.length_le
      simpa [Walk.length_edges] using this
    have hclen : (p'.append q'.reverse).length ≤ M + Q.walk.length := by
      rw [Walk.length_append, Walk.length_reverse]
      omega
    exact not_le_of_gt hgir (hcyc.egirth_le_length.trans (Nat.cast_le.mpr hclen))
  have hj_mem : P.edge j ∈ p_seg.edges := by
    rw [Walk.edges_copy, psub.mem_edges_toWalk_iff]
    refine ⟨⟨j.val - i.val, by dsimp only [Lseg]; omega⟩, ?_⟩
    simp only [psub, DirPath.edge_subpath]
    congr 1; ext; dsimp; omega
  rw [heq] at hj_mem
  exact hq_edges (P.edge j) hj_mem

/-- Starting edge index of block `j : Fin (M / S)` in the partition of a length-`M` path into
`⌊M / S⌋` subpaths of length at least `S`. -/
def blockStart (S : ℕ) (j : ℕ) : ℕ := j * S

/-- Length of block `j : Fin (M / S)`: `S` for `j + 1 < M / S` and `M - j * S ≥ S` for the final
block (`main.tex:391`). -/
def blockLen (M S : ℕ) (j : ℕ) : ℕ :=
  if j + 1 < M / S then S else M - j * S

/-- Each block `j < M / S` fits inside `[0, M]` and has length at least `S`. -/
theorem blockStart_add_blockLen_le {M S j : ℕ} (hS : 1 ≤ S) (hj : j < M / S) :
    blockStart S j + blockLen M S j ≤ M := by
  have hmul : (j + 1) * S ≤ (M / S) * S := Nat.mul_le_mul_right S hj
  have hdiv : (M / S) * S ≤ M := Nat.div_mul_le_self M S
  unfold blockStart blockLen
  split_ifs with hlt
  · nlinarith
  · have hjm : j * S ≤ M := by nlinarith
    omega

/-- Each block `j < M / S` has length at least `S`. -/
theorem le_blockLen {M S j : ℕ} (hS : 1 ≤ S) (hj : j < M / S) :
    S ≤ blockLen M S j := by
  have hmul : (j + 1) * S ≤ (M / S) * S := Nat.mul_le_mul_right S hj
  have hdiv : (M / S) * S ≤ M := Nat.div_mul_le_self M S
  unfold blockLen
  split_ifs with hlt
  · exact le_rfl
  · have : j * S + S ≤ M := by nlinarith
    omega

/-- The `j`-th block subpath `P_j` of `P : DirPath G' M` (`main.tex:391`). -/
def blockSubpath {M S : ℕ} (hS : 1 ≤ S) (P : DirPath G' M) (j : Fin (M / S)) :
    DirPath G' (blockLen M S j.val) :=
  P.subpath (blockStart S j.val) (blockLen M S j.val) (blockStart_add_blockLen_le hS j.isLt)

/-- **Observation 5 (`\label{obs: cov}`, `main.tex:393-402`)**:
partitioning `P : DirPath G' M` into `⌊M / S⌋` subpaths `P_1, ..., P_{⌊M/S⌋}` of length `≥ S`,
if every `Q ∈ 𝒬` satisfies `M + |Q| < girth(G')`, then
`∑ j : Fin (M / S), (cov(P_j) - 1) ≤ cov(P)`. -/
theorem obs_cov {M S : ℕ} (hS : 1 ≤ S) (hSM : S ≤ M)
    (P : DirPath G' M) (𝒬 : Finset (SimplePathObj G'))
    (hgir : ∀ Q ∈ 𝒬, ((M + Q.walk.length : ℕ) : ℕ∞) < G'.egirth) :
    ∑ j : Fin (M / S), (covDirPath 𝒬 (blockSubpath hS P j) - 1) ≤ covDirPath 𝒬 P := by
  classical
  have hm_pos : 1 ≤ M / S := Nat.div_pos hSM hS
  rw [le_covDirPath_iff]
  intro 𝒬' hsub hcov
  -- Edge indices covered by each `Q ∈ 𝒬'`.
  let I : SimplePathObj G' → Finset (Fin M) := fun Q ↦
    Finset.univ.filter fun i ↦ P.edge i ∈ Q.walk.edges
  -- Block `J j` of edge indices belonging to `blockSubpath hS P j`.
  let J : Fin (M / S) → Finset (Fin M) := fun j ↦
    Finset.univ.filter fun i ↦
      blockStart S j.val ≤ i.val ∧ i.val < blockStart S j.val + blockLen M S j.val
  have hJ_disj : Pairwise fun j₁ j₂ : Fin (M / S) ↦ Disjoint (J j₁) (J j₂) := by
    intro j₁ j₂ hne
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    simp only [J, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hlt_m : j₁.val + 1 < M / S := by omega
      have hlen1 : blockLen M S j₁.val = S := by simp [blockLen, hlt_m]
      rw [hlen1, blockStart] at hi₁
      rw [blockStart] at hi₂
      have : (j₁.val + 1) * S ≤ j₂.val * S := Nat.mul_le_mul_right S hlt
      nlinarith
    · have hlt_m : j₂.val + 1 < M / S := by omega
      have hlen2 : blockLen M S j₂.val = S := by simp [blockLen, hlt_m]
      rw [hlen2, blockStart] at hi₂
      rw [blockStart] at hi₁
      have : (j₂.val + 1) * S ≤ j₁.val * S := Nat.mul_le_mul_right S hgt
      nlinarith
  -- Paths in `𝒬'` whose rightmost intersection with `P` lies in block `j`.
  let A : Fin (M / S) → Finset (SimplePathObj G') := fun j ↦
    𝒬'.filter fun Q ↦ ∃ hne : (I Q).Nonempty, (I Q).max' hne ∈ J j
  have hA_disj : Pairwise fun j₁ j₂ : Fin (M / S) ↦ Disjoint (A j₁) (A j₂) := by
    intro j₁ j₂ hne
    rw [Finset.disjoint_left]
    intro Q hQ₁ hQ₂
    simp only [A, Finset.mem_filter] at hQ₁ hQ₂
    obtain ⟨hne₁, hm₁⟩ := hQ₁.2
    obtain ⟨_, hm₂⟩ := hQ₂.2
    exact Finset.disjoint_left.mp (hJ_disj hne) hm₁ hm₂
  have hA_sub : ∀ j : Fin (M / S), A j ⊆ 𝒬' := fun j ↦ Finset.filter_subset _ _
  -- For each block `j`, `cov(P_j) ≤ |A j| + 1`.
  have hblock_bound : ∀ j : Fin (M / S),
      covDirPath 𝒬 (blockSubpath hS P j) - 1 ≤ ((A j).card : ℕ∞) := by
    intro j
    let B : Finset (SimplePathObj G') :=
      𝒬'.filter fun Q ↦
        (I Q ∩ J j).Nonempty ∧ ∀ hne : (I Q).Nonempty, (I Q).max' hne ∉ J j
    have hcov_of : ∀ (𝒮 : Finset (SimplePathObj G')), 𝒮 ⊆ 𝒬' →
        (∀ i ∈ J j, ∃ Q ∈ 𝒮, i ∈ I Q) →
        covDirPath 𝒬 (blockSubpath hS P j) ≤ (𝒮.card : ℕ∞) := by
      intro 𝒮 h𝒮sub h𝒮cov
      refine covDirPath_le (h𝒮sub.trans hsub) ?_
      intro idx
      have hi_lt : blockStart S j.val + idx.val < M :=
        lt_of_lt_of_le (Nat.add_lt_add_left idx.isLt _) (blockStart_add_blockLen_le hS j.isLt)
      let i : Fin M := ⟨blockStart S j.val + idx.val, hi_lt⟩
      have hiJ : i ∈ J j := by
        simp only [J, Finset.mem_filter, Finset.mem_univ, true_and, i]
        exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left idx.isLt _⟩
      obtain ⟨Q, hQ, hiQ⟩ := h𝒮cov i hiJ
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hiQ
      exact ⟨Q, hQ, by simpa [blockSubpath, DirPath.edge_subpath, i] using hiQ⟩
    have hle_succ :
        covDirPath 𝒬 (blockSubpath hS P j) ≤ (((A j).card + 1 : ℕ) : ℕ∞) := by
      by_cases hB : B.Nonempty
      · -- Pick `Q* ∈ B` with minimum leftmost index in `I Q*`.
        have hB_ne : ∀ Q ∈ B, (I Q).Nonempty := by
          intro Q hQ
          obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hQ).2.1
          exact ⟨i, (Finset.mem_inter.mp hi).1⟩
        let leftVal : SimplePathObj G' → ℕ := fun Q ↦
          if hne : (I Q).Nonempty then ((I Q).min' hne).val else M
        obtain ⟨Qstar, hQstar_B, hQstar_min⟩ := Finset.exists_min_image B leftVal hB
        have hQstar_sub : insert Qstar (A j) ⊆ 𝒬' := by
          intro Q hQ
          rcases Finset.mem_insert.mp hQ with rfl | hQA
          · exact (Finset.mem_filter.mp hQstar_B).1
          · exact hA_sub j hQA
        have hQstar_ne : (I Qstar).Nonempty := hB_ne Qstar hQstar_B
        have hQstar_max_gt : blockStart S j.val + blockLen M S j.val ≤
            ((I Qstar).max' hQstar_ne).val := by
          obtain ⟨i₀, hi₀⟩ := (Finset.mem_filter.mp hQstar_B).2.1
          rw [Finset.mem_inter] at hi₀
          have hi₀_le : i₀ ≤ (I Qstar).max' hQstar_ne := Finset.le_max' _ _ hi₀.1
          have hi₀J := (Finset.mem_filter.mp hi₀.2).2
          have hnotJ := (Finset.mem_filter.mp hQstar_B).2.2 hQstar_ne
          simp only [J, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt] at hnotJ
          exact hnotJ (le_trans hi₀J.1 hi₀_le)
        have hcov_ins : ∀ i ∈ J j, ∃ Q ∈ insert Qstar (A j), i ∈ I Q := by
          intro i hiJ
          obtain ⟨Q, hQ', hiQ⟩ := hcov i
          have hiI : i ∈ I Q := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiQ⟩
          have hQne : (I Q).Nonempty := ⟨i, hiI⟩
          by_cases hmaxJ : (I Q).max' hQne ∈ J j
          · exact ⟨Q, Finset.mem_insert_of_mem
              (Finset.mem_filter.mpr ⟨hQ', hQne, hmaxJ⟩), hiI⟩
          · have hQB : Q ∈ B :=
              Finset.mem_filter.mpr ⟨hQ', ⟨i, Finset.mem_inter.mpr ⟨hiI, hiJ⟩⟩,
                fun _ ↦ hmaxJ⟩
            have hmin_le : leftVal Qstar ≤ leftVal Q := hQstar_min Q hQB
            simp only [leftVal, hQstar_ne, hQne, ↓reduceDIte] at hmin_le
            have hi_ge : (I Q).min' hQne ≤ i := Finset.min'_le _ _ hiI
            have hi_le_min : (I Qstar).min' hQstar_ne ≤ i := le_trans hmin_le hi_ge
            have hiJ_val := (Finset.mem_filter.mp hiJ).2
            have hi_le_max : i ≤ (I Qstar).max' hQstar_ne :=
              Fin.le_iff_val_le_val.mpr (le_of_lt (lt_of_lt_of_le hiJ_val.2 hQstar_max_gt))
            have hmin_edge : P.edge ((I Qstar).min' hQstar_ne) ∈ Qstar.walk.edges :=
              (Finset.mem_filter.mp (Finset.min'_mem _ hQstar_ne)).2
            have hmax_edge : P.edge ((I Qstar).max' hQstar_ne) ∈ Qstar.walk.edges :=
              (Finset.mem_filter.mp (Finset.max'_mem _ hQstar_ne)).2
            have hQstar_𝒬 : Qstar ∈ 𝒬 := hsub (Finset.mem_filter.mp hQstar_B).1
            have hi_edge := isInterval_inter_dirPath P Qstar (hgir Qstar hQstar_𝒬)
              hi_le_min hi_le_max hmin_edge hmax_edge
            exact ⟨Qstar, Finset.mem_insert_self _ _,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_edge⟩⟩
        have hcard_ins : (insert Qstar (A j)).card ≤ (A j).card + 1 := Finset.card_insert_le _ _
        exact (hcov_of _ hQstar_sub hcov_ins).trans (Nat.cast_le.mpr hcard_ins)
      · rw [Finset.not_nonempty_iff_eq_empty] at hB
        have hcov_A : ∀ i ∈ J j, ∃ Q ∈ A j, i ∈ I Q := by
          intro i hiJ
          obtain ⟨Q, hQ', hiQ⟩ := hcov i
          have hiI : i ∈ I Q := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiQ⟩
          have hQne : (I Q).Nonempty := ⟨i, hiI⟩
          have hmaxJ : (I Q).max' hQne ∈ J j := by
            by_contra hnotJ
            have hmemB : Q ∈ B :=
              Finset.mem_filter.mpr
                ⟨hQ', ⟨i, Finset.mem_inter.mpr ⟨hiI, hiJ⟩⟩, fun _ ↦ hnotJ⟩
            rw [hB] at hmemB
            exact Finset.notMem_empty Q hmemB
          exact ⟨Q, Finset.mem_filter.mpr ⟨hQ', hQne, hmaxJ⟩, hiI⟩
        exact (hcov_of _ (hA_sub j) hcov_A).trans (Nat.cast_le.mpr (Nat.le_succ _))
    cases hcov_j : covDirPath 𝒬 (blockSubpath hS P j) with
    | top =>
      rw [hcov_j] at hle_succ
      exact absurd hle_succ (by simp)
    | coe c =>
      rw [hcov_j] at hle_succ
      have hc : c ≤ (A j).card + 1 := Nat.cast_le.mp hle_succ
      change ((c - 1 : ℕ) : ℕ∞) ≤ ((A j).card : ℕ∞)
      exact Nat.cast_le.mpr (by omega)
  have hsum_card : ∑ j : Fin (M / S), (A j).card ≤ 𝒬'.card := by
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (M / S))) A :=
      fun j₁ _ j₂ _ hne ↦ hA_disj hne
    rw [← Finset.card_biUnion hdisj]
    refine Finset.card_le_card ?_
    intro Q hQ
    rw [Finset.mem_biUnion] at hQ
    obtain ⟨j, _, hQj⟩ := hQ
    exact hA_sub j hQj
  calc ∑ j : Fin (M / S), (covDirPath 𝒬 (blockSubpath hS P j) - 1)
      ≤ ∑ j : Fin (M / S), ((A j).card : ℕ∞) := Finset.sum_le_sum fun j _ ↦ hblock_bound j
    _ = ((∑ j : Fin (M / S), (A j).card : ℕ) : ℕ∞) := by push_cast; rfl
    _ ≤ (𝒬'.card : ℕ∞) := Nat.cast_le.mpr hsum_card

end IntervalAndObsCov

section CoveringLemma

variable {V' : Type*} [Fintype V']
variable {G' : SimpleGraph V'} [DecidableRel G'.Adj]

/-- **Lemma 2 (`\label{lem:cover}`, `main.tex:372-434`)**:
in a `3`-regular graph `G'` on `k' = Fintype.card V' ≥ 1` vertices, if `1 ≤ S`, `2 * S ≤ M`,
every path `Q ∈ 𝒬` has length at most `R_max` with `M + R_max < G'.egirth`, and
`𝒬.card * (2 * R_max) * 10 ≤ k' * 3 * 2 ^ (S - 1)`, then there exists a length-`M` path
`P : DirPath G' M` satisfying `9 * (M / S - 1) ≤ 10 * cov(P)` (in `ℕ∞`). -/
theorem lem_cover (hreg : G'.IsRegularOfDegree 3) (hV : 1 ≤ Fintype.card V')
    {M S R_max : ℕ} (hS : 1 ≤ S) (h2SM : 2 * S ≤ M)
    (𝒬 : Finset (SimplePathObj G'))
    (hQlen : ∀ Q ∈ 𝒬, Q.walk.length ≤ R_max)
    (hgir : ((M + R_max : ℕ) : ℕ∞) < G'.egirth)
    (hfrac : 𝒬.card * (2 * R_max) * 10 ≤ Fintype.card V' * 3 * 2 ^ (S - 1)) :
    ∃ P : DirPath G' M,
      ((9 * (M / S - 1) : ℕ) : ℕ∞) ≤ 10 * covDirPath 𝒬 P := by
  classical
  have hSM : S ≤ M := by omega
  have hM1 : 1 ≤ M := by omega
  -- `Hard` is the set of directed length-`S` paths not covered by any single `Q ∈ 𝒬`.
  let Hard : Finset (DirPath G' S) :=
    Finset.univ.filter fun q ↦ ∀ Q ∈ 𝒬, q ∉ coveredDirPaths Q.walk S
  have hcov_compl : Finset.univ \ Hard ⊆ 𝒬.biUnion (fun Q ↦ coveredDirPaths Q.walk S) := by
    intro q hq
    rw [Finset.mem_sdiff, Finset.mem_filter] at hq
    have hnot : ¬ ∀ Q ∈ 𝒬, q ∉ coveredDirPaths Q.walk S :=
      fun h ↦ hq.2 ⟨Finset.mem_univ _, h⟩
    push Not at hnot
    obtain ⟨Q, hQ, hqQ⟩ := hnot
    exact Finset.mem_biUnion.mpr ⟨Q, hQ, hqQ⟩
  have hbad_le : (Finset.univ \ Hard).card ≤ 𝒬.card * (2 * R_max) := by
    calc (Finset.univ \ Hard).card
        ≤ (𝒬.biUnion (fun Q ↦ coveredDirPaths Q.walk S)).card :=
          Finset.card_le_card hcov_compl
      _ ≤ ∑ Q ∈ 𝒬, (coveredDirPaths Q.walk S).card := Finset.card_biUnion_le
      _ ≤ ∑ _Q ∈ 𝒬, (2 * R_max) := Finset.sum_le_sum fun Q hQ ↦
            (card_coveredDirPaths_le Q.isPath hS).trans (Nat.mul_le_mul_left 2 (hQlen Q hQ))
      _ = 𝒬.card * (2 * R_max) := by simp
  have hNS : Fintype.card (DirPath G' S) = Fintype.card V' * 3 * 2 ^ (S - 1) :=
    card_dirPath hreg hS
  have hNM : Fintype.card (DirPath G' M) = Fintype.card V' * 3 * 2 ^ (M - 1) :=
    card_dirPath hreg hM1
  have hNM_eq : Fintype.card (DirPath G' M) = Fintype.card (DirPath G' S) * 2 ^ (M - S) := by
    rw [hNM, hNS, mul_assoc (Fintype.card V' * 3), ← pow_add,
      show S - 1 + (M - S) = M - 1 by omega]
  have hHard_ge : 9 * Fintype.card (DirPath G' S) ≤ 10 * Hard.card := by
    have hsplit : Hard.card + (Finset.univ \ Hard).card = Fintype.card (DirPath G' S) := by
      have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Hard)
      rw [Finset.card_univ] at h1
      omega
    rw [← hNS] at hfrac
    omega
  -- Score of `P`: number of full length-`S` blocks `j : Fin (M / S - 1)` lying in `Hard`.
  have hbound_block : ∀ j : Fin (M / S - 1), j.val * S + S ≤ M := fun j ↦ by
    have hjm : j.val + 1 < M / S := by have := j.isLt; omega
    have : (j.val + 1) * S ≤ (M / S) * S := Nat.mul_le_mul_right S (by omega)
    have := Nat.div_mul_le_self M S
    nlinarith
  let score : DirPath G' M → ℕ := fun P ↦
    (Finset.univ.filter fun j : Fin (M / S - 1) ↦
      P.subpath (j.val * S) S (hbound_block j) ∈ Hard).card
  -- Double-counting the sum of `score P` over all `P : DirPath G' M`.
  have hsum_score : ∑ P : DirPath G' M, score P = (M / S - 1) * Hard.card * 2 ^ (M - S) := by
    simp only [score, Finset.card_filter]
    rw [Finset.sum_comm]
    have hinner : ∀ j : Fin (M / S - 1),
        (∑ P : DirPath G' M,
          if P.subpath (j.val * S) S (hbound_block j) ∈ Hard then 1 else 0) =
          Hard.card * 2 ^ (M - S) := by
      intro j
      rw [← Finset.card_filter]
      have hpart :
          (Finset.univ.filter fun P : DirPath G' M ↦
            P.subpath (j.val * S) S (hbound_block j) ∈ Hard) =
          Hard.biUnion (fun q ↦ Finset.univ.filter fun P : DirPath G' M ↦
            P.subpath (j.val * S) S (hbound_block j) = q) := by
        ext P
        simp [Finset.mem_biUnion]
      rw [hpart, Finset.card_biUnion]
      · have hfib : ∀ q ∈ Hard,
            (Finset.univ.filter fun P : DirPath G' M ↦
              P.subpath (j.val * S) S (hbound_block j) = q).card = 2 ^ (M - S) := by
          intro q _
          rw [← Fintype.card_subtype]
          exact card_dirPath_subpath_fiber hreg hS (hbound_block j) q
        rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
      · intro q₁ _ q₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro P h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact hne (h1.symm.trans h2)
    calc ∑ j : Fin (M / S - 1), ∑ P : DirPath G' M,
            (if P.subpath (j.val * S) S (hbound_block j) ∈ Hard then 1 else 0)
        = ∑ _j : Fin (M / S - 1), (Hard.card * 2 ^ (M - S)) :=
            Finset.sum_congr rfl fun j _ ↦ hinner j
      _ = (M / S - 1) * Hard.card * 2 ^ (M - S) := by simp [mul_assoc]
  -- Pigeonhole: some `P : DirPath G' M` satisfies `9 * (M / S - 1) ≤ 10 * score P`.
  have hNM_pos : 0 < Fintype.card (DirPath G' M) := by
    rw [hNM]
    exact Nat.mul_pos (Nat.mul_pos hV (by omega)) (Nat.pow_pos (by omega))
  have hne_univ : (Finset.univ : Finset (DirPath G' M)).Nonempty :=
    Finset.card_pos.mp (by simpa using hNM_pos)
  have hsum_ineq :
      ∑ _P : DirPath G' M, (9 * (M / S - 1)) ≤ ∑ P : DirPath G' M, (10 * score P) := by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Finset.mul_sum, hsum_score, hNM_eq]
    calc Fintype.card (DirPath G' S) * 2 ^ (M - S) * (9 * (M / S - 1))
        = (M / S - 1) * (9 * Fintype.card (DirPath G' S)) * 2 ^ (M - S) := by ring
      _ ≤ (M / S - 1) * (10 * Hard.card) * 2 ^ (M - S) := by
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hHard_ge)
      _ = 10 * ((M / S - 1) * Hard.card * 2 ^ (M - S)) := by ring
  obtain ⟨P, -, hP_score⟩ := Finset.exists_le_of_sum_le hne_univ hsum_ineq
  -- Relate `score P` to `covDirPath 𝒬 P` via Observation 5 (`obs_cov`).
  have hscore_le_cov : (score P : ℕ∞) ≤ covDirPath 𝒬 P := by
    have hgirQ : ∀ Q ∈ 𝒬, ((M + Q.walk.length : ℕ) : ℕ∞) < G'.egirth :=
      fun Q hQ ↦ lt_of_le_of_lt (Nat.cast_le.mpr (Nat.add_le_add_left (hQlen Q hQ) M)) hgir
    have hobs := obs_cov hS hSM P 𝒬 hgirQ
    have hstep : (score P : ℕ∞) ≤
        ∑ j : Fin (M / S), (covDirPath 𝒬 (blockSubpath hS P j) - 1) := by
      let good : Finset (Fin (M / S)) :=
        Finset.univ.filter fun j ↦
          ∃ hlt : j.val + 1 < M / S,
            P.subpath (j.val * S) S (by
              have : (j.val + 1) * S ≤ (M / S) * S := Nat.mul_le_mul_right S (by omega)
              have := Nat.div_mul_le_self M S
              nlinarith) ∈ Hard
      have hcard_good : score P = good.card := by
        refine Finset.card_bij (fun (j : Fin (M / S - 1)) _ ↦ ⟨j.val, by have := j.isLt; omega⟩)
          ?_ ?_ ?_
        · intro j hj
          have h1 := (Finset.mem_filter.mp hj).2
          have hlt : j.val + 1 < M / S := by have := j.isLt; omega
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, h1⟩
        · intro j₁ _ j₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro j hj
          obtain ⟨hlt, hmem⟩ := (Finset.mem_filter.mp hj).2
          exact ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩, rfl⟩
      have hterm : ∀ j ∈ good, (1 : ℕ∞) ≤ covDirPath 𝒬 (blockSubpath hS P j) - 1 := by
        intro j hj
        obtain ⟨hlt, hHard_j⟩ := (Finset.mem_filter.mp hj).2
        have hlen_j : blockLen M S j.val = S := by simp [blockLen, hlt]
        have htwo : (2 : ℕ∞) ≤ covDirPath 𝒬 (blockSubpath hS P j) := by
          refine two_le_covDirPath_of_not_single (by rw [hlen_j]; exact hS) 𝒬 _ ?_
          intro Q hQ hcovQ
          have hnotQ := (Finset.mem_filter.mp hHard_j).2 Q hQ
          apply hnotQ
          rw [mem_coveredDirPaths_iff_forall_edge]
          intro i
          have hi' := hcovQ ⟨i.val, by rw [hlen_j]; exact i.isLt⟩
          simpa [blockSubpath, blockStart, DirPath.edge_subpath] using hi'
        cases hc : covDirPath 𝒬 (blockSubpath hS P j) with
        | top => simp
        | coe n =>
          rw [hc] at htwo
          have hn : 2 ≤ n := Nat.cast_le.mp htwo
          change (1 : ℕ∞) ≤ ((n - 1 : ℕ) : ℕ∞)
          exact Nat.cast_le.mpr (by omega)
      calc (score P : ℕ∞) = (good.card : ℕ∞) := by rw [hcard_good]
        _ = ∑ _j ∈ good, (1 : ℕ∞) := by simp
        _ ≤ ∑ j ∈ good, (covDirPath 𝒬 (blockSubpath hS P j) - 1) :=
            Finset.sum_le_sum hterm
        _ ≤ ∑ j : Fin (M / S), (covDirPath 𝒬 (blockSubpath hS P j) - 1) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ zero_le
    exact hstep.trans hobs
  refine ⟨P, ?_⟩
  calc ((9 * (M / S - 1) : ℕ) : ℕ∞)
      ≤ ((10 * score P : ℕ) : ℕ∞) := Nat.cast_le.mpr hP_score
    _ = 10 * (score P : ℕ∞) := by push_cast; rfl
    _ ≤ 10 * covDirPath 𝒬 P := mul_le_mul_right hscore_le_cov 10

end CoveringLemma

end Papers.arxiv_2310_07862

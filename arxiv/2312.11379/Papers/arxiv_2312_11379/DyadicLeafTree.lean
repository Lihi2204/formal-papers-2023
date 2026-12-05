module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Geir Agnarsson, Elie Alhajjar, and
Aleyah Dawkins, "On locally finite ordered rooted trees and their rooted subtrees",
arXiv:2312.11379 (v1), https://arxiv.org/abs/2312.11379v1. Original paper copyright (c) 2023
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2312_11379.ChainDecomp
public import Papers.arxiv_2312_11379.KaryTrees

/-!
# Dyadic-Leaf LFOR-Tree with Infinite Poset Width and Quadratic Subtree Bound

Explicit LFOR-tree `dyadicLeafORTree` obtained from an infinite downward spine $u_0, u_1, \dots$
by attaching one leaf at each dyadic level $2^i$ ($i \ge 0$), together with its infinite poset
width (`width_dyadicLeafORTree`), exact subtree counts per spine cutoff, and global quadratic upper
bound $s(\mathbf{T}_h) < 2(h + 1)^2$ for Section 3.2 (`\label{exa:log-leaves}`, Figure
`\label{counterex}`) of Agnarsson, Alhajjar, and Dawkins (`arXiv:2312.11379v1`).

## Main declarations

- `Papers.arxiv_2312_11379.dyadicLeafDepth`, `Papers.arxiv_2312_11379.dyadicLeafParent`,
  `Papers.arxiv_2312_11379.dyadicLeafORTree`
- `Papers.arxiv_2312_11379.isLFORTree_dyadicLeafORTree`,
  `Papers.arxiv_2312_11379.leaves_dyadicLeafORTree`,
  `Papers.arxiv_2312_11379.width_dyadicLeafORTree`
- `Papers.arxiv_2312_11379.natCard_rootedSubtrees_dyadicLeafORTree_inl_not_succ`,
  `Papers.arxiv_2312_11379.trunc_dyadicLeafORTree_subtreeCount_eq_sum`,
  `Papers.arxiv_2312_11379.trunc_dyadicLeafORTree_subtreeCount_lt`

## Source correspondence

Corresponds to `arxiv_ver1.tex` (`arXiv:2312.11379v1`), Section 3.2:
- Figure `\label{counterex}` and `\label{exa:log-leaves}` (lines 1876–1935).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2312_11379

open SimpleGraph

/-! ### Dyadic-Leaf LFOR-Tree with Infinite Width and Quadratic Subtree Bound -/

/-- Nominal depth on `ℕ ⊕ ℕ`: `n` at spine vertex `Sum.inl n` and `2 ^ i` at leaf `Sum.inr i`. -/
def dyadicLeafDepth : ℕ ⊕ ℕ → ℕ | .inl n => n | .inr i => 2 ^ i

@[simp] theorem dyadicLeafDepth_inl (n : ℕ) : dyadicLeafDepth (.inl n) = n := by rfl
@[simp] theorem dyadicLeafDepth_inr (i : ℕ) : dyadicLeafDepth (.inr i) = 2 ^ i := by rfl

/-- Parent map sending `Sum.inl (n + 1) ↦ Sum.inl n` and `Sum.inr i ↦ Sum.inl (2 ^ i - 1)`. -/
def dyadicLeafParent : ℕ ⊕ ℕ → ℕ ⊕ ℕ
  | .inl 0 => .inl 0 | .inl (n + 1) => .inl n | .inr i => .inl (2 ^ i - 1)

@[simp] theorem dyadicLeafParent_inl_zero : dyadicLeafParent (.inl 0) = .inl 0 := by rfl
@[simp] theorem dyadicLeafParent_inl_succ (n : ℕ) :
    dyadicLeafParent (.inl (n + 1)) = .inl n := by rfl
@[simp] theorem dyadicLeafParent_inr (i : ℕ) :
    dyadicLeafParent (.inr i) = .inl (2 ^ i - 1) := by rfl

private theorem dyadicLeafParent_depth :
    ∀ v : ℕ ⊕ ℕ, v ≠ .inl 0 → dyadicLeafDepth (dyadicLeafParent v) + 1 = dyadicLeafDepth v
  | .inl 0, hv => (hv rfl).elim
  | .inl (_ + 1), _ => rfl
  | .inr i, _ => by have := @Nat.one_le_two_pow i; simp; omega

/-- OR-tree on `ℕ ⊕ ℕ` formed by spine `Sum.inl n` with leaf `Sum.inr i` at level `2 ^ i`. -/
noncomputable def dyadicLeafORTree : ORTree (ℕ ⊕ ℕ) :=
  ⟨gradedParentGraph (.inl 0) dyadicLeafDepth dyadicLeafParent dyadicLeafParent_depth, .inl 0,
    gradedParent_isTree (depth := dyadicLeafDepth) (par := dyadicLeafParent) rfl rfl
      dyadicLeafParent_depth, fun _ ↦ LinearOrder.lift' (fun x : {_u : ℕ ⊕ ℕ // _} ↦
        (toLex x.1 : ℕ ⊕ₗ ℕ)) fun _ _ h ↦ Subtype.ext (congrArg ofLex h)⟩

private noncomputable abbrev dyadicT : ORTree (ℕ ⊕ ℕ) := dyadicLeafORTree

/-- Level in `dyadicLeafORTree` agrees with `dyadicLeafDepth`. -/
@[simp] theorem level_dyadicLeafORTree (v : ℕ ⊕ ℕ) :
    dyadicLeafORTree.level v = dyadicLeafDepth v :=
  (ORTree.level_eq_dist _ v).trans (gradedParent_dist_eq (depth := dyadicLeafDepth)
    (par := dyadicLeafParent) rfl rfl dyadicLeafParent_depth v)

/-- Child relation in `dyadicLeafORTree` is given by `dyadicLeafParent` away from `Sum.inl 0`. -/
@[simp] theorem isChild_dyadicLeafORTree_iff {u v : ℕ ⊕ ℕ} :
    dyadicLeafORTree.IsChild u v ↔ v ≠ .inl 0 ∧ u = dyadicLeafParent v := by
  rw [ORTree.isChild_iff_adj_and_level_eq, level_dyadicLeafORTree, level_dyadicLeafORTree]
  change ((v ≠ .inl 0 ∧ u = dyadicLeafParent v) ∨ (u ≠ .inl 0 ∧ v = dyadicLeafParent u)) ∧ _ ↔ _
  refine ⟨?_, fun ⟨hv, h⟩ ↦ ⟨Or.inl ⟨hv, h⟩, by rw [h, dyadicLeafParent_depth v hv]⟩⟩
  rintro ⟨h | ⟨hu, rfl⟩, _⟩; · exact h
  · have := dyadicLeafParent_depth u hu; omega

private theorem isAncestor_dyadic_inl {u : ℕ ⊕ ℕ} :
    ∀ n : ℕ, dyadicT.IsAncestor u (.inl n) ↔ ∃ m ≤ n, u = .inl m
  | 0 => by
    change dyadicT.IsAncestor u dyadicT.root ↔ _; rw [ORTree.isAncestor_root_iff]
    exact ⟨fun h ↦ ⟨0, le_rfl, h⟩,
      fun ⟨m, hm, hu⟩ ↦ by subst hu; change _ = Sum.inl 0; congr; omega⟩
  | n + 1 => by
    have hpar : dyadicT.parent (.inl (n + 1)) = .inl n :=
      ((isChild_dyadicLeafORTree_iff (v := .inl (n + 1))).mpr ⟨by simp, rfl⟩).parent_eq
    rw [dyadicT.isAncestor_iff_eq_or_isAncestor_parent (by intro h; nomatch h), hpar,
      isAncestor_dyadic_inl n]
    refine ⟨fun h ↦ h.elim (fun hu ↦ ⟨n + 1, le_rfl, hu⟩) fun ⟨m, hm, hu⟩ ↦
      ⟨m, hm.trans n.le_succ, hu⟩, fun ⟨m, hm, hu⟩ ↦ ?_⟩
    subst hu; exact (eq_or_lt_of_le hm).imp (by rintro rfl; rfl) fun h ↦ ⟨m, by omega, rfl⟩

private theorem isAncestor_dyadic_inr {u : ℕ ⊕ ℕ} (i : ℕ) :
    dyadicT.IsAncestor u (.inr i) ↔ u = .inr i ∨ ∃ m ≤ 2 ^ i - 1, u = .inl m := by
  have hpar : dyadicT.parent (.inr i) = .inl (2 ^ i - 1) :=
    ((isChild_dyadicLeafORTree_iff (v := .inr i)).mpr ⟨by simp, rfl⟩).parent_eq
  rw [dyadicT.isAncestor_iff_eq_or_isAncestor_parent (by intro h; nomatch h), hpar,
    isAncestor_dyadic_inl]

/-- `dyadicLeafORTree` is a locally finite infinite ordered rooted tree. -/
theorem isLFORTree_dyadicLeafORTree : dyadicLeafORTree.IsLFORTree := ⟨inferInstance, fun h ↦
  (((Set.finite_le_nat h).image Sum.inl).union ((Set.finite_le_nat h).image Sum.inr)).subset
    fun v hv ↦ match v with
      | .inl n => Or.inl ⟨n, by simpa using hv, rfl⟩
      | .inr i => Or.inr ⟨i, Nat.lt_two_pow_self.le.trans (by simpa using hv), rfl⟩⟩

/-- The leaf set of `dyadicLeafORTree` is `Set.range Sum.inr`. -/
theorem leaves_dyadicLeafORTree : dyadicLeafORTree.leaves = Set.range Sum.inr := by
  ext (n | i) <;> simp only [ORTree.mem_leaves_iff, Set.eq_empty_iff_forall_notMem,
    ORTree.mem_children_iff, isChild_dyadicLeafORTree_iff, Set.mem_range]
  · exact ⟨fun h ↦ (h (.inl (n + 1)) ⟨by simp, rfl⟩).elim, fun ⟨_, hj⟩ ↦ by nomatch hj⟩
  · exact ⟨fun _ ↦ ⟨i, rfl⟩, fun _ w ⟨hw, hpar⟩ ↦ by
      rcases w with (_ | m) | j <;> simp at hw hpar⟩

/-- Every dyadic branch vertex `Sum.inr i` is a leaf of `dyadicLeafORTree`. -/
theorem range_inr_subset_leaves_dyadicLeafORTree : Set.range Sum.inr ⊆ dyadicLeafORTree.leaves :=
  leaves_dyadicLeafORTree.ge

/-- `dyadicLeafORTree` has infinite poset width because its leaves form an infinite antichain. -/
theorem width_dyadicLeafORTree : dyadicLeafORTree.width = ⊤ := top_unique
  (((leaves_dyadicLeafORTree ▸ Set.infinite_range_of_injective Sum.inr_injective).encard_eq) ▸
    dyadicT.encard_leaves_le_width)

private theorem two_pow_le_succ_iff (i m : ℕ) : 2 ^ i ≤ m + 1 ↔ i ≤ Nat.log 2 (m + 1) :=
  (Nat.le_log_iff_pow_le (by decide) (Nat.succ_ne_zero m)).symm

private def dyadicLeafFinset (h m : ℕ) : Finset ℕ :=
  (Finset.range (Nat.log 2 (m + 1) + 1)).filter (2 ^ · ≤ h)

private def dyadicMkSet (m : ℕ) (S : Finset ℕ) : Set (ℕ ⊕ ℕ) :=
  {v | match v with | .inl n => n ≤ m | .inr i => i ∈ S}

private theorem dyadicMkSet_anc {m : ℕ} {S : Finset ℕ} (hS : ∀ i ∈ S, 2 ^ i ≤ m + 1) :
    dyadicT.root ∈ dyadicMkSet m S ∧
      ∀ ⦃v⦄, v ∈ dyadicMkSet m S → ∀ ⦃u⦄, dyadicT.IsAncestor u v → u ∈ dyadicMkSet m S := by
  refine ⟨Nat.zero_le m, fun v hv u huv ↦ ?_⟩; rcases v with n | i
  · obtain ⟨j, hj, rfl⟩ := (isAncestor_dyadic_inl n).mp huv; exact hj.trans hv
  · rcases (isAncestor_dyadic_inr i).mp huv with rfl | ⟨j, hj, rfl⟩
    · exact hv
    · have := hS i hv; change j ≤ m; omega

private theorem dyadicSet_eq_mkSet {U : Set (ℕ ⊕ ℕ)}
    (hcl : ∀ ⦃v⦄, v ∈ U → ∀ ⦃u⦄, dyadicT.IsAncestor u v → u ∈ U) {m : ℕ}
    (hm_in : .inl m ∈ U) (hm_out : .inl (m + 1) ∉ U) [DecidablePred (fun i ↦ .inr i ∈ U)] :
    U = dyadicMkSet m ((Finset.range (Nat.log 2 (m + 1) + 1)).filter fun i ↦ .inr i ∈ U) := by
  ext (n | i)
  · exact ⟨fun hn ↦ by_contra fun (h : ¬ n ≤ m) ↦ hm_out (hcl hn
      ((isAncestor_dyadic_inl n).mpr ⟨m + 1, by omega, rfl⟩)),
      fun (hn : n ≤ m) ↦ hcl hm_in ((isAncestor_dyadic_inl m).mpr ⟨n, hn, rfl⟩)⟩
  · simp only [dyadicMkSet, Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_range]
    refine ⟨fun hi ↦ ⟨?_, hi⟩, fun ⟨_, hi⟩ ↦ hi⟩
    have hpar := hcl hi ((isAncestor_dyadic_inr i).mpr (Or.inr ⟨2 ^ i - 1, le_rfl, rfl⟩))
    have : 2 ^ i - 1 ≤ m := by_contra fun (h : ¬ 2 ^ i - 1 ≤ m) ↦ hm_out (hcl hpar
      ((isAncestor_dyadic_inl _).mpr ⟨m + 1, by omega, rfl⟩))
    have := @Nat.one_le_two_pow i
    exact Nat.lt_succ_of_le ((two_pow_le_succ_iff i m).mp (by omega))

private noncomputable def dyadicMkTrunc (h m : ℕ) (S : Finset ℕ) (hS : S ⊆ dyadicLeafFinset h m) :
    (dyadicT.trunc h).rootedSubtrees :=
  (dyadicT.trunc h).rootedSubtreesEquiv.symm ⟨Subtype.val ⁻¹' dyadicMkSet m S, Nat.zero_le m,
    fun _ hv _ huv ↦ (dyadicMkSet_anc fun i hi ↦ (two_pow_le_succ_iff i m).mpr (Nat.lt_succ_iff.mp
      (Finset.mem_range.mp (Finset.mem_filter.mp (hS hi)).1))).2 hv
      ((dyadicT.trunc_isAncestor_iff h).mp huv)⟩

private theorem dyadicMkTrunc_bijective (h : ℕ) : Function.Bijective
    (fun p : Σ m : Fin (h + 1), (dyadicLeafFinset h m.1).powerset ↦
      dyadicMkTrunc h p.1.1 p.2.1 (Finset.mem_powerset.mp p.2.2)) := by
  classical
  let Th := dyadicT.trunc h; refine ⟨fun ⟨m₁, S₁⟩ ⟨m₂, S₂⟩ heq ↦ ?_, fun H ↦ ?_⟩
  · have hV := Set.ext_iff.mp (congrArg Subtype.val (Th.rootedSubtreesEquiv.symm.injective heq))
    have hm : m₁ = m₂ := Fin.ext (le_antisymm
      ((hV ⟨.inl m₁.1, by simp; omega⟩).mp (Nat.le_refl m₁.1))
      ((hV ⟨.inl m₂.1, by simp; omega⟩).mpr (Nat.le_refl m₂.1)))
    subst hm
    have hS (S : (dyadicLeafFinset h m₁.1).powerset) {i} (hi : i ∈ S.1) :
        dyadicT.level (.inr i) ≤ h := by
      simpa using (Finset.mem_filter.mp (Finset.mem_powerset.mp S.2 hi)).2
    exact congrArg (Sigma.mk m₁) (Subtype.ext (Finset.ext fun i ↦
      ⟨fun hi ↦ (hV ⟨.inr i, hS S₁ hi⟩).mp hi, fun hi ↦ (hV ⟨.inr i, hS S₂ hi⟩).mpr hi⟩))
  · let X := (Th.rootedSubtreesEquiv H).1; let U : Set (ℕ ⊕ ℕ) := Subtype.val '' X
    have hcl : ∀ ⦃v⦄, v ∈ U → ∀ ⦃u⦄, dyadicT.IsAncestor u v → u ∈ U := by
      rintro _ ⟨x, hx, rfl⟩ u huv; exact ⟨⟨u, (dyadicT.level_le_of_isAncestor huv).trans x.2⟩,
        (Th.rootedSubtreesEquiv H).2.2 hx ((dyadicT.trunc_isAncestor_iff h).mpr huv), rfl⟩
    have hh_out : .inl (h + 1) ∉ U := by
      rintro ⟨x, -, hx⟩; have := x.2; rw [hx] at this; simp at this
    have hex : ∃ m, .inl (m + 1) ∉ U := ⟨h, hh_out⟩; let m := Nat.find hex
    have hm_in : .inl m ∈ U := match hm : m with
      | 0 => ⟨_, (Th.rootedSubtreesEquiv H).2.1, rfl⟩
      | k + 1 => of_not_not (Nat.find_min hex (by change k < m; omega))
    have hS : ((Finset.range (Nat.log 2 (m + 1) + 1)).filter fun i ↦ .inr i ∈ U) ⊆
        dyadicLeafFinset h m := fun i hi ↦ by
      obtain ⟨hr, x, -, hx⟩ := Finset.mem_filter.mp hi; have hx2 := x.2; rw [hx] at hx2
      exact Finset.mem_filter.mpr ⟨hr, by simpa using hx2⟩
    refine ⟨⟨⟨m, Nat.lt_succ_of_le (Nat.find_min' hex hh_out)⟩, ⟨_, Finset.mem_powerset.mpr hS⟩⟩,
      Th.rootedSubtreesEquiv.injective (Subtype.ext ?_)⟩
    change Subtype.val ⁻¹' _ = X; rw [← dyadicSet_eq_mkSet hcl hm_in (Nat.find_spec hex),
      Set.preimage_image_eq X Subtype.val_injective]

private theorem dyadicLeafFinset_eq_range {h m : ℕ}
    (hcond : m < h ∨ ∀ k : ℕ, h ≠ 2 ^ k - 1) (hmh : m ≤ h) :
    dyadicLeafFinset h m = Finset.range (Nat.log 2 (m + 1) + 1) :=
  Finset.filter_true_of_mem fun i hi ↦ by
    have hi_pow := (two_pow_le_succ_iff i m).mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    exact hcond.elim (fun _ ↦ by omega) fun hh ↦ (lt_or_eq_of_le
      (hi_pow.trans (Nat.succ_le_succ hmh))).elim (fun _ ↦ by omega) fun _ ↦ (hh i (by omega)).elim

/-- Count of OR-subtrees of `dyadicLeafORTree.trunc h` containing `Sum.inl m` and not `m + 1`. -/
theorem natCard_trunc_rootedSubtrees_dyadicLeafORTree_inl_not_succ {m h : ℕ} (hmh : m < h) :
    Nat.card {H : (dyadicLeafORTree.trunc h).rootedSubtrees //
      (⟨.inl m, by simp; omega⟩ : {v : ℕ ⊕ ℕ // dyadicLeafORTree.level v ≤ h}) ∈ H.1.verts ∧
      (⟨.inl (m + 1), by simp; omega⟩ :
        {v : ℕ ⊕ ℕ // dyadicLeafORTree.level v ≤ h}) ∉ H.1.verts} =
      2 ^ (Nat.log 2 (m + 1) + 1) := by
  let f : (dyadicLeafFinset h m).powerset → {H : (dyadicT.trunc h).rootedSubtrees //
      (⟨.inl m, by simp; omega⟩ : {v // dyadicT.level v ≤ h}) ∈ H.1.verts ∧
      (⟨.inl (m + 1), by simp; omega⟩ : {v // dyadicT.level v ≤ h}) ∉ H.1.verts} := fun S ↦
    ⟨dyadicMkTrunc h m S.1 (Finset.mem_powerset.mp S.2), Nat.le_refl m, by
      simp [dyadicMkTrunc, dyadicMkSet]⟩
  have hf : Function.Bijective f := ⟨fun S₁ S₂ heq ↦ eq_of_heq (Sigma.ext_iff.mp
      ((dyadicMkTrunc_bijective h).1 (a₁ := ⟨⟨m, by omega⟩, S₁⟩) (a₂ := ⟨⟨m, by omega⟩, S₂⟩)
        (congrArg Subtype.val heq))).2, fun ⟨H, hm_in, hm_out⟩ ↦ by
      obtain ⟨⟨⟨j, _⟩, S⟩, rfl⟩ := (dyadicMkTrunc_bijective h).2 H
      have hj_eq : j = m := by change m ≤ j at hm_in; change ¬ m + 1 ≤ j at hm_out; omega
      subst hj_eq; exact ⟨S, Subtype.ext rfl⟩⟩
  rw [← Nat.card_eq_of_bijective f hf, Nat.card_eq_fintype_card, Fintype.card_coe,
    Finset.card_powerset, dyadicLeafFinset_eq_range (Or.inl hmh) hmh.le, Finset.card_range]

/-- Count of OR-subtrees of `dyadicLeafORTree` containing `Sum.inl m` and not `m + 1`. -/
theorem natCard_rootedSubtrees_dyadicLeafORTree_inl_not_succ (m : ℕ) :
    Nat.card {H : dyadicLeafORTree.rootedSubtrees // (.inl m : ℕ ⊕ ℕ) ∈ H.1.verts ∧
      (.inl (m + 1) : ℕ ⊕ ℕ) ∉ H.1.verts} = 2 ^ (Nat.log 2 (m + 1) + 1) := by
  classical
  let k := Nat.log 2 (m + 1) + 1
  let f : (Finset.range k).powerset → {H : dyadicT.rootedSubtrees //
      (.inl m : ℕ ⊕ ℕ) ∈ H.1.verts ∧ (.inl (m + 1) : ℕ ⊕ ℕ) ∉ H.1.verts} := fun S ↦
    ⟨dyadicT.rootedSubtreesEquiv.symm ⟨dyadicMkSet m S.1, dyadicMkSet_anc fun i hi ↦
      (two_pow_le_succ_iff i m).mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp
        (Finset.mem_powerset.mp S.2 hi)))⟩, Nat.le_refl m, by simp [dyadicMkSet]⟩
  have hf : Function.Bijective f := ⟨fun S₁ S₂ heq ↦ Subtype.ext (Finset.ext fun i ↦
    Set.ext_iff.mp (congrArg Subtype.val
      (dyadicT.rootedSubtreesEquiv.symm.injective (congrArg Subtype.val heq))) (.inr i)),
    fun ⟨H, hm_in, hm_out⟩ ↦ ⟨⟨(Finset.range k).filter fun i ↦ (.inr i : ℕ ⊕ ℕ) ∈ H.1.verts,
      Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩, Subtype.ext <|
      dyadicT.rootedSubtreesEquiv.injective <| Subtype.ext
        (dyadicSet_eq_mkSet (dyadicT.rootedSubtreesEquiv H).2.2 hm_in hm_out).symm⟩⟩
  rw [← Nat.card_eq_of_bijective f hf, Nat.card_eq_fintype_card, Fintype.card_coe,
    Finset.card_powerset, Finset.card_range]

private theorem trunc_dyadic_subtreeCount_eq_sum_card (h : ℕ) :
    (dyadicT.trunc h).subtreeCount = ∑ m : Fin (h + 1), 2 ^ (dyadicLeafFinset h m.1).card := by
  rw [ORTree.subtreeCount_def, ← Nat.card_eq_of_bijective _ (dyadicMkTrunc_bijective h),
    Nat.card_eq_fintype_card, Fintype.card_sigma]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Fintype.card_coe, Finset.card_powerset]

/-- Upper bound on `(dyadicLeafORTree.trunc h).subtreeCount`. -/
theorem trunc_dyadicLeafORTree_subtreeCount_le_sum (h : ℕ) : (dyadicLeafORTree.trunc h).subtreeCount
    ≤ ∑ i ∈ Finset.range (h + 1), 2 ^ (Nat.log 2 (i + 1) + 1) := by
  rw [trunc_dyadic_subtreeCount_eq_sum_card h, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_le_sum fun m _ ↦ Nat.pow_le_pow_right (by decide)
    ((Finset.card_filter_le _ _).trans_eq (Finset.card_range _))

/-- Exact sum formula for `(dyadicLeafORTree.trunc h).subtreeCount` when `∀ k, h ≠ 2 ^ k - 1`. -/
theorem trunc_dyadicLeafORTree_subtreeCount_eq_sum {h : ℕ} (hh : ∀ k : ℕ, h ≠ 2 ^ k - 1) :
    (dyadicLeafORTree.trunc h).subtreeCount =
      ∑ i ∈ Finset.range (h + 1), 2 ^ (Nat.log 2 (i + 1) + 1) := by
  rw [trunc_dyadic_subtreeCount_eq_sum_card h, ← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr
    rfl fun m _ ↦ by rw [dyadicLeafFinset_eq_range (Or.inr hh) (Nat.lt_succ_iff.mp m.2),
      Finset.card_range]

/-- For every `h : ℕ`, `(dyadicLeafORTree.trunc h).subtreeCount < 2 * (h + 1) ^ 2`. -/
theorem trunc_dyadicLeafORTree_subtreeCount_lt (h : ℕ) :
    (dyadicLeafORTree.trunc h).subtreeCount < 2 * (h + 1) ^ 2 := by
  rcases eq_or_ne h 0 with rfl | hh_pos; · simp [ORTree.trunc_zero_subtreeCount]
  · have h1 : 1 ≤ Nat.log 2 (h + 1) := (two_pow_le_succ_iff 1 h).mp (by omega)
    calc (dyadicLeafORTree.trunc h).subtreeCount
        ≤ ∑ i ∈ Finset.range (h + 1), 2 ^ (Nat.log 2 (i + 1) + 1) :=
          trunc_dyadicLeafORTree_subtreeCount_le_sum h
      _ < ∑ _i ∈ Finset.range (h + 1), 2 ^ (Nat.log 2 (h + 1) + 1) := Finset.sum_lt_sum
          (fun i hi ↦ Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ (Nat.log_mono_right
            (by have := Finset.mem_range.mp hi; omega)))) ⟨0, Finset.mem_range.mpr (Nat.succ_pos h),
            by simpa using Nat.pow_lt_pow_right (by decide) (by omega : 1 < Nat.log 2 (h + 1) + 1)⟩
      _ = 2 * ((h + 1) * 2 ^ Nat.log 2 (h + 1)) := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul, pow_succ]; ring
      _ ≤ 2 * (h + 1) ^ 2 := Nat.mul_le_mul_left 2 ((Nat.mul_le_mul_left (h + 1)
          (Nat.pow_log_le_self 2 (Nat.succ_ne_zero h))).trans_eq (sq _).symm)

end Papers.arxiv_2312_11379

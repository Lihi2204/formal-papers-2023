module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rikio Ichishima, Francesc A.
   Muntaner-Batle, "On the super edge-magicness of graphs with a specific degree sequence",
   arXiv:2308.10661, https://arxiv.org/abs/2308.10661. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.CactusGraph.Basic
public import PaperLib.Combinatorics.CactusGraph.Attach
public import Papers.arxiv_2308_10661.CycleUnion

/-!
# Cactus and Cycle-Block Decomposition of Two-Cycle One-Point Unions

Formalizes the canonical graph isomorphism between `cycleOnePointUnion m n` and the pointed
cycle attachment `attachGraph (cycleGraph m) 0 {0, n - 2} (pathGraph (n - 1))`, proves that
$C(m, n)$ is a cactus graph with `2` cycle blocks (and is $m$-uniform iff $m = n$), and provides
the `HasAllCycleBlocks` predicate corresponding to the class of graphs whose blocks are all cycles
(`arXiv:2308.10661`), under standard Lean axioms.

## Main declarations

- **Attachment isomorphism and cactus structure of `C(m, n)`**:
  `Papers.arxiv_2308_10661.cycleOnePointUnionIsoAttachGraph`,
  `Papers.arxiv_2308_10661.isCactus_cycleOnePointUnion`,
  `Papers.arxiv_2308_10661.isCycleBlock_of_isBlock_cycleOnePointUnion`,
  `Papers.arxiv_2308_10661.blockCount_cycleOnePointUnion`,
  `Papers.arxiv_2308_10661.isUniformCactus_cycleOnePointUnion_iff`.
- **Cycle-block cactus predicate**:
  `Papers.arxiv_2308_10661.HasAllCycleBlocks`,
  `Papers.arxiv_2308_10661.hasAllCycleBlocks_def`,
  `Papers.arxiv_2308_10661.hasAllCycleBlocks_iff`,
  `Papers.arxiv_2308_10661.HasAllCycleBlocks.isCactus`,
  `Papers.arxiv_2308_10661.HasAllCycleBlocks.nontrivial`,
  `Papers.arxiv_2308_10661.Iso.hasAllCycleBlocks_iff`,
  `Papers.arxiv_2308_10661.hasAllCycleBlocks_cycleOnePointUnion`.

## Source correspondence

Corresponds to `main.tex`:
- Section 1 (line 118): $C(m, n)$ as the simplest two-block graph whose blocks are all cycles.
- Section 3: graphs consisting of blocks that are all isomorphic to a cycle
  (`HasAllCycleBlocks`).

## Formalization Notes

None in the definitions and results formalized in this module.
-/

public section

namespace Papers.arxiv_2308_10661

/-! ### 1. Attachment Isomorphism and Cactus Structure of `C(m, n)` -/

private lemma cycleGraph_adj_zero_succ_iff {n : ℕ} (hn : 3 ≤ n) (k : Fin (n - 1)) :
    (SimpleGraph.cycleGraph n).Adj ⟨0, by omega⟩ ⟨k.val + 1, by omega⟩ ↔
      k = ⟨0, by omega⟩ ∨ k = ⟨n - 2, by omega⟩ := by
  rw [SimpleGraph.cycleGraph_adj']
  have hle : (⟨0, by omega⟩ : Fin n) ≤ ⟨k.val + 1, by omega⟩ :=
    Fin.mk_le_mk.mpr (by omega)
  have hlt : (⟨0, by omega⟩ : Fin n) < ⟨k.val + 1, by omega⟩ :=
    Fin.mk_lt_mk.mpr (by omega)
  rw [Fin.coe_sub_iff_lt.mpr hlt, Fin.sub_val_of_le hle, Fin.ext_iff, Fin.ext_iff]
  dsimp only
  omega

private lemma fin_succ_sub_val_eq_one_iff {n : ℕ} (hn : 3 ≤ n) (a b : Fin (n - 1)) :
    ((⟨a.val + 1, by omega⟩ : Fin n) - ⟨b.val + 1, by omega⟩).val = 1 ↔
      b.val + 1 = a.val := by
  rcases le_or_gt b.val a.val with hba | hab
  · have hle : (⟨b.val + 1, by omega⟩ : Fin n) ≤ ⟨a.val + 1, by omega⟩ :=
      Fin.mk_le_mk.mpr (by omega)
    rw [Fin.sub_val_of_le hle]
    dsimp only
    omega
  · have hlt : (⟨a.val + 1, by omega⟩ : Fin n) < ⟨b.val + 1, by omega⟩ :=
      Fin.mk_lt_mk.mpr (by omega)
    rw [Fin.coe_sub_iff_lt.mpr hlt]
    dsimp only
    omega

private lemma pathGraph_adj_iff_cycleGraph_adj_succ {n : ℕ} (hn : 3 ≤ n)
    (k₁ k₂ : Fin (n - 1)) :
    (SimpleGraph.pathGraph (n - 1)).Adj k₁ k₂ ↔
      (SimpleGraph.cycleGraph n).Adj ⟨k₁.val + 1, by omega⟩ ⟨k₂.val + 1, by omega⟩ := by
  rw [SimpleGraph.pathGraph_adj, SimpleGraph.cycleGraph_adj',
    fin_succ_sub_val_eq_one_iff hn k₁ k₂, fin_succ_sub_val_eq_one_iff hn k₂ k₁, or_comm]

private lemma connected_cycleGraph_of_three_le {k : ℕ} (hk : 3 ≤ k) :
    (SimpleGraph.cycleGraph k).Connected := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  exact SimpleGraph.connected_cycleGraph_add_one

/-- Canonical graph isomorphism between `cycleOnePointUnion m n` and the pointed attachment
`attachGraph (cycleGraph m) 0 {0, n - 2} (pathGraph (n - 1))` when `3 ≤ n`. -/
def cycleOnePointUnionIsoAttachGraph (m n : ℕ) [NeZero m] [NeZero n] (hn : 3 ≤ n) :
    cycleOnePointUnion m n ≃g
      SimpleGraph.attachGraph (SimpleGraph.cycleGraph m) 0
        ({⟨0, by omega⟩, ⟨n - 2, by omega⟩} : Set (Fin (n - 1)))
        (SimpleGraph.pathGraph (n - 1)) := by
  let toF : CycleOnePointUnionVertex m n → Fin m ⊕ Fin (n - 1) := fun u ↦
    let k := cycleOnePointUnionVertexEquiv m n u
    if hk : k.val < m then Sum.inl ⟨k.val, hk⟩
    else Sum.inr ⟨k.val - m, by have := k.isLt; omega⟩
  let invF : Fin m ⊕ Fin (n - 1) → CycleOnePointUnionVertex m n
    | .inl i => cycleOnePointUnionLeft m n i
    | .inr k => cycleOnePointUnionRight m n ⟨k.val + 1, by omega⟩
  have hleft : ∀ u : CycleOnePointUnionVertex m n, invF (toF u) = u := by
    intro u
    obtain ⟨i, rfl⟩ | ⟨j, rfl⟩ := cycleOnePointUnionVertex_eq_left_or_right m n u
    · dsimp only [toF]
      simp only [cycleOnePointUnionVertexEquiv_left, Fin.val_mk]
      rw [dite_eq_left i.isLt]
    · by_cases hj : j = 0
      · subst hj
        rw [cycleOnePointUnionRight_zero]
        dsimp only [toF]
        simp only [cycleOnePointUnionVertexEquiv_center, Fin.val_mk]
        rw [dite_eq_left (NeZero.pos m)]
        dsimp only [invF]
        exact cycleOnePointUnionLeft_zero m n
      · have hjpos : 0 < j.val := Nat.pos_of_ne_zero (fun h ↦ hj (Fin.ext h))
        dsimp only [toF]
        simp only [cycleOnePointUnionVertexEquiv_right_of_ne m n hj, Fin.val_mk]
        rw [dite_eq_right (by omega)]
        dsimp only [invF]
        exact congrArg (cycleOnePointUnionRight m n) (Fin.ext (by dsimp; omega))
  have hright : ∀ x : Fin m ⊕ Fin (n - 1), toF (invF x) = x := by
    rintro (i | k)
    · dsimp only [toF, invF]
      simp only [cycleOnePointUnionVertexEquiv_left, Fin.val_mk]
      rw [dite_eq_left i.isLt]
    · have hk_ne : (⟨k.val + 1, by omega⟩ : Fin n) ≠ 0 := by
        intro h
        have hv := congrArg Fin.val h
        simp at hv
      dsimp only [toF, invF]
      simp only [cycleOnePointUnionVertexEquiv_right_of_ne m n hk_ne, Fin.val_mk]
      rw [dite_eq_right (by omega)]
      exact congrArg Sum.inr (Fin.ext (by dsimp; omega))
  have hadj : ∀ x y : Fin m ⊕ Fin (n - 1),
      (SimpleGraph.attachGraph (SimpleGraph.cycleGraph m) 0
        ({⟨0, by omega⟩, ⟨n - 2, by omega⟩} : Set (Fin (n - 1)))
        (SimpleGraph.pathGraph (n - 1))).Adj x y ↔
      (cycleOnePointUnion m n).Adj (invF x) (invF y) := by
    intro x y
    rcases x with i₁ | k₁ <;> rcases y with i₂ | k₂
    · simp [invF]
    · simp only [SimpleGraph.attachGraph_adj_inl_inr, Set.mem_insert_iff, Set.mem_singleton_iff,
        invF]
      by_cases hi : i₁ = 0
      · subst hi
        have h0 : (⟨0, by omega⟩ : Fin n) = 0 := Fin.ext (Nat.zero_mod n).symm
        simpa [h0] using (cycleGraph_adj_zero_succ_iff hn k₂).symm
      · have hk2 : (⟨k₂.val + 1, by omega⟩ : Fin n) ≠ 0 := by
          intro h
          have hv := congrArg Fin.val h
          simp at hv
        simp [hi, not_cycleOnePointUnion_adj_left_right_of_ne m n hi hk2]
    · rw [SimpleGraph.adj_comm, SimpleGraph.adj_comm (G := cycleOnePointUnion m n)]
      simp only [SimpleGraph.attachGraph_adj_inl_inr, Set.mem_insert_iff, Set.mem_singleton_iff,
        invF]
      by_cases hi : i₂ = 0
      · subst hi
        have h0 : (⟨0, by omega⟩ : Fin n) = 0 := Fin.ext (Nat.zero_mod n).symm
        simpa [h0] using (cycleGraph_adj_zero_succ_iff hn k₁).symm
      · have hk1 : (⟨k₁.val + 1, by omega⟩ : Fin n) ≠ 0 := by
          intro h
          have hv := congrArg Fin.val h
          simp at hv
        simp [hi, not_cycleOnePointUnion_adj_left_right_of_ne m n hi hk1]
    · simp [invF, pathGraph_adj_iff_cycleGraph_adj_succ hn k₁ k₂]
  let e0 : CycleOnePointUnionVertex m n ≃ Fin m ⊕ Fin (n - 1) :=
    { toFun := toF
      invFun := invF
      left_inv := hleft
      right_inv := hright }
  exact
    { toEquiv := e0
      map_rel_iff' := fun {u v} ↦ by
        simp only [Equiv.coe_fn_mk, e0]
        rw [hadj (toF u) (toF v), hleft u, hleft v] }

private def attachCycleRightIso {V : Type*} (G : SimpleGraph V) (v₀ : V)
    (n : ℕ) (hn : 3 ≤ n) :
    (SimpleGraph.attachGraph G v₀
        ({⟨0, by omega⟩, ⟨n - 2, by omega⟩} : Set (Fin (n - 1)))
        (SimpleGraph.pathGraph (n - 1))).induce
      (SimpleGraph.attachRightSet v₀ (Fin (n - 1))) ≃g SimpleGraph.cycleGraph n := by
  let toF : SimpleGraph.attachRightSet v₀ (Fin (n - 1)) → Fin n := fun x ↦
    Sum.elim (fun _ ↦ ⟨0, by omega⟩) (fun k ↦ ⟨k.val + 1, by omega⟩) x.1
  let invF : Fin n → SimpleGraph.attachRightSet v₀ (Fin (n - 1)) := fun j ↦
    if hj : j.val = 0 then
      ⟨Sum.inl v₀, (SimpleGraph.mem_attachRightSet_inl v₀ v₀).mpr rfl⟩
    else
      ⟨Sum.inr ⟨j.val - 1, by have := j.isLt; omega⟩,
        SimpleGraph.mem_attachRightSet_inr v₀ _⟩
  let e0 : SimpleGraph.attachRightSet v₀ (Fin (n - 1)) ≃ Fin n :=
    { toFun := toF
      invFun := invF
      left_inv := fun x ↦ by
        rcases x with ⟨y | k, hx⟩
        · obtain rfl := ((SimpleGraph.mem_attachRightSet_inl v₀ y).mp hx).symm
          rfl
        · simp [toF, invF]
      right_inv := fun j ↦ by
        by_cases hj : j.val = 0
        · simp only [invF, hj, ↓reduceDIte, toF, Sum.elim_inl]
          exact Fin.ext hj.symm
        · simp only [invF, hj, ↓reduceDIte, toF, Sum.elim_inr]
          exact Fin.ext (by dsimp; omega) }
  exact
    { toEquiv := e0
      map_rel_iff' := fun {a b} ↦ by
        simp only [Equiv.coe_fn_mk, e0]
        rcases a with ⟨x | k₁, ha⟩ <;> rcases b with ⟨y | k₂, hb⟩
        · obtain rfl := ((SimpleGraph.mem_attachRightSet_inl v₀ x).mp ha).symm
          obtain rfl := ((SimpleGraph.mem_attachRightSet_inl v₀ y).mp hb).symm
          simp [toF]
        · obtain rfl := ((SimpleGraph.mem_attachRightSet_inl v₀ x).mp ha).symm
          simpa [toF] using cycleGraph_adj_zero_succ_iff hn k₂
        · obtain rfl := ((SimpleGraph.mem_attachRightSet_inl v₀ y).mp hb).symm
          rw [SimpleGraph.adj_comm (G := SimpleGraph.cycleGraph n)]
          simpa [toF] using cycleGraph_adj_zero_succ_iff hn k₁
        · simpa [toF] using (pathGraph_adj_iff_cycleGraph_adj_succ hn k₁ k₂).symm }

private def induceSetCongr {V : Type*} (G : SimpleGraph V) {S₁ S₂ : Set V} (h : S₁ = S₂) :
    G.induce S₁ ≃g G.induce S₂ := by
  subst h
  exact SimpleGraph.Iso.refl

private lemma attachCycleRight_connected_and_not_isCutVertex (m n : ℕ) [NeZero m]
    (hm : 3 ≤ m) (hn : 3 ≤ n) :
    (SimpleGraph.cycleGraph m).Connected ∧
      ((SimpleGraph.attachGraph (SimpleGraph.cycleGraph m) 0
          ({⟨0, by omega⟩, ⟨n - 2, by omega⟩} : Set (Fin (n - 1)))
          (SimpleGraph.pathGraph (n - 1))).induce
          (SimpleGraph.attachRightSet 0 (Fin (n - 1)))).Connected ∧
      ∀ x, ¬((SimpleGraph.attachGraph (SimpleGraph.cycleGraph m) 0
          ({⟨0, by omega⟩, ⟨n - 2, by omega⟩} : Set (Fin (n - 1)))
          (SimpleGraph.pathGraph (n - 1))).induce
          (SimpleGraph.attachRightSet 0 (Fin (n - 1)))).IsCutVertex x := by
  let φR := attachCycleRightIso (SimpleGraph.cycleGraph m) 0 n hn
  refine ⟨connected_cycleGraph_of_three_le hm,
    φR.connected_iff.mpr (connected_cycleGraph_of_three_le hn), fun x ↦ ?_⟩
  rw [← φR.isCutVertex_iff]
  exact SimpleGraph.not_isCutVertex_cycleGraph hn _

/-- For `3 ≤ m` and `3 ≤ n`, `cycleOnePointUnion m n` is a cactus graph. -/
theorem isCactus_cycleOnePointUnion (m n : ℕ) [NeZero m] [NeZero n]
    (hm : 3 ≤ m) (hn : 3 ≤ n) :
    (cycleOnePointUnion m n).IsCactus := by
  rw [← (cycleOnePointUnionIsoAttachGraph m n hn).isCactus_iff]
  exact (SimpleGraph.isCactus_cycleGraph hm).attachGraph_of_iso_cycleGraph hn
    ⟨attachCycleRightIso (SimpleGraph.cycleGraph m) 0 n hn⟩

/-- Every block of `cycleOnePointUnion m n` (`3 ≤ m`, `3 ≤ n`) is a cycle block. -/
theorem isCycleBlock_of_isBlock_cycleOnePointUnion (m n : ℕ) [NeZero m] [NeZero n]
    (hm : 3 ≤ m) (hn : 3 ≤ n) {B : Set (CycleOnePointUnionVertex m n)}
    (hB : (cycleOnePointUnion m n).IsBlock B) :
    (cycleOnePointUnion m n).IsCycleBlock B := by
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have : Nonempty (Fin (n - 1)) := ⟨⟨0, by omega⟩⟩
  let e := cycleOnePointUnionIsoAttachGraph m n hn
  let φR := attachCycleRightIso (SimpleGraph.cycleGraph m) 0 n hn
  obtain ⟨hGconn, hKconn, hKcut⟩ := attachCycleRight_connected_and_not_isCutVertex m n hm hn
  have hC : _ := (e.isBlock_image_iff (B := B)).mpr hB
  let ψB : (cycleOnePointUnion m n).induce B ≃g _ :=
    e.induce e.injective.injOn.bijOn_image
  rcases (SimpleGraph.isBlock_attachGraph_iff hGconn hKconn hKcut).mp hC with hR | ⟨B₀, hB₀, hL⟩
  · refine ⟨hB, n, hn, ⟨ψB.trans ((induceSetCongr _ hR).trans φR)⟩⟩
  · obtain rfl := (SimpleGraph.isBlock_cycleGraph_iff hm).mp hB₀
    let φL := (SimpleGraph.attachGraphInlInduceIso (SimpleGraph.cycleGraph m) 0
      ({⟨0, by omega⟩, ⟨n - 2, by omega⟩} : Set (Fin (n - 1)))
      (SimpleGraph.pathGraph (n - 1))
      Set.univ).symm.trans (SimpleGraph.cycleGraph m).induceUnivIso
    refine ⟨hB, m, hm, ⟨ψB.trans ((induceSetCongr _ hL).trans φL)⟩⟩

/-- The two-cycle one-point union `C(m, n)` (`3 ≤ m`, `3 ≤ n`) has `2` blocks. -/
theorem blockCount_cycleOnePointUnion (m n : ℕ) [NeZero m] [NeZero n]
    (hm : 3 ≤ m) (hn : 3 ≤ n) :
    (cycleOnePointUnion m n).blockCount = 2 := by
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have : Nonempty (Fin (n - 1)) := ⟨⟨0, by omega⟩⟩
  let e := cycleOnePointUnionIsoAttachGraph m n hn
  obtain ⟨hGconn, hKconn, hKcut⟩ := attachCycleRight_connected_and_not_isCutVertex m n hm hn
  rw [← e.blockCount_eq, SimpleGraph.blockCount_attachGraph hGconn hKconn hKcut,
    SimpleGraph.blockCount_cycleGraph hm]

/-- For `3 ≤ m` and `3 ≤ n`, `cycleOnePointUnion m n` is an `m`-uniform cactus if and only if
`m = n`. -/
theorem isUniformCactus_cycleOnePointUnion_iff (m n : ℕ) [NeZero m] [NeZero n]
    (hm : 3 ≤ m) (hn : 3 ≤ n) :
    (cycleOnePointUnion m n).IsUniformCactus m ↔ m = n := by
  constructor
  · intro hunif
    have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr (by omega)
    have : Nonempty (Fin (n - 1)) := ⟨⟨0, by omega⟩⟩
    let e := cycleOnePointUnionIsoAttachGraph m n hn
    let φR := attachCycleRightIso (SimpleGraph.cycleGraph m) 0 n hn
    obtain ⟨hGconn, hKconn, hKcut⟩ := attachCycleRight_connected_and_not_isCutVertex m n hm hn
    let C := SimpleGraph.attachRightSet (0 : Fin m) (Fin (n - 1))
    have hCblock : _ :=
      (SimpleGraph.isBlock_attachGraph_iff hGconn hKconn hKcut).mpr (Or.inl rfl)
    have hBblock : (cycleOnePointUnion m n).IsBlock (e.symm '' C) :=
      (e.symm.isBlock_image_iff (B := C)).mpr hCblock
    have hm_eq : (e.symm '' C).ncard = m :=
      SimpleGraph.IsCycleBlock.ncard_eq (hunif.2.2 (e.symm '' C) hBblock)
    have hn_eq : C.ncard = n := SimpleGraph.IsCycleBlock.ncard_eq ⟨φR⟩
    rw [Set.ncard_image_of_injective _ e.symm.injective, hn_eq] at hm_eq
    exact hm_eq.symm
  · rintro rfl
    rw [← (cycleOnePointUnionIsoAttachGraph m m hm).isUniformCactus_iff m]
    exact (SimpleGraph.isUniformCactus_cycleGraph hm).attachGraph
      ⟨attachCycleRightIso (SimpleGraph.cycleGraph m) 0 m hm⟩

/-! ### 2. Cycle-Block Cactus Predicate -/

/-- A simple graph `G` satisfies `HasAllCycleBlocks` if it is connected and every block of `G` is
a cycle block (`G.IsCycleBlock B`). -/
def HasAllCycleBlocks {V : Type*} (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ∀ B : Set V, G.IsBlock B → G.IsCycleBlock B

/-- Definitional unfolding lemma for `HasAllCycleBlocks`. -/
lemma hasAllCycleBlocks_def {V : Type*} (G : SimpleGraph V) :
    HasAllCycleBlocks G = (G.Connected ∧ ∀ B : Set V, G.IsBlock B → G.IsCycleBlock B) := by rfl

/-- Characterization of `HasAllCycleBlocks G`. -/
@[simp, grind =]
lemma hasAllCycleBlocks_iff {V : Type*} {G : SimpleGraph V} :
    HasAllCycleBlocks G ↔ G.Connected ∧ ∀ B : Set V, G.IsBlock B → G.IsCycleBlock B := by
  exact Iff.rfl

/-- Every graph whose blocks are all cycle blocks is a cactus graph. -/
theorem HasAllCycleBlocks.isCactus {V : Type*} {G : SimpleGraph V} (h : HasAllCycleBlocks G) :
    G.IsCactus :=
  SimpleGraph.isCactus_iff.mpr ⟨h.1, fun B hB ↦ Or.inr (Or.inr (h.2 B hB))⟩

/-- Any graph whose blocks are all cycle blocks has at least two vertices. -/
theorem HasAllCycleBlocks.nontrivial {V : Type*} {G : SimpleGraph V} (h : HasAllCycleBlocks G) :
    Nontrivial V := by
  classical
  by_contra hnot
  have : Subsingleton V := not_nontrivial_iff_subsingleton.mp hnot
  have hconn := h.1
  have hB : G.IsBlock (Set.univ : Set V) :=
    SimpleGraph.isBlock_univ_of_forall_not_isCutVertex hconn fun v ↦ by
      rw [SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support]
      rintro ⟨u, -, huv, -⟩
      exact huv (Subsingleton.elim u v)
  have h3 := (h.2 Set.univ hB).three_le_ncard
  have hle : (Set.univ : Set V).ncard ≤ 1 :=
    Set.ncard_le_one_iff_subsingleton.mpr Set.subsingleton_of_subsingleton
  omega

/-- Graph isomorphisms preserve and reflect `HasAllCycleBlocks`. -/
theorem Iso.hasAllCycleBlocks_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) :
    HasAllCycleBlocks H ↔ HasAllCycleBlocks G := by
  refine ⟨fun ⟨hconn, hB⟩ ↦ ⟨e.connected_iff.mpr hconn, fun B hBG ↦ ?_⟩,
    fun ⟨hconn, hB⟩ ↦ ⟨e.connected_iff.mp hconn, fun C hCH ↦ ?_⟩⟩
  · have hBH := (e.isBlock_image_iff (B := B)).mpr hBG
    exact (e.isCycleBlock_image_iff B).mp (hB (e '' B) hBH)
  · have heq : e '' (e.symm '' C) = C := by
      ext y
      simp
    have hBG := (e.symm.isBlock_image_iff (B := C)).mpr hCH
    have hcyc := (e.isCycleBlock_image_iff (e.symm '' C)).mpr (hB (e.symm '' C) hBG)
    rwa [heq] at hcyc

/-- For `3 ≤ m` and `3 ≤ n`, every block of `cycleOnePointUnion m n` is a cycle block. -/
theorem hasAllCycleBlocks_cycleOnePointUnion (m n : ℕ) [NeZero m] [NeZero n]
    (hm : 3 ≤ m) (hn : 3 ≤ n) :
    HasAllCycleBlocks (cycleOnePointUnion m n) :=
  ⟨connected_cycleOnePointUnion m n hm hn,
    fun _ hB ↦ isCycleBlock_of_isBlock_cycleOnePointUnion m n hm hn hB⟩

end Papers.arxiv_2308_10661

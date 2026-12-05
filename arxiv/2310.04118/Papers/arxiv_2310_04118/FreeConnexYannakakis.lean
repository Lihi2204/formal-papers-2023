module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Muñoz, Cristian Riveros, Stijn
   Vansummeren, "Enumeration and updates for conjunctive linear algebra queries through
   expressibility", arXiv:2310.04118, https://arxiv.org/abs/2310.04118, DOI:
   https://doi.org/10.46298/lmcs-22(1:1)2025. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_04118.BagTableEval

import Mathlib.Tactic.Linarith

/-!
# Generic Yannakakis Two-Pass Full Semijoin Reduction on `URAM`

Given any rooted join tree `(T, B', r₀)` on `Fin m` (`m > 0`) in DFS preorder `ord : Fin m → Fin m`
and initial `BagTable`s storing `M_init i x : (Var → ℕ+) → K` (depending only on `B' (ord i)`),
this module constructs a static `URAM` program executing the bottom-up and top-down Yannakakis
semijoin passes in linear time `O(size x + 1)` over any commutative semiring `K`, producing
fully reduced `BagTable`s `M_full i x` where every surviving tuple extends to a globally nonzero
assignment across all `m` bags.
-/

namespace Papers.arxiv_2310_04118

public section

variable {K : Type*} [CommSemiring K]

/-- Bottom-up Yannakakis reduced bag function: keeps `M_init i x ν` iff `ν` on `bag i` extends
to a valuation making every bag in the subtree rooted at `ord i` nonzero. -/
@[expose] public noncomputable def yannakakisBot {m : ℕ} {T : SimpleGraph (Fin m)}
    (hT : T.IsTree) (r₀ : Fin m) (ord ordInv : Fin m → Fin m) (bag : Fin m → Finset Var)
    {I : Type*} (M_init : Fin m → I → (Var → ℕ+) → K)
    (i : Fin m) (x : I) (ν : Var → ℕ+) : K :=
  @ite _ (∃ μ, (∀ z ∈ bag i, μ z = ν z) ∧
      ∀ w ∈ treeDescendants hT r₀ (ord i), M_init (ordInv w) x μ ≠ 0)
    (Classical.propDecidable _) (M_init i x ν) 0

/-- Top-down (fully) Yannakakis reduced bag function: keeps `M_init i x ν` iff `ν` on `bag i`
extends to a valuation making ALL `m` bags nonzero simultaneously. -/
@[expose] public noncomputable def yannakakisFull {m : ℕ} (bag : Fin m → Finset Var)
    {I : Type*} (M_init : Fin m → I → (Var → ℕ+) → K)
    (i : Fin m) (x : I) (ν : Var → ℕ+) : K :=
  @ite _ (∃ μ, (∀ z ∈ bag i, μ z = ν z) ∧ ∀ k : Fin m, M_init k x μ ≠ 0)
    (Classical.propDecidable _) (M_init i x ν) 0

public theorem yannakakisFull_eq {m : ℕ} (bag : Fin m → Finset Var)
    {I : Type*} (M_init : Fin m → I → (Var → ℕ+) → K)
    (i : Fin m) (x : I) (ν : Var → ℕ+) :
    yannakakisFull bag M_init i x ν =
      @ite _ (∃ μ, (∀ z ∈ bag i, μ z = ν z) ∧ ∀ k : Fin m, M_init k x μ ≠ 0)
        (Classical.propDecidable _) (M_init i x ν) 0 := rfl

public theorem yannakakisBot_dependsOnlyOn {m : ℕ} {T : SimpleGraph (Fin m)}
    (hT : T.IsTree) (r₀ : Fin m) (ord ordInv : Fin m → Fin m) (bag : Fin m → Finset Var)
    {I : Type*} {M_init : Fin m → I → (Var → ℕ+) → K}
    (hdep : ∀ i x, DependsOnlyOn (bag i) (M_init i x)) (i : Fin m) (x : I) :
    DependsOnlyOn (bag i) (yannakakisBot hT r₀ ord ordInv bag M_init i x) := by
  classical
  intro ν₁ ν₂ hEq
  dsimp only [yannakakisBot]
  have hiff : (∃ μ, (∀ z ∈ bag i, μ z = ν₁ z) ∧
        ∀ w ∈ treeDescendants hT r₀ (ord i), M_init (ordInv w) x μ ≠ 0) ↔
      (∃ μ, (∀ z ∈ bag i, μ z = ν₂ z) ∧
        ∀ w ∈ treeDescendants hT r₀ (ord i), M_init (ordInv w) x μ ≠ 0) :=
    ⟨fun ⟨μ, h1, h2⟩ => ⟨μ, fun z hz => (h1 z hz).trans (hEq z hz), h2⟩,
      fun ⟨μ, h1, h2⟩ => ⟨μ, fun z hz => (h1 z hz).trans (hEq z hz).symm, h2⟩⟩
  rw [hdep i x ν₁ ν₂ hEq]
  exact if_congr hiff rfl rfl

public theorem yannakakisFull_dependsOnlyOn {m : ℕ} (bag : Fin m → Finset Var)
    {I : Type*} {M_init : Fin m → I → (Var → ℕ+) → K}
    (hdep : ∀ i x, DependsOnlyOn (bag i) (M_init i x)) (i : Fin m) (x : I) :
    DependsOnlyOn (bag i) (yannakakisFull bag M_init i x) := by
  classical
  intro ν₁ ν₂ hEq
  dsimp only [yannakakisFull]
  have hiff : (∃ μ, (∀ z ∈ bag i, μ z = ν₁ z) ∧ ∀ k : Fin m, M_init k x μ ≠ 0) ↔
      (∃ μ, (∀ z ∈ bag i, μ z = ν₂ z) ∧ ∀ k : Fin m, M_init k x μ ≠ 0) :=
    ⟨fun ⟨μ, h1, h2⟩ => ⟨μ, fun z hz => (h1 z hz).trans (hEq z hz), h2⟩,
      fun ⟨μ, h1, h2⟩ => ⟨μ, fun z hz => (h1 z hz).trans (hEq z hz).symm, h2⟩⟩
  rw [hdep i x ν₁ ν₂ hEq]
  exact if_congr hiff rfl rfl

/-- Edge separation across a parent-child edge `(p, v)` in a rooted join tree `T`:
every variable appearing both inside `treeDescendants v` and outside `treeDescendants v`
must belong to `B' v ∩ B' p`. -/
private theorem joinTree_edge_separation {m : ℕ} {B' : Fin m → Finset Var}
    {T : SimpleGraph (Fin m)} (hT_proj : IsJoinTreeOn B' T) (r₀ p v : Fin m)
    (hp_ch : v ∈ treeChildren hT_proj.1 r₀ p)
    {w₁ w₂ : Fin m} (hw₁ : w₁ ∈ treeDescendants hT_proj.1 r₀ v)
    (hw₂ : w₂ ∉ treeDescendants hT_proj.1 r₀ v) {z : Var}
    (hz₁ : z ∈ B' w₁) (hz₂ : z ∈ B' w₂) :
    z ∈ B' v ∩ B' p := by
  have hT := hT_proj.1
  rcases tree_median hT r₀ w₁ w₂ with ⟨med, hm₁, hm₂, hm₁₂⟩
  have hmed_not : med ∉ treeDescendants hT r₀ v := fun hmd => by
    have hv_in_med : v ∈ (treePath hT r₀ med).1.support :=
      (mem_treeDescendants hT r₀ v med).mp hmd
    have hp_med : (treePath hT r₀ med).1 = (treePath hT r₀ w₂).1.takeUntil med hm₂ :=
      congrArg Subtype.val
        (treePath_unique hT ⟨_, (treePath hT r₀ w₂).2.takeUntil hm₂⟩).symm
    rw [hp_med] at hv_in_med
    exact hw₂ ((mem_treeDescendants hT r₀ v w₂).mpr
      (SimpleGraph.Walk.support_takeUntil_subset_support _ hm₂ hv_in_med))
  have hp_path := path_child_eq hT r₀ p v hp_ch
  have hv_in_w1 : v ∈ (treePath hT r₀ w₁).1.support :=
    (mem_treeDescendants hT r₀ v w₁).mp hw₁
  have htake_v : (treePath hT r₀ w₁).1.takeUntil v hv_in_w1 = (treePath hT r₀ v).1 :=
    congrArg Subtype.val (treePath_unique hT ⟨_, (treePath hT r₀ w₁).2.takeUntil hv_in_w1⟩)
  have hmed_in_v : med ∈ (treePath hT r₀ v).1.support := by
    have hspec_t := SimpleGraph.Walk.take_spec (treePath hT r₀ w₁).1 hv_in_w1
    rw [← hspec_t, SimpleGraph.Walk.mem_support_append_iff] at hm₁
    rcases hm₁ with hleft | hright
    · rwa [htake_v] at hleft
    · exfalso; apply hmed_not
      have hdrop := SimpleGraph.Walk.take_spec
        ((treePath hT r₀ w₁).1.dropUntil v hv_in_w1) hright
      have hcomb_p : ((treePath hT r₀ w₁).1.takeUntil v hv_in_w1 |>.append
          (((treePath hT r₀ w₁).1.dropUntil v hv_in_w1).takeUntil med hright)).IsPath := by
        refine SimpleGraph.Walk.IsPath.mk' ?_
        have hwhole : (((treePath hT r₀ w₁).1.takeUntil v hv_in_w1).append
            (((treePath hT r₀ w₁).1.dropUntil v hv_in_w1).takeUntil med hright)).append
            (((treePath hT r₀ w₁).1.dropUntil v hv_in_w1).dropUntil med hright) =
            (treePath hT r₀ w₁).1 := by
          rw [← SimpleGraph.Walk.append_assoc, hdrop, hspec_t]
        have hnod := (treePath hT r₀ w₁).2.support_nodup
        rw [← hwhole, SimpleGraph.Walk.support_append, List.nodup_append] at hnod
        exact hnod.1
      have heq_m := congrArg Subtype.val (treePath_unique hT ⟨_, hcomb_p⟩)
      refine (mem_treeDescendants hT r₀ v med).mpr ?_
      rw [← heq_m, SimpleGraph.Walk.mem_support_append_iff]
      exact Or.inl (SimpleGraph.Walk.end_mem_support _)
  have hmed_ne_v : med ≠ v := fun heq => hmed_not (heq ▸ mem_treeDescendants_self hT r₀ _)
  have hmed_in_p : med ∈ (treePath hT r₀ p).1.support := by
    rw [hp_path, SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hmed_in_v
    exact hmed_in_v.resolve_right hmed_ne_v
  have hmed_to_v : (treePath hT med v).1 =
      ((treePath hT r₀ p).1.dropUntil med hmed_in_p).concat (mem_treeChildren.mp hp_ch).1 := by
    have hnot_v : v ∉ ((treePath hT r₀ p).1.dropUntil med hmed_in_p).support := by
      intro hin
      have hin_p := SimpleGraph.Walk.support_dropUntil_subset_support _ hmed_in_p hin
      have hnod := (treePath hT r₀ v).2.support_nodup
      rw [hp_path, SimpleGraph.Walk.support_concat, List.nodup_append] at hnod
      exact hnod.2.2 v hin_p v (by simp) rfl
    exact congrArg Subtype.val (treePath_unique hT ⟨_,
      ((treePath hT r₀ p).2.dropUntil hmed_in_p).concat hnot_v _⟩).symm
  have hpath_mw1 : (treePath hT med w₁).1 = (treePath hT r₀ w₁).1.dropUntil med hm₁ :=
    congrArg Subtype.val (treePath_unique hT ⟨_, (treePath hT r₀ w₁).2.dropUntil hm₁⟩).symm
  have hv_in_mw1 : v ∈ (treePath hT med w₁).1.support := by
    have hspec_m := SimpleGraph.Walk.take_spec (treePath hT r₀ w₁).1 hm₁
    have htake_m : (treePath hT r₀ w₁).1.takeUntil med hm₁ = (treePath hT r₀ med).1 :=
      congrArg Subtype.val (treePath_unique hT ⟨_, (treePath hT r₀ w₁).2.takeUntil hm₁⟩)
    rw [← hspec_m, SimpleGraph.Walk.mem_support_append_iff, htake_m] at hv_in_w1
    rcases hv_in_w1 with hleft | hright
    · exfalso; exact hmed_not ((mem_treeDescendants hT r₀ v med).mpr hleft)
    · rwa [hpath_mw1]
  have hp_in_mw1 : p ∈ (treePath hT med w₁).1.support := by
    have htake_vm : (treePath hT med w₁).1.takeUntil v hv_in_mw1 = (treePath hT med v).1 :=
      congrArg Subtype.val (treePath_unique hT ⟨_, (treePath hT med w₁).2.takeUntil hv_in_mw1⟩)
    have hp_in_mv : p ∈ (treePath hT med v).1.support := by
      rw [hmed_to_v, SimpleGraph.Walk.support_concat, List.mem_append]
      exact Or.inl (SimpleGraph.Walk.end_mem_support _)
    rw [← htake_vm] at hp_in_mv
    exact SimpleGraph.Walk.support_takeUntil_subset_support _ hv_in_mw1 hp_in_mv
  have htake_w12 : (treePath hT w₁ w₂).1.takeUntil med hm₁₂ = (treePath hT med w₁).1.reverse :=
    congrArg Subtype.val
      ((treePath_unique hT ⟨_, (treePath hT w₁ w₂).2.takeUntil hm₁₂⟩).trans
        (treePath_unique hT ⟨_, (treePath hT med w₁).2.reverse⟩).symm)
  have hv_in_w12 : v ∈ (treePath hT w₁ w₂).1.support :=
    SimpleGraph.Walk.support_takeUntil_subset_support _ hm₁₂
      (by rw [htake_w12, SimpleGraph.Walk.support_reverse, List.mem_reverse]; exact hv_in_mw1)
  have hp_in_w12 : p ∈ (treePath hT w₁ w₂).1.support :=
    SimpleGraph.Walk.support_takeUntil_subset_support _ hm₁₂
      (by rw [htake_w12, SimpleGraph.Walk.support_reverse, List.mem_reverse]; exact hp_in_mw1)
  exact Finset.mem_inter.mpr
    ⟨hT_proj.mem_of_mem_path hz₁ hz₂ (treePath hT w₁ w₂) v hv_in_w12,
      hT_proj.mem_of_mem_path hz₁ hz₂ (treePath hT w₁ w₂) p hp_in_w12⟩

/-- Pass 1 (Bottom-Up) Yannakakis semijoin reduction on a rooted join tree `(T, B', r₀)`. -/
private theorem yannakakisPass1_exists (ops : URAMOps K) {m : ℕ} (hm_pos : 0 < m)
    {B' : Fin m → Finset Var} {T : SimpleGraph (Fin m)} (hT_proj : IsJoinTreeOn B' T)
    (r₀ : Fin m) {I : Type*} (size : I → ℕ)
    (M_init : Fin m → I → (Var → ℕ+) → K)
    (loB nextB_in : ℕ) (initB : Fin m → ℕ)
    (hbk_in : ∀ i : Fin m, loB ≤ initB i ∧
      initB i + dlWidth (varList (B' ((dfsPreorder hT_proj.1 r₀ r₀)[i.val]'(by
        have hlen := dfsPreorder_length hT_proj.1 r₀
        rw [Fintype.card_fin] at hlen; omega)))).length ≤ nextB_in)
    (hdep_in : ∀ (i : Fin m) (x : I),
      DependsOnlyOn (B' ((dfsPreorder hT_proj.1 r₀ r₀)[i.val]'(by
        have hlen := dfsPreorder_length hT_proj.1 r₀
        rw [Fintype.card_fin] at hlen; omega))) (M_init i x)) :
    let pre := dfsPreorder hT_proj.1 r₀ r₀
    have hpre_len : pre.length = m := by
      simpa [pre, Fintype.card_fin] using dfsPreorder_length hT_proj.1 r₀
    let ord : Fin m → Fin m := fun i => pre[i.val]'(by omega)
    let ordInv : Fin m → Fin m := fun v =>
      ⟨pre.idxOf v, lt_of_lt_of_eq (List.idxOf_lt_length_of_mem
        ((mem_dfsPreorder_iff hT_proj.1 r₀ r₀ v).mpr
          (by rw [treeDescendants_root]; exact Finset.mem_univ v))) hpre_len⟩
    let bag : Fin m → Finset Var := fun i => B' (ord i)
    ∃ (prog₁ : URAMStmt) (redB : Fin m → ℕ) (nextB₁ C₁ : ℕ),
      prog₁.Valid ops ∧ nextB_in ≤ nextB₁ ∧
      (∀ i : Fin m, loB ≤ redB i ∧ redB i + dlWidth (varList (bag i)).length ≤ nextB₁) ∧
      ∀ (x : I) (σ : URAMState K),
        (∀ i : Fin m, BagTable (initB i) (bag i) (M_init i x) σ) →
        (∀ i : Fin m, ∀ hrep : DLRep (initB i) 0 (varList (bag i)).length
            (fun _ v => M_init i x (extendFrom (bag i) v)) σ,
          (hrep.buckets Fin.elim0).length ≤ size x) →
        (∀ b ≥ nextB_in, ∀ a, σ.nMem b a = 0 ∧ σ.kMem b a = 0) →
        ∃ σ' t, URAMExec ops prog₁ σ σ' t ∧ t ≤ C₁ * (size x + 1) ∧
          (∀ i : Fin m, BagTable (redB i) (bag i)
            (yannakakisBot hT_proj.1 r₀ ord ordInv bag M_init i x) σ') ∧
          (∀ i : Fin m, ∀ hrep : DLRep (redB i) 0 (varList (bag i)).length
              (fun _ v =>
                yannakakisBot hT_proj.1 r₀ ord ordInv bag M_init i x (extendFrom (bag i) v)) σ',
            (hrep.buckets Fin.elim0).length ≤ size x) ∧
          (∀ b ≥ nextB₁, ∀ a, σ'.nMem b a = 0 ∧ σ'.kMem b a = 0) := by
  classical
  intro pre hpre_len ord ordInv bag
  have hT := hT_proj.1
  have hpre_nd : pre.Nodup := dfsPreorder_nodup hT r₀ r₀
  have hord_inv : ∀ v, ord (ordInv v) = v := fun v => List.getElem_idxOf _
  have hinv_ord : ∀ i, ordInv (ord i) = i := fun i =>
    Fin.ext (hpre_nd.idxOf_getElem i.val (by omega))
  let M_red := yannakakisBot hT r₀ ord ordInv bag M_init
  have hM_red_dep : ∀ i x, DependsOnlyOn (bag i) (M_red i x) :=
    yannakakisBot_dependsOnlyOn hT r₀ ord ordInv bag hdep_in
  have hpass1 : ∃ (prog₁ : URAMStmt) (redB : Fin m → ℕ) (nextB₁ C₁ : ℕ),
      prog₁.Valid ops ∧ nextB_in ≤ nextB₁ ∧
      (∀ i : Fin m, loB ≤ redB i ∧ redB i + dlWidth (varList (bag i)).length ≤ nextB₁) ∧
      ∀ (x : I) (σ : URAMState K),
        (∀ i : Fin m, BagTable (initB i) (bag i) (M_init i x) σ) →
        (∀ i : Fin m, ∀ hrep : DLRep (initB i) 0 (varList (bag i)).length
            (fun _ v => M_init i x (extendFrom (bag i) v)) σ,
          (hrep.buckets Fin.elim0).length ≤ size x) →
        (∀ b ≥ nextB_in, ∀ a, σ.nMem b a = 0 ∧ σ.kMem b a = 0) →
        ∃ σ' t, URAMExec ops prog₁ σ σ' t ∧ t ≤ C₁ * (size x + 1) ∧
          (∀ i : Fin m, BagTable (redB i) (bag i) (M_red i x) σ') ∧
          (∀ i : Fin m, ∀ hrep : DLRep (redB i) 0 (varList (bag i)).length
              (fun _ v => M_red i x (extendFrom (bag i) v)) σ',
            (hrep.buckets Fin.elim0).length ≤ size x) ∧
          (∀ b ≥ nextB₁, ∀ a, σ'.nMem b a = 0 ∧ σ'.kMem b a = 0) := by
    have hdown : ∀ (d : ℕ) (hd : d ≤ m),
        ∃ (prog : URAMStmt) (redB : ∀ i : Fin m, m - d ≤ i.val → ℕ) (nextB C : ℕ),
          prog.Valid ops ∧ nextB_in ≤ nextB ∧
          (∀ (i : Fin m) (hi : m - d ≤ i.val), loB ≤ redB i hi ∧
            redB i hi + dlWidth (varList (bag i)).length ≤ nextB) ∧
          ∀ (x : I) (σ : URAMState K),
            (∀ i : Fin m, BagTable (initB i) (bag i) (M_init i x) σ) →
            (∀ i : Fin m, ∀ hrep : DLRep (initB i) 0 (varList (bag i)).length
                (fun _ v => M_init i x (extendFrom (bag i) v)) σ,
              (hrep.buckets Fin.elim0).length ≤ size x) →
            (∀ b ≥ nextB_in, ∀ a, σ.nMem b a = 0 ∧ σ.kMem b a = 0) →
            ∃ σ' t, URAMExec ops prog σ σ' t ∧ t ≤ C * (size x + 1) ∧
              (∀ (i : Fin m) (hi : m - d ≤ i.val), BagTable (redB i hi) (bag i) (M_red i x) σ') ∧
              (∀ (i : Fin m) (hi : m - d ≤ i.val),
                ∀ hrep : DLRep (redB i hi) 0 (varList (bag i)).length
                  (fun _ v => M_red i x (extendFrom (bag i) v)) σ',
                (hrep.buckets Fin.elim0).length ≤ size x) ∧
              (∀ b < nextB_in, σ'.nMem b = σ.nMem b ∧ σ'.kMem b = σ.kMem b) ∧
              (∀ b ≥ nextB, ∀ a, σ'.nMem b a = 0 ∧ σ'.kMem b a = 0) := by
      intro d; induction d with
      | zero =>
        intro _
        exact ⟨.skip, fun i hi => absurd hi (by omega), nextB_in, 0, trivial, le_rfl,
          fun i hi => absurd hi (by omega), fun _ σ _ _ hz => ⟨σ, 0, .skip σ, by simp,
            fun i hi => absurd hi (by omega), fun i hi => absurd hi (by omega),
            fun _ _ => ⟨rfl, rfl⟩, hz⟩⟩
      | succ d ih =>
        intro hd
        rcases ih (by omega) with ⟨prog_p, redB_p, nextB_p, C_p, hval_p, hle_p, hbk_p, hspec_p⟩
        let i₀ : Fin m := ⟨m - (d + 1), by omega⟩
        have hch_gt : ∀ v ∈ treeChildren hT r₀ (ord i₀), m - d ≤ (ordInv v).val := by
          intro v hv
          have hv_ne : v ≠ ord i₀ := (T.ne_of_adj (mem_treeChildren.mp hv).1).symm
          have hlt := dfsPreorder_idxOf_lt hT r₀ r₀ (ord i₀) v
            (by rw [treeDescendants_root]; exact Finset.mem_univ _)
            ((mem_treeDescendants_iff hT r₀ (ord i₀) v).mpr
              (Or.inr ⟨v, hv, mem_treeDescendants_self hT r₀ v⟩))
            hv_ne
          have h1 : (dfsPreorder hT r₀ r₀).idxOf (ord i₀) = m - (d + 1) :=
            congrArg Fin.val (hinv_ord i₀)
          dsimp only [ordInv, pre]
          omega
        let M_acc : List (Fin m) → I → (Var → ℕ+) → K := fun vs x ν =>
          if (∀ v ∈ vs, ∃ μ, (∀ z ∈ bag i₀ ∩ B' v, μ z = ν z) ∧ M_red (ordInv v) x μ ≠ 0) then
            M_init i₀ x ν
          else 0
        have hfold_ch : ∀ (vs : List (Fin m)),
            (∀ v ∈ vs, v ∈ treeChildren hT r₀ (ord i₀)) →
            ∃ (prog_f : URAMStmt) (curB nextB_f C_f : ℕ),
              prog_f.Valid ops ∧ nextB_p ≤ nextB_f ∧
              loB ≤ curB ∧ curB + dlWidth (varList (bag i₀)).length ≤ nextB_f ∧
              ∀ (x : I) (σ : URAMState K),
                BagTable (initB i₀) (bag i₀) (M_init i₀ x) σ →
                (∀ hrep : DLRep (initB i₀) 0 (varList (bag i₀)).length
                    (fun _ v => M_init i₀ x (extendFrom (bag i₀) v)) σ,
                  (hrep.buckets Fin.elim0).length ≤ size x) →
                (∀ (j : Fin m) (hj : m - d ≤ j.val),
                  BagTable (redB_p j hj) (bag j) (M_red j x) σ) →
                (∀ (j : Fin m) (hj : m - d ≤ j.val),
                  ∀ hrep : DLRep (redB_p j hj) 0 (varList (bag j)).length
                    (fun _ v => M_red j x (extendFrom (bag j) v)) σ,
                  (hrep.buckets Fin.elim0).length ≤ size x) →
                (∀ b ≥ nextB_p, ∀ a, σ.nMem b a = 0 ∧ σ.kMem b a = 0) →
                ∃ σ' t, URAMExec ops prog_f σ σ' t ∧ t ≤ C_f * (size x + 1) ∧
                  BagTable curB (bag i₀) (M_acc vs x) σ' ∧
                  (∀ hrep : DLRep curB 0 (varList (bag i₀)).length
                      (fun _ v => M_acc vs x (extendFrom (bag i₀) v)) σ',
                    (hrep.buckets Fin.elim0).length ≤ size x) ∧
                  (∀ b < nextB_p, σ'.nMem b = σ.nMem b ∧ σ'.kMem b = σ.kMem b) ∧
                  (∀ b ≥ nextB_f, ∀ a, σ'.nMem b a = 0 ∧ σ'.kMem b a = 0) := by
          intro vs; induction vs with
          | nil =>
            intro _
            refine ⟨.skip, initB i₀, nextB_p, 0, trivial, le_rfl, (hbk_in i₀).1,
              le_trans (hbk_in i₀).2 hle_p, fun x σ hbi hci _ _ hz => ?_⟩
            have hnil : M_acc [] x = M_init i₀ x := funext fun ν => by simp [M_acc]
            rw [hnil]
            exact ⟨σ, 0, .skip σ, by simp, hbi, hci, fun _ _ => ⟨rfl, rfl⟩, hz⟩
          | cons v rest ih_v =>
            intro hv_all
            have hv_ch : v ∈ treeChildren hT r₀ (ord i₀) := hv_all v List.mem_cons_self
            rcases ih_v (fun w hw => hv_all w (List.mem_cons_of_mem _ hw)) with
              ⟨prog_r, curB_r, nextB_r, C_r, hval_r, hle_r, hlo_r, hhi_r, hspec_r⟩
            let jv := ordInv v
            have hjv_ge : m - d ≤ jv.val := hch_gt v hv_ch
            have hbag_jv : bag jv = B' v := by dsimp only [bag, jv]; rw [hord_inv]
            let S_iv := bag i₀ ∩ bag jv
            let indB := nextB_r
            let nextB_ind := indB + dlWidth (varList S_iv).length
            let dstB := nextB_ind
            let nextB_new := dstB + dlWidth (varList (bag i₀)).length
            let prog_ind := bagProjectIndProg (redB_p jv hjv_ge) indB
              (Finset.inter_subset_right : S_iv ⊆ bag jv)
            let prog_join := bagGuardedJoinProg curB_r indB dstB
              (Finset.inter_subset_left : S_iv ⊆ bag i₀)
            let C_ind := (varList (bag jv)).length + 8 * (varList S_iv).length + 38 + 4
            let C_join := 9 * (varList (bag i₀)).length + 7 * (varList S_iv).length + 48 + 3
            refine ⟨URAMStmt.seqList [prog_r, prog_ind, prog_join], dstB, nextB_new,
              C_r + C_ind + C_join,
              URAMStmt.seqList_valid ops (fun s hs => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
                rcases hs with rfl | rfl | rfl
                · exact hval_r
                · exact bagProjectIndProg_valid ops _ _ _
                · exact bagGuardedJoinProg_valid ops _ _ _ _),
              by omega, by have := (hbk_p jv hjv_ge).1; have := (hbk_p jv hjv_ge).2; omega, le_rfl,
              fun x σ hbi hci hred hredC hz => ?_⟩
            rcases hspec_r x σ hbi hci hred hredC hz with
              ⟨σ₁, t₁, hex₁, ht₁, hbt₁, hcard₁, hlo₁, hhi₁⟩
            have hred₁ : BagTable (redB_p jv hjv_ge) (bag jv) (M_red jv x) σ₁ :=
              (hred jv hjv_ge).frame fun b _ hb2 =>
                hlo₁ b (lt_of_lt_of_le hb2 (hbk_p jv hjv_ge).2)
            have hredC₁ : ∀ hrep : DLRep (redB_p jv hjv_ge) 0 (varList (bag jv)).length
                (fun _ w => M_red jv x (extendFrom (bag jv) w)) σ₁,
                (hrep.buckets Fin.elim0).length ≤ size x := fun hrep =>
              hredC jv hjv_ge (hrep.frame fun b _ hb2 =>
                hlo₁ b (lt_of_lt_of_le hb2 (hbk_p jv hjv_ge).2))
            rcases bagProjectIndProg_exec ops (Finset.inter_subset_right : S_iv ⊆ bag jv)
                (Or.inl (le_trans (hbk_p jv hjv_ge).2 hle_r)) (hM_red_dep jv x)
                hred₁ hredC₁ (fun b hb1 _ a => hhi₁ b hb1 a) with
              ⟨σ₂, t₂, hex₂, ht₂, hbt₂, _, hfr₂⟩
            have hbt₁_₂ : BagTable curB_r (bag i₀) (M_acc rest x) σ₂ :=
              hbt₁.frame fun b _ hb2 => hfr₂ b (Or.inl (lt_of_lt_of_le hb2 hhi_r))
            have hcard₁_₂ : ∀ hrep : DLRep curB_r 0 (varList (bag i₀)).length
                (fun _ w => M_acc rest x (extendFrom (bag i₀) w)) σ₂,
                (hrep.buckets Fin.elim0).length ≤ size x := fun hrep =>
              hcard₁ (hrep.frame fun b _ hb2 => hfr₂ b (Or.inl (lt_of_lt_of_le hb2 hhi_r)))
            have hdep_ind : DependsOnlyOn S_iv (fun ν =>
                if ∃ μ, (∀ z ∈ S_iv, μ z = ν z) ∧ M_red jv x μ ≠ 0 then (1 : K) else 0) := by
              intro ν₁ ν₂ hEq
              have hiff : (∃ μ, (∀ z ∈ S_iv, μ z = ν₁ z) ∧ M_red jv x μ ≠ 0) ↔
                  (∃ μ, (∀ z ∈ S_iv, μ z = ν₂ z) ∧ M_red jv x μ ≠ 0) :=
                ⟨fun ⟨μ, h1, h2⟩ => ⟨μ, fun z hz => (h1 z hz).trans (hEq z hz), h2⟩,
                  fun ⟨μ, h1, h2⟩ => ⟨μ, fun z hz => (h1 z hz).trans (hEq z hz).symm, h2⟩⟩
              exact if_congr hiff rfl rfl
            have hzero_dst : ∀ b, dstB ≤ b → b < dstB + dlWidth (varList (bag i₀)).length →
                ∀ a, σ₂.nMem b a = 0 ∧ σ₂.kMem b a = 0 := fun b hb1 _ a => by
              have h2 := hfr₂ b (Or.inr hb1); rw [h2.1, h2.2]; exact hhi₁ b (by omega) a
            rcases bagGuardedJoinProg_exec ops (Finset.inter_subset_left : S_iv ⊆ bag i₀)
                (Or.inl (by omega)) (Or.inl le_rfl) hdep_ind hbt₁_₂ hbt₂ hcard₁_₂ hzero_dst with
              ⟨σ₃, t₃, hex₃, ht₃, hbt₃, hcard₃, hfr₃⟩
            have hM_step : (fun ν => M_acc rest x ν *
                  (if ∃ μ, (∀ z ∈ S_iv, μ z = ν z) ∧ M_red jv x μ ≠ 0 then (1 : K) else 0)) =
                M_acc (v :: rest) x := by
              funext ν
              dsimp only [M_acc]
              have hhead : (∃ μ, (∀ z ∈ S_iv, μ z = ν z) ∧ M_red jv x μ ≠ 0) ↔
                  (∃ μ, (∀ z ∈ bag i₀ ∩ B' v, μ z = ν z) ∧ M_red (ordInv v) x μ ≠ 0) := by
                simp only [S_iv, hbag_jv, jv]
              by_cases h1 : ∀ w ∈ rest,
                  ∃ μ, (∀ z ∈ bag i₀ ∩ B' w, μ z = ν z) ∧ M_red (ordInv w) x μ ≠ 0
              · by_cases h2 : ∃ μ, (∀ z ∈ S_iv, μ z = ν z) ∧ M_red jv x μ ≠ 0
                · have h3 : ∀ w ∈ v :: rest,
                      ∃ μ, (∀ z ∈ bag i₀ ∩ B' w, μ z = ν z) ∧ M_red (ordInv w) x μ ≠ 0 :=
                    List.forall_mem_cons.mpr ⟨hhead.mp h2, h1⟩
                  split_ifs; exact mul_one _
                · have h3 : ¬∀ w ∈ v :: rest,
                      ∃ μ, (∀ z ∈ bag i₀ ∩ B' w, μ z = ν z) ∧ M_red (ordInv w) x μ ≠ 0 :=
                    fun h => h2 (hhead.mpr (List.forall_mem_cons.mp h).1)
                  split_ifs; exact mul_zero _
              · have h3 : ¬∀ w ∈ v :: rest,
                    ∃ μ, (∀ z ∈ bag i₀ ∩ B' w, μ z = ν z) ∧ M_red (ordInv w) x μ ≠ 0 :=
                  fun h => h1 (List.forall_mem_cons.mp h).2
                split_ifs <;> exact zero_mul _
            have hbt₃' : BagTable dstB (bag i₀) (M_acc (v :: rest) x) σ₃ := by
              rw [← hM_step]; exact hbt₃
            have hcard₃' : ∀ hrep : DLRep dstB 0 (varList (bag i₀)).length
                (fun _ w => M_acc (v :: rest) x (extendFrom (bag i₀) w)) σ₃,
                (hrep.buckets Fin.elim0).length ≤ size x := by
              intro hrep
              have hrep_eq : (fun (_ : Fin 0 → ℕ+) (w : Fin (varList (bag i₀)).length → ℕ+) =>
                  M_acc rest x (extendFrom (bag i₀) w) *
                    (if ∃ μ, (∀ z ∈ S_iv, μ z = extendFrom (bag i₀) w z) ∧ M_red jv x μ ≠ 0
                      then (1 : K) else 0)) =
                  (fun _ w => M_acc (v :: rest) x (extendFrom (bag i₀) w)) :=
                funext fun _ => funext fun w => congrFun hM_step (extendFrom (bag i₀) w)
              revert hrep; rw [← hrep_eq]; exact hcard₃
            refine ⟨σ₃, t₁ + (t₂ + t₃), .seq hex₁ (.seq hex₂ hex₃), ?_, hbt₃', hcard₃',
              fun b hb => ?_, fun b hb a => ?_⟩
            · have h2' : t₂ ≤ C_ind * (size x + 1) := by dsimp only [C_ind]; nlinarith
              have h3' : t₃ ≤ C_join * (size x + 1) := by dsimp only [C_join]; nlinarith
              nlinarith
            · have h3 := hfr₃ b (Or.inl (by omega))
              have h2 := hfr₂ b (Or.inl (by omega))
              have h1 := hlo₁ b hb
              exact ⟨h3.1.trans (h2.1.trans h1.1), h3.2.trans (h2.2.trans h1.2)⟩
            · have h3 := hfr₃ b (Or.inr hb)
              have h2 := hfr₂ b (Or.inr (by
                dsimp only [nextB_new, dstB, nextB_ind, indB, S_iv] at hb ⊢; omega))
              rw [h3.1, h3.2, h2.1, h2.2]
              exact hhi₁ b (by dsimp only [nextB_new, dstB, nextB_ind, indB, S_iv] at hb ⊢; omega) a
        rcases hfold_ch (treeChildren hT r₀ (ord i₀)).toList
            (fun v hv => Finset.mem_toList.mp hv) with
          ⟨prog_f, curB, nextB_f, C_f, hval_f, hle_f, hlo_f, hhi_f, hspec_f⟩
        have hM_red_eq : ∀ x, M_acc (treeChildren hT r₀ (ord i₀)).toList x = M_red i₀ x := by
          intro x; funext ν
          dsimp only [M_acc]
          change (if ∀ v ∈ (treeChildren hT r₀ (ord i₀)).toList,
              ∃ μ, (∀ z ∈ bag i₀ ∩ B' v, μ z = ν z) ∧ M_red (ordInv v) x μ ≠ 0 then
              M_init i₀ x ν else 0) =
            if ∃ μ, (∀ z ∈ bag i₀, μ z = ν z) ∧
              ∀ w ∈ treeDescendants hT r₀ (ord i₀), M_init (ordInv w) x μ ≠ 0 then
              M_init i₀ x ν else 0
          by_cases h0 : M_init i₀ x ν = 0
          · simp [h0]
          · have hiff : (∀ v ∈ (treeChildren hT r₀ (ord i₀)).toList,
                ∃ μ, (∀ z ∈ bag i₀ ∩ B' v, μ z = ν z) ∧ M_red (ordInv v) x μ ≠ 0) ↔
                (∃ μ, (∀ z ∈ bag i₀, μ z = ν z) ∧
                  ∀ w ∈ treeDescendants hT r₀ (ord i₀), M_init (ordInv w) x μ ≠ 0) := by
              constructor
              · intro hall
                have hex_v : ∀ v (hv : v ∈ treeChildren hT r₀ (ord i₀)),
                    ∃ μ, (∀ z ∈ bag i₀ ∩ B' v, μ z = ν z) ∧
                      ∀ w ∈ treeDescendants hT r₀ v, M_init (ordInv w) x μ ≠ 0 := by
                  intro v hv
                  rcases hall v (Finset.mem_toList.mpr hv) with ⟨μ₁, hμ₁_eq, hμ₁_ne⟩
                  dsimp only [M_red, yannakakisBot] at hμ₁_ne
                  split_ifs at hμ₁_ne with hμ₂
                  · rcases hμ₂ with ⟨μ₂, hμ₂_eq, hμ₂_all⟩
                    refine ⟨μ₂, fun z hz => ?_, fun w hw => by
                      rw [hord_inv v] at hμ₂_all; exact hμ₂_all w hw⟩
                    have hz_v : z ∈ bag (ordInv v) := by
                      dsimp only [bag]; rw [hord_inv]; exact (Finset.mem_inter.mp hz).2
                    exact (hμ₂_eq z hz_v).trans (hμ₁_eq z hz)
                  · exact absurd rfl hμ₁_ne
                let hsep := joinTree_rooted_separation hT_proj r₀ (ord i₀)
                let μ_glue : Var → ℕ+ := fun z =>
                  if hz : z ∈ bag i₀ then ν z
                  else if hchild : ∃ v : Fin m, ∃ hv : v ∈ treeChildren hT r₀ (ord i₀),
                      ∃ w ∈ treeDescendants hT r₀ v, z ∈ B' w then
                    (hex_v hchild.choose hchild.choose_spec.choose).choose z
                  else 1
                refine ⟨μ_glue, fun z hz => by dsimp only [μ_glue]; simp only [hz, ↓reduceDIte],
                  fun w hw => ?_⟩
                rcases (mem_treeDescendants_iff hT r₀ (ord i₀) w).mp hw with rfl | ⟨v, hv, hwv⟩
                · rw [hinv_ord i₀]
                  rwa [hdep_in i₀ x μ_glue ν fun z hz => by
                    change z ∈ bag i₀ at hz; dsimp only [μ_glue]; simp only [hz, ↓reduceDIte]]
                · let μ_v := (hex_v v hv).choose
                  have hμ_v_spec := (hex_v v hv).choose_spec
                  have hagree : ∀ z ∈ bag (ordInv w), μ_glue z = μ_v z := by
                    intro z hz
                    have hzw : z ∈ B' w := by dsimp only [bag] at hz; rwa [hord_inv] at hz
                    dsimp only [μ_glue]
                    split_ifs with hzi hch
                    · exact (hμ_v_spec.1 z
                        (Finset.mem_inter.mpr ⟨hzi, hsep.1 v hv w hwv z hzi hzw⟩)).symm
                    · have hv_eq : hch.choose = v := by
                        by_contra hne
                        rcases hch.choose_spec with ⟨hvc, w', hw', hzw'⟩
                        exact hzi (hsep.2 hch.choose hvc v hv hne w' hw' w hwv z hzw' hzw)
                      have hμ_eq : ∀ (v' : Fin m) (hv' : v' ∈ treeChildren hT r₀ (ord i₀)),
                          v' = v → (hex_v v' hv').choose = μ_v := by
                        rintro _ _ rfl; rfl
                      exact congrFun (hμ_eq hch.choose hch.choose_spec.choose hv_eq) z
                    · exact absurd ⟨v, hv, w, hwv, hzw⟩ hch
                  rw [hdep_in (ordInv w) x μ_glue μ_v hagree]
                  exact hμ_v_spec.2 w hwv
              · rintro ⟨μ, hμ_eq, hμ_all⟩ v hv
                have hv_ch := Finset.mem_toList.mp hv
                refine ⟨μ, fun z hz => hμ_eq z (Finset.mem_inter.mp hz).1, ?_⟩
                dsimp only [M_red, yannakakisBot]
                have hex_r : ∃ μ', (∀ z ∈ bag (ordInv v), μ' z = μ z) ∧
                    ∀ w ∈ treeDescendants hT r₀ (ord (ordInv v)), M_init (ordInv w) x μ' ≠ 0 :=
                  ⟨μ, fun _ _ => rfl, fun w hw => by
                    rw [hord_inv] at hw
                    exact hμ_all w ((mem_treeDescendants_iff hT r₀ (ord i₀) w).mpr
                      (Or.inr ⟨v, hv_ch, hw⟩))⟩
                simp only [hex_r, ↓reduceIte]
                exact hμ_all v ((mem_treeDescendants_iff hT r₀ (ord i₀) v).mpr
                  (Or.inr ⟨v, hv_ch, mem_treeDescendants_self hT r₀ v⟩))
            exact if_congr hiff rfl rfl
        let redB' : ∀ i : Fin m, m - (d + 1) ≤ i.val → ℕ := fun i hi =>
          if hge : m - d ≤ i.val then redB_p i hge else curB
        refine ⟨.seq prog_p prog_f, redB', nextB_f, C_p + C_f, ⟨hval_p, hval_f⟩,
          le_trans hle_p hle_f, fun i hi => ?_, fun x σ hbi hci hz => ?_⟩
        · dsimp only [redB']; split_ifs with hge
          · exact ⟨(hbk_p i hge).1, le_trans (hbk_p i hge).2 hle_f⟩
          · have hi_eq : i = i₀ := Fin.ext (by dsimp [i₀]; omega)
            rw [hi_eq]; exact ⟨hlo_f, hhi_f⟩
        · rcases hspec_p x σ hbi hci hz with ⟨σ₁, t₁, hex₁, ht₁, hred₁, hredC₁, hlo₁, hhi₁⟩
          have hbi₁ : BagTable (initB i₀) (bag i₀) (M_init i₀ x) σ₁ :=
            (hbi i₀).frame fun b _ hb2 => hlo₁ b (lt_of_lt_of_le hb2 (hbk_in i₀).2)
          have hci₁ : ∀ hrep : DLRep (initB i₀) 0 (varList (bag i₀)).length
              (fun _ v => M_init i₀ x (extendFrom (bag i₀) v)) σ₁,
              (hrep.buckets Fin.elim0).length ≤ size x := fun hrep =>
            hci i₀ (hrep.frame fun b _ hb2 => hlo₁ b (lt_of_lt_of_le hb2 (hbk_in i₀).2))
          rcases hspec_f x σ₁ hbi₁ hci₁ hred₁ hredC₁ hhi₁ with
            ⟨σ₂, t₂, hex₂, ht₂, hbt₂, hcard₂, hlo₂, hhi₂⟩
          rw [hM_red_eq x] at hbt₂ hcard₂
          refine ⟨σ₂, t₁ + t₂, .seq hex₁ hex₂, by nlinarith, fun i hi => ?_, fun i hi => ?_,
            fun b hb => ?_, hhi₂⟩
          · dsimp only [redB']; split_ifs with hge
            · exact (hred₁ i hge).frame fun b _ hb2 =>
                hlo₂ b (lt_of_lt_of_le hb2 (hbk_p i hge).2)
            · have hi_eq : i = i₀ := Fin.ext (by dsimp [i₀]; omega)
              rw [hi_eq]; exact hbt₂
          · intro hrep
            by_cases hge : m - d ≤ i.val
            · have hb_eq : redB' i hi = redB_p i hge := by
                simp only [redB', hge, ↓reduceDIte]
              revert hrep; rw [hb_eq]; intro hrep
              exact hredC₁ i hge (hrep.frame fun b _ hb2 =>
                hlo₂ b (lt_of_lt_of_le hb2 (hbk_p i hge).2))
            · have hb_eq : redB' i hi = curB := by
                simp only [redB', hge, ↓reduceDIte]
              have hi_eq : i = i₀ := Fin.ext (by dsimp [i₀]; omega)
              revert hrep; rw [hb_eq, hi_eq]; exact hcard₂
          · have h2 := hlo₂ b (lt_of_lt_of_le hb hle_p)
            have h1 := hlo₁ b hb
            exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
    rcases hdown m le_rfl with ⟨prog₁, redB_raw, nextB₁, C₁, hval₁, hle₁, hbk₁, hspec₁⟩
    exact ⟨prog₁, fun i => redB_raw i (by omega), nextB₁, C₁, hval₁, hle₁,
      fun i => hbk₁ i (by omega), fun x σ h1 h2 h3 =>
        let ⟨σ', t, hex, ht, hb, hc, _, hhi⟩ := hspec₁ x σ h1 h2 h3
        ⟨σ', t, hex, ht, fun i => hb i (by omega), fun i => hc i (by omega), hhi⟩⟩
  exact hpass1

/-- Pass 2 (Top-Down) Yannakakis semijoin reduction on a rooted join tree `(T, B', r₀)`. -/
private theorem yannakakisPass2_exists (ops : URAMOps K) {m : ℕ} (hm_pos : 0 < m)
    {B' : Fin m → Finset Var} {T : SimpleGraph (Fin m)} (hT_proj : IsJoinTreeOn B' T)
    (r₀ : Fin m) {I : Type*} (size : I → ℕ)
    (M_init : Fin m → I → (Var → ℕ+) → K)
    (loB nextB₁ : ℕ) (redB : Fin m → ℕ)
    (hbk₁ : ∀ i : Fin m, loB ≤ redB i ∧
      redB i + dlWidth (varList (B' ((dfsPreorder hT_proj.1 r₀ r₀)[i.val]'(by
        have hlen := dfsPreorder_length hT_proj.1 r₀
        rw [Fintype.card_fin] at hlen; omega)))).length ≤ nextB₁)
    (hdep_in : ∀ (i : Fin m) (x : I),
      DependsOnlyOn (B' ((dfsPreorder hT_proj.1 r₀ r₀)[i.val]'(by
        have hlen := dfsPreorder_length hT_proj.1 r₀
        rw [Fintype.card_fin] at hlen; omega))) (M_init i x)) :
    let pre := dfsPreorder hT_proj.1 r₀ r₀
    have hpre_len : pre.length = m := by
      simpa [pre, Fintype.card_fin] using dfsPreorder_length hT_proj.1 r₀
    let ord : Fin m → Fin m := fun i => pre[i.val]'(by omega)
    let ordInv : Fin m → Fin m := fun v =>
      ⟨pre.idxOf v, lt_of_lt_of_eq (List.idxOf_lt_length_of_mem
        ((mem_dfsPreorder_iff hT_proj.1 r₀ r₀ v).mpr
          (by rw [treeDescendants_root]; exact Finset.mem_univ v))) hpre_len⟩
    let bag : Fin m → Finset Var := fun i => B' (ord i)
    ∃ (prog₂ : URAMStmt) (fullB : Fin m → ℕ) (nextB₂ C₂ : ℕ),
      prog₂.Valid ops ∧ nextB₁ ≤ nextB₂ ∧
      (∀ i : Fin m, loB ≤ fullB i ∧ fullB i + dlWidth (varList (bag i)).length ≤ nextB₂) ∧
      ∀ (x : I) (σ : URAMState K),
        (∀ i : Fin m, BagTable (redB i) (bag i)
          (yannakakisBot hT_proj.1 r₀ ord ordInv bag M_init i x) σ) →
        (∀ i : Fin m, ∀ hrep : DLRep (redB i) 0 (varList (bag i)).length
            (fun _ v =>
              yannakakisBot hT_proj.1 r₀ ord ordInv bag M_init i x (extendFrom (bag i) v)) σ,
          (hrep.buckets Fin.elim0).length ≤ size x) →
        (∀ b ≥ nextB₁, ∀ a, σ.nMem b a = 0 ∧ σ.kMem b a = 0) →
        ∃ σ' t, URAMExec ops prog₂ σ σ' t ∧ t ≤ C₂ * (size x + 1) ∧
          (∀ i : Fin m, BagTable (fullB i) (bag i) (yannakakisFull bag M_init i x) σ') ∧
          (∀ i : Fin m, ∀ hrep : DLRep (fullB i) 0 (varList (bag i)).length
              (fun _ v => yannakakisFull bag M_init i x (extendFrom (bag i) v)) σ',
            (hrep.buckets Fin.elim0).length ≤ size x) ∧
          (∀ b ≥ nextB₂, ∀ a, σ'.nMem b a = 0 ∧ σ'.kMem b a = 0) := by
  classical
  intro pre hpre_len ord ordInv bag
  have hT := hT_proj.1
  have hpre_nd : pre.Nodup := dfsPreorder_nodup hT r₀ r₀
  have hord_inv : ∀ v, ord (ordInv v) = v := fun v => List.getElem_idxOf _
  have hinv_ord : ∀ i, ordInv (ord i) = i := fun i =>
    Fin.ext (hpre_nd.idxOf_getElem i.val (by omega))
  have hord_zero : ord ⟨0, hm_pos⟩ = r₀ := by
    have hh := dfsPreorder_head hT r₀ r₀
    have hget : pre.head? = some (pre[0]'(by omega)) := by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
    rw [hget] at hh
    exact Option.some.inj hh
  have hord_ne_r₀ : ∀ i : Fin m, i.val > 0 → ord i ≠ r₀ := fun i hi heq => by
    have h0 : i.val = 0 := congrArg Fin.val (show i = ⟨0, hm_pos⟩ by
      rw [← hinv_ord i, heq, ← hord_zero, hinv_ord])
    omega
  let M_red := yannakakisBot hT r₀ ord ordInv bag M_init
  let M_full := yannakakisFull bag M_init
  have hM_full_dep : ∀ i x, DependsOnlyOn (bag i) (M_full i x) :=
    yannakakisFull_dependsOnlyOn bag hdep_in
  have hup : ∀ (k : ℕ) (hk : k ≤ m),
      ∃ (prog : URAMStmt) (fullB : Fin k → ℕ) (nextB C : ℕ),
        prog.Valid ops ∧ nextB₁ ≤ nextB ∧
        (∀ i : Fin k, loB ≤ fullB i ∧
          fullB i + dlWidth (varList (bag ⟨i.val, lt_of_lt_of_le i.isLt hk⟩)).length ≤ nextB) ∧
        ∀ (x : I) (σ : URAMState K),
          (∀ i : Fin m, BagTable (redB i) (bag i) (M_red i x) σ) →
          (∀ i : Fin m, ∀ hrep : DLRep (redB i) 0 (varList (bag i)).length
              (fun _ v => M_red i x (extendFrom (bag i) v)) σ,
            (hrep.buckets Fin.elim0).length ≤ size x) →
          (∀ b ≥ nextB₁, ∀ a, σ.nMem b a = 0 ∧ σ.kMem b a = 0) →
          ∃ σ' t, URAMExec ops prog σ σ' t ∧ t ≤ C * (size x + 1) ∧
            (∀ i : Fin k, BagTable (fullB i) (bag ⟨i.val, lt_of_lt_of_le i.isLt hk⟩)
              (M_full ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ x) σ') ∧
            (∀ i : Fin k,
              ∀ hrep : DLRep (fullB i) 0
                  (varList (bag ⟨i.val, lt_of_lt_of_le i.isLt hk⟩)).length
                (fun _ v => M_full ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ x
                  (extendFrom (bag ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) v)) σ',
              (hrep.buckets Fin.elim0).length ≤ size x) ∧
            (∀ b < nextB₁, σ'.nMem b = σ.nMem b ∧ σ'.kMem b = σ.kMem b) ∧
            (∀ b ≥ nextB, ∀ a, σ'.nMem b a = 0 ∧ σ'.kMem b a = 0) := by
    intro k; induction k with
    | zero =>
      intro _
      exact ⟨.skip, Fin.elim0, nextB₁, 0, trivial, le_rfl, fun i => i.elim0,
        fun _ σ _ _ hz => ⟨σ, 0, .skip σ, by simp, fun i => i.elim0, fun i => i.elim0,
          fun _ _ => ⟨rfl, rfl⟩, hz⟩⟩
    | succ k ih =>
      intro hk
      rcases ih (by omega) with ⟨prog_p, fullB_p, nextB_p, C_p, hval_p, hle_p, hbk_p, hspec_p⟩
      let i₀ : Fin m := ⟨k, hk⟩
      by_cases hk0 : k = 0
      · have hM0_eq : ∀ x, M_red i₀ x = M_full i₀ x := fun x => funext fun ν => by
          dsimp only [M_red, M_full, yannakakisBot, yannakakisFull]
          have hroot_eq : ord i₀ = r₀ := by
            have : i₀ = ⟨0, hm_pos⟩ := Fin.ext hk0; rw [this, hord_zero]
          rw [hroot_eq, treeDescendants_root]
          have hiff : (∃ μ, (∀ z ∈ bag i₀, μ z = ν z) ∧
                ∀ w : Fin m, w ∈ Finset.univ → M_init (ordInv w) x μ ≠ 0) ↔
              (∃ μ, (∀ z ∈ bag i₀, μ z = ν z) ∧ ∀ j : Fin m, M_init j x μ ≠ 0) :=
            ⟨fun ⟨μ, h1, h2⟩ => ⟨μ, h1, fun j => by
                rw [← hinv_ord j]; exact h2 (ord j) (Finset.mem_univ _)⟩,
              fun ⟨μ, h1, h2⟩ => ⟨μ, h1, fun w _ => h2 (ordInv w)⟩⟩
          exact if_congr hiff rfl rfl
        let fullB' : Fin (k + 1) → ℕ := fun j =>
          if hj : j.val < k then fullB_p ⟨j.val, hj⟩ else redB i₀
        refine ⟨prog_p, fullB', nextB_p, C_p, hval_p, hle_p, fun j => ?_,
          fun x σ hred hredC hz => ?_⟩
        · dsimp only [fullB']; split_ifs with hj
          · exact hbk_p ⟨j.val, hj⟩
          · have hj_eq : (⟨j.val, lt_of_lt_of_le j.isLt hk⟩ : Fin m) = i₀ :=
              Fin.ext (by have := j.isLt; dsimp only [i₀]; omega)
            rw [hj_eq]; exact ⟨(hbk₁ i₀).1, le_trans (hbk₁ i₀).2 hle_p⟩
        · rcases hspec_p x σ hred hredC hz with ⟨σ', t, hex, ht, hbt', hcard', hlo, hhi⟩
          refine ⟨σ', t, hex, ht, fun j => ?_, fun j => ?_, hlo, hhi⟩
          · dsimp only [fullB']; split_ifs with hj
            · exact hbt' ⟨j.val, hj⟩
            · have hj_eq : (⟨j.val, lt_of_lt_of_le j.isLt hk⟩ : Fin m) = i₀ :=
                Fin.ext (by have := j.isLt; dsimp only [i₀]; omega)
              rw [hj_eq, ← hM0_eq x]
              exact (hred i₀).frame fun b _ hb2 => hlo b (lt_of_lt_of_le hb2 (hbk₁ i₀).2)
          · intro hrep
            by_cases hj : j.val < k
            · have hb_eq : fullB' j = fullB_p ⟨j.val, hj⟩ := by
                simp only [fullB', hj, ↓reduceDIte]
              revert hrep; rw [hb_eq]; exact hcard' ⟨j.val, hj⟩
            · have hb_eq : fullB' j = redB i₀ := by
                simp only [fullB', hj, ↓reduceDIte]
              have hj_eq : (⟨j.val, lt_of_lt_of_le j.isLt hk⟩ : Fin m) = i₀ :=
                Fin.ext (by have := j.isLt; dsimp only [i₀]; omega)
              revert hrep; rw [hb_eq, hj_eq, ← hM0_eq x]; intro hrep
              exact hredC i₀ (hrep.frame fun b _ hb2 => hlo b (lt_of_lt_of_le hb2 (hbk₁ i₀).2))
      · have hne_r : ord i₀ ≠ r₀ := hord_ne_r₀ i₀ (by dsimp [i₀]; omega)
        let p := treeParent hT r₀ (ord i₀) hne_r
        have hp_ch : ord i₀ ∈ treeChildren hT r₀ p :=
          mem_treeChildren_treeParent hT r₀ (ord i₀) hne_r
        have hjp_lt : (ordInv p).val < k := by
          have hne_p : ord i₀ ≠ p := (T.ne_of_adj (mem_treeChildren.mp hp_ch).1).symm
          have hlt := dfsPreorder_idxOf_lt hT r₀ r₀ p (ord i₀)
            (by rw [treeDescendants_root]; exact Finset.mem_univ _)
            ((mem_treeDescendants_iff hT r₀ p (ord i₀)).mpr
              (Or.inr ⟨ord i₀, hp_ch, mem_treeDescendants_self hT r₀ _⟩))
            hne_p
          have h1 : (ordInv (ord i₀)).val = k := congrArg Fin.val (hinv_ord i₀)
          dsimp only [ordInv, pre] at h1 ⊢; omega
        let jp : Fin k := ⟨(ordInv p).val, hjp_lt⟩
        let jp_m : Fin m := ordInv p
        have hjp_eq : (⟨jp.val, lt_of_lt_of_le jp.isLt (by omega)⟩ : Fin m) = jp_m := Fin.ext rfl
        let S_ip := bag i₀ ∩ bag jp_m
        let indB := nextB_p
        let nextB_ind := indB + dlWidth (varList S_ip).length
        let dstB := nextB_ind
        let nextB_new := dstB + dlWidth (varList (bag i₀)).length
        let prog_ind := bagProjectIndProg (fullB_p jp) indB
          (Finset.inter_subset_right : S_ip ⊆ bag jp_m)
        let prog_join := bagGuardedJoinProg (redB i₀) indB dstB
          (Finset.inter_subset_left : S_ip ⊆ bag i₀)
        let C_ind := (varList (bag jp_m)).length + 8 * (varList S_ip).length + 38 + 4
        let C_join := 9 * (varList (bag i₀)).length + 7 * (varList S_ip).length + 48 + 3
        let fullB' : Fin (k + 1) → ℕ := fun j =>
          if hj : j.val < k then fullB_p ⟨j.val, hj⟩ else dstB
        refine ⟨URAMStmt.seqList [prog_p, prog_ind, prog_join], fullB', nextB_new,
          C_p + C_ind + C_join,
          URAMStmt.seqList_valid ops (fun s hs => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
            rcases hs with rfl | rfl | rfl
            · exact hval_p
            · exact bagProjectIndProg_valid ops _ _ _
            · exact bagGuardedJoinProg_valid ops _ _ _ _),
          by omega, fun j => ?_, fun x σ hred hredC hz => ?_⟩
        · dsimp only [fullB']; split_ifs with hj
          · have hlt : fullB_p ⟨j.val, hj⟩ +
                dlWidth (varList (bag ⟨j.val, lt_of_lt_of_le j.isLt hk⟩)).length ≤ nextB_p :=
              (hbk_p ⟨j.val, hj⟩).2
            exact ⟨(hbk_p ⟨j.val, hj⟩).1, by omega⟩
          · have hj_eq : (⟨j.val, lt_of_lt_of_le j.isLt hk⟩ : Fin m) = i₀ :=
              Fin.ext (by have := j.isLt; dsimp only [i₀]; omega)
            rw [hj_eq]; exact ⟨by have := (hbk₁ i₀).1; have := (hbk₁ i₀).2; omega, le_rfl⟩
        · rcases hspec_p x σ hred hredC hz with ⟨σ₁, t₁, hex₁, ht₁, hfull₁, hfullC₁, hlo₁, hhi₁⟩
          have hjp_bt : BagTable (fullB_p jp) (bag jp_m) (M_full jp_m x) σ₁ := by
            simpa only [hjp_eq] using hfull₁ jp
          have hjp_card : ∀ hrep : DLRep (fullB_p jp) 0 (varList (bag jp_m)).length
              (fun _ v => M_full jp_m x (extendFrom (bag jp_m) v)) σ₁,
              (hrep.buckets Fin.elim0).length ≤ size x := by
            simpa only [hjp_eq] using hfullC₁ jp
          have hjp_le : fullB_p jp + dlWidth (varList (bag jp_m)).length ≤ indB := by
            simpa only [hjp_eq] using (hbk_p jp).2
          rcases bagProjectIndProg_exec ops (Finset.inter_subset_right : S_ip ⊆ bag jp_m)
              (Or.inl hjp_le) (hM_full_dep jp_m x) hjp_bt hjp_card
              (fun b hb1 _ a => hhi₁ b hb1 a) with ⟨σ₂, t₂, hex₂, ht₂, hbt₂, _, hfr₂⟩
          have hred_i₀ : BagTable (redB i₀) (bag i₀) (M_red i₀ x) σ₂ :=
            (hred i₀).frame fun b _ hb2 => by
              have h2 := hfr₂ b (Or.inl (lt_of_lt_of_le hb2 (le_trans (hbk₁ i₀).2 hle_p)))
              have h1 := hlo₁ b (lt_of_lt_of_le hb2 (hbk₁ i₀).2)
              exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
          have hredC_i₀ : ∀ hrep : DLRep (redB i₀) 0 (varList (bag i₀)).length
              (fun _ v => M_red i₀ x (extendFrom (bag i₀) v)) σ₂,
              (hrep.buckets Fin.elim0).length ≤ size x := fun hrep =>
            hredC i₀ (hrep.frame fun b _ hb2 => by
              have h2 := hfr₂ b (Or.inl (lt_of_lt_of_le hb2 (le_trans (hbk₁ i₀).2 hle_p)))
              have h1 := hlo₁ b (lt_of_lt_of_le hb2 (hbk₁ i₀).2)
              exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩)
          have hdep_ind : DependsOnlyOn S_ip (fun ν =>
              if ∃ μ, (∀ z ∈ S_ip, μ z = ν z) ∧ M_full jp_m x μ ≠ 0 then (1 : K) else 0) := by
            intro ν₁ ν₂ hEq
            have hiff : (∃ μ, (∀ z ∈ S_ip, μ z = ν₁ z) ∧ M_full jp_m x μ ≠ 0) ↔
                (∃ μ, (∀ z ∈ S_ip, μ z = ν₂ z) ∧ M_full jp_m x μ ≠ 0) :=
              ⟨fun ⟨μ, h1, h2⟩ => ⟨μ, fun z hz => (h1 z hz).trans (hEq z hz), h2⟩,
                fun ⟨μ, h1, h2⟩ => ⟨μ, fun z hz => (h1 z hz).trans (hEq z hz).symm, h2⟩⟩
            exact if_congr hiff rfl rfl
          have hzero_dst : ∀ b, dstB ≤ b → b < dstB + dlWidth (varList (bag i₀)).length →
              ∀ a, σ₂.nMem b a = 0 ∧ σ₂.kMem b a = 0 := fun b hb1 _ a => by
            have h2 := hfr₂ b (Or.inr hb1); rw [h2.1, h2.2]; exact hhi₁ b (by omega) a
          rcases bagGuardedJoinProg_exec ops (Finset.inter_subset_left : S_ip ⊆ bag i₀)
              (Or.inl (by
                have h1 : redB i₀ + dlWidth (varList (bag i₀)).length ≤ nextB₁ := (hbk₁ i₀).2
                omega))
              (Or.inl le_rfl) hdep_ind hred_i₀ hbt₂ hredC_i₀ hzero_dst with
            ⟨σ₃, t₃, hex₃, ht₃, hbt₃, hcard₃, hfr₃⟩
          have hM_td : (fun ν => M_red i₀ x ν *
                (if ∃ μ, (∀ z ∈ S_ip, μ z = ν z) ∧ M_full jp_m x μ ≠ 0 then (1 : K) else 0)) =
              M_full i₀ x := by
            funext ν
            by_cases h0 : M_init i₀ x ν = 0
            · simp [M_red, M_full, yannakakisBot, yannakakisFull, h0]
            · by_cases hfull_cond : ∃ μ, (∀ z ∈ bag i₀, μ z = ν z) ∧
                  ∀ j : Fin m, M_init j x μ ≠ 0
              · rcases hfull_cond with ⟨μ, hμ_eq, hμ_all⟩
                have hred_c : ∃ μ', (∀ z ∈ bag i₀, μ' z = ν z) ∧
                    ∀ w ∈ treeDescendants hT r₀ (ord i₀), M_init (ordInv w) x μ' ≠ 0 :=
                  ⟨μ, hμ_eq, fun w _ => hμ_all (ordInv w)⟩
                have hind_c : ∃ μ', (∀ z ∈ S_ip, μ' z = ν z) ∧ M_full jp_m x μ' ≠ 0 := by
                  refine ⟨μ, fun z hz => hμ_eq z (Finset.mem_inter.mp hz).1, ?_⟩
                  dsimp only [M_full, yannakakisFull]
                  have hc : ∃ μ₂, (∀ z ∈ bag jp_m, μ₂ z = μ z) ∧
                      ∀ j : Fin m, M_init j x μ₂ ≠ 0 := ⟨μ, fun _ _ => rfl, hμ_all⟩
                  simp only [hc, ↓reduceIte]; exact hμ_all jp_m
                have h1 : M_red i₀ x ν = M_init i₀ x ν := by
                  dsimp only [M_red, yannakakisBot]; split_ifs; rfl
                have h2 : (if ∃ μ', (∀ z ∈ S_ip, μ' z = ν z) ∧ M_full jp_m x μ' ≠ 0
                    then (1 : K) else 0) = 1 := by split_ifs; rfl
                have h3 : M_full i₀ x ν = M_init i₀ x ν := by
                  dsimp only [M_full, yannakakisFull]
                  have hf : ∃ μ, (∀ z ∈ bag i₀, μ z = ν z) ∧ ∀ k : Fin m, M_init k x μ ≠ 0 :=
                    ⟨μ, hμ_eq, hμ_all⟩
                  split_ifs; rfl
                rw [h1, h2, h3, mul_one]
              · have h3 : M_full i₀ x ν = 0 := by
                  dsimp only [M_full, yannakakisFull]; split_ifs; rfl
                rw [h3]
                by_cases hred_c : ∃ μ, (∀ z ∈ bag i₀, μ z = ν z) ∧
                    ∀ w ∈ treeDescendants hT r₀ (ord i₀), M_init (ordInv w) x μ ≠ 0
                · by_cases hind_c : ∃ μ, (∀ z ∈ S_ip, μ z = ν z) ∧ M_full jp_m x μ ≠ 0
                  · exfalso; apply hfull_cond
                    rcases hred_c with ⟨μ_in, hμin_eq, hμin_all⟩
                    rcases hind_c with ⟨μ_p, hμp_eq, hμp_ne⟩
                    dsimp only [M_full, yannakakisFull] at hμp_ne
                    split_ifs at hμp_ne with hμ_out
                    · rcases hμ_out with ⟨μ_out, hμout_eq, hμout_all⟩
                      have hbp : bag jp_m = B' p := by dsimp only [bag, jp_m]; rw [hord_inv]
                      let μ_glue : Var → ℕ+ := fun z =>
                        if ∃ w ∈ treeDescendants hT r₀ (ord i₀), z ∈ B' w then μ_in z
                        else μ_out z
                      refine ⟨μ_glue, fun z hz => ?_, fun j => ?_⟩
                      · have hex : ∃ w ∈ treeDescendants hT r₀ (ord i₀), z ∈ B' w :=
                          ⟨ord i₀, mem_treeDescendants_self hT r₀ _, hz⟩
                        simp only [μ_glue, hex, ↓reduceIte]
                        exact hμin_eq z hz
                      · by_cases hj_d : ord j ∈ treeDescendants hT r₀ (ord i₀)
                        · have hEq : ∀ z ∈ bag j, μ_glue z = μ_in z := fun z hz => by
                            have hex : ∃ w ∈ treeDescendants hT r₀ (ord i₀), z ∈ B' w :=
                              ⟨ord j, hj_d, hz⟩
                            simp only [μ_glue, hex, ↓reduceIte]
                          rw [hdep_in j x μ_glue μ_in hEq, ← hinv_ord j]
                          exact hμin_all (ord j) hj_d
                        · have hEq : ∀ z ∈ bag j, μ_glue z = μ_out z := fun z hz => by
                            dsimp only [μ_glue]
                            split_ifs with hex
                            · rcases hex with ⟨w₁, hw₁, hzw₁⟩
                              have hz_sip : z ∈ S_ip := by
                                have h1 := joinTree_edge_separation hT_proj r₀ p (ord i₀) hp_ch
                                  hw₁ hj_d hzw₁ hz
                                simpa only [S_ip, bag, hbp] using h1
                              have h1 : μ_in z = ν z := hμin_eq z (Finset.mem_inter.mp hz_sip).1
                              have h2 : μ_p z = ν z := hμp_eq z hz_sip
                              have h3 : μ_out z = μ_p z :=
                                hμout_eq z (Finset.mem_inter.mp hz_sip).2
                              rw [h1, ← h2, ← h3]
                            · rfl
                          rw [hdep_in j x μ_glue μ_out hEq]
                          exact hμout_all j
                    · exact absurd rfl hμp_ne
                  · split_ifs; exact mul_zero _
                · have h1 : M_red i₀ x ν = 0 := by
                    dsimp only [M_red, yannakakisBot]; split_ifs; rfl
                  rw [h1, zero_mul]
          have hbt₃' : BagTable dstB (bag i₀) (M_full i₀ x) σ₃ := by
            rw [← hM_td]; exact hbt₃
          have hcard₃' : ∀ hrep : DLRep dstB 0 (varList (bag i₀)).length
              (fun _ w => M_full i₀ x (extendFrom (bag i₀) w)) σ₃,
              (hrep.buckets Fin.elim0).length ≤ size x := by
            intro hrep
            have hrep_eq : (fun (_ : Fin 0 → ℕ+) (w : Fin (varList (bag i₀)).length → ℕ+) =>
                M_red i₀ x (extendFrom (bag i₀) w) *
                  (if ∃ μ, (∀ z ∈ S_ip, μ z = extendFrom (bag i₀) w z) ∧ M_full jp_m x μ ≠ 0
                    then (1 : K) else 0)) =
                (fun _ w => M_full i₀ x (extendFrom (bag i₀) w)) :=
              funext fun _ => funext fun w => congrFun hM_td (extendFrom (bag i₀) w)
            revert hrep; rw [← hrep_eq]; exact hcard₃
          refine ⟨σ₃, t₁ + (t₂ + t₃), .seq hex₁ (.seq hex₂ hex₃), ?_, fun j => ?_, fun j => ?_,
            fun b hb => ?_, fun b hb a => ?_⟩
          · have h2' : t₂ ≤ C_ind * (size x + 1) := by dsimp only [C_ind]; nlinarith
            have h3' : t₃ ≤ C_join * (size x + 1) := by dsimp only [C_join]; nlinarith
            nlinarith
          · dsimp only [fullB']; split_ifs with hj
            · have hlt : fullB_p ⟨j.val, hj⟩ +
                  dlWidth (varList (bag ⟨j.val, lt_of_lt_of_le j.isLt hk⟩)).length ≤ nextB_p :=
                (hbk_p ⟨j.val, hj⟩).2
              exact (hfull₁ ⟨j.val, hj⟩).frame fun b _ hb2 => by
                dsimp only at hb2
                have h3 := hfr₃ b (Or.inl (by omega))
                have h2 := hfr₂ b (Or.inl (lt_of_lt_of_le hb2 hlt))
                exact ⟨h3.1.trans h2.1, h3.2.trans h2.2⟩
            · have hj_eq : (⟨j.val, lt_of_lt_of_le j.isLt hk⟩ : Fin m) = i₀ :=
                Fin.ext (by have := j.isLt; dsimp only [i₀]; omega)
              rw [hj_eq]; exact hbt₃'
          · intro hrep
            by_cases hj : j.val < k
            · have hlt : fullB_p ⟨j.val, hj⟩ +
                  dlWidth (varList (bag ⟨j.val, lt_of_lt_of_le j.isLt hk⟩)).length ≤ nextB_p :=
                (hbk_p ⟨j.val, hj⟩).2
              have hb_eq : fullB' j = fullB_p ⟨j.val, hj⟩ := by
                simp only [fullB', hj, ↓reduceDIte]
              revert hrep; rw [hb_eq]; intro hrep
              exact hfullC₁ ⟨j.val, hj⟩ (hrep.frame fun b _ hb2 => by
                have h3 := hfr₃ b (Or.inl (by omega))
                have h2 := hfr₂ b (Or.inl (lt_of_lt_of_le hb2 hlt))
                exact ⟨h3.1.trans h2.1, h3.2.trans h2.2⟩)
            · have hb_eq : fullB' j = dstB := by
                simp only [fullB', hj, ↓reduceDIte]
              have hj_eq : (⟨j.val, lt_of_lt_of_le j.isLt hk⟩ : Fin m) = i₀ :=
                Fin.ext (by have := j.isLt; dsimp only [i₀]; omega)
              revert hrep; rw [hb_eq, hj_eq]; exact hcard₃'
          · have h3 := hfr₃ b (Or.inl (by omega))
            have h2 := hfr₂ b (Or.inl (lt_of_lt_of_le hb hle_p))
            have h1 := hlo₁ b hb
            exact ⟨h3.1.trans (h2.1.trans h1.1), h3.2.trans (h2.2.trans h1.2)⟩
          · have h3 := hfr₃ b (Or.inr hb)
            have h2 := hfr₂ b (Or.inr (by
              dsimp only [nextB_new, dstB, nextB_ind, indB, S_ip] at hb ⊢; omega))
            rw [h3.1, h3.2, h2.1, h2.2]
            exact hhi₁ b (by dsimp only [nextB_new, dstB, nextB_ind, indB, S_ip] at hb ⊢; omega) a
  rcases hup m le_rfl with ⟨prog₂, fullB, nextB₂, C₂, hval₂, hle₂, hbk₂, hspec₂⟩
  exact ⟨prog₂, fullB, nextB₂, C₂, hval₂, hle₂, hbk₂, fun x σ h1 h2 h3 =>
    let ⟨σ', t, hex, ht, hb, hc, _, hhi⟩ := hspec₂ x σ h1 h2 h3
    ⟨σ', t, hex, ht, hb, hc, hhi⟩⟩

/-- Full two-pass Yannakakis semijoin reduction (`URAM` bottom-up + top-down) on any rooted
join tree `(T, B', r₀)` on `Fin m` (`m > 0`) in DFS preorder. -/
public theorem yannakakisReduce_exists (ops : URAMOps K) {m : ℕ} (hm_pos : 0 < m)
    {B' : Fin m → Finset Var} {T : SimpleGraph (Fin m)} (hT_proj : IsJoinTreeOn B' T)
    (r₀ : Fin m) {I : Type*} (size : I → ℕ)
    (M_init : Fin m → I → (Var → ℕ+) → K)
    (loB nextB_in : ℕ) (initB : Fin m → ℕ)
    (hbk_in : ∀ i : Fin m, loB ≤ initB i ∧
      initB i + dlWidth (varList (B' ((dfsPreorder hT_proj.1 r₀ r₀)[i.val]'(by
        have hlen := dfsPreorder_length hT_proj.1 r₀
        rw [Fintype.card_fin] at hlen; omega)))).length ≤ nextB_in)
    (hdep_in : ∀ (i : Fin m) (x : I),
      DependsOnlyOn (B' ((dfsPreorder hT_proj.1 r₀ r₀)[i.val]'(by
        have hlen := dfsPreorder_length hT_proj.1 r₀
        rw [Fintype.card_fin] at hlen; omega))) (M_init i x)) :
    let pre := dfsPreorder hT_proj.1 r₀ r₀
    have hpre_len : pre.length = m := by
      simpa [pre, Fintype.card_fin] using dfsPreorder_length hT_proj.1 r₀
    let ord : Fin m → Fin m := fun i => pre[i.val]'(by omega)
    let bag : Fin m → Finset Var := fun i => B' (ord i)
    ∃ (prog : URAMStmt) (fullB : Fin m → ℕ) (nextB C : ℕ),
      prog.Valid ops ∧ nextB_in ≤ nextB ∧
      (∀ i : Fin m, loB ≤ fullB i ∧ fullB i + dlWidth (varList (bag i)).length ≤ nextB) ∧
      ∀ (x : I) (σ : URAMState K),
        (∀ i : Fin m, BagTable (initB i) (bag i) (M_init i x) σ) →
        (∀ i : Fin m, ∀ hrep : DLRep (initB i) 0 (varList (bag i)).length
            (fun _ v => M_init i x (extendFrom (bag i) v)) σ,
          (hrep.buckets Fin.elim0).length ≤ size x) →
        (∀ b ≥ nextB_in, ∀ a, σ.nMem b a = 0 ∧ σ.kMem b a = 0) →
        ∃ σ' t, URAMExec ops prog σ σ' t ∧ t ≤ C * (size x + 1) ∧
          (∀ i : Fin m, BagTable (fullB i) (bag i) (yannakakisFull bag M_init i x) σ') ∧
          (∀ i : Fin m, ∀ hrep : DLRep (fullB i) 0 (varList (bag i)).length
              (fun _ v => yannakakisFull bag M_init i x (extendFrom (bag i) v)) σ',
            (hrep.buckets Fin.elim0).length ≤ size x) ∧
          (∀ b ≥ nextB, ∀ a, σ'.nMem b a = 0 ∧ σ'.kMem b a = 0) := by
  rcases yannakakisPass1_exists ops hm_pos hT_proj r₀ size M_init loB nextB_in initB hbk_in
      hdep_in with ⟨prog₁, redB, nextB₁, C₁, hval₁, hle₁, hbk₁, hspec₁⟩
  rcases yannakakisPass2_exists ops hm_pos hT_proj r₀ size M_init loB nextB₁ redB hbk₁
      hdep_in with ⟨prog₂, fullB, nextB₂, C₂, hval₂, hle₂, hbk₂, hspec₂⟩
  refine ⟨.seq prog₁ prog₂, fullB, nextB₂, C₁ + C₂, ⟨hval₁, hval₂⟩, le_trans hle₁ hle₂, hbk₂,
    fun x σ h1 h2 h3 => ?_⟩
  rcases hspec₁ x σ h1 h2 h3 with ⟨σ₁, t₁, hex₁, ht₁, hr₁, hrc₁, hhi₁⟩
  rcases hspec₂ x σ₁ hr₁ hrc₁ hhi₁ with ⟨σ₂, t₂, hex₂, ht₂, hf₂, hfc₂, hhi₂⟩
  exact ⟨σ₂, t₁ + t₂, .seq hex₁ hex₂, by nlinarith, hf₂, hfc₂, hhi₂⟩

end

end Papers.arxiv_2310_04118

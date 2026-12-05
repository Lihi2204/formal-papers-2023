module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milan Lopuhaä-Zwakenberg, Mariëlle
   Stoelinga, "Cost-damage analysis of attack trees", arXiv:2304.05812 (v1),
   https://arxiv.org/abs/2304.05812. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_05812.DeterministicTree

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.NormNum

/-!
# Worst-Case Complexity of Bottom-Up Deterministic Cost-Damage Analysis

Formalizes the complexity analysis and exponential lower-bound constructions of
Lopuhaä-Zwakenberg and Stoelinga (*Cost-damage analysis of attack trees*, `arXiv:2304.05812v1`,
Section 6.3 and Appendix C):

- **Leaf-descendant counts (`AttackTree.basCount`)**: number `b(v)` of basic-attack-step
  descendants of node `v`, positivity (`basCount_pos`), root identity (`basCount_root`), additive
  splitting at binary treelike gates (`basCount_eq_add_of_isTreelike`), subtree invariance
  (`basCount_subtree`), and the full-binary-tree internal-vs-leaf identity
  (`natCard_nonBas_add_one_eq_card_bas`).
- **Ordered internal-node bound (`AttackTree.basCount_enum_le`)**: for any
  enumeration `enum : Fin K ≃ {v : V // T.nodeType v ≠ .bas}` of the internal nodes ordered by
  nondecreasing `basCount`, `T.basCount (enum i).1 ≤ (i : ℕ) + 2` (matching 1-indexed
  `b(v_i) ≤ i + 1`), proved by strong induction on `Fintype.card V` restricting `enum` to the left
  and right subtrees of `T.root`, together with existence (`exists_mono_nonBas_enum`).
- **Exponential upper bound (`\label{thm:complexity}`, Eq. (14))**: nodewise table size bound
  `(C.incompleteDetPF U v).ncard ≤ 2 ^ C.tree.basCount v`, child-pair combination counts
  `CdAttackTree.nodeCombCount` and `CdAttackTree.totalCombCount`, and the global bound
  `C.totalCombCount U ≤ 2 ^ (Fintype.card C.tree.Bas + 1) - 4` (hence
  `≤ 2 ^ (Fintype.card C.tree.Bas + 1) - 2` and `≤ 2 * 2 ^ Fintype.card C.tree.Bas`).
- **Exponential lower-bound family**: the `n`-ary star `OR` cd-AT
  `expStarCD n hn` with BAS costs and damages `2 ^ i`, whose Pareto front has exact size `2 ^ n`,
  plus its binary treelike caterpillar refinement `expBinaryCD n hn` achieving both
  `(expBinaryCD n hn).cdpf.ncard = 2 ^ n` and root table size `2 ^ n`.

## Main declarations

- `Papers.arxiv_2304_05812.AttackTree.basCount`,
  `Papers.arxiv_2304_05812.AttackTree.natCard_nonBas_add_one_eq_card_bas`
- `Papers.arxiv_2304_05812.AttackTree.basCount_enum_le`,
  `Papers.arxiv_2304_05812.AttackTree.exists_mono_nonBas_enum`
- `Papers.arxiv_2304_05812.CdAttackTree.ncard_incompleteDetPF_le_two_pow_basCount`,
  `Papers.arxiv_2304_05812.CdAttackTree.nodeCombCount`,
  `Papers.arxiv_2304_05812.CdAttackTree.totalCombCount`,
  `Papers.arxiv_2304_05812.CdAttackTree.totalCombCount_add_four_le`,
  `Papers.arxiv_2304_05812.CdAttackTree.totalCombCount_le_two_pow_sub_four`,
  `Papers.arxiv_2304_05812.CdAttackTree.totalCombCount_le_two_pow_sub_two`
- `Papers.arxiv_2304_05812.expStarCD`, `Papers.arxiv_2304_05812.ncard_expStarCD_cdpf`,
  `Papers.arxiv_2304_05812.expBinaryCD`, `Papers.arxiv_2304_05812.ncard_expBinaryCD_cdpf`

## Source correspondence

- `camready_heavy.tex` (`arXiv:2304.05812v1`, Section 6.3, Appendix C):
  - `\label{lem:compaux}` (L1270–1276): `AttackTree.basCount`, `AttackTree.basCount_enum_le`,
    `AttackTree.exists_mono_nonBas_enum`
  - `\label{thm:complexity}` & Eq. (14) (L631–633, L1280–1286):
    `CdAttackTree.ncard_incompleteDetPF_bas_le_two`,
    `CdAttackTree.ncard_incompleteDetPF_le_mul`,
    `CdAttackTree.ncard_incompleteDetPF_le_two_pow_basCount`,
    `CdAttackTree.nodeCombCount_le_two_pow_basCount`,
    `CdAttackTree.totalCombCount_add_four_le`,
    `CdAttackTree.totalCombCount_le_two_pow_sub_four`,
    `CdAttackTree.totalCombCount_le_two_pow_sub_two`
  - `\label{ex:complexity}` (L637–643): `expStarCD`, `expStarCD_evalAttr`,
    `range_expStarCD_evalAttr`, `expStarCD_cdpf`, `ncard_expStarCD_cdpf`, `expBinaryCD`,
    `expBinaryAT_isTreelike`, `expBinaryAT_isBinary`, `ncard_expBinaryCD_cdpf`

## Formalization Notes

In Appendix C, Equation (14) (L1283) evaluates the geometric sum `∑_{i=1}^{|B|-1} 2^{i+1}` as
`2^{|B|+1} - 2`; the exact value is `2^{|B|+1} - 4` since the `i = 0` (`2^1 = 2`) and `2^0 = 1`
terms are both absent (`sum_two_pow_add_two_eq`, `sum_two_pow_add_two_ne_sub_two`). Because
`2^{|B|+1} - 4 ≤ 2^{|B|+1} - 2`, the stated upper bound and `O(2^{|B|})` complexity conclusion
remain valid (`totalCombCount_le_two_pow_sub_four`, `totalCombCount_le_two_pow_sub_two`).
-/

public section

namespace Papers.arxiv_2304_05812

open Finset Function Relation

namespace AttackTree

section BasCount
variable {V : Type*}

/-- Number `b(v)` of basic-attack-step (leaf) descendants of node `v` in `T`, defined as
`Nat.card (T.subtree v).Bas`. -/
noncomputable def basCount (T : AttackTree V) (v : V) : ℕ :=
  Nat.card (T.subtree v).Bas

/-- Definitional unfolding of `AttackTree.basCount`. -/
lemma basCount_def (T : AttackTree V) (v : V) :
    T.basCount v = Nat.card (T.subtree v).Bas := by rfl

/-- Equivalent set-cardinality characterization of `AttackTree.basCount`. -/
theorem basCount_eq_ncard (T : AttackTree V) (v : V) :
    T.basCount v = {w ∈ T.subtreeNodes v | T.nodeType w = .bas}.ncard := by
  rw [basCount_def, ← Nat.card_coe_set_eq]
  exact Nat.card_congr
    { toFun := fun b ↦ ⟨b.1.1, b.1.2, b.2⟩
      invFun := fun b ↦ ⟨⟨b.1, b.2.1⟩, b.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- At a basic attack step `v`, `T.basCount v = 1`. -/
@[simp]
theorem basCount_bas {T : AttackTree V} {v : V} (hv : T.nodeType v = .bas) :
    T.basCount v = 1 := by
  rw [basCount_def]
  have hsub : ∀ w ∈ T.subtreeNodes v, w = v := fun w hw ↦
    ((T.bas_iff_isSink v).mp hv).eq_of_reflTransGen hw
  have e : (T.subtree v).Bas ≃ Unit :=
    { toFun := fun _ ↦ ()
      invFun := fun _ ↦ ⟨⟨v, .refl⟩, hv⟩
      left_inv := fun ⟨⟨w, hw⟩, hwb⟩ ↦ by
        have hwv := hsub w hw
        subst hwv
        rfl
      right_inv := fun () ↦ rfl }
  rw [Nat.card_congr e, Nat.card_unique]

/-- Every node in a finite attack tree has at least one BAS descendant (`0 < b(v)`). -/
theorem basCount_pos [Finite V] (T : AttackTree V) (v : V) : 0 < T.basCount v := by
  rw [basCount_def]
  have _ : Nonempty (T.subtree v).Bas := (T.subtree v).nonempty_bas
  exact Nat.card_pos

/-- At the root `T.root`, `basCount` equals the total number of BASs `Nat.card T.Bas`. -/
theorem basCount_root_eq_natCard (T : AttackTree V) :
    T.basCount T.root = Nat.card T.Bas := by
  rw [basCount_def]
  refine Nat.card_congr
    { toFun := fun b ↦ ⟨b.1.1, b.2⟩
      invFun := fun b ↦ ⟨⟨b.1, T.reachable_from_root b.1⟩, b.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- At the root `T.root` of a finite attack tree, `T.basCount T.root = Fintype.card T.Bas`. -/
theorem basCount_root (T : AttackTree V) [Fintype V] :
    T.basCount T.root = Fintype.card T.Bas := by
  rw [basCount_root_eq_natCard, Nat.card_eq_fintype_card]

/-- In a treelike attack tree, if `v` has exactly two distinct children `v₁ ≠ v₂`, then
`b(v) = b(v₁) + b(v₂)`. -/
theorem basCount_eq_add_of_isTreelike [Finite V] {T : AttackTree V} (htree : T.IsTreelike)
    {v v₁ v₂ : V} (hne : v₁ ≠ v₂) (hch : ∀ w : V, T.graph.Adj v w ↔ w = v₁ ∨ w = v₂) :
    T.basCount v = T.basCount v₁ + T.basCount v₂ := by
  have hv₁ : T.graph.Adj v v₁ := (hch v₁).mpr (.inl rfl)
  have hv_ne : T.nodeType v ≠ .bas := fun hv ↦
    ((T.bas_iff_isSink v).mp hv).not_adj v₁ hv₁
  rw [basCount_def, basCount_def, basCount_def,
    Nat.card_congr (subtreeBasEquiv htree hv_ne hne hch), Nat.card_sum]

/-- `basCount` on a sub-attack tree `T.subtree v` agrees with `T.basCount` in `T`. -/
theorem basCount_subtree (T : AttackTree V) (v : V) (w : T.subtreeNodes v) :
    (T.subtree v).basCount w = T.basCount w.1 := by
  rw [basCount_def, basCount_def]
  refine Nat.card_congr
    { toFun := fun b ↦
        ⟨⟨b.1.1.1, (reflTransGen_induce_subtree_iff w.2 b.1.1.2).mp b.1.2⟩, b.2⟩
      invFun := fun b ↦
        ⟨⟨⟨b.1.1, w.2.trans b.1.2⟩,
            (reflTransGen_induce_subtree_iff w.2 (w.2.trans b.1.2)).mpr b.1.2⟩,
          b.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Monotonicity of `basCount` along directed reachability: if `w ∈ T.subtreeNodes v`, then
`T.basCount w ≤ T.basCount v`. -/
theorem basCount_le_of_mem_subtreeNodes [Finite V] {T : AttackTree V} {v w : V}
    (hw : w ∈ T.subtreeNodes v) : T.basCount w ≤ T.basCount v := by
  rw [basCount_def, basCount_def]
  let f : (T.subtree w).Bas → (T.subtree v).Bas :=
    fun b ↦ ⟨⟨b.1.1, hw.trans b.1.2⟩, b.2⟩
  have hinj : Function.Injective f := fun b₁ b₂ h ↦ by
    apply Subtype.ext; apply Subtype.ext
    exact congrArg (fun x : (T.subtree v).Bas ↦ x.1.1) h
  exact Nat.card_le_card_of_injective f hinj

end BasCount

section BinaryTreeIdentities

private lemma natCard_subtree_nonBas_add_one {V : Type*} [Fintype V] {T : AttackTree V}
    (htree : T.IsTreelike) (hbin : T.IsBinary) (v : V) :
    Nat.card {w : T.subtreeNodes v // T.nodeType w.1 ≠ .bas} + 1 = T.basCount v := by
  classical
  induction v using (wellFounded_revTransGen T).induction with
  | h v ih =>
    by_cases hv : T.nodeType v = .bas
    · have hsub : ∀ w ∈ T.subtreeNodes v, w = v := fun w hw ↦
        ((T.bas_iff_isSink v).mp hv).eq_of_reflTransGen hw
      have _ : IsEmpty {w : T.subtreeNodes v // T.nodeType w.1 ≠ .bas} :=
        ⟨fun ⟨⟨w, hw⟩, hne⟩ ↦ hne (hsub w hw ▸ hv)⟩
      rw [Nat.card_of_isEmpty, zero_add, basCount_bas hv]
    · obtain ⟨v₁, v₂, hne, hch⟩ := exists_two_children_adj hbin hv
      have ⟨hv₁, hv₂⟩ := adj_of_forall_two_children hch
      have ⟨hdisj, hnot1, hnot2⟩ := T.disjoint_subtreeNodes_of_isTreelike htree hv₁ hv₂ hne
      have hsub := subtreeNodes_eq_of_forall_two_children hch
      have ih₁ := ih v₁ (TransGen.single hv₁)
      have ih₂ := ih v₂ (TransGen.single hv₂)
      have hsplit : ∀ u : {w : T.subtreeNodes v // T.nodeType w.1 ≠ .bas},
          u.1.1 = v ∨ u.1.1 ∈ T.subtreeNodes v₁ ∨ u.1.1 ∈ T.subtreeNodes v₂ := by
        intro u
        have hu : u.1.1 ∈ insert v (T.subtreeNodes v₁ ∪ T.subtreeNodes v₂) := hsub ▸ u.1.2
        simpa [Set.mem_insert_iff, Set.mem_union] using hu
      let e : {w : T.subtreeNodes v // T.nodeType w.1 ≠ .bas} ≃
          Unit ⊕ ({w : T.subtreeNodes v₁ // T.nodeType w.1 ≠ .bas} ⊕
            {w : T.subtreeNodes v₂ // T.nodeType w.1 ≠ .bas}) :=
        { toFun := fun u ↦
            if h0 : u.1.1 = v then .inl ()
            else if h1 : u.1.1 ∈ T.subtreeNodes v₁ then .inr (.inl ⟨⟨u.1.1, h1⟩, u.2⟩)
            else .inr (.inr ⟨⟨u.1.1, ((hsplit u).resolve_left h0).resolve_left h1⟩, u.2⟩)
          invFun := fun
            | .inl () => ⟨⟨v, .refl⟩, hv⟩
            | .inr (.inl u₁) => ⟨⟨u₁.1.1, (ReflTransGen.single hv₁).trans u₁.1.2⟩, u₁.2⟩
            | .inr (.inr u₂) => ⟨⟨u₂.1.1, (ReflTransGen.single hv₂).trans u₂.1.2⟩, u₂.2⟩
          left_inv := fun u ↦ by
            dsimp only
            split_ifs with h0 h1
            · apply Subtype.ext; apply Subtype.ext; exact h0.symm
            · rfl
            · rfl
          right_inv := fun
            | .inl () => by dsimp only; rw [dite_eq_left rfl]
            | .inr (.inl u₁) => by
              have hne_v : u₁.1.1 ≠ v := fun h ↦ hnot1 (h ▸ u₁.1.2)
              dsimp only
              rw [dite_eq_right hne_v, dite_eq_left u₁.1.2]
            | .inr (.inr u₂) => by
              have hne_v : u₂.1.1 ≠ v := fun h ↦ hnot2 (h ▸ u₂.1.2)
              have hn1 : u₂.1.1 ∉ T.subtreeNodes v₁ := Set.disjoint_right.mp hdisj u₂.1.2
              dsimp only
              rw [dite_eq_right hne_v, dite_eq_right hn1] }
      rw [Nat.card_congr e, Nat.card_sum, Nat.card_sum, Nat.card_unique,
        basCount_eq_add_of_isTreelike htree hne hch]
      omega

/-- Every finite attack tree has at least one basic attack step (`1 ≤ |B|`). -/
theorem one_le_card_bas {V : Type*} [Fintype V] (T : AttackTree V) :
    1 ≤ Fintype.card T.Bas := by
  have _ : Nonempty T.Bas := T.nonempty_bas
  exact Fintype.card_pos

/-- Full-binary-tree leaf/internal count identity (`|N \ B| + 1 = |B|`): in any finite binary
treelike attack tree, the number of non-BAS internal gates plus `1` equals `Fintype.card T.Bas`. -/
theorem natCard_nonBas_add_one_eq_card_bas {V : Type*} [Fintype V] {T : AttackTree V}
    (htree : T.IsTreelike) (hbin : T.IsBinary) :
    Nat.card {v : V // T.nodeType v ≠ .bas} + 1 = Fintype.card T.Bas := by
  rw [← basCount_root T, ← natCard_subtree_nonBas_add_one htree hbin T.root]
  congr 1
  refine Nat.card_congr
    { toFun := fun u ↦ ⟨⟨u.1, T.reachable_from_root u.1⟩, u.2⟩
      invFun := fun u ↦ ⟨u.1.1, u.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private lemma fin_val_le_of_strictMono {a b : ℕ} (f : Fin a → Fin b) (hf : StrictMono f)
    (r : Fin a) : (r : ℕ) ≤ (f r : ℕ) := by
  rcases r with ⟨r, hr⟩
  induction r with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hk : k < a := Nat.lt_of_succ_lt hr
    have hlt : (f ⟨k, hk⟩ : ℕ) < (f ⟨k + 1, hr⟩ : ℕ) := hf (Nat.lt_succ_self k)
    exact (ih hk).trans_lt hlt

private lemma basCount_enum_le_aux.{u} (n : ℕ) :
    ∀ (V : Type u) [Fintype V] (T : AttackTree V),
      Fintype.card V = n → T.IsTreelike → T.IsBinary →
      ∀ (K : ℕ) (enum : Fin K ≃ {v : V // T.nodeType v ≠ .bas}),
        (∀ i j : Fin K, i ≤ j → T.basCount (enum i).1 ≤ T.basCount (enum j).1) →
        ∀ i : Fin K, T.basCount (enum i).1 ≤ (i : ℕ) + 2 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ T hcard htree hbin K enum hmono i
    classical
    have hroot_ne : T.nodeType T.root ≠ .bas := by
      intro hbas
      have hsink := (T.bas_iff_isSink T.root).mp hbas
      have heq : (enum i).1 = T.root :=
        hsink.eq_of_reflTransGen (T.reachable_from_root (enum i).1)
      exact (enum i).2 (heq ▸ hbas)
    obtain ⟨a₁, a₂, hne, hch⟩ := exists_two_children_adj hbin hroot_ne
    have ⟨ha₁, ha₂⟩ := adj_of_forall_two_children hch
    have ⟨_, hnot1, hnot2⟩ := T.disjoint_subtreeNodes_of_isTreelike htree ha₁ ha₂ hne
    have hsub := subtreeNodes_eq_of_forall_two_children hch
    have hchild_case : ∀ (a : V), T.root ∉ T.subtreeNodes a → (enum i).1 ∈ T.subtreeNodes a →
        T.basCount (enum i).1 ≤ (i : ℕ) + 2 := by
      intro a hroot_not hvi_mem
      let _ : Fintype (T.subtreeNodes a) := Fintype.ofFinite _
      have hcard_lt : Fintype.card (T.subtreeNodes a) < n := by
        rw [← hcard, Fintype.card_of_subtype (Finset.univ.filter (· ∈ T.subtreeNodes a))
          (fun _ ↦ by simp), ← Finset.card_univ]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _,
          fun heq ↦ hroot_not (by have h := heq ▸ Finset.mem_univ T.root; simpa using h)⟩)
      let S : Finset (Fin K) := Finset.univ.filter fun j : Fin K ↦ (enum j).1 ∈ T.subtreeNodes a
      let Ka : ℕ := S.card
      let emb : Fin Ka ↪o Fin K := S.orderEmbOfFin rfl
      let toSub : Fin Ka → {w : T.subtreeNodes a // (T.subtree a).nodeType w ≠ .bas} :=
        fun r ↦ ⟨⟨(enum (emb r)).1,
          (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem S rfl r)).2⟩, (enum (emb r)).2⟩
      have hbij : Function.Bijective toSub := by
        refine ⟨fun r₁ r₂ h ↦ ?_, fun ⟨⟨u, hu⟩, hu_ne⟩ ↦ ?_⟩
        · have hv_eq : (enum (emb r₁)).1 = (enum (emb r₂)).1 :=
            congrArg (fun x : {w : T.subtreeNodes a // (T.subtree a).nodeType w ≠ .bas} ↦ x.1.1) h
          exact emb.injective (enum.injective (Subtype.ext hv_eq))
        · let j : Fin K := enum.symm ⟨u, hu_ne⟩
          have hj_eq : enum j = ⟨u, hu_ne⟩ := enum.apply_symm_apply ⟨u, hu_ne⟩
          have hjS : j ∈ (S : Set (Fin K)) := by
            simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and, hj_eq, hu]
          rw [← Finset.range_orderEmbOfFin S rfl] at hjS
          rcases hjS with ⟨r, hr⟩
          refine ⟨r, ?_⟩
          apply Subtype.ext; apply Subtype.ext
          change (enum (emb r)).1 = u
          rw [hr, hj_eq]
      let enumA : Fin Ka ≃ {w : T.subtreeNodes a // (T.subtree a).nodeType w ≠ .bas} :=
        Equiv.ofBijective toSub hbij
      have hmonoA : ∀ r₁ r₂ : Fin Ka, r₁ ≤ r₂ →
          (T.subtree a).basCount (enumA r₁).1 ≤ (T.subtree a).basCount (enumA r₂).1 := by
        intro r₁ r₂ hr
        change (T.subtree a).basCount (toSub r₁).1 ≤ (T.subtree a).basCount (toSub r₂).1
        rw [T.basCount_subtree a (toSub r₁).1, T.basCount_subtree a (toSub r₂).1]
        exact hmono (emb r₁) (emb r₂) (emb.monotone hr)
      have hiS : i ∈ (S : Set (Fin K)) := by
        simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and, hvi_mem]
      rw [← Finset.range_orderEmbOfFin S rfl] at hiS
      rcases hiS with ⟨r, hr⟩
      have hbound_a :=
        ih (Fintype.card (T.subtreeNodes a)) hcard_lt (T.subtreeNodes a) (T.subtree a) rfl
          (htree.subtree a) (hbin.subtree a) Ka enumA hmonoA r
      have hbas_eq : (T.subtree a).basCount (enumA r).1 = T.basCount (enum i).1 := by
        change (T.subtree a).basCount (toSub r).1 = T.basCount (enum i).1
        rw [T.basCount_subtree a (toSub r).1]
        exact congrArg (fun j ↦ T.basCount (enum j).1) hr
      have hr_le : (r : ℕ) ≤ (i : ℕ) := by
        rw [← hr]
        exact fin_val_le_of_strictMono emb emb.strictMono r
      omega
    have hmem : (enum i).1 ∈ insert T.root (T.subtreeNodes a₁ ∪ T.subtreeNodes a₂) :=
      hsub ▸ T.reachable_from_root (enum i).1
    rcases hmem with hroot_eq | ha₁_mem | ha₂_mem
    · have hlast : ∀ j : Fin K, j ≤ i := by
        intro j
        by_contra hji
        push Not at hji
        have hne_ji : j ≠ i := ne_of_gt hji
        have hvj_ne : (enum j).1 ≠ T.root := fun h ↦
          hne_ji (enum.injective (Subtype.ext (h.trans hroot_eq.symm)))
        have hj_mem : (enum j).1 ∈ insert T.root (T.subtreeNodes a₁ ∪ T.subtreeNodes a₂) :=
          hsub ▸ T.reachable_from_root (enum j).1
        have hlt_root : T.basCount (enum j).1 < T.basCount T.root := by
          rw [basCount_eq_add_of_isTreelike htree hne hch]
          rcases hj_mem with hcontra | hj₁ | hj₂
          · exact absurd hcontra hvj_ne
          · have hle₁ := basCount_le_of_mem_subtreeNodes hj₁
            have hpos₂ := T.basCount_pos a₂
            omega
          · have hle₂ := basCount_le_of_mem_subtreeNodes hj₂
            have hpos₁ := T.basCount_pos a₁
            omega
        have hge := hmono i j hji.le
        rw [hroot_eq] at hge
        exact hlt_root.not_ge hge
      have hi_last : (i : ℕ) + 1 = K := by
        have hlt := i.2
        by_contra hne_last
        have hi1 : (i : ℕ) + 1 < K := by omega
        have hle := hlast ⟨(i : ℕ) + 1, hi1⟩
        change (i : ℕ) + 1 ≤ (i : ℕ) at hle
        omega
      have hK_eq : K + 1 = Fintype.card T.Bas := by
        have hK_card : K = Nat.card {v : V // T.nodeType v ≠ .bas} := by
          rw [← Nat.card_congr enum, Nat.card_fin]
        rw [hK_card]
        exact natCard_nonBas_add_one_eq_card_bas htree hbin
      rw [hroot_eq, basCount_root T]
      omega
    · exact hchild_case a₁ hnot1 ha₁_mem
    · exact hchild_case a₂ hnot2 ha₂_mem

/-- Auxiliary enumeration bound for binary treelike attack trees: if
`enum : Fin K ≃ {v : V // T.nodeType v ≠ .bas}` enumerates the internal nodes in nondecreasing
order of leaf-descendant count `T.basCount`, then `T.basCount (enum i).1 ≤ (i : ℕ) + 2` for every
`i : Fin K` (matching `b(v_i) ≤ i + 1` under 1-based indexing). -/
theorem basCount_enum_le {V : Type*} [Fintype V] {T : AttackTree V} (htree : T.IsTreelike)
    (hbin : T.IsBinary) {K : ℕ} (enum : Fin K ≃ {v : V // T.nodeType v ≠ .bas})
    (hmono : ∀ i j : Fin K, i ≤ j → T.basCount (enum i).1 ≤ T.basCount (enum j).1)
    (i : Fin K) :
    T.basCount (enum i).1 ≤ (i : ℕ) + 2 :=
  basCount_enum_le_aux (Fintype.card V) V T rfl htree hbin K enum hmono i

/-- Every finite binary treelike attack tree admits an enumeration
`enum : Fin (Fintype.card T.Bas - 1) ≃ {v : V // T.nodeType v ≠ .bas}` of its internal nodes
ordered by nondecreasing `basCount`. -/
theorem exists_mono_nonBas_enum {V : Type*} [Fintype V] {T : AttackTree V} (htree : T.IsTreelike)
    (hbin : T.IsBinary) :
    ∃ enum : Fin (Fintype.card T.Bas - 1) ≃ {v : V // T.nodeType v ≠ .bas},
      ∀ i j : Fin (Fintype.card T.Bas - 1),
        i ≤ j → T.basCount (enum i).1 ≤ T.basCount (enum j).1 := by
  classical
  let _ : Fintype {v : V // T.nodeType v ≠ .bas} := Fintype.ofFinite _
  have hcard : Fintype.card {v : V // T.nodeType v ≠ .bas} = Fintype.card T.Bas - 1 := by
    have h := natCard_nonBas_add_one_eq_card_bas htree hbin
    rw [Nat.card_eq_fintype_card] at h
    omega
  let e₀ : Fin (Fintype.card T.Bas - 1) ≃ {v : V // T.nodeType v ≠ .bas} :=
    (Fintype.equivFinOfCardEq hcard).symm
  let perm := Tuple.sort fun i : Fin (Fintype.card T.Bas - 1) ↦ T.basCount (e₀ i).1
  refine ⟨perm.trans e₀, fun i j hij ↦ ?_⟩
  exact Tuple.monotone_sort (fun k ↦ T.basCount (e₀ k).1) hij

end BinaryTreeIdentities

end AttackTree

/-- Exact geometric sum identity `(∑_{i = 0}^{m - 1} 2^{i + 2}) + 4 = 2^{m + 2}`. -/
theorem sum_two_pow_add_two_eq (m : ℕ) :
    (∑ i : Fin m, 2 ^ ((i : ℕ) + 2)) + 4 = 2 ^ (m + 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hpow : 2 ^ (m + 1 + 2) = 2 ^ (m + 2) + 2 ^ (m + 2) := by ring
    omega

/-- Strict inequality witnessing that `∑_{i = 0}^{m - 1} 2^{i + 2}` equals `2^{m + 2} - 4` rather
than `2^{m + 2} - 2`. -/
theorem sum_two_pow_add_two_ne_sub_two (m : ℕ) :
    (∑ i : Fin m, 2 ^ ((i : ℕ) + 2)) ≠ 2 ^ (m + 2) - 2 := by
  have heq := sum_two_pow_add_two_eq m
  omega

namespace CdAttackTree

section ComplexityUpperBound

/-- At any basic attack step `v`, `(C.incompleteDetPF U v).ncard ≤ 2`. -/
theorem ncard_incompleteDetPF_bas_le_two {V : Type*} [Finite V] (C : CdAttackTree V)
    (U : WithTop NNReal) {v : V} (hv : C.tree.nodeType v = .bas) :
    (C.incompleteDetPF U v).ncard ≤ 2 := by
  rw [incompleteDetPF_bas C U hv]
  split_ifs
  · exact (Set.ncard_insert_le _ _).trans (by simp)
  · simp

/-- At an internal node `v` with two distinct children `v₁ ≠ v₂`,
`|C_U^D(v)| ≤ |C_U^D(v₁)| · |C_U^D(v₂)|`. -/
theorem ncard_incompleteDetPF_le_mul {V : Type*} [Finite V] (C : CdAttackTree V)
    (U : WithTop NNReal) {v v₁ v₂ : V} (hv : C.tree.nodeType v ≠ .bas) (hne : v₁ ≠ v₂)
    (hch : ∀ w : V, C.tree.graph.Adj v w ↔ w = v₁ ∨ w = v₂) :
    (C.incompleteDetPF U v).ncard ≤
      (C.incompleteDetPF U v₁).ncard * (C.incompleteDetPF U v₂).ncard := by
  have hf₁ := C.incompleteDetPF_finite U v₁
  have hf₂ := C.incompleteDetPF_finite U v₂
  cases hvt : C.tree.nodeType v with
  | bas => exact absurd hvt hv
  | or =>
    rw [incompleteDetPF_or_adj C U hvt hne hch]
    exact (Set.ncard_le_ncard (DTrip.minU_subset U _)
      (DTrip.combOrSet_finite hf₁ hf₂)).trans (DTrip.ncard_combOrSet_le hf₁ hf₂)
  | and =>
    rw [incompleteDetPF_and_adj C U hvt hne hch]
    exact (Set.ncard_le_ncard (DTrip.minU_subset U _)
      (DTrip.combAndSet_finite hf₁ hf₂)).trans (DTrip.ncard_combAndSet_le hf₁ hf₂)

/-- Nodewise table-size bound (`|C_U^D(v)| ≤ 2^{b(v)}`): in a finite binary treelike cd-AT,
the incomplete Pareto front at every node `v` has cardinality at most `2 ^ C.tree.basCount v`. -/
theorem ncard_incompleteDetPF_le_two_pow_basCount {V : Type*} [Fintype V] (C : CdAttackTree V)
    (htree : C.tree.IsTreelike) (hbin : C.tree.IsBinary) (U : WithTop NNReal) (v : V) :
    (C.incompleteDetPF U v).ncard ≤ 2 ^ C.tree.basCount v := by
  induction v using (C.tree.wellFounded_revTransGen).induction with
  | h v ih =>
    by_cases hv : C.tree.nodeType v = .bas
    · rw [AttackTree.basCount_bas hv, pow_one]
      exact C.ncard_incompleteDetPF_bas_le_two U hv
    · obtain ⟨v₁, v₂, hne, hch⟩ := AttackTree.exists_two_children_adj hbin hv
      have ⟨hv₁, hv₂⟩ := AttackTree.adj_of_forall_two_children hch
      have ih₁ := ih v₁ (TransGen.single hv₁)
      have ih₂ := ih v₂ (TransGen.single hv₂)
      calc
        (C.incompleteDetPF U v).ncard
            ≤ (C.incompleteDetPF U v₁).ncard * (C.incompleteDetPF U v₂).ncard :=
          C.ncard_incompleteDetPF_le_mul U hv hne hch
        _ ≤ 2 ^ C.tree.basCount v₁ * 2 ^ C.tree.basCount v₂ := Nat.mul_le_mul ih₁ ih₂
        _ = 2 ^ (C.tree.basCount v₁ + C.tree.basCount v₂) := (pow_add 2 _ _).symm
        _ = 2 ^ C.tree.basCount v := by
          rw [AttackTree.basCount_eq_add_of_isTreelike htree hne hch]

/-- Number of child-triple pair combinations formed at node `v` during bottom-up evaluation under
budget `U`: `0` at a BAS leaf, and `∏_{w ∈ Ch(v)} |C_U^D(w)|` at an internal node. -/
noncomputable def nodeCombCount {V : Type*} [Fintype V] (C : CdAttackTree V)
    (U : WithTop NNReal) (v : V) : ℕ :=
  if C.tree.nodeType v = .bas then 0
  else ∏ w ∈ C.tree.children v, (C.incompleteDetPF U w).ncard

/-- Definitional unfolding of `CdAttackTree.nodeCombCount`. -/
lemma nodeCombCount_def {V : Type*} [Fintype V] (C : CdAttackTree V) (U : WithTop NNReal) (v : V) :
    C.nodeCombCount U v =
      if C.tree.nodeType v = .bas then 0
      else ∏ w ∈ C.tree.children v, (C.incompleteDetPF U w).ncard := by rfl

/-- At a BAS leaf `v`, no child-pair combinations are performed (`nodeCombCount U v = 0`). -/
@[simp]
theorem nodeCombCount_bas {V : Type*} [Fintype V] (C : CdAttackTree V) (U : WithTop NNReal)
    {v : V} (hv : C.tree.nodeType v = .bas) :
    C.nodeCombCount U v = 0 := by
  rw [nodeCombCount_def, ite_eq_left hv]

/-- Total number of child-triple pair combinations across all nodes of `C` under budget `U`. -/
noncomputable def totalCombCount {V : Type*} [Fintype V] (C : CdAttackTree V)
    (U : WithTop NNReal) : ℕ :=
  ∑ v : V, C.nodeCombCount U v

/-- Definitional unfolding of `CdAttackTree.totalCombCount`. -/
lemma totalCombCount_def {V : Type*} [Fintype V] (C : CdAttackTree V) (U : WithTop NNReal) :
    C.totalCombCount U = ∑ v : V, C.nodeCombCount U v := by rfl

/-- At a binary internal node `v` with distinct children `v₁ ≠ v₂`, `nodeCombCount` equals the
product `|C_U^D(v₁)| · |C_U^D(v₂)|`. -/
theorem nodeCombCount_eq_mul {V : Type*} [Fintype V] (C : CdAttackTree V) (U : WithTop NNReal)
    {v v₁ v₂ : V} (hv : C.tree.nodeType v ≠ .bas) (hne : v₁ ≠ v₂)
    (hch : ∀ w : V, C.tree.graph.Adj v w ↔ w = v₁ ∨ w = v₂) :
    C.nodeCombCount U v = (C.incompleteDetPF U v₁).ncard * (C.incompleteDetPF U v₂).ncard := by
  classical
  have hfin : C.tree.children v = {v₁, v₂} := by
    ext w
    rw [AttackTree.mem_children_iff, Finset.mem_insert, Finset.mem_singleton]
    exact hch w
  rw [nodeCombCount_def, ite_eq_right hv, hfin, Finset.prod_pair hne]

/-- At every internal node `v` of a binary treelike cd-AT, at most `2 ^ C.tree.basCount v`
child-triple combinations are evaluated. -/
theorem nodeCombCount_le_two_pow_basCount {V : Type*} [Fintype V] (C : CdAttackTree V)
    (htree : C.tree.IsTreelike) (hbin : C.tree.IsBinary) (U : WithTop NNReal) {v : V}
    (hv : C.tree.nodeType v ≠ .bas) :
    C.nodeCombCount U v ≤ 2 ^ C.tree.basCount v := by
  obtain ⟨v₁, v₂, hne, hch⟩ := AttackTree.exists_two_children_adj hbin hv
  rw [C.nodeCombCount_eq_mul U hv hne hch,
    AttackTree.basCount_eq_add_of_isTreelike htree hne hch, pow_add]
  exact Nat.mul_le_mul (C.ncard_incompleteDetPF_le_two_pow_basCount htree hbin U v₁)
    (C.ncard_incompleteDetPF_le_two_pow_basCount htree hbin U v₂)

/-- Sharp additive form of the bottom-up complexity upper bound: in any finite binary treelike
cd-AT, `C.totalCombCount U + 4 ≤ 2 ^ (Fintype.card C.tree.Bas + 1)`. -/
theorem totalCombCount_add_four_le {V : Type*} [Fintype V] (C : CdAttackTree V)
    (htree : C.tree.IsTreelike) (hbin : C.tree.IsBinary) (U : WithTop NNReal) :
    C.totalCombCount U + 4 ≤ 2 ^ (Fintype.card C.tree.Bas + 1) := by
  classical
  obtain ⟨enum, hmono⟩ := AttackTree.exists_mono_nonBas_enum htree hbin
  let _ : Fintype {v : V // C.tree.nodeType v ≠ .bas} := Fintype.ofFinite _
  have hsum_sub : C.totalCombCount U =
      ∑ u : {v : V // C.tree.nodeType v ≠ .bas}, C.nodeCombCount U u.1 := by
    rw [totalCombCount_def, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun v : V ↦ C.tree.nodeType v = .bas)]
    have hbas_zero :
        ∑ v ∈ Finset.univ.filter (fun v : V ↦ C.tree.nodeType v = .bas),
          C.nodeCombCount U v = 0 :=
      Finset.sum_eq_zero fun v hv ↦ C.nodeCombCount_bas U (Finset.mem_filter.mp hv).2
    rw [hbas_zero, zero_add]
    refine (Finset.sum_bij (fun (u : {v : V // C.tree.nodeType v ≠ .bas}) _ ↦ u.1)
      (fun u _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun v hv ↦ ⟨⟨v, (Finset.mem_filter.mp hv).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)).symm
  have hsum_enum :
      ∑ u : {v : V // C.tree.nodeType v ≠ .bas}, C.nodeCombCount U u.1 =
        ∑ i : Fin (Fintype.card C.tree.Bas - 1), C.nodeCombCount U (enum i).1 :=
    (Fintype.sum_equiv enum _ _ fun _ ↦ rfl).symm
  have hle_geom :
      C.totalCombCount U ≤
        ∑ i : Fin (Fintype.card C.tree.Bas - 1), 2 ^ ((i : ℕ) + 2) := by
    rw [hsum_sub, hsum_enum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact (C.nodeCombCount_le_two_pow_basCount htree hbin U (enum i).2).trans
      (Nat.pow_le_pow_right (by decide) (AttackTree.basCount_enum_le htree hbin enum hmono i))
  have h1 : 1 ≤ Fintype.card C.tree.Bas := C.tree.one_le_card_bas
  have hexp : Fintype.card C.tree.Bas - 1 + 2 = Fintype.card C.tree.Bas + 1 := by omega
  have hgeom := sum_two_pow_add_two_eq (Fintype.card C.tree.Bas - 1)
  rw [hexp] at hgeom
  omega

/-- Sharp subtracted form of the bottom-up complexity upper bound:
`C.totalCombCount U ≤ 2 ^ (Fintype.card C.tree.Bas + 1) - 4`. -/
theorem totalCombCount_le_two_pow_sub_four {V : Type*} [Fintype V] (C : CdAttackTree V)
    (htree : C.tree.IsTreelike) (hbin : C.tree.IsBinary) (U : WithTop NNReal) :
    C.totalCombCount U ≤ 2 ^ (Fintype.card C.tree.Bas + 1) - 4 := by
  have h := C.totalCombCount_add_four_le htree hbin U
  omega

/-- Relaxed subtracted form of the bottom-up complexity upper bound:
`C.totalCombCount U ≤ 2 ^ (Fintype.card C.tree.Bas + 1) - 2`. -/
theorem totalCombCount_le_two_pow_sub_two {V : Type*} [Fintype V] (C : CdAttackTree V)
    (htree : C.tree.IsTreelike) (hbin : C.tree.IsBinary) (U : WithTop NNReal) :
    C.totalCombCount U ≤ 2 ^ (Fintype.card C.tree.Bas + 1) - 2 := by
  have h := C.totalCombCount_add_four_le htree hbin U
  omega

/-- Explicit `O(2^{|B|})` bound on total child-pair combinations:
`C.totalCombCount U ≤ 2 * 2 ^ Fintype.card C.tree.Bas`. -/
theorem totalCombCount_le_two_mul_two_pow {V : Type*} [Fintype V] (C : CdAttackTree V)
    (htree : C.tree.IsTreelike) (hbin : C.tree.IsBinary) (U : WithTop NNReal) :
    C.totalCombCount U ≤ 2 * 2 ^ Fintype.card C.tree.Bas := by
  have h := C.totalCombCount_add_four_le htree hbin U
  have hpow : 2 ^ (Fintype.card C.tree.Bas + 1) = 2 * 2 ^ Fintype.card C.tree.Bas := by ring
  omega

end ComplexityUpperBound

end CdAttackTree

section ExponentialLowerBound

private def bitSum (n : ℕ) (f : Fin n → Bool) : ℕ :=
  ∑ i : Fin n, if f i then 2 ^ (i : ℕ) else 0

private lemma bitSum_lt_two_pow (n : ℕ) (f : Fin n → Bool) : bitSum n f < 2 ^ n := by
  induction n with
  | zero => simp [bitSum]
  | succ n ih =>
    rw [bitSum, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hlt := ih (f ∘ Fin.castSucc)
    change (∑ i : Fin n, if f i.castSucc then 2 ^ (i : ℕ) else 0) < 2 ^ n at hlt
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
    cases f (Fin.last n) <;> simp <;> omega

private lemma exists_bitSum_eq (n : ℕ) : ∀ k < 2 ^ n, ∃ f : Fin n → Bool, bitSum n f = k := by
  induction n with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    exact ⟨Fin.elim0, rfl⟩
  | succ n ih =>
    intro k hk
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
    by_cases hkn : k < 2 ^ n
    · obtain ⟨g, hg⟩ := ih k hkn
      refine ⟨Fin.snoc g false, ?_⟩
      rw [bitSum, Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Bool.false_eq_true, ↓reduceIte,
        add_zero]
      exact hg
    · obtain ⟨g, hg⟩ := ih (k - 2 ^ n) (by omega)
      refine ⟨Fin.snoc g true, ?_⟩
      rw [bitSum, Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last, ↓reduceIte]
      change bitSum n g + 2 ^ n = k
      omega

private lemma bitSum_cast_nnreal (n : ℕ) (f : Fin n → Bool) :
    ((bitSum n f : ℕ) : NNReal) = ∑ i : Fin n, if f i then (2 : NNReal) ^ (i : ℕ) else 0 := by
  unfold bitSum
  push_cast
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases f i <;> simp

private lemma paretoMin_diag_two_pow (n : ℕ) :
    paretoMin {p : AttrPair | ∃ k : ℕ, k < 2 ^ n ∧ p = ⟨k, k⟩} =
      {p : AttrPair | ∃ k : ℕ, k < 2 ^ n ∧ p = ⟨k, k⟩} := by
  refine Set.Subset.antisymm (paretoMin_subset _) ?_
  rintro p ⟨k₁, hk₁, rfl⟩
  rw [mem_paretoMin_iff]
  refine ⟨⟨k₁, hk₁, rfl⟩, ?_⟩
  rintro q ⟨k₂, _, rfl⟩ hlt
  rw [AttrPair.lt_iff] at hlt
  rcases hlt with ⟨hc, hd, hstrict | hstrict⟩
  · exact hd.not_gt hstrict
  · exact hc.not_gt hstrict

private lemma ncard_diag_two_pow (n : ℕ) :
    {p : AttrPair | ∃ k : ℕ, k < 2 ^ n ∧ p = ⟨k, k⟩}.ncard = 2 ^ n := by
  have heq : {p : AttrPair | ∃ k : ℕ, k < 2 ^ n ∧ p = ⟨k, k⟩} =
      (fun k : ℕ ↦ (⟨k, k⟩ : AttrPair)) '' (Finset.range (2 ^ n) : Set ℕ) := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, Finset.mem_range]
    exact ⟨fun ⟨k, hk, hp⟩ ↦ ⟨k, hk, hp.symm⟩, fun ⟨k, hk, hp⟩ ↦ ⟨k, hk, hp.symm⟩⟩
  have hinj : Function.Injective (fun k : ℕ ↦ (⟨k, k⟩ : AttrPair)) := fun k₁ k₂ h ↦
    Nat.cast_injective (congrArg AttrPair.cost h)
  rw [heq, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset, Finset.card_range]

/-- Underlying `n`-ary star `OR` attack tree on `Option (Fin n)` with root `none` and `n` BAS
children `some i`. -/
@[expose]
def expStarAT (n : ℕ) (hn : 0 < n) : AttackTree (Option (Fin n)) where
  graph := ⟨fun u w ↦ u = none ∧ w.isSome⟩
  root := none
  nodeType
    | none => .or
    | some _ => .bas
  acyclic v hvv := by
    have hstep : ∀ {a b : Option (Fin n)}, a = none ∧ b.isSome = true → a = none ∧ b ≠ none := by
      rintro a (_ | i) ⟨rfl, hb⟩
      · simp at hb
      · exact ⟨rfl, by simp⟩
    have htr : ∀ {a b : Option (Fin n)},
        TransGen (fun u w : Option (Fin n) ↦ u = none ∧ w.isSome = true) a b →
          a = none ∧ b ≠ none := by
      intro a b h
      induction h with
      | single hab => exact hstep hab
      | tail _ hbc ih => exact absurd (hstep hbc).1 ih.2
    exact (htr hvv).2 (htr hvv).1
  reachable_from_root
    | none => .refl
    | some _ => .single ⟨rfl, rfl⟩
  bas_iff_isSink
    | none =>
      ⟨fun h ↦ (nomatch h),
       fun h ↦ False.elim (h.not_adj (some ⟨0, hn⟩) ⟨rfl, rfl⟩)⟩
    | some _ => ⟨fun _ _ ⟨hu, _⟩ ↦ by simp at hu, fun _ ↦ rfl⟩

/-- Star `OR` cd-AT with root `none = OR(some 0, ..., some (n - 1))` of zero gate damage and BAS
leaves `some i` having `cost = damage = 2 ^ i`. -/
@[expose]
noncomputable def expStarCD (n : ℕ) (hn : 0 < n) : CdAttackTree (Option (Fin n)) where
  tree := expStarAT n hn
  cost b := match b.1 with
    | some i => (2 : NNReal) ^ (i : ℕ)
    | none => 0
  damage
    | none => 0
    | some i => (2 : NNReal) ^ (i : ℕ)

/-- Definitional unfolding of `expStarCD`. -/
lemma expStarCD_def (n : ℕ) (hn : 0 < n) :
    expStarCD n hn =
      { tree := expStarAT n hn
        cost := fun b ↦ match b.1 with | some i => (2 : NNReal) ^ (i : ℕ) | none => 0
        damage := fun | none => 0 | some i => (2 : NNReal) ^ (i : ℕ) } := by rfl

private def expStarBasEquiv (n : ℕ) (hn : 0 < n) : Fin n ≃ (expStarCD n hn).tree.Bas where
  toFun i := ⟨some i, rfl⟩
  invFun b := match hb : b.1 with
    | some i => i
    | none => False.elim (by have := b.2; rw [hb] at this; nomatch this)
  left_inv _ := rfl
  right_inv := fun ⟨v, hv⟩ ↦ by
    cases v with
    | none => nomatch hv
    | some _ => rfl

/-- `expStarCD n hn` has exactly `n` basic attack steps. -/
theorem expStarCD_card_bas (n : ℕ) (hn : 0 < n) :
    Fintype.card (expStarCD n hn).tree.Bas = n := by
  rw [← Fintype.card_congr (expStarBasEquiv n hn), Fintype.card_fin]

/-- Attribute-pair evaluation on `expStarCD n hn`: every attack `x` has both total cost and total
damage equal to `∑ i : Fin n, if x ⟨some i, rfl⟩ then 2 ^ i else 0`. -/
theorem expStarCD_evalAttr (n : ℕ) (hn : 0 < n) (x : (expStarCD n hn).tree.Attack) :
    (expStarCD n hn).evalAttr x =
      ⟨∑ i : Fin n, if x ⟨some i, rfl⟩ then (2 : NNReal) ^ (i : ℕ) else 0,
       ∑ i : Fin n, if x ⟨some i, rfl⟩ then (2 : NNReal) ^ (i : ℕ) else 0⟩ := by
  apply AttrPair.ext
  · rw [CdAttackTree.evalAttr_cost, CdAttackTree.totalCost_def]
    exact (Fintype.sum_equiv (expStarBasEquiv n hn) _ _ fun _ ↦ rfl).symm
  · rw [CdAttackTree.evalAttr_damage, CdAttackTree.totalDamage_def, Fintype.sum_option]
    have hnone :
        (if (expStarCD n hn).tree.structureFun x none then (expStarCD n hn).damage none else 0) =
          0 := by
      change (if (expStarAT n hn).structureFun x none then (0 : NNReal) else 0) = 0
      simp
    rw [hnone, zero_add]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsf := AttackTree.structureFun_bas x
      (show (expStarCD n hn).tree.nodeType (some i) = .bas from rfl)
    exact congrArg (fun b : Bool ↦ if b then (2 : NNReal) ^ (i : ℕ) else 0) hsf

/-- The attainable attribute pairs of `expStarCD n hn` form the diagonal
`{(k, k) | k < 2 ^ n}`. -/
theorem range_expStarCD_evalAttr (n : ℕ) (hn : 0 < n) :
    Set.range (expStarCD n hn).evalAttr =
      {p : AttrPair | ∃ k : ℕ, k < 2 ^ n ∧ p = ⟨k, k⟩} := by
  ext p
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, rfl⟩
    let f : Fin n → Bool := fun i ↦ x ⟨some i, rfl⟩
    refine ⟨bitSum n f, bitSum_lt_two_pow n f, ?_⟩
    rw [expStarCD_evalAttr, ← bitSum_cast_nnreal]
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨f, rfl⟩ := exists_bitSum_eq n k hk
    let x : (expStarCD n hn).tree.Attack := fun b ↦ f ((expStarBasEquiv n hn).symm b)
    refine ⟨x, ?_⟩
    have hx : ∀ i : Fin n, x ⟨some i, rfl⟩ = f i := fun i ↦
      congrArg f ((expStarBasEquiv n hn).symm_apply_apply i)
    rw [expStarCD_evalAttr]
    simp only [hx, ← bitSum_cast_nnreal]

/-- Every attainable attribute pair of `expStarCD n hn` is Pareto-optimal (`PF = E(A)`). -/
theorem expStarCD_cdpf (n : ℕ) (hn : 0 < n) :
    (expStarCD n hn).cdpf = Set.range (expStarCD n hn).evalAttr := by
  rw [CdAttackTree.cdpf_def, range_expStarCD_evalAttr, paretoMin_diag_two_pow]

/-- The Pareto front of `expStarCD n hn` has exact cardinality `2 ^ n`. -/
theorem ncard_expStarCD_cdpf (n : ℕ) (hn : 0 < n) :
    (expStarCD n hn).cdpf.ncard = 2 ^ n := by
  rw [expStarCD_cdpf, range_expStarCD_evalAttr, ncard_diag_two_pow]

/-- Adjacency relation for the binary caterpillar `OR`-tree on `Fin n ⊕ Fin (n - 1)`:
internal gate `.inr j` (`j < n - 1`) has left child `.inl j` and right child `.inr (j + 1)` when
`j + 1 < n - 1`, or `.inl (n - 1)` when `j + 1 = n - 1`. -/
@[expose]
def expBinaryAdj (n : ℕ) : (Fin n ⊕ Fin (n - 1)) → (Fin n ⊕ Fin (n - 1)) → Prop
  | .inl _, _ => False
  | .inr j, .inl i => i.1 = j.1 ∨ (¬ j.1 + 1 < n - 1 ∧ i.1 = n - 1)
  | .inr j, .inr k => j.1 + 1 < n - 1 ∧ k.1 = j.1 + 1

private def expBinaryRank (n : ℕ) : Fin n ⊕ Fin (n - 1) → ℕ
  | .inr j => j.1
  | .inl i => n + i.1

private lemma expBinaryAdj_rank_lt {n : ℕ} {u w : Fin n ⊕ Fin (n - 1)} (h : expBinaryAdj n u w) :
    expBinaryRank n u < expBinaryRank n w := by
  cases u with
  | inl i => cases h
  | inr j =>
    cases w with
    | inl i => dsimp only [expBinaryRank]; omega
    | inr k =>
      dsimp only [expBinaryAdj] at h
      dsimp only [expBinaryRank]
      omega

private lemma expBinary_reachable_inr {n : ℕ} (h0 : 0 < n - 1) :
    ∀ (k : ℕ) (hk : k < n - 1),
      ReflTransGen (expBinaryAdj n) (.inr ⟨0, h0⟩) (.inr ⟨k, hk⟩) := by
  intro k
  induction k with
  | zero => intro _; exact .refl
  | succ k ih =>
    intro hk1
    have hk : k < n - 1 := by omega
    refine (ih hk).tail ?_
    exact ⟨hk1, rfl⟩

/-- Binary treelike caterpillar `OR`-tree on `Fin n ⊕ Fin (n - 1)` (`n ≥ 1`), binarizing
`expStarAT n hn` while preserving the `n` BAS leaves `.inl i`. -/
@[expose]
def expBinaryAT (n : ℕ) (hn : 0 < n) : AttackTree (Fin n ⊕ Fin (n - 1)) where
  graph := ⟨expBinaryAdj n⟩
  root := if h1 : n = 1 then .inl ⟨0, hn⟩ else .inr ⟨0, by omega⟩
  nodeType
    | .inl _ => .bas
    | .inr _ => .or
  acyclic v hvv := by
    have htr : ∀ {a b : Fin n ⊕ Fin (n - 1)},
        TransGen (expBinaryAdj n) a b → expBinaryRank n a < expBinaryRank n b := by
      intro a b h
      induction h with
      | single hab => exact expBinaryAdj_rank_lt hab
      | tail _ hbc ih => exact ih.trans (expBinaryAdj_rank_lt hbc)
    exact lt_irrefl _ (htr hvv)
  reachable_from_root v := by
    split_ifs with h1
    · subst h1
      rcases v with ⟨i, hi⟩ | ⟨j, hj⟩
      · have hi0 : i = 0 := by omega
        subst hi0
        exact .refl
      · omega
    · have h0 : 0 < n - 1 := by omega
      rcases v with i | ⟨k, hk⟩
      · by_cases hi : i.1 < n - 1
        · exact (expBinary_reachable_inr h0 i.1 hi).tail (.inl rfl)
        · have hi_eq : i.1 = n - 1 := by omega
          have hlast : n - 2 < n - 1 := by omega
          refine (expBinary_reachable_inr h0 (n - 2) hlast).tail (.inr ⟨?_, hi_eq⟩)
          dsimp only
          omega
      · exact expBinary_reachable_inr h0 k hk
  bas_iff_isSink
    | .inl _ => ⟨fun _ _ hw ↦ hw, fun _ ↦ rfl⟩
    | .inr j =>
      ⟨fun h ↦ (nomatch h),
       fun h ↦ False.elim (h.not_adj (.inl ⟨j.1, by omega⟩) (.inl rfl))⟩

/-- Binary treelike cd-AT family on `Fin n ⊕ Fin (n - 1)` (`n ≥ 1`): internal caterpillar
`OR`-gates `.inr j` have zero damage, and BAS leaves `.inl i` have `cost = damage = 2 ^ i`. -/
@[expose]
noncomputable def expBinaryCD (n : ℕ) (hn : 0 < n) : CdAttackTree (Fin n ⊕ Fin (n - 1)) where
  tree := expBinaryAT n hn
  cost b := match b.1 with
    | .inl i => (2 : NNReal) ^ (i : ℕ)
    | .inr _ => 0
  damage
    | .inl i => (2 : NNReal) ^ (i : ℕ)
    | .inr _ => 0

/-- Definitional unfolding of `expBinaryCD`. -/
lemma expBinaryCD_def (n : ℕ) (hn : 0 < n) :
    expBinaryCD n hn =
      { tree := expBinaryAT n hn
        cost := fun b ↦ match b.1 with | .inl i => (2 : NNReal) ^ (i : ℕ) | .inr _ => 0
        damage := fun | .inl i => (2 : NNReal) ^ (i : ℕ) | .inr _ => 0 } := by rfl

/-- `expBinaryCD n hn` is treelike (`IsTreelike`). -/
theorem expBinaryAT_isTreelike (n : ℕ) (hn : 0 < n) : (expBinaryCD n hn).tree.IsTreelike := by
  refine ⟨(expBinaryAT n hn).acyclic, fun u₁ u₂ w h₁ h₂ ↦ ?_⟩
  rcases u₁ with _ | j₁
  · exact False.elim h₁
  · rcases u₂ with _ | j₂
    · exact False.elim h₂
    · congr 1
      apply Fin.ext
      rcases w with i | k
      · dsimp only [expBinaryCD, expBinaryAT, expBinaryAdj] at h₁ h₂
        omega
      · dsimp only [expBinaryCD, expBinaryAT, expBinaryAdj] at h₁ h₂
        omega

/-- `expBinaryCD n hn` is binary (`IsBinary`). -/
theorem expBinaryAT_isBinary (n : ℕ) (hn : 0 < n) : (expBinaryCD n hn).tree.IsBinary := by
  change (expBinaryAT n hn).IsBinary
  intro v
  rcases v with i | j
  · left
    exact Finset.card_eq_zero.mpr (AttackTree.children_eq_empty_iff.mpr rfl)
  · right
    by_cases hj : j.1 + 1 < n - 1
    · have hch : (expBinaryAT n hn).children (.inr j) =
          {.inl ⟨j.1, by omega⟩, .inr ⟨j.1 + 1, hj⟩} := by
        ext w
        rw [AttackTree.mem_children_iff, Finset.mem_insert, Finset.mem_singleton]
        rcases w with i | k <;> simp only [expBinaryAT, expBinaryAdj, Sum.inl.injEq, Sum.inr.injEq,
          reduceCtorEq, or_false, false_or, Fin.ext_iff]
        · omega
        · exact ⟨fun ⟨_, hk⟩ ↦ hk, fun hk ↦ ⟨hj, hk⟩⟩
      rw [hch, Finset.card_pair (by simp)]
    · have hch : (expBinaryAT n hn).children (.inr j) =
          {.inl ⟨j.1, by omega⟩, .inl ⟨n - 1, by omega⟩} := by
        ext w
        rw [AttackTree.mem_children_iff, Finset.mem_insert, Finset.mem_singleton]
        rcases w with i | k <;> simp only [expBinaryAT, expBinaryAdj, Sum.inl.injEq, reduceCtorEq,
          or_false, Fin.ext_iff]
        · exact ⟨fun h ↦ h.elim .inl fun ⟨_, hi⟩ ↦ .inr hi,
            fun h ↦ h.elim .inl fun hi ↦ .inr ⟨hj, hi⟩⟩
        · exact ⟨fun ⟨h, _⟩ ↦ absurd h hj, False.elim⟩
      have hne : (Sum.inl ⟨j.1, by omega⟩ : Fin n ⊕ Fin (n - 1)) ≠ .inl ⟨n - 1, by omega⟩ := by
        simp only [ne_eq, Sum.inl.injEq, Fin.ext_iff]
        omega
      rw [hch, Finset.card_pair hne]

private def expBinaryBasEquiv (n : ℕ) (hn : 0 < n) : Fin n ≃ (expBinaryCD n hn).tree.Bas where
  toFun i := ⟨.inl i, rfl⟩
  invFun b := match hb : b.1 with
    | .inl i => i
    | .inr _ => False.elim (by have := b.2; rw [hb] at this; nomatch this)
  left_inv _ := rfl
  right_inv := fun ⟨v, hv⟩ ↦ by
    cases v with
    | inl _ => rfl
    | inr _ => nomatch hv

/-- `expBinaryCD n hn` has `n` basic attack steps. -/
theorem expBinaryCD_card_bas (n : ℕ) (hn : 0 < n) :
    Fintype.card (expBinaryCD n hn).tree.Bas = n := by
  rw [← Fintype.card_congr (expBinaryBasEquiv n hn), Fintype.card_fin]

/-- Attribute-pair evaluation on `expBinaryCD n hn`: every attack `x` has both cost and damage
equal to `∑ i : Fin n, if x ⟨.inl i, rfl⟩ then 2 ^ i else 0`. -/
theorem expBinaryCD_evalAttr (n : ℕ) (hn : 0 < n) (x : (expBinaryCD n hn).tree.Attack) :
    (expBinaryCD n hn).evalAttr x =
      ⟨∑ i : Fin n, if x ⟨.inl i, rfl⟩ then (2 : NNReal) ^ (i : ℕ) else 0,
       ∑ i : Fin n, if x ⟨.inl i, rfl⟩ then (2 : NNReal) ^ (i : ℕ) else 0⟩ := by
  apply AttrPair.ext
  · rw [CdAttackTree.evalAttr_cost, CdAttackTree.totalCost_def]
    exact (Fintype.sum_equiv (expBinaryBasEquiv n hn) _ _ fun _ ↦ rfl).symm
  · rw [CdAttackTree.evalAttr_damage, CdAttackTree.totalDamage_def, Fintype.sum_sum_type]
    have hinr : (∑ j : Fin (n - 1),
        if (expBinaryCD n hn).tree.structureFun x (.inr j) then (expBinaryCD n hn).damage (.inr j)
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      change (if (expBinaryAT n hn).structureFun x (.inr j) then (0 : NNReal) else 0) = 0
      simp
    rw [hinr, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsf := AttackTree.structureFun_bas x
      (show (expBinaryCD n hn).tree.nodeType (.inl i) = .bas from rfl)
    exact congrArg (fun b : Bool ↦ if b then (2 : NNReal) ^ (i : ℕ) else 0) hsf

/-- The attainable attribute pairs of `expBinaryCD n hn` form the diagonal
`{(k, k) | k < 2 ^ n}`. -/
theorem range_expBinaryCD_evalAttr (n : ℕ) (hn : 0 < n) :
    Set.range (expBinaryCD n hn).evalAttr =
      {p : AttrPair | ∃ k : ℕ, k < 2 ^ n ∧ p = ⟨k, k⟩} := by
  ext p
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, rfl⟩
    let f : Fin n → Bool := fun i ↦ x ⟨.inl i, rfl⟩
    refine ⟨bitSum n f, bitSum_lt_two_pow n f, ?_⟩
    rw [expBinaryCD_evalAttr, ← bitSum_cast_nnreal]
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨f, rfl⟩ := exists_bitSum_eq n k hk
    let x : (expBinaryCD n hn).tree.Attack := fun b ↦ f ((expBinaryBasEquiv n hn).symm b)
    refine ⟨x, ?_⟩
    have hx : ∀ i : Fin n, x ⟨.inl i, rfl⟩ = f i := fun i ↦
      congrArg f ((expBinaryBasEquiv n hn).symm_apply_apply i)
    rw [expBinaryCD_evalAttr]
    simp only [hx, ← bitSum_cast_nnreal]

/-- Every attainable attribute pair of `expBinaryCD n hn` is Pareto-optimal. -/
theorem expBinaryCD_cdpf (n : ℕ) (hn : 0 < n) :
    (expBinaryCD n hn).cdpf = Set.range (expBinaryCD n hn).evalAttr := by
  rw [CdAttackTree.cdpf_def, range_expBinaryCD_evalAttr, paretoMin_diag_two_pow]

/-- Exponential Pareto-front lower bound on binary treelike cd-ATs: `(expBinaryCD n hn).cdpf` has
exact cardinality `2 ^ n`. -/
theorem ncard_expBinaryCD_cdpf (n : ℕ) (hn : 0 < n) :
    (expBinaryCD n hn).cdpf.ncard = 2 ^ n := by
  rw [expBinaryCD_cdpf, range_expBinaryCD_evalAttr, ncard_diag_two_pow]

/-- Tightness of the nodewise `2^{|B|}` table bound at the root of `expBinaryCD n hn`:
`((expBinaryCD n hn).incompleteDetPF ⊤ (expBinaryCD n hn).tree.root).ncard = 2 ^ n`. -/
theorem ncard_expBinaryCD_incompleteDetPF_root (n : ℕ) (hn : 0 < n) :
    ((expBinaryCD n hn).incompleteDetPF ⊤ (expBinaryCD n hn).tree.root).ncard = 2 ^ n := by
  let C := expBinaryCD n hn
  have htree := expBinaryAT_isTreelike n hn
  have hbin := expBinaryAT_isBinary n hn
  have hfin := C.incompleteDetPF_finite ⊤ C.tree.root
  have hupper : (C.incompleteDetPF ⊤ C.tree.root).ncard ≤ 2 ^ n := by
    have h := C.ncard_incompleteDetPF_le_two_pow_basCount htree hbin ⊤ C.tree.root
    rw [AttackTree.basCount_root, expBinaryCD_card_bas] at h
    exact h
  have hlower : 2 ^ n ≤ (C.incompleteDetPF ⊤ C.tree.root).ncard := by
    calc
      2 ^ n = C.cdpf.ncard := (ncard_expBinaryCD_cdpf n hn).symm
      _ = (paretoMin (DTrip.toAttrPair '' C.incompleteDetPF ⊤ C.tree.root)).ncard := by
        rw [C.cdpf_eq_paretoMin_proj_incompleteDetPF htree hbin]
      _ ≤ (DTrip.toAttrPair '' C.incompleteDetPF ⊤ C.tree.root).ncard :=
        Set.ncard_le_ncard (paretoMin_subset _) (hfin.image _)
      _ ≤ (C.incompleteDetPF ⊤ C.tree.root).ncard := Set.ncard_image_le hfin
  exact le_antisymm hupper hlower

end ExponentialLowerBound

end Papers.arxiv_2304_05812

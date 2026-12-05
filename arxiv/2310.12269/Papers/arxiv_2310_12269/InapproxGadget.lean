module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergely Csáji, Frederik Glitzner,
   "Weakly-Popular and Super-Popular Matchings with Ties and Their Connection to Stable
   Matchings", arXiv:2310.12269, https://arxiv.org/abs/2310.12269. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_12269.WeakPopGadget
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Inapproximability Gadget, Claims 8 & 9, and Matching Augmentation (Section 5)

Algebraic core of Section 5 (`main.tex:476-550`) of Gergely Csáji and Frederik Glitzner,
"Weakly-Popular and Super-Popular Matchings with Ties and Their Connection to Stable Matchings"
(`arXiv:2310.12269`):

* `inapproxGadget`: the bipartite preference instance $I'$ constructed from a balanced bipartite
  graph $G = (U, W, E)$ with $|U| = |W| = 2m$ (Figure 1, `main.tex:496-509`).
* **Claim 8** (`inapprox_claim8`, `otherdir`, `main.tex:514-524`): every weakly-popular matching
  $M'$ in $I'$ induces a maximal matching $M$ in $G$ with $|M'| + |M| \le 5m$.
* **Claim 9** (`inapprox_claim9`, `onedir`, `main.tex:526-544`): every maximal matching $M$ in
  $G$ of size $k \ge m$ extends to a weakly-popular matching $M'$ in $I'$ of size $5m - k$.
* `exists_augment_matching` and `exists_maximalMatching_eq_of_le`: augmenting-path extension of
  maximal matchings when a larger matching exists (`main.tex:547`).
* `dupBipGraph` and `dupBipGraph_maximalMatching_iff`: balanced graph duplication reducing
  arbitrary $n$ to even $2n$ (`main.tex:496`).
* `inapprox_eps_threshold_counterexample` and `inapprox_eps_threshold_valid`: arithmetic note on
  the threshold $\varepsilon < 1/4$ (vs. $\varepsilon < 1/2$ printed in `main.tex:549`).
-/

open Finset

namespace Papers.arxiv_2310_12269

public section

/-! ### Algebraic gadget `inapproxGadget` (Figure 1, `main.tex:496-509`) -/

/-- Edge type of the Section 5 inapproximability gadget `inapproxGadget G m` (`main.tex:496`):
* `orig e`: original edge $(u_i, w_j) \in E$;
* `ww' w`: leaf edge $(w'_i, w_i)$;
* `uu' u j`: cross edge $(u_i, u'_j)$;
* `u'z j`: gadget edge $(z_j, u'_j)$;
* `zz' j`: leaf edge $(z_j, z'_j)$. -/
inductive InapproxEdge (U W E : Type*) (m : ℕ) where
  | orig (e : E)
  | ww' (w : W)
  | uu' (u : U) (j : Fin m)
  | u'z (j : Fin m)
  | zz' (j : Fin m)
  deriving DecidableEq

/-- Equivalence identifying `InapproxEdge U W E m` with a sum type, yielding `Fintype`. -/
def InapproxEdge.equivSum (U W E : Type*) (m : ℕ) :
    InapproxEdge U W E m ≃ E ⊕ W ⊕ (U × Fin m) ⊕ Fin m ⊕ Fin m where
  toFun
    | .orig e => .inl e
    | .ww' w => .inr (.inl w)
    | .uu' u j => .inr (.inr (.inl (u, j)))
    | .u'z j => .inr (.inr (.inr (.inl j)))
    | .zz' j => .inr (.inr (.inr (.inr j)))
  invFun
    | .inl e => .orig e
    | .inr (.inl w) => .ww' w
    | .inr (.inr (.inl (u, j))) => .uu' u j
    | .inr (.inr (.inr (.inl j))) => .u'z j
    | .inr (.inr (.inr (.inr j))) => .zz' j
  left_inv := by rintro (e | w | ⟨u, j⟩ | j | j) <;> rfl
  right_inv := by rintro (e | w | ⟨u, j⟩ | j | j) <;> rfl

/-- `Fintype` instance for `InapproxEdge U W E m` when `U`, `W`, `E` are finite. -/
@[instance_reducible]
noncomputable def InapproxEdge.fintype (U W E : Type*) (m : ℕ)
    [Fintype U] [Fintype W] [Fintype E] : Fintype (InapproxEdge U W E m) :=
  Fintype.ofEquiv _ (InapproxEdge.equivSum U W E m).symm

/-- The Section 5 preference instance $I'$ constructed from $G = (U, W, E)$ with parameter
$m = n/2$ (Figure 1, `main.tex:496-509`).
* Side 1 (`U ⊕ W ⊕ Fin m`): `inl u` $= u_i$, `inr (inl w)` $= w'_i$, `inr (inr j)` $= z_j$.
* Side 2 (`W ⊕ Fin m ⊕ Fin m`): `inl w` $= w_i$, `inr (inl j)` $= u'_j$,
  `inr (inr j)` $= z'_j$. -/
@[expose] def inapproxGadget {U W E : Type*} (G : BipartiteGraph U W E) (m : ℕ) :
    PrefInstance (U ⊕ W ⊕ Fin m) (W ⊕ Fin m ⊕ Fin m) (InapproxEdge U W E m) where
  graph :=
    { uEnd := fun e => match e with
        | .orig e => .inl (G.uEnd e)
        | .ww' w => .inr (.inl w)
        | .uu' u _ => .inl u
        | .u'z j => .inr (.inr j)
        | .zz' j => .inr (.inr j)
      wEnd := fun e => match e with
        | .orig e => .inl (G.wEnd e)
        | .ww' w => .inl w
        | .uu' _ j => .inr (.inl j)
        | .u'z j => .inr (.inl j)
        | .zz' j => .inr (.inr j) }
  valU e := match e with
    | .orig _ => 2
    | .ww' _ => 1
    | .uu' _ _ => 1
    | .u'z _ => 2
    | .zz' _ => 1
  valW e := match e with
    | .orig _ => 2
    | .ww' _ => 1
    | .uu' _ _ => 1
    | .u'z _ => 2
    | .zz' _ => 1
  emptyU _ := -1
  emptyW _ := -1
  valU_nonneg e := by cases e <;> norm_num
  valW_nonneg e := by cases e <;> norm_num
  emptyU_nonpos _ := by norm_num
  emptyW_nonpos _ := by norm_num

@[simp] theorem inapproxGadget_uEnd_orig {U W E : Type*} (G : BipartiteGraph U W E) (m : ℕ)
    (e : E) : (inapproxGadget G m).graph.uEnd (.orig e) = .inl (G.uEnd e) := rfl
@[simp] theorem inapproxGadget_uEnd_ww' {U W E : Type*} (G : BipartiteGraph U W E) (m : ℕ) (w : W) :
    (inapproxGadget G m).graph.uEnd (.ww' w) = .inr (.inl w) := rfl
@[simp] theorem inapproxGadget_uEnd_uu' {U W E : Type*} (G : BipartiteGraph U W E) (m : ℕ)
    (u : U) (j : Fin m) : (inapproxGadget G m).graph.uEnd (.uu' u j) = .inl u := rfl
@[simp] theorem inapproxGadget_uEnd_u'z {U W E : Type*} (G : BipartiteGraph U W E) (m : ℕ)
    (j : Fin m) : (inapproxGadget G m).graph.uEnd (.u'z j) = .inr (.inr j) := rfl
@[simp] theorem inapproxGadget_uEnd_zz' {U W E : Type*} (G : BipartiteGraph U W E) (m : ℕ)
    (j : Fin m) : (inapproxGadget G m).graph.uEnd (.zz' j) = .inr (.inr j) := rfl
@[simp] theorem inapproxGadget_wEnd_orig {U W E : Type*} (G : BipartiteGraph U W E) (m : ℕ)
    (e : E) : (inapproxGadget G m).graph.wEnd (.orig e) = .inl (G.wEnd e) := rfl
@[simp] theorem inapproxGadget_wEnd_ww' {U W E : Type*} (G : BipartiteGraph U W E) (m : ℕ) (w : W) :
    (inapproxGadget G m).graph.wEnd (.ww' w) = .inl w := rfl
@[simp] theorem inapproxGadget_wEnd_uu' {U W E : Type*} (G : BipartiteGraph U W E) (m : ℕ)
    (u : U) (j : Fin m) : (inapproxGadget G m).graph.wEnd (.uu' u j) = .inr (.inl j) := rfl
@[simp] theorem inapproxGadget_wEnd_u'z {U W E : Type*} (G : BipartiteGraph U W E) (m : ℕ)
    (j : Fin m) : (inapproxGadget G m).graph.wEnd (.u'z j) = .inr (.inl j) := rfl
@[simp] theorem inapproxGadget_wEnd_zz' {U W E : Type*} (G : BipartiteGraph U W E) (m : ℕ)
    (j : Fin m) : (inapproxGadget G m).graph.wEnd (.zz' j) = .inr (.inr j) := rfl

theorem strictAcceptable_inapproxGadget {U W E : Type*} (G : BipartiteGraph U W E) (m : ℕ) :
    (inapproxGadget G m).StrictAcceptable :=
  ⟨fun e => by cases e <;> (dsimp [inapproxGadget]; norm_num),
   fun e => by cases e <;> (dsimp [inapproxGadget]; norm_num)⟩

/-! ### Claim 8 (`otherdir`, `main.tex:514-524`) -/

/-- **Claim 8** (`otherdir`, `main.tex:514-524`): If $M'$ is a weakly-popular matching in
`inapproxGadget G m` where $|U| = |W| = 2m$, then the restriction $M$ of $M'$ to $G$ is a
maximal matching in $G$ satisfying $|M'| + |M| \le 5m$ (so $|M'| \ge 5m - k \implies |M| \le k$).
-/
theorem inapprox_claim8 {U W E : Type*} [Fintype U] [Fintype W]
    {G : BipartiteGraph U W E} {m : ℕ}
    (hU : Fintype.card U = 2 * m) (hW : Fintype.card W = 2 * m)
    {M' : Finset (InapproxEdge U W E m)} (hM'pop : (inapproxGadget G m).IsWeaklyPopular M') :
    ∃ M : Finset E, G.IsMaximalMatching M ∧ M'.card + M.card ≤ 5 * m := by
  classical
  let G' := inapproxGadget G m
  have hM' : G'.graph.IsMatching M' := hM'pop.isMatching
  have hM'max : G'.graph.IsMaximalMatching M' :=
    hM'pop.isMaximalMatching (strictAcceptable_inapproxGadget G m)
  let M : Finset E := M'.biUnion fun d => match d with | .orig e => {e} | _ => ∅
  have hM_mem : ∀ e, e ∈ M ↔ InapproxEdge.orig e ∈ M' := by
    intro e; simp only [M, Finset.mem_biUnion]
    constructor
    · rintro ⟨d, hd, he⟩
      cases d with
      | orig e' =>
        have : e = e' := Finset.mem_singleton.1 he
        subst this; exact hd
      | _ => simp at he
    · intro h; exact ⟨.orig e, h, Finset.mem_singleton_self e⟩
  have hM : G.IsMatching M := by
    constructor
    · intro e₁ h₁ e₂ h₂ hu
      have hEq := hM'.uEnd_inj (.orig e₁) ((hM_mem e₁).1 h₁) (.orig e₂) ((hM_mem e₂).1 h₂)
        (congrArg Sum.inl hu)
      cases hEq; rfl
    · intro e₁ h₁ e₂ h₂ hw
      have hEq := hM'.wEnd_inj (.orig e₁) ((hM_mem e₁).1 h₁) (.orig e₂) ((hM_mem e₂).1 h₂)
        (congrArg Sum.inl hw)
      cases hEq; rfl
  -- Cardinality bound `M'.card + M.card ≤ 5 * m`.
  have hCard : M'.card + M.card ≤ 5 * m := by
    let S_orig := M'.filter fun d => match d with | .orig _ => true | _ => false
    let S_ww := M'.filter fun d => match d with | .ww' _ => true | _ => false
    let S_uu := M'.filter fun d => match d with | .uu' _ _ => true | _ => false
    let S_z := M'.filter fun d => match d with | .u'z _ => true | .zz' _ => true | _ => false
    have hSubAll : M' ⊆ S_orig ∪ (S_ww ∪ (S_uu ∪ S_z)) := by
      intro d hd
      cases d with
      | orig e => exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hd, rfl⟩)
      | ww' w => exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_filter.2 ⟨hd, rfl⟩))
      | uu' u j => exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hd, rfl⟩)))
      | u'z j => exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hd, rfl⟩)))
      | zz' j => exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hd, rfl⟩)))
    have hOrigCard : S_orig.card = M.card := by
      have hEq : S_orig = M.map ⟨InapproxEdge.orig, fun _ _ h => by cases h; rfl⟩ := by
        ext d
        cases d with
        | orig e =>
          simp only [S_orig, Finset.mem_filter, Finset.mem_map]
          constructor
          · intro h; exact ⟨e, (hM_mem e).2 h.1, rfl⟩
          · rintro ⟨a, ha, hEq⟩; cases hEq; exact ⟨(hM_mem e).1 ha, trivial⟩
        | _ => simp [S_orig]
      rw [hEq, Finset.card_map]
    -- Inject `S_orig ∪ S_ww` via `G'.graph.wEnd` into `Finset.univ.map Sum.inl`.
    have hWWCard : S_ww.card + M.card ≤ 2 * m := by
      have hDisj : Disjoint S_orig S_ww := by
        rw [Finset.disjoint_left]; intro d h1 h2
        cases d <;> simp [S_orig, S_ww] at h1 h2
      have hinj : Set.InjOn G'.graph.wEnd ((S_orig ∪ S_ww : Finset _) : Set _) := by
        intro d₁ h₁ d₂ h₂ hw
        have hm1 : d₁ ∈ M' := by
          rcases Finset.mem_union.1 h₁ with h | h <;> exact (Finset.mem_filter.1 h).1
        have hm2 : d₂ ∈ M' := by
          rcases Finset.mem_union.1 h₂ with h | h <;> exact (Finset.mem_filter.1 h).1
        exact hM'.wEnd_inj d₁ hm1 d₂ hm2 hw
      have hSub : (S_orig ∪ S_ww).image G'.graph.wEnd ⊆
          (Finset.univ : Finset W).map ⟨Sum.inl, Sum.inl_injective⟩ := by
        intro y hy
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hy
        rcases Finset.mem_union.1 hd with h | h
        · cases d with
          | orig e => exact Finset.mem_map.2 ⟨G.wEnd e, Finset.mem_univ _, rfl⟩
          | _ => simp [S_orig] at h
        · cases d with
          | ww' w => exact Finset.mem_map.2 ⟨w, Finset.mem_univ _, rfl⟩
          | _ => simp [S_ww] at h
      calc S_ww.card + M.card = S_orig.card + S_ww.card := by rw [hOrigCard]; omega
        _ = (S_orig ∪ S_ww).card := (Finset.card_union_of_disjoint hDisj).symm
        _ = ((S_orig ∪ S_ww).image G'.graph.wEnd).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ ((Finset.univ : Finset W).map ⟨Sum.inl, Sum.inl_injective⟩).card :=
            Finset.card_le_card hSub
        _ = 2 * m := by rw [Finset.card_map, Finset.card_univ, hW]
    -- `S_orig ∪ S_uu` injects via `G'.graph.uEnd` into `Finset.univ.map Sum.inl`.
    have hUUCard : S_uu.card + M.card ≤ 2 * m := by
      have hDisj : Disjoint S_orig S_uu := by
        rw [Finset.disjoint_left]; intro d h1 h2
        cases d <;> simp [S_orig, S_uu] at h1 h2
      have hinj : Set.InjOn G'.graph.uEnd ((S_orig ∪ S_uu : Finset _) : Set _) := by
        intro d₁ h₁ d₂ h₂ hu
        have hm1 : d₁ ∈ M' := by
          rcases Finset.mem_union.1 h₁ with h | h <;> exact (Finset.mem_filter.1 h).1
        have hm2 : d₂ ∈ M' := by
          rcases Finset.mem_union.1 h₂ with h | h <;> exact (Finset.mem_filter.1 h).1
        exact hM'.uEnd_inj d₁ hm1 d₂ hm2 hu
      have hSub : (S_orig ∪ S_uu).image G'.graph.uEnd ⊆
          (Finset.univ : Finset U).map ⟨Sum.inl, Sum.inl_injective⟩ := by
        intro x hx
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hx
        rcases Finset.mem_union.1 hd with h | h
        · cases d with
          | orig e => exact Finset.mem_map.2 ⟨G.uEnd e, Finset.mem_univ _, rfl⟩
          | _ => simp [S_orig] at h
        · cases d with
          | uu' u _ => exact Finset.mem_map.2 ⟨u, Finset.mem_univ _, rfl⟩
          | _ => simp [S_uu] at h
      calc S_uu.card + M.card = S_orig.card + S_uu.card := by rw [hOrigCard]; omega
        _ = (S_orig ∪ S_uu).card := (Finset.card_union_of_disjoint hDisj).symm
        _ = ((S_orig ∪ S_uu).image G'.graph.uEnd).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ ((Finset.univ : Finset U).map ⟨Sum.inl, Sum.inl_injective⟩).card :=
            Finset.card_le_card hSub
        _ = 2 * m := by rw [Finset.card_map, Finset.card_univ, hU]
    -- `S_z` injects via `G'.graph.uEnd` into `Finset.univ.map (Sum.inr ∘ Sum.inr)`.
    have hZCard : S_z.card ≤ m := by
      have hinj : Set.InjOn G'.graph.uEnd (S_z : Set _) := fun d₁ h₁ d₂ h₂ hu =>
        hM'.uEnd_inj d₁ (Finset.mem_filter.1 h₁).1 d₂ (Finset.mem_filter.1 h₂).1 hu
      let emb : Fin m ↪ U ⊕ W ⊕ Fin m :=
        ⟨fun j => Sum.inr (Sum.inr j), fun _ _ h => Sum.inr.inj (Sum.inr.inj h)⟩
      have hSub : S_z.image G'.graph.uEnd ⊆ (Finset.univ : Finset (Fin m)).map emb := by
        intro x hx
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hx
        cases d with
        | u'z j => exact Finset.mem_map.2 ⟨j, Finset.mem_univ j, rfl⟩
        | zz' j => exact Finset.mem_map.2 ⟨j, Finset.mem_univ j, rfl⟩
        | _ => simp [S_z] at hd
      calc S_z.card = (S_z.image G'.graph.uEnd).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ ((Finset.univ : Finset (Fin m)).map emb).card := Finset.card_le_card hSub
        _ = m := by rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hLe : M'.card ≤ S_orig.card + S_ww.card + S_uu.card + S_z.card := by
      calc M'.card ≤ (S_orig ∪ (S_ww ∪ (S_uu ∪ S_z))).card := Finset.card_le_card hSubAll
        _ ≤ S_orig.card + (S_ww ∪ (S_uu ∪ S_z)).card := Finset.card_union_le _ _
        _ ≤ S_orig.card + (S_ww.card + (S_uu ∪ S_z).card) :=
            Nat.add_le_add_left (Finset.card_union_le _ _) _
        _ ≤ S_orig.card + (S_ww.card + (S_uu.card + S_z.card)) :=
            Nat.add_le_add_left (Nat.add_le_add_left (Finset.card_union_le _ _) _) _
        _ = S_orig.card + S_ww.card + S_uu.card + S_z.card := by omega
    omega
  -- Prove `G.IsMaximalMatching M` via `BipartiteGraph.isMaximalMatching_iff`.
  refine ⟨M, BipartiteGraph.isMaximalMatching_iff.2 ⟨hM, fun e => ?_⟩, hCard⟩
  by_contra hBoth
  push Not at hBoth
  let u := G.uEnd e
  let w := G.wEnd e
  -- Neither `u` nor `w` is matched by an `orig` edge in `M'`.
  have huNoOrig : ∀ e', InapproxEdge.orig e' ∈ M' → G.uEnd e' ≠ u := fun e' hm hu =>
    hBoth.1 (BipartiteGraph.matchedU_iff.2 ⟨e', (hM_mem e').2 hm, hu⟩)
  have hwNoOrig : ∀ e', InapproxEdge.orig e' ∈ M' → G.wEnd e' ≠ w := fun e' hm hw =>
    hBoth.2 (BipartiteGraph.matchedW_iff.2 ⟨e', (hM_mem e').2 hm, hw⟩)
  -- Case split on `G'.graph.partnerU M' (.inl u)` and `G'.graph.partnerW M' (.inl w)`.
  cases hpu : G'.graph.partnerU M' (.inl u) with
  | none =>
    cases hpw : G'.graph.partnerW M' (.inl w) with
    | none =>
      -- Both `u` and `w` unmatched in `M'`: contradicts maximality of `M'`!
      have hmax := (BipartiteGraph.isMaximalMatching_iff.1 hM'max).2 (.orig e)
      rcases hmax with hm1 | hm2
      · exact (G'.graph.partnerU_eq_none_iff.1 hpu) hm1
      · exact (G'.graph.partnerW_eq_none_iff.1 hpw) hm2
    | some dw =>
      have hdw := (G'.graph.partnerW_eq_some_iff hM').1 hpw
      cases dw with
      | orig e' => exact hwNoOrig e' hdw.1 (Sum.inl.inj hdw.2)
      | ww' w' =>
        have hw' : w' = w := Sum.inl.inj hdw.2
        subst hw'
        -- `N' = insert (.orig e) (M'.erase (.ww' w))` dominates `M'`.
        let N' : Finset (InapproxEdge U W E m) := insert (.orig e) (M'.erase (.ww' w))
        have hN' : G'.graph.IsMatching N' := by
          constructor
          · intro d₁ h₁ d₂ h₂ hu'
            rcases Finset.mem_insert.1 h₁ with rfl | h₁ <;>
              rcases Finset.mem_insert.1 h₂ with rfl | h₂
            · rfl
            · exfalso
              exact BipartiteGraph.matchedU_iff.2.mt (G'.graph.partnerU_eq_none_iff.1 hpu)
                ⟨d₂, Finset.mem_of_mem_erase h₂, hu'.symm⟩
            · exfalso
              exact BipartiteGraph.matchedU_iff.2.mt (G'.graph.partnerU_eq_none_iff.1 hpu)
                ⟨d₁, Finset.mem_of_mem_erase h₁, hu'⟩
            · exact hM'.uEnd_inj d₁ (Finset.mem_of_mem_erase h₁) d₂ (Finset.mem_of_mem_erase h₂) hu'
          · intro d₁ h₁ d₂ h₂ hw'
            rcases Finset.mem_insert.1 h₁ with rfl | h₁ <;>
              rcases Finset.mem_insert.1 h₂ with rfl | h₂
            · rfl
            · exfalso
              exact (Finset.mem_erase.1 h₂).1 (hM'.wEnd_inj d₂ (Finset.mem_of_mem_erase h₂)
                (.ww' w) hdw.1 hw'.symm)
            · exfalso
              exact (Finset.mem_erase.1 h₁).1 (hM'.wEnd_inj d₁ (Finset.mem_of_mem_erase h₁)
                (.ww' w) hdw.1 hw')
            · exact hM'.wEnd_inj d₁ (Finset.mem_of_mem_erase h₁) d₂ (Finset.mem_of_mem_erase h₂) hw'
        have hDelta := hM'pop.2 N' hN'
        have hSU : ∀ x ∉ ({Sum.inl u, Sum.inr (Sum.inl w)} : Finset (U ⊕ W ⊕ Fin m)),
            G'.graph.partnerU M' x = G'.graph.partnerU N' x := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
          cases hp : G'.graph.partnerU M' x with
          | none =>
            symm; rw [G'.graph.partnerU_eq_none_iff, BipartiteGraph.matchedU_iff]
            rintro ⟨d, hd, hdx⟩
            rcases Finset.mem_insert.1 hd with rfl | hd
            · exact hx.1 hdx.symm
            · exact BipartiteGraph.matchedU_iff.2.mt (G'.graph.partnerU_eq_none_iff.1 hp)
                ⟨d, Finset.mem_of_mem_erase hd, hdx⟩
          | some d =>
            have hd := (G'.graph.partnerU_eq_some_iff hM').1 hp
            have hne : d ≠ .ww' w := fun h => hx.2 (by rw [← hd.2, h]; rfl)
            symm; exact (G'.graph.partnerU_eq_some_iff hN').2
              ⟨Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hne, hd.1⟩), hd.2⟩
        have hSW : ∀ y ∉ ({Sum.inl w} : Finset (W ⊕ Fin m ⊕ Fin m)),
            G'.graph.partnerW M' y = G'.graph.partnerW N' y := by
          intro y hy
          simp only [Finset.mem_singleton] at hy
          cases hp : G'.graph.partnerW M' y with
          | none =>
            symm; rw [G'.graph.partnerW_eq_none_iff, BipartiteGraph.matchedW_iff]
            rintro ⟨d, hd, hdy⟩
            rcases Finset.mem_insert.1 hd with rfl | hd
            · exact hy hdy.symm
            · exact BipartiteGraph.matchedW_iff.2.mt (G'.graph.partnerW_eq_none_iff.1 hp)
                ⟨d, Finset.mem_of_mem_erase hd, hdy⟩
          | some d =>
            have hd := (G'.graph.partnerW_eq_some_iff hM').1 hp
            have hne : d ≠ .ww' w := fun h => hy (by rw [← hd.2, h]; rfl)
            symm; exact (G'.graph.partnerW_eq_some_iff hN').2
              ⟨Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hne, hd.1⟩), hd.2⟩
        rw [deltaVoteWeak_eq_sum_changed G' M' N' {Sum.inl u, Sum.inr (Sum.inl w)} {Sum.inl w}
            hSU hSW, Finset.sum_pair (by simp), Finset.sum_singleton] at hDelta
        have hvu : G'.voteWeakU M' N' (.inl u) = -1 := by
          apply voteWeakU_eq_neg_one_of_lt
          have hnu : G'.graph.partnerU N' (.inl u) = some (.orig e) :=
            (G'.graph.partnerU_eq_some_iff hN').2 ⟨Finset.mem_insert_self _ _, rfl⟩
          rw [hpu, hnu, PrefInstance.valOptU_none, PrefInstance.valOptU_some]
          change (-1 : ℝ) < 2; norm_num
        have hvw : G'.voteWeakW M' N' (.inl w) = -1 := by
          apply voteWeakW_eq_neg_one_of_lt
          have hnw : G'.graph.partnerW N' (.inl w) = some (.orig e) :=
            (G'.graph.partnerW_eq_some_iff hN').2 ⟨Finset.mem_insert_self _ _, rfl⟩
          rw [hpw, hnw, PrefInstance.valOptW_some, PrefInstance.valOptW_some]
          change (1 : ℝ) < 2; norm_num
        have hvw' := G'.voteWeakU_le_one M' N' (.inr (.inl w))
        omega
      | _ => cases hdw.2
  | some du =>
    have hdu := (G'.graph.partnerU_eq_some_iff hM').1 hpu
    cases du with
    | orig e' => exact huNoOrig e' hdu.1 (Sum.inl.inj hdu.2)
    | uu' u' l =>
      have hu' : u' = u := Sum.inl.inj hdu.2
      subst hu'
      cases hpw : G'.graph.partnerW M' (.inl w) with
      | none =>
        -- `w` unmatched in `M'`, `u` matched to `u'_l`: swap `(.uu' u l)` for `(.orig e)`.
        let N' : Finset (InapproxEdge U W E m) := insert (.orig e) (M'.erase (.uu' u l))
        have hN' : G'.graph.IsMatching N' := by
          constructor
          · intro d₁ h₁ d₂ h₂ hu1
            rcases Finset.mem_insert.1 h₁ with rfl | h₁ <;>
              rcases Finset.mem_insert.1 h₂ with rfl | h₂
            · rfl
            · exfalso
              exact (Finset.mem_erase.1 h₂).1 (hM'.uEnd_inj d₂ (Finset.mem_of_mem_erase h₂)
                (.uu' u l) hdu.1 hu1.symm)
            · exfalso
              exact (Finset.mem_erase.1 h₁).1 (hM'.uEnd_inj d₁ (Finset.mem_of_mem_erase h₁)
                (.uu' u l) hdu.1 hu1)
            · exact hM'.uEnd_inj d₁ (Finset.mem_of_mem_erase h₁) d₂ (Finset.mem_of_mem_erase h₂) hu1
          · intro d₁ h₁ d₂ h₂ hw1
            rcases Finset.mem_insert.1 h₁ with rfl | h₁ <;>
              rcases Finset.mem_insert.1 h₂ with rfl | h₂
            · rfl
            · exfalso
              exact BipartiteGraph.matchedW_iff.2.mt (G'.graph.partnerW_eq_none_iff.1 hpw)
                ⟨d₂, Finset.mem_of_mem_erase h₂, hw1.symm⟩
            · exfalso
              exact BipartiteGraph.matchedW_iff.2.mt (G'.graph.partnerW_eq_none_iff.1 hpw)
                ⟨d₁, Finset.mem_of_mem_erase h₁, hw1⟩
            · exact hM'.wEnd_inj d₁ (Finset.mem_of_mem_erase h₁) d₂ (Finset.mem_of_mem_erase h₂) hw1
        have hDelta := hM'pop.2 N' hN'
        have hSU : ∀ x ∉ ({Sum.inl u} : Finset (U ⊕ W ⊕ Fin m)),
            G'.graph.partnerU M' x = G'.graph.partnerU N' x := by
          intro x hx
          simp only [Finset.mem_singleton] at hx
          cases hp : G'.graph.partnerU M' x with
          | none =>
            symm; rw [G'.graph.partnerU_eq_none_iff, BipartiteGraph.matchedU_iff]
            rintro ⟨d, hd, hdx⟩
            rcases Finset.mem_insert.1 hd with rfl | hd
            · exact hx hdx.symm
            · exact BipartiteGraph.matchedU_iff.2.mt (G'.graph.partnerU_eq_none_iff.1 hp)
                ⟨d, Finset.mem_of_mem_erase hd, hdx⟩
          | some d =>
            have hd := (G'.graph.partnerU_eq_some_iff hM').1 hp
            have hne : d ≠ .uu' u l := fun h => hx (by rw [← hd.2, h]; rfl)
            symm; exact (G'.graph.partnerU_eq_some_iff hN').2
              ⟨Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hne, hd.1⟩), hd.2⟩
        have hSW : ∀ y ∉ ({Sum.inl w, Sum.inr (Sum.inl l)} : Finset (W ⊕ Fin m ⊕ Fin m)),
            G'.graph.partnerW M' y = G'.graph.partnerW N' y := by
          intro y hy
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
          cases hp : G'.graph.partnerW M' y with
          | none =>
            symm; rw [G'.graph.partnerW_eq_none_iff, BipartiteGraph.matchedW_iff]
            rintro ⟨d, hd, hdy⟩
            rcases Finset.mem_insert.1 hd with rfl | hd
            · exact hy.1 hdy.symm
            · exact BipartiteGraph.matchedW_iff.2.mt (G'.graph.partnerW_eq_none_iff.1 hp)
                ⟨d, Finset.mem_of_mem_erase hd, hdy⟩
          | some d =>
            have hd := (G'.graph.partnerW_eq_some_iff hM').1 hp
            have hne : d ≠ .uu' u l := fun h => hy.2 (by rw [← hd.2, h]; rfl)
            symm; exact (G'.graph.partnerW_eq_some_iff hN').2
              ⟨Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hne, hd.1⟩), hd.2⟩
        rw [deltaVoteWeak_eq_sum_changed G' M' N' {Sum.inl u} {Sum.inl w, Sum.inr (Sum.inl l)}
            hSU hSW, Finset.sum_singleton, Finset.sum_pair (by simp)] at hDelta
        have hvu : G'.voteWeakU M' N' (.inl u) = -1 := by
          apply voteWeakU_eq_neg_one_of_lt
          have hnu : G'.graph.partnerU N' (.inl u) = some (.orig e) :=
            (G'.graph.partnerU_eq_some_iff hN').2 ⟨Finset.mem_insert_self _ _, rfl⟩
          rw [hpu, hnu, PrefInstance.valOptU_some, PrefInstance.valOptU_some]
          change (1 : ℝ) < 2; norm_num
        have hvw : G'.voteWeakW M' N' (.inl w) = -1 := by
          apply voteWeakW_eq_neg_one_of_lt
          have hnw : G'.graph.partnerW N' (.inl w) = some (.orig e) :=
            (G'.graph.partnerW_eq_some_iff hN').2 ⟨Finset.mem_insert_self _ _, rfl⟩
          rw [hpw, hnw, PrefInstance.valOptW_none, PrefInstance.valOptW_some]
          change (-1 : ℝ) < 2; norm_num
        have hvu' := G'.voteWeakW_le_one M' N' (.inr (.inl l))
        omega
      | some dw =>
        have hdw := (G'.graph.partnerW_eq_some_iff hM').1 hpw
        cases dw with
        | orig e' => exact hwNoOrig e' hdw.1 (Sum.inl.inj hdw.2)
        | ww' w' =>
          have hw' : w' = w := Sum.inl.inj hdw.2
          subst hw'
          -- By maximality of `M'`, `(z_l, z'_l) ∈ M'`.
          have hzzM' : InapproxEdge.zz' l ∈ M' := by
            have hmax := (BipartiteGraph.isMaximalMatching_iff.1 hM'max).2 (.zz' l)
            rcases hmax with hm1 | hm2
            · obtain ⟨d, hd, hdu1⟩ := BipartiteGraph.matchedU_iff.1 hm1
              cases d with
              | u'z l' =>
                have hl' : l' = l := Sum.inr.inj (Sum.inr.inj hdu1); rw [hl'] at hd
                have hEq := hM'.wEnd_inj (.u'z l) hd (.uu' u l) hdu.1 rfl
                cases hEq
              | zz' l' =>
                have hl' : l' = l := Sum.inr.inj (Sum.inr.inj hdu1); rw [hl'] at hd; exact hd
              | _ => cases hdu1
            · obtain ⟨d, hd, hdw1⟩ := BipartiteGraph.matchedW_iff.1 hm2
              cases d with
              | zz' l' =>
                have hl' : l' = l := Sum.inr.inj (Sum.inr.inj hdw1); rw [hl'] at hd; exact hd
              | _ => cases hdw1
          -- Swap `(.ww' w)`, `(.uu' u l)`, `(.zz' l)` for `(.orig e)` and `(.u'z l)`.
          let base := ((M'.erase (.ww' w)).erase (.uu' u l)).erase (.zz' l)
          let N' : Finset (InapproxEdge U W E m) := insert (.orig e) (insert (.u'z l) base)
          have hbase : ∀ d ∈ base, d ∈ M' ∧ d ≠ .ww' w ∧ d ≠ .uu' u l ∧ d ≠ .zz' l := fun d hd => by
            simp only [base, Finset.mem_erase] at hd
            exact ⟨hd.2.2.2, hd.2.2.1, hd.2.1, hd.1⟩
          have hN' : G'.graph.IsMatching N' := by
            constructor
            · intro d₁ h₁ d₂ h₂ hu1
              rcases Finset.mem_insert.1 h₁ with rfl | h₁ <;>
                rcases Finset.mem_insert.1 h₂ with rfl | h₂
              · rfl
              · rcases Finset.mem_insert.1 h₂ with rfl | h₂
                · cases hu1
                · obtain ⟨hm, _, hnu, _⟩ := hbase d₂ h₂
                  exact False.elim (hnu (hM'.uEnd_inj d₂ hm (.uu' u l) hdu.1 hu1.symm))
              · rcases Finset.mem_insert.1 h₁ with rfl | h₁
                · cases hu1
                · obtain ⟨hm, _, hnu, _⟩ := hbase d₁ h₁
                  exact False.elim (hnu (hM'.uEnd_inj d₁ hm (.uu' u l) hdu.1 hu1))
              · rcases Finset.mem_insert.1 h₁ with rfl | h₁ <;>
                  rcases Finset.mem_insert.1 h₂ with rfl | h₂
                · rfl
                · obtain ⟨hm, _, _, hnz⟩ := hbase d₂ h₂
                  exact False.elim (hnz (hM'.uEnd_inj d₂ hm (.zz' l) hzzM' hu1.symm))
                · obtain ⟨hm, _, _, hnz⟩ := hbase d₁ h₁
                  exact False.elim (hnz (hM'.uEnd_inj d₁ hm (.zz' l) hzzM' hu1))
                · exact hM'.uEnd_inj d₁ (hbase d₁ h₁).1 d₂ (hbase d₂ h₂).1 hu1
            · intro d₁ h₁ d₂ h₂ hw1
              rcases Finset.mem_insert.1 h₁ with rfl | h₁ <;>
                rcases Finset.mem_insert.1 h₂ with rfl | h₂
              · rfl
              · rcases Finset.mem_insert.1 h₂ with rfl | h₂
                · cases hw1
                · obtain ⟨hm, hnw, _, _⟩ := hbase d₂ h₂
                  exact False.elim (hnw (hM'.wEnd_inj d₂ hm (.ww' w) hdw.1 hw1.symm))
              · rcases Finset.mem_insert.1 h₁ with rfl | h₁
                · cases hw1
                · obtain ⟨hm, hnw, _, _⟩ := hbase d₁ h₁
                  exact False.elim (hnw (hM'.wEnd_inj d₁ hm (.ww' w) hdw.1 hw1))
              · rcases Finset.mem_insert.1 h₁ with rfl | h₁ <;>
                  rcases Finset.mem_insert.1 h₂ with rfl | h₂
                · rfl
                · obtain ⟨hm, _, hnu, _⟩ := hbase d₂ h₂
                  exact False.elim (hnu (hM'.wEnd_inj d₂ hm (.uu' u l) hdu.1 hw1.symm))
                · obtain ⟨hm, _, hnu, _⟩ := hbase d₁ h₁
                  exact False.elim (hnu (hM'.wEnd_inj d₁ hm (.uu' u l) hdu.1 hw1))
                · exact hM'.wEnd_inj d₁ (hbase d₁ h₁).1 d₂ (hbase d₂ h₂).1 hw1
          have hDelta := hM'pop.2 N' hN'
          let SU : Finset (U ⊕ W ⊕ Fin m) :=
            {Sum.inl u, Sum.inr (Sum.inl w), Sum.inr (Sum.inr l)}
          let SW : Finset (W ⊕ Fin m ⊕ Fin m) :=
            {Sum.inl w, Sum.inr (Sum.inl l), Sum.inr (Sum.inr l)}
          have hSU : ∀ x ∉ SU, G'.graph.partnerU M' x = G'.graph.partnerU N' x := by
            intro x hx
            simp only [SU, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
            cases hp : G'.graph.partnerU M' x with
            | none =>
              symm; rw [G'.graph.partnerU_eq_none_iff, BipartiteGraph.matchedU_iff]
              rintro ⟨d, hd, hdx⟩
              rcases Finset.mem_insert.1 hd with rfl | hd
              · exact hx.1 hdx.symm
              · rcases Finset.mem_insert.1 hd with rfl | hd
                · exact hx.2.2 hdx.symm
                · exact BipartiteGraph.matchedU_iff.2.mt (G'.graph.partnerU_eq_none_iff.1 hp)
                    ⟨d, (hbase d hd).1, hdx⟩
            | some d =>
              have hd := (G'.graph.partnerU_eq_some_iff hM').1 hp
              have h1 : d ≠ .ww' w := fun h => hx.2.1 (by rw [← hd.2, h]; rfl)
              have h2 : d ≠ .uu' u l := fun h => hx.1 (by rw [← hd.2, h]; rfl)
              have h3 : d ≠ .zz' l := fun h => hx.2.2 (by rw [← hd.2, h]; rfl)
              symm; exact (G'.graph.partnerU_eq_some_iff hN').2
                ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                  (by simp [base, hd.1, h1, h2, h3])), hd.2⟩
          have hSW : ∀ y ∉ SW, G'.graph.partnerW M' y = G'.graph.partnerW N' y := by
            intro y hy
            simp only [SW, Finset.mem_insert, Finset.mem_singleton, not_or] at hy
            cases hp : G'.graph.partnerW M' y with
            | none =>
              symm; rw [G'.graph.partnerW_eq_none_iff, BipartiteGraph.matchedW_iff]
              rintro ⟨d, hd, hdy⟩
              rcases Finset.mem_insert.1 hd with rfl | hd
              · exact hy.1 hdy.symm
              · rcases Finset.mem_insert.1 hd with rfl | hd
                · exact hy.2.1 hdy.symm
                · exact BipartiteGraph.matchedW_iff.2.mt (G'.graph.partnerW_eq_none_iff.1 hp)
                    ⟨d, (hbase d hd).1, hdy⟩
            | some d =>
              have hd := (G'.graph.partnerW_eq_some_iff hM').1 hp
              have h1 : d ≠ .ww' w := fun h => hy.1 (by rw [← hd.2, h]; rfl)
              have h2 : d ≠ .uu' u l := fun h => hy.2.1 (by rw [← hd.2, h]; rfl)
              have h3 : d ≠ .zz' l := fun h => hy.2.2 (by rw [← hd.2, h]; rfl)
              symm; exact (G'.graph.partnerW_eq_some_iff hN').2
                ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                  (by simp [base, hd.1, h1, h2, h3])), hd.2⟩
          rw [deltaVoteWeak_eq_sum_changed G' M' N' SU SW hSU hSW] at hDelta
          have hSumU : ∑ x ∈ SU, G'.voteWeakU M' N' x =
              G'.voteWeakU M' N' (.inl u) + G'.voteWeakU M' N' (.inr (.inl w)) +
                G'.voteWeakU M' N' (.inr (.inr l)) := by
            dsimp only [SU]
            rw [Finset.sum_insert (by simp), Finset.sum_pair (by simp)]; ring
          have hSumW : ∑ y ∈ SW, G'.voteWeakW M' N' y =
              G'.voteWeakW M' N' (.inl w) + G'.voteWeakW M' N' (.inr (.inl l)) +
                G'.voteWeakW M' N' (.inr (.inr l)) := by
            dsimp only [SW]
            rw [Finset.sum_insert (by simp), Finset.sum_pair (by simp)]; ring
          rw [hSumU, hSumW] at hDelta
          have hvu : G'.voteWeakU M' N' (.inl u) = -1 := by
            apply voteWeakU_eq_neg_one_of_lt
            have hnu : G'.graph.partnerU N' (.inl u) = some (.orig e) :=
              (G'.graph.partnerU_eq_some_iff hN').2 ⟨Finset.mem_insert_self _ _, rfl⟩
            rw [hpu, hnu, PrefInstance.valOptU_some, PrefInstance.valOptU_some]
            change (1 : ℝ) < 2; norm_num
          have hvz : G'.voteWeakU M' N' (.inr (.inr l)) = -1 := by
            apply voteWeakU_eq_neg_one_of_lt
            have hpz : G'.graph.partnerU M' (.inr (.inr l)) = some (.zz' l) :=
              (G'.graph.partnerU_eq_some_iff hM').2 ⟨hzzM', rfl⟩
            have hnz : G'.graph.partnerU N' (.inr (.inr l)) = some (.u'z l) :=
              (G'.graph.partnerU_eq_some_iff hN').2
                ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), rfl⟩
            rw [hpz, hnz, PrefInstance.valOptU_some, PrefInstance.valOptU_some]
            change (1 : ℝ) < 2; norm_num
          have hvw : G'.voteWeakW M' N' (.inl w) = -1 := by
            apply voteWeakW_eq_neg_one_of_lt
            have hnw : G'.graph.partnerW N' (.inl w) = some (.orig e) :=
              (G'.graph.partnerW_eq_some_iff hN').2 ⟨Finset.mem_insert_self _ _, rfl⟩
            rw [hpw, hnw, PrefInstance.valOptW_some, PrefInstance.valOptW_some]
            change (1 : ℝ) < 2; norm_num
          have hvu' : G'.voteWeakW M' N' (.inr (.inl l)) = -1 := by
            apply voteWeakW_eq_neg_one_of_lt
            have hpu' : G'.graph.partnerW M' (.inr (.inl l)) = some (.uu' u l) :=
              (G'.graph.partnerW_eq_some_iff hM').2 ⟨hdu.1, rfl⟩
            have hnu' : G'.graph.partnerW N' (.inr (.inl l)) = some (.u'z l) :=
              (G'.graph.partnerW_eq_some_iff hN').2
                ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), rfl⟩
            rw [hpu', hnu', PrefInstance.valOptW_some, PrefInstance.valOptW_some]
            change (1 : ℝ) < 2; norm_num
          have h1 := G'.voteWeakU_le_one M' N' (.inr (.inl w))
          have h2 := G'.voteWeakW_le_one M' N' (.inr (.inr l))
          omega
        | _ => cases hdw.2
    | _ => cases hdu.2

/-! ### Claim 9 (`onedir`, `main.tex:526-544`) -/

/-- **Claim 9** (`onedir`, `main.tex:526-544`): If $M$ is a maximal matching of size $k \ge m$ in
$G$ (with $|U| = |W| = 2m$), then `inapproxGadget G m` admits a weakly-popular matching $M'$ of
size $5m - k$. -/
theorem inapprox_claim9 {U W E : Type*} [Fintype U] [Fintype W]
    {G : BipartiteGraph U W E} {m : ℕ}
    (hU : Fintype.card U = 2 * m) (hW : Fintype.card W = 2 * m)
    {M : Finset E} (hMmax : G.IsMaximalMatching M) (hm : m ≤ M.card) :
    ∃ M' : Finset (InapproxEdge U W E m),
      (inapproxGadget G m).IsWeaklyPopular M' ∧ M'.card = 5 * m - M.card := by
  classical
  let G' := inapproxGadget G m
  have hM : G.IsMatching M := hMmax.isMatching
  have hMaxE : ∀ e, G.MatchedU M (G.uEnd e) ∨ G.MatchedW M (G.wEnd e) :=
    (BipartiteGraph.isMaximalMatching_iff.1 hMmax).2
  let U_m : Finset U := M.image G.uEnd
  let W_m : Finset W := M.image G.wEnd
  let U_u : Finset U := Finset.univ.filter fun u => ¬ G.MatchedU M u
  let W_u : Finset W := Finset.univ.filter fun w => ¬ G.MatchedW M w
  have hUm_eq : U_m = Finset.univ.filter fun u => G.MatchedU M u := by
    ext u; simp [U_m, BipartiteGraph.matchedU_iff]
  have hWm_eq : W_m = Finset.univ.filter fun w => G.MatchedW M w := by
    ext w; simp [W_m, BipartiteGraph.matchedW_iff]
  have hUm_card : U_m.card = M.card :=
    Finset.card_image_of_injOn fun e₁ h₁ e₂ h₂ h => hM.uEnd_inj e₁ h₁ e₂ h₂ h
  have hWm_card : W_m.card = M.card :=
    Finset.card_image_of_injOn fun e₁ h₁ e₂ h₂ h => hM.wEnd_inj e₁ h₁ e₂ h₂ h
  have hUu_card : U_u.card = 2 * m - M.card := by
    have hsp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset U))
      (p := fun u => G.MatchedU M u)
    rw [← hUm_eq, hUm_card, Finset.card_univ, hU] at hsp
    change M.card + U_u.card = 2 * m at hsp; omega
  have hWu_card : W_u.card = 2 * m - M.card := by
    have hsp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset W))
      (p := fun w => G.MatchedW M w)
    rw [← hWm_eq, hWm_card, Finset.card_univ, hW] at hsp
    change M.card + W_u.card = 2 * m at hsp; omega
  have hM_le : M.card ≤ 2 * m := by
    calc M.card = U_m.card := hUm_card.symm
      _ ≤ (Finset.univ : Finset U).card := Finset.card_le_univ _
      _ = 2 * m := by rw [Finset.card_univ, hU]
  -- Choose an injection `φ : U_u ↪ Fin m` (possible since `U_u.card = 2 * m - M.card ≤ m`).
  have hLeM : Fintype.card U_u ≤ Fintype.card (Fin m) := by
    rw [Fintype.card_coe, hUu_card, Fintype.card_fin]; omega
  obtain ⟨φ⟩ := Function.Embedding.nonempty_of_card_le hLeM
  let J₁ : Finset (Fin m) := U_u.attach.image φ
  let J₂ : Finset (Fin m) := Finset.univ \ J₁
  have hJ₁_card : J₁.card = U_u.card := by
    rw [Finset.card_image_of_injective _ φ.injective, Finset.card_attach]
  have hJ₂_card : J₂.card = m - U_u.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hJ₁_card]
  -- Build `M'` as the disjoint union of 5 edge families.
  let E_orig : Finset (InapproxEdge U W E m) :=
    M.map ⟨InapproxEdge.orig, fun _ _ h => by cases h; rfl⟩
  let E_ww : Finset (InapproxEdge U W E m) :=
    W_u.map ⟨InapproxEdge.ww', fun _ _ h => by cases h; rfl⟩
  let E_uu : Finset (InapproxEdge U W E m) :=
    U_u.attach.map ⟨fun u => InapproxEdge.uu' u.1 (φ u), fun _ _ h =>
      Subtype.ext (by injection h)⟩
  let E_zz : Finset (InapproxEdge U W E m) :=
    J₁.map ⟨InapproxEdge.zz', fun _ _ h => by cases h; rfl⟩
  let E_uz : Finset (InapproxEdge U W E m) :=
    J₂.map ⟨InapproxEdge.u'z, fun _ _ h => by cases h; rfl⟩
  let M' : Finset (InapproxEdge U W E m) := E_orig ∪ (E_ww ∪ (E_uu ∪ (E_zz ∪ E_uz)))
  have hM'_orig : ∀ e, InapproxEdge.orig e ∈ M' ↔ e ∈ M := by
    intro e; constructor
    · intro h
      simp only [M', E_orig, E_ww, E_uu, E_zz, E_uz, Finset.mem_union, Finset.mem_map] at h
      rcases h with ⟨a, ha, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩
      · cases h; exact ha
      · cases h
      · cases h
      · cases h
      · cases h
    · intro h; exact Finset.mem_union_left _ (Finset.mem_map.2 ⟨e, h, rfl⟩)
  have hM'_ww : ∀ w, InapproxEdge.ww' w ∈ M' ↔ w ∈ W_u := by
    intro w; constructor
    · intro h
      simp only [M', E_orig, E_ww, E_uu, E_zz, E_uz, Finset.mem_union, Finset.mem_map] at h
      rcases h with ⟨_, _, h⟩ | ⟨a, ha, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩
      · cases h
      · cases h; exact ha
      · cases h
      · cases h
      · cases h
    · intro h
      exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_map.2 ⟨w, h, rfl⟩))
  have hM'_uu : ∀ u j, InapproxEdge.uu' u j ∈ M' ↔ ∃ hu : u ∈ U_u, φ ⟨u, hu⟩ = j := by
    intro u j; constructor
    · intro h
      simp only [M', E_orig, E_ww, E_uu, E_zz, E_uz, Finset.mem_union, Finset.mem_map] at h
      rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨⟨a, ha⟩, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩
      · cases h
      · cases h
      · cases h; exact ⟨ha, rfl⟩
      · cases h
      · cases h
    · rintro ⟨hu, rfl⟩
      exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_map.2 ⟨⟨u, hu⟩, Finset.mem_attach _ _, rfl⟩)))
  have hM'_zz : ∀ j, InapproxEdge.zz' j ∈ M' ↔ j ∈ J₁ := by
    intro j; constructor
    · intro h
      simp only [M', E_orig, E_ww, E_uu, E_zz, E_uz, Finset.mem_union, Finset.mem_map] at h
      rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨a, ha, h⟩ | ⟨_, _, h⟩
      · cases h
      · cases h
      · cases h
      · cases h; exact ha
      · cases h
    · intro h; exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_union_left _ (Finset.mem_map.2 ⟨j, h, rfl⟩))))
  have hM'_uz : ∀ j, InapproxEdge.u'z j ∈ M' ↔ j ∈ J₂ := by
    intro j; constructor
    · intro h
      simp only [M', E_orig, E_ww, E_uu, E_zz, E_uz, Finset.mem_union, Finset.mem_map] at h
      rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨a, ha, h⟩
      · cases h
      · cases h
      · cases h
      · cases h
      · cases h; exact ha
    · intro h; exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_union_right _ (Finset.mem_map.2 ⟨j, h, rfl⟩))))
  have hCardM' : M'.card = 5 * m - M.card := by
    have hd1 : Disjoint E_orig (E_ww ∪ (E_uu ∪ (E_zz ∪ E_uz))) := by
      rw [Finset.disjoint_left]; intro d h1 h2
      obtain ⟨_, _, rfl⟩ := Finset.mem_map.1 h1
      simp only [E_ww, E_uu, E_zz, E_uz, Finset.mem_union, Finset.mem_map] at h2
      rcases h2 with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
    have hd2 : Disjoint E_ww (E_uu ∪ (E_zz ∪ E_uz)) := by
      rw [Finset.disjoint_left]; intro d h1 h2
      obtain ⟨_, _, rfl⟩ := Finset.mem_map.1 h1
      simp only [E_uu, E_zz, E_uz, Finset.mem_union, Finset.mem_map] at h2
      rcases h2 with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
    have hd3 : Disjoint E_uu (E_zz ∪ E_uz) := by
      rw [Finset.disjoint_left]; intro d h1 h2
      obtain ⟨_, _, rfl⟩ := Finset.mem_map.1 h1
      simp only [E_zz, E_uz, Finset.mem_union, Finset.mem_map] at h2
      rcases h2 with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
    have hd4 : Disjoint E_zz E_uz := by
      rw [Finset.disjoint_left]; intro d h1 h2
      obtain ⟨_, _, rfl⟩ := Finset.mem_map.1 h1
      obtain ⟨_, _, h⟩ := Finset.mem_map.1 h2; cases h
    rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2,
        Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd4,
        Finset.card_map, Finset.card_map, Finset.card_map, Finset.card_map, Finset.card_map,
        Finset.card_attach, hJ₁_card, hJ₂_card, hUu_card, hWu_card]
    omega
  have hM' : G'.graph.IsMatching M' := by
    constructor
    · intro d₁ h₁ d₂ h₂ hu
      cases d₁ <;> cases d₂ <;> try (exfalso; dsimp only [G', inapproxGadget] at hu; cases hu; done)
      · exact congrArg InapproxEdge.orig (hM.uEnd_inj _ ((hM'_orig _).1 h₁) _ ((hM'_orig _).1 h₂)
          (Sum.inl.inj hu))
      · obtain ⟨hu', _⟩ := (hM'_uu _ _).1 h₂
        have hEq : G.uEnd _ = _ := Sum.inl.inj hu
        exact False.elim ((Finset.mem_filter.1 hu').2
          (BipartiteGraph.matchedU_iff.2 ⟨_, (hM'_orig _).1 h₁, hEq⟩))
      · exact congrArg InapproxEdge.ww' (Sum.inl.inj (Sum.inr.inj hu))
      · obtain ⟨hu', _⟩ := (hM'_uu _ _).1 h₁
        have hEq : G.uEnd _ = _ := (Sum.inl.inj hu).symm
        exact False.elim ((Finset.mem_filter.1 hu').2
          (BipartiteGraph.matchedU_iff.2 ⟨_, (hM'_orig _).1 h₂, hEq⟩))
      · have huEq : _ = _ := Sum.inl.inj hu
        subst huEq
        obtain ⟨hu1, hj1⟩ := (hM'_uu _ _).1 h₁
        obtain ⟨hu2, hj2⟩ := (hM'_uu _ _).1 h₂
        rw [← hj1, ← hj2]
      · exact congrArg InapproxEdge.u'z (Sum.inr.inj (Sum.inr.inj hu))
      · have hjEq := Sum.inr.inj (Sum.inr.inj hu); subst hjEq
        exact False.elim ((Finset.mem_sdiff.1 ((hM'_uz _).1 h₁)).2 ((hM'_zz _).1 h₂))
      · have hjEq := Sum.inr.inj (Sum.inr.inj hu); subst hjEq
        exact False.elim ((Finset.mem_sdiff.1 ((hM'_uz _).1 h₂)).2 ((hM'_zz _).1 h₁))
      · exact congrArg InapproxEdge.zz' (Sum.inr.inj (Sum.inr.inj hu))
    · intro d₁ h₁ d₂ h₂ hw
      cases d₁ <;> cases d₂ <;> try (exfalso; dsimp only [G', inapproxGadget] at hw; cases hw; done)
      · exact congrArg InapproxEdge.orig (hM.wEnd_inj _ ((hM'_orig _).1 h₁) _ ((hM'_orig _).1 h₂)
          (Sum.inl.inj hw))
      · have hwEq : G.wEnd _ = _ := Sum.inl.inj hw
        exact False.elim ((Finset.mem_filter.1 ((hM'_ww _).1 h₂)).2
          (BipartiteGraph.matchedW_iff.2 ⟨_, (hM'_orig _).1 h₁, hwEq⟩))
      · have hwEq : G.wEnd _ = _ := (Sum.inl.inj hw).symm
        exact False.elim ((Finset.mem_filter.1 ((hM'_ww _).1 h₁)).2
          (BipartiteGraph.matchedW_iff.2 ⟨_, (hM'_orig _).1 h₂, hwEq⟩))
      · exact congrArg InapproxEdge.ww' (Sum.inl.inj hw)
      · have hjEq := Sum.inl.inj (Sum.inr.inj hw); subst hjEq
        obtain ⟨hu1, hj1⟩ := (hM'_uu _ _).1 h₁
        obtain ⟨hu2, hj2⟩ := (hM'_uu _ _).1 h₂
        have hSub := φ.injective (hj1.trans hj2.symm)
        have : _ = _ := congrArg Subtype.val hSub
        subst this; rfl
      · have hjEq := Sum.inl.inj (Sum.inr.inj hw); subst hjEq
        obtain ⟨hu1, hj1⟩ := (hM'_uu _ _).1 h₁
        exact False.elim ((Finset.mem_sdiff.1 ((hM'_uz _).1 h₂)).2
          (Finset.mem_image.2 ⟨⟨_, hu1⟩, Finset.mem_attach _ _, hj1⟩))
      · have hjEq := Sum.inl.inj (Sum.inr.inj hw); subst hjEq
        obtain ⟨hu2, hj2⟩ := (hM'_uu _ _).1 h₂
        exact False.elim ((Finset.mem_sdiff.1 ((hM'_uz _).1 h₁)).2
          (Finset.mem_image.2 ⟨⟨_, hu2⟩, Finset.mem_attach _ _, hj2⟩))
      · exact congrArg InapproxEdge.u'z (Sum.inl.inj (Sum.inr.inj hw))
      · exact congrArg InapproxEdge.zz' (Sum.inr.inj (Sum.inr.inj hw))
  -- Prove `G'.IsWeaklyPopular M'` via 4-way double counting!
  refine ⟨M', ⟨hM', fun N' hN' => ?_⟩, hCardM'⟩
  -- Key counting sets:
  -- `B = { j ∈ J₁ | u'z j ∈ N' }`, `S = { u ∈ U_u | u'z (φ u) ∈ N' }`,
  -- `U_u_orig = { u ∈ U_u | ∃ e, orig e ∈ N' ∧ G.uEnd e = u }`.
  let B : Finset (Fin m) := J₁.filter fun j => InapproxEdge.u'z j ∈ N'
  let S : Finset U := U_u.attach.filter (fun u => InapproxEdge.u'z (φ u) ∈ N') |>.image Subtype.val
  let U_u_orig : Finset U := U_u.filter fun u => ∃ e : E, InapproxEdge.orig e ∈ N' ∧ G.uEnd e = u
  have hS_sub : S ⊆ U_u := fun u hu => by
    obtain ⟨⟨a, ha⟩, _, rfl⟩ := Finset.mem_image.1 hu; exact ha
  have hS_mem : ∀ u, u ∈ S ↔ ∃ hu : u ∈ U_u, InapproxEdge.u'z (φ ⟨u, hu⟩) ∈ N' := by
    intro u; constructor
    · intro h
      obtain ⟨⟨a, ha⟩, hf, rfl⟩ := Finset.mem_image.1 h
      exact ⟨ha, (Finset.mem_filter.1 hf).2⟩
    · rintro ⟨hu, hN⟩
      exact Finset.mem_image.2 ⟨⟨u, hu⟩, Finset.mem_filter.2 ⟨Finset.mem_attach _ _, hN⟩, rfl⟩
  have hB_card_eq_S : B.card = S.card := by
    have hB_eq : B = (U_u.attach.filter fun u => InapproxEdge.u'z (φ u) ∈ N').image φ := by
      ext j; simp only [B, J₁, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨u, hu, rfl⟩, hN⟩; exact ⟨u, ⟨hu, hN⟩, rfl⟩
      · rintro ⟨u, ⟨hu, hN⟩, rfl⟩; exact ⟨⟨u, hu, rfl⟩, hN⟩
    rw [hB_eq, Finset.card_image_of_injective _ φ.injective,
        Finset.card_image_of_injective _ Subtype.val_injective]
  -- (1) Gadget triples `(z_j, u'_j, z'_j)`: sum over `j : Fin m` is `≥ -(B.card : ℤ)`.
  have hSumGadget : -(B.card : ℤ) ≤
      (∑ j : Fin m, G'.voteWeakU M' N' (.inr (.inr j))) +
      (∑ j : Fin m, G'.voteWeakW M' N' (.inr (.inl j))) +
      (∑ j : Fin m, G'.voteWeakW M' N' (.inr (.inr j))) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have hpt : ∀ j : Fin m, (if j ∈ B then (-1 : ℤ) else 0) ≤
        G'.voteWeakU M' N' (.inr (.inr j)) +
        G'.voteWeakW M' N' (.inr (.inl j)) +
        G'.voteWeakW M' N' (.inr (.inr j)) := by
      intro j
      by_cases hjB : j ∈ B
      · simp only [hjB, ↓reduceIte]
        have hj1 : j ∈ J₁ := (Finset.mem_filter.1 hjB).1
        have hNuz : InapproxEdge.u'z j ∈ N' := (Finset.mem_filter.1 hjB).2
        have hpz' : G'.graph.partnerW M' (.inr (.inr j)) = some (.zz' j) :=
          (G'.graph.partnerW_eq_some_iff hM').2 ⟨(hM'_zz j).2 hj1, rfl⟩
        have hnz' : G'.graph.partnerW N' (.inr (.inr j)) = none := by
          rw [G'.graph.partnerW_eq_none_iff, BipartiteGraph.matchedW_iff]; rintro ⟨d, hd, hdw⟩
          cases d with
          | zz' j' =>
            have hj' : j' = j := Sum.inr.inj (Sum.inr.inj hdw); rw [hj'] at hd
            have hEq := hN'.uEnd_inj (.zz' j) hd (.u'z j) hNuz rfl
            cases hEq
          | _ => cases hdw
        have hvz' : G'.voteWeakW M' N' (.inr (.inr j)) = 1 := by
          apply G'.voteWeakW_eq_one (by rw [hpz', hnz']; simp)
          rw [hpz', hnz', PrefInstance.valOptW_some, PrefInstance.valOptW_none]
          change (-1 : ℝ) ≤ 1; norm_num
        have hvz := G'.neg_one_le_voteWeakU M' N' (.inr (.inr j))
        have hvu' := G'.neg_one_le_voteWeakW M' N' (.inr (.inl j))
        omega
      · simp only [hjB, ↓reduceIte]
        by_cases hj1 : j ∈ J₁
        · have hNotUz : InapproxEdge.u'z j ∉ N' := fun h => hjB (Finset.mem_filter.2 ⟨hj1, h⟩)
          -- `z_j` and `z'_j` are matched via `zz' j` in `M'`, and `u'z j ∉ N'`.
          have hpz : G'.graph.partnerU M' (.inr (.inr j)) = some (.zz' j) :=
            (G'.graph.partnerU_eq_some_iff hM').2 ⟨(hM'_zz j).2 hj1, rfl⟩
          have hpz' : G'.graph.partnerW M' (.inr (.inr j)) = some (.zz' j) :=
            (G'.graph.partnerW_eq_some_iff hM').2 ⟨(hM'_zz j).2 hj1, rfl⟩
          have hvzz : 0 ≤ G'.voteWeakU M' N' (.inr (.inr j)) +
              G'.voteWeakW M' N' (.inr (.inr j)) := by
            by_cases hzzN : InapproxEdge.zz' j ∈ N'
            · have hnz : G'.graph.partnerU N' (.inr (.inr j)) = some (.zz' j) :=
                (G'.graph.partnerU_eq_some_iff hN').2 ⟨hzzN, rfl⟩
              have hnz' : G'.graph.partnerW N' (.inr (.inr j)) = some (.zz' j) :=
                (G'.graph.partnerW_eq_some_iff hN').2 ⟨hzzN, rfl⟩
              rw [G'.voteWeakU_eq_zero_of_eq (hpz.trans hnz.symm),
                  G'.voteWeakW_eq_zero_of_eq (hpz'.trans hnz'.symm)]; omega
            · have hnz : G'.graph.partnerU N' (.inr (.inr j)) = none := by
                rw [G'.graph.partnerU_eq_none_iff, BipartiteGraph.matchedU_iff]; rintro ⟨d, hd, hdu⟩
                cases d with
                | u'z j' =>
                  have : j' = j := Sum.inr.inj (Sum.inr.inj hdu); subst this; exact hNotUz hd
                | zz' j' =>
                  have : j' = j := Sum.inr.inj (Sum.inr.inj hdu); subst this; exact hzzN hd
                | _ => cases hdu
              have hvz : G'.voteWeakU M' N' (.inr (.inr j)) = 1 := by
                apply G'.voteWeakU_eq_one (by rw [hpz, hnz]; simp)
                rw [hpz, hnz, PrefInstance.valOptU_some, PrefInstance.valOptU_none]
                change (-1 : ℝ) ≤ 1; norm_num
              have hvz' := G'.neg_one_le_voteWeakW M' N' (.inr (.inr j))
              omega
          -- `u'_j` is matched to `uu' u_j j` (score 1) in `M'`, and `u'z j ∉ N'`, so `vote ≥ 0`.
          obtain ⟨⟨uj, huj⟩, _, hφj⟩ := Finset.mem_image.1 hj1
          have hpu' : G'.graph.partnerW M' (.inr (.inl j)) = some (.uu' uj j) :=
            (G'.graph.partnerW_eq_some_iff hM').2 ⟨(hM'_uu uj j).2 ⟨huj, hφj⟩, rfl⟩
          have hvu' : 0 ≤ G'.voteWeakW M' N' (.inr (.inl j)) := by
            by_cases heq : G'.graph.partnerW M' (.inr (.inl j)) =
                G'.graph.partnerW N' (.inr (.inl j))
            · rw [G'.voteWeakW_eq_zero_of_eq heq]
            · have h1 : G'.voteWeakW M' N' (.inr (.inl j)) = 1 := by
                apply G'.voteWeakW_eq_one heq
                rw [hpu', PrefInstance.valOptW_some]
                cases hnu' : G'.graph.partnerW N' (.inr (.inl j)) with
                | none => rw [PrefInstance.valOptW_none]; change (-1 : ℝ) ≤ 1; norm_num
                | some d =>
                  rw [PrefInstance.valOptW_some]
                  have hd := (G'.graph.partnerW_eq_some_iff hN').1 hnu'
                  cases d with
                  | uu' _ _ => change (1 : ℝ) ≤ 1; norm_num
                  | u'z j' =>
                    have : j' = j := Sum.inl.inj (Sum.inr.inj hd.2); subst this
                    exact False.elim (hNotUz hd.1)
                  | _ => cases hd.2
              omega
          omega
        · -- `j ∈ J₂`: `u'z j ∈ M'` (top score 2 for both `z_j` and `u'_j`, `z'_j` unmatched).
          have hj2 : j ∈ J₂ := Finset.mem_sdiff.2 ⟨Finset.mem_univ j, hj1⟩
          have hpz : G'.graph.partnerU M' (.inr (.inr j)) = some (.u'z j) :=
            (G'.graph.partnerU_eq_some_iff hM').2 ⟨(hM'_uz j).2 hj2, rfl⟩
          have hpu' : G'.graph.partnerW M' (.inr (.inl j)) = some (.u'z j) :=
            (G'.graph.partnerW_eq_some_iff hM').2 ⟨(hM'_uz j).2 hj2, rfl⟩
          have hpz' : G'.graph.partnerW M' (.inr (.inr j)) = none := by
            rw [G'.graph.partnerW_eq_none_iff, BipartiteGraph.matchedW_iff]; rintro ⟨d, hd, hdw⟩
            cases d with
            | zz' j' =>
              have hj' : j' = j := Sum.inr.inj (Sum.inr.inj hdw); rw [hj'] at hd
              exact hj1 ((hM'_zz j).1 hd)
            | _ => cases hdw
          by_cases huzN : InapproxEdge.u'z j ∈ N'
          · have hnz : G'.graph.partnerU N' (.inr (.inr j)) = some (.u'z j) :=
              (G'.graph.partnerU_eq_some_iff hN').2 ⟨huzN, rfl⟩
            have hnu' : G'.graph.partnerW N' (.inr (.inl j)) = some (.u'z j) :=
              (G'.graph.partnerW_eq_some_iff hN').2 ⟨huzN, rfl⟩
            have hnz' : G'.graph.partnerW N' (.inr (.inr j)) = none := by
              rw [G'.graph.partnerW_eq_none_iff, BipartiteGraph.matchedW_iff]; rintro ⟨d, hd, hdw⟩
              cases d with
              | zz' j' =>
                have hj' : j' = j := Sum.inr.inj (Sum.inr.inj hdw); rw [hj'] at hd
                have hEq := hN'.uEnd_inj (.zz' j) hd (.u'z j) huzN rfl
                cases hEq
              | _ => cases hdw
            rw [G'.voteWeakU_eq_zero_of_eq (hpz.trans hnz.symm),
                G'.voteWeakW_eq_zero_of_eq (hpu'.trans hnu'.symm),
                G'.voteWeakW_eq_zero_of_eq (hpz'.trans hnz'.symm)]; omega
          · have hvz : G'.voteWeakU M' N' (.inr (.inr j)) = 1 := by
              apply G'.voteWeakU_eq_one
              · intro hEq; exact huzN ((G'.graph.partnerU_eq_some_iff hN').1 (hEq.symm.trans hpz)).1
              · rw [hpz, PrefInstance.valOptU_some]
                cases hnz : G'.graph.partnerU N' (.inr (.inr j)) with
                | none => rw [PrefInstance.valOptU_none]; change (-1 : ℝ) ≤ 2; norm_num
                | some d =>
                  rw [PrefInstance.valOptU_some]
                  cases d <;> (dsimp [G', inapproxGadget]; norm_num)
            have hvu' : G'.voteWeakW M' N' (.inr (.inl j)) = 1 := by
              apply G'.voteWeakW_eq_one
              · intro hEq
                exact huzN ((G'.graph.partnerW_eq_some_iff hN').1 (hEq.symm.trans hpu')).1
              · rw [hpu', PrefInstance.valOptW_some]
                cases hnu' : G'.graph.partnerW N' (.inr (.inl j)) with
                | none => rw [PrefInstance.valOptW_none]; change (-1 : ℝ) ≤ 2; norm_num
                | some d =>
                  rw [PrefInstance.valOptW_some]
                  cases d <;> (dsimp [G', inapproxGadget]; norm_num)
            have hvz' := G'.neg_one_le_voteWeakW M' N' (.inr (.inr j))
            omega
    calc -(B.card : ℤ)
        = ∑ j : Fin m, (if j ∈ B then (-1 : ℤ) else 0) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
              Finset.filter_mem_eq_inter, Finset.univ_inter]; simp
      _ ≤ ∑ j : Fin m, (G'.voteWeakU M' N' (.inr (.inr j)) +
            G'.voteWeakW M' N' (.inr (.inl j)) +
            G'.voteWeakW M' N' (.inr (.inr j))) := Finset.sum_le_sum fun j _ => hpt j
  -- (2) For every `w ∈ W_u`, `voteWeakW (.inl w) + voteWeakU (.inr (.inl w)) ≥ 0`.
  have hSumWu : 0 ≤ ∑ w ∈ W_u,
      (G'.voteWeakW M' N' (.inl w) + G'.voteWeakU M' N' (.inr (.inl w))) := by
    refine Finset.sum_nonneg fun w hw => ?_
    have hpw : G'.graph.partnerW M' (.inl w) = some (.ww' w) :=
      (G'.graph.partnerW_eq_some_iff hM').2 ⟨(hM'_ww w).2 hw, rfl⟩
    have hpw' : G'.graph.partnerU M' (.inr (.inl w)) = some (.ww' w) :=
      (G'.graph.partnerU_eq_some_iff hM').2 ⟨(hM'_ww w).2 hw, rfl⟩
    by_cases hwwN : InapproxEdge.ww' w ∈ N'
    · have hnw : G'.graph.partnerW N' (.inl w) = some (.ww' w) :=
        (G'.graph.partnerW_eq_some_iff hN').2 ⟨hwwN, rfl⟩
      have hnw' : G'.graph.partnerU N' (.inr (.inl w)) = some (.ww' w) :=
        (G'.graph.partnerU_eq_some_iff hN').2 ⟨hwwN, rfl⟩
      rw [G'.voteWeakW_eq_zero_of_eq (hpw.trans hnw.symm),
          G'.voteWeakU_eq_zero_of_eq (hpw'.trans hnw'.symm)]; omega
    · have hnw' : G'.graph.partnerU N' (.inr (.inl w)) = none := by
        rw [G'.graph.partnerU_eq_none_iff, BipartiteGraph.matchedU_iff]; rintro ⟨d, hd, hdu⟩
        cases d with
        | ww' w' =>
          have : w' = w := Sum.inl.inj (Sum.inr.inj hdu); subst this; exact hwwN hd
        | _ => cases hdu
      have hvw' : G'.voteWeakU M' N' (.inr (.inl w)) = 1 := by
        apply G'.voteWeakU_eq_one (by rw [hpw', hnw']; simp)
        rw [hpw', hnw', PrefInstance.valOptU_some, PrefInstance.valOptU_none]
        change (-1 : ℝ) ≤ 1; norm_num
      have hvw := G'.neg_one_le_voteWeakW M' N' (.inl w)
      omega
  -- (3) For `e ∈ M`, `vote(u_e) + vote(w_e) + vote(w'_e)` is always `≥ 0`, and `= 2` when
  -- `w_e` is matched in `N'` to an `orig` edge from `U_u_orig`.
  let M_hit : Finset E := M.filter fun e =>
    ∃ e' : E, InapproxEdge.orig e' ∈ N' ∧ G.wEnd e' = G.wEnd e ∧ G.uEnd e' ∈ U_u
  have hMhit_card : U_u_orig.card ≤ M_hit.card := by
    have hMap : ∀ u ∈ U_u_orig, ∃ e ∈ M_hit, ∃ e' : E,
        InapproxEdge.orig e' ∈ N' ∧ G.uEnd e' = u ∧ G.wEnd e' = G.wEnd e := by
      intro u hu
      obtain ⟨huU, e', he'N, he'u⟩ := Finset.mem_filter.1 hu
      have hwM : G.MatchedW M (G.wEnd e') := (hMaxE e').resolve_left (by
        rw [he'u]; exact (Finset.mem_filter.1 huU).2)
      obtain ⟨e, heM, hew⟩ := BipartiteGraph.matchedW_iff.1 hwM
      refine ⟨e, Finset.mem_filter.2 ⟨heM, e', he'N, hew.symm, he'u ▸ huU⟩,
        e', he'N, he'u, hew.symm⟩
    choose f hfM_hit hfEx using hMap
    have hInj : Function.Injective (fun u : { u // u ∈ U_u_orig } => f u.1 u.2) := by
      rintro ⟨u₁, h₁⟩ ⟨u₂, h₂⟩ hEq
      obtain ⟨e₁, he₁N, he₁u, he₁w⟩ := hfEx u₁ h₁
      obtain ⟨e₂, he₂N, he₂u, he₂w⟩ := hfEx u₂ h₂
      have hwEq : G.wEnd e₁ = G.wEnd e₂ := he₁w.trans ((congrArg G.wEnd hEq).trans he₂w.symm)
      have heEq : InapproxEdge.orig e₁ = InapproxEdge.orig e₂ :=
        hN'.wEnd_inj _ he₁N _ he₂N (congrArg Sum.inl hwEq)
      cases heEq; exact Subtype.ext (he₁u.symm.trans he₂u)
    have hSub : U_u_orig.attach.image (fun u => f u.1 u.2) ⊆ M_hit := by
      intro e he
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 he
      exact hfM_hit u.1 u.2
    calc U_u_orig.card
        = U_u_orig.attach.card := Finset.card_attach.symm
      _ = (U_u_orig.attach.image (fun u => f u.1 u.2)).card :=
          (Finset.card_image_of_injective _ hInj).symm
      _ ≤ M_hit.card := Finset.card_le_card hSub
  have hSumM : (2 * M_hit.card : ℤ) ≤
      ∑ e ∈ M, (G'.voteWeakU M' N' (.inl (G.uEnd e)) +
        G'.voteWeakW M' N' (.inl (G.wEnd e)) +
        G'.voteWeakU M' N' (.inr (.inl (G.wEnd e)))) := by
    have hpt : ∀ e ∈ M, (if e ∈ M_hit then (2 : ℤ) else 0) ≤
        G'.voteWeakU M' N' (.inl (G.uEnd e)) +
        G'.voteWeakW M' N' (.inl (G.wEnd e)) +
        G'.voteWeakU M' N' (.inr (.inl (G.wEnd e))) := by
      intro e heM
      have hpu : G'.graph.partnerU M' (.inl (G.uEnd e)) = some (.orig e) :=
        (G'.graph.partnerU_eq_some_iff hM').2 ⟨(hM'_orig e).2 heM, rfl⟩
      have hpw : G'.graph.partnerW M' (.inl (G.wEnd e)) = some (.orig e) :=
        (G'.graph.partnerW_eq_some_iff hM').2 ⟨(hM'_orig e).2 heM, rfl⟩
      have hpw' : G'.graph.partnerU M' (.inr (.inl (G.wEnd e))) = none := by
        rw [G'.graph.partnerU_eq_none_iff, BipartiteGraph.matchedU_iff]; rintro ⟨d, hd, hdu⟩
        cases d with
        | ww' w' =>
          have : w' = G.wEnd e := Sum.inl.inj (Sum.inr.inj hdu); subst this
          exact (Finset.mem_filter.1 ((hM'_ww _).1 hd)).2
            (BipartiteGraph.matchedW_iff.2 ⟨e, heM, rfl⟩)
        | _ => cases hdu
      by_cases heHit : e ∈ M_hit
      · simp only [heHit, ↓reduceIte]
        obtain ⟨_, e', he'N, he'w, he'uU⟩ := Finset.mem_filter.1 heHit
        have hneE : e' ≠ e := fun h => by
          subst h
          exact (Finset.mem_filter.1 he'uU).2 (BipartiteGraph.matchedU_iff.2 ⟨e', heM, rfl⟩)
        have hNotOrig : InapproxEdge.orig e ∉ N' := fun h =>
          hneE (by
            have hEq := hN'.wEnd_inj (.orig e') he'N (.orig e) h (congrArg Sum.inl he'w)
            cases hEq; rfl)
        have hvu : G'.voteWeakU M' N' (.inl (G.uEnd e)) = 1 := by
          apply G'.voteWeakU_eq_one
          · intro hEq; exact hNotOrig ((G'.graph.partnerU_eq_some_iff hN').1 (hEq.symm.trans hpu)).1
          · rw [hpu, PrefInstance.valOptU_some]
            cases hnu : G'.graph.partnerU N' (.inl (G.uEnd e)) with
            | none => rw [PrefInstance.valOptU_none]; change (-1 : ℝ) ≤ 2; norm_num
            | some d =>
              rw [PrefInstance.valOptU_some]
              cases d <;> (dsimp [G', inapproxGadget]; norm_num)
        have hvw : G'.voteWeakW M' N' (.inl (G.wEnd e)) = 1 := by
          apply G'.voteWeakW_eq_one
          · intro hEq; exact hNotOrig ((G'.graph.partnerW_eq_some_iff hN').1 (hEq.symm.trans hpw)).1
          · rw [hpw, PrefInstance.valOptW_some]
            cases hnw : G'.graph.partnerW N' (.inl (G.wEnd e)) with
            | none => rw [PrefInstance.valOptW_none]; change (-1 : ℝ) ≤ 2; norm_num
            | some d =>
              rw [PrefInstance.valOptW_some]
              cases d <;> (dsimp [G', inapproxGadget]; norm_num)
        have hnw' : G'.graph.partnerU N' (.inr (.inl (G.wEnd e))) = none := by
          rw [G'.graph.partnerU_eq_none_iff, BipartiteGraph.matchedU_iff]; rintro ⟨d, hd, hdu⟩
          cases d with
          | ww' w' =>
            have : w' = G.wEnd e := Sum.inl.inj (Sum.inr.inj hdu); subst this
            have hEq := hN'.wEnd_inj (.ww' (G.wEnd e)) hd (.orig e') he'N
              (congrArg Sum.inl he'w.symm)
            cases hEq
          | _ => cases hdu
        rw [G'.voteWeakU_eq_zero_of_eq (hpw'.trans hnw'.symm)]; omega
      · simp only [heHit, ↓reduceIte]
        by_cases heN : InapproxEdge.orig e ∈ N'
        · have hnu : G'.graph.partnerU N' (.inl (G.uEnd e)) = some (.orig e) :=
            (G'.graph.partnerU_eq_some_iff hN').2 ⟨heN, rfl⟩
          have hnw : G'.graph.partnerW N' (.inl (G.wEnd e)) = some (.orig e) :=
            (G'.graph.partnerW_eq_some_iff hN').2 ⟨heN, rfl⟩
          have hnw' : G'.graph.partnerU N' (.inr (.inl (G.wEnd e))) = none := by
            rw [G'.graph.partnerU_eq_none_iff, BipartiteGraph.matchedU_iff]; rintro ⟨d, hd, hdu⟩
            cases d with
            | ww' w' =>
              have : w' = G.wEnd e := Sum.inl.inj (Sum.inr.inj hdu); subst this
              have hEq := hN'.wEnd_inj (.ww' (G.wEnd e)) hd (.orig e) heN rfl
              cases hEq
            | _ => cases hdu
          rw [G'.voteWeakU_eq_zero_of_eq (hpu.trans hnu.symm),
              G'.voteWeakW_eq_zero_of_eq (hpw.trans hnw.symm),
              G'.voteWeakU_eq_zero_of_eq (hpw'.trans hnw'.symm)]; omega
        · have hvu : G'.voteWeakU M' N' (.inl (G.uEnd e)) = 1 := by
            apply G'.voteWeakU_eq_one
            · intro hEq; exact heN ((G'.graph.partnerU_eq_some_iff hN').1 (hEq.symm.trans hpu)).1
            · rw [hpu, PrefInstance.valOptU_some]
              cases hnu : G'.graph.partnerU N' (.inl (G.uEnd e)) with
              | none => rw [PrefInstance.valOptU_none]; change (-1 : ℝ) ≤ 2; norm_num
              | some d =>
                rw [PrefInstance.valOptU_some]
                cases d <;> (dsimp [G', inapproxGadget]; norm_num)
          have hvw : G'.voteWeakW M' N' (.inl (G.wEnd e)) = 1 := by
            apply G'.voteWeakW_eq_one
            · intro hEq; exact heN ((G'.graph.partnerW_eq_some_iff hN').1 (hEq.symm.trans hpw)).1
            · rw [hpw, PrefInstance.valOptW_some]
              cases hnw : G'.graph.partnerW N' (.inl (G.wEnd e)) with
              | none => rw [PrefInstance.valOptW_none]; change (-1 : ℝ) ≤ 2; norm_num
              | some d =>
                rw [PrefInstance.valOptW_some]
                cases d <;> (dsimp [G', inapproxGadget]; norm_num)
          have hvw' := G'.neg_one_le_voteWeakU M' N' (.inr (.inl (G.wEnd e)))
          omega
    calc (2 * M_hit.card : ℤ)
        = ∑ e ∈ M, (if e ∈ M_hit then (2 : ℤ) else 0) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
              Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 (Finset.filter_subset _ _)]
          simp; ring
      _ ≤ ∑ e ∈ M, (G'.voteWeakU M' N' (.inl (G.uEnd e)) +
            G'.voteWeakW M' N' (.inl (G.wEnd e)) +
            G'.voteWeakU M' N' (.inr (.inl (G.wEnd e)))) := Finset.sum_le_sum hpt
  -- (4) Vertices `u ∈ U_u`: `vote ≥ 1` on `S \ U_u_orig`, `≥ -1` on `U_u_orig`, `≥ 0` elsewhere.
  have hSumUu : ((S \ U_u_orig).card : ℤ) - (U_u_orig.card : ℤ) ≤
      ∑ u ∈ U_u, G'.voteWeakU M' N' (.inl u) := by
    have hpt : ∀ u ∈ U_u,
        ((if u ∈ S \ U_u_orig then (1 : ℤ) else 0) - (if u ∈ U_u_orig then (1 : ℤ) else 0)) ≤
        G'.voteWeakU M' N' (.inl u) := by
      intro u hu
      have hpu : G'.graph.partnerU M' (.inl u) = some (.uu' u (φ ⟨u, hu⟩)) :=
        (G'.graph.partnerU_eq_some_iff hM').2 ⟨(hM'_uu u (φ ⟨u, hu⟩)).2 ⟨hu, rfl⟩, rfl⟩
      by_cases huO : u ∈ U_u_orig
      · have hnot : u ∉ S \ U_u_orig := fun h => (Finset.mem_sdiff.1 h).2 huO
        simp only [huO, hnot, ↓reduceIte]
        have := G'.neg_one_le_voteWeakU M' N' (.inl u); omega
      · have hNoOrig : ∀ e : E, InapproxEdge.orig e ∈ N' → G.uEnd e ≠ u := fun e hN hEu =>
          huO (Finset.mem_filter.2 ⟨hu, e, hN, hEu⟩)
        by_cases huS : u ∈ S \ U_u_orig
        · simp only [huS, huO, ↓reduceIte]
          obtain ⟨hu', hNuz⟩ := (hS_mem u).1 (Finset.mem_sdiff.1 huS).1
          have hne : G'.graph.partnerU M' (.inl u) ≠ G'.graph.partnerU N' (.inl u) := by
            intro hEq
            have huuN : InapproxEdge.uu' u (φ ⟨u, hu⟩) ∈ N' :=
              ((G'.graph.partnerU_eq_some_iff hN').1 (hEq.symm.trans hpu)).1
            have hEq := hN'.wEnd_inj (.uu' u (φ ⟨u, hu⟩)) huuN (.u'z (φ ⟨u, hu⟩)) hNuz rfl
            cases hEq
          have h1 : G'.voteWeakU M' N' (.inl u) = 1 := by
            apply G'.voteWeakU_eq_one hne
            rw [hpu, PrefInstance.valOptU_some]
            cases hnu : G'.graph.partnerU N' (.inl u) with
            | none => rw [PrefInstance.valOptU_none]; change (-1 : ℝ) ≤ 1; norm_num
            | some d =>
              rw [PrefInstance.valOptU_some]
              have hd := (G'.graph.partnerU_eq_some_iff hN').1 hnu
              cases d with
              | orig e => exact False.elim (hNoOrig e hd.1 (Sum.inl.inj hd.2))
              | uu' _ _ => change (1 : ℝ) ≤ 1; norm_num
              | _ => cases hd.2
          omega
        · simp only [huS, huO, ↓reduceIte]
          by_cases heq : G'.graph.partnerU M' (.inl u) = G'.graph.partnerU N' (.inl u)
          · rw [G'.voteWeakU_eq_zero_of_eq heq]; omega
          · have h1 : G'.voteWeakU M' N' (.inl u) = 1 := by
              apply G'.voteWeakU_eq_one heq
              rw [hpu, PrefInstance.valOptU_some]
              cases hnu : G'.graph.partnerU N' (.inl u) with
              | none => rw [PrefInstance.valOptU_none]; change (-1 : ℝ) ≤ 1; norm_num
              | some d =>
                rw [PrefInstance.valOptU_some]
                have hd := (G'.graph.partnerU_eq_some_iff hN').1 hnu
                cases d with
                | orig e => exact False.elim (hNoOrig e hd.1 (Sum.inl.inj hd.2))
                | uu' _ _ => change (1 : ℝ) ≤ 1; norm_num
                | _ => cases hd.2
            omega
    have hSub1 : S \ U_u_orig ⊆ U_u := fun u hu => hS_sub (Finset.mem_sdiff.1 hu).1
    have hSub2 : U_u_orig ⊆ U_u := Finset.filter_subset _ _
    calc ((S \ U_u_orig).card : ℤ) - (U_u_orig.card : ℤ)
        = ∑ u ∈ U_u, ((if u ∈ S \ U_u_orig then (1 : ℤ) else 0) -
            (if u ∈ U_u_orig then (1 : ℤ) else 0)) := by
          rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole,
              Finset.filter_mem_eq_inter, Finset.filter_mem_eq_inter,
              Finset.inter_eq_right.2 hSub1, Finset.inter_eq_right.2 hSub2]
      _ ≤ ∑ u ∈ U_u, G'.voteWeakU M' N' (.inl u) := Finset.sum_le_sum hpt
  -- Combine all 4 sums!
  rw [G'.deltaVoteWeak_eq_sum_add, Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hSplitU : ∑ u : U, G'.voteWeakU M' N' (.inl u) =
      (∑ e ∈ M, G'.voteWeakU M' N' (.inl (G.uEnd e))) +
        ∑ u ∈ U_u, G'.voteWeakU M' N' (.inl u) := by
    have h := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset U)
      (fun u => G.MatchedU M u) (fun u => G'.voteWeakU M' N' (.inl u))).symm
    rw [← hUm_eq] at h
    rw [h, Finset.sum_image fun e₁ h₁ e₂ h₂ hEq => hM.uEnd_inj e₁ h₁ e₂ h₂ hEq]
  have hSplitW : ∑ w : W, G'.voteWeakW M' N' (.inl w) =
      (∑ e ∈ M, G'.voteWeakW M' N' (.inl (G.wEnd e))) +
        ∑ w ∈ W_u, G'.voteWeakW M' N' (.inl w) := by
    have h := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset W)
      (fun w => G.MatchedW M w) (fun w => G'.voteWeakW M' N' (.inl w))).symm
    rw [← hWm_eq] at h
    rw [h, Finset.sum_image fun e₁ h₁ e₂ h₂ hEq => hM.wEnd_inj e₁ h₁ e₂ h₂ hEq]
  have hSplitW' : ∑ w : W, G'.voteWeakU M' N' (.inr (.inl w)) =
      (∑ e ∈ M, G'.voteWeakU M' N' (.inr (.inl (G.wEnd e)))) +
        ∑ w ∈ W_u, G'.voteWeakU M' N' (.inr (.inl w)) := by
    have h := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset W)
      (fun w => G.MatchedW M w) (fun w => G'.voteWeakU M' N' (.inr (.inl w)))).symm
    rw [← hWm_eq] at h
    rw [h, Finset.sum_image fun e₁ h₁ e₂ h₂ hEq => hM.wEnd_inj e₁ h₁ e₂ h₂ hEq]
  rw [hSplitU, hSplitW, hSplitW']
  have hSumM_eq : (∑ e ∈ M, G'.voteWeakU M' N' (.inl (G.uEnd e))) +
      (∑ e ∈ M, G'.voteWeakW M' N' (.inl (G.wEnd e))) +
      (∑ e ∈ M, G'.voteWeakU M' N' (.inr (.inl (G.wEnd e)))) =
      ∑ e ∈ M, (G'.voteWeakU M' N' (.inl (G.uEnd e)) +
        G'.voteWeakW M' N' (.inl (G.wEnd e)) +
        G'.voteWeakU M' N' (.inr (.inl (G.wEnd e)))) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hSumWu_eq : (∑ w ∈ W_u, G'.voteWeakW M' N' (.inl w)) +
      (∑ w ∈ W_u, G'.voteWeakU M' N' (.inr (.inl w))) =
      ∑ w ∈ W_u, (G'.voteWeakW M' N' (.inl w) + G'.voteWeakU M' N' (.inr (.inl w))) :=
    (Finset.sum_add_distrib).symm
  have hCardS : S.card ≤ (S \ U_u_orig).card + U_u_orig.card := by
    have h1 : S ⊆ (S \ U_u_orig) ∪ U_u_orig := fun u hu => by
      by_cases h : u ∈ U_u_orig
      · exact Finset.mem_union_right _ h
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hu, h⟩)
    exact le_trans (Finset.card_le_card h1) (Finset.card_union_le _ _)
  linarith

/-- Arithmetic note on `main.tex:549`: the inequality
`(2 - ε) * n * (3 / 4 + ε) > (3 / 2 + ε) * n` holds iff `0 < ε < 1 / 4`, NOT for all
`ε < 1 / 2` as printed in `main.tex:549` (witnessed here at `ε = 1 / 3`). -/
theorem inapprox_eps_threshold_counterexample :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧
      ∀ n : ℝ, 0 < n → ¬ ((3 / 2 + ε) * n < (2 - ε) * n * (3 / 4 + ε)) :=
  ⟨1 / 3, by norm_num, by norm_num, fun n hn h => by nlinarith⟩

/-- Sharp arithmetic inequality for Theorem 5 (`main.tex:549`): for any `0 < δ < 1 / 4` and any
`ε ≥ δ`, `(3 / 2 + δ) < (2 - δ) * (3 / 4 + ε)`. -/
theorem inapprox_eps_threshold_valid {δ ε : ℝ} (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4) (hδle : δ ≤ ε) :
    3 / 2 + δ < (2 - δ) * (3 / 4 + ε) := by
  nlinarith

end

end Papers.arxiv_2310_12269

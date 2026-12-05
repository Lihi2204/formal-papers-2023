module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Devsi Bantva, P L Vihol, "Some techniques
   to find large lower bound trees for the radio number", arXiv:2303.06432,
   https://arxiv.org/abs/2303.06432. Original paper copyright (c) 2023 Devsi Bantva, P L Vihol,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Caterpillar.Basic
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Papers.arxiv_2303_06432.WeightCenter
import Mathlib.Tactic.Ring

/-!
# Leaf-Attachment Graph Operation (`*₂`), `T_{S_k}`, and `T_{D_k}`

This module formalizes construction `*₂` (`leafAttach`, written `T_{T'}` in the source paper)
and its specializations `starTree` (`T_{S_k}`) and `doubleStarTree` (`T_{D_k}`) from Section 3 of
Bantva and Vihol, *Some techniques to find large lower bound trees for the radio number*
(`arXiv:2303.06432`):

1. **General leaf-attachment operation (`LeafAttachVert`, `leafAttach`, `leafAttachEmbed`)**:
   given graphs `T'` on `V'`, `T` on `V`, and base vertex `w₀ : V`, `leafAttach T' T w₀`
   identifies `w₀` of a copy of `T` at each leaf `l ∈ T'.leafSet`.
2. **Vertex count, tree preservation, and exact distances**: `card_leafAttachVert`,
   `leafAttachVertSplitEquiv`, `leafAttach_isTree`, `leafAttach_dist_base`,
   `leafAttach_dist_same`, `leafAttach_dist_base_copy`, and `leafAttach_dist_diff`.
3. **Specializations `starTree` (`T_{S_k}`) and `doubleStarTree` (`T_{D_k}`)**: definitions,
   leaf-set characterizations, vertex counts (`card_starTree`, `card_doubleStarTree`), base
   distances in `S_k` and `D_k`, and tree preservation (`starTree_isTree`, `doubleStarTree_isTree`).

## Source correspondence

- `NCETDM_Paper_DM-275.tex`, Section 3:
  construction `*₂` (`T_{T'}`, `T_{S_k}`, `T_{D_k}`), Observation 3.1 `(a)` counts.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_06432

open SimpleGraph

/-! ### 1. Leaf-Attachment Vertices, Graph Definition, and Embeddings -/

section LeafAttachDef

variable {V' V : Type*}

/-- Vertex type of `leafAttach T' T w₀`: base vertices `V'` together with non-root vertices
`v ≠ w₀` of one copy of `T` per leaf `l ∈ T'.leafSet`. -/
inductive LeafAttachVert (T' : SimpleGraph V') (w₀ : V) : Type _
  | inl : V' → LeafAttachVert T' w₀
  | inr : T'.leafSet × {v : V // v ≠ w₀} → LeafAttachVert T' w₀

/-- Explicit equivalence between `LeafAttachVert T' w₀` and `V' ⊕ (T'.leafSet × {v // v ≠ w₀})`. -/
def leafAttachVertEquiv (T' : SimpleGraph V') (w₀ : V) :
    LeafAttachVert T' w₀ ≃ V' ⊕ (T'.leafSet × {v : V // v ≠ w₀}) where
  toFun | .inl x => .inl x | .inr p => .inr p
  invFun | .inl x => .inl x | .inr p => .inr p
  left_inv | .inl _ => rfl | .inr _ => rfl
  right_inv | .inl _ => rfl | .inr _ => rfl

@[simp] theorem leafAttachVertEquiv_inl (T' : SimpleGraph V') (w₀ : V) (x : V') :
    leafAttachVertEquiv T' w₀ (.inl x) = .inl x := by rfl

@[simp] theorem leafAttachVertEquiv_inr (T' : SimpleGraph V') (w₀ : V)
    (p : T'.leafSet × {v : V // v ≠ w₀}) :
    leafAttachVertEquiv T' w₀ (.inr p) = .inr p := by rfl

@[simp] theorem leafAttachVertEquiv_symm_inl (T' : SimpleGraph V') (w₀ : V) (x : V') :
    (leafAttachVertEquiv T' w₀).symm (.inl x) = .inl x := by rfl

@[simp] theorem leafAttachVertEquiv_symm_inr (T' : SimpleGraph V') (w₀ : V)
    (p : T'.leafSet × {v : V // v ≠ w₀}) :
    (leafAttachVertEquiv T' w₀).symm (.inr p) = .inr p := by rfl

/-- Finite-type instance on `LeafAttachVert T' w₀` without requiring `DecidableEq`. -/
noncomputable instance instFintypeLeafAttachVert [Fintype V'] [Fintype V]
    (T' : SimpleGraph V') (w₀ : V) : Fintype (LeafAttachVert T' w₀) := by
  classical exact Fintype.ofEquiv _ (leafAttachVertEquiv T' w₀).symm

/-- Leaf-attachment graph `T_{T'}` identifying `w₀` of a copy of `T` at each leaf of `T'`. -/
def leafAttach (T' : SimpleGraph V') (T : SimpleGraph V) (w₀ : V) :
    SimpleGraph (LeafAttachVert T' w₀) where
  Adj
    | .inl x, .inl y => T'.Adj x y
    | .inl x, .inr (l, v) => x = l.1 ∧ T.Adj w₀ v.1
    | .inr (l, v), .inl x => x = l.1 ∧ T.Adj w₀ v.1
    | .inr (l₁, u), .inr (l₂, v) => l₁ = l₂ ∧ T.Adj u.1 v.1
  symm.symm
    | .inl _, .inl _ => fun h ↦ h.symm
    | .inl _, .inr _ => id
    | .inr _, .inl _ => id
    | .inr _, .inr _ => fun ⟨hl, h⟩ ↦ ⟨hl.symm, h.symm⟩
  loopless.irrefl
    | .inl _ => T'.irrefl
    | .inr _ => fun ⟨_, h⟩ ↦ T.irrefl h

theorem leafAttach_def (T' : SimpleGraph V') (T : SimpleGraph V) (w₀ : V) :
    (leafAttach T' T w₀).Adj = fun a b ↦ match a, b with
      | .inl x, .inl y => T'.Adj x y
      | .inl x, .inr (l, v) => x = l.1 ∧ T.Adj w₀ v.1
      | .inr (l, v), .inl x => x = l.1 ∧ T.Adj w₀ v.1
      | .inr (l₁, u), .inr (l₂, v) => l₁ = l₂ ∧ T.Adj u.1 v.1 := by rfl

@[simp] theorem leafAttach_adj_inl_inl {T' : SimpleGraph V'} {T : SimpleGraph V} {w₀ : V}
    {x y : V'} : (leafAttach T' T w₀).Adj (.inl x) (.inl y) ↔ T'.Adj x y := by rfl

@[simp] theorem leafAttach_adj_inl_inr {T' : SimpleGraph V'} {T : SimpleGraph V} {w₀ : V} {x : V'}
    {p : T'.leafSet × {v : V // v ≠ w₀}} :
    (leafAttach T' T w₀).Adj (.inl x) (.inr p) ↔ x = p.1.1 ∧ T.Adj w₀ p.2.1 := by rfl

@[simp] theorem leafAttach_adj_inr_inl {T' : SimpleGraph V'} {T : SimpleGraph V} {w₀ : V}
    {p : T'.leafSet × {v : V // v ≠ w₀}} {x : V'} :
    (leafAttach T' T w₀).Adj (.inr p) (.inl x) ↔ x = p.1.1 ∧ T.Adj w₀ p.2.1 := by rfl

@[simp] theorem leafAttach_adj_inr_inr {T' : SimpleGraph V'} {T : SimpleGraph V} {w₀ : V}
    {p q : T'.leafSet × {v : V // v ≠ w₀}} :
    (leafAttach T' T w₀).Adj (.inr p) (.inr q) ↔ p.1 = q.1 ∧ T.Adj p.2.1 q.2.1 := by rfl

/-- Inclusion of the base graph `T'` into `leafAttach T' T w₀`. -/
def leafAttachBase {T' : SimpleGraph V'} {w₀ : V} (x : V') : LeafAttachVert T' w₀ := .inl x

theorem leafAttachBase_def {T' : SimpleGraph V'} {w₀ : V} :
    (leafAttachBase (T' := T') (w₀ := w₀)) = LeafAttachVert.inl := by rfl

@[simp] theorem leafAttachBase_apply {T' : SimpleGraph V'} {w₀ : V} (x : V') :
    leafAttachBase (T' := T') (w₀ := w₀) x = .inl x := by rfl

/-- Inclusion of the `l`-th copy of `T` into `leafAttach T' T w₀`, sending `w₀` to `.inl l.1`. -/
noncomputable def leafAttachEmbed {T' : SimpleGraph V'} {w₀ : V}
    (l : T'.leafSet) (v : V) : LeafAttachVert T' w₀ := by
  classical exact if h : v = w₀ then .inl l.1 else .inr (l, ⟨v, h⟩)

@[simp] theorem leafAttachEmbed_root {T' : SimpleGraph V'} {w₀ : V} (l : T'.leafSet) :
    leafAttachEmbed (T' := T') (w₀ := w₀) l w₀ = .inl l.1 := by
  classical simp [leafAttachEmbed]

theorem leafAttachEmbed_of_ne {T' : SimpleGraph V'} {w₀ : V}
    (l : T'.leafSet) {v : V} (hv : v ≠ w₀) :
    leafAttachEmbed (T' := T') (w₀ := w₀) l v = .inr (l, ⟨v, hv⟩) := by
  classical simp [leafAttachEmbed, hv]

theorem leafAttachEmbed_injective {T' : SimpleGraph V'} {w₀ : V} (l : T'.leafSet) :
    Function.Injective (leafAttachEmbed (T' := T') (w₀ := w₀) l) := by
  intro u v huv
  by_cases hu : u = w₀ <;> by_cases hv : v = w₀ <;> simp_all [leafAttachEmbed_of_ne]

theorem leafAttachEmbed_ne_of_ne {T' : SimpleGraph V'} {w₀ : V}
    {l₁ l₂ : T'.leafSet} (hl : l₁ ≠ l₂) (u v : V) :
    leafAttachEmbed (T' := T') (w₀ := w₀) l₁ u ≠ leafAttachEmbed l₂ v := by
  intro h
  by_cases hu : u = w₀ <;> by_cases hv : v = w₀ <;>
    simp_all [leafAttachEmbed_of_ne, Subtype.ext_iff]

theorem leafAttach_adj_embed_iff {T' : SimpleGraph V'} {T : SimpleGraph V} {w₀ : V}
    (l : T'.leafSet) (u v : V) :
    (leafAttach T' T w₀).Adj (leafAttachEmbed l u) (leafAttachEmbed l v) ↔ T.Adj u v := by
  by_cases hu : u = w₀ <;> by_cases hv : v = w₀
  · subst hu; subst hv; simp
  · subst hu; rw [leafAttachEmbed_root, leafAttachEmbed_of_ne l hv]; simp
  · subst hv; rw [leafAttachEmbed_of_ne l hu, leafAttachEmbed_root]; simp [T.adj_comm]
  · rw [leafAttachEmbed_of_ne l hu, leafAttachEmbed_of_ne l hv]; simp

/-- Graph homomorphism embedding `T'` as the base of `leafAttach T' T w₀`. -/
def leafAttachBaseHom (T' : SimpleGraph V') (T : SimpleGraph V) (w₀ : V) :
    T' →g leafAttach T' T w₀ where
  toFun := .inl
  map_rel' h := (leafAttach_adj_inl_inl).mpr h

@[simp] theorem leafAttachBaseHom_apply (T' : SimpleGraph V') (T : SimpleGraph V) (w₀ : V)
    (x : V') : leafAttachBaseHom T' T w₀ x = .inl x := by rfl

/-- Graph homomorphism embedding the `l`-th copy of `T` into `leafAttach T' T w₀`. -/
noncomputable def leafAttachEmbedHom (T' : SimpleGraph V') (T : SimpleGraph V) (w₀ : V)
    (l : T'.leafSet) : T →g leafAttach T' T w₀ where
  toFun := leafAttachEmbed l
  map_rel' h := (leafAttach_adj_embed_iff l _ _).mpr h

@[simp] theorem leafAttachEmbedHom_apply (T' : SimpleGraph V') (T : SimpleGraph V) (w₀ : V)
    (l : T'.leafSet) (v : V) : leafAttachEmbedHom T' T w₀ l v = leafAttachEmbed l v := by rfl

/-- Vertex-count formula for `LeafAttachVert T' w₀`. -/
theorem card_leafAttachVert [Fintype V'] [Fintype V] (T' : SimpleGraph V') (w₀ : V) :
    Fintype.card (LeafAttachVert T' w₀) =
      Fintype.card V' + T'.leafSet.ncard * (Fintype.card V - 1) := by
  classical
  rw [Fintype.card_congr (leafAttachVertEquiv T' w₀), Fintype.card_sum, Fintype.card_prod,
    Set.ncard_eq_toFinset_card', Set.toFinset_card,
    Fintype.card_subtype_compl, Fintype.card_subtype_eq w₀]

/-- Decomposition of `LeafAttachVert T' w₀` into non-leaf base vertices and full `V`-copies. -/
noncomputable def leafAttachVertSplitEquiv (T' : SimpleGraph V') (w₀ : V) :
    LeafAttachVert T' w₀ ≃ {x : V' // ¬ T'.IsLeaf x} ⊕ (T'.leafSet × V) where
  toFun
    | .inl x => by
      classical
      exact if hx : x ∈ T'.leafSet then .inr (⟨x, hx⟩, w₀) else .inl ⟨x, mem_leafSet_iff.not.mp hx⟩
    | .inr (l, v) => .inr (l, v.1)
  invFun | .inl x => .inl x.1 | .inr (l, v) => leafAttachEmbed l v
  left_inv
    | .inl x => by
      classical dsimp only; split_ifs with hx
      · exact leafAttachEmbed_root ⟨x, hx⟩
      · rfl
    | .inr (l, v) => leafAttachEmbed_of_ne l v.2
  right_inv
    | .inl ⟨x, hx⟩ => by
      classical dsimp only; split_ifs with h
      · exact absurd (mem_leafSet_iff.mp h) hx
      · rfl
    | .inr (l, v) => by
      classical by_cases hv : v = w₀
      · subst hv; dsimp only; rw [leafAttachEmbed_root]; dsimp only
        split_ifs with h <;> [rfl; exact absurd l.2 h]
      · dsimp only; rw [leafAttachEmbed_of_ne l hv]

@[simp] theorem leafAttachVertSplitEquiv_inr (T' : SimpleGraph V') (w₀ : V)
    (p : T'.leafSet × {v : V // v ≠ w₀}) :
    leafAttachVertSplitEquiv T' w₀ (.inr p) = .inr (p.1, p.2.1) := by rfl

@[simp] theorem leafAttachVertSplitEquiv_symm_inl (T' : SimpleGraph V') (w₀ : V)
    (x : {x : V' // ¬ T'.IsLeaf x}) :
    (leafAttachVertSplitEquiv T' w₀).symm (.inl x) = .inl x.1 := by rfl

@[simp] theorem leafAttachVertSplitEquiv_symm_inr (T' : SimpleGraph V') (w₀ : V)
    (p : T'.leafSet × V) :
    (leafAttachVertSplitEquiv T' w₀).symm (.inr p) = leafAttachEmbed p.1 p.2 := by rfl

end LeafAttachDef

/-! ### 2. Tree Property and Exact Distances in `leafAttach` -/

section LeafAttachTreeAndDist

variable {V' V : Type*} {T' : SimpleGraph V'} {T : SimpleGraph V} {w₀ : V}

private def isBaseVert : LeafAttachVert T' w₀ → Bool | .inl _ => true | .inr _ => false

private def inCopyVert (l : T'.leafSet) : LeafAttachVert T' w₀ → Prop
  | .inl _ => False | .inr (l', _) => l' = l

private def projBase (T' : SimpleGraph V') (w₀ : V) : LeafAttachVert T' w₀ → V'
  | .inl x => x | .inr (l, _) => l.1

private theorem projBase_embed (l : T'.leafSet) (u : V) :
    projBase T' w₀ (leafAttachEmbed l u) = l.1 := by
  by_cases hu : u = w₀ <;> simp [hu, leafAttachEmbed_of_ne, projBase]

private noncomputable def projCopy (T' : SimpleGraph V') (w₀ : V) (l : T'.leafSet) :
    LeafAttachVert T' w₀ → V
  | .inl _ => w₀ | .inr (l', v) => by classical exact if l' = l then v.1 else w₀

private theorem projCopy_embed (l l' : T'.leafSet) (u : V) :
    projCopy T' w₀ l (leafAttachEmbed l' u) = by classical exact if l' = l then u else w₀ := by
  classical by_cases hu : u = w₀ <;> simp [hu, leafAttachEmbed_of_ne, projCopy]

private theorem projCopy_eq_or_adj (l : T'.leafSet) {a b : LeafAttachVert T' w₀}
    (h : (leafAttach T' T w₀).Adj a b) :
    projCopy T' w₀ l a = projCopy T' w₀ l b ∨
      (T.Adj (projCopy T' w₀ l a) (projCopy T' w₀ l b) ∧
        a = leafAttachEmbed l (projCopy T' w₀ l a) ∧
        b = leafAttachEmbed l (projCopy T' w₀ l b)) := by
  classical
  rcases a with x | ⟨la, ua⟩ <;> rcases b with y | ⟨lb, vb⟩
  · exact Or.inl rfl
  · obtain ⟨rfl, hadj⟩ := leafAttach_adj_inl_inr.mp h
    by_cases hl : lb = l
    · subst hl; exact Or.inr ⟨by simpa [projCopy] using hadj,
        by simp [projCopy], by simp [projCopy, leafAttachEmbed_of_ne lb vb.2]⟩
    · exact Or.inl (by simp [projCopy, hl])
  · obtain ⟨rfl, hadj⟩ := leafAttach_adj_inr_inl.mp h
    by_cases hl : la = l
    · subst hl; exact Or.inr ⟨by simpa [projCopy] using hadj.symm,
        by simp [projCopy, leafAttachEmbed_of_ne la ua.2], by simp [projCopy]⟩
    · exact Or.inl (by simp [projCopy, hl])
  · obtain ⟨rfl, hadj⟩ := leafAttach_adj_inr_inr.mp h
    by_cases hl : la = l
    · subst hl; exact Or.inr ⟨by simpa [projCopy] using hadj,
        by simp [projCopy, leafAttachEmbed_of_ne la ua.2],
        by simp [projCopy, leafAttachEmbed_of_ne la vb.2]⟩
    · exact Or.inl (by simp [projCopy, hl])

private def projBaseWalkDelete {x y : V'} :
    ∀ {a b : LeafAttachVert T' w₀},
      ((leafAttach T' T w₀).deleteEdges {s(.inl x, .inl y)}).Walk a b →
        (T'.deleteEdges {s(x, y)}).Walk (projBase T' w₀ a) (projBase T' w₀ b)
  | _, _, .nil => .nil
  | u, _, .cons (v := v) huv q => match u, v, huv with
    | .inl _, .inl _, huv =>
      let h := deleteEdges_adj.mp huv
      Walk.cons (deleteEdges_adj.mpr ⟨(leafAttach_adj_inl_inl).mp h.1, fun hs ↦ h.2 (by
        rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [projBase])⟩)
        (projBaseWalkDelete q)
    | .inl _, .inr _, huv => by
      dsimp only [projBase]
      exact (leafAttach_adj_inl_inr.mp (deleteEdges_adj.mp huv).1).1 ▸ projBaseWalkDelete q
    | .inr _, .inl _, huv => by
      dsimp only [projBase]
      exact (leafAttach_adj_inr_inl.mp (deleteEdges_adj.mp huv).1).1.symm ▸ projBaseWalkDelete q
    | .inr _, .inr _, huv => by
      dsimp only [projBase]
      exact congrArg Subtype.val
        (leafAttach_adj_inr_inr.mp (deleteEdges_adj.mp huv).1).1 ▸ projBaseWalkDelete q

private noncomputable def projCopyWalkDelete (l : T'.leafSet) {u v : V} :
    ∀ {a b : LeafAttachVert T' w₀},
      ((leafAttach T' T w₀).deleteEdges
        {s(leafAttachEmbed (T' := T') (w₀ := w₀) l u, leafAttachEmbed l v)}).Walk a b →
        (T.deleteEdges {s(u, v)}).Walk (projCopy T' w₀ l a) (projCopy T' w₀ l b)
  | _, _, .nil => .nil
  | u₁, _, .cons (v := u₂) h12 q => by
    classical
    exact if heq : projCopy T' w₀ l u₁ = projCopy T' w₀ l u₂ then
      heq ▸ projCopyWalkDelete l q
    else
      let h := deleteEdges_adj.mp h12
      let hinfo := (projCopy_eq_or_adj l h.1).resolve_left heq
      Walk.cons (deleteEdges_adj.mpr ⟨hinfo.1, fun hs ↦ h.2 (by
        rw [hinfo.2.1, hinfo.2.2]
        rcases Sym2.eq_iff.mp hs with ⟨hL, hR⟩ | ⟨hL, hR⟩ <;>
          simp [hL, hR, Sym2.eq_swap])⟩) (projCopyWalkDelete l q)

/-- `leafAttach T' T w₀` is connected whenever both `T'` and `T` are connected. -/
theorem leafAttach_connected (hT' : T'.Connected) (hT : T.Connected) :
    (leafAttach T' T w₀).Connected := by
  obtain ⟨x₀⟩ := hT'.nonempty
  have hreach_inl : ∀ x y : V', (leafAttach T' T w₀).Reachable (.inl x) (.inl y) :=
    fun x y ↦ (hT' x y).map (leafAttachBaseHom T' T w₀)
  have hreach_x0 : ∀ z : LeafAttachVert T' w₀,
      (leafAttach T' T w₀).Reachable z (.inl x₀) := by
    rintro (x | ⟨l, v⟩)
    · exact hreach_inl x x₀
    · have h1 := (hT v.1 w₀).map (leafAttachEmbedHom T' T w₀ l)
      change (leafAttach T' T w₀).Reachable (leafAttachEmbed l v.1) (leafAttachEmbed l w₀) at h1
      rw [leafAttachEmbed_of_ne l v.2, leafAttachEmbed_root] at h1
      exact h1.trans (hreach_inl l.1 x₀)
  have : Nonempty (LeafAttachVert T' w₀) := ⟨.inl x₀⟩
  exact ⟨fun a b ↦ (hreach_x0 a).trans (hreach_x0 b).symm⟩

/-- `leafAttach T' T w₀` is acyclic whenever both `T'` and `T` are acyclic. -/
theorem leafAttach_isAcyclic (hT' : T'.IsAcyclic) (hT : T.IsAcyclic) :
    (leafAttach T' T w₀).IsAcyclic := by
  rw [isAcyclic_iff_forall_adj_isBridge]
  intro a b hab
  rw [isBridge_iff]; rintro ⟨p⟩
  have hbridge_copy : ∀ (l : T'.leafSet) {u v : V}, T.Adj u v →
      a = leafAttachEmbed l u → b = leafAttachEmbed l v → False := by
    intro l u v hadj ha hb; subst ha; subst hb
    have hbr := isAcyclic_iff_forall_adj_isBridge.mp hT hadj
    rw [isBridge_iff] at hbr
    have hq := projCopyWalkDelete l p; simp only [projCopy_embed, ↓reduceIte] at hq
    exact hbr ⟨hq⟩
  rcases a with x | ⟨l, u⟩ <;> rcases b with y | ⟨l', v⟩
  · have hbr := isAcyclic_iff_forall_adj_isBridge.mp hT' ((leafAttach_adj_inl_inl).mp hab)
    rw [isBridge_iff] at hbr; exact hbr ⟨projBaseWalkDelete p⟩
  · obtain ⟨rfl, hadj⟩ := leafAttach_adj_inl_inr.mp hab
    exact hbridge_copy l' hadj (leafAttachEmbed_root l').symm (leafAttachEmbed_of_ne l' v.2).symm
  · obtain ⟨rfl, hadj⟩ := leafAttach_adj_inr_inl.mp hab
    exact hbridge_copy l hadj.symm (leafAttachEmbed_of_ne l u.2).symm (leafAttachEmbed_root l).symm
  · obtain ⟨rfl, hadj⟩ := leafAttach_adj_inr_inr.mp hab
    exact hbridge_copy l hadj (leafAttachEmbed_of_ne l u.2).symm (leafAttachEmbed_of_ne l v.2).symm

/-- `leafAttach T' T w₀` is a tree whenever both `T'` and `T` are trees. -/
theorem leafAttach_isTree (hT' : T'.IsTree) (hT : T.IsTree) :
    (leafAttach T' T w₀).IsTree :=
  ⟨leafAttach_connected hT'.connected hT.connected,
   leafAttach_isAcyclic hT'.isAcyclic hT.isAcyclic⟩

private noncomputable def baseSteps {a b : LeafAttachVert T' w₀} :
    (leafAttach T' T w₀).Walk a b → ℕ
  | .nil => 0
  | @Walk.cons _ _ u v _ _ q => (if isBaseVert u && isBaseVert v then 1 else 0) + baseSteps q

private noncomputable def copySteps (l : T'.leafSet) {a b : LeafAttachVert T' w₀} :
    (leafAttach T' T w₀).Walk a b → ℕ
  | .nil => 0
  | @Walk.cons _ _ u v _ _ q =>
    (by classical exact if inCopyVert l u ∨ inCopyVert l v then 1 else 0) + copySteps l q

private theorem dist_projBase_le_baseSteps (hT' : T'.Connected) {a b : LeafAttachVert T' w₀}
    (p : (leafAttach T' T w₀).Walk a b) :
    T'.dist (projBase T' w₀ a) (projBase T' w₀ b) ≤ baseSteps p := by
  induction p with
  | nil => simp [baseSteps]
  | @cons u v w huv _ ih =>
    simp only [baseSteps]
    rcases u with x | ⟨_, _⟩ <;> rcases v with y | ⟨_, _⟩
    · have h1 : T'.dist x y = 1 := dist_eq_one_iff_adj.mpr (leafAttach_adj_inl_inl.mp huv)
      have htri := hT'.dist_triangle (u := x) (v := y) (w := projBase T' w₀ w)
      simp only [projBase, isBaseVert, Bool.and_self, ↓reduceIte] at htri ih ⊢; omega
    · obtain ⟨rfl, -⟩ := leafAttach_adj_inl_inr.mp huv; simpa [projBase, isBaseVert] using ih
    · obtain ⟨rfl, -⟩ := leafAttach_adj_inr_inl.mp huv; simpa [projBase, isBaseVert] using ih
    · obtain ⟨rfl, -⟩ := leafAttach_adj_inr_inr.mp huv; simpa [projBase, isBaseVert] using ih

private theorem dist_projCopy_le_copySteps (hT : T.Connected) (l : T'.leafSet)
    {a b : LeafAttachVert T' w₀} (p : (leafAttach T' T w₀).Walk a b) :
    T.dist (projCopy T' w₀ l a) (projCopy T' w₀ l b) ≤ copySteps l p := by
  classical
  induction p with
  | nil => simp [copySteps]
  | @cons u v w huv _ ih =>
    simp only [copySteps]
    by_cases hcp : inCopyVert l u ∨ inCopyVert l v
    · have hadj : T.Adj (projCopy T' w₀ l u) (projCopy T' w₀ l v) := by
        rcases u with _ | ⟨la, _⟩ <;> rcases v with _ | ⟨lb, _⟩
        · simp [inCopyVert] at hcp
        · obtain ⟨rfl, h⟩ := leafAttach_adj_inl_inr.mp huv
          have hlb : lb = l := by simpa [inCopyVert] using hcp
          simpa [projCopy, hlb] using h
        · obtain ⟨rfl, h⟩ := leafAttach_adj_inr_inl.mp huv
          have hla : la = l := by simpa [inCopyVert] using hcp
          simpa [projCopy, hla] using h.symm
        · obtain ⟨rfl, h⟩ := leafAttach_adj_inr_inr.mp huv
          have hla : la = l := by rcases hcp with h1 | h1 <;> exact h1
          simpa [projCopy, hla] using h
      have h1 := dist_eq_one_iff_adj.mpr hadj
      have htri := hT.dist_triangle
        (u := projCopy T' w₀ l u) (v := projCopy T' w₀ l v) (w := projCopy T' w₀ l w)
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hcp h]; omega
    · simp only [inCopyVert, not_or] at hcp
      have heq : projCopy T' w₀ l u = projCopy T' w₀ l v := by
        rcases u with _ | ⟨la, _⟩ <;> rcases v with _ | ⟨lb, _⟩ <;>
          simp [projCopy, hcp.1, hcp.2]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by simp [inCopyVert, hcp.1, hcp.2]), heq]; omega

private theorem baseSteps_le_length {a b : LeafAttachVert T' w₀}
    (p : (leafAttach T' T w₀).Walk a b) : baseSteps p ≤ p.length := by
  induction p with
  | nil => simp [baseSteps]
  | cons _ _ ih => simp only [baseSteps, Walk.length_cons]; split_ifs <;> omega

private theorem copySteps_le_length {a b : LeafAttachVert T' w₀}
    (l : T'.leafSet) (p : (leafAttach T' T w₀).Walk a b) : copySteps l p ≤ p.length := by
  induction p with
  | nil => simp [copySteps]
  | cons _ _ ih => simp only [copySteps, Walk.length_cons]; split_ifs <;> omega

private theorem baseSteps_add_copySteps_le {a b : LeafAttachVert T' w₀}
    (l : T'.leafSet) (p : (leafAttach T' T w₀).Walk a b) :
    baseSteps p + copySteps l p ≤ p.length := by
  classical
  induction p with
  | nil => simp [baseSteps, copySteps]
  | @cons u v _ _ _ ih =>
    have hstep : (if isBaseVert u && isBaseVert v then 1 else 0) +
        (if inCopyVert l u ∨ inCopyVert l v then 1 else 0) ≤ 1 := by
      rcases u with _ | ⟨_, _⟩ <;> rcases v with _ | ⟨_, _⟩ <;>
        split_ifs <;> simp_all [isBaseVert, inCopyVert]
    simp only [baseSteps, copySteps, Walk.length_cons]; omega

private theorem base_copy_two_step {u v : LeafAttachVert T' w₀} {l₁ l₂ : T'.leafSet}
    (hl : l₁ ≠ l₂) (huv : (leafAttach T' T w₀).Adj u v) :
    (if isBaseVert u && isBaseVert v then 1 else 0) +
      (by classical exact if inCopyVert l₁ u ∨ inCopyVert l₁ v then 1 else 0) +
      (by classical exact if inCopyVert l₂ u ∨ inCopyVert l₂ v then 1 else 0) ≤ 1 := by
  classical
  rcases u with _ | ⟨la, _⟩ <;> rcases v with _ | ⟨lb, _⟩ <;>
    (try obtain ⟨rfl, -⟩ := leafAttach_adj_inr_inr.mp huv) <;>
    split_ifs <;> simp_all [isBaseVert, inCopyVert]

private theorem baseSteps_add_two_copySteps_le {a b : LeafAttachVert T' w₀}
    {l₁ l₂ : T'.leafSet} (hl : l₁ ≠ l₂) (p : (leafAttach T' T w₀).Walk a b) :
    baseSteps p + copySteps l₁ p + copySteps l₂ p ≤ p.length := by
  induction p with
  | nil => simp [baseSteps, copySteps]
  | @cons u v _ huv _ ih =>
    have hstep := base_copy_two_step hl huv
    simp only [baseSteps, copySteps, Walk.length_cons]; omega

/-- Exact distance between two base vertices in `leafAttach T' T w₀`. -/
theorem leafAttach_dist_base (hT' : T'.Connected) (hT : T.Connected) (x y : V') :
    (leafAttach T' T w₀).dist (.inl x) (.inl y) = T'.dist x y := by
  apply le_antisymm
  · exact (leafAttachBaseHom T' T w₀).dist_le (hT' x y)
  · obtain ⟨p, hp⟩ := (leafAttach_connected (w₀ := w₀) hT' hT).exists_walk_length_eq_dist
      (.inl x) (.inl y)
    have h1 := dist_projBase_le_baseSteps hT' p
    have h2 := baseSteps_le_length p
    dsimp only [projBase] at h1; omega

/-- Exact distance between two vertices in the same copy of `T` in `leafAttach T' T w₀`. -/
theorem leafAttach_dist_same (hT' : T'.Connected) (hT : T.Connected) (l : T'.leafSet)
    (u v : V) :
    (leafAttach T' T w₀).dist (leafAttachEmbed l u) (leafAttachEmbed l v) = T.dist u v := by
  apply le_antisymm
  · exact (leafAttachEmbedHom T' T w₀ l).dist_le (hT u v)
  · obtain ⟨p, hp⟩ := (leafAttach_connected (w₀ := w₀) hT' hT).exists_walk_length_eq_dist
      (leafAttachEmbed l u) (leafAttachEmbed l v)
    simpa [projCopy_embed, hp] using
      (dist_projCopy_le_copySteps hT l p).trans (copySteps_le_length l p)

/-- Exact distance between a base vertex and a vertex in copy `l` of `T`. -/
theorem leafAttach_dist_base_copy (hT' : T'.Connected) (hT : T.Connected) (x : V')
    (l : T'.leafSet) (u : V) :
    (leafAttach T' T w₀).dist (.inl x) (leafAttachEmbed l u) = T'.dist x l.1 + T.dist u w₀ := by
  have hconn := leafAttach_connected (w₀ := w₀) hT' hT
  apply le_antisymm
  · refine (hconn.dist_triangle (v := .inl l.1)).trans ?_
    rw [leafAttach_dist_base hT' hT, ← leafAttachEmbed_root (T' := T') (w₀ := w₀) l,
      leafAttach_dist_same hT' hT, SimpleGraph.dist_comm (G := T)]
  · obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist (.inl x) (leafAttachEmbed l u)
    have h1 := dist_projBase_le_baseSteps hT' p
    have h2 := dist_projCopy_le_copySteps hT l p
    have h3 := baseSteps_add_copySteps_le l p
    rw [projBase_embed] at h1; rw [projCopy_embed] at h2
    dsimp only [projBase, projCopy] at h1 h2
    simp only [↓reduceIte] at h2
    rw [SimpleGraph.dist_comm (G := T)] at h2; omega

/-- Exact distance between vertices in distinct copies `l₁ ≠ l₂` of `T`. -/
theorem leafAttach_dist_diff (hT' : T'.Connected) (hT : T.Connected) {l₁ l₂ : T'.leafSet}
    (hl : l₁ ≠ l₂) (u v : V) :
    (leafAttach T' T w₀).dist (leafAttachEmbed l₁ u) (leafAttachEmbed l₂ v) =
      T.dist u w₀ + T'.dist l₁.1 l₂.1 + T.dist v w₀ := by
  have hconn := leafAttach_connected (w₀ := w₀) hT' hT
  apply le_antisymm
  · have ha : (leafAttach T' T w₀).dist (leafAttachEmbed l₁ u) (.inl l₁.1) = T.dist u w₀ := by
      rw [← leafAttachEmbed_root (T' := T') (w₀ := w₀) l₁, leafAttach_dist_same hT' hT]
    refine (hconn.dist_triangle (v := .inl l₁.1)).trans ?_
    rw [ha, leafAttach_dist_base_copy hT' hT]; omega
  · obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist
      (leafAttachEmbed l₁ u) (leafAttachEmbed l₂ v)
    have h1 := dist_projBase_le_baseSteps hT' p
    have h2 := dist_projCopy_le_copySteps hT l₁ p
    have h3 := dist_projCopy_le_copySteps hT l₂ p
    have h4 := baseSteps_add_two_copySteps_le hl p
    have hl' : l₂ ≠ l₁ := hl.symm
    rw [projBase_embed, projBase_embed] at h1; rw [projCopy_embed, projCopy_embed] at h2 h3
    simp only [↓reduceIte, hl, hl'] at h2 h3
    rw [SimpleGraph.dist_comm (G := T)] at h3; omega

/-- Distance from a leaf `l` (adjacent to `r`) to `x ≠ l` in a connected graph is `1 + dist r x`. -/
theorem dist_leaf_eq_one_add (hT' : T'.Connected) {l r x : V'}
    (hl : T'.IsLeaf l) (hr : T'.Adj r l) (hx : x ≠ l) :
    T'.dist l x = 1 + T'.dist r x := by
  apply le_antisymm
  · exact (hT'.dist_triangle (v := r)).trans (by rw [dist_eq_one_iff_adj.mpr hr.symm])
  · obtain ⟨p, hp⟩ := hT'.exists_walk_length_eq_dist l x
    cases p with
    | nil => exact absurd rfl hx
    | @cons _ v _ hadj q =>
      obtain rfl := hl.eq_of_adj hadj hr.symm
      have hq := T'.dist_le q
      simp only [Walk.length_cons] at hp; omega

end LeafAttachTreeAndDist

/-! ### 3. Specializations `T_{S_k}` (`starTree`) and `T_{D_k}` (`doubleStarTree`) -/

section StarAndDoubleStar

variable {V : Type*}

/-- Leaf-attachment of `T` at the `k`-star `S_k`, `T_{S_k}`. -/
abbrev starTree (k : ℕ) (T : SimpleGraph V) (w₀ : V) :
    SimpleGraph (LeafAttachVert (starGraph (none : Option (Fin k))) w₀) :=
  leafAttach (starGraph (none : Option (Fin k))) T w₀

/-- Leaf-attachment of `T` at the `k`-double star `D_k`, `T_{D_k}`. -/
abbrev doubleStarTree (k : ℕ) (T : SimpleGraph V) (w₀ : V) :
    SimpleGraph (LeafAttachVert (doubleStar k k) w₀) :=
  leafAttach (doubleStar k k) T w₀

theorem starGraph_isLeaf_some (k : ℕ) (s : Fin k) :
    (starGraph (none : Option (Fin k))).IsLeaf (some s) := by
  refine ⟨none, starGraph_adj.mpr ⟨by simp, Or.inr rfl⟩, fun w hw ↦ ?_⟩
  rcases (starGraph_adj.mp hw).2 with h | h <;> simp_all

theorem starGraph_not_isLeaf_none {k : ℕ} (hk : 2 ≤ k) :
    ¬ (starGraph (none : Option (Fin k))).IsLeaf none := by
  rw [isLeaf_iff_degree_eq_one, degree_starGraph_center, Fintype.card_option, Fintype.card_fin]
  omega

theorem leafSet_starGraph {k : ℕ} (hk : 2 ≤ k) :
    (starGraph (none : Option (Fin k))).leafSet = ({none} : Set _)ᶜ := by
  ext (x | s)
  · exact iff_of_false (starGraph_not_isLeaf_none hk) (by simp)
  · exact iff_of_true (starGraph_isLeaf_some k s) (by simp)

theorem ncard_leafSet_starGraph {k : ℕ} (hk : 2 ≤ k) :
    (starGraph (none : Option (Fin k))).leafSet.ncard = k := by
  rw [leafSet_starGraph hk, Set.ncard_compl, Set.ncard_singleton, Nat.card_eq_fintype_card,
    Fintype.card_option, Fintype.card_fin]; omega

theorem starGraph_dist_some_ne {k : ℕ} {s₁ s₂ : Fin k} (hne : s₁ ≠ s₂) :
    (starGraph (none : Option (Fin k))).dist (some s₁) (some s₂) = 2 := by
  have hconn := connected_starGraph (none : Option (Fin k))
  apply le_antisymm
  · refine (hconn.dist_triangle (v := none)).trans ?_
    rw [dist_eq_one_iff_adj.mpr (starGraph_adj.mpr ⟨by simp, Or.inr rfl⟩),
      dist_eq_one_iff_adj.mpr (starGraph_adj.mpr ⟨by simp, Or.inl rfl⟩)]
  · have hnadj : ¬ (starGraph (none : Option (Fin k))).Adj (some s₁) (some s₂) := by
      simp [starGraph_adj]
    have := hconn.one_lt_dist_of_ne_of_not_adj (by simp [hne]) hnadj; omega

theorem doubleStar_dist_inl_inr (k : ℕ) (s₁ s₂ : Fin k) :
    (doubleStar k k).dist (.inl (some s₁)) (.inr (some s₂)) = 3 := by
  have hconn := (isTree_doubleStar k k).connected
  apply le_antisymm
  · exact (doubleStar k k).dist_le (Walk.cons (by simp : (doubleStar k k).Adj (.inl (some s₁))
      (.inl none)) (Walk.cons (by simp : (doubleStar k k).Adj (.inl none) (.inr none))
        (Walk.cons (by simp : (doubleStar k k).Adj (.inr none) (.inr (some s₂))) .nil)))
  · obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist (.inl (some s₁)) (.inr (some s₂))
    cases p with
    | cons h1 q =>
      have hv : ∀ {v}, (doubleStar k k).Adj (.inl (some s₁)) v → v = .inl none := by
        rintro ((_ | a) | (_ | b)) h <;> simp at h; rfl
      obtain rfl := hv h1
      cases q with
      | cons h2 r => cases r with | nil => simp at h2 | cons _ _ =>
        simp only [Walk.length_cons] at hp; omega

theorem starTree_isTree {k : ℕ} {T : SimpleGraph V} (hT : T.IsTree) (w₀ : V) :
    (starTree k T w₀).IsTree := leafAttach_isTree (isTree_starGraph _) hT

theorem doubleStarTree_isTree {k : ℕ} {T : SimpleGraph V} (hT : T.IsTree) (w₀ : V) :
    (doubleStarTree k T w₀).IsTree := leafAttach_isTree (isTree_doubleStar k k) hT

/-- Observation 3.1 `(a)` for `T_{S_k}`: `|T_{S_k}| = k * |V| + 1`. -/
theorem card_starTree [Fintype V] {k : ℕ} (hk : 2 ≤ k) (w₀ : V) :
    Fintype.card (LeafAttachVert (starGraph (none : Option (Fin k))) w₀) =
      k * Fintype.card V + 1 := by
  rw [card_leafAttachVert, Fintype.card_option, Fintype.card_fin, ncard_leafSet_starGraph hk]
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero ((Fintype.card_pos_iff (α := V)).mpr ⟨w₀⟩).ne'
  rw [hm]; simp; ring

/-- Observation 3.1 `(a)` for `T_{D_k}`: `|T_{D_k}| = 2 * (k * |V| + 1)`. -/
theorem card_doubleStarTree [Fintype V] {k : ℕ} (hk : 1 ≤ k) (w₀ : V) :
    Fintype.card (LeafAttachVert (doubleStar k k) w₀) = 2 * (k * Fintype.card V + 1) := by
  rw [card_leafAttachVert, Fintype.card_sum, Fintype.card_option, Fintype.card_fin,
    ncard_leafSet_doubleStar hk hk]
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero ((Fintype.card_pos_iff (α := V)).mpr ⟨w₀⟩).ne'
  rw [hm]; simp; ring

end StarAndDoubleStar

end Papers.arxiv_2303_06432

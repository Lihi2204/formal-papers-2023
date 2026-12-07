module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frédérique Bassino, Cyril Nicaud, Pascal
   Weil, "Random Generation of Subgroups of the Modular Group with a Fixed Isomorphism Type",
   arXiv:2310.18923, https://arxiv.org/abs/2310.18923v2, DOI: https://doi.org/10.37236/12559.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_18923.Basic

import Mathlib.Data.Fintype.Pi

/-!
# Weakly Labeled and Labeled `PSL(2, ℤ)`-Graphs

Weakly labeled and properly labeled `PSL(2, ℤ)`-cyclically reduced and `PSL(2, ℤ)`-reduced graphs,
normalization (`norm`), label shift maps (`shift1`, `shift2`), the small graphs
$\Delta_1, \Delta_2, \Delta_3, \Delta_4$, silhouette graphs, and counting functions $s(\tau)$ and
$L(\tau)$.

## Main declarations

- `WeakLabeledGraph`, `WeakLabeledGraph.combType`, `WeakLabeledGraph.IsProperlyLabeled`,
  `WeakLabeledGraph.relabel`, `WeakLabeledGraph.norm`.
- `shift1`, `shift2`, `image_shift1_Icc`, `image_shift2_Icc`.
- `LabeledCRGraph`, `LabeledReducedGraph`.
- `delta1`, `delta2`, `delta3`, `delta4`, `IsSilhouette`.
- `sCount`, `LCount`.
-/

namespace Papers.arxiv_2310_18923

public section

/-- Undirected adjacency relation on `ℕ` for a pair of partial edge maps. -/
def NatAdj (aEdge bEdge : ℕ → Option ℕ) (u v : ℕ) : Prop :=
  aEdge u = some v ∨ bEdge u = some v ∨ bEdge v = some u

theorem natAdj_iff (aEdge bEdge : ℕ → Option ℕ) (u v : ℕ) :
    NatAdj aEdge bEdge u v ↔ aEdge u = some v ∨ bEdge u = some v ∨ bEdge v = some u := Iff.rfl

/-- A weakly labeled `PSL(2, ℤ)`-cyclically reduced graph, whose vertex labels form a finite
nonempty subset of positive integers. -/
structure WeakLabeledGraph where
  /-- Finite set of positive vertex labels. -/
  verts : Finset ℕ
  /-- All vertex labels are at least $1$. -/
  verts_pos : ∀ v ∈ verts, 1 ≤ v
  /-- The vertex set is nonempty. -/
  verts_nonempty : verts.Nonempty
  /-- Partial involution of $a$-edges (supported on `verts`). -/
  aEdge : ℕ → Option ℕ
  /-- Partial injective map of directed $b$-edges (supported on `verts`). -/
  bEdge : ℕ → Option ℕ
  /-- Endpoints of $a$-edges lie in `verts`. -/
  aEdge_mem : ∀ {u v}, aEdge u = some v → u ∈ verts ∧ v ∈ verts
  /-- $a$-edges are symmetric. -/
  aEdge_symm : ∀ {u v}, aEdge u = some v → aEdge v = some u
  /-- Endpoints of $b$-edges lie in `verts`. -/
  bEdge_mem : ∀ {u v}, bEdge u = some v → u ∈ verts ∧ v ∈ verts
  /-- $b$-edges are injective. -/
  bEdge_inj : ∀ {u₁ u₂ v}, bEdge u₁ = some v → bEdge u₂ = some v → u₁ = u₂
  /-- Two consecutive $b$-edges close to a $b$-triangle. -/
  bEdge_tri : ∀ {u v w}, bEdge u = some v → bEdge v = some w → bEdge w = some u
  /-- The graph is connected on `verts`. -/
  connected : ∀ u ∈ verts, ∀ v ∈ verts, Relation.ReflTransGen (NatAdj aEdge bEdge) u v
  /-- Every vertex is incident to an $a$-edge. -/
  hasA : ∀ v ∈ verts, (aEdge v).isSome
  /-- Every vertex is incident to a $b$-edge. -/
  hasB : ∀ v ∈ verts, (bEdge v).isSome ∨ ∃ u ∈ verts, bEdge u = some v

namespace WeakLabeledGraph

theorem aEdge_eq_none_of_not_mem (Γ : WeakLabeledGraph) {u : ℕ} (hu : u ∉ Γ.verts) :
    Γ.aEdge u = none := by
  cases h : Γ.aEdge u with
  | none => rfl
  | some v => exact absurd (Γ.aEdge_mem h).1 hu

theorem bEdge_eq_none_of_not_mem (Γ : WeakLabeledGraph) {u : ℕ} (hu : u ∉ Γ.verts) :
    Γ.bEdge u = none := by
  cases h : Γ.bEdge u with
  | none => rfl
  | some v => exact absurd (Γ.bEdge_mem h).1 hu

@[ext]
theorem ext {Γ₁ Γ₂ : WeakLabeledGraph} (hv : Γ₁.verts = Γ₂.verts)
    (ha : Γ₁.aEdge = Γ₂.aEdge) (hb : Γ₁.bEdge = Γ₂.bEdge) : Γ₁ = Γ₂ := by
  cases Γ₁; cases Γ₂; cases hv; cases ha; cases hb; rfl

/-- Equality of two `WeakLabeledGraph`s checked on `verts` and on edges at `v ∈ verts`. -/
theorem ext_on_verts {Γ₁ Γ₂ : WeakLabeledGraph} (hv : Γ₁.verts = Γ₂.verts)
    (ha : ∀ v ∈ Γ₁.verts, Γ₁.aEdge v = Γ₂.aEdge v)
    (hb : ∀ v ∈ Γ₁.verts, Γ₁.bEdge v = Γ₂.bEdge v) : Γ₁ = Γ₂ := by
  apply ext hv
  · funext u
    by_cases hu : u ∈ Γ₁.verts
    · exact ha u hu
    · rw [Γ₁.aEdge_eq_none_of_not_mem hu, Γ₂.aEdge_eq_none_of_not_mem (hv ▸ hu)]
  · funext u
    by_cases hu : u ∈ Γ₁.verts
    · exact hb u hu
    · rw [Γ₁.bEdge_eq_none_of_not_mem hu, Γ₂.bEdge_eq_none_of_not_mem (hv ▸ hu)]

instance instDecidableEq : DecidableEq WeakLabeledGraph := fun Γ₁ Γ₂ ↦
  if hv : Γ₁.verts = Γ₂.verts then
    if ha : ∀ v ∈ Γ₁.verts, Γ₁.aEdge v = Γ₂.aEdge v then
      if hb : ∀ v ∈ Γ₁.verts, Γ₁.bEdge v = Γ₂.bEdge v then
        isTrue (ext_on_verts hv ha hb)
      else
        isFalse (fun h ↦ hb (by subst h; intro _ _; rfl))
    else
      isFalse (fun h ↦ ha (by subst h; intro _ _; rfl))
  else
    isFalse (fun h ↦ hv (congr_arg WeakLabeledGraph.verts h))

/-- Underlying `PSLGraph` on the subtype `Γ.verts`. -/
def toPSLGraph (Γ : WeakLabeledGraph) : PSLGraph Γ.verts where
  aEdge v := match h : Γ.aEdge v.1 with
    | none => none
    | some w => some ⟨w, (Γ.aEdge_mem h).2⟩
  bEdge v := match h : Γ.bEdge v.1 with
    | none => none
    | some w => some ⟨w, (Γ.bEdge_mem h).2⟩
  aEdge_symm := by
    intro u v h
    split at h
    · simp at h
    · rename_i w hw
      have hvw : v.1 = w := congr_arg Subtype.val (Option.some.inj h).symm
      have hsym : Γ.aEdge v.1 = some u.1 := Γ.aEdge_symm (hvw ▸ hw)
      split
      · rename_i hnone; rw [hsym] at hnone; simp at hnone
      · rename_i z hz
        rw [hsym] at hz
        congr 1; exact Subtype.ext (Option.some.inj hz.symm)
  bEdge_inj := by
    intro u₁ u₂ v h₁ h₂
    split at h₁
    · simp at h₁
    · rename_i w₁ hw₁
      split at h₂
      · simp at h₂
      · rename_i w₂ hw₂
        have hv₁ : w₁ = v.1 := congr_arg Subtype.val (Option.some.inj h₁)
        have hv₂ : w₂ = v.1 := congr_arg Subtype.val (Option.some.inj h₂)
        exact Subtype.ext (Γ.bEdge_inj (hv₁ ▸ hw₁) (hv₂ ▸ hw₂))
  bEdge_tri := by
    intro u v w h₁ h₂
    split at h₁
    · simp at h₁
    · rename_i x hx
      split at h₂
      · simp at h₂
      · rename_i y hy
        have hvx : v.1 = x := congr_arg Subtype.val (Option.some.inj h₁).symm
        have hwy : w.1 = y := congr_arg Subtype.val (Option.some.inj h₂).symm
        have htri : Γ.bEdge w.1 = some u.1 := Γ.bEdge_tri (hvx ▸ hx) (hwy ▸ hy)
        split
        · rename_i hnone; rw [htri] at hnone; simp at hnone
        · rename_i z hz
          rw [htri] at hz
          congr 1; exact Subtype.ext (Option.some.inj hz.symm)

theorem toPSLGraph_isCyclicallyReduced (Γ : WeakLabeledGraph) :
    Γ.toPSLGraph.IsCyclicallyReduced := by
  rw [PSLGraph.isCyclicallyReduced_iff, PSLGraph.isConnected_iff]
  refine ⟨⟨⟨⟨Γ.verts_nonempty.choose, Γ.verts_nonempty.choose_spec⟩⟩, ?_⟩, ?_⟩
  · intro u v
    have hmem : ∀ {x y : ℕ}, NatAdj Γ.aEdge Γ.bEdge x y → x ∈ Γ.verts ∧ y ∈ Γ.verts := by
      intro x y hadj
      rcases hadj with h | h | h
      · exact Γ.aEdge_mem h
      · exact Γ.bEdge_mem h
      · exact (Γ.bEdge_mem h).symm
    have hadj_lift : ∀ {x y : ℕ} (hx : x ∈ Γ.verts) (hy : y ∈ Γ.verts),
        NatAdj Γ.aEdge Γ.bEdge x y → Γ.toPSLGraph.Adj ⟨x, hx⟩ ⟨y, hy⟩ := by
      intro x y hx hy hadj
      rw [PSLGraph.adj_def]
      rcases hadj with h | h | h
      · left
        change (match h' : Γ.aEdge x with
          | none => none
          | some w => some (⟨w, (Γ.aEdge_mem h').2⟩ : Γ.verts)) = some ⟨y, hy⟩
        split
        · rename_i hn; rw [h] at hn; simp at hn
        · rename_i w hw; rw [h] at hw; congr 1; exact Subtype.ext (Option.some.inj hw.symm)
      · right; left
        change (match h' : Γ.bEdge x with
          | none => none
          | some w => some (⟨w, (Γ.bEdge_mem h').2⟩ : Γ.verts)) = some ⟨y, hy⟩
        split
        · rename_i hn; rw [h] at hn; simp at hn
        · rename_i w hw; rw [h] at hw; congr 1; exact Subtype.ext (Option.some.inj hw.symm)
      · right; right
        change (match h' : Γ.bEdge y with
          | none => none
          | some w => some (⟨w, (Γ.bEdge_mem h').2⟩ : Γ.verts)) = some ⟨x, hx⟩
        split
        · rename_i hn; rw [h] at hn; simp at hn
        · rename_i w hw; rw [h] at hw; congr 1; exact Subtype.ext (Option.some.inj hw.symm)
    rcases u with ⟨u, hu⟩
    rcases v with ⟨v, hv⟩
    have hpath := Γ.connected u hu v hv
    induction hpath with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c _ hbc ih =>
      have hb : b ∈ Γ.verts := (hmem hbc).1
      exact Relation.ReflTransGen.tail (ih hb) (hadj_lift hb hv hbc)
  · intro ⟨v, hv⟩
    rw [PSLGraph.hasA_iff, PSLGraph.hasB_iff]
    constructor
    · have ha := Γ.hasA v hv
      cases h : Γ.aEdge v with
      | none => rw [h] at ha; simp at ha
      | some w =>
        change (match h' : Γ.aEdge v with
          | none => none
          | some z => some (⟨z, (Γ.aEdge_mem h').2⟩ : Γ.verts)).isSome
        split
        · rename_i hn; rw [h] at hn; simp at hn
        · rfl
    · rcases Γ.hasB v hv with hb | ⟨u, hu, hbu⟩
      · cases h : Γ.bEdge v with
        | none => rw [h] at hb; simp at hb
        | some w =>
          left
          change (match h' : Γ.bEdge v with
            | none => none
            | some z => some (⟨z, (Γ.bEdge_mem h').2⟩ : Γ.verts)).isSome
          split
          · rename_i hn; rw [h] at hn; simp at hn
          · rfl
      · right
        refine ⟨⟨u, hu⟩, ?_⟩
        change (match h' : Γ.bEdge u with
          | none => none
          | some z => some (⟨z, (Γ.bEdge_mem h').2⟩ : Γ.verts)) = some ⟨v, hv⟩
        split
        · rename_i hn; rw [hbu] at hn; simp at hn
        · rename_i w hw; rw [hbu] at hw; congr 1; exact Subtype.ext (Option.some.inj hw.symm)

theorem toPSLGraph_aEdge (Γ : WeakLabeledGraph) (v : Γ.verts) :
    (Γ.toPSLGraph.aEdge v).map Subtype.val = Γ.aEdge v.1 := by
  dsimp only [toPSLGraph]
  split <;> simp_all

theorem toPSLGraph_bEdge (Γ : WeakLabeledGraph) (v : Γ.verts) :
    (Γ.toPSLGraph.bEdge v).map Subtype.val = Γ.bEdge v.1 := by
  dsimp only [toPSLGraph]
  split <;> simp_all

private def isIsoBTail (bEdge : ℕ → Option ℕ) (v : ℕ) : Bool :=
  match bEdge v with
  | some w => decide (w ≠ v ∧ bEdge w = none)
  | none => false

/-- Computable combinatorial type $(n, k_2, k_3, \ell_2, \ell_3)$ of a `WeakLabeledGraph`. -/
def combType (Γ : WeakLabeledGraph) : CombType where
  n := Γ.verts.card
  k₂ := (Γ.verts.filter fun v ↦ (Γ.aEdge v).isSome ∧ Γ.aEdge v ≠ some v).card / 2
  k₃ := (Γ.verts.filter fun v ↦ isIsoBTail Γ.bEdge v = true).card
  l₂ := (Γ.verts.filter fun v ↦ Γ.aEdge v = some v).card
  l₃ := (Γ.verts.filter fun v ↦ Γ.bEdge v = some v).card

theorem combType_n (Γ : WeakLabeledGraph) : Γ.combType.n = Γ.verts.card := by rfl

theorem combType_k₂ (Γ : WeakLabeledGraph) :
    Γ.combType.k₂ =
      (Γ.verts.filter fun v ↦ (Γ.aEdge v).isSome ∧ Γ.aEdge v ≠ some v).card / 2 := by rfl

theorem combType_k₃ (Γ : WeakLabeledGraph) [DecidablePred fun v ↦
    ∃ w, w ≠ v ∧ Γ.bEdge v = some w ∧ Γ.bEdge w = none] :
    Γ.combType.k₃ =
      (Γ.verts.filter fun v ↦ ∃ w, w ≠ v ∧ Γ.bEdge v = some w ∧ Γ.bEdge w = none).card := by
  dsimp only [combType]
  apply congrArg Finset.card
  refine Finset.filter_congr fun v _ ↦ ?_
  simp only [isIsoBTail]
  constructor
  · intro h
    cases hb : Γ.bEdge v with
    | none => simp [hb] at h
    | some w =>
      simp only [hb, decide_eq_true_eq] at h
      exact ⟨w, h.1, rfl, h.2⟩
  · rintro ⟨w, hne, hbv, hbw⟩
    simp [hbv, hne, hbw]

theorem combType_l₂ (Γ : WeakLabeledGraph) :
    Γ.combType.l₂ = (Γ.verts.filter fun v ↦ Γ.aEdge v = some v).card := by rfl

theorem combType_l₃ (Γ : WeakLabeledGraph) :
    Γ.combType.l₃ = (Γ.verts.filter fun v ↦ Γ.bEdge v = some v).card := by rfl

theorem two_mul_k₂_add_l₂ (Γ : WeakLabeledGraph) :
    2 * Γ.combType.k₂ + Γ.combType.l₂ = Γ.verts.card := by
  let S := Γ.verts.filter fun v ↦ (Γ.aEdge v).isSome ∧ Γ.aEdge v ≠ some v
  let L := Γ.verts.filter fun v ↦ Γ.aEdge v = some v
  have hS_even : Even S.card := by
    have hinv : ∀ v ∈ S, ∃ w ∈ S, w ≠ v ∧ Γ.aEdge v = some w ∧ Γ.aEdge w = some v := by
      intro v hv
      simp only [S, Finset.mem_filter] at hv
      cases ha : Γ.aEdge v with
      | none => rw [ha] at hv; simp at hv
      | some w =>
        have hne : w ≠ v := fun h ↦ hv.2.2 (by rw [ha, h])
        have hsym := Γ.aEdge_symm ha
        have hwv : w ∈ Γ.verts := (Γ.aEdge_mem ha).2
        refine ⟨w, ?_, hne, rfl, hsym⟩
        simp only [S, Finset.mem_filter, hwv, true_and, hsym, Option.isSome_some, ne_eq,
          Option.some.injEq]
        exact hne.symm
    let ltP : ℕ → Bool := fun v ↦ match Γ.aEdge v with | some w => decide (v < w) | none => false
    let gtP : ℕ → Bool := fun v ↦ match Γ.aEdge v with | some w => decide (w < v) | none => false
    have hlt : (S.filter fun v ↦ ltP v = true).card = (S.filter fun v ↦ gtP v = true).card := by
      refine Finset.card_bij (fun v _ ↦ (Γ.aEdge v).getD 0) ?_ ?_ ?_
      · intro v hv
        simp only [Finset.mem_filter] at hv ⊢
        rcases hinv v hv.1 with ⟨w, hwS, _, hav, haw⟩
        have hlt_vw : v < w := by simpa [ltP, hav] using hv.2
        refine ⟨by simpa [hav] using hwS, ?_⟩
        simp [gtP, hav, haw, hlt_vw]
      · intro u hu v hv hEq
        simp only [Finset.mem_filter] at hu hv
        rcases hinv u hu.1 with ⟨wu, _, _, hau, hwu⟩
        rcases hinv v hv.1 with ⟨wv, _, _, hav, hwv⟩
        rw [hau, hav] at hEq
        dsimp at hEq
        subst hEq
        rw [hwu] at hwv
        exact Option.some.inj hwv
      · intro w hw
        simp only [Finset.mem_filter] at hw
        rcases hinv w hw.1 with ⟨v, hvS, _, haw, hav⟩
        have hlt_vw : v < w := by simpa [gtP, haw] using hw.2
        refine ⟨v, ?_, by simp [hav]⟩
        simp only [Finset.mem_filter, hvS, true_and]
        simp [ltP, hav, hlt_vw]
    have hunion : S = (S.filter fun v ↦ ltP v = true) ∪ (S.filter fun v ↦ gtP v = true) := by
      ext v
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hv
        rcases hinv v hv with ⟨w, _, hne, hav, _⟩
        rcases lt_or_gt_of_ne hne with h | h
        · exact Or.inr ⟨hv, by simp [gtP, hav, h]⟩
        · exact Or.inl ⟨hv, by simp [ltP, hav, h]⟩
      · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
    have hdisj : Disjoint (S.filter fun v ↦ ltP v = true) (S.filter fun v ↦ gtP v = true) := by
      rw [Finset.disjoint_left]
      intro v h1 h2
      simp only [Finset.mem_filter] at h1 h2
      cases ha : Γ.aEdge v with
      | none => simp [ltP, ha] at h1
      | some w =>
        have hlt1 : v < w := by simpa [ltP, ha] using h1.2
        have hlt2 : w < v := by simpa [gtP, ha] using h2.2
        exact Nat.lt_asymm hlt1 hlt2
    rw [hunion, Finset.card_union_of_disjoint hdisj, hlt]
    exact ⟨_, rfl⟩
  rcases hS_even with ⟨m, hm⟩
  have hdisj : Disjoint S L := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    simp only [S, L, Finset.mem_filter] at h1 h2
    exact h1.2.2 h2.2
  have hunion : S ∪ L = Γ.verts := by
    ext v
    simp only [S, L, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
    · intro hv
      by_cases h : Γ.aEdge v = some v
      · exact Or.inr ⟨hv, h⟩
      · exact Or.inl ⟨hv, Γ.hasA v hv, h⟩
  have hcard : S.card + L.card = Γ.verts.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  change 2 * (S.card / 2) + L.card = Γ.verts.card
  omega

/-- A `WeakLabeledGraph` is properly labeled iff its vertex set is $\{1, \dots, n\}$. -/
def IsProperlyLabeled (Γ : WeakLabeledGraph) : Prop :=
  Γ.verts = Finset.Icc 1 Γ.verts.card

theorem isProperlyLabeled_iff (Γ : WeakLabeledGraph) :
    Γ.IsProperlyLabeled ↔ Γ.verts = Finset.Icc 1 Γ.verts.card := Iff.rfl

/-- Relabel the vertices of a `WeakLabeledGraph` by an injective map `f` into positive integers. -/
noncomputable def relabel (Γ : WeakLabeledGraph) (f : ℕ → ℕ)
    (hf_pos : ∀ v ∈ Γ.verts, 1 ≤ f v) (hf_inj : Set.InjOn f Γ.verts) : WeakLabeledGraph := by
  classical
  let inv : ℕ → Option ℕ := fun y ↦
    if h : ∃ v ∈ Γ.verts, f v = y then some h.choose else none
  have hinv_f : ∀ v ∈ Γ.verts, inv (f v) = some v := by
    intro v hv
    dsimp [inv]
    have hex : ∃ w ∈ Γ.verts, f w = f v := ⟨v, hv, rfl⟩
    simp only [hex, ↓reduceDIte]
    congr 1
    exact hf_inj hex.choose_spec.1 hv hex.choose_spec.2
  have hinv_some : ∀ {y v}, inv y = some v → v ∈ Γ.verts ∧ f v = y := by
    intro y v h
    dsimp [inv] at h
    split_ifs at h with hex
    · have hv : hex.choose = v := Option.some.inj h
      rw [← hv]
      exact hex.choose_spec
  exact
    { verts := Γ.verts.image f
      verts_pos := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
        exact hf_pos v hv
      verts_nonempty := Γ.verts_nonempty.image f
      aEdge := fun y ↦ (inv y).bind (fun v ↦ (Γ.aEdge v).map f)
      bEdge := fun y ↦ (inv y).bind (fun v ↦ (Γ.bEdge v).map f)
      aEdge_mem := by
        intro u v h
        cases hi : inv u with
        | none => rw [hi] at h; simp at h
        | some x =>
          rw [hi, Option.bind_some] at h
          rcases hinv_some hi with ⟨hx, rfl⟩
          cases ha : Γ.aEdge x with
          | none => rw [ha] at h; simp at h
          | some z =>
            rw [ha, Option.map_some, Option.some.injEq] at h
            subst h
            exact ⟨Finset.mem_image_of_mem f hx, Finset.mem_image_of_mem f (Γ.aEdge_mem ha).2⟩
      aEdge_symm := by
        intro u v h
        cases hi : inv u with
        | none => rw [hi] at h; simp at h
        | some x =>
          rw [hi, Option.bind_some] at h
          rcases hinv_some hi with ⟨hx, rfl⟩
          cases ha : Γ.aEdge x with
          | none => rw [ha] at h; simp at h
          | some z =>
            rw [ha, Option.map_some, Option.some.injEq] at h
            subst h
            rw [hinv_f z (Γ.aEdge_mem ha).2, Option.bind_some, Γ.aEdge_symm ha, Option.map_some]
      bEdge_mem := by
        intro u v h
        cases hi : inv u with
        | none => rw [hi] at h; simp at h
        | some x =>
          rw [hi, Option.bind_some] at h
          rcases hinv_some hi with ⟨hx, rfl⟩
          cases hb : Γ.bEdge x with
          | none => rw [hb] at h; simp at h
          | some z =>
            rw [hb, Option.map_some, Option.some.injEq] at h
            subst h
            exact ⟨Finset.mem_image_of_mem f hx, Finset.mem_image_of_mem f (Γ.bEdge_mem hb).2⟩
      bEdge_inj := by
        intro u₁ u₂ v h₁ h₂
        cases hi₁ : inv u₁ with
        | none => rw [hi₁] at h₁; simp at h₁
        | some x₁ =>
          rw [hi₁, Option.bind_some] at h₁
          rcases hinv_some hi₁ with ⟨hx₁, rfl⟩
          cases hi₂ : inv u₂ with
          | none => rw [hi₂] at h₂; simp at h₂
          | some x₂ =>
            rw [hi₂, Option.bind_some] at h₂
            rcases hinv_some hi₂ with ⟨hx₂, rfl⟩
            cases hb₁ : Γ.bEdge x₁ with
            | none => rw [hb₁] at h₁; simp at h₁
            | some z₁ =>
              rw [hb₁, Option.map_some, Option.some.injEq] at h₁
              cases hb₂ : Γ.bEdge x₂ with
              | none => rw [hb₂] at h₂; simp at h₂
              | some z₂ =>
                rw [hb₂, Option.map_some, Option.some.injEq] at h₂
                have hz : z₁ = z₂ :=
                  hf_inj (Γ.bEdge_mem hb₁).2 (Γ.bEdge_mem hb₂).2 (h₁.trans h₂.symm)
                subst hz
                rw [Γ.bEdge_inj hb₁ hb₂]
      bEdge_tri := by
        intro u v w h₁ h₂
        cases hi₁ : inv u with
        | none => rw [hi₁] at h₁; simp at h₁
        | some x =>
          rw [hi₁, Option.bind_some] at h₁
          rcases hinv_some hi₁ with ⟨hx, rfl⟩
          cases hb₁ : Γ.bEdge x with
          | none => rw [hb₁] at h₁; simp at h₁
          | some y =>
            rw [hb₁, Option.map_some, Option.some.injEq] at h₁
            subst h₁
            rw [hinv_f y (Γ.bEdge_mem hb₁).2, Option.bind_some] at h₂
            cases hb₂ : Γ.bEdge y with
            | none => rw [hb₂] at h₂; simp at h₂
            | some z =>
              rw [hb₂, Option.map_some, Option.some.injEq] at h₂
              subst h₂
              rw [hinv_f z (Γ.bEdge_mem hb₂).2, Option.bind_some, Γ.bEdge_tri hb₁ hb₂,
                Option.map_some]
      connected := by
        intro u hu v hv
        rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
        rcases Finset.mem_image.mp hv with ⟨y, hy, rfl⟩
        have hpath := Γ.connected x hx y hy
        have hstep : ∀ {b c : ℕ}, NatAdj Γ.aEdge Γ.bEdge b c →
            NatAdj (fun y ↦ (inv y).bind (fun v ↦ (Γ.aEdge v).map f))
              (fun y ↦ (inv y).bind (fun v ↦ (Γ.bEdge v).map f)) (f b) (f c) := by
          intro b c hbc
          rcases hbc with h | h | h
          · left; dsimp only; rw [hinv_f b (Γ.aEdge_mem h).1, Option.bind_some, h, Option.map_some]
          · right; left
            dsimp only; rw [hinv_f b (Γ.bEdge_mem h).1, Option.bind_some, h, Option.map_some]
          · right; right
            dsimp only; rw [hinv_f c (Γ.bEdge_mem h).1, Option.bind_some, h, Option.map_some]
        clear hu hv hy
        induction hpath with
        | refl => exact Relation.ReflTransGen.refl
        | @tail b c _ hbc ih => exact Relation.ReflTransGen.tail ih (hstep hbc)
      hasA := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
        rw [hinv_f x hx, Option.bind_some]
        cases ha : Γ.aEdge x with
        | none => have := Γ.hasA x hx; rw [ha] at this; simp at this
        | some z => simp
      hasB := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
        rcases Γ.hasB x hx with hb | ⟨z, hz, hbz⟩
        · left
          rw [hinv_f x hx, Option.bind_some]
          cases h : Γ.bEdge x with
          | none => rw [h] at hb; simp at hb
          | some w => simp
        · right
          refine ⟨f z, Finset.mem_image_of_mem f hz, ?_⟩
          rw [hinv_f z hz, Option.bind_some, hbz, Option.map_some] }

@[simp]
theorem relabel_verts (Γ : WeakLabeledGraph) (f : ℕ → ℕ)
    (hf_pos : ∀ v ∈ Γ.verts, 1 ≤ f v) (hf_inj : Set.InjOn f Γ.verts) :
    (Γ.relabel f hf_pos hf_inj).verts = Γ.verts.image f := by rfl

@[simp]
theorem relabel_aEdge (Γ : WeakLabeledGraph) (f : ℕ → ℕ)
    (hf_pos : ∀ v ∈ Γ.verts, 1 ≤ f v) (hf_inj : Set.InjOn f Γ.verts)
    {v : ℕ} (hv : v ∈ Γ.verts) :
    (Γ.relabel f hf_pos hf_inj).aEdge (f v) = (Γ.aEdge v).map f := by
  classical
  dsimp [relabel]
  have hex : ∃ w ∈ Γ.verts, f w = f v := ⟨v, hv, rfl⟩
  simp only [hex, ↓reduceDIte, Option.bind_some]
  have hEq : hex.choose = v := hf_inj hex.choose_spec.1 hv hex.choose_spec.2
  rw [hEq]

@[simp]
theorem relabel_bEdge (Γ : WeakLabeledGraph) (f : ℕ → ℕ)
    (hf_pos : ∀ v ∈ Γ.verts, 1 ≤ f v) (hf_inj : Set.InjOn f Γ.verts)
    {v : ℕ} (hv : v ∈ Γ.verts) :
    (Γ.relabel f hf_pos hf_inj).bEdge (f v) = (Γ.bEdge v).map f := by
  classical
  dsimp [relabel]
  have hex : ∃ w ∈ Γ.verts, f w = f v := ⟨v, hv, rfl⟩
  simp only [hex, ↓reduceDIte, Option.bind_some]
  have hEq : hex.choose = v := hf_inj hex.choose_spec.1 hv hex.choose_spec.2
  rw [hEq]

theorem relabel_combType (Γ : WeakLabeledGraph) (f : ℕ → ℕ)
    (hf_pos : ∀ v ∈ Γ.verts, 1 ≤ f v) (hf_inj : Set.InjOn f Γ.verts) :
    (Γ.relabel f hf_pos hf_inj).combType = Γ.combType := by
  have hcard : ∀ (p q : ℕ → Prop) [DecidablePred p] [DecidablePred q],
      (∀ v ∈ Γ.verts, p (f v) ↔ q v) →
      ((Γ.verts.image f).filter p).card = (Γ.verts.filter q).card := by
    intro p q _ _ hpq
    refine Finset.card_bij (fun y hy ↦ (Finset.mem_image.mp (Finset.mem_filter.mp hy).1).choose)
      ?_ ?_ ?_
    · intro y hy
      have hy' := Finset.mem_filter.mp hy
      have hex := Finset.mem_image.mp hy'.1
      rw [Finset.mem_filter]
      refine ⟨hex.choose_spec.1, (hpq _ hex.choose_spec.1).mp ?_⟩
      rw [hex.choose_spec.2]
      exact hy'.2
    · intro y₁ hy₁ y₂ hy₂ hEq
      have hex₁ := Finset.mem_image.mp (Finset.mem_filter.mp hy₁).1
      have hex₂ := Finset.mem_image.mp (Finset.mem_filter.mp hy₂).1
      rw [← hex₁.choose_spec.2, ← hex₂.choose_spec.2, hEq]
    · intro v hv
      have hv' := Finset.mem_filter.mp hv
      refine ⟨f v, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f hv'.1, (hpq v hv'.1).mpr hv'.2⟩,
        ?_⟩
      have hex := Finset.mem_image.mp (Finset.mem_image_of_mem f hv'.1)
      exact hf_inj hex.choose_spec.1 hv'.1 hex.choose_spec.2
  ext
  · exact Finset.card_image_of_injOn hf_inj
  · dsimp [combType]
    congr 1
    refine hcard _ _ (fun v hv ↦ ?_)
    rw [relabel_aEdge Γ f hf_pos hf_inj hv]
    cases ha : Γ.aEdge v with
    | none => simp
    | some w =>
      have hw : w ∈ Γ.verts := (Γ.aEdge_mem ha).2
      simp [hf_inj.eq_iff hw hv]
  · dsimp [combType]
    refine hcard _ _ (fun v hv ↦ ?_)
    simp only [isIsoBTail, relabel_bEdge Γ f hf_pos hf_inj hv]
    cases hb : Γ.bEdge v with
    | none => simp
    | some w =>
      have hw : w ∈ Γ.verts := (Γ.bEdge_mem hb).2
      simp only [Option.map_some, decide_eq_true_eq]
      rw [relabel_bEdge Γ f hf_pos hf_inj hw, ne_eq, ne_eq, hf_inj.eq_iff hw hv]
      cases hbw : Γ.bEdge w <;> simp
  · dsimp [combType]
    refine hcard _ _ (fun v hv ↦ ?_)
    rw [relabel_aEdge Γ f hf_pos hf_inj hv]
    cases ha : Γ.aEdge v with
    | none => simp
    | some w =>
      have hw : w ∈ Γ.verts := (Γ.aEdge_mem ha).2
      simp [hf_inj.eq_iff hw hv]
  · dsimp [combType]
    refine hcard _ _ (fun v hv ↦ ?_)
    rw [relabel_bEdge Γ f hf_pos hf_inj hv]
    cases hb : Γ.bEdge v with
    | none => simp
    | some w =>
      have hw : w ∈ Γ.verts := (Γ.bEdge_mem hb).2
      simp [hf_inj.eq_iff hw hv]

/-- The order-preserving map normalizing a finite subset `S ⊆ ℕ` onto `{1, ..., S.card}`. -/
def normMap (S : Finset ℕ) (v : ℕ) : ℕ :=
  (S.filter (· < v)).card + 1

theorem normMap_def (S : Finset ℕ) (v : ℕ) :
    normMap S v = (S.filter (· < v)).card + 1 := by rfl

theorem normMap_pos (S : Finset ℕ) (v : ℕ) : 1 ≤ normMap S v :=
  Nat.succ_pos _

theorem normMap_strictMonoOn (S : Finset ℕ) : StrictMonoOn (normMap S) S := by
  intro a ha b hb hab
  unfold normMap
  have hsub : S.filter (· < a) ⊂ S.filter (· < b) := by
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨a, Finset.mem_filter.mpr ⟨ha, hab⟩, by simp⟩
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, lt_trans hx.2 hab⟩
  exact Nat.succ_lt_succ (Finset.card_lt_card hsub)

theorem normMap_injOn (S : Finset ℕ) : Set.InjOn (normMap S) S :=
  (normMap_strictMonoOn S).injOn

theorem image_normMap (S : Finset ℕ) : S.image (normMap S) = Finset.Icc 1 S.card := by
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
    rw [Finset.mem_Icc]
    refine ⟨normMap_pos S v, ?_⟩
    unfold normMap
    have hlt : (S.filter (· < v)).card < S.card := by
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
      exact ⟨v, hv, by simp⟩
    omega
  · rw [Finset.card_image_of_injOn (normMap_injOn S), Nat.card_Icc]
    omega

/-- Normalization $\mathrm{norm}(\Gamma)$ of a weakly labeled graph onto $\{1, \dots, |\Gamma|\}$
via the unique order-preserving bijection. -/
noncomputable def norm (Γ : WeakLabeledGraph) : WeakLabeledGraph :=
  Γ.relabel (normMap Γ.verts) (fun v _ ↦ normMap_pos Γ.verts v) (normMap_injOn Γ.verts)

theorem norm_def (Γ : WeakLabeledGraph) :
    Γ.norm = Γ.relabel (normMap Γ.verts) (fun v _ ↦ normMap_pos Γ.verts v)
      (normMap_injOn Γ.verts) := by rfl

@[simp]
theorem norm_verts (Γ : WeakLabeledGraph) : Γ.norm.verts = Finset.Icc 1 Γ.verts.card :=
  image_normMap Γ.verts

theorem norm_aEdge (Γ : WeakLabeledGraph) {v : ℕ} (hv : v ∈ Γ.verts) :
    Γ.norm.aEdge (normMap Γ.verts v) = (Γ.aEdge v).map (normMap Γ.verts) :=
  relabel_aEdge Γ (normMap Γ.verts) (fun w _ ↦ normMap_pos Γ.verts w) (normMap_injOn Γ.verts) hv

theorem norm_bEdge (Γ : WeakLabeledGraph) {v : ℕ} (hv : v ∈ Γ.verts) :
    Γ.norm.bEdge (normMap Γ.verts v) = (Γ.bEdge v).map (normMap Γ.verts) :=
  relabel_bEdge Γ (normMap Γ.verts) (fun w _ ↦ normMap_pos Γ.verts w) (normMap_injOn Γ.verts) hv

theorem normMap_image_of_strictMonoOn {S : Finset ℕ} {f : ℕ → ℕ}
    (hf : StrictMonoOn f S) {v : ℕ} (hv : v ∈ S) :
    normMap (S.image f) (f v) = normMap S v := by
  simp only [normMap_def]
  congr 1
  refine Finset.card_bij (fun y hy ↦ (Finset.mem_image.mp (Finset.mem_filter.mp hy).1).choose)
    ?_ ?_ ?_
  · intro y hy
    have hy' := Finset.mem_filter.mp hy
    have hex := Finset.mem_image.mp hy'.1
    rw [Finset.mem_filter]
    refine ⟨hex.choose_spec.1, ?_⟩
    by_contra hnot
    push Not at hnot
    have hle : f v ≤ f hex.choose := hf.monotoneOn hv hex.choose_spec.1 hnot
    rw [hex.choose_spec.2] at hle
    exact Nat.not_lt.mpr hle hy'.2
  · intro y₁ hy₁ y₂ hy₂ hEq
    have hex₁ := Finset.mem_image.mp (Finset.mem_filter.mp hy₁).1
    have hex₂ := Finset.mem_image.mp (Finset.mem_filter.mp hy₂).1
    rw [← hex₁.choose_spec.2, ← hex₂.choose_spec.2, hEq]
  · intro u hu
    have hu' := Finset.mem_filter.mp hu
    have hfu : f u ∈ (S.image f).filter (· < f v) :=
      Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f hu'.1, hf hu'.1 hv hu'.2⟩
    refine ⟨f u, hfu, ?_⟩
    have hex := Finset.mem_image.mp (Finset.mem_filter.mp hfu).1
    exact hf.injOn hex.choose_spec.1 hu'.1 hex.choose_spec.2

theorem norm_relabel_of_strictMonoOn (Γ : WeakLabeledGraph) {f : ℕ → ℕ}
    (hf_pos : ∀ v ∈ Γ.verts, 1 ≤ f v) (hf_mono : StrictMonoOn f Γ.verts) :
    (Γ.relabel f hf_pos hf_mono.injOn).norm = Γ.norm := by
  apply ext_on_verts
  · rw [norm_verts, norm_verts, relabel_verts, Finset.card_image_of_injOn hf_mono.injOn]
  · intro y hy
    rw [norm_verts, relabel_verts, Finset.card_image_of_injOn hf_mono.injOn,
      ← image_normMap Γ.verts] at hy
    rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
    have hmap : normMap (Γ.verts.image f) (f v) = normMap Γ.verts v :=
      normMap_image_of_strictMonoOn hf_mono hv
    let Γ' := Γ.relabel f hf_pos hf_mono.injOn
    have h1 := Γ'.norm_aEdge (v := f v) (by rw [relabel_verts]; exact Finset.mem_image_of_mem f hv)
    rw [relabel_verts, hmap] at h1
    rw [h1, relabel_aEdge Γ f hf_pos hf_mono.injOn hv, norm_aEdge Γ hv, Option.map_map]
    cases ha : Γ.aEdge v with
    | none => rfl
    | some w =>
      simp only [Option.map_some, Function.comp_apply]
      rw [normMap_image_of_strictMonoOn hf_mono (Γ.aEdge_mem ha).2]
  · intro y hy
    rw [norm_verts, relabel_verts, Finset.card_image_of_injOn hf_mono.injOn,
      ← image_normMap Γ.verts] at hy
    rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
    have hmap : normMap (Γ.verts.image f) (f v) = normMap Γ.verts v :=
      normMap_image_of_strictMonoOn hf_mono hv
    let Γ' := Γ.relabel f hf_pos hf_mono.injOn
    have h1 := Γ'.norm_bEdge (v := f v) (by rw [relabel_verts]; exact Finset.mem_image_of_mem f hv)
    rw [relabel_verts, hmap] at h1
    rw [h1, relabel_bEdge Γ f hf_pos hf_mono.injOn hv, norm_bEdge Γ hv, Option.map_map]
    cases hb : Γ.bEdge v with
    | none => rfl
    | some w =>
      simp only [Option.map_some, Function.comp_apply]
      rw [normMap_image_of_strictMonoOn hf_mono (Γ.bEdge_mem hb).2]

theorem norm_isProperlyLabeled (Γ : WeakLabeledGraph) : Γ.norm.IsProperlyLabeled := by
  rw [isProperlyLabeled_iff, norm_verts, Nat.card_Icc]
  simp

@[simp]
theorem norm_combType (Γ : WeakLabeledGraph) : Γ.norm.combType = Γ.combType :=
  relabel_combType Γ (normMap Γ.verts) _ _

theorem norm_eq_self_of_isProperlyLabeled {Γ : WeakLabeledGraph} (h : Γ.IsProperlyLabeled) :
    Γ.norm = Γ := by
  have hv : Γ.verts = Finset.Icc 1 Γ.verts.card := (isProperlyLabeled_iff Γ).mp h
  have hmap : ∀ v ∈ Γ.verts, normMap Γ.verts v = v := by
    intro v hvm
    have hvm' : v ∈ Finset.Icc 1 Γ.verts.card := hv ▸ hvm
    rw [Finset.mem_Icc] at hvm'
    unfold normMap
    have hfilt : Γ.verts.filter (· < v) = Finset.Icc 1 (v - 1) := by
      ext x
      rw [Finset.mem_filter, hv, Finset.mem_Icc, Finset.mem_Icc]
      omega
    rw [hfilt, Nat.card_Icc]
    omega
  apply ext_on_verts
  · rw [norm_verts]; exact hv.symm
  · intro u hu
    rw [norm_verts, ← hv] at hu
    have h1 := relabel_aEdge Γ (normMap Γ.verts) (fun v _ ↦ normMap_pos Γ.verts v)
      (normMap_injOn Γ.verts) hu
    rw [hmap u hu] at h1
    dsimp only [norm]
    rw [h1]
    cases ha : Γ.aEdge u with
    | none => rfl
    | some w =>
      rw [Option.map_some, hmap w (Γ.aEdge_mem ha).2]
  · intro u hu
    rw [norm_verts, ← hv] at hu
    have h1 := relabel_bEdge Γ (normMap Γ.verts) (fun v _ ↦ normMap_pos Γ.verts v)
      (normMap_injOn Γ.verts) hu
    rw [hmap u hu] at h1
    dsimp only [norm]
    rw [h1]
    cases hb : Γ.bEdge u with
    | none => rfl
    | some w =>
      rw [Option.map_some, hmap w (Γ.bEdge_mem hb).2]

end WeakLabeledGraph

/-! ### Label Shift Maps `shift1` and `shift2` -/

/-- The map $\mathsf{shift}_v$: shifts all labels $\ge v$ up by $1$, leaving $v$ unused. -/
def shift1 (v x : ℕ) : ℕ :=
  if x < v then x else x + 1

theorem shift1_def (v x : ℕ) : shift1 v x = if x < v then x else x + 1 := by rfl

theorem shift1_strictMono (v : ℕ) : StrictMono (shift1 v) := by
  intro a b hab
  unfold shift1
  split_ifs <;> omega

theorem shift1_ne (v x : ℕ) : shift1 v x ≠ v := by
  unfold shift1
  split_ifs <;> omega

theorem shift1_pos {v x : ℕ} (hx : 1 ≤ x) : 1 ≤ shift1 v x := by
  unfold shift1
  split_ifs <;> omega

theorem image_shift1_Icc {n v : ℕ} (hv1 : 1 ≤ v) (hvn : v ≤ n) :
    (Finset.Icc 1 (n - 1)).image (shift1 v) = (Finset.Icc 1 n).erase v := by
  ext y
  simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_erase]
  constructor
  · rintro ⟨x, ⟨hx1, hxn⟩, rfl⟩
    refine ⟨shift1_ne v x, shift1_pos hx1, ?_⟩
    unfold shift1; split_ifs <;> omega
  · rintro ⟨hne, hy1, hyn⟩
    by_cases hlt : y < v
    · refine ⟨y, ⟨hy1, by omega⟩, ?_⟩
      simp [shift1, hlt]
    · refine ⟨y - 1, ⟨by omega, by omega⟩, ?_⟩
      simp only [shift1]
      split_ifs <;> omega

/-- The map $\mathsf{shift}_{v,w}$ for distinct $v, w$: leaves $v$ and $w$ unused. -/
def shift2 (v w x : ℕ) : ℕ :=
  if x < min v w then x else if x < max v w - 1 then x + 1 else x + 2

theorem shift2_def (v w x : ℕ) :
    shift2 v w x = if x < min v w then x else if x < max v w - 1 then x + 1 else x + 2 := by rfl

theorem shift2_strictMono {v w : ℕ} (hvw : v ≠ w) : StrictMono (shift2 v w) := by
  intro a b hab
  unfold shift2
  have hlt : min v w < max v w := by omega
  split_ifs <;> omega

theorem shift2_ne_left {v w : ℕ} (hvw : v ≠ w) (x : ℕ) : shift2 v w x ≠ v := by
  unfold shift2
  have hlt : min v w < max v w := by omega
  split_ifs <;> omega

theorem shift2_ne_right {v w : ℕ} (hvw : v ≠ w) (x : ℕ) : shift2 v w x ≠ w := by
  unfold shift2
  have hlt : min v w < max v w := by omega
  split_ifs <;> omega

theorem shift2_pos {v w x : ℕ} (hx : 1 ≤ x) : 1 ≤ shift2 v w x := by
  unfold shift2
  split_ifs <;> omega

theorem image_shift2_Icc {n v w : ℕ} (hvw : v ≠ w) (hv1 : 1 ≤ v) (hvn : v ≤ n)
    (hw1 : 1 ≤ w) (hwn : w ≤ n) :
    (Finset.Icc 1 (n - 2)).image (shift2 v w) = ((Finset.Icc 1 n).erase v).erase w := by
  ext y
  simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_erase]
  constructor
  · rintro ⟨x, ⟨hx1, hxn⟩, rfl⟩
    refine ⟨shift2_ne_right hvw x, shift2_ne_left hvw x, shift2_pos hx1, ?_⟩
    unfold shift2; split_ifs <;> omega
  · rintro ⟨hnew, hnev, hy1, hyn⟩
    by_cases h1 : y < min v w
    · exact ⟨y, ⟨hy1, by omega⟩, by simp [shift2, h1]⟩
    · by_cases h2 : y < max v w
      · refine ⟨y - 1, ⟨by omega, by omega⟩, ?_⟩
        unfold shift2; split_ifs <;> omega
      · refine ⟨y - 2, ⟨by omega, by omega⟩, ?_⟩
        unfold shift2; split_ifs <;> omega

/-! ### Labeled Cyclically Reduced and Reduced Graphs -/

/-- The finite type of properly labeled `PSL(2, ℤ)`-cyclically reduced graphs of type `τ`. -/
abbrev LabeledCRGraph (τ : CombType) : Type :=
  { Γ : WeakLabeledGraph // Γ.IsProperlyLabeled ∧ Γ.combType = τ }

/-- A properly labeled `PSL(2, ℤ)`-reduced graph of size `n` (with vertex labels `{1, ..., n}`
and designated root `root ∈ {1, ..., n}`). -/
structure LabeledReducedGraph (n : ℕ) where
  /-- Base vertex (root) in `{1, ..., n}`. -/
  root : ℕ
  /-- Root lies in `{1, ..., n}`. -/
  root_mem : root ∈ Finset.Icc 1 n
  /-- Partial involution of $a$-edges (supported on `{1, ..., n}`). -/
  aEdge : ℕ → Option ℕ
  /-- Partial injective map of $b$-edges (supported on `{1, ..., n}`). -/
  bEdge : ℕ → Option ℕ
  /-- Endpoints of $a$-edges lie in `{1, ..., n}`. -/
  aEdge_mem : ∀ {u v}, aEdge u = some v → u ∈ Finset.Icc 1 n ∧ v ∈ Finset.Icc 1 n
  /-- $a$-edges are symmetric. -/
  aEdge_symm : ∀ {u v}, aEdge u = some v → aEdge v = some u
  /-- Endpoints of $b$-edges lie in `{1, ..., n}`. -/
  bEdge_mem : ∀ {u v}, bEdge u = some v → u ∈ Finset.Icc 1 n ∧ v ∈ Finset.Icc 1 n
  /-- $b$-edges are injective. -/
  bEdge_inj : ∀ {u₁ u₂ v}, bEdge u₁ = some v → bEdge u₂ = some v → u₁ = u₂
  /-- Two consecutive $b$-edges close to a $b$-triangle. -/
  bEdge_tri : ∀ {u v w}, bEdge u = some v → bEdge v = some w → bEdge w = some u
  /-- Connectivity on `{1, ..., n}`. -/
  connected : ∀ u ∈ Finset.Icc 1 n, ∀ v ∈ Finset.Icc 1 n,
    Relation.ReflTransGen (NatAdj aEdge bEdge) u v
  /-- Every non-root vertex is incident to an $a$-edge. -/
  hasA : ∀ v ∈ Finset.Icc 1 n, v ≠ root → (aEdge v).isSome
  /-- Every non-root vertex is incident to a $b$-edge. -/
  hasB : ∀ v ∈ Finset.Icc 1 n, v ≠ root →
    (bEdge v).isSome ∨ ∃ u ∈ Finset.Icc 1 n, bEdge u = some v

namespace LabeledReducedGraph

theorem aEdge_eq_none_of_not_mem {n : ℕ} (Γ : LabeledReducedGraph n) {u : ℕ}
    (hu : u ∉ Finset.Icc 1 n) : Γ.aEdge u = none := by
  cases h : Γ.aEdge u with
  | none => rfl
  | some v => exact absurd (Γ.aEdge_mem h).1 hu

theorem bEdge_eq_none_of_not_mem {n : ℕ} (Γ : LabeledReducedGraph n) {u : ℕ}
    (hu : u ∉ Finset.Icc 1 n) : Γ.bEdge u = none := by
  cases h : Γ.bEdge u with
  | none => rfl
  | some v => exact absurd (Γ.bEdge_mem h).1 hu

@[ext]
theorem ext {n : ℕ} {Γ₁ Γ₂ : LabeledReducedGraph n} (hr : Γ₁.root = Γ₂.root)
    (ha : Γ₁.aEdge = Γ₂.aEdge) (hb : Γ₁.bEdge = Γ₂.bEdge) : Γ₁ = Γ₂ := by
  cases Γ₁; cases Γ₂; cases hr; cases ha; cases hb; rfl

theorem ext_on_Icc {n : ℕ} {Γ₁ Γ₂ : LabeledReducedGraph n} (hr : Γ₁.root = Γ₂.root)
    (ha : ∀ v ∈ Finset.Icc 1 n, Γ₁.aEdge v = Γ₂.aEdge v)
    (hb : ∀ v ∈ Finset.Icc 1 n, Γ₁.bEdge v = Γ₂.bEdge v) : Γ₁ = Γ₂ := by
  apply ext hr
  · funext u
    by_cases hu : u ∈ Finset.Icc 1 n
    · exact ha u hu
    · rw [Γ₁.aEdge_eq_none_of_not_mem hu, Γ₂.aEdge_eq_none_of_not_mem hu]
  · funext u
    by_cases hu : u ∈ Finset.Icc 1 n
    · exact hb u hu
    · rw [Γ₁.bEdge_eq_none_of_not_mem hu, Γ₂.bEdge_eq_none_of_not_mem hu]

instance instDecidableEq (n : ℕ) : DecidableEq (LabeledReducedGraph n) := fun Γ₁ Γ₂ ↦
  if hr : Γ₁.root = Γ₂.root then
    if ha : ∀ v ∈ Finset.Icc 1 n, Γ₁.aEdge v = Γ₂.aEdge v then
      if hb : ∀ v ∈ Finset.Icc 1 n, Γ₁.bEdge v = Γ₂.bEdge v then
        isTrue (ext_on_Icc hr ha hb)
      else
        isFalse (fun h ↦ hb (by subst h; intro _ _; rfl))
    else
      isFalse (fun h ↦ ha (by subst h; intro _ _; rfl))
  else
    isFalse (fun h ↦ hr (congr_arg LabeledReducedGraph.root h))

/-- Combinatorial type $(n, k_2, k_3, \ell_2, \ell_3)$ of a `LabeledReducedGraph`. -/
def combType {n : ℕ} (Γ : LabeledReducedGraph n) : CombType where
  n := n
  k₂ := ((Finset.Icc 1 n).filter fun v ↦ (Γ.aEdge v).isSome ∧ Γ.aEdge v ≠ some v).card / 2
  k₃ := ((Finset.Icc 1 n).filter fun v ↦ WeakLabeledGraph.isIsoBTail Γ.bEdge v = true).card
  l₂ := ((Finset.Icc 1 n).filter fun v ↦ Γ.aEdge v = some v).card
  l₃ := ((Finset.Icc 1 n).filter fun v ↦ Γ.bEdge v = some v).card

theorem combType_n {n : ℕ} (Γ : LabeledReducedGraph n) : Γ.combType.n = n := by rfl

theorem combType_k₂ {n : ℕ} (Γ : LabeledReducedGraph n) :
    Γ.combType.k₂ =
      ((Finset.Icc 1 n).filter fun v ↦ (Γ.aEdge v).isSome ∧ Γ.aEdge v ≠ some v).card / 2 := by rfl

theorem combType_k₃ {n : ℕ} (Γ : LabeledReducedGraph n) [DecidablePred fun v ↦
    ∃ w, w ≠ v ∧ Γ.bEdge v = some w ∧ Γ.bEdge w = none] :
    Γ.combType.k₃ =
      ((Finset.Icc 1 n).filter
        fun v ↦ ∃ w, w ≠ v ∧ Γ.bEdge v = some w ∧ Γ.bEdge w = none).card := by
  dsimp only [combType]
  apply congrArg Finset.card
  refine Finset.filter_congr fun v _ ↦ ?_
  simp only [WeakLabeledGraph.isIsoBTail]
  constructor
  · intro h
    cases hb : Γ.bEdge v with
    | none => simp [hb] at h
    | some w =>
      simp only [hb, decide_eq_true_eq] at h
      exact ⟨w, h.1, rfl, h.2⟩
  · rintro ⟨w, hne, hbv, hbw⟩
    simp [hbv, hne, hbw]

theorem combType_l₂ {n : ℕ} (Γ : LabeledReducedGraph n) :
    Γ.combType.l₂ = ((Finset.Icc 1 n).filter fun v ↦ Γ.aEdge v = some v).card := by rfl

theorem combType_l₃ {n : ℕ} (Γ : LabeledReducedGraph n) :
    Γ.combType.l₃ = ((Finset.Icc 1 n).filter fun v ↦ Γ.bEdge v = some v).card := by rfl

end LabeledReducedGraph

private def labeledCRToTuple (τ : CombType) (Γ : LabeledCRGraph τ) :
    (Finset.Icc 1 τ.n → Option (Finset.Icc 1 τ.n)) ×
    (Finset.Icc 1 τ.n → Option (Finset.Icc 1 τ.n)) :=
  have hverts : Γ.1.verts = Finset.Icc 1 τ.n := by
    have h1 := Γ.2.1
    have h2 : Γ.1.verts.card = τ.n := congr_arg CombType.n Γ.2.2
    rwa [WeakLabeledGraph.isProperlyLabeled_iff, h2] at h1
  (fun v ↦ match h : Γ.1.aEdge v.1 with
      | none => none
      | some w => some ⟨w, hverts ▸ (Γ.1.aEdge_mem h).2⟩,
   fun v ↦ match h : Γ.1.bEdge v.1 with
      | none => none
      | some w => some ⟨w, hverts ▸ (Γ.1.bEdge_mem h).2⟩)

private lemma labeledCRToTuple_injective (τ : CombType) :
    Function.Injective (labeledCRToTuple τ) := by
  intro Γ₁ Γ₂ h
  have hv₁ : Γ₁.1.verts = Finset.Icc 1 τ.n := by
    have h1 := Γ₁.2.1
    have h2 : Γ₁.1.verts.card = τ.n := congr_arg CombType.n Γ₁.2.2
    rwa [WeakLabeledGraph.isProperlyLabeled_iff, h2] at h1
  have hv₂ : Γ₂.1.verts = Finset.Icc 1 τ.n := by
    have h1 := Γ₂.2.1
    have h2 : Γ₂.1.verts.card = τ.n := congr_arg CombType.n Γ₂.2.2
    rwa [WeakLabeledGraph.isProperlyLabeled_iff, h2] at h1
  have hfst := congr_arg Prod.fst h
  have hsnd := congr_arg Prod.snd h
  apply Subtype.ext
  apply WeakLabeledGraph.ext_on_verts (hv₁.trans hv₂.symm)
  · intro v hv
    have hv' : v ∈ Finset.Icc 1 τ.n := hv₁ ▸ hv
    have hfv := congr_fun hfst ⟨v, hv'⟩
    dsimp [labeledCRToTuple] at hfv
    split at hfv <;> split at hfv
    · rename_i h₁ h₂; rw [h₁, h₂]
    · simp at hfv
    · simp at hfv
    · rename_i w₁ h₁ w₂ h₂
      rw [h₁, h₂]
      exact congr_arg some (congr_arg Subtype.val (Option.some.inj hfv))
  · intro v hv
    have hv' : v ∈ Finset.Icc 1 τ.n := hv₁ ▸ hv
    have hgv := congr_fun hsnd ⟨v, hv'⟩
    dsimp [labeledCRToTuple] at hgv
    split at hgv <;> split at hgv
    · rename_i h₁ h₂; rw [h₁, h₂]
    · simp at hgv
    · simp at hgv
    · rename_i w₁ h₁ w₂ h₂
      rw [h₁, h₂]
      exact congr_arg some (congr_arg Subtype.val (Option.some.inj hgv))

instance instFiniteLabeledCRGraph (τ : CombType) : Finite (LabeledCRGraph τ) :=
  Finite.of_injective (labeledCRToTuple τ) (labeledCRToTuple_injective τ)

noncomputable instance instFintypeLabeledCRGraph (τ : CombType) : Fintype (LabeledCRGraph τ) :=
  Fintype.ofFinite (LabeledCRGraph τ)

private def labeledReducedToTuple (n : ℕ) (Γ : LabeledReducedGraph n) :
    Finset.Icc 1 n ×
    (Finset.Icc 1 n → Option (Finset.Icc 1 n)) ×
    (Finset.Icc 1 n → Option (Finset.Icc 1 n)) :=
  (⟨Γ.root, Γ.root_mem⟩,
   fun v ↦ match h : Γ.aEdge v.1 with
      | none => none
      | some w => some ⟨w, (Γ.aEdge_mem h).2⟩,
   fun v ↦ match h : Γ.bEdge v.1 with
      | none => none
      | some w => some ⟨w, (Γ.bEdge_mem h).2⟩)

private lemma labeledReducedToTuple_injective (n : ℕ) :
    Function.Injective (labeledReducedToTuple n) := by
  intro Γ₁ Γ₂ h
  have hr : Γ₁.root = Γ₂.root := congr_arg (fun t ↦ t.1.1) h
  have hfst := congr_arg (fun t ↦ t.2.1) h
  have hsnd := congr_arg (fun t ↦ t.2.2) h
  apply LabeledReducedGraph.ext_on_Icc hr
  · intro v hv
    have hfv := congr_fun hfst ⟨v, hv⟩
    dsimp [labeledReducedToTuple] at hfv
    split at hfv <;> split at hfv
    · rename_i h₁ h₂; rw [h₁, h₂]
    · simp at hfv
    · simp at hfv
    · rename_i w₁ h₁ w₂ h₂
      rw [h₁, h₂]
      exact congr_arg some (congr_arg Subtype.val (Option.some.inj hfv))
  · intro v hv
    have hgv := congr_fun hsnd ⟨v, hv⟩
    dsimp [labeledReducedToTuple] at hgv
    split at hgv <;> split at hgv
    · rename_i h₁ h₂; rw [h₁, h₂]
    · simp at hgv
    · simp at hgv
    · rename_i w₁ h₁ w₂ h₂
      rw [h₁, h₂]
      exact congr_arg some (congr_arg Subtype.val (Option.some.inj hgv))

instance instFiniteLabeledReducedGraph (n : ℕ) : Finite (LabeledReducedGraph n) :=
  Finite.of_injective (labeledReducedToTuple n) (labeledReducedToTuple_injective n)

noncomputable instance instFintypeLabeledReducedGraph (n : ℕ) :
    Fintype (LabeledReducedGraph n) :=
  Fintype.ofFinite (LabeledReducedGraph n)

/-! ### Small Graphs $\Delta_1, \Delta_2, \Delta_3, \Delta_4$ and Silhouette Graphs -/

/-- The unique 1-vertex labeled `PSL(2, ℤ)`-cyclically reduced graph $\Delta_1$. -/
def delta1 : WeakLabeledGraph where
  verts := {1}
  verts_pos := by intro v hv; simp only [Finset.mem_singleton] at hv; omega
  verts_nonempty := ⟨1, by simp⟩
  aEdge := fun v ↦ if v = 1 then some 1 else none
  bEdge := fun v ↦ if v = 1 then some 1 else none
  aEdge_mem := by intro u v h; split_ifs at h with h1; simp_all
  aEdge_symm := by intro u v h; split_ifs at h with h1; simp_all
  bEdge_mem := by intro u v h; split_ifs at h with h1; simp_all
  bEdge_inj := by intro u₁ u₂ v h₁ h₂; split_ifs at h₁ h₂; simp_all
  bEdge_tri := by intro u v w h₁ h₂; split_ifs at h₁ h₂; simp_all
  connected := by
    intro u hu v hv
    simp only [Finset.mem_singleton] at hu hv
    subst hu; subst hv; exact .refl
  hasA := by intro v hv; simp only [Finset.mem_singleton] at hv; simp [hv]
  hasB := by intro v hv; simp only [Finset.mem_singleton] at hv; left; simp [hv]

/-- The preferred labeling of $\Delta_2$ (isolated $a$-edge between $1, 2$ and $b$-edge
$1 \to 2$). -/
def delta2 : WeakLabeledGraph where
  verts := {1, 2}
  verts_pos := by intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv; omega
  verts_nonempty := ⟨1, by simp⟩
  aEdge := fun v ↦ if v = 1 then some 2 else if v = 2 then some 1 else none
  bEdge := fun v ↦ if v = 1 then some 2 else none
  aEdge_mem := by intro u v h; split_ifs at h <;> simp_all
  aEdge_symm := by intro u v h; split_ifs at h <;> simp_all
  bEdge_mem := by intro u v h; split_ifs at h; simp_all
  bEdge_inj := by intro u₁ u₂ v h₁ h₂; split_ifs at h₁ h₂; simp_all
  bEdge_tri := by intro u v w h₁ h₂; split_ifs at h₁ h₂; simp_all
  connected := by
    intro u hu v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact .refl
    · exact .single (Or.inl (by simp))
    · exact .single (Or.inl (by simp))
    · exact .refl
  hasA := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> simp
  hasB := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · left; simp
    · right; exact ⟨1, by simp, by simp⟩

/-- A canonical labeling of $\Delta_3$ ($a$-loops at $1, 2$ and $b$-edge $1 \to 2$). -/
def delta3 : WeakLabeledGraph where
  verts := {1, 2}
  verts_pos := by intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv; omega
  verts_nonempty := ⟨1, by simp⟩
  aEdge := fun v ↦ if v = 1 then some 1 else if v = 2 then some 2 else none
  bEdge := fun v ↦ if v = 1 then some 2 else none
  aEdge_mem := by intro u v h; split_ifs at h <;> simp_all
  aEdge_symm := by intro u v h; split_ifs at h <;> simp_all
  bEdge_mem := by intro u v h; split_ifs at h; simp_all
  bEdge_inj := by intro u₁ u₂ v h₁ h₂; split_ifs at h₁ h₂; simp_all
  bEdge_tri := by intro u v w h₁ h₂; split_ifs at h₁ h₂; simp_all
  connected := by
    intro u hu v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact .refl
    · exact .single (Or.inr (Or.inl (by simp)))
    · exact .single (Or.inr (Or.inr (by simp)))
    · exact .refl
  hasA := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> simp
  hasB := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · left; simp
    · right; exact ⟨1, by simp, by simp⟩

/-- The unique labeling of $\Delta_4$ ($a$-edge between $1, 2$ and $b$-loops at $1, 2$). -/
def delta4 : WeakLabeledGraph where
  verts := {1, 2}
  verts_pos := by intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv; omega
  verts_nonempty := ⟨1, by simp⟩
  aEdge := fun v ↦ if v = 1 then some 2 else if v = 2 then some 1 else none
  bEdge := fun v ↦ if v = 1 then some 1 else if v = 2 then some 2 else none
  aEdge_mem := by intro u v h; split_ifs at h <;> simp_all
  aEdge_symm := by intro u v h; split_ifs at h <;> simp_all
  bEdge_mem := by intro u v h; split_ifs at h <;> simp_all
  bEdge_inj := by intro u₁ u₂ v h₁ h₂; split_ifs at h₁ h₂ <;> simp_all
  bEdge_tri := by intro u v w h₁ h₂; split_ifs at h₁ h₂ <;> simp_all
  connected := by
    intro u hu v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact .refl
    · exact .single (Or.inl (by simp))
    · exact .single (Or.inl (by simp))
    · exact .refl
  hasA := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> simp
  hasB := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> left <;> simp

@[simp] theorem delta1_verts : delta1.verts = {1} := by rfl
@[simp] theorem delta1_aEdge (v : ℕ) : delta1.aEdge v = if v = 1 then some 1 else none := by rfl
@[simp] theorem delta1_bEdge (v : ℕ) : delta1.bEdge v = if v = 1 then some 1 else none := by rfl

@[simp] theorem delta2_verts : delta2.verts = {1, 2} := by rfl
@[simp] theorem delta2_aEdge (v : ℕ) :
    delta2.aEdge v = if v = 1 then some 2 else if v = 2 then some 1 else none := by rfl
@[simp] theorem delta2_bEdge (v : ℕ) : delta2.bEdge v = if v = 1 then some 2 else none := by rfl

@[simp] theorem delta3_verts : delta3.verts = {1, 2} := by rfl
@[simp] theorem delta3_aEdge (v : ℕ) :
    delta3.aEdge v = if v = 1 then some 1 else if v = 2 then some 2 else none := by rfl
@[simp] theorem delta3_bEdge (v : ℕ) : delta3.bEdge v = if v = 1 then some 2 else none := by rfl

@[simp] theorem delta4_verts : delta4.verts = {1, 2} := by rfl
@[simp] theorem delta4_aEdge (v : ℕ) :
    delta4.aEdge v = if v = 1 then some 2 else if v = 2 then some 1 else none := by rfl
@[simp] theorem delta4_bEdge (v : ℕ) :
    delta4.bEdge v = if v = 1 then some 1 else if v = 2 then some 2 else none := by rfl

@[simp] theorem delta1_combType : delta1.combType = ⟨1, 0, 0, 1, 1⟩ := by ext <;> decide
@[simp] theorem delta2_combType : delta2.combType = ⟨2, 1, 1, 0, 0⟩ := by ext <;> decide
@[simp] theorem delta3_combType : delta3.combType = ⟨2, 0, 1, 2, 0⟩ := by ext <;> decide
@[simp] theorem delta4_combType : delta4.combType = ⟨2, 1, 0, 0, 2⟩ := by ext <;> decide

/-- A weakly labeled `PSL(2, ℤ)`-cyclically reduced graph is a silhouette graph iff it is a
weakly labeled $\Delta_1$ or $\Delta_2$, or has combinatorial type $(n, n/2, 0, 0, 0)$. -/
def IsSilhouette (Γ : WeakLabeledGraph) : Prop :=
  Γ.combType = ⟨1, 0, 0, 1, 1⟩ ∨
  Γ.combType = ⟨2, 1, 1, 0, 0⟩ ∨
  (Γ.combType.k₃ = 0 ∧ Γ.combType.l₂ = 0 ∧ Γ.combType.l₃ = 0)

theorem isSilhouette_def (Γ : WeakLabeledGraph) :
    IsSilhouette Γ ↔
      Γ.combType = ⟨1, 0, 0, 1, 1⟩ ∨
      Γ.combType = ⟨2, 1, 1, 0, 0⟩ ∨
      (Γ.combType.k₃ = 0 ∧ Γ.combType.l₂ = 0 ∧ Γ.combType.l₃ = 0) := Iff.rfl

/-! ### Counting Functions $s(\tau)$ and $L(\tau)$ -/

/-- Number $s(\tau)$ of properly labeled `PSL(2, ℤ)`-cyclically reduced graphs of type $\tau$. -/
noncomputable def sCount (τ : CombType) : ℕ :=
  Fintype.card (LabeledCRGraph τ)

/-- Number $L(\tau)$ of properly labeled `PSL(2, ℤ)`-reduced graphs of type $\tau$. -/
noncomputable def LCount (τ : CombType) : ℕ :=
  Fintype.card { Γ : LabeledReducedGraph τ.n // Γ.combType = τ }

theorem sCount_def (τ : CombType) : sCount τ = Fintype.card (LabeledCRGraph τ) := by rfl

theorem LCount_def (τ : CombType) :
    LCount τ = Fintype.card { Γ : LabeledReducedGraph τ.n // Γ.combType = τ } := by rfl

end

end Papers.arxiv_2310_18923

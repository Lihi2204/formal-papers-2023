module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. Lyon, Agata Ciabattoni, Didier
   Galmiche, Marianna Girlando, Dominique Larchey-Wendling, Daniel Méry, Nicola Olivetti,
   Revantha Ramanayake, "Internal and External Calculi: Ordering the Jungle without Being Lost
   in Translations", arXiv:2312.03426, https://arxiv.org/abs/2312.03426, DOI:
   https://doi.org/10.18778/0138-0680.2025.02. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2312_03426.TenseKtCalculi

/-!
# Tense Logic Kt: Labeled Polytrees and Translation from L(Kt) to D(Kt)

This module formalizes Section 3.3 of Lyon et al.
(`arXiv:2312.03426`, published DOI `10.18778/0138-0680.2025.02`), proving the step-wise
translation of derivations from the labeled sequent calculus $\mathsf{L(Kt)}$ into Kashima's
one-sided display calculus $\mathsf{D(Kt)}$:

- Underlying undirected graph `LKtSeq.relGraph` on `LKtSeq.relLabels`, polyforests
  (`IsPolyforest`), labeled polytree sequents (`LKtSeq.IsPolytree`), and labeled polytree
  derivations (`LKtDeriv.IsPolytreeDeriv`).
- Lemma `lem:lab-polytree-deriv`: every $\mathsf{L(Kt)}$ derivation rooted at a labeled polytree
  sequent (in particular, every derivation of a formula $\emptyset \Rightarrow w : A$) is a
  labeled polytree derivation (`LKtDeriv.isPolytreeDeriv_of_isPolytree`,
  `LKtDeriv.isPolytreeDeriv_formula`).
- Sub-polytrees (`LKtSeq.SubSeq`, `LKtSeq.subPolytree`) and the recursive translation $\mathsf{D}$
  from labeled polytree sequents to display sequents (`ldkt`, `ldkt_of_rel_zero`,
  `ldkt_unfold_polytree`, Definition `def:lab-dis-trans`).
- The worked three-world example (`exampleSeq`, `ldkt_exampleSeq_w`, `ldkt_exampleSeq_v`,
  `ldkt_exampleSeq_u`, and mutual `KtDisplayEquiv`).
- Lemma `lem:dis-eq-kt`: re-rooting `ldkt` at any two labels of a labeled polytree sequent yields
  display-equivalent sequents (`ldkt_displayEquiv`).
- Theorem `lem:lab-to-dis-kt`: step-wise translation of any labeled polytree derivation in
  $\mathsf{L(Kt)}$ into $\mathsf{D(Kt)}$ (`LKtDeriv.toDKtDerivOfPolytree`) and the resulting
  formula-level translation (`LKtDeriv.toDKtDerivFormula`, `LKtDeriv.lab_to_dis_kt`).

## Main declarations

- `Papers.arxiv_2312_03426.relGraphAll`, `Papers.arxiv_2312_03426.LKtSeq.relGraph`,
  `Papers.arxiv_2312_03426.IsPolyforest`, `Papers.arxiv_2312_03426.LKtSeq.IsPolytree`,
  `Papers.arxiv_2312_03426.LKtDeriv.IsPolytreeDeriv`.
- `Papers.arxiv_2312_03426.LKtDeriv.isPolytreeDeriv_of_isPolytree`,
  `Papers.arxiv_2312_03426.LKtDeriv.isPolytreeDeriv_formula`.
- `Papers.arxiv_2312_03426.LKtSeq.SubSeq`, `Papers.arxiv_2312_03426.LKtSeq.subPolytree`,
  `Papers.arxiv_2312_03426.ldkt`, `Papers.arxiv_2312_03426.ldkt_of_rel_zero`,
  `Papers.arxiv_2312_03426.ldkt_unfold_polytree`.
- `Papers.arxiv_2312_03426.exampleSeq`, `Papers.arxiv_2312_03426.ldkt_exampleSeq_w`,
  `Papers.arxiv_2312_03426.ldkt_exampleSeq_v`, `Papers.arxiv_2312_03426.ldkt_exampleSeq_u`.
- `Papers.arxiv_2312_03426.ldkt_displayEquiv`,
  `Papers.arxiv_2312_03426.LKtDeriv.toDKtDerivOfPolytree`,
  `Papers.arxiv_2312_03426.LKtDeriv.toDKtDerivFormula`,
  `Papers.arxiv_2312_03426.LKtDeriv.lab_to_dis_kt`.

## Source correspondence

- `main_BSL.tex` (§3.3, lines 2374–2375, Labeled Polytree): `LKtSeq.relGraph`,
  `LKtSeq.IsPolytree`, `LKtDeriv.IsPolytreeDeriv`.
- `main_BSL.tex` (§3.3, lines 2378–2383): `LKtDeriv.isPolytreeDeriv_of_isPolytree`,
  `LKtDeriv.isPolytreeDeriv_formula`.
- `main_BSL.tex` (§3.3, `def:lab-dis-trans`, lines 2388–2408, worked example): `LKtSeq.SubSeq`,
  `LKtSeq.subPolytree`, `ldkt`, `ldkt_of_rel_zero`, `ldkt_unfold_polytree`, `exampleSeq`,
  `ldkt_exampleSeq_w`, `ldkt_exampleSeq_v`, `ldkt_exampleSeq_u`.
- `main_BSL.tex` (§3.3, lines 2410–2412): `ldkt_displayEquiv`.
- `main_BSL.tex` (§3.3, lines 2416–2470): `LKtDeriv.toDKtDerivOfPolytree`,
  `LKtDeriv.toDKtDerivFormula`, `LKtDeriv.lab_to_dis_kt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_03426

universe u v

/-! ### Underlying Graphs, Polyforests, and Labeled Polytrees -/

section Polytree

/-- Ambient undirected simple graph on `L` induced by a multiset of relational atoms `R`. -/
def relGraphAll {L : Type v} (R : Multiset (L × L)) : SimpleGraph L where
  Adj x y := x ≠ y ∧ ((x, y) ∈ R ∨ (y, x) ∈ R)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp]
lemma relGraphAll_adj {L : Type v} {R : Multiset (L × L)} {x y : L} :
    (relGraphAll R).Adj x y ↔ x ≠ y ∧ ((x, y) ∈ R ∨ (y, x) ∈ R) := Iff.rfl

/-- Inclusion of relational atom membership induces a subgraph relation on `relGraphAll`. -/
lemma relGraphAll_mono {L : Type v} {R₁ R₂ : Multiset (L × L)} (h : ∀ e ∈ R₁, e ∈ R₂) :
    relGraphAll R₁ ≤ relGraphAll R₂ :=
  fun _ _ hxy ↦ ⟨hxy.1, hxy.2.imp (h _) (h _)⟩

@[simp]
lemma relGraphAll_zero {L : Type v} : relGraphAll (0 : Multiset (L × L)) = ⊥ := by
  ext x y; simp

/-- Prepending a non-loop relational atom `(w, u)` adds the undirected edge `SimpleGraph.edge w u`
to `relGraphAll`. -/
lemma relGraphAll_cons_eq_sup {L : Type v} {w u : L} (hne : w ≠ u) (R : Multiset (L × L)) :
    relGraphAll ((w, u) ::ₘ R) = relGraphAll R ⊔ SimpleGraph.edge w u := by
  ext x y
  simp only [relGraphAll_adj, Multiset.mem_cons, SimpleGraph.sup_adj, SimpleGraph.edge_adj,
    Prod.mk.injEq]
  constructor
  · rintro ⟨hxy, (⟨rfl, rfl⟩ | hR) | (⟨rfl, rfl⟩ | hR)⟩
    · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hne⟩
    · exact Or.inl ⟨hxy, Or.inl hR⟩
    · exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, hne.symm⟩
    · exact Or.inl ⟨hxy, Or.inr hR⟩
  · rintro (⟨hxy, hR | hR⟩ | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hxy⟩)
    · exact ⟨hxy, Or.inl (Or.inr hR)⟩
    · exact ⟨hxy, Or.inr (Or.inr hR)⟩
    · exact ⟨hxy, Or.inl (Or.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨hxy, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩

/-- A vertex isolated in `R` is only reachable from itself in `relGraphAll R`. -/
lemma reachable_eq_of_isolated {L : Type v} {R : Multiset (L × L)} {v x : L}
    (hisol : ∀ y : L, (v, y) ∉ R ∧ (y, v) ∉ R) (hreach : (relGraphAll R).Reachable v x) :
    x = v := by
  obtain ⟨p⟩ := hreach
  cases p with
  | nil => rfl
  | @cons _ y _ hadj _ =>
    rcases hadj.2 with h1 | h2
    · exact absurd h1 (hisol y).1
    · exact absurd h2 (hisol y).2

private lemma exists_adj_end_of_ne {V : Type*} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (hne : a ≠ b) : ∃ c : V, G.Adj b c := by
  induction p with
  | nil => exact absurd rfl hne
  | @cons x y z hadj _ ih =>
    by_cases hyz : y = z
    · subst hyz; exact ⟨x, hadj.symm⟩
    · exact ih hyz

namespace LKtSeq

/-- Underlying undirected simple graph $G(\mathcal{R})$ of a labeled sequent `Λ`, whose vertices
are the subtype of labels occurring in `Λ.rel`. -/
def relGraph {P : Type u} {L : Type v} (Λ : LKtSeq P L) :
    SimpleGraph {w : L // w ∈ Λ.relLabels} where
  Adj x y := x.1 ≠ y.1 ∧ ((x.1, y.1) ∈ Λ.rel ∨ (y.1, x.1) ∈ Λ.rel)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp]
lemma relGraph_adj {P : Type u} {L : Type v} {Λ : LKtSeq P L}
    {x y : {w : L // w ∈ Λ.relLabels}} :
    Λ.relGraph.Adj x y ↔ x.1 ≠ y.1 ∧ ((x.1, y.1) ∈ Λ.rel ∨ (y.1, x.1) ∈ Λ.rel) := Iff.rfl

private def liftWalk {P : Type u} {L : Type v} (Λ : LKtSeq P L) :
    ∀ {a b : L}, (relGraphAll Λ.rel).Walk a b → (ha : a ∈ Λ.relLabels) → (hb : b ∈ Λ.relLabels) →
      Λ.relGraph.Walk ⟨a, ha⟩ ⟨b, hb⟩
  | _, _, .nil, _, _ => .nil
  | a, _, .cons (v := c) hadj q, ha, hb =>
    let hc : c ∈ Λ.relLabels := mem_relLabels_iff.mpr ⟨a, hadj.2.symm⟩
    let hadj' : Λ.relGraph.Adj ⟨a, ha⟩ ⟨c, hc⟩ := hadj
    .cons hadj' (liftWalk Λ q hc hb)

private lemma liftWalk_spec {P : Type u} {L : Type v} (Λ : LKtSeq P L) :
    ∀ {a b : L} (p : (relGraphAll Λ.rel).Walk a b) (ha : a ∈ Λ.relLabels) (hb : b ∈ Λ.relLabels),
      (liftWalk Λ p ha hb).edges.map (Sym2.map Subtype.val) = p.edges ∧
      (liftWalk Λ p ha hb).support.map Subtype.val = p.support
  | _, _, .nil, _, _ => ⟨rfl, rfl⟩
  | _, _, .cons _ q, _, hb => by
    obtain ⟨he, hs⟩ := liftWalk_spec Λ q _ hb
    exact ⟨congrArg _ he, congrArg _ hs⟩

/-- The ambient graph `relGraphAll Λ.rel` is acyclic iff the vertex-restricted graph `Λ.relGraph`
is acyclic. -/
theorem relGraphAll_isAcyclic_iff {P : Type u} {L : Type v} {Λ : LKtSeq P L} :
    (relGraphAll Λ.rel).IsAcyclic ↔ Λ.relGraph.IsAcyclic := by
  constructor
  · exact fun h ↦ h.comap ⟨Subtype.val, fun h ↦ h⟩ Subtype.val_injective
  · intro h v c hc
    cases c with
    | nil => exact absurd rfl hc.ne_nil
    | @cons _ u _ hadj q =>
      have hv : v ∈ Λ.relLabels := mem_relLabels_iff.mpr ⟨u, hadj.2⟩
      let c' := liftWalk Λ (.cons hadj q) hv hv
      obtain ⟨he, hs⟩ := liftWalk_spec Λ (.cons hadj q) hv hv
      have hc' : c'.IsCycle := by
        rw [SimpleGraph.Walk.isCycle_def] at hc ⊢
        refine ⟨⟨List.Nodup.of_map _ (he.symm ▸ hc.1.edges_nodup)⟩,
          (by simp only [c', liftWalk]; intro h; cases h), ?_⟩
        have hsup := hc.2.2
        rw [← hs, ← List.map_tail] at hsup
        exact List.Nodup.of_map _ hsup
      exact h c' hc'

end LKtSeq

/-- A relational multiset `R` forms a *polyforest* iff it has no self-loops, no duplicate
relational atoms, no antiparallel edges, and its underlying undirected graph is acyclic. -/
structure IsPolyforest {L : Type v} (R : Multiset (L × L)) : Prop where
  /-- No self-loops `(w, w)` occur in `R`. -/
  irrefl : ∀ w : L, (w, w) ∉ R
  /-- No duplicate relational atoms occur in `R`. -/
  nodup : R.Nodup
  /-- No antiparallel edges `(w, u)` and `(u, w)` both occur in `R`. -/
  asym : ∀ w u : L, (w, u) ∈ R → (u, w) ∉ R
  /-- The underlying undirected graph of `R` is acyclic. -/
  acyclic : (relGraphAll R).IsAcyclic

namespace IsPolyforest

/-- The empty relational multiset is a polyforest. -/
lemma zero {L : Type v} : IsPolyforest (0 : Multiset (L × L)) where
  irrefl _ := Multiset.notMem_zero _
  nodup := Multiset.nodup_zero
  asym _ _ h := absurd h (Multiset.notMem_zero _)
  acyclic := by rw [relGraphAll_zero]; exact SimpleGraph.isAcyclic_bot

/-- Any submultiset of a polyforest is a polyforest. -/
lemma of_le {L : Type v} {R₁ R₂ : Multiset (L × L)} (h : IsPolyforest R₂) (hle : R₁ ≤ R₂) :
    IsPolyforest R₁ where
  irrefl w hw := h.irrefl w (Multiset.mem_of_le hle hw)
  nodup := Multiset.nodup_of_le hle h.nodup
  asym w u hwu huw := h.asym w u (Multiset.mem_of_le hle hwu) (Multiset.mem_of_le hle huw)
  acyclic := h.acyclic.anti (relGraphAll_mono fun _ he ↦ Multiset.mem_of_le hle he)

/-- Deleting an edge `(w, u)` from a polyforest deletes the corresponding undirected edge from
`relGraphAll`. -/
lemma relGraphAll_erase {L : Type v} [DecidableEq L] {R : Multiset (L × L)} (h : IsPolyforest R)
    {w u : L} (he : (w, u) ∈ R) :
    relGraphAll (R.erase (w, u)) = (relGraphAll R).deleteEdges {s(w, u)} := by
  ext x y
  simp only [relGraphAll_adj, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff,
    not_or, not_and]
  constructor
  · rintro ⟨hxy, hmem | hmem⟩
    · refine ⟨⟨hxy, Or.inl (Multiset.mem_of_mem_erase hmem)⟩, ?_, ?_⟩
      · rintro rfl rfl; exact ((Multiset.Nodup.mem_erase_iff h.nodup).mp hmem).1 rfl
      · rintro rfl rfl; exact h.asym _ _ he (Multiset.mem_of_mem_erase hmem)
    · refine ⟨⟨hxy, Or.inr (Multiset.mem_of_mem_erase hmem)⟩, ?_, ?_⟩
      · rintro rfl rfl; exact h.asym _ _ he (Multiset.mem_of_mem_erase hmem)
      · rintro rfl rfl; exact ((Multiset.Nodup.mem_erase_iff h.nodup).mp hmem).1 rfl
  · rintro ⟨⟨hxy, hmem | hmem⟩, hne₁, hne₂⟩
    · refine ⟨hxy, Or.inl ((Multiset.Nodup.mem_erase_iff h.nodup).mpr ⟨?_, hmem⟩)⟩
      intro heq; cases heq; exact hne₁ rfl rfl
    · refine ⟨hxy, Or.inr ((Multiset.Nodup.mem_erase_iff h.nodup).mpr ⟨?_, hmem⟩)⟩
      intro heq; cases heq; exact hne₂ rfl rfl

/-- Removing an edge `(w, u)` from a polyforest disconnects `w` and `u`. -/
lemma not_reachable_erase {L : Type v} [DecidableEq L] {R : Multiset (L × L)} (h : IsPolyforest R)
    {w u : L} (he : (w, u) ∈ R) :
    ¬ (relGraphAll (R.erase (w, u))).Reachable w u := by
  have hwu : w ≠ u := fun heq ↦ h.irrefl w (heq ▸ he)
  have hbr : (relGraphAll R).IsBridge s(w, u) :=
    SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp h.acyclic ⟨hwu, Or.inl he⟩
  rw [SimpleGraph.isBridge_iff, ← h.relGraphAll_erase he] at hbr
  exact hbr

end IsPolyforest

namespace LKtSeq

/-- A labeled sequent $\Lambda = \mathcal{R} \Rightarrow \Gamma$ is a *labeled polytree sequent*
(Section 3.3 of Lyon et al.) iff `Λ.rel` has no self-loops, duplicate edges, or antiparallel
edges, and either `Λ.rel = 0` with all labeled formulas sharing a common label, or `Λ.rel ≠ 0`
with `Λ.relGraph.IsTree` and every formula label occurring in `Λ.rel`. -/
structure IsPolytree {P : Type u} {L : Type v} (Λ : LKtSeq P L) : Prop where
  /-- No self-loops `(w, w)` occur in `Λ.rel`. -/
  irrefl : ∀ w : L, (w, w) ∉ Λ.rel
  /-- No duplicate relational atoms occur in `Λ.rel`. -/
  nodup : Λ.rel.Nodup
  /-- No antiparallel edges occur in `Λ.rel`. -/
  asym : ∀ w u : L, (w, u) ∈ Λ.rel → (u, w) ∉ Λ.rel
  /-- Either `Λ.rel = 0` and all formulas share one label, or `Λ.rel ≠ 0`, `Λ.relGraph` is a
  tree, and every formula label occurs in `Λ.rel`. -/
  treeOrFlat :
    (Λ.rel = 0 ∧ ∀ lf₁ ∈ Λ.forms, ∀ lf₂ ∈ Λ.forms, lf₁.1 = lf₂.1) ∨
    (Λ.rel ≠ 0 ∧ Λ.relGraph.IsTree ∧ ∀ lf ∈ Λ.forms, lf.1 ∈ Λ.relLabels)

namespace IsPolytree

/-- Every labeled polytree sequent has an underlying polyforest of relational atoms. -/
lemma toPolyforest {P : Type u} {L : Type v} {Λ : LKtSeq P L} (h : Λ.IsPolytree) :
    IsPolyforest Λ.rel where
  irrefl := h.irrefl
  nodup := h.nodup
  asym := h.asym
  acyclic := by
    rcases h.treeOrFlat with ⟨h0, _⟩ | ⟨_, htree, _⟩
    · rw [h0, relGraphAll_zero]; exact SimpleGraph.isAcyclic_bot
    · exact relGraphAll_isAcyclic_iff.mpr htree.isAcyclic

/-- Every singleton formula sequent $\emptyset \Rightarrow w : A$ is a labeled polytree sequent. -/
lemma singleton {P : Type u} {L : Type v} (w : L) (A : KtFormula P) :
    (⟨0, {(w, A)}⟩ : LKtSeq P L).IsPolytree where
  irrefl _ := Multiset.notMem_zero _
  nodup := Multiset.nodup_zero
  asym _ _ h := absurd h (Multiset.notMem_zero _)
  treeOrFlat := Or.inl ⟨rfl, fun lf₁ h₁ lf₂ h₂ ↦ by
    rw [Multiset.mem_singleton] at h₁ h₂; rw [h₁, h₂]⟩

/-- When `Λ.rel ≠ 0` and `Λ` is a polytree, `Λ.activeLabels` equals `Λ.relLabels`. -/
lemma activeLabels_eq_relLabels {P : Type u} {L : Type v} {Λ : LKtSeq P L} (h : Λ.IsPolytree)
    (hne : Λ.rel ≠ 0) : Λ.activeLabels = Λ.relLabels := by
  rcases h.treeOrFlat with ⟨h0, _⟩ | ⟨_, _, hforms⟩
  · exact absurd h0 hne
  · ext w
    simp only [mem_activeLabels_iff, occursIn_iff, mem_relLabels_iff]
    exact ⟨fun hw ↦ hw.elim id fun ⟨A, hA⟩ ↦ mem_relLabels_iff.mp (hforms (w, A) hA), Or.inl⟩

/-- When `Λ.rel = 0` and `Λ` is a polytree, any two active labels of `Λ` coincide. -/
lemma eq_of_rel_zero {P : Type u} {L : Type v} {Λ : LKtSeq P L} (h : Λ.IsPolytree)
    (h0 : Λ.rel = 0) {w u : L} (hw : w ∈ Λ.activeLabels) (hu : u ∈ Λ.activeLabels) : w = u := by
  rcases h.treeOrFlat with ⟨_, hsame⟩ | ⟨hne, _⟩
  · rw [mem_activeLabels_iff, occursIn_iff] at hw hu
    rcases hw with ⟨x, hx | hx⟩ | ⟨A, hA⟩
    · exact absurd (h0 ▸ hx) (Multiset.notMem_zero _)
    · exact absurd (h0 ▸ hx) (Multiset.notMem_zero _)
    · rcases hu with ⟨y, hy | hy⟩ | ⟨B, hB⟩
      · exact absurd (h0 ▸ hy) (Multiset.notMem_zero _)
      · exact absurd (h0 ▸ hy) (Multiset.notMem_zero _)
      · exact hsame (w, A) hA (u, B) hB
  · exact absurd h0 hne

/-- Replacing formulas while keeping `R` fixed preserves `IsPolytree` when the flat and
relational label-coverage conditions hold. -/
lemma of_same_rel {P : Type u} {L : Type v} {R : Multiset (L × L)}
    {Γ₁ Γ₂ : Multiset (L × KtFormula P)} (h : (⟨R, Γ₁⟩ : LKtSeq P L).IsPolytree)
    (hflat : R = 0 → ∀ lf₁ ∈ Γ₂, ∀ lf₂ ∈ Γ₂, lf₁.1 = lf₂.1)
    (hforms : R ≠ 0 → ∀ lf ∈ Γ₂, lf.1 ∈ (⟨R, Γ₁⟩ : LKtSeq P L).relLabels) :
    (⟨R, Γ₂⟩ : LKtSeq P L).IsPolytree where
  irrefl := h.irrefl
  nodup := h.nodup
  asym := h.asym
  treeOrFlat := by
    rcases h.treeOrFlat with ⟨h0, _⟩ | ⟨hne, htree, _⟩
    · exact Or.inl ⟨h0, hflat h0⟩
    · exact Or.inr ⟨hne, htree, hforms hne⟩

/-- Bottom-up preservation of `IsPolytree` when adding a fresh leaf edge `(w, u)` or `(u, w)`
and replacing `(w, B)` with `(u, A)`, as in the `(□)` and `(■)` rules of $\mathsf{L(Kt)}$. -/
lemma add_fresh_leaf {P : Type u} {L : Type v} {R : Multiset (L × L)}
    {Γ : Multiset (L × KtFormula P)} {w u : L} {A B : KtFormula P}
    (hpoly : (⟨R, (w, B) ::ₘ Γ⟩ : LKtSeq P L).IsPolytree)
    (hfresh : u ∉ (⟨R, (w, B) ::ₘ Γ⟩ : LKtSeq P L).activeLabels)
    {e : L × L} (he : e = (w, u) ∨ e = (u, w)) :
    (⟨e ::ₘ R, (u, A) ::ₘ Γ⟩ : LKtSeq P L).IsPolytree := by
  let Λ : LKtSeq P L := ⟨R, (w, B) ::ₘ Γ⟩
  let Λ' : LKtSeq P L := ⟨e ::ₘ R, (u, A) ::ₘ Γ⟩
  have huw : u ≠ w := fun h ↦ by
    subst h; exact hfresh (mem_activeLabels_of_mem_forms (Multiset.mem_cons_self _ _))
  have hisol : ∀ y : L, (u, y) ∉ R ∧ (y, u) ∉ R := fun y ↦
    ⟨fun h ↦ hfresh (mem_activeLabels_of_mem_rel_left h),
     fun h ↦ hfresh (mem_activeLabels_of_mem_rel_right h)⟩
  have hrel_ne : Λ'.rel ≠ 0 := Multiset.cons_ne_zero
  have he_ne : e.1 ≠ e.2 := by rcases he with rfl | rfl <;> [exact huw.symm; exact huw]
  have he_notMem : e ∉ R := by rcases he with rfl | rfl <;> [exact (hisol w).2; exact (hisol w).1]
  have he_swap : (e.2, e.1) ∉ R := by
    rcases he with rfl | rfl <;> [exact (hisol w).1; exact (hisol w).2]
  have hw_mem : w ∈ Λ'.relLabels := by
    rw [mem_relLabels_iff]; rcases he with rfl | rfl
    · exact ⟨u, Or.inl (Multiset.mem_cons_self _ _)⟩
    · exact ⟨u, Or.inr (Multiset.mem_cons_self _ _)⟩
  have hu_mem : u ∈ Λ'.relLabels := by
    rw [mem_relLabels_iff]; rcases he with rfl | rfl
    · exact ⟨w, Or.inr (Multiset.mem_cons_self _ _)⟩
    · exact ⟨w, Or.inl (Multiset.mem_cons_self _ _)⟩
  have hrel_sub : Λ.relLabels ⊆ Λ'.relLabels := fun x hx ↦ by
    rw [mem_relLabels_iff] at hx ⊢
    obtain ⟨y, hy | hy⟩ := hx
    · exact ⟨y, Or.inl (Multiset.mem_cons_of_mem hy)⟩
    · exact ⟨y, Or.inr (Multiset.mem_cons_of_mem hy)⟩
  have hacyc_all : (relGraphAll Λ'.rel).IsAcyclic := by
    rw [show relGraphAll Λ'.rel = relGraphAll R ⊔ SimpleGraph.edge e.1 e.2 from
      relGraphAll_cons_eq_sup he_ne R]
    refine hpoly.toPolyforest.acyclic.sup_edge_of_not_reachable fun hreach ↦ ?_
    rcases he with rfl | rfl
    · exact huw.symm (reachable_eq_of_isolated hisol hreach.symm)
    · exact huw.symm (reachable_eq_of_isolated hisol hreach)
  have hconn : Λ'.relGraph.Connected := by
    have : Nonempty {z : L // z ∈ Λ'.relLabels} := ⟨⟨w, hw_mem⟩⟩
    have hreach_w : ∀ x : {z : L // z ∈ Λ'.relLabels}, Λ'.relGraph.Reachable ⟨w, hw_mem⟩ x := by
      rintro ⟨x, hx⟩
      by_cases hxu : x = u
      · subst hxu
        refine SimpleGraph.Adj.reachable ⟨huw.symm, ?_⟩
        rcases he with rfl | rfl
        · exact Or.inl (Multiset.mem_cons_self _ _)
        · exact Or.inr (Multiset.mem_cons_self _ _)
      · by_cases hxw : x = w
        · subst hxw; exact SimpleGraph.Reachable.refl _
        · have hxR : x ∈ Λ.relLabels := by
            rw [mem_relLabels_iff] at hx ⊢
            obtain ⟨y, hy | hy⟩ := hx <;> rw [Multiset.mem_cons] at hy
            · rcases hy with hy | hy
              · rcases he with rfl | rfl
                · exact absurd (congrArg Prod.fst hy) hxw
                · exact absurd (congrArg Prod.fst hy) hxu
              · exact ⟨y, Or.inl hy⟩
            · rcases hy with hy | hy
              · rcases he with rfl | rfl
                · exact absurd (congrArg Prod.snd hy) hxu
                · exact absurd (congrArg Prod.snd hy) hxw
              · exact ⟨y, Or.inr hy⟩
          rcases hpoly.treeOrFlat with ⟨h0, _⟩ | ⟨_, htree, hforms⟩
          · have hE : Λ.relLabels = ∅ := relLabels_eq_empty_iff.mpr h0
            rw [hE] at hxR; exact absurd hxR (Finset.notMem_empty x)
          · have hwR : w ∈ Λ.relLabels := hforms (w, B) (Multiset.mem_cons_self _ _)
            obtain ⟨p⟩ := htree.connected ⟨w, hwR⟩ ⟨x, hxR⟩
            let f : Λ.relGraph →g Λ'.relGraph :=
              ⟨fun z ↦ ⟨z.1, hrel_sub z.2⟩,
               fun hab ↦ ⟨hab.1, hab.2.imp Multiset.mem_cons_of_mem Multiset.mem_cons_of_mem⟩⟩
            exact ⟨p.map f⟩
    exact SimpleGraph.Connected.mk fun a b ↦ (hreach_w a).symm.trans (hreach_w b)
  refine ⟨?_, Multiset.nodup_cons.mpr ⟨he_notMem, hpoly.nodup⟩, ?_,
    Or.inr ⟨hrel_ne, ⟨hconn, relGraphAll_isAcyclic_iff.mp hacyc_all⟩, ?_⟩⟩
  · intro x hx; rw [Multiset.mem_cons] at hx
    rcases hx with hx | hx
    · exact he_ne (by rw [← hx])
    · exact hpoly.irrefl x hx
  · intro x y hxy hyx; rw [Multiset.mem_cons] at hxy hyx
    rcases hxy with hxy | hxy <;> rcases hyx with hyx | hyx
    · have : x = y := (Prod.mk.inj (hxy.trans hyx.symm)).1
      exact he_ne (by rw [← hxy, this])
    · exact he_swap (by rw [← hxy]; exact hyx)
    · exact he_swap (by rw [← hyx]; exact hxy)
    · exact hpoly.asym x y hxy hyx
  · intro lf hlf; rw [Multiset.mem_cons] at hlf
    rcases hlf with rfl | hlfΓ
    · exact hu_mem
    · rcases hpoly.treeOrFlat with ⟨_, hsame⟩ | ⟨_, _, hforms⟩
      · rw [hsame lf (Multiset.mem_cons_of_mem hlfΓ) (w, B) (Multiset.mem_cons_self _ _)]
        exact hw_mem
      · exact hrel_sub (hforms lf (Multiset.mem_cons_of_mem hlfΓ))

end IsPolytree

end LKtSeq

/-! ### Lemma `lem:lab-polytree-deriv`: Every $\mathsf{L(Kt)}$ Derivation of a Polytree is a
Polytree Derivation -/

namespace LKtDeriv

/-- A derivation in $\mathsf{L(Kt)}$ is a *labeled polytree derivation* iff every labeled sequent
occurring anywhere in the derivation tree is a labeled polytree sequent. -/
def IsPolytreeDeriv {P : Type u} {L : Type v} : {Λ : LKtSeq P L} → LKtDeriv Λ → Prop
  | _, .id R Γ w p => (⟨R, (w, .posAtom p) ::ₘ (w, .negAtom p) ::ₘ Γ⟩ : LKtSeq P L).IsPolytree
  | _, .or R Γ w A B d => (⟨R, (w, .or A B) ::ₘ Γ⟩ : LKtSeq P L).IsPolytree ∧ IsPolytreeDeriv d
  | _, .and R Γ w A B d₁ d₂ =>
      (⟨R, (w, .and A B) ::ₘ Γ⟩ : LKtSeq P L).IsPolytree ∧
        IsPolytreeDeriv d₁ ∧ IsPolytreeDeriv d₂
  | _, .dia R Γ w u A d =>
      (⟨(w, u) ::ₘ R, (w, .dia A) ::ₘ Γ⟩ : LKtSeq P L).IsPolytree ∧ IsPolytreeDeriv d
  | _, .pastDia R Γ w u A d =>
      (⟨(u, w) ::ₘ R, (w, .pastDia A) ::ₘ Γ⟩ : LKtSeq P L).IsPolytree ∧ IsPolytreeDeriv d
  | _, .box R Γ w _ A _ d =>
      (⟨R, (w, .box A) ::ₘ Γ⟩ : LKtSeq P L).IsPolytree ∧ IsPolytreeDeriv d
  | _, .pastBox R Γ w _ A _ d =>
      (⟨R, (w, .pastBox A) ::ₘ Γ⟩ : LKtSeq P L).IsPolytree ∧ IsPolytreeDeriv d

/-- The root sequent of any labeled polytree derivation is a labeled polytree sequent. -/
lemma IsPolytreeDeriv.root {P : Type u} {L : Type v} {Λ : LKtSeq P L} {d : LKtDeriv Λ}
    (h : d.IsPolytreeDeriv) : Λ.IsPolytree := by
  cases d with
  | id => exact h
  | or | and | dia | pastDia | box | pastBox => exact h.1

private lemma isPolytree_replace_at {P : Type u} {L : Type v} {R : Multiset (L × L)}
    {Γ : Multiset (L × KtFormula P)} {w : L} {B : KtFormula P}
    (hpoly : (⟨R, (w, B) ::ₘ Γ⟩ : LKtSeq P L).IsPolytree)
    {Δ : Multiset (L × KtFormula P)} (hΔ : ∀ lf ∈ Δ, lf.1 = w) :
    (⟨R, Δ + Γ⟩ : LKtSeq P L).IsPolytree := by
  refine hpoly.of_same_rel (fun h0 lf₁ h₁ lf₂ h₂ ↦ ?_) (fun hne lf hlf ↦ ?_)
  · rcases hpoly.treeOrFlat with ⟨_, hsame⟩ | ⟨hRne, _⟩
    · have hlab : ∀ lf ∈ Δ + Γ, lf.1 = w := fun lf hlf ↦ by
        rcases Multiset.mem_add.mp hlf with h | h
        · exact hΔ lf h
        · exact hsame lf (Multiset.mem_cons_of_mem h) (w, B) (Multiset.mem_cons_self _ _)
      rw [hlab lf₁ h₁, hlab lf₂ h₂]
    · exact absurd h0 hRne
  · rcases hpoly.treeOrFlat with ⟨h0, _⟩ | ⟨_, _, hforms⟩
    · exact absurd h0 hne
    · rcases Multiset.mem_add.mp hlf with h | h
      · rw [hΔ lf h]; exact hforms (w, B) (Multiset.mem_cons_self _ _)
      · exact hforms lf (Multiset.mem_cons_of_mem h)

/-- Every $\mathsf{L(Kt)}$ derivation whose conclusion is a labeled polytree sequent is a
labeled polytree derivation. -/
theorem isPolytreeDeriv_of_isPolytree {P : Type u} {L : Type v} {Λ : LKtSeq P L}
    (hpoly : Λ.IsPolytree) (d : LKtDeriv Λ) : d.IsPolytreeDeriv := by
  induction d with
  | id R Γ w p => exact hpoly
  | or R Γ w A B _ ih =>
    refine ⟨hpoly, ih ?_⟩
    have h := isPolytree_replace_at hpoly (Δ := {(w, A), (w, B)}) (by simp)
    simpa [Multiset.cons_add] using h
  | and R Γ w A B _ _ ih₁ ih₂ =>
    have hprem : ∀ C : KtFormula P, (⟨R, (w, C) ::ₘ Γ⟩ : LKtSeq P L).IsPolytree := fun C ↦ by
      simpa [Multiset.singleton_add] using isPolytree_replace_at hpoly (Δ := {(w, C)}) (by simp)
    exact ⟨hpoly, ih₁ (hprem A), ih₂ (hprem B)⟩
  | dia R Γ w u A _ ih =>
    refine ⟨hpoly, ih ?_⟩
    refine hpoly.of_same_rel (fun h0 ↦ absurd h0 Multiset.cons_ne_zero) (fun hne lf hlf ↦ ?_)
    rcases hpoly.treeOrFlat with ⟨h0, _⟩ | ⟨_, _, hforms⟩
    · exact absurd h0 hne
    · simp only [Multiset.mem_cons] at hlf
      rcases hlf with rfl | rfl | hΓ
      · exact hforms (w, .dia A) (Multiset.mem_cons_self _ _)
      · exact LKtSeq.mem_relLabels_iff.mpr ⟨w, Or.inr (Multiset.mem_cons_self _ _)⟩
      · exact hforms lf (Multiset.mem_cons_of_mem hΓ)
  | pastDia R Γ w u A _ ih =>
    refine ⟨hpoly, ih ?_⟩
    refine hpoly.of_same_rel (fun h0 ↦ absurd h0 Multiset.cons_ne_zero) (fun hne lf hlf ↦ ?_)
    rcases hpoly.treeOrFlat with ⟨h0, _⟩ | ⟨_, _, hforms⟩
    · exact absurd h0 hne
    · simp only [Multiset.mem_cons] at hlf
      rcases hlf with rfl | rfl | hΓ
      · exact hforms (w, .pastDia A) (Multiset.mem_cons_self _ _)
      · exact LKtSeq.mem_relLabels_iff.mpr ⟨w, Or.inl (Multiset.mem_cons_self _ _)⟩
      · exact hforms lf (Multiset.mem_cons_of_mem hΓ)
  | box R Γ w u A hfresh _ ih =>
    exact ⟨hpoly, ih (hpoly.add_fresh_leaf hfresh (Or.inl rfl))⟩
  | pastBox R Γ w u A hfresh _ ih =>
    exact ⟨hpoly, ih (hpoly.add_fresh_leaf hfresh (Or.inr rfl))⟩

/-- Lemma `lem:lab-polytree-deriv`: every $\mathsf{L(Kt)}$ derivation of a single-formula sequent
$\emptyset \Rightarrow w : A$ is a labeled polytree derivation. -/
theorem isPolytreeDeriv_formula {P : Type u} {L : Type v} {w : L} {A : KtFormula P}
    (d : LKtDeriv (⟨0, {(w, A)}⟩ : LKtSeq P L)) : d.IsPolytreeDeriv :=
  isPolytreeDeriv_of_isPolytree (LKtSeq.IsPolytree.singleton w A) d

end LKtDeriv

end Polytree

/-! ### Sub-Polytrees and the Translation $\mathsf{D}$ (`ldkt`) -/

section TranslationDef

/-- Remove all relational atoms incident to `v` from `R`. -/
noncomputable def eraseIncident {L : Type v} (R : Multiset (L × L)) (v : L) : Multiset (L × L) :=
  have := Classical.decEq L
  R.filter fun e ↦ e.1 ≠ v ∧ e.2 ≠ v

/-- Multiset of forward neighbors `x ≠ v` with `(v, x) ∈ R`. -/
noncomputable def fwdNeighbors {L : Type v} (R : Multiset (L × L)) (v : L) : Multiset L :=
  have := Classical.decEq L
  (R.filter fun e ↦ e.1 = v ∧ e.2 ≠ v).map Prod.snd

/-- Multiset of backward neighbors `y ≠ v` with `(y, v) ∈ R`. -/
noncomputable def bwdNeighbors {L : Type v} (R : Multiset (L × L)) (v : L) : Multiset L :=
  have := Classical.decEq L
  (R.filter fun e ↦ e.2 = v ∧ e.1 ≠ v).map Prod.fst

@[simp]
lemma mem_eraseIncident_iff {L : Type v} {R : Multiset (L × L)} {v : L} {e : L × L} :
    e ∈ eraseIncident R v ↔ e ∈ R ∧ e.1 ≠ v ∧ e.2 ≠ v := by
  classical
  simp [eraseIncident]

@[simp]
lemma mem_fwdNeighbors_iff {L : Type v} {R : Multiset (L × L)} {v x : L} :
    x ∈ fwdNeighbors R v ↔ (v, x) ∈ R ∧ x ≠ v := by
  classical
  simp only [fwdNeighbors, Multiset.mem_map, Multiset.mem_filter, Prod.exists]
  exact ⟨fun ⟨_, _, ⟨hab, rfl, hne⟩, rfl⟩ ↦ ⟨hab, hne⟩,
    fun ⟨hvx, hne⟩ ↦ ⟨v, x, ⟨hvx, rfl, hne⟩, rfl⟩⟩

@[simp]
lemma mem_bwdNeighbors_iff {L : Type v} {R : Multiset (L × L)} {v y : L} :
    y ∈ bwdNeighbors R v ↔ (y, v) ∈ R ∧ y ≠ v := by
  classical
  simp only [bwdNeighbors, Multiset.mem_map, Multiset.mem_filter, Prod.exists]
  exact ⟨fun ⟨_, _, ⟨hab, rfl, hne⟩, rfl⟩ ↦ ⟨hab, hne⟩,
    fun ⟨hyv, hne⟩ ↦ ⟨y, v, ⟨hyv, rfl, hne⟩, rfl⟩⟩

/-- `eraseIncident R v` is a submultiset of `R`. -/
lemma eraseIncident_le {L : Type v} (R : Multiset (L × L)) (v : L) : eraseIncident R v ≤ R := by
  classical
  exact Multiset.filter_le _ R

/-- Forward neighbors of `v` in a nodup relational multiset have no duplicates. -/
lemma fwdNeighbors_nodup {L : Type v} {R : Multiset (L × L)} (hnd : R.Nodup) (v : L) :
    (fwdNeighbors R v).Nodup := by
  classical
  refine Multiset.Nodup.map_on (fun e₁ he₁ e₂ he₂ heq ↦ ?_) (Multiset.Nodup.filter _ hnd)
  rw [Multiset.mem_filter] at he₁ he₂
  exact Prod.ext (he₁.2.1.trans he₂.2.1.symm) heq

/-- Backward neighbors of `v` in a nodup relational multiset have no duplicates. -/
lemma bwdNeighbors_nodup {L : Type v} {R : Multiset (L × L)} (hnd : R.Nodup) (v : L) :
    (bwdNeighbors R v).Nodup := by
  classical
  refine Multiset.Nodup.map_on (fun e₁ he₁ e₂ he₂ heq ↦ ?_) (Multiset.Nodup.filter _ hnd)
  rw [Multiset.mem_filter] at he₁ he₂
  exact Prod.ext heq (he₁.2.1.trans he₂.2.1.symm)

namespace LKtSeq

/-- Sub-sequent relation $\Lambda' \subseteq \Lambda$ (Definition `def:lab-dis-trans`): there
exists a labeled polytree sequent $\Lambda''$ with $\Lambda = \Lambda' \odot \Lambda''$. -/
def SubSeq {P : Type u} {L : Type v} (Λ' Λ : LKtSeq P L) : Prop :=
  ∃ Λ'' : LKtSeq P L, Λ''.IsPolytree ∧ Λ = Λ'.seqComp Λ''

/-- Definitional characterization of `LKtSeq.SubSeq`. -/
lemma subSeq_iff {P : Type u} {L : Type v} {Λ' Λ : LKtSeq P L} :
    Λ'.SubSeq Λ ↔ ∃ Λ'' : LKtSeq P L, Λ''.IsPolytree ∧ Λ = Λ'.seqComp Λ'' := Iff.rfl

/-- The sub-polytree $\Lambda_x$ obtained from a polytree $\Lambda$ by deleting edges incident to
parent `v` and keeping the connected component of neighbor `x`. -/
noncomputable def subPolytree {P : Type u} {L : Type v} (Λ : LKtSeq P L) (v x : L) : LKtSeq P L :=
  have := Classical.decPred fun z : L ↦ (relGraphAll (eraseIncident Λ.rel v)).Reachable x z
  ⟨(eraseIncident Λ.rel v).filter fun e ↦ (relGraphAll (eraseIncident Λ.rel v)).Reachable x e.1,
   Λ.forms.filter fun lf ↦ (relGraphAll (eraseIncident Λ.rel v)).Reachable x lf.1⟩

/-- The sub-polytree $\Lambda_x$ preserves all formulas at its root `x`. -/
lemma subPolytree_formsAt_self {P : Type u} {L : Type v} (Λ : LKtSeq P L) (v x : L) :
    (Λ.subPolytree v x).formsAt x = Λ.formsAt x := by
  classical
  rw [subPolytree, formsAt_filter_fst]
  simp only [SimpleGraph.Reachable.refl, ↓reduceIte]
  rfl

/-- For any polytree `Λ` and edge between `v` and `x`, `Λ.subPolytree v x` is a labeled polytree
sequent. -/
theorem subPolytree_isPolytree {P : Type u} {L : Type v} {Λ : LKtSeq P L} (hpoly : Λ.IsPolytree)
    {v x : L} (hedge : (v, x) ∈ Λ.rel ∨ (x, v) ∈ Λ.rel) :
    (Λ.subPolytree v x).IsPolytree := by
  classical
  let Rcut := eraseIncident Λ.rel v
  let inComp : L → Prop := fun z ↦ (relGraphAll Rcut).Reachable x z
  have hpf_cut : IsPolyforest Rcut := hpoly.toPolyforest.of_le (eraseIncident_le Λ.rel v)
  have hpf : IsPolyforest (Λ.subPolytree v x).rel :=
    hpoly.toPolyforest.of_le ((Multiset.filter_le _ Rcut).trans (eraseIncident_le Λ.rel v))
  have hmem_sub : ∀ {e : L × L}, e ∈ (Λ.subPolytree v x).rel ↔ e ∈ Rcut ∧ inComp e.1 := fun {e} ↦ by
    simp [subPolytree, Rcut, inComp]
  have hP_edge : ∀ {a b : L}, (a, b) ∈ Rcut → (inComp a ↔ inComp b) := fun {a b} hab ↦ by
    have hadj : (relGraphAll Rcut).Adj a b := ⟨fun h ↦ hpf_cut.irrefl a (h ▸ hab), Or.inl hab⟩
    exact ⟨fun ha ↦ ha.trans hadj.reachable, fun hb ↦ hb.trans hadj.symm.reachable⟩
  have hinc_of_adj : ∀ {z y : L}, inComp z → (relGraphAll Rcut).Adj z y →
      z ∈ (Λ.subPolytree v x).relLabels := fun {z y} hz hadj ↦ by
    rcases hadj.2 with hzy | hyz
    · exact mem_relLabels_iff.mpr ⟨y, Or.inl (hmem_sub.mpr ⟨hzy, hz⟩)⟩
    · exact mem_relLabels_iff.mpr ⟨y, Or.inr (hmem_sub.mpr ⟨hyz, (hP_edge hyz).mpr hz⟩)⟩
  refine ⟨hpf.irrefl, hpf.nodup, hpf.asym, ?_⟩
  by_cases h0 : (Λ.subPolytree v x).rel = 0
  · refine Or.inl ⟨h0, ?_⟩
    have huniq : ∀ z : L, inComp z → z = x := fun z hz ↦ by
      by_contra hzx
      have ⟨p⟩ := hz
      obtain ⟨y, hadj⟩ := exists_adj_end_of_ne p (Ne.symm hzx)
      have hz_mem := hinc_of_adj hz hadj
      rw [relLabels_eq_empty_iff.mpr h0] at hz_mem
      exact Finset.notMem_empty z hz_mem
    intro lf₁ h₁ lf₂ h₂
    simp only [subPolytree, Multiset.mem_filter] at h₁ h₂
    rw [huniq lf₁.1 h₁.2, huniq lf₂.1 h₂.2]
  · have hrel_iff : ∀ z : L, z ∈ (Λ.subPolytree v x).relLabels ↔ inComp z := fun z ↦ by
      constructor
      · intro hz; rw [mem_relLabels_iff] at hz; obtain ⟨y, hy | hy⟩ := hz
        · exact (hmem_sub.mp hy).2
        · exact (hP_edge (hmem_sub.mp hy).1).mp (hmem_sub.mp hy).2
      · intro hz
        by_cases hzx : z = x
        · subst hzx
          obtain ⟨e, he⟩ := Multiset.exists_mem_of_ne_zero h0
          obtain ⟨p⟩ := (hmem_sub.mp he).2
          cases p with
          | nil => exact mem_relLabels_iff.mpr ⟨e.2, Or.inl he⟩
          | @cons _ y _ hadj _ => exact hinc_of_adj (SimpleGraph.Reachable.refl _) hadj
        · have ⟨p⟩ := hz
          obtain ⟨y, hadj⟩ := exists_adj_end_of_ne p (Ne.symm hzx)
          exact hinc_of_adj hz hadj
    have hx_mem : x ∈ (Λ.subPolytree v x).relLabels :=
      (hrel_iff x).mpr (SimpleGraph.Reachable.refl x)
    have : Nonempty {w : L // w ∈ (Λ.subPolytree v x).relLabels} := ⟨⟨x, hx_mem⟩⟩
    have hreach_x : ∀ z : {w : L // w ∈ (Λ.subPolytree v x).relLabels},
        (Λ.subPolytree v x).relGraph.Reachable ⟨x, hx_mem⟩ z := by
      rintro ⟨z, hz⟩
      obtain ⟨p⟩ := (hrel_iff z).mp hz
      have hwalk : ∀ {a b : L} (q : (relGraphAll Rcut).Walk a b),
          inComp a → (relGraphAll (Λ.subPolytree v x).rel).Reachable a b := by
        intro a b q hPa
        induction q with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons a c _ hadj _ ih =>
          have hPc : inComp c := hPa.trans hadj.reachable
          have hstep : (relGraphAll (Λ.subPolytree v x).rel).Adj a c :=
            ⟨hadj.1, hadj.2.imp (fun h ↦ hmem_sub.mpr ⟨h, hPa⟩) (fun h ↦ hmem_sub.mpr ⟨h, hPc⟩)⟩
          exact hstep.reachable.trans (ih hPc)
      obtain ⟨q⟩ := hwalk p (SimpleGraph.Reachable.refl x)
      exact ⟨liftWalk (Λ.subPolytree v x) q hx_mem hz⟩
    refine Or.inr ⟨h0, ⟨SimpleGraph.Connected.mk fun a b ↦ (hreach_x a).symm.trans (hreach_x b),
      relGraphAll_isAcyclic_iff.mp hpf.acyclic⟩, fun lf hlf ↦ ?_⟩
    simp only [subPolytree, Multiset.mem_filter] at hlf
    exact (hrel_iff lf.1).mpr hlf.2

private lemma walk_avoiding_mem_cut {P : Type u} {L : Type v} {Λ : LKtSeq P L} {v : L}
    {a b : {w : L // w ∈ Λ.relLabels}} (r : Λ.relGraph.Walk a b)
    (hnv : ∀ y ∈ r.support, y.1 ≠ v) :
    (relGraphAll (eraseIncident Λ.rel v)).Reachable a.1 b.1 := by
  induction r with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons s d _ hadj _ ih =>
    have hs' : s.1 ≠ v := hnv s (by simp)
    have hd' : d.1 ≠ v := hnv d (by simp)
    have hadj_c : (relGraphAll (eraseIncident Λ.rel v)).Adj s.1 d.1 :=
      ⟨hadj.1, hadj.2.imp (fun h ↦ mem_eraseIncident_iff.mpr ⟨h, hs', hd'⟩)
        (fun h ↦ mem_eraseIncident_iff.mpr ⟨h, hd', hs'⟩)⟩
    exact hadj_c.reachable.trans (ih fun y hy ↦ hnv y (List.mem_cons_of_mem _ hy))

/-- For any polytree `Λ` and edge between `v` and `x`, `Λ.subPolytree v x` is a sub-polytree of
`Λ` in the sense of `SubSeq`. -/
theorem subPolytree_subSeq {P : Type u} {L : Type v} {Λ : LKtSeq P L} (hpoly : Λ.IsPolytree)
    {v x : L} (hedge : (v, x) ∈ Λ.rel ∨ (x, v) ∈ Λ.rel) :
    (Λ.subPolytree v x).SubSeq Λ := by
  classical
  let Rcut := eraseIncident Λ.rel v
  let inComp : L → Prop := fun z ↦ (relGraphAll Rcut).Reachable x z
  let predE : L × L → Prop := fun e ↦ inComp e.1 ∧ (e.1 ≠ v ∧ e.2 ≠ v)
  let Λrem : LKtSeq P L :=
    ⟨Λ.rel.filter (fun e ↦ ¬ predE e), Λ.forms.filter (fun lf ↦ ¬ inComp lf.1)⟩
  have hcomp : Λ = (Λ.subPolytree v x).seqComp Λrem := by
    ext : 1
    · change Λ.rel = (Rcut.filter fun e ↦ inComp e.1) + Λ.rel.filter (fun e ↦ ¬ predE e)
      have hfilt : (Rcut.filter fun e ↦ inComp e.1) = Λ.rel.filter predE := by
        simp [Rcut, eraseIncident, predE, Multiset.filter_filter]
      rw [hfilt, Multiset.filter_add_not]
    · exact (Multiset.filter_add_not _ _).symm
  have hpf := hpoly.toPolyforest
  have hpf_rem : IsPolyforest Λrem.rel := hpf.of_le (Multiset.filter_le _ _)
  have hvx_ne : v ≠ x := by rcases hedge with h | h <;> exact fun heq ↦ hpf.irrefl v (heq ▸ h)
  have hnotPv : ¬ inComp v := fun hpv ↦
    hvx_ne.symm (reachable_eq_of_isolated (fun y ↦ by simp [Rcut, eraseIncident]) hpv.symm)
  have hnot_reach_erase : ∀ {a : L}, ((v, a) ∈ Λ.rel ∨ (a, v) ∈ Λ.rel) → inComp a → a = x := by
    intro a ha hPa; by_contra hax
    have hva_ne : v ≠ a := by rcases ha with h | h <;> exact fun heq ↦ hpf.irrefl v (heq ▸ h)
    have hme {e₁ e₂ : L × L} := Multiset.Nodup.mem_erase_iff (a := e₁) (b := e₂) hpf.nodup
    rcases hedge with hvx | hxv
    · have hcut_le : ∀ e ∈ Rcut, e ∈ Λ.rel.erase (v, x) := fun e he ↦
        hme.mpr ⟨fun h ↦ (mem_eraseIncident_iff.mp he).2.1 (congrArg Prod.fst h),
          (mem_eraseIncident_iff.mp he).1⟩
      have hva' : (relGraphAll (Λ.rel.erase (v, x))).Adj v a := ⟨hva_ne, ha.imp
        (fun h ↦ hme.mpr ⟨fun heq ↦ hax (congrArg Prod.snd heq), h⟩)
        (fun h ↦ hme.mpr ⟨fun heq ↦ hpf.asym v x hvx (by cases heq; exact h), h⟩)⟩
      exact hpf.not_reachable_erase hvx
        (hva'.reachable.trans (hPa.mono (relGraphAll_mono hcut_le)).symm)
    · have hcut_le : ∀ e ∈ Rcut, e ∈ Λ.rel.erase (x, v) := fun e he ↦
        hme.mpr ⟨fun h ↦ (mem_eraseIncident_iff.mp he).2.2 (congrArg Prod.snd h),
          (mem_eraseIncident_iff.mp he).1⟩
      have hva' : (relGraphAll (Λ.rel.erase (x, v))).Adj v a := ⟨hva_ne, ha.imp
        (fun h ↦ hme.mpr ⟨fun heq ↦ hpf.asym x v hxv (by cases heq; exact h), h⟩)
        (fun h ↦ hme.mpr ⟨fun heq ↦ hax (congrArg Prod.fst heq), h⟩)⟩
      exact hpf.not_reachable_erase hxv
        ((hPa.mono (relGraphAll_mono hcut_le)).trans hva'.symm.reachable)
  have hedge_rem : (v, x) ∈ Λrem.rel ∨ (x, v) ∈ Λrem.rel := hedge.imp
    (fun h ↦ Multiset.mem_filter.mpr ⟨h, fun hp ↦ hp.2.1 rfl⟩)
    (fun h ↦ Multiset.mem_filter.mpr ⟨h, fun hp ↦ hp.2.2 rfl⟩)
  have hrem_ne : Λrem.rel ≠ 0 := fun h0 ↦ by
    rcases hedge_rem with h | h <;> exact Multiset.notMem_zero _ (h0 ▸ h)
  have hΛ_ne : Λ.rel ≠ 0 := fun h0 ↦ by
    rcases hedge with h | h <;> exact Multiset.notMem_zero _ (h0 ▸ h)
  have hv_rem : v ∈ Λrem.relLabels := mem_relLabels_iff.mpr ⟨x, hedge_rem⟩
  have hP_edge : ∀ {a b : L}, (a, b) ∈ Rcut → (inComp a ↔ inComp b) := fun {a b} hab ↦ by
    have hadj : (relGraphAll Rcut).Adj a b :=
      ⟨fun h ↦ hpf.irrefl a (h ▸ (mem_eraseIncident_iff.mp hab).1), Or.inl hab⟩
    exact ⟨fun ha ↦ ha.trans hadj.reachable, fun hb ↦ hb.trans hadj.symm.reachable⟩
  have hrem_sub : Λrem.relLabels ⊆ Λ.relLabels := fun z hz ↦ by
    rw [mem_relLabels_iff] at hz ⊢; obtain ⟨y, hy | hy⟩ := hz
    · exact ⟨y, Or.inl (Multiset.mem_of_mem_filter hy)⟩
    · exact ⟨y, Or.inr (Multiset.mem_of_mem_filter hy)⟩
  have hrem_mem_of_notP : ∀ {z : L}, z ∈ Λ.relLabels → ¬ inComp z →
      z ∈ Λrem.relLabels ∧ (relGraphAll Λrem.rel).Reachable v z := by
    intro z hz hnotPz
    rcases hpoly.treeOrFlat with ⟨h0, _⟩ | ⟨_, htree, _⟩
    · exact absurd h0 hΛ_ne
    · have hvΛ : v ∈ Λ.relLabels := hrem_sub hv_rem
      obtain ⟨p, hp⟩ := htree.connected.exists_isPath ⟨v, hvΛ⟩ ⟨z, hz⟩
      have hnoP : ∀ w ∈ p.support, ¬ inComp w.1 := by
        cases p with
        | nil =>
          intro w hw; simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
          exact hw ▸ hnotPv
        | @cons _ c _ _ q =>
          have hnv : ∀ y ∈ q.support, y.1 ≠ v := fun y hy heq ↦ by
            have hy_eq : y = ⟨v, hvΛ⟩ := Subtype.ext heq
            exact ((SimpleGraph.Walk.cons_isPath_iff _ _).mp hp).2 (hy_eq ▸ hy)
          have hnotPc : ¬ inComp c.1 := fun hPc ↦ hnotPz (hPc.trans (walk_avoiding_mem_cut q hnv))
          intro w hw; simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
          rcases hw with rfl | hwq
          · exact hnotPv
          · intro hPw
            have hcw := walk_avoiding_mem_cut (q.takeUntil w hwq)
              (fun y hy ↦ hnv y (q.support_takeUntil_subset_support hwq hy))
            exact hnotPc (hPw.trans hcw.symm)
      have hwalk_rem : ∀ {a b : {w : L // w ∈ Λ.relLabels}} (q : Λ.relGraph.Walk a b),
          (∀ w ∈ q.support, ¬ inComp w.1) → (relGraphAll Λrem.rel).Reachable a.1 b.1 := by
        intro a b q hqP
        induction q with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons a c _ hadj _ ih =>
          have hadj_rem : (relGraphAll Λrem.rel).Adj a.1 c.1 := ⟨hadj.1, hadj.2.imp
            (fun h ↦ Multiset.mem_filter.mpr ⟨h, fun hp ↦ hqP a (by simp) hp.1⟩)
            (fun h ↦ Multiset.mem_filter.mpr ⟨h, fun hp ↦ hqP c (by simp) hp.1⟩)⟩
          exact hadj_rem.reachable.trans (ih fun w hw ↦ hqP w (List.mem_cons_of_mem _ hw))
      have hreach := hwalk_rem p hnoP
      by_cases hvz : v = z
      · exact ⟨hvz ▸ hv_rem, hreach⟩
      · obtain ⟨q⟩ := hreach
        obtain ⟨y, hadj⟩ := exists_adj_end_of_ne q hvz
        exact ⟨mem_relLabels_iff.mpr ⟨y, hadj.2⟩, ⟨q⟩⟩
  have : Nonempty {w : L // w ∈ Λrem.relLabels} := ⟨⟨v, hv_rem⟩⟩
  have hreach_v : ∀ z : {w : L // w ∈ Λrem.relLabels}, Λrem.relGraph.Reachable ⟨v, hv_rem⟩ z := by
    rintro ⟨z, hz⟩
    by_cases hPz : inComp z
    · have hzx : z = x := by
        rw [mem_relLabels_iff] at hz; obtain ⟨y, hy | hy⟩ := hz <;> rw [Multiset.mem_filter] at hy
        · by_cases hzv : z = v
          · exact absurd (hzv ▸ hPz) hnotPv
          · by_cases hyv : y = v
            · exact hnot_reach_erase (Or.inr (hyv ▸ hy.1)) hPz
            · exact absurd ⟨hPz, hzv, hyv⟩ hy.2
        · by_cases hzv : z = v
          · exact absurd (hzv ▸ hPz) hnotPv
          · by_cases hyv : y = v
            · exact hnot_reach_erase (Or.inl (hyv ▸ hy.1)) hPz
            · exact absurd ⟨(hP_edge (mem_eraseIncident_iff.mpr ⟨hy.1, hyv, hzv⟩)).mpr hPz,
                hyv, hzv⟩ hy.2
      subst hzx; exact SimpleGraph.Adj.reachable ⟨hvx_ne, hedge_rem⟩
    · obtain ⟨_, ⟨p⟩⟩ := hrem_mem_of_notP (hrem_sub hz) hPz
      exact ⟨liftWalk Λrem p hv_rem hz⟩
  refine ⟨Λrem, ⟨hpf_rem.irrefl, hpf_rem.nodup, hpf_rem.asym,
    Or.inr ⟨hrem_ne, ⟨SimpleGraph.Connected.mk fun a b ↦ (hreach_v a).symm.trans (hreach_v b),
      relGraphAll_isAcyclic_iff.mp hpf_rem.acyclic⟩, fun lf hlf ↦ ?_⟩⟩, hcomp⟩
  rw [Multiset.mem_filter] at hlf
  rcases hpoly.treeOrFlat with ⟨h0, _⟩ | ⟨_, _, hforms⟩
  · exact absurd h0 hΛ_ne
  · exact (hrem_mem_of_notP (hforms lf hlf.1) hlf.2).1

end LKtSeq

/-- Auxiliary recursive implementation of the labeled-to-display translation $\mathsf{D}$ on
arbitrary relational and formula multisets `(R, Γ)` rooted at `v`, terminating on `R.card`. -/
noncomputable def ldktAux {P : Type u} {L : Type v} (R : Multiset (L × L))
    (Γ : Multiset (L × KtFormula P)) (v : L) : KtNestedSeq P :=
  let R' := eraseIncident R v
  if _ : R'.card < R.card then
    KtNestedSeq.node ((⟨R, Γ⟩ : LKtSeq P L).formsAt v)
      ((fwdNeighbors R v).map fun x ↦ ldktAux R' Γ x)
      ((bwdNeighbors R v).map fun y ↦ ldktAux R' Γ y)
  else
    KtNestedSeq.node ((⟨R, Γ⟩ : LKtSeq P L).formsAt v) 0 0
termination_by R.card

/-- Unconditional recursive unfolding equation for `ldktAux`. -/
lemma ldktAux_eq {P : Type u} {L : Type v} (R : Multiset (L × L))
    (Γ : Multiset (L × KtFormula P)) (v : L) :
    ldktAux R Γ v = KtNestedSeq.node ((⟨R, Γ⟩ : LKtSeq P L).formsAt v)
      ((fwdNeighbors R v).map fun x ↦ ldktAux (eraseIncident R v) Γ x)
      ((bwdNeighbors R v).map fun y ↦ ldktAux (eraseIncident R v) Γ y) := by
  rw [ldktAux]
  split_ifs with hlt
  · rfl
  · have hno : ∀ e ∈ R, e.1 ≠ v ∧ e.2 ≠ v := fun e he ↦ by
      by_contra h
      refine hlt (Multiset.card_lt_card (lt_iff_le_and_ne.mpr ⟨eraseIncident_le R v, ?_⟩))
      intro heq; exact h (mem_eraseIncident_iff.mp (heq ▸ he)).2
    have hfwd : fwdNeighbors R v = 0 := Multiset.eq_zero_iff_forall_notMem.mpr fun x hx ↦
      (hno (v, x) (mem_fwdNeighbors_iff.mp hx).1).1 rfl
    have hbwd : bwdNeighbors R v = 0 := Multiset.eq_zero_iff_forall_notMem.mpr fun y hy ↦
      (hno (y, v) (mem_bwdNeighbors_iff.mp hy).1).2 rfl
    simp [hfwd, hbwd]

/-- The labeled-to-display translation $\mathsf{D}_u(\Lambda)$ (Definition `def:lab-dis-trans`,
Section 3.3 of Lyon et al.) mapping a labeled polytree sequent `Λ` rooted at `u` to a display
sequent in `KtNestedSeq P`. -/
noncomputable def ldkt {P : Type u} {L : Type v} (u : L) (Λ : LKtSeq P L) : KtNestedSeq P :=
  ldktAux Λ.rel Λ.forms u

/-- Base case of `ldkt` (Definition `def:lab-dis-trans`): when `Λ.rel = 0`,
$\mathsf{D}_v(\Lambda) = (\Rightarrow \Gamma \restriction v)$. -/
theorem ldkt_of_rel_zero {P : Type u} {L : Type v} {Λ : LKtSeq P L} (h0 : Λ.rel = 0) (v : L) :
    ldkt v Λ = KtNestedSeq.node (Λ.formsAt v) 0 0 := by
  rw [ldkt, ldktAux_eq, h0]
  have hfwd : fwdNeighbors (0 : Multiset (L × L)) v = 0 :=
    Multiset.eq_zero_iff_forall_notMem.mpr (by simp)
  have hbwd : bwdNeighbors (0 : Multiset (L × L)) v = 0 :=
    Multiset.eq_zero_iff_forall_notMem.mpr (by simp)
  simp only [hfwd, hbwd, Multiset.map_zero]
  rfl

@[simp]
lemma ldkt_singleton {P : Type u} {L : Type v} (w : L) (A : KtFormula P) :
    ldkt w (⟨0, {(w, A)}⟩ : LKtSeq P L) = KtNestedSeq.ofFormula A := by
  rw [ldkt_of_rel_zero rfl w, LKtSeq.formsAt_singleton_self, KtNestedSeq.ofFormula_def]

/-- Locality of `ldktAux`: two polyforests with identical incident edges and formula multisets on
the connected component of `v` produce the exact same display sequent. -/
lemma ldktAux_congr {P : Type u} {L : Type v} {R₁ R₂ : Multiset (L × L)}
    {Γ₁ Γ₂ : Multiset (L × KtFormula P)} {v : L}
    (hpf₁ : IsPolyforest R₁) (hpf₂ : IsPolyforest R₂)
    (hrel : ∀ z : L, (relGraphAll R₁).Reachable v z →
      (∀ y : L, (z, y) ∈ R₁ ↔ (z, y) ∈ R₂) ∧ (∀ y : L, (y, z) ∈ R₁ ↔ (y, z) ∈ R₂))
    (hforms : ∀ z : L, (relGraphAll R₁).Reachable v z →
      (⟨R₁, Γ₁⟩ : LKtSeq P L).formsAt z = (⟨R₂, Γ₂⟩ : LKtSeq P L).formsAt z) :
    ldktAux R₁ Γ₁ v = ldktAux R₂ Γ₂ v := by
  suffices ∀ n (R₁ R₂ : Multiset (L × L)) (v : L), R₁.card ≤ n →
      IsPolyforest R₁ → IsPolyforest R₂ →
      (∀ z : L, (relGraphAll R₁).Reachable v z →
        (∀ y : L, (z, y) ∈ R₁ ↔ (z, y) ∈ R₂) ∧ (∀ y : L, (y, z) ∈ R₁ ↔ (y, z) ∈ R₂)) →
      (∀ z : L, (relGraphAll R₁).Reachable v z →
        (⟨R₁, Γ₁⟩ : LKtSeq P L).formsAt z = (⟨R₂, Γ₂⟩ : LKtSeq P L).formsAt z) →
      ldktAux R₁ Γ₁ v = ldktAux R₂ Γ₂ v from
    this R₁.card R₁ R₂ v le_rfl hpf₁ hpf₂ hrel hforms
  intro n
  induction n with
  | zero =>
    intro R₁ R₂ v hcard _ _ hrel hforms
    have hR₁ : R₁ = 0 := Multiset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    rw [ldktAux_eq, ldktAux_eq]
    have hfn₁ : fwdNeighbors R₁ v = 0 := by
      rw [hR₁]; exact Multiset.eq_zero_iff_forall_notMem.mpr (by simp)
    have hbn₁ : bwdNeighbors R₁ v = 0 := by
      rw [hR₁]; exact Multiset.eq_zero_iff_forall_notMem.mpr (by simp)
    have hfn₂ : fwdNeighbors R₂ v = 0 := Multiset.eq_zero_iff_forall_notMem.mpr fun x hx ↦ by
      have hvx := ((hrel v (SimpleGraph.Reachable.refl v)).1 x).mpr (mem_fwdNeighbors_iff.mp hx).1
      exact Multiset.notMem_zero _ (hR₁ ▸ hvx)
    have hbn₂ : bwdNeighbors R₂ v = 0 := Multiset.eq_zero_iff_forall_notMem.mpr fun y hy ↦ by
      have hyv := ((hrel v (SimpleGraph.Reachable.refl v)).2 y).mpr (mem_bwdNeighbors_iff.mp hy).1
      exact Multiset.notMem_zero _ (hR₁ ▸ hyv)
    simp [hfn₁, hbn₁, hfn₂, hbn₂, hforms v (SimpleGraph.Reachable.refl v)]
  | succ n ih =>
    intro R₁ R₂ v hcard hpf₁ hpf₂ hrel hforms
    rw [ldktAux_eq, ldktAux_eq]
    have hfn_eq : fwdNeighbors R₁ v = fwdNeighbors R₂ v :=
      (Multiset.Nodup.ext (fwdNeighbors_nodup hpf₁.nodup v)
        (fwdNeighbors_nodup hpf₂.nodup v)).mpr fun x ↦ by
          simp [mem_fwdNeighbors_iff, (hrel v (SimpleGraph.Reachable.refl v)).1 x]
    have hbn_eq : bwdNeighbors R₁ v = bwdNeighbors R₂ v :=
      (Multiset.Nodup.ext (bwdNeighbors_nodup hpf₁.nodup v)
        (bwdNeighbors_nodup hpf₂.nodup v)).mpr fun y ↦ by
          simp [mem_bwdNeighbors_iff, (hrel v (SimpleGraph.Reachable.refl v)).2 y]
    have hchild : ∀ {x : L}, ((v, x) ∈ R₁ ∨ (x, v) ∈ R₁) → x ≠ v →
        ldktAux (eraseIncident R₁ v) Γ₁ x = ldktAux (eraseIncident R₂ v) Γ₂ x := fun {x} hx hne ↦ by
      have hlt : (eraseIncident R₁ v).card < R₁.card := by
        refine Multiset.card_lt_card (lt_iff_le_and_ne.mpr ⟨eraseIncident_le R₁ v, fun heq ↦ ?_⟩)
        rcases hx with h | h
        · exact (mem_eraseIncident_iff.mp (heq ▸ h)).2.1 rfl
        · exact (mem_eraseIncident_iff.mp (heq ▸ h)).2.2 rfl
      have hreach_v : ∀ {z : L}, (relGraphAll (eraseIncident R₁ v)).Reachable x z →
          (relGraphAll R₁).Reachable v z := fun hz ↦
        (SimpleGraph.Adj.reachable (G := relGraphAll R₁) ⟨hne.symm, hx⟩).trans
          (hz.mono (relGraphAll_mono fun _ he ↦ Multiset.mem_of_le (eraseIncident_le R₁ v) he))
      refine ih (eraseIncident R₁ v) (eraseIncident R₂ v) x (by omega)
        (hpf₁.of_le (eraseIncident_le R₁ v)) (hpf₂.of_le (eraseIncident_le R₂ v))
        (fun z hz ↦ ⟨fun y ↦ by simp only [mem_eraseIncident_iff, (hrel z (hreach_v hz)).1 y],
          fun y ↦ by simp only [mem_eraseIncident_iff, (hrel z (hreach_v hz)).2 y]⟩)
        (fun z hz ↦ hforms z (hreach_v hz))
    rw [hforms v (SimpleGraph.Reachable.refl v), ← hfn_eq, ← hbn_eq]
    congr 1
    · exact Multiset.map_congr rfl fun x hx ↦
        hchild (Or.inl (mem_fwdNeighbors_iff.mp hx).1) (mem_fwdNeighbors_iff.mp hx).2
    · exact Multiset.map_congr rfl fun y hy ↦
        hchild (Or.inr (mem_bwdNeighbors_iff.mp hy).1) (mem_bwdNeighbors_iff.mp hy).2

/-- Inductive unfolding equation of `ldkt` on a labeled polytree sequent (Definition
`def:lab-dis-trans`): each forward child is `ldkt x (Λ.subPolytree v x)` and each backward child
is `ldkt y (Λ.subPolytree v y)`. -/
theorem ldkt_unfold_polytree {P : Type u} {L : Type v} {Λ : LKtSeq P L} (hpoly : Λ.IsPolytree)
    (v : L) :
    ldkt v Λ = KtNestedSeq.node (Λ.formsAt v)
      ((fwdNeighbors Λ.rel v).map fun x ↦ ldkt x (Λ.subPolytree v x))
      ((bwdNeighbors Λ.rel v).map fun y ↦ ldkt y (Λ.subPolytree v y)) := by
  classical
  rw [ldkt, ldktAux_eq]
  have hpf_cut : IsPolyforest (eraseIncident Λ.rel v) :=
    hpoly.toPolyforest.of_le (eraseIncident_le Λ.rel v)
  have hsub_eq : ∀ {x : L}, ((v, x) ∈ Λ.rel ∨ (x, v) ∈ Λ.rel) →
      ldktAux (eraseIncident Λ.rel v) Λ.forms x = ldkt x (Λ.subPolytree v x) := fun {x} hedge ↦ by
    refine ldktAux_congr hpf_cut (Λ.subPolytree_isPolytree hpoly hedge).toPolyforest ?_ ?_
    · intro z hz
      refine ⟨fun y ↦ ?_, fun y ↦ ?_⟩
      · simp only [LKtSeq.subPolytree, Multiset.mem_filter]; exact ⟨fun h ↦ ⟨h, hz⟩, fun h ↦ h.1⟩
      · simp only [LKtSeq.subPolytree, Multiset.mem_filter]
        refine ⟨fun h ↦ ⟨h, ?_⟩, fun h ↦ h.1⟩
        have hne : y ≠ z := fun heq ↦ hpf_cut.irrefl y (heq ▸ h)
        exact hz.trans (SimpleGraph.Adj.reachable (G := relGraphAll (eraseIncident Λ.rel v))
          ⟨hne.symm, Or.inr h⟩)
    · intro z hz
      rw [LKtSeq.subPolytree, LKtSeq.formsAt_filter_fst]
      simp only [hz, ↓reduceIte]
      rfl
  congr 1
  · exact Multiset.map_congr rfl fun x hx ↦ hsub_eq (Or.inl (mem_fwdNeighbors_iff.mp hx).1)
  · exact Multiset.map_congr rfl fun y hy ↦ hsub_eq (Or.inr (mem_bwdNeighbors_iff.mp hy).1)

/-- Adding a formula at the root label `w` adds that formula to the root of `ldktAux`. -/
lemma ldktAux_cons_form_self {P : Type u} {L : Type v} {R : Multiset (L × L)}
    (hpf : IsPolyforest R) (Γ : Multiset (L × KtFormula P)) (w : L) (A : KtFormula P) :
    ldktAux R ((w, A) ::ₘ Γ) w = (ldktAux R Γ w).addForm A := by
  rw [ldktAux_eq, ldktAux_eq, KtNestedSeq.addForm_node, LKtSeq.formsAt_cons_self]
  have hpf_cut : IsPolyforest (eraseIncident R w) := hpf.of_le (eraseIncident_le R w)
  have hisol : ∀ y : L, (w, y) ∉ eraseIncident R w ∧ (y, w) ∉ eraseIncident R w := fun y ↦ by
    simp [eraseIncident]
  have hchild : ∀ {x : L}, x ≠ w →
      ldktAux (eraseIncident R w) ((w, A) ::ₘ Γ) x = ldktAux (eraseIncident R w) Γ x := fun hne ↦
    ldktAux_congr hpf_cut hpf_cut (fun _ _ ↦ ⟨fun _ ↦ Iff.rfl, fun _ ↦ Iff.rfl⟩) fun z hz ↦
      LKtSeq.formsAt_cons_of_ne _ Γ
        (fun heq ↦ by subst heq; exact hne (reachable_eq_of_isolated hisol hz.symm)) A
  congr 1
  · exact Multiset.map_congr rfl fun x hx ↦ hchild (mem_fwdNeighbors_iff.mp hx).2
  · exact Multiset.map_congr rfl fun y hy ↦ hchild (mem_bwdNeighbors_iff.mp hy).2

/-- Adding a formula at a label `u` unreachable from `w` in `relGraphAll R` leaves `ldktAux R _ w`
unchanged. -/
lemma ldktAux_cons_form_of_not_reachable {P : Type u} {L : Type v} {R : Multiset (L × L)}
    (hpf : IsPolyforest R) (Γ : Multiset (L × KtFormula P)) {w u : L}
    (hnot : ¬ (relGraphAll R).Reachable w u) (A : KtFormula P) :
    ldktAux R ((u, A) ::ₘ Γ) w = ldktAux R Γ w :=
  ldktAux_congr hpf hpf (fun _ _ ↦ ⟨fun _ ↦ Iff.rfl, fun _ ↦ Iff.rfl⟩) fun z hz ↦
    LKtSeq.formsAt_cons_of_ne R Γ (fun heq ↦ by subst heq; exact hnot hz) A

private lemma ldktAux_eraseIncident_eq_cut {P : Type u} {L : Type v} [DecidableEq L]
    {R : Multiset (L × L)} (hpf : IsPolyforest R) (Γ : Multiset (L × KtFormula P))
    {a b : L} {e : L × L} (he : e ∈ R) (he_inc : e.1 = a ∨ e.2 = a)
    (hnot : ¬ (relGraphAll (R.erase e)).Reachable b a) :
    eraseIncident R a = eraseIncident (R.erase e) a ∧
    ldktAux (eraseIncident R a) Γ b = ldktAux (R.erase e) Γ b := by
  let Rcut := R.erase e
  have hpf_cut : IsPolyforest Rcut := hpf.of_le (Multiset.erase_le _ R)
  have herase_eq : eraseIncident R a = eraseIncident Rcut a :=
    (Multiset.Nodup.ext (Multiset.nodup_of_le (eraseIncident_le R a) hpf.nodup)
      (Multiset.nodup_of_le (eraseIncident_le Rcut a) hpf_cut.nodup)).mpr fun f ↦ by
      simp only [mem_eraseIncident_iff, Rcut, Multiset.Nodup.mem_erase_iff hpf.nodup]
      refine ⟨fun ⟨hfR, h1, h2⟩ ↦ ⟨⟨fun h ↦ ?_, hfR⟩, h1, h2⟩,
        fun ⟨⟨_, hfR⟩, h1, h2⟩ ↦ ⟨hfR, h1, h2⟩⟩
      subst h; exact he_inc.elim h1 h2
  refine ⟨herase_eq, (ldktAux_congr hpf_cut (hpf.of_le (eraseIncident_le R a)) ?_
      fun _ _ ↦ rfl).symm⟩
  intro z hz
  have hza : z ≠ a := fun h ↦ hnot (h ▸ hz)
  refine ⟨fun y ↦ ?_, fun y ↦ ?_⟩
  · rw [herase_eq, mem_eraseIncident_iff]
    exact ⟨fun hzy ↦ ⟨hzy, hza, fun hya ↦ hnot (hz.trans
      (SimpleGraph.Adj.reachable (G := relGraphAll Rcut) ⟨hza, Or.inl (hya ▸ hzy)⟩))⟩, fun h ↦ h.1⟩
  · rw [herase_eq, mem_eraseIncident_iff]
    exact ⟨fun hyz ↦ ⟨hyz, fun hya ↦ hnot (hz.trans
      (SimpleGraph.Adj.reachable (G := relGraphAll Rcut) ⟨hza, Or.inr (hya ▸ hyz)⟩)), hza⟩,
      fun h ↦ h.1⟩

/-- Single-edge split at the source `w` of `(w, v) ∈ R`:
`ldktAux R Γ w = (ldktAux (R.erase (w, v)) Γ w).addFwd (ldktAux (R.erase (w, v)) Γ v)`. -/
lemma ldktAux_split_fwd {P : Type u} {L : Type v} [DecidableEq L] {R : Multiset (L × L)}
    (hpf : IsPolyforest R) (Γ : Multiset (L × KtFormula P)) {w v : L} (he : (w, v) ∈ R) :
    ldktAux R Γ w = (ldktAux (R.erase (w, v)) Γ w).addFwd (ldktAux (R.erase (w, v)) Γ v) := by
  have hwv : w ≠ v := fun h ↦ hpf.irrefl w (h ▸ he)
  let Rcut := R.erase (w, v)
  have hpf_cut : IsPolyforest Rcut := hpf.of_le (Multiset.erase_le _ R)
  obtain ⟨herase_eq, hchild_v⟩ := ldktAux_eraseIncident_eq_cut hpf Γ he (Or.inl rfl)
    (fun hr ↦ hpf.not_reachable_erase he hr.symm)
  have hfwd_eq : fwdNeighbors R w = v ::ₘ fwdNeighbors Rcut w :=
    (Multiset.Nodup.ext (fwdNeighbors_nodup hpf.nodup w)
      (Multiset.nodup_cons.mpr ⟨by simp [Rcut, Multiset.Nodup.mem_erase_iff hpf.nodup],
        fwdNeighbors_nodup hpf_cut.nodup w⟩)).mpr fun x ↦ by
      simp only [mem_fwdNeighbors_iff, Multiset.mem_cons, Rcut,
        Multiset.Nodup.mem_erase_iff hpf.nodup, ne_eq, Prod.mk.injEq, true_and]
      exact ⟨fun ⟨hwx, hxw⟩ ↦ if h : x = v then Or.inl h else Or.inr ⟨⟨h, hwx⟩, hxw⟩,
        fun h ↦ h.elim (fun h ↦ h ▸ ⟨he, hwv.symm⟩) fun ⟨⟨_, hwx⟩, hxw⟩ ↦ ⟨hwx, hxw⟩⟩
  have hbwd_eq : bwdNeighbors R w = bwdNeighbors Rcut w :=
    (Multiset.Nodup.ext (bwdNeighbors_nodup hpf.nodup w)
      (bwdNeighbors_nodup hpf_cut.nodup w)).mpr fun y ↦ by
      simp only [mem_bwdNeighbors_iff, Rcut, Multiset.Nodup.mem_erase_iff hpf.nodup]
      exact ⟨fun ⟨hyw, hyne⟩ ↦ ⟨⟨fun h ↦ hyne (by cases h; rfl), hyw⟩, hyne⟩,
        fun ⟨⟨_, hyw⟩, hyne⟩ ↦ ⟨hyw, hyne⟩⟩
  rw [ldktAux_eq R Γ w, ldktAux_eq Rcut Γ w, KtNestedSeq.addFwd_node, hfwd_eq, hbwd_eq,
    Multiset.map_cons, hchild_v, herase_eq]
  rfl

/-- Single-edge split at the target `v` of `(w, v) ∈ R`:
`ldktAux R Γ v = (ldktAux (R.erase (w, v)) Γ v).addBwd (ldktAux (R.erase (w, v)) Γ w)`. -/
lemma ldktAux_split_bwd {P : Type u} {L : Type v} [DecidableEq L] {R : Multiset (L × L)}
    (hpf : IsPolyforest R) (Γ : Multiset (L × KtFormula P)) {w v : L} (he : (w, v) ∈ R) :
    ldktAux R Γ v = (ldktAux (R.erase (w, v)) Γ v).addBwd (ldktAux (R.erase (w, v)) Γ w) := by
  have hwv : w ≠ v := fun h ↦ hpf.irrefl w (h ▸ he)
  let Rcut := R.erase (w, v)
  have hpf_cut : IsPolyforest Rcut := hpf.of_le (Multiset.erase_le _ R)
  obtain ⟨herase_eq, hchild_w⟩ := ldktAux_eraseIncident_eq_cut hpf Γ he (Or.inr rfl)
    (hpf.not_reachable_erase he)
  have hbwd_eq : bwdNeighbors R v = w ::ₘ bwdNeighbors Rcut v :=
    (Multiset.Nodup.ext (bwdNeighbors_nodup hpf.nodup v)
      (Multiset.nodup_cons.mpr ⟨by simp [Rcut, Multiset.Nodup.mem_erase_iff hpf.nodup],
        bwdNeighbors_nodup hpf_cut.nodup v⟩)).mpr fun y ↦ by
      simp only [mem_bwdNeighbors_iff, Multiset.mem_cons, Rcut,
        Multiset.Nodup.mem_erase_iff hpf.nodup, ne_eq, Prod.mk.injEq, and_true]
      exact ⟨fun ⟨hyv, hyne⟩ ↦ if h : y = w then Or.inl h else Or.inr ⟨⟨h, hyv⟩, hyne⟩,
        fun h ↦ h.elim (fun h ↦ h ▸ ⟨he, hwv⟩) fun ⟨⟨_, hyv⟩, hyne⟩ ↦ ⟨hyv, hyne⟩⟩
  have hfwd_eq : fwdNeighbors R v = fwdNeighbors Rcut v :=
    (Multiset.Nodup.ext (fwdNeighbors_nodup hpf.nodup v)
      (fwdNeighbors_nodup hpf_cut.nodup v)).mpr fun x ↦ by
      simp only [mem_fwdNeighbors_iff, Rcut, Multiset.Nodup.mem_erase_iff hpf.nodup]
      exact ⟨fun ⟨hvx, hxne⟩ ↦ ⟨⟨fun h ↦ hxne (by cases h; rfl), hvx⟩, hxne⟩,
        fun ⟨⟨_, hvx⟩, hxne⟩ ↦ ⟨hvx, hxne⟩⟩
  rw [ldktAux_eq R Γ v, ldktAux_eq Rcut Γ v, KtNestedSeq.addBwd_node, hfwd_eq, hbwd_eq,
    Multiset.map_cons, hchild_w, herase_eq]
  rfl

end TranslationDef

/-! ### Lemma `lem:dis-eq-kt`: Display Equivalence Under Re-Rooting -/

section DisplayEquivLemma

private lemma ldkt_displayEquiv_of_walk {P : Type u} {L : Type v} {Λ : LKtSeq P L}
    (hpoly : Λ.IsPolytree) {a b : {w : L // w ∈ Λ.relLabels}} (p : Λ.relGraph.Walk a b) :
    KtDisplayEquiv (ldkt a.1 Λ) (ldkt b.1 Λ) := by
  classical
  induction p with
  | nil => exact KtDisplayEquiv.refl _
  | @cons x y _ hadj _ ih =>
    have hstep : KtDisplayEquiv (ldkt x.1 Λ) (ldkt y.1 Λ) := by
      rcases hadj.2 with hxy | hyx
      · rw [ldkt, ldkt, ldktAux_split_fwd hpoly.toPolyforest Λ.forms hxy,
          ldktAux_split_bwd hpoly.toPolyforest Λ.forms hxy]
        exact KtDisplayEquiv.rf _ _
      · rw [ldkt, ldkt, ldktAux_split_bwd hpoly.toPolyforest Λ.forms hyx,
          ldktAux_split_fwd hpoly.toPolyforest Λ.forms hyx]
        exact KtDisplayEquiv.rp _ _
    exact hstep.trans ih

/-- Lemma `lem:dis-eq-kt`: if `Λ` is a labeled polytree sequent and `w`, `u` are active labels of
`Λ`, then `ldkt w Λ` and `ldkt u Λ` are display equivalent via `(rf)` and `(rp)`. -/
theorem ldkt_displayEquiv {P : Type u} {L : Type v} {Λ : LKtSeq P L} (hpoly : Λ.IsPolytree)
    {w u : L} (hw : w ∈ Λ.activeLabels) (hu : u ∈ Λ.activeLabels) :
    KtDisplayEquiv (ldkt w Λ) (ldkt u Λ) := by
  by_cases h0 : Λ.rel = 0
  · rw [hpoly.eq_of_rel_zero h0 hw hu]
    exact KtDisplayEquiv.refl _
  · rcases hpoly.treeOrFlat with ⟨h0', _⟩ | ⟨_, htree, _⟩
    · exact absurd h0' h0
    · have hw' : w ∈ Λ.relLabels := by rwa [← hpoly.activeLabels_eq_relLabels h0]
      have hu' : u ∈ Λ.relLabels := by rwa [← hpoly.activeLabels_eq_relLabels h0]
      obtain ⟨p⟩ := htree.connected ⟨w, hw'⟩ ⟨u, hu'⟩
      exact ldkt_displayEquiv_of_walk hpoly p

end DisplayEquivLemma

/-! ### Worked Example (`main_BSL.tex`, Section 3.3, lines 2401–2408) -/

section WorkedExample

/-- Worked example labeled polytree sequent from Section 3.3 of Lyon et al.:
$\Lambda = wRv, vRu \Rightarrow w : \Diamond q, w : r \lor q, v : p, v : q, u : \blacksquare p$. -/
def exampleSeq {P : Type u} {L : Type v} (w v u : L) (p q r : P) : LKtSeq P L :=
  ⟨{(w, v), (v, u)},
   {(w, .dia (.posAtom q)), (w, .or (.posAtom r) (.posAtom q)),
    (v, .posAtom p), (v, .posAtom q), (u, .pastBox (.posAtom p))}⟩

/-- The worked example sequent is a labeled polytree sequent when `w`, `v`, `u` are pairwise
distinct. -/
theorem exampleSeq_isPolytree {P : Type u} {L : Type v} {w v u : L} (hwv : w ≠ v) (hvu : v ≠ u)
    (hwu : w ≠ u) (p q r : P) :
    (exampleSeq w v u p q r).IsPolytree := by
  have h1 : (⟨{(w, v)}, {(v, .posAtom p)}⟩ : LKtSeq P L).IsPolytree := by
    have h0 := LKtSeq.IsPolytree.singleton w (.box (.posAtom p))
    have hfresh : v ∉ (⟨0, {(w, KtFormula.box (.posAtom p))}⟩ : LKtSeq P L).activeLabels := by
      simp [hwv.symm]
    simpa using h0.add_fresh_leaf (A := .posAtom p) hfresh (e := (w, v)) (Or.inl rfl)
  have h2 : (⟨{(v, u), (w, v)}, {(u, .pastBox (.posAtom p)), (v, .posAtom p)}⟩ :
      LKtSeq P L).IsPolytree := by
    have h1' : (⟨{(w, v)}, {(v, .box (.pastBox (.posAtom p))), (v, .posAtom p)}⟩ :
        LKtSeq P L).IsPolytree := by
      refine h1.of_same_rel (fun h0 ↦ absurd h0 (Multiset.singleton_ne_zero _)) fun _ lf hlf ↦ ?_
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hlf
      rcases hlf with rfl | rfl <;>
        exact LKtSeq.mem_relLabels_iff.mpr ⟨w, Or.inr (Multiset.mem_singleton_self _)⟩
    have hfresh : u ∉ (⟨{(w, v)}, {(v, KtFormula.box (.pastBox (.posAtom p))),
        (v, .posAtom p)}⟩ : LKtSeq P L).activeLabels := by
      rw [LKtSeq.mem_activeLabels_iff, LKtSeq.occursIn_iff]
      simp [hwu.symm, hvu.symm]
    exact h1'.add_fresh_leaf (A := .pastBox (.posAtom p)) hfresh (e := (v, u)) (Or.inl rfl)
  rw [exampleSeq, Multiset.pair_comm (w, v) (v, u)]
  refine h2.of_same_rel (fun h0 ↦ absurd h0 Multiset.cons_ne_zero) fun _ lf hlf ↦ ?_
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hlf
  rcases hlf with rfl | rfl | rfl | rfl | rfl
  · exact LKtSeq.mem_relLabels_iff.mpr ⟨v, Or.inl (by simp)⟩
  · exact LKtSeq.mem_relLabels_iff.mpr ⟨v, Or.inl (by simp)⟩
  · exact LKtSeq.mem_relLabels_iff.mpr ⟨u, Or.inl (by simp)⟩
  · exact LKtSeq.mem_relLabels_iff.mpr ⟨u, Or.inl (by simp)⟩
  · exact LKtSeq.mem_relLabels_iff.mpr ⟨v, Or.inr (by simp)⟩

private lemma exampleSeq_formsAt {P : Type u} {L : Type v} {w v u : L} (hwv : w ≠ v) (hvu : v ≠ u)
    (hwu : w ≠ u) (p q r : P) :
    (exampleSeq w v u p q r).formsAt w = {.dia (.posAtom q), .or (.posAtom r) (.posAtom q)} ∧
    (exampleSeq w v u p q r).formsAt v = {.posAtom p, .posAtom q} ∧
    (exampleSeq w v u p q r).formsAt u = {.pastBox (.posAtom p)} := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [exampleSeq, Multiset.insert_eq_cons]
    rw [LKtSeq.formsAt_cons_self, LKtSeq.formsAt_cons_self,
      LKtSeq.formsAt_cons_of_ne _ _ hwv.symm, LKtSeq.formsAt_cons_of_ne _ _ hwv.symm,
      LKtSeq.formsAt_singleton_of_ne _ hwu.symm, Multiset.cons_zero]
  · simp only [exampleSeq, Multiset.insert_eq_cons]
    rw [LKtSeq.formsAt_cons_of_ne _ _ hwv, LKtSeq.formsAt_cons_of_ne _ _ hwv,
      LKtSeq.formsAt_cons_self, LKtSeq.formsAt_cons_self,
      LKtSeq.formsAt_singleton_of_ne _ hvu.symm, Multiset.cons_zero]
  · simp only [exampleSeq, Multiset.insert_eq_cons]
    rw [LKtSeq.formsAt_cons_of_ne _ _ hwu, LKtSeq.formsAt_cons_of_ne _ _ hwu,
      LKtSeq.formsAt_cons_of_ne _ _ hvu, LKtSeq.formsAt_cons_of_ne _ _ hvu,
      LKtSeq.formsAt_singleton_self]

private lemma ldktAux_exampleSeq_cuts {P : Type u} {L : Type v} {w v u : L} (hwv : w ≠ v)
    (hvu : v ≠ u) (hwu : w ≠ u) (p q r : P) :
    ldktAux ({(v, u)} : Multiset (L × L)) (exampleSeq w v u p q r).forms w =
      KtNestedSeq.node {.dia (.posAtom q), .or (.posAtom r) (.posAtom q)} 0 0 ∧
    ldktAux ({(v, u)} : Multiset (L × L)) (exampleSeq w v u p q r).forms v =
      KtNestedSeq.node {.posAtom p, .posAtom q}
        {KtNestedSeq.ofFormula (.pastBox (.posAtom p))} 0 ∧
    ldktAux ({(w, v)} : Multiset (L × L)) (exampleSeq w v u p q r).forms u =
      KtNestedSeq.node {.pastBox (.posAtom p)} 0 0 ∧
    ldktAux ({(w, v)} : Multiset (L × L)) (exampleSeq w v u p q r).forms v =
      KtNestedSeq.node {.posAtom p, .posAtom q} 0
        {KtNestedSeq.node {.dia (.posAtom q), .or (.posAtom r) (.posAtom q)} 0 0} := by
  classical
  have hpoly := exampleSeq_isPolytree hwv hvu hwu p q r
  obtain ⟨hfw, hfv, hfu⟩ := exampleSeq_formsAt hwv hvu hwu p q r
  have hcut1 : (exampleSeq w v u p q r).rel.erase (w, v) = {(v, u)} := by
    change ({(w, v), (v, u)} : Multiset (L × L)).erase (w, v) = {(v, u)}; simp
  have hcut2 : (exampleSeq w v u p q r).rel.erase (v, u) = {(w, v)} := by
    change ({(w, v), (v, u)} : Multiset (L × L)).erase (v, u) = {(w, v)}
    rw [Multiset.pair_comm]; simp
  have hpf1 : IsPolyforest ({(v, u)} : Multiset (L × L)) :=
    hcut1 ▸ hpoly.toPolyforest.of_le (Multiset.erase_le _ _)
  have hpf2 : IsPolyforest ({(w, v)} : Multiset (L × L)) :=
    hcut2 ▸ hpoly.toPolyforest.of_le (Multiset.erase_le _ _)
  have h0 : ∀ x, ldktAux (0 : Multiset (L × L)) (exampleSeq w v u p q r).forms x =
      KtNestedSeq.node ((exampleSeq w v u p q r).formsAt x) 0 0 := fun x ↦ by
    change ldkt x ⟨0, (exampleSeq w v u p q r).forms⟩ = _
    rw [ldkt_of_rel_zero rfl x, LKtSeq.formsAt_rel_indep _ (exampleSeq w v u p q r).rel]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ldktAux_eq,
      (Multiset.eq_zero_iff_forall_notMem (s := fwdNeighbors {(v, u)} w)).mpr (by simp [hwv]),
      (Multiset.eq_zero_iff_forall_notMem (s := bwdNeighbors {(v, u)} w)).mpr (by simp [hwu]),
      Multiset.map_zero, LKtSeq.formsAt_rel_indep _ (exampleSeq w v u p q r).rel, hfw]
  · rw [ldktAux_split_fwd hpf1 _ (Multiset.mem_singleton_self _), Multiset.erase_singleton,
      h0 v, h0 u, hfv, hfu, ← KtNestedSeq.ofFormula_def, KtNestedSeq.addFwd_node,
      Multiset.cons_zero]
  · rw [ldktAux_eq,
      (Multiset.eq_zero_iff_forall_notMem (s := fwdNeighbors {(w, v)} u)).mpr (by simp [hwu.symm]),
      (Multiset.eq_zero_iff_forall_notMem (s := bwdNeighbors {(w, v)} u)).mpr (by simp [hvu.symm]),
      Multiset.map_zero, LKtSeq.formsAt_rel_indep _ (exampleSeq w v u p q r).rel, hfu]
  · rw [ldktAux_split_bwd hpf2 _ (Multiset.mem_singleton_self _), Multiset.erase_singleton,
      h0 v, h0 w, hfv, hfw, KtNestedSeq.addBwd_node, Multiset.cons_zero]

/-- Exact formula for $\mathsf{D}_w(\Lambda)$ on the Section 3.3 worked example:
$\Diamond q, r \lor q, \circ[p, q, \circ[\blacksquare p]]$. -/
theorem ldkt_exampleSeq_w {P : Type u} {L : Type v} {w v u : L} (hwv : w ≠ v) (hvu : v ≠ u)
    (hwu : w ≠ u) (p q r : P) :
    ldkt w (exampleSeq w v u p q r) =
      KtNestedSeq.node {.dia (.posAtom q), .or (.posAtom r) (.posAtom q)}
        {KtNestedSeq.node {.posAtom p, .posAtom q}
          {KtNestedSeq.ofFormula (.pastBox (.posAtom p))} 0} 0 := by
  classical
  have hpoly := exampleSeq_isPolytree hwv hvu hwu p q r
  obtain ⟨hw_cut, hv_cut, _, _⟩ := ldktAux_exampleSeq_cuts hwv hvu hwu p q r
  have hcut : (exampleSeq w v u p q r).rel.erase (w, v) = {(v, u)} := by
    change ({(w, v), (v, u)} : Multiset (L × L)).erase (w, v) = {(v, u)}; simp
  rw [ldkt, ldktAux_split_fwd (v := v) hpoly.toPolyforest _ (by simp [exampleSeq]), hcut, hw_cut,
    hv_cut, KtNestedSeq.addFwd_node, Multiset.cons_zero]

/-- Exact formula for $\mathsf{D}_v(\Lambda)$ on the Section 3.3 worked example:
$\bullet[\Diamond q, r \lor q], p, q, \circ[\blacksquare p]$. -/
theorem ldkt_exampleSeq_v {P : Type u} {L : Type v} {w v u : L} (hwv : w ≠ v) (hvu : v ≠ u)
    (hwu : w ≠ u) (p q r : P) :
    ldkt v (exampleSeq w v u p q r) =
      KtNestedSeq.node {.posAtom p, .posAtom q}
        {KtNestedSeq.ofFormula (.pastBox (.posAtom p))}
        {KtNestedSeq.node {.dia (.posAtom q), .or (.posAtom r) (.posAtom q)} 0 0} := by
  classical
  have hpoly := exampleSeq_isPolytree hwv hvu hwu p q r
  obtain ⟨hw_cut, hv_cut, _, _⟩ := ldktAux_exampleSeq_cuts hwv hvu hwu p q r
  have hcut : (exampleSeq w v u p q r).rel.erase (w, v) = {(v, u)} := by
    change ({(w, v), (v, u)} : Multiset (L × L)).erase (w, v) = {(v, u)}; simp
  rw [ldkt, ldktAux_split_bwd (w := w) hpoly.toPolyforest _ (by simp [exampleSeq]), hcut, hw_cut,
    hv_cut, KtNestedSeq.addBwd_node, Multiset.cons_zero]

/-- Exact formula for $\mathsf{D}_u(\Lambda)$ on the Section 3.3 worked example:
$\bullet[\bullet[\Diamond q, r \lor q], p, q], \blacksquare p$. -/
theorem ldkt_exampleSeq_u {P : Type u} {L : Type v} {w v u : L} (hwv : w ≠ v) (hvu : v ≠ u)
    (hwu : w ≠ u) (p q r : P) :
    ldkt u (exampleSeq w v u p q r) =
      KtNestedSeq.node {.pastBox (.posAtom p)} 0
        {KtNestedSeq.node {.posAtom p, .posAtom q} 0
          {KtNestedSeq.node {.dia (.posAtom q), .or (.posAtom r) (.posAtom q)} 0 0}} := by
  classical
  have hpoly := exampleSeq_isPolytree hwv hvu hwu p q r
  obtain ⟨_, _, hu_cut, hv_cut⟩ := ldktAux_exampleSeq_cuts hwv hvu hwu p q r
  have hcut : (exampleSeq w v u p q r).rel.erase (v, u) = {(w, v)} := by
    change ({(w, v), (v, u)} : Multiset (L × L)).erase (v, u) = {(w, v)}
    rw [Multiset.pair_comm]; simp
  rw [ldkt, ldktAux_split_bwd (w := v) hpoly.toPolyforest _ (by simp [exampleSeq]), hcut, hu_cut,
    hv_cut, KtNestedSeq.addBwd_node, Multiset.cons_zero]

/-- In the worked example, $\mathsf{D}_w(\Lambda)$ and $\mathsf{D}_v(\Lambda)$ are display
equivalent. -/
theorem exampleSeq_displayEquiv_wv {P : Type u} {L : Type v} {w v u : L} (hwv : w ≠ v)
    (hvu : v ≠ u) (hwu : w ≠ u) (p q r : P) :
    KtDisplayEquiv (ldkt w (exampleSeq w v u p q r)) (ldkt v (exampleSeq w v u p q r)) :=
  ldkt_displayEquiv (exampleSeq_isPolytree hwv hvu hwu p q r)
    (LKtSeq.mem_activeLabels_of_mem_rel_left (u := v) (by simp [exampleSeq]))
    (LKtSeq.mem_activeLabels_of_mem_rel_right (w := w) (by simp [exampleSeq]))

/-- In the worked example, $\mathsf{D}_v(\Lambda)$ and $\mathsf{D}_u(\Lambda)$ are display
equivalent. -/
theorem exampleSeq_displayEquiv_vu {P : Type u} {L : Type v} {w v u : L} (hwv : w ≠ v)
    (hvu : v ≠ u) (hwu : w ≠ u) (p q r : P) :
    KtDisplayEquiv (ldkt v (exampleSeq w v u p q r)) (ldkt u (exampleSeq w v u p q r)) :=
  ldkt_displayEquiv (exampleSeq_isPolytree hwv hvu hwu p q r)
    (LKtSeq.mem_activeLabels_of_mem_rel_left (u := u) (by simp [exampleSeq]))
    (LKtSeq.mem_activeLabels_of_mem_rel_right (w := v) (by simp [exampleSeq]))

/-- In the worked example, $\mathsf{D}_w(\Lambda)$ and $\mathsf{D}_u(\Lambda)$ are display
equivalent. -/
theorem exampleSeq_displayEquiv_wu {P : Type u} {L : Type v} {w v u : L} (hwv : w ≠ v)
    (hvu : v ≠ u) (hwu : w ≠ u) (p q r : P) :
    KtDisplayEquiv (ldkt w (exampleSeq w v u p q r)) (ldkt u (exampleSeq w v u p q r)) :=
  (exampleSeq_displayEquiv_wv hwv hvu hwu p q r).trans
    (exampleSeq_displayEquiv_vu hwv hvu hwu p q r)

end WorkedExample

/-! ### Theorem `lem:lab-to-dis-kt`: Translating $\mathsf{L(Kt)}$ Proofs into $\mathsf{D(Kt)}$ -/

namespace LKtDeriv

/-- Translating at a fresh leaf label `v` holding only `A` yields `KtNestedSeq.ofFormula A`. -/
lemma ldktAux_fresh_leaf {P : Type u} {L : Type v} {R : Multiset (L × L)}
    {Γ : Multiset (L × KtFormula P)} {w v : L} {A B : KtFormula P}
    (hfresh : v ∉ (⟨R, (w, B) ::ₘ Γ⟩ : LKtSeq P L).activeLabels) :
    ldktAux R ((v, A) ::ₘ Γ) v = KtNestedSeq.ofFormula A := by
  rw [ldktAux_eq,
    (Multiset.eq_zero_iff_forall_notMem (s := fwdNeighbors R v)).mpr fun _ hx ↦
      hfresh (LKtSeq.mem_activeLabels_of_mem_rel_left (mem_fwdNeighbors_iff.mp hx).1),
    (Multiset.eq_zero_iff_forall_notMem (s := bwdNeighbors R v)).mpr fun _ hy ↦
      hfresh (LKtSeq.mem_activeLabels_of_mem_rel_right (mem_bwdNeighbors_iff.mp hy).1),
    LKtSeq.formsAt_cons_self,
    LKtSeq.formsAt_eq_zero_of_forall_ne (Λ := ⟨R, Γ⟩) fun ⟨_, _⟩ hlf hEq ↦ by
      subst hEq; exact hfresh (LKtSeq.mem_activeLabels_of_mem_forms (Multiset.mem_cons_of_mem hlf)),
    Multiset.map_zero, Multiset.cons_zero, KtNestedSeq.ofFormula_def]

/-- Inductive proof translation from any labeled polytree derivation in $\mathsf{L(Kt)}$ to a
$\mathsf{D(Kt)}$ derivation rooted at any active label `u`, translating every rule step-wise via
Lemma `lem:dis-eq-kt`. -/
noncomputable def toDKtDerivOfPolytree {P : Type u} {L : Type v} {Λ : LKtSeq P L}
    (hpoly : Λ.IsPolytree) (d : LKtDeriv Λ) {u : L} (hu : u ∈ Λ.activeLabels) :
    DKtDeriv (ldkt u Λ) := by
  classical
  induction d generalizing u with
  | id R Γ w p =>
    refine (ldkt_displayEquiv hpoly
      (LKtSeq.mem_activeLabels_of_mem_forms (Multiset.mem_cons_self _ _)) hu).toDKtDeriv ?_
    change DKtDeriv (ldktAux R ((w, .posAtom p) ::ₘ (w, .negAtom p) ::ₘ Γ) w)
    rw [ldktAux_cons_form_self hpoly.toPolyforest, ldktAux_cons_form_self hpoly.toPolyforest,
      KtNestedSeq.addForm_comm]
    exact DKtDeriv.id (ldktAux R Γ w) p
  | or R Γ w A B d ih =>
    have hprem := (isPolytreeDeriv_of_isPolytree hpoly (.or R Γ w A B d)).2.root
    have hd := ih hprem (LKtSeq.mem_activeLabels_of_mem_forms (Multiset.mem_cons_self _ _))
    refine (ldkt_displayEquiv hpoly
      (LKtSeq.mem_activeLabels_of_mem_forms (Multiset.mem_cons_self _ _)) hu).toDKtDeriv ?_
    change DKtDeriv (ldktAux R ((w, .or A B) ::ₘ Γ) w)
    rw [ldktAux_cons_form_self hpoly.toPolyforest]
    refine DKtDeriv.or (ldktAux R Γ w) A B ?_
    change DKtDeriv (ldktAux R ((w, A) ::ₘ (w, B) ::ₘ Γ) w) at hd
    rwa [ldktAux_cons_form_self hpoly.toPolyforest, ldktAux_cons_form_self hpoly.toPolyforest,
      KtNestedSeq.addForm_comm] at hd
  | and R Γ w A B d₁ d₂ ih₁ ih₂ =>
    have hpd := isPolytreeDeriv_of_isPolytree hpoly (.and R Γ w A B d₁ d₂)
    have hd₁ := ih₁ hpd.2.1.root (LKtSeq.mem_activeLabels_of_mem_forms (Multiset.mem_cons_self _ _))
    have hd₂ := ih₂ hpd.2.2.root (LKtSeq.mem_activeLabels_of_mem_forms (Multiset.mem_cons_self _ _))
    refine (ldkt_displayEquiv hpoly
      (LKtSeq.mem_activeLabels_of_mem_forms (Multiset.mem_cons_self _ _)) hu).toDKtDeriv ?_
    change DKtDeriv (ldktAux R ((w, .and A B) ::ₘ Γ) w)
    rw [ldktAux_cons_form_self hpoly.toPolyforest]
    change DKtDeriv (ldktAux R ((w, A) ::ₘ Γ) w) at hd₁
    change DKtDeriv (ldktAux R ((w, B) ::ₘ Γ) w) at hd₂
    rw [ldktAux_cons_form_self hpoly.toPolyforest] at hd₁ hd₂
    exact DKtDeriv.and (ldktAux R Γ w) A B hd₁ hd₂
  | dia R Γ w v A d ih =>
    have hprem := (isPolytreeDeriv_of_isPolytree hpoly (.dia R Γ w v A d)).2.root
    have hd := ih hprem (LKtSeq.mem_activeLabels_of_mem_forms (Multiset.mem_cons_self _ _))
    refine (ldkt_displayEquiv hpoly
      (LKtSeq.mem_activeLabels_of_mem_forms (Multiset.mem_cons_self _ _)) hu).toDKtDeriv ?_
    have hpf := hpoly.toPolyforest
    have he : (w, v) ∈ (w, v) ::ₘ R := Multiset.mem_cons_self _ _
    have herase : ((w, v) ::ₘ R).erase (w, v) = R := Multiset.erase_cons_head _ _
    have hpfR : IsPolyforest R := hpf.of_le (Multiset.le_cons_self R _)
    have hnot_wv : ¬ (relGraphAll R).Reachable w v := by
      simpa [herase] using hpf.not_reachable_erase he
    have hnot_vw : ¬ (relGraphAll R).Reachable v w := fun hr ↦ hnot_wv hr.symm
    change DKtDeriv (ldktAux ((w, v) ::ₘ R) ((w, .dia A) ::ₘ Γ) w)
    rw [ldktAux_split_fwd hpf _ he, herase, ldktAux_cons_form_self hpfR Γ w (.dia A),
      ldktAux_cons_form_of_not_reachable hpfR Γ hnot_vw (.dia A)]
    refine DKtDeriv.dia (ldktAux R Γ w) (ldktAux R Γ v) A ?_
    change DKtDeriv (ldktAux ((w, v) ::ₘ R) ((w, .dia A) ::ₘ (v, A) ::ₘ Γ) w) at hd
    rwa [ldktAux_split_fwd hpf _ he, herase, ldktAux_cons_form_self hpfR _ w (.dia A),
      ldktAux_cons_form_of_not_reachable hpfR Γ hnot_wv A,
      ldktAux_cons_form_of_not_reachable hpfR _ hnot_vw (.dia A),
      ldktAux_cons_form_self hpfR Γ v A] at hd
  | pastDia R Γ w v A d ih =>
    have hprem := (isPolytreeDeriv_of_isPolytree hpoly (.pastDia R Γ w v A d)).2.root
    have hd := ih hprem (LKtSeq.mem_activeLabels_of_mem_forms (Multiset.mem_cons_self _ _))
    refine (ldkt_displayEquiv hpoly
      (LKtSeq.mem_activeLabels_of_mem_forms (Multiset.mem_cons_self _ _)) hu).toDKtDeriv ?_
    have hpf := hpoly.toPolyforest
    have he : (v, w) ∈ (v, w) ::ₘ R := Multiset.mem_cons_self _ _
    have herase : ((v, w) ::ₘ R).erase (v, w) = R := Multiset.erase_cons_head _ _
    have hpfR : IsPolyforest R := hpf.of_le (Multiset.le_cons_self R _)
    have hnot_vw : ¬ (relGraphAll R).Reachable v w := by
      simpa [herase] using hpf.not_reachable_erase he
    have hnot_wv : ¬ (relGraphAll R).Reachable w v := fun hr ↦ hnot_vw hr.symm
    change DKtDeriv (ldktAux ((v, w) ::ₘ R) ((w, .pastDia A) ::ₘ Γ) w)
    rw [ldktAux_split_bwd hpf _ he, herase, ldktAux_cons_form_self hpfR Γ w (.pastDia A),
      ldktAux_cons_form_of_not_reachable hpfR Γ hnot_vw (.pastDia A)]
    refine DKtDeriv.pastDia (ldktAux R Γ w) (ldktAux R Γ v) A ?_
    change DKtDeriv (ldktAux ((v, w) ::ₘ R) ((w, .pastDia A) ::ₘ (v, A) ::ₘ Γ) w) at hd
    rwa [ldktAux_split_bwd hpf _ he, herase, ldktAux_cons_form_self hpfR _ w (.pastDia A),
      ldktAux_cons_form_of_not_reachable hpfR Γ hnot_wv A,
      ldktAux_cons_form_of_not_reachable hpfR _ hnot_vw (.pastDia A),
      ldktAux_cons_form_self hpfR Γ v A] at hd
  | box R Γ w v A hfresh _ ih =>
    have hprem := hpoly.add_fresh_leaf (A := A) hfresh (e := (w, v)) (Or.inl rfl)
    have hd := ih hprem (LKtSeq.mem_activeLabels_of_mem_rel_left (Multiset.mem_cons_self _ _))
    refine (ldkt_displayEquiv hpoly
      (LKtSeq.mem_activeLabels_of_mem_forms (Multiset.mem_cons_self _ _)) hu).toDKtDeriv ?_
    have he : (w, v) ∈ (w, v) ::ₘ R := Multiset.mem_cons_self _ _
    have herase : ((w, v) ::ₘ R).erase (w, v) = R := Multiset.erase_cons_head _ _
    have hnot_wv : ¬ (relGraphAll R).Reachable w v := by
      simpa [herase] using hprem.toPolyforest.not_reachable_erase he
    change DKtDeriv (ldktAux R ((w, .box A) ::ₘ Γ) w)
    rw [ldktAux_cons_form_self hpoly.toPolyforest Γ w (.box A)]
    refine DKtDeriv.box (ldktAux R Γ w) A ?_
    change DKtDeriv (ldktAux ((w, v) ::ₘ R) ((v, A) ::ₘ Γ) w) at hd
    rwa [ldktAux_split_fwd hprem.toPolyforest _ he, herase,
      ldktAux_cons_form_of_not_reachable hpoly.toPolyforest Γ hnot_wv A,
      ldktAux_fresh_leaf hfresh] at hd
  | pastBox R Γ w v A hfresh _ ih =>
    have hprem := hpoly.add_fresh_leaf (A := A) hfresh (e := (v, w)) (Or.inr rfl)
    have hd := ih hprem (LKtSeq.mem_activeLabels_of_mem_rel_right (Multiset.mem_cons_self _ _))
    refine (ldkt_displayEquiv hpoly
      (LKtSeq.mem_activeLabels_of_mem_forms (Multiset.mem_cons_self _ _)) hu).toDKtDeriv ?_
    have he : (v, w) ∈ (v, w) ::ₘ R := Multiset.mem_cons_self _ _
    have herase : ((v, w) ::ₘ R).erase (v, w) = R := Multiset.erase_cons_head _ _
    have hnot_wv : ¬ (relGraphAll R).Reachable w v := fun hr ↦ by
      have := hprem.toPolyforest.not_reachable_erase he; rw [herase] at this; exact this hr.symm
    change DKtDeriv (ldktAux R ((w, .pastBox A) ::ₘ Γ) w)
    rw [ldktAux_cons_form_self hpoly.toPolyforest Γ w (.pastBox A)]
    refine DKtDeriv.pastBox (ldktAux R Γ w) A ?_
    change DKtDeriv (ldktAux ((v, w) ::ₘ R) ((v, A) ::ₘ Γ) w) at hd
    rwa [ldktAux_split_bwd hprem.toPolyforest _ he, herase,
      ldktAux_cons_form_of_not_reachable hpoly.toPolyforest Γ hnot_wv A,
      ldktAux_fresh_leaf hfresh] at hd

/-- Theorem `lem:lab-to-dis-kt` (constructive translation): every $\mathsf{L(Kt)}$ proof of a
formula $\emptyset \Rightarrow w : A$ translates step-wise into a $\mathsf{D(Kt)}$ proof of
`KtNestedSeq.ofFormula A`. -/
noncomputable def toDKtDerivFormula {P : Type u} {L : Type v} {w : L} {A : KtFormula P}
    (d : LKtDeriv (⟨0, {(w, A)}⟩ : LKtSeq P L)) : DKtDeriv (KtNestedSeq.ofFormula A) := by
  have hd := toDKtDerivOfPolytree (LKtSeq.IsPolytree.singleton w A) d (u := w) (by simp)
  rwa [ldkt_singleton] at hd

/-- Theorem `lem:lab-to-dis-kt`: every formula provable in $\mathsf{L(Kt)}$ is provable in
$\mathsf{D(Kt)}$. -/
theorem lab_to_dis_kt {P : Type u} {L : Type v} {w : L} {A : KtFormula P}
    (d : LKtDeriv (⟨0, {(w, A)}⟩ : LKtSeq P L)) : Nonempty (DKtDeriv (KtNestedSeq.ofFormula A)) :=
  ⟨d.toDKtDerivFormula⟩

end LKtDeriv

end Papers.arxiv_2312_03426

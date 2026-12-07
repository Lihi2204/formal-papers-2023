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

public import Papers.arxiv_2312_03426.IntuitionisticLabeled
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Intuitionistic Logic IL: Labeled-to-Nested and Nested-to-Sequent Translations

Formalizes the remaining proof-theoretic translations of Section 3.4 of Lyon et al.
(`arXiv:2312.03426`, DOI `10.18778/0138-0680.2025.02`):

- Labeled tree sequents (`IsLabeledTree`), labeled tree derivations with fixed root
  (`IsLabeledTreeDeriv`), and Lemma `lem:refined-labeled-int-is-treelike`
  (`lem_refined_labeled_int_is_treelike`): every $\mathsf{L'(IL)}$ derivation of
  $\emptyset \Rightarrow w : A$ is a labeled tree derivation with fixed root $w$.
- The translation $\mathsf{N}_{\mathsf{Int}}$ (`lnint`, Definition `def:lab-nested-trans`) from
  labeled tree sequents to nested sequents, together with the worked example
  (`lnint_worked_example`, `main_BSL.tex:2719-2723`).
- Lemma `lem:lab-to-nest-int` (`LILPrimeDeriv.toNILDeriv`, `lem_lab_to_nest_int`): translating
  $\mathsf{L(IL)}$ derivations of a formula into $\mathsf{N(IL)}$.
- Lemma `lem:nest-to-seq-int` (`NILDeriv.toSILDeriv_nilFormula`, `lem_nest_to_seq_int`):
  translating $\mathsf{N(IL)}$ derivations of a formula into $\mathsf{S(IL)}$ via the Section 4.1
  formula translation `nilFormula` and cut-admissibility (`SILDeriv.cut`).
- Theorem `thm:lab-to-seq-int` (`thm_lab_to_seq_int`): translating $\mathsf{L(IL)}$ derivations of a
  formula into $\mathsf{S(IL)}$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_03426

universe u v
private lemma multiset_exists_add_singleton {α : Type*} {s : Multiset α} {a : α} (h : a ∈ s) :
    ∃ t, s = t + {a} := by
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem h
  exact ⟨t, by rw [add_comm, Multiset.singleton_add]⟩

/-! ### Section 3.4: Labeled Tree Sequents and Tree-Like Derivations in `L'(IL)` -/

section LabeledTrees
variable {P : Type u} {L : Type v}

/-- Active vertices of a relational multiset `R` together with a designated `root` label
(`main_BSL.tex:2701-2702`). -/
def activeVerts [DecidableEq L] (R : Multiset (L × L)) (root : L) : Finset L :=
  insert root (R.toFinset.image Prod.fst ∪ R.toFinset.image Prod.snd)

/-- Undirected simple graph induced by the relational atoms `R` on `activeVerts R root`. -/
def relGraph [DecidableEq L] (R : Multiset (L × L)) (root : L) :
    SimpleGraph (activeVerts R root) where
  Adj x y := x ≠ y ∧ ((x.1, y.1) ∈ R ∨ (y.1, x.1) ∈ R)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definition of a labeled tree sequent (`main_BSL.tex:2701-2702`): the underlying active graph is
a tree, `rels` has no duplicates or self-loops, `root` has in-degree `0`, every other active label
has a unique parent and is reachable from `root`, and all formula labels are active. -/
structure IsLabeledTree [DecidableEq L] (Λ : LILSeq P L) (root : L) : Prop where
  isTree : (relGraph Λ.rels root).IsTree
  nodup : Λ.rels.Nodup
  loopless : ∀ e ∈ Λ.rels, e.1 ≠ e.2
  root_in_deg : ∀ x, (x, root) ∉ Λ.rels
  unique_parent : ∀ v ∈ activeVerts Λ.rels root, v ≠ root → ∃! p, (p, v) ∈ Λ.rels
  reachable : ∀ v ∈ activeVerts Λ.rels root, DirectedPath Λ.rels root v
  ant_active : ∀ p ∈ Λ.ant, p.1 ∈ activeVerts Λ.rels root
  suc_active : ∀ q ∈ Λ.suc, q.1 ∈ activeVerts Λ.rels root
lemma mem_activeVerts_self [DecidableEq L] (R : Multiset (L × L)) (root : L) :
    root ∈ activeVerts R root := by simp [activeVerts]
lemma fst_mem_activeVerts [DecidableEq L] {R : Multiset (L × L)} {root : L} {e : L × L}
    (he : e ∈ R) : e.1 ∈ activeVerts R root := by
  simp only [activeVerts, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
    Multiset.mem_toFinset]
  exact Or.inr (Or.inl ⟨e, he, rfl⟩)
lemma snd_mem_activeVerts [DecidableEq L] {R : Multiset (L × L)} {root : L} {e : L × L}
    (he : e ∈ R) : e.2 ∈ activeVerts R root := by
  simp only [activeVerts, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
    Multiset.mem_toFinset]
  exact Or.inr (Or.inr ⟨e, he, rfl⟩)
lemma activeVerts_add_edge [DecidableEq L] {R : Multiset (L × L)} {root w u : L}
    (hw : w ∈ activeVerts R root) :
    activeVerts (R + {(w, u)}) root = insert u (activeVerts R root) := by
  ext x
  simp only [activeVerts, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
    Multiset.mem_toFinset, Multiset.mem_add, Multiset.mem_singleton] at hw ⊢
  constructor
  · rintro (rfl | ⟨e, he | rfl, rfl⟩ | ⟨e, he | rfl, rfl⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl ⟨e, he, rfl⟩))
    · exact Or.inr hw
    · exact Or.inr (Or.inr (Or.inr ⟨e, he, rfl⟩))
    · exact Or.inl rfl
  · rintro (rfl | rfl | ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩)
    · exact Or.inr (Or.inr ⟨(w, x), Or.inr rfl, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨e, Or.inl he, rfl⟩)
    · exact Or.inr (Or.inr ⟨e, Or.inl he, rfl⟩)

/-- A singleton sequent `∅ ⇒ w : A` is a labeled tree sequent with root `w`. -/
theorem isLabeledTree_singleton [DecidableEq L] (w : L) (A : IntFormula P) :
    IsLabeledTree ⟨0, 0, {(w, A)}⟩ w where
  isTree := by
    have hne : Nonempty (activeVerts (0 : Multiset (L × L)) w) := ⟨⟨w, mem_activeVerts_self 0 w⟩⟩
    have hsub : Subsingleton (activeVerts (0 : Multiset (L × L)) w) := by
      refine ⟨fun x y ↦ Subtype.ext ?_⟩
      have hx := x.2; have hy := y.2
      simp only [activeVerts, Multiset.toFinset_zero, Finset.image_empty, Finset.union_idempotent,
        Finset.mem_insert, Finset.notMem_empty, or_false] at hx hy
      exact hx.trans hy.symm
    refine ⟨⟨fun x y ↦ ?_⟩, fun x p hp ↦ ?_⟩
    · cases Subsingleton.elim x y; exact SimpleGraph.Reachable.refl x
    · cases p with
      | nil => exact hp.ne_nil rfl
      | @cons _ y _ hadj _ =>
        exact (relGraph (0 : Multiset (L × L)) w).loopless.irrefl x (Subsingleton.elim x y ▸ hadj)
  nodup := Multiset.nodup_zero
  loopless _ h := (Multiset.notMem_zero _ h).elim
  root_in_deg _ h := Multiset.notMem_zero _ h
  unique_parent v hv hne := by exfalso; apply hne; simpa [activeVerts] using hv
  reachable v hv := by
    have hv' : v = w := by simpa [activeVerts] using hv
    subst hv'; exact DirectedPath.refl _ _
  ant_active _ h := (Multiset.notMem_zero _ h).elim
  suc_active q h := by obtain rfl := Multiset.mem_singleton.mp h; exact mem_activeVerts_self 0 w
lemma IsLabeledTree.of_sub_formulas [DecidableEq L] {Λ₁ Λ₂ : LILSeq P L} {root : L}
    (hT : IsLabeledTree Λ₂ root) (hR : Λ₁.rels = Λ₂.rels)
    (hant : ∀ p ∈ Λ₁.ant, p.1 ∈ activeVerts Λ₁.rels root)
    (hsuc : ∀ q ∈ Λ₁.suc, q.1 ∈ activeVerts Λ₁.rels root) : IsLabeledTree Λ₁ root where
  isTree := hR ▸ hT.isTree; nodup := hR ▸ hT.nodup; loopless := hR ▸ hT.loopless
  root_in_deg := hR ▸ hT.root_in_deg; unique_parent := hR ▸ hT.unique_parent
  reachable := hR ▸ hT.reachable; ant_active := hant; suc_active := hsuc
private noncomputable def walkRestrict {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    (emb : V → V') (hemb : Function.Injective emb)
    (hadj : ∀ x y : V, G.Adj x y ↔ G'.Adj (emb x) (emb y)) :
    ∀ {a b : V'} (p : G'.Walk a b),
      (∀ z ∈ p.support, ∃ x : V, emb x = z) →
      ∀ (x₀ y₀ : V), emb x₀ = a → emb y₀ = b → G.Walk x₀ y₀
  | _, _, .nil, _, x₀, y₀, hx₀, hy₀ => by cases hemb (hx₀.trans hy₀.symm); exact .nil
  | _, _, .cons (v := m) hadj' p, hsup, x₀, y₀, hx₀, hy₀ =>
    let hm := hsup m (by simp)
    have hadjG : G.Adj x₀ hm.choose :=
      (hadj x₀ hm.choose).mpr (by simpa [hx₀, hm.choose_spec] using hadj')
    .cons hadjG (walkRestrict emb hemb hadj p (fun z hz ↦ hsup z (by simp [hz]))
      hm.choose y₀ hm.choose_spec hy₀)
private lemma walkRestrict_support {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    (emb : V → V') (hemb : Function.Injective emb)
    (hadj : ∀ x y : V, G.Adj x y ↔ G'.Adj (emb x) (emb y)) :
    ∀ {a b : V'} (p : G'.Walk a b) (hsup : ∀ z ∈ p.support, ∃ x : V, emb x = z)
      (x₀ y₀ : V) (hx₀ : emb x₀ = a) (hy₀ : emb y₀ = b),
      (walkRestrict emb hemb hadj p hsup x₀ y₀ hx₀ hy₀).support.map emb = p.support
  | _, _, .nil, _, x₀, y₀, hx₀, hy₀ => by cases hemb (hx₀.trans hy₀.symm); simp [walkRestrict, hx₀]
  | _, _, .cons (v := m) hadj' p, hsup, x₀, y₀, hx₀, hy₀ => by
    simp only [walkRestrict, SimpleGraph.Walk.support_cons, List.map_cons, hx₀]
    rw [walkRestrict_support emb hemb hadj p (fun z hz ↦ hsup z (by simp [hz])) _ y₀ _ hy₀]
private lemma walkRestrict_edges {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    (emb : V → V') (hemb : Function.Injective emb)
    (hadj : ∀ x y : V, G.Adj x y ↔ G'.Adj (emb x) (emb y)) :
    ∀ {a b : V'} (p : G'.Walk a b) (hsup : ∀ z ∈ p.support, ∃ x : V, emb x = z)
      (x₀ y₀ : V) (hx₀ : emb x₀ = a) (hy₀ : emb y₀ = b),
      (walkRestrict emb hemb hadj p hsup x₀ y₀ hx₀ hy₀).edges.map (Sym2.map emb) = p.edges
  | _, _, .nil, _, x₀, y₀, hx₀, hy₀ => by cases hemb (hx₀.trans hy₀.symm); simp [walkRestrict]
  | _, _, .cons (v := m) hadj' p, hsup, x₀, y₀, hx₀, hy₀ => by
    simp only [walkRestrict, SimpleGraph.Walk.edges_cons, List.map_cons]
    change s(emb x₀, emb (hsup m (by simp)).choose) :: _ = _
    rw [hx₀, (hsup m (by simp)).choose_spec,
      walkRestrict_edges emb hemb hadj p (fun z hz ↦ hsup z (by simp [hz])) _ y₀ _ hy₀]

/-- Bottom-up application of $(\supset_r)$ adds a new leaf `u` attached to `w`, preserving
`IsLabeledTree` (`main_BSL.tex:2887-2889`). -/
theorem IsLabeledTree.add_leaf [DecidableEq L] {R : Multiset (L × L)}
    {Γ Δ : Multiset (L × IntFormula P)} {w u root : L} {A B : IntFormula P}
    (hT : IsLabeledTree ⟨R, Γ, Δ + {(w, A.imp B)}⟩ root)
    (hf : ¬ (LILSeq.mk R Γ (Δ + {(w, A.imp B)})).occurs u) :
    IsLabeledTree ⟨R + {(w, u)}, Γ + {(u, A)}, Δ + {(u, B)}⟩ root := by
  rw [LILSeq.not_occurs_iff] at hf
  have hw : w ∈ activeVerts R root := hT.suc_active (w, A.imp B) (by simp)
  have huw : u ≠ w := fun h ↦ hf.2.2 (w, A.imp B) (by simp) h.symm
  have hu_root : u ≠ root := by
    rintro rfl
    rcases Relation.ReflTransGen.cases_head (hT.reachable w hw) with rfl | ⟨z, hrz, _⟩
    · exact huw rfl
    · exact (hf.1 (u, z) hrz).1 rfl
  have hu_not_act : u ∉ activeVerts R root := by
    simp only [activeVerts, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      Multiset.mem_toFinset]
    rintro (rfl | ⟨e, he, h⟩ | ⟨e, he, h⟩)
    · exact hu_root rfl
    · exact (hf.1 e he).1 h
    · exact (hf.1 e he).2 h
  have hact' : activeVerts (R + {(w, u)}) root = insert u (activeVerts R root) :=
    activeVerts_add_edge hw
  let V := activeVerts R root
  let V' := activeVerts (R + {(w, u)}) root
  have hneV' : Nonempty V' := ⟨⟨root, mem_activeVerts_self _ root⟩⟩
  let G := relGraph R root
  let G' := relGraph (R + {(w, u)}) root
  let emb : V → V' := fun x ↦
    ⟨x.1, by change x.1 ∈ activeVerts _ root; rw [hact']; exact Finset.mem_insert_of_mem x.2⟩
  have hemb : Function.Injective emb := fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : V' → L) h)
  let u' : V' := ⟨u, by change u ∈ activeVerts _ root; rw [hact']; exact Finset.mem_insert_self u V⟩
  let w' : V' := emb ⟨w, hw⟩
  have hadj_emb : ∀ x y : V, G.Adj x y ↔ G'.Adj (emb x) (emb y) := by
    intro x y
    have hxu : x.1 ≠ u := fun h ↦ hu_not_act (h ▸ x.2)
    have hyu : y.1 ≠ u := fun h ↦ hu_not_act (h ▸ y.2)
    simp [G, G', relGraph, emb, hxu, hyu]
  have hadj_u : ∀ z : V', G'.Adj u' z ↔ z = w' := by
    intro z
    constructor
    · rintro ⟨huz, hrel⟩
      have hzu : z.1 ≠ u := fun h ↦ huz (Subtype.ext h.symm)
      simp only [Multiset.mem_add, Multiset.mem_singleton, Prod.mk.injEq] at hrel
      rcases hrel with (h | ⟨_, hzu'⟩) | (h | ⟨hzw, _⟩)
      · exact ((hf.1 (u, z.1) h).1 rfl).elim
      · exact (hzu hzu').elim
      · exact ((hf.1 (z.1, u) h).2 rfl).elim
      · exact Subtype.ext hzw
    · rintro rfl
      refine ⟨fun h ↦ huw (congrArg Subtype.val h), Or.inr ?_⟩; simp [u', w', emb]
  have hconn : G'.Connected := by
    refine ⟨fun x y ↦ ?_⟩
    have hreach_root : ∀ z : V', G'.Reachable (emb ⟨root, mem_activeVerts_self R root⟩) z := by
      intro z
      by_cases hzu : z = u'
      · subst hzu
        obtain ⟨p⟩ := hT.isTree.connected ⟨root, mem_activeVerts_self R root⟩ ⟨w, hw⟩
        have hp' : G'.Walk (emb ⟨root, mem_activeVerts_self R root⟩) w' :=
          p.map ⟨emb, fun h ↦ (hadj_emb _ _).mp h⟩
        exact hp'.reachable.trans (SimpleGraph.Adj.reachable ((hadj_u w').mpr rfl).symm)
      · have hzV : z.1 ∈ V := by
          have hz' : z.1 ∈ insert u (activeVerts R root) := hact' ▸ z.2
          rw [Finset.mem_insert] at hz'
          exact hz'.resolve_left fun h ↦ hzu (Subtype.ext h)
        obtain ⟨p⟩ := hT.isTree.connected ⟨root, mem_activeVerts_self R root⟩ ⟨z.1, hzV⟩
        exact (p.map ⟨emb, fun h ↦ (hadj_emb _ _).mp h⟩).reachable
    exact (hreach_root x).symm.trans (hreach_root y)
  have hacyc : G'.IsAcyclic := by
    intro x c hc
    by_cases hu_mem : u' ∈ c.support
    · let c' := c.rotate u' hu_mem
      have hc' : c'.IsCycle := hc.rotate hu_mem
      have hsnd_adj : G'.Adj u' c'.snd := c'.adj_snd hc'.not_nil
      have hpen_adj : G'.Adj u' c'.penultimate := (c'.adj_penultimate hc'.not_nil).symm
      exact hc'.snd_ne_penultimate (((hadj_u _).mp hsnd_adj).trans ((hadj_u _).mp hpen_adj).symm)
    · have hsubV : ∀ z ∈ c.support, ∃ y : V, emb y = z := by
        intro z hz
        have hz' : z.1 ∈ insert u (activeVerts R root) := hact' ▸ z.2
        rw [Finset.mem_insert] at hz'
        have hzV : z.1 ∈ V := hz'.resolve_left fun h ↦ hu_mem ((Subtype.ext h : z = u') ▸ hz)
        exact ⟨⟨z.1, hzV⟩, Subtype.ext rfl⟩
      obtain ⟨x₀, hx₀⟩ := hsubV x (SimpleGraph.Walk.start_mem_support c)
      let c₀ := walkRestrict emb hemb hadj_emb c hsubV x₀ x₀ hx₀ hx₀
      have hback_cyc : c₀.IsCycle := by
        refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
        · have hnd := hc.isTrail.edges_nodup
          rw [← walkRestrict_edges emb hemb hadj_emb c hsubV x₀ x₀ hx₀ hx₀] at hnd
          exact hnd.of_map _
        · intro hnil
          cases c with
          | nil => exact hc.ne_nil rfl
          | cons _ _ => simp [c₀, walkRestrict] at hnil
        · have hnd : (c₀.support.map emb).tail.Nodup := by
            rw [walkRestrict_support]; exact hc.support_nodup
          have htail : (c₀.support.map emb).tail = c₀.support.tail.map emb := by
            cases c₀.support <;> rfl
          exact (htail ▸ hnd).of_map emb
      exact hT.isTree.isAcyclic _ hback_cyc
  refine ⟨⟨hconn, hacyc⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [add_comm, Multiset.singleton_add, Multiset.nodup_cons]
    exact ⟨fun h ↦ (hf.1 (w, u) h).2 rfl, hT.nodup⟩
  · intro e he
    rcases Multiset.mem_add.mp he with he | he
    · exact hT.loopless e he
    · obtain rfl := Multiset.mem_singleton.mp he; exact huw.symm
  · intro x hx
    rcases Multiset.mem_add.mp hx with hx | hx
    · exact hT.root_in_deg x hx
    · exact hu_root (Prod.mk.inj (Multiset.mem_singleton.mp hx)).2.symm
  · intro v hv hne
    rw [activeVerts_add_edge hw, Finset.mem_insert] at hv
    rcases hv with rfl | hvR
    · refine ⟨w, by simp, fun p hp ↦ ?_⟩
      rcases Multiset.mem_add.mp hp with hp | hp
      · exact ((hf.1 (p, v) hp).2 rfl).elim
      · exact (Prod.mk.inj (Multiset.mem_singleton.mp hp)).1
    · obtain ⟨p, hp, hpuniq⟩ := hT.unique_parent v hvR hne
      refine ⟨p, by simp [hp], fun q hq ↦ ?_⟩
      rcases Multiset.mem_add.mp hq with hq | hq
      · exact hpuniq q hq
      · obtain ⟨_, rfl⟩ := Prod.mk.inj (Multiset.mem_singleton.mp hq); exact (hu_not_act hvR).elim
  · intro v hv
    rw [activeVerts_add_edge hw, Finset.mem_insert] at hv
    rcases hv with rfl | hvR
    · exact ((hT.reachable w hw).mono (fun _ h ↦ Multiset.mem_add.mpr (Or.inl h))).trans
        (DirectedPath.single (by simp))
    · exact (hT.reachable v hvR).mono (fun _ h ↦ Multiset.mem_add.mpr (Or.inl h))
  · intro p hp
    rw [activeVerts_add_edge hw]
    rcases Multiset.mem_add.mp hp with hp | hp
    · exact Finset.mem_insert_of_mem (hT.ant_active p hp)
    · obtain rfl := Multiset.mem_singleton.mp hp; exact Finset.mem_insert_self u _
  · intro q hq
    rw [activeVerts_add_edge hw]
    rcases Multiset.mem_add.mp hq with hq | hq
    · exact Finset.mem_insert_of_mem (hT.suc_active q (by simp [hq]))
    · obtain rfl := Multiset.mem_singleton.mp hq; exact Finset.mem_insert_self u _

/-- Step-indexed directed path `DirectedPathLen R n w u` of exact edge length `n`. -/
inductive DirectedPathLen (R : Multiset (L × L)) : ℕ → L → L → Prop where
  | zero (w : L) : DirectedPathLen R 0 w w
  | succ {n : ℕ} {w u v : L} :
      DirectedPathLen R n w u → (u, v) ∈ R → DirectedPathLen R (n + 1) w v
lemma directedPath_iff_exists_len {R : Multiset (L × L)} {w u : L} :
    DirectedPath R w u ↔ ∃ n, DirectedPathLen R n w u := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, .zero w⟩
    | tail _ he ih => obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, .succ hn he⟩
  · rintro ⟨n, hn⟩
    induction hn with
    | zero _ => exact DirectedPath.refl R _
    | succ _ he ih => exact ih.trans (DirectedPath.single he)
lemma DirectedPathLen.trans {R : Multiset (L × L)} {n m : ℕ} {w u v : L}
    (h₁ : DirectedPathLen R n w u) (h₂ : DirectedPathLen R m u v) :
    DirectedPathLen R (n + m) w v := by
  induction h₂ with
  | zero _ => simpa using h₁
  | succ _ he ih => exact .succ (ih h₁) he
lemma directedPathLen_unique_from_root [DecidableEq L] {Λ : LILSeq P L} {root : L}
    (hT : IsLabeledTree Λ root) :
    ∀ {n m : ℕ} {v : L},
      DirectedPathLen Λ.rels n root v → DirectedPathLen Λ.rels m root v → n = m := by
  intro n
  induction n with
  | zero =>
    intro m v h₁ h₂; cases h₁
    cases h₂ with | zero _ => rfl | succ _ he => exact (hT.root_in_deg _ he).elim
  | succ n ih =>
    intro m v h₁ h₂
    cases h₁ with
    | succ h₁' he₁ =>
      cases h₂ with
      | zero _ => exact (hT.root_in_deg _ he₁).elim
      | succ h₂' he₂ =>
        have hv : v ∈ activeVerts Λ.rels root := snd_mem_activeVerts he₁
        have hne : v ≠ root := fun h ↦ hT.root_in_deg _ (h ▸ he₁)
        obtain ⟨_, _, huniq⟩ := hT.unique_parent v hv hne
        have hu : _ = _ := (huniq _ he₁).trans (huniq _ he₂).symm
        subst hu; exact congrArg Nat.succ (ih h₁' h₂')
lemma edge_not_directedPath_rev [DecidableEq L] {Λ : LILSeq P L} {root v z : L}
    (hT : IsLabeledTree Λ root) (hvz : (v, z) ∈ Λ.rels) :
    ¬ DirectedPath Λ.rels z v := by
  intro hzv
  obtain ⟨n, hn⟩ := directedPath_iff_exists_len.mp (hT.reachable v (fst_mem_activeVerts hvz))
  obtain ⟨k, hk⟩ := directedPath_iff_exists_len.mp hzv
  have heq := directedPathLen_unique_from_root hT hn ((DirectedPathLen.succ hn hvz).trans hk)
  omega
lemma tree_disjoint_child_subtrees [DecidableEq L] {Λ : LILSeq P L} {root p a b x : L}
    (hT : IsLabeledTree Λ root) (hpa : (p, a) ∈ Λ.rels) (hpb : (p, b) ∈ Λ.rels)
    (hab : a ≠ b) (hax : DirectedPath Λ.rels a x) (hbx : DirectedPath Λ.rels b x) : False := by
  obtain ⟨m, hm⟩ := directedPath_iff_exists_len.mp hbx
  clear hbx
  induction m generalizing x with
  | zero =>
    cases hm
    rcases Relation.ReflTransGen.cases_tail hax with rfl | ⟨y, hay, hyb⟩
    · exact hab rfl
    · have hyp : y = p := by
        have hb : b ∈ activeVerts Λ.rels root := snd_mem_activeVerts hpb
        have hne : b ≠ root := fun h ↦ hT.root_in_deg _ (h ▸ hpb)
        obtain ⟨_, _, huniq⟩ := hT.unique_parent b hb hne
        exact (huniq y hyb).trans (huniq p hpb).symm
      subst hyp; exact edge_not_directedPath_rev hT hpa hay
  | succ m ih =>
    cases hm with
    | @succ _ _ y _ hm' hyx =>
      have hx_act : x ∈ activeVerts Λ.rels root := snd_mem_activeVerts hyx
      have hx_ne : x ≠ root := fun h ↦ hT.root_in_deg _ (h ▸ hyx)
      obtain ⟨_, _, huniq⟩ := hT.unique_parent x hx_act hx_ne
      rcases Relation.ReflTransGen.cases_tail hax with rfl | ⟨y', ha_y', hy'x⟩
      · have hyp : y = p := (huniq y hyx).trans (huniq p hpa).symm
        subst hyp
        exact edge_not_directedPath_rev hT hpb (directedPath_iff_exists_len.mpr ⟨m, hm'⟩)
      · have hyy' : y = y' := (huniq y hyx).trans (huniq y' hy'x).symm
        subst hyy'; exact ih ha_y' hm'

/-- Derivation predicate asserting that a `LILPrimeDeriv` tree is a labeled tree derivation with
fixed `root` (`main_BSL.tex:2701-2702`). -/
inductive IsLabeledTreeDeriv [DecidableEq L] (root : L) :
    ∀ {Λ : LILSeq P L}, LILPrimeDeriv Λ → Prop where
  | id {p w u R Γ Δ} :
      IsLabeledTree ⟨R + {(w, u)}, Γ + {(w, .var p)}, Δ + {(u, .var p)}⟩ root →
      IsLabeledTreeDeriv root (.id p w u R Γ Δ)
  | rId {p w u R Γ Δ} {hp : DirectedPath R w u} :
      IsLabeledTree ⟨R, Γ + {(w, .var p)}, Δ + {(u, .var p)}⟩ root →
      IsLabeledTreeDeriv root (.rId p w u R Γ Δ hp)
  | botL {w R Γ Δ} :
      IsLabeledTree ⟨R, Γ + {(w, .bot)}, Δ⟩ root → IsLabeledTreeDeriv root (.botL w R Γ Δ)
  | impR {A B w u R Γ Δ} {hf} {d : LILPrimeDeriv ⟨R + {(w, u)}, Γ + {(u, A)}, Δ + {(u, B)}⟩} :
      IsLabeledTree ⟨R, Γ, Δ + {(w, A.imp B)}⟩ root →
      IsLabeledTreeDeriv root d → IsLabeledTreeDeriv root (.impR hf d)
  | orL {A B w R Γ Δ} {d₁ : LILPrimeDeriv ⟨R, Γ + {(w, A)}, Δ⟩}
      {d₂ : LILPrimeDeriv ⟨R, Γ + {(w, B)}, Δ⟩} :
      IsLabeledTree ⟨R, Γ + {(w, A.or B)}, Δ⟩ root →
      IsLabeledTreeDeriv root d₁ → IsLabeledTreeDeriv root d₂ → IsLabeledTreeDeriv root (.orL d₁ d₂)
  | orR {A B w R Γ Δ} {d : LILPrimeDeriv ⟨R, Γ, Δ + {(w, A)} + {(w, B)}⟩} :
      IsLabeledTree ⟨R, Γ, Δ + {(w, A.or B)}⟩ root →
      IsLabeledTreeDeriv root d → IsLabeledTreeDeriv root (.orR d)
  | andL {A B w R Γ Δ} {d : LILPrimeDeriv ⟨R, Γ + {(w, A)} + {(w, B)}, Δ⟩} :
      IsLabeledTree ⟨R, Γ + {(w, A.and B)}, Δ⟩ root →
      IsLabeledTreeDeriv root d → IsLabeledTreeDeriv root (.andL d)
  | andR {A B w R Γ Δ} {d₁ : LILPrimeDeriv ⟨R, Γ, Δ + {(w, A)}⟩}
      {d₂ : LILPrimeDeriv ⟨R, Γ, Δ + {(w, B)}⟩} :
      IsLabeledTree ⟨R, Γ, Δ + {(w, A.and B)}⟩ root →
      IsLabeledTreeDeriv root d₁ → IsLabeledTreeDeriv root d₂ →
      IsLabeledTreeDeriv root (.andR d₁ d₂)
  | impL {A B w u R Γ Δ} {d₁ : LILPrimeDeriv ⟨R + {(w, u)}, Γ + {(w, A.imp B)} + {(u, B)}, Δ⟩}
      {d₂ : LILPrimeDeriv ⟨R + {(w, u)}, Γ + {(w, A.imp B)}, Δ + {(u, A)}⟩} :
      IsLabeledTree ⟨R + {(w, u)}, Γ + {(w, A.imp B)}, Δ⟩ root →
      IsLabeledTreeDeriv root d₁ → IsLabeledTreeDeriv root d₂ →
      IsLabeledTreeDeriv root (.impL d₁ d₂)
  | pImpL {A B w u R Γ Δ} {hp : DirectedPath R w u}
      {d₁ : LILPrimeDeriv ⟨R, Γ + {(w, A.imp B)} + {(u, B)}, Δ⟩}
      {d₂ : LILPrimeDeriv ⟨R, Γ + {(w, A.imp B)}, Δ + {(u, A)}⟩} :
      IsLabeledTree ⟨R, Γ + {(w, A.imp B)}, Δ⟩ root →
      IsLabeledTreeDeriv root d₁ → IsLabeledTreeDeriv root d₂ →
      IsLabeledTreeDeriv root (.pImpL hp d₁ d₂)

/-- Every `LILPrimeDeriv` whose conclusion is a labeled tree with `root` is a labeled tree
derivation with fixed `root`. -/
theorem LILPrimeDeriv.isLabeledTreeDeriv [DecidableEq L] {root : L} {Λ : LILSeq P L}
    (d : LILPrimeDeriv Λ) (hT : IsLabeledTree Λ root) :
    IsLabeledTreeDeriv root d := by
  induction d with
  | id _ _ _ _ _ _ => exact .id hT
  | rId _ _ _ _ _ _ _ => exact .rId hT
  | botL _ _ _ _ => exact .botL hT
  | @impR _ _ w _ _ _ _ hf _ ih => exact .impR hT (ih (hT.add_leaf hf))
  | @orL A B w R Γ Δ _ _ ih₁ ih₂ =>
    have hact : ∀ X, ∀ p ∈ Γ + {(w, X)}, p.1 ∈ activeVerts R root := fun X p hp ↦
      (Multiset.mem_add.mp hp).elim (fun h ↦ hT.ant_active p (by simp [h]))
        (fun h ↦ by
          obtain rfl := Multiset.mem_singleton.mp h; exact hT.ant_active (w, A.or B) (by simp))
    exact .orL hT (ih₁ (hT.of_sub_formulas (Λ₁ := ⟨R, Γ + {(w, A)}, Δ⟩) rfl (hact A) hT.suc_active))
      (ih₂ (hT.of_sub_formulas (Λ₁ := ⟨R, Γ + {(w, B)}, Δ⟩) rfl (hact B) hT.suc_active))
  | @orR A B w R Γ Δ _ ih =>
    refine .orR hT (ih (hT.of_sub_formulas (Λ₁ := ⟨R, Γ, Δ + {(w, A)} + {(w, B)}⟩)
      rfl hT.ant_active fun q hq ↦ ?_))
    simp only [Multiset.mem_add, Multiset.mem_singleton] at hq
    rcases hq with (hq | rfl) | rfl
    · exact hT.suc_active q (by simp [hq])
    all_goals exact hT.suc_active (w, A.or B) (by simp)
  | @andL A B w R Γ Δ _ ih =>
    refine .andL hT (ih (hT.of_sub_formulas (Λ₁ := ⟨R, Γ + {(w, A)} + {(w, B)}, Δ⟩)
      rfl (fun p hp ↦ ?_) hT.suc_active))
    simp only [Multiset.mem_add, Multiset.mem_singleton] at hp
    rcases hp with (hp | rfl) | rfl
    · exact hT.ant_active p (by simp [hp])
    all_goals exact hT.ant_active (w, A.and B) (by simp)
  | @andR A B w R Γ Δ _ _ ih₁ ih₂ =>
    have hact : ∀ X, ∀ q ∈ Δ + {(w, X)}, q.1 ∈ activeVerts R root := fun X q hq ↦
      (Multiset.mem_add.mp hq).elim (fun h ↦ hT.suc_active q (by simp [h]))
        (fun h ↦ by
          obtain rfl := Multiset.mem_singleton.mp h; exact hT.suc_active (w, A.and B) (by simp))
    exact .andR hT
      (ih₁ (hT.of_sub_formulas (Λ₁ := ⟨R, Γ, Δ + {(w, A)}⟩) rfl hT.ant_active (hact A)))
      (ih₂ (hT.of_sub_formulas (Λ₁ := ⟨R, Γ, Δ + {(w, B)}⟩) rfl hT.ant_active (hact B)))
  | @impL A B w u R Γ Δ _ _ ih₁ ih₂ =>
    have hu : u ∈ activeVerts (R + {(w, u)}) root :=
      snd_mem_activeVerts (Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self _)))
    refine .impL hT
      (ih₁ (hT.of_sub_formulas (Λ₁ := ⟨R + {(w, u)}, Γ + {(w, A.imp B)} + {(u, B)}, Δ⟩) rfl
        (fun p hp ↦ (Multiset.mem_add.mp hp).elim (hT.ant_active p)
          (fun h ↦ by obtain rfl := Multiset.mem_singleton.mp h; exact hu)) hT.suc_active))
      (ih₂ (hT.of_sub_formulas (Λ₁ := ⟨R + {(w, u)}, Γ + {(w, A.imp B)}, Δ + {(u, A)}⟩) rfl
        hT.ant_active fun q hq ↦ (Multiset.mem_add.mp hq).elim (hT.suc_active q)
          (fun h ↦ by obtain rfl := Multiset.mem_singleton.mp h; exact hu)))
  | @pImpL A B w u R Γ Δ hp _ _ ih₁ ih₂ =>
    have hu : u ∈ activeVerts R root := by
      cases hp with
      | refl => exact hT.ant_active (w, A.imp B) (by simp)
      | tail _ he => exact snd_mem_activeVerts he
    refine .pImpL hT
      (ih₁ (hT.of_sub_formulas (Λ₁ := ⟨R, Γ + {(w, A.imp B)} + {(u, B)}, Δ⟩) rfl
        (fun p hp' ↦ (Multiset.mem_add.mp hp').elim (hT.ant_active p)
          (fun h ↦ by obtain rfl := Multiset.mem_singleton.mp h; exact hu)) hT.suc_active))
      (ih₂ (hT.of_sub_formulas (Λ₁ := ⟨R, Γ + {(w, A.imp B)}, Δ + {(u, A)}⟩) rfl
        hT.ant_active fun q hq ↦ (Multiset.mem_add.mp hq).elim (hT.suc_active q)
          (fun h ↦ by obtain rfl := Multiset.mem_singleton.mp h; exact hu)))

/-- Lemma `lem:refined-labeled-int-is-treelike` (`main_BSL.tex:2887-2889`): every derivation of a
formula $w : A$ in $\mathsf{L'(IL)}$ is a labeled tree derivation with fixed root $w$. -/
theorem lem_refined_labeled_int_is_treelike [DecidableEq L] {w : L} {A : IntFormula P}
    (d : LILPrimeDeriv ⟨0, 0, {(w, A)}⟩) :
    IsLabeledTreeDeriv w d :=
  d.isLabeledTreeDeriv (isLabeledTree_singleton w A)

end LabeledTrees

/-! ### Section 3.4: Translation `N_Int` (`lnint`) and Lemma `lem:lab-to-nest-int` -/

section LabeledToNested
variable {P : Type u} {L : Type v}
/-- Antecedent formulas occurring at label `v` in a labeled sequent `Λ`. -/
def antAt [DecidableEq L] (Λ : LILSeq P L) (v : L) : Multiset (IntFormula P) :=
  (Λ.ant.filter (fun p ↦ p.1 = v)).map Prod.snd
/-- Succedent formulas occurring at label `v` in a labeled sequent `Λ`. -/
def sucAt [DecidableEq L] (Λ : LILSeq P L) (v : L) : Multiset (IntFormula P) :=
  (Λ.suc.filter (fun p ↦ p.1 = v)).map Prod.snd
/-- Direct children of label `v` in the relational multiset `R`. -/
def childrenOf [DecidableEq L] (R : Multiset (L × L)) (v : L) : Multiset L :=
  (R.filter (fun e ↦ e.1 = v)).map Prod.snd
/-- Fuel-bounded recursive helper defining the labeled-to-nested translation `lnint`. -/
noncomputable def lnintFuel [DecidableEq L] : ℕ → LILSeq P L → L → IntNestedSeq P
  | 0, Λ, v => .node (antAt Λ v) (sucAt Λ v) 0
  | fuel + 1, Λ, v =>
    .node (antAt Λ v) (sucAt Λ v) ((childrenOf Λ.rels v).map (lnintFuel fuel Λ))

/-- Definition `def:lab-nested-trans` (`main_BSL.tex:2706-2715`): translation
$\mathsf{N}_{\mathsf{Int}}(\Lambda)$ of a labeled tree sequent `Λ` rooted at `v` into an
intuitionistic nested sequent. -/
noncomputable def lnint (Λ : LILSeq P L) (v : L) : IntNestedSeq P := by
  classical
  exact lnintFuel Λ.rels.card Λ v
/-- Finite set of active labels reachable from `v` via directed paths in `R`. -/
noncomputable def descVerts [DecidableEq L] (R : Multiset (L × L)) (v : L) : Finset L := by
  classical
  exact (activeVerts R v).filter (DirectedPath R v)
lemma mem_descVerts_self [DecidableEq L] (R : Multiset (L × L)) (v : L) : v ∈ descVerts R v := by
  simp [descVerts, mem_activeVerts_self, DirectedPath.refl]
lemma card_descVerts_le [DecidableEq L] (R : Multiset (L × L)) (v : L) :
    (descVerts R v).card ≤ R.card + 1 := by
  have hsub : descVerts R v ⊆ insert v (R.toFinset.image Prod.snd) := by
    intro x hx; simp only [descVerts, Finset.mem_filter] at hx
    rcases hx.2 with _ | ⟨_, he⟩
    · exact Finset.mem_insert_self v _
    · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_, Multiset.mem_toFinset.mpr he, rfl⟩)
  calc (descVerts R v).card
      ≤ (insert v (R.toFinset.image Prod.snd)).card := Finset.card_le_card hsub
    _ ≤ (R.toFinset.image Prod.snd).card + 1 := Finset.card_insert_le _ _
    _ ≤ R.toFinset.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
    _ ≤ R.card + 1 := Nat.add_le_add_right (Multiset.toFinset_card_le R) 1
lemma card_descVerts_lt_of_edge [DecidableEq L] {Λ : LILSeq P L} {root v z : L}
    (hT : IsLabeledTree Λ root) (hvz : (v, z) ∈ Λ.rels) :
    (descVerts Λ.rels z).card < (descVerts Λ.rels v).card := by
  refine Finset.card_lt_card ⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩
  · simp only [descVerts, Finset.mem_filter] at hx ⊢
    refine ⟨?_, (DirectedPath.single hvz).trans hx.2⟩
    rcases hx.2 with _ | ⟨_, he⟩
    · exact snd_mem_activeVerts hvz
    · exact snd_mem_activeVerts he
  · have hv := hsub (mem_descVerts_self Λ.rels v); simp only [descVerts, Finset.mem_filter] at hv
    exact edge_not_directedPath_rev hT hvz hv.2
lemma lnintFuel_congr [DecidableEq L] {Λ : LILSeq P L} {root : L} (hT : IsLabeledTree Λ root) :
    ∀ {k₁ k₂ : ℕ} {v : L}, (descVerts Λ.rels v).card ≤ k₁ + 1 →
      (descVerts Λ.rels v).card ≤ k₂ + 1 → lnintFuel k₁ Λ v = lnintFuel k₂ Λ v := by
  have hzero : ∀ {k₂ : ℕ} {v : L}, (descVerts Λ.rels v).card ≤ 1 →
      lnintFuel 0 Λ v = lnintFuel k₂ Λ v := by
    intro k₂ v hk₁
    have hno : childrenOf Λ.rels v = 0 := by
      rw [Multiset.eq_zero_iff_forall_notMem]
      intro z hz
      simp only [childrenOf, Multiset.mem_map, Multiset.mem_filter] at hz
      obtain ⟨e, ⟨he, rfl⟩, rfl⟩ := hz
      have hlt := card_descVerts_lt_of_edge hT he
      have := Finset.one_le_card.mpr ⟨e.2, mem_descVerts_self Λ.rels e.2⟩
      omega
    cases k₂ with
    | zero => rfl
    | succ k₂' => simp [lnintFuel, hno]
  intro k₁
  induction k₁ with
  | zero => intro k₂ v hk₁ _; exact hzero hk₁
  | succ k₁' ih =>
    intro k₂ v hk₁ hk₂
    cases k₂ with
    | zero => exact (hzero hk₂).symm
    | succ k₂' =>
      simp only [lnintFuel]
      congr 1
      refine Multiset.map_congr rfl fun z hz ↦ ?_
      simp only [childrenOf, Multiset.mem_map, Multiset.mem_filter] at hz
      obtain ⟨e, ⟨he, rfl⟩, rfl⟩ := hz
      have hlt := card_descVerts_lt_of_edge hT he
      exact ih (by omega) (by omega)

/-- Recursive unfolding equation for `lnint` on any labeled tree sequent
(Definition `def:lab-nested-trans`, `main_BSL.tex:2706-2715`). -/
theorem lnint_eq [DecidableEq L] {Λ : LILSeq P L} {root : L} (hT : IsLabeledTree Λ root) (v : L) :
    lnint Λ v = .node (antAt Λ v) (sucAt Λ v) ((childrenOf Λ.rels v).map (lnint Λ)) := by
  have hdec : ∀ (d₁ d₂ : DecidableEq L) (k : ℕ) (x : L),
      @lnintFuel P L d₁ k Λ x = @lnintFuel P L d₂ k Λ x := fun d₁ d₂ _ _ ↦ by
    cases Subsingleton.elim d₁ d₂; rfl
  unfold lnint
  simp_rw [hdec _ ‹DecidableEq L›]
  have hk : (descVerts Λ.rels v).card ≤ Λ.rels.card + 1 := card_descVerts_le Λ.rels v
  rw [lnintFuel_congr hT hk (Nat.le_succ_of_le hk)]
  simp only [lnintFuel]

/-- Worked example (`main_BSL.tex:2719-2723`): translating
$\Lambda := w \leq v, v \leq u, v : p, u : p \Rightarrow w : p \supset q, v : r, u : q$
via $\mathsf{N}_{\mathsf{Int}}$ yields
$\emptyset \Rightarrow p \supset q, [p \Rightarrow r, [p \Rightarrow q]]$. -/
theorem lnint_worked_example (p q : P) (r : IntFormula P) (w v u : L)
    (hwv : w ≠ v) (hwu : w ≠ u) (hvu : v ≠ u) :
    lnint ⟨{(w, v)} + {(v, u)}, {(v, .var p)} + {(u, .var p)},
      {(w, (IntFormula.var p).imp (.var q))} + {(v, r)} + {(u, .var q)}⟩ w =
      .node 0 {((IntFormula.var p).imp (.var q))}
        {.node {.var p} {r} {.node {.var p} {.var q} 0}} := by
  classical
  have hcard : ({(w, v)} + {(v, u)} : Multiset (L × L)).card = 2 := by simp
  unfold lnint
  rw [hcard]
  simp [lnintFuel, antAt, sucAt, childrenOf, Multiset.filter_singleton,
    hwv, hwu, hvu, hwv.symm, hwu.symm, hvu.symm]
lemma antAt_of_ne [DecidableEq L] {R : Multiset (L × L)} {Γ Δ : Multiset (L × IntFormula P)}
    {v x : L} (hne : v ≠ x) (A : IntFormula P) :
    antAt ⟨R, Γ + {(v, A)}, Δ⟩ x = antAt ⟨R, Γ, Δ⟩ x := by
  simp [antAt, Multiset.filter_add, Multiset.filter_singleton, hne]
lemma antAt_self [DecidableEq L] {R : Multiset (L × L)} {Γ Δ : Multiset (L × IntFormula P)}
    (v : L) (A : IntFormula P) : antAt ⟨R, Γ + {(v, A)}, Δ⟩ v = antAt ⟨R, Γ, Δ⟩ v + {A} := by
  simp [antAt, Multiset.filter_add, Multiset.filter_singleton]
lemma sucAt_of_ne [DecidableEq L] {R : Multiset (L × L)} {Γ Δ : Multiset (L × IntFormula P)}
    {v x : L} (hne : v ≠ x) (A : IntFormula P) :
    sucAt ⟨R, Γ, Δ + {(v, A)}⟩ x = sucAt ⟨R, Γ, Δ⟩ x := by
  simp [sucAt, Multiset.filter_add, Multiset.filter_singleton, hne]
lemma sucAt_self [DecidableEq L] {R : Multiset (L × L)} {Γ Δ : Multiset (L × IntFormula P)}
    (v : L) (A : IntFormula P) : sucAt ⟨R, Γ, Δ + {(v, A)}⟩ v = sucAt ⟨R, Γ, Δ⟩ v + {A} := by
  simp [sucAt, Multiset.filter_add, Multiset.filter_singleton]
lemma childrenOf_of_ne [DecidableEq L] {R : Multiset (L × L)} {w u x : L} (hne : w ≠ x) :
    childrenOf (R + {(w, u)}) x = childrenOf R x := by
  simp [childrenOf, Multiset.filter_add, Multiset.filter_singleton, hne]
lemma childrenOf_self [DecidableEq L] (R : Multiset (L × L)) (w u : L) :
    childrenOf (R + {(w, u)}) w = childrenOf R w + {u} := by
  simp [childrenOf, Multiset.filter_add, Multiset.filter_singleton]
lemma lnint_congr_subtree [DecidableEq L] {Λ₁ Λ₂ : LILSeq P L} {root x : L}
    (hT₁ : IsLabeledTree Λ₁ root) (hT₂ : IsLabeledTree Λ₂ root)
    (hR : ∀ y z, DirectedPath Λ₁.rels x y → ((y, z) ∈ Λ₁.rels ↔ (y, z) ∈ Λ₂.rels))
    (hant : ∀ y, DirectedPath Λ₁.rels x y → antAt Λ₁ y = antAt Λ₂ y)
    (hsuc : ∀ y, DirectedPath Λ₁.rels x y → sucAt Λ₁ y = sucAt Λ₂ y) :
    lnint Λ₁ x = lnint Λ₂ x := by
  induction hn : (descVerts Λ₁.rels x).card using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    rw [lnint_eq hT₁ x, lnint_eq hT₂ x, hant x (DirectedPath.refl _ _),
      hsuc x (DirectedPath.refl _ _)]
    congr 1
    have hch : childrenOf Λ₁.rels x = childrenOf Λ₂.rels x := by
      have hfilt : Λ₁.rels.filter (fun e ↦ e.1 = x) = Λ₂.rels.filter (fun e ↦ e.1 = x) := by
        rw [Multiset.Nodup.ext (hT₁.nodup.filter _) (hT₂.nodup.filter _)]
        intro e
        simp only [Multiset.mem_filter]
        constructor
        · rintro ⟨he, rfl⟩
          exact ⟨(hR e.1 e.2 (DirectedPath.refl _ _)).mp he, rfl⟩
        · rintro ⟨he, rfl⟩
          exact ⟨(hR e.1 e.2 (DirectedPath.refl _ _)).mpr he, rfl⟩
      simp [childrenOf, hfilt]
    rw [hch]
    refine Multiset.map_congr rfl fun z hz ↦ ?_
    have hxz : (x, z) ∈ Λ₁.rels := by
      rw [← hch] at hz
      simp only [childrenOf, Multiset.mem_map, Multiset.mem_filter] at hz
      obtain ⟨e, ⟨he, rfl⟩, rfl⟩ := hz
      exact he
    have hlt : (descVerts Λ₁.rels z).card < n := hn ▸ card_descVerts_lt_of_edge hT₁ hxz
    exact ih (descVerts Λ₁.rels z).card hlt
      (fun y w hyw ↦ hR y w ((DirectedPath.single hxz).trans hyw))
      (fun y hy ↦ hant y ((DirectedPath.single hxz).trans hy))
      (fun y hy ↦ hsuc y ((DirectedPath.single hxz).trans hy)) rfl

/-- Extract a single-hole nested context `C` at any node `v` reachable from `start` in a labeled
tree, such that modifying formulas at any descendant `u` of `v` corresponds to plugging into `C`. -/
theorem exists_ctx_along_path [DecidableEq L] {Λ : LILSeq P L} {root : L}
    (hT : IsLabeledTree Λ root) {start v : L} (hp : DirectedPath Λ.rels start v) :
    ∃ C : IntNestedCtx P,
      lnint Λ start = C.fill (.node (antAt Λ v) (sucAt Λ v) ((childrenOf Λ.rels v).map (lnint Λ))) ∧
      ∀ (u : L) (Γ' Δ' : Multiset (L × IntFormula P)),
        DirectedPath Λ.rels v u →
        IsLabeledTree ⟨Λ.rels, Γ', Δ'⟩ root →
        (∀ x, x ≠ u → antAt ⟨Λ.rels, Γ', Δ'⟩ x = antAt Λ x) →
        (∀ x, x ≠ u → sucAt ⟨Λ.rels, Γ', Δ'⟩ x = sucAt Λ x) →
        lnint ⟨Λ.rels, Γ', Δ'⟩ start =
          C.fill (.node (antAt ⟨Λ.rels, Γ', Δ'⟩ v) (sucAt ⟨Λ.rels, Γ', Δ'⟩ v)
            ((childrenOf Λ.rels v).map (lnint ⟨Λ.rels, Γ', Δ'⟩))) := by
  induction hp with
  | refl => refine ⟨.hole, lnint_eq hT start, fun _ Γ' Δ' _ hT' _ _ ↦ lnint_eq hT' start⟩
  | @tail p w hp' hpw ih =>
    obtain ⟨C₁, hfill₁, hmod₁⟩ := ih
    obtain ⟨sibs, hsibs⟩ : ∃ sibs, childrenOf Λ.rels p = sibs + {w} :=
      multiset_exists_add_singleton (by
        simp only [childrenOf, Multiset.mem_map, Multiset.mem_filter]
        exact ⟨(p, w), ⟨hpw, rfl⟩, rfl⟩)
    have hsibs_ne : ∀ z ∈ sibs, z ≠ w := by
      intro z hz hzw; subst hzw
      have hnd : (childrenOf Λ.rels p).Nodup := by
        refine (hT.nodup.filter _).map_on fun e₁ he₁ e₂ he₂ heq ↦ ?_
        rw [Multiset.mem_filter] at he₁ he₂
        exact Prod.ext (he₁.2.trans he₂.2.symm) heq
      rw [hsibs, add_comm, Multiset.singleton_add, Multiset.nodup_cons] at hnd
      exact hnd.1 hz
    have hpz_of_mem : ∀ z ∈ sibs, (p, z) ∈ Λ.rels := by
      intro z hz
      have hz' : z ∈ childrenOf Λ.rels p := by rw [hsibs]; simp [hz]
      simp only [childrenOf, Multiset.mem_map, Multiset.mem_filter] at hz'
      obtain ⟨e, ⟨he, rfl⟩, rfl⟩ := hz'
      exact he
    let C₂ : IntNestedCtx P := .child (antAt Λ p) (sucAt Λ p) (sibs.map (lnint Λ)) .hole
    refine ⟨C₁.comp C₂, ?_, ?_⟩
    · rw [IntNestedSeq.IntNestedCtx.fill_comp, hfill₁, hsibs, Multiset.map_add,
        Multiset.map_singleton, lnint_eq hT w]
      rfl
    · intro u Γ' Δ' hwu hT' hant' hsuc'
      have hpu_ne : p ≠ u := fun h ↦ edge_not_directedPath_rev hT (h ▸ hpw) hwu
      have hsibs_eq : sibs.map (lnint ⟨Λ.rels, Γ', Δ'⟩) = sibs.map (lnint Λ) := by
        refine Multiset.map_congr rfl fun z hz ↦ ?_
        exact lnint_congr_subtree hT' hT (fun _ _ _ ↦ Iff.rfl)
          (fun y hyu ↦ hant' y fun h ↦
            tree_disjoint_child_subtrees hT (hpz_of_mem z hz) hpw (hsibs_ne z hz) (h ▸ hyu) hwu)
          (fun y hyu ↦ hsuc' y fun h ↦
            tree_disjoint_child_subtrees hT (hpz_of_mem z hz) hpw (hsibs_ne z hz) (h ▸ hyu) hwu)
      rw [IntNestedSeq.IntNestedCtx.fill_comp,
        hmod₁ u Γ' Δ' ((DirectedPath.single hpw).trans hwu) hT' hant' hsuc',
        hsibs, Multiset.map_add, Multiset.map_singleton, lnint_eq hT' w,
        hant' p hpu_ne, hsuc' p hpu_ne, hsibs_eq]
      rfl

/-- Two-hole context extraction for a strict ancestor-descendant pair `(w, u)` (`w ≠ u`) with
`DirectedPath Λ.rels w u`. -/
theorem exists_ctx_pair [DecidableEq L] {Λ : LILSeq P L} {root w u : L}
    (hT : IsLabeledTree Λ root) (hw : w ∈ activeVerts Λ.rels root)
    (hwu : DirectedPath Λ.rels w u) (hne : w ≠ u) :
    ∃ (C₁ C₂ : IntNestedCtx P) (sibs : Multiset (IntNestedSeq P)),
      ∀ (Γ' Δ' : Multiset (L × IntFormula P)),
        IsLabeledTree ⟨Λ.rels, Γ', Δ'⟩ root →
        (∀ x, x ≠ u → antAt ⟨Λ.rels, Γ', Δ'⟩ x = antAt Λ x) →
        (∀ x, x ≠ u → sucAt ⟨Λ.rels, Γ', Δ'⟩ x = sucAt Λ x) →
        lnint ⟨Λ.rels, Γ', Δ'⟩ root =
          C₁.fill (.node (antAt Λ w) (sucAt Λ w)
            (sibs + {C₂.fill (.node (antAt ⟨Λ.rels, Γ', Δ'⟩ u) (sucAt ⟨Λ.rels, Γ', Δ'⟩ u)
              ((childrenOf Λ.rels u).map (lnint Λ)))})) := by
  rcases Relation.ReflTransGen.cases_head hwu with rfl | ⟨y, hwy, hyu⟩
  · exact (hne rfl).elim
  · obtain ⟨C₁, _, hmod₁⟩ := exists_ctx_along_path hT (hT.reachable w hw)
    obtain ⟨sibsV, hsibsV⟩ : ∃ sibsV, childrenOf Λ.rels w = sibsV + {y} :=
      multiset_exists_add_singleton (by
        simp only [childrenOf, Multiset.mem_map, Multiset.mem_filter]
        exact ⟨(w, y), ⟨hwy, rfl⟩, rfl⟩)
    obtain ⟨C₂, _, hmod₂⟩ := exists_ctx_along_path hT hyu
    refine ⟨C₁, C₂, sibsV.map (lnint Λ), fun Γ' Δ' hT' hant' hsuc' ↦ ?_⟩
    have hsibs_eq : sibsV.map (lnint ⟨Λ.rels, Γ', Δ'⟩) = sibsV.map (lnint Λ) := by
      refine Multiset.map_congr rfl fun z hz ↦ ?_
      have hzu : z ≠ y := by
        intro h; subst h
        have hnd : (childrenOf Λ.rels w).Nodup := by
          refine (hT.nodup.filter _).map_on fun a ha b hb heq ↦ ?_
          rw [Multiset.mem_filter] at ha hb
          exact Prod.ext (ha.2.trans hb.2.symm) heq
        rw [hsibsV, add_comm, Multiset.singleton_add, Multiset.nodup_cons] at hnd
        exact hnd.1 hz
      have hwz : (w, z) ∈ Λ.rels := by
        have hz' : z ∈ childrenOf Λ.rels w := by rw [hsibsV]; simp [hz]
        simp only [childrenOf, Multiset.mem_map, Multiset.mem_filter] at hz'
        obtain ⟨e, ⟨he, rfl⟩, rfl⟩ := hz'
        exact he
      have hno : ∀ x, DirectedPath Λ.rels z x → x ≠ u := fun x hzx hxu ↦
        tree_disjoint_child_subtrees hT hwz hwy hzu (hxu ▸ hzx) hyu
      exact lnint_congr_subtree hT' hT (fun _ _ _ ↦ Iff.rfl)
        (fun x hx ↦ hant' x (hno x hx)) (fun x hx ↦ hsuc' x (hno x hx))
    have hch_u : (childrenOf Λ.rels u).map (lnint ⟨Λ.rels, Γ', Δ'⟩) =
        (childrenOf Λ.rels u).map (lnint Λ) := by
      refine Multiset.map_congr rfl fun z hz ↦ ?_
      simp only [childrenOf, Multiset.mem_map, Multiset.mem_filter] at hz
      obtain ⟨e, ⟨he, heu⟩, rfl⟩ := hz
      have hno : ∀ x, DirectedPath Λ.rels e.2 x → x ≠ u := fun x hzx hxu ↦
        edge_not_directedPath_rev hT (heu ▸ he) (hxu ▸ hzx)
      exact lnint_congr_subtree hT' hT (fun _ _ _ ↦ Iff.rfl)
        (fun x hx ↦ hant' x (hno x hx)) (fun x hx ↦ hsuc' x (hno x hx))
    rw [hmod₁ u Γ' Δ' hwu hT' hant' hsuc', hant' w hne, hsuc' w hne, hsibsV, Multiset.map_add,
      Multiset.map_singleton, hsibs_eq, hmod₂ u Γ' Δ' (DirectedPath.refl _ _) hT' hant' hsuc',
      hch_u]

/-- Shared nested context at `w` when attaching a fresh leaf `(w, u)` in $(\supset_r)$. -/
theorem exists_ctx_add_leaf [DecidableEq L] {R : Multiset (L × L)}
    {Γ Δ : Multiset (L × IntFormula P)} {w u root : L} {A B : IntFormula P}
    (hT : IsLabeledTree ⟨R, Γ, Δ + {(w, A.imp B)}⟩ root)
    (hf : ¬ (LILSeq.mk R Γ (Δ + {(w, A.imp B)})).occurs u) :
    ∃ C : IntNestedCtx P,
      lnint ⟨R, Γ, Δ + {(w, A.imp B)}⟩ root =
        C.fill (.node (antAt ⟨R, Γ, Δ + {(w, A.imp B)}⟩ w)
          (sucAt ⟨R, Γ, Δ + {(w, A.imp B)}⟩ w)
          ((childrenOf R w).map (lnint ⟨R, Γ, Δ + {(w, A.imp B)}⟩))) ∧
      lnint ⟨R + {(w, u)}, Γ + {(u, A)}, Δ + {(u, B)}⟩ root =
        C.fill (.node (antAt ⟨R + {(w, u)}, Γ + {(u, A)}, Δ + {(u, B)}⟩ w)
          (sucAt ⟨R + {(w, u)}, Γ + {(u, A)}, Δ + {(u, B)}⟩ w)
          ((childrenOf (R + {(w, u)}) w).map
            (lnint ⟨R + {(w, u)}, Γ + {(u, A)}, Δ + {(u, B)}⟩))) := by
  have hT' := hT.add_leaf hf
  have hw : w ∈ activeVerts R root := hT.suc_active (w, A.imp B) (by simp)
  have hf' := hf
  rw [LILSeq.not_occurs_iff] at hf'
  have huw : u ≠ w := fun h ↦ hf'.2.2 (w, A.imp B) (by simp) h.symm
  have haux : ∀ {v : L}, DirectedPath R root v → DirectedPath R v w →
      ∃ C : IntNestedCtx P,
        lnint ⟨R, Γ, Δ + {(w, A.imp B)}⟩ root =
          C.fill (.node (antAt ⟨R, Γ, Δ + {(w, A.imp B)}⟩ v)
            (sucAt ⟨R, Γ, Δ + {(w, A.imp B)}⟩ v)
            ((childrenOf R v).map (lnint ⟨R, Γ, Δ + {(w, A.imp B)}⟩))) ∧
        lnint ⟨R + {(w, u)}, Γ + {(u, A)}, Δ + {(u, B)}⟩ root =
          C.fill (.node (antAt ⟨R + {(w, u)}, Γ + {(u, A)}, Δ + {(u, B)}⟩ v)
            (sucAt ⟨R + {(w, u)}, Γ + {(u, A)}, Δ + {(u, B)}⟩ v)
            ((childrenOf (R + {(w, u)}) v).map
              (lnint ⟨R + {(w, u)}, Γ + {(u, A)}, Δ + {(u, B)}⟩))) := by
    intro v hp hvw
    induction hp with
    | refl => exact ⟨.hole, lnint_eq hT root, lnint_eq hT' root⟩
    | @tail p y hp' hpy ih =>
      obtain ⟨C₁, hfill₀, hfill₁⟩ := ih ((DirectedPath.single hpy).trans hvw)
      have hpw_ne : p ≠ w := fun h ↦ edge_not_directedPath_rev hT (h ▸ hpy) hvw
      have hpu_ne : p ≠ u := fun h ↦ (hf'.1 (p, y) hpy).1 h
      obtain ⟨sibs, hsibs⟩ : ∃ sibs, childrenOf R p = sibs + {y} :=
        multiset_exists_add_singleton (by
          simp only [childrenOf, Multiset.mem_map, Multiset.mem_filter]
          exact ⟨(p, y), ⟨hpy, rfl⟩, rfl⟩)
      have hsibs_ne_y : ∀ z ∈ sibs, z ≠ y := by
        intro z hz hzy; subst hzy
        have hnd : (childrenOf R p).Nodup := by
          refine (hT.nodup.filter _).map_on fun e₁ he₁ e₂ he₂ heq ↦ ?_
          rw [Multiset.mem_filter] at he₁ he₂
          exact Prod.ext (he₁.2.trans he₂.2.symm) heq
        rw [hsibs, add_comm, Multiset.singleton_add, Multiset.nodup_cons] at hnd
        exact hnd.1 hz
      have hno_reach_w : ∀ z ∈ sibs, ¬ DirectedPath R z w := by
        intro z hz hzw
        have hpz : (p, z) ∈ R := by
          have hz' : z ∈ childrenOf R p := by rw [hsibs]; simp [hz]
          simp only [childrenOf, Multiset.mem_map, Multiset.mem_filter] at hz'
          obtain ⟨e, ⟨he, rfl⟩, rfl⟩ := hz'
          exact he
        exact tree_disjoint_child_subtrees hT hpz hpy (hsibs_ne_y z hz) hzw hvw
      have hno_reach_u : ∀ z ∈ sibs, ¬ DirectedPath (R + {(w, u)}) z u := by
        intro z hz hzu
        have hzu' : ∀ {a b : L}, DirectedPath (R + {(w, u)}) a b → a ≠ u →
            (b = u ∧ DirectedPath R a w) ∨ DirectedPath R a b := by
          intro a b hab hau
          induction hab with
          | refl => exact Or.inr (DirectedPath.refl R a)
          | @tail m c hmc hcu ih =>
            rcases Multiset.mem_add.mp hcu with hcu | hcu
            · rcases ih with ⟨hm_u, _⟩ | hmc'
              · exact ((hf'.1 (m, c) hcu).1 hm_u).elim
              · exact Or.inr (hmc'.trans (DirectedPath.single hcu))
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Multiset.mem_singleton.mp hcu)
              rcases ih with ⟨hm_u, _⟩ | hmw
              · exact (huw hm_u.symm).elim
              · exact Or.inl ⟨rfl, hmw⟩
        have hzu_ne : z ≠ u := by
          intro h; subst h
          have hz' : z ∈ childrenOf R p := by rw [hsibs]; simp [hz]
          simp only [childrenOf, Multiset.mem_map, Multiset.mem_filter] at hz'
          obtain ⟨e, ⟨he, _⟩, rfl⟩ := hz'
          exact (hf'.1 e he).2 rfl
        rcases hzu' hzu hzu_ne with ⟨_, hzw⟩ | hzuR
        · exact hno_reach_w z hz hzw
        · rcases hzuR with _ | ⟨_, he⟩
          · exact hzu_ne rfl
          · exact (hf'.1 _ he).2 rfl
      have hsibs_eq :
          sibs.map (lnint ⟨R + {(w, u)}, Γ + {(u, A)}, Δ + {(u, B)}⟩) =
            sibs.map (lnint ⟨R, Γ, Δ + {(w, A.imp B)}⟩) := by
        refine Multiset.map_congr rfl fun z hz ↦ ?_
        refine lnint_congr_subtree hT' hT ?_ ?_ ?_
        · intro a b (haz : DirectedPath (R + {(w, u)}) z a)
          refine ⟨fun hab ↦ ?_, fun hab ↦ Multiset.mem_add.mpr (Or.inl hab)⟩
          rcases Multiset.mem_add.mp hab with hab | hab
          · exact hab
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Multiset.mem_singleton.mp hab)
            exact (hno_reach_u z hz (haz.trans (DirectedPath.single (by simp)))).elim
        · intro a haz
          have hau : a ≠ u := fun h ↦ hno_reach_u z hz (h ▸ haz)
          rw [antAt_of_ne hau.symm A]
          rfl
        · intro a haz
          have hau : a ≠ u := fun h ↦ hno_reach_u z hz (h ▸ haz)
          have haw : a ≠ w := fun h ↦
            hno_reach_u z hz ((h ▸ haz).trans (DirectedPath.single (by simp)))
          rw [sucAt_of_ne hau.symm B, sucAt_of_ne haw.symm (A.imp B)]
          rfl
      let C₂ : IntNestedCtx P :=
        .child (antAt ⟨R, Γ, Δ + {(w, A.imp B)}⟩ p)
          (sucAt ⟨R, Γ, Δ + {(w, A.imp B)}⟩ p)
          (sibs.map (lnint ⟨R, Γ, Δ + {(w, A.imp B)}⟩)) .hole
      refine ⟨C₁.comp C₂, ?_, ?_⟩
      · rw [IntNestedSeq.IntNestedCtx.fill_comp, hfill₀, hsibs, Multiset.map_add,
          Multiset.map_singleton, lnint_eq hT y]
        rfl
      · rw [IntNestedSeq.IntNestedCtx.fill_comp, hfill₁,
          childrenOf_of_ne hpw_ne.symm, hsibs, Multiset.map_add, Multiset.map_singleton,
          lnint_eq hT' y, antAt_of_ne hpu_ne.symm A, sucAt_of_ne hpu_ne.symm B,
          ← sucAt_of_ne hpw_ne.symm (A.imp B), hsibs_eq]
        rfl
  exact haux (hT.reachable w hw) (DirectedPath.refl R w)

private lemma lnint_children_congr [DecidableEq L] {Λ₁ Λ₂ : LILSeq P L} {root w : L}
    (hT₁ : IsLabeledTree Λ₁ root) (hT₂ : IsLabeledTree Λ₂ root) (hR : Λ₁.rels = Λ₂.rels)
    (hant : ∀ x, x ≠ w → antAt Λ₁ x = antAt Λ₂ x)
    (hsuc : ∀ x, x ≠ w → sucAt Λ₁ x = sucAt Λ₂ x) :
    (childrenOf Λ₁.rels w).map (lnint Λ₁) = (childrenOf Λ₂.rels w).map (lnint Λ₂) := by
  rw [hR]
  refine Multiset.map_congr rfl fun z hz ↦ ?_
  simp only [childrenOf, Multiset.mem_map, Multiset.mem_filter] at hz
  obtain ⟨⟨a, b⟩, ⟨he, rfl⟩, rfl⟩ := hz
  have hno : ∀ x, DirectedPath Λ₁.rels b x → x ≠ a := fun x hzx hxw ↦
    edge_not_directedPath_rev hT₂ he (hxw ▸ (hR ▸ hzx : DirectedPath Λ₂.rels b x))
  exact lnint_congr_subtree hT₁ hT₂ (fun _ _ _ ↦ by simp [hR])
    (fun x hx ↦ hant x (hno x hx)) (fun x hx ↦ hsuc x (hno x hx))

/-- Lemma `lem:lab-to-nest-int` (`main_BSL.tex:2896-2898`): every derivation in $\mathsf{L'(IL)}$
of a labeled tree sequent $\Lambda$ rooted at `root` translates step-wise into an $\mathsf{N(IL)}$
derivation of $\mathsf{N}_{\mathsf{Int}}(\Lambda)$. -/
theorem LILPrimeDeriv.toNILDeriv [DecidableEq L] {root : L} {Λ : LILSeq P L}
    (d : LILPrimeDeriv Λ) (hT : IsLabeledTree Λ root) :
    NILDeriv (lnint Λ root) := by
  induction d with
  | @id p w u R Γ Δ =>
    have hw : w ∈ activeVerts (R + {(w, u)}) root :=
      fst_mem_activeVerts (Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self _)))
    obtain ⟨C₁, hfill₁, _⟩ := exists_ctx_along_path hT (hT.reachable w hw)
    obtain ⟨sibs, hsibs⟩ : ∃ sibs, childrenOf (R + {(w, u)}) w = sibs + {u} :=
      multiset_exists_add_singleton (by
        simp only [childrenOf, Multiset.mem_map, Multiset.mem_filter]
        exact ⟨(w, u), ⟨by simp, rfl⟩, rfl⟩)
    obtain ⟨Γw, hΓw⟩ : ∃ Γw, antAt ⟨R + {(w, u)}, Γ + {(w, .var p)}, Δ + {(u, .var p)}⟩ w =
        Γw + {.var p} := multiset_exists_add_singleton (by simp [antAt])
    obtain ⟨Δu, hΔu⟩ : ∃ Δu, sucAt ⟨R + {(w, u)}, Γ + {(w, .var p)}, Δ + {(u, .var p)}⟩ u =
        Δu + {.var p} := multiset_exists_add_singleton (by simp [sucAt])
    rw [hfill₁, hsibs, Multiset.map_add, Multiset.map_singleton, lnint_eq hT u, hΓw, hΔu]
    exact .idReach C₁ .hole p Γw _ _ Δu (sibs.map (lnint _)) _
  | @rId p w u R Γ Δ hp =>
    have hw : w ∈ activeVerts R root := hT.ant_active (w, .var p) (by simp)
    obtain ⟨Γw, hΓw⟩ : ∃ Γw, antAt ⟨R, Γ + {(w, .var p)}, Δ + {(u, .var p)}⟩ w =
        Γw + {.var p} := multiset_exists_add_singleton (by simp [antAt])
    obtain ⟨Δu, hΔu⟩ : ∃ Δu, sucAt ⟨R, Γ + {(w, .var p)}, Δ + {(u, .var p)}⟩ u =
        Δu + {.var p} := multiset_exists_add_singleton (by simp [sucAt])
    by_cases hwu : w = u
    · subst hwu; obtain ⟨C₁, hfill₁, _⟩ := exists_ctx_along_path hT (hT.reachable w hw)
      rw [hfill₁, hΓw, hΔu]; exact .idSame C₁ p Γw Δu _
    · obtain ⟨C₁, C₂, sibs, hpair⟩ := exists_ctx_pair hT hw hp hwu
      rw [hpair _ _ hT (fun _ _ ↦ rfl) (fun _ _ ↦ rfl), hΓw, hΔu]
      exact .idReach C₁ C₂ p Γw _ _ Δu sibs _
  | @botL w R Γ Δ =>
    have hw : w ∈ activeVerts R root := hT.ant_active (w, .bot) (by simp)
    obtain ⟨C, hfill, _⟩ := exists_ctx_along_path hT (hT.reachable w hw)
    obtain ⟨Γw, hΓw⟩ : ∃ Γw, antAt ⟨R, Γ + {(w, .bot)}, Δ⟩ w = Γw + {.bot} :=
      multiset_exists_add_singleton (by simp [antAt])
    rw [hfill, hΓw]; exact .botL C Γw _ _
  | @impR A B w u R Γ Δ hf _ ih =>
    have hT' := hT.add_leaf hf
    obtain ⟨C, hfill₀, hfill₁⟩ := exists_ctx_add_leaf hT hf
    have ih' := ih hT'
    rw [hfill₁, childrenOf_self, Multiset.map_add, Multiset.map_singleton] at ih'
    rw [LILSeq.not_occurs_iff] at hf
    have huw : u ≠ w := fun h ↦ hf.2.2 (w, A.imp B) (by simp) h.symm
    have h_u_node : lnint ⟨R + {(w, u)}, Γ + {(u, A)}, Δ + {(u, B)}⟩ u = .node {A} {B} 0 := by
      rw [lnint_eq hT' u]
      have hant_u : antAt ⟨R + {(w, u)}, Γ + {(u, A)}, Δ + {(u, B)}⟩ u = {A} := by
        have h0 : Γ.filter (fun p ↦ p.1 = u) = 0 := by
          rw [Multiset.eq_zero_iff_forall_notMem]
          intro p hp; rw [Multiset.mem_filter] at hp; exact hf.2.1 p hp.1 hp.2
        simp [antAt, Multiset.filter_add, Multiset.filter_singleton, h0]
      have hsuc_u : sucAt ⟨R + {(w, u)}, Γ + {(u, A)}, Δ + {(u, B)}⟩ u = {B} := by
        have h0 : Δ.filter (fun q ↦ q.1 = u) = 0 := by
          rw [Multiset.eq_zero_iff_forall_notMem]
          intro q hq; rw [Multiset.mem_filter] at hq; exact hf.2.2 q (by simp [hq.1]) hq.2
        simp [sucAt, Multiset.filter_add, Multiset.filter_singleton, h0]
      have hch_u : childrenOf (R + {(w, u)}) u = 0 := by
        have h0 : R.filter (fun e ↦ e.1 = u) = 0 := by
          rw [Multiset.eq_zero_iff_forall_notMem]
          intro e he; rw [Multiset.mem_filter] at he; exact (hf.1 e he.1).1 he.2
        simp [childrenOf, Multiset.filter_add, Multiset.filter_singleton, huw.symm, h0]
      rw [hant_u, hsuc_u, hch_u, Multiset.map_zero]
    have h_ch_eq :
        (childrenOf R w).map (lnint ⟨R + {(w, u)}, Γ + {(u, A)}, Δ + {(u, B)}⟩) =
          (childrenOf R w).map (lnint ⟨R, Γ, Δ + {(w, A.imp B)}⟩) := by
      refine Multiset.map_congr rfl fun z hz ↦ ?_
      simp only [childrenOf, Multiset.mem_map, Multiset.mem_filter] at hz
      obtain ⟨e, ⟨he, hew⟩, rfl⟩ := hz
      have havoid : ∀ {x y}, DirectedPath (R + {(w, u)}) x y → x ≠ u → y ≠ u →
          DirectedPath R x y := by
        intro x y hxy hxu hyu
        induction hxy with
        | refl => exact DirectedPath.refl R x
        | tail hxm hmy ih =>
          rcases Multiset.mem_add.mp hmy with hmy | hmy
          · exact (ih fun h ↦ (hf.1 (_, _) hmy).1 h).trans (DirectedPath.single hmy)
          · exact (hyu (Prod.mk.inj (Multiset.mem_singleton.mp hmy)).2).elim
      have hno_u : ∀ a, DirectedPath (R + {(w, u)}) e.2 a → a ≠ u := by
        intro a ha hau; rw [hau] at ha
        rcases ha with _ | ⟨hab, hlast⟩
        · exact (hf.1 e he).2 rfl
        · rcases Multiset.mem_add.mp hlast with hlast | hlast
          · exact (hf.1 (_, u) hlast).2 rfl
          · have hpw : _ = w := (Prod.mk.inj (Multiset.mem_singleton.mp hlast)).1
            rw [hpw] at hab
            exact edge_not_directedPath_rev hT (hew ▸ he) (havoid hab (hf.1 e he).2 huw.symm)
      have hno_w : ∀ a, DirectedPath (R + {(w, u)}) e.2 a → a ≠ w := fun a ha haw ↦
        edge_not_directedPath_rev hT (hew ▸ he) (havoid (haw ▸ ha) (hf.1 e he).2 huw.symm)
      refine lnint_congr_subtree hT' hT ?_ (fun a ha ↦ antAt_of_ne (hno_u a ha).symm A) ?_
      · intro a b (ha : DirectedPath (R + {(w, u)}) e.2 a)
        refine ⟨fun hab ↦ ?_, fun hab ↦ Multiset.mem_add.mpr (Or.inl hab)⟩
        have hbu := hno_u b (ha.trans (DirectedPath.single hab))
        rcases Multiset.mem_add.mp hab with hab | hab
        · exact hab
        · exact (hbu (Prod.mk.inj (Multiset.mem_singleton.mp hab)).2).elim
      · intro a ha
        rw [sucAt_of_ne (hno_w a ha).symm (A.imp B), sucAt_of_ne (hno_u a ha).symm B]; rfl
    rw [h_u_node, antAt_of_ne huw A, sucAt_of_ne huw B, h_ch_eq] at ih'
    rw [hfill₀, sucAt_self]; exact .impR C ih'
  | @orL A B w R Γ Δ _ _ ih₁ ih₂ =>
    have hw : w ∈ activeVerts R root := hT.ant_active (w, A.or B) (by simp)
    obtain ⟨C, hfill, hmod⟩ := exists_ctx_along_path hT (hT.reachable w hw)
    have hact : ∀ X, ∀ p ∈ Γ + {(w, X)}, p.1 ∈ activeVerts R root := fun X p hp ↦
      (Multiset.mem_add.mp hp).elim (fun h ↦ hT.ant_active p (by simp [h]))
        (fun h ↦ by obtain rfl := Multiset.mem_singleton.mp h; exact hw)
    have hT₁ := hT.of_sub_formulas (Λ₁ := ⟨R, Γ + {(w, A)}, Δ⟩) rfl (hact A) hT.suc_active
    have hT₂ := hT.of_sub_formulas (Λ₁ := ⟨R, Γ + {(w, B)}, Δ⟩) rfl (hact B) hT.suc_active
    have e₁ := ih₁ hT₁; have e₂ := ih₂ hT₂
    have hA : ∀ x, x ≠ w → antAt ⟨R, Γ + {(w, A)}, Δ⟩ x = antAt ⟨R, Γ + {(w, A.or B)}, Δ⟩ x :=
      fun x hx ↦ by rw [antAt_of_ne hx.symm, antAt_of_ne hx.symm]
    have hB : ∀ x, x ≠ w → antAt ⟨R, Γ + {(w, B)}, Δ⟩ x = antAt ⟨R, Γ + {(w, A.or B)}, Δ⟩ x :=
      fun x hx ↦ by rw [antAt_of_ne hx.symm, antAt_of_ne hx.symm]
    rw [hmod w (Γ + {(w, A)}) Δ (DirectedPath.refl _ _) hT₁ hA (fun _ _ ↦ rfl),
      lnint_children_congr hT₁ hT rfl hA (fun _ _ ↦ rfl)] at e₁
    rw [hmod w (Γ + {(w, B)}) Δ (DirectedPath.refl _ _) hT₂ hB (fun _ _ ↦ rfl),
      lnint_children_congr hT₂ hT rfl hB (fun _ _ ↦ rfl)] at e₂
    dsimp only at e₁ e₂ hfill; rw [antAt_self] at e₁ e₂; rw [hfill, antAt_self]
    exact .orL C e₁ e₂
  | @orR A B w R Γ Δ _ ih =>
    have hw : w ∈ activeVerts R root := hT.suc_active (w, A.or B) (by simp)
    obtain ⟨C, hfill, hmod⟩ := exists_ctx_along_path hT (hT.reachable w hw)
    have hT₁ := hT.of_sub_formulas (Λ₁ := ⟨R, Γ, Δ + {(w, A)} + {(w, B)}⟩) rfl hT.ant_active
      fun q hq ↦ by
        simp only [Multiset.mem_add, Multiset.mem_singleton] at hq
        rcases hq with (hq | rfl) | rfl
        · exact hT.suc_active q (by simp [hq])
        all_goals exact hw
    have e₁ := ih hT₁
    have hS : ∀ x, x ≠ w →
        sucAt ⟨R, Γ, Δ + {(w, A)} + {(w, B)}⟩ x = sucAt ⟨R, Γ, Δ + {(w, A.or B)}⟩ x :=
      fun x hx ↦ by rw [sucAt_of_ne hx.symm, sucAt_of_ne hx.symm, sucAt_of_ne hx.symm]
    rw [hmod w Γ (Δ + {(w, A)} + {(w, B)}) (DirectedPath.refl _ _) hT₁ (fun _ _ ↦ rfl) hS,
      lnint_children_congr hT₁ hT rfl (fun _ _ ↦ rfl) hS] at e₁
    dsimp only at e₁ hfill; rw [sucAt_self, sucAt_self] at e₁; rw [hfill, sucAt_self]
    exact .orR C e₁
  | @andL A B w R Γ Δ _ ih =>
    have hw : w ∈ activeVerts R root := hT.ant_active (w, A.and B) (by simp)
    obtain ⟨C, hfill, hmod⟩ := exists_ctx_along_path hT (hT.reachable w hw)
    have hT₁ := hT.of_sub_formulas (Λ₁ := ⟨R, Γ + {(w, A)} + {(w, B)}, Δ⟩) rfl
      (fun p hp ↦ by
        simp only [Multiset.mem_add, Multiset.mem_singleton] at hp
        rcases hp with (hp | rfl) | rfl
        · exact hT.ant_active p (by simp [hp])
        all_goals exact hw) hT.suc_active
    have e₁ := ih hT₁
    have hA : ∀ x, x ≠ w →
        antAt ⟨R, Γ + {(w, A)} + {(w, B)}, Δ⟩ x = antAt ⟨R, Γ + {(w, A.and B)}, Δ⟩ x :=
      fun x hx ↦ by rw [antAt_of_ne hx.symm, antAt_of_ne hx.symm, antAt_of_ne hx.symm]
    rw [hmod w (Γ + {(w, A)} + {(w, B)}) Δ (DirectedPath.refl _ _) hT₁ hA (fun _ _ ↦ rfl),
      lnint_children_congr hT₁ hT rfl hA (fun _ _ ↦ rfl)] at e₁
    dsimp only at e₁ hfill; rw [antAt_self, antAt_self] at e₁; rw [hfill, antAt_self]
    exact .andL C e₁
  | @andR A B w R Γ Δ _ _ ih₁ ih₂ =>
    have hw : w ∈ activeVerts R root := hT.suc_active (w, A.and B) (by simp)
    obtain ⟨C, hfill, hmod⟩ := exists_ctx_along_path hT (hT.reachable w hw)
    have hact : ∀ X, ∀ q ∈ Δ + {(w, X)}, q.1 ∈ activeVerts R root := fun X q hq ↦
      (Multiset.mem_add.mp hq).elim (fun h ↦ hT.suc_active q (by simp [h]))
        (fun h ↦ by obtain rfl := Multiset.mem_singleton.mp h; exact hw)
    have hT₁ := hT.of_sub_formulas (Λ₁ := ⟨R, Γ, Δ + {(w, A)}⟩) rfl hT.ant_active (hact A)
    have hT₂ := hT.of_sub_formulas (Λ₁ := ⟨R, Γ, Δ + {(w, B)}⟩) rfl hT.ant_active (hact B)
    have e₁ := ih₁ hT₁; have e₂ := ih₂ hT₂
    have hA : ∀ x, x ≠ w → sucAt ⟨R, Γ, Δ + {(w, A)}⟩ x = sucAt ⟨R, Γ, Δ + {(w, A.and B)}⟩ x :=
      fun x hx ↦ by rw [sucAt_of_ne hx.symm, sucAt_of_ne hx.symm]
    have hB : ∀ x, x ≠ w → sucAt ⟨R, Γ, Δ + {(w, B)}⟩ x = sucAt ⟨R, Γ, Δ + {(w, A.and B)}⟩ x :=
      fun x hx ↦ by rw [sucAt_of_ne hx.symm, sucAt_of_ne hx.symm]
    rw [hmod w Γ (Δ + {(w, A)}) (DirectedPath.refl _ _) hT₁ (fun _ _ ↦ rfl) hA,
      lnint_children_congr hT₁ hT rfl (fun _ _ ↦ rfl) hA] at e₁
    rw [hmod w Γ (Δ + {(w, B)}) (DirectedPath.refl _ _) hT₂ (fun _ _ ↦ rfl) hB,
      lnint_children_congr hT₂ hT rfl (fun _ _ ↦ rfl) hB] at e₂
    dsimp only at e₁ e₂ hfill; rw [sucAt_self] at e₁ e₂; rw [hfill, sucAt_self]
    exact .andR C e₁ e₂
  | @impL A B w u R Γ Δ _ _ ih₁ ih₂ =>
    have hwu_mem : (w, u) ∈ R + {(w, u)} :=
      Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self _))
    have hw : w ∈ activeVerts (R + {(w, u)}) root := fst_mem_activeVerts hwu_mem
    have hu : u ∈ activeVerts (R + {(w, u)}) root := snd_mem_activeVerts hwu_mem
    obtain ⟨C₁, C₂, sibs, hpair⟩ :=
      exists_ctx_pair hT hw (DirectedPath.single (by simp)) (hT.loopless (w, u) (by simp))
    have hT₁ := hT.of_sub_formulas (Λ₁ := ⟨R + {(w, u)}, Γ + {(w, A.imp B)} + {(u, B)}, Δ⟩) rfl
      (fun p hp ↦ (Multiset.mem_add.mp hp).elim (hT.ant_active p)
        (fun h ↦ by obtain rfl := Multiset.mem_singleton.mp h; exact hu)) hT.suc_active
    have hT₂ := hT.of_sub_formulas (Λ₁ := ⟨R + {(w, u)}, Γ + {(w, A.imp B)}, Δ + {(u, A)}⟩) rfl
      hT.ant_active fun q hq ↦ (Multiset.mem_add.mp hq).elim (hT.suc_active q)
        (fun h ↦ by obtain rfl := Multiset.mem_singleton.mp h; exact hu)
    have e₁ := ih₁ hT₁; have e₂ := ih₂ hT₂
    rw [hpair _ _ hT₁ (fun x hx ↦ antAt_of_ne hx.symm B) (fun _ _ ↦ rfl)] at e₁
    rw [hpair _ _ hT₂ (fun _ _ ↦ rfl) (fun x hx ↦ sucAt_of_ne hx.symm A)] at e₂
    dsimp only at e₁ e₂; rw [antAt_self, antAt_self] at e₁; rw [sucAt_self, antAt_self] at e₂
    rw [hpair _ _ hT (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)]; dsimp only; rw [antAt_self]
    exact .impLReach C₁ C₂ e₁ e₂
  | @pImpL A B w u R Γ Δ hp _ _ ih₁ ih₂ =>
    have hw : w ∈ activeVerts R root := hT.ant_active (w, A.imp B) (by simp)
    have hu : u ∈ activeVerts R root := by
      cases hp with | refl => exact hw | tail _ he => exact snd_mem_activeVerts he
    have hT₁ := hT.of_sub_formulas (Λ₁ := ⟨R, Γ + {(w, A.imp B)} + {(u, B)}, Δ⟩) rfl
      (fun p hp' ↦ (Multiset.mem_add.mp hp').elim (hT.ant_active p)
        (fun h ↦ by obtain rfl := Multiset.mem_singleton.mp h; exact hu)) hT.suc_active
    have hT₂ := hT.of_sub_formulas (Λ₁ := ⟨R, Γ + {(w, A.imp B)}, Δ + {(u, A)}⟩) rfl
      hT.ant_active fun q hq ↦ (Multiset.mem_add.mp hq).elim (hT.suc_active q)
        (fun h ↦ by obtain rfl := Multiset.mem_singleton.mp h; exact hu)
    have e₁ := ih₁ hT₁; have e₂ := ih₂ hT₂
    by_cases hwu : w = u
    · subst hwu
      obtain ⟨C, hfill, hmod⟩ := exists_ctx_along_path hT (hT.reachable w hw)
      rw [hmod w (Γ + {(w, A.imp B)} + {(w, B)}) Δ (DirectedPath.refl _ _) hT₁
        (fun x hx ↦ antAt_of_ne hx.symm B) (fun _ _ ↦ rfl),
        lnint_children_congr hT₁ hT rfl (fun x hx ↦ antAt_of_ne hx.symm B) (fun _ _ ↦ rfl)] at e₁
      rw [hmod w (Γ + {(w, A.imp B)}) (Δ + {(w, A)}) (DirectedPath.refl _ _) hT₂
        (fun _ _ ↦ rfl) (fun x hx ↦ sucAt_of_ne hx.symm A),
        lnint_children_congr hT₂ hT rfl (fun _ _ ↦ rfl) (fun x hx ↦ sucAt_of_ne hx.symm A)] at e₂
      dsimp only at e₁ e₂ hfill; rw [antAt_self, antAt_self] at e₁
      rw [sucAt_self, antAt_self] at e₂; rw [hfill, antAt_self]; exact .impLSame C e₁ e₂
    · obtain ⟨C₁, C₂, sibs, hpair⟩ := exists_ctx_pair hT hw hp hwu
      rw [hpair _ _ hT₁ (fun x hx ↦ antAt_of_ne hx.symm B) (fun _ _ ↦ rfl)] at e₁
      rw [hpair _ _ hT₂ (fun _ _ ↦ rfl) (fun x hx ↦ sucAt_of_ne hx.symm A)] at e₂
      dsimp only at e₁ e₂; rw [antAt_self, antAt_self] at e₁; rw [sucAt_self, antAt_self] at e₂
      rw [hpair _ _ hT (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)]; dsimp only; rw [antAt_self]
      exact .impLReach C₁ C₂ e₁ e₂

/-- Lemma `lem:lab-to-nest-int` (`main_BSL.tex:2896-2898`): every derivation of a formula $w : A$
in $\mathsf{L(IL)}$ translates into a derivation of $\emptyset \Rightarrow A$ in
$\mathsf{N(IL)}$. -/
theorem lem_lab_to_nest_int {w : L} {A : IntFormula P} (d : LILDeriv ⟨0, 0, {(w, A)}⟩) :
    NILDeriv (.node 0 {A} 0) := by
  classical
  obtain ⟨d'⟩ := d.toLILPrimeDeriv
  have h := d'.toNILDeriv (isLabeledTree_singleton w A)
  have h0 : lnint ⟨(0 : Multiset (L × L)), 0, {(w, A)}⟩ w = .node 0 {A} 0 := by
    simp [lnint, lnintFuel, antAt, sucAt, Multiset.filter_singleton]
  rwa [h0] at h

end LabeledToNested

/-! ### Section 3.4: Lemma `lem:nest-to-seq-int` and Theorem `thm:lab-to-seq-int` -/

section NestedToSequent
variable {P : Type u}
private lemma sil_castL {Γ₁ Γ₂ Δ : Multiset (IntFormula P)} (h : Γ₁ = Γ₂)
    (d : SILDeriv (Γ₁, Δ)) : SILDeriv (Γ₂, Δ) := h ▸ d
private lemma sil_castR {Γ Δ₁ Δ₂ : Multiset (IntFormula P)} (h : Δ₁ = Δ₂)
    (d : SILDeriv (Γ, Δ₁)) : SILDeriv (Γ, Δ₂) := h ▸ d
lemma sil_top (Γ Δ : Multiset (IntFormula P)) : SILDeriv (Γ, Δ + {.top}) :=
  sil_castL (zero_add Γ) ((SILDeriv.impR (SILDeriv.botL 0 {.bot})).wkLMultiset Γ)
lemma sil_intListAnd_left {l : List (IntFormula P)} {A : IntFormula P} (hA : A ∈ l)
    {Γ Δ : Multiset (IntFormula P)} (d : SILDeriv (Γ + {A}, Δ)) :
    SILDeriv (Γ + {intListAnd l}, Δ) := by
  induction l with
  | nil => simp at hA
  | cons B Bs ih =>
    simp only [intListAnd_cons]; refine SILDeriv.andL ?_
    rcases List.mem_cons.mp hA with rfl | hA'
    · exact sil_castL (by ac_rfl) (d.wkL (intListAnd Bs))
    · exact sil_castL (by ac_rfl) ((ih hA').wkL B)
lemma sil_intListAnd_right {l : List (IntFormula P)} {Γ Δ : Multiset (IntFormula P)}
    (h : ∀ A ∈ l, SILDeriv (Γ, Δ + {A})) : SILDeriv (Γ, Δ + {intListAnd l}) := by
  induction l with
  | nil => exact sil_top Γ Δ
  | cons B Bs ih =>
    simp only [intListAnd_cons]
    exact SILDeriv.andR (h B (by simp)) (ih fun A hA ↦ h A (by simp [hA]))
lemma sil_intListOr_right {l : List (IntFormula P)} {A : IntFormula P} (hA : A ∈ l)
    {Γ Δ : Multiset (IntFormula P)} (d : SILDeriv (Γ, Δ + {A})) :
    SILDeriv (Γ, Δ + {intListOr l}) := by
  induction l with
  | nil => simp at hA
  | cons B Bs ih =>
    simp only [intListOr_cons]; refine SILDeriv.orR ?_
    rcases List.mem_cons.mp hA with rfl | hA'
    · exact sil_castR (by ac_rfl) (d.wkR (intListOr Bs))
    · exact sil_castR (by ac_rfl) ((ih hA').wkR B)
lemma sil_intListOr_left {l : List (IntFormula P)} {Γ Δ : Multiset (IntFormula P)}
    (h : ∀ A ∈ l, SILDeriv (Γ + {A}, Δ)) : SILDeriv (Γ + {intListOr l}, Δ) := by
  induction l with
  | nil => exact SILDeriv.botL Γ Δ
  | cons B Bs ih =>
    simp only [intListOr_cons]
    exact SILDeriv.orL (h B (by simp)) (ih fun A hA ↦ h A (by simp [hA]))
lemma sil_replace_multiset_or {Γ Δ₀ Δ' : Multiset (IntFormula P)} {F : IntFormula P}
    (hsub : ∀ B ∈ Δ', SILDeriv ({B}, {F})) (d : SILDeriv (Γ, Δ₀ + Δ')) :
    SILDeriv (Γ, Δ₀ + {F}) := by
  induction Δ' using Multiset.induction_on generalizing Δ₀ with
  | empty => simpa using d.wkR F
  | cons B Δ'' ih =>
    have d' : SILDeriv (Γ, Δ₀ + Δ'' + {B}) :=
      sil_castR (by rw [← Multiset.singleton_add]; ac_rfl) d
    have hB : SILDeriv (Γ + {B}, Δ₀ + Δ'' + {F}) := sil_castR (by ac_rfl)
      (sil_castL (add_comm _ _) (((hsub B (by simp)).wkLMultiset Γ).wkRMultiset (Δ₀ + Δ'')))
    exact SILDeriv.ctrR (ih (fun C hC ↦ hsub C (Multiset.mem_cons_of_mem hC))
      (sil_castR (by ac_rfl) (SILDeriv.cut B (sil_castR (by ac_rfl) (d'.wkR F)) hB)))
private lemma sil_replace_list_and {l : List (IntFormula P)} {Θ Ω : Multiset (IntFormula P)}
    (d : SILDeriv (Θ + Multiset.ofList l, Ω)) : SILDeriv (Θ + {intListAnd l}, Ω) := by
  induction l generalizing Θ with
  | nil => simpa [intListAnd_nil] using (by simpa using d : SILDeriv (Θ, Ω)).wkL .top
  | cons A As ih =>
    simpa only [intListAnd_cons] using
      SILDeriv.andL (ih (Θ := Θ + {A}) (sil_castL (add_assoc _ _ _).symm d))
lemma nilFormula_node_eq (Γ Δ : Multiset (IntFormula P)) (cs : Multiset (IntNestedSeq P)) :
    nilFormula (.node Γ Δ cs) = (intListAnd Γ.toList).imp
      ((intListOr Δ.toList).or (intListOr (cs.toList.map nilFormula))) := by simp [nilFormula_eq]

private lemma sil_nilFormula_intro_ctx {Θ Γ Δ : Multiset (IntFormula P)}
    {cs : Multiset (IntNestedSeq P)} (d : SILDeriv (Θ + Γ, Δ + cs.map nilFormula)) :
    SILDeriv (Θ, {nilFormula (.node Γ Δ cs)}) := by
  rw [nilFormula_node_eq]
  have h1 : SILDeriv (Θ + Γ, cs.map nilFormula + {intListOr Δ.toList}) :=
    sil_replace_multiset_or
      (fun B hB ↦ sil_intListOr_right (Multiset.mem_toList.mpr hB) (SILDeriv.genId B 0 0))
      (sil_castR (add_comm _ _) d)
  have h2 : SILDeriv (Θ + Γ, {intListOr Δ.toList} + {intListOr (cs.toList.map nilFormula)}) :=
    sil_replace_multiset_or
      (fun F hF ↦ by
        obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.mp hF
        exact sil_intListOr_right (List.mem_map_of_mem (Multiset.mem_toList.mpr hc))
          (SILDeriv.genId (nilFormula c) 0 0)) (sil_castR (add_comm _ _) h1)
  have h3 : SILDeriv (Θ + {intListAnd Γ.toList},
      {(intListOr Δ.toList).or (intListOr (cs.toList.map nilFormula))}) :=
    sil_castR (zero_add _) (SILDeriv.orR (Δ := 0) (sil_castR (by rw [zero_add])
      (sil_replace_list_and (sil_castL (by rw [Multiset.coe_toList]) h2))))
  exact sil_castR (zero_add _) (SILDeriv.impR h3)

/-- Elimination of `nilFormula (.node Γ Δ cs)` in $\mathsf{S(IL)}$. -/
theorem sil_nilFormula_elim (Γ Δ : Multiset (IntFormula P)) (cs : Multiset (IntNestedSeq P)) :
    SILDeriv ({nilFormula (.node Γ Δ cs)} + Γ, Δ + cs.map nilFormula) := by
  rw [nilFormula_node_eq]
  refine sil_castL (add_comm _ _) (SILDeriv.impL (Γ := Γ) ?_ ?_)
  · refine SILDeriv.orL ?_ ?_
    · refine sil_intListOr_left fun B hB ↦ ?_
      obtain ⟨Δ', rfl⟩ := multiset_exists_add_singleton (Multiset.mem_toList.mp hB)
      rw [← nilFormula_node_eq]
      exact sil_castR (by ac_rfl) (sil_castL (by ac_rfl)
        (SILDeriv.genId B ({nilFormula (.node Γ (Δ' + {B}) cs)} + Γ) (Δ' + cs.map nilFormula)))
    · refine sil_intListOr_left fun F hF ↦ ?_
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hF
      obtain ⟨cs', rfl⟩ := multiset_exists_add_singleton (Multiset.mem_toList.mp hc)
      rw [← nilFormula_node_eq, Multiset.map_add, Multiset.map_singleton]
      exact sil_castR (by ac_rfl) (sil_castL (by ac_rfl)
        (SILDeriv.genId (nilFormula c) ({nilFormula (.node Γ Δ (cs' + {c}))} + Γ)
          (Δ + cs'.map nilFormula)))
  · refine sil_intListAnd_right fun A hA ↦ ?_
    obtain ⟨Γ', rfl⟩ := multiset_exists_add_singleton (Multiset.mem_toList.mp hA)
    rw [← nilFormula_node_eq]
    exact sil_castL (by ac_rfl)
      (SILDeriv.genId A ({nilFormula (.node (Γ' + {A}) Δ cs)} + Γ') (Δ + cs.map nilFormula))
private lemma sil_ctx_mono_aux (Θ : Multiset (IntFormula P)) (C : IntNestedCtx P)
    {S₁ S₂ : IntNestedSeq P}
    (hstep : SILDeriv (Θ + C.ancAnts + {nilFormula S₁}, {nilFormula S₂})) :
    SILDeriv (Θ + {nilFormula (C.fill S₁)}, {nilFormula (C.fill S₂)}) := by
  induction C generalizing Θ with
  | hole => simpa using hstep
  | child Γ Δ sibs C' ih =>
    simp only [IntNestedSeq.IntNestedCtx.ancAnts_child, IntNestedSeq.IntNestedCtx.fill_child]
      at hstep ⊢
    refine sil_nilFormula_intro_ctx ?_
    have helim := ((sil_nilFormula_elim Γ Δ (sibs + {C'.fill S₁})).wkLMultiset Θ).wkR
      (nilFormula (C'.fill S₂))
    have hih := ((ih (Θ + Γ) (sil_castL (by ac_rfl) hstep)).wkL
      (nilFormula (.node Γ Δ (sibs + {C'.fill S₁})))).wkRMultiset (Δ + sibs.map nilFormula)
    rw [Multiset.map_add, Multiset.map_singleton] at helim ⊢
    exact SILDeriv.cut (nilFormula (C'.fill S₁))
      (sil_castR (by ac_rfl) (sil_castL (by ac_rfl) helim))
      (sil_castR (by ac_rfl) (sil_castL (by ac_rfl) hih))

/-- Unary monotone lifting of `nilFormula` through a nested sequent context `C`. -/
theorem sil_ctx_mono (C : IntNestedCtx P) {S₁ S₂ : IntNestedSeq P}
    (hstep : SILDeriv (C.ancAnts + {nilFormula S₁}, {nilFormula S₂})) :
    SILDeriv ({nilFormula (C.fill S₁)}, {nilFormula (C.fill S₂)}) :=
  sil_castL (zero_add _) (sil_ctx_mono_aux 0 C (sil_castL (by rw [zero_add]) hstep))
private lemma sil_ctx_mono₂_aux (Θ : Multiset (IntFormula P)) (C : IntNestedCtx P)
    {S₁ S₂ S₃ : IntNestedSeq P}
    (hstep : SILDeriv (Θ + C.ancAnts + {nilFormula S₁} + {nilFormula S₂}, {nilFormula S₃})) :
    SILDeriv (Θ + {nilFormula (C.fill S₁)} + {nilFormula (C.fill S₂)},
      {nilFormula (C.fill S₃)}) := by
  induction C generalizing Θ with
  | hole => simpa using hstep
  | child Γ Δ sibs C' ih =>
    simp only [IntNestedSeq.IntNestedCtx.ancAnts_child, IntNestedSeq.IntNestedCtx.fill_child]
      at hstep ⊢
    refine sil_nilFormula_intro_ctx ?_
    have he₁ := (((sil_nilFormula_elim Γ Δ (sibs + {C'.fill S₁})).wkLMultiset Θ).wkL
      (nilFormula (.node Γ Δ (sibs + {C'.fill S₂})))).wkR (nilFormula (C'.fill S₃))
    have he₂ := (((sil_nilFormula_elim Γ Δ (sibs + {C'.fill S₂})).wkLMultiset Θ).wkL
      (nilFormula (.node Γ Δ (sibs + {C'.fill S₁})))).wkR (nilFormula (C'.fill S₃))
    have hih := (((ih (Θ + Γ) (sil_castL (by ac_rfl) hstep)).wkL
      (nilFormula (.node Γ Δ (sibs + {C'.fill S₁})))).wkL
      (nilFormula (.node Γ Δ (sibs + {C'.fill S₂})))).wkRMultiset (Δ + sibs.map nilFormula)
    rw [Multiset.map_add, Multiset.map_singleton] at he₁ he₂ ⊢
    have he₁' : SILDeriv (Θ + {nilFormula (.node Γ Δ (sibs + {C'.fill S₁}))} +
        {nilFormula (.node Γ Δ (sibs + {C'.fill S₂}))} + Γ + {nilFormula (C'.fill S₂)},
        Δ + (sibs.map nilFormula + {nilFormula (C'.fill S₃)}) + {nilFormula (C'.fill S₁)}) :=
      sil_castR (by ac_rfl) (sil_castL (by ac_rfl) (he₁.wkL (nilFormula (C'.fill S₂))))
    have he₂' : SILDeriv (Θ + {nilFormula (.node Γ Δ (sibs + {C'.fill S₁}))} +
        {nilFormula (.node Γ Δ (sibs + {C'.fill S₂}))} + Γ,
        Δ + (sibs.map nilFormula + {nilFormula (C'.fill S₃)}) + {nilFormula (C'.fill S₂)}) :=
      sil_castR (by ac_rfl) (sil_castL (by ac_rfl) he₂)
    have hih' : SILDeriv (Θ + {nilFormula (.node Γ Δ (sibs + {C'.fill S₁}))} +
        {nilFormula (.node Γ Δ (sibs + {C'.fill S₂}))} + Γ + {nilFormula (C'.fill S₂)} +
        {nilFormula (C'.fill S₁)}, Δ + (sibs.map nilFormula + {nilFormula (C'.fill S₃)})) :=
      sil_castR (by ac_rfl) (sil_castL (by ac_rfl) hih)
    exact SILDeriv.cut (nilFormula (C'.fill S₂)) he₂'
      (SILDeriv.cut (nilFormula (C'.fill S₁)) he₁' hih')

/-- Binary monotone lifting of `nilFormula` through a nested sequent context `C`. -/
theorem sil_ctx_mono₂ (C : IntNestedCtx P) {S₁ S₂ S₃ : IntNestedSeq P}
    (hstep : SILDeriv (C.ancAnts + {nilFormula S₁} + {nilFormula S₂}, {nilFormula S₃})) :
    SILDeriv ({nilFormula (C.fill S₁)} + {nilFormula (C.fill S₂)}, {nilFormula (C.fill S₃)}) :=
  sil_castL (zero_add _) (sil_ctx_mono₂_aux 0 C (sil_castL (by rw [zero_add]) hstep))
private lemma sil_ctx_intro_aux (Θ : Multiset (IntFormula P)) (C : IntNestedCtx P)
    {S₀ : IntNestedSeq P} (h : SILDeriv (Θ + C.ancAnts, {nilFormula S₀})) :
    SILDeriv (Θ, {nilFormula (C.fill S₀)}) := by
  induction C generalizing Θ with
  | hole => simpa using h
  | child Γ Δ sibs C' ih =>
    simp only [IntNestedSeq.IntNestedCtx.ancAnts_child, IntNestedSeq.IntNestedCtx.fill_child]
      at h ⊢
    refine sil_nilFormula_intro_ctx ?_
    have h1 := (ih (Θ + Γ) (sil_castL (by ac_rfl) h)).wkRMultiset (Δ + sibs.map nilFormula)
    rw [Multiset.map_add, Multiset.map_singleton]
    exact sil_castR (by ac_rfl) h1
private lemma sil_ctx_intro (C : IntNestedCtx P) {S₀ : IntNestedSeq P}
    (h : SILDeriv (C.ancAnts, {nilFormula S₀})) :
    SILDeriv (0, {nilFormula (C.fill S₀)}) :=
  sil_ctx_intro_aux 0 C (sil_castL (by rw [zero_add]) h)
private lemma sil_cut_zero_singleton {A B : IntFormula P}
    (h1 : SILDeriv (0, {A})) (h2 : SILDeriv ({A}, {B})) : SILDeriv (0, {B}) :=
  SILDeriv.cut A (sil_castR (add_comm _ _) (h1.wkR B)) (sil_castL (zero_add _).symm h2)
private lemma sil_cut₂_zero_singleton {A₁ A₂ B : IntFormula P}
    (h1 : SILDeriv (0, {A₁})) (h2 : SILDeriv (0, {A₂}))
    (h3 : SILDeriv ({A₁} + {A₂}, {B})) : SILDeriv (0, {B}) :=
  sil_cut_zero_singleton h2
    (SILDeriv.cut A₁ (sil_castR (add_comm _ _) ((h1.wkL A₂).wkR B)) (sil_castL (add_comm _ _) h3))
private lemma sil_hole_step₁ {C : IntNestedCtx P} {S₁ : IntNestedSeq P}
    {Γ Δ : Multiset (IntFormula P)} {cs : Multiset (IntNestedSeq P)}
    (ih : SILDeriv (0, {nilFormula (C.fill S₁)}))
    (hstep : SILDeriv (C.ancAnts + {nilFormula S₁} + Γ, Δ + cs.map nilFormula)) :
    SILDeriv (0, {nilFormula (C.fill (.node Γ Δ cs))}) :=
  sil_cut_zero_singleton ih (sil_ctx_mono C (sil_nilFormula_intro_ctx hstep))
private lemma sil_hole_step₂ {C : IntNestedCtx P} {S₁ S₂ : IntNestedSeq P}
    {Γ Δ : Multiset (IntFormula P)} {cs : Multiset (IntNestedSeq P)}
    (ih₁ : SILDeriv (0, {nilFormula (C.fill S₁)})) (ih₂ : SILDeriv (0, {nilFormula (C.fill S₂)}))
    (hstep : SILDeriv (C.ancAnts + {nilFormula S₁} + {nilFormula S₂} + Γ,
      Δ + cs.map nilFormula)) : SILDeriv (0, {nilFormula (C.fill (.node Γ Δ cs))}) :=
  sil_cut₂_zero_singleton ih₁ ih₂ (sil_ctx_mono₂ C (sil_nilFormula_intro_ctx hstep))

/-- Lemma `lem:nest-to-seq-int` (general form, `main_BSL.tex:2906-2908`): every derivation of a
nested sequent $S$ in $\mathsf{N(IL)}$ translates constructively into an $\mathsf{S(IL)}$ derivation
of its Section 4.1 formula translation $\tau(S)$ (`nilFormula S`). -/
theorem NILDeriv.toSILDeriv_nilFormula {S : IntNestedSeq P} (d : NILDeriv S) :
    SILDeriv (0, {nilFormula S}) := by
  induction d with
  | idSame C p Γ Δ cs =>
    exact sil_ctx_intro C (sil_nilFormula_intro_ctx (Γ := Γ + {.var p}) (Δ := Δ + {.var p})
      (cs := cs) (sil_castR (by ac_rfl) (sil_castL (by ac_rfl)
        (SILDeriv.id p (C.ancAnts + Γ) (Δ + cs.map nilFormula)))))
  | idReach C₁ C₂ p Γ₁ Δ₁ Γ₂ Δ₂ cs₁ cs₂ =>
    rw [← IntNestedSeq.IntNestedCtx.fill_child, ← IntNestedSeq.IntNestedCtx.fill_comp]
    let C := C₁.comp (.child (Γ₁ + {.var p}) Δ₁ cs₁ C₂)
    obtain ⟨A₀, hA₀⟩ := multiset_exists_add_singleton (by simp [C] : IntFormula.var p ∈ C.ancAnts)
    refine sil_ctx_intro C ?_
    rw [hA₀]
    exact sil_nilFormula_intro_ctx (Γ := Γ₂) (Δ := Δ₂ + {.var p}) (cs := cs₂)
      (sil_castR (by ac_rfl) (sil_castL (by ac_rfl)
        (SILDeriv.id p (A₀ + Γ₂) (Δ₂ + cs₂.map nilFormula))))
  | botL C Γ Δ cs =>
    exact sil_ctx_intro C (sil_nilFormula_intro_ctx (Γ := Γ + {.bot}) (Δ := Δ) (cs := cs)
      (sil_castL (by ac_rfl) (SILDeriv.botL (C.ancAnts + Γ) (Δ + cs.map nilFormula))))
  | @orL C A B Γ Δ cs _ _ ih₁ ih₂ =>
    refine sil_hole_step₂ ih₁ ih₂ ?_
    have he₁ := ((sil_nilFormula_elim (Γ + {A}) Δ cs).wkL
      (nilFormula (.node (Γ + {B}) Δ cs))).wkLMultiset C.ancAnts
    have he₂ := ((sil_nilFormula_elim (Γ + {B}) Δ cs).wkL
      (nilFormula (.node (Γ + {A}) Δ cs))).wkLMultiset C.ancAnts
    exact sil_castL (by ac_rfl) (SILDeriv.orL
      (Γ := C.ancAnts + {nilFormula (.node (Γ + {A}) Δ cs)} +
        {nilFormula (.node (Γ + {B}) Δ cs)} + Γ)
      (Δ := Δ + cs.map nilFormula) (A := A) (B := B)
      (sil_castL (by ac_rfl) he₁) (sil_castL (by ac_rfl) he₂))
  | @orR C A B Γ Δ cs _ ih =>
    refine sil_hole_step₁ ih ?_
    have he := (sil_nilFormula_elim Γ (Δ + {A} + {B}) cs).wkLMultiset C.ancAnts
    exact sil_castR (by ac_rfl) (sil_castL (by ac_rfl)
      (SILDeriv.orR (Δ := Δ + cs.map nilFormula) (A := A) (B := B) (sil_castR (by ac_rfl) he)))
  | @andL C A B Γ Δ cs _ ih =>
    refine sil_hole_step₁ ih ?_
    have he := (sil_nilFormula_elim (Γ + {A} + {B}) Δ cs).wkLMultiset C.ancAnts
    exact sil_castL (by ac_rfl) (SILDeriv.andL
      (Γ := C.ancAnts + {nilFormula (.node (Γ + {A} + {B}) Δ cs)} + Γ)
      (Δ := Δ + cs.map nilFormula) (A := A) (B := B) (sil_castL (by ac_rfl) he))
  | @andR C A B Γ Δ cs _ _ ih₁ ih₂ =>
    refine sil_hole_step₂ ih₁ ih₂ ?_
    have he₁ := ((sil_nilFormula_elim Γ (Δ + {A}) cs).wkL
      (nilFormula (.node Γ (Δ + {B}) cs))).wkLMultiset C.ancAnts
    have he₂ := ((sil_nilFormula_elim Γ (Δ + {B}) cs).wkL
      (nilFormula (.node Γ (Δ + {A}) cs))).wkLMultiset C.ancAnts
    exact sil_castR (by ac_rfl) (sil_castL (by ac_rfl) (SILDeriv.andR (Δ := Δ + cs.map nilFormula)
      (A := A) (B := B) (sil_castR (by ac_rfl) (sil_castL (by ac_rfl) he₁))
      (sil_castR (by ac_rfl) (sil_castL (by ac_rfl) he₂))))
  | @impLSame C A B Γ Δ cs _ _ ih₁ ih₂ =>
    refine sil_hole_step₂ ih₁ ih₂ ?_
    have he₁ := ((sil_nilFormula_elim (Γ + {A.imp B} + {B}) Δ cs).wkL
      (nilFormula (.node (Γ + {A.imp B}) (Δ + {A}) cs))).wkLMultiset C.ancAnts
    have he₂ := ((sil_nilFormula_elim (Γ + {A.imp B}) (Δ + {A}) cs).wkL
      (nilFormula (.node (Γ + {A.imp B} + {B}) Δ cs))).wkLMultiset C.ancAnts
    exact sil_castL (by ac_rfl) (SILDeriv.impL
      (Γ := C.ancAnts + {nilFormula (.node (Γ + {A.imp B} + {B}) Δ cs)} +
        {nilFormula (.node (Γ + {A.imp B}) (Δ + {A}) cs)} + Γ)
      (Δ := Δ + cs.map nilFormula) (A := A) (B := B)
      (sil_castL (by ac_rfl) he₁) (sil_castR (by ac_rfl) (sil_castL (by ac_rfl) he₂)))
  | @impLReach C₁ C₂ A B Γ₁ Δ₁ Γ₂ Δ₂ cs₁ cs₂ _ _ ih₁ ih₂ =>
    rw [← IntNestedSeq.IntNestedCtx.fill_child, ← IntNestedSeq.IntNestedCtx.fill_comp] at ih₁ ih₂ ⊢
    let C := C₁.comp (.child (Γ₁ + {A.imp B}) Δ₁ cs₁ C₂)
    obtain ⟨A₀, hA₀⟩ := multiset_exists_add_singleton (by simp [C] : A.imp B ∈ C.ancAnts)
    refine sil_hole_step₂ ih₁ ih₂ ?_
    have he₁ := ((sil_nilFormula_elim (Γ₂ + {B}) Δ₂ cs₂).wkL
      (nilFormula (.node Γ₂ (Δ₂ + {A}) cs₂))).wkLMultiset C.ancAnts
    have he₂ := ((sil_nilFormula_elim Γ₂ (Δ₂ + {A}) cs₂).wkL
      (nilFormula (.node (Γ₂ + {B}) Δ₂ cs₂))).wkLMultiset C.ancAnts
    rw [hA₀] at he₁ he₂ ⊢
    exact sil_castL (by ac_rfl) (SILDeriv.impL
      (Γ := A₀ + {nilFormula (.node (Γ₂ + {B}) Δ₂ cs₂)} +
        {nilFormula (.node Γ₂ (Δ₂ + {A}) cs₂)} + Γ₂)
      (Δ := Δ₂ + cs₂.map nilFormula) (A := A) (B := B)
      (sil_castL (by ac_rfl) he₁) (sil_castR (by ac_rfl) (sil_castL (by ac_rfl) he₂)))
  | @impR C A B Γ Δ cs _ ih =>
    refine sil_hole_step₁ ih ?_
    have he := ((sil_nilFormula_elim Γ Δ (cs + {.node {A} {B} 0})).wkLMultiset
      C.ancAnts).wkR (A.imp B)
    rw [Multiset.map_add, Multiset.map_singleton] at he
    have hchild : SILDeriv ({nilFormula (.node {A} {B} 0)}, {A.imp B}) :=
      sil_castR (zero_add _) (SILDeriv.impR (Δ := 0)
        (sil_castR (zero_add _).symm (by simpa using sil_nilFormula_elim {A} {B} 0)))
    have hchild' : SILDeriv (C.ancAnts + {nilFormula (.node Γ Δ (cs + {.node {A} {B} 0}))} + Γ +
        {nilFormula (.node {A} {B} 0)}, Δ + cs.map nilFormula + {A.imp B}) :=
      sil_castR (by ac_rfl) (sil_castL (by ac_rfl)
        ((hchild.wkLMultiset (C.ancAnts + {nilFormula (.node Γ Δ (cs + {.node {A} {B} 0}))} + Γ))
          |>.wkRMultiset (Δ + cs.map nilFormula)))
    exact sil_castR (by ac_rfl) (sil_castL (by ac_rfl) (SILDeriv.cut
      (nilFormula (.node {A} {B} 0)) (sil_castR (by ac_rfl) (sil_castL (by ac_rfl) he)) hchild'))

/-- Lemma `lem:nest-to-seq-int` (`main_BSL.tex:2906-2908`): every derivation of
$\emptyset \Rightarrow A$ in $\mathsf{N(IL)}$ translates constructively into a derivation of
$\emptyset \Rightarrow A$ in $\mathsf{S(IL)}$. -/
theorem lem_nest_to_seq_int {A : IntFormula P} (d : NILDeriv (.node 0 {A} 0)) :
    SILDeriv (0, {A}) :=
  sil_cut_zero_singleton d.toSILDeriv_nilFormula (by simpa using sil_nilFormula_elim 0 {A} 0)

/-- Theorem `thm:lab-to-seq-int` (`main_BSL.tex:2695-2697`): every proof of a formula $w : A$ in
$\mathsf{L(IL)}$ translates constructively into a proof of $\emptyset \Rightarrow A$ in
$\mathsf{S(IL)}$. -/
theorem thm_lab_to_seq_int {L : Type v} {w : L} {A : IntFormula P}
    (d : LILDeriv ⟨0, 0, {(w, A)}⟩) : SILDeriv (0, {A}) :=
  lem_nest_to_seq_int (lem_lab_to_nest_int d)

end NestedToSequent

end Papers.arxiv_2312_03426

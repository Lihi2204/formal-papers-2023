module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frédérique Bassino, Cyril Nicaud, Pascal
   Weil, "Random Generation of Subgroups of the Modular Group with a Fixed Isomorphism Type",
   arXiv:2310.18923, https://arxiv.org/abs/2310.18923v1, DOI: https://doi.org/10.37236/12559.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_18923.LabeledStallings
import Mathlib.Data.Fintype.Perm

/-!
# Reduction from Labeled Reduced Graphs to Cyclically Reduced Graphs

Section 4.1 (Example 4.1 and Proposition 4.2) of Bassino, Nicaud, and Weil
(`arXiv:2310.18923`): explicit three-way decomposition of labeled `PSL(2, ℤ)`-reduced graphs of
combinatorial type $\tau$ ($n \ge 2$) into rooted `PSL(2, ℤ)`-cyclically reduced graphs and
loop-deleted `PSL(2, ℤ)`-cyclically reduced graphs, the resulting counting identities for
$L(\tau)$ and $H(\tau)$, cyclically reduced subgroup counts, and small-size values for $n = 1, 2$.
-/

namespace Papers.arxiv_2310_18923
public section
open scoped MatrixGroups

/-! ### 1. Root Incidence, Loop Sets, and Cyclically Reduced Predicates -/
section RootPredicates
variable {τ : CombType} {n : ℕ}
theorem LabeledCRGraph.verts_eq (Δ : LabeledCRGraph τ) : Δ.1.verts = Finset.Icc 1 τ.n := by
  rw [(WeakLabeledGraph.isProperlyLabeled_iff Δ.1).mp Δ.2.1, show Δ.1.verts.card = τ.n by
    simpa [WeakLabeledGraph.combType_n] using congr_arg CombType.n Δ.2.2]
/-- Finset of vertices carrying an $a$-loop in a properly labeled cyclically reduced graph. -/
def LabeledCRGraph.aLoops (Δ : LabeledCRGraph τ) : Finset ℕ :=
  Δ.1.verts.filter fun v ↦ Δ.1.aEdge v = some v
theorem LabeledCRGraph.aLoops_def (Δ : LabeledCRGraph τ) :
    Δ.aLoops = Δ.1.verts.filter fun v ↦ Δ.1.aEdge v = some v := by rfl
@[simp] theorem LabeledCRGraph.mem_aLoops_iff (Δ : LabeledCRGraph τ) (v : ℕ) :
    v ∈ Δ.aLoops ↔ Δ.1.aEdge v = some v := by
  rw [aLoops_def, Finset.mem_filter]; exact ⟨And.right, fun h ↦ ⟨(Δ.1.aEdge_mem h).1, h⟩⟩
@[simp] theorem LabeledCRGraph.card_aLoops (Δ : LabeledCRGraph τ) : Δ.aLoops.card = τ.l₂ := by
  rw [aLoops_def, ← WeakLabeledGraph.combType_l₂, Δ.2.2]
/-- Finset of vertices carrying a $b$-loop in a properly labeled cyclically reduced graph. -/
def LabeledCRGraph.bLoops (Δ : LabeledCRGraph τ) : Finset ℕ :=
  Δ.1.verts.filter fun v ↦ Δ.1.bEdge v = some v
theorem LabeledCRGraph.bLoops_def (Δ : LabeledCRGraph τ) :
    Δ.bLoops = Δ.1.verts.filter fun v ↦ Δ.1.bEdge v = some v := by rfl
@[simp] theorem LabeledCRGraph.mem_bLoops_iff (Δ : LabeledCRGraph τ) (v : ℕ) :
    v ∈ Δ.bLoops ↔ Δ.1.bEdge v = some v := by
  rw [bLoops_def, Finset.mem_filter]; exact ⟨And.right, fun h ↦ ⟨(Δ.1.bEdge_mem h).1, h⟩⟩
@[simp] theorem LabeledCRGraph.card_bLoops (Δ : LabeledCRGraph τ) : Δ.bLoops.card = τ.l₃ := by
  rw [bLoops_def, ← WeakLabeledGraph.combType_l₃, Δ.2.2]
/-- Predicate asserting that the root of a `LabeledReducedGraph` is incident to an $a$-edge. -/
def LabeledReducedGraph.rootHasA (Γ : LabeledReducedGraph n) : Prop := (Γ.aEdge Γ.root).isSome
@[simp] theorem LabeledReducedGraph.rootHasA_iff (Γ : LabeledReducedGraph n) :
    Γ.rootHasA ↔ (Γ.aEdge Γ.root).isSome := Iff.rfl
instance instDecidableRootHasA (Γ : LabeledReducedGraph n) : Decidable Γ.rootHasA :=
  inferInstanceAs (Decidable ((Γ.aEdge Γ.root).isSome))
/-- Predicate asserting that the root of a `LabeledReducedGraph` is incident to a $b$-edge. -/
def LabeledReducedGraph.rootHasB (Γ : LabeledReducedGraph n) : Prop :=
  (Γ.bEdge Γ.root).isSome ∨ ∃ u ∈ Finset.Icc 1 n, Γ.bEdge u = some Γ.root
theorem LabeledReducedGraph.rootHasB_iff (Γ : LabeledReducedGraph n) :
    Γ.rootHasB ↔ (Γ.bEdge Γ.root).isSome ∨ ∃ u ∈ Finset.Icc 1 n, Γ.bEdge u = some Γ.root := Iff.rfl
instance instDecidableRootHasB (Γ : LabeledReducedGraph n) : Decidable Γ.rootHasB :=
  inferInstanceAs
    (Decidable ((Γ.bEdge Γ.root).isSome ∨ ∃ u ∈ Finset.Icc 1 n, Γ.bEdge u = some Γ.root))
/-- A `LabeledReducedGraph` is `PSL(2, ℤ)`-cyclically reduced iff its root has both edge types. -/
def LabeledReducedGraph.IsCyclicallyReduced (Γ : LabeledReducedGraph n) : Prop :=
  Γ.rootHasA ∧ Γ.rootHasB
theorem LabeledReducedGraph.isCyclicallyReduced_iff (Γ : LabeledReducedGraph n) :
    Γ.IsCyclicallyReduced ↔ Γ.rootHasA ∧ Γ.rootHasB := Iff.rfl
instance instDecidableIsCyclicallyReduced (Γ : LabeledReducedGraph n) :
    Decidable Γ.IsCyclicallyReduced := inferInstanceAs (Decidable (Γ.rootHasA ∧ Γ.rootHasB))
theorem LabeledReducedGraph.rootHasA_iff_toPSLGraph (Γ : LabeledReducedGraph n) :
    Γ.rootHasA ↔ Γ.toPSLGraph.HasA ⟨Γ.root, Γ.root_mem⟩ := by
  rw [rootHasA_iff, PSLGraph.hasA_iff, ← Γ.toPSLGraph_aEdge ⟨Γ.root, Γ.root_mem⟩, Option.isSome_map]
theorem LabeledReducedGraph.rootHasB_iff_toPSLGraph (Γ : LabeledReducedGraph n) :
    Γ.rootHasB ↔ Γ.toPSLGraph.HasB ⟨Γ.root, Γ.root_mem⟩ := by
  rw [rootHasB_iff, PSLGraph.hasB_iff, ← Γ.toPSLGraph_bEdge ⟨Γ.root, Γ.root_mem⟩, Option.isSome_map]
  refine or_congr_right ⟨fun ⟨u, hu, hbu⟩ ↦ ⟨⟨u, hu⟩, ?_⟩,
    fun ⟨⟨u, hu⟩, hbu⟩ ↦ ⟨u, hu, by simpa [hbu] using (Γ.toPSLGraph_bEdge ⟨u, hu⟩).symm⟩⟩
  rcases Option.map_eq_some_iff.mp ((Γ.toPSLGraph_bEdge ⟨u, hu⟩).trans hbu) with ⟨w, hw, hv⟩
  rwa [show w = ⟨Γ.root, Γ.root_mem⟩ from Subtype.ext hv] at hw
theorem LabeledReducedGraph.isCyclicallyReduced_iff_toPSLGraph (Γ : LabeledReducedGraph n) :
    Γ.IsCyclicallyReduced ↔ Γ.toPSLGraph.IsCyclicallyReduced := by
  rw [isCyclicallyReduced_iff, rootHasA_iff_toPSLGraph, rootHasB_iff_toPSLGraph,
    PSLGraph.isCyclicallyReduced_iff]
  have hred := (PSLGraph.isReduced_iff _ _).mp Γ.toPSLGraph_isReduced
  exact ⟨fun ⟨ha, hb⟩ ↦ ⟨hred.1, fun v ↦ if hv : v = ⟨Γ.root, Γ.root_mem⟩ then hv ▸ ⟨ha, hb⟩
    else hred.2 v hv⟩, fun h ↦ h.2 ⟨Γ.root, Γ.root_mem⟩⟩
private lemma aEdge_root_eq_none {Γ : LabeledReducedGraph n} (hna : ¬Γ.rootHasA) :
    Γ.aEdge Γ.root = none := Option.not_isSome_iff_eq_none.mp hna
private lemma bEdge_root_eq_none {Γ : LabeledReducedGraph n} (hnb : ¬Γ.rootHasB) :
    Γ.bEdge Γ.root = none := Option.not_isSome_iff_eq_none.mp fun h ↦ hnb (.inl h)
private lemma bEdge_ne_root {Γ : LabeledReducedGraph n} (hnb : ¬Γ.rootHasB) (u : ℕ) :
    Γ.bEdge u ≠ some Γ.root := fun hu ↦ hnb (.inr ⟨u, (Γ.bEdge_mem hu).1, hu⟩)
/-- When $n \ge 2$, connectivity ensures that the root is incident to an $a$-edge or $b$-edge. -/
theorem LabeledReducedGraph.rootHasA_or_rootHasB (hn : 2 ≤ n) (Γ : LabeledReducedGraph n) :
    Γ.rootHasA ∨ Γ.rootHasB := by
  by_contra h; push Not at h; rcases h with ⟨hna, hnb⟩
  have hstay : ∀ {v : ℕ}, Relation.ReflTransGen (NatAdj Γ.aEdge Γ.bEdge) Γ.root v → v = Γ.root :=
    fun hp ↦ hp.rec rfl fun {_ c} _ hbc ih ↦ by
      subst ih; rw [natAdj_iff] at hbc; rcases hbc with h | h | h
      exacts [by simp [aEdge_root_eq_none hna] at h, by simp [bEdge_root_eq_none hnb] at h,
        absurd h (bEdge_ne_root hnb c)]
  have h1 := hstay (Γ.connected _ Γ.root_mem 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))
  have h2 := hstay (Γ.connected _ Γ.root_mem 2 (Finset.mem_Icc.mpr ⟨by omega, hn⟩)); omega
end RootPredicates

/-! ### 2. Explicit Root and Loop-Insertion / Loop-Deletion Bijections -/
private lemma card_Icc_of_mem {n r : ℕ} (hr : r ∈ Finset.Icc 1 n) : (Finset.Icc 1 n).card = n := by
  rw [Nat.card_Icc]; have := Finset.mem_Icc.mp hr; omega
private lemma isProperlyLabeled_Icc {W : WeakLabeledGraph} {n r : ℕ} (hv : W.verts = Finset.Icc 1 n)
    (hr : r ∈ Finset.Icc 1 n) : W.IsProperlyLabeled := by
  rw [WeakLabeledGraph.isProperlyLabeled_iff, hv, card_Icc_of_mem hr]
private lemma del_of_loop {f : ℕ → Option ℕ} {r u v : ℕ}
    (h : (if u = r then none else f u) = some v) : u ≠ r ∧ f u = some v :=
  if hu : u = r then by simp [hu] at h else ⟨hu, by simpa [hu] using h⟩
private lemma upd_of_eq_some {f : ℕ → Option ℕ} {r u v : ℕ} (h0 : f r = none)
    (h : f u = some v) : (if u = r then some r else f u) = some v := by
  simp [show u ≠ r from fun e ↦ by simp [e, h0] at h, h]
private lemma upd_mem {n r : ℕ} {f : ℕ → Option ℕ} (hr : r ∈ Finset.Icc 1 n)
    (hf : ∀ {u v}, f u = some v → u ∈ Finset.Icc 1 n ∧ v ∈ Finset.Icc 1 n) {u v : ℕ}
    (h : (if u = r then some r else f u) = some v) : u ∈ Finset.Icc 1 n ∧ v ∈ Finset.Icc 1 n := by
  split_ifs at h with hu; exacts [Option.some.inj h ▸ ⟨hu ▸ hr, hr⟩, hf h]
private lemma ite_restore {f : ℕ → Option ℕ} {r : ℕ} {o₁ o₂ : Option ℕ} (h : f r = o₁) :
    (fun v ↦ if v = r then o₁ else if v = r then o₂ else f v) = f :=
  funext fun v ↦ by split_ifs with hvr; exacts [hvr ▸ h.symm, rfl]
private lemma reflTransGen_of_step_eq_or {R₁ R₂ : ℕ → ℕ → Prop}
    (hstep : ∀ {x y : ℕ}, R₁ x y → x = y ∨ R₂ x y) {u v : ℕ}
    (hp : Relation.ReflTransGen R₁ u v) : Relation.ReflTransGen R₂ u v :=
  hp.rec .refl fun _ hbc ih ↦ (hstep hbc).elim (fun h ↦ h ▸ ih) (fun h ↦ .tail ih h)
private lemma sigma_subtype_ext {α : Type*} {P : α → ℕ → Prop} {a b : α}
    {x : { v : ℕ // P a v }} {y : { v : ℕ // P b v }} (hab : a = b) (hxy : x.1 = y.1) :
    (⟨a, x⟩ : Σ c, { v : ℕ // P c v }) = ⟨b, y⟩ := by subst hab; congr 1; exact Subtype.ext hxy
private lemma card_filter_insert_one {S : Finset ℕ} {r : ℕ} (hr : r ∈ S) {p q : ℕ → Prop}
    [DecidablePred p] [DecidablePred q] (hp : ¬p r) (hq : q r)
    (hrest : ∀ v ∈ S, v ≠ r → (p v ↔ q v)) : (S.filter q).card = (S.filter p).card + 1 := by
  rw [show S.filter q = insert r (S.filter p) by
    ext v; by_cases hvr : v = r; · subst hvr; simp [hr, hp, hq]
    · by_cases hv : v ∈ S <;> simp [hv, hvr, hrest v], Finset.card_insert_of_notMem (by simp [hp])]
private lemma combType_eq_mk_of {n : ℕ} {W : WeakLabeledGraph} {Γ : LabeledReducedGraph n}
    {l₂' l₃' : ℕ} (hv : W.verts = Finset.Icc 1 n) (hr : ∃ r, r ∈ Finset.Icc 1 n)
    (hk₂ : ∀ v ∈ Finset.Icc 1 n,
      ((W.aEdge v).isSome ∧ W.aEdge v ≠ some v) ↔ ((Γ.aEdge v).isSome ∧ Γ.aEdge v ≠ some v))
    (hk₃ : ∀ v ∈ Finset.Icc 1 n, (∃ w ≠ v, W.bEdge v = some w ∧ W.bEdge w = none) ↔
      (∃ w ≠ v, Γ.bEdge v = some w ∧ Γ.bEdge w = none))
    (hl₂ : ((Finset.Icc 1 n).filter fun v ↦ W.aEdge v = some v).card = l₂')
    (hl₃ : ((Finset.Icc 1 n).filter fun v ↦ W.bEdge v = some v).card = l₃') :
    W.combType = ⟨Γ.combType.n, Γ.combType.k₂, Γ.combType.k₃, l₂', l₃'⟩ := by
  classical
  rcases hr with ⟨r, hr⟩
  ext <;> simp only [WeakLabeledGraph.combType_n, WeakLabeledGraph.combType_k₂,
    WeakLabeledGraph.combType_k₃, WeakLabeledGraph.combType_l₂, WeakLabeledGraph.combType_l₃,
    LabeledReducedGraph.combType_n, LabeledReducedGraph.combType_k₂,
    LabeledReducedGraph.combType_k₃, hv, card_Icc_of_mem hr, hl₂, hl₃]
  · congr 1; exact congr_arg Finset.card (Finset.filter_congr hk₂)
  · exact congr_arg Finset.card (Finset.filter_congr hk₃)
private lemma combType_eq_of_eq {n : ℕ} {W : WeakLabeledGraph} {Γ : LabeledReducedGraph n}
    (hv : W.verts = Finset.Icc 1 n) (ha : W.aEdge = Γ.aEdge) (hb : W.bEdge = Γ.bEdge) :
    W.combType = Γ.combType :=
  combType_eq_mk_of hv ⟨Γ.root, Γ.root_mem⟩ (fun _ _ ↦ by rw [ha]) (fun _ _ ↦ by rw [hb])
    (by rw [ha, LabeledReducedGraph.combType_l₂]) (by rw [hb, LabeledReducedGraph.combType_l₃])
private lemma combType_toggleALoop {n : ℕ} (r : ℕ) (W : WeakLabeledGraph)
    (Γ : LabeledReducedGraph n) (hv : W.verts = Finset.Icc 1 n) (hr : r ∈ Finset.Icc 1 n)
    (ha_r : Γ.aEdge r = none) (haW_r : W.aEdge r = some r)
    (ha_ne : ∀ v, v ≠ r → W.aEdge v = Γ.aEdge v) (hb : W.bEdge = Γ.bEdge) : W.combType =
      ⟨Γ.combType.n, Γ.combType.k₂, Γ.combType.k₃, Γ.combType.l₂ + 1, Γ.combType.l₃⟩ :=
  combType_eq_mk_of hv ⟨r, hr⟩ (fun v _ ↦ by
      by_cases h : v = r; · subst h; simp [ha_r, haW_r]
      · simp [ha_ne v h]) (fun _ _ ↦ by rw [hb])
    (by rw [LabeledReducedGraph.combType_l₂]; exact card_filter_insert_one hr
          (by simp [ha_r]) haW_r fun v _ h ↦ by simp [ha_ne v h])
    (by rw [hb, LabeledReducedGraph.combType_l₃])
private lemma combType_toggleBLoop {n : ℕ} (r : ℕ) (W : WeakLabeledGraph)
    (Γ : LabeledReducedGraph n) (hv : W.verts = Finset.Icc 1 n) (hr : r ∈ Finset.Icc 1 n)
    (hb_r : Γ.bEdge r = none) (hbin : ∀ u, Γ.bEdge u ≠ some r) (hbW_r : W.bEdge r = some r)
    (hb_ne : ∀ v, v ≠ r → W.bEdge v = Γ.bEdge v) (ha : W.aEdge = Γ.aEdge) : W.combType =
      ⟨Γ.combType.n, Γ.combType.k₂, Γ.combType.k₃, Γ.combType.l₂, Γ.combType.l₃ + 1⟩ := by
  refine combType_eq_mk_of hv ⟨r, hr⟩ (fun _ _ ↦ by rw [ha]) (fun v _ ↦ ?_)
    (by rw [ha, LabeledReducedGraph.combType_l₂])
    (by rw [LabeledReducedGraph.combType_l₃]; exact card_filter_insert_one hr
          (by simp [hb_r]) hbW_r fun v _ h ↦ by simp [hb_ne v h])
  by_cases hvr : v = r
  · subst hvr; exact ⟨fun ⟨_, hne, hbw, _⟩ ↦
      absurd (Option.some.inj (hbW_r.symm.trans hbw)).symm hne,
      fun ⟨_, _, hbw, _⟩ ↦ by simp [hb_r] at hbw⟩
  · refine exists_congr fun w ↦ ?_; by_cases hwr : w = r
    · subst hwr; rw [hb_ne v hvr]; exact ⟨(absurd ·.2.1 (hbin v)), (absurd ·.2.1 (hbin v))⟩
    · simp [hb_ne v hvr, hb_ne w hwr]
section Bijections
variable {τ : CombType}
/-- Root a properly labeled `PSL(2, ℤ)`-cyclically reduced graph at `r ∈ {1, ..., τ.n}`. -/
def LabeledCRGraph.toLabeledReduced (Δ : LabeledCRGraph τ) (r : Finset.Icc 1 τ.n) :
    LabeledReducedGraph τ.n where
  root := r.1; root_mem := r.2; aEdge := Δ.1.aEdge; bEdge := Δ.1.bEdge
  aEdge_mem := fun h ↦ by simpa only [Δ.verts_eq] using Δ.1.aEdge_mem h
  aEdge_symm := Δ.1.aEdge_symm; bEdge_inj := Δ.1.bEdge_inj; bEdge_tri := Δ.1.bEdge_tri
  bEdge_mem := fun h ↦ by simpa only [Δ.verts_eq] using Δ.1.bEdge_mem h
  connected := fun u hu v hv ↦ Δ.1.connected u (Δ.verts_eq.symm ▸ hu) v (Δ.verts_eq.symm ▸ hv)
  hasA := fun v hv _ ↦ Δ.1.hasA v (Δ.verts_eq.symm ▸ hv)
  hasB := fun v hv _ ↦ by simpa only [Δ.verts_eq] using Δ.1.hasB v (Δ.verts_eq.symm ▸ hv)
section ToLR
variable (Δ : LabeledCRGraph τ) (r : Finset.Icc 1 τ.n)
@[simp] theorem LabeledCRGraph.toLabeledReduced_root : (Δ.toLabeledReduced r).root = r.1 := by rfl
@[simp] theorem LabeledCRGraph.toLabeledReduced_aEdge (v) :
    (Δ.toLabeledReduced r).aEdge v = Δ.1.aEdge v := by rfl
@[simp] theorem LabeledCRGraph.toLabeledReduced_bEdge (v) :
    (Δ.toLabeledReduced r).bEdge v = Δ.1.bEdge v := by rfl
@[simp] theorem LabeledCRGraph.toLabeledReduced_combType : (Δ.toLabeledReduced r).combType = τ :=
  (combType_eq_of_eq Δ.verts_eq rfl rfl).symm.trans Δ.2.2
theorem LabeledCRGraph.toLabeledReduced_rootHasA : (Δ.toLabeledReduced r).rootHasA :=
  Δ.1.hasA r.1 (Δ.verts_eq.symm ▸ r.2)
theorem LabeledCRGraph.toLabeledReduced_rootHasB : (Δ.toLabeledReduced r).rootHasB := by
  simpa only [LabeledReducedGraph.rootHasB_iff, toLabeledReduced_root, toLabeledReduced_bEdge,
    Δ.verts_eq] using Δ.1.hasB r.1 (Δ.verts_eq.symm ▸ r.2)
end ToLR
/-- Forget the root of a `PSL(2, ℤ)`-cyclically reduced `LabeledReducedGraph`. -/
def LabeledReducedGraph.toLabeledCR (Γ : LabeledReducedGraph τ.n) (hτ : Γ.combType = τ)
    (ha : Γ.rootHasA) (hb : Γ.rootHasB) : LabeledCRGraph τ :=
  ⟨{ verts := Finset.Icc 1 τ.n, verts_pos := fun _ hv ↦ (Finset.mem_Icc.mp hv).1
     verts_nonempty := ⟨Γ.root, Γ.root_mem⟩, aEdge := Γ.aEdge, bEdge := Γ.bEdge
     aEdge_mem := Γ.aEdge_mem, aEdge_symm := Γ.aEdge_symm, bEdge_mem := Γ.bEdge_mem
     bEdge_inj := Γ.bEdge_inj, bEdge_tri := Γ.bEdge_tri, connected := Γ.connected
     hasA := fun v hv ↦ if h : v = Γ.root then h ▸ ha else Γ.hasA v hv h
     hasB := fun v hv ↦ if h : v = Γ.root then h ▸ hb else Γ.hasB v hv h },
   isProperlyLabeled_Icc rfl Γ.root_mem, (combType_eq_of_eq rfl rfl rfl).trans hτ⟩
/-- Bijection between `PSL(2, ℤ)`-cyclically reduced labeled graphs of type `τ` and pairs
`(Δ, r)` of a `LabeledCRGraph τ` and a root `r ∈ {1, ..., τ.n}`. -/
def labeledReducedEquivCR (τ : CombType) :
    { Γ : LabeledReducedGraph τ.n // Γ.combType = τ ∧ Γ.rootHasA ∧ Γ.rootHasB } ≃
      LabeledCRGraph τ × Finset.Icc 1 τ.n where
  toFun Γ := (Γ.1.toLabeledCR Γ.2.1 Γ.2.2.1 Γ.2.2.2, ⟨Γ.1.root, Γ.1.root_mem⟩)
  invFun p := ⟨p.1.toLabeledReduced p.2, p.1.toLabeledReduced_combType p.2,
    p.1.toLabeledReduced_rootHasA p.2, p.1.toLabeledReduced_rootHasB p.2⟩
  left_inv _ := Subtype.ext (LabeledReducedGraph.ext rfl rfl rfl)
  right_inv p := Prod.ext (Subtype.ext (WeakLabeledGraph.ext p.1.verts_eq.symm rfl rfl)) rfl
@[simp] theorem labeledReducedEquivCR_symm_apply (p : LabeledCRGraph τ × Finset.Icc 1 τ.n) :
    ((labeledReducedEquivCR τ).symm p).1 = p.1.toLabeledReduced p.2 := by rfl
/-- Root a `LabeledCRGraph` of type `(n, k₂, k₃, l₂ + 1, l₃)` at an $a$-loop `r` and delete it. -/
def LabeledCRGraph.deleteALoop (Δ : LabeledCRGraph ⟨τ.n, τ.k₂, τ.k₃, τ.l₂ + 1, τ.l₃⟩)
    (r : ℕ) (hr : r ∈ Δ.aLoops) : LabeledReducedGraph τ.n :=
  have hl : Δ.1.aEdge r = some r := (Δ.mem_aLoops_iff r).mp hr
  { root := r, root_mem := Δ.verts_eq ▸ (Δ.1.aEdge_mem hl).1
    aEdge := fun v ↦ if v = r then none else Δ.1.aEdge v, bEdge := Δ.1.bEdge
    aEdge_mem := fun h ↦ by simpa only [Δ.verts_eq] using Δ.1.aEdge_mem (del_of_loop h).2
    aEdge_symm := fun {u v} h ↦ by
      rcases del_of_loop h with ⟨hu, ha⟩; have h' := Δ.1.aEdge_symm ha
      simp [show v ≠ r from fun e ↦ hu (Option.some.inj (hl.symm.trans (e ▸ h'))).symm, h']
    bEdge_mem := fun h ↦ by simpa only [Δ.verts_eq] using Δ.1.bEdge_mem h
    bEdge_inj := Δ.1.bEdge_inj, bEdge_tri := Δ.1.bEdge_tri
    connected := fun u hu v hv ↦ reflTransGen_of_step_eq_or (fun {x _} hxy ↦ by
      rw [natAdj_iff] at hxy ⊢; rcases hxy with ha | hb | hbi
      · by_cases hxr : x = r
        exacts [.inl (hxr.trans (Option.some.inj (hl.symm.trans (hxr ▸ ha)))),
          .inr (.inl (by simp [hxr, ha]))]
      exacts [.inr (.inr (.inl hb)), .inr (.inr (.inr hbi))])
      (Δ.1.connected u (Δ.verts_eq.symm ▸ hu) v (Δ.verts_eq.symm ▸ hv))
    hasA := fun v hv hne ↦ by simp [hne, Δ.1.hasA v (Δ.verts_eq.symm ▸ hv)]
    hasB := fun v hv _ ↦ by simpa only [Δ.verts_eq] using Δ.1.hasB v (Δ.verts_eq.symm ▸ hv) }
section DelA
variable (Δ : LabeledCRGraph ⟨τ.n, τ.k₂, τ.k₃, τ.l₂ + 1, τ.l₃⟩) (r : ℕ) (hr : r ∈ Δ.aLoops)
@[simp] theorem LabeledCRGraph.deleteALoop_root : (Δ.deleteALoop r hr).root = r := by rfl
@[simp] theorem LabeledCRGraph.deleteALoop_aEdge (v) :
    (Δ.deleteALoop r hr).aEdge v = if v = r then none else Δ.1.aEdge v := by rfl
@[simp] theorem LabeledCRGraph.deleteALoop_bEdge (v) :
    (Δ.deleteALoop r hr).bEdge v = Δ.1.bEdge v := by rfl
theorem LabeledCRGraph.deleteALoop_not_rootHasA : ¬(Δ.deleteALoop r hr).rootHasA := by
  simp [LabeledReducedGraph.rootHasA_iff]
theorem LabeledCRGraph.deleteALoop_rootHasB : (Δ.deleteALoop r hr).rootHasB := by
  simpa only [LabeledReducedGraph.rootHasB_iff, deleteALoop_root, deleteALoop_bEdge, Δ.verts_eq]
    using Δ.1.hasB r (Δ.1.aEdge_mem ((Δ.mem_aLoops_iff r).mp hr)).1
@[simp] theorem LabeledCRGraph.deleteALoop_combType : (Δ.deleteALoop r hr).combType = τ := by
  have hl := (Δ.mem_aLoops_iff r).mp hr
  have h := combType_toggleALoop r Δ.1 (Δ.deleteALoop r hr) Δ.verts_eq
    (Δ.verts_eq ▸ (Δ.1.aEdge_mem hl).1) (by simp) hl (fun _ hne ↦ by simp [hne]) rfl
  rw [Δ.2.2] at h; cases hΓ : (Δ.deleteALoop r hr).combType; cases τ; simp_all
end DelA
/-- Add an $a$-loop at the root of a `LabeledReducedGraph` with a $b$-edge and no $a$-edge. -/
def LabeledReducedGraph.addALoop (Γ : LabeledReducedGraph τ.n) (hτ : Γ.combType = τ)
    (hna : ¬Γ.rootHasA) (hb : Γ.rootHasB) : LabeledCRGraph ⟨τ.n, τ.k₂, τ.k₃, τ.l₂ + 1, τ.l₃⟩ :=
  have ha0 := aEdge_root_eq_none hna
  let aE := fun v ↦ if v = Γ.root then some Γ.root else Γ.aEdge v
  let W : WeakLabeledGraph :=
    { verts := Finset.Icc 1 τ.n, verts_pos := fun _ hv ↦ (Finset.mem_Icc.mp hv).1
      verts_nonempty := ⟨Γ.root, Γ.root_mem⟩, aEdge := aE, bEdge := Γ.bEdge
      aEdge_mem := upd_mem Γ.root_mem Γ.aEdge_mem, bEdge_mem := Γ.bEdge_mem
      bEdge_inj := Γ.bEdge_inj, bEdge_tri := Γ.bEdge_tri
      aEdge_symm := fun {u _} h ↦ by dsimp only [aE] at h ⊢; split_ifs at h with hu
                                     exacts [by subst hu; rw [← Option.some.inj h]; simp,
                                       upd_of_eq_some ha0 (Γ.aEdge_symm h)]
      connected := fun u hu v hv ↦ reflTransGen_of_step_eq_or (fun h ↦ .inr <| by
        rw [natAdj_iff] at h ⊢; rcases h with ha | hb' | hbi
        exacts [.inl (upd_of_eq_some ha0 ha), .inr (.inl hb'), .inr (.inr hbi)])
        (Γ.connected u hu v hv)
      hasA := fun v hv ↦ if hvr : v = Γ.root then by simp [aE, hvr]
        else by simpa [aE, hvr] using Γ.hasA v hv hvr
      hasB := fun v hv ↦ if hvr : v = Γ.root then hvr ▸ hb else Γ.hasB v hv hvr }
  ⟨W, isProperlyLabeled_Icc rfl Γ.root_mem, by
    rw [combType_toggleALoop Γ.root W Γ rfl Γ.root_mem ha0 (by simp [W, aE])
      (fun _ h ↦ by simp [W, aE, h]) rfl, hτ]⟩
@[simp] theorem LabeledReducedGraph.addALoop_aEdge (Γ : LabeledReducedGraph τ.n)
    (hτ : Γ.combType = τ) (hna : ¬Γ.rootHasA) (hb : Γ.rootHasB) (v : ℕ) :
    (Γ.addALoop hτ hna hb).1.aEdge v = if v = Γ.root then some Γ.root else Γ.aEdge v := by rfl
theorem LabeledReducedGraph.root_mem_addALoop_aLoops (Γ : LabeledReducedGraph τ.n)
    (hτ : Γ.combType = τ) (hna : ¬Γ.rootHasA) (hb : Γ.rootHasB) :
    Γ.root ∈ (Γ.addALoop hτ hna hb).aLoops := by simp
/-- Bijection: type-`τ` graphs with $b$-edge and no $a$-edge at root $\simeq$ $a$-loop pairs. -/
def labeledReducedEquivAddALoop (τ : CombType) :
    { Γ : LabeledReducedGraph τ.n // Γ.combType = τ ∧ ¬Γ.rootHasA ∧ Γ.rootHasB } ≃
      Σ Δ : LabeledCRGraph ⟨τ.n, τ.k₂, τ.k₃, τ.l₂ + 1, τ.l₃⟩, Δ.aLoops where
  toFun Γ := ⟨Γ.1.addALoop Γ.2.1 Γ.2.2.1 Γ.2.2.2,
    ⟨Γ.1.root, Γ.1.root_mem_addALoop_aLoops Γ.2.1 Γ.2.2.1 Γ.2.2.2⟩⟩
  invFun p := ⟨p.1.deleteALoop p.2.1 p.2.2, p.1.deleteALoop_combType p.2.1 p.2.2,
    p.1.deleteALoop_not_rootHasA p.2.1 p.2.2, p.1.deleteALoop_rootHasB p.2.1 p.2.2⟩
  left_inv Γ := Subtype.ext <|
    LabeledReducedGraph.ext rfl (ite_restore (aEdge_root_eq_none Γ.2.2.1)) rfl
  right_inv := fun ⟨Δ, ⟨r, hr⟩⟩ ↦ sigma_subtype_ext
    (P := fun (x : LabeledCRGraph _) v ↦ v ∈ x.aLoops)
    (Subtype.ext <| WeakLabeledGraph.ext Δ.verts_eq.symm
      (ite_restore ((Δ.mem_aLoops_iff r).mp hr)) rfl) rfl
@[simp] theorem labeledReducedEquivAddALoop_symm_apply
    (p : Σ Δ : LabeledCRGraph ⟨τ.n, τ.k₂, τ.k₃, τ.l₂ + 1, τ.l₃⟩, Δ.aLoops) :
    ((labeledReducedEquivAddALoop τ).symm p).1 = p.1.deleteALoop p.2.1 p.2.2 := by rfl
/-- Root a `LabeledCRGraph` of type `(n, k₂, k₃, l₂, l₃ + 1)` at a $b$-loop `r` and delete it. -/
def LabeledCRGraph.deleteBLoop (Δ : LabeledCRGraph ⟨τ.n, τ.k₂, τ.k₃, τ.l₂, τ.l₃ + 1⟩)
    (r : ℕ) (hr : r ∈ Δ.bLoops) : LabeledReducedGraph τ.n :=
  have hl : Δ.1.bEdge r = some r := (Δ.mem_bLoops_iff r).mp hr
  { root := r, root_mem := Δ.verts_eq ▸ (Δ.1.bEdge_mem hl).1
    aEdge := Δ.1.aEdge, bEdge := fun v ↦ if v = r then none else Δ.1.bEdge v
    aEdge_mem := fun h ↦ by simpa only [Δ.verts_eq] using Δ.1.aEdge_mem h
    aEdge_symm := Δ.1.aEdge_symm
    bEdge_mem := fun h ↦ by simpa only [Δ.verts_eq] using Δ.1.bEdge_mem (del_of_loop h).2
    bEdge_inj := fun h₁ h₂ ↦ Δ.1.bEdge_inj (del_of_loop h₁).2 (del_of_loop h₂).2
    bEdge_tri := fun {u _ w} h₁ h₂ ↦ by
      rcases del_of_loop h₁ with ⟨hu, hb₁⟩; have ht := Δ.1.bEdge_tri hb₁ (del_of_loop h₂).2
      simp [show w ≠ r from fun e ↦ hu (Option.some.inj (hl.symm.trans (e ▸ ht))).symm, ht]
    connected := fun u hu v hv ↦ reflTransGen_of_step_eq_or (fun {x y} hxy ↦ by
      rw [natAdj_iff] at hxy ⊢; rcases hxy with ha | hb | hbi
      · exact .inr (.inl ha)
      · by_cases hxr : x = r
        exacts [.inl (hxr.trans (Option.some.inj (hl.symm.trans (hxr ▸ hb)))),
          .inr (.inr (.inl (by simp [hxr, hb])))]
      · by_cases hyr : y = r
        exacts [.inl ((Option.some.inj (hl.symm.trans (hyr ▸ hbi))).symm.trans hyr.symm),
          .inr (.inr (.inr (by simp [hyr, hbi])))])
      (Δ.1.connected u (Δ.verts_eq.symm ▸ hu) v (Δ.verts_eq.symm ▸ hv))
    hasA := fun v hv _ ↦ Δ.1.hasA v (Δ.verts_eq.symm ▸ hv)
    hasB := fun v hv hne ↦ (Δ.1.hasB v (Δ.verts_eq.symm ▸ hv)).elim
      (fun hb ↦ .inl (by simp [hne, hb])) fun ⟨u, hu, hbu⟩ ↦ .inr ⟨u, Δ.verts_eq ▸ hu, by
        simp [show u ≠ r from fun h ↦ hne (Option.some.inj (hl.symm.trans (h ▸ hbu))).symm, hbu]⟩ }
section DelB
variable (Δ : LabeledCRGraph ⟨τ.n, τ.k₂, τ.k₃, τ.l₂, τ.l₃ + 1⟩) (r : ℕ) (hr : r ∈ Δ.bLoops)
@[simp] theorem LabeledCRGraph.deleteBLoop_root : (Δ.deleteBLoop r hr).root = r := by rfl
@[simp] theorem LabeledCRGraph.deleteBLoop_aEdge (v) :
    (Δ.deleteBLoop r hr).aEdge v = Δ.1.aEdge v := by rfl
@[simp] theorem LabeledCRGraph.deleteBLoop_bEdge (v) :
    (Δ.deleteBLoop r hr).bEdge v = if v = r then none else Δ.1.bEdge v := by rfl
theorem LabeledCRGraph.deleteBLoop_rootHasA : (Δ.deleteBLoop r hr).rootHasA :=
  Δ.1.hasA r (Δ.1.bEdge_mem ((Δ.mem_bLoops_iff r).mp hr)).1
theorem LabeledCRGraph.deleteBLoop_not_rootHasB : ¬(Δ.deleteBLoop r hr).rootHasB := by
  have hl := (Δ.mem_bLoops_iff r).mp hr; rw [LabeledReducedGraph.rootHasB_iff]
  rintro (hb | ⟨u, _, hbu⟩); · simp at hb
  · rcases del_of_loop hbu with ⟨hur, hb'⟩; exact hur (Δ.1.bEdge_inj hb' hl)
@[simp] theorem LabeledCRGraph.deleteBLoop_combType : (Δ.deleteBLoop r hr).combType = τ := by
  have hl := (Δ.mem_bLoops_iff r).mp hr
  have h := combType_toggleBLoop r Δ.1 (Δ.deleteBLoop r hr) Δ.verts_eq
    (Δ.verts_eq ▸ (Δ.1.bEdge_mem hl).1) (by simp)
    (bEdge_ne_root (Δ.deleteBLoop_not_rootHasB r hr)) hl (fun _ hne ↦ by simp [hne]) rfl
  rw [Δ.2.2] at h; cases hΓ : (Δ.deleteBLoop r hr).combType; cases τ; simp_all
end DelB
/-- Add a $b$-loop at the root of a `LabeledReducedGraph` with an $a$-edge and no $b$-edge. -/
def LabeledReducedGraph.addBLoop (Γ : LabeledReducedGraph τ.n) (hτ : Γ.combType = τ)
    (ha : Γ.rootHasA) (hnb : ¬Γ.rootHasB) : LabeledCRGraph ⟨τ.n, τ.k₂, τ.k₃, τ.l₂, τ.l₃ + 1⟩ :=
  have hb0 := bEdge_root_eq_none hnb; have hbin := bEdge_ne_root hnb
  let bE := fun v ↦ if v = Γ.root then some Γ.root else Γ.bEdge v
  let W : WeakLabeledGraph :=
    { verts := Finset.Icc 1 τ.n, verts_pos := fun _ hv ↦ (Finset.mem_Icc.mp hv).1
      verts_nonempty := ⟨Γ.root, Γ.root_mem⟩, aEdge := Γ.aEdge, bEdge := bE
      aEdge_mem := Γ.aEdge_mem, aEdge_symm := Γ.aEdge_symm
      bEdge_mem := upd_mem Γ.root_mem Γ.bEdge_mem
      bEdge_inj := fun {u₁ u₂ _} h₁ h₂ ↦ by
        dsimp only [bE] at h₁ h₂; split_ifs at h₁ h₂ with hu₁ hu₂
        exacts [hu₁.trans hu₂.symm, absurd (Option.some.inj h₁ ▸ h₂) (hbin u₂),
          absurd (Option.some.inj h₂ ▸ h₁) (hbin u₁), Γ.bEdge_inj h₁ h₂]
      bEdge_tri := fun {u v _} h₁ h₂ ↦ by
        dsimp only [bE] at h₁ h₂ ⊢; split_ifs at h₁ with hu
        · subst hu; rw [← Option.some.inj h₁] at h₂
          simp only [↓reduceIte, Option.some.injEq] at h₂; rw [← h₂]; simp
        · simp only [show v ≠ Γ.root from fun hvr ↦ hbin u (hvr ▸ h₁), ↓reduceIte] at h₂
          exact upd_of_eq_some hb0 (Γ.bEdge_tri h₁ h₂)
      connected := fun u hu v hv ↦ reflTransGen_of_step_eq_or (fun h ↦ .inr <| by
        rw [natAdj_iff] at h ⊢; rcases h with ha' | hb' | hbi
        exacts [.inl ha', .inr (.inl (upd_of_eq_some hb0 hb')),
          .inr (.inr (upd_of_eq_some hb0 hbi))]) (Γ.connected u hu v hv)
      hasA := fun v hv ↦ if hvr : v = Γ.root then hvr ▸ ha else Γ.hasA v hv hvr
      hasB := fun v hv ↦ if hvr : v = Γ.root then .inl (by simp [bE, hvr])
        else (Γ.hasB v hv hvr).elim (fun hb' ↦ .inl (by simp [bE, hvr, hb']))
          fun ⟨u, hu, hbu⟩ ↦ .inr ⟨u, hu, upd_of_eq_some hb0 hbu⟩ }
  ⟨W, isProperlyLabeled_Icc rfl Γ.root_mem, by
    rw [combType_toggleBLoop Γ.root W Γ rfl Γ.root_mem hb0 hbin (by simp [W, bE])
      (fun _ h ↦ by simp [W, bE, h]) rfl, hτ]⟩
@[simp] theorem LabeledReducedGraph.addBLoop_bEdge (Γ : LabeledReducedGraph τ.n)
    (hτ : Γ.combType = τ) (ha : Γ.rootHasA) (hnb : ¬Γ.rootHasB) (v : ℕ) :
    (Γ.addBLoop hτ ha hnb).1.bEdge v = if v = Γ.root then some Γ.root else Γ.bEdge v := by rfl
theorem LabeledReducedGraph.root_mem_addBLoop_bLoops (Γ : LabeledReducedGraph τ.n)
    (hτ : Γ.combType = τ) (ha : Γ.rootHasA) (hnb : ¬Γ.rootHasB) :
    Γ.root ∈ (Γ.addBLoop hτ ha hnb).bLoops := by simp
/-- Bijection: type-`τ` graphs with $a$-edge and no $b$-edge at root $\simeq$ $b$-loop pairs. -/
def labeledReducedEquivAddBLoop (τ : CombType) :
    { Γ : LabeledReducedGraph τ.n // Γ.combType = τ ∧ Γ.rootHasA ∧ ¬Γ.rootHasB } ≃
      Σ Δ : LabeledCRGraph ⟨τ.n, τ.k₂, τ.k₃, τ.l₂, τ.l₃ + 1⟩, Δ.bLoops where
  toFun Γ := ⟨Γ.1.addBLoop Γ.2.1 Γ.2.2.1 Γ.2.2.2,
    ⟨Γ.1.root, Γ.1.root_mem_addBLoop_bLoops Γ.2.1 Γ.2.2.1 Γ.2.2.2⟩⟩
  invFun p := ⟨p.1.deleteBLoop p.2.1 p.2.2, p.1.deleteBLoop_combType p.2.1 p.2.2,
    p.1.deleteBLoop_rootHasA p.2.1 p.2.2, p.1.deleteBLoop_not_rootHasB p.2.1 p.2.2⟩
  left_inv Γ := Subtype.ext <|
    LabeledReducedGraph.ext rfl rfl (ite_restore (bEdge_root_eq_none Γ.2.2.2))
  right_inv := fun ⟨Δ, ⟨r, hr⟩⟩ ↦ sigma_subtype_ext
    (P := fun (x : LabeledCRGraph _) v ↦ v ∈ x.bLoops)
    (Subtype.ext <| WeakLabeledGraph.ext Δ.verts_eq.symm rfl
      (ite_restore ((Δ.mem_bLoops_iff r).mp hr))) rfl
@[simp] theorem labeledReducedEquivAddBLoop_symm_apply
    (p : Σ Δ : LabeledCRGraph ⟨τ.n, τ.k₂, τ.k₃, τ.l₂, τ.l₃ + 1⟩, Δ.bLoops) :
    ((labeledReducedEquivAddBLoop τ).symm p).1 = p.1.deleteBLoop p.2.1 p.2.2 := by rfl
/-- Three-way decomposition equivalence of labeled `PSL(2, ℤ)`-reduced graphs of combinatorial type
`τ` with `2 ≤ τ.n` (Proposition 4.2 and Section 5.3). -/
def labeledReducedDecompEquiv (τ : CombType) (hn : 2 ≤ τ.n) :
    { Γ : LabeledReducedGraph τ.n // Γ.combType = τ } ≃
      (LabeledCRGraph τ × Finset.Icc 1 τ.n) ⊕
      (Σ Δ : LabeledCRGraph ⟨τ.n, τ.k₂, τ.k₃, τ.l₂ + 1, τ.l₃⟩, Δ.aLoops) ⊕
      (Σ Δ : LabeledCRGraph ⟨τ.n, τ.k₂, τ.k₃, τ.l₂, τ.l₃ + 1⟩, Δ.bLoops) where
  toFun Γ := if ha : Γ.1.rootHasA then
      if hb : Γ.1.rootHasB then .inl (labeledReducedEquivCR τ ⟨Γ.1, Γ.2, ha, hb⟩)
      else .inr (.inr (labeledReducedEquivAddBLoop τ ⟨Γ.1, Γ.2, ha, hb⟩))
    else .inr (.inl (labeledReducedEquivAddALoop τ
      ⟨Γ.1, Γ.2, ha, (Γ.1.rootHasA_or_rootHasB hn).resolve_left ha⟩))
  invFun
    | .inl p => let q := (labeledReducedEquivCR τ).symm p; ⟨q.1, q.2.1⟩
    | .inr (.inl p) => let q := (labeledReducedEquivAddALoop τ).symm p; ⟨q.1, q.2.1⟩
    | .inr (.inr p) => let q := (labeledReducedEquivAddBLoop τ).symm p; ⟨q.1, q.2.1⟩
  left_inv Γ := by
    dsimp only; split_ifs with ha hb <;> (apply Subtype.ext; dsimp only)
    exacts [congr_arg Subtype.val ((labeledReducedEquivCR τ).symm_apply_apply ⟨Γ.1, Γ.2, ha, hb⟩),
      congr_arg Subtype.val ((labeledReducedEquivAddBLoop τ).symm_apply_apply ⟨Γ.1, Γ.2, ha, hb⟩),
      congr_arg Subtype.val ((labeledReducedEquivAddALoop τ).symm_apply_apply
        ⟨Γ.1, Γ.2, ha, (Γ.1.rootHasA_or_rootHasB hn).resolve_left ha⟩)]
  right_inv
    | .inl p => by
      simp only [labeledReducedEquivCR_symm_apply, p.1.toLabeledReduced_rootHasA p.2,
        p.1.toLabeledReduced_rootHasB p.2, ↓reduceDIte]
      exact congr_arg Sum.inl ((labeledReducedEquivCR τ).right_inv p)
    | .inr (.inl p) => by
      simp only [labeledReducedEquivAddALoop_symm_apply,
        p.1.deleteALoop_not_rootHasA p.2.1 p.2.2, ↓reduceDIte]
      exact congr_arg (Sum.inr ∘ Sum.inl) ((labeledReducedEquivAddALoop τ).right_inv p)
    | .inr (.inr p) => by
      simp only [labeledReducedEquivAddBLoop_symm_apply, p.1.deleteBLoop_rootHasA p.2.1 p.2.2,
        p.1.deleteBLoop_not_rootHasB p.2.1 p.2.2, ↓reduceDIte]
      exact congr_arg (Sum.inr ∘ Sum.inr) ((labeledReducedEquivAddBLoop τ).right_inv p)
@[simp] theorem labeledReducedDecompEquiv_symm_inl (hn : 2 ≤ τ.n)
    (p : LabeledCRGraph τ × Finset.Icc 1 τ.n) :
    ((labeledReducedDecompEquiv τ hn).symm (Sum.inl p)).1 = p.1.toLabeledReduced p.2 := by rfl
@[simp] theorem labeledReducedDecompEquiv_symm_inr_inl (hn : 2 ≤ τ.n)
    (p : Σ Δ : LabeledCRGraph ⟨τ.n, τ.k₂, τ.k₃, τ.l₂ + 1, τ.l₃⟩, Δ.aLoops) :
    ((labeledReducedDecompEquiv τ hn).symm (Sum.inr (Sum.inl p))).1 =
      p.1.deleteALoop p.2.1 p.2.2 := by rfl
@[simp] theorem labeledReducedDecompEquiv_symm_inr_inr (hn : 2 ≤ τ.n)
    (p : Σ Δ : LabeledCRGraph ⟨τ.n, τ.k₂, τ.k₃, τ.l₂, τ.l₃ + 1⟩, Δ.bLoops) :
    ((labeledReducedDecompEquiv τ hn).symm (Sum.inr (Sum.inr p))).1 =
      p.1.deleteBLoop p.2.1 p.2.2 := by rfl
end Bijections

/-! ### 3. Proposition 4.2 and Cyclically Reduced Subgroup Counts -/
/-- Proposition 4.2 (first identity): for `2 ≤ τ.n`, $L(\tau) = n s(\tau) +$
$(\ell_2 + 1) s(n,k_2,k_3,\ell_2+1,\ell_3) + (\ell_3 + 1) s(n,k_2,k_3,\ell_2,\ell_3+1)$. -/
theorem prop_counting_subgroups_by_cb_type_L (τ : CombType) (hn : 2 ≤ τ.n) :
    LCount τ = τ.n * sCount τ + (τ.l₂ + 1) * sCount ⟨τ.n, τ.k₂, τ.k₃, τ.l₂ + 1, τ.l₃⟩ +
      (τ.l₃ + 1) * sCount ⟨τ.n, τ.k₂, τ.k₃, τ.l₂, τ.l₃ + 1⟩ := by
  classical
  rw [LCount_def, Fintype.card_congr (labeledReducedDecompEquiv τ hn), Fintype.card_sum,
    Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, Nat.card_Icc,
    show τ.n + 1 - 1 = τ.n by omega, Fintype.card_sigma, Fintype.card_sigma]
  simp only [Fintype.card_coe, LabeledCRGraph.card_aLoops, LabeledCRGraph.card_bLoops,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, ← sCount_def]; ring
theorem factorial_dvd_LCount (τ : CombType) : τ.n.factorial ∣ LCount τ :=
  ⟨HCount τ, LCount_eq_factorial_mul_HCount τ⟩
/-- Proposition 4.2 (second identity, `ℕ` form): $H(\tau) = L(\tau) / n!$. -/
theorem prop_counting_subgroups_by_cb_type_H (τ : CombType) :
    HCount τ = LCount τ / τ.n.factorial := by
  rw [LCount_eq_factorial_mul_HCount τ, Nat.mul_div_cancel_left _ (Nat.factorial_pos τ.n)]
/-- Proposition 4.2 (second identity, `ℚ` form): $H(\tau) = \frac{1}{n!} L(\tau)$. -/
theorem prop_counting_subgroups_by_cb_type_H_rat (τ : CombType) :
    (HCount τ : ℚ) = (LCount τ : ℚ) / (τ.n.factorial : ℚ) := by
  rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero τ.n)), ← Nat.cast_mul, mul_comm,
    ← LCount_eq_factorial_mul_HCount τ]
/-- Explicit Stallings-graph combinatorial type predicate for $H \le \mathrm{PSL}_2(\mathbb{Z})$. -/
def IsStallingsCombType (H : Subgroup PSL(2, ℤ)) (τ : CombType) : Prop :=
  ∃ _ : Finite (StallingsVert H),
    @PSLGraph.combType _ (Fintype.ofFinite (StallingsVert H)) (stallingsGraph H) = τ
theorem isStallingsCombType_iff (H : Subgroup PSL(2, ℤ)) (τ : CombType) :
    IsStallingsCombType H τ ↔ ∃ _ : Finite (StallingsVert H),
      @PSLGraph.combType _ (Fintype.ofFinite (StallingsVert H)) (stallingsGraph H) = τ := Iff.rfl
private noncomputable abbrev accSubgroup {n : ℕ} (Γ : LabeledReducedGraph n) : Subgroup PSL(2, ℤ) :=
  acceptedSubgroup Γ.toPSLGraph ⟨Γ.root, Γ.root_mem⟩ Γ.toPSLGraph_isReduced
private noncomputable def relabel {V : Type*} {Γ : PSLGraph V} {r : V} (hΓ : Γ.IsReduced r)
    {n : ℕ} (e : V ≃ Finset.Icc 1 n) : LabeledReducedGraph n := by
  classical
  let mkE (f : V → Option V) (u : ℕ) :=
    if hu : u ∈ Finset.Icc 1 n then (f (e.symm ⟨u, hu⟩)).map (fun w ↦ (e w).1) else none
  have hme {f : V → Option V} {u : V} : mkE f (e u).1 = (f u).map (fun w ↦ (e w).1) := by
    dsimp only [mkE]; simp only [(e u).2, ↓reduceDIte, Subtype.coe_eta, e.symm_apply_apply]
  have his {f : V → Option V} {v : ℕ} (hv : v ∈ Finset.Icc 1 n) :
      (mkE f v).isSome = (f (e.symm ⟨v, hv⟩)).isSome := by dsimp only [mkE]; simp [hv]
  have hmk {f : V → Option V} {u v : ℕ} : mkE f u = some v ↔
      ∃ (hu : u ∈ Finset.Icc 1 n) (w : V), f (e.symm ⟨u, hu⟩) = some w ∧ (e w).1 = v := by
    dsimp only [mkE]; split_ifs with hu <;> simp [hu]
  have hred := (PSLGraph.isReduced_iff Γ r).mp hΓ
  have hne {v : ℕ} (hv : v ∈ Finset.Icc 1 n) (h : v ≠ (e r).1) : e.symm ⟨v, hv⟩ ≠ r :=
    fun e' ↦ h (by simpa using congr_arg (fun x ↦ (e x).1) e')
  exact
    { root := (e r).1, root_mem := (e r).2, aEdge := mkE Γ.aEdge, bEdge := mkE Γ.bEdge
      aEdge_mem := fun h ↦ let ⟨hu, w, _, hw⟩ := hmk.mp h; hw ▸ ⟨hu, (e w).2⟩
      bEdge_mem := fun h ↦ let ⟨hu, w, _, hw⟩ := hmk.mp h; hw ▸ ⟨hu, (e w).2⟩
      aEdge_symm := fun h ↦ let ⟨_, w, hw, h'⟩ := hmk.mp h
        h' ▸ hmk.mpr ⟨(e w).2, _, by simpa using Γ.aEdge_symm hw, by simp⟩
      bEdge_inj := fun h₁ h₂ ↦ by
        rcases hmk.mp h₁ with ⟨_, _, hw₁, rfl⟩; rcases hmk.mp h₂ with ⟨_, _, hw₂, h2⟩
        cases e.injective (Subtype.ext h2.symm)
        exact congr_arg Subtype.val (e.symm.injective (Γ.bEdge_inj hw₁ hw₂))
      bEdge_tri := fun h₁ h₂ ↦ by
        rcases hmk.mp h₁ with ⟨_, _, hy, rfl⟩; rcases hmk.mp h₂ with ⟨_, z, hz, rfl⟩
        simp only [Subtype.coe_eta, e.symm_apply_apply] at hz
        exact hmk.mpr ⟨(e z).2, _, by simpa using Γ.bEdge_tri hy hz, by simp⟩
      connected := fun u hu v hv ↦ by
        have hmap : ∀ {x y : V}, Relation.ReflTransGen Γ.Adj x y →
            Relation.ReflTransGen (NatAdj (mkE Γ.aEdge) (mkE Γ.bEdge)) (e x).1 (e y).1 :=
          fun p ↦ p.rec .refl fun {_ _} _ hab ih ↦ .tail ih <| by
            rw [PSLGraph.adj_def] at hab; rw [natAdj_iff]
            rcases hab with h | h | h <;> simp [hme, h]
        have hc := ((PSLGraph.isConnected_iff Γ).mp hred.1).2 (e.symm ⟨u, hu⟩) (e.symm ⟨v, hv⟩)
        simpa using hmap hc
      hasA := fun _ hv h ↦ his hv ▸ (PSLGraph.hasA_iff Γ _).mp (hred.2 _ (hne hv h)).1
      hasB := fun _ hv h ↦ ((PSLGraph.hasB_iff Γ _).mp (hred.2 _ (hne hv h)).2).elim
        (fun hb ↦ .inl (his hv ▸ hb))
        fun ⟨u, hbu⟩ ↦ .inr ⟨(e u).1, (e u).2, by rw [hme, hbu]; simp⟩ }
private noncomputable def relabel_rootedIso {V : Type*} {Γ : PSLGraph V} {r : V}
    (hΓ : Γ.IsReduced r) {n : ℕ} (e : V ≃ Finset.Icc 1 n) : Γ.RootedIso r
      (relabel hΓ e).toPSLGraph ⟨(relabel hΓ e).root, (relabel hΓ e).root_mem⟩ :=
  let go (v : V) (f : V → Option V) (o : Option (Finset.Icc 1 n)) (ho : o.map Subtype.val =
      if hu : (e v).1 ∈ Finset.Icc 1 n then (f (e.symm ⟨(e v).1, hu⟩)).map (fun w ↦ (e w).1)
      else none) : o = (f v).map e :=
    Option.map_injective Subtype.val_injective <| by
      rw [ho, Option.map_map]; simp only [(e v).2, ↓reduceDIte, Subtype.coe_eta, e.symm_apply_apply]
      rfl
  ⟨⟨e, fun v ↦ go v Γ.aEdge _ ((relabel hΓ e).toPSLGraph_aEdge (e v)),
    fun v ↦ go v Γ.bEdge _ ((relabel hΓ e).toPSLGraph_bEdge (e v))⟩, Subtype.ext rfl⟩
/-- Labeling identity restricted to any subgroup property `P`: each finitely generated subgroup of
combinatorial type `τ` satisfying `P` admits exactly `τ.n!` labelings. -/
theorem card_labeledReduced_pred_eq_factorial_mul (τ : CombType) (P : Subgroup PSL(2, ℤ) → Prop) :
    Nat.card { Γ : LabeledReducedGraph τ.n // Γ.combType = τ ∧
        P (acceptedSubgroup Γ.toPSLGraph ⟨Γ.root, Γ.root_mem⟩ Γ.toPSLGraph_isReduced) } =
      τ.n.factorial * Nat.card { H : Subgroup PSL(2, ℤ) // IsStallingsCombType H τ ∧ P H } := by
  classical
  let I := Finset.Icc 1 τ.n; let SubT := { H : Subgroup PSL(2, ℤ) // IsStallingsCombType H τ ∧ P H }
  let LabT := { Γ : LabeledReducedGraph τ.n // Γ.combType = τ ∧ P (accSubgroup Γ) }
  have hcomb (Γ : LabeledReducedGraph τ.n) (hΓ : Γ.combType = τ) :
      IsStallingsCombType (accSubgroup Γ) τ := by
    have hF := (stallingsGraph_finite_iff_fg _).mpr (acceptedSubgroup_fg _ _ Γ.toPSLGraph_isReduced)
    exact ⟨hF, by let _i := Fintype.ofFinite (StallingsVert (accSubgroup Γ))
                  rw [Subsingleton.elim (Fintype.ofFinite _) _i,
                    (stallingsGraph_acceptedSubgroup _ _ Γ.toPSLGraph_isReduced).toIso.combType_eq,
                    Γ.toPSLGraph_combType, hΓ]⟩
  have href (H : SubT) : Nonempty (StallingsVert H.1 ≃ I) := by
    rcases H with ⟨H, ⟨_, hτ⟩, _⟩; let _i := Fintype.ofFinite (StallingsVert H)
    exact ⟨Fintype.equivOfCardEq <| by rw [← PSLGraph.combType_n (stallingsGraph H),
      ← Subsingleton.elim (Fintype.ofFinite _) _i, hτ, Fintype.card_coe, Nat.card_Icc]; omega⟩
  let ref (H : SubT) := (href H).some
  let mkG (H : SubT) (σ : Equiv.Perm I) := relabel (stallingsGraph_isReduced H.1) ((ref H).trans σ)
  let mkIso (H : SubT) (σ : Equiv.Perm I) :=
    relabel_rootedIso (stallingsGraph_isReduced H.1) ((ref H).trans σ)
  have hsub (H : SubT) (σ : Equiv.Perm I) : accSubgroup (mkG H σ) = H.1 := by
    ext g; rw [mem_acceptedSubgroup_iff, ← walk_root_iff_of_rootedIso (mkIso H σ),
      ← mem_iff_walk_stallingsGraph]
  let fwd : Equiv.Perm I × SubT → LabT := fun ⟨σ, H⟩ ↦
    ⟨mkG H σ, ⟨by rcases H.2.1 with ⟨_, hτ⟩; let _i := Fintype.ofFinite (StallingsVert H.1)
                  rw [← (mkG H σ).toPSLGraph_combType, ← (mkIso H σ).toIso.combType_eq,
                    ← Subsingleton.elim (Fintype.ofFinite _) _i]; exact hτ, hsub H σ ▸ H.2.2⟩⟩
  let inv : LabT → Equiv.Perm I × SubT := fun Γ ↦
    let H : SubT := ⟨accSubgroup Γ.1, hcomb Γ.1 Γ.2.1, Γ.2.2⟩
    ((ref H).symm.trans (stallingsGraph_acceptedSubgroup _ _ _).toEquiv, H)
  have e : (Equiv.Perm I × SubT) ≃ LabT :=
    { toFun := fwd, invFun := inv
      left_inv := fun ⟨σ, H⟩ ↦ by
        have hH : (inv (fwd (σ, H))).2 = H := Subtype.ext (hsub H σ); refine Prod.ext ?_ hH
        have huniq : ∀ {H₁ H₂ : SubT} (_ : H₁ = H₂) {Γ : PSLGraph I} {r : I} (hΓ : Γ.IsReduced r)
            (ψ : (stallingsGraph H₁.1).RootedIso (stallingsRoot H₁.1) Γ r)
            (φ : (stallingsGraph H₂.1).RootedIso (stallingsRoot H₂.1) Γ r),
            φ.toEquiv = (ref H₂).trans σ → (ref H₁).symm.trans ψ.toEquiv = σ := by
          rintro H₁ _ rfl _ _ hΓ ψ φ hφ
          have := PSLGraph.RootedIso.subsingleton (stallingsGraph_isReduced H₁.1) hΓ
          rw [Subsingleton.elim ψ φ, hφ]; ext x; simp
        exact huniq hH (mkG H σ).toPSLGraph_isReduced (stallingsGraph_acceptedSubgroup _ _ _)
          (mkIso H σ) rfl
      right_inv := fun ⟨Γ, hΓ, hP⟩ ↦ Subtype.ext <| by
        dsimp only [fwd, inv, mkG]; let H : SubT := ⟨accSubgroup Γ, hcomb Γ hΓ, hP⟩
        let ψ := stallingsGraph_acceptedSubgroup _ _ Γ.toPSLGraph_isReduced
        have he : (ref H).trans ((ref H).symm.trans ψ.toEquiv) = ψ.toEquiv := by ext; simp
        change relabel (stallingsGraph_isReduced H.1) _ = Γ; rw [he]
        refine LabeledReducedGraph.ext_on_Icc (congr_arg Subtype.val ψ.map_root)
          (fun v hv ↦ ?_) (fun v hv ↦ ?_) <;> (dsimp only [relabel]; simp only [hv, ↓reduceDIte])
        · have h := ψ.map_aEdge (ψ.toEquiv.symm ⟨v, hv⟩); rw [Equiv.apply_symm_apply] at h
          rw [← Γ.toPSLGraph_aEdge ⟨v, hv⟩, h, Option.map_map]; rfl
        · have h := ψ.map_bEdge (ψ.toEquiv.symm ⟨v, hv⟩); rw [Equiv.apply_symm_apply] at h
          rw [← Γ.toPSLGraph_bEdge ⟨v, hv⟩, h, Option.map_map]; rfl }
  rw [← Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card (α := Equiv.Perm I),
    Fintype.card_perm, Fintype.card_coe, Nat.card_Icc, show τ.n + 1 - 1 = τ.n by omega]
private lemma acc_isCR_iff {n : ℕ} (Γ : LabeledReducedGraph n) :
    (stallingsGraph (accSubgroup Γ)).IsCyclicallyReduced ↔ Γ.IsCyclicallyReduced := by
  have φ := stallingsGraph_acceptedSubgroup Γ.toPSLGraph ⟨Γ.root, Γ.root_mem⟩ Γ.toPSLGraph_isReduced
  have hA : (stallingsGraph (accSubgroup Γ)).HasA (stallingsRoot (accSubgroup Γ)) ↔ Γ.rootHasA := by
    rw [PSLGraph.hasA_iff, Γ.rootHasA_iff_toPSLGraph, PSLGraph.hasA_iff, ← φ.map_root,
      φ.map_aEdge, Option.isSome_map]
  have hB : (stallingsGraph (accSubgroup Γ)).HasB (stallingsRoot (accSubgroup Γ)) ↔ Γ.rootHasB := by
    rw [PSLGraph.hasB_iff, Γ.rootHasB_iff_toPSLGraph, PSLGraph.hasB_iff, ← φ.map_root,
      φ.map_bEdge, Option.isSome_map]
    refine or_congr_right ⟨fun ⟨u, hu⟩ ↦ ⟨φ.toEquiv u, by rw [φ.map_bEdge, hu, Option.map_some]⟩,
      fun ⟨u, hu⟩ ↦ ⟨φ.toEquiv.symm u, ?_⟩⟩
    have h1 := φ.map_bEdge (φ.toEquiv.symm u); rw [Equiv.apply_symm_apply, hu] at h1
    rcases Option.map_eq_some_iff.mp h1.symm with ⟨w, hw, hwe⟩
    exact hw.trans (congr_arg some (φ.toEquiv.injective hwe))
  rw [LabeledReducedGraph.isCyclicallyReduced_iff, ← hA, ← hB, PSLGraph.isCyclicallyReduced_iff]
  have hred := (PSLGraph.isReduced_iff _ _).mp (stallingsGraph_isReduced (accSubgroup Γ))
  exact ⟨fun h ↦ h.2 _, fun ⟨ha, hb⟩ ↦ ⟨hred.1, fun v ↦
    by classical exact if hv : v = stallingsRoot (accSubgroup Γ) then hv ▸ ⟨ha, hb⟩
      else hred.2 v hv⟩⟩
/-- Number of rooted labeled `PSL(2, ℤ)`-cyclically reduced graphs of combinatorial type `τ`. -/
noncomputable def LCountCR (τ : CombType) : ℕ :=
  Fintype.card { Γ : LabeledReducedGraph τ.n // Γ.combType = τ ∧ Γ.IsCyclicallyReduced }
theorem LCountCR_def (τ : CombType) : LCountCR τ =
    Fintype.card { Γ : LabeledReducedGraph τ.n // Γ.combType = τ ∧ Γ.IsCyclicallyReduced } := by rfl
/-- Number of `PSL(2, ℤ)`-cyclically reduced subgroups of combinatorial type `τ`. -/
noncomputable def HCountCR (τ : CombType) : ℕ := Nat.card
  { H : Subgroup PSL(2, ℤ) // IsStallingsCombType H τ ∧ (stallingsGraph H).IsCyclicallyReduced }
theorem HCountCR_def (τ : CombType) : HCountCR τ = Nat.card { H : Subgroup PSL(2, ℤ) //
    IsStallingsCombType H τ ∧ (stallingsGraph H).IsCyclicallyReduced } := by rfl
/-- Rooted labeled `PSL(2, ℤ)`-cyclically reduced graphs of type `τ` number `τ.n * sCount τ`. -/
theorem LCountCR_eq (τ : CombType) : LCountCR τ = τ.n * sCount τ := by
  classical
  have e0 := Equiv.subtypeEquivRight fun Γ : LabeledReducedGraph τ.n ↦
    and_congr_right fun (_ : Γ.combType = τ) ↦ Γ.isCyclicallyReduced_iff
  rw [LCountCR_def, Fintype.card_congr (e0.trans (labeledReducedEquivCR τ)), Fintype.card_prod,
    Fintype.card_coe, Nat.card_Icc, show τ.n + 1 - 1 = τ.n by omega, ← sCount_def, mul_comm]
theorem LCountCR_eq_factorial_mul_HCountCR (τ : CombType) :
    LCountCR τ = τ.n.factorial * HCountCR τ := by
  rw [LCountCR_def, HCountCR_def, ← Nat.card_eq_fintype_card,
    ← card_labeledReduced_pred_eq_factorial_mul τ (fun H ↦ (stallingsGraph H).IsCyclicallyReduced)]
  exact Nat.card_congr
    (Equiv.subtypeEquivRight fun Γ ↦ and_congr_right fun _ ↦ (acc_isCR_iff Γ).symm)
theorem factorial_dvd_mul_sCount (τ : CombType) : τ.n.factorial ∣ τ.n * sCount τ :=
  ⟨HCountCR τ, (LCountCR_eq τ).symm.trans (LCountCR_eq_factorial_mul_HCountCR τ)⟩
/-- Count of `PSL(2, ℤ)`-cyclically reduced subgroups of type `τ`: `τ.n * sCount τ / τ.n!`. -/
theorem HCountCR_eq (τ : CombType) : HCountCR τ = τ.n * sCount τ / τ.n.factorial := by
  rw [← LCountCR_eq τ, LCountCR_eq_factorial_mul_HCountCR τ,
    Nat.mul_div_cancel_left _ (Nat.factorial_pos τ.n)]
theorem HCountCR_eq_rat (τ : CombType) :
    (HCountCR τ : ℚ) = (τ.n * sCount τ : ℚ) / (τ.n.factorial : ℚ) := by
  rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero τ.n)), ← Nat.cast_mul, mul_comm,
    ← LCountCR_eq_factorial_mul_HCountCR τ, LCountCR_eq τ, Nat.cast_mul]

/-! ### 4. Example 4.1 (Small Sizes $n = 1, 2$) and Verified Errata Counterexamples -/
/-- The 4 labeled `PSL(2, ℤ)`-reduced graphs of size $1$. -/
def mkLabeledReducedOne (ha hb : Bool) : LabeledReducedGraph 1 :=
  { root := 1, root_mem := by decide, aEdge := fun v ↦ if v = 1 ∧ ha then some 1 else none
    bEdge := fun v ↦ if v = 1 ∧ hb then some 1 else none
    aEdge_mem := fun h ↦ by split_ifs at h; simp_all
    aEdge_symm := fun h ↦ by split_ifs at h; simp_all
    bEdge_mem := fun h ↦ by split_ifs at h; simp_all
    bEdge_inj := fun h₁ h₂ ↦ by split_ifs at h₁ h₂; simp_all
    bEdge_tri := fun h₁ h₂ ↦ by split_ifs at h₁ h₂; simp_all
    connected := fun u hu v hv ↦ (show u = v by rw [Finset.mem_Icc] at hu hv; omega) ▸ .refl
    hasA := (fun _ hv _ ↦ by simp at hv; omega), hasB := fun _ hv _ ↦ by simp at hv; omega }
@[simp] theorem mkLabeledReducedOne_combType (ha hb : Bool) :
    (mkLabeledReducedOne ha hb).combType = ⟨1, 0, 0, if ha then 1 else 0, if hb then 1 else 0⟩ := by
  classical cases ha <;> cases hb <;> ext <;>
    simp [LabeledReducedGraph.combType_n, LabeledReducedGraph.combType_k₂,
      LabeledReducedGraph.combType_k₃, LabeledReducedGraph.combType_l₂,
      LabeledReducedGraph.combType_l₃, mkLabeledReducedOne, Finset.filter_singleton]
/-- Every 1-vertex labeled `PSL(2, ℤ)`-reduced graph is one of `mkLabeledReducedOne ha hb`. -/
theorem labeledReducedOne_eq (Γ : LabeledReducedGraph 1) :
    Γ = mkLabeledReducedOne (Γ.aEdge 1).isSome (Γ.bEdge 1).isSome := by
  have h1 {v : ℕ} (hv : v ∈ Finset.Icc 1 1) : v = 1 := by simp at hv; omega
  have hf (f : ℕ → Option ℕ)
      (hm : ∀ {u v}, f u = some v → u ∈ Finset.Icc 1 1 ∧ v ∈ Finset.Icc 1 1) :
      f 1 = if (1 : ℕ) = 1 ∧ (f 1).isSome then some 1 else none := by
    cases h : f 1 with | none => simp | some _ => simp [h1 (hm h).2]
  exact LabeledReducedGraph.ext_on_Icc (h1 Γ.root_mem)
    (fun _ hv ↦ by cases h1 hv; exact hf Γ.aEdge Γ.aEdge_mem)
    (fun _ hv ↦ by cases h1 hv; exact hf Γ.bEdge Γ.bEdge_mem)
private lemma LCount_mkLabeledReducedOne (ha hb : Bool) :
    LCount ⟨1, 0, 0, if ha then 1 else 0, if hb then 1 else 0⟩ = 1 := by
  rw [LCount_def, Fintype.card_eq_one_iff]
  refine ⟨⟨mkLabeledReducedOne ha hb, mkLabeledReducedOne_combType ha hb⟩, fun ⟨Γ, hτ⟩ ↦ ?_⟩
  apply Subtype.ext; change Γ = mkLabeledReducedOne ha hb
  rw [labeledReducedOne_eq Γ] at hτ ⊢; rw [mkLabeledReducedOne_combType] at hτ
  cases h1 : (Γ.aEdge 1).isSome <;> cases h4 : (Γ.bEdge 1).isSome <;>
    cases ha <;> cases hb <;> simp_all
private lemma hcount_of {τ : CombType} {k m : ℕ} (h : LCount τ = k)
    (hm : k / τ.n.factorial = m := by decide) : HCount τ = m := by
  rw [prop_counting_subgroups_by_cb_type_H, h, hm]
theorem sCount_10011 : sCount ⟨1, 0, 0, 1, 1⟩ = 1 := sCount_delta1
theorem LCount_10011 : LCount ⟨1, 0, 0, 1, 1⟩ = 1 := LCount_mkLabeledReducedOne true true
theorem HCount_10011 : HCount ⟨1, 0, 0, 1, 1⟩ = 1 := hcount_of LCount_10011
theorem LCount_10010 : LCount ⟨1, 0, 0, 1, 0⟩ = 1 := LCount_mkLabeledReducedOne true false
theorem HCount_10010 : HCount ⟨1, 0, 0, 1, 0⟩ = 1 := hcount_of LCount_10010
theorem sCount_10010 : sCount ⟨1, 0, 0, 1, 0⟩ = 0 := sCount_eq_zero_of_n_eq_one rfl (by simp)
theorem LCount_10001 : LCount ⟨1, 0, 0, 0, 1⟩ = 1 := LCount_mkLabeledReducedOne false true
theorem HCount_10001 : HCount ⟨1, 0, 0, 0, 1⟩ = 1 := hcount_of LCount_10001
theorem sCount_10001 : sCount ⟨1, 0, 0, 0, 1⟩ = 0 := sCount_eq_zero_of_n_eq_one rfl (by simp)
theorem LCount_10000 : LCount ⟨1, 0, 0, 0, 0⟩ = 1 := LCount_mkLabeledReducedOne false false
theorem HCount_10000 : HCount ⟨1, 0, 0, 0, 0⟩ = 1 := hcount_of LCount_10000
theorem sCount_10000 : sCount ⟨1, 0, 0, 0, 0⟩ = 0 := sCount_eq_zero_of_n_eq_one rfl (by simp)
/-- Every size-$1$ type outside `(1,0,0,1,1)`, `(1,0,0,1,0)`, `(1,0,0,0,1)`, `(1,0,0,0,0)` has
$L(\tau) = H(\tau) = s(\tau) = 0$. -/
theorem counts_eq_zero_of_n_eq_one {τ : CombType} (hn : τ.n = 1) (h1 : τ ≠ ⟨1, 0, 0, 1, 1⟩)
    (h2 : τ ≠ ⟨1, 0, 0, 1, 0⟩) (h3 : τ ≠ ⟨1, 0, 0, 0, 1⟩) (h4 : τ ≠ ⟨1, 0, 0, 0, 0⟩) :
    LCount τ = 0 ∧ HCount τ = 0 ∧ sCount τ = 0 := by
  have hL : LCount τ = 0 := by
    rw [LCount_def, Fintype.card_eq_zero_iff]; refine ⟨fun ⟨Γ, hτ⟩ ↦ ?_⟩
    rcases τ with ⟨_, _, _, _, _⟩; dsimp only at hn; subst hn
    have hτ' := hτ.symm.trans <| (congr_arg LabeledReducedGraph.combType
      (labeledReducedOne_eq Γ)).trans (mkLabeledReducedOne_combType _ _)
    cases ha : (Γ.aEdge 1).isSome <;> cases hb : (Γ.bEdge 1).isSome <;> rw [ha, hb] at hτ'
    exacts [h4 hτ', h3 hτ', h2 hτ', h1 hτ']
  exact ⟨hL, by rw [prop_counting_subgroups_by_cb_type_H, hL, Nat.zero_div],
    sCount_eq_zero_of_n_eq_one hn h1⟩
/-- Erratum counterexample for Example 4.1: the trivial subgroup of type `(1, 0, 0, 0, 0)` has
$H(1,0,0,0,0) = L(1,0,0,0,0) = 1$, although omitted from the size-$1$ list in the paper. -/
theorem ex_small_n_omitted_trivial_counterexample :
    HCount ⟨1, 0, 0, 0, 0⟩ = 1 ∧ LCount ⟨1, 0, 0, 0, 0⟩ = 1 := ⟨HCount_10000, LCount_10000⟩
/-- For size $n = 2$, $s(\tau) = 0$ outside `(2,1,1,0,0)`, `(2,0,1,2,0)`, `(2,1,0,0,2)`. -/
theorem sCount_eq_zero_of_n_eq_two {τ : CombType} (hn : τ.n = 2)
    (h1 : τ ≠ ⟨2, 1, 1, 0, 0⟩) (h2 : τ ≠ ⟨2, 0, 1, 2, 0⟩) (h3 : τ ≠ ⟨2, 1, 0, 0, 2⟩) :
    sCount τ = 0 := by
  rw [sCount_def, Fintype.card_eq_zero_iff]; refine ⟨fun ⟨Γ, _, hτ⟩ ↦ ?_⟩
  rcases combType_of_card_two Γ (by
    simpa [WeakLabeledGraph.combType_n, hn] using congr_arg CombType.n hτ) with h | h | h
  exacts [h1 (hτ.symm.trans h), h2 (hτ.symm.trans h), h3 (hτ.symm.trans h)]
private lemma s2_zero {k₂ k₃ l₂ l₃ : ℕ}
    (h1 : CombType.mk 2 k₂ k₃ l₂ l₃ ≠ ⟨2, 1, 1, 0, 0⟩ := by simp)
    (h2 : CombType.mk 2 k₂ k₃ l₂ l₃ ≠ ⟨2, 0, 1, 2, 0⟩ := by simp)
    (h3 : CombType.mk 2 k₂ k₃ l₂ l₃ ≠ ⟨2, 1, 0, 0, 2⟩ := by simp) :
    sCount ⟨2, k₂, k₃, l₂, l₃⟩ = 0 := sCount_eq_zero_of_n_eq_two rfl h1 h2 h3
private lemma l2_eval {k₂ k₃ l₂ l₃ a b c m : ℕ} (h0 : sCount ⟨2, k₂, k₃, l₂, l₃⟩ = a)
    (hA : sCount ⟨2, k₂, k₃, l₂ + 1, l₃⟩ = b) (hB : sCount ⟨2, k₂, k₃, l₂, l₃ + 1⟩ = c)
    (hm : 2 * a + (l₂ + 1) * b + (l₃ + 1) * c = m := by decide) :
    LCount ⟨2, k₂, k₃, l₂, l₃⟩ = m := by
  rw [prop_counting_subgroups_by_cb_type_L _ le_rfl, h0, hA, hB]; exact hm
theorem sCount_21100 : sCount ⟨2, 1, 1, 0, 0⟩ = 2 := sCount_delta2
theorem LCount_21100 : LCount ⟨2, 1, 1, 0, 0⟩ = 4 := l2_eval sCount_delta2 s2_zero s2_zero
theorem HCount_21100 : HCount ⟨2, 1, 1, 0, 0⟩ = 2 := hcount_of LCount_21100
theorem sCount_20120 : sCount ⟨2, 0, 1, 2, 0⟩ = 2 := sCount_delta3
theorem LCount_20120 : LCount ⟨2, 0, 1, 2, 0⟩ = 4 := l2_eval sCount_delta3 s2_zero s2_zero
theorem HCount_20120 : HCount ⟨2, 0, 1, 2, 0⟩ = 2 := hcount_of LCount_20120
theorem sCount_21002 : sCount ⟨2, 1, 0, 0, 2⟩ = 1 := sCount_delta4
theorem LCount_21002 : LCount ⟨2, 1, 0, 0, 2⟩ = 2 := l2_eval sCount_delta4 s2_zero s2_zero
theorem HCount_21002 : HCount ⟨2, 1, 0, 0, 2⟩ = 1 := hcount_of LCount_21002
theorem sCount_20110 : sCount ⟨2, 0, 1, 1, 0⟩ = 0 := s2_zero
theorem LCount_20110 : LCount ⟨2, 0, 1, 1, 0⟩ = 4 := l2_eval sCount_20110 sCount_delta3 s2_zero
theorem HCount_20110 : HCount ⟨2, 0, 1, 1, 0⟩ = 2 := hcount_of LCount_20110
theorem sCount_21001 : sCount ⟨2, 1, 0, 0, 1⟩ = 0 := s2_zero
theorem LCount_21001 : LCount ⟨2, 1, 0, 0, 1⟩ = 2 := l2_eval sCount_21001 s2_zero sCount_delta4
theorem HCount_21001 : HCount ⟨2, 1, 0, 0, 1⟩ = 1 := hcount_of LCount_21001
/-- Every size-$2$ type outside `(2,1,1,0,0)`, `(2,0,1,2,0)`, `(2,1,0,0,2)`, `(2,0,1,1,0)`,
`(2,1,0,0,1)` has $L(\tau) = H(\tau) = s(\tau) = 0$. -/
theorem counts_eq_zero_of_n_eq_two {τ : CombType} (hn : τ.n = 2) (h1 : τ ≠ ⟨2, 1, 1, 0, 0⟩)
    (h2 : τ ≠ ⟨2, 0, 1, 2, 0⟩) (h3 : τ ≠ ⟨2, 1, 0, 0, 2⟩) (h4 : τ ≠ ⟨2, 0, 1, 1, 0⟩)
    (h5 : τ ≠ ⟨2, 1, 0, 0, 1⟩) : LCount τ = 0 ∧ HCount τ = 0 ∧ sCount τ = 0 := by
  rcases τ with ⟨_, k₂, k₃, l₂, l₃⟩; dsimp only at hn; subst hn
  have hs0 := sCount_eq_zero_of_n_eq_two rfl h1 h2 h3
  have hsA := sCount_eq_zero_of_n_eq_two (τ := ⟨2, k₂, k₃, l₂ + 1, l₃⟩) rfl (by simp)
    (fun h ↦ h4 (by cases h; rfl)) (by simp)
  have hsB := sCount_eq_zero_of_n_eq_two (τ := ⟨2, k₂, k₃, l₂, l₃ + 1⟩) rfl (by simp) (by simp)
    (fun h ↦ h5 (by cases h; rfl))
  have hL : LCount ⟨2, k₂, k₃, l₂, l₃⟩ = 0 := by
    rw [prop_counting_subgroups_by_cb_type_L _ le_rfl, hs0, hsA, hsB]; simp
  exact ⟨hL, by rw [prop_counting_subgroups_by_cb_type_H, hL, Nat.zero_div], hs0⟩
/-- Erratum counterexample for Example 4.1: for $\tau = (2, 0, 1, 1, 0)$, the true values are
$L(\tau) = 4$ and $H(\tau) = 2$ (not $L = 2$ and $H = 1$ as printed in the paper). -/
theorem ex_small_n_20110_counterexample : LCount ⟨2, 0, 1, 1, 0⟩ = 4 ∧
    HCount ⟨2, 0, 1, 1, 0⟩ = 2 ∧ LCount ⟨2, 0, 1, 1, 0⟩ ≠ 2 ∧ HCount ⟨2, 0, 1, 1, 0⟩ ≠ 1 :=
  ⟨LCount_20110, HCount_20110, by rw [LCount_20110]; decide, by rw [HCount_20110]; decide⟩
end
end Papers.arxiv_2310_18923

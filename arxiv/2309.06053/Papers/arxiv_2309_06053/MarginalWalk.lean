module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Richard Guo, Qingyuan Zhao, "Confounder
   selection via iterative graph expansion", arXiv:2309.06053, https://arxiv.org/abs/2309.06053,
   DOI: https://doi.org/10.1214/25-aos2577. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Causal.LatentProjection
public import Papers.arxiv_2309_06053.Defs

/-!
# Preservation of Unblocked Simple Walks under Graph Marginalization

This module formalizes Section 4.1 (`Lemma 3`) and its complete proof in Appendix B.3 of
`arXiv:2309.06053` (*Confounder selection via iterative graph expansion* by F. Richard Guo and
Qingyuan Zhao) on `Statistics.DirectedMixedGraph V` under standard Lean axioms.

Given an acyclic directed mixed graph `G` over `V`, vertices `A, B ∈ V'`, and a conditioning set
`C ⊆ V'`, marginalizing `G` onto `V'` via `G.latentProjection V'` preserves the existence of
non-ancestrally unblocked endpoint-simple walks across all four walk classes:
directed walks (`unblockedSimpleDirectedWalks`), collider-free confounding walks
(`unblockedSimpleConfArcWalks`), confounding walks (`unblockedSimpleConfWalks`), and general
mixed walks (`unblockedSimpleWalks`).

## Proof architecture (`Appendix B.3`)

- **Latent self-loop elimination in `G`**: Any contiguous latent subwalk `σ : G.Walk D D` of
  positive length returning to the same observed vertex `D ∈ V'` with strict interior outside `V'`
  is collider-free (since `C ⊆ V'`) and therefore carries arrowheads into `D` at both ends by
  acyclicity of `G`. Because `D` is either in `C` (making both incident junctions colliders) or
  outside `C` (making both incident junctions non-colliders), excising `σ` preserves simplicity,
  non-ancestral unblocking given `C`, endpoint arrowheads, collider-freeness, and directedness.
- **Forward marginalization (`G` to `G.latentProjection V'`)**: Once latent self-loops are
  eliminated, every minimal subwalk between observed vertices `D_i, D_{i+1} ∈ V'` with interior
  outside `V'` has distinct endpoints `D_i ≠ D_{i+1}` and projects to a single forward, backward,
  or bidirected step in `G.latentProjection V'` with matching endpoint marks.
- **Reverse expansion (`G.latentProjection V'` to `G`)**: Replacing each marginalized step in
  `G.latentProjection V'` by a witnessing collider-free path in `G` with strict interior outside
  `V'` produces an endpoint-simple unblocked walk in `G` with the exact same collider vertices and
  endpoint arrowheads.

## Main declarations

- Walk-level marginalization and expansion:
  `exists_projected_unblockedSimpleWalk`, `exists_lifted_unblockedSimpleWalk`.
- Marginal walk preservation equivalences (`Lemma 3`, `Appendix B.3`):
  `lemma3_walk_preserve_directed`, `lemma3_walk_preserve_confArc`,
  `lemma3_walk_preserve_confPath`, `lemma3_walk_preserve_mConn`.
-/

public section

namespace Papers.arxiv_2309_06053

open Statistics Statistics.DirectedMixedGraph Relation Set

section LatentArcProjection
variable {V : Type*}

private lemma split_support_walk {G : DirectedMixedGraph V} {u v x : V} (p : G.Walk u v)
    (hx : x ∈ p.support) : ∃ (p₁ : G.Walk u x) (p₂ : G.Walk x v), p = p₁.append p₂ := by
  induction p with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at hx
    subst hx
    exact ⟨.nil, .nil, by simp⟩
  | cons s q ih =>
    rw [Walk.support_cons] at hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ⟨.nil, .cons s q, by simp⟩
    · obtain ⟨q₁, q₂, rfl⟩ := ih hx'
      exact ⟨.cons s q₁, q₂, by simp⟩

private lemma exists_loop_of_not_isPath_walk {G : DirectedMixedGraph V} {u v : V} {p : G.Walk u v}
    (hp : ¬ p.IsPath) :
    ∃ (x : V) (p₁ : G.Walk u x) (l : G.Walk x x) (p₂ : G.Walk x v),
      0 < l.length ∧ p = p₁.append (l.append p₂) := by
  classical
  induction p with
  | nil => exact (hp Walk.isPath_nil).elim
  | @cons a _ _ s q ih =>
    rw [Walk.isPath_iff, Walk.support_cons, List.nodup_cons] at hp
    by_cases ha : a ∈ q.support
    · obtain ⟨q₁, q₂, rfl⟩ := split_support_walk q ha
      exact ⟨a, .nil, .cons s q₁, q₂, by simp, by simp⟩
    · obtain ⟨x, q₁, l, q₂, hl, rfl⟩ := ih (fun hq ↦ hp ⟨ha, Walk.isPath_iff.mp hq⟩)
      exact ⟨x, .cons s q₁, l, q₂, hl, by simp⟩

private lemma isColliderFree_erase_interior_loop {G : DirectedMixedGraph V} (hG : G.IsADMG)
    {u x v : V} {w₁ : G.Walk u x} {l : G.Walk x x} {w₂ : G.Walk x v}
    (hw₁ : 0 < w₁.length) (hl : 0 < l.length) (hw₂ : 0 < w₂.length)
    (hcf : (w₁.append (l.append w₂)).IsColliderFree) :
    (w₁.append w₂).IsColliderFree := by
  have hc₁ : w₁.colliders = [] :=
    Walk.isColliderFree_iff.mp ((Walk.isSubwalk_append_left w₁ _).isColliderFree hcf)
  have hc₂ : w₂.colliders = [] := Walk.isColliderFree_iff.mp
    (Walk.IsSubwalk.isColliderFree
      (Walk.isSubwalk_iff.mpr ⟨w₁.append l, .nil, by simp [Walk.append_assoc]⟩) hcf)
  have hcl : l.IsColliderFree :=
    Walk.IsSubwalk.isColliderFree (Walk.isSubwalk_iff.mpr ⟨w₁, w₂, rfl⟩) hcf
  have ht₁ : w₁.hasTermHead = false := by
    cases hterm : w₁.hasTermHead
    · rfl
    · have hcol := Walk.isColliderFree_iff.mp hcf
      rw [Walk.colliders_append hw₁ (by simp; omega), Walk.hasInitHead_append_of_length_pos w₂ hl,
        hterm, Bool.true_and] at hcol
      have hl_init : l.hasInitHead = false := by
        cases hi : l.hasInitHead <;> [rfl; (rw [hi] at hcol; simp at hcol)]
      exact (isADMG_iff_forall_not_transGen.mp hG x
        ((hcl.isDirected_of_hasInitHead_eq_false hl_init).transGen hl)).elim
  rw [Walk.isColliderFree_iff, Walk.colliders_append hw₁ hw₂, hc₁, hc₂, ht₁, Bool.false_and]
  rfl

private lemma exists_isPath_of_isColliderFree_avoiding {G : DirectedMixedGraph V} (hG : G.IsADMG)
    {V' : Set V} {u v : V} (hne : u ≠ v) (huV' : u ∈ V') (hvV' : v ∈ V') {w : G.Walk u v}
    (hw_pos : 0 < w.length) (hw_cf : w.IsColliderFree) (hw_init : w.hasInitHead = true)
    (hw_term : w.hasTermHead = true) (hw_int : ∀ z ∈ w.interiorSupport, z ∉ V') :
    ∃ p : G.Walk u v, 0 < p.length ∧ p.IsPath ∧ p.IsColliderFree ∧
      p.hasInitHead = true ∧ p.hasTermHead = true ∧ ∀ z ∈ p.interiorSupport, z ∉ V' := by
  suffices ∀ (n : ℕ) (r : G.Walk u v), r.length ≤ n → 0 < r.length → r.IsColliderFree →
      r.hasInitHead = true → r.hasTermHead = true → (∀ z ∈ r.interiorSupport, z ∉ V') →
      ∃ p : G.Walk u v, 0 < p.length ∧ p.IsPath ∧ p.IsColliderFree ∧
        p.hasInitHead = true ∧ p.hasTermHead = true ∧ ∀ z ∈ p.interiorSupport, z ∉ V' from
    this w.length w le_rfl hw_pos hw_cf hw_init hw_term hw_int
  intro n; induction n with
  | zero => intro _ hle hpos; omega
  | succ n ih =>
    intro r hle hpos hcf hinit hterm hint
    classical
    by_cases hpath : r.IsPath
    · exact ⟨r, hpos, hpath, hcf, hinit, hterm, hint⟩
    · obtain ⟨x, w₁, l, w₂, hl, rfl⟩ := exists_loop_of_not_isPath_walk hpath
      have hw₁_pos : 0 < w₁.length := by
        cases w₁ with
        | nil =>
          cases w₂ with
          | nil => exact (hne rfl).elim
          | cons sb rb =>
            have hu_mem :
                u ∈ ((.nil : G.Walk u u).append (l.append (.cons sb rb))).interiorSupport := by
              rw [Walk.nil_append, Walk.interiorSupport_append hl (by simp)]; simp
            exact (hint u hu_mem huV').elim
        | cons _ _ => simp
      have hw₂_pos : 0 < w₂.length := by
        cases w₂ with
        | nil =>
          have hv_mem : v ∈ (w₁.append (l.append .nil)).interiorSupport := by
            rw [Walk.append_nil, Walk.interiorSupport_append hw₁_pos hl]; simp
          exact (hint v hv_mem hvV').elim
        | cons _ _ => simp
      have hint' : ∀ z ∈ (w₁.append w₂).interiorSupport, z ∉ V' := by
        intro z hz
        rw [Walk.interiorSupport_append hw₁_pos hw₂_pos, List.mem_append, List.mem_cons] at hz
        rcases hz with hz | rfl | hz
        · exact hint z (w₁.interiorSupport_subset_append_left (l.append w₂) hz)
        · exact hint z (by rw [Walk.interiorSupport_append hw₁_pos (by simp; omega)]; simp)
        · exact hint z (Walk.interiorSupport_subset_append_right w₁ _
            (Walk.interiorSupport_subset_append_right l w₂ hz))
      have hinit' : (w₁.append w₂).hasInitHead = true := by
        rw [Walk.hasInitHead_append_of_length_pos w₂ hw₁_pos]
        rwa [Walk.hasInitHead_append_of_length_pos (l.append w₂) hw₁_pos] at hinit
      have hterm' : (w₁.append w₂).hasTermHead = true := by
        rw [Walk.hasTermHead_append_of_length_pos w₁ hw₂_pos]
        have hterm_assoc : ((w₁.append l).append w₂).hasTermHead = true := by
          rwa [Walk.append_assoc]
        rwa [Walk.hasTermHead_append_of_length_pos (w₁.append l) hw₂_pos] at hterm_assoc
      exact ih (w₁.append w₂) (by simp only [Walk.length_append] at hle ⊢; omega)
        (by simp; omega) (isColliderFree_erase_interior_loop hG hw₁_pos hl hw₂_pos hcf)
        hinit' hterm' hint'

private lemma project_latent_arc_to_step {G : DirectedMixedGraph V} (hG : G.IsADMG) {V' : Set V}
    {x y : V} (hx : x ∈ V') (hy : y ∈ V') (hne : x ≠ y) {w : G.Walk x y} (hw_pos : 0 < w.length)
    (hw_cf : w.IsColliderFree) (hw_int : ∀ z ∈ w.interiorSupport, z ∉ V') :
    ∃ s' : (G.latentProjection V').Step ⟨x, hx⟩ ⟨y, hy⟩,
      s'.hasInitHead = w.hasInitHead ∧
      s'.hasTermHead = w.hasTermHead ∧
      (w.IsDirected → s'.IsFwd) := by
  cases hi : w.hasInitHead
  · have hdir : w.IsDirected := hw_cf.isDirected_of_hasInitHead_eq_false hi
    have hpath : w.IsPath := hG.isPath_of_isDirected hdir
    have ht : w.hasTermHead = true := hdir.hasTermHead_of_length_pos hw_pos
    have hadj : (G.latentProjection V').directed.Adj ⟨x, hx⟩ ⟨y, hy⟩ :=
      (latentProjection_directed_adj G V' _ _).mpr ⟨w, hw_pos, hpath, hdir, hw_int⟩
    exact ⟨.fwd hadj, by simp, by simp [ht], fun _ ↦ Step.isFwd_fwd hadj⟩
  · cases ht : w.hasTermHead
    · have hrdir : w.IsReverseDirected := hw_cf.isReverseDirected_of_hasTermHead_eq_false ht
      have hdir_rev : w.reverse.IsDirected := Walk.isDirected_reverse_iff.mpr hrdir
      have hpath_rev : w.reverse.IsPath := hG.isPath_of_isDirected hdir_rev
      have hadj : (G.latentProjection V').directed.Adj ⟨y, hy⟩ ⟨x, hx⟩ :=
        (latentProjection_directed_adj G V' _ _).mpr
          ⟨w.reverse, by simpa using hw_pos, hpath_rev, hdir_rev,
            fun z hz ↦ hw_int z (by simpa using hz)⟩
      refine ⟨.bwd hadj, by simp, by simp, fun hdir ↦ ?_⟩
      exact absurd (hdir.hasInitHead_eq_false.symm.trans hi) Bool.false_ne_true
    · have hadj : (G.latentProjection V').bidirected.Adj ⟨x, hx⟩ ⟨y, hy⟩ :=
        (latentProjection_bidirected_adj G V' _ _).mpr
          (exists_isPath_of_isColliderFree_avoiding hG hne hx hy hw_pos hw_cf hi ht hw_int)
      refine ⟨.bidir hadj, by simp, by simp, fun hdir ↦ ?_⟩
      exact absurd (hdir.hasInitHead_eq_false.symm.trans hi) Bool.false_ne_true

end LatentArcProjection

section LatentLoopElimination
variable {V : Type*}

private def HasLatentSelfLoop {G : DirectedMixedGraph V} (V' : Set V) {A B : V}
    (w : G.Walk A B) : Prop :=
  ∃ (D : V) (w₁ : G.Walk A D) (σ : G.Walk D D) (w₂ : G.Walk D B),
    D ∈ V' ∧ 0 < σ.length ∧ (∀ z ∈ σ.interiorSupport, z ∉ V') ∧
    w = w₁.append (σ.append w₂)

private lemma erase_latent_self_loop {G : DirectedMixedGraph V} (hG : G.IsADMG) {C V' : Set V}
    (hCV' : C ⊆ V') {A D B : V} {w₁ : G.Walk A D} {σ : G.Walk D D} {w₂ : G.Walk D B}
    (hw₁ : 0 < w₁.length) (hσ : 0 < σ.length) (hw₂ : 0 < w₂.length)
    (hσ_int : ∀ z ∈ σ.interiorSupport, z ∉ V')
    (hsimple : IsSimpleWalk (w₁.append (σ.append w₂)))
    (hunb : IsWalkUnblocked (w₁.append (σ.append w₂)) C) :
    IsSimpleWalk (w₁.append w₂) ∧
      IsWalkUnblocked (w₁.append w₂) C ∧
      (w₁.append w₂).hasInitHead = (w₁.append (σ.append w₂)).hasInitHead ∧
      (w₁.append w₂).hasTermHead = (w₁.append (σ.append w₂)).hasTermHead ∧
      ((w₁.append (σ.append w₂)).IsColliderFree → (w₁.append w₂).IsColliderFree) ∧
      ((w₁.append (σ.append w₂)).IsDirected → (w₁.append w₂).IsDirected) := by
  obtain ⟨_, hs_ne, hs_A, hs_B⟩ := isSimpleWalk_iff.mp hsimple
  obtain ⟨hunb_nc, hunb_col⟩ := isWalkUnblocked_iff.mp hunb
  have hsub_w₁ : w₁.IsSubwalk (w₁.append (σ.append w₂)) := Walk.isSubwalk_append_left w₁ _
  have hsub_σ : σ.IsSubwalk (w₁.append (σ.append w₂)) := Walk.isSubwalk_iff.mpr ⟨w₁, w₂, rfl⟩
  have hsub_w₂ : w₂.IsSubwalk (w₁.append (σ.append w₂)) :=
    Walk.isSubwalk_iff.mpr ⟨w₁.append σ, .nil, by simp [Walk.append_assoc]⟩
  have hσ_cf : σ.IsColliderFree := by
    rw [Walk.isColliderFree_iff, List.eq_nil_iff_forall_not_mem]
    intro z hz
    have hzC : z ∈ C := hunb_col z (hsub_σ.colliders_subset hz)
    have hz_int : z ∈ σ.interiorSupport := Walk.mem_interiorSupport_iff.mpr (.inl hz)
    exact hσ_int z hz_int (hCV' hzC)
  have hσ_init : σ.hasInitHead = true := by
    cases hi : σ.hasInitHead
    · exact (isADMG_iff_forall_not_transGen.mp hG D
        ((hσ_cf.isDirected_of_hasInitHead_eq_false hi).transGen hσ)).elim
    · rfl
  have hσ_term : σ.hasTermHead = true := by
    cases ht : σ.hasTermHead
    · have hrdir : σ.IsReverseDirected := hσ_cf.isReverseDirected_of_hasTermHead_eq_false ht
      have hdir_rev : σ.reverse.IsDirected := Walk.isDirected_reverse_iff.mpr hrdir
      exact (isADMG_iff_forall_not_transGen.mp hG D
        (hdir_rev.transGen (by simpa using hσ))).elim
    · rfl
  have hσw₂_pos : 0 < (σ.append w₂).length := by simp; omega
  have hw₁σ_pos : 0 < (w₁.append σ).length := by simp; omega
  have hleft_col : w₁.hasTermHead = true → D ∈ (w₁.append (σ.append w₂)).colliders := by
    intro ht₁
    rw [Walk.colliders_append hw₁ hσw₂_pos, Walk.hasInitHead_append_of_length_pos w₂ hσ,
      ht₁, hσ_init]
    simp
  have hleft_nc : w₁.hasTermHead = false → D ∈ (w₁.append (σ.append w₂)).nonColliders := by
    intro ht₁
    rw [Walk.nonColliders_append hw₁ hσw₂_pos, Walk.hasInitHead_append_of_length_pos w₂ hσ,
      ht₁, hσ_init]
    simp
  have hright_col : w₂.hasInitHead = true → D ∈ (w₁.append (σ.append w₂)).colliders := by
    intro hi₂
    rw [← Walk.append_assoc, Walk.colliders_append hw₁σ_pos hw₂,
      Walk.hasTermHead_append_of_length_pos w₁ hσ, hσ_term, hi₂]
    simp
  have hright_nc : w₂.hasInitHead = false → D ∈ (w₁.append (σ.append w₂)).nonColliders := by
    intro hi₂
    rw [← Walk.append_assoc, Walk.nonColliders_append hw₁σ_pos hw₂,
      Walk.hasTermHead_append_of_length_pos w₁ hσ, hσ_term, hi₂]
    simp
  have hint_sub : (w₁.append w₂).interiorSupport ⊆
      (w₁.append (σ.append w₂)).interiorSupport := by
    intro z hz
    rw [Walk.interiorSupport_append hw₁ hw₂, List.mem_append, List.mem_cons] at hz
    rcases hz with hz | rfl | hz
    · exact w₁.interiorSupport_subset_append_left (σ.append w₂) hz
    · rw [Walk.interiorSupport_append hw₁ hσw₂_pos]; simp
    · exact Walk.interiorSupport_subset_append_right w₁ _
        (Walk.interiorSupport_subset_append_right σ w₂ hz)
  have hsimple' : IsSimpleWalk (w₁.append w₂) :=
    isSimpleWalk_iff.mpr ⟨by simp; omega, hs_ne,
      fun hA ↦ hs_A (hint_sub hA),
      fun hB ↦ hs_B (hint_sub hB)⟩
  have hunb' : IsWalkUnblocked (w₁.append w₂) C := by
    rw [isWalkUnblocked_iff, Walk.nonColliders_append hw₁ hw₂, Walk.colliders_append hw₁ hw₂]
    by_cases hDC : D ∈ C
    · have ht₁ : w₁.hasTermHead = true := by
        cases h : w₁.hasTermHead
        · exact (hunb_nc D (hleft_nc h) hDC).elim
        · rfl
      have hi₂ : w₂.hasInitHead = true := by
        cases h : w₂.hasInitHead
        · exact (hunb_nc D (hright_nc h) hDC).elim
        · rfl
      rw [ht₁, hi₂]
      refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
      · simp only [Bool.and_self, ↓reduceIte, List.append_nil, List.mem_append] at hz
        exact hz.elim (fun h ↦ hunb_nc z (hsub_w₁.nonColliders_subset h))
          (fun h ↦ hunb_nc z (hsub_w₂.nonColliders_subset h))
      · simp only [Bool.and_self, ↓reduceIte, List.append_assoc, List.singleton_append,
          List.mem_append, List.mem_cons] at hz
        rcases hz with h | rfl | h
        · exact hunb_col z (hsub_w₁.colliders_subset h)
        · exact hDC
        · exact hunb_col z (hsub_w₂.colliders_subset h)
    · have ht₁ : w₁.hasTermHead = false := by
        cases h : w₁.hasTermHead
        · rfl
        · exact (hDC (hunb_col D (hleft_col h))).elim
      have hi₂ : w₂.hasInitHead = false := by
        cases h : w₂.hasInitHead
        · rfl
        · exact (hDC (hunb_col D (hright_col h))).elim
      rw [ht₁, hi₂]
      refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
      · simp only [Bool.and_self, Bool.false_eq_true, ↓reduceIte, List.append_assoc,
          List.singleton_append, List.mem_append, List.mem_cons] at hz
        rcases hz with h | rfl | h
        · exact hunb_nc z (hsub_w₁.nonColliders_subset h)
        · exact hDC
        · exact hunb_nc z (hsub_w₂.nonColliders_subset h)
      · simp only [Bool.and_self, Bool.false_eq_true, ↓reduceIte, List.append_nil,
          List.mem_append] at hz
        exact hz.elim (fun h ↦ hunb_col z (hsub_w₁.colliders_subset h))
          (fun h ↦ hunb_col z (hsub_w₂.colliders_subset h))
  refine ⟨hsimple', hunb', ?_, ?_, ?_, ?_⟩
  · rw [Walk.hasInitHead_append_of_length_pos w₂ hw₁,
      Walk.hasInitHead_append_of_length_pos (σ.append w₂) hw₁]
  · rw [Walk.hasTermHead_append_of_length_pos w₁ hw₂, ← Walk.append_assoc,
      Walk.hasTermHead_append_of_length_pos (w₁.append σ) hw₂]
  · exact isColliderFree_erase_interior_loop hG hw₁ hσ hw₂
  · intro hdir
    obtain ⟨hd₁, _, hd₂⟩ := by simpa [Walk.isDirected_append_iff] using hdir
    exact Walk.isDirected_append_iff.mpr ⟨hd₁, hd₂⟩

private lemma exists_noLatentSelfLoop_of_simple_unblocked {G : DirectedMixedGraph V}
    (hG : G.IsADMG) {C V' : Set V} (hCV' : C ⊆ V') {A B : V} {w : G.Walk A B}
    (hsimple : IsSimpleWalk w) (hunb : IsWalkUnblocked w C) :
    ∃ π₀ : G.Walk A B,
      IsSimpleWalk π₀ ∧
      IsWalkUnblocked π₀ C ∧
      ¬ HasLatentSelfLoop V' π₀ ∧
      π₀.hasInitHead = w.hasInitHead ∧
      π₀.hasTermHead = w.hasTermHead ∧
      (w.IsColliderFree → π₀.IsColliderFree) ∧
      (w.IsDirected → π₀.IsDirected) := by
  suffices ∀ (n : ℕ) (u : G.Walk A B), u.length ≤ n → IsSimpleWalk u → IsWalkUnblocked u C →
      ∃ π₀ : G.Walk A B,
        IsSimpleWalk π₀ ∧
        IsWalkUnblocked π₀ C ∧
        ¬ HasLatentSelfLoop V' π₀ ∧
        π₀.hasInitHead = u.hasInitHead ∧
        π₀.hasTermHead = u.hasTermHead ∧
        (u.IsColliderFree → π₀.IsColliderFree) ∧
        (u.IsDirected → π₀.IsDirected) from
    this w.length w le_rfl hsimple hunb
  intro n; induction n with
  | zero =>
    intro u hle hs _
    obtain ⟨hs_pos, _, _, _⟩ := isSimpleWalk_iff.mp hs
    omega
  | succ n ih =>
    intro u hle hs hu
    classical
    by_cases hloop : HasLatentSelfLoop V' u
    · obtain ⟨D, w₁, σ, w₂, _, hσ, hσ_int, rfl⟩ := hloop
      obtain ⟨_, hs_ne, hs_A, hs_B⟩ := isSimpleWalk_iff.mp hs
      have hw₁ : 0 < w₁.length := by
        cases w₁ with
        | nil =>
          cases w₂ with
          | nil => exact (hs_ne rfl).elim
          | cons sb rb =>
            have hA_int :
                A ∈ ((.nil : G.Walk A A).append (σ.append (.cons sb rb))).interiorSupport := by
              rw [Walk.nil_append, Walk.interiorSupport_append hσ (by simp)]; simp
            exact (hs_A hA_int).elim
        | cons _ _ => simp
      have hw₂ : 0 < w₂.length := by
        cases w₂ with
        | nil =>
          have hB_int : B ∈ (w₁.append (σ.append .nil)).interiorSupport := by
            rw [Walk.append_nil, Walk.interiorSupport_append hw₁ hσ]; simp
          exact (hs_B hB_int).elim
        | cons _ _ => simp
      obtain ⟨hs', hu', hinit', hterm', hcf', hdir'⟩ :=
        erase_latent_self_loop hG hCV' hw₁ hσ hw₂ hσ_int hs hu
      have hlen' : (w₁.append w₂).length ≤ n := by
        simp only [Walk.length_append] at hle ⊢
        omega
      obtain ⟨π₀, hs₀, hu₀, hno₀, hi₀, ht₀, hcf₀, hdir₀⟩ := ih (w₁.append w₂) hlen' hs' hu'
      exact ⟨π₀, hs₀, hu₀, hno₀, hi₀.trans hinit', ht₀.trans hterm',
        fun hcf ↦ hcf₀ (hcf' hcf), fun hd ↦ hdir₀ (hdir' hd)⟩
    · exact ⟨u, hs, hu, hloop, rfl, rfl, id, id⟩

end LatentLoopElimination

section ForwardMarginalization
variable {V : Type*}

private lemma project_subwalk_of_noLatentSelfLoop {G : DirectedMixedGraph V} (hG : G.IsADMG)
    {C V' : Set V} (hCV' : C ⊆ V') {A B : V} {π₀ : G.Walk A B} (hunb : IsWalkUnblocked π₀ C)
    (hno_loop : ¬ HasLatentSelfLoop V' π₀) :
    ∀ (n : ℕ) {x y : V} (hx : x ∈ V') (hy : y ∈ V') (w : G.Walk x y),
      w.length ≤ n → 0 < w.length → w.IsSubwalk π₀ →
      ∃ q : (G.latentProjection V').Walk ⟨x, hx⟩ ⟨y, hy⟩,
        0 < q.length ∧
        q.hasInitHead = w.hasInitHead ∧
        q.hasTermHead = w.hasTermHead ∧
        (∀ d ∈ q.colliders, d.1 ∈ w.colliders) ∧
        (∀ d ∈ q.nonColliders, d.1 ∈ w.nonColliders) ∧
        (w.IsDirected → q.IsDirected) := by
  obtain ⟨_, hunb_col⟩ := isWalkUnblocked_iff.mp hunb
  intro n; induction n with
  | zero => intro _ _ _ _ _ hle hpos _; omega
  | succ n ih =>
    intro x y hx hy w hle hpos hsub
    classical
    by_cases hmem : ∃ m ∈ w.interiorSupport, m ∈ V'
    · obtain ⟨m, hm_int, hmV'⟩ := hmem
      obtain ⟨w₁, w₂, hw₁, hw₂, rfl, _⟩ := Walk.exists_first_interior_split hm_int
      have hsub₁ : w₁.IsSubwalk π₀ := (Walk.isSubwalk_append_left w₁ w₂).trans hsub
      have hsub₂ : w₂.IsSubwalk π₀ := (Walk.isSubwalk_append_right w₁ w₂).trans hsub
      rw [Walk.length_append] at hle
      obtain ⟨q₁, hq₁_pos, hq₁_init, hq₁_term, hq₁_col, hq₁_nc, hq₁_dir⟩ :=
        ih hx hmV' w₁ (by omega) hw₁ hsub₁
      obtain ⟨q₂, hq₂_pos, hq₂_init, hq₂_term, hq₂_col, hq₂_nc, hq₂_dir⟩ :=
        ih hmV' hy w₂ (by omega) hw₂ hsub₂
      refine ⟨q₁.append q₂, by simp; omega, ?_, ?_, ?_, ?_, ?_⟩
      · rw [Walk.hasInitHead_append_of_length_pos q₂ hq₁_pos, hq₁_init,
          Walk.hasInitHead_append_of_length_pos w₂ hw₁]
      · rw [Walk.hasTermHead_append_of_length_pos q₁ hq₂_pos, hq₂_term,
          Walk.hasTermHead_append_of_length_pos w₁ hw₂]
      · intro d hd
        rw [Walk.colliders_append hq₁_pos hq₂_pos, hq₁_term, hq₂_init] at hd
        rw [Walk.colliders_append hw₁ hw₂]
        simp only [List.append_assoc, List.mem_append] at hd ⊢
        rcases hd with hd₁ | hmid | hd₂
        · exact .inl (hq₁_col d hd₁)
        · refine .inr (.inl ?_)
          split_ifs at hmid ⊢
          · simp only [List.mem_singleton] at hmid ⊢
            exact congrArg Subtype.val hmid
          · simp at hmid
        · exact .inr (.inr (hq₂_col d hd₂))
      · intro d hd
        rw [Walk.nonColliders_append hq₁_pos hq₂_pos, hq₁_term, hq₂_init] at hd
        rw [Walk.nonColliders_append hw₁ hw₂]
        simp only [List.append_assoc, List.mem_append] at hd ⊢
        rcases hd with hd₁ | hmid | hd₂
        · exact .inl (hq₁_nc d hd₁)
        · refine .inr (.inl ?_)
          split_ifs at hmid ⊢
          · simp at hmid
          · simp only [List.mem_singleton] at hmid ⊢
            exact congrArg Subtype.val hmid
        · exact .inr (.inr (hq₂_nc d hd₂))
      · intro hdir
        obtain ⟨hd₁, hd₂⟩ := Walk.isDirected_append_iff.mp hdir
        exact Walk.isDirected_append_iff.mpr ⟨hq₁_dir hd₁, hq₂_dir hd₂⟩
    · push Not at hmem
      have hne : x ≠ y := by
        rintro rfl
        obtain ⟨p₁, p₂, hp₀⟩ := Walk.isSubwalk_iff.mp hsub
        exact hno_loop ⟨x, p₁, w, p₂, hx, hpos, hmem, hp₀⟩
      have hw_cf : w.IsColliderFree := by
        rw [Walk.isColliderFree_iff, List.eq_nil_iff_forall_not_mem]
        intro z hz
        have hzC : z ∈ C := hunb_col z (hsub.colliders_subset hz)
        have hz_int : z ∈ w.interiorSupport := Walk.mem_interiorSupport_iff.mpr (.inl hz)
        exact hmem z hz_int (hCV' hzC)
      obtain ⟨s', hs_init, hs_term, hs_dir⟩ :=
        project_latent_arc_to_step hG hx hy hne hpos hw_cf hmem
      refine ⟨.single s', by simp, by simpa using hs_init, by simpa using hs_term,
        by simp, by simp, fun hdir ↦ ?_⟩
      simpa using hs_dir hdir

/-- Every unblocked endpoint-simple walk `π` between `A` and `B` given `C` in an ADMG `G`
marginalizes onto any vertex superset `V'` containing `A`, `B`, and `C` to an unblocked
endpoint-simple walk `π'` in `G.latentProjection V'` preserving endpoint arrowheads,
directedness, and collider-freeness. -/
theorem exists_projected_unblockedSimpleWalk {G : DirectedMixedGraph V} (hG : G.IsADMG) {A B : V}
    {C V' : Set V} (hAV' : A ∈ V') (hBV' : B ∈ V') (hCV' : C ⊆ V') {π : G.Walk A B}
    (hπ : π ∈ unblockedSimpleWalks G A B C) :
    ∃ π' ∈ unblockedSimpleWalks (G.latentProjection V')
        ⟨A, hAV'⟩ ⟨B, hBV'⟩ {x : V' | x.1 ∈ C},
      π'.hasInitHead = π.hasInitHead ∧
      π'.hasTermHead = π.hasTermHead ∧
      (π.IsDirected → π'.IsDirected) ∧
      (π.IsColliderFree → π'.IsColliderFree) := by
  rw [mem_unblockedSimpleWalks_iff, mem_unblockedWalks_iff] at hπ
  obtain ⟨⟨_, hunb⟩, hsimple⟩ := hπ
  obtain ⟨π₀, hs₀, hu₀, hno₀, hi₀, ht₀, hcf₀, hdir₀⟩ :=
    exists_noLatentSelfLoop_of_simple_unblocked hG hCV' hsimple hunb
  obtain ⟨hs₀_pos, hs₀_ne, hs₀_A, hs₀_B⟩ := isSimpleWalk_iff.mp hs₀
  obtain ⟨hu₀_nc, hu₀_col⟩ := isWalkUnblocked_iff.mp hu₀
  obtain ⟨π', hπ'_pos, hπ'_init, hπ'_term, hπ'_col, hπ'_nc, hπ'_dir⟩ :=
    project_subwalk_of_noLatentSelfLoop hG hCV' hu₀ hno₀ π₀.length hAV' hBV' π₀ le_rfl hs₀_pos
      (.refl π₀)
  have hπ'_int : ∀ d ∈ π'.interiorSupport, d.1 ∈ π₀.interiorSupport := by
    intro d hd
    rcases Walk.mem_interiorSupport_iff.mp hd with hdc | hdnc
    · exact Walk.mem_interiorSupport_iff.mpr (.inl (hπ'_col d hdc))
    · exact Walk.mem_interiorSupport_iff.mpr (.inr (hπ'_nc d hdnc))
  have hπ'_unb : IsWalkUnblocked π' {x : V' | x.1 ∈ C} :=
    isWalkUnblocked_iff.mpr
      ⟨fun d hd ↦ hu₀_nc d.1 (hπ'_nc d hd), fun d hd ↦ hu₀_col d.1 (hπ'_col d hd)⟩
  have hπ'_simple : IsSimpleWalk π' :=
    isSimpleWalk_iff.mpr
      ⟨hπ'_pos, fun h ↦ hs₀_ne (congrArg Subtype.val h),
        fun hA' ↦ hs₀_A (hπ'_int ⟨A, hAV'⟩ hA'),
        fun hB' ↦ hs₀_B (hπ'_int ⟨B, hBV'⟩ hB')⟩
  have hπ'_cf : π.IsColliderFree → π'.IsColliderFree := by
    intro hcf
    have hcol_nil : π₀.colliders = [] := Walk.isColliderFree_iff.mp (hcf₀ hcf)
    rw [Walk.isColliderFree_iff, List.eq_nil_iff_forall_not_mem]
    intro d hd
    have hmem := hπ'_col d hd
    rw [hcol_nil] at hmem
    exact List.not_mem_nil hmem
  exact ⟨π', mem_unblockedSimpleWalks_iff.mpr ⟨mem_unblockedWalks_iff.mpr ⟨hπ'_pos, hπ'_unb⟩,
      hπ'_simple⟩,
    hπ'_init.trans hi₀, hπ'_term.trans ht₀, fun hd ↦ hπ'_dir (hdir₀ hd), hπ'_cf⟩

end ForwardMarginalization

section ReverseExpansion
variable {V : Type*}

private noncomputable def liftProjectedStep {G : DirectedMixedGraph V} {V' : Set V} {x y : V'} :
    (G.latentProjection V').Step x y → G.Walk x.1 y.1
  | .fwd h => Classical.choose ((latentProjection_directed_adj G V' x y).mp h)
  | .bwd h => (Classical.choose ((latentProjection_directed_adj G V' y x).mp h)).reverse
  | .bidir h => Classical.choose ((latentProjection_bidirected_adj G V' x y).mp h)

private lemma liftProjectedStep_spec {G : DirectedMixedGraph V} {V' : Set V} {x y : V'}
    (s : (G.latentProjection V').Step x y) :
    0 < (liftProjectedStep s).length ∧
      (liftProjectedStep s).IsColliderFree ∧
      (liftProjectedStep s).hasInitHead = s.hasInitHead ∧
      (liftProjectedStep s).hasTermHead = s.hasTermHead ∧
      (∀ z ∈ (liftProjectedStep s).interiorSupport, z ∉ V') ∧
      (s.IsFwd → (liftProjectedStep s).IsDirected) := by
  cases s with
  | fwd h =>
    obtain ⟨hl, _, hdir, hint⟩ :=
      Classical.choose_spec ((latentProjection_directed_adj G V' x y).mp h)
    exact ⟨hl, hdir.isColliderFree,
      by simpa [liftProjectedStep] using hdir.hasInitHead_eq_false,
      by simpa [liftProjectedStep] using hdir.hasTermHead_of_length_pos hl, hint, fun _ ↦ hdir⟩
  | bwd h =>
    obtain ⟨hl, _, hdir, hint⟩ :=
      Classical.choose_spec ((latentProjection_directed_adj G V' y x).mp h)
    exact ⟨by simpa [liftProjectedStep] using hl,
      Walk.isColliderFree_reverse_iff.mpr hdir.isColliderFree,
      by simp [liftProjectedStep, hdir.hasTermHead_of_length_pos hl],
      by simp [liftProjectedStep, hdir.hasInitHead_eq_false],
      fun z hz ↦ hint z (by simpa [liftProjectedStep] using hz),
      fun hf ↦ (Step.not_isFwd_bwd h hf).elim⟩
  | bidir h =>
    obtain ⟨hl, _, hcf, hi, ht, hint⟩ :=
      Classical.choose_spec ((latentProjection_bidirected_adj G V' x y).mp h)
    exact ⟨hl, hcf, by simpa [liftProjectedStep] using hi,
      by simpa [liftProjectedStep] using ht, hint, fun hf ↦ (Step.not_isFwd_bidir h hf).elim⟩

private noncomputable def liftProjectedWalk {G : DirectedMixedGraph V} {V' : Set V} :
    ∀ {u v : V'}, (G.latentProjection V').Walk u v → G.Walk u.1 v.1
  | _, _, .nil => .nil
  | _, _, .cons s q => (liftProjectedStep s).append (liftProjectedWalk q)

private lemma liftProjectedWalk_cons {G : DirectedMixedGraph V} {V' : Set V} {u m v : V'}
    (s : (G.latentProjection V').Step u m) (q : (G.latentProjection V').Walk m v) :
    liftProjectedWalk (.cons s q) = (liftProjectedStep s).append (liftProjectedWalk q) := by
  rfl

private lemma liftProjectedWalk_pos_marks_directed {G : DirectedMixedGraph V} {V' : Set V}
    {u v : V'} {q : (G.latentProjection V').Walk u v} (hq : 0 < q.length) :
    0 < (liftProjectedWalk q).length ∧
      (liftProjectedWalk q).hasInitHead = q.hasInitHead ∧
      (liftProjectedWalk q).hasTermHead = q.hasTermHead ∧
      (q.IsDirected → (liftProjectedWalk q).IsDirected) := by
  induction q with
  | nil => simp at hq
  | cons s r ih =>
    obtain ⟨hsl, _, hsi, hst, _, hsdir⟩ := liftProjectedStep_spec s
    cases r with
    | nil =>
      simp only [liftProjectedWalk, Walk.append_nil, Walk.hasInitHead_cons,
        Walk.hasTermHead_cons_nil, Walk.isDirected_cons, Walk.isDirected_nil, and_true]
      exact ⟨hsl, hsi, hst, hsdir⟩
    | cons s₂ r' =>
      obtain ⟨htl, hti, htt, htdir⟩ := ih (by simp)
      rw [liftProjectedWalk_cons]
      refine ⟨by simp; omega, ?_, ?_, ?_⟩
      · rw [Walk.hasInitHead_append_of_length_pos _ hsl, hsi, Walk.hasInitHead_cons]
      · rw [Walk.hasTermHead_append_of_length_pos _ htl, htt, Walk.hasTermHead_cons_cons]
      · intro hdir
        obtain ⟨hs_fwd, hr_dir⟩ := Walk.isDirected_cons.mp hdir
        exact Walk.isDirected_append_iff.mpr ⟨hsdir hs_fwd, htdir hr_dir⟩

private lemma liftProjectedWalk_colliders {G : DirectedMixedGraph V} {V' : Set V} {u v : V'}
    (q : (G.latentProjection V').Walk u v) :
    (liftProjectedWalk q).colliders = q.colliders.map Subtype.val := by
  induction q with
  | nil => simp [liftProjectedWalk]
  | @cons _ m _ s₁ r ih =>
    obtain ⟨hsl, hscf, _, hst, _, _⟩ := liftProjectedStep_spec s₁
    cases r with
    | nil =>
      simp [liftProjectedWalk, Walk.isColliderFree_iff.mp hscf]
    | cons s₂ r' =>
      obtain ⟨htl, hti, _, _⟩ := liftProjectedWalk_pos_marks_directed (q := .cons s₂ r') (by simp)
      rw [liftProjectedWalk_cons, Walk.colliders_append hsl htl,
        Walk.isColliderFree_iff.mp hscf, hst, hti, Walk.hasInitHead_cons, ih,
        Walk.colliders_cons_cons]
      cases s₁.hasTermHead && s₂.hasInitHead <;> simp

private lemma liftProjectedWalk_nonColliders {G : DirectedMixedGraph V} {V' : Set V} {u v : V'}
    (q : (G.latentProjection V').Walk u v) :
    ∀ z ∈ (liftProjectedWalk q).nonColliders,
      z ∉ V' ∨ ∃ d ∈ q.nonColliders, d.1 = z := by
  induction q with
  | nil => intro _ hz; simp [liftProjectedWalk] at hz
  | @cons _ m _ s₁ r ih =>
    obtain ⟨hsl, hscf, _, hst, hsint, _⟩ := liftProjectedStep_spec s₁
    cases r with
    | nil =>
      intro z hz
      simp only [liftProjectedWalk, Walk.append_nil, hscf.nonColliders_eq_interiorSupport] at hz
      exact .inl (hsint z hz)
    | cons s₂ r' =>
      obtain ⟨htl, hti, _, _⟩ := liftProjectedWalk_pos_marks_directed (q := .cons s₂ r') (by simp)
      intro z hz
      rw [liftProjectedWalk_cons, Walk.nonColliders_append hsl htl,
        hscf.nonColliders_eq_interiorSupport, hst, hti, Walk.hasInitHead_cons] at hz
      simp only [List.append_assoc, List.mem_append] at hz
      rcases hz with hz₁ | hmid | hz₂
      · exact .inl (hsint z hz₁)
      · refine .inr ⟨m, ?_, ?_⟩
        · rw [Walk.nonColliders_cons_cons]
          cases hcol : s₁.hasTermHead && s₂.hasInitHead
          · simp
          · rw [hcol] at hmid; simp at hmid
        · cases hcol : s₁.hasTermHead && s₂.hasInitHead
          · rw [hcol] at hmid
            simp only [Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hmid
            exact hmid.symm
          · rw [hcol] at hmid; simp at hmid
      · rcases ih z hz₂ with hz_not | ⟨d, hd, rfl⟩
        · exact .inl hz_not
        · refine .inr ⟨d, ?_, rfl⟩
          have heq : Walk.cons s₁ (.cons s₂ r') = (Walk.single s₁).append (.cons s₂ r') := by simp
          rw [heq]
          exact Walk.nonColliders_subset_append_right _ _ hd

/-- Every unblocked endpoint-simple walk `π'` between `⟨A, hAV'⟩` and `⟨B, hBV'⟩` given
`{x : V' | x.1 ∈ C}` in `G.latentProjection V'` lifts (when `C ⊆ V'`) to an unblocked
endpoint-simple walk `π` between `A` and `B` given `C` in `G` with the exact same collider
vertices, endpoint arrowheads, directedness, and collider-freeness. -/
theorem exists_lifted_unblockedSimpleWalk {G : DirectedMixedGraph V} {A B : V} {C V' : Set V}
    (hAV' : A ∈ V') (hBV' : B ∈ V') (hCV' : C ⊆ V')
    {π' : (G.latentProjection V').Walk ⟨A, hAV'⟩ ⟨B, hBV'⟩}
    (hπ' : π' ∈ unblockedSimpleWalks (G.latentProjection V')
      ⟨A, hAV'⟩ ⟨B, hBV'⟩ {x : V' | x.1 ∈ C}) :
    ∃ π ∈ unblockedSimpleWalks G A B C,
      π.colliders = π'.colliders.map Subtype.val ∧
      π.hasInitHead = π'.hasInitHead ∧
      π.hasTermHead = π'.hasTermHead ∧
      (π'.IsDirected → π.IsDirected) ∧
      (π'.IsColliderFree → π.IsColliderFree) := by
  rw [mem_unblockedSimpleWalks_iff, mem_unblockedWalks_iff] at hπ'
  obtain ⟨⟨hpos', hunb'⟩, hsimple'⟩ := hπ'
  obtain ⟨_, hs'_ne, hs'_A, hs'_B⟩ := isSimpleWalk_iff.mp hsimple'
  obtain ⟨hunb'_nc, hunb'_col⟩ := isWalkUnblocked_iff.mp hunb'
  let π : G.Walk A B := liftProjectedWalk π'
  obtain ⟨hpos, hinit, hterm, hdir⟩ := liftProjectedWalk_pos_marks_directed hpos'
  have hcol : π.colliders = π'.colliders.map Subtype.val := liftProjectedWalk_colliders π'
  have hnc := liftProjectedWalk_nonColliders π'
  have hint : ∀ z ∈ π.interiorSupport, z ∉ V' ∨ ∃ d ∈ π'.interiorSupport, d.1 = z := by
    intro z hz
    rcases Walk.mem_interiorSupport_iff.mp hz with hzc | hznc
    · rw [hcol, List.mem_map] at hzc
      obtain ⟨d, hd, rfl⟩ := hzc
      exact .inr ⟨d, Walk.mem_interiorSupport_iff.mpr (.inl hd), rfl⟩
    · rcases hnc z hznc with hz_not | ⟨d, hd, rfl⟩
      · exact .inl hz_not
      · exact .inr ⟨d, Walk.mem_interiorSupport_iff.mpr (.inr hd), rfl⟩
  have hunb : IsWalkUnblocked π C := by
    rw [isWalkUnblocked_iff]
    refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · rcases hnc z hz with hz_not | ⟨d, hd, rfl⟩
      · exact fun hzC ↦ hz_not (hCV' hzC)
      · exact hunb'_nc d hd
    · rw [hcol, List.mem_map] at hz
      obtain ⟨d, hd, rfl⟩ := hz
      exact hunb'_col d hd
  have hsimple : IsSimpleWalk π := by
    rw [isSimpleWalk_iff]
    refine ⟨hpos, fun hAB ↦ hs'_ne (Subtype.ext hAB), fun hA_int ↦ ?_, fun hB_int ↦ ?_⟩
    · rcases hint A hA_int with hA_not | ⟨d, hd, hd_eq⟩
      · exact hA_not hAV'
      · have hdA : d = ⟨A, hAV'⟩ := Subtype.ext hd_eq
        exact hs'_A (hdA ▸ hd)
    · rcases hint B hB_int with hB_not | ⟨d, hd, hd_eq⟩
      · exact hB_not hBV'
      · have hdB : d = ⟨B, hBV'⟩ := Subtype.ext hd_eq
        exact hs'_B (hdB ▸ hd)
  have hcf : π'.IsColliderFree → π.IsColliderFree := by
    rw [Walk.isColliderFree_iff, Walk.isColliderFree_iff, hcol]
    intro h
    simp [h]
  exact ⟨π, mem_unblockedSimpleWalks_iff.mpr ⟨mem_unblockedWalks_iff.mpr ⟨hpos, hunb⟩, hsimple⟩,
    hcol, hinit, hterm, hdir, hcf⟩

end ReverseExpansion

section MarginalWalkEquivalences
variable {V : Type*}

/-- Marginalization onto any vertex subset `V'` containing `A`, `B`, and `C` preserves the
nonemptiness of unblocked endpoint-simple directed walks on an ADMG `G`. -/
theorem lemma3_walk_preserve_directed {G : DirectedMixedGraph V} (hG : G.IsADMG) {A B : V}
    {C V' : Set V} (hAV' : A ∈ V') (hBV' : B ∈ V') (hCV' : C ⊆ V') :
    (unblockedSimpleDirectedWalks G A B C).Nonempty ↔
      (unblockedSimpleDirectedWalks (G.latentProjection V')
        ⟨A, hAV'⟩ ⟨B, hBV'⟩ {x : V' | x.1 ∈ C}).Nonempty := by
  refine ⟨fun ⟨π, hπ⟩ ↦ ?_, fun ⟨π', hπ'⟩ ↦ ?_⟩
  · obtain ⟨⟨hπ_unb, hπ_dir⟩, hπ_s⟩ :=
      by simpa only [mem_unblockedSimpleDirectedWalks_iff, mem_unblockedDirectedWalks_iff] using hπ
    obtain ⟨π', hπ'_mem, _, _, hdir', _⟩ :=
      exists_projected_unblockedSimpleWalk hG hAV' hBV' hCV'
        (mem_unblockedSimpleWalks_iff.mpr ⟨hπ_unb, hπ_s⟩)
    obtain ⟨hπ'_u, hπ'_sim⟩ := mem_unblockedSimpleWalks_iff.mp hπ'_mem
    exact ⟨π', mem_unblockedSimpleDirectedWalks_iff.mpr
      ⟨mem_unblockedDirectedWalks_iff.mpr ⟨hπ'_u, hdir' hπ_dir⟩, hπ'_sim⟩⟩
  · obtain ⟨⟨hπ'_unb, hπ'_dir⟩, hπ'_s⟩ :=
      by simpa only [mem_unblockedSimpleDirectedWalks_iff, mem_unblockedDirectedWalks_iff] using hπ'
    obtain ⟨π, hπ_mem, _, _, _, hdir, _⟩ :=
      exists_lifted_unblockedSimpleWalk hAV' hBV' hCV'
        (mem_unblockedSimpleWalks_iff.mpr ⟨hπ'_unb, hπ'_s⟩)
    obtain ⟨hπ_u, hπ_sim⟩ := mem_unblockedSimpleWalks_iff.mp hπ_mem
    exact ⟨π, mem_unblockedSimpleDirectedWalks_iff.mpr
      ⟨mem_unblockedDirectedWalks_iff.mpr ⟨hπ_u, hdir hπ'_dir⟩, hπ_sim⟩⟩

/-- Marginalization onto any vertex subset `V'` containing `A`, `B`, and `C` preserves the
nonemptiness of unblocked endpoint-simple collider-free confounding walks on an ADMG `G`. -/
theorem lemma3_walk_preserve_confArc {G : DirectedMixedGraph V} (hG : G.IsADMG) {A B : V}
    {C V' : Set V} (hAV' : A ∈ V') (hBV' : B ∈ V') (hCV' : C ⊆ V') :
    (unblockedSimpleConfArcWalks G A B C).Nonempty ↔
      (unblockedSimpleConfArcWalks (G.latentProjection V')
        ⟨A, hAV'⟩ ⟨B, hBV'⟩ {x : V' | x.1 ∈ C}).Nonempty := by
  refine ⟨fun ⟨π, hπ⟩ ↦ ?_, fun ⟨π', hπ'⟩ ↦ ?_⟩
  · obtain ⟨⟨⟨hπ_unb, hi, ht⟩, hcf⟩, hπ_s⟩ := by
      simpa only [mem_unblockedSimpleConfArcWalks_iff, mem_unblockedConfArcWalks_iff,
        mem_unblockedConfWalks_iff] using hπ
    obtain ⟨π', hπ'_mem, hi', ht', _, hcf'⟩ :=
      exists_projected_unblockedSimpleWalk hG hAV' hBV' hCV'
        (mem_unblockedSimpleWalks_iff.mpr ⟨hπ_unb, hπ_s⟩)
    obtain ⟨hπ'_u, hπ'_sim⟩ := mem_unblockedSimpleWalks_iff.mp hπ'_mem
    exact ⟨π', mem_unblockedSimpleConfArcWalks_iff.mpr
      ⟨mem_unblockedConfArcWalks_iff.mpr
        ⟨mem_unblockedConfWalks_iff.mpr ⟨hπ'_u, hi'.trans hi, ht'.trans ht⟩, hcf' hcf⟩,
      hπ'_sim⟩⟩
  · obtain ⟨⟨⟨hπ'_unb, hi', ht'⟩, hcf'⟩, hπ'_s⟩ := by
      simpa only [mem_unblockedSimpleConfArcWalks_iff, mem_unblockedConfArcWalks_iff,
        mem_unblockedConfWalks_iff] using hπ'
    obtain ⟨π, hπ_mem, _, hi, ht, _, hcf⟩ :=
      exists_lifted_unblockedSimpleWalk hAV' hBV' hCV'
        (mem_unblockedSimpleWalks_iff.mpr ⟨hπ'_unb, hπ'_s⟩)
    obtain ⟨hπ_u, hπ_sim⟩ := mem_unblockedSimpleWalks_iff.mp hπ_mem
    exact ⟨π, mem_unblockedSimpleConfArcWalks_iff.mpr
      ⟨mem_unblockedConfArcWalks_iff.mpr
        ⟨mem_unblockedConfWalks_iff.mpr ⟨hπ_u, hi.trans hi', ht.trans ht'⟩, hcf hcf'⟩,
      hπ_sim⟩⟩

/-- Marginalization onto any vertex subset `V'` containing `A`, `B`, and `C` preserves the
nonemptiness of unblocked endpoint-simple confounding walks on an ADMG `G`. -/
theorem lemma3_walk_preserve_confPath {G : DirectedMixedGraph V} (hG : G.IsADMG) {A B : V}
    {C V' : Set V} (hAV' : A ∈ V') (hBV' : B ∈ V') (hCV' : C ⊆ V') :
    (unblockedSimpleConfWalks G A B C).Nonempty ↔
      (unblockedSimpleConfWalks (G.latentProjection V')
        ⟨A, hAV'⟩ ⟨B, hBV'⟩ {x : V' | x.1 ∈ C}).Nonempty := by
  refine ⟨fun ⟨π, hπ⟩ ↦ ?_, fun ⟨π', hπ'⟩ ↦ ?_⟩
  · obtain ⟨⟨hπ_unb, hi, ht⟩, hπ_s⟩ := by
      simpa only [mem_unblockedSimpleConfWalks_iff, mem_unblockedConfWalks_iff] using hπ
    obtain ⟨π', hπ'_mem, hi', ht', _, _⟩ :=
      exists_projected_unblockedSimpleWalk hG hAV' hBV' hCV'
        (mem_unblockedSimpleWalks_iff.mpr ⟨hπ_unb, hπ_s⟩)
    obtain ⟨hπ'_u, hπ'_sim⟩ := mem_unblockedSimpleWalks_iff.mp hπ'_mem
    exact ⟨π', mem_unblockedSimpleConfWalks_iff.mpr
      ⟨mem_unblockedConfWalks_iff.mpr ⟨hπ'_u, hi'.trans hi, ht'.trans ht⟩, hπ'_sim⟩⟩
  · obtain ⟨⟨hπ'_unb, hi', ht'⟩, hπ'_s⟩ := by
      simpa only [mem_unblockedSimpleConfWalks_iff, mem_unblockedConfWalks_iff] using hπ'
    obtain ⟨π, hπ_mem, _, hi, ht, _, _⟩ :=
      exists_lifted_unblockedSimpleWalk hAV' hBV' hCV'
        (mem_unblockedSimpleWalks_iff.mpr ⟨hπ'_unb, hπ'_s⟩)
    obtain ⟨hπ_u, hπ_sim⟩ := mem_unblockedSimpleWalks_iff.mp hπ_mem
    exact ⟨π, mem_unblockedSimpleConfWalks_iff.mpr
      ⟨mem_unblockedConfWalks_iff.mpr ⟨hπ_u, hi.trans hi', ht.trans ht'⟩, hπ_sim⟩⟩

/-- Marginalization onto any vertex subset `V'` containing `A`, `B`, and `C` preserves the
nonemptiness of unblocked endpoint-simple mixed walks on an ADMG `G`. -/
theorem lemma3_walk_preserve_mConn {G : DirectedMixedGraph V} (hG : G.IsADMG) {A B : V}
    {C V' : Set V} (hAV' : A ∈ V') (hBV' : B ∈ V') (hCV' : C ⊆ V') :
    (unblockedSimpleWalks G A B C).Nonempty ↔
      (unblockedSimpleWalks (G.latentProjection V')
        ⟨A, hAV'⟩ ⟨B, hBV'⟩ {x : V' | x.1 ∈ C}).Nonempty := by
  refine ⟨fun ⟨π, hπ⟩ ↦ ?_, fun ⟨π', hπ'⟩ ↦ ?_⟩
  · obtain ⟨π', hπ', _, _, _, _⟩ := exists_projected_unblockedSimpleWalk hG hAV' hBV' hCV' hπ
    exact ⟨π', hπ'⟩
  · obtain ⟨π, hπ, _, _, _, _, _⟩ := exists_lifted_unblockedSimpleWalk hAV' hBV' hCV' hπ'
    exact ⟨π, hπ⟩

end MarginalWalkEquivalences

end Papers.arxiv_2309_06053

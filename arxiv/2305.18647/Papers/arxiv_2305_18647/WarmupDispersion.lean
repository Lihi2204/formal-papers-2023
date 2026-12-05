module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Greg Bodwin, "An Alternate Proof of
   Near-Optimal Light Spanners", arXiv:2305.18647, https://arxiv.org/abs/2305.18647v1, DOI:
   https://doi.org/10.46298/theoretics.25.2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_18647.MaxEdgeWeight

/-!
# Edge-Safe Paths, Monotone Safe `k`-Paths, and the Monotone Dispersion Lemma

Formalizes Sections 4.1–4.2 of Greg Bodwin (`arXiv:2305.18647`): edge-safe and extra-safe paths
(`IsEdgeSafePath`, `IsEdgeExtraSafePath`, `edgeSafeWalk`), Claim `clm:esmatching`
(`eq_of_isEdgeSafePath_end`, `ne_chord_of_isEdgeSafePath_end_ne`) and path simplicity
(`IsEdgeSafePath.isPath`), safe and extra-safe `k`-paths (`IsSafeKPath`, `IsExtraSafeKPath`),
tie-breaking chord orders (`IsChordOrder`, `exists_isChordOrder`), monotone safe and extra-safe
`k`-paths (`IsMonotoneSafeKPathBy`, `IsMonotoneExtraSafeKPathBy`,
`IsMonotoneSafeKPathStrictWeight`, `IsMonotoneExtraSafeKPathStrictWeight`), and the Monotone
Dispersion Lemma `lem:warmupdisp` (`eq_of_isMonotoneSafeKPathBy`,
`eq_of_isMonotoneSafeKPathStrictWeight`). Counting infrastructure and dispersion count bounds
appear in `WarmupCounting.lean`. All results use standard Lean axioms.

## Source correspondence
`final-theoretics.tex`, Sections 4.1–4.2 (`\label{sec:warmup}`, lines 621–757).

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2305_18647

open SimpleGraph
open scoped BigOperators

/-! ### Part 1: Edge-Safe and Extra-Safe Paths -/

section EdgeSafe
variable {V : Type*} {H : SimpleGraph V} {u₀ : V} {c : H.Walk u₀ u₀} {w : V → V → ℝ} {ε : ℝ}
  {e : Sym2 V} {x y : V}

/-- A walk `q : H.Walk x y` is **edge-safe** for chord `e ∈ (H \ cycleSubgraph c).edgeSet` if `q`
takes `s` forward `c`-darts, an orientation of `e`, and `s` backward `c`-darts
(`s ≤ ε * w(e)`). -/
def IsEdgeSafePath (c : H.Walk u₀ u₀) (w : V → V → ℝ) (ε : ℝ) (e : Sym2 V)
    {x y : V} (q : H.Walk x y) : Prop :=
  e ∈ (H \ cycleSubgraph c).edgeSet ∧
    ∃ (u v : V) (hadj : H.Adj u v) (s : ℕ) (pf : H.Walk x u) (pb : H.Walk v y),
      s(u, v) = e ∧ (s : ℝ) ≤ ε * sym2EdgeWeight w e ∧ pf.length = s ∧
      (∀ d ∈ pf.darts, IsForwardDart c d) ∧ pb.length = s ∧
      (∀ d ∈ pb.darts, IsBackwardDart c d) ∧ q = pf.append (Walk.cons hadj pb)
theorem isEdgeSafePath_def (c : H.Walk u₀ u₀) (w : V → V → ℝ) (ε : ℝ) (e : Sym2 V)
    (q : H.Walk x y) : IsEdgeSafePath c w ε e q = (e ∈ (H \ cycleSubgraph c).edgeSet ∧
      ∃ (u v : V) (hadj : H.Adj u v) (s : ℕ) (pf : H.Walk x u) (pb : H.Walk v y),
        s(u, v) = e ∧ (s : ℝ) ≤ ε * sym2EdgeWeight w e ∧ pf.length = s ∧
        (∀ d ∈ pf.darts, IsForwardDart c d) ∧ pb.length = s ∧
        (∀ d ∈ pb.darts, IsBackwardDart c d) ∧ q = pf.append (Walk.cons hadj pb)) := by rfl
@[simp, grind =] theorem isEdgeSafePath_iff {q : H.Walk x y} :
    IsEdgeSafePath c w ε e q ↔ e ∈ (H \ cycleSubgraph c).edgeSet ∧
      ∃ (u v : V) (hadj : H.Adj u v) (s : ℕ) (pf : H.Walk x u) (pb : H.Walk v y),
        s(u, v) = e ∧ (s : ℝ) ≤ ε * sym2EdgeWeight w e ∧ pf.length = s ∧
        (∀ d ∈ pf.darts, IsForwardDart c d) ∧ pb.length = s ∧
        (∀ d ∈ pb.darts, IsBackwardDart c d) ∧ q = pf.append (Walk.cons hadj pb) := by
  exact Iff.rfl

/-- A walk `q : H.Walk x y` is **extra-safe** for chord `e` if `(s : ℝ) ≤ ε * w(e) / 2`. -/
def IsEdgeExtraSafePath (c : H.Walk u₀ u₀) (w : V → V → ℝ) (ε : ℝ) (e : Sym2 V)
    {x y : V} (q : H.Walk x y) : Prop := IsEdgeSafePath c w (ε / 2) e q
theorem isEdgeExtraSafePath_def (c : H.Walk u₀ u₀) (w : V → V → ℝ) (ε : ℝ) (e : Sym2 V)
    (q : H.Walk x y) : IsEdgeExtraSafePath c w ε e q = IsEdgeSafePath c w (ε / 2) e q := by rfl
@[simp, grind =] theorem isEdgeExtraSafePath_iff {q : H.Walk x y} :
    IsEdgeExtraSafePath c w ε e q ↔ e ∈ (H \ cycleSubgraph c).edgeSet ∧
      ∃ (u v : V) (hadj : H.Adj u v) (s : ℕ) (pf : H.Walk x u) (pb : H.Walk v y),
        s(u, v) = e ∧ (s : ℝ) ≤ ε * sym2EdgeWeight w e / 2 ∧ pf.length = s ∧
        (∀ d ∈ pf.darts, IsForwardDart c d) ∧ pb.length = s ∧
        (∀ d ∈ pb.darts, IsBackwardDart c d) ∧ q = pf.append (Walk.cons hadj pb) := by
  rw [isEdgeExtraSafePath_def, isEdgeSafePath_iff, div_mul_eq_mul_div]
theorem IsEdgeExtraSafePath.isEdgeSafePath {q : H.Walk x y}
    (hq : IsEdgeExtraSafePath c w ε e q) : IsEdgeSafePath c w ε e q := by
  rcases isEdgeExtraSafePath_iff.mp hq with
    ⟨he, u, v, hadj, s, pf, pb, huv, hs, lf, df, lb, db, h⟩
  have : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  exact ⟨he, u, v, hadj, s, pf, pb, huv, by linarith, lf, df, lb, db, h⟩
theorem isEdgeSafePath_copy {x' y' : V} (q : H.Walk x y) (hx : x = x') (hy : y = y') :
    IsEdgeSafePath c w ε e (q.copy hx hy) ↔ IsEdgeSafePath c w ε e q := by subst hx hy; rfl
theorem isEdgeExtraSafePath_copy {x' y' : V} (q : H.Walk x y) (hx : x = x')
    (hy : y = y') :
    IsEdgeExtraSafePath c w ε e (q.copy hx hy) ↔ IsEdgeExtraSafePath c w ε e q := by
  subst hx hy; rfl
theorem IsEdgeSafePath.reverse {q : H.Walk x y}
    (hq : IsEdgeSafePath c w ε e q) : IsEdgeSafePath c w ε e q.reverse := by
  obtain ⟨he, u, v, hadj, s, pf, pb, huv, hs, hlf, hdf, hlb, hdb, rfl⟩ := hq
  refine ⟨he, v, u, hadj.symm, s, pb.reverse, pf.reverse, Sym2.eq_swap.trans huv, hs,
    by simp [hlb], fun d hd ↦ ?_, by simp [hlf], fun d hd ↦ ?_, ?_⟩
  · obtain ⟨d', hd', rfl⟩ := List.mem_map.mp (List.mem_reverse.mp (Walk.darts_reverse _ ▸ hd))
    exact isBackwardDart_symm_iff.mp (hdb d' hd')
  · obtain ⟨d', hd', rfl⟩ := List.mem_map.mp (List.mem_reverse.mp (Walk.darts_reverse _ ▸ hd))
    exact isForwardDart_symm_iff.mp (hdf d' hd')
  · rw [Walk.reverse_append, Walk.reverse_cons, ← Walk.append_assoc]; rfl
theorem IsEdgeExtraSafePath.reverse {q : H.Walk x y}
    (hq : IsEdgeExtraSafePath c w ε e q) : IsEdgeExtraSafePath c w ε e q.reverse :=
  IsEdgeSafePath.reverse hq
theorem IsEdgeSafePath.mem_sdiff {q : H.Walk x y} (hq : IsEdgeSafePath c w ε e q) :
    e ∈ (H \ cycleSubgraph c).edgeSet := hq.1
theorem IsEdgeSafePath.mem_edgeSet {q : H.Walk x y} (hq : IsEdgeSafePath c w ε e q) :
    e ∈ H.edgeSet := ((mem_edgeSet_sdiff_cycleSubgraph_iff c).mp hq.1).1
theorem IsEdgeSafePath.not_mem_cycleEdges {q : H.Walk x y} (hq : IsEdgeSafePath c w ε e q) :
    e ∉ c.edges := ((mem_edgeSet_sdiff_cycleSubgraph_iff c).mp hq.1).2
theorem IsEdgeSafePath.mem_edges {q : H.Walk x y} (hq : IsEdgeSafePath c w ε e q) :
    e ∈ q.edges := by obtain ⟨_, _, _, _, _, _, _, rfl, _, _, _, _, _, rfl⟩ := hq; simp
theorem IsEdgeSafePath.edges_subset {q : H.Walk x y} (hq : IsEdgeSafePath c w ε e q) {f : Sym2 V}
    (hf : f ∈ q.edges) : f = e ∨ f ∈ c.edges := by
  obtain ⟨_, _, _, _, _, pf, pb, rfl, _, _, hdf, _, hdb, rfl⟩ := hq
  rcases List.mem_append.mp (Walk.edges_append _ _ ▸ hf) with hpf | hpb
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hpf
    exact Or.inr (mem_edges_of_isForwardDart (hdf d hd))
  · exact (List.mem_cons.mp hpb).imp id fun hpb' ↦ by
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hpb'
      exact mem_edges_of_isBackwardDart (hdb d hd)
theorem IsEdgeSafePath.count_edges_of_notMem [DecidableEq V] {q : H.Walk x y}
    (hq : IsEdgeSafePath c w ε e q) {f : Sym2 V} (hf : f ∉ c.edges) :
    q.edges.count f = if f = e then 1 else 0 := by
  obtain ⟨_, u, v, _, _, pf, pb, rfl, _, _, hdf, _, hdb, rfl⟩ := hq
  have hcf : pf.edges.count f = 0 := List.count_eq_zero.mpr fun hm ↦ by
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hm; exact hf (mem_edges_of_isForwardDart (hdf d hd))
  have hcb : pb.edges.count f = 0 := List.count_eq_zero.mpr fun hm ↦ by
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hm; exact hf (mem_edges_of_isBackwardDart (hdb d hd))
  rw [Walk.edges_append, Walk.edges_cons, List.count_append, hcf, zero_add]
  by_cases heq : f = s(u, v)
  · subst heq; rw [List.count_cons_self, hcb]; simp
  · rw [List.count_cons_of_ne (Ne.symm heq), hcb]; simp [heq]
theorem IsEdgeSafePath.length_le {q : H.Walk x y} (hq : IsEdgeSafePath c w ε e q) :
    q.length ≤ 2 * Nat.floor (|ε| * |sym2EdgeWeight w e|) + 1 := by
  obtain ⟨_, _, _, _, s, _, _, _, hs, hlf, _, hlb, _, rfl⟩ := hq
  have := Nat.le_floor (hs.trans ((le_abs_self _).trans_eq (abs_mul ε _)))
  rw [Walk.length_append, Walk.length_cons, hlf, hlb]; omega
theorem IsEdgeSafePath.weight_le [DecidableEq V] (hc : IsUnitWeightSpanningCycle w c)
    {q : H.Walk x y} (hq : IsEdgeSafePath c w ε e q) :
    q.weight w ≤ (1 + 2 * ε) * sym2EdgeWeight w e := by
  obtain ⟨_, u, v, _, s, pf, pb, huv, hs, hlf, hdf, hlb, hdb, rfl⟩ := hq
  have hpf : ∀ f ∈ pf.edges, f ∈ c.edges := fun _ hf ↦ by
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hf; exact mem_edges_of_isForwardDart (hdf d hd)
  have hpb : ∀ f ∈ pb.edges, f ∈ c.edges := fun _ hf ↦ by
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hf; exact mem_edges_of_isBackwardDart (hdb d hd)
  have hw_uv : w u v = sym2EdgeWeight w e := by rw [← huv, hc.isPosEdgeWeight.sym2EdgeWeight_mk]
  rw [Walk.weight_append, Walk.weight_cons, hc.weight_eq_length_of_edges_subset hpf,
    hc.weight_eq_length_of_edges_subset hpb, hlf, hlb, hw_uv]; linarith

/-- Canonical edge-safe walk along `hc : c.IsHamiltonianCycle` taking `s` forward steps to `u`,
traversing `hadj : H.Adj u v`, and taking `s` backward steps from `v`. -/
def edgeSafeWalk [Fintype V] [DecidableEq V] (hc : c.IsHamiltonianCycle)
    {u v : V} (hadj : H.Adj u v) (s : ℕ) :
    H.Walk (((cycFwdEquiv hc).symm^[s]) u) (((cycFwdEquiv hc).symm^[s]) v) :=
  ((cycFwdWalk hc (((cycFwdEquiv hc).symm^[s]) u) s).copy rfl
    (cycFwd_iterate_cycBwd_iterate hc s u)).append (Walk.cons hadj (cycBwdWalk hc v s))
theorem edgeSafeWalk_def [Fintype V] [DecidableEq V] (hc : c.IsHamiltonianCycle)
    {u v : V} (hadj : H.Adj u v) (s : ℕ) : edgeSafeWalk hc hadj s =
      ((cycFwdWalk hc (((cycFwdEquiv hc).symm^[s]) u) s).copy rfl
        (cycFwd_iterate_cycBwd_iterate hc s u)).append (Walk.cons hadj (cycBwdWalk hc v s)) := by
  rfl
@[simp, grind =] theorem length_edgeSafeWalk [Fintype V] [DecidableEq V]
    (hc : c.IsHamiltonianCycle) {u v : V} (hadj : H.Adj u v) (s : ℕ) :
    (edgeSafeWalk hc hadj s).length = 2 * s + 1 := by
  rw [edgeSafeWalk_def, Walk.length_append, Walk.length_cons, Walk.length_copy,
    length_cycFwdWalk, length_cycBwdWalk]; omega
@[simp] theorem reverse_edgeSafeWalk [Fintype V] [DecidableEq V] (hc : c.IsHamiltonianCycle)
    {u v : V} (hadj : H.Adj u v) (s : ℕ) :
    (edgeSafeWalk hc hadj s).reverse = edgeSafeWalk hc hadj.symm s := by
  have hrev : ∀ (z : V) (hu : ((cycFwdEquiv hc)^[s]) z = u),
      ((cycFwdWalk hc z s).copy rfl hu).reverse =
        (cycBwdWalk hc u s).copy rfl (by rw [← hu, cycBwd_iterate_cycFwd_iterate]) := by
    intro z hu; subst hu; exact reverse_cycFwdWalk hc z s
  rw [edgeSafeWalk_def, Walk.reverse_append, Walk.reverse_cons, ← Walk.append_assoc,
    reverse_cycBwdWalk, hrev]; rfl
theorem isEdgeSafePath_edgeSafeWalk [Fintype V] [DecidableEq V] (hc : c.IsHamiltonianCycle)
    {u v : V} (hadj : H.Adj u v) (hnot : s(u, v) ∉ c.edges) {s : ℕ}
    (hs : (s : ℝ) ≤ ε * sym2EdgeWeight w s(u, v)) :
    IsEdgeSafePath c w ε s(u, v) (edgeSafeWalk hc hadj s) :=
  ⟨(mem_edgeSet_sdiff_cycleSubgraph_iff c).mpr ⟨H.mem_edgeSet.mpr hadj, hnot⟩, u, v, hadj, s,
    _, _, rfl, hs, by simp, fun _ hd ↦ isForwardDart_of_mem_darts_cycFwdWalk hc _ s
      (by simpa using hd), by simp, fun _ hd ↦ isBackwardDart_of_mem_darts_cycBwdWalk hc v s hd,
    rfl⟩
theorem isEdgeExtraSafePath_edgeSafeWalk [Fintype V] [DecidableEq V] (hc : c.IsHamiltonianCycle)
    {u v : V} (hadj : H.Adj u v) (hnot : s(u, v) ∉ c.edges) {s : ℕ}
    (hs : (s : ℝ) ≤ ε * sym2EdgeWeight w s(u, v) / 2) :
    IsEdgeExtraSafePath c w ε s(u, v) (edgeSafeWalk hc hadj s) :=
  isEdgeSafePath_edgeSafeWalk hc hadj hnot (by rwa [div_mul_eq_mul_div])
theorem isEdgeSafePath_iff_exists_edgeSafeWalk [Fintype V] [DecidableEq V]
    (hc : c.IsHamiltonianCycle) {q : H.Walk x y} :
    IsEdgeSafePath c w ε e q ↔ ∃ (u v : V) (hadj : H.Adj u v) (s : ℕ)
      (hx : ((cycFwdEquiv hc).symm^[s]) u = x) (hy : ((cycFwdEquiv hc).symm^[s]) v = y),
      s(u, v) = e ∧ s(u, v) ∉ c.edges ∧ (s : ℝ) ≤ ε * sym2EdgeWeight w e ∧
      q = (edgeSafeWalk hc hadj s).copy hx hy := by
  refine ⟨fun hq ↦ ?_, fun ⟨u, v, hadj, s, hx, hy, huv, hnot, hs, hq_eq⟩ ↦ ?_⟩
  · have hnot := hq.not_mem_cycleEdges
    obtain ⟨_, u, v, hadj, s, pf, pb, huv, hs, hlf, hdf, hlb, hdb, rfl⟩ := hq
    have hu : u = ((cycFwdEquiv hc)^[s]) x :=
      hlf ▸ end_eq_cycFwdEquiv_iterate_of_forall_isForwardDart hc hdf
    have hx : ((cycFwdEquiv hc).symm^[s]) u = x := by rw [hu, cycBwd_iterate_cycFwd_iterate]
    have hy : ((cycFwdEquiv hc).symm^[s]) v = y :=
      (hlb ▸ end_eq_cycBwdEquiv_iterate_of_forall_isBackwardDart hc hdb).symm
    refine ⟨u, v, hadj, s, hx, hy, huv, huv ▸ hnot, hs, ?_⟩
    have hpf := eq_cycFwdWalk_copy_of_forall_isForwardDart hc hdf hlf hu.symm
    have hpb := eq_cycBwdWalk_copy_of_forall_isBackwardDart hc hdb hlb hy
    subst hx hy; rw [hpf, hpb, edgeSafeWalk_def]; simp
  · subst huv hq_eq
    exact (isEdgeSafePath_copy _ hx hy).mpr (isEdgeSafePath_edgeSafeWalk hc hadj hnot hs)
theorem isEdgeExtraSafePath_iff_exists_edgeSafeWalk [Fintype V] [DecidableEq V]
    (hc : c.IsHamiltonianCycle) {q : H.Walk x y} :
    IsEdgeExtraSafePath c w ε e q ↔ ∃ (u v : V) (hadj : H.Adj u v) (s : ℕ)
      (hx : ((cycFwdEquiv hc).symm^[s]) u = x) (hy : ((cycFwdEquiv hc).symm^[s]) v = y),
      s(u, v) = e ∧ s(u, v) ∉ c.edges ∧ (s : ℝ) ≤ ε * sym2EdgeWeight w e / 2 ∧
      q = (edgeSafeWalk hc hadj s).copy hx hy := by
  rw [isEdgeExtraSafePath_def, isEdgeSafePath_iff_exists_edgeSafeWalk hc]
  simp only [div_mul_eq_mul_div]
end EdgeSafe

/-! ### Part 2: Chord-Step Separation, Path Simplicity, and Claim `clm:esmatching` -/

section EndpointMatching
variable {V : Type*} [DecidableEq V] {H : SimpleGraph V} {w : V → V → ℝ}
  {u₀ : V} {c : H.Walk u₀ u₀}

theorem IsUnitWeightSpanningCycle.eight_mul_eps_mul_weight_lt_card [Fintype V]
    (hc : IsUnitWeightSpanningCycle w c) {ε : ℝ} (hε : 0 ≤ ε) {k : ℕ} (hk : 1 ≤ k)
    (hg : (((1 + 2 * ε) * (2 * (k : ℝ)) : ℝ) : EReal) < H.weightedGirth w)
    {u v : V} (hadj : H.Adj u v) (hnot : s(u, v) ∉ c.edges) :
    8 * ε * w u v < (Fintype.card V : ℝ) := by
  have hmax := hc.two_mul_sub_one_mul_weight_lt_card hg hadj hnot
  have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
  have hw_pos := hc.isPosEdgeWeight.pos hadj
  have h_nn := mul_nonneg hε (sub_nonneg.mpr hk1); nlinarith
theorem IsUnitWeightSpanningCycle.step_lt_card_of_le_four_mul_weight [Fintype V]
    (hc : IsUnitWeightSpanningCycle w c) {ε : ℝ} (hε : 0 ≤ ε) {k : ℕ} (hk : 1 ≤ k)
    (hg : (((1 + 2 * ε) * (2 * (k : ℝ)) : ℝ) : EReal) < H.weightedGirth w)
    {u v : V} (hadj : H.Adj u v) (hnot : s(u, v) ∉ c.edges) {s : ℕ}
    (hs : (s : ℝ) ≤ 4 * ε * w u v) : s < Fintype.card V := by
  have h8 := hc.eight_mul_eps_mul_weight_lt_card hε hk hg hadj hnot
  have hw_pos := hc.isPosEdgeWeight.pos hadj
  exact_mod_cast (by linarith : (s : ℝ) < Fintype.card V)
theorem IsUnitWeightSpanningCycle.cycBwd_iterate_ne_of_chord [Fintype V]
    (hc : IsUnitWeightSpanningCycle w c) {ε : ℝ} (hε : 0 ≤ ε) {k : ℕ} (hk : 1 ≤ k)
    (hg : (((1 + 2 * ε) * (2 * (k : ℝ)) : ℝ) : EReal) < H.weightedGirth w)
    {u v : V} (hadj : H.Adj u v) (hnot : s(u, v) ∉ c.edges) {s s' : ℕ}
    (hs : (s : ℝ) ≤ 4 * ε * w u v) (hs' : (s' : ℝ) ≤ 4 * ε * w u v) :
    (hc.cycFwdEquiv.symm^[s]) u ≠ (hc.cycFwdEquiv.symm^[s']) v := by
  intro heq
  have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
  have hw_pos := hc.isPosEdgeWeight.pos hadj
  have h_nn := mul_nonneg hε (sub_nonneg.mpr hk1)
  by_cases hle : s ≤ s'
  · have hfwd : (hc.cycFwdEquiv^[s' - s]) u = v := by
      have h1 := congrArg (hc.cycFwdEquiv^[s']) heq; rw [cycFwd_iterate_cycBwd_iterate] at h1
      conv_lhs at h1 => rw [show s' = (s' - s) + s by omega, Function.iterate_add_apply]
      rwa [cycFwd_iterate_cycBwd_iterate] at h1
    have hlt_n := Nat.lt_of_le_of_lt (Nat.sub_le s' s)
      (hc.step_lt_card_of_le_four_mul_weight hε hk hg hadj hnot hs')
    have hgirth := hc.sub_one_mul_weight_lt_of_cycFwd_iterate hg hadj hnot hlt_n hfwd
    have hsub_le := (Nat.cast_le.mpr (Nat.sub_le s' s)).trans hs'; nlinarith
  · have hfwd : (hc.cycFwdEquiv.symm^[s - s']) u = v := by
      have h1 := congrArg (hc.cycFwdEquiv^[s']) heq; rw [cycFwd_iterate_cycBwd_iterate] at h1
      conv_lhs at h1 => rw [show s = s' + (s - s') by omega, Function.iterate_add_apply]
      rwa [cycFwd_iterate_cycBwd_iterate] at h1
    have hlt_n := Nat.lt_of_le_of_lt (Nat.sub_le s s')
      (hc.step_lt_card_of_le_four_mul_weight hε hk hg hadj hnot hs)
    have hgirth := hc.sub_one_mul_weight_lt_of_cycBwd_iterate hg hadj hnot hlt_n hfwd
    have hsub_le := (Nat.cast_le.mpr (Nat.sub_le s s')).trans hs; nlinarith

/-- Under the Section 4 weighted girth hypothesis, every edge-safe walk is a simple path. -/
theorem IsEdgeSafePath.isPath (hc : IsUnitWeightSpanningCycle w c) {ε : ℝ} (hε : 0 < ε)
    {k : ℕ} (hk : 1 ≤ k)
    (hg : (((1 + 2 * ε) * (2 * (k : ℝ)) : ℝ) : EReal) < H.weightedGirth w)
    {e : Sym2 V} {x y : V} {q : H.Walk x y} (hq : IsEdgeSafePath c w ε e q) : q.IsPath := by
  let _ : Fintype V := hc.isHamiltonianCycle.isHamiltonian_tail.fintype
  obtain ⟨u, v, hadj, s, hx, hy, rfl, hnot, hs, rfl⟩ :=
    (isEdgeSafePath_iff_exists_edgeSafeWalk hc.isHamiltonianCycle).mp hq
  rw [Walk.isPath_copy]; rw [hc.isPosEdgeWeight.sym2EdgeWeight_mk] at hs
  have hw_nn := mul_nonneg hε.le (hc.isPosEdgeWeight.nonneg hadj)
  have hs4 : (s : ℝ) ≤ 4 * ε * w u v := by linarith
  have hs_lt := hc.step_lt_card_of_le_four_mul_weight hε.le hk hg hadj hnot hs4
  have hpf_nd : ((cycFwdWalk hc.isHamiltonianCycle
      (((cycFwdEquiv hc.isHamiltonianCycle).symm^[s]) u) s).copy rfl
      (cycFwd_iterate_cycBwd_iterate hc.isHamiltonianCycle s u)).support.Nodup :=
    ((Walk.isPath_copy ..).mpr (isPath_cycFwdWalk hc.isHamiltonianCycle _ hs_lt)).support_nodup
  rw [Walk.isPath_def, edgeSafeWalk_def, Walk.support_append, Walk.support_cons, List.tail_cons]
  refine List.nodup_append.mpr ⟨hpf_nd,
    (isPath_cycBwdWalk hc.isHamiltonianCycle v hs_lt).support_nodup, fun z₁ hz₁ z₂ hz₂ heq ↦ ?_⟩
  subst heq; rw [Walk.support_copy] at hz₁
  obtain ⟨i, hzi, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hz₁
  obtain ⟨j, hzj, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hz₂
  rw [length_cycFwdWalk] at hi; rw [length_cycBwdWalk] at hj
  have hget := hzi.trans hzj.symm
  rw [getVert_cycFwdWalk hc.isHamiltonianCycle _ hi,
    getVert_cycBwdWalk hc.isHamiltonianCycle v hj] at hget
  have hi_eq : ((cycFwdEquiv hc.isHamiltonianCycle)^[i])
      (((cycFwdEquiv hc.isHamiltonianCycle).symm^[s]) u) =
      ((cycFwdEquiv hc.isHamiltonianCycle).symm^[s - i]) u := by
    conv_lhs => rw [show s = (s - i) + i by omega, Nat.add_comm, Function.iterate_add_apply]
    rw [cycFwd_iterate_cycBwd_iterate]
  rw [hi_eq] at hget
  exact hc.cycBwd_iterate_ne_of_chord hε.le hk hg hadj hnot
    ((Nat.cast_le.mpr (Nat.sub_le s i)).trans hs4) ((Nat.cast_le.mpr hj).trans hs4) hget

/-- **Claim `clm:esmatching` (contrapositive)**: edge-safe paths for the same chord `e = e'`
sharing trailing endpoint `y` are equal. -/
theorem eq_of_isEdgeSafePath_end (hc : IsUnitWeightSpanningCycle w c) {ε : ℝ} (hε : 0 < ε)
    {k : ℕ} (hk : 1 ≤ k)
    (hg : (((1 + 2 * ε) * (2 * (k : ℝ)) : ℝ) : EReal) < H.weightedGirth w)
    {e e' : Sym2 V} {x x' y : V} {q : H.Walk x y} {q' : H.Walk x' y}
    (hq : IsEdgeSafePath c w ε e q) (hq' : IsEdgeSafePath c w ε e' q') (he : e = e') :
    (⟨x, q⟩ : Σ a : V, H.Walk a y) = ⟨x', q'⟩ := by
  let _ : Fintype V := hc.isHamiltonianCycle.isHamiltonian_tail.fintype
  subst he
  obtain ⟨u, v, hadj, s, hx, hy, rfl, hnot, hs, rfl⟩ :=
    (isEdgeSafePath_iff_exists_edgeSafeWalk hc.isHamiltonianCycle).mp hq
  obtain ⟨u', v', hadj', s', hx', hy', huv', _, hs', rfl⟩ :=
    (isEdgeSafePath_iff_exists_edgeSafeWalk hc.isHamiltonianCycle).mp hq'
  rw [hc.isPosEdgeWeight.sym2EdgeWeight_mk] at hs hs'
  have hw_nn := mul_nonneg hε.le (hc.isPosEdgeWeight.nonneg hadj)
  have hs4 : (s : ℝ) ≤ 4 * ε * w u v := by linarith
  have hs'4 : (s' : ℝ) ≤ 4 * ε * w u v := by linarith
  rcases Sym2.eq_iff.mp huv' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hs_lt := hc.step_lt_card_of_le_four_mul_weight hε.le hk hg hadj hnot hs4
    have hs'_lt := hc.step_lt_card_of_le_four_mul_weight hε.le hk hg hadj hnot hs'4
    cases cycBwdEquiv_iterate_injOn hc.isHamiltonianCycle _ hs_lt hs'_lt (hy.trans hy'.symm)
    subst hx hx'; rfl
  · exact False.elim
      (hc.cycBwd_iterate_ne_of_chord hε.le hk hg hadj hnot hs'4 hs4 (hy'.trans hy.symm))
/-- **Claim `clm:esmatching`**: distinct edge-safe paths sharing endpoint `y` use distinct
chords. -/
theorem ne_chord_of_isEdgeSafePath_end_ne (hc : IsUnitWeightSpanningCycle w c) {ε : ℝ}
    (hε : 0 < ε) {k : ℕ} (hk : 1 ≤ k)
    (hg : (((1 + 2 * ε) * (2 * (k : ℝ)) : ℝ) : EReal) < H.weightedGirth w)
    {e e' : Sym2 V} {x x' y : V} {q : H.Walk x y} {q' : H.Walk x' y}
    (hq : IsEdgeSafePath c w ε e q) (hq' : IsEdgeSafePath c w ε e' q')
    (hne : (⟨x, q⟩ : Σ a : V, H.Walk a y) ≠ ⟨x', q'⟩) : e ≠ e' :=
  fun he ↦ hne (eq_of_isEdgeSafePath_end hc hε hk hg hq hq' he)
end EndpointMatching

/-! ### Part 3: Safe `k`-Paths, Tie-Breaking Chord Orders, and Monotone Safe `k`-Paths -/

section SafeKPaths
variable {V : Type*} {H : SimpleGraph V} {u₀ : V} {c : H.Walk u₀ u₀} {w : V → V → ℝ} {ε : ℝ}
  {es : List (Sym2 V)} {x y : V} {k : ℕ} {r : Sym2 V → Sym2 V → Prop}

/-- Inductive decomposition of a walk `p : H.Walk x y` into edge-safe segments along `es`. -/
inductive IsSafeWalkForChords (c : H.Walk u₀ u₀) (w : V → V → ℝ) (ε : ℝ) :
    List (Sym2 V) → ∀ {x y : V}, H.Walk x y → Prop
  | nil (x : V) : IsSafeWalkForChords c w ε [] (.nil : H.Walk x x)
  | cons {e : Sym2 V} {es : List (Sym2 V)} {x z y : V} {q : H.Walk x z} {p : H.Walk z y}
      (hq : IsEdgeSafePath c w ε e q) (hp : IsSafeWalkForChords c w ε es p) :
      IsSafeWalkForChords c w ε (e :: es) (q.append p)
/-- Decomposition of a walk `p : H.Walk x y` into extra-safe segments along `es`. -/
abbrev IsExtraSafeWalkForChords (c : H.Walk u₀ u₀) (w : V → V → ℝ) (ε : ℝ)
    (es : List (Sym2 V)) {x y : V} (p : H.Walk x y) : Prop :=
  IsSafeWalkForChords c w (ε / 2) es p

theorem IsSafeWalkForChords.of_extraSafe {p : H.Walk x y}
    (hp : IsExtraSafeWalkForChords c w ε es p) : IsSafeWalkForChords c w ε es p := by
  induction hp with
  | nil x => exact .nil x | cons hq _ ih => exact .cons (IsEdgeExtraSafePath.isEdgeSafePath hq) ih
@[simp] theorem isSafeWalkForChords_copy {x' y' : V} (p : H.Walk x y) (hx : x = x')
    (hy : y = y') :
    IsSafeWalkForChords c w ε es (p.copy hx hy) ↔ IsSafeWalkForChords c w ε es p := by
  subst hx hy; rfl
theorem IsSafeWalkForChords.append {es₁ es₂ : List (Sym2 V)} {z : V} {p₁ : H.Walk x z}
    {p₂ : H.Walk z y} (hp₁ : IsSafeWalkForChords c w ε es₁ p₁)
    (hp₂ : IsSafeWalkForChords c w ε es₂ p₂) :
    IsSafeWalkForChords c w ε (es₁ ++ es₂) (p₁.append p₂) := by
  induction hp₁ with
  | nil _ => simpa using hp₂ | cons hq _ ih => rw [← Walk.append_assoc]; exact .cons hq (ih hp₂)
theorem IsSafeWalkForChords.of_nil {p : H.Walk x y}
    (hp : IsSafeWalkForChords c w ε [] p) : ∃ hxy : x = y, p = Walk.nil.copy rfl hxy := by
  generalize hes : ([] : List (Sym2 V)) = l at hp
  cases hp with | nil _ => exact ⟨rfl, rfl⟩ | cons _ _ => cases hes
theorem IsSafeWalkForChords.of_cons {e : Sym2 V} {p : H.Walk x y}
    (hp : IsSafeWalkForChords c w ε (e :: es) p) : ∃ (z : V) (q : H.Walk x z) (p' : H.Walk z y),
      IsEdgeSafePath c w ε e q ∧ IsSafeWalkForChords c w ε es p' ∧ p = q.append p' := by
  generalize hes : e :: es = l at hp
  cases hp with
  | nil _ => cases hes
  | cons hq hr => injection hes with he htl; subst he htl; exact ⟨_, _, _, hq, hr, rfl⟩
theorem IsSafeWalkForChords.of_snoc :
    ∀ {l : List (Sym2 V)} {e : Sym2 V} {a b : V} {p : H.Walk a b},
      IsSafeWalkForChords c w ε (l ++ [e]) p → ∃ (z : V) (p₁ : H.Walk a z) (q : H.Walk z b),
        IsSafeWalkForChords c w ε l p₁ ∧ IsEdgeSafePath c w ε e q ∧ p = p₁.append q
  | [], _, a, _, _, hp => by
    obtain ⟨_, q, p', hq, hp', rfl⟩ := hp.of_cons; obtain ⟨rfl, rfl⟩ := hp'.of_nil
    exact ⟨a, .nil, q, .nil a, hq, by simp⟩
  | _ :: _, _, _, _, _, hp => by
    obtain ⟨_, q, p', hq, hp', rfl⟩ := hp.of_cons
    obtain ⟨z, p₁, q', hp₁, hq', rfl⟩ := hp'.of_snoc
    exact ⟨z, q.append p₁, q', .cons hq hp₁, hq', Walk.append_assoc q p₁ q'⟩
theorem IsSafeWalkForChords.chords_subset {p : H.Walk x y}
    (hp : IsSafeWalkForChords c w ε es p) {e : Sym2 V} (he : e ∈ es) :
    e ∈ (H \ cycleSubgraph c).edgeSet := by
  induction hp with
  | nil _ => simp at he | cons hq _ ih => exact (List.mem_cons.mp he).elim (· ▸ hq.mem_sdiff) ih
theorem IsSafeWalkForChords.subset_edges {p : H.Walk x y}
    (hp : IsSafeWalkForChords c w ε es p) {e : Sym2 V} (he : e ∈ es) : e ∈ p.edges := by
  induction hp with
  | nil _ => simp at he
  | cons hq _ ih =>
    rw [Walk.edges_append, List.mem_append]
    exact (List.mem_cons.mp he).elim (fun h ↦ Or.inl (h ▸ hq.mem_edges)) (fun h ↦ Or.inr (ih h))
theorem IsSafeWalkForChords.edges_subset {p : H.Walk x y}
    (hp : IsSafeWalkForChords c w ε es p) {f : Sym2 V} (hf : f ∈ p.edges) :
    f ∈ es ∨ f ∈ c.edges := by
  induction hp with
  | nil _ => simp at hf
  | @cons e _ _ _ _ _ _ hq _ ih =>
    exact (List.mem_append.mp (Walk.edges_append _ _ ▸ hf)).elim
      (fun h ↦ (hq.edges_subset h).imp (fun heq : f = e ↦ heq ▸ List.mem_cons_self) id)
      (fun h ↦ (ih h).imp (List.mem_cons_of_mem _) id)
theorem IsSafeWalkForChords.count_edges_of_notMem [DecidableEq V] {p : H.Walk x y}
    (hp : IsSafeWalkForChords c w ε es p) {f : Sym2 V} (hf : f ∉ c.edges) :
    p.edges.count f = es.count f := by
  induction hp with
  | nil _ => simp
  | @cons e _ _ _ _ _ _ hq _ ih =>
    rw [Walk.edges_append, List.count_append, hq.count_edges_of_notMem hf, ih]
    by_cases heq : f = e
    · subst heq; rw [List.count_cons_self]; simp only [↓reduceIte]; omega
    · rw [List.count_cons_of_ne (Ne.symm heq)]; simp [heq]
theorem IsSafeWalkForChords.weight_le_of_forall [DecidableEq V]
    (hc : IsUnitWeightSpanningCycle w c) (hε : 0 ≤ ε) {p : H.Walk x y}
    (hp : IsSafeWalkForChords c w ε es p) {M : ℝ} (hM : ∀ e ∈ es, sym2EdgeWeight w e ≤ M) :
    p.weight w ≤ (es.length : ℝ) * ((1 + 2 * ε) * M) := by
  induction hp with
  | nil _ => simp
  | cons hq _ ih =>
    rw [Walk.weight_append, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    have hq_le := (hq.weight_le hc).trans
      (mul_le_mul_of_nonneg_left (hM _ List.mem_cons_self) (by linarith))
    have hp_le := ih fun e he ↦ hM e (List.mem_cons_of_mem _ he); linarith

/-- A walk `p : H.Walk x y` is a **safe `k`-path** if it decomposes into `k` edge-safe paths. -/
def IsSafeKPath (c : H.Walk u₀ u₀) (w : V → V → ℝ) (ε : ℝ) (k : ℕ) {x y : V} (p : H.Walk x y) :
    Prop := ∃ es : List (Sym2 V), es.length = k ∧ IsSafeWalkForChords c w ε es p
theorem isSafeKPath_def (c : H.Walk u₀ u₀) (w : V → V → ℝ) (ε : ℝ) (k : ℕ) (p : H.Walk x y) :
    IsSafeKPath c w ε k p =
      (∃ es : List (Sym2 V), es.length = k ∧ IsSafeWalkForChords c w ε es p) := by rfl
@[simp, grind =] theorem isSafeKPath_iff {p : H.Walk x y} : IsSafeKPath c w ε k p ↔
    ∃ es : List (Sym2 V), es.length = k ∧ IsSafeWalkForChords c w ε es p := by exact Iff.rfl

/-- A walk `p : H.Walk x y` is an **extra-safe `k`-path** if it decomposes into `k` extra-safe
paths. -/
def IsExtraSafeKPath (c : H.Walk u₀ u₀) (w : V → V → ℝ) (ε : ℝ) (k : ℕ) {x y : V}
    (p : H.Walk x y) : Prop := IsSafeKPath c w (ε / 2) k p
theorem isExtraSafeKPath_def (c : H.Walk u₀ u₀) (w : V → V → ℝ) (ε : ℝ) (k : ℕ) (p : H.Walk x y) :
    IsExtraSafeKPath c w ε k p = IsSafeKPath c w (ε / 2) k p := by rfl
@[simp, grind =] theorem isExtraSafeKPath_iff {p : H.Walk x y} : IsExtraSafeKPath c w ε k p ↔
    ∃ es : List (Sym2 V), es.length = k ∧ IsExtraSafeWalkForChords c w ε es p := by exact Iff.rfl
theorem IsExtraSafeKPath.isSafeKPath {p : H.Walk x y}
    (hp : IsExtraSafeKPath c w ε k p) : IsSafeKPath c w ε k p :=
  let ⟨es, hlen, hsafe⟩ := hp; ⟨es, hlen, hsafe.of_extraSafe⟩

/-- `IsChordOrder c w r` states that `r` is a strict linear order on
`(H \ cycleSubgraph c).edgeSet` refining `sym2EdgeWeight w`. -/
def IsChordOrder (c : H.Walk u₀ u₀) (w : V → V → ℝ) (r : Sym2 V → Sym2 V → Prop) : Prop :=
  (∀ e ∈ (H \ cycleSubgraph c).edgeSet, ¬ r e e) ∧
  (∀ ⦃e₁ e₂ e₃⦄, e₁ ∈ (H \ cycleSubgraph c).edgeSet → e₂ ∈ (H \ cycleSubgraph c).edgeSet →
    e₃ ∈ (H \ cycleSubgraph c).edgeSet → r e₁ e₂ → r e₂ e₃ → r e₁ e₃) ∧
  (∀ ⦃e₁ e₂⦄, e₁ ∈ (H \ cycleSubgraph c).edgeSet → e₂ ∈ (H \ cycleSubgraph c).edgeSet →
    e₁ ≠ e₂ → r e₁ e₂ ∨ r e₂ e₁) ∧
  (∀ ⦃e₁ e₂⦄, e₁ ∈ (H \ cycleSubgraph c).edgeSet → e₂ ∈ (H \ cycleSubgraph c).edgeSet →
    r e₁ e₂ → sym2EdgeWeight w e₁ ≤ sym2EdgeWeight w e₂)
theorem isChordOrder_def (c : H.Walk u₀ u₀) (w : V → V → ℝ) (r : Sym2 V → Sym2 V → Prop) :
    IsChordOrder c w r = ((∀ e ∈ (H \ cycleSubgraph c).edgeSet, ¬ r e e) ∧
      (∀ ⦃e₁ e₂ e₃⦄, e₁ ∈ (H \ cycleSubgraph c).edgeSet → e₂ ∈ (H \ cycleSubgraph c).edgeSet →
        e₃ ∈ (H \ cycleSubgraph c).edgeSet → r e₁ e₂ → r e₂ e₃ → r e₁ e₃) ∧
      (∀ ⦃e₁ e₂⦄, e₁ ∈ (H \ cycleSubgraph c).edgeSet → e₂ ∈ (H \ cycleSubgraph c).edgeSet →
        e₁ ≠ e₂ → r e₁ e₂ ∨ r e₂ e₁) ∧
      (∀ ⦃e₁ e₂⦄, e₁ ∈ (H \ cycleSubgraph c).edgeSet → e₂ ∈ (H \ cycleSubgraph c).edgeSet →
        r e₁ e₂ → sym2EdgeWeight w e₁ ≤ sym2EdgeWeight w e₂)) := by rfl
@[simp, grind =] theorem isChordOrder_iff :
    IsChordOrder c w r ↔ (∀ e ∈ (H \ cycleSubgraph c).edgeSet, ¬ r e e) ∧
      (∀ ⦃e₁ e₂ e₃⦄, e₁ ∈ (H \ cycleSubgraph c).edgeSet → e₂ ∈ (H \ cycleSubgraph c).edgeSet →
        e₃ ∈ (H \ cycleSubgraph c).edgeSet → r e₁ e₂ → r e₂ e₃ → r e₁ e₃) ∧
      (∀ ⦃e₁ e₂⦄, e₁ ∈ (H \ cycleSubgraph c).edgeSet → e₂ ∈ (H \ cycleSubgraph c).edgeSet →
        e₁ ≠ e₂ → r e₁ e₂ ∨ r e₂ e₁) ∧
      (∀ ⦃e₁ e₂⦄, e₁ ∈ (H \ cycleSubgraph c).edgeSet → e₂ ∈ (H \ cycleSubgraph c).edgeSet →
        r e₁ e₂ → sym2EdgeWeight w e₁ ≤ sym2EdgeWeight w e₂) := by exact Iff.rfl
theorem isChordOrder_strictWeight_of_injOn
    (hinj : Set.InjOn (sym2EdgeWeight w) (H \ cycleSubgraph c).edgeSet) :
    IsChordOrder c w (fun e₁ e₂ ↦ sym2EdgeWeight w e₁ < sym2EdgeWeight w e₂) :=
  ⟨fun _ _ ↦ lt_irrefl _, fun _ _ _ _ _ _ ↦ lt_trans,
    fun _ _ h₁ h₂ hne ↦ lt_or_gt_of_ne fun heq ↦ hne (hinj h₁ h₂ heq), fun _ _ _ _ ↦ le_of_lt⟩

/-- Every finite graph `H` admits a canonical tie-breaking `IsChordOrder c w r` refining `w`. -/
theorem exists_isChordOrder [Finite V] (c : H.Walk u₀ u₀) (w : V → V → ℝ) :
    ∃ r : Sym2 V → Sym2 V → Prop, IsChordOrder c w r := by
  classical
  cases nonempty_fintype V; let E₀ := (H \ cycleSubgraph c).edgeFinset
  obtain ⟨τ, hτ⟩ := exists_equiv_monotone (fun e : ↥E₀ ↦ sym2EdgeWeight w e.val)
  have hmem : ∀ {e}, e ∈ (H \ cycleSubgraph c).edgeSet ↔ e ∈ E₀ :=
    fun {e} ↦ (mem_edgeFinset (G := H \ cycleSubgraph c)).symm
  refine ⟨fun e₁ e₂ ↦ ∃ (h₁ : e₁ ∈ E₀) (h₂ : e₂ ∈ E₀), τ.symm ⟨e₁, h₁⟩ < τ.symm ⟨e₂, h₂⟩,
    fun _ _ ⟨_, _, hlt⟩ ↦ lt_irrefl _ hlt,
    fun _ _ _ _ _ _ ⟨h₁, _, hlt₁⟩ ⟨_, h₃, hlt₂⟩ ↦ ⟨h₁, h₃, lt_trans hlt₁ hlt₂⟩,
    fun e₁ e₂ he₁ he₂ hne ↦ ?_, fun _ _ _ _ ⟨_, _, hlt⟩ ↦ by simpa using hτ hlt.le⟩
  have h₁ := hmem.mp he₁; have h₂ := hmem.mp he₂
  exact (lt_or_gt_of_ne fun heq : τ.symm ⟨e₁, h₁⟩ = τ.symm ⟨e₂, h₂⟩ ↦
    hne (congrArg Subtype.val (τ.symm.injective heq))).imp (⟨h₁, h₂, ·⟩) (⟨h₂, h₁, ·⟩)
theorem IsChordOrder.pairwise_of_isChain (hr : IsChordOrder c w r)
    (hes : ∀ e ∈ es, e ∈ (H \ cycleSubgraph c).edgeSet) (hch : es.IsChain r) : es.Pairwise r := by
  refine List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ ?_
  induction j, hij using Nat.le_induction with
  | base => exact List.isChain_iff_getElem.mp hch i (by omega)
  | succ m _ ih =>
    exact hr.2.1 (hes _ (List.getElem_mem hi)) (hes _ (List.getElem_mem (by omega)))
      (hes _ (List.getElem_mem hj)) (ih (by omega)) (List.isChain_iff_getElem.mp hch m (by omega))
theorem IsChordOrder.of_lt_sym2EdgeWeight (hr : IsChordOrder c w r) {e₁ e₂ : Sym2 V}
    (h₁ : e₁ ∈ (H \ cycleSubgraph c).edgeSet) (h₂ : e₂ ∈ (H \ cycleSubgraph c).edgeSet)
    (hlt : sym2EdgeWeight w e₁ < sym2EdgeWeight w e₂) : r e₁ e₂ :=
  (hr.2.2.1 h₁ h₂ fun heq ↦ hlt.ne (congrArg _ heq)).resolve_right fun h₂₁ ↦
    hlt.not_ge (hr.2.2.2 h₂ h₁ h₂₁)

/-- A walk `p : H.Walk x y` is a **monotone safe `k`-path** with respect to chord order `r`. -/
def IsMonotoneSafeKPathBy (c : H.Walk u₀ u₀) (w : V → V → ℝ) (ε : ℝ)
    (r : Sym2 V → Sym2 V → Prop) (k : ℕ) {x y : V} (p : H.Walk x y) : Prop :=
  ∃ es : List (Sym2 V), es.length = k ∧ es.IsChain r ∧ IsSafeWalkForChords c w ε es p
theorem isMonotoneSafeKPathBy_def (c : H.Walk u₀ u₀) (w : V → V → ℝ) (ε : ℝ)
    (r : Sym2 V → Sym2 V → Prop) (k : ℕ) (p : H.Walk x y) :
    IsMonotoneSafeKPathBy c w ε r k p = (∃ es : List (Sym2 V), es.length = k ∧ es.IsChain r ∧
      IsSafeWalkForChords c w ε es p) := by rfl
@[simp, grind =] theorem isMonotoneSafeKPathBy_iff {p : H.Walk x y} :
    IsMonotoneSafeKPathBy c w ε r k p ↔ ∃ es : List (Sym2 V), es.length = k ∧ es.IsChain r ∧
      IsSafeWalkForChords c w ε es p := by exact Iff.rfl

/-- A walk `p : H.Walk x y` is a **monotone extra-safe `k`-path** with respect to `r`. -/
def IsMonotoneExtraSafeKPathBy (c : H.Walk u₀ u₀) (w : V → V → ℝ) (ε : ℝ)
    (r : Sym2 V → Sym2 V → Prop) (k : ℕ) {x y : V} (p : H.Walk x y) : Prop :=
  IsMonotoneSafeKPathBy c w (ε / 2) r k p
theorem isMonotoneExtraSafeKPathBy_def (c : H.Walk u₀ u₀) (w : V → V → ℝ) (ε : ℝ)
    (r : Sym2 V → Sym2 V → Prop) (k : ℕ) (p : H.Walk x y) :
    IsMonotoneExtraSafeKPathBy c w ε r k p = IsMonotoneSafeKPathBy c w (ε / 2) r k p := by rfl
@[simp, grind =] theorem isMonotoneExtraSafeKPathBy_iff {p : H.Walk x y} :
    IsMonotoneExtraSafeKPathBy c w ε r k p ↔ ∃ es : List (Sym2 V), es.length = k ∧ es.IsChain r ∧
      IsExtraSafeWalkForChords c w ε es p := by exact Iff.rfl
theorem IsMonotoneSafeKPathBy.isSafeKPath {p : H.Walk x y}
    (hp : IsMonotoneSafeKPathBy c w ε r k p) : IsSafeKPath c w ε k p :=
  let ⟨es, hl, _, hs⟩ := hp; ⟨es, hl, hs⟩
theorem IsMonotoneExtraSafeKPathBy.isMonotoneSafeKPathBy {p : H.Walk x y}
    (hp : IsMonotoneExtraSafeKPathBy c w ε r k p) : IsMonotoneSafeKPathBy c w ε r k p :=
  let ⟨es, hl, hc_ord, hs⟩ := hp; ⟨es, hl, hc_ord, hs.of_extraSafe⟩

/-- Specialization of `IsMonotoneSafeKPathBy` to strictly increasing chord weights. -/
def IsMonotoneSafeKPathStrictWeight (c : H.Walk u₀ u₀) (w : V → V → ℝ) (ε : ℝ) (k : ℕ)
    {x y : V} (p : H.Walk x y) : Prop :=
  IsMonotoneSafeKPathBy c w ε (fun e₁ e₂ ↦ sym2EdgeWeight w e₁ < sym2EdgeWeight w e₂) k p
theorem isMonotoneSafeKPathStrictWeight_def (c : H.Walk u₀ u₀) (w : V → V → ℝ) (ε : ℝ)
    (k : ℕ) (p : H.Walk x y) : IsMonotoneSafeKPathStrictWeight c w ε k p =
      IsMonotoneSafeKPathBy c w ε (fun e₁ e₂ ↦ sym2EdgeWeight w e₁ < sym2EdgeWeight w e₂)
        k p := by rfl
@[simp, grind =] theorem isMonotoneSafeKPathStrictWeight_iff {p : H.Walk x y} :
    IsMonotoneSafeKPathStrictWeight c w ε k p ↔ ∃ es : List (Sym2 V), es.length = k ∧
      es.IsChain (fun e₁ e₂ ↦ sym2EdgeWeight w e₁ < sym2EdgeWeight w e₂) ∧
      IsSafeWalkForChords c w ε es p := by exact Iff.rfl
theorem IsMonotoneSafeKPathStrictWeight.isMonotoneSafeKPathBy (hr : IsChordOrder c w r)
    {p : H.Walk x y} (hp : IsMonotoneSafeKPathStrictWeight c w ε k p) :
    IsMonotoneSafeKPathBy c w ε r k p := by
  obtain ⟨l, hl, hch, hs⟩ := hp
  refine ⟨l, hl, List.isChain_iff_getElem.mpr fun i hi ↦ ?_, hs⟩
  exact hr.of_lt_sym2EdgeWeight (hs.chords_subset (List.getElem_mem (by omega)))
    (hs.chords_subset (List.getElem_mem (by omega))) (List.isChain_iff_getElem.mp hch i hi)

/-- Specialization of `IsMonotoneExtraSafeKPathBy` to strictly increasing chord weights. -/
def IsMonotoneExtraSafeKPathStrictWeight (c : H.Walk u₀ u₀) (w : V → V → ℝ) (ε : ℝ) (k : ℕ)
    {x y : V} (p : H.Walk x y) : Prop :=
  IsMonotoneExtraSafeKPathBy c w ε (fun e₁ e₂ ↦ sym2EdgeWeight w e₁ < sym2EdgeWeight w e₂) k p
theorem isMonotoneExtraSafeKPathStrictWeight_def (c : H.Walk u₀ u₀) (w : V → V → ℝ) (ε : ℝ)
    (k : ℕ) (p : H.Walk x y) : IsMonotoneExtraSafeKPathStrictWeight c w ε k p =
      IsMonotoneExtraSafeKPathBy c w ε
        (fun e₁ e₂ ↦ sym2EdgeWeight w e₁ < sym2EdgeWeight w e₂) k p := by rfl
@[simp, grind =] theorem isMonotoneExtraSafeKPathStrictWeight_iff {p : H.Walk x y} :
    IsMonotoneExtraSafeKPathStrictWeight c w ε k p ↔ ∃ es : List (Sym2 V), es.length = k ∧
      es.IsChain (fun e₁ e₂ ↦ sym2EdgeWeight w e₁ < sym2EdgeWeight w e₂) ∧
      IsExtraSafeWalkForChords c w ε es p := by exact Iff.rfl
end SafeKPaths

/-! ### Part 4: Monotone Dispersion Lemma -/

section Dispersion
variable {V : Type*} [DecidableEq V] {H : SimpleGraph V} {w : V → V → ℝ}
  {u₀ : V} {c : H.Walk u₀ u₀}

private lemma false_of_last_chord_gt (hc : IsUnitWeightSpanningCycle w c) {ε : ℝ} (hε : 0 < ε)
    {k : ℕ} (hg : (((1 + 2 * ε) * (2 * (k : ℝ)) : ℝ) : EReal) < H.weightedGirth w)
    {r : Sym2 V → Sym2 V → Prop} (hr : IsChordOrder c w r) {s y : V}
    {init₁ init₂ : List (Sym2 V)} {e₁ e₂ : Sym2 V} {p₁ p₂ : H.Walk s y}
    (hp₁ : IsSafeWalkForChords c w ε (init₁ ++ [e₁]) p₁)
    (hp₂ : IsSafeWalkForChords c w ε (init₂ ++ [e₂]) p₂)
    (hlen₁ : (init₁ ++ [e₁]).length ≤ k) (hlen₂ : (init₂ ++ [e₂]).length ≤ k)
    (hch₁ : (init₁ ++ [e₁]).IsChain r) (hch₂ : (init₂ ++ [e₂]).IsChain r)
    (hr₂₁ : r e₂ e₁) : False := by
  have := hc.isHamiltonianCycle.finite
  have he₁_sd := hp₁.chords_subset (e := e₁) (by simp)
  have he₂_sd := hp₂.chords_subset (e := e₂) (by simp)
  have he₁_H : e₁ ∈ H.edgeSet := ((mem_edgeSet_sdiff_cycleSubgraph_iff c).mp he₁_sd).1
  have he₁_nc : e₁ ∉ c.edges := ((mem_edgeSet_sdiff_cycleSubgraph_iff c).mp he₁_sd).2
  have hpw₁ := hr.pairwise_of_isChain (fun _ h ↦ hp₁.chords_subset h) hch₁
  have hpw₂ := hr.pairwise_of_isChain (fun _ h ↦ hp₂.chords_subset h) hch₂
  rw [List.pairwise_append] at hpw₁ hpw₂
  have hr₁ : ∀ f ∈ init₁, r f e₁ := fun f hf ↦ hpw₁.2.2 f hf e₁ (List.mem_singleton.mpr rfl)
  have hr₂ : ∀ f ∈ init₂, r f e₂ := fun f hf ↦ hpw₂.2.2 f hf e₂ (List.mem_singleton.mpr rfl)
  have hc₁ : p₁.edges.count e₁ = 1 := by
    rw [hp₁.count_edges_of_notMem he₁_nc, List.count_append, List.count_singleton_self,
      List.count_eq_zero.mpr fun hm ↦ hr.1 e₁ he₁_sd (hr₁ e₁ hm), zero_add]
  have hc₂ : p₂.edges.count e₁ = 0 := by
    rw [hp₂.count_edges_of_notMem he₁_nc, List.count_eq_zero]; intro hm
    exact (List.mem_append.mp hm).elim
      (fun hm₁ ↦ hr.1 e₁ he₁_sd (hr.2.1 he₁_sd he₂_sd he₁_sd (hr₂ e₁ hm₁) hr₂₁))
      (fun hm₂ ↦ hr.1 e₁ he₁_sd ((List.mem_singleton.mp hm₂) ▸ hr₂₁))
  let W : H.Walk s s := p₁.append p₂.reverse
  have hW_cnt : W.edges.count e₁ = 1 := by
    rw [Walk.edges_append, Walk.edges_reverse, List.count_append, List.count_reverse, hc₁, hc₂]
  obtain ⟨u, C, hC_cyc, he₁_C, hC_sub, hC_wt⟩ := exists_isCycle_of_count_edges_eq_one W hW_cnt
  have hw₂₁ := hr.2.2.2 he₂_sd he₁_sd hr₂₁
  have hw₁ : ∀ f ∈ init₁ ++ [e₁], sym2EdgeWeight w f ≤ sym2EdgeWeight w e₁ := fun f hf ↦
    (List.mem_append.mp hf).elim
      (fun h ↦ hr.2.2.2 (hp₁.chords_subset (List.mem_append_left _ h)) he₁_sd (hr₁ f h))
      (fun h ↦ (List.mem_singleton.mp h) ▸ le_rfl)
  have hw₂ : ∀ f ∈ init₂ ++ [e₂], sym2EdgeWeight w f ≤ sym2EdgeWeight w e₁ := fun f hf ↦
    (List.mem_append.mp hf).elim
      (fun h ↦ (hr.2.2.2 (hp₂.chords_subset (List.mem_append_left _ h)) he₂_sd (hr₂ f h)).trans
        hw₂₁) (fun h ↦ (List.mem_singleton.mp h) ▸ hw₂₁)
  have hw_pos := hc.isPosEdgeWeight.sym2EdgeWeight_pos he₁_H
  have h1_le := hc.one_le_sym2EdgeWeight he₁_H
  have hmax_le : Walk.maxEdgeWeight w C ≤ sym2EdgeWeight w e₁ := by
    obtain ⟨f, hfC, hf_max⟩ := Walk.exists_mem_edges_eq_maxEdgeWeight
      hc.isPosEdgeWeight.symm (fun _ _ h ↦ hc.isPosEdgeWeight.nonneg h) hC_cyc.not_nil
    rw [← hf_max]; have hfW := hC_sub f hfC
    rw [Walk.edges_append, Walk.edges_reverse, List.mem_append, List.mem_reverse] at hfW
    exact hfW.elim
      (fun h₁ ↦ (hp₁.edges_subset h₁).elim (hw₁ f)
        fun h ↦ (hc.sym2EdgeWeight_eq_one h).trans_le h1_le)
      (fun h₂ ↦ (hp₂.edges_subset h₂).elim (hw₂ f)
        fun h ↦ (hc.sym2EdgeWeight_eq_one h).trans_le h1_le)
  have hmax_eq := le_antisymm hmax_le
    (Walk.le_maxEdgeWeight_of_mem_edges hc.isPosEdgeWeight.symm he₁_C)
  have hfac_nn : 0 ≤ (1 + 2 * ε) * sym2EdgeWeight w e₁ := by positivity
  have hp₁_wt := (hp₁.weight_le_of_forall hc hε.le hw₁).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlen₁) hfac_nn)
  have hp₂_wt := (hp₂.weight_le_of_forall hc hε.le hw₂).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlen₂) hfac_nn)
  have hrev_wt : p₂.reverse.weight w = p₂.weight w := by
    rw [← Walk.sum_map_edges_sym2EdgeWeight hc.isPosEdgeWeight.symm,
      ← Walk.sum_map_edges_sym2EdgeWeight hc.isPosEdgeWeight.symm, Walk.edges_reverse,
      List.map_reverse, List.sum_reverse]
  have hC_le := hC_wt hc.isPosEdgeWeight.symm fun _ _ h ↦ hc.isPosEdgeWeight.nonneg h
  have hnorm_le : Walk.normalizedWeight w C ≤ (1 + 2 * ε) * (2 * (k : ℝ)) := by
    rw [Walk.normalizedWeight_def, hmax_eq, div_le_iff₀ hw_pos]
    have : W.weight w = p₁.weight w + p₂.weight w := by rw [Walk.weight_append, hrev_wt]
    linarith
  linarith [(H.coe_lt_weightedGirth_iff w _).mp hg u C hC_cyc]

private lemma dispersion_by_aux (hc : IsUnitWeightSpanningCycle w c) {ε : ℝ} (hε : 0 < ε)
    {k : ℕ} (hk : 1 ≤ k) (hg : (((1 + 2 * ε) * (2 * (k : ℝ)) : ℝ) : EReal) < H.weightedGirth w)
    {r : Sym2 V → Sym2 V → Prop} (hr : IsChordOrder c w r) :
    ∀ (m : ℕ), m ≤ k → ∀ {s y : V} {es₁ es₂ : List (Sym2 V)} {p₁ p₂ : H.Walk s y},
      es₁.length = m → es₂.length = m → es₁.IsChain r → es₂.IsChain r →
      IsSafeWalkForChords c w ε es₁ p₁ → IsSafeWalkForChords c w ε es₂ p₂ → p₁ = p₂
  | 0, _, _, _, es₁, es₂, p₁, p₂, hl₁, hl₂, _, _, hp₁, hp₂ => by
    cases List.eq_nil_of_length_eq_zero hl₁; cases List.eq_nil_of_length_eq_zero hl₂
    obtain ⟨rfl, rfl⟩ := hp₁.of_nil; obtain ⟨_, rfl⟩ := hp₂.of_nil; rfl
  | m + 1, hmk, _, y, es₁, es₂, p₁, p₂, hl₁, hl₂, hch₁, hch₂, hp₁, hp₂ => by
    obtain ⟨init₁, e₁, rfl⟩ := (List.eq_nil_or_concat es₁).resolve_left
      (List.ne_nil_of_length_eq_add_one hl₁)
    obtain ⟨init₂, e₂, rfl⟩ := (List.eq_nil_or_concat es₂).resolve_left
      (List.ne_nil_of_length_eq_add_one hl₂)
    rw [List.concat_eq_append] at hl₁ hl₂ hch₁ hch₂ hp₁ hp₂
    rw [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hl₁ hl₂
    obtain ⟨x₁, pref₁, q₁, hpref₁, hq₁, rfl⟩ := hp₁.of_snoc
    obtain ⟨x₂, pref₂, q₂, hpref₂, hq₂, rfl⟩ := hp₂.of_snoc
    by_cases hseg : (⟨x₁, q₁⟩ : Σ a : V, H.Walk a y) = ⟨x₂, q₂⟩
    · injection hseg with hx hq_heq; subst hx; cases eq_of_heq hq_heq
      rw [dispersion_by_aux hc hε hk hg hr m (by omega) hl₁ hl₂ hch₁.left_of_append
        hch₂.left_of_append hpref₁ hpref₂]
    · exfalso; have he₁₂ := ne_chord_of_isEdgeSafePath_end_ne hc hε hk hg hq₁ hq₂ hseg
      have hle₁ : (init₁ ++ [e₁]).length ≤ k := by simp [hl₁]; omega
      have hle₂ : (init₂ ++ [e₂]).length ≤ k := by simp [hl₂]; omega
      exact (hr.2.2.1 hq₁.mem_sdiff hq₂.mem_sdiff he₁₂).elim
        (false_of_last_chord_gt hc hε hg hr hp₂ hp₁ hle₂ hle₁ hch₂ hch₁)
        (false_of_last_chord_gt hc hε hg hr hp₁ hp₂ hle₁ hle₂ hch₁ hch₂)

/-- **Monotone Dispersion Lemma (`\label{lem:warmupdisp}`, tie-broken order form)**: `H` has at
most one monotone safe `k`-path between any pair of vertices `s, t`. -/
theorem eq_of_isMonotoneSafeKPathBy (hc : IsUnitWeightSpanningCycle w c) {ε : ℝ} (hε : 0 < ε)
    {k : ℕ} (hk : 1 ≤ k)
    (hg : (((1 + 2 * ε) * (2 * (k : ℝ)) : ℝ) : EReal) < H.weightedGirth w)
    {r : Sym2 V → Sym2 V → Prop} (hr : IsChordOrder c w r) {s t : V} {p₁ p₂ : H.Walk s t}
    (hp₁ : IsMonotoneSafeKPathBy c w ε r k p₁)
    (hp₂ : IsMonotoneSafeKPathBy c w ε r k p₂) : p₁ = p₂ :=
  let ⟨_, hl₁, hch₁, hs₁⟩ := hp₁; let ⟨_, hl₂, hch₂, hs₂⟩ := hp₂
  dispersion_by_aux hc hε hk hg hr k le_rfl hl₁ hl₂ hch₁ hch₂ hs₁ hs₂

/-- **Monotone Dispersion Lemma (`\label{lem:warmupdisp}`, strict-weight form)**: `H` has at most
one strictly weight-monotone safe `k`-path between any pair of vertices `s, t`. -/
theorem eq_of_isMonotoneSafeKPathStrictWeight (hc : IsUnitWeightSpanningCycle w c) {ε : ℝ}
    (hε : 0 < ε) {k : ℕ} (hk : 1 ≤ k)
    (hg : (((1 + 2 * ε) * (2 * (k : ℝ)) : ℝ) : EReal) < H.weightedGirth w)
    {s t : V} {p₁ p₂ : H.Walk s t} (hp₁ : IsMonotoneSafeKPathStrictWeight c w ε k p₁)
    (hp₂ : IsMonotoneSafeKPathStrictWeight c w ε k p₂) : p₁ = p₂ := by
  have := hc.isHamiltonianCycle.finite; obtain ⟨r, hr⟩ := exists_isChordOrder c w
  exact eq_of_isMonotoneSafeKPathBy hc hε hk hg hr
    (hp₁.isMonotoneSafeKPathBy hr) (hp₂.isMonotoneSafeKPathBy hr)
end Dispersion

end Papers.arxiv_2305_18647

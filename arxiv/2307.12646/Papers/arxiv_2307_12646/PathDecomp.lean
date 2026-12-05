module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeev Nutov, Dawod Kahba, "A
   1.5-pproximation algorithms for activating 2 disjoint $st$-paths", arXiv:2307.12646,
   https://arxiv.org/abs/2307.12646. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_12646.Connectivity
import TauCeti.Combinatorics.Graph.Connectivity.Walk.Decomposition

/-!
# Path decompositions for `arXiv:2307.12646`

Structural path-decomposition theorems on Mathlib multigraphs (`Graph α β`):

## Main definitions

* `TwoDPBlock`, `TwoDPChain`, `TwoDPChain.DisjointBlocks`: a chain of pairwise vertex-disjoint
  2-DP blocks between consecutive cut-vertices from `s` to `t`.
* `AttachmentSeg`, `AttachmentChain`: decomposition of a simple path with endpoints in `S` into
  consecutive attachment segments meeting `S` only at their endpoints.

## Main results

* `exists_twoDPChain_of_hasTwoEdgeDisjointPaths`: uncrossing decomposition of two edge-disjoint
  `st`-paths into a well-separated `TwoDPChain` (used for Lemma `l:SM`).
* `exists_attachmentChain`: splitting a simple path with endpoints in `S` into an
  `AttachmentChain` (used for the §3 3-Cost Hamiltonian reduction).
-/

public section

namespace Papers.arxiv_2307_12646

open Graph Graph.Walk

variable {α β : Type*}

/-! ### Uncrossing two edge-disjoint paths into internally-disjoint 2-DP blocks (Lemma `l:SM`) -/

/-- A 2-DP block between vertices `a` and `b` inside `G`, carrying two edge-disjoint,
internally vertex-disjoint paths. -/
structure TwoDPBlock (G : Graph α β) (a b : α) where
  /-- First path from `a` to `b`. -/
  p : G.Walk a b
  /-- Second path from `a` to `b`. -/
  q : G.Walk a b
  /-- First walk is a simple path. -/
  hp : p.IsPath
  /-- Second walk is a simple path. -/
  hq : q.IsPath
  /-- The two paths are edge-disjoint. -/
  edge_disjoint : p.edges.Disjoint q.edges
  /-- The two paths are internally vertex-disjoint. -/
  internally_disjoint : p.InternallyDisjoint q

/-- An inductive chain of 2-DP blocks from `s` to `t` whose cut-vertices and internal vertex sets
are pairwise disjoint, as used in the Srinivas–Modiano / Alqahtani–Erlebach reduction
(Lemma `l:SM`). -/
inductive TwoDPChain (G : Graph α β) : α → α → Type _ where
  /-- Empty chain at `t`. -/
  | nil (t : α) : TwoDPChain G t t
  /-- A 2-DP block from `a` to `b` (`a ≠ b`) followed by a chain from `b` to `t`. -/
  | cons {a b t : α} (hab : a ≠ b) (blk : TwoDPBlock G a b) (rest : TwoDPChain G b t) :
      TwoDPChain G a t

/-- All vertices visited by a `TwoDPChain`. -/
@[expose] def TwoDPChain.vertices {G : Graph α β} : {a b : α} → TwoDPChain G a b → List α
  | _, _, .nil t => [t]
  | _, _, .cons _ blk rest => blk.p.support ++ blk.q.support ++ rest.vertices

/-- Vertices of an empty `TwoDPChain`. -/
@[simp]
theorem TwoDPChain.vertices_nil {G : Graph α β} (t : α) :
    (TwoDPChain.nil (G := G) t).vertices = [t] :=
  rfl

/-- Vertices of a non-empty `TwoDPChain`. -/
@[simp]
theorem TwoDPChain.vertices_cons {G : Graph α β} {a b t : α} (hab : a ≠ b)
    (blk : TwoDPBlock G a b) (rest : TwoDPChain G b t) :
    (TwoDPChain.cons hab blk rest).vertices = blk.p.support ++ blk.q.support ++ rest.vertices :=
  rfl

/-- All edges traversed by a `TwoDPChain`. -/
@[expose] def TwoDPChain.edges {G : Graph α β} : {a b : α} → TwoDPChain G a b → List β
  | _, _, .nil _ => []
  | _, _, .cons _ blk rest => blk.p.edges ++ blk.q.edges ++ rest.edges

/-- Well-separatedness of a `TwoDPChain`: the vertices of each block other than its right endpoint
`b` do not appear in the remainder of the chain. -/
@[expose] def TwoDPChain.DisjointBlocks {G : Graph α β} : {a b : α} → TwoDPChain G a b → Prop
  | _, _, .nil _ => True
  | _, _, .cons (b := b) _ blk rest =>
      rest.DisjointBlocks ∧
      ∀ z, (z ∈ blk.p.support ∨ z ∈ blk.q.support) → z ∈ rest.vertices → z = b

/-- Every `TwoDPChain G a t` includes its start vertex `a` in `vertices`. -/
theorem TwoDPChain.start_mem_vertices {G : Graph α β} {a t : α} (ch : TwoDPChain G a t) :
    a ∈ ch.vertices := by
  cases ch with
  | nil _ => simp [vertices]
  | cons _ blk _ =>
    simp only [vertices, List.mem_append]
    exact Or.inl (Or.inl blk.p.start_mem_support)

/-- Every `TwoDPChain G a t` includes its end vertex `t` in `vertices`. -/
theorem TwoDPChain.end_mem_vertices {G : Graph α β} {a t : α} (ch : TwoDPChain G a t) :
    t ∈ ch.vertices := by
  induction ch with
  | nil _ => simp [vertices]
  | cons _ _ _ ih =>
    simp only [vertices, List.mem_append]
    exact Or.inr ih

/-- Uncrossing theorem (for Lemma `l:SM`): any graph `G` with two edge-disjoint `st`-paths
contains a well-separated `TwoDPChain` from `s` to `t`. -/
theorem exists_twoDPChain_of_hasTwoEdgeDisjointPaths {G : Graph α β} {s t : α}
    (h : HasTwoEdgeDisjointPaths G s t) :
    ∃ ch : TwoDPChain G s t, ch.DisjointBlocks := by
  classical
  let P (k : ℕ) : Prop :=
    ∃ p q : G.Walk s t, p.IsPath ∧ q.IsPath ∧ p.edges.Disjoint q.edges ∧ p.length + q.length = k
  have hPex : ∃ k, P k := by
    obtain ⟨p, q, hp, hq, hed⟩ := hasTwoEdgeDisjointPaths_iff.1 h
    exact ⟨p.length + q.length, p, q, hp, hq, hed, rfl⟩
  obtain ⟨p, q, hp, hq, hed, hlen⟩ := Nat.find_spec hPex
  have hmin : ∀ (p' q' : G.Walk s t), p'.IsPath → q'.IsPath → p'.edges.Disjoint q'.edges →
      p.length + q.length ≤ p'.length + q'.length := by
    intro p' q' hp' hq' hed'
    rw [hlen]
    exact Nat.find_min' hPex ⟨p', q', hp', hq', hed', rfl⟩
  have huncross : ∀ u (hup : u ∈ p.support) (huq : u ∈ q.support),
      ∀ z ∈ (p.takeUntil u hup).support, z ∈ (q.dropUntil u huq).support → z = u := by
    intro u hup huq z hzp hzq
    by_contra hzu
    let p_pre := (p.takeUntil u hup).takeUntil z hzp
    let p_mid := (p.takeUntil u hup).dropUntil z hzp
    let p_suf := p.dropUntil u hup
    have hp_decomp : (p_pre.append p_mid).append p_suf = p := by
      rw [Walk.takeUntil_append_dropUntil, Walk.takeUntil_append_dropUntil]
    have hp_mid_pos : 1 ≤ p_mid.length := walk_length_pos_of_ne p_mid hzu
    let q_pre := q.takeUntil u huq
    let q_mid := (q.dropUntil u huq).takeUntil z hzq
    let q_suf := (q.dropUntil u huq).dropUntil z hzq
    have hq_decomp : q_pre.append (q_mid.append q_suf) = q := by
      rw [Walk.takeUntil_append_dropUntil, Walk.takeUntil_append_dropUntil]
    have hq_mid_pos : 1 ≤ q_mid.length := walk_length_pos_of_ne q_mid (Ne.symm hzu)
    let w1 := (p_pre.append q_suf).bypass
    let w2 := (q_pre.append p_suf).bypass
    have hw1_ed : w1.edges.Disjoint w2.edges := by
      intro e he1 he2
      have h1 := Walk.edges_bypass_subset_edges _ he1
      have h2 := Walk.edges_bypass_subset_edges _ he2
      rw [edges_append, List.mem_append] at h1 h2
      have hp_ed_eq : p.edges = p_pre.edges ++ p_mid.edges ++ p_suf.edges := by
        simpa only [edges_append] using congrArg Walk.edges hp_decomp.symm
      have hq_ed_eq : q.edges = q_pre.edges ++ q_mid.edges ++ q_suf.edges := by
        simpa only [edges_append, List.append_assoc] using congrArg Walk.edges hq_decomp.symm
      rcases h1 with he_pp | he_qs <;> rcases h2 with he_qp | he_ps
      · exact hed (by rw [hp_ed_eq]; exact List.mem_append_left _ (List.mem_append_left _ he_pp))
          (by rw [hq_ed_eq]; exact List.mem_append_left _ (List.mem_append_left _ he_qp))
      · have hnod := (isTrail_def p).1 hp.isTrail
        rw [hp_ed_eq, List.nodup_append] at hnod
        exact hnod.2.2 e (List.mem_append_left _ he_pp) e he_ps rfl
      · have hnod := (isTrail_def q).1 hq.isTrail
        rw [hq_ed_eq, List.nodup_append] at hnod
        exact hnod.2.2 e (List.mem_append_left _ he_qp) e he_qs rfl
      · exact hed (by rw [hp_ed_eq]; exact List.mem_append_right _ he_ps)
          (by rw [hq_ed_eq]; exact List.mem_append_right _ he_qs)
    have hlen_lt : w1.length + w2.length < p.length + q.length := by
      have h1 : w1.length ≤ p_pre.length + q_suf.length := by
        simpa only [length_append] using Walk.length_bypass_le_length (p_pre.append q_suf)
      have h2 : w2.length ≤ q_pre.length + p_suf.length := by
        simpa only [length_append] using Walk.length_bypass_le_length (q_pre.append p_suf)
      have hp_len := congrArg Walk.length hp_decomp
      have hq_len := congrArg Walk.length hq_decomp
      simp only [length_append] at hp_len hq_len
      omega
    have hle := hmin w1 w2 (Walk.bypass_isPath _) (Walk.bypass_isPath _) hw1_ed
    omega
  have hbuild : ∀ (k : ℕ) {a : α} (p' q' : G.Walk a t),
      p'.length ≤ k → p'.IsPath → q'.IsPath → p'.edges.Disjoint q'.edges →
      (∀ u (hup : u ∈ p'.support) (huq : u ∈ q'.support),
        ∀ z ∈ (p'.takeUntil u hup).support, z ∈ (q'.dropUntil u huq).support → z = u) →
      ∃ ch : TwoDPChain G a t, ch.DisjointBlocks ∧
        (∀ z ∈ ch.vertices, z ∈ p'.support ∨ z ∈ q'.support) := by
    intro k
    induction k with
    | zero =>
      intro a p' q' hlen' _ _ _ _
      cases p' with
      | nil => exact ⟨.nil t, trivial, fun z hz => Or.inl (by simpa [TwoDPChain.vertices] using hz)⟩
      | cons _ _ _ => simp at hlen'
    | succ k ih =>
      intro a p' q' hlen' hp' hq' hed' hunc'
      cases p' with
      | nil =>
        exact ⟨.nil t, trivial, fun z hz => Or.inl (by simpa [TwoDPChain.vertices] using hz)⟩
      | @cons a x _ e he p_tail =>
        rw [isPath_cons] at hp'
        have hex : ∃ j, ∃ hj : j < p_tail.support.length, p_tail.support[j]'hj ∈ q'.support :=
          ⟨p_tail.length, by rw [length_support_eq]; omega, by
            rw [getElem_support_length]; exact q'.end_mem_support⟩
        let j0 := Nat.find hex
        obtain ⟨hj0, hb_in_q⟩ := Nat.find_spec hex
        let b := p_tail.support[j0]'hj0
        have hb_in_tail : b ∈ p_tail.support := List.getElem_mem hj0
        have hb_in_p : b ∈ (Walk.cons e he p_tail).support := by
          rw [support_cons]; exact List.mem_cons_of_mem a hb_in_tail
        have hab : a ≠ b := fun h => hp'.2 (h ▸ hb_in_tail)
        let p_full : G.Walk a t := Walk.cons e he p_tail
        have hp_full : p_full.IsPath := (isPath_cons e he p_tail).2 hp'
        let p1 : G.Walk a b := p_full.takeUntil b hb_in_p
        let p2 : G.Walk b t := p_full.dropUntil b hb_in_p
        let q1 : G.Walk a b := q'.takeUntil b hb_in_q
        let q2 : G.Walk b t := q'.dropUntil b hb_in_q
        have hp1_inter_q : ∀ z ∈ p1.support, z ≠ a → z ≠ b → z ∉ q'.support := by
          intro z hz hza hzb hzq
          have h1 : p1 = Walk.cons e he (p_tail.takeUntil b hb_in_tail) :=
            takeUntil_cons_of_ne e he p_tail hab hb_in_p
          rw [h1, support_cons, List.mem_cons] at hz
          rcases hz with rfl | hz'
          · exact hza rfl
          · rw [support_takeUntil_eq_take hp'.1 hj0] at hz'
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz'
            rw [List.length_take] at hi
            have hi_lt : i < p_tail.support.length := by omega
            rw [List.getElem_take] at hzb hzq
            by_cases hij : i = j0
            · exact hzb (by simp [b, hij])
            · exact Nat.find_min hex (show i < j0 by omega) ⟨hi_lt, hzq⟩
        let blk : TwoDPBlock G a b := {
          p := p1
          q := q1
          hp := hp_full.takeUntil hb_in_p
          hq := hq'.takeUntil hb_in_q
          edge_disjoint := fun f hf1 hf2 =>
            hed' (p_full.edges_takeUntil_subset_edges hb_in_p hf1)
              (q'.edges_takeUntil_subset_edges hb_in_q hf2)
          internally_disjoint := by
            rw [internallyDisjoint_def]
            intro z hzp hzq
            by_cases hza : z = a
            · exact Or.inl hza
            · by_cases hzb : z = b
              · exact Or.inr hzb
              · exact (hp1_inter_q z hzp hza hzb
                  (q'.support_takeUntil_subset_support hb_in_q hzq)).elim
        }
        have hp2_len : p2.length ≤ k := by
          have hlen_sum : p1.length + p2.length = p_full.length := by
            simpa only [length_append] using
              congrArg Walk.length (p_full.takeUntil_append_dropUntil hb_in_p)
          have hp1_pos := walk_length_pos_of_ne p1 hab
          have hpfull_le : p_full.length ≤ k + 1 := hlen'
          omega
        have hjb : j0 + 1 < p_full.support.length := by
          simp only [p_full, support_cons, List.length_cons]; omega
        have hb_get : p_full.support[j0 + 1]'hjb = b := by simp [p_full, support_cons, b]
        have hdrop_p2 : p2.support = p_full.support.drop (j0 + 1) :=
          support_dropUntil_of_getElem hp_full hjb hb_get hb_in_p
        have htake_sub : ∀ u (hu2 : u ∈ p2.support) (huf : u ∈ p_full.support),
            (p2.takeUntil u hu2).support ⊆ (p_full.takeUntil u huf).support := by
          intro u hu2 huf z hz
          obtain ⟨ip, hip, hpu⟩ := List.getElem_of_mem huf
          obtain ⟨i2, hi2, h2u⟩ := List.getElem_of_mem hu2
          have hidx_eq : ip = j0 + 1 + i2 := by
            have hlt : j0 + 1 + i2 < p_full.support.length := by
              rw [hdrop_p2, List.length_drop] at hi2; omega
            have hget : p_full.support[j0 + 1 + i2]'hlt = u := by
              have := h2u; simp only [hdrop_p2, List.getElem_drop] at this; exact this
            exact congrArg Fin.val ((List.nodup_iff_injective_getElem.1 hp_full.support_nodup)
              (a₁ := ⟨ip, hip⟩) (a₂ := ⟨j0 + 1 + i2, hlt⟩) (hpu.trans hget.symm))
          rw [support_takeUntil_of_getElem (hp_full.dropUntil hb_in_p) hi2 h2u hu2,
            hdrop_p2] at hz
          rw [support_takeUntil_of_getElem hp_full hip hpu huf]
          obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hz
          rw [List.length_take, List.length_drop] at hr
          simp only [List.getElem_take, List.getElem_drop]
          have hr_lt : j0 + 1 + r < (p_full.support.take (ip + 1)).length := by
            rw [List.length_take]; omega
          have heq : (p_full.support.take (ip + 1))[j0 + 1 + r]'hr_lt =
              p_full.support[j0 + 1 + r]'(by omega) := by
            rw [List.getElem_take]
          rw [← heq]
          exact List.getElem_mem hr_lt
        have hdrop_sub : ∀ u (hu2 : u ∈ q2.support) (huq : u ∈ q'.support),
            (q2.dropUntil u hu2).support ⊆ (q'.dropUntil u huq).support := by
          intro u hu2 huq z hz
          obtain ⟨iq, hiq, hqu⟩ := List.getElem_of_mem huq
          obtain ⟨ib, hib, hqb⟩ := List.getElem_of_mem hb_in_q
          obtain ⟨i2, hi2, h2u⟩ := List.getElem_of_mem hu2
          have hq2_eq : q2.support = q'.support.drop ib :=
            support_dropUntil_of_getElem hq' hib hqb hb_in_q
          have hidx_eq : iq = ib + i2 := by
            have hlt : ib + i2 < q'.support.length := by rw [hq2_eq, List.length_drop] at hi2; omega
            have hget : q'.support[ib + i2]'hlt = u := by
              have := h2u; simp only [hq2_eq, List.getElem_drop] at this; exact this
            exact congrArg Fin.val ((List.nodup_iff_injective_getElem.1 hq'.support_nodup)
              (a₁ := ⟨iq, hiq⟩) (a₂ := ⟨ib + i2, hlt⟩) (hqu.trans hget.symm))
          rw [support_dropUntil_of_getElem (hq'.dropUntil hb_in_q) hi2 h2u hu2, hq2_eq,
            List.drop_drop, ← hidx_eq, ← support_dropUntil_of_getElem hq' hiq hqu huq] at hz
          exact hz
        have hunc2 : ∀ u (hup : u ∈ p2.support) (huq : u ∈ q2.support),
            ∀ z ∈ (p2.takeUntil u hup).support, z ∈ (q2.dropUntil u huq).support → z = u := by
          intro u hup huq z hzp hzq
          have hup' : u ∈ p_full.support := p_full.support_dropUntil_subset_support hb_in_p hup
          have huq' : u ∈ q'.support := q'.support_dropUntil_subset_support hb_in_q huq
          exact hunc' u hup' huq' z (htake_sub u hup hup' hzp) (hdrop_sub u huq huq' hzq)
        have hed2 : p2.edges.Disjoint q2.edges := fun f hf1 hf2 =>
          hed' (p_full.edges_dropUntil_subset_edges hb_in_p hf1)
            (q'.edges_dropUntil_subset_edges hb_in_q hf2)
        obtain ⟨rest, hrest_disj, hrest_verts⟩ :=
          ih p2 q2 hp2_len (hp_full.dropUntil hb_in_p) (hq'.dropUntil hb_in_q) hed2 hunc2
        refine ⟨TwoDPChain.cons hab blk rest, ⟨hrest_disj, ?_⟩, ?_⟩
        · intro z hz_blk hz_rest
          have hz_pq2 := hrest_verts z hz_rest
          rcases hz_blk with hzp1 | hzq1
          · rcases hz_pq2 with hzp2 | hzq2
            · exact support_takeUntil_dropUntil_disjoint hp_full hb_in_p z hzp1 hzp2
            · exact hunc' b hb_in_p hb_in_q z hzp1 hzq2
          · rcases hz_pq2 with hzp2 | hzq2
            · have hzp' : z ∈ p_full.support := p_full.support_dropUntil_subset_support hb_in_p hzp2
              have hzq' : z ∈ q'.support := q'.support_takeUntil_subset_support hb_in_q hzq1
              have hb_in_pz : b ∈ (p_full.takeUntil z hzp').support := by
                obtain ⟨ip, hip, hpu⟩ := List.getElem_of_mem hzp'
                obtain ⟨i2, hi2, h2u⟩ := List.getElem_of_mem hzp2
                have hidx_eq : ip = j0 + 1 + i2 := by
                  have hlt : j0 + 1 + i2 < p_full.support.length := by
                    rw [hdrop_p2, List.length_drop] at hi2; omega
                  have hget : p_full.support[j0 + 1 + i2]'hlt = z := by
                    have := h2u; simp only [hdrop_p2, List.getElem_drop] at this; exact this
                  exact congrArg Fin.val ((List.nodup_iff_injective_getElem.1 hp_full.support_nodup)
                    (a₁ := ⟨ip, hip⟩) (a₂ := ⟨j0 + 1 + i2, hlt⟩) (hpu.trans hget.symm))
                rw [support_takeUntil_of_getElem hp_full hip hpu hzp']
                have hlt : j0 + 1 < (p_full.support.take (ip + 1)).length := by
                  rw [List.length_take]; omega
                have heq : (p_full.support.take (ip + 1))[j0 + 1]'hlt = b := by
                  rw [List.getElem_take]; exact hb_get
                rw [← heq]
                exact List.getElem_mem hlt
              have hb_in_qz : b ∈ (q'.dropUntil z hzq').support := by
                obtain ⟨ib, hib, hqb⟩ := List.getElem_of_mem hb_in_q
                obtain ⟨iz, hiz, hqz⟩ := List.getElem_of_mem hzq'
                have hq1_eq : q1.support = q'.support.take (ib + 1) :=
                  support_takeUntil_of_getElem hq' hib hqb hb_in_q
                have hzq1' : z ∈ q'.support.take (ib + 1) := hq1_eq ▸ hzq1
                obtain ⟨r, hr, hqr⟩ := List.getElem_of_mem hzq1'
                rw [List.length_take] at hr
                rw [List.getElem_take] at hqr
                have hiz_eq : iz = r := congrArg Fin.val
                  ((List.nodup_iff_injective_getElem.1 hq'.support_nodup)
                    (a₁ := ⟨iz, hiz⟩) (a₂ := ⟨r, by omega⟩) (hqz.trans hqr.symm))
                rw [support_dropUntil_of_getElem hq' hiz hqz hzq']
                have hlt : ib - iz < (q'.support.drop iz).length := by rw [List.length_drop]; omega
                have heq : (q'.support.drop iz)[ib - iz]'hlt = b := by
                  rw [List.getElem_drop]
                  have : iz + (ib - iz) = ib := by omega
                  simpa only [this] using hqb
                rw [← heq]
                exact List.getElem_mem hlt
              exact (hunc' z hzp' hzq' b hb_in_pz hb_in_qz).symm
            · exact support_takeUntil_dropUntil_disjoint hq' hb_in_q z hzq1 hzq2
        · intro z hz
          simp only [TwoDPChain.vertices, List.mem_append] at hz
          rcases hz with (hzp1 | hzq1) | hzrest
          · exact Or.inl (p_full.support_takeUntil_subset_support hb_in_p hzp1)
          · exact Or.inr (q'.support_takeUntil_subset_support hb_in_q hzq1)
          · rcases hrest_verts z hzrest with hzp2 | hzq2
            · exact Or.inl (p_full.support_dropUntil_subset_support hb_in_p hzp2)
            · exact Or.inr (q'.support_dropUntil_subset_support hb_in_q hzq2)
  obtain ⟨ch, hdisj, -⟩ := hbuild p.length p q le_rfl hp hq hed huncross
  exact ⟨ch, hdisj⟩

/-! ### Splitting a path at a vertex set `S` into attachment paths (for §3 Corollary) -/

/-- An attachment segment between endpoints `a, b ∈ S` (`a ≠ b`) with no internal vertex in `S`. -/
structure AttachmentSeg (G : Graph α β) (S : Set α) (a b : α) where
  /-- Simple path from `a` to `b`. -/
  walk : G.Walk a b
  /-- Distinct endpoints. -/
  ne : a ≠ b
  /-- Start lies in `S`. -/
  start_mem : a ∈ S
  /-- End lies in `S`. -/
  end_mem : b ∈ S
  /-- The walk is a simple path. -/
  isPath : walk.IsPath
  /-- No internal vertex lies in `S`. -/
  internally_disjoint_S : ∀ z ∈ walk.support, z ≠ a → z ≠ b → z ∉ S

/-- Inductive decomposition of a simple path with endpoints in `S` into consecutive attachment
segments meeting only at `S`. -/
inductive AttachmentChain (G : Graph α β) (S : Set α) : α → α → Type _ where
  /-- Empty chain at `y`. -/
  | nil (y : α) : AttachmentChain G S y y
  /-- One attachment segment followed by the remaining chain. -/
  | cons {a b y : α} (seg : AttachmentSeg G S a b) (rest : AttachmentChain G S b y) :
      AttachmentChain G S a y

/-- Reconstruct the concatenated walk of an `AttachmentChain`. -/
@[expose] def AttachmentChain.toWalk {G : Graph α β} {S : Set α} :
    {a b : α} → AttachmentChain G S a b → G.Walk a b
  | _, _, .nil _ => .nil
  | _, _, .cons seg rest => seg.walk.append rest.toWalk

/-- Concatenated walk of an empty `AttachmentChain`. -/
@[simp]
theorem AttachmentChain.toWalk_nil {G : Graph α β} {S : Set α} (y : α) :
    (AttachmentChain.nil (G := G) (S := S) y).toWalk = .nil :=
  rfl

/-- Concatenated walk of a non-empty `AttachmentChain`. -/
@[simp]
theorem AttachmentChain.toWalk_cons {G : Graph α β} {S : Set α} {a b y : α}
    (seg : AttachmentSeg G S a b) (rest : AttachmentChain G S b y) :
    (AttachmentChain.cons seg rest).toWalk = seg.walk.append rest.toWalk :=
  rfl

/-- Any simple path `p : G.Walk x y` with endpoints `x, y ∈ S` decomposes into an
`AttachmentChain G S x y` whose concatenation equals `p`. -/
theorem exists_attachmentChain {G : Graph α β} {S : Set α} {x y : α}
    (p : G.Walk x y) (hp : p.IsPath) (hx : x ∈ S) (hy : y ∈ S) :
    ∃ ch : AttachmentChain G S x y, ch.toWalk = p := by
  classical
  have hbuild : ∀ (k : ℕ) {a : α} (p' : G.Walk a y),
      p'.length ≤ k → p'.IsPath → a ∈ S →
      ∃ ch : AttachmentChain G S a y, ch.toWalk = p' := by
    intro k
    induction k with
    | zero =>
      intro a p' hlen _ _
      cases p' with
      | nil => exact ⟨.nil y, rfl⟩
      | cons _ _ _ => simp at hlen
    | succ k ih =>
      intro a p' hlen hp' haS
      cases p' with
      | nil => exact ⟨.nil y, rfl⟩
      | @cons a z _ e he p_tail =>
        rw [isPath_cons] at hp'
        have hex : ∃ j, ∃ hj : j < p_tail.support.length, p_tail.support[j]'hj ∈ S :=
          ⟨p_tail.length, by rw [length_support_eq]; omega, by
            rw [getElem_support_length]; exact hy⟩
        let j0 := Nat.find hex
        obtain ⟨hj0, hbS⟩ := Nat.find_spec hex
        let b := p_tail.support[j0]'hj0
        have hb_tail : b ∈ p_tail.support := List.getElem_mem hj0
        have hb_p : b ∈ (Walk.cons e he p_tail).support := by
          rw [support_cons]; exact List.mem_cons_of_mem a hb_tail
        have hab : a ≠ b := fun h => hp'.2 (h ▸ hb_tail)
        let p_full : G.Walk a y := Walk.cons e he p_tail
        have hp_full : p_full.IsPath := (isPath_cons e he p_tail).2 hp'
        let p1 := p_full.takeUntil b hb_p
        let p2 := p_full.dropUntil b hb_p
        let seg : AttachmentSeg G S a b := {
          walk := p1
          ne := hab
          start_mem := haS
          end_mem := hbS
          isPath := hp_full.takeUntil hb_p
          internally_disjoint_S := by
            intro w hw hwa hwb hwS
            have h1 : p1 = Walk.cons e he (p_tail.takeUntil b hb_tail) :=
              takeUntil_cons_of_ne e he p_tail hab hb_p
            rw [h1, support_cons, List.mem_cons] at hw
            rcases hw with rfl | hw'
            · exact hwa rfl
            · rw [support_takeUntil_eq_take hp'.1 hj0] at hw'
              obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw'
              rw [List.length_take] at hi
              have hi_lt : i < p_tail.support.length := by omega
              rw [List.getElem_take] at hwb hwS
              by_cases hij : i = j0
              · exact hwb (by simp [b, hij])
              · exact Nat.find_min hex (show i < j0 by omega) ⟨hi_lt, hwS⟩
        }
        have hp2_len : p2.length ≤ k := by
          have hsum : p1.length + p2.length = p_full.length := by
            simpa only [length_append] using
              congrArg Walk.length (p_full.takeUntil_append_dropUntil hb_p)
          have hp1_pos := walk_length_pos_of_ne p1 hab
          have hpfull_le : p_full.length ≤ k + 1 := hlen
          omega
        obtain ⟨rest, hrest⟩ := ih p2 hp2_len (hp_full.dropUntil hb_p) hbS
        refine ⟨.cons seg rest, ?_⟩
        simp only [AttachmentChain.toWalk, hrest, seg]
        exact p_full.takeUntil_append_dropUntil hb_p
  exact hbuild p.length p le_rfl hp hx

end Papers.arxiv_2307_12646

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Alvarez, Cristine Pinto, "A maximal
   inequality for local empirical processes under weak dependence", arXiv:2307.01328 (v1),
   https://arxiv.org/abs/2307.01328. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.EmpiricalProcess.Shattering
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Combinatorics.SimpleGraph.Metric

import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Vapnik–Chervonenkis Dimension of Closed Balls in High-Girth Graphs

Formalizes the graph-theoretic VC dimension bound for closed $r$-balls in simple graphs of large
extended girth, used as a supporting ingredient for high-girth expander constructions in the study
of local empirical processes (`arXiv:2307.01328v1`):

- Every simple graph $G$ on $V$ with extended girth $\mathrm{egirth}(G) > 6r$ has
  $\mathrm{VC}(\mathcal{B}_r(G)) \le 2$, where
  $\mathcal{B}_r(G) = \{ \{w \in V \mid \mathrm{edist}_G(v, w) \le r\} : v \in V \}$ is the
  family of closed $r$-balls.
- The proof proceeds under standard Lean axioms via short-path uniqueness (for paths whose lengths
  sum to less than $\mathrm{egirth}(G)$) and a median vertex argument on three shattered points.

## Main declarations

- `Papers.arxiv_2307_01328.closedBallFamily`: the family of closed $r$-balls in `G`.
- `Papers.arxiv_2307_01328.closedBallFamily_def`,
  `Papers.arxiv_2307_01328.mem_closedBallFamily_iff`: definitional and membership API.
- `Papers.arxiv_2307_01328.hasVCDimLe_closedBallFamily_two`: VC dimension bound
  `ProbabilityTheory.HasVCDimLe (closedBallFamily G r) 2` when `(6 * r : ℕ∞) < G.egirth`.
-/

public section

namespace Papers.arxiv_2307_01328

section ClosedBallFamily

/-- The family of closed $r$-balls $\{w \in V \mid \mathrm{edist}_G(v, w) \le r\}$ centered at
vertices $v \in V$ of a simple graph $G$. -/
def closedBallFamily {V : Type*} (G : SimpleGraph V) (r : ℕ) : Set (Set V) :=
  Set.range fun v : V ↦ {w : V | G.edist v w ≤ (r : ℕ∞)}

/-- Definitional expansion of `closedBallFamily`. -/
theorem closedBallFamily_def {V : Type*} (G : SimpleGraph V) (r : ℕ) :
    closedBallFamily G r = Set.range fun v : V ↦ {w : V | G.edist v w ≤ (r : ℕ∞)} := by
  rw [closedBallFamily]

/-- Membership characterization for `closedBallFamily`. -/
@[simp, grind =] theorem mem_closedBallFamily_iff {V : Type*} {G : SimpleGraph V} {r : ℕ}
    {B : Set V} :
    B ∈ closedBallFamily G r ↔ ∃ v : V, {w : V | G.edist v w ≤ (r : ℕ∞)} = B := by
  rw [closedBallFamily_def]
  rfl

private lemma eq_of_isPath_of_add_length_lt_egirth {V : Type*} {G : SimpleGraph V} {a b : V}
    {p₁ p₂ : G.Walk a b} (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath)
    (hlen : ((p₁.length + p₂.length : ℕ) : ℕ∞) < G.egirth) :
    p₁ = p₂ := by
  by_contra hne
  obtain ⟨_, _, _, c, hc, hcle⟩ := hp₁.exists_isCycle_length_le_add_of_ne hp₂ hne
  exact not_le_of_gt (lt_of_le_of_lt (Nat.cast_le.mpr hcle) hlen) hc.egirth_le_length

private lemma exists_shortest_isPath_of_edist_le {V : Type*} {G : SimpleGraph V}
    {u v : V} {k : ℕ} (h : G.edist u v ≤ (k : ℕ∞)) :
    ∃ p : G.Walk u v, p.IsPath ∧ p.length = G.dist u v ∧ p.length ≤ k := by
  have hne : G.edist u v ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top k) h
  have hr : G.Reachable u v := SimpleGraph.reachable_of_edist_ne_top hne
  obtain ⟨p, hp, hplen⟩ := hr.exists_path_of_dist
  refine ⟨p, hp, hplen, ?_⟩
  rw [← ENat.natCast_le_natCast, hplen, hr.coe_dist_eq_edist]
  exact h

private lemma start_notMem_tail_support {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) : u ∉ p.support.tail := by
  cases p with
  | nil => simp
  | cons hadj p' => exact (SimpleGraph.Walk.cons_isPath_iff hadj p').mp hp |>.2

private lemma exists_first_mem_support {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a b : V} (p : G.Walk a b) (S : Set V) (hb : b ∈ S) :
    ∃ (m : V) (hm : m ∈ p.support),
      m ∈ S ∧ ∀ x ∈ (p.takeUntil m hm).support, x ∈ S → x = m := by
  induction p with
  | nil =>
    refine ⟨_, SimpleGraph.Walk.start_mem_support _, hb, fun x hx _ ↦ ?_⟩
    simpa using hx
  | @cons u v w hadj p' ih =>
    by_cases hu : u ∈ S
    · refine ⟨u, SimpleGraph.Walk.start_mem_support _, hu, fun x hx _ ↦ ?_⟩
      simpa using hx
    · obtain ⟨m, hm, hmS, hfirst⟩ := ih hb
      have hum : u ≠ m := fun h ↦ hu (h ▸ hmS)
      refine ⟨m, List.mem_cons_of_mem u hm, hmS, fun x hx hxS ↦ ?_⟩
      rw [SimpleGraph.Walk.takeUntil_cons hm hum hadj] at hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact (hu hxS).elim
      · exact hfirst x hx' hxS

private lemma isPath_takeUntil_append_dropUntil {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {x y z m : V} {p : G.Walk x y} {q : G.Walk y z}
    (hp : p.IsPath) (hq : q.IsPath) (hmp : m ∈ p.support) (hmq : m ∈ q.support)
    (hfirst : ∀ v ∈ (p.takeUntil m hmp).support, v ∈ q.support → v = m) :
    ((p.takeUntil m hmp).append (q.dropUntil m hmq)).IsPath := by
  rw [SimpleGraph.Walk.isPath_append]
  refine ⟨hp.takeUntil hmp, (hq.dropUntil hmq).tail, List.disjoint_left.mpr fun v hvp hvq ↦ ?_⟩
  have hvm : v = m := hfirst v hvp
    ((q.support_dropUntil_subset_support hmq) (List.mem_of_mem_tail hvq))
  exact start_notMem_tail_support (hq.dropUntil hmq) (hvm ▸ hvq)

private lemma edist_le_r_of_median {V : Type*} {G : SimpleGraph V} {r : ℕ}
    (hgirth : (6 * r : ℕ∞) < G.egirth)
    {a b c m v : V} (p_ab : G.Walk a b) (hp_ab : p_ab.IsPath)
    (hp_len : p_ab.length ≤ 2 * r) (hp_dist : p_ab.length = G.dist a b)
    (hm : m ∈ p_ab.support)
    (hmca : G.edist m c ≤ G.edist m a) (hmcb : G.edist m c ≤ G.edist m b)
    (hva : G.edist v a ≤ (r : ℕ∞)) (hvb : G.edist v b ≤ (r : ℕ∞)) :
    G.edist v c ≤ (r : ℕ∞) := by
  classical
  obtain ⟨q_a, hq_a, _, hq_a_len⟩ := exists_shortest_isPath_of_edist_le hva
  obtain ⟨q_b, hq_b, _, hq_b_len⟩ := exists_shortest_isPath_of_edist_le hvb
  obtain ⟨w, hw_a, hw_b, hfirst⟩ := exists_first_mem_support q_a.reverse
    {u | u ∈ q_b.support} (SimpleGraph.Walk.start_mem_support q_b)
  set r_aw : G.Walk a w := q_a.reverse.takeUntil w hw_a
  set r_wv : G.Walk w v := q_a.reverse.dropUntil w hw_a
  set s_vw : G.Walk v w := q_b.takeUntil w hw_b
  set s_wb : G.Walk w b := q_b.dropUntil w hw_b
  have hr_sum : r_aw.length + r_wv.length = q_a.length := by
    rw [← SimpleGraph.Walk.length_append, SimpleGraph.Walk.take_spec,
      SimpleGraph.Walk.length_reverse]
  have hs_sum : s_vw.length + s_wb.length = q_b.length := by
    rw [← SimpleGraph.Walk.length_append, SimpleGraph.Walk.take_spec]
  have hpath_awb : (r_aw.append s_wb).IsPath :=
    isPath_takeUntil_append_dropUntil hq_a.reverse hq_b hw_a hw_b hfirst
  have hlen_awb : (r_aw.append s_wb).length ≤ 2 * r := by
    rw [SimpleGraph.Walk.length_append]
    omega
  have hp_eq : r_aw.append s_wb = p_ab := by
    refine eq_of_isPath_of_add_length_lt_egirth hpath_awb hp_ab ?_
    exact lt_of_le_of_lt (Nat.cast_le.mpr (by omega :
      (r_aw.append s_wb).length + p_ab.length ≤ 6 * r)) (by simpa [Nat.cast_mul] using hgirth)
  have hw_pab : w ∈ p_ab.support := by
    rw [← hp_eq, SimpleGraph.Walk.mem_support_append_iff]
    exact Or.inl (SimpleGraph.Walk.end_mem_support _)
  have hw_split : w ∈ (p_ab.takeUntil m hm).support ∨ w ∈ (p_ab.dropUntil m hm).support := by
    rw [← SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.take_spec]
    exact hw_pab
  rcases hw_split with hw1 | hw2
  · set a_to_w : G.Walk a w := (p_ab.takeUntil m hm).takeUntil w hw1
    set w_to_m : G.Walk w m := (p_ab.takeUntil m hm).dropUntil w hw1
    set m_to_b : G.Walk m b := p_ab.dropUntil m hm
    have hp_decomp : p_ab.length = a_to_w.length + w_to_m.length + m_to_b.length := by
      have h1 : p_ab = (a_to_w.append w_to_m).append m_to_b := by
        rw [SimpleGraph.Walk.take_spec, SimpleGraph.Walk.take_spec]
      calc p_ab.length = ((a_to_w.append w_to_m).append m_to_b).length := by rw [← h1]
        _ = a_to_w.length + w_to_m.length + m_to_b.length := by
          simp only [SimpleGraph.Walk.length_append]
    have ha_eq : a_to_w = r_aw := by
      refine eq_of_isPath_of_add_length_lt_egirth
        ((hp_ab.takeUntil hm).takeUntil hw1) (hq_a.reverse.takeUntil hw_a) ?_
      have hle1 : a_to_w.length ≤ 2 * r := by omega
      have hle2 : r_aw.length ≤ r := by omega
      exact lt_of_le_of_lt (Nat.cast_le.mpr (by omega : a_to_w.length + r_aw.length ≤ 6 * r))
        (by simpa [Nat.cast_mul] using hgirth)
    have hs_wb_len : s_wb.length = w_to_m.length + m_to_b.length := by
      have hp_len1 : p_ab.length = r_aw.length + s_wb.length := by
        rw [← hp_eq, SimpleGraph.Walk.length_append]
      have ha_len : a_to_w.length = r_aw.length := congrArg SimpleGraph.Walk.length ha_eq
      omega
    have hm_b_dist : (m_to_b.length : ℕ∞) = G.edist m b := by
      have hsub : m_to_b.IsSubwalk p_ab := SimpleGraph.Walk.isSubwalk_dropUntil p_ab hm
      have hdist : m_to_b.length = G.dist m b :=
        SimpleGraph.length_eq_dist_of_subwalk hp_dist hsub
      rw [hdist, m_to_b.reachable.coe_dist_eq_edist]
    calc G.edist v c
      _ ≤ G.edist v w + G.edist w c := G.edist_triangle
      _ ≤ G.edist v w + (G.edist w m + G.edist m c) := add_le_add le_rfl G.edist_triangle
      _ ≤ (s_vw.length : ℕ∞) + ((w_to_m.length : ℕ∞) + G.edist m b) :=
        add_le_add s_vw.edist_le (add_le_add w_to_m.edist_le hmcb)
      _ = ((s_vw.length + s_wb.length : ℕ) : ℕ∞) := by
        rw [← hm_b_dist]
        exact_mod_cast (by omega : s_vw.length + (w_to_m.length + m_to_b.length) =
          s_vw.length + s_wb.length)
      _ ≤ (r : ℕ∞) := Nat.cast_le.mpr (by omega)
  · set a_to_m : G.Walk a m := p_ab.takeUntil m hm
    set m_to_w : G.Walk m w := (p_ab.dropUntil m hm).takeUntil w hw2
    set w_to_b : G.Walk w b := (p_ab.dropUntil m hm).dropUntil w hw2
    have hp_decomp : p_ab.length = a_to_m.length + m_to_w.length + w_to_b.length := by
      have h1 : p_ab = a_to_m.append (m_to_w.append w_to_b) := by
        rw [SimpleGraph.Walk.take_spec, SimpleGraph.Walk.take_spec]
      calc p_ab.length = (a_to_m.append (m_to_w.append w_to_b)).length := by rw [← h1]
        _ = a_to_m.length + m_to_w.length + w_to_b.length := by
          simp only [SimpleGraph.Walk.length_append, add_assoc]
    have hb_eq : w_to_b = s_wb := by
      refine eq_of_isPath_of_add_length_lt_egirth
        ((hp_ab.dropUntil hm).dropUntil hw2) (hq_b.dropUntil hw_b) ?_
      have hle1 : w_to_b.length ≤ 2 * r := by omega
      have hle2 : s_wb.length ≤ r := by omega
      exact lt_of_le_of_lt (Nat.cast_le.mpr (by omega : w_to_b.length + s_wb.length ≤ 6 * r))
        (by simpa [Nat.cast_mul] using hgirth)
    have hr_aw_len : r_aw.length = a_to_m.length + m_to_w.length := by
      have hp_len1 : p_ab.length = r_aw.length + s_wb.length := by
        rw [← hp_eq, SimpleGraph.Walk.length_append]
      have hb_len : w_to_b.length = s_wb.length := congrArg SimpleGraph.Walk.length hb_eq
      omega
    have hm_a_dist : (a_to_m.length : ℕ∞) = G.edist m a := by
      have hsub : a_to_m.IsSubwalk p_ab := SimpleGraph.Walk.isSubwalk_takeUntil p_ab hm
      have hdist : a_to_m.length = G.dist a m :=
        SimpleGraph.length_eq_dist_of_subwalk hp_dist hsub
      rw [hdist, a_to_m.reachable.coe_dist_eq_edist, SimpleGraph.edist_comm]
    calc G.edist v c
      _ ≤ G.edist v w + G.edist w c := G.edist_triangle
      _ ≤ G.edist v w + (G.edist w m + G.edist m c) := add_le_add le_rfl G.edist_triangle
      _ ≤ (r_wv.length : ℕ∞) + ((m_to_w.length : ℕ∞) + G.edist m a) := by
        refine add_le_add (by simpa [SimpleGraph.edist_comm] using r_wv.edist_le) ?_
        exact add_le_add (by simpa [SimpleGraph.edist_comm] using m_to_w.edist_le) hmca
      _ = ((r_wv.length + r_aw.length : ℕ) : ℕ∞) := by
        rw [← hm_a_dist]
        exact_mod_cast (by omega : r_wv.length + (m_to_w.length + a_to_m.length) =
          r_wv.length + r_aw.length)
      _ ≤ (r : ℕ∞) := Nat.cast_le.mpr (by omega)

/-- The family of closed $r$-balls in any simple graph `G` with extended girth
`G.egirth > 6 * r` has Vapnik–Chervonenkis dimension at most `2`. -/
theorem hasVCDimLe_closedBallFamily_two {V : Type*} (G : SimpleGraph V) (r : ℕ)
    (hgirth : (6 * r : ℕ∞) < G.egirth) :
    ProbabilityTheory.HasVCDimLe (closedBallFamily G r) 2 := by
  classical
  intro S hS hshat
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hS
  have extract : ∀ {a b c : V}, a ∈ ({x, y, z} : Set V) → b ∈ ({x, y, z} : Set V) →
      c ∈ ({x, y, z} : Set V) → a ≠ c → b ≠ c →
      ∃ v : V, G.edist v a ≤ (r : ℕ∞) ∧ G.edist v b ≤ (r : ℕ∞) ∧
        ¬ G.edist v c ≤ (r : ℕ∞) := by
    intro a b c ha hb hc hac hbc
    have hsub : ({a, b} : Set V) ⊆ (({x, y, z} : Finset V) : Set V) := by
      intro t ht
      rcases ht with rfl | rfl <;> simpa using ‹_›
    obtain ⟨B, hBmem, hBinter⟩ := hshat hsub
    obtain ⟨v, rfl⟩ := mem_closedBallFamily_iff.mp hBmem
    have hva : G.edist v a ≤ (r : ℕ∞) := by
      have ha_in : a ∈ (({x, y, z} : Finset V) : Set V) ∩ {w : V | G.edist v w ≤ (r : ℕ∞)} := by
        rw [hBinter]; exact Set.mem_insert a {b}
      exact ha_in.2
    have hvb : G.edist v b ≤ (r : ℕ∞) := by
      have hb_in : b ∈ (({x, y, z} : Finset V) : Set V) ∩ {w : V | G.edist v w ≤ (r : ℕ∞)} := by
        rw [hBinter]; exact Set.mem_insert_of_mem a rfl
      exact hb_in.2
    refine ⟨v, hva, hvb, fun hvc ↦ ?_⟩
    have hc_in : c ∈ (({x, y, z} : Finset V) : Set V) ∩ {w : V | G.edist v w ≤ (r : ℕ∞)} :=
      ⟨by simpa using hc, hvc⟩
    rw [hBinter] at hc_in
    rcases hc_in with rfl | rfl
    · exact hac rfl
    · exact hbc rfl
  obtain ⟨v_xy, hvxy_x, hvxy_y, hvxy_z⟩ :=
    extract (by simp) (by simp) (by simp) hxz hyz
  obtain ⟨v_yz, hvyz_y, hvyz_z, hvyz_x⟩ :=
    extract (by simp) (by simp) (by simp) hxy.symm hxz.symm
  obtain ⟨v_zx, hvzx_z, hvzx_x, hvzx_y⟩ :=
    extract (by simp) (by simp) (by simp) hyz.symm hxy
  have pair_edist : ∀ {a b v : V}, G.edist v a ≤ (r : ℕ∞) → G.edist v b ≤ (r : ℕ∞) →
      G.edist a b ≤ ((2 * r : ℕ) : ℕ∞) := by
    intro a b v hva hvb
    calc G.edist a b ≤ G.edist a v + G.edist v b := G.edist_triangle
      _ = G.edist v a + G.edist v b := by rw [SimpleGraph.edist_comm]
      _ ≤ (r : ℕ∞) + (r : ℕ∞) := add_le_add hva hvb
      _ = ((2 * r : ℕ) : ℕ∞) := by rw [Nat.cast_mul, Nat.cast_ofNat, two_mul]
  obtain ⟨p_xy, hp_xy, hp_xy_dist, hp_xy_len⟩ :=
    exists_shortest_isPath_of_edist_le (pair_edist hvxy_x hvxy_y)
  obtain ⟨p_yz, hp_yz, hp_yz_dist, hp_yz_len⟩ :=
    exists_shortest_isPath_of_edist_le (pair_edist hvyz_y hvyz_z)
  obtain ⟨p_zx, hp_zx, hp_zx_dist, hp_zx_len⟩ :=
    exists_shortest_isPath_of_edist_le (pair_edist hvzx_z hvzx_x)
  obtain ⟨m, hm_xy, hm_yz, hfirst⟩ := exists_first_mem_support p_xy
    {u | u ∈ p_yz.support} (SimpleGraph.Walk.start_mem_support p_yz)
  have hpath_xz : ((p_xy.takeUntil m hm_xy).append (p_yz.dropUntil m hm_yz)).IsPath :=
    isPath_takeUntil_append_dropUntil hp_xy hp_yz hm_xy hm_yz hfirst
  have hxz_eq : (p_xy.takeUntil m hm_xy).append (p_yz.dropUntil m hm_yz) = p_zx.reverse := by
    refine eq_of_isPath_of_add_length_lt_egirth hpath_xz hp_zx.reverse ?_
    have hlen1 : ((p_xy.takeUntil m hm_xy).append (p_yz.dropUntil m hm_yz)).length ≤ 4 * r := by
      rw [SimpleGraph.Walk.length_append]
      have h1 := p_xy.length_takeUntil_le_length hm_xy
      have h2 := p_yz.length_dropUntil_le_length hm_yz
      omega
    have hlen2 : p_zx.reverse.length ≤ 2 * r := by simpa using hp_zx_len
    exact lt_of_le_of_lt (Nat.cast_le.mpr (by omega : _ ≤ 6 * r))
      (by simpa [Nat.cast_mul] using hgirth)
  have hm_zx : m ∈ p_zx.support := by
    have hm_rev : m ∈ p_zx.reverse.support := by
      rw [← hxz_eq, SimpleGraph.Walk.mem_support_append_iff]
      exact Or.inl (SimpleGraph.Walk.end_mem_support _)
    simpa using hm_rev
  have hmin : (G.edist m z ≤ G.edist m x ∧ G.edist m z ≤ G.edist m y) ∨
      (G.edist m x ≤ G.edist m y ∧ G.edist m x ≤ G.edist m z) ∨
      (G.edist m y ≤ G.edist m z ∧ G.edist m y ≤ G.edist m x) := by
    rcases le_total (G.edist m z) (G.edist m x) with hzx | hxz_le
    · rcases le_total (G.edist m z) (G.edist m y) with hzy | hyz_le
      · exact Or.inl ⟨hzx, hzy⟩
      · exact Or.inr (Or.inr ⟨hyz_le, hyz_le.trans hzx⟩)
    · rcases le_total (G.edist m x) (G.edist m y) with hxy_le | hyx_le
      · exact Or.inr (Or.inl ⟨hxy_le, hxz_le⟩)
      · exact Or.inr (Or.inr ⟨hyx_le.trans hxz_le, hyx_le⟩)
  rcases hmin with ⟨hmzx, hmzy⟩ | ⟨hmxy, hmxz⟩ | ⟨hmyz, hmyx⟩
  · exact hvxy_z (edist_le_r_of_median hgirth p_xy hp_xy hp_xy_len hp_xy_dist hm_xy
      hmzx hmzy hvxy_x hvxy_y)
  · exact hvyz_x (edist_le_r_of_median hgirth p_yz hp_yz hp_yz_len hp_yz_dist hm_yz
      hmxy hmxz hvyz_y hvyz_z)
  · exact hvzx_y (edist_le_r_of_median hgirth p_zx hp_zx hp_zx_len hp_zx_dist hm_zx
      hmyz hmyx hvzx_z hvzx_x)

end ClosedBallFamily

end Papers.arxiv_2307_01328

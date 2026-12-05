module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nemanja Draganić, Abhishek Methuku, David
   Munhá Correia, Benny Sudakov, "Cycles with many chords", arXiv:2306.09157,
   https://arxiv.org/abs/2306.09157, DOI: https://doi.org/10.1002/rsa.21207. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_09157.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2306_09157.AlmostRegularExpander
import Papers.arxiv_2306_09157.RandomWalkMixing
import Papers.arxiv_2306_09157.WalkIntersectionAndChords
import Papers.arxiv_2306_09157.SelfAvoidingWalks

/-!
# Main Theorem: Cycles with Many Chords (Section 3.5 and Theorem 1.1)

This module proves Theorem 1.1 (`thm_main`) of Draganić–Methuku–Munhá Correia–Sudakov (2024),
*Cycles with many chords* (`arXiv:2306.09157`), combining the almost-regular expander extraction
(`lemma_findingalmostregexpander`), bipartite random-walk mixing (`mixing_time_of_expander`),
many edges between sampled walk segments (`lemma_many_edges_segments`), and the self-avoiding
random-walk lower bound (`thm_self_avoiding`), using only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2306_09157

open Finset SimpleGraph

section CycleHelpers

variable {V : Type*}

/-- Build the graph walk following trajectory `w` from index `a` to index `a + d`. -/
private def walkSlice (G : SimpleGraph V) {t : ℕ} (w : Fin (t + 1) → V)
    (hadj : ∀ j : Fin t, G.Adj (w j.castSucc) (w j.succ)) (a : ℕ) :
    ∀ (d : ℕ) (_ : a + d ≤ t), G.Walk (w ⟨a, by omega⟩) (w ⟨a + d, by omega⟩)
  | 0, _ => SimpleGraph.Walk.nil
  | d + 1, hd =>
    (walkSlice G w hadj a d (by omega)).concat (hadj ⟨a + d, by omega⟩)

private theorem walkSlice_length (G : SimpleGraph V) {t : ℕ} (w : Fin (t + 1) → V)
    (hadj : ∀ j : Fin t, G.Adj (w j.castSucc) (w j.succ)) (a d : ℕ) (hd : a + d ≤ t) :
    (walkSlice G w hadj a d hd).length = d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp [walkSlice, SimpleGraph.Walk.length_concat, ih (by omega)]

private theorem mem_walkSlice_support (G : SimpleGraph V) {t : ℕ} (w : Fin (t + 1) → V)
    (hadj : ∀ j : Fin t, G.Adj (w j.castSucc) (w j.succ)) (a d : ℕ) (hd : a + d ≤ t) (v : V) :
    v ∈ (walkSlice G w hadj a d hd).support ↔
      ∃ p : ℕ, ∃ _ : p ≤ d, v = w ⟨a + p, by omega⟩ := by
  induction d with
  | zero =>
    simp only [walkSlice, SimpleGraph.Walk.support_nil, List.mem_singleton]
    constructor
    · intro hv; exact ⟨0, le_rfl, hv⟩
    · rintro ⟨p, hp, rfl⟩
      have hp0 : p = 0 := Nat.eq_zero_of_le_zero hp
      subst hp0; rfl
  | succ d ih =>
    simp only [walkSlice, SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton]
    rw [ih (by omega)]
    constructor
    · rintro (⟨p, hp, rfl⟩ | rfl)
      · exact ⟨p, by omega, rfl⟩
      · exact ⟨d + 1, le_rfl, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      by_cases hpd : p ≤ d
      · exact Or.inl ⟨p, hpd, rfl⟩
      · have hpeq : p = d + 1 := by omega
        subst hpeq
        exact Or.inr rfl

private theorem walkSlice_isPath (G : SimpleGraph V) {t : ℕ} (w : Fin (t + 1) → V)
    (hadj : ∀ j : Fin t, G.Adj (w j.castSucc) (w j.succ)) (hinj : Function.Injective w)
    (a d : ℕ) (hd : a + d ≤ t) :
    (walkSlice G w hadj a d hd).IsPath := by
  rw [SimpleGraph.Walk.isPath_def]
  induction d with
  | zero => simp [walkSlice]
  | succ d ih =>
    simp only [walkSlice, SimpleGraph.Walk.support_concat]
    rw [List.nodup_append]
    refine ⟨ih (by omega), List.nodup_singleton _, fun x hx y hy => ?_⟩
    rw [List.mem_singleton] at hy
    subst hy
    intro hxy
    subst hxy
    obtain ⟨p, hp, heq⟩ := (mem_walkSlice_support G w hadj a d (by omega) _).mp hx
    have hval := congrArg Fin.val (hinj heq)
    dsimp only at hval
    omega

private theorem mem_walkSlice_edges (G : SimpleGraph V) {t : ℕ} (w : Fin (t + 1) → V)
    (hadj : ∀ j : Fin t, G.Adj (w j.castSucc) (w j.succ)) (a d : ℕ) (hd : a + d ≤ t)
    (e : Sym2 V) :
    e ∈ (walkSlice G w hadj a d hd).edges →
      ∃ j : ℕ, ∃ _ : j < d, e = s(w ⟨a + j, by omega⟩, w ⟨a + j + 1, by omega⟩) := by
  induction d with
  | zero => simp [walkSlice]
  | succ d ih =>
    simp only [walkSlice, SimpleGraph.Walk.edges_concat, List.concat_eq_append,
      List.mem_append, List.mem_singleton]
    rintro (hmem | rfl)
    · obtain ⟨j, hj, rfl⟩ := ih (by omega) hmem
      exact ⟨j, by omega, rfl⟩
    · exact ⟨d, Nat.lt_succ_self d, rfl⟩

/-- Closing a self-avoiding trajectory `w` along a chord `(w a, w b)` (`a + 2 ≤ b`) yields a cycle
of length `b - a + 1` whose edges do not include any interior non-consecutive pair `(w p, w q)`. -/
private theorem exists_cycle_of_injective_walk (G : SimpleGraph V) {t : ℕ} (w : Fin (t + 1) → V)
    (hadj : ∀ j : Fin t, G.Adj (w j.castSucc) (w j.succ)) (hinj : Function.Injective w)
    {a b : ℕ} (hab : a + 2 ≤ b) (hb : b ≤ t)
    (hEdge : G.Adj (w ⟨a, by omega⟩) (w ⟨b, by omega⟩)) :
    ∃ (u : V) (c : G.Walk u u),
      c.IsCycle ∧
      c.length = b - a + 1 ∧
      (∀ p : ℕ, (hp : a ≤ p ∧ p ≤ b) → w ⟨p, by omega⟩ ∈ c.support) ∧
      (∀ p q : ℕ, (hp : a < p ∧ p < b) → (hq : a < q ∧ q < b) → p + 2 ≤ q →
        s(w ⟨p, by omega⟩, w ⟨q, by omega⟩) ∉ c.edges) := by
  set d : ℕ := b - a
  have had_eq : a + d = b := by omega
  have hd_ge2 : 2 ≤ d := by omega
  have hd_le : a + d ≤ t := by omega
  let p := walkSlice G w hadj a d hd_le
  have hba : G.Adj (w ⟨a + d, by omega⟩) (w ⟨a, by omega⟩) := by
    have hidx : (⟨a + d, by omega⟩ : Fin (t + 1)) = ⟨b, by omega⟩ := Fin.ext had_eq
    rw [hidx]
    exact G.adj_symm hEdge
  let c : G.Walk (w ⟨a + d, by omega⟩) (w ⟨a + d, by omega⟩) := SimpleGraph.Walk.cons hba p
  have hp_path : p.IsPath := walkSlice_isPath G w hadj hinj a d hd_le
  have hba_not_mem : s(w ⟨a + d, by omega⟩, w ⟨a, by omega⟩) ∉ p.edges := by
    intro hmem
    obtain ⟨j, hj, heq⟩ := mem_walkSlice_edges G w hadj a d hd_le _ hmem
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hv1 := congrArg Fin.val (hinj h1)
      have hv2 := congrArg Fin.val (hinj h2)
      dsimp only at hv1 hv2
      omega
    · have hv1 := congrArg Fin.val (hinj h1)
      have hv2 := congrArg Fin.val (hinj h2)
      dsimp only at hv1 hv2
      omega
  refine ⟨w ⟨a + d, by omega⟩, c,
    SimpleGraph.Walk.cons_isCycle_iff p hba |>.mpr ⟨hp_path, hba_not_mem⟩, ?_, ?_, ?_⟩
  · simp [c, p, walkSlice_length]
  · intro r hr
    simp only [c, SimpleGraph.Walk.support_cons, List.mem_cons]
    right
    rw [mem_walkSlice_support]
    refine ⟨r - a, by omega, ?_⟩
    congr 1
    exact Fin.ext (by dsimp only; omega)
  · intro r q hr hq hrq hmem
    simp only [c, SimpleGraph.Walk.edges_cons, List.mem_cons] at hmem
    rcases hmem with heq | hmem_p
    · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · have hv1 := congrArg Fin.val (hinj h1)
        dsimp only at hv1
        omega
      · have hv1 := congrArg Fin.val (hinj h1)
        dsimp only at hv1
        omega
    · obtain ⟨j, hj, heq⟩ := mem_walkSlice_edges G w hadj a d hd_le _ hmem_p
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hv1 := congrArg Fin.val (hinj h1)
        have hv2 := congrArg Fin.val (hinj h2)
        dsimp only at hv1 hv2
        omega
      · have hv1 := congrArg Fin.val (hinj h1)
        have hv2 := congrArg Fin.val (hinj h2)
        dsimp only at hv1 hv2
        omega

/-- Lifting a cycle and its chords from a subgraph `G'` on `S ⊆ V` to the host graph `G`. -/
private theorem lift_cycle_subgraph [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V}
    (G' : SimpleGraph S) [DecidableRel G'.Adj]
    (hsub : ∀ u v : S, G'.Adj u v → G.Adj u.1 v.1)
    {u : S} (c : G'.Walk u u) (hc : c.IsCycle) :
    ∃ (uG : V) (cG : G.Walk uG uG),
      cG.IsCycle ∧ cG.length = c.length ∧ (cycleChords G' c).card ≤ (cycleChords G cG).card := by
  let f : G' →g G := ⟨Subtype.val, fun {x y} hxy => hsub x y hxy⟩
  let cG : G.Walk u.1 u.1 := c.map f
  have hcG_len : cG.length = c.length := SimpleGraph.Walk.length_map f c
  have hcG_cycle : cG.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_def]
    refine ⟨?_, ?_, ?_⟩
    · rw [SimpleGraph.Walk.isTrail_def, SimpleGraph.Walk.edges_map]
      exact hc.isTrail.edges_nodup.map (Sym2.map.injective Subtype.val_injective)
    · intro hnil
      have hlen0 : cG.length = 0 := by rw [hnil]; rfl
      have h3 := hc.three_le_length
      omega
    · have htail : cG.support.tail = c.support.tail.map Subtype.val := by
        rw [SimpleGraph.Walk.support_map, List.map_tail]
        rfl
      rw [htail]
      exact hc.support_nodup.map Subtype.val_injective
  refine ⟨u.1, cG, hcG_cycle, hcG_len, ?_⟩
  refine Finset.card_le_card_of_injOn (Sym2.map Subtype.val) ?_ ?_
  · intro e he
    simp only [Finset.mem_coe, cycleChords_def, Finset.mem_filter,
      SimpleGraph.mem_edgeFinset] at he ⊢
    obtain ⟨hedge, hsupp, hnot_edge⟩ := he
    refine ⟨?_, ?_, ?_⟩
    · refine Sym2.ind (fun x y hxy => ?_) e hedge
      exact hsub x y hxy
    · intro z hz
      obtain ⟨x, hxe, rfl⟩ := Sym2.mem_map.mp hz
      rw [SimpleGraph.Walk.support_map]
      exact List.mem_map.mpr ⟨x, hsupp x hxe, rfl⟩
    · intro hmem
      rw [SimpleGraph.Walk.edges_map] at hmem
      obtain ⟨e', he'c, he'eq⟩ := List.mem_map.mp hmem
      have : e' = e := Sym2.map.injective Subtype.val_injective he'eq
      exact hnot_edge (this ▸ he'c)
  · intro e₁ _ e₂ _ heq
    exact Sym2.map.injective Subtype.val_injective heq

end CycleHelpers

section AnalyticAndProbHelpers

variable {V : Type*}

private theorem ten_pow_le_ten_pow {a b : ℕ} (h : a ≤ b) :
    (10 : ℝ) ^ a ≤ (10 : ℝ) ^ b :=
  pow_le_pow_right₀ (by norm_num) h

private theorem log_le_four_mul_sqrt_sqrt {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 4 * Real.sqrt (Real.sqrt x) := by
  set y : ℝ := Real.sqrt (Real.sqrt x)
  have hy_pos : 0 < y := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hx)
  have hy4 : y ^ 4 = x := by
    calc y ^ 4 = (y ^ 2) ^ 2 := by ring
      _ = (Real.sqrt x) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg x)]
      _ = x := Real.sq_sqrt hx.le
  have hlog : Real.log x = 4 * Real.log y := by
    rw [← hy4, Real.log_pow]
    norm_num
  have hle : Real.log y ≤ y := by
    linarith [Real.log_le_sub_one_of_pos hy_pos]
  linarith

private theorem log_cube_le_div {x : ℝ} (hx : (10 : ℝ) ^ 500 ≤ x) :
    (Real.log x) ^ 3 ≤ x / (10 : ℝ) ^ 120 := by
  have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hx_ge1 : (1 : ℝ) ≤ x := le_trans (one_le_pow₀ (by norm_num)) hx
  set y : ℝ := Real.sqrt (Real.sqrt x)
  have hsq1 : (10 : ℝ) ^ 250 ≤ Real.sqrt x := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [← pow_mul]
    exact hx
  have hy_ge : (10 : ℝ) ^ 125 ≤ y := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [← pow_mul]
    exact hsq1
  have hy4 : y ^ 4 = x := by
    calc y ^ 4 = (y ^ 2) ^ 2 := by ring
      _ = (Real.sqrt x) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg x)]
      _ = x := Real.sq_sqrt hx_pos.le
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx_ge1
  have hlog_le : Real.log x ≤ 4 * y := log_le_four_mul_sqrt_sqrt hx_pos
  have hcube : (Real.log x) ^ 3 ≤ 64 * y ^ 3 := by
    calc (Real.log x) ^ 3 ≤ (4 * y) ^ 3 := pow_le_pow_left₀ hlog_nn hlog_le 3
      _ = 64 * y ^ 3 := by ring
  rw [le_div_iff₀ (by positivity)]
  have h64 : (64 : ℝ) * (10 : ℝ) ^ 120 ≤ (10 : ℝ) ^ 125 := by
    calc (64 : ℝ) * (10 : ℝ) ^ 120 ≤ (10 : ℝ) ^ 5 * (10 : ℝ) ^ 120 :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = (10 : ℝ) ^ 125 := by rw [← pow_add]
  have hy3_nn : 0 ≤ y ^ 3 := by positivity
  calc (Real.log x) ^ 3 * (10 : ℝ) ^ 120
      ≤ (64 * y ^ 3) * (10 : ℝ) ^ 120 := mul_le_mul_of_nonneg_right hcube (by positivity)
    _ = ((64 : ℝ) * (10 : ℝ) ^ 120) * y ^ 3 := by ring
    _ ≤ (10 : ℝ) ^ 125 * y ^ 3 := mul_le_mul_of_nonneg_right h64 hy3_nn
    _ ≤ y * y ^ 3 := mul_le_mul_of_nonneg_right hy_ge hy3_nn
    _ = y ^ 4 := by ring
    _ = x := hy4

private theorem walkWeight_pos_adj [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v₀ : V} {t : ℕ} {w : Fin (t + 1) → V}
    (hw : 0 < walkWeight G v₀ w) :
    ∀ i : Fin t, G.Adj (w i.castSucc) (w i.succ) := by
  rw [walkWeight_def] at hw
  intro i
  by_contra hnadj
  have hprod0 : ∏ j : Fin t, walkMatrix G (w j.castSucc) (w j.succ) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (by simp [walkMatrix_apply, hnadj])
  rw [hprod0, mul_zero] at hw
  exact lt_irrefl 0 hw

private theorem rwProb_and3_ge [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v₀ : V) (t : ℕ)
    (P Q R : (Fin (t + 1) → V) → Prop) :
    rwProb G v₀ t P - rwProb G v₀ t (fun w => ¬ Q w) - rwProb G v₀ t (fun w => ¬ R w) ≤
      rwProb G v₀ t (fun w => P w ∧ Q w ∧ R w) := by
  classical
  rw [rwProb_def, rwProb_def, rwProb_def, rwProb_def,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun w _ => ?_
  have hw := walkWeight_nonneg G v₀ w
  by_cases hP : P w <;> by_cases hQ : Q w <;> by_cases hR : R w <;>
    simp [hP, hQ, hR] <;> linarith

private theorem exists_walk_of_rwProb_pos [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v₀ : V} {t : ℕ}
    {P : (Fin (t + 1) → V) → Prop} (hpos : 0 < rwProb G v₀ t P) :
    ∃ w : Fin (t + 1) → V, 0 < walkWeight G v₀ w ∧ P w := by
  classical
  rw [rwProb_def] at hpos
  by_contra hall
  push Not at hall
  have hle : (∑ w : Fin (t + 1) → V, if P w then walkWeight G v₀ w else 0) ≤ 0 := by
    refine Finset.sum_nonpos fun w _ => ?_
    by_cases hP : P w
    · simp only [hP, ↓reduceIte]
      by_contra hgt
      push Not at hgt
      exact hall w hgt hP
    · simp [hP]
  linarith

end AnalyticAndProbHelpers

section MainTheorem

variable {V : Type*}

/-- Parameter inequalities for the probabilistic union bound in Section 3.5. -/
private theorem param_bounds {L n' d' : ℝ} {k : ℕ}
    (hL : (10 : ℝ) ^ 500 ≤ L)
    (hlog_le : Real.log n' ≤ L)
    (hlog_ge1 : 1 ≤ Real.log n')
    (hd'_lb : L ^ 7 / (10 : ℝ) ^ 5 ≤ d')
    (hd'_le_n' : d' ≤ n')
    (hk_ub : (k : ℝ) ≤ 2 * (10 : ℝ) ^ 10 * L ^ 2 * Real.log n') :
    (10 : ℝ) ^ 100 * (k : ℝ) ^ 2 ≤ d' ∧
    (10 : ℝ) ^ 100 * (k : ℝ) ^ 2 * Real.log n' ≤ n' := by
  have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) hL
  have hk_nn : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  have hk_L3 : (k : ℝ) ≤ 2 * (10 : ℝ) ^ 10 * L ^ 3 := by
    calc (k : ℝ) ≤ 2 * (10 : ℝ) ^ 10 * L ^ 2 * Real.log n' := hk_ub
      _ ≤ 2 * (10 : ℝ) ^ 10 * L ^ 2 * L :=
          mul_le_mul_of_nonneg_left hlog_le (by positivity)
      _ = 2 * (10 : ℝ) ^ 10 * L ^ 3 := by ring
  have hk2_L6 : (k : ℝ) ^ 2 ≤ 4 * (10 : ℝ) ^ 20 * L ^ 6 := by
    calc (k : ℝ) ^ 2 ≤ (2 * (10 : ℝ) ^ 10 * L ^ 3) ^ 2 :=
          pow_le_pow_left₀ hk_nn hk_L3 2
      _ = 4 * (10 : ℝ) ^ 20 * L ^ 6 := by ring
  have hn'_lb : L ^ 7 / (10 : ℝ) ^ 5 ≤ n' := hd'_lb.trans hd'_le_n'
  have hn'_pos : 0 < n' := lt_of_lt_of_le (by positivity) hn'_lb
  have h4_le_126 : 4 * (10 : ℝ) ^ 125 ≤ (10 : ℝ) ^ 500 := by
    calc 4 * (10 : ℝ) ^ 125 ≤ (10 : ℝ) * (10 : ℝ) ^ 125 :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = (10 : ℝ) ^ 126 := by rw [← pow_succ']
      _ ≤ (10 : ℝ) ^ 500 := ten_pow_le_ten_pow (by omega)
  refine ⟨?_, ?_⟩
  · have h4L : 4 * (10 : ℝ) ^ 125 ≤ L := h4_le_126.trans hL
    have hL6_nn : 0 ≤ L ^ 6 := by positivity
    calc (10 : ℝ) ^ 100 * (k : ℝ) ^ 2
        ≤ (10 : ℝ) ^ 100 * (4 * (10 : ℝ) ^ 20 * L ^ 6) :=
          mul_le_mul_of_nonneg_left hk2_L6 (by positivity)
      _ = (4 * (10 : ℝ) ^ 125 * L ^ 6) / (10 : ℝ) ^ 5 := by ring
      _ ≤ (L * L ^ 6) / (10 : ℝ) ^ 5 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h4L hL6_nn) (by positivity)
      _ = L ^ 7 / (10 : ℝ) ^ 5 := by ring
      _ ≤ d' := hd'_lb
  · by_cases hcase : L ^ 8 ≤ n'
    · have h4L : 4 * (10 : ℝ) ^ 120 ≤ L :=
        le_trans (mul_le_mul_of_nonneg_left (ten_pow_le_ten_pow (by omega)) (by norm_num))
          (h4_le_126.trans hL)
      have hL7_nn : 0 ≤ L ^ 7 := by positivity
      calc (10 : ℝ) ^ 100 * (k : ℝ) ^ 2 * Real.log n'
          ≤ (10 : ℝ) ^ 100 * (4 * (10 : ℝ) ^ 20 * L ^ 6) * L :=
            mul_le_mul (mul_le_mul_of_nonneg_left hk2_L6 (by positivity)) hlog_le
              (by linarith only [hlog_ge1]) (by positivity)
        _ = (4 * (10 : ℝ) ^ 120) * L ^ 7 := by ring
        _ ≤ L * L ^ 7 := mul_le_mul_of_nonneg_right h4L hL7_nn
        _ = L ^ 8 := by ring
        _ ≤ n' := hcase
    · push Not at hcase
      have hlog_n'_le : Real.log n' ≤ 8 * Real.log L := by
        have h1 := Real.log_le_log hn'_pos hcase.le
        rwa [Real.log_pow, Nat.cast_ofNat] at h1
      have hlog_n'_cube : (Real.log n') ^ 3 ≤ 512 * (L / (10 : ℝ) ^ 120) := by
        calc (Real.log n') ^ 3
            ≤ (8 * Real.log L) ^ 3 := pow_le_pow_left₀ (by linarith only [hlog_ge1]) hlog_n'_le 3
          _ = 512 * (Real.log L) ^ 3 := by ring
          _ ≤ 512 * (L / (10 : ℝ) ^ 120) :=
              mul_le_mul_of_nonneg_left (log_cube_le_div hL) (by norm_num)
      have hk2_log : (k : ℝ) ^ 2 * Real.log n' ≤
          4 * (10 : ℝ) ^ 20 * L ^ 4 * (Real.log n') ^ 3 := by
        have hk2 : (k : ℝ) ^ 2 ≤ (2 * (10 : ℝ) ^ 10 * L ^ 2 * Real.log n') ^ 2 :=
          pow_le_pow_left₀ hk_nn hk_ub 2
        calc (k : ℝ) ^ 2 * Real.log n'
            ≤ (2 * (10 : ℝ) ^ 10 * L ^ 2 * Real.log n') ^ 2 * Real.log n' :=
              mul_le_mul_of_nonneg_right hk2 (by linarith only [hlog_ge1])
          _ = 4 * (10 : ℝ) ^ 20 * L ^ 4 * (Real.log n') ^ 3 := by ring
      have h2048 : (2048 : ℝ) * (10 : ℝ) ^ 5 ≤ L ^ 2 := by
        calc (2048 : ℝ) * (10 : ℝ) ^ 5 ≤ (10 : ℝ) ^ 10 := by norm_num
          _ ≤ (10 : ℝ) ^ 1000 := ten_pow_le_ten_pow (by omega)
          _ = ((10 : ℝ) ^ 500) ^ 2 := pow_mul (10 : ℝ) 500 2
          _ ≤ L ^ 2 := pow_le_pow_left₀ (by positivity) hL 2
      have hL5_nn : 0 ≤ L ^ 5 := by positivity
      calc (10 : ℝ) ^ 100 * (k : ℝ) ^ 2 * Real.log n'
          = (10 : ℝ) ^ 100 * ((k : ℝ) ^ 2 * Real.log n') := by ring
        _ ≤ (10 : ℝ) ^ 100 * (4 * (10 : ℝ) ^ 20 * L ^ 4 * (Real.log n') ^ 3) :=
            mul_le_mul_of_nonneg_left hk2_log (by positivity)
        _ ≤ (10 : ℝ) ^ 100 * (4 * (10 : ℝ) ^ 20 * L ^ 4 * (512 * (L / (10 : ℝ) ^ 120))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hlog_n'_cube (by positivity)) (by positivity)
        _ = ((2048 : ℝ) * (10 : ℝ) ^ 5 * L ^ 5) / (10 : ℝ) ^ 5 := by ring
        _ ≤ (L ^ 2 * L ^ 5) / (10 : ℝ) ^ 5 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h2048 hL5_nn) (by positivity)
        _ = L ^ 7 / (10 : ℝ) ^ 5 := by ring
        _ ≤ n' := hn'_lb

/-- Deterministic extraction of a cycle with at least `c.length` chords from a trajectory `w`
satisfying the three events `E₁`, `E₂`, and `E₃` of Section 3.5. -/
private theorem cycle_chords_of_good_walk [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v₀ : V} {k t m₀ : ℕ}
    (hk : 2 ≤ k) (ht : 100 * k ≤ t) (hm₀ : m₀ * oddStep k ≤ t / 5)
    {w : Fin (t + 1) → V} (hw_pos : 0 < walkWeight G v₀ w) (hsa : IsSelfAvoiding w)
    (hE₂ : 0 < (edgesBetween G
      (sampledWalkVertices k (m₀ * oddStep k) (walkSegment 0 (m₀ * oddStep k) (by omega) w))
      (sampledWalkVertices k (m₀ * oddStep k)
        (walkSegment (3 * t / 4) (m₀ * oddStep k) (by omega) w))).card)
    (hE₃ : ∀ i : Fin k, (2 * (t : ℝ) / (k : ℝ)) <
      ((edgesBetween G
        (sampledWalkVertices k (m₀ * oddStep k)
          (walkSegment (t / 4 + i.1 + 1) (m₀ * oddStep k) (by omega) w))
        (sampledWalkVertices k (m₀ * oddStep k)
          (walkSegment (t / 4 + i.1 + 1 + m₀ * oddStep k)
            (m₀ * oddStep k) (by omega) w))).card : ℝ)) :
    ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ c.length ≤ (cycleChords G c).card := by
  have hk'_ge : k ≤ oddStep k := le_oddStep k
  have hk'_ge2 : 2 ≤ oddStep k := le_trans hk hk'_ge
  have hk'_pos : 0 < oddStep k := oddStep_pos k
  have hL₀_div : (m₀ * oddStep k) / oddStep k = m₀ := Nat.mul_div_cancel m₀ hk'_pos
  have hadj := walkWeight_pos_adj G hw_pos
  have hinj : Function.Injective w := (isSelfAvoiding_iff w).mp hsa
  -- Extract the closing edge `(w a, w b)` from `E₂`.
  obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp hE₂
  rw [edgesBetween_def, Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he₀
  obtain ⟨he₀_adj, u₀, hu₀, v₁, hv₁, he₀_eq⟩ := he₀
  rw [sampledWalkVertices_def, Finset.mem_image] at hu₀ hv₁
  obtain ⟨⟨j₁, hj₁⟩, _, rfl⟩ := hu₀
  obtain ⟨⟨j₂, hj₂⟩, _, rfl⟩ := hv₁
  rw [Finset.mem_Icc, hL₀_div] at hj₁ hj₂
  simp only [walkSegment_apply, Nat.zero_add] at he₀_eq
  set a : ℕ := j₁ * oddStep k
  set b : ℕ := 3 * t / 4 + j₂ * oddStep k
  have ha_le : a ≤ t / 5 := (Nat.mul_le_mul_right (oddStep k) hj₁.2).trans hm₀
  have hb_gt : 3 * t / 4 < b := by
    have : 1 * oddStep k ≤ j₂ * oddStep k := Nat.mul_le_mul_right (oddStep k) hj₂.1
    omega
  have hb_le : b ≤ t := by
    have : j₂ * oddStep k ≤ m₀ * oddStep k := Nat.mul_le_mul_right (oddStep k) hj₂.2
    omega
  have he₀_adj' : G.Adj (w ⟨a, by omega⟩) (w ⟨b, by omega⟩) := by
    rw [he₀_eq] at he₀_adj
    exact he₀_adj
  obtain ⟨u, c, hc_cycle, hc_len, hc_supp, hc_not_edge⟩ :=
    exists_cycle_of_injective_walk G w hadj hinj (a := a) (b := b) (by omega) hb_le he₀_adj'
  -- Define the `k` pairwise-disjoint chord sets from `E₃`.
  let Eset : Fin k → Finset (Sym2 V) := fun i =>
    edgesBetween G
      (sampledWalkVertices k (m₀ * oddStep k)
        (walkSegment (t / 4 + i.1 + 1) (m₀ * oddStep k) (by omega) w))
      (sampledWalkVertices k (m₀ * oddStep k)
        (walkSegment (t / 4 + i.1 + 1 + m₀ * oddStep k) (m₀ * oddStep k) (by omega) w))
  have hmem_Eset : ∀ (i : Fin k) (e : Sym2 V), e ∈ Eset i →
      ∃ (p q : Fin (t + 1)) (j₁' j₂' : ℕ),
        1 ≤ j₁' ∧ j₁' ≤ m₀ ∧ 1 ≤ j₂' ∧ j₂' ≤ m₀ ∧
        p.1 = t / 4 + i.1 + 1 + j₁' * oddStep k ∧
        q.1 = t / 4 + i.1 + 1 + (m₀ + j₂') * oddStep k ∧
        e = s(w p, w q) := by
    intro i e he
    simp only [Eset, edgesBetween_def, Finset.mem_filter] at he
    obtain ⟨x, hx, y, hy, rfl⟩ := he.2
    rw [sampledWalkVertices_def, Finset.mem_image] at hx hy
    obtain ⟨⟨j₁', hj₁'⟩, _, rfl⟩ := hx
    obtain ⟨⟨j₂', hj₂'⟩, _, rfl⟩ := hy
    rw [Finset.mem_Icc, hL₀_div] at hj₁' hj₂'
    simp only [walkSegment_apply]
    refine ⟨_, _, j₁', j₂', hj₁'.1, hj₁'.2, hj₂'.1, hj₂'.2, rfl, ?_, rfl⟩
    dsimp only
    ring
  have hsub_chords : ∀ i : Fin k, Eset i ⊆ cycleChords G c := by
    intro i e he
    have he_G : e ∈ G.edgeFinset := by
      simp only [Eset, edgesBetween_def, Finset.mem_filter] at he
      exact he.1
    obtain ⟨p, q, j₁', j₂', hj₁'1, hj₁'2, hj₂'1, hj₂'2, hp_eq, hq_eq, rfl⟩ := hmem_Eset i e he
    have hj₁_le : j₁' * oddStep k ≤ m₀ * oddStep k := Nat.mul_le_mul_right (oddStep k) hj₁'2
    have hj₂_le : j₂' * oddStep k ≤ m₀ * oddStep k := Nat.mul_le_mul_right (oddStep k) hj₂'2
    have hj₂_ge : oddStep k ≤ j₂' * oddStep k := by
      simpa using Nat.mul_le_mul_right (oddStep k) hj₂'1
    have hadd_mul : (m₀ + j₂') * oddStep k = m₀ * oddStep k + j₂' * oddStep k :=
      Nat.add_mul m₀ j₂' (oddStep k)
    have hi_lt : i.1 < k := i.isLt
    have hp_gt : a < p.1 := by omega
    have hq_lt : q.1 < b := by omega
    have hpq : p.1 + 2 ≤ q.1 := by omega
    have hpf : w p = w ⟨p.1, p.isLt⟩ := rfl
    have hqf : w q = w ⟨q.1, q.isLt⟩ := rfl
    rw [cycleChords_def, Finset.mem_filter]
    refine ⟨he_G, ?_, ?_⟩
    · intro z hz
      rcases Sym2.mem_iff.mp hz with rfl | rfl
      · exact hc_supp p.1 ⟨by omega, by omega⟩
      · exact hc_supp q.1 ⟨by omega, by omega⟩
    · exact hc_not_edge p.1 q.1 ⟨hp_gt, by omega⟩ ⟨by omega, hq_lt⟩ hpq
  have hdisj : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint Eset := by
    intro i₁ _ i₂ _ hne
    refine Finset.disjoint_left.mpr fun e he₁ he₂ => hne ?_
    obtain ⟨p₁, q₁, j₁', j₂', _, _, _, _, hp₁, hq₁, he₁_eq⟩ := hmem_Eset i₁ e he₁
    obtain ⟨p₂, q₂, l₁', l₂', _, _, _, _, hp₂, hq₂, he₂_eq⟩ := hmem_Eset i₂ e he₂
    have heq : s(w p₁, w q₁) = s(w p₂, w q₂) := he₁_eq.symm.trans he₂_eq
    have hmod : ∀ (c₁ c₂ : ℕ),
        t / 4 + i₁.1 + 1 + c₁ * oddStep k = t / 4 + i₂.1 + 1 + c₂ * oddStep k → i₁ = i₂ := by
      intro c₁ c₂ hval
      have hsub_eq : i₁.1 + c₁ * oddStep k = i₂.1 + c₂ * oddStep k := by omega
      have hm := congrArg (· % oddStep k) hsub_eq
      rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (lt_of_lt_of_le i₁.isLt hk'_ge),
        Nat.mod_eq_of_lt (lt_of_lt_of_le i₂.isLt hk'_ge)] at hm
      exact Fin.ext hm
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hmod j₁' l₁' (by rw [← hp₁, ← hp₂, congrArg Fin.val (hinj h1)])
    · exact hmod j₁' (m₀ + l₂') (by rw [← hp₁, ← hq₂, congrArg Fin.val (hinj h1)])
  have hcard_ge : (Finset.univ.biUnion Eset).card ≤ (cycleChords G c).card :=
    Finset.card_le_card (Finset.biUnion_subset.mpr fun i _ => hsub_chords i)
  have hsum_gt : (2 * (t : ℝ)) ≤ ((cycleChords G c).card : ℝ) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    calc (2 * (t : ℝ))
        = (k : ℝ) * (2 * (t : ℝ) / (k : ℝ)) := by field_simp [hk_pos.ne']
      _ = ∑ _i : Fin k, (2 * (t : ℝ) / (k : ℝ)) := by simp
      _ ≤ ∑ i : Fin k, ((Eset i).card : ℝ) :=
          Finset.sum_le_sum fun i _ => (hE₃ i).le
      _ = ((Finset.univ.biUnion Eset).card : ℝ) := by
          rw [Finset.card_biUnion hdisj, Nat.cast_sum]
      _ ≤ ((cycleChords G c).card : ℝ) := by exact_mod_cast hcard_ge
  have hcard_nat : 2 * t ≤ (cycleChords G c).card := by exact_mod_cast hsum_gt
  refine ⟨u, c, hc_cycle, ?_⟩
  omega

/-- Probabilistic union bound on a `100`-almost-regular bipartite graph `G'` with mixing time `k`,
given the clean parameter inequalities `10¹⁰⁰ k² ≤ δ(G')` and `10¹⁰⁰ k² log n' ≤ n'`. -/
private theorem exists_cycle_many_chords_of_mixing [Fintype V] [DecidableEq V] [Nonempty V]
    (G' : SimpleGraph V) [DecidableRel G'.Adj] {X Y : Finset V} {k : ℕ}
    (hk_ge2 : 2 ≤ k) (hd'_ge_1e8 : 10 ^ 8 ≤ G'.minDegree)
    (hlog_ge1 : 1 ≤ Real.log (Fintype.card V : ℝ))
    (hreg' : IsKAlmostRegular G' 100) (hmix : HasMixingTime G' X Y k)
    (hd'_k2 : (10 : ℝ) ^ 100 * (k : ℝ) ^ 2 ≤ (G'.minDegree : ℝ))
    (hn'_k2log : (10 : ℝ) ^ 100 * (k : ℝ) ^ 2 * Real.log (Fintype.card V : ℝ) ≤
      (Fintype.card V : ℝ)) :
    ∃ (u : V) (c : G'.Walk u u), c.IsCycle ∧ c.length ≤ (cycleChords G' c).card := by
  set n' : ℕ := Fintype.card V
  set d' : ℕ := G'.minDegree
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hn'_pos : (0 : ℝ) < (n' : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hd'_posR : (0 : ℝ) < (d' : ℝ) := Nat.cast_pos.mpr (by omega)
  have hβ_pos : 0 < sawBeta := sawBeta_pos
  have hβ_eq : sawBeta = (10 : ℝ) ^ (-28 : ℤ) := sawBeta_def
  have hd'_saw : 10 ^ 3 * (k : ℝ) ^ 2 / sawBeta ≤ (d' : ℝ) := by
    rw [hβ_eq, div_le_iff₀ (by positivity)]
    have hpow : (10 : ℝ) ^ 100 * (10 : ℝ) ^ (-28 : ℤ) = (10 : ℝ) ^ 72 := by norm_num
    have h372 : (10 : ℝ) ^ 3 ≤ (10 : ℝ) ^ 72 := by norm_num
    have hmul := mul_le_mul_of_nonneg_right hd'_k2
      (by positivity : (0 : ℝ) ≤ (10 : ℝ) ^ (-28 : ℤ))
    have hrew : (10 : ℝ) ^ 100 * (k : ℝ) ^ 2 * (10 : ℝ) ^ (-28 : ℤ) =
        (10 : ℝ) ^ 72 * (k : ℝ) ^ 2 := by
      calc (10 : ℝ) ^ 100 * (k : ℝ) ^ 2 * (10 : ℝ) ^ (-28 : ℤ)
          = ((10 : ℝ) ^ 100 * (10 : ℝ) ^ (-28 : ℤ)) * (k : ℝ) ^ 2 := by ring
        _ = (10 : ℝ) ^ 72 * (k : ℝ) ^ 2 := by rw [hpow]
    nlinarith [sq_nonneg (k : ℝ)]
  -- Choose walk length `t` and segment length `L₀`.
  let tReal : ℝ := sawBeta ^ 2 * (n' : ℝ) / (10 ^ 6 * (k : ℝ))
  set t : ℕ := Nat.floor tReal
  have htReal_eq : tReal = (n' : ℝ) / ((10 : ℝ) ^ 62 * (k : ℝ)) := by
    dsimp [tReal]
    rw [hβ_eq]
    have hpow : ((10 : ℝ) ^ (-28 : ℤ)) ^ 2 = (10 : ℝ) ^ (-56 : ℤ) := by norm_num
    rw [hpow]
    field_simp [hk_pos.ne']
  have htReal_lb : (10 : ℝ) ^ 38 * (k : ℝ) * Real.log (n' : ℝ) ≤ tReal := by
    rw [htReal_eq, le_div_iff₀ (by positivity)]
    have hrew : (10 : ℝ) ^ 38 * (k : ℝ) * Real.log (n' : ℝ) * ((10 : ℝ) ^ 62 * (k : ℝ)) =
        (10 : ℝ) ^ 100 * (k : ℝ) ^ 2 * Real.log (n' : ℝ) := by ring
    linarith
  have htReal_nn : 0 ≤ tReal := by dsimp [tReal]; positivity
  have ht_le_tReal : (t : ℝ) ≤ tReal := Nat.floor_le htReal_nn
  have htReal_lt_t1 : tReal - 1 < (t : ℝ) := Nat.sub_one_lt_floor tReal
  have hklog_ge1 : 1 ≤ (k : ℝ) * Real.log (n' : ℝ) := by nlinarith
  have ht_lb_log : (10 : ℝ) ^ 37 * (k : ℝ) * Real.log (n' : ℝ) ≤ (t : ℝ) := by linarith
  have htReal_le_11_10 : tReal ≤ (11 / 10 : ℝ) * (t : ℝ) := by linarith
  have ht_ge_n' : (n' : ℝ) / (2 * (10 : ℝ) ^ 62 * (k : ℝ)) ≤ (t : ℝ) := by
    rw [htReal_eq] at htReal_le_11_10
    have hnn : 0 ≤ (n' : ℝ) / ((10 : ℝ) ^ 62 * (k : ℝ)) := by positivity
    calc (n' : ℝ) / (2 * (10 : ℝ) ^ 62 * (k : ℝ))
        = (1 / 2) * ((n' : ℝ) / ((10 : ℝ) ^ 62 * (k : ℝ))) := by ring
      _ ≤ (10 / 11) * ((n' : ℝ) / ((10 : ℝ) ^ 62 * (k : ℝ))) :=
          mul_le_mul_of_nonneg_right (by norm_num) hnn
      _ ≤ (t : ℝ) := by linarith
  have ht_le_n' : t ≤ n' := by
    have hR : (t : ℝ) ≤ (n' : ℝ) := by
      refine ht_le_tReal.trans ?_
      rw [htReal_eq, div_le_iff₀ (by positivity)]
      nlinarith
    exact_mod_cast hR
  have h100k_le_t : 100 * k ≤ t := by
    have hR : ((100 * k : ℕ) : ℝ) ≤ (t : ℝ) := by
      push_cast
      nlinarith
    exact_mod_cast hR
  set m₀ : ℕ := (t / 5) / oddStep k
  set L₀ : ℕ := m₀ * oddStep k
  have hk'_le : oddStep k ≤ k + 1 := oddStep_le_succ k
  have hL₀_le_t5 : L₀ ≤ t / 5 := Nat.div_mul_le_self (t / 5) (oddStep k)
  have ht5_lt : t / 5 < L₀ + oddStep k := by
    have h : t / 5 < (m₀ + 1) * oddStep k := by
      simpa [m₀, Nat.mul_comm] using Nat.lt_mul_div_succ (t / 5) (oddStep_pos k)
    have heq : (m₀ + 1) * oddStep k = L₀ + oddStep k := by dsimp [L₀]; ring
    linarith
  have ht_le_6L₀ : t ≤ 6 * L₀ := by omega
  have hL₀_ge_t6 : (t : ℝ) / 6 ≤ (L₀ : ℝ) := by
    have hR : (t : ℝ) ≤ 6 * (L₀ : ℝ) := by exact_mod_cast ht_le_6L₀
    linarith
  have hL₀_hi : L₀ ≤ n' := by omega
  have hL₀_lo1 : 10 ^ 17 * (k : ℝ) * (n' : ℝ) / (d' : ℝ) ≤ (L₀ : ℝ) := by
    rw [div_le_iff₀ hd'_posR]
    have hL₀_ge_n' : (n' : ℝ) / (12 * (10 : ℝ) ^ 62 * (k : ℝ)) ≤ (L₀ : ℝ) := by
      have : (n' : ℝ) / (12 * (10 : ℝ) ^ 62 * (k : ℝ)) =
          ((n' : ℝ) / (2 * (10 : ℝ) ^ 62 * (k : ℝ))) / 6 := by ring
      linarith
    have hmul := mul_le_mul hL₀_ge_n' hd'_k2 (by positivity) (Nat.cast_nonneg L₀)
    have hrew : ((n' : ℝ) / (12 * (10 : ℝ) ^ 62 * (k : ℝ))) * ((10 : ℝ) ^ 100 * (k : ℝ) ^ 2) =
        ((10 : ℝ) ^ 38 / 12) * (k : ℝ) * (n' : ℝ) := by
      field_simp [hk_pos.ne']
    rw [hrew] at hmul
    have hcoeff : (10 : ℝ) ^ 17 ≤ (10 : ℝ) ^ 38 / 12 := by norm_num
    have hstep := mul_le_mul_of_nonneg_right hcoeff (by positivity : 0 ≤ (k : ℝ) * (n' : ℝ))
    linarith
  have hL₀_lo2 : 10 ^ 25 * (k : ℝ) * Real.log (n' : ℝ) ≤ (L₀ : ℝ) := by linarith
  -- Event 1: self-avoidance.
  let E₁ : (Fin (t + 1) → V) → Prop := IsSelfAvoiding
  have hE₁_prob : Real.exp (-(11 * sawBeta * (t : ℝ) / (k : ℝ))) ≤ rwProb G' v₀ t E₁ := by
    have hthm := thm_self_avoiding G' (by omega) hreg' hmix hd'_saw ht_le_tReal v₀
    refine (Real.exp_le_exp.mpr ?_).trans hthm
    have hrew : sawBeta ^ 3 * (n' : ℝ) / (10 ^ 5 * (k : ℝ) ^ 2) =
        (10 * sawBeta / (k : ℝ)) * tReal := by
      dsimp [tReal]; field_simp [hk_pos.ne']
    rw [hrew]
    have hmul := mul_le_mul_of_nonneg_left htReal_le_11_10
      (by positivity : 0 ≤ 10 * sawBeta / (k : ℝ))
    have h11 : (10 * sawBeta / (k : ℝ)) * ((11 / 10 : ℝ) * (t : ℝ)) =
        11 * sawBeta * (t : ℝ) / (k : ℝ) := by ring
    linarith
  -- Event 2: at least one edge between the prefix segment and suffix segment.
  let E₂ : (Fin (t + 1) → V) → Prop := fun w =>
    0 < (edgesBetween G'
      (sampledWalkVertices k L₀ (walkSegment 0 L₀ (by omega) w))
      (sampledWalkVertices k L₀ (walkSegment (3 * t / 4) L₀ (by omega) w))).card
  have hE₂_prob : rwProb G' v₀ t (fun w => ¬ E₂ w) ≤
      Real.exp (-((t : ℝ) / (10 ^ 25 * (k : ℝ)))) := by
    have hlem := lemma_many_edges_segments G' (by omega) hreg' hd'_ge_1e8 hmix
      (a := 0) (b := 3 * t / 4) (L := L₀) (t := t) (by omega) (by omega)
      hL₀_hi hL₀_lo1 hL₀_lo2 v₀
    have hmono : rwProb G' v₀ t (fun w => ¬ E₂ w) ≤
        rwProb G' v₀ t (fun w =>
          ((edgesBetween G'
            (sampledWalkVertices k L₀ (walkSegment 0 L₀ (by omega) w))
            (sampledWalkVertices k L₀ (walkSegment (3 * t / 4) L₀ (by omega) w))).card : ℝ) ≤
            ((L₀ : ℝ) ^ 2 * (d' : ℝ)) / (10 ^ 32 * (k : ℝ) ^ 2 * (n' : ℝ))) := by
      refine rwProb_mono G' v₀ t fun w hw => ?_
      have h0 : (edgesBetween G'
          (sampledWalkVertices k L₀ (walkSegment 0 L₀ (by omega) w))
          (sampledWalkVertices k L₀ (walkSegment (3 * t / 4) L₀ (by omega) w))).card = 0 := by
        dsimp [E₂] at hw; omega
      rw [h0, Nat.cast_zero]
      positivity
    refine (hmono.trans hlem).trans (Real.exp_le_exp.mpr ?_)
    have hdiv : (t : ℝ) / (10 ^ 25 * (k : ℝ)) ≤ (L₀ : ℝ) / (10 ^ 24 * (k : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : (t : ℝ) * (10 ^ 24 * (k : ℝ)) ≤ (6 * (L₀ : ℝ)) * (10 ^ 24 * (k : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have hL₀k_nn : 0 ≤ (L₀ : ℝ) * (k : ℝ) := by positivity
      linarith
    linarith
  -- Event 3: every shift `i : Fin k` produces more than `2 t / k` edges.
  let E₃ : (Fin (t + 1) → V) → Prop := fun w =>
    ∀ i : Fin k, (2 * (t : ℝ) / (k : ℝ)) <
      ((edgesBetween G'
        (sampledWalkVertices k L₀ (walkSegment (t / 4 + i.1 + 1) L₀ (by omega) w))
        (sampledWalkVertices k L₀
          (walkSegment (t / 4 + i.1 + 1 + L₀) L₀ (by omega) w))).card : ℝ)
  have hthresh : 2 * (t : ℝ) / (k : ℝ) ≤
      ((L₀ : ℝ) ^ 2 * (d' : ℝ)) / (10 ^ 32 * (k : ℝ) ^ 2 * (n' : ℝ)) := by
    rw [div_le_div_iff₀ hk_pos (by positivity)]
    have hL₀sq : (t : ℝ) ^ 2 / 36 ≤ (L₀ : ℝ) ^ 2 := by
      have h := pow_le_pow_left₀ (by positivity) hL₀_ge_t6 2
      linarith [show ((t : ℝ) / 6) ^ 2 = (t : ℝ) ^ 2 / 36 by ring]
    have htd'_lb : ((10 : ℝ) ^ 38 / 2) * (k : ℝ) * (n' : ℝ) ≤ (t : ℝ) * (d' : ℝ) := by
      have hmul := mul_le_mul ht_ge_n' hd'_k2 (by positivity) (Nat.cast_nonneg t)
      have hrew : ((n' : ℝ) / (2 * (10 : ℝ) ^ 62 * (k : ℝ))) * ((10 : ℝ) ^ 100 * (k : ℝ) ^ 2) =
          ((10 : ℝ) ^ 38 / 2) * (k : ℝ) * (n' : ℝ) := by
        field_simp [hk_pos.ne']
      linarith
    have hstep1 : ((t : ℝ) ^ 2 / 36) * (d' : ℝ) ≤ (L₀ : ℝ) ^ 2 * (d' : ℝ) :=
      mul_le_mul_of_nonneg_right hL₀sq (Nat.cast_nonneg d')
    have hstep2 : ((10 : ℝ) ^ 38 / 72) * (t : ℝ) * (k : ℝ) * (n' : ℝ) ≤
        ((t : ℝ) ^ 2 / 36) * (d' : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left htd'_lb (by positivity : 0 ≤ (t : ℝ) / 36)
      linarith
    have hstep3 := mul_le_mul_of_nonneg_right (hstep2.trans hstep1) hk_pos.le
    have hcoeff : (2 : ℝ) * (10 : ℝ) ^ 32 ≤ (10 : ℝ) ^ 38 / 72 := by norm_num
    have htkn_nn : 0 ≤ (t : ℝ) * (k : ℝ) ^ 2 * (n' : ℝ) := by positivity
    have hstep4 := mul_le_mul_of_nonneg_right hcoeff htkn_nn
    linarith
  have hE₃_prob : rwProb G' v₀ t (fun w => ¬ E₃ w) ≤
      Real.exp (-((t : ℝ) / (10 ^ 26 * (k : ℝ)))) := by
    have hnot : (fun w => ¬ E₃ w) = fun w => ∃ i ∈ (Finset.univ : Finset (Fin k)),
        ((edgesBetween G'
          (sampledWalkVertices k L₀ (walkSegment (t / 4 + i.1 + 1) L₀ (by omega) w))
          (sampledWalkVertices k L₀
            (walkSegment (t / 4 + i.1 + 1 + L₀) L₀ (by omega) w))).card : ℝ) ≤
          2 * (t : ℝ) / (k : ℝ) := by
      ext w
      simp [E₃]
    rw [hnot]
    have hper : ∀ i : Fin k,
        rwProb G' v₀ t (fun w =>
          ((edgesBetween G'
            (sampledWalkVertices k L₀ (walkSegment (t / 4 + i.1 + 1) L₀ (by omega) w))
            (sampledWalkVertices k L₀
              (walkSegment (t / 4 + i.1 + 1 + L₀) L₀ (by omega) w))).card : ℝ) ≤
            2 * (t : ℝ) / (k : ℝ)) ≤
          Real.exp (-((t : ℝ) / (6 * 10 ^ 24 * (k : ℝ)))) := fun i => by
      have hlem := lemma_many_edges_segments G' (by omega) hreg' hd'_ge_1e8 hmix
        (a := t / 4 + i.1 + 1) (b := t / 4 + i.1 + 1 + L₀) (L := L₀) (t := t)
        le_rfl (by have := i.isLt; omega) hL₀_hi hL₀_lo1 hL₀_lo2 v₀
      refine (rwProb_mono G' v₀ t fun w hw => hw.trans hthresh).trans
        (hlem.trans (Real.exp_le_exp.mpr ?_))
      have hdiv : (t : ℝ) / (6 * 10 ^ 24 * (k : ℝ)) ≤ (L₀ : ℝ) / (10 ^ 24 * (k : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : (t : ℝ) * (10 ^ 24 * (k : ℝ)) ≤ (6 * (L₀ : ℝ)) * (10 ^ 24 * (k : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        linarith
      linarith
    have hk_le_n' : (k : ℝ) ≤ (n' : ℝ) := by nlinarith
    have hlog_le_tk : Real.log (n' : ℝ) ≤ (t : ℝ) / (10 ^ 37 * (k : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    calc rwProb G' v₀ t _
        ≤ ∑ i : Fin k, rwProb G' v₀ t (fun w =>
            ((edgesBetween G'
              (sampledWalkVertices k L₀ (walkSegment (t / 4 + i.1 + 1) L₀ (by omega) w))
              (sampledWalkVertices k L₀
                (walkSegment (t / 4 + i.1 + 1 + L₀) L₀ (by omega) w))).card : ℝ) ≤
              2 * (t : ℝ) / (k : ℝ)) :=
          rwProb_exists_le_sum G' v₀ t _ _
      _ ≤ ∑ _i : Fin k, Real.exp (-((t : ℝ) / (6 * 10 ^ 24 * (k : ℝ)))) :=
          Finset.sum_le_sum fun i _ => hper i
      _ = (k : ℝ) * Real.exp (-((t : ℝ) / (6 * 10 ^ 24 * (k : ℝ)))) := by simp
      _ ≤ (n' : ℝ) * Real.exp (-((t : ℝ) / (6 * 10 ^ 24 * (k : ℝ)))) :=
          mul_le_mul_of_nonneg_right hk_le_n' (Real.exp_pos _).le
      _ = Real.exp (Real.log (n' : ℝ)) * Real.exp (-((t : ℝ) / (6 * 10 ^ 24 * (k : ℝ)))) := by
          rw [Real.exp_log hn'_pos]
      _ = Real.exp (Real.log (n' : ℝ) - (t : ℝ) / (6 * 10 ^ 24 * (k : ℝ))) := by
          rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-((t : ℝ) / (10 ^ 26 * (k : ℝ)))) := by
          refine Real.exp_le_exp.mpr ?_
          set x : ℝ := (t : ℝ) / (k : ℝ)
          have hx_nn : 0 ≤ x := by dsimp [x]; positivity
          have h1 : (t : ℝ) / (10 ^ 37 * (k : ℝ)) = x / 10 ^ 37 := by dsimp [x]; ring
          have h2 : (t : ℝ) / (6 * 10 ^ 24 * (k : ℝ)) = x / (6 * 10 ^ 24) := by dsimp [x]; ring
          have h3 : (t : ℝ) / (10 ^ 26 * (k : ℝ)) = x / 10 ^ 26 := by dsimp [x]; ring
          rw [h1] at hlog_le_tk
          rw [h2, h3]
          linarith only [hlog_le_tk, hx_nn]
  -- Combine the three events: `P(E₁ ∧ E₂ ∧ E₃) > 0`.
  have hprob_pos : 0 < rwProb G' v₀ t (fun w => E₁ w ∧ E₂ w ∧ E₃ w) := by
    have hcomb := rwProb_and3_ge G' v₀ t E₁ E₂ E₃
    set x : ℝ := (t : ℝ) / (k : ℝ)
    have hx_ge : (10 : ℝ) ^ 37 ≤ x := by
      dsimp [x]
      rw [le_div_iff₀ hk_pos]
      nlinarith
    have h11β : 11 * sawBeta * (t : ℝ) / (k : ℝ) = (11 / (10 : ℝ) ^ 28) * x := by
      dsimp [x]; rw [hβ_eq]; ring
    have h25 : (t : ℝ) / (10 ^ 25 * (k : ℝ)) = x / 10 ^ 25 := by dsimp [x]; ring
    have h26 : (t : ℝ) / (10 ^ 26 * (k : ℝ)) = x / 10 ^ 26 := by dsimp [x]; ring
    rw [h11β] at hE₁_prob
    rw [h25] at hE₂_prob
    rw [h26] at hE₃_prob
    have h25_le_26 : Real.exp (-(x / 10 ^ 25)) ≤ Real.exp (-(x / 10 ^ 26)) :=
      Real.exp_le_exp.mpr (by linarith only [hx_ge])
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hsum_lt : Real.exp (-(x / 10 ^ 25)) + Real.exp (-(x / 10 ^ 26)) <
        Real.exp (-((11 / (10 : ℝ) ^ 28) * x)) := by
      calc Real.exp (-(x / 10 ^ 25)) + Real.exp (-(x / 10 ^ 26))
          ≤ 2 * Real.exp (-(x / 10 ^ 26)) := by linarith only [h25_le_26]
        _ ≤ Real.exp 1 * Real.exp (-(x / 10 ^ 26)) :=
            mul_le_mul_of_nonneg_right h2e (Real.exp_pos _).le
        _ = Real.exp (1 - x / 10 ^ 26) := by rw [← Real.exp_add]; ring_nf
        _ < Real.exp (-((11 / (10 : ℝ) ^ 28) * x)) := Real.exp_lt_exp.mpr (by linarith only [hx_ge])
    linarith only [hcomb, hE₁_prob, hE₂_prob, hE₃_prob, hsum_lt]
  obtain ⟨w, hw_pos, hE₁w, hE₂w, hE₃w⟩ := exists_walk_of_rwProb_pos G' hprob_pos
  exact cycle_chords_of_good_walk G' hk_ge2 h100k_le_t hL₀_le_t5 hw_pos hE₁w hE₂w hE₃w

/-- Setup of mixing time and parameter inequalities on an extracted bipartite `100`-almost-regular
`1 / (10 L)`-expander `G'`. -/
private theorem exists_cycle_many_chords_of_expander [Fintype V] [DecidableEq V] [Nonempty V]
    (G' : SimpleGraph V) [DecidableRel G'.Adj] {X Y : Finset V} {L : ℝ}
    (hL : (10 : ℝ) ^ 500 ≤ L)
    (hlog_le : Real.log (Fintype.card V : ℝ) ≤ L)
    (havg' : L ^ 7 / 300 ≤ avgDegree G')
    (hreg' : IsKAlmostRegular G' 100)
    (hexp' : IsExpander G' (1 / (10 * L)))
    (hbip : G'.IsBipartiteWith (X : Set V) (Y : Set V))
    (hdisj : Disjoint X Y) (hcov : X ∪ Y = Finset.univ) :
    ∃ (u : V) (c : G'.Walk u u), c.IsCycle ∧ c.length ≤ (cycleChords G' c).card := by
  set n' : ℕ := Fintype.card V
  have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) hL
  have hL_ge1 : (1 : ℝ) ≤ L := le_trans (one_le_pow₀ (by norm_num)) hL
  have hd'_lb : L ^ 7 / (10 : ℝ) ^ 5 ≤ (G'.minDegree : ℝ) := by
    have h1 := avgDegree_le_maxDegree G'
    have h2 := (isKAlmostRegular_iff G' 100).mp hreg'
    have h3 : (0 : ℝ) ≤ L ^ 7 := by positivity
    linarith only [havg', h1, h2, h3]
  have hd'_ge_1e8 : 10 ^ 8 ≤ G'.minDegree := by
    have h1 : (10 : ℝ) ^ 13 ≤ L ^ 7 := by
      calc (10 : ℝ) ^ 13 ≤ (10 : ℝ) ^ 3500 := ten_pow_le_ten_pow (by omega)
        _ = ((10 : ℝ) ^ 500) ^ 7 := pow_mul (10 : ℝ) 500 7
        _ ≤ L ^ 7 := pow_le_pow_left₀ (by positivity) hL 7
    have hR : ((10 ^ 8 : ℕ) : ℝ) ≤ (G'.minDegree : ℝ) := by
      push_cast
      have hdiv : (10 : ℝ) ^ 8 = (10 : ℝ) ^ 13 / (10 : ℝ) ^ 5 := by norm_num
      have h2 : (10 : ℝ) ^ 13 / (10 : ℝ) ^ 5 ≤ L ^ 7 / (10 : ℝ) ^ 5 :=
        div_le_div_of_nonneg_right h1 (by positivity)
      linarith only [hdiv, h2, hd'_lb]
    exact_mod_cast hR
  have hd'_pos : ∀ v : V, 0 < G'.degree v := fun v =>
    lt_of_lt_of_le (by omega : 0 < G'.minDegree) (G'.minDegree_le_degree v)
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hd'_lt_n' : G'.minDegree < n' :=
    lt_of_le_of_lt (G'.minDegree_le_degree v₀) (G'.degree_lt_card_verts v₀)
  have hd'_le_n' : (G'.minDegree : ℝ) ≤ (n' : ℝ) := by exact_mod_cast hd'_lt_n'.le
  have hn'_ge100 : 100 ≤ n' := by omega
  have hlog_ge1 : 1 ≤ Real.log (n' : ℝ) := by
    rw [← Real.log_exp 1]
    refine Real.log_le_log (Real.exp_pos 1) ?_
    have hnR : (100 : ℝ) ≤ (n' : ℝ) := by exact_mod_cast hn'_ge100
    linarith only [Real.exp_one_lt_d9, hnR]
  obtain ⟨k₀, _, hk₀_ub, hmix₀⟩ := mixing_time_of_expander G'
    (by positivity : 0 < 1 / (10 * L)) (by norm_num : (1 : ℝ) ≤ 100)
    (by exact_mod_cast hn'_ge100) (by omega) hd'_pos hreg' hexp' hbip hdisj hcov
  let kReal : ℝ := (10 : ℝ) ^ 10 * L ^ 2 * Real.log (n' : ℝ)
  set k : ℕ := Nat.ceil kReal
  have hkReal_ge : (10 : ℝ) ^ 10 ≤ kReal := by
    have hL2 : (1 : ℝ) ≤ L ^ 2 := one_le_pow₀ hL_ge1
    dsimp [kReal]
    nlinarith only [hL2, hlog_ge1]
  have hk_ge_kReal : kReal ≤ (k : ℝ) := Nat.le_ceil kReal
  have hk_ge2 : 2 ≤ k := by
    have : ((2 : ℕ) : ℝ) ≤ (k : ℝ) := by
      push_cast
      linarith only [hkReal_ge, hk_ge_kReal]
    exact_mod_cast this
  have hk_ub : (k : ℝ) ≤ 2 * (10 : ℝ) ^ 10 * L ^ 2 * Real.log (n' : ℝ) := by
    have hlt : (k : ℝ) < kReal + 1 := Nat.ceil_lt_add_one (by linarith only [hkReal_ge])
    dsimp [kReal] at hlt hkReal_ge ⊢
    linarith only [hlt, hkReal_ge]
  have hk₀_le_k : k₀ ≤ k := by
    have h1 : (30 * (100 : ℝ) ^ 2 / (1 / (10 * L)) ^ 2) * Real.log (n' : ℝ) =
        3 * (10 : ℝ) ^ 7 * L ^ 2 * Real.log (n' : ℝ) := by
      field_simp [hL_pos.ne']
      ring
    have h2 : (k₀ : ℝ) ≤ (k : ℝ) := by
      change (k₀ : ℝ) ≤ (30 * (100 : ℝ) ^ 2 / (1 / (10 * L)) ^ 2) * Real.log (n' : ℝ) at hk₀_ub
      rw [h1] at hk₀_ub
      have hnn : 0 ≤ L ^ 2 * Real.log (n' : ℝ) := by positivity
      dsimp [kReal] at hk_ge_kReal
      nlinarith only [hk₀_ub, hk_ge_kReal, hnn]
    exact_mod_cast h2
  have hmix : HasMixingTime G' X Y k := hasMixingTime_mono G' hmix₀ hk₀_le_k
  obtain ⟨hd'_k2, hn'_k2log⟩ := param_bounds hL hlog_le hlog_ge1 hd'_lb hd'_le_n' hk_ub
  exact exists_cycle_many_chords_of_mixing G' hk_ge2 hd'_ge_1e8 hlog_ge1 hreg' hmix hd'_k2 hn'_k2log

/-- **Theorem 1.1**: If `n` is sufficiently large, then every `n`-vertex simple graph with at
least `n (log n)^8` edges contains a cycle `C` with at least `|C|` chords. -/
theorem thm_main :
    ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      N₀ ≤ Fintype.card V →
      (Fintype.card V : ℝ) * (Real.log (Fintype.card V : ℝ)) ^ 8 ≤ (G.edgeFinset.card : ℝ) →
      ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ c.length ≤ (cycleChords G c).card := by
  obtain ⟨N₁, hN₁⟩ := lemma_findingalmostregexpander
  refine ⟨max N₁ (Nat.ceil (Real.exp ((10 : ℝ) ^ 500))), ?_⟩
  intro V _ _ G _ hn hedges
  set n : ℕ := Fintype.card V
  set L : ℝ := Real.log (n : ℝ)
  have hN₁_le : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hexp_le : Real.exp ((10 : ℝ) ^ 500) ≤ (n : ℝ) := by
    have hceil : Nat.ceil (Real.exp ((10 : ℝ) ^ 500)) ≤ n := le_trans (le_max_right _ _) hn
    exact (Nat.le_ceil _).trans (by exact_mod_cast hceil)
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hexp_le
  have hL_ge : (10 : ℝ) ^ 500 ≤ L := by
    have h := Real.log_le_log (Real.exp_pos _) hexp_le
    rwa [Real.log_exp] at h
  have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) hL_ge
  have havg_ge : 2 * L ^ 8 ≤ avgDegree G := by
    rw [avgDegree_def, le_div_iff₀ hn_pos]
    linarith only [hedges]
  have hL2_le_avg : L ^ 2 ≤ avgDegree G := by
    have h1 : (1 : ℝ) ≤ L := le_trans (one_le_pow₀ (by norm_num)) hL_ge
    have h2 : L ^ 2 ≤ L ^ 8 := pow_le_pow_right₀ h1 (by norm_num)
    have h3 : (0 : ℝ) ≤ L ^ 8 := by positivity
    linarith only [h2, h3, havg_ge]
  obtain ⟨S, G', _, X, Y, hSne, hG'sub, hG'bip, hdisjXY, hcovXY, hG'avg, hG'reg, hG'exp⟩ :=
    hN₁ G hN₁_le hL2_le_avg
  have : Nonempty S := hSne.to_subtype
  have hcard_le : Fintype.card S ≤ n := by
    rw [Fintype.card_coe]
    exact Finset.card_le_univ S
  have hlog'_le : Real.log (Fintype.card S : ℝ) ≤ L := by
    have hSpos : (0 : ℝ) < (Fintype.card S : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    exact Real.log_le_log hSpos (by exact_mod_cast hcard_le)
  have havg'_ge : L ^ 7 / 300 ≤ avgDegree G' := by
    have h1 : L ^ 7 / 300 = (2 * L ^ 8) / (600 * L) := by
      field_simp [hL_pos.ne']; ring
    rw [h1]
    exact (div_le_div_of_nonneg_right havg_ge (by positivity)).trans hG'avg
  obtain ⟨u', c', hc'_cycle, hc'_chords⟩ :=
    exists_cycle_many_chords_of_expander G' hL_ge hlog'_le havg'_ge hG'reg hG'exp
      hG'bip hdisjXY hcovXY
  obtain ⟨uG, cG, hcG_cycle, hcG_len, hcG_chords⟩ := lift_cycle_subgraph G G' hG'sub c' hc'_cycle
  exact ⟨uG, cG, hcG_cycle, by omega⟩

end MainTheorem

end Papers.arxiv_2306_09157

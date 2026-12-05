module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro F. Ramírez, Santiago Saglietti,
   Lingyun Shao, "A non-oriented first passage percolation model and statistical invariance by
   time reversal", arXiv:2310.17123, https://arxiv.org/abs/2310.17123, DOI:
   https://doi.org/10.1016/j.spa.2024.104413. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_17123.LayeredReturnWalks
public import Papers.arxiv_2310_17123.TimeReversalCoupling

/-!
# Zero-Weight Dual Layer Paths and Six-Term Return-Time Formula

Formalization of the almost-sure zero-weight dual paths from layer $7$ to $x^1_1$, the explicit
six-term minimum formula for the constrained return time $T_c(x^1_1, x^1_1)$, equivalence with the
dual passage time from $x^1_1$ to layer $7$ without revisiting $x^1_1$, and the unconditional
time-reversal return-time coupling and distributional identities from Section 5
(`\label{section-five}`, `\eqref{tthree}`, lines 680--698) of Alejandro F. Ramírez, Santiago
Saglietti, and Lingyun Shao, *A non-oriented first passage percolation model and statistical
invariance by time reversal* (`arXiv:2310.17123`,
`nofpp-submitted.tex`).

## Main declarations

- `revOutEdge_layer0_eq`, `exists_zero_walk_layer5_to_x1`,
  `ae_exists_zero_walk_layer5_to_x1_beEnvMeasure`:
  deterministic and almost-sure zero-weight dual walks from every vertex of layer $7$ to $x^1_1$.
- `dualSixTermMin`, `dualSixTermMin_eq_min`,
  `dualSixTermMin_eq_sInf_walk_layer5_avoiding_x1`,
  `dualReturnTime_eq_sInf_walk_layer5_avoiding_x1_of_nonneg_of_exists_zero`,
  `ae_dualReturnTime_eq_dualSixTermMin_beEnvMeasure`,
  `primalReturnTime_eq_dualSixTermMin_of_coupling`,
  `map_primalReturnTime_eq_map_dualSixTermMin_of_coupling`:
  closed-form six-term minimum, agreement with the dual passage time to layer $7$ avoiding $x^1_1$,
  almost-sure evaluation of `dualReturnTime`, and coupling bridge.
- `exists_layeredReturnDigraph_returnTime_coupling`, `map_primalReturnTime_beEnvMeasure_eq`,
  `exists_balancedSection5Weights_returnTime_coupling`,
  `map_primalReturnTime_balancedSection5Weights_eq`:
  unconditional time-reversal coupling and six-term return-time distributional identity for
  arbitrary positive zero-divergence weights and for `balancedSection5Weights`.

## Source correspondence

- Zero-weight dual path, passage time to layer $7$ avoiding $x^1_1$, and six-term minimum
  (`\label{section-five}`, `\eqref{tthree}`, lines 680--698):
  `exists_zero_walk_layer5_to_x1`, `ae_exists_zero_walk_layer5_to_x1_beEnvMeasure`,
  `dualSixTermMin`, `dualSixTermMin_eq_min`, `dualSixTermMin_eq_sInf_walk_layer5_avoiding_x1`,
  `dualReturnTime_eq_sInf_walk_layer5_avoiding_x1_of_nonneg_of_exists_zero`,
  `ae_dualReturnTime_eq_dualSixTermMin_beEnvMeasure`,
  `exists_layeredReturnDigraph_returnTime_coupling`, `map_primalReturnTime_beEnvMeasure_eq`,
  `exists_balancedSection5Weights_returnTime_coupling`,
  `map_primalReturnTime_balancedSection5Weights_eq`.

## Formalization notes

- See `Papers.arxiv_2310_17123.LayeredGraph` (`literalSection5Weights_divergence_ne_zero`,
  `balancedSection5Weights`) and `README.md#formalization-notes` for the Section 5
  zero-divergence edge-weight note and its 3-parameter zero-divergence repair.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set TauCeti
open scoped Digraph

namespace Papers.arxiv_2310_17123

private lemma continuous_eval_env {V : Type*} {G : Digraph V} (v : V) (e : G.OutEdge v) :
    Continuous fun ω : Env G ↦ ω v e :=
  (PiLp.continuous_apply 2 (fun _ : G.OutEdge v ↦ ℝ) e).comp (continuous_apply v)

/-! ### Zero-Weight Dual Layer Path, Six-Term Minimum, and Coupling Bridge -/

section DualSixTermFormula

/-- Every outgoing edge from `layer 0 j` in `layeredReturnDigraph.reverse` equals
`revOutEdgeLayer0X1 j`. -/
theorem revOutEdge_layer0_eq (j : Fin 3)
    (er : layeredReturnDigraph.reverse.OutEdge (.layer 0 j)) : er = revOutEdgeLayer0X1 j := by
  rcases er with ⟨⟨⟨u, v⟩, hadj⟩, hu⟩; dsimp at hu; subst hu
  have hadj_fwd : layeredReturnDigraph.Adj v (.layer 0 j) :=
    (layeredReturnDigraph.reverse_adj _ _).mp hadj
  cases v <;> first | rfl | simp at hadj_fwd

/-- Each vertex `layer 0 j` has at most one outgoing edge in `layeredReturnDigraph.reverse`. -/
local instance instSubsingletonRevOutEdgeLayer0 (j : Fin 3) :
    Subsingleton (layeredReturnDigraph.reverse.OutEdge (.layer 0 j)) :=
  ⟨fun e₁ e₂ ↦ (revOutEdge_layer0_eq j e₁).trans (revOutEdge_layer0_eq j e₂).symm⟩

private lemma revOutEdge_layer_succ_target {m : ℕ} (hm : m + 1 < 6) {k : Fin 3}
    (er : layeredReturnDigraph.reverse.OutEdge (.layer ⟨m + 1, hm⟩ k)) :
    ∃ k' : Fin 3, er.1.1.2 = .layer ⟨m, Nat.lt_of_succ_lt hm⟩ k' := by
  have hadj : layeredReturnDigraph.Adj er.1.1.2 (.layer ⟨m + 1, hm⟩ k) :=
    layeredReturnDigraph.adj_of_reverse_outEdge er
  rcases h : er.1.1.2 with _ | ⟨i₁, k'⟩ | _
  · rw [h] at hadj; simp at hadj
  · rw [h] at hadj; simp only [layeredReturnDigraph_adj, add_left_inj] at hadj
    exact ⟨k', (Fin.ext hadj : i₁ = ⟨m, Nat.lt_of_succ_lt hm⟩) ▸ rfl⟩
  · rw [h] at hadj; simp at hadj

private lemma exists_zero_walk_to_layer0_of_exists_zero {ωr : Env layeredReturnDigraph.reverse}
    (hz : ∀ x : Section5Vertex, ∃ e : layeredReturnDigraph.reverse.OutEdge x, ωr x e = 0)
    (m : ℕ) (hm : m < 6) (k : Fin 3) :
    ∃ (j : Fin 3)
      (p : ArrowWalk layeredReturnDigraph.reverse.AdjHom (.layer ⟨m, hm⟩ k) (.layer 0 j)),
      walkPassageTime layeredReturnDigraph.reverse ωr p = 0 := by
  induction m generalizing k with
  | zero => exact ⟨k, ArrowWalk.nil (Q := layeredReturnDigraph.reverse.AdjHom) (.layer 0 k), rfl⟩
  | succ m ih =>
    obtain ⟨er, her0⟩ := hz (.layer ⟨m + 1, hm⟩ k)
    obtain ⟨k', hk'⟩ := revOutEdge_layer_succ_target hm er
    have hadj_step : layeredReturnDigraph.reverse.Adj (.layer ⟨m + 1, hm⟩ k)
        (.layer ⟨m, Nat.lt_of_succ_lt hm⟩ k') := by
      have h := Digraph.OutEdge.adj_target er; rwa [hk'] at h
    have her_eq : (⟨⟨(.layer ⟨m + 1, hm⟩ k, .layer ⟨m, Nat.lt_of_succ_lt hm⟩ k'), hadj_step⟩,
        rfl⟩ : layeredReturnDigraph.reverse.OutEdge (.layer ⟨m + 1, hm⟩ k)) = er :=
      Subtype.ext (Subtype.ext (Prod.ext er.2.symm hk'.symm))
    obtain ⟨j, q, hq0⟩ := ih (Nat.lt_of_succ_lt hm) k'
    refine ⟨j, ((ArrowWalk.nil (Q := layeredReturnDigraph.reverse.AdjHom) _).cons
      ⟨hadj_step⟩).comp q, ?_⟩
    rw [walkPassageTime_append, walkPassageTime_cons, walkPassageTime_nil, zero_add, her_eq,
      her0, hq0, add_zero]

/-- **Deterministic zero-passage-time path from every layer-7 vertex to `x1` in
`layeredReturnDigraph.reverse`** whenever every vertex has a zero-cost outgoing edge. -/
theorem exists_zero_walk_layer5_to_x1 {ωr : Env layeredReturnDigraph.reverse}
    (hz : ∀ x : Section5Vertex, ∃ e : layeredReturnDigraph.reverse.OutEdge x, ωr x e = 0)
    (k : Fin 3) :
    ∃ (j : Fin 3) (p : ArrowWalk layeredReturnDigraph.reverse.AdjHom (.layer 5 k) (.layer 0 j)),
      walkPassageTime layeredReturnDigraph.reverse ωr p = 0 ∧
        ωr (.layer 0 j) (revOutEdgeLayer0X1 j) = 0 ∧
        walkPassageTime layeredReturnDigraph.reverse ωr (p.cons ⟨rev_adj_layer0_x1 j⟩) = 0 := by
  obtain ⟨j, p, hp0⟩ := exists_zero_walk_to_layer0_of_exists_zero hz 5 (by decide) k
  obtain ⟨er₀, her₀⟩ := hz (.layer 0 j)
  rw [revOutEdge_layer0_eq j er₀] at her₀
  exact ⟨j, p, hp0, her₀, by
    rw [walkPassageTime_cons, hp0, ← revOutEdgeLayer0X1_def, her₀, add_zero]⟩

/-- Under `beEnvMeasure layeredReturnDigraph.reverse ar`, almost every `ωr` admits a
zero-passage-time walk from every `layer 5 k` to `x1` entering via `layer 0 j`. -/
theorem ae_exists_zero_walk_layer5_to_x1_beEnvMeasure
    (ar : layeredReturnDigraph.reverse.Edge → ℝ) :
    ∀ᵐ ωr ∂beEnvMeasure layeredReturnDigraph.reverse ar, ∀ k : Fin 3,
      ∃ (j : Fin 3) (p : ArrowWalk layeredReturnDigraph.reverse.AdjHom (.layer 5 k) (.layer 0 j)),
        walkPassageTime layeredReturnDigraph.reverse ωr (p.cons ⟨rev_adj_layer0_x1 j⟩) = 0 := by
  filter_upwards [ae_existsUnique_eq_zero_beEnvMeasure layeredReturnDigraph.reverse ar] with ωr hωr
  exact fun k ↦ let ⟨j, p, _, _, h0⟩ := exists_zero_walk_layer5_to_x1 (fun x ↦ (hωr x).exists) k
    ⟨j, p, h0⟩

/-- Explicit six-term minimum on `Env layeredReturnDigraph.reverse`:
$\min_{k \in \mathrm{Fin}\,3} \min(\check{\omega}(x^1_1, x^7_k),\; \check{\omega}(x^1_1, y) +
\check{\omega}(y, x^7_k))$. -/
def dualSixTermMin (ωr : Env layeredReturnDigraph.reverse) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun k : Fin 3 ↦
    min (ωr .x1 (revOutEdgeX1Layer5 k)) (ωr .x1 revOutEdgeX1Y + ωr .y (revOutEdgeYLayer5 k))
/-- Definitional unfolding of `dualSixTermMin`. -/
theorem dualSixTermMin_def (ωr : Env layeredReturnDigraph.reverse) :
    dualSixTermMin ωr = Finset.univ.inf' Finset.univ_nonempty fun k : Fin 3 ↦
      min (ωr .x1 (revOutEdgeX1Layer5 k))
        (ωr .x1 revOutEdgeX1Y + ωr .y (revOutEdgeYLayer5 k)) := rfl

/-- Expanded six-term `min` representation of `dualSixTermMin`. -/
theorem dualSixTermMin_eq_min (ωr : Env layeredReturnDigraph.reverse) :
    dualSixTermMin ωr =
      min (min (ωr .x1 (revOutEdgeX1Layer5 0))
        (min (ωr .x1 (revOutEdgeX1Layer5 1)) (ωr .x1 (revOutEdgeX1Layer5 2))))
        (min (ωr .x1 revOutEdgeX1Y + ωr .y (revOutEdgeYLayer5 0))
          (min (ωr .x1 revOutEdgeX1Y + ωr .y (revOutEdgeYLayer5 1))
            (ωr .x1 revOutEdgeX1Y + ωr .y (revOutEdgeYLayer5 2)))) := by
  let f (k : Fin 3) := min (ωr .x1 (revOutEdgeX1Layer5 k))
    (ωr .x1 revOutEdgeX1Y + ωr .y (revOutEdgeYLayer5 k))
  have hle (k : Fin 3) : dualSixTermMin ωr ≤ f k := Finset.inf'_le f (Finset.mem_univ k)
  refine le_antisymm
    (le_min (le_min ((hle 0).trans (min_le_left _ _))
        (le_min ((hle 1).trans (min_le_left _ _)) ((hle 2).trans (min_le_left _ _))))
      (le_min ((hle 0).trans (min_le_right _ _))
        (le_min ((hle 1).trans (min_le_right _ _)) ((hle 2).trans (min_le_right _ _))))) ?_
  rw [dualSixTermMin_def]
  refine Finset.le_inf' _ _ fun k _ ↦ ?_
  fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, le_min_iff, min_le_iff, le_refl,
      true_or, or_true, and_self]

/-- `dualSixTermMin` is globally continuous on `Env layeredReturnDigraph.reverse`. -/
@[fun_prop] theorem continuous_dualSixTermMin : Continuous dualSixTermMin := by
  let term (k : Fin 3) (ωr : Env layeredReturnDigraph.reverse) : ℝ :=
    min (ωr .x1 (revOutEdgeX1Layer5 k)) (ωr .x1 revOutEdgeX1Y + ωr .y (revOutEdgeYLayer5 k))
  rw [show dualSixTermMin = Finset.univ.inf' Finset.univ_nonempty term from
    funext fun ωr ↦ (Finset.inf'_apply Finset.univ_nonempty term ωr).symm]
  exact Continuous.finset_inf' Finset.univ_nonempty fun k _ ↦
    (continuous_eval_env Section5Vertex.x1 (revOutEdgeX1Layer5 k)).min
      ((continuous_eval_env Section5Vertex.x1 revOutEdgeX1Y).add
        (continuous_eval_env Section5Vertex.y (revOutEdgeYLayer5 k)))

/-- `dualSixTermMin` is globally Borel measurable. -/
@[fun_prop] theorem measurable_dualSixTermMin : Measurable dualSixTermMin :=
  continuous_dualSixTermMin.measurable

private lemma dualSixTermMin_le_walk_to_layer0 {ωr : Env layeredReturnDigraph.reverse}
    (hωr : ∀ (v : Section5Vertex) (e : layeredReturnDigraph.reverse.OutEdge v), 0 ≤ ωr v e)
    (n : ℕ) {u : Section5Vertex} {j : Fin 3}
    (p : ArrowWalk layeredReturnDigraph.reverse.AdjHom u (.layer 0 j)) (hlen : p.length = n) :
    (u = .x1 → dualSixTermMin ωr ≤ walkPassageTime layeredReturnDigraph.reverse ωr p) ∧
      (u = .y → dualSixTermMin ωr ≤
        ωr .x1 revOutEdgeX1Y + walkPassageTime layeredReturnDigraph.reverse ωr p) := by
  have hmin (k : Fin 3) : dualSixTermMin ωr ≤
      min (ωr .x1 (revOutEdgeX1Layer5 k)) (ωr .x1 revOutEdgeX1Y + ωr .y (revOutEdgeYLayer5 k)) :=
    Finset.inf'_le (fun k' : Fin 3 ↦ min (ωr .x1 (revOutEdgeX1Layer5 k'))
      (ωr .x1 revOutEdgeX1Y + ωr .y (revOutEdgeYLayer5 k'))) (Finset.mem_univ k)
  induction n generalizing u with
  | zero =>
    have hu := @Quiver.Path.eq_of_length_zero Section5Vertex
      ⟨layeredReturnDigraph.reverse.AdjHom⟩ _ _ p hlen
    exact ⟨fun hx1 ↦ Section5Vertex.noConfusion (hx1.symm.trans hu),
      fun hy ↦ Section5Vertex.noConfusion (hy.symm.trans hu)⟩
  | succ n ih =>
    obtain ⟨⟨⟨⟨u₀, v⟩, hadj_rev⟩, hu₀⟩, q, hp_eq⟩ :=
      nonemptyWalk_first_step (G := layeredReturnDigraph.reverse) ⟨p, by omega⟩
    dsimp only at hu₀ hp_eq; rcases hu₀ with rfl
    let er : layeredReturnDigraph.reverse.OutEdge u₀ := ⟨⟨(u₀, v), hadj_rev⟩, rfl⟩
    have hq_len : q.length = n := by
      rw [hp_eq, ← ArrowWalk.length_arrows, ArrowWalk.arrows_comp, List.length_append,
        ArrowWalk.length_arrows, ArrowWalk.length_arrows] at hlen
      change 1 + q.length = n + 1 at hlen; omega
    have htime : walkPassageTime layeredReturnDigraph.reverse ωr p =
        ωr u₀ er + walkPassageTime layeredReturnDigraph.reverse ωr q := by
      rw [hp_eq, walkPassageTime_append, walkPassageTime_cons, walkPassageTime_nil, zero_add]
    have hq_nn : 0 ≤ walkPassageTime layeredReturnDigraph.reverse ωr q :=
      walkPassageTime_nonneg hωr q
    have ihq := ih q hq_len
    have hadj_fwd : layeredReturnDigraph.Adj v u₀ :=
      (layeredReturnDigraph.reverse_adj u₀ v).mp hadj_rev
    refine ⟨fun hx1 ↦ ?_, fun hy ↦ ?_⟩
    · subst hx1; rw [htime]
      cases v with
      | x1 => rw [layeredReturnDigraph_adj] at hadj_fwd; exact False.elim hadj_fwd
      | layer i k =>
        have hi5 : i = 5 := by simpa using hadj_fwd
        subst hi5; change dualSixTermMin ωr ≤ ωr .x1 (revOutEdgeX1Layer5 k) + _
        linarith [(hmin k).trans (min_le_left _ _)]
      | y => change dualSixTermMin ωr ≤ ωr .x1 revOutEdgeX1Y + _; exact ihq.2 rfl
    · subst hy; rw [htime]
      cases v with
      | x1 => linarith [ihq.1 rfl, hωr .x1 revOutEdgeX1Y, hωr .y er]
      | layer i k =>
        have hi5 : i = 5 := by simpa using hadj_fwd
        subst hi5
        change dualSixTermMin ωr ≤ ωr .x1 revOutEdgeX1Y + (ωr .y (revOutEdgeYLayer5 k) + _)
        linarith [(hmin k).trans (min_le_right _ _)]
      | y => rw [layeredReturnDigraph_adj] at hadj_fwd; exact False.elim hadj_fwd

/-- In any nonnegative dual environment `ωr`, `dualSixTermMin ωr ≤ dualReturnTime ωr`. -/
theorem dualSixTermMin_le_dualReturnTime {ωr : Env layeredReturnDigraph.reverse}
    (hωr : ∀ (v : Section5Vertex) (e : layeredReturnDigraph.reverse.OutEdge v), 0 ≤ ωr v e) :
    dualSixTermMin ωr ≤ dualReturnTime ωr := by
  refine (le_dualReturnTime_iff hωr).mpr fun wr ↦ ?_
  obtain ⟨j, p, hp_eq⟩ := wr.2
  have hp := (dualSixTermMin_le_walk_to_layer0 hωr p.length p rfl).1 rfl
  change dualSixTermMin ωr ≤ walkPassageTime layeredReturnDigraph.reverse ωr wr.1
  rw [hp_eq, walkPassageTime_cons, ← revOutEdgeLayer0X1_def]
  linarith [hωr (.layer 0 j) (revOutEdgeLayer0X1 j)]

/-- Whenever `ωr` is nonnegative and has a zero-cost outgoing edge at every vertex,
`dualReturnTime ωr ≤ dualSixTermMin ωr`. -/
theorem dualReturnTime_le_dualSixTermMin_of_exists_zero {ωr : Env layeredReturnDigraph.reverse}
    (hωr : ∀ (v : Section5Vertex) (e : layeredReturnDigraph.reverse.OutEdge v), 0 ≤ ωr v e)
    (hz : ∀ x : Section5Vertex, ∃ e : layeredReturnDigraph.reverse.OutEdge x, ωr x e = 0) :
    dualReturnTime ωr ≤ dualSixTermMin ωr := by
  let f (k' : Fin 3) := min (ωr .x1 (revOutEdgeX1Layer5 k'))
    (ωr .x1 revOutEdgeX1Y + ωr .y (revOutEdgeYLayer5 k'))
  obtain ⟨k, _, hk_eq⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f
  change dualReturnTime ωr ≤ Finset.univ.inf' Finset.univ_nonempty f; rw [hk_eq]
  obtain ⟨j, q, hq0, hj0, -⟩ := exists_zero_walk_layer5_to_x1 hz k
  let p₁ : ArrowWalk layeredReturnDigraph.reverse.AdjHom .x1 (.layer 0 j) :=
    ((ArrowWalk.nil (Q := layeredReturnDigraph.reverse.AdjHom) .x1).cons
      ⟨(layeredReturnDigraph.reverse_adj _ _).mpr (adj_layer5_x1 k)⟩).comp q
  let wr₁ : DualReturnWalk := ⟨p₁.cons ⟨rev_adj_layer0_x1 j⟩, ⟨j, p₁, rfl⟩⟩
  have hcost₁ : walkPassageTime layeredReturnDigraph.reverse ωr wr₁.1 =
      ωr .x1 (revOutEdgeX1Layer5 k) := by
    simp only [wr₁, p₁, walkPassageTime_cons, walkPassageTime_append, walkPassageTime_nil, zero_add,
      ← revOutEdgeX1Layer5_def, ← revOutEdgeLayer0X1_def, hq0, hj0, add_zero]
  let p₂ : ArrowWalk layeredReturnDigraph.reverse.AdjHom .x1 (.layer 0 j) :=
    (((ArrowWalk.nil (Q := layeredReturnDigraph.reverse.AdjHom) .x1).cons
      ⟨(layeredReturnDigraph.reverse_adj _ _).mpr adj_y_x1⟩).cons
      ⟨(layeredReturnDigraph.reverse_adj _ _).mpr (adj_layer5_y k)⟩).comp q
  let wr₂ : DualReturnWalk := ⟨p₂.cons ⟨rev_adj_layer0_x1 j⟩, ⟨j, p₂, rfl⟩⟩
  have hcost₂ : walkPassageTime layeredReturnDigraph.reverse ωr wr₂.1 =
      ωr .x1 revOutEdgeX1Y + ωr .y (revOutEdgeYLayer5 k) := by
    simp only [wr₂, p₂, walkPassageTime_cons, walkPassageTime_append, walkPassageTime_nil, zero_add,
      ← revOutEdgeX1Y_def, ← revOutEdgeYLayer5_def, ← revOutEdgeLayer0X1_def, hq0, hj0, add_zero]
  exact le_min (hcost₁ ▸ dualReturnTime_le_walkPassageTime hωr wr₁)
    (hcost₂ ▸ dualReturnTime_le_walkPassageTime hωr wr₂)

/-- **Deterministic six-term reduction of `dualReturnTime`**: for every nonnegative `ωr` with a
zero-cost outgoing edge at each vertex, `dualReturnTime ωr = dualSixTermMin ωr`. -/
theorem dualReturnTime_eq_dualSixTermMin_of_nonneg_of_exists_zero
    {ωr : Env layeredReturnDigraph.reverse}
    (hωr : ∀ (v : Section5Vertex) (e : layeredReturnDigraph.reverse.OutEdge v), 0 ≤ ωr v e)
    (hz : ∀ x : Section5Vertex, ∃ e : layeredReturnDigraph.reverse.OutEdge x, ωr x e = 0) :
    dualReturnTime ωr = dualSixTermMin ωr :=
  le_antisymm (dualReturnTime_le_dualSixTermMin_of_exists_zero hωr hz)
    (dualSixTermMin_le_dualReturnTime hωr)

/-- **Almost-everywhere six-term reduction of `dualReturnTime`** under
`beEnvMeasure layeredReturnDigraph.reverse ar`. -/
theorem ae_dualReturnTime_eq_dualSixTermMin_beEnvMeasure
    (ar : layeredReturnDigraph.reverse.Edge → ℝ) :
    dualReturnTime =ᵐ[beEnvMeasure layeredReturnDigraph.reverse ar] dualSixTermMin := by
  filter_upwards [ae_nonneg_beEnvMeasure layeredReturnDigraph.reverse ar,
    ae_existsUnique_eq_zero_beEnvMeasure layeredReturnDigraph.reverse ar] with ωr hωr hz
  exact dualReturnTime_eq_dualSixTermMin_of_nonneg_of_exists_zero hωr fun x ↦ (hz x).exists

private lemma mem_vertices_x1_of_rev_walk_layer_to_layer5 :
    ∀ (m : ℕ) (hm : m < 6) {k₁ k : Fin 3}
      (r : ArrowWalk layeredReturnDigraph.reverse.AdjHom (.layer ⟨m, hm⟩ k₁) (.layer 5 k)),
      1 ≤ r.length → Section5Vertex.x1 ∈ r.vertices
  | 0, hm, k₁, k, r, hr => by
    obtain ⟨⟨⟨⟨u₀, v⟩, hadj_rev⟩, hu₀⟩, q, hr_eq⟩ :=
      nonemptyWalk_first_step (G := layeredReturnDigraph.reverse) ⟨r, hr⟩
    dsimp only at hu₀ hr_eq; rcases hu₀ with rfl
    have hadj_fwd : layeredReturnDigraph.Adj v (.layer 0 k₁) :=
      (layeredReturnDigraph.reverse_adj _ _).mp hadj_rev
    cases v with
    | x1 =>
      rw [hr_eq, ArrowWalk.vertices_nil_cons_comp]
      exact List.mem_cons_of_mem _
        (@Quiver.Path.start_mem_vertices Section5Vertex ⟨layeredReturnDigraph.reverse.AdjHom⟩
          _ _ q)
    | layer _ _ | y => simp at hadj_fwd
  | m + 1, hm, k₁, k, r, hr => by
    obtain ⟨⟨⟨⟨u₀, v⟩, hadj_rev⟩, hu₀⟩, q, hr_eq⟩ :=
      nonemptyWalk_first_step (G := layeredReturnDigraph.reverse) ⟨r, hr⟩
    dsimp only at hu₀ hr_eq; rcases hu₀ with rfl
    have hadj_fwd : layeredReturnDigraph.Adj v (.layer ⟨m + 1, hm⟩ k₁) :=
      (layeredReturnDigraph.reverse_adj _ _).mp hadj_rev
    cases v with
    | x1 | y => simp at hadj_fwd
    | layer i₁ k' =>
      have hi₁ : i₁ = ⟨m, Nat.lt_of_succ_lt hm⟩ := by
        simp only [layeredReturnDigraph_adj, add_left_inj] at hadj_fwd; exact Fin.ext hadj_fwd
      subst hi₁
      have hq_pos : 1 ≤ q.length := by
        by_contra! hlt
        have heq := @Quiver.Path.eq_of_length_zero Section5Vertex
          ⟨layeredReturnDigraph.reverse.AdjHom⟩ _ _ q (Nat.lt_one_iff.mp hlt)
        have hm5 : m = 5 := congrArg Fin.val (Section5Vertex.layer.inj heq).1
        omega
      rw [hr_eq, ArrowWalk.vertices_nil_cons_comp]
      exact List.mem_cons_of_mem _
        (mem_vertices_x1_of_rev_walk_layer_to_layer5 m (Nat.lt_of_succ_lt hm) q hq_pos)

private lemma walkPassageTime_eq_of_x1_notMem_tail_layer5
    (ωr : Env layeredReturnDigraph.reverse) {k : Fin 3}
    {p : ArrowWalk layeredReturnDigraph.reverse.AdjHom .x1 (.layer 5 k)}
    (hx1 : Section5Vertex.x1 ∉ p.vertices.tail) :
    walkPassageTime layeredReturnDigraph.reverse ωr p = ωr .x1 (revOutEdgeX1Layer5 k) ∨
      walkPassageTime layeredReturnDigraph.reverse ωr p =
        ωr .x1 revOutEdgeX1Y + ωr .y (revOutEdgeYLayer5 k) := by
  have hp_pos : 1 ≤ p.length := by
    by_contra! hlt
    exact Section5Vertex.noConfusion (@Quiver.Path.eq_of_length_zero Section5Vertex
      ⟨layeredReturnDigraph.reverse.AdjHom⟩ _ _ p (Nat.lt_one_iff.mp hlt))
  obtain ⟨⟨⟨⟨u₀, v⟩, hadj_rev⟩, hu₀⟩, q, hp_eq⟩ :=
    nonemptyWalk_first_step (G := layeredReturnDigraph.reverse) ⟨p, hp_pos⟩
  dsimp only at hu₀ hp_eq; rcases hu₀ with rfl
  have hx1_q : Section5Vertex.x1 ∉ q.vertices := by
    rwa [hp_eq, ArrowWalk.vertices_nil_cons_comp, List.tail_cons] at hx1
  have hadj_fwd : layeredReturnDigraph.Adj v .x1 :=
    (layeredReturnDigraph.reverse_adj _ _).mp hadj_rev
  cases v with
  | x1 => simp at hadj_fwd
  | layer i₁ k₁ =>
    have hi₁ : i₁ = 5 := by simpa using hadj_fwd
    subst hi₁
    have hq0 : q.length = 0 := by
      by_contra hne
      exact hx1_q (mem_vertices_x1_of_rev_walk_layer_to_layer5 5 (by decide) q
        (Nat.pos_of_ne_zero hne))
    have hk : k₁ = k := (Section5Vertex.layer.inj (@Quiver.Path.eq_of_length_zero Section5Vertex
      ⟨layeredReturnDigraph.reverse.AdjHom⟩ _ _ q hq0)).2
    subst hk
    have hq_time : walkPassageTime layeredReturnDigraph.reverse ωr q = 0 := by
      rw [walkPassageTime_eq_sum_arrows, ArrowWalk.arrows_eq_nil_iff.mpr hq0]; simp
    left
    rw [hp_eq, walkPassageTime_append, walkPassageTime_cons, walkPassageTime_nil, zero_add,
      hq_time, add_zero]
    rfl
  | y =>
    have hq_pos : 1 ≤ q.length := by
      by_contra! hlt
      exact Section5Vertex.noConfusion (@Quiver.Path.eq_of_length_zero Section5Vertex
        ⟨layeredReturnDigraph.reverse.AdjHom⟩ _ _ q (Nat.lt_one_iff.mp hlt))
    obtain ⟨⟨⟨⟨u₁, v₂⟩, hadj_rev₂⟩, hu₁⟩, q₂, hq_eq⟩ :=
      nonemptyWalk_first_step (G := layeredReturnDigraph.reverse) ⟨q, hq_pos⟩
    dsimp only at hu₁ hq_eq; rcases hu₁ with rfl
    have hx1_q₂ : Section5Vertex.x1 ∉ q₂.vertices := fun hm ↦ hx1_q (by
      rw [hq_eq, ArrowWalk.vertices_nil_cons_comp]; exact List.mem_cons_of_mem _ hm)
    have hadj_fwd₂ : layeredReturnDigraph.Adj v₂ .y :=
      (layeredReturnDigraph.reverse_adj _ _).mp hadj_rev₂
    cases v₂ with
    | x1 =>
      exact False.elim (hx1_q₂
        (@Quiver.Path.start_mem_vertices Section5Vertex ⟨layeredReturnDigraph.reverse.AdjHom⟩
          _ _ q₂))
    | y => simp at hadj_fwd₂
    | layer i₂ k₂ =>
      have hi₂ : i₂ = 5 := by simpa using hadj_fwd₂
      subst hi₂
      have hq₂0 : q₂.length = 0 := by
        by_contra hne
        exact hx1_q₂ (mem_vertices_x1_of_rev_walk_layer_to_layer5 5 (by decide) q₂
          (Nat.pos_of_ne_zero hne))
      have hk : k₂ = k := (Section5Vertex.layer.inj (@Quiver.Path.eq_of_length_zero Section5Vertex
        ⟨layeredReturnDigraph.reverse.AdjHom⟩ _ _ q₂ hq₂0)).2
      subst hk
      have hq₂_time : walkPassageTime layeredReturnDigraph.reverse ωr q₂ = 0 := by
        rw [walkPassageTime_eq_sum_arrows, ArrowWalk.arrows_eq_nil_iff.mpr hq₂0]; simp
      right
      rw [hp_eq, hq_eq, walkPassageTime_append, walkPassageTime_append, walkPassageTime_cons,
        walkPassageTime_cons, walkPassageTime_nil, walkPassageTime_nil, zero_add, zero_add,
        hq₂_time, add_zero]
      rfl

/-- **Exact characterization of `dualSixTermMin` as minimum dual passage time from `x1` to
`layer 5` without revisiting `x1`**: for every dual environment `ωr`, `dualSixTermMin ωr` equals
the infimum of `walkPassageTime layeredReturnDigraph.reverse ωr p` over all `k : Fin 3` and all
dual walks `p` from `x1` to `layer 5 k` satisfying `Section5Vertex.x1 ∉ p.vertices.tail`. -/
theorem dualSixTermMin_eq_sInf_walk_layer5_avoiding_x1
    (ωr : Env layeredReturnDigraph.reverse) :
    dualSixTermMin ωr = sInf (Set.range fun p :
      (Σ k : Fin 3, {p : ArrowWalk layeredReturnDigraph.reverse.AdjHom .x1 (.layer 5 k) //
        Section5Vertex.x1 ∉ p.vertices.tail}) ↦
      walkPassageTime layeredReturnDigraph.reverse ωr p.2.1) := by
  let S := Set.range fun p :
    (Σ k : Fin 3, {p : ArrowWalk layeredReturnDigraph.reverse.AdjHom .x1 (.layer 5 k) //
      Section5Vertex.x1 ∉ p.vertices.tail}) ↦
    walkPassageTime layeredReturnDigraph.reverse ωr p.2.1
  suffices hleast : IsLeast S (dualSixTermMin ωr) from hleast.csInf_eq.symm
  refine ⟨?_, ?_⟩
  · let f (k' : Fin 3) := min (ωr .x1 (revOutEdgeX1Layer5 k'))
      (ωr .x1 revOutEdgeX1Y + ωr .y (revOutEdgeYLayer5 k'))
    obtain ⟨k, _, hk_eq⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f
    change Finset.univ.inf' Finset.univ_nonempty f ∈ S; rw [hk_eq]
    rcases min_choice (ωr .x1 (revOutEdgeX1Layer5 k))
        (ωr .x1 revOutEdgeX1Y + ωr .y (revOutEdgeYLayer5 k)) with hmin | hmin
    · let p₁ : ArrowWalk layeredReturnDigraph.reverse.AdjHom .x1 (.layer 5 k) :=
        (ArrowWalk.nil (Q := layeredReturnDigraph.reverse.AdjHom) .x1).cons
          ⟨(layeredReturnDigraph.reverse_adj _ _).mpr (adj_layer5_x1 k)⟩
      have hp₁ : Section5Vertex.x1 ∉ p₁.vertices.tail := by
        simp [p₁]
      refine ⟨⟨k, ⟨p₁, hp₁⟩⟩, ?_⟩
      simp only [f, hmin, p₁, walkPassageTime_cons, walkPassageTime_nil, zero_add,
        ← revOutEdgeX1Layer5_def]
    · let p₂ : ArrowWalk layeredReturnDigraph.reverse.AdjHom .x1 (.layer 5 k) :=
        (((ArrowWalk.nil (Q := layeredReturnDigraph.reverse.AdjHom) .x1).cons
          ⟨(layeredReturnDigraph.reverse_adj _ _).mpr adj_y_x1⟩).cons
          ⟨(layeredReturnDigraph.reverse_adj _ _).mpr (adj_layer5_y k)⟩)
      have hp₂ : Section5Vertex.x1 ∉ p₂.vertices.tail := by
        simp [p₂]
      refine ⟨⟨k, ⟨p₂, hp₂⟩⟩, ?_⟩
      simp only [f, hmin, p₂, walkPassageTime_cons, walkPassageTime_nil, zero_add,
        ← revOutEdgeX1Y_def, ← revOutEdgeYLayer5_def]
  · rintro _ ⟨⟨k, p, hp⟩, rfl⟩
    have hfk : dualSixTermMin ωr ≤ min (ωr .x1 (revOutEdgeX1Layer5 k))
        (ωr .x1 revOutEdgeX1Y + ωr .y (revOutEdgeYLayer5 k)) :=
      Finset.inf'_le (fun k' : Fin 3 ↦ min (ωr .x1 (revOutEdgeX1Layer5 k'))
        (ωr .x1 revOutEdgeX1Y + ωr .y (revOutEdgeYLayer5 k'))) (Finset.mem_univ k)
    rcases walkPassageTime_eq_of_x1_notMem_tail_layer5 ωr hp with h₁ | h₂
    · exact (hfk.trans (min_le_left _ _)).trans_eq h₁.symm
    · exact (hfk.trans (min_le_right _ _)).trans_eq h₂.symm

/-- Whenever `ωr` is nonnegative and has a zero-cost outgoing edge at each vertex, `dualReturnTime`
equals the infimum of dual passage times from `x1` to `layer 5` without revisiting `x1`. -/
theorem dualReturnTime_eq_sInf_walk_layer5_avoiding_x1_of_nonneg_of_exists_zero
    {ωr : Env layeredReturnDigraph.reverse}
    (hωr : ∀ (v : Section5Vertex) (e : layeredReturnDigraph.reverse.OutEdge v), 0 ≤ ωr v e)
    (hz : ∀ x : Section5Vertex, ∃ e : layeredReturnDigraph.reverse.OutEdge x, ωr x e = 0) :
    dualReturnTime ωr = sInf (Set.range fun p :
      (Σ k : Fin 3, {p : ArrowWalk layeredReturnDigraph.reverse.AdjHom .x1 (.layer 5 k) //
        Section5Vertex.x1 ∉ p.vertices.tail}) ↦
      walkPassageTime layeredReturnDigraph.reverse ωr p.2.1) :=
  (dualReturnTime_eq_dualSixTermMin_of_nonneg_of_exists_zero hωr hz).trans
    (dualSixTermMin_eq_sInf_walk_layer5_avoiding_x1 ωr)


private lemma measurableSet_nonneg_env (G : Digraph Section5Vertex) :
    MeasurableSet {ω : Env G | ∀ v e, 0 ≤ ω v e} := by
  rw [show {ω : Env G | ∀ v e, 0 ≤ ω v e} =
      ⋂ (v : Section5Vertex) (e : G.OutEdge v), {ω | 0 ≤ ω v e} by ext; simp]
  exact MeasurableSet.iInter fun v ↦ MeasurableSet.iInter fun e ↦
    (isClosed_le continuous_const (continuous_eval_env v e)).measurableSet

private lemma measurableSet_nonneg_and_exists_zero_rev :
    MeasurableSet {ωr : Env layeredReturnDigraph.reverse |
      (∀ v e, 0 ≤ ωr v e) ∧ ∀ x, ∃ e, ωr x e = 0} := by
  change MeasurableSet ({ωr : Env layeredReturnDigraph.reverse | ∀ v e, 0 ≤ ωr v e} ∩
    {ωr : Env layeredReturnDigraph.reverse | ∀ x, ∃ e, ωr x e = 0})
  refine (measurableSet_nonneg_env layeredReturnDigraph.reverse).inter ?_
  rw [show {ωr : Env layeredReturnDigraph.reverse | ∀ x, ∃ e, ωr x e = 0} =
      ⋂ x : Section5Vertex, ⋃ e : layeredReturnDigraph.reverse.OutEdge x,
        {ωr | ωr x e = 0} by ext; simp]
  exact MeasurableSet.iInter fun x ↦ MeasurableSet.iUnion fun e ↦
    (isClosed_eq (continuous_eval_env x e) continuous_const).measurableSet

/-- General coupling bridge under closed-walk passage-time invariance: for any measure `μ` with
second marginal `beEnvMeasure layeredReturnDigraph.reverse ar` and almost-everywhere closed-walk
reversal invariance at `x1`, `primalReturnTime p.1 = dualSixTermMin p.2.1` holds `μ`-a.e. -/
theorem primalReturnTime_eq_dualSixTermMin_of_walkPassageTime_eq_coupling
    {ar : layeredReturnDigraph.reverse.Edge → ℝ}
    {μ : Measure (Env layeredReturnDigraph × Env layeredReturnDigraph.reverse ×
      (layeredReturnDigraph.Edge → ℝ))}
    (hsnd : μ.map (fun p ↦ p.2.1) = beEnvMeasure layeredReturnDigraph.reverse ar)
    (hloop : ∀ᵐ p ∂μ, ∀ w : ArrowWalk layeredReturnDigraph.AdjHom .x1 .x1,
      walkPassageTime layeredReturnDigraph p.1 w =
        walkPassageTime layeredReturnDigraph.reverse p.2.1 (reverseArrowWalk w)) :
    ∀ᵐ p ∂μ, primalReturnTime p.1 = dualSixTermMin p.2.1 := by
  have hmeas_snd : Measurable fun p : Env layeredReturnDigraph × Env layeredReturnDigraph.reverse ×
      (layeredReturnDigraph.Edge → ℝ) ↦ p.2.1 := measurable_fst.comp measurable_snd
  have hae_be : ∀ᵐ ωr ∂beEnvMeasure layeredReturnDigraph.reverse ar,
      (∀ v e, 0 ≤ ωr v e) ∧ ∀ x, ∃ e, ωr x e = 0 := by
    filter_upwards [ae_nonneg_beEnvMeasure layeredReturnDigraph.reverse ar,
      ae_existsUnique_eq_zero_beEnvMeasure layeredReturnDigraph.reverse ar] with ωr hωr hz
    exact ⟨hωr, fun x ↦ (hz x).exists⟩
  rw [← hsnd] at hae_be
  have hae_μ :=
    (ae_map_iff hmeas_snd.aemeasurable measurableSet_nonneg_and_exists_zero_rev).mp hae_be
  filter_upwards [hloop, hae_μ] with p hp_loop ⟨hp_nn, hp_z⟩
  rw [primalReturnTime_eq_dualReturnTime_of_walkPassageTime_eq hp_loop,
    dualReturnTime_eq_dualSixTermMin_of_nonneg_of_exists_zero hp_nn hp_z]

/-- **Coupling bridge for almost-everywhere six-term return-time reduction**: for any measure `μ`
with second marginal `beEnvMeasure layeredReturnDigraph.reverse (layeredReturnDigraph.revWeight a)`
and `∀ᵐ p ∂μ, IsTimeRevBalanced layeredReturnDigraph p.1 p.2.1 (-p.2.2)`,
`primalReturnTime p.1 = dualSixTermMin p.2.1` holds `μ`-almost everywhere. -/
theorem primalReturnTime_eq_dualSixTermMin_of_coupling {a : layeredReturnDigraph.Edge → ℝ}
    {μ : Measure (Env layeredReturnDigraph × Env layeredReturnDigraph.reverse ×
      (layeredReturnDigraph.Edge → ℝ))}
    (hsnd : μ.map (fun p ↦ p.2.1) =
      beEnvMeasure layeredReturnDigraph.reverse (layeredReturnDigraph.revWeight a))
    (hbal : ∀ᵐ p ∂μ, IsTimeRevBalanced layeredReturnDigraph p.1 p.2.1 (-p.2.2)) :
    ∀ᵐ p ∂μ, primalReturnTime p.1 = dualSixTermMin p.2.1 :=
  primalReturnTime_eq_dualSixTermMin_of_walkPassageTime_eq_coupling hsnd <| by
    filter_upwards [hbal] with p hp w; exact (walkPassageTime_reverseArrowWalk_eq hp w).symm

/-- **Distributional six-term return-time identity from a time-reversal coupling**: for any measure
`μ` with marginals `beEnvMeasure layeredReturnDigraph a` and
`beEnvMeasure layeredReturnDigraph.reverse (layeredReturnDigraph.revWeight a)` satisfying
`∀ᵐ p ∂μ, IsTimeRevBalanced layeredReturnDigraph p.1 p.2.1 (-p.2.2)`, the law of `primalReturnTime`
under `beEnvMeasure layeredReturnDigraph a` equals the law of `dualSixTermMin` under
`beEnvMeasure layeredReturnDigraph.reverse (layeredReturnDigraph.revWeight a)`. -/
theorem map_primalReturnTime_eq_map_dualSixTermMin_of_coupling {a : layeredReturnDigraph.Edge → ℝ}
    {μ : Measure (Env layeredReturnDigraph × Env layeredReturnDigraph.reverse ×
      (layeredReturnDigraph.Edge → ℝ))}
    (hfst : μ.map Prod.fst = beEnvMeasure layeredReturnDigraph a)
    (hsnd : μ.map (fun p ↦ p.2.1) =
      beEnvMeasure layeredReturnDigraph.reverse (layeredReturnDigraph.revWeight a))
    (hbal : ∀ᵐ p ∂μ, IsTimeRevBalanced layeredReturnDigraph p.1 p.2.1 (-p.2.2)) :
    (beEnvMeasure layeredReturnDigraph a).map primalReturnTime =
      (beEnvMeasure layeredReturnDigraph.reverse (layeredReturnDigraph.revWeight a)).map
        dualSixTermMin := by
  have hae_nn_be := ae_nonneg_beEnvMeasure layeredReturnDigraph a
  rw [← hfst] at hae_nn_be
  have hae_nn_μ := (ae_map_iff measurable_fst.aemeasurable
    (measurableSet_nonneg_env layeredReturnDigraph)).mp hae_nn_be
  have hae_congr : (fun p : Env layeredReturnDigraph × Env layeredReturnDigraph.reverse ×
        (layeredReturnDigraph.Edge → ℝ) ↦ shortPrimalReturnTime p.1) =ᵐ[μ]
      (fun p ↦ dualSixTermMin p.2.1) := by
    filter_upwards [hae_nn_μ, primalReturnTime_eq_dualSixTermMin_of_coupling hsnd hbal] with
      p hp_nn hp_eq
    rw [← primalReturnTime_eq_shortPrimalReturnTime_of_nonneg hp_nn, hp_eq]
  calc (beEnvMeasure layeredReturnDigraph a).map primalReturnTime
      = (beEnvMeasure layeredReturnDigraph a).map shortPrimalReturnTime :=
        Measure.map_congr (ae_primalReturnTime_eq_shortPrimalReturnTime_beEnvMeasure a)
    _ = (μ.map Prod.fst).map shortPrimalReturnTime := by rw [hfst]
    _ = μ.map (fun p ↦ shortPrimalReturnTime p.1) :=
        Measure.map_map measurable_shortPrimalReturnTime measurable_fst
    _ = μ.map (fun p ↦ dualSixTermMin p.2.1) := Measure.map_congr hae_congr
    _ = (μ.map (fun p ↦ p.2.1)).map dualSixTermMin :=
        (Measure.map_map measurable_dualSixTermMin (measurable_fst.comp measurable_snd)).symm
    _ = (beEnvMeasure layeredReturnDigraph.reverse (layeredReturnDigraph.revWeight a)).map
          dualSixTermMin := by rw [hsnd]

end DualSixTermFormula

/-! ### Unconditional Return-Time Coupling and Six-Term Distributional Identity -/

section UnconditionalReturnTimeCoupling

/-- **Unconditional return-time coupling on `layeredReturnDigraph`**: for any positive
zero-divergence edge weights `a` on `layeredReturnDigraph`, there exists a probability measure `μ`
coupling `beEnvMeasure layeredReturnDigraph a` and its reversed-weight dual law via an almost-surely
time-reversal-balanced edge potential such that `primalReturnTime p.1 = dualReturnTime p.2.1` and
`primalReturnTime p.1 = dualSixTermMin p.2.1` hold `μ`-almost everywhere. -/
theorem exists_layeredReturnDigraph_returnTime_coupling {a : layeredReturnDigraph.Edge → ℝ}
    (ha : ∀ e, 0 < a e) (hdiv : ∀ v, layeredReturnDigraph.divergence a v = 0) :
    ∃ μ : Measure (Env layeredReturnDigraph × Env layeredReturnDigraph.reverse ×
      (layeredReturnDigraph.Edge → ℝ)),
      IsProbabilityMeasure μ ∧ μ.map Prod.fst = beEnvMeasure layeredReturnDigraph a ∧
      μ.map (fun p ↦ p.2.1) =
        beEnvMeasure layeredReturnDigraph.reverse (layeredReturnDigraph.revWeight a) ∧
      (∀ᵐ p ∂μ, IsTimeRevBalanced layeredReturnDigraph p.1 p.2.1 (-p.2.2)) ∧
      (∀ᵐ p ∂μ, primalReturnTime p.1 = dualReturnTime p.2.1) ∧
      (∀ᵐ p ∂μ, primalReturnTime p.1 = dualSixTermMin p.2.1) := by
  obtain ⟨μ, hprob, hfst, hsnd, -, -, hbal, -⟩ :=
    exists_beEnvMeasure_timeRev_coupling transGen_layeredReturnDigraph ha hdiv
  exact ⟨μ, hprob, hfst, hsnd, hbal,
    hbal.mono fun _ hp ↦ primalReturnTime_eq_dualReturnTime_of_isTimeRevBalanced hp,
    primalReturnTime_eq_dualSixTermMin_of_coupling hsnd hbal⟩

/-- **Unconditional six-term return-time distributional identity on `layeredReturnDigraph`**: for
any positive zero-divergence edge weights `a` on `layeredReturnDigraph`, the law of
`primalReturnTime` under `beEnvMeasure layeredReturnDigraph a` equals the law of `dualSixTermMin`
under `beEnvMeasure layeredReturnDigraph.reverse (layeredReturnDigraph.revWeight a)`. -/
theorem map_primalReturnTime_beEnvMeasure_eq {a : layeredReturnDigraph.Edge → ℝ}
    (ha : ∀ e, 0 < a e) (hdiv : ∀ v, layeredReturnDigraph.divergence a v = 0) :
    (beEnvMeasure layeredReturnDigraph a).map primalReturnTime =
      (beEnvMeasure layeredReturnDigraph.reverse (layeredReturnDigraph.revWeight a)).map
        dualSixTermMin := by
  obtain ⟨μ, -, hfst, hsnd, hbal, -, -⟩ := exists_layeredReturnDigraph_returnTime_coupling ha hdiv
  exact map_primalReturnTime_eq_map_dualSixTermMin_of_coupling hfst hsnd hbal

/-- **Unconditional return-time coupling for `balancedSection5Weights`**: for any positive
parameters `a : Fin 3 → ℝ` (`∀ k, 0 < a k`), there exists a probability measure `μ` coupling
`beEnvMeasure layeredReturnDigraph (balancedSection5Weights a)` and its reversed-weight dual law
such that `IsTimeRevBalanced layeredReturnDigraph p.1 p.2.1 (-p.2.2)`,
`primalReturnTime p.1 = dualReturnTime p.2.1`, and `primalReturnTime p.1 = dualSixTermMin p.2.1`
hold `μ`-almost everywhere. -/
theorem exists_balancedSection5Weights_returnTime_coupling {a : Fin 3 → ℝ} (ha : ∀ k, 0 < a k) :
    ∃ μ : Measure (Env layeredReturnDigraph × Env layeredReturnDigraph.reverse ×
      (layeredReturnDigraph.Edge → ℝ)),
      IsProbabilityMeasure μ ∧
      μ.map Prod.fst = beEnvMeasure layeredReturnDigraph (balancedSection5Weights a) ∧
      μ.map (fun p ↦ p.2.1) = beEnvMeasure layeredReturnDigraph.reverse
        (layeredReturnDigraph.revWeight (balancedSection5Weights a)) ∧
      (∀ᵐ p ∂μ, IsTimeRevBalanced layeredReturnDigraph p.1 p.2.1 (-p.2.2)) ∧
      (∀ᵐ p ∂μ, primalReturnTime p.1 = dualReturnTime p.2.1) ∧
      (∀ᵐ p ∂μ, primalReturnTime p.1 = dualSixTermMin p.2.1) :=
  exists_layeredReturnDigraph_returnTime_coupling (balancedSection5Weights_pos ha)
    (divergence_balancedSection5Weights_eq_zero a)

/-- **Unconditional six-term return-time distributional identity for `balancedSection5Weights`**:
for any positive parameters `a : Fin 3 → ℝ` (`∀ k, 0 < a k`), the law of `primalReturnTime` under
`beEnvMeasure layeredReturnDigraph (balancedSection5Weights a)` equals the law of `dualSixTermMin`
under `beEnvMeasure layeredReturnDigraph.reverse
(layeredReturnDigraph.revWeight (balancedSection5Weights a))`. -/
theorem map_primalReturnTime_balancedSection5Weights_eq {a : Fin 3 → ℝ} (ha : ∀ k, 0 < a k) :
    (beEnvMeasure layeredReturnDigraph (balancedSection5Weights a)).map primalReturnTime =
      (beEnvMeasure layeredReturnDigraph.reverse
        (layeredReturnDigraph.revWeight (balancedSection5Weights a))).map dualSixTermMin :=
  map_primalReturnTime_beEnvMeasure_eq (balancedSection5Weights_pos ha)
    (divergence_balancedSection5Weights_eq_zero a)

end UnconditionalReturnTimeCoupling

end Papers.arxiv_2310_17123

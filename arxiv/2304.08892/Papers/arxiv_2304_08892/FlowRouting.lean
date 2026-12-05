module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard Haeupler, D Ellis Hershkowitz,
   Zihan Tan, "Parallel Greedy Spanners", arXiv:2304.08892, https://arxiv.org/abs/2304.08892.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_08892.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Routing Characterization of Length-Constrained Expanders (`thm:flow character`)

This module proves both directions of Theorem 2 (`\label{thm:flow character}`, `main.tex:363-369`,
citing Lemma 3.16 of Haeupler–Hershkowitz–Saranurak 2022) under standard Lean axioms:

## Main results

* `Papers.«arxiv-2304.08892».flowRoutingConst`: explicit universal constant `100`.
* `Papers.«arxiv-2304.08892».isRoutable_of_isLengthExpander`: if `G` is an `(h, s)`-length
  `φ`-expander (`h ≥ 1`, `s ≥ 1`, `0 < φ < 1`), every `h`-length unit demand is routable with
  congestion at most `flowRoutingConst * log n / φ` and dilation at most `h * s`.
* `Papers.«arxiv-2304.08892».exists_not_isRoutable_of_not_isLengthExpander`: if `G` is not an
  `(h, s)`-length `φ`-expander, some `h`-length unit demand cannot be routed with congestion at
  most `1 / (2 * φ)` and dilation at most `(s / 2) * h`.
* `Papers.«arxiv-2304.08892».routing_characterization`: combined statement matching
  `\label{thm:flow character}` (`main.tex:363-369`).
-/

public section

open scoped ENNReal Finset Matrix SimpleGraph

namespace Papers.arxiv_2304_08892

variable {V : Type*}

/-- Explicit universal constant `Θ` for the routing characterization of length-constrained
expanders (`\label{thm:flow character}`, `main.tex:364`). -/
def flowRoutingConst : ℝ := 100

/-- Positive lower bound on `flowRoutingConst`. -/
lemma flowRoutingConst_pos : 0 < flowRoutingConst := by
  unfold flowRoutingConst; norm_num

/-- Value of `flowRoutingConst`. -/
lemma flowRoutingConst_eq : flowRoutingConst = 100 := by
  unfold flowRoutingConst; rfl

/-! ### Part 1: Non-Expanders Have an Unroutable Demand -/

private lemma sum_edges_eq_sum_edgeFinset_ite [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableEq (Sym2 V)] {u v : V} (p : G.Path u v) (f : Sym2 V → ℝ) :
    (p.1.edges.map f).sum = ∑ e ∈ G.edgeFinset, if e ∈ p.1.edges then f e else 0 := by
  have hnodup : p.1.edges.Nodup := p.2.edges_nodup
  rw [← Finset.sum_filter]
  have hfilt : G.edgeFinset.filter (fun e ↦ e ∈ p.1.edges) = p.1.edges.toFinset := by
    ext e
    simp only [Finset.mem_filter, List.mem_toFinset, SimpleGraph.mem_edgeFinset]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨SimpleGraph.Walk.edges_subset_edgeSet p.1 h, h⟩⟩
  rw [hfilt, List.sum_toFinset f hnodup]

/-- Second part of `\label{thm:flow character}` (`main.tex:367`): if `(G, len)` (with positive
edge lengths) is not a `cap`-bounded `(h, s)`-length `φ`-expander, then some `h`-length
`cap`-bounded demand cannot be routed with congestion `1 / (2 * φ)` and dilation `(s / 2) * h`. -/
theorem exists_not_isRoutable_of_not_isCapLengthExpander [Fintype V]
    {G : SimpleGraph V} {len : Sym2 V → ℝ} (hlen : ∀ e ∈ G.edgeSet, 0 < len e)
    {cap : V → ℝ} {h s : ℕ} (hh : 1 ≤ h) (hs : 1 ≤ s) {φ : ℝ}
    (hnot : ¬ IsCapLengthExpander G len cap h s φ) :
    ∃ D : Demand V, D.IsCapBounded cap ∧ D.IsHLength G len (h : ℝ) ∧
      ¬ IsRoutable G len D (1 / (2 * φ)) (((s : ℝ) / 2) * (h : ℝ)) := by
  classical
  rw [isCapLengthExpander_iff] at hnot
  push Not at hnot
  obtain ⟨C, D, hcap, hDlen, hsep_pos, hspars_lt⟩ := hnot
  refine ⟨D, hcap, hDlen, ?_⟩
  rw [isRoutable_iff]
  rintro ⟨F, hcong, hdil, hrouted⟩
  have hhs_nat : 1 ≤ h * s := Nat.mul_pos (by omega) (by omega)
  have hhs_pos : (0 : ℝ) < ((h * s : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < h * s)
  have hC_lt : C.size < φ * sepDemand G len (h * s) C D := by
    rw [cutSparsity_eq] at hspars_lt
    exact (div_lt_iff₀ hsep_pos).mp hspars_lt
  have hφ_pos : 0 < φ := by
    by_contra hle
    push Not at hle
    have : φ * sepDemand G len (h * s) C D ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hle hsep_pos.le
    linarith [C.size_nonneg]
  let _ : ∀ u v, Fintype (G.Path u v) := fun _ _ ↦ Fintype.ofFinite _
  -- Step 1: On every separated pair (u, v) and flow-path p with F(p) > 0, ∑_{e ∈ p} C(e) > 1/2.
  have hpath_cut : ∀ (u v : V),
      ENNReal.ofReal ((h * s : ℕ) : ℝ) < cutDist G len (h * s) C u v →
      ∀ (p : G.Path u v), 0 < F.val p →
        (1 / 2 : ℝ) * F.val p <
          F.val p * (∑ e ∈ G.edgeFinset, if e ∈ p.1.edges then C.val e else 0) := by
    intro u v hsep_uv p hp_pos
    have hsep_apply : ENNReal.ofReal ((h * s : ℕ) : ℝ) < wdist G (applyCutLen len C) u v :=
      (ofReal_lt_cutDist_iff_applyCutLen hlen hhs_nat C u v).mp hsep_uv
    have hlenC0 : ∀ e ∈ G.edgeSet, 0 ≤ applyCutLen len C e := fun e he ↦ by
      rw [applyCutLen_eq]
      exact add_nonneg (hlen e he).le (mul_nonneg (Nat.cast_nonneg _) (C.val_nonneg e))
    have hgt := (ofReal_lt_wdist_iff hlenC0 (Nat.cast_nonneg _)).mp hsep_apply p
    have hsplit : walkLen (applyCutLen len C) p.1 =
        walkLen len p.1 + ((h * s : ℕ) : ℝ) * (p.1.edges.map C.val).sum := by
      rw [walkLen_eq_sum_edges, walkLen_eq_sum_edges]
      clear hgt hsep_apply hsep_uv
      induction p.1.edges with
      | nil => simp
      | cons e es ih =>
        simp only [List.map_cons, List.sum_cons, applyCutLen_eq, ih]
        ring
    have hdil_p : walkLen len p.1 ≤ ((h * s : ℕ) : ℝ) / 2 := by
      have h1 := (MulticommodityFlow.hasDilation_iff.mp hdil) u v p hp_pos
      have hcast : ((h * s : ℕ) : ℝ) / 2 = ((s : ℝ) / 2) * (h : ℝ) := by push_cast; ring
      linarith
    have hsum_gt : (1 / 2 : ℝ) < (p.1.edges.map C.val).sum := by
      have : ((h * s : ℕ) : ℝ) / 2 < ((h * s : ℕ) : ℝ) * (p.1.edges.map C.val).sum := by
        linarith
      nlinarith
    rw [sum_edges_eq_sum_edgeFinset_ite p C.val] at hsum_gt
    exact mul_lt_mul_of_pos_right hsum_gt hp_pos |> fun h' ↦ by linarith
  -- Step 2: There exists at least one separated pair and positive flow-path (sepDemand > 0).
  have hsep_eq : sepDemand G len (h * s) C D =
      ∑ u : V, ∑ v : V, if ENNReal.ofReal ((h * s : ℕ) : ℝ) < cutDist G len (h * s) C u v then
        ∑ p : G.Path u v, F.val p else 0 := by
    rw [sepDemand_eq_sum]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs
    · have hval : D.val u v = F.routedDemand.val u v := by rw [hrouted]
      rw [hval, MulticommodityFlow.routedDemand_val]
    · rfl
  have hex_pos : ∃ (u v : V) (p : G.Path u v),
      ENNReal.ofReal ((h * s : ℕ) : ℝ) < cutDist G len (h * s) C u v ∧ 0 < F.val p := by
    by_contra hnone
    push Not at hnone
    have hzero : sepDemand G len (h * s) C D = 0 := by
      rw [hsep_eq]
      refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
      split_ifs with hsep_uv
      · exact Finset.sum_eq_zero fun p _ ↦
          le_antisymm (hnone u v p hsep_uv) (F.nonneg p)
      · rfl
    linarith
  -- Step 3: Sum over all separated pairs and flow-paths to get strict inequality.
  have hstrict : (1 / 2 : ℝ) * sepDemand G len (h * s) C D <
      ∑ u : V, ∑ v : V, ∑ p : G.Path u v,
        F.val p * (∑ e ∈ G.edgeFinset, if e ∈ p.1.edges then C.val e else 0) := by
    rw [hsep_eq, Finset.mul_sum]
    obtain ⟨u₀, v₀, p₀, hsep₀, hp₀⟩ := hex_pos
    refine Finset.sum_lt_sum (fun u _ ↦ ?_) ⟨u₀, Finset.mem_univ _, ?_⟩
    · rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun v _ ↦ ?_
      split_ifs with hsep_uv
      · rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun p _ ↦ ?_
        rcases lt_or_eq_of_le (F.nonneg p) with hpos | h0
        · exact (hpath_cut u v hsep_uv p hpos).le
        · rw [← h0]; simp
      · rw [mul_zero]
        exact Finset.sum_nonneg fun p _ ↦ mul_nonneg (F.nonneg p)
          (Finset.sum_nonneg fun e _ ↦ by split_ifs <;> [exact C.val_nonneg e; exact le_rfl])
    · rw [Finset.mul_sum]
      refine Finset.sum_lt_sum (fun v _ ↦ ?_) ⟨v₀, Finset.mem_univ _, ?_⟩
      · split_ifs with hsep_uv
        · rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun p _ ↦ ?_
          rcases lt_or_eq_of_le (F.nonneg p) with hpos | h0
          · exact (hpath_cut u₀ v hsep_uv p hpos).le
          · rw [← h0]; simp
        · rw [mul_zero]
          exact Finset.sum_nonneg fun p _ ↦ mul_nonneg (F.nonneg p)
            (Finset.sum_nonneg fun e _ ↦ by split_ifs <;> [exact C.val_nonneg e; exact le_rfl])
      · have hite : (if ENNReal.ofReal ((h * s : ℕ) : ℝ) < cutDist G len (h * s) C u₀ v₀ then
            ∑ p : G.Path u₀ v₀, F.val p else 0) = ∑ p : G.Path u₀ v₀, F.val p := by
          simp only [hsep₀, ↓reduceIte]
        rw [hite, Finset.mul_sum]
        refine Finset.sum_lt_sum (fun p _ ↦ ?_)
          ⟨p₀, Finset.mem_univ _, hpath_cut u₀ v₀ hsep₀ p₀ hp₀⟩
        rcases lt_or_eq_of_le (F.nonneg p) with hpos | h0
        · exact (hpath_cut u₀ v₀ hsep₀ p hpos).le
        · rw [← h0]; simp
  -- Step 4: Swap sums to express the RHS as ∑_e C(e) * congestion_F(e) ≤ |C| * (1 / (2 * φ)).
  have hswap : (∑ u : V, ∑ v : V, ∑ p : G.Path u v,
        F.val p * (∑ e ∈ G.edgeFinset, if e ∈ p.1.edges then C.val e else 0)) =
      ∑ e ∈ G.edgeFinset, C.val e * F.edgeCongestion e := by
    have h1 : ∀ u v (p : G.Path u v),
        F.val p * (∑ e ∈ G.edgeFinset, if e ∈ p.1.edges then C.val e else 0) =
        ∑ e ∈ G.edgeFinset, C.val e * (if e ∈ p.1.edges then F.val p else 0) := by
      intro u v p
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      split_ifs <;> ring
    simp_rw [h1]
    calc ∑ u : V, ∑ v : V, ∑ p : G.Path u v,
            ∑ e ∈ G.edgeFinset, C.val e * (if e ∈ p.1.edges then F.val p else 0)
        = ∑ u : V, ∑ v : V, ∑ e ∈ G.edgeFinset,
            ∑ p : G.Path u v, C.val e * (if e ∈ p.1.edges then F.val p else 0) := by
          refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ Finset.sum_comm
      _ = ∑ u : V, ∑ e ∈ G.edgeFinset, ∑ v : V,
            ∑ p : G.Path u v, C.val e * (if e ∈ p.1.edges then F.val p else 0) := by
          refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm
      _ = ∑ e ∈ G.edgeFinset, ∑ u : V, ∑ v : V,
            ∑ p : G.Path u v, C.val e * (if e ∈ p.1.edges then F.val p else 0) := Finset.sum_comm
      _ = ∑ e ∈ G.edgeFinset, C.val e * F.edgeCongestion e := by
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [MulticommodityFlow.edgeCongestion_eq_sum F e, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [Finset.mul_sum]
  have hupper : ∑ e ∈ G.edgeFinset, C.val e * F.edgeCongestion e ≤
      C.size * (1 / (2 * φ)) := by
    rw [MovingCut.size_eq_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun e he ↦ ?_
    exact mul_le_mul_of_nonneg_left
      ((MulticommodityFlow.hasCongestion_iff.mp hcong).2 e (G.mem_edgeFinset.mp he))
      (C.val_nonneg e)
  have hbound : C.size * (1 / (2 * φ)) < (1 / 2 : ℝ) * sepDemand G len (h * s) C D := by
    have hpos_inv : 0 < 1 / (2 * φ) := by positivity
    have hmul := mul_lt_mul_of_pos_right hC_lt hpos_inv
    have hsimp : φ * sepDemand G len (h * s) C D * (1 / (2 * φ)) =
        (1 / 2 : ℝ) * sepDemand G len (h * s) C D := by
      field_simp
    linarith
  linarith

/-- Specialization of `exists_not_isRoutable_of_not_isCapLengthExpander` to unit demands
(`IsLengthExpander`). -/
theorem exists_not_isRoutable_of_not_isLengthExpander [Fintype V]
    {G : SimpleGraph V} {len : Sym2 V → ℝ} (hlen : ∀ e ∈ G.edgeSet, 0 < len e)
    {h s : ℕ} (hh : 1 ≤ h) (hs : 1 ≤ s) {φ : ℝ}
    (hnot : ¬ IsLengthExpander G len h s φ) :
    ∃ D : Demand V, D.IsUnit G ∧ D.IsHLength G len (h : ℝ) ∧
      ¬ IsRoutable G len D (1 / (2 * φ)) (((s : ℝ) / 2) * (h : ℝ)) := by
  rw [isLengthExpander_iff] at hnot
  obtain ⟨D, hcap, hDlen, hnr⟩ :=
    exists_not_isRoutable_of_not_isCapLengthExpander hlen hh hs hnot
  exact ⟨D, Demand.isUnit_iff.mpr hcap, hDlen, hnr⟩

/-! ### Part 2: Length-Constrained Expanders Have Good Routings (Farkas Duality) -/

/-- Auxiliary: if there is a nonnegative path assignment `x` with congestion `≤ η` and routed
demand `≥ D(u, v)` on every pair `(u, v)`, then `D` is routable with congestion `≤ η` and
dilation `≤ bound`. -/
private lemma isRoutable_of_superflow [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {len : Sym2 V → ℝ} {D : Demand V} {η bound : ℝ} (hη : 0 ≤ η)
    [∀ u v, Fintype (G.Path u v)]
    (x : ∀ {u v : V}, G.Path u v → ℝ)
    (hx_nn : ∀ {u v : V} (p : G.Path u v), 0 ≤ x p)
    (hx_dil : ∀ {u v : V} (p : G.Path u v), 0 < x p → walkLen len p.1 ≤ bound)
    (hx_cong : ∀ e ∈ G.edgeSet,
      (∑ u : V, ∑ v : V, ∑ p : G.Path u v, if e ∈ p.1.edges then x p else 0) ≤ η)
    (hx_dem : ∀ u v : V, D.val u v ≤ ∑ p : G.Path u v, x p) :
    IsRoutable G len D η bound := by
  let S : V → V → ℝ := fun u v ↦ ∑ p : G.Path u v, x p
  let scale : V → V → ℝ := fun u v ↦ if S u v = 0 then 0 else D.val u v / S u v
  have hS_nn : ∀ u v, 0 ≤ S u v := fun u v ↦ Finset.sum_nonneg fun p _ ↦ hx_nn p
  have hscale_nn : ∀ u v, 0 ≤ scale u v := fun u v ↦ by
    dsimp only [scale]
    split_ifs
    · exact le_rfl
    · exact div_nonneg (D.nonneg u v) (hS_nn u v)
  have hscale_le : ∀ u v, scale u v ≤ 1 := fun u v ↦ by
    dsimp only [scale]
    split_ifs with h0
    · norm_num
    · have hSpos : 0 < S u v := lt_of_le_of_ne (hS_nn u v) (Ne.symm h0)
      exact (div_le_one hSpos).mpr (hx_dem u v)
  let F : MulticommodityFlow G :=
    { val := fun {u v} p ↦ scale u v * x p
      nonneg := fun {u v} p ↦ mul_nonneg (hscale_nn u v) (hx_nn p) }
  rw [isRoutable_iff]
  refine ⟨F, MulticommodityFlow.hasCongestion_iff.mpr ⟨hη, ?_⟩,
    MulticommodityFlow.hasDilation_iff.mpr ?_, ?_⟩
  · intro e he
    have hle : F.edgeCongestion e ≤
        ∑ u : V, ∑ v : V, ∑ p : G.Path u v, if e ∈ p.1.edges then x p else 0 := by
      rw [MulticommodityFlow.edgeCongestion_eq_sum F e]
      refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
      refine Finset.sum_le_sum fun p _ ↦ ?_
      split_ifs
      · simpa [F] using mul_le_of_le_one_left (hx_nn p) (hscale_le u v)
      · exact le_rfl
    exact hle.trans (hx_cong e he)
  · intro u v p hp
    have hxp : 0 < x p := by
      by_contra hle
      push Not at hle
      have hx0 : x p = 0 := le_antisymm hle (hx_nn p)
      simp [F, hx0] at hp
    exact hx_dil p hxp
  · ext u v
    rw [MulticommodityFlow.routedDemand_val F u v]
    simp only [F, ← Finset.mul_sum]
    change scale u v * S u v = D.val u v
    dsimp only [scale]
    split_ifs with h0
    · have hDle : D.val u v ≤ 0 := h0 ▸ hx_dem u v
      linarith [D.nonneg u v]
    · exact div_mul_cancel₀ (D.val u v) h0

/-- Numeric lower bound `2 / 3 < Real.log 2`. -/
private lemma two_thirds_lt_log_two : (2 / 3 : ℝ) < Real.log 2 := by
  have hexp : Real.exp (2 / 3 : ℝ) < 2 := by
    have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have h2 : Real.exp (2 / 3 : ℝ) ^ 3 = Real.exp 2 := by
      rw [← Real.exp_nat_mul]; norm_num
    have h3 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    have h4 : Real.exp 2 < 8 := by nlinarith [Real.exp_pos 1]
    have h5 : Real.exp (2 / 3 : ℝ) ^ 3 < (2 : ℝ) ^ 3 := by linarith
    by_contra hge
    push Not at hge
    have hpow : (2 : ℝ) ^ 3 ≤ Real.exp (2 / 3 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by norm_num) hge 3
    linarith
  have hlog := Real.log_lt_log (Real.exp_pos _) hexp
  rwa [Real.log_exp] at hlog

/-- Level-set rounding of a dual solution `(xe, y)` against a length-constrained expander: for
every threshold `τ > 0`, the demand on pairs with `y(u, v) ≥ τ` satisfies
`τ * ∑_{y(u,v) ≥ τ} D(u,v) ≤ (8 / φ) * ∑_{e ∈ E} xe(e)`. -/
private lemma dual_level_set_bound [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {len : Sym2 V → ℝ}
    (hlen : ∀ e ∈ G.edgeSet, 1 ≤ len e)
    {h s : ℕ} (hh : 1 ≤ h) (hs : 1 ≤ s) {φ : ℝ} (hφ_pos : 0 < φ)
    (hexp_cap : IsCapLengthExpander G len (fun v ↦ ((G.neighborSet v).ncard : ℝ)) h s φ)
    {D : Demand V} (hcap_unit : D.IsCapBounded (fun v ↦ ((G.neighborSet v).ncard : ℝ)))
    (hDlen : D.IsHLength G len (h : ℝ))
    (xe : Sym2 V → ℝ) (y : V → V → ℝ)
    (hxe_nn : ∀ e : Sym2 V, 0 ≤ xe e)
    (hdual_feas : ∀ (u v : V) (p : G.Path u v),
      walkLen len p.1 ≤ ((h * s : ℕ) : ℝ) → y u v ≤ (p.1.edges.map xe).sum)
    {τ : ℝ} (hτ : 0 < τ) :
    τ * (∑ u : V, ∑ v : V, if τ ≤ y u v then D.val u v else 0) ≤
      (8 / φ) * (∑ e ∈ G.edgeFinset, xe e) := by
  classical
  have hlen_pos : ∀ e ∈ G.edgeSet, 0 < len e := fun e he ↦ lt_of_lt_of_le zero_lt_one (hlen e he)
  have hlen_nn : ∀ e ∈ G.edgeSet, 0 ≤ len e := fun e he ↦ (hlen_pos e he).le
  have hhs_nat : 1 ≤ h * s := Nat.mul_pos (by omega) (by omega)
  have hhs_pos : (0 : ℝ) < ((h * s : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < h * s)
  set X : ℝ := ∑ e ∈ G.edgeFinset, xe e
  let L : ℕ := h * s
  have hLpos : (L : ℝ) ≠ 0 := hhs_pos.ne'
  let Cτ : MovingCut G L :=
    { steps := fun e ↦
        if e ∈ G.edgeFinset then
          if xe e < τ / (2 * (L : ℝ)) then 0
          else min L (Nat.ceil ((L : ℝ) * (4 * xe e / τ)))
        else 0
      le_L := fun e ↦ by
        split_ifs
        · exact Nat.zero_le L
        · exact Nat.min_le_left _ _
        · exact Nat.zero_le L
      support_subset := fun e hne ↦ by
        by_contra hnot
        have hnotF : e ∉ G.edgeFinset := fun hf ↦ hnot (G.mem_edgeFinset.mp hf)
        simp [hnotF] at hne }
  -- Bound |Cτ| ≤ (8 / τ) * X.
  have hC_size : Cτ.size ≤ (8 / τ) * X := by
    rw [MovingCut.size_eq_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun e he ↦ ?_
    rw [MovingCut.val_eq]
    dsimp only [Cτ]
    split_ifs with hlt
    · simp only [Nat.cast_zero, zero_div]
      exact mul_nonneg (div_nonneg (by norm_num) hτ.le) (hxe_nn e)
    · push Not at hlt
      set z : ℝ := (L : ℝ) * (4 * xe e / τ)
      have hz_ge : 2 ≤ z := by
        have h1' : τ / (2 * (L : ℝ)) ≤ xe e := hlt
        have h2 : τ ≤ 2 * (L : ℝ) * xe e := by
          have hden : 0 < 2 * (L : ℝ) := by positivity
          have := (div_le_iff₀ hden).mp h1'
          linarith
        have h3 : 2 * τ ≤ (L : ℝ) * (4 * xe e) := by linarith
        have h4 : 2 ≤ (L : ℝ) * (4 * xe e) / τ := (le_div_iff₀ hτ).mpr h3
        have h5 : z = (L : ℝ) * (4 * xe e) / τ := by dsimp [z]; ring
        linarith
      have hceil_le : (Nat.ceil z : ℝ) ≤ 2 * z := by
        have hlt1 : (Nat.ceil z : ℝ) < z + 1 := Nat.ceil_lt_add_one (by linarith)
        linarith
      have hmin_le : ((min L (Nat.ceil z) : ℕ) : ℝ) ≤ 2 * z :=
        (Nat.cast_le.mpr (Nat.min_le_right _ _)).trans hceil_le
      have hdiv : ((min L (Nat.ceil z) : ℕ) : ℝ) / (L : ℝ) ≤ 2 * z / (L : ℝ) :=
        div_le_div_of_nonneg_right hmin_le hhs_pos.le
      have hsimp : 2 * z / (L : ℝ) = (8 / τ) * xe e := by
        dsimp only [z]
        field_simp [hLpos, hτ.ne']
        ring
      linarith
  -- Every pair (u, v) with τ ≤ y(u, v) is L-separated by Cτ.
  have hsep_pair : ∀ u v : V, τ ≤ y u v →
      ENNReal.ofReal (L : ℝ) < cutDist G len L Cτ u v := by
    intro u v hyτ
    rw [ofReal_lt_cutDist_iff_applyCutLen hlen_pos hhs_nat Cτ u v]
    have hlenC0 : ∀ e ∈ G.edgeSet, 0 ≤ applyCutLen len Cτ e := fun e he ↦ by
      rw [applyCutLen_eq]
      exact add_nonneg (hlen_nn e he) (mul_nonneg (Nat.cast_nonneg _) (Cτ.val_nonneg e))
    rw [ofReal_lt_wdist_iff hlenC0 (Nat.cast_nonneg _)]
    intro p
    by_cases hp_long : (L : ℝ) < walkLen len p.1
    · have hle : walkLen len p.1 ≤ walkLen (applyCutLen len Cτ) p.1 :=
        walkLen_mono (fun e _ ↦ by
          rw [applyCutLen_eq]
          linarith [mul_nonneg (Nat.cast_nonneg L) (Cτ.val_nonneg e)]) p.1
      linarith
    · push Not at hp_long
      have hsum_xe : τ ≤ (p.1.edges.map xe).sum := hyτ.trans (hdual_feas u v p hp_long)
      have hp_len_le : (p.1.length : ℝ) ≤ (L : ℝ) :=
        (length_le_walkLen hlen p.1).trans hp_long
      let smallSum : ℝ :=
        (p.1.edges.map fun e ↦ if xe e < τ / (2 * (L : ℝ)) then xe e else 0).sum
      let largeSum : ℝ :=
        (p.1.edges.map fun e ↦ if xe e < τ / (2 * (L : ℝ)) then 0 else xe e).sum
      have hsplit_sum : (p.1.edges.map xe).sum = smallSum + largeSum := by
        dsimp only [smallSum, largeSum]
        induction p.1.edges with
        | nil => simp
        | cons e es ih =>
          simp only [List.map_cons, List.sum_cons, ih]
          split_ifs <;> ring
      have hsmall_lt : smallSum < τ / 2 := by
        have hbound_small : ∀ l : List (Sym2 V),
            (l.map fun e ↦ if xe e < τ / (2 * (L : ℝ)) then xe e else 0).sum ≤
              (l.length : ℝ) * (τ / (2 * (L : ℝ))) := by
          intro l
          induction l with
          | nil => simp
          | cons e es ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
            have he_le : (if xe e < τ / (2 * (L : ℝ)) then xe e else 0) ≤
                τ / (2 * (L : ℝ)) := by
              split_ifs with h1
              · exact h1.le
              · positivity
            linarith
        by_cases hex_small : ∃ e ∈ p.1.edges, xe e < τ / (2 * (L : ℝ))
        · have hstrict_small : ∀ l : List (Sym2 V),
              (∃ e ∈ l, xe e < τ / (2 * (L : ℝ))) →
              (l.map fun e ↦ if xe e < τ / (2 * (L : ℝ)) then xe e else 0).sum <
                (l.length : ℝ) * (τ / (2 * (L : ℝ))) := by
            intro l
            induction l with
            | nil => rintro ⟨_, h, _⟩; simp at h
            | cons e es ih =>
              rintro ⟨e', he', hlt'⟩
              simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
                Nat.cast_one]
              rcases List.mem_cons.mp he' with rfl | hmem
              · have hite : (if xe e' < τ / (2 * (L : ℝ)) then xe e' else 0) = xe e' := by
                  simp only [hlt', ↓reduceIte]
                rw [hite]
                have := hbound_small es
                linarith
              · have he_le : (if xe e < τ / (2 * (L : ℝ)) then xe e else 0) ≤
                    τ / (2 * (L : ℝ)) := by
                  split_ifs with h1
                  · exact h1.le
                  · positivity
                have := ih ⟨e', hmem, hlt'⟩
                linarith
          have hlt1 := hstrict_small p.1.edges hex_small
          rw [SimpleGraph.Walk.length_edges] at hlt1
          have hle2 : (p.1.length : ℝ) * (τ / (2 * (L : ℝ))) ≤
              (L : ℝ) * (τ / (2 * (L : ℝ))) :=
            mul_le_mul_of_nonneg_right hp_len_le (by positivity)
          have hsimp : (L : ℝ) * (τ / (2 * (L : ℝ))) = τ / 2 := by
            field_simp [hLpos]
          linarith
        · push Not at hex_small
          have h0 : smallSum = 0 := by
            dsimp only [smallSum]
            have hzero_list : ∀ l : List (Sym2 V),
                (∀ e ∈ l, ¬ xe e < τ / (2 * (L : ℝ))) →
                (l.map fun e ↦ if xe e < τ / (2 * (L : ℝ)) then xe e else 0).sum = 0 := by
              intro l hl
              induction l with
              | nil => simp
              | cons e es ih =>
                have hhead : (if xe e < τ / (2 * (L : ℝ)) then xe e else 0) = 0 := by
                  split_ifs with hlt
                  · exact absurd hlt (hl e List.mem_cons_self)
                  · rfl
                simp only [List.map_cons, List.sum_cons, hhead, zero_add]
                exact ih fun e' he' ↦ hl e' (List.mem_cons_of_mem _ he')
            exact hzero_list p.1.edges fun e he ↦ not_lt.mpr (hex_small e he)
          linarith
      have hlarge_gt : τ / 2 < largeSum := by linarith
      by_cases hcap_hit : ∃ e ∈ p.1.edges, Cτ.steps e = L
      · obtain ⟨e, he_p, hstep⟩ := hcap_hit
        have heG : e ∈ G.edgeSet := SimpleGraph.Walk.edges_subset_edgeSet p.1 he_p
        have he_gt : (L : ℝ) < applyCutLen len Cτ e := by
          rw [applyCutLen_eq, MovingCut.val_eq, hstep, mul_div_cancel₀ _ hhs_pos.ne']
          linarith [hlen e heG]
        have hle_sum : applyCutLen len Cτ e ≤ walkLen (applyCutLen len Cτ) p.1 := by
          rw [walkLen_eq_sum_edges]
          exact List.single_le_sum (fun x hx ↦ by
            obtain ⟨e', he', rfl⟩ := List.mem_map.mp hx
            exact hlenC0 e' (SimpleGraph.Walk.edges_subset_edgeSet p.1 he'))
            (applyCutLen len Cτ e) (List.mem_map_of_mem he_p)
        linarith
      · push Not at hcap_hit
        have hterm_ge : ∀ e ∈ p.1.edges,
            ((L : ℝ) * (4 / τ)) * (if xe e < τ / (2 * (L : ℝ)) then 0 else xe e) ≤
              applyCutLen len Cτ e := by
          intro e he_p
          have heG : e ∈ G.edgeSet := SimpleGraph.Walk.edges_subset_edgeSet p.1 he_p
          have heF : e ∈ G.edgeFinset := G.mem_edgeFinset.mpr heG
          split_ifs with hlt
          · rw [mul_zero]
            exact hlenC0 e heG
          · have hneL : Cτ.steps e ≠ L := hcap_hit e he_p
            have hstep_eq : Cτ.steps e = Nat.ceil ((L : ℝ) * (4 * xe e / τ)) := by
              have hdef : Cτ.steps e = min L (Nat.ceil ((L : ℝ) * (4 * xe e / τ))) := by
                simp [Cτ, heF, hlt]
              rw [hdef] at hneL ⊢
              rcases min_cases L (Nat.ceil ((L : ℝ) * (4 * xe e / τ))) with ⟨h1, _⟩ | ⟨h2, _⟩
              · exact absurd h1 hneL
              · exact h2
            have hceil_ge : (L : ℝ) * (4 * xe e / τ) ≤ (Cτ.steps e : ℝ) := by
              rw [hstep_eq]
              exact Nat.le_ceil _
            rw [applyCutLen_eq, MovingCut.val_eq, mul_div_cancel₀ _ hhs_pos.ne']
            have h1 : ((L : ℝ) * (4 / τ)) * xe e = (L : ℝ) * (4 * xe e / τ) := by ring
            linarith [hlen e heG]
        have hsum_ge : ((L : ℝ) * (4 / τ)) * largeSum ≤ walkLen (applyCutLen len Cτ) p.1 := by
          rw [walkLen_eq_sum_edges]
          dsimp only [largeSum]
          have hmul_list : ∀ l : List (Sym2 V),
              (∀ e ∈ l, ((L : ℝ) * (4 / τ)) *
                (if xe e < τ / (2 * (L : ℝ)) then 0 else xe e) ≤ applyCutLen len Cτ e) →
              ((L : ℝ) * (4 / τ)) *
                (l.map fun e ↦ if xe e < τ / (2 * (L : ℝ)) then 0 else xe e).sum ≤
                (l.map (applyCutLen len Cτ)).sum := by
            intro l hl
            induction l with
            | nil => simp
            | cons e es ih =>
              simp only [List.map_cons, List.sum_cons, mul_add]
              exact add_le_add (hl e List.mem_cons_self)
                (ih fun e' he' ↦ hl e' (List.mem_cons_of_mem _ he'))
          exact hmul_list p.1.edges hterm_ge
        have h2L : 2 * (L : ℝ) < ((L : ℝ) * (4 / τ)) * largeSum := by
          have hpos_fac : 0 < (L : ℝ) * (4 / τ) := by positivity
          have hmul := mul_lt_mul_of_pos_left hlarge_gt hpos_fac
          have hsimp : (L : ℝ) * (4 / τ) * (τ / 2) = 2 * (L : ℝ) := by
            field_simp [hτ.ne']
            ring
          linarith
        linarith
  -- Combine |Cτ| ≤ (8/τ) * X, separation, and expansion.
  have hsep_ge : (∑ u : V, ∑ v : V, if τ ≤ y u v then D.val u v else 0) ≤
      sepDemand G len L Cτ D := by
    rw [sepDemand_eq_sum]
    refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (hsep_pair u v h1) h2
    · exact D.nonneg u v
    · exact le_rfl
  have hexp_mul := (isCapLengthExpander_iff_mul.mp hexp_cap) Cτ D hcap_unit hDlen
  have h1 : φ * (∑ u : V, ∑ v : V, if τ ≤ y u v then D.val u v else 0) ≤ (8 / τ) * X :=
    (mul_le_mul_of_nonneg_left hsep_ge hφ_pos.le).trans (hexp_mul.trans hC_size)
  have h2 : τ * (φ * (∑ u : V, ∑ v : V, if τ ≤ y u v then D.val u v else 0)) ≤ 8 * X := by
    have := mul_le_mul_of_nonneg_left h1 hτ.le
    have hsimp : τ * ((8 / τ) * X) = 8 * X := by field_simp [hτ.ne']
    linarith
  have h3 : φ * (τ * (∑ u : V, ∑ v : V, if τ ≤ y u v then D.val u v else 0)) ≤ 8 * X := by
    linarith
  have h4 := (le_div_iff₀' hφ_pos).mpr h3
  have hsimp2 : 8 * X / φ = (8 / φ) * X := by ring
  linarith

/-- Geometric level-set aggregation of `dual_level_set_bound`: no dual solution `(xe, y)` can
violate `∑ D(u,v) * y(u,v) ≤ (flowRoutingConst * log n / φ) * ∑ xe(e)`. -/
private lemma dual_sum_le_of_expander [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {len : Sym2 V → ℝ}
    (hlen : ∀ e ∈ G.edgeSet, 1 ≤ len e)
    {h s : ℕ} (hh : 1 ≤ h) (hs : 1 ≤ s) {φ : ℝ} (hφ_pos : 0 < φ) (hφ_lt : φ < 1)
    (hn2 : 2 ≤ Fintype.card V)
    (hexp_cap : IsCapLengthExpander G len (fun v ↦ ((G.neighborSet v).ncard : ℝ)) h s φ)
    {D : Demand V} (hcap_unit : D.IsCapBounded (fun v ↦ ((G.neighborSet v).ncard : ℝ)))
    (hDlen : D.IsHLength G len (h : ℝ))
    (xe : Sym2 V → ℝ) (y : V → V → ℝ)
    (hxe_nn : ∀ e : Sym2 V, 0 ≤ xe e)
    (hdual_feas : ∀ (u v : V) (p : G.Path u v),
      walkLen len p.1 ≤ ((h * s : ℕ) : ℝ) → y u v ≤ (p.1.edges.map xe).sum) :
    ∑ u : V, ∑ v : V, D.val u v * y u v ≤
      (flowRoutingConst * Real.log (Fintype.card V) / φ) * (∑ e ∈ G.edgeFinset, xe e) := by
  classical
  have hlen_nn : ∀ e ∈ G.edgeSet, 0 ≤ len e :=
    fun e he ↦ (lt_of_lt_of_le zero_lt_one (hlen e he)).le
  set n : ℕ := Fintype.card V
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hlog2 : (2 / 3 : ℝ) < Real.log 2 := two_thirds_lt_log_two
  have hlog2_pos : 0 < Real.log 2 := by linarith
  have hlogn : (2 / 3 : ℝ) < Real.log (n : ℝ) :=
    lt_of_lt_of_le hlog2 (Real.log_le_log (by norm_num) hn_real)
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  set η : ℝ := flowRoutingConst * Real.log (n : ℝ) / φ
  have hη_nn : 0 ≤ η := div_nonneg (mul_nonneg flowRoutingConst_pos.le hlogn_pos.le) hφ_pos.le
  set X : ℝ := ∑ e ∈ G.edgeFinset, xe e
  have hX_nn : 0 ≤ X := Finset.sum_nonneg fun e _ ↦ hxe_nn e
  let Spos : Finset (V × V) := Finset.univ.filter fun uv ↦ 0 < D.val uv.1 uv.2
  by_cases hSpos_ne : Spos.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty] at hSpos_ne
    have hsum0 : ∑ u : V, ∑ v : V, D.val u v * y u v = 0 := by
      refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
      have hnot : (u, v) ∉ Spos := by simp [hSpos_ne]
      simp only [Spos, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
      have hD0 : D.val u v = 0 := le_antisymm hnot (D.nonneg u v)
      simp [hD0]
    rw [hsum0]
    exact mul_nonneg hη_nn hX_nn
  obtain ⟨uv_max, huv_mem, huv_max⟩ :=
    Finset.exists_max_image Spos (fun uv ↦ y uv.1 uv.2) hSpos_ne
  set ymax : ℝ := y uv_max.1 uv_max.2
  by_cases hymax_pos : 0 < ymax
  swap
  · push Not at hymax_pos
    have hsum0 : ∑ u : V, ∑ v : V, D.val u v * y u v ≤ 0 := by
      refine Finset.sum_nonpos fun u _ ↦ Finset.sum_nonpos fun v _ ↦ ?_
      rcases lt_or_eq_of_le (D.nonneg u v) with hpos | h0
      · have hy_le : y u v ≤ ymax := huv_max (u, v) (by simp [Spos, hpos])
        exact mul_nonpos_of_nonneg_of_nonpos hpos.le (hy_le.trans hymax_pos)
      · rw [← h0, zero_mul]
    exact hsum0.trans (mul_nonneg hη_nn hX_nn)
  have hymax_le_X : ymax ≤ X := by
    have hDpos : 0 < D.val uv_max.1 uv_max.2 := (Finset.mem_filter.mp huv_mem).2
    have hdist_le : wdist G len uv_max.1 uv_max.2 ≤ ENNReal.ofReal ((h * s : ℕ) : ℝ) := by
      refine ((Demand.isHLength_iff.mp hDlen) uv_max.1 uv_max.2 hDpos).trans
        (ENNReal.ofReal_le_ofReal ?_)
      exact_mod_cast Nat.le_mul_of_pos_right h (by omega : 0 < s)
    obtain ⟨p₀, hp₀⟩ := (wdist_le_ofReal_iff hlen_nn (Nat.cast_nonneg _)).mp hdist_le
    have h1 := hdual_feas uv_max.1 uv_max.2 p₀ hp₀
    rw [sum_edges_eq_sum_edgeFinset_ite p₀ xe] at h1
    refine h1.trans (Finset.sum_le_sum fun e _ ↦ ?_)
    split_ifs
    · exact le_rfl
    · exact hxe_nn e
  set K : ℕ := Nat.ceil (2 * Real.log (n : ℝ) / Real.log 2)
  have h2K_ge : (n : ℝ) ^ 2 ≤ (2 : ℝ) ^ K := by
    have hK_ge : 2 * Real.log (n : ℝ) / Real.log 2 ≤ (K : ℝ) := Nat.le_ceil _
    have hmul : 2 * Real.log (n : ℝ) ≤ (K : ℝ) * Real.log 2 :=
      (div_le_iff₀ hlog2_pos).mp hK_ge
    have hexp_le := Real.exp_le_exp.mpr hmul
    have hL : Real.exp (2 * Real.log (n : ℝ)) = (n : ℝ) ^ 2 := by
      rw [show (2 : ℝ) * Real.log (n : ℝ) = ((2 : ℕ) : ℝ) * Real.log (n : ℝ) by norm_num,
        Real.exp_nat_mul, Real.exp_log (by linarith)]
    have hR : Real.exp ((K : ℝ) * Real.log 2) = (2 : ℝ) ^ K := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    linarith
  have hpointwise : ∀ u v : V, D.val u v * y u v ≤
      D.val u v * (ymax / (2 : ℝ) ^ K) +
      2 * ∑ k ∈ Finset.range (K + 1),
        (ymax / (2 : ℝ) ^ k) * (if ymax / (2 : ℝ) ^ k ≤ y u v then D.val u v else 0) := by
    intro u v
    rcases lt_or_eq_of_le (D.nonneg u v) with hDpos | hD0
    · have hy_le_max : y u v ≤ ymax := huv_max (u, v) (by simp [Spos, hDpos])
      by_cases hsmall : y u v < ymax / (2 : ℝ) ^ K
      · have h1 : D.val u v * y u v ≤ D.val u v * (ymax / (2 : ℝ) ^ K) :=
          mul_le_mul_of_nonneg_left hsmall.le hDpos.le
        have h2 : 0 ≤ 2 * ∑ k ∈ Finset.range (K + 1),
            (ymax / (2 : ℝ) ^ k) * (if ymax / (2 : ℝ) ^ k ≤ y u v then D.val u v else 0) :=
          mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ ↦
            mul_nonneg (by positivity) (by split_ifs <;> [exact hDpos.le; exact le_rfl]))
        linarith
      · push Not at hsmall
        have hex : ∃ k : ℕ, k ≤ K ∧ ymax / (2 : ℝ) ^ k ≤ y u v := ⟨K, le_rfl, hsmall⟩
        let k₀ := Nat.find hex
        have hk₀_spec := Nat.find_spec hex
        have hk₀_le : k₀ ≤ K := hk₀_spec.1
        have hk₀_bound : ymax / (2 : ℝ) ^ k₀ ≤ y u v := hk₀_spec.2
        have hy_le_double : y u v ≤ 2 * (ymax / (2 : ℝ) ^ k₀) := by
          cases hk0 : k₀ with
          | zero =>
            simp only [pow_zero, div_one]
            linarith
          | succ m =>
            have hlt_k : m < k₀ := by omega
            have hnot := Nat.find_min hex hlt_k
            have hm_le : m ≤ K := by omega
            have hgt : y u v < ymax / (2 : ℝ) ^ m := by
              by_contra hge; push Not at hge; exact hnot ⟨hm_le, hge⟩
            have hpow : 2 * (ymax / (2 : ℝ) ^ (m + 1)) = ymax / (2 : ℝ) ^ m := by
              rw [pow_succ]; ring
            linarith
        have hsingle : (ymax / (2 : ℝ) ^ k₀) * D.val u v ≤
            ∑ k ∈ Finset.range (K + 1),
              (ymax / (2 : ℝ) ^ k) * (if ymax / (2 : ℝ) ^ k ≤ y u v then D.val u v else 0) := by
          have hmem : k₀ ∈ Finset.range (K + 1) := Finset.mem_range.mpr (by omega)
          have hterm : (ymax / (2 : ℝ) ^ k₀) *
              (if ymax / (2 : ℝ) ^ k₀ ≤ y u v then D.val u v else 0) =
              (ymax / (2 : ℝ) ^ k₀) * D.val u v := by
            simp [hk₀_bound]
          rw [← hterm]
          exact Finset.single_le_sum
            (f := fun k ↦ (ymax / (2 : ℝ) ^ k) *
              (if ymax / (2 : ℝ) ^ k ≤ y u v then D.val u v else 0))
            (fun k _ ↦ mul_nonneg (by positivity)
              (by split_ifs <;> [exact hDpos.le; exact le_rfl])) hmem
        have h1 : D.val u v * y u v ≤ 2 * ((ymax / (2 : ℝ) ^ k₀) * D.val u v) := by
          have := mul_le_mul_of_nonneg_left hy_le_double hDpos.le
          linarith
        have h2 : 0 ≤ D.val u v * (ymax / (2 : ℝ) ^ K) := by positivity
        linarith
    · rw [← hD0]
      simp
  have htotal_le : ∑ u : V, ∑ v : V, D.val u v * y u v ≤
      D.size * (ymax / (2 : ℝ) ^ K) + 2 * ((K + 1 : ℕ) : ℝ) * ((8 / φ) * X) := by
    have h1 : ∑ u : V, ∑ v : V, D.val u v * y u v ≤
        (∑ u : V, ∑ v : V, D.val u v * (ymax / (2 : ℝ) ^ K)) +
        2 * ∑ k ∈ Finset.range (K + 1),
          (ymax / (2 : ℝ) ^ k) *
            (∑ u : V, ∑ v : V, if ymax / (2 : ℝ) ^ k ≤ y u v then D.val u v else 0) := by
      calc ∑ u : V, ∑ v : V, D.val u v * y u v
          ≤ ∑ u : V, ∑ v : V, (D.val u v * (ymax / (2 : ℝ) ^ K) +
              2 * ∑ k ∈ Finset.range (K + 1),
                (ymax / (2 : ℝ) ^ k) *
                  (if ymax / (2 : ℝ) ^ k ≤ y u v then D.val u v else 0)) :=
            Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ hpointwise u v
        _ = (∑ u : V, ∑ v : V, D.val u v * (ymax / (2 : ℝ) ^ K)) +
            2 * ∑ u : V, ∑ v : V, ∑ k ∈ Finset.range (K + 1),
              (ymax / (2 : ℝ) ^ k) *
                (if ymax / (2 : ℝ) ^ k ≤ y u v then D.val u v else 0) := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = (∑ u : V, ∑ v : V, D.val u v * (ymax / (2 : ℝ) ^ K)) +
            2 * ∑ k ∈ Finset.range (K + 1),
              (ymax / (2 : ℝ) ^ k) *
                (∑ u : V, ∑ v : V, if ymax / (2 : ℝ) ^ k ≤ y u v then D.val u v else 0) := by
            congr 2
            calc ∑ u : V, ∑ v : V, ∑ k ∈ Finset.range (K + 1),
                    (ymax / (2 : ℝ) ^ k) *
                      (if ymax / (2 : ℝ) ^ k ≤ y u v then D.val u v else 0)
                = ∑ u : V, ∑ k ∈ Finset.range (K + 1), ∑ v : V,
                    (ymax / (2 : ℝ) ^ k) *
                      (if ymax / (2 : ℝ) ^ k ≤ y u v then D.val u v else 0) := by
                  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm
              _ = ∑ k ∈ Finset.range (K + 1), ∑ u : V, ∑ v : V,
                    (ymax / (2 : ℝ) ^ k) *
                      (if ymax / (2 : ℝ) ^ k ≤ y u v then D.val u v else 0) := Finset.sum_comm
              _ = ∑ k ∈ Finset.range (K + 1), (ymax / (2 : ℝ) ^ k) *
                    (∑ u : V, ∑ v : V,
                      if ymax / (2 : ℝ) ^ k ≤ y u v then D.val u v else 0) := by
                  refine Finset.sum_congr rfl fun k _ ↦ ?_
                  simp only [Finset.mul_sum]
    have hterm1 : (∑ u : V, ∑ v : V, D.val u v * (ymax / (2 : ℝ) ^ K)) =
        D.size * (ymax / (2 : ℝ) ^ K) := by
      rw [Demand.size_eq_sum]
      simp only [Finset.sum_mul]
    have hterm2 : ∑ k ∈ Finset.range (K + 1),
          (ymax / (2 : ℝ) ^ k) *
            (∑ u : V, ∑ v : V, if ymax / (2 : ℝ) ^ k ≤ y u v then D.val u v else 0) ≤
        ((K + 1 : ℕ) : ℝ) * ((8 / φ) * X) := by
      calc ∑ k ∈ Finset.range (K + 1), _
          ≤ ∑ _k ∈ Finset.range (K + 1), ((8 / φ) * X) :=
            Finset.sum_le_sum fun k _ ↦
              dual_level_set_bound hlen hh hs hφ_pos hexp_cap hcap_unit hDlen xe y
                hxe_nn hdual_feas (by positivity)
        _ = ((K + 1 : ℕ) : ℝ) * ((8 / φ) * X) := by simp
    linarith
  have hDsize_le : D.size ≤ (n : ℝ) ^ 2 := by
    have h1 : D.size ≤ ∑ v : V, ((G.neighborSet v).ncard : ℝ) := D.size_le_sum_cap hcap_unit
    have h2 : ∑ v : V, ((G.neighborSet v).ncard : ℝ) ≤ ∑ _v : V, (n : ℝ) := by
      refine Finset.sum_le_sum fun v _ ↦ ?_
      have hle : (G.neighborSet v).ncard ≤ Fintype.card V := by
        rw [ncard_neighborSet_eq_degree]
        exact (G.degree_lt_card_verts v).le
      exact_mod_cast hle
    have h3 : (∑ _v : V, (n : ℝ)) = (n : ℝ) ^ 2 := by simp [n, sq]
    linarith
  have htail_le : D.size * (ymax / (2 : ℝ) ^ K) ≤ X := by
    have h1 : D.size * (ymax / (2 : ℝ) ^ K) ≤ (n : ℝ) ^ 2 * (ymax / (2 : ℝ) ^ K) :=
      mul_le_mul_of_nonneg_right hDsize_le (by positivity)
    have h2 : (n : ℝ) ^ 2 * (ymax / (2 : ℝ) ^ K) ≤ ymax := by
      have hpos2K : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
      have : (n : ℝ) ^ 2 * (ymax / (2 : ℝ) ^ K) = ymax * ((n : ℝ) ^ 2 / (2 : ℝ) ^ K) := by ring
      rw [this]
      exact mul_le_of_le_one_right hymax_pos.le ((div_le_one hpos2K).mpr h2K_ge)
    linarith
  have hK1_le : ((K + 1 : ℕ) : ℝ) ≤ 6 * Real.log (n : ℝ) := by
    have hK_lt : (K : ℝ) < 2 * Real.log (n : ℝ) / Real.log 2 + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hdiv_le : 2 * Real.log (n : ℝ) / Real.log 2 ≤ 3 * Real.log (n : ℝ) := by
      rw [div_le_iff₀ hlog2_pos]
      nlinarith
    push_cast
    linarith
  have hcoeff_le : 1 + 16 * ((K + 1 : ℕ) : ℝ) / φ ≤ η := by
    have h1 : 1 ≤ 2 * Real.log (n : ℝ) / φ := by
      have : φ < 2 * Real.log (n : ℝ) := by linarith
      exact (one_le_div hφ_pos).mpr this.le
    have h2 : 16 * ((K + 1 : ℕ) : ℝ) / φ ≤ 96 * Real.log (n : ℝ) / φ := by
      have : 16 * ((K + 1 : ℕ) : ℝ) ≤ 96 * Real.log (n : ℝ) := by linarith
      exact div_le_div_of_nonneg_right this hφ_pos.le
    have hη_eq : η = 100 * Real.log (n : ℝ) / φ := rfl
    have h3 : (2 * Real.log (n : ℝ) / φ) + (96 * Real.log (n : ℝ) / φ) ≤
        100 * Real.log (n : ℝ) / φ := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by linarith) hφ_pos.le
    linarith
  have h1 : 2 * ((K + 1 : ℕ) : ℝ) * ((8 / φ) * X) =
      (16 * ((K + 1 : ℕ) : ℝ) / φ) * X := by ring
  have h2 : X + (16 * ((K + 1 : ℕ) : ℝ) / φ) * X =
      (1 + 16 * ((K + 1 : ℕ) : ℝ) / φ) * X := by ring
  have h3 : (1 + 16 * ((K + 1 : ℕ) : ℝ) / φ) * X ≤ η * X :=
    mul_le_mul_of_nonneg_right hcoeff_le hX_nn
  linarith

/-- First part of `\label{thm:flow character}` (`main.tex:366`): if `(G, len)` (with edge lengths
`≥ 1`) is an `(h, s)`-length `φ`-expander (`h ≥ 1`, `s ≥ 1`, `0 < φ < 1`), then every `h`-length
unit demand `D` is routable with congestion at most `flowRoutingConst * log n / φ` and dilation
at most `h * s`. -/
theorem isRoutable_of_isLengthExpander [Fintype V]
    {G : SimpleGraph V} {len : Sym2 V → ℝ} (hlen : ∀ e ∈ G.edgeSet, 1 ≤ len e)
    {h s : ℕ} (hh : 1 ≤ h) (hs : 1 ≤ s) {φ : ℝ} (hφ_pos : 0 < φ) (hφ_lt : φ < 1)
    (hexp : IsLengthExpander G len h s φ)
    {D : Demand V} (hunit : D.IsUnit G) (hDlen : D.IsHLength G len (h : ℝ)) :
    IsRoutable G len D (flowRoutingConst * Real.log (Fintype.card V) / φ) ((h * s : ℕ) : ℝ) := by
  classical
  have hcap_unit : D.IsCapBounded (fun v ↦ ((G.neighborSet v).ncard : ℝ)) :=
    Demand.isUnit_iff.mp hunit
  have hexp_cap : IsCapLengthExpander G len (fun v ↦ ((G.neighborSet v).ncard : ℝ)) h s φ :=
    isLengthExpander_iff.mp hexp
  -- Degenerate case: |V| ≤ 1 implies every unit demand is zero.
  by_cases hn2 : Fintype.card V < 2
  · have hD0 : ∀ u v : V, D.val u v = 0 := by
      intro u v
      have hdeg0 : (G.neighborSet u).ncard = 0 := by
        have hemp : G.neighborSet u = ∅ := by
          ext w
          simp only [SimpleGraph.mem_neighborSet, Set.mem_empty_iff_false, iff_false]
          intro hadj
          have hne : u ≠ w := G.ne_of_adj hadj
          have h2 : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨u, w, hne⟩
          omega
        simp [hemp]
      have hout : D.outLoad u ≤ 0 := by
        have := (Demand.isCapBounded_iff.mp hcap_unit u).2
        simpa [hdeg0] using this
      have hle : D.val u v ≤ D.outLoad u := D.val_le_outLoad u v
      linarith [D.nonneg u v]
    have hη_nn : 0 ≤ flowRoutingConst * Real.log (Fintype.card V) / φ := by
      have hlog_nn : 0 ≤ Real.log (Fintype.card V : ℝ) := by
        have hlt2 : Fintype.card V = 0 ∨ Fintype.card V = 1 := by omega
        rcases hlt2 with h0 | h1
        · simp [h0]
        · simp [h1]
      exact div_nonneg (mul_nonneg flowRoutingConst_pos.le hlog_nn) hφ_pos.le
    let _ : ∀ u v, Fintype (G.Path u v) := fun _ _ ↦ Fintype.ofFinite _
    rw [isRoutable_iff]
    refine ⟨⟨fun _ ↦ 0, fun _ ↦ le_rfl⟩,
      MulticommodityFlow.hasCongestion_iff.mpr ⟨hη_nn, fun e _ ↦ ?_⟩,
      MulticommodityFlow.hasDilation_iff.mpr fun _ _ _ hp ↦ absurd hp (by norm_num), ?_⟩
    · have : ({ val := fun _ ↦ (0 : ℝ), nonneg := fun _ ↦ le_rfl } :
          MulticommodityFlow G).edgeCongestion e = 0 := by
        rw [MulticommodityFlow.edgeCongestion_eq_sum]
        simp
      linarith
    · ext u v
      rw [MulticommodityFlow.routedDemand_val]
      simp [hD0 u v]
  push Not at hn2
  -- Main case: n = |V| ≥ 2.
  set n : ℕ := Fintype.card V
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hlogn_pos : 0 < Real.log (n : ℝ) :=
    lt_of_lt_of_le (by linarith [two_thirds_lt_log_two]) (Real.log_le_log (by norm_num) hn_real)
  set η : ℝ := flowRoutingConst * Real.log (n : ℝ) / φ
  have hη_nn : 0 ≤ η := div_nonneg (mul_nonneg flowRoutingConst_pos.le hlogn_pos.le) hφ_pos.le
  -- Finite index types for the multicommodity flow LP.
  let _ : ∀ u v, Fintype (G.Path u v) := fun _ _ ↦ Fintype.ofFinite _
  let AllPaths := Σ u : V, Σ v : V, G.Path u v
  let PType := { q : AllPaths // walkLen len q.2.2.1 ≤ ((h * s : ℕ) : ℝ) }
  let EType := { e : Sym2 V // e ∈ G.edgeFinset }
  let PairType := V × V
  let ι := PType ⊕ EType ⊕ PairType
  let A : Matrix ι PType ℝ := fun row p ↦
    match row with
    | .inl p₀ => if p = p₀ then -1 else 0
    | .inr (.inl e) => if e.1 ∈ p.1.2.2.1.edges then 1 else 0
    | .inr (.inr uv) => if p.1.1 = uv.1 ∧ p.1.2.1 = uv.2 then -1 else 0
  let b : ι → ℝ := fun row ↦
    match row with
    | .inl _ => 0
    | .inr (.inl _) => η
    | .inr (.inr uv) => -D.val uv.1 uv.2
  have hsum_PType : ∀ (f : AllPaths → ℝ),
      (∑ p : PType, f p.1) = ∑ u : V, ∑ v : V, ∑ p : G.Path u v,
        if walkLen len p.1 ≤ ((h * s : ℕ) : ℝ) then f ⟨u, v, p⟩ else 0 := by
    intro f
    have hsub : (∑ p : PType, f p.1) =
        ∑ q ∈ Finset.univ.filter (fun q : AllPaths ↦
          walkLen len q.2.2.1 ≤ ((h * s : ℕ) : ℝ)), f q := by
      rw [← Finset.sum_subtype (Finset.univ.filter fun q : AllPaths ↦
        walkLen len q.2.2.1 ≤ ((h * s : ℕ) : ℝ)) (by intro q; simp) f]
    rw [hsub, Finset.sum_filter]
    change ∑ q : Σ u : V, Σ v : V, G.Path u v, _ = _
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Fintype.sum_sigma]
  by_cases hfeas : ∃ x : PType → ℝ, A *ᵥ x ≤ b
  · obtain ⟨x, hx⟩ := hfeas
    have hx_nn : ∀ p : PType, 0 ≤ x p := fun p ↦ by
      have hrow := hx (.inl p)
      simp only [Matrix.mulVec, dotProduct, A, b, ite_mul, neg_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hrow
      linarith
    let xExt : ∀ {u v : V}, G.Path u v → ℝ := fun {u v} p ↦
      if hp : walkLen len p.1 ≤ ((h * s : ℕ) : ℝ) then x ⟨⟨u, v, p⟩, hp⟩ else 0
    refine isRoutable_of_superflow hη_nn xExt ?_ ?_ ?_ ?_
    · intro u v p
      dsimp only [xExt]
      split_ifs with hp
      · exact hx_nn ⟨⟨u, v, p⟩, hp⟩
      · exact le_rfl
    · intro u v p hp
      dsimp only [xExt] at hp
      split_ifs at hp with hlenp
      · exact hlenp
      · linarith
    · intro e he
      have heF : e ∈ G.edgeFinset := G.mem_edgeFinset.mpr he
      have hrow := hx (.inr (.inl ⟨e, heF⟩))
      simp only [Matrix.mulVec, dotProduct, A, b] at hrow
      have hsum_eq : (∑ u : V, ∑ v : V, ∑ p : G.Path u v,
            if e ∈ p.1.edges then xExt p else 0) =
          ∑ p : PType, (if e ∈ p.1.2.2.1.edges then (1 : ℝ) else 0) * x p := by
        symm
        let f : AllPaths → ℝ := fun q ↦
          if hq : walkLen len q.2.2.1 ≤ ((h * s : ℕ) : ℝ) then
            (if e ∈ q.2.2.1.edges then (1 : ℝ) else 0) * x ⟨q, hq⟩
          else 0
        have h1 : (∑ p : PType, (if e ∈ p.1.2.2.1.edges then (1 : ℝ) else 0) * x p) =
            ∑ p : PType, f p.1 := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          simp only [f, p.2, ↓reduceDIte, Subtype.eta]
        rw [h1, hsum_PType f]
        refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦
          Finset.sum_congr rfl fun p _ ↦ ?_
        dsimp only [f, xExt]
        split_ifs <;> ring
      rw [hsum_eq]
      exact hrow
    · intro u v
      have hrow := hx (.inr (.inr (u, v)))
      simp only [Matrix.mulVec, dotProduct, A, b] at hrow
      have hsum_eq : (∑ p : G.Path u v, xExt p) =
          ∑ p : PType, if p.1.1 = u ∧ p.1.2.1 = v then x p else 0 := by
        symm
        let g : AllPaths → ℝ := fun q ↦
          if hq : walkLen len q.2.2.1 ≤ ((h * s : ℕ) : ℝ) then
            if q.1 = u ∧ q.2.1 = v then x ⟨q, hq⟩ else 0
          else 0
        have h1 : (∑ p : PType, if p.1.1 = u ∧ p.1.2.1 = v then x p else 0) =
            ∑ p : PType, g p.1 := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          simp only [g, p.2, ↓reduceDIte, Subtype.eta]
        rw [h1, hsum_PType g]
        rw [Finset.sum_eq_single u]
        · rw [Finset.sum_eq_single v]
          · refine Finset.sum_congr rfl fun p _ ↦ ?_
            by_cases hp : walkLen len p.1 ≤ ((h * s : ℕ) : ℝ)
            · simp only [g, xExt, hp, ↓reduceDIte, ↓reduceIte, and_self]
            · simp only [g, xExt, hp, ↓reduceDIte, ↓reduceIte]
          · intro v' _ hne
            refine Finset.sum_eq_zero fun p _ ↦ ?_
            dsimp only [g]
            split_ifs <;> simp_all
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro u' _ hne
          refine Finset.sum_eq_zero fun v' _ ↦ Finset.sum_eq_zero fun p _ ↦ ?_
          dsimp only [g]
          split_ifs <;> simp_all
        · intro h; exact absurd (Finset.mem_univ _) h
      have hneg : ∑ p : PType,
          (if p.1.1 = u ∧ p.1.2.1 = v then (-1 : ℝ) else 0) * x p =
          -(∑ p : PType, if p.1.1 = u ∧ p.1.2.1 = v then x p else 0) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> ring
      rw [hneg] at hrow
      linarith
  · exfalso
    obtain ⟨w, hw_nn, hwA, hwb⟩ := (Matrix.not_exists_mulVec_le_iff A b).mp hfeas
    let xe : Sym2 V → ℝ := fun e ↦ if he : e ∈ G.edgeFinset then w (.inr (.inl ⟨e, he⟩)) else 0
    let y : V → V → ℝ := fun u v ↦ w (.inr (.inr (u, v)))
    have hxe_nn : ∀ e : Sym2 V, 0 ≤ xe e := fun e ↦ by
      dsimp only [xe]
      split_ifs with he
      · exact hw_nn _
      · exact le_rfl
    have hdual_feas : ∀ (u v : V) (p : G.Path u v),
        walkLen len p.1 ≤ ((h * s : ℕ) : ℝ) → y u v ≤ (p.1.edges.map xe).sum := by
      intro u v p hplen
      let p' : PType := ⟨⟨u, v, p⟩, hplen⟩
      have hcol := congrFun hwA p'
      simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, ι, Fintype.sum_sum_type, A] at hcol
      have h1 : (∑ p₀ : PType, w (.inl p₀) * (if p' = p₀ then (-1 : ℝ) else 0)) =
          -w (.inl p') := by
        rw [Finset.sum_eq_single p']
        · simp
        · intro p₀ _ hne
          have : p' ≠ p₀ := Ne.symm hne
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      have h2 : (∑ uv : PairType, w (.inr (.inr uv)) *
          (if p'.1.1 = uv.1 ∧ p'.1.2.1 = uv.2 then (-1 : ℝ) else 0)) = -y u v := by
        rw [Finset.sum_eq_single (u, v)]
        · simp [p', y]
        · intro uv _ hne
          have hnot : ¬ (u = uv.1 ∧ v = uv.2) := fun ⟨h1, h2⟩ ↦
            hne (Prod.ext h1.symm h2.symm)
          simp [p', hnot]
        · intro h; exact absurd (Finset.mem_univ _) h
      have h3 : (∑ e : EType, w (.inr (.inl e)) * (if e.1 ∈ p.1.edges then (1 : ℝ) else 0)) =
          (p.1.edges.map xe).sum := by
        rw [sum_edges_eq_sum_edgeFinset_ite p xe]
        rw [← Finset.sum_coe_sort G.edgeFinset]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        simp only [xe, e.2, ↓reduceDIte, Subtype.eta]
        split_ifs <;> ring
      have hz : 0 ≤ w (.inl p') := hw_nn _
      linarith
    have hdual_neg : η * (∑ e ∈ G.edgeFinset, xe e) < ∑ u : V, ∑ v : V, D.val u v * y u v := by
      simp only [dotProduct, ι, Fintype.sum_sum_type, b, mul_zero, Finset.sum_const_zero,
        zero_add] at hwb
      have hE : (∑ e : EType, w (.inr (.inl e)) * η) = η * (∑ e ∈ G.edgeFinset, xe e) := by
        rw [← Finset.sum_mul, mul_comm]
        congr 1
        rw [← Finset.sum_coe_sort G.edgeFinset]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        simp only [xe, e.2, ↓reduceDIte, Subtype.eta]
      have hP : (∑ uv : PairType, w (.inr (.inr uv)) * -D.val uv.1 uv.2) =
          -(∑ u : V, ∑ v : V, D.val u v * y u v) := by
        change (∑ uv : V × V, w (.inr (.inr uv)) * -D.val uv.1 uv.2) = _
        rw [Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun v _ ↦ by ring
      linarith
    have hbound := dual_sum_le_of_expander hlen hh hs hφ_pos hφ_lt hn2 hexp_cap hcap_unit hDlen
      xe y hxe_nn hdual_feas
    linarith

/-- **Routing Characterization of Length-Constrained Expanders** (`\label{thm:flow character}`,
`main.tex:363-369`): combines both directions of Theorem 2 with universal constant
`flowRoutingConst = 100`. -/
theorem routing_characterization [Fintype V]
    (G : SimpleGraph V) {len : Sym2 V → ℝ} (hlen : ∀ e ∈ G.edgeSet, 1 ≤ len e)
    {h s : ℕ} (hh : 1 ≤ h) (hs : 1 ≤ s) {φ : ℝ} (hφ_pos : 0 < φ) (hφ_lt : φ < 1) :
    (IsLengthExpander G len h s φ →
      ∀ D : Demand V, D.IsUnit G → D.IsHLength G len (h : ℝ) →
        IsRoutable G len D (flowRoutingConst * Real.log (Fintype.card V) / φ) ((h * s : ℕ) : ℝ)) ∧
    (¬ IsLengthExpander G len h s φ →
      ∃ D : Demand V, D.IsUnit G ∧ D.IsHLength G len (h : ℝ) ∧
        ¬ IsRoutable G len D (1 / (2 * φ)) (((s : ℝ) / 2) * (h : ℝ))) :=
  ⟨fun hexp _ hunit hDlen ↦
      isRoutable_of_isLengthExpander hlen hh hs hφ_pos hφ_lt hexp hunit hDlen,
   fun hnot ↦
      exists_not_isRoutable_of_not_isLengthExpander
        (fun e he ↦ lt_of_lt_of_le zero_lt_one (hlen e he)) hh hs hnot⟩

end Papers.arxiv_2304_08892

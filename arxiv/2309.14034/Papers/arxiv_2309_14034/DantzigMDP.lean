module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yann Disser, Nils Mosis, "A unified worst
   case for classical simplex and policy iteration pivot rules", arXiv:2309.14034 (v2),
   https://arxiv.org/abs/2309.14034. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_14034.BlandMDP

/-!
# The Dantzig MDP Family, Twin Policies, and Reduced-Cost Bounds

This module formalizes Section 4 of Disser and Mosis (`arXiv:2309.14034v2`), constructing the
combined-bound MDP family `dantzigMDP` (`\mathcal{D}_n`) from `blandMDP` (`\mathcal{B}_n`),
proving linear size bounds, defining the Bland numbering `dantzigOrder`
(`\mathcal{N}_{\mathcal{D}_n}`), formalizing orientation (`IsOriented`), twin policies
(`IsTwinPolicy`, `twinPolicy`), Observations 17-19, Lemmas 20-21, Definition 22 (`belongsTo`),
and Lemma 23 (`reducedCost_bounded_in_D`), all under standard Lean axioms.

## Main declarations

* `BlandNonSinkEdge`, `card_blandNonSinkEdge`, `DantzigAgentVertex`, `card_dantzigAgentVertex`,
  `DantzigRandVertex`, `card_dantzigRandVertex`.
* `dantzigMDP`, `card_agentEdges_dantzigMDP`, `card_randEdges_dantzigMDP_le`, `isSink_dantzigMDP`.
* `dantzigOrder`, `dantzigOrder_injective`, `dantzigOrder_bounds`, `dantzigOrder_xToBase_lt_xToY`,
  `dantzigOrder_xToY_lt_xToY_iff`, `dantzigOrder_baseToX_eq_xToY_add_one`,
  `dantzigOrder_baseToX_le_of_xToY_lt`.
* `IsOriented`, `IsTwinPolicy`, `twinPolicy`, `isTwinPolicy_iff_eq_twinPolicy`,
  `twinPolicy_injective`, `twinPolicy_isWeakUnichain`, `twinPolicy_policyValue_base`,
  `twinPolicy_optBlandPolicy_isOptimalPolicy`, `only_xy_improving_for_twin`,
  `reducedCost_twinPolicy_xy`, `isImprovingSwitch_twinPolicy_xy_iff`,
  `applySwitch_three_step_eq_twinPolicy`, `reducedCost_three_step_chain`.
* `belongsTo`, `belongsTo_unique`, `inducedBlandPolicy`, `inducedBlandPolicy_isWeakUnichain`,
  `policyValue_base_eq_inducedBlandPolicy`, `exists_int_policyValue_base_eq_div_four`,
  `policyValue_base_le_two_pow_sub`, `reducedCost_bounded_in_D`,
  `reducedCost_bounded_in_D_of_nonneg`.

## Source correspondence

* `main_arXiv.tex`: Section 4 construction of `\mathcal{D}_n` and
  Figure 4 `\label{fig:Dantzig replaced}` (lines 1455-1490), Bland numbering
  `\mathcal{N}_{\mathcal{D}_n}` (lines 1495-1500), orientation and twin policies
  (lines 1504-1509), Observation 17 `\label{same values}` (lines 1519-1522), Observation 18
  `\label{opt for D}` (lines 1526-1529), Observation 19 `\label{only xy improving for twin}`
  (lines 1536-1543), Lemma 20 `\label{reduced costs Bl Dz}` (lines 1548-1569), Lemma 21
  `\label{red costs erben}` (lines 1574-1619), Definition 22 `\label{Def belong}`
  (lines 1624-1628), and Lemma 23 `\label{red costs bounded in D}` (lines 1648-1684).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_14034

open Filter Set
open scoped BigOperators Matrix

/-! ### Part 1: Non-Sink Edges, Vertices, and Size Counting -/

section Vertices

/-- Non-sink agent edges `E_{\mathcal{B}_n} \setminus \{(s, s)\}` of `blandMDP n hn`. -/
@[expose] def BlandNonSinkEdge (n : ℕ) (hn : 1 ≤ n) : Type :=
  {e : (blandMDP n hn).AgentEdge // e.1.1 ≠ .s}
theorem blandNonSinkEdge_def (n : ℕ) (hn : 1 ≤ n) :
    BlandNonSinkEdge n hn = {e : (blandMDP n hn).AgentEdge // e.1.1 ≠ .s} := by rfl
noncomputable instance instFintypeBlandNonSinkEdge (n : ℕ) (hn : 1 ≤ n) :
    Fintype (BlandNonSinkEdge n hn) :=
  inferInstanceAs (Fintype {e : (blandMDP n hn).AgentEdge // e.1.1 ≠ .s})
noncomputable instance instDecidableEqBlandNonSinkEdge (n : ℕ) (hn : 1 ≤ n) :
    DecidableEq (BlandNonSinkEdge n hn) :=
  inferInstanceAs (DecidableEq {e : (blandMDP n hn).AgentEdge // e.1.1 ≠ .s})

/-- Source vertex `v` of a non-sink edge `(v, w)` in `blandMDP n hn`. -/
def BlandNonSinkEdge.src {n : ℕ} {hn : 1 ≤ n} (e : BlandNonSinkEdge n hn) : BlandVertex n :=
  e.1.1.1
theorem BlandNonSinkEdge.src_def {n : ℕ} {hn : 1 ≤ n} (e : BlandNonSinkEdge n hn) :
    e.src = e.1.1.1 := by rfl
/-- Destination vertex `w` of a non-sink edge `(v, w)` in `blandMDP n hn`. -/
def BlandNonSinkEdge.dst {n : ℕ} {hn : 1 ≤ n} (e : BlandNonSinkEdge n hn) : BlandVertex n :=
  match e.1.1.2 with | Sum.inl w => w | Sum.inr x => x.elim
theorem BlandNonSinkEdge.dst_def {n : ℕ} {hn : 1 ≤ n} (e : BlandNonSinkEdge n hn) :
    e.dst = match e.1.1.2 with | Sum.inl w => w | Sum.inr x => x.elim := by rfl
theorem BlandNonSinkEdge.src_ne_s {n : ℕ} {hn : 1 ≤ n} (e : BlandNonSinkEdge n hn) :
    e.src ≠ .s := e.2
theorem BlandNonSinkEdge.sum_inl_dst {n : ℕ} {hn : 1 ≤ n} (e : BlandNonSinkEdge n hn) :
    Sum.inl e.dst = e.1.1.2 := by
  rw [dst_def]; cases e.1.1.2 with | inl _ => rfl | inr x => exact x.elim
theorem BlandNonSinkEdge.mem_agentEdges_src_dst {n : ℕ} {hn : 1 ≤ n}
    (e : BlandNonSinkEdge n hn) : (e.src, Sum.inl e.dst) ∈ (blandMDP n hn).agentEdges := by
  rw [src_def, e.sum_inl_dst]; exact e.1.2
/-- Constructor for `BlandNonSinkEdge` from a non-sink edge `(u, w)` in `blandMDP n hn`. -/
def BlandNonSinkEdge.mkEdge {n : ℕ} {hn : 1 ≤ n} {u w : BlandVertex n} (hu : u ≠ .s)
    (he : (u, Sum.inl w) ∈ (blandMDP n hn).agentEdges) : BlandNonSinkEdge n hn :=
  ⟨⟨(u, Sum.inl w), he⟩, hu⟩
theorem BlandNonSinkEdge.mkEdge_def {n : ℕ} {hn : 1 ≤ n} {u w : BlandVertex n} (hu : u ≠ .s)
    (he : (u, Sum.inl w) ∈ (blandMDP n hn).agentEdges) :
    BlandNonSinkEdge.mkEdge hu he = ⟨⟨(u, Sum.inl w), he⟩, hu⟩ := by rfl
@[simp, grind =] theorem BlandNonSinkEdge.mkEdge_src {n : ℕ} {hn : 1 ≤ n}
    {u w : BlandVertex n} (hu : u ≠ .s) (he : (u, Sum.inl w) ∈ (blandMDP n hn).agentEdges) :
    (BlandNonSinkEdge.mkEdge hu he).src = u := by rfl
@[simp, grind =] theorem BlandNonSinkEdge.mkEdge_dst {n : ℕ} {hn : 1 ≤ n}
    {u w : BlandVertex n} (hu : u ≠ .s) (he : (u, Sum.inl w) ∈ (blandMDP n hn).agentEdges) :
    (BlandNonSinkEdge.mkEdge hu he).dst = w := by rfl
@[simp, grind =] theorem BlandNonSinkEdge.mkEdge_val {n : ℕ} {hn : 1 ≤ n}
    {u w : BlandVertex n} (hu : u ≠ .s) (he : (u, Sum.inl w) ∈ (blandMDP n hn).agentEdges) :
    (BlandNonSinkEdge.mkEdge hu he).1.1 = (u, Sum.inl w) := by rfl
theorem BlandNonSinkEdge.eq_iff {n : ℕ} {hn : 1 ≤ n} (e₁ e₂ : BlandNonSinkEdge n hn) :
    e₁ = e₂ ↔ e₁.src = e₂.src ∧ e₁.dst = e₂.dst := by
  refine ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩, fun ⟨hs, hd⟩ ↦ Subtype.ext (Subtype.ext (Prod.ext hs ?_))⟩
  rw [← e₁.sum_inl_dst, ← e₂.sum_inl_dst, hd]

private noncomputable def blandEdgeSplitEquiv (n : ℕ) (hn : 1 ≤ n) :
    BlandNonSinkEdge n hn ⊕ Unit ≃ (blandMDP n hn).AgentEdge where
  toFun | Sum.inl e => e.1 | Sum.inr () => sinkLoop
  invFun e := if h : e.1.1 = .s then Sum.inr () else Sum.inl ⟨e, h⟩
  left_inv
    | Sum.inl ⟨e, he⟩ => by simp [he]
    | Sum.inr () => by simp [sinkLoop_val]
  right_inv e := by
    by_cases h : e.1.1 = .s
    · simp only [h, ↓reduceDIte]
      have h2 := (mem_agentEdges_s_iff e.1.2).mp (by rw [← h]; exact e.2)
      exact Subtype.ext (by rw [sinkLoop_val]; exact Prod.ext h.symm h2.symm)
    · simp [h]

/-- `|E_{\mathcal{B}_n} \setminus \{(s, s)\}| = 6n + 1`. -/
theorem card_blandNonSinkEdge (n : ℕ) (hn : 1 ≤ n) :
    Fintype.card (BlandNonSinkEdge n hn) = 6 * n + 1 := by
  have h := Fintype.card_congr (blandEdgeSplitEquiv n hn)
  rw [Fintype.card_sum, Fintype.card_unit, card_agentEdges_blandMDP] at h; omega

/-- Agent vertices `V^A_n` of `dantzigMDP`. -/
inductive DantzigAgentVertex (n : ℕ) (hn : 1 ≤ n) where
  | base (v : BlandVertex n) | x (e : BlandNonSinkEdge n hn) | z (e : BlandNonSinkEdge n hn)

/-- Equivalence decomposing `DantzigAgentVertex n hn` into base, `x`, and `z` vertices. -/
def dantzigAgentVertexEquiv (n : ℕ) (hn : 1 ≤ n) :
    DantzigAgentVertex n hn ≃ BlandVertex n ⊕ BlandNonSinkEdge n hn ⊕ BlandNonSinkEdge n hn where
  toFun | .base v => Sum.inl v | .x e => Sum.inr (Sum.inl e) | .z e => Sum.inr (Sum.inr e)
  invFun | Sum.inl v => .base v | Sum.inr (Sum.inl e) => .x e | Sum.inr (Sum.inr e) => .z e
  left_inv u := by cases u <;> rfl
  right_inv x := by rcases x with v | e | e <;> rfl

noncomputable instance instDecidableEqDantzigAgentVertex (n : ℕ) (hn : 1 ≤ n) :
    DecidableEq (DantzigAgentVertex n hn) := (dantzigAgentVertexEquiv n hn).decidableEq
noncomputable instance instFintypeDantzigAgentVertex (n : ℕ) (hn : 1 ≤ n) :
    Fintype (DantzigAgentVertex n hn) := Fintype.ofEquiv _ (dantzigAgentVertexEquiv n hn).symm

/-- `|V^A_n| = 14n + 5`. -/
theorem card_dantzigAgentVertex (n : ℕ) (hn : 1 ≤ n) :
    Fintype.card (DantzigAgentVertex n hn) = 14 * n + 5 := by
  rw [Fintype.card_congr (dantzigAgentVertexEquiv n hn), Fintype.card_sum, Fintype.card_sum,
    card_blandVertex, card_blandNonSinkEdge]; omega

/-- Randomization vertices `V^R_n` of `dantzigMDP` (`y_{v,w}` for each non-sink edge). -/
abbrev DantzigRandVertex (n : ℕ) (hn : 1 ≤ n) : Type := BlandNonSinkEdge n hn
theorem dantzigRandVertex_def (n : ℕ) (hn : 1 ≤ n) :
    DantzigRandVertex n hn = BlandNonSinkEdge n hn := by rfl
/-- `|V^R_n| = 6n + 1`. -/
theorem card_dantzigRandVertex (n : ℕ) (hn : 1 ≤ n) :
    Fintype.card (DantzigRandVertex n hn) = 6 * n + 1 := card_blandNonSinkEdge n hn
end Vertices

/-! ### Part 2: Construction of `dantzigMDP`, Edge/Reward/Probability API, Sizes, and Sink -/
section DantzigMDPDef
private inductive DantzigEdgeTag (n : ℕ) (hn : 1 ≤ n) where
  | baseToX (e : BlandNonSinkEdge n hn) | xToBase (e : BlandNonSinkEdge n hn)
  | xToY (e : BlandNonSinkEdge n hn) | zToBase (e : BlandNonSinkEdge n hn) | sink
private def dantzigEdgeTagEquiv (n : ℕ) (hn : 1 ≤ n) :
    DantzigEdgeTag n hn ≃ (Fin 4 × BlandNonSinkEdge n hn) ⊕ Unit where
  toFun
    | .baseToX e => Sum.inl (0, e) | .xToBase e => Sum.inl (1, e)
    | .xToY e => Sum.inl (2, e) | .zToBase e => Sum.inl (3, e) | .sink => Sum.inr ()
  invFun
    | Sum.inl (0, e) => .baseToX e | Sum.inl (1, e) => .xToBase e
    | Sum.inl (2, e) => .xToY e | Sum.inl (3, e) => .zToBase e | Sum.inr () => .sink
  left_inv t := by cases t <;> rfl
  right_inv x := by rcases x with ⟨k, e⟩ | ⟨⟩ <;> [fin_cases k; skip] <;> rfl
private noncomputable instance instFintypeDantzigEdgeTag (n : ℕ) (hn : 1 ≤ n) :
    Fintype (DantzigEdgeTag n hn) := Fintype.ofEquiv _ (dantzigEdgeTagEquiv n hn).symm
private lemma card_dantzigEdgeTag (n : ℕ) (hn : 1 ≤ n) :
    Fintype.card (DantzigEdgeTag n hn) = 24 * n + 5 := by
  rw [Fintype.card_congr (dantzigEdgeTagEquiv n hn), Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_unit, card_blandNonSinkEdge]; omega
private def dantzigEdgePair {n : ℕ} {hn : 1 ≤ n} :
    DantzigEdgeTag n hn →
      DantzigAgentVertex n hn × (DantzigAgentVertex n hn ⊕ DantzigRandVertex n hn)
  | .baseToX e => (.base e.src, Sum.inl (.x e)) | .xToBase e => (.x e, Sum.inl (.base e.src))
  | .xToY e => (.x e, Sum.inr e) | .zToBase e => (.z e, Sum.inl (.base e.dst))
  | .sink => (.base .s, Sum.inl (.base .s))
private lemma dantzigEdgePair_injective (n : ℕ) (hn : 1 ≤ n) :
    Function.Injective (dantzigEdgePair (n := n) (hn := hn)) := by
  intro t₁ t₂ h
  cases t₁ <;> cases t₂ <;> simp only [dantzigEdgePair, Prod.mk.injEq, Sum.inl.injEq,
    Sum.inr.injEq, DantzigAgentVertex.base.injEq, DantzigAgentVertex.x.injEq,
    DantzigAgentVertex.z.injEq, reduceCtorEq, and_false, false_and] at h <;>
    first | rfl | rw [h.1] | rw [h.2]
private noncomputable def dantzigAgentEdges (n : ℕ) (hn : 1 ≤ n) :
    Finset (DantzigAgentVertex n hn × (DantzigAgentVertex n hn ⊕ DantzigRandVertex n hn)) :=
  Finset.univ.image (dantzigEdgePair (n := n) (hn := hn))
private noncomputable def dantzigReward (n : ℕ) (hn : 1 ≤ n) (u : DantzigAgentVertex n hn)
    (v : DantzigAgentVertex n hn ⊕ DantzigRandVertex n hn) : ℝ :=
  match u, v with
  | .z e, Sum.inl (.base w) => (blandMDP n hn).reward e.src (Sum.inl w) | _, _ => 0
private noncomputable def dantzigProb {n : ℕ} {hn : 1 ≤ n} (p : BlandVertex n → ℝ)
    (e : DantzigRandVertex n hn) : DantzigAgentVertex n hn ⊕ DantzigRandVertex n hn → ℝ
  | Sum.inl (.z e') => if e' = e then p e.src else 0
  | Sum.inl (.base v) => if v = e.src then 1 - p e.src else 0 | _ => 0
private noncomputable def dantzigRandEdges (n : ℕ) (hn : 1 ≤ n) (p : BlandVertex n → ℝ) :
    Finset (DantzigRandVertex n hn × (DantzigAgentVertex n hn ⊕ DantzigRandVertex n hn)) := by
  classical exact Finset.univ.filter fun re ↦ 0 < dantzigProb p re.1 re.2
private lemma dantzigProb_nonneg {n : ℕ} {hn : 1 ≤ n} {p : BlandVertex n → ℝ}
    (hp : ∀ v, v ≠ .s → 0 < p v ∧ p v ≤ 1) (e : DantzigRandVertex n hn)
    (v : DantzigAgentVertex n hn ⊕ DantzigRandVertex n hn) : 0 ≤ dantzigProb p e v := by
  rcases v with (w | e' | e') | e' <;> dsimp [dantzigProb] <;> try split_ifs
  all_goals first | exact le_rfl | exact sub_nonneg.mpr (hp e.src e.src_ne_s).2 |
    exact (hp e.src e.src_ne_s).1.le
private lemma dantzigProb_sum_mul {n : ℕ} {hn : 1 ≤ n} (p : BlandVertex n → ℝ)
    (e : DantzigRandVertex n hn) (f : DantzigAgentVertex n hn ⊕ DantzigRandVertex n hn → ℝ) :
    (∑ v : DantzigAgentVertex n hn ⊕ DantzigRandVertex n hn, dantzigProb p e v * f v) =
      p e.src * f (Sum.inl (.z e)) + (1 - p e.src) * f (Sum.inl (.base e.src)) := by
  rw [Fintype.sum_sum_type, ← (dantzigAgentVertexEquiv n hn).symm.sum_comp, Fintype.sum_sum_type,
    Fintype.sum_sum_type]; simp [dantzigAgentVertexEquiv, dantzigProb, ite_mul]; ring

/-- The Dantzig MDP `\mathcal{D}_n` obtained from `blandMDP n hn`. -/
noncomputable def dantzigMDP (n : ℕ) (hn : 1 ≤ n) (p : BlandVertex n → ℝ)
    (hp : ∀ v, v ≠ .s → 0 < p v ∧ p v ≤ 1) :
    MDP (DantzigAgentVertex n hn) (DantzigRandVertex n hn) where
  agentEdges := dantzigAgentEdges n hn
  randEdges := dantzigRandEdges n hn p
  reward := dantzigReward n hn
  prob := dantzigProb p
  agent_out_nonempty u := by
    cases u with
    | base v =>
      by_cases hvs : v = .s
      · subst hvs; exact ⟨_, Finset.mem_image.mpr ⟨.sink, Finset.mem_univ _, rfl⟩⟩
      · obtain ⟨w | emp, hw⟩ := (blandMDP n hn).agent_out_nonempty v
        · exact ⟨_, Finset.mem_image.mpr ⟨.baseToX (.mkEdge hvs hw), Finset.mem_univ _, rfl⟩⟩
        · exact emp.elim
    | x e => exact ⟨_, Finset.mem_image.mpr ⟨.xToY e, Finset.mem_univ _, rfl⟩⟩
    | z e => exact ⟨_, Finset.mem_image.mpr ⟨.zToBase e, Finset.mem_univ _, rfl⟩⟩
  rand_out_nonempty e := by
    classical exact ⟨Sum.inl (.z e), Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simpa [dantzigProb] using (hp e.src e.src_ne_s).1⟩⟩
  prob_nonneg := dantzigProb_nonneg hp
  prob_eq_zero_of_notMem e v hv := by
    classical
    simp only [dantzigRandEdges, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hv
    exact le_antisymm hv (dantzigProb_nonneg hp e v)
  prob_sum_one e := by simpa using dantzigProb_sum_mul p e (fun _ ↦ 1)

section DantzigMDPAPI
variable {n : ℕ} {hn : 1 ≤ n} {p : BlandVertex n → ℝ}
  {hp : ∀ v, v ≠ .s → 0 < p v ∧ p v ≤ 1}
@[simp] theorem baseToX_mem_agentEdges (e : BlandNonSinkEdge n hn) :
    (.base e.src, Sum.inl (.x e)) ∈ (dantzigMDP n hn p hp).agentEdges :=
  Finset.mem_image.mpr ⟨.baseToX e, Finset.mem_univ _, rfl⟩
@[simp] theorem xToBase_mem_agentEdges (e : BlandNonSinkEdge n hn) :
    (.x e, Sum.inl (.base e.src)) ∈ (dantzigMDP n hn p hp).agentEdges :=
  Finset.mem_image.mpr ⟨.xToBase e, Finset.mem_univ _, rfl⟩
@[simp] theorem xToY_mem_agentEdges (e : BlandNonSinkEdge n hn) :
    (.x e, Sum.inr e) ∈ (dantzigMDP n hn p hp).agentEdges :=
  Finset.mem_image.mpr ⟨.xToY e, Finset.mem_univ _, rfl⟩
@[simp] theorem zToBase_mem_agentEdges (e : BlandNonSinkEdge n hn) :
    (.z e, Sum.inl (.base e.dst)) ∈ (dantzigMDP n hn p hp).agentEdges :=
  Finset.mem_image.mpr ⟨.zToBase e, Finset.mem_univ _, rfl⟩
@[simp] theorem dantzigSink_mem_agentEdges :
    (.base .s, Sum.inl (.base .s)) ∈ (dantzigMDP n hn p hp).agentEdges :=
  Finset.mem_image.mpr ⟨.sink, Finset.mem_univ _, rfl⟩
/-- Edge `(.base e.src, .x e)` in `dantzigMDP`. -/
def baseToXEdge (e : BlandNonSinkEdge n hn) : (dantzigMDP n hn p hp).AgentEdge :=
  ⟨(.base e.src, Sum.inl (.x e)), baseToX_mem_agentEdges e⟩
/-- Edge `(.x e, .base e.src)` in `dantzigMDP`. -/
def xToBaseEdge (e : BlandNonSinkEdge n hn) : (dantzigMDP n hn p hp).AgentEdge :=
  ⟨(.x e, Sum.inl (.base e.src)), xToBase_mem_agentEdges e⟩
/-- Edge `(.x e, Sum.inr e)` (`y_{v,w}`) in `dantzigMDP`. -/
def xToYEdge (e : BlandNonSinkEdge n hn) : (dantzigMDP n hn p hp).AgentEdge :=
  ⟨(.x e, Sum.inr e), xToY_mem_agentEdges e⟩
/-- Edge `(.z e, .base e.dst)` in `dantzigMDP`. -/
def zToBaseEdge (e : BlandNonSinkEdge n hn) : (dantzigMDP n hn p hp).AgentEdge :=
  ⟨(.z e, Sum.inl (.base e.dst)), zToBase_mem_agentEdges e⟩
/-- Sink self-loop `(.base .s, .base .s)` in `dantzigMDP`. -/
def dantzigSinkLoop : (dantzigMDP n hn p hp).AgentEdge :=
  ⟨(.base .s, Sum.inl (.base .s)), dantzigSink_mem_agentEdges⟩
@[simp, grind =] theorem baseToXEdge_val (e : BlandNonSinkEdge n hn) :
    (baseToXEdge (p := p) (hp := hp) e).1 = (.base e.src, Sum.inl (.x e)) := by rfl
@[simp, grind =] theorem xToBaseEdge_val (e : BlandNonSinkEdge n hn) :
    (xToBaseEdge (p := p) (hp := hp) e).1 = (.x e, Sum.inl (.base e.src)) := by rfl
@[simp, grind =] theorem xToYEdge_val (e : BlandNonSinkEdge n hn) :
    (xToYEdge (p := p) (hp := hp) e).1 = (.x e, Sum.inr e) := by rfl
@[simp, grind =] theorem zToBaseEdge_val (e : BlandNonSinkEdge n hn) :
    (zToBaseEdge (p := p) (hp := hp) e).1 = (.z e, Sum.inl (.base e.dst)) := by rfl
@[simp, grind =] theorem dantzigSinkLoop_val :
    (dantzigSinkLoop (n := n) (hn := hn) (p := p) (hp := hp)).1 =
      (.base .s, Sum.inl (.base .s)) := by rfl
theorem mem_agentEdges_base_s_iff (u : DantzigAgentVertex n hn ⊕ DantzigRandVertex n hn) :
    (.base .s, u) ∈ (dantzigMDP n hn p hp).agentEdges ↔ u = Sum.inl (.base .s) := by
  refine ⟨fun hu ↦ ?_, fun hu ↦ hu ▸ dantzigSink_mem_agentEdges⟩
  rcases Finset.mem_image.mp hu with ⟨tag, _, htag⟩
  cases tag with
  | baseToX e =>
    dsimp only [dantzigEdgePair] at htag
    exact absurd (DantzigAgentVertex.base.inj (Prod.mk.inj htag).1) e.src_ne_s
  | sink => exact (Prod.mk.inj htag).2.symm
  | _ => simp [dantzigEdgePair] at htag
theorem mem_agentEdges_base_iff {v : BlandVertex n} (hv : v ≠ .s)
    (u : DantzigAgentVertex n hn ⊕ DantzigRandVertex n hn) :
    (.base v, u) ∈ (dantzigMDP n hn p hp).agentEdges ↔
      ∃ e : BlandNonSinkEdge n hn, e.src = v ∧ u = Sum.inl (.x e) := by
  refine ⟨fun hu ↦ ?_, fun ⟨e, hes, heu⟩ ↦ hes ▸ heu ▸ baseToX_mem_agentEdges e⟩
  rcases Finset.mem_image.mp hu with ⟨tag, _, htag⟩
  cases tag with
  | baseToX e =>
    dsimp only [dantzigEdgePair] at htag
    exact ⟨e, DantzigAgentVertex.base.inj (Prod.mk.inj htag).1, (Prod.mk.inj htag).2.symm⟩
  | sink =>
    dsimp only [dantzigEdgePair] at htag
    exact absurd (DantzigAgentVertex.base.inj (Prod.mk.inj htag).1).symm hv
  | _ => simp [dantzigEdgePair] at htag
theorem mem_agentEdges_x_iff (e : BlandNonSinkEdge n hn)
    (u : DantzigAgentVertex n hn ⊕ DantzigRandVertex n hn) :
    (.x e, u) ∈ (dantzigMDP n hn p hp).agentEdges ↔
      u = Sum.inl (.base e.src) ∨ u = Sum.inr e := by
  refine ⟨fun hu ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> simp⟩
  rcases Finset.mem_image.mp hu with ⟨tag, _, htag⟩
  cases tag with
  | xToBase e' =>
    dsimp only [dantzigEdgePair] at htag
    cases DantzigAgentVertex.x.inj (Prod.mk.inj htag).1; exact Or.inl (Prod.mk.inj htag).2.symm
  | xToY e' =>
    dsimp only [dantzigEdgePair] at htag
    cases DantzigAgentVertex.x.inj (Prod.mk.inj htag).1; exact Or.inr (Prod.mk.inj htag).2.symm
  | _ => simp [dantzigEdgePair] at htag
theorem mem_agentEdges_z_iff (e : BlandNonSinkEdge n hn)
    (u : DantzigAgentVertex n hn ⊕ DantzigRandVertex n hn) :
    (.z e, u) ∈ (dantzigMDP n hn p hp).agentEdges ↔ u = Sum.inl (.base e.dst) := by
  refine ⟨fun hu ↦ ?_, fun h ↦ h ▸ zToBase_mem_agentEdges e⟩
  rcases Finset.mem_image.mp hu with ⟨tag, _, htag⟩
  cases tag with
  | zToBase e' =>
    dsimp only [dantzigEdgePair] at htag
    cases DantzigAgentVertex.z.inj (Prod.mk.inj htag).1; exact (Prod.mk.inj htag).2.symm
  | _ => simp [dantzigEdgePair] at htag
@[simp, grind =] theorem reward_base_eq_zero (v : BlandVertex n)
    (u : DantzigAgentVertex n hn ⊕ DantzigRandVertex n hn) :
    (dantzigMDP n hn p hp).reward (.base v) u = 0 := by rfl
@[simp, grind =] theorem reward_x_eq_zero (e : BlandNonSinkEdge n hn)
    (u : DantzigAgentVertex n hn ⊕ DantzigRandVertex n hn) :
    (dantzigMDP n hn p hp).reward (.x e) u = 0 := by rfl
@[simp, grind =] theorem reward_zToBase (e : BlandNonSinkEdge n hn) :
    (dantzigMDP n hn p hp).reward (.z e) (Sum.inl (.base e.dst)) =
      (blandMDP n hn).reward e.src (Sum.inl e.dst) := by rfl
@[simp, grind =] theorem prob_z_self (e : DantzigRandVertex n hn) :
    (dantzigMDP n hn p hp).prob e (Sum.inl (.z e)) = p e.src := by
  change dantzigProb p e (Sum.inl (.z e)) = p e.src; simp [dantzigProb]
@[simp, grind =] theorem prob_base_self (e : DantzigRandVertex n hn) :
    (dantzigMDP n hn p hp).prob e (Sum.inl (.base e.src)) = 1 - p e.src := by
  change dantzigProb p e (Sum.inl (.base e.src)) = 1 - p e.src; simp [dantzigProb]
theorem prob_eq_zero_of_ne (e : DantzigRandVertex n hn)
    {u : DantzigAgentVertex n hn ⊕ DantzigRandVertex n hn}
    (h1 : u ≠ Sum.inl (.z e)) (h2 : u ≠ Sum.inl (.base e.src)) :
    (dantzigMDP n hn p hp).prob e u = 0 := by
  change dantzigProb p e u = 0
  cases u with
  | inl u =>
    cases u with
    | base v => exact ite_eq_right_iff.mpr fun h ↦ absurd (by subst h; rfl) h2
    | x e' => rfl
    | z e' => exact ite_eq_right_iff.mpr fun h ↦ absurd (by subst h; rfl) h1
  | inr e' => rfl
theorem mem_randEdges_dantzigMDP_iff (e : DantzigRandVertex n hn)
    (u : DantzigAgentVertex n hn ⊕ DantzigRandVertex n hn) :
    (e, u) ∈ (dantzigMDP n hn p hp).randEdges ↔
      u = Sum.inl (.z e) ∨ (u = Sum.inl (.base e.src) ∧ p e.src < 1) := by
  classical change (e, u) ∈ dantzigRandEdges n hn p ↔ _
  simp only [dantzigRandEdges, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases u with (v | e' | e') | e' <;> simp [dantzigProb]
  · by_cases hv : v = e.src <;> simp [hv, sub_pos]
  · by_cases he : e' = e <;> simp [he, (hp e.src e.src_ne_s).1]
theorem sum_outNeighbors_prob_mul (e : DantzigRandVertex n hn)
    (f : DantzigAgentVertex n hn ⊕ DantzigRandVertex n hn → ℝ) :
    (∑ v ∈ (dantzigMDP n hn p hp).outNeighbors (Sum.inr e),
        (dantzigMDP n hn p hp).prob e v * f v) =
      p e.src * f (Sum.inl (.z e)) + (1 - p e.src) * f (Sum.inl (.base e.src)) := by
  rw [← dantzigProb_sum_mul p e f]; refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦ ?_
  rw [MDP.mem_outNeighbors_inr] at hv
  rw [(dantzigMDP n hn p hp).prob_eq_zero_of_notMem e v hv, zero_mul]
private noncomputable def dantzigEdgeEquiv (n : ℕ) (hn : 1 ≤ n) (p : BlandVertex n → ℝ)
    (hp : ∀ v, v ≠ .s → 0 < p v ∧ p v ≤ 1) :
    DantzigEdgeTag n hn ≃ (dantzigMDP n hn p hp).AgentEdge where
  toFun t := ⟨dantzigEdgePair t, Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩⟩
  invFun a := by classical exact Classical.choose (Finset.mem_image.mp a.2)
  left_inv t := by
    classical exact dantzigEdgePair_injective n hn (Classical.choose_spec
      (Finset.mem_image.mp (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩))).2
  right_inv a := by classical exact Subtype.ext (Classical.choose_spec (Finset.mem_image.mp a.2)).2
/-- `|E^A_n| = 24n + 5`. -/
theorem card_agentEdges_dantzigMDP (n : ℕ) (hn : 1 ≤ n) (p : BlandVertex n → ℝ)
    (hp : ∀ v, v ≠ .s → 0 < p v ∧ p v ≤ 1) :
    Fintype.card (dantzigMDP n hn p hp).AgentEdge = 24 * n + 5 :=
  (Fintype.card_congr (dantzigEdgeEquiv n hn p hp)).symm.trans (card_dantzigEdgeTag n hn)
/-- `|E^R_n| ≤ 12n + 2`. -/
theorem card_randEdges_dantzigMDP_le (n : ℕ) (hn : 1 ≤ n) (p : BlandVertex n → ℝ)
    (hp : ∀ v, v ≠ .s → 0 < p v ∧ p v ≤ 1) :
    (dantzigMDP n hn p hp).randEdges.card ≤ 12 * n + 2 := by
  classical
  have hsub : (dantzigMDP n hn p hp).randEdges ⊆
      (Finset.univ.image fun e : DantzigRandVertex n hn ↦ (e, Sum.inl (.z e))) ∪
      (Finset.univ.image fun e : DantzigRandVertex n hn ↦ (e, Sum.inl (.base e.src))) := by
    rintro ⟨e, u⟩ hu; rcases (mem_randEdges_dantzigMDP_iff e u).mp hu with rfl | ⟨rfl, _⟩
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hc : (Finset.univ : Finset (DantzigRandVertex n hn)).card = 6 * n + 1 :=
    card_dantzigRandVertex n hn
  have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h2 : (Finset.univ.image fun e : DantzigRandVertex n hn ↦
      (e, (Sum.inl (.z e) : DantzigAgentVertex n hn ⊕ DantzigRandVertex n hn))).card ≤
        6 * n + 1 := hc ▸ Finset.card_image_le
  have h3 : (Finset.univ.image fun e : DantzigRandVertex n hn ↦
      (e, (Sum.inl (.base e.src) : DantzigAgentVertex n hn ⊕ DantzigRandVertex n hn))).card ≤
        6 * n + 1 := hc ▸ Finset.card_image_le
  omega
/-- `.base .s` is the sink of `dantzigMDP n hn p hp`. -/
theorem isSink_dantzigMDP (n : ℕ) (hn : 1 ≤ n) (p : BlandVertex n → ℝ)
    (hp : ∀ v, v ≠ .s → 0 < p v ∧ p v ≤ 1) : (dantzigMDP n hn p hp).IsSink (.base .s) := by
  rw [MDP.isSink_iff, MDP.graphReaches_def]
  refine ⟨mem_agentEdges_base_s_iff, reward_base_eq_zero .s (Sum.inl (.base .s)), ?_⟩
  let R := Relation.ReflTransGen (fun x y ↦ y ∈ (dantzigMDP n hn p hp).outNeighbors x)
  have sA {u : DantzigAgentVertex n hn} {v} (h : (u, v) ∈ (dantzigMDP n hn p hp).agentEdges) :
      R (Sum.inl u) v := .single ((MDP.mem_outNeighbors_inl _ u v).mpr h)
  have sR {u : DantzigRandVertex n hn} {v} (h : (u, v) ∈ (dantzigMDP n hn p hp).randEdges) :
      R (Sum.inr u) v := .single ((MDP.mem_outNeighbors_inr _ u v).mpr h)
  have hbase : ∀ v : BlandVertex n, R (Sum.inl (.base v)) (Sum.inl (.base .s)) := by
    intro v; have hr := (isSink_blandMDP n hn).graphReaches (Sum.inl v)
    rw [MDP.graphReaches_def] at hr
    have hgen : ∀ x y : BlandVertex n ⊕ Empty,
        Relation.ReflTransGen (fun a b ↦ b ∈ (blandMDP n hn).outNeighbors a) x y →
          ∀ u w, x = Sum.inl u → y = Sum.inl w → R (Sum.inl (.base u)) (Sum.inl (.base w)) := by
      intro x y hxy; induction hxy with
      | refl => intro u w hu hw; cases Sum.inl.inj (hu.symm.trans hw); exact .refl
      | @tail y z _ hyz ih =>
        intro u w hu hz; rcases y with yv | emp
        · subst hz; have hp1 := ih u yv hu rfl
          have hyzw := (MDP.mem_outNeighbors_inl _ _ _).mp hyz
          by_cases hys : yv = .s
          · subst hys; cases Sum.inl.inj ((mem_agentEdges_s_iff (Sum.inl w)).mp hyzw); exact hp1
          · let e := BlandNonSinkEdge.mkEdge hys hyzw
            exact hp1.trans ((sA (baseToX_mem_agentEdges e)).trans
              ((sA (xToY_mem_agentEdges e)).trans
              ((sR ((mem_randEdges_dantzigMDP_iff e _).mpr (Or.inl rfl))).trans
                (sA (zToBase_mem_agentEdges e)))))
        · exact emp.elim
    exact hgen (Sum.inl v) (Sum.inl .s) hr v .s rfl rfl
  intro u; rcases u with (v | e | e) | e
  · exact hbase v
  · exact (sA (xToBase_mem_agentEdges e)).trans (hbase e.src)
  · exact (sA (zToBase_mem_agentEdges e)).trans (hbase e.dst)
  · exact ((sR ((mem_randEdges_dantzigMDP_iff e _).mpr (Or.inl rfl))).trans
      (sA (zToBase_mem_agentEdges e))).trans (hbase e.dst)
end DantzigMDPAPI
end DantzigMDPDef

/-! ### Part 3: Bland Numbering `dantzigOrder` -/
section DantzigOrder
/-- Bland edge numbering `\mathcal{N}_{\mathcal{D}_n}` on `(dantzigMDP n hn p hp).AgentEdge`. -/
def dantzigOrder (n : ℕ) (hn : 1 ≤ n) (p : BlandVertex n → ℝ)
    (hp : ∀ v, v ≠ .s → 0 < p v ∧ p v ≤ 1)
    (a : (dantzigMDP n hn p hp).AgentEdge) : ℕ :=
  let _ := p; let _ := hp
  match a.1 with
  | (.x e, Sum.inl (.base _)) => blandOrder n hn e.1
  | (.x e, Sum.inr _) => 6 * n + 2 * blandOrder n hn e.1
  | (.base _, Sum.inl (.x e)) => 6 * n + 2 * blandOrder n hn e.1 + 1
  | (.z e, Sum.inl (.base _)) => 18 * n + 3 + blandOrder n hn e.1
  | (.base .s, Sum.inl (.base .s)) => 24 * n + 5 | _ => 0
theorem dantzigOrder_def (n : ℕ) (hn : 1 ≤ n) (p : BlandVertex n → ℝ)
    (hp : ∀ v, v ≠ .s → 0 < p v ∧ p v ≤ 1) (a : (dantzigMDP n hn p hp).AgentEdge) :
    dantzigOrder n hn p hp a =
      match a.1 with
      | (.x e, Sum.inl (.base _)) => blandOrder n hn e.1
      | (.x e, Sum.inr _) => 6 * n + 2 * blandOrder n hn e.1
      | (.base _, Sum.inl (.x e)) => 6 * n + 2 * blandOrder n hn e.1 + 1
      | (.z e, Sum.inl (.base _)) => 18 * n + 3 + blandOrder n hn e.1
      | (.base .s, Sum.inl (.base .s)) => 24 * n + 5 | _ => 0 := by rfl
section DantzigOrderAPI
variable {n : ℕ} {hn : 1 ≤ n} {p : BlandVertex n → ℝ}
  {hp : ∀ v, v ≠ .s → 0 < p v ∧ p v ≤ 1}
@[simp, grind =] theorem dantzigOrder_xToBaseEdge (e : BlandNonSinkEdge n hn) :
    dantzigOrder n hn p hp (xToBaseEdge e) = blandOrder n hn e.1 := by rfl
@[simp, grind =] theorem dantzigOrder_xToYEdge (e : BlandNonSinkEdge n hn) :
    dantzigOrder n hn p hp (xToYEdge e) = 6 * n + 2 * blandOrder n hn e.1 := by rfl
@[simp, grind =] theorem dantzigOrder_baseToXEdge (e : BlandNonSinkEdge n hn) :
    dantzigOrder n hn p hp (baseToXEdge e) = 6 * n + 2 * blandOrder n hn e.1 + 1 := by rfl
@[simp, grind =] theorem dantzigOrder_zToBaseEdge (e : BlandNonSinkEdge n hn) :
    dantzigOrder n hn p hp (zToBaseEdge e) = 18 * n + 3 + blandOrder n hn e.1 := by rfl
@[simp, grind =] theorem dantzigOrder_dantzigSinkLoop :
    dantzigOrder n hn p hp (dantzigSinkLoop (n := n) (hn := hn) (p := p) (hp := hp)) =
      24 * n + 5 := by rfl
private lemma blandOrder_nonSink_bounds (e : BlandNonSinkEdge n hn) :
    1 ≤ blandOrder n hn e.1 ∧ blandOrder n hn e.1 ≤ 6 * n + 1 := by
  have hb := blandOrder_bounds e.1
  have hne : blandOrder n hn e.1 ≠ 6 * n + 2 := fun heq ↦ by
    rw [← blandOrder_sinkLoop (n := n) (hn := hn)] at heq
    have hs := congrArg (fun x : (blandMDP n hn).AgentEdge ↦ x.1.1) (blandOrder_injective n hn heq)
    rw [sinkLoop_val] at hs; exact e.src_ne_s hs
  exact ⟨hb.1, by omega⟩
private def dantzigOrderTagVal (n : ℕ) (hn : 1 ≤ n) : DantzigEdgeTag n hn → ℕ
  | .xToBase e => blandOrder n hn e.1 | .xToY e => 6 * n + 2 * blandOrder n hn e.1
  | .baseToX e => 6 * n + 2 * blandOrder n hn e.1 + 1
  | .zToBase e => 18 * n + 3 + blandOrder n hn e.1 | .sink => 24 * n + 5
private lemma dantzigOrder_eq_tagVal (t : DantzigEdgeTag n hn) :
    dantzigOrder n hn p hp (dantzigEdgeEquiv n hn p hp t) = dantzigOrderTagVal n hn t := by
  cases t <;> rfl
theorem dantzigOrder_injective (n : ℕ) (hn : 1 ≤ n) (p : BlandVertex n → ℝ)
    (hp : ∀ v, v ≠ .s → 0 < p v ∧ p v ≤ 1) : Function.Injective (dantzigOrder n hn p hp) := by
  intro a₁ a₂ heq
  obtain ⟨t₁, rfl⟩ := (dantzigEdgeEquiv n hn p hp).surjective a₁
  obtain ⟨t₂, rfl⟩ := (dantzigEdgeEquiv n hn p hp).surjective a₂
  rw [dantzigOrder_eq_tagVal, dantzigOrder_eq_tagVal] at heq; suffices h : t₁ = t₂ by rw [h]
  cases t₁ with
  | sink =>
    cases t₂ <;> dsimp only [dantzigOrderTagVal] at heq
    all_goals first | rfl | (rename_i e₂; have := blandOrder_nonSink_bounds e₂; omega)
  | _ =>
    rename_i e₁; have := blandOrder_nonSink_bounds e₁
    cases t₂ with
    | sink => dsimp only [dantzigOrderTagVal] at heq; omega
    | _ =>
      rename_i e₂; have := blandOrder_nonSink_bounds e₂; dsimp only [dantzigOrderTagVal] at heq
      first | omega | exact congrArg _ (Subtype.ext (blandOrder_injective n hn (by omega)))
theorem dantzigOrder_bounds (a : (dantzigMDP n hn p hp).AgentEdge) :
    1 ≤ dantzigOrder n hn p hp a ∧ dantzigOrder n hn p hp a ≤ 24 * n + 5 := by
  obtain ⟨t, rfl⟩ := (dantzigEdgeEquiv n hn p hp).surjective a; rw [dantzigOrder_eq_tagVal]
  cases t <;> dsimp only [dantzigOrderTagVal] <;>
    first | omega | (rename_i e; have := blandOrder_nonSink_bounds e; omega)
theorem dantzigOrder_xToBase_lt_xToY (e₁ e₂ : BlandNonSinkEdge n hn) :
    dantzigOrder n hn p hp (xToBaseEdge e₁) < dantzigOrder n hn p hp (xToYEdge e₂) := by
  have := blandOrder_nonSink_bounds e₁; have := blandOrder_nonSink_bounds e₂; simp; omega
theorem dantzigOrder_xToBase_lt_baseToX (e₁ e₂ : BlandNonSinkEdge n hn) :
    dantzigOrder n hn p hp (xToBaseEdge e₁) < dantzigOrder n hn p hp (baseToXEdge e₂) := by
  have := blandOrder_nonSink_bounds e₁; have := blandOrder_nonSink_bounds e₂; simp; omega
theorem dantzigOrder_xToY_lt_xToY_iff (e₁ e₂ : BlandNonSinkEdge n hn) :
    dantzigOrder n hn p hp (xToYEdge e₁) < dantzigOrder n hn p hp (xToYEdge e₂) ↔
      blandOrder n hn e₁.1 < blandOrder n hn e₂.1 := by simp
theorem dantzigOrder_baseToX_eq_xToY_add_one (e : BlandNonSinkEdge n hn) :
    dantzigOrder n hn p hp (baseToXEdge e) = dantzigOrder n hn p hp (xToYEdge e) + 1 := by simp
theorem dantzigOrder_baseToX_le_of_xToY_lt (e : BlandNonSinkEdge n hn)
    {a : (dantzigMDP n hn p hp).AgentEdge}
    (hlt : dantzigOrder n hn p hp (xToYEdge e) < dantzigOrder n hn p hp a) :
    dantzigOrder n hn p hp (baseToXEdge e) ≤ dantzigOrder n hn p hp a := by
  rw [dantzigOrder_baseToX_eq_xToY_add_one]; omega
theorem dantzigOrder_baseToX_lt_of_xToY_lt (e : BlandNonSinkEdge n hn)
    {a : (dantzigMDP n hn p hp).AgentEdge} (hne : a ≠ baseToXEdge e)
    (hlt : dantzigOrder n hn p hp (xToYEdge e) < dantzigOrder n hn p hp a) :
    dantzigOrder n hn p hp (baseToXEdge e) < dantzigOrder n hn p hp a :=
  lt_of_le_of_ne (dantzigOrder_baseToX_le_of_xToY_lt e hlt) fun heq ↦
    hne (dantzigOrder_injective n hn p hp heq).symm
end DantzigOrderAPI
end DantzigOrder

/-! ### Part 4: Orientation, Twin Policies, Observations 17-19, and Lemmas 20-21 -/
section TwinPolicies
variable {n : ℕ} {hn : 1 ≤ n} {p : BlandVertex n → ℝ}
  {hp : ∀ v, v ≠ .s → 0 < p v ∧ p v ≤ 1}
/-- Active non-sink edge `(v, π(v))` at `v ≠ .s` under `π : Policy (blandMDP n hn)`. -/
def activeNonSinkEdge (π : Policy (blandMDP n hn)) {v : BlandVertex n} (hv : v ≠ .s) :
    BlandNonSinkEdge n hn :=
  BlandNonSinkEdge.mkEdge hv (sum_inl_policyNext π v ▸ π.mem_agentEdges v)
@[simp, grind =] theorem activeNonSinkEdge_src (π : Policy (blandMDP n hn))
    {v : BlandVertex n} (hv : v ≠ .s) : (activeNonSinkEdge π hv).src = v := by rfl
@[simp, grind =] theorem activeNonSinkEdge_dst (π : Policy (blandMDP n hn))
    {v : BlandVertex n} (hv : v ≠ .s) : (activeNonSinkEdge π hv).dst = policyNext π v := by rfl
theorem activeNonSinkEdge_eq_iff (π : Policy (blandMDP n hn)) {v : BlandVertex n} (hv : v ≠ .s)
    (e : BlandNonSinkEdge n hn) :
    activeNonSinkEdge π hv = e ↔ e.src = v ∧ π v = Sum.inl e.dst := by
  rw [BlandNonSinkEdge.eq_iff, activeNonSinkEdge_src, activeNonSinkEdge_dst]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2 ▸ (sum_inl_policyNext π v).symm⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1.symm, policyNext_eq_of_eq_inl h2⟩⟩
/-- `v` is `w`-oriented with respect to `π'` in `dantzigMDP`. -/
def IsOriented (π' : Policy (dantzigMDP n hn p hp)) (v w : BlandVertex n) : Prop :=
  ∃ (hv : v ≠ .s) (hw : (v, Sum.inl w) ∈ (blandMDP n hn).agentEdges),
    let e := BlandNonSinkEdge.mkEdge hv hw
    π' (.base v) = Sum.inl (.x e) ∧ π' (.x e) = Sum.inr e ∧
      ∀ (u : BlandVertex n) (hu : (v, Sum.inl u) ∈ (blandMDP n hn).agentEdges),
        u ≠ w → π' (.x (BlandNonSinkEdge.mkEdge hv hu)) = Sum.inl (.base v)
theorem isOriented_def (π' : Policy (dantzigMDP n hn p hp)) (v w : BlandVertex n) :
    IsOriented π' v w =
      ∃ (hv : v ≠ .s) (hw : (v, Sum.inl w) ∈ (blandMDP n hn).agentEdges),
        let e := BlandNonSinkEdge.mkEdge hv hw
        π' (.base v) = Sum.inl (.x e) ∧ π' (.x e) = Sum.inr e ∧
          ∀ (u : BlandVertex n) (hu : (v, Sum.inl u) ∈ (blandMDP n hn).agentEdges),
            u ≠ w → π' (.x (BlandNonSinkEdge.mkEdge hv hu)) = Sum.inl (.base v) := by rfl
/-- `π'` is the twin policy of `π` if every `v ≠ .s` is `π(v)`-oriented w.r.t. `π'`. -/
def IsTwinPolicy (π' : Policy (dantzigMDP n hn p hp)) (π : Policy (blandMDP n hn)) : Prop :=
  ∀ v : BlandVertex n, v ≠ .s → IsOriented π' v (policyNext π v)
theorem isTwinPolicy_def (π' : Policy (dantzigMDP n hn p hp)) (π : Policy (blandMDP n hn)) :
    IsTwinPolicy π' π = ∀ v : BlandVertex n, v ≠ .s → IsOriented π' v (policyNext π v) := by rfl
/-- Canonical twin policy `π'` in `dantzigMDP` corresponding to `π : Policy (blandMDP n hn)`. -/
def twinPolicy (π : Policy (blandMDP n hn)) : Policy (dantzigMDP n hn p hp) where
  toFun
    | .base v =>
      if hv : v = .s then Sum.inl (.base .s) else Sum.inl (.x (activeNonSinkEdge π hv))
    | .x e => if π e.src = Sum.inl e.dst then Sum.inr e else Sum.inl (.base e.src)
    | .z e => Sum.inl (.base e.dst)
  mem_agentEdges u := by
    cases u with
    | base v =>
      by_cases hv : v = .s
      · subst hv; simp
      · simp only [hv, ↓reduceDIte]
        simpa using baseToX_mem_agentEdges (p := p) (hp := hp) (activeNonSinkEdge π hv)
    | x e => dsimp only; split_ifs <;> simp
    | z e => simp
@[simp, grind =] theorem twinPolicy_base_s (π : Policy (blandMDP n hn)) :
    twinPolicy (p := p) (hp := hp) π (.base .s) = Sum.inl (.base .s) := by simp [twinPolicy]
theorem twinPolicy_base_ne (π : Policy (blandMDP n hn)) {v : BlandVertex n} (hv : v ≠ .s) :
    twinPolicy (p := p) (hp := hp) π (.base v) = Sum.inl (.x (activeNonSinkEdge π hv)) := by
  simp [twinPolicy, hv]
@[simp, grind =] theorem twinPolicy_x (π : Policy (blandMDP n hn)) (e : BlandNonSinkEdge n hn) :
    twinPolicy (p := p) (hp := hp) π (.x e) =
      if π e.src = Sum.inl e.dst then Sum.inr e else Sum.inl (.base e.src) := by rfl
@[simp, grind =] theorem twinPolicy_z (π : Policy (blandMDP n hn)) (e : BlandNonSinkEdge n hn) :
    twinPolicy (p := p) (hp := hp) π (.z e) = Sum.inl (.base e.dst) := by rfl
theorem twinPolicy_x_of_active {π : Policy (blandMDP n hn)} {e : BlandNonSinkEdge n hn}
    (hact : π e.src = Sum.inl e.dst) :
    twinPolicy (p := p) (hp := hp) π (.x e) = Sum.inr e := by simp [hact]
theorem twinPolicy_x_of_inactive {π : Policy (blandMDP n hn)} {e : BlandNonSinkEdge n hn}
    (hinact : π e.src ≠ Sum.inl e.dst) :
    twinPolicy (p := p) (hp := hp) π (.x e) = Sum.inl (.base e.src) := by simp [hinact]
theorem isTwinPolicy_twinPolicy (π : Policy (blandMDP n hn)) :
    IsTwinPolicy (twinPolicy (p := p) (hp := hp) π) π := fun v hv ↦
  ⟨hv, sum_inl_policyNext π v ▸ π.mem_agentEdges v, twinPolicy_base_ne π hv,
    twinPolicy_x_of_active (by simp),
    fun _ _ hune ↦ twinPolicy_x_of_inactive fun h ↦ hune (policyNext_eq_of_eq_inl h).symm⟩
theorem isTwinPolicy_iff_eq_twinPolicy (π' : Policy (dantzigMDP n hn p hp))
    (π : Policy (blandMDP n hn)) : IsTwinPolicy π' π ↔ π' = twinPolicy π := by
  refine ⟨fun htwin ↦ ?_, fun heq ↦ heq ▸ isTwinPolicy_twinPolicy π⟩
  ext u; cases u with
  | base v =>
    by_cases hv : v = .s
    · subst hv; exact (π'.apply_sink (isSink_dantzigMDP n hn p hp)).trans (twinPolicy_base_s π).symm
    · obtain ⟨hv', _, hbase, _⟩ := htwin v hv; exact hbase.trans (twinPolicy_base_ne π hv').symm
  | x e =>
    obtain ⟨hv', hw', _, hx_act, hx_inact⟩ := htwin e.src e.src_ne_s
    by_cases hact : π e.src = Sum.inl e.dst
    · have heq : e = BlandNonSinkEdge.mkEdge hv' hw' :=
        (BlandNonSinkEdge.eq_iff _ _).mpr ⟨rfl, (policyNext_eq_of_eq_inl hact).symm⟩
      rw [heq]; exact hx_act.trans (by rw [← heq]; exact (twinPolicy_x_of_active hact).symm)
    · have heq : e = BlandNonSinkEdge.mkEdge hv' e.mem_agentEdges_src_dst :=
        (BlandNonSinkEdge.eq_iff _ _).mpr ⟨rfl, rfl⟩
      rw [heq]; exact (hx_inact e.dst e.mem_agentEdges_src_dst fun hd ↦
        hact (by rw [← sum_inl_policyNext π e.src, hd])).trans
          (by rw [← heq]; exact (twinPolicy_x_of_inactive hact).symm)
  | z e =>
    exact ((mem_agentEdges_z_iff e (π' (.z e))).mp (π'.mem_agentEdges (.z e))).trans
      (twinPolicy_z π e).symm
theorem twinPolicy_injective :
    Function.Injective (twinPolicy (n := n) (hn := hn) (p := p) (hp := hp)) := by
  intro π₁ π₂ heq; ext v; by_cases hv : v = .s
  · subst hv; rw [π₁.apply_sink (isSink_blandMDP n hn), π₂.apply_sink (isSink_blandMDP n hn)]
  · have h := congrFun (congrArg Policy.toFun heq) (.base v)
    rw [twinPolicy_base_ne π₁ hv, twinPolicy_base_ne π₂ hv] at h
    have hd := congrArg BlandNonSinkEdge.dst (DantzigAgentVertex.x.inj (Sum.inl.inj h))
    simp only [activeNonSinkEdge_dst] at hd
    rw [← sum_inl_policyNext π₁ v, ← sum_inl_policyNext π₂ v, hd]
private lemma weakUnichain_bland_reaches_s {π : Policy (blandMDP n hn)}
    (hπ : (blandMDP n hn).IsWeakUnichain π) (v : BlandVertex n) :
    ∃ t : ℕ, (policyNext π)^[t] v = .s := by
  obtain ⟨s', hs', hreach⟩ := (blandMDP n hn).isWeakUnichain_iff_exists_sink_pow_pos π |>.mp hπ
  cases hs'.eq (isSink_blandMDP n hn)
  obtain ⟨t, ht⟩ := hreach (Sum.inl v); rw [policyMatrix_pow_blandMDP] at ht
  exact ⟨t, by by_contra hne; simp [hne] at ht⟩
private lemma matrix_pow_eq_zero_of_closed {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} {C : Set S} (hclosed : ∀ x ∈ C, ∀ y ∉ C, P x y = 0)
    (t : ℕ) {x : S} (hx : x ∈ C) {y : S} (hy : y ∉ C) : (P ^ t) x y = 0 := by
  classical induction t generalizing x with
  | zero => simp [show x ≠ y from fun h ↦ hy (h ▸ hx)]
  | succ t ih =>
    rw [pow_succ', Matrix.mul_apply]; refine Finset.sum_eq_zero fun z _ ↦ ?_
    by_cases hz : z ∈ C
    · rw [ih hz, mul_zero]
    · rw [hclosed x hx z hz, zero_mul]
private lemma not_weakUnichain_of_closed {σ : Policy (dantzigMDP n hn p hp)}
    (hσ : (dantzigMDP n hn p hp).IsWeakUnichain σ)
    {C : Set (DantzigAgentVertex n hn ⊕ DantzigRandVertex n hn)}
    (hC : ∀ a ∈ C, ∀ b ∉ C, (dantzigMDP n hn p hp).policyMatrix σ a b = 0)
    {u : DantzigAgentVertex n hn ⊕ DantzigRandVertex n hn} (hu : u ∈ C)
    (hs : Sum.inl (.base .s) ∉ C) : False := by
  obtain ⟨s', hs', hreach⟩ :=
    ((dantzigMDP n hn p hp).isWeakUnichain_iff_exists_sink_pow_pos σ).mp hσ
  cases hs'.eq (isSink_dantzigMDP n hn p hp); obtain ⟨m, hm⟩ := hreach u
  linarith [matrix_pow_eq_zero_of_closed hC m hu hs]
private lemma isWeakUnichain_bland_of_dantzig_projection {σ : Policy (dantzigMDP n hn p hp)}
    (hσ : (dantzigMDP n hn p hp).IsWeakUnichain σ) {π : Policy (blandMDP n hn)}
    (hproj : ∀ w : BlandVertex n, w ≠ .s → ∃ e : BlandNonSinkEdge n hn,
      e.src = w ∧ e.dst = policyNext π w ∧ σ (.base w) = Sum.inl (.x e) ∧ σ (.x e) = Sum.inr e) :
    (blandMDP n hn).IsWeakUnichain π := by
  refine isWeakUnichain_blandMDP_of_forall_iterate fun u ↦ ?_; classical
  let edge (w : BlandVertex n) (hw : w ≠ .s) := Classical.choose (hproj w hw)
  have hedge (w : BlandVertex n) (hw : w ≠ .s) := Classical.choose_spec (hproj w hw)
  let R : Set (BlandVertex n) := {w | ∃ t : ℕ, (policyNext π)^[t] u = w}
  let C : Set (DantzigAgentVertex n hn ⊕ DantzigRandVertex n hn) :=
    {y | ∃ w ∈ R, y = Sum.inl (.base w) ∨ (∃ hw : w ≠ .s, let e := edge w hw
      y = Sum.inl (.x e) ∨ y = Sum.inr e ∨ y = Sum.inl (.z e))}
  by_contra hns
  refine not_weakUnichain_of_closed hσ (C := C) (fun a ha b hb ↦ ?_)
    ⟨u, ⟨0, rfl⟩, Or.inl rfl⟩ ?_
  · rcases ha with ⟨w, hwR, rfl | ⟨hw, rfl | rfl | rfl⟩⟩
    · rw [MDP.policyMatrix_inl]; split_ifs with h
      · exfalso; apply hb; subst h; by_cases hws : w = .s
        · subst hws; rw [σ.apply_sink (isSink_dantzigMDP n hn p hp)]; exact ⟨.s, hwR, Or.inl rfl⟩
        · rw [(hedge w hws).2.2.1]; exact ⟨w, hwR, Or.inr ⟨hws, Or.inl rfl⟩⟩
      · rfl
    · rw [MDP.policyMatrix_inl, (hedge w hw).2.2.2]; split_ifs with h
      · exact absurd ⟨w, hwR, Or.inr ⟨hw, Or.inr (Or.inl h)⟩⟩ hb
      · rfl
    · exact (MDP.policyMatrix_inr _ _ _ _).trans (prob_eq_zero_of_ne (edge w hw)
        (fun h ↦ hb ⟨w, hwR, Or.inr ⟨hw, Or.inr (Or.inr h)⟩⟩)
        (fun h ↦ hb ⟨w, hwR, Or.inl (by rw [h, (hedge w hw).1])⟩))
    · rw [MDP.policyMatrix_inl]; split_ifs with h
      · exfalso; apply hb; subst h
        rw [(mem_agentEdges_z_iff (edge w hw) (σ (.z (edge w hw)))).mp
          (σ.mem_agentEdges (.z (edge w hw))), (hedge w hw).2.1]
        obtain ⟨t, ht⟩ := hwR
        exact ⟨policyNext π w, ⟨t + 1, by rw [Function.iterate_succ_apply', ht]⟩, Or.inl rfl⟩
      · rfl
  · rintro ⟨w, hwR, hw1 | ⟨_, hx | hy | hz⟩⟩
    · cases DantzigAgentVertex.base.inj (Sum.inl.inj hw1); exact hns hwR
    · cases Sum.inl.inj hx
    · cases hy
    · cases Sum.inl.inj hz
theorem twinPolicy_isWeakUnichain_iff (π : Policy (blandMDP n hn)) :
    (dantzigMDP n hn p hp).IsWeakUnichain (twinPolicy (p := p) (hp := hp) π) ↔
      (blandMDP n hn).IsWeakUnichain π := by
  let G := dantzigMDP n hn p hp; let π' := twinPolicy (p := p) (hp := hp) π
  constructor
  · exact fun hwu' ↦ isWeakUnichain_bland_of_dantzig_projection hwu' fun w hw ↦
      ⟨activeNonSinkEdge π hw, rfl, rfl, twinPolicy_base_ne π hw, twinPolicy_x_of_active (by simp)⟩
  · intro hwu; rw [MDP.isWeakUnichain_iff_exists_sink_pow_pos]
    refine ⟨.base .s, isSink_dantzigMDP n hn p hp, ?_⟩
    have hst := G.isStochasticMatrix_policyMatrix π'
    have hmul {k m : ℕ} {a b c : DantzigAgentVertex n hn ⊕ DantzigRandVertex n hn}
        (ha : 0 < ((G.policyMatrix π') ^ k) a b) (hb : 0 < ((G.policyMatrix π') ^ m) b c) :
        0 < ((G.policyMatrix π') ^ (k + m)) a c := by
      rw [pow_add, Matrix.mul_apply]; exact lt_of_lt_of_le (mul_pos ha hb) (Finset.single_le_sum
        (fun w _ ↦ mul_nonneg ((Matrix.isStochasticMatrix_pow hst k).nonneg a w)
          ((Matrix.isStochasticMatrix_pow hst m).nonneg w c)) (Finset.mem_univ b))
    have stepA {a : DantzigAgentVertex n hn} {b} (h : π' a = b) :
        0 < ((G.policyMatrix π') ^ 1) (Sum.inl a) b := by simp [MDP.policyMatrix_inl, h]
    have hrand (e : BlandNonSinkEdge n hn) :
        0 < ((G.policyMatrix π') ^ 1) (Sum.inr e) (Sum.inl (.z e)) := by
      simpa [G, MDP.policyMatrix_inr, prob_z_self] using (hp e.src e.src_ne_s).1
    have hbase : ∀ v : BlandVertex n,
        ∃ m : ℕ, 0 < ((G.policyMatrix π') ^ m) (Sum.inl (.base v)) (Sum.inl (.base .s)) := by
      intro v; obtain ⟨t, ht⟩ := weakUnichain_bland_reaches_s hwu v
      induction t generalizing v with
      | zero => simp only [Function.iterate_zero, id_eq] at ht; subst ht; exact ⟨0, by simp⟩
      | succ t ih =>
        by_cases hvs : v = .s
        · subst hvs; exact ⟨0, by simp⟩
        · rw [Function.iterate_succ_apply] at ht
          obtain ⟨m, hm⟩ := ih (policyNext π v) ht; let e := activeNonSinkEdge π hvs
          exact ⟨4 + m, hmul (hmul (hmul (stepA (twinPolicy_base_ne π hvs)) (stepA
            (twinPolicy_x_of_active (e := e) (by simp [e])))) (hmul (hrand e)
            (stepA (twinPolicy_z (p := p) (hp := hp) π e)))) hm⟩
    intro u; rcases u with (v | e | e) | e
    · exact hbase v
    · by_cases hact : π e.src = Sum.inl e.dst
      · obtain ⟨m, hm⟩ := hbase e.dst; exact ⟨3 + m, hmul (hmul (stepA (twinPolicy_x_of_active
          hact)) (hmul (hrand e) (stepA (twinPolicy_z π e)))) hm⟩
      · obtain ⟨m, hm⟩ := hbase e.src
        exact ⟨1 + m, hmul (stepA (twinPolicy_x_of_inactive hact)) hm⟩
    · obtain ⟨m, hm⟩ := hbase e.dst; exact ⟨1 + m, hmul (stepA (twinPolicy_z π e)) hm⟩
    · obtain ⟨m, hm⟩ := hbase e.dst
      exact ⟨2 + m, hmul (hmul (hrand e) (stepA (twinPolicy_z π e))) hm⟩
/-- **Observation 18, Part 1**. -/
theorem twinPolicy_isWeakUnichain {π : Policy (blandMDP n hn)}
    (hπ : (blandMDP n hn).IsWeakUnichain π) :
    (dantzigMDP n hn p hp).IsWeakUnichain (twinPolicy (p := p) (hp := hp) π) :=
  (twinPolicy_isWeakUnichain_iff π).mpr hπ
private noncomputable def twinLiftVal (π : Policy (blandMDP n hn)) :
    DantzigAgentVertex n hn ⊕ DantzigRandVertex n hn → ℝ
  | Sum.inl (.base v) => (blandMDP n hn).policyValue π (Sum.inl v)
  | Sum.inl (.x e) => (blandMDP n hn).policyValue π (Sum.inl e.src)
  | Sum.inl (.z e) =>
    (blandMDP n hn).reward e.src (Sum.inl e.dst) + (blandMDP n hn).policyValue π (Sum.inl e.dst)
  | Sum.inr e =>
    p e.src * ((blandMDP n hn).reward e.src (Sum.inl e.dst) +
      (blandMDP n hn).policyValue π (Sum.inl e.dst)) +
      (1 - p e.src) * (blandMDP n hn).policyValue π (Sum.inl e.src)
private lemma twinPolicy_policyValue_eq_twinLiftVal {π : Policy (blandMDP n hn)}
    (hπ : (blandMDP n hn).IsWeakUnichain π) :
    (dantzigMDP n hn p hp).policyValue (twinPolicy (p := p) (hp := hp) π) =
      twinLiftVal (p := p) π := by
  have hbell := (blandMDP n hn).satisfiesBellman_policyValue hπ
  refine (MDP.eq_policyValue_of_satisfiesBellman (twinPolicy_isWeakUnichain hπ) ?_).symm
  rw [MDP.satisfiesBellman_iff]; refine ⟨fun u ↦ ?_, fun e ↦ ?_, fun s' hs' ↦ ?_⟩
  · cases u with
    | base v =>
      by_cases hv : v = .s
      · subst hv; simp [twinLiftVal, twinPolicy_base_s]
      · simp [twinLiftVal, twinPolicy_base_ne π hv]
    | x e =>
      by_cases hact : π e.src = Sum.inl e.dst
      · rw [twinPolicy_x_of_active hact]; have hb := hbell.agent_eq e.src; rw [hact] at hb
        simp only [twinLiftVal, reward_x_eq_zero, zero_add]; rw [← hb]; ring
      · simp [twinLiftVal, twinPolicy_x_of_inactive hact]
    | z e => simp [twinLiftVal]
  · rw [sum_outNeighbors_prob_mul]; rfl
  · cases hs'.eq (isSink_dantzigMDP n hn p hp)
    exact (blandMDP n hn).policyValue_sink π (isSink_blandMDP n hn)
private lemma policyValue_eq_zero_of_not_weakUnichain {VA VR : Type*} [Fintype VA] [Fintype VR]
    [DecidableEq VA] [DecidableEq VR] {G : MDP VA VR} {π : Policy G} (hnot : ¬ G.IsWeakUnichain π) :
    G.policyValue π = 0 := by
  rw [MDP.policyValue_def]
  simp [show ¬ ∃ s' : VA, G.IsSink s' ∧ G.IsWeakUnichain π from fun ⟨_, _, hw⟩ ↦ hnot hw]
private lemma twinPolicy_policyValue_base_or_x (π : Policy (blandMDP n hn)) :
    (∀ v, (dantzigMDP n hn p hp).policyValue (twinPolicy (p := p) (hp := hp) π)
      (Sum.inl (.base v)) = (blandMDP n hn).policyValue π (Sum.inl v)) ∧
    (∀ e : BlandNonSinkEdge n hn,
      (dantzigMDP n hn p hp).policyValue (twinPolicy (p := p) (hp := hp) π)
        (Sum.inl (.x e)) = (blandMDP n hn).policyValue π (Sum.inl e.src)) := by
  by_cases hπ : (blandMDP n hn).IsWeakUnichain π
  · rw [twinPolicy_policyValue_eq_twinLiftVal hπ]; exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  · rw [policyValue_eq_zero_of_not_weakUnichain (by rwa [twinPolicy_isWeakUnichain_iff]),
      policyValue_eq_zero_of_not_weakUnichain hπ]; exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- **Observation 17** on `.base v`. -/
theorem twinPolicy_policyValue_base (π : Policy (blandMDP n hn)) (v : BlandVertex n) :
    (dantzigMDP n hn p hp).policyValue (twinPolicy (p := p) (hp := hp) π) (Sum.inl (.base v)) =
      (blandMDP n hn).policyValue π (Sum.inl v) :=
  (twinPolicy_policyValue_base_or_x π).1 v
theorem twinPolicy_policyValue_x (π : Policy (blandMDP n hn)) (e : BlandNonSinkEdge n hn) :
    (dantzigMDP n hn p hp).policyValue (twinPolicy (p := p) (hp := hp) π) (Sum.inl (.x e)) =
      (blandMDP n hn).policyValue π (Sum.inl e.src) :=
  (twinPolicy_policyValue_base_or_x π).2 e
theorem twinPolicy_policyValue_z {π : Policy (blandMDP n hn)}
    (hπ : (blandMDP n hn).IsWeakUnichain π) (e : BlandNonSinkEdge n hn) :
    (dantzigMDP n hn p hp).policyValue (twinPolicy (p := p) (hp := hp) π) (Sum.inl (.z e)) =
      (blandMDP n hn).reward e.src (Sum.inl e.dst) +
        (blandMDP n hn).policyValue π (Sum.inl e.dst) := by
  rw [twinPolicy_policyValue_eq_twinLiftVal hπ]; rfl
theorem twinPolicy_policyValue_y {π : Policy (blandMDP n hn)}
    (hπ : (blandMDP n hn).IsWeakUnichain π) (e : BlandNonSinkEdge n hn) :
    (dantzigMDP n hn p hp).policyValue (twinPolicy (p := p) (hp := hp) π) (Sum.inr e) =
      p e.src * ((blandMDP n hn).reward e.src (Sum.inl e.dst) +
        (blandMDP n hn).policyValue π (Sum.inl e.dst)) +
        (1 - p e.src) * (blandMDP n hn).policyValue π (Sum.inl e.src) := by
  rw [twinPolicy_policyValue_eq_twinLiftVal hπ]; rfl
theorem policyValue_twinPolicy_pi0_base (v : BlandVertex n) :
    (dantzigMDP n hn p hp).policyValue
        (twinPolicy (p := p) (hp := hp) (canonicalPolicy n hn 0 (by positivity)))
        (Sum.inl (.base v)) = 0 := by rw [twinPolicy_policyValue_base, policyValue_pi0]; rfl
theorem policyValue_twinPolicy_pi0_x (e : BlandNonSinkEdge n hn) :
    (dantzigMDP n hn p hp).policyValue
        (twinPolicy (p := p) (hp := hp) (canonicalPolicy n hn 0 (by positivity)))
        (Sum.inl (.x e)) = 0 := by rw [twinPolicy_policyValue_x, policyValue_pi0]; rfl
/-- **Observation 19**. -/
theorem only_xy_improving_for_twin {π : Policy (blandMDP n hn)}
    (hπ : (blandMDP n hn).IsWeakUnichain π)
    {u : DantzigAgentVertex n hn}
    {v : DantzigAgentVertex n hn ⊕ DantzigRandVertex n hn}
    (himp : (dantzigMDP n hn p hp).IsImprovingSwitch (twinPolicy (p := p) (hp := hp) π) u v) :
    ∃ e : BlandNonSinkEdge n hn, u = .x e ∧ v = Sum.inr e := by
  rcases (MDP.isImprovingSwitch_iff _ _ _ _).mp himp with ⟨he, hpos⟩; cases u with
  | base w =>
    by_cases hws : w = .s
    · subst hws; exact absurd himp ((dantzigMDP n hn p hp).not_isImprovingSwitch_sink
        (twinPolicy_isWeakUnichain hπ) (isSink_dantzigMDP n hn p hp) v)
    · obtain ⟨e, hes, rfl⟩ := (mem_agentEdges_base_iff hws v).mp he
      rw [MDP.reducedCost_def, reward_base_eq_zero, twinPolicy_policyValue_x,
        twinPolicy_policyValue_base, hes] at hpos; linarith
  | x e =>
    rcases (mem_agentEdges_x_iff e v).mp he with rfl | rfl
    · rw [MDP.reducedCost_def, reward_x_eq_zero, twinPolicy_policyValue_base,
        twinPolicy_policyValue_x] at hpos; linarith
    · exact ⟨e, rfl, rfl⟩
  | z e =>
    rw [(mem_agentEdges_z_iff e v).mp he, ← twinPolicy_z (p := p) (hp := hp) π e,
      (dantzigMDP n hn p hp).reducedCost_self (twinPolicy_isWeakUnichain hπ)] at hpos; linarith
/-- **Lemma 20, Part 1**. -/
theorem reducedCost_twinPolicy_xy {π : Policy (blandMDP n hn)}
    (hπ : (blandMDP n hn).IsWeakUnichain π) (e : BlandNonSinkEdge n hn) :
    (dantzigMDP n hn p hp).reducedCost (twinPolicy (p := p) (hp := hp) π) (.x e) (Sum.inr e) =
      p e.src * (blandMDP n hn).reducedCost π e.src (Sum.inl e.dst) := by
  rw [MDP.reducedCost_def, reward_x_eq_zero, twinPolicy_policyValue_y hπ,
    twinPolicy_policyValue_x, MDP.reducedCost_def]; ring
/-- **Lemma 20, Part 2**. -/
theorem isImprovingSwitch_twinPolicy_xy_iff {π : Policy (blandMDP n hn)}
    (hπ : (blandMDP n hn).IsWeakUnichain π) (e : BlandNonSinkEdge n hn) :
    (dantzigMDP n hn p hp).IsImprovingSwitch (twinPolicy (p := p) (hp := hp) π) (.x e)
        (Sum.inr e) ↔
      (blandMDP n hn).IsImprovingSwitch π e.src (Sum.inl e.dst) := by
  rw [MDP.isImprovingSwitch_iff, MDP.isImprovingSwitch_iff, reducedCost_twinPolicy_xy hπ e]
  simp [e.mem_agentEdges_src_dst, mul_pos_iff_of_pos_left (hp e.src e.src_ne_s).1]
private lemma optBlandVal_nonneg (v : BlandVertex n) : 0 ≤ optBlandVal n (Sum.inl v) := by
  have h1 : (1 : ℝ) ≤ 2 := by norm_num
  cases v with
  | t => have hp := pow_le_pow_right₀ h1 (show 1 ≤ n + 1 by omega); simp; norm_num at hp; linarith
  | a i =>
    have hp := pow_le_pow_right₀ h1 (show i.1 + 1 ≤ n + 1 by omega)
    simp; linarith
  | b i =>
    have hp := pow_le_pow_right₀ h1 (show i.1 + 2 ≤ n + 1 by omega)
    simp; linarith
  | d | s => simp
private lemma reward_bland_add_opt_nonneg (e : BlandNonSinkEdge n hn) :
    0 ≤ (blandMDP n hn).reward e.src (Sum.inl e.dst) + optBlandVal n (Sum.inl e.dst) := by
  have he := e.mem_agentEdges_src_dst; cases hs : e.src with
  | t => rw [hs] at he; obtain ⟨i, hi⟩ := (mem_agentEdges_t_iff _).mp he
         rw [Sum.inl.inj hi, reward_travel, zero_add]; exact optBlandVal_nonneg (.a i)
  | a i =>
    rw [hs] at he; rcases (mem_agentEdges_a_iff _ _).mp he with h | h | h <;> rw [Sum.inl.inj h]
    · simp only [reward_enter]; exact add_nonneg (by positivity) (optBlandVal_nonneg _)
    · simp only [reward_skip, zero_add]; exact optBlandVal_nonneg _
    · have hp := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
        (show i.1 + 1 ≤ n + 1 by have := i.isLt; omega)
      simp only [reward_board, optBlandVal_t]; linarith
  | b i =>
    rw [hs] at he; rcases (mem_agentEdges_b_iff _ _).mp he with h | h <;> rw [Sum.inl.inj h]
    · exact add_nonneg (by norm_num) (optBlandVal_nonneg _)
    · simp only [reward_leave, zero_add]; exact optBlandVal_nonneg _
  | d => rw [hs] at he; rw [Sum.inl.inj ((mem_agentEdges_d_iff _).mp he)]; simp
  | s => exact absurd hs e.src_ne_s
/-- **Observation 18, Part 2**. -/
theorem twinPolicy_optBlandPolicy_isOptimalPolicy (n : ℕ) (hn : 1 ≤ n)
    (p : BlandVertex n → ℝ) (hp : ∀ v, v ≠ .s → 0 < p v ∧ p v ≤ 1) :
    (dantzigMDP n hn p hp).IsOptimalPolicy (twinPolicy (optBlandPolicy n hn)) := by
  let G := dantzigMDP n hn p hp; let πOpt := optBlandPolicy n hn
  have hwu := optBlandPolicy_isWeakUnichain n hn; have hval := policyValue_optBlandPolicy n hn
  refine MDP.isOptimalPolicy_of_reducedCost_nonpos (twinPolicy_isWeakUnichain hwu)
    (fun x ↦ ?_) (fun u v he ↦ ?_)
  · rcases x with (v | e | e) | e
    · rw [twinPolicy_policyValue_base, hval]; exact optBlandVal_nonneg v
    · rw [twinPolicy_policyValue_x, hval]; exact optBlandVal_nonneg e.src
    · rw [twinPolicy_policyValue_z hwu, hval]; exact reward_bland_add_opt_nonneg e
    · rw [twinPolicy_policyValue_y hwu, hval]
      exact add_nonneg (mul_nonneg (hp e.src e.src_ne_s).1.le (reward_bland_add_opt_nonneg e))
        (mul_nonneg (sub_nonneg.mpr (hp e.src e.src_ne_s).2) (optBlandVal_nonneg e.src))
  · by_contra hpos; push Not at hpos
    have himp : G.IsImprovingSwitch (twinPolicy πOpt) u v :=
      (G.isImprovingSwitch_iff _ _ _).mpr ⟨he, hpos⟩
    obtain ⟨e, rfl, rfl⟩ := only_xy_improving_for_twin hwu himp
    have himp_b := (isImprovingSwitch_twinPolicy_xy_iff hwu e).mp himp
    have hopt := optBlandPolicy_isOptimalPolicy n hn
    have hwu_next := (blandMDP n hn).isWeakUnichain_applySwitch_of_exists_optimal
      hwu ⟨πOpt, hwu, hopt⟩ himp_b
    have hlt := (blandMDP n hn).policyValue_lt_applySwitch hwu himp_b hwu_next
    have hle := (MDP.isOptimalPolicy_iff _ _).mp hopt ((blandMDP n hn).applySwitch πOpt e.src
      (Sum.inl e.dst) e.mem_agentEdges_src_dst) e.src
    rw [(blandMDP n hn).expectedTotalReward_eq_policyValue hwu,
      (blandMDP n hn).expectedTotalReward_eq_policyValue hwu_next, EReal.coe_le_coe_iff] at hle
    linarith
theorem exists_weakUnichain_optimal_dantzigMDP (n : ℕ) (hn : 1 ≤ n) (p : BlandVertex n → ℝ)
    (hp : ∀ v, v ≠ .s → 0 < p v ∧ p v ≤ 1) :
    ∃ π_opt : Policy (dantzigMDP n hn p hp),
      (dantzigMDP n hn p hp).IsWeakUnichain π_opt ∧
        (dantzigMDP n hn p hp).IsOptimalPolicy π_opt :=
  ⟨twinPolicy (optBlandPolicy n hn), twinPolicy_isWeakUnichain (optBlandPolicy_isWeakUnichain n hn),
    twinPolicy_optBlandPolicy_isOptimalPolicy n hn p hp⟩
private lemma dantzig_policyValue_modify_x {σ π : Policy (dantzigMDP n hn p hp)}
    (hσ : (dantzigMDP n hn p hp).IsWeakUnichain σ)
    (hπ : (dantzigMDP n hn p hp).IsWeakUnichain π) (e₀ : BlandNonSinkEdge n hn)
    (h_off : ∀ u : DantzigAgentVertex n hn, u ≠ .x e₀ → σ u = π u)
    (h_at : σ (.x e₀) = Sum.inr e₀)
    (h_no_in : ∀ u : DantzigAgentVertex n hn, u ≠ .x e₀ → π u ≠ Sum.inl (.x e₀)) :
    (dantzigMDP n hn p hp).policyValue σ = fun u ↦
      if u = Sum.inl (.x e₀) then (dantzigMDP n hn p hp).policyValue π (Sum.inr e₀)
      else (dantzigMDP n hn p hp).policyValue π u := by
  let G := dantzigMDP n hn p hp; refine (MDP.eq_policyValue_of_satisfiesBellman hσ ?_).symm
  have hbell := G.satisfiesBellman_policyValue hπ
  rw [MDP.satisfiesBellman_iff]; refine ⟨fun u ↦ ?_, fun r ↦ ?_, fun s' hs' ↦ ?_⟩
  · by_cases hu : u = .x e₀
    · subst hu; simp [h_at]
    · simp only [show Sum.inl u ≠ Sum.inl (.x e₀) from by simp [hu], ↓reduceIte, h_off u hu,
        h_no_in u hu]; exact hbell.agent_eq u
  · simp only [reduceCtorEq, ↓reduceIte]; rw [hbell.rand_eq r]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    rw [MDP.mem_outNeighbors_inr, mem_randEdges_dantzigMDP_iff] at hy
    rcases hy with rfl | ⟨rfl, _⟩ <;> simp [G]
  · cases hs'.eq (isSink_dantzigMDP n hn p hp); simp [isSink_dantzigMDP n hn p hp]
private lemma not_reach_self_of_weakUnichain {π : Policy (blandMDP n hn)}
    (hπ : (blandMDP n hn).IsWeakUnichain π) {v : BlandVertex n} (hv : v ≠ .s) (t : ℕ) :
    (policyNext π)^[t + 1] v ≠ v := by
  intro heq; obtain ⟨m, hm⟩ := weakUnichain_bland_reaches_s hπ v
  have hcy : ∀ q : ℕ, (policyNext π)^[q * (t + 1)] v = v := fun q ↦ by
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.succ_mul, Function.iterate_add_apply, heq, ih]
  have hs : ∀ k : ℕ, (policyNext π)^[m + k] v = .s := fun k ↦ by
    induction k with
    | zero => exact hm
    | succ k ih =>
      rw [Nat.add_succ, Function.iterate_succ_apply', ih]
      exact policyNext_eq_of_eq_inl (π.apply_sink (isSink_blandMDP n hn))
  have h1 := hcy (m + 1)
  rw [show (m + 1) * (t + 1) = m + (m * t + t + 1) by ring, hs] at h1; exact hv h1.symm
private lemma policyValue_bland_eq_of_not_reach {π₁ π₂ : Policy (blandMDP n hn)}
    (h₁ : (blandMDP n hn).IsWeakUnichain π₁) (h₂ : (blandMDP n hn).IsWeakUnichain π₂)
    {v : BlandVertex n} (hagree : ∀ u, u ≠ v → π₁ u = π₂ u)
    {x : BlandVertex n} (hnr : ∀ t : ℕ, (policyNext π₁)^[t] x ≠ v) :
    (blandMDP n hn).policyValue π₁ (Sum.inl x) =
      (blandMDP n hn).policyValue π₂ (Sum.inl x) := by
  obtain ⟨m, hm⟩ := weakUnichain_bland_reaches_s h₁ x
  induction m generalizing x with
  | zero => simp only [Function.iterate_zero, id_eq] at hm; subst hm; simp [isSink_blandMDP n hn]
  | succ m ih =>
    rw [Function.iterate_succ_apply] at hm
    have hneq : policyNext π₁ x = policyNext π₂ x := by
      rw [policyNext_def, policyNext_def, hagree x (hnr 0)]
    have hb₁ := ((blandMDP n hn).satisfiesBellman_policyValue h₁).agent_eq x
    have hb₂ := ((blandMDP n hn).satisfiesBellman_policyValue h₂).agent_eq x
    rw [← sum_inl_policyNext π₁ x] at hb₁; rw [← sum_inl_policyNext π₂ x] at hb₂
    have ihv := ih (fun t ht ↦ hnr (t + 1) (by rw [Function.iterate_succ_apply]; exact ht)) hm
    rw [hb₁, hb₂, ihv, hneq]
private lemma twinPolicy_no_incoming_x (π : Policy (blandMDP n hn)) (e : BlandNonSinkEdge n hn)
    (hne : π e.src ≠ Sum.inl e.dst) :
    ∀ u : DantzigAgentVertex n hn, u ≠ .x e →
      twinPolicy (p := p) (hp := hp) π u ≠ Sum.inl (.x e) := by
  intro u _; cases u with
  | base w =>
    by_cases hws : w = .s
    · subst hws; simp
    · rw [twinPolicy_base_ne π hws]; intro heq
      have he_eq := DantzigAgentVertex.x.inj (Sum.inl.inj heq)
      exact hne ((show w = e.src by rw [← he_eq, activeNonSinkEdge_src]) ▸
        ((activeNonSinkEdge_eq_iff π hws e).mp he_eq).2)
  | x e' => by_cases hact : π e'.src = Sum.inl e'.dst <;> simp [hact]
  | z e' => simp
private lemma applySwitch_two_step_eq_off_old {π : Policy (blandMDP n hn)}
    {e : BlandNonSinkEdge n hn} (_hne : π e.src ≠ Sum.inl e.dst) :
    let G := dantzigMDP n hn p hp
    let π₀' := twinPolicy (p := p) (hp := hp) π
    let π₁' := G.applySwitch π₀' (.x e) (Sum.inr e) (xToY_mem_agentEdges e)
    let π₂' := G.applySwitch π₁' (.base e.src) (Sum.inl (.x e)) (baseToX_mem_agentEdges e)
    let e₀ := activeNonSinkEdge π e.src_ne_s
    let π_new := (blandMDP n hn).applySwitch π e.src (Sum.inl e.dst) e.mem_agentEdges_src_dst
    ∀ u : DantzigAgentVertex n hn, u ≠ .x e₀ → π₂' u = twinPolicy (p := p) (hp := hp) π_new u := by
  intro G π₀' π₁' π₂' e₀ π_new u hu; cases u with
  | base w =>
    by_cases hw : w = e.src
    · subst hw; have ha : activeNonSinkEdge π_new e.src_ne_s = e :=
        (activeNonSinkEdge_eq_iff π_new e.src_ne_s e).mpr ⟨rfl, by simp [π_new]⟩
      simp [π₂', twinPolicy_base_ne π_new e.src_ne_s, ha]
    · by_cases hws : w = .s
      · subst hws; simp [π₂', π₁', π₀', e.src_ne_s.symm]
      · have ha : activeNonSinkEdge π_new hws = activeNonSinkEdge π hws :=
          (activeNonSinkEdge_eq_iff π_new hws _).mpr ⟨rfl, by simp [π_new, hw, sum_inl_policyNext]⟩
        simp [π₂', π₁', π₀', hw, twinPolicy_base_ne π hws, twinPolicy_base_ne π_new hws, ha]
  | x e' =>
    by_cases hee' : e' = e
    · cases hee'; simp [π₂', π₁', π_new]
    · rw [show π₂' (.x e') = π₀' (.x e') by simp [π₂', π₁', hee']]
      by_cases hes : e'.src = e.src
      · have hinact : π e'.src ≠ Sum.inl e'.dst := fun h ↦ hu (by
          rw [show e' = e₀ from ((activeNonSinkEdge_eq_iff π e.src_ne_s e').mpr
            ⟨hes, by rwa [hes] at h⟩).symm])
        have hinact_new : π_new e'.src ≠ Sum.inl e'.dst := by
          rw [hes]; simp only [π_new, MDP.applySwitch_apply, ↓reduceIte, ne_eq, Sum.inl.injEq]
          exact fun hdst ↦ hee' ((BlandNonSinkEdge.eq_iff _ _).mpr ⟨hes, hdst.symm⟩)
        simp [π₀', twinPolicy_x_of_inactive hinact, twinPolicy_x_of_inactive hinact_new]
      · simp [π₀', show π_new e'.src = π e'.src by simp [π_new, hes]]
  | z e' => simp [π₂', π₁', π₀']
theorem applySwitch_three_step_eq_twinPolicy {π : Policy (blandMDP n hn)}
    {e : BlandNonSinkEdge n hn} (hne : π e.src ≠ Sum.inl e.dst) :
    let G := dantzigMDP n hn p hp
    let π₀' := twinPolicy (p := p) (hp := hp) π
    let π₁' := G.applySwitch π₀' (.x e) (Sum.inr e) (xToY_mem_agentEdges e)
    let π₂' := G.applySwitch π₁' (.base e.src) (Sum.inl (.x e)) (baseToX_mem_agentEdges e)
    let e₀ := activeNonSinkEdge π e.src_ne_s
    G.applySwitch π₂' (.x e₀) (Sum.inl (.base e.src))
        (activeNonSinkEdge_src π e.src_ne_s ▸ xToBase_mem_agentEdges e₀) =
      twinPolicy (p := p) (hp := hp)
        ((blandMDP n hn).applySwitch π e.src (Sum.inl e.dst) e.mem_agentEdges_src_dst) := by
  ext u; by_cases hu : u = .x (activeNonSinkEdge π e.src_ne_s)
  · subst hu
    have hact_ne : ((blandMDP n hn).applySwitch π e.src (Sum.inl e.dst) e.mem_agentEdges_src_dst)
        (activeNonSinkEdge π e.src_ne_s).src ≠ Sum.inl (activeNonSinkEdge π e.src_ne_s).dst := by
      simp only [activeNonSinkEdge_src, activeNonSinkEdge_dst, MDP.applySwitch_apply, ↓reduceIte,
        ne_eq, Sum.inl.injEq]
      exact fun hd ↦ hne (by rw [← sum_inl_policyNext π e.src, hd])
    simp [MDP.applySwitch_apply, twinPolicy_x_of_inactive hact_ne]
  · rw [MDP.applySwitch_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hu)]
    exact applySwitch_two_step_eq_off_old hne u hu
/-- **Lemma 21**. -/
theorem reducedCost_three_step_chain {π : Policy (blandMDP n hn)}
    (hπ : (blandMDP n hn).IsWeakUnichain π) {e : BlandNonSinkEdge n hn}
    (himp : (dantzigMDP n hn p hp).IsImprovingSwitch
      (twinPolicy (p := p) (hp := hp) π) (.x e) (Sum.inr e)) :
    let π₀' := twinPolicy (p := p) (hp := hp) π
    let π₁' := (dantzigMDP n hn p hp).applySwitch π₀' (.x e) (Sum.inr e)
      (xToY_mem_agentEdges e)
    let π₂' := (dantzigMDP n hn p hp).applySwitch π₁' (.base e.src) (Sum.inl (.x e))
      (baseToX_mem_agentEdges e)
    let e₀ := activeNonSinkEdge π e.src_ne_s
    (dantzigMDP n hn p hp).reducedCost π₀' (.x e) (Sum.inr e) =
      (dantzigMDP n hn p hp).reducedCost π₁' (.base e.src) (Sum.inl (.x e)) ∧
    (dantzigMDP n hn p hp).reducedCost π₀' (.x e) (Sum.inr e) =
      (dantzigMDP n hn p hp).reducedCost π₂' (.x e₀) (Sum.inl (.base e.src)) := by
  dsimp only; let G := dantzigMDP n hn p hp; let π₀' := twinPolicy (p := p) (hp := hp) π
  let π₁' := G.applySwitch π₀' (.x e) (Sum.inr e) (xToY_mem_agentEdges e)
  let π₂' := G.applySwitch π₁' (.base e.src) (Sum.inl (.x e)) (baseToX_mem_agentEdges e)
  set e₀ := activeNonSinkEdge π e.src_ne_s
  have hwu₀ := twinPolicy_isWeakUnichain (p := p) (hp := hp) hπ
  have hex_opt := exists_weakUnichain_optimal_dantzigMDP n hn p hp
  have hwu₁ := G.isWeakUnichain_applySwitch_of_exists_optimal hwu₀ hex_opt himp
  have himp_b := (isImprovingSwitch_twinPolicy_xy_iff hπ e).mp himp
  have hne_b : π e.src ≠ Sum.inl e.dst := fun hact ↦ by
    have hrc := (blandMDP n hn).reducedCost_self hπ e.src; rw [hact] at hrc
    linarith [himp_b.reducedCost_pos]
  have hee₀ : e ≠ e₀ := fun h ↦ hne_b ((activeNonSinkEdge_eq_iff π e.src_ne_s e).mp h.symm).2
  have hval₁ := dantzig_policyValue_modify_x hwu₁ hwu₀ e (fun u hu ↦ by simp [hu]) (by simp)
    (twinPolicy_no_incoming_x π e hne_b)
  have hpart1 : G.reducedCost π₀' (.x e) (Sum.inr e) =
      G.reducedCost π₁' (.base e.src) (Sum.inl (.x e)) := by
    rw [MDP.reducedCost_def, MDP.reducedCost_def, reward_x_eq_zero, reward_base_eq_zero, hval₁]
    simp only [Sum.inl.injEq, reduceCtorEq, ↓reduceIte]
    rw [twinPolicy_policyValue_x, twinPolicy_policyValue_base]
  have hwu₂ := G.isWeakUnichain_applySwitch_of_exists_optimal hwu₁ hex_opt
    ((G.isImprovingSwitch_iff _ _ _).mpr
      ⟨baseToX_mem_agentEdges e, by linarith [himp.reducedCost_pos]⟩)
  let π_new := (blandMDP n hn).applySwitch π e.src (Sum.inl e.dst) e.mem_agentEdges_src_dst
  have hwu_new := (blandMDP n hn).isWeakUnichain_applySwitch_of_exists_optimal hπ
    ⟨optBlandPolicy n hn, optBlandPolicy_isWeakUnichain n hn, optBlandPolicy_isOptimalPolicy n hn⟩
    himp_b
  have hne_new : π_new e₀.src ≠ Sum.inl e₀.dst := by
    simp only [π_new, e₀, activeNonSinkEdge_src, activeNonSinkEdge_dst, MDP.applySwitch_apply,
      ↓reduceIte, ne_eq, Sum.inl.injEq]
    exact fun hd ↦ hee₀ ((BlandNonSinkEdge.eq_iff _ _).mpr ⟨rfl, hd⟩)
  have hpi2_at : π₂' (.x e₀) = Sum.inr e₀ := by
    have h2 : DantzigAgentVertex.x e₀ ≠ .x e := fun h ↦ hee₀ (DantzigAgentVertex.x.inj h).symm
    simp only [π₂', π₁', π₀', MDP.applySwitch_apply, show DantzigAgentVertex.x e₀ ≠ .base e.src by
      simp, h2, ↓reduceIte]; exact twinPolicy_x_of_active (by simp [e₀, sum_inl_policyNext])
  have hval₂ := dantzig_policyValue_modify_x hwu₂ (twinPolicy_isWeakUnichain hwu_new) e₀
    (applySwitch_two_step_eq_off_old hne_b) hpi2_at (twinPolicy_no_incoming_x π_new e₀ hne_new)
  have hagree : ∀ u : BlandVertex n, u ≠ e.src → π u = π_new u := fun u hu ↦ by simp [π_new, hu]
  have hpi_new_at : π_new e.src = Sum.inl e.dst := by simp [π_new]
  have hval_w := policyValue_bland_eq_of_not_reach hwu_new hπ (x := e.dst)
    (fun u hu ↦ (hagree u hu).symm) fun t ht ↦ not_reach_self_of_weakUnichain hwu_new e.src_ne_s t
    (by rw [Function.iterate_succ_apply, policyNext_eq_of_eq_inl hpi_new_at, ht])
  have hval_e0 := (policyValue_bland_eq_of_not_reach hπ hwu_new (x := e₀.dst) hagree fun t ht ↦
    not_reach_self_of_weakUnichain hπ e.src_ne_s t
      (by rw [Function.iterate_succ_apply, show policyNext π e.src = e₀.dst by simp [e₀], ht])).symm
  have hbell_new := ((blandMDP n hn).satisfiesBellman_policyValue hwu_new).agent_eq e.src
  rw [hpi_new_at, hval_w] at hbell_new
  have hbell_old := ((blandMDP n hn).satisfiesBellman_policyValue hπ).agent_eq e.src
  rw [show π e.src = Sum.inl e₀.dst by rw [← sum_inl_policyNext π e.src]; rfl] at hbell_old
  refine ⟨hpart1, ?_⟩
  rw [MDP.reducedCost_def, MDP.reducedCost_def, reward_x_eq_zero, reward_x_eq_zero, hval₂]
  simp only [Sum.inl.injEq, reduceCtorEq, ↓reduceIte]
  rw [twinPolicy_policyValue_y hπ, twinPolicy_policyValue_x, twinPolicy_policyValue_base,
    twinPolicy_policyValue_y hwu_new, show e₀.src = e.src from rfl, hval_e0, ← hbell_old, hbell_new]
  ring
end TwinPolicies

/-! ### Part 5: Edge Belonging, Induced Bland Policy, Quarter-Integrality, and Lemma 23 -/
section ReducedCostBounds
variable {n : ℕ} {hn : 1 ≤ n} {p : BlandVertex n → ℝ}
  {hp : ∀ v, v ≠ .s → 0 < p v ∧ p v ≤ 1}
/-- **Definition 22**: `a` belongs to `v ≠ .s`. -/
def belongsTo (v : BlandVertex n) (a : (dantzigMDP n hn p hp).AgentEdge) : Prop :=
  v ≠ .s ∧ ∃ e : BlandNonSinkEdge n hn, e.src = v ∧
    (a = xToYEdge e ∨ a = baseToXEdge e ∨ a = xToBaseEdge e)
theorem belongsTo_def (v : BlandVertex n) (a : (dantzigMDP n hn p hp).AgentEdge) :
    belongsTo v a = (v ≠ .s ∧ ∃ e : BlandNonSinkEdge n hn, e.src = v ∧
      (a = xToYEdge e ∨ a = baseToXEdge e ∨ a = xToBaseEdge e)) := by rfl
@[grind =] theorem belongsTo_iff (v : BlandVertex n) (a : (dantzigMDP n hn p hp).AgentEdge) :
    belongsTo v a ↔ v ≠ .s ∧ ∃ e : BlandNonSinkEdge n hn, e.src = v ∧
      (a = xToYEdge e ∨ a = baseToXEdge e ∨ a = xToBaseEdge e) := Iff.rfl
@[simp] theorem belongsTo_xToYEdge (e : BlandNonSinkEdge n hn) :
    belongsTo e.src (xToYEdge (p := p) (hp := hp) e) := ⟨e.src_ne_s, e, rfl, Or.inl rfl⟩
@[simp] theorem belongsTo_baseToXEdge (e : BlandNonSinkEdge n hn) :
    belongsTo e.src (baseToXEdge (p := p) (hp := hp) e) :=
  ⟨e.src_ne_s, e, rfl, Or.inr (Or.inl rfl)⟩
@[simp] theorem belongsTo_xToBaseEdge (e : BlandNonSinkEdge n hn) :
    belongsTo e.src (xToBaseEdge (p := p) (hp := hp) e) :=
  ⟨e.src_ne_s, e, rfl, Or.inr (Or.inr rfl)⟩
theorem belongsTo_unique {v₁ v₂ : BlandVertex n} {a : (dantzigMDP n hn p hp).AgentEdge}
    (h₁ : belongsTo v₁ a) (h₂ : belongsTo v₂ a) : v₁ = v₂ := by
  obtain ⟨_, e₁, rfl, h1 | h1 | h1⟩ := h₁ <;> obtain ⟨_, e₂, rfl, h2 | h2 | h2⟩ := h₂ <;>
    have hval := congrArg (fun x : (dantzigMDP n hn p hp).AgentEdge ↦ x.1) (h1.symm.trans h2) <;>
    simp only [xToYEdge_val, baseToXEdge_val, xToBaseEdge_val, Prod.mk.injEq, Sum.inl.injEq,
      Sum.inr.injEq, DantzigAgentVertex.base.injEq, DantzigAgentVertex.x.injEq, reduceCtorEq,
      and_false, and_self] at hval
  · exact congrArg BlandNonSinkEdge.src hval
  · exact hval.1
  · exact hval.2
private noncomputable def activeGadgetEdge (σ : Policy (dantzigMDP n hn p hp))
    {v : BlandVertex n} (hv : v ≠ .s) : BlandNonSinkEdge n hn :=
  Classical.choose ((mem_agentEdges_base_iff hv (σ (.base v))).mp (σ.mem_agentEdges (.base v)))
private lemma activeGadgetEdge_spec (σ : Policy (dantzigMDP n hn p hp))
    {v : BlandVertex n} (hv : v ≠ .s) :
    (activeGadgetEdge σ hv).src = v ∧
      σ (.base v) = Sum.inl (.x (activeGadgetEdge σ hv)) :=
  Classical.choose_spec ((mem_agentEdges_base_iff hv (σ (.base v))).mp (σ.mem_agentEdges (.base v)))
private lemma weakUnichain_activeGadget_x_eq_y {σ : Policy (dantzigMDP n hn p hp)}
    (hσ : (dantzigMDP n hn p hp).IsWeakUnichain σ) {v : BlandVertex n} (hv : v ≠ .s) :
    σ (.x (activeGadgetEdge σ hv)) = Sum.inr (activeGadgetEdge σ hv) := by
  let e := activeGadgetEdge σ hv; obtain ⟨he_src, he_base⟩ := activeGadgetEdge_spec σ hv
  rcases (mem_agentEdges_x_iff e (σ (.x e))).mp (σ.mem_agentEdges (.x e)) with hx | hy
  · exfalso; rw [he_src] at hx
    refine not_weakUnichain_of_closed hσ (C := {Sum.inl (.base v), Sum.inl (.x e)})
      (fun a ha b hb ↦ ?_) (Or.inl rfl) ?_
    · rcases ha with rfl | rfl <;> rw [MDP.policyMatrix_inl]
      · rw [he_base]; split_ifs with h
        · exact absurd h fun h' ↦ hb (by simp [e, h'])
        · rfl
      · rw [hx]; split_ifs with h
        · exact absurd h fun h' ↦ hb (by subst h'; simp)
        · rfl
    · rintro (h | h)
      · exact hv (DantzigAgentVertex.base.inj (Sum.inl.inj h)).symm
      · cases Sum.inl.inj (Set.mem_singleton_iff.mp h)
  · exact hy
/-- Deterministic policy on `blandMDP n hn` induced by `σ : Policy (dantzigMDP n hn p hp)`. -/
noncomputable def inducedBlandPolicy (σ : Policy (dantzigMDP n hn p hp)) :
    Policy (blandMDP n hn) where
  toFun v := if hv : v = .s then Sum.inl .s else Sum.inl (activeGadgetEdge σ hv).dst
  mem_agentEdges v := by
    by_cases hv : v = .s
    · subst hv; simp
    · simp only [hv, ↓reduceDIte]
      have hmem := (activeGadgetEdge σ hv).mem_agentEdges_src_dst
      rwa [(activeGadgetEdge_spec σ hv).1] at hmem
@[simp] theorem inducedBlandPolicy_s (σ : Policy (dantzigMDP n hn p hp)) :
    inducedBlandPolicy σ .s = Sum.inl .s := by simp [inducedBlandPolicy]
theorem inducedBlandPolicy_eq_of_base (σ : Policy (dantzigMDP n hn p hp))
    {v : BlandVertex n} (hv : v ≠ .s) {e : BlandNonSinkEdge n hn}
    (he : σ (.base v) = Sum.inl (.x e)) : inducedBlandPolicy σ v = Sum.inl e.dst := by
  simp only [inducedBlandPolicy, hv, ↓reduceDIte]
  rw [DantzigAgentVertex.x.inj (Sum.inl.inj ((activeGadgetEdge_spec σ hv).2.symm.trans he))]
theorem inducedBlandPolicy_isWeakUnichain {σ : Policy (dantzigMDP n hn p hp)}
    (hσ : (dantzigMDP n hn p hp).IsWeakUnichain σ) :
    (blandMDP n hn).IsWeakUnichain (inducedBlandPolicy σ) := by
  refine isWeakUnichain_bland_of_dantzig_projection hσ fun w hw ↦ ?_
  obtain ⟨he_src, he_base⟩ := activeGadgetEdge_spec σ hw
  exact ⟨activeGadgetEdge σ hw, he_src,
    (policyNext_eq_of_eq_inl (inducedBlandPolicy_eq_of_base σ hw he_base)).symm,
    he_base, weakUnichain_activeGadget_x_eq_y hσ hw⟩
theorem policyValue_base_eq_inducedBlandPolicy {σ : Policy (dantzigMDP n hn p hp)}
    (hσ : (dantzigMDP n hn p hp).IsWeakUnichain σ) (u : BlandVertex n) :
    (dantzigMDP n hn p hp).policyValue σ (Sum.inl (.base u)) =
      (blandMDP n hn).policyValue (inducedBlandPolicy σ) (Sum.inl u) := by
  let G := dantzigMDP n hn p hp; let π := inducedBlandPolicy σ
  have hbell := G.satisfiesBellman_policyValue hσ
  let V : BlandVertex n ⊕ Empty → ℝ :=
    fun x ↦ match x with | Sum.inl w => G.policyValue σ (Sum.inl (.base w)) | Sum.inr e => e.elim
  have hbell_V : (blandMDP n hn).SatisfiesBellman π V := by
    rw [MDP.satisfiesBellman_iff]; refine ⟨fun w ↦ ?_, fun r ↦ r.elim, fun s' hs' ↦ ?_⟩
    · by_cases hws : w = .s
      · subst hws; simp [V, π, G.policyValue_sink σ (isSink_dantzigMDP n hn p hp)]
      · set e := activeGadgetEdge σ hws; obtain ⟨he_src, he_base⟩ := activeGadgetEdge_spec σ hws
        have hb1 := hbell.agent_eq (.base w); rw [he_base, reward_base_eq_zero, zero_add] at hb1
        have hb2 := hbell.agent_eq (.x e)
        rw [weakUnichain_activeGadget_x_eq_y hσ hws, reward_x_eq_zero, zero_add] at hb2
        have hb3 := hbell.rand_eq e; rw [sum_outNeighbors_prob_mul, he_src] at hb3
        have hb4 := hbell.agent_eq (.z e)
        rw [(mem_agentEdges_z_iff e (σ (.z e))).mp (σ.mem_agentEdges (.z e)),
          reward_zToBase, he_src] at hb4
        have hmul : p w * G.policyValue σ (Sum.inl (.base w)) = p w *
            ((blandMDP n hn).reward w (Sum.inl e.dst) +
              G.policyValue σ (Sum.inl (.base e.dst))) := by
          change G.policyValue σ (Sum.inl (.base w)) = G.policyValue σ (Sum.inl (.x e)) at hb1
          change G.policyValue σ (Sum.inl (.x e)) = G.policyValue σ (Sum.inr e) at hb2
          change G.policyValue σ (Sum.inr e) =
            p w * G.policyValue σ (Sum.inl (.z e)) +
              (1 - p w) * G.policyValue σ (Sum.inl (.base w)) at hb3
          rw [← hb2, ← hb1, hb4] at hb3; linear_combination hb3
        simpa [V, π, inducedBlandPolicy_eq_of_base σ hws he_base] using
          mul_left_cancel₀ (hp w hws).1.ne' hmul
    · cases hs'.eq (isSink_blandMDP n hn); exact G.policyValue_sink σ (isSink_dantzigMDP n hn p hp)
  exact congrFun ((blandMDP n hn).eq_policyValue_of_satisfiesBellman
    (inducedBlandPolicy_isWeakUnichain hσ) hbell_V) (Sum.inl u)
private lemma blandReward_quarter_int {u : BlandVertex n} {v : BlandVertex n ⊕ Empty}
    (he : (u, v) ∈ (blandMDP n hn).agentEdges) :
    ∃ k : ℤ, (blandMDP n hn).reward u v = (k : ℝ) / 4 := by
  cases u with
  | t => obtain ⟨i, rfl⟩ := (mem_agentEdges_t_iff v).mp he; exact ⟨0, by simp⟩
  | a i =>
    rcases (mem_agentEdges_a_iff i v).mp he with rfl | rfl | rfl
    · exact ⟨4 * (2 : ℤ) ^ (i.1 + 1), by simp⟩
    · exact ⟨0, by simp⟩
    · exact ⟨-4 * (2 : ℤ) ^ (i.1 + 1) + 5, by simp; ring⟩
  | b i =>
    rcases (mem_agentEdges_b_iff i v).mp he with rfl | rfl
    · exact ⟨3, by simp⟩
    · exact ⟨0, by simp⟩
  | d => rw [(mem_agentEdges_d_iff v).mp he]; exact ⟨0, by simp⟩
  | s => rw [(mem_agentEdges_s_iff v).mp he]; exact ⟨0, by simp⟩
private lemma abs_blandReward_le_two_pow {u : BlandVertex n} {v : BlandVertex n ⊕ Empty}
    (he : (u, v) ∈ (blandMDP n hn).agentEdges) : |(blandMDP n hn).reward u v| ≤ (2 : ℝ) ^ n := by
  have h1 : (1 : ℝ) ≤ 2 := by norm_num
  cases u with
  | t => obtain ⟨i, rfl⟩ := (mem_agentEdges_t_iff v).mp he; simp
  | a i =>
    have hpow := pow_le_pow_right₀ h1 (show i.1 + 1 ≤ n by have := i.isLt; omega)
    rcases (mem_agentEdges_a_iff i v).mp he with rfl | rfl | rfl
    · simp only [reward_enter]; rwa [abs_of_nonneg (by positivity)]
    · simp
    · have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (i.1 + 1) := by
        simpa using pow_le_pow_right₀ h1 (show 1 ≤ i.1 + 1 by omega)
      simp only [reward_board]; rw [abs_of_nonpos (by linarith)]; linarith
  | b i =>
    have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ n := by simpa using pow_le_pow_right₀ h1 hn
    rcases (mem_agentEdges_b_iff i v).mp he with rfl | rfl
    · simp only [reward_stay]; rw [abs_of_nonneg (by norm_num)]; linarith
    · simp
  | d => rw [(mem_agentEdges_d_iff v).mp he]; simp
  | s => rw [(mem_agentEdges_s_iff v).mp he]; simp
theorem exists_int_policyValue_base_eq_div_four {σ : Policy (dantzigMDP n hn p hp)}
    (hσ : (dantzigMDP n hn p hp).IsWeakUnichain σ) (u : BlandVertex n) :
    ∃ k : ℤ, (dantzigMDP n hn p hp).policyValue σ (Sum.inl (.base u)) = (k : ℝ) / 4 := by
  rw [policyValue_base_eq_inducedBlandPolicy hσ]
  let π := inducedBlandPolicy σ; have hwu := inducedBlandPolicy_isWeakUnichain hσ
  obtain ⟨t, ht⟩ := weakUnichain_bland_reaches_s hwu u
  induction t generalizing u with
  | zero =>
    simp only [Function.iterate_zero, id_eq] at ht; subst ht
    exact ⟨0, by simp [isSink_blandMDP n hn]⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply] at ht
    obtain ⟨k₁, hk₁⟩ := blandReward_quarter_int (π.mem_agentEdges u)
    obtain ⟨k₂, hk₂⟩ := ih (policyNext π u) ht
    have hb := ((blandMDP n hn).satisfiesBellman_policyValue hwu).agent_eq u
    rw [← sum_inl_policyNext π u] at hb; refine ⟨k₁ + k₂, ?_⟩
    rw [hb, sum_inl_policyNext, hk₁, ← sum_inl_policyNext π u, hk₂]; push_cast; ring
theorem policyValue_base_le_two_pow_sub {σ : Policy (dantzigMDP n hn p hp)}
    (hσ : (dantzigMDP n hn p hp).IsWeakUnichain σ) (u : BlandVertex n) :
    (dantzigMDP n hn p hp).policyValue σ (Sum.inl (.base u)) ≤ (2 : ℝ) ^ (n + 1) - 5 / 4 := by
  rw [policyValue_base_eq_inducedBlandPolicy hσ]
  have hle := (MDP.isOptimalPolicy_iff _ _).mp (optBlandPolicy_isOptimalPolicy n hn)
    (inducedBlandPolicy σ) u
  rw [(blandMDP n hn).expectedTotalReward_eq_policyValue (inducedBlandPolicy_isWeakUnichain hσ),
    (blandMDP n hn).expectedTotalReward_eq_policyValue (optBlandPolicy_isWeakUnichain n hn),
    EReal.coe_le_coe_iff, policyValue_optBlandPolicy] at hle
  refine hle.trans ?_; have h1 : (1 : ℝ) ≤ 2 := by norm_num
  cases u with
  | t => simp [optBlandVal_t]
  | a i =>
    have hp := pow_le_pow_right₀ h1 (show 1 ≤ i.1 + 1 by omega); simp; norm_num at hp; linarith
  | b i =>
    have hp := pow_le_pow_right₀ h1 (show 1 ≤ i.1 + 2 by omega); simp; norm_num at hp; linarith
  | d | s =>
    have hp := pow_le_pow_right₀ h1 (show 2 ≤ n + 1 by omega)
    simp only [optBlandVal_d, optBlandVal_s]; norm_num at hp ⊢; linarith
/-- **Lemma 23**: for `v ≠ .s`, `a` belonging to `v` and
improving for weak unichain `σ` with nonnegative values on `V_{\mathcal{B}_n}`,
`p_v / 4 ≤ z_σ(a) ≤ p_v * 2 ^ (n + 2)`. -/
theorem reducedCost_bounded_in_D {σ : Policy (dantzigMDP n hn p hp)}
    (hσ : (dantzigMDP n hn p hp).IsWeakUnichain σ)
    (hnonneg : ∀ u : BlandVertex n, 0 ≤ (dantzigMDP n hn p hp).policyValue σ (Sum.inl (.base u)))
    {v : BlandVertex n} {a : (dantzigMDP n hn p hp).AgentEdge} (hb : belongsTo v a)
    (himp : (dantzigMDP n hn p hp).IsImprovingSwitch σ a.1.1 a.1.2) :
    p v * (1 / 4) ≤ (dantzigMDP n hn p hp).reducedCost σ a.1.1 a.1.2 ∧
      (dantzigMDP n hn p hp).reducedCost σ a.1.1 a.1.2 ≤ p v * (2 : ℝ) ^ (n + 2) := by
  let G := dantzigMDP n hn p hp; obtain ⟨hv, e, rfl, ha⟩ := hb
  let δ : ℝ := (blandMDP n hn).reward e.src (Sum.inl e.dst) +
    G.policyValue σ (Sum.inl (.base e.dst)) - G.policyValue σ (Sum.inl (.base e.src))
  have hbell := G.satisfiesBellman_policyValue hσ
  have hz := hbell.agent_eq (.z e)
  rw [(mem_agentEdges_z_iff e (σ (.z e))).mp (σ.mem_agentEdges (.z e)), reward_zToBase] at hz
  have hy := hbell.rand_eq e; change G.policyValue σ (Sum.inr e) =
    ∑ w ∈ G.outNeighbors (Sum.inr e), G.prob e w * G.policyValue σ w at hy
  rw [sum_outNeighbors_prob_mul, hz] at hy
  have hy_eq : G.policyValue σ (Sum.inr e) - G.policyValue σ (Sum.inl (.base e.src)) =
      p e.src * δ := by rw [hy]; simp only [δ]; ring
  have hbx := hbell.agent_eq (.x e)
  have hx_cases := (mem_agentEdges_x_iff e (σ (.x e))).mp (σ.mem_agentEdges (.x e))
  have hp_pos : 0 < p e.src := (hp e.src e.src_ne_s).1
  have hrc_pos : 0 < G.reducedCost σ a.1.1 a.1.2 := himp.reducedCost_pos
  have hrc_pm : G.reducedCost σ a.1.1 a.1.2 = p e.src * δ ∨
      G.reducedCost σ a.1.1 a.1.2 = -(p e.src * δ) := by
    have h0 := G.reducedCost_self hσ (.x e); rcases ha with rfl | rfl | rfl
    · have hact : σ (.x e) ≠ Sum.inr e := fun h ↦ by
        rw [h] at h0; rw [xToYEdge_val] at hrc_pos; linarith
      rw [hx_cases.resolve_right hact, reward_x_eq_zero, zero_add] at hbx
      rw [xToYEdge_val, MDP.reducedCost_def, reward_x_eq_zero, zero_add, hbx]; exact Or.inl hy_eq
    · have hx_y : σ (.x e) = Sum.inr e := hx_cases.resolve_left fun h ↦ by
        rw [h, reward_x_eq_zero, zero_add] at hbx
        rw [baseToXEdge_val, MDP.reducedCost_def, reward_base_eq_zero, zero_add, hbx] at hrc_pos
        linarith
      rw [hx_y, reward_x_eq_zero, zero_add] at hbx
      rw [baseToXEdge_val, MDP.reducedCost_def, reward_base_eq_zero, zero_add, hbx]
      exact Or.inl hy_eq
    · have hact : σ (.x e) ≠ Sum.inl (.base e.src) := fun h ↦ by
        rw [h] at h0; rw [xToBaseEdge_val] at hrc_pos; linarith
      rw [hx_cases.resolve_left hact, reward_x_eq_zero, zero_add] at hbx
      rw [xToBaseEdge_val, MDP.reducedCost_def, reward_x_eq_zero, zero_add, hbx]
      exact Or.inr (by linarith)
  have hrc_abs : G.reducedCost σ a.1.1 a.1.2 = p e.src * |δ| := by
    rcases hrc_pm with h | h
    · rw [h, abs_of_pos ((mul_pos_iff_of_pos_left hp_pos).mp (h ▸ hrc_pos))]
    · have hδ : δ < 0 := by by_contra hge; push Not at hge; nlinarith [mul_nonneg hp_pos.le hge]
      rw [h, abs_of_neg hδ]; ring
  have hδ_pos : 0 < |δ| := (mul_pos_iff_of_pos_left hp_pos).mp (hrc_abs ▸ hrc_pos)
  have hlow : 1 / 4 ≤ |δ| := by
    obtain ⟨kr, hkr⟩ := blandReward_quarter_int e.mem_agentEdges_src_dst
    obtain ⟨kw, hkw⟩ := exists_int_policyValue_base_eq_div_four hσ e.dst
    obtain ⟨kv, hkv⟩ := exists_int_policyValue_base_eq_div_four hσ e.src
    have hd : δ = ((kr + kw - kv : ℤ) : ℝ) / 4 := by dsimp [δ]; rw [hkr, hkw, hkv]; push_cast; ring
    have hne : kr + kw - kv ≠ 0 := fun h0 ↦ by rw [h0] at hd; simp [hd] at hδ_pos
    have habs : (1 : ℝ) ≤ ((|kr + kw - kv| : ℤ) : ℝ) := by exact_mod_cast Int.one_le_abs hne
    rw [hd, abs_div, show |(4 : ℝ)| = 4 by norm_num, ← Int.cast_abs]; linarith
  have hup : |δ| ≤ (2 : ℝ) ^ (n + 2) := by
    have hdiff : |G.policyValue σ (Sum.inl (.base e.dst)) -
        G.policyValue σ (Sum.inl (.base e.src))| ≤ (2 : ℝ) ^ (n + 1) - 5 / 4 :=
      abs_sub_le_iff.mpr
        ⟨by linarith [hnonneg e.src, policyValue_base_le_two_pow_sub hσ e.dst],
         by linarith [hnonneg e.dst, policyValue_base_le_two_pow_sub hσ e.src]⟩
    have htri : |δ| ≤ |(blandMDP n hn).reward e.src (Sum.inl e.dst)| +
        |G.policyValue σ (Sum.inl (.base e.dst)) - G.policyValue σ (Sum.inl (.base e.src))| := by
      simpa [δ, add_sub_assoc] using abs_add_le ((blandMDP n hn).reward e.src (Sum.inl e.dst))
        (G.policyValue σ (Sum.inl (.base e.dst)) - G.policyValue σ (Sum.inl (.base e.src)))
    have hr := abs_blandReward_le_two_pow e.mem_agentEdges_src_dst
    have hp2 : (2 : ℝ) ^ (n + 2) = 2 * (2 : ℝ) ^ (n + 1) := by rw [pow_succ]; ring
    have hp1 : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by rw [pow_succ]; ring
    linarith
  rw [hrc_abs]
  exact ⟨mul_le_mul_of_nonneg_left hlow hp_pos.le, mul_le_mul_of_nonneg_left hup hp_pos.le⟩
theorem reducedCost_bounded_in_D_of_nonneg {σ : Policy (dantzigMDP n hn p hp)}
    (hσ : (dantzigMDP n hn p hp).IsWeakUnichain σ)
    (hnonneg : ∀ x : DantzigAgentVertex n hn ⊕ DantzigRandVertex n hn,
      0 ≤ (dantzigMDP n hn p hp).policyValue σ x)
    {v : BlandVertex n} {a : (dantzigMDP n hn p hp).AgentEdge} (hb : belongsTo v a)
    (himp : (dantzigMDP n hn p hp).IsImprovingSwitch σ a.1.1 a.1.2) :
    p v * (1 / 4) ≤ (dantzigMDP n hn p hp).reducedCost σ a.1.1 a.1.2 ∧
      (dantzigMDP n hn p hp).reducedCost σ a.1.1 a.1.2 ≤ p v * (2 : ℝ) ^ (n + 2) :=
  reducedCost_bounded_in_D hσ (fun u ↦ hnonneg (Sum.inl (.base u))) hb himp
end ReducedCostBounds
end Papers.arxiv_2309_14034

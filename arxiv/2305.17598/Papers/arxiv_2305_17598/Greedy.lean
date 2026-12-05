module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Crane, Brian Lavallee, Blair D.
   Sullivan, Nate Veldt, "Overlapping and Robust Edge-Colored Clustering in Hypergraphs",
   arXiv:2305.17598, https://arxiv.org/abs/2305.17598. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_17598.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Greedy `r`-Approximation Algorithms for Local, Global, and Robust ECC

Formalization of Section 4.1 and Figure 1 (`alg:greedy`) of *Overlapping and Robust Edge-Colored
Clustering in Hypergraphs* (`arXiv:2305.17598`).

## Main definitions

- `greedySelect`: generic iterative greedy selection of at most `m` maximum-weight elements from a
  finite set `S`.
- `EdgeColoredHypergraph.linearPenalty`, `EdgeColoredHypergraph.totalLinearPenalty`: the linear
  node-edge penalty `p(e, λ)` (Eq. (2)) and total linear objective (Eq. (4)).
- `EdgeColoredHypergraph.greedyLocal`, `EdgeColoredHypergraph.greedyGlobal`,
  `EdgeColoredHypergraph.greedyRobust`: the three greedy algorithms from Figure 1.

## Main results

- `EdgeColoredHypergraph.mistakeCount_le_totalLinearPenalty`,
  `EdgeColoredHypergraph.totalLinearPenalty_le_maxRank_mul_mistakeCount`: Eq. (3) comparison
  between standard mistakes and linear penalties.
- `EdgeColoredHypergraph.totalLinearPenalty_eq_sum_verts`: Eq. (4) vertex-wise rearrangement.
- `EdgeColoredHypergraph.greedyLocal_isLocalColoring`,
  `EdgeColoredHypergraph.greedyLocal_totalLinearPenalty_le`,
  `EdgeColoredHypergraph.greedyLocal_r_approx`: feasibility, linear optimality, and
  `r`-approximation for Local ECC (Theorem 4.1, Local ECC).
- `EdgeColoredHypergraph.greedyGlobal_isGlobalColoring`,
  `EdgeColoredHypergraph.greedyGlobal_totalLinearPenalty_le`,
  `EdgeColoredHypergraph.greedyGlobal_r_approx`: feasibility, linear optimality, and
  `r`-approximation for Global ECC (Theorem 4.1, Global ECC).
- `EdgeColoredHypergraph.greedyRobust_isRobustColoring`,
  `EdgeColoredHypergraph.greedyRobust_totalLinearPenalty_le`,
  `EdgeColoredHypergraph.greedyRobust_r_approx`: feasibility, linear optimality, and
  `r`-approximation for Robust ECC (Theorem 4.1, Robust ECC).
-/

public section

namespace Papers.arxiv_2305_17598

/-! ### Generic greedy maximum-weight selection -/

section GreedySelect

variable {α : Type*}

/-- Pick an element of a nonempty finite set `S` maximizing `w : α → ℕ`. -/
noncomputable def argmaxFinset (S : Finset α) (w : α → ℕ) (hS : S.Nonempty) : α :=
  (Finset.exists_max_image S w hS).choose

/-- The chosen `argmaxFinset` belongs to `S`. -/
theorem argmaxFinset_mem (S : Finset α) (w : α → ℕ) (hS : S.Nonempty) :
    argmaxFinset S w hS ∈ S :=
  (Finset.exists_max_image S w hS).choose_spec.1

/-- The chosen `argmaxFinset` maximizes `w` on `S`. -/
theorem le_argmaxFinset (S : Finset α) (w : α → ℕ) (hS : S.Nonempty) {x : α} (hx : x ∈ S) :
    w x ≤ w (argmaxFinset S w hS) :=
  (Finset.exists_max_image S w hS).choose_spec.2 x hx

/-- Iteratively select up to `m` elements of `S` by repeatedly inserting a remaining element that
maximizes `w`. -/
noncomputable def greedySelect (S : Finset α) (w : α → ℕ) : ℕ → Finset α
  | 0 => ∅
  | m + 1 => by
      classical
      let prev := greedySelect S w m
      exact if h : (S \ prev).Nonempty then insert (argmaxFinset (S \ prev) w h) prev else prev

/-- `greedySelect S w m` is always a subset of `S`. -/
theorem greedySelect_subset (S : Finset α) (w : α → ℕ) (m : ℕ) :
    greedySelect S w m ⊆ S := by
  classical
  induction m with
  | zero => exact Finset.empty_subset _
  | succ m ih =>
    unfold greedySelect
    dsimp only
    split_ifs with h
    · exact Finset.insert_subset (Finset.mem_sdiff.1 (argmaxFinset_mem _ w h)).1 ih
    · exact ih

/-- `greedySelect S w m` selects `min m S.card` elements. -/
theorem card_greedySelect (S : Finset α) (w : α → ℕ) (m : ℕ) :
    (greedySelect S w m).card = min m S.card := by
  classical
  induction m with
  | zero => simp [greedySelect]
  | succ m ih =>
    unfold greedySelect
    dsimp only
    split_ifs with h
    · have hnot : argmaxFinset (S \ greedySelect S w m) w h ∉ greedySelect S w m :=
        (Finset.mem_sdiff.1 (argmaxFinset_mem _ w h)).2
      have hlt : (greedySelect S w m).card < S.card := by
        obtain ⟨x, hx⟩ := h
        obtain ⟨hxS, hxnot⟩ := Finset.mem_sdiff.1 hx
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
          ⟨greedySelect_subset S w m, fun heq ↦ hxnot ?_⟩)
        rwa [heq]
      rw [Finset.card_insert_of_notMem hnot, ih]
      omega
    · have hsub : S ⊆ greedySelect S w m := by
        intro x hx
        by_contra hxnot
        exact h ⟨x, Finset.mem_sdiff.2 ⟨hx, hxnot⟩⟩
      have heq : greedySelect S w m = S :=
        Finset.Subset.antisymm (greedySelect_subset S w m) hsub
      rw [heq] at ih ⊢
      omega

/-- Every element chosen by `greedySelect S w m` has weight at least that of every unchosen
element of `S`. -/
theorem le_of_mem_greedySelect (S : Finset α) (w : α → ℕ) (m : ℕ)
    {x y : α} (hx : x ∈ greedySelect S w m) (hyS : y ∈ S) (hy : y ∉ greedySelect S w m) :
    w y ≤ w x := by
  classical
  induction m with
  | zero => exact (Finset.notMem_empty _ hx).elim
  | succ m ih =>
    unfold greedySelect at hx hy
    dsimp only at hx hy
    split_ifs at hx hy with h
    · have hynot : y ∉ greedySelect S w m := fun hmem ↦ hy (Finset.mem_insert_of_mem hmem)
      rcases Finset.mem_insert.1 hx with rfl | hxprev
      · exact le_argmaxFinset (S \ greedySelect S w m) w h (Finset.mem_sdiff.2 ⟨hyS, hynot⟩)
      · exact ih hxprev hynot
    · exact ih hx hy

/-- **Optimality of greedy selection**: `greedySelect S w m` maximizes `∑ x ∈ T, w x` over all
subsets `T ⊆ S` of cardinality at most `m`. -/
theorem sum_le_sum_greedySelect (S : Finset α) (w : α → ℕ) (m : ℕ)
    {T : Finset α} (hTS : T ⊆ S) (hcard : T.card ≤ m) :
    ∑ x ∈ T, w x ≤ ∑ x ∈ greedySelect S w m, w x := by
  classical
  set G := greedySelect S w m
  have hGS : G ⊆ S := greedySelect_subset S w m
  by_cases hne : (T \ G).Nonempty
  · have hcardG : G.card = m := by
      have hcard_eq : G.card = min m S.card := card_greedySelect S w m
      by_contra hlt
      have hmin : G.card = S.card := by omega
      have hEq : G = S := Finset.eq_of_subset_of_card_le hGS hmin.ge
      obtain ⟨y, hy⟩ := hne
      exact (Finset.mem_sdiff.1 hy).2 (hEq ▸ hTS (Finset.mem_sdiff.1 hy).1)
    have hle_diff : (T \ G).card ≤ (G \ T).card := by
      have h1 : (T \ G).card + (T ∩ G).card = T.card := Finset.card_sdiff_add_card_inter T G
      have h2 : (G \ T).card + (T ∩ G).card = G.card := by
        rw [Finset.inter_comm]
        exact Finset.card_sdiff_add_card_inter G T
      omega
    obtain ⟨y₀, hy₀, hmax⟩ := Finset.exists_max_image (T \ G) w hne
    have hsum_TG : ∑ y ∈ T \ G, w y ≤ (T \ G).card * w y₀ := by
      calc ∑ y ∈ T \ G, w y ≤ ∑ _y ∈ T \ G, w y₀ := Finset.sum_le_sum fun y hy ↦ hmax y hy
        _ = (T \ G).card * w y₀ := by rw [Finset.sum_const, smul_eq_mul]
    have hsum_GT : (G \ T).card * w y₀ ≤ ∑ x ∈ G \ T, w x := by
      calc (G \ T).card * w y₀ = ∑ _x ∈ G \ T, w y₀ := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ x ∈ G \ T, w x := Finset.sum_le_sum fun x hx ↦
            le_of_mem_greedySelect S w m (Finset.mem_sdiff.1 hx).1
              (hTS (Finset.mem_sdiff.1 hy₀).1) (Finset.mem_sdiff.1 hy₀).2
    have hT_split : ∑ x ∈ T, w x = ∑ x ∈ T \ G, w x + ∑ x ∈ T ∩ G, w x := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter T G), Finset.sdiff_union_inter]
    have hG_split : ∑ x ∈ G, w x = ∑ x ∈ G \ T, w x + ∑ x ∈ T ∩ G, w x := by
      rw [Finset.inter_comm T G, ← Finset.sum_union (Finset.disjoint_sdiff_inter G T),
        Finset.sdiff_union_inter]
    have hmul : (T \ G).card * w y₀ ≤ (G \ T).card * w y₀ := Nat.mul_le_mul_right _ hle_diff
    omega
  · have hTG : T ⊆ G := by
      intro x hx
      by_contra hxnot
      exact hne ⟨x, Finset.mem_sdiff.2 ⟨hx, hxnot⟩⟩
    exact Finset.sum_le_sum_of_subset hTG

end GreedySelect

/-! ### Linear edge penalty and rearrangement (Eqs. (2)–(4)) -/

namespace EdgeColoredHypergraph

section LinearPenalty

variable {V E C : Type*}

/-- The linear penalty `p(e, λ) = ∑_{v ∈ e} 1(ℓ(e) ∉ λ(v))` at hyperedge `e` (Eq. (2)). -/
noncomputable def linearPenalty (H : EdgeColoredHypergraph V E C) (lam : V → Finset C)
    (e : E) : ℕ :=
  (@Finset.filter V (fun v ↦ H.color e ∉ lam v) (Classical.decPred _) (H.inc e)).card

/-- The total linear penalty `∑_{e ∈ E} p(e, λ)` (Eq. (4)). -/
noncomputable def totalLinearPenalty (H : EdgeColoredHypergraph V E C) (lam : V → Finset C) : ℕ :=
  ∑ e ∈ H.edges, H.linearPenalty lam e

/-- The total color-count gain `∑_{v ∈ V} ∑_{c ∈ λ(v)} η_v(c)`. -/
noncomputable def totalColorGain (H : EdgeColoredHypergraph V E C) (lam : V → Finset C) : ℕ :=
  ∑ v ∈ H.verts, ∑ c ∈ lam v, H.colorCount v c

/-- Eq. (3), lower bound: `1(e ∈ M_λ) ≤ p(e, λ)`. -/
theorem indicator_le_linearPenalty (H : EdgeColoredHypergraph V E C) (lam : V → Finset C)
    (e : E) :
    (@ite ℕ (H.IsMistake lam e) (Classical.dec _) 1 0) ≤ H.linearPenalty lam e := by
  classical
  split_ifs with h
  · obtain ⟨v, hv, hnot⟩ := (H.isMistake_iff lam e).1 h
    unfold linearPenalty
    exact Finset.card_pos.2 ⟨v, (@Finset.mem_filter V _ (Classical.decPred _) _ _).2 ⟨hv, hnot⟩⟩
  · exact Nat.zero_le _

/-- Eq. (3), upper bound by `|e|`: `p(e, λ) ≤ |e| · 1(e ∈ M_λ)`. -/
theorem linearPenalty_le_card_inc_mul (H : EdgeColoredHypergraph V E C) (lam : V → Finset C)
    (e : E) :
    H.linearPenalty lam e ≤
      (H.inc e).card * (@ite ℕ (H.IsMistake lam e) (Classical.dec _) 1 0) := by
  classical
  split_ifs with h
  · rw [mul_one]
    unfold linearPenalty
    exact @Finset.card_filter_le V (H.inc e) (fun v ↦ H.color e ∉ lam v) (Classical.decPred _)
  · rw [mul_zero]
    unfold linearPenalty
    refine Nat.le_zero.2 (Finset.card_eq_zero.2 (Finset.eq_empty_iff_forall_notMem.2 fun v hv ↦ ?_))
    have hv' := (@Finset.mem_filter V _ (Classical.decPred _) _ _).1 hv
    exact h ((H.isMistake_iff lam e).2 ⟨v, hv'.1, hv'.2⟩)

/-- Eq. (3), upper bound by rank `r`: `p(e, λ) ≤ r · 1(e ∈ M_λ)` for `e ∈ E(H)`. -/
theorem linearPenalty_le_maxRank_mul (H : EdgeColoredHypergraph V E C) (lam : V → Finset C)
    {e : E} (he : e ∈ H.edges) :
    H.linearPenalty lam e ≤
      H.maxRank * (@ite ℕ (H.IsMistake lam e) (Classical.dec _) 1 0) :=
  (H.linearPenalty_le_card_inc_mul lam e).trans
    (Nat.mul_le_mul_right _ (H.card_inc_le_maxRank he))

/-- Summed Eq. (3), lower bound: `|M_λ| ≤ ∑_{e ∈ E} p(e, λ)`. -/
theorem mistakeCount_le_totalLinearPenalty (H : EdgeColoredHypergraph V E C)
    (lam : V → Finset C) :
    H.mistakeCount lam ≤ H.totalLinearPenalty lam := by
  rw [mistakeCount_eq_sum, totalLinearPenalty]
  exact Finset.sum_le_sum fun e _ ↦ H.indicator_le_linearPenalty lam e

/-- Summed Eq. (3), upper bound: `∑_{e ∈ E} p(e, λ) ≤ r · |M_λ|`. -/
theorem totalLinearPenalty_le_maxRank_mul_mistakeCount (H : EdgeColoredHypergraph V E C)
    (lam : V → Finset C) :
    H.totalLinearPenalty lam ≤ H.maxRank * H.mistakeCount lam := by
  rw [mistakeCount_eq_sum, totalLinearPenalty, Finset.mul_sum]
  exact Finset.sum_le_sum fun e he ↦ H.linearPenalty_le_maxRank_mul lam he

/-- Eq. (4): the total linear penalty rearranges as a sum of node-edge errors over vertices. -/
theorem totalLinearPenalty_eq_sum_verts (H : EdgeColoredHypergraph V E C) (lam : V → Finset C) :
    H.totalLinearPenalty lam =
      ∑ v ∈ H.verts,
        (@Finset.filter E (fun e ↦ H.color e ∉ lam v)
          (Classical.decPred _) (H.incEdges v)).card := by
  classical
  have hL : H.totalLinearPenalty lam =
      ∑ e ∈ H.edges, ∑ v ∈ H.verts,
        if v ∈ H.inc e ∧ H.color e ∉ lam v then 1 else 0 := by
    unfold totalLinearPenalty linearPenalty
    refine Finset.sum_congr rfl fun e he ↦ ?_
    rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
    symm
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext v
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨_, hv, hnot⟩ ↦ ⟨hv, hnot⟩,
      fun ⟨hv, hnot⟩ ↦ ⟨H.inc_subset_verts he hv, hv, hnot⟩⟩
  have hR : (∑ v ∈ H.verts,
      (@Finset.filter E (fun e ↦ H.color e ∉ lam v) (Classical.decPred _) (H.incEdges v)).card) =
      ∑ v ∈ H.verts, ∑ e ∈ H.edges,
        if v ∈ H.inc e ∧ H.color e ∉ lam v then 1 else 0 := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
    symm
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext e
    simp only [Finset.mem_filter, mem_incEdges_iff, and_assoc]
  rw [hL, Finset.sum_comm, ← hR]

/-- For every valid color assignment `λ`, the total linear penalty plus the total color-count gain
equals the sum of vertex degrees `∑_{v ∈ V} d_v`. -/
theorem totalLinearPenalty_add_totalColorGain (H : EdgeColoredHypergraph V E C)
    (lam : V → Finset C) :
    H.totalLinearPenalty lam + H.totalColorGain lam = ∑ v ∈ H.verts, H.degree v := by
  classical
  rw [totalLinearPenalty_eq_sum_verts, totalColorGain, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [H.sum_colorCount_eq_card_filter v (lam v), H.degree_eq_card_incEdges]
  have hdisj : Disjoint
      (@Finset.filter E (fun e ↦ H.color e ∉ lam v) (Classical.decPred _) (H.incEdges v))
      (@Finset.filter E (fun e ↦ H.color e ∈ lam v) (Classical.decPred _) (H.incEdges v)) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    exact ((@Finset.mem_filter E _ (Classical.decPred _) _ _).1 h1).2
      ((@Finset.mem_filter E _ (Classical.decPred _) _ _).1 h2).2
  have hunion :
      (@Finset.filter E (fun e ↦ H.color e ∉ lam v) (Classical.decPred _) (H.incEdges v)) ∪
        (@Finset.filter E (fun e ↦ H.color e ∈ lam v) (Classical.decPred _) (H.incEdges v)) =
      H.incEdges v := by
    ext e
    simp only [Finset.mem_union]
    rw [@Finset.mem_filter E _ (Classical.decPred _), @Finset.mem_filter E _ (Classical.decPred _)]
    tauto
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

/-- Comparing `totalLinearPenalty` reduces to comparing `totalColorGain` in the reverse
direction. -/
theorem totalLinearPenalty_le_of_totalColorGain_le (H : EdgeColoredHypergraph V E C)
    {lam₁ lam₂ : V → Finset C} (hgain : H.totalColorGain lam₂ ≤ H.totalColorGain lam₁) :
    H.totalLinearPenalty lam₁ ≤ H.totalLinearPenalty lam₂ := by
  have heq₁ := H.totalLinearPenalty_add_totalColorGain lam₁
  have heq₂ := H.totalLinearPenalty_add_totalColorGain lam₂
  omega

/-! ### Greedy algorithms (Figure 1, `alg:greedy`) and Theorem 4.1 -/

/-- **Greedy-Local ECC** (Figure 1): assign each vertex `v` its top `min(b, k)` favorite colors
according to `η_v(c)`. -/
noncomputable def greedyLocal (H : EdgeColoredHypergraph V E C) (b : ℕ) (v : V) : Finset C :=
  greedySelect H.colors (H.colorCount v) b

/-- `greedyLocal` produces a feasible Local ECC coloring. -/
theorem greedyLocal_isLocalColoring (H : EdgeColoredHypergraph V E C) (b : ℕ) :
    H.IsLocalColoring b (H.greedyLocal b) :=
  (H.isLocalColoring_iff b _).2
    ⟨(H.isColorAssignment_iff _).2 fun v _ ↦ greedySelect_subset H.colors (H.colorCount v) b,
      fun v _ ↦ (card_greedySelect H.colors (H.colorCount v) b).le.trans (Nat.min_le_left _ _)⟩

/-- `greedyLocal` minimizes the total linear penalty over all feasible Local ECC colorings. -/
theorem greedyLocal_totalLinearPenalty_le (H : EdgeColoredHypergraph V E C) (b : ℕ)
    {lam : V → Finset C} (hlam : H.IsLocalColoring b lam) :
    H.totalLinearPenalty (H.greedyLocal b) ≤ H.totalLinearPenalty lam := by
  obtain ⟨hca, hcard⟩ := (H.isLocalColoring_iff b lam).1 hlam
  refine H.totalLinearPenalty_le_of_totalColorGain_le ?_
  unfold totalColorGain greedyLocal
  exact Finset.sum_le_sum fun v hv ↦
    sum_le_sum_greedySelect H.colors (H.colorCount v) b
      ((H.isColorAssignment_iff lam).1 hca v hv) (hcard v hv)

/-- **Theorem 4.1 (Local ECC)**: `greedyLocal` is an `r`-approximation for Local ECC. -/
theorem greedyLocal_r_approx (H : EdgeColoredHypergraph V E C) (b : ℕ) :
    H.mistakeCount (H.greedyLocal b) ≤ H.maxRank * H.optLocalMistakes b := by
  obtain ⟨lam, hlam, hopt⟩ := H.exists_isLocalColoring_opt b
  calc H.mistakeCount (H.greedyLocal b)
      ≤ H.totalLinearPenalty (H.greedyLocal b) := H.mistakeCount_le_totalLinearPenalty _
    _ ≤ H.totalLinearPenalty lam := H.greedyLocal_totalLinearPenalty_le b hlam
    _ ≤ H.maxRank * H.mistakeCount lam := H.totalLinearPenalty_le_maxRank_mul_mistakeCount lam
    _ = H.maxRank * H.optLocalMistakes b := by rw [hopt]

/-- A vertex's most frequent color `σ_v[1]`, maximizing `η_v(c)` over `H.colors`. -/
noncomputable def favoriteColor (H : EdgeColoredHypergraph V E C) (hc : H.colors.Nonempty)
    (v : V) : C :=
  argmaxFinset H.colors (H.colorCount v) hc

/-- `favoriteColor` belongs to `H.colors`. -/
theorem favoriteColor_mem (H : EdgeColoredHypergraph V E C) (hc : H.colors.Nonempty) (v : V) :
    H.favoriteColor hc v ∈ H.colors :=
  argmaxFinset_mem H.colors (H.colorCount v) hc

/-- `colorCount v (favoriteColor hc v)` equals `maxColorCount v`. -/
theorem colorCount_favoriteColor_eq_max (H : EdgeColoredHypergraph V E C)
    (hc : H.colors.Nonempty) (v : V) :
    H.colorCount v (H.favoriteColor hc v) = H.maxColorCount v := by
  apply le_antisymm
  · exact H.colorCount_le_maxColorCount v (H.favoriteColor_mem hc v)
  · exact (H.maxColorCount_le_iff v).2 fun c hcmem ↦
      le_argmaxFinset H.colors (H.colorCount v) hc hcmem

/-- Candidate extra `(vertex, color)` assignments for Greedy-Global ECC: all pairs `(v, c)` with
`v ∈ V` and `c ∈ H.colors \ {σ_v[1]}`. -/
noncomputable def globalExtraPool (H : EdgeColoredHypergraph V E C) (hc : H.colors.Nonempty) :
    Finset (V × C) := by
  classical
  exact H.verts.biUnion fun v ↦ (H.colors.erase (H.favoriteColor hc v)).image (v, ·)

/-- Selected extra `(vertex, color)` assignments in Greedy-Global ECC. -/
noncomputable def greedyGlobalExtras (H : EdgeColoredHypergraph V E C) (b : ℕ)
    (hc : H.colors.Nonempty) : Finset (V × C) :=
  greedySelect (H.globalExtraPool hc) (fun p ↦ H.colorCount p.1 p.2) b

/-- **Greedy-Global ECC** (Figure 1): give each vertex `v` its favorite color `σ_v[1]`, then
greedily add up to `b` additional `(v, c)` assignments maximizing `η_v(c)`. -/
noncomputable def greedyGlobal (H : EdgeColoredHypergraph V E C) (b : ℕ)
    (hc : H.colors.Nonempty) (v : V) : Finset C := by
  classical
  exact insert (H.favoriteColor hc v)
    (((H.greedyGlobalExtras b hc).filter fun p ↦ p.1 = v).image Prod.snd)

private theorem notMem_greedyGlobalExtras_favorite (H : EdgeColoredHypergraph V E C) (b : ℕ)
    (hc : H.colors.Nonempty) (v : V) :
    (v, H.favoriteColor hc v) ∉ H.greedyGlobalExtras b hc := by
  classical
  intro hmem
  have hpool := greedySelect_subset (H.globalExtraPool hc) (fun p ↦ H.colorCount p.1 p.2) b hmem
  unfold globalExtraPool at hpool
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_erase, Prod.mk.injEq] at hpool
  obtain ⟨u, -, c, ⟨hne, -⟩, rfl, heq⟩ := hpool
  exact hne heq

/-- `greedyGlobal` produces a feasible Global ECC coloring. -/
theorem greedyGlobal_isGlobalColoring (H : EdgeColoredHypergraph V E C) (b : ℕ)
    (hc : H.colors.Nonempty) :
    H.IsGlobalColoring b (H.greedyGlobal b hc) := by
  classical
  set G := H.greedyGlobalExtras b hc
  have hGsub : G ⊆ H.globalExtraPool hc :=
    greedySelect_subset (H.globalExtraPool hc) (fun p ↦ H.colorCount p.1 p.2) b
  rw [H.isGlobalColoring_iff]
  refine ⟨(H.isColorAssignment_iff _).2 ?_, ?_, ?_⟩
  · intro v _ c hcmem
    unfold greedyGlobal at hcmem
    rcases Finset.mem_insert.1 hcmem with rfl | hmem
    · exact H.favoriteColor_mem hc v
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hmem
      have hpool := hGsub (Finset.mem_filter.1 hp).1
      unfold globalExtraPool at hpool
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_erase] at hpool
      obtain ⟨_, -, c', ⟨_, hc'⟩, heq⟩ := hpool
      rw [← heq]
      exact hc'
  · intro v _
    unfold greedyGlobal
    exact Finset.card_pos.2 ⟨H.favoriteColor hc v, Finset.mem_insert_self _ _⟩
  · have hcard_v : ∀ v ∈ H.verts,
        ((H.greedyGlobal b hc v).card - 1) = (G.filter fun p ↦ p.1 = v).card := by
      intro v _
      unfold greedyGlobal
      have hnot : H.favoriteColor hc v ∉ (G.filter fun p ↦ p.1 = v).image Prod.snd := by
        intro hmem
        obtain ⟨⟨u, c⟩, hp, hceq⟩ := Finset.mem_image.1 hmem
        obtain ⟨hpG, rfl⟩ := Finset.mem_filter.1 hp
        dsimp only at hceq
        rw [hceq] at hpG
        exact H.notMem_greedyGlobalExtras_favorite b hc u hpG
      rw [Finset.card_insert_of_notMem hnot, Nat.add_sub_cancel]
      refine Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ heq ↦ ?_
      have h1 := (Finset.mem_filter.1 hp₁).2
      have h2 := (Finset.mem_filter.1 hp₂).2
      exact Prod.ext (h1.trans h2.symm) heq
    rw [Finset.sum_congr rfl hcard_v]
    have hsumG : ∑ v ∈ H.verts, (G.filter fun p ↦ p.1 = v).card = G.card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext p
        simp only [Finset.mem_biUnion, Finset.mem_filter]
        refine ⟨fun ⟨_, _, hp, _⟩ ↦ hp, fun hp ↦ ?_⟩
        have hpool := hGsub hp
        unfold globalExtraPool at hpool
        simp only [Finset.mem_biUnion, Finset.mem_image] at hpool
        obtain ⟨u, hu, _, -, rfl⟩ := hpool
        exact ⟨u, hu, hp, rfl⟩
      · intro v₁ _ v₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp₁ hp₂
        exact hne ((Finset.mem_filter.1 hp₁).2.symm.trans (Finset.mem_filter.1 hp₂).2)
    rw [hsumG]
    exact (card_greedySelect (H.globalExtraPool hc) (fun p ↦ H.colorCount p.1 p.2) b).le.trans
      (Nat.min_le_left _ _)

/-- `greedyGlobal` minimizes the total linear penalty over all feasible Global ECC colorings. -/
theorem greedyGlobal_totalLinearPenalty_le (H : EdgeColoredHypergraph V E C) (b : ℕ)
    (hc : H.colors.Nonempty) {lam : V → Finset C} (hlam : H.IsGlobalColoring b lam) :
    H.totalLinearPenalty (H.greedyGlobal b hc) ≤ H.totalLinearPenalty lam := by
  classical
  obtain ⟨hca, hge1, hbud⟩ := (H.isGlobalColoring_iff b lam).1 hlam
  have hca' := (H.isColorAssignment_iff lam).1 hca
  set G := H.greedyGlobalExtras b hc
  have hGsub : G ⊆ H.globalExtraPool hc :=
    greedySelect_subset (H.globalExtraPool hc) (fun p ↦ H.colorCount p.1 p.2) b
  refine H.totalLinearPenalty_le_of_totalColorGain_le ?_
  -- Step 1: Decompose `totalColorGain` of `greedyGlobal` into favorite colors plus `G`.
  have hG_gain : H.totalColorGain (H.greedyGlobal b hc) =
      (∑ v ∈ H.verts, H.colorCount v (H.favoriteColor hc v)) +
        ∑ p ∈ G, H.colorCount p.1 p.2 := by
    unfold totalColorGain
    have hv_eq : ∀ v ∈ H.verts,
        ∑ c ∈ H.greedyGlobal b hc v, H.colorCount v c =
          H.colorCount v (H.favoriteColor hc v) +
            ∑ p ∈ G.filter (fun p ↦ p.1 = v), H.colorCount p.1 p.2 := by
      intro v _
      unfold greedyGlobal
      have hnot : H.favoriteColor hc v ∉ (G.filter fun p ↦ p.1 = v).image Prod.snd := by
        intro hmem
        obtain ⟨⟨u, c⟩, hp, hceq⟩ := Finset.mem_image.1 hmem
        obtain ⟨hpG, rfl⟩ := Finset.mem_filter.1 hp
        dsimp only at hceq
        rw [hceq] at hpG
        exact H.notMem_greedyGlobalExtras_favorite b hc u hpG
      rw [Finset.sum_insert hnot]
      congr 1
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun p hp ↦ ?_
        rw [(Finset.mem_filter.1 hp).2]
      · intro p₁ hp₁ p₂ hp₂ heq
        exact Prod.ext ((Finset.mem_filter.1 hp₁).2.trans (Finset.mem_filter.1 hp₂).2.symm) heq
    rw [Finset.sum_congr rfl hv_eq, Finset.sum_add_distrib]
    congr 1
    rw [← Finset.sum_biUnion]
    · congr 1
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      refine ⟨fun ⟨_, _, hp, _⟩ ↦ hp, fun hp ↦ ?_⟩
      have hpool := hGsub hp
      unfold globalExtraPool at hpool
      simp only [Finset.mem_biUnion, Finset.mem_image] at hpool
      obtain ⟨u, hu, _, -, rfl⟩ := hpool
      exact ⟨u, hu, hp, rfl⟩
    · intro v₁ _ v₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      exact hne ((Finset.mem_filter.1 hp₁).2.symm.trans (Finset.mem_filter.1 hp₂).2)
  -- Step 2: For any feasible `lam`, remove one color per vertex to obtain `T ⊆ globalExtraPool`.
  let base : ∀ v ∈ H.verts, C := fun v hv ↦
    if H.favoriteColor hc v ∈ lam v then H.favoriteColor hc v
    else (Finset.one_le_card.1 (hge1 v hv)).choose
  have hbase_mem : ∀ v (hv : v ∈ H.verts), base v hv ∈ lam v := by
    intro v hv
    dsimp only [base]
    split_ifs with hmem
    · exact hmem
    · exact (Finset.one_le_card.1 (hge1 v hv)).choose_spec
  let T : Finset (V × C) :=
    H.verts.attach.biUnion fun v ↦ ((lam v.1).erase (base v.1 v.2)).image (v.1, ·)
  have hT_sub : T ⊆ H.globalExtraPool hc := by
    intro p hp
    simp only [T, Finset.mem_biUnion, Finset.mem_attach, true_and, Finset.mem_image,
      Finset.mem_erase] at hp
    obtain ⟨⟨v, hv⟩, c, ⟨hcne, hclam⟩, rfl⟩ := hp
    unfold globalExtraPool
    refine Finset.mem_biUnion.2 ⟨v, hv, Finset.mem_image.2 ⟨c, Finset.mem_erase.2 ⟨?_,
      hca' v hv hclam⟩, rfl⟩⟩
    intro hceq
    apply hcne
    simp only [base, hceq ▸ hclam, ↓reduceIte]
    exact hceq
  have hdisjT : (H.verts.attach : Set {v // v ∈ H.verts}).PairwiseDisjoint
      (fun v ↦ ((lam v.1).erase (base v.1 v.2)).image (v.1, ·)) := by
    intro v₁ _ v₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    obtain ⟨_, -, rfl⟩ := Finset.mem_image.1 hp₁
    obtain ⟨_, -, heq⟩ := Finset.mem_image.1 hp₂
    exact hne (Subtype.ext (congrArg Prod.fst heq).symm)
  have hT_card : T.card ≤ b := by
    rw [show T.card = ∑ v ∈ H.verts.attach, (((lam v.1).erase (base v.1 v.2)).image (v.1, ·)).card
      from Finset.card_biUnion hdisjT]
    have hterm : ∀ v ∈ H.verts.attach,
        (((lam v.1).erase (base v.1 v.2)).image (v.1, ·)).card = (lam v.1).card - 1 := by
      intro v _
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.snd h),
        Finset.card_erase_of_mem (hbase_mem v.1 v.2)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_attach H.verts (fun v ↦ (lam v).card - 1)]
    exact hbud
  have hlam_le : H.totalColorGain lam ≤
      (∑ v ∈ H.verts, H.colorCount v (H.favoriteColor hc v)) +
        ∑ p ∈ T, H.colorCount p.1 p.2 := by
    have hT_sum : ∑ p ∈ T, H.colorCount p.1 p.2 =
        ∑ v ∈ H.verts.attach, ∑ c ∈ (lam v.1).erase (base v.1 v.2), H.colorCount v.1 c := by
      rw [show (∑ p ∈ T, H.colorCount p.1 p.2) =
          ∑ v ∈ H.verts.attach,
            ∑ p ∈ ((lam v.1).erase (base v.1 v.2)).image (v.1, ·), H.colorCount p.1 p.2
        from Finset.sum_biUnion hdisjT]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Finset.sum_image (fun _ _ _ _ h ↦ congrArg Prod.snd h)]
    rw [hT_sum, ← Finset.sum_attach H.verts (fun v ↦ H.colorCount v (H.favoriteColor hc v)),
      ← Finset.sum_add_distrib, totalColorGain,
      ← Finset.sum_attach H.verts (fun v ↦ ∑ c ∈ lam v, H.colorCount v c)]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    rw [← Finset.add_sum_erase (lam v.1) (H.colorCount v.1) (hbase_mem v.1 v.2)]
    exact Nat.add_le_add_right
      (le_argmaxFinset H.colors (H.colorCount v.1) hc (hca' v.1 v.2 (hbase_mem v.1 v.2))) _
  rw [hG_gain]
  exact hlam_le.trans (Nat.add_le_add_left
    (sum_le_sum_greedySelect (H.globalExtraPool hc) (fun p ↦ H.colorCount p.1 p.2) b hT_sub hT_card)
    _)

/-- **Theorem 4.1 (Global ECC)**: `greedyGlobal` is an `r`-approximation for Global ECC. -/
theorem greedyGlobal_r_approx (H : EdgeColoredHypergraph V E C) (b : ℕ)
    (hc : H.colors.Nonempty) :
    H.mistakeCount (H.greedyGlobal b hc) ≤ H.maxRank * H.optGlobalMistakes b := by
  obtain ⟨lam, hlam, hopt⟩ := H.exists_isGlobalColoring_opt b hc
  calc H.mistakeCount (H.greedyGlobal b hc)
      ≤ H.totalLinearPenalty (H.greedyGlobal b hc) := H.mistakeCount_le_totalLinearPenalty _
    _ ≤ H.totalLinearPenalty lam := H.greedyGlobal_totalLinearPenalty_le b hc hlam
    _ ≤ H.maxRank * H.mistakeCount lam := H.totalLinearPenalty_le_maxRank_mul_mistakeCount lam
    _ = H.maxRank * H.optGlobalMistakes b := by rw [hopt]

/-- Selected deleted vertices in Greedy-Robust ECC: up to `b` vertices maximizing non-dominant
degree `d_v - η_v(σ_v[1])`. -/
noncomputable def greedyRobustDeleted (H : EdgeColoredHypergraph V E C) (b : ℕ) : Finset V :=
  greedySelect H.verts H.nonDominantDegree b

/-- **Greedy-Robust ECC** (Figure 1): delete up to `b` vertices maximizing `d_v - η_v(σ_v[1])`
(giving them all colors `H.colors`), and assign every remaining vertex its favorite color
`σ_v[1]`. -/
noncomputable def greedyRobust (H : EdgeColoredHypergraph V E C) (b : ℕ)
    (hc : H.colors.Nonempty) (v : V) : Finset C := by
  classical
  exact if v ∈ H.greedyRobustDeleted b then H.colors else {H.favoriteColor hc v}

/-- `greedyRobust` produces a feasible Robust ECC coloring. -/
theorem greedyRobust_isRobustColoring (H : EdgeColoredHypergraph V E C) (b : ℕ)
    (hc : H.colors.Nonempty) :
    H.IsRobustColoring b (H.greedyRobust b hc) := by
  classical
  rw [H.isRobustColoring_iff]
  refine ⟨(H.isColorAssignment_iff _).2 fun v _ ↦ ?_, H.greedyRobustDeleted b,
    greedySelect_subset H.verts H.nonDominantDegree b,
    (card_greedySelect H.verts H.nonDominantDegree b).le.trans (Nat.min_le_left _ _),
    fun v hv ↦ by simp [greedyRobust, hv], fun v _ hv ↦ by simp [greedyRobust, hv]⟩
  unfold greedyRobust
  split_ifs
  · exact Finset.Subset.rfl
  · exact Finset.singleton_subset_iff.2 (H.favoriteColor_mem hc v)

/-- `greedyRobust` minimizes the total linear penalty over all feasible Robust ECC colorings. -/
theorem greedyRobust_totalLinearPenalty_le (H : EdgeColoredHypergraph V E C) (b : ℕ)
    (hc : H.colors.Nonempty) {lam : V → Finset C} (hlam : H.IsRobustColoring b lam) :
    H.totalLinearPenalty (H.greedyRobust b hc) ≤ H.totalLinearPenalty lam := by
  classical
  obtain ⟨hca, D, hDV, hDb, hDall, hDrem⟩ := (H.isRobustColoring_iff b lam).1 hlam
  have hca' := (H.isColorAssignment_iff lam).1 hca
  refine H.totalLinearPenalty_le_of_totalColorGain_le ?_
  set Dg := H.greedyRobustDeleted b
  have hDgV : Dg ⊆ H.verts := greedySelect_subset H.verts H.nonDominantDegree b
  have hdeg_split : ∀ v, H.maxColorCount v + H.nonDominantDegree v = H.degree v := fun v ↦ by
    rw [H.nonDominantDegree_eq]
    exact Nat.add_sub_of_le (H.maxColorCount_le_degree v)
  have hgain_Dg : H.totalColorGain (H.greedyRobust b hc) =
      (∑ v ∈ H.verts, H.maxColorCount v) + ∑ v ∈ Dg, H.nonDominantDegree v := by
    unfold totalColorGain
    rw [← Finset.sum_sdiff hDgV, ← Finset.sum_sdiff hDgV (f := H.maxColorCount)]
    have h1 : ∑ v ∈ Dg, ∑ c ∈ H.greedyRobust b hc v, H.colorCount v c =
        (∑ v ∈ Dg, H.maxColorCount v) + ∑ v ∈ Dg, H.nonDominantDegree v := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hv' : v ∈ H.greedyRobustDeleted b := hv
      simp only [greedyRobust, hv', ↓reduceIte]
      rw [H.sum_colorCount_eq_degree v, hdeg_split v]
    have h2 : ∑ v ∈ H.verts \ Dg, ∑ c ∈ H.greedyRobust b hc v, H.colorCount v c =
        ∑ v ∈ H.verts \ Dg, H.maxColorCount v := by
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hvnot : v ∉ H.greedyRobustDeleted b := (Finset.mem_sdiff.1 hv).2
      simp only [greedyRobust, hvnot, ↓reduceIte, Finset.sum_singleton]
      exact H.colorCount_favoriteColor_eq_max hc v
    omega
  have hlam_bound : H.totalColorGain lam ≤
      (∑ v ∈ H.verts, H.maxColorCount v) + ∑ v ∈ D, H.nonDominantDegree v := by
    unfold totalColorGain
    rw [← Finset.sum_sdiff hDV, ← Finset.sum_sdiff hDV (f := H.maxColorCount)]
    have h1 : ∑ v ∈ D, ∑ c ∈ lam v, H.colorCount v c =
        (∑ v ∈ D, H.maxColorCount v) + ∑ v ∈ D, H.nonDominantDegree v := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      rw [hDall v hv, H.sum_colorCount_eq_degree v, hdeg_split v]
    have h2 : ∑ v ∈ H.verts \ D, ∑ c ∈ lam v, H.colorCount v c ≤
        ∑ v ∈ H.verts \ D, H.maxColorCount v := by
      refine Finset.sum_le_sum fun v hv ↦ ?_
      obtain ⟨hvV, hvD⟩ := Finset.mem_sdiff.1 hv
      obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.1 (hDrem v hvV hvD)
      rw [hc_eq, Finset.sum_singleton]
      exact H.colorCount_le_maxColorCount v
        (hca' v hvV (hc_eq ▸ Finset.mem_singleton_self c))
    omega
  rw [hgain_Dg]
  exact hlam_bound.trans (Nat.add_le_add_left
    (sum_le_sum_greedySelect H.verts H.nonDominantDegree b hDV hDb) _)

/-- **Theorem 4.1 (Robust ECC)**: `greedyRobust` is an `r`-approximation for Robust ECC. -/
theorem greedyRobust_r_approx (H : EdgeColoredHypergraph V E C) (b : ℕ)
    (hc : H.colors.Nonempty) :
    H.mistakeCount (H.greedyRobust b hc) ≤ H.maxRank * H.optRobustMistakes b := by
  obtain ⟨lam, hlam, hopt⟩ := H.exists_isRobustColoring_opt b hc
  calc H.mistakeCount (H.greedyRobust b hc)
      ≤ H.totalLinearPenalty (H.greedyRobust b hc) := H.mistakeCount_le_totalLinearPenalty _
    _ ≤ H.totalLinearPenalty lam := H.greedyRobust_totalLinearPenalty_le b hc hlam
    _ ≤ H.maxRank * H.mistakeCount lam := H.totalLinearPenalty_le_maxRank_mul_mistakeCount lam
    _ = H.maxRank * H.optRobustMistakes b := by rw [hopt]

end LinearPenalty

end EdgeColoredHypergraph

end Papers.arxiv_2305_17598

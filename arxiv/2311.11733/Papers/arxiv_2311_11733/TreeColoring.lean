module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan,
"Linearity Property of Unique Colourings in Random Graphs", arXiv:2311.11733 (v1),
https://arxiv.org/abs/2311.11733 (CC-BY-4.0). Original paper copyright (c) 2023
Ghurumuruhan Ganesan, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See README.md. -/

public import Papers.arxiv_2311_11733.TreeSubgraph
public import Papers.arxiv_2311_11733.UniqueColoring

import Mathlib.Data.Nat.Choose.Bounds

/-!
# Tree-Unique Colouring Bounds in `G(n, p)` (Section 3, Theorem 2)

Complete Section 3 Lovász-Local-Lemma upper bound, induced-subset union-bound lower bound, and
main Theorem 2 for Ghurumuruhan Ganesan,
"Linearity Property of Unique Colourings in Random Graphs", `arXiv:2311.11733v1`:

1. **Connected `m`-vertex subsets containing a fixed vertex (`con_col24.tex:598`)**:
   - `connectedSubsetsContaining` and `card_connectedSubsetsContaining_le`: in any finite graph of
     maximum degree at most `Δ`, at most `(m * Δ) ^ (m - 1)` connected `m`-element vertex subsets
     contain a given vertex `v₀` (proved by spanning-tree non-`v₀` leaf peeling).
2. **Uniform `q`-colouring bad-tree-support bound & LLL upper bound**:
   - `bad_tree_support_prob_le`: probability that a `t`-vertex tree copy has no
     unique colour under `uniformColoringMeasure` is at most `6 ^ t * (t / (2 q)) ^ (t - t / 2)`.
   - `treeUniqueChromaticNumber_le_of_upperDegreeEvent`: applying `lovasz_local_lemma` over
     distinct `t`-element tree-copy vertex supports yields
     `χ_T(G) ≤ D₂ * (n * p) ^ (2 * (1 - 1 / t))` for every `G ∈ upperDegreeEvent n p` (both even
     and odd `t ≥ 2`).
3. **Induced-subset tree-containment union bound & Theorem 2**:
   - `subsetTreeContainmentEvent` and `prob_subsetTreeContainmentEvent_compl_le`:
     for `s = ⌈(2 * log n) / (C * p)⌉₊`, union bound over `s`-subsets gives failure probability
     at most `exp(-(2 / C) * (log n) ^ 2)`.
   - `treeUniqueChromaticNumber_bounds`: full two-sided bound
     with probability at least `1 - exp(-D₃ (log n) ^ 2) - n exp(-D₃ n p)` whenever `p = o(1)` and
     `n p → ∞`, plus intended-domain non-vacuity witness
     `exists_treeUniqueChromaticNumber_bounds_witness`.

## Main declarations

- `Papers.arxiv_2311_11733.connectedSubsetsContaining`
- `Papers.arxiv_2311_11733.card_connectedSubsetsContaining_le`
- `Papers.arxiv_2311_11733.bad_tree_support_prob_le`
- `Papers.arxiv_2311_11733.treeUniqueChromaticNumber_le_of_upperDegreeEvent`
- `Papers.arxiv_2311_11733.subsetTreeContainmentEvent`
- `Papers.arxiv_2311_11733.prob_subsetTreeContainmentEvent_compl_le`
- `Papers.arxiv_2311_11733.treeUniqueChromaticNumber_bounds`
- `Papers.arxiv_2311_11733.exists_treeUniqueChromaticNumber_bounds_witness`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_11733

open Filter Finset Function MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal Finset SimpleGraph Topology

/-! ### 1. Connected `m`-Element Vertex Subsets Containing `v₀` (`con_col24.tex:598`) -/

section ConnectedSubsets

/-- `uniqueColorCount S f` depends only on the restriction of `f` to `S`. -/
theorem uniqueColorCount_congr_on {V α : Type*} {S : Set V} {f g : V → α}
    (hfg : ∀ v ∈ S, f v = g v) :
    uniqueColorCount S f = uniqueColorCount S g := by
  have hset : uniqueVertexSet S f = uniqueVertexSet S g := by
    ext v
    simp only [mem_uniqueVertexSet, isUniqueVertexIn_iff]
    refine ⟨fun ⟨hv, hu⟩ ↦ ⟨hv, fun w hw hne ↦ ?_⟩,
      fun ⟨hv, hu⟩ ↦ ⟨hv, fun w hw hne ↦ ?_⟩⟩
    · rw [← hfg v hv, ← hfg w hw]
      exact hu w hw hne
    · rw [hfg v hv, hfg w hw]
      exact hu w hw hne
  rw [uniqueColorCount_def, uniqueColorCount_def, hset]

/-- Finite set of `m`-element vertex subsets `H ⊆ V` containing `v₀` whose induced subgraph
`G.induce H` is connected. -/
noncomputable def connectedSubsetsContaining {V : Type*} [Fintype V] (G : SimpleGraph V)
    (v₀ : V) (m : ℕ) : Finset (Finset V) :=
  ((Finset.univ : Finset V).powersetCard m).filter fun H ↦
    @decide (v₀ ∈ H ∧ (G.induce (H : Set V)).Connected) (Classical.propDecidable _) = true

@[simp]
theorem mem_connectedSubsetsContaining {V : Type*} [Fintype V] {G : SimpleGraph V}
    {v₀ : V} {m : ℕ} {H : Finset V} :
    H ∈ connectedSubsetsContaining G v₀ m ↔
      #H = m ∧ v₀ ∈ H ∧ (G.induce (H : Set V)).Connected := by
  classical
  simp only [connectedSubsetsContaining, Finset.mem_filter, Finset.mem_powersetCard,
    Finset.subset_univ, true_and, decide_eq_true_eq]

/-- Every `t`-vertex connected copy `τ : Copy T G` containing `v₀` has vertex image inside
`connectedSubsetsContaining G v₀ (Fintype.card W)`. -/
theorem image_copy_mem_connectedSubsetsContaining {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {W : Type*} [Fintype W] {T : SimpleGraph W}
    (hT : T.Connected) (τ : Copy T G) {v₀ : V} (hv₀ : v₀ ∈ Finset.univ.image τ) :
    Finset.univ.image τ ∈ connectedSubsetsContaining G v₀ (Fintype.card W) := by
  rw [mem_connectedSubsetsContaining]
  set H : Finset V := Finset.univ.image τ
  have hcard : #H = Fintype.card W := by
    dsimp only [H]
    rw [Finset.card_image_of_injective Finset.univ (f := τ) τ.injective, Finset.card_univ]
  refine ⟨hcard, hv₀, ?_⟩
  let ψ : T →g G.induce (H : Set V) :=
    { toFun := fun w ↦ ⟨τ w, Finset.mem_image_of_mem τ (Finset.mem_univ w)⟩
      map_rel' := fun hadj ↦ τ.toHom.map_adj hadj }
  have : Nonempty ↥(H : Set V) := ⟨ψ hT.nonempty.some⟩
  refine ⟨fun a b ↦ ?_⟩
  obtain ⟨wa, _, hwa⟩ := Finset.mem_image.mp a.2
  obtain ⟨wb, _, hwb⟩ := Finset.mem_image.mp b.2
  have ha_eq : ψ wa = a := Subtype.ext hwa
  have hb_eq : ψ wb = b := Subtype.ext hwb
  rw [← ha_eq, ← hb_eq]
  exact (hT.preconnected wa wb).map ψ

/-- Maximum-degree bound on connected `(k + 1)`-vertex subsets containing `v₀`
(`con_col24.tex:598`): if every vertex in `G` has degree at most `Δ`, then
`#(connectedSubsetsContaining G v₀ (k + 1)) ≤ ((k + 1) * Δ) ^ k`. -/
theorem card_connectedSubsetsContaining_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    (v₀ : V) {Δ : ℕ} (hΔ : ∀ v : V, (G.neighborSet v).ncard ≤ Δ) :
    ∀ k : ℕ, #(connectedSubsetsContaining G v₀ (k + 1)) ≤ ((k + 1) * Δ) ^ k
  | 0 => by
    classical
    have hsub : connectedSubsetsContaining G v₀ 1 ⊆ {{v₀}} := by
      intro H hH
      obtain ⟨hcard, hv₀, _⟩ := mem_connectedSubsetsContaining.mp hH
      obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hcard
      rw [Finset.mem_singleton] at hv₀ ⊢
      rw [hv₀]
    exact (Finset.card_le_card hsub).trans (by simp)
  | k + 1 => by
    classical
    set m : ℕ := k + 1
    have ih := card_connectedSubsetsContaining_le G v₀ hΔ k
    let expand : Finset V → Finset (Finset V) := fun H' ↦
      H'.biUnion fun y ↦ (G.neighborSet y).toFinset.image fun x ↦ insert x H'
    have hcover : connectedSubsetsContaining G v₀ (m + 1) ⊆
        (connectedSubsetsContaining G v₀ m).biUnion expand := by
      intro H hH
      obtain ⟨hcard, hv₀, hconn⟩ := mem_connectedSubsetsContaining.mp hH
      have hcard_coe : Fintype.card ↥(H : Set V) = m + 1 := by
        change Fintype.card ↥H = m + 1
        rw [Fintype.card_coe, hcard]
      have : Nontrivial ↥(H : Set V) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨T₀, hT₀_le, hT₀_tree⟩ := hconn.exists_isTree_le
      obtain ⟨u₁, u₂, hu_ne, hu₁_deg, hu₂_deg⟩ := hT₀_tree.exists_ne_and_degree_eq_one
      have hex_leaf : ∃ x : ↥(H : Set V), x.1 ≠ v₀ ∧ T₀.degree x = 1 := by
        by_cases h1 : u₁.1 = v₀
        · refine ⟨u₂, fun h2 ↦ hu_ne (Subtype.ext (h1.trans h2.symm)), hu₂_deg⟩
        · exact ⟨u₁, h1, hu₁_deg⟩
      obtain ⟨x, hx_ne, hx_deg⟩ := hex_leaf
      obtain ⟨y, hxy_T₀, _⟩ := degree_eq_one_iff_existsUnique_adj.mp hx_deg
      have hy_ne_x : y.1 ≠ x.1 := fun h ↦ hxy_T₀.ne (Subtype.ext h.symm)
      have hadj_G : G.Adj y.1 x.1 := (hT₀_le hxy_T₀).symm
      set H' : Finset V := H.erase x.1
      have hcard' : #H' = m := by
        rw [Finset.card_erase_of_mem x.2, hcard]
        rfl
      have hv₀' : v₀ ∈ H' := Finset.mem_erase.mpr ⟨hx_ne.symm, hv₀⟩
      have hy' : y.1 ∈ H' := Finset.mem_erase.mpr ⟨hy_ne_x, y.2⟩
      have hconn' : (G.induce (H' : Set V)).Connected := by
        have hrem := hT₀_tree.connected.induce_compl_singleton_of_degree_eq_one hx_deg
        let φ : T₀.induce ({x}ᶜ : Set ↥(H : Set V)) →g G.induce (H' : Set V) :=
          { toFun := fun z ↦ ⟨z.1.1,
              Finset.mem_erase.mpr ⟨fun h ↦ z.2 (Subtype.ext h), z.1.2⟩⟩
            map_rel' := fun hadj ↦ hT₀_le hadj }
        have : Nonempty ↥(H' : Set V) := ⟨⟨v₀, hv₀'⟩⟩
        refine ⟨fun a b ↦ ?_⟩
        let a' : {z : ↥(H : Set V) // z ≠ x} :=
          ⟨⟨a.1, Finset.mem_of_mem_erase a.2⟩,
            fun h ↦ (Finset.mem_erase.mp a.2).1 (congrArg Subtype.val h)⟩
        let b' : {z : ↥(H : Set V) // z ≠ x} :=
          ⟨⟨b.1, Finset.mem_of_mem_erase b.2⟩,
            fun h ↦ (Finset.mem_erase.mp b.2).1 (congrArg Subtype.val h)⟩
        exact (hrem.preconnected a' b').map φ
      refine Finset.mem_biUnion.mpr ⟨H',
        mem_connectedSubsetsContaining.mpr ⟨hcard', hv₀', hconn'⟩, ?_⟩
      refine Finset.mem_biUnion.mpr ⟨y.1, hy', ?_⟩
      exact Finset.mem_image.mpr ⟨x.1, Set.mem_toFinset.mpr hadj_G, Finset.insert_erase x.2⟩
    have hexpand_le : ∀ H' ∈ connectedSubsetsContaining G v₀ m, #(expand H') ≤ m * Δ := by
      intro H' hH'
      have hcard' : #H' = m := (mem_connectedSubsetsContaining.mp hH').1
      calc
        #(expand H')
          ≤ ∑ y ∈ H', #((G.neighborSet y).toFinset.image fun x ↦ insert x H') :=
            Finset.card_biUnion_le
        _ ≤ ∑ y ∈ H', #(G.neighborSet y).toFinset :=
            Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
        _ ≤ ∑ _y ∈ H', Δ := by
            refine Finset.sum_le_sum fun y _ ↦ ?_
            rw [← Set.ncard_eq_toFinset_card']
            exact hΔ y
        _ = m * Δ := by simp [hcard']
    calc
      #(connectedSubsetsContaining G v₀ (m + 1))
        ≤ #((connectedSubsetsContaining G v₀ m).biUnion expand) := Finset.card_le_card hcover
      _ ≤ ∑ H' ∈ connectedSubsetsContaining G v₀ m, #(expand H') := Finset.card_biUnion_le
      _ ≤ ∑ _H' ∈ connectedSubsetsContaining G v₀ m, (m * Δ) := Finset.sum_le_sum hexpand_le
      _ = #(connectedSubsetsContaining G v₀ m) * (m * Δ) := by simp
      _ ≤ (m * Δ) ^ k * (m * Δ) := Nat.mul_le_mul_right (m * Δ) ih
      _ = (m * Δ) ^ (k + 1) := (pow_succ (m * Δ) k).symm
      _ ≤ ((m + 1) * Δ) ^ (k + 1) :=
          Nat.pow_le_pow_left (Nat.mul_le_mul_right Δ (Nat.le_succ m)) (k + 1)

end ConnectedSubsets

/-! ### 2. Bad-Tree-Support Probability and LLL Upper Bound -/

section LLLUpperBound

/-- Uniform `q`-colouring bad-tree-support probability bound (`\label{px_est}`,
`con_col24.tex:592-596`): for any subset `S ⊆ V` and `q ≥ 1` with `#S ≤ 2 * q`,
`ℙ_X(uniqueColorCount S f = 0) ≤ 6 ^ #S * (#S / (2 q)) ^ (#S - #S / 2)`. -/
theorem bad_tree_support_prob_le {V : Type*} [Fintype V] (S : Finset V) {q : ℕ}
    (hq1 : 1 ≤ q) (hmq : #S ≤ 2 * q) :
    have : NeZero q := ⟨by omega⟩
    (uniformColoringMeasure V q).real {f : V → Fin q | uniqueColorCount (S : Set V) f = 0} ≤
      (6 : ℝ) ^ #S * ((#S : ℝ) / (2 * (q : ℝ))) ^ (#S - #S / 2) := by
  have hnz : NeZero q := ⟨by omega⟩
  have hset : {f : V → Fin q | uniqueColorCount (S : Set V) f = 0} =
      badColoringSet (S : Set V) 0 q := by
    ext f
    simp
  rw [hset]
  simpa using bad_uniqueColorCount_prob_le S (Nat.zero_le #S) hq1 hmq

private lemma one_sub_mul_le_pow {y : ℝ} (hy : y ≤ 1) :
    ∀ k : ℕ, 1 - (k : ℝ) * y ≤ (1 - y) ^ k
  | 0 => by simp
  | k + 1 => by
    have ih := one_sub_mul_le_pow hy k
    have hnn : 0 ≤ 1 - y := by linarith
    have hmul : (1 - (k : ℝ) * y) * (1 - y) ≤ (1 - y) ^ k * (1 - y) :=
      mul_le_mul_of_nonneg_right ih hnn
    have hsq : 0 ≤ (k : ℝ) * y ^ 2 := by positivity
    rw [pow_succ]
    push_cast
    linarith

/-- Deterministic LLL upper bound (`con_col24.tex:590-605`): for every `t ≥ 2`, there exists a
constant `D₂ > 0` depending only on `t` such that for any `t`-vertex tree `T`, `n ≥ 1`, `p` with
`1 ≤ n * p`, and `G ∈ upperDegreeEvent n p`,
`χ_T(G) ≤ D₂ * (n * p) ^ (2 * (1 - 1 / t))`. -/
theorem treeUniqueChromaticNumber_le_of_upperDegreeEvent {t : ℕ} (ht : 2 ≤ t) :
    ∃ D₂ > 0, ∀ {W : Type*} [Fintype W], Fintype.card W = t →
      ∀ (T : SimpleGraph W), T.IsTree →
      ∀ (n : ℕ), 1 ≤ n → ∀ p : unitInterval, 1 ≤ (n : ℝ) * (p : ℝ) →
      ∀ G ∈ upperDegreeEvent n p,
        (treeUniqueChromaticNumber G T : ℝ) ≤
          D₂ * ((n : ℝ) * (p : ℝ)) ^ (2 * (1 - 1 / (t : ℝ))) := by
  let w : ℕ := t - t / 2
  have hw_pos : 1 ≤ w := by
    dsimp only [w]
    omega
  have h2w : t ≤ 2 * w := by
    dsimp only [w]
    omega
  let K_T : ℝ := 4 * (6 : ℝ) ^ t * (t : ℝ) ^ w * (t : ℝ) * (2 * (t : ℝ)) ^ (t - 1) + 4
  have hKT_ge4 : (4 : ℝ) ≤ K_T := by
    have hnn : 0 ≤ 4 * (6 : ℝ) ^ t * (t : ℝ) ^ w * (t : ℝ) * (2 * (t : ℝ)) ^ (t - 1) := by
      positivity
    dsimp only [K_T]
    linarith
  let C_q : ℝ := K_T + (t : ℝ)
  have hCq_ge_KT : K_T ≤ C_q := by
    dsimp only [C_q]
    linarith
  have hCq_ge_t : (t : ℝ) ≤ C_q := by
    dsimp only [C_q]
    linarith
  let D₂ : ℝ := C_q + 2
  have hD₂_pos : 0 < D₂ := by
    dsimp only [D₂]
    linarith
  refine ⟨D₂, hD₂_pos, fun {W} _ hW T hT n hn p hnp1 G hG ↦ ?_⟩
  classical
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have ht_ge2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hexp_nn : 0 ≤ 2 * (1 - 1 / (t : ℝ)) := by
    have hinv : 1 / (t : ℝ) ≤ 1 := (div_le_one ht_pos).mpr (by linarith)
    linarith
  set X_np : ℝ := ((n : ℝ) * (p : ℝ)) ^ (2 * (1 - 1 / (t : ℝ)))
  have hX_ge1 : 1 ≤ X_np := Real.one_le_rpow hnp1 hexp_nn
  set q : ℕ := ⌈C_q * X_np⌉₊
  have hq_ge_Cq : C_q * X_np ≤ (q : ℝ) := Nat.le_ceil _
  have hq_le_D2 : (q : ℝ) ≤ D₂ * X_np := by
    have hlt : (q : ℝ) < C_q * X_np + 1 := Nat.ceil_lt_add_one (by positivity)
    dsimp only [D₂]
    nlinarith
  have hq_ge_t : (t : ℝ) ≤ (q : ℝ) :=
    hCq_ge_t.trans ((le_mul_of_one_le_right (by linarith) hX_ge1).trans hq_ge_Cq)
  have hq1 : 1 ≤ q := by
    have : 2 ≤ q := by exact_mod_cast ht_ge2.trans hq_ge_t
    omega
  have hnz : NeZero q := ⟨by omega⟩
  have ht_le_2q : t ≤ 2 * q := by
    have : t ≤ q := by exact_mod_cast hq_ge_t
    omega
  -- Lower bound `(q : ℝ) ^ w ≥ K_T * (n * p) ^ (t - 1)`.
  have hqw_ge : K_T * ((n : ℝ) * (p : ℝ)) ^ (t - 1) ≤ (q : ℝ) ^ w := by
    have hw_ge_half : (t : ℝ) / 2 ≤ (w : ℝ) := by
      have h2w_r : (t : ℝ) ≤ 2 * (w : ℝ) := by exact_mod_cast h2w
      linarith
    have hq_ge_KT : K_T * X_np ≤ (q : ℝ) :=
      (mul_le_mul_of_nonneg_right hCq_ge_KT (by positivity)).trans hq_ge_Cq
    have hq_ge1_r : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    have hX_half : X_np ^ ((t : ℝ) / 2) = ((n : ℝ) * (p : ℝ)) ^ (t - 1) := by
      dsimp only [X_np]
      rw [← Real.rpow_mul (by positivity)]
      have hexp_eq : 2 * (1 - 1 / (t : ℝ)) * ((t : ℝ) / 2) = ((t - 1 : ℕ) : ℝ) := by
        have hsub : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by
          simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ t)
        rw [hsub]
        field_simp [ht_pos.ne']
      rw [hexp_eq, Real.rpow_natCast]
    have hKT_half : K_T ≤ K_T ^ ((t : ℝ) / 2) := by
      have h1 : (1 : ℝ) ≤ (t : ℝ) / 2 := by linarith
      calc
        K_T = K_T ^ (1 : ℝ) := (Real.rpow_one K_T).symm
        _ ≤ K_T ^ ((t : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le (by linarith) h1
    calc
      K_T * ((n : ℝ) * (p : ℝ)) ^ (t - 1)
        ≤ K_T ^ ((t : ℝ) / 2) * X_np ^ ((t : ℝ) / 2) := by
          rw [← hX_half]
          exact mul_le_mul_of_nonneg_right hKT_half (by positivity)
      _ = (K_T * X_np) ^ ((t : ℝ) / 2) :=
          (Real.mul_rpow (by positivity) (by positivity)).symm
      _ ≤ (q : ℝ) ^ ((t : ℝ) / 2) :=
          Real.rpow_le_rpow (by positivity) hq_ge_KT (by positivity)
      _ ≤ (q : ℝ) ^ (w : ℝ) := Real.rpow_le_rpow_of_exponent_le hq_ge1_r hw_ge_half
      _ = (q : ℝ) ^ w := Real.rpow_natCast (q : ℝ) w
  -- Index distinct `t`-element vertex supports of copies of `T` in `G`.
  let treeSupports : Finset (Finset (Fin n)) :=
    ((Finset.univ : Finset (Fin n)).powersetCard t).filter fun H ↦
      ∃ τ : Copy T G, Finset.univ.image τ = H
  let m_supp : ℕ := #treeSupports
  let eqvI : Fin m_supp ≃ {H : Finset (Fin n) // H ∈ treeSupports} :=
    (finCongr (Fintype.card_coe treeSupports)).symm.trans
      (Fintype.equivFin {H : Finset (Fin n) // H ∈ treeSupports}).symm
  let S_supp : Fin m_supp → Set (Fin n) := fun i ↦ ((eqvI i).1 : Set (Fin n))
  let A_bad : Fin m_supp → Set (Fin n → Fin q) := fun i ↦
    {f | uniqueColorCount (S_supp i) f = 0}
  have hsupp_congr : ∀ (i : Fin m_supp) (f g : Fin n → Fin q),
      (∀ v ∈ S_supp i, f v = g v) → (f ∈ A_bad i ↔ g ∈ A_bad i) := by
    intro i f g hfg
    simp only [A_bad, Set.mem_ofPred_eq, uniqueColorCount_congr_on hfg]
  let Γ : SimpleGraph (Fin m_supp) :=
    { Adj := fun i j ↦ i ≠ j ∧ ¬ Disjoint (S_supp i) (S_supp j)
      symm := ⟨fun _ _ ⟨hne, hnd⟩ ↦ ⟨hne.symm, fun hd ↦ hnd hd.symm⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  have hdep : IsDependencyGraph Γ A_bad (uniformColoringMeasure (Fin n) q) :=
    isDependencyGraph_uniformColoring_of_support S_supp A_bad hsupp_congr
  -- Bound `#(Γ.neighborFinset i)` by `t * (t * Δ) ^ (t - 1)`.
  set Δ : ℕ := ⌊2 * (n : ℝ) * (p : ℝ)⌋₊
  have hΔ_deg : ∀ v : Fin n, (G.neighborSet v).ncard ≤ Δ := fun v ↦
    Nat.le_floor (by simpa using hG v)
  have hΔ_le : (Δ : ℝ) ≤ 2 * (n : ℝ) * (p : ℝ) := Nat.floor_le (by linarith)
  set d_max : ℝ := (t : ℝ) * (2 * (t : ℝ)) ^ (t - 1) * ((n : ℝ) * (p : ℝ)) ^ (t - 1)
  have hd_max_ge2 : (2 : ℝ) ≤ d_max := by
    have hpow1 : (1 : ℝ) ≤ (2 * (t : ℝ)) ^ (t - 1) :=
      one_le_pow₀ (by linarith)
    have hpow2 : (1 : ℝ) ≤ ((n : ℝ) * (p : ℝ)) ^ (t - 1) :=
      one_le_pow₀ hnp1
    have hprod1 : (1 : ℝ) ≤ (2 * (t : ℝ)) ^ (t - 1) * ((n : ℝ) * (p : ℝ)) ^ (t - 1) :=
      one_le_mul_of_one_le_of_one_le hpow1 hpow2
    dsimp only [d_max]
    nlinarith
  have hΓ_deg_le : ∀ i : Fin m_supp, (#(Γ.neighborFinset i) : ℝ) ≤ d_max := by
    intro i
    let embSupp : Fin m_supp ↪ Finset (Fin n) :=
      ⟨fun j ↦ (eqvI j).1, fun j₁ j₂ h ↦ eqvI.injective (Subtype.ext h)⟩
    have hsub_conn : (Γ.neighborFinset i).map embSupp ⊆
        (eqvI i).1.biUnion (fun v₀ ↦ connectedSubsetsContaining G v₀ t) := by
      intro H hH
      rcases Finset.mem_map.mp hH with ⟨j, hj, rfl⟩
      have hadj : Γ.Adj i j := by simpa using hj
      have hnd : ¬ Disjoint (eqvI i).1 (eqvI j).1 := by
        simpa [S_supp, Finset.disjoint_coe] using hadj.2
      obtain ⟨v₀, hv₀_i, hv₀_j⟩ := Finset.not_disjoint_iff.mp hnd
      obtain ⟨_, τ, hτ_eq⟩ := Finset.mem_filter.mp (eqvI j).2
      refine Finset.mem_biUnion.mpr ⟨v₀, hv₀_i, ?_⟩
      change (eqvI j).1 ∈ _
      rw [← hW, ← hτ_eq]
      exact image_copy_mem_connectedSubsetsContaining hT.connected τ (hτ_eq ▸ hv₀_j)
    have hcard_i : #(eqvI i).1 = t :=
      (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (eqvI i).2).1).2
    have htsub1 : t - 1 + 1 = t := by omega
    have hnat_le : #(Γ.neighborFinset i) ≤ t * (t * Δ) ^ (t - 1) := by
      calc
        #(Γ.neighborFinset i) = #((Γ.neighborFinset i).map embSupp) := (Finset.card_map _).symm
        _ ≤ #((eqvI i).1.biUnion fun v₀ ↦ connectedSubsetsContaining G v₀ t) :=
            Finset.card_le_card hsub_conn
        _ ≤ ∑ v₀ ∈ (eqvI i).1, #(connectedSubsetsContaining G v₀ t) := Finset.card_biUnion_le
        _ ≤ ∑ _v₀ ∈ (eqvI i).1, (t * Δ) ^ (t - 1) := by
            refine Finset.sum_le_sum fun v₀ _ ↦ ?_
            have hstep := card_connectedSubsetsContaining_le G v₀ hΔ_deg (t - 1)
            simpa [htsub1] using hstep
        _ = t * (t * Δ) ^ (t - 1) := by simp [hcard_i]
    have htΔ_le : ((t : ℝ) * (Δ : ℝ)) ^ (t - 1) ≤
        (2 * (t : ℝ)) ^ (t - 1) * ((n : ℝ) * (p : ℝ)) ^ (t - 1) := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ (t - 1)
      nlinarith
    calc
      (#(Γ.neighborFinset i) : ℝ)
        ≤ ((t * (t * Δ) ^ (t - 1) : ℕ) : ℝ) := Nat.cast_le.mpr hnat_le
      _ = (t : ℝ) * ((t : ℝ) * (Δ : ℝ)) ^ (t - 1) := by
          push_cast
          ring
      _ ≤ (t : ℝ) * ((2 * (t : ℝ)) ^ (t - 1) * ((n : ℝ) * (p : ℝ)) ^ (t - 1)) :=
          mul_le_mul_of_nonneg_left htΔ_le ht_pos.le
      _ = d_max := by
          dsimp only [d_max]
          ring
  -- Apply `lovasz_local_lemma` with `y_i = 1 / (2 * d_max)`.
  let y₀ : ℝ := 1 / (2 * d_max)
  have hy₀_pos : 0 < y₀ := by
    dsimp only [y₀]
    positivity
  have hy₀_lt1 : y₀ < 1 := by
    have : 1 < 2 * d_max := by linarith
    exact (div_lt_one (by positivity)).mpr this
  have hA_lll : ∀ i : Fin m_supp,
      (uniformColoringMeasure (Fin n) q).real (A_bad i) ≤
        y₀ * ∏ _j ∈ Γ.neighborFinset i, (1 - y₀) := by
    intro i
    have hcard_i : #(eqvI i).1 = t :=
      (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (eqvI i).2).1).2
    have hmq_i : #(eqvI i).1 ≤ 2 * q := hcard_i.trans_le ht_le_2q
    have hbad_i := bad_tree_support_prob_le (eqvI i).1 hq1 hmq_i
    rw [hcard_i] at hbad_i
    have hnum_le : (6 : ℝ) ^ t * ((t : ℝ) / (2 * (q : ℝ))) ^ w ≤ 1 / (4 * d_max) := by
      have hdiv_le : ((t : ℝ) / (2 * (q : ℝ))) ^ w ≤ (t : ℝ) ^ w / (q : ℝ) ^ w := by
        rw [div_pow]
        refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
        rw [mul_pow]
        have h2w_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ w := one_le_pow₀ (by norm_num)
        nlinarith [pow_pos (by exact_mod_cast hq1 : (0 : ℝ) < (q : ℝ)) w]
      have hprod_KT : 4 * d_max * ((6 : ℝ) ^ t * (t : ℝ) ^ w) ≤
          K_T * ((n : ℝ) * (p : ℝ)) ^ (t - 1) := by
        dsimp only [d_max, K_T]
        have hnp_pow_pos : 0 < ((n : ℝ) * (p : ℝ)) ^ (t - 1) := pow_pos (by linarith) (t - 1)
        nlinarith
      calc
        (6 : ℝ) ^ t * ((t : ℝ) / (2 * (q : ℝ))) ^ w
          ≤ (6 : ℝ) ^ t * ((t : ℝ) ^ w / (q : ℝ) ^ w) :=
            mul_le_mul_of_nonneg_left hdiv_le (by positivity)
        _ = ((6 : ℝ) ^ t * (t : ℝ) ^ w) / (q : ℝ) ^ w := (mul_div_assoc _ _ _).symm
        _ ≤ ((6 : ℝ) ^ t * (t : ℝ) ^ w) / (K_T * ((n : ℝ) * (p : ℝ)) ^ (t - 1)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hqw_ge
        _ ≤ 1 / (4 * d_max) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            linarith
    have hbern := one_sub_mul_le_pow hy₀_lt1.le #(Γ.neighborFinset i)
    have hprod_ge : 1 / (4 * d_max) ≤ y₀ * ∏ _j ∈ Γ.neighborFinset i, (1 - y₀) := by
      rw [Finset.prod_const]
      have hky : (#(Γ.neighborFinset i) : ℝ) * y₀ ≤ 1 / 2 := by
        have hm := mul_le_mul_of_nonneg_right (hΓ_deg_le i) hy₀_pos.le
        have hsimp : d_max * y₀ = 1 / 2 := by
          dsimp only [y₀]
          field_simp [(by linarith : d_max ≠ 0)]
        linarith
      have hhalf_pow : 1 / 2 ≤ (1 - y₀) ^ #(Γ.neighborFinset i) := by linarith
      have hy_eq : 1 / (4 * d_max) = y₀ * (1 / 2) := by
        dsimp only [y₀]
        ring
      rw [hy_eq]
      exact mul_le_mul_of_nonneg_left hhalf_pow hy₀_pos.le
    exact hbad_i.trans (hnum_le.trans hprod_ge)
  obtain ⟨hpos_prod, hlll⟩ := lovasz_local_lemma Γ hdep
    (fun _ ↦ ⟨hy₀_pos.le, hy₀_lt1⟩) hA_lll
  have hpos_good : 0 < (uniformColoringMeasure (Fin n) q).real (⋂ i : Fin m_supp, (A_bad i)ᶜ) :=
    lt_of_lt_of_le hpos_prod hlll
  have hne_good : (⋂ i : Fin m_supp, (A_bad i)ᶜ).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty.mp hempty, measureReal_empty] at hpos_good
    exact lt_irrefl 0 hpos_good
  obtain ⟨f, hf_inter⟩ := hne_good
  have hf_tree : IsTreeUniqueColoring G T f := by
    rw [isTreeUniqueColoring_iff_forall_copy]
    intro τ
    let H_τ : Finset (Fin n) := Finset.univ.image τ
    have hH_mem : H_τ ∈ treeSupports := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
        ⟨τ, rfl⟩⟩
      dsimp only [H_τ]
      rw [Finset.card_image_of_injective Finset.univ (f := τ) τ.injective, Finset.card_univ, hW]
    let i_τ : Fin m_supp := eqvI.symm ⟨H_τ, hH_mem⟩
    have hf_i : f ∈ (A_bad i_τ)ᶜ := Set.mem_iInter.mp hf_inter i_τ
    have hne_zero : uniqueColorCount (H_τ : Set (Fin n)) f ≠ 0 := by
      have heq_S : S_supp i_τ = (H_τ : Set (Fin n)) := by
        dsimp only [S_supp, i_τ]
        rw [Equiv.apply_symm_apply]
      simpa [A_bad, heq_S] using hf_i
    have hpos_u : 0 < (uniqueVertexSet (H_τ : Set (Fin n)) f).ncard :=
      Nat.pos_of_ne_zero hne_zero
    obtain ⟨v, hv_u⟩ := (Set.ncard_pos (Set.toFinite _)).mp hpos_u
    obtain ⟨hv_H, hv_uniq⟩ := hv_u
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv_H
    exact ⟨x, fun y hyx ↦ hv_uniq (τ y) (Finset.mem_image_of_mem τ (Finset.mem_univ y))
      (τ.injective.ne hyx)⟩
  have hchi_le_q : treeUniqueChromaticNumber G T ≤ q :=
    treeUniqueChromaticNumber_le_of_coloring hq1 hf_tree
  exact (Nat.cast_le.mpr hchi_le_q).trans hq_le_D2

end LLLUpperBound

/-! ### 3. Subset Tree Containment and Theorem 2 -/

section MainTheorem2

/-- Event `E_tree` (`con_col24.tex:609-610`): every induced subgraph of `G` on `s` vertices
contains an isomorphic copy of `T`. -/
def subsetTreeContainmentEvent {W : Type*} (n s : ℕ) (T : SimpleGraph W) :
    Set (SimpleGraph (Fin n)) :=
  {G | ∀ S : Finset (Fin n), #S = s → T ⊑ G.induce (S : Set (Fin n))}

@[simp]
theorem mem_subsetTreeContainmentEvent {W : Type*} {n s : ℕ} {T : SimpleGraph W}
    {G : SimpleGraph (Fin n)} :
    G ∈ subsetTreeContainmentEvent n s T ↔
      ∀ S : Finset (Fin n), #S = s → T ⊑ G.induce (S : Set (Fin n)) :=
  Iff.rfl

/-- Union-bound failure estimate for `subsetTreeContainmentEvent` (`\label{milf}`,
`con_col24.tex:609-612`): whenever `n ≥ 2`, `2 ≤ s`, `T` is a tree on `t ≥ 2` vertices with
`4 * t ≤ (s - 1) * p`, and `(1 / 64) * s * p ≥ 2 * log n`,
`ℙ(E_treeᶜ) ≤ exp(-s * log n)`. -/
theorem prob_subsetTreeContainmentEvent_compl_le {W : Type*} [Finite W] {T : SimpleGraph W}
    (hT : T.IsTree) (ht : 2 ≤ Nat.card W) {n s : ℕ} (hn : 2 ≤ n) (hs2 : 2 ≤ s)
    {p : unitInterval} (hsp_tree : 4 * (Nat.card W : ℝ) ≤ ((s - 1 : ℕ) : ℝ) * (p : ℝ))
    (hsp_log : 2 * Real.log (n : ℝ) ≤ (1 / 64 : ℝ) * (s : ℝ) * (p : ℝ)) :
    G(Fin n, p).real (subsetTreeContainmentEvent n s T)ᶜ ≤
      Real.exp (-(s : ℝ) * Real.log (n : ℝ)) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let sSets : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard s
  have hsingle : ∀ S : {S : Finset (Fin n) // S ∈ sSets},
      G(Fin n, p).real {G | ¬ (T ⊑ G.induce (S.1 : Set (Fin n)))} ≤
        Real.exp (-(1 / 64 : ℝ) * (s : ℝ) ^ 2 * (p : ℝ)) := by
    intro ⟨S, hS⟩
    have hcardS : #S = s := (Finset.mem_powersetCard.mp hS).2
    let eqvS : Fin s ≃ ↥(S : Set (Fin n)) :=
      ((Fintype.equivFin ↥(S : Set (Fin n))).trans
        (finCongr ((Fintype.card_coe S).trans hcardS))).symm
    let ιS : Fin s ↪ Fin n := ⟨fun i ↦ (eqvS i).1, fun i j h ↦ eqvS.injective (Subtype.ext h)⟩
    have hmp := measurePreserving_comap_binomialRandom (V := Fin n) p ιS
    let badS : Set (SimpleGraph (Fin s)) := {H | ¬ (T ⊑ H)}
    have hmeas_badS : MeasurableSet badS := (Set.toFinite badS).measurableSet
    have hpre_sub : {G : SimpleGraph (Fin n) | ¬ (T ⊑ G.induce (S : Set (Fin n)))} ⊆
        (fun G : SimpleGraph (Fin n) ↦ G.comap ιS) ⁻¹' badS := by
      intro G hG
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, badS] at hG ⊢
      intro ⟨τ_fin⟩
      apply hG
      let isoInd : G.comap ιS ↪g G.induce (S : Set (Fin n)) :=
        { toEmbedding := eqvS.toEmbedding
          map_rel_iff' := Iff.rfl }
      exact ⟨isoInd.toCopy.comp τ_fin⟩
    have hprob_good := prob_contains_tree_ge_of_np hT ht hs2 hsp_tree
    have hc_fin := probReal_compl_eq_one_sub
      (μ := G(Fin s, p)) (Set.toFinite {H : SimpleGraph (Fin s) | T ⊑ H}).measurableSet
    have hbad_fin : G(Fin s, p).real badS ≤
        Real.exp (-(1 / 64 : ℝ) * (s : ℝ) ^ 2 * (p : ℝ)) := by
      change G(Fin s, p).real {H : SimpleGraph (Fin s) | T ⊑ H}ᶜ ≤ _
      linarith
    calc
      G(Fin n, p).real {G | ¬ (T ⊑ G.induce (S : Set (Fin n)))}
        ≤ G(Fin n, p).real ((fun G : SimpleGraph (Fin n) ↦ G.comap ιS) ⁻¹' badS) :=
          measureReal_mono hpre_sub
      _ = G(Fin s, p).real badS := by
          rw [measureReal_def, ← Measure.map_apply hmp.measurable hmeas_badS,
            hmp.map_eq, ← measureReal_def]
      _ ≤ Real.exp (-(1 / 64 : ℝ) * (s : ℝ) ^ 2 * (p : ℝ)) := hbad_fin
  have hcompl_sub : (subsetTreeContainmentEvent n s T)ᶜ ⊆
      ⋃ S : {S : Finset (Fin n) // S ∈ sSets},
        {G : SimpleGraph (Fin n) | ¬ (T ⊑ G.induce (S.1 : Set (Fin n)))} := by
    intro G hG
    simp only [Set.mem_compl_iff, mem_subsetTreeContainmentEvent, not_forall,
      Set.mem_iUnion, Subtype.exists] at hG ⊢
    rcases hG with ⟨S, hcardS, hnot⟩
    exact ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hcardS⟩, hnot⟩
  have hcard_sSets : (#sSets : ℝ) ≤ Real.exp ((s : ℝ) * Real.log (n : ℝ)) := by
    have hcard_eq : #sSets = n.choose s := by simp [sSets, Finset.card_powersetCard]
    have hch : (n.choose s : ℝ) ≤ (n : ℝ) ^ s / (s.factorial : ℝ) := by
      simpa using Nat.choose_le_pow_div s n (α := ℝ)
    have hfac_ge1 : (1 : ℝ) ≤ (s.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos s
    have hns : (n.choose s : ℝ) ≤ (n : ℝ) ^ s :=
      hch.trans (div_le_self (by positivity) hfac_ge1)
    have hpow_exp : (n : ℝ) ^ s = Real.exp ((s : ℝ) * Real.log (n : ℝ)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hn_pos, mul_comm]
    rw [hcard_eq, ← hpow_exp]
    exact hns
  have hexp_prod : Real.exp ((s : ℝ) * Real.log (n : ℝ)) *
      Real.exp (-(1 / 64 : ℝ) * (s : ℝ) ^ 2 * (p : ℝ)) ≤
      Real.exp (-(s : ℝ) * Real.log (n : ℝ)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hmul := mul_le_mul_of_nonneg_left hsp_log (Nat.cast_nonneg (α := ℝ) s)
    nlinarith
  calc
    G(Fin n, p).real (subsetTreeContainmentEvent n s T)ᶜ
      ≤ G(Fin n, p).real (⋃ S : {S // S ∈ sSets}, _) := measureReal_mono hcompl_sub
    _ ≤ ∑ S : {S // S ∈ sSets}, G(Fin n, p).real _ := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _S : {S // S ∈ sSets}, Real.exp (-(1 / 64 : ℝ) * (s : ℝ) ^ 2 * (p : ℝ)) :=
        Finset.sum_le_sum fun S _ ↦ hsingle S
    _ = (#sSets : ℝ) * Real.exp (-(1 / 64 : ℝ) * (s : ℝ) ^ 2 * (p : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    _ ≤ Real.exp ((s : ℝ) * Real.log (n : ℝ)) *
          Real.exp (-(1 / 64 : ℝ) * (s : ℝ) ^ 2 * (p : ℝ)) :=
        mul_le_mul_of_nonneg_right hcard_sSets (Real.exp_pos _).le
    _ ≤ Real.exp (-(s : ℝ) * Real.log (n : ℝ)) := hexp_prod

/-- General `T`-unique colouring bounds in `G(n, p)` (`\label{thm_b}`,
`con_col24.tex:502-507`): for any finite tree `T` on `t ≥ 2` vertices, there exist positive
constants `D₁`, `D₂`, `D₃` such that whenever `p = o(1)` and `n * p → ∞` as `n → ∞`,
`ℙ(D₁ * n * p / log n ≤ χ_T(G) ≤ D₂ * (n * p) ^ (2 * (1 - 1 / t))) ≥
  1 - exp(-D₃ * (log n) ^ 2) - n * exp(-D₃ * n * p)`
for all sufficiently large `n`. -/
theorem treeUniqueChromaticNumber_bounds {W : Type*} [Fintype W] (hW : 2 ≤ Fintype.card W)
    (T : SimpleGraph W) (hT : T.IsTree) :
    ∃ D₁ > 0, ∃ D₂ > 0, ∃ D₃ > 0,
      ∀ (p : ℕ → unitInterval),
        Tendsto (fun n ↦ (p n : ℝ)) atTop (nhds 0) →
        Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) atTop atTop →
        ∀ᶠ (n : ℕ) in atTop,
          1 - Real.exp (-D₃ * (Real.log (n : ℝ)) ^ 2) -
              (n : ℝ) * Real.exp (-D₃ * (n : ℝ) * (p n : ℝ)) ≤
            G(Fin n, p n).real
              {G | D₁ * (n : ℝ) * (p n : ℝ) / Real.log (n : ℝ) ≤
                  (treeUniqueChromaticNumber G T : ℝ) ∧
                (treeUniqueChromaticNumber G T : ℝ) ≤
                  D₂ * ((n : ℝ) * (p n : ℝ)) ^ (2 * (1 - 1 / (Fintype.card W : ℝ)))} := by
  set t : ℕ := Fintype.card W
  obtain ⟨D₂, hD₂_pos, hD₂_bound⟩ := treeUniqueChromaticNumber_le_of_upperDegreeEvent hW
  let D₁ : ℝ := 1 / 256
  let D₃ : ℝ := 1 / 256
  refine ⟨D₁, by norm_num, D₂, hD₂_pos, D₃, by norm_num, fun p hp_zero hnp_inf ↦ ?_⟩
  let N_log : ℕ := max 4 ⌈Real.exp (4 * (t : ℝ) + 2)⌉₊
  have hev_N : ∀ᶠ n : ℕ in atTop, N_log ≤ n := eventually_ge_atTop N_log
  have hev_p : ∀ᶠ n : ℕ in atTop, (p n : ℝ) < 1 / 2 :=
    hp_zero.eventually (Iio_mem_nhds (by norm_num))
  have hev_np : ∀ᶠ n : ℕ in atTop, 1 ≤ (n : ℝ) * (p n : ℝ) :=
    hnp_inf.eventually (eventually_ge_atTop 1)
  filter_upwards [hev_N, hev_p, hev_np] with n hnN hpn_half hnp1
  have hn4 : 4 ≤ n := (le_max_left _ _).trans hnN
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_ge : 4 * (t : ℝ) + 2 ≤ Real.log (n : ℝ) := by
    have hceil_le : ⌈Real.exp (4 * (t : ℝ) + 2)⌉₊ ≤ n := (le_max_right _ _).trans hnN
    have hexp_le : Real.exp (4 * (t : ℝ) + 2) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hceil_le)
    exact (Real.le_log_iff_exp_le hn_pos).mpr hexp_le
  have ht_ge2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast hW
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  -- Split on whether `256 * log n ≤ n * p n`.
  rcases lt_or_ge ((n : ℝ) * (p n : ℝ)) (256 * Real.log (n : ℝ)) with hnp_small | hnp_large
  · -- When `n * p n < 256 * log n`, `n * exp(-(1 / 256) * n * p n) > 1`, so LHS `< 0 ≤ RHS`!
    have hexp_gt : 1 / (n : ℝ) < Real.exp (-D₃ * (n : ℝ) * (p n : ℝ)) := by
      have h1n : 1 / (n : ℝ) = Real.exp (-Real.log (n : ℝ)) := by
        rw [Real.exp_neg, Real.exp_log hn_pos, one_div]
      rw [h1n]
      apply Real.exp_lt_exp.mpr
      dsimp only [D₃]
      linarith
    have hn_exp_gt1 : 1 < (n : ℝ) * Real.exp (-D₃ * (n : ℝ) * (p n : ℝ)) := by
      have hm := mul_lt_mul_of_pos_left hexp_gt hn_pos
      rwa [mul_one_div_cancel hn_pos.ne'] at hm
    have hlhs_neg : 1 - Real.exp (-D₃ * (Real.log (n : ℝ)) ^ 2) -
        (n : ℝ) * Real.exp (-D₃ * (n : ℝ) * (p n : ℝ)) ≤ 0 := by
      linarith [Real.exp_pos (-D₃ * (Real.log (n : ℝ)) ^ 2)]
    exact hlhs_neg.trans measureReal_nonneg
  · -- When `256 * log n ≤ n * p n`, intersect `subsetTreeContainmentEvent` and `upperDegreeEvent`.
    have hp_pos : 0 < (p n : ℝ) := by
      by_contra hle0
      have hp0 : (p n : ℝ) = 0 := le_antisymm (not_lt.mp hle0) (unitInterval.nonneg (p n))
      rw [hp0, mul_zero] at hnp1
      linarith
    set s : ℕ := ⌈(128 * Real.log (n : ℝ)) / (p n : ℝ)⌉₊
    have hs_ge : (128 * Real.log (n : ℝ)) / (p n : ℝ) ≤ (s : ℝ) := Nat.le_ceil _
    have hs_lt : (s : ℝ) < (128 * Real.log (n : ℝ)) / (p n : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hsp_ge : 128 * Real.log (n : ℝ) ≤ (s : ℝ) * (p n : ℝ) := by
      have hm := mul_le_mul_of_nonneg_right hs_ge hp_pos.le
      rwa [div_mul_cancel₀ _ hp_pos.ne'] at hm
    have hs_ge_log : 128 * Real.log (n : ℝ) ≤ (s : ℝ) := by
      have hp_le1 : (p n : ℝ) ≤ 1 := unitInterval.le_one (p n)
      nlinarith [Nat.cast_nonneg (α := ℝ) s]
    have hs2 : 2 ≤ s := by
      have : (2 : ℝ) ≤ (s : ℝ) := by linarith
      exact_mod_cast this
    have hs_le_bound : (s : ℝ) ≤ (256 * Real.log (n : ℝ)) / (p n : ℝ) := by
      have h1_le : 1 ≤ (128 * Real.log (n : ℝ)) / (p n : ℝ) := by
        rw [one_le_div hp_pos]
        linarith [unitInterval.le_one (p n)]
      have h256 : (256 * Real.log (n : ℝ)) / (p n : ℝ) =
          2 * ((128 * Real.log (n : ℝ)) / (p n : ℝ)) := by ring
      linarith
    have htW : 2 ≤ Nat.card W := by simpa [Nat.card_eq_fintype_card] using hW
    have hsp_tree : 4 * (Nat.card W : ℝ) ≤ ((s - 1 : ℕ) : ℝ) * (p n : ℝ) := by
      have hc : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by
        simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ s)
      have hcardW : (Nat.card W : ℝ) = (t : ℝ) := by simp [t, Nat.card_eq_fintype_card]
      rw [hcardW, hc, sub_mul, one_mul]
      linarith [hpn_half, hlog_ge, hsp_ge]
    have hsp_log : 2 * Real.log (n : ℝ) ≤ (1 / 64 : ℝ) * (s : ℝ) * (p n : ℝ) := by
      linarith [hsp_ge]
    have hcompl_tree := prob_subsetTreeContainmentEvent_compl_le hT htW (by omega) hs2
      hsp_tree hsp_log
    have hexp_tree_le : Real.exp (-(s : ℝ) * Real.log (n : ℝ)) ≤
        Real.exp (-D₃ * (Real.log (n : ℝ)) ^ 2) := by
      apply Real.exp_le_exp.mpr
      dsimp only [D₃]
      nlinarith [hs_ge_log, hlog_pos]
    have hdeg_prob := prob_upperDegreeEvent_ge n (p n)
    have hc_deg := probReal_compl_eq_one_sub
      (μ := G(Fin n, p n)) (Set.toFinite (upperDegreeEvent n (p n))).measurableSet
    have hexp_deg_le : (n : ℝ) * Real.exp (-(2 / 9 : ℝ) * ((n : ℝ) * (p n : ℝ))) ≤
        (n : ℝ) * Real.exp (-D₃ * (n : ℝ) * (p n : ℝ)) := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hn_pos.le
      dsimp only [D₃]
      linarith [hnp1]
    let E_good : Set (SimpleGraph (Fin n)) :=
      subsetTreeContainmentEvent n s T ∩ upperDegreeEvent n (p n)
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    have hsub_target : E_good ⊆
        {G | D₁ * (n : ℝ) * (p n : ℝ) / Real.log (n : ℝ) ≤
            (treeUniqueChromaticNumber G T : ℝ) ∧
          (treeUniqueChromaticNumber G T : ℝ) ≤
            D₂ * ((n : ℝ) * (p n : ℝ)) ^ (2 * (1 - 1 / (t : ℝ)))} := by
      rintro G ⟨hGt, hGd⟩
      have hup_G := hD₂_bound rfl T hT n (by omega) (p n) hnp1 G hGd
      have hnat_low := card_le_mul_treeUniqueChromaticNumber hW
        (mem_subsetTreeContainmentEvent.mp hGt)
      rw [Fintype.card_fin] at hnat_low
      have hreal_low : (n : ℝ) ≤ (s : ℝ) * (treeUniqueChromaticNumber G T : ℝ) := by
        exact_mod_cast hnat_low
      have hlow_G : D₁ * (n : ℝ) * (p n : ℝ) / Real.log (n : ℝ) ≤
          (treeUniqueChromaticNumber G T : ℝ) := by
        have h1 : (n : ℝ) ≤ ((256 * Real.log (n : ℝ)) / (p n : ℝ)) *
            (treeUniqueChromaticNumber G T : ℝ) :=
          hreal_low.trans (mul_le_mul_of_nonneg_right hs_le_bound (Nat.cast_nonneg _))
        have hm := mul_le_mul_of_nonneg_left h1
          (by positivity : 0 ≤ (p n : ℝ) / (256 * Real.log (n : ℝ)))
        have hlhs : ((p n : ℝ) / (256 * Real.log (n : ℝ))) *
            (((256 * Real.log (n : ℝ)) / (p n : ℝ)) * (treeUniqueChromaticNumber G T : ℝ)) =
            (treeUniqueChromaticNumber G T : ℝ) := by
          field_simp [hp_pos.ne', hlog_pos.ne']
        rw [hlhs] at hm
        have hrhs : ((p n : ℝ) / (256 * Real.log (n : ℝ))) * (n : ℝ) =
            D₁ * (n : ℝ) * (p n : ℝ) / Real.log (n : ℝ) := by
          dsimp only [D₁]
          ring
        linarith
      exact ⟨hlow_G, hup_G⟩
    have hc_good := probReal_compl_eq_one_sub
      (μ := G(Fin n, p n)) (Set.toFinite E_good).measurableSet
    have hunion_bad : G(Fin n, p n).real E_goodᶜ ≤
        Real.exp (-D₃ * (Real.log (n : ℝ)) ^ 2) +
          (n : ℝ) * Real.exp (-D₃ * (n : ℝ) * (p n : ℝ)) := by
      dsimp only [E_good]
      rw [Set.compl_inter]
      calc
        G(Fin n, p n).real ((subsetTreeContainmentEvent n s T)ᶜ ∪ (upperDegreeEvent n (p n))ᶜ)
          ≤ G(Fin n, p n).real (subsetTreeContainmentEvent n s T)ᶜ +
              G(Fin n, p n).real (upperDegreeEvent n (p n))ᶜ := measureReal_union_le _ _
        _ ≤ Real.exp (-D₃ * (Real.log (n : ℝ)) ^ 2) +
              (n : ℝ) * Real.exp (-D₃ * (n : ℝ) * (p n : ℝ)) := by
            linarith [hcompl_tree.trans hexp_tree_le, hdeg_prob, hc_deg, hexp_deg_le]
    have hgood_ge : 1 - Real.exp (-D₃ * (Real.log (n : ℝ)) ^ 2) -
        (n : ℝ) * Real.exp (-D₃ * (n : ℝ) * (p n : ℝ)) ≤ G(Fin n, p n).real E_good := by
      linarith
    exact hgood_ge.trans (measureReal_mono hsub_target)

/-- Concrete intended-domain non-vacuity witness for `treeUniqueChromaticNumber_bounds`: for the
3-vertex path tree `pathGraph 3` and edge probability `p n = 1 / √n`
(`p = o(1)` and `n * p = √n → ∞`), the two-sided event of Theorem 2 holds with probability at
least `1 / 2 > 0` for all sufficiently large `n`. -/
noncomputable def invSqrtProb (n : ℕ) : unitInterval :=
  if h : 2 ≤ n then
    ⟨1 / Real.sqrt (n : ℝ), by positivity,
      (div_le_one (Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n)))).mpr
        (Real.le_sqrt_of_sq_le (by
          rw [one_pow]
          exact_mod_cast (by omega : 1 ≤ n)))⟩
  else
    0

theorem exists_treeUniqueChromaticNumber_bounds_witness :
    ∃ D₁ > 0, ∃ D₂ > 0, ∃ D₃ > 0,
      Tendsto (fun n ↦ (invSqrtProb n : ℝ)) atTop (nhds 0) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) * (invSqrtProb n : ℝ)) atTop atTop ∧
      ∀ᶠ (n : ℕ) in atTop,
        (1 / 2 : ℝ) ≤
          1 - Real.exp (-D₃ * (Real.log (n : ℝ)) ^ 2) -
            (n : ℝ) * Real.exp (-D₃ * (n : ℝ) * (invSqrtProb n : ℝ)) ∧
        1 - Real.exp (-D₃ * (Real.log (n : ℝ)) ^ 2) -
            (n : ℝ) * Real.exp (-D₃ * (n : ℝ) * (invSqrtProb n : ℝ)) ≤
          G(Fin n, invSqrtProb n).real
            {G | D₁ * (n : ℝ) * (invSqrtProb n : ℝ) / Real.log (n : ℝ) ≤
                (treeUniqueChromaticNumber G (pathGraph 3) : ℝ) ∧
              (treeUniqueChromaticNumber G (pathGraph 3) : ℝ) ≤
                D₂ * ((n : ℝ) * (invSqrtProb n : ℝ)) ^
                  (2 * (1 - 1 / (Fintype.card (Fin 3) : ℝ)))} := by
  have hcard3 : 2 ≤ Fintype.card (Fin 3) := by decide
  have htree3 : (pathGraph 3).IsTree := isTree_pathGraph_add_one 2
  obtain ⟨D₁, hD₁, D₂, hD₂, D₃, hD₃, hmain⟩ :=
    treeUniqueChromaticNumber_bounds hcard3 (pathGraph 3) htree3
  have hp_val : ∀ {n : ℕ}, 2 ≤ n → (invSqrtProb n : ℝ) = 1 / Real.sqrt (n : ℝ) := by
    intro n hn
    simp [invSqrtProb, hn]
  have hnp_val : ∀ {n : ℕ}, 2 ≤ n → (n : ℝ) * (invSqrtProb n : ℝ) = Real.sqrt (n : ℝ) := by
    intro n hn
    rw [hp_val hn]
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hsq_pos : 0 < Real.sqrt (n : ℝ) :=
      Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
    calc
      (n : ℝ) * (1 / Real.sqrt (n : ℝ))
        = (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) / Real.sqrt (n : ℝ) := by
            rw [Real.mul_self_sqrt hn_nn, mul_one_div]
      _ = Real.sqrt (n : ℝ) := mul_div_cancel_right₀ _ hsq_pos.ne'
  have hp_zero : Tendsto (fun n ↦ (invSqrtProb n : ℝ)) atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    refine ⟨max 2 (⌈(1 / ε) ^ 2⌉₊ + 1), fun n hn ↦ ?_⟩
    have hn2 : 2 ≤ n := (le_max_left _ _).trans hn
    have hn_gt : (1 / ε) ^ 2 < (n : ℝ) := by
      have hceil : ⌈(1 / ε) ^ 2⌉₊ + 1 ≤ n := (le_max_right _ _).trans hn
      have hle : (1 / ε) ^ 2 ≤ (⌈(1 / ε) ^ 2⌉₊ : ℝ) := Nat.le_ceil _
      have hc : ((⌈(1 / ε) ^ 2⌉₊ + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hceil
      push_cast at hc
      linarith
    have hsq_pos : 0 < Real.sqrt (n : ℝ) :=
      Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
    have hlt_sq : 1 / ε < Real.sqrt (n : ℝ) := by
      by_contra hge
      push Not at hge
      have h1 : Real.sqrt (n : ℝ) ^ 2 ≤ (1 / ε) ^ 2 :=
        pow_le_pow_left₀ hsq_pos.le hge 2
      rw [Real.sq_sqrt (Nat.cast_nonneg n)] at h1
      linarith
    rw [Real.dist_eq, sub_zero, hp_val hn2, abs_of_pos (by positivity)]
    exact (div_lt_iff₀ hsq_pos).mpr ((div_lt_iff₀ hε).mp hlt_sq |>.trans_eq (mul_comm _ _))
  have hnp_inf : Tendsto (fun n : ℕ ↦ (n : ℝ) * (invSqrtProb n : ℝ)) atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro B
    refine Filter.eventually_atTop.mpr ⟨max 2 ⌈(max 0 B) ^ 2⌉₊, fun n hn ↦ ?_⟩
    have hn2 : 2 ≤ n := (le_max_left _ _).trans hn
    rw [hnp_val hn2]
    have hsq : (max 0 B) ^ 2 ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn)
    exact (le_max_right 0 B).trans (Real.le_sqrt_of_sq_le hsq)
  have hev_main := hmain invSqrtProb hp_zero hnp_inf
  -- Show `exp(-D₃ * (log n) ^ 2) ≤ 1 / 4` and `n * exp(-D₃ * √n) ≤ 1 / 4` eventually.
  let N_wit : ℕ := max 4 (max ⌈Real.exp (2 / D₃ + 2)⌉₊ ⌈(216 / D₃ ^ 3) ^ 2 + 2⌉₊)
  have hev_wit : ∀ᶠ n : ℕ in atTop, N_wit ≤ n := eventually_ge_atTop N_wit
  refine ⟨D₁, hD₁, D₂, hD₂, D₃, hD₃, hp_zero, hnp_inf, ?_⟩
  filter_upwards [hev_main, hev_wit] with n hn_main hn_wit
  refine ⟨?_, hn_main⟩
  have hn4 : 4 ≤ n := (le_max_left _ _).trans hn_wit
  have hn2 : 2 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  -- First error term: `exp(-D₃ * (log n) ^ 2) ≤ 1 / 4` since `D₃ * (log n) ^ 2 ≥ 2` and
  -- `4 ≤ exp 2`.
  have herr1 : Real.exp (-D₃ * (Real.log (n : ℝ)) ^ 2) ≤ 1 / 4 := by
    have hceil1 : ⌈Real.exp (2 / D₃ + 2)⌉₊ ≤ n :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hn_wit)
    have hexp_le : Real.exp (2 / D₃ + 2) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hceil1)
    have hlog_ge : 2 / D₃ + 2 ≤ Real.log (n : ℝ) := (Real.le_log_iff_exp_le hn_pos).mpr hexp_le
    have hD3_log2 : 2 ≤ D₃ * (Real.log (n : ℝ)) ^ 2 := by
      have hlog_ge1 : 1 ≤ Real.log (n : ℝ) := by linarith [div_pos (by norm_num : (0 : ℝ) < 2) hD₃]
      have hsq_ge : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
      have hm := mul_le_mul_of_nonneg_left (hlog_ge.trans hsq_ge) hD₃.le
      have hsimp : D₃ * (2 / D₃ + 2) = 2 + 2 * D₃ := by field_simp [hD₃.ne']
      linarith
    have hexp2_ge4 : (4 : ℝ) ≤ Real.exp 2 := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc
        (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        _ ≤ Real.exp 1 ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
        _ = Real.exp (2 * 1) := (Real.exp_nat_mul 1 2).symm
        _ = Real.exp 2 := by ring_nf
    have hexp_neg2 : Real.exp (-2 : ℝ) ≤ 1 / 4 := by
      have hm := mul_le_mul_of_nonneg_right hexp2_ge4 (Real.exp_pos (-2 : ℝ)).le
      rw [← Real.exp_add] at hm
      norm_num at hm
      linarith
    exact (Real.exp_le_exp.mpr (by linarith)).trans hexp_neg2
  -- Second error term: `n * exp(-D₃ * √n) ≤ 1 / 4` via `(D₃ * √n / 3) ^ 3 ≤ exp(D₃ * √n)`.
  have herr2 : (n : ℝ) * Real.exp (-D₃ * (n : ℝ) * (invSqrtProb n : ℝ)) ≤ 1 / 4 := by
    have hmul_eq : -D₃ * (n : ℝ) * (invSqrtProb n : ℝ) = -(D₃ * Real.sqrt (n : ℝ)) := by
      calc
        -D₃ * (n : ℝ) * (invSqrtProb n : ℝ) = -D₃ * ((n : ℝ) * (invSqrtProb n : ℝ)) := by ring
        _ = -D₃ * Real.sqrt (n : ℝ) := by rw [hnp_val hn2]
        _ = -(D₃ * Real.sqrt (n : ℝ)) := by ring
    rw [hmul_eq]
    have hceil2 : ⌈(216 / D₃ ^ 3) ^ 2 + 2⌉₊ ≤ n :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hn_wit)
    have hsq_ge : (216 / D₃ ^ 3) ^ 2 ≤ (n : ℝ) := by
      have h1 : (216 / D₃ ^ 3) ^ 2 + 2 ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hceil2)
      linarith
    have hsqrt_ge : 216 / D₃ ^ 3 ≤ Real.sqrt (n : ℝ) := Real.le_sqrt_of_sq_le hsq_ge
    set x : ℝ := D₃ * Real.sqrt (n : ℝ)
    have hx_nn : 0 ≤ x := by positivity
    have hcube_le_exp : (x / 3) ^ 3 ≤ Real.exp x := by
      have h1 : x / 3 ≤ Real.exp (x / 3) := by linarith [Real.add_one_le_exp (x / 3)]
      calc
        (x / 3) ^ 3 ≤ Real.exp (x / 3) ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
        _ = Real.exp (3 * (x / 3)) := (Real.exp_nat_mul (x / 3) 3).symm
        _ = Real.exp x := by ring_nf
    have h4n_le_cube : 4 * (n : ℝ) ≤ (x / 3) ^ 3 := by
      have hsq_n : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
      have hm := mul_le_mul_of_nonneg_left hsqrt_ge (by positivity : 0 ≤ D₃ ^ 3 * (n : ℝ))
      have hsimp : D₃ ^ 3 * (n : ℝ) * (216 / D₃ ^ 3) = 216 * (n : ℝ) := by
        field_simp [hD₃.ne']
      have hrhs : D₃ ^ 3 * (n : ℝ) * Real.sqrt (n : ℝ) = 27 * (x / 3) ^ 3 := by
        calc
          D₃ ^ 3 * (n : ℝ) * Real.sqrt (n : ℝ)
            = D₃ ^ 3 * (Real.sqrt (n : ℝ) ^ 2) * Real.sqrt (n : ℝ) := by rw [hsq_n]
          _ = 27 * (x / 3) ^ 3 := by
            dsimp only [x]
            ring
      linarith
    have hprod := mul_le_mul_of_nonneg_right (h4n_le_cube.trans hcube_le_exp)
      (Real.exp_pos (-x)).le
    have hcancel : Real.exp x * Real.exp (-x) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [hcancel] at hprod
    linarith
  linarith

end MainTheorem2

end Papers.arxiv_2311_11733

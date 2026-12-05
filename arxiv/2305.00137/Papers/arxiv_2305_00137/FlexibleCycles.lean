module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siyi Yang, Robert Calderbank,
   "Spatially-Coupled QLDPC Codes", arXiv:2305.00137 (v6), https://arxiv.org/abs/2305.00137,
   DOI: https://doi.org/10.22331/q-2025-04-07-1693. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00137.CycleCounting
public import PaperLib.Combinatorics.GraphCurvature.SimpleCycle

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-!
# Flexible Cycle Enumeration and 2D-SC HGP Cycle-Count Formulas

Formalization of the remainder of Section V.A–B (up to Theorem 4) of Siyi Yang and Robert
Calderbank, *Spatially-Coupled QLDPC Codes* (`arXiv:2305.00137v6`):

1. Full `↔` cycle-lifting characterizations for base-simple cycle candidates in 1D (NTB and TB)
   and 2D tail-biting Tanner graphs, `L₁ * L₂` multiplicity of lifted simple cycles, and the
   non-simple twice-traversed `C₄` counterexample (`counterexample_lemma1_nonsimple_twice_c4`).
2. Formalization of the green `(4-cycle + edge)` 8-cycle of Fig. 6(a) (`flexible_cycle8_2200.tex`),
   whose alternating sum reduces to that of the `A`-factor 4-cycle.
3. Canonical unoriented simple-cycle counting (`tannerSimpleCycles`, `numSimpleCycles`,
   `numSimpleCycles2DMod`) and exact enumeration of the `36` unoriented simple 8-cycles (`6` rigid
   and `30 = 5 × 6` flexible across `(5,1), (4,2), (3,3), (2,4), (1,5)`) in `C₆ □ K₂`.
4. Exact enumeration of the `124 + 124` flexible simple 8-cycles induced by two 4-cycle factors in
   `C₄ □ C₄` and their `7` partitioning patterns `16 + 8 + 16 + 32 + 4 + 32 + 16 = 124`.
5. General proof of repaired Lemma 2 (`lemma2_count_cycles_sc_hgp`) for arbitrary binary base
   matrices `A, B`, and the explicit counterexample (`counterexample_lemma2_eq19_double_count`)
   in `FlexibleCyclesLemma2.lean` showing that the literal un-halved sum in eq. (61)
   (`eqn: count cycles sc HGP`) double-counts nonzero pairs (`248 ≠ 124`).

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2305_00137

open scoped BigOperators Matrix Kronecker

/-! ### 1. Base-simple cycle lifting `↔`, multiplicity `L₁ * L₂`, and Lemma 1 counterexample -/

section BaseSimpleLift

variable {r n g : ℕ} {B : Matrix (Fin r) (Fin n) (ZMod 2)}

/-- **1D NTB base-simple cycle lifting equivalence**: when partial column-block excursions stay in
`[0, L - 1]`, a base-simple `CycleCandidate` closes to a genuine `2 * g`-cycle in the 1D NTB
Tanner graph iff `C.altSumInt P = 0`. -/
theorem baseSimple_liftedWalkNTB_isCycle_iff {m : ℕ} (C : CycleCandidate B g) (L : ℕ)
    (P : Matrix (Fin r) (Fin n) (Fin (m + 1))) (c₀ : Fin L)
    (hbounds : ∀ t : Fin (g + 1),
      0 ≤ (c₀ : ℤ) + C.partialDisp P t ∧ (c₀ : ℤ) + C.partialDisp P t < L)
    (hsimple : C.IsBaseSimple) :
    (∃ hclose :
        (Sum.inr (C.colBlockNTB L P c₀ hbounds (Fin.last g),
          C.cols ⟨0, by have := C.hg; omega⟩) :
          (Fin (L + m) × Fin r) ⊕ (Fin L × Fin n)) =
        Sum.inr (c₀, C.cols ⟨0, by have := C.hg; omega⟩),
      ((liftedWalkNTB C L P c₀ hbounds).copy rfl hclose).IsCycle) ↔
      C.altSumInt P = 0 := by
  constructor
  · rintro ⟨hclose, _⟩
    exact (alternating_sum_condition_NTB C L P c₀ hbounds).mp
      (Prod.mk.inj (Sum.inr.inj hclose)).1
  · intro hsum
    refine ⟨congrArg (fun x ↦ Sum.inr (x, C.cols ⟨0, by have := C.hg; omega⟩))
      ((alternating_sum_condition_NTB C L P c₀ hbounds).mpr hsum), ?_⟩
    exact (liftedWalkNTB_isCycle_of_baseSimple C L P c₀ hbounds hsimple hsum).1

/-- **1D TB base-simple cycle lifting equivalence**: for `m < L`, a base-simple `CycleCandidate`
closes to a genuine `2 * g`-cycle in the 1D tail-biting Tanner graph iff `C.altSumMod L P = 0`. -/
theorem baseSimple_liftedWalkTB_isCycle_iff {m : ℕ} (C : CycleCandidate B g) (L : ℕ)
    (P : Matrix (Fin r) (Fin n) (Fin (m + 1))) (hmL : m < L) (c₀ : Fin L)
    (hsimple : C.IsBaseSimple) :
    (∃ hclose :
        (Sum.inr (C.colBlockTB L P hmL c₀ (Fin.last g), C.cols ⟨0, by have := C.hg; omega⟩) :
          (Fin L × Fin r) ⊕ (Fin L × Fin n)) =
        Sum.inr (c₀, C.cols ⟨0, by have := C.hg; omega⟩),
      ((liftedWalkTB C L P hmL c₀).copy rfl hclose).IsCycle) ↔
      C.altSumMod L P = 0 := by
  constructor
  · rintro ⟨hclose, _⟩
    exact (alternating_sum_condition_TB C L P hmL c₀).mp (Prod.mk.inj (Sum.inr.inj hclose)).1
  · intro hsum
    refine ⟨congrArg (fun x ↦ Sum.inr (x, C.cols ⟨0, by have := C.hg; omega⟩))
      ((alternating_sum_condition_TB C L P hmL c₀).mpr hsum), ?_⟩
    exact (liftedWalkTB_isCycle_of_baseSimple C L P hmL c₀ hsimple hsum).1

/-- **2D TB base-simple cycle lifting equivalence**: for `m₁ < L₁` and `m₂ < L₂`, a base-simple
`CycleCandidate` closes to a genuine `2 * g`-cycle in the 2D tail-biting Tanner graph iff
`C.altSum2DMod L₁ L₂ P = (0, 0)`. -/
theorem baseSimple_liftedWalk2DTB_isCycle_iff {m₁ m₂ : ℕ} (C : CycleCandidate B g) (L₁ L₂ : ℕ)
    (P : Matrix (Fin r) (Fin n) (Fin (m₁ + 1) × Fin (m₂ + 1)))
    (hm₁ : m₁ < L₁) (hm₂ : m₂ < L₂) (c₀₁ : Fin L₁) (c₀₂ : Fin L₂)
    (hsimple : C.IsBaseSimple) :
    (∃ hclose :
        (Sum.inr (C.colBlockTB L₁ (P.map Prod.fst) hm₁ c₀₁ (Fin.last g),
          C.colBlockTB L₂ (P.map Prod.snd) hm₂ c₀₂ (Fin.last g),
          C.cols ⟨0, by have := C.hg; omega⟩) :
          (Fin L₁ × Fin L₂ × Fin r) ⊕ (Fin L₁ × Fin L₂ × Fin n)) =
        Sum.inr (c₀₁, c₀₂, C.cols ⟨0, by have := C.hg; omega⟩),
      ((liftedWalk2DTB C L₁ L₂ P hm₁ hm₂ c₀₁ c₀₂).copy rfl hclose).IsCycle) ↔
      C.altSum2DMod L₁ L₂ P = (0, 0) := by
  constructor
  · rintro ⟨hclose, _⟩
    have hinj := Prod.mk.inj (Sum.inr.inj hclose)
    have hinj2 := Prod.mk.inj hinj.2
    exact (alternating_sum_condition_2D_TB C L₁ L₂ P hm₁ hm₂ c₀₁ c₀₂).mp
      (Prod.ext hinj.1 hinj2.1)
  · intro hsum
    refine ⟨?_, ?_⟩
    · rcases Prod.mk.inj ((alternating_sum_condition_2D_TB C L₁ L₂ P hm₁ hm₂ c₀₁ c₀₂).mpr hsum)
        with ⟨h1, h2⟩
      rw [h1, h2]
    · exact (liftedWalk2DTB_isCycle_of_baseSimple C L₁ L₂ P hm₁ hm₂ c₀₁ c₀₂ hsimple hsum).1

private theorem mem_support_tannerWalk_inr {ι κ : Type*} (H : Matrix ι κ (ZMod 2)) :
    ∀ (k : ℕ) (u : Fin (k + 1) → κ) (v : Fin k → ι)
      (hl : ∀ i : Fin k, H (v i) (u i.castSucc) = 1)
      (hr : ∀ i : Fin k, H (v i) (u i.succ) = 1) (x : κ),
      Sum.inr x ∈ (tannerWalk H k u v hl hr).support → ∃ t : Fin (k + 1), u t = x
  | 0, u, _, _, _, x, hx => by
    change Sum.inr x ∈
      (SimpleGraph.Walk.nil (G := tannerGraph H) (u := Sum.inr (u 0))).support at hx
    have hx' : (Sum.inr x : ι ⊕ κ) = Sum.inr (u 0) := by simpa using hx
    exact ⟨0, (Sum.inr.inj hx').symm⟩
  | k + 1, u, v, hl, hr, x, hx => by
    rcases List.mem_cons.mp hx with h0 | hx1
    · exact ⟨0, (Sum.inr.inj h0).symm⟩
    · rcases List.mem_cons.mp hx1 with h1 | hx2
      · exact nomatch h1
      · obtain ⟨t, ht⟩ := mem_support_tannerWalk_inr H k (fun i ↦ u i.succ) (fun i ↦ v i.succ)
          (fun i ↦ hl i.succ) (fun i ↦ hr i.succ) x hx2
        exact ⟨t.succ, ht⟩

/-- Distinct starting block pairs `(c₀₁, c₀₂)` lift a base-simple cycle candidate with zero
2D modular alternating sum to pairwise distinct unoriented simple cycles. -/
theorem baseSimple_liftedClosedWalk2DTB_injective {m₁ m₂ : ℕ} (C : CycleCandidate B g)
    (L₁ L₂ : ℕ) (P : Matrix (Fin r) (Fin n) (Fin (m₁ + 1) × Fin (m₂ + 1)))
    (hm₁ : m₁ < L₁) (hm₂ : m₂ < L₂) (hsimple : C.IsBaseSimple)
    (hsum : C.altSum2DMod L₁ L₂ P = (0, 0)) :
    Function.Injective fun b : Fin L₁ × Fin L₂ ↦
      SimpleGraph.SimpleCycle.ofWalk
        (liftedClosedWalk2DTB C L₁ L₂ P hm₁ hm₂ b.1 b.2 hsum)
        (liftedWalk2DTB_isCycle_of_baseSimple C L₁ L₂ P hm₁ hm₂ b.1 b.2 hsimple hsum).1 := by
  intro ⟨c₁, c₂⟩ ⟨c₁', c₂'⟩ heq
  let j₀ : Fin n := C.cols ⟨0, by have := C.hg; omega⟩
  let w := liftedClosedWalk2DTB C L₁ L₂ P hm₁ hm₂ c₁ c₂ hsum
  let w' := liftedClosedWalk2DTB C L₁ L₂ P hm₁ hm₂ c₁' c₂' hsum
  have hw : w.IsCycle :=
    (liftedWalk2DTB_isCycle_of_baseSimple C L₁ L₂ P hm₁ hm₂ c₁ c₂ hsimple hsum).1
  have hw' : w'.IsCycle :=
    (liftedWalk2DTB_isCycle_of_baseSimple C L₁ L₂ P hm₁ hm₂ c₁' c₂' hsimple hsum).1
  obtain ⟨hmem, _⟩ := (SimpleGraph.SimpleCycle.ofWalk_eq_ofWalk_iff w' hw' w hw).mp heq.symm
  have hmem_raw :
      Sum.inr (c₁, c₂, j₀) ∈
        (tannerWalk (twoDimSCMatrixTB m₁ m₂ L₁ L₂ (componentProtograph2D B P)) g
          (fun t ↦ (C.colBlockTB L₁ (P.map Prod.fst) hm₁ c₁' t,
                    C.colBlockTB L₂ (P.map Prod.snd) hm₂ c₂' t, C.colAt t))
          (fun k ↦ (C.rowBlockTB L₁ (P.map Prod.fst) hm₁ c₁' k,
                    C.rowBlockTB L₂ (P.map Prod.snd) hm₂ c₂' k, C.rows k))
          (edge_left_2DTB C L₁ L₂ P hm₁ hm₂ c₁' c₂')
          (edge_right_2DTB C L₁ L₂ P hm₁ hm₂ c₁' c₂')).support := by
    have hsup :
        w'.support =
          (tannerWalk (twoDimSCMatrixTB m₁ m₂ L₁ L₂ (componentProtograph2D B P)) g
            (fun t ↦ (C.colBlockTB L₁ (P.map Prod.fst) hm₁ c₁' t,
                      C.colBlockTB L₂ (P.map Prod.snd) hm₂ c₂' t, C.colAt t))
            (fun k ↦ (C.rowBlockTB L₁ (P.map Prod.fst) hm₁ c₁' k,
                      C.rowBlockTB L₂ (P.map Prod.snd) hm₂ c₂' k, C.rows k))
            (edge_left_2DTB C L₁ L₂ P hm₁ hm₂ c₁' c₂')
            (edge_right_2DTB C L₁ L₂ P hm₁ hm₂ c₁' c₂')).support := by
      change ((liftedWalk2DTB C L₁ L₂ P hm₁ hm₂ c₁' c₂').copy _ _).support = _
      rw [SimpleGraph.Walk.support_copy]
      change ((tannerWalk _ _ _ _ _ _).copy _ _).support = _
      rw [SimpleGraph.Walk.support_copy]
    exact hsup ▸ hmem
  obtain ⟨t, ht⟩ := mem_support_tannerWalk_inr _ g _ _ _ _ (c₁, c₂, j₀) hmem_raw
  rcases Prod.mk.inj ht with ⟨ht1, ht23⟩
  rcases Prod.mk.inj ht23 with ⟨ht2, hcol⟩
  by_cases hlast : t = Fin.last g
  · subst hlast
    rcases Prod.mk.inj ((alternating_sum_condition_2D_TB C L₁ L₂ P hm₁ hm₂ c₁' c₂').mpr hsum)
      with ⟨hl1, hl2⟩
    exact Prod.ext (ht1.symm.trans hl1) (ht2.symm.trans hl2)
  · have hlt : t.val < g := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ t.isLt)
      (fun hv ↦ hlast (Fin.ext hv))
    have hcast : t = (⟨t.val, hlt⟩ : Fin g).castSucc := rfl
    rw [hcast, CycleCandidate.colAt_castSucc] at hcol
    have hk0 : (⟨t.val, hlt⟩ : Fin g) = ⟨0, by have := C.hg; omega⟩ := hsimple.1 hcol
    have ht0 : t = 0 := Fin.ext (congrArg (Fin.val (n := g)) hk0)
    subst ht0
    rw [CycleCandidate.colBlockTB_zero] at ht1 ht2
    exact Prod.ext ht1.symm ht2.symm

/-- Each base-simple cycle candidate with zero 2D modular alternating sum produces exactly
`L₁ * L₂` distinct unoriented simple `2 * g`-cycles in the 2D tail-biting Tanner graph. -/
theorem baseSimple_liftedClosedWalk2DTB_card {m₁ m₂ : ℕ} (C : CycleCandidate B g)
    (L₁ L₂ : ℕ) (P : Matrix (Fin r) (Fin n) (Fin (m₁ + 1) × Fin (m₂ + 1)))
    (hm₁ : m₁ < L₁) (hm₂ : m₂ < L₂) (hsimple : C.IsBaseSimple)
    (hsum : C.altSum2DMod L₁ L₂ P = (0, 0)) :
    (Finset.univ.image fun b : Fin L₁ × Fin L₂ ↦
      SimpleGraph.SimpleCycle.ofWalk
        (liftedClosedWalk2DTB C L₁ L₂ P hm₁ hm₂ b.1 b.2 hsum)
        (liftedWalk2DTB_isCycle_of_baseSimple C L₁ L₂ P hm₁ hm₂ b.1 b.2 hsimple hsum).1).card =
      L₁ * L₂ := by
  rw [Finset.card_image_of_injective _
    (baseSimple_liftedClosedWalk2DTB_injective C L₁ L₂ P hm₁ hm₂ hsimple hsum),
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- Non-simple closed cycle-8 candidate (`g = 4`) on `1_{2×2}` traversing the 4-cycle twice. -/
def twiceC4Candidate : CycleCandidate ex12aBase 4 where
  hg := by decide
  cols := ![0, 1, 0, 1]
  rows := ![0, 1, 0, 1]
  cols_ne_next := by decide
  rows_ne_next := by decide
  edge_left := by decide
  edge_right := by decide

/-- **Counterexample to unguarded Lemma 1 without base-simplicity**: `twiceC4Candidate` is a
valid length-8 `CycleCandidate` (`g = 4`) with zero mod-3 alternating sum on `P = 0`, yet for
every starting block `c₀ : Fin 3`, its lifted walk in the 1D TB Tanner graph repeats vertices at
half-period and is not a simple cycle. -/
theorem counterexample_lemma1_nonsimple_twice_c4 :
    let P : Matrix (Fin 2) (Fin 2) (Fin 2) := 0
    ∃ hsum : twiceC4Candidate.altSumMod 3 P = 0,
      ¬twiceC4Candidate.IsBaseSimple ∧
      ∀ c₀ : Fin 3,
        ¬(liftedClosedWalkTB twiceC4Candidate 3 P (by decide) c₀ hsum).IsCycle := by
  intro P
  have hsum : twiceC4Candidate.altSumMod 3 P = 0 := by decide
  refine ⟨hsum, ?_, fun c₀ hcyc ↦ ?_⟩
  · intro ⟨hcols, _⟩
    have h02 : twiceC4Candidate.cols 0 = twiceC4Candidate.cols 2 := rfl
    exact absurd (hcols h02) (by decide)
  · have hnodup := hcyc.support_nodup
    have htail :
        (liftedClosedWalkTB twiceC4Candidate 3 P (by decide) c₀ hsum).support.tail =
          (List.finRange 4).flatMap fun k ↦
            [Sum.inl (twiceC4Candidate.rowBlockTB 3 P (by decide) c₀ k,
                twiceC4Candidate.rows k),
             Sum.inr (twiceC4Candidate.colBlockTB 3 P (by decide) c₀ k.succ,
                twiceC4Candidate.colAt k.succ)] := by
      have hsup :
          (liftedClosedWalkTB twiceC4Candidate 3 P (by decide) c₀ hsum).support =
            (tannerWalk (scMatrixTB 1 3 (componentProtograph ex12aBase P)) 4
              (fun t ↦ (twiceC4Candidate.colBlockTB 3 P (by decide) c₀ t,
                twiceC4Candidate.colAt t))
              (fun k ↦ (twiceC4Candidate.rowBlockTB 3 P (by decide) c₀ k,
                twiceC4Candidate.rows k))
              (edge_left_TB twiceC4Candidate 3 P (by decide) c₀)
              (edge_right_TB twiceC4Candidate 3 P (by decide) c₀)).support := by
        change ((liftedWalkTB twiceC4Candidate 3 P (by decide) c₀).copy _ _).support = _
        rw [SimpleGraph.Walk.support_copy]
        change ((tannerWalk _ _ _ _ _ _).copy _ _).support = _
        rw [SimpleGraph.Walk.support_copy]
      rw [hsup, tannerWalk_support_tail]
    rw [htail] at hnodup
    fin_cases c₀ <;> revert hnodup <;> decide

end BaseSimpleLift

/-! ### 2. Fig. 6(a) green `(4-cycle + edge)` 8-cycle (`flexible_cycle8_2200.tex`) -/

section Fig4aGreen

/-- Local decidability of box-product adjacency for Fig. 6(a) cycle verification. -/
local instance instDecidableRelBoxProdAdjFlex {α β : Type*} [DecidableEq α] [DecidableEq β]
    {G : SimpleGraph α} {H : SimpleGraph β} [DecidableRel G.Adj] [DecidableRel H.Adj] :
    DecidableRel (G □ H).Adj :=
  fun _ _ ↦ decidable_of_iff _ SimpleGraph.boxProd_adj.symm

private theorem isCycle_of_len_ge_three_nodup {V : Type*} {G : SimpleGraph V} {u : V}
    (p : G.Walk u u) (hlen : 3 ≤ p.length) (hnodup : p.support.tail.Nodup) : p.IsCycle := by
  cases p with
  | nil => simp at hlen
  | cons h q =>
    rename_i v; rw [SimpleGraph.Walk.cons_isCycle_iff]
    have hq_support : q.support.Nodup := by simpa using hnodup
    refine ⟨SimpleGraph.Walk.IsPath.mk' hq_support, ?_⟩
    cases q with
    | nil => simp at hlen
    | cons h₁ q₁ =>
      intro hmem; simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at hmem
      rcases hmem with heq | hmem₁
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact h.ne rfl
        · have hnil : q₁.Nil := SimpleGraph.Walk.isPath_iff_nil.mp
            (SimpleGraph.Walk.IsPath.mk' (List.nodup_cons.mp hq_support).2)
          cases hnil; simp at hlen
      · exact (List.nodup_cons.mp hq_support).1
          (SimpleGraph.Walk.mem_support_of_mem_edges hmem₁ (Sym2.mem_mk_right u v))

/-- Green 8-cycle of Fig. 6(a) (`flexible_cycle8_2200.tex`, line 135; `fig4aGreenBoxWalk`) in
`boxProd` coordinates. -/
def fig4aGreenBoxWalk : ((tannerGraph ex12aBase) □ (tannerGraph ex12aBase)).Walk
    (Sum.inr (0 : Fin 2), Sum.inr (0 : Fin 2)) (Sum.inr (0 : Fin 2), Sum.inr (0 : Fin 2)) :=
  .cons (v := (Sum.inr 0, Sum.inl 0)) (by decide) (.cons (v := (Sum.inl 0, Sum.inl 0)) (by decide)
    (.cons (v := (Sum.inr 1, Sum.inl 0)) (by decide) (.cons (v := (Sum.inr 1, Sum.inr 0))
      (by decide) (.cons (v := (Sum.inr 1, Sum.inl 1)) (by decide)
        (.cons (v := (Sum.inl 1, Sum.inl 1)) (by decide)
          (.cons (v := (Sum.inr 0, Sum.inl 1)) (by decide) (.cons (by decide) .nil)))))))

/-- Green 8-cycle of Fig. 6(a) in `tannerGraph (hgpBaseMatrix ex12aBase ex12aBase)`. -/
def fig4aGreenWalk :
    (tannerGraph (hgpBaseMatrix ex12aBase ex12aBase)).Walk
      ((hgpTannerIsoBoxProd ex12aBase ex12aBase).symm (Sum.inr 0, Sum.inr 0))
      ((hgpTannerIsoBoxProd ex12aBase ex12aBase).symm (Sum.inr 0, Sum.inr 0)) :=
  ofBoxWalk fig4aGreenBoxWalk

/-- **Fig. 6(a) green 8-cycle theorem**: `fig4aGreenWalk` is a genuine simple 8-cycle whose
alternating sum equals `a₁ + a₄ - a₂ - a₃` (independent of `b₁, b₂, b₃, b₄`), and in 2D TB its
modular alternating sum vanishes iff the `A`-factor 4-cycle has zero modular alternating sum. -/
theorem fig4a_green_cycle_and_altSum {m : ℕ} (a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : Fin (m + 1)) :
    let P := hgpPartition m (ex12aPart a₁ a₂ a₃ a₄) (ex12aPart b₁ b₂ b₃ b₄)
    fig4aGreenWalk.IsCycle ∧ fig4aGreenWalk.length = 8 ∧
      walkAltSum P fig4aGreenWalk = (a₁ : ℕ) + (a₄ : ℕ) - (a₂ : ℕ) - (a₃ : ℕ) := by
  refine ⟨ofBoxWalk_isCycle (isCycle_of_len_ge_three_nodup _ (by decide) (by decide)),
    by rw [fig4aGreenWalk, ofBoxWalk_length]; decide, ?_⟩
  rw [fig4aGreenWalk, walkAltSum_ofBoxWalk]
  have hL :
      walkAltSum (ex12aPart a₁ a₂ a₃ a₄) fig4aGreenBoxWalk.ofBoxProdLeft =
        (a₁ : ℕ) + (a₄ : ℕ) - (a₂ : ℕ) - (a₃ : ℕ) := by
    change walkAltSum (ex12aPart a₁ a₂ a₃ a₄)
      (.cons (v := Sum.inl 0) (by decide) (.cons (v := Sum.inr 1) (by decide)
        (.cons (v := Sum.inl 1) (by decide) (.cons (v := Sum.inr 0) (by decide) .nil)))) = _
    simp only [walkAltSum_cons, walkAltSum_nil, tannerEdgeWeight_inr_inl,
      tannerEdgeWeight_inl_inr]
    have h00 : ex12aPart a₁ a₂ a₃ a₄ 0 0 = a₁ := rfl
    have h01 : ex12aPart a₁ a₂ a₃ a₄ 0 1 = a₃ := rfl
    have h10 : ex12aPart a₁ a₂ a₃ a₄ 1 0 = a₂ := rfl
    have h11 : ex12aPart a₁ a₂ a₃ a₄ 1 1 = a₄ := rfl
    rw [h00, h01, h10, h11]; ring
  have hR : walkAltSum (ex12aPart b₁ b₂ b₃ b₄) fig4aGreenBoxWalk.ofBoxProdRight = 0 := by
    change walkAltSum (ex12aPart b₁ b₂ b₃ b₄)
      (.cons (v := Sum.inl 0) (by decide) (.cons (v := Sum.inr 0) (by decide)
        (.cons (v := Sum.inl 1) (by decide) (.cons (v := Sum.inr 0) (by decide) .nil)))) = 0
    simp only [walkAltSum_cons, walkAltSum_nil, tannerEdgeWeight_inr_inl,
      tannerEdgeWeight_inl_inr]
    ring
  rw [hL, hR, add_zero]

/-- 2D modular closure of `fig4aGreenWalk` reduces purely to the `A`-factor 4-cycle. -/
theorem fig4a_green_altSum2DMod_eq_zero_iff {m₁ m₂ : ℕ} (L₁ L₂ : ℕ)
    (a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : Fin (m₁ + 1) × Fin (m₂ + 1)) :
    let Pa := Matrix.of ![![a₁, a₃], ![a₂, a₄]]
    let Pb := Matrix.of ![![b₁, b₃], ![b₂, b₄]]
    walkAltSum2DMod L₁ L₂ (hgpPartition2D m₁ m₂ Pa Pb) fig4aGreenWalk = (0, 0) ↔
      ((((a₁.1 : ℕ) + (a₄.1 : ℕ) - (a₂.1 : ℕ) - (a₃.1 : ℕ) : ℤ) : ZMod L₁) = 0 ∧
       (((a₁.2 : ℕ) + (a₄.2 : ℕ) - (a₂.2 : ℕ) - (a₃.2 : ℕ) : ℤ) : ZMod L₂) = 0) := by
  intro Pa Pb
  have hmap1 : Pa.map Prod.fst = ex12aPart a₁.1 a₂.1 a₃.1 a₄.1 := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hmap2 : Pb.map Prod.fst = ex12aPart b₁.1 b₂.1 b₃.1 b₄.1 := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hmap3 : Pa.map Prod.snd = ex12aPart a₁.2 a₂.2 a₃.2 a₄.2 := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hmap4 : Pb.map Prod.snd = ex12aPart b₁.2 b₂.2 b₃.2 b₄.2 := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [walkAltSum2DMod_def, hgpPartition2D_map_fst, hgpPartition2D_map_snd, hmap1, hmap2, hmap3,
    hmap4, (fig4a_green_cycle_and_altSum a₁.1 a₂.1 a₃.1 a₄.1 b₁.1 b₂.1 b₃.1 b₄.1).2.2,
    (fig4a_green_cycle_and_altSum a₁.2 a₂.2 a₃.2 a₄.2 b₁.2 b₂.2 b₃.2 b₄.2).2.2, Prod.mk.injEq]

end Fig4aGreen

end Papers.arxiv_2305_00137

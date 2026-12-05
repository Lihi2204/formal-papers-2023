module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leslie Ann Goldberg, Marc Roth,
   "Parameterised and Fine-grained Subgraph Counting, modulo $2$", arXiv:2301.01696,
   https://arxiv.org/abs/2301.01696, DOI: https://doi.org/10.1007/s00453-023-01178-0. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01696.HereditaryBiclique
public import Papers.arxiv_2301_01696.HereditaryP2W1
public import Papers.arxiv_2301_01696.HereditaryTriW1
public import Papers.arxiv_2301_01696.MatchingSplit
public import Papers.arxiv_2301_01696.ParityW1

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Computability.Primrec.List
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3: Dichotomy for Hereditary Graph Classes (`thm:main_hereditary`)

This module completes Section 3 of Goldberg and Roth (`arXiv:2301.01696`):

1. **Cliques (`cliqueClass ⊆ ℋ`)**: `parityW1Hard_paritySub_cliques` (`⊕W[1]`-hardness via 1-query
   reduction from `ParityClique`) and `rETH_not_solvableInSubPolyExpTime_paritySub_of_cliques`.
2. **Bicliques (`bicliqueClass ⊆ ℋ`, `lem:cliques_and_bicliques`)**: vertex-colour mod-2
   inclusion–exclusion on `bicliqueHost k G`, isolating vertex-rainbow copies of `K_{k, k}` (which
   biject 1-to-1 with `ColHom (K_{k, k}, id) (bicliqueHost k G)` and hence with `k`-cliques in `G`),
   yielding BOTH `parityW1Hard_paritySub_bicliques` and
   `rETH_not_solvableInSubPolyExpTime_paritySub_bicliques`.
3. **Main Theorem 1 (`thm_main_hereditary`)**: for any hereditary class of graphs `ℋ`:
   - If `IsMatchingSplittable ℋ`, then `ParitySub ℋ` is in `P` (hence in `FPT`).
   - Otherwise, `ParitySub ℋ` is `⊕W[1]`-complete AND, assuming `rETH`, cannot be solved in time
     `f(|H|) · |G|^{o(|V(H)| / log |V(H)|)}`.
-/

public section

namespace Papers.arxiv_2301_01696

open Cslib Cslib.Complexity Turing.MultiTapeTM

/-! ### 1. Sub-Poly-Exp implies Sub-Log-Exp Lower Bound -/

section SubLogFromSubPoly

/-- Any lower bound ruling out `f(p(x)) · (|G| + 2)^{o(μ(x))}` also rules out
`f(p(x)) · (|G| + 2)^{o(μ(x) / log μ(x))}` since `μ(x) / max 1 (log μ(x)) ≤ μ(x)`. -/
theorem not_solvableInSubLogExpTime_of_not_solvableInSubPolyExpTime
    {α : Type} {enc : α ↪ List Bool} {A : Set α} {param μ size : α → ℕ}
    (h : ¬SolvableInSubPolyExpTime enc A param μ size) :
    ¬SolvableInSubLogExpTime enc A param μ size := by
  rintro ⟨f, hlog⟩
  apply h
  refine ⟨f, fun ε hε => ?_⟩
  refine (hlog ε hε).mono 1 (fun x => ?_) (fun x => by positivity)
  have h1 : (1 : ℝ) ≤ max 1 (Real.log (μ x : ℝ)) := le_max_left _ _
  have hdiv : (μ x : ℝ) / max 1 (Real.log (μ x : ℝ)) ≤ (μ x : ℝ) :=
    div_le_self (Nat.cast_nonneg _) h1
  have hexp : ε * ((μ x : ℝ) / max 1 (Real.log (μ x : ℝ))) ≤ ε * (μ x : ℝ) :=
    mul_le_mul_of_nonneg_left hdiv hε.le
  have hrpow : ((size x + 2 : ℕ) : ℝ) ^ (ε * ((μ x : ℝ) / max 1 (Real.log (μ x : ℝ)))) ≤
      ((size x + 2 : ℕ) : ℝ) ^ (ε * (μ x : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by
      have : (2 : ℕ) ≤ size x + 2 := by omega
      have h2R : (2 : ℝ) ≤ ((size x + 2 : ℕ) : ℝ) := by exact_mod_cast this
      linarith) hexp
  have hmul : (f (param x) : ℝ) *
      ((size x + 2 : ℕ) : ℝ) ^ (ε * ((μ x : ℝ) / max 1 (Real.log (μ x : ℝ)))) ≤
      (f (param x) : ℝ) * ((size x + 2 : ℕ) : ℝ) ^ (ε * (μ x : ℝ)) :=
    mul_le_mul_of_nonneg_left hrpow (Nat.cast_nonneg _)
  push_cast at hmul ⊢
  linarith

end SubLogFromSubPoly

/-! ### 2. Clique Case (`cliqueClass ⊆ ℋ`) -/

section CliqueCase

/-- Local transparent `k`-clique graph on `{0, ..., k - 1}` used for polynomial-time encoding. -/
private def cliqueGraph (k : ℕ) : Graph where
  vertices := List.range k
  edges := (List.range k).flatMap fun i => (List.range k).filterMap fun j =>
    if i < j then some (i, j) else none

private def cliqueGraph_induced_iso (k : ℕ) :
    (cliqueGraph k).induced ≃g (⊤ : SimpleGraph (Fin k)) where
  toFun v := ⟨v.1, List.mem_range.mp v.2⟩
  invFun i := ⟨i.1, List.mem_range.mpr i.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Fin.ext rfl
  map_rel_iff' := by
    intro a b
    have ha : a.1 < k := List.mem_range.mp a.2
    have hb : b.1 < k := List.mem_range.mp b.2
    have hiff : (cliqueGraph k).toSimpleGraph.Adj a.1 b.1 ↔ a.1 ≠ b.1 := by
      unfold cliqueGraph Graph.toSimpleGraph
      simp only [SimpleGraph.fromRel_adj, List.mem_flatMap, List.mem_range, List.mem_filterMap]
      constructor
      · exact fun h => h.1
      · intro hne
        refine ⟨hne, ?_⟩
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨a.1, ha, b.1, hb, by simp [hlt]⟩
        · exact Or.inr ⟨b.1, hb, a.1, ha, by simp [hgt]⟩
    change (⟨a.1, ha⟩ : Fin k) ≠ ⟨b.1, hb⟩ ↔ (cliqueGraph k).toSimpleGraph.Adj a.1 b.1
    rw [hiff, ne_eq, Fin.mk.injEq]

private theorem cliqueGraph_mem_cliqueClass (k : ℕ) : cliqueGraph k ∈ cliqueClass :=
  ⟨k, ⟨(cliqueGraph_induced_iso k).trans (completeGraph_induced_iso k).symm⟩⟩

private theorem computableInPolyTime_cliqueGraph :
    ComputableInPolyTime cliqueGraph encUnary encGraph := by
  unfold cliqueGraph
  have hverts := computableInPolyTime_range_nat
  have hedges : ComputableInPolyTime
      (fun k : ℕ => (List.range k).flatMap fun i => (List.range k).filterMap fun j =>
        if i < j then some (i, j) else none)
      encUnary (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput ComputableInPolyTime.range ?_
    let encA := encPair encUnary encUnary
    have hkA := ComputableInPolyTime.fst encUnary encUnary
    have hiA := ComputableInPolyTime.snd encUnary encUnary
    have hfilt : ComputableInPolyTime
        (fun a : ℕ × ℕ => (List.range a.1).filter fun j => decide (a.2 < j))
        encA (encList encUnary) := by
      refine ComputableInPolyTime.filterWithInput (ComputableInPolyTime.range.comp hkA) ?_
      have hiB := ComputableInPolyTime.unary_to_binary.comp
        (hiA.comp (ComputableInPolyTime.fst encA encUnary))
      have hjB := ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.snd encA encUnary)
      exact ComputableInPolyTime.binary_lt' hiB hjB
    have hmap : ComputableInPolyTime
        (fun a : ℕ × ℕ =>
          ((List.range a.1).filter fun j => decide (a.2 < j)).map fun j => (a.2, j))
        encA (encList (encPair encNat encNat)) := by
      refine ComputableInPolyTime.mapWithInput hfilt ?_
      have hiB := ComputableInPolyTime.unary_to_binary.comp
        (hiA.comp (ComputableInPolyTime.fst encA encUnary))
      have hjB := ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.snd encA encUnary)
      exact hiB.prod hjB
    refine ComputableInPolyTime.of_enc_eq hmap fun ⟨k, i⟩ =>
      congrArg (encList (encPair encNat encNat)) ?_
    have hgen : ∀ (l : List ℕ),
        (l.filterMap fun j => if i < j then some (i, j) else none) =
        ((l.filter fun j => decide (i < j)).map fun j => (i, j)) := by
      intro l
      induction l with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.filter_cons, List.filterMap_cons]
        by_cases h : i < x <;> simp [h, ih]
    exact hgen (List.range k)
  exact encGraph_mk_polyTime hverts hedges

private theorem graphSize_cliqueGraph_le (k : ℕ) : graphSize (cliqueGraph k) ≤ k + k * k := by
  simp only [graphSize_def]
  have hv : (cliqueGraph k).distinctVertices.length = k := by
    rw [Graph.length_distinctVertices, cliqueGraph, List.toFinset_card_of_nodup List.nodup_range,
      List.length_range]
  have he : (cliqueGraph k).edgeList.length ≤ k * k := by
    have hnd : (cliqueGraph k).edgeList.Nodup :=
      (cliqueGraph k).pairwise_edgeList.imp fun h => h.1.symm
    have hsub : (cliqueGraph k).edgeList.toFinset ⊆ Finset.range k ×ˢ Finset.range k := by
      intro e he
      have hm := (cliqueGraph k).of_mem_edgeList (List.mem_toFinset.mp he)
      simp only [Finset.mem_product, Finset.mem_range, cliqueGraph, List.mem_range] at hm ⊢
      exact ⟨hm.2.2.1, hm.2.2.2⟩
    have hcard := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hnd, Finset.card_product, Finset.card_range] at hcard
    exact hcard
  omega

/-- If `cliqueClass ⊆ ℋ`, then `ParitySub ℋ` is `⊕W[1]`-hard. -/
theorem parityW1Hard_paritySub_cliques {ℋ : Set Graph} (hCli : cliqueClass ⊆ ℋ) :
    ParityW1Hard (encSubInstanceOn ℋ) (paramSub ℋ) (ParitySub ℋ) := by
  let queries (p : CliqueInstance × ℕ) : List (SubInstanceOn ℋ) :=
    [⟨⟨cliqueGraph (min p.1.m p.2), p.1.graph⟩, hCli (cliqueGraph_mem_cliqueClass _)⟩]
  have hq_poly : ComputableInPolyTime queries
      (encPair encCliqueInstance encUnary) (encList (encSubInstanceOn ℋ)) := by
    let encP := encPair encCliqueInstance encUnary
    have hcli := ComputableInPolyTime.fst encCliqueInstance encUnary
    have hpad := ComputableInPolyTime.snd encCliqueInstance encUnary
    have hm := encCliqueInstance_m_polyTime hcli
    have hG := encCliqueInstance_graph_polyTime hcli
    have hm_unary : ComputableInPolyTime
        (fun p : CliqueInstance × ℕ => min p.1.m p.2) encP encUnary := by
      have hfilt : ComputableInPolyTime
          (fun p : CliqueInstance × ℕ => (List.range p.2).filter fun i => decide (i < p.1.m))
          encP (encList encUnary) := by
        refine ComputableInPolyTime.filterWithInput (ComputableInPolyTime.range.comp hpad) ?_
        exact ComputableInPolyTime.binary_lt'
          (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd encP encUnary))
          (hm.comp (ComputableInPolyTime.fst encP encUnary))
      have hlen := (ComputableInPolyTime.length (enc := encUnary)).comp hfilt
      refine ComputableInPolyTime.of_enc_eq hlen fun p => congrArg encUnary ?_
      have hgen : ∀ r, ((List.range r).filter fun i => decide (i < p.1.m)) =
          List.range (min r p.1.m) := by
        intro r
        induction r with
        | zero => simp
        | succ s ih =>
          rw [List.range_succ, List.filter_append, ih, List.filter_cons, List.filter_nil]
          by_cases h : s < p.1.m
          · have h1 : min s p.1.m = s := by omega
            simp [h, h1, List.range_succ]
          · have h1 : min s p.1.m = p.1.m := by omega
            have h2 : min (s + 1) p.1.m = p.1.m := by omega
            simp [h, h1, h2]
      change min p.1.m p.2 = ((List.range p.2).filter fun i => decide (i < p.1.m)).length
      rw [hgen p.2, List.length_range, Nat.min_comm]
    have hraw := ComputableInPolyTime.cons'
      (encSubInstance_mk_polyTime (computableInPolyTime_cliqueGraph.comp hm_unary) hG)
      (ComputableInPolyTime.const [])
    exact ComputableInPolyTime.of_enc_eq hraw fun _ => rfl
  have hred : FPTQueryListReduction encCliqueInstance (encSubInstanceOn ℋ)
      CliqueInstance.m (paramSub ℋ) ParityClique (ParitySub ℋ) :=
    FPTQueryListReduction.of_xor queries id (fun k => k + k * k)
      (isComputable_id encNat)
      (isComputable_nat_of_computable
        (Primrec.nat_add.comp Primrec.id (Primrec.nat_mul.comp Primrec.id Primrec.id)).to_comp)
      hq_poly
      (fun x pad hpad => by
        have hmin : min x.m pad = x.m := Nat.min_eq_left hpad
        simp only [queries, hmin, List.countP_singleton]
        by_cases hm : (⟨⟨cliqueGraph x.m, x.graph⟩, hCli (cliqueGraph_mem_cliqueClass _)⟩ :
            SubInstanceOn ℋ) ∈ ParitySub ℋ
        · simp only [hm, decide_true, ↓reduceIte, odd_one, true_iff]
          change Odd (subgraphCount (cliqueGraph x.m).induced x.graph.induced) at hm
          change Odd (subgraphCount (⊤ : SimpleGraph (Fin x.m)) x.graph.induced)
          rwa [subgraphCount_congr_left (cliqueGraph_induced_iso x.m)] at hm
        · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.not_odd_zero, false_iff]
          intro hx
          apply hm
          change Odd (subgraphCount (cliqueGraph x.m).induced x.graph.induced)
          rw [subgraphCount_congr_left (cliqueGraph_induced_iso x.m)]
          exact hx)
      (fun x pad hpad b hb => by
        simp only [queries, List.mem_singleton] at hb
        subst hb
        have hmin : min x.m pad = x.m := Nat.min_eq_left hpad
        change graphSize (cliqueGraph (min x.m pad)) ≤ x.m + x.m * x.m
        rw [hmin]
        exact graphSize_cliqueGraph_le x.m)
  exact hred.toFPTTuringReducible

end CliqueCase


/-! ### 5. Main Theorem 1: Dichotomy for Hereditary Graph Classes (`thm:main_hereditary`) -/

section MainTheorem1

/-- **Main Theorem 1 (`thm:main_hereditary`) — Tractable Branch**:
if `ℋ` is matching-splittable, then `⊕Sub(ℋ)` is solvable in polynomial time (hence in `FPT`). -/
theorem thm_main_hereditary_tractable {ℋ : Set Graph} (hMS : IsMatchingSplittable ℋ) :
    ParitySub ℋ ∈ P (encSubInstanceOn ℋ) ∧
      ParitySub ℋ ∈ FPT (encSubInstanceOn ℋ) (paramSub ℋ) :=
  ⟨isMatchingSplittable_mem_P hMS, isMatchingSplittable_mem_FPT hMS⟩

/-- **Main Theorem 1 (`thm:main_hereditary`) — Intractable Branch**:
if `ℋ` is a hereditary graph class that is NOT matching-splittable, then:
1. `⊕Sub(ℋ)` is `⊕W[1]`-complete (`ParityW1Complete`), and
2. Assuming `rETH`, `⊕Sub(ℋ)` cannot be solved in time
   `f(|H|) · |G|^{o(|V(H)| / log |V(H)|)}` (`¬SolvableInSubLogExpTime`). -/
theorem thm_main_hereditary_intractable {ℋ : Set Graph} (hHer : IsHereditary ℋ)
    (hNotMS : ¬IsMatchingSplittable ℋ) :
    ParityW1Complete (encSubInstanceOn ℋ) (paramSub ℋ) (ParitySub ℋ) ∧
      (rETH → ¬SolvableInSubLogExpTime (encSubInstanceOn ℋ) (ParitySub ℋ)
        (paramSub ℋ) (fun x => x.1.pattern.distinctVertices.length)
        (fun x => graphSize x.1.host)) := by
  have hmem := paritySub_in_parityW1 ℋ
  rcases matchsplit_characterisation hHer hNotMS with hCli | hBic | hP2 | hTri
  · refine ⟨⟨parityW1Hard_paritySub_cliques hCli, hmem⟩, fun hrETH => ?_⟩
    exact not_solvableInSubLogExpTime_of_not_solvableInSubPolyExpTime
      (rETH_not_solvableInSubPolyExpTime_paritySub_of_cliques
        (fun r _ => hCli (completeGraph_mem_cliqueClass r)) hrETH)
  · refine ⟨⟨parityW1Hard_paritySub_bicliques hBic, hmem⟩, fun hrETH => ?_⟩
    exact not_solvableInSubLogExpTime_of_not_solvableInSubPolyExpTime
      (rETH_not_solvableInSubPolyExpTime_paritySub_bicliques hBic hrETH)
  · exact ⟨⟨parityW1Hard_paritySub_p2Packings hP2, hmem⟩,
      fun hrETH => rETH_not_solvableInSubLogExpTime_paritySub_p2Packings hP2 hrETH⟩
  · exact ⟨⟨parityW1Hard_paritySub_trianglePackings hTri, hmem⟩,
      fun hrETH => rETH_not_solvableInSubLogExpTime_paritySub_trianglePackings hTri hrETH⟩

/-- **Main Theorem 1 (`thm:main_hereditary`) — Full Dichotomy**:
for every hereditary class of graphs `ℋ`:
- if `IsMatchingSplittable ℋ`, then `⊕Sub(ℋ) ∈ P` (hence `∈ FPT`);
- otherwise, `⊕Sub(ℋ)` is `⊕W[1]`-complete and, assuming `rETH`, cannot be solved in time
  `f(|H|) · |G|^{o(|V(H)| / log |V(H)|)}`. -/
theorem thm_main_hereditary {ℋ : Set Graph} (hHer : IsHereditary ℋ) :
    (IsMatchingSplittable ℋ →
      ParitySub ℋ ∈ P (encSubInstanceOn ℋ) ∧
        ParitySub ℋ ∈ FPT (encSubInstanceOn ℋ) (paramSub ℋ)) ∧
    (¬IsMatchingSplittable ℋ →
      ParityW1Complete (encSubInstanceOn ℋ) (paramSub ℋ) (ParitySub ℋ) ∧
        (rETH → ¬SolvableInSubLogExpTime (encSubInstanceOn ℋ) (ParitySub ℋ)
          (paramSub ℋ) (fun x => x.1.pattern.distinctVertices.length)
          (fun x => graphSize x.1.host))) :=
  ⟨thm_main_hereditary_tractable, thm_main_hereditary_intractable hHer⟩

end MainTheorem1

end Papers.arxiv_2301_01696

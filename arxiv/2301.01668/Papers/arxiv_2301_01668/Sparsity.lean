module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hexiang Huang and Qing Xiang, "Construction
   of storage codes of rate approaching one on triangle-free graphs", arXiv:2301.01668v1,
   https://arxiv.org/abs/2301.01668v1. Original paper copyright (c) 2023 Hexiang Huang and Qing
   Xiang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical definitions, theorems, and proofs translated and formalized in
   Lean 4; no endorsement by the original authors or licensors is implied. See
   Papers/arxiv-2301.01668/README.md.
-/

public import Papers.arxiv_2301_01668.GenHamming
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Sparsity of the Generalized Hamming Cayley Graphs (`arxiv-2301.01668`)

Formalizes the cardinality, Cayley generation, connectedness, regularity, exact edge count,
asymptotic sparsity, and edge-count / leading-coefficient discrepancy analyses in Section 2
("The Sparsity of the Constructed Graphs", lines 365–391) of Hexiang Huang and Qing Xiang,
*Construction of storage codes of rate approaching one on triangle-free graphs*
(`arXiv:2301.01668`).

## Main declarations

* `Papers.«arxiv-2301.01668».card_genHammingSetWith`,
  `Papers.«arxiv-2301.01668».card_genHammingSet`,
  `Papers.«arxiv-2301.01668».odd_card_genHammingSet`,
  `Papers.«arxiv-2301.01668».addSubgroup_closure_genHammingSet_eq_top`: exact generator cardinality
  `|S_{r,k}| = 1 + (2^(r-1) - 1) * 2^k` and generation of `𝔽₂^{mk+r}` when `1 ≤ r`.
* `Papers.«arxiv-2301.01668».card_sub_one_le_card_edgeFinset_of_connected`,
  `Papers.«arxiv-2301.01668».card_edgeFinset_le_half_mul_sub_one`,
  `Papers.«arxiv-2301.01668».card_edgeFinset_le_sq`: general connected and simple graph edge bounds
  `N - 1 ≤ |E| ≤ N(N-1)/2 ≤ N^2`.
* `Papers.«arxiv-2301.01668».isRegularOfDegree_addCayley`,
  `Papers.«arxiv-2301.01668».connected_addCayley_of_closure_eq_top`,
  `Papers.«arxiv-2301.01668».connected_genHamming`,
  `Papers.«arxiv-2301.01668».isRegularOfDegree_genHamming`,
  `Papers.«arxiv-2301.01668».card_edgeFinset_genHamming`: connectedness, `|S_{r,k}|`-regularity, and
  exact edge count `|E_{r,k}| = 2^(mk+r-1) * (1 + (2^(r-1)-1) * 2^k)` of the constructed Cayley
  graphs.
* `Papers.«arxiv-2301.01668».genHammingVertCount`,
  `Papers.«arxiv-2301.01668».genHammingEdgeCountReal`,
  `Papers.«arxiv-2301.01668».genHamming_k_eq_logb`,
  `Papers.«arxiv-2301.01668».genHammingSparsityCoeff`,
  `Papers.«arxiv-2301.01668».tendsto_genHammingEdgeCount_div_asymptotic`,
  `Papers.«arxiv-2301.01668».genHammingEdgeCount_isBigO`,
  `Papers.«arxiv-2301.01668».tendsto_genHammingSparsityExponent`: exact logarithmic parameter
  identity, corrected asymptotic leading coefficient `(2^(r-1) - 1) / 2^(1 + r / (2^(r-1) - 1))`,
  `O(N^(1 + 1/(2^(r-1) - 1)))` bound, and `r → ∞` exponent convergence to `1`.
* `Papers.«arxiv-2301.01668».genHamming_literalDegree_ne_card`,
  `Papers.«arxiv-2301.01668».genHamming_literalEdgeCount_ne_card`,
  `Papers.«arxiv-2301.01668».tendsto_genHammingEdgeCount_div_literalAsymptotic_lt_one`:
  formal disproofs of the literal degree/edge-count formula (lines 375, 385) and the
  `2^(1 - r/(2^(r-1)-1))` denominator in line 386.
* `Papers.«arxiv-2301.01668».genHamming_r2_k1_witness`,
  `Papers.«arxiv-2301.01668».genHamming_r3_k1_witness`:
  joint intended-domain witnesses at `(r = 2, k = 1)` and `(r = 3, k = 1)`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2301.01668`):
* Section 2 ("The Sparsity of the Constructed Graphs", lines 365–391): all sparsity declarations.

-/

@[expose] public section

namespace Papers.arxiv_2301_01668

open scoped Topology
open Filter SimpleGraph

section GeneralGraphBounds

/-- Connected finite graphs satisfy `|V| - 1 ≤ |E|`. -/
theorem card_sub_one_le_card_edgeFinset_of_connected {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (hconn : G.Connected) :
    Fintype.card V - 1 ≤ G.edgeFinset.card := by
  have hle := hconn.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    ← Set.toFinset_card (G.edgeSet : Set (Sym2 V))] at hle
  simpa [SimpleGraph.edgeFinset] using Nat.sub_le_of_le_add hle

/-- Every finite simple graph satisfies `|E| ≤ |V|(|V| - 1) / 2`. -/
theorem card_edgeFinset_le_half_mul_sub_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet] :
    G.edgeFinset.card ≤ Fintype.card V * (Fintype.card V - 1) / 2 := by
  simpa [Nat.choose_two_right] using G.card_edgeFinset_le_card_choose_two

/-- Every finite simple graph satisfies `|E| ≤ |V|^2`. -/
theorem card_edgeFinset_le_sq {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet] :
    G.edgeFinset.card ≤ Fintype.card V ^ 2 := by
  calc G.edgeFinset.card
      ≤ Fintype.card V * (Fintype.card V - 1) / 2 := card_edgeFinset_le_half_mul_sub_one G
    _ ≤ Fintype.card V * (Fintype.card V - 1) := Nat.div_le_self _ 2
    _ ≤ Fintype.card V * Fintype.card V := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ = Fintype.card V ^ 2 := (sq _).symm

end GeneralGraphBounds

section CayleyRegularityAndConnectedness

/-- Over `𝔽₂^ι`, if `0 ∉ S`, `addCayley S` is regular of degree `S.card`. -/
theorem isRegularOfDegree_addCayley {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Finset (ι → ZMod 2)} (h0 : (0 : ι → ZMod 2) ∉ S)
    [DecidableRel (addCayley (S : Set (ι → ZMod 2))).Adj] :
    (addCayley (S : Set (ι → ZMod 2))).IsRegularOfDegree S.card := by
  intro u
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun v _ ↦ u + v) (fun v hv ↦ ?_) (fun _ _ _ _ h ↦ add_left_cancel h)
    (fun s hs ↦ ?_)
  · rw [SimpleGraph.mem_neighborFinset] at hv
    exact Finset.mem_coe.mp ((addCayley_adj_iff_add_of_zero_notMem (S := (S : Set _)) h0 u v).mp hv)
  · have hu2 : u + u = 0 := by ext i; exact CharTwo.add_self_eq_zero (u i)
    refine ⟨u + s, ?_, by rw [← add_assoc, hu2, zero_add]⟩
    rw [SimpleGraph.mem_neighborFinset, addCayley_adj_iff_add_of_zero_notMem h0]
    simpa [← add_assoc, hu2] using hs

private lemma reachable_addCayley_add {ι : Type*} {S : Set (ι → ZMod 2)}
    (h0 : (0 : ι → ZMod 2) ∉ S) {x y : ι → ZMod 2}
    (hx : (addCayley S).Reachable 0 x) (hy : (addCayley S).Reachable 0 y) :
    (addCayley S).Reachable 0 (x + y) := by
  let φ : addCayley S →g addCayley S :=
    { toFun := fun v ↦ x + v
      map_rel' := by
        intro u v huv
        rw [addCayley_adj_iff_add_of_zero_notMem h0] at huv ⊢
        have hx2 : x + x = 0 := by ext i; exact CharTwo.add_self_eq_zero (x i)
        simpa [show (x + u) + (x + v) = (x + x) + (u + v) by abel, hx2, zero_add] using huv }
  have hy' : (addCayley S).Reachable x (x + y) := by
    simpa [φ] using hy.map φ
  exact hx.trans hy'

/-- If `S : Set (ι → ZMod 2)` generates `ι → ZMod 2` as an `AddSubgroup` and `0 ∉ S`, then
`addCayley S` is connected. -/
theorem connected_addCayley_of_closure_eq_top {ι : Type*} {S : Set (ι → ZMod 2)}
    (h0 : (0 : ι → ZMod 2) ∉ S) (hgen : AddSubgroup.closure S = ⊤) :
    (addCayley S).Connected := by
  refine SimpleGraph.Connected.mk (fun u v ↦ ?_)
  have hreach_zero : ∀ w : ι → ZMod 2, (addCayley S).Reachable 0 w := by
    intro w
    have hw : w ∈ AddSubgroup.closure S := by rw [hgen]; trivial
    induction hw using AddSubgroup.closure_induction with
    | mem x hx =>
      refine SimpleGraph.Adj.reachable ?_
      exact (addCayley_adj_iff_add_of_zero_notMem h0 0 x).mpr (by simpa using hx)
    | zero => exact SimpleGraph.Reachable.refl 0
    | add _ _ _ _ hx hy => exact reachable_addCayley_add h0 hx hy
    | neg x _ hx =>
      have hneg : -x = x := by ext i; exact ZMod.neg_eq_self_mod_two (x i)
      rwa [hneg]
  exact (hreach_zero u).symm.trans (hreach_zero v)

end CayleyRegularityAndConnectedness

section CardinalityAndGenerators

private def ghShortBuild {r k : ℕ} (s : Fin r → ZMod 2) (x : Fin (genHammingDim r k)) : ZMod 2 :=
  if hT : x ∈ ghTopSet r k then s ⟨x.1 - genHammingBlockCount r * k, by
    rw [mem_ghTopSet_iff] at hT
    rcases hT with ⟨a, ha⟩
    have hv := congrArg (Fin.val (n := genHammingDim r k)) ha
    rw [ghTopCoord_def] at hv
    have halt := a.isLt
    rw [← hv, Nat.add_sub_cancel_left]
    exact halt⟩
  else 0

private lemma ghTopVec_ghShortBuild (r k : ℕ) (s : Fin r → ZMod 2) :
    ghTopVec (ghShortBuild (r := r) (k := k) s) = s := by
  ext a
  have ha : ghTopCoord r k a ∈ ghTopSet r k := (mem_ghTopSet_iff _).mpr ⟨a, rfl⟩
  rw [ghTopVec_apply]
  simp only [ghShortBuild, ha, ↓reduceDIte]
  congr 1
  ext
  have hv : (ghTopCoord r k a).1 = genHammingBlockCount r * k + a.1 := by rw [ghTopCoord_def]
  change (ghTopCoord r k a).1 - genHammingBlockCount r * k = a.1
  rw [hv, Nat.add_sub_cancel_left]

private lemma ghBotVec_ghShortBuild (r k : ℕ) (s : Fin r → ZMod 2)
    (i : Fin (genHammingBlockCount r)) :
    ghBotVec (ghShortBuild (r := r) (k := k) s) i = 0 := by
  ext j
  have hnt : ghBotCoord r k i j ∉ ghTopSet r k :=
    Finset.disjoint_right.mp (gh_disj_top_bot r k i) ((mem_ghBotBlock_iff _).mpr ⟨j, rfl⟩)
  rw [ghBotVec_apply]
  simp only [ghShortBuild, hnt, ↓reduceDIte]
  rfl

private def ghLongBuild {r k : ℕ} (s : Fin r → ZMod 2) (i : Fin (genHammingBlockCount r))
    (b : Fin k → ZMod 2) (x : Fin (genHammingDim r k)) : ZMod 2 :=
  if hT : x ∈ ghTopSet r k then s ⟨x.1 - genHammingBlockCount r * k, by
    rw [mem_ghTopSet_iff] at hT
    rcases hT with ⟨a, ha⟩
    have hv := congrArg (Fin.val (n := genHammingDim r k)) ha
    rw [ghTopCoord_def] at hv
    have halt := a.isLt
    rw [← hv, Nat.add_sub_cancel_left]
    exact halt⟩
  else if hB : x ∈ ghBotBlock r k i then b ⟨x.1 - i.1 * k, by
    rw [mem_ghBotBlock_iff] at hB
    rcases hB with ⟨j, hj⟩
    have hv := congrArg (Fin.val (n := genHammingDim r k)) hj
    rw [ghBotCoord_def] at hv
    have hjlt := j.isLt
    rw [← hv, Nat.add_sub_cancel_left]
    exact hjlt⟩
  else 0

private lemma ghTopVec_ghLongBuild (r k : ℕ) (s : Fin r → ZMod 2)
    (i : Fin (genHammingBlockCount r)) (b : Fin k → ZMod 2) :
    ghTopVec (ghLongBuild (r := r) (k := k) s i b) = s := by
  ext a
  have ha : ghTopCoord r k a ∈ ghTopSet r k := (mem_ghTopSet_iff _).mpr ⟨a, rfl⟩
  rw [ghTopVec_apply]
  simp only [ghLongBuild, ha, ↓reduceDIte]
  congr 1
  ext
  have hv : (ghTopCoord r k a).1 = genHammingBlockCount r * k + a.1 := by rw [ghTopCoord_def]
  change (ghTopCoord r k a).1 - genHammingBlockCount r * k = a.1
  rw [hv, Nat.add_sub_cancel_left]

private lemma ghBotVec_ghLongBuild_self (r k : ℕ) (s : Fin r → ZMod 2)
    (i : Fin (genHammingBlockCount r)) (b : Fin k → ZMod 2) :
    ghBotVec (ghLongBuild (r := r) (k := k) s i b) i = b := by
  ext j
  have hnt : ghBotCoord r k i j ∉ ghTopSet r k :=
    Finset.disjoint_right.mp (gh_disj_top_bot r k i) ((mem_ghBotBlock_iff _).mpr ⟨j, rfl⟩)
  have hB : ghBotCoord r k i j ∈ ghBotBlock r k i := (mem_ghBotBlock_iff _).mpr ⟨j, rfl⟩
  rw [ghBotVec_apply]
  simp only [ghLongBuild, hnt, hB, ↓reduceDIte]
  congr 1
  ext
  have hv : (ghBotCoord r k i j).1 = i.1 * k + j.1 := by rw [ghBotCoord_def]
  change (ghBotCoord r k i j).1 - i.1 * k = j.1
  rw [hv, Nat.add_sub_cancel_left]

private lemma ghBotVec_ghLongBuild_ne {r k : ℕ} (s : Fin r → ZMod 2)
    {i i' : Fin (genHammingBlockCount r)} (hne : i' ≠ i) (b : Fin k → ZMod 2) :
    ghBotVec (ghLongBuild (r := r) (k := k) s i b) i' = 0 := by
  ext j
  have hnt : ghBotCoord r k i' j ∉ ghTopSet r k :=
    Finset.disjoint_right.mp (gh_disj_top_bot r k i') ((mem_ghBotBlock_iff _).mpr ⟨j, rfl⟩)
  have hnB : ghBotCoord r k i' j ∉ ghBotBlock r k i :=
    Finset.disjoint_left.mp (gh_disj_bot_bot hne) ((mem_ghBotBlock_iff _).mpr ⟨j, rfl⟩)
  rw [ghBotVec_apply]
  simp only [ghLongBuild, hnt, hnB, ↓reduceDIte]
  rfl

private lemma card_oddWeightTopVecs {r : ℕ} (hr : 1 ≤ r) :
    (Finset.univ.filter fun s : Fin r → ZMod 2 ↦ ∑ a, s a = 1).card = 2 ^ (r - 1) := by
  let flip : (Fin r → ZMod 2) ≃ (Fin r → ZMod 2) :=
    { toFun := fun s a ↦ if a = ⟨0, hr⟩ then s a + 1 else s a
      invFun := fun s a ↦ if a = ⟨0, hr⟩ then s a + 1 else s a
      left_inv := fun s ↦ by
        ext a
        by_cases ha : a = ⟨0, hr⟩
        · simp [ha, add_assoc, CharTwo.add_self_eq_zero]
        · simp [ha]
      right_inv := fun s ↦ by
        ext a
        by_cases ha : a = ⟨0, hr⟩
        · simp [ha, add_assoc, CharTwo.add_self_eq_zero]
        · simp [ha] }
  have hsum : ∀ s : Fin r → ZMod 2, ∑ a, flip s a = (∑ a, s a) + 1 := fun s ↦ by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, hr⟩ : Fin r))]
    rw [← Finset.add_sum_erase Finset.univ s (Finset.mem_univ (⟨0, hr⟩ : Fin r))]
    have hrest : ∑ a ∈ Finset.univ.erase (⟨0, hr⟩ : Fin r), flip s a =
        ∑ a ∈ Finset.univ.erase (⟨0, hr⟩ : Fin r), s a := by
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      simp [flip, (Finset.mem_erase.mp ha).1]
    rw [hrest]
    simp [flip]
    ring
  have hcard : (Finset.univ.filter fun s : Fin r → ZMod 2 ↦ ∑ a, s a = 1).card =
      (evenWeightVecs r).card := by
    refine Finset.card_bij (fun s _ ↦ flip s) (fun s hs ↦ ?_)
      (fun _ _ _ _ h ↦ flip.injective h) (fun t ht ↦ ?_)
    · rw [mem_evenWeightVecs_iff, hsum, (Finset.mem_filter.mp hs).2, CharTwo.add_self_eq_zero]
    · refine ⟨flip t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, flip.apply_symm_apply t⟩
      rw [hsum, (mem_evenWeightVecs_iff t).mp ht, zero_add]
  rw [hcard, card_evenWeightVecs hr]

/-- Exact generator set cardinality: `|(genHammingSetWith r k e)| = 2^(r-1) + (2^(r-1) - 1) *
(2^k - 1) = 1 + (2^(r-1) - 1) * 2^k` when `1 ≤ r`. -/
theorem card_genHammingSetWith {r k : ℕ} (hr : 1 ≤ r)
    (e : Fin (genHammingBlockCount r) ≃ {s : Fin r → ZMod 2 // s ∈ evenNonzeroVecs r}) :
    (genHammingSetWith r k e).card = 1 + genHammingBlockCount r * 2 ^ k := by
  let S_short := (genHammingSetWith r k e).filter fun w ↦ ∀ i, ghBotVec w i = 0
  let S_long := (genHammingSetWith r k e).filter fun w ↦ ¬ ∀ i, ghBotVec w i = 0
  have hpart : (genHammingSetWith r k e).card = S_short.card + S_long.card :=
    (Finset.card_filter_add_card_filter_not (fun w ↦ ∀ i, ghBotVec w i = 0)
      (s := genHammingSetWith r k e)).symm
  have hS_short : S_short.card = 2 ^ (r - 1) := by
    have heq : S_short.card = (Finset.univ.filter fun s : Fin r → ZMod 2 ↦ ∑ a, s a = 1).card := by
      refine Finset.card_bij (fun w _ ↦ ghTopVec w) (fun w hw ↦ ?_)
        (fun w₁ hw₁ w₂ hw₂ htop ↦ ?_) (fun s hs ↦ ?_)
      · simp only [S_short, Finset.mem_filter, mem_genHammingSetWith_iff] at hw
        rcases hw.1 with ⟨_, hsum⟩ | ⟨i₀, hne, _, _⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsum⟩
        · exact absurd (hw.2 i₀) hne
      · simp only [S_short, Finset.mem_filter] at hw₁ hw₂
        ext x
        rcases gh_cov r k x with hT | ⟨i, hB⟩
        · rw [mem_ghTopSet_iff] at hT; rcases hT with ⟨a, rfl⟩
          exact congrFun htop a
        · rw [mem_ghBotBlock_iff] at hB; rcases hB with ⟨j, rfl⟩
          exact (congrFun (hw₁.2 i) j).trans (congrFun (hw₂.2 i) j).symm
      · refine ⟨ghShortBuild s, ?_, ghTopVec_ghShortBuild r k s⟩
        rw [Finset.mem_filter, mem_genHammingSetWith_iff]
        exact ⟨Or.inl ⟨ghBotVec_ghShortBuild r k s, by
          rw [ghTopVec_ghShortBuild]; exact (Finset.mem_filter.mp hs).2⟩,
          ghBotVec_ghShortBuild r k s⟩
    rw [heq, card_oddWeightTopVecs hr]
  have hS_long : S_long.card = genHammingBlockCount r * (2 ^ k - 1) := by
    let P : Finset (Fin (genHammingBlockCount r) × (Fin k → ZMod 2)) :=
      Finset.univ ×ˢ (Finset.univ.erase (0 : Fin k → ZMod 2))
    have hP_card : P.card = genHammingBlockCount r * (2 ^ k - 1) := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
        ZMod.card, Fintype.card_fin]
    rw [← hP_card]
    have hinj : ∀ w, w ∈ S_long →
        ∃ i₀, ghBotVec w i₀ ≠ 0 ∧ (∀ i' ≠ i₀, ghBotVec w i' = 0) ∧ ghTopVec w = (e i₀).1 := by
      intro w hw
      simp only [S_long, Finset.mem_filter, mem_genHammingSetWith_iff] at hw
      rcases hw.1 with ⟨hb, _⟩ | hL
      · exact absurd hb hw.2
      · exact hL
    let idxOf : ∀ w, w ∈ S_long → Fin (genHammingBlockCount r) := fun w hw ↦
      Classical.choose (hinj w hw)
    have hidxOf_spec : ∀ w (hw : w ∈ S_long),
        ghBotVec w (idxOf w hw) ≠ 0 ∧ (∀ i' ≠ idxOf w hw, ghBotVec w i' = 0) ∧
          ghTopVec w = (e (idxOf w hw)).1 := fun w hw ↦ Classical.choose_spec (hinj w hw)
    refine Finset.card_bij (fun w hw ↦ (idxOf w hw, ghBotVec w (idxOf w hw)))
      (fun w hw ↦ ?_) (fun w₁ hw₁ w₂ hw₂ heq ↦ ?_) (fun ⟨i, b⟩ hib ↦ ?_)
    · exact Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_erase.mpr ⟨(hidxOf_spec w hw).1, Finset.mem_univ _⟩⟩
    · have hi_eq : idxOf w₁ hw₁ = idxOf w₂ hw₂ := congrArg Prod.fst heq
      have hbot_eq : ghBotVec w₁ (idxOf w₁ hw₁) = ghBotVec w₂ (idxOf w₁ hw₁) := by
        simpa [hi_eq] using congrArg Prod.snd heq
      have hs1 := hidxOf_spec w₁ hw₁
      have hs2 := hidxOf_spec w₂ hw₂
      ext x
      rcases gh_cov r k x with hT | ⟨i, hB⟩
      · rw [mem_ghTopSet_iff] at hT; rcases hT with ⟨a, rfl⟩
        have htop : ghTopVec w₁ = ghTopVec w₂ := by rw [hs1.2.2, hs2.2.2, hi_eq]
        exact congrFun htop a
      · rw [mem_ghBotBlock_iff] at hB; rcases hB with ⟨j, rfl⟩
        by_cases hix : i = idxOf w₁ hw₁
        · rw [hix]; exact congrFun hbot_eq j
        · exact (congrFun (hs1.2.1 i hix) j).trans
            (congrFun (hs2.2.1 i (hi_eq ▸ hix)) j).symm
    · obtain ⟨_, hb0⟩ := Finset.mem_product.mp hib
      have hbnz : b ≠ 0 := (Finset.mem_erase.mp hb0).1
      have hmemL : ghLongBuild (r := r) (k := k) (e i).1 i b ∈ S_long := by
        rw [Finset.mem_filter, mem_genHammingSetWith_iff]
        refine ⟨Or.inr ⟨i, by rwa [ghBotVec_ghLongBuild_self],
          fun i' hne ↦ ghBotVec_ghLongBuild_ne _ hne _, ghTopVec_ghLongBuild r k _ i b⟩, ?_⟩
        intro hall
        exact hbnz (by simpa [ghBotVec_ghLongBuild_self] using hall i)
      have hi_eq : idxOf (ghLongBuild (r := r) (k := k) (e i).1 i b) hmemL = i := by
        by_contra hne
        have h0 := (hidxOf_spec (ghLongBuild (r := r) (k := k) (e i).1 i b) hmemL).2.1 i
          (Ne.symm hne)
        rw [ghBotVec_ghLongBuild_self] at h0
        exact hbnz h0
      refine ⟨ghLongBuild (e i).1 i b, hmemL, Prod.ext hi_eq ?_⟩
      change ghBotVec (ghLongBuild (r := r) (k := k) (e i).1 i b)
        (idxOf (ghLongBuild (r := r) (k := k) (e i).1 i b) hmemL) = b
      rw [hi_eq, ghBotVec_ghLongBuild_self]
  rw [hpart, hS_short, hS_long]
  have hpow2k : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  have hpowr : 1 ≤ 2 ^ (r - 1) := Nat.one_le_pow (r - 1) 2 (by decide)
  rw [genHammingBlockCount_def]
  zify [hpow2k, hpowr]
  ring

/-- Canonical generator set cardinality `|(genHammingSet r k hr)| = 1 + (2^(r-1) - 1) * 2^k`. -/
theorem card_genHammingSet (r k : ℕ) (hr : 1 ≤ r) :
    (genHammingSet r k hr).card = 1 + genHammingBlockCount r * 2 ^ k :=
  card_genHammingSetWith hr (evenNonzeroVecEquiv r hr)

/-- For all `1 ≤ r` and `1 ≤ k`, `(genHammingSet r k hr).card` is odd. -/
theorem odd_card_genHammingSet {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) :
    Odd (genHammingSet r k hr).card := by
  rw [card_genHammingSet r k hr]
  have hpow : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
  rcases hpow with ⟨t, ht⟩
  refine ⟨genHammingBlockCount r * t, ?_⟩
  rw [ht]
  ring

/-- For all `r k : ℕ`, `genHammingSetWith r k e` generates `𝔽₂^{mk+r}` as an additive
subgroup. -/
theorem addSubgroup_closure_genHammingSetWith_eq_top {r k : ℕ}
    (e : Fin (genHammingBlockCount r) ≃ {s : Fin r → ZMod 2 // s ∈ evenNonzeroVecs r}) :
    AddSubgroup.closure (genHammingSetWith r k e : Set (Fin (genHammingDim r k) → ZMod 2)) = ⊤ := by
  rw [eq_top_iff]
  intro v _
  have hshort_single : ∀ a : Fin r, ghShortBuild (r := r) (k := k) (Pi.single a (1 : ZMod 2)) ∈
      genHammingSetWith r k e := by
    intro a
    rw [mem_genHammingSetWith_iff]
    refine Or.inl ⟨ghBotVec_ghShortBuild r k _, ?_⟩
    rw [ghTopVec_ghShortBuild, Finset.sum_eq_single a]
    · simp
    · intro b _ hba; simp [hba]
    · intro habs; exact absurd (Finset.mem_univ a) habs
  have hbasis : ∀ x : Fin (genHammingDim r k),
      Pi.single x (1 : ZMod 2) ∈
        AddSubgroup.closure (genHammingSetWith r k e : Set (Fin (genHammingDim r k) → ZMod 2)) := by
    intro x
    rcases gh_cov r k x with hT | ⟨i, hB⟩
    · rw [mem_ghTopSet_iff] at hT
      rcases hT with ⟨a, rfl⟩
      have heq : ghShortBuild (r := r) (k := k) (Pi.single a (1 : ZMod 2)) =
          Pi.single (ghTopCoord r k a) (1 : ZMod 2) := by
        ext y
        rcases gh_cov r k y with hTy | ⟨i', hBy⟩
        · rw [mem_ghTopSet_iff] at hTy; rcases hTy with ⟨b, rfl⟩
          have hb : ghTopVec (ghShortBuild (r := r) (k := k) (Pi.single a (1 : ZMod 2))) b =
              (Pi.single a (1 : ZMod 2) : Fin r → ZMod 2) b :=
            congrFun (ghTopVec_ghShortBuild r k (Pi.single a (1 : ZMod 2))) b
          rw [ghTopVec_apply] at hb
          rw [hb]
          by_cases hab : b = a
          · subst hab; simp
          · have hne : ghTopCoord r k b ≠ ghTopCoord r k a :=
              fun h ↦ hab (ghTopCoord_injective r k h)
            simp [hab, hne]
        · rw [mem_ghBotBlock_iff] at hBy; rcases hBy with ⟨j, rfl⟩
          have hbot := congrFun (ghBotVec_ghShortBuild r k (Pi.single a (1 : ZMod 2)) i') j
          rw [ghBotVec_apply, Pi.zero_apply] at hbot
          have hne : ghBotCoord r k i' j ≠ ghTopCoord r k a := fun h ↦
            Finset.disjoint_left.mp (gh_disj_top_bot r k i')
              ((mem_ghTopSet_iff _).mpr ⟨a, rfl⟩)
              (h ▸ (mem_ghBotBlock_iff _).mpr ⟨j, rfl⟩)
          rw [hbot, Pi.single_eq_of_ne hne]
      rw [← heq]
      exact AddSubgroup.subset_closure (hshort_single a)
    · rw [mem_ghBotBlock_iff] at hB
      rcases hB with ⟨j, rfl⟩
      let topVec : Fin (genHammingDim r k) → ZMod 2 := ghShortBuild (e i).1
      let longVec : Fin (genHammingDim r k) → ZMod 2 :=
        ghLongBuild (e i).1 i (Pi.single j (1 : ZMod 2))
      have hlong_mem : longVec ∈ genHammingSetWith r k e := by
        rw [mem_genHammingSetWith_iff]
        refine Or.inr ⟨i, ?_, fun i' hne ↦ ghBotVec_ghLongBuild_ne _ hne _,
          ghTopVec_ghLongBuild r k _ i _⟩
        rw [ghBotVec_ghLongBuild_self]
        intro h
        have hj := congrFun h j
        simp at hj
      have htop_in : topVec ∈
          AddSubgroup.closure
            (genHammingSetWith r k e : Set (Fin (genHammingDim r k) → ZMod 2)) := by
        have hsum_top : topVec = ∑ a ∈ Finset.univ.filter (fun a ↦ (e i).1 a = 1),
            ghShortBuild (r := r) (k := k) (Pi.single a (1 : ZMod 2)) := by
          ext y
          rw [Finset.sum_apply]
          rcases gh_cov r k y with hTy | ⟨i', hBy⟩
          · rw [mem_ghTopSet_iff] at hTy; rcases hTy with ⟨b, rfl⟩
            have hL : topVec (ghTopCoord r k b) = (e i).1 b :=
              congrFun (ghTopVec_ghShortBuild r k (e i).1) b
            rw [hL]
            by_cases hb1 : (e i).1 b = 1
            · rw [hb1, Finset.sum_eq_single b]
              · have hpt :=
                  congrFun (ghTopVec_ghShortBuild r k (Pi.single b (1 : ZMod 2))) b
                rw [ghTopVec_apply, Pi.single_eq_same] at hpt
                exact hpt.symm
              · intro a _ hab
                have hpt :=
                  congrFun (ghTopVec_ghShortBuild r k (Pi.single a (1 : ZMod 2))) b
                rw [ghTopVec_apply, Pi.single_eq_of_ne (Ne.symm hab)] at hpt
                exact hpt
              · intro habs; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb1⟩) habs
            · rw [ParityPolyRing.zmod2_eq_zero_of_ne_one hb1, Finset.sum_eq_zero]
              intro a ha
              have ha1 : (e i).1 a = 1 := (Finset.mem_filter.mp ha).2
              have hab : b ≠ a := fun h ↦ hb1 (h ▸ ha1)
              have hpt :=
                congrFun (ghTopVec_ghShortBuild r k (Pi.single a (1 : ZMod 2))) b
              rw [ghTopVec_apply, Pi.single_eq_of_ne hab] at hpt
              exact hpt
          · rw [mem_ghBotBlock_iff] at hBy; rcases hBy with ⟨j', rfl⟩
            have hL : topVec (ghBotCoord r k i' j') = 0 := by
              have hpt := congrFun (ghBotVec_ghShortBuild r k (e i).1 i') j'
              rwa [ghBotVec_apply] at hpt
            rw [hL, Finset.sum_eq_zero]
            intro a _
            have hpt := congrFun (ghBotVec_ghShortBuild r k (Pi.single a (1 : ZMod 2)) i') j'
            rwa [ghBotVec_apply] at hpt
        rw [hsum_top]
        exact AddSubgroup.sum_mem _ fun a _ ↦ AddSubgroup.subset_closure (hshort_single a)
      have hdiff : longVec + topVec = Pi.single (ghBotCoord r k i j) (1 : ZMod 2) := by
        ext y
        rw [Pi.add_apply]
        rcases gh_cov r k y with hTy | ⟨i', hBy⟩
        · rw [mem_ghTopSet_iff] at hTy; rcases hTy with ⟨a, rfl⟩
          have h1 : longVec (ghTopCoord r k a) = (e i).1 a :=
            congrFun (ghTopVec_ghLongBuild r k (e i).1 i _) a
          have h2 : topVec (ghTopCoord r k a) = (e i).1 a :=
            congrFun (ghTopVec_ghShortBuild r k (e i).1) a
          have hne : ghTopCoord r k a ≠ ghBotCoord r k i j := fun h ↦
            Finset.disjoint_left.mp (gh_disj_top_bot r k i)
              ((mem_ghTopSet_iff _).mpr ⟨a, rfl⟩)
              (h ▸ (mem_ghBotBlock_iff _).mpr ⟨j, rfl⟩)
          rw [h1, h2, CharTwo.add_self_eq_zero, Pi.single_eq_of_ne hne]
        · rw [mem_ghBotBlock_iff] at hBy; rcases hBy with ⟨j', rfl⟩
          have h2 : topVec (ghBotCoord r k i' j') = 0 := by
            have hpt := congrFun (ghBotVec_ghShortBuild r k (e i).1 i') j'
            rwa [ghBotVec_apply] at hpt
          by_cases hii : i' = i
          · subst hii
            have h1 : longVec (ghBotCoord r k i' j') =
                (Pi.single j (1 : ZMod 2) : Fin k → ZMod 2) j' := by
              have hpt := congrFun
                (ghBotVec_ghLongBuild_self r k (e i').1 i' (Pi.single j (1 : ZMod 2))) j'
              rwa [ghBotVec_apply] at hpt
            rw [h1, h2, add_zero]
            by_cases hjj : j' = j
            · subst hjj; simp
            · have hne : ghBotCoord r k i' j' ≠ ghBotCoord r k i' j :=
                fun h ↦ hjj (ghBotCoord_inj_j r k i' h)
              simp [hjj, hne]
          · have h1 : longVec (ghBotCoord r k i' j') = 0 := by
              have hpt := congrFun
                (ghBotVec_ghLongBuild_ne (e i).1 hii (Pi.single j (1 : ZMod 2))) j'
              rwa [ghBotVec_apply] at hpt
            have hne : ghBotCoord r k i' j' ≠ ghBotCoord r k i j :=
              fun h ↦ hii (congrArg Prod.fst (@ghBotCoord_injective r k (i', j') (i, j) h))
            rw [h1, h2, add_zero, Pi.single_eq_of_ne hne]
      rw [← hdiff]
      exact AddSubgroup.add_mem _ (AddSubgroup.subset_closure hlong_mem) htop_in
  have hv_sum : v = ∑ x : Fin (genHammingDim r k), v x • Pi.single x (1 : ZMod 2) := by
    ext y
    rw [Finset.sum_apply, Finset.sum_eq_single y]
    · simp
    · intro x _ hxy; simp [hxy.symm]
    · intro habs; exact absurd (Finset.mem_univ y) habs
  rw [hv_sum]
  refine AddSubgroup.sum_mem _ fun x _ ↦ ?_
  rcases ParityPolyRing.zmod2_eq_zero_or_one (v x) with hx0 | hx1
  · rw [hx0, zero_smul]; exact AddSubgroup.zero_mem _
  · rw [hx1, one_smul]; exact hbasis x

/-- For all `1 ≤ r` and `k : ℕ`, `genHammingSet r k hr` generates `𝔽₂^{mk+r}` as an additive
subgroup. -/
theorem addSubgroup_closure_genHammingSet_eq_top {r k : ℕ} (hr : 1 ≤ r) :
    AddSubgroup.closure (genHammingSet r k hr : Set (Fin (genHammingDim r k) → ZMod 2)) = ⊤ :=
  addSubgroup_closure_genHammingSetWith_eq_top (evenNonzeroVecEquiv r hr)

end CardinalityAndGenerators

section GenHammingGraphSparsity

/-- Connectedness of `addCayley (genHammingSet r k hr)` for `1 ≤ r`. -/
theorem connected_genHamming (r k : ℕ) (hr : 1 ≤ r) :
    (addCayley (genHammingSet r k hr : Set (Fin (genHammingDim r k) → ZMod 2))).Connected :=
  connected_addCayley_of_closure_eq_top (zero_notMem_genHammingSet r k hr)
    (addSubgroup_closure_genHammingSet_eq_top hr)

/-- Regularity of `addCayley (genHammingSet r k hr)` of degree `1 + (2^(r-1) - 1) * 2^k`. -/
theorem isRegularOfDegree_genHamming (r k : ℕ) (hr : 1 ≤ r)
    [DecidableRel (addCayley (genHammingSet r k hr :
      Set (Fin (genHammingDim r k) → ZMod 2))).Adj] :
    (addCayley (genHammingSet r k hr :
      Set (Fin (genHammingDim r k) → ZMod 2))).IsRegularOfDegree
      (1 + genHammingBlockCount r * 2 ^ k) := by
  rw [← card_genHammingSet r k hr]
  exact isRegularOfDegree_addCayley (zero_notMem_genHammingSet r k hr)

/-- Twice the edge count of `addCayley (genHammingSet r k hr)` equals
`2^(genHammingDim r k) * (1 + (2^(r-1) - 1) * 2^k)`. -/
theorem two_mul_card_edgeFinset_genHamming (r k : ℕ) (hr : 1 ≤ r)
    [DecidableRel (addCayley (genHammingSet r k hr :
      Set (Fin (genHammingDim r k) → ZMod 2))).Adj] :
    2 * (addCayley (genHammingSet r k hr :
        Set (Fin (genHammingDim r k) → ZMod 2))).edgeFinset.card =
      2 ^ genHammingDim r k * (1 + genHammingBlockCount r * 2 ^ k) := by
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges
    (addCayley (genHammingSet r k hr : Set (Fin (genHammingDim r k) → ZMod 2)))
  have hreg := isRegularOfDegree_genHamming r k hr
  rw [Finset.sum_congr rfl (fun v _ ↦ hreg.degree_eq v), Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, ZMod.card, Fintype.card_fin, smul_eq_mul] at hsum
  exact hsum.symm

/-- Exact edge count of `addCayley (genHammingSet r k hr)`:
`|E_{r,k}| = 2^(genHammingDim r k - 1) * (1 + (2^(r-1) - 1) * 2^k)`. -/
theorem card_edgeFinset_genHamming (r k : ℕ) (hr : 1 ≤ r)
    [DecidableRel (addCayley (genHammingSet r k hr :
      Set (Fin (genHammingDim r k) → ZMod 2))).Adj] :
    (addCayley (genHammingSet r k hr :
        Set (Fin (genHammingDim r k) → ZMod 2))).edgeFinset.card =
      2 ^ (genHammingDim r k - 1) * (1 + genHammingBlockCount r * 2 ^ k) := by
  have hdim : 1 ≤ genHammingDim r k := by rw [genHammingDim_def]; omega
  have hpow : 2 ^ genHammingDim r k = 2 * 2 ^ (genHammingDim r k - 1) := by
    conv_lhs => rw [show genHammingDim r k = (genHammingDim r k - 1) + 1 by omega, pow_add,
      pow_one, mul_comm]
  have h2 := two_mul_card_edgeFinset_genHamming r k hr
  rw [hpow, mul_assoc] at h2
  omega

end GenHammingGraphSparsity

section SparsityAsymptotics

/-- Vertex count `N_{r,k} = 2^(mk + r)` as a real number. -/
noncomputable def genHammingVertCount (r k : ℕ) : ℝ := (2 : ℝ) ^ genHammingDim r k

theorem genHammingVertCount_def (r k : ℕ) :
    genHammingVertCount r k = (2 : ℝ) ^ genHammingDim r k := rfl

lemma genHammingVertCount_pos (r k : ℕ) : 0 < genHammingVertCount r k := by
  rw [genHammingVertCount_def]; positivity

/-- Exact edge count `|E_{r,k}| = N_{r,k} * |S_{r,k}| / 2` as a real number. -/
noncomputable def genHammingEdgeCountReal (r k : ℕ) : ℝ :=
  (2 : ℝ) ^ (genHammingDim r k - 1) * (1 + (genHammingBlockCount r : ℝ) * (2 : ℝ) ^ k)

theorem genHammingEdgeCountReal_def (r k : ℕ) :
    genHammingEdgeCountReal r k =
      (2 : ℝ) ^ (genHammingDim r k - 1) * (1 + (genHammingBlockCount r : ℝ) * (2 : ℝ) ^ k) :=
  rfl

/-- Agreement between `genHammingEdgeCountReal r k` and `edgeFinset.card` when `1 ≤ r`. -/
theorem genHammingEdgeCountReal_eq_card (r k : ℕ) (hr : 1 ≤ r)
    [DecidableRel (addCayley (genHammingSet r k hr :
      Set (Fin (genHammingDim r k) → ZMod 2))).Adj] :
    genHammingEdgeCountReal r k =
      ((addCayley (genHammingSet r k hr :
        Set (Fin (genHammingDim r k) → ZMod 2))).edgeFinset.card : ℝ) := by
  rw [card_edgeFinset_genHamming r k hr, genHammingEdgeCountReal_def]
  push_cast; rfl

/-- Exact parameter identity `k = (log₂ N_{r,k} - r) / (2^(r-1) - 1)` when `2 ≤ r`. -/
theorem genHamming_k_eq_logb {r k : ℕ} (hr : 2 ≤ r) :
    (k : ℝ) = (Real.logb 2 (genHammingVertCount r k) - r) / (genHammingBlockCount r : ℝ) := by
  have hm_pos : (0 : ℝ) < (genHammingBlockCount r : ℝ) := by
    rw [genHammingBlockCount_def]
    have h2 : 2 ≤ 2 ^ (r - 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    exact_mod_cast (by omega : 0 < 2 ^ (r - 1) - 1)
  rw [genHammingVertCount_def, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2),
    mul_one, genHammingDim_def]
  push_cast
  field_simp [hm_pos.ne']
  ring

/-- Corrected asymptotic leading coefficient `(2^(r-1) - 1) / 2^(1 + r / (2^(r-1) - 1))`. -/
noncomputable def genHammingSparsityCoeff (r : ℕ) : ℝ :=
  (genHammingBlockCount r : ℝ) / (2 : ℝ) ^ (1 + (r : ℝ) / (genHammingBlockCount r : ℝ))

theorem genHammingSparsityCoeff_def (r : ℕ) :
    genHammingSparsityCoeff r =
      (genHammingBlockCount r : ℝ) / (2 : ℝ) ^ (1 + (r : ℝ) / (genHammingBlockCount r : ℝ)) :=
  rfl

private lemma genHammingBlockCount_pos_of_two_le {r : ℕ} (hr : 2 ≤ r) :
    0 < genHammingBlockCount r := by
  rw [genHammingBlockCount_def]
  have h2 : 2 ≤ 2 ^ (r - 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

private lemma genHamming_two_pow_k_eq_vert_rpow {r k : ℕ} (hr : 2 ≤ r) :
    (2 : ℝ) ^ k = (genHammingVertCount r k / (2 : ℝ) ^ r) ^ ((genHammingBlockCount r : ℝ)⁻¹) := by
  have hm_pos : (0 : ℝ) < (genHammingBlockCount r : ℝ) :=
    Nat.cast_pos.mpr (genHammingBlockCount_pos_of_two_le hr)
  rw [genHammingVertCount_def, genHammingDim_def, pow_add, mul_div_cancel_right₀ _ (by positivity)]
  rw [← Real.rpow_natCast (2 : ℝ) (genHammingBlockCount r * k), ← Real.rpow_mul (by positivity),
    Nat.cast_mul, mul_comm (genHammingBlockCount r : ℝ) (k : ℝ), mul_assoc,
    mul_inv_cancel₀ hm_pos.ne', mul_one, Real.rpow_natCast]

private lemma genHammingEdgeCountReal_div_asymptotic_eq {r k : ℕ} (hr : 2 ≤ r) :
    genHammingEdgeCountReal r k /
        (genHammingSparsityCoeff r *
          genHammingVertCount r k ^ (1 + ((genHammingBlockCount r : ℝ)⁻¹))) =
      1 + ((genHammingBlockCount r : ℝ) * (2 : ℝ) ^ k)⁻¹ := by
  have hm_pos : (0 : ℝ) < (genHammingBlockCount r : ℝ) :=
    Nat.cast_pos.mpr (genHammingBlockCount_pos_of_two_le hr)
  have hN_pos : 0 < genHammingVertCount r k := genHammingVertCount_pos r k
  have hN_eq : genHammingVertCount r k = 2 * (2 : ℝ) ^ (genHammingDim r k - 1) := by
    rw [genHammingVertCount_def]
    have hdim : 1 ≤ genHammingDim r k := by rw [genHammingDim_def]; omega
    conv_lhs => rw [show genHammingDim r k = (genHammingDim r k - 1) + 1 by omega, pow_add,
      pow_one, mul_comm]
  have h2pow_k : (2 : ℝ) ^ k =
      genHammingVertCount r k ^ ((genHammingBlockCount r : ℝ)⁻¹) /
        (2 : ℝ) ^ ((r : ℝ) / (genHammingBlockCount r : ℝ)) := by
    rw [genHamming_two_pow_k_eq_vert_rpow hr, Real.div_rpow hN_pos.le (by positivity),
      ← Real.rpow_natCast (2 : ℝ) r, ← Real.rpow_mul (by positivity), ← div_eq_mul_inv]
  have hden_eq : genHammingSparsityCoeff r *
      genHammingVertCount r k ^ (1 + ((genHammingBlockCount r : ℝ)⁻¹)) =
      (2 : ℝ) ^ (genHammingDim r k - 1) * ((genHammingBlockCount r : ℝ) * (2 : ℝ) ^ k) := by
    rw [genHammingSparsityCoeff_def, Real.rpow_add hN_pos, Real.rpow_one,
      Real.rpow_add (by positivity : (0 : ℝ) < 2), Real.rpow_one]
    have hN_half : genHammingVertCount r k / 2 = (2 : ℝ) ^ (genHammingDim r k - 1) := by
      rw [hN_eq]; ring
    rw [h2pow_k]
    field_simp [hm_pos.ne']
    rw [← hN_eq]
  rw [hden_eq, genHammingEdgeCountReal_def]
  have hmk_nz : (genHammingBlockCount r : ℝ) * (2 : ℝ) ^ k ≠ 0 := by positivity
  have hpow_nz : (2 : ℝ) ^ (genHammingDim r k - 1) ≠ 0 := by positivity
  rw [mul_div_mul_left _ _ hpow_nz, add_div, div_self hmk_nz, one_div, add_comm]

/-- Ratio convergence: for every fixed `2 ≤ r`,
`|E_{r,k}| / (genHammingSparsityCoeff r * N_{r,k}^{1 + 1/(2^(r-1)-1)}) → 1` as `k → ∞`. -/
theorem tendsto_genHammingEdgeCount_div_asymptotic {r : ℕ} (hr : 2 ≤ r) :
    Tendsto
      (fun k ↦ genHammingEdgeCountReal r k /
        (genHammingSparsityCoeff r *
          genHammingVertCount r k ^ (1 + ((genHammingBlockCount r : ℝ)⁻¹))))
      atTop (𝓝 1) := by
  have hev : ∀ k : ℕ, genHammingEdgeCountReal r k /
      (genHammingSparsityCoeff r *
        genHammingVertCount r k ^ (1 + ((genHammingBlockCount r : ℝ)⁻¹))) =
      1 + ((genHammingBlockCount r : ℝ) * (2 : ℝ) ^ k)⁻¹ :=
    fun _ ↦ genHammingEdgeCountReal_div_asymptotic_eq hr
  simp_rw [hev]
  have hinv : Tendsto (fun k : ℕ ↦ ((genHammingBlockCount r : ℝ) * (2 : ℝ) ^ k)⁻¹) atTop (𝓝 0) := by
    have hpow : Tendsto (fun k : ℕ ↦ ((2 : ℝ) ^ k)) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    have hmul : Tendsto (fun k : ℕ ↦ (genHammingBlockCount r : ℝ) * (2 : ℝ) ^ k) atTop atTop :=
      Tendsto.const_mul_atTop (Nat.cast_pos.mpr (genHammingBlockCount_pos_of_two_le hr)) hpow
    exact tendsto_inv_atTop_zero.comp hmul
  simpa using tendsto_const_nhds.add hinv

/-- Asymptotic Big-O sparsity bound: for every fixed `2 ≤ r`,
`|E_{r,k}| = O(N_{r,k}^{1 + 1/(2^(r-1)-1)})` as `k → ∞`. -/
theorem genHammingEdgeCount_isBigO {r : ℕ} (hr : 2 ≤ r) :
    (fun k ↦ genHammingEdgeCountReal r k) =O[atTop]
      (fun k ↦ genHammingVertCount r k ^ (1 + ((genHammingBlockCount r : ℝ)⁻¹))) := by
  have hc_pos : 0 < genHammingSparsityCoeff r := by
    rw [genHammingSparsityCoeff_def]
    have hm_pos : (0 : ℝ) < (genHammingBlockCount r : ℝ) :=
      Nat.cast_pos.mpr (genHammingBlockCount_pos_of_two_le hr)
    positivity
  have hlim : Tendsto
      (fun k ↦ genHammingEdgeCountReal r k /
        genHammingVertCount r k ^ (1 + ((genHammingBlockCount r : ℝ)⁻¹)))
      atTop (𝓝 (genHammingSparsityCoeff r)) := by
    have h1 := (tendsto_genHammingEdgeCount_div_asymptotic hr).const_mul (genHammingSparsityCoeff r)
    have heq : ∀ k, genHammingSparsityCoeff r *
        (genHammingEdgeCountReal r k /
          (genHammingSparsityCoeff r *
            genHammingVertCount r k ^ (1 + ((genHammingBlockCount r : ℝ)⁻¹)))) =
        genHammingEdgeCountReal r k /
          genHammingVertCount r k ^ (1 + ((genHammingBlockCount r : ℝ)⁻¹)) := by
      intro k
      have hc := hc_pos.ne'
      field_simp
    simpa [heq] using h1
  refine Asymptotics.isBigO_of_div_tendsto_nhds ?_ _ hlim
  exact Filter.Eventually.of_forall fun k hk ↦
    absurd hk (Real.rpow_pos_of_pos (genHammingVertCount_pos r k) _).ne'

/-- Exponent convergence: `1 + 1 / (2^(r-1) - 1) → 1` as `r → ∞`. -/
theorem tendsto_genHammingSparsityExponent :
    Tendsto (fun r : ℕ ↦ 1 + ((genHammingBlockCount r : ℝ)⁻¹)) atTop (𝓝 1) := by
  have hpow : Tendsto (fun r : ℕ ↦ ((2 : ℝ) ^ (r - 1))) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
      (Filter.tendsto_sub_atTop_nat 1)
  have hlim : Tendsto (fun r : ℕ ↦ (genHammingBlockCount r : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (hpow.atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))
    filter_upwards [Filter.eventually_ge_atTop 1] with r hr
    rw [genHammingBlockCount_def]
    have h1 : 1 ≤ 2 ^ (r - 1) := Nat.one_le_pow (r - 1) 2 (by decide)
    rw [Nat.cast_sub h1]
    push_cast
    linarith
  simpa using tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp hlim)

end SparsityAsymptotics

section SparsityErrata

/-- Erratum (lines 375 and 385 of `main.tex`): the literal formula `2^(r-1) + (2^(r-1)-1) * 2^k`
is strictly larger than `(genHammingSet r k hr).card` for all `2 ≤ r` and all `k : ℕ`. -/
theorem genHamming_literalDegree_ne_card {r k : ℕ} (hr : 2 ≤ r) :
    2 ^ (r - 1) + (2 ^ (r - 1) - 1) * 2 ^ k ≠ (genHammingSet r k (by omega)).card := by
  rw [card_genHammingSet r k (by omega), genHammingBlockCount_def]
  have h2 : 2 ≤ 2 ^ (r - 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- Erratum (lines 375 and 385 of `main.tex`): the literal edge formula
`N * (2^(r-1) + (2^(r-1)-1) * 2^k) / 2` differs from `edgeFinset.card` for all `2 ≤ r` and `k`. -/
theorem genHamming_literalEdgeCount_ne_card {r k : ℕ} (hr : 2 ≤ r)
    [DecidableRel (addCayley (genHammingSet r k (by omega) :
      Set (Fin (genHammingDim r k) → ZMod 2))).Adj] :
    2 ^ genHammingDim r k * (2 ^ (r - 1) + (2 ^ (r - 1) - 1) * 2 ^ k) / 2 ≠
      (addCayley (genHammingSet r k (by omega) :
        Set (Fin (genHammingDim r k) → ZMod 2))).edgeFinset.card := by
  have h1r : 1 ≤ r := by omega
  rw [card_edgeFinset_genHamming r k h1r]
  have hdim : 1 ≤ genHammingDim r k := by rw [genHammingDim_def]; omega
  have hpow : 2 ^ genHammingDim r k = 2 * 2 ^ (genHammingDim r k - 1) := by
    conv_lhs => rw [show genHammingDim r k = (genHammingDim r k - 1) + 1 by omega, pow_add,
      pow_one, mul_comm]
  rw [hpow, mul_assoc, Nat.mul_div_right _ (by decide)]
  intro heq
  have hcancel := mul_left_cancel₀ (by positivity : 2 ^ (genHammingDim r k - 1) ≠ 0) heq
  rw [genHammingBlockCount_def] at hcancel
  have h2 : 2 ≤ 2 ^ (r - 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- Literal asymptotic leading coefficient in `main.tex` line 386 (`2^(1 - r/(2^(r-1)-1))`). -/
noncomputable def genHammingLiteralSparsityCoeff (r : ℕ) : ℝ :=
  (genHammingBlockCount r : ℝ) / (2 : ℝ) ^ (1 - (r : ℝ) / (genHammingBlockCount r : ℝ))

/-- Erratum (line 386 of `main.tex`): dividing `|E_{r,k}|` by the literal line-386 asymptotic
expression converges to `2^(-2r / (2^(r-1)-1)) < 1` (never `1`) for every `2 ≤ r`. -/
theorem tendsto_genHammingEdgeCount_div_literalAsymptotic_lt_one {r : ℕ} (hr : 2 ≤ r) :
    Tendsto
      (fun k ↦ genHammingEdgeCountReal r k /
        (genHammingLiteralSparsityCoeff r *
          genHammingVertCount r k ^ (1 + ((genHammingBlockCount r : ℝ)⁻¹))))
      atTop (𝓝 ((2 : ℝ) ^ (-(2 * (r : ℝ) / (genHammingBlockCount r : ℝ))))) ∧
      (2 : ℝ) ^ (-(2 * (r : ℝ) / (genHammingBlockCount r : ℝ))) < 1 := by
  have hm_pos : (0 : ℝ) < (genHammingBlockCount r : ℝ) :=
    Nat.cast_pos.mpr (genHammingBlockCount_pos_of_two_le hr)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hratio_coeff : genHammingSparsityCoeff r / genHammingLiteralSparsityCoeff r =
      (2 : ℝ) ^ (-(2 * (r : ℝ) / (genHammingBlockCount r : ℝ))) := by
    rw [genHammingSparsityCoeff_def, genHammingLiteralSparsityCoeff]
    have hpow1 : (2 : ℝ) ^ (1 + (r : ℝ) / (genHammingBlockCount r : ℝ)) ≠ 0 := by positivity
    have hpow2 : (2 : ℝ) ^ (1 - (r : ℝ) / (genHammingBlockCount r : ℝ)) ≠ 0 := by positivity
    rw [div_div_div_eq, mul_comm (genHammingBlockCount r : ℝ) _,
      mul_div_mul_right _ _ hm_pos.ne', ← Real.rpow_sub (by positivity : (0 : ℝ) < 2)]
    congr 1
    ring
  have hlim : Tendsto
      (fun k ↦ genHammingEdgeCountReal r k /
        (genHammingLiteralSparsityCoeff r *
          genHammingVertCount r k ^ (1 + ((genHammingBlockCount r : ℝ)⁻¹))))
      atTop (𝓝 ((2 : ℝ) ^ (-(2 * (r : ℝ) / (genHammingBlockCount r : ℝ))))) := by
    have hmul := (tendsto_genHammingEdgeCount_div_asymptotic hr).const_mul
      (genHammingSparsityCoeff r / genHammingLiteralSparsityCoeff r)
    have heq : ∀ k, (genHammingSparsityCoeff r / genHammingLiteralSparsityCoeff r) *
        (genHammingEdgeCountReal r k /
          (genHammingSparsityCoeff r *
            genHammingVertCount r k ^ (1 + ((genHammingBlockCount r : ℝ)⁻¹)))) =
        genHammingEdgeCountReal r k /
          (genHammingLiteralSparsityCoeff r *
            genHammingVertCount r k ^ (1 + ((genHammingBlockCount r : ℝ)⁻¹))) := by
      intro k
      have hc1 : genHammingSparsityCoeff r ≠ 0 := by
        rw [genHammingSparsityCoeff_def]; positivity
      have hc2 : genHammingLiteralSparsityCoeff r ≠ 0 := by
        rw [genHammingLiteralSparsityCoeff]; positivity
      field_simp
    simp_rw [heq] at hmul
    rw [mul_one] at hmul
    rwa [← hratio_coeff]
  refine ⟨hlim, ?_⟩
  rw [← Real.rpow_zero (2 : ℝ)]
  exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (by
    rw [neg_lt_zero]
    positivity)

end SparsityErrata

section Witnesses

/-- Joint intended-domain witness at `r = 2, k = 1`: in `𝔽₂^3`, `genHammingSet 2 1` has
cardinality `3`, defines a connected `3`-regular triangle-free Cayley graph on `8` vertices with
`12` edges, and its storage code has rate in `[3/8, 3/4]`. -/
theorem genHamming_r2_k1_witness :
    let hr : 1 ≤ 2 := by decide
    let S := genHammingSet 2 1 hr
    let Γ := addCayley (S : Set (Fin (genHammingDim 2 1) → ZMod 2))
    let C := (cosetParityMatrix Γ).checkedBy
    genHammingDim 2 1 = 3 ∧
      S.card = 3 ∧
      Γ.CliqueFree 3 ∧
      Γ.Connected ∧
      Γ.IsRegularOfDegree 3 ∧
      Γ.edgeFinset.card = 12 ∧
      IsStorageCode Γ (C : Set ((Fin (genHammingDim 2 1) → ZMod 2) → ZMod 2)) ∧
      (3 / 8 : ℝ) ≤ codeRate (ZMod 2) C ∧
      codeRate (ZMod 2) C ≤ 3 / 4 := by
  classical
  intro hr S Γ C
  have hdim : genHammingDim 2 1 = 3 := by
    rw [genHammingDim_def, genHammingBlockCount_def]; norm_num
  have hcard : S.card = 3 := by
    rw [card_genHammingSet 2 1 hr, genHammingBlockCount_def]; norm_num
  have hreg : Γ.IsRegularOfDegree 3 := by
    simpa [Γ, S, genHammingBlockCount_def] using isRegularOfDegree_genHamming 2 1 hr
  have hedge : Γ.edgeFinset.card = 12 := by
    rw [card_edgeFinset_genHamming 2 1 hr, hdim, genHammingBlockCount_def]; norm_num
  have hbounds := genHamming_rate_bounds hr (show 1 ≤ 1 by decide)
  have hlow : (3 / 8 : ℝ) =
      (1 - 1 / (2 : ℝ) ^ 2) * (1 - 1 / (2 : ℝ) ^ 1) ^ genHammingBlockCount 2 := by
    rw [genHammingBlockCount_def]; norm_num
  have hhigh : (1 - 1 / (2 : ℝ) ^ 2) = 3 / 4 := by norm_num
  refine ⟨hdim, hcard, cliqueFree_three_genHamming 2 1 hr, connected_genHamming 2 1 hr, hreg,
    hedge, isStorageCode_genHamming 2 1 hr, ?_, ?_⟩
  · rw [hlow]
    convert hbounds.1
  · rw [← hhigh]
    convert hbounds.2

/-- Joint intended-domain witness at `r = 3, k = 1`: in `𝔽₂^6`, `genHammingSet 3 1` has
cardinality `7`, defines a connected `7`-regular triangle-free Cayley graph on `64` vertices with
`224` edges, and its storage code has rate in `[7/64, 7/8]`. -/
theorem genHamming_r3_k1_witness :
    let hr : 1 ≤ 3 := by decide
    let S := genHammingSet 3 1 hr
    let Γ := addCayley (S : Set (Fin (genHammingDim 3 1) → ZMod 2))
    let C := (cosetParityMatrix Γ).checkedBy
    genHammingDim 3 1 = 6 ∧
      S.card = 7 ∧
      Γ.CliqueFree 3 ∧
      Γ.Connected ∧
      Γ.IsRegularOfDegree 7 ∧
      Γ.edgeFinset.card = 224 ∧
      IsStorageCode Γ (C : Set ((Fin (genHammingDim 3 1) → ZMod 2) → ZMod 2)) ∧
      (7 / 64 : ℝ) ≤ codeRate (ZMod 2) C ∧
      codeRate (ZMod 2) C ≤ 7 / 8 := by
  classical
  intro hr S Γ C
  have hdim : genHammingDim 3 1 = 6 := by
    rw [genHammingDim_def, genHammingBlockCount_def]; norm_num
  have hcard : S.card = 7 := by
    rw [card_genHammingSet 3 1 hr, genHammingBlockCount_def]; norm_num
  have hreg : Γ.IsRegularOfDegree 7 := by
    simpa [Γ, S, genHammingBlockCount_def] using isRegularOfDegree_genHamming 3 1 hr
  have hedge : Γ.edgeFinset.card = 224 := by
    rw [card_edgeFinset_genHamming 3 1 hr, hdim, genHammingBlockCount_def]; norm_num
  have hbounds := genHamming_rate_bounds hr (show 1 ≤ 1 by decide)
  have hlow : (7 / 64 : ℝ) =
      (1 - 1 / (2 : ℝ) ^ 3) * (1 - 1 / (2 : ℝ) ^ 1) ^ genHammingBlockCount 3 := by
    rw [genHammingBlockCount_def]; norm_num
  have hhigh : (1 - 1 / (2 : ℝ) ^ 3) = 7 / 8 := by norm_num
  refine ⟨hdim, hcard, cliqueFree_three_genHamming 3 1 hr, connected_genHamming 3 1 hr, hreg,
    hedge, isStorageCode_genHamming 3 1 hr, ?_, ?_⟩
  · rw [hlow]
    convert hbounds.1
  · rw [← hhigh]
    convert hbounds.2

end Witnesses

end Papers.arxiv_2301_01668

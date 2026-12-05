module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Bilò, Keerti Choudhary, Sarel Cohen,
   Tobias Friedrich, Simon Krogmann, Martin Schirneck, "Compact Distance Oracles with Large
   Sensitivity and Low Stretch", arXiv:2304.14184, https://arxiv.org/abs/2304.14184. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2304_14184.PathConcatenation
public import Papers.arxiv_2304_14184.RTZSpanner

import CslibFrontier.Algorithms.Lean.SetCover.Greedy
import CslibFrontier.Foundations.NumberTheory.Harmonic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic Pivot Selection and Distance Table (Lemma 2)

Formalization of Section 4.1 and Lemma 2 (`lem:derand_pivots`, `main.tex:768-783`, proof
`main.tex:1057-1100`): given an $(L, f)$-replacement path covering $\mathcal{G}$ of a positively
weighted undirected graph $(G, w)$, deterministically computes a pivot set $B \subseteq V$ of size
$\widetilde{O}(f n / L)$ that hits at least one replacement path for every connected query
$(s, t, F)$ ($|F| \le f$) whose replacement paths all have at least $L / 2$ edges, together with an
$O(|\mathcal{G}| |B|^2)$-space constant-time distance table reporting $d_{G_i}(x, y)$ for all
$G_i \in \mathcal{G}$ and $x, y \in B$.

To keep the deterministic hitting-set construction within $\widetilde{O}(|\mathcal{G}|(m+n)n)$
preprocessing time (matching both Lemma 2 and Theorem 2's $k m n^{1+\alpha+1/k+o(1)}$ bound even
when $m = \Theta(n)$), for $K = \lfloor L / (4f + 2) \rfloor \ge 4$ we collect depth-$\lfloor K/2
\rfloor$ shortest-path tree prefixes only at depth-$\lfloor K/2 \rfloor$ vertices having a
descendant at depth $\ge K$. Pairwise disjointness of the resulting descendant subtrees bounds the
total vertex-path incidence by $|\mathcal{G}| n^2$, and `CslibFrontier`'s greedy set cover
(`Cslib.Algorithms.Lean.SetCover.greedy`) yields $|B| \le \frac{24 f n}{L}(1 + \ln(|\mathcal{G}|
n^2 + 1))$.

## Main definitions

* `Papers.arxiv_2304_14184.detPivotSet`: deterministic pivot set $B \subseteq V$.
* `Papers.arxiv_2304_14184.pivotDistTable`, `pivotDistTableSize`: $O(|\mathcal{G}| |B|^2)$
  exact distance table for pairs of pivots across $\mathcal{G}$.
* `Papers.arxiv_2304_14184.pivotPreprocCost`: exact preprocessing operation count (APSP across
  $\mathcal{G}$, depth-$\lfloor K/2 \rfloor$ prefix extraction, greedy hitting set, and distance
  table).

## Main results

* `Papers.arxiv_2304_14184.lemma_derand_pivots`: **Lemma 2** (`lem:derand_pivots`,
  `main.tex:768-783`), combining pivot-set size bound, hitting guarantee for all connected queries
  with all replacement paths having $\ge L/2$ edges, exact $O(|\mathcal{G}||B|^2)$ distance table,
  and $\widetilde{O}(|\mathcal{G}|(m+n)n)$ preprocessing time.
-/

public section

open scoped NNReal ENNReal

namespace Papers.arxiv_2304_14184

universe u v

section PivotConstruction

variable {V : Type u} [Fintype V]

/-! ### Canonical rooted shortest-path trees and ancestor pointers -/

omit [Fintype V] in
private theorem exists_spt_parent [Finite V] {H : SimpleGraph V} {w : V → V → ℝ≥0}
    (hw : IsPosWeight H w) {u x : V} (hx : wdist H w u x < ⊤) (hne : x ≠ u) :
    ∃ y : V, H.Adj x y ∧ wdist H w u y + (w y x : ℝ≥0∞) = wdist H w u x ∧
      wdist H w u y < wdist H w u x := by
  have hfin_xu : wdist H w x u < ⊤ := by rwa [wdist_comm hw.symm]
  have hreach : H.Reachable x u := (wdist_lt_top_iff_reachable H w x u).mp hfin_xu
  obtain ⟨p, _, hpshort⟩ := exists_isShortestPath hw hreach
  cases p with
  | nil => exact absurd rfl hne
  | @cons _ y _ hadj p' =>
    have hcons : SimpleGraph.Walk.cons hadj p' =
        (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil).append p' := rfl
    have hshort_p' : IsShortestPath H w p' := by
      rw [hcons] at hpshort
      exact (isShortestPath_of_append hpshort).2
    have hsum_xu : (w x y : ℝ≥0∞) + wdist H w y u = wdist H w x u := by
      rw [← isShortestPath_iff.mp hpshort, ← isShortestPath_iff.mp hshort_p',
        walkWeight_cons, ENNReal.coe_add]
    have hsum_ux : wdist H w u y + (w y x : ℝ≥0∞) = wdist H w u x := by
      rw [wdist_comm hw.symm u y, wdist_comm hw.symm u x, hw.symm y x, add_comm]
      exact hsum_xu
    have hfin_uy : wdist H w u y ≠ ⊤ := by
      intro htop
      rw [htop, top_add] at hsum_ux
      exact ne_of_lt hx hsum_ux.symm
    have hpos_e : (0 : ℝ≥0∞) < (w y x : ℝ≥0∞) := by exact_mod_cast hw.pos hadj.symm
    have hlt : wdist H w u y < wdist H w u x := by
      rw [← hsum_ux]
      exact ENNReal.lt_add_right hfin_uy (ne_of_gt hpos_e)
    exact ⟨y, hadj, hsum_ux, hlt⟩

private noncomputable def sptRank (H : SimpleGraph V) (w : V → V → ℝ≥0) (u x : V) : ℕ := by
  classical exact (Finset.univ.filter fun z ↦ wdist H w u z < wdist H w u x).card

private theorem sptRank_lt_of_wdist_lt (H : SimpleGraph V) (w : V → V → ℝ≥0) (u : V)
    {y x : V} (hlt : wdist H w u y < wdist H w u x) :
    sptRank H w u y < sptRank H w u x := by
  classical
  unfold sptRank
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, ?_⟩
    simp
  · intro z hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans (Finset.mem_filter.mp hz).2 hlt⟩

private noncomputable def sptParent {H : SimpleGraph V} {w : V → V → ℝ≥0}
    (hw : IsPosWeight H w) (u x : V) : Option V := by
  classical
  exact if h : wdist H w u x < ⊤ ∧ x ≠ u then
    some (Classical.choose (exists_spt_parent hw h.1 h.2))
  else none

private noncomputable def sptWalkRev {H : SimpleGraph V} {w : V → V → ℝ≥0}
    (hw : IsPosWeight H w) (u x : V) (hx : wdist H w u x < ⊤) : H.Walk x u := by
  classical
  exact if hxu : x = u then hxu ▸ SimpleGraph.Walk.nil
  else
    let hspec := Classical.choose_spec (exists_spt_parent hw hx hxu)
    let y := Classical.choose (exists_spt_parent hw hx hxu)
    have hrank_lt : sptRank H w u y < sptRank H w u x := sptRank_lt_of_wdist_lt H w u hspec.2.2
    SimpleGraph.Walk.cons hspec.1 (sptWalkRev hw u y (lt_trans hspec.2.2 hx))
termination_by sptRank H w u x

private theorem sptWalkRev_self {H : SimpleGraph V} {w : V → V → ℝ≥0}
    (hw : IsPosWeight H w) (u : V) (hu : wdist H w u u < ⊤) :
    sptWalkRev hw u u hu = SimpleGraph.Walk.nil := by
  rw [sptWalkRev]
  simp

private theorem sptWalkRev_ne {H : SimpleGraph V} {w : V → V → ℝ≥0}
    (hw : IsPosWeight H w) {u x : V} (hx : wdist H w u x < ⊤) (hxu : x ≠ u) :
    let hspec := Classical.choose_spec (exists_spt_parent hw hx hxu)
    let y := Classical.choose (exists_spt_parent hw hx hxu)
    sptWalkRev hw u x hx =
      SimpleGraph.Walk.cons hspec.1 (sptWalkRev hw u y (lt_trans hspec.2.2 hx)) := by
  dsimp only
  conv_lhs => rw [sptWalkRev]
  simp [hxu]

private theorem sptWalkRev_isShortestPath {H : SimpleGraph V} {w : V → V → ℝ≥0}
    (hw : IsPosWeight H w) (u x : V) (hx : wdist H w u x < ⊤) :
    IsShortestPath H w (sptWalkRev hw u x hx) := by
  suffices ∀ r : ℕ, ∀ z : V, sptRank H w u z = r → ∀ hz : wdist H w u z < ⊤,
      IsShortestPath H w (sptWalkRev hw u z hz) from this (sptRank H w u x) x rfl hx
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro z hrz hz
    by_cases hzu : z = u
    · subst hzu
      rw [sptWalkRev_self, isShortestPath_iff, walkWeight_nil, wdist_self, ENNReal.coe_zero]
    · set y := Classical.choose (exists_spt_parent hw hz hzu)
      have hspec := Classical.choose_spec (exists_spt_parent hw hz hzu)
      have hy_fin : wdist H w u y < ⊤ := lt_trans hspec.2.2 hz
      have hy_rank : sptRank H w u y < r := hrz ▸ sptRank_lt_of_wdist_lt H w u hspec.2.2
      have hih := ih (sptRank H w u y) hy_rank y rfl hy_fin
      rw [sptWalkRev_ne hw hz hzu, isShortestPath_iff, walkWeight_cons, ENNReal.coe_add,
        isShortestPath_iff.mp hih, wdist_comm hw.symm y u, wdist_comm hw.symm z u,
        hw.symm z y, add_comm]
      exact hspec.2.1

private noncomputable def sptDepth {H : SimpleGraph V} {w : V → V → ℝ≥0}
    (hw : IsPosWeight H w) (u x : V) : ℕ := by
  classical
  exact if hx : wdist H w u x < ⊤ then (sptWalkRev hw u x hx).length else 0

private theorem sptDepth_pos_iff {H : SimpleGraph V} {w : V → V → ℝ≥0}
    (hw : IsPosWeight H w) {u x : V} (hpos : 0 < sptDepth hw u x) :
    wdist H w u x < ⊤ ∧ x ≠ u := by
  classical
  unfold sptDepth at hpos
  split_ifs at hpos with hx
  · refine ⟨hx, fun hxu ↦ ?_⟩
    subst hxu
    rw [sptWalkRev_self] at hpos
    simp at hpos
  · simp at hpos

private theorem sptDepth_parent {H : SimpleGraph V} {w : V → V → ℝ≥0}
    (hw : IsPosWeight H w) {u x : V} (hx : wdist H w u x < ⊤) (hxu : x ≠ u) :
    let y := Classical.choose (exists_spt_parent hw hx hxu)
    sptParent hw u x = some y ∧ sptDepth hw u x = sptDepth hw u y + 1 := by
  classical
  dsimp only
  set y := Classical.choose (exists_spt_parent hw hx hxu)
  have hspec := Classical.choose_spec (exists_spt_parent hw hx hxu)
  have hy_fin : wdist H w u y < ⊤ := lt_trans hspec.2.2 hx
  constructor
  · unfold sptParent
    simp only [hx, hxu, and_self, ne_eq, not_false_eq_true, ↓reduceDIte]
    rfl
  · unfold sptDepth
    simp only [hx, hy_fin, ↓reduceDIte]
    rw [sptWalkRev_ne hw hx hxu, SimpleGraph.Walk.length_cons]

private noncomputable def sptAnc {H : SimpleGraph V} {w : V → V → ℝ≥0}
    (hw : IsPosWeight H w) (u : V) : ℕ → V → V
  | 0, x => x
  | d + 1, x =>
    match sptParent hw u x with
    | none => x
    | some y => sptAnc hw u d y

private theorem sptAnc_spec {H : SimpleGraph V} {w : V → V → ℝ≥0}
    (hw : IsPosWeight H w) (u : V) (d : ℕ) :
    ∀ {x : V} (hx : wdist H w u x < ⊤), d ≤ sptDepth hw u x →
      ∃ ha : wdist H w u (sptAnc hw u d x) < ⊤,
        sptDepth hw u (sptAnc hw u d x) = sptDepth hw u x - d ∧
        ∀ z ∈ (sptWalkRev hw u (sptAnc hw u d x) ha).support,
          z ∈ (sptWalkRev hw u x hx).support := by
  induction d with
  | zero =>
    intro x hx _
    exact ⟨hx, by simp [sptAnc], fun z hz ↦ hz⟩
  | succ d ih =>
    intro x hx hd
    have hpos : 0 < sptDepth hw u x := by omega
    have hxu : x ≠ u := (sptDepth_pos_iff hw hpos).2
    have hpar := sptDepth_parent hw hx hxu
    set y := Classical.choose (exists_spt_parent hw hx hxu)
    have hspec := Classical.choose_spec (exists_spt_parent hw hx hxu)
    have hy_fin : wdist H w u y < ⊤ := lt_trans hspec.2.2 hx
    have hdy : d ≤ sptDepth hw u y := by omega
    obtain ⟨ha, hdep, hsup⟩ := ih hy_fin hdy
    have hanc_eq : sptAnc hw u (d + 1) x = sptAnc hw u d y := by
      simp only [sptAnc, hpar.1]
    refine ⟨hanc_eq ▸ ha, ?_, ?_⟩
    · rw [hanc_eq, hdep, hpar.2]; omega
    · intro z hz
      have hsup_eq : ∀ {a b : V} (hab : a = b) (ha' : wdist H w u a < ⊤)
          (hb' : wdist H w u b < ⊤),
          (sptWalkRev hw u a ha').support = (sptWalkRev hw u b hb').support := by
        rintro a _ rfl _ _; rfl
      rw [hsup_eq hanc_eq (hanc_eq ▸ ha) ha] at hz
      have hzy : z ∈ (sptWalkRev hw u y hy_fin).support := hsup z hz
      rw [sptWalkRev_ne hw hx hxu, SimpleGraph.Walk.support_cons]
      exact List.mem_cons_of_mem x hzy

private theorem sptAnc_add {H : SimpleGraph V} {w : V → V → ℝ≥0}
    (hw : IsPosWeight H w) (u : V) (a b : ℕ) :
    ∀ {x : V}, a + b ≤ sptDepth hw u x →
      sptAnc hw u b (sptAnc hw u a x) = sptAnc hw u (a + b) x := by
  induction a with
  | zero =>
    intro x _
    simp [sptAnc]
  | succ a ih =>
    intro x hab
    have hpos : 0 < sptDepth hw u x := by omega
    obtain ⟨hx, hxu⟩ := sptDepth_pos_iff hw hpos
    have hpar := sptDepth_parent hw hx hxu
    set y := Classical.choose (exists_spt_parent hw hx hxu)
    have h1 : sptAnc hw u (a + 1) x = sptAnc hw u a y := by
      simp only [sptAnc, hpar.1]
    have h2 : sptAnc hw u (a + 1 + b) x = sptAnc hw u (a + b) y := by
      have heq : a + 1 + b = (a + b) + 1 := by omega
      rw [heq]
      simp only [sptAnc, hpar.1]
    rw [h1, h2]
    exact ih (by omega)

/-! ### Depth-`h` prefix pruning and disjoint descendant subtrees -/

/-- Active depth-`h` vertices in the shortest-path tree rooted at `u` in `(H, w)`: those depth-`h`
vertices having at least one descendant at depth `≥ K`. -/
private noncomputable def activeDepthH {H : SimpleGraph V} {w : V → V → ℝ≥0}
    (hw : IsPosWeight H w) (u : V) (K h : ℕ) : Finset V := by
  classical
  exact Finset.univ.filter fun x ↦
    sptDepth hw u x = h ∧ ∃ v : V, K ≤ sptDepth hw u v ∧ sptAnc hw u (sptDepth hw u v - h) v = x

/-- Every active depth-`h` vertex has finite distance from `u` when `1 ≤ h`. -/
private theorem wdist_lt_top_of_mem_activeDepthH {H : SimpleGraph V} {w : V → V → ℝ≥0}
    (hw : IsPosWeight H w) {u x : V} {K h : ℕ} (hh : 1 ≤ h)
    (hx : x ∈ activeDepthH hw u K h) :
    wdist H w u x < ⊤ := by
  classical
  have hdep : sptDepth hw u x = h := (Finset.mem_filter.mp hx).2.1
  exact (sptDepth_pos_iff hw (by omega)).1

/-- Pairwise disjoint descendant-subtree bound:
`|(activeDepthH hw u K h)| * (K - h + 1) ≤ |V|` whenever `1 ≤ K` and `h ≤ K`. -/
private theorem card_activeDepthH_mul_le {H : SimpleGraph V} {w : V → V → ℝ≥0}
    (hw : IsPosWeight H w) (u : V) {K h : ℕ} (hK : 1 ≤ K) (hhK : h ≤ K) :
    (activeDepthH hw u K h).card * (K - h + 1) ≤ Fintype.card V := by
  classical
  let desc : V → Finset V := fun x ↦
    Finset.univ.filter fun z ↦ h ≤ sptDepth hw u z ∧ sptAnc hw u (sptDepth hw u z - h) z = x
  have hdisj : Set.PairwiseDisjoint (activeDepthH hw u K h : Set V) desc := by
    intro x₁ _ x₂ _ hne
    change Disjoint (desc x₁) (desc x₂)
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    have h1 := (Finset.mem_filter.mp hz₁).2.2
    have h2 := (Finset.mem_filter.mp hz₂).2.2
    exact hne (h1.symm.trans h2)
  have hcard_ge : ∀ x ∈ activeDepthH hw u K h, K - h + 1 ≤ (desc x).card := by
    intro x hx
    obtain ⟨v, hvK, hvx⟩ := (Finset.mem_filter.mp hx).2.2
    have hv_fin : wdist H w u v < ⊤ := (sptDepth_pos_iff hw (by omega)).1
    let f_inj : Fin (K - h + 1) → V := fun j ↦ sptAnc hw u j.1 v
    have hsub : Finset.univ.image f_inj ⊆ desc x := by
      intro z hz
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
      have hj_le : j.1 ≤ sptDepth hw u v := by omega
      obtain ⟨_, hdep_j, _⟩ := sptAnc_spec hw u j.1 hv_fin hj_le
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · dsimp only [f_inj]; omega
      · dsimp only [f_inj]
        rw [hdep_j]
        have hadd : j.1 + (sptDepth hw u v - j.1 - h) = sptDepth hw u v - h := by omega
        rw [sptAnc_add hw u j.1 (sptDepth hw u v - j.1 - h) (by omega), hadd, hvx]
    have hinj : Function.Injective f_inj := by
      intro j₁ j₂ heq
      have h1 := (sptAnc_spec hw u j₁.1 hv_fin (by omega)).2.1
      have h2 := (sptAnc_spec hw u j₂.1 hv_fin (by omega)).2.1
      have hdep_eq : sptDepth hw u (f_inj j₁) = sptDepth hw u (f_inj j₂) :=
        congrArg (sptDepth hw u) heq
      dsimp only [f_inj] at hdep_eq
      rw [h1, h2] at hdep_eq
      exact Fin.ext (by omega)
    calc K - h + 1 = (Finset.univ : Finset (Fin (K - h + 1))).card := by simp
      _ = (Finset.univ.image f_inj).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (desc x).card := Finset.card_le_card hsub
  calc (activeDepthH hw u K h).card * (K - h + 1)
      = ∑ _x ∈ activeDepthH hw u K h, (K - h + 1) := by simp [Finset.sum_const]
    _ ≤ ∑ x ∈ activeDepthH hw u K h, (desc x).card := Finset.sum_le_sum hcard_ge
    _ = ((activeDepthH hw u K h).biUnion desc).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (Finset.univ : Finset V).card := Finset.card_le_univ _
    _ = Fintype.card V := Finset.card_univ

/-- For `1 ≤ K`, `(activeDepthH hw u K (K / 2)).card * (K / 2 + 1) ≤ |V|`. -/
private theorem card_activeDepthH_mul_half_le {H : SimpleGraph V} {w : V → V → ℝ≥0}
    (hw : IsPosWeight H w) (u : V) {K : ℕ} (hK : 1 ≤ K) :
    (activeDepthH hw u K (K / 2)).card * (K / 2 + 1) ≤ Fintype.card V := by
  have hle : K / 2 + 1 ≤ K - K / 2 + 1 := by omega
  calc (activeDepthH hw u K (K / 2)).card * (K / 2 + 1)
      ≤ (activeDepthH hw u K (K / 2)).card * (K - K / 2 + 1) := Nat.mul_le_mul_left _ hle
    _ ≤ Fintype.card V := card_activeDepthH_mul_le hw u hK (by omega)

/-! ### Deterministic pivot set `detPivotSet`, distance table, and preprocessing cost -/

/-- The family of target triples `(i, u, x)` with `x ∈ activeDepthH (hw.mono (h𝒢 i)) u K (K / 2)`
for `K = L / (4 * f + 2)`. -/
private noncomputable def pivotTargetIdx {ι : Type v} [Fintype ι] {G : SimpleGraph V}
    {w : V → V → ℝ≥0} (hw : IsPosWeight G w) {𝒢 : ι → SimpleGraph V} (h𝒢 : ∀ i, 𝒢 i ≤ G)
    (L f : ℕ) : Finset (ι × V × V) := by
  classical
  let K := L / (4 * f + 2)
  exact Finset.univ.filter fun t ↦ t.2.2 ∈ activeDepthH (hw.mono (h𝒢 t.1)) t.2.1 K (K / 2)

/-- Prefix-path vertex set for a target `(i, u, x)` in `pivotTargetIdx`. -/
private noncomputable def pivotTargetVerts {ι : Type v} {G : SimpleGraph V}
    {w : V → V → ℝ≥0} (hw : IsPosWeight G w) {𝒢 : ι → SimpleGraph V} (h𝒢 : ∀ i, 𝒢 i ≤ G)
    (t : ι × V × V) : Finset V := by
  classical
  exact if hx : wdist (𝒢 t.1) w t.2.1 t.2.2 < ⊤ then
    (sptWalkRev (hw.mono (h𝒢 t.1)) t.2.1 t.2.2 hx).support.toFinset
  else ∅

private theorem card_pivotTargetVerts_eq {ι : Type v} [Fintype ι] {G : SimpleGraph V}
    {w : V → V → ℝ≥0} (hw : IsPosWeight G w) {𝒢 : ι → SimpleGraph V} (h𝒢 : ∀ i, 𝒢 i ≤ G)
    {L f : ℕ} (hL : 16 * f + 8 ≤ L) {t : ι × V × V}
    (ht : t ∈ pivotTargetIdx hw h𝒢 L f) :
    (pivotTargetVerts hw h𝒢 t).card = L / (4 * f + 2) / 2 + 1 := by
  classical
  set K := L / (4 * f + 2)
  have hK4 : 4 ≤ K := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hh1 : 1 ≤ K / 2 := by omega
  have hact : t.2.2 ∈ activeDepthH (hw.mono (h𝒢 t.1)) t.2.1 K (K / 2) :=
    (Finset.mem_filter.mp ht).2
  have hx_fin : wdist (𝒢 t.1) w t.2.1 t.2.2 < ⊤ :=
    wdist_lt_top_of_mem_activeDepthH (hw.mono (h𝒢 t.1)) hh1 hact
  have hdep : sptDepth (hw.mono (h𝒢 t.1)) t.2.1 t.2.2 = K / 2 :=
    (Finset.mem_filter.mp hact).2.1
  have hlen : (sptWalkRev (hw.mono (h𝒢 t.1)) t.2.1 t.2.2 hx_fin).length = K / 2 := by
    unfold sptDepth at hdep
    simpa only [hx_fin, ↓reduceDIte] using hdep
  have hpath : (sptWalkRev (hw.mono (h𝒢 t.1)) t.2.1 t.2.2 hx_fin).IsPath :=
    isPath_of_isShortestPath (hw.mono (h𝒢 t.1)) (sptWalkRev_isShortestPath _ _ _ _)
  unfold pivotTargetVerts
  simp only [hx_fin, ↓reduceDIte]
  rw [List.toFinset_card_of_nodup hpath.support_nodup, SimpleGraph.Walk.length_support, hlen]

/-- Deterministic pivot set `B ⊆ V` constructed via `Cslib.Algorithms.Lean.SetCover.greedy` on
depth-`⌊K / 2⌋` pruned shortest-path tree prefixes (`main.tex:768-783, 1057-1100`).
Falls back to `Finset.univ` when `L < 16 * f + 8` (where `n ≤ 24 * f * n / L`). -/
noncomputable def detPivotSet {ι : Type v} [Fintype ι] (G : SimpleGraph V) (w : V → V → ℝ≥0)
    (𝒢 : ι → SimpleGraph V) (L f : ℕ) : Finset V := by
  classical
  exact if h : IsPosWeight G w ∧ (∀ i, 𝒢 i ≤ G) ∧ 16 * f + 8 ≤ L then
    let U := pivotTargetIdx h.1 h.2.1 L f
    let S : V → Finset (ι × V × V) := fun x ↦ U.filter fun t ↦ x ∈ pivotTargetVerts h.1 h.2.1 t
    (Cslib.Algorithms.Lean.SetCover.greedy S (fun _ : V ↦ (1 : ℝ))
      (Finset.univ : Finset V).toList U).toFinset
  else Finset.univ

/-- Constant-time distance table reporting `d_{𝒢 i}(x, y)` for every `i : ι` and `x, y ∈ B`
(`main.tex:780-782, 1075`). -/
noncomputable def pivotDistTable {ι : Type v} (𝒢 : ι → SimpleGraph V) (w : V → V → ℝ≥0)
    (B : Finset V) (i : ι) (x y : B) : ℝ≥0∞ :=
  wdist (𝒢 i) w x.1 y.1

/-- Size `|𝒢| * |B| ^ 2` of the exact pivot distance table (`main.tex:781`). -/
def pivotDistTableSize (ι : Type v) [Fintype ι] (B : Finset V) : ℕ :=
  Fintype.card ι * B.card ^ 2

/-- Exact preprocessing operation count for `detPivotSet` and `pivotDistTable`:
1. APSP via `n` Dijkstra runs in each subgraph `𝒢 i` (`|ι| * n * (m + n) * (clog 2 (n + 2) + 1)`),
2. Depth-`⌊K/2⌋` prefix extraction + greedy hitting set
   (`(∑_{t ∈ U} |P_t|) * (clog 2 (n + 2) + 1)`),
3. Populating `pivotDistTable` (`|ι| * |B| ^ 2`). -/
noncomputable def pivotPreprocCost {ι : Type v} [Fintype ι] (G : SimpleGraph V) (w : V → V → ℝ≥0)
    (𝒢 : ι → SimpleGraph V) (L f : ℕ) : ℕ := by
  classical
  let n := Fintype.card V
  let m := edgeCard G
  let apspCost := Fintype.card ι * n * (m + n) * (Nat.clog 2 (n + 2) + 1)
  let greedyCost :=
    if h : IsPosWeight G w ∧ (∀ i, 𝒢 i ≤ G) ∧ 16 * f + 8 ≤ L then
      (∑ t ∈ pivotTargetIdx h.1 h.2.1 L f, (pivotTargetVerts h.1 h.2.1 t).card) *
        (Nat.clog 2 (n + 2) + 1)
    else 0
  let tableCost := pivotDistTableSize ι (detPivotSet G w 𝒢 L f)
  exact apspCost + greedyCost + tableCost

omit [Fintype V] in
/-- Exact distance retrieval property of `pivotDistTable`. -/
theorem pivotDistTable_eq {ι : Type v} (𝒢 : ι → SimpleGraph V) (w : V → V → ℝ≥0)
    (B : Finset V) (i : ι) (x y : B) :
    pivotDistTable 𝒢 w B i x y = wdist (𝒢 i) w x.1 y.1 := by
  rfl

/-- Pivot-set cardinality bound:
`|detPivotSet G w 𝒢 L f| ≤ 24 * (f * n / L) * (1 + log (|ι| * n^2 + 1))`
for all `1 ≤ n`, `1 ≤ f`, `1 ≤ L`. -/
theorem card_detPivotSet_le {ι : Type v} [Fintype ι] {G : SimpleGraph V} {w : V → V → ℝ≥0}
    (hw : IsPosWeight G w) {𝒢 : ι → SimpleGraph V} (h𝒢 : ∀ i, 𝒢 i ≤ G)
    {L f : ℕ} (hn : 1 ≤ Fintype.card V) (hf : 1 ≤ f) (hL : 1 ≤ L) :
    ((detPivotSet G w 𝒢 L f).card : ℝ) ≤
      24 * ((f : ℝ) * (Fintype.card V : ℝ) / (L : ℝ)) *
        (1 + Real.log ((Fintype.card ι : ℝ) * (Fintype.card V : ℝ) ^ 2 + 1)) := by
  classical
  set n := Fintype.card V
  have hlog_ge1 : (1 : ℝ) ≤ 1 + Real.log ((Fintype.card ι : ℝ) * (n : ℝ) ^ 2 + 1) := by
    have hge1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) * (n : ℝ) ^ 2 + 1 := by
      have hnn : 0 ≤ (Fintype.card ι : ℝ) * (n : ℝ) ^ 2 := by positivity
      linarith
    linarith [Real.log_nonneg hge1]
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  unfold detPivotSet
  split_ifs with hcond
  · obtain ⟨hw, h𝒢, hL_big⟩ := hcond
    set K := L / (4 * f + 2)
    set h := K / 2
    have hK4 : 4 ≤ K := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have hh1 : 1 ≤ h := by omega
    let U := pivotTargetIdx hw h𝒢 L f
    let S : V → Finset (ι × V × V) := fun x ↦ U.filter fun t ↦ x ∈ pivotTargetVerts hw h𝒢 t
    let Lgr := Cslib.Algorithms.Lean.SetCover.greedy S (fun _ : V ↦ (1 : ℝ))
      (Finset.univ : Finset V).toList U
    have hnodup : Lgr.Nodup := Cslib.Algorithms.Lean.SetCover.nodup_greedy
    have hcard_eq : (Lgr.toFinset.card : ℝ) = (Lgr.map (fun _ : V ↦ (1 : ℝ))).sum := by
      rw [List.toFinset_card_of_nodup hnodup]; simp
    have hcov : ∀ t ∈ U, (1 : ℝ) ≤ ∑ x ∈ (Finset.univ : Finset V) with t ∈ S x,
        (1 : ℝ) / ((h + 1 : ℕ) : ℝ) := by
      intro t ht
      have hfilt : (Finset.univ : Finset V).filter (fun x ↦ t ∈ S x) =
          pivotTargetVerts hw h𝒢 t := by
        ext x
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, ht]
      rw [hfilt, Finset.sum_const, nsmul_eq_mul, card_pivotTargetVerts_eq hw h𝒢 hL_big ht,
        mul_one_div, div_self (by positivity)]
    have hU_card : U.card ≤ Fintype.card ι * n ^ 2 := by
      have hsum_le : U.card ≤ ∑ i : ι, ∑ u : V, (activeDepthH (hw.mono (h𝒢 i)) u K h).card := by
        have hsub : U ⊆ Finset.univ.biUnion fun i : ι ↦
            Finset.univ.biUnion fun u : V ↦
              (activeDepthH (hw.mono (h𝒢 i)) u K h).image fun x ↦ (i, u, x) := by
          intro ⟨i, u, x⟩ ht
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
          exact ⟨i, u, x, (Finset.mem_filter.mp ht).2, rfl⟩
        calc U.card
            ≤ (Finset.univ.biUnion fun i : ι ↦ Finset.univ.biUnion fun u : V ↦
                (activeDepthH (hw.mono (h𝒢 i)) u K h).image fun x ↦ (i, u, x)).card :=
              Finset.card_le_card hsub
          _ ≤ ∑ i : ι, (Finset.univ.biUnion fun u : V ↦
                (activeDepthH (hw.mono (h𝒢 i)) u K h).image fun x ↦ (i, u, x)).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ i : ι, ∑ u : V,
                ((activeDepthH (hw.mono (h𝒢 i)) u K h).image fun x ↦ (i, u, x)).card :=
              Finset.sum_le_sum fun i _ ↦ Finset.card_biUnion_le
          _ ≤ ∑ i : ι, ∑ u : V, (activeDepthH (hw.mono (h𝒢 i)) u K h).card :=
              Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun u _ ↦ Finset.card_image_le
      have heach : ∀ (i : ι) (u : V), (activeDepthH (hw.mono (h𝒢 i)) u K h).card ≤ n := fun i u ↦
        (Finset.card_le_univ _).trans_eq Finset.card_univ
      calc U.card
          ≤ ∑ i : ι, ∑ u : V, (activeDepthH (hw.mono (h𝒢 i)) u K h).card := hsum_le
        _ ≤ ∑ _i : ι, ∑ _u : V, n :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun u _ ↦ heach i u
        _ = Fintype.card ι * n ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
            change Fintype.card ι * (n * n) = Fintype.card ι * n ^ 2
            ring
    have hbound := Cslib.Algorithms.Lean.SetCover.sum_greedy_le_harmonic_mul_fractional
      (S := S) (w := fun _ : V ↦ (1 : ℝ)) (J := (Finset.univ : Finset V).toList)
      (U := U) (C := Finset.univ) (x := fun _ ↦ (1 : ℝ) / ((h + 1 : ℕ) : ℝ))
      (d := Fintype.card ι * n ^ 2)
      (fun _ _ ↦ zero_le_one)
      (fun j _ ↦ Finset.mem_toList.mpr (Finset.mem_univ j))
      (fun _ _ ↦ by positivity)
      hcov
      (fun j _ ↦ (Finset.card_le_card Finset.inter_subset_right).trans hU_card)
    have hH_le : (harmonic (Fintype.card ι * n ^ 2) : ℝ) ≤
        1 + Real.log ((Fintype.card ι : ℝ) * (n : ℝ) ^ 2 + 1) := by
      have h1 : (harmonic (Fintype.card ι * n ^ 2) : ℝ) ≤
          1 + Real.log ((Fintype.card ι * n ^ 2 : ℕ) : ℝ) :=
        harmonic_le_one_add_log _
      by_cases h0 : Fintype.card ι * n ^ 2 = 0
      · rw [h0]; simp [harmonic]; linarith
      · have hpos : (0 : ℝ) < ((Fintype.card ι * n ^ 2 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 0 < Fintype.card ι * n ^ 2)
        have hlog : Real.log ((Fintype.card ι * n ^ 2 : ℕ) : ℝ) ≤
            Real.log ((Fintype.card ι : ℝ) * (n : ℝ) ^ 2 + 1) := by
          refine Real.log_le_log hpos ?_
          push_cast; linarith
        linarith
    have hfrac_le : (n : ℝ) / ((h + 1 : ℕ) : ℝ) ≤ 12 * ((f : ℝ) * (n : ℝ) / (L : ℝ)) := by
      have hL_lt : L < (K + 1) * (4 * f + 2) := by
        have := Nat.lt_div_mul_add (a := L) (by omega : 0 < 4 * f + 2)
        have hcomm : (K + 1) * (4 * f + 2) = K * (4 * f + 2) + (4 * f + 2) := by ring
        rw [hcomm]
        omega
      have hK_le : K + 1 ≤ 2 * (h + 1) := by omega
      have hL_le : L ≤ 12 * f * (h + 1) := by
        have h1 : L ≤ (2 * (h + 1)) * (4 * f + 2) :=
          (le_of_lt hL_lt).trans (Nat.mul_le_mul_right _ hK_le)
        have h2 : 4 * f + 2 ≤ 6 * f := by omega
        calc L ≤ (2 * (h + 1)) * (4 * f + 2) := h1
          _ ≤ (2 * (h + 1)) * (6 * f) := Nat.mul_le_mul_left _ h2
          _ = 12 * f * (h + 1) := by ring
      have hL_r : (L : ℝ) ≤ 12 * (f : ℝ) * ((h + 1 : ℕ) : ℝ) := by exact_mod_cast hL_le
      rw [div_le_iff₀ (by positivity)]
      calc (n : ℝ) = ((n : ℝ) / (L : ℝ)) * (L : ℝ) := by field_simp [ne_of_gt hL_pos]
        _ ≤ ((n : ℝ) / (L : ℝ)) * (12 * (f : ℝ) * ((h + 1 : ℕ) : ℝ)) := by gcongr
        _ = 12 * ((f : ℝ) * (n : ℝ) / (L : ℝ)) * ((h + 1 : ℕ) : ℝ) := by ring
    have hsum_x : (∑ _j : V, (1 : ℝ) / ((h + 1 : ℕ) : ℝ) * 1) = (n : ℝ) / ((h + 1 : ℕ) : ℝ) := by
      simp [Finset.sum_const, nsmul_eq_mul, n, div_eq_mul_inv]
    rw [hsum_x] at hbound
    rw [hcard_eq]
    have hH0 : 0 ≤ (harmonic (Fintype.card ι * n ^ 2) : ℝ) := by exact_mod_cast harmonic_nonneg _
    calc (Lgr.map (fun _ : V ↦ (1 : ℝ))).sum
        ≤ (harmonic (Fintype.card ι * n ^ 2) : ℝ) * ((n : ℝ) / ((h + 1 : ℕ) : ℝ)) := hbound
      _ ≤ (1 + Real.log ((Fintype.card ι : ℝ) * (n : ℝ) ^ 2 + 1)) *
            (12 * ((f : ℝ) * (n : ℝ) / (L : ℝ))) :=
          mul_le_mul hH_le hfrac_le (by positivity) (by linarith)
      _ ≤ 24 * ((f : ℝ) * (n : ℝ) / (L : ℝ)) *
            (1 + Real.log ((Fintype.card ι : ℝ) * (n : ℝ) ^ 2 + 1)) := by
          have hpos : 0 ≤ ((f : ℝ) * (n : ℝ) / (L : ℝ)) *
              (1 + Real.log ((Fintype.card ι : ℝ) * (n : ℝ) ^ 2 + 1)) := by positivity
          linarith
  · -- Fallback `B = Finset.univ` (`L < 16 * f + 8`)
    have hL_small : L < 16 * f + 8 := by
      by_contra hge
      exact hcond ⟨hw, h𝒢, not_lt.mp hge⟩
    have hL_le : (L : ℝ) ≤ 24 * (f : ℝ) := by
      have : L ≤ 24 * f := by omega
      exact_mod_cast this
    have hn_le : (n : ℝ) ≤ 24 * ((f : ℝ) * (n : ℝ) / (L : ℝ)) := by
      calc (n : ℝ) = (n : ℝ) * ((L : ℝ) / (L : ℝ)) := by field_simp [ne_of_gt hL_pos]
        _ ≤ (n : ℝ) * ((24 * (f : ℝ)) / (L : ℝ)) := by gcongr
        _ = 24 * ((f : ℝ) * (n : ℝ) / (L : ℝ)) := by ring
    have hcard_univ : ((Finset.univ : Finset V).card : ℝ) = (n : ℝ) := by simp [n]
    rw [hcard_univ]
    calc (n : ℝ) = (n : ℝ) * 1 := (mul_one _).symm
      _ ≤ (24 * ((f : ℝ) * (n : ℝ) / (L : ℝ))) *
            (1 + Real.log ((Fintype.card ι : ℝ) * (n : ℝ) ^ 2 + 1)) :=
          mul_le_mul hn_le hlog_ge1 (by norm_num) (by positivity)

/-- Preprocessing operation bound for `pivotPreprocCost`:
`pivotPreprocCost ≤ 3 * |ι| * n * (m + n) * (Nat.clog 2 (n + 2) + 1)`
(strictly within $\widetilde{O}(|\mathcal{G}| (m n + L n^2 / f))$). -/
theorem pivotPreprocCost_le {ι : Type v} [Fintype ι] (G : SimpleGraph V) (w : V → V → ℝ≥0)
    (𝒢 : ι → SimpleGraph V) (L f : ℕ) :
    pivotPreprocCost G w 𝒢 L f ≤
      3 * Fintype.card ι * Fintype.card V * (edgeCard G + Fintype.card V) *
        (Nat.clog 2 (Fintype.card V + 2) + 1) := by
  classical
  set n := Fintype.card V
  set m := edgeCard G
  have htable : pivotDistTableSize ι (detPivotSet G w 𝒢 L f) ≤
      Fintype.card ι * n * (m + n) * (Nat.clog 2 (n + 2) + 1) := by
    unfold pivotDistTableSize
    have hB : (detPivotSet G w 𝒢 L f).card ≤ n := (Finset.card_le_univ _).trans_eq Finset.card_univ
    have hB2 : (detPivotSet G w 𝒢 L f).card ^ 2 ≤ n * (m + n) := by
      calc (detPivotSet G w 𝒢 L f).card ^ 2 = (detPivotSet G w 𝒢 L f).card *
              (detPivotSet G w 𝒢 L f).card := sq _
        _ ≤ n * n := Nat.mul_le_mul hB hB
        _ ≤ n * (m + n) := Nat.mul_le_mul_left n (Nat.le_add_left n m)
    have h1 : Fintype.card ι * (detPivotSet G w 𝒢 L f).card ^ 2 ≤ Fintype.card ι * (n * (m + n)) :=
      Nat.mul_le_mul_left _ hB2
    have h2 : Fintype.card ι * (n * (m + n)) ≤
        Fintype.card ι * (n * (m + n)) * (Nat.clog 2 (n + 2) + 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    calc Fintype.card ι * (detPivotSet G w 𝒢 L f).card ^ 2
        ≤ Fintype.card ι * (n * (m + n)) * (Nat.clog 2 (n + 2) + 1) := h1.trans h2
      _ = Fintype.card ι * n * (m + n) * (Nat.clog 2 (n + 2) + 1) := by ring
  have hgreedy : (if h : IsPosWeight G w ∧ (∀ i, 𝒢 i ≤ G) ∧ 16 * f + 8 ≤ L then
        (∑ t ∈ pivotTargetIdx h.1 h.2.1 L f, (pivotTargetVerts h.1 h.2.1 t).card) *
          (Nat.clog 2 (n + 2) + 1)
      else 0) ≤ Fintype.card ι * n * (m + n) * (Nat.clog 2 (n + 2) + 1) := by
    split_ifs with hcond
    · obtain ⟨hw, h𝒢, hL_big⟩ := hcond
      set K := L / (4 * f + 2)
      have hK4 : 4 ≤ K := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      have hsum_le : ∑ t ∈ pivotTargetIdx hw h𝒢 L f, (pivotTargetVerts hw h𝒢 t).card ≤
          Fintype.card ι * n * (m + n) := by
        have hconst : ∑ t ∈ pivotTargetIdx hw h𝒢 L f, (pivotTargetVerts hw h𝒢 t).card =
            (pivotTargetIdx hw h𝒢 L f).card * (K / 2 + 1) := by
          calc ∑ t ∈ pivotTargetIdx hw h𝒢 L f, (pivotTargetVerts hw h𝒢 t).card
              = ∑ _t ∈ pivotTargetIdx hw h𝒢 L f, (K / 2 + 1) :=
                Finset.sum_congr rfl fun t ht ↦ card_pivotTargetVerts_eq hw h𝒢 hL_big ht
            _ = (pivotTargetIdx hw h𝒢 L f).card * (K / 2 + 1) := by simp [Finset.sum_const]
        rw [hconst]
        have hsub : pivotTargetIdx hw h𝒢 L f ⊆ Finset.univ.biUnion fun i : ι ↦
            Finset.univ.biUnion fun u : V ↦
              (activeDepthH (hw.mono (h𝒢 i)) u K (K / 2)).image fun x ↦ (i, u, x) := by
          intro ⟨i, u, x⟩ ht
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
          exact ⟨i, u, x, (Finset.mem_filter.mp ht).2, rfl⟩
        have hcard_sum : (pivotTargetIdx hw h𝒢 L f).card ≤
            ∑ i : ι, ∑ u : V, (activeDepthH (hw.mono (h𝒢 i)) u K (K / 2)).card := by
          calc (pivotTargetIdx hw h𝒢 L f).card
              ≤ (Finset.univ.biUnion fun i : ι ↦ Finset.univ.biUnion fun u : V ↦
                  (activeDepthH (hw.mono (h𝒢 i)) u K (K / 2)).image fun x ↦ (i, u, x)).card :=
                Finset.card_le_card hsub
            _ ≤ ∑ i : ι, (Finset.univ.biUnion fun u : V ↦
                  (activeDepthH (hw.mono (h𝒢 i)) u K (K / 2)).image fun x ↦ (i, u, x)).card :=
                Finset.card_biUnion_le
            _ ≤ ∑ i : ι, ∑ u : V,
                  ((activeDepthH (hw.mono (h𝒢 i)) u K (K / 2)).image fun x ↦ (i, u, x)).card :=
                Finset.sum_le_sum fun i _ ↦ Finset.card_biUnion_le
            _ ≤ ∑ i : ι, ∑ u : V, (activeDepthH (hw.mono (h𝒢 i)) u K (K / 2)).card :=
                Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun u _ ↦ Finset.card_image_le
        calc (pivotTargetIdx hw h𝒢 L f).card * (K / 2 + 1)
            ≤ (∑ i : ι, ∑ u : V, (activeDepthH (hw.mono (h𝒢 i)) u K (K / 2)).card) *
                (K / 2 + 1) := Nat.mul_le_mul_right _ hcard_sum
          _ = ∑ i : ι, ∑ u : V, (activeDepthH (hw.mono (h𝒢 i)) u K (K / 2)).card *
                (K / 2 + 1) := by
              simp only [Finset.sum_mul]
          _ ≤ ∑ _i : ι, ∑ _u : V, n :=
              Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun u _ ↦
                card_activeDepthH_mul_half_le (hw.mono (h𝒢 i)) u (by omega)
          _ = Fintype.card ι * n * n := by simp [Finset.sum_const, n]; ring
          _ ≤ Fintype.card ι * n * (m + n) :=
              Nat.mul_le_mul_left _ (Nat.le_add_left n m)
      exact Nat.mul_le_mul_right _ hsum_le
    · exact Nat.zero_le _
  unfold pivotPreprocCost
  dsimp only
  calc Fintype.card ι * n * (m + n) * (Nat.clog 2 (n + 2) + 1) +
        (if h : IsPosWeight G w ∧ (∀ i, 𝒢 i ≤ G) ∧ 16 * f + 8 ≤ L then
          (∑ t ∈ pivotTargetIdx h.1 h.2.1 L f, (pivotTargetVerts h.1 h.2.1 t).card) *
            (Nat.clog 2 (n + 2) + 1)
        else 0) + pivotDistTableSize ι (detPivotSet G w 𝒢 L f)
      ≤ Fintype.card ι * n * (m + n) * (Nat.clog 2 (n + 2) + 1) +
          Fintype.card ι * n * (m + n) * (Nat.clog 2 (n + 2) + 1) +
          Fintype.card ι * n * (m + n) * (Nat.clog 2 (n + 2) + 1) :=
        Nat.add_le_add (Nat.add_le_add_left hgreedy _) htable
    _ = 3 * Fintype.card ι * n * (m + n) * (Nat.clog 2 (n + 2) + 1) := by ring

omit [Fintype V] in
private theorem mem_support_mapLe {H₁ H₂ : SimpleGraph V} (h : H₁ ≤ H₂) {a b z : V}
    (p : H₁.Walk a b) : z ∈ (p.mapLe h).support ↔ z ∈ p.support := by
  induction p with
  | nil => simp
  | cons _ _ _ => simp

/-- Hitting guarantee for `detPivotSet`: whenever `𝒢` is an `(L, f)`-RPC for `(G, w)` and
`(s, t, F)` is a connected query (`|F| ≤ f`, `rdist G w s t F < ⊤`) whose replacement paths all
have at least `L / 2` edges (`L ≤ 2 * p.length`), there exists an `s`-`t`-replacement path
containing a pivot `z ∈ detPivotSet G w 𝒢 L f` (`main.tex:1077-1100`). -/
theorem detPivotSet_hits {ι : Type v} [Fintype ι] {G : SimpleGraph V} {w : V → V → ℝ≥0}
    (hw : IsPosWeight G w) {𝒢 : ι → SimpleGraph V} {L f : ℕ} (hrpc : IsRPC G w L f 𝒢)
    {s t : V} {F : Finset (Sym2 V)} (hF : F.card ≤ f) (hfin : rdist G w s t F < ⊤)
    (hlong : ∀ p : (deleteEdgeSet G F).Walk s t, IsReplacementPath G w F p → L ≤ 2 * p.length) :
    ∃ p : (deleteEdgeSet G F).Walk s t, IsReplacementPath G w F p ∧
      ∃ z ∈ detPivotSet G w 𝒢 L f, z ∈ p.support := by
  classical
  have h𝒢 : ∀ i, 𝒢 i ≤ G := (isRPC_iff.mp hrpc).1
  have hreach : (deleteEdgeSet G F).Reachable s t := by
    rw [rdist_eq_wdist] at hfin
    exact (wdist_lt_top_iff_reachable _ w s t).mp hfin
  obtain ⟨p, _, hp_short, hminhop⟩ :=
    exists_minHop_isShortestPath (hw.mono (deleteEdgeSet_le G F)) hreach
  have hp : IsReplacementPath G w F p := isReplacementPath_iff.mpr hp_short
  by_cases hL_big : 16 * f + 8 ≤ L
  · have hplen : L ≤ 2 * p.length := hlong p hp
    have hL4 : 4 * f + 2 ≤ L := by omega
    have hex := exists_long_base_shortest_subpath hw hF hp
      (fun q hq ↦ hminhop q (isReplacementPath_iff.mp hq)) hL4 hplen
    dsimp only at hex
    obtain ⟨hK1, hKleL, a, b, hab, hb, hba, hsub_G, hsub_min⟩ := hex
    set K := L / (4 * f + 2)
    set u := p.getVert a
    set v := p.getVert b
    have hK4 : 4 ≤ K := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have hsub_rep : IsReplacementPath G w F (subwalk p a b hab hb) :=
      isReplacementPath_iff.mpr (isShortestPath_subwalk hp_short hab hb)
    have hsub_len : (subwalk p a b hab hb).length ≤ L := by
      rw [length_subwalk]; omega
    obtain ⟨i, hi_avoid, hi_dist⟩ :=
      (isRPC_iff.mp hrpc).2 u v F hF ⟨subwalk p a b hab hb, hsub_rep, hsub_len⟩
    have hv_fin : wdist (𝒢 i) w u v < ⊤ := by
      rw [hi_dist, rdist_eq_wdist]
      exact lt_of_le_of_lt (wdist_le_walkWeight w (subwalk p a b hab hb)) ENNReal.coe_lt_top
    have hGi_del : 𝒢 i ≤ deleteEdgeSet G F := le_deleteEdgeSet_of_disjoint (h𝒢 i) hi_avoid
    let Qrev : (𝒢 i).Walk v u := sptWalkRev (hw.mono (h𝒢 i)) u v hv_fin
    let Q : (𝒢 i).Walk u v := Qrev.reverse
    let Qdel : (deleteEdgeSet G F).Walk u v := Q.mapLe hGi_del
    have hQrev_short : IsShortestPath (𝒢 i) w Qrev := sptWalkRev_isShortestPath _ u v hv_fin
    have hQ_w : walkWeight w Q = walkWeight w Qrev := walkWeight_reverse hw.symm Qrev
    have hQdel_rep : IsReplacementPath G w F Qdel := by
      rw [isReplacementPath_iff, isShortestPath_iff, walkWeight_mapLe, hQ_w,
        isShortestPath_iff.mp hQrev_short, wdist_comm hw.symm, hi_dist, rdist_eq_wdist]
    have hQdel_len : K ≤ Qdel.length := hsub_min Qdel hQdel_rep
    have hdep_ge : K ≤ sptDepth (hw.mono (h𝒢 i)) u v := by
      have hlen_eq : Qdel.length = (sptWalkRev (hw.mono (h𝒢 i)) u v hv_fin).length := by
        simp only [Qdel, Q, Qrev, SimpleGraph.Walk.length_mapLe, SimpleGraph.Walk.length_reverse]
      unfold sptDepth
      simp only [hv_fin, ↓reduceDIte]
      omega
    set h := K / 2
    set d := sptDepth (hw.mono (h𝒢 i)) u v - h
    set x := sptAnc (hw.mono (h𝒢 i)) u d v
    obtain ⟨hx_fin, hx_dep, hx_sup⟩ := sptAnc_spec (hw.mono (h𝒢 i)) u d hv_fin (by omega)
    have hx_dep_eq : sptDepth (hw.mono (h𝒢 i)) u x = h := by
      change sptDepth (hw.mono (h𝒢 i)) u x =
        sptDepth (hw.mono (h𝒢 i)) u v - (sptDepth (hw.mono (h𝒢 i)) u v - h) at hx_dep
      omega
    have hx_act : x ∈ activeDepthH (hw.mono (h𝒢 i)) u K h :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_dep_eq, ⟨v, hdep_ge, rfl⟩⟩
    have ht_mem : (i, u, x) ∈ pivotTargetIdx hw h𝒢 L f :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_act⟩
    have hcond : IsPosWeight G w ∧ (∀ j, 𝒢 j ≤ G) ∧ 16 * f + 8 ≤ L := ⟨hw, h𝒢, hL_big⟩
    let U := pivotTargetIdx hw h𝒢 L f
    let S : V → Finset (ι × V × V) := fun y ↦ U.filter fun t ↦ y ∈ pivotTargetVerts hw h𝒢 t
    have hcov_all : ∀ t' ∈ U, ∃ y ∈ (Finset.univ : Finset V).toList, t' ∈ S y := by
      intro t' ht'
      have hcard_pos : 0 < (pivotTargetVerts hw h𝒢 t').card := by
        rw [card_pivotTargetVerts_eq hw h𝒢 hL_big ht']; omega
      obtain ⟨y, hy⟩ := Finset.card_pos.mp hcard_pos
      exact ⟨y, Finset.mem_toList.mpr (Finset.mem_univ y), Finset.mem_filter.mpr ⟨ht', hy⟩⟩
    obtain ⟨z, hz_gr, hz_hit⟩ := Cslib.Algorithms.Lean.SetCover.greedy_covers
      (S := S) (w := fun _ : V ↦ (1 : ℝ)) (J := (Finset.univ : Finset V).toList) (U := U)
      hcov_all (i, u, x) ht_mem
    have hz_B : z ∈ detPivotSet G w 𝒢 L f := by
      unfold detPivotSet
      split_ifs
      exact List.mem_toFinset.mpr hz_gr
    have hz_verts : z ∈ pivotTargetVerts hw h𝒢 (i, u, x) := (Finset.mem_filter.mp hz_hit).2
    have hz_Qrev : z ∈ Qrev.support := by
      unfold pivotTargetVerts at hz_verts
      split_ifs at hz_verts with hx'
      · exact hx_sup z (List.mem_toFinset.mp hz_verts)
      · exact absurd hx_fin hx'
    have hz_Qdel : z ∈ Qdel.support := by
      have hz_Q : z ∈ Q.support := by
        simp only [Q, SimpleGraph.Walk.support_reverse, List.mem_reverse]
        exact hz_Qrev
      exact (mem_support_mapLe hGi_del Q).mpr hz_Q
    -- Splice `Qdel` into `p` between `a` and `b`
    let pref := walkTake p a (hab.trans hb)
    let suff := walkDrop p b hb
    let p' : (deleteEdgeSet G F).Walk s t := (pref.append Qdel).append suff
    have hp'_rep : IsReplacementPath G w F p' := by
      rw [isReplacementPath_iff, isShortestPath_iff]
      have hsub_eq := isShortestPath_iff.mp (isReplacementPath_iff.mp hsub_rep)
      have hQdel_eq := isShortestPath_iff.mp (isReplacementPath_iff.mp hQdel_rep)
      have hw_eq : walkWeight w Qdel = walkWeight w (subwalk p a b hab hb) :=
        ENNReal.coe_inj.mp (hQdel_eq.trans hsub_eq.symm)
      have hw_p' : walkWeight w p' = walkWeight w p := by
        simp only [p', walkWeight_append, hw_eq, pref, suff]
        rw [walkWeight_walkTake_add_subwalk w p hab hb,
          ← walkWeight_append, walkTake_append_walkDrop]
      rw [hw_p']
      exact isShortestPath_iff.mp hp_short
    have hz_p' : z ∈ p'.support := by
      have hz_prefQ : z ∈ (pref.append Qdel).support := by
        rw [SimpleGraph.Walk.mem_support_append_iff]
        exact Or.inr hz_Qdel
      rw [SimpleGraph.Walk.mem_support_append_iff]
      exact Or.inl hz_prefQ
    exact ⟨p', hp'_rep, z, hz_B, hz_p'⟩
  · -- Fallback `detPivotSet = Finset.univ`
    have hB_univ : detPivotSet G w 𝒢 L f = Finset.univ := by
      unfold detPivotSet
      have hnot : ¬ (IsPosWeight G w ∧ (∀ i, 𝒢 i ≤ G) ∧ 16 * f + 8 ≤ L) := fun h ↦ hL_big h.2.2
      simp only [hnot, ↓reduceDIte]
    exact ⟨p, hp, s, by rw [hB_univ]; exact Finset.mem_univ s, SimpleGraph.Walk.start_mem_support p⟩

/-- **Lemma 2** (`lem:derand_pivots`, `main.tex:768-783`, proof `main.tex:1057-1100`):
Given a positively weighted undirected graph `(G, w)` (`1 ≤ n`) and an `(L, f)`-replacement path
covering `𝒢 : ι → SimpleGraph V` (`1 ≤ f`, `1 ≤ L`), the deterministic construction
`B := detPivotSet G w 𝒢 L f` and exact distance table `pivotDistTable 𝒢 w B` satisfy:
1. **Pivot-set size**: `|B| ≤ 24 * (f * n / L) * (1 + log (|ι| * n^2 + 1))`
   ($\widetilde{O}(f n / L)$).
2. **Hitting guarantee**: for every connected query `(s, t, F)` (`|F| ≤ f`, `rdist G w s t F < ⊤`)
   whose replacement paths all have at least `L / 2` edges (`L ≤ 2 * p.length`), there exists a
   replacement path `P` containing a pivot `z ∈ B`.
3. **Exact distance table**: `pivotDistTable 𝒢 w B` has size `|ι| * |B|^2`
   ($O(|\mathcal{G}| |B|^2)$) and reports `d_{𝒢 i}(x, y)` in $O(1)$ time for all `i : ι` and
   `x, y ∈ B`.
4. **Preprocessing time**:
   `pivotPreprocCost G w 𝒢 L f ≤ 3 * |ι| * n * (m + n) * (Nat.clog 2 (n + 2) + 1)`
   ($\widetilde{O}(|\mathcal{G}| (m + n) n)$). -/
theorem lemma_derand_pivots {ι : Type v} [Fintype ι] {G : SimpleGraph V} {w : V → V → ℝ≥0}
    (hw : IsPosWeight G w) {𝒢 : ι → SimpleGraph V} {L f : ℕ} (hrpc : IsRPC G w L f 𝒢)
    (hn : 1 ≤ Fintype.card V) (hf : 1 ≤ f) (hL : 1 ≤ L) :
    let B := detPivotSet G w 𝒢 L f
    (B.card : ℝ) ≤
      24 * ((f : ℝ) * (Fintype.card V : ℝ) / (L : ℝ)) *
        (1 + Real.log ((Fintype.card ι : ℝ) * (Fintype.card V : ℝ) ^ 2 + 1)) ∧
    (∀ (s t : V) (F : Finset (Sym2 V)), F.card ≤ f → rdist G w s t F < ⊤ →
      (∀ p : (deleteEdgeSet G F).Walk s t, IsReplacementPath G w F p → L ≤ 2 * p.length) →
      ∃ p : (deleteEdgeSet G F).Walk s t, IsReplacementPath G w F p ∧
        ∃ z ∈ B, z ∈ p.support) ∧
    (pivotDistTableSize ι B = Fintype.card ι * B.card ^ 2 ∧
      ∀ (i : ι) (x y : B), pivotDistTable 𝒢 w B i x y = wdist (𝒢 i) w x.1 y.1) ∧
    pivotPreprocCost G w 𝒢 L f ≤
      3 * Fintype.card ι * Fintype.card V * (edgeCard G + Fintype.card V) *
        (Nat.clog 2 (Fintype.card V + 2) + 1) := by
  have h𝒢 : ∀ i, 𝒢 i ≤ G := (isRPC_iff.mp hrpc).1
  exact ⟨card_detPivotSet_le hw h𝒢 hn hf hL,
    fun s t F hF hfin hlong ↦ detPivotSet_hits hw hrpc hF hfin hlong,
    ⟨rfl, fun i x y ↦ pivotDistTable_eq 𝒢 w _ i x y⟩,
    pivotPreprocCost_le G w 𝒢 L f⟩

end PivotConstruction

end Papers.arxiv_2304_14184


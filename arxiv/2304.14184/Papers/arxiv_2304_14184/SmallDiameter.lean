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

public import Papers.arxiv_2304_14184.Asymptotics
public import Papers.arxiv_2304_14184.DeterministicRPC
public import Papers.arxiv_2304_14184.PathConcatenation

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small-Diameter Distance Sensitivity Oracles (Theorem 1 & Corollary 1)

Formalization of Section 3 (`main.tex:515-735`), Theorem 1 (`thm:small_diameter`,
`main.tex:378-393`), and Corollary 1 (`cor:polylog_diameter`, `main.tex:397-402`):

1. **Randomized small-diameter $f$-DSO** (`main.tex:528-638`): pairs Weimann–Yuster's randomized
   $(L, f)$-RPC (`randRPCPMF`) with compatible Roditty–Thorup–Zwick $(2k-1)$-spanners and
   $O(\log\log n)$-query distance oracles (`cappedSpanner`, `cappedQueryTimed`) and FKS static
   spanner dictionaries (`spanner_fks_dictionary`). By Lemma 1 (`lemma_spanner_proxy`) and Afek et
   al.'s hop-diameter bound (`hopDiameter_deleteEdgeSet_le`), setting $L = \min(n, (f+1)D + f)$
   achieves stretch $2k - 1$ with probability $\ge 1 - n^{-c}$, worst-case space
   $D^f k n^{1+1/k+o(1)}$, preprocessing time $D^f k m n^{1/k+o(1)}$, and query time
   $D^f n^{o(1)}$.
2. **Deterministic small-diameter $f$-DSO** (`main.tex:640-735`): replaces the randomized RPC and
   spanner dictionaries with Karthik–Parter's deterministic $(L, f)$-RPC (`detRPCSubgraph`,
   `detRPCQueryIndices`, `detRPCQueryGenCost`) backed by the Lin–Al-Naffouri–Han–Chung additive
   FFT, achieving deterministic stretch $2k - 1$, space $D^{f+1} k n^{1+1/k+o(1)}$, preprocessing
   time $D^{f+1} k m n^{1/k+o(1)}$, and worst-case query time
   $O(f^3 D \frac{\log n \log \log n}{\log D})$ for $D \ge 2$.
3. **Polylogarithmic hop diameter** (`cor:polylog_diameter`, `main.tex:397-402`): specializes the
   deterministic $f$-DSO to $D \le C_D (\log n)^d$, obtaining space $k n^{1+1/k+o(1)}$,
   preprocessing time $k m n^{1/k+o(1)}$, and $\widetilde{O}(1)$ query time.

## Main definitions

* `Papers.arxiv_2304_14184.IsSublogRatio`: asymptotic condition $f(n) = o(\log n / \log \log n)$.
* `Papers.arxiv_2304_14184.smallDiamL`: hop-length threshold $L = \min(n, (f+1)D + f)$.
* `Papers.arxiv_2304_14184.randSmallDiamQueryTimed`, `randSmallDiamQuery`,
  `randSmallDiamSpace`, `randSmallDiamPreprocCost`, `randSmallDiamSuccessProb`.
* `Papers.arxiv_2304_14184.detSmallDiamQueryTimed`, `detSmallDiamQuery`,
  `detSmallDiamSpace`, `detSmallDiamPreprocCost`.

## Main results

* `Papers.arxiv_2304_14184.eventually_subpoly_of_isSublogRatio`: general $n^{o(1)}$ bound when
  $f(n) = o(\log n / \log \log n)$.
* `Papers.arxiv_2304_14184.theorem_small_diameter`: **Theorem 1** (`thm:small_diameter`,
  `main.tex:378-393`).
* `Papers.arxiv_2304_14184.corollary_polylog_diameter`: **Corollary 1** (`cor:polylog_diameter`,
  `main.tex:397-402`).
-/

public section

open scoped NNReal ENNReal

namespace Papers.arxiv_2304_14184

universe u

/-! ### Shared hop-length threshold and path-length bound -/

/-- Effective hop-length threshold $L = \min(n, (f + 1) D + f)$ for a graph on `n` vertices with
hop diameter `D` under up to `f` edge failures (`main.tex:626-630`). -/
def smallDiamL (n f D : ℕ) : ℕ :=
  min n ((f + 1) * D + f)

/-- `2 ≤ smallDiamL n f D` whenever `2 ≤ n`, `1 ≤ f`, and `1 ≤ D`. -/
theorem two_le_smallDiamL {n f D : ℕ} (hn : 2 ≤ n) (hf : 1 ≤ f) (hD : 1 ≤ D) :
    2 ≤ smallDiamL n f D := by
  unfold smallDiamL
  have : 2 ≤ (f + 1) * D + f := by nlinarith
  exact le_min hn this

/-- `smallDiamL n f D ≤ 3 * f * D` whenever `1 ≤ f` and `1 ≤ D`. -/
theorem smallDiamL_le_three_mul {n f D : ℕ} (hf : 1 ≤ f) (hD : 1 ≤ D) :
    smallDiamL n f D ≤ 3 * f * D := by
  unfold smallDiamL
  refine (min_le_right _ _).trans ?_
  nlinarith

private theorem replacement_path_length_le_smallDiamL {V : Type u} [Fintype V]
    {G : SimpleGraph V} {w : V → V → ℝ≥0} (hw : IsPosWeight G w) {D f : ℕ}
    (hD : HasHopDiameter G w D) {F : Finset (Sym2 V)} (hF : F.card ≤ f)
    {s t : V} {p : (deleteEdgeSet G F).Walk s t} (hp : IsReplacementPath G w F p) :
    p.length ≤ smallDiamL (Fintype.card V) f D := by
  unfold smallDiamL
  refine le_min ?_ ((hasHopDiameter_iff.mp (hopDiameter_deleteEdgeSet_le hw hD hF)) s t p
    (isReplacementPath_iff.mp hp))
  have hpath : p.IsPath :=
    isPath_of_isShortestPath (hw.mono (deleteEdgeSet_le G F)) (isReplacementPath_iff.mp hp)
  have hlt : p.length < Fintype.card V := by
    have hnodup : p.support.Nodup := hpath.support_nodup
    have hlen_sup : p.support.length = p.length + 1 := SimpleGraph.Walk.length_support p
    have hle_card : p.support.length ≤ Fintype.card V := by
      classical
      calc p.support.length = p.support.toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
        _ ≤ Finset.univ.card := Finset.card_le_univ _
        _ = Fintype.card V := Finset.card_univ
    omega
  omega

/-! ### Part 1: Randomized small-diameter $f$-DSO (`main.tex:528-638`) -/

section RandomizedSmallDiameter

variable {V : Type u} [Fintype V]

/-- Executable step-counted query for the randomized small-diameter $f$-DSO
(`main.tex:608-624`): given sampled deletion masks `ω : Fin r → (EdgeType G → Bool)`, scans each
sampled spanner `S_i = cappedSpanner G_i w k`, checks whether `F ∩ E(S_i) = ∅` via `3 * |F|`
FKS-dictionary probes (`spanner_fks_dictionary`), evaluates `cappedQueryTimed G_i w k s t` on
surviving spanners, and returns the minimum distance estimate together with total query steps. -/
noncomputable def randSmallDiamQueryTimed (G : SimpleGraph V) (w : V → V → ℝ≥0)
    (k : ℕ) {r : ℕ} (ω : Fin r → (EdgeType G → Bool))
    (s t : V) (F : Finset (Sym2 V)) : ℝ≥0∞ × ℕ := by
  classical
  let Gi : Fin r → SimpleGraph V := randSubgraphFamily G ω
  let Si : Fin r → SimpleGraph V := fun i ↦ cappedSpanner (Gi i) w k
  let ok : Fin r → Bool := fun i ↦ decide (∀ e ∈ F, e ∉ (Si i).edgeSet)
  let ans : ℝ≥0∞ := ⨅ i ∈ Finset.univ.filter (fun i ↦ ok i = true), cappedQuery (Gi i) w k s t
  let steps : ℕ :=
    ∑ i : Fin r, (3 * F.card + (if ok i then (cappedQueryTimed (Gi i) w k s t).2 else 0) + 1)
  exact (ans, steps)

/-- Distance estimate returned by `randSmallDiamQueryTimed`. -/
noncomputable def randSmallDiamQuery (G : SimpleGraph V) (w : V → V → ℝ≥0)
    (k : ℕ) {r : ℕ} (ω : Fin r → (EdgeType G → Bool))
    (s t : V) (F : Finset (Sym2 V)) : ℝ≥0∞ :=
  (randSmallDiamQueryTimed G w k ω s t F).1

/-- Total space of the randomized small-diameter $f$-DSO for sample `ω` (`main.tex:555-562`):
for each sampled subgraph `G_i`, stores the capped distance oracle (`cappedSpace`) and the
associated FKS static spanner dictionary (`≤ 5 * edgeCard S_i + 2` cells). -/
noncomputable def randSmallDiamSpace (G : SimpleGraph V) (w : V → V → ℝ≥0)
    (k : ℕ) {r : ℕ} (ω : Fin r → (EdgeType G → Bool)) : ℕ :=
  ∑ i : Fin r,
    (cappedSpace (randSubgraphFamily G ω i) w k +
      (5 * edgeCard (cappedSpanner (randSubgraphFamily G ω i) w k) + 2))

/-- Total preprocessing operation count of the randomized small-diameter $f$-DSO for sample `ω`
(`main.tex:560-561`). -/
noncomputable def randSmallDiamPreprocCost (G : SimpleGraph V) (w : V → V → ℝ≥0)
    (k : ℕ) {r : ℕ} (ω : Fin r → (EdgeType G → Bool)) : ℕ :=
  ∑ i : Fin r,
    (edgeCard G + Fintype.card V +
      cappedPreprocCost (randSubgraphFamily G ω i) w k +
      (edgeCard (cappedSpanner (randSubgraphFamily G ω i) w k) + 1) *
        (Nat.clog 2 (Fintype.card V + 2) + 1))

/-- Exact probability under `randRPCPMF` (`L = smallDiamL n f D`, `r` samples) that the randomized
small-diameter oracle `randSmallDiamQuery G w k ω` is a valid `(2k - 1)`-stretch `f`-DSO. -/
noncomputable def randSmallDiamSuccessProb (G : SimpleGraph V) (w : V → V → ℝ≥0)
    (k f D r : ℕ) : ℝ :=
  randRPCEventProb G (smallDiamL (Fintype.card V) f D) r
    (fun ω ↦ IsFDSO G w f ((2 * k - 1 : ℕ) : ℝ≥0∞) (randSmallDiamQuery G w k ω))

/-- Whenever `randSubgraphFamily G ω` is a `(smallDiamL n f D, f)`-RPC,
`randSmallDiamQuery G w k ω` is a `(2k - 1)`-stretch `f`-DSO (`main.tex:621-630`, Lemma 1 +
Afek et al. Theorem 2). -/
theorem randSmallDiamQuery_isFDSO_of_isRPC {G : SimpleGraph V} {w : V → V → ℝ≥0}
    (hw : IsPosWeight G w) {k f D r : ℕ} (hk : 1 ≤ k) (hD : HasHopDiameter G w D)
    {ω : Fin r → (EdgeType G → Bool)}
    (hrpc : IsRPC G w (smallDiamL (Fintype.card V) f D) f (randSubgraphFamily G ω)) :
    IsFDSO G w f ((2 * k - 1 : ℕ) : ℝ≥0∞) (randSmallDiamQuery G w k ω) := by
  classical
  rw [isFDSO_iff]
  intro s t F hF
  have hQ_eq : randSmallDiamQuery G w k ω s t F =
      ⨅ i ∈ Finset.univ.filter (fun i : Fin r ↦
        decide (∀ e ∈ F, e ∉ (cappedSpanner (randSubgraphFamily G ω i) w k).edgeSet) = true),
        cappedQuery (randSubgraphFamily G ω i) w k s t := rfl
  rw [hQ_eq]
  constructor
  · refine le_iInf fun i ↦ le_iInf fun hi ↦ ?_
    have hdisj : ∀ e ∈ F, e ∉ (cappedSpanner (randSubgraphFamily G ω i) w k).edgeSet :=
      of_decide_eq_true (Finset.mem_filter.mp hi).2
    have hGi_le := randSubgraphFamily_le G ω i
    exact (lemma_spanner_proxy hGi_le (capped_compatible (hw.mono hGi_le) hk) s t F hdisj).1
  · by_cases htop : rdist G w s t F = ⊤
    · rw [htop]
      have hne : ((2 * k - 1 : ℕ) : ℝ≥0∞) ≠ 0 := by
        exact_mod_cast (by omega : 2 * k - 1 ≠ 0)
      rw [ENNReal.mul_top hne]
      exact le_top
    · have hlt : wdist (deleteEdgeSet G F) w s t < ⊤ := by
        rwa [← rdist_eq_wdist, lt_top_iff_ne_top]
      have hreach : (deleteEdgeSet G F).Reachable s t :=
        (wdist_lt_top_iff_reachable _ w s t).mp hlt
      obtain ⟨p, _, hp⟩ := exists_isShortestPath (hw.mono (deleteEdgeSet_le G F)) hreach
      have hrep : IsReplacementPath G w F p := isReplacementPath_iff.mpr hp
      have hlen : p.length ≤ smallDiamL (Fintype.card V) f D :=
        replacement_path_length_le_smallDiamL hw hD hF hrep
      obtain ⟨i, hi_avoid, hi_dist⟩ :=
        (isRPC_iff.mp hrpc).2 s t F hF ⟨p, hrep, hlen⟩
      have hGi_le := randSubgraphFamily_le G ω i
      have hcomp := capped_compatible (hw.mono hGi_le) hk
      have hSi_le : cappedSpanner (randSubgraphFamily G ω i) w k ≤ randSubgraphFamily G ω i :=
        (isCompatibleSpannerOracle_iff.mp hcomp).1
      have hSi_avoid : ∀ e ∈ F, e ∉ (cappedSpanner (randSubgraphFamily G ω i) w k).edgeSet :=
        fun e heF heS ↦ hi_avoid e heF (SimpleGraph.edgeSet_mono hSi_le heS)
      have hi_mem : i ∈ Finset.univ.filter (fun j : Fin r ↦
          decide (∀ e ∈ F, e ∉ (cappedSpanner (randSubgraphFamily G ω j) w k).edgeSet) = true) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, decide_eq_true hSi_avoid⟩
      calc (⨅ j ∈ Finset.univ.filter (fun j : Fin r ↦
              decide (∀ e ∈ F, e ∉ (cappedSpanner (randSubgraphFamily G ω j) w k).edgeSet) = true),
              cappedQuery (randSubgraphFamily G ω j) w k s t)
          ≤ cappedQuery (randSubgraphFamily G ω i) w k s t := iInf₂_le i hi_mem
        _ ≤ ((2 * k - 1 : ℕ) : ℝ≥0∞) * wdist (randSubgraphFamily G ω i) w s t :=
            (lemma_spanner_proxy hGi_le hcomp s t F hSi_avoid).2
        _ = ((2 * k - 1 : ℕ) : ℝ≥0∞) * rdist G w s t F := by rw [hi_dist]

/-- High-probability correctness of the randomized small-diameter $f$-DSO (`main.tex:388, 621-637`):
for `r ≥ randRPCSampleCount n (smallDiamL n f D) f c`, `randSmallDiamQuery` is a valid
`(2k - 1)`-stretch `f`-DSO with probability at least `1 - n ^ (-c)` under `randRPCPMF`. -/
theorem randSmallDiam_whp {G : SimpleGraph V} {w : V → V → ℝ≥0}
    (hw : IsPosWeight G w) (hn : 2 ≤ Fintype.card V) {k f D r : ℕ}
    (hk : 1 ≤ k) (hf : 1 ≤ f) (hD1 : 1 ≤ D) (hD : HasHopDiameter G w D)
    {c : ℝ} (hr : randRPCSampleCount (Fintype.card V) (smallDiamL (Fintype.card V) f D) f c ≤ r) :
    1 - (Fintype.card V : ℝ) ^ (-c) ≤ randSmallDiamSuccessProb G w k f D r := by
  classical
  have hL : 2 ≤ smallDiamL (Fintype.card V) f D := two_le_smallDiamL hn hf hD1
  have hwhp := randRPC_whp G w hn hL (c := c) hr
  exact hwhp.trans
    (randRPCSuccessProb_le_eventProb fun ω h ↦ randSmallDiamQuery_isFDSO_of_isRPC hw hk hD h)

/-- Worst-case space bound for `randSmallDiamSpace` across all realizations `ω`. -/
theorem randSmallDiamSpace_le (G : SimpleGraph V) (w : V → V → ℝ≥0) {k r : ℕ}
    (hk : 1 ≤ k) (hn : 1 ≤ Fintype.card V) (ω : Fin r → (EdgeType G → Bool)) :
    (randSmallDiamSpace G w k ω : ℝ) ≤
      (r : ℝ) * (38 * (k : ℝ) * (Fintype.card V : ℝ) *
        (Fintype.card V : ℝ) ^ ((1 : ℝ) / (k : ℝ)) * (1 + Real.log (Fintype.card V))) := by
  set n := Fintype.card V
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hpow1 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := Real.one_le_rpow hn1 (by positivity)
  have hlog1 : (1 : ℝ) ≤ 1 + Real.log (n : ℝ) := by linarith [Real.log_nonneg hn1]
  have h2_le : (2 : ℝ) ≤ 2 * (k : ℝ) * (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
      (1 + Real.log (n : ℝ)) := by
    have hkn : (1 : ℝ) ≤ (k : ℝ) * (n : ℝ) := by nlinarith
    have hpl : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) * (1 + Real.log (n : ℝ)) := by nlinarith
    nlinarith
  unfold randSmallDiamSpace
  rw [Nat.cast_sum]
  calc ∑ i : Fin r, ((cappedSpace (randSubgraphFamily G ω i) w k +
          (5 * edgeCard (cappedSpanner (randSubgraphFamily G ω i) w k) + 2) : ℕ) : ℝ)
      ≤ ∑ _i : Fin r, (38 * (k : ℝ) * (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
          (1 + Real.log (n : ℝ))) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        push_cast
        have hsp := cappedSpace_le (randSubgraphFamily G ω i) w hk hn
        have hed := cappedSpanner_edgeCard_le (randSubgraphFamily G ω i) w hk hn
        linarith
    _ = (r : ℝ) * (38 * (k : ℝ) * (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
          (1 + Real.log (n : ℝ))) := by
        simp [Finset.sum_const, nsmul_eq_mul]

/-- Worst-case preprocessing operation bound for `randSmallDiamPreprocCost` across all `ω`. -/
theorem randSmallDiamPreprocCost_le (G : SimpleGraph V) (w : V → V → ℝ≥0) {k r : ℕ}
    (hk : 1 ≤ k) (hn : 1 ≤ Fintype.card V) (ω : Fin r → (EdgeType G → Bool)) :
    (randSmallDiamPreprocCost G w k ω : ℝ) ≤
      (r : ℝ) * (23 * (k : ℝ) * ((edgeCard G + Fintype.card V : ℕ) : ℝ) *
        (Fintype.card V : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
        (1 + Real.log (Fintype.card V)) * ((Nat.clog 2 (Fintype.card V + 2) + 1 : ℕ) : ℝ)) := by
  classical
  set n := Fintype.card V
  set m := edgeCard G
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hpow1 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := Real.one_le_rpow hn1 (by positivity)
  have hlog1 : (1 : ℝ) ≤ 1 + Real.log (n : ℝ) := by linarith [Real.log_nonneg hn1]
  have hcl1 : (1 : ℝ) ≤ ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 1 ≤ Nat.clog 2 (n + 2) + 1)
  have hmn_ge_n : (n : ℝ) ≤ ((m + n : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left n m
  have hmn1 : (1 : ℝ) ≤ ((m + n : ℕ) : ℝ) := le_trans hn1 hmn_ge_n
  unfold randSmallDiamPreprocCost
  rw [Nat.cast_sum]
  calc ∑ i : Fin r, ((m + n + cappedPreprocCost (randSubgraphFamily G ω i) w k +
          (edgeCard (cappedSpanner (randSubgraphFamily G ω i) w k) + 1) *
            (Nat.clog 2 (n + 2) + 1) : ℕ) : ℝ)
      ≤ ∑ _i : Fin r, (23 * (k : ℝ) * ((m + n : ℕ) : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
          (1 + Real.log (n : ℝ)) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ)) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hm_sub : edgeCard (randSubgraphFamily G ω i) ≤ m := by
          unfold m
          rw [edgeCard_eq, edgeCard_eq]
          exact Finset.card_le_card fun e he ↦
            (Set.mem_toFinset).mpr (SimpleGraph.edgeSet_mono (randSubgraphFamily_le G ω i)
              (Set.mem_toFinset.mp he))
        have hcp := cappedPreprocCost_le (randSubgraphFamily G ω i) w hk hn
        have hcp' : (cappedPreprocCost (randSubgraphFamily G ω i) w k : ℝ) ≤
            17 * (k : ℝ) * ((m + n : ℕ) : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
              (1 + Real.log (n : ℝ)) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) := by
          refine hcp.trans ?_
          have hle : ((edgeCard (randSubgraphFamily G ω i) + n : ℕ) : ℝ) ≤ ((m + n : ℕ) : ℝ) := by
            exact_mod_cast Nat.add_le_add_right hm_sub n
          gcongr
        have hed := cappedSpanner_edgeCard_le (randSubgraphFamily G ω i) w hk hn
        have hprod_ge1 : (1 : ℝ) ≤ (k : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
            (1 + Real.log (n : ℝ)) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) := by
          have h1 : (1 : ℝ) ≤ (k : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by nlinarith
          have h2 : (1 : ℝ) ≤ (1 + Real.log (n : ℝ)) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) := by
            nlinarith
          nlinarith
        have hbase_ge : ((m + n : ℕ) : ℝ) ≤ (k : ℝ) * ((m + n : ℕ) : ℝ) *
            (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) * (1 + Real.log (n : ℝ)) *
              ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) := by
          have := mul_le_mul_of_nonneg_left hprod_ge1 (Nat.cast_nonneg (α := ℝ) (m + n))
          linarith
        have hdict_le : ((edgeCard (cappedSpanner (randSubgraphFamily G ω i) w k) + 1 : ℕ) : ℝ) *
            ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) ≤
            5 * (k : ℝ) * ((m + n : ℕ) : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
              (1 + Real.log (n : ℝ)) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) := by
          have hed1 : ((edgeCard (cappedSpanner (randSubgraphFamily G ω i) w k) + 1 : ℕ) : ℝ) ≤
              5 * (k : ℝ) * ((m + n : ℕ) : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
                (1 + Real.log (n : ℝ)) := by
            rw [Nat.cast_add, Nat.cast_one]
            have h1 : (1 : ℝ) ≤ (k : ℝ) * ((m + n : ℕ) : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
                (1 + Real.log (n : ℝ)) := by
              have ha : (1 : ℝ) ≤ (k : ℝ) * ((m + n : ℕ) : ℝ) := by nlinarith
              have hb : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) * (1 + Real.log (n : ℝ)) := by
                nlinarith
              nlinarith
            have h4 : 4 * (k : ℝ) * (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
                (1 + Real.log (n : ℝ)) ≤
                4 * (k : ℝ) * ((m + n : ℕ) : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
                  (1 + Real.log (n : ℝ)) := by gcongr
            linarith
          have := mul_le_mul_of_nonneg_right hed1
            (Nat.cast_nonneg (α := ℝ) (Nat.clog 2 (n + 2) + 1))
          linarith
        have hcast : ((m + n + cappedPreprocCost (randSubgraphFamily G ω i) w k +
            (edgeCard (cappedSpanner (randSubgraphFamily G ω i) w k) + 1) *
              (Nat.clog 2 (n + 2) + 1) : ℕ) : ℝ) =
            ((m + n : ℕ) : ℝ) + (cappedPreprocCost (randSubgraphFamily G ω i) w k : ℝ) +
              ((edgeCard (cappedSpanner (randSubgraphFamily G ω i) w k) + 1 : ℕ) : ℝ) *
                ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) := by
          push_cast; ring
        rw [hcast]
        linarith
    _ = (r : ℝ) * (23 * (k : ℝ) * ((m + n : ℕ) : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
          (1 + Real.log (n : ℝ)) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ)) := by
        simp [Finset.sum_const, nsmul_eq_mul]

/-- Worst-case query step bound for `randSmallDiamQueryTimed`. -/
theorem randSmallDiamQueryTimed_steps_le (G : SimpleGraph V) (w : V → V → ℝ≥0)
    (k : ℕ) {r f : ℕ} (ω : Fin r → (EdgeType G → Bool))
    (s t : V) {F : Finset (Sym2 V)} (hF : F.card ≤ f) :
    (randSmallDiamQueryTimed G w k ω s t F).2 ≤
      r * (3 * f + 4 * (Nat.clog 2 (max 1 (Nat.clog 2 (Fintype.card V + 1))) + 1) + 1) := by
  classical
  unfold randSmallDiamQueryTimed
  dsimp only
  calc ∑ i : Fin r, (3 * F.card +
          (if decide (∀ e ∈ F, e ∉ (cappedSpanner (randSubgraphFamily G ω i) w k).edgeSet)
           then (cappedQueryTimed (randSubgraphFamily G ω i) w k s t).2 else 0) + 1)
      ≤ ∑ _i : Fin r,
          (3 * f + 4 * (Nat.clog 2 (max 1 (Nat.clog 2 (Fintype.card V + 1))) + 1) + 1) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hq := cappedQueryTimed_steps_le (randSubgraphFamily G ω i) w k s t
        split_ifs <;> omega
    _ = r * (3 * f + 4 * (Nat.clog 2 (max 1 (Nat.clog 2 (Fintype.card V + 1))) + 1) + 1) := by
        simp [Finset.sum_const]

end RandomizedSmallDiameter

/-! ### Part 2: Deterministic small-diameter $f$-DSO (`main.tex:640-735`) -/

section DeterministicSmallDiameter

variable {V : Type u} [Fintype V]

/-- Executable step-counted query for the deterministic small-diameter $f$-DSO
(`main.tex:728-734`): uses Karthik–Parter's on-the-fly subfamily generator
`detRPCQueryIndices` to obtain `q = ℓ` relevant subgraphs and queries `cappedQueryTimed` on each
of them. -/
noncomputable def detSmallDiamQueryTimed (G : SimpleGraph V) (w : V → V → ℝ≥0)
    (k f D : ℕ) (hn : 2 ≤ Fintype.card V) (hf : 1 ≤ f) (hD1 : 1 ≤ D)
    (s t : V) (F : Finset (Sym2 V)) (hF : F.card ≤ f) : ℝ≥0∞ × ℕ :=
  let L := smallDiamL (Fintype.card V) f D
  let hL : 2 ≤ L := two_le_smallDiamL hn hf hD1
  let idxs := detRPCQueryIndices G L f hf hL F hF
  let ans : ℝ≥0∞ :=
    ⨅ j : Fin (detRPCAlphabet (edgeCard G) L f),
      cappedQuery (detRPCSubgraph G L f hf hL (idxs j)) w k s t
  let steps : ℕ :=
    detRPCQueryGenCost G L f hf hL F +
      (∑ j : Fin (detRPCAlphabet (edgeCard G) L f),
        (cappedQueryTimed (detRPCSubgraph G L f hf hL (idxs j)) w k s t).2) +
      detRPCAlphabet (edgeCard G) L f
  (ans, steps)

/-- Distance estimate returned by `detSmallDiamQueryTimed` (totalized to `⊤` if `|F| > f`). -/
noncomputable def detSmallDiamQuery (G : SimpleGraph V) (w : V → V → ℝ≥0)
    (k f D : ℕ) (hn : 2 ≤ Fintype.card V) (hf : 1 ≤ f) (hD1 : 1 ≤ D)
    (s t : V) (F : Finset (Sym2 V)) : ℝ≥0∞ :=
  if hF : F.card ≤ f then (detSmallDiamQueryTimed G w k f D hn hf hD1 s t F hF).1 else ⊤

/-- Total space of the deterministic small-diameter $f$-DSO (`main.tex:726`). -/
noncomputable def detSmallDiamSpace (G : SimpleGraph V) (w : V → V → ℝ≥0)
    (k f D : ℕ) (hn : 2 ≤ Fintype.card V) (hf : 1 ≤ f) (hD1 : 1 ≤ D) : ℕ := by
  classical
  let L := smallDiamL (Fintype.card V) f D
  let hL : 2 ≤ L := two_le_smallDiamL hn hf hD1
  let _ : Fintype (DetRPCIdx (edgeCard G) L f) := Fintype.ofFinite _
  exact ∑ idx : DetRPCIdx (edgeCard G) L f,
    cappedSpace (detRPCSubgraph G L f hf hL idx) w k

/-- Total preprocessing operation count of the deterministic small-diameter $f$-DSO
(`main.tex:709-725`). -/
noncomputable def detSmallDiamPreprocCost (G : SimpleGraph V) (w : V → V → ℝ≥0)
    (k f D : ℕ) (hn : 2 ≤ Fintype.card V) (hf : 1 ≤ f) (hD1 : 1 ≤ D) : ℕ := by
  classical
  let L := smallDiamL (Fintype.card V) f D
  let hL : 2 ≤ L := two_le_smallDiamL hn hf hD1
  let _ : Fintype (DetRPCIdx (edgeCard G) L f) := Fintype.ofFinite _
  let encCost : ℕ :=
    ∑ e : EdgeType G,
      (lchEncodeTimed (one_le_detRPCFieldExp (edgeCard G) L f)
        (detRPCMsgLen (edgeCard G) L f) (detRPCMsgLen_le_pow hf hL)
        (detRPCEdgeMsg G L f e)).2
  exact encCost +
    ∑ idx : DetRPCIdx (edgeCard G) L f,
      (edgeCard G + Fintype.card V + cappedPreprocCost (detRPCSubgraph G L f hf hL idx) w k)

/-- Deterministic `(2k - 1)`-stretch correctness of `detSmallDiamQuery` (`main.tex:728-734`). -/
theorem detSmallDiamQuery_isFDSO {G : SimpleGraph V} {w : V → V → ℝ≥0}
    (hw : IsPosWeight G w) {k f D : ℕ} (hn : 2 ≤ Fintype.card V) (hk : 1 ≤ k)
    (hf : 1 ≤ f) (hD1 : 1 ≤ D) (hD : HasHopDiameter G w D) :
    IsFDSO G w f ((2 * k - 1 : ℕ) : ℝ≥0∞) (detSmallDiamQuery G w k f D hn hf hD1) := by
  rw [isFDSO_iff]
  intro s t F hF
  unfold detSmallDiamQuery
  simp only [hF, ↓reduceDIte]
  unfold detSmallDiamQueryTimed
  dsimp only
  set L := smallDiamL (Fintype.card V) f D
  have hL : 2 ≤ L := two_le_smallDiamL hn hf hD1
  have hsound := detRPC_queryIndices_sound G w hf hL F hF
  constructor
  · refine le_iInf fun j ↦ ?_
    have hSub_le := detRPCSubgraph_le G L f hf hL (detRPCQueryIndices G L f hf hL F hF j)
    have hcomp := capped_compatible (hw.mono hSub_le) hk
    have hdo := isDistanceOracle_iff.mp hcomp.isDistanceOracle s t
    exact (rdist_le_wdist_of_disjoint hSub_le (hsound.1 j) s t).trans hdo.1
  · by_cases htop : rdist G w s t F = ⊤
    · rw [htop]
      have hne : ((2 * k - 1 : ℕ) : ℝ≥0∞) ≠ 0 := by
        exact_mod_cast (by omega : 2 * k - 1 ≠ 0)
      rw [ENNReal.mul_top hne]
      exact le_top
    · have hlt : wdist (deleteEdgeSet G F) w s t < ⊤ := by
        rwa [← rdist_eq_wdist, lt_top_iff_ne_top]
      have hreach : (deleteEdgeSet G F).Reachable s t :=
        (wdist_lt_top_iff_reachable _ w s t).mp hlt
      obtain ⟨p, _, hp⟩ := exists_isShortestPath (hw.mono (deleteEdgeSet_le G F)) hreach
      have hrep : IsReplacementPath G w F p := isReplacementPath_iff.mpr hp
      have hlen : p.length ≤ L := replacement_path_length_le_smallDiamL hw hD hF hrep
      obtain ⟨j, hj_dist⟩ := hsound.2 s t ⟨p, hrep, hlen⟩
      have hSub_le := detRPCSubgraph_le G L f hf hL (detRPCQueryIndices G L f hf hL F hF j)
      have hcomp := capped_compatible (hw.mono hSub_le) hk
      have hdo := isDistanceOracle_iff.mp hcomp.isDistanceOracle s t
      calc (⨅ j' : Fin (detRPCAlphabet (edgeCard G) L f),
              cappedQuery (detRPCSubgraph G L f hf hL
                (detRPCQueryIndices G L f hf hL F hF j')) w k s t)
          ≤ cappedQuery (detRPCSubgraph G L f hf hL
              (detRPCQueryIndices G L f hf hL F hF j)) w k s t := iInf_le _ j
        _ ≤ ((2 * k - 1 : ℕ) : ℝ≥0∞) *
              wdist (detRPCSubgraph G L f hf hL
                (detRPCQueryIndices G L f hf hL F hF j)) w s t := hdo.2
        _ = ((2 * k - 1 : ℕ) : ℝ≥0∞) * rdist G w s t F := by rw [hj_dist]

/-- Alphabet-size bound for `L = smallDiamL n f D` (`3 ≤ n`, `1 ≤ f`, `2 ≤ D`, including `D > n`):
`detRPCAlphabet m L f ≤ 78 * f^2 * D * (log n / log D)`. -/
theorem detRPCAlphabet_smallDiamL_le {n m f D : ℕ} (hn : 3 ≤ n) (hm : m < n ^ 2)
    (hf : 1 ≤ f) (hD : 2 ≤ D) :
    (detRPCAlphabet m (smallDiamL n f D) f : ℝ) ≤
      78 * (f : ℝ) ^ 2 * (D : ℝ) * (Real.log (n : ℝ) / Real.log (D : ℝ)) := by
  set L := smallDiamL n f D
  have hL2 : 2 ≤ L := two_le_smallDiamL (by omega) hf (by omega)
  have hL_le_n : L ≤ n := min_le_left _ _
  have hL_le_3fD : L ≤ 3 * f * D := smallDiamL_le_three_mul hf (by omega)
  have hbase := detRPCAlphabet_le (by omega : 2 ≤ n) hm hf hL2
  have hlogL_pos : 0 < Real.log (L : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < L))
  have hlogD_pos : 0 < Real.log (D : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < D))
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hratio_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) / Real.log (L : ℝ) := by
    rw [one_le_div hlogL_pos]
    exact Real.log_le_log (by exact_mod_cast (by omega : 0 < L)) (by exact_mod_cast hL_le_n)
  have hf1 : (1 : ℝ) ≤ (f : ℝ) := by exact_mod_cast hf
  have hL1 : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL2
  have hq_le_L : (detRPCAlphabet m L f : ℝ) ≤
      26 * (f : ℝ) * (L : ℝ) * (Real.log (n : ℝ) / Real.log (L : ℝ)) := by
    have h4L : 4 * (L : ℝ) + 6 ≤
        10 * (f : ℝ) * (L : ℝ) * (Real.log (n : ℝ) / Real.log (L : ℝ)) := by
      have h1 : 4 * (L : ℝ) + 6 ≤ 10 * (L : ℝ) := by linarith
      have h2 : (10 * (L : ℝ)) * 1 ≤
          (10 * (L : ℝ)) * ((f : ℝ) * (Real.log (n : ℝ) / Real.log (L : ℝ))) :=
        mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      linarith
    linarith
  by_cases hDn : D ≤ L
  · have hlogD_le : Real.log (D : ℝ) ≤ Real.log (L : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < D)) (by exact_mod_cast hDn)
    have hinv : Real.log (n : ℝ) / Real.log (L : ℝ) ≤ Real.log (n : ℝ) / Real.log (D : ℝ) :=
      div_le_div_of_nonneg_left (le_of_lt hlogn_pos) hlogD_pos hlogD_le
    have hL_r : (L : ℝ) ≤ 3 * (f : ℝ) * (D : ℝ) := by exact_mod_cast hL_le_3fD
    calc (detRPCAlphabet m L f : ℝ)
        ≤ 26 * (f : ℝ) * (L : ℝ) * (Real.log (n : ℝ) / Real.log (L : ℝ)) := hq_le_L
      _ ≤ 26 * (f : ℝ) * (3 * (f : ℝ) * (D : ℝ)) * (Real.log (n : ℝ) / Real.log (D : ℝ)) := by
          gcongr
      _ = 78 * (f : ℝ) ^ 2 * (D : ℝ) * (Real.log (n : ℝ) / Real.log (D : ℝ)) := by ring
  · push Not at hDn
    have hD_le_rhs : D ≤ (f + 1) * D + f := by nlinarith
    have hn_le_rhs : n ≤ (f + 1) * D + f := by
      by_contra hlt
      push Not at hlt
      have hL_eq : L = (f + 1) * D + f := min_eq_right (le_of_lt hlt)
      omega
    have hLn : L = n := min_eq_left hn_le_rhs
    have hdiv_le : (n : ℝ) / Real.log (n : ℝ) ≤ (D : ℝ) / Real.log (D : ℝ) := by
      have h3 : Real.exp 1 ≤ (n : ℝ) :=
        le_trans (le_of_lt exp_one_lt_three) (by exact_mod_cast hn)
      exact div_log_mono h3 (by exact_mod_cast (by omega : n ≤ D))
    have hn_le : (n : ℝ) ≤ (D : ℝ) * (Real.log (n : ℝ) / Real.log (D : ℝ)) := by
      rw [div_le_iff₀ hlogn_pos] at hdiv_le
      calc (n : ℝ) ≤ (D : ℝ) / Real.log (D : ℝ) * Real.log (n : ℝ) := hdiv_le
        _ = (D : ℝ) * (Real.log (n : ℝ) / Real.log (D : ℝ)) := by ring
    have hq_n : (detRPCAlphabet m L f : ℝ) ≤ 26 * (f : ℝ) * (n : ℝ) := by
      have hLr : (L : ℝ) = (n : ℝ) := by exact_mod_cast hLn
      rwa [hLr, div_self (ne_of_gt hlogn_pos), mul_one] at hq_le_L
    calc (detRPCAlphabet m L f : ℝ)
        ≤ 26 * (f : ℝ) * (n : ℝ) := hq_n
      _ ≤ 26 * (f : ℝ) * ((D : ℝ) * (Real.log (n : ℝ) / Real.log (D : ℝ))) := by gcongr
      _ ≤ 78 * (f : ℝ) ^ 2 * (D : ℝ) * (Real.log (n : ℝ) / Real.log (D : ℝ)) := by
          have hpos : 0 ≤ (D : ℝ) * (Real.log (n : ℝ) / Real.log (D : ℝ)) := by positivity
          have hf_le : 26 * (f : ℝ) ≤ 78 * (f : ℝ) ^ 2 := by nlinarith
          have := mul_le_mul_of_nonneg_right hf_le hpos
          linarith

/-- Explicit worst-case query-time bound for `detSmallDiamQueryTimed` (`main.tex:391, 733`):
for all `16 ≤ n`, `1 ≤ f`, `2 ≤ D`, and `|F| ≤ f`,
`steps ≤ 4056 * f^3 * D * (log n * log(log n) / log D)`. -/
theorem detSmallDiamQueryTimed_steps_le (G : SimpleGraph V) (w : V → V → ℝ≥0)
    {k f D : ℕ} (hn : 16 ≤ Fintype.card V) (hf : 1 ≤ f) (hD : 2 ≤ D)
    (s t : V) {F : Finset (Sym2 V)} (hF : F.card ≤ f) :
    ((detSmallDiamQueryTimed G w k f D (by omega) hf (by omega) s t F hF).2 : ℝ) ≤
      4056 * (f : ℝ) ^ 3 * (D : ℝ) *
        (Real.log (Fintype.card V) * Real.log (Real.log (Fintype.card V)) / Real.log (D : ℝ)) := by
  set n := Fintype.card V
  set m := edgeCard G
  set L := smallDiamL n f D
  set q := detRPCAlphabet m L f
  have hL : 2 ≤ L := two_le_smallDiamL (by omega) hf (by omega)
  have hm : m < n ^ 2 := edgeCard_lt_sq G (by omega)
  have hgen := detRPCQueryGenCost_le G L f hf hL hF
  have hsum_q : (∑ j : Fin q, (cappedQueryTimed
      (detRPCSubgraph G L f hf hL (detRPCQueryIndices G L f hf hL F hF j)) w k s t).2) ≤
      q * (4 * (Nat.clog 2 (max 1 (Nat.clog 2 (n + 1))) + 1)) := by
    calc _ ≤ ∑ _j : Fin q, (4 * (Nat.clog 2 (max 1 (Nat.clog 2 (n + 1))) + 1)) :=
          Finset.sum_le_sum fun j _ ↦ cappedQueryTimed_steps_le _ w k s t
      _ = q * (4 * (Nat.clog 2 (max 1 (Nat.clog 2 (n + 1))) + 1)) := by
          simp [Finset.sum_const]
  have htot_nat : (detSmallDiamQueryTimed G w k f D (by omega) hf (by omega) s t F hF).2 ≤
      f * (2 * Nat.clog 2 (Nat.clog 2 (m + 1) + 1) + 5) * q +
        q * (4 * (Nat.clog 2 (max 1 (Nat.clog 2 (n + 1))) + 1)) + q :=
    Nat.add_le_add_right (Nat.add_le_add hgen hsum_q) q
  have hll_ge1 : (1 : ℝ) ≤ Real.log (Real.log (n : ℝ)) := one_le_log_log_of_sixteen_le hn
  have hf1 : (1 : ℝ) ≤ (f : ℝ) := by exact_mod_cast hf
  have hclog1 : (Nat.clog 2 (Nat.clog 2 (m + 1) + 1) : ℝ) ≤ 7 * Real.log (Real.log (n : ℝ)) :=
    clog_clog_le_seven_log_log hn hm
  have hclog2 : (Nat.clog 2 (max 1 (Nat.clog 2 (n + 1))) : ℝ) ≤
      7 * Real.log (Real.log (n : ℝ)) :=
    clog_max_clog_le_seven_log_log hn
  have hsteps_q :
      ((detSmallDiamQueryTimed G w k f D (by omega) hf (by omega) s t F hF).2 : ℝ) ≤
        52 * (f : ℝ) * Real.log (Real.log (n : ℝ)) * (q : ℝ) := by
    have htot_r :
        ((detSmallDiamQueryTimed G w k f D (by omega) hf (by omega) s t F hF).2 : ℝ) ≤
          (f : ℝ) * (2 * (Nat.clog 2 (Nat.clog 2 (m + 1) + 1) : ℝ) + 5) * (q : ℝ) +
            (q : ℝ) * (4 * ((Nat.clog 2 (max 1 (Nat.clog 2 (n + 1))) : ℝ) + 1)) + (q : ℝ) := by
      exact_mod_cast htot_nat
    have hpart1 : (f : ℝ) * (2 * (Nat.clog 2 (Nat.clog 2 (m + 1) + 1) : ℝ) + 5) ≤
        19 * (f : ℝ) * Real.log (Real.log (n : ℝ)) := by nlinarith
    have hpart2 : 4 * ((Nat.clog 2 (max 1 (Nat.clog 2 (n + 1))) : ℝ) + 1) + 1 ≤
        33 * (f : ℝ) * Real.log (Real.log (n : ℝ)) := by nlinarith
    have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    nlinarith
  have hq_le := detRPCAlphabet_smallDiamL_le (by omega : 3 ≤ n) hm hf hD
  calc ((detSmallDiamQueryTimed G w k f D (by omega) hf (by omega) s t F hF).2 : ℝ)
      ≤ 52 * (f : ℝ) * Real.log (Real.log (n : ℝ)) * (q : ℝ) := hsteps_q
    _ ≤ 52 * (f : ℝ) * Real.log (Real.log (n : ℝ)) *
          (78 * (f : ℝ) ^ 2 * (D : ℝ) * (Real.log (n : ℝ) / Real.log (D : ℝ))) := by gcongr
    _ = 4056 * (f : ℝ) ^ 3 * (D : ℝ) *
          (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) / Real.log (D : ℝ)) := by ring

/-- Worst-case space bound for `detSmallDiamSpace`. -/
theorem detSmallDiamSpace_le (G : SimpleGraph V) (w : V → V → ℝ≥0) {k f D : ℕ}
    (hn : 2 ≤ Fintype.card V) (hk : 1 ≤ k) (hf : 1 ≤ f) (hD1 : 1 ≤ D) :
    (detSmallDiamSpace G w k f D hn hf hD1 : ℝ) ≤
      (detRPCAlphabet (edgeCard G) (smallDiamL (Fintype.card V) f D) f : ℝ) *
        ((detRPCAlphabet (edgeCard G) (smallDiamL (Fintype.card V) f D) f : ℝ) + 1) ^ f *
        (16 * (k : ℝ) * (Fintype.card V : ℝ) * (Fintype.card V : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
          (1 + Real.log (Fintype.card V))) := by
  classical
  set n := Fintype.card V
  set m := edgeCard G
  set L := smallDiamL n f D
  set q := detRPCAlphabet m L f
  have hL : 2 ≤ L := two_le_smallDiamL hn hf hD1
  let _ : Fintype (DetRPCIdx m L f) := Fintype.ofFinite _
  have hcard : (Fintype.card (DetRPCIdx m L f) : ℝ) ≤ (q : ℝ) * ((q : ℝ) + 1) ^ f := by
    have hnat : Fintype.card (DetRPCIdx m L f) ≤ q * (q + 1) ^ f := by
      rw [← Nat.card_eq_fintype_card]; exact card_detRPCIdx_le m L f
    exact_mod_cast hnat
  unfold detSmallDiamSpace
  dsimp only
  rw [Nat.cast_sum]
  calc ∑ idx : DetRPCIdx m L f, (cappedSpace (detRPCSubgraph G L f hf hL idx) w k : ℝ)
      ≤ ∑ _idx : DetRPCIdx m L f,
          (16 * (k : ℝ) * (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) * (1 + Real.log (n : ℝ))) :=
        Finset.sum_le_sum fun idx _ ↦ cappedSpace_le _ w hk (by omega)
    _ = (Fintype.card (DetRPCIdx m L f) : ℝ) *
          (16 * (k : ℝ) * (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) * (1 + Real.log (n : ℝ))) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (q : ℝ) * ((q : ℝ) + 1) ^ f *
          (16 * (k : ℝ) * (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) * (1 + Real.log (n : ℝ))) := by
        have hlog_nn : 0 ≤ 1 + Real.log (n : ℝ) := by
          have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
          linarith [Real.log_nonneg this]
        gcongr

/-- Worst-case preprocessing operation bound for `detSmallDiamPreprocCost`. -/
theorem detSmallDiamPreprocCost_le (G : SimpleGraph V) (w : V → V → ℝ≥0) {k f D : ℕ}
    (hn : 2 ≤ Fintype.card V) (hk : 1 ≤ k) (hf : 1 ≤ f) (hD1 : 1 ≤ D) :
    (detSmallDiamPreprocCost G w k f D hn hf hD1 : ℝ) ≤
      (detRPCAlphabet (edgeCard G) (smallDiamL (Fintype.card V) f D) f : ℝ) *
        ((detRPCAlphabet (edgeCard G) (smallDiamL (Fintype.card V) f D) f : ℝ) + 1) ^ f *
        (23 * (k : ℝ) * ((edgeCard G + Fintype.card V : ℕ) : ℝ) *
          (Fintype.card V : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
          (1 + Real.log (Fintype.card V)) * ((Nat.clog 2 (Fintype.card V + 2) + 1 : ℕ) : ℝ)) := by
  classical
  set n := Fintype.card V
  set m := edgeCard G
  set L := smallDiamL n f D
  set q := detRPCAlphabet m L f
  have hL : 2 ≤ L := two_le_smallDiamL hn hf hD1
  let _ : Fintype (DetRPCIdx m L f) := Fintype.ofFinite _
  have hcard : (Fintype.card (DetRPCIdx m L f) : ℝ) ≤ (q : ℝ) * ((q : ℝ) + 1) ^ f := by
    have hnat : Fintype.card (DetRPCIdx m L f) ≤ q * (q + 1) ^ f := by
      rw [← Nat.card_eq_fintype_card]; exact card_detRPCIdx_le m L f
    exact_mod_cast hnat
  have hq_le_card : (q : ℝ) ≤ (q : ℝ) * ((q : ℝ) + 1) ^ f := by
    have h1 : (1 : ℝ) ≤ ((q : ℝ) + 1) ^ f := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) q])
    exact le_mul_of_one_le_right (Nat.cast_nonneg q) h1
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hpow1 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := Real.one_le_rpow hn1 (by positivity)
  have hlog1 : (1 : ℝ) ≤ 1 + Real.log (n : ℝ) := by linarith [Real.log_nonneg hn1]
  have hcl1 : (1 : ℝ) ≤ ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 1 ≤ Nat.clog 2 (n + 2) + 1)
  have hcl_p : Nat.clog 2 (detRPCMsgLen m L f) ≤ Nat.clog 2 (n + 2) + 1 := by
    have hm_lt : m < n ^ 2 := edgeCard_lt_sq G (by omega)
    have h1 : detRPCMsgLen m L f ≤ Nat.clog 2 (m + 1) + 1 := detRPCMsgLen_le_clog m L f
    have h3 : Nat.clog 2 (m + 1) ≤ 2 * Nat.clog 2 (n + 2) := by
      have ha : m + 1 ≤ (n + 2) ^ 2 := by nlinarith
      have hb : (n + 2) ^ 2 ≤ (2 ^ Nat.clog 2 (n + 2)) ^ 2 :=
        Nat.pow_le_pow_left (Nat.le_pow_clog (by norm_num : 1 < 2) (n + 2)) 2
      have hc : (2 ^ Nat.clog 2 (n + 2)) ^ 2 = 2 ^ (2 * Nat.clog 2 (n + 2)) := by
        rw [← pow_mul, mul_comm]
      exact (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr (ha.trans (hb.trans_eq hc))
    have h4 : detRPCMsgLen m L f ≤ 2 ^ (Nat.clog 2 (n + 2) + 1) := by
      have hpow : 2 ^ (Nat.clog 2 (n + 2) + 1) = 2 * 2 ^ Nat.clog 2 (n + 2) := by ring
      have hlt : Nat.clog 2 (n + 2) < 2 ^ Nat.clog 2 (n + 2) := Nat.lt_two_pow_self
      omega
    exact (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr h4
  have henc_nat : (∑ e : EdgeType G,
      (lchEncodeTimed (one_le_detRPCFieldExp m L f) (detRPCMsgLen m L f)
        (detRPCMsgLen_le_pow hf hL) (detRPCEdgeMsg G L f e)).2) ≤
      m * (5 * (Nat.clog 2 (n + 2) + 1) * q) := by
    have hcard_e : Fintype.card (EdgeType G) = m := by
      unfold m
      rw [edgeCard_eq, ← Fintype.card_coe]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ SimpleGraph.mem_edgeFinset.symm)
    calc _ ≤ ∑ _e : EdgeType G, ((2 * Nat.clog 2 (detRPCMsgLen m L f) + 3) * q) :=
          Finset.sum_le_sum fun e _ ↦
            (lchEncodeTimed_steps_le (one_le_detRPCFieldExp m L f) _ _ _).trans_eq
              (by unfold q; rw [detRPCAlphabet_eq_pow])
      _ = Fintype.card (EdgeType G) * ((2 * Nat.clog 2 (detRPCMsgLen m L f) + 3) * q) := by
          simp [Finset.sum_const]
      _ ≤ m * (5 * (Nat.clog 2 (n + 2) + 1) * q) := by
          rw [hcard_e]
          refine Nat.mul_le_mul_left m (Nat.mul_le_mul_right q ?_)
          omega
  have henc_r : ((∑ e : EdgeType G,
      (lchEncodeTimed (one_le_detRPCFieldExp m L f) (detRPCMsgLen m L f)
        (detRPCMsgLen_le_pow hf hL) (detRPCEdgeMsg G L f e)).2 : ℕ) : ℝ) ≤
      (q : ℝ) * ((q : ℝ) + 1) ^ f *
        (5 * (k : ℝ) * ((m + n : ℕ) : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
          (1 + Real.log (n : ℝ)) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ)) := by
    have h1 : ((∑ e : EdgeType G,
        (lchEncodeTimed (one_le_detRPCFieldExp m L f) (detRPCMsgLen m L f)
          (detRPCMsgLen_le_pow hf hL) (detRPCEdgeMsg G L f e)).2 : ℕ) : ℝ) ≤
        (q : ℝ) * (5 * (m : ℝ) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ)) := by
      have hcast : (m * (5 * (Nat.clog 2 (n + 2) + 1) * q) : ℕ) =
          q * (5 * m * (Nat.clog 2 (n + 2) + 1)) := by ring
      rw [hcast] at henc_nat
      exact_mod_cast henc_nat
    have hm_le : (m : ℝ) ≤ ((m + n : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right m n
    have hfac : (1 : ℝ) ≤ (k : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) * (1 + Real.log (n : ℝ)) := by
      have ha : (1 : ℝ) ≤ (k : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by nlinarith
      nlinarith
    have h2 : 5 * (m : ℝ) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) ≤
        5 * (k : ℝ) * ((m + n : ℕ) : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
          (1 + Real.log (n : ℝ)) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) := by
      have h5 : 5 * (m : ℝ) ≤ 5 * ((m + n : ℕ) : ℝ) := by linarith
      have h5' := mul_le_mul h5 hfac (by norm_num) (by positivity)
      have h5'' := mul_le_mul_of_nonneg_right h5'
        (Nat.cast_nonneg (α := ℝ) (Nat.clog 2 (n + 2) + 1))
      linarith
    exact h1.trans (mul_le_mul hq_le_card h2 (by positivity) (by positivity))
  have hsum_r : ((∑ idx : DetRPCIdx m L f,
      (m + n + cappedPreprocCost (detRPCSubgraph G L f hf hL idx) w k) : ℕ) : ℝ) ≤
      (q : ℝ) * ((q : ℝ) + 1) ^ f *
        (18 * (k : ℝ) * ((m + n : ℕ) : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
          (1 + Real.log (n : ℝ)) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ)) := by
    rw [Nat.cast_sum]
    calc ∑ idx : DetRPCIdx m L f,
            ((m + n + cappedPreprocCost (detRPCSubgraph G L f hf hL idx) w k : ℕ) : ℝ)
        ≤ ∑ _idx : DetRPCIdx m L f,
            (18 * (k : ℝ) * ((m + n : ℕ) : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
              (1 + Real.log (n : ℝ)) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ)) := by
          refine Finset.sum_le_sum fun idx _ ↦ ?_
          have hm_sub : edgeCard (detRPCSubgraph G L f hf hL idx) ≤ m := by
            unfold m
            rw [edgeCard_eq, edgeCard_eq]
            exact Finset.card_le_card fun e he ↦
              (Set.mem_toFinset).mpr (SimpleGraph.edgeSet_mono (detRPCSubgraph_le G L f hf hL idx)
                (Set.mem_toFinset.mp he))
          have hcp := cappedPreprocCost_le (detRPCSubgraph G L f hf hL idx) w hk (by omega)
          have hcp' : (cappedPreprocCost (detRPCSubgraph G L f hf hL idx) w k : ℝ) ≤
              17 * (k : ℝ) * ((m + n : ℕ) : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
                (1 + Real.log (n : ℝ)) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) := by
            refine hcp.trans ?_
            have hle : ((edgeCard (detRPCSubgraph G L f hf hL idx) + n : ℕ) : ℝ) ≤
                ((m + n : ℕ) : ℝ) := by exact_mod_cast Nat.add_le_add_right hm_sub n
            gcongr
          have hprod : (1 : ℝ) ≤ (k : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
              (1 + Real.log (n : ℝ)) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) := by
            have ha : (1 : ℝ) ≤ (k : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by nlinarith
            have hb : (1 : ℝ) ≤ (1 + Real.log (n : ℝ)) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) := by
              nlinarith
            nlinarith
          have hmn_le : ((m + n : ℕ) : ℝ) ≤ (k : ℝ) * ((m + n : ℕ) : ℝ) *
              (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) * (1 + Real.log (n : ℝ)) *
                ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) := by
            have := mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg (α := ℝ) (m + n))
            linarith
          have hcast : ((m + n + cappedPreprocCost (detRPCSubgraph G L f hf hL idx) w k : ℕ) : ℝ) =
              ((m + n : ℕ) : ℝ) +
                (cappedPreprocCost (detRPCSubgraph G L f hf hL idx) w k : ℝ) := by
            push_cast; ring
          rw [hcast]
          linarith
      _ = (Fintype.card (DetRPCIdx m L f) : ℝ) *
            (18 * (k : ℝ) * ((m + n : ℕ) : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
              (1 + Real.log (n : ℝ)) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (q : ℝ) * ((q : ℝ) + 1) ^ f *
            (18 * (k : ℝ) * ((m + n : ℕ) : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
              (1 + Real.log (n : ℝ)) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ)) := by
          gcongr
  unfold detSmallDiamPreprocCost
  dsimp only
  rw [Nat.cast_add]
  linarith

end DeterministicSmallDiameter

/-! ### Algebraic absorption helper for Theorem 1 -/

private theorem absorb_rand_factor {A K logn B : ℝ} {fn : ℕ}
    (hA : 10 ≤ A) (hKA : K ≤ A) (hlog : 2 ≤ logn) (hfn : 1 ≤ fn)
    (hB : (A * ((fn : ℝ) + 1) ^ 2 * logn ^ 2) ^ ((fn : ℝ) + 4) ≤ B) :
    K * (10 * ((fn : ℝ) + 1) ^ 2 * logn ^ 3) * (3 * ((fn : ℝ) + 1)) ^ fn ≤ B := by
  set X : ℝ := A * ((fn : ℝ) + 1) ^ 2 * logn ^ 2
  have hfn_r : (1 : ℝ) ≤ (fn : ℝ) := by exact_mod_cast hfn
  have hf1 : (1 : ℝ) ≤ ((fn : ℝ) + 1) ^ 2 := by nlinarith
  have hl1 : (1 : ℝ) ≤ logn ^ 2 := by nlinarith
  have hX1 : 1 ≤ X := by
    have h1 : 1 ≤ A * ((fn : ℝ) + 1) ^ 2 := by nlinarith
    nlinarith
  have h3_le : 3 * ((fn : ℝ) + 1) ≤ X := by
    have hf_sq : (fn : ℝ) + 1 ≤ ((fn : ℝ) + 1) ^ 2 := by nlinarith
    have h1 : 3 * ((fn : ℝ) + 1) ≤ A * ((fn : ℝ) + 1) ^ 2 := by nlinarith
    nlinarith
  have hpow3 : (3 * ((fn : ℝ) + 1)) ^ fn ≤ X ^ fn :=
    pow_le_pow_left₀ (by positivity) h3_le fn
  have hK_le : K * ((fn : ℝ) + 1) ^ 2 * logn ^ 2 ≤ X := by
    have h1 := mul_le_mul_of_nonneg_right hKA (by positivity : 0 ≤ ((fn : ℝ) + 1) ^ 2 * logn ^ 2)
    linarith
  have h10_le : 10 * logn ≤ X := by
    have h1 : 10 * logn ≤ A * logn ^ 2 := by nlinarith
    have h2 : A * logn ^ 2 ≤ A * logn ^ 2 * ((fn : ℝ) + 1) ^ 2 :=
      le_mul_of_one_le_right (by positivity) hf1
    linarith
  have hprod : K * (10 * ((fn : ℝ) + 1) ^ 2 * logn ^ 3) * (3 * ((fn : ℝ) + 1)) ^ fn ≤
      X ^ (fn + 2) := by
    have hre : K * (10 * ((fn : ℝ) + 1) ^ 2 * logn ^ 3) =
        (K * ((fn : ℝ) + 1) ^ 2 * logn ^ 2) * (10 * logn) := by ring
    rw [hre]
    have hfront : (K * ((fn : ℝ) + 1) ^ 2 * logn ^ 2) * (10 * logn) ≤ X * X :=
      mul_le_mul hK_le h10_le (by positivity) (by positivity)
    have htot := mul_le_mul hfront hpow3 (by positivity) (by positivity)
    have hpow2 : X * X * X ^ fn = X ^ (fn + 2) := by
      rw [pow_succ, pow_succ]; ring
    linarith
  have hexp : X ^ (fn + 2) ≤ X ^ ((fn : ℝ) + 4) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by push_cast; linarith)
  exact hprod.trans (hexp.trans hB)

/-! ### Headline Theorem 1 (`thm:small_diameter`) and Corollary 1 (`cor:polylog_diameter`) -/

/-- **Theorem 1** (`thm:small_diameter`, `main.tex:378-393`):
Let $G = (V, E)$ be an undirected graph with positive edge weights (in particular polynomial edge
weights), $m = \Omega(n)$ edges (`c_m * n ≤ edgeCard G`, `main.tex:438`), and hop diameter $D$.
For all positive integers $k$, sensitivity $f(n) = o(\log n / \log \log n)$ (`IsSublogRatio f`),
high-probability exponent $c > 0$, and every $\varepsilon > 0$ (capturing $n^{o(1)}$), for all
sufficiently large $n = |V|$:
1. **(Randomized, `D ≥ 1`)**: There is a randomized $(2k - 1)$-stretch $f(n)$-DSO (`randSmallDiam*`)
   that answers all queries correctly with probability $\ge 1 - n^{-c}$, takes worst-case space
   $\le D^{f(n)} k n^{1 + 1/k + \varepsilon}$, preprocessing time
   $\le D^{f(n)} k m n^{1/k + \varepsilon}$, and query time $\le D^{f(n)} n^\varepsilon$.
2. **(Deterministic, `D ≥ 2`)**: There is a deterministic $(2k - 1)$-stretch $f(n)$-DSO
   (`detSmallDiam*`) that takes space $\le D^{f(n) + 1} k n^{1 + 1/k + \varepsilon}$,
   preprocessing time $\le D^{f(n) + 1} k m n^{1/k + \varepsilon}$, and worst-case query time
   $\le 4056 \cdot f(n)^3 D \frac{\log n \log \log n}{\log D}$. -/
theorem theorem_small_diameter {f : ℕ → ℕ} (hf_pos : ∀ n, 1 ≤ f n) (hf_o : IsSublogRatio f)
    {c_m c ε : ℝ} (hcm : 0 < c_m) (hc : 0 < c) (hε : 0 < ε) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (w : V → V → ℝ≥0)
      (k D : ℕ), N₀ ≤ Fintype.card V → c_m * (Fintype.card V : ℝ) ≤ (edgeCard G : ℝ) →
      IsPosWeight G w → 1 ≤ k → 1 ≤ D → HasHopDiameter G w D →
      -- Part 1: Randomized
      (let n := Fintype.card V
       let L := smallDiamL n (f n) D
       let r := randRPCSampleCount n L (f n) c
       1 - (n : ℝ) ^ (-c) ≤ randSmallDiamSuccessProb G w k (f n) D r ∧
       ∀ ω : Fin r → (EdgeType G → Bool),
         (randSmallDiamSpace G w k ω : ℝ) ≤
           (D : ℝ) ^ (f n) * (k : ℝ) * (n : ℝ) ^ (1 + (1 : ℝ) / (k : ℝ) + ε) ∧
         (randSmallDiamPreprocCost G w k ω : ℝ) ≤
           (D : ℝ) ^ (f n) * (k : ℝ) * (edgeCard G : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ) + ε) ∧
         ∀ (s t : V) (F : Finset (Sym2 V)), F.card ≤ f n →
           ((randSmallDiamQueryTimed G w k ω s t F).2 : ℝ) ≤
             (D : ℝ) ^ (f n) * (n : ℝ) ^ ε) ∧
      -- Part 2: Deterministic (for `2 ≤ D`, so `log D > 0`)
      (∀ (hn2 : 2 ≤ Fintype.card V) (hD2 : 2 ≤ D),
        let n := Fintype.card V
        IsFDSO G w (f n) ((2 * k - 1 : ℕ) : ℝ≥0∞)
          (detSmallDiamQuery G w k (f n) D hn2 (hf_pos n) (by omega)) ∧
        (detSmallDiamSpace G w k (f n) D hn2 (hf_pos n) (by omega) : ℝ) ≤
          (D : ℝ) ^ (f n + 1) * (k : ℝ) * (n : ℝ) ^ (1 + (1 : ℝ) / (k : ℝ) + ε) ∧
        (detSmallDiamPreprocCost G w k (f n) D hn2 (hf_pos n) (by omega) : ℝ) ≤
          (D : ℝ) ^ (f n + 1) * (k : ℝ) * (edgeCard G : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ) + ε) ∧
        ∀ (s t : V) (F : Finset (Sym2 V)) (hF : F.card ≤ f n),
          ((detSmallDiamQueryTimed G w k (f n) D hn2 (hf_pos n) (by omega) s t F hF).2 : ℝ) ≤
            4056 * (f n : ℝ) ^ 3 * (D : ℝ) *
              (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) / Real.log (D : ℝ))) := by
  set C_m : ℝ := 1 + 1 / c_m
  have hCm_ge1 : 1 ≤ C_m := by
    have : 0 < 1 / c_m := by positivity
    linarith
  set A_all : ℝ := max (200 * (c + 3) * C_m) 250
  have hA_ge10 : 10 ≤ A_all := le_trans (by norm_num) (le_max_right _ _)
  obtain ⟨N₀, hN16, hsub⟩ := eventually_subpoly_of_isSublogRatio hf_o (by linarith : 1 ≤ A_all)
    (B := 1) (C := 4) (by norm_num) (by norm_num) (p := 2) hε
  refine ⟨N₀, hN16, fun {V} _ G w k D hn hcm_m hw hk hD1 hD ↦ ?_⟩
  set n := Fintype.card V
  set m := edgeCard G
  set fn := f n
  have hfn1 : 1 ≤ fn := hf_pos n
  have hn16 : 16 ≤ n := le_trans hN16 hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogn_ge2 : (2 : ℝ) ≤ Real.log (n : ℝ) := log_ge_two_of_sixteen_le hn16
  have hll_ge1 : (1 : ℝ) ≤ Real.log (Real.log (n : ℝ)) := one_le_log_log_of_sixteen_le hn16
  have hfn_r : (1 : ℝ) ≤ (fn : ℝ) := by exact_mod_cast hfn1
  have hD_r : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
  have hsub_n : (A_all * ((fn : ℝ) + 1) ^ 2 * (Real.log (n : ℝ)) ^ 2) ^ ((fn : ℝ) + 4) ≤
      (n : ℝ) ^ ε := by
    simpa [one_mul] using hsub n hn
  have hbase_ge1 : 1 ≤ A_all * ((fn : ℝ) + 1) ^ 2 * (Real.log (n : ℝ)) ^ 2 := by
    have h1 : (1 : ℝ) ≤ ((fn : ℝ) + 1) ^ 2 := by nlinarith
    have h2 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
    have h3 : (1 : ℝ) ≤ A_all * ((fn : ℝ) + 1) ^ 2 := by nlinarith
    nlinarith
  have hmn_le_Cm : ((m + n : ℕ) : ℝ) ≤ C_m * (m : ℝ) := by
    push_cast
    have hn_le_m : (n : ℝ) ≤ (1 / c_m) * (m : ℝ) := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hcm]; linarith
    linarith
  have hclog_n2_le : ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) ≤ 4 * Real.log (n : ℝ) :=
    clog_add_two_le_four_log hn16
  have h1log : 1 + Real.log (n : ℝ) ≤ 2 * Real.log (n : ℝ) := by linarith
  have hpow_split1 : (n : ℝ) ^ (1 + (1 : ℝ) / (k : ℝ) + ε) =
      (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) * (n : ℝ) ^ ε := by
    rw [Real.rpow_add hn_pos, Real.rpow_add hn_pos, Real.rpow_one]
  have hpow_split2 : (n : ℝ) ^ ((1 : ℝ) / (k : ℝ) + ε) =
      (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) * (n : ℝ) ^ ε :=
    Real.rpow_add hn_pos _ _
  constructor
  · -- Part 1: Randomized
    dsimp only
    set L := smallDiamL n fn D
    set r := randRPCSampleCount n L fn c
    refine ⟨randSmallDiam_whp hw (by omega) hk hfn1 hD1 hD le_rfl, fun ω ↦ ?_⟩
    have hL_le : (L : ℝ) ≤ 3 * (fn : ℝ) * (D : ℝ) := by
      exact_mod_cast smallDiamL_le_three_mul (n := n) hfn1 hD1
    have hL_pow : (L : ℝ) ^ fn ≤ (3 * ((fn : ℝ) + 1)) ^ fn * (D : ℝ) ^ fn := by
      calc (L : ℝ) ^ fn ≤ (3 * ((fn : ℝ) + 1) * (D : ℝ)) ^ fn :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) (by nlinarith) fn
        _ = (3 * ((fn : ℝ) + 1)) ^ fn * (D : ℝ) ^ fn := mul_pow _ _ fn
    have hr_le : (r : ℝ) ≤
        9 * (c + 3) * ((fn : ℝ) + 1) * (3 * ((fn : ℝ) + 1)) ^ fn *
          Real.log (n : ℝ) * (D : ℝ) ^ fn := by
      have hceil := randRPCSampleCount_le (n := n) (L := L) (f := fn) (le_of_lt hc) (by omega)
      have hc_fn : c + 2 * (fn : ℝ) + 2 ≤ (c + 3) * ((fn : ℝ) + 1) := by nlinarith
      have h1_le : (1 : ℝ) ≤ (c + 3) * ((fn : ℝ) + 1) * (3 * ((fn : ℝ) + 1)) ^ fn *
          Real.log (n : ℝ) * (D : ℝ) ^ fn := by
        have h3fn : (1 : ℝ) ≤ (3 * ((fn : ℝ) + 1)) ^ fn := one_le_pow₀ (by linarith)
        have hDf : (1 : ℝ) ≤ (D : ℝ) ^ fn := one_le_pow₀ hD_r
        have h1 : (1 : ℝ) ≤ c + 3 := by linarith
        have h2 : (1 : ℝ) ≤ (fn : ℝ) + 1 := by linarith
        have h3 : (1 : ℝ) ≤ Real.log (n : ℝ) := by linarith
        exact one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le
            (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3fn) h3) hDf
      have hmul : 8 * (c + 2 * (fn : ℝ) + 2) * (L : ℝ) ^ fn * Real.log (n : ℝ) ≤
          8 * ((c + 3) * ((fn : ℝ) + 1)) * ((3 * ((fn : ℝ) + 1)) ^ fn * (D : ℝ) ^ fn) *
            Real.log (n : ℝ) := by
        gcongr
      linarith
    have hK_sp : 70 * (c + 3) ≤ A_all :=
      le_trans (mul_le_mul_of_nonneg_left hCm_ge1 (by positivity) |>.trans' (by linarith))
        (le_max_left _ _)
    have hK_pr : 170 * (c + 3) * C_m ≤ A_all := by
      have h1 : (170 : ℝ) * (c + 3) ≤ 200 * (c + 3) := by linarith
      exact (mul_le_mul_of_nonneg_right h1 (by linarith)).trans (le_max_left _ _)
    refine ⟨?_, ?_, ?_⟩
    · -- Randomized space
      have hsp := randSmallDiamSpace_le G w hk (by omega) ω
      have hfac : (r : ℝ) * (38 * (1 + Real.log (n : ℝ))) ≤ (D : ℝ) ^ fn * (n : ℝ) ^ ε := by
        have h1 : (r : ℝ) * (38 * (1 + Real.log (n : ℝ))) ≤
            (D : ℝ) ^ fn * ((70 * (c + 3)) * (10 * ((fn : ℝ) + 1) ^ 2 * (Real.log (n : ℝ)) ^ 3) *
              (3 * ((fn : ℝ) + 1)) ^ fn) := by
          have hA : 38 * (1 + Real.log (n : ℝ)) ≤ 76 * Real.log (n : ℝ) := by linarith
          have hmul := mul_le_mul hr_le hA (by positivity) (by positivity)
          have hf_sq : ((fn : ℝ) + 1) * (Real.log (n : ℝ)) ^ 2 ≤
              ((fn : ℝ) + 1) ^ 2 * (Real.log (n : ℝ)) ^ 3 := by
            have h1 : (fn : ℝ) + 1 ≤ ((fn : ℝ) + 1) ^ 2 := by nlinarith only [hfn_r]
            have h2 : (Real.log (n : ℝ)) ^ 2 ≤ (Real.log (n : ℝ)) ^ 3 := by
              nlinarith only [hlogn_ge2]
            exact mul_le_mul h1 h2 (by positivity) (by positivity)
          have hcoeff : 684 * (c + 3) * (((fn : ℝ) + 1) * (Real.log (n : ℝ)) ^ 2) ≤
              700 * (c + 3) * (((fn : ℝ) + 1) ^ 2 * (Real.log (n : ℝ)) ^ 3) :=
            mul_le_mul (by linarith only [hc]) hf_sq (by positivity) (by positivity)
          have hmul2 := mul_le_mul_of_nonneg_right hcoeff
            (by positivity : 0 ≤ (3 * ((fn : ℝ) + 1)) ^ fn * (D : ℝ) ^ fn)
          linarith only [hmul, hmul2]
        exact h1.trans (mul_le_mul_of_nonneg_left
          (absorb_rand_factor hA_ge10 hK_sp hlogn_ge2 hfn1 hsub_n) (by positivity))
      rw [hpow_split1]
      have hre : (r : ℝ) * (38 * (k : ℝ) * (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
          (1 + Real.log (n : ℝ))) =
          ((r : ℝ) * (38 * (1 + Real.log (n : ℝ)))) *
            ((k : ℝ) * (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ))) := by ring
      rw [hre] at hsp
      have hmul := mul_le_mul_of_nonneg_right hfac
        (by positivity : 0 ≤ (k : ℝ) * (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)))
      linarith only [hsp, hmul]
    · -- Randomized preprocessing
      have hpr := randSmallDiamPreprocCost_le G w hk (by omega) ω
      have hfac : (r : ℝ) * (23 * C_m * (1 + Real.log (n : ℝ)) *
          ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ)) ≤ (D : ℝ) ^ fn * (n : ℝ) ^ ε := by
        have h1 : (r : ℝ) * (23 * C_m * (1 + Real.log (n : ℝ)) *
            ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ)) ≤
            (D : ℝ) ^ fn * ((170 * (c + 3) * C_m) *
              (10 * ((fn : ℝ) + 1) ^ 2 * (Real.log (n : ℝ)) ^ 3) *
              (3 * ((fn : ℝ) + 1)) ^ fn) := by
          have hB : 23 * C_m * (1 + Real.log (n : ℝ)) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) ≤
              184 * C_m * (Real.log (n : ℝ)) ^ 2 := by
            have hl : (1 + Real.log (n : ℝ)) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) ≤
                (2 * Real.log (n : ℝ)) * (4 * Real.log (n : ℝ)) :=
              mul_le_mul h1log hclog_n2_le (Nat.cast_nonneg _) (by positivity)
            have h23 := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 23 * C_m)
            linarith only [h23]
          have hmul := mul_le_mul hr_le hB (by positivity) (by positivity)
          have hf_sq : (fn : ℝ) + 1 ≤ ((fn : ℝ) + 1) ^ 2 := by nlinarith only [hfn_r]
          have hcoeff : 1656 * (c + 3) * C_m * ((fn : ℝ) + 1) ≤
              1700 * (c + 3) * C_m * ((fn : ℝ) + 1) ^ 2 :=
            mul_le_mul (by nlinarith only [hc, hCm_ge1]) hf_sq (by positivity) (by positivity)
          have hmul2 := mul_le_mul_of_nonneg_right hcoeff
            (by positivity : 0 ≤ (Real.log (n : ℝ)) ^ 3 * (3 * ((fn : ℝ) + 1)) ^ fn * (D : ℝ) ^ fn)
          linarith only [hmul, hmul2]
        exact h1.trans (mul_le_mul_of_nonneg_left
          (absorb_rand_factor hA_ge10 hK_pr hlogn_ge2 hfn1 hsub_n) (by positivity))
      rw [hpow_split2]
      have hpr' : (randSmallDiamPreprocCost G w k ω : ℝ) ≤
          ((r : ℝ) * (23 * C_m * (1 + Real.log (n : ℝ)) *
            ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ))) *
            ((k : ℝ) * (m : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ))) := by
        refine hpr.trans ?_
        have hstep : (r : ℝ) * (23 * (k : ℝ) * ((m + n : ℕ) : ℝ) *
            (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) * (1 + Real.log (n : ℝ)) *
              ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ)) ≤
            (r : ℝ) * (23 * (k : ℝ) * (C_m * (m : ℝ)) *
              (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) * (1 + Real.log (n : ℝ)) *
                ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ)) := by gcongr
        linarith only [hstep]
      have hmul := mul_le_mul_of_nonneg_right hfac
        (by positivity : 0 ≤ (k : ℝ) * (m : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)))
      linarith only [hpr', hmul]
    · -- Randomized query time
      intro s t F hF
      have hq := randSmallDiamQueryTimed_steps_le G w k ω s t hF
      have hclog_le := clog_max_clog_le_seven_log_log hn16
      have hll_le : Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) :=
        le_trans (Real.log_le_sub_one_of_pos (by linarith only [hlogn_ge2])) (by linarith)
      have hinner : ((3 * fn + 4 * (Nat.clog 2 (max 1 (Nat.clog 2 (n + 1))) + 1) + 1 : ℕ) : ℝ) ≤
          36 * ((fn : ℝ) + 1) * Real.log (n : ℝ) := by
        push_cast; nlinarith only [hclog_le, hll_le, hlogn_ge2, hfn_r]
      have hq_r : ((randSmallDiamQueryTimed G w k ω s t F).2 : ℝ) ≤
          (D : ℝ) ^ fn * ((70 * (c + 3)) * (10 * ((fn : ℝ) + 1) ^ 2 * (Real.log (n : ℝ)) ^ 3) *
            (3 * ((fn : ℝ) + 1)) ^ fn) := by
        have hcast : ((randSmallDiamQueryTimed G w k ω s t F).2 : ℝ) ≤
            (r : ℝ) *
              ((3 * fn + 4 * (Nat.clog 2 (max 1 (Nat.clog 2 (n + 1))) + 1) + 1 : ℕ) : ℝ) := by
          exact_mod_cast hq
        have hmul := mul_le_mul hr_le hinner (Nat.cast_nonneg _) (by positivity)
        have hlog23 : (Real.log (n : ℝ)) ^ 2 ≤ (Real.log (n : ℝ)) ^ 3 := by
          nlinarith only [hlogn_ge2]
        have hcoeff : 324 * (c + 3) * (Real.log (n : ℝ)) ^ 2 ≤
            700 * (c + 3) * (Real.log (n : ℝ)) ^ 3 :=
          mul_le_mul (by linarith only [hc]) hlog23 (by positivity) (by positivity)
        have hmul2 := mul_le_mul_of_nonneg_right hcoeff
          (by positivity : 0 ≤ ((fn : ℝ) + 1) ^ 2 * (3 * ((fn : ℝ) + 1)) ^ fn * (D : ℝ) ^ fn)
        linarith only [hcast, hmul, hmul2]
      exact hq_r.trans (mul_le_mul_of_nonneg_left
        (absorb_rand_factor hA_ge10 hK_sp hlogn_ge2 hfn1 hsub_n) (by positivity))
  · -- Part 2: Deterministic
    intro hn2 hD2
    dsimp only
    set L := smallDiamL n fn D
    set q := detRPCAlphabet m L fn
    have hm : m < n ^ 2 := edgeCard_lt_sq G (by omega)
    have hq_le := detRPCAlphabet_smallDiamL_le (by omega : 3 ≤ n) hm hfn1 hD2
    have hlogD_ge : (1 / 2 : ℝ) ≤ Real.log (D : ℝ) := by
      have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      exact le_trans hlog2_ge (Real.log_le_log (by norm_num) (by exact_mod_cast hD2))
    have hq1_le : (q : ℝ) + 1 ≤ 157 * (fn : ℝ) ^ 2 * (D : ℝ) * Real.log (n : ℝ) := by
      have hdiv : Real.log (n : ℝ) / Real.log (D : ℝ) ≤ 2 * Real.log (n : ℝ) := by
        rw [div_le_iff₀ (by linarith only [hlogD_ge])]; nlinarith only [hlogD_ge, hlogn_ge2]
      have hq_2 : (q : ℝ) ≤ 156 * (fn : ℝ) ^ 2 * (D : ℝ) * Real.log (n : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ 78 * (fn : ℝ) ^ 2 * (D : ℝ))
        linarith only [hq_le, h1]
      have h1_le : (1 : ℝ) ≤ (fn : ℝ) ^ 2 * (D : ℝ) * Real.log (n : ℝ) := by
        have hfn2 : (1 : ℝ) ≤ (fn : ℝ) ^ 2 := one_le_pow₀ hfn_r
        have hl1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by linarith only [hlogn_ge2]
        exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hfn2 hD_r) hl1
      linarith only [hq_2, h1_le]
    have hG_card : (q : ℝ) * ((q : ℝ) + 1) ^ fn ≤
        (D : ℝ) ^ (fn + 1) * (A_all * ((fn : ℝ) + 1) ^ 2 * (Real.log (n : ℝ)) ^ 2) ^ (fn + 1) := by
      have h1 : (q : ℝ) * ((q : ℝ) + 1) ^ fn ≤ ((q : ℝ) + 1) ^ (fn + 1) := by
        rw [pow_succ']
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h2 : (q : ℝ) + 1 ≤
          (D : ℝ) * (A_all * ((fn : ℝ) + 1) ^ 2 * (Real.log (n : ℝ)) ^ 2) := by
        have hA157 : 157 ≤ A_all := le_trans (by norm_num) (le_max_right _ _)
        have hfn_sq : (fn : ℝ) ^ 2 ≤ ((fn : ℝ) + 1) ^ 2 := by nlinarith only [hfn_r]
        have hlog_sq : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hlogn_ge2]
        have ha := mul_le_mul hA157 hfn_sq (by positivity) (by positivity)
        have hb := mul_le_mul ha hlog_sq (by linarith only [hlogn_ge2]) (by positivity)
        have hc' := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (D : ℝ))
        linarith only [hq1_le, hc']
      calc (q : ℝ) * ((q : ℝ) + 1) ^ fn
          ≤ ((q : ℝ) + 1) ^ (fn + 1) := h1
        _ ≤ ((D : ℝ) * (A_all * ((fn : ℝ) + 1) ^ 2 * (Real.log (n : ℝ)) ^ 2)) ^ (fn + 1) :=
            pow_le_pow_left₀ (by positivity) h2 (fn + 1)
        _ = (D : ℝ) ^ (fn + 1) *
              (A_all * ((fn : ℝ) + 1) ^ 2 * (Real.log (n : ℝ)) ^ 2) ^ (fn + 1) :=
            mul_pow _ _ (fn + 1)
    have hdet_absorb : ∀ Y : ℝ, 0 ≤ Y →
        Y ≤ A_all * ((fn : ℝ) + 1) ^ 2 * (Real.log (n : ℝ)) ^ 2 →
        (q : ℝ) * ((q : ℝ) + 1) ^ fn * Y ≤ (D : ℝ) ^ (fn + 1) * (n : ℝ) ^ ε := by
      intro Y hY0 hYX
      have h1 := mul_le_mul hG_card hYX hY0 (by positivity)
      have hpow : (A_all * ((fn : ℝ) + 1) ^ 2 * (Real.log (n : ℝ)) ^ 2) ^ (fn + 1) *
          (A_all * ((fn : ℝ) + 1) ^ 2 * (Real.log (n : ℝ)) ^ 2) =
          (A_all * ((fn : ℝ) + 1) ^ 2 * (Real.log (n : ℝ)) ^ 2) ^ (fn + 2) := by
        rw [← pow_succ]
      have h2 : (A_all * ((fn : ℝ) + 1) ^ 2 * (Real.log (n : ℝ)) ^ 2) ^ (fn + 2) ≤ (n : ℝ) ^ ε := by
        refine le_trans ?_ hsub_n
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hbase_ge1 (by push_cast; linarith)
      have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (D : ℝ) ^ (fn + 1))
      calc (q : ℝ) * ((q : ℝ) + 1) ^ fn * Y
          ≤ (D : ℝ) ^ (fn + 1) *
              (A_all * ((fn : ℝ) + 1) ^ 2 * (Real.log (n : ℝ)) ^ 2) ^ (fn + 1) *
              (A_all * ((fn : ℝ) + 1) ^ 2 * (Real.log (n : ℝ)) ^ 2) := h1
        _ = (D : ℝ) ^ (fn + 1) *
              (A_all * ((fn : ℝ) + 1) ^ 2 * (Real.log (n : ℝ)) ^ 2) ^ (fn + 2) := by
            rw [mul_assoc, hpow]
        _ ≤ (D : ℝ) ^ (fn + 1) * (n : ℝ) ^ ε := h3
    refine ⟨detSmallDiamQuery_isFDSO hw hn2 hk hfn1 (by omega) hD, ?_, ?_, ?_⟩
    · -- Deterministic space
      have hsp := detSmallDiamSpace_le G w (D := D) hn2 hk hfn1 (by omega)
      have h32 : 16 * (1 + Real.log (n : ℝ)) ≤
          A_all * ((fn : ℝ) + 1) ^ 2 * (Real.log (n : ℝ)) ^ 2 := by
        have hA32 : 32 ≤ A_all := le_trans (by norm_num) (le_max_right _ _)
        have hf1_sq : (1 : ℝ) ≤ ((fn : ℝ) + 1) ^ 2 := by nlinarith only [hfn_r]
        have hl_sq : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hlogn_ge2]
        have ha : 32 * Real.log (n : ℝ) ≤ A_all * (Real.log (n : ℝ)) ^ 2 :=
          mul_le_mul hA32 hl_sq (by linarith only [hlogn_ge2]) (by positivity)
        have hb := le_mul_of_one_le_right
          (by positivity : 0 ≤ A_all * (Real.log (n : ℝ)) ^ 2) hf1_sq
        linarith only [h1log, ha, hb]
      have hfac := hdet_absorb (16 * (1 + Real.log (n : ℝ))) (by positivity) h32
      rw [hpow_split1]
      have hre : (q : ℝ) * ((q : ℝ) + 1) ^ fn *
          (16 * (k : ℝ) * (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) * (1 + Real.log (n : ℝ))) =
          ((q : ℝ) * ((q : ℝ) + 1) ^ fn * (16 * (1 + Real.log (n : ℝ)))) *
            ((k : ℝ) * (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ))) := by ring
      rw [hre] at hsp
      have hmul := mul_le_mul_of_nonneg_right hfac
        (by positivity : 0 ≤ (k : ℝ) * (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)))
      linarith only [hsp, hmul]
    · -- Deterministic preprocessing
      have hpr := detSmallDiamPreprocCost_le G w (D := D) hn2 hk hfn1 (by omega)
      have h184 : 23 * C_m * (1 + Real.log (n : ℝ)) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) ≤
          A_all * ((fn : ℝ) + 1) ^ 2 * (Real.log (n : ℝ)) ^ 2 := by
        have hA184 : 184 * C_m ≤ A_all := by
          have h1 : 184 * C_m ≤ 200 * (c + 3) * C_m := by nlinarith only [hc, hCm_ge1]
          exact h1.trans (le_max_left _ _)
        have hl : (1 + Real.log (n : ℝ)) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) ≤
            8 * (Real.log (n : ℝ)) ^ 2 := by
          have h1 := mul_le_mul h1log hclog_n2_le (Nat.cast_nonneg _) (by positivity)
          linarith only [h1]
        have h1 : 23 * C_m * ((1 + Real.log (n : ℝ)) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ)) ≤
            184 * C_m * (Real.log (n : ℝ)) ^ 2 := by
          have h23 := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 23 * C_m)
          linarith only [h23]
        have hf1_sq : (1 : ℝ) ≤ ((fn : ℝ) + 1) ^ 2 := by nlinarith only [hfn_r]
        have h2 : 184 * C_m * (Real.log (n : ℝ)) ^ 2 ≤
            A_all * ((fn : ℝ) + 1) ^ 2 * (Real.log (n : ℝ)) ^ 2 := by
          have ha := mul_le_mul hA184 hf1_sq (by norm_num) (by positivity)
          have hb := mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ (Real.log (n : ℝ)) ^ 2)
          linarith only [hb]
        linarith only [h1, h2]
      have hfac := hdet_absorb
        (23 * C_m * (1 + Real.log (n : ℝ)) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ))
        (by positivity) h184
      rw [hpow_split2]
      have hpr' : (detSmallDiamPreprocCost G w k fn D hn2 hfn1 (by omega) : ℝ) ≤
          ((q : ℝ) * ((q : ℝ) + 1) ^ fn *
            (23 * C_m * (1 + Real.log (n : ℝ)) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ))) *
            ((k : ℝ) * (m : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ))) := by
        refine hpr.trans ?_
        have hstep : (q : ℝ) * ((q : ℝ) + 1) ^ fn *
            (23 * (k : ℝ) * ((m + n : ℕ) : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
              (1 + Real.log (n : ℝ)) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ)) ≤
            (q : ℝ) * ((q : ℝ) + 1) ^ fn *
              (23 * (k : ℝ) * (C_m * (m : ℝ)) * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
                (1 + Real.log (n : ℝ)) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ)) := by gcongr
        linarith only [hstep]
      have hmul := mul_le_mul_of_nonneg_right hfac
        (by positivity : 0 ≤ (k : ℝ) * (m : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)))
      linarith only [hpr', hmul]
    · -- Deterministic query time
      intro s t F hF
      exact detSmallDiamQueryTimed_steps_le G w hn16 hfn1 hD2 s t hF

/-- **Corollary 1** (`cor:polylog_diameter`, `main.tex:397-402`):
If $G$ has a polylogarithmic hop diameter $D \le C_D (\log n)^d$, $m = \Omega(n)$, and
$f(n) = o(\log n / \log \log n)$, then for every $\varepsilon > 0$ and all sufficiently large $n$,
there is a deterministic $(2k - 1)$-stretch $f(n)$-DSO (`detSmallDiam*` with effective diameter
$D' = \max(2, D)$) taking space $\le k n^{1 + 1/k + \varepsilon}$, preprocessing time
$\le k m n^{1/k + \varepsilon}$, and polylogarithmic ($\widetilde{O}(1)$) query time
$\le 8112 \cdot (C_D + 2) \cdot (\log n)^{d + 5}$. -/
theorem corollary_polylog_diameter {f : ℕ → ℕ} (hf_pos : ∀ n, 1 ≤ f n) (hf_o : IsSublogRatio f)
    {c_m C_D ε : ℝ} (hcm : 0 < c_m) (hCD : 1 ≤ C_D) (d : ℕ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (w : V → V → ℝ≥0)
      (k D : ℕ) (hn2 : 2 ≤ Fintype.card V), N₀ ≤ Fintype.card V →
      c_m * (Fintype.card V : ℝ) ≤ (edgeCard G : ℝ) →
      IsPosWeight G w → 1 ≤ k → HasHopDiameter G w D →
      (D : ℝ) ≤ C_D * (Real.log (Fintype.card V)) ^ d →
      let n := Fintype.card V
      let D' := max 2 D
      have hD'1 : 1 ≤ D' := le_trans (by norm_num) (le_max_left 2 D)
      IsFDSO G w (f n) ((2 * k - 1 : ℕ) : ℝ≥0∞)
        (detSmallDiamQuery G w k (f n) D' hn2 (hf_pos n) hD'1) ∧
      (detSmallDiamSpace G w k (f n) D' hn2 (hf_pos n) hD'1 : ℝ) ≤
        (k : ℝ) * (n : ℝ) ^ (1 + (1 : ℝ) / (k : ℝ) + ε) ∧
      (detSmallDiamPreprocCost G w k (f n) D' hn2 (hf_pos n) hD'1 : ℝ) ≤
        (k : ℝ) * (edgeCard G : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ) + ε) ∧
      ∀ (s t : V) (F : Finset (Sym2 V)) (hF : F.card ≤ f n),
        ((detSmallDiamQueryTimed G w k (f n) D' hn2 (hf_pos n) hD'1 s t F hF).2 : ℝ) ≤
          8112 * (C_D + 2) * (Real.log (n : ℝ)) ^ (d + 5) := by
  have hε2 : 0 < ε / 2 := by linarith
  obtain ⟨N₁, hN1_16, hthm⟩ :=
    theorem_small_diameter.{u} hf_pos hf_o hcm (c := 1) (by norm_num) hε2
  obtain ⟨N₂, _, hsubD⟩ := eventually_subpoly_of_isSublogRatio hf_o (A := C_D + 2)
    (B := 1) (C := 1) (by linarith) (by norm_num) (by norm_num) (p := d) hε2
  have hev_f : ∀ᶠ n : ℕ in Filter.atTop,
      (f n : ℝ) * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) < 1 :=
    (tendsto_order.mp (isSublogRatio_iff.mp hf_o)).2 1 (by norm_num)
  obtain ⟨N₃, hN₃⟩ := Filter.eventually_atTop.mp hev_f
  refine ⟨max N₁ (max N₂ N₃), le_trans hN1_16 (le_max_left _ _),
    fun {V} _ G w k D hn2 hn hcm_m hw hk hD hD_poly ↦ ?_⟩
  set n := Fintype.card V
  set D' := max 2 D
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn2' : N₂ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn3 : N₃ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hn16 : 16 ≤ n := le_trans hN1_16 hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogn_ge2 : (2 : ℝ) ≤ Real.log (n : ℝ) := log_ge_two_of_sixteen_le hn16
  have hll_ge1 : (1 : ℝ) ≤ Real.log (Real.log (n : ℝ)) := one_le_log_log_of_sixteen_le hn16
  have hD'2 : 2 ≤ D' := le_max_left 2 D
  have hD'_hop : HasHopDiameter G w D' := by
    rw [hasHopDiameter_iff]
    intro u v p hp
    exact ((hasHopDiameter_iff.mp hD) u v p hp).trans (le_max_right 2 D)
  have hdet := (hthm G w k D' hn1 hcm_m hw hk (by omega) hD'_hop).2 hn2 hD'2
  have hD'_le : (D' : ℝ) ≤ (C_D + 2) * (Real.log (n : ℝ)) ^ d := by
    have hlog_pow1 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ d := one_le_pow₀ (by linarith)
    unfold D'
    rw [Nat.cast_max]
    refine max_le ?_ ?_
    · push_cast; nlinarith
    · exact hD_poly.trans (by nlinarith)
  have hD'_pow : (D' : ℝ) ^ (f n + 1) ≤ (n : ℝ) ^ (ε / 2) := by
    have h1 : (D' : ℝ) ≤ (C_D + 2) * ((f n : ℝ) + 1) ^ d * (Real.log (n : ℝ)) ^ d := by
      have hf1 : (1 : ℝ) ≤ ((f n : ℝ) + 1) ^ d :=
        one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) (f n)])
      have := mul_le_mul_of_nonneg_left hf1 (by positivity : 0 ≤ C_D + 2)
      have := mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ (Real.log (n : ℝ)) ^ d)
      linarith
    calc (D' : ℝ) ^ (f n + 1)
        ≤ ((C_D + 2) * ((f n : ℝ) + 1) ^ d * (Real.log (n : ℝ)) ^ d) ^ (f n + 1) :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) h1 _
      _ = ((C_D + 2) * ((f n : ℝ) + 1) ^ d * (Real.log (n : ℝ)) ^ d) ^ (1 * (f n : ℝ) + 1) := by
          rw [← Real.rpow_natCast]; congr 1; push_cast; ring
      _ ≤ (n : ℝ) ^ (ε / 2) := hsubD n hn2'
  dsimp only
  refine ⟨hdet.1, ?_, ?_, ?_⟩
  · -- Space
    have hsp := hdet.2.1
    have hpow : (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (1 + (1 : ℝ) / (k : ℝ) + ε / 2) =
        (n : ℝ) ^ (1 + (1 : ℝ) / (k : ℝ) + ε) := by
      rw [← Real.rpow_add hn_pos]; congr 1; ring
    calc (detSmallDiamSpace G w k (f n) D' hn2 (hf_pos n) (by omega) : ℝ)
        ≤ (D' : ℝ) ^ (f n + 1) * (k : ℝ) * (n : ℝ) ^ (1 + (1 : ℝ) / (k : ℝ) + ε / 2) := hsp
      _ ≤ (n : ℝ) ^ (ε / 2) * (k : ℝ) * (n : ℝ) ^ (1 + (1 : ℝ) / (k : ℝ) + ε / 2) := by gcongr
      _ = (k : ℝ) * ((n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (1 + (1 : ℝ) / (k : ℝ) + ε / 2)) := by ring
      _ = (k : ℝ) * (n : ℝ) ^ (1 + (1 : ℝ) / (k : ℝ) + ε) := by rw [hpow]
  · -- Preprocessing
    have hpr := hdet.2.2.1
    have hpow : (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ) + ε / 2) =
        (n : ℝ) ^ ((1 : ℝ) / (k : ℝ) + ε) := by
      rw [← Real.rpow_add hn_pos]; congr 1; ring
    calc (detSmallDiamPreprocCost G w k (f n) D' hn2 (hf_pos n) (by omega) : ℝ)
        ≤ (D' : ℝ) ^ (f n + 1) * (k : ℝ) * (edgeCard G : ℝ) *
            (n : ℝ) ^ ((1 : ℝ) / (k : ℝ) + ε / 2) := hpr
      _ ≤ (n : ℝ) ^ (ε / 2) * (k : ℝ) * (edgeCard G : ℝ) *
            (n : ℝ) ^ ((1 : ℝ) / (k : ℝ) + ε / 2) := by gcongr
      _ = (k : ℝ) * (edgeCard G : ℝ) *
            ((n : ℝ) ^ (ε / 2) * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ) + ε / 2)) := by ring
      _ = (k : ℝ) * (edgeCard G : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ) + ε) := by rw [hpow]
  · -- Polylogarithmic query time
    intro s t F hF
    have hq := hdet.2.2.2 s t F hF
    have hf_le_log : (f n : ℝ) ≤ Real.log (n : ℝ) := by
      have hlt := hN₃ n hn3
      rw [div_lt_iff₀ (by linarith)] at hlt
      have h1 : (f n : ℝ) ≤ (f n : ℝ) * Real.log (Real.log (n : ℝ)) :=
        le_mul_of_one_le_right (Nat.cast_nonneg _) hll_ge1
      linarith
    have hll_le : Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) :=
      le_trans (Real.log_le_sub_one_of_pos (by linarith)) (by linarith)
    have hlogD'_ge : (1 / 2 : ℝ) ≤ Real.log (D' : ℝ) := by
      have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      exact le_trans hlog2_ge (Real.log_le_log (by norm_num) (by exact_mod_cast hD'2))
    have hdiv_le : Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) / Real.log (D' : ℝ) ≤
        2 * (Real.log (n : ℝ)) ^ 2 := by
      rw [div_le_iff₀ (by linarith)]
      have hprod : Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) ≤ (Real.log (n : ℝ)) ^ 2 := by
        nlinarith
      nlinarith
    have hf3 : (f n : ℝ) ^ 3 ≤ (Real.log (n : ℝ)) ^ 3 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hf_le_log 3
    calc ((detSmallDiamQueryTimed G w k (f n) D' hn2 (hf_pos n) (by omega) s t F hF).2 : ℝ)
        ≤ 4056 * (f n : ℝ) ^ 3 * (D' : ℝ) *
            (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) / Real.log (D' : ℝ)) := hq
      _ ≤ 4056 * (Real.log (n : ℝ)) ^ 3 * ((C_D + 2) * (Real.log (n : ℝ)) ^ d) *
            (2 * (Real.log (n : ℝ)) ^ 2) := by gcongr
      _ = 8112 * (C_D + 2) * (Real.log (n : ℝ)) ^ (d + 5) := by
          have : (Real.log (n : ℝ)) ^ (d + 5) =
              (Real.log (n : ℝ)) ^ 3 * (Real.log (n : ℝ)) ^ d * (Real.log (n : ℝ)) ^ 2 := by
            rw [← pow_add, ← pow_add]; congr 1; omega
          rw [this]; ring

end Papers.arxiv_2304_14184

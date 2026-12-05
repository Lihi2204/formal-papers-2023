module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Arndt, Josh Ascher, Kirk Pruhs, "An
   $O(\log n)$-Competitive Posted-Price Algorithm for Online Matching on the Line",
   arXiv:2310.12394, https://arxiv.org/abs/2310.12394. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import Papers.arxiv_2310_12394.Algorithm
public import Papers.arxiv_2310_12394.Defs
public import Papers.arxiv_2310_12394.HarmonicPotential
public import Papers.arxiv_2310_12394.LineMatching

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Monotonicity Analysis and Posted-Price Mimicry on the Line

Formalizes Section 3 (Monotonicity Analysis) and the line posted-price mimicry theorem from
Section 1 of Stephen Arndt, Josh Ascher, and Kirk Pruhs,
*"An $O(\log n)$-Competitive Posted-Price Algorithm for Online Matching on the Line"*
(`arXiv:2310.12394`):

## Main definitions

* `IsNeighborDist`, `IsMonotoneDist`, `AdjacentAvail`: neighbor-algorithm and monotonicity
  predicates for online matching distributions on a line (for arbitrary domain `D` with
  coordinate map `pos : D → ℝ`).
* `IsStrictPostedPriceChoice`, `IsPostedPriceMimickable`: posted-price mimicry where every price
  vector in the support induces a unique strict cost-minimizing available server.

## Main results

* `neighbor_monotone_iff`: Lemma `lemma:neighbor_monotone` (`main.tex:430-442`).
* `mdhNonTriggerRightProb_mono`, `mdh_mono_non_trigger`: Lemma `lemma:mono_non_trigger`
  (`main.tex:446-452`).
* `mdhIntervalRightProb_constant_trigger`, `mdh_constant_trigger`: Lemma `lemma:constant_trigger`
  (`main.tex:454-460`).
* `mdhAssignPMF_isNeighborDist`, `mdh_is_monotone`: Theorem `thm:mdh-monotone`
  (`main.tex:463-468`).
* `monotone_neighbor_is_posted_price_mimickable`, `mdh_is_posted_price_mimickable`: every
  monotone neighbor distribution on the line (and in particular MDH) is mimicked by a finite
  distribution over posted price vectors (`main.tex:146-148`).
-/

public section

namespace Papers.arxiv_2310_12394

open scoped ENNReal

/-! ### Neighbor Algorithms, Monotonicity, and Lemma `lemma:neighbor_monotone` -/

section NeighborMonotone

variable {n : ℕ} {D : Type*}

/-- Adjacent available servers `sL < sR` in `Sρ`: both are available and no available server lies
strictly between them (`main.tex:431-432`). -/
@[expose] public def AdjacentAvail (Sρ : Finset (Fin n)) (sL sR : Fin n) : Prop :=
  sL ∈ Sρ ∧ sR ∈ Sρ ∧ sL < sR ∧ ∀ w ∈ Sρ, ¬ (sL < w ∧ w < sR)

/-- A single-step assignment distribution `alg : D → PMF (Fin n)` is a **neighbor algorithm** for
available set `Sρ` and coordinate map `pos : D → ℝ` if it only assigns to available servers in `Sρ`
and never skips over another available server `u ∈ Sρ` between `pos x` and the assigned server
(including matching with probability `1` when `pos x` coincides with an available server;
`main.tex:421,440`). -/
@[expose] public def IsNeighborDist (S : ServerConfig n) (Sρ : Finset (Fin n)) (pos : D → ℝ)
    (alg : D → PMF (Fin n)) : Prop :=
  (∀ x s, s ∈ (alg x).support → s ∈ Sρ) ∧
  (∀ x s, s ∈ (alg x).support → ∀ u ∈ Sρ, u ≠ s →
    ¬ (pos x ≤ S.loc u ∧ S.loc u < S.loc s) ∧ ¬ (S.loc s < S.loc u ∧ S.loc u ≤ pos x))

/-- Monotonicity of a single-step assignment distribution (`main.tex:146-148,438`): as the request
location moves closer to an available server `s ∈ Sρ` from either side, the probability of being
matched to `s` cannot decrease. -/
@[expose] public def IsMonotoneDist (S : ServerConfig n) (Sρ : Finset (Fin n)) (pos : D → ℝ)
    (alg : D → PMF (Fin n)) : Prop :=
  ∀ s ∈ Sρ, ∀ u v : D,
    ((pos u ≤ pos v ∧ pos v ≤ S.loc s) ∨ (S.loc s ≤ pos v ∧ pos v ≤ pos u)) →
      (alg u s).toReal ≤ (alg v s).toReal

/-- Characterization of `IsNeighborDist`. -/
public theorem isNeighborDist_iff (S : ServerConfig n) (Sρ : Finset (Fin n)) (pos : D → ℝ)
    (alg : D → PMF (Fin n)) :
    IsNeighborDist S Sρ pos alg ↔
      (∀ x s, s ∈ (alg x).support → s ∈ Sρ) ∧
      (∀ x s, s ∈ (alg x).support → ∀ u ∈ Sρ, u ≠ s →
        ¬ (pos x ≤ S.loc u ∧ S.loc u < S.loc s) ∧ ¬ (S.loc s < S.loc u ∧ S.loc u ≤ pos x)) :=
  Iff.rfl

/-- Characterization of `IsMonotoneDist`. -/
public theorem isMonotoneDist_iff (S : ServerConfig n) (Sρ : Finset (Fin n)) (pos : D → ℝ)
    (alg : D → PMF (Fin n)) :
    IsMonotoneDist S Sρ pos alg ↔
      ∀ s ∈ Sρ, ∀ u v : D,
        ((pos u ≤ pos v ∧ pos v ≤ S.loc s) ∨ (S.loc s ≤ pos v ∧ pos v ≤ pos u)) →
          (alg u s).toReal ≤ (alg v s).toReal :=
  Iff.rfl

/-- Helper: if a PMF on `Fin n` has support contained in `{s}`, then its value at `s` is `1`. -/
private theorem pmf_toReal_eq_one_of_support_subset_singleton {μ : PMF (Fin n)} {s : Fin n}
    (hsub : ∀ x, x ∈ μ.support → x = s) : (μ s).toReal = 1 := by
  have hts := PMF.tsum_coe μ
  rw [tsum_fintype] at hts
  have hsum : ∑ x : Fin n, μ x = μ s := by
    rw [Finset.sum_eq_single s]
    · intro b _ hbs
      by_contra hne
      exact hbs (hsub b ((PMF.mem_support_iff μ b).mpr hne))
    · intro hs; exact (hs (Finset.mem_univ s)).elim
  rw [hsum] at hts
  rw [hts, ENNReal.toReal_one]

/-- Helper: if a PMF on `Fin n` has support contained in `{sL, sR}` with `sL ≠ sR`, then
`(μ sL).toReal + (μ sR).toReal = 1`. -/
private theorem pmf_toReal_pair_sum_eq_one {μ : PMF (Fin n)} {sL sR : Fin n} (hne : sL ≠ sR)
    (hsub : ∀ x, x ∈ μ.support → x = sL ∨ x = sR) :
    (μ sL).toReal + (μ sR).toReal = 1 := by
  have hts := PMF.tsum_coe μ
  rw [tsum_fintype] at hts
  have hsum : ∑ x : Fin n, μ x = μ sL + μ sR := by
    have hpair : ({sL, sR} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hpair]
    · exact Finset.sum_pair hne
    · intro b _ hb
      by_contra h0
      rcases hsub b ((PMF.mem_support_iff μ b).mpr h0) with rfl | rfl
      · exact hb (Finset.mem_insert_self _ _)
      · exact hb (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  rw [hsum] at hts
  rw [← ENNReal.toReal_add (PMF.apply_ne_top μ sL) (PMF.apply_ne_top μ sR), hts, ENNReal.toReal_one]

/-- Any PMF value has `.toReal ≤ 1`. -/
private theorem pmf_toReal_le_one (μ : PMF (Fin n)) (s : Fin n) : (μ s).toReal ≤ 1 := by
  have hle : μ s ≤ 1 := PMF.coe_le_one μ s
  have h := ENNReal.toReal_mono ENNReal.one_ne_top hle
  simpa using h

/-- For a neighbor algorithm, if `pos x = S.loc s` with `s ∈ Sρ`, then `alg x` assigns to `s`
with probability `1`. -/
public theorem isNeighborDist_toReal_eq_one_of_eq {S : ServerConfig n} {Sρ : Finset (Fin n)}
    {pos : D → ℝ} {alg : D → PMF (Fin n)} (hnb : IsNeighborDist S Sρ pos alg)
    {x : D} {s : Fin n} (hs : s ∈ Sρ) (heq : pos x = S.loc s) :
    (alg x s).toReal = 1 := by
  refine pmf_toReal_eq_one_of_support_subset_singleton fun y hy ↦ ?_
  by_contra hne
  have hcond := hnb.2 x y hy s hs (Ne.symm hne)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hcond.2 ⟨S.strictMono hlt, le_of_eq heq.symm⟩
  · exact hcond.1 ⟨le_of_eq heq, S.strictMono hgt⟩

/-- For a neighbor algorithm, if `pos x ≤ S.loc s` and `s` is the leftmost server in `Sρ`, then
`alg x` assigns to `s` with probability `1`. -/
public theorem isNeighborDist_toReal_eq_one_of_leftmost {S : ServerConfig n} {Sρ : Finset (Fin n)}
    {pos : D → ℝ} {alg : D → PMF (Fin n)} (hnb : IsNeighborDist S Sρ pos alg)
    {x : D} {s : Fin n} (hs : s ∈ Sρ) (hle : pos x ≤ S.loc s)
    (hmin : ∀ u ∈ Sρ, s ≤ u) : (alg x s).toReal = 1 := by
  refine pmf_toReal_eq_one_of_support_subset_singleton fun y hy ↦ ?_
  by_contra hne
  have hyρ := hnb.1 x y hy
  have hsy : s < y := lt_of_le_of_ne (hmin y hyρ) (Ne.symm hne)
  exact (hnb.2 x y hy s hs (Ne.symm hne)).1 ⟨hle, S.strictMono hsy⟩

/-- For a neighbor algorithm, if `S.loc s ≤ pos x` and `s` is the rightmost server in `Sρ`, then
`alg x` assigns to `s` with probability `1`. -/
public theorem isNeighborDist_toReal_eq_one_of_rightmost {S : ServerConfig n} {Sρ : Finset (Fin n)}
    {pos : D → ℝ} {alg : D → PMF (Fin n)} (hnb : IsNeighborDist S Sρ pos alg)
    {x : D} {s : Fin n} (hs : s ∈ Sρ) (hle : S.loc s ≤ pos x)
    (hmax : ∀ u ∈ Sρ, u ≤ s) : (alg x s).toReal = 1 := by
  refine pmf_toReal_eq_one_of_support_subset_singleton fun y hy ↦ ?_
  by_contra hne
  have hyρ := hnb.1 x y hy
  have hys : y < s := lt_of_le_of_ne (hmax y hyρ) hne
  exact (hnb.2 x y hy s hs (Ne.symm hne)).2 ⟨S.strictMono hys, hle⟩

/-- For a neighbor algorithm and adjacent available servers `sL < sR`, any point `x` with
`S.loc sL ≤ pos x ≤ S.loc sR` is supported on `{sL, sR}`. -/
public theorem isNeighborDist_support_pair {S : ServerConfig n} {Sρ : Finset (Fin n)}
    {pos : D → ℝ} {alg : D → PMF (Fin n)} (hnb : IsNeighborDist S Sρ pos alg)
    {sL sR : Fin n} (hadj : AdjacentAvail Sρ sL sR) {x : D}
    (hLx : S.loc sL ≤ pos x) (hxR : pos x ≤ S.loc sR) :
    ∀ y ∈ (alg x).support, y = sL ∨ y = sR := by
  intro y hy
  have hyρ := hnb.1 x y hy
  by_contra hne
  push Not at hne
  rcases hne with ⟨hneL, hneR⟩
  rcases lt_or_gt_of_ne hneL with hyL | hLy
  · exact (hnb.2 x y hy sL hadj.1 (Ne.symm hneL)).2 ⟨S.strictMono hyL, hLx⟩
  · have hRy : sR < y := by
      by_contra hle
      have hyR : y < sR := lt_of_le_of_ne (not_lt.mp hle) hneR
      exact hadj.2.2.2 y hyρ ⟨hLy, hyR⟩
    exact (hnb.2 x y hy sR hadj.2.1 (Ne.symm hneR)).1 ⟨hxR, S.strictMono hRy⟩

/-- Lemma `lemma:neighbor_monotone` (`main.tex:430-442`): a neighbor algorithm is monotone if and
only if for every pair of adjacent available servers `sL < sR`, the probability of assigning a
request in `(sL, sR)` to `sR` is non-decreasing across `(sL, sR)`. -/
public theorem neighbor_monotone_iff {S : ServerConfig n} {Sρ : Finset (Fin n)}
    {pos : D → ℝ} (hpos : Function.Injective pos) {alg : D → PMF (Fin n)}
    (hnb : IsNeighborDist S Sρ pos alg) :
    IsMonotoneDist S Sρ pos alg ↔
      ∀ sL sR, AdjacentAvail Sρ sL sR →
        ∀ u v : D, S.loc sL < pos u → pos u ≤ pos v → pos v < S.loc sR →
          (alg u sR).toReal ≤ (alg v sR).toReal := by
  constructor
  · intro hmono sL sR hadj u v _ huv hvR
    exact hmono sR hadj.2.1 u v (Or.inl ⟨huv, le_of_lt hvR⟩)
  · intro hright s hs u v hord
    rcases hord with ⟨huv, hvs⟩ | ⟨hsv, hvu⟩
    · -- Case 1: `pos u ≤ pos v ≤ S.loc s`
      rcases eq_or_lt_of_le huv with heq | huv_lt
      · rw [hpos heq]
      rcases eq_or_lt_of_le hvs with hvs_eq | hvs_lt
      · rw [isNeighborDist_toReal_eq_one_of_eq hnb hs hvs_eq]
        exact pmf_toReal_le_one (alg u) s
      by_cases hskip : ∃ w ∈ Sρ, pos u ≤ S.loc w ∧ S.loc w < S.loc s
      · rcases hskip with ⟨w, hwρ, huw, hws⟩
        have hnot : s ∉ (alg u).support := fun hsupp ↦
          (hnb.2 u s hsupp w hwρ (ne_of_lt (S.strictMono.lt_iff_lt.mp hws))).1 ⟨huw, hws⟩
        have hzero : alg u s = 0 := not_not.mp ((PMF.mem_support_iff (alg u) s).not.mp hnot)
        rw [hzero, ENNReal.toReal_zero]
        exact ENNReal.toReal_nonneg
      · push Not at hskip
        let leftSet := Sρ.filter (fun w ↦ S.loc w < pos u)
        by_cases hleft : leftSet.Nonempty
        · let sL := leftSet.max' hleft
          have hsL_mem : sL ∈ leftSet := Finset.max'_mem leftSet hleft
          rcases Finset.mem_filter.mp hsL_mem with ⟨hsLρ, hsLu⟩
          have hsLs : sL < s := S.strictMono.lt_iff_lt.mp (lt_trans hsLu (lt_trans huv_lt hvs_lt))
          have hadj : AdjacentAvail Sρ sL s := by
            refine ⟨hsLρ, hs, hsLs, fun w hwρ ⟨hsLw, hws⟩ ↦ ?_⟩
            by_cases hwu : S.loc w < pos u
            · have hle : w ≤ sL := Finset.le_max' leftSet w (Finset.mem_filter.mpr ⟨hwρ, hwu⟩)
              exact not_lt.mpr hle hsLw
            · exact not_lt.mpr (hskip w hwρ (not_lt.mp hwu)) (S.strictMono hws)
          exact hright sL s hadj u v hsLu (le_of_lt huv_lt) hvs_lt
        · have hmin : ∀ w ∈ Sρ, s ≤ w := by
            intro w hwρ
            by_contra hlt
            have hws : S.loc w < S.loc s := S.strictMono (lt_of_not_ge hlt)
            by_cases hwu : S.loc w < pos u
            · exact hleft ⟨w, Finset.mem_filter.mpr ⟨hwρ, hwu⟩⟩
            · exact not_lt.mpr (hskip w hwρ (not_lt.mp hwu)) hws
          rw [isNeighborDist_toReal_eq_one_of_leftmost hnb hs (le_of_lt hvs_lt) hmin]
          exact pmf_toReal_le_one (alg u) s
    · -- Case 2: `S.loc s ≤ pos v ≤ pos u`
      rcases eq_or_lt_of_le hvu with heq | hvu_lt
      · rw [hpos heq]
      rcases eq_or_lt_of_le hsv with hsv_eq | hsv_lt
      · rw [isNeighborDist_toReal_eq_one_of_eq hnb hs hsv_eq.symm]
        exact pmf_toReal_le_one (alg u) s
      by_cases hskip : ∃ w ∈ Sρ, S.loc s < S.loc w ∧ S.loc w ≤ pos u
      · rcases hskip with ⟨w, hwρ, hsw, hwu⟩
        have hnot : s ∉ (alg u).support := fun hsupp ↦
          (hnb.2 u s hsupp w hwρ (ne_of_gt (S.strictMono.lt_iff_lt.mp hsw))).2 ⟨hsw, hwu⟩
        have hzero : alg u s = 0 := not_not.mp ((PMF.mem_support_iff (alg u) s).not.mp hnot)
        rw [hzero, ENNReal.toReal_zero]
        exact ENNReal.toReal_nonneg
      · push Not at hskip
        let rightSet := Sρ.filter (fun w ↦ pos u < S.loc w)
        by_cases hrightSet : rightSet.Nonempty
        · let sR := rightSet.min' hrightSet
          have hsR_mem : sR ∈ rightSet := Finset.min'_mem rightSet hrightSet
          rcases Finset.mem_filter.mp hsR_mem with ⟨hsRρ, husR⟩
          have hssR : s < sR := S.strictMono.lt_iff_lt.mp (lt_trans (lt_trans hsv_lt hvu_lt) husR)
          have hadj : AdjacentAvail Sρ s sR := by
            refine ⟨hs, hsRρ, hssR, fun w hwρ ⟨hsw, hwsR⟩ ↦ ?_⟩
            by_cases huw : pos u < S.loc w
            · have hle : sR ≤ w := Finset.min'_le rightSet w (Finset.mem_filter.mpr ⟨hwρ, huw⟩)
              exact not_lt.mpr hle hwsR
            · exact not_lt.mpr (not_lt.mp huw) (hskip w hwρ (S.strictMono hsw))
          have hsum_v : (alg v s).toReal + (alg v sR).toReal = 1 :=
            pmf_toReal_pair_sum_eq_one (ne_of_lt hssR)
              (isNeighborDist_support_pair hnb hadj (le_of_lt hsv_lt)
                (le_of_lt (lt_trans hvu_lt husR)))
          have hsum_u : (alg u s).toReal + (alg u sR).toReal = 1 :=
            pmf_toReal_pair_sum_eq_one (ne_of_lt hssR)
              (isNeighborDist_support_pair hnb hadj (le_of_lt (lt_trans hsv_lt hvu_lt))
                (le_of_lt husR))
          have hle_R := hright s sR hadj v u hsv_lt (le_of_lt hvu_lt) husR
          linarith
        · have hmax : ∀ w ∈ Sρ, w ≤ s := by
            intro w hwρ
            by_contra hlt
            have hsw : S.loc s < S.loc w := S.strictMono (lt_of_not_ge hlt)
            by_cases huw : pos u < S.loc w
            · exact hrightSet ⟨w, Finset.mem_filter.mpr ⟨hwρ, huw⟩⟩
            · exact not_lt.mpr (not_lt.mp huw) (hskip w hwρ hsw)
          rw [isNeighborDist_toReal_eq_one_of_rightmost hnb hs (le_of_lt hsv_lt) hmax]
          exact pmf_toReal_le_one (alg u) s

end NeighborMonotone

/-! ### Monotonicity of Modified Doubled Harmonic (`thm:mdh-monotone`) -/

section MDHMonotone

variable {n : ℕ}

/-- Helper: when `sL < sR` are adjacent in `Sρ`, `countLt S Sρ (S.loc x)` is constant for all
`x ∈ (sL, sR)`. -/
private theorem countLt_eq_on_adj_interval (S : ServerConfig n) {Sρ : Finset (Fin n)}
    {sL sR u v : Fin n} (hadj : AdjacentAvail Sρ sL sR)
    (hLu : sL < u) (huv : u ≤ v) (hvR : v < sR) :
    countLt S Sρ (S.loc u) = countLt S Sρ (S.loc v) :=
  countLt_eq_of_no_mem_Ico S Sρ (S.strictMono.monotone huv) fun w hw ⟨huw, hwv⟩ ↦
    hadj.2.2.2 w hw ⟨lt_of_lt_of_le hLu (S.strictMono.le_iff_le.mp huw),
      lt_trans (S.strictMono.lt_iff_lt.mp hwv) hvR⟩

/-- Lemma `lemma:mono_non_trigger` (`main.tex:446-452`): `mdhNonTriggerRightProb` is non-decreasing
across the entire closed interval `[sL, sR]` between adjacent available servers `sL < sR`. -/
public theorem mdhNonTriggerRightProb_mono (S : ServerConfig n) {Z : ℝ} (hZ : 0 < Z)
    {Sρ Sι : Finset (Fin n)} (hcard : Sρ.card = Sι.card)
    {sL sR : Fin n} (hadj : AdjacentAvail Sρ sL sR)
    {u v : Fin n} (hLu : sL ≤ u) (huv : u ≤ v) (hvR : v ≤ sR) :
    mdhNonTriggerRightProb S Z Sρ Sι sL sR u ≤ mdhNonTriggerRightProb S Z Sρ Sι sL sR v := by
  rcases eq_or_lt_of_le hLu with hu_eq | hLu_lt
  · rw [← hu_eq, mdhNonTriggerRightProb_left]
    exact (mdhNonTriggerRightProb_mem_Icc S Z Sρ Sι sL sR v).1
  rcases eq_or_lt_of_le hvR with hv_eq | hvR_lt
  · rw [hv_eq, mdhNonTriggerRightProb_right S Z Sρ Sι hadj.2.2.1]
    exact (mdhNonTriggerRightProb_mem_Icc S Z Sρ Sι sL sR u).2
  have huR_lt : u < sR := lt_of_le_of_lt huv hvR_lt
  have hLv_lt : sL < v := lt_of_lt_of_le hLu_lt huv
  by_cases hLuI : InLeftIsland S Sρ Sι (S.loc u)
  · rw [mdhNonTriggerRightProb_of_leftIsland S Z Sρ Sι (ne_of_gt hLu_lt) (ne_of_lt huR_lt) hLuI]
    exact (mdhNonTriggerRightProb_mem_Icc S Z Sρ Sι sL sR v).1
  by_cases hRvI : InRightIsland S Sρ Sι (S.loc v)
  · rw [mdhNonTriggerRightProb_of_rightIsland S Z Sρ Sι (ne_of_gt hLv_lt) (ne_of_lt hvR_lt) hRvI]
    exact (mdhNonTriggerRightProb_mem_Icc S Z Sρ Sι sL sR u).2
  by_cases hRuI : InRightIsland S Sρ Sι (S.loc u)
  · exfalso
    have hcntρ := countLt_eq_on_adj_interval S hadj hLu_lt huv hvR_lt
    have hmono_le := countLe_mono S Sι (S.strictMono.monotone huv)
    have hRuI' := (inRightIsland_iff S Sρ Sι (S.loc u)).mp hRuI
    have hRvI' := (inRightIsland_iff S Sρ Sι (S.loc v)).not.mp hRvI
    omega
  by_cases hLvI : InLeftIsland S Sρ Sι (S.loc v)
  · exfalso
    have hcntρ := countLt_eq_on_adj_interval S hadj hLu_lt huv hvR_lt
    have hmono_lt := countLt_mono S Sι (S.strictMono.monotone huv)
    have hLuI' := (inLeftIsland_iff S Sρ Sι (S.loc u)).not.mp hLuI
    have hLvI' := (inLeftIsland_iff S Sρ Sι (S.loc v)).mp hLvI
    omega
  -- Both `u` and `v` are in the Stationary Island!
  have huS : InStationaryIsland S Sρ Sι (S.loc u) :=
    inStationaryIsland_of_not_left_right S Sρ Sι hLuI hRuI
  have hvS : InStationaryIsland S Sρ Sι (S.loc v) :=
    inStationaryIsland_of_not_left_right S Sρ Sι hLvI hRvI
  have hcntρ := countLt_eq_on_adj_interval S hadj hLu_lt huv hvR_lt
  rcases (inStationaryIsland_iff S Sρ Sι (S.loc u)).mp huS with ⟨huLt, _⟩
  rcases (inStationaryIsland_iff S Sρ Sι (S.loc v)).mp hvS with ⟨_, hvLe⟩
  -- No imaginary server lies in `[u, v]`
  have hno_ι : ∀ w ∈ Sι, ¬ (u ≤ w ∧ w ≤ v) := by
    intro w hwι ⟨huw, hwv⟩
    have hlt_card := countLt_lt_countLe_of_mem_Icc S Sι (S.strictMono.monotone huv)
      hwι (S.strictMono.monotone huw) (S.strictMono.monotone hwv)
    omega
  -- Same left and right imaginary neighbors for `u` and `v`
  rcases obs_well_defined_stationary S Sρ Sι hcard ⟨sL, hadj.1, hLu_lt⟩ ⟨sR, hadj.2.1, huR_lt⟩ huS
    with ⟨⟨aL, haLι, haLu⟩, ⟨aR, haRι, huaR⟩⟩
  cases hiL : leftNeighbor Sι u with
  | none => exact absurd (leftNeighbor_eq_none_iff.mp hiL aL haLι) (not_le.mpr haLu)
  | some iL =>
    cases hiR : rightNeighbor Sι u with
    | none => exact absurd (rightNeighbor_eq_none_iff.mp hiR aR haRι) (not_le.mpr huaR)
    | some iR =>
      rcases leftNeighbor_eq_some_iff.mp hiL with ⟨hiLι, hiLu, hiLmax⟩
      rcases rightNeighbor_eq_some_iff.mp hiR with ⟨hiRι, huiR, hiRmin⟩
      have hviR : v < iR := by
        by_contra hle
        exact hno_ι iR hiRι ⟨le_of_lt huiR, not_lt.mp hle⟩
      have hiLv : leftNeighbor Sι v = some iL := by
        refine leftNeighbor_eq_some_iff.mpr ⟨hiLι, lt_of_lt_of_le hiLu huv, fun w hwι hwv ↦ ?_⟩
        have hwu : w < u := by
          by_contra hge
          exact hno_ι w hwι ⟨not_lt.mp hge, le_of_lt hwv⟩
        exact hiLmax w hwι hwu
      have hiRv : rightNeighbor Sι v = some iR := by
        refine rightNeighbor_eq_some_iff.mpr ⟨hiRι, hviR, fun w hwι hvw ↦ ?_⟩
        exact hiRmin w hwι (lt_of_le_of_lt huv hvw)
      rw [mdhNonTriggerRightProb_of_stationary S Z Sρ Sι (ne_of_gt hLu_lt) (ne_of_lt huR_lt)
          hLuI hRuI hiL hiR,
        mdhNonTriggerRightProb_of_stationary S Z Sρ Sι (ne_of_gt hLv_lt) (ne_of_lt hvR_lt)
          hLvI hRvI hiLv hiRv]
      by_cases htop : pseudoDist S Z iL u = ⊤ ∧ pseudoDist S Z u iR = ⊤
      · rw [htop.1, htop.2, harmonicRightProb_top_top]
        exact harmonicRightProb_nonneg _ _
      · have hfin : pseudoDist S Z iL u ≠ ⊤ ∨ pseudoDist S Z u iR ≠ ⊤ := by tauto
        exact harmonicRightProb_mono
          (pseudoDist_mono_right S Z (le_of_lt hiLu) huv)
          (pseudoDist_mono_left S Z huv (le_of_lt hviR))
          (pseudoDist_pos_of_ne S hZ (ne_of_lt hiLu))
          (pseudoDist_pos_of_ne S hZ (ne_of_lt hviR))
          hfin

/-- Lemma `lemma:mono_non_trigger` (`main.tex:446-452`) phrased directly in terms of `mdhAssignPMF`
on non-trigger points in `(sL, sR)`. -/
public theorem mdh_mono_non_trigger (S : ServerConfig n) {Z : ℝ} (hZ : 0 < Z) {t : ℕ}
    (hist : Fin t → Fin n) (ht : t < n) {Sρ Sι : Finset (Fin n)} (hcard : Sρ.card = Sι.card)
    {sL sR : Fin n} (hadj : AdjacentAvail Sρ sL sR)
    {u v : Fin n} (hLu : sL < u) (huv : u ≤ v) (hvR : v < sR)
    (hu_nt : IsNonTriggerPoint S Z hist ht u) (hv_nt : IsNonTriggerPoint S Z hist ht v) :
    (mdhAssignPMF S Z hist ht Sρ Sι u sR).toReal ≤
      (mdhAssignPMF S Z hist ht Sρ Sι v sR).toReal := by
  have hu_not : u ∉ Sρ := fun huρ ↦ hadj.2.2.2 u huρ ⟨hLu, lt_of_le_of_lt huv hvR⟩
  have hv_not : v ∉ Sρ := fun hvρ ↦ hadj.2.2.2 v hvρ ⟨lt_of_lt_of_le hLu huv, hvR⟩
  have hLu_nb : leftNeighbor Sρ u = some sL := leftNeighbor_eq_some_iff.mpr
    ⟨hadj.1, hLu, fun w hwρ hwu ↦ by
      by_contra hgt
      exact hadj.2.2.2 w hwρ ⟨lt_of_not_ge hgt, lt_trans hwu (lt_of_le_of_lt huv hvR)⟩⟩
  have hRu_nb : rightNeighbor Sρ u = some sR := rightNeighbor_eq_some_iff.mpr
    ⟨hadj.2.1, lt_of_le_of_lt huv hvR, fun w hwρ huw ↦ by
      by_contra hgt; exact hadj.2.2.2 w hwρ ⟨lt_trans hLu huw, lt_of_not_ge hgt⟩⟩
  have hLv_nb : leftNeighbor Sρ v = some sL := leftNeighbor_eq_some_iff.mpr
    ⟨hadj.1, lt_of_lt_of_le hLu huv, fun w hwρ hwv ↦ by
      by_contra hgt; exact hadj.2.2.2 w hwρ ⟨lt_of_not_ge hgt, lt_trans hwv hvR⟩⟩
  have hRv_nb : rightNeighbor Sρ v = some sR := rightNeighbor_eq_some_iff.mpr
    ⟨hadj.2.1, hvR, fun w hwρ hvw ↦ by
      by_contra hgt
      exact hadj.2.2.2 w hwρ ⟨lt_trans (lt_of_lt_of_le hLu huv) hvw, lt_of_not_ge hgt⟩⟩
  rw [mdhAssignPMF_of_neighbors S Z hist ht hu_not hLu_nb hRu_nb,
    mdhAssignPMF_of_neighbors S Z hist ht hv_not hLv_nb hRv_nb]
  have hne : sL ≠ sR := ne_of_lt hadj.2.2.1
  have hu_mem := mdhIntervalRightProb_mem_Icc S Z hist ht Sρ Sι sL sR u
  have hv_mem := mdhIntervalRightProb_mem_Icc S Z hist ht Sρ Sι sL sR v
  rw [twoPointPMF_apply_right hne hu_mem.1 hu_mem.2,
    twoPointPMF_apply_right hne hv_mem.1 hv_mem.2,
    mdhIntervalRightProb_of_nonTrigger S Z hist ht Sρ Sι hLu (lt_of_le_of_lt huv hvR) hu_nt,
    mdhIntervalRightProb_of_nonTrigger S Z hist ht Sρ Sι (lt_of_lt_of_le hLu huv) hvR hv_nt]
  exact mdhNonTriggerRightProb_mono S hZ hcard hadj (le_of_lt hLu) huv (le_of_lt hvR)

/-- Lemma `lemma:constant_trigger` (`main.tex:454-460`): on any subinterval `[u, v] ⊆ (sL, sR)`
consisting solely of trigger points and lying entirely on one side of the midpoint
`m = (sL + sR) / 2`, `mdhIntervalRightProb` is constant. -/
public theorem mdhIntervalRightProb_constant_trigger (S : ServerConfig n) (Z : ℝ) {t : ℕ}
    (hist : Fin t → Fin n) (ht : t < n) (Sρ Sι : Finset (Fin n))
    {sL sR u v : Fin n} (hLu : sL < u) (huv : u ≤ v) (hvR : v < sR)
    (htrig : ∀ w : Fin n, u ≤ w → w ≤ v → IsTriggerPoint S Z hist ht w)
    (hside : (S.loc u < (S.loc sL + S.loc sR) / 2 ∧ S.loc v < (S.loc sL + S.loc sR) / 2) ∨
      ((S.loc sL + S.loc sR) / 2 ≤ S.loc u ∧ (S.loc sL + S.loc sR) / 2 ≤ S.loc v)) :
    mdhIntervalRightProb S Z hist ht Sρ Sι sL sR u =
      mdhIntervalRightProb S Z hist ht Sρ Sι sL sR v := by
  have hu_t : ¬ IsNonTriggerPoint S Z hist ht u :=
    (isNonTriggerPoint_iff_not_trigger S Z hist ht u).not.mpr (not_not.mpr (htrig u le_rfl huv))
  have hv_t : ¬ IsNonTriggerPoint S Z hist ht v :=
    (isNonTriggerPoint_iff_not_trigger S Z hist ht v).not.mpr (not_not.mpr (htrig v huv le_rfl))
  rcases anchors_eq_on_trigger_block S Z hist ht hLu huv hvR htrig with ⟨hL_eq, hR_eq⟩
  rw [mdhIntervalRightProb_of_trigger S Z hist ht Sρ Sι hLu (lt_of_le_of_lt huv hvR) hu_t,
    mdhIntervalRightProb_of_trigger S Z hist ht Sρ Sι (lt_of_lt_of_le hLu huv) hvR hv_t]
  rw [hL_eq, hR_eq]
  rcases hside with ⟨hu_m, hv_m⟩ | ⟨hu_m, hv_m⟩
  · simp only [hu_m, hv_m, ↓reduceIte]
  · simp only [not_lt.mpr hu_m, not_lt.mpr hv_m, ↓reduceIte]

/-- Lemma `lemma:constant_trigger` (`main.tex:454-460`) phrased directly in terms of
`mdhAssignPMF`. -/
public theorem mdh_constant_trigger (S : ServerConfig n) (Z : ℝ) {t : ℕ}
    (hist : Fin t → Fin n) (ht : t < n) {Sρ Sι : Finset (Fin n)}
    {sL sR u v : Fin n} (hadj : AdjacentAvail Sρ sL sR)
    (hLu : sL < u) (huv : u ≤ v) (hvR : v < sR)
    (htrig : ∀ w : Fin n, u ≤ w → w ≤ v → IsTriggerPoint S Z hist ht w)
    (hside : (S.loc u < (S.loc sL + S.loc sR) / 2 ∧ S.loc v < (S.loc sL + S.loc sR) / 2) ∨
      ((S.loc sL + S.loc sR) / 2 ≤ S.loc u ∧ (S.loc sL + S.loc sR) / 2 ≤ S.loc v)) :
    (mdhAssignPMF S Z hist ht Sρ Sι u sR).toReal =
      (mdhAssignPMF S Z hist ht Sρ Sι v sR).toReal := by
  have hu_not : u ∉ Sρ := fun huρ ↦ hadj.2.2.2 u huρ ⟨hLu, lt_of_le_of_lt huv hvR⟩
  have hv_not : v ∉ Sρ := fun hvρ ↦ hadj.2.2.2 v hvρ ⟨lt_of_lt_of_le hLu huv, hvR⟩
  have hLu_nb : leftNeighbor Sρ u = some sL := leftNeighbor_eq_some_iff.mpr
    ⟨hadj.1, hLu, fun w hwρ hwu ↦ by
      by_contra hgt
      exact hadj.2.2.2 w hwρ ⟨lt_of_not_ge hgt, lt_trans hwu (lt_of_le_of_lt huv hvR)⟩⟩
  have hRu_nb : rightNeighbor Sρ u = some sR := rightNeighbor_eq_some_iff.mpr
    ⟨hadj.2.1, lt_of_le_of_lt huv hvR, fun w hwρ huw ↦ by
      by_contra hgt; exact hadj.2.2.2 w hwρ ⟨lt_trans hLu huw, lt_of_not_ge hgt⟩⟩
  have hLv_nb : leftNeighbor Sρ v = some sL := leftNeighbor_eq_some_iff.mpr
    ⟨hadj.1, lt_of_lt_of_le hLu huv, fun w hwρ hwv ↦ by
      by_contra hgt; exact hadj.2.2.2 w hwρ ⟨lt_of_not_ge hgt, lt_trans hwv hvR⟩⟩
  have hRv_nb : rightNeighbor Sρ v = some sR := rightNeighbor_eq_some_iff.mpr
    ⟨hadj.2.1, hvR, fun w hwρ hvw ↦ by
      by_contra hgt
      exact hadj.2.2.2 w hwρ ⟨lt_trans (lt_of_lt_of_le hLu huv) hvw, lt_of_not_ge hgt⟩⟩
  rw [mdhAssignPMF_of_neighbors S Z hist ht hu_not hLu_nb hRu_nb,
    mdhAssignPMF_of_neighbors S Z hist ht hv_not hLv_nb hRv_nb,
    mdhIntervalRightProb_constant_trigger S Z hist ht Sρ Sι hLu huv hvR htrig hside]

/-- Monotonicity of `mdhIntervalRightProb` across all points (both trigger and non-trigger) in
`(sL, sR)`. -/
public theorem mdhIntervalRightProb_mono (S : ServerConfig n) {Z : ℝ} (hZ : 0 < Z) {t : ℕ}
    (hist : Fin t → Fin n) (ht : t < n) {Sρ Sι : Finset (Fin n)} (hcard : Sρ.card = Sι.card)
    {sL sR : Fin n} (hadj : AdjacentAvail Sρ sL sR)
    {u v : Fin n} (hLu : sL < u) (huv : u ≤ v) (hvR : v < sR) :
    mdhIntervalRightProb S Z hist ht Sρ Sι sL sR u ≤
      mdhIntervalRightProb S Z hist ht Sρ Sι sL sR v := by
  let p := mdhNonTriggerRightProb S Z Sρ Sι sL sR
  have hp_mono : ∀ {a b : Fin n}, sL ≤ a → a ≤ b → b ≤ sR → p a ≤ p b :=
    fun ha hab hb ↦ mdhNonTriggerRightProb_mono S hZ hcard hadj ha hab hb
  have htrig_sandwich : ∀ {x : Fin n} (hLx : sL < x) (hxR : x < sR),
      ¬ IsNonTriggerPoint S Z hist ht x →
      p (leftAnchor S Z hist ht sL x hLx) ≤ mdhIntervalRightProb S Z hist ht Sρ Sι sL sR x ∧
      mdhIntervalRightProb S Z hist ht Sρ Sι sL sR x ≤ p (rightAnchor S Z hist ht sR x hxR) := by
    intro x hLx hxR hnt
    have hLspec := leftAnchor_spec S Z hist ht hLx
    have hRspec := rightAnchor_spec S Z hist ht hxR
    have hLR : p (leftAnchor S Z hist ht sL x hLx) ≤ p (rightAnchor S Z hist ht sR x hxR) :=
      hp_mono hLspec.1 (le_of_lt (lt_trans hLspec.2.1 hRspec.1)) hRspec.2.1
    rw [mdhIntervalRightProb_of_trigger S Z hist ht Sρ Sι hLx hxR hnt]
    split_ifs
    · exact ⟨hLR, le_rfl⟩
    · exact ⟨le_rfl, hLR⟩
    · exact ⟨le_rfl, hLR⟩
    · exact ⟨hLR, le_rfl⟩
  by_cases hu : IsNonTriggerPoint S Z hist ht u
  · rw [mdhIntervalRightProb_of_nonTrigger S Z hist ht Sρ Sι hLu (lt_of_le_of_lt huv hvR) hu]
    by_cases hv : IsNonTriggerPoint S Z hist ht v
    · rw [mdhIntervalRightProb_of_nonTrigger S Z hist ht Sρ Sι (lt_of_lt_of_le hLu huv) hvR hv]
      exact hp_mono (le_of_lt hLu) huv (le_of_lt hvR)
    · have huv_lt : u < v := lt_of_le_of_ne huv (fun heq ↦ hv (heq ▸ hu))
      have hvL_spec := leftAnchor_spec S Z hist ht (lt_of_lt_of_le hLu huv)
      have hu_le : u ≤ leftAnchor S Z hist ht sL v (lt_of_lt_of_le hLu huv) :=
        hvL_spec.2.2.2 u (le_of_lt hLu) huv_lt (Or.inl hu)
      exact le_trans (hp_mono (le_of_lt hLu) hu_le (le_of_lt (lt_trans hvL_spec.2.1 hvR)))
        (htrig_sandwich (lt_of_lt_of_le hLu huv) hvR hv).1
  · by_cases hv : IsNonTriggerPoint S Z hist ht v
    · rw [mdhIntervalRightProb_of_nonTrigger S Z hist ht Sρ Sι (lt_of_lt_of_le hLu huv) hvR hv]
      have huv_lt : u < v := lt_of_le_of_ne huv (fun heq ↦ hu (heq ▸ hv))
      have huR_spec := rightAnchor_spec S Z hist ht (lt_of_le_of_lt huv hvR)
      have hle_v : rightAnchor S Z hist ht sR u (lt_of_le_of_lt huv hvR) ≤ v :=
        huR_spec.2.2.2 v huv_lt (le_of_lt hvR) (Or.inl hv)
      exact le_trans (htrig_sandwich hLu (lt_of_le_of_lt huv hvR) hu).2
        (hp_mono (le_of_lt (lt_trans hLu huR_spec.1)) hle_v (le_of_lt hvR))
    · by_cases hmid : ∃ w : Fin n, u ≤ w ∧ w ≤ v ∧ IsNonTriggerPoint S Z hist ht w
      · rcases hmid with ⟨w, huw, hwv, hw_nt⟩
        have huw_lt : u < w := lt_of_le_of_ne huw (fun heq ↦ hu (heq ▸ hw_nt))
        have hwv_lt : w < v := lt_of_le_of_ne hwv (fun heq ↦ hv (heq.symm ▸ hw_nt))
        have huR_spec := rightAnchor_spec S Z hist ht (lt_of_le_of_lt huv hvR)
        have hvL_spec := leftAnchor_spec S Z hist ht (lt_of_lt_of_le hLu huv)
        have h1 : rightAnchor S Z hist ht sR u (lt_of_le_of_lt huv hvR) ≤ w :=
          huR_spec.2.2.2 w huw_lt (le_of_lt (lt_of_le_of_lt hwv hvR)) (Or.inl hw_nt)
        have h2 : w ≤ leftAnchor S Z hist ht sL v (lt_of_lt_of_le hLu huv) :=
          hvL_spec.2.2.2 w (le_of_lt (lt_of_lt_of_le hLu huw)) hwv_lt (Or.inl hw_nt)
        exact le_trans (htrig_sandwich hLu (lt_of_le_of_lt huv hvR) hu).2
          (le_trans (hp_mono (le_of_lt (lt_trans hLu huR_spec.1)) (le_trans h1 h2)
            (le_of_lt (lt_trans hvL_spec.2.1 hvR)))
            (htrig_sandwich (lt_of_lt_of_le hLu huv) hvR hv).1)
      · have htrig : ∀ w : Fin n, u ≤ w → w ≤ v → IsTriggerPoint S Z hist ht w := by
          intro w huw hwv
          by_contra hnt
          exact hmid ⟨w, huw, hwv, (isNonTriggerPoint_iff_not_trigger S Z hist ht w).mpr hnt⟩
        rcases anchors_eq_on_trigger_block S Z hist ht hLu huv hvR htrig with ⟨hL_eq, hR_eq⟩
        have hLspec := leftAnchor_spec S Z hist ht (lt_of_lt_of_le hLu huv)
        have hRspec := rightAnchor_spec S Z hist ht hvR
        have hLR : p (leftAnchor S Z hist ht sL v (lt_of_lt_of_le hLu huv)) ≤
            p (rightAnchor S Z hist ht sR v hvR) :=
          hp_mono hLspec.1 (le_of_lt (lt_trans hLspec.2.1 hRspec.1)) hRspec.2.1
        rw [mdhIntervalRightProb_of_trigger S Z hist ht Sρ Sι hLu (lt_of_le_of_lt huv hvR) hu,
          mdhIntervalRightProb_of_trigger S Z hist ht Sρ Sι (lt_of_lt_of_le hLu huv) hvR hv]
        rw [hL_eq, hR_eq]
        by_cases h1 : p (rightAnchor S Z hist ht sR v hvR) < 1 / 2
        · simp only [p] at h1; simp only [h1, ↓reduceIte, le_rfl]
        · by_cases h2 : 1 / 2 < p (leftAnchor S Z hist ht sL v (lt_of_lt_of_le hLu huv))
          · simp only [p] at h1 h2; simp only [h1, h2, ↓reduceIte, le_rfl]
          · simp only [p] at h1 h2
            simp only [h1, h2, ↓reduceIte]
            by_cases h3 : S.loc u < (S.loc sL + S.loc sR) / 2 <;>
              by_cases h4 : S.loc v < (S.loc sL + S.loc sR) / 2 <;>
              simp only [h3, h4, ↓reduceIte]
            · exact le_rfl
            · exact hLR
            · exact absurd (lt_of_le_of_lt (S.strictMono.monotone huv) h4) h3
            · exact le_rfl

/-- Modified Doubled Harmonic is a neighbor algorithm (`main.tex:421`). -/
public theorem mdhAssignPMF_isNeighborDist (S : ServerConfig n) (Z : ℝ) {t : ℕ}
    (hist : Fin t → Fin n) (ht : t < n) {Sρ Sι : Finset (Fin n)} (hSρ : Sρ.Nonempty) :
    IsNeighborDist S Sρ S.loc (mdhAssignPMF S Z hist ht Sρ Sι) := by
  refine ⟨fun x s hs ↦ mem_support_mdhAssignPMF S Z hist ht hSρ hs, fun x s hs u huρ hus ↦ ?_⟩
  by_cases hxρ : x ∈ Sρ
  · rw [mdhAssignPMF_of_mem S Z hist ht hxρ, PMF.mem_support_pure_iff] at hs
    subst hs
    exact ⟨fun ⟨h1, h2⟩ ↦ not_lt.mpr h1 h2, fun ⟨h1, h2⟩ ↦ not_lt.mpr h2 h1⟩
  · cases hL : leftNeighbor Sρ x with
    | none =>
      cases hR : rightNeighbor Sρ x with
      | none =>
        exfalso
        rcases hSρ with ⟨a, ha⟩
        exact hxρ ((le_antisymm (rightNeighbor_eq_none_iff.mp hR a ha)
          (leftNeighbor_eq_none_iff.mp hL a ha)) ▸ ha)
      | some sR =>
        rw [mdhAssignPMF_of_left_none S Z hist ht hxρ hL hR, PMF.mem_support_pure_iff] at hs
        rcases rightNeighbor_eq_some_iff.mp hR with ⟨_, hxR, hRmin⟩
        have hxu : x ≤ u := leftNeighbor_eq_none_iff.mp hL u huρ
        have hxu_lt : x < u := lt_of_le_of_ne hxu (fun heq ↦ hxρ (heq ▸ huρ))
        have hRu : sR ≤ u := hRmin u huρ hxu_lt
        subst hs
        exact ⟨fun ⟨_, h2⟩ ↦ not_le.mpr (S.strictMono.lt_iff_lt.mp h2) hRu,
          fun ⟨_, h2⟩ ↦ not_lt.mpr (S.strictMono.le_iff_le.mp h2) hxu_lt⟩
    | some sL =>
      cases hR : rightNeighbor Sρ x with
      | none =>
        rw [mdhAssignPMF_of_right_none S Z hist ht hxρ hL hR, PMF.mem_support_pure_iff] at hs
        rcases leftNeighbor_eq_some_iff.mp hL with ⟨_, hLx, hLmax⟩
        have hux : u ≤ x := rightNeighbor_eq_none_iff.mp hR u huρ
        have hux_lt : u < x := lt_of_le_of_ne hux (fun heq ↦ hxρ (heq.symm ▸ huρ))
        have huL : u ≤ sL := hLmax u huρ hux_lt
        subst hs
        exact ⟨fun ⟨h1, _⟩ ↦ not_lt.mpr (S.strictMono.le_iff_le.mp h1) hux_lt,
          fun ⟨h1, _⟩ ↦ not_le.mpr (S.strictMono.lt_iff_lt.mp h1) huL⟩
      | some sR =>
        rw [mdhAssignPMF_of_neighbors S Z hist ht hxρ hL hR] at hs
        rcases leftNeighbor_eq_some_iff.mp hL with ⟨_, hLx, hLmax⟩
        rcases rightNeighbor_eq_some_iff.mp hR with ⟨_, hxR, hRmin⟩
        rcases mem_support_twoPointPMF hs with rfl | rfl
        · exact ⟨fun ⟨h1, h2⟩ ↦ not_lt.mpr (le_trans (S.strictMono hLx).le h1) h2,
            fun ⟨h1, h2⟩ ↦ by
              have hux : u < x := lt_of_le_of_ne (S.strictMono.le_iff_le.mp h2)
                (fun heq ↦ hxρ (heq.symm ▸ huρ))
              exact not_lt.mpr (hLmax u huρ hux) (S.strictMono.lt_iff_lt.mp h1)⟩
        · exact ⟨fun ⟨h1, h2⟩ ↦ by
              have hxu : x < u := lt_of_le_of_ne (S.strictMono.le_iff_le.mp h1)
                (fun heq ↦ hxρ (heq ▸ huρ))
              exact not_lt.mpr (hRmin u huρ hxu) (S.strictMono.lt_iff_lt.mp h2),
            fun ⟨h1, h2⟩ ↦ not_lt.mpr (le_trans h2 (S.strictMono hxR).le) h1⟩

/-- Theorem `thm:mdh-monotone` (`main.tex:463-468`): Modified Doubled Harmonic is monotone at every
step (whenever `Sρ` is nonempty, `Sρ.card = Sι.card`, and `Z > 0`). -/
public theorem mdh_is_monotone (S : ServerConfig n) {Z : ℝ} (hZ : 0 < Z) {t : ℕ}
    (hist : Fin t → Fin n) (ht : t < n) {Sρ Sι : Finset (Fin n)}
    (hSρ : Sρ.Nonempty) (hcard : Sρ.card = Sι.card) :
    IsMonotoneDist S Sρ S.loc (mdhAssignPMF S Z hist ht Sρ Sι) := by
  rw [neighbor_monotone_iff S.strictMono.injective (mdhAssignPMF_isNeighborDist S Z hist ht hSρ)]
  intro sL sR hadj u v hLu huv hvR
  have hLu' : sL < u := S.strictMono.lt_iff_lt.mp hLu
  have huv' : u ≤ v := S.strictMono.le_iff_le.mp huv
  have hvR' : v < sR := S.strictMono.lt_iff_lt.mp hvR
  have hu_not : u ∉ Sρ := fun huρ ↦ hadj.2.2.2 u huρ ⟨hLu', lt_of_le_of_lt huv' hvR'⟩
  have hv_not : v ∉ Sρ := fun hvρ ↦ hadj.2.2.2 v hvρ ⟨lt_of_lt_of_le hLu' huv', hvR'⟩
  have hLu_nb : leftNeighbor Sρ u = some sL := leftNeighbor_eq_some_iff.mpr
    ⟨hadj.1, hLu', fun w hwρ hwu ↦ by
      by_contra hgt
      exact hadj.2.2.2 w hwρ ⟨lt_of_not_ge hgt, lt_trans hwu (lt_of_le_of_lt huv' hvR')⟩⟩
  have hRu_nb : rightNeighbor Sρ u = some sR := rightNeighbor_eq_some_iff.mpr
    ⟨hadj.2.1, lt_of_le_of_lt huv' hvR', fun w hwρ huw ↦ by
      by_contra hgt; exact hadj.2.2.2 w hwρ ⟨lt_trans hLu' huw, lt_of_not_ge hgt⟩⟩
  have hLv_nb : leftNeighbor Sρ v = some sL := leftNeighbor_eq_some_iff.mpr
    ⟨hadj.1, lt_of_lt_of_le hLu' huv', fun w hwρ hwv ↦ by
      by_contra hgt; exact hadj.2.2.2 w hwρ ⟨lt_of_not_ge hgt, lt_trans hwv hvR'⟩⟩
  have hRv_nb : rightNeighbor Sρ v = some sR := rightNeighbor_eq_some_iff.mpr
    ⟨hadj.2.1, hvR', fun w hwρ hvw ↦ by
      by_contra hgt
      exact hadj.2.2.2 w hwρ ⟨lt_trans (lt_of_lt_of_le hLu' huv') hvw, lt_of_not_ge hgt⟩⟩
  rw [mdhAssignPMF_of_neighbors S Z hist ht hu_not hLu_nb hRu_nb,
    mdhAssignPMF_of_neighbors S Z hist ht hv_not hLv_nb hRv_nb]
  have hne : sL ≠ sR := ne_of_lt hadj.2.2.1
  have hu_mem := mdhIntervalRightProb_mem_Icc S Z hist ht Sρ Sι sL sR u
  have hv_mem := mdhIntervalRightProb_mem_Icc S Z hist ht Sρ Sι sL sR v
  rw [twoPointPMF_apply_right hne hu_mem.1 hu_mem.2,
    twoPointPMF_apply_right hne hv_mem.1 hv_mem.2]
  exact mdhIntervalRightProb_mono S hZ hist ht hcard hadj hLu' huv' hvR'

end MDHMonotone

/-! ### Posted-Price Mimicry on the Line (`main.tex:137-148`) -/

section PostedPriceMimicry

variable {n : ℕ}

/-- Server `s ∈ Sρ` is the **unique strict posted-price choice** for a selfish agent at location
`x : ℝ` under price vector `p : Fin n → ℝ` if `p s + |x - S.loc s| < p u + |x - S.loc u|` for
every other available server `u ∈ Sρ` (`main.tex:116-118`). -/
public def IsStrictPostedPriceChoice (S : ServerConfig n) (Sρ : Finset (Fin n))
    (p : Fin n → ℝ) (x : ℝ) (s : Fin n) : Prop :=
  s ∈ Sρ ∧ ∀ u ∈ Sρ, u ≠ s → p s + |x - S.loc s| < p u + |x - S.loc u|

/-- A single-step online algorithm `alg : Fin n → PMF (Fin n)` is **mimickable by a posted-price
algorithm** (`main.tex:137-140`) if there exists a finite-index probability distribution `π : PMF ι`
over price vectors `price : ι → Fin n → ℝ` such that:
1. For every `ω ∈ π.support` and every request location `r : Fin n`, there is a unique strict
   selfish-agent minimizer `choice ω r ∈ Sρ`, and
2. For every `r : Fin n`, `π.map (fun ω ↦ choice ω r) = alg r`. -/
public def IsPostedPriceMimickable (S : ServerConfig n) (Sρ : Finset (Fin n))
    (alg : Fin n → PMF (Fin n)) : Prop :=
  ∃ (m : ℕ) (π : PMF (Fin m)) (price : Fin m → Fin n → ℝ) (choice : Fin m → Fin n → Fin n),
    (∀ ω ∈ π.support, ∀ r : Fin n,
      IsStrictPostedPriceChoice S Sρ (price ω) (S.loc r) (choice ω r)) ∧
    (∀ r : Fin n, PMF.map (fun ω ↦ choice ω r) π = alg r)

/-- Telescoping sum of differences `w (k+1) - w k` over `k : Fin m`. -/
private theorem sum_fin_succ_sub_castSucc {m : ℕ} (w : Fin (m + 1) → ℝ) :
    ∑ k : Fin m, (w k.succ - w k.castSucc) = w (Fin.last m) - w 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hcs : ∀ i : Fin m, i.castSucc.succ = i.succ.castSucc := fun i ↦ Fin.ext rfl
    simp_rw [hcs]
    rw [ih (fun j ↦ w j.castSucc)]
    simp only [Fin.succ_last, Fin.castSucc_zero]
    ring

/-- Telescoping partial sum over `{k : Fin m | k.1 < j.1}` for `j : Fin (m + 1)`. -/
private theorem sum_filter_lt_succ_sub {m : ℕ} (w : Fin (m + 1) → ℝ) (j : Fin (m + 1)) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ k.1 < j.1), (w k.succ - w k.castSucc) =
      w j - w 0 := by
  rcases j with ⟨j, hj⟩
  induction j with
  | zero =>
    have h0 : Finset.univ.filter (fun k : Fin m ↦ k.1 < 0) = ∅ := by
      ext k; simp
    rw [h0, Finset.sum_empty]
    simp [Fin.zero_eta]
  | succ j ih =>
    have hj' : j < m + 1 := Nat.lt_of_succ_lt hj
    let k0 : Fin m := ⟨j, Nat.lt_of_succ_lt_succ hj⟩
    have hfilt : Finset.univ.filter (fun k : Fin m ↦ k.1 < j + 1) =
        insert k0 (Finset.univ.filter (fun k : Fin m ↦ k.1 < j)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, k0]
      omega
    have hk0_not : k0 ∉ Finset.univ.filter (fun k : Fin m ↦ k.1 < j) := by
      simp [k0]
    rw [hfilt, Finset.sum_insert hk0_not, ih hj']
    have h1 : k0.succ = ⟨j + 1, hj⟩ := Fin.ext rfl
    have h2 : k0.castSucc = ⟨j, hj'⟩ := Fin.ext rfl
    rw [h1, h2]
    ring

/-- Every monotone neighbor algorithm on the line is mimickable by a finite-support posted-price
distribution (`main.tex:146-148`). -/
public theorem monotone_neighbor_is_posted_price_mimickable (S : ServerConfig n)
    {Sρ : Finset (Fin n)} (hSρ : Sρ.Nonempty) {alg : Fin n → PMF (Fin n)}
    (hnb : IsNeighborDist S Sρ S.loc alg) (hmono : IsMonotoneDist S Sρ S.loc alg) :
    IsPostedPriceMimickable S Sρ alg := by
  classical
  -- Step 1: Enumerate available servers `a 0 < a 1 < ... < a (k - 1)`
  let k := Sρ.card
  have hk_pos : 0 < k := Finset.card_pos.mpr hSρ
  let a : Fin k ↪o Fin n := Sρ.orderEmbOfFin rfl
  have ha_mem : ∀ j : Fin k, a j ∈ Sρ := fun j ↦ Finset.orderEmbOfFin_mem Sρ rfl j
  have ha_adj : ∀ (i : ℕ) (hi : i + 1 < k),
      AdjacentAvail Sρ (a ⟨i, Nat.lt_of_succ_lt hi⟩) (a ⟨i + 1, hi⟩) := by
    intro i hi
    refine ⟨ha_mem _, ha_mem _, a.strictMono (by simp [Fin.lt_def]), fun w hw ⟨h1, h2⟩ ↦ ?_⟩
    have hw_rng : w ∈ Set.range a := by rwa [Finset.range_orderEmbOfFin]
    rcases hw_rng with ⟨j, rfl⟩
    have hj1 : i < j.1 := a.strictMono.lt_iff_lt.mp h1
    have hj2 : j.1 < i + 1 := a.strictMono.lt_iff_lt.mp h2
    omega
  -- Step 2: Finite quantile grid `W ⊆ [0, 1]` containing `0`, `1`, and all `(alg r s).toReal`
  let W : Finset ℝ :=
    insert (0 : ℝ) (insert (1 : ℝ)
      ((Finset.univ : Finset (Fin n × Fin n)).image (fun p ↦ (alg p.1 p.2).toReal)))
  have h0W : (0 : ℝ) ∈ W := Finset.mem_insert_self _ _
  have h1W : (1 : ℝ) ∈ W := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hvalW : ∀ r s : Fin n, (alg r s).toReal ∈ W := fun r s ↦
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨(r, s), Finset.mem_univ _, rfl⟩))
  have hW_rng : ∀ x ∈ W, 0 ≤ x ∧ x ≤ 1 := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx1
    · exact ⟨le_rfl, zero_le_one⟩
    · rcases Finset.mem_insert.mp hx1 with rfl | hx2
      · exact ⟨zero_le_one, le_rfl⟩
      · rcases Finset.mem_image.mp hx2 with ⟨p, _, rfl⟩
        exact ⟨ENNReal.toReal_nonneg, pmf_toReal_le_one (alg p.1) p.2⟩
  have hW_card_ge : 2 ≤ W.card := by
    have hsub : ({(0 : ℝ), 1} : Finset ℝ) ⊆ W := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · exact h0W
      · rw [Finset.mem_singleton.mp hx1]; exact h1W
    have hpair : ({(0 : ℝ), 1} : Finset ℝ).card = 2 := Finset.card_pair (by norm_num)
    exact hpair ▸ Finset.card_le_card hsub
  let m := W.card - 1
  have hm_card : W.card = m + 1 := by omega
  let w : Fin (m + 1) ↪o ℝ := W.orderEmbOfFin hm_card
  have hw0 : w 0 = 0 := by
    apply le_antisymm
    · have h0rng : (0 : ℝ) ∈ Set.range w := by rwa [Finset.range_orderEmbOfFin]
      rcases h0rng with ⟨j, hj⟩
      exact hj ▸ w.monotone (Fin.zero_le j)
    · exact (hW_rng _ (Finset.orderEmbOfFin_mem W hm_card 0)).1
  have hwLast : w (Fin.last m) = 1 := by
    apply le_antisymm
    · exact (hW_rng _ (Finset.orderEmbOfFin_mem W hm_card (Fin.last m))).2
    · have h1rng : (1 : ℝ) ∈ Set.range w := by rwa [Finset.range_orderEmbOfFin]
      rcases h1rng with ⟨j, hj⟩
      exact hj ▸ w.monotone (Fin.le_last j)
  -- Step 3: Build PMF `π : PMF (Fin m)` with weights `w (ℓ+1) - w ℓ`
  have hdiff_pos : ∀ ℓ : Fin m, 0 < w ℓ.succ - w ℓ.castSucc := fun ℓ ↦
    sub_pos.mpr (w.strictMono (by simp [Fin.lt_def]))
  let π : PMF (Fin m) :=
    ⟨fun ℓ ↦ ENNReal.ofReal (w ℓ.succ - w ℓ.castSucc), by
      have hsum : ∑ ℓ : Fin m, ENNReal.ofReal (w ℓ.succ - w ℓ.castSucc) = 1 := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun ℓ _ ↦ le_of_lt (hdiff_pos ℓ)),
          sum_fin_succ_sub_castSucc, hwLast, hw0, sub_zero, ENNReal.ofReal_one]
      exact hsum ▸ hasSum_fintype (fun ℓ : Fin m ↦ ENNReal.ofReal (w ℓ.succ - w ℓ.castSucc))⟩
  have hπ_supp : ∀ ℓ : Fin m, ℓ ∈ π.support := fun ℓ ↦ by
    rw [PMF.mem_support_iff]
    change ENNReal.ofReal (w ℓ.succ - w ℓ.castSucc) ≠ 0
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (hdiff_pos ℓ))
  -- Quantile midpoint `u ℓ = (w ℓ + w (ℓ+1)) / 2` never equals any grid value
  let u : Fin m → ℝ := fun ℓ ↦ (w ℓ.castSucc + w ℓ.succ) / 2
  have hu_gt : ∀ ℓ : Fin m, w ℓ.castSucc < u ℓ := fun ℓ ↦ by
    dsimp only [u]; linarith [hdiff_pos ℓ]
  have hu_lt : ∀ ℓ : Fin m, u ℓ < w ℓ.succ := fun ℓ ↦ by
    dsimp only [u]; linarith [hdiff_pos ℓ]
  have hu_pos : ∀ ℓ : Fin m, 0 < u ℓ := fun ℓ ↦
    lt_of_le_of_lt (hw0 ▸ w.monotone (Fin.zero_le _)) (hu_gt ℓ)
  have hu_lt_one : ∀ ℓ : Fin m, u ℓ < 1 := fun ℓ ↦
    lt_of_lt_of_le (hu_lt ℓ) (hwLast ▸ w.monotone (Fin.le_last _))
  have hval_ne_u : ∀ (ℓ : Fin m) (r s : Fin n), (alg r s).toReal ≠ u ℓ := by
    intro ℓ r s heq
    have hrng : (alg r s).toReal ∈ Set.range w := by
      rw [Finset.range_orderEmbOfFin]; exact hvalW r s
    rcases hrng with ⟨j, hj⟩
    rw [← hj] at heq
    by_cases hle : j ≤ ℓ.castSucc
    · linarith [w.monotone hle, hu_gt ℓ]
    · have hge : ℓ.succ ≤ j := by
        have hlt : ℓ.1 < j.1 := Fin.lt_def.mp (not_le.mp hle)
        exact Fin.le_def.mpr (by simpa [Fin.val_succ] using Nat.succ_le_of_lt hlt)
      linarith [w.monotone hge, hu_lt ℓ]
  -- Step 4: Per-gap threshold `θ ℓ i ∈ (S.loc (a i), S.loc (a (i+1)))` separating `< u ℓ` & `> u ℓ`
  let Lset (ℓ : Fin m) (i : ℕ) (hi : i + 1 < k) : Finset (Fin n) :=
    Finset.univ.filter fun r ↦
      a ⟨i, Nat.lt_of_succ_lt hi⟩ ≤ r ∧ r < a ⟨i + 1, hi⟩ ∧
        (alg r (a ⟨i + 1, hi⟩)).toReal < u ℓ
  let Rset (ℓ : Fin m) (i : ℕ) (hi : i + 1 < k) : Finset (Fin n) :=
    Finset.univ.filter fun r ↦
      a ⟨i, Nat.lt_of_succ_lt hi⟩ < r ∧ r ≤ a ⟨i + 1, hi⟩ ∧
        u ℓ < (alg r (a ⟨i + 1, hi⟩)).toReal
  have hLset_ne : ∀ (ℓ : Fin m) (i : ℕ) (hi : i + 1 < k), (Lset ℓ i hi).Nonempty := by
    intro ℓ i hi
    refine ⟨a ⟨i, Nat.lt_of_succ_lt hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl,
      a.strictMono (by simp [Fin.lt_def]), ?_⟩⟩
    have h1 := isNeighborDist_toReal_eq_one_of_eq hnb (ha_mem ⟨i, Nat.lt_of_succ_lt hi⟩) rfl
    have hpair := pmf_toReal_pair_sum_eq_one (ne_of_lt (ha_adj i hi).2.2.1)
      (isNeighborDist_support_pair hnb (ha_adj i hi) le_rfl
        (S.strictMono (ha_adj i hi).2.2.1).le)
    linarith [hu_pos ℓ]
  have hRset_ne : ∀ (ℓ : Fin m) (i : ℕ) (hi : i + 1 < k), (Rset ℓ i hi).Nonempty := by
    intro ℓ i hi
    refine ⟨a ⟨i + 1, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      a.strictMono (by simp [Fin.lt_def]), le_rfl, ?_⟩⟩
    have h1 := isNeighborDist_toReal_eq_one_of_eq hnb (ha_mem ⟨i + 1, hi⟩) rfl
    linarith [hu_lt_one ℓ]
  let rL (ℓ : Fin m) (i : ℕ) (hi : i + 1 < k) : Fin n := (Lset ℓ i hi).max' (hLset_ne ℓ i hi)
  let rR (ℓ : Fin m) (i : ℕ) (hi : i + 1 < k) : Fin n := (Rset ℓ i hi).min' (hRset_ne ℓ i hi)
  have hrL_lt_rR : ∀ (ℓ : Fin m) (i : ℕ) (hi : i + 1 < k), rL ℓ i hi < rR ℓ i hi := by
    intro ℓ i hi
    have hLmem := (Finset.mem_filter.mp (Finset.max'_mem (Lset ℓ i hi) (hLset_ne ℓ i hi))).2
    have hRmem := (Finset.mem_filter.mp (Finset.min'_mem (Rset ℓ i hi) (hRset_ne ℓ i hi))).2
    by_contra hge
    have hle : rR ℓ i hi ≤ rL ℓ i hi := not_lt.mp hge
    have hm := hmono (a ⟨i + 1, hi⟩) (ha_mem ⟨i + 1, hi⟩) (rR ℓ i hi) (rL ℓ i hi)
      (Or.inl ⟨S.strictMono.monotone hle, S.strictMono.monotone (le_of_lt hLmem.2.1)⟩)
    linarith [hLmem.2.2, hRmem.2.2]
  let θ (ℓ : Fin m) (i : ℕ) (hi : i + 1 < k) : ℝ :=
    (S.loc (rL ℓ i hi) + S.loc (rR ℓ i hi)) / 2
  have hθ_bounds : ∀ (ℓ : Fin m) (i : ℕ) (hi : i + 1 < k),
      S.loc (a ⟨i, Nat.lt_of_succ_lt hi⟩) < θ ℓ i hi ∧
      θ ℓ i hi < S.loc (a ⟨i + 1, hi⟩) := by
    intro ℓ i hi
    have hLmem := (Finset.mem_filter.mp (Finset.max'_mem (Lset ℓ i hi) (hLset_ne ℓ i hi))).2
    have hRmem := (Finset.mem_filter.mp (Finset.min'_mem (Rset ℓ i hi) (hRset_ne ℓ i hi))).2
    have hlt := S.strictMono (hrL_lt_rR ℓ i hi)
    have h1 := S.strictMono.monotone hLmem.1
    have h2 := S.strictMono.monotone hRmem.2.1
    dsimp only [θ]
    exact ⟨by linarith, by linarith⟩
  have hθ_sep : ∀ (ℓ : Fin m) (i : ℕ) (hi : i + 1 < k) (r : Fin n),
      a ⟨i, Nat.lt_of_succ_lt hi⟩ ≤ r → r ≤ a ⟨i + 1, hi⟩ →
      ((alg r (a ⟨i + 1, hi⟩)).toReal < u ℓ → S.loc r < θ ℓ i hi) ∧
      (u ℓ < (alg r (a ⟨i + 1, hi⟩)).toReal → θ ℓ i hi < S.loc r) := by
    intro ℓ i hi r har hra
    have hlt := S.strictMono (hrL_lt_rR ℓ i hi)
    constructor
    · intro hlt_u
      have hr_lt : r < a ⟨i + 1, hi⟩ := by
        refine lt_of_le_of_ne hra fun heq ↦ ?_
        rw [heq, isNeighborDist_toReal_eq_one_of_eq hnb (ha_mem ⟨i + 1, hi⟩) rfl] at hlt_u
        linarith [hu_lt_one ℓ]
      have hle : r ≤ rL ℓ i hi := Finset.le_max' (Lset ℓ i hi) r
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, har, hr_lt, hlt_u⟩)
      dsimp only [θ]
      linarith [S.strictMono.monotone hle]
    · intro hgt_u
      have hr_gt : a ⟨i, Nat.lt_of_succ_lt hi⟩ < r := by
        refine lt_of_le_of_ne har fun heq ↦ ?_
        have h1 := isNeighborDist_toReal_eq_one_of_eq hnb (ha_mem ⟨i, Nat.lt_of_succ_lt hi⟩) rfl
        have hpair := pmf_toReal_pair_sum_eq_one (ne_of_lt (ha_adj i hi).2.2.1)
          (isNeighborDist_support_pair hnb (ha_adj i hi) le_rfl
            (S.strictMono (ha_adj i hi).2.2.1).le)
        rw [← heq] at hgt_u
        linarith [hu_pos ℓ]
      have hge : rR ℓ i hi ≤ r := Finset.min'_le (Rset ℓ i hi) r
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr_gt, hra, hgt_u⟩)
      dsimp only [θ]
      linarith [S.strictMono.monotone hge]
  -- Step 5: Construct posted prices `pVal ℓ j = ∑_{i < j} (2 θ_i - a_{i+1} - a_i)`
  let stepDiff (ℓ : Fin m) (i : ℕ) : ℝ :=
    if hi : i + 1 < k then
      2 * θ ℓ i hi - S.loc (a ⟨i + 1, hi⟩) - S.loc (a ⟨i, Nat.lt_of_succ_lt hi⟩)
    else 0
  let pVal (ℓ : Fin m) (j : Fin k) : ℝ := ∑ i ∈ Finset.range j.1, stepDiff ℓ i
  let price (ℓ : Fin m) (s : Fin n) : ℝ :=
    if hs : s ∈ Sρ then pVal ℓ ((Sρ.orderIsoOfFin rfl).symm ⟨s, hs⟩) else 0
  have hprice_a : ∀ (ℓ : Fin m) (j : Fin k), price ℓ (a j) = pVal ℓ j := by
    intro ℓ j
    dsimp only [price]
    simp only [ha_mem j, ↓reduceDIte]
    congr 1
    apply (Sρ.orderIsoOfFin rfl).injective
    simp only [OrderIso.apply_symm_apply]
    rfl
  have hpVal_step : ∀ (ℓ : Fin m) (i : ℕ) (hi : i + 1 < k),
      pVal ℓ ⟨i + 1, hi⟩ - pVal ℓ ⟨i, Nat.lt_of_succ_lt hi⟩ =
        2 * θ ℓ i hi - S.loc (a ⟨i + 1, hi⟩) - S.loc (a ⟨i, Nat.lt_of_succ_lt hi⟩) := by
    intro ℓ i hi
    dsimp only [pVal]
    rw [Finset.sum_range_succ, add_sub_cancel_left]
    simp [stepDiff, hi]
  -- Adjacent-server cost comparison lemma for any location `x : ℝ`
  have hstep_left_wins : ∀ (ℓ : Fin m) (i : ℕ) (hi : i + 1 < k) (x : ℝ),
      x < θ ℓ i hi →
      price ℓ (a ⟨i, Nat.lt_of_succ_lt hi⟩) + |x - S.loc (a ⟨i, Nat.lt_of_succ_lt hi⟩)| <
        price ℓ (a ⟨i + 1, hi⟩) + |x - S.loc (a ⟨i + 1, hi⟩)| := by
    intro ℓ i hi x hx
    rw [hprice_a, hprice_a]
    have hdiff := hpVal_step ℓ i hi
    have hθb := hθ_bounds ℓ i hi
    have hxR : x < S.loc (a ⟨i + 1, hi⟩) := lt_trans hx hθb.2
    rw [abs_of_neg (sub_neg.mpr hxR)]
    rcases le_or_gt (S.loc (a ⟨i, Nat.lt_of_succ_lt hi⟩)) x with hle | hlt
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]; linarith
    · rw [abs_of_neg (sub_neg.mpr hlt)]; linarith
  have hstep_right_wins : ∀ (ℓ : Fin m) (i : ℕ) (hi : i + 1 < k) (x : ℝ),
      θ ℓ i hi < x →
      price ℓ (a ⟨i + 1, hi⟩) + |x - S.loc (a ⟨i + 1, hi⟩)| <
        price ℓ (a ⟨i, Nat.lt_of_succ_lt hi⟩) + |x - S.loc (a ⟨i, Nat.lt_of_succ_lt hi⟩)| := by
    intro ℓ i hi x hx
    rw [hprice_a, hprice_a]
    have hdiff := hpVal_step ℓ i hi
    have hθb := hθ_bounds ℓ i hi
    have hLx : S.loc (a ⟨i, Nat.lt_of_succ_lt hi⟩) < x := lt_trans hθb.1 hx
    rw [abs_of_pos (sub_pos.mpr hLx)]
    rcases le_or_gt (S.loc (a ⟨i + 1, hi⟩)) x with hle | hlt
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]; linarith
    · rw [abs_of_neg (sub_neg.mpr hlt)]; linarith
  -- Global strict optimality of `a j0` once it beats immediate neighbors (by monotonicity of steps)
  have hstrict_of_local : ∀ (ℓ : Fin m) (j0 : Fin k) (x : ℝ),
      (∀ hi : j0.1 + 1 < k, x < θ ℓ j0.1 hi) →
      (∀ (i : ℕ) (hi : i + 1 < k), i + 1 = j0.1 → θ ℓ i hi < x) →
      IsStrictPostedPriceChoice S Sρ (price ℓ) x (a j0) := by
    intro ℓ j0 x hRwin hLwin
    refine ⟨ha_mem j0, fun s hs hne ↦ ?_⟩
    have hs_rng : s ∈ Set.range a := by rwa [Finset.range_orderEmbOfFin]
    rcases hs_rng with ⟨j, rfl⟩
    have hj_ne : j ≠ j0 := fun h ↦ hne (congrArg a h)
    rcases lt_or_gt_of_ne hj_ne with hjlt | hjgt
    · -- `j < j0`: walk up from `j` to `j0`
      suffices hwalk : ∀ d : ℕ, (hd : j.1 + d ≤ j0.1) → 0 < d →
          price ℓ (a ⟨j.1 + d, lt_of_le_of_lt hd j0.2⟩) +
              |x - S.loc (a ⟨j.1 + d, lt_of_le_of_lt hd j0.2⟩)| <
            price ℓ (a j) + |x - S.loc (a j)| by
        have hpos : 0 < j0.1 - j.1 := Nat.sub_pos_of_lt hjlt
        have heq : j.1 + (j0.1 - j.1) = j0.1 := Nat.add_sub_of_le (le_of_lt hjlt)
        have hres := hwalk (j0.1 - j.1) (le_of_eq heq) hpos
        have hfin : (⟨j.1 + (j0.1 - j.1), lt_of_le_of_lt (le_of_eq heq) j0.2⟩ : Fin k) = j0 :=
          Fin.ext heq
        rwa [hfin] at hres
      intro d
      induction d with
      | zero => intro _ h0; exact (lt_irrefl 0 h0).elim
      | succ d ih =>
        intro hd _
        have hi : (j.1 + d) + 1 < k := lt_of_le_of_lt hd j0.2
        have hθ_lt_x : θ ℓ (j.1 + d) hi < x := by
          rcases eq_or_lt_of_le hd with heq | hlt
          · exact hLwin (j.1 + d) hi heq
          · have hprev : j0.1 - 1 + 1 = j0.1 := by omega
            have hprev_lt : j0.1 - 1 + 1 < k := hprev.symm ▸ j0.2
            have h1 := (hθ_bounds ℓ (j.1 + d) hi).2
            have h2 := S.strictMono.monotone (a.monotone (show (⟨(j.1 + d) + 1, hi⟩ : Fin k) ≤
              ⟨j0.1 - 1, by omega⟩ by rw [Fin.le_def]; dsimp only; omega))
            have h3 := (hθ_bounds ℓ (j0.1 - 1) hprev_lt).1
            have h4 := hLwin (j0.1 - 1) hprev_lt hprev
            linarith
        have hstep := hstep_right_wins ℓ (j.1 + d) hi x hθ_lt_x
        rcases Nat.eq_zero_or_pos d with rfl | hdpos
        · simpa using hstep
        · exact lt_trans hstep (ih (by omega) hdpos)
    · -- `j0 < j`: walk down from `j` to `j0`
      suffices hwalk : ∀ d : ℕ, (hd : j0.1 + d < k) → 0 < d →
          price ℓ (a j0) + |x - S.loc (a j0)| <
            price ℓ (a ⟨j0.1 + d, hd⟩) + |x - S.loc (a ⟨j0.1 + d, hd⟩)| by
        have hpos : 0 < j.1 - j0.1 := Nat.sub_pos_of_lt hjgt
        have heq : j0.1 + (j.1 - j0.1) = j.1 := Nat.add_sub_of_le (le_of_lt hjgt)
        have hlt_k : j0.1 + (j.1 - j0.1) < k := by rw [heq]; exact j.2
        have hres := hwalk (j.1 - j0.1) hlt_k hpos
        have hfin : (⟨j0.1 + (j.1 - j0.1), hlt_k⟩ : Fin k) = j := Fin.ext heq
        rwa [hfin] at hres
      intro d
      induction d with
      | zero => intro _ h0; exact (lt_irrefl 0 h0).elim
      | succ d ih =>
        intro hd _
        have hi : (j0.1 + d) + 1 < k := hd
        have hx_lt_θ : x < θ ℓ (j0.1 + d) hi := by
          rcases Nat.eq_zero_or_pos d with rfl | hdpos
          · exact hRwin hi
          · have h0lt : j0.1 + 1 < k := by omega
            have h1 := hRwin h0lt
            have h2 := (hθ_bounds ℓ j0.1 h0lt).2
            have h3 := S.strictMono.monotone (a.monotone (show (⟨j0.1 + 1, h0lt⟩ : Fin k) ≤
              ⟨j0.1 + d, by omega⟩ by rw [Fin.le_def]; dsimp only; omega))
            have h4 := (hθ_bounds ℓ (j0.1 + d) hi).1
            linarith
        have hstep := hstep_left_wins ℓ (j0.1 + d) hi x hx_lt_θ
        rcases Nat.eq_zero_or_pos d with rfl | hdpos
        · simpa using hstep
        · exact lt_trans (ih (by omega) hdpos) hstep
  -- Step 6: Define `choice ℓ r` matching the strict minimizer
  let choice (ℓ : Fin m) (r : Fin n) : Fin n :=
    if r ∈ Sρ then r
    else match leftNeighbor Sρ r, rightNeighbor Sρ r with
      | none, some sR => sR
      | some sL, none => sL
      | some sL, some sR =>
        if (alg r sR).toReal < u ℓ then sL else sR
      | none, none => r
  refine ⟨m, π, price, choice, ?_, ?_⟩
  · -- Verify strict posted-price optimality for every `ℓ` and every `r`
    intro ℓ _ r
    dsimp only [choice]
    split_ifs with hrρ
    · have hr_rng : r ∈ Set.range a := by rwa [Finset.range_orderEmbOfFin]
      rcases hr_rng with ⟨j0, rfl⟩
      exact hstrict_of_local ℓ j0 (S.loc (a j0))
        (fun hi ↦ (hθ_bounds ℓ j0.1 hi).1)
        (fun i hi heq ↦ by
          have hfin : (⟨i + 1, hi⟩ : Fin k) = j0 := Fin.ext heq
          rw [← hfin]; exact (hθ_bounds ℓ i hi).2)
    · cases hL : leftNeighbor Sρ r with
      | none =>
        cases hR : rightNeighbor Sρ r with
        | none =>
          exfalso; rcases hSρ with ⟨s0, hs0⟩
          exact hrρ ((le_antisymm (rightNeighbor_eq_none_iff.mp hR s0 hs0)
            (leftNeighbor_eq_none_iff.mp hL s0 hs0)) ▸ hs0)
        | some sR =>
          have hk_succ : Sρ.card = (k - 1) + 1 := by omega
          have h1 := rightNeighbor_eq_first_of_left_none hk_succ hrρ hL
          have h2 : Sρ.orderEmbOfFin hk_succ 0 = a ⟨0, hk_pos⟩ := by
            have hcast : ∀ (m1 m2 : ℕ) (h1 : Sρ.card = m1) (h2 : Sρ.card = m2)
                (i1 : Fin m1) (i2 : Fin m2), i1.1 = i2.1 →
                Sρ.orderEmbOfFin h1 i1 = Sρ.orderEmbOfFin h2 i2 := by
              intro m1 m2 h1 h2 i1 i2 hval; subst h1; subst h2
              exact congrArg (Sρ.orderEmbOfFin rfl) (Fin.ext hval)
            exact hcast _ _ hk_succ rfl 0 ⟨0, hk_pos⟩ rfl
          have hsR_eq : sR = a ⟨0, hk_pos⟩ :=
            Option.some.inj (hR.symm.trans (h1.trans (congrArg some h2)))
          rw [hsR_eq]
          have hr_lt : r < a ⟨0, hk_pos⟩ := hsR_eq ▸ (rightNeighbor_eq_some_iff.mp hR).2.1
          exact hstrict_of_local ℓ ⟨0, hk_pos⟩ (S.loc r)
            (fun hi ↦ lt_trans (S.strictMono hr_lt) (hθ_bounds ℓ 0 hi).1)
            (fun i _ heq ↦ by dsimp only at heq; omega)
      | some sL =>
        cases hR : rightNeighbor Sρ r with
        | none =>
          have hlast_idx : k - 1 < k := Nat.sub_lt hk_pos Nat.one_pos
          have hk_succ : Sρ.card = (k - 1) + 1 := by omega
          have hsL_eq : sL = a ⟨k - 1, hlast_idx⟩ := by
            have h1 := leftNeighbor_eq_last_of_right_none hk_succ hrρ hR
            have h2 : Sρ.orderEmbOfFin hk_succ (Fin.last (k - 1)) = a ⟨k - 1, hlast_idx⟩ := by
              have hcast : ∀ (m1 m2 : ℕ) (h1 : Sρ.card = m1) (h2 : Sρ.card = m2)
                  (i1 : Fin m1) (i2 : Fin m2), i1.1 = i2.1 →
                  Sρ.orderEmbOfFin h1 i1 = Sρ.orderEmbOfFin h2 i2 := by
                intro m1 m2 h1 h2 i1 i2 hval
                subst h1; subst h2
                exact congrArg (Sρ.orderEmbOfFin rfl) (Fin.ext hval)
              exact hcast _ _ hk_succ rfl (Fin.last (k - 1)) ⟨k - 1, hlast_idx⟩ rfl
            exact Option.some.inj (hL.symm.trans (h1.trans (congrArg some h2)))
          rw [hsL_eq]
          have hlt_r : a ⟨k - 1, hlast_idx⟩ < r := hsL_eq ▸ (leftNeighbor_eq_some_iff.mp hL).2.1
          exact hstrict_of_local ℓ ⟨k - 1, hlast_idx⟩ (S.loc r)
            (fun hi ↦ by dsimp only at hi; omega)
            (fun i hi heq ↦ by
              have hfin : (⟨i + 1, hi⟩ : Fin k) = ⟨k - 1, hlast_idx⟩ := Fin.ext heq
              exact lt_trans (hfin ▸ (hθ_bounds ℓ i hi).2) (S.strictMono hlt_r))
        | some sR =>
          have hk_succ : Sρ.card = (k - 1) + 1 := by omega
          rcases neighbors_adjacent_orderEmb hk_succ hrρ hL hR with ⟨i, hi_lt, hsL_eq, hsR_eq⟩
          have hi : i + 1 < k := by omega
          have hcast : ∀ (m1 m2 : ℕ) (h1 : Sρ.card = m1) (h2 : Sρ.card = m2)
              (i1 : Fin m1) (i2 : Fin m2), i1.1 = i2.1 →
              Sρ.orderEmbOfFin h1 i1 = Sρ.orderEmbOfFin h2 i2 := by
            intro m1 m2 h1 h2 i1 i2 hval; subst h1; subst h2
            exact congrArg (Sρ.orderEmbOfFin rfl) (Fin.ext hval)
          have haL : sL = a ⟨i, Nat.lt_of_succ_lt hi⟩ :=
            hsL_eq.symm.trans (hcast _ _ hk_succ rfl ⟨i, Nat.lt_of_succ_lt hi_lt⟩ _ rfl)
          have haR : sR = a ⟨i + 1, hi⟩ :=
            hsR_eq.symm.trans (hcast _ _ hk_succ rfl ⟨i + 1, hi_lt⟩ _ rfl)
          have hLr : a ⟨i, Nat.lt_of_succ_lt hi⟩ < r := haL ▸ (leftNeighbor_eq_some_iff.mp hL).2.1
          have hrR : r < a ⟨i + 1, hi⟩ := haR ▸ (rightNeighbor_eq_some_iff.mp hR).2.1
          rw [haL, haR]
          dsimp only
          split_ifs with hlt_u
          · have hsep := (hθ_sep ℓ i hi r (le_of_lt hLr) (le_of_lt hrR)).1 hlt_u
            exact hstrict_of_local ℓ ⟨i, Nat.lt_of_succ_lt hi⟩ (S.loc r)
              (fun _ ↦ hsep)
              (fun i' hi' heq ↦ by
                have hfin : (⟨i' + 1, hi'⟩ : Fin k) = ⟨i, Nat.lt_of_succ_lt hi⟩ := Fin.ext heq
                exact lt_trans (hfin ▸ (hθ_bounds ℓ i' hi').2) (S.strictMono hLr))
          · have hgt_u : u ℓ < (alg r (a ⟨i + 1, hi⟩)).toReal :=
              lt_of_le_of_ne (not_lt.mp hlt_u) (Ne.symm (hval_ne_u ℓ r (a ⟨i + 1, hi⟩)))
            have hsep := (hθ_sep ℓ i hi r (le_of_lt hLr) (le_of_lt hrR)).2 hgt_u
            exact hstrict_of_local ℓ ⟨i + 1, hi⟩ (S.loc r)
              (fun hi' ↦ lt_trans (S.strictMono hrR) (hθ_bounds ℓ (i + 1) hi').1)
              (fun i' hi' heq ↦ by
                have hi'_eq : i' = i := by dsimp only at heq; omega
                subst hi'_eq; exact hsep)
  · -- Verify exact distributional mimicry: `PMF.map (fun ℓ ↦ choice ℓ r) π = alg r`
    intro r
    have hmap_const : ∀ s0 : Fin n, (∀ ℓ, choice ℓ r = s0) → (alg r s0).toReal = 1 →
        PMF.map (fun ℓ ↦ choice ℓ r) π = alg r := by
      intro s0 hconst h1
      have hpure : alg r = PMF.pure s0 := by
        ext s
        rw [PMF.pure_apply]
        have hs0_eq : alg r s0 = 1 := by
          rw [← ENNReal.ofReal_one, ← h1, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
        split_ifs with hs
        · exact hs ▸ hs0_eq
        · by_contra hne
          have hts := PMF.tsum_coe (alg r)
          rw [tsum_fintype] at hts
          have hle : alg r s0 + alg r s ≤ ∑ x : Fin n, alg r x := by
            have hsub : ({s0, s} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
            have hsum := Finset.sum_le_sum_of_subset (f := fun x : Fin n ↦ alg r x) hsub
            rwa [Finset.sum_pair (Ne.symm hs)] at hsum
          rw [hts, hs0_eq] at hle
          have hpos : (0 : ℝ≥0∞) < alg r s := pos_iff_ne_zero.mpr hne
          have hlt : (1 : ℝ≥0∞) < 1 + alg r s :=
            ENNReal.lt_add_right ENNReal.one_ne_top (ne_of_gt hpos)
          exact not_le.mpr hlt hle
      rw [hpure]
      ext s
      rw [PMF.map_apply, PMF.pure_apply]
      simp only [hconst]
      split_ifs with hs
      · exact PMF.tsum_coe π
      · simp
    by_cases hrρ : r ∈ Sρ
    · exact hmap_const r (fun ℓ ↦ by simp [choice, hrρ])
        (isNeighborDist_toReal_eq_one_of_eq hnb hrρ rfl)
    · cases hL : leftNeighbor Sρ r with
      | none =>
        cases hR : rightNeighbor Sρ r with
        | none =>
          exfalso; rcases hSρ with ⟨s0, hs0⟩
          exact hrρ ((le_antisymm (rightNeighbor_eq_none_iff.mp hR s0 hs0)
            (leftNeighbor_eq_none_iff.mp hL s0 hs0)) ▸ hs0)
        | some sR =>
          rcases rightNeighbor_eq_some_iff.mp hR with ⟨hsRρ, hrR, hRmin⟩
          have hmin : ∀ s ∈ Sρ, sR ≤ s := fun s hs ↦
            hRmin s hs (lt_of_le_of_ne (leftNeighbor_eq_none_iff.mp hL s hs)
              (fun heq ↦ hrρ (heq ▸ hs)))
          exact hmap_const sR (fun ℓ ↦ by simp [choice, hrρ, hL, hR])
            (isNeighborDist_toReal_eq_one_of_leftmost hnb hsRρ (S.strictMono hrR).le hmin)
      | some sL =>
        cases hR : rightNeighbor Sρ r with
        | none =>
          rcases leftNeighbor_eq_some_iff.mp hL with ⟨hsLρ, hLr, hLmax⟩
          have hmax : ∀ s ∈ Sρ, s ≤ sL := fun s hs ↦
            hLmax s hs (lt_of_le_of_ne (rightNeighbor_eq_none_iff.mp hR s hs)
              (fun heq ↦ hrρ (heq.symm ▸ hs)))
          exact hmap_const sL (fun ℓ ↦ by simp [choice, hrρ, hL, hR])
            (isNeighborDist_toReal_eq_one_of_rightmost hnb hsLρ (S.strictMono hLr).le hmax)
        | some sR =>
          rcases leftNeighbor_eq_some_iff.mp hL with ⟨hsLρ, hLr, hLmax⟩
          rcases rightNeighbor_eq_some_iff.mp hR with ⟨hsRρ, hrR, hRmin⟩
          have hadj : AdjacentAvail Sρ sL sR := by
            refine ⟨hsLρ, hsRρ, lt_trans hLr hrR, fun x hx ⟨hLx, hxR⟩ ↦ ?_⟩
            rcases lt_trichotomy x r with hxr | rfl | hrx
            · exact not_lt.mpr (hLmax x hx hxr) hLx
            · exact hrρ hx
            · exact not_lt.mpr (hRmin x hx hrx) hxR
          have hne : sL ≠ sR := ne_of_lt hadj.2.2.1
          have hpair := pmf_toReal_pair_sum_eq_one hne
            (isNeighborDist_support_pair hnb hadj (S.strictMono hLr).le (S.strictMono hrR).le)
          have hq_rng : (alg r sR).toReal ∈ Set.range w := by
            rw [Finset.range_orderEmbOfFin]; exact hvalW r sR
          rcases hq_rng with ⟨j, hj⟩
          have hR_prob : (PMF.map (fun ℓ ↦ choice ℓ r) π) sR = alg r sR := by
            rw [PMF.map_apply, tsum_fintype]
            have hterm : ∀ ℓ : Fin m, (if sR = choice ℓ r then π ℓ else 0) =
                if ℓ.1 < j.1 then π ℓ else 0 := by
              intro ℓ
              dsimp only [choice]
              simp only [hrρ, ↓reduceIte, hL, hR]
              have hlt_iff : ¬ ((alg r sR).toReal < u ℓ) ↔ ℓ.1 < j.1 := by
                rw [← hj, not_lt]
                constructor
                · intro hle
                  by_contra hge
                  have hj_le : j ≤ ℓ.castSucc := Fin.le_def.mpr (not_lt.mp hge)
                  linarith [w.monotone hj_le, hu_gt ℓ]
                · intro hlt
                  have hsucc_le : ℓ.succ ≤ j := Fin.le_def.mpr hlt
                  exact le_of_lt (lt_of_lt_of_le (hu_lt ℓ) (w.monotone hsucc_le))
              by_cases h : (alg r sR).toReal < u ℓ
              · have hnot : ¬ ℓ.1 < j.1 := fun hlt ↦ hlt_iff.mpr hlt h
                simp [h, hne.symm, hnot]
              · have hlt : ℓ.1 < j.1 := hlt_iff.mp h
                simp [h, hlt]
            trans (∑ ℓ : Fin m, if ℓ.1 < j.1 then π ℓ else 0)
            · refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
              convert hterm ℓ
            rw [← Finset.sum_filter]
            change ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin m ↦ ℓ.1 < j.1),
                ENNReal.ofReal (w ℓ.succ - w ℓ.castSucc) = alg r sR
            rw [← ENNReal.ofReal_sum_of_nonneg (fun ℓ _ ↦ le_of_lt (hdiff_pos ℓ)),
              sum_filter_lt_succ_sub w j, hw0, sub_zero, hj,
              ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
          ext s
          by_cases hsR : s = sR
          · exact hsR ▸ hR_prob
          · by_cases hsL : s = sL
            · rw [hsL]
              have hsupp_map : ∀ x ∈ (PMF.map (fun ℓ ↦ choice ℓ r) π).support,
                  x = sL ∨ x = sR := by
                intro x hx
                rw [PMF.mem_support_map_iff] at hx
                rcases hx with ⟨ℓ, _, rfl⟩
                dsimp only [choice]
                simp only [hrρ, ↓reduceIte, hL, hR]
                split_ifs <;> simp
              have hmap_pair := pmf_toReal_pair_sum_eq_one hne hsupp_map
              have htoReal : ((PMF.map (fun ℓ ↦ choice ℓ r) π) sL).toReal = (alg r sL).toReal := by
                rw [hR_prob] at hmap_pair
                linarith
              rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top (PMF.map _ _) sL), htoReal,
                ENNReal.ofReal_toReal (PMF.apply_ne_top (alg r) sL)]
            · have h1 : (PMF.map (fun ℓ ↦ choice ℓ r) π) s = 0 := by
                rw [PMF.map_apply, tsum_fintype]
                refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
                have hne_c : s ≠ choice ℓ r := by
                  dsimp only [choice]
                  simp only [hrρ, ↓reduceIte, hL, hR]
                  split_ifs <;> assumption
                simp [hne_c]
              have h2 : alg r s = 0 := by
                by_contra h0
                rcases isNeighborDist_support_pair hnb hadj (S.strictMono hLr).le
                    (S.strictMono hrR).le s ((PMF.mem_support_iff _ _).mpr h0) with rfl | rfl
                · exact hsL rfl
                · exact hsR rfl
              rw [h1, h2]

/-- Modified Doubled Harmonic is mimickable by a finite-support posted-price distribution at every
step (`main.tex:146-148,463`). -/
public theorem mdh_is_posted_price_mimickable (S : ServerConfig n) {Z : ℝ} (hZ : 0 < Z) {t : ℕ}
    (hist : Fin t → Fin n) (ht : t < n) {Sρ Sι : Finset (Fin n)}
    (hSρ : Sρ.Nonempty) (hcard : Sρ.card = Sι.card) :
    IsPostedPriceMimickable S Sρ (mdhAssignPMF S Z hist ht Sρ Sι) :=
  monotone_neighbor_is_posted_price_mimickable S hSρ
    (mdhAssignPMF_isNeighborDist S Z hist ht hSρ)
    (mdh_is_monotone S hZ hist ht hSρ hcard)

end PostedPriceMimicry

end Papers.arxiv_2310_12394

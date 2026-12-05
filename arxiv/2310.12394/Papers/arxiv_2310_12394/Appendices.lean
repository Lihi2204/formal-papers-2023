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
public import Papers.arxiv_2310_12394.CostAnalysis
public import Papers.arxiv_2310_12394.Defs
public import Papers.arxiv_2310_12394.Harmonic
public import Papers.arxiv_2310_12394.HarmonicPotential
public import Papers.arxiv_2310_12394.LineMatching
public import Papers.arxiv_2310_12394.Monotonicity
public import Papers.arxiv_2310_12394.Phases

import CslibFrontier.Probability.PMF.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Appendix A (Remedying Simplifying Assumptions), Appendix B (DH Non-Monotonicity), and Witnesses

Formalizes Appendices A and B of Stephen Arndt, Josh Ascher, and Kirk Pruhs,
*"An $O(\log n)$-Competitive Posted-Price Algorithm for Online Matching on the Line"*
(`arXiv:2310.12394`), together with the end-to-end assumption-free $O(\log n)$-competitive
monotone neighbor algorithm on the full real line and concrete non-degenerate joint non-vacuity
witnesses.

## Main definitions

* `scaleConfig`, `minGap`: metric scaling removing `UnitSeparated` for distinct servers
  (`main.tex:812`).
* `GeneralServerConfig`, `GeneralServerConfig.DistinctUnitSeparated`, `perturbConfig`: general
  non-decreasing server configurations $s_1 \le \dots \le s_n$ and the Appendix A.1
  $\varepsilon = 1/(5n)$ perturbation (`main.tex:811-836`).
* `IsGeneralNeighborDist`, `locProb`, `IsLocMonotoneDist`: neighbor and location-monotonicity
  predicates for general server configurations (coinciding with `IsNeighborDist`/`IsMonotoneDist`
  when server locations are distinct).
* `appA1SimReq`, `appA1Step`: Appendix A.1 Bullet-1 / Bullet-2 online reduction
  (`main.tex:819-822`).
* `nearestServer`, `appA2Step`: Appendix A.2 nearest-server snapping reduction
  (`main.tex:838-867`).
* `dhAssignStep`, `dhExS`: Doubled Harmonic single-step distribution (`def:dh`,
  `def:adjustment-op`, `main.tex:218-276`) and the 4-server instance `(0, 4, 11, 31)` of
  Appendix B (`fig:DH-mono-violation`, `main.tex:874-898`).

## Main results

* `mdh_scaled_distinct_competitive`, `mdh_scaled_distinct_monotone_neighbor`: removing
  `UnitSeparated` by scaling (`main.tex:812`).
* `appA1_neighbor`, `appA1_locMonotone`, `appA1_two_alpha_competitive`: Appendix A.1
  ($2\alpha$-competitive monotone neighbor reduction removing distinct server locations,
  `main.tex:811-836`).
* `appA2_neighbor`, `appA2_locMonotone`, `appA2_two_beta_plus_one_competitive`: Appendix A.2
  ($(2\beta + 1)$-competitive monotone neighbor reduction removing requests at server locations,
  `main.tex:838-867`).
* `fullLineMDH_competitive`: combined assumption-free $(600 \cdot C(n) + 1)$-competitive
  ($O(\log n)$) algorithm for arbitrary non-decreasing server locations and arbitrary real
  request locations.
* `dh_not_monotone`: Appendix B proof (`main.tex:869-899`) that Doubled Harmonic is not monotone
  on `dhExS = (0, 4, 11, 31)` after `r_1 = r_2 = s_2`.
* `mdh_non_vacuity_witness`: concrete non-degenerate joint non-vacuity witness on a 4-server
  unit-separated instance with strictly positive optimal matching cost.
-/

public section

namespace Papers.arxiv_2310_12394

open scoped ENNReal

/-! ### Scaling Removal of `UnitSeparated` for Distinct Servers (`main.tex:812`) -/

section Scaling

variable {n : ℕ}

/-- Rescale all server coordinates of `S : ServerConfig n` by a positive factor `c > 0`. -/
@[expose] public def scaleConfig (S : ServerConfig n) {c : ℝ} (hc : 0 < c) : ServerConfig n where
  loc i := c * S.loc i
  strictMono _ _ h := mul_lt_mul_of_pos_left (S.strictMono h) hc

/-- Distance under `scaleConfig S hc` scales by `c`. -/
public theorem scaleConfig_dist (S : ServerConfig n) {c : ℝ} (hc : 0 < c) (i j : Fin n) :
    (scaleConfig S hc).dist i j = c * S.dist i j := by
  rw [ServerConfig.dist_eq_abs_sub, ServerConfig.dist_eq_abs_sub]
  unfold scaleConfig
  dsimp only
  rw [← mul_sub, abs_mul, abs_of_pos hc]

/-- Optimal prefix matching cost scales linearly with `c > 0`. -/
public theorem optPrefixCost_scale (S : ServerConfig n) {c : ℝ} (hc : 0 < c) {t : ℕ}
    (req : Fin t → Fin n) (ht : t ≤ n) :
    optPrefixCost (scaleConfig S hc).loc ((scaleConfig S hc).loc ∘ req) ht =
      c * optPrefixCost S.loc (S.loc ∘ req) ht := by
  have hcost : ∀ φ : Fin t ↪ Fin n,
      injMatchCost (scaleConfig S hc).loc ((scaleConfig S hc).loc ∘ req) φ =
        c * injMatchCost S.loc (S.loc ∘ req) φ := by
    intro φ
    rw [injMatchCost_eq_sum, injMatchCost_eq_sum]
    unfold scaleConfig
    dsimp only [Function.comp_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_sub, abs_mul, abs_of_pos hc]
  apply le_antisymm
  · rcases exists_optPrefixCost_eq S.loc (S.loc ∘ req) ht with ⟨φ, hφ⟩
    rw [← hφ, ← hcost φ]
    exact optPrefixCost_le (scaleConfig S hc).loc _ ht φ
  · rcases exists_optPrefixCost_eq (scaleConfig S hc).loc
      ((scaleConfig S hc).loc ∘ req) ht with ⟨φ, hφ⟩
    rw [← hφ, hcost φ]
    exact mul_le_mul_of_nonneg_left (optPrefixCost_le S.loc _ ht φ) (le_of_lt hc)

/-- Positive minimum adjacent gap of a strictly increasing `ServerConfig n` (`1` if `n ≤ 1`). -/
public noncomputable def minGap (S : ServerConfig n) : ℝ :=
  if h : ∃ i : Fin n, i.1 + 1 < n then
    (Finset.univ.filter (fun i : Fin n ↦ i.1 + 1 < n)).inf'
      (by rcases h with ⟨i, hi⟩; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩)
      (fun i ↦ if hi : i.1 + 1 < n then S.loc ⟨i.1 + 1, hi⟩ - S.loc i else 1)
  else 1

/-- `0 < minGap S` for every `S : ServerConfig n`. -/
public theorem minGap_pos (S : ServerConfig n) : 0 < minGap S := by
  unfold minGap
  split_ifs with h
  · rw [Finset.lt_inf'_iff]
    intro i hi
    have hlt : i.1 + 1 < n := (Finset.mem_filter.mp hi).2
    simp only [hlt, ↓reduceDIte]
    exact sub_pos.mpr (S.strictMono (show i < ⟨i.1 + 1, hlt⟩ from Nat.lt_succ_self i.1))
  · exact zero_lt_one

/-- Every adjacent gap in `S` is at least `minGap S`. -/
public theorem minGap_le_adj (S : ServerConfig n) {i : Fin n} (hi : i.1 + 1 < n) :
    minGap S ≤ S.loc ⟨i.1 + 1, hi⟩ - S.loc i := by
  have hex : ∃ j : Fin n, j.1 + 1 < n := ⟨i, hi⟩
  unfold minGap
  simp only [hex, ↓reduceDIte]
  have hmem : i ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 + 1 < n) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
  have hle := Finset.inf'_le
    (fun j : Fin n ↦ if hj : j.1 + 1 < n then S.loc ⟨j.1 + 1, hj⟩ - S.loc j else 1) hmem
  simpa only [hi, ↓reduceDIte] using hle

/-- Rescaling `S` by `1 / minGap S` always produces a `UnitSeparated` server configuration. -/
public theorem scaleConfig_unitSeparated (S : ServerConfig n) :
    (scaleConfig S (inv_pos.mpr (minGap_pos S))).UnitSeparated := by
  intro i j hij
  have hhi : i.1 + 1 < n := lt_of_le_of_lt (Nat.succ_le_of_lt hij) j.2
  have hle_j : (⟨i.1 + 1, hhi⟩ : Fin n) ≤ j := Nat.succ_le_of_lt hij
  have hgap : minGap S ≤ S.loc j - S.loc i := by
    have h1 := minGap_le_adj S hhi
    have h2 := S.strictMono.monotone hle_j
    linarith
  have hpos : 0 < minGap S := minGap_pos S
  change 1 ≤ (minGap S)⁻¹ * S.loc j - (minGap S)⁻¹ * S.loc i
  rw [← mul_sub, inv_mul_eq_div, one_le_div hpos]
  exact hgap

/-- Metric scaling preserves `IsNeighborDist` and `IsMonotoneDist` for any `c > 0`. -/
public theorem scaleConfig_preserves_neighbor_monotone (S : ServerConfig n) {c : ℝ} (hc : 0 < c)
    (Sρ : Finset (Fin n)) (alg : Fin n → PMF (Fin n)) :
    (IsNeighborDist (scaleConfig S hc) Sρ (scaleConfig S hc).loc alg ↔
      IsNeighborDist S Sρ S.loc alg) ∧
    (IsMonotoneDist (scaleConfig S hc) Sρ (scaleConfig S hc).loc alg ↔
      IsMonotoneDist S Sρ S.loc alg) := by
  have hle : ∀ a b : Fin n, (scaleConfig S hc).loc a ≤ (scaleConfig S hc).loc b ↔
      S.loc a ≤ S.loc b := fun a b ↦ mul_le_mul_iff_right₀ hc
  have hlt : ∀ a b : Fin n, (scaleConfig S hc).loc a < (scaleConfig S hc).loc b ↔
      S.loc a < S.loc b := fun a b ↦ mul_lt_mul_iff_right₀ hc
  constructor
  · rw [isNeighborDist_iff, isNeighborDist_iff]
    simp only [hle, hlt]
  · rw [isMonotoneDist_iff, isMonotoneDist_iff]
    simp only [hle]

/-- Expected cost on `S` of running MDH on the unit-separated rescaled configuration
`scaleConfig S (1 / minGap S)` (`main.tex:812`): unconditionally $O(\log n)$-competitive on EVERY
strictly increasing `ServerConfig n` without assuming `UnitSeparated`. -/
public theorem mdh_scaled_distinct_competitive (S : ServerConfig n) (req : Fin n → Fin n) :
    let S' := scaleConfig S (inv_pos.mpr (minGap_pos S))
    (∑ st : (Fin n → Fin n) × Finset (Fin n),
      (mdhRun S' req le_rfl st).toReal * ∑ q : Fin n, S.dist (req q) (st.1 q)) ≤
      150 * mdhConst n * optPrefixCost S.loc (S.loc ∘ req) le_rfl := by
  intro S'
  have hc : 0 < (minGap S)⁻¹ := inv_pos.mpr (minGap_pos S)
  have hcomp := mdh_competitive S' (scaleConfig_unitSeparated S) req
  rw [optPrefixCost_scale S hc req le_rfl] at hcomp
  have hscale_lhs : mdhTotalExpectedCost S' req =
      (minGap S)⁻¹ * ∑ st : (Fin n → Fin n) × Finset (Fin n),
        (mdhRun S' req le_rfl st).toReal * ∑ q : Fin n, S.dist (req q) (st.1 q) := by
    rw [mdhTotalExpectedCost_eq_prefix, mdhPrefixExpCost_eq_expect]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun st _ ↦ ?_
    have hsum : ∑ q : Fin n, S'.dist (req (Fin.castLE le_rfl q)) (st.1 q) =
        (minGap S)⁻¹ * ∑ q : Fin n, S.dist (req q) (st.1 q) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      exact scaleConfig_dist S hc (req q) (st.1 q)
    rw [hsum]
    change ((mdhRun S' req le_rfl) st).toReal *
        ((minGap S)⁻¹ * ∑ q : Fin n, S.dist (req q) (st.1 q)) =
      (minGap S)⁻¹ * (((mdhRun S' req le_rfl) st).toReal *
        ∑ q : Fin n, S.dist (req q) (st.1 q))
    ring
  rw [hscale_lhs] at hcomp
  have hmul : (minGap S)⁻¹ * (∑ st : (Fin n → Fin n) × Finset (Fin n),
        (mdhRun S' req le_rfl st).toReal * ∑ q : Fin n, S.dist (req q) (st.1 q)) ≤
      (minGap S)⁻¹ * (150 * mdhConst n * optPrefixCost S.loc (S.loc ∘ req) le_rfl) := by
    linarith
  exact le_of_mul_le_mul_left hmul hc

end Scaling

/-! ### Appendix A.1: Removing Distinct Server Locations (`subsec:one_serv_per_loc`) -/

section AppendixA1

/-- General non-decreasing server configuration on the real line (`s_1 ≤ s_2 ≤ ... ≤ s_n`),
allowing multiple servers to share the same location (`main.tex:105,811-817`). -/
@[ext] public structure GeneralServerConfig (n : ℕ) where
  /-- Server coordinates on `ℝ`. -/
  loc : Fin n → ℝ
  /-- Servers are ordered left-to-right (non-decreasing). -/
  monotone : Monotone loc

variable {n : ℕ}

/-- Minimum distance `1` between servers at *different* locations (`main.tex:812,817`). -/
@[expose] public def GeneralServerConfig.DistinctUnitSeparated (G : GeneralServerConfig n) : Prop :=
  ∀ i j : Fin n, G.loc i < G.loc j → 1 ≤ G.loc j - G.loc i

/-- Total probability assigned by `μ : PMF (Fin n)` to servers located at coordinate `y : ℝ`. -/
@[expose] public noncomputable def locProb (G : GeneralServerConfig n) (μ : PMF (Fin n))
    (y : ℝ) : ℝ :=
  ∑ s ∈ Finset.univ.filter (fun s : Fin n ↦ G.loc s = y), (μ s).toReal

/-- Neighbor property on a general (possibly coincident) server configuration `G` for request
domain `D` and coordinate map `pos : D → ℝ`: assigns only to available servers in `Sρ`, matches to
an available server at `pos x` with probability `1` if one exists, and never skips strictly over
an available server `u ∈ Sρ` between `pos x` and the assigned server. -/
public def IsGeneralNeighborDist {D : Type*} (G : GeneralServerConfig n) (Sρ : Finset (Fin n))
    (pos : D → ℝ) (alg : D → PMF (Fin n)) : Prop :=
  (∀ x s, s ∈ (alg x).support → s ∈ Sρ) ∧
  (∀ x s, s ∈ (alg x).support → ∀ u ∈ Sρ, G.loc u ≠ G.loc s →
    ¬ (pos x ≤ G.loc u ∧ G.loc u < G.loc s) ∧ ¬ (G.loc s < G.loc u ∧ G.loc u ≤ pos x))

/-- Location-monotonicity on a general server configuration `G`: as a request moves closer to the
location `G.loc s` of an available server `s ∈ Sρ` from either side, the probability of being
matched to location `G.loc s` cannot decrease (`main.tex:146-148,824,867`). -/
public def IsLocMonotoneDist {D : Type*} (G : GeneralServerConfig n) (Sρ : Finset (Fin n))
    (pos : D → ℝ) (alg : D → PMF (Fin n)) : Prop :=
  ∀ s ∈ Sρ, ∀ u v : D,
    ((pos u ≤ pos v ∧ pos v ≤ G.loc s) ∨ (G.loc s ≤ pos v ∧ pos v ≤ pos u)) →
      locProb G (alg u) (G.loc s) ≤ locProb G (alg v) (G.loc s)

/-- On a strictly increasing `ServerConfig n`, `locProb` reduces to point probability
`(μ s).toReal`, so `IsLocMonotoneDist` and `IsGeneralNeighborDist` agree identically with
`IsMonotoneDist` and `IsNeighborDist`. -/
public theorem locProb_eq_of_strictMono (S : ServerConfig n) (μ : PMF (Fin n)) (s : Fin n) :
    locProb ⟨S.loc, S.strictMono.monotone⟩ μ (S.loc s) = (μ s).toReal := by
  unfold locProb
  have hfilt : Finset.univ.filter (fun u : Fin n ↦ S.loc u = S.loc s) = {s} := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h ↦ S.strictMono.injective h, fun h ↦ h ▸ rfl⟩
  rw [hfilt, Finset.sum_singleton]

/-- Perturbed strictly increasing server configuration (`main.tex:817`):
`s̃_i = s_i + i / (5 n^2)`, placing every server within `ε = 1 / (5 n)` of its original location
while making all locations strictly distinct. -/
@[expose] public noncomputable def perturbConfig (G : GeneralServerConfig n) : ServerConfig n where
  loc i := G.loc i + (i.1 : ℝ) / (5 * (n : ℝ) ^ 2)
  strictMono a b hab := by
    have hn_pos : (0 : ℝ) < 5 * (n : ℝ) ^ 2 := by
      have hnpos : (0 : ℕ) < n := lt_of_le_of_lt (Nat.zero_le _) b.2
      have hnr : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hnpos
      positivity
    have h1 : G.loc a ≤ G.loc b := G.monotone (le_of_lt hab)
    have h2 : (a.1 : ℝ) / (5 * (n : ℝ) ^ 2) < (b.1 : ℝ) / (5 * (n : ℝ) ^ 2) :=
      div_lt_div_of_pos_right (Nat.cast_lt.mpr hab) hn_pos
    linarith

/-- Perturbation shift bound: for every `i : Fin n`,
`0 ≤ (perturbConfig G).loc i - G.loc i ≤ 1 / (5 n)`. -/
public theorem perturbConfig_shift_bounds (G : GeneralServerConfig n) (i : Fin n) :
    0 ≤ (perturbConfig G).loc i - G.loc i ∧
      (perturbConfig G).loc i - G.loc i ≤ 1 / (5 * (n : ℝ)) := by
  have hnpos : (0 : ℕ) < n := lt_of_le_of_lt (Nat.zero_le _) i.2
  have hnr : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hnpos
  have hdiff : (perturbConfig G).loc i - G.loc i = (i.1 : ℝ) / (5 * (n : ℝ) ^ 2) := by
    unfold perturbConfig; dsimp only; ring
  rw [hdiff]
  refine ⟨by positivity, ?_⟩
  have hi_le : (i.1 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_of_lt i.2)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- Pairwise distance distortion under `perturbConfig G`: every edge length changes by at most
`1 / (5 n)` (`main.tex:824`). -/
public theorem abs_dist_perturb_sub_le (G : GeneralServerConfig n) (i j : Fin n) :
    |(|(perturbConfig G).loc i - (perturbConfig G).loc j| - |G.loc i - G.loc j|)| ≤
      1 / (5 * (n : ℝ)) := by
  have hi := perturbConfig_shift_bounds G i
  have hj := perturbConfig_shift_bounds G j
  have hshift : |((perturbConfig G).loc i - G.loc i) - ((perturbConfig G).loc j - G.loc j)| ≤
      1 / (5 * (n : ℝ)) := by
    rw [abs_le]
    constructor <;> linarith
  have htri : |(|(perturbConfig G).loc i - (perturbConfig G).loc j| - |G.loc i - G.loc j|)| ≤
      |((perturbConfig G).loc i - (perturbConfig G).loc j) - (G.loc i - G.loc j)| :=
    abs_abs_sub_abs_le _ _
  have heq : ((perturbConfig G).loc i - (perturbConfig G).loc j) - (G.loc i - G.loc j) =
      ((perturbConfig G).loc i - G.loc i) - ((perturbConfig G).loc j - G.loc j) := by ring
  rw [heq] at htri
  exact le_trans htri hshift

/-- Appendix A.1 Bullet-1 / Bullet-2 simulated request index (`main.tex:819-822`):
if some available server in `Sρ` shares location `G.loc r`, choose the leftmost such available
server; otherwise choose the leftmost server at location `G.loc r`. -/
public noncomputable def appA1SimReq (G : GeneralServerConfig n) (Sρ : Finset (Fin n))
    (r : Fin n) : Fin n :=
  if h : (Sρ.filter (fun s ↦ G.loc s = G.loc r)).Nonempty then
    (Sρ.filter (fun s ↦ G.loc s = G.loc r)).min' h
  else
    (Finset.univ.filter (fun s : Fin n ↦ G.loc s = G.loc r)).min'
      ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩

/-- `G.loc (appA1SimReq G Sρ r) = G.loc r`. -/
public theorem loc_appA1SimReq (G : GeneralServerConfig n) (Sρ : Finset (Fin n)) (r : Fin n) :
    G.loc (appA1SimReq G Sρ r) = G.loc r := by
  unfold appA1SimReq
  split_ifs with h
  · exact (Finset.mem_filter.mp (Finset.min'_mem (Sρ.filter (fun s ↦ G.loc s = G.loc r)) h)).2
  · exact (Finset.mem_filter.mp (Finset.min'_mem
      (Finset.univ.filter (fun s : Fin n ↦ G.loc s = G.loc r)) _)).2

/-- In Bullet 1 (when an available server exists at `G.loc r`), `appA1SimReq G Sρ r ∈ Sρ`. -/
public theorem appA1SimReq_mem_of_avail (G : GeneralServerConfig n) (Sρ : Finset (Fin n))
    {r s : Fin n} (hs : s ∈ Sρ) (hloc : G.loc s = G.loc r) :
    appA1SimReq G Sρ r ∈ Sρ := by
  have hne : (Sρ.filter (fun u ↦ G.loc u = G.loc r)).Nonempty :=
    ⟨s, Finset.mem_filter.mpr ⟨hs, hloc⟩⟩
  unfold appA1SimReq
  simp only [hne, ↓reduceDIte]
  exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).1

/-- Appendix A.1 single-step assignment distribution `B` constructed from `A` on
`perturbConfig G` (`main.tex:819-822`). -/
@[expose] public noncomputable def appA1Step (G : GeneralServerConfig n) (Sρ : Finset (Fin n))
    (algA : Fin n → PMF (Fin n)) (r : Fin n) : PMF (Fin n) :=
  algA (appA1SimReq G Sρ r)

/-- Appendix A.1 neighbor preservation (`main.tex:824`): if `algA` is a neighbor algorithm on
`perturbConfig G`, then `appA1Step G Sρ algA` is a neighbor algorithm on `G`. -/
public theorem appA1_neighbor (G : GeneralServerConfig n) (Sρ : Finset (Fin n))
    (algA : Fin n → PMF (Fin n))
    (hnbA : IsNeighborDist (perturbConfig G) Sρ (perturbConfig G).loc algA) :
    IsGeneralNeighborDist G Sρ G.loc (appA1Step G Sρ algA) := by
  refine ⟨fun x s hs ↦ hnbA.1 _ s hs, fun x s hs u hu hne ↦ ?_⟩
  let r' := appA1SimReq G Sρ x
  have hr'_loc : G.loc r' = G.loc x := loc_appA1SimReq G Sρ x
  by_cases havail : ∃ w ∈ Sρ, G.loc w = G.loc x
  · rcases havail with ⟨w, hw, hloc⟩
    have hr'_mem : r' ∈ Sρ := appA1SimReq_mem_of_avail G Sρ hw hloc
    have hs_eq : s = r' := by
      by_contra hns
      rcases lt_or_gt_of_ne hns with hlt | hgt
      · exact (hnbA.2 r' s hs r' hr'_mem (Ne.symm hns)).2 ⟨(perturbConfig G).strictMono hlt, le_rfl⟩
      · exact (hnbA.2 r' s hs r' hr'_mem (Ne.symm hns)).1 ⟨le_rfl, (perturbConfig G).strictMono hgt⟩
    have hloc_eq : G.loc s = G.loc x := hs_eq ▸ hr'_loc
    constructor <;> (rintro ⟨h1, h2⟩; linarith)
  · push Not at havail
    have hu_ne_x : G.loc u ≠ G.loc x := havail u hu
    have hu_ne_s : u ≠ s := fun heq ↦ hne (heq ▸ rfl)
    constructor
    · rintro ⟨hxu, hus⟩
      have hxu_lt : G.loc r' < G.loc u :=
        lt_of_le_of_ne (hr'_loc ▸ hxu) (hr'_loc.symm ▸ hu_ne_x.symm)
      have hr'_lt_u : r' < u := by
        by_contra hge
        have := G.monotone (not_lt.mp hge)
        linarith
      have hu_lt_s : u < s := by
        by_contra hge
        have := G.monotone (not_lt.mp hge)
        linarith
      exact (hnbA.2 r' s hs u hu hu_ne_s).1
        ⟨le_of_lt ((perturbConfig G).strictMono hr'_lt_u), (perturbConfig G).strictMono hu_lt_s⟩
    · rintro ⟨hsu, hux⟩
      have hux_lt : G.loc u < G.loc r' := lt_of_le_of_ne (hr'_loc ▸ hux) (hr'_loc.symm ▸ hu_ne_x)
      have hs_lt_u : s < u := by
        by_contra hge
        have := G.monotone (not_lt.mp hge)
        linarith
      have hu_lt_r' : u < r' := by
        by_contra hge
        have := G.monotone (not_lt.mp hge)
        linarith
      exact (hnbA.2 r' s hs u hu hu_ne_s).2
        ⟨(perturbConfig G).strictMono hs_lt_u, le_of_lt ((perturbConfig G).strictMono hu_lt_r')⟩

/-- Appendix A.1 monotonicity preservation (`main.tex:824`): if `algA` is a monotone neighbor
algorithm on `perturbConfig G`, then `appA1Step G Sρ algA` is location-monotone on `G`. -/
public theorem appA1_locMonotone (G : GeneralServerConfig n) (Sρ : Finset (Fin n))
    (algA : Fin n → PMF (Fin n))
    (hnbA : IsNeighborDist (perturbConfig G) Sρ (perturbConfig G).loc algA)
    (hmonoA : IsMonotoneDist (perturbConfig G) Sρ (perturbConfig G).loc algA) :
    IsLocMonotoneDist G Sρ G.loc (appA1Step G Sρ algA) := by
  have hnbB := appA1_neighbor G Sρ algA hnbA
  intro s hs u v huv
  let S := perturbConfig G
  -- Helper: total probability on a location is always `≤ 1` and equals `1` if support lies in it
  have hloc_le_one : ∀ (μ : PMF (Fin n)) (y : ℝ), locProb G μ y ≤ 1 := fun μ y ↦ by
    unfold locProb
    calc ∑ w ∈ Finset.univ.filter (fun w : Fin n ↦ G.loc w = y), (μ w).toReal
        ≤ ∑ w : Fin n, (μ w).toReal :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ ↦ ENNReal.toReal_nonneg)
      _ = 1 := pmf_sum_toReal_eq_one μ
  have hloc_zero_of_no_supp : ∀ (x : Fin n),
      (∀ w ∈ (appA1Step G Sρ algA x).support, G.loc w ≠ G.loc s) →
      locProb G (appA1Step G Sρ algA x) (G.loc s) = 0 := by
    intro x hno
    unfold locProb
    refine Finset.sum_eq_zero fun w hw ↦ ?_
    have hloc_w : G.loc w = G.loc s := (Finset.mem_filter.mp hw).2
    have hns : w ∉ (appA1Step G Sρ algA x).support := fun hm ↦ hno w hm hloc_w
    have h0 : appA1Step G Sρ algA x w = 0 := not_not.mp ((PMF.mem_support_iff _ _).not.mp hns)
    simp [h0]
  have hloc_nonneg : ∀ (μ : PMF (Fin n)) (y : ℝ), 0 ≤ locProb G μ y := fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  -- If `G.loc v = G.loc s`, Bullet 1 matches `v` to a server at `G.loc s` with prob `1`
  by_cases hvs : G.loc v = G.loc s
  · have hv_mem : appA1SimReq G Sρ v ∈ Sρ := appA1SimReq_mem_of_avail G Sρ hs hvs.symm
    have hv_loc : G.loc (appA1SimReq G Sρ v) = G.loc s := (loc_appA1SimReq G Sρ v).trans hvs
    have hv_one : locProb G (appA1Step G Sρ algA v) (G.loc s) = 1 := by
      have hsupp : ∀ w ∈ (appA1Step G Sρ algA v).support, w = appA1SimReq G Sρ v := by
        intro w hw
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact (hnbA.2 _ w hw _ hv_mem (Ne.symm hne)).2 ⟨S.strictMono hlt, le_rfl⟩
        · exact (hnbA.2 _ w hw _ hv_mem (Ne.symm hne)).1 ⟨le_rfl, S.strictMono hgt⟩
      have hts := pmf_sum_toReal_eq_one (appA1Step G Sρ algA v)
      unfold locProb
      rw [← hts]
      refine Finset.sum_subset (Finset.filter_subset _ Finset.univ) fun w _ hw_not ↦ ?_
      have hnot_supp : w ∉ (appA1Step G Sρ algA v).support := fun hm ↦
        hw_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hsupp w hm) ▸ hv_loc⟩)
      have h0 : appA1Step G Sρ algA v w = 0 :=
        not_not.mp ((PMF.mem_support_iff _ _).not.mp hnot_supp)
      simp [h0]
    rw [hv_one]
    exact hloc_le_one _ _
  -- Otherwise `G.loc v ≠ G.loc s`. If `v` has an available server at `G.loc v`, it blocks `u`.
  by_cases hv_avail : ∃ w ∈ Sρ, G.loc w = G.loc v
  · rcases hv_avail with ⟨w, hw, hloc_w⟩
    have hu0 : locProb G (appA1Step G Sρ algA u) (G.loc s) = 0 := by
      apply hloc_zero_of_no_supp u
      intro z hz hloc_z
      have hne_wz : G.loc w ≠ G.loc z := by rw [hloc_w, hloc_z]; exact hvs
      rcases huv with ⟨huv1, hvs1⟩ | ⟨hsv1, hvu1⟩
      · exact (hnbB.2 u z hz w hw hne_wz).1 ⟨hloc_w.symm ▸ huv1,
          lt_of_le_of_ne (hloc_w.symm ▸ hloc_z.symm ▸ hvs1) hne_wz⟩
      · exact (hnbB.2 u z hz w hw hne_wz).2
          ⟨lt_of_le_of_ne (hloc_w.symm ▸ hloc_z.symm ▸ hsv1) hne_wz.symm, hloc_w.symm ▸ hvu1⟩
    rw [hu0]
    exact hloc_nonneg _ _
  -- Also if `u` has an available server at `G.loc u` (`≠ G.loc s`), `u` gets prob `0` at `s`.
  by_cases hu_avail : ∃ w ∈ Sρ, G.loc w = G.loc u
  · rcases hu_avail with ⟨w, hw, hloc_w⟩
    have hus_ne : G.loc u ≠ G.loc s := by
      rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> intro heq <;> exact hvs (by linarith)
    have hu0 : locProb G (appA1Step G Sρ algA u) (G.loc s) = 0 := by
      apply hloc_zero_of_no_supp u
      intro z hz hloc_z
      have hne_wz : G.loc w ≠ G.loc z := by rw [hloc_w, hloc_z]; exact hus_ne
      rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact (hnbB.2 u z hz w hw hne_wz).1 ⟨le_of_eq hloc_w.symm,
          lt_of_le_of_ne (by rw [hloc_w, hloc_z]; linarith) hne_wz⟩
      · exact (hnbB.2 u z hz w hw hne_wz).2
          ⟨lt_of_le_of_ne (by rw [hloc_w, hloc_z]; linarith) hne_wz.symm, le_of_eq hloc_w⟩
    rw [hu0]
    exact hloc_nonneg _ _
  -- Neither `u` nor `v` hits an available server location: both use Bullet 2 (`leftmostAt`)!
  let F_s := Sρ.filter (fun w ↦ G.loc w = G.loc s)
  have hFs_ne : F_s.Nonempty := ⟨s, Finset.mem_filter.mpr ⟨hs, rfl⟩⟩
  let ru := appA1SimReq G Sρ u
  let rv := appA1SimReq G Sρ v
  have hru_loc : G.loc ru = G.loc u := loc_appA1SimReq G Sρ u
  have hrv_loc : G.loc rv = G.loc v := loc_appA1SimReq G Sρ v
  have hru_min : ∀ x : Fin n, G.loc x = G.loc u → ru ≤ x := by
    intro x hx
    unfold ru appA1SimReq
    have hnot : ¬ (Sρ.filter (fun w ↦ G.loc w = G.loc u)).Nonempty := fun ⟨w, hw⟩ ↦
      hu_avail ⟨w, (Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2⟩
    simp only [hnot, ↓reduceDIte]
    exact Finset.min'_le _ x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
  have hrv_min : ∀ x : Fin n, G.loc x = G.loc v → rv ≤ x := by
    intro x hx
    unfold rv appA1SimReq
    have hnot : ¬ (Sρ.filter (fun w ↦ G.loc w = G.loc v)).Nonempty := fun ⟨w, hw⟩ ↦
      hv_avail ⟨w, (Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2⟩
    simp only [hnot, ↓reduceDIte]
    exact Finset.min'_le _ x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
  rcases huv with ⟨huv1, hvs1⟩ | ⟨hsv1, hvu1⟩
  · -- Left-side approach: `G.loc u ≤ G.loc v < G.loc s`, leftmost `sL = F_s.min'` blocks all others
    let sL := F_s.min' hFs_ne
    have hsL_mem : sL ∈ Sρ := (Finset.mem_filter.mp (Finset.min'_mem F_s hFs_ne)).1
    have hsL_loc : G.loc sL = G.loc s := (Finset.mem_filter.mp (Finset.min'_mem F_s hFs_ne)).2
    have hvs_lt : G.loc v < G.loc s := lt_of_le_of_ne hvs1 hvs
    have hru_le_rv : ru ≤ rv := by
      rcases eq_or_lt_of_le huv1 with heq | hlt
      · exact hru_min rv (hrv_loc.trans heq.symm)
      · by_contra hgt
        have := G.monotone (le_of_lt (not_le.mp hgt))
        linarith
    have hrv_lt_sL : rv < sL := by
      by_contra hge
      have := G.monotone (not_lt.mp hge)
      linarith
    have hcollapse : ∀ x : Fin n, x < sL →
        locProb G (algA x) (G.loc s) = (algA x sL).toReal := by
      intro x hxsL
      unfold locProb
      rw [Finset.sum_eq_single sL]
      · intro w hw hne
        have hloc_w : G.loc w = G.loc s := (Finset.mem_filter.mp hw).2
        by_cases hws : w ∈ (algA x).support
        · have hwρ : w ∈ Sρ := hnbA.1 x w hws
          have hsL_lt_w : sL < w := lt_of_le_of_ne
            (Finset.min'_le F_s w (Finset.mem_filter.mpr ⟨hwρ, hloc_w⟩)) (Ne.symm hne)
          exact ((hnbA.2 x w hws sL hsL_mem (Ne.symm hne)).1
            ⟨le_of_lt (S.strictMono hxsL), S.strictMono hsL_lt_w⟩).elim
        · have h0 : algA x w = 0 := not_not.mp ((PMF.mem_support_iff _ _).not.mp hws)
          simp [h0]
      · intro hnot; exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsL_loc⟩)).elim
    unfold appA1Step
    rw [hcollapse ru (lt_of_le_of_lt hru_le_rv hrv_lt_sL), hcollapse rv hrv_lt_sL]
    exact hmonoA sL hsL_mem ru rv (Or.inl ⟨S.strictMono.monotone hru_le_rv,
      le_of_lt (S.strictMono hrv_lt_sL)⟩)
  · -- Right-side approach: `G.loc s < G.loc v ≤ G.loc u`, rightmost `sR = F_s.max'` blocks others
    let sR := F_s.max' hFs_ne
    have hsR_mem : sR ∈ Sρ := (Finset.mem_filter.mp (Finset.max'_mem F_s hFs_ne)).1
    have hsR_loc : G.loc sR = G.loc s := (Finset.mem_filter.mp (Finset.max'_mem F_s hFs_ne)).2
    have hsv_lt : G.loc s < G.loc v := lt_of_le_of_ne hsv1 (Ne.symm hvs)
    have hrv_le_ru : rv ≤ ru := by
      rcases eq_or_lt_of_le hvu1 with heq | hlt
      · exact hrv_min ru (hru_loc.trans heq.symm)
      · by_contra hgt
        have := G.monotone (le_of_lt (not_le.mp hgt))
        linarith
    have hsR_lt_rv : sR < rv := by
      by_contra hge
      have := G.monotone (not_lt.mp hge)
      linarith
    have hcollapse : ∀ x : Fin n, sR < x →
        locProb G (algA x) (G.loc s) = (algA x sR).toReal := by
      intro x hsRx
      unfold locProb
      rw [Finset.sum_eq_single sR]
      · intro w hw hne
        have hloc_w : G.loc w = G.loc s := (Finset.mem_filter.mp hw).2
        by_cases hws : w ∈ (algA x).support
        · have hwρ : w ∈ Sρ := hnbA.1 x w hws
          have hw_lt_sR : w < sR := lt_of_le_of_ne
            (Finset.le_max' F_s w (Finset.mem_filter.mpr ⟨hwρ, hloc_w⟩)) hne
          exact ((hnbA.2 x w hws sR hsR_mem (Ne.symm hne)).2
            ⟨S.strictMono hw_lt_sR, le_of_lt (S.strictMono hsRx)⟩).elim
        · have h0 : algA x w = 0 := not_not.mp ((PMF.mem_support_iff _ _).not.mp hws)
          simp [h0]
      · intro hnot; exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsR_loc⟩)).elim
    unfold appA1Step
    rw [hcollapse ru (lt_of_lt_of_le hsR_lt_rv hrv_le_ru), hcollapse rv hsR_lt_rv]
    exact hmonoA sR hsR_mem ru rv (Or.inr ⟨le_of_lt (S.strictMono hsR_lt_rv),
      S.strictMono.monotone hrv_le_ru⟩)

/-- Appendix A.1 competitive ratio theorem (`main.tex:824-836`): given any `DistinctUnitSeparated`
general server configuration `G`, request sequence `req : Fin n → Fin n`, and distribution `ν` on
injective matchings `Fin n → Fin n` whose expected cost on `S = perturbConfig G` is at most
`α * OPT_A` (and `0` whenever `OPT_B = 0`, as ensured by Bullet 1), the expected cost on `G` is at
most `2 * α * OPT_B`. -/
public theorem appA1_two_alpha_competitive (G : GeneralServerConfig n)
    (hsep : G.DistinctUnitSeparated) (req : Fin n → Fin n) (ν : PMF (Fin n → Fin n))
    (hsupp : ∀ σ ∈ ν.support, Function.Injective σ) {α : ℝ} (hα : 1 ≤ α)
    (hzero : optPrefixCost G.loc (G.loc ∘ req) le_rfl = 0 →
      ∑ σ : Fin n → Fin n, (ν σ).toReal * ∑ q : Fin n, |G.loc (req q) - G.loc (σ q)| = 0)
    (hcompA : ∑ σ : Fin n → Fin n, (ν σ).toReal *
        ∑ q : Fin n, |(perturbConfig G).loc (req q) - (perturbConfig G).loc (σ q)| ≤
      α * optPrefixCost (perturbConfig G).loc ((perturbConfig G).loc ∘ req) le_rfl) :
    ∑ σ : Fin n → Fin n, (ν σ).toReal * ∑ q : Fin n, |G.loc (req q) - G.loc (σ q)| ≤
      2 * α * optPrefixCost G.loc (G.loc ∘ req) le_rfl := by
  let S := perturbConfig G
  let optB := optPrefixCost G.loc (G.loc ∘ req) le_rfl
  let optA := optPrefixCost S.loc (S.loc ∘ req) le_rfl
  let onB := ∑ σ : Fin n → Fin n, (ν σ).toReal * ∑ q : Fin n, |G.loc (req q) - G.loc (σ q)|
  let onA := ∑ σ : Fin n → Fin n, (ν σ).toReal * ∑ q : Fin n, |S.loc (req q) - S.loc (σ q)|
  have hoptB_nn : 0 ≤ optB := optPrefixCost_nonneg G.loc (G.loc ∘ req) le_rfl
  rcases eq_or_lt_of_le hoptB_nn with h0 | hpos
  · change onB ≤ 2 * α * optB
    rw [← h0, mul_zero]
    exact le_of_eq (hzero h0.symm)
  · have hn_pos : 0 < n := by
      by_contra h0n
      have hn0 : n = 0 := Nat.eq_zero_of_not_pos h0n
      subst hn0
      have : optB = 0 := optPrefixCost_zero G.loc _
      linarith
    have hnr : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    -- Edgewise distortion bound `≤ 1 / (5 n)`, summed over `n` edges gives `≤ 1 / 5`
    have hsum_eps : (n : ℝ) * (1 / (5 * (n : ℝ))) = 1 / 5 := by field_simp [ne_of_gt hnr]
    have hON_le : onB ≤ onA + 1 / 5 := by
      have hpt : ∀ σ ∈ ν.support,
          (∑ q : Fin n, |G.loc (req q) - G.loc (σ q)|) ≤
            (∑ q : Fin n, |S.loc (req q) - S.loc (σ q)|) + 1 / 5 := by
        intro σ _
        have hstep : ∀ q : Fin n,
            |G.loc (req q) - G.loc (σ q)| ≤ |S.loc (req q) - S.loc (σ q)| + 1 / (5 * (n : ℝ)) := by
          intro q
          have hd := abs_dist_perturb_sub_le G (req q) (σ q)
          rw [abs_le] at hd
          linarith
        calc ∑ q : Fin n, |G.loc (req q) - G.loc (σ q)|
            ≤ ∑ q : Fin n, (|S.loc (req q) - S.loc (σ q)| + 1 / (5 * (n : ℝ))) :=
              Finset.sum_le_sum fun q _ ↦ hstep q
          _ = (∑ q : Fin n, |S.loc (req q) - S.loc (σ q)|) + (n : ℝ) * (1 / (5 * (n : ℝ))) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul]
          _ = (∑ q : Fin n, |S.loc (req q) - S.loc (σ q)|) + 1 / 5 := by rw [hsum_eps]
      have hexp := pmf_exp_le_of_support ν hpt
      have hsum1 := pmf_sum_toReal_eq_one ν
      have hR : ∑ σ : Fin n → Fin n, (ν σ).toReal *
            ((∑ q : Fin n, |S.loc (req q) - S.loc (σ q)|) + 1 / 5) = onA + 1 / 5 := by
        dsimp only [onA]
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum1, one_mul]
      linarith
    have hOPT_ge : optA - 1 / 5 ≤ optB := by
      rcases exists_optPrefixCost_eq G.loc (G.loc ∘ req) le_rfl with ⟨φ, hφ⟩
      have hA_le : optA ≤ injMatchCost S.loc (S.loc ∘ req) φ :=
        optPrefixCost_le S.loc (S.loc ∘ req) le_rfl φ
      have hdiff : injMatchCost S.loc (S.loc ∘ req) φ ≤
          injMatchCost G.loc (G.loc ∘ req) φ + 1 / 5 := by
        rw [injMatchCost_eq_sum, injMatchCost_eq_sum]
        calc ∑ q : Fin n, |S.loc (req q) - S.loc (φ q)|
            ≤ ∑ q : Fin n, (|G.loc (req q) - G.loc (φ q)| + 1 / (5 * (n : ℝ))) := by
              refine Finset.sum_le_sum fun q _ ↦ ?_
              have hd := abs_dist_perturb_sub_le G (req q) (φ q)
              rw [abs_le] at hd; linarith
          _ = (∑ q : Fin n, |G.loc (req q) - G.loc (φ q)|) + 1 / 5 := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul, hsum_eps]
      linarith
    -- Since `optB > 0`, some request matches outside its location, giving `optA ≥ 1 - ε ≥ 3 / 5`
    have hOPT_A_ge : (3 / 5 : ℝ) ≤ optA := by
      rcases exists_optPrefixCost_eq S.loc (S.loc ∘ req) le_rfl with ⟨φ, hφ⟩
      have hex : ∃ q : Fin n, G.loc (req q) ≠ G.loc (φ q) := by
        by_contra hall
        push Not at hall
        have hcost0 : injMatchCost G.loc (G.loc ∘ req) φ = 0 := by
          rw [injMatchCost_eq_sum]
          exact Finset.sum_eq_zero fun q _ ↦ by simp [hall q]
        have hle0 : optB ≤ 0 := hcost0 ▸ optPrefixCost_le G.loc (G.loc ∘ req) le_rfl φ
        linarith
      rcases hex with ⟨q, hq⟩
      have hge1 : 1 ≤ |G.loc (req q) - G.loc (φ q)| := by
        rcases lt_or_gt_of_ne hq with hlt | hgt
        · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (le_of_lt hlt))]
          exact hsep (req q) (φ q) hlt
        · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_lt hgt))]
          exact hsep (φ q) (req q) hgt
      have hd := abs_dist_perturb_sub_le G (req q) (φ q)
      rw [abs_le] at hd
      have h1_le_n : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn_pos
      have heps_le : 1 / (5 * (n : ℝ)) ≤ 1 / 5 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      have hsingle : |S.loc (req q) - S.loc (φ q)| ≤ injMatchCost S.loc (S.loc ∘ req) φ := by
        rw [injMatchCost_eq_sum]
        exact Finset.single_le_sum (f := fun j ↦ |S.loc (req j) - S.loc (φ j)|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ q)
      linarith
    have hON_A_ge : optA ≤ onA := by
      have hpt : ∀ σ ∈ ν.support, optA ≤ ∑ q : Fin n, |S.loc (req q) - S.loc (σ q)| := fun σ hσ ↦
        optPrefixCost_le S.loc (S.loc ∘ req) le_rfl ⟨σ, hsupp σ hσ⟩
      have hexp := pmf_exp_le_of_support ν hpt
      have hsum1 := pmf_sum_toReal_eq_one ν
      rw [← Finset.sum_mul, hsum1, one_mul] at hexp
      exact hexp
    have h1 : onB ≤ (4 / 3 : ℝ) * onA := by linarith
    have h2 : (2 / 3 : ℝ) * optA ≤ optB := by linarith
    nlinarith

end AppendixA1

/-! ### Appendix A.2: Removing Requests at Server Locations (`subsec:asmp_req_at_serv`) -/

section AppendixA2

variable {n : ℕ}

/-- Leftmost server index nearest to a real coordinate `x : ℝ` (`main.tex:842`). -/
public noncomputable def nearestServer (G : GeneralServerConfig n) (hn : 0 < n) (x : ℝ) : Fin n :=
  let m := (Finset.univ : Finset (Fin n)).inf'
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)) (fun i ↦ |x - G.loc i|)
  have hne : (Finset.univ.filter (fun i : Fin n ↦ |x - G.loc i| = m)).Nonempty := by
    rcases Finset.exists_mem_eq_inf'
      (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)) (fun i ↦ |x - G.loc i|) with
      ⟨i, _, hi⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.symm⟩⟩
  (Finset.univ.filter (fun i : Fin n ↦ |x - G.loc i| = m)).min' hne

/-- `nearestServer G hn x` minimizes `|x - G.loc i|` over all `i : Fin n`. -/
public theorem nearestServer_dist_le (G : GeneralServerConfig n) (hn : 0 < n) (x : ℝ) (i : Fin n) :
    |x - G.loc (nearestServer G hn x)| ≤ |x - G.loc i| := by
  let m := (Finset.univ : Finset (Fin n)).inf'
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)) (fun j ↦ |x - G.loc j|)
  have hmem := Finset.min'_mem (Finset.univ.filter (fun j : Fin n ↦ |x - G.loc j| = m))
    (by
      rcases Finset.exists_mem_eq_inf'
        (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)) (fun j ↦ |x - G.loc j|) with
        ⟨j, _, hj⟩
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.symm⟩⟩)
  have heq : |x - G.loc (nearestServer G hn x)| = m := (Finset.mem_filter.mp hmem).2
  rw [heq]
  exact Finset.inf'_le (fun j : Fin n ↦ |x - G.loc j|) (Finset.mem_univ i)

/-- Tie-breaking property of `nearestServer`: any server strictly to its left has strictly larger
distance to `x`. -/
public theorem nearestServer_lt_of_lt (G : GeneralServerConfig n) (hn : 0 < n) (x : ℝ) {i : Fin n}
    (hi : i < nearestServer G hn x) :
    |x - G.loc (nearestServer G hn x)| < |x - G.loc i| := by
  refine lt_of_le_of_ne (nearestServer_dist_le G hn x i) fun heq ↦ ?_
  let m := (Finset.univ : Finset (Fin n)).inf'
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)) (fun j ↦ |x - G.loc j|)
  have hne : (Finset.univ.filter (fun j : Fin n ↦ |x - G.loc j| = m)).Nonempty := by
    rcases Finset.exists_mem_eq_inf'
      (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)) (fun j ↦ |x - G.loc j|) with
      ⟨j, _, hj⟩
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.symm⟩⟩
  have hmin_eq : |x - G.loc (nearestServer G hn x)| = m :=
    (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
  have hi_mem : i ∈ Finset.univ.filter (fun j : Fin n ↦ |x - G.loc j| = m) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm.trans hmin_eq⟩
  exact not_le.mpr hi (Finset.min'_le _ i hi_mem)

/-- Monotonicity of `nearestServer`:
`x ≤ y → G.loc (nearestServer G hn x) ≤ G.loc (nearestServer G hn y)` (`main.tex:847`). -/
public theorem nearestServer_loc_mono (G : GeneralServerConfig n) (hn : 0 < n) {x y : ℝ}
    (hxy : x ≤ y) : G.loc (nearestServer G hn x) ≤ G.loc (nearestServer G hn y) := by
  by_contra hlt
  push Not at hlt
  let tx := nearestServer G hn x
  let ty := nearestServer G hn y
  have hty_lt_tx : ty < tx := by
    by_contra hge
    have := G.monotone (not_lt.mp hge)
    linarith
  have hx_lt : |x - G.loc tx| < |x - G.loc ty| := nearestServer_lt_of_lt G hn x hty_lt_tx
  have hy_le : |y - G.loc ty| ≤ |y - G.loc tx| := nearestServer_dist_le G hn y tx
  have hmid_x : G.loc ty + G.loc tx < 2 * x := by
    have h1 := lt_of_le_of_lt (le_abs_self (x - G.loc tx)) hx_lt
    have h2 := lt_of_le_of_lt (neg_le_abs (x - G.loc tx)) hx_lt
    rcases le_or_gt (G.loc ty) x with hle | hgt
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hx_lt
      linarith [neg_le_abs (x - G.loc tx)]
    · rw [abs_of_neg (sub_neg.mpr hgt)] at hx_lt
      linarith [neg_le_abs (x - G.loc tx)]
  have hmid_y : 2 * y ≤ G.loc ty + G.loc tx := by
    rcases le_or_gt (G.loc tx) y with hle | hgt
    · rw [abs_of_nonneg (sub_nonneg.mpr hle),
        abs_of_nonneg (sub_nonneg.mpr (le_trans (le_of_lt hlt) hle))] at hy_le
      linarith
    · rw [abs_of_neg (sub_neg.mpr hgt)] at hy_le
      linarith [le_abs_self (y - G.loc ty)]
  linarith

/-- Appendix A.2 single-step assignment distribution `C` on all of `ℝ` constructed by snapping
each real request `x : ℝ` to `nearestServer G hn x` and querying `algB` (`main.tex:841-845`). -/
@[expose] public noncomputable def appA2Step (G : GeneralServerConfig n) (hn : 0 < n)
    (algB : Fin n → PMF (Fin n)) (x : ℝ) : PMF (Fin n) :=
  algB (nearestServer G hn x)

/-- Appendix A.2 neighbor preservation (`main.tex:866`): if `algB` is a neighbor algorithm on `G`,
then `appA2Step G hn algB` is a neighbor algorithm on all of `ℝ`. -/
public theorem appA2_neighbor (G : GeneralServerConfig n) (hn : 0 < n) (Sρ : Finset (Fin n))
    (algB : Fin n → PMF (Fin n)) (hnbB : IsGeneralNeighborDist G Sρ G.loc algB) :
    IsGeneralNeighborDist G Sρ id (appA2Step G hn algB) := by
  refine ⟨fun x s hs ↦ hnbB.1 _ s hs, fun x s hs u hu hne ↦ ?_⟩
  let t := nearestServer G hn x
  have hmin := nearestServer_dist_le G hn x u
  constructor
  · rintro ⟨hxu, hus⟩
    dsimp only [id] at hxu
    have htu : G.loc t ≤ G.loc u := by
      by_contra hgt
      push Not at hgt
      rw [abs_of_nonpos (sub_nonpos.mpr hxu),
        abs_of_nonpos (sub_nonpos.mpr (le_trans hxu (le_of_lt hgt)))] at hmin
      linarith
    exact (hnbB.2 t s hs u hu hne).1 ⟨htu, hus⟩
  · rintro ⟨hsu, hux⟩
    dsimp only [id] at hux
    have hut : G.loc u ≤ G.loc t := by
      by_contra hlt
      push Not at hlt
      rw [abs_of_nonneg (sub_nonneg.mpr hux),
        abs_of_nonneg (sub_nonneg.mpr (le_trans (le_of_lt hlt) hux))] at hmin
      linarith
    exact (hnbB.2 t s hs u hu hne).2 ⟨hsu, hut⟩

/-- Appendix A.2 monotonicity preservation (`main.tex:867`): if `algB` is location-monotone on `G`,
then `appA2Step G hn algB` is location-monotone on all of `ℝ`. -/
public theorem appA2_locMonotone (G : GeneralServerConfig n) (hn : 0 < n) (Sρ : Finset (Fin n))
    (algB : Fin n → PMF (Fin n)) (hmonoB : IsLocMonotoneDist G Sρ G.loc algB) :
    IsLocMonotoneDist G Sρ id (appA2Step G hn algB) := by
  intro s hs x y hxy
  unfold appA2Step
  let tx := nearestServer G hn x
  let ty := nearestServer G hn y
  rcases hxy with ⟨hxy1, hys⟩ | ⟨hsy, hyx⟩
  · dsimp only [id] at hxy1 hys
    have htx_le_ty : G.loc tx ≤ G.loc ty := nearestServer_loc_mono G hn hxy1
    have hty_le_s : G.loc ty ≤ G.loc s := by
      by_contra hgt
      push Not at hgt
      have hmin := nearestServer_dist_le G hn y s
      rw [abs_of_nonpos (sub_nonpos.mpr hys),
        abs_of_nonpos (sub_nonpos.mpr (le_trans hys (le_of_lt hgt)))] at hmin
      linarith
    exact hmonoB s hs tx ty (Or.inl ⟨htx_le_ty, hty_le_s⟩)
  · dsimp only [id] at hsy hyx
    have hty_le_tx : G.loc ty ≤ G.loc tx := nearestServer_loc_mono G hn hyx
    have hs_le_ty : G.loc s ≤ G.loc ty := by
      by_contra hlt
      push Not at hlt
      have hmin := nearestServer_dist_le G hn y s
      rw [abs_of_nonneg (sub_nonneg.mpr hsy),
        abs_of_nonneg (sub_nonneg.mpr (le_trans (le_of_lt hlt) hsy))] at hmin
      linarith
    exact hmonoB s hs tx ty (Or.inr ⟨hs_le_ty, hty_le_tx⟩)

/-- Appendix A.2 competitive ratio theorem (`main.tex:849-865`): snapping any real request sequence
`r : Fin n → ℝ` to `r̃ i = nearestServer G hn (r i)` converts any `β`-competitive algorithm `B` for
requests at server locations into a `(2 * β + 1)`-competitive algorithm `C` for arbitrary real
request locations. -/
public theorem appA2_two_beta_plus_one_competitive (G : GeneralServerConfig n) (hn : 0 < n)
    (r : Fin n → ℝ) (ν : PMF (Fin n → Fin n)) {β : ℝ} (hβ : 0 ≤ β)
    (hcompB : ∑ σ : Fin n → Fin n, (ν σ).toReal *
        ∑ q : Fin n, |G.loc (nearestServer G hn (r q)) - G.loc (σ q)| ≤
      β * optPrefixCost G.loc (G.loc ∘ fun q ↦ nearestServer G hn (r q)) le_rfl) :
    ∑ σ : Fin n → Fin n, (ν σ).toReal * ∑ q : Fin n, |r q - G.loc (σ q)| ≤
      (2 * β + 1) * optPrefixCost G.loc r le_rfl := by
  let rTilde : Fin n → Fin n := fun q ↦ nearestServer G hn (r q)
  let optC := optPrefixCost G.loc r le_rfl
  let optB := optPrefixCost G.loc (G.loc ∘ rTilde) le_rfl
  rcases exists_optPrefixCost_eq G.loc r le_rfl with ⟨φ, hφ⟩
  -- `∑_q |r q - G.loc (rTilde q)| ≤ optC`
  have hsnap_le : ∑ q : Fin n, |r q - G.loc (rTilde q)| ≤ optC := by
    dsimp only [optC]
    rw [← hφ, injMatchCost_eq_sum]
    exact Finset.sum_le_sum fun q _ ↦ nearestServer_dist_le G hn (r q) (φ q)
  -- `optB ≤ 2 * optC` (`main.tex:851-856`)
  have hoptB_le : optB ≤ 2 * optC := by
    have hle := optPrefixCost_le G.loc (G.loc ∘ rTilde) le_rfl φ
    have htri : injMatchCost G.loc (G.loc ∘ rTilde) φ ≤
        (∑ q : Fin n, |r q - G.loc (rTilde q)|) + injMatchCost G.loc r φ := by
      rw [injMatchCost_eq_sum, injMatchCost_eq_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun q _ ↦ ?_
      dsimp only [Function.comp_apply]
      have h1 := abs_sub_le (G.loc (rTilde q)) (r q) (G.loc (φ q))
      rw [abs_sub_comm (G.loc (rTilde q)) (r q)] at h1
      exact h1
    linarith
  -- Pointwise `ON_C(σ) ≤ ON_B(σ) + optC` (`main.tex:860`)
  have hpt : ∀ σ ∈ ν.support,
      (∑ q : Fin n, |r q - G.loc (σ q)|) ≤
        (∑ q : Fin n, |G.loc (rTilde q) - G.loc (σ q)|) + optC := by
    intro σ _
    have htri : ∑ q : Fin n, |r q - G.loc (σ q)| ≤
        (∑ q : Fin n, |r q - G.loc (rTilde q)|) +
          ∑ q : Fin n, |G.loc (rTilde q) - G.loc (σ q)| := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun q _ ↦ abs_sub_le (r q) (G.loc (rTilde q)) (G.loc (σ q))
    linarith
  have hexp := pmf_exp_le_of_support ν hpt
  have hsum1 := pmf_sum_toReal_eq_one ν
  have hR : ∑ σ : Fin n → Fin n, (ν σ).toReal *
        ((∑ q : Fin n, |G.loc (rTilde q) - G.loc (σ q)|) + optC) =
      (∑ σ : Fin n → Fin n, (ν σ).toReal * ∑ q : Fin n, |G.loc (rTilde q) - G.loc (σ q)|) +
        optC := by
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum1, one_mul]
  have hmul : β * optB ≤ β * (2 * optC) := mul_le_mul_of_nonneg_left hoptB_le hβ
  linarith

end AppendixA2

/-! ### Combined End-to-End Full-Line Theorem (MDH + Scaling + Appendix A.1 + Appendix A.2) -/

section FullLine

variable {n : ℕ}

/-- Purely online, deterministic Appendix A.1 simulated request sequence (`main.tex:819-822`):
when the `(k + 1)`-st request arrives at location `y = G.loc (req t)`, map it to the `(k + 1)`-st
server at location `y` if one exists, and otherwise to the leftmost server at location `y`. Depends
only on the prefix `req 0, ..., req t`, preserves `G.loc` identically, and is injective whenever
`OPT_B = 0`. -/
public noncomputable def appA1OnlineSimSeq (G : GeneralServerConfig n) (req : Fin n → Fin n)
    (t : Fin n) : Fin n :=
  let locSet := Finset.univ.filter (fun s : Fin n ↦ G.loc s = G.loc (req t))
  let priorCount :=
    (Finset.univ.filter (fun q : Fin n ↦ q < t ∧ G.loc (req q) = G.loc (req t))).card
  if h : priorCount < locSet.card then
    locSet.orderEmbOfFin rfl ⟨priorCount, h⟩
  else
    locSet.min' ⟨req t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩

/-- `appA1OnlineSimSeq` preserves the original server location `G.loc` at every step. -/
public theorem loc_appA1OnlineSimSeq (G : GeneralServerConfig n) (req : Fin n → Fin n) (t : Fin n) :
    G.loc (appA1OnlineSimSeq G req t) = G.loc (req t) := by
  unfold appA1OnlineSimSeq
  dsimp only
  split_ifs with h
  · exact (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem _ rfl ⟨_, h⟩)).2
  · exact (Finset.mem_filter.mp (Finset.min'_mem
      (Finset.univ.filter (fun s : Fin n ↦ G.loc s = G.loc (req t))) _)).2

/-- Whenever `OPT_B = 0`, `appA1OnlineSimSeq G req` is injective (every request lands in its
`ε`-window on a distinct server). -/
public theorem appA1OnlineSimSeq_injective_of_opt_zero (G : GeneralServerConfig n)
    (req : Fin n → Fin n) (h0 : optPrefixCost G.loc (G.loc ∘ req) le_rfl = 0) :
    Function.Injective (appA1OnlineSimSeq G req) := by
  rcases exists_optPrefixCost_eq G.loc (G.loc ∘ req) le_rfl with ⟨φ, hφ⟩
  rw [h0] at hφ
  have hφ_loc : ∀ q : Fin n, G.loc (φ q) = G.loc (req q) := by
    intro q
    have hq := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ abs_nonneg _)).mp hφ q
      (Finset.mem_univ q)
    exact (sub_eq_zero.mp (abs_eq_zero.mp hq)).symm
  have hlt_card : ∀ t : Fin n,
      (Finset.univ.filter (fun q : Fin n ↦ q < t ∧ G.loc (req q) = G.loc (req t))).card <
        (Finset.univ.filter (fun s : Fin n ↦ G.loc s = G.loc (req t))).card := by
    intro t
    let P := Finset.univ.filter (fun q : Fin n ↦ q < t ∧ G.loc (req q) = G.loc (req t))
    let Q := Finset.univ.filter (fun q : Fin n ↦ q ≤ t ∧ G.loc (req q) = G.loc (req t))
    have hP_lt_Q : P.card < Q.card := by
      refine Finset.card_lt_card ⟨fun q hq ↦ ?_, fun hsub ↦ ?_⟩
      · rcases Finset.mem_filter.mp hq with ⟨_, hlt, hloc⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt hlt, hloc⟩
      · have htQ : t ∈ Q := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, rfl⟩
        exact lt_irrefl t (Finset.mem_filter.mp (hsub htQ)).2.1
    have hQ_le : Q.card ≤ (Finset.univ.filter (fun s : Fin n ↦ G.loc s = G.loc (req t))).card := by
      rw [← Finset.card_image_of_injective Q φ.injective]
      refine Finset.card_le_card fun s hs ↦ ?_
      rcases Finset.mem_image.mp hs with ⟨q, hq, rfl⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (hφ_loc q).trans (Finset.mem_filter.mp hq).2.2⟩
    exact lt_of_lt_of_le hP_lt_Q hQ_le
  intro a b hab
  have hloc_ab : G.loc (req a) = G.loc (req b) := by
    rw [← loc_appA1OnlineSimSeq G req a, ← loc_appA1OnlineSimSeq G req b, hab]
  by_contra hne
  wlog hlt : a < b generalizing a b
  · exact this hab.symm hloc_ab.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  have hca := hlt_card a
  have hcb := hlt_card b
  let locSet := Finset.univ.filter (fun s : Fin n ↦ G.loc s = G.loc (req a))
  have hlocSet_eq : Finset.univ.filter (fun s : Fin n ↦ G.loc s = G.loc (req b)) = locSet := by
    ext s; simp [locSet, hloc_ab]
  have hpa_lt_pb :
      (Finset.univ.filter (fun q : Fin n ↦ q < a ∧ G.loc (req q) = G.loc (req a))).card <
      (Finset.univ.filter (fun q : Fin n ↦ q < b ∧ G.loc (req q) = G.loc (req b))).card := by
    refine Finset.card_lt_card ⟨fun q hq ↦ ?_, fun hsub ↦ ?_⟩
    · rcases Finset.mem_filter.mp hq with ⟨_, hqa, hqloc⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans hqa hlt, hqloc.trans hloc_ab⟩
    · have ha_mem : a ∈ Finset.univ.filter
          (fun q : Fin n ↦ q < b ∧ G.loc (req q) = G.loc (req b)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hloc_ab⟩
      exact lt_irrefl a (Finset.mem_filter.mp (hsub ha_mem)).2.1
  unfold appA1OnlineSimSeq at hab
  simp only [hca, hcb, ↓reduceDIte] at hab
  have hcongr : ∀ (T₁ T₂ : Finset (Fin n)) (hT : T₁ = T₂) (i₁ : Fin T₁.card) (i₂ : Fin T₂.card),
      T₁.orderEmbOfFin rfl i₁ = T₂.orderEmbOfFin rfl i₂ → i₁.1 = i₂.1 := by
    rintro T₁ _ rfl i₁ i₂ heq
    exact congrArg Fin.val ((T₁.orderEmbOfFin rfl).injective heq)
  have heq_cnt := hcongr _ _ hlocSet_eq.symm _ _ hab
  dsimp only at heq_cnt
  omega

/-- Purely online assumption-free full-line MDH matching distribution on an arbitrary
`DistinctUnitSeparated` general server configuration `G` and arbitrary real request sequence
`r : Fin n → ℝ`: snaps each real request to `nearestServer G hn (r q)`, routes coincident
locations via `appA1OnlineSimSeq`, rescales `perturbConfig G` to unit separation, and runs MDH. -/
public noncomputable def fullLineMDHRun (G : GeneralServerConfig n) (hn : 0 < n)
    (r : Fin n → ℝ) : PMF (Fin n → Fin n) :=
  let S := perturbConfig G
  let S' := scaleConfig S (inv_pos.mpr (minGap_pos S))
  let rTilde : Fin n → Fin n := fun q ↦ nearestServer G hn (r q)
  PMF.map Prod.fst (mdhRun S' (appA1OnlineSimSeq G rTilde) le_rfl)

/-- Combined end-to-end competitiveness theorem composing `mdh_competitive`, metric scaling
(`mdh_scaled_distinct_competitive`), Appendix A.1 (`appA1_two_alpha_competitive`), and
Appendix A.2 (`appA2_two_beta_plus_one_competitive`): unconditionally $O(\log n)$-competitive
with ratio `600 * mdhConst n + 1 = 2880 * (1 + 3 * Real.log n) + 1` on arbitrary
`DistinctUnitSeparated` non-decreasing server configurations and arbitrary real request
locations. -/
public theorem fullLineMDH_competitive (G : GeneralServerConfig n) (hn : 0 < n)
    (hsep : G.DistinctUnitSeparated) (r : Fin n → ℝ) :
    ∑ σ : Fin n → Fin n, (fullLineMDHRun G hn r σ).toReal * ∑ q : Fin n, |r q - G.loc (σ q)| ≤
      (600 * mdhConst n + 1) * optPrefixCost G.loc r le_rfl := by
  let S := perturbConfig G
  let S' := scaleConfig S (inv_pos.mpr (minGap_pos S))
  let rTilde : Fin n → Fin n := fun q ↦ nearestServer G hn (r q)
  let rSim : Fin n → Fin n := appA1OnlineSimSeq G rTilde
  have hloc_sim : G.loc ∘ rSim = G.loc ∘ rTilde := funext fun q ↦ loc_appA1OnlineSimSeq G rTilde q
  have hα : (1 : ℝ) ≤ 150 * mdhConst n := by
    have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hn)
    rw [mdhConst_eq]
    linarith
  have hβ_nn : (0 : ℝ) ≤ 300 * mdhConst n := by linarith
  have hcompB : ∑ σ : Fin n → Fin n, (fullLineMDHRun G hn r σ).toReal *
        ∑ q : Fin n, |G.loc (rTilde q) - G.loc (σ q)| ≤
      (300 * mdhConst n) * optPrefixCost G.loc (G.loc ∘ rTilde) le_rfl := by
    have h2α : (300 * mdhConst n) = 2 * (150 * mdhConst n) := by ring
    rw [h2α, ← hloc_sim]
    have hrew_lhs : ∑ σ : Fin n → Fin n, (fullLineMDHRun G hn r σ).toReal *
          ∑ q : Fin n, |G.loc (rTilde q) - G.loc (σ q)| =
        ∑ σ : Fin n → Fin n, (fullLineMDHRun G hn r σ).toReal *
          ∑ q : Fin n, |G.loc (rSim q) - G.loc (σ q)| := by
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      congr 1
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [loc_appA1OnlineSimSeq G rTilde q]
    rw [hrew_lhs]
    refine appA1_two_alpha_competitive G hsep rSim (fullLineMDHRun G hn r) ?_ hα ?_ ?_
    · intro σ hσ
      unfold fullLineMDHRun at hσ
      rw [PMF.mem_support_map_iff] at hσ
      rcases hσ with ⟨⟨σ', Sι⟩, hst, rfl⟩
      exact (mem_support_mdhRun_inv S' rSim le_rfl hst).1
    · intro h0
      have h0' : optPrefixCost G.loc (G.loc ∘ rTilde) le_rfl = 0 := by rwa [← hloc_sim]
      have hinj : Function.Injective rSim :=
        appA1OnlineSimSeq_injective_of_opt_zero G rTilde h0'
      have hpure : fullLineMDHRun G hn r = PMF.pure rSim := by
        unfold fullLineMDHRun
        have hrun := mdhRun_eq_pure_of_injective S' rSim le_rfl hinj
        change PMF.map Prod.fst (mdhRun S' (reqPrefix rSim n le_rfl) le_rfl) = PMF.pure rSim
        rw [hrun, PMF.pure_map]
        rfl
      rw [hpure, pmf_sum_pure_mul]
      simp
    · unfold fullLineMDHRun
      rw [Cslib.Probability.PMF.sum_map_mul]
      exact mdh_scaled_distinct_competitive S rSim
  have hfinal := appA2_two_beta_plus_one_competitive G hn r (fullLineMDHRun G hn r) hβ_nn hcompB
  have hconst : 2 * (300 * mdhConst n) + 1 = 600 * mdhConst n + 1 := by ring
  rwa [hconst] at hfinal

end FullLine

/-! ### Appendix B: Proof that Doubled Harmonic is Not Monotone (`sec:DHNotMimickable`) -/

section AppendixB

variable {n : ℕ}

/-- Monotone optimal matching map from `Sι` to `Sρ` of equal cardinality (mapping the `k`-th
smallest imaginary server to the `k`-th smallest real server; optimal on the line by
`optPermCost_eq_sum_of_monotone`). -/
public noncomputable def dhCorrectiveMap (Sρ Sι : Finset (Fin n)) (hcard : Sρ.card = Sι.card)
    (s : Fin n) : Fin n :=
  if hs : s ∈ Sι then
    Sρ.orderEmbOfFin (by rfl)
      (Fin.cast hcard.symm ((Sι.orderIsoOfFin rfl).symm ⟨s, hs⟩))
  else s

/-- Single-step assignment distribution of **Doubled Harmonic (DH)** (`def:dh` &
`def:adjustment-op`, `main.tex:218-276`):
* On a **triggering** request `r`, sets `Z_next = estimateZ (OPT(hist, r))`, simulates Harmonic at
  `Z_next` on `hist` to sample a fresh imaginary available set `Sι'`, performs the imaginary move
  `harmonicStep S Z_next Sι' r`, and applies the optimal monotone corrective map `Sι' → Sρ`.
* On a **non-triggering** request `r`, performs `harmonicStep S Z Sι r` followed by the optimal
  monotone corrective map `Sι → Sρ`. -/
public noncomputable def dhAssignStep (S : ServerConfig n) (Z : ℝ) {t : ℕ}
    (hist : Fin t → Fin n) (ht : t < n) (Sρ Sι : Finset (Fin n)) (hcard : Sρ.card = Sι.card)
    (r : Fin n) : PMF (Fin n) := by
  classical
  exact if IsTriggerPoint S Z hist ht r then
    let Znext := estimateZ (optPrefixCost S.loc (S.loc ∘ histSnoc hist r) ht)
    (harmonicRun S Znext hist).bind fun μ ↦
      let Sι' := Finset.univ \ Finset.univ.image μ
      if hcard' : Sρ.card = Sι'.card then
        (harmonicStep S Znext Sι' r).map (dhCorrectiveMap Sρ Sι' hcard')
      else
        harmonicStep S Znext Sρ r
  else
    (harmonicStep S Z Sι r).map (dhCorrectiveMap Sρ Sι hcard)

/-- Concrete 4-server configuration of Appendix B (`fig:DH-mono-violation`, `main.tex:874-890`):
`s_1 = 0, s_2 = 4, s_3 = 11, s_4 = 31` (adjacent distances `4, 7, 20`). -/
@[expose] public def dhExS : ServerConfig 4 where
  loc := ![0, 4, 11, 31]
  strictMono := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all <;> norm_num

/-- `dhExS` is unit-separated (adjacent distances `4, 7, 20 ≥ 1`). -/
public theorem dhExS_unitSeparated : dhExS.UnitSeparated := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [dhExS] <;> norm_num

/-- Optimal prefix cost on `dhExS` for `[s_2, s_2, s_1]` is `7`. -/
private theorem dhExS_opt_r3_eq_0 :
    optPrefixCost dhExS.loc (dhExS.loc ∘ histSnoc (![1, 1] : Fin 2 → Fin 4) 0) (by decide : 2 < 4) =
      7 := by
  let req0 : Fin 3 → Fin 4 := histSnoc (![1, 1] : Fin 2 → Fin 4) 0
  have h0 : req0 0 = 1 := histSnoc_castSucc _ _ 0
  have h1 : req0 1 = 1 := histSnoc_castSucc _ _ 1
  have h2 : req0 2 = 0 := histSnoc_last _ _
  apply le_antisymm
  · let φ : Fin 3 ↪ Fin 4 := ⟨![1, 2, 0], by decide⟩
    refine le_trans (optPrefixCost_le dhExS.loc (dhExS.loc ∘ req0) (by decide) φ) ?_
    rw [injMatchCost_eq_sum, Fin.sum_univ_three]
    dsimp only [Function.comp_apply]
    rw [h0, h1, h2]
    norm_num [dhExS, φ]
  · rcases exists_optPrefixCost_eq dhExS.loc (dhExS.loc ∘ req0) (by decide) with ⟨φ, hφ⟩
    rw [← hφ, injMatchCost_eq_sum, Fin.sum_univ_three]
    dsimp only [Function.comp_apply]
    rw [h0, h1, h2]
    have h01 : φ 0 ≠ φ 1 := fun h ↦ by have := φ.injective h; omega
    have h02 : φ 0 ≠ φ 2 := fun h ↦ by have := φ.injective h; omega
    have h12 : φ 1 ≠ φ 2 := fun h ↦ by have := φ.injective h; omega
    generalize ha : φ 0 = a at h01 h02 ⊢
    generalize hb : φ 1 = b at h01 h12 ⊢
    generalize hc : φ 2 = c at h02 h12 ⊢
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      first | exact absurd rfl h01 | exact absurd rfl h02 | exact absurd rfl h12 |
        norm_num [dhExS]

/-- Optimal prefix cost on `dhExS` for `[s_2, s_2, s_2]` is `11`. -/
private theorem dhExS_opt_r3_eq_1 :
    optPrefixCost dhExS.loc (dhExS.loc ∘ histSnoc (![1, 1] : Fin 2 → Fin 4) 1) (by decide : 2 < 4) =
      11 := by
  let req1 : Fin 3 → Fin 4 := histSnoc (![1, 1] : Fin 2 → Fin 4) 1
  have h0 : req1 0 = 1 := histSnoc_castSucc _ _ 0
  have h1 : req1 1 = 1 := histSnoc_castSucc _ _ 1
  have h2 : req1 2 = 1 := histSnoc_last _ _
  apply le_antisymm
  · let φ : Fin 3 ↪ Fin 4 := ⟨![0, 1, 2], by decide⟩
    refine le_trans (optPrefixCost_le dhExS.loc (dhExS.loc ∘ req1) (by decide) φ) ?_
    rw [injMatchCost_eq_sum, Fin.sum_univ_three]
    dsimp only [Function.comp_apply]
    rw [h0, h1, h2]
    norm_num [dhExS, φ]
  · rcases exists_optPrefixCost_eq dhExS.loc (dhExS.loc ∘ req1) (by decide) with ⟨φ, hφ⟩
    rw [← hφ, injMatchCost_eq_sum, Fin.sum_univ_three]
    dsimp only [Function.comp_apply]
    rw [h0, h1, h2]
    have h01 : φ 0 ≠ φ 1 := fun h ↦ by have := φ.injective h; omega
    have h02 : φ 0 ≠ φ 2 := fun h ↦ by have := φ.injective h; omega
    have h12 : φ 1 ≠ φ 2 := fun h ↦ by have := φ.injective h; omega
    generalize ha : φ 0 = a at h01 h02 ⊢
    generalize hb : φ 1 = b at h01 h12 ⊢
    generalize hc : φ 2 = c at h02 h12 ⊢
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      first | exact absurd rfl h01 | exact absurd rfl h02 | exact absurd rfl h12 |
        norm_num [dhExS]

/-- **Appendix B (`sec:DHNotMimickable`, `main.tex:869-899`)**: Doubled Harmonic is **not**
monotone. On `dhExS = (0, 4, 11, 31)` after requests `r_1 = r_2 = s_2` with `Z = 10` and
`Sρ = Sι = {s_3, s_4}`:
* For `r_3 = s_1` (`OPT = 7 < 10`, non-triggering), DH assigns `r_3` to `s_3` with probability `1`.
* For `r_3 = s_2` (`OPT = 11 ≥ 10`, triggering `Z = 100`), `Z / n^2 = 25 / 4 = 6.25`, so the
  simulated adjustment places `r_2 ↦ s_3` with probability `25 / 53` and then the imaginary move
  places `r_3 ↦ s_4` with probability `25 / 133`, giving
  `Pr[r_3 = s_2 → s_4] ≥ 625 / 7049 > 0` and hence
  `Pr[r_3 = s_2 → s_3] ≤ 1 - 625 / 7049 < 1 = Pr[r_3 = s_1 → s_3]`,
  violating `IsMonotoneDist` as `r_3` moves from `s_1 = 0` closer to `s_3 = 11` at `s_2 = 4`. -/
public theorem dh_not_monotone :
    let Sρ : Finset (Fin 4) := {2, 3}
    let hist : Fin 2 → Fin 4 := ![1, 1]
    let alg := dhAssignStep dhExS 10 hist (by decide : 2 < 4) Sρ Sρ rfl
    (alg 0 2).toReal = 1 ∧
    (625 / 7049 : ℝ) ≤ (alg 1 3).toReal ∧
    (alg 1 2).toReal < (alg 0 2).toReal ∧
    ¬ IsMonotoneDist dhExS Sρ dhExS.loc alg := by
  intro Sρ hist alg
  -- Part 1: `r_3 = 0` is non-triggering (`OPT = 7 < 10`) and maps deterministically to `2`
  have hnt0 : ¬ IsTriggerPoint dhExS 10 hist (by decide : 2 < 4) 0 := by
    rw [isTriggerPoint_iff, dhExS_opt_r3_eq_0]
    norm_num
  have h0_val : (alg 0 2).toReal = 1 := by
    have hstep : alg 0 = (harmonicStep dhExS 10 Sρ 0).map (dhCorrectiveMap Sρ Sρ rfl) := by
      unfold alg dhAssignStep
      simp only [hnt0, ↓reduceIte]
    have h0not : (0 : Fin 4) ∉ Sρ := by decide
    have hL0 : leftNeighbor Sρ 0 = none := leftNeighbor_eq_none_iff.mpr (by decide)
    have hR0 : rightNeighbor Sρ 0 = some 2 := rightNeighbor_eq_some_iff.mpr (by decide)
    have hcorr2 : dhCorrectiveMap Sρ Sρ rfl 2 = 2 := by
      unfold dhCorrectiveMap
      have h2 : (2 : Fin 4) ∈ Sρ := by decide
      simp only [h2, ↓reduceDIte]
      have hcast : Fin.cast rfl ((Sρ.orderIsoOfFin rfl).symm ⟨2, h2⟩) =
          (Sρ.orderIsoOfFin rfl).symm ⟨2, h2⟩ := rfl
      rw [hcast]
      have hsub := (Sρ.orderIsoOfFin rfl).apply_symm_apply ⟨2, h2⟩
      exact congrArg Subtype.val hsub
    rw [hstep, harmonicStep_of_left_none dhExS 10 h0not hL0 hR0, PMF.pure_map, hcorr2,
      PMF.pure_apply_self, ENNReal.toReal_one]
  -- Part 2: `r_3 = 1` triggers `Z_next = 100`
  have htrig1 : IsTriggerPoint dhExS 10 hist (by decide : 2 < 4) 1 := by
    rw [isTriggerPoint_iff, dhExS_opt_r3_eq_1]
    norm_num
  have hZnext : estimateZ (optPrefixCost dhExS.loc (dhExS.loc ∘ histSnoc hist 1)
      (by decide : 2 < 4)) = 100 := by
    rw [dhExS_opt_r3_eq_1, estimateZ_eq_pow]
    have hexp : estimateExp 11 = 2 := by
      apply le_antisymm
      · by_contra hgt
        have h100 := pow_ten_le_of_lt_estimateExp (not_le.mp hgt)
        norm_num at h100
      · by_contra hlt
        have h1 : estimateExp 11 ≤ 1 := by omega
        have hlt_pow := lt_estimateZ 11
        rw [estimateZ_eq_pow] at hlt_pow
        have hpow : (10 : ℝ) ^ estimateExp 11 ≤ (10 : ℝ) ^ 1 :=
          pow_le_pow_right₀ (by norm_num) h1
        norm_num at hpow
        linarith
    rw [hexp]; norm_num
  -- Exact pseudo-distances on `dhExS` at `Z = 100` (`Z / 4^2 = 25 / 4 = 6.25`)
  have hadj0 : adjPseudoDist dhExS 100 0 = ENNReal.ofReal (25 / 4) := by
    rw [adjPseudoDist_eq_of_lt dhExS 100 (by decide) (by norm_num [dhExS])]
    norm_num [dhExS]
  have hadj1 : adjPseudoDist dhExS 100 1 = ENNReal.ofReal 7 := by
    rw [adjPseudoDist_eq_of_lt dhExS 100 (by decide) (by norm_num [dhExS])]
    norm_num [dhExS]
  have hadj2 : adjPseudoDist dhExS 100 2 = ENNReal.ofReal 20 := by
    rw [adjPseudoDist_eq_of_lt dhExS 100 (by decide) (by norm_num [dhExS])]
    norm_num [dhExS]
  have hpd01 : pseudoDist dhExS 100 0 1 = ENNReal.ofReal (25 / 4) := by
    rw [pseudoDist_of_le dhExS 100 (by decide : (0 : Fin 4) ≤ 1)]
    have hIco : Finset.Ico (0 : Fin 4).1 (1 : Fin 4).1 = {0} := by decide
    rw [hIco, Finset.sum_singleton, hadj0]
  have hpd12 : pseudoDist dhExS 100 1 2 = ENNReal.ofReal 7 := by
    rw [pseudoDist_of_le dhExS 100 (by decide : (1 : Fin 4) ≤ 2)]
    have hIco : Finset.Ico (1 : Fin 4).1 (2 : Fin 4).1 = {1} := by decide
    rw [hIco, Finset.sum_singleton, hadj1]
  have hpd13 : pseudoDist dhExS 100 1 3 = ENNReal.ofReal 27 := by
    rw [pseudoDist_of_le dhExS 100 (by decide : (1 : Fin 4) ≤ 3)]
    have hIco : Finset.Ico (1 : Fin 4).1 (3 : Fin 4).1 = {1, 2} := by decide
    rw [hIco, Finset.sum_pair (by decide), hadj1, hadj2,
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  -- Lower bound `alg 1 3` by the single simulated trajectory `μ* = ![1, 2]` (giving `Sι' = {0, 3}`)
  let μStar : Fin 2 → Fin 4 := ![1, 2]
  have hμStar_prob : (harmonicRun dhExS 100 hist μStar).toReal = 25 / 53 := by
    let h1 : Fin 1 → Fin 4 := fun q ↦ hist q.castSucc
    have hrun1 : harmonicRun dhExS 100 h1 = PMF.pure ![1] := by
      rw [harmonicRun_succ]
      have h0 : harmonicRun dhExS 100 (fun q : Fin 0 ↦ h1 q.castSucc) = PMF.pure Fin.elim0 :=
        harmonicRun_zero dhExS 100 _
      rw [h0, PMF.pure_bind]
      have hmem1 : h1 (Fin.last 0) ∈ Finset.univ \ Finset.univ.image (Fin.elim0 : Fin 0 → Fin 4) :=
        by simp
      rw [harmonicStep_of_mem dhExS 100 hmem1, PMF.pure_map]
      congr 1; funext q; fin_cases q; rfl
    rw [harmonicRun_succ]
    change ((harmonicRun dhExS 100 h1).bind _ μStar).toReal = 25 / 53
    rw [hrun1, PMF.pure_bind]
    let S1 : Finset (Fin 4) := Finset.univ \ Finset.univ.image (![1] : Fin 1 → Fin 4)
    have hS1_eq : S1 = {0, 2, 3} := by decide
    have h1not : (1 : Fin 4) ∉ S1 := by rw [hS1_eq]; decide
    have hL1 : leftNeighbor S1 1 = some 0 := leftNeighbor_eq_some_iff.mpr (by rw [hS1_eq]; decide)
    have hR1 : rightNeighbor S1 1 = some 2 := rightNeighbor_eq_some_iff.mpr (by rw [hS1_eq]; decide)
    have hlast : hist (Fin.last 1) = 1 := rfl
    have hstep1 : harmonicStep dhExS 100 S1 (hist (Fin.last 1)) =
        twoPointPMF (0 : Fin 4) 2 (harmonicRightProb (pseudoDist dhExS 100 0 1)
          (pseudoDist dhExS 100 1 2)) := by
      rw [hlast]
      exact harmonicStep_of_neighbors dhExS 100 h1not hL1 hR1
    have hp1 : harmonicRightProb (pseudoDist dhExS 100 0 1) (pseudoDist dhExS 100 1 2) =
        25 / 53 := by
      rw [hpd01, hpd12, harmonicRightProb_eq_div (ENNReal.ofReal_pos.mpr (by norm_num))
        ENNReal.ofReal_ne_top (ENNReal.ofReal_pos.mpr (by norm_num)) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
      norm_num
    rw [show harmonicStep dhExS 100 (Finset.univ \ Finset.univ.image (![1] : Fin 1 → Fin 4))
        (hist (Fin.last 1)) = twoPointPMF (0 : Fin 4) 2 (25 / 53) from hp1 ▸ hstep1]
    rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (2 : Fin 4)]
    · have hsnoc : μStar = Fin.snoc (α := fun _ ↦ Fin 4) ![1] 2 := by
        funext q; fin_cases q <;> rfl
      simp only [hsnoc, ↓reduceIte]
      exact twoPointPMF_apply_right (by decide : (0 : Fin 4) ≠ 2) (by norm_num) (by norm_num)
    · intro b _ hb
      have hne : μStar ≠ Fin.snoc (α := fun _ ↦ Fin 4) ![1] b := fun heq ↦
        hb (by simpa [μStar] using (congrFun heq (Fin.last 1)).symm)
      simp only [hne, ↓reduceIte]
    · intro h; exact (h (Finset.mem_univ (2 : Fin 4))).elim
  -- In branch `μStar = ![1, 2]`, `Sι' = {0, 3}`, and `harmonicStep` goes to `3` with prob
  -- `25 / 133`, which `dhCorrectiveMap Sρ Sι'` maps to `3`!
  let Sι' : Finset (Fin 4) := Finset.univ \ Finset.univ.image μStar
  have hSι'_eq : Sι' = {0, 3} := by decide
  have hcard' : Sρ.card = Sι'.card := by rw [hSι'_eq]; decide
  have hcorr3 : dhCorrectiveMap Sρ Sι' hcard' 3 = 3 := by
    unfold dhCorrectiveMap
    have h3 : (3 : Fin 4) ∈ Sι' := by rw [hSι'_eq]; decide
    simp only [h3, ↓reduceDIte]
    have hmax : (Sι'.orderIsoOfFin rfl).symm ⟨3, h3⟩ = ⟨1, by rw [hSι'_eq]; decide⟩ := by
      apply (Sι'.orderIsoOfFin rfl).injective
      rw [(Sι'.orderIsoOfFin rfl).apply_symm_apply]
      ext
      have hlt : Sι'.orderEmbOfFin rfl ⟨0, by rw [hSι'_eq]; decide⟩ <
          Sι'.orderEmbOfFin rfl ⟨1, by rw [hSι'_eq]; decide⟩ :=
        (Sι'.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (by decide))
      have hm0 : Sι'.orderEmbOfFin rfl ⟨0, by rw [hSι'_eq]; decide⟩ ∈ ({0, 3} : Finset (Fin 4)) :=
        (Finset.ext_iff.mp hSι'_eq _).mp
          (Finset.orderEmbOfFin_mem Sι' rfl ⟨0, by rw [hSι'_eq]; decide⟩)
      have hm1 : Sι'.orderEmbOfFin rfl ⟨1, by rw [hSι'_eq]; decide⟩ ∈ ({0, 3} : Finset (Fin 4)) :=
        (Finset.ext_iff.mp hSι'_eq _).mp
          (Finset.orderEmbOfFin_mem Sι' rfl ⟨1, by rw [hSι'_eq]; decide⟩)
      simp only [Finset.coe_orderIsoOfFin_apply]
      revert hm0 hm1 hlt
      generalize Sι'.orderEmbOfFin rfl ⟨0, _⟩ = a
      generalize Sι'.orderEmbOfFin rfl ⟨1, _⟩ = b
      fin_cases a <;> fin_cases b <;> decide
    have hcast : Fin.cast hcard'.symm ((Sι'.orderIsoOfFin rfl).symm ⟨3, h3⟩) = ⟨1, by decide⟩ := by
      rw [hmax]; rfl
    rw [hcast]
    have hlt := (Sρ.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (by decide) :
      (⟨0, by decide⟩ : Fin Sρ.card) < ⟨1, by decide⟩)
    have hm0 := Finset.orderEmbOfFin_mem Sρ rfl ⟨0, by decide⟩
    have hm1 := Finset.orderEmbOfFin_mem Sρ rfl ⟨1, by decide⟩
    revert hm0 hm1 hlt
    generalize Sρ.orderEmbOfFin rfl ⟨0, by decide⟩ = a
    generalize Sρ.orderEmbOfFin rfl ⟨1, by decide⟩ = b
    fin_cases a <;> fin_cases b <;> decide
  have hstep2_prob : (((harmonicStep dhExS 100 Sι' 1).map
      (dhCorrectiveMap Sρ Sι' hcard')) 3).toReal ≥ 25 / 133 := by
    have h1not : (1 : Fin 4) ∉ Sι' := by rw [hSι'_eq]; decide
    have hL : leftNeighbor Sι' 1 = some 0 := leftNeighbor_eq_some_iff.mpr (by rw [hSι'_eq]; decide)
    have hR : rightNeighbor Sι' 1 = some 3 :=
      rightNeighbor_eq_some_iff.mpr (by rw [hSι'_eq]; decide)
    rw [harmonicStep_of_neighbors dhExS 100 h1not hL hR, PMF.map_apply]
    have hp2 : harmonicRightProb (pseudoDist dhExS 100 0 1) (pseudoDist dhExS 100 1 3) =
        25 / 133 := by
      rw [hpd01, hpd13, harmonicRightProb_eq_div (ENNReal.ofReal_pos.mpr (by norm_num))
        ENNReal.ofReal_ne_top (ENNReal.ofReal_pos.mpr (by norm_num)) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
      norm_num
    rw [hp2, tsum_fintype]
    have hle : (if (3 : Fin 4) = dhCorrectiveMap Sρ Sι' hcard' 3 then
          twoPointPMF (0 : Fin 4) 3 (25 / 133) 3 else 0) ≤
        ∑ a : Fin 4, if (3 : Fin 4) = dhCorrectiveMap Sρ Sι' hcard' a then
          twoPointPMF (0 : Fin 4) 3 (25 / 133) a else 0 :=
      Finset.single_le_sum (f := fun a : Fin 4 ↦ if (3 : Fin 4) = dhCorrectiveMap Sρ Sι' hcard' a
        then twoPointPMF (0 : Fin 4) 3 (25 / 133) a else 0)
        (fun _ _ ↦ bot_le) (Finset.mem_univ (3 : Fin 4))
    simp only [hcorr3, ↓reduceIte] at hle
    have hfin : (∑ a : Fin 4, if (3 : Fin 4) = dhCorrectiveMap Sρ Sι' hcard' a then
        twoPointPMF (0 : Fin 4) 3 (25 / 133) a else 0) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
      have hts1 : ∑ a : Fin 4, twoPointPMF (0 : Fin 4) 3 (25 / 133) a = 1 := by
        have h := PMF.tsum_coe (twoPointPMF (0 : Fin 4) 3 (25 / 133))
        rwa [tsum_fintype] at h
      calc ∑ a : Fin 4, (if (3 : Fin 4) = dhCorrectiveMap Sρ Sι' hcard' a then
              twoPointPMF (0 : Fin 4) 3 (25 / 133) a else 0)
          ≤ ∑ a : Fin 4, twoPointPMF (0 : Fin 4) 3 (25 / 133) a :=
            Finset.sum_le_sum fun a _ ↦ by split_ifs <;> simp
        _ = 1 := hts1
    have htr := ENNReal.toReal_mono hfin hle
    have hval := twoPointPMF_apply_right (by decide : (0 : Fin 4) ≠ 3)
      (by norm_num : (0 : ℝ) ≤ 25 / 133) (by norm_num : (25 / 133 : ℝ) ≤ 1)
    rw [hval] at htr
    convert htr using 2
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs <;> rfl
  -- Combine into `(alg 1 3).toReal ≥ (25 / 53) * (25 / 133) = 625 / 7049`
  have h1_3_ge : (625 / 7049 : ℝ) ≤ (alg 1 3).toReal := by
    have hbind : alg 1 = (harmonicRun dhExS 100 hist).bind fun μ ↦
        let Sιμ := Finset.univ \ Finset.univ.image μ
        if hcardμ : Sρ.card = Sιμ.card then
          (harmonicStep dhExS 100 Sιμ 1).map (dhCorrectiveMap Sρ Sιμ hcardμ)
        else
          harmonicStep dhExS 100 Sρ 1 := by
      unfold alg dhAssignStep
      simp only [htrig1, ↓reduceIte, hZnext]
    rw [hbind, PMF.bind_apply, tsum_fintype]
    let fTerm : (Fin 2 → Fin 4) → ℝ≥0∞ := fun μ ↦
      harmonicRun dhExS 100 hist μ *
        ((let Sιμ := Finset.univ \ Finset.univ.image μ
          if hcardμ : Sρ.card = Sιμ.card then
            (harmonicStep dhExS 100 Sιμ 1).map (dhCorrectiveMap Sρ Sιμ hcardμ)
          else harmonicStep dhExS 100 Sρ 1) 3)
    have hterm : harmonicRun dhExS 100 hist μStar *
          (((harmonicStep dhExS 100 Sι' 1).map (dhCorrectiveMap Sρ Sι' hcard')) 3) ≤
        ∑ μ : Fin 2 → Fin 4, fTerm μ := by
      have hsingle := Finset.single_le_sum (f := fTerm) (fun _ _ ↦ bot_le) (Finset.mem_univ μStar)
      simpa only [fTerm, Sι', hcard', ↓reduceDIte] using hsingle
    have hfin : (∑ μ : Fin 2 → Fin 4, fTerm μ) ≠ ⊤ := by
      have hle1 : (alg 1 3) ≤ 1 := PMF.coe_le_one _ _
      rw [hbind, PMF.bind_apply, tsum_fintype] at hle1
      exact ne_top_of_le_ne_top ENNReal.one_ne_top hle1
    have htr := ENNReal.toReal_mono hfin hterm
    rw [ENNReal.toReal_mul, hμStar_prob] at htr
    change (625 / 7049 : ℝ) ≤ (∑ μ : Fin 2 → Fin 4, fTerm μ).toReal
    nlinarith
  -- Since `(alg 1 2).toReal + (alg 1 3).toReal ≤ 1`, `(alg 1 2).toReal < 1 = (alg 0 2).toReal`
  have h1_2_lt : (alg 1 2).toReal < (alg 0 2).toReal := by
    have hsum1 := pmf_sum_toReal_eq_one (alg 1)
    have hle1 : (alg 1 2).toReal + (alg 1 3).toReal ≤ 1 := by
      rw [← hsum1]
      have hpair : ({2, 3} : Finset (Fin 4)) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun a : Fin 4 ↦ (alg 1 a).toReal)
        hpair (fun _ _ _ ↦ ENNReal.toReal_nonneg)
      rwa [Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3)] at hle
    linarith
  refine ⟨h0_val, h1_3_ge, h1_2_lt, ?_⟩
  intro hmono
  have hle := hmono 2 (by decide) 0 1 (Or.inl ⟨by norm_num [dhExS], by norm_num [dhExS]⟩)
  linarith

end AppendixB

/-! ### Concrete Non-Degenerate Joint Non-Vacuity Witness -/

section NonVacuity

/-- Concrete non-degenerate joint non-vacuity witness for the main theorems (`thm:mdh-monotone`,
`mdh_is_posted_price_mimickable`, and `thm:mdh-competitive`) on the 4-server unit-separated
configuration `dhExS = (0, 4, 11, 31)` with non-injective request sequence `req = ![1, 1, 1, 2]`
(strictly positive optimal matching cost `OPT ≥ 11 > 0`), showing that all hypotheses hold
simultaneously on an intended-domain instance. -/
public theorem mdh_non_vacuity_witness :
    ∃ (S : ServerConfig 4) (req : Fin 4 → Fin 4) (Sρ Sι : Finset (Fin 4)),
      S.UnitSeparated ∧
      0 < optPrefixCost S.loc (S.loc ∘ req) le_rfl ∧
      Sρ.Nonempty ∧ Sρ.card = Sι.card ∧
      IsNeighborDist S Sρ S.loc (mdhAssignPMF S 10 ![1, 1] (by decide) Sρ Sι) ∧
      IsMonotoneDist S Sρ S.loc (mdhAssignPMF S 10 ![1, 1] (by decide) Sρ Sι) ∧
      IsPostedPriceMimickable S Sρ (mdhAssignPMF S 10 ![1, 1] (by decide) Sρ Sι) ∧
      mdhTotalExpectedCost S req ≤
        150 * mdhConst 4 * optPrefixCost S.loc (S.loc ∘ req) le_rfl := by
  let req : Fin 4 → Fin 4 := ![1, 1, 1, 2]
  have hnot_inj : ¬ Function.Injective req := fun hinj ↦ by
    have h01 : (0 : Fin 4) = 1 := hinj (by decide : req 0 = req 1)
    exact absurd h01 (by decide)
  have hopt_pos : 0 < optPrefixCost dhExS.loc (dhExS.loc ∘ req) le_rfl :=
    lt_of_lt_of_le zero_lt_one
      (one_le_optPrefixCost_of_not_injective dhExS_unitSeparated req le_rfl hnot_inj)
  let Sρ : Finset (Fin 4) := {2, 3}
  have hSρ : Sρ.Nonempty := ⟨2, by decide⟩
  exact ⟨dhExS, req, Sρ, Sρ, dhExS_unitSeparated, hopt_pos, hSρ, rfl,
    mdhAssignPMF_isNeighborDist dhExS 10 ![1, 1] (by decide) hSρ,
    mdh_is_monotone dhExS (by norm_num : (0 : ℝ) < 10) ![1, 1] (by decide) hSρ rfl,
    mdh_is_posted_price_mimickable dhExS (by norm_num : (0 : ℝ) < 10) ![1, 1] (by decide) hSρ rfl,
    mdh_competitive dhExS dhExS_unitSeparated req⟩

end NonVacuity

end Papers.arxiv_2310_12394

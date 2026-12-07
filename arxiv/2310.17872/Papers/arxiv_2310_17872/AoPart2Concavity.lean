module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liangxin Qian, Jun Zhao, "User Association
   and Resource Allocation in Large Language Model Based Mobile Edge Computing System over 6G
   Wireless Communications", arXiv:2310.17872 (v3), https://arxiv.org/abs/2310.17872v3. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.QuadraticTransform
public import Papers.arxiv_2310_17872.SystemModel
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Alternating Optimization Part 2: Joint Concavity and Feasible Set Convexity

This module formalizes the convexity and concavity foundations of Section II and Section III-B
of `arXiv:2310.17872v3` (Qian and Zhao, 2023). Holding the discrete
user-server associations `x` and local adapter offloading ratios `φ` fixed, it proves:

1. Joint concavity of the user service score `v_{n,m}` in `(p_{n,m}, F_{n,m}, b_{n,m})` on the
   full nonnegative orthant and on the positive orthant.
2. Joint concavity of the uplink and downlink Shannon transmission rates `r_{n,m}` and `r_{m,n}`
   on the positive bandwidth-power domain.
3. Convexity of the per-pair training and transmission delay `pairDelay` and of the continuous
   resource feasible set `IsFeasibleAoPart2` of Problem (`\ref{prob8}`) / Problem (`\ref{prob9}`).
4. Joint concavity of the additive concave block `ℱ(b, p_s, f_u, f_s, T)` on the positive
   continuous resource domain under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2310_17872.serviceScoreOfTriple`,
  `Papers.arxiv_2310_17872.serviceScore_eq_serviceScoreOfTriple`,
  `Papers.arxiv_2310_17872.concaveOn_serviceScore_nonneg`,
  `Papers.arxiv_2310_17872.concaveOn_serviceScore`.
- `Papers.arxiv_2310_17872.uplinkRateOfPair`,
  `Papers.arxiv_2310_17872.uplinkRate_eq_uplinkRateOfPair`,
  `Papers.arxiv_2310_17872.downlinkRateOfPair`,
  `Papers.arxiv_2310_17872.downlinkRate_eq_downlinkRateOfPair`,
  `Papers.arxiv_2310_17872.concaveOn_uplinkRate`,
  `Papers.arxiv_2310_17872.concaveOn_downlinkRate`.
- `Papers.arxiv_2310_17872.ResourceVars`, `Papers.arxiv_2310_17872.mkAllocation`,
  `Papers.arxiv_2310_17872.resourceVarsOf`, `Papers.arxiv_2310_17872.PositiveResourceDomain`,
  `Papers.arxiv_2310_17872.convex_positiveResourceDomain`,
  `Papers.arxiv_2310_17872.IsFeasibleAoPart2`,
  `Papers.arxiv_2310_17872.convexOn_pairDelay`,
  `Papers.arxiv_2310_17872.convex_isFeasibleAoPart2`,
  `Papers.arxiv_2310_17872.mem_isFeasibleAoPart2_of_isFeasiblePositiveRates`.
- `Papers.arxiv_2310_17872.aoPart2ConcavePart`,
  `Papers.arxiv_2310_17872.concaveOn_aoPart2ConcavePart`.

## Source correspondence

- Section II transmission rates (`main.tex` lines 210, 221) and user service score
  eq. (`\ref{trustvalue}`) (`main.tex` lines 225–229).
- Section III-B, additive concave part `ℱ` (`main.tex` lines 328–330),
  and continuous resource constraints of Problems (`\ref{prob8}`)–(`\ref{prob9}`)
  (`main.tex` lines 331–346) in `main.tex` (`arXiv:2310.17872v3`).
-/

public section

namespace Papers.arxiv_2310_17872

/-! ### Joint Concavity of Service Score and Transmission Rates -/

/-- Service score `v_{n,m}` viewed as a function of `(p_{n,m}, F_{n,m}, b_{n,m})`. -/
noncomputable def serviceScoreOfTriple {N M : ℕ} (P : SystemParams N M) (m : Fin M)
    (q : ℝ × ℝ × ℝ) : ℝ :=
  P.scoreScale * Real.log (1 + P.scoreNorm *
    (q.1 / P.serverMaxPower m + q.2.1 / P.serverMaxFreq m + q.2.2 / P.maxBandwidth))

/-- Unapplied definitional equation for `serviceScoreOfTriple`. -/
lemma serviceScoreOfTriple_def {N M : ℕ} (P : SystemParams N M) (m : Fin M) :
    serviceScoreOfTriple P m = fun q : ℝ × ℝ × ℝ ↦
      P.scoreScale * Real.log (1 + P.scoreNorm *
        (q.1 / P.serverMaxPower m + q.2.1 / P.serverMaxFreq m + q.2.2 / P.maxBandwidth)) := by
  rfl

/-- Evaluation lemma for `serviceScoreOfTriple`. -/
@[simp] lemma serviceScoreOfTriple_apply {N M : ℕ} (P : SystemParams N M) (m : Fin M)
    (q : ℝ × ℝ × ℝ) :
    serviceScoreOfTriple P m q = P.scoreScale * Real.log (1 + P.scoreNorm *
      (q.1 / P.serverMaxPower m + q.2.1 / P.serverMaxFreq m + q.2.2 / P.maxBandwidth)) := by
  rfl

/-- `serviceScore P a n m` equals `serviceScoreOfTriple` evaluated at
`(a.serverPower n m, a.serverFreq n m, a.bandwidth n m)`. -/
theorem serviceScore_eq_serviceScoreOfTriple {N M : ℕ} (P : SystemParams N M)
    (a : Allocation N M) (n : Fin N) (m : Fin M) :
    serviceScore P a n m =
      serviceScoreOfTriple P m (a.serverPower n m, a.serverFreq n m, a.bandwidth n m) := by
  rw [serviceScore_apply, serviceScoreOfTriple_apply]

private noncomputable def serviceScoreLinear {N M : ℕ} (P : SystemParams N M) (m : Fin M) :
    (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ where
  toFun q := P.scoreNorm *
    (q.1 / P.serverMaxPower m + q.2.1 / P.serverMaxFreq m + q.2.2 / P.maxBandwidth)
  map_add' q₁ q₂ := by simp only [Prod.fst_add, Prod.snd_add]; ring
  map_smul' c q := by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring

/-- Joint concavity of `serviceScore` in `(p_{n,m}, F_{n,m}, b_{n,m})` on the full nonnegative
orthant. -/
theorem concaveOn_serviceScore_nonneg {N M : ℕ} {P : SystemParams N M} (hP : P.Valid) (m : Fin M) :
    ConcaveOn ℝ {q : ℝ × ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2.1 ∧ 0 ≤ q.2.2}
      (serviceScoreOfTriple P m) := by
  obtain ⟨_, hbmax, _, hpsmax, _, hfsmax, _, _, _, _, _, _, _, _, _, _, hϖ₁, hϖ₂, _, _⟩ := hP
  have hps0 := hpsmax m
  have hfs0 := hfsmax m
  have hlog := Optimization.concaveOn_log_one_add_affine (le_of_lt hϖ₁) (serviceScoreLinear P m)
  have hsub : {q : ℝ × ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2.1 ∧ 0 ≤ q.2.2} ⊆
      {q : ℝ × ℝ × ℝ | 0 < 1 + serviceScoreLinear P m q} := by
    rintro q ⟨hq1, hq2, hq3⟩
    have hnonneg : 0 ≤ serviceScoreLinear P m q := by
      simp only [serviceScoreLinear, LinearMap.coe_mk, AddHom.coe_mk]
      positivity
    change 0 < 1 + serviceScoreLinear P m q
    linarith
  have hconv : Convex ℝ {q : ℝ × ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2.1 ∧ 0 ≤ q.2.2} := by
    intro q₁ hq₁ q₂ hq₂ u w hu hw _
    refine ⟨?_, ?_, ?_⟩ <;>
    · simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
      nlinarith [hq₁.1, hq₁.2.1, hq₁.2.2, hq₂.1, hq₂.2.1, hq₂.2.2]
  exact hlog.subset hsub hconv

/-- Joint concavity of `serviceScore` in `(p_{n,m}, F_{n,m}, b_{n,m})` on the positive orthant. -/
theorem concaveOn_serviceScore {N M : ℕ} {P : SystemParams N M} (hP : P.Valid) (m : Fin M) :
    ConcaveOn ℝ {q : ℝ × ℝ × ℝ | 0 < q.1 ∧ 0 < q.2.1 ∧ 0 < q.2.2}
      (serviceScoreOfTriple P m) := by
  have hconv : Convex ℝ {q : ℝ × ℝ × ℝ | 0 < q.1 ∧ 0 < q.2.1 ∧ 0 < q.2.2} := by
    intro q₁ hq₁ q₂ hq₂ u w hu hw huw
    rcases eq_or_lt_of_le hu with rfl | hu'
    · simp only [zero_add] at huw
      rw [huw, zero_smul, one_smul, zero_add]
      exact hq₂
    · refine ⟨?_, ?_, ?_⟩ <;>
      · simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
        nlinarith [hq₁.1, hq₁.2.1, hq₁.2.2, hq₂.1, hq₂.2.1, hq₂.2.2]
  exact (concaveOn_serviceScore_nonneg hP m).subset
    (fun _ hq ↦ ⟨le_of_lt hq.1, le_of_lt hq.2.1, le_of_lt hq.2.2⟩) hconv

/-- Uplink rate `r_{n,m}(b_{n,m}, p_n)` viewed as a function of `(b_{n,m}, p_n)`. -/
noncomputable def uplinkRateOfPair {N M : ℕ} (P : SystemParams N M)
    (n : Fin N) (m : Fin M) (q : ℝ × ℝ) : ℝ :=
  Optimization.perspectiveLogRate (P.channelGain n m / P.noiseDensity) q.1 q.2

/-- Unapplied definitional equation for `uplinkRateOfPair`. -/
lemma uplinkRateOfPair_def {N M : ℕ} (P : SystemParams N M) (n : Fin N) (m : Fin M) :
    uplinkRateOfPair P n m = fun q : ℝ × ℝ ↦
      Optimization.perspectiveLogRate (P.channelGain n m / P.noiseDensity) q.1 q.2 := by
  rfl

/-- Evaluation lemma for `uplinkRateOfPair`. -/
@[simp] lemma uplinkRateOfPair_apply {N M : ℕ} (P : SystemParams N M) (n : Fin N) (m : Fin M)
    (q : ℝ × ℝ) :
    uplinkRateOfPair P n m q =
      Optimization.perspectiveLogRate (P.channelGain n m / P.noiseDensity) q.1 q.2 := by
  rfl

/-- `uplinkRate P a n m` equals `uplinkRateOfPair` evaluated at
`(a.bandwidth n m, a.userPower n)`. -/
theorem uplinkRate_eq_uplinkRateOfPair {N M : ℕ} (P : SystemParams N M) (a : Allocation N M)
    (n : Fin N) (m : Fin M) :
    uplinkRate P a n m = uplinkRateOfPair P n m (a.bandwidth n m, a.userPower n) := by
  rw [uplinkRate_def, uplinkRateOfPair_apply]

/-- Downlink rate `r_{m,n}(b_{n,m}, p_{n,m})` viewed as a function of
`(b_{n,m}, p_{n,m})`. -/
noncomputable def downlinkRateOfPair {N M : ℕ} (P : SystemParams N M) (n : Fin N)
    (m : Fin M) (q : ℝ × ℝ) : ℝ :=
  Optimization.perspectiveLogRate (P.channelGain n m / P.noiseDensity) q.1 q.2

/-- Unapplied definitional equation for `downlinkRateOfPair`. -/
lemma downlinkRateOfPair_def {N M : ℕ} (P : SystemParams N M) (n : Fin N) (m : Fin M) :
    downlinkRateOfPair P n m = fun q : ℝ × ℝ ↦
      Optimization.perspectiveLogRate (P.channelGain n m / P.noiseDensity) q.1 q.2 := by
  rfl

/-- Evaluation lemma for `downlinkRateOfPair`. -/
@[simp] lemma downlinkRateOfPair_apply {N M : ℕ} (P : SystemParams N M) (n : Fin N) (m : Fin M)
    (q : ℝ × ℝ) :
    downlinkRateOfPair P n m q =
      Optimization.perspectiveLogRate (P.channelGain n m / P.noiseDensity) q.1 q.2 := by
  rfl

/-- `downlinkRate P a n m` equals `downlinkRateOfPair` evaluated at
`(a.bandwidth n m, a.serverPower n m)`. -/
theorem downlinkRate_eq_downlinkRateOfPair {N M : ℕ} (P : SystemParams N M) (a : Allocation N M)
    (n : Fin N) (m : Fin M) :
    downlinkRate P a n m = downlinkRateOfPair P n m (a.bandwidth n m, a.serverPower n m) := by
  rw [downlinkRate_def, downlinkRateOfPair_apply]

private lemma convex_posPair : Convex ℝ {q : ℝ × ℝ | 0 < q.1 ∧ 0 < q.2} := by
  intro q₁ hq₁ q₂ hq₂ u w hu hw huw
  rcases eq_or_lt_of_le hu with rfl | hu'
  · simp only [zero_add] at huw
    rw [huw, zero_smul, one_smul, zero_add]
    exact hq₂
  · refine ⟨?_, ?_⟩ <;>
    · simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
      nlinarith [hq₁.1, hq₁.2, hq₂.1, hq₂.2]

/-- Joint concavity of `uplinkRate` in `(b_{n,m}, p_n)` on the positive domain. -/
theorem concaveOn_uplinkRate {N M : ℕ} {P : SystemParams N M} (hP : P.Valid)
    (n : Fin N) (m : Fin M) :
    ConcaveOn ℝ {q : ℝ × ℝ | 0 < q.1 ∧ 0 < q.2} (uplinkRateOfPair P n m) := by
  obtain ⟨hσ, _, _, _, _, _, hg, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hP
  have hc : 0 ≤ P.channelGain n m / P.noiseDensity :=
    div_nonneg (le_of_lt (hg n m)) (le_of_lt hσ)
  exact (Optimization.concaveOn_perspectiveLogRate hc).subset
    (fun _ hq ↦ ⟨hq.1, le_of_lt hq.2⟩) convex_posPair

/-- Joint concavity of `downlinkRate` in `(b_{n,m}, p_{n,m})` on the positive domain. -/
theorem concaveOn_downlinkRate {N M : ℕ} {P : SystemParams N M} (hP : P.Valid)
    (n : Fin N) (m : Fin M) :
    ConcaveOn ℝ {q : ℝ × ℝ | 0 < q.1 ∧ 0 < q.2} (downlinkRateOfPair P n m) := by
  obtain ⟨hσ, _, _, _, _, _, hg, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hP
  have hc : 0 ≤ P.channelGain n m / P.noiseDensity :=
    div_nonneg (le_of_lt (hg n m)) (le_of_lt hσ)
  exact (Optimization.concaveOn_perspectiveLogRate hc).subset
    (fun _ hq ↦ ⟨hq.1, le_of_lt hq.2⟩) convex_posPair

/-! ### Continuous Resource Variables and Feasible Set Convexity -/

/-- Continuous resource optimization tuple `(b, p_u, p_s, f_u, f_s, T)` in AO Part 2. -/
abbrev ResourceVars (N M : ℕ) :=
  (Fin N → Fin M → ℝ) × (Fin N → ℝ) × (Fin N → Fin M → ℝ) ×
    (Fin N → ℝ) × (Fin N → Fin M → ℝ) × ℝ

/-- Assemble an `Allocation` from fixed `(x, φ)` and continuous resources
`(b, p_u, p_s, f_u, f_s, T)`. -/
def mkAllocation {N M : ℕ} (x : Fin N → Fin M → ℝ) (φ : Fin N → ℝ)
    (v : ResourceVars N M) : Allocation N M where
  assoc := x
  offload := φ
  bandwidth := v.1
  userPower := v.2.1
  serverPower := v.2.2.1
  userFreq := v.2.2.2.1
  serverFreq := v.2.2.2.2.1
  delayAux := v.2.2.2.2.2

/-- Association field of `mkAllocation`. -/
@[simp] lemma mkAllocation_assoc {N M : ℕ} (x : Fin N → Fin M → ℝ) (φ : Fin N → ℝ)
    (v : ResourceVars N M) : (mkAllocation x φ v).assoc = x := by
  rfl

/-- Offloading-ratio field of `mkAllocation`. -/
@[simp] lemma mkAllocation_offload {N M : ℕ} (x : Fin N → Fin M → ℝ) (φ : Fin N → ℝ)
    (v : ResourceVars N M) : (mkAllocation x φ v).offload = φ := by
  rfl

/-- Bandwidth field of `mkAllocation`. -/
@[simp] lemma mkAllocation_bandwidth {N M : ℕ} (x : Fin N → Fin M → ℝ) (φ : Fin N → ℝ)
    (v : ResourceVars N M) : (mkAllocation x φ v).bandwidth = v.1 := by
  rfl

/-- User transmit power field of `mkAllocation`. -/
@[simp] lemma mkAllocation_userPower {N M : ℕ} (x : Fin N → Fin M → ℝ) (φ : Fin N → ℝ)
    (v : ResourceVars N M) : (mkAllocation x φ v).userPower = v.2.1 := by
  rfl

/-- Server transmit power field of `mkAllocation`. -/
@[simp] lemma mkAllocation_serverPower {N M : ℕ} (x : Fin N → Fin M → ℝ) (φ : Fin N → ℝ)
    (v : ResourceVars N M) : (mkAllocation x φ v).serverPower = v.2.2.1 := by
  rfl

/-- User computation frequency field of `mkAllocation`. -/
@[simp] lemma mkAllocation_userFreq {N M : ℕ} (x : Fin N → Fin M → ℝ) (φ : Fin N → ℝ)
    (v : ResourceVars N M) : (mkAllocation x φ v).userFreq = v.2.2.2.1 := by
  rfl

/-- Server computation frequency field of `mkAllocation`. -/
@[simp] lemma mkAllocation_serverFreq {N M : ℕ} (x : Fin N → Fin M → ℝ) (φ : Fin N → ℝ)
    (v : ResourceVars N M) : (mkAllocation x φ v).serverFreq = v.2.2.2.2.1 := by
  rfl

/-- Auxiliary delay epigraph field of `mkAllocation`. -/
@[simp] lemma mkAllocation_delayAux {N M : ℕ} (x : Fin N → Fin M → ℝ) (φ : Fin N → ℝ)
    (v : ResourceVars N M) : (mkAllocation x φ v).delayAux = v.2.2.2.2.2 := by
  rfl

/-- Extract the continuous resource tuple `(b, p_u, p_s, f_u, f_s, T)` from an `Allocation`. -/
def resourceVarsOf {N M : ℕ} (a : Allocation N M) : ResourceVars N M :=
  (a.bandwidth, a.userPower, a.serverPower, a.userFreq, a.serverFreq, a.delayAux)

/-- Unapplied definitional equation for `resourceVarsOf`. -/
lemma resourceVarsOf_def {N M : ℕ} :
    (resourceVarsOf (N := N) (M := M)) = fun a ↦
      (a.bandwidth, a.userPower, a.serverPower, a.userFreq, a.serverFreq, a.delayAux) := by
  rfl

/-- Evaluation lemma for `resourceVarsOf`. -/
@[simp] lemma resourceVarsOf_apply {N M : ℕ} (a : Allocation N M) :
    resourceVarsOf a =
      (a.bandwidth, a.userPower, a.serverPower, a.userFreq, a.serverFreq, a.delayAux) := by
  rfl

/-- Reassembling an `Allocation` from its extracted continuous resource tuple recovers it. -/
lemma mkAllocation_resourceVarsOf {N M : ℕ} (a : Allocation N M) :
    mkAllocation a.assoc a.offload (resourceVarsOf a) = a := by
  ext <;> rfl

/-- Strictly positive continuous resource domain for AO Part 2. -/
def PositiveResourceDomain (N M : ℕ) : Set (ResourceVars N M) :=
  {v : ResourceVars N M | (∀ n m, 0 < v.1 n m) ∧ (∀ n, 0 < v.2.1 n) ∧
    (∀ n m, 0 < v.2.2.1 n m) ∧ (∀ n, 0 < v.2.2.2.1 n) ∧ (∀ n m, 0 < v.2.2.2.2.1 n m)}

/-- Membership characterization for `PositiveResourceDomain`. -/
@[simp] lemma mem_positiveResourceDomain_iff {N M : ℕ} {v : ResourceVars N M} :
    v ∈ PositiveResourceDomain N M ↔
      (∀ n m, 0 < v.1 n m) ∧ (∀ n, 0 < v.2.1 n) ∧
      (∀ n m, 0 < v.2.2.1 n m) ∧ (∀ n, 0 < v.2.2.2.1 n) ∧ (∀ n m, 0 < v.2.2.2.2.1 n m) := by
  rfl

/-- Convexity of `PositiveResourceDomain N M`. -/
theorem convex_positiveResourceDomain (N M : ℕ) : Convex ℝ (PositiveResourceDomain N M) := by
  intro v₁ hv₁ v₂ hv₂ u w hu hw huw
  rw [mem_positiveResourceDomain_iff] at hv₁ hv₂ ⊢
  rcases eq_or_lt_of_le hu with rfl | hu'
  · simp only [zero_add] at huw
    rw [huw, zero_smul, one_smul, zero_add]
    exact hv₂
  · refine ⟨fun n m ↦ ?_, fun n ↦ ?_, fun n m ↦ ?_, fun n ↦ ?_, fun n m ↦ ?_⟩
    · simp only [Prod.smul_fst, Prod.fst_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [hv₁.1 n m, hv₂.1 n m]
    · simp only [Prod.smul_snd, Prod.smul_fst, Prod.snd_add, Prod.fst_add,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [hv₁.2.1 n, hv₂.2.1 n]
    · simp only [Prod.smul_snd, Prod.smul_fst, Prod.snd_add, Prod.fst_add,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [hv₁.2.2.1 n m, hv₂.2.2.1 n m]
    · simp only [Prod.smul_snd, Prod.smul_fst, Prod.snd_add, Prod.fst_add,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [hv₁.2.2.2.1 n, hv₂.2.2.2.1 n]
    · simp only [Prod.smul_snd, Prod.smul_fst, Prod.snd_add, Prod.fst_add,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [hv₁.2.2.2.2 n m, hv₂.2.2.2.2 n m]

/-- Continuous resource feasible set of the AO Part 2 subproblem for fixed associations `x` and
offloading ratios `φ`. -/
def IsFeasibleAoPart2 {N M : ℕ} (P : SystemParams N M) (x : Fin N → Fin M → ℝ)
    (φ : Fin N → ℝ) : Set (ResourceVars N M) :=
  {v ∈ PositiveResourceDomain N M |
    (∀ m, ∑ n, x n m * v.1 n m ≤ P.maxBandwidth) ∧
    (∀ n, v.2.1 n ≤ P.userMaxPower n) ∧
    (∀ m, ∑ n, x n m * v.2.2.1 n m ≤ P.serverMaxPower m) ∧
    (∀ n, v.2.2.2.1 n ≤ P.userMaxFreq n) ∧
    (∀ m, ∑ n, x n m * v.2.2.2.2.1 n m ≤ P.serverMaxFreq m) ∧
    (∀ n m, pairDelay P (mkAllocation x φ v) n m ≤ v.2.2.2.2.2)}

/-- Membership characterization for `IsFeasibleAoPart2`. -/
@[simp] lemma mem_isFeasibleAoPart2_iff {N M : ℕ} {P : SystemParams N M}
    {x : Fin N → Fin M → ℝ} {φ : Fin N → ℝ} {v : ResourceVars N M} :
    v ∈ IsFeasibleAoPart2 P x φ ↔
      v ∈ PositiveResourceDomain N M ∧
      (∀ m, ∑ n, x n m * v.1 n m ≤ P.maxBandwidth) ∧
      (∀ n, v.2.1 n ≤ P.userMaxPower n) ∧
      (∀ m, ∑ n, x n m * v.2.2.1 n m ≤ P.serverMaxPower m) ∧
      (∀ n, v.2.2.2.1 n ≤ P.userMaxFreq n) ∧
      (∀ m, ∑ n, x n m * v.2.2.2.2.1 n m ≤ P.serverMaxFreq m) ∧
      (∀ n m, pairDelay P (mkAllocation x φ v) n m ≤ v.2.2.2.2.2) := by
  rfl

/-- Every point in `IsFeasibleAoPart2` lies in `PositiveResourceDomain`. -/
lemma isFeasibleAoPart2_subset_positiveResourceDomain {N M : ℕ} (P : SystemParams N M)
    (x : Fin N → Fin M → ℝ) (φ : Fin N → ℝ) :
    IsFeasibleAoPart2 P x φ ⊆ PositiveResourceDomain N M := by
  intro _ hv
  exact hv.1

private def tripleProj {N M : ℕ} (n : Fin N) (m : Fin M) : ResourceVars N M →ₗ[ℝ] ℝ × ℝ × ℝ where
  toFun v := (v.2.2.1 n m, v.2.2.2.2.1 n m, v.1 n m)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def uplinkPairProj {N M : ℕ} (n : Fin N) (m : Fin M) : ResourceVars N M →ₗ[ℝ] ℝ × ℝ where
  toFun v := (v.1 n m, v.2.1 n)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def downlinkPairProj {N M : ℕ} (n : Fin N) (m : Fin M) : ResourceVars N M →ₗ[ℝ] ℝ × ℝ where
  toFun v := (v.1 n m, v.2.2.1 n m)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def userFreqProj {N M : ℕ} (n : Fin N) : ResourceVars N M →ₗ[ℝ] ℝ where
  toFun v := v.2.2.2.1 n
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def serverFreqProj {N M : ℕ} (n : Fin N) (m : Fin M) : ResourceVars N M →ₗ[ℝ] ℝ where
  toFun v := v.2.2.2.2.1 n m
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma concaveOn_comp_linear {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {S : Set E} {T : Set F} {g : F → ℝ}
    (hS : Convex ℝ S) (hg : ConcaveOn ℝ T g) (L : E →ₗ[ℝ] F) (hmap : ∀ x ∈ S, L x ∈ T) :
    ConcaveOn ℝ S (fun x ↦ g (L x)) := by
  refine ⟨hS, fun x hx y hy u w hu hw huw ↦ ?_⟩
  dsimp only
  rw [map_add, map_smul, map_smul]
  exact hg.2 (hmap x hx) (hmap y hy) hu hw huw

private lemma convexOn_const_div_concave {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Set E} {g : E → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hg_pos : ∀ v ∈ S, 0 < g v) (hg_conc : ConcaveOn ℝ S g) :
    ConvexOn ℝ S (fun v ↦ c / g v) := by
  refine ⟨hg_conc.1, fun v₁ hv₁ v₂ hv₂ u w hu hw huw ↦ ?_⟩
  have hg₁ : 0 < g v₁ := hg_pos v₁ hv₁
  have hg₂ : 0 < g v₂ := hg_pos v₂ hv₂
  have hgc : 0 < g (u • v₁ + w • v₂) := hg_pos _ (hg_conc.1 hv₁ hv₂ hu hw huw)
  have hconc : u * g v₁ + w * g v₂ ≤ g (u • v₁ + w • v₂) := by
    simpa only [smul_eq_mul] using hg_conc.2 hv₁ hv₂ hu hw huw
  have hlin_pos : 0 < u * g v₁ + w * g v₂ := by
    rcases eq_or_lt_of_le hu with rfl | hu'
    · simp only [zero_mul, zero_add] at huw ⊢
      rw [huw, one_mul]
      exact hg₂
    · nlinarith
  have hinv_mono : 1 / g (u • v₁ + w • v₂) ≤ 1 / (u * g v₁ + w * g v₂) :=
    one_div_le_one_div_of_le hlin_pos hconc
  have hinv_conv : 1 / (u * g v₁ + w * g v₂) ≤ u / g v₁ + w / g v₂ := by
    rw [div_le_iff₀ hlin_pos]
    have hmul : (u / g v₁ + w / g v₂) * (u * g v₁ + w * g v₂) - 1 =
        u * w * (g v₁ - g v₂) ^ 2 / (g v₁ * g v₂) := by
      have hw_eq : w = 1 - u := by linarith
      subst hw_eq
      field_simp
      ring
    have hnonneg : 0 ≤ u * w * (g v₁ - g v₂) ^ 2 / (g v₁ * g v₂) := by positivity
    linarith
  have hcomb : 1 / g (u • v₁ + w • v₂) ≤ u / g v₁ + w / g v₂ := le_trans hinv_mono hinv_conv
  simp only [smul_eq_mul]
  have hscaled : c * (1 / g (u • v₁ + w • v₂)) ≤ c * (u / g v₁ + w / g v₂) :=
    mul_le_mul_of_nonneg_left hcomb hc
  have hlhs : c / g (u • v₁ + w • v₂) = c * (1 / g (u • v₁ + w • v₂)) := by ring
  have hrhs : u * (c / g v₁) + w * (c / g v₂) = c * (u / g v₁ + w / g v₂) := by ring
  linarith

/-- Joint convexity of the per-pair training and transmission delay `pairDelay` on the positive
continuous resource domain for fixed `x ≥ 0` and `φ ∈ [0, 1]`. -/
theorem convexOn_pairDelay {N M : ℕ} {P : SystemParams N M} (hP : P.Valid)
    {x : Fin N → Fin M → ℝ} (hx : ∀ n m, 0 ≤ x n m)
    {φ : Fin N → ℝ} (hφ : ∀ n, 0 ≤ φ n ∧ φ n ≤ 1) (n : Fin N) (m : Fin M) :
    ConvexOn ℝ (PositiveResourceDomain N M)
      (fun v ↦ pairDelay P (mkAllocation x φ v) n m) := by
  have hS := convex_positiveResourceDomain N M
  have ⟨hσ, _, _, _, _, _, hg, hd, ht, heu, hes, hgu, hgs, _, _, hωb, _, _, _, _⟩ := hP
  have hT1 : ConvexOn ℝ (PositiveResourceDomain N M)
      (fun v ↦ timeT1 P (mkAllocation x φ v) n) := by
    have hc1 : 0 ≤ P.flopsPerParam n * φ n * P.adapterSize n * P.userEpochs n / P.userGpus n := by
      have := ht n; have := (hφ n).1; have := hd n; have := heu n; have := hgu n; positivity
    have hconc : ConcaveOn ℝ (PositiveResourceDomain N M) (fun v ↦ v.2.2.2.1 n) :=
      ⟨hS, fun _ _ _ _ _ _ _ _ _ ↦ le_rfl⟩
    have hdiv := convexOn_const_div_concave hc1
      (fun v hv ↦ (mem_positiveResourceDomain_iff.mp hv).2.2.2.1 n) hconc
    refine hdiv.congr fun v _ ↦ ?_
    simp only [timeT1_apply, mkAllocation_offload, mkAllocation_userFreq]
    rw [div_mul_eq_div_div]
  have hT2 : ConvexOn ℝ (PositiveResourceDomain N M)
      (fun v ↦ timeT2 P (mkAllocation x φ v) n m) := by
    have hc2 : 0 ≤ x n m * φ n * P.adapterSize n * P.bitWidth := by
      have := hx n m; have := (hφ n).1; have := hd n; positivity
    have hpos : ∀ v ∈ PositiveResourceDomain N M, 0 < uplinkRate P (mkAllocation x φ v) n m :=
      fun v hv ↦ uplinkRate_pos (hg n m) hσ (hv.1 n m) (hv.2.1 n)
    have hconc : ConcaveOn ℝ (PositiveResourceDomain N M)
        (fun v ↦ uplinkRate P (mkAllocation x φ v) n m) := by
      simpa only [uplinkRate_eq_uplinkRateOfPair, uplinkPairProj, LinearMap.coe_mk,
        AddHom.coe_mk, mkAllocation_bandwidth, mkAllocation_userPower] using
        concaveOn_comp_linear hS (concaveOn_uplinkRate hP n m)
          (uplinkPairProj n m) (fun v hv ↦ ⟨hv.1 n m, hv.2.1 n⟩)
    simpa only [timeT2_apply, mkAllocation_assoc, mkAllocation_offload] using
      convexOn_const_div_concave hc2 hpos hconc
  have hT3 : ConvexOn ℝ (PositiveResourceDomain N M)
      (fun v ↦ timeT3 P (mkAllocation x φ v) n m) := by
    have hc3 : 0 ≤ P.flopsPerParam n * (1 - φ n) * x n m * P.adapterSize n *
        P.serverEpochs m / P.serverGpus m := by
      have := ht n; have : 0 ≤ 1 - φ n := by linarith [(hφ n).2]
      have := hx n m; have := hd n; have := hes m; have := hgs m; positivity
    have hconc : ConcaveOn ℝ (PositiveResourceDomain N M) (fun v ↦ v.2.2.2.2.1 n m) :=
      ⟨hS, fun _ _ _ _ _ _ _ _ _ ↦ le_rfl⟩
    have hdiv := convexOn_const_div_concave hc3
      (fun v hv ↦ (mem_positiveResourceDomain_iff.mp hv).2.2.2.2 n m) hconc
    refine hdiv.congr fun v _ ↦ ?_
    simp only [timeT3_apply, mkAllocation_assoc, mkAllocation_offload, mkAllocation_serverFreq]
    rw [div_mul_eq_div_div]
  have hT4 : ConvexOn ℝ (PositiveResourceDomain N M)
      (fun v ↦ timeT4 P (mkAllocation x φ v) n m) := by
    have hc4 : 0 ≤ x n m * (1 - φ n) * P.adapterSize n * P.bitWidth := by
      have := hx n m; have : 0 ≤ 1 - φ n := by linarith [(hφ n).2]
      have := hd n; positivity
    have hpos : ∀ v ∈ PositiveResourceDomain N M, 0 < downlinkRate P (mkAllocation x φ v) n m :=
      fun v hv ↦ downlinkRate_pos (hg n m) hσ (hv.1 n m) (hv.2.2.1 n m)
    have hconc : ConcaveOn ℝ (PositiveResourceDomain N M)
        (fun v ↦ downlinkRate P (mkAllocation x φ v) n m) := by
      simpa only [downlinkRate_eq_downlinkRateOfPair, downlinkPairProj, LinearMap.coe_mk,
        AddHom.coe_mk, mkAllocation_bandwidth, mkAllocation_serverPower] using
        concaveOn_comp_linear hS (concaveOn_downlinkRate hP n m)
          (downlinkPairProj n m) (fun v hv ↦ ⟨hv.1 n m, hv.2.2.1 n m⟩)
    simpa only [timeT4_apply, mkAllocation_assoc, mkAllocation_offload] using
      convexOn_const_div_concave hc4 hpos hconc
  refine ((hT2.add hT3).add (hT1.add hT4)).congr fun v _ ↦ ?_
  simp only [Pi.add_apply, pairDelay_apply, serverTime_apply, userTime_apply]

private lemma convex_comb_le {u w a b c : ℝ} (hu : 0 ≤ u) (hw : 0 ≤ w) (huw : u + w = 1)
    (ha : a ≤ c) (hb : b ≤ c) : u * a + w * b ≤ c := by
  calc
    u * a + w * b ≤ u * c + w * c :=
      add_le_add (mul_le_mul_of_nonneg_left ha hu) (mul_le_mul_of_nonneg_left hb hw)
    _ = (u + w) * c := by ring
    _ = c := by rw [huw, one_mul]

/-- Convexity of the AO Part 2 continuous resource feasible set `IsFeasibleAoPart2` for fixed
`x ≥ 0` and `φ ∈ [0, 1]`. -/
theorem convex_isFeasibleAoPart2 {N M : ℕ} {P : SystemParams N M} (hP : P.Valid)
    {x : Fin N → Fin M → ℝ} (hx : ∀ n m, 0 ≤ x n m)
    {φ : Fin N → ℝ} (hφ : ∀ n, 0 ≤ φ n ∧ φ n ≤ 1) :
    Convex ℝ (IsFeasibleAoPart2 P x φ) := by
  intro v₁ hv₁ v₂ hv₂ u w hu hw huw
  rw [mem_isFeasibleAoPart2_iff] at hv₁ hv₂ ⊢
  obtain ⟨hv₁dom, hv₁b, hv₁pu, hv₁ps, hv₁fu, hv₁fs, hv₁T⟩ := hv₁
  obtain ⟨hv₂dom, hv₂b, hv₂pu, hv₂ps, hv₂fu, hv₂fs, hv₂T⟩ := hv₂
  refine ⟨convex_positiveResourceDomain N M hv₁dom hv₂dom hu hw huw,
    fun m ↦ ?_, fun n ↦ ?_, fun m ↦ ?_, fun n ↦ ?_, fun m ↦ ?_, fun n m ↦ ?_⟩
  · have hlin : ∑ n : Fin N, x n m * (u • v₁ + w • v₂).1 n m =
        u * (∑ n : Fin N, x n m * v₁.1 n m) + w * (∑ n : Fin N, x n m * v₂.1 n m) := by
      simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun n _ ↦ by ring
    rw [hlin]
    exact convex_comb_le hu hw huw (hv₁b m) (hv₂b m)
  · simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact convex_comb_le hu hw huw (hv₁pu n) (hv₂pu n)
  · have hlin : ∑ n : Fin N, x n m * (u • v₁ + w • v₂).2.2.1 n m =
        u * (∑ n : Fin N, x n m * v₁.2.2.1 n m) + w * (∑ n : Fin N, x n m * v₂.2.2.1 n m) := by
      simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun n _ ↦ by ring
    rw [hlin]
    exact convex_comb_le hu hw huw (hv₁ps m) (hv₂ps m)
  · simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact convex_comb_le hu hw huw (hv₁fu n) (hv₂fu n)
  · have hlin : ∑ n : Fin N, x n m * (u • v₁ + w • v₂).2.2.2.2.1 n m =
        u * (∑ n : Fin N, x n m * v₁.2.2.2.2.1 n m) +
        w * (∑ n : Fin N, x n m * v₂.2.2.2.2.1 n m) := by
      simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun n _ ↦ by ring
    rw [hlin]
    exact convex_comb_le hu hw huw (hv₁fs m) (hv₂fs m)
  · have hdelay := (convexOn_pairDelay hP hx hφ n m).2 hv₁dom hv₂dom hu hw huw
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hdelay ⊢
    have h1 := mul_le_mul_of_nonneg_left (hv₁T n m) hu
    have h2 := mul_le_mul_of_nonneg_left (hv₂T n m) hw
    linarith

/-- Any allocation satisfying `IsFeasiblePositiveRates` yields a continuous resource tuple in
`IsFeasibleAoPart2` for its fixed associations and offloading ratios. -/
theorem mem_isFeasibleAoPart2_of_isFeasiblePositiveRates {N M : ℕ} {P : SystemParams N M}
    {a : Allocation N M} (ha : IsFeasiblePositiveRates P a) :
    resourceVarsOf a ∈ IsFeasibleAoPart2 P a.assoc a.offload := by
  obtain ⟨ha1, hbw, hpu, hps, hfu, hfs⟩ := ha
  obtain ⟨_, _, _, hb_le, hpu_le, hps_le, hfu_le, hfs_le, _, _, _, _, _, hT_le⟩ := ha1
  rw [mem_isFeasibleAoPart2_iff, mem_positiveResourceDomain_iff]
  refine ⟨⟨hbw, hpu, hps, hfu, hfs⟩, hb_le, hpu_le, hps_le, hfu_le, hfs_le, fun n m ↦ ?_⟩
  rw [mkAllocation_resourceVarsOf, resourceVarsOf_apply]
  exact hT_le n m

/-! ### Joint Concavity of the AO Part 2 Concave Part -/

/-- Additive concave part `ℱ(b, p_s, f_u, f_s, T)` of the AO Part 2 objective. -/
noncomputable def aoPart2ConcavePart {N M : ℕ} (P : SystemParams N M) (y : ℝ)
    (a : Allocation N M) : ℝ :=
  (∑ n, ∑ m, a.assoc n m * serviceScore P a n m) - y * P.delayWeight * a.delayAux -
    y * P.energyWeight * ((∑ n, energyT1 P a n) + ∑ n, ∑ m, energyT3 P a n m)

/-- Unapplied definitional equation for `aoPart2ConcavePart`. -/
lemma aoPart2ConcavePart_def {N M : ℕ} (P : SystemParams N M) (y : ℝ) :
    aoPart2ConcavePart P y = fun a : Allocation N M ↦
      (∑ n, ∑ m, a.assoc n m * serviceScore P a n m) - y * P.delayWeight * a.delayAux -
        y * P.energyWeight * ((∑ n, energyT1 P a n) + ∑ n, ∑ m, energyT3 P a n m) := by
  rfl

/-- Evaluation lemma for `aoPart2ConcavePart`. -/
@[simp] lemma aoPart2ConcavePart_apply {N M : ℕ} (P : SystemParams N M) (y : ℝ)
    (a : Allocation N M) :
    aoPart2ConcavePart P y a =
      (∑ n, ∑ m, a.assoc n m * serviceScore P a n m) - y * P.delayWeight * a.delayAux -
        y * P.energyWeight * ((∑ n, energyT1 P a n) + ∑ n, ∑ m, energyT3 P a n m) := by
  rfl

private lemma convexOn_scaled_sq_linear {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Set E} (hS : Convex ℝ S) {c : ℝ} (hc : 0 ≤ c) (L : E →ₗ[ℝ] ℝ) :
    ConvexOn ℝ S (fun x ↦ c * (L x) ^ 2) := by
  refine ⟨hS, fun x hx y hy u w hu hw huw ↦ ?_⟩
  simp only [map_add, map_smul, smul_eq_mul]
  have hsq : (u * L x + w * L y) ^ 2 ≤ u * L x ^ 2 + w * L y ^ 2 := by
    have hnonneg : 0 ≤ u * w * (L x - L y) ^ 2 := by positivity
    nlinarith
  nlinarith

/-- Joint concavity of `ℱ(b, p_s, f_u, f_s, T)` on the positive continuous resource domain. -/
theorem concaveOn_aoPart2ConcavePart {N M : ℕ} {P : SystemParams N M} (hP : P.Valid)
    {y : ℝ} (hy : 0 ≤ y) {x : Fin N → Fin M → ℝ} (hx : ∀ n m, 0 ≤ x n m)
    {φ : Fin N → ℝ} (hφ : ∀ n, 0 ≤ φ n ∧ φ n ≤ 1) :
    ConcaveOn ℝ (PositiveResourceDomain N M)
      (fun v ↦ aoPart2ConcavePart P y (mkAllocation x φ v)) := by
  have hS := convex_positiveResourceDomain N M
  have ⟨_, _, _, _, _, _, _, hd, ht, heu, hes, _, _, hκu, hκs, _, _, _, _, hωe⟩ := hP
  have hscore_sum : ConcaveOn ℝ (PositiveResourceDomain N M)
      (fun v ↦ ∑ n : Fin N, ∑ m : Fin M, x n m * serviceScore P (mkAllocation x φ v) n m) := by
    refine ⟨hS, fun v₁ hv₁ v₂ hv₂ u w hu hw huw ↦ ?_⟩
    simp only [smul_eq_mul, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun n _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    have hterm := (concaveOn_comp_linear hS (concaveOn_serviceScore hP m) (tripleProj n m)
      (fun v hv ↦ ⟨hv.2.2.1 n m, hv.2.2.2.2 n m, hv.1 n m⟩)).2 hv₁ hv₂ hu hw huw
    simp only [serviceScore_eq_serviceScoreOfTriple, tripleProj, LinearMap.coe_mk,
      AddHom.coe_mk, mkAllocation_serverPower, mkAllocation_serverFreq,
      mkAllocation_bandwidth, smul_eq_mul] at hterm ⊢
    nlinarith [hx n m]
  have henergy_conv : ConvexOn ℝ (PositiveResourceDomain N M)
      (fun v ↦ (∑ n : Fin N, energyT1 P (mkAllocation x φ v) n) +
        ∑ n : Fin N, ∑ m : Fin M, energyT3 P (mkAllocation x φ v) n m) := by
    refine ⟨hS, fun v₁ hv₁ v₂ hv₂ u w hu hw huw ↦ ?_⟩
    simp only [smul_eq_mul, mul_add, Finset.mul_sum]
    have h1 : (∑ n : Fin N, u * energyT1 P (mkAllocation x φ v₁) n) +
        (∑ n : Fin N, w * energyT1 P (mkAllocation x φ v₂) n) ≥
        ∑ n : Fin N, energyT1 P (mkAllocation x φ (u • v₁ + w • v₂)) n := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun n _ ↦ ?_
      have hc1 : 0 ≤ P.userEpochs n * P.userCap n * φ n * P.adapterSize n * P.flopsPerParam n := by
        have := heu n; have := hκu n; have := (hφ n).1; have := hd n; have := ht n; positivity
      simpa only [energyT1_apply, userFreqProj, LinearMap.coe_mk, AddHom.coe_mk,
        mkAllocation_offload, mkAllocation_userFreq, smul_eq_mul] using
        (convexOn_scaled_sq_linear hS hc1 (userFreqProj n)).2 hv₁ hv₂ hu hw huw
    have h3 : (∑ n : Fin N, ∑ m : Fin M, u * energyT3 P (mkAllocation x φ v₁) n m) +
        (∑ n : Fin N, ∑ m : Fin M, w * energyT3 P (mkAllocation x φ v₂) n m) ≥
        ∑ n : Fin N, ∑ m : Fin M, energyT3 P (mkAllocation x φ (u • v₁ + w • v₂)) n m := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun n _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun m _ ↦ ?_
      have hc3 : 0 ≤ P.serverEpochs m * P.serverCap m * x n m * (1 - φ n) *
          P.adapterSize n * P.flopsPerParam n := by
        have := hes m; have := hκs m; have := hx n m
        have : 0 ≤ 1 - φ n := by linarith [(hφ n).2]
        have := hd n; have := ht n; positivity
      have hsq := (convexOn_scaled_sq_linear hS hc3 (serverFreqProj n m)).2 hv₁ hv₂ hu hw huw
      simpa only [energyT3_apply, serverFreqProj, LinearMap.coe_mk, AddHom.coe_mk,
        mkAllocation_assoc, mkAllocation_offload, mkAllocation_serverFreq, smul_eq_mul] using hsq
    linarith
  refine ⟨hS, fun v₁ hv₁ v₂ hv₂ u w hu hw huw ↦ ?_⟩
  have hsc := hscore_sum.2 hv₁ hv₂ hu hw huw
  have hen := henergy_conv.2 hv₁ hv₂ hu hw huw
  have hye : 0 ≤ y * P.energyWeight := by positivity
  simp only [aoPart2ConcavePart_apply, mkAllocation_assoc, mkAllocation_delayAux,
    Prod.smul_snd, Prod.snd_add, smul_eq_mul] at hsc hen ⊢
  nlinarith [show u * (-y * P.delayWeight * v₁.2.2.2.2.2) +
    w * (-y * P.delayWeight * v₂.2.2.2.2.2) =
    -y * P.delayWeight * (u * v₁.2.2.2.2.2 + w * v₂.2.2.2.2.2) by ring]

end Papers.arxiv_2310_17872

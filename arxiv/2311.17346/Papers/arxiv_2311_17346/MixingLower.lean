module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xusheng Zhang, Werner Krauth, "Diameters of
   symmetric and lifted simple exclusion models", arXiv:2311.17346 (v1),
   https://arxiv.org/abs/2311.17346, DOI: https://doi.org/10.1007/s10955-024-03312-w. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.FiniteMixing
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Papers.arxiv_2311_17346.SsepDiameter

/-!
# SSEP and TASEP Markov Transition Matrices and Mixing-Time Diameter Lower Bounds

Formalization under standard Lean axioms of the Markov transition matrices for the hard-wall
and periodic Symmetric Simple Exclusion Processes (`ssepHardWallMatrix`, `ssepPeriodicMatrix`)
and periodic TASEP (`tasepMatrix`), their double stochasticity, uniform stationary distribution,
and detailed balance, together with the reversible Markov-chain diameter lower bound on the total
variation mixing time (`diam ≤ 2 * mixingTime`) specialized to hard-wall and periodic SSEP.

## Main declarations

- `Papers.«arxiv-2311.17346».diam_le_two_mul_mixingTime_of_isReversibleMeasure`,
  `Papers.«arxiv-2311.17346».diam_le_two_mul_mixingTime_of_isPrimitive`: diameter lower bound
  `G.diam ≤ 2 * P.mixingTime π ε` for reversible Markov chains (`0 ≤ ε < 1 / 2`).
- `Papers.«arxiv-2311.17346».ssepHardWallMatrix`,
  `Papers.«arxiv-2311.17346».ssepPeriodicMatrix`,
  `Papers.«arxiv-2311.17346».tasepMatrix`,
  `Papers.«arxiv-2311.17346».ssepUniform`: SSEP and TASEP transition matrices and uniform law.
- `Papers.«arxiv-2311.17346».ssepHardWallMatrix_mem_doublyStochastic`,
  `Papers.«arxiv-2311.17346».isReversibleMeasure_ssepHardWallMatrix`,
  `Papers.«arxiv-2311.17346».ssepPeriodicMatrix_mem_doublyStochastic`,
  `Papers.«arxiv-2311.17346».isReversibleMeasure_ssepPeriodicMatrix`,
  `Papers.«arxiv-2311.17346».tasepMatrix_mem_doublyStochastic`: double stochasticity and detailed
  balance of the exclusion transition matrices.
- `Papers.«arxiv-2311.17346».ssepHardWall_diam_le_two_mul_mixingTime`,
  `Papers.«arxiv-2311.17346».ssepHardWall_lazyChain_diam_le_two_mul_mixingTime`,
  `Papers.«arxiv-2311.17346».ssepPeriodic_diam_le_two_mul_mixingTime`,
  `Papers.«arxiv-2311.17346».ssepPeriodic_lazyChain_diam_le_two_mul_mixingTime`: mixing-time
  diameter lower bounds for hard-wall and periodic SSEP.

## Source correspondence

- `LTASEPDiameterArxiv.tex`:
  - Section 1 (`\label{sec:ExclusionModels}`), `\label{equ:SSEPDefinition}`,
    `\label{equ:TASEPDefinition}`: `ssepHardWallMatrix`, `ssepPeriodicMatrix`, `tasepMatrix`,
    double stochasticity, and reversibility.
  - Section 2 (`\label{sec:Diameter}`), `\label{equ:DiameterDefinition}`: diameter lower bound on
    the mixing time (`diam / 2 ≤ t_mix`) for reversible Markov chains and SSEP.
-/

@[expose] public section

open Finset Function MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix

namespace Papers.arxiv_2311_17346

/-! ### 1. Diameter lower bound on mixing time for reversible Markov chains -/

private lemma exists_walk_of_pow_pos {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {P : Matrix V V ℝ} (hP : IsStochasticMatrix P)
    (hsupp : ∀ {u v : V}, u ≠ v → 0 < P u v → G.Adj u v) :
    ∀ (k : ℕ) (u v : V), 0 < (P ^ k) u v → ∃ w : G.Walk u v, w.length ≤ k
  | 0, u, v, huv => by
    rw [pow_zero] at huv
    by_cases heq : u = v
    · subst heq
      exact ⟨SimpleGraph.Walk.nil, le_rfl⟩
    · simp [heq] at huv
  | k + 1, u, v, huv => by
    rw [pow_succ, Matrix.mul_apply] at huv
    have hpow := hP.pow k
    have hex : ∃ z ∈ (Finset.univ : Finset V), 0 < (P ^ k) u z * P z v := by
      by_contra! hle
      have hsum : ∑ z : V, (P ^ k) u z * P z v ≤ 0 := Finset.sum_nonpos fun z hz ↦ hle z hz
      linarith
    obtain ⟨z, _, hz⟩ := hex
    have hz1 : 0 < (P ^ k) u z := by
      by_contra! hle
      have h1 : (P ^ k) u z = 0 := le_antisymm hle (hpow.nonneg u z)
      simp [h1] at hz
    have hz2 : 0 < P z v := by
      by_contra! hle
      have h2 : P z v = 0 := le_antisymm hle (hP.nonneg z v)
      simp [h2] at hz
    obtain ⟨w₁, hw₁⟩ := exists_walk_of_pow_pos hP hsupp k u z hz1
    by_cases hzv : z = v
    · subst hzv
      exact ⟨w₁, hw₁.trans (Nat.le_succ k)⟩
    · exact ⟨w₁.concat (hsupp hzv hz2), by simpa using Nat.add_le_add_right hw₁ 1⟩

private lemma tvDistVec_eq_one_of_disjoint_support {V : Type*} [Fintype V]
    {μ ν : V → ℝ} (hμ : IsProbDist μ) (hν : IsProbDist ν)
    (hdisj : ∀ z : V, μ z = 0 ∨ ν z = 0) :
    tvDistVec μ ν = 1 := by
  have habs : ∀ z : V, |μ z - ν z| = μ z + ν z := by
    intro z
    rcases hdisj z with hz | hz
    · rw [hz, zero_sub, abs_neg, abs_of_nonneg (hν.nonneg z), zero_add]
    · rw [hz, sub_zero, abs_of_nonneg (hμ.nonneg z), add_zero]
  rw [tvDistVec_apply, Finset.sum_congr rfl (fun z _ ↦ habs z), Finset.sum_add_distrib,
    hμ.sum_eq_one, hν.sum_eq_one]
  norm_num

private lemma row_isProbDist_of_isStochasticMatrix {V : Type*} [Fintype V]
    {P : Matrix V V ℝ} (hP : IsStochasticMatrix P) (x : V) :
    IsProbDist (P x) :=
  ⟨fun y ↦ hP.nonneg x y, hP.row_sum x⟩

private lemma edist_le_two_mul_of_maxTvDist_lt_half {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {P : Matrix V V ℝ} {π : V → ℝ} {G : SimpleGraph V}
    (hP : IsStochasticMatrix P) (hπ_pos : ∀ x : V, 0 < π x)
    (hrev : IsReversibleMeasure P π)
    (hsupp : ∀ {u v : V}, u ≠ v → 0 < P u v → G.Adj u v)
    {t : ℕ} (hmax : P.maxTvDist π t < 1 / 2) (x y : V) :
    G.edist x y ≤ ((2 * t : ℕ) : ℕ∞) := by
  by_contra! hgt
  have hpow : IsStochasticMatrix (P ^ t) := hP.pow t
  have hrev_pow : IsReversibleMeasure (P ^ t) π := hrev.pow t
  have hdisj : ∀ z : V, (P ^ t) x z = 0 ∨ (P ^ t) y z = 0 := by
    intro z
    by_contra! hne
    have hxz : 0 < (P ^ t) x z := lt_of_le_of_ne (hpow.nonneg x z) (Ne.symm hne.1)
    have hyz : 0 < (P ^ t) y z := lt_of_le_of_ne (hpow.nonneg y z) (Ne.symm hne.2)
    have hzy : 0 < (P ^ t) z y := by
      have hmul : 0 < π z * (P ^ t) z y := by
        rw [← hrev_pow y z]
        exact mul_pos (hπ_pos y) hyz
      exact pos_of_mul_pos_right hmul (hπ_pos z).le
    obtain ⟨w₁, hw₁⟩ := exists_walk_of_pow_pos hP hsupp t x z hxz
    obtain ⟨w₂, hw₂⟩ := exists_walk_of_pow_pos hP hsupp t z y hzy
    have hed : G.edist x y ≤ ((2 * t : ℕ) : ℕ∞) := by
      refine (G.edist_le (w₁.append w₂)).trans ?_
      rw [SimpleGraph.Walk.length_append]
      exact Nat.cast_le.mpr (by omega)
    exact not_lt_of_ge hed hgt
  have htv1 : tvDistVec ((P ^ t) x) ((P ^ t) y) = 1 :=
    tvDistVec_eq_one_of_disjoint_support
      (row_isProbDist_of_isStochasticMatrix hpow x)
      (row_isProbDist_of_isStochasticMatrix hpow y) hdisj
  have htri := tvDistVec_triangle ((P ^ t) x) π ((P ^ t) y)
  rw [htv1, tvDistVec_comm π ((P ^ t) y)] at htri
  have hx_le : tvDistVec ((P ^ t) x) π ≤ P.maxTvDist π t := by
    rw [Matrix.maxTvDist_eq_sup']
    exact Finset.le_sup' (fun u : V ↦ tvDistVec ((P ^ t) u) π) (Finset.mem_univ x)
  have hy_le : tvDistVec ((P ^ t) y) π ≤ P.maxTvDist π t := by
    rw [Matrix.maxTvDist_eq_sup']
    exact Finset.le_sup' (fun u : V ↦ tvDistVec ((P ^ t) u) π) (Finset.mem_univ y)
  linarith

/-- For any reversible finite Markov chain `P` with positive stationary law `π`, any graph `G`
containing the off-diagonal positive transitions of `P` is connected and satisfies
`G.diam ≤ 2 * P.mixingTime π ε` whenever `ε < 1 / 2` and `ε` is attained in finite time. -/
theorem diam_le_two_mul_mixingTime_of_isReversibleMeasure {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {P : Matrix V V ℝ} {π : V → ℝ} (G : SimpleGraph V)
    (hP : IsStochasticMatrix P) (hπ_pos : ∀ x : V, 0 < π x)
    (hrev : IsReversibleMeasure P π)
    (hsupp : ∀ {u v : V}, u ≠ v → 0 < P u v → G.Adj u v)
    {ε : ℝ} (hε : ε < 1 / 2) (hmix : ∃ t : ℕ, P.maxTvDist π t ≤ ε) :
    G.Connected ∧ G.diam ≤ 2 * P.mixingTime π ε ∧
      (G.diam : ℝ) / 2 ≤ (P.mixingTime π ε : ℝ) := by
  have hmax : P.maxTvDist π (P.mixingTime π ε) < 1 / 2 :=
    (Matrix.maxTvDist_mixingTime_le hmix).trans_lt hε
  have hed : ∀ x y : V, G.edist x y ≤ ((2 * P.mixingTime π ε : ℕ) : ℕ∞) :=
    edist_le_two_mul_of_maxTvDist_lt_half hP hπ_pos hrev hsupp hmax
  have hconn : G.Connected :=
    (SimpleGraph.connected_iff_exists_forall_reachable G).mpr
      ⟨Classical.arbitrary V, fun y ↦ SimpleGraph.edist_ne_top_iff_reachable.mp
        (ne_top_of_le_ne_top (ENat.natCast_ne_top _) (hed _ y))⟩
  have hdiam : G.diam ≤ 2 * P.mixingTime π ε := by
    obtain ⟨x, y, hxy⟩ := G.exists_dist_eq_diam
    rw [← hxy]
    exact ENat.toNat_le_of_le_natCast (hed x y)
  refine ⟨hconn, hdiam, ?_⟩
  have hreal : (G.diam : ℝ) ≤ (2 : ℝ) * (P.mixingTime π ε : ℝ) := by exact_mod_cast hdiam
  linarith

/-- Primitive reversible Markov chains satisfy `G.diam ≤ 2 * P.mixingTime π ε` for every
`0 < ε < 1 / 2` without an explicit finite-time attainment hypothesis. -/
theorem diam_le_two_mul_mixingTime_of_isPrimitive {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {P : Matrix V V ℝ} {π : V → ℝ} (G : SimpleGraph V)
    (hP : IsStochasticMatrix P) (hPrim : P.IsPrimitive)
    (hπ_prob : IsProbDist π) (hπ_pos : ∀ x : V, 0 < π x)
    (hrev : IsReversibleMeasure P π)
    (hsupp : ∀ {u v : V}, u ≠ v → 0 < P u v → G.Adj u v)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    G.Connected ∧ G.diam ≤ 2 * P.mixingTime π ε ∧
      (G.diam : ℝ) / 2 ≤ (P.mixingTime π ε : ℝ) :=
  diam_le_two_mul_mixingTime_of_isReversibleMeasure G hP hπ_pos hrev hsupp hε1
    ⟨P.mixingTime π ε, hPrim.maxTvDist_mixingTime_le hP (hrev.isStationaryMeasure hP) hπ_prob hε0⟩

/-! ### 2. SSEP and TASEP Markov transition matrices and detailed balance -/

/-- Attempt a single-particle move from site `u` along partial direction `dir` in `x`, rejecting
the proposal if `u ∉ x.sites`, `dir u = none`, or the destination site is already occupied. -/
def ssepMoveAlong {N L : ℕ} (dir : Fin L → Option (Fin L))
    (x : SsepConfig N L) (u : Fin L) : SsepConfig N L :=
  if hu : u ∈ x.sites then
    match dir u with
    | some v =>
      if hv : v ∈ x.sites then x
      else
        ⟨insert v (x.sites.erase u), by
          rw [Finset.card_insert_of_notMem (fun h ↦ hv (Finset.erase_subset _ _ h)),
            Finset.card_erase_of_mem hu, x.card_eq]
          have hpos : 0 < N := x.card_eq ▸ Finset.card_pos.mpr ⟨u, hu⟩
          omega⟩
    | none => x
  else x

private lemma ssepMoveAlong_eq_of_ne {N L : ℕ} (dir : Fin L → Option (Fin L))
    {x y : SsepConfig N L} (hxy : x ≠ y) {u : Fin L} (hu : u ∈ x.sites) :
    ssepMoveAlong dir x u = y ↔
      ∃ v : Fin L, dir u = some v ∧ v ∉ x.sites ∧ y.sites = insert v (x.sites.erase u) := by
  dsimp only [ssepMoveAlong]
  rw [dite_eq_left hu]
  cases hdir : dir u with
  | none =>
    simp [hxy]
  | some v =>
    dsimp only
    by_cases hv : v ∈ x.sites
    · rw [dite_eq_left hv]
      simp [hxy, hv]
    · rw [dite_eq_right hv]
      constructor
      · rintro rfl
        exact ⟨v, rfl, hv, rfl⟩
      · rintro ⟨v', hv', _, hy⟩
        have hvv' : v = v' := Option.some.inj hv'
        subst hvv'
        exact SsepConfig.ext hy.symm

/-- Hard-wall forward site step on `Fin L`. -/
def hardWallFwd (L : ℕ) (u : Fin L) : Option (Fin L) :=
  if h : u.val + 1 < L then some ⟨u.val + 1, h⟩ else none

/-- Hard-wall backward site step on `Fin L`. -/
def hardWallBwd (L : ℕ) (v : Fin L) : Option (Fin L) :=
  if h : 0 < v.val then some ⟨v.val - 1, by omega⟩ else none

/-- Periodic forward site step on `Fin L`. -/
def periodicFwd (L : ℕ) (u : Fin L) : Option (Fin L) :=
  some (nextSite u)

/-- Periodic backward site step on `Fin L`. -/
def periodicBwd (L : ℕ) (v : Fin L) : Option (Fin L) :=
  some (prevSite v)

private lemma hardWallFwd_eq_some_iff (L : ℕ) (u v : Fin L) :
    hardWallFwd L u = some v ↔ u.val + 1 = v.val := by
  dsimp only [hardWallFwd]
  split_ifs with h
  · simp [Fin.ext_iff]
  · simp only [false_iff]
    omega

private lemma hardWallBwd_eq_some_iff (L : ℕ) (v u : Fin L) :
    hardWallBwd L v = some u ↔ u.val + 1 = v.val := by
  dsimp only [hardWallBwd]
  split_ifs with h
  · simp only [Option.some.injEq, Fin.ext_iff]
    omega
  · simp only [false_iff]
    omega

private lemma hardWallFwd_iff_hardWallBwd (L : ℕ) (u v : Fin L) :
    hardWallFwd L u = some v ↔ hardWallBwd L v = some u := by
  rw [hardWallFwd_eq_some_iff, hardWallBwd_eq_some_iff]

private lemma periodicFwd_iff_periodicBwd (L : ℕ) (u v : Fin L) :
    periodicFwd L u = some v ↔ periodicBwd L v = some u := by
  simp only [periodicFwd, periodicBwd, Option.some.injEq]
  exact ⟨fun h ↦ h ▸ prevSite_nextSite u, fun h ↦ h ▸ nextSite_prevSite v⟩

/-- SSEP Markov transition matrix induced by directional maps `fwd` and `bwd`: choose one of
the `N` occupied particles uniformly at random, then propose `fwd` or `bwd` with equal
probability `1 / 2` (`equ:SSEPDefinition`). -/
noncomputable def ssepTransitionMatrix (N L : ℕ) (fwd bwd : Fin L → Option (Fin L)) :
    Matrix (SsepConfig N L) (SsepConfig N L) ℝ :=
  Matrix.of fun x y : SsepConfig N L ↦
    ((1 : ℝ) / (2 * N)) *
      ((∑ u ∈ x.sites, if ssepMoveAlong fwd x u = y then (1 : ℝ) else 0) +
       (∑ u ∈ x.sites, if ssepMoveAlong bwd x u = y then (1 : ℝ) else 0))

/-- Transition matrix of the hard-wall SSEP (`equ:SSEPDefinition`). -/
noncomputable def ssepHardWallMatrix (N L : ℕ) :
    Matrix (SsepConfig N L) (SsepConfig N L) ℝ :=
  ssepTransitionMatrix N L (hardWallFwd L) (hardWallBwd L)

/-- Transition matrix of the periodic SSEP (`equ:SSEPDefinition`). -/
noncomputable def ssepPeriodicMatrix (N L : ℕ) :
    Matrix (SsepConfig N L) (SsepConfig N L) ℝ :=
  ssepTransitionMatrix N L (periodicFwd L) (periodicBwd L)

/-- Uniform probability distribution on `SsepConfig N L`. -/
noncomputable def ssepUniform (N L : ℕ) : SsepConfig N L → ℝ :=
  fun _ ↦ (1 : ℝ) / Fintype.card (SsepConfig N L)

private lemma card_ssepConfig_pos {N L : ℕ} (hNL : N ≤ L) :
    0 < Fintype.card (SsepConfig N L) := by
  rw [card_ssepConfig]
  exact Nat.choose_pos hNL

/-- For `N ≤ L`, `ssepUniform N L` is a finite probability distribution. -/
theorem isProbDist_ssepUniform {N L : ℕ} (hNL : N ≤ L) :
    IsProbDist (ssepUniform N L) := by
  have hpos : (0 : ℝ) < Fintype.card (SsepConfig N L) := by exact_mod_cast card_ssepConfig_pos hNL
  refine ⟨fun _ ↦ by rw [ssepUniform]; positivity, ?_⟩
  simp [ssepUniform, hpos.ne']

/-- For `N ≤ L`, every configuration has strictly positive uniform weight. -/
theorem ssepUniform_pos {N L : ℕ} (hNL : N ≤ L) (x : SsepConfig N L) :
    0 < ssepUniform N L x := by
  have hpos : (0 : ℝ) < Fintype.card (SsepConfig N L) := by exact_mod_cast card_ssepConfig_pos hNL
  simp [ssepUniform, hpos]

/-- For `0 < N`, `ssepTransitionMatrix N L fwd bwd` is row-stochastic. -/
theorem isStochasticMatrix_ssepTransitionMatrix {N L : ℕ} (hN : 0 < N)
    (fwd bwd : Fin L → Option (Fin L)) :
    IsStochasticMatrix (ssepTransitionMatrix N L fwd bwd) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  rw [isStochasticMatrix_iff]
  refine ⟨fun x y ↦ by
    simp only [ssepTransitionMatrix, Matrix.of_apply]
    positivity, fun x ↦ ?_⟩
  simp only [ssepTransitionMatrix, Matrix.of_apply, ← Finset.mul_sum, Finset.sum_add_distrib]
  have hdir : ∀ dir : Fin L → Option (Fin L),
      (∑ y : SsepConfig N L, ∑ u ∈ x.sites, if ssepMoveAlong dir x u = y then (1 : ℝ) else 0) =
        N := by
    intro dir
    rw [Finset.sum_comm]
    have hinner : ∀ u ∈ x.sites,
        (∑ y : SsepConfig N L, if ssepMoveAlong dir x u = y then (1 : ℝ) else 0) = 1 := by
      intro u _
      have heq :
          (∑ y : SsepConfig N L, if ssepMoveAlong dir x u = y then (1 : ℝ) else 0) =
            ∑ y : SsepConfig N L, if y = ssepMoveAlong dir x u then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun y _ ↦ by simp [eq_comm]
      rw [heq, Finset.sum_ite_eq' Finset.univ (ssepMoveAlong dir x u) (fun _ ↦ (1 : ℝ))]
      simp
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, x.card_eq, nsmul_eq_mul, mul_one]
  rw [hdir fwd, hdir bwd]
  field_simp [hNpos.ne']
  ring

private lemma sum_ssepMoveAlong_eq_double_sum {N L : ℕ} (dir : Fin L → Option (Fin L))
    {x y : SsepConfig N L} (hxy : x ≠ y) :
    (∑ u ∈ x.sites, if ssepMoveAlong dir x u = y then (1 : ℝ) else 0) =
      ∑ u ∈ x.sites, ∑ v ∈ y.sites,
        if dir u = some v ∧ v ∉ x.sites ∧ y.sites = insert v (x.sites.erase u)
        then (1 : ℝ) else 0 := by
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  by_cases hmove : ssepMoveAlong dir x u = y
  · rw [ite_eq_left hmove]
    obtain ⟨v, hdir, hvx, hy⟩ := (ssepMoveAlong_eq_of_ne dir hxy hu).mp hmove
    have hvy : v ∈ y.sites := by
      rw [hy]
      exact Finset.mem_insert_self v _
    have huniq : ∀ v' ∈ y.sites,
        (if dir u = some v' ∧ v' ∉ x.sites ∧ y.sites = insert v' (x.sites.erase u)
          then (1 : ℝ) else 0) = if v' = v then (1 : ℝ) else 0 := by
      intro v' _
      by_cases hvv' : v' = v
      · subst hvv'
        simp [hdir, hvx, hy]
      · have hne : dir u ≠ some v' := by
          rw [hdir]
          exact fun h ↦ hvv' (Option.some.inj h).symm
        simp [hne, hvv']
    rw [Finset.sum_congr rfl huniq, Finset.sum_ite_eq' y.sites v (fun _ ↦ (1 : ℝ)),
      ite_eq_left hvy]
  · rw [ite_eq_right hmove]
    symm
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    rw [ite_eq_right]
    intro hcond
    exact hmove ((ssepMoveAlong_eq_of_ne dir hxy hu).mpr ⟨v, hcond⟩)

private lemma move_cond_iff {N L : ℕ} {fwd bwd : Fin L → Option (Fin L)}
    (hinv : ∀ u v : Fin L, fwd u = some v ↔ bwd v = some u)
    {x y : SsepConfig N L} {u v : Fin L} (hu : u ∈ x.sites) (hv : v ∈ y.sites) :
    (fwd u = some v ∧ v ∉ x.sites ∧ y.sites = insert v (x.sites.erase u)) ↔
      (bwd v = some u ∧ u ∉ y.sites ∧ x.sites = insert u (y.sites.erase v)) := by
  have step : ∀ (d₁ d₂ : Fin L → Option (Fin L))
      (hd : ∀ a b, d₁ a = some b → d₂ b = some a)
      (s₁ s₂ : Finset (Fin L)) (a b : Fin L) (ha : a ∈ s₁),
      d₁ a = some b ∧ b ∉ s₁ ∧ s₂ = insert b (s₁.erase a) →
      d₂ b = some a ∧ a ∉ s₂ ∧ s₁ = insert a (s₂.erase b) := by
    rintro d₁ d₂ hd s₁ s₂ a b ha ⟨h1, hbs₁, hs₂⟩
    have hab : a ≠ b := fun h ↦ hbs₁ (h ▸ ha)
    refine ⟨hd a b h1, ?_, ?_⟩
    · rw [hs₂, Finset.mem_insert]
      push Not
      exact ⟨hab, fun h ↦ (Finset.mem_erase.mp h).1 rfl⟩
    · rw [hs₂, Finset.erase_insert (fun h ↦ hbs₁ (Finset.erase_subset _ _ h)),
        Finset.insert_erase ha]
  exact ⟨step fwd bwd (fun a b h ↦ (hinv a b).mp h) x.sites y.sites u v hu,
    step bwd fwd (fun a b h ↦ (hinv b a).mpr h) y.sites x.sites v u hv⟩

/-- When `fwd` and `bwd` are partial inverses, `ssepTransitionMatrix N L fwd bwd` is symmetric. -/
theorem ssepTransitionMatrix_symm (N L : ℕ) {fwd bwd : Fin L → Option (Fin L)}
    (hinv : ∀ u v : Fin L, fwd u = some v ↔ bwd v = some u) (x y : SsepConfig N L) :
    ssepTransitionMatrix N L fwd bwd x y = ssepTransitionMatrix N L fwd bwd y x := by
  rcases eq_or_ne x y with rfl | hxy
  · rfl
  · have hswap : ∀ (d₁ d₂ : Fin L → Option (Fin L))
        (hd : ∀ u v : Fin L, d₁ u = some v ↔ d₂ v = some u) {a b : SsepConfig N L} (hab : a ≠ b),
        (∑ u ∈ a.sites, if ssepMoveAlong d₁ a u = b then (1 : ℝ) else 0) =
          ∑ v ∈ b.sites, if ssepMoveAlong d₂ b v = a then (1 : ℝ) else 0 := by
      intro d₁ d₂ hd a b hab
      rw [sum_ssepMoveAlong_eq_double_sum d₁ hab, sum_ssepMoveAlong_eq_double_sum d₂ hab.symm,
        Finset.sum_comm]
      refine Finset.sum_congr rfl fun v hv ↦ Finset.sum_congr rfl fun u hu ↦ ?_
      simp only [move_cond_iff hd hu hv]
    simp only [ssepTransitionMatrix, Matrix.of_apply]
    rw [hswap fwd bwd hinv hxy, hswap bwd fwd (fun u v ↦ (hinv v u).symm) hxy, add_comm]

/-- Detailed balance of `ssepTransitionMatrix` with respect to `ssepUniform N L`. -/
theorem isReversibleMeasure_ssepTransitionMatrix (N L : ℕ) {fwd bwd : Fin L → Option (Fin L)}
    (hinv : ∀ u v : Fin L, fwd u = some v ↔ bwd v = some u) :
    IsReversibleMeasure (ssepTransitionMatrix N L fwd bwd) (ssepUniform N L) := by
  intro x y
  simp only [ssepUniform]
  rw [ssepTransitionMatrix_symm N L hinv x y]

/-- Double stochasticity of `ssepTransitionMatrix N L fwd bwd` for `0 < N`. -/
theorem ssepTransitionMatrix_mem_doublyStochastic {N L : ℕ} (hN : 0 < N)
    {fwd bwd : Fin L → Option (Fin L)} (hinv : ∀ u v : Fin L, fwd u = some v ↔ bwd v = some u) :
    ssepTransitionMatrix N L fwd bwd ∈ doublyStochastic ℝ (SsepConfig N L) := by
  have hst := isStochasticMatrix_ssepTransitionMatrix (L := L) hN fwd bwd
  rw [mem_doublyStochastic]
  refine ⟨hst.nonneg, ?_, ?_⟩
  · ext x
    simp [Matrix.mulVec, dotProduct, hst.row_sum x]
  · ext y
    simp only [Matrix.vecMul, dotProduct, Pi.one_apply, one_mul]
    simp_rw [ssepTransitionMatrix_symm N L hinv _ y]
    exact hst.row_sum y

private lemma ssepTransitionMatrix_pos_iff {N L : ℕ} (hN : 0 < N)
    {fwd bwd : Fin L → Option (Fin L)} {x y : SsepConfig N L} (hxy : x ≠ y) :
    0 < ssepTransitionMatrix N L fwd bwd x y ↔
      ∃ u v : Fin L, (fwd u = some v ∨ bwd u = some v) ∧
        u ∈ x.sites ∧ v ∉ x.sites ∧ y.sites = insert v (x.sites.erase u) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hpre : (0 : ℝ) < (1 : ℝ) / (2 * N) := by positivity
  simp only [ssepTransitionMatrix, Matrix.of_apply, mul_pos_iff_of_pos_left hpre]
  have hnn1 : 0 ≤ ∑ u ∈ x.sites, if ssepMoveAlong fwd x u = y then (1 : ℝ) else 0 :=
    Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
  have hnn2 : 0 ≤ ∑ u ∈ x.sites, if ssepMoveAlong bwd x u = y then (1 : ℝ) else 0 :=
    Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
  have hsum_pos : ∀ dir : Fin L → Option (Fin L),
      (0 < ∑ u ∈ x.sites, if ssepMoveAlong dir x u = y then (1 : ℝ) else 0) ↔
        ∃ u ∈ x.sites, ssepMoveAlong dir x u = y := by
    intro dir
    constructor
    · intro hpos
      by_contra! hne
      have hzero : (∑ u ∈ x.sites, if ssepMoveAlong dir x u = y then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun u hu ↦ ite_eq_right (hne u hu)
      linarith
    · rintro ⟨u, hu, heq⟩
      have hle : (1 : ℝ) ≤ ∑ u' ∈ x.sites, if ssepMoveAlong dir x u' = y then (1 : ℝ) else 0 := by
        simpa [heq] using Finset.single_le_sum (f := fun u' ↦
          if ssepMoveAlong dir x u' = y then (1 : ℝ) else 0)
          (fun _ _ ↦ by split_ifs <;> norm_num) hu
      linarith
  constructor
  · intro hpos
    have hor : (0 < ∑ u ∈ x.sites, if ssepMoveAlong fwd x u = y then (1 : ℝ) else 0) ∨
        (0 < ∑ u ∈ x.sites, if ssepMoveAlong bwd x u = y then (1 : ℝ) else 0) := by
      by_contra! hle
      linarith
    rcases hor with h1 | h2
    · obtain ⟨u, hu, heq⟩ := (hsum_pos fwd).mp h1
      obtain ⟨v, hdir, hv, hy⟩ := (ssepMoveAlong_eq_of_ne fwd hxy hu).mp heq
      exact ⟨u, v, Or.inl hdir, hu, hv, hy⟩
    · obtain ⟨u, hu, heq⟩ := (hsum_pos bwd).mp h2
      obtain ⟨v, hdir, hv, hy⟩ := (ssepMoveAlong_eq_of_ne bwd hxy hu).mp heq
      exact ⟨u, v, Or.inr hdir, hu, hv, hy⟩
  · rintro ⟨u, v, hdir | hdir, hu, hv, hy⟩
    · have h1 : 0 < ∑ u' ∈ x.sites, if ssepMoveAlong fwd x u' = y then (1 : ℝ) else 0 :=
        (hsum_pos fwd).mpr ⟨u, hu, (ssepMoveAlong_eq_of_ne fwd hxy hu).mpr ⟨v, hdir, hv, hy⟩⟩
      linarith
    · have h2 : 0 < ∑ u' ∈ x.sites, if ssepMoveAlong bwd x u' = y then (1 : ℝ) else 0 :=
        (hsum_pos bwd).mpr ⟨u, hu, (ssepMoveAlong_eq_of_ne bwd hxy hu).mpr ⟨v, hdir, hv, hy⟩⟩
      linarith

/-- For `0 < N`, `ssepHardWallMatrix N L` is row-stochastic. -/
theorem isStochasticMatrix_ssepHardWallMatrix {N L : ℕ} (hN : 0 < N) :
    IsStochasticMatrix (ssepHardWallMatrix N L) :=
  isStochasticMatrix_ssepTransitionMatrix hN _ _

/-- Detailed balance of `ssepHardWallMatrix N L` with respect to `ssepUniform N L`. -/
theorem isReversibleMeasure_ssepHardWallMatrix (N L : ℕ) :
    IsReversibleMeasure (ssepHardWallMatrix N L) (ssepUniform N L) :=
  isReversibleMeasure_ssepTransitionMatrix N L (hardWallFwd_iff_hardWallBwd L)

/-- Double stochasticity of `ssepHardWallMatrix N L` for `0 < N`. -/
theorem ssepHardWallMatrix_mem_doublyStochastic {N L : ℕ} (hN : 0 < N) :
    ssepHardWallMatrix N L ∈ doublyStochastic ℝ (SsepConfig N L) :=
  ssepTransitionMatrix_mem_doublyStochastic hN (hardWallFwd_iff_hardWallBwd L)

/-- Off-diagonal positive transitions of `ssepHardWallMatrix N L` coincide with edges of
`ssepHardWallGraph N L`. -/
theorem ssepHardWallMatrix_pos_iff_adj {N L : ℕ} (hN : 0 < N)
    {x y : SsepConfig N L} (hxy : x ≠ y) :
    0 < ssepHardWallMatrix N L x y ↔ (ssepHardWallGraph N L).Adj x y := by
  rw [ssepHardWallMatrix, ssepTransitionMatrix_pos_iff hN hxy, ssepHardWallGraph_adj]
  simp only [hardWallFwd_eq_some_iff, hardWallBwd_eq_some_iff]

/-- For `0 < N`, `ssepPeriodicMatrix N L` is row-stochastic. -/
theorem isStochasticMatrix_ssepPeriodicMatrix {N L : ℕ} (hN : 0 < N) :
    IsStochasticMatrix (ssepPeriodicMatrix N L) :=
  isStochasticMatrix_ssepTransitionMatrix hN _ _

/-- Detailed balance of `ssepPeriodicMatrix N L` with respect to `ssepUniform N L`. -/
theorem isReversibleMeasure_ssepPeriodicMatrix (N L : ℕ) :
    IsReversibleMeasure (ssepPeriodicMatrix N L) (ssepUniform N L) :=
  isReversibleMeasure_ssepTransitionMatrix N L (periodicFwd_iff_periodicBwd L)

/-- Double stochasticity of `ssepPeriodicMatrix N L` for `0 < N`. -/
theorem ssepPeriodicMatrix_mem_doublyStochastic {N L : ℕ} (hN : 0 < N) :
    ssepPeriodicMatrix N L ∈ doublyStochastic ℝ (SsepConfig N L) :=
  ssepTransitionMatrix_mem_doublyStochastic hN (periodicFwd_iff_periodicBwd L)

/-- Off-diagonal positive transitions of `ssepPeriodicMatrix N L` coincide with edges of
`ssepPeriodicGraph N L`. -/
theorem ssepPeriodicMatrix_pos_iff_adj {N L : ℕ} (hN : 0 < N)
    {x y : SsepConfig N L} (hxy : x ≠ y) :
    0 < ssepPeriodicMatrix N L x y ↔ (ssepPeriodicGraph N L).Adj x y := by
  rw [ssepPeriodicMatrix, ssepTransitionMatrix_pos_iff hN hxy, ssepPeriodicGraph_adj]
  simp only [periodicFwd, periodicBwd, Option.some.injEq]
  constructor <;> rintro ⟨u, v, huv | huv, hu, hv, hy⟩
  · exact ⟨u, v, Or.inl (by rw [← huv]; rfl), hu, hv, hy⟩
  · have h1 : nextSite v = u := (congrArg nextSite huv.symm).trans (nextSite_prevSite u)
    exact ⟨u, v, Or.inr (congrArg Fin.val h1.symm), hu, hv, hy⟩
  · exact ⟨u, v, Or.inl (Fin.ext huv.symm), hu, hv, hy⟩
  · have h1 : nextSite v = u := Fin.ext huv.symm
    exact ⟨u, v, Or.inr (h1 ▸ prevSite_nextSite v), hu, hv, hy⟩

/-- Periodic TASEP Markov transition matrix (`equ:TASEPDefinition`): choose one of the `N`
particles uniformly at random and propose a clockwise forward step. -/
noncomputable def tasepMatrix (N L : ℕ) : Matrix (SsepConfig N L) (SsepConfig N L) ℝ :=
  Matrix.of fun x y : SsepConfig N L ↦
    ((1 : ℝ) / N) * ∑ u ∈ x.sites, if ssepMoveAlong (periodicFwd L) x u = y then (1 : ℝ) else 0

private def liftedConfigSigmaEquiv (N L : ℕ) :
    LiftedTasepConfig N L ≃ Σ x : SsepConfig N L, {u : Fin L // u ∈ x.sites} where
  toFun c := ⟨c.config, ⟨c.active, c.active_mem⟩⟩
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma ssepMoveAlong_periodicFwd_eq_forwardStep {N L : ℕ} (c : LiftedTasepConfig N L) :
    ssepMoveAlong (periodicFwd L) c.config c.active = (forwardStep c).config := by
  dsimp only [ssepMoveAlong, periodicFwd]
  rw [dite_eq_left c.active_mem]
  by_cases hb : nextSite c.active ∈ c.config.sites
  · rw [dite_eq_left hb, forwardStep_coe, forwardStepFun_of_mem hb]
  · rw [dite_eq_right hb, forwardStep_coe]
    have hfb := forwardStepFun_of_notMem hb
    exact SsepConfig.ext hfb.1.symm

/-- For `0 < N`, `tasepMatrix N L` is row-stochastic. -/
theorem isStochasticMatrix_tasepMatrix {N L : ℕ} (hN : 0 < N) :
    IsStochasticMatrix (tasepMatrix N L) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  rw [isStochasticMatrix_iff]
  refine ⟨fun x y ↦ by dsimp [tasepMatrix]; positivity, fun x ↦ ?_⟩
  simp only [tasepMatrix, Matrix.of_apply, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ u ∈ x.sites,
      (∑ y : SsepConfig N L, if ssepMoveAlong (periodicFwd L) x u = y then (1 : ℝ) else 0) =
        1 := by
    intro u _
    have heq :
        (∑ y : SsepConfig N L, if ssepMoveAlong (periodicFwd L) x u = y then (1 : ℝ) else 0) =
          ∑ y : SsepConfig N L,
            if y = ssepMoveAlong (periodicFwd L) x u then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun y _ ↦ by simp [eq_comm]
    rw [heq, Finset.sum_ite_eq' Finset.univ (ssepMoveAlong (periodicFwd L) x u) (fun _ ↦ (1 : ℝ))]
    simp
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, x.card_eq, nsmul_eq_mul, mul_one]
  field_simp [hNpos.ne']

/-- For `0 < N`, `tasepMatrix N L` is doubly stochastic (`equ:TASEPDefinition`). -/
theorem tasepMatrix_mem_doublyStochastic {N L : ℕ} (hN : 0 < N) :
    tasepMatrix N L ∈ doublyStochastic ℝ (SsepConfig N L) := by
  have hst := isStochasticMatrix_tasepMatrix (L := L) hN
  rw [mem_doublyStochastic]
  refine ⟨hst.nonneg, ?_, ?_⟩
  · ext x
    simp [Matrix.mulVec, dotProduct, hst.row_sum x]
  · ext y
    simp only [Matrix.vecMul, dotProduct, Pi.one_apply, one_mul, tasepMatrix, Matrix.of_apply,
      ← Finset.mul_sum]
    have hsum1 :
        (∑ x : SsepConfig N L, ∑ u ∈ x.sites,
            if ssepMoveAlong (periodicFwd L) x u = y then (1 : ℝ) else 0) =
          ∑ p : Σ x : SsepConfig N L, {u : Fin L // u ∈ x.sites},
            if ssepMoveAlong (periodicFwd L) p.1 p.2.1 = y then (1 : ℝ) else 0 := by
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      exact (Finset.sum_coe_sort x.sites (fun u ↦
        if ssepMoveAlong (periodicFwd L) x u = y then (1 : ℝ) else 0)).symm
    have hsum2 :
        (∑ p : Σ x : SsepConfig N L, {u : Fin L // u ∈ x.sites},
            if ssepMoveAlong (periodicFwd L) p.1 p.2.1 = y then (1 : ℝ) else 0) =
          ∑ c : LiftedTasepConfig N L,
            if (forwardStep c).config = y then (1 : ℝ) else 0 := by
      refine Fintype.sum_equiv (liftedConfigSigmaEquiv N L).symm _ _ fun p ↦ ?_
      rw [ssepMoveAlong_periodicFwd_eq_forwardStep ⟨p.1, p.2.1, p.2.2⟩]
      rfl
    have hsum3 :
        (∑ c : LiftedTasepConfig N L, if (forwardStep c).config = y then (1 : ℝ) else 0) =
          ∑ c : LiftedTasepConfig N L, if c.config = y then (1 : ℝ) else 0 :=
      Fintype.sum_equiv (forwardStep (N := N) (L := L)) _ _ fun c ↦ rfl
    have hsum4a :
        (∑ c : LiftedTasepConfig N L, if c.config = y then (1 : ℝ) else 0) =
          ∑ p : Σ x : SsepConfig N L, {u : Fin L // u ∈ x.sites},
            if p.1 = y then (1 : ℝ) else 0 :=
      Fintype.sum_equiv (liftedConfigSigmaEquiv N L) _ _ fun _ ↦ rfl
    have hsum4b :
        (∑ p : Σ x : SsepConfig N L, {u : Fin L // u ∈ x.sites},
            if p.1 = y then (1 : ℝ) else 0) = N := by
      rw [Fintype.sum_sigma]
      have hinner : ∀ x : SsepConfig N L,
          (∑ u : {u : Fin L // u ∈ x.sites},
              if (⟨x, u⟩ : Σ a : SsepConfig N L, {b : Fin L // b ∈ a.sites}).1 = y
              then (1 : ℝ) else 0) =
            if x = y then (N : ℝ) else 0 := by
        intro x
        by_cases hxy : x = y
        · simp [hxy, y.card_eq]
        · simp [hxy]
      rw [Finset.sum_congr rfl (fun x _ ↦ hinner x),
        Finset.sum_ite_eq' Finset.univ y (fun _ ↦ (N : ℝ))]
      simp
    rw [hsum1, hsum2, hsum3, hsum4a, hsum4b]
    have hNpos : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    field_simp [hNpos]

/-- For `0 < N`, `ssepUniform N L` is stationary for `tasepMatrix N L`. -/
theorem isStationaryMeasure_tasepMatrix {N L : ℕ} (hN : 0 < N) :
    IsStationaryMeasure (tasepMatrix N L) (ssepUniform N L) := by
  have hds := tasepMatrix_mem_doublyStochastic (L := L) hN
  ext y
  simp only [Matrix.vecMul, dotProduct, ssepUniform]
  have hcol := sum_col_of_mem_doublyStochastic hds y
  calc
    ∑ x : SsepConfig N L, (1 : ℝ) / Fintype.card (SsepConfig N L) * tasepMatrix N L x y
      = ((1 : ℝ) / Fintype.card (SsepConfig N L)) * ∑ x : SsepConfig N L, tasepMatrix N L x y := by
          rw [← Finset.mul_sum]
    _ = (1 : ℝ) / Fintype.card (SsepConfig N L) := by rw [hcol, mul_one]

/-! ### 3. SSEP mixing-time diameter lower bounds -/

private lemma isPrimitive_lazyChain_of_graph {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) {P : Matrix V V ℝ}
    (hP : IsStochasticMatrix P) (hsupp : ∀ {u v : V}, G.Adj u v → 0 < P u v) :
    P.lazyChain.IsPrimitive := by
  have hst := Matrix.isStochasticMatrix_lazyChain hP
  have hdiag : ∀ (a : V) (k : ℕ), 1 ≤ k → 0 < (P.lazyChain ^ k) a a := by
    intro a k hk
    induction k with
    | zero => omega
    | succ k ih =>
      rcases eq_or_ne k 0 with rfl | hk0
      · simp only [zero_add, pow_one, Matrix.lazyChain_apply, ↓reduceIte]
        linarith [hP.nonneg a a]
      · rw [pow_succ, Matrix.mul_apply]
        have h1 : 0 < (P.lazyChain ^ k) a a := ih (by omega)
        have h2 : 0 < P.lazyChain a a := by
          rw [Matrix.lazyChain_apply, ite_eq_left rfl]
          linarith [hP.nonneg a a]
        have hterm : 0 < (P.lazyChain ^ k) a a * P.lazyChain a a := mul_pos h1 h2
        have hle : (P.lazyChain ^ k) a a * P.lazyChain a a ≤
            ∑ z : V, (P.lazyChain ^ k) a z * P.lazyChain z a :=
          Finset.single_le_sum
            (f := fun z ↦ (P.lazyChain ^ k) a z * P.lazyChain z a)
            (fun z _ ↦ mul_nonneg ((hst.pow k).nonneg a z) (hst.nonneg z a))
            (Finset.mem_univ a)
        linarith
  rw [Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic]
  refine ⟨?_, fun x ↦ ⟨1, fun k hk ↦ hdiag x k hk⟩⟩
  rw [Matrix.isIrreducible_iff_exists_pow_pos hst.nonneg]
  intro i j
  obtain ⟨w⟩ := hconn i j
  have hwalk : ∀ {a b : V} (q : G.Walk a b), 0 < (P.lazyChain ^ (q.length + 1)) a b := by
    intro a b q
    induction q with
    | nil =>
      simp only [SimpleGraph.Walk.length_nil, zero_add]
      exact hdiag _ 1 le_rfl
    | @cons u v c huv q' ih =>
      rw [SimpleGraph.Walk.length_cons, Nat.add_comm (q'.length + 1) 1, pow_add, pow_one,
        Matrix.mul_apply]
      have huv_pos : 0 < P.lazyChain u v := by
        rw [Matrix.lazyChain_apply, ite_eq_right huv.ne]
        linarith [hsupp huv]
      have hterm : 0 < P.lazyChain u v * (P.lazyChain ^ (q'.length + 1)) v c :=
        mul_pos huv_pos ih
      have hle : P.lazyChain u v * (P.lazyChain ^ (q'.length + 1)) v c ≤
          ∑ z : V, P.lazyChain u z * (P.lazyChain ^ (q'.length + 1)) z c :=
        Finset.single_le_sum (f := fun z ↦ P.lazyChain u z * (P.lazyChain ^ (q'.length + 1)) z c)
          (fun z _ ↦ mul_nonneg (hst.nonneg u z) ((hst.pow (q'.length + 1)).nonneg z c))
          (Finset.mem_univ v)
      linarith
  exact ⟨w.length + 1, Nat.succ_pos _, hwalk w⟩

/-- Hard-wall SSEP diameter lower bound on the total variation mixing time (`sec:Diameter`,
`equ:SSEPHardWall`): for `0 < N ≤ L` and `ε < 1 / 2`,
`N * (L - N) ≤ 2 * (ssepHardWallMatrix N L).mixingTime (ssepUniform N L) ε`. -/
theorem ssepHardWall_diam_le_two_mul_mixingTime {N L : ℕ} (hN : 0 < N) (hNL : N ≤ L)
    {ε : ℝ} (hε : ε < 1 / 2)
    (hmix : ∃ t : ℕ, (ssepHardWallMatrix N L).maxTvDist (ssepUniform N L) t ≤ ε) :
    N * (L - N) ≤ 2 * (ssepHardWallMatrix N L).mixingTime (ssepUniform N L) ε ∧
      ((N * (L - N) : ℕ) : ℝ) / 2 ≤
        ((ssepHardWallMatrix N L).mixingTime (ssepUniform N L) ε : ℝ) := by
  have : Nonempty (SsepConfig N L) := ⟨ssepLeftPacked N L hNL⟩
  have hres := diam_le_two_mul_mixingTime_of_isReversibleMeasure (ssepHardWallGraph N L)
    (isStochasticMatrix_ssepHardWallMatrix hN) (ssepUniform_pos hNL)
    (isReversibleMeasure_ssepHardWallMatrix N L)
    (fun hne hpos ↦ (ssepHardWallMatrix_pos_iff_adj hN hne).mp hpos) hε hmix
  have hdiam : (ssepHardWallGraph N L).diam = N * (L - N) :=
    (ssepHardWallGraph_diam hNL).2
  rw [hdiam] at hres
  exact ⟨hres.2.1, hres.2.2⟩

/-- Unconditional mixing-time diameter lower bound for the lazy hard-wall SSEP chain for all
`0 < N ≤ L` and `0 < ε < 1 / 2` (`sec:Diameter`, `equ:SSEPHardWall`). -/
theorem ssepHardWall_lazyChain_diam_le_two_mul_mixingTime {N L : ℕ} (hN : 0 < N) (hNL : N ≤ L)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    N * (L - N) ≤ 2 * (ssepHardWallMatrix N L).lazyChain.mixingTime (ssepUniform N L) ε ∧
      ((N * (L - N) : ℕ) : ℝ) / 2 ≤
        ((ssepHardWallMatrix N L).lazyChain.mixingTime (ssepUniform N L) ε : ℝ) := by
  have : Nonempty (SsepConfig N L) := ⟨ssepLeftPacked N L hNL⟩
  have hP := isStochasticMatrix_ssepHardWallMatrix (L := L) hN
  have hPrim : (ssepHardWallMatrix N L).lazyChain.IsPrimitive :=
    isPrimitive_lazyChain_of_graph (ssepHardWallGraph_connected hNL) hP
      (fun hadj ↦ (ssepHardWallMatrix_pos_iff_adj hN hadj.ne).mpr hadj)
  have hsupp : ∀ {u v : SsepConfig N L},
      u ≠ v → 0 < (ssepHardWallMatrix N L).lazyChain u v → (ssepHardWallGraph N L).Adj u v := by
    intro u v huv hpos
    rw [Matrix.lazyChain_apply, ite_eq_right huv] at hpos
    exact (ssepHardWallMatrix_pos_iff_adj hN huv).mp (by linarith)
  have hres := diam_le_two_mul_mixingTime_of_isPrimitive (ssepHardWallGraph N L)
    (Matrix.isStochasticMatrix_lazyChain hP) hPrim (isProbDist_ssepUniform hNL)
    (ssepUniform_pos hNL)
    (Matrix.isReversibleMeasure_lazyChain (isReversibleMeasure_ssepHardWallMatrix N L))
    hsupp hε0 hε1
  have hdiam : (ssepHardWallGraph N L).diam = N * (L - N) :=
    (ssepHardWallGraph_diam hNL).2
  rw [hdiam] at hres
  exact ⟨hres.2.1, hres.2.2⟩

/-- Periodic SSEP diameter lower bound on the total variation mixing time (`sec:Diameter`,
`equ:SSEPPeriodic`): for `0 < N ≤ L` and `ε < 1 / 2`,
`(N * (L - N) + 1) / 2 ≤ 2 * (ssepPeriodicMatrix N L).mixingTime (ssepUniform N L) ε`. -/
theorem ssepPeriodic_diam_le_two_mul_mixingTime {N L : ℕ} (hN : 0 < N) (hNL : N ≤ L)
    {ε : ℝ} (hε : ε < 1 / 2)
    (hmix : ∃ t : ℕ, (ssepPeriodicMatrix N L).maxTvDist (ssepUniform N L) t ≤ ε) :
    (N * (L - N) + 1) / 2 ≤ 2 * (ssepPeriodicMatrix N L).mixingTime (ssepUniform N L) ε ∧
      (((N * (L - N) + 1) / 2 : ℕ) : ℝ) / 2 ≤
        ((ssepPeriodicMatrix N L).mixingTime (ssepUniform N L) ε : ℝ) := by
  have : Nonempty (SsepConfig N L) := ⟨ssepLeftPacked N L hNL⟩
  have hres := diam_le_two_mul_mixingTime_of_isReversibleMeasure (ssepPeriodicGraph N L)
    (isStochasticMatrix_ssepPeriodicMatrix hN) (ssepUniform_pos hNL)
    (isReversibleMeasure_ssepPeriodicMatrix N L)
    (fun hne hpos ↦ (ssepPeriodicMatrix_pos_iff_adj hN hne).mp hpos) hε hmix
  have hdiam : (ssepPeriodicGraph N L).diam = (N * (L - N) + 1) / 2 :=
    (ssepPeriodicGraph_diam hNL).2
  rw [hdiam] at hres
  exact ⟨hres.2.1, hres.2.2⟩

/-- Unconditional mixing-time diameter lower bound for the lazy periodic SSEP chain for all
`0 < N ≤ L` and `0 < ε < 1 / 2` (`sec:Diameter`, `equ:SSEPPeriodic`). -/
theorem ssepPeriodic_lazyChain_diam_le_two_mul_mixingTime {N L : ℕ} (hN : 0 < N) (hNL : N ≤ L)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    (N * (L - N) + 1) / 2 ≤
        2 * (ssepPeriodicMatrix N L).lazyChain.mixingTime (ssepUniform N L) ε ∧
      (((N * (L - N) + 1) / 2 : ℕ) : ℝ) / 2 ≤
        ((ssepPeriodicMatrix N L).lazyChain.mixingTime (ssepUniform N L) ε : ℝ) := by
  have : Nonempty (SsepConfig N L) := ⟨ssepLeftPacked N L hNL⟩
  have hP := isStochasticMatrix_ssepPeriodicMatrix (L := L) hN
  have hPrim : (ssepPeriodicMatrix N L).lazyChain.IsPrimitive :=
    isPrimitive_lazyChain_of_graph (ssepPeriodicGraph_connected hNL) hP
      (fun hadj ↦ (ssepPeriodicMatrix_pos_iff_adj hN hadj.ne).mpr hadj)
  have hsupp : ∀ {u v : SsepConfig N L},
      u ≠ v → 0 < (ssepPeriodicMatrix N L).lazyChain u v → (ssepPeriodicGraph N L).Adj u v := by
    intro u v huv hpos
    rw [Matrix.lazyChain_apply, ite_eq_right huv] at hpos
    exact (ssepPeriodicMatrix_pos_iff_adj hN huv).mp (by linarith)
  have hres := diam_le_two_mul_mixingTime_of_isPrimitive (ssepPeriodicGraph N L)
    (Matrix.isStochasticMatrix_lazyChain hP) hPrim (isProbDist_ssepUniform hNL)
    (ssepUniform_pos hNL)
    (Matrix.isReversibleMeasure_lazyChain (isReversibleMeasure_ssepPeriodicMatrix N L))
    hsupp hε0 hε1
  have hdiam : (ssepPeriodicGraph N L).diam = (N * (L - N) + 1) / 2 :=
    (ssepPeriodicGraph_diam hNL).2
  rw [hdiam] at hres
  exact ⟨hres.2.1, hres.2.2⟩

/-- Concrete witness of the hard-wall and periodic SSEP mixing-time diameter lower bounds at
`N = 2, L = 5, ε = 1 / 4`: `6 ≤ 2 * t_mix` (hard-wall) and `3 ≤ 2 * t_mix` (periodic). -/
theorem ssep_mixingTime_witness_two_five :
    6 ≤ 2 * (ssepHardWallMatrix 2 5).lazyChain.mixingTime (ssepUniform 2 5) (1 / 4) ∧
      3 ≤ 2 * (ssepPeriodicMatrix 2 5).lazyChain.mixingTime (ssepUniform 2 5) (1 / 4) := by
  have h1 := (ssepHardWall_lazyChain_diam_le_two_mul_mixingTime
    (by decide : 0 < 2) (by decide : 2 ≤ 5)
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1 / 2)).1
  have h2 := (ssepPeriodic_lazyChain_diam_le_two_mul_mixingTime
    (by decide : 0 < 2) (by decide : 2 ≤ 5)
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1 / 2)).1
  exact ⟨by simpa using h1, by simpa using h2⟩

end Papers.arxiv_2311_17346

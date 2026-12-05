module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu. M. Poluektov, A. A. Soroka, "Quantum
   distribution functions in systems with an arbitrary number of particles", arXiv:2311.03003
   (v1), https://arxiv.org/abs/2311.03003. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_03003.Bose
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Prod

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Section 3 (Thermodynamics): Multi-Level Bose Observables and Grand Potential

Formalizes the Fig. 2 comparison with the Bose–Einstein distribution, multi-level Bose
observables and Lagrange optimality, finite partial-occupation levels `\label{31}`, and the
grand thermodynamic potential differential `dΩ = -S dT - N dμ` of `arXiv:2311.03003v1` under
standard Lean axioms.

## Main declarations

* `boseGammaTheta_lt_log_one_add_div`, `boseExactDist_lt_boseEinsteinDist`: exact vs. standard
  Bose–Einstein comparison inequalities (Fig. 2).
* `sum_boseCombinatorialEntropy`, `boseTotalParticles`, `boseTotalEnergy`, `boseTotalEntropy`,
  `boseEqDist`, `boseEqParticles`, `boseEqEnergy`, `boseEqEntropy`: multi-level combinatorial and
  equilibrium Bose observables.
* `hasDerivAt_boseLagrangian_update`, `boseLagrangian_update_stationary_iff`,
  `boseExactDist_lagrangian_isMaxOn`, `boseEqDist_lagrangian_isMaxOn`: multi-level entropy
  Lagrangian stationarity and global maximization.
* `bosePartialLevels`, `mem_bosePartialLevels_iff`, `bosePartialLevels_mono_T`,
  `finite_bosePartialLevels`, `finite_bosePartialLevels_of_bddAbove`: partially occupied energy
  levels, monotonicity in `T`, and finiteness.
* `boseGrandPotential`, `boseMassieuPhi`, `hasDerivAt_boseMassieuPhi`,
  `hasFDerivAt_boseGrandPotential`, `hasDerivAt_boseGrandPotential_T`,
  `hasDerivAt_boseGrandPotential_mu`: grand thermodynamic potential and `dΩ = -S dT - N dμ`.

## Source correspondence

* Fig. 2 and `\label{24}`, `\label{28}` (`Q-distribution-functions_2.tex:449-484`):
  `boseGammaTheta_lt_log_one_add_div`, `boseExactDist_lt_boseEinsteinDist`.
* Multi-level observables `\label{06}`–`\label{08}`, `\label{27}`
  (`Q-distribution-functions_2.tex:132-153, 360-371, 421-438`):
  `sum_boseCombinatorialEntropy`, `boseTotalParticles`, `boseTotalEnergy`, `boseTotalEntropy`,
  `boseEqDist`, `boseEqParticles`, `boseEqEnergy`, `boseEqEntropy`,
  `hasDerivAt_boseLagrangian_update`, `boseExactDist_lagrangian_isMaxOn`.
* Finite partial-occupation levels `\label{31}` (`Q-distribution-functions_2.tex:497-508`):
  `bosePartialLevels`, `mem_bosePartialLevels_iff`, `bosePartialLevels_mono_T`,
  `finite_bosePartialLevels`, `finite_bosePartialLevels_of_bddAbove`.
* Grand thermodynamic potential (`Q-distribution-functions_2.tex:322-331, 497-508`):
  `boseGrandPotential`, `boseMassieuPhi`, `hasDerivAt_boseMassieuPhi`,
  `hasFDerivAt_boseGrandPotential`, `hasDerivAt_boseGrandPotential_T`,
  `hasDerivAt_boseGrandPotential_mu`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_03003

open Filter Real Set Topology
open scoped Nat

/-! ### Exact vs. Bose–Einstein comparison (Fig. 2) -/

private theorem polygamma_one_add_one_lt_inv {t : ℝ} (ht : 0 < t) :
    polygamma 1 (t + 1) < 1 / t := by
  have hs : HasSum (fun k : ℕ ↦ 1 / (t + 1 + k) ^ 2) (polygamma 1 (t + 1)) :=
    (hasSum_polygamma_of_pos (m := 1) le_rfl (by positivity)).congr_fun fun k ↦ by
      simp [add_assoc]
  let δ : ℝ := (1 / t - 1 / (t + 1)) - 1 / (t + 1) ^ 2
  have hδ : 0 < δ := by
    have heq : δ = 1 / (t * (t + 1) ^ 2) := by
      dsimp [δ]; field_simp [ht.ne', (by positivity : t + 1 ≠ 0)]; ring
    rw [heq]; positivity
  refine lt_of_le_of_lt (le_of_tendsto hs.tendsto_sum_nat ?_) (sub_lt_self (1 / t) hδ)
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hN
  have hsplit : ∑ k ∈ Finset.range (M + 1), 1 / (t + 1 + k) ^ 2 =
      1 / (t + 1) ^ 2 + ∑ k ∈ Finset.range M, 1 / (t + 1 + ((k + 1 : ℕ) : ℝ)) ^ 2 := by
    rw [Finset.sum_range_succ', Nat.cast_zero, add_zero, add_comm]
  have hbound : ∑ k ∈ Finset.range M, 1 / (t + 1 + ((k + 1 : ℕ) : ℝ)) ^ 2 ≤
      ∑ k ∈ Finset.range M, (1 / (t + 1 + k) - 1 / (t + 1 + ((k + 1 : ℕ) : ℝ))) := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have htk : 0 < t + 1 + k := by positivity
    have htk1 : 0 < t + 1 + ((k + 1 : ℕ) : ℝ) := by positivity
    rw [show (1 : ℝ) / (t + 1 + k) - 1 / (t + 1 + ((k + 1 : ℕ) : ℝ)) =
        1 / ((t + 1 + k) * (t + 1 + ((k + 1 : ℕ) : ℝ))) by
      field_simp [htk.ne', htk1.ne']; push_cast; ring]
    exact div_le_div_of_nonneg_left zero_le_one (mul_pos htk htk1) (by push_cast; nlinarith)
  have htele : ∑ k ∈ Finset.range M,
      (1 / (t + 1 + k) - 1 / (t + 1 + ((k + 1 : ℕ) : ℝ))) =
      1 / (t + 1) - 1 / (t + 1 + M) := by
    have h := Finset.sum_range_sub' (fun k : ℕ ↦ 1 / (t + 1 + (k : ℝ))) M
    simpa [Nat.cast_zero, add_zero] using h
  have hlast : 0 < 1 / (t + 1 + (M : ℝ)) := by positivity
  linarith

private theorem strictAntiOn_digamma_add_one_sub_log :
    StrictAntiOn (fun t : ℝ ↦ digamma (t + 1) - log t) (Ioi 0) := by
  have hd : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt (fun x : ℝ ↦ digamma (x + 1) - log x) (polygamma 1 (t + 1) - 1 / t) t := by
    intro t (ht : 0 < t)
    have h1 : HasDerivAt (fun x : ℝ ↦ digamma (x + 1)) (polygamma 1 (t + 1)) t := by
      simpa [Function.comp_def] using
        (hasDerivAt_digamma_of_pos (by positivity : 0 < t + 1)).comp t
          ((hasDerivAt_id t).add_const 1)
    have h2 : HasDerivAt log (1 / t) t := by simpa [one_div] using hasDerivAt_log ht.ne'
    exact h1.fun_sub h2
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt) fun t ht ↦ ?_
  rw [interior_Ioi] at ht
  rw [(hd t ht).deriv]
  exact sub_neg.mpr (polygamma_one_add_one_lt_inv ht)

/-- For degeneracy `z > 1` and occupation `n > 0`, the exact Bose function
`boseGammaTheta z n` lies strictly below `ln ((1 + n) / n)`. -/
theorem boseGammaTheta_lt_log_one_add_div {z n : ℝ} (hz : 1 < z) (hn : 0 < n) :
    boseGammaTheta z n < log ((1 + n) / n) := by
  have hzn : 0 < z * n := by positivity
  have hlt_t : z * n < z * n + z - 1 := by linarith
  have hanti := strictAntiOn_digamma_add_one_sub_log hzn (hzn.trans hlt_t) hlt_t
  dsimp only at hanti
  have heq : z * n + z - 1 + 1 = z * n + z := by ring
  rw [heq] at hanti
  have hlog_lt : log ((z * n + z - 1) / (z * n)) < log ((1 + n) / n) := by
    refine log_lt_log (div_pos (by linarith) hzn) ?_
    rw [div_lt_div_iff₀ hzn hn]
    nlinarith
  rw [boseGammaTheta_apply]
  rw [log_div (by linarith : z * n + z - 1 ≠ 0) hzn.ne'] at hlog_lt
  linarith

/-- For degeneracy `z > 1` and parameter `θ > 0`, the exact Bose distribution lies strictly
below the standard Bose–Einstein distribution. -/
theorem boseExactDist_lt_boseEinsteinDist {z θ : ℝ} (hz : 1 < z) (hθ : 0 < θ) :
    boseExactDist z θ < boseEinsteinDist θ := by
  by_cases hθm : θ < boseThetaMax z
  · have hn : 0 < boseExactDist z θ := (boseExactDist_pos_iff hz).mpr ⟨hθ, hθm⟩
    have hn0 : 0 < boseEinsteinDist θ := boseEinsteinDist_pos hθ
    have hgt := boseGammaTheta_lt_log_one_add_div hz hn
    rw [boseGammaTheta_boseExactDist hz hθ hθm] at hgt
    have hbe := log_one_add_div_boseEinsteinDist hθ
    by_contra hle
    have hle' := not_lt.mp hle
    have hdiv : (1 + boseExactDist z θ) / boseExactDist z θ ≤
        (1 + boseEinsteinDist θ) / boseEinsteinDist θ := by
      rw [div_le_div_iff₀ hn hn0]
      nlinarith
    linarith [log_le_log (div_pos (by linarith) hn) hdiv]
  · rw [boseExactDist_eq_zero_of_boseThetaMax_le z (not_lt.mp hθm)]
    exact boseEinsteinDist_pos hθ

/-! ### Multi-level Bose observables and Lagrange stationarity -/

/-- Multi-level combinatorial Bose entropy equals the sum of level entropies and factorial log
differences. -/
theorem sum_boseCombinatorialEntropy {ι : Type*} (s : Finset ι) (z N : ι → ℕ)
    (hz : ∀ j ∈ s, 1 ≤ z j) :
    log (∏ j ∈ s, (boseStatWeight (z j) (N j) : ℝ)) =
        ∑ j ∈ s, boseCombinatorialEntropy (z j) (N j) ∧
      ∑ j ∈ s, boseCombinatorialEntropy (z j) (N j) =
        ∑ j ∈ s, (log ((z j + N j - 1)! : ℝ) - log ((N j)! : ℝ) - log ((z j - 1)! : ℝ)) :=
  ⟨by simpa only [boseCombinatorialEntropy_def] using
      log_prod fun j hj ↦ by exact_mod_cast (boseStatWeight_pos (hz j hj) (N j)).ne',
    Finset.sum_congr rfl fun j hj ↦ boseCombinatorialEntropy_eq_log_factorial (hz j hj)⟩

/-- Total particle number `N = ∑ j ∈ s, z j * n j` across energy levels `s`. -/
def boseTotalParticles {ι : Type*} (s : Finset ι) (z n : ι → ℝ) : ℝ :=
  ∑ j ∈ s, z j * n j

/-- Definitional equality for `boseTotalParticles`. -/
theorem boseTotalParticles_def {ι : Type*} :
    @boseTotalParticles ι = fun s z n ↦ ∑ j ∈ s, z j * n j := by rfl

/-- Applied formula for `boseTotalParticles`. -/
@[simp] theorem boseTotalParticles_apply {ι : Type*} (s : Finset ι) (z n : ι → ℝ) :
    boseTotalParticles s z n = ∑ j ∈ s, z j * n j := by rfl

/-- Total energy `E = ∑ j ∈ s, ε j * (z j * n j)` across energy levels `s`. -/
def boseTotalEnergy {ι : Type*} (s : Finset ι) (ε z n : ι → ℝ) : ℝ :=
  ∑ j ∈ s, ε j * (z j * n j)

/-- Definitional equality for `boseTotalEnergy`. -/
theorem boseTotalEnergy_def {ι : Type*} :
    @boseTotalEnergy ι = fun s ε z n ↦ ∑ j ∈ s, ε j * (z j * n j) := by rfl

/-- Applied formula for `boseTotalEnergy`. -/
@[simp] theorem boseTotalEnergy_apply {ι : Type*} (s : Finset ι) (ε z n : ι → ℝ) :
    boseTotalEnergy s ε z n = ∑ j ∈ s, ε j * (z j * n j) := by rfl

/-- Total nonequilibrium Bose entropy `S = ∑ j ∈ s, boseGammaEntropy (z j) (n j)`. -/
noncomputable def boseTotalEntropy {ι : Type*} (s : Finset ι) (z n : ι → ℝ) : ℝ :=
  ∑ j ∈ s, boseGammaEntropy (z j) (n j)

/-- Definitional equality for `boseTotalEntropy`. -/
theorem boseTotalEntropy_def {ι : Type*} :
    @boseTotalEntropy ι = fun s z n ↦ ∑ j ∈ s, boseGammaEntropy (z j) (n j) := by rfl

/-- Applied formula for `boseTotalEntropy`. -/
@[simp] theorem boseTotalEntropy_apply {ι : Type*} (s : Finset ι) (z n : ι → ℝ) :
    boseTotalEntropy s z n = ∑ j ∈ s, boseGammaEntropy (z j) (n j) := by rfl

/-- Equilibrium Bose level occupation `n_j(T, μ) = boseExactDist (z j) ((ε j - μ) / T)`. -/
noncomputable def boseEqDist {ι : Type*} (z ε : ι → ℝ) (T μ : ℝ) (j : ι) : ℝ :=
  boseExactDist (z j) ((ε j - μ) / T)

/-- Definitional equality for `boseEqDist`. -/
theorem boseEqDist_def {ι : Type*} :
    @boseEqDist ι = fun z ε T μ j ↦ boseExactDist (z j) ((ε j - μ) / T) := by rfl

/-- Applied formula for `boseEqDist`. -/
@[simp] theorem boseEqDist_apply {ι : Type*} (z ε : ι → ℝ) (T μ : ℝ) (j : ι) :
    boseEqDist z ε T μ j = boseExactDist (z j) ((ε j - μ) / T) := by rfl

/-- Equilibrium total Bose particle number `N(T, μ)`. -/
noncomputable def boseEqParticles {ι : Type*} (s : Finset ι) (ε z : ι → ℝ) (T μ : ℝ) : ℝ :=
  boseTotalParticles s z (boseEqDist z ε T μ)

/-- Definitional equality for `boseEqParticles`. -/
theorem boseEqParticles_def {ι : Type*} :
    @boseEqParticles ι = fun s ε z T μ ↦ boseTotalParticles s z (boseEqDist z ε T μ) := by rfl

/-- Applied formula for `boseEqParticles`. -/
@[simp] theorem boseEqParticles_apply {ι : Type*} (s : Finset ι) (ε z : ι → ℝ) (T μ : ℝ) :
    boseEqParticles s ε z T μ = ∑ j ∈ s, z j * boseExactDist (z j) ((ε j - μ) / T) := by rfl

/-- Equilibrium total Bose energy `E(T, μ)`. -/
noncomputable def boseEqEnergy {ι : Type*} (s : Finset ι) (ε z : ι → ℝ) (T μ : ℝ) : ℝ :=
  boseTotalEnergy s ε z (boseEqDist z ε T μ)

/-- Definitional equality for `boseEqEnergy`. -/
theorem boseEqEnergy_def {ι : Type*} :
    @boseEqEnergy ι = fun s ε z T μ ↦ boseTotalEnergy s ε z (boseEqDist z ε T μ) := by rfl

/-- Applied formula for `boseEqEnergy`. -/
@[simp] theorem boseEqEnergy_apply {ι : Type*} (s : Finset ι) (ε z : ι → ℝ) (T μ : ℝ) :
    boseEqEnergy s ε z T μ = ∑ j ∈ s, ε j * (z j * boseExactDist (z j) ((ε j - μ) / T)) := by rfl

/-- Equilibrium total Bose entropy `S(T, μ)`. -/
noncomputable def boseEqEntropy {ι : Type*} (s : Finset ι) (ε z : ι → ℝ) (T μ : ℝ) : ℝ :=
  boseTotalEntropy s z (boseEqDist z ε T μ)

/-- Definitional equality for `boseEqEntropy`. -/
theorem boseEqEntropy_def {ι : Type*} :
    @boseEqEntropy ι = fun s ε z T μ ↦ boseTotalEntropy s z (boseEqDist z ε T μ) := by rfl

/-- Applied formula for `boseEqEntropy`. -/
@[simp] theorem boseEqEntropy_apply {ι : Type*} (s : Finset ι) (ε z : ι → ℝ) (T μ : ℝ) :
    boseEqEntropy s ε z T μ =
      ∑ j ∈ s, boseGammaEntropy (z j) (boseExactDist (z j) ((ε j - μ) / T)) := by rfl

/-- Coordinate derivative of the multi-level Bose entropy Lagrangian `S - α N - β E` with
respect to occupation `n j`. -/
theorem hasDerivAt_boseLagrangian_update {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (ε z : ι → ℝ) (α β : ℝ) {n : ι → ℝ} {j : ι} (hj : j ∈ s) (hz : 0 < z j)
    (hn : 0 ≤ n j) :
    HasDerivAt
      (fun m : ℝ ↦ boseTotalEntropy s z (Function.update n j m) -
        α * boseTotalParticles s z (Function.update n j m) -
        β * boseTotalEnergy s ε z (Function.update n j m))
      (z j * (boseGammaTheta (z j) (n j) - (α + β * ε j))) (n j) := by
  let C : ℝ := ∑ k ∈ s.erase j,
    (boseGammaEntropy (z k) (n k) - α * (z k * n k) - β * (ε k * (z k * n k)))
  have hlag := (hasDerivAt_boseGammaLagrangian (α := α) (β := β) (ε := ε j) hz hn).add_const C
  refine hlag.congr_of_eventuallyEq (Eventually.of_forall fun m ↦ ?_)
  have hsplit (f : ι → ℝ → ℝ) :
      ∑ k ∈ s, f k (Function.update n j m k) =
        f j m + ∑ k ∈ s.erase j, f k (n k) := by
    rw [← Finset.add_sum_erase s _ hj, Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  simp only [boseTotalEntropy_apply, boseTotalParticles_apply, boseTotalEnergy_apply]
  rw [hsplit (fun k x ↦ boseGammaEntropy (z k) x),
    hsplit (fun k x ↦ z k * x), hsplit (fun k x ↦ ε k * (z k * x))]
  dsimp [C]
  simp only [mul_add, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
  ring

/-- Stationarity of the multi-level Bose Lagrangian in coordinate `n j` holds iff the exact
digamma equilibrium equation holds at level `j`. -/
theorem boseLagrangian_update_stationary_iff {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (ε z : ι → ℝ) (α β : ℝ) {n : ι → ℝ} {j : ι} (hj : j ∈ s) (hz : 0 < z j)
    (hn : 0 ≤ n j) :
    HasDerivAt
      (fun m : ℝ ↦ boseTotalEntropy s z (Function.update n j m) -
        α * boseTotalParticles s z (Function.update n j m) -
        β * boseTotalEnergy s ε z (Function.update n j m))
      0 (n j) ↔ boseGammaTheta (z j) (n j) = α + β * ε j := by
  have hd := hasDerivAt_boseLagrangian_update s ε z α β hj hz hn
  constructor
  · intro h0
    have hmul : z j * (boseGammaTheta (z j) (n j) - (α + β * ε j)) = 0 := hd.unique h0
    rcases mul_eq_zero.mp hmul with hz0 | hsub
    · exact absurd hz0 hz.ne'
    · exact sub_eq_zero.mp hsub
  · intro heq
    rw [heq, sub_self, mul_zero] at hd
    exact hd

/-- Global maximization of the multi-level Bose entropy Lagrangian `S - α N - β E` over all
nonnegative occupations `n : ι → ℝ`. -/
theorem boseExactDist_lagrangian_isMaxOn {ι : Type*} (s : Finset ι) (ε z : ι → ℝ) {α β : ℝ}
    (hz : ∀ j ∈ s, 1 < z j) (hθ : ∀ j ∈ s, 0 < α + β * ε j) :
    IsMaxOn
      (fun n : ι → ℝ ↦ boseTotalEntropy s z n - α * boseTotalParticles s z n -
        β * boseTotalEnergy s ε z n)
      {n : ι → ℝ | ∀ j ∈ s, 0 ≤ n j}
      (fun j ↦ boseExactDist (z j) (α + β * ε j)) := by
  intro n hn
  have hrewrite (m : ι → ℝ) :
      boseTotalEntropy s z m - α * boseTotalParticles s z m - β * boseTotalEnergy s ε z m =
        ∑ j ∈ s, (boseGammaEntropy (z j) (m j) - (α + β * ε j) * z j * m j) := by
    simp only [boseTotalEntropy_apply, boseTotalParticles_apply, boseTotalEnergy_apply,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  exact (hrewrite n).le.trans
    ((Finset.sum_le_sum fun j hj ↦ boseExactDist_isMaxOn (hz j hj) (hθ j hj) (hn j hj)).trans_eq
      (hrewrite _).symm)

/-- Specialization of global Lagrangian maximization to equilibrium distributions at `T > 0`
with `μ < ε j` on `s`. -/
theorem boseEqDist_lagrangian_isMaxOn {ι : Type*} (s : Finset ι) (ε z : ι → ℝ) {T μ : ℝ}
    (hT : 0 < T) (hz : ∀ j ∈ s, 1 < z j) (hμ : ∀ j ∈ s, μ < ε j) :
    IsMaxOn
      (fun n : ι → ℝ ↦ boseTotalEntropy s z n - (-μ / T) * boseTotalParticles s z n -
        (1 / T) * boseTotalEnergy s ε z n)
      {n : ι → ℝ | ∀ j ∈ s, 0 ≤ n j}
      (boseEqDist z ε T μ) := by
  have heq : ∀ j, (-μ / T) + (1 / T) * ε j = (ε j - μ) / T := fun j ↦ by ring
  have hmax := boseExactDist_lagrangian_isMaxOn s ε z hz (α := -μ / T) (β := 1 / T)
    fun j hj ↦ by rw [heq]; exact div_pos (sub_pos.mpr (hμ j hj)) hT
  simp only [heq] at hmax
  simpa [boseEqDist_def, one_div] using hmax

/-! ### Finite set of partially occupied levels -/

/-- Set of energy levels with strictly positive equilibrium Bose occupation. -/
def bosePartialLevels {ι : Type*} (ε z : ι → ℝ) (T μ : ℝ) : Set ι :=
  {j : ι | 0 < boseEqDist z ε T μ j}

/-- Definitional equality for `bosePartialLevels`. -/
theorem bosePartialLevels_def {ι : Type*} :
    @bosePartialLevels ι = fun ε z T μ ↦ {j : ι | 0 < boseEqDist z ε T μ j} := by rfl

/-- Membership characterization of `bosePartialLevels`. -/
@[simp] theorem mem_bosePartialLevels {ι : Type*} (ε z : ι → ℝ) (T μ : ℝ) (j : ι) :
    j ∈ bosePartialLevels ε z T μ ↔ 0 < boseExactDist (z j) ((ε j - μ) / T) := by rfl

/-- Exact energy-window characterization of partially occupied Bose levels when `1 < z j`. -/
theorem mem_bosePartialLevels_iff {ι : Type*} (ε z : ι → ℝ) (T μ : ℝ)
    (hz : ∀ j : ι, 1 < z j) (j : ι) :
    j ∈ bosePartialLevels ε z T μ ↔
      0 < (ε j - μ) / T ∧ (ε j - μ) / T < boseThetaMax (z j) := by
  rw [mem_bosePartialLevels, boseExactDist_pos_iff (hz j)]

/-- Whenever `μ < ε j` for all levels, the set of partially occupied levels expands
monotonically with temperature `T > 0`. -/
theorem bosePartialLevels_mono_T {ι : Type*} (ε z : ι → ℝ) {T₁ T₂ μ : ℝ}
    (hμ : ∀ j : ι, μ < ε j) (hT₁ : 0 < T₁) (hT : T₁ ≤ T₂) :
    bosePartialLevels ε z T₁ μ ⊆ bosePartialLevels ε z T₂ μ := by
  intro j hj
  rw [mem_bosePartialLevels] at hj ⊢
  have hz1 : 1 < z j := by
    by_contra hle
    rw [boseExactDist_eq_zero_of_le_one (not_lt.mp hle)] at hj
    exact lt_irrefl 0 hj
  obtain ⟨_, hhi⟩ := (boseExactDist_pos_iff hz1).mp hj
  have hT₂ : 0 < T₂ := hT₁.trans_le hT
  have hnum : 0 < ε j - μ := sub_pos.mpr (hμ j)
  refine (boseExactDist_pos_iff hz1).mpr ⟨div_pos hnum hT₂, ?_⟩
  exact (div_le_div_of_nonneg_left hnum.le hT₁ hT).trans_lt hhi

/-- Only finitely many levels are partially occupied whenever `(ε j - μ) - T * θ_max(z j)` tends
to `+∞` along `cofinite`. -/
theorem finite_bosePartialLevels {ι : Type*} (ε z : ι → ℝ) {T μ : ℝ} (hT : 0 < T)
    (hlim : Tendsto (fun j ↦ (ε j - μ) - T * boseThetaMax (z j)) cofinite atTop) :
    (bosePartialLevels ε z T μ).Finite := by
  refine (Filter.eventually_cofinite.mp (hlim.eventually_ge_atTop 0)).subset fun j hj ↦ ?_
  rw [mem_bosePartialLevels] at hj
  have hz1 : 1 < z j := by
    by_contra hle
    rw [boseExactDist_eq_zero_of_le_one (not_lt.mp hle)] at hj
    exact lt_irrefl 0 hj
  have hhi := ((boseExactDist_pos_iff hz1).mp hj).2
  rw [div_lt_iff₀ hT] at hhi
  change ¬ (0 ≤ (ε j - μ) - T * boseThetaMax (z j))
  linarith

/-- Bounded-degeneracy corollary: if `z j ≤ Z` and `ε j → +∞` along `cofinite`, then only
finitely many levels are partially occupied at temperature `T > 0`. -/
theorem finite_bosePartialLevels_of_bddAbove {ι : Type*} (ε z : ι → ℝ) {T μ Z : ℝ} (hT : 0 < T)
    (hz : ∀ j : ι, z j ≤ Z) (hε : Tendsto ε cofinite atTop) :
    (bosePartialLevels ε z T μ).Finite := by
  refine (Filter.eventually_cofinite.mp
    (hε.eventually_ge_atTop (μ + T * boseThetaMax Z))).subset fun j hj ↦ ?_
  rw [mem_bosePartialLevels] at hj
  have hz1 : 1 < z j := by
    by_contra hle
    rw [boseExactDist_eq_zero_of_le_one (not_lt.mp hle)] at hj
    exact lt_irrefl 0 hj
  have hhi := ((boseExactDist_pos_iff hz1).mp hj).2
  have hθ : boseThetaMax (z j) ≤ boseThetaMax Z := by
    rw [boseThetaMax_apply, boseThetaMax_apply]
    have hd := (strictMonoOn_digamma).monotoneOn (by linarith : (0 : ℝ) < z j)
      (by linarith [hz j] : (0 : ℝ) < Z) (hz j)
    linarith
  have hlt : (ε j - μ) / T < boseThetaMax Z := hhi.trans_le hθ
  rw [div_lt_iff₀ hT] at hlt
  change ¬ (μ + T * boseThetaMax Z ≤ ε j)
  linarith

/-! ### Bose grand thermodynamic potential and `dΩ = -S dT - N dμ` -/

/-- Bose grand thermodynamic potential `Ω(T, μ) = E(T, μ) - T S(T, μ) - μ N(T, μ)`. -/
noncomputable def boseGrandPotential {ι : Type*} (s : Finset ι) (ε z : ι → ℝ)
    (T μ : ℝ) : ℝ :=
  boseEqEnergy s ε z T μ - T * boseEqEntropy s ε z T μ - μ * boseEqParticles s ε z T μ

/-- Definitional equality for `boseGrandPotential`. -/
theorem boseGrandPotential_def {ι : Type*} :
    @boseGrandPotential ι = fun s ε z T μ ↦
      boseEqEnergy s ε z T μ - T * boseEqEntropy s ε z T μ - μ * boseEqParticles s ε z T μ := by
  rfl

/-- Applied formula for `boseGrandPotential`. -/
@[simp] theorem boseGrandPotential_apply {ι : Type*} (s : Finset ι) (ε z : ι → ℝ) (T μ : ℝ) :
    boseGrandPotential s ε z T μ =
      ∑ j ∈ s, ε j * (z j * boseExactDist (z j) ((ε j - μ) / T)) -
        T * ∑ j ∈ s, boseGammaEntropy (z j) (boseExactDist (z j) ((ε j - μ) / T)) -
        μ * ∑ j ∈ s, z j * boseExactDist (z j) ((ε j - μ) / T) := by
  rfl

/-- Single-level Massieu-type Legendre value
`Φ(z, θ) = boseGammaEntropy z (boseExactDist z θ) - θ * z * boseExactDist z θ`. -/
noncomputable def boseMassieuPhi (z θ : ℝ) : ℝ :=
  boseGammaEntropy z (boseExactDist z θ) - θ * z * boseExactDist z θ

/-- Definitional equality for `boseMassieuPhi`. -/
theorem boseMassieuPhi_def :
    boseMassieuPhi = fun z θ ↦
      boseGammaEntropy z (boseExactDist z θ) - θ * z * boseExactDist z θ := by rfl

/-- Applied formula for `boseMassieuPhi`. -/
@[simp] theorem boseMassieuPhi_apply (z θ : ℝ) :
    boseMassieuPhi z θ =
      boseGammaEntropy z (boseExactDist z θ) - θ * z * boseExactDist z θ := by rfl

/-- Envelope derivative of `boseMassieuPhi z` on `(0, ∞)`. -/
theorem hasDerivAt_boseMassieuPhi (z : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    HasDerivAt (boseMassieuPhi z) (-z * boseExactDist z θ) θ := by
  by_cases hz : 1 < z
  · rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    have hz0 : 0 < z := by linarith
    have hcont : ContinuousAt (boseExactDist z) θ :=
      (continuousOn_boseExactDist z).continuousAt (Ioi_mem_nhds hθ)
    have hclose : ∀ᶠ θ' in 𝓝 θ, |boseExactDist z θ' - boseExactDist z θ| < c / z := by
      simpa [Real.dist_eq] using Metric.tendsto_nhds.mp hcont.tendsto (c / z) (div_pos hc hz0)
    filter_upwards [Ioi_mem_nhds hθ, hclose] with θ' (hθ' : 0 < θ') hdist
    have hlo : boseGammaEntropy z (boseExactDist z θ) - θ' * z * boseExactDist z θ ≤
        boseMassieuPhi z θ' :=
      boseExactDist_isMaxOn hz hθ' (boseExactDist_nonneg z θ)
    have hhi : boseGammaEntropy z (boseExactDist z θ') - θ * z * boseExactDist z θ' ≤
        boseMassieuPhi z θ :=
      boseExactDist_isMaxOn hz hθ (boseExactDist_nonneg z θ')
    have herr_nonneg : 0 ≤ boseMassieuPhi z θ' - boseMassieuPhi z θ -
        (θ' - θ) • (-z * boseExactDist z θ) := by
      simp only [boseMassieuPhi_apply] at hlo
      simp only [boseMassieuPhi_apply, smul_eq_mul]
      linarith
    have herr_le : boseMassieuPhi z θ' - boseMassieuPhi z θ -
        (θ' - θ) • (-z * boseExactDist z θ) ≤
        -z * (boseExactDist z θ' - boseExactDist z θ) * (θ' - θ) := by
      simp only [boseMassieuPhi_apply] at hhi
      simp only [boseMassieuPhi_apply, smul_eq_mul]
      linarith
    rw [Real.norm_eq_abs, abs_of_nonneg herr_nonneg, Real.norm_eq_abs]
    calc
      boseMassieuPhi z θ' - boseMassieuPhi z θ - (θ' - θ) • (-z * boseExactDist z θ)
        ≤ -z * (boseExactDist z θ' - boseExactDist z θ) * (θ' - θ) := herr_le
      _ ≤ |-z * (boseExactDist z θ' - boseExactDist z θ) * (θ' - θ)| := le_abs_self _
      _ = z * |boseExactDist z θ' - boseExactDist z θ| * |θ' - θ| := by
        rw [abs_mul, abs_mul, abs_neg, abs_of_pos hz0]
      _ ≤ z * (c / z) * |θ' - θ| := by gcongr
      _ = c * |θ' - θ| := by field_simp [hz0.ne']
  · have hzero : ∀ θ', boseMassieuPhi z θ' = 0 := fun θ' ↦ by
      rw [boseMassieuPhi_apply, boseExactDist_eq_zero_of_le_one (not_lt.mp hz) θ',
        boseGammaEntropy_zero, mul_zero, sub_zero]
    rw [boseExactDist_eq_zero_of_le_one (not_lt.mp hz) θ, mul_zero]
    exact (hasDerivAt_const θ (0 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall hzero)

private theorem hasFDerivAt_boseLevelPotential (εj zj T μ : ℝ) (hT : 0 < T) (hμ : μ < εj) :
    HasFDerivAt
      (fun p : ℝ × ℝ ↦ εj * (zj * boseExactDist zj ((εj - p.2) / p.1)) -
        p.1 * boseGammaEntropy zj (boseExactDist zj ((εj - p.2) / p.1)) -
        p.2 * (zj * boseExactDist zj ((εj - p.2) / p.1)))
      ((-boseGammaEntropy zj (boseExactDist zj ((εj - μ) / T))) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-(zj * boseExactDist zj ((εj - μ) / T))) •
          ContinuousLinearMap.snd ℝ ℝ ℝ)
      (T, μ) := by
  let θ : ℝ × ℝ → ℝ := fun p ↦ (εj - p.2) / p.1
  have hθ0 : 0 < θ (T, μ) := div_pos (sub_pos.mpr hμ) hT
  have hnum : HasFDerivAt (fun p : ℝ × ℝ ↦ εj - p.2)
      (-ContinuousLinearMap.snd ℝ ℝ ℝ) (T, μ) := by
    simpa using (hasFDerivAt_const (εj : ℝ) (T, μ)).fun_sub hasFDerivAt_snd
  have hinv : HasFDerivAt (fun p : ℝ × ℝ ↦ (p.1)⁻¹)
      ((-(T ^ 2)⁻¹) • ContinuousLinearMap.fst ℝ ℝ ℝ) (T, μ) :=
    (hasDerivAt_inv hT.ne').comp_hasFDerivAt (T, μ) hasFDerivAt_fst
  have hθ_fd : HasFDerivAt θ
      ((εj - μ) • ((-(T ^ 2)⁻¹) • ContinuousLinearMap.fst ℝ ℝ ℝ) +
        T⁻¹ • (-ContinuousLinearMap.snd ℝ ℝ ℝ)) (T, μ) := by
    simpa [θ, div_eq_mul_inv] using hnum.fun_mul hinv
  have hphi_fd : HasFDerivAt (fun p : ℝ × ℝ ↦ boseMassieuPhi zj (θ p))
      ((-zj * boseExactDist zj (θ (T, μ))) •
        ((εj - μ) • ((-(T ^ 2)⁻¹) • ContinuousLinearMap.fst ℝ ℝ ℝ) +
          T⁻¹ • (-ContinuousLinearMap.snd ℝ ℝ ℝ))) (T, μ) :=
    (hasDerivAt_boseMassieuPhi zj hθ0).comp_hasFDerivAt (T, μ) hθ_fd
  have hnegT : HasFDerivAt (fun p : ℝ × ℝ ↦ -p.1) (-ContinuousLinearMap.fst ℝ ℝ ℝ) (T, μ) :=
    hasFDerivAt_fst.neg
  have hprod := hnegT.fun_mul hphi_fd
  have hmap_eq : (-T) • ((-zj * boseExactDist zj (θ (T, μ))) •
        ((εj - μ) • ((-(T ^ 2)⁻¹) • ContinuousLinearMap.fst ℝ ℝ ℝ) +
          T⁻¹ • (-ContinuousLinearMap.snd ℝ ℝ ℝ))) +
      boseMassieuPhi zj (θ (T, μ)) • (-ContinuousLinearMap.fst ℝ ℝ ℝ) =
      (-boseGammaEntropy zj (boseExactDist zj ((εj - μ) / T))) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-(zj * boseExactDist zj ((εj - μ) / T))) •
          ContinuousLinearMap.snd ℝ ℝ ℝ := by
    ext
    · simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, add_apply, smul_apply,
        neg_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
        boseMassieuPhi_apply]
      dsimp only [θ]
      field_simp [hT.ne']
      ring
    · simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, add_apply, smul_apply,
        neg_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
        boseMassieuPhi_apply]
      dsimp only [θ]
      field_simp [hT.ne']
      ring
  rw [hmap_eq] at hprod
  refine hprod.congr_of_eventuallyEq ?_
  have hopen : {p : ℝ × ℝ | 0 < p.1} ∈ 𝓝 (T, μ) :=
    (isOpen_Ioi.preimage continuous_fst).mem_nhds hT
  filter_upwards [hopen] with ⟨T', μ'⟩ (hT' : 0 < T')
  dsimp only [θ]
  rw [boseMassieuPhi_apply]
  field_simp [hT'.ne']
  ring

/-- Global differential `dΩ = -S dT - N dμ` of the Bose grand thermodynamic potential at every
`(T, μ)` with `0 < T` and `∀ j ∈ s, μ < ε j`. -/
theorem hasFDerivAt_boseGrandPotential {ι : Type*} (s : Finset ι) (ε z : ι → ℝ) {T μ : ℝ}
    (hT : 0 < T) (hμ : ∀ j ∈ s, μ < ε j) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ boseGrandPotential s ε z p.1 p.2)
      ((-boseEqEntropy s ε z T μ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-boseEqParticles s ε z T μ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (T, μ) := by
  have hsum := HasFDerivAt.sum fun j hj ↦
    hasFDerivAt_boseLevelPotential (ε j) (z j) T μ hT (hμ j hj)
  refine (hsum.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun ⟨T', μ'⟩ ↦ ?_)
  · simp only [Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.sum_neg_distrib,
      boseEqEntropy_apply, boseEqParticles_apply]
  · simp only [boseGrandPotential_apply, Finset.mul_sum, ← Finset.sum_sub_distrib,
      Finset.sum_apply]

/-- Temperature partial derivative `(∂Ω / ∂T)_μ = -S` of the Bose grand potential. -/
theorem hasDerivAt_boseGrandPotential_T {ι : Type*} (s : Finset ι) (ε z : ι → ℝ) {T μ : ℝ}
    (hT : 0 < T) (hμ : ∀ j ∈ s, μ < ε j) :
    HasDerivAt (fun T' : ℝ ↦ boseGrandPotential s ε z T' μ) (-boseEqEntropy s ε z T μ) T := by
  have hline : HasDerivAt (fun T' : ℝ ↦ (T', μ)) (1, 0) T :=
    (hasDerivAt_id' T).prodMk (hasDerivAt_const T μ)
  have hc := (hasFDerivAt_boseGrandPotential s ε z hT hμ).comp_hasDerivAt T hline
  exact hc.congr_deriv (by simp)

/-- Chemical-potential partial derivative `(∂Ω / ∂μ)_T = -N` of the Bose grand potential. -/
theorem hasDerivAt_boseGrandPotential_mu {ι : Type*} (s : Finset ι) (ε z : ι → ℝ) {T μ : ℝ}
    (hT : 0 < T) (hμ : ∀ j ∈ s, μ < ε j) :
    HasDerivAt (fun μ' : ℝ ↦ boseGrandPotential s ε z T μ') (-boseEqParticles s ε z T μ) μ := by
  have hline : HasDerivAt (fun μ' : ℝ ↦ (T, μ')) (0, 1) μ :=
    (hasDerivAt_const μ T).prodMk (hasDerivAt_id' μ)
  have hc := (hasFDerivAt_boseGrandPotential s ε z hT hμ).comp_hasDerivAt μ hline
  exact hc.congr_deriv (by simp)

end Papers.arxiv_2311_03003

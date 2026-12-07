module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Theodor Cimpeanu, Luis Moniz Pereira, The
   Anh Han, "The evolutionary advantage of guilt: co-evolution of social and non-social guilt in
   structured populations", arXiv:2302.09859 (v1), https://arxiv.org/abs/2302.09859. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09859.RiskDominance
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Well-Mixed Fixation Dynamics, Structured Topologies, and Clustering Protection

This module formalizes Sections 2.4, 2.5, 4.2, and 4.3 of `arXiv:2302.09859v2`:

- **Well-mixed Moran–Fermi fixation and small-mutation Markov transitions** (`Sections 2.4 & 4.2`,
  Equations (2)–(5) and Figure 1):
  - Instantiation of `GameTheory.fermiProb`, `GameTheory.wellMixedPairPayoffA`,
    `GameTheory.moranFermiStepPlus`, `GameTheory.moranFermiStepMinus`,
    `GameTheory.moranFermiFixationProb`, and `GameTheory.smallMutationTransitionMatrix` on the
    six-strategy guilt game `payoffMatrix m` (`Fintype.card GuiltStrategy = 6`, off-diagonal
    normalization `q - 1 = 5`).
  - Finite-population eradication of `DGCN` by `D`: `fixation_D_dominates_DGCN_all_N` proves that
    in any repeated Prisoner's Dilemma (`2 ≤ Ω`, `0 ≤ γ`), `ρ_{DGCN, D} > ρ_{D, DGCN}` holds for
    **every** finite population size `N ≥ 2` (not only asymptotically as `N → ∞`).
  - Exact finite-`N` transition-direction theorems (`N = 100, Ω = 10, R = 1, S = -1, T = 2, P = 0`,
    `β = 1`) verifying the small-mutation Markov diagrams of Figure 1 across all three rows and two
    columns (`γ_s ∈ {0, 0.1, 0.5}`, `γ ∈ {0.5, 2}`).
- **Network topologies and structured evolutionary updates** (`Section 2.5 & Section 4.3`):
  - Graph-accumulated fitness `networkCumulativeFitness` and asynchronous Fermi neighbour-imitation
    probability `networkImitationProb` on an arbitrary `SimpleGraph V` (Section 2.5.2, lines
    386–388).
  - Periodic `L × L` square lattice torus `periodicSquareLattice L` on `ZMod L × ZMod L` (Section
    2.5.1, line 348): proof that `periodicSquareLattice L` is 4-regular (`IsRegularOfDegree 4`)
    for every `3 ≤ L`, instantiated at `L = 30` (`900` vertices, degree `4`).
  - Average connectivity identity `averageConnectivity_eq_two_mul_edges_div_card` and exact
    finite-step Barabási–Albert average connectivity `averageConnectivity_barabasiAlbert_limit`
    (`z = 2 * m` limit; Section 2.5.1, line 350).
  - Analytical spatial clustering mechanism (`Section 4.3`, Figure 4, lines 480 & 494–503):
    `clustered_DGCN_beats_exposed_D` and `figure4C_lattice_cluster_witness` prove that when a
    non-social adaptive strategist (`DGCN`) clusters with adaptive neighbours (`DGCN` or `DGCS`)
    while an adjacent unemotional defector (`D`) is exposed, `DGCN`'s accumulated network fitness
    strictly exceeds `D`'s (`f_{DGCN} > f_D`, hence `fermiProb β f_D f_{DGCN} > 1 / 2`), explaining
    why structured populations shield `DGCN` from `D` exploitation despite `D` dominating `DGCN` in
    every well-mixed population.

## Main declarations

- `Papers.arxiv_2302_09859.guiltTransitionMatrix`,
  `Papers.arxiv_2302_09859.guiltTransitionMatrix_offDiag`,
  `Papers.arxiv_2302_09859.guiltTransitionMatrix_stochastic`,
  `Papers.arxiv_2302_09859.fixation_D_dominates_DGCN_all_N`,
  `Papers.arxiv_2302_09859.figure1Game`,
  `Papers.arxiv_2302_09859.figure1_markov_directions_col1_row1`,
  `Papers.arxiv_2302_09859.figure1_markov_directions_col2_row1`,
  `Papers.arxiv_2302_09859.figure1_markov_cycle_col2_row2`,
  `Papers.arxiv_2302_09859.figure1_markov_cycle_col2_row3`.
- `Papers.arxiv_2302_09859.periodicSquareLattice`,
  `Papers.arxiv_2302_09859.isRegularOfDegree_four_periodicSquareLattice`,
  `Papers.arxiv_2302_09859.card_periodicSquareLattice_30`,
  `Papers.arxiv_2302_09859.averageConnectivity`,
  `Papers.arxiv_2302_09859.averageConnectivity_eq_two_mul_edges_div_card`,
  `Papers.arxiv_2302_09859.barabasiAlbertEdgeCount`,
  `Papers.arxiv_2302_09859.averageConnectivity_barabasiAlbert_limit`.
- `Papers.arxiv_2302_09859.networkCumulativeFitness`,
  `Papers.arxiv_2302_09859.networkImitationProb`,
  `Papers.arxiv_2302_09859.clustered_DGCN_beats_exposed_D`,
  `Papers.arxiv_2302_09859.figure4C_lattice_cluster_witness`.

## Source correspondence

Anchored to `Journal_version.tex` (`arXiv:2302.09859v2`):

- Section 2.4, Equations (2)–(5) & lines 330–341: `guiltTransitionMatrix`,
  `guiltTransitionMatrix_offDiag`, `guiltTransitionMatrix_stochastic`,
  `fixation_D_dominates_DGCN_all_N`.
- Section 4.2 & Figure 1 `\label{fig:markov}` (lines 397–402, 455–466): `figure1Game`,
  `figure1_markov_directions_col1_row1`, `figure1_markov_directions_col2_row1`,
  `figure1_markov_cycle_col2_row2`, `figure1_markov_cycle_col2_row3`.
- Section 2.5.1 (lines 344–351): `periodicSquareLattice`,
  `isRegularOfDegree_four_periodicSquareLattice`, `card_periodicSquareLattice_30`,
  `averageConnectivity`, `averageConnectivity_eq_two_mul_edges_div_card`,
  `barabasiAlbertEdgeCount`, `averageConnectivity_barabasiAlbert_limit`.
- Section 2.5.2 & Section 4.3 (lines 386–388, 480, 484–503): `networkCumulativeFitness`,
  `networkImitationProb`, `clustered_DGCN_beats_exposed_D`, `figure4C_lattice_cluster_witness`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators
open PaperLib.GameTheory

namespace Papers.arxiv_2302_09859

/-! ### 1. Well-mixed Moran–Fermi fixation and small-mutation Markov transitions -/

/-- Small-mutation-limit `6 × 6` Markov transition matrix `M` over `GuiltStrategy` (Section 2.4,
line 330, with `q = 6` strategies so off-diagonal entries equal `ρ_{j, i} / 5`). -/
noncomputable def guiltTransitionMatrix (m : GuiltGame) (β : ℝ) (N : ℕ) :
    Matrix GuiltStrategy GuiltStrategy ℝ :=
  smallMutationTransitionMatrix (payoffMatrix m) β N

/-- Off-diagonal entries of `guiltTransitionMatrix` equal `ρ_{i, j} / 5` (`q - 1 = 5`). -/
theorem guiltTransitionMatrix_offDiag (m : GuiltGame) (β : ℝ) (N : ℕ) {i j : GuiltStrategy}
    (hji : j ≠ i) :
    guiltTransitionMatrix m β N i j =
      moranFermiFixationProb (payoffMatrix m) β i j N / 5 := by
  rw [guiltTransitionMatrix, smallMutationTransitionMatrix_apply_of_ne _ _ _ hji,
    card_guiltStrategy]
  norm_num

/-- For `2 ≤ N`, `guiltTransitionMatrix m β N` is a row-stochastic matrix with nonnegative entries
and unit row sums. -/
theorem guiltTransitionMatrix_stochastic (m : GuiltGame) (β : ℝ) {N : ℕ} (hN : 2 ≤ N) :
    (∀ i j : GuiltStrategy, 0 ≤ guiltTransitionMatrix m β N i j) ∧
      (∀ i : GuiltStrategy, ∑ j : GuiltStrategy, guiltTransitionMatrix m β N i j = 1) := by
  refine ⟨fun i j ↦ ?_, fun i ↦ smallMutationTransitionMatrix_sum_row (payoffMatrix m) β N i⟩
  exact smallMutationTransitionMatrix_nonneg (payoffMatrix m) β hN (by decide) i j

/-- Section 4.2 (line 465): in a well-mixed population of **any** finite size `2 ≤ N` and any
selection intensity `0 < β`, `D` has strictly higher fixation probability into `DGCN` than `DGCN`
into `D` (`ρ_{DGCN, D} > ρ_{D, DGCN}`) whenever `m.pd.IsPrisonersDilemma`, `2 ≤ m.Ω`, and
`0 ≤ m.γ`. -/
theorem fixation_D_dominates_DGCN_all_N (m : GuiltGame) (hPD : m.pd.IsPrisonersDilemma)
    (hΩ : 2 ≤ m.Ω) (hγ : 0 ≤ m.γ) {β : ℝ} (hβ : 0 < β) {N : ℕ} (hN : 2 ≤ N) :
    moranFermiFixationProb (payoffMatrix m) β .D .DGCN N <
      moranFermiFixationProb (payoffMatrix m) β .DGCN .D N := by
  rw [PDPayoffs.isPrisonersDilemma_iff] at hPD
  rcases hPD with ⟨hSP, _, hRT⟩
  rw [moranFermiFixationProb_gt_iff (payoffMatrix m) hβ hN .D .DGCN, payoffMatrix_D_D,
    payoffMatrix_D_DGCN, payoffMatrix_DGCN_D, payoffMatrix_DGCN_DGCN, GuiltGame.theta_def]
  have hΩ_pos : (0 : ℝ) < (m.Ω : ℝ) := by exact_mod_cast (by omega : 0 < m.Ω)
  have hΘ_pos : (0 : ℝ) < (m.Ω : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m.Ω : ℝ) := by exact_mod_cast hΩ
    linarith
  have hN2 : (0 : ℝ) ≤ (N : ℝ) - 2 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hdiff :
      (((N : ℝ) - 2) * m.pd.P + (N : ℝ) * ((m.pd.P + m.pd.T * ((m.Ω : ℝ) - 1)) / (m.Ω : ℝ))) -
      ((N : ℝ) * ((m.pd.P - m.γ + m.pd.S * ((m.Ω : ℝ) - 1)) / (m.Ω : ℝ)) +
        ((N : ℝ) - 2) * ((m.pd.P - m.γ + m.pd.R * ((m.Ω : ℝ) - 1)) / (m.Ω : ℝ))) =
      ((2 * ((N : ℝ) - 1)) * m.γ +
        ((m.Ω : ℝ) - 1) * ((N : ℝ) * (m.pd.T - m.pd.S) + ((N : ℝ) - 2) * (m.pd.P - m.pd.R))) /
        (m.Ω : ℝ) := by
    field_simp [hΩ_pos.ne']
    ring
  have hTS : (N : ℝ) * (m.pd.T - m.pd.S) + ((N : ℝ) - 2) * (m.pd.P - m.pd.R) =
      (N : ℝ) * ((m.pd.T - m.pd.R) + (m.pd.P - m.pd.S)) + 2 * (m.pd.R - m.pd.P) := by
    ring
  have hnum : 0 < (2 * ((N : ℝ) - 1)) * m.γ +
      ((m.Ω : ℝ) - 1) * ((N : ℝ) * (m.pd.T - m.pd.S) + ((N : ℝ) - 2) * (m.pd.P - m.pd.R)) := by
    rw [hTS]
    have h1 : 0 ≤ (2 * ((N : ℝ) - 1)) * m.γ := mul_nonneg (by linarith) hγ
    have h2 : 0 < (N : ℝ) * ((m.pd.T - m.pd.R) + (m.pd.P - m.pd.S)) + 2 * (m.pd.R - m.pd.P) := by
      nlinarith
    linarith [mul_pos hΘ_pos h2]
  have hquot : 0 <
      ((2 * ((N : ℝ) - 1)) * m.γ +
        ((m.Ω : ℝ) - 1) * ((N : ℝ) * (m.pd.T - m.pd.S) + ((N : ℝ) - 2) * (m.pd.P - m.pd.R))) /
        (m.Ω : ℝ) := div_pos hnum hΩ_pos
  linarith

/-- Benchmark Donation-game setup from Figure 1 (`\label{fig:markov}`, line 400): `R = 1, S = -1,
T = 2, P = 0` (`donationPayoffs 2 1`) and `Ω = 10` rounds. -/
def figure1Game (γ γ_s : ℝ) : GuiltGame :=
  ⟨donationPayoffs 2 1, γ, γ_s, 10⟩

@[simp]
theorem figure1Game_pd (γ γ_s : ℝ) : (figure1Game γ γ_s).pd = donationPayoffs 2 1 := by rfl
@[simp]
theorem figure1Game_gamma (γ γ_s : ℝ) : (figure1Game γ γ_s).γ = γ := by rfl
@[simp]
theorem figure1Game_gamma_s (γ γ_s : ℝ) : (figure1Game γ γ_s).γ_s = γ_s := by rfl
@[simp]
theorem figure1Game_omega (γ γ_s : ℝ) : (figure1Game γ γ_s).Ω = 10 := by rfl

/-- Figure 1, top-left panel (`N = 100, Ω = 10, β = 1, γ = 1 / 2, γ_s = 0`, Section 4.2 line 462):
when guilt cost `γ = 0.5 < c = 1` is too small, `DGDN` and `DGDS` both have stronger fixation
transitions into `DGCS` than the reverse (`T_{DGCS, DGDN} > T_{DGDN, DGCS}` and
`T_{DGCS, DGDS} > T_{DGDS, DGCS}`). -/
theorem figure1_markov_directions_col1_row1 :
    let m := figure1Game (1 / 2) 0
    guiltTransitionMatrix m 1 100 .DGDN .DGCS < guiltTransitionMatrix m 1 100 .DGCS .DGDN ∧
      guiltTransitionMatrix m 1 100 .DGDS .DGCS < guiltTransitionMatrix m 1 100 .DGCS .DGDS := by
  dsimp only
  rw [guiltTransitionMatrix_offDiag _ _ _ (by decide),
    guiltTransitionMatrix_offDiag _ _ _ (by decide),
    guiltTransitionMatrix_offDiag _ _ _ (by decide),
    guiltTransitionMatrix_offDiag _ _ _ (by decide)]
  have h1 : moranFermiFixationProb (payoffMatrix (figure1Game (1 / 2) 0)) 1 .DGDN .DGCS 100 <
      moranFermiFixationProb (payoffMatrix (figure1Game (1 / 2) 0)) 1 .DGCS .DGDN 100 := by
    rw [moranFermiFixationProb_gt_iff _ zero_lt_one (by decide)]
    simp [GuiltGame.theta_def]
    norm_num
  have h2 : moranFermiFixationProb (payoffMatrix (figure1Game (1 / 2) 0)) 1 .DGDS .DGCS 100 <
      moranFermiFixationProb (payoffMatrix (figure1Game (1 / 2) 0)) 1 .DGCS .DGDS 100 := by
    rw [moranFermiFixationProb_gt_iff _ zero_lt_one (by decide)]
    simp [GuiltGame.theta_def]
    norm_num
  exact ⟨by linarith, by linarith⟩

/-- Figure 1, top-right panel (`N = 100, Ω = 10, β = 1, γ = 2, γ_s = 0`, Section 4.2 lines
461–463): at intermediate guilt cost `γ = 2 > c = 1` and zero social cost, `DGCS` has stronger
fixation transitions against all three defective strategies (`D`, `DGDN`, `DGDS`), while `C` has a
stronger transition against `DGCS` and `D` has a stronger transition against `C`. -/
theorem figure1_markov_directions_col2_row1 :
    let m := figure1Game 2 0
    guiltTransitionMatrix m 1 100 .DGCS .D < guiltTransitionMatrix m 1 100 .D .DGCS ∧
      guiltTransitionMatrix m 1 100 .DGCS .DGDN < guiltTransitionMatrix m 1 100 .DGDN .DGCS ∧
      guiltTransitionMatrix m 1 100 .DGCS .DGDS < guiltTransitionMatrix m 1 100 .DGDS .DGCS ∧
      guiltTransitionMatrix m 1 100 .C .DGCS < guiltTransitionMatrix m 1 100 .DGCS .C ∧
      guiltTransitionMatrix m 1 100 .D .C < guiltTransitionMatrix m 1 100 .C .D := by
  dsimp only
  repeat rw [guiltTransitionMatrix_offDiag _ _ _ (by decide)]
  have hD : moranFermiFixationProb (payoffMatrix (figure1Game 2 0)) 1 .DGCS .D 100 <
      moranFermiFixationProb (payoffMatrix (figure1Game 2 0)) 1 .D .DGCS 100 := by
    rw [moranFermiFixationProb_gt_iff _ zero_lt_one (by decide)]
    simp [GuiltGame.theta_def]; norm_num
  have hDGDN : moranFermiFixationProb (payoffMatrix (figure1Game 2 0)) 1 .DGCS .DGDN 100 <
      moranFermiFixationProb (payoffMatrix (figure1Game 2 0)) 1 .DGDN .DGCS 100 := by
    rw [moranFermiFixationProb_gt_iff _ zero_lt_one (by decide)]
    simp [GuiltGame.theta_def]; norm_num
  have hDGDS : moranFermiFixationProb (payoffMatrix (figure1Game 2 0)) 1 .DGCS .DGDS 100 <
      moranFermiFixationProb (payoffMatrix (figure1Game 2 0)) 1 .DGDS .DGCS 100 := by
    rw [moranFermiFixationProb_gt_iff _ zero_lt_one (by decide)]
    simp [GuiltGame.theta_def]; norm_num
  have hC : moranFermiFixationProb (payoffMatrix (figure1Game 2 0)) 1 .C .DGCS 100 <
      moranFermiFixationProb (payoffMatrix (figure1Game 2 0)) 1 .DGCS .C 100 := by
    rw [moranFermiFixationProb_gt_iff _ zero_lt_one (by decide)]
    simp [GuiltGame.theta_def]; norm_num
  have hDC : moranFermiFixationProb (payoffMatrix (figure1Game 2 0)) 1 .D .C 100 <
      moranFermiFixationProb (payoffMatrix (figure1Game 2 0)) 1 .C .D 100 := by
    rw [moranFermiFixationProb_gt_iff _ zero_lt_one (by decide)]
    simp; norm_num
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Figure 1, middle-right panel (`N = 100, Ω = 10, β = 1, γ = 2, γ_s = 1 / 10`, Section 4.1 line
439 & Section 4.2 line 465): for small positive social cost `γ_s = 0.1`, the exact finite-`N`
small-mutation Markov chain exhibits the cyclic transition loop `DGCS → DGCN → D → DGCS`. -/
theorem figure1_markov_cycle_col2_row2 :
    let m := figure1Game 2 (1 / 10)
    guiltTransitionMatrix m 1 100 .DGCN .DGCS < guiltTransitionMatrix m 1 100 .DGCS .DGCN ∧
      guiltTransitionMatrix m 1 100 .D .DGCN < guiltTransitionMatrix m 1 100 .DGCN .D ∧
      guiltTransitionMatrix m 1 100 .DGCS .D < guiltTransitionMatrix m 1 100 .D .DGCS := by
  dsimp only
  repeat rw [guiltTransitionMatrix_offDiag _ _ _ (by decide)]
  have h1 : moranFermiFixationProb (payoffMatrix (figure1Game 2 (1 / 10))) 1 .DGCN .DGCS 100 <
      moranFermiFixationProb (payoffMatrix (figure1Game 2 (1 / 10))) 1 .DGCS .DGCN 100 := by
    rw [moranFermiFixationProb_gt_iff _ zero_lt_one (by decide)]
    simp [GuiltGame.theta_def]; norm_num
  have h2 : moranFermiFixationProb (payoffMatrix (figure1Game 2 (1 / 10))) 1 .D .DGCN 100 <
      moranFermiFixationProb (payoffMatrix (figure1Game 2 (1 / 10))) 1 .DGCN .D 100 := by
    rw [moranFermiFixationProb_gt_iff _ zero_lt_one (by decide)]
    simp [GuiltGame.theta_def]; norm_num
  have h3 : moranFermiFixationProb (payoffMatrix (figure1Game 2 (1 / 10))) 1 .DGCS .D 100 <
      moranFermiFixationProb (payoffMatrix (figure1Game 2 (1 / 10))) 1 .D .DGCS 100 := by
    rw [moranFermiFixationProb_gt_iff _ zero_lt_one (by decide)]
    simp [GuiltGame.theta_def]; norm_num
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Figure 1, bottom-right panel (`N = 100, Ω = 10, β = 1, γ = 2, γ_s = 1 / 2`, Section 4.2):
at `γ = 2, γ_s = 0.5`, `γ + (Ω + 1) * γ_s = 7.5 < 9 = (Ω - 1) * (b - c)` still holds, preserving
the finite-population transition cycle `DGCS → DGCN → D → DGCS`. -/
theorem figure1_markov_cycle_col2_row3 :
    let m := figure1Game 2 (1 / 2)
    guiltTransitionMatrix m 1 100 .DGCN .DGCS < guiltTransitionMatrix m 1 100 .DGCS .DGCN ∧
      guiltTransitionMatrix m 1 100 .D .DGCN < guiltTransitionMatrix m 1 100 .DGCN .D ∧
      guiltTransitionMatrix m 1 100 .DGCS .D < guiltTransitionMatrix m 1 100 .D .DGCS := by
  dsimp only
  repeat rw [guiltTransitionMatrix_offDiag _ _ _ (by decide)]
  have h1 : moranFermiFixationProb (payoffMatrix (figure1Game 2 (1 / 2))) 1 .DGCN .DGCS 100 <
      moranFermiFixationProb (payoffMatrix (figure1Game 2 (1 / 2))) 1 .DGCS .DGCN 100 := by
    rw [moranFermiFixationProb_gt_iff _ zero_lt_one (by decide)]
    simp [GuiltGame.theta_def]; norm_num
  have h2 : moranFermiFixationProb (payoffMatrix (figure1Game 2 (1 / 2))) 1 .D .DGCN 100 <
      moranFermiFixationProb (payoffMatrix (figure1Game 2 (1 / 2))) 1 .DGCN .D 100 := by
    rw [moranFermiFixationProb_gt_iff _ zero_lt_one (by decide)]
    simp [GuiltGame.theta_def]; norm_num
  have h3 : moranFermiFixationProb (payoffMatrix (figure1Game 2 (1 / 2))) 1 .DGCS .D 100 <
      moranFermiFixationProb (payoffMatrix (figure1Game 2 (1 / 2))) 1 .D .DGCS 100 := by
    rw [moranFermiFixationProb_gt_iff _ zero_lt_one (by decide)]
    simp [GuiltGame.theta_def]; norm_num
  exact ⟨by linarith, by linarith, by linarith⟩

/-! ### 2. Structured population topologies (Section 2.5.1) -/

private lemma zmod_one_ne_zero {L : ℕ} (hL : 3 ≤ L) :
    (1 : ZMod L) ≠ 0 := by
  intro h
  have hdvd : L ∣ 1 := (ZMod.natCast_eq_zero_iff 1 L).mp (by simpa using h)
  have hle := Nat.le_of_dvd zero_lt_one hdvd
  omega

private lemma zmod_one_ne_neg_one {L : ℕ} (hL : 3 ≤ L) :
    (1 : ZMod L) ≠ (-1 : ZMod L) := by
  intro h
  have h2 : ((2 : ℕ) : ZMod L) = 0 := by
    have : (1 : ZMod L) + 1 = 0 := by linear_combination h
    exact_mod_cast this
  have hdvd : L ∣ 2 := (ZMod.natCast_eq_zero_iff 2 L).mp h2
  have hle := Nat.le_of_dvd (by decide) hdvd
  omega

/-- Periodic `L × L` square lattice (`ZMod L × ZMod L`) with von Neumann four-neighbour adjacency
(Section 2.5.1, line 348): two sites `(x₁, y₁)` and `(x₂, y₂)` are adjacent when they differ by
`±1` in one coordinate and agree in the other (with `3 ≤ L` ensuring `+1 ≠ -1` and
irreflexivity). -/
def periodicSquareLattice (L : ℕ) (hL : 3 ≤ L) : SimpleGraph (ZMod L × ZMod L) where
  Adj u v :=
    ((v.1 = u.1 + 1 ∨ v.1 = u.1 - 1) ∧ v.2 = u.2) ∨
      (v.1 = u.1 ∧ (v.2 = u.2 + 1 ∨ v.2 = u.2 - 1))
  symm := ⟨fun u v h ↦ by
    rcases h with ⟨hx | hx, hy⟩ | ⟨hx, hy | hy⟩
    · left; refine ⟨Or.inr ?_, hy.symm⟩; rw [hx]; ring
    · left; refine ⟨Or.inl ?_, hy.symm⟩; rw [hx]; ring
    · right; refine ⟨hx.symm, Or.inr ?_⟩; rw [hy]; ring
    · right; refine ⟨hx.symm, Or.inl ?_⟩; rw [hy]; ring⟩
  loopless := ⟨fun u h ↦ by
    have h10 := zmod_one_ne_zero hL
    rcases h with ⟨hx | hx, _⟩ | ⟨_, hy | hy⟩
    · exact h10 (by linear_combination -hx)
    · exact h10 (by linear_combination hx)
    · exact h10 (by linear_combination -hy)
    · exact h10 (by linear_combination hy)⟩

@[simp, grind =]
theorem periodicSquareLattice_adj {L : ℕ} (hL : 3 ≤ L) (u v : ZMod L × ZMod L) :
    (periodicSquareLattice L hL).Adj u v ↔
      ((v.1 = u.1 + 1 ∨ v.1 = u.1 - 1) ∧ v.2 = u.2) ∨
        (v.1 = u.1 ∧ (v.2 = u.2 + 1 ∨ v.2 = u.2 - 1)) := by
  rfl

/-- Decidable adjacency on `periodicSquareLattice L`. -/
instance instDecidableRelPeriodicSquareLattice (L : ℕ) (hL : 3 ≤ L) :
    DecidableRel (periodicSquareLattice L hL).Adj := fun u v ↦
  decidable_of_iff
    (((v.1 = u.1 + 1 ∨ v.1 = u.1 - 1) ∧ v.2 = u.2) ∨
      (v.1 = u.1 ∧ (v.2 = u.2 + 1 ∨ v.2 = u.2 - 1)))
    (periodicSquareLattice_adj hL u v).symm

/-- Every vertex of the periodic square lattice `periodicSquareLattice L hL` (`3 ≤ L`) has exact
degree `4` (`IsRegularOfDegree 4`, matching Section 2.5.1, line 348). -/
theorem isRegularOfDegree_four_periodicSquareLattice (L : ℕ) [NeZero L] (hL : 3 ≤ L) :
    (periodicSquareLattice L hL).IsRegularOfDegree 4 := by
  intro u
  rw [SimpleGraph.degree]
  let n1 : ZMod L × ZMod L := (u.1 + 1, u.2)
  let n2 : ZMod L × ZMod L := (u.1 - 1, u.2)
  let n3 : ZMod L × ZMod L := (u.1, u.2 + 1)
  let n4 : ZMod L × ZMod L := (u.1, u.2 - 1)
  have h10 := zmod_one_ne_zero hL
  have h1neg1 := zmod_one_ne_neg_one hL
  have hneig : (periodicSquareLattice L hL).neighborFinset u = {n1, n2, n3, n4} := by
    ext v
    rw [SimpleGraph.mem_neighborFinset, periodicSquareLattice_adj]
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, n1, n2, n3, n4]
    tauto
  rw [hneig]
  have h12 : n1 ≠ n2 := fun h ↦ h1neg1 (by
    have := congrArg Prod.fst h; dsimp [n1, n2] at this; linear_combination this)
  have h13 : n1 ≠ n3 := fun h ↦ h10 (by
    have := congrArg Prod.fst h; dsimp [n1, n3] at this; linear_combination this)
  have h14 : n1 ≠ n4 := fun h ↦ h10 (by
    have := congrArg Prod.fst h; dsimp [n1, n4] at this; linear_combination this)
  have h23 : n2 ≠ n3 := fun h ↦ h10 (by
    have := congrArg Prod.fst h; dsimp [n2, n3] at this; linear_combination -this)
  have h24 : n2 ≠ n4 := fun h ↦ h10 (by
    have := congrArg Prod.fst h; dsimp [n2, n4] at this; linear_combination -this)
  have h34 : n3 ≠ n4 := fun h ↦ h1neg1 (by
    have := congrArg Prod.snd h; dsimp [n3, n4] at this; linear_combination this)
  rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
    Finset.card_insert_of_notMem (by simp [h23, h24]),
    Finset.card_insert_of_notMem (by simp [h34]),
    Finset.card_singleton]

/-- Concrete `30 × 30` periodic square lattice population of size `N = 900` used in Section 2.5.1
(line 348) and Figure 3. -/
theorem card_periodicSquareLattice_30 :
    Fintype.card (ZMod 30 × ZMod 30) = 900 ∧
      (periodicSquareLattice 30 (by decide)).IsRegularOfDegree 4 :=
  ⟨by simp [ZMod.card], isRegularOfDegree_four_periodicSquareLattice 30 (by decide)⟩

/-- Average degree (connectivity `z`) of a finite simple graph `G` on vertex type `V` (Section
2.5.1, line 350). -/
noncomputable def averageConnectivity {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℝ :=
  (∑ v : V, (G.degree v : ℝ)) / (Fintype.card V : ℝ)

/-- Handshaking / degree-sum formula for `averageConnectivity`: on any finite graph `G`,
`averageConnectivity G = (2 * #G.edgeFinset) / |V|`. -/
theorem averageConnectivity_eq_two_mul_edges_div_card {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    averageConnectivity G = (2 * (G.edgeFinset.card : ℝ)) / (Fintype.card V : ℝ) := by
  rw [averageConnectivity]
  have hsum : (∑ v : V, (G.degree v : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  rw [hsum]

/-- Exact edge count `e₀ + m * (N - m₀)` of a Barabási–Albert preferential-attachment network
grown from an initial seed of `m₀` vertices and `e₀` edges by attaching each of the `N - m₀`
new vertices to `m` distinct existing vertices (Section 2.5.1, line 350). -/
def barabasiAlbertEdgeCount (e₀ m m₀ N : ℕ) : ℕ :=
  e₀ + m * (N - m₀)

/-- Section 2.5.1 (line 350): in a Barabási–Albert network with attachment parameter `m` (`m₀ ≤ N`,
`1 ≤ N`), the average connectivity `2 * barabasiAlbertEdgeCount e₀ m m₀ N / N` equals
`2 * m + 2 * (e₀ - m * m₀) / N`, converging to `z = 2 * m` as `N → ∞` (and equal to `2 * m` at
every `N ≥ m₀` whenever `e₀ = m * m₀`; for `m = 2`, `z = 4`). -/
theorem averageConnectivity_barabasiAlbert_limit (e₀ m m₀ : ℕ) {N : ℕ} (hm₀ : m₀ ≤ N)
    (hN : 1 ≤ N) :
    (2 * (barabasiAlbertEdgeCount e₀ m m₀ N : ℝ)) / (N : ℝ) - 2 * (m : ℝ) =
      2 * ((e₀ : ℝ) - (m : ℝ) * (m₀ : ℝ)) / (N : ℝ) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [barabasiAlbertEdgeCount, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hm₀]
  field_simp [hN_ne]
  ring

/-! ### 3. Network fitness and clustering protection of `DGCN` (Sections 2.5.2 & 4.3) -/

/-- Accumulated interaction fitness of focal agent `v` on network `G` under strategy profile
`cfg : V → GuiltStrategy`: the sum of `payoffMatrix m (cfg v) (cfg u)` over all immediate
neighbours `u ∈ G.neighborFinset v` (Section 2.5.2, line 387). -/
noncomputable def networkCumulativeFitness {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (m : GuiltGame) (cfg : V → GuiltStrategy) (v : V) : ℝ :=
  ∑ u ∈ G.neighborFinset v, payoffMatrix m (cfg v) (cfg u)

/-- Asynchronous network imitation probability along a directed comparison `(v, w)` (`G.Adj v w`):
agent `v` adopts neighbour `w`'s strategy with Fermi probability
`fermiProb β (networkCumulativeFitness G m cfg v) (networkCumulativeFitness G m cfg w)` (Section
2.5.2, lines 387–388). -/
noncomputable def networkImitationProb {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (m : GuiltGame) (β : ℝ) (cfg : V → GuiltStrategy) (v w : V) : ℝ :=
  fermiProb β (networkCumulativeFitness G m cfg v) (networkCumulativeFitness G m cfg w)

/-- Analytical clustering protection of non-social adaptive guilt (`DGCN`) on structured networks
(Section 4.3, lines 494–503 and Figure 4): suppose a `DGCN` player `v` belongs to an emotionally
adaptive cluster (every neighbour of `v` except one boundary `D` neighbour `w` plays `DGCN` or
`DGCS`, with degree `d`), while the adjacent `D` player `w` has degree `d` with `w`'s single
adaptive neighbour being `v` (and `d - 1` `D` neighbours). Whenever `m.pd.P = 0` (e.g. any
Donation game) and
`(d : ℝ) * m.γ + ((m.Ω : ℝ) - 1) * (m.pd.T - m.pd.S) <`
`((d : ℝ) - 1) * ((m.Ω : ℝ) - 1) * m.pd.R`, the clustered `DGCN` player achieves strictly higher
accumulated network fitness than the `D` exploiter, so `w` imitates `v` (`DGCN`) with strictly
higher Fermi probability than `v` imitates `w` for all `0 < β`. -/
theorem clustered_DGCN_beats_exposed_D {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (m : GuiltGame) (hΩ : 2 ≤ m.Ω) (hP : m.pd.P = 0)
    {cfg : V → GuiltStrategy} {v w : V} (hvw : G.Adj v w)
    (hv_strat : cfg v = .DGCN) (hw_strat : cfg w = .D)
    {d : ℕ} (hdv : G.degree v = d) (hdw : G.degree w = d)
    (hv_cluster : ∀ u ∈ (G.neighborFinset v).erase w, cfg u = .DGCN ∨ cfg u = .DGCS)
    (hw_exposed : ∀ u ∈ (G.neighborFinset w).erase v, cfg u = .D)
    (hthresh :
      (d : ℝ) * m.γ + ((m.Ω : ℝ) - 1) * (m.pd.T - m.pd.S) <
        ((d : ℝ) - 1) * ((m.Ω : ℝ) - 1) * m.pd.R)
    {β : ℝ} (hβ : 0 < β) :
    networkCumulativeFitness G m cfg w < networkCumulativeFitness G m cfg v ∧
      networkImitationProb G m β cfg v w < networkImitationProb G m β cfg w v := by
  have hΩ_pos : (0 : ℝ) < (m.Ω : ℝ) := by exact_mod_cast (by omega : 0 < m.Ω)
  have hw_mem : w ∈ G.neighborFinset v := (G.mem_neighborFinset v w).mpr hvw
  have hv_mem : v ∈ G.neighborFinset w := (G.mem_neighborFinset w v).mpr hvw.symm
  have hd_ge1 : 1 ≤ d := by
    rw [← hdv]
    exact Finset.card_pos.mpr ⟨w, hw_mem⟩
  have hcard_v : ((G.neighborFinset v).erase w).card = d - 1 := by
    rw [Finset.card_erase_of_mem hw_mem, SimpleGraph.card_neighborFinset_eq_degree, hdv]
  have hcard_w : ((G.neighborFinset w).erase v).card = d - 1 := by
    rw [Finset.card_erase_of_mem hv_mem, SimpleGraph.card_neighborFinset_eq_degree, hdw]
  have hfit_v : networkCumulativeFitness G m cfg v =
      (m.pd.P - m.γ + m.pd.S * m.theta) / (m.Ω : ℝ) +
        ((d : ℝ) - 1) * ((m.pd.P - m.γ + m.pd.R * m.theta) / (m.Ω : ℝ)) := by
    rw [networkCumulativeFitness, ← Finset.add_sum_erase _ _ hw_mem, hv_strat, hw_strat,
      payoffMatrix_DGCN_D]
    have hcongr : ∀ u ∈ (G.neighborFinset v).erase w,
        payoffMatrix m .DGCN (cfg u) = (m.pd.P - m.γ + m.pd.R * m.theta) / (m.Ω : ℝ) := by
      intro u hu
      rcases hv_cluster u hu with h1 | h2
      · rw [h1, payoffMatrix_DGCN_DGCN]
      · rw [h2, payoffMatrix_DGCN_DGCS]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hcard_v, nsmul_eq_mul,
      Nat.cast_sub hd_ge1, Nat.cast_one]
  have hfit_w : networkCumulativeFitness G m cfg w =
      (m.pd.P + m.pd.T * m.theta) / (m.Ω : ℝ) + ((d : ℝ) - 1) * m.pd.P := by
    rw [networkCumulativeFitness, ← Finset.add_sum_erase _ _ hv_mem, hw_strat, hv_strat,
      payoffMatrix_D_DGCN]
    have hcongr : ∀ u ∈ (G.neighborFinset w).erase v, payoffMatrix m .D (cfg u) = m.pd.P := by
      intro u hu
      rw [hw_exposed u hu, payoffMatrix_D_D]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hcard_w, nsmul_eq_mul,
      Nat.cast_sub hd_ge1, Nat.cast_one]
  have hfit_lt : networkCumulativeFitness G m cfg w < networkCumulativeFitness G m cfg v := by
    rw [hfit_w, hfit_v, hP, GuiltGame.theta_def]
    have hdiff :
        ((0 - m.γ + m.pd.S * ((m.Ω : ℝ) - 1)) / (m.Ω : ℝ) +
          ((d : ℝ) - 1) * ((0 - m.γ + m.pd.R * ((m.Ω : ℝ) - 1)) / (m.Ω : ℝ))) -
        ((0 + m.pd.T * ((m.Ω : ℝ) - 1)) / (m.Ω : ℝ) + ((d : ℝ) - 1) * 0) =
        (((d : ℝ) - 1) * ((m.Ω : ℝ) - 1) * m.pd.R -
          ((d : ℝ) * m.γ + ((m.Ω : ℝ) - 1) * (m.pd.T - m.pd.S))) / (m.Ω : ℝ) := by
      field_simp [hΩ_pos.ne']
      ring
    have hquot : 0 < (((d : ℝ) - 1) * ((m.Ω : ℝ) - 1) * m.pd.R -
        ((d : ℝ) * m.γ + ((m.Ω : ℝ) - 1) * (m.pd.T - m.pd.S))) / (m.Ω : ℝ) :=
      div_pos (by linarith) hΩ_pos
    linarith
  refine ⟨hfit_lt, ?_⟩
  rw [networkImitationProb, networkImitationProb]
  exact fermiProb_strictMono hβ (by linarith)

/-- Concrete intended-domain instantiation on the `30 × 30` periodic square lattice (`d = 4`) at the
Figure 4(C) parameter regime (`b = 4, c = 1, γ = 1, γ_s = 1, Ω = 10, β = 1`, caption of Figure 4 at
line 480): a clustered `DGCN` site `(0, 0)` strictly outperforms an adjacent exposed `D` site
`(1, 0)`. -/
theorem figure4C_lattice_cluster_witness :
    let G := periodicSquareLattice 30 (by decide)
    let m : GuiltGame := ⟨donationPayoffs 4 1, 1, 1, 10⟩
    let v : ZMod 30 × ZMod 30 := (0, 0)
    let w : ZMod 30 × ZMod 30 := (1, 0)
    let cfg : ZMod 30 × ZMod 30 → GuiltStrategy := fun u ↦
      if u = (0, 0) ∨ u = (29, 0) ∨ u = (0, 1) ∨ u = (0, 29) then .DGCN else .D
    networkCumulativeFitness G m cfg w < networkCumulativeFitness G m cfg v ∧
      networkImitationProb G m 1 cfg v w < networkImitationProb G m 1 cfg w v := by
  let G := periodicSquareLattice 30 (by decide)
  let m : GuiltGame := ⟨donationPayoffs 4 1, 1, 1, 10⟩
  let v : ZMod 30 × ZMod 30 := (0, 0)
  let w : ZMod 30 × ZMod 30 := (1, 0)
  let cfg : ZMod 30 × ZMod 30 → GuiltStrategy := fun u ↦
    if u = (0, 0) ∨ u = (29, 0) ∨ u = (0, 1) ∨ u = (0, 29) then .DGCN else .D
  have hreg := isRegularOfDegree_four_periodicSquareLattice 30 (by decide)
  have hvw : G.Adj v w := by
    rw [periodicSquareLattice_adj]
    left
    exact ⟨Or.inl (by decide), rfl⟩
  have hP : m.pd.P = 0 := donationPayoffs_P 4 1
  have hv_cfg : cfg v = .DGCN := by decide
  have hw_cfg : cfg w = .D := by decide
  have h0m1 : (0 : ZMod 30) - 1 = 29 := by decide
  have h1p1 : (1 : ZMod 30) + 1 = 2 := by decide
  refine clustered_DGCN_beats_exposed_D G m (by decide) hP hvw hv_cfg hw_cfg
    (hreg v) (hreg w) ?_ ?_ ?_ zero_lt_one
  · intro u hu
    left
    have hmem : u ∈ G.neighborFinset v := Finset.mem_of_mem_erase hu
    have hne : u ≠ w := Finset.ne_of_mem_erase hu
    rw [SimpleGraph.mem_neighborFinset, periodicSquareLattice_adj] at hmem
    rcases hmem with ⟨hx | hx, hy⟩ | ⟨hx, hy | hy⟩
    · exfalso; apply hne; ext
      · simpa [v, w] using hx
      · simpa [v, w] using hy
    · have hu_eq : u = (29, 0) := Prod.ext (hx.trans h0m1) hy
      rw [hu_eq]; decide
    · have hu_eq : u = (0, 1) := Prod.ext hx (by simpa [v] using hy)
      rw [hu_eq]; decide
    · have hu_eq : u = (0, 29) := Prod.ext hx (hy.trans h0m1)
      rw [hu_eq]; decide
  · intro u hu
    have hmem : u ∈ G.neighborFinset w := Finset.mem_of_mem_erase hu
    have hne : u ≠ v := Finset.ne_of_mem_erase hu
    rw [SimpleGraph.mem_neighborFinset, periodicSquareLattice_adj] at hmem
    rcases hmem with ⟨hx | hx, hy⟩ | ⟨hx, hy | hy⟩
    · have hu_eq : u = (2, 0) := Prod.ext (hx.trans h1p1) hy
      rw [hu_eq]; decide
    · exfalso; apply hne; ext
      · simpa [v, w] using hx
      · simpa [v, w] using hy
    · have hu_eq : u = (1, 1) := Prod.ext hx (by simpa [w] using hy)
      rw [hu_eq]; decide
    · have hu_eq : u = (1, 29) := Prod.ext hx (hy.trans h0m1)
      rw [hu_eq]; decide
  · simp [m]
    norm_num

end Papers.arxiv_2302_09859

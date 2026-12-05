module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chirag Ramesh Srivatsa, Chandra R. Murthy,
   "Channel State Information Based User Censoring in Irregular Repetition Slotted Aloha",
   arXiv:2302.12489 (v1), https://arxiv.org/abs/2302.12489. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Logic.Relation

import Mathlib.Tactic

/-!
# System Model and Successive Interference Cancellation for Censored IRSA

Formalization in Lean under standard Lean axioms of the uplink Censored Irregular Repetition Slotted
Aloha (C-IRSA) system model, post-combining signal decomposition, SINR threshold decoding model,
iterative successive interference cancellation (SIC) algorithm, empirical packet loss rates and
throughput, finite-iteration stabilization, and order-independence (confluence) of maximal SIC
decoding sequences.

## Main declarations

* `Papers.«arxiv-2302.12489».IsBinaryAccessMatrix`,
  `Papers.«arxiv-2302.12489».isBinaryAccessMatrix_def`,
  `Papers.«arxiv-2302.12489».isBinaryAccessMatrix_iff`: $\{0,1\}$-valued $T \times M$ access
  pattern matrices.
* `Papers.«arxiv-2302.12489».activityIndicator`,
  `Papers.«arxiv-2302.12489».activityIndicator_def`,
  `Papers.«arxiv-2302.12489».activityIndicator_eq_one`,
  `Papers.«arxiv-2302.12489».activityIndicator_eq_zero`,
  `Papers.«arxiv-2302.12489».activityIndicator_nonneg`,
  `Papers.«arxiv-2302.12489».activityIndicator_le_one`,
  `Papers.«arxiv-2302.12489».activeUsers`, `Papers.«arxiv-2302.12489».activeUsers_def`,
  `Papers.«arxiv-2302.12489».mem_activeUsers_iff`,
  `Papers.«arxiv-2302.12489».activityIndicator_eq_one_iff`,
  `Papers.«arxiv-2302.12489».activityIndicator_eq_zero_iff`,
  `Papers.«arxiv-2302.12489».activeUserCount`, `Papers.«arxiv-2302.12489».activeUserCount_def`,
  `Papers.«arxiv-2302.12489».systemLoad`, `Papers.«arxiv-2302.12489».systemLoad_def`,
  `Papers.«arxiv-2302.12489».activeLoad`, `Papers.«arxiv-2302.12489».activeLoad_def`,
  `Papers.«arxiv-2302.12489».activeLoad_nonneg`,
  `Papers.«arxiv-2302.12489».activeLoad_le_systemLoad`: CSI self-censoring indicators, active
  user sets, and system/active loads.
* `Papers.«arxiv-2302.12489».rxSignal`, `Papers.«arxiv-2302.12489».rxSignal_def`,
  `Papers.«arxiv-2302.12489».residualRxSignal`, `Papers.«arxiv-2302.12489».residualRxSignal_def`,
  `Papers.«arxiv-2302.12489».residualRxSignal_univ_eq_rxSignal`,
  `Papers.«arxiv-2302.12489».processedSignal`, `Papers.«arxiv-2302.12489».processedSignal_def`,
  `Papers.«arxiv-2302.12489».desiredSignalTerm`,
  `Papers.«arxiv-2302.12489».desiredSignalTerm_def`,
  `Papers.«arxiv-2302.12489».muiSignalTerm`, `Papers.«arxiv-2302.12489».muiSignalTerm_def`,
  `Papers.«arxiv-2302.12489».noiseSignalTerm`, `Papers.«arxiv-2302.12489».noiseSignalTerm_def`,
  `Papers.«arxiv-2302.12489».processedSignal_eq_desired_add_mui_add_noise`: initial and residual
  received signals and conjugate-matched signal decomposition into desired, MUI, and noise terms.
* `Papers.«arxiv-2302.12489».userSINR`, `Papers.«arxiv-2302.12489».userSINR_def`,
  `Papers.«arxiv-2302.12489».userSINR_nonneg`,
  `Papers.«arxiv-2302.12489».userSINR_eq_zero_of_notMem_activeUsers`,
  `Papers.«arxiv-2302.12489».userSINR_eq_zero_of_access_zero`,
  `Papers.«arxiv-2302.12489».userSINR_antitone_set`,
  `Papers.«arxiv-2302.12489».unique_decodable_user_in_slot`: per-slot user SINR, monotonicity
  under residual set shrinkage, and single-user capture uniqueness for $\gamma_{\mathrm{th}} \ge 1$.
* `Papers.«arxiv-2302.12489».sicSlotStep`, `Papers.«arxiv-2302.12489».sicSlotStep_def`,
  `Papers.«arxiv-2302.12489».mem_sicSlotStep_iff`,
  `Papers.«arxiv-2302.12489».sicSlotStep_subset`,
  `Papers.«arxiv-2302.12489».sicIterStep`, `Papers.«arxiv-2302.12489».sicIterStep_def`,
  `Papers.«arxiv-2302.12489».sicIterStep_subset`,
  `Papers.«arxiv-2302.12489».sicDecode`, `Papers.«arxiv-2302.12489».sicDecode_def`,
  `Papers.«arxiv-2302.12489».sicDecode_subset_univ`,
  `Papers.«arxiv-2302.12489».sicDecode_antitone_iter`,
  `Papers.«arxiv-2302.12489».empiricalPLR`, `Papers.«arxiv-2302.12489».empiricalPLR_def`,
  `Papers.«arxiv-2302.12489».empiricalThroughput`,
  `Papers.«arxiv-2302.12489».empiricalThroughput_def`,
  `Papers.«arxiv-2302.12489».empiricalActivePLR`,
  `Papers.«arxiv-2302.12489».empiricalActivePLR_def`,
  `Papers.«arxiv-2302.12489».compl_activeUsers_subset_sicDecode`,
  `Papers.«arxiv-2302.12489».empiricalThroughput_eq_activeLoad_mul_one_sub_activePLR`,
  `Papers.«arxiv-2302.12489».empiricalActivePLR_nonneg`,
  `Papers.«arxiv-2302.12489».empiricalActivePLR_le_one`,
  `Papers.«arxiv-2302.12489».empiricalThroughput_nonneg`,
  `Papers.«arxiv-2302.12489».empiricalThroughput_le_activeLoad`,
  `Papers.«arxiv-2302.12489».sicDecode_stabilizes`,
  `Papers.«arxiv-2302.12489».IsValidSicStep`, `Papers.«arxiv-2302.12489».isValidSicStep_def`,
  `Papers.«arxiv-2302.12489».isValidSicStep_iff`,
  `Papers.«arxiv-2302.12489».IsSicTerminal`, `Papers.«arxiv-2302.12489».isSicTerminal_def`,
  `Papers.«arxiv-2302.12489».isSicTerminal_iff`,
  `Papers.«arxiv-2302.12489».sic_maximal_sequence_unique`,
  `Papers.«arxiv-2302.12489».sicDecode_reachable`,
  `Papers.«arxiv-2302.12489».isSicTerminal_sicDecode`,
  `Papers.«arxiv-2302.12489».sicDecode_eq_of_isSicTerminal`: iterative SIC decoding, empirical
  PLR/throughput identities, $M$-step stabilization, and confluence of maximal SIC sequences.
* `Papers.«arxiv-2302.12489».sampleAccessMatrix`,
  `Papers.«arxiv-2302.12489».sampleChannels`,
  `Papers.«arxiv-2302.12489».isBinaryAccessMatrix_sampleAccessMatrix`,
  `Papers.«arxiv-2302.12489».activeUserCount_sampleChannels`,
  `Papers.«arxiv-2302.12489».empiricalActivePLR_sample`: concrete 2-slot, 3-user witness
  demonstrating censoring and capture-assisted SIC recovery with zero active PLR.

## Source correspondence

From `UserCSISelfCensoringIRSAArxiv.tex`
(`arXiv:2302.12489v1`, Section II):

* Section II (Eq. (1)):
  `IsBinaryAccessMatrix`, `activityIndicator`, `activeUsers`, `activeUserCount`, `systemLoad`,
  `activeLoad`, and `rxSignal`.
* Section II-A ("SIC-based Decoding", Eqs. (2)--(3) and unnumbered post-combining signal):
  `residualRxSignal`, `processedSignal`, `desiredSignalTerm`, `muiSignalTerm`, `noiseSignalTerm`,
  `processedSignal_eq_desired_add_mui_add_noise`, `userSINR`, `userSINR_antitone_set`, and
  `unique_decodable_user_in_slot`.
* Algorithm 1: `sicSlotStep`, `sicIterStep`, `sicDecode`,
  `empiricalPLR`, `empiricalThroughput`, `empiricalActivePLR`,
  `empiricalThroughput_eq_activeLoad_mul_one_sub_activePLR`, `sicDecode_stabilizes`,
  `IsValidSicStep`, `IsSicTerminal`, `sic_maximal_sequence_unique`, and
  `sicDecode_eq_of_isSicTerminal`.
-/

@[expose] public section

namespace Papers.arxiv_2302_12489

/-! ### System model and user self-censoring -/

section SystemModel

/-- A $T \times M$ real matrix `G` is a binary access pattern matrix if every entry `G t m`
belongs to `{0, 1}`. -/
def IsBinaryAccessMatrix {T M : ℕ} (G : Matrix (Fin T) (Fin M) ℝ) : Prop :=
  ∀ t m, G t m = 0 ∨ G t m = 1

/-- Definitional unfolding of `IsBinaryAccessMatrix`. -/
theorem isBinaryAccessMatrix_def {T M : ℕ} (G : Matrix (Fin T) (Fin M) ℝ) :
    IsBinaryAccessMatrix G = ∀ t m, G t m = 0 ∨ G t m = 1 :=
  rfl

/-- Pointwise $\{0,1\}$-membership characterization of `IsBinaryAccessMatrix`. -/
@[simp, grind =]
theorem isBinaryAccessMatrix_iff {T M : ℕ} (G : Matrix (Fin T) (Fin M) ℝ) :
    IsBinaryAccessMatrix G ↔ ∀ t m, G t m = 0 ∨ G t m = 1 :=
  Iff.rfl

/-- Every entry of a binary access pattern matrix is nonnegative. -/
theorem IsBinaryAccessMatrix.nonneg {T M : ℕ} {G : Matrix (Fin T) (Fin M) ℝ}
    (hG : IsBinaryAccessMatrix G) (t : Fin T) (m : Fin M) :
    0 ≤ G t m := by
  rcases hG t m with h0 | h1
  · rw [h0]
  · rw [h1]
    exact zero_le_one

/-- Every entry of a binary access pattern matrix is at most `1`. -/
theorem IsBinaryAccessMatrix.le_one {T M : ℕ} {G : Matrix (Fin T) (Fin M) ℝ}
    (hG : IsBinaryAccessMatrix G) (t : Fin T) (m : Fin M) :
    G t m ≤ 1 := by
  rcases hG t m with h0 | h1
  · rw [h0]
    exact zero_le_one
  · rw [h1]

/-- Activity indicator $a_m = \mathbbm{1}\{|h_m|^2 \ge \nu\}$ of user `m` under censor threshold
`ν` and fading channel vector `h`. -/
noncomputable def activityIndicator {M : ℕ} (ν : ℝ) (h : Fin M → ℂ) (m : Fin M) : ℝ :=
  if ν ≤ Complex.normSq (h m) then 1 else 0

/-- Definitional unfolding of `activityIndicator`. -/
theorem activityIndicator_def {M : ℕ} (ν : ℝ) (h : Fin M → ℂ) (m : Fin M) :
    activityIndicator ν h m = if ν ≤ Complex.normSq (h m) then 1 else 0 :=
  rfl

/-- When `ν ≤ Complex.normSq (h m)`, the activity indicator equals `1`. -/
theorem activityIndicator_eq_one {M : ℕ} {ν : ℝ} {h : Fin M → ℂ} {m : Fin M}
    (hm : ν ≤ Complex.normSq (h m)) :
    activityIndicator ν h m = 1 :=
  ite_eq_left hm

/-- When `Complex.normSq (h m) < ν`, the activity indicator equals `0`. -/
theorem activityIndicator_eq_zero {M : ℕ} {ν : ℝ} {h : Fin M → ℂ} {m : Fin M}
    (hm : Complex.normSq (h m) < ν) :
    activityIndicator ν h m = 0 :=
  ite_eq_right (not_le_of_gt hm)

/-- The activity indicator is always nonnegative. -/
theorem activityIndicator_nonneg {M : ℕ} (ν : ℝ) (h : Fin M → ℂ) (m : Fin M) :
    0 ≤ activityIndicator ν h m := by
  rw [activityIndicator_def]
  split_ifs
  · exact zero_le_one
  · exact le_rfl

/-- The activity indicator is always at most `1`. -/
theorem activityIndicator_le_one {M : ℕ} (ν : ℝ) (h : Fin M → ℂ) (m : Fin M) :
    activityIndicator ν h m ≤ 1 := by
  rw [activityIndicator_def]
  split_ifs
  · exact le_rfl
  · exact zero_le_one

/-- The finite set $\mathcal{A} = \{i \in [M] : |h_i|^2 \ge \nu\}$ of uncensored (active)
users. -/
noncomputable def activeUsers {M : ℕ} (ν : ℝ) (h : Fin M → ℂ) : Finset (Fin M) :=
  Finset.univ.filter fun m ↦ ν ≤ Complex.normSq (h m)

/-- Definitional unfolding of `activeUsers`. -/
theorem activeUsers_def {M : ℕ} (ν : ℝ) (h : Fin M → ℂ) :
    activeUsers ν h = Finset.univ.filter fun m ↦ ν ≤ Complex.normSq (h m) :=
  rfl

/-- Membership characterization of `activeUsers`. -/
@[simp, grind =]
theorem mem_activeUsers_iff {M : ℕ} (ν : ℝ) (h : Fin M → ℂ) (m : Fin M) :
    m ∈ activeUsers ν h ↔ ν ≤ Complex.normSq (h m) := by
  rw [activeUsers_def, Finset.mem_filter]
  simp

/-- The activity indicator of user `m` equals `1` if and only if `m ∈ activeUsers ν h`. -/
theorem activityIndicator_eq_one_iff {M : ℕ} (ν : ℝ) (h : Fin M → ℂ) (m : Fin M) :
    activityIndicator ν h m = 1 ↔ m ∈ activeUsers ν h := by
  rw [activityIndicator_def, mem_activeUsers_iff]
  split_ifs with hm
  · simp [hm]
  · simp [hm]

/-- The activity indicator of user `m` equals `0` if and only if `m ∉ activeUsers ν h`. -/
theorem activityIndicator_eq_zero_iff {M : ℕ} (ν : ℝ) (h : Fin M → ℂ) (m : Fin M) :
    activityIndicator ν h m = 0 ↔ m ∉ activeUsers ν h := by
  rw [activityIndicator_def, mem_activeUsers_iff]
  split_ifs with hm
  · simp [hm]
  · simp [hm]

/-- Number $M_a = |\mathcal{A}|$ of active (uncensored) users. -/
noncomputable def activeUserCount {M : ℕ} (ν : ℝ) (h : Fin M → ℂ) : ℕ :=
  (activeUsers ν h).card

/-- Definitional unfolding of `activeUserCount`. -/
theorem activeUserCount_def {M : ℕ} (ν : ℝ) (h : Fin M → ℂ) :
    activeUserCount ν h = (activeUsers ν h).card :=
  rfl

/-- Nominal system load $L = M / T$ (users per slot). -/
noncomputable def systemLoad (M T : ℕ) : ℝ :=
  (M : ℝ) / (T : ℝ)

/-- Definitional unfolding of `systemLoad`. -/
theorem systemLoad_def (M T : ℕ) :
    systemLoad M T = (M : ℝ) / (T : ℝ) :=
  rfl

/-- Effective active load $L_a = M_a / T$ (active users per slot). -/
noncomputable def activeLoad {M : ℕ} (ν : ℝ) (h : Fin M → ℂ) (T : ℕ) : ℝ :=
  (activeUserCount ν h : ℝ) / (T : ℝ)

/-- Definitional unfolding of `activeLoad`. -/
theorem activeLoad_def {M : ℕ} (ν : ℝ) (h : Fin M → ℂ) (T : ℕ) :
    activeLoad ν h T = (activeUserCount ν h : ℝ) / (T : ℝ) :=
  rfl

/-- The active load is always nonnegative. -/
theorem activeLoad_nonneg {M : ℕ} (ν : ℝ) (h : Fin M → ℂ) (T : ℕ) :
    0 ≤ activeLoad ν h T := by
  rw [activeLoad_def]
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- The active load never exceeds the nominal system load `systemLoad M T`. -/
theorem activeLoad_le_systemLoad {M : ℕ} (ν : ℝ) (h : Fin M → ℂ) (T : ℕ) :
    activeLoad ν h T ≤ systemLoad M T := by
  rw [activeLoad_def, systemLoad_def, activeUserCount_def]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg T)
  exact Nat.cast_le.mpr (by simpa using Finset.card_le_univ (activeUsers ν h))

/-- Initial received signal $y_t = \sum_{m=1}^M \sqrt{\rho_0} a_m g_{tm} h_m x_m + n_t$ at the
base station in slot `t`. -/
noncomputable def rxSignal {T M : ℕ} (ρ₀ ν : ℝ) (G : Matrix (Fin T) (Fin M) ℝ)
    (h x : Fin M → ℂ) (n : Fin T → ℂ) (t : Fin T) : ℂ :=
  ∑ m, (Real.sqrt ρ₀ : ℂ) * (activityIndicator ν h m : ℂ) * (G t m : ℂ) * h m * x m + n t

/-- Definitional unfolding of `rxSignal`. -/
theorem rxSignal_def {T M : ℕ} (ρ₀ ν : ℝ) (G : Matrix (Fin T) (Fin M) ℝ)
    (h x : Fin M → ℂ) (n : Fin T → ℂ) (t : Fin T) :
    rxSignal ρ₀ ν G h x n t =
      ∑ m, (Real.sqrt ρ₀ : ℂ) * (activityIndicator ν h m : ℂ) * (G t m : ℂ) * h m * x m + n t :=
  rfl

end SystemModel

/-! ### Residual signals, conjugate combining, and per-slot SINR -/

section SicSignalsAndSinr

/-- Residual received signal $y_t^k = \sum_{i \in S} \sqrt{\rho_0} a_i g_{ti} h_i x_i + n_t$
in slot `t` when `S` is the set of users not yet decoded. -/
noncomputable def residualRxSignal {T M : ℕ} (ρ₀ ν : ℝ) (G : Matrix (Fin T) (Fin M) ℝ)
    (h x : Fin M → ℂ) (n : Fin T → ℂ) (S : Finset (Fin M)) (t : Fin T) : ℂ :=
  ∑ i ∈ S, (Real.sqrt ρ₀ : ℂ) * (activityIndicator ν h i : ℂ) * (G t i : ℂ) * h i * x i + n t

/-- Definitional unfolding of `residualRxSignal`. -/
theorem residualRxSignal_def {T M : ℕ} (ρ₀ ν : ℝ) (G : Matrix (Fin T) (Fin M) ℝ)
    (h x : Fin M → ℂ) (n : Fin T → ℂ) (S : Finset (Fin M)) (t : Fin T) :
    residualRxSignal ρ₀ ν G h x n S t =
      ∑ i ∈ S, (Real.sqrt ρ₀ : ℂ) * (activityIndicator ν h i : ℂ) * (G t i : ℂ) * h i * x i +
        n t :=
  rfl

/-- Before any user is cancelled (`S = Finset.univ`), `residualRxSignal` coincides with
`rxSignal`. -/
theorem residualRxSignal_univ_eq_rxSignal {T M : ℕ} (ρ₀ ν : ℝ) (G : Matrix (Fin T) (Fin M) ℝ)
    (h x : Fin M → ℂ) (n : Fin T → ℂ) (t : Fin T) :
    residualRxSignal ρ₀ ν G h x n Finset.univ t = rxSignal ρ₀ ν G h x n t :=
  rfl

/-- Conjugate-matched processed signal $\tilde{y}_{tm}^k = h_m^* y_t^k$ for decoding user `m` in
slot `t` given undecoded set `S`. -/
noncomputable def processedSignal {T M : ℕ} (ρ₀ ν : ℝ) (G : Matrix (Fin T) (Fin M) ℝ)
    (h x : Fin M → ℂ) (n : Fin T → ℂ) (S : Finset (Fin M)) (t : Fin T) (m : Fin M) : ℂ :=
  star (h m) * residualRxSignal ρ₀ ν G h x n S t

/-- Definitional unfolding of `processedSignal`. -/
theorem processedSignal_def {T M : ℕ} (ρ₀ ν : ℝ) (G : Matrix (Fin T) (Fin M) ℝ)
    (h x : Fin M → ℂ) (n : Fin T → ℂ) (S : Finset (Fin M)) (t : Fin T) (m : Fin M) :
    processedSignal ρ₀ ν G h x n S t m = star (h m) * residualRxSignal ρ₀ ν G h x n S t :=
  rfl

/-- Desired signal component $T_1 = \sqrt{\rho_0} a_m g_{tm} |h_m|^2 x_m$ in the processed
signal for user `m` in slot `t`. -/
noncomputable def desiredSignalTerm {T M : ℕ} (ρ₀ ν : ℝ) (G : Matrix (Fin T) (Fin M) ℝ)
    (h x : Fin M → ℂ) (t : Fin T) (m : Fin M) : ℂ :=
  (Real.sqrt ρ₀ : ℂ) * (activityIndicator ν h m : ℂ) * (G t m : ℂ) *
    (Complex.normSq (h m) : ℂ) * x m

/-- Definitional unfolding of `desiredSignalTerm`. -/
theorem desiredSignalTerm_def {T M : ℕ} (ρ₀ ν : ℝ) (G : Matrix (Fin T) (Fin M) ℝ)
    (h x : Fin M → ℂ) (t : Fin T) (m : Fin M) :
    desiredSignalTerm ρ₀ ν G h x t m =
      (Real.sqrt ρ₀ : ℂ) * (activityIndicator ν h m : ℂ) * (G t m : ℂ) *
        (Complex.normSq (h m) : ℂ) * x m :=
  rfl

/-- Multi-user interference (MUI) component
$T_2 = \sum_{i \in S \setminus \{m\}} \sqrt{\rho_0} a_i g_{ti} h_m^* h_i x_i$ in the processed
signal for user `m` in slot `t`. -/
noncomputable def muiSignalTerm {T M : ℕ} (ρ₀ ν : ℝ) (G : Matrix (Fin T) (Fin M) ℝ)
    (h x : Fin M → ℂ) (S : Finset (Fin M)) (t : Fin T) (m : Fin M) : ℂ :=
  ∑ i ∈ S.erase m, (Real.sqrt ρ₀ : ℂ) * (activityIndicator ν h i : ℂ) * (G t i : ℂ) *
    (star (h m) * h i) * x i

/-- Definitional unfolding of `muiSignalTerm`. -/
theorem muiSignalTerm_def {T M : ℕ} (ρ₀ ν : ℝ) (G : Matrix (Fin T) (Fin M) ℝ)
    (h x : Fin M → ℂ) (S : Finset (Fin M)) (t : Fin T) (m : Fin M) :
    muiSignalTerm ρ₀ ν G h x S t m =
      ∑ i ∈ S.erase m, (Real.sqrt ρ₀ : ℂ) * (activityIndicator ν h i : ℂ) * (G t i : ℂ) *
        (star (h m) * h i) * x i :=
  rfl

/-- Post-combining noise component $T_3 = h_m^* n_t$ for user `m` in slot `t`. -/
def noiseSignalTerm {T M : ℕ} (h : Fin M → ℂ) (n : Fin T → ℂ) (t : Fin T) (m : Fin M) : ℂ :=
  star (h m) * n t

/-- Definitional unfolding of `noiseSignalTerm`. -/
theorem noiseSignalTerm_def {T M : ℕ} (h : Fin M → ℂ) (n : Fin T → ℂ) (t : Fin T) (m : Fin M) :
    noiseSignalTerm h n t m = star (h m) * n t :=
  rfl

/-- For any undecoded user `m ∈ S`, the processed signal decomposes into the sum of the desired
signal term, the multi-user interference term, and the noise term. -/
theorem processedSignal_eq_desired_add_mui_add_noise {T M : ℕ} (ρ₀ ν : ℝ)
    (G : Matrix (Fin T) (Fin M) ℝ) (h x : Fin M → ℂ) (n : Fin T → ℂ)
    (S : Finset (Fin M)) (t : Fin T) {m : Fin M} (hm : m ∈ S) :
    processedSignal ρ₀ ν G h x n S t m =
      desiredSignalTerm ρ₀ ν G h x t m +
        muiSignalTerm ρ₀ ν G h x S t m +
        noiseSignalTerm h n t m := by
  rw [processedSignal_def, residualRxSignal_def, desiredSignalTerm_def, muiSignalTerm_def,
    noiseSignalTerm_def, mul_add, Finset.mul_sum, ← Finset.add_sum_erase S _ hm]
  congr 1
  congr 1
  · have hmul : star (h m) * h m = (Complex.normSq (h m) : ℂ) := by
      simpa [← Complex.sq_norm] using Complex.conj_mul' (h m)
    calc
      star (h m) * ((Real.sqrt ρ₀ : ℂ) * (activityIndicator ν h m : ℂ) * (G t m : ℂ) *
          h m * x m)
        = (Real.sqrt ρ₀ : ℂ) * (activityIndicator ν h m : ℂ) * (G t m : ℂ) *
            (star (h m) * h m) * x m := by ring
      _ = (Real.sqrt ρ₀ : ℂ) * (activityIndicator ν h m : ℂ) * (G t m : ℂ) *
            (Complex.normSq (h m) : ℂ) * x m := by rw [hmul]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring

/-- Instantaneous SINR $\rho_{tm}^k$ of user `m` in slot `t` when `S` is the set of undecoded
users:
`ρ₀ * a_m * g_{tm} * |h_m|^2 / (1 + ∑_{i ∈ S \ {m}} ρ₀ * a_i * g_{ti} * |h_i|^2)`. -/
noncomputable def userSINR {T M : ℕ} (ρ₀ ν : ℝ) (G : Matrix (Fin T) (Fin M) ℝ)
    (h : Fin M → ℂ) (S : Finset (Fin M)) (t : Fin T) (m : Fin M) : ℝ :=
  (ρ₀ * activityIndicator ν h m * G t m * Complex.normSq (h m)) /
    (1 + ∑ i ∈ S.erase m, ρ₀ * activityIndicator ν h i * G t i * Complex.normSq (h i))

/-- Definitional unfolding of `userSINR`. -/
theorem userSINR_def {T M : ℕ} (ρ₀ ν : ℝ) (G : Matrix (Fin T) (Fin M) ℝ)
    (h : Fin M → ℂ) (S : Finset (Fin M)) (t : Fin T) (m : Fin M) :
    userSINR ρ₀ ν G h S t m =
      (ρ₀ * activityIndicator ν h m * G t m * Complex.normSq (h m)) /
        (1 + ∑ i ∈ S.erase m, ρ₀ * activityIndicator ν h i * G t i * Complex.normSq (h i)) :=
  rfl

private theorem slotUserPower_nonneg {T M : ℕ} {ρ₀ : ℝ} (hρ : 0 ≤ ρ₀) (ν : ℝ)
    {G : Matrix (Fin T) (Fin M) ℝ} (hG : IsBinaryAccessMatrix G)
    (h : Fin M → ℂ) (t : Fin T) (i : Fin M) :
    0 ≤ ρ₀ * activityIndicator ν h i * G t i * Complex.normSq (h i) :=
  mul_nonneg
    (mul_nonneg (mul_nonneg hρ (activityIndicator_nonneg ν h i)) (hG.nonneg t i))
    (Complex.normSq_nonneg (h i))

private theorem one_add_mui_pos {T M : ℕ} {ρ₀ : ℝ} (hρ : 0 ≤ ρ₀) (ν : ℝ)
    {G : Matrix (Fin T) (Fin M) ℝ} (hG : IsBinaryAccessMatrix G)
    (h : Fin M → ℂ) (S : Finset (Fin M)) (t : Fin T) (m : Fin M) :
    0 < 1 + ∑ i ∈ S.erase m, ρ₀ * activityIndicator ν h i * G t i * Complex.normSq (h i) := by
  have hsum : 0 ≤ ∑ i ∈ S.erase m, ρ₀ * activityIndicator ν h i * G t i * Complex.normSq (h i) :=
    Finset.sum_nonneg fun i _ ↦ slotUserPower_nonneg hρ ν hG h t i
  linarith

/-- Whenever `0 ≤ ρ₀` and `G` is a binary access matrix, `userSINR` is nonnegative. -/
theorem userSINR_nonneg {T M : ℕ} {ρ₀ : ℝ} (hρ : 0 ≤ ρ₀) (ν : ℝ)
    {G : Matrix (Fin T) (Fin M) ℝ} (hG : IsBinaryAccessMatrix G)
    (h : Fin M → ℂ) (S : Finset (Fin M)) (t : Fin T) (m : Fin M) :
    0 ≤ userSINR ρ₀ ν G h S t m := by
  rw [userSINR_def]
  exact div_nonneg (slotUserPower_nonneg hρ ν hG h t m) (one_add_mui_pos hρ ν hG h S t m).le

/-- Any censored user `m ∉ activeUsers ν h` has zero SINR in every slot and iteration. -/
theorem userSINR_eq_zero_of_notMem_activeUsers {T M : ℕ} (ρ₀ ν : ℝ)
    (G : Matrix (Fin T) (Fin M) ℝ) (h : Fin M → ℂ) (S : Finset (Fin M)) (t : Fin T)
    {m : Fin M} (hm : m ∉ activeUsers ν h) :
    userSINR ρ₀ ν G h S t m = 0 := by
  rw [userSINR_def, (activityIndicator_eq_zero_iff ν h m).mpr hm]
  simp

/-- If user `m` does not transmit in slot `t` (`G t m = 0`), its SINR in slot `t` is `0`. -/
theorem userSINR_eq_zero_of_access_zero {T M : ℕ} (ρ₀ ν : ℝ)
    (G : Matrix (Fin T) (Fin M) ℝ) (h : Fin M → ℂ) (S : Finset (Fin M)) (t : Fin T)
    {m : Fin M} (htm : G t m = 0) :
    userSINR ρ₀ ν G h S t m = 0 := by
  rw [userSINR_def, htm]
  simp

/-- Shrinking the undecoded user set (`S₁ ⊆ S₂`) never decreases any user's SINR. -/
theorem userSINR_antitone_set {T M : ℕ} {ρ₀ : ℝ} (hρ : 0 ≤ ρ₀) (ν : ℝ)
    {G : Matrix (Fin T) (Fin M) ℝ} (hG : IsBinaryAccessMatrix G)
    (h : Fin M → ℂ) {S₁ S₂ : Finset (Fin M)} (hS : S₁ ⊆ S₂) (t : Fin T) (m : Fin M) :
    userSINR ρ₀ ν G h S₂ t m ≤ userSINR ρ₀ ν G h S₁ t m := by
  rw [userSINR_def, userSINR_def]
  refine div_le_div_of_nonneg_left (slotUserPower_nonneg hρ ν hG h t m)
    (one_add_mui_pos hρ ν hG h S₁ t m) ?_
  refine add_le_add le_rfl ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset_erase m hS)
    fun i _ _ ↦ slotUserPower_nonneg hρ ν hG h t i

/-- Single-user capture uniqueness: when `1 ≤ γ_th` and `0 < ρ₀`, at most one undecoded user in
a given slot `t` can simultaneously achieve SINR at least `γ_th`. -/
theorem unique_decodable_user_in_slot {T M : ℕ} {ρ₀ : ℝ} (hρ : 0 < ρ₀) (ν : ℝ)
    {G : Matrix (Fin T) (Fin M) ℝ} (hG : IsBinaryAccessMatrix G)
    (h : Fin M → ℂ) {γ_th : ℝ} (hγ : 1 ≤ γ_th) {S : Finset (Fin M)} {t : Fin T}
    {m₁ m₂ : Fin M} (hm₁ : m₁ ∈ S) (hm₂ : m₂ ∈ S)
    (h₁ : γ_th ≤ userSINR ρ₀ ν G h S t m₁) (h₂ : γ_th ≤ userSINR ρ₀ ν G h S t m₂) :
    m₁ = m₂ := by
  by_contra hne
  let w : Fin M → ℝ := fun i ↦ ρ₀ * activityIndicator ν h i * G t i * Complex.normSq (h i)
  have hw_nonneg : ∀ i, 0 ≤ w i := fun i ↦ slotUserPower_nonneg hρ.le ν hG h t i
  have hden₁ : 0 < 1 + ∑ i ∈ S.erase m₁, w i := one_add_mui_pos hρ.le ν hG h S t m₁
  have hden₂ : 0 < 1 + ∑ i ∈ S.erase m₂, w i := one_add_mui_pos hρ.le ν hG h S t m₂
  have hle₁ : 1 + ∑ i ∈ S.erase m₁, w i ≤ w m₁ := by
    have h1' : 1 ≤ w m₁ / (1 + ∑ i ∈ S.erase m₁, w i) := hγ.trans (by simpa [userSINR_def] using h₁)
    exact (one_le_div hden₁).mp h1'
  have hle₂ : 1 + ∑ i ∈ S.erase m₂, w i ≤ w m₂ := by
    have h2' : 1 ≤ w m₂ / (1 + ∑ i ∈ S.erase m₂, w i) := hγ.trans (by simpa [userSINR_def] using h₂)
    exact (one_le_div hden₂).mp h2'
  have hm₂_mem : m₂ ∈ S.erase m₁ := Finset.mem_erase.mpr ⟨Ne.symm hne, hm₂⟩
  have hm₁_mem : m₁ ∈ S.erase m₂ := Finset.mem_erase.mpr ⟨hne, hm₁⟩
  have hsingle₁ : w m₂ ≤ ∑ i ∈ S.erase m₁, w i :=
    Finset.single_le_sum (fun i _ ↦ hw_nonneg i) hm₂_mem
  have hsingle₂ : w m₁ ≤ ∑ i ∈ S.erase m₂, w i :=
    Finset.single_le_sum (fun i _ ↦ hw_nonneg i) hm₁_mem
  linarith

end SicSignalsAndSinr

/-! ### Iterative SIC decoding, empirical metrics, and confluence -/

section SicAlgorithmAndConfluence

/-- Single-slot SIC update: retains those users in `S` whose SINR in slot `t` is strictly below
`γ_th`, cancelling all users with `γ_th ≤ userSINR ρ₀ ν G h S t i`. -/
noncomputable def sicSlotStep {T M : ℕ} (ρ₀ γ_th ν : ℝ) (G : Matrix (Fin T) (Fin M) ℝ)
    (h : Fin M → ℂ) (t : Fin T) (S : Finset (Fin M)) : Finset (Fin M) :=
  S.filter fun i ↦ ¬ (γ_th ≤ userSINR ρ₀ ν G h S t i)

/-- Definitional unfolding of `sicSlotStep`. -/
theorem sicSlotStep_def {T M : ℕ} (ρ₀ γ_th ν : ℝ) (G : Matrix (Fin T) (Fin M) ℝ)
    (h : Fin M → ℂ) (t : Fin T) (S : Finset (Fin M)) :
    sicSlotStep ρ₀ γ_th ν G h t S = S.filter fun i ↦ ¬ (γ_th ≤ userSINR ρ₀ ν G h S t i) :=
  rfl

/-- Membership characterization of `sicSlotStep`. -/
@[simp, grind =]
theorem mem_sicSlotStep_iff {T M : ℕ} (ρ₀ γ_th ν : ℝ) (G : Matrix (Fin T) (Fin M) ℝ)
    (h : Fin M → ℂ) (t : Fin T) (S : Finset (Fin M)) (i : Fin M) :
    i ∈ sicSlotStep ρ₀ γ_th ν G h t S ↔ i ∈ S ∧ userSINR ρ₀ ν G h S t i < γ_th := by
  rw [sicSlotStep_def, Finset.mem_filter, not_le]

/-- A single slot update produces a subset of the input undecoded user set. -/
theorem sicSlotStep_subset {T M : ℕ} (ρ₀ γ_th ν : ℝ) (G : Matrix (Fin T) (Fin M) ℝ)
    (h : Fin M → ℂ) (t : Fin T) (S : Finset (Fin M)) :
    sicSlotStep ρ₀ γ_th ν G h t S ⊆ S :=
  Finset.filter_subset _ S

/-- One outer iteration of SIC decoding across all `T` slots in order `0, 1, ..., T - 1`. -/
noncomputable def sicIterStep {T M : ℕ} (ρ₀ γ_th ν : ℝ) (G : Matrix (Fin T) (Fin M) ℝ)
    (h : Fin M → ℂ) (S : Finset (Fin M)) : Finset (Fin M) :=
  Fin.foldl T (fun S' t ↦ sicSlotStep ρ₀ γ_th ν G h t S') S

/-- Definitional unfolding of `sicIterStep`. -/
theorem sicIterStep_def {T M : ℕ} (ρ₀ γ_th ν : ℝ) (G : Matrix (Fin T) (Fin M) ℝ)
    (h : Fin M → ℂ) (S : Finset (Fin M)) :
    sicIterStep ρ₀ γ_th ν G h S = Fin.foldl T (fun S' t ↦ sicSlotStep ρ₀ γ_th ν G h t S') S :=
  rfl

private theorem foldl_subset_of_step_subset {M : ℕ} :
    ∀ (n : ℕ) (f : Fin n → Finset (Fin M) → Finset (Fin M))
      (_hf : ∀ i S, f i S ⊆ S) (S : Finset (Fin M)),
      Fin.foldl n (fun S' i ↦ f i S') S ⊆ S
  | 0, _, _, S => by
    rw [Fin.foldl_zero]
  | n + 1, f, hf, S => by
    rw [Fin.foldl_succ]
    exact (foldl_subset_of_step_subset n (fun i ↦ f i.succ) (fun i ↦ hf i.succ) (f 0 S)).trans
      (hf 0 S)

private theorem foldl_eq_self_imp_step_eq_self {M : ℕ} :
    ∀ (n : ℕ) (f : Fin n → Finset (Fin M) → Finset (Fin M))
      (_hf : ∀ i S, f i S ⊆ S) (S : Finset (Fin M))
      (_hfix : Fin.foldl n (fun S' i ↦ f i S') S = S) (i : Fin n),
      f i S = S
  | 0, _, _, _, _, i => i.elim0
  | n + 1, f, hf, S, hfix, i => by
    rw [Fin.foldl_succ] at hfix
    have hsub₁ : Fin.foldl n (fun S' j ↦ f j.succ S') (f 0 S) ⊆ f 0 S :=
      foldl_subset_of_step_subset n (fun j ↦ f j.succ) (fun j ↦ hf j.succ) (f 0 S)
    have hsub₂ : f 0 S ⊆ S := hf 0 S
    have hS_sub_f0 : S ⊆ f 0 S := by
      conv_lhs => rw [← hfix]
      exact hsub₁
    have hf0 : f 0 S = S := Finset.Subset.antisymm hsub₂ hS_sub_f0
    rw [hf0] at hfix
    refine Fin.cases hf0 (fun j ↦ ?_) i
    exact foldl_eq_self_imp_step_eq_self n (fun j ↦ f j.succ) (fun j ↦ hf j.succ) S hfix j

/-- One outer SIC iteration produces a subset of the input undecoded user set. -/
theorem sicIterStep_subset {T M : ℕ} (ρ₀ γ_th ν : ℝ) (G : Matrix (Fin T) (Fin M) ℝ)
    (h : Fin M → ℂ) (S : Finset (Fin M)) :
    sicIterStep ρ₀ γ_th ν G h S ⊆ S :=
  foldl_subset_of_step_subset T (sicSlotStep ρ₀ γ_th ν G h)
    (sicSlotStep_subset ρ₀ γ_th ν G h) S

/-- Undecoded user set remaining after `kMax` outer iterations of SIC starting from
`Finset.univ`. -/
noncomputable def sicDecode {T M : ℕ} (ρ₀ γ_th ν : ℝ) (G : Matrix (Fin T) (Fin M) ℝ)
    (h : Fin M → ℂ) (kMax : ℕ) : Finset (Fin M) :=
  (sicIterStep ρ₀ γ_th ν G h)^[kMax] Finset.univ

/-- Definitional unfolding of `sicDecode`. -/
theorem sicDecode_def {T M : ℕ} (ρ₀ γ_th ν : ℝ) (G : Matrix (Fin T) (Fin M) ℝ)
    (h : Fin M → ℂ) (kMax : ℕ) :
    sicDecode ρ₀ γ_th ν G h kMax = (sicIterStep ρ₀ γ_th ν G h)^[kMax] Finset.univ :=
  rfl

/-- Every set produced by `sicDecode` is a subset of `Finset.univ`. -/
theorem sicDecode_subset_univ {T M : ℕ} (ρ₀ γ_th ν : ℝ) (G : Matrix (Fin T) (Fin M) ℝ)
    (h : Fin M → ℂ) (kMax : ℕ) :
    sicDecode ρ₀ γ_th ν G h kMax ⊆ Finset.univ :=
  Finset.subset_univ _

private theorem iterate_sicIterStep_subset {T M : ℕ} (ρ₀ γ_th ν : ℝ)
    (G : Matrix (Fin T) (Fin M) ℝ) (h : Fin M → ℂ) :
    ∀ (d : ℕ) (S : Finset (Fin M)), (sicIterStep ρ₀ γ_th ν G h)^[d] S ⊆ S
  | 0, _ => Finset.Subset.rfl
  | d + 1, S => by
    rw [Function.iterate_succ_apply']
    exact (sicIterStep_subset ρ₀ γ_th ν G h _).trans
      (iterate_sicIterStep_subset ρ₀ γ_th ν G h d S)

/-- Increasing the iteration budget `kMax` shrinks (antitone) the undecoded user set. -/
theorem sicDecode_antitone_iter {T M : ℕ} (ρ₀ γ_th ν : ℝ) (G : Matrix (Fin T) (Fin M) ℝ)
    (h : Fin M → ℂ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    sicDecode ρ₀ γ_th ν G h k₂ ⊆ sicDecode ρ₀ γ_th ν G h k₁ := by
  rw [sicDecode_def, sicDecode_def, ← Nat.add_sub_of_le hk, add_comm,
    Function.iterate_add_apply]
  exact iterate_sicIterStep_subset ρ₀ γ_th ν G h (k₂ - k₁) _

/-- Empirical system packet loss rate $\mathsf{PLR} = |\mathcal{S}_{k_{\max}}| / M$ after `kMax`
SIC iterations. -/
noncomputable def empiricalPLR {T M : ℕ} (ρ₀ γ_th ν : ℝ) (G : Matrix (Fin T) (Fin M) ℝ)
    (h : Fin M → ℂ) (kMax : ℕ) : ℝ :=
  ((sicDecode ρ₀ γ_th ν G h kMax).card : ℝ) / (M : ℝ)

/-- Definitional unfolding of `empiricalPLR`. -/
theorem empiricalPLR_def {T M : ℕ} (ρ₀ γ_th ν : ℝ) (G : Matrix (Fin T) (Fin M) ℝ)
    (h : Fin M → ℂ) (kMax : ℕ) :
    empiricalPLR ρ₀ γ_th ν G h kMax =
      ((sicDecode ρ₀ γ_th ν G h kMax).card : ℝ) / (M : ℝ) :=
  rfl

/-- Empirical system throughput $\mathcal{T} = M(1 - \mathsf{PLR}) / T$ after `kMax` SIC
iterations. -/
noncomputable def empiricalThroughput {T M : ℕ} (ρ₀ γ_th ν : ℝ) (G : Matrix (Fin T) (Fin M) ℝ)
    (h : Fin M → ℂ) (kMax : ℕ) : ℝ :=
  (M : ℝ) * (1 - empiricalPLR ρ₀ γ_th ν G h kMax) / (T : ℝ)

/-- Definitional unfolding of `empiricalThroughput`. -/
theorem empiricalThroughput_def {T M : ℕ} (ρ₀ γ_th ν : ℝ) (G : Matrix (Fin T) (Fin M) ℝ)
    (h : Fin M → ℂ) (kMax : ℕ) :
    empiricalThroughput ρ₀ γ_th ν G h kMax =
      (M : ℝ) * (1 - empiricalPLR ρ₀ γ_th ν G h kMax) / (T : ℝ) :=
  rfl

/-- Empirical active-user packet loss rate
$\mathsf{PLR}_a = |\mathcal{A} \cap \mathcal{S}_{k_{\max}}| / |\mathcal{A}|$ after `kMax`
SIC iterations. -/
noncomputable def empiricalActivePLR {T M : ℕ} (ρ₀ γ_th ν : ℝ) (G : Matrix (Fin T) (Fin M) ℝ)
    (h : Fin M → ℂ) (kMax : ℕ) : ℝ :=
  ((activeUsers ν h ∩ sicDecode ρ₀ γ_th ν G h kMax).card : ℝ) / (activeUserCount ν h : ℝ)

/-- Definitional unfolding of `empiricalActivePLR`. -/
theorem empiricalActivePLR_def {T M : ℕ} (ρ₀ γ_th ν : ℝ) (G : Matrix (Fin T) (Fin M) ℝ)
    (h : Fin M → ℂ) (kMax : ℕ) :
    empiricalActivePLR ρ₀ γ_th ν G h kMax =
      ((activeUsers ν h ∩ sicDecode ρ₀ γ_th ν G h kMax).card : ℝ) / (activeUserCount ν h : ℝ) :=
  rfl

private theorem foldl_mem_of_step_mem {M : ℕ} :
    ∀ (n : ℕ) (f : Fin n → Finset (Fin M) → Finset (Fin M)) (m : Fin M)
      (_hf : ∀ i S, m ∈ S → m ∈ f i S) (S : Finset (Fin M)) (_hm : m ∈ S),
      m ∈ Fin.foldl n (fun S' i ↦ f i S') S
  | 0, _, _, _, S, hm => by
    rw [Fin.foldl_zero]
    exact hm
  | n + 1, f, m, hf, S, hm => by
    rw [Fin.foldl_succ]
    exact foldl_mem_of_step_mem n (fun i ↦ f i.succ) m (fun i ↦ hf i.succ) (f 0 S) (hf 0 S hm)

/-- Whenever `0 < γ_th`, every censored user `m ∉ activeUsers ν h` remains undecoded in
`sicDecode ρ₀ γ_th ν G h kMax` for all iteration counts `kMax`. -/
theorem compl_activeUsers_subset_sicDecode {T M : ℕ} (ρ₀ : ℝ) {γ_th : ℝ} (hγ : 0 < γ_th)
    (ν : ℝ) (G : Matrix (Fin T) (Fin M) ℝ) (h : Fin M → ℂ) (kMax : ℕ) :
    (activeUsers ν h)ᶜ ⊆ sicDecode ρ₀ γ_th ν G h kMax := by
  intro m hm
  rw [Finset.mem_compl] at hm
  have hslot : ∀ (t : Fin T) (S : Finset (Fin M)),
      m ∈ S → m ∈ sicSlotStep ρ₀ γ_th ν G h t S := by
    intro t S hmS
    rw [mem_sicSlotStep_iff, userSINR_eq_zero_of_notMem_activeUsers ρ₀ ν G h S t hm]
    exact ⟨hmS, hγ⟩
  have hiter : ∀ (S : Finset (Fin M)), m ∈ S → m ∈ sicIterStep ρ₀ γ_th ν G h S :=
    fun S hmS ↦ foldl_mem_of_step_mem T (sicSlotStep ρ₀ γ_th ν G h) m hslot S hmS
  rw [sicDecode_def]
  induction kMax with
  | zero => exact Finset.mem_univ m
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact hiter _ ih

private theorem card_sicDecode_eq_of_pos_thresh {T M : ℕ} (ρ₀ : ℝ) {γ_th : ℝ} (hγ : 0 < γ_th)
    (ν : ℝ) (G : Matrix (Fin T) (Fin M) ℝ) (h : Fin M → ℂ) (kMax : ℕ) :
    (sicDecode ρ₀ γ_th ν G h kMax).card =
      (activeUsers ν h ∩ sicDecode ρ₀ γ_th ν G h kMax).card + (activeUsers ν h)ᶜ.card := by
  set S := sicDecode ρ₀ γ_th ν G h kMax
  set A := activeUsers ν h
  have hsub : Aᶜ ⊆ S := compl_activeUsers_subset_sicDecode ρ₀ hγ ν G h kMax
  have hdecomp : S = (A ∩ S) ∪ Aᶜ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]
    by_cases hx : x ∈ A
    · simp [hx]
    · simp [hx, hsub (Finset.mem_compl.mpr hx)]
  have hdisj : Disjoint (A ∩ S) Aᶜ :=
    Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
      (Finset.mem_compl.mp hx₂) (Finset.mem_inter.mp hx₁).1
  conv_lhs => rw [hdecomp, Finset.card_union_of_disjoint hdisj]

/-- When `0 < T`, `0 < M`, `0 < γ_th`, and `0 < activeUserCount ν h`, empirical system throughput
equals `activeLoad ν h T * (1 - empiricalActivePLR ρ₀ γ_th ν G h kMax)`. -/
theorem empiricalThroughput_eq_activeLoad_mul_one_sub_activePLR {T M : ℕ}
    (hT : 0 < T) (hM : 0 < M) (ρ₀ : ℝ) {γ_th : ℝ} (hγ : 0 < γ_th)
    (ν : ℝ) (G : Matrix (Fin T) (Fin M) ℝ) (h : Fin M → ℂ)
    (hA : 0 < activeUserCount ν h) (kMax : ℕ) :
    empiricalThroughput ρ₀ γ_th ν G h kMax =
      activeLoad ν h T * (1 - empiricalActivePLR ρ₀ γ_th ν G h kMax) := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hA_ne : (activeUserCount ν h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA.ne'
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  have hS_card := card_sicDecode_eq_of_pos_thresh ρ₀ hγ ν G h kMax
  have hM_card : M = activeUserCount ν h + (activeUsers ν h)ᶜ.card := by
    rw [activeUserCount_def, Finset.card_add_card_compl, Fintype.card_fin]
  have hinter_le : (activeUsers ν h ∩ sicDecode ρ₀ γ_th ν G h kMax).card ≤ activeUserCount ν h :=
    Finset.card_le_card Finset.inter_subset_left
  have hS_le : (sicDecode ρ₀ γ_th ν G h kMax).card ≤ M := by
    simpa using Finset.card_le_univ (sicDecode ρ₀ γ_th ν G h kMax)
  have hdiff_nat :
      M - (sicDecode ρ₀ γ_th ν G h kMax).card =
        activeUserCount ν h - (activeUsers ν h ∩ sicDecode ρ₀ γ_th ν G h kMax).card := by
    omega
  have hdiff_real :
      (M : ℝ) - ((sicDecode ρ₀ γ_th ν G h kMax).card : ℝ) =
        (activeUserCount ν h : ℝ) -
          ((activeUsers ν h ∩ sicDecode ρ₀ γ_th ν G h kMax).card : ℝ) := by
    have h1 := congrArg (Nat.cast : ℕ → ℝ) hdiff_nat
    rwa [Nat.cast_sub hS_le, Nat.cast_sub hinter_le] at h1
  rw [empiricalThroughput_def, empiricalPLR_def, activeLoad_def, empiricalActivePLR_def]
  field_simp [hM_ne, hA_ne, hT_ne]
  exact hdiff_real

/-- The empirical active-user packet loss rate is nonnegative. -/
theorem empiricalActivePLR_nonneg {T M : ℕ} (ρ₀ γ_th ν : ℝ) (G : Matrix (Fin T) (Fin M) ℝ)
    (h : Fin M → ℂ) (kMax : ℕ) :
    0 ≤ empiricalActivePLR ρ₀ γ_th ν G h kMax := by
  rw [empiricalActivePLR_def]
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- The empirical active-user packet loss rate is at most `1`. -/
theorem empiricalActivePLR_le_one {T M : ℕ} (ρ₀ γ_th ν : ℝ) (G : Matrix (Fin T) (Fin M) ℝ)
    (h : Fin M → ℂ) (kMax : ℕ) :
    empiricalActivePLR ρ₀ γ_th ν G h kMax ≤ 1 := by
  rw [empiricalActivePLR_def, activeUserCount_def]
  rcases Nat.eq_zero_or_pos (activeUsers ν h).card with h0 | hpos
  · simp [h0]
  · exact (div_le_one (Nat.cast_pos.mpr hpos)).mpr
      (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left))

/-- The empirical system throughput is nonnegative. -/
theorem empiricalThroughput_nonneg {T M : ℕ} (ρ₀ γ_th ν : ℝ) (G : Matrix (Fin T) (Fin M) ℝ)
    (h : Fin M → ℂ) (kMax : ℕ) :
    0 ≤ empiricalThroughput ρ₀ γ_th ν G h kMax := by
  rw [empiricalThroughput_def, empiricalPLR_def]
  refine div_nonneg (mul_nonneg (Nat.cast_nonneg M) (sub_nonneg.mpr ?_)) (Nat.cast_nonneg T)
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  · exact (div_le_one (Nat.cast_pos.mpr hM)).mpr
      (Nat.cast_le.mpr (by simpa using Finset.card_le_univ (sicDecode ρ₀ γ_th ν G h kMax)))

/-- Whenever `0 < γ_th`, the empirical system throughput never exceeds the active load
`activeLoad ν h T`. -/
theorem empiricalThroughput_le_activeLoad {T M : ℕ} (ρ₀ : ℝ) {γ_th : ℝ} (hγ : 0 < γ_th)
    (ν : ℝ) (G : Matrix (Fin T) (Fin M) ℝ) (h : Fin M → ℂ) (kMax : ℕ) :
    empiricalThroughput ρ₀ γ_th ν G h kMax ≤ activeLoad ν h T := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp [empiricalThroughput_def, activeLoad_def]
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · have hA_empty : activeUsers ν h = ∅ :=
      Finset.eq_empty_of_forall_notMem fun m ↦ m.elim0
    simp [empiricalThroughput_def, activeLoad_def, activeUserCount_def, hA_empty]
  rcases Nat.eq_zero_or_pos (activeUserCount ν h) with hA0 | hApos
  · have hA_empty : activeUsers ν h = ∅ :=
      Finset.card_eq_zero.mp (by simpa [activeUserCount_def] using hA0)
    have huniv : Finset.univ ⊆ sicDecode ρ₀ γ_th ν G h kMax := by
      have hsub := compl_activeUsers_subset_sicDecode ρ₀ hγ ν G h kMax
      simpa [hA_empty] using hsub
    have hS_univ : sicDecode ρ₀ γ_th ν G h kMax = Finset.univ :=
      Finset.Subset.antisymm (Finset.subset_univ _) huniv
    have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    rw [empiricalThroughput_def, empiricalPLR_def, hS_univ, activeLoad_def, hA0]
    simp [hM_ne]
  · rw [empiricalThroughput_eq_activeLoad_mul_one_sub_activePLR hT hM ρ₀ hγ ν G h hApos kMax]
    exact mul_le_of_le_one_right (activeLoad_nonneg ν h T)
      (sub_le_self 1 (empiricalActivePLR_nonneg ρ₀ γ_th ν G h kMax))

private theorem iterate_fix_of_fix {α : Type*} (f : α → α) {x : α} (hx : f x = x) :
    ∀ d : ℕ, f^[d] x = x
  | 0 => rfl
  | d + 1 => by
    rw [Function.iterate_succ_apply, hx, iterate_fix_of_fix f hx d]

private theorem exists_fix_le_of_card_antitone {M : ℕ} (f : Finset (Fin M) → Finset (Fin M))
    (hf : ∀ S, f S ⊆ S) :
    ∃ k ≤ M, f (f^[k] Finset.univ) = f^[k] Finset.univ := by
  by_contra hno
  push Not at hno
  have hcard : ∀ k ≤ M + 1, (f^[k] Finset.univ).card + k ≤ M := by
    intro k
    induction k with
    | zero =>
      intro _
      simp
    | succ k ih =>
      intro hk
      have hk_le : k ≤ M := Nat.le_of_succ_le_succ hk
      have hne : f (f^[k] Finset.univ) ≠ f^[k] Finset.univ := hno k hk_le
      have hssub : f (f^[k] Finset.univ) ⊂ f^[k] Finset.univ :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hf _, hne⟩
      have hlt : (f (f^[k] Finset.univ)).card < (f^[k] Finset.univ).card :=
        Finset.card_lt_card hssub
      rw [Function.iterate_succ_apply']
      have ihk := ih (Nat.le_trans (Nat.le_succ k) hk)
      omega
  have hM1 := hcard (M + 1) le_rfl
  omega

/-- Because there are only `M` users and each non-trivial outer iteration strictly reduces the
undecoded user set, `sicDecode` reaches a fixed point within at most `M` iterations. -/
theorem sicDecode_stabilizes {T M : ℕ} (ρ₀ γ_th ν : ℝ) (G : Matrix (Fin T) (Fin M) ℝ)
    (h : Fin M → ℂ) {kMax : ℕ} (hk : M ≤ kMax) :
    sicIterStep ρ₀ γ_th ν G h (sicDecode ρ₀ γ_th ν G h kMax) = sicDecode ρ₀ γ_th ν G h kMax := by
  let f := sicIterStep ρ₀ γ_th ν G h
  obtain ⟨k, hkM, hfix⟩ := exists_fix_le_of_card_antitone f (sicIterStep_subset ρ₀ γ_th ν G h)
  have hk_le : k ≤ kMax := hkM.trans hk
  have hseq : sicDecode ρ₀ γ_th ν G h kMax = f^[k] Finset.univ := by
    rw [sicDecode_def, ← Nat.add_sub_of_le hk_le, add_comm, Function.iterate_add_apply,
      iterate_fix_of_fix f hfix]
  change f (sicDecode ρ₀ γ_th ν G h kMax) = sicDecode ρ₀ γ_th ν G h kMax
  rw [hseq, hfix]

/-- Single-user SIC transition relation: from undecoded set `S`, if user `m ∈ S` has SINR at
least `γ_th` in some slot `t`, then `S` can transition to `S.erase m`. -/
def IsValidSicStep {T M : ℕ} (ρ₀ γ_th ν : ℝ) (G : Matrix (Fin T) (Fin M) ℝ)
    (h : Fin M → ℂ) (S S' : Finset (Fin M)) : Prop :=
  ∃ t m, m ∈ S ∧ γ_th ≤ userSINR ρ₀ ν G h S t m ∧ S' = S.erase m

/-- Definitional unfolding of `IsValidSicStep`. -/
theorem isValidSicStep_def {T M : ℕ} (ρ₀ γ_th ν : ℝ) (G : Matrix (Fin T) (Fin M) ℝ)
    (h : Fin M → ℂ) (S S' : Finset (Fin M)) :
    IsValidSicStep ρ₀ γ_th ν G h S S' =
      (∃ t m, m ∈ S ∧ γ_th ≤ userSINR ρ₀ ν G h S t m ∧ S' = S.erase m) :=
  rfl

/-- Characterization of `IsValidSicStep`. -/
@[simp, grind =]
theorem isValidSicStep_iff {T M : ℕ} (ρ₀ γ_th ν : ℝ) (G : Matrix (Fin T) (Fin M) ℝ)
    (h : Fin M → ℂ) (S S' : Finset (Fin M)) :
    IsValidSicStep ρ₀ γ_th ν G h S S' ↔
      ∃ t m, m ∈ S ∧ γ_th ≤ userSINR ρ₀ ν G h S t m ∧ S' = S.erase m :=
  Iff.rfl

/-- An undecoded user set `S` is terminal for SIC decoding if no remaining user `m ∈ S` reaches
SINR `γ_th` in any slot `t`. -/
def IsSicTerminal {T M : ℕ} (ρ₀ γ_th ν : ℝ) (G : Matrix (Fin T) (Fin M) ℝ)
    (h : Fin M → ℂ) (S : Finset (Fin M)) : Prop :=
  ∀ t m, m ∈ S → userSINR ρ₀ ν G h S t m < γ_th

/-- Definitional unfolding of `IsSicTerminal`. -/
theorem isSicTerminal_def {T M : ℕ} (ρ₀ γ_th ν : ℝ) (G : Matrix (Fin T) (Fin M) ℝ)
    (h : Fin M → ℂ) (S : Finset (Fin M)) :
    IsSicTerminal ρ₀ γ_th ν G h S = ∀ t m, m ∈ S → userSINR ρ₀ ν G h S t m < γ_th :=
  rfl

/-- Characterization of `IsSicTerminal`. -/
@[simp, grind =]
theorem isSicTerminal_iff {T M : ℕ} (ρ₀ γ_th ν : ℝ) (G : Matrix (Fin T) (Fin M) ℝ)
    (h : Fin M → ℂ) (S : Finset (Fin M)) :
    IsSicTerminal ρ₀ γ_th ν G h S ↔ ∀ t m, m ∈ S → userSINR ρ₀ ν G h S t m < γ_th :=
  Iff.rfl

private theorem isValidSicStep_diamond {T M : ℕ} {ρ₀ : ℝ} (hρ : 0 ≤ ρ₀) (γ_th ν : ℝ)
    {G : Matrix (Fin T) (Fin M) ℝ} (hG : IsBinaryAccessMatrix G) (h : Fin M → ℂ)
    {S S₁ S₂ : Finset (Fin M)}
    (h₁ : IsValidSicStep ρ₀ γ_th ν G h S S₁)
    (h₂ : IsValidSicStep ρ₀ γ_th ν G h S S₂) :
    ∃ S₃, Relation.ReflTransGen (IsValidSicStep ρ₀ γ_th ν G h) S₁ S₃ ∧
      Relation.ReflTransGen (IsValidSicStep ρ₀ γ_th ν G h) S₂ S₃ := by
  obtain ⟨t₁, m₁, hm₁, hsinr₁, rfl⟩ := h₁
  obtain ⟨t₂, m₂, hm₂, hsinr₂, rfl⟩ := h₂
  by_cases hm : m₁ = m₂
  · subst hm
    exact ⟨S.erase m₁, Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
  · refine ⟨(S.erase m₁).erase m₂, ?_, ?_⟩
    · refine Relation.ReflTransGen.single ⟨t₂, m₂, Finset.mem_erase.mpr ⟨Ne.symm hm, hm₂⟩, ?_, rfl⟩
      exact hsinr₂.trans (userSINR_antitone_set hρ ν hG h (Finset.erase_subset m₁ S) t₂ m₂)
    · have herase : (S.erase m₁).erase m₂ = (S.erase m₂).erase m₁ := by
        ext x
        simp only [Finset.mem_erase]
        tauto
      rw [herase]
      refine Relation.ReflTransGen.single ⟨t₁, m₁, Finset.mem_erase.mpr ⟨hm, hm₁⟩, ?_, rfl⟩
      exact hsinr₁.trans (userSINR_antitone_set hρ ν hG h (Finset.erase_subset m₂ S) t₁ m₁)

private theorem exists_terminal_reachable {T M : ℕ} (ρ₀ γ_th ν : ℝ)
    (G : Matrix (Fin T) (Fin M) ℝ) (h : Fin M → ℂ) :
    ∀ (n : ℕ) (S : Finset (Fin M)), S.card = n →
      ∃ T_S, Relation.ReflTransGen (IsValidSicStep ρ₀ γ_th ν G h) S T_S ∧
        IsSicTerminal ρ₀ γ_th ν G h T_S := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hcard
    by_cases ht : IsSicTerminal ρ₀ γ_th ν G h S
    · exact ⟨S, Relation.ReflTransGen.refl, ht⟩
    · rw [isSicTerminal_iff] at ht
      push Not at ht
      obtain ⟨t, m, hm, hsinr⟩ := ht
      have hcard_lt : (S.erase m).card < n := hcard ▸ Finset.card_erase_lt_of_mem hm
      obtain ⟨T_S, hreach, htT⟩ := ih (S.erase m).card hcard_lt (S.erase m) rfl
      exact ⟨T_S, Relation.ReflTransGen.head ⟨t, m, hm, hsinr, rfl⟩ hreach, htT⟩

private theorem sic_unique_aux {T M : ℕ} {ρ₀ : ℝ} (hρ : 0 ≤ ρ₀) (γ_th ν : ℝ)
    {G : Matrix (Fin T) (Fin M) ℝ} (hG : IsBinaryAccessMatrix G) (h : Fin M → ℂ) :
    ∀ (n : ℕ) (S S₁ S₂ : Finset (Fin M)), S.card = n →
      Relation.ReflTransGen (IsValidSicStep ρ₀ γ_th ν G h) S S₁ →
      Relation.ReflTransGen (IsValidSicStep ρ₀ γ_th ν G h) S S₂ →
      IsSicTerminal ρ₀ γ_th ν G h S₁ →
      IsSicTerminal ρ₀ γ_th ν G h S₂ →
      S₁ = S₂ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S S₁ S₂ hcard h₁ h₂ ht₁ ht₂
    rcases h₁.cases_head with rfl | ⟨S₁', hstep₁, hrest₁⟩
    · rcases h₂.cases_head with rfl | ⟨S₂', hstep₂, _⟩
      · rfl
      · obtain ⟨t, m, hm, hsinr, _⟩ := hstep₂
        exact False.elim ((ht₁ t m hm).not_ge hsinr)
    · rcases h₂.cases_head with rfl | ⟨S₂', hstep₂, hrest₂⟩
      · obtain ⟨t, m, hm, hsinr, _⟩ := hstep₁
        exact False.elim ((ht₂ t m hm).not_ge hsinr)
      · obtain ⟨S₃, h₁₃, h₂₃⟩ := isValidSicStep_diamond hρ γ_th ν hG h hstep₁ hstep₂
        obtain ⟨T₃, h₃T, ht₃⟩ := exists_terminal_reachable ρ₀ γ_th ν G h S₃.card S₃ rfl
        have hlt₁ : S₁'.card < n := by
          obtain ⟨_, m, hm, _, rfl⟩ := hstep₁
          exact hcard ▸ Finset.card_erase_lt_of_mem hm
        have hlt₂ : S₂'.card < n := by
          obtain ⟨_, m, hm, _, rfl⟩ := hstep₂
          exact hcard ▸ Finset.card_erase_lt_of_mem hm
        have eq₁ : S₁ = T₃ :=
          ih S₁'.card hlt₁ S₁' S₁ T₃ rfl hrest₁ (h₁₃.trans h₃T) ht₁ ht₃
        have eq₂ : S₂ = T₃ :=
          ih S₂'.card hlt₂ S₂' S₂ T₃ rfl hrest₂ (h₂₃.trans h₃T) ht₂ ht₃
        exact eq₁.trans eq₂.symm

/-- Confluence (Newman's lemma) for single-user SIC decoding: when `0 ≤ ρ₀` and `G` is a binary
access matrix, any two terminal sets reachable from `S` via valid single-user SIC steps are
identical. -/
theorem sic_maximal_sequence_unique {T M : ℕ} {ρ₀ : ℝ} (hρ : 0 ≤ ρ₀) (γ_th ν : ℝ)
    {G : Matrix (Fin T) (Fin M) ℝ} (hG : IsBinaryAccessMatrix G) (h : Fin M → ℂ)
    {S S₁ S₂ : Finset (Fin M)}
    (h₁ : Relation.ReflTransGen (IsValidSicStep ρ₀ γ_th ν G h) S S₁)
    (h₂ : Relation.ReflTransGen (IsValidSicStep ρ₀ γ_th ν G h) S S₂)
    (ht₁ : IsSicTerminal ρ₀ γ_th ν G h S₁)
    (ht₂ : IsSicTerminal ρ₀ γ_th ν G h S₂) :
    S₁ = S₂ :=
  sic_unique_aux hρ γ_th ν hG h S.card S S₁ S₂ rfl h₁ h₂ ht₁ ht₂

private theorem validSicStep_sdiff_of_subset {T M : ℕ} {ρ₀ : ℝ} (hρ : 0 ≤ ρ₀) (γ_th ν : ℝ)
    {G : Matrix (Fin T) (Fin M) ℝ} (hG : IsBinaryAccessMatrix G) (h : Fin M → ℂ)
    (S : Finset (Fin M)) (t : Fin T) (R : Finset (Fin M)) :
    (∀ m ∈ R, m ∈ S ∧ γ_th ≤ userSINR ρ₀ ν G h S t m) →
      Relation.ReflTransGen (IsValidSicStep ρ₀ γ_th ν G h) S (S \ R) := by
  induction R using Finset.induction_on with
  | empty =>
    intro _
    rw [Finset.sdiff_empty]
  | @insert a R' ha ih =>
    intro hR
    have hR' : ∀ m ∈ R', m ∈ S ∧ γ_th ≤ userSINR ρ₀ ν G h S t m :=
      fun m hm ↦ hR m (Finset.mem_insert_of_mem hm)
    obtain ⟨haS, hasinr⟩ := hR a (Finset.mem_insert_self a R')
    have ha_sdiff : a ∈ S \ R' := Finset.mem_sdiff.mpr ⟨haS, ha⟩
    have hasinr' : γ_th ≤ userSINR ρ₀ ν G h (S \ R') t a :=
      hasinr.trans (userSINR_antitone_set hρ ν hG h Finset.sdiff_subset t a)
    have hsdiff_eq : S \ insert a R' = (S \ R').erase a := Finset.sdiff_insert S R' a
    rw [hsdiff_eq]
    exact Relation.ReflTransGen.tail (ih hR') ⟨t, a, ha_sdiff, hasinr', rfl⟩

private theorem sicSlotStep_reachable {T M : ℕ} {ρ₀ : ℝ} (hρ : 0 ≤ ρ₀) (γ_th ν : ℝ)
    {G : Matrix (Fin T) (Fin M) ℝ} (hG : IsBinaryAccessMatrix G) (h : Fin M → ℂ)
    (t : Fin T) (S : Finset (Fin M)) :
    Relation.ReflTransGen (IsValidSicStep ρ₀ γ_th ν G h) S (sicSlotStep ρ₀ γ_th ν G h t S) := by
  let R := S.filter fun i ↦ γ_th ≤ userSINR ρ₀ ν G h S t i
  have hseq : sicSlotStep ρ₀ γ_th ν G h t S = S \ R := by
    ext x
    simp only [sicSlotStep_def, Finset.mem_sdiff, Finset.mem_filter, R]
    tauto
  rw [hseq]
  exact validSicStep_sdiff_of_subset hρ γ_th ν hG h S t R
    fun m hm ↦ (Finset.mem_filter.mp hm)

private theorem foldl_reachable {M : ℕ} (rel : Finset (Fin M) → Finset (Fin M) → Prop) :
    ∀ (n : ℕ) (f : Fin n → Finset (Fin M) → Finset (Fin M))
      (_hf : ∀ i S, Relation.ReflTransGen rel S (f i S)) (S : Finset (Fin M)),
      Relation.ReflTransGen rel S (Fin.foldl n (fun S' i ↦ f i S') S)
  | 0, _, _, S => by
    rw [Fin.foldl_zero]
  | n + 1, f, hf, S => by
    rw [Fin.foldl_succ]
    exact (hf 0 S).trans
      (foldl_reachable rel n (fun i ↦ f i.succ) (fun i ↦ hf i.succ) (f 0 S))

/-- Every set `sicDecode ρ₀ γ_th ν G h kMax` produced by the iterative SIC decoder is
reachable from `Finset.univ` by a sequence of valid single-user SIC steps. -/
theorem sicDecode_reachable {T M : ℕ} {ρ₀ : ℝ} (hρ : 0 ≤ ρ₀) (γ_th ν : ℝ)
    {G : Matrix (Fin T) (Fin M) ℝ} (hG : IsBinaryAccessMatrix G) (h : Fin M → ℂ)
    (kMax : ℕ) :
    Relation.ReflTransGen (IsValidSicStep ρ₀ γ_th ν G h) Finset.univ
      (sicDecode ρ₀ γ_th ν G h kMax) := by
  rw [sicDecode_def]
  induction kMax with
  | zero => exact Relation.ReflTransGen.refl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (foldl_reachable (IsValidSicStep ρ₀ γ_th ν G h) T
      (sicSlotStep ρ₀ γ_th ν G h) (fun t S ↦ sicSlotStep_reachable hρ γ_th ν hG h t S) _)

/-- Once `M ≤ kMax`, `sicDecode ρ₀ γ_th ν G h kMax` is a terminal undecoded set
(`IsSicTerminal`). -/
theorem isSicTerminal_sicDecode {T M : ℕ} (ρ₀ γ_th ν : ℝ) (G : Matrix (Fin T) (Fin M) ℝ)
    (h : Fin M → ℂ) {kMax : ℕ} (hk : M ≤ kMax) :
    IsSicTerminal ρ₀ γ_th ν G h (sicDecode ρ₀ γ_th ν G h kMax) := by
  intro t m hm
  have hfix : sicIterStep ρ₀ γ_th ν G h (sicDecode ρ₀ γ_th ν G h kMax) =
      sicDecode ρ₀ γ_th ν G h kMax :=
    sicDecode_stabilizes ρ₀ γ_th ν G h hk
  have hslot : sicSlotStep ρ₀ γ_th ν G h t (sicDecode ρ₀ γ_th ν G h kMax) =
      sicDecode ρ₀ γ_th ν G h kMax :=
    foldl_eq_self_imp_step_eq_self T (sicSlotStep ρ₀ γ_th ν G h)
      (sicSlotStep_subset ρ₀ γ_th ν G h) (sicDecode ρ₀ γ_th ν G h kMax) hfix t
  have hm_slot : m ∈ sicSlotStep ρ₀ γ_th ν G h t (sicDecode ρ₀ γ_th ν G h kMax) := by
    rwa [hslot]
  exact (mem_sicSlotStep_iff ρ₀ γ_th ν G h t (sicDecode ρ₀ γ_th ν G h kMax) m).mp hm_slot |>.2

/-- The output `sicDecode ρ₀ γ_th ν G h M` of the iterative SIC decoder after `M` iterations
equals the unique terminal undecoded set reachable from `Finset.univ` by single-user SIC steps. -/
theorem sicDecode_eq_of_isSicTerminal {T M : ℕ} {ρ₀ : ℝ} (hρ : 0 ≤ ρ₀) (γ_th ν : ℝ)
    {G : Matrix (Fin T) (Fin M) ℝ} (hG : IsBinaryAccessMatrix G) (h : Fin M → ℂ)
    {S₁ : Finset (Fin M)}
    (h₁ : Relation.ReflTransGen (IsValidSicStep ρ₀ γ_th ν G h) Finset.univ S₁)
    (ht₁ : IsSicTerminal ρ₀ γ_th ν G h S₁) :
    sicDecode ρ₀ γ_th ν G h M = S₁ :=
  sic_maximal_sequence_unique hρ γ_th ν hG h
    (sicDecode_reachable hρ γ_th ν hG h M) h₁
    (isSicTerminal_sicDecode ρ₀ γ_th ν G h le_rfl) ht₁

end SicAlgorithmAndConfluence

/-! ### Concrete 2-slot, 3-user witness -/

section Witness

/-- Concrete $2 \times 3$ binary access pattern matrix: slot `0` carries users `1` and `2`, and
slot `1` carries users `0` and `2`. -/
def sampleAccessMatrix : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of fun t m ↦ if (t.val = 0 ∧ m.val ≥ 1) ∨ (t.val = 1 ∧ m.val ≠ 1) then 1 else 0

/-- Definitional unfolding of `sampleAccessMatrix`. -/
theorem sampleAccessMatrix_def :
    sampleAccessMatrix =
      Matrix.of fun (t : Fin 2) (m : Fin 3) ↦
        if (t.val = 0 ∧ m.val ≥ 1) ∨ (t.val = 1 ∧ m.val ≠ 1) then (1 : ℝ) else 0 :=
  rfl

/-- `sampleAccessMatrix` is a valid binary access pattern matrix. -/
theorem isBinaryAccessMatrix_sampleAccessMatrix :
    IsBinaryAccessMatrix sampleAccessMatrix := by
  intro t m
  rw [sampleAccessMatrix_def, Matrix.of_apply]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- Concrete 3-user channel vector: user `0` has norm-squared `1 / 4 < 1` (censored), user `1`
has norm-squared `100 ≥ 1` (strongly active), and user `2` has norm-squared `4 ≥ 1` (active). -/
noncomputable def sampleChannels : Fin 3 → ℂ :=
  fun m ↦ if m.val = 0 then (1 / 2 : ℂ) else if m.val = 1 then 10 else 2

/-- Definitional unfolding of `sampleChannels`. -/
theorem sampleChannels_def :
    sampleChannels =
      fun m : Fin 3 ↦ if m.val = 0 then (1 / 2 : ℂ) else if m.val = 1 then 10 else 2 :=
  rfl

private theorem normSq_sampleChannels_zero :
    Complex.normSq (sampleChannels 0) = 1 / 4 := by
  rw [sampleChannels_def]
  norm_num [Complex.normSq_ofReal]

private theorem normSq_sampleChannels_one :
    Complex.normSq (sampleChannels 1) = 100 := by
  rw [sampleChannels_def]
  norm_num [Complex.normSq_ofReal]

private theorem normSq_sampleChannels_two :
    Complex.normSq (sampleChannels 2) = 4 := by
  rw [sampleChannels_def]
  norm_num [Complex.normSq_ofReal]

private theorem activeUsers_sampleChannels :
    activeUsers 1 sampleChannels = {1, 2} := by
  ext m
  fin_cases m
  · simp [mem_activeUsers_iff, normSq_sampleChannels_zero]; norm_num
  · simp [mem_activeUsers_iff, normSq_sampleChannels_one]
  · simp [mem_activeUsers_iff, normSq_sampleChannels_two]

/-- Under censor threshold `ν = 1`, `sampleChannels` has exactly `2` active users (`1` and `2`). -/
theorem activeUserCount_sampleChannels :
    activeUserCount 1 sampleChannels = 2 := by
  rw [activeUserCount_def, activeUsers_sampleChannels]
  decide

private theorem activityIndicator_sample_zero :
    activityIndicator 1 sampleChannels 0 = 0 :=
  activityIndicator_eq_zero (by rw [normSq_sampleChannels_zero]; norm_num)

private theorem activityIndicator_sample_one :
    activityIndicator 1 sampleChannels 1 = 1 :=
  activityIndicator_eq_one (by rw [normSq_sampleChannels_one]; norm_num)

private theorem activityIndicator_sample_two :
    activityIndicator 1 sampleChannels 2 = 1 :=
  activityIndicator_eq_one (by rw [normSq_sampleChannels_two]; norm_num)

private theorem sampleAccessMatrix_eval (t : Fin 2) (m : Fin 3) :
    sampleAccessMatrix t m =
      if (t.val = 0 ∧ m.val ≥ 1) ∨ (t.val = 1 ∧ m.val ≠ 1) then 1 else 0 :=
  rfl

private theorem sicSlotStep_sample_slot0_univ :
    sicSlotStep 10 10 1 sampleAccessMatrix sampleChannels 0 Finset.univ = {0, 2} := by
  ext m
  rw [mem_sicSlotStep_iff]
  fin_cases m
  · have hsinr : userSINR 10 1 sampleAccessMatrix sampleChannels Finset.univ 0 0 < 10 := by
      rw [userSINR_eq_zero_of_notMem_activeUsers 10 1 sampleAccessMatrix sampleChannels
        Finset.univ 0 (by rw [activeUsers_sampleChannels]; decide)]
      norm_num
    simp [hsinr]
  · have hsinr : 10 ≤ userSINR 10 1 sampleAccessMatrix sampleChannels Finset.univ 0 1 := by
      rw [userSINR_def]
      have herase : (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide
      rw [herase, Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [sampleAccessMatrix_eval, activityIndicator_sample_zero,
        activityIndicator_sample_one, activityIndicator_sample_two, normSq_sampleChannels_zero,
        normSq_sampleChannels_one, normSq_sampleChannels_two]
      norm_num
    simp [hsinr.not_gt]
  · have hsinr : userSINR 10 1 sampleAccessMatrix sampleChannels Finset.univ 0 2 < 10 := by
      rw [userSINR_def]
      have herase : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
      rw [herase, Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [sampleAccessMatrix_eval, activityIndicator_sample_zero,
        activityIndicator_sample_one, activityIndicator_sample_two, normSq_sampleChannels_zero,
        normSq_sampleChannels_one, normSq_sampleChannels_two]
      norm_num
    simp [hsinr]

private theorem sicSlotStep_sample_slot1_pair :
    sicSlotStep 10 10 1 sampleAccessMatrix sampleChannels 1 {0, 2} = {0} := by
  ext m
  rw [mem_sicSlotStep_iff]
  fin_cases m
  · have hsinr : userSINR 10 1 sampleAccessMatrix sampleChannels {0, 2} 1 0 < 10 := by
      rw [userSINR_eq_zero_of_notMem_activeUsers 10 1 sampleAccessMatrix sampleChannels
        {0, 2} 1 (by rw [activeUsers_sampleChannels]; decide)]
      norm_num
    simp [hsinr]
  · simp
  · have hsinr : 10 ≤ userSINR 10 1 sampleAccessMatrix sampleChannels {0, 2} 1 2 := by
      rw [userSINR_def]
      have herase : ({0, 2} : Finset (Fin 3)).erase 2 = {0} := by decide
      rw [herase, Finset.sum_singleton]
      simp only [sampleAccessMatrix_eval, activityIndicator_sample_zero,
        activityIndicator_sample_two, normSq_sampleChannels_zero, normSq_sampleChannels_two]
      norm_num
    simp [hsinr.not_gt]

private theorem sicIterStep_sample_univ :
    sicIterStep 10 10 1 sampleAccessMatrix sampleChannels Finset.univ = {0} := by
  rw [sicIterStep_def, Fin.foldl_succ, Fin.foldl_succ, Fin.foldl_zero]
  simp only [Fin.succ_zero_eq_one]
  rw [sicSlotStep_sample_slot0_univ, sicSlotStep_sample_slot1_pair]

private theorem sicIterStep_sample_singleton :
    sicIterStep 10 10 1 sampleAccessMatrix sampleChannels {0} = {0} := by
  refine Finset.Subset.antisymm
    (sicIterStep_subset 10 10 1 sampleAccessMatrix sampleChannels {0}) ?_
  intro m hm
  have hm0 : m = 0 := Finset.mem_singleton.mp hm
  subst hm0
  have h0_not_mem : (0 : Fin 3) ∉ activeUsers 1 sampleChannels := by
    rw [activeUsers_sampleChannels]
    decide
  have hslot : ∀ (t : Fin 2) (S : Finset (Fin 3)),
      (0 : Fin 3) ∈ S →
        (0 : Fin 3) ∈ sicSlotStep 10 10 1 sampleAccessMatrix sampleChannels t S := by
    intro t S h0S
    rw [mem_sicSlotStep_iff, userSINR_eq_zero_of_notMem_activeUsers 10 1 sampleAccessMatrix
      sampleChannels S t h0_not_mem]
    exact ⟨h0S, by norm_num⟩
  rw [sicIterStep_def]
  exact foldl_mem_of_step_mem 2 (sicSlotStep 10 10 1 sampleAccessMatrix sampleChannels)
    0 hslot {0} hm

/-- At SNR `ρ₀ = 10`, SINR threshold `γ_th = 10`, and censor threshold `ν = 1`, user `1` captures
slot `0` and cancels its interference from slot `1`, allowing user `2` to be decoded in slot `1`
and achieving `empiricalActivePLR = 0` within `3` iterations. -/
theorem empiricalActivePLR_sample :
    empiricalActivePLR 10 10 1 sampleAccessMatrix sampleChannels 3 = 0 := by
  have hdec : sicDecode 10 10 1 sampleAccessMatrix sampleChannels 3 = {0} := by
    rw [sicDecode_def, Function.iterate_succ_apply, Function.iterate_succ_apply,
      Function.iterate_one, sicIterStep_sample_univ, sicIterStep_sample_singleton,
      sicIterStep_sample_singleton]
  rw [empiricalActivePLR_def, hdec, activeUsers_sampleChannels]
  have hinter : ({1, 2} : Finset (Fin 3)) ∩ {0} = ∅ := by decide
  rw [hinter, Finset.card_empty]
  simp

end Witness

end Papers.arxiv_2302_12489

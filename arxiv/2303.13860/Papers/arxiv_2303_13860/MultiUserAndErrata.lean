module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Madhusudan Kumar Sinha, Arun Pachai Kannu,
   "Generalized Sparse Regression Codes for Short Block Lengths", arXiv:2303.13860 (v1),
   https://arxiv.org/abs/2303.13860v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Probability.Independence.Integration
public import Papers.arxiv_2303_13860.CombinadicIndexing
public import Papers.arxiv_2303_13860.Dictionaries
public import Papers.arxiv_2303_13860.PmadDecoder

import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-User Channels, Section VI Energy & Parameters, and Verified Errata

Formalization of Section V, Section VI codeword energy and short-code
parameters, the Section IV-B `N = 9, K = 2` MUB threshold counterexample,
and the consolidated suite of verified source discrepancies from Sinha and Kannu, *Generalized
Sparse Regression Codes for Short Block Lengths* (`arXiv:2303.13860v1`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

1. **Section V Multi-user channels** (`MultiUserAssignment`, `userCodeword`, `userBitCount`,
   `macObservation`, `bcTransmit`, `bcObservation`, `icObservation`, `icEffectiveDict`):
   - Partitioning `K` sub-blocks across `P ≤ K` users, ordered user sub-block sums `\eqref{cwi}`,
     user bit counts `\eqref{nbi}`, and additive decomposition `∑ s_i = sseCodeword`.
   - Reduction of Multiple Access Channel (MAC `\eqref{mac}`), Broadcast Channel (BC), and
     unit-modulus Interference Channel (IC `\eqref{ic}` with `|h_{i,j}| = 1`, `h_{i,i} = 1`) to
     single-user MAD and PMAD recovery.
2. **Section VI Codeword energy and parameters**:
   - Deterministic norm-squared decomposition (`norm_sseCodeword_sq_eq`), Bochner expected
     codeword energy `E_s = K` (`expected_energy_sseCodeword_of_uncorrelated`,
     `expected_energy_sseCodeword_of_indep`), concrete two-block probability witness
     (`bpsk_two_block_indep_energy_witness`), and `energyPerBit`.
   - Exact SPA per-user bit-count bounds (`spa_user_bit_bounds`, `⌊N_b / K⌋` vs `⌈N_b / K⌉`) and
     Section VI code checks `(16, 8)`, `(32, 19)`, `(128, 64)`, `(128, 68)`, `(127, 63)`,
     `(127, 74)` (`short_code_parameters_sec6`).
3. **Explicit MUB `N = 9, K = 2` counterexample and consolidated errata**:
   - Explicit `9 × 27` MUB family (`mubNine`, `isMUBFamily_mubNine`, `mubNineDict`) and literal
     threshold failure (`mub_threshold_literal_counterexample`).
   - Consolidated link (`paper_verified_errata_suite`) to all four verified errata theorems.
-/

public section

namespace Papers.arxiv_2303_13860

open scoped InnerProductSpace ComplexConjugate BigOperators Matrix MeasureTheory ProbabilityTheory

/-! ### 1. Section V: Multi-User Channels (MAC, BC, IC) -/

section MultiUserChannels

/-- Partition of the `K` sub-blocks among `P` active users, where each user `i : Fin P` is
assigned a nonempty set `userBlocks i` of sub-block indices disjoint from all other users. -/
@[ext]
structure MultiUserAssignment (P K : ℕ) where
  /-- Subset of sub-block indices `{0, ..., K - 1}` assigned to user `i`. -/
  userBlocks : Fin P → Finset (Fin K)
  /-- Distinct users receive disjoint sets of sub-blocks (`\mc{A}_i ∩ \mc{A}_j = ∅`). -/
  pairwiseDisjoint : Pairwise fun i j ↦ Disjoint (userBlocks i) (userBlocks j)
  /-- Every sub-block belongs to at least one user (`∑ K_i = K`). -/
  biUnion_eq : Finset.univ.biUnion userBlocks = Finset.univ
  /-- Each user receives at least one sub-block, ensuring `P ≤ K`. -/
  nonempty : ∀ i : Fin P, (userBlocks i).Nonempty

variable {P K L N M : ℕ}

/-- Number `K_i` of sub-blocks assigned to user `i`. -/
def MultiUserAssignment.userBlockCount (U : MultiUserAssignment P K) (i : Fin P) : ℕ :=
  (U.userBlocks i).card

theorem MultiUserAssignment.userBlockCount_def (U : MultiUserAssignment P K) (i : Fin P) :
    U.userBlockCount i = (U.userBlocks i).card := by rfl

theorem MultiUserAssignment.userBlockCount_pos (U : MultiUserAssignment P K) (i : Fin P) :
    0 < U.userBlockCount i :=
  Finset.card_pos.mpr (U.nonempty i)

/-- Ordered sequence of `K_i` sub-block indices assigned to user `i` (`\mc{A}_i`). -/
def MultiUserAssignment.userBlock (U : MultiUserAssignment P K) (i : Fin P) :
    Fin (U.userBlockCount i) → Fin K :=
  (U.userBlocks i).orderEmbOfFin rfl

theorem MultiUserAssignment.userBlock_strictMono (U : MultiUserAssignment P K) (i : Fin P) :
    StrictMono (U.userBlock i) :=
  ((U.userBlocks i).orderEmbOfFin rfl).strictMono

theorem MultiUserAssignment.sum_userBlockCount (U : MultiUserAssignment P K) :
    ∑ i : Fin P, U.userBlockCount i = K := by
  have hcard := congrArg Finset.card U.biUnion_eq
  rw [Finset.card_biUnion fun i _ j _ hij ↦ U.pairwiseDisjoint hij,
    Finset.card_univ, Fintype.card_fin] at hcard
  exact hcard

/-- Having `P` active users each owning at least one sub-block forces `P ≤ K`. -/
theorem MultiUserAssignment.le_subblocks (U : MultiUserAssignment P K) : P ≤ K := by
  calc
    P = ∑ _i : Fin P, 1 := by simp
    _ ≤ ∑ i : Fin P, U.userBlockCount i :=
      Finset.sum_le_sum fun i _ ↦ U.userBlockCount_pos i
    _ = K := U.sum_userBlockCount

/-- Any full `SubblockPartition P K` induces a `MultiUserAssignment P K`. -/
def MultiUserAssignment.ofSubblockPartition (Q : SubblockPartition P K) (hfull : Q.IsFull) :
    MultiUserAssignment P K where
  userBlocks := Q.blockCols
  pairwiseDisjoint _ _ hij := Q.disjoint_blockCols hij
  biUnion_eq := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_biUnion fun _ _ _ _ hne ↦ Q.disjoint_blockCols hne]
    simp_rw [Q.card_blockCols]
    rw [SubblockPartition.isFull_def] at hfull
    exact hfull.trans (Fintype.card_fin K).symm
  nonempty i := Finset.card_pos.mp ((Q.card_blockCols i).symm ▸ Q.pos i)

/-- Canonical witness assignment for any `0 < P ≤ K`: assigns one sub-block to each of the
first `P - 1` users and the remaining `K - (P - 1)` sub-blocks to user `P - 1`. -/
def MultiUserAssignment.canonical {P K : ℕ} (hP : 0 < P) (hPK : P ≤ K) :
    MultiUserAssignment P K :=
  let sumEq : (∑ i : Fin P, if i.1 + 1 < P then 1 else K - (P - 1)) = K := by
    obtain ⟨P', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hP.ne'
    rw [Fin.sum_univ_castSucc]
    have hinit : (∑ i : Fin P',
        if (Fin.castSucc i).1 + 1 < P' + 1 then 1 else K - (P' + 1 - 1)) = P' := by
      calc
        _ = ∑ _i : Fin P', 1 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp
        _ = P' := by simp
    have hlast : (if (Fin.last P').1 + 1 < P' + 1 then 1 else K - (P' + 1 - 1)) = K - P' := by
      simp
    rw [hinit, hlast]
    omega
  let Q : SubblockPartition P K :=
    { sizes := fun i ↦ if i.1 + 1 < P then 1 else K - (P - 1)
      pos := fun i ↦ by split_ifs <;> omega
      sum_le := sumEq.le }
  MultiUserAssignment.ofSubblockPartition Q (by rw [SubblockPartition.isFull_def]; exact sumEq)

/-- Unique user owning sub-block `k : Fin K`. -/
noncomputable def MultiUserAssignment.blockOwner (U : MultiUserAssignment P K) (k : Fin K) :
    Fin P := by
  classical
  have hk : ∃ i : Fin P, k ∈ U.userBlocks i := by
    have hmem : k ∈ Finset.univ.biUnion U.userBlocks := U.biUnion_eq ▸ Finset.mem_univ k
    exact let ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hmem; ⟨i, hi⟩
  exact hk.choose

theorem MultiUserAssignment.mem_userBlocks_blockOwner (U : MultiUserAssignment P K)
    (k : Fin K) : k ∈ U.userBlocks (U.blockOwner k) := by
  classical
  have hk : ∃ i : Fin P, k ∈ U.userBlocks i := by
    have hmem : k ∈ Finset.univ.biUnion U.userBlocks := U.biUnion_eq ▸ Finset.mem_univ k
    exact let ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hmem; ⟨i, hi⟩
  exact hk.choose_spec

theorem MultiUserAssignment.blockOwner_eq_of_mem (U : MultiUserAssignment P K) {i : Fin P}
    {k : Fin K} (hk : k ∈ U.userBlocks i) : U.blockOwner k = i := by
  by_contra hne
  exact Finset.disjoint_left.mp (U.pairwiseDisjoint hne)
    (U.mem_userBlocks_blockOwner k) hk

/-- Unique sub-block index in `Fin K` containing column `c : Fin L` under a full partition
`Q : SubblockPartition K L`. -/
noncomputable def subblockOfCol (Q : SubblockPartition K L) (hfull : Q.IsFull) (c : Fin L) :
    Fin K := by
  classical
  have hc : ∃ k : Fin K, c ∈ Q.blockCols k := by
    have huniv : Finset.univ.biUnion Q.blockCols = (Finset.univ : Finset (Fin L)) := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_biUnion fun _ _ _ _ hne ↦ Q.disjoint_blockCols hne]
      simp_rw [Q.card_blockCols]
      rw [SubblockPartition.isFull_def] at hfull
      exact hfull.trans (Fintype.card_fin L).symm
    exact let ⟨k, _, hk⟩ := Finset.mem_biUnion.mp (huniv ▸ Finset.mem_univ c); ⟨k, hk⟩
  exact hc.choose

theorem mem_blockCols_subblockOfCol (Q : SubblockPartition K L) (hfull : Q.IsFull) (c : Fin L) :
    c ∈ Q.blockCols (subblockOfCol Q hfull c) := by
  classical
  have hc : ∃ k : Fin K, c ∈ Q.blockCols k := by
    have huniv : Finset.univ.biUnion Q.blockCols = (Finset.univ : Finset (Fin L)) := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_biUnion fun _ _ _ _ hne ↦ Q.disjoint_blockCols hne]
      simp_rw [Q.card_blockCols]
      rw [SubblockPartition.isFull_def] at hfull
      exact hfull.trans (Fintype.card_fin L).symm
    exact let ⟨k, _, hk⟩ := Finset.mem_biUnion.mp (huniv ▸ Finset.mem_univ c); ⟨k, hk⟩
  exact hc.choose_spec

theorem subblockOfCol_eq_of_mem (Q : SubblockPartition K L) (hfull : Q.IsFull) {k : Fin K}
    {c : Fin L} (hc : c ∈ Q.blockCols k) : subblockOfCol Q hfull c = k := by
  by_contra hne
  exact Finset.disjoint_left.mp (Q.disjoint_blockCols hne)
    (mem_blockCols_subblockOfCol Q hfull c) hc

section MultiUserCodewords
variable {𝕜 : Type*} [RCLike 𝕜]

/-- User-`i` sparse regression codeword `\vec{s}_i = ∑_{k ∈ \mc{A}_i} β_k \vec{a}_{α_k}`
from `\eqref{cwi}` (`bare_conf.tex:1023`). -/
noncomputable def userCodeword (D : Matrix (Fin N) (Fin L) 𝕜) (U : MultiUserAssignment P K)
    (α : Fin K → Fin L) (β : Fin K → 𝕜) (i : Fin P) : EuclideanSpace 𝕜 (Fin N) :=
  ∑ k ∈ U.userBlocks i, β k • Matrix.frameCol D (α k)

theorem userCodeword_def (D : Matrix (Fin N) (Fin L) 𝕜) (U : MultiUserAssignment P K)
    (α : Fin K → Fin L) (β : Fin K → 𝕜) (i : Fin P) :
    userCodeword D U α β i = ∑ k ∈ U.userBlocks i, β k • Matrix.frameCol D (α k) := by rfl

/-- Ordered-sum form `\sum_{m=1}^{K_i} β_{i,m} \vec{a}_{i,m}` matching `\eqref{cwi}` verbatim. -/
theorem userCodeword_eq_sum_ordered (D : Matrix (Fin N) (Fin L) 𝕜) (U : MultiUserAssignment P K)
    (α : Fin K → Fin L) (β : Fin K → 𝕜) (i : Fin P) :
    userCodeword D U α β i =
      ∑ m : Fin (U.userBlockCount i),
        β (U.userBlock i m) • Matrix.frameCol D (α (U.userBlock i m)) := by
  rw [userCodeword_def]
  have himg := Finset.image_orderEmbOfFin_univ (U.userBlocks i)
    (rfl : (U.userBlocks i).card = U.userBlockCount i)
  conv_lhs => rw [← himg]
  rw [Finset.sum_image fun a _ b _ h ↦ ((U.userBlocks i).orderEmbOfFin rfl).injective h]
  rfl

/-- Total transmitted multi-user signal equals the single-user SSE codeword `\eqref{cw1}`. -/
theorem sum_userCodeword_eq_sseCodeword (D : Matrix (Fin N) (Fin L) 𝕜)
    (U : MultiUserAssignment P K) (α : Fin K → Fin L) (β : Fin K → 𝕜) :
    ∑ i : Fin P, userCodeword D U α β i = sseCodeword D α β := by
  simp only [userCodeword_def, sseCodeword_def]
  rw [← Finset.sum_biUnion fun i _ j _ hij ↦ U.pairwiseDisjoint hij, U.biUnion_eq]

/-- Information bits conveyed for user `i` (`\eqref{nbi}`, `bare_conf.tex:1027`):
`N_{b_i} = K_i log₂ M_i + ∑_{k ∈ \mc{A}_i} log₂ L_k`. -/
noncomputable def userBitCount (U : MultiUserAssignment P K) (sizes : Fin K → ℕ)
    (MUser : Fin P → ℕ) (i : Fin P) : ℝ :=
  (U.userBlockCount i : ℝ) * Real.logb 2 (MUser i) +
    ∑ k ∈ U.userBlocks i, Real.logb 2 (sizes k)

theorem userBitCount_def (U : MultiUserAssignment P K) (sizes : Fin K → ℕ)
    (MUser : Fin P → ℕ) (i : Fin P) :
    userBitCount U sizes MUser i =
      (U.userBlockCount i : ℝ) * Real.logb 2 (MUser i) +
        ∑ k ∈ U.userBlocks i, Real.logb 2 (sizes k) := by rfl

/-- Exact integer information bits for user `i` when `M_i` and all `L_k` are powers of two. -/
def userBitCountNat (U : MultiUserAssignment P K) (sizes : Fin K → ℕ)
    (MUser : Fin P → ℕ) (i : Fin P) : ℕ :=
  U.userBlockCount i * Nat.log 2 (MUser i) + ∑ k ∈ U.userBlocks i, Nat.log 2 (sizes k)

theorem userBitCountNat_def (U : MultiUserAssignment P K) (sizes : Fin K → ℕ)
    (MUser : Fin P → ℕ) (i : Fin P) :
    userBitCountNat U sizes MUser i =
      U.userBlockCount i * Nat.log 2 (MUser i) +
        ∑ k ∈ U.userBlocks i, Nat.log 2 (sizes k) := by rfl

/-- Summing `\eqref{nbi}` over all `P` users with a common `M`-ary constellation recovers the
single-user SSE bit count `\eqref{nbsse}`. -/
theorem sum_userBitCount_eq_sseBitCount (U : MultiUserAssignment P K) (sizes : Fin K → ℕ)
    (M : ℕ) : ∑ i : Fin P, userBitCount U sizes (fun _ ↦ M) i = sseBitCount K M sizes := by
  simp only [userBitCount_def, sseBitCount_def, Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [← Nat.cast_sum, U.sum_userBlockCount,
    ← Finset.sum_biUnion fun i _ j _ hij ↦ U.pairwiseDisjoint hij, U.biUnion_eq]

/-- Summing `userBitCountNat` over all users recovers `sseBitCountNat`. -/
theorem sum_userBitCountNat_eq_sseBitCountNat (U : MultiUserAssignment P K)
    (sizes : Fin K → ℕ) (M : ℕ) :
    ∑ i : Fin P, userBitCountNat U sizes (fun _ ↦ M) i = sseBitCountNat K M sizes := by
  simp only [userBitCountNat_def, sseBitCountNat_def, Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [U.sum_userBlockCount, ← Finset.sum_biUnion fun i _ j _ hij ↦ U.pairwiseDisjoint hij,
    U.biUnion_eq]

/-- Multiple Access Channel (MAC) observation `\vec{y} = ∑_{i=1}^P \vec{s}_i + \vec{v}`
(`\eqref{mac}`, `bare_conf.tex:1032`). -/
noncomputable def macObservation (D : Matrix (Fin N) (Fin L) 𝕜) (U : MultiUserAssignment P K)
    (α : Fin K → Fin L) (β : Fin K → 𝕜) (v : EuclideanSpace 𝕜 (Fin N)) :
    EuclideanSpace 𝕜 (Fin N) :=
  (∑ i : Fin P, userCodeword D U α β i) + v

theorem macObservation_def (D : Matrix (Fin N) (Fin L) 𝕜) (U : MultiUserAssignment P K)
    (α : Fin K → Fin L) (β : Fin K → 𝕜) (v : EuclideanSpace 𝕜 (Fin N)) :
    macObservation D U α β v = (∑ i : Fin P, userCodeword D U α β i) + v := by rfl

theorem macObservation_eq_sseCodeword (D : Matrix (Fin N) (Fin L) 𝕜)
    (U : MultiUserAssignment P K) (α : Fin K → Fin L) (β : Fin K → 𝕜)
    (v : EuclideanSpace 𝕜 (Fin N)) :
    macObservation D U α β v = sseCodeword D α β + v := by
  rw [macObservation_def, sum_userCodeword_eq_sseCodeword]

/-- Joint noiseless MAC recovery via MAD (`bare_conf.tex:1034`): under `\eqref{cond12}`, MAD
recovers every user's active column support and modulation symbols simultaneously. -/
theorem mac_mad_noiseless_recovery (hL : 0 < L) (hM : 0 < M) (Q : SubblockPartition K L)
    (D : Matrix (Fin N) (Fin L) 𝕜) (U : MultiUserAssignment P K) (constel : Fin M → 𝕜)
    (hD : HasUnitNormCols D) (hpsk : IsPSKConstel constel) {α : Fin K → Fin L}
    (hα : Q.IsValidSelection α) (mTrue : Fin K → Fin M)
    (hcond : 2 * (K : ℝ) * D.colMutualCoherence <
      min (1 + D.colMutualCoherence) (1 + 2 * D.colMutualCoherence - constelCoherence constel)) :
    let y := macObservation D U α (constel ∘ mTrue) 0
    let out := madRun hL hM (.sse Q) D constel y 0 ∅
    out.vec = sparseVec α (constel ∘ mTrue) ∧ out.residual = 0 ∧
      out.support = Finset.univ.image α ∧
      ∀ i : Fin P, ∀ k ∈ U.userBlocks i, out.vec (α k) = constel (mTrue k) := by
  intro y out
  have hy : y = sseCodeword D α (constel ∘ mTrue) := by
    simp only [y, macObservation_eq_sseCodeword, add_zero]
  have hout : out = madRun hL hM (.sse Q) D constel (sseCodeword D α (constel ∘ mTrue)) 0 ∅ := by
    dsimp only [out]; rw [hy]
  have hrec := madRun_recovery_of_mul_lt hL hM (.sse Q) D constel hD hpsk
    ((modeValidSelection_def (.sse Q) α).mpr hα) mTrue 0 ∅
    (Finset.empty_subset _) (fun _ _ ↦ rfl) (fun _ h ↦ (Finset.notMem_empty _ h).elim)
    (by simp) hcond
  rw [hout]
  refine ⟨hrec.1, hrec.2.2.1, hrec.2.2.2, fun i k _ ↦ ?_⟩
  rw [hrec.1, sparseVec_apply_of_injective hα.injective, Function.comp_apply]

/-- Joint noiseless MAC recovery via PMAD (`bare_conf.tex:1034`). -/
theorem mac_pmad_noiseless_recovery {T : ℕ} (hL : 0 < L) (hM : 0 < M) (hK : 1 ≤ K)
    (hT : 1 ≤ T) (Q : SubblockPartition K L) (D : Matrix (Fin N) (Fin L) 𝕜)
    (U : MultiUserAssignment P K) (constel : Fin M → 𝕜) (hD : HasUnitNormCols D)
    (hpsk : IsPSKConstel constel) {α : Fin K → Fin L} (hα : Q.IsValidSelection α)
    (mTrue : Fin K → Fin M)
    (hcond : 2 * (K : ℝ) * D.colMutualCoherence <
      min (1 + D.colMutualCoherence) (1 + 2 * D.colMutualCoherence - constelCoherence constel)) :
    let y := macObservation D U α (constel ∘ mTrue) 0
    let out := pmadRun hL hM (.sse Q) D constel y T
    out.vec = sparseVec α (constel ∘ mTrue) ∧ out.residual = 0 ∧
      ∀ i : Fin P, ∀ k ∈ U.userBlocks i, out.vec (α k) = constel (mTrue k) := by
  intro y out
  have hy : y = sseCodeword D α (constel ∘ mTrue) := by
    simp only [y, macObservation_eq_sseCodeword, add_zero]
  have hout : out = pmadRun hL hM (.sse Q) D constel (sseCodeword D α (constel ∘ mTrue)) T := by
    dsimp only [out]; rw [hy]
  have hrec := pmad_recovery hL hM (.sse Q) D constel hD hpsk
    ((modeValidSelection_def (.sse Q) α).mpr hα) mTrue hK hT hcond
  rw [hout]
  refine ⟨hrec.1, hrec.2, fun i k _ ↦ ?_⟩
  rw [hrec.1, sparseVec_apply_of_injective hα.injective, Function.comp_apply]

/-- Broadcast Channel (BC) transmitted superposition signal `\vec{s} = ∑_{i=1}^P \vec{s}_i`
(`bare_conf.tex:1046`). -/
noncomputable def bcTransmit (D : Matrix (Fin N) (Fin L) 𝕜) (U : MultiUserAssignment P K)
    (α : Fin K → Fin L) (β : Fin K → 𝕜) : EuclideanSpace 𝕜 (Fin N) :=
  ∑ i : Fin P, userCodeword D U α β i

theorem bcTransmit_def (D : Matrix (Fin N) (Fin L) 𝕜) (U : MultiUserAssignment P K)
    (α : Fin K → Fin L) (β : Fin K → 𝕜) :
    bcTransmit D U α β = ∑ i : Fin P, userCodeword D U α β i := by rfl

theorem bcTransmit_eq_sseCodeword (D : Matrix (Fin N) (Fin L) 𝕜) (U : MultiUserAssignment P K)
    (α : Fin K → Fin L) (β : Fin K → 𝕜) :
    bcTransmit D U α β = sseCodeword D α β :=
  sum_userCodeword_eq_sseCodeword D U α β

/-- Broadcast Channel observation at user `i`: `\vec{y}_i = \vec{s} + \vec{n}_i`
(`bare_conf.tex:1050`). -/
noncomputable def bcObservation (D : Matrix (Fin N) (Fin L) 𝕜) (U : MultiUserAssignment P K)
    (α : Fin K → Fin L) (β : Fin K → 𝕜) (n : Fin P → EuclideanSpace 𝕜 (Fin N))
    (i : Fin P) : EuclideanSpace 𝕜 (Fin N) :=
  bcTransmit D U α β + n i

theorem bcObservation_def (D : Matrix (Fin N) (Fin L) 𝕜) (U : MultiUserAssignment P K)
    (α : Fin K → Fin L) (β : Fin K → 𝕜) (n : Fin P → EuclideanSpace 𝕜 (Fin N))
    (i : Fin P) :
    bcObservation D U α β n i = bcTransmit D U α β + n i := by rfl

/-- Noiseless BC recovery: every receiver running MAD (and likewise PMAD) recovers all users'
active columns and modulation symbols (`bare_conf.tex:1053`). -/
theorem bc_mad_noiseless_recovery (hL : 0 < L) (hM : 0 < M) (Q : SubblockPartition K L)
    (D : Matrix (Fin N) (Fin L) 𝕜) (U : MultiUserAssignment P K) (constel : Fin M → 𝕜)
    (hD : HasUnitNormCols D) (hpsk : IsPSKConstel constel) {α : Fin K → Fin L}
    (hα : Q.IsValidSelection α) (mTrue : Fin K → Fin M)
    (hcond : 2 * (K : ℝ) * D.colMutualCoherence <
      min (1 + D.colMutualCoherence) (1 + 2 * D.colMutualCoherence - constelCoherence constel)) :
    ∀ i : Fin P,
      let yᵢ := bcObservation D U α (constel ∘ mTrue) 0 i
      let out := madRun hL hM (.sse Q) D constel yᵢ 0 ∅
      out.vec = sparseVec α (constel ∘ mTrue) ∧ out.residual = 0 ∧
        ∀ j : Fin P, ∀ k ∈ U.userBlocks j, out.vec (α k) = constel (mTrue k) := by
  intro i yᵢ out
  have hy : yᵢ = sseCodeword D α (constel ∘ mTrue) := by
    simp only [yᵢ, bcObservation_def, bcTransmit_eq_sseCodeword, Pi.zero_apply, add_zero]
  have hout : out = madRun hL hM (.sse Q) D constel (sseCodeword D α (constel ∘ mTrue)) 0 ∅ := by
    dsimp only [out]; rw [hy]
  have hrec := madRun_recovery_of_mul_lt hL hM (.sse Q) D constel hD hpsk
    ((modeValidSelection_def (.sse Q) α).mpr hα) mTrue 0 ∅
    (Finset.empty_subset _) (fun _ _ ↦ rfl) (fun _ h ↦ (Finset.notMem_empty _ h).elim)
    (by simp) hcond
  rw [hout]
  refine ⟨hrec.1, hrec.2.2.1, fun j k _ ↦ ?_⟩
  rw [hrec.1, sparseVec_apply_of_injective hα.injective, Function.comp_apply]

theorem bc_pmad_noiseless_recovery {T : ℕ} (hL : 0 < L) (hM : 0 < M) (hK : 1 ≤ K)
    (hT : 1 ≤ T) (Q : SubblockPartition K L) (D : Matrix (Fin N) (Fin L) 𝕜)
    (U : MultiUserAssignment P K) (constel : Fin M → 𝕜) (hD : HasUnitNormCols D)
    (hpsk : IsPSKConstel constel) {α : Fin K → Fin L} (hα : Q.IsValidSelection α)
    (mTrue : Fin K → Fin M)
    (hcond : 2 * (K : ℝ) * D.colMutualCoherence <
      min (1 + D.colMutualCoherence) (1 + 2 * D.colMutualCoherence - constelCoherence constel)) :
    ∀ i : Fin P,
      let yᵢ := bcObservation D U α (constel ∘ mTrue) 0 i
      let out := pmadRun hL hM (.sse Q) D constel yᵢ T
      out.vec = sparseVec α (constel ∘ mTrue) ∧ out.residual = 0 := by
  intro i yᵢ out
  have hy : yᵢ = sseCodeword D α (constel ∘ mTrue) := by
    simp only [yᵢ, bcObservation_def, bcTransmit_eq_sseCodeword, Pi.zero_apply, add_zero]
  have hout : out = pmadRun hL hM (.sse Q) D constel (sseCodeword D α (constel ∘ mTrue)) T := by
    dsimp only [out]; rw [hy]
  have hrec := pmad_recovery hL hM (.sse Q) D constel hD hpsk
    ((modeValidSelection_def (.sse Q) α).mpr hα) mTrue hK hT hcond
  rw [hout]
  exact ⟨hrec.1, hrec.2⟩

/-- In the Broadcast Channel, whenever two users experience equal noise realizations, their
MAD and PMAD decoding outputs coincide. -/
theorem bc_equal_noise_identical_decoding (hL : 0 < L) (hM : 0 < M) (T : ℕ)
    (mode : DecodeMode K L) (D : Matrix (Fin N) (Fin L) 𝕜) (U : MultiUserAssignment P K)
    (constel : Fin M → 𝕜) (α : Fin K → Fin L) (β : Fin K → 𝕜)
    (n : Fin P → EuclideanSpace 𝕜 (Fin N)) {i j : Fin P} (hn : n i = n j) :
    madRun hL hM mode D constel (bcObservation D U α β n i) 0 ∅ =
        madRun hL hM mode D constel (bcObservation D U α β n j) 0 ∅ ∧
      pmadRun hL hM mode D constel (bcObservation D U α β n i) T =
        pmadRun hL hM mode D constel (bcObservation D U α β n j) T := by
  simp only [bcObservation_def, hn, and_self]

/-- Interference Channel (IC) observation at receiver `i` (`\eqref{ic}`, `bare_conf.tex:1058`):
`\vec{y}_i = \vec{s}_i + ∑_{j ≠ i} h_{i,j} \vec{s}_j + \vec{n}_i`. -/
noncomputable def icObservation (D : Matrix (Fin N) (Fin L) 𝕜) (U : MultiUserAssignment P K)
    (α : Fin K → Fin L) (β : Fin K → 𝕜) (h : Fin P → Fin P → 𝕜)
    (n : Fin P → EuclideanSpace 𝕜 (Fin N)) (i : Fin P) : EuclideanSpace 𝕜 (Fin N) :=
  userCodeword D U α β i +
    (∑ j ∈ Finset.univ.erase i, h i j • userCodeword D U α β j) + n i

theorem icObservation_def (D : Matrix (Fin N) (Fin L) 𝕜) (U : MultiUserAssignment P K)
    (α : Fin K → Fin L) (β : Fin K → 𝕜) (h : Fin P → Fin P → 𝕜)
    (n : Fin P → EuclideanSpace 𝕜 (Fin N)) (i : Fin P) :
    icObservation D U α β h n i =
      userCodeword D U α β i +
        (∑ j ∈ Finset.univ.erase i, h i j • userCodeword D U α β j) + n i := by rfl

/-- When all channel gains equal `1`, IC observation collapses directly to single-user
`sseCodeword D α β + n i`. -/
theorem icObservation_eq_sseCodeword_of_one (D : Matrix (Fin N) (Fin L) 𝕜)
    (U : MultiUserAssignment P K) (α : Fin K → Fin L) (β : Fin K → 𝕜)
    (n : Fin P → EuclideanSpace 𝕜 (Fin N)) (i : Fin P) :
    icObservation D U α β (fun _ _ ↦ 1) n i = sseCodeword D α β + n i := by
  rw [icObservation_def]
  simp only [one_smul, Finset.add_sum_erase _ _ (Finset.mem_univ i),
    sum_userCodeword_eq_sseCodeword]

/-- Effective channel-gain-modulated dictionary seen by receiver `i` in an IC with full
sub-block partition `Q`: column `c` in user `j`'s sub-blocks is scaled by `h i j`. -/
noncomputable def icEffectiveDict (D : Matrix (Fin N) (Fin L) 𝕜) (U : MultiUserAssignment P K)
    (Q : SubblockPartition K L) (hfull : Q.IsFull) (h : Fin P → Fin P → 𝕜) (i : Fin P) :
    Matrix (Fin N) (Fin L) 𝕜 :=
  Matrix.of fun r c ↦ h i (U.blockOwner (subblockOfCol Q hfull c)) * D r c

theorem icEffectiveDict_apply (D : Matrix (Fin N) (Fin L) 𝕜) (U : MultiUserAssignment P K)
    (Q : SubblockPartition K L) (hfull : Q.IsFull) (h : Fin P → Fin P → 𝕜) (i : Fin P)
    (r : Fin N) (c : Fin L) :
    icEffectiveDict D U Q hfull h i r c = h i (U.blockOwner (subblockOfCol Q hfull c)) * D r c := by
  rfl

theorem frameCol_icEffectiveDict (D : Matrix (Fin N) (Fin L) 𝕜) (U : MultiUserAssignment P K)
    (Q : SubblockPartition K L) (hfull : Q.IsFull) (h : Fin P → Fin P → 𝕜) (i : Fin P)
    (c : Fin L) :
    Matrix.frameCol (icEffectiveDict D U Q hfull h i) c =
      h i (U.blockOwner (subblockOfCol Q hfull c)) • Matrix.frameCol D c := by
  ext r; rfl

/-- When `h i i = 1`, receiver `i`'s IC observation `\eqref{ic}` is identically
`sseCodeword (icEffectiveDict D U Q hfull h i) α β + n i`. -/
theorem icObservation_eq_sseCodeword_effective (D : Matrix (Fin N) (Fin L) 𝕜)
    (U : MultiUserAssignment P K) (Q : SubblockPartition K L) (hfull : Q.IsFull)
    (h : Fin P → Fin P → 𝕜) (i : Fin P) (hii : h i i = 1)
    (n : Fin P → EuclideanSpace 𝕜 (Fin N)) {α : Fin K → Fin L} (hα : Q.IsValidSelection α)
    (β : Fin K → 𝕜) :
    icObservation D U α β h n i =
      sseCodeword (icEffectiveDict D U Q hfull h i) α β + n i := by
  rw [icObservation_def, sseCodeword_def]
  have hcol_owner : ∀ j : Fin P, ∀ k ∈ U.userBlocks j,
      U.blockOwner (subblockOfCol Q hfull (α k)) = j := fun j k hk ↦ by
    rw [SubblockPartition.isValidSelection_def] at hα
    rw [subblockOfCol_eq_of_mem Q hfull (hα k)]
    exact U.blockOwner_eq_of_mem hk
  have hterm : ∀ j : Fin P,
      h i j • userCodeword D U α β j =
        ∑ k ∈ U.userBlocks j,
          β k • Matrix.frameCol (icEffectiveDict D U Q hfull h i) (α k) := by
    intro j
    rw [userCodeword_def, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [frameCol_icEffectiveDict, hcol_owner j k hk, smul_smul, smul_smul, mul_comm]
  have hdiag : userCodeword D U α β i = h i i • userCodeword D U α β i := by rw [hii, one_smul]
  rw [hdiag, Finset.add_sum_erase Finset.univ (fun j ↦ h i j • userCodeword D U α β j)
    (Finset.mem_univ i)]
  congr 1
  simp_rw [hterm]
  rw [← Finset.sum_biUnion fun j₁ _ j₂ _ hne ↦ U.pairwiseDisjoint hne, U.biUnion_eq]

/-- Unit-modulus IC gains `|h_{i,j}| = 1` preserve column unit norms of `icEffectiveDict`. -/
theorem hasUnitNormCols_icEffectiveDict (D : Matrix (Fin N) (Fin L) 𝕜)
    (U : MultiUserAssignment P K) (Q : SubblockPartition K L) (hfull : Q.IsFull)
    (h : Fin P → Fin P → 𝕜) (i : Fin P) (hunit : ∀ j : Fin P, ‖h i j‖ = 1)
    (hD : HasUnitNormCols D) :
    HasUnitNormCols (icEffectiveDict D U Q hfull h i) := by
  rw [hasUnitNormCols_def] at hD ⊢
  intro c
  rw [frameCol_icEffectiveDict, norm_smul, hunit _, one_mul, hD c]

/-- Unit-modulus IC gains `|h_{i,j}| = 1` preserve dictionary mutual coherence identically. -/
theorem colMutualCoherence_icEffectiveDict (D : Matrix (Fin N) (Fin L) 𝕜)
    (U : MultiUserAssignment P K) (Q : SubblockPartition K L) (hfull : Q.IsFull)
    (h : Fin P → Fin P → 𝕜) (i : Fin P) (hunit : ∀ j : Fin P, ‖h i j‖ = 1) :
    (icEffectiveDict D U Q hfull h i).colMutualCoherence = D.colMutualCoherence := by
  let Deff := icEffectiveDict D U Q hfull h i
  have hnorm (c : Fin L) : ‖Matrix.frameCol Deff c‖ = ‖Matrix.frameCol D c‖ := by
    change ‖Matrix.frameCol (icEffectiveDict D U Q hfull h i) c‖ = _
    rw [frameCol_icEffectiveDict, norm_smul, hunit _, one_mul]
  have hinn (c₁ c₂ : Fin L) :
      ‖⟪Matrix.frameCol Deff c₁, Matrix.frameCol Deff c₂⟫_𝕜‖ =
        ‖⟪Matrix.frameCol D c₁, Matrix.frameCol D c₂⟫_𝕜‖ := by
    change ‖⟪Matrix.frameCol (icEffectiveDict D U Q hfull h i) c₁,
      Matrix.frameCol (icEffectiveDict D U Q hfull h i) c₂⟫_𝕜‖ = _
    rw [frameCol_icEffectiveDict, frameCol_icEffectiveDict, inner_smul_left, inner_smul_right,
      norm_mul, norm_mul, RCLike.norm_conj, hunit _, hunit _, one_mul, one_mul]
  refine le_antisymm ?_ ?_
  · rw [Matrix.colMutualCoherence_le_iff _ (Matrix.colMutualCoherence_nonneg D)]
    intro c₁ c₂ hc; rw [hinn, hnorm, hnorm]
    exact (Matrix.colMutualCoherence_le_iff D (Matrix.colMutualCoherence_nonneg D)).mp le_rfl
      c₁ c₂ hc
  · rw [Matrix.colMutualCoherence_le_iff _ (Matrix.colMutualCoherence_nonneg Deff)]
    intro c₁ c₂ hc; rw [← hinn, ← hnorm, ← hnorm]
    exact (Matrix.colMutualCoherence_le_iff Deff
      (Matrix.colMutualCoherence_nonneg Deff)).mp le_rfl c₁ c₂ hc

/-- Noiseless IC recovery via MAD (`bare_conf.tex:1061`): when `|h_{i,j}| = 1` (`h_{i,i} = 1`),
receiver `i` running MAD on `icEffectiveDict D U Q hfull h i` recovers all `P` users' symbols. -/
theorem ic_mad_noiseless_recovery (hL : 0 < L) (hM : 0 < M) (Q : SubblockPartition K L)
    (hfull : Q.IsFull) (D : Matrix (Fin N) (Fin L) 𝕜) (U : MultiUserAssignment P K)
    (constel : Fin M → 𝕜) (h : Fin P → Fin P → 𝕜) (i : Fin P) (hii : h i i = 1)
    (hunit : ∀ j : Fin P, ‖h i j‖ = 1) (hD : HasUnitNormCols D) (hpsk : IsPSKConstel constel)
    {α : Fin K → Fin L} (hα : Q.IsValidSelection α) (mTrue : Fin K → Fin M)
    (hcond : 2 * (K : ℝ) * D.colMutualCoherence <
      min (1 + D.colMutualCoherence) (1 + 2 * D.colMutualCoherence - constelCoherence constel)) :
    let Deff := icEffectiveDict D U Q hfull h i
    let yᵢ := icObservation D U α (constel ∘ mTrue) h 0 i
    let out := madRun hL hM (.sse Q) Deff constel yᵢ 0 ∅
    out.vec = sparseVec α (constel ∘ mTrue) ∧ out.residual = 0 ∧
      out.support = Finset.univ.image α ∧
      ∀ j : Fin P, ∀ k ∈ U.userBlocks j, out.vec (α k) = constel (mTrue k) := by
  intro Deff yᵢ out
  have hDeff_unit := hasUnitNormCols_icEffectiveDict D U Q hfull h i hunit hD
  have hDeff_coh := colMutualCoherence_icEffectiveDict D U Q hfull h i hunit
  have hy : yᵢ = sseCodeword Deff α (constel ∘ mTrue) := by
    simpa [yᵢ] using icObservation_eq_sseCodeword_effective D U Q hfull h i hii 0 hα _
  have hout : out =
      madRun hL hM (.sse Q) Deff constel (sseCodeword Deff α (constel ∘ mTrue)) 0 ∅ :=
    by dsimp only [out]; rw [hy]
  have hcond' : 2 * (K : ℝ) * Deff.colMutualCoherence <
      min (1 + Deff.colMutualCoherence)
        (1 + 2 * Deff.colMutualCoherence - constelCoherence constel) := by
    rw [hDeff_coh]; exact hcond
  have hrec := madRun_recovery_of_mul_lt hL hM (.sse Q) Deff constel hDeff_unit hpsk
    ((modeValidSelection_def (.sse Q) α).mpr hα) mTrue 0 ∅
    (Finset.empty_subset _) (fun _ _ ↦ rfl) (fun _ h ↦ (Finset.notMem_empty _ h).elim)
    (by simp) hcond'
  rw [hout]
  refine ⟨hrec.1, hrec.2.2.1, hrec.2.2.2, fun j k _ ↦ ?_⟩
  rw [hrec.1, sparseVec_apply_of_injective hα.injective, Function.comp_apply]

/-- Noiseless IC recovery via PMAD (`bare_conf.tex:1061`). -/
theorem ic_pmad_noiseless_recovery {T : ℕ} (hL : 0 < L) (hM : 0 < M) (hK : 1 ≤ K) (hT : 1 ≤ T)
    (Q : SubblockPartition K L) (hfull : Q.IsFull) (D : Matrix (Fin N) (Fin L) 𝕜)
    (U : MultiUserAssignment P K) (constel : Fin M → 𝕜) (h : Fin P → Fin P → 𝕜) (i : Fin P)
    (hii : h i i = 1) (hunit : ∀ j : Fin P, ‖h i j‖ = 1) (hD : HasUnitNormCols D)
    (hpsk : IsPSKConstel constel) {α : Fin K → Fin L} (hα : Q.IsValidSelection α)
    (mTrue : Fin K → Fin M)
    (hcond : 2 * (K : ℝ) * D.colMutualCoherence <
      min (1 + D.colMutualCoherence) (1 + 2 * D.colMutualCoherence - constelCoherence constel)) :
    let Deff := icEffectiveDict D U Q hfull h i
    let yᵢ := icObservation D U α (constel ∘ mTrue) h 0 i
    let out := pmadRun hL hM (.sse Q) Deff constel yᵢ T
    out.vec = sparseVec α (constel ∘ mTrue) ∧ out.residual = 0 := by
  intro Deff yᵢ out
  have hDeff_unit := hasUnitNormCols_icEffectiveDict D U Q hfull h i hunit hD
  have hDeff_coh := colMutualCoherence_icEffectiveDict D U Q hfull h i hunit
  have hy : yᵢ = sseCodeword Deff α (constel ∘ mTrue) := by
    simpa [yᵢ] using icObservation_eq_sseCodeword_effective D U Q hfull h i hii 0 hα _
  have hout : out =
      pmadRun hL hM (.sse Q) Deff constel (sseCodeword Deff α (constel ∘ mTrue)) T :=
    by dsimp only [out]; rw [hy]
  have hcond' : 2 * (K : ℝ) * Deff.colMutualCoherence <
      min (1 + Deff.colMutualCoherence)
        (1 + 2 * Deff.colMutualCoherence - constelCoherence constel) := by
    rw [hDeff_coh]; exact hcond
  have hrec := pmad_recovery hL hM (.sse Q) Deff constel hDeff_unit hpsk
    ((modeValidSelection_def (.sse Q) α).mpr hα) mTrue hK hT hcond'
  rw [hout]
  exact ⟨hrec.1, hrec.2⟩

end MultiUserCodewords
end MultiUserChannels

/-- Concrete multi-user witness (`N = 127` Gold dictionary, `K = 4` sub-blocks, `P = 4` users,
BPSK modulation): admits a full SPA partition (`4096` columns per block), satisfies
`K < (1+μ)/(2μ)` (`4 < 144/34`), and achieves simultaneous noiseless recovery for all `4` users
under MAC. -/
theorem gold_127_four_user_mac_witness :
    let t₀ : Fin (2 ^ 7 - 1) := ⟨0, by decide⟩
    let D := goldAugmentedDictionary 7 (by decide) t₀
    let Q := spaPartition (2 ^ (2 * 7)) 4 (by decide) (by decide)
    let U := MultiUserAssignment.canonical (P := 4) (K := 4) (by decide) le_rfl
    let α : Fin 4 → Fin (2 ^ (2 * 7)) := fun k ↦ Q.blockCol k ⟨0, Q.pos k⟩
    let mTrue : Fin 4 → Fin 2 := ![0, 1, 0, 1]
    let y := macObservation D U α (bpsk ℝ ∘ mTrue) 0
    let out := madRun (by decide) (by decide) (.sse Q) D (bpsk ℝ) y 0 ∅
    Q.IsFull ∧ Q.IsValidSelection α ∧ D.colMutualCoherence = 17 / 127 ∧
      out.vec = sparseVec α (bpsk ℝ ∘ mTrue) ∧ out.residual = 0 ∧
      ∀ i : Fin 4, ∀ k ∈ U.userBlocks i, out.vec (α k) = bpsk ℝ (mTrue k) := by
  intro t₀ D Q U α mTrue y out
  have hfull : Q.IsFull := by
    rw [SubblockPartition.isFull_def, spaPartition_sizes]
    have he : Nat.log 2 (2 ^ (2 * 7) / 4) = 12 :=
      Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)
    have hblk : ∀ k : Fin 4, spaSize (2 ^ (2 * 7)) 4 k = 4096 := fun k ↦ by
      rw [spaSize_eq_ite (by decide) (by decide) k, he]
      split_ifs with hk
      · norm_num
      · norm_num at hk
    simp_rw [hblk, Finset.sum_const, Finset.card_fin, smul_eq_mul]
    norm_num
  have hα : Q.IsValidSelection α := by
    rw [SubblockPartition.isValidSelection_def]
    intro k
    rw [SubblockPartition.blockCols_def]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have gp := gold_param_n7 t₀
  have hcoh : D.colMutualCoherence = 17 / 127 := gp.2.2.2.2.1
  have hcond : 2 * ((4 : ℕ) : ℝ) * D.colMutualCoherence <
      min (1 + D.colMutualCoherence)
        (1 + 2 * D.colMutualCoherence - constelCoherence (bpsk ℝ)) := by
    rw [hcoh, constelCoherence_bpsk]
    norm_num
  have hrec := mac_mad_noiseless_recovery (by decide) (by decide) Q D U (bpsk ℝ)
    gp.2.2.2.1 isPSKConstel_bpsk hα mTrue hcond
  exact ⟨hfull, hα, hcoh, hrec.1, hrec.2.1, hrec.2.2.2⟩

/-- Unconditional non-degenerate (`P = 2, K = 2, T = 2`) joint-hypothesis multi-user witness
instantiating the `N = 127` Gold dictionary, full SPA partition, canonical `2`-user assignment,
BPSK constellation, and non-trivial unit-modulus IC channel matrix, simultaneously verifying all
five MAC-PMAD, BC-MAD, BC-PMAD, IC-MAD, and IC-PMAD noiseless recovery theorems. -/
theorem multiUser_recovery_joint_witness :
    let t₀ : Fin (2 ^ 7 - 1) := ⟨0, by decide⟩
    let D := goldAugmentedDictionary 7 (by decide) t₀
    let Q := spaPartition (2 ^ (2 * 7)) 2 (by decide) (by decide)
    let U := MultiUserAssignment.canonical (P := 2) (K := 2) (by decide) le_rfl
    let α : Fin 2 → Fin (2 ^ (2 * 7)) := fun k ↦ Q.blockCol k ⟨0, Q.pos k⟩
    let constel := bpsk ℝ
    let mTrue : Fin 2 → Fin 2 := ![0, 1]
    let h : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then 1 else -1
    let i : Fin 2 := 0
    let hfull : Q.IsFull := by
      rw [SubblockPartition.isFull_def, spaPartition_sizes]
      have he : Nat.log 2 (2 ^ (2 * 7) / 2) = 13 :=
        Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)
      have hblk : ∀ k : Fin 2, spaSize (2 ^ (2 * 7)) 2 k = 8192 := fun k ↦ by
        rw [spaSize_eq_ite (by decide) (by decide) k, he]
        split_ifs with hk
        · norm_num
        · exact absurd
            (by rw [show 2 - (2 ^ (2 * 7) - 2 * 2 ^ 13) / 2 ^ 13 = 2 by norm_num]; exact k.isLt) hk
      simp_rw [hblk, Finset.sum_const, Finset.card_fin, smul_eq_mul]
      norm_num
    Q.IsFull ∧
      Q.IsValidSelection α ∧
      h i i = 1 ∧
      (∀ j : Fin 2, ‖h i j‖ = 1) ∧
      h 0 1 ≠ 1 ∧
      (let y := macObservation D U α (constel ∘ mTrue) 0
       let out := pmadRun (by decide) (by decide) (.sse Q) D constel y 2
       out.vec = sparseVec α (constel ∘ mTrue) ∧ out.residual = 0 ∧
         ∀ u : Fin 2, ∀ k ∈ U.userBlocks u, out.vec (α k) = constel (mTrue k)) ∧
      (∀ u : Fin 2,
        let yᵤ := bcObservation D U α (constel ∘ mTrue) 0 u
        let out := madRun (by decide) (by decide) (.sse Q) D constel yᵤ 0 ∅
        out.vec = sparseVec α (constel ∘ mTrue) ∧ out.residual = 0 ∧
          ∀ j : Fin 2, ∀ k ∈ U.userBlocks j, out.vec (α k) = constel (mTrue k)) ∧
      (∀ u : Fin 2,
        let yᵤ := bcObservation D U α (constel ∘ mTrue) 0 u
        let out := pmadRun (by decide) (by decide) (.sse Q) D constel yᵤ 2
        out.vec = sparseVec α (constel ∘ mTrue) ∧ out.residual = 0) ∧
      (let Deff := icEffectiveDict D U Q hfull h i
       let yᵢ := icObservation D U α (constel ∘ mTrue) h 0 i
       let out := madRun (by decide) (by decide) (.sse Q) Deff constel yᵢ 0 ∅
       out.vec = sparseVec α (constel ∘ mTrue) ∧ out.residual = 0 ∧
         out.support = Finset.univ.image α ∧
         ∀ j : Fin 2, ∀ k ∈ U.userBlocks j, out.vec (α k) = constel (mTrue k)) ∧
      (let Deff := icEffectiveDict D U Q hfull h i
       let yᵢ := icObservation D U α (constel ∘ mTrue) h 0 i
       let out := pmadRun (by decide) (by decide) (.sse Q) Deff constel yᵢ 2
       out.vec = sparseVec α (constel ∘ mTrue) ∧ out.residual = 0) := by
  intro t₀ D Q U α constel mTrue h i hfull
  have hα : Q.IsValidSelection α := by
    rw [SubblockPartition.isValidSelection_def]
    intro k
    rw [SubblockPartition.blockCols_def]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hii : h i i = 1 := by simp [h]
  have hunit : ∀ j : Fin 2, ‖h i j‖ = 1 := fun j ↦ by
    fin_cases j <;> simp [h, i]
  have hne : h 0 1 ≠ 1 := by simp [h]; norm_num
  have gp := gold_param_n7 t₀
  have hD : HasUnitNormCols D := gp.2.2.2.1
  have hcoh : D.colMutualCoherence = 17 / 127 := gp.2.2.2.2.1
  have hcond : 2 * ((2 : ℕ) : ℝ) * D.colMutualCoherence <
      min (1 + D.colMutualCoherence)
        (1 + 2 * D.colMutualCoherence - constelCoherence constel) := by
    rw [hcoh, constelCoherence_bpsk]
    norm_num
  have hmac_pmad := mac_pmad_noiseless_recovery (T := 2) (by decide) (by decide)
    (by decide) (by decide) Q D U constel hD isPSKConstel_bpsk hα mTrue hcond
  have hbc_mad := bc_mad_noiseless_recovery (by decide) (by decide)
    Q D U constel hD isPSKConstel_bpsk hα mTrue hcond
  have hbc_pmad := bc_pmad_noiseless_recovery (T := 2) (by decide) (by decide)
    (by decide) (by decide) Q D U constel hD isPSKConstel_bpsk hα mTrue hcond
  have hic_mad := ic_mad_noiseless_recovery (by decide) (by decide)
    Q hfull D U constel h i hii hunit hD isPSKConstel_bpsk hα mTrue hcond
  have hic_pmad := ic_pmad_noiseless_recovery (T := 2) (by decide) (by decide)
    (by decide) (by decide) Q hfull D U constel h i hii hunit hD isPSKConstel_bpsk hα mTrue hcond
  exact ⟨hfull, hα, hii, hunit, hne, hmac_pmad, hbc_mad, hbc_pmad, hic_mad, hic_pmad⟩

/-! ### 2. Section VI: Expected Codeword Energy `E_s = K` and Short-Code Parameters -/

section SectionSixSimulationAndEnergy

section CodewordEnergy
variable {N L K : ℕ} {𝕜 : Type*} [RCLike 𝕜]

/-- Deterministic squared-norm decomposition for `sseCodeword A α β`: with unit-norm columns,
`‖sseCodeword A α β‖^2 = ∑ k, ‖β k‖^2` plus cross-terms
`Re(star (β k₁) * β k₂ * ⟪a_{α k₁}, a_{α k₂}⟫)`. -/
theorem norm_sseCodeword_sq_eq (A : Matrix (Fin N) (Fin L) 𝕜) (hA : HasUnitNormCols A)
    (α : Fin K → Fin L) (β : Fin K → 𝕜) :
    ‖sseCodeword A α β‖ ^ 2 =
      (∑ k : Fin K, ‖β k‖ ^ 2) +
        ∑ p ∈ (Finset.univ : Finset (Fin K)).offDiag,
          RCLike.re (star (β p.1) * β p.2 *
            ⟪Matrix.frameCol A (α p.1), Matrix.frameCol A (α p.2)⟫_𝕜) := by
  classical
  have hself : ‖sseCodeword A α β‖ ^ 2 = RCLike.re ⟪sseCodeword A α β, sseCodeword A α β⟫_𝕜 := by
    rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  rw [hself, sseCodeword_def, sum_inner]
  simp_rw [inner_sum, inner_smul_left, inner_smul_right, ← RCLike.star_def, map_sum]
  rw [← Fintype.sum_prod_type', ← Finset.univ_product_univ,
    ← Finset.diag_union_offDiag (s := (Finset.univ : Finset (Fin K))),
    Finset.sum_union (Finset.disjoint_diag_offDiag _)]
  congr 1
  · rw [Finset.sum_diag]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_self_eq_norm_sq_to_K, (hasUnitNormCols_def A).mp hA (α k), ← RCLike.ofReal_pow,
      one_pow, RCLike.ofReal_one, mul_one, RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow,
      RCLike.ofReal_re]
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [mul_assoc]

/-- Section VI expected codeword energy (`bare_conf.tex:1073`): for a unit-norm-column dictionary
`A` and zero-covariance unit-mean-energy random modulation symbols `β k`, the expected squared
norm of `sseCodeword A α (fun k ↦ β k ω)` equals `K`. -/
theorem expected_energy_sseCodeword_of_uncorrelated {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω)
    (A : Matrix (Fin N) (Fin L) 𝕜) (hA : HasUnitNormCols A) (α : Fin K → Fin L)
    (β : Fin K → Ω → 𝕜)
    (hdiag_int : ∀ k : Fin K, MeasureTheory.Integrable (fun ω ↦ ‖β k ω‖ ^ 2) μ)
    (hdiag_eq : ∀ k : Fin K, ∫ ω, ‖β k ω‖ ^ 2 ∂μ = 1)
    (hoff_int : ∀ {k₁ k₂ : Fin K}, k₁ ≠ k₂ →
      MeasureTheory.Integrable (fun ω ↦ star (β k₁ ω) * β k₂ ω) μ)
    (hoff_eq : ∀ {k₁ k₂ : Fin K}, k₁ ≠ k₂ →
      ∫ ω, star (β k₁ ω) * β k₂ ω ∂μ = 0) :
    ∫ ω, ‖sseCodeword A α (fun k ↦ β k ω)‖ ^ 2 ∂μ = (K : ℝ) := by
  classical
  simp_rw [norm_sseCodeword_sq_eq A hA α]
  have h1_int : MeasureTheory.Integrable (fun ω ↦ ∑ k : Fin K, ‖β k ω‖ ^ 2) μ :=
    MeasureTheory.integrable_finsetSum Finset.univ fun k _ ↦ hdiag_int k
  have hoff_term_int : ∀ p ∈ (Finset.univ : Finset (Fin K)).offDiag,
      MeasureTheory.Integrable (fun ω ↦
        RCLike.re (star (β p.1 ω) * β p.2 ω *
          ⟪Matrix.frameCol A (α p.1), Matrix.frameCol A (α p.2)⟫_𝕜)) μ := by
    intro p hp
    have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
    have hmul : MeasureTheory.Integrable (fun ω ↦
        star (β p.1 ω) * β p.2 ω *
          ⟪Matrix.frameCol A (α p.1), Matrix.frameCol A (α p.2)⟫_𝕜) μ :=
      (hoff_int hne).mul_const _
    exact (RCLike.reCLM : 𝕜 →L[ℝ] ℝ).integrable_comp hmul
  have h2_int : MeasureTheory.Integrable
      (fun ω ↦ ∑ p ∈ (Finset.univ : Finset (Fin K)).offDiag,
        RCLike.re (star (β p.1 ω) * β p.2 ω *
          ⟪Matrix.frameCol A (α p.1), Matrix.frameCol A (α p.2)⟫_𝕜)) μ :=
    MeasureTheory.integrable_finsetSum _ hoff_term_int
  rw [MeasureTheory.integral_add h1_int h2_int,
    MeasureTheory.integral_finsetSum Finset.univ fun k _ ↦ hdiag_int k,
    MeasureTheory.integral_finsetSum _ hoff_term_int]
  have hdiag_sum : ∑ k : Fin K, ∫ ω, ‖β k ω‖ ^ 2 ∂μ = (K : ℝ) := by
    simp [hdiag_eq]
  have hoff_sum : ∑ p ∈ (Finset.univ : Finset (Fin K)).offDiag,
      ∫ ω, RCLike.re (star (β p.1 ω) * β p.2 ω *
        ⟪Matrix.frameCol A (α p.1), Matrix.frameCol A (α p.2)⟫_𝕜) ∂μ = 0 := by
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
    have hmul : MeasureTheory.Integrable (fun ω ↦
        star (β p.1 ω) * β p.2 ω *
          ⟪Matrix.frameCol A (α p.1), Matrix.frameCol A (α p.2)⟫_𝕜) μ :=
      (hoff_int hne).mul_const _
    have hcomm := (RCLike.reCLM : 𝕜 →L[ℝ] ℝ).integral_comp_comm hmul
    simp only [RCLike.reCLM_apply] at hcomm
    change ∫ ω, RCLike.re (star (β p.1 ω) * β p.2 ω *
      ⟪Matrix.frameCol A (α p.1), Matrix.frameCol A (α p.2)⟫_𝕜) ∂μ = 0
    rw [hcomm, MeasureTheory.integral_mul_const, hoff_eq hne, zero_mul, map_zero]
  rw [hdiag_sum, hoff_sum, add_zero]

/-- Section VI expected codeword energy `E_s = K` derived from pairwise independence, zero mean,
and unit-modulus PSK symbols on a probability space `(Ω, μ)`. -/
theorem expected_energy_sseCodeword_of_indep
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ]
    (A : Matrix (Fin N) (Fin L) 𝕜) (hA : HasUnitNormCols A) (α : Fin K → Fin L)
    (β : Fin K → Ω → 𝕜)
    (hmeas : ∀ k : Fin K, MeasureTheory.AEStronglyMeasurable (β k) μ)
    (hmean : ∀ k : Fin K, ∫ ω, β k ω ∂μ = 0)
    (hunit : ∀ k : Fin K, ∀ ω : Ω, ‖β k ω‖ = 1)
    (hindep : Pairwise fun k₁ k₂ ↦ ProbabilityTheory.IndepFun (β k₁) (β k₂) μ) :
    ∫ ω, ‖sseCodeword A α (fun k ↦ β k ω)‖ ^ 2 ∂μ = (K : ℝ) := by
  refine expected_energy_sseCodeword_of_uncorrelated μ A hA α β ?_ ?_ ?_ ?_
  · intro k
    simp [hunit k]
  · intro k
    simp [hunit k]
  · intro k₁ k₂ _
    exact MeasureTheory.Integrable.of_bound
      ((continuous_star.comp_aestronglyMeasurable (hmeas k₁)).mul (hmeas k₂)) 1
      (MeasureTheory.ae_of_all _ fun ω ↦ by rw [norm_mul, norm_star, hunit, hunit, mul_one])
  · intro k₁ k₂ hne
    have hind : (fun ω ↦ star (β k₁ ω)) ⟂ᵢ[μ] β k₂ :=
      (hindep hne).comp continuous_star.measurable measurable_id
    rw [hind.integral_fun_mul_eq_mul_integral
      (continuous_star.comp_aestronglyMeasurable (hmeas k₁)) (hmeas k₂), hmean k₂, mul_zero]

end CodewordEnergy

/-- Concrete inhabited probability-space witness for `expected_energy_sseCodeword_of_indep`
with `K = 2` independent zero-mean unit-norm BPSK symbols over uniform `Bool × Bool`. -/
theorem bpsk_two_block_indep_energy_witness :
    let t₀ : Fin (2 ^ 7 - 1) := ⟨0, by decide⟩
    let A := goldAugmentedDictionary 7 (by decide) t₀
    let α : Fin 2 → Fin (2 ^ (2 * 7)) := fun k ↦ ⟨k.1, by omega⟩
    let μ : MeasureTheory.Measure (Bool × Bool) := (4⁻¹ : ENNReal) • MeasureTheory.Measure.count
    let β : Fin 2 → Bool × Bool → ℝ :=
      fun k ω ↦ match k with | 0 => if ω.1 then 1 else -1 | 1 => if ω.2 then 1 else -1
    MeasureTheory.IsProbabilityMeasure μ ∧
      (Pairwise fun k₁ k₂ ↦ ProbabilityTheory.IndepFun (β k₁) (β k₂) μ) ∧
      ∫ ω, ‖sseCodeword A α (fun k ↦ β k ω)‖ ^ 2 ∂μ = 2 := by
  classical
  intro t₀ A α μ β
  have hprob : MeasureTheory.IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    change ((4⁻¹ : ENNReal) • MeasureTheory.Measure.count) Set.univ = 1
    rw [smul_apply, smul_eq_mul, ← Finset.coe_univ,
      MeasureTheory.Measure.count_apply_finset'
        (by rw [Finset.coe_univ]; exact MeasurableSet.univ),
      Finset.card_univ, Fintype.card_prod, Fintype.card_bool]
    norm_num
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have hcount_fin : ∀ T : Finset (Bool × Bool),
      μ (T : Set (Bool × Bool)) = (4⁻¹ : ENNReal) * (T.card : ENNReal) := by
    intro T
    change ((4⁻¹ : ENNReal) • MeasureTheory.Measure.count) (T : Set (Bool × Bool)) = _
    rw [smul_apply, smul_eq_mul,
      MeasureTheory.Measure.count_apply_finset' (Finset.measurableSet _)]
  have hind01 : ProbabilityTheory.IndepFun (β 0) (β 1) μ := by
    rw [ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t _ _
    let S₁ : Finset Bool := Finset.univ.filter fun a : Bool ↦ (if a then (1 : ℝ) else -1) ∈ s
    let S₂ : Finset Bool := Finset.univ.filter fun b : Bool ↦ (if b then (1 : ℝ) else -1) ∈ t
    have hpre1 : β 0 ⁻¹' s =
        ((S₁ ×ˢ (Finset.univ : Finset Bool) : Finset (Bool × Bool)) : Set (Bool × Bool)) := by
      ext ⟨a, b⟩
      simp [S₁, β]
    have hpre2 : β 1 ⁻¹' t =
        (((Finset.univ : Finset Bool) ×ˢ S₂ : Finset (Bool × Bool)) : Set (Bool × Bool)) := by
      ext ⟨a, b⟩
      simp [S₂, β]
    have hinter : β 0 ⁻¹' s ∩ β 1 ⁻¹' t =
        ((S₁ ×ˢ S₂ : Finset (Bool × Bool)) : Set (Bool × Bool)) := by
      ext ⟨a, b⟩
      simp [S₁, S₂, β]
    rw [hinter, hpre1, hpre2, hcount_fin, hcount_fin, hcount_fin,
      Finset.card_product, Finset.card_product, Finset.card_product,
      Finset.card_univ, Fintype.card_bool]
    push_cast
    have hinv : (4⁻¹ : ENNReal) * 4 = 1 := ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
    have h4 : (4 : ENNReal) = 2 * 2 := by norm_num
    calc
      (4⁻¹ : ENNReal) * ((S₁.card : ENNReal) * (S₂.card : ENNReal))
          = ((4⁻¹ : ENNReal) * 4) * (4⁻¹ : ENNReal) *
              ((S₁.card : ENNReal) * (S₂.card : ENNReal)) := by rw [hinv, one_mul]
      _ = (4⁻¹ * ((S₁.card : ENNReal) * 2)) * (4⁻¹ * (2 * (S₂.card : ENNReal))) := by
          rw [h4]
          ring
  have hindep : Pairwise fun k₁ k₂ ↦ ProbabilityTheory.IndepFun (β k₁) (β k₂) μ := by
    intro k₁ k₂ hne
    fin_cases k₁ <;> fin_cases k₂
    · exact absurd rfl hne
    · exact hind01
    · exact hind01.symm
    · exact absurd rfl hne
  have hsum_eq : ∀ f : Bool × Bool → ℝ, ∫ ω, f ω ∂μ =
      (4 : ℝ)⁻¹ * (f (true, true) + f (true, false) + f (false, true) + f (false, false)) := by
    intro f
    change ∫ ω, f ω ∂((4⁻¹ : ENNReal) • MeasureTheory.Measure.count) = _
    rw [MeasureTheory.integral_smul_measure, MeasureTheory.integral_count,
      ENNReal.toReal_inv, ENNReal.toReal_ofNat, Fintype.sum_prod_type, Fintype.sum_bool,
      Fintype.sum_bool, Fintype.sum_bool, smul_eq_mul]
    ring
  have hmeas : ∀ k : Fin 2, MeasureTheory.AEStronglyMeasurable (β k) μ :=
    fun _ ↦ Measurable.of_discrete.aestronglyMeasurable
  have hmean : ∀ k : Fin 2, ∫ ω, β k ω ∂μ = 0 := fun k ↦ by
    rw [hsum_eq]
    fin_cases k <;> norm_num [β]
  have hunit : ∀ k : Fin 2, ∀ ω : Bool × Bool, ‖β k ω‖ = 1 := fun k ⟨a, b⟩ ↦ by
    fin_cases k <;> cases a <;> cases b <;> norm_num [β]
  have hA : HasUnitNormCols A := (gold_param_n7 t₀).2.2.2.1
  have he := expected_energy_sseCodeword_of_indep μ A hA α β hmeas hmean hunit hindep
  norm_num at he
  exact ⟨hprob, hindep, he⟩

/-- Energy per information bit `E_b = E_s / N_b` (`bare_conf.tex:1073`). -/
noncomputable def energyPerBit (E_s N_b : ℝ) : ℝ := E_s / N_b

theorem energyPerBit_def (E_s N_b : ℝ) : energyPerBit E_s N_b = E_s / N_b := by rfl

theorem energyPerBit_of_expected_energy (K : ℕ) (N_b : ℝ) :
    energyPerBit (K : ℝ) N_b = (K : ℝ) / N_b := by rfl

/-- Section VI SPA per-user bit-count theorem (`bare_conf.tex:1155`): under SPA (`M = 2 ^ r`),
if `N_b = sseBitCountNat K (2 ^ r) (spaSize L K)` with `0 < K ≤ L`, every sub-block `k` conveys
either `⌊N_b / K⌋` (`N_b / K`) or `⌈N_b / K⌉` (`(N_b + K - 1) / K`) bits. -/
theorem spa_user_bit_bounds {L K r : ℕ} (hK : 0 < K) (hKL : K ≤ L) :
    let M := 2 ^ r
    let N_b := sseBitCountNat K M (spaSize L K)
    let m := (L - K * 2 ^ Nat.log 2 (L / K)) / 2 ^ Nat.log 2 (L / K)
    (∀ k : Fin K,
      Nat.log 2 M + Nat.log 2 (spaSize L K k) =
        if k.1 < K - m then N_b / K else N_b / K + 1) ∧
    (∀ k : Fin K,
      Nat.log 2 M + Nat.log 2 (spaSize L K k) = N_b / K ∨
      Nat.log 2 M + Nat.log 2 (spaSize L K k) = (N_b + K - 1) / K) := by
  intro M N_b m
  let e := Nat.log 2 (L / K)
  have hm_lt : m < K := by
    have hlow : 2 ^ e ≤ L / K := Nat.pow_log_le_self 2 (by
      have := (Nat.le_div_iff_mul_le hK).2 (by omega : 1 * K ≤ L); omega)
    have hKlow : K * 2 ^ e ≤ L := by simpa [mul_comm] using (Nat.le_div_iff_mul_le hK).1 hlow
    have hhigh : L / K < 2 ^ (e + 1) := Nat.lt_pow_succ_log_self (by norm_num) (L / K)
    have hKhigh : L < K * (2 * 2 ^ e) := by
      by_contra hge
      have hdiv : 2 ^ (e + 1) ≤ L / K :=
        (Nat.le_div_iff_mul_le hK).2 (by rw [mul_comm, pow_succ']; omega)
      omega
    have hrl : L - K * 2 ^ e < K * 2 ^ e := by
      have : K * (2 * 2 ^ e) = K * 2 ^ e + K * 2 ^ e := by ring
      omega
    exact Nat.div_lt_of_lt_mul (by simpa [mul_comm] using hrl)
  have hblock : ∀ k : Fin K,
      Nat.log 2 M + Nat.log 2 (spaSize L K k) =
        if k.1 < K - m then r + e else r + e + 1 := fun k ↦ by
    rw [show M = 2 ^ r from rfl, Nat.log_pow (by decide : 1 < 2), spaSize_eq_ite hK hKL k]
    dsimp only [e, m]
    split_ifs <;> simp only [Nat.log_pow (by decide : 1 < 2)]
    omega
  have hsum : N_b = K * (r + e) + m := by
    simp only [N_b, sseBitCountNat_def, show M = 2 ^ r from rfl, Nat.log_pow (by decide : 1 < 2)]
    have hs : (∑ k : Fin K, Nat.log 2 (spaSize L K k)) =
        ∑ k : Fin K, if k.1 < K - m then e else e + 1 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [spaSize_eq_ite hK hKL k]
      dsimp only [e, m]
      split_ifs <;> simp only [Nat.log_pow (by decide : 1 < 2)]
    have hsplit : (∑ k : Fin K, if k.1 < K - m then e else e + 1) =
        (∑ _k : Fin K, e) + ∑ k : Fin K, if k.1 < K - m then 0 else 1 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> omega
    have hcard : (Finset.univ.filter fun k : Fin K ↦ ¬ k.1 < K - m).card = m := by
      have hm_le : m ≤ K := hm_lt.le
      have heq : (Finset.univ.filter fun k : Fin K ↦ ¬ k.1 < K - m) =
          Finset.univ.image fun j : Fin m ↦ ⟨K - m + j.1, by omega⟩ := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        have hkK : k.1 < K := k.2
        exact ⟨fun hk ↦
            ⟨⟨k.1 - (K - m), by omega⟩, Fin.ext (by dsimp; omega)⟩,
          fun ⟨j, hj⟩ ↦ by rw [← hj]; dsimp; omega⟩
      rw [heq, Finset.card_image_of_injective _ fun a b h ↦
        Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega), Finset.card_fin]
    rw [hs, hsplit, Finset.sum_const, Finset.card_fin, smul_eq_mul, Finset.sum_ite,
      Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul, mul_one, hcard]
    ring
  have hdiv : N_b / K = r + e := by
    rw [hsum, Nat.mul_add_div hK, Nat.div_eq_of_lt hm_lt, add_zero]
  have hpart1 : ∀ k : Fin K,
      Nat.log 2 M + Nat.log 2 (spaSize L K k) =
        if k.1 < K - m then N_b / K else N_b / K + 1 := fun k ↦ by
    rw [hblock k, hdiv]
  refine ⟨hpart1, fun k ↦ ?_⟩
  rw [hpart1 k]
  by_cases hk : k.1 < K - m
  · simp [hk]
  · simp only [hk, ↓reduceIte]
    right
    have hm_pos : 0 < m := by
      have : K - m < K := by omega
      omega
    have hceil : (N_b + K - 1) / K = r + e + 1 := by
      have hre : N_b + K - 1 = K * (r + e + 1) + (m - 1) := by
        rw [hsum]; have : K * (r + e + 1) = K * (r + e) + K := by ring
        omega
      rw [hre, Nat.mul_add_div hK, Nat.div_eq_of_lt (by omega : m - 1 < K), add_zero]
    rw [hdiv, hceil]

/-- Verification of Section VI code parameters and per-user bit counts:
1. `(16, 8)`: `8 × 64` MUB (`K = 1`, QPSK) gives `8` bits / `16` real channel uses (`rate = 1/2`).
2. `(32, 19)`: `16 × 257` MUB (`K = 2`, SFE QPSK) gives `19` bits / `32` real channel uses.
3. `(128, 64)`: `64 × 512` MUB (`K = 8`, equal SPA size `64`, QPSK) gives `64` bits / `128` uses.
4. `(128, 68)`: `64 × 4096` MUB (`K = 6`, SPA, QPSK) gives `11` or `12` bits per user (`4` + `2`).
5. `(127, 63)` & `(127, 74)`: `127 × 16384` Gold (`K = 5, 6`, SPA, BPSK), with `12` or `13` bits
   per user for `K = 6` (`4` users at `12` bits, `2` users at `13` bits). -/
theorem short_code_parameters_sec6 :
    (sseBitCountNat 1 4 (spaSize 64 1) = 8 ∧ 2 * 8 = 16) ∧
    (sfeBitCountNat 2 4 257 = 19 ∧ 2 * 16 = 32) ∧
    (sseBitCountNat 8 4 (spaSize 512 8) = 64 ∧ (∀ k : Fin 8, spaSize 512 8 k = 64) ∧
      2 * 64 = 128) ∧
    (sseBitCountNat 6 4 (spaSize 4096 6) = 68 ∧
      (∀ k : Fin 6, Nat.log 2 4 + Nat.log 2 (spaSize 4096 6 k) =
        if k.1 < 4 then 11 else 12)) ∧
    sseBitCountNat 5 2 (spaSize 16384 5) = 63 ∧
    (sseBitCountNat 6 2 (spaSize 16384 6) = 74 ∧
      (∀ k : Fin 6, Nat.log 2 2 + Nat.log 2 (spaSize 16384 6 k) =
        if k.1 < 4 then 12 else 13)) := by
  have h16_8 : sseBitCountNat 1 4 (spaSize 64 1) = 8 := by
    have he : Nat.log 2 (64 / 1) = 6 := Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)
    have hs : ∀ k : Fin 1, spaSize 64 1 k = 64 := fun k ↦ by
      rw [spaSize_eq_ite (by norm_num) (by norm_num) k, he]; norm_num
    rw [sseBitCountNat_def, Fin.sum_univ_one, hs 0]
    have hl4 : Nat.log 2 4 = 2 := by decide
    have hl64 : Nat.log 2 64 = 6 := by decide
    rw [hl4, hl64]
  have h32_19 : sfeBitCountNat 2 4 257 = 19 := by
    have hc : Nat.choose 257 2 = 32896 := by norm_num [Nat.choose_two_right]
    have hl4 : Nat.log 2 4 = 2 := by decide
    have hl32896 : Nat.log 2 32896 = 15 :=
      Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)
    rw [sfeBitCountNat_def, hc, hl4, hl32896]
  have h128_64_blk : ∀ k : Fin 8, spaSize 512 8 k = 64 := fun k ↦ by
    have he : Nat.log 2 (512 / 8) = 6 :=
      Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)
    rw [spaSize_eq_ite (by norm_num) (by norm_num) k, he]; norm_num
  have h128_64 : sseBitCountNat 8 4 (spaSize 512 8) = 64 := by
    rw [sseBitCountNat_def]
    simp_rw [h128_64_blk]
    have hl4 : Nat.log 2 4 = 2 := by decide
    have hl64 : Nat.log 2 64 = 6 := by decide
    rw [hl4, hl64, Finset.sum_const, Finset.card_fin, smul_eq_mul]
  have h68_blk : ∀ k : Fin 6, Nat.log 2 4 + Nat.log 2 (spaSize 4096 6 k) =
      if k.1 < 4 then 11 else 12 := fun k ↦ by
    have hl4 : Nat.log 2 4 = 2 := by decide
    have hl9 : Nat.log 2 512 = 9 := by decide
    have hl10 : Nat.log 2 1024 = 10 := by decide
    rw [sse_mub64_k6.2 k, hl4]; split_ifs <;> simp [hl9, hl10]
  have h74_blk : ∀ k : Fin 6, Nat.log 2 2 + Nat.log 2 (spaSize 16384 6 k) =
      if k.1 < 4 then 12 else 13 := fun k ↦ by
    have he : Nat.log 2 (16384 / 6) = 11 :=
      Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)
    have hite : spaSize 16384 6 k = if k.1 < 4 then 2048 else 4096 := by
      rw [spaSize_eq_ite (by norm_num) (by norm_num) k, he]; norm_num
    have hl2 : Nat.log 2 2 = 1 := by decide
    have hl11 : Nat.log 2 2048 = 11 := by decide
    have hl12 : Nat.log 2 4096 = 12 := by decide
    rw [hite, hl2]; split_ifs <;> simp [hl11, hl12]
  exact ⟨⟨h16_8, by norm_num⟩, ⟨h32_19, by norm_num⟩, ⟨h128_64, h128_64_blk, by norm_num⟩,
    ⟨sse_mub64_k6.1, h68_blk⟩, sse_gold127_k5, ⟨sse_gold127_k6, h74_blk⟩⟩

end SectionSixSimulationAndEnergy

/-! ### 3. Explicit MUB `N = 9, K = 2` Counterexample (`bare_conf.tex:990`) -/

section MUBCounterexample

/-- Primitive cube root of unity `ω = exp(2π i / 3)`. -/
noncomputable def omega3 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

private lemma omega3_eq : omega3 = (-1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
  rw [omega3, show (2 * Real.pi * Complex.I / 3 : ℂ) =
    ((Real.pi - Real.pi / 3 : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_sub, Real.sin_pi_sub,
    Real.cos_pi_div_three, Real.sin_pi_div_three]; push_cast; ring

private lemma omega3_cube : omega3 ^ 3 = 1 := by
  rw [omega3, ← Complex.exp_nat_mul,
    show (3 : ℕ) * (2 * Real.pi * Complex.I / 3) = 2 * Real.pi * Complex.I by push_cast; ring]
  exact Complex.exp_two_pi_mul_I

private lemma one_add_omega3_add_sq : 1 + omega3 + omega3 ^ 2 = 0 := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [omega3_eq]; apply Complex.ext <;> simp [sq] <;> nlinarith [h3]

private lemma star_omega3 : star omega3 = omega3 ^ 2 := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [omega3_eq, sq]; apply Complex.ext
  · simp; nlinarith [h3]
  · simp; ring

private lemma norm_omega3 : ‖omega3‖ = 1 := by
  rw [omega3, show (2 * Real.pi * Complex.I / 3 : ℂ) =
    ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma omega3_pow_eval (k : ℕ) :
    omega3 ^ k = if k % 3 = 0 then 1 else if k % 3 = 1 then omega3 else -1 - omega3 := by
  rw [← Nat.div_add_mod k 3, pow_add, pow_mul, omega3_cube, one_pow, one_mul]
  have hsq : omega3 ^ 2 = -1 - omega3 := by linear_combination one_add_omega3_add_sq
  have hlt := Nat.mod_lt k (by decide : 0 < 3); interval_cases h : k % 3 <;> simp [hsq]

private lemma star_omega3_pow (k : ℕ) : star (omega3 ^ k) = omega3 ^ (2 * k) := by
  rw [star_pow, star_omega3, ← pow_mul, mul_comm]

private lemma sum_omega3_11 (a b : Fin 3) :
    (∑ x : Fin 3, star (omega3 ^ (x.1 * a.1)) * omega3 ^ (x.1 * b.1)) =
      if a = b then 3 else 0 := by
  simp_rw [star_omega3_pow, ← pow_add, Fin.sum_univ_three]
  fin_cases a <;> fin_cases b <;> simp [omega3_pow_eval] <;> ring

private lemma sum_omega3_12 (a b : Fin 3) :
    (∑ x : Fin 3, star (omega3 ^ (x.1 * a.1)) * omega3 ^ (x.1 ^ 2 + x.1 * b.1)) =
      if a = b then 1 + 2 * omega3 else 1 - omega3 := by
  simp_rw [star_omega3_pow, ← pow_add, Fin.sum_univ_three]
  fin_cases a <;> fin_cases b <;> simp [omega3_pow_eval] <;> ring

private lemma norm_sum_omega3_12 (a b : Fin 3) :
    ‖∑ x : Fin 3, star (omega3 ^ (x.1 * a.1)) * omega3 ^ (x.1 ^ 2 + x.1 * b.1)‖ =
      Real.sqrt 3 := by
  rw [sum_omega3_12]
  have hsq1 : ‖1 + 2 * omega3‖ = Real.sqrt 3 := by
    rw [show 1 + 2 * omega3 = ((Real.sqrt 3 : ℝ) : ℂ) * Complex.I by
      rw [omega3_eq]; push_cast; ring, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hsq2 : ‖1 - omega3‖ = Real.sqrt 3 := by
    have hv : 1 - omega3 =
        (((3 / 2 : ℝ) : ℂ) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I) := by
      rw [omega3_eq]; push_cast; ring
    have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hns : ‖1 - omega3‖ ^ 2 = 3 := by
      rw [← Complex.normSq_eq_norm_sq, hv, Complex.normSq_apply]; simp
      linear_combination h3 / 4
    rw [← hns, Real.sqrt_sq (norm_nonneg _)]
  split_ifs <;> assumption

/-- Explicit family of 3 mutually unbiased bases in `ℂ⁹` (`Fin 3 × Fin 3`): identity,
tensor Fourier basis `F₃ ⊗ F₃`, and quadratic diagonal phase modulation of `F₃ ⊗ F₃`. -/
noncomputable def mubNine : Fin 3 → Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ
  | 0 => 1
  | 1 => (3 : ℂ)⁻¹ • Matrix.of fun x y ↦ omega3 ^ (x.1.1 * y.1.1 + x.2.1 * y.2.1)
  | 2 => (3 : ℂ)⁻¹ • Matrix.of fun x y ↦
      omega3 ^ (x.1.1 ^ 2 + x.2.1 ^ 2 + x.1.1 * y.1.1 + x.2.1 * y.2.1)

/-- `mubNine` forms a genuine `Matrix.IsMUBFamily` in dimension `9`. -/
theorem isMUBFamily_mubNine : Matrix.IsMUBFamily mubNine := by
  have hpow (a b : ℕ) : omega3 ^ (a + b) = omega3 ^ a * omega3 ^ b := pow_add _ _ _
  have hstar_self (k : ℕ) : star (omega3 ^ k) * omega3 ^ k = 1 := by
    rw [star_pow, ← mul_pow, star_omega3, show omega3 ^ 2 * omega3 = omega3 ^ 3 by ring,
      omega3_cube, one_pow]
  have hunit (r : Fin 3) (hr : r = 1 ∨ r = 2) : (mubNine r)ᴴ * mubNine r = 1 := by
    ext y z; rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hfac : (∑ x₁ : Fin 3, ∑ x₂ : Fin 3,
        star (mubNine r (x₁, x₂) y) * mubNine r (x₁, x₂) z) = (9 : ℂ)⁻¹ *
          ((∑ x₁ : Fin 3, star (omega3 ^ (x₁.1 * y.1.1)) * omega3 ^ (x₁.1 * z.1.1)) *
           (∑ x₂ : Fin 3, star (omega3 ^ (x₂.1 * y.2.1)) * omega3 ^ (x₂.1 * z.2.1))) := by
      rw [Finset.sum_mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
      rcases hr with rfl | rfl <;>
        simp only [mubNine, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, star_mul',
          show star ((3 : ℂ)⁻¹) = (3 : ℂ)⁻¹ by norm_num, hpow]
      · ring
      · have hs1 := hstar_self (x₁.1 ^ 2); have hs2 := hstar_self (x₂.1 ^ 2)
        linear_combination (3 : ℂ)⁻¹ * (3 : ℂ)⁻¹ * ((star (omega3 ^ (x₁.1 * y.1.1)) *
          omega3 ^ (x₁.1 * z.1.1)) * (star (omega3 ^ (x₂.1 * y.2.1)) * omega3 ^ (x₂.1 * z.2.1)) *
          (star (omega3 ^ (x₂.1 ^ 2)) * omega3 ^ (x₂.1 ^ 2) * hs1 + hs2))
    change (∑ x₁ : Fin 3, ∑ x₂ : Fin 3,
      star (mubNine r (x₁, x₂) y) * mubNine r (x₁, x₂) z) = _
    rw [hfac, sum_omega3_11, sum_omega3_11, Matrix.one_apply]
    rcases y with ⟨y₁, y₂⟩; rcases z with ⟨z₁, z₂⟩
    by_cases h1 : y₁ = z₁ <;> by_cases h2 : y₂ = z₂ <;> simp [h1, h2]; norm_num
  have hsqrt9 : 1 / Real.sqrt (Fintype.card (Fin 3 × Fin 3)) = 1 / 3 := by
    rw [Fintype.card_prod, Fintype.card_fin, show (3 * 3 : ℕ) = 9 by decide, Nat.cast_ofNat,
      show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hmu0 (r : Fin 3) (hr : r = 1 ∨ r = 2) : Matrix.IsMutuallyUnbiased (mubNine 0) (mubNine r)
      (1 / Real.sqrt (Fintype.card (Fin 3 × Fin 3))) := by
    rw [Matrix.isMutuallyUnbiased_iff_norm_conjTranspose_mul_apply, hsqrt9]
    refine ⟨by norm_num, fun x y ↦ ?_⟩
    simp only [mubNine, Matrix.conjTranspose_one, Matrix.one_mul]
    rcases hr with rfl | rfl <;> simp [norm_pow, norm_omega3]
  have hmu12 : Matrix.IsMutuallyUnbiased (mubNine 1) (mubNine 2)
      (1 / Real.sqrt (Fintype.card (Fin 3 × Fin 3))) := by
    rw [Matrix.isMutuallyUnbiased_iff_norm_conjTranspose_mul_apply, hsqrt9]
    refine ⟨by norm_num, fun y z ↦ ?_⟩
    have hprod : ((mubNine 1)ᴴ * mubNine 2) y z = (9 : ℂ)⁻¹ *
        ((∑ x₁ : Fin 3, star (omega3 ^ (x₁.1 * y.1.1)) * omega3 ^ (x₁.1 ^ 2 + x₁.1 * z.1.1)) *
         (∑ x₂ : Fin 3, star (omega3 ^ (x₂.1 * y.2.1)) *
           omega3 ^ (x₂.1 ^ 2 + x₂.1 * z.2.1))) := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x₁ _ ↦ ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
      simp only [Matrix.conjTranspose_apply, mubNine, Matrix.smul_apply, Matrix.of_apply,
        smul_eq_mul, star_mul', show star ((3 : ℂ)⁻¹) = (3 : ℂ)⁻¹ by norm_num, hpow]; ring
    rw [hprod, norm_mul, norm_mul, norm_sum_omega3_12, norm_sum_omega3_12]
    norm_num [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  refine ⟨fun r ↦ ?_, fun r s hrs ↦ ?_⟩
  · fin_cases r; exacts [by simp [mubNine], hunit 1 (Or.inl rfl), hunit 2 (Or.inr rfl)]
  · fin_cases r <;> fin_cases s
    exacts [(hrs rfl).elim, hmu0 1 (Or.inl rfl), hmu0 2 (Or.inr rfl), (hmu0 1 (Or.inl rfl)).symm,
      (hrs rfl).elim, hmu12, (hmu0 2 (Or.inr rfl)).symm, hmu12.symm, (hrs rfl).elim]

/-- Explicit `9 × 27` MUB dictionary obtained by reindexing `stackMUB mubNine`. -/
noncomputable def mubNineDict : Matrix (Fin 9) (Fin 27) ℂ :=
  (Matrix.stackMUB mubNine).reindex finProdFinEquiv
    ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv)

/-- Literal counterexample at `N = 9, K = 2` to `K < 1 + √N / 2`: `mubNineDict` has unit-norm
columns and `μ = 1 / 3`, `2 < 1 + √9 / 2 = 2.5` (while `¬ (2 < (1 + √9) / 2)`), and for
`α = ![9, 18]` with BPSK `+1`, MAD selects inactive column `0` on step 1 and fails. -/
theorem mub_threshold_literal_counterexample :
    let A := mubNineDict
    let P : SubblockPartition 2 27 := ⟨![10, 17], fun k ↦ by fin_cases k <;> simp, by decide⟩
    let α : Fin 2 → Fin 27 := ![9, 18]; let mTrue : Fin 2 → Fin 2 := ![0, 0]
    let y := sseCodeword A α (bpsk ℂ ∘ mTrue)
    HasUnitNormCols A ∧ A.colMutualCoherence = 1 / 3 ∧
      (2 : ℝ) < 1 + Real.sqrt 9 / 2 ∧ ¬ ((2 : ℝ) < (1 + Real.sqrt 9) / 2) ∧
      P.IsFull ∧ P.IsValidSelection α ∧ Function.Injective α ∧
      ∀ mode : DecodeMode 2 27,
        let out := madRun (by omega) (by omega) mode A (bpsk ℂ) y 0 ∅
        out.vec 0 = 1 ∧ out.vec ≠ sparseVec α (bpsk ℂ ∘ mTrue) ∧
          (0 : Fin 27) ∈ out.support ∧ out.support ≠ Finset.univ.image α := by
  classical
  let eN : Fin 3 × Fin 3 ≃ Fin 9 := finProdFinEquiv
  let eL : Fin 3 × (Fin 3 × Fin 3) ≃ Fin 27 :=
    (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv
  have hA : HasUnitNormCols mubNineDict :=
    hasUnitNormCols_reindex (Matrix.stackMUB mubNine) eN eL fun p ↦ by
      rw [Matrix.frameCol_stackMUB]; exact isMUBFamily_mubNine.norm_frameCol p.1 p.2
  have hrt9 : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hcoh : mubNineDict.colMutualCoherence = 1 / 3 := by
    rw [mubNineDict, colMutualCoherence_reindex, Matrix.colMutualCoherence_stackMUB
      isMUBFamily_mubNine, Fintype.card_prod, Fintype.card_fin]; norm_num [hrt9]
  have he0 : eL.symm 0 = (0, (0, 0)) := (Equiv.symm_apply_eq eL).mpr (Fin.ext (by decide))
  have he9 : eL.symm 9 = (1, (0, 0)) := (Equiv.symm_apply_eq eL).mpr (Fin.ext (by decide))
  have he18 : eL.symm 18 = (2, (0, 0)) := (Equiv.symm_apply_eq eL).mpr (Fin.ext (by decide))
  have hinner_eq (j₁ j₂ : Fin 27) :
      ⟪Matrix.frameCol mubNineDict j₁, Matrix.frameCol mubNineDict j₂⟫_ℂ =
        ⟪Matrix.frameCol (Matrix.stackMUB mubNine) (eL.symm j₁),
          Matrix.frameCol (Matrix.stackMUB mubNine) (eL.symm j₂)⟫_ℂ := by
    simp only [PiLp.inner_apply, mubNineDict, Matrix.frameCol_apply, Matrix.reindex_apply]
    exact Equiv.sum_comp eN.symm fun i ↦ inner ℂ (Matrix.stackMUB mubNine i (eL.symm j₁))
      (Matrix.stackMUB mubNine i (eL.symm j₂))
  have h12 : ⟪Matrix.frameCol mubNineDict 9, Matrix.frameCol mubNineDict 18⟫_ℂ = -1 / 3 := by
    rw [hinner_eq, he9, he18, Matrix.frameCol_stackMUB, Matrix.frameCol_stackMUB,
      PiLp.inner_apply, Fintype.sum_prod_type]
    have hsum1 : (∑ x : Fin 3, omega3 ^ (x.1 ^ 2)) = 1 + 2 * omega3 := by
      simp [Fin.sum_univ_three, omega3_pow_eval]; ring
    have hprod : (∑ x₁ : Fin 3, ∑ x₂ : Fin 3,
        inner ℂ (mubNine 1 (x₁, x₂) (0, 0)) (mubNine 2 (x₁, x₂) (0, 0))) = (9 : ℂ)⁻¹ *
          ((∑ x₁ : Fin 3, omega3 ^ (x₁.1 ^ 2)) * (∑ x₂ : Fin 3, omega3 ^ (x₂.1 ^ 2))) := by
      rw [Finset.sum_mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
      rw [RCLike.inner_apply', ← RCLike.star_def]; simp [mubNine, pow_add]; ring
    change (∑ x₁ : Fin 3, ∑ x₂ : Fin 3,
      inner ℂ (mubNine 1 (x₁, x₂) (0, 0)) (mubNine 2 (x₁, x₂) (0, 0))) = -1 / 3
    have hsq : (1 + 2 * omega3) * (1 + 2 * omega3) = -3 := by
      linear_combination 4 * one_add_omega3_add_sq
    rw [hprod, hsum1, hsq]; norm_num
  have h01 : ⟪Matrix.frameCol mubNineDict 0, Matrix.frameCol mubNineDict 9⟫_ℂ = 1 / 3 := by
    rw [hinner_eq, he0, he9, Matrix.frameCol_stackMUB, Matrix.frameCol_stackMUB,
      PiLp.inner_apply, Fintype.sum_prod_type]; simp [mubNine, Fin.sum_univ_three]
  have h02 : ⟪Matrix.frameCol mubNineDict 0, Matrix.frameCol mubNineDict 18⟫_ℂ = 1 / 3 := by
    rw [hinner_eq, he0, he18, Matrix.frameCol_stackMUB, Matrix.frameCol_stackMUB,
      PiLp.inner_apply, Fintype.sum_prod_type]; simp [mubNine, Fin.sum_univ_three]
  let P : SubblockPartition 2 27 := ⟨![10, 17], fun k ↦ by fin_cases k <;> simp, by decide⟩
  let α : Fin 2 → Fin 27 := ![9, 18]; let mTrue : Fin 2 → Fin 2 := ![0, 0]
  let y := sseCodeword mubNineDict α (bpsk ℂ ∘ mTrue)
  have hy_eq : y = Matrix.frameCol mubNineDict 9 + Matrix.frameCol mubNineDict 18 := by
    simp [y, sseCodeword_def, α, mTrue, bpsk_def, Fin.sum_univ_two]
  have hmetric0 : madMetric mubNineDict (bpsk ℂ) y 0 0 = 1 / 6 := by
    rw [madMetric_of_isPSKConstel mubNineDict isPSKConstel_bpsk, hy_eq]
    simp only [bpsk_def, Matrix.cons_val_zero, one_smul, inner_add_right, h01, h02]; norm_num
  have hmax : ∀ i : Fin 27, ∀ m : Fin 2, madMetric mubNineDict (bpsk ℂ) y i m ≤ 1 / 6 := by
    intro i m
    rw [madMetric_of_isPSKConstel mubNineDict isPSKConstel_bpsk, hy_eq, inner_smul_left,
      inner_add_right]
    have hA_col := (hasUnitNormCols_def mubNineDict).mp hA
    have hself (j : Fin 27) : ⟪Matrix.frameCol mubNineDict j, Matrix.frameCol mubNineDict j⟫_ℂ =
        1 := by rw [inner_self_eq_norm_sq_to_K, hA_col j]; norm_num
    by_cases hi9 : i = 9
    · subst hi9; rw [hself 9, h12]; fin_cases m <;> simp [bpsk_def] <;> norm_num
    · by_cases hi18 : i = 18
      · subst hi18
        have h21 : ⟪Matrix.frameCol mubNineDict 18, Matrix.frameCol mubNineDict 9⟫_ℂ =
            -1 / 3 := by
          rw [← inner_conj_symm, h12,
            show (-1 / 3 : ℂ) = (((-1 / 3 : ℝ) : ℂ)) by push_cast; ring, Complex.conj_ofReal]
        rw [h21, hself 18]; fin_cases m <;> simp [bpsk_def] <;> norm_num
      · have hle9 := Matrix.norm_inner_frameCol_le_colMutualCoherence mubNineDict hi9
        have hle18 := Matrix.norm_inner_frameCol_le_colMutualCoherence mubNineDict hi18
        rw [hA_col i, hA_col 9, hcoh, mul_one, mul_one] at hle9
        rw [hA_col i, hA_col 18, hcoh, mul_one, mul_one] at hle18
        have htri : RCLike.re (star (bpsk ℂ m) * (⟪Matrix.frameCol mubNineDict i,
            Matrix.frameCol mubNineDict 9⟫_ℂ + ⟪Matrix.frameCol mubNineDict i,
            Matrix.frameCol mubNineDict 18⟫_ℂ)) ≤ 2 / 3 := by
          refine (RCLike.re_le_norm _).trans ?_
          rw [norm_mul, norm_star, isPSKConstel_iff.mp isPSKConstel_bpsk m, one_mul]
          exact (norm_add_le _ _).trans (by linarith)
        rw [RCLike.star_def] at htri; linarith
  have hsel : selectBestPair (by omega) (by omega) mubNineDict (bpsk ℂ) y ∅ = (0, 0) :=
    selectBestPair_eq_of_max_lex (by omega) (by omega) mubNineDict (bpsk ℂ) y
      (Finset.notMem_empty 0) 0 (fun i _ m ↦ hmetric0 ▸ hmax i m)
      (fun i _ m _ ↦ by simp [pairRank_def])
  have hP_full : P.IsFull := by simp [SubblockPartition.isFull_def, P, Fin.sum_univ_two]
  have hα_inj : Function.Injective α :=
    fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp_all [α]
  have hα_val : P.IsValidSelection α := by
    rw [SubblockPartition.isValidSelection_def]
    intro k
    rw [SubblockPartition.blockCols_def]
    fin_cases k
    · refine Finset.mem_image.mpr ⟨⟨9, by decide⟩, Finset.mem_univ _, Fin.ext ?_⟩
      rw [SubblockPartition.blockCol_def]
      simp [P, SubblockPartition.blockStart_def, α]
    · refine Finset.mem_image.mpr ⟨⟨8, by decide⟩, Finset.mem_univ _, Fin.ext ?_⟩
      rw [SubblockPartition.blockCol_def]
      simp [P, SubblockPartition.blockStart_def, α]
  refine ⟨hA, hcoh, by rw [hrt9]; norm_num, by rw [hrt9]; norm_num, hP_full, hα_val, hα_inj,
    fun mode ↦ ?_⟩
  let st₀ : MadOutput 9 27 2 ℂ :=
    { vec := 0, codeword := WithLp.toLp 2 (mubNineDict.mulVec 0)
      residual := y - WithLp.toLp 2 (mubNineDict.mulVec 0), selectedCols := [], selectedSyms := []
      support := ∅, discarded := initDiscarded mode ∅ }
  have hst₀_res : st₀.residual = y := by simp [st₀]
  have hst₀_disc : st₀.discarded = ∅ := by simp [st₀]
  have hrun : madRun (by omega) (by omega) mode mubNineDict (bpsk ℂ) y 0 ∅ =
      madStep (by omega) (by omega) mode mubNineDict (bpsk ℂ)
        (madStep (by omega) (by omega) mode mubNineDict (bpsk ℂ) st₀) := by
    rw [madRun_def, Finset.card_empty, Nat.sub_zero, madLoop_succ, madLoop_succ, madLoop_zero]
  rw [hrun]; set st₁ := madStep (by omega) (by omega) mode mubNineDict (bpsk ℂ) st₀
  have h0_disc : (0 : Fin 27) ∈ st₁.discarded := by
    dsimp only [st₁]; rw [madStep_def, hst₀_res, hst₀_disc, hsel]
    exact mem_updateDiscarded_self mode ∅ 0
  have hp₂_ne0 : (selectBestPair (by omega) (by omega) mubNineDict (bpsk ℂ) st₁.residual
      st₁.discarded).1 ≠ 0 := by
    have hD : (Finset.univ.filter fun i : Fin 27 ↦ i ∉ st₁.discarded).Nonempty := by
      cases mode with
      | sfe =>
        refine ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        dsimp only [st₁]; rw [madStep_def]; simp only [updateDiscarded_def]
        rw [hst₀_res, hst₀_disc, hsel]; decide
      | sse P' =>
        let j₁ := P'.blockCol 1 ⟨0, P'.pos 1⟩
        have hj₁_blk : j₁ ∈ P'.blockCols 1 := by
          rw [SubblockPartition.blockCols_def]
          exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        have h0_blk : (0 : Fin 27) ∈ P'.blockCols 0 := by
          rw [SubblockPartition.blockCols_def, Finset.mem_image]
          exact ⟨⟨0, P'.pos 0⟩, Finset.mem_univ _, Fin.ext (by
            rw [SubblockPartition.blockCol_def, SubblockPartition.blockStart_def]; simp)⟩
        refine ⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hm ↦ ?_⟩⟩
        dsimp only [st₁] at hm; rw [madStep_def] at hm; simp only [updateDiscarded_def] at hm
        rw [hst₀_res, hst₀_disc, hsel] at hm
        rcases Finset.mem_union.mp hm with hm0 | hmblk
        · rcases Finset.mem_insert.mp hm0 with hj1eq | hm0
          exacts [Finset.disjoint_left.mp (P'.disjoint_blockCols (by decide)) h0_blk
            (hj1eq ▸ hj₁_blk), Finset.notMem_empty _ hm0]
        · rcases (Finset.mem_filter.mp hmblk).2 with ⟨k, h0k, hj₁k⟩
          have hk0 : k = 0 := by_contra fun hne ↦
            Finset.disjoint_left.mp (P'.disjoint_blockCols hne) h0k h0_blk
          exact Finset.disjoint_left.mp (P'.disjoint_blockCols (by decide))
            (hk0 ▸ hj₁k) hj₁_blk
    exact fun heq ↦ selectBestPair_fst_not_mem (by omega) (by omega) mubNineDict (bpsk ℂ)
      st₁.residual hD (heq ▸ h0_disc)
  have hvec0 : (madStep (by omega) (by omega) mode mubNineDict (bpsk ℂ) st₁).vec 0 = 1 := by
    rw [madStep_def]; dsimp only
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp₂_ne0.symm]
    dsimp only [st₁]; rw [madStep_def, hst₀_res, hst₀_disc, hsel]
    simp [st₀, bpsk_def]
  have hmem0 : (0 : Fin 27) ∈
      (madStep (by omega) (by omega) mode mubNineDict (bpsk ℂ) st₁).support := by
    rw [madStep_def]; refine Finset.mem_insert_of_mem ?_
    dsimp only [st₁]; rw [madStep_def, hst₀_res, hst₀_disc, hsel]
    exact Finset.mem_insert_self _ _
  have htrue0 : sparseVec α (bpsk ℂ ∘ mTrue) 0 = 0 :=
    sparseVec_eq_zero_of_not_mem_range α _ fun ⟨k, hk⟩ ↦ by fin_cases k <;> simp [α] at hk
  have hnot_img : (0 : Fin 27) ∉ Finset.univ.image α := fun hm ↦ by
    rcases Finset.mem_image.mp hm with ⟨k, _, hk⟩; fin_cases k <;> simp [α] at hk
  exact ⟨hvec0, fun hveq ↦ by rw [hveq, htrue0] at hvec0; norm_num at hvec0,
    hmem0, fun hseq ↦ hnot_img (hseq ▸ hmem0)⟩

end MUBCounterexample

/-! ### 4. Consolidated Suite of Verified Source Discrepancies (`arXiv:2303.13860v1`) -/

section VerifiedErrataSuite

/-- Summary bundle linking all four verified errata counterexamples from compiled
`bare_conf.tex` (`arXiv:2303.13860v1`):
1. `bare_conf.tex:796` (`sfeRecursive_literal_counterexample`): subproblem block length
   `L - b_0 - 1` rather than `L - b_0`.
2. `bare_conf.tex:821-831` (`gold_coh_gt_one_of_le_two`, `gold_four_gf16_counterexample`): Gold
   dictionary formula `t(n)/(2^n - 1)` requires `3 ≤ n` and `¬ 4 ∣ n`.
3. `bare_conf.tex:990` (`mub_threshold_literal_counterexample`): MUB recovery threshold is
   `K < (1 + √N) / 2` rather than `1 + √N / 2`.
4. `bare_conf.tex:1249` (`sfeBound2_literal_counterexample`): `\eqref{Bound2}` numerator is
   `L - m - (K - 1)` rather than `L - m - (L - 1)`. -/
theorem paper_verified_errata_suite.{u} :
    (let b := ((sfeRankEquiv 5 3).symm ⟨8, by decide⟩).1
      ∀ h42 : 2 < (5 - (b 0).1).choose 2,
        (((sfeRankEquiv (5 - (b 0).1) 2).symm ⟨2, h42⟩).1 0).1 + 1 ≠ (b 1).1) ∧
    ((1 : ℝ) < (InformationTheory.goldCorrBound 1 : ℝ) / (2 ^ 1 - 1 : ℕ)) ∧
    ((1 : ℝ) < (InformationTheory.goldCorrBound 2 : ℝ) / (2 ^ 2 - 1 : ℕ)) ∧
    (∀ (F : Type u) [Field F] [Fintype F] [Algebra (ZMod 2) F] [NeZero (Fintype.card F - 1)],
      Fintype.card F = 16 → ∀ {α : F}, IsPrimitiveRoot α (Fintype.card F - 1) →
      ∀ d ∈ Finset.Icc 1 14, Nat.Coprime d 15 →
        (InformationTheory.goldFamily α d).colMutualCoherence ≠
          (InformationTheory.goldCorrBound 4 : ℝ) / (2 ^ 4 - 1 : ℕ)) ∧
    (mubNineDict.colMutualCoherence = 1 / 3 ∧
      ∀ mode : DecodeMode 2 27,
        (madRun (by omega) (by omega) mode mubNineDict (bpsk ℂ)
          (sseCodeword mubNineDict ![9, 18] (bpsk ℂ ∘ ![0, 0])) 0 ∅).vec ≠
          sparseVec ![9, 18] (bpsk ℂ ∘ ![0, 0])) ∧
    (((10 - 8).choose 2 : ℝ) / (10 : ℕ).choose 2 <
      (((10 : ℝ) - 8 - (10 - 1)) / ((10 : ℝ) - (2 - 1))) ^ 2) :=
  ⟨fun h42 ↦ (sfeRecursive_literal_counterexample.2.2 h42 (by
      rw [sfeRecursive_literal_counterexample.1]; decide)).2.1,
    gold_coh_gt_one_of_le_two (by decide) (by decide),
    gold_coh_gt_one_of_le_two (by decide) (by decide),
    fun F _ _ _ _ hc α hα ↦ (gold_four_gf16_counterexample F hc hα).2.1,
    ⟨mub_threshold_literal_counterexample.2.1,
      fun mode ↦ (mub_threshold_literal_counterexample.2.2.2.2.2.2.2 mode).2.1⟩,
    sfeBound2_literal_counterexample.2.2.2.2.2⟩

end VerifiedErrataSuite

end Papers.arxiv_2303_13860

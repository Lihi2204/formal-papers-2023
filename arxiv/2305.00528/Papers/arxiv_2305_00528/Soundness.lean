module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fathima Zarin Faizal, Adway Girish, Manjesh
   Kumar Hanawal, Nikhil Karamchandani, "ICQ: A Quantization Scheme for Best-Arm Identification
   Over Bit-Constrained Channels", arXiv:2305.00528 (v1), https://arxiv.org/abs/2305.00528v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00528.Quantization

/-!
# Active-Set Retention, Stopping Rounds, and Best-Arm Identification Soundness

Formalizes active-set monotonicity and nonemptiness, high-probability retention of the unique
optimal arm across all communication rounds, stopping-round characterizations, and
fixed-confidence best-arm identification soundness of both `ICQ-SE` and unquantized `SE` from
`arXiv:2305.00528v1` (Section 5 and the Appendix).

## Main declarations

* `Papers.arxiv_2305_00528.icqActiveSet_nonempty`,
  `Papers.arxiv_2305_00528.seActiveSet_nonempty`: sample-path nonemptiness of active sets under
  positive confidence widths.
* `Papers.arxiv_2305_00528.bestArm_mem_icqActiveSet_of_notMem`,
  `Papers.arxiv_2305_00528.measureReal_bestArm_mem_icqActiveSet_ge`: deterministic and
  $\ge 1 - \delta$ high-probability retention of the optimal arm across all rounds.
* `Papers.arxiv_2305_00528.icqSE_isSoundBAIStrategy`,
  `Papers.arxiv_2305_00528.se_isSoundBAIStrategy`: fixed-confidence soundness of `ICQ-SE` and
  `SE`.

## Source correspondence

* `sections/analysis.tex` & `sections/appendix.tex`: optimal-arm retention in the
  active set and soundness of `SE` and `ICQ-SE`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2305_00528

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

universe u

section Soundness

variable {Ω : Type u} {K : ℕ}

/-- Strict positivity of $U'(i, \delta)$ for $K \ge 1$, $\sigma > 0$, $i \ge 1$, $b_m \ge 1$, and
$\delta \in (0, 1]$. -/
theorem agentConfWidth_pos {σ : ℝ} {batch : ℕ → ℕ} {i : ℕ} {δ : ℝ}
    (hK : 0 < K) (hσ : 0 < σ) (hi : 1 ≤ i) (hb : ∀ m, 1 ≤ m → 1 ≤ batch m)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    0 < agentConfWidth σ K batch i δ := by
  rw [agentConfWidth_def]
  have hn : 1 ≤ cumPulls batch i := hi.trans (le_cumPulls_of_pos hb i)
  have hn_pos : (0 : ℝ) < (cumPulls batch i : ℝ) := Nat.cast_pos.mpr hn
  have hlog : 0 < Real.log (4 * (K : ℝ) * (cumPulls batch i : ℝ) ^ 2 / δ) := by
    refine Real.log_pos ((one_lt_div hδ0).mpr ?_)
    have hK1 : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr hK
    have hn1 : (1 : ℝ) ≤ (cumPulls batch i : ℝ) := Nat.one_le_cast.mpr hn
    nlinarith
  exact mul_pos hσ (Real.sqrt_pos.mpr (by positivity))

/-- Non-negativity of $U(i, \delta)$ whenever $a \le b$ and $\sigma \ge 0$. -/
theorem learnerConfWidth_nonneg {a b : ℝ} (hab : a ≤ b) (B : ℕ) {σ : ℝ} (hσ : 0 ≤ σ)
    (K : ℕ) (batch : ℕ → ℕ) (i : ℕ) (δ : ℝ) :
    0 ≤ learnerConfWidth a b B σ K batch i δ := by
  induction i with
  | zero => simp [sub_nonneg.mpr hab]
  | succ i ih =>
    rw [learnerConfWidth_succ]
    have hag := agentConfWidth_nonneg hσ K batch (i + 1) δ
    positivity

/-- Strict positivity of $U(i, \delta)$ for $a \le b$, $K \ge 1$, $\sigma > 0$, $i \ge 1$,
$b_m \ge 1$, and $\delta \in (0, 1]$. -/
theorem learnerConfWidth_pos {a b : ℝ} (hab : a ≤ b) {B : ℕ} {σ : ℝ} {batch : ℕ → ℕ}
    {i : ℕ} {δ : ℝ} (hK : 0 < K) (hσ : 0 < σ) (hi : 1 ≤ i)
    (hb : ∀ m, 1 ≤ m → 1 ≤ batch m) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    0 < learnerConfWidth a b B σ K batch i δ := by
  rcases i with _ | k
  · omega
  · rw [learnerConfWidth_succ]
    have hag := agentConfWidth_pos hK hσ (Nat.le_add_left 1 k) hb hδ0 hδ1
    have hprev := learnerConfWidth_nonneg hab B hσ.le K batch k δ
    positivity

/-- Active arms in `ICQ-SE` shrink monotonically across consecutive rounds: $S_{i + 1} \subseteq
S_i$. -/
theorem icqActiveSet_subset_succ (reward : Fin K → ℕ → Ω → ℝ) (initGuess : Fin K → Ω → ℝ)
    (a b : ℝ) (B : ℕ) (σ : ℝ) (batch : ℕ → ℕ) (δ : ℝ) (i : ℕ) (ω : Ω) :
    icqActiveSet reward initGuess a b B σ batch δ (i + 1) ω ⊆
      icqActiveSet reward initGuess a b B σ batch δ i ω := by
  by_cases hcard : (icqActiveSet reward initGuess a b B σ batch δ i ω).card ≤ 1
  · rw [icqActiveSet_succ_of_card_le_one _ _ _ _ _ _ _ _ _ _ hcard]
  · exact fun m hm ↦ ((mem_icqActiveSet_succ_of_one_lt_card _ _ _ _ _ _ _ _ _ _
      (not_le.mp hcard) m).mp hm).1

/-- Round-indexed antitone monotonicity of `icqActiveSet`. -/
theorem icqActiveSet_antitone (reward : Fin K → ℕ → Ω → ℝ) (initGuess : Fin K → Ω → ℝ)
    (a b : ℝ) (B : ℕ) (σ : ℝ) (batch : ℕ → ℕ) (δ : ℝ) (ω : Ω) :
    Antitone (fun i ↦ icqActiveSet reward initGuess a b B σ batch δ i ω) :=
  antitone_nat_of_succ_le fun i ↦ icqActiveSet_subset_succ reward initGuess a b B σ batch δ i ω

/-- Active arms in unquantized `SE` shrink monotonically across consecutive rounds. -/
theorem seActiveSet_subset_succ (reward : Fin K → ℕ → Ω → ℝ)
    (σ : ℝ) (batch : ℕ → ℕ) (δ : ℝ) (i : ℕ) (ω : Ω) :
    seActiveSet reward σ batch δ (i + 1) ω ⊆ seActiveSet reward σ batch δ i ω := by
  by_cases hcard : (seActiveSet reward σ batch δ i ω).card ≤ 1
  · rw [seActiveSet_succ_of_card_le_one _ _ _ _ _ _ hcard]
  · exact fun m hm ↦
      ((mem_seActiveSet_succ_of_one_lt_card _ _ _ _ _ _ (not_le.mp hcard) m).mp hm).1

/-- Round-indexed antitone monotonicity of `seActiveSet`. -/
theorem seActiveSet_antitone (reward : Fin K → ℕ → Ω → ℝ)
    (σ : ℝ) (batch : ℕ → ℕ) (δ : ℝ) (ω : Ω) :
    Antitone (fun i ↦ seActiveSet reward σ batch δ i ω) :=
  antitone_nat_of_succ_le fun i ↦ seActiveSet_subset_succ reward σ batch δ i ω

/-- Whenever $K \ge 1$ and $U(i, \delta) > 0$ for all $i \ge 1$, `icqActiveSet` is nonempty on
every sample path and round. -/
theorem icqActiveSet_nonempty [NeZero K] (reward : Fin K → ℕ → Ω → ℝ) (initGuess : Fin K → Ω → ℝ)
    (a b : ℝ) (B : ℕ) (σ : ℝ) (batch : ℕ → ℕ) (δ : ℝ)
    (hU : ∀ i, 1 ≤ i → 0 < learnerConfWidth a b B σ K batch i δ) (i : ℕ) (ω : Ω) :
    (icqActiveSet reward initGuess a b B σ batch δ i ω).Nonempty := by
  induction i with
  | zero => exact ⟨0, by simp⟩
  | succ i ih =>
    by_cases hcard : (icqActiveSet reward initGuess a b B σ batch δ i ω).card ≤ 1
    · rwa [icqActiveSet_succ_of_card_le_one _ _ _ _ _ _ _ _ _ _ hcard]
    · obtain ⟨jStar, hjMem, hjMax⟩ := Finset.exists_max_image
        (icqActiveSet reward initGuess a b B σ batch δ i ω)
        (fun l ↦ icqDecodedMean reward initGuess a b B σ batch δ l (i + 1) ω) ih
      refine ⟨jStar, (mem_icqActiveSet_succ_of_one_lt_card _ _ _ _ _ _ _ _ _ _
        (not_le.mp hcard) jStar).mpr ⟨hjMem, fun l hl ↦ ?_⟩⟩
      simp only [icqLCB_apply, icqUCB_apply]
      linarith [hU (i + 1) (Nat.le_add_left 1 i), hjMax l hl]

/-- Whenever $K \ge 1$ and $U'(i, \delta) > 0$ for all $i \ge 1$, `seActiveSet` is nonempty on
every sample path and round. -/
theorem seActiveSet_nonempty [NeZero K] (reward : Fin K → ℕ → Ω → ℝ)
    (σ : ℝ) (batch : ℕ → ℕ) (δ : ℝ)
    (hU : ∀ i, 1 ≤ i → 0 < agentConfWidth σ K batch i δ) (i : ℕ) (ω : Ω) :
    (seActiveSet reward σ batch δ i ω).Nonempty := by
  induction i with
  | zero => exact ⟨0, by simp⟩
  | succ i ih =>
    by_cases hcard : (seActiveSet reward σ batch δ i ω).card ≤ 1
    · rwa [seActiveSet_succ_of_card_le_one _ _ _ _ _ _ hcard]
    · obtain ⟨jStar, hjMem, hjMax⟩ := Finset.exists_max_image
        (seActiveSet reward σ batch δ i ω) (fun l ↦ empiricalMean reward batch l (i + 1) ω) ih
      refine ⟨jStar, (mem_seActiveSet_succ_of_one_lt_card _ _ _ _ _ _
        (not_le.mp hcard) jStar).mpr ⟨hjMem, fun l hl ↦ ?_⟩⟩
      simp only [seLCB_apply, seUCB_apply]
      linarith [hU (i + 1) (Nat.le_add_left 1 i), hjMax l hl]

section ImplicitParams

variable {reward : Fin K → ℕ → Ω → ℝ} {initGuess : Fin K → Ω → ℝ} {μ : Fin K → ℝ}
  {a b : ℝ} {B : ℕ} {σ : ℝ} {batch : ℕ → ℕ} {δ : ℝ}

/-- Outside $\mathcal{E}$, the unique optimal arm `0` remains in `icqActiveSet` at every round. -/
theorem bestArm_mem_icqActiveSet_of_notMem [NeZero K] {ω : Ω}
    (hbest : ∀ j : Fin K, j ≠ 0 → μ j < μ 0)
    (hU : ∀ i, 1 ≤ i → 0 < learnerConfWidth a b B σ K batch i δ)
    (hω : ω ∉ icqBadEvent reward initGuess μ a b B σ batch δ) :
    ∀ i : ℕ, (0 : Fin K) ∈ icqActiveSet reward initGuess a b B σ batch δ i ω := by
  have hgood : ∀ (j : Fin K) {i : ℕ}, 1 ≤ i →
      |icqDecodedMean reward initGuess a b B σ batch δ j i ω - μ j| ≤
        learnerConfWidth a b B σ K batch i δ := fun j i hi ↦
    not_lt.mp fun hlt ↦ hω (mem_icqBadEvent_iff.mpr ⟨j, i, hi, hlt⟩)
  intro i; induction i with
  | zero => simp
  | succ i ih =>
    by_cases hcard : (icqActiveSet reward initGuess a b B σ batch δ i ω).card ≤ 1
    · rwa [icqActiveSet_succ_of_card_le_one _ _ _ _ _ _ _ _ _ _ hcard]
    · refine (mem_icqActiveSet_succ_of_one_lt_card _ _ _ _ _ _ _ _ _ _
        (not_le.mp hcard) 0).mpr ⟨ih, fun l _ ↦ ?_⟩
      simp only [icqLCB_apply, icqUCB_apply]
      by_cases hl0 : l = 0
      · subst hl0; linarith [hU (i + 1) (Nat.le_add_left 1 i)]
      · linarith [(abs_le.mp (hgood 0 (Nat.le_add_left 1 i))).1,
          (abs_le.mp (hgood l (Nat.le_add_left 1 i))).2, hbest l hl0]

/-- Outside `empiricalBadEvent`, the unique optimal arm `0` remains in `seActiveSet` at every
round. -/
theorem bestArm_mem_seActiveSet_of_notMem [NeZero K] {ω : Ω}
    (hbest : ∀ j : Fin K, j ≠ 0 → μ j < μ 0)
    (hU : ∀ i, 1 ≤ i → 0 < agentConfWidth σ K batch i δ)
    (hω : ω ∉ empiricalBadEvent reward μ σ batch δ) :
    ∀ i : ℕ, (0 : Fin K) ∈ seActiveSet reward σ batch δ i ω := by
  have hgood : ∀ (j : Fin K) {i : ℕ}, 1 ≤ i →
      |empiricalMean reward batch j i ω - μ j| ≤ agentConfWidth σ K batch i δ := fun j i hi ↦
    not_lt.mp fun hlt ↦ hω (mem_empiricalBadEvent_iff.mpr ⟨j, i, hi, hlt⟩)
  intro i; induction i with
  | zero => simp
  | succ i ih =>
    by_cases hcard : (seActiveSet reward σ batch δ i ω).card ≤ 1
    · rwa [seActiveSet_succ_of_card_le_one _ _ _ _ _ _ hcard]
    · refine (mem_seActiveSet_succ_of_one_lt_card _ _ _ _ _ _
        (not_le.mp hcard) 0).mpr ⟨ih, fun l _ ↦ ?_⟩
      simp only [seLCB_apply, seUCB_apply]
      by_cases hl0 : l = 0
      · subst hl0; linarith [hU (i + 1) (Nat.le_add_left 1 i)]
      · linarith [(abs_le.mp (hgood 0 (Nat.le_add_left 1 i))).1,
          (abs_le.mp (hgood l (Nat.le_add_left 1 i))).2, hbest l hl0]

private lemma sInf_posNat_ne_top_iff {p : ℕ → Prop} :
    sInf {n : ℕ∞ | ∃ i : ℕ, 1 ≤ i ∧ p i ∧ n = (i : ℕ∞)} ≠ ⊤ ↔ ∃ i : ℕ, 1 ≤ i ∧ p i := by
  refine ⟨fun hne ↦ ?_, fun ⟨i, hi, hpi⟩ ↦
    ne_top_of_le_ne_top (ENat.natCast_ne_top i) (sInf_le ⟨i, hi, hpi, rfl⟩)⟩
  by_contra h
  have hempty : {n : ℕ∞ | ∃ i : ℕ, 1 ≤ i ∧ p i ∧ n = (i : ℕ∞)} = ∅ := by
    ext n; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact fun ⟨i, hi, hpi, _⟩ ↦ h ⟨i, hi, hpi⟩
  exact hne (by simp [hempty])

private lemma sInf_posNat_toNat_spec {p : ℕ → Prop}
    (hne : sInf {n : ℕ∞ | ∃ i : ℕ, 1 ≤ i ∧ p i ∧ n = (i : ℕ∞)} ≠ ⊤) :
    let r := (sInf {n : ℕ∞ | ∃ i : ℕ, 1 ≤ i ∧ p i ∧ n = (i : ℕ∞)}).toNat
    1 ≤ r ∧ p r ∧ ∀ j : ℕ, 1 ≤ j → j < r → ¬ p j := by
  classical
  have hex : ∃ i : ℕ, 1 ≤ i ∧ p i := sInf_posNat_ne_top_iff.mp hne
  let i₀ := Nat.find hex
  have hi₀ : 1 ≤ i₀ ∧ p i₀ := Nat.find_spec hex
  have heq : sInf {n : ℕ∞ | ∃ i : ℕ, 1 ≤ i ∧ p i ∧ n = (i : ℕ∞)} = (i₀ : ℕ∞) := by
    refine le_antisymm (sInf_le ⟨i₀, hi₀.1, hi₀.2, rfl⟩) (le_sInf fun n hn ↦ ?_)
    rcases hn with ⟨i, hi, hpi, rfl⟩
    exact Nat.cast_le.mpr (Nat.find_min' hex ⟨hi, hpi⟩)
  dsimp only; rw [heq, ENat.toNat_natCast]
  exact ⟨hi₀.1, hi₀.2, fun j hj1 hjlt hjp ↦ Nat.find_min hex hjlt ⟨hj1, hjp⟩⟩

/-- Upper bound on `icqStopRound` whenever $|S_i| \le 1$ at round $i \ge 1$. -/
theorem icqStopRound_le_of_card_le_one {i : ℕ} {ω : Ω} (hi : 1 ≤ i)
    (hcard : (icqActiveSet reward initGuess a b B σ batch δ i ω).card ≤ 1) :
    icqStopRound reward initGuess a b B σ batch δ ω ≤ (i : ℕ∞) := by
  rw [icqStopRound_def]; exact sInf_le ⟨i, hi, hcard, rfl⟩

/-- `ICQ-SE` terminates in finitely many rounds if and only if $|S_i| \le 1$ for some $i \ge 1$. -/
theorem icqStopRound_ne_top_iff {ω : Ω} :
    icqStopRound reward initGuess a b B σ batch δ ω ≠ ⊤ ↔
      ∃ i : ℕ, 1 ≤ i ∧ (icqActiveSet reward initGuess a b B σ batch δ i ω).card ≤ 1 := by
  rw [icqStopRound_def]; exact sInf_posNat_ne_top_iff

/-- When `ICQ-SE` terminates, the stopping round satisfies $\tau_{r, \delta} \ge 1$. -/
theorem one_le_toNat_icqStopRound {ω : Ω}
    (hR : icqStopRound reward initGuess a b B σ batch δ ω ≠ ⊤) :
    1 ≤ (icqStopRound reward initGuess a b B σ batch δ ω).toNat := by
  rw [icqStopRound_def] at hR ⊢; exact (sInf_posNat_toNat_spec hR).1

/-- When `ICQ-SE` terminates, the active set at the stopping round has cardinality at most $1$. -/
theorem card_icqActiveSet_toNat_icqStopRound_le_one {ω : Ω}
    (hR : icqStopRound reward initGuess a b B σ batch δ ω ≠ ⊤) :
    (icqActiveSet reward initGuess a b B σ batch δ
      (icqStopRound reward initGuess a b B σ batch δ ω).toNat ω).card ≤ 1 := by
  rw [icqStopRound_def] at hR ⊢; exact (sInf_posNat_toNat_spec hR).2.1

/-- Prior to the `ICQ-SE` stopping round, every round $1 \le j < \tau_{r, \delta}$ has more than
one active arm. -/
theorem one_lt_card_icqActiveSet_of_lt_toNat_icqStopRound {j : ℕ} {ω : Ω}
    (hR : icqStopRound reward initGuess a b B σ batch δ ω ≠ ⊤)
    (hj1 : 1 ≤ j) (hjlt : j < (icqStopRound reward initGuess a b B σ batch δ ω).toNat) :
    1 < (icqActiveSet reward initGuess a b B σ batch δ j ω).card := by
  rw [icqStopRound_def] at hR hjlt
  exact not_le.mp ((sInf_posNat_toNat_spec hR).2.2 j hj1 hjlt)

@[simp]
lemma icqSampleComplexity_eq_top_iff {ω : Ω} :
    icqSampleComplexity reward initGuess a b B σ batch δ ω = ⊤ ↔
      icqStopRound reward initGuess a b B σ batch δ ω = ⊤ := by
  rw [icqSampleComplexity_def]; dsimp only
  by_cases h : icqStopRound reward initGuess a b B σ batch δ ω = ⊤
  · simp [h]
  · simp only [h, ↓reduceIte]; exact iff_of_false (ENat.natCast_ne_top _) not_false

lemma icqSampleComplexity_ne_top_iff {ω : Ω} :
    icqSampleComplexity reward initGuess a b B σ batch δ ω ≠ ⊤ ↔
      icqStopRound reward initGuess a b B σ batch δ ω ≠ ⊤ :=
  not_congr icqSampleComplexity_eq_top_iff

/-- Upper bound on `seStopRound` whenever the `SE` active set has size at most $1$ at round
$i \ge 1$. -/
theorem seStopRound_le_of_card_le_one {i : ℕ} {ω : Ω} (hi : 1 ≤ i)
    (hcard : (seActiveSet reward σ batch δ i ω).card ≤ 1) :
    seStopRound reward σ batch δ ω ≤ (i : ℕ∞) := by
  rw [seStopRound_def]; exact sInf_le ⟨i, hi, hcard, rfl⟩

/-- Unquantized `SE` terminates in finitely many rounds if and only if its active set has size at
most $1$ at some round $i \ge 1$. -/
theorem seStopRound_ne_top_iff {ω : Ω} :
    seStopRound reward σ batch δ ω ≠ ⊤ ↔
      ∃ i : ℕ, 1 ≤ i ∧ (seActiveSet reward σ batch δ i ω).card ≤ 1 := by
  rw [seStopRound_def]; exact sInf_posNat_ne_top_iff

/-- When unquantized `SE` terminates, its stopping round is at least $1$. -/
theorem one_le_toNat_seStopRound {ω : Ω} (hR : seStopRound reward σ batch δ ω ≠ ⊤) :
    1 ≤ (seStopRound reward σ batch δ ω).toNat := by
  rw [seStopRound_def] at hR ⊢; exact (sInf_posNat_toNat_spec hR).1

/-- When unquantized `SE` terminates, its active set at the stopping round has cardinality at most
$1$. -/
theorem card_seActiveSet_toNat_seStopRound_le_one {ω : Ω}
    (hR : seStopRound reward σ batch δ ω ≠ ⊤) :
    (seActiveSet reward σ batch δ (seStopRound reward σ batch δ ω).toNat ω).card ≤ 1 := by
  rw [seStopRound_def] at hR ⊢; exact (sInf_posNat_toNat_spec hR).2.1

/-- Prior to the `SE` stopping round, every round $1 \le j < \tau_{r, \delta}^{\mathrm{SE}}$ has
more than one active arm. -/
theorem one_lt_card_seActiveSet_of_lt_toNat_seStopRound {j : ℕ} {ω : Ω}
    (hR : seStopRound reward σ batch δ ω ≠ ⊤)
    (hj1 : 1 ≤ j) (hjlt : j < (seStopRound reward σ batch δ ω).toNat) :
    1 < (seActiveSet reward σ batch δ j ω).card := by
  rw [seStopRound_def] at hR hjlt
  exact not_le.mp ((sInf_posNat_toNat_spec hR).2.2 j hj1 hjlt)

@[simp]
lemma seSampleComplexity_eq_top_iff {ω : Ω} :
    seSampleComplexity reward σ batch δ ω = ⊤ ↔ seStopRound reward σ batch δ ω = ⊤ := by
  rw [seSampleComplexity_def]; dsimp only
  by_cases h : seStopRound reward σ batch δ ω = ⊤
  · simp [h]
  · simp only [h, ↓reduceIte]; exact iff_of_false (ENat.natCast_ne_top _) not_false

lemma seSampleComplexity_ne_top_iff {ω : Ω} :
    seSampleComplexity reward σ batch δ ω ≠ ⊤ ↔ seStopRound reward σ batch δ ω ≠ ⊤ :=
  not_congr seSampleComplexity_eq_top_iff

end ImplicitParams

/-- With probability at least $1 - \delta$, the unique optimal arm `0` remains in the `ICQ-SE`
active set $S_i$ across all rounds $i \ge 0$. -/
theorem measureReal_bestArm_mem_icqActiveSet_ge [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [NeZero K] {a b σ : ℝ}
    (M : StochasticBandit Ω P K a b σ) (hσ : 0 < σ)
    {initGuess : Fin K → Ω → ℝ} (hinit : ∀ j ω, initGuess j ω ∈ Set.Icc a b)
    (B : ℕ) {batch : ℕ → ℕ} (hb : ∀ m, 1 ≤ m → 1 ≤ batch m)
    (hbest : ∀ j : Fin K, j ≠ 0 → M.armMean j < M.armMean 0)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ P.real {ω | ∀ i : ℕ,
      (0 : Fin K) ∈ icqActiveSet M.reward initGuess a b B σ batch δ i ω} := by
  have hU : ∀ i, 1 ≤ i → 0 < learnerConfWidth a b B σ K batch i δ :=
    fun i hi ↦ learnerConfWidth_pos (M.lower_le_upper 0) (NeZero.pos K) hσ hi hb hδ0 hδ1
  let E := empiricalBadEvent M.reward M.armMean σ batch δ
  have hcompl : P.real Eᶜ = 1 - P.real E :=
    probReal_compl_eq_one_sub (measurableSet_empiricalBadEvent M.measurable_reward _ _ _ _)
  have hmono : P.real Eᶜ ≤ P.real {ω | ∀ i : ℕ,
      (0 : Fin K) ∈ icqActiveSet M.reward initGuess a b B σ batch δ i ω} :=
    measureReal_mono fun _ hω ↦ bestArm_mem_icqActiveSet_of_notMem hbest hU
      fun h ↦ hω (icqBadEvent_subset_empiricalBadEvent M hinit B batch δ h)
  linarith [measureReal_empiricalBadEvent_le M hσ.le hb hδ0]

/-- With probability at least $1 - \delta$, the unique optimal arm `0` remains in the unquantized
`SE` active set across all rounds $i \ge 0$. -/
theorem measureReal_bestArm_mem_seActiveSet_ge [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [NeZero K] {a b σ : ℝ}
    (M : StochasticBandit Ω P K a b σ) (hσ : 0 < σ)
    {batch : ℕ → ℕ} (hb : ∀ m, 1 ≤ m → 1 ≤ batch m)
    (hbest : ∀ j : Fin K, j ≠ 0 → M.armMean j < M.armMean 0)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ P.real {ω | ∀ i : ℕ, (0 : Fin K) ∈ seActiveSet M.reward σ batch δ i ω} := by
  have hU : ∀ i, 1 ≤ i → 0 < agentConfWidth σ K batch i δ :=
    fun i hi ↦ agentConfWidth_pos (NeZero.pos K) hσ hi hb hδ0 hδ1
  let E := empiricalBadEvent M.reward M.armMean σ batch δ
  have hcompl : P.real Eᶜ = 1 - P.real E :=
    probReal_compl_eq_one_sub (measurableSet_empiricalBadEvent M.measurable_reward _ _ _ _)
  have hmono : P.real Eᶜ ≤ P.real {ω | ∀ i : ℕ,
      (0 : Fin K) ∈ seActiveSet M.reward σ batch δ i ω} :=
    measureReal_mono fun _ hω ↦ bestArm_mem_seActiveSet_of_notMem hbest hU hω
  linarith [measureReal_empiricalBadEvent_le M hσ.le hb hδ0]

/-- Fixed-confidence best-arm identification soundness of `ICQ-SE`: for every $\delta > 0$, the
probability that `ICQ-SE` terminates in finitely many samples and recommends a suboptimal arm is at
most $\delta$. -/
theorem icqSE_isSoundBAIStrategy [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [NeZero K] {a b σ : ℝ}
    (M : StochasticBandit Ω P K a b σ) (hσ : 0 < σ)
    {initGuess : Fin K → Ω → ℝ} (hinit : ∀ j ω, initGuess j ω ∈ Set.Icc a b)
    (B : ℕ) {batch : ℕ → ℕ} (hb : ∀ m, 1 ≤ m → 1 ≤ batch m)
    (hbest : ∀ j : Fin K, j ≠ 0 → M.armMean j < M.armMean 0) {δ : ℝ} (hδ : 0 < δ) :
    IsSoundBAIStrategy P
      (icqSampleComplexity M.reward initGuess a b B σ batch δ)
      (icqRecommendedArm M.reward initGuess a b B σ batch δ) δ := by
  rw [isSoundBAIStrategy_iff]
  by_cases hδ1 : 1 < δ
  · exact (measureReal_mono (Set.subset_univ _)).trans (by simp [hδ1.le])
  · push Not at hδ1
    have hU : ∀ i, 1 ≤ i → 0 < learnerConfWidth a b B σ K batch i δ :=
      fun i hi ↦ learnerConfWidth_pos (M.lower_le_upper 0) (NeZero.pos K) hσ hi hb hδ hδ1
    have hincl : {ω | icqSampleComplexity M.reward initGuess a b B σ batch δ ω ≠ ⊤ ∧
          icqRecommendedArm M.reward initGuess a b B σ batch δ ω ≠ 0} ⊆
        empiricalBadEvent M.reward M.armMean σ batch δ := fun ω ⟨hτ, hJ⟩ ↦ by
      by_contra hω
      have hR := icqSampleComplexity_ne_top_iff.mp hτ
      let S := icqActiveSet M.reward initGuess a b B σ batch δ
        (icqStopRound M.reward initGuess a b B σ batch δ ω).toNat ω
      have h0 : (0 : Fin K) ∈ S := bestArm_mem_icqActiveSet_of_notMem hbest hU
        (fun h ↦ hω (icqBadEvent_subset_empiricalBadEvent M hinit B batch δ h)) _
      have hne : S.Nonempty := ⟨0, h0⟩
      have hmin : S.min' hne = 0 := Finset.card_le_one.mp
        (card_icqActiveSet_toNat_icqStopRound_le_one hR) (S.min' hne) (S.min'_mem hne) 0 h0
      rw [icqRecommendedArm_def] at hJ; exact hJ (by simp [hR, S, hne, hmin])
    exact (measureReal_mono hincl).trans (measureReal_empiricalBadEvent_le M hσ.le hb hδ)

/-- Fixed-confidence best-arm identification soundness of unquantized batched `SE`: for every
$\delta > 0$, the probability that `SE` terminates in finitely many samples and recommends a
suboptimal arm is at most $\delta$. -/
theorem se_isSoundBAIStrategy [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [NeZero K] {a b σ : ℝ}
    (M : StochasticBandit Ω P K a b σ) (hσ : 0 < σ)
    {batch : ℕ → ℕ} (hb : ∀ m, 1 ≤ m → 1 ≤ batch m)
    (hbest : ∀ j : Fin K, j ≠ 0 → M.armMean j < M.armMean 0) {δ : ℝ} (hδ : 0 < δ) :
    IsSoundBAIStrategy P
      (seSampleComplexity M.reward σ batch δ)
      (seRecommendedArm M.reward σ batch δ) δ := by
  rw [isSoundBAIStrategy_iff]
  by_cases hδ1 : 1 < δ
  · exact (measureReal_mono (Set.subset_univ _)).trans (by simp [hδ1.le])
  · push Not at hδ1
    have hU : ∀ i, 1 ≤ i → 0 < agentConfWidth σ K batch i δ :=
      fun i hi ↦ agentConfWidth_pos (NeZero.pos K) hσ hi hb hδ hδ1
    have hincl : {ω | seSampleComplexity M.reward σ batch δ ω ≠ ⊤ ∧
          seRecommendedArm M.reward σ batch δ ω ≠ 0} ⊆
        empiricalBadEvent M.reward M.armMean σ batch δ := fun ω ⟨hτ, hJ⟩ ↦ by
      by_contra hω
      have hR := seSampleComplexity_ne_top_iff.mp hτ
      let S := seActiveSet M.reward σ batch δ (seStopRound M.reward σ batch δ ω).toNat ω
      have h0 : (0 : Fin K) ∈ S := bestArm_mem_seActiveSet_of_notMem hbest hU hω _
      have hne : S.Nonempty := ⟨0, h0⟩
      have hmin : S.min' hne = 0 := Finset.card_le_one.mp
        (card_seActiveSet_toNat_seStopRound_le_one hR) (S.min' hne) (S.min'_mem hne) 0 h0
      rw [seRecommendedArm_def] at hJ; exact hJ (by simp [hR, S, hne, hmin])
    exact (measureReal_mono hincl).trans (measureReal_empiricalBadEvent_le M hσ.le hb hδ)

end Soundness

end Papers.arxiv_2305_00528

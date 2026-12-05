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

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2305_00528.Soundness
public import Papers.arxiv_2305_00528.WidthBounds

/-!
# Sample, Round, and Bit Complexity of SE and ICQ-SE

Establishes suboptimal-arm elimination thresholds outside the learner and agent bad events,
deterministic stopping-round, sample-complexity, and bit-complexity accounting via per-arm
elimination rounds, and both explicit finite-confidence and asymptotic $\delta \to 0^+$
big-$\mathcal{O}$ guarantees for unquantized batched `SE` (Theorem 1) and quantized `ICQ-SE`
(Theorem 6) from `arXiv:2305.00528v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2305_00528.notMem_icqActiveSet_of_four_mul_width_le_gap`,
  `Papers.arxiv_2305_00528.notMem_seActiveSet_of_four_mul_width_le_gap`: suboptimal-arm
  elimination once $4 U(i, \delta) \le \mu_0 - \mu_j$ or $4 U'(i, \delta) \le \mu_0 - \mu_j$.
* `Papers.arxiv_2305_00528.icq_complexity_le_of_elimRounds`,
  `Papers.arxiv_2305_00528.se_complexity_le_of_elimRounds`: deterministic round, sample, and bit
  bounds from per-arm elimination rounds.
* `Papers.arxiv_2305_00528.seSampleBench`, `Papers.arxiv_2305_00528.seSampleUpperBound`,
  `Papers.arxiv_2305_00528.icqSampleBench`, `Papers.arxiv_2305_00528.icqRoundBench`,
  `Papers.arxiv_2305_00528.icqBitBench`, `Papers.arxiv_2305_00528.icqSampleUpperBound`,
  `Papers.arxiv_2305_00528.icqRoundUpperBound`, `Papers.arxiv_2305_00528.icqBitUpperBound`:
  benchmark and finite-$\delta$ upper-bound complexity functionals.
* `Papers.arxiv_2305_00528.se_terminates_and_sampleComplexity_le`,
  `Papers.arxiv_2305_00528.se_sampleComplexity_isBigO`: Theorem 1 (`SE` sample complexity).
* `Papers.arxiv_2305_00528.icqSE_terminates_and_complexity_le`,
  `Papers.arxiv_2305_00528.icqSE_terminates_and_complexity_le_of_hoeffding`,
  `Papers.arxiv_2305_00528.icqSE_complexity_isBigO`: Theorem 6 (`ICQ-SE` complexity).

## Source correspondence

* `sections/analysis.tex` &
  `sections/appendix.tex` (lines 125--174, `\eqref{eqn: event_arm_kicked}`): suboptimal-arm
  removal criterion $\Delta_j \ge 4 U(i, \delta)$ and sample/round/bit complexity bounds.

## Formalization Notes

`sections/analysis.tex:6,93,97,101` and `sections/appendix.tex:172` print `\sqrt{4K\delta}` inside
the logarithm where $b - \ln a$ with $b = \ln(4K / \delta) / 2$
(`sections/appendix.tex:156,166,171`) gives $\sqrt{4K / \delta}$; see
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2305_00528

open Asymptotics MeasureTheory ProbabilityTheory

universe u

/-! ### Suboptimal-arm elimination and deterministic complexity accounting -/

section Elimination

variable {Ω : Type u} {K : ℕ} {reward : Fin K → ℕ → Ω → ℝ} {initGuess : Fin K → Ω → ℝ}
  {μ : Fin K → ℝ} {a b : ℝ} {B : ℕ} {σ : ℝ} {batch : ℕ → ℕ} {δ : ℝ}

/-- Outside `icqBadEvent`, any suboptimal arm `j ≠ 0` is absent from `icqActiveSet` at round
`i ≥ 1` whenever $4 U(i, \delta) \le \mu_0 - \mu_j$. -/
theorem notMem_icqActiveSet_of_four_mul_width_le_gap [NeZero K] {j : Fin K} {i : ℕ} {ω : Ω}
    (hbest : ∀ l : Fin K, l ≠ 0 → μ l < μ 0)
    (hU : ∀ r, 1 ≤ r → 0 < learnerConfWidth a b B σ K batch r δ)
    (hω : ω ∉ icqBadEvent reward initGuess μ a b B σ batch δ)
    (hj : j ≠ 0) (hi : 1 ≤ i)
    (hgap : 4 * learnerConfWidth a b B σ K batch i δ ≤ μ 0 - μ j) :
    j ∉ icqActiveSet reward initGuess a b B σ batch δ i ω := by
  rcases i with _ | m
  · omega
  · have h0 := bestArm_mem_icqActiveSet_of_notMem hbest hU hω m
    by_cases hcard : (icqActiveSet reward initGuess a b B σ batch δ m ω).card ≤ 1
    · rw [icqActiveSet_succ_of_card_le_one _ _ _ _ _ _ _ _ _ _ hcard]
      exact fun hj_mem ↦ hj (Finset.card_le_one.mp hcard j hj_mem 0 h0)
    · intro hj_mem
      have hlt := ((mem_icqActiveSet_succ_of_one_lt_card _ _ _ _ _ _ _ _ _ _
        (not_le.mp hcard) j).mp hj_mem).2 0 h0
      have hgood : ∀ l : Fin K, |icqDecodedMean reward initGuess a b B σ batch δ l (m + 1) ω -
          μ l| ≤ learnerConfWidth a b B σ K batch (m + 1) δ := fun l ↦
        not_lt.mp fun h ↦ hω (mem_icqBadEvent_iff.mpr ⟨l, m + 1, Nat.le_add_left 1 m, h⟩)
      simp only [icqLCB_apply, icqUCB_apply] at hlt
      linarith [(abs_le.mp (hgood 0)).1, (abs_le.mp (hgood j)).2]

/-- Outside `empiricalBadEvent`, any suboptimal arm `j ≠ 0` is absent from `seActiveSet` at round
`i ≥ 1` whenever $4 U'(i, \delta) \le \mu_0 - \mu_j$. -/
theorem notMem_seActiveSet_of_four_mul_width_le_gap [NeZero K] {j : Fin K} {i : ℕ} {ω : Ω}
    (hbest : ∀ l : Fin K, l ≠ 0 → μ l < μ 0)
    (hU : ∀ r, 1 ≤ r → 0 < agentConfWidth σ K batch r δ)
    (hω : ω ∉ empiricalBadEvent reward μ σ batch δ)
    (hj : j ≠ 0) (hi : 1 ≤ i)
    (hgap : 4 * agentConfWidth σ K batch i δ ≤ μ 0 - μ j) :
    j ∉ seActiveSet reward σ batch δ i ω := by
  rcases i with _ | m
  · omega
  · have h0 := bestArm_mem_seActiveSet_of_notMem hbest hU hω m
    by_cases hcard : (seActiveSet reward σ batch δ m ω).card ≤ 1
    · rw [seActiveSet_succ_of_card_le_one _ _ _ _ _ _ hcard]
      exact fun hj_mem ↦ hj (Finset.card_le_one.mp hcard j hj_mem 0 h0)
    · intro hj_mem
      have hlt := ((mem_seActiveSet_succ_of_one_lt_card _ _ _ _ _ _
        (not_le.mp hcard) j).mp hj_mem).2 0 h0
      have hgood : ∀ l : Fin K, |empiricalMean reward batch l (m + 1) ω - μ l| ≤
          agentConfWidth σ K batch (m + 1) δ := fun l ↦
        not_lt.mp fun h ↦ hω (mem_empiricalBadEvent_iff.mpr ⟨l, m + 1, Nat.le_add_left 1 m, h⟩)
      simp only [seLCB_apply, seUCB_apply] at hlt
      linarith [(abs_le.mp (hgood 0)).1, (abs_le.mp (hgood j)).2]

private lemma activeSet_elim_accounting [NeZero K] {S : ℕ → Finset (Fin K)}
    (hK : 2 ≤ K) (hanti : Antitone S) (h0 : ∀ r : ℕ, (0 : Fin K) ∈ S r) {elimRound : Fin K → ℕ}
    (helim : ∀ j : Fin K, j ≠ 0 → 1 ≤ elimRound j ∧ j ∉ S (elimRound j)) :
    let R := sInf {n : ℕ∞ | ∃ i : ℕ, 1 ≤ i ∧ (S i).card ≤ 1 ∧ n = (i : ℕ∞)}
    R ≠ ⊤ ∧ (if R = ⊤ then (0 : Fin K) else if hne : (S R.toNat).Nonempty
        then (S R.toNat).min' hne else 0) = 0 ∧
      R.toNat ≤ ∑ j ∈ Finset.univ.erase (0 : Fin K), elimRound j ∧
      ∀ w : ℕ → ℕ, ∑ r ∈ Finset.Icc 1 R.toNat, (S (r - 1)).card * w r ≤
        2 * ∑ j ∈ Finset.univ.erase (0 : Fin K), ∑ r ∈ Finset.Icc 1 (elimRound j), w r := by
  intro R
  let j₁ : Fin K := ⟨1, hK⟩
  have hj₁_ne : j₁ ≠ 0 := by intro h; have hv := congr_arg Fin.val h; simp [j₁] at hv
  have hne : (Finset.univ.erase (0 : Fin K)).Nonempty :=
    ⟨j₁, Finset.mem_erase.mpr ⟨hj₁_ne, Finset.mem_univ j₁⟩⟩
  let iMax := (Finset.univ.erase (0 : Fin K)).sup' hne elimRound
  obtain ⟨jStar, hjStar_mem, hjStar_eq⟩ := Finset.exists_mem_eq_sup' hne elimRound
  have hiMax_ge : 1 ≤ iMax := (helim j₁ hj₁_ne).1.trans
    (Finset.le_sup' elimRound (Finset.mem_erase.mpr ⟨hj₁_ne, Finset.mem_univ j₁⟩))
  have hsub : S iMax ⊆ {0} := fun j hj_mem ↦ by
    by_contra hj0; rw [Finset.mem_singleton] at hj0
    exact (helim j hj0).2 (hanti
      (Finset.le_sup' elimRound (Finset.mem_erase.mpr ⟨hj0, Finset.mem_univ j⟩)) hj_mem)
  have hcard_iMax : (S iMax).card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
  have hR_le_nat : R ≤ (iMax : ℕ∞) := sInf_le ⟨iMax, hiMax_ge, hcard_iMax, rfl⟩
  have hR : R ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top iMax) hR_le_nat
  have hR_le : R.toNat ≤ iMax := ENat.toNat_le_of_le_natCast hR_le_nat
  have hiMax_le : iMax ≤ ∑ j ∈ Finset.univ.erase (0 : Fin K), elimRound j := by
    rw [show iMax = elimRound jStar from hjStar_eq]
    exact Finset.single_le_sum (f := elimRound) (fun _ _ ↦ Nat.zero_le _) hjStar_mem
  have hcard_R : (S R.toNat).card ≤ 1 := by
    classical
    have hex : ∃ i : ℕ, 1 ≤ i ∧ (S i).card ≤ 1 := ⟨iMax, hiMax_ge, hcard_iMax⟩
    have heq : R = (Nat.find hex : ℕ∞) := le_antisymm
      (sInf_le ⟨_, (Nat.find_spec hex).1, (Nat.find_spec hex).2, rfl⟩)
      (le_sInf fun _ ⟨i, hi, hc, hni⟩ ↦ hni ▸ Nat.cast_le.mpr (Nat.find_min' hex ⟨hi, hc⟩))
    rw [heq, ENat.toNat_natCast]; exact (Nat.find_spec hex).2
  have hneR : (S R.toNat).Nonempty := ⟨0, h0 R.toNat⟩
  have hmin : (S R.toNat).min' hneR = 0 :=
    Finset.card_le_one.mp hcard_R _ ((S R.toNat).min'_mem hneR) 0 (h0 R.toNat)
  refine ⟨hR, by simp [hR, hneR, hmin], hR_le.trans hiMax_le, fun w ↦ ?_⟩
  have hrow : ∀ r : ℕ, (S (r - 1)).card * w r =
      ∑ j : Fin K, if j ∈ S (r - 1) then w r else 0 := fun r ↦ by
    rw [← Finset.sum_filter, show (Finset.univ : Finset (Fin K)).filter
        (fun j ↦ j ∈ S (r - 1)) = S (r - 1) by ext j; simp, Finset.sum_const, smul_eq_mul]
  simp_rw [hrow]; rw [Finset.sum_comm, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ 0)]
  have h0_bound : (∑ r ∈ Finset.Icc 1 R.toNat, if (0 : Fin K) ∈ S (r - 1) then w r else 0) ≤
      ∑ j ∈ Finset.univ.erase (0 : Fin K), ∑ r ∈ Finset.Icc 1 (elimRound j), w r :=
    ((Finset.sum_le_sum (g := w) fun r _ ↦ by split_ifs <;> omega).trans
      (Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right hR_le))).trans <| by
      rw [show iMax = elimRound jStar from hjStar_eq]
      exact Finset.single_le_sum (f := fun j ↦ ∑ r ∈ Finset.Icc 1 (elimRound j), w r)
        (fun _ _ ↦ Nat.zero_le _) hjStar_mem
  have hrest_bound : (∑ j ∈ Finset.univ.erase (0 : Fin K),
        ∑ r ∈ Finset.Icc 1 R.toNat, if j ∈ S (r - 1) then w r else 0) ≤
      ∑ j ∈ Finset.univ.erase (0 : Fin K), ∑ r ∈ Finset.Icc 1 (elimRound j), w r := by
    refine Finset.sum_le_sum fun j hj_mem ↦ ?_
    have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj_mem).1
    rw [← Finset.sum_filter]; refine Finset.sum_le_sum_of_subset fun r hr ↦ ?_
    obtain ⟨hr_Icc, hj_in⟩ := Finset.mem_filter.mp hr
    refine Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hr_Icc).1, ?_⟩
    by_contra hgt; exact (helim j hj0).2 (hanti (by omega : elimRound j ≤ r - 1) hj_in)
  omega

/-- Deterministic round, sample, and bit complexity bounds for `ICQ-SE` from per-arm elimination
rounds: when $K \ge 2$, arm `0` stays in `icqActiveSet` at every round, and each suboptimal arm
`j ≠ 0` is absent at round `elimRound j ≥ 1`, `ICQ-SE` terminates, recommends arm `0`, and obeys
additive per-arm round, sample, and bit bounds. -/
theorem icq_complexity_le_of_elimRounds [NeZero K] {ω : Ω} (hK : 2 ≤ K)
    (h0 : ∀ r : ℕ, (0 : Fin K) ∈ icqActiveSet reward initGuess a b B σ batch δ r ω)
    {elimRound : Fin K → ℕ}
    (helim : ∀ j : Fin K, j ≠ 0 →
      1 ≤ elimRound j ∧ j ∉ icqActiveSet reward initGuess a b B σ batch δ (elimRound j) ω) :
    icqStopRound reward initGuess a b B σ batch δ ω ≠ ⊤ ∧
      icqRecommendedArm reward initGuess a b B σ batch δ ω = 0 ∧
      (icqStopRound reward initGuess a b B σ batch δ ω).toNat ≤
        ∑ j ∈ Finset.univ.erase 0, elimRound j ∧
      (icqSampleComplexity reward initGuess a b B σ batch δ ω).toNat ≤
        2 * ∑ j ∈ Finset.univ.erase 0, cumPulls batch (elimRound j) ∧
      (icqBitComplexity reward initGuess a b B σ batch δ ω).toNat ≤
        2 * B * ∑ j ∈ Finset.univ.erase 0, elimRound j := by
  obtain ⟨hR, hrec, hround, hw⟩ := activeSet_elim_accounting hK
    (icqActiveSet_antitone reward initGuess a b B σ batch δ ω) h0 helim
  rw [← icqStopRound_def reward initGuess a b B σ batch δ ω] at hR hrec hround hw
  have hsamp : (icqSampleComplexity reward initGuess a b B σ batch δ ω).toNat ≤
      2 * ∑ j ∈ Finset.univ.erase 0, cumPulls batch (elimRound j) := by
    rw [icqSampleComplexity_def]; simp only [hR, ↓reduceIte, ENat.toNat_natCast]
    simpa only [← cumPulls_def] using hw batch
  have hbit : (icqBitComplexity reward initGuess a b B σ batch δ ω).toNat ≤
      2 * B * ∑ j ∈ Finset.univ.erase 0, elimRound j := by
    rw [icqBitComplexity_def]; simp only [hR, ↓reduceIte, ENat.toNat_natCast]
    refine (hw (fun _ ↦ B)).trans_eq ?_
    have hconst : ∑ j ∈ Finset.univ.erase (0 : Fin K), ∑ _r ∈ Finset.Icc 1 (elimRound j), B =
        B * ∑ j ∈ Finset.univ.erase (0 : Fin K), elimRound j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj_mem ↦ ?_
      have hj1 := (helim j (Finset.mem_erase.mp hj_mem).1).1
      rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul,
        show elimRound j + 1 - 1 = elimRound j by omega, Nat.mul_comm]
    rw [hconst, Nat.mul_assoc]
  exact ⟨hR, by rw [icqRecommendedArm_def]; exact hrec, hround, hsamp, hbit⟩

/-- Deterministic round and sample complexity bounds for unquantized batched `SE` from per-arm
elimination rounds. -/
theorem se_complexity_le_of_elimRounds [NeZero K] {ω : Ω} (hK : 2 ≤ K)
    (h0 : ∀ r : ℕ, (0 : Fin K) ∈ seActiveSet reward σ batch δ r ω)
    {elimRound : Fin K → ℕ}
    (helim : ∀ j : Fin K, j ≠ 0 →
      1 ≤ elimRound j ∧ j ∉ seActiveSet reward σ batch δ (elimRound j) ω) :
    seStopRound reward σ batch δ ω ≠ ⊤ ∧
      seRecommendedArm reward σ batch δ ω = 0 ∧
      (seStopRound reward σ batch δ ω).toNat ≤ ∑ j ∈ Finset.univ.erase 0, elimRound j ∧
      (seSampleComplexity reward σ batch δ ω).toNat ≤
        2 * ∑ j ∈ Finset.univ.erase 0, cumPulls batch (elimRound j) := by
  obtain ⟨hR, hrec, hround, hw⟩ :=
    activeSet_elim_accounting hK (seActiveSet_antitone reward σ batch δ ω) h0 helim
  rw [← seStopRound_def reward σ batch δ ω] at hR hrec hround hw
  have hsamp : (seSampleComplexity reward σ batch δ ω).toNat ≤
      2 * ∑ j ∈ Finset.univ.erase 0, cumPulls batch (elimRound j) := by
    rw [seSampleComplexity_def]; simp only [hR, ↓reduceIte, ENat.toNat_natCast]
    simpa only [← cumPulls_def] using hw batch
  exact ⟨hR, by rw [seRecommendedArm_def]; exact hrec, hround, hsamp⟩

end Elimination

/-! ### Benchmark and finite-confidence upper-bound complexity functionals -/

/-- Asymptotic sample-complexity benchmark for unquantized batched `SE`. -/
noncomputable def seSampleBench (α K : ℕ) [NeZero K] (σ : ℝ) (Δ : Fin K → ℝ) (δ : ℝ) : ℝ :=
  ∑ j ∈ Finset.univ.erase 0, seArmTerm α K σ (Δ j) δ
lemma seSampleBench_def (α K : ℕ) [NeZero K] (σ : ℝ) (Δ : Fin K → ℝ) (δ : ℝ) :
    seSampleBench α K σ Δ δ = ∑ j ∈ Finset.univ.erase 0, seArmTerm α K σ (Δ j) δ := by rfl

/-- Explicit finite-confidence sample-complexity upper bound for unquantized batched `SE`. -/
noncomputable def seSampleUpperBound (α K : ℕ) [NeZero K] (σ : ℝ) (Δ : Fin K → ℝ) (δ : ℝ) : ℝ :=
  2 * ∑ j ∈ Finset.univ.erase 0, max (α : ℝ) (seArmTerm α K σ (Δ j) δ)
lemma seSampleUpperBound_def (α K : ℕ) [NeZero K] (σ : ℝ) (Δ : Fin K → ℝ) (δ : ℝ) :
    seSampleUpperBound α K σ Δ δ =
      2 * ∑ j ∈ Finset.univ.erase 0, max (α : ℝ) (seArmTerm α K σ (Δ j) δ) := by rfl

/-- Asymptotic sample-complexity benchmark for `ICQ-SE`. -/
noncomputable def icqSampleBench (B α K : ℕ) [NeZero K] (σ : ℝ) (Δ : Fin K → ℝ) (δ : ℝ) : ℝ :=
  ∑ j ∈ Finset.univ.erase 0, icqArmTerm B α K σ (Δ j) δ
lemma icqSampleBench_def (B α K : ℕ) [NeZero K] (σ : ℝ) (Δ : Fin K → ℝ) (δ : ℝ) :
    icqSampleBench B α K σ Δ δ = ∑ j ∈ Finset.univ.erase 0, icqArmTerm B α K σ (Δ j) δ := by rfl

/-- Asymptotic communication-round benchmark for `ICQ-SE`. -/
noncomputable def icqRoundBench (B α K : ℕ) [NeZero K] (σ : ℝ) (Δ : Fin K → ℝ) (δ : ℝ) : ℝ :=
  ∑ j ∈ Finset.univ.erase 0, Real.logb (α : ℝ) (icqArmTerm B α K σ (Δ j) δ)
lemma icqRoundBench_def (B α K : ℕ) [NeZero K] (σ : ℝ) (Δ : Fin K → ℝ) (δ : ℝ) :
    icqRoundBench B α K σ Δ δ =
      ∑ j ∈ Finset.univ.erase 0, Real.logb (α : ℝ) (icqArmTerm B α K σ (Δ j) δ) := by rfl

/-- Asymptotic total-bit benchmark for `ICQ-SE` (`B` bits times `icqRoundBench`). -/
noncomputable def icqBitBench (B α K : ℕ) [NeZero K] (σ : ℝ) (Δ : Fin K → ℝ) (δ : ℝ) : ℝ :=
  (B : ℝ) * icqRoundBench B α K σ Δ δ
lemma icqBitBench_def (B α K : ℕ) [NeZero K] (σ : ℝ) (Δ : Fin K → ℝ) (δ : ℝ) :
    icqBitBench B α K σ Δ δ = (B : ℝ) * icqRoundBench B α K σ Δ δ := by rfl

/-- Explicit finite-confidence sample-complexity upper bound for `ICQ-SE`. -/
noncomputable def icqSampleUpperBound (B α K : ℕ) [NeZero K] (σ : ℝ) (Δ : Fin K → ℝ) (δ : ℝ) : ℝ :=
  2 * ∑ j ∈ Finset.univ.erase 0, max (α : ℝ) (icqArmTerm B α K σ (Δ j) δ)
lemma icqSampleUpperBound_def (B α K : ℕ) [NeZero K] (σ : ℝ) (Δ : Fin K → ℝ) (δ : ℝ) :
    icqSampleUpperBound B α K σ Δ δ =
      2 * ∑ j ∈ Finset.univ.erase 0, max (α : ℝ) (icqArmTerm B α K σ (Δ j) δ) := by rfl

/-- Explicit finite-confidence communication-round upper bound for `ICQ-SE`. -/
noncomputable def icqRoundUpperBound (B α K : ℕ) [NeZero K] (σ : ℝ) (Δ : Fin K → ℝ) (δ : ℝ) : ℝ :=
  ∑ j ∈ Finset.univ.erase 0, max 1 (Real.logb (α : ℝ) (icqArmTerm B α K σ (Δ j) δ))
lemma icqRoundUpperBound_def (B α K : ℕ) [NeZero K] (σ : ℝ) (Δ : Fin K → ℝ) (δ : ℝ) :
    icqRoundUpperBound B α K σ Δ δ =
      ∑ j ∈ Finset.univ.erase 0, max 1 (Real.logb (α : ℝ) (icqArmTerm B α K σ (Δ j) δ)) := by rfl

/-- Explicit finite-confidence bit-complexity upper bound for `ICQ-SE`. -/
noncomputable def icqBitUpperBound (B α K : ℕ) [NeZero K] (σ : ℝ) (Δ : Fin K → ℝ) (δ : ℝ) : ℝ :=
  2 * (B : ℝ) * ∑ j ∈ Finset.univ.erase 0, max 1 (Real.logb (α : ℝ) (icqArmTerm B α K σ (Δ j) δ))
lemma icqBitUpperBound_def (B α K : ℕ) [NeZero K] (σ : ℝ) (Δ : Fin K → ℝ) (δ : ℝ) :
    icqBitUpperBound B α K σ Δ δ = 2 * (B : ℝ) * ∑ j ∈ Finset.univ.erase 0,
      max 1 (Real.logb (α : ℝ) (icqArmTerm B α K σ (Δ j) δ)) := by rfl

/-! ### Filter and probability helpers -/

private lemma eventually_nhdsWithin_Ioi_zero_of_lt {δ₀ : ℝ} (hδ₀ : 0 < δ₀) {p : ℝ → Prop}
    (hp : ∀ δ, 0 < δ → δ < δ₀ → p δ) :
    ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0), p δ := by
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hδ₀) hδ₀] with δ hδ hpos
  exact hp δ hpos hδ.2

private lemma eventually_small_lambert_arg {K : ℕ} [NeZero K] {m σ : ℝ} {Δ : Fin K → ℝ}
    (hK : 1 ≤ K) (hm : 0 < m) (hσ : 0 < σ) (hΔ : ∀ j : Fin K, j ≠ 0 → 0 < Δ j) :
    ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ j : Fin K, j ≠ 0 →
      (Δ j ^ 2 / (m * σ ^ 2)) * Real.sqrt (δ / (4 * (K : ℝ))) < Real.exp (-1) := by
  refine Filter.eventually_all.mpr fun j ↦ ?_
  by_cases hj : j = 0
  · exact Filter.Eventually.of_forall fun _ hne ↦ absurd hj hne
  · have hΔj : 0 < Δ j := hΔ j hj
    have hK_pos : 0 < (K : ℝ) := by exact_mod_cast hK
    let q : ℝ := Δ j ^ 2 / (m * σ ^ 2); have hq : 0 < q := by dsimp [q]; positivity
    let r : ℝ := Real.exp (-1) / q; have hr : 0 < r := by dsimp [r]; positivity
    refine eventually_nhdsWithin_Ioi_zero_of_lt
      (by positivity : 0 < 4 * (K : ℝ) * r ^ 2) fun δ hδ0 hδ_lt _ ↦ ?_
    have hsqrt : Real.sqrt (δ / (4 * (K : ℝ))) < r :=
      (Real.sqrt_lt_sqrt (by positivity) ((div_lt_iff₀ (by positivity)).mpr (by linarith))).trans_eq
        (Real.sqrt_sq hr.le)
    exact (mul_lt_mul_of_pos_left hsqrt hq).trans_eq (by dsimp [r]; field_simp [hq.ne'])

private lemma eventually_armTerm_ge {K α : ℕ} [NeZero K] {C m σ : ℝ} {Δ : Fin K → ℝ}
    (hK : 1 ≤ K) (hC : 0 < C) (hm : 0 < m) (hσ : 0 < σ) (hΔ : ∀ j : Fin K, j ≠ 0 → 0 < Δ j) :
    ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ j ∈ Finset.univ.erase (0 : Fin K),
      (α : ℝ) ≤ C * σ ^ 2 / Δ j ^ 2 *
        Real.log (m * σ ^ 2 * Real.sqrt (4 * (K : ℝ) / δ) / Δ j ^ 2) + 1 := by
  have hK_pos : 0 < (K : ℝ) := by exact_mod_cast hK
  refine (Filter.eventually_all_finset (Finset.univ.erase (0 : Fin K))).mpr fun j hj_mem ↦ ?_
  have hΔj := hΔ j (Finset.mem_erase.mp hj_mem).1
  let c₁ : ℝ := C * σ ^ 2 / Δ j ^ 2; have hc₁ : 0 < c₁ := by dsimp [c₁]; positivity
  let d₁ : ℝ := m * σ ^ 2 / Δ j ^ 2; have hd₁ : 0 < d₁ := by dsimp [d₁]; positivity
  let u : ℝ := Real.exp ((α : ℝ) / c₁) / d₁; have hu : 0 < u := by dsimp [u]; positivity
  refine eventually_nhdsWithin_Ioi_zero_of_lt
    (by positivity : 0 < 4 * (K : ℝ) / u ^ 2) fun δ hδ0 hδ_lt ↦ ?_
  have hmul : δ * u ^ 2 < 4 * (K : ℝ) := (lt_div_iff₀ (sq_pos_of_pos hu)).mp hδ_lt
  have hu_le : u ≤ Real.sqrt (4 * (K : ℝ) / δ) :=
    (Real.sqrt_sq hu.le).symm.trans_le (Real.sqrt_le_sqrt ((le_div_iff₀ hδ0).mpr (by linarith)))
  have hexp_le : Real.exp ((α : ℝ) / c₁) ≤ d₁ * Real.sqrt (4 * (K : ℝ) / δ) := by
    have hDu : d₁ * u = Real.exp ((α : ℝ) / c₁) := by dsimp [u]; field_simp [hd₁.ne']
    nlinarith [mul_le_mul_of_nonneg_left hu_le hd₁.le]
  have hlog_ge : (α : ℝ) / c₁ ≤ Real.log (d₁ * Real.sqrt (4 * (K : ℝ) / δ)) :=
    (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) hexp_le)
  rw [show m * σ ^ 2 * Real.sqrt (4 * (K : ℝ) / δ) / Δ j ^ 2 = d₁ * Real.sqrt (4 * (K : ℝ) / δ) by
    dsimp [d₁]; ring]
  linarith [mul_le_mul_of_nonneg_left hlog_ge hc₁.le,
    show c₁ * ((α : ℝ) / c₁) = (α : ℝ) by field_simp [hc₁.ne']]

private lemma isBigO_two_mul_of_eventually_eq {l : Filter ℝ} {u g : ℝ → ℝ}
    (h : ∀ᶠ δ in l, u δ = 2 * g δ) : u =O[l] g := by
  refine IsBigO.of_bound 2 ?_
  filter_upwards [h] with δ hδ; rw [hδ, norm_mul, Real.norm_of_nonneg zero_le_two]

section ComplexityBounds

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {K : ℕ} {a b σ : ℝ}

private lemma one_sub_le_probReal_of_compl_subset {E S : Set Ω} {δ : ℝ}
    (hEm : MeasurableSet E) (hP : P.real E ≤ δ) (hsub : Eᶜ ⊆ S) : 1 - δ ≤ P.real S := by
  linarith [probReal_compl_eq_one_sub (μ := P) hEm, measureReal_mono (μ := P) hsub]

/-! ### Sample complexity of unquantized batched `SE` -/

/-- Explicit finite-confidence sample complexity of unquantized batched `SE` under $t_i = \alpha^i$:
with probability $\ge 1 - \delta$, `SE` terminates, recommends arm `0`, and uses at most
$2 \sum_{j \ne 0} \max(\alpha, \mathrm{seArmTerm}_j)$ pulls. -/
theorem se_terminates_and_sampleComplexity_le [NeZero K]
    (M : StochasticBandit Ω P K a b σ) {α : ℕ} (hK : 2 ≤ K) (hα : 1 < α) (hσ : 0 < σ)
    (hbest : ∀ j : Fin K, j ≠ 0 → M.armMean j < M.armMean 0) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hsmall : ∀ j : Fin K, j ≠ 0 → (M.suboptimalityGap j ^ 2 / (64 * σ ^ 2)) *
      Real.sqrt (δ / (4 * (K : ℝ))) < Real.exp (-1)) :
    1 - δ ≤ P.real {ω | seStopRound M.reward σ (expBatch α) δ ω ≠ ⊤ ∧
      seRecommendedArm M.reward σ (expBatch α) δ ω = 0 ∧
      ((seSampleComplexity M.reward σ (expBatch α) δ ω).toNat : ℝ) ≤
        2 * ∑ j ∈ Finset.univ.erase 0, max (α : ℝ) (seArmTerm α K σ (M.suboptimalityGap j) δ)} := by
  have hex : ∀ j : Fin K, ∃ i : ℕ, 1 ≤ i ∧ (j ≠ 0 →
      4 * agentConfWidth σ K (expBatch α) i δ ≤ M.suboptimalityGap j ∧
      ((α ^ i : ℕ) : ℝ) ≤ max (α : ℝ) (seArmTerm α K σ (M.suboptimalityGap j) δ)) := fun j ↦ by
    by_cases hj : j = 0
    · exact ⟨1, le_rfl, fun hne ↦ absurd hj hne⟩
    · obtain ⟨i, hi, hw, hpow, _⟩ := exists_round_se_width_le_quarter_gap hα (by omega) hσ
        (by rw [M.suboptimalityGap_def]; exact sub_pos.mpr (hbest j hj)) hδ0 (hsmall j hj)
      exact ⟨i, hi, fun _ ↦ ⟨hw, hpow⟩⟩
  choose elimRound helim1 hspec using hex
  have hb : ∀ m, 1 ≤ m → 1 ≤ expBatch α m := fun _ hm ↦ one_le_expBatch hα hm
  have hU : ∀ r, 1 ≤ r → 0 < agentConfWidth σ K (expBatch α) r δ :=
    fun r hr ↦ agentConfWidth_pos (by omega) hσ hr hb hδ0 hδ1
  refine one_sub_le_probReal_of_compl_subset
    (measurableSet_empiricalBadEvent M.measurable_reward _ _ _ _)
    (measureReal_empiricalBadEvent_le M hσ.le hb hδ0) fun ω hω ↦ ?_
  obtain ⟨hR, hrec, _, hsamp⟩ := se_complexity_le_of_elimRounds hK
    (bestArm_mem_seActiveSet_of_notMem hbest hU hω) fun j hj ↦
      ⟨helim1 j, notMem_seActiveSet_of_four_mul_width_le_gap hbest hU hω hj (helim1 j)
        ((M.suboptimalityGap_def j) ▸ (hspec j hj).1)⟩
  refine ⟨hR, hrec, (show ((seSampleComplexity M.reward σ (expBatch α) δ ω).toNat : ℝ) ≤
      2 * ∑ j ∈ Finset.univ.erase (0 : Fin K), (cumPulls (expBatch α) (elimRound j) : ℝ) by
        exact_mod_cast hsamp).trans
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj_mem ↦ ?_) zero_le_two)⟩
  rw [cumPulls_expBatch (by omega) (helim1 j)]; exact (hspec j (Finset.mem_erase.mp hj_mem).1).2

/-- Asymptotic $\delta \to 0^+$ sample complexity of unquantized batched `SE` within
`seSampleUpperBound` samples, with `seSampleUpperBound =O[nhdsWithin 0 (Set.Ioi 0)]
seSampleBench`. -/
theorem se_sampleComplexity_isBigO [NeZero K] (M : StochasticBandit Ω P K a b σ) {α : ℕ}
    (hK : 2 ≤ K) (hα : 1 < α) (hσ : 0 < σ)
    (hbest : ∀ j : Fin K, j ≠ 0 → M.armMean j < M.armMean 0) :
    (∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0), 1 - δ ≤ P.real {ω |
      seStopRound M.reward σ (expBatch α) δ ω ≠ ⊤ ∧
      seRecommendedArm M.reward σ (expBatch α) δ ω = 0 ∧
      ((seSampleComplexity M.reward σ (expBatch α) δ ω).toNat : ℝ) ≤
        seSampleUpperBound α K σ M.suboptimalityGap δ}) ∧
    seSampleUpperBound α K σ M.suboptimalityGap =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)]
      seSampleBench α K σ M.suboptimalityGap := by
  have hΔ : ∀ j : Fin K, j ≠ 0 → 0 < M.suboptimalityGap j := fun j hj ↦ by
    rw [M.suboptimalityGap_def]; exact sub_pos.mpr (hbest j hj)
  have hα_pos : 0 < (α : ℝ) := by exact_mod_cast (zero_lt_one.trans hα)
  constructor
  · have hIoo := eventually_nhdsWithin_Ioi_zero_of_lt (p := fun δ ↦ 0 < δ ∧ δ ≤ 1)
      zero_lt_one fun _ h0 h1 ↦ ⟨h0, h1.le⟩
    filter_upwards [hIoo, eventually_small_lambert_arg (by omega) (by norm_num : (0 : ℝ) < 64)
      hσ hΔ] with δ ⟨hδ0, hδ1⟩ hsmall
    rw [seSampleUpperBound_def]
    exact se_terminates_and_sampleComplexity_le M hK hα hσ hbest hδ0 hδ1 hsmall
  · refine isBigO_two_mul_of_eventually_eq ?_
    filter_upwards [eventually_armTerm_ge (α := α) (by omega) (by positivity : 0 < 102 * (α : ℝ))
      (by norm_num : (0 : ℝ) < 64) hσ hΔ] with δ hδ
    rw [seSampleUpperBound_def, seSampleBench_def]; congr 1
    exact Finset.sum_congr rfl fun j hj ↦ max_eq_right (by rw [seArmTerm_def]; exact hδ j hj)

/-! ### Sample, round, and bit complexity of `ICQ-SE` -/

/-- Explicit finite-confidence sample, round, and bit complexity of `ICQ-SE` under $t_i = \alpha^i$:
with probability $\ge 1 - \delta$, `ICQ-SE` terminates, recommends arm `0`, and obeys the explicit
per-arm sample, round, and bit upper bounds. -/
theorem icqSE_terminates_and_complexity_le [NeZero K]
    (M : StochasticBandit Ω P K a b σ) {B α : ℕ} {initGuess : Fin K → Ω → ℝ}
    (hK : 2 ≤ K) (hB : 1 ≤ B) (hα_gt : 1 < α) (hα : α < 2 ^ (2 * B))
    (hσ : 0 < σ) (hinit : ∀ j ω, initGuess j ω ∈ Set.Icc a b)
    (hbest : ∀ j : Fin K, j ≠ 0 → M.armMean j < M.armMean 0) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hδ_init : δ ≤ 4 * (K : ℝ) * (α : ℝ) ^ 2 * Real.exp (-(b - a) ^ 2 / (2 * σ ^ 2)))
    (hsmall : ∀ j : Fin K, j ≠ 0 →
      (M.suboptimalityGap j ^ 2 / (256 * (icqInflationFactor B α) ^ 2 * σ ^ 2)) *
        Real.sqrt (δ / (4 * (K : ℝ))) < Real.exp (-1)) :
    1 - δ ≤ P.real {ω | icqStopRound M.reward initGuess a b B σ (expBatch α) δ ω ≠ ⊤ ∧
      icqRecommendedArm M.reward initGuess a b B σ (expBatch α) δ ω = 0 ∧
      ((icqSampleComplexity M.reward initGuess a b B σ (expBatch α) δ ω).toNat : ℝ) ≤
        2 * ∑ j ∈ Finset.univ.erase 0, max (α : ℝ) (icqArmTerm B α K σ (M.suboptimalityGap j) δ) ∧
      ((icqStopRound M.reward initGuess a b B σ (expBatch α) δ ω).toNat : ℝ) ≤
        ∑ j ∈ Finset.univ.erase 0,
          max 1 (Real.logb (α : ℝ) (icqArmTerm B α K σ (M.suboptimalityGap j) δ)) ∧
      ((icqBitComplexity M.reward initGuess a b B σ (expBatch α) δ ω).toNat : ℝ) ≤
        2 * (B : ℝ) * ∑ j ∈ Finset.univ.erase 0,
          max 1 (Real.logb (α : ℝ) (icqArmTerm B α K σ (M.suboptimalityGap j) δ))} := by
  have hab : a ≤ b := M.lower_le_upper 0
  have hex : ∀ j : Fin K, ∃ i : ℕ, 1 ≤ i ∧ (j ≠ 0 →
      4 * learnerConfWidth a b B σ K (expBatch α) i δ ≤ M.suboptimalityGap j ∧
      ((α ^ i : ℕ) : ℝ) ≤ max (α : ℝ) (icqArmTerm B α K σ (M.suboptimalityGap j) δ) ∧
      (i : ℝ) ≤ max 1 (Real.logb (α : ℝ) (icqArmTerm B α K σ (M.suboptimalityGap j) δ))) :=
    fun j ↦ by
      by_cases hj : j = 0
      · exact ⟨1, le_rfl, fun hne ↦ absurd hj hne⟩
      · obtain ⟨i, hi, hw, hpow, hlog⟩ := exists_round_icq_width_le_quarter_gap hB hα_gt hα
          (by omega) hab hσ (by rw [M.suboptimalityGap_def]; exact sub_pos.mpr (hbest j hj))
          hδ0 hδ_init (hsmall j hj)
        exact ⟨i, hi, fun _ ↦ ⟨hw, hpow, hlog⟩⟩
  choose elimRound helim1 hspec using hex
  have hb : ∀ m, 1 ≤ m → 1 ≤ expBatch α m := fun _ hm ↦ one_le_expBatch hα_gt hm
  have hU : ∀ r, 1 ≤ r → 0 < learnerConfWidth a b B σ K (expBatch α) r δ :=
    fun r hr ↦ learnerConfWidth_pos hab (by omega) hσ hr hb hδ0 hδ1
  refine one_sub_le_probReal_of_compl_subset
    (measurableSet_empiricalBadEvent M.measurable_reward _ _ _ _)
    (measureReal_empiricalBadEvent_le M hσ.le hb hδ0) fun ω hω_emp ↦ ?_
  have hω : ω ∉ icqBadEvent M.reward initGuess M.armMean a b B σ (expBatch α) δ :=
    fun h ↦ hω_emp (icqBadEvent_subset_empiricalBadEvent M hinit B (expBatch α) δ h)
  obtain ⟨hR, hrec, hround, hsamp, hbit⟩ := icq_complexity_le_of_elimRounds hK
    (bestArm_mem_icqActiveSet_of_notMem hbest hU hω) fun j hj ↦
      ⟨helim1 j, notMem_icqActiveSet_of_four_mul_width_le_gap hbest hU hω hj (helim1 j)
        ((M.suboptimalityGap_def j) ▸ (hspec j hj).1)⟩
  have hsum_round : (∑ j ∈ Finset.univ.erase (0 : Fin K), (elimRound j : ℝ)) ≤
      ∑ j ∈ Finset.univ.erase 0,
        max 1 (Real.logb (α : ℝ) (icqArmTerm B α K σ (M.suboptimalityGap j) δ)) :=
    Finset.sum_le_sum fun j hj_mem ↦ (hspec j (Finset.mem_erase.mp hj_mem).1).2.2
  have hsamp_bound :
      ((icqSampleComplexity M.reward initGuess a b B σ (expBatch α) δ ω).toNat : ℝ) ≤
        2 * ∑ j ∈ Finset.univ.erase 0,
          max (α : ℝ) (icqArmTerm B α K σ (M.suboptimalityGap j) δ) := by
    refine (show ((icqSampleComplexity M.reward initGuess a b B σ (expBatch α) δ ω).toNat : ℝ) ≤
        2 * ∑ j ∈ Finset.univ.erase (0 : Fin K), (cumPulls (expBatch α) (elimRound j) : ℝ) by
          exact_mod_cast hsamp).trans
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj_mem ↦ ?_) zero_le_two)
    rw [cumPulls_expBatch (by omega) (helim1 j)]; exact (hspec j (Finset.mem_erase.mp hj_mem).1).2.1
  exact ⟨hR, hrec, hsamp_bound, (by exact_mod_cast hround : _ ≤ ∑ j ∈ _, _).trans hsum_round,
    (by exact_mod_cast hbit : _ ≤ 2 * (B : ℝ) * ∑ j ∈ _, _).trans
      (mul_le_mul_of_nonneg_left hsum_round (by positivity))⟩

/-- Hoeffding-regime finite-confidence sample, round, and bit complexity of `ICQ-SE` when
$(b - a) / 2 \le \sigma$ and $\delta \in (0, 1]$. -/
theorem icqSE_terminates_and_complexity_le_of_hoeffding [NeZero K]
    (M : StochasticBandit Ω P K a b σ) {B α : ℕ} {initGuess : Fin K → Ω → ℝ}
    (hK : 2 ≤ K) (hB : 1 ≤ B) (hα_gt : 1 < α) (hα : α < 2 ^ (2 * B))
    (hσ : 0 < σ) (hσ_hoeff : (b - a) / 2 ≤ σ) (hinit : ∀ j ω, initGuess j ω ∈ Set.Icc a b)
    (hbest : ∀ j : Fin K, j ≠ 0 → M.armMean j < M.armMean 0) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hsmall : ∀ j : Fin K, j ≠ 0 →
      (M.suboptimalityGap j ^ 2 / (256 * (icqInflationFactor B α) ^ 2 * σ ^ 2)) *
        Real.sqrt (δ / (4 * (K : ℝ))) < Real.exp (-1)) :
    1 - δ ≤ P.real {ω | icqStopRound M.reward initGuess a b B σ (expBatch α) δ ω ≠ ⊤ ∧
      icqRecommendedArm M.reward initGuess a b B σ (expBatch α) δ ω = 0 ∧
      ((icqSampleComplexity M.reward initGuess a b B σ (expBatch α) δ ω).toNat : ℝ) ≤
        2 * ∑ j ∈ Finset.univ.erase 0, max (α : ℝ) (icqArmTerm B α K σ (M.suboptimalityGap j) δ) ∧
      ((icqStopRound M.reward initGuess a b B σ (expBatch α) δ ω).toNat : ℝ) ≤
        ∑ j ∈ Finset.univ.erase 0,
          max 1 (Real.logb (α : ℝ) (icqArmTerm B α K σ (M.suboptimalityGap j) δ)) ∧
      ((icqBitComplexity M.reward initGuess a b B σ (expBatch α) δ ω).toNat : ℝ) ≤
        2 * (B : ℝ) * ∑ j ∈ Finset.univ.erase 0,
          max 1 (Real.logb (α : ℝ) (icqArmTerm B α K σ (M.suboptimalityGap j) δ))} :=
  icqSE_terminates_and_complexity_le M hK hB hα_gt hα hσ hinit hbest hδ0 hδ1
    (le_four_mul_sq_mul_exp_of_hoeffding hα_gt (by omega) (M.lower_le_upper 0) hσ hσ_hoeff hδ1)
    hsmall

/-- Asymptotic $\delta \to 0^+$ sample, round, and bit complexity of `ICQ-SE`: eventually as
$\delta \to 0^+$, `ICQ-SE` terminates and outputs arm `0` within `icqSampleUpperBound`,
`icqRoundUpperBound`, and `icqBitUpperBound` with probability $\ge 1 - \delta$, and all three bounds
are $\mathcal{O}$ of `icqSampleBench`, `icqRoundBench`, and `icqBitBench`. -/
theorem icqSE_complexity_isBigO [NeZero K]
    (M : StochasticBandit Ω P K a b σ) {B α : ℕ} {initGuess : Fin K → Ω → ℝ}
    (hK : 2 ≤ K) (hB : 1 ≤ B) (hα_gt : 1 < α) (hα : α < 2 ^ (2 * B))
    (hσ : 0 < σ) (hinit : ∀ j ω, initGuess j ω ∈ Set.Icc a b)
    (hbest : ∀ j : Fin K, j ≠ 0 → M.armMean j < M.armMean 0) :
    (∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0), 1 - δ ≤ P.real {ω |
      icqStopRound M.reward initGuess a b B σ (expBatch α) δ ω ≠ ⊤ ∧
      icqRecommendedArm M.reward initGuess a b B σ (expBatch α) δ ω = 0 ∧
      ((icqSampleComplexity M.reward initGuess a b B σ (expBatch α) δ ω).toNat : ℝ) ≤
        icqSampleUpperBound B α K σ M.suboptimalityGap δ ∧
      ((icqStopRound M.reward initGuess a b B σ (expBatch α) δ ω).toNat : ℝ) ≤
        icqRoundUpperBound B α K σ M.suboptimalityGap δ ∧
      ((icqBitComplexity M.reward initGuess a b B σ (expBatch α) δ ω).toNat : ℝ) ≤
        icqBitUpperBound B α K σ M.suboptimalityGap δ}) ∧
    (icqSampleUpperBound B α K σ M.suboptimalityGap =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)]
      icqSampleBench B α K σ M.suboptimalityGap) ∧
    (icqRoundUpperBound B α K σ M.suboptimalityGap =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)]
      icqRoundBench B α K σ M.suboptimalityGap) ∧
    (icqBitUpperBound B α K σ M.suboptimalityGap =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)]
      icqBitBench B α K σ M.suboptimalityGap) := by
  have hΔ : ∀ j : Fin K, j ≠ 0 → 0 < M.suboptimalityGap j := fun j hj ↦ by
    rw [M.suboptimalityGap_def]; exact sub_pos.mpr (hbest j hj)
  have hc_pos : 0 < icqInflationFactor B α := zero_lt_one.trans (one_lt_icqInflationFactor hα)
  have hα_real : 1 < (α : ℝ) := by exact_mod_cast hα_gt
  have hα_pos : 0 < (α : ℝ) := zero_lt_one.trans hα_real
  have hK_pos : 0 < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hev_arm : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ j ∈ Finset.univ.erase (0 : Fin K),
      (α : ℝ) ≤ icqArmTerm B α K σ (M.suboptimalityGap j) δ := by
    filter_upwards [eventually_armTerm_ge (α := α) (by omega)
      (by positivity : 0 < 410 * (α : ℝ) * (icqInflationFactor B α) ^ 2)
      (by positivity : 0 < 256 * (icqInflationFactor B α) ^ 2) hσ hΔ] with δ hδ j hj
    rw [icqArmTerm_def]; exact hδ j hj
  have hev_round_eq : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      icqRoundUpperBound B α K σ M.suboptimalityGap δ =
        icqRoundBench B α K σ M.suboptimalityGap δ := by
    filter_upwards [hev_arm] with δ hδ
    rw [icqRoundUpperBound_def, icqRoundBench_def]
    refine Finset.sum_congr rfl fun j hj ↦ max_eq_right ?_
    exact (Real.logb_self_eq_one hα_real).symm.trans_le
      (Real.logb_le_logb_of_le hα_real hα_pos (hδ j hj))
  refine ⟨?_, isBigO_two_mul_of_eventually_eq ?_, IsBigO.of_bound' ?_,
    isBigO_two_mul_of_eventually_eq ?_⟩
  · let δ_init := 4 * (K : ℝ) * (α : ℝ) ^ 2 * Real.exp (-(b - a) ^ 2 / (2 * σ ^ 2))
    have hδ_init_pos : 0 < δ_init := by dsimp [δ_init]; positivity
    have hIoo := eventually_nhdsWithin_Ioi_zero_of_lt
      (p := fun δ ↦ 0 < δ ∧ δ ≤ 1 ∧ δ ≤ δ_init) (lt_min zero_lt_one hδ_init_pos)
      fun _ h0 hlt ↦ ⟨h0, (lt_min_iff.mp hlt).1.le, (lt_min_iff.mp hlt).2.le⟩
    filter_upwards [hIoo, eventually_small_lambert_arg (by omega)
      (by positivity : 0 < 256 * (icqInflationFactor B α) ^ 2) hσ hΔ] with δ ⟨hδ0, hδ1, hδi⟩ hsmall
    rw [icqSampleUpperBound_def, icqRoundUpperBound_def, icqBitUpperBound_def]
    exact icqSE_terminates_and_complexity_le M hK hB hα_gt hα hσ hinit hbest hδ0 hδ1 hδi hsmall
  · filter_upwards [hev_arm] with δ hδ
    rw [icqSampleUpperBound_def, icqSampleBench_def]
    congr 1; exact Finset.sum_congr rfl fun j hj ↦ max_eq_right (hδ j hj)
  · filter_upwards [hev_round_eq] with δ heq; rw [heq]
  · filter_upwards [hev_round_eq] with δ heq
    rw [icqBitUpperBound_def, ← icqRoundUpperBound_def, heq, icqBitBench_def, mul_assoc]

end ComplexityBounds

end Papers.arxiv_2305_00528

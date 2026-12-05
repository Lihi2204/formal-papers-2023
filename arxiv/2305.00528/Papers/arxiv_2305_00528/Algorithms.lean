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

public import Papers.arxiv_2305_00528.Defs

/-!
# Confidence Widths and ICQ-SE / SE Execution Dynamics

Formalizes the empirical mean estimator $\hat{\mu}_{j, i}$, agent confidence width $U'(i, \delta)$,
recursive learner confidence width $U(i, \delta)$, inflation factors $c$, and the full batched
round-by-round execution and complexity functionals of `ICQ-SE` (Algorithms 1 and 2) and
unquantized Successive Elimination (`SE`) from `arXiv:2305.00528v1` (Sections 4 and 5).

## Main declarations

* `Papers.arxiv_2305_00528.empiricalMean`: cumulative empirical mean $\hat{\mu}_{j, i}$.
* `Papers.arxiv_2305_00528.agentConfWidth`, `Papers.arxiv_2305_00528.learnerConfWidth`:
  confidence widths $U'(i, \delta)$ and $U(i, \delta)$.
* `Papers.arxiv_2305_00528.icqInflationFactor`, `Papers.arxiv_2305_00528.icqAppendixFactor`:
  main-text (`1 + 2 / 2^B`) and appendix (`1 + 1 / 2^B`) width-ratio constants.
* `Papers.arxiv_2305_00528.icqDecodedMean`, `Papers.arxiv_2305_00528.icqActiveSet`,
  `Papers.arxiv_2305_00528.icqStopRound`, `Papers.arxiv_2305_00528.icqSampleComplexity`,
  `Papers.arxiv_2305_00528.icqBitComplexity`, `Papers.arxiv_2305_00528.icqRecommendedArm`:
  full learner/agent execution of `ICQ-SE` (Algorithms 1 and 2).
* `Papers.arxiv_2305_00528.seActiveSet`, `Papers.arxiv_2305_00528.seStopRound`,
  `Papers.arxiv_2305_00528.seSampleComplexity`, `Papers.arxiv_2305_00528.seRecommendedArm`:
  unquantized batched Successive Elimination (`SE`) baseline.

## Source correspondence

* `sections/algo.tex`: confidence intervals
  and `ICQ-SE` / `SE` elimination rules.
* `sections/analysis.tex` & `sections/appendix.tex`: inflation factor $c$.

## Formalization Notes

See `README.md#formalization-notes` for the constant shift between `icqInflationFactor`
(`1 + 2 / 2^B` in `sections/analysis.tex:85,105`) and `icqAppendixFactor` (`1 + 1 / 2^B` in
`sections/appendix.tex:96,121,150`).
-/

public section

namespace Papers.arxiv_2305_00528

open scoped ENNReal

universe u

/-! ### Empirical means, confidence widths, and inflation constants -/

/-- Agent-side cumulative empirical mean $\hat{\mu}_{j, i} = \frac{1}{t_i} \sum_{k < t_i} r_{j, k}$
at communication round `i`. -/
noncomputable def empiricalMean {Ω : Type u} {K : ℕ}
    (reward : Fin K → ℕ → Ω → ℝ) (batch : ℕ → ℕ) (j : Fin K) (i : ℕ) (ω : Ω) : ℝ :=
  (cumPulls batch i : ℝ)⁻¹ * ∑ k ∈ Finset.range (cumPulls batch i), reward j k ω

lemma empiricalMean_def {Ω : Type u} {K : ℕ}
    (reward : Fin K → ℕ → Ω → ℝ) (batch : ℕ → ℕ) (j : Fin K) (i : ℕ) (ω : Ω) :
    empiricalMean reward batch j i ω =
      (cumPulls batch i : ℝ)⁻¹ * ∑ k ∈ Finset.range (cumPulls batch i), reward j k ω := by
  rfl

/-- Agent-side empirical confidence width
$U'(i, \delta) = \sigma \sqrt{\frac{2 \log(4 K t_i^2 / \delta)}{t_i}}$. -/
noncomputable def agentConfWidth (σ : ℝ) (K : ℕ) (batch : ℕ → ℕ) (i : ℕ) (δ : ℝ) : ℝ :=
  σ * Real.sqrt (2 * Real.log (4 * (K : ℝ) * (cumPulls batch i : ℝ) ^ 2 / δ) /
    (cumPulls batch i : ℝ))

lemma agentConfWidth_def (σ : ℝ) (K : ℕ) (batch : ℕ → ℕ) (i : ℕ) (δ : ℝ) :
    agentConfWidth σ K batch i δ =
      σ * Real.sqrt (2 * Real.log (4 * (K : ℝ) * (cumPulls batch i : ℝ) ^ 2 / δ) /
        (cumPulls batch i : ℝ)) := by
  rfl

/-- Learner-side inflated confidence width $U(i, \delta)$ defined recursively by
$U(0, \delta) = b - a$ and
$U(i, \delta) = \frac{1}{2^B}(U'(i, \delta) + U(i - 1, \delta)) + U'(i, \delta)$ for $i \ge 1$. -/
noncomputable def learnerConfWidth (a b : ℝ) (B : ℕ) (σ : ℝ) (K : ℕ) (batch : ℕ → ℕ) :
    ℕ → ℝ → ℝ
  | 0, _ => b - a
  | i + 1, δ =>
    (1 / (2 ^ B : ℝ)) * (agentConfWidth σ K batch (i + 1) δ +
      learnerConfWidth a b B σ K batch i δ) + agentConfWidth σ K batch (i + 1) δ

@[simp]
lemma learnerConfWidth_zero (a b : ℝ) (B : ℕ) (σ : ℝ) (K : ℕ) (batch : ℕ → ℕ) (δ : ℝ) :
    learnerConfWidth a b B σ K batch 0 δ = b - a := by
  rfl

@[simp]
lemma learnerConfWidth_succ (a b : ℝ) (B : ℕ) (σ : ℝ) (K : ℕ) (batch : ℕ → ℕ) (i : ℕ) (δ : ℝ) :
    learnerConfWidth a b B σ K batch (i + 1) δ =
      (1 / (2 ^ B : ℝ)) * (agentConfWidth σ K batch (i + 1) δ +
        learnerConfWidth a b B σ K batch i δ) + agentConfWidth σ K batch (i + 1) δ := by
  rfl

/-- Main-text confidence-width inflation factor
$c = \left(1 + \frac{2}{2^B}\right) \frac{2^B}{2^B - \sqrt{\alpha}}$
(`sections/analysis.tex:85,105`). -/
noncomputable def icqInflationFactor (B α : ℕ) : ℝ :=
  (1 + 2 / (2 ^ B : ℝ)) * ((2 ^ B : ℝ) / ((2 ^ B : ℝ) - Real.sqrt (α : ℝ)))

lemma icqInflationFactor_def (B α : ℕ) :
    icqInflationFactor B α =
      (1 + 2 / (2 ^ B : ℝ)) * ((2 ^ B : ℝ) / ((2 ^ B : ℝ) - Real.sqrt (α : ℝ))) := by
  rfl

/-- Tighter appendix confidence-width inflation factor
$c_{\mathrm{app}} = \left(1 + \frac{1}{2^B}\right) \frac{2^B}{2^B - \sqrt{\alpha}}$
(`sections/appendix.tex:96,121,150`). -/
noncomputable def icqAppendixFactor (B α : ℕ) : ℝ :=
  (1 + 1 / (2 ^ B : ℝ)) * ((2 ^ B : ℝ) / ((2 ^ B : ℝ) - Real.sqrt (α : ℝ)))

lemma icqAppendixFactor_def (B α : ℕ) :
    icqAppendixFactor B α =
      (1 + 1 / (2 ^ B : ℝ)) * ((2 ^ B : ℝ) / ((2 ^ B : ℝ) - Real.sqrt (α : ℝ))) := by
  rfl

/-! ### `ICQ-SE` execution (Algorithms 1 and 2) -/

/-- Decoded learner mean estimate $\tilde{\mu}_{j, i}$ of arm `j` at round `i`, initialized at
`initGuess j ω` for $i = 0$ and updated via $B$-bit midpoint quantization on
$L_{i, j} = [\mathrm{LCB}(j, i-1, \delta) - U'(i, \delta),\
\mathrm{UCB}(j, i-1, \delta) + U'(i, \delta)]$. -/
noncomputable def icqDecodedMean {Ω : Type u} {K : ℕ}
    (reward : Fin K → ℕ → Ω → ℝ) (initGuess : Fin K → Ω → ℝ)
    (a b : ℝ) (B : ℕ) (σ : ℝ) (batch : ℕ → ℕ) (δ : ℝ) (j : Fin K) : ℕ → Ω → ℝ
  | 0, ω => initGuess j ω
  | i + 1, ω =>
    let prev := icqDecodedMean reward initGuess a b B σ batch δ j i ω
    let rad := learnerConfWidth a b B σ K batch i δ + agentConfWidth σ K batch (i + 1) δ
    let lo := prev - rad
    let hi := prev + rad
    icqDec B (icqEnc (empiricalMean reward batch j (i + 1) ω) B lo hi) lo hi

@[simp]
lemma icqDecodedMean_zero {Ω : Type u} {K : ℕ}
    (reward : Fin K → ℕ → Ω → ℝ) (initGuess : Fin K → Ω → ℝ)
    (a b : ℝ) (B : ℕ) (σ : ℝ) (batch : ℕ → ℕ) (δ : ℝ) (j : Fin K) (ω : Ω) :
    icqDecodedMean reward initGuess a b B σ batch δ j 0 ω = initGuess j ω := by
  rfl

/-- Learner lower confidence bound
$\mathrm{LCB}(j, i, \delta) = \tilde{\mu}_{j, i} - U(i, \delta)$. -/
noncomputable def icqLCB {Ω : Type u} {K : ℕ}
    (reward : Fin K → ℕ → Ω → ℝ) (initGuess : Fin K → Ω → ℝ)
    (a b : ℝ) (B : ℕ) (σ : ℝ) (batch : ℕ → ℕ) (δ : ℝ) (j : Fin K) (i : ℕ) (ω : Ω) : ℝ :=
  icqDecodedMean reward initGuess a b B σ batch δ j i ω - learnerConfWidth a b B σ K batch i δ

@[simp]
lemma icqLCB_apply {Ω : Type u} {K : ℕ}
    (reward : Fin K → ℕ → Ω → ℝ) (initGuess : Fin K → Ω → ℝ)
    (a b : ℝ) (B : ℕ) (σ : ℝ) (batch : ℕ → ℕ) (δ : ℝ) (j : Fin K) (i : ℕ) (ω : Ω) :
    icqLCB reward initGuess a b B σ batch δ j i ω =
      icqDecodedMean reward initGuess a b B σ batch δ j i ω -
        learnerConfWidth a b B σ K batch i δ := by
  rfl

/-- Learner upper confidence bound
$\mathrm{UCB}(j, i, \delta) = \tilde{\mu}_{j, i} + U(i, \delta)$. -/
noncomputable def icqUCB {Ω : Type u} {K : ℕ}
    (reward : Fin K → ℕ → Ω → ℝ) (initGuess : Fin K → Ω → ℝ)
    (a b : ℝ) (B : ℕ) (σ : ℝ) (batch : ℕ → ℕ) (δ : ℝ) (j : Fin K) (i : ℕ) (ω : Ω) : ℝ :=
  icqDecodedMean reward initGuess a b B σ batch δ j i ω + learnerConfWidth a b B σ K batch i δ

@[simp]
lemma icqUCB_apply {Ω : Type u} {K : ℕ}
    (reward : Fin K → ℕ → Ω → ℝ) (initGuess : Fin K → Ω → ℝ)
    (a b : ℝ) (B : ℕ) (σ : ℝ) (batch : ℕ → ℕ) (δ : ℝ) (j : Fin K) (i : ℕ) (ω : Ω) :
    icqUCB reward initGuess a b B σ batch δ j i ω =
      icqDecodedMean reward initGuess a b B σ batch δ j i ω +
        learnerConfWidth a b B σ K batch i δ := by
  rfl

/-- Lower endpoint $\mathrm{LCB}(j, i, \delta) - U'(i + 1, \delta)$ of the round-`(i + 1)`
quantization interval $L_{i + 1, j}$. -/
noncomputable def icqQuantLower {Ω : Type u} {K : ℕ}
    (reward : Fin K → ℕ → Ω → ℝ) (initGuess : Fin K → Ω → ℝ)
    (a b : ℝ) (B : ℕ) (σ : ℝ) (batch : ℕ → ℕ) (δ : ℝ) (j : Fin K) (i : ℕ) (ω : Ω) : ℝ :=
  icqLCB reward initGuess a b B σ batch δ j i ω - agentConfWidth σ K batch (i + 1) δ

lemma icqQuantLower_def {Ω : Type u} {K : ℕ}
    (reward : Fin K → ℕ → Ω → ℝ) (initGuess : Fin K → Ω → ℝ)
    (a b : ℝ) (B : ℕ) (σ : ℝ) (batch : ℕ → ℕ) (δ : ℝ) (j : Fin K) (i : ℕ) (ω : Ω) :
    icqQuantLower reward initGuess a b B σ batch δ j i ω =
      icqLCB reward initGuess a b B σ batch δ j i ω - agentConfWidth σ K batch (i + 1) δ := by
  rfl

/-- Upper endpoint $\mathrm{UCB}(j, i, \delta) + U'(i + 1, \delta)$ of the round-`(i + 1)`
quantization interval $L_{i + 1, j}$. -/
noncomputable def icqQuantUpper {Ω : Type u} {K : ℕ}
    (reward : Fin K → ℕ → Ω → ℝ) (initGuess : Fin K → Ω → ℝ)
    (a b : ℝ) (B : ℕ) (σ : ℝ) (batch : ℕ → ℕ) (δ : ℝ) (j : Fin K) (i : ℕ) (ω : Ω) : ℝ :=
  icqUCB reward initGuess a b B σ batch δ j i ω + agentConfWidth σ K batch (i + 1) δ

lemma icqQuantUpper_def {Ω : Type u} {K : ℕ}
    (reward : Fin K → ℕ → Ω → ℝ) (initGuess : Fin K → Ω → ℝ)
    (a b : ℝ) (B : ℕ) (σ : ℝ) (batch : ℕ → ℕ) (δ : ℝ) (j : Fin K) (i : ℕ) (ω : Ω) :
    icqQuantUpper reward initGuess a b B σ batch δ j i ω =
      icqUCB reward initGuess a b B σ batch δ j i ω + agentConfWidth σ K batch (i + 1) δ := by
  rfl

/-- Quantized $B$-bit message $\mathbf{s}_{j, i + 1}$ sent by agent `j` at round `i + 1`
(Algorithm 2, line 4). -/
noncomputable def icqAgentMsg {Ω : Type u} {K : ℕ}
    (reward : Fin K → ℕ → Ω → ℝ) (initGuess : Fin K → Ω → ℝ)
    (a b : ℝ) (B : ℕ) (σ : ℝ) (batch : ℕ → ℕ) (δ : ℝ) (j : Fin K) (i : ℕ) (ω : Ω) :
    BitWord B :=
  icqEnc (empiricalMean reward batch j (i + 1) ω) B
    (icqQuantLower reward initGuess a b B σ batch δ j i ω)
    (icqQuantUpper reward initGuess a b B σ batch δ j i ω)

lemma icqAgentMsg_def {Ω : Type u} {K : ℕ}
    (reward : Fin K → ℕ → Ω → ℝ) (initGuess : Fin K → Ω → ℝ)
    (a b : ℝ) (B : ℕ) (σ : ℝ) (batch : ℕ → ℕ) (δ : ℝ) (j : Fin K) (i : ℕ) (ω : Ω) :
    icqAgentMsg reward initGuess a b B σ batch δ j i ω =
      icqEnc (empiricalMean reward batch j (i + 1) ω) B
        (icqQuantLower reward initGuess a b B σ batch δ j i ω)
        (icqQuantUpper reward initGuess a b B σ batch δ j i ω) := by
  rfl

lemma icqDecodedMean_succ {Ω : Type u} {K : ℕ}
    (reward : Fin K → ℕ → Ω → ℝ) (initGuess : Fin K → Ω → ℝ)
    (a b : ℝ) (B : ℕ) (σ : ℝ) (batch : ℕ → ℕ) (δ : ℝ) (j : Fin K) (i : ℕ) (ω : Ω) :
    icqDecodedMean reward initGuess a b B σ batch δ j (i + 1) ω =
      icqDec B (icqAgentMsg reward initGuess a b B σ batch δ j i ω)
        (icqQuantLower reward initGuess a b B σ batch δ j i ω)
        (icqQuantUpper reward initGuess a b B σ batch δ j i ω) := by
  simp only [icqDecodedMean, icqAgentMsg, icqQuantLower, icqQuantUpper, icqLCB, icqUCB]
  have hlo : icqDecodedMean reward initGuess a b B σ batch δ j i ω -
      learnerConfWidth a b B σ K batch i δ - agentConfWidth σ K batch (i + 1) δ =
      icqDecodedMean reward initGuess a b B σ batch δ j i ω -
      (learnerConfWidth a b B σ K batch i δ + agentConfWidth σ K batch (i + 1) δ) := by ring
  have nhi : icqDecodedMean reward initGuess a b B σ batch δ j i ω +
      learnerConfWidth a b B σ K batch i δ + agentConfWidth σ K batch (i + 1) δ =
      icqDecodedMean reward initGuess a b B σ batch δ j i ω +
      (learnerConfWidth a b B σ K batch i δ + agentConfWidth σ K batch (i + 1) δ) := by ring
  rw [hlo, nhi]

/-- Active arm set $S_i \subseteq \mathrm{Fin}\,K$ maintained by the `ICQ-SE` learner at the end of
round `i` (Algorithm 1, lines 8, 17, 18). Once $|S_i| \le 1$, the algorithm stops and the active
set remains frozen. -/
noncomputable def icqActiveSet {Ω : Type u} {K : ℕ}
    (reward : Fin K → ℕ → Ω → ℝ) (initGuess : Fin K → Ω → ℝ)
    (a b : ℝ) (B : ℕ) (σ : ℝ) (batch : ℕ → ℕ) (δ : ℝ) : ℕ → Ω → Finset (Fin K)
  | 0, _ => Finset.univ
  | i + 1, ω => by
    classical
    let S := icqActiveSet reward initGuess a b B σ batch δ i ω
    exact if S.card ≤ 1 then S
      else S.filter (fun m ↦ ¬ ∃ l ∈ S,
        icqUCB reward initGuess a b B σ batch δ m (i + 1) ω ≤
          icqLCB reward initGuess a b B σ batch δ l (i + 1) ω)

@[simp]
lemma icqActiveSet_zero {Ω : Type u} {K : ℕ}
    (reward : Fin K → ℕ → Ω → ℝ) (initGuess : Fin K → Ω → ℝ)
    (a b : ℝ) (B : ℕ) (σ : ℝ) (batch : ℕ → ℕ) (δ : ℝ) (ω : Ω) :
    icqActiveSet reward initGuess a b B σ batch δ 0 ω = Finset.univ := by
  rfl

lemma icqActiveSet_succ_of_card_le_one {Ω : Type u} {K : ℕ}
    (reward : Fin K → ℕ → Ω → ℝ) (initGuess : Fin K → Ω → ℝ)
    (a b : ℝ) (B : ℕ) (σ : ℝ) (batch : ℕ → ℕ) (δ : ℝ) (i : ℕ) (ω : Ω)
    (hcard : (icqActiveSet reward initGuess a b B σ batch δ i ω).card ≤ 1) :
    icqActiveSet reward initGuess a b B σ batch δ (i + 1) ω =
      icqActiveSet reward initGuess a b B σ batch δ i ω := by
  simp [icqActiveSet, hcard]

lemma mem_icqActiveSet_succ_of_one_lt_card {Ω : Type u} {K : ℕ}
    (reward : Fin K → ℕ → Ω → ℝ) (initGuess : Fin K → Ω → ℝ)
    (a b : ℝ) (B : ℕ) (σ : ℝ) (batch : ℕ → ℕ) (δ : ℝ) (i : ℕ) (ω : Ω)
    (hcard : 1 < (icqActiveSet reward initGuess a b B σ batch δ i ω).card) (m : Fin K) :
    m ∈ icqActiveSet reward initGuess a b B σ batch δ (i + 1) ω ↔
      m ∈ icqActiveSet reward initGuess a b B σ batch δ i ω ∧
        ∀ l ∈ icqActiveSet reward initGuess a b B σ batch δ i ω,
          icqLCB reward initGuess a b B σ batch δ l (i + 1) ω <
            icqUCB reward initGuess a b B σ batch δ m (i + 1) ω := by
  have hnot : ¬ (icqActiveSet reward initGuess a b B σ batch δ i ω).card ≤ 1 := not_le.mpr hcard
  simp [icqActiveSet, hnot]

/-- Communication round complexity $\tau_{r, \delta} \in \mathbb{N}\infty$ of `ICQ-SE`: the
infimum of rounds $i \ge 1$ at which $|S_i| \le 1$ (equal to $\top$ if termination never occurs). -/
noncomputable def icqStopRound {Ω : Type u} {K : ℕ}
    (reward : Fin K → ℕ → Ω → ℝ) (initGuess : Fin K → Ω → ℝ)
    (a b : ℝ) (B : ℕ) (σ : ℝ) (batch : ℕ → ℕ) (δ : ℝ) (ω : Ω) : ℕ∞ :=
  sInf {n : ℕ∞ | ∃ i : ℕ, 1 ≤ i ∧
    (icqActiveSet reward initGuess a b B σ batch δ i ω).card ≤ 1 ∧ n = (i : ℕ∞)}

lemma icqStopRound_def {Ω : Type u} {K : ℕ}
    (reward : Fin K → ℕ → Ω → ℝ) (initGuess : Fin K → Ω → ℝ)
    (a b : ℝ) (B : ℕ) (σ : ℝ) (batch : ℕ → ℕ) (δ : ℝ) (ω : Ω) :
    icqStopRound reward initGuess a b B σ batch δ ω =
      sInf {n : ℕ∞ | ∃ i : ℕ, 1 ≤ i ∧
        (icqActiveSet reward initGuess a b B σ batch δ i ω).card ≤ 1 ∧ n = (i : ℕ∞)} := by
  rfl

/-- Total sample complexity $\tau_\delta \in \mathbb{N}\infty$ of `ICQ-SE` across all active arms
through termination. -/
noncomputable def icqSampleComplexity {Ω : Type u} {K : ℕ}
    (reward : Fin K → ℕ → Ω → ℝ) (initGuess : Fin K → Ω → ℝ)
    (a b : ℝ) (B : ℕ) (σ : ℝ) (batch : ℕ → ℕ) (δ : ℝ) (ω : Ω) : ℕ∞ :=
  let R := icqStopRound reward initGuess a b B σ batch δ ω
  if R = ⊤ then ⊤
  else ((∑ r ∈ Finset.Icc 1 R.toNat,
    (icqActiveSet reward initGuess a b B σ batch δ (r - 1) ω).card * batch r : ℕ) : ℕ∞)

lemma icqSampleComplexity_def {Ω : Type u} {K : ℕ}
    (reward : Fin K → ℕ → Ω → ℝ) (initGuess : Fin K → Ω → ℝ)
    (a b : ℝ) (B : ℕ) (σ : ℝ) (batch : ℕ → ℕ) (δ : ℝ) (ω : Ω) :
    icqSampleComplexity reward initGuess a b B σ batch δ ω =
      let R := icqStopRound reward initGuess a b B σ batch δ ω
      if R = ⊤ then ⊤
      else ((∑ r ∈ Finset.Icc 1 R.toNat,
        (icqActiveSet reward initGuess a b B σ batch δ (r - 1) ω).card * batch r : ℕ) : ℕ∞) := by
  rfl

/-- Total bit complexity $B_\delta \in \mathbb{N}\infty$ of `ICQ-SE` across all active agents
through termination ($B$ bits per active agent in each round). -/
noncomputable def icqBitComplexity {Ω : Type u} {K : ℕ}
    (reward : Fin K → ℕ → Ω → ℝ) (initGuess : Fin K → Ω → ℝ)
    (a b : ℝ) (B : ℕ) (σ : ℝ) (batch : ℕ → ℕ) (δ : ℝ) (ω : Ω) : ℕ∞ :=
  let R := icqStopRound reward initGuess a b B σ batch δ ω
  if R = ⊤ then ⊤
  else ((∑ r ∈ Finset.Icc 1 R.toNat,
    (icqActiveSet reward initGuess a b B σ batch δ (r - 1) ω).card * B : ℕ) : ℕ∞)

lemma icqBitComplexity_def {Ω : Type u} {K : ℕ}
    (reward : Fin K → ℕ → Ω → ℝ) (initGuess : Fin K → Ω → ℝ)
    (a b : ℝ) (B : ℕ) (σ : ℝ) (batch : ℕ → ℕ) (δ : ℝ) (ω : Ω) :
    icqBitComplexity reward initGuess a b B σ batch δ ω =
      let R := icqStopRound reward initGuess a b B σ batch δ ω
      if R = ⊤ then ⊤
      else ((∑ r ∈ Finset.Icc 1 R.toNat,
        (icqActiveSet reward initGuess a b B σ batch δ (r - 1) ω).card * B : ℕ) : ℕ∞) := by
  rfl

/-- Recommended arm $J_{\tau_\delta} \in \mathrm{Fin}\,K$ returned by `ICQ-SE` upon termination
(Algorithm 1, line 20: the unique remaining arm in $S_{\tau_{r, \delta}}$). -/
noncomputable def icqRecommendedArm {Ω : Type u} {K : ℕ} [NeZero K]
    (reward : Fin K → ℕ → Ω → ℝ) (initGuess : Fin K → Ω → ℝ)
    (a b : ℝ) (B : ℕ) (σ : ℝ) (batch : ℕ → ℕ) (δ : ℝ) (ω : Ω) : Fin K :=
  let R := icqStopRound reward initGuess a b B σ batch δ ω
  if R = ⊤ then 0
  else
    let S := icqActiveSet reward initGuess a b B σ batch δ R.toNat ω
    if hne : S.Nonempty then S.min' hne else 0

lemma icqRecommendedArm_def {Ω : Type u} {K : ℕ} [NeZero K]
    (reward : Fin K → ℕ → Ω → ℝ) (initGuess : Fin K → Ω → ℝ)
    (a b : ℝ) (B : ℕ) (σ : ℝ) (batch : ℕ → ℕ) (δ : ℝ) (ω : Ω) :
    icqRecommendedArm reward initGuess a b B σ batch δ ω =
      let R := icqStopRound reward initGuess a b B σ batch δ ω
      if R = ⊤ then 0
      else
        let S := icqActiveSet reward initGuess a b B σ batch δ R.toNat ω
        if hne : S.Nonempty then S.min' hne else 0 := by
  rfl

/-! ### Unquantized batched Successive Elimination (`SE`) baseline -/

/-- Unquantized `SE` lower confidence bound $\hat{\mu}_{j, i} - U'(i, \delta)$. -/
noncomputable def seLCB {Ω : Type u} {K : ℕ}
    (reward : Fin K → ℕ → Ω → ℝ) (σ : ℝ) (batch : ℕ → ℕ) (δ : ℝ)
    (j : Fin K) (i : ℕ) (ω : Ω) : ℝ :=
  empiricalMean reward batch j i ω - agentConfWidth σ K batch i δ

@[simp]
lemma seLCB_apply {Ω : Type u} {K : ℕ}
    (reward : Fin K → ℕ → Ω → ℝ) (σ : ℝ) (batch : ℕ → ℕ) (δ : ℝ)
    (j : Fin K) (i : ℕ) (ω : Ω) :
    seLCB reward σ batch δ j i ω =
      empiricalMean reward batch j i ω - agentConfWidth σ K batch i δ := by
  rfl

/-- Unquantized `SE` upper confidence bound $\hat{\mu}_{j, i} + U'(i, \delta)$. -/
noncomputable def seUCB {Ω : Type u} {K : ℕ}
    (reward : Fin K → ℕ → Ω → ℝ) (σ : ℝ) (batch : ℕ → ℕ) (δ : ℝ)
    (j : Fin K) (i : ℕ) (ω : Ω) : ℝ :=
  empiricalMean reward batch j i ω + agentConfWidth σ K batch i δ

@[simp]
lemma seUCB_apply {Ω : Type u} {K : ℕ}
    (reward : Fin K → ℕ → Ω → ℝ) (σ : ℝ) (batch : ℕ → ℕ) (δ : ℝ)
    (j : Fin K) (i : ℕ) (ω : Ω) :
    seUCB reward σ batch δ j i ω =
      empiricalMean reward batch j i ω + agentConfWidth σ K batch i δ := by
  rfl

/-- Active arm set maintained by unquantized batched `SE` at the end of round `i`. -/
noncomputable def seActiveSet {Ω : Type u} {K : ℕ}
    (reward : Fin K → ℕ → Ω → ℝ) (σ : ℝ) (batch : ℕ → ℕ) (δ : ℝ) : ℕ → Ω → Finset (Fin K)
  | 0, _ => Finset.univ
  | i + 1, ω => by
    classical
    let S := seActiveSet reward σ batch δ i ω
    exact if S.card ≤ 1 then S
      else S.filter (fun m ↦ ¬ ∃ l ∈ S,
        seUCB reward σ batch δ m (i + 1) ω ≤ seLCB reward σ batch δ l (i + 1) ω)

@[simp]
lemma seActiveSet_zero {Ω : Type u} {K : ℕ}
    (reward : Fin K → ℕ → Ω → ℝ) (σ : ℝ) (batch : ℕ → ℕ) (δ : ℝ) (ω : Ω) :
    seActiveSet reward σ batch δ 0 ω = Finset.univ := by
  rfl

lemma seActiveSet_succ_of_card_le_one {Ω : Type u} {K : ℕ}
    (reward : Fin K → ℕ → Ω → ℝ) (σ : ℝ) (batch : ℕ → ℕ) (δ : ℝ) (i : ℕ) (ω : Ω)
    (hcard : (seActiveSet reward σ batch δ i ω).card ≤ 1) :
    seActiveSet reward σ batch δ (i + 1) ω = seActiveSet reward σ batch δ i ω := by
  simp [seActiveSet, hcard]

lemma mem_seActiveSet_succ_of_one_lt_card {Ω : Type u} {K : ℕ}
    (reward : Fin K → ℕ → Ω → ℝ) (σ : ℝ) (batch : ℕ → ℕ) (δ : ℝ) (i : ℕ) (ω : Ω)
    (hcard : 1 < (seActiveSet reward σ batch δ i ω).card) (m : Fin K) :
    m ∈ seActiveSet reward σ batch δ (i + 1) ω ↔
      m ∈ seActiveSet reward σ batch δ i ω ∧
        ∀ l ∈ seActiveSet reward σ batch δ i ω,
          seLCB reward σ batch δ l (i + 1) ω < seUCB reward σ batch δ m (i + 1) ω := by
  have hnot : ¬ (seActiveSet reward σ batch δ i ω).card ≤ 1 := not_le.mpr hcard
  simp [seActiveSet, hnot]

/-- Communication round complexity $\tau_{r, \delta}^{\mathrm{SE}} \in \mathbb{N}\infty$ of
unquantized batched `SE`. -/
noncomputable def seStopRound {Ω : Type u} {K : ℕ}
    (reward : Fin K → ℕ → Ω → ℝ) (σ : ℝ) (batch : ℕ → ℕ) (δ : ℝ) (ω : Ω) : ℕ∞ :=
  sInf {n : ℕ∞ | ∃ i : ℕ, 1 ≤ i ∧
    (seActiveSet reward σ batch δ i ω).card ≤ 1 ∧ n = (i : ℕ∞)}

lemma seStopRound_def {Ω : Type u} {K : ℕ}
    (reward : Fin K → ℕ → Ω → ℝ) (σ : ℝ) (batch : ℕ → ℕ) (δ : ℝ) (ω : Ω) :
    seStopRound reward σ batch δ ω =
      sInf {n : ℕ∞ | ∃ i : ℕ, 1 ≤ i ∧
        (seActiveSet reward σ batch δ i ω).card ≤ 1 ∧ n = (i : ℕ∞)} := by
  rfl

/-- Total sample complexity $\tau_\delta^{\mathrm{SE}} \in \mathbb{N}\infty$ of unquantized
batched `SE`. -/
noncomputable def seSampleComplexity {Ω : Type u} {K : ℕ}
    (reward : Fin K → ℕ → Ω → ℝ) (σ : ℝ) (batch : ℕ → ℕ) (δ : ℝ) (ω : Ω) : ℕ∞ :=
  let R := seStopRound reward σ batch δ ω
  if R = ⊤ then ⊤
  else ((∑ r ∈ Finset.Icc 1 R.toNat,
    (seActiveSet reward σ batch δ (r - 1) ω).card * batch r : ℕ) : ℕ∞)

lemma seSampleComplexity_def {Ω : Type u} {K : ℕ}
    (reward : Fin K → ℕ → Ω → ℝ) (σ : ℝ) (batch : ℕ → ℕ) (δ : ℝ) (ω : Ω) :
    seSampleComplexity reward σ batch δ ω =
      let R := seStopRound reward σ batch δ ω
      if R = ⊤ then ⊤
      else ((∑ r ∈ Finset.Icc 1 R.toNat,
        (seActiveSet reward σ batch δ (r - 1) ω).card * batch r : ℕ) : ℕ∞) := by
  rfl

/-- Recommended arm $J_{\tau_\delta}^{\mathrm{SE}} \in \mathrm{Fin}\,K$ returned by unquantized
batched `SE`. -/
noncomputable def seRecommendedArm {Ω : Type u} {K : ℕ} [NeZero K]
    (reward : Fin K → ℕ → Ω → ℝ) (σ : ℝ) (batch : ℕ → ℕ) (δ : ℝ) (ω : Ω) : Fin K :=
  let R := seStopRound reward σ batch δ ω
  if R = ⊤ then 0
  else
    let S := seActiveSet reward σ batch δ R.toNat ω
    if hne : S.Nonempty then S.min' hne else 0

lemma seRecommendedArm_def {Ω : Type u} {K : ℕ} [NeZero K]
    (reward : Fin K → ℕ → Ω → ℝ) (σ : ℝ) (batch : ℕ → ℕ) (δ : ℝ) (ω : Ω) :
    seRecommendedArm reward σ batch δ ω =
      let R := seStopRound reward σ batch δ ω
      if R = ⊤ then 0
      else
        let S := seActiveSet reward σ batch δ R.toNat ω
        if hne : S.Nonempty then S.min' hne else 0 := by
  rfl

end Papers.arxiv_2305_00528

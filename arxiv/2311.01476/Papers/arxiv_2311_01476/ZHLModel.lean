module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fangyuan Lin, "Applications of the Theory
   of Aggregated Markov Processes in Stochastic Learning Theory", arXiv:2311.01476 (v1),
   https://arxiv.org/abs/2311.01476. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Topology.UnitInterval
public import Papers.arxiv_2311_01476.AggregatedMarkov
public import Papers.arxiv_2311_01476.Defs

/-!
# Zeaman–House–Lovejoy (ZHL) T-Maze Model: Probabilities, Cancellation, and Random System

This module formalizes the single-trial outcome probabilities, the conditioning cancellation of the
position-bias coordinate $Z_n = \Pr(L \mid \mathrm{pos})$, and the full and reduced random systems
with complete connections for the Zeaman–House–Lovejoy (ZHL) T-maze model in Fangyuan Lin,
*Applications of the Theory of Aggregated Markov Processes in Stochastic Learning Theory*
(`arXiv:2311.01476v1`), Section 2.1 (`main.tex:200-259`).

## Main definitions

* `Papers.«arxiv-2311.01476».zhlCondChoiceGivenBrReal`, `zhlCondChoiceGivenPosReal`:
  brightness- and position-conditioned arm choice probabilities.
* `Papers.«arxiv-2311.01476».zhlEventProbReal`, `zhlEventProb`, `zhlReducedEventProbReal`,
  `zhlReducedEventProb`, `zhlEventKernel`, `zhlReducedEventKernel`: full and reduced single-trial
  outcome probabilities and Markov event transition kernels.
* `Papers.«arxiv-2311.01476».zhlRandomSystem`, `zhlReducedRandomSystem`, `zhlStateKernel`,
  `zhlReducedStateKernel`: 3D and 2D ZHL random systems with complete connections (with open-unit
  learning rates $\phi_1, \dots, \phi_4, \theta_1, \theta_2, \psi_1, \psi_2 \in (0, 1)$) and their
  state transition kernels.

## Main results

* `Papers.«arxiv-2311.01476».zhl_cond_white_given_pos_eq_half`,
  `Papers.«arxiv-2311.01476».zhl_cond_black_given_pos_eq_half`,
  `Papers.«arxiv-2311.01476».zhlEventKernel_cond_pos_white`,
  `Papers.«arxiv-2311.01476».zhlEventKernel_cond_pos_black`,
  `Papers.«arxiv-2311.01476».zhlEventKernel_cond_br_black`: measure-theoretic conditional
  identities $\Pr(W_n \mid X_n, \mathrm{pos}) = \Pr(B_n \mid X_n, \mathrm{pos}) = \tfrac{1}{2}$
  and $\Pr(B_n \mid X_n, \mathrm{br}) = Y_n$ via cancellation of $Z_n$ across $S_n$.
* `Papers.«arxiv-2311.01476».zhlEventKernel_map_zhlEventProj`: event kernel intertwining
  $(\mathrm{zhlEventKernel}\ x).\mathrm{map}\ \Psi = \mathrm{zhlReducedEventKernel}(\Phi(x))$.
* `Papers.«arxiv-2311.01476».zhl_stateEventChainLaw_ae_update`,
  `Papers.«arxiv-2311.01476».zhl_stateEventChainLaw_condExp_pos_choice`: almost-sure trial update
  and conditional expectation cancellation under the ZHL path law.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal unitInterval

namespace Papers.arxiv_2311_01476

/-! ### Trial Outcome Probabilities & Conditioning Cancellation of $Z_n$ -/

/-- Conditional probability $\Pr(R_n = r \mid X_n, A_n = \mathrm{br}, S_n = s)$ of choosing arm
$r \in \{B, W\}$ when the rat attends to brightness ($\mathrm{br}$) with $Y_n = y$. -/
def zhlCondChoiceGivenBrReal (y : unitInterval) (r : ArmChoice) : ℝ :=
  match r with
  | .black => (y : ℝ)
  | .white => 1 - (y : ℝ)

/-- Explicit formula for `zhlCondChoiceGivenBrReal`. -/
theorem zhlCondChoiceGivenBrReal_def (y : unitInterval) (r : ArmChoice) :
    zhlCondChoiceGivenBrReal y r =
      match r with | .black => (y : ℝ) | .white => 1 - (y : ℝ) := by rfl

/-- Given attention to brightness, the conditional probability of choosing the black arm is $y$. -/
@[simp]
theorem zhlCondChoiceGivenBrReal_black (y : unitInterval) :
    zhlCondChoiceGivenBrReal y .black = (y : ℝ) := by rfl

/-- Given attention to brightness, the conditional probability of choosing the white arm is
$1 - y$. -/
@[simp]
theorem zhlCondChoiceGivenBrReal_white (y : unitInterval) :
    zhlCondChoiceGivenBrReal y .white = 1 - (y : ℝ) := by rfl

/-- The brightness-conditioned choice probabilities are nonnegative. -/
theorem zhlCondChoiceGivenBrReal_nonneg (y : unitInterval) (r : ArmChoice) :
    0 ≤ zhlCondChoiceGivenBrReal y r := by
  cases r
  · exact unitInterval.nonneg y
  · exact unitInterval.one_sub_nonneg y

/-- For any $y \in [0, 1]$, the brightness-conditioned choice probabilities sum to $1$. -/
@[simp]
theorem sum_zhlCondChoiceGivenBrReal (y : unitInterval) :
    ∑ r : ArmChoice, zhlCondChoiceGivenBrReal y r = 1 := by rw [sum_armChoice]; simp

/-- Conditional probability $\Pr(R_n = r \mid X_n, A_n = \mathrm{pos}, S_n = s)$ of choosing arm
$r \in \{B, W\}$ when the rat attends to position ($\mathrm{pos}$) with left-arm probability
$Z_n = z = \Pr(L \mid \mathrm{pos})$ under arm configuration $s \in \{(W, B), (B, W)\}$. -/
def zhlCondChoiceGivenPosReal (z : unitInterval) (s : ArmConfig) (r : ArmChoice) : ℝ :=
  match s, r with
  | .whiteLeftBlackRight, .white => (z : ℝ)
  | .whiteLeftBlackRight, .black => 1 - (z : ℝ)
  | .blackLeftWhiteRight, .black => (z : ℝ)
  | .blackLeftWhiteRight, .white => 1 - (z : ℝ)

/-- Explicit formula for `zhlCondChoiceGivenPosReal`. -/
theorem zhlCondChoiceGivenPosReal_def (z : unitInterval) (s : ArmConfig) (r : ArmChoice) :
    zhlCondChoiceGivenPosReal z s r =
      match s, r with
      | .whiteLeftBlackRight, .white => (z : ℝ)
      | .whiteLeftBlackRight, .black => 1 - (z : ℝ)
      | .blackLeftWhiteRight, .black => (z : ℝ)
      | .blackLeftWhiteRight, .white => 1 - (z : ℝ) := by rfl

/-- Under $(W, B)$ and $\mathrm{pos}$, choosing $W$ (left arm) has probability $z$. -/
@[simp]
theorem zhlCondChoiceGivenPosReal_whiteLeft_white (z : unitInterval) :
    zhlCondChoiceGivenPosReal z .whiteLeftBlackRight .white = (z : ℝ) := by rfl

/-- Under $(W, B)$ and $\mathrm{pos}$, choosing $B$ (right arm) has probability $1 - z$. -/
@[simp]
theorem zhlCondChoiceGivenPosReal_whiteLeft_black (z : unitInterval) :
    zhlCondChoiceGivenPosReal z .whiteLeftBlackRight .black = 1 - (z : ℝ) := by rfl

/-- Under $(B, W)$ and $\mathrm{pos}$, choosing $B$ (left arm) has probability $z$. -/
@[simp]
theorem zhlCondChoiceGivenPosReal_blackLeft_black (z : unitInterval) :
    zhlCondChoiceGivenPosReal z .blackLeftWhiteRight .black = (z : ℝ) := by rfl

/-- Under $(B, W)$ and $\mathrm{pos}$, choosing $W$ (right arm) has probability $1 - z$. -/
@[simp]
theorem zhlCondChoiceGivenPosReal_blackLeft_white (z : unitInterval) :
    zhlCondChoiceGivenPosReal z .blackLeftWhiteRight .white = 1 - (z : ℝ) := by rfl

/-- The position-conditioned choice probabilities are nonnegative. -/
theorem zhlCondChoiceGivenPosReal_nonneg (z : unitInterval) (s : ArmConfig) (r : ArmChoice) :
    0 ≤ zhlCondChoiceGivenPosReal z s r := by
  cases s <;> cases r
  · exact unitInterval.one_sub_nonneg z
  · exact unitInterval.nonneg z
  · exact unitInterval.nonneg z
  · exact unitInterval.one_sub_nonneg z

/-- For any $z \in [0, 1]$ and configuration $s$, the position-conditioned choice probabilities sum
to $1$. -/
@[simp]
theorem sum_armChoice_zhlCondChoiceGivenPosReal (z : unitInterval) (s : ArmConfig) :
    ∑ r : ArmChoice, zhlCondChoiceGivenPosReal z s r = 1 := by
  rw [sum_armChoice]; cases s <;> simp

/-- **Conditioning calculation for choosing the white arm given attention to position.**
By conditioning on the uniform position $S_n \in \{(W, B), (B, W)\}$ of the white and black arms,
$\Pr(W_n \mid X_n, \mathrm{pos}) = Z_n \cdot \tfrac{1}{2} + (1 - Z_n) \cdot \tfrac{1}{2}
= \tfrac{1}{2}$, independent of $Z_n$. -/
theorem zhl_cond_white_given_pos_eq_half (z : unitInterval) :
    zhlCondChoiceGivenPosReal z .whiteLeftBlackRight .white * (1 / 2 : ℝ) +
      zhlCondChoiceGivenPosReal z .blackLeftWhiteRight .white * (1 / 2 : ℝ) = 1 / 2 := by
  simp only [zhlCondChoiceGivenPosReal_whiteLeft_white, zhlCondChoiceGivenPosReal_blackLeft_white]
  ring

/-- **Conditioning calculation for choosing the black arm given attention to position.**
By conditioning on the uniform position $S_n \in \{(W, B), (B, W)\}$ of the white and black arms,
$\Pr(B_n \mid X_n, \mathrm{pos}) = (1 - Z_n) \cdot \tfrac{1}{2} + Z_n \cdot \tfrac{1}{2}
= \tfrac{1}{2}$, independent of $Z_n$. -/
theorem zhl_cond_black_given_pos_eq_half (z : unitInterval) :
    zhlCondChoiceGivenPosReal z .whiteLeftBlackRight .black * (1 / 2 : ℝ) +
      zhlCondChoiceGivenPosReal z .blackLeftWhiteRight .black * (1 / 2 : ℝ) = 1 / 2 := by
  simp only [zhlCondChoiceGivenPosReal_whiteLeft_black, zhlCondChoiceGivenPosReal_blackLeft_black]
  ring

/-- For either arm choice $r \in \{B, W\}$, averaging `zhlCondChoiceGivenPosReal z s r` against the
uniform distribution $\Pr(S_n = s) = 1/2$ cancels $z$ and yields $1/2$. -/
theorem sum_armConfig_zhlCondChoiceGivenPosReal_mul_half (z : unitInterval) (r : ArmChoice) :
    ∑ s : ArmConfig, zhlCondChoiceGivenPosReal z s r * (1 / 2 : ℝ) = 1 / 2 := by
  rw [sum_armConfig]
  cases r
  · exact zhl_cond_black_given_pos_eq_half z
  · exact zhl_cond_white_given_pos_eq_half z

/-- Real-valued single-trial probability $\Pr(E_n = (s, a, r) \mid X_n = ((v, y), z))$ of observing
full trial outcome $e = (s, a, r) \in \mathrm{ZHLEvent}$ from state $x = ((v, y), z)$. -/
def zhlEventProbReal (x : ZHLState) (e : ZHLEvent) : ℝ :=
  match e.2.1 with
  | .br => (1 / 2 : ℝ) * (x.1.1 : ℝ) * zhlCondChoiceGivenBrReal x.1.2 e.2.2
  | .pos => (1 / 2 : ℝ) * (1 - (x.1.1 : ℝ)) * zhlCondChoiceGivenPosReal x.2 e.1 e.2.2

/-- Explicit formula for `zhlEventProbReal`. -/
theorem zhlEventProbReal_def (x : ZHLState) (e : ZHLEvent) :
    zhlEventProbReal x e =
      match e.2.1 with
      | .br => (1 / 2 : ℝ) * (x.1.1 : ℝ) * zhlCondChoiceGivenBrReal x.1.2 e.2.2
      | .pos => (1 / 2 : ℝ) * (1 - (x.1.1 : ℝ)) * zhlCondChoiceGivenPosReal x.2 e.1 e.2.2 := by
  rfl

/-- Single-trial probability when $A_n = \mathrm{br}$. -/
@[simp]
theorem zhlEventProbReal_br (x : ZHLState) (s : ArmConfig) (r : ArmChoice) :
    zhlEventProbReal x (s, .br, r) =
      (1 / 2 : ℝ) * (x.1.1 : ℝ) * zhlCondChoiceGivenBrReal x.1.2 r := by rfl

/-- Single-trial probability when $A_n = \mathrm{pos}$. -/
@[simp]
theorem zhlEventProbReal_pos (x : ZHLState) (s : ArmConfig) (r : ArmChoice) :
    zhlEventProbReal x (s, .pos, r) =
      (1 / 2 : ℝ) * (1 - (x.1.1 : ℝ)) * zhlCondChoiceGivenPosReal x.2 s r := by rfl

/-- For every state $x$ and event $e$, `zhlEventProbReal x e` is nonnegative. -/
theorem zhlEventProbReal_nonneg (x : ZHLState) (e : ZHLEvent) :
    0 ≤ zhlEventProbReal x e := by
  rcases e with ⟨s, a, r⟩
  cases a
  · exact mul_nonneg (mul_nonneg (by positivity) (unitInterval.nonneg x.1.1))
      (zhlCondChoiceGivenBrReal_nonneg x.1.2 r)
  · exact mul_nonneg (mul_nonneg (by positivity) (unitInterval.one_sub_nonneg x.1.1))
      (zhlCondChoiceGivenPosReal_nonneg x.2 s r)

/-- Real-valued single-trial probability $\Pr((A_n, R_n) = (a, r) \mid (V_n, Y_n) = (v, y))$ of
observing reduced event $ar = (a, r)$ from reduced state $vy = (v, y)$: $v y$ on $(\mathrm{br}, B)$,
$v(1 - y)$ on $(\mathrm{br}, W)$, and $(1 - v)/2$ on $(\mathrm{pos}, B)$ and $(\mathrm{pos}, W)$. -/
def zhlReducedEventProbReal (vy : ZHLReducedState) (ar : ZHLReducedEvent) : ℝ :=
  match ar.1 with
  | .br => (vy.1 : ℝ) * zhlCondChoiceGivenBrReal vy.2 ar.2
  | .pos => (1 - (vy.1 : ℝ)) * (1 / 2 : ℝ)

/-- Explicit formula for `zhlReducedEventProbReal`. -/
theorem zhlReducedEventProbReal_def (vy : ZHLReducedState) (ar : ZHLReducedEvent) :
    zhlReducedEventProbReal vy ar =
      match ar.1 with
      | .br => (vy.1 : ℝ) * zhlCondChoiceGivenBrReal vy.2 ar.2
      | .pos => (1 - (vy.1 : ℝ)) * (1 / 2 : ℝ) := by rfl

/-- Reduced event probability when $A_n = \mathrm{br}$. -/
@[simp]
theorem zhlReducedEventProbReal_br (vy : ZHLReducedState) (r : ArmChoice) :
    zhlReducedEventProbReal vy (.br, r) = (vy.1 : ℝ) * zhlCondChoiceGivenBrReal vy.2 r := by rfl

/-- Reduced event probability when $A_n = \mathrm{pos}$. -/
@[simp]
theorem zhlReducedEventProbReal_pos (vy : ZHLReducedState) (r : ArmChoice) :
    zhlReducedEventProbReal vy (.pos, r) = (1 - (vy.1 : ℝ)) * (1 / 2 : ℝ) := by rfl

/-- For every reduced state $vy$ and reduced event $ar$, `zhlReducedEventProbReal vy ar` is
nonnegative. -/
theorem zhlReducedEventProbReal_nonneg (vy : ZHLReducedState) (ar : ZHLReducedEvent) :
    0 ≤ zhlReducedEventProbReal vy ar := by
  rcases ar with ⟨a, r⟩
  cases a
  · exact mul_nonneg (unitInterval.nonneg vy.1) (zhlCondChoiceGivenBrReal_nonneg vy.2 r)
  · exact mul_nonneg (unitInterval.one_sub_nonneg vy.1) (by positivity)

/-- **Marginalization over arm configuration $S_n$ eliminates $Z_n$.** Summing `zhlEventProbReal`
over $s \in \{(W, B), (B, W)\}$ produces `zhlReducedEventProbReal x.1 ar`, independent of $z$. -/
theorem sum_armConfig_zhlEventProbReal (x : ZHLState) (ar : ZHLReducedEvent) :
    ∑ s : ArmConfig, zhlEventProbReal x (s, ar) = zhlReducedEventProbReal x.1 ar := by
  rcases ar with ⟨a, r⟩
  rw [sum_armConfig]
  cases a <;> cases r <;> simp <;> ring

/-- For every reduced state $vy$, the reduced trial outcome probabilities sum to $1$. -/
@[simp]
theorem sum_zhlReducedEventProbReal (vy : ZHLReducedState) :
    ∑ ar : ZHLReducedEvent, zhlReducedEventProbReal vy ar = 1 := by
  rw [Fintype.sum_prod_type, sum_attention, sum_armChoice, sum_armChoice]
  simp; ring

/-- For every state $x$, the full trial outcome probabilities over `ZHLEvent` sum to $1$. -/
@[simp]
theorem sum_zhlEventProbReal (x : ZHLState) :
    ∑ e : ZHLEvent, zhlEventProbReal x e = 1 := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [sum_armConfig_zhlEventProbReal, sum_zhlReducedEventProbReal]

/-- For each fixed trial event $e$, `x ↦ zhlEventProbReal x e` is measurable. -/
theorem measurable_zhlEventProbReal (e : ZHLEvent) :
    Measurable (fun x : ZHLState ↦ zhlEventProbReal x e) := by
  rcases e with ⟨s, a, r⟩
  unfold zhlEventProbReal zhlCondChoiceGivenBrReal zhlCondChoiceGivenPosReal
  cases a <;> cases r <;> cases s <;> fun_prop

/-- For each fixed reduced event $ar$, `vy ↦ zhlReducedEventProbReal vy ar` is measurable. -/
theorem measurable_zhlReducedEventProbReal (ar : ZHLReducedEvent) :
    Measurable (fun vy : ZHLReducedState ↦ zhlReducedEventProbReal vy ar) := by
  rcases ar with ⟨a, r⟩
  unfold zhlReducedEventProbReal zhlCondChoiceGivenBrReal
  cases a <;> cases r <;> fun_prop

/-- Extended-nonnegative-real single-trial probability $\Pr(E_n = e \mid X_n = x)$ in
$\mathbb{R}_{\ge 0}^\infty$. -/
def zhlEventProb (x : ZHLState) (e : ZHLEvent) : ℝ≥0∞ :=
  ENNReal.ofReal (zhlEventProbReal x e)

/-- Explicit formula for `zhlEventProb`. -/
theorem zhlEventProb_def (x : ZHLState) (e : ZHLEvent) :
    zhlEventProb x e = ENNReal.ofReal (zhlEventProbReal x e) := by rfl

/-- Extended-nonnegative-real reduced trial probability $\Pr((A_n, R_n) = ar \mid (V_n, Y_n) = vy)$
in $\mathbb{R}_{\ge 0}^\infty$. -/
def zhlReducedEventProb (vy : ZHLReducedState) (ar : ZHLReducedEvent) : ℝ≥0∞ :=
  ENNReal.ofReal (zhlReducedEventProbReal vy ar)

/-- Explicit formula for `zhlReducedEventProb`. -/
theorem zhlReducedEventProb_def (vy : ZHLReducedState) (ar : ZHLReducedEvent) :
    zhlReducedEventProb vy ar = ENNReal.ofReal (zhlReducedEventProbReal vy ar) := by rfl

/-- For each fixed event $e$, `x ↦ zhlEventProb x e` is measurable. -/
theorem measurable_zhlEventProb (e : ZHLEvent) :
    Measurable (fun x : ZHLState ↦ zhlEventProb x e) :=
  ENNReal.measurable_ofReal.comp (measurable_zhlEventProbReal e)

/-- For each fixed reduced event $ar$, `vy ↦ zhlReducedEventProb vy ar` is measurable. -/
theorem measurable_zhlReducedEventProb (ar : ZHLReducedEvent) :
    Measurable (fun vy : ZHLReducedState ↦ zhlReducedEventProb vy ar) :=
  ENNReal.measurable_ofReal.comp (measurable_zhlReducedEventProbReal ar)

/-- Summing `zhlEventProb x (s, ar)` over $s \in \mathrm{ArmConfig}$ yields
`zhlReducedEventProb x.1 ar`. -/
theorem sum_armConfig_zhlEventProb (x : ZHLState) (ar : ZHLReducedEvent) :
    ∑ s : ArmConfig, zhlEventProb x (s, ar) = zhlReducedEventProb x.1 ar := by
  unfold zhlEventProb zhlReducedEventProb
  rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ ↦ zhlEventProbReal_nonneg x (s, ar)),
    sum_armConfig_zhlEventProbReal]

/-- For every state $x \in \mathrm{ZHLState}$, `∑ e, zhlEventProb x e = 1`. -/
@[simp]
theorem sum_zhlEventProb (x : ZHLState) :
    ∑ e : ZHLEvent, zhlEventProb x e = 1 := by
  unfold zhlEventProb
  rw [← ENNReal.ofReal_sum_of_nonneg (fun e _ ↦ zhlEventProbReal_nonneg x e),
    sum_zhlEventProbReal, ENNReal.ofReal_one]

/-- For every reduced state $vy \in \mathrm{ZHLReducedState}$,
`∑ ar, zhlReducedEventProb vy ar = 1`. -/
@[simp]
theorem sum_zhlReducedEventProb (vy : ZHLReducedState) :
    ∑ ar : ZHLReducedEvent, zhlReducedEventProb vy ar = 1 := by
  unfold zhlReducedEventProb
  rw [← ENNReal.ofReal_sum_of_nonneg (fun ar _ ↦ zhlReducedEventProbReal_nonneg vy ar),
    sum_zhlReducedEventProbReal, ENNReal.ofReal_one]

/-! ### Finite Discrete Trial Event Kernels & Intertwining (`main.tex:205-250`) -/

private def finiteDiscreteKernel {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [Fintype β] (w : α → β → ℝ≥0∞) (hw : ∀ b : β, Measurable (fun a ↦ w a b)) :
    Kernel α β where
  toFun a := ∑ b : β, w a b • Measure.dirac b
  measurable' := Measure.measurable_of_measurable_coe _ fun s _ ↦ by
    have hcoe : (fun a ↦ (∑ b : β, w a b • Measure.dirac b) s) =
        fun a ↦ ∑ b : β, w a b * Measure.dirac b s := by funext a; simp
    rw [hcoe]
    exact Finset.measurable_sum Finset.univ fun b _ ↦ (hw b).mul measurable_const

private theorem finiteDiscreteKernel_apply {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [Fintype β] (w : α → β → ℝ≥0∞) (hw : ∀ b : β, Measurable (fun a ↦ w a b)) (a : α) :
    finiteDiscreteKernel w hw a = ∑ b : β, w a b • Measure.dirac b := by rfl

private theorem finiteDiscreteKernel_apply_singleton {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [Fintype β] [MeasurableSingletonClass β]
    (w : α → β → ℝ≥0∞) (hw : ∀ b : β, Measurable (fun a ↦ w a b)) (a : α) (b : β) :
    finiteDiscreteKernel w hw a {b} = w a b := by
  classical
  rw [finiteDiscreteKernel_apply]
  have hcoe : (∑ b' : β, w a b' • Measure.dirac b') {b} =
      ∑ b' : β, w a b' * Measure.dirac b' {b} := by simp
  rw [hcoe, Finset.sum_eq_single b]
  · simp [Measure.dirac_apply' _ (measurableSet_singleton b)]
  · intro b' _ hb'
    rw [Measure.dirac_apply' _ (measurableSet_singleton b),
      Set.indicator_of_notMem (by simp [hb']), mul_zero]
  · intro hb; exact False.elim (hb (Finset.mem_univ b))

private theorem isMarkovKernel_finiteDiscreteKernel {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [Fintype β] (w : α → β → ℝ≥0∞)
    (hw : ∀ b : β, Measurable (fun a ↦ w a b)) (hsum : ∀ a : α, ∑ b : β, w a b = 1) :
    IsMarkovKernel (finiteDiscreteKernel w hw) :=
  ⟨fun a ↦ ⟨by rw [finiteDiscreteKernel_apply]; simp [hsum a]⟩⟩

/-- The Markov event transition kernel $P : \mathrm{Kernel}\ \mathrm{ZHLState}\ \mathrm{ZHLEvent}$
assigning probability `zhlEventProb x e` to each trial outcome $e = (s, a, r)$ from state $x$. -/
def zhlEventKernel : Kernel ZHLState ZHLEvent :=
  finiteDiscreteKernel zhlEventProb measurable_zhlEventProb

/-- Evaluating `zhlEventKernel` at state $x$ yields the weighted sum of Dirac point masses. -/
theorem zhlEventKernel_apply (x : ZHLState) :
    zhlEventKernel x = ∑ e : ZHLEvent, zhlEventProb x e • Measure.dirac e := by rfl

/-- The measure assigned by `zhlEventKernel x` to `{e}` is `zhlEventProb x e`. -/
@[simp]
theorem zhlEventKernel_apply_singleton (x : ZHLState) (e : ZHLEvent) :
    zhlEventKernel x {e} = zhlEventProb x e :=
  finiteDiscreteKernel_apply_singleton zhlEventProb measurable_zhlEventProb x e

instance : IsMarkovKernel zhlEventKernel :=
  isMarkovKernel_finiteDiscreteKernel zhlEventProb measurable_zhlEventProb sum_zhlEventProb

/-- The reduced Markov event transition kernel
$\bar{P} : \mathrm{Kernel}\ \mathrm{ZHLReducedState}\ \mathrm{ZHLReducedEvent}$ assigning
probability `zhlReducedEventProb vy ar` to each reduced trial outcome $ar = (a, r)$. -/
def zhlReducedEventKernel : Kernel ZHLReducedState ZHLReducedEvent :=
  finiteDiscreteKernel zhlReducedEventProb measurable_zhlReducedEventProb

/-- Evaluating `zhlReducedEventKernel` at $vy$ yields the weighted sum of Dirac point masses. -/
theorem zhlReducedEventKernel_apply (vy : ZHLReducedState) :
    zhlReducedEventKernel vy =
      ∑ ar : ZHLReducedEvent, zhlReducedEventProb vy ar • Measure.dirac ar := by rfl

/-- The measure assigned by `zhlReducedEventKernel vy` to `{ar}` is `zhlReducedEventProb vy ar`. -/
@[simp]
theorem zhlReducedEventKernel_apply_singleton (vy : ZHLReducedState) (ar : ZHLReducedEvent) :
    zhlReducedEventKernel vy {ar} = zhlReducedEventProb vy ar :=
  finiteDiscreteKernel_apply_singleton zhlReducedEventProb measurable_zhlReducedEventProb vy ar

instance : IsMarkovKernel zhlReducedEventKernel :=
  isMarkovKernel_finiteDiscreteKernel zhlReducedEventProb measurable_zhlReducedEventProb
    sum_zhlReducedEventProb

/-- **Event kernel intertwining under $\Psi(s, a, r) = (a, r)$.** For every full state
$x = ((v, y), z) \in \mathrm{ZHLState}$, pushing `zhlEventKernel x` forward along `zhlEventProj`
yields `zhlReducedEventKernel (zhlStateProj x)`, eliminating any dependence on $z$. -/
theorem zhlEventKernel_map_zhlEventProj (x : ZHLState) :
    (zhlEventKernel x).map zhlEventProj = zhlReducedEventKernel (zhlStateProj x) := by
  refine Measure.ext_of_singleton fun ar ↦ ?_
  rw [Measure.map_apply measurable_zhlEventProj (measurableSet_singleton ar),
    zhlReducedEventKernel_apply_singleton, zhlStateProj_apply, zhlEventKernel_apply]
  have hcoe : (∑ e : ZHLEvent, zhlEventProb x e • Measure.dirac e) (zhlEventProj ⁻¹' {ar}) =
      ∑ e : ZHLEvent, zhlEventProb x e * Measure.dirac e (zhlEventProj ⁻¹' {ar}) := by simp
  rw [hcoe, Fintype.sum_prod_type]
  have hterm : ∀ s : ArmConfig,
      (∑ x_1 : ZHLReducedEvent,
        zhlEventProb x (s, x_1) * Measure.dirac (s, x_1) (zhlEventProj ⁻¹' {ar})) =
      zhlEventProb x (s, ar) := by
    intro s
    rw [Finset.sum_eq_single ar]
    · simp [Measure.dirac_apply' _ (measurable_zhlEventProj (measurableSet_singleton ar)),
        Set.indicator_of_mem, zhlEventProj_apply]
    · intro b _ hb
      have hnot : (s, b) ∉ zhlEventProj ⁻¹' {ar} := by simp [zhlEventProj_apply, hb]
      rw [Measure.dirac_apply' _ (measurable_zhlEventProj (measurableSet_singleton ar)),
        Set.indicator_of_notMem hnot, mul_zero]
    · intro har; exact False.elim (har (Finset.mem_univ ar))
  simp_rw [hterm, sum_armConfig_zhlEventProb]

/-! ### Measure-Theoretic Conditional Probabilities (`main.tex:205-208, 240-247`) -/

private theorem zhlEventKernel_eval_set (x : ZHLState) (P : ZHLEvent → Prop) [DecidablePred P] :
    zhlEventKernel x {e | P e} = ∑ e : ZHLEvent, if P e then zhlEventProb x e else 0 := by
  rw [zhlEventKernel_apply, sum_apply]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.of_discrete]
  by_cases h : P e <;> simp [h]

private theorem zhlEventKernel_eval_set_ofReal (x : ZHLState) (P : ZHLEvent → Prop)
    [DecidablePred P] :
    zhlEventKernel x {e | P e} =
      ENNReal.ofReal (∑ e : ZHLEvent, if P e then zhlEventProbReal x e else 0) := by
  rw [zhlEventKernel_eval_set]
  have hnn : ∀ e ∈ Finset.univ, 0 ≤ if P e then zhlEventProbReal x e else 0 := fun e _ ↦ by
    split_ifs
    · exact zhlEventProbReal_nonneg x e
    · exact le_rfl
  rw [ENNReal.ofReal_sum_of_nonneg hnn]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  split_ifs <;> simp [zhlEventProb_def]

/-- Under `zhlEventKernel x`, each arm configuration $s \in \{(W, B), (B, W)\}$ has probability
$1/2$ (`main.tex:241`). -/
theorem zhlEventKernel_armConfig_eq_half (x : ZHLState) (s : ArmConfig) :
    zhlEventKernel x {e | e.1 = s} = (2 : ℝ≥0∞)⁻¹ := by
  rw [zhlEventKernel_eval_set_ofReal, Fintype.sum_prod_type, sum_armConfig]
  have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = (2 : ℝ≥0∞)⁻¹ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  rw [← hhalf]
  congr 1
  simp only [Fintype.sum_prod_type, sum_attention, sum_armChoice]
  cases s <;> simp <;> ring

/-- Under `zhlEventKernel x`, the marginal probability of attending to brightness ($A_n =
\mathrm{br}$) is $V_n$ and to position ($A_n = \mathrm{pos}$) is $1 - V_n$ (`main.tex:205`). -/
theorem zhlEventKernel_attention_br (x : ZHLState) :
    zhlEventKernel x {e | e.2.1 = .br} = ENNReal.ofReal (x.1.1 : ℝ) := by
  rw [zhlEventKernel_eval_set_ofReal, Fintype.sum_prod_type, sum_armConfig]
  congr 1
  simp only [Fintype.sum_prod_type, sum_attention, sum_armChoice]
  simp; ring

/-- Under `zhlEventKernel x`, the marginal probability of attending to position ($A_n =
\mathrm{pos}$) is $1 - V_n$. -/
theorem zhlEventKernel_attention_pos (x : ZHLState) :
    zhlEventKernel x {e | e.2.1 = .pos} = ENNReal.ofReal (1 - (x.1.1 : ℝ)) := by
  rw [zhlEventKernel_eval_set_ofReal, Fintype.sum_prod_type, sum_armConfig]
  congr 1
  simp only [Fintype.sum_prod_type, sum_attention, sum_armChoice]
  simp; ring

private theorem zhl_cond_ratio_ofReal {a b : ℝ} (ha : 0 < a) :
    (ENNReal.ofReal a)⁻¹ * ENNReal.ofReal (a * b) = ENNReal.ofReal b := by
  have ha0 : ENNReal.ofReal a ≠ 0 := ENNReal.ofReal_pos.mpr ha |>.ne'
  rw [ENNReal.ofReal_mul (le_of_lt ha), ← mul_assoc,
    ENNReal.inv_mul_cancel ha0 ENNReal.ofReal_ne_top, one_mul]

/-- **Measure-theoretic white-arm cancellation (`main.tex:241-244`).** Conditional on
$X_n = x$ (with $V_n < 1$) and $A_n = \mathrm{pos}$, the `ProbabilityTheory.cond` probability of
choosing the white arm $W_n$ equals $1/2$, independent of $Z_n$. -/
theorem zhlEventKernel_cond_pos_white (x : ZHLState) (hv : (x.1.1 : ℝ) < 1) :
    ((zhlEventKernel x)[|{e | e.2.1 = .pos}]) {e | e.2.2 = .white} = (2 : ℝ≥0∞)⁻¹ := by
  rw [cond_apply MeasurableSet.of_discrete, zhlEventKernel_attention_pos]
  have hinter : ({e : ZHLEvent | e.2.1 = .pos} ∩ {e : ZHLEvent | e.2.2 = .white}) =
      {e : ZHLEvent | e.2.1 = .pos ∧ e.2.2 = .white} := rfl
  rw [hinter, zhlEventKernel_eval_set_ofReal, Fintype.sum_prod_type, sum_armConfig]
  have hsum : (∑ s : ZHLReducedEvent, if s.1 = .pos ∧ s.2 = .white
        then zhlEventProbReal x (.whiteLeftBlackRight, s) else 0) +
      (∑ s : ZHLReducedEvent, if s.1 = .pos ∧ s.2 = .white
        then zhlEventProbReal x (.blackLeftWhiteRight, s) else 0) =
      (1 - (x.1.1 : ℝ)) * (1 / 2 : ℝ) := by
    simp only [Fintype.sum_prod_type, sum_attention, sum_armChoice]
    simp; ring
  rw [hsum, zhl_cond_ratio_ofReal (sub_pos.mpr hv), one_div,
    ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]

/-- **Measure-theoretic black-arm cancellation (`main.tex:245-247`).** Conditional on
$X_n = x$ (with $V_n < 1$) and $A_n = \mathrm{pos}$, the `ProbabilityTheory.cond` probability of
choosing the black arm $B_n$ equals $1/2$, independent of $Z_n$. -/
theorem zhlEventKernel_cond_pos_black (x : ZHLState) (hv : (x.1.1 : ℝ) < 1) :
    ((zhlEventKernel x)[|{e | e.2.1 = .pos}]) {e | e.2.2 = .black} = (2 : ℝ≥0∞)⁻¹ := by
  rw [cond_apply MeasurableSet.of_discrete, zhlEventKernel_attention_pos]
  have hinter : ({e : ZHLEvent | e.2.1 = .pos} ∩ {e : ZHLEvent | e.2.2 = .black}) =
      {e : ZHLEvent | e.2.1 = .pos ∧ e.2.2 = .black} := rfl
  rw [hinter, zhlEventKernel_eval_set_ofReal, Fintype.sum_prod_type, sum_armConfig]
  have hsum : (∑ s : ZHLReducedEvent, if s.1 = .pos ∧ s.2 = .black
        then zhlEventProbReal x (.whiteLeftBlackRight, s) else 0) +
      (∑ s : ZHLReducedEvent, if s.1 = .pos ∧ s.2 = .black
        then zhlEventProbReal x (.blackLeftWhiteRight, s) else 0) =
      (1 - (x.1.1 : ℝ)) * (1 / 2 : ℝ) := by
    simp only [Fintype.sum_prod_type, sum_attention, sum_armChoice]
    simp; ring
  rw [hsum, zhl_cond_ratio_ofReal (sub_pos.mpr hv), one_div,
    ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]

/-- Conditional on $X_n = x$ (with $V_n > 0$) and $A_n = \mathrm{br}$, the probability of choosing
the black arm $B_n$ equals $Y_n$ (`main.tex:206`). -/
theorem zhlEventKernel_cond_br_black (x : ZHLState) (hv : 0 < (x.1.1 : ℝ)) :
    ((zhlEventKernel x)[|{e | e.2.1 = .br}]) {e | e.2.2 = .black} = ENNReal.ofReal (x.1.2 : ℝ) := by
  rw [cond_apply MeasurableSet.of_discrete, zhlEventKernel_attention_br]
  have hinter : ({e : ZHLEvent | e.2.1 = .br} ∩ {e : ZHLEvent | e.2.2 = .black}) =
      {e : ZHLEvent | e.2.1 = .br ∧ e.2.2 = .black} := rfl
  rw [hinter, zhlEventKernel_eval_set_ofReal, Fintype.sum_prod_type, sum_armConfig]
  have hsum : (∑ s : ZHLReducedEvent, if s.1 = .br ∧ s.2 = .black
        then zhlEventProbReal x (.whiteLeftBlackRight, s) else 0) +
      (∑ s : ZHLReducedEvent, if s.1 = .br ∧ s.2 = .black
        then zhlEventProbReal x (.blackLeftWhiteRight, s) else 0) =
      (x.1.1 : ℝ) * (x.1.2 : ℝ) := by
    simp only [Fintype.sum_prod_type, sum_attention, sum_armChoice]
    simp; ring
  rw [hsum, zhl_cond_ratio_ofReal hv]

/-- Conditional on $X_n = x$ (with $V_n < 1$), $A_n = \mathrm{pos}$, and arm configuration
$(W, B)$, the probability of choosing the white (left) arm equals $Z_n$ (`main.tex:207`). -/
theorem zhlEventKernel_cond_pos_left_whiteLeft (x : ZHLState) (hv : (x.1.1 : ℝ) < 1) :
    ((zhlEventKernel x)[|{e | e.1 = .whiteLeftBlackRight ∧ e.2.1 = .pos}])
        {e | e.2.2 = .white} =
      ENNReal.ofReal (x.2 : ℝ) := by
  rw [cond_apply MeasurableSet.of_discrete]
  have hden : zhlEventKernel x {e : ZHLEvent | e.1 = .whiteLeftBlackRight ∧ e.2.1 = .pos} =
      ENNReal.ofReal ((1 / 2 : ℝ) * (1 - (x.1.1 : ℝ))) := by
    rw [zhlEventKernel_eval_set_ofReal, Fintype.sum_prod_type, sum_armConfig]
    congr 1
    simp only [Fintype.sum_prod_type, sum_attention, sum_armChoice]
    simp; ring
  have hnum : zhlEventKernel x ({e : ZHLEvent | e.1 = .whiteLeftBlackRight ∧ e.2.1 = .pos} ∩
        {e : ZHLEvent | e.2.2 = .white}) =
      ENNReal.ofReal (((1 / 2 : ℝ) * (1 - (x.1.1 : ℝ))) * (x.2 : ℝ)) := by
    have hinter : ({e : ZHLEvent | e.1 = .whiteLeftBlackRight ∧ e.2.1 = .pos} ∩
          {e : ZHLEvent | e.2.2 = .white}) =
        {e : ZHLEvent | e.1 = .whiteLeftBlackRight ∧ e.2.1 = .pos ∧ e.2.2 = .white} := by
      ext e; simp [and_assoc]
    rw [hinter, zhlEventKernel_eval_set_ofReal, Fintype.sum_prod_type, sum_armConfig]
    congr 1
    simp only [Fintype.sum_prod_type, sum_attention, sum_armChoice]
    simp
  rw [hden, hnum, zhl_cond_ratio_ofReal (mul_pos (by norm_num) (sub_pos.mpr hv))]

/-! ### Full and Reduced ZHL Random Systems (`main.tex:209-231`) -/

/-- The full 3-dimensional ZHL T-maze learning model packaged as a
`RandomSystemCompleteConnection` on state space `ZHLState` ($[0, 1]^2 \times [0, 1]$) and event
space `ZHLEvent`, with open-unit learning rates $\phi_1, \phi_2, \phi_3, \phi_4, \theta_1,
\theta_2, \psi_1, \psi_2 \in (0, 1)$. -/
def zhlRandomSystem (φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂ : Set.Ioo (0 : ℝ) 1) :
    RandomSystemCompleteConnection ZHLState ZHLEvent where
  kernel := zhlEventKernel
  update := zhlUpdate φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂
  measurable_update := measurable_zhlUpdate φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂

/-- The event kernel of `zhlRandomSystem` is `zhlEventKernel`. -/
@[simp]
theorem zhlRandomSystem_kernel (φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂ : Set.Ioo (0 : ℝ) 1) :
    (zhlRandomSystem φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂).kernel = zhlEventKernel := by rfl

/-- The state update map of `zhlRandomSystem` is `zhlUpdate`. -/
@[simp]
theorem zhlRandomSystem_update (φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂ : Set.Ioo (0 : ℝ) 1) :
    (zhlRandomSystem φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂).update = zhlUpdate φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂ := by
  rfl

/-- The reduced 2-dimensional ZHL learning model packaged as a `RandomSystemCompleteConnection` on
state space `ZHLReducedState` ($[0, 1]^2$) and event space `ZHLReducedEvent`. -/
def zhlReducedRandomSystem (φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ : Set.Ioo (0 : ℝ) 1) :
    RandomSystemCompleteConnection ZHLReducedState ZHLReducedEvent where
  kernel := zhlReducedEventKernel
  update := zhlReducedUpdate φ₁ φ₂ φ₃ φ₄ θ₁ θ₂
  measurable_update := measurable_zhlReducedUpdate φ₁ φ₂ φ₃ φ₄ θ₁ θ₂

/-- The event kernel of `zhlReducedRandomSystem` is `zhlReducedEventKernel`. -/
@[simp]
theorem zhlReducedRandomSystem_kernel (φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ : Set.Ioo (0 : ℝ) 1) :
    (zhlReducedRandomSystem φ₁ φ₂ φ₃ φ₄ θ₁ θ₂).kernel = zhlReducedEventKernel := by rfl

/-- The state update map of `zhlReducedRandomSystem` is `zhlReducedUpdate`. -/
@[simp]
theorem zhlReducedRandomSystem_update (φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ : Set.Ioo (0 : ℝ) 1) :
    (zhlReducedRandomSystem φ₁ φ₂ φ₃ φ₄ θ₁ θ₂).update =
      zhlReducedUpdate φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ := by rfl

/-- The one-step state transition kernel on $[0, 1]^2 \times [0, 1]$ of the full 3D ZHL response
probability process $X_n = ((V_n, Y_n), Z_n)$. -/
def zhlStateKernel (φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂ : Set.Ioo (0 : ℝ) 1) : Kernel ZHLState ZHLState :=
  (zhlRandomSystem φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂).stateKernel

/-- Explicit formula for `zhlStateKernel`. -/
theorem zhlStateKernel_def (φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂ : Set.Ioo (0 : ℝ) 1) :
    zhlStateKernel φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂ =
      (zhlRandomSystem φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂).stateKernel := by rfl

instance (φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂ : Set.Ioo (0 : ℝ) 1) :
    IsMarkovKernel (zhlStateKernel φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂) := by
  rw [zhlStateKernel]; infer_instance

/-- At state $x$, `zhlStateKernel` pushes `zhlEventKernel x` forward under `zhlUpdate`. -/
@[simp]
theorem zhlStateKernel_apply (φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂ : Set.Ioo (0 : ℝ) 1) (x : ZHLState) :
    zhlStateKernel φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂ x =
      (zhlEventKernel x).map (zhlUpdate φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂ x) := by
  rw [zhlStateKernel, RandomSystemCompleteConnection.stateKernel_apply]
  rfl

/-- The one-step state transition kernel on $[0, 1]^2$ of the reduced 2D ZHL response probability
process $(V_n, Y_n)$. -/
def zhlReducedStateKernel (φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ : Set.Ioo (0 : ℝ) 1) :
    Kernel ZHLReducedState ZHLReducedState :=
  (zhlReducedRandomSystem φ₁ φ₂ φ₃ φ₄ θ₁ θ₂).stateKernel

/-- Explicit formula for `zhlReducedStateKernel`. -/
theorem zhlReducedStateKernel_def (φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ : Set.Ioo (0 : ℝ) 1) :
    zhlReducedStateKernel φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ =
      (zhlReducedRandomSystem φ₁ φ₂ φ₃ φ₄ θ₁ θ₂).stateKernel := by rfl

instance (φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ : Set.Ioo (0 : ℝ) 1) :
    IsMarkovKernel (zhlReducedStateKernel φ₁ φ₂ φ₃ φ₄ θ₁ θ₂) := by
  rw [zhlReducedStateKernel]; infer_instance

/-- At reduced state $vy$, `zhlReducedStateKernel` pushes `zhlReducedEventKernel vy` forward
under `zhlReducedUpdate`. -/
@[simp]
theorem zhlReducedStateKernel_apply (φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ : Set.Ioo (0 : ℝ) 1)
    (vy : ZHLReducedState) :
    zhlReducedStateKernel φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ vy =
      (zhlReducedEventKernel vy).map (zhlReducedUpdate φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ vy) := by
  rw [zhlReducedStateKernel, RandomSystemCompleteConnection.stateKernel_apply]
  rfl

/-- Under the 3D ZHL random-system path law, the deterministic trial update
$X_{n+1} = \mathrm{zhlUpdate}(X_n, E_n)$ holds almost surely (`main.tex:215-224`). -/
theorem zhl_stateEventChainLaw_ae_update (φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂ : Set.Ioo (0 : ℝ) 1)
    (ν : Measure ZHLState) [IsFiniteMeasure ν] (n : ℕ) :
    ∀ᵐ ω ∂((zhlRandomSystem φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂).stateEventChainLaw ν),
      (ω (n + 1)).1 = zhlUpdate φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂ (ω n).1 (ω n).2 :=
  (zhlRandomSystem φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂).stateEventChainLaw_ae_update ν n

/-- Conditional on the pre-event history up to trial $n$ under the 3D ZHL path law, the
probability of observing $(A_n, R_n) = (\mathrm{pos}, r)$ equals $\tfrac{1}{2}(1 - V_n)$ almost
surely, independently of the position bias $Z_n$ (`main.tex:241-247`). -/
theorem zhl_stateEventChainLaw_condExp_pos_choice
    (φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂ : Set.Ioo (0 : ℝ) 1) (ν : Measure ZHLState) [IsFiniteMeasure ν]
    (n : ℕ) (r : ArmChoice) :
    ((zhlRandomSystem φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂).stateEventChainLaw ν)[
        ((fun ω : ℕ → ZHLState × ZHLEvent ↦ (ω n).2) ⁻¹'
          {e : ZHLEvent | e.2 = (.pos, r)}).indicator (fun _ ↦ (1 : ℝ)) |
        RandomSystemCompleteConnection.stateEventFiltration ZHLState ZHLEvent n] =ᵐ[
      (zhlRandomSystem φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂).stateEventChainLaw ν]
      fun ω ↦ (1 - ((ω n).1.1.1 : ℝ)) * (1 / 2 : ℝ) := by
  have hce := (zhlRandomSystem φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂).stateEventChainLaw_condExp_event ν n
    (MeasurableSet.of_discrete : MeasurableSet {e : ZHLEvent | e.2 = (.pos, r)})
  refine hce.mono fun ω hω ↦ ?_
  rw [hω]
  have hk : (zhlRandomSystem φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂).kernel = zhlEventKernel := rfl
  rw [hk]
  have hev : {e : ZHLEvent | e.2 = (.pos, r)} =
      {e : ZHLEvent | e.2.1 = .pos ∧ e.2.2 = r} := by
    ext ⟨s, a, r'⟩; simp [Prod.ext_iff]
  change (zhlEventKernel (ω n).1 {e : ZHLEvent | e.2 = (.pos, r)}).toReal = _
  rw [hev, zhlEventKernel_eval_set_ofReal, Fintype.sum_prod_type, sum_armConfig]
  have hsum : (∑ x_1 : ZHLReducedEvent,
        if x_1.1 = .pos ∧ x_1.2 = r then zhlEventProbReal (ω n).1 (.whiteLeftBlackRight, x_1)
        else 0) +
      (∑ x_1 : ZHLReducedEvent,
        if x_1.1 = .pos ∧ x_1.2 = r then zhlEventProbReal (ω n).1 (.blackLeftWhiteRight, x_1)
        else 0) =
      (1 - ((ω n).1.1.1 : ℝ)) * (1 / 2 : ℝ) := by
    simp only [Fintype.sum_prod_type, sum_attention, sum_armChoice]
    cases r <;> simp <;> ring
  rw [hsum, ENNReal.toReal_ofReal (mul_nonneg (unitInterval.one_sub_nonneg _) (by positivity))]

end Papers.arxiv_2311_01476

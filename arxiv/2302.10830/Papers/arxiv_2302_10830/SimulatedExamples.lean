module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Negash Medhin, Andrew Papanicolaou, Marwen
   Zrida, "Partial-Information Q-Learning for General Two-Player Stochastic Games",
   arXiv:2302.10830 (v1), https://arxiv.org/abs/2302.10830. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2302_10830.Defs

/-!
# Simulated Examples, $9 \times 9$ Gridworld, and DQN Schedules (`arXiv:2302.10830v1`, Sec. 4)

This module formalizes Section 4 (`\label{sec:simulations}`, lines 477–660) of Negash Medhin,
Andrew Papanicolaou, and Marwen Zrida, *"Partial-Information Q-Learning for General Two-Player
Stochastic Games"*, `arXiv:2302.10830v1`:

1. **Simulated random bi-matrix game schedules and $\varepsilon$-greedy exploration**
   (`\label{alg:Qlearning}`, lines 482–544):
   the block-harmonic step-size schedule $\alpha_t = 1 / (1 + \lfloor t / 250 \rfloor)$
   (`sgGridworldBlockStepSize`, positivity, unit upper bound, and block constancy) and the
   $\varepsilon$-greedy exploration distribution `sgEpsGreedyPolicy` mixing a target policy with
   the uniform distribution on a finite action space (`isProbDist_sgEpsGreedyPolicy`).
2. **$9 \times 9$ two-player Gridworld game and optimal $16$-step trajectory**
   (`\label{tab:opt_grid}`, lines 566–613):
   grid cells `GridworldCell`, cardinal actions `GridworldAction`, target gates `(0, 8)` and
   `(0, 0)`, initial corners `(8, 0)` and `(8, 8)`, boundary detection (`gridworldIsOffGrid`),
   clamped single-agent moves (`gridworldStep`), joint bounce-back collision transitions
   (`gridworldJointStep`), stage rewards (`gridworldPlayerReward`), canonical
   `TwoPlayerStochasticGame` instantiation (`gridworldGame`, with Markov kernel proof
   `isMarkovGameKernel_gridworldGame`), and an explicit collision-free $16$-step optimal
   trajectory (`gridworldOptTraj`) reaching both gates simultaneously for cumulative reward $20$
   (`gridworldOptTraj_totalReward_eq_twenty`, `gridworldGame_optTraj_totalReward_eq_twenty`).
3. **Partial-information DQN exploration and learning-rate schedules**
   (`\label{alg:DQN_partial}`, lines 615–659):
   the exploration decay step $\epsilon_{t+1} = \epsilon_t - 1 / t$ (`sgDQNExplorationStep`,
   with `sgDQNExplorationStep_one` and strict decrease `sgDQNExplorationStep_lt` for $t \ge 1$)
   and the learning-rate decay update $l_{t+1} = l_t / (1 + \mathrm{decay} \cdot T)$
   (`sgDQNLearningRateStep`, preserving positivity `sgDQNLearningRateStep_pos`).

## Main declarations

* `Papers.arxiv_2302_10830.sgGridworldBlockStepSize`,
  `Papers.arxiv_2302_10830.sgGridworldBlockStepSize_pos`,
  `Papers.arxiv_2302_10830.sgGridworldBlockStepSize_le_one`,
  `Papers.arxiv_2302_10830.sgGridworldBlockStepSize_block`.
* `Papers.arxiv_2302_10830.sgEpsGreedyPolicy`,
  `Papers.arxiv_2302_10830.isProbDist_sgEpsGreedyPolicy`.
* `Papers.arxiv_2302_10830.GridworldCell`, `Papers.arxiv_2302_10830.GridworldAction`,
  `Papers.arxiv_2302_10830.gridworldDest1`, `Papers.arxiv_2302_10830.gridworldDest2`,
  `Papers.arxiv_2302_10830.gridworldInit1`, `Papers.arxiv_2302_10830.gridworldInit2`,
  `Papers.arxiv_2302_10830.gridworldIsOffGrid`, `Papers.arxiv_2302_10830.gridworldStep`,
  `Papers.arxiv_2302_10830.gridworldJointStep`,
  `Papers.arxiv_2302_10830.gridworldJointStep_collision_bounce_back`,
  `Papers.arxiv_2302_10830.gridworldPlayerReward`,
  `Papers.arxiv_2302_10830.gridworldPlayerReward_examples`,
  `Papers.arxiv_2302_10830.gridworldPlayerReward_collision_at_dest`,
  `Papers.arxiv_2302_10830.gridworldCumulativeTargetReward_eq_twenty`,
  `Papers.arxiv_2302_10830.gridworldGame`,
  `Papers.arxiv_2302_10830.isMarkovGameKernel_gridworldGame`,
  `Papers.arxiv_2302_10830.gridworldOptAct1`, `Papers.arxiv_2302_10830.gridworldOptAct2`,
  `Papers.arxiv_2302_10830.gridworldOptTraj`, `Papers.arxiv_2302_10830.gridworldOptTraj_end`,
  `Papers.arxiv_2302_10830.gridworldOptTraj_collision_free`,
  `Papers.arxiv_2302_10830.gridworldOptTraj_totalReward_eq_twenty`,
  `Papers.arxiv_2302_10830.gridworldGame_optTraj_totalReward_eq_twenty`.
* `Papers.arxiv_2302_10830.sgDQNExplorationStep`,
  `Papers.arxiv_2302_10830.sgDQNExplorationStep_one`,
  `Papers.arxiv_2302_10830.sgDQNExplorationStep_lt`,
  `Papers.arxiv_2302_10830.sgDQNLearningRateStep`,
  `Papers.arxiv_2302_10830.sgDQNLearningRateStep_pos`.

## Source correspondence

* `main.tex` (`arXiv:2302.10830v1`):
  * `\label{sec:simulations}`, `\label{alg:Qlearning}` (Section 4.1, lines 477–544):
    `Papers.arxiv_2302_10830.sgGridworldBlockStepSize`,
    `Papers.arxiv_2302_10830.sgGridworldBlockStepSize_zero`,
    `Papers.arxiv_2302_10830.sgGridworldBlockStepSize_pos`,
    `Papers.arxiv_2302_10830.sgGridworldBlockStepSize_le_one`,
    `Papers.arxiv_2302_10830.sgGridworldBlockStepSize_block`,
    `Papers.arxiv_2302_10830.sgEpsGreedyPolicy`,
    `Papers.arxiv_2302_10830.isProbDist_sgEpsGreedyPolicy`.
  * `\label{tab:opt_grid}` (Section 4.2.1, Gridworld 2-Player Game, lines 566–613):
    `Papers.arxiv_2302_10830.GridworldCell`, `Papers.arxiv_2302_10830.GridworldAction`,
    `Papers.arxiv_2302_10830.gridworldDest1`, `Papers.arxiv_2302_10830.gridworldDest2`,
    `Papers.arxiv_2302_10830.gridworldInit1`, `Papers.arxiv_2302_10830.gridworldInit2`,
    `Papers.arxiv_2302_10830.gridworldIsOffGrid`, `Papers.arxiv_2302_10830.gridworldStep`,
    `Papers.arxiv_2302_10830.gridworldJointStep`,
    `Papers.arxiv_2302_10830.gridworldJointStep_collision_bounce_back`,
    `Papers.arxiv_2302_10830.gridworldPlayerReward`,
    `Papers.arxiv_2302_10830.gridworldPlayerReward_examples`,
    `Papers.arxiv_2302_10830.gridworldPlayerReward_collision_at_dest`,
    `Papers.arxiv_2302_10830.gridworldCumulativeTargetReward_eq_twenty`,
    `Papers.arxiv_2302_10830.gridworldGame`,
    `Papers.arxiv_2302_10830.isMarkovGameKernel_gridworldGame`,
    `Papers.arxiv_2302_10830.gridworldOptAct1`, `Papers.arxiv_2302_10830.gridworldOptAct2`,
    `Papers.arxiv_2302_10830.gridworldOptTraj`,
    `Papers.arxiv_2302_10830.gridworldOptTraj_end`,
    `Papers.arxiv_2302_10830.gridworldOptTraj_collision_free`,
    `Papers.arxiv_2302_10830.gridworldOptTraj_totalReward_eq_twenty`,
    `Papers.arxiv_2302_10830.gridworldGame_optTraj_totalReward_eq_twenty`.
  * `\label{alg:DQN_partial}` (Algorithm 2, lines 615–659):
    `Papers.arxiv_2302_10830.sgDQNExplorationStep`,
    `Papers.arxiv_2302_10830.sgDQNExplorationStep_one`,
    `Papers.arxiv_2302_10830.sgDQNExplorationStep_lt`,
    `Papers.arxiv_2302_10830.sgDQNLearningRateStep`,
    `Papers.arxiv_2302_10830.sgDQNLearningRateStep_pos`.

## Formalization Notes

See `Papers/arxiv_2302_10830/README.md` (`## Formalization Notes`, Item 6; `main.tex:567,
577–581`): in Section 4, the prose (`main.tex:567`) states that if two agents attempt to move into
the same cell or move outside the map, they are bounced back to their previous cells and penalized
with a negative reward, whereas the display formula (`main.tex:577–581`) lists `10` if
$L^i = \mathrm{Target}^i$ before `-0.5` if $L^1 = L^2$ or moving off-grid. Here
`gridworldJointStep`, `gridworldPlayerReward`, and `gridworldGame` implement the bounce-back
collision-before-destination precedence (`gridworldJointStep_collision_bounce_back`,
`gridworldPlayerReward_collision_at_dest`), while on the collision-free $16$-step optimal
trajectory `gridworldOptTraj` both agents reach their distinct gates `(0, 8)` and `(0, 0)`
simultaneously for cumulative reward $20$ (`gridworldGame_optTraj_totalReward_eq_twenty`).
-/

public section

namespace Papers.arxiv_2302_10830

open Finset Matrix ProbabilityTheory

variable {A : Type*}

/-! ### 1. Block step-size schedule and $\varepsilon$-greedy exploration -/

/-- Block-harmonic learning-rate schedule with block size $250$:
$$\alpha_t = \frac{1}{1 + \lfloor t / 250 \rfloor}.$$ -/
noncomputable def sgGridworldBlockStepSize (t : ℕ) : ℝ :=
  1 / (1 + ((t / 250 : ℕ) : ℝ))

@[simp]
lemma sgGridworldBlockStepSize_apply (t : ℕ) :
    sgGridworldBlockStepSize t = 1 / (1 + ((t / 250 : ℕ) : ℝ)) := by
  rw [sgGridworldBlockStepSize]

lemma sgGridworldBlockStepSize_zero : sgGridworldBlockStepSize 0 = 1 := by
  norm_num [sgGridworldBlockStepSize_apply]

/-- The block-harmonic step size `sgGridworldBlockStepSize t` is strictly positive for all $t$. -/
theorem sgGridworldBlockStepSize_pos (t : ℕ) : 0 < sgGridworldBlockStepSize t := by
  rw [sgGridworldBlockStepSize_apply]
  positivity

/-- The block-harmonic step size `sgGridworldBlockStepSize t` is bounded above by $1$ for all
$t \in \mathbb{N}$. -/
theorem sgGridworldBlockStepSize_le_one (t : ℕ) : sgGridworldBlockStepSize t ≤ 1 := by
  rw [sgGridworldBlockStepSize_apply, div_le_iff₀ (by positivity)]
  have h0 : (0 : ℝ) ≤ ((t / 250 : ℕ) : ℝ) := Nat.cast_nonneg _
  linarith

/-- On each block $t = 250 k + r$ with $0 \le r < 250$, the block-harmonic step size equals
$\frac{1}{1 + k}$. -/
theorem sgGridworldBlockStepSize_block (k r : ℕ) (hr : r < 250) :
    sgGridworldBlockStepSize (250 * k + r) = 1 / (1 + (k : ℝ)) := by
  simp only [sgGridworldBlockStepSize_apply]
  have hdiv : (250 * k + r) / 250 = k := by omega
  rw [hdiv]

/-- $\varepsilon$-greedy exploration distribution mixing a target strategy $\pi_{\mathrm{opt}}$
with the uniform distribution on a finite action space $A$ with exploration weight $\varepsilon$:
$$\pi_\varepsilon(a) = (1 - \varepsilon)\, \pi_{\mathrm{opt}}(a) + \frac{\varepsilon}{|A|}.$$ -/
noncomputable def sgEpsGreedyPolicy [Fintype A] (ε : ℝ) (π_opt : A → ℝ) (a : A) : ℝ :=
  (1 - ε) * π_opt a + ε / (Fintype.card A : ℝ)

@[simp]
lemma sgEpsGreedyPolicy_apply [Fintype A] (ε : ℝ) (π_opt : A → ℝ) (a : A) :
    sgEpsGreedyPolicy ε π_opt a = (1 - ε) * π_opt a + ε / (Fintype.card A : ℝ) := by
  rw [sgEpsGreedyPolicy]

/-- For $\varepsilon \in [0, 1]$ and $\pi_{\mathrm{opt}} \in \mathcal{P}(A)$ on a nonempty finite
action set $A$, `sgEpsGreedyPolicy ε π_opt` is a valid probability distribution in
$\mathcal{P}(A)$. -/
theorem isProbDist_sgEpsGreedyPolicy [Fintype A] [Nonempty A]
    {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) {π_opt : A → ℝ} (hπ : IsProbDist π_opt) :
    IsProbDist (sgEpsGreedyPolicy ε π_opt) := by
  have hcard : (0 : ℝ) < (Fintype.card A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [isProbDist_iff]
  refine ⟨fun a ↦ add_nonneg (mul_nonneg (sub_nonneg.mpr hε₁) (hπ.nonneg a))
    (div_nonneg hε₀ hcard.le), ?_⟩
  simp only [sgEpsGreedyPolicy_apply, sum_add_distrib, ← mul_sum, hπ.sum_eq_one, mul_one,
    sum_const, card_univ, nsmul_eq_mul]
  rw [mul_div_cancel₀ _ hcard.ne']
  ring

/-! ### 2. $9 \times 9$ two-player Gridworld game and optimal $16$-step trajectory -/

/-- Cell coordinates `(row, col)` on the $9 \times 9$ Gridworld board (`(0, 0)` top-left,
`(8, 8)` bottom-right). -/
abbrev GridworldCell := Fin 9 × Fin 9

/-- Cardinal movement actions for each player in the $9 \times 9$ Gridworld game. -/
inductive GridworldAction
  | left
  | right
  | up
  | down
  deriving DecidableEq, Repr

instance : Fintype GridworldAction where
  elems := {.left, .right, .up, .down}
  complete x := by cases x <;> simp

/-- Player 1's home gate target cell on the $9 \times 9$ Gridworld board (top-right corner
`(0, 8)`). -/
def gridworldDest1 : GridworldCell := (0, 8)

@[simp]
lemma gridworldDest1_eq : gridworldDest1 = (0, 8) := by rw [gridworldDest1]

/-- Player 2's home gate target cell on the $9 \times 9$ Gridworld board (top-left corner
`(0, 0)`). -/
def gridworldDest2 : GridworldCell := (0, 0)

@[simp]
lemma gridworldDest2_eq : gridworldDest2 = (0, 0) := by rw [gridworldDest2]

/-- Player 1's initial bottom-left corner cell `(8, 0)` on the $9 \times 9$ Gridworld board. -/
def gridworldInit1 : GridworldCell := (8, 0)

@[simp]
lemma gridworldInit1_eq : gridworldInit1 = (8, 0) := by rw [gridworldInit1]

/-- Player 2's initial bottom-right corner cell `(8, 8)` on the $9 \times 9$ Gridworld board. -/
def gridworldInit2 : GridworldCell := (8, 8)

@[simp]
lemma gridworldInit2_eq : gridworldInit2 = (8, 8) := by rw [gridworldInit2]

/-- Predicate indicating whether a move from cell $c = (r, k)$ under action $a$ attempts to cross
the outer boundary of the $9 \times 9$ grid. -/
def gridworldIsOffGrid (c : GridworldCell) (a : GridworldAction) : Bool :=
  match a with
  | .up => c.1.val == 0
  | .down => c.1.val == 8
  | .left => c.2.val == 0
  | .right => c.2.val == 8

@[simp]
lemma gridworldIsOffGrid_apply (c : GridworldCell) (a : GridworldAction) :
    gridworldIsOffGrid c a =
      match a with
      | .up => c.1.val == 0
      | .down => c.1.val == 8
      | .left => c.2.val == 0
      | .right => c.2.val == 8 := by
  rw [gridworldIsOffGrid.eq_def]
  cases a <;> rfl

/-- Deterministic single-agent cell transition on the $9 \times 9$ grid with boundary clamping. -/
def gridworldStep (c : GridworldCell) (a : GridworldAction) : GridworldCell :=
  match a with
  | .up =>
    if h : 0 < c.1.val then (⟨c.1.val - 1, by omega⟩, c.2) else c
  | .down =>
    if h : c.1.val + 1 < 9 then (⟨c.1.val + 1, h⟩, c.2) else c
  | .left =>
    if h : 0 < c.2.val then (c.1, ⟨c.2.val - 1, by omega⟩) else c
  | .right =>
    if h : c.2.val + 1 < 9 then (c.1, ⟨c.2.val + 1, h⟩) else c

@[simp]
lemma gridworldStep_apply (c : GridworldCell) (a : GridworldAction) :
    gridworldStep c a =
      match a with
      | .up =>
        if h : 0 < c.1.val then (⟨c.1.val - 1, by omega⟩, c.2) else c
      | .down =>
        if h : c.1.val + 1 < 9 then (⟨c.1.val + 1, h⟩, c.2) else c
      | .left =>
        if h : 0 < c.2.val then (c.1, ⟨c.2.val - 1, by omega⟩) else c
      | .right =>
        if h : c.2.val + 1 < 9 then (c.1, ⟨c.2.val + 1, h⟩) else c := by
  rw [gridworldStep.eq_def]
  cases a <;> rfl

/-- Joint two-player deterministic state transition on the $9 \times 9$ Gridworld board: if both
agents attempt to move into the same cell, both are bounced back to their previous cells `s`. -/
def gridworldJointStep (s : GridworldCell × GridworldCell)
    (a₁ a₂ : GridworldAction) : GridworldCell × GridworldCell :=
  let c₁' := gridworldStep s.1 a₁
  let c₂' := gridworldStep s.2 a₂
  if c₁' = c₂' then s else (c₁', c₂')

@[simp]
lemma gridworldJointStep_apply (s : GridworldCell × GridworldCell)
    (a₁ a₂ : GridworldAction) :
    gridworldJointStep s a₁ a₂ =
      let c₁' := gridworldStep s.1 a₁
      let c₂' := gridworldStep s.2 a₂
      if c₁' = c₂' then s else (c₁', c₂') := by
  rw [gridworldJointStep]

/-- When both agents attempt to move into the same cell `(4, 4)` from `(4, 3)` (`.right`) and
`(4, 5)` (`.left`), `gridworldJointStep` bounces both back to their previous cells
`((4, 3), (4, 5))`. -/
theorem gridworldJointStep_collision_bounce_back :
    gridworldJointStep ((4, 3), (4, 5)) .right .left = ((4, 3), (4, 5)) := by
  simp [gridworldJointStep_apply, gridworldStep_apply]

/-- Stage reward function $r^i(S, a^1, a^2)$ for a player with target cell `dest` in the
$9 \times 9$ Gridworld game. Off-grid attempts and two-agent cell collisions bounce the agents
back and incur penalty `-0.5`, taking precedence over reaching `dest`; otherwise reaching `dest`
gives `10` and all other moves give `0`. -/
noncomputable def gridworldPlayerReward (dest : GridworldCell)
    (c₁ c₂ : GridworldCell) (a₁ a₂ : GridworldAction) : ℝ :=
  if gridworldIsOffGrid c₁ a₁ then -1 / 2
  else
    let c₁' := gridworldStep c₁ a₁
    let c₂' := gridworldStep c₂ a₂
    if c₁' = c₂' then -1 / 2
    else if c₁' = dest then 10
    else 0

@[simp]
lemma gridworldPlayerReward_apply (dest c₁ c₂ : GridworldCell)
    (a₁ a₂ : GridworldAction) :
    gridworldPlayerReward dest c₁ c₂ a₁ a₂ =
      if gridworldIsOffGrid c₁ a₁ then -1 / 2
      else
        let c₁' := gridworldStep c₁ a₁
        let c₂' := gridworldStep c₂ a₂
        if c₁' = c₂' then -1 / 2
        else if c₁' = dest then 10
        else 0 := by
  rw [gridworldPlayerReward]

/-- Evaluation of the Gridworld stage reward function on four representative moves:
1. Moving off the bottom-left corner `(8, 0)` downward gives penalty `-1 / 2`.
2. Stepping into Player 1's gate `(0, 8)` from `(1, 8)` via `.up` gives reward `10`.
3. Colliding at `(4, 4)` from `(4, 3)` (`.right`) and `(4, 5)` (`.left`) gives penalty `-1 / 2`.
4. A normal non-colliding step from `(8, 0)` (`.up`) and `(8, 8)` (`.left`) gives reward `0`. -/
theorem gridworldPlayerReward_examples :
    gridworldPlayerReward gridworldDest1 gridworldInit1 gridworldInit2 .down .up = -1 / 2 ∧
    gridworldPlayerReward gridworldDest1 (1, 8) gridworldInit2 .up .up = 10 ∧
    gridworldPlayerReward gridworldDest1 (4, 3) (4, 5) .right .left = -1 / 2 ∧
    gridworldPlayerReward gridworldDest1 gridworldInit1 gridworldInit2 .up .left = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [gridworldPlayerReward_apply, gridworldIsOffGrid_apply, gridworldStep_apply,
      gridworldDest1_eq, gridworldInit1_eq, gridworldInit2_eq]

/-- When both agents simultaneously attempt to move into Player 1's target cell `(0, 8)` from
`(1, 8)` (`.up`) and `(0, 7)` (`.right`), `gridworldJointStep` bounces both back and
`gridworldPlayerReward` gives the collision penalty `-1 / 2` rather than `10`. -/
theorem gridworldPlayerReward_collision_at_dest :
    gridworldJointStep ((1, 8), (0, 7)) .up .right = ((1, 8), (0, 7)) ∧
      gridworldPlayerReward gridworldDest1 (1, 8) (0, 7) .up .right = -1 / 2 := by
  refine ⟨?_, ?_⟩ <;>
    simp [gridworldJointStep_apply, gridworldPlayerReward_apply, gridworldIsOffGrid_apply,
      gridworldStep_apply, gridworldDest1_eq]

/-- When both players simultaneously step into their respective target gates `(0, 8)` and `(0, 0)`
from `(1, 8)` and `(1, 0)` via `.up`, their cumulative stage reward is $20$. -/
theorem gridworldCumulativeTargetReward_eq_twenty :
    gridworldPlayerReward gridworldDest1 (1, 8) (1, 0) .up .up +
      gridworldPlayerReward gridworldDest2 (1, 0) (1, 8) .up .up = 20 := by
  norm_num [gridworldPlayerReward_apply, gridworldIsOffGrid_apply, gridworldStep_apply,
    gridworldDest1_eq, gridworldDest2_eq]

/-- Canonical `TwoPlayerStochasticGame` instantiation of the $9 \times 9$ two-player Gridworld
game with discount factors `γ₁` and `γ₂`, deterministic bounce-back transition kernel
`gridworldJointStep`, and player stage rewards `gridworldPlayerReward`. -/
noncomputable def gridworldGame (γ₁ γ₂ : ℝ) :
    TwoPlayerStochasticGame (GridworldCell × GridworldCell) GridworldAction GridworldAction where
  r₁ s a₁ a₂ := gridworldPlayerReward gridworldDest1 s.1 s.2 a₁ a₂
  r₂ s a₁ a₂ := gridworldPlayerReward gridworldDest2 s.2 s.1 a₂ a₁
  P s a₁ a₂ s' := if s' = gridworldJointStep s a₁ a₂ then 1 else 0
  γ₁ := γ₁
  γ₂ := γ₂

@[simp]
lemma gridworldGame_r₁ (γ₁ γ₂ : ℝ) (s : GridworldCell × GridworldCell)
    (a₁ a₂ : GridworldAction) :
    (gridworldGame γ₁ γ₂).r₁ s a₁ a₂ =
      gridworldPlayerReward gridworldDest1 s.1 s.2 a₁ a₂ := by
  rfl

@[simp]
lemma gridworldGame_r₂ (γ₁ γ₂ : ℝ) (s : GridworldCell × GridworldCell)
    (a₁ a₂ : GridworldAction) :
    (gridworldGame γ₁ γ₂).r₂ s a₁ a₂ =
      gridworldPlayerReward gridworldDest2 s.2 s.1 a₂ a₁ := by
  rfl

@[simp]
lemma gridworldGame_P (γ₁ γ₂ : ℝ) (s : GridworldCell × GridworldCell)
    (a₁ a₂ : GridworldAction) (s' : GridworldCell × GridworldCell) :
    (gridworldGame γ₁ γ₂).P s a₁ a₂ s' =
      if s' = gridworldJointStep s a₁ a₂ then 1 else 0 := by
  rfl

@[simp]
lemma gridworldGame_γ₁ (γ₁ γ₂ : ℝ) : (gridworldGame γ₁ γ₂).γ₁ = γ₁ := by rfl

@[simp]
lemma gridworldGame_γ₂ (γ₁ γ₂ : ℝ) : (gridworldGame γ₁ γ₂).γ₂ = γ₂ := by rfl

/-- The deterministic Gridworld transition kernel `(gridworldGame γ₁ γ₂).P` is a valid Markov
game transition kernel for all discount factors `γ₁` and `γ₂`. -/
theorem isMarkovGameKernel_gridworldGame (γ₁ γ₂ : ℝ) :
    IsMarkovGameKernel (gridworldGame γ₁ γ₂).P := by
  intro a₁ a₂
  rw [isStochasticMatrix_iff_forall_isProbDist]
  intro s
  simp only [gridworldGame_P]
  exact isProbDist_ite_eq (gridworldJointStep s a₁ a₂)

/-- Optimal action sequence for Player 1 from `(8, 0)` to `(0, 8)`: $1$ step `.up`, $8$ steps
`.right`, and $7$ steps `.up`. -/
def gridworldOptAct1 (t : ℕ) : GridworldAction :=
  if t = 0 then .up else if t < 9 then .right else .up

/-- Optimal action sequence for Player 2 from `(8, 8)` to `(0, 0)`: $8$ steps `.left` followed by
$8$ steps `.up`. -/
def gridworldOptAct2 (t : ℕ) : GridworldAction :=
  if t < 8 then .left else .up

/-- Joint $16$-step optimal Gridworld trajectory from `(gridworldInit1, gridworldInit2)` under
`(gridworldOptAct1, gridworldOptAct2)`. -/
def gridworldOptTraj : ℕ → GridworldCell × GridworldCell
  | 0 => (gridworldInit1, gridworldInit2)
  | t + 1 => gridworldJointStep (gridworldOptTraj t) (gridworldOptAct1 t) (gridworldOptAct2 t)

/-- At time $t = 16$, `gridworldOptTraj` reaches both target gates `((0, 8), (0, 0))`. -/
theorem gridworldOptTraj_end :
    gridworldOptTraj 16 = (gridworldDest1, gridworldDest2) := by
  simp [gridworldOptTraj, gridworldJointStep_apply, gridworldStep_apply,
    gridworldOptAct1, gridworldOptAct2, gridworldInit1_eq, gridworldInit2_eq,
    gridworldDest1_eq, gridworldDest2_eq]

/-- Along the entire $16$-step optimal trajectory `gridworldOptTraj`, the two players never occupy
the same cell. -/
theorem gridworldOptTraj_collision_free :
    ∀ t ≤ 16, (gridworldOptTraj t).1 ≠ (gridworldOptTraj t).2 := by
  intro t ht
  interval_cases t <;>
    simp [gridworldOptTraj, gridworldJointStep_apply, gridworldStep_apply,
      gridworldOptAct1, gridworldOptAct2, gridworldInit1_eq, gridworldInit2_eq]

/-- The cumulative two-player reward accumulated over the $16$-step collision-free optimal
trajectory `gridworldOptTraj` equals $20$ (`\label{tab:opt_grid}`, `main.tex:583`). -/
theorem gridworldOptTraj_totalReward_eq_twenty :
    ∑ t ∈ range 16,
      (gridworldPlayerReward gridworldDest1
          (gridworldOptTraj t).1 (gridworldOptTraj t).2
          (gridworldOptAct1 t) (gridworldOptAct2 t) +
        gridworldPlayerReward gridworldDest2
          (gridworldOptTraj t).2 (gridworldOptTraj t).1
          (gridworldOptAct2 t) (gridworldOptAct1 t)) = 20 := by
  rw [← Fin.sum_univ_eq_sum_range]
  have hterm : ∀ t : Fin 16,
      gridworldPlayerReward gridworldDest1
          (gridworldOptTraj t.1).1 (gridworldOptTraj t.1).2
          (gridworldOptAct1 t.1) (gridworldOptAct2 t.1) +
        gridworldPlayerReward gridworldDest2
          (gridworldOptTraj t.1).2 (gridworldOptTraj t.1).1
          (gridworldOptAct2 t.1) (gridworldOptAct1 t.1) =
        if (t.1 : ℕ) = 15 then (20 : ℝ) else 0 := by
    intro t
    fin_cases t <;>
      norm_num [gridworldOptTraj, gridworldJointStep_apply, gridworldOptAct1, gridworldOptAct2,
        gridworldPlayerReward_apply, gridworldIsOffGrid_apply, gridworldStep_apply,
        gridworldDest1_eq, gridworldDest2_eq, gridworldInit1_eq, gridworldInit2_eq]
  rw [sum_congr rfl fun t _ ↦ hterm t, Finset.sum_eq_single ⟨15, by decide⟩]
  · simp
  · intro b _ hb
    have hb' : (b.1 : ℕ) ≠ 15 := fun h ↦ hb (Fin.ext h)
    simp [hb']
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Along the $16$-step collision-free optimal trajectory `gridworldOptTraj` of `gridworldGame`,
the cumulative sum of both players' stage rewards equals $20$ (`\label{tab:opt_grid}`,
`main.tex:583`). -/
theorem gridworldGame_optTraj_totalReward_eq_twenty (γ₁ γ₂ : ℝ) :
    ∑ t ∈ range 16,
      ((gridworldGame γ₁ γ₂).r₁ (gridworldOptTraj t) (gridworldOptAct1 t) (gridworldOptAct2 t) +
        (gridworldGame γ₁ γ₂).r₂ (gridworldOptTraj t) (gridworldOptAct1 t)
          (gridworldOptAct2 t)) = 20 := by
  simp only [gridworldGame_r₁, gridworldGame_r₂]
  exact gridworldOptTraj_totalReward_eq_twenty

/-! ### 3. DQN exploration-rate and learning-rate decay schedules -/

/-- Exploration-exploitation rate update $\epsilon_{t+1} = \epsilon_t - 1 / t$ at epoch $t$ in the
partial-information Deep $Q$-Network (DQN) learning algorithm. -/
noncomputable def sgDQNExplorationStep (ε : ℝ) (t : ℕ) : ℝ :=
  ε - 1 / (t : ℝ)

@[simp]
lemma sgDQNExplorationStep_apply (ε : ℝ) (t : ℕ) :
    sgDQNExplorationStep ε t = ε - 1 / (t : ℝ) := by
  rw [sgDQNExplorationStep]

/-- At epoch $t = 1$ with initial exploration rate $\epsilon_1 = 1$, a single exploration-rate
decay step gives $\epsilon_2 = 0$. -/
theorem sgDQNExplorationStep_one : sgDQNExplorationStep 1 1 = 0 := by
  norm_num [sgDQNExplorationStep_apply]

/-- For every epoch $t \ge 1$, the exploration-rate update `sgDQNExplorationStep ε t` strictly
decreases $\epsilon$. -/
theorem sgDQNExplorationStep_lt {ε : ℝ} {t : ℕ} (ht : 1 ≤ t) :
    sgDQNExplorationStep ε t < ε := by
  rw [sgDQNExplorationStep_apply]
  have ht0 : 0 < t := by omega
  have hpos : (0 : ℝ) < 1 / (t : ℝ) := by positivity
  linarith

/-- Learning-rate decay update $l_{t+1} = l_t / (1 + \mathrm{decay} \cdot T)$ with decay parameter
`decay` and epoch horizon $T$ in the partial-information Deep $Q$-Network (DQN) learning
algorithm. -/
noncomputable def sgDQNLearningRateStep (l decay : ℝ) (T : ℕ) : ℝ :=
  l / (1 + decay * (T : ℝ))

@[simp]
lemma sgDQNLearningRateStep_apply (l decay : ℝ) (T : ℕ) :
    sgDQNLearningRateStep l decay T = l / (1 + decay * (T : ℝ)) := by
  rw [sgDQNLearningRateStep]

/-- For a strictly positive learning rate $l > 0$ and nonnegative decay parameter
$\mathrm{decay} \ge 0$, the decayed learning rate `sgDQNLearningRateStep l decay T` remains
strictly positive for every epoch horizon $T$. -/
theorem sgDQNLearningRateStep_pos {l decay : ℝ} (hl : 0 < l) (hdecay : 0 ≤ decay) (T : ℕ) :
    0 < sgDQNLearningRateStep l decay T := by
  rw [sgDQNLearningRateStep_apply]
  positivity

end Papers.arxiv_2302_10830

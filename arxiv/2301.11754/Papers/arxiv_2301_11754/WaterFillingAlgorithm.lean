module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Borzoo Rassouli, Deniz Gündüz,
   "Information-Theoretic Privacy-Preserving Schemes Based On Perfect Privacy", arXiv:2301.11754
   (v1), https://arxiv.org/abs/2301.11754. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_11754.FullObservationStructure

/-!
# Water-Filling Privacy Mechanism, Invariance, Step Bounds, and Lower Bound

Conditional kernels $p_{Y \mid X}$, the iterative water-filling privacy mechanism (`Algorithm 1`),
its $p_X$-invariance (`Remark 4`), step and active-atom cardinality bounds (`Remark 5`), the
general lower bound on $G_0(X, Y)$ (`Theorem 1`, `Eq. (8)`), and the explicit $3 \times 3$ example
(`Example 1`) for `arXiv:2301.11754v1`.

## Main declarations

- `Papers.arxiv_2301_11754.condProbYX`, `Papers.arxiv_2301_11754.condKernelYX`: conditional
  probabilities $p_{Y \mid X}(y \mid x)$ and Markov kernel extraction from $p_{XY}$.
- `Papers.arxiv_2301_11754.WaterFillResidual`, `Papers.arxiv_2301_11754.waterFillSteps`,
  `Papers.arxiv_2301_11754.alg1Channel`: water-filling state invariant and privacy mechanism
  depending solely on $p_{Y \mid X}$.
- `Papers.arxiv_2301_11754.mutualInfo2_fullXU_alg1Channel`: $p_X$-invariance $I(X; U) = 0$ for
  every input distribution $p_X$ (`Remark 4`).
- `Papers.arxiv_2301_11754.alg1_steps_le`, `Papers.arxiv_2301_11754.alg1_active_atoms_le`:
  iteration bound $N \le |\mathrm{supp}(X, Y)| - |\mathcal{I}| - |\mathcal{X}| + 1$ and active
  atom bound $\le |\mathrm{supp}(X, Y)| - |\mathcal{X}| + 1$ (`Remark 5`).
- `Papers.arxiv_2301_11754.fullTradeoff_zero_ge`: lower bound on $G_0(X, Y)$ (`Theorem 1`,
  `Eq. (8)`).
- `Papers.arxiv_2301_11754.ex1CondKernel`, `Papers.arxiv_2301_11754.ex1Channel`,
  `Papers.arxiv_2301_11754.ex1Channel_spec`: explicit $3 \times 3$ channel and $p_X$-invariant
  7-atom mechanism (`Example 1`).

## Source correspondence

- Section III (`Algorithm 1`): `condProbYX`, `condKernelYX`, `WaterFillResidual`,
  `waterFillSteps`, `alg1Channel`.
- Section III (`Remark 4`): `mutualInfo2_fullXU_alg1Channel`.
- Section III (`Remark 5`): `alg1_steps_le`, `alg1_active_atoms_le`.
- Section III (`Theorem 1`, `Eq. (8)`): `fullTradeoff_zero_ge`.
- Section III (`Example 1`): `ex1CondKernel`, `ex1Channel`, `ex1Channel_spec`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2301_11754

variable {X Y : Type*}

/-- Conditional probability $p_{Y \mid X}(y \mid x) = p_{XY}(x, y) / p_X(x)$, totalized to $0$
when $p_X(x) = 0$. -/
@[nolint defsWithUnderscore]
def condProbYX (pXY : PMF (X × Y)) (y : Y) (x : X) : ℝ :=
  if hx : jointFst pXY x ≠ 0 then
    pmfReal (condPMF (pXY.map Prod.swap) x (by simpa [jointSnd_map_swap] using hx)) y
  else 0

/-- Definitional unfolding of `condProbYX` as a ratio of real PMF masses. -/
@[simp, grind =] lemma condProbYX_apply (pXY : PMF (X × Y)) (y : Y) (x : X) :
    condProbYX pXY y x = pmfReal pXY (x, y) / pmfReal (jointFst pXY) x := by
  by_cases hx : jointFst pXY x = 0
  · simp [condProbYX, hx, (pmfReal_eq_zero_iff _ _).2 hx]
  · simp only [condProbYX, dite_eq_left hx, pmfReal_condPMF, jointSnd_map_swap]
    have hswap : pXY.map Prod.swap = pXY.map (Equiv.prodComm X Y) := rfl
    rw [hswap, pmfReal_map_equiv]
    rfl

/-- Nonnegativity of `condProbYX pXY y x`. -/
lemma condProbYX_nonneg (pXY : PMF (X × Y)) (y : Y) (x : X) :
    0 ≤ condProbYX pXY y x := by
  rw [condProbYX_apply]
  exact div_nonneg (pmfReal_nonneg _ _) (pmfReal_nonneg _ _)

/-- Multiplication identity $p_X(x) \cdot p_{Y \mid X}(y \mid x) = p_{XY}(x, y)$. -/
lemma mul_condProbYX (pXY : PMF (X × Y)) (x : X) (y : Y) :
    pmfReal (jointFst pXY) x * condProbYX pXY y x = pmfReal pXY (x, y) := by
  rw [condProbYX_apply]
  by_cases hx : jointFst pXY x = 0
  · simp [(pmfReal_eq_zero_iff _ _).2 hx, pmfReal_eq_zero_of_jointFst_eq_zero pXY hx y]
  · exact mul_div_cancel₀ _ ((pmfReal_pos_iff _ _).2 hx).ne'

/-- Conditional Markov kernel $p_{Y \mid X} : \mathcal{X} \to \Delta(\mathcal{Y})$ extracted from
a joint PMF `pXY`, defaulting to a point mass on zero-probability rows. -/
@[nolint defsWithUnderscore]
def condKernelYX [Nonempty Y] (pXY : PMF (X × Y)) : X → PMF Y :=
  fun x ↦ if hx : jointFst pXY x ≠ 0 then
    condPMF (pXY.map Prod.swap) x (by simpa [jointSnd_map_swap] using hx)
  else PMF.pure (Nonempty.some inferInstance)

/-- Reconstructing `pXY` from its first marginal `jointFst pXY` and `condKernelYX pXY`. -/
@[simp] lemma channelJoint_condKernelYX [Finite X] [Finite Y] [Nonempty Y]
    (pXY : PMF (X × Y)) :
    channelJoint (jointFst pXY) (condKernelYX pXY) = pXY := by
  have := Fintype.ofFinite X; have := Fintype.ofFinite Y
  refine pmf_ext_real fun ⟨x, y⟩ ↦ ?_
  rw [pmfReal_channelJoint]
  by_cases hx : jointFst pXY x = 0
  · simp [(pmfReal_eq_zero_iff _ _).2 hx, pmfReal_eq_zero_of_jointFst_eq_zero pXY hx y]
  · have hcond : pmfReal (condKernelYX pXY x) y = condProbYX pXY y x := by
      simp [condKernelYX, condProbYX, hx]
    rw [hcond, mul_condProbYX]

/-- Pointwise evaluation of `condKernelYX pXY` on positive-mass rows. -/
lemma pmfReal_condKernelYX_of_ne [Nonempty Y]
    (pXY : PMF (X × Y)) {x : X} (hx : jointFst pXY x ≠ 0) (y : Y) :
    pmfReal (condKernelYX pXY x) y = condProbYX pXY y x := by
  simp [condKernelYX, condProbYX, hx]

/-- Common minimum mass $\min_{x \in \mathcal{X}} p_{Y \mid X}(y \mid x)$ across rows. -/
@[nolint defsWithUnderscore]
def commonMinYX [Fintype X] [Nonempty X] (pYX : X → PMF Y) (y : Y) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun x : X ↦ pmfReal (pYX x) y

/-- Definitional unfolding of `commonMinYX`. -/
lemma commonMinYX_def [Fintype X] [Nonempty X] (pYX : X → PMF Y) (y : Y) :
    commonMinYX pYX y =
      Finset.univ.inf' Finset.univ_nonempty fun x : X ↦ pmfReal (pYX x) y := by
  unfold commonMinYX; rfl

/-- Nonnegativity of `commonMinYX pYX y`. -/
@[simp] lemma commonMinYX_nonneg [Fintype X] [Nonempty X]
    (pYX : X → PMF Y) (y : Y) : 0 ≤ commonMinYX pYX y :=
  Finset.le_inf' Finset.univ_nonempty _ fun x _ ↦ pmfReal_nonneg (pYX x) y

/-- Row-wise upper bound $\min_{x'} p_{Y \mid X}(y \mid x') \le p_{Y \mid X}(y \mid x)$. -/
lemma commonMinYX_le [Fintype X] [Nonempty X]
    (pYX : X → PMF Y) (x : X) (y : Y) :
    commonMinYX pYX y ≤ pmfReal (pYX x) y :=
  Finset.inf'_le _ (Finset.mem_univ x)

/-- Sum bound $\sum_{y \in \mathcal{Y}} \min_{x \in \mathcal{X}} p_{Y \mid X}(y \mid x) \le 1$. -/
lemma sum_commonMinYX_le_one [Fintype X] [Nonempty X] [Fintype Y] (pYX : X → PMF Y) :
    ∑ y : Y, commonMinYX pYX y ≤ 1 := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  calc ∑ y : Y, commonMinYX pYX y
      ≤ ∑ y : Y, pmfReal (pYX x₀) y := Finset.sum_le_sum fun y _ ↦ commonMinYX_le pYX x₀ y
    _ = 1 := sum_pmfReal_eq_one (pYX x₀)

/-- State of the water-filling procedure on a Markov kernel $\mathcal{X} \to \Delta(\mathcal{Y})$,
maintaining nonnegative residual weights `remLevel x y` with equal row sums `rowSum`. -/
structure WaterFillResidual (X Y : Type*) [Fintype X] [Fintype Y] where
  /-- Remaining residual probability weight at `(x, y)`. -/
  remLevel : X → Y → ℝ
  /-- Common remaining weight per row `x`. -/
  rowSum : ℝ
  /-- Pointwise nonnegativity of residual weights. -/
  nonneg : ∀ x y, 0 ≤ remLevel x y
  /-- Row-sum invariance across all rows `x`. -/
  row_sum : ∀ x, ∑ y : Y, remLevel x y = rowSum

attribute [nolint defsWithUnderscore] WaterFillResidual.remLevel WaterFillResidual.rowSum

/-- Initial water-filling state $a_1(x, y) = p_{Y \mid X}(y \mid x) - \min_{x'} p_{Y \mid X}(y \mid
x')$ with common row sum $1 - \sum_y \min_{x'} p_{Y \mid X}(y \mid x')$. -/
@[nolint defsWithUnderscore]
def initWaterFillResidual [Fintype X] [Nonempty X] [Fintype Y] (pYX : X → PMF Y) :
    WaterFillResidual X Y where
  remLevel x y := pmfReal (pYX x) y - commonMinYX pYX y
  rowSum := 1 - ∑ y : Y, commonMinYX pYX y
  nonneg x y := sub_nonneg.mpr (commonMinYX_le pYX x y)
  row_sum x := by
    rw [Finset.sum_sub_distrib, sum_pmfReal_eq_one]

/-- Initial residual water level at `(x, y)`. -/
@[simp] lemma initWaterFillResidual_remLevel [Fintype X] [Nonempty X] [Fintype Y]
    (pYX : X → PMF Y) (x : X) (y : Y) :
    (initWaterFillResidual pYX).remLevel x y = pmfReal (pYX x) y - commonMinYX pYX y := by
  unfold initWaterFillResidual; rfl

/-- Active cells `(x, y)` with strictly positive residual water level. -/
@[nolint defsWithUnderscore]
def waterFillPosCells [Fintype X] [Fintype Y] (s : WaterFillResidual X Y) : Finset (X × Y) :=
  Finset.univ.filter fun p : X × Y ↦ 0 < s.remLevel p.1 p.2

private lemma WaterFillResidual.rowSum_nonneg [Fintype X] [Nonempty X] [Fintype Y]
    (s : WaterFillResidual X Y) : 0 ≤ s.rowSum := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  rw [← s.row_sum x₀]
  exact Finset.sum_nonneg fun y _ ↦ s.nonneg x₀ y

private lemma waterFillPosCells_nonempty [Fintype X] [Nonempty X] [Fintype Y]
    (s : WaterFillResidual X Y) (hpos : 0 < s.rowSum) :
    (waterFillPosCells s).Nonempty := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  have h0 : ∑ y : Y, s.remLevel x₀ y = 0 := by
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    have hmem : (x₀, y) ∉ waterFillPosCells s := hempty ▸ Finset.notMem_empty (x₀, y)
    simp only [waterFillPosCells, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hmem
    exact le_antisymm hmem (s.nonneg x₀ y)
  linarith [s.row_sum x₀]

private def waterFillMinCell [Fintype X] [Nonempty X] [Fintype Y]
    (s : WaterFillResidual X Y) (hpos : 0 < s.rowSum) : X × Y :=
  (Finset.exists_min_image (waterFillPosCells s) (fun p ↦ s.remLevel p.1 p.2)
    (waterFillPosCells_nonempty s hpos)).choose

private lemma waterFillMinCell_mem [Fintype X] [Nonempty X] [Fintype Y]
    (s : WaterFillResidual X Y) (hpos : 0 < s.rowSum) :
    waterFillMinCell s hpos ∈ waterFillPosCells s :=
  (Finset.exists_min_image (waterFillPosCells s) (fun p ↦ s.remLevel p.1 p.2)
    (waterFillPosCells_nonempty s hpos)).choose_spec.1

private lemma waterFillMinCell_le [Fintype X] [Nonempty X] [Fintype Y]
    (s : WaterFillResidual X Y) (hpos : 0 < s.rowSum) {p : X × Y}
    (hp : p ∈ waterFillPosCells s) :
    s.remLevel (waterFillMinCell s hpos).1 (waterFillMinCell s hpos).2 ≤ s.remLevel p.1 p.2 :=
  (Finset.exists_min_image (waterFillPosCells s) (fun p ↦ s.remLevel p.1 p.2)
    (waterFillPosCells_nonempty s hpos)).choose_spec.2 p hp

private def waterFillRowPos [Fintype X] [Fintype Y]
    (s : WaterFillResidual X Y) (x : X) : Finset Y :=
  Finset.univ.filter fun y : Y ↦ 0 < s.remLevel x y

private lemma waterFillRowPos_nonempty [Fintype X] [Fintype Y]
    (s : WaterFillResidual X Y) (hpos : 0 < s.rowSum) (x : X) :
    (waterFillRowPos s x).Nonempty := by
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  have h0 : ∑ y : Y, s.remLevel x y = 0 := by
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    have hmem : y ∉ waterFillRowPos s x := hempty ▸ Finset.notMem_empty y
    simp only [waterFillRowPos, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hmem
    exact le_antisymm hmem (s.nonneg x y)
  linarith [s.row_sum x]

private def waterFillStepTarget [Fintype X] [Nonempty X] [Fintype Y]
    (s : WaterFillResidual X Y) (hpos : 0 < s.rowSum) (x : X) : Y :=
  let yStar := (waterFillMinCell s hpos).2
  if 0 < s.remLevel x yStar then yStar
  else (Finset.exists_min_image (waterFillRowPos s x) (fun y ↦ s.remLevel x y)
    (waterFillRowPos_nonempty s hpos x)).choose

private lemma waterFillStepTarget_pos [Fintype X] [Nonempty X] [Fintype Y]
    (s : WaterFillResidual X Y) (hpos : 0 < s.rowSum) (x : X) :
    0 < s.remLevel x (waterFillStepTarget s hpos x) := by
  dsimp only [waterFillStepTarget]
  split_ifs with h
  · exact h
  · exact (Finset.mem_filter.1 (Finset.exists_min_image (waterFillRowPos s x)
      (fun y ↦ s.remLevel x y) (waterFillRowPos_nonempty s hpos x)).choose_spec.1).2

private lemma waterFillStepTarget_min [Fintype X] [Nonempty X] [Fintype Y]
    (s : WaterFillResidual X Y) (hpos : 0 < s.rowSum) :
    waterFillStepTarget s hpos (waterFillMinCell s hpos).1 = (waterFillMinCell s hpos).2 := by
  have hmem := Finset.mem_filter.1 (waterFillMinCell_mem s hpos)
  exact ite_eq_left hmem.2

private def waterFillNextState [Fintype X] [Nonempty X] [Fintype Y] [DecidableEq Y]
    (s : WaterFillResidual X Y) (hpos : 0 < s.rowSum) : WaterFillResidual X Y :=
  let pStar := waterFillMinCell s hpos
  let w := s.remLevel pStar.1 pStar.2
  let g := waterFillStepTarget s hpos
  { remLevel := fun x y ↦ if y = g x then s.remLevel x y - w else s.remLevel x y
    rowSum := s.rowSum - w
    nonneg := fun x y ↦ by
      by_cases hy : y = g x
      · rw [ite_eq_left hy, sub_nonneg]
        exact waterFillMinCell_le s hpos
          (Finset.mem_filter.2 ⟨Finset.mem_univ (x, y), hy ▸ waterFillStepTarget_pos s hpos x⟩)
      · rw [ite_eq_right hy]
        exact s.nonneg x y
    row_sum := fun x ↦ by
      have hterm : ∀ y : Y, (if y = g x then s.remLevel x y - w else s.remLevel x y) =
          s.remLevel x y - if y = g x then w else 0 := fun y ↦ by
        split_ifs <;> ring
      simp_rw [hterm, Finset.sum_sub_distrib, s.row_sum x,
        Finset.sum_ite_eq' Finset.univ (g x) (fun _ ↦ w)]
      simp only [Finset.mem_univ, ↓reduceIte] }

private lemma waterFillPosCells_card_nextState_lt [Fintype X] [Nonempty X] [Fintype Y]
    [DecidableEq Y] (s : WaterFillResidual X Y) (hpos : 0 < s.rowSum) :
    (waterFillPosCells (waterFillNextState s hpos)).card < (waterFillPosCells s).card := by
  classical
  let pStar := waterFillMinCell s hpos
  have hpStar_mem : pStar ∈ waterFillPosCells s := waterFillMinCell_mem s hpos
  have hpStar_not_mem : pStar ∉ waterFillPosCells (waterFillNextState s hpos) := by
    rw [waterFillPosCells, Finset.mem_filter, eq_true (Finset.mem_univ _), true_and, not_lt]
    dsimp only [waterFillNextState]
    rw [ite_eq_left (waterFillStepTarget_min s hpos).symm, sub_self]
  have hsub :
      waterFillPosCells (waterFillNextState s hpos) ⊆ (waterFillPosCells s).erase pStar := by
    rintro ⟨x, y⟩ hxy
    rw [Finset.mem_erase, waterFillPosCells, Finset.mem_filter, eq_true (Finset.mem_univ _),
      true_and]
    refine ⟨fun heq ↦ hpStar_not_mem (heq ▸ hxy), ?_⟩
    rw [waterFillPosCells, Finset.mem_filter, eq_true (Finset.mem_univ _), true_and] at hxy
    dsimp only [waterFillNextState] at hxy
    split_ifs at hxy
    · have hw_pos : 0 < s.remLevel pStar.1 pStar.2 := (Finset.mem_filter.1 hpStar_mem).2
      linarith
    · exact hxy
  exact (Finset.card_le_card hsub).trans_lt (Finset.card_erase_lt_of_mem hpStar_mem)

/-- Recursive water-filling step sequence `(weight, target)` starting from state `s`. -/
@[nolint defsWithUnderscore]
def waterFillSteps [Fintype X] [Nonempty X] [Fintype Y] [DecidableEq Y]
    (s : WaterFillResidual X Y) : List (ℝ × (X → Y)) :=
  if hpos : 0 < s.rowSum then
    let pStar := waterFillMinCell s hpos
    ⟨s.remLevel pStar.1 pStar.2, waterFillStepTarget s hpos⟩ ::
      waterFillSteps (waterFillNextState s hpos)
  else []
termination_by (waterFillPosCells s).card
decreasing_by exact waterFillPosCells_card_nextState_lt s hpos

/-- Strictly positive step weights along `waterFillSteps`. -/
lemma waterFillSteps_weights_pos [Fintype X] [Nonempty X] [Fintype Y] [DecidableEq Y]
    (s : WaterFillResidual X Y) :
    ∀ p ∈ waterFillSteps s, 0 < p.1 := by
  induction hn : (waterFillPosCells s).card using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    rw [waterFillSteps]
    split_ifs with hpos
    · have hlt := waterFillPosCells_card_nextState_lt s hpos
      rw [hn] at hlt
      rintro ⟨w, g⟩ hmem
      rcases List.mem_cons.1 hmem with hhead | htail
      · cases hhead
        exact (Finset.mem_filter.1 (waterFillMinCell_mem s hpos)).2
      · exact ih _ hlt (waterFillNextState s hpos) rfl ⟨w, g⟩ htail
    · simp

/-- Total weight assigned to cell `(x, y)` across `waterFillSteps s`. -/
lemma waterFillSteps_sum_indicator [Fintype X] [Nonempty X] [Fintype Y] [DecidableEq Y]
    (s : WaterFillResidual X Y) (x : X) (y : Y) :
    ((waterFillSteps s).map fun p ↦ if p.2 x = y then p.1 else 0).sum = s.remLevel x y := by
  induction hn : (waterFillPosCells s).card using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    rw [waterFillSteps]
    split_ifs with hpos
    · have hlt := waterFillPosCells_card_nextState_lt s hpos
      rw [hn] at hlt
      simp only [List.map_cons, List.sum_cons]
      rw [ih _ hlt (waterFillNextState s hpos) rfl]
      dsimp only [waterFillNextState]
      by_cases hy : waterFillStepTarget s hpos x = y
      · have hy' : y = waterFillStepTarget s hpos x := hy.symm
        rw [ite_eq_left hy, ite_eq_left hy']
        ring
      · have hy' : y ≠ waterFillStepTarget s hpos x := Ne.symm hy
        rw [ite_eq_right hy, ite_eq_right hy', zero_add]
    · have hrs0 : s.rowSum = 0 := le_antisymm (not_lt.mp hpos) s.rowSum_nonneg
      have hrem0 : s.remLevel x y = 0 := by
        have hle : s.remLevel x y ≤ ∑ y' : Y, s.remLevel x y' :=
          Finset.single_le_sum (fun y' _ ↦ s.nonneg x y') (Finset.mem_univ y)
        rw [s.row_sum x, hrs0] at hle
        exact le_antisymm hle (s.nonneg x y)
      simp [hrem0]

private lemma waterFillSteps_sum_weights [Fintype X] [Nonempty X] [Fintype Y] [DecidableEq Y]
    (s : WaterFillResidual X Y) :
    ((waterFillSteps s).map Prod.fst).sum = s.rowSum := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have h1 : ((waterFillSteps s).map Prod.fst).sum =
      ∑ y : Y, ((waterFillSteps s).map fun p ↦ if p.2 x₀ = y then p.1 else 0).sum := by
    induction waterFillSteps s with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
      rw [Finset.sum_ite_eq Finset.univ (hd.2 x₀) (fun _ ↦ hd.1)]
      simp only [Finset.mem_univ, ↓reduceIte]
  rw [h1]
  simp_rw [waterFillSteps_sum_indicator s x₀, s.row_sum x₀]

private lemma card_le_waterFillPosCells_of_last [Fintype X] [Nonempty X] [Fintype Y] [DecidableEq Y]
    (s : WaterFillResidual X Y) (hpos : 0 < s.rowSum)
    (_hlast : ¬(0 < (waterFillNextState s hpos).rowSum)) :
    Fintype.card X ≤ (waterFillPosCells s).card := by
  rw [← Fintype.card_coe]
  refine Fintype.card_le_of_injective
    (fun x : X ↦ (⟨(x, waterFillStepTarget s hpos x),
      Finset.mem_filter.2 ⟨Finset.mem_univ (x, waterFillStepTarget s hpos x),
        waterFillStepTarget_pos s hpos x⟩⟩ : waterFillPosCells s))
    (fun x₁ x₂ h ↦ (Prod.mk.inj (Subtype.ext_iff.mp h)).1)

private lemma waterFillSteps_length_aux [Fintype X] [Nonempty X] [Fintype Y] [DecidableEq Y]
    (n : ℕ) (s : WaterFillResidual X Y) (hn : (waterFillPosCells s).card ≤ n)
    (hpos : 0 < s.rowSum) :
    Fintype.card X ≤ (waterFillPosCells s).card ∧
      (waterFillSteps s).length ≤ (waterFillPosCells s).card - Fintype.card X + 1 := by
  induction n generalizing s with
  | zero =>
    have hpos_card := (waterFillPosCells_nonempty s hpos).card_pos
    omega
  | succ k ih =>
    rw [waterFillSteps, dite_eq_left hpos]
    simp only [List.length_cons]
    have hlt := waterFillPosCells_card_nextState_lt s hpos
    by_cases hnext : 0 < (waterFillNextState s hpos).rowSum
    · obtain ⟨hcard_next, hlen_next⟩ := ih (waterFillNextState s hpos) (by omega) hnext
      refine ⟨hcard_next.trans hlt.le, ?_⟩
      omega
    · have hnil : waterFillSteps (waterFillNextState s hpos) = [] := by
        rw [waterFillSteps, dite_eq_right hnext]
      have hcard := card_le_waterFillPosCells_of_last s hpos hnext
      rw [hnil, List.length_nil]
      refine ⟨hcard, ?_⟩
      omega

private def alg1Weight [Fintype X] [Nonempty X] [Fintype Y] [DecidableEq Y]
    (pYX : X → PMF Y) (xy : X × Y) :
    Y ⊕ Fin (waterFillSteps (initWaterFillResidual pYX)).length → ℝ
  | Sum.inl y' =>
      if 0 < pmfReal (pYX xy.1) xy.2 then
        if y' = xy.2 then commonMinYX pYX xy.2 / pmfReal (pYX xy.1) xy.2 else 0
      else if y' = xy.2 then 1 else 0
  | Sum.inr k =>
      let steps := waterFillSteps (initWaterFillResidual pYX)
      if 0 < pmfReal (pYX xy.1) xy.2 then
        if (steps[k]).2 xy.1 = xy.2 then (steps[k]).1 / pmfReal (pYX xy.1) xy.2 else 0
      else 0

private lemma alg1Weight_nonneg [Fintype X] [Nonempty X] [Fintype Y] [DecidableEq Y]
    (pYX : X → PMF Y) (xy : X × Y)
    (u : Y ⊕ Fin (waterFillSteps (initWaterFillResidual pYX)).length) :
    0 ≤ alg1Weight pYX xy u := by
  rcases u with y' | k
  · dsimp only [alg1Weight]
    split_ifs
    · exact div_nonneg (commonMinYX_nonneg _ _) (pmfReal_nonneg _ _)
    · exact le_rfl
    · exact zero_le_one
    · exact le_rfl
  · dsimp only [alg1Weight]
    split_ifs with hpos _
    · exact div_nonneg (waterFillSteps_weights_pos _ _ (List.getElem_mem k.isLt)).le hpos.le
    · exact le_rfl
    · exact le_rfl

private lemma sum_alg1Weight [Fintype X] [Nonempty X] [Fintype Y] [DecidableEq Y]
    (pYX : X → PMF Y) (xy : X × Y) :
    ∑ u : Y ⊕ Fin (waterFillSteps (initWaterFillResidual pYX)).length, alg1Weight pYX xy u = 1 := by
  rcases xy with ⟨x, y⟩
  rw [Fintype.sum_sum_type]
  dsimp only [alg1Weight]
  by_cases hpos : 0 < pmfReal (pYX x) y
  · simp only [hpos, ↓reduceIte, Finset.sum_ite_eq' Finset.univ y, Finset.mem_univ]
    have hsum_k : (∑ k : Fin (waterFillSteps (initWaterFillResidual pYX)).length,
        if ((waterFillSteps (initWaterFillResidual pYX))[k]).2 x = y then
          ((waterFillSteps (initWaterFillResidual pYX))[k]).1 / pmfReal (pYX x) y else 0) =
        (pmfReal (pYX x) y - commonMinYX pYX y) / pmfReal (pYX x) y := by
      have hterm : ∀ k : Fin (waterFillSteps (initWaterFillResidual pYX)).length,
          (if ((waterFillSteps (initWaterFillResidual pYX))[k]).2 x = y then
            ((waterFillSteps (initWaterFillResidual pYX))[k]).1 / pmfReal (pYX x) y else 0) =
          (if ((waterFillSteps (initWaterFillResidual pYX))[k]).2 x = y then
            ((waterFillSteps (initWaterFillResidual pYX))[k]).1 else 0) / pmfReal (pYX x) y :=
        fun k ↦ by
          split_ifs
          · rfl
          · exact (zero_div _).symm
      simp_rw [hterm, ← Finset.sum_div,
        ← list_sum_map_eq_fin_sum (waterFillSteps (initWaterFillResidual pYX))
          (fun p ↦ if p.2 x = y then p.1 else 0),
        waterFillSteps_sum_indicator]
      rfl
    rw [hsum_k, ← add_div, add_sub_cancel, div_self hpos.ne']
  · simp only [hpos, ↓reduceIte, Finset.sum_ite_eq' Finset.univ y,
      Finset.mem_univ, Finset.sum_const_zero, add_zero]

/-- Water-filling privacy mechanism on $X \times Y$ constructed solely from the conditional
distribution $p_{Y \mid X} : \mathcal{X} \to \Delta(\mathcal{Y})$, independent of $p_X$. -/
@[nolint defsWithUnderscore]
def alg1Channel [Fintype X] [Nonempty X] [Fintype Y] [DecidableEq Y]
    (pYX : X → PMF Y) :
    X × Y → PMF (Y ⊕ Fin (waterFillSteps (initWaterFillResidual pYX)).length) :=
  fun xy ↦ pmfOfReal (alg1Weight pYX xy) (alg1Weight_nonneg pYX xy) (sum_alg1Weight pYX xy)

/-- Joint mass of `alg1Channel pYX` on common-minimum atom `Sum.inl y₀`. -/
lemma alg1Channel_fullJoint_inl [Fintype X] [Nonempty X] [Fintype Y] [DecidableEq Y]
    (pX : PMF X) (pYX : X → PMF Y) (x : X) (y y₀ : Y) :
    pmfReal (fullJoint (channelJoint pX pYX) (alg1Channel pYX)) ((x, y), Sum.inl y₀) =
      pmfReal pX x * (if y = y₀ then commonMinYX pYX y₀ else 0) := by
  rw [pmfReal_fullJoint, pmfReal_channelJoint, alg1Channel, pmfReal_pmfOfReal]
  dsimp only [alg1Weight]
  by_cases hpos : 0 < pmfReal (pYX x) y
  · rw [ite_eq_left hpos]
    by_cases hy : y = y₀
    · rcases hy with rfl
      rw [ite_eq_left rfl, ite_eq_left rfl, mul_assoc, mul_div_cancel₀ _ hpos.ne']
    · have hy' : y₀ ≠ y := Ne.symm hy
      rw [ite_eq_right hy', ite_eq_right hy, mul_zero, mul_zero]
  · have hyx0 : pmfReal (pYX x) y = 0 := le_antisymm (not_lt.mp hpos) (pmfReal_nonneg _ _)
    rw [hyx0, mul_zero, zero_mul]
    by_cases hy : y = y₀
    · rcases hy with rfl
      have hc0 : commonMinYX pYX y = 0 :=
        le_antisymm (hyx0 ▸ commonMinYX_le pYX x y) (commonMinYX_nonneg pYX y)
      simp [hc0]
    · simp [hy]

/-- Joint mass of `alg1Channel pYX` on water-filling step atom `Sum.inr k`. -/
lemma alg1Channel_fullJoint_inr [Fintype X] [Nonempty X] [Fintype Y] [DecidableEq Y]
    (pX : PMF X) (pYX : X → PMF Y) (x : X) (y : Y)
    (k : Fin (waterFillSteps (initWaterFillResidual pYX)).length) :
    pmfReal (fullJoint (channelJoint pX pYX) (alg1Channel pYX)) ((x, y), Sum.inr k) =
      pmfReal pX x *
        (if y = ((waterFillSteps (initWaterFillResidual pYX))[k]).2 x then
          ((waterFillSteps (initWaterFillResidual pYX))[k]).1 else 0) := by
  rw [pmfReal_fullJoint, pmfReal_channelJoint, alg1Channel, pmfReal_pmfOfReal]
  dsimp only [alg1Weight]
  by_cases hpos : 0 < pmfReal (pYX x) y
  · rw [ite_eq_left hpos]
    by_cases hy : y = ((waterFillSteps (initWaterFillResidual pYX))[k]).2 x
    · rw [ite_eq_left hy.symm, ite_eq_left hy, mul_assoc, mul_div_cancel₀ _ hpos.ne']
    · rw [ite_eq_right (Ne.symm hy), ite_eq_right hy, mul_zero, mul_zero]
  · have hyx0 : pmfReal (pYX x) y = 0 := le_antisymm (not_lt.mp hpos) (pmfReal_nonneg _ _)
    rw [hyx0, mul_zero, zero_mul]
    by_cases hy : y = ((waterFillSteps (initWaterFillResidual pYX))[k]).2 x
    · exfalso
      have hw_pos : 0 < ((waterFillSteps (initWaterFillResidual pYX))[k]).1 :=
        waterFillSteps_weights_pos _ _ (List.getElem_mem k.isLt)
      have hle : ((waterFillSteps (initWaterFillResidual pYX))[k]).1 ≤
          ((waterFillSteps (initWaterFillResidual pYX)).map fun p ↦
            if p.2 x = y then p.1 else 0).sum := by
        rw [list_sum_map_eq_fin_sum]
        have h1 : ((waterFillSteps (initWaterFillResidual pYX))[k]).1 =
            if ((waterFillSteps (initWaterFillResidual pYX))[k]).2 x = y then
              ((waterFillSteps (initWaterFillResidual pYX))[k]).1 else 0 :=
          (ite_eq_left hy.symm).symm
        rw [h1]
        refine Finset.single_le_sum
          (f := fun i : Fin (waterFillSteps (initWaterFillResidual pYX)).length ↦
            if ((waterFillSteps (initWaterFillResidual pYX))[i]).2 x = y then
              ((waterFillSteps (initWaterFillResidual pYX))[i]).1 else 0)
          (fun i _ ↦ ?_) (Finset.mem_univ k)
        split_ifs
        · exact (waterFillSteps_weights_pos _ _ (List.getElem_mem i.isLt)).le
        · exact le_rfl
      rw [waterFillSteps_sum_indicator] at hle
      have hinit0 : (initWaterFillResidual pYX).remLevel x y = 0 :=
        le_antisymm (by dsimp [initWaterFillResidual]; linarith [commonMinYX_nonneg pYX y])
          ((initWaterFillResidual pYX).nonneg x y)
      linarith
    · rw [ite_eq_right hy, mul_zero]

/-- Output marginal mass of `alg1Channel pYX` on `Sum.inl y₀`. -/
lemma alg1Channel_fullU_inl [Fintype X] [Nonempty X] [Fintype Y] [DecidableEq Y]
    (pX : PMF X) (pYX : X → PMF Y) (y₀ : Y) :
    pmfReal (fullU (channelJoint pX pYX) (alg1Channel pYX)) (Sum.inl y₀) =
      commonMinYX pYX y₀ := by
  rw [pmfReal_fullU]
  simp_rw [← pmfReal_fullJoint, alg1Channel_fullJoint_inl, ← Finset.mul_sum,
    Finset.sum_ite_eq' Finset.univ y₀, eq_true (Finset.mem_univ y₀), ite_true, ← Finset.sum_mul,
    sum_pmfReal_eq_one, one_mul]

/-- Output marginal mass of `alg1Channel pYX` on `Sum.inr k`. -/
lemma alg1Channel_fullU_inr [Fintype X] [Nonempty X] [Fintype Y] [DecidableEq Y]
    (pX : PMF X) (pYX : X → PMF Y)
    (k : Fin (waterFillSteps (initWaterFillResidual pYX)).length) :
    pmfReal (fullU (channelJoint pX pYX) (alg1Channel pYX)) (Sum.inr k) =
      ((waterFillSteps (initWaterFillResidual pYX))[k]).1 := by
  rw [pmfReal_fullU]
  simp_rw [← pmfReal_fullJoint, alg1Channel_fullJoint_inr, ← Finset.mul_sum,
    Finset.sum_ite_eq' Finset.univ (((waterFillSteps (initWaterFillResidual pYX))[k]).2 _),
    eq_true (Finset.mem_univ _), ite_true, ← Finset.sum_mul, sum_pmfReal_eq_one, one_mul]

/-- $p_X$-invariance of `alg1Channel`: for any conditional kernel `pYX : X → PMF Y` and any input
distribution `pX : PMF X`, the mechanism `alg1Channel pYX` achieves exact zero privacy leakage
$I(X; U) = 0$. -/
theorem mutualInfo2_fullXU_alg1Channel [Fintype X] [Nonempty X] [Fintype Y] [DecidableEq Y]
    (pYX : X → PMF Y) (pX : PMF X) :
    mutualInfo2 (fullXU (channelJoint pX pYX) (alg1Channel pYX)) = 0 := by
  rw [mutualInfo2_eq_zero_iff, jointFst_fullXU, jointSnd_fullXU, jointFst_channelJoint]
  intro x u
  rcases u with y₀ | k
  · rw [pmfReal_fullXU]
    simp_rw [← pmfReal_fullJoint, alg1Channel_fullJoint_inl, ← Finset.mul_sum,
      Finset.sum_ite_eq' Finset.univ y₀, eq_true (Finset.mem_univ y₀), ite_true,
      alg1Channel_fullU_inl]
  · rw [pmfReal_fullXU]
    simp_rw [← pmfReal_fullJoint, alg1Channel_fullJoint_inr, ← Finset.mul_sum,
      Finset.sum_ite_eq' Finset.univ (((waterFillSteps (initWaterFillResidual pYX))[k]).2 x),
      eq_true (Finset.mem_univ _), ite_true, alg1Channel_fullU_inr]

/-- Conditional determinism of `alg1Channel`: for each realization `(x, u)`, at most one `y : Y`
has positive joint probability under `fullJoint (channelJoint pX pYX) (alg1Channel pYX)`. -/
lemma alg1Channel_unique_y [Fintype X] [Nonempty X] [Fintype Y] [DecidableEq Y]
    (pYX : X → PMF Y) (pX : PMF X) {x : X}
    {u : Y ⊕ Fin (waterFillSteps (initWaterFillResidual pYX)).length} {y₁ y₂ : Y}
    (h₁ : 0 < pmfReal (fullJoint (channelJoint pX pYX) (alg1Channel pYX)) ((x, y₁), u))
    (h₂ : 0 < pmfReal (fullJoint (channelJoint pX pYX) (alg1Channel pYX)) ((x, y₂), u)) :
    y₁ = y₂ := by
  rcases u with y₀ | k
  · rw [alg1Channel_fullJoint_inl] at h₁ h₂
    by_contra hne
    by_cases hy₁ : y₁ = y₀
    · have hy₂ : y₂ ≠ y₀ := fun h ↦ hne (hy₁.trans h.symm)
      rw [ite_eq_right hy₂, mul_zero] at h₂
      exact lt_irrefl 0 h₂
    · rw [ite_eq_right hy₁, mul_zero] at h₁
      exact lt_irrefl 0 h₁
  · rw [alg1Channel_fullJoint_inr] at h₁ h₂
    by_contra hne
    by_cases hy₁ : y₁ = ((waterFillSteps (initWaterFillResidual pYX))[k]).2 x
    · have hy₂ : y₂ ≠ ((waterFillSteps (initWaterFillResidual pYX))[k]).2 x :=
        fun h ↦ hne (hy₁.trans h.symm)
      rw [ite_eq_right hy₂, mul_zero] at h₂
      exact lt_irrefl 0 h₂
    · rw [ite_eq_right hy₁, mul_zero] at h₁
      exact lt_irrefl 0 h₁

/-- Utility lower bound achieved by `alg1Channel pYX`. -/
lemma mutualInfo2_fullYU_alg1Channel_ge [Fintype X] [Nonempty X] [Fintype Y] [DecidableEq Y]
    (pYX : X → PMF Y) (pX : PMF X) :
    posPart (entropy2 (jointSnd (channelJoint pX pYX)) -
      (1 - ∑ y : Y, commonMinYX pYX y) * min (entropy2 pX) (log2 (Fintype.card Y : ℝ))) ≤
      mutualInfo2 (fullYU (channelJoint pX pYX) (alg1Channel pYX)) := by
  let pXY := channelJoint pX pYX
  let W := alg1Channel pYX
  have hcond_le : condEntropy2 (fullYU pXY W) ≤
      (1 - ∑ y : Y, commonMinYX pYX y) * min (entropy2 pX) (log2 (Fintype.card Y : ℝ)) := by
    rw [condEntropy2_fullYU_eq, Fintype.sum_sum_type]
    have hinl0 : (∑ y₀ : Y, if hu : fullU pXY W (Sum.inl y₀) ≠ 0 then
        pmfReal (fullU pXY W) (Sum.inl y₀) *
          entropy2 (condPMF (fullYU pXY W) (Sum.inl y₀) (by simpa using hu)) else 0) = 0 := by
      refine Finset.sum_eq_zero fun y₀ _ ↦ ?_
      split_ifs with hu
      · have hpure : condPMF (fullYU pXY W) (Sum.inl y₀) (by simpa using hu) = PMF.pure y₀ := by
          refine pmf_ext_real fun y ↦ ?_
          rw [pmfReal_condPMF, jointSnd_fullYU, pmfReal_fullYU, alg1Channel_fullU_inl]
          dsimp only [pXY, W]
          simp_rw [← pmfReal_fullJoint, alg1Channel_fullJoint_inl, ← Finset.sum_mul,
            sum_pmfReal_eq_one, one_mul]
          have hc_pos : commonMinYX pYX y₀ ≠ 0 := by
            have h := (pmfReal_pos_iff _ _).2 hu
            rw [alg1Channel_fullU_inl] at h
            exact h.ne'
          by_cases hy : y = y₀
          · rcases hy with rfl; simp [hc_pos, pmfReal_def]
          · simp [hy, pmfReal_def]
        rw [hpure, entropy2_pure, mul_zero]
      · rfl
    have hinr_le : (∑ k : Fin (waterFillSteps (initWaterFillResidual pYX)).length,
        if hu : fullU pXY W (Sum.inr k) ≠ 0 then
          pmfReal (fullU pXY W) (Sum.inr k) *
            entropy2 (condPMF (fullYU pXY W) (Sum.inr k) (by simpa using hu)) else 0) ≤
        (1 - ∑ y : Y, commonMinYX pYX y) * min (entropy2 pX) (log2 (Fintype.card Y : ℝ)) := by
      have hterm : ∀ k : Fin (waterFillSteps (initWaterFillResidual pYX)).length,
          (if hu : fullU pXY W (Sum.inr k) ≠ 0 then
            pmfReal (fullU pXY W) (Sum.inr k) *
              entropy2 (condPMF (fullYU pXY W) (Sum.inr k) (by simpa using hu)) else 0) ≤
            ((waterFillSteps (initWaterFillResidual pYX))[k]).1 *
              min (entropy2 pX) (log2 (Fintype.card Y : ℝ)) := fun k ↦ by
        have hk_pos : 0 < ((waterFillSteps (initWaterFillResidual pYX))[k]).1 :=
          waterFillSteps_weights_pos _ _ (List.getElem_mem k.isLt)
        have hu_ne : fullU pXY W (Sum.inr k) ≠ 0 := by
          rw [← pmfReal_pos_iff]
          change 0 < pmfReal (fullU (channelJoint pX pYX) (alg1Channel pYX)) (Sum.inr k)
          rw [alg1Channel_fullU_inr]
          exact hk_pos
        rw [dite_eq_left hu_ne]
        change pmfReal (fullU (channelJoint pX pYX) (alg1Channel pYX)) (Sum.inr k) * _ ≤ _
        rw [alg1Channel_fullU_inr]
        refine mul_le_mul_of_nonneg_left ?_ hk_pos.le
        have hmap : condPMF (fullYU pXY W) (Sum.inr k) (by simpa using hu_ne) =
            pX.map ((waterFillSteps (initWaterFillResidual pYX))[k]).2 := by
          refine pmf_ext_real fun y ↦ ?_
          rw [pmfReal_condPMF, jointSnd_fullYU, pmfReal_fullYU]
          dsimp only [pXY, W]
          rw [alg1Channel_fullU_inr]
          simp_rw [← pmfReal_fullJoint, alg1Channel_fullJoint_inr]
          rw [pmfReal_def, PMF.map_apply,
            tsum_eq_sum (s := Finset.univ) (fun x hx ↦ False.elim (hx (Finset.mem_univ x))),
            ENNReal.toReal_sum (fun x _ ↦ by split_ifs <;> simp [pX.apply_ne_top])]
          have hsum_eq : (∑ x : X, pmfReal pX x *
              (if y = ((waterFillSteps (initWaterFillResidual pYX))[k]).2 x then
                ((waterFillSteps (initWaterFillResidual pYX))[k]).1 else 0)) =
              ((waterFillSteps (initWaterFillResidual pYX))[k]).1 *
                ∑ x : X, (if y = ((waterFillSteps (initWaterFillResidual pYX))[k]).2 x then
                  pX x else 0).toReal := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            by_cases hy : y = ((waterFillSteps (initWaterFillResidual pYX))[k]).2 x
            · rw [ite_eq_left hy, ite_eq_left hy, pmfReal_def, mul_comm]
            · rw [ite_eq_right hy, ite_eq_right hy, mul_zero, ENNReal.toReal_zero, mul_zero]
          rw [hsum_eq, mul_div_cancel_left₀ _ hk_pos.ne']
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          by_cases hy : y = ((waterFillSteps (initWaterFillResidual pYX))[k]).2 x
          · rw [ite_eq_left hy, ite_eq_left hy]
          · rw [ite_eq_right hy, ite_eq_right hy]
        rw [hmap]
        exact le_min (entropy2_map_le pX _) (entropy2_le_log2_card _)
      calc (∑ k : Fin (waterFillSteps (initWaterFillResidual pYX)).length, _)
          ≤ ∑ k : Fin (waterFillSteps (initWaterFillResidual pYX)).length,
              ((waterFillSteps (initWaterFillResidual pYX))[k]).1 *
                min (entropy2 pX) (log2 (Fintype.card Y : ℝ)) :=
            Finset.sum_le_sum fun k _ ↦ hterm k
        _ = (∑ k : Fin (waterFillSteps (initWaterFillResidual pYX)).length,
              ((waterFillSteps (initWaterFillResidual pYX))[k]).1) *
              min (entropy2 pX) (log2 (Fintype.card Y : ℝ)) := by rw [← Finset.sum_mul]
        _ = (1 - ∑ y : Y, commonMinYX pYX y) *
              min (entropy2 pX) (log2 (Fintype.card Y : ℝ)) := by
            congr 1
            rw [← list_sum_map_eq_fin_sum (waterFillSteps (initWaterFillResidual pYX)) Prod.fst,
              waterFillSteps_sum_weights]
            rfl
    rw [hinl0, zero_add]
    exact hinr_le
  rw [posPart_def, max_le_iff]
  refine ⟨mutualInfo2_nonneg _, ?_⟩
  rw [mutualInfo2_eq_entropy_sub_condEntropy, jointFst_fullYU]
  linarith

/-- Step and active output atom cardinality bounds for the water-filling algorithm (`Remark 5`):
$|\mathcal{I}| + |\mathcal{X}| \le |\mathrm{supp}(X, Y)| + 1$, the number of iterative steps is at
most $(|\mathrm{supp}(X, Y)| + 1) - (|\mathcal{I}| + |\mathcal{X}|)$, and the number of active
output atoms equals $N + |\mathcal{I}| \le |\mathrm{supp}(X, Y)| - |\mathcal{X}| + 1$. -/
theorem alg1_steps_and_atoms_le [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (pXY : PMF (X × Y)) (hx : ∀ x : X, jointFst pXY x ≠ 0) :
    let pYX := condKernelYX pXY
    let suppCard := (Finset.univ.filter fun p : X × Y ↦ 0 < pmfReal pXY p).card
    let I := Finset.univ.filter fun y : Y ↦ ∀ x : X, 0 < pmfReal pXY (x, y)
    I.card + Fintype.card X ≤ suppCard + 1 ∧
    (waterFillSteps (initWaterFillResidual pYX)).length ≤
      (suppCard + 1) - (I.card + Fintype.card X) ∧
    Fintype.card X ≤ suppCard ∧
    (Finset.univ.filter fun u ↦ fullU pXY (alg1Channel pYX) u ≠ 0).card =
      (waterFillSteps (initWaterFillResidual pYX)).length + I.card ∧
    (Finset.univ.filter fun u ↦ fullU pXY (alg1Channel pYX) u ≠ 0).card ≤
      suppCard - Fintype.card X + 1 := by
  classical
  intro pYX suppCard I
  let s₀ := initWaterFillResidual pYX
  let suppSet : Finset (X × Y) := Finset.univ.filter fun p : X × Y ↦ 0 < pmfReal pXY p
  have hpYX_pos : ∀ x y, 0 < pmfReal (pYX x) y ↔ 0 < pmfReal pXY (x, y) := fun x y ↦ by
    rw [pmfReal_condKernelYX_of_ne pXY (hx x), condProbYX_apply,
      div_pos_iff_of_pos_right ((pmfReal_pos_iff _ _).2 (hx x))]
  have hI_iff : ∀ y : Y, y ∈ I ↔ 0 < commonMinYX pYX y := fun y ↦ by
    simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, commonMinYX]
    rw [Finset.lt_inf'_iff Finset.univ_nonempty]
    exact ⟨fun h x _ ↦ (hpYX_pos x y).2 (h x), fun h x ↦ (hpYX_pos x y).1 (h x (Finset.mem_univ x))⟩
  have hpos_sub : waterFillPosCells s₀ ⊆ suppSet := by
    rintro ⟨x, y⟩ hp
    rw [waterFillPosCells, Finset.mem_filter, eq_true (Finset.mem_univ _), true_and] at hp
    dsimp only [s₀, initWaterFillResidual] at hp
    have hlt : 0 < pmfReal (pYX x) y := lt_of_le_of_lt (commonMinYX_nonneg pYX y) (sub_pos.mp hp)
    exact Finset.mem_filter.2 ⟨Finset.mem_univ (x, y), (hpYX_pos x y).1 hlt⟩
  have hex_min_x : ∀ y : Y, ∃ x : X, pmfReal (pYX x) y = commonMinYX pYX y := fun y ↦ by
    obtain ⟨x, _, hmin⟩ :=
      Finset.exists_mem_eq_inf' Finset.univ_nonempty fun x : X ↦ pmfReal (pYX x) y
    exact ⟨x, hmin.symm⟩
  let φ : I → X × Y := fun ⟨y, _⟩ ↦ ((hex_min_x y).choose, y)
  have hφ_mem : ∀ y : I, φ y ∈ suppSet \ waterFillPosCells s₀ := by
    rintro ⟨y, hy⟩
    rw [Finset.mem_sdiff, Finset.mem_filter, eq_true (Finset.mem_univ _), true_and,
      waterFillPosCells, Finset.mem_filter, eq_true (Finset.mem_univ _), true_and, not_lt]
    refine ⟨(Finset.mem_filter.1 hy).2 _, ?_⟩
    dsimp only [s₀, initWaterFillResidual, φ]
    rw [(hex_min_x y).choose_spec, sub_self]
  have hφ_inj : Function.Injective φ := fun ⟨y₁, _⟩ ⟨y₂, _⟩ h ↦ Subtype.ext (Prod.mk.inj h).2
  have hsdiff_card : I.card ≤ (suppSet \ waterFillPosCells s₀).card := by
    rw [← Fintype.card_coe, ← Fintype.card_coe]
    exact Fintype.card_le_of_injective
      (fun y : I ↦ (⟨φ y, hφ_mem y⟩ : ↥(suppSet \ waterFillPosCells s₀)))
      (fun y₁ y₂ h ↦ hφ_inj (Subtype.ext_iff.mp h))
  have hpos_card : (waterFillPosCells s₀).card + I.card ≤ suppCard := by
    have hcard := Finset.card_sdiff_add_card_eq_card hpos_sub
    change (suppSet \ waterFillPosCells s₀).card + (waterFillPosCells s₀).card = suppCard at hcard
    omega
  have hpXY_eq : channelJoint (jointFst pXY) pYX = pXY := channelJoint_condKernelYX pXY
  have hact_card : (Finset.univ.filter fun u ↦ fullU pXY (alg1Channel pYX) u ≠ 0).card =
      I.card + (waterFillSteps s₀).length := by
    rw [← hpXY_eq]
    have hfilter_eq : (Finset.univ.filter fun u : Y ⊕ Fin (waterFillSteps s₀).length ↦
        fullU (channelJoint (jointFst pXY) pYX) (alg1Channel pYX) u ≠ 0) =
        (I.map ⟨Sum.inl, Sum.inl_injective⟩) ∪
          (Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩) := by
      ext u
      rcases u with y | k
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_map, Function.Embedding.coeFn_mk, Sum.inl.injEq, exists_eq_right,
          reduceCtorEq, and_false, exists_false, or_false]
        rw [← pmfReal_pos_iff, alg1Channel_fullU_inl, ← hI_iff y]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_map, Function.Embedding.coeFn_mk, reduceCtorEq, and_false, exists_false,
          Sum.inr.injEq, false_or]
        rw [← pmfReal_pos_iff, alg1Channel_fullU_inr]
        exact ⟨fun _ ↦ ⟨k, rfl⟩, fun ⟨k', hk'⟩ ↦
          hk' ▸ waterFillSteps_weights_pos _ _ (List.getElem_mem k'.isLt)⟩
    rw [hfilter_eq, Finset.card_union_of_disjoint]
    · simp
    · rw [Finset.disjoint_left]
      intro u hu1 hu2
      obtain ⟨y, _, rfl⟩ := Finset.mem_map.1 hu1
      obtain ⟨k, _, h⟩ := Finset.mem_map.1 hu2
      cases h
  by_cases hpos : 0 < s₀.rowSum
  · obtain ⟨hcard_X, hlen_s₀⟩ :=
      waterFillSteps_length_aux (waterFillPosCells s₀).card s₀ le_rfl hpos
    dsimp only [s₀] at hpos_card hact_card hcard_X hlen_s₀
    rw [hact_card]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · have hnil : waterFillSteps s₀ = [] := by
      rw [waterFillSteps, dite_eq_right hpos]
    have hlen0 : (waterFillSteps s₀).length = 0 := by rw [hnil, List.length_nil]
    have hrs0 : s₀.rowSum = 0 := le_antisymm (not_lt.mp hpos) s₀.rowSum_nonneg
    have hsum1 : ∑ y : Y, commonMinYX pYX y = 1 := by
      dsimp only [s₀, initWaterFillResidual] at hrs0
      linarith
    have hI_ne : I.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have h0 : ∑ y : Y, commonMinYX pYX y = 0 := by
        refine Finset.sum_eq_zero fun y _ ↦ ?_
        have hy : y ∉ I := hempty ▸ Finset.notMem_empty y
        rw [hI_iff] at hy
        exact le_antisymm (not_lt.mp hy) (commonMinYX_nonneg pYX y)
      linarith
    have hI_prod : I.card * Fintype.card X ≤ suppCard := by
      have hsub : I ×ˢ (Finset.univ : Finset X) ⊆ suppSet.image Prod.swap := by
        rintro ⟨y, x⟩ hyx
        rw [Finset.mem_product] at hyx
        rw [Finset.mem_image]
        refine ⟨(x, y), Finset.mem_filter.2 ⟨Finset.mem_univ (x, y),
          (Finset.mem_filter.1 hyx.1).2 x⟩, rfl⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_product, Finset.card_univ] at hcard
      exact hcard.trans (Finset.card_image_le)
    have hI_pos : 1 ≤ I.card := hI_ne.card_pos
    have hX_pos : 1 ≤ Fintype.card X := Fintype.card_pos
    have hX_le : Fintype.card X ≤ I.card * Fintype.card X := Nat.le_mul_of_pos_left _ hI_pos
    have hprod_ge : I.card + Fintype.card X ≤ I.card * Fintype.card X + 1 := by nlinarith
    dsimp only [s₀] at hact_card hlen0
    rw [hact_card, hlen0]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Step bound for the water-filling algorithm (`Remark 5`):
$|\mathcal{I}| + |\mathcal{X}| \le |\mathrm{supp}(X, Y)| + 1$ and
$N \le |\mathrm{supp}(X, Y)| - |\mathcal{I}| - |\mathcal{X}| + 1$. -/
theorem alg1_steps_le [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (pXY : PMF (X × Y)) (hx : ∀ x : X, jointFst pXY x ≠ 0) :
    let suppCard := (Finset.univ.filter fun p : X × Y ↦ 0 < pmfReal pXY p).card
    let I := Finset.univ.filter fun y : Y ↦ ∀ x : X, 0 < pmfReal pXY (x, y)
    I.card + Fintype.card X ≤ suppCard + 1 ∧
    (waterFillSteps (initWaterFillResidual (condKernelYX pXY))).length ≤
      (suppCard + 1) - (I.card + Fintype.card X) ∧
    ((waterFillSteps (initWaterFillResidual (condKernelYX pXY))).length : ℤ) ≤
      (suppCard : ℤ) - (I.card : ℤ) - (Fintype.card X : ℤ) + 1 := by
  have h := alg1_steps_and_atoms_le pXY hx
  dsimp only at h ⊢
  refine ⟨h.1, h.2.1, ?_⟩
  omega

/-- Active output atom cardinality bound for the water-filling algorithm (`Remark 5`):
$|\mathcal{U}_{\mathrm{act}}| = N + |\mathcal{I}| \le |\mathrm{supp}(X, Y)| - |\mathcal{X}| + 1$
(with $|\mathcal{X}| \le |\mathrm{supp}(X, Y)|$). -/
theorem alg1_active_atoms_le [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (pXY : PMF (X × Y)) (hx : ∀ x : X, jointFst pXY x ≠ 0) :
    let suppCard := (Finset.univ.filter fun p : X × Y ↦ 0 < pmfReal pXY p).card
    Fintype.card X ≤ suppCard ∧
    (Finset.univ.filter fun u ↦ fullU pXY (alg1Channel (condKernelYX pXY)) u ≠ 0).card ≤
      suppCard - Fintype.card X + 1 :=
  ⟨(alg1_steps_and_atoms_le pXY hx).2.2.1, (alg1_steps_and_atoms_le pXY hx).2.2.2.2⟩

private lemma fullTradeoff_zero_ge_of_forall_ne [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (pXY : PMF (X × Y)) (hx : ∀ x : X, jointFst pXY x ≠ 0) :
    posPart (entropy2 (jointSnd pXY) -
      (1 - ∑ y : Y, Finset.univ.inf' Finset.univ_nonempty fun x : X ↦ condProbYX pXY y x) *
        min (entropy2 (jointFst pXY)) (log2 (Fintype.card Y : ℝ))) ≤
      fullTradeoff pXY 0 := by
  classical
  let pYX := condKernelYX pXY
  have hcomm : ∀ y : Y, commonMinYX pYX y =
      Finset.univ.inf' Finset.univ_nonempty fun x : X ↦ condProbYX pXY y x := fun y ↦ by
    dsimp only [commonMinYX]
    congr 1
    ext x
    exact pmfReal_condKernelYX_of_ne pXY (hx x) y
  have hge := mutualInfo2_fullYU_alg1Channel_ge pYX (jointFst pXY)
  have hle := le_fullTradeoff (mutualInfo2_fullXU_alg1Channel pYX (jointFst pXY)).le
  rw [channelJoint_condKernelYX] at hge hle
  simp_rw [hcomm] at hge
  exact hge.trans hle

private lemma sum_subtype_of_vanish {X M : Type*} [Fintype X] [AddCommMonoid M]
    (P : X → Prop) [DecidablePred P] (f : X → M) (hf : ∀ x, ¬P x → f x = 0) :
    (∑ x : { x : X // P x }, f x.1) = ∑ x : X, f x := by
  let S := Finset.univ.filter P
  let e : { x : X // P x } ≃ S :=
    { toFun := fun x ↦ ⟨x.1, Finset.mem_filter.2 ⟨Finset.mem_univ x.1, x.2⟩⟩
      invFun := fun x ↦ ⟨x.1, (Finset.mem_filter.1 x.2).2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have h1 : (∑ x : { x : X // P x }, f x.1) = ∑ x ∈ S, f x :=
    (Fintype.sum_equiv e (fun x : { x : X // P x } ↦ f x.1) (fun x : S ↦ f x.1)
      fun _ ↦ rfl).trans (Finset.sum_coe_sort S f)
  rw [h1]
  exact Finset.sum_subset (Finset.filter_subset P Finset.univ) fun x _ hx ↦
    hf x (fun hPx ↦ hx (Finset.mem_filter.2 ⟨Finset.mem_univ x, hPx⟩))

/-- Computable lower bound on the zero-leakage full-observation utility-privacy trade-off:
$$G_0(X, Y) \ge \left(H(Y) - \left(1 - \sum_{y \in \mathcal{Y}} \min_{x \in \mathcal{X}}
p(y \mid x)\right) \min\{H(X), \log_2 |\mathcal{Y}|\}\right)^+.$$ -/
theorem fullTradeoff_zero_ge [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (pXY : PMF (X × Y)) :
    posPart (entropy2 (jointSnd pXY) -
      (1 - ∑ y : Y, Finset.univ.inf' Finset.univ_nonempty fun x : X ↦ condProbYX pXY y x) *
        min (entropy2 (jointFst pXY)) (log2 (Fintype.card Y : ℝ))) ≤
      fullTradeoff pXY 0 := by
  classical
  by_cases hx : ∀ x : X, jointFst pXY x ≠ 0
  · exact fullTradeoff_zero_ge_of_forall_ne pXY hx
  · let P : X → Prop := fun x ↦ jointFst pXY x ≠ 0
    let X' := { x : X // P x }
    obtain ⟨⟨x₀, y₀⟩, hxy₀⟩ := pXY.support_nonempty
    have hx₀_ne : P x₀ := by
      rw [show P x₀ = (jointFst pXY x₀ ≠ 0) from rfl, ← pmfReal_pos_iff, pmfReal_jointFst]
      have hpos0 : 0 < pmfReal pXY (x₀, y₀) :=
        (pmfReal_pos_iff _ _).2 ((pXY.mem_support_iff _).1 hxy₀)
      exact lt_of_lt_of_le hpos0 (Finset.single_le_sum (fun _ _ ↦ pmfReal_nonneg _ _)
        (Finset.mem_univ y₀))
    have hX'_ne : Nonempty X' := ⟨⟨x₀, hx₀_ne⟩⟩
    have htsum : (∑ t : X × Y, pXY t) = ∑' t : X × Y, pXY t :=
      (tsum_eq_sum (s := Finset.univ) fun t ht ↦ False.elim (ht (Finset.mem_univ t))).symm
    let pXY' : PMF (X' × Y) := PMF.ofFintype (fun t : X' × Y ↦ pXY (t.1.1, t.2)) (by
      rw [Fintype.sum_prod_type (f := fun t : X' × Y ↦ pXY (t.1.1, t.2))]
      rw [sum_subtype_of_vanish P (fun x ↦ ∑ y : Y, pXY (x, y)) (fun x hx_not ↦ by
        rw [not_not] at hx_not
        exact Finset.sum_eq_zero fun y _ ↦
          (pmfReal_eq_zero_iff _ _).1 (pmfReal_eq_zero_of_jointFst_eq_zero pXY hx_not y)),
        ← Fintype.sum_prod_type (f := fun t : X × Y ↦ pXY t), htsum]
      exact pXY.tsum_coe)
    have hpXY'_real : ∀ (x' : X') (y : Y), pmfReal pXY' (x', y) = pmfReal pXY (x'.1, y) :=
      fun x' y ↦ by simp [pXY', pmfReal_def]
    have hfst' : ∀ x' : X', pmfReal (jointFst pXY') x' = pmfReal (jointFst pXY) x'.1 := fun x' ↦ by
      rw [pmfReal_jointFst, pmfReal_jointFst]
      exact Finset.sum_congr rfl fun y _ ↦ hpXY'_real x' y
    have hx' : ∀ x' : X', jointFst pXY' x' ≠ 0 := fun x' ↦ by
      rw [← pmfReal_pos_iff, hfst', pmfReal_pos_iff]
      exact x'.2
    have hSnd' : jointSnd pXY' = jointSnd pXY := by
      refine pmf_ext_real fun y ↦ ?_
      rw [pmfReal_jointSnd, pmfReal_jointSnd]
      simp_rw [hpXY'_real]
      exact sum_subtype_of_vanish P (fun x ↦ pmfReal pXY (x, y)) fun x hx_not ↦ by
        rw [not_not] at hx_not
        exact pmfReal_eq_zero_of_jointFst_eq_zero pXY hx_not y
    have hEntFst' : entropy2 (jointFst pXY') = entropy2 (jointFst pXY) := by
      rw [entropy2_def, entropy2_def]
      congr 1
      simp_rw [hfst']
      exact sum_subtype_of_vanish P (fun x ↦ Real.negMulLog (pmfReal (jointFst pXY) x))
        fun x hx_not ↦ by
          rw [not_not] at hx_not
          simp [(pmfReal_eq_zero_iff _ _).2 hx_not]
    have hG' : fullTradeoff pXY' 0 ≤ fullTradeoff pXY 0 := by
      refine fullTradeoff_le le_rfl fun W' hW' ↦ ?_
      let W : X × Y → PMF (Fin (Fintype.card (X' × Y) + 3)) := fun ⟨x, y⟩ ↦
        if hx1 : P x then W' (⟨x, hx1⟩, y) else PMF.pure ⟨0, by omega⟩
      have hXU_eq : entropy2 (fullXU pXY W) = entropy2 (fullXU pXY' W') := by
        rw [entropy2_def, entropy2_def]
        congr 1
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        have hrow : ∀ (x' : X') (u : Fin (Fintype.card (X' × Y) + 3)),
            pmfReal (fullXU pXY' W') (x', u) = pmfReal (fullXU pXY W) (x'.1, u) := fun x' u ↦ by
          rw [pmfReal_fullXU, pmfReal_fullXU]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [hpXY'_real]
          simp [W, x'.2]
        simp_rw [hrow]
        exact (sum_subtype_of_vanish P
          (fun x ↦ ∑ u : Fin (Fintype.card (X' × Y) + 3),
            Real.negMulLog (pmfReal (fullXU pXY W) (x, u)))
          fun x hx_not ↦ by
            rw [not_not] at hx_not
            refine Finset.sum_eq_zero fun u _ ↦ ?_
            have h0 : pmfReal (fullXU pXY W) (x, u) = 0 := by
              rw [pmfReal_fullXU]
              exact Finset.sum_eq_zero fun y _ ↦ by
                rw [pmfReal_eq_zero_of_jointFst_eq_zero pXY hx_not y, zero_mul]
            simp [h0]).symm
      have hYU_eq : fullYU pXY' W' = fullYU pXY W := by
        refine pmf_ext_real fun ⟨y, u⟩ ↦ ?_
        rw [pmfReal_fullYU, pmfReal_fullYU]
        have hterm : ∀ x' : X', pmfReal pXY' (x', y) * pmfReal (W' (x', y)) u =
            pmfReal pXY (x'.1, y) * pmfReal (W (x'.1, y)) u := fun x' ↦ by
          rw [hpXY'_real]
          simp [W, x'.2]
        simp_rw [hterm]
        exact sum_subtype_of_vanish P (fun x ↦ pmfReal pXY (x, y) * pmfReal (W (x, y)) u)
          fun x hx_not ↦ by
            rw [not_not] at hx_not
            rw [pmfReal_eq_zero_of_jointFst_eq_zero pXY hx_not y, zero_mul]
      have hU_eq : fullU pXY' W' = fullU pXY W := by
        rw [← jointSnd_fullYU, ← jointSnd_fullYU, hYU_eq]
      have hWX' : mutualInfo2 (fullXU pXY W) ≤ 0 := by
        rw [mutualInfo2_def, jointFst_fullXU, jointSnd_fullXU, ← hEntFst', ← hU_eq, hXU_eq]
        simpa [mutualInfo2_def] using hW'
      have hWY' : mutualInfo2 (fullYU pXY W) = mutualInfo2 (fullYU pXY' W') := by
        rw [mutualInfo2_def, jointFst_fullYU, jointSnd_fullYU, ← hSnd', ← hU_eq, ← hYU_eq,
          mutualInfo2_def, jointFst_fullYU, jointSnd_fullYU]
      exact hWY' ▸ le_fullTradeoff hWX'
    have hinf_le : ∀ y : Y,
        (Finset.univ.inf' Finset.univ_nonempty fun x : X ↦ condProbYX pXY y x) ≤
          Finset.univ.inf' Finset.univ_nonempty fun x' : X' ↦ condProbYX pXY' y x' := fun y ↦ by
      refine Finset.le_inf' Finset.univ_nonempty _ fun x' _ ↦ ?_
      have heq : condProbYX pXY' y x' = condProbYX pXY y x'.1 := by
        rw [condProbYX_apply, condProbYX_apply, hpXY'_real, hfst']
      rw [heq]
      exact Finset.inf'_le _ (Finset.mem_univ x'.1)
    have hsub_le : (1 - ∑ y : Y,
        Finset.univ.inf' Finset.univ_nonempty fun x' : X' ↦ condProbYX pXY' y x') ≤
        1 - ∑ y : Y, Finset.univ.inf' Finset.univ_nonempty fun x : X ↦ condProbYX pXY y x :=
      sub_le_sub_left (Finset.sum_le_sum fun y _ ↦ hinf_le y) 1
    have hmin_nn : 0 ≤ min (entropy2 (jointFst pXY)) (log2 (Fintype.card Y : ℝ)) :=
      le_min (entropy2_nonneg _) (log2_nonneg (by exact_mod_cast Fintype.card_pos (α := Y)))
    have hmul_le : (1 - ∑ y : Y,
        Finset.univ.inf' Finset.univ_nonempty fun x' : X' ↦ condProbYX pXY' y x') *
        min (entropy2 (jointFst pXY')) (log2 (Fintype.card Y : ℝ)) ≤
        (1 - ∑ y : Y, Finset.univ.inf' Finset.univ_nonempty fun x : X ↦ condProbYX pXY y x) *
          min (entropy2 (jointFst pXY)) (log2 (Fintype.card Y : ℝ)) := by
      rw [hEntFst']
      exact mul_le_mul_of_nonneg_right hsub_le hmin_nn
    have hge' := fullTradeoff_zero_ge_of_forall_ne pXY' hx'
    rw [hSnd'] at hge'
    exact (posPart_le_posPart (sub_le_sub_left hmul_le _)).trans (hge'.trans hG')

/-- Conditional distribution $p_{Y \mid X}$ on `Fin 3 → PMF (Fin 3)` for the explicit $3 \times 3$
water-filling benchmark. -/
@[nolint defsWithUnderscore]
def ex1CondKernel : Fin 3 → PMF (Fin 3)
  | ⟨0, _⟩ => pmfOfReal ![1 / 5, 1 / 2, 3 / 10]
      (fun i ↦ by fin_cases i <;> norm_num) (by simp [Fin.sum_univ_three]; norm_num)
  | ⟨1, _⟩ => pmfOfReal ![2 / 5, 1 / 5, 2 / 5]
      (fun i ↦ by fin_cases i <;> norm_num) (by simp [Fin.sum_univ_three]; norm_num)
  | ⟨2, _⟩ => pmfOfReal ![3 / 5, 3 / 10, 1 / 10]
      (fun i ↦ by fin_cases i <;> norm_num) (by simp [Fin.sum_univ_three]; norm_num)

/-- Explicit $p_X$-invariant privacy mechanism `Fin 3 × Fin 3 → PMF (Fin 7)` produced by the
water-filling procedure on `ex1CondKernel`. -/
@[nolint defsWithUnderscore]
def ex1Channel : Fin 3 × Fin 3 → PMF (Fin 7)
  | (⟨0, _⟩, ⟨0, _⟩) => pmfOfReal ![1, 0, 0, 0, 0, 0, 0]
      (fun i ↦ by fin_cases i <;> norm_num) (by simp [Fin.sum_univ_succ])
  | (⟨0, _⟩, ⟨1, _⟩) => pmfOfReal ![0, 2 / 5, 0, 1 / 5, 0, 0, 2 / 5]
      (fun i ↦ by fin_cases i <;> norm_num) (by simp [Fin.sum_univ_succ]; norm_num)
  | (⟨0, _⟩, ⟨2, _⟩) => pmfOfReal ![0, 0, 1 / 3, 0, 1 / 3, 1 / 3, 0]
      (fun i ↦ by fin_cases i <;> norm_num) (by simp [Fin.sum_univ_succ]; norm_num)
  | (⟨1, _⟩, ⟨0, _⟩) => pmfOfReal ![1 / 2, 0, 0, 1 / 4, 1 / 4, 0, 0]
      (fun i ↦ by fin_cases i <;> norm_num) (by simp [Fin.sum_univ_succ]; norm_num)
  | (⟨1, _⟩, ⟨1, _⟩) => pmfOfReal ![0, 1, 0, 0, 0, 0, 0]
      (fun i ↦ by fin_cases i <;> norm_num) (by simp [Fin.sum_univ_succ])
  | (⟨1, _⟩, ⟨2, _⟩) => pmfOfReal ![0, 0, 1 / 4, 0, 0, 1 / 4, 1 / 2]
      (fun i ↦ by fin_cases i <;> norm_num) (by simp [Fin.sum_univ_succ]; norm_num)
  | (⟨2, _⟩, ⟨0, _⟩) => pmfOfReal ![1 / 3, 0, 0, 0, 1 / 6, 1 / 6, 1 / 3]
      (fun i ↦ by fin_cases i <;> norm_num) (by simp [Fin.sum_univ_succ]; norm_num)
  | (⟨2, _⟩, ⟨1, _⟩) => pmfOfReal ![0, 2 / 3, 0, 1 / 3, 0, 0, 0]
      (fun i ↦ by fin_cases i <;> norm_num) (by simp [Fin.sum_univ_succ]; norm_num)
  | (⟨2, _⟩, ⟨2, _⟩) => pmfOfReal ![0, 0, 1, 0, 0, 0, 0]
      (fun i ↦ by fin_cases i <;> norm_num) (by simp [Fin.sum_univ_succ])

private def ex1Weights : Fin 7 → ℝ := ![1 / 5, 1 / 5, 1 / 10, 1 / 10, 1 / 10, 1 / 10, 1 / 5]

private def ex1Targets : Fin 7 → Fin 3 → Fin 3
  | ⟨0, _⟩ => ![0, 0, 0]
  | ⟨1, _⟩ => ![1, 1, 1]
  | ⟨2, _⟩ => ![2, 2, 2]
  | ⟨3, _⟩ => ![1, 0, 1]
  | ⟨4, _⟩ => ![2, 0, 0]
  | ⟨5, _⟩ => ![2, 2, 0]
  | ⟨6, _⟩ => ![1, 2, 0]

private lemma ex1_prod_eq (x y : Fin 3) (u : Fin 7) :
    pmfReal (ex1CondKernel x) y * pmfReal (ex1Channel (x, y)) u =
      if y = ex1Targets u x then ex1Weights u else 0 := by
  fin_cases x <;> fin_cases y <;> fin_cases u <;>
    simp [ex1CondKernel, ex1Channel, ex1Targets, ex1Weights] <;> norm_num

private lemma ex1_fullU (pX : PMF (Fin 3)) (u : Fin 7) :
    pmfReal (fullU (channelJoint pX ex1CondKernel) ex1Channel) u = ex1Weights u := by
  rw [pmfReal_fullU]
  simp_rw [pmfReal_channelJoint, mul_assoc, ex1_prod_eq, ← Finset.mul_sum,
    Finset.sum_ite_eq' Finset.univ (ex1Targets u _), eq_true (Finset.mem_univ _), ite_true,
    ← Finset.sum_mul, sum_pmfReal_eq_one, one_mul]

private lemma entropy2_map_const_fin3 (pX : PMF (Fin 3)) (f : Fin 3 → Fin 3) (c : Fin 3)
    (h0 : f 0 = c) (h1 : f 1 = c) (h2 : f 2 = c) :
    entropy2 (pX.map f) = 0 := by
  have hf : f = fun _ ↦ c := funext fun i ↦ by fin_cases i <;> assumption
  subst hf
  have h : (pX.map fun _ : Fin 3 ↦ c) = PMF.pure c := by
    refine pmf_ext_real fun y ↦ ?_
    rw [pmfReal_def, PMF.map_apply,
      tsum_eq_sum (s := Finset.univ) (fun x hx ↦ False.elim (hx (Finset.mem_univ x)))]
    by_cases hy : y = c
    · rcases hy with rfl
      have h1 : pX 0 + pX 1 + pX 2 = 1 := by
        simpa [Fin.sum_univ_three] using pX.tsum_coe
      simp [Fin.sum_univ_three, h1, pmfReal_def]
    · simp [hy, pmfReal_def]
  rw [h, entropy2_pure]

/-- For every input distribution `pX : PMF (Fin 3)`, `ex1Channel` achieves exact zero privacy
leakage $I(X; U) = 0$ and utility $I(Y; U) \ge (H(Y) - \frac{1}{2} H(X))^+$. -/
theorem ex1Channel_spec (pX : PMF (Fin 3)) :
    mutualInfo2 (fullXU (channelJoint pX ex1CondKernel) ex1Channel) = 0 ∧
      posPart (entropy2 (jointSnd (channelJoint pX ex1CondKernel)) - (1 / 2 : ℝ) * entropy2 pX) ≤
        mutualInfo2 (fullYU (channelJoint pX ex1CondKernel) ex1Channel) := by
  let pXY := channelJoint pX ex1CondKernel
  refine ⟨?_, ?_⟩
  · rw [mutualInfo2_eq_zero_iff, jointFst_fullXU, jointSnd_fullXU, jointFst_channelJoint]
    intro x u
    rw [pmfReal_fullXU]
    simp_rw [pmfReal_channelJoint, mul_assoc, ex1_prod_eq, ← Finset.mul_sum,
      Finset.sum_ite_eq' Finset.univ (ex1Targets u x), eq_true (Finset.mem_univ _), ite_true,
      ex1_fullU]
  · have hcond_le : condEntropy2 (fullYU pXY ex1Channel) ≤ (1 / 2 : ℝ) * entropy2 pX := by
      rw [condEntropy2_fullYU_eq]
      have hterm : ∀ u : Fin 7,
          (if hu : fullU pXY ex1Channel u ≠ 0 then
            pmfReal (fullU pXY ex1Channel) u *
              entropy2 (condPMF (fullYU pXY ex1Channel) u (by simpa using hu)) else 0) =
            ex1Weights u * entropy2 (pX.map (ex1Targets u)) := fun u ↦ by
        have hu_pos : 0 < ex1Weights u := by fin_cases u <;> norm_num [ex1Weights]
        have hu : fullU pXY ex1Channel u ≠ 0 := by
          rw [← pmfReal_pos_iff, ex1_fullU]
          exact hu_pos
        rw [dite_eq_left hu, ex1_fullU]
        congr 2
        refine pmf_ext_real fun y ↦ ?_
        rw [pmfReal_condPMF, jointSnd_fullYU, pmfReal_fullYU, ex1_fullU]
        dsimp only [pXY]
        simp_rw [pmfReal_channelJoint, mul_assoc, ex1_prod_eq]
        rw [pmfReal_def, PMF.map_apply,
          tsum_eq_sum (s := Finset.univ) (fun x hx ↦ False.elim (hx (Finset.mem_univ x))),
          ENNReal.toReal_sum (fun x _ ↦ by split_ifs <;> simp [pX.apply_ne_top])]
        have hsum_eq : (∑ x : Fin 3, pmfReal pX x *
            (if y = ex1Targets u x then ex1Weights u else 0)) =
            ex1Weights u * ∑ x : Fin 3, (if y = ex1Targets u x then pX x else 0).toReal := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          by_cases hy : y = ex1Targets u x
          · rw [ite_eq_left hy, ite_eq_left hy, pmfReal_def, mul_comm]
          · rw [ite_eq_right hy, ite_eq_right hy, mul_zero, ENNReal.toReal_zero, mul_zero]
        rw [hsum_eq, mul_div_cancel_left₀ _ hu_pos.ne']
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases hy : y = ex1Targets u x
        · rw [ite_eq_left hy, ite_eq_left hy]
        · rw [ite_eq_right hy, ite_eq_right hy]
      simp_rw [hterm]
      have hconst0 : entropy2 (pX.map (ex1Targets 0)) = 0 :=
        entropy2_map_const_fin3 pX (ex1Targets 0) 0 rfl rfl rfl
      have hconst1 : entropy2 (pX.map (ex1Targets 1)) = 0 :=
        entropy2_map_const_fin3 pX (ex1Targets 1) 1 rfl rfl rfl
      have hconst2 : entropy2 (pX.map (ex1Targets 2)) = 0 :=
        entropy2_map_const_fin3 pX (ex1Targets 2) 2 rfl rfl rfl
      have h3 := mul_le_mul_of_nonneg_left (entropy2_map_le pX (ex1Targets 3))
        (by norm_num [ex1Weights] : 0 ≤ ex1Weights 3)
      have h4 := mul_le_mul_of_nonneg_left (entropy2_map_le pX (ex1Targets 4))
        (by norm_num [ex1Weights] : 0 ≤ ex1Weights 4)
      have h5 := mul_le_mul_of_nonneg_left (entropy2_map_le pX (ex1Targets 5))
        (by norm_num [ex1Weights] : 0 ≤ ex1Weights 5)
      have h6 := mul_le_mul_of_nonneg_left (entropy2_map_le pX (ex1Targets 6))
        (by norm_num [ex1Weights] : 0 ≤ ex1Weights 6)
      have hsum7 : ∀ f : Fin 7 → ℝ, ∑ u : Fin 7, f u =
          f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := fun f ↦ by
        have huniv : (Finset.univ : Finset (Fin 7)) =
            insert 0 (insert 1 (insert 2 (insert 3 (insert 4 (insert 5 {6}))))) := by decide
        rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        ring
      rw [hsum7, hconst0, hconst1, hconst2]
      norm_num [ex1Weights] at h3 h4 h5 h6 ⊢
      linarith
    rw [posPart_def, max_le_iff]
    refine ⟨mutualInfo2_nonneg _, ?_⟩
    rw [mutualInfo2_eq_entropy_sub_condEntropy, jointFst_fullYU]
    linarith

end Papers.arxiv_2301_11754

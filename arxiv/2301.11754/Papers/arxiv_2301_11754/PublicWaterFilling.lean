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

public import Papers.arxiv_2301_11754.PublicObservationStructure

import Mathlib.Data.Finset.Sort

/-!
# Public-Observation Water-Filling Algorithm for Binary Private Data

Water-filling perfect-privacy channel construction for binary private alphabets $|\mathcal{X}| = 2$
(`Proposition 2`, `Algorithm 3`) in `arXiv:2301.11754v1`.

## Main declarations

- `Papers.arxiv_2301_11754.alg3EqualSet`, `Papers.arxiv_2301_11754.alg3BelowSet`,
  `Papers.arxiv_2301_11754.alg3AboveSet`, `Papers.arxiv_2301_11754.alg3PairWeight`,
  `Papers.arxiv_2301_11754.alg3MaxWeight`, `Papers.arxiv_2301_11754.alg3MaxCondEntropy`:
  posterior partition $\mathcal{B}, \mathcal{Y}_0, \mathcal{Y}_0'$ and pairwise backward weights
  $f(y, y')$ (`Proposition 2`, `Algorithm 3`).
- `Papers.arxiv_2301_11754.alg3Steps`, `Papers.arxiv_2301_11754.alg3Steps_bounds`,
  `Papers.arxiv_2301_11754.alg3Channel`,
  `Papers.arxiv_2301_11754.mutualInfo2_publicXU_alg3Channel`,
  `Papers.arxiv_2301_11754.condEntropy2_publicYU_alg3Channel_le`,
  `Papers.arxiv_2301_11754.condEntropy2_publicYU_alg3Channel_le_of_le_half`,
  `Papers.arxiv_2301_11754.alg3_mutualInfo2_ge`,
  `Papers.arxiv_2301_11754.alg3Channel_eq_of_steps`: greedy water-filling mechanism on
  `Fin (Fintype.card Y - 1)`, perfect privacy $I(X; U) = 0$, conditional entropy bounds,
  perfect-privacy utility lower bound $(H(Y) - 1)^+ \le I(Y; U) \le g_0(X, Y)$, and explicit
  stepwise transition characterization (`Proposition 2`).
- `Papers.arxiv_2301_11754.prop2_fMax_counterexample`: genuine counterexample on `Fin 2 × Fin 3`
  with $f_{\max} = 5/8 > 1/2$ showing that $H(Y \mid U)$ can exceed
  $(1 - \sum_{y \in \mathcal{B}} p_Y(y)) H_b(f_{\max})$ when $f_{\max} > 1/2$.

## Source correspondence

- Section IV (`Proposition 2`, `Algorithm 3`): `alg3EqualSet`,
  `alg3BelowSet`, `alg3AboveSet`, `alg3PairWeight`, `alg3MaxWeight`, `alg3MaxCondEntropy`,
  `alg3Steps`, `alg3Steps_bounds`, `alg3Channel`, `mutualInfo2_publicXU_alg3Channel`,
  `condEntropy2_publicYU_alg3Channel_le`, `condEntropy2_publicYU_alg3Channel_le_of_le_half`,
  `alg3_mutualInfo2_ge`, `alg3Channel_eq_of_steps`, `prop2_fMax_counterexample`.

## Formalization Notes

- In `Section IV, Proposition 2` (`arXiv:2301.11754v1`, `main.tex:1303-1311`), the intermediate
  inequality $H(Y \mid U) \le (1 - \sum_{y \in \mathcal{B}} p(y)) H_b(f_{\max})$ implicitly treats
  $H_b$ as monotone on $(0, 1)$ and fails when a step weight $f(y_0, y_0') < f_{\max}$ lies closer
  to $1/2$ than $f_{\max} > 1/2$ (`prop2_fMax_counterexample` on `Fin 2 × Fin 3`, $f_{\max} = 5/8$).
  Replacing $H_b(f_{\max})$ by $\max_{(y_0, y_0')} H_b(f(y_0, y_0'))$ (`alg3MaxCondEntropy`) or
  adding $f_{\max} \le 1/2$ (`condEntropy2_publicYU_alg3Channel_le_of_le_half`) restores the bound
  and preserves $(H(Y) - 1)^+ \le g_0(X, Y)$.
- `alg3Steps_bounds`, `alg3Channel`, `mutualInfo2_publicXU_alg3Channel`,
  `condEntropy2_publicYU_alg3Channel_le`, and `alg3_mutualInfo2_ge` state the section's standing
  non-independence assumption `hI : mutualInfo2 pXY ≠ 0` (`main.tex:1294`) and full-support
  assumption `hY : ∀ y : Y, jointSnd pXY y ≠ 0` (so $p(x_0 \mid y)$ and the divisions by
  $p(y_0), p(y_0')$ in `Algorithm 3`, `main.tex:1325-1326`, are well-defined) explicitly.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2301_11754

/-! ### Algorithm 3 and Proposition 2 -/

section Algorithm3AndProp2

variable {X Y : Type*}

/-- Pairwise backward mixing weight
$$f(y, y') = \frac{\mathbf{P}_{X \mid Y}(x_0, y') - p_X(x_0)}{\mathbf{P}_{X \mid Y}(x_0, y') -
\mathbf{P}_{X \mid Y}(x_0, y)}$$
balancing a pair $(y, y') \in \mathcal{Y}_0 \times \mathcal{Y}_0'$ to mean $p_X(x_0)$. -/
@[nolint defsWithUnderscore]
def alg3PairWeight (pXY : PMF (X × Y)) (x₀ : X) (y y' : Y) : ℝ :=
  (condMatrixXY pXY x₀ y' - pmfReal (jointFst pXY) x₀) /
    (condMatrixXY pXY x₀ y' - condMatrixXY pXY x₀ y)

/-- Definitional formula for `alg3PairWeight`. -/
lemma alg3PairWeight_def (pXY : PMF (X × Y)) (x₀ : X) (y y' : Y) :
    alg3PairWeight pXY x₀ y y' =
      (condMatrixXY pXY x₀ y' - pmfReal (jointFst pXY) x₀) /
        (condMatrixXY pXY x₀ y' - condMatrixXY pXY x₀ y) := by
  rw [alg3PairWeight]

variable [Fintype Y]

/-- Subset $\mathcal{B} \subseteq \mathcal{Y}$ of public realizations $y$ whose conditional mass
satisfies $\mathbf{P}_{X \mid Y}(x_0, y) = p_X(x_0)$. -/
@[nolint defsWithUnderscore]
def alg3EqualSet (pXY : PMF (X × Y)) (x₀ : X) : Finset Y :=
  Finset.univ.filter fun y ↦ condMatrixXY pXY x₀ y = pmfReal (jointFst pXY) x₀

/-- Subset $\mathcal{Y}_0 \subseteq \mathcal{Y}$ of public realizations $y$ satisfying
$\mathbf{P}_{X \mid Y}(x_0, y) < p_X(x_0)$. -/
@[nolint defsWithUnderscore]
def alg3BelowSet (pXY : PMF (X × Y)) (x₀ : X) : Finset Y :=
  Finset.univ.filter fun y ↦ condMatrixXY pXY x₀ y < pmfReal (jointFst pXY) x₀

/-- Subset $\mathcal{Y}_0' \subseteq \mathcal{Y}$ of public realizations $y$ satisfying
$p_X(x_0) < \mathbf{P}_{X \mid Y}(x_0, y)$. -/
@[nolint defsWithUnderscore]
def alg3AboveSet (pXY : PMF (X × Y)) (x₀ : X) : Finset Y :=
  Finset.univ.filter fun y ↦ pmfReal (jointFst pXY) x₀ < condMatrixXY pXY x₀ y

/-- Maximum pairwise backward weight
$f_{\max} = \max_{(y, y') \in \mathcal{Y}_0 \times \mathcal{Y}_0'} f(y, y')$, totalized to $0$
when $\mathcal{Y}_0 \times \mathcal{Y}_0'$ is empty. -/
@[nolint defsWithUnderscore]
def alg3MaxWeight (pXY : PMF (X × Y)) (x₀ : X) : ℝ :=
  if h : ((alg3BelowSet pXY x₀) ×ˢ (alg3AboveSet pXY x₀)).Nonempty then
    (((alg3BelowSet pXY x₀) ×ˢ (alg3AboveSet pXY x₀)).image
      fun p ↦ alg3PairWeight pXY x₀ p.1 p.2).max' (h.image _)
  else 0

/-- Maximum pairwise binary entropy
$\max_{(y, y') \in \mathcal{Y}_0 \times \mathcal{Y}_0'} H_b(f(y, y'))$, totalized to $0$ when
$\mathcal{Y}_0 \times \mathcal{Y}_0'$ is empty. -/
@[nolint defsWithUnderscore]
def alg3MaxCondEntropy (pXY : PMF (X × Y)) (x₀ : X) : ℝ :=
  if h : ((alg3BelowSet pXY x₀) ×ˢ (alg3AboveSet pXY x₀)).Nonempty then
    (((alg3BelowSet pXY x₀) ×ˢ (alg3AboveSet pXY x₀)).image
      fun p ↦ binEntropy2 (alg3PairWeight pXY x₀ p.1 p.2)).max' (h.image _)
  else 0

/-- Membership characterization for `alg3EqualSet`. -/
@[simp] lemma mem_alg3EqualSet {pXY : PMF (X × Y)} {x₀ : X} {y : Y} :
    y ∈ alg3EqualSet pXY x₀ ↔ condMatrixXY pXY x₀ y = pmfReal (jointFst pXY) x₀ := by
  simp [alg3EqualSet]

/-- Membership characterization for `alg3BelowSet`. -/
@[simp] lemma mem_alg3BelowSet {pXY : PMF (X × Y)} {x₀ : X} {y : Y} :
    y ∈ alg3BelowSet pXY x₀ ↔ condMatrixXY pXY x₀ y < pmfReal (jointFst pXY) x₀ := by
  simp [alg3BelowSet]

/-- Membership characterization for `alg3AboveSet`. -/
@[simp] lemma mem_alg3AboveSet {pXY : PMF (X × Y)} {x₀ : X} {y : Y} :
    y ∈ alg3AboveSet pXY x₀ ↔ pmfReal (jointFst pXY) x₀ < condMatrixXY pXY x₀ y := by
  simp [alg3AboveSet]

/-- Strict interior bounds $0 < f(y, y') < 1$ for $(y, y') \in \mathcal{Y}_0 \times \mathcal{Y}_0'$.
-/
lemma alg3PairWeight_bounds {pXY : PMF (X × Y)} {x₀ : X} {y y' : Y}
    (hy : y ∈ alg3BelowSet pXY x₀) (hy' : y' ∈ alg3AboveSet pXY x₀) :
    0 < alg3PairWeight pXY x₀ y y' ∧ alg3PairWeight pXY x₀ y y' < 1 := by
  rw [mem_alg3BelowSet] at hy; rw [mem_alg3AboveSet] at hy'; unfold alg3PairWeight
  have hnum : 0 < condMatrixXY pXY x₀ y' - pmfReal (jointFst pXY) x₀ := sub_pos.mpr hy'
  have hden : condMatrixXY pXY x₀ y' - pmfReal (jointFst pXY) x₀ <
      condMatrixXY pXY x₀ y' - condMatrixXY pXY x₀ y := sub_lt_sub_left hy _
  exact ⟨div_pos hnum (hnum.trans hden), (div_lt_one (hnum.trans hden)).2 hden⟩

private lemma alg3PairWeight_balance {pXY : PMF (X × Y)} {x₀ : X} {y y' : Y}
    (hy : y ∈ alg3BelowSet pXY x₀) (hy' : y' ∈ alg3AboveSet pXY x₀) :
    alg3PairWeight pXY x₀ y y' * (pmfReal (jointFst pXY) x₀ - condMatrixXY pXY x₀ y) =
      (1 - alg3PairWeight pXY x₀ y y') * (condMatrixXY pXY x₀ y' - pmfReal (jointFst pXY) x₀) := by
  rw [mem_alg3BelowSet] at hy; rw [mem_alg3AboveSet] at hy'
  have hne : condMatrixXY pXY x₀ y' - condMatrixXY pXY x₀ y ≠ 0 := (sub_pos.mpr (hy.trans hy')).ne'
  unfold alg3PairWeight; field_simp; ring

private lemma alg3PairWeight_two_point_polytope [Fintype X] (hX : Fintype.card X = 2)
    (pXY : PMF (X × Y)) (x₀ : X) {y y' : Y}
    (hy : y ∈ alg3BelowSet pXY x₀) (hy' : y' ∈ alg3AboveSet pXY x₀)
    (hys : jointSnd pXY y ≠ 0) (hy's : jointSnd pXY y' ≠ 0)
    (q : PMF Y) (hq0 : pmfReal q y = alg3PairWeight pXY x₀ y y')
    (hq1 : pmfReal q y' = 1 - alg3PairWeight pXY x₀ y y')
    (hq_other : ∀ z, z ≠ y → z ≠ y' → pmfReal q z = 0) :
    q ∈ publicPerfectPrivacyPolytope pXY := by
  classical
  have hne : y ≠ y' := fun h ↦ by
    rw [mem_alg3BelowSet] at hy; rw [mem_alg3AboveSet] at hy'; linarith [h ▸ hy, hy']
  refine polytope_mem_of_binary_eq hX pXY x₀ q (fun z hz ↦ ?_) ?_
  · rw [← pmfReal_eq_zero_iff]; exact hq_other z (fun h ↦ hys (h ▸ hz)) (fun h ↦ hy's (h ▸ hz))
  · rw [← Finset.sum_subset (Finset.subset_univ {y, y'}) fun z _ hz ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
      simp [hq_other z hz.1 hz.2], Finset.sum_pair hne, hq0, hq1]
    linarith [alg3PairWeight_balance hy hy']

private def alg3ActiveBelow (pXY : PMF (X × Y)) (x₀ : X) (a : Y → ℝ) : Finset Y :=
  (alg3BelowSet pXY x₀).filter fun y ↦ 0 < a y

private def alg3ActiveAbove (pXY : PMF (X × Y)) (x₀ : X) (a : Y → ℝ) : Finset Y :=
  (alg3AboveSet pXY x₀).filter fun y ↦ 0 < a y

private def alg3StepPair (pXY : PMF (X × Y)) (x₀ : X) (a : Y → ℝ) : Option (Y × Y) :=
  if h : (alg3ActiveBelow pXY x₀ a).Nonempty ∧ (alg3ActiveAbove pXY x₀ a).Nonempty then
    some (((alg3ActiveBelow pXY x₀ a).exists_min_image (condMatrixXY pXY x₀) h.1).choose,
      ((alg3ActiveAbove pXY x₀ a).exists_min_image (condMatrixXY pXY x₀) h.2).choose)
  else none

private def alg3StepMass (pXY : PMF (X × Y)) (x₀ : X) (a : Y → ℝ) : ℝ :=
  match alg3StepPair pXY x₀ a with
  | none => 0
  | some (y₀, y₀') => let f := alg3PairWeight pXY x₀ y₀ y₀'; min (a y₀ / f) (a y₀' / (1 - f))

private def alg3StepEntropy (pXY : PMF (X × Y)) (x₀ : X) (a : Y → ℝ) : ℝ :=
  match alg3StepPair pXY x₀ a with
  | none => 0
  | some (y₀, y₀') => binEntropy2 (alg3PairWeight pXY x₀ y₀ y₀')

private def alg3StepJoint [DecidableEq Y] (pXY : PMF (X × Y)) (x₀ : X) (a : Y → ℝ) (y : Y) : ℝ :=
  match alg3StepPair pXY x₀ a with
  | none => 0
  | some (y₀, y₀') =>
    let f := alg3PairWeight pXY x₀ y₀ y₀'; let c := min (a y₀ / f) (a y₀' / (1 - f))
    if y = y₀ then c * f else if y = y₀' then c * (1 - f) else 0

private def alg3Level [DecidableEq Y] (pXY : PMF (X × Y)) (x₀ : X) : ℕ → Y → ℝ
  | 0, y => if y ∈ alg3EqualSet pXY x₀ then 0 else pmfReal (jointSnd pXY) y
  | i + 1, y => alg3Level pXY x₀ i y - alg3StepJoint pXY x₀ (alg3Level pXY x₀ i) y

private def alg3PosSet [DecidableEq Y] (pXY : PMF (X × Y)) (x₀ : X) (i : ℕ) : Finset Y :=
  (Finset.univ \ alg3EqualSet pXY x₀).filter fun y ↦ 0 < alg3Level pXY x₀ i y

private lemma mem_alg3PosSet [DecidableEq Y] {pXY : PMF (X × Y)} {x₀ : X} {i : ℕ} {y : Y} :
    y ∈ alg3PosSet pXY x₀ i ↔ y ∉ alg3EqualSet pXY x₀ ∧ 0 < alg3Level pXY x₀ i y := by
  simp [alg3PosSet]

private lemma alg3StepPair_some_spec {pXY : PMF (X × Y)} {x₀ : X} {a : Y → ℝ} {y₀ y₀' : Y}
    (h : alg3StepPair pXY x₀ a = some (y₀, y₀')) :
    y₀ ∈ alg3BelowSet pXY x₀ ∧ 0 < a y₀ ∧
      y₀' ∈ alg3AboveSet pXY x₀ ∧ 0 < a y₀' ∧ y₀ ≠ y₀' := by
  dsimp only [alg3StepPair] at h; split_ifs at h with hact
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  have hs1 :=
    ((alg3ActiveBelow pXY x₀ a).exists_min_image (condMatrixXY pXY x₀) hact.1).choose_spec.1
  have hs2 :=
    ((alg3ActiveAbove pXY x₀ a).exists_min_image (condMatrixXY pXY x₀) hact.2).choose_spec.1
  rw [show ((alg3ActiveBelow pXY x₀ a).exists_min_image
    (condMatrixXY pXY x₀) hact.1).choose = y₀ from h.1] at hs1
  rw [show ((alg3ActiveAbove pXY x₀ a).exists_min_image
    (condMatrixXY pXY x₀) hact.2).choose = y₀' from h.2] at hs2
  simp only [alg3ActiveBelow, alg3ActiveAbove, Finset.mem_filter] at hs1 hs2
  exact ⟨hs1.1, hs1.2, hs2.1, hs2.2, fun heq ↦ by
    rw [mem_alg3BelowSet] at hs1; rw [mem_alg3AboveSet] at hs2; linarith [heq ▸ hs1.1, hs2.1]⟩

private lemma alg3StepJoint_le [DecidableEq Y] (pXY : PMF (X × Y)) (x₀ : X)
    (a : Y → ℝ) (ha : ∀ y, 0 ≤ a y) (y : Y) :
    0 ≤ alg3StepJoint pXY x₀ a y ∧ alg3StepJoint pXY x₀ a y ≤ a y := by
  cases h : alg3StepPair pXY x₀ a with
  | none => simp [alg3StepJoint, h, ha y]
  | some p =>
    obtain ⟨hy₀, ha₀, hy₀', ha₀', _⟩ := alg3StepPair_some_spec h
    obtain ⟨hf0, hf1⟩ := alg3PairWeight_bounds hy₀ hy₀'
    have hf1' : 0 < 1 - alg3PairWeight pXY x₀ p.1 p.2 := sub_pos.mpr hf1
    let c := min (a p.1 / alg3PairWeight pXY x₀ p.1 p.2)
      (a p.2 / (1 - alg3PairWeight pXY x₀ p.1 p.2))
    have hc0 : 0 ≤ c := le_min (div_nonneg ha₀.le hf0.le) (div_nonneg ha₀'.le hf1'.le)
    dsimp only [alg3StepJoint]; rw [h]; dsimp only; split_ifs with h1 h2
    · subst h1; exact ⟨mul_nonneg hc0 hf0.le,
        (mul_le_mul_of_nonneg_right (min_le_left _ _) hf0.le).trans_eq (div_mul_cancel₀ _ hf0.ne')⟩
    · subst h2; exact ⟨mul_nonneg hc0 hf1'.le,
        (mul_le_mul_of_nonneg_right (min_le_right _ _) hf1'.le).trans_eq
          (div_mul_cancel₀ _ hf1'.ne')⟩
    · exact ⟨le_rfl, ha y⟩

private lemma alg3StepJoint_drops_one [DecidableEq Y] {pXY : PMF (X × Y)} {x₀ : X}
    {a : Y → ℝ} {y₀ y₀' : Y} (h : alg3StepPair pXY x₀ a = some (y₀, y₀')) :
    a y₀ - alg3StepJoint pXY x₀ a y₀ = 0 ∨ a y₀' - alg3StepJoint pXY x₀ a y₀' = 0 := by
  obtain ⟨hy₀, _, hy₀', _, hne⟩ := alg3StepPair_some_spec h
  obtain ⟨hf0, hf1⟩ := alg3PairWeight_bounds hy₀ hy₀'
  have hf1' : 0 < 1 - alg3PairWeight pXY x₀ y₀ y₀' := sub_pos.mpr hf1
  dsimp only [alg3StepJoint]; rw [h]; simp only [ite_true, ite_eq_right hne.symm]
  rcases min_choice (a y₀ / alg3PairWeight pXY x₀ y₀ y₀')
      (a y₀' / (1 - alg3PairWeight pXY x₀ y₀ y₀')) with hmin | hmin
  · left; rw [hmin, div_mul_cancel₀ _ hf0.ne', sub_self]
  · right; rw [hmin, div_mul_cancel₀ _ hf1'.ne', sub_self]

private lemma alg3PosSet_ssubset [DecidableEq Y] {pXY : PMF (X × Y)} {x₀ : X} {i : ℕ}
    (ha : ∀ y, 0 ≤ alg3Level pXY x₀ i y)
    (hne : alg3StepPair pXY x₀ (alg3Level pXY x₀ i) ≠ none) :
    alg3PosSet pXY x₀ (i + 1) ⊂ alg3PosSet pXY x₀ i := by
  obtain ⟨⟨y₀, y₀'⟩, hpair⟩ := Option.ne_none_iff_exists'.1 hne
  obtain ⟨hy₀, ha₀, hy₀', ha₀', _⟩ := alg3StepPair_some_spec hpair
  rw [mem_alg3BelowSet] at hy₀; rw [mem_alg3AboveSet] at hy₀'
  refine Finset.ssubset_iff_of_subset (fun y hy ↦ by
    rw [mem_alg3PosSet] at hy ⊢
    exact ⟨hy.1, lt_of_lt_of_le hy.2 (sub_le_self _ (alg3StepJoint_le pXY x₀ _ ha y).1)⟩) |>.2 ?_
  rcases alg3StepJoint_drops_one hpair with h0 | h0
  · exact ⟨y₀, mem_alg3PosSet.2 ⟨fun heq ↦ by rw [mem_alg3EqualSet] at heq; linarith, ha₀⟩,
      fun hm ↦ by rw [mem_alg3PosSet, alg3Level.eq_2] at hm; linarith⟩
  · exact ⟨y₀', mem_alg3PosSet.2 ⟨fun heq ↦ by rw [mem_alg3EqualSet] at heq; linarith, ha₀'⟩,
      fun hm ↦ by rw [mem_alg3PosSet, alg3Level.eq_2] at hm; linarith⟩

private lemma alg3PosSet_eventually_empty [DecidableEq Y] (pXY : PMF (X × Y)) (x₀ : X) :
    ∃ i : ℕ, alg3StepPair pXY x₀ (alg3Level pXY x₀ i) = none := by
  by_contra! hsome
  have hnonneg : ∀ i y, 0 ≤ alg3Level pXY x₀ i y := fun i ↦ by
    induction i with
    | zero =>
      intro y; dsimp only [alg3Level]; split_ifs <;> [exact le_rfl; exact pmfReal_nonneg _ _]
    | succ i ih => intro y; exact sub_nonneg.mpr (alg3StepJoint_le pXY x₀ _ ih y).2
  have hcard : ∀ i, (alg3PosSet pXY x₀ i).card + i ≤ Fintype.card Y := fun i ↦ by
    induction i with
    | zero => simpa using Finset.card_le_univ (alg3PosSet pXY x₀ 0)
    | succ i ih =>
      have := Finset.card_lt_card (alg3PosSet_ssubset (hnonneg i) (hsome i)); omega
  have := Finset.card_lt_card
    (alg3PosSet_ssubset (hnonneg (Fintype.card Y)) (hsome (Fintype.card Y)))
  have := hcard (Fintype.card Y); omega

/-- Number of greedy water-filling iterations $N$ executed until residual mass outside $\mathcal{B}$
vanishes. -/
@[nolint defsWithUnderscore]
def alg3Steps [DecidableEq Y] (pXY : PMF (X × Y)) (x₀ : X) : ℕ :=
  Nat.find (alg3PosSet_eventually_empty pXY x₀)

private lemma alg3Steps_spec [DecidableEq Y] (pXY : PMF (X × Y)) (x₀ : X) :
    alg3StepPair pXY x₀ (alg3Level pXY x₀ (alg3Steps pXY x₀)) = none :=
  Nat.find_spec (alg3PosSet_eventually_empty pXY x₀)

private lemma alg3Steps_min [DecidableEq Y] (pXY : PMF (X × Y)) (x₀ : X) {k : ℕ}
    (hk : k < alg3Steps pXY x₀) : alg3StepPair pXY x₀ (alg3Level pXY x₀ k) ≠ none :=
  Nat.find_min (alg3PosSet_eventually_empty pXY x₀) hk

private lemma sum_alg3StepJoint_mul [DecidableEq Y] {pXY : PMF (X × Y)} {x₀ : X}
    {a : Y → ℝ} {y₀ y₀' : Y} (h : alg3StepPair pXY x₀ a = some (y₀, y₀')) (φ : Y → ℝ) :
    ∑ y : Y, alg3StepJoint pXY x₀ a y * φ y = alg3StepMass pXY x₀ a *
      (alg3PairWeight pXY x₀ y₀ y₀' * φ y₀ + (1 - alg3PairWeight pXY x₀ y₀ y₀') * φ y₀') := by
  obtain ⟨_, _, _, _, hne⟩ := alg3StepPair_some_spec h
  let f := alg3PairWeight pXY x₀ y₀ y₀'; let c := alg3StepMass pXY x₀ a
  have hterm : ∀ y : Y, alg3StepJoint pXY x₀ a y * φ y =
      (if y = y₀ then c * f * φ y₀ else 0) + (if y = y₀' then c * (1 - f) * φ y₀' else 0) :=
    fun y ↦ by
      dsimp only [alg3StepJoint, c, alg3StepMass, f]; rw [h]
      by_cases h1 : y = y₀
      · subst h1; simp [hne, mul_assoc]
      · by_cases h2 : y = y₀'
        · subst h2; simp [hne.symm, mul_assoc]
        · simp [h1, h2]
  rw [Finset.sum_congr rfl fun y _ ↦ hterm y, Finset.sum_add_distrib]; simp [c, f]; ring

private lemma alg3Level_invariant [DecidableEq Y] (pXY : PMF (X × Y)) (x₀ : X) (i : ℕ) :
    (∀ y, 0 ≤ alg3Level pXY x₀ i y) ∧
    (∀ y ∈ alg3EqualSet pXY x₀, alg3Level pXY x₀ i y = 0) ∧
    (∑ y ∈ alg3BelowSet pXY x₀,
      alg3Level pXY x₀ i y * (pmfReal (jointFst pXY) x₀ - condMatrixXY pXY x₀ y) =
      ∑ y ∈ alg3AboveSet pXY x₀,
        alg3Level pXY x₀ i y * (condMatrixXY pXY x₀ y - pmfReal (jointFst pXY) x₀)) ∧
    (∀ y, alg3Level pXY x₀ i y + ∑ k ∈ Finset.range i,
      alg3StepJoint pXY x₀ (alg3Level pXY x₀ k) y = alg3Level pXY x₀ 0 y) := by
  induction i with
  | zero =>
    refine ⟨fun y ↦ ?_, fun y hy ↦ by dsimp only [alg3Level]; rw [ite_eq_left hy],
      ?_, fun y ↦ by simp⟩
    · dsimp only [alg3Level]; split_ifs <;> [exact le_rfl; exact pmfReal_nonneg _ _]
    · have htot : ∑ y : Y, pmfReal (jointSnd pXY) y *
          (pmfReal (jointFst pXY) x₀ - condMatrixXY pXY x₀ y) = 0 := by
        calc ∑ y : Y, pmfReal (jointSnd pXY) y *
              (pmfReal (jointFst pXY) x₀ - condMatrixXY pXY x₀ y)
            = (∑ y : Y, pmfReal (jointSnd pXY) y) * pmfReal (jointFst pXY) x₀ -
                ∑ y : Y, condMatrixXY pXY x₀ y * pmfReal (jointSnd pXY) y := by
              simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
                mul_comm (pmfReal (jointSnd pXY) _) (condMatrixXY pXY x₀ _)]
          _ = 0 := by rw [sum_pmfReal_eq_one, one_mul, sum_condMatrixXY_mul_jointSnd, sub_self]
      rw [← sub_eq_zero, alg3BelowSet, alg3AboveSet, Finset.sum_filter, Finset.sum_filter,
        ← Finset.sum_sub_distrib]
      refine (Finset.sum_congr rfl fun y _ ↦ ?_).trans htot
      dsimp only [alg3Level]; by_cases heq : y ∈ alg3EqualSet pXY x₀
      · have h1 : ¬ (condMatrixXY pXY x₀ y < pmfReal (jointFst pXY) x₀) := by
          rw [mem_alg3EqualSet] at heq; linarith
        have h2 : ¬ (pmfReal (jointFst pXY) x₀ < condMatrixXY pXY x₀ y) := by
          rw [mem_alg3EqualSet] at heq; linarith
        rw [ite_eq_left heq, ite_eq_right h1, ite_eq_right h2, mem_alg3EqualSet.1 heq]; ring
      · rw [ite_eq_right heq]
        rcases lt_trichotomy (condMatrixXY pXY x₀ y) (pmfReal (jointFst pXY) x₀)
          with hlt | hlt | hlt
        · rw [ite_eq_left hlt, ite_eq_right (by linarith)]; ring
        · exact False.elim (heq (mem_alg3EqualSet.2 hlt))
        · rw [ite_eq_right (by linarith), ite_eq_left hlt]; ring
  | succ i ih =>
    rcases ih with ⟨ih0, ihEq, ihBal, ihSum⟩
    refine ⟨fun y ↦ sub_nonneg.mpr (alg3StepJoint_le pXY x₀ _ ih0 y).2,
      fun y hy ↦ ?_, ?_, fun y ↦ ?_⟩
    · have hstep0 : alg3StepJoint pXY x₀ (alg3Level pXY x₀ i) y = 0 := by
        dsimp only [alg3StepJoint]; cases h : alg3StepPair pXY x₀ (alg3Level pXY x₀ i) with
        | none => rfl
        | some p =>
          obtain ⟨hy₀, _, hy₀', _, _⟩ := alg3StepPair_some_spec h
          rw [mem_alg3EqualSet] at hy; rw [mem_alg3BelowSet] at hy₀; rw [mem_alg3AboveSet] at hy₀'
          simp [show y ≠ p.1 by rintro rfl; linarith, show y ≠ p.2 by rintro rfl; linarith]
      rw [alg3Level, ihEq y hy, hstep0, sub_zero]
    · cases h : alg3StepPair pXY x₀ (alg3Level pXY x₀ i) with
      | none =>
        simp_rw [show ∀ y, alg3Level pXY x₀ (i + 1) y = alg3Level pXY x₀ i y from
          fun y ↦ by simp [alg3Level, alg3StepJoint, h]]; exact ihBal
      | some p =>
        obtain ⟨hy₀, _, hy₀', _, _⟩ := alg3StepPair_some_spec h
        have hstep_set : ∀ (S : Finset Y) (ψ : Y → ℝ),
            (∑ y ∈ S, alg3StepJoint pXY x₀ (alg3Level pXY x₀ i) y * ψ y) =
            alg3StepMass pXY x₀ (alg3Level pXY x₀ i) *
              ((if p.1 ∈ S then alg3PairWeight pXY x₀ p.1 p.2 * ψ p.1 else 0) +
               (if p.2 ∈ S then (1 - alg3PairWeight pXY x₀ p.1 p.2) * ψ p.2 else 0)) := fun S ψ ↦ by
          rw [show (∑ y ∈ S, alg3StepJoint pXY x₀ (alg3Level pXY x₀ i) y * ψ y) =
              ∑ y : Y, alg3StepJoint pXY x₀ (alg3Level pXY x₀ i) y * (if y ∈ S then ψ y else 0) by
            rw [← Finset.univ_inter S, ← Finset.sum_ite_mem]
            exact Finset.sum_congr rfl fun y _ ↦ by by_cases hy : y ∈ S <;> simp [hy],
            sum_alg3StepJoint_mul h]; congr 1; split_ifs <;> ring
        have hp2 : p.2 ∉ alg3BelowSet pXY x₀ := fun hm ↦ by
          rw [mem_alg3BelowSet] at hm; rw [mem_alg3AboveSet] at hy₀'; linarith
        have hp1 : p.1 ∉ alg3AboveSet pXY x₀ := fun hm ↦ by
          rw [mem_alg3AboveSet] at hm; rw [mem_alg3BelowSet] at hy₀; linarith
        simp_rw [alg3Level.eq_2, sub_mul, Finset.sum_sub_distrib, hstep_set, ite_eq_left hy₀,
          ite_eq_right hp2, ite_eq_right hp1, ite_eq_left hy₀', add_zero, zero_add]
        rw [ihBal]; linear_combination - alg3StepMass pXY x₀ (alg3Level pXY x₀ i) *
          alg3PairWeight_balance hy₀ hy₀'
    · rw [Finset.sum_range_succ, alg3Level.eq_2]; linarith [ihSum y]

private lemma alg3Active_iff [DecidableEq Y] (pXY : PMF (X × Y)) (x₀ : X) (i : ℕ) :
    ((alg3ActiveBelow pXY x₀ (alg3Level pXY x₀ i)).Nonempty ↔
      (alg3ActiveAbove pXY x₀ (alg3Level pXY x₀ i)).Nonempty) ∧
    (alg3StepPair pXY x₀ (alg3Level pXY x₀ i) ≠ none ↔ (alg3PosSet pXY x₀ i).Nonempty) := by
  obtain ⟨h0, _, hBal, _⟩ := alg3Level_invariant pXY x₀ i
  have hbel_pos : (alg3ActiveBelow pXY x₀ (alg3Level pXY x₀ i)).Nonempty ↔
      0 < ∑ y ∈ alg3BelowSet pXY x₀,
        alg3Level pXY x₀ i y * (pmfReal (jointFst pXY) x₀ - condMatrixXY pXY x₀ y) := by
    rw [Finset.sum_pos_iff_of_nonneg fun y hy ↦
      mul_nonneg (h0 y) (sub_pos.mpr (mem_alg3BelowSet.1 hy)).le]
    exact exists_congr fun y ↦ by
      simp only [alg3ActiveBelow, Finset.mem_filter, mem_alg3BelowSet]
      exact and_congr_right fun hy ↦ (mul_pos_iff_of_pos_right (sub_pos.mpr hy)).symm
  have habv_pos : (alg3ActiveAbove pXY x₀ (alg3Level pXY x₀ i)).Nonempty ↔
      0 < ∑ y ∈ alg3AboveSet pXY x₀,
        alg3Level pXY x₀ i y * (condMatrixXY pXY x₀ y - pmfReal (jointFst pXY) x₀) := by
    rw [Finset.sum_pos_iff_of_nonneg fun y hy ↦
      mul_nonneg (h0 y) (sub_pos.mpr (mem_alg3AboveSet.1 hy)).le]
    exact exists_congr fun y ↦ by
      simp only [alg3ActiveAbove, Finset.mem_filter, mem_alg3AboveSet]
      exact and_congr_right fun hy ↦ (mul_pos_iff_of_pos_right (sub_pos.mpr hy)).symm
  have hiff : (alg3ActiveBelow pXY x₀ (alg3Level pXY x₀ i)).Nonempty ↔
      (alg3ActiveAbove pXY x₀ (alg3Level pXY x₀ i)).Nonempty := by rw [hbel_pos, habv_pos, hBal]
  refine ⟨hiff, ?_⟩
  have hpair : alg3StepPair pXY x₀ (alg3Level pXY x₀ i) ≠ none ↔
      (alg3ActiveBelow pXY x₀ (alg3Level pXY x₀ i)).Nonempty ∧
        (alg3ActiveAbove pXY x₀ (alg3Level pXY x₀ i)).Nonempty := by
    dsimp only [alg3StepPair]; split_ifs with h <;> simp [h]
  rw [hpair, and_iff_left_of_imp hiff.1]; refine ⟨fun ⟨y, hy⟩ ↦ ⟨y, ?_⟩, fun ⟨y, hy⟩ ↦ ?_⟩
  · simp only [alg3ActiveBelow, Finset.mem_filter, mem_alg3BelowSet] at hy
    exact mem_alg3PosSet.2 ⟨fun heq ↦ by rw [mem_alg3EqualSet] at heq; linarith, hy.2⟩
  · rw [mem_alg3PosSet, mem_alg3EqualSet] at hy
    rcases lt_trichotomy (condMatrixXY pXY x₀ y) (pmfReal (jointFst pXY) x₀) with hlt | heq | hgt
    · exact ⟨y, Finset.mem_filter.2 ⟨mem_alg3BelowSet.2 hlt, hy.2⟩⟩
    · exact False.elim (hy.1 heq)
    · exact hiff.2 ⟨y, Finset.mem_filter.2 ⟨mem_alg3AboveSet.2 hgt, hy.2⟩⟩

/-- Nonemptiness of both $\mathcal{Y}_0$ and $\mathcal{Y}_0'$ whenever $|\mathcal{X}| = 2$, $Y$ has
full support, and $I(X; Y) \ne 0$. -/
lemma alg3_sides_nonempty [Fintype X] (hX : Fintype.card X = 2)
    {pXY : PMF (X × Y)} (hY : ∀ y : Y, jointSnd pXY y ≠ 0) (hI : mutualInfo2 pXY ≠ 0)
    (x₀ : X) : (alg3BelowSet pXY x₀).Nonempty ∧ (alg3AboveSet pXY x₀).Nonempty := by
  classical
  have hpos0 : (alg3PosSet pXY x₀ 0).Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hall : ∀ y : Y, y ∈ alg3EqualSet pXY x₀ := fun y ↦ by
      by_contra hy
      exact Finset.notMem_empty y (hempty ▸ mem_alg3PosSet.2 ⟨hy, by
        rw [alg3Level, ite_eq_right hy]; exact (pmfReal_pos_iff _ _).2 (hY y)⟩)
    obtain ⟨x₁, hx₁, huniv⟩ := binary_exists_other hX x₀
    have hp1 : pmfReal (jointFst pXY) x₁ = 1 - pmfReal (jointFst pXY) x₀ := by
      have hsum := sum_pmfReal_eq_one (jointFst pXY)
      rw [huniv, Finset.sum_pair hx₁.symm] at hsum; linarith
    apply hI; rw [mutualInfo2_eq_zero_iff]; intro x y
    have hy0 := mem_alg3EqualSet.1 (hall y)
    have hmem : x ∈ ({x₀, x₁} : Finset X) := huniv ▸ Finset.mem_univ x
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with hx | hx
    · rw [hx, ← condMatrixXY_mul_jointSnd pXY x₀ y, hy0]
    · rw [hx, ← condMatrixXY_mul_jointSnd pXY x₁ y, condMatrixXY_binary_other hX pXY hx₁ (hY y),
        hy0, hp1]
  obtain ⟨⟨y₀, y₀'⟩, hsome⟩ := Option.ne_none_iff_exists'.1 ((alg3Active_iff pXY x₀ 0).2.2 hpos0)
  obtain ⟨hy₀, _, hy₀', _, _⟩ := alg3StepPair_some_spec hsome
  exact ⟨⟨y₀, hy₀⟩, ⟨y₀', hy₀'⟩⟩

private lemma sum_alg3StepJoint_univ [DecidableEq Y] (pXY : PMF (X × Y)) (x₀ : X) (y : Y) :
    (∑ k : Fin (alg3Steps pXY x₀), alg3StepJoint pXY x₀ (alg3Level pXY x₀ k.1) y) =
      if y ∈ alg3EqualSet pXY x₀ then 0 else pmfReal (jointSnd pXY) y := by
  let N := alg3Steps pXY x₀
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ alg3StepJoint pXY x₀ (alg3Level pXY x₀ k) y) N]
  have hlN : alg3Level pXY x₀ N y = 0 := by
    have hnot : y ∉ alg3PosSet pXY x₀ N := fun hm ↦
      (alg3Active_iff pXY x₀ N).2.2 ⟨y, hm⟩ (alg3Steps_spec pXY x₀)
    rw [mem_alg3PosSet, not_and] at hnot
    by_cases hyB : y ∈ alg3EqualSet pXY x₀
    · exact (alg3Level_invariant pXY x₀ N).2.1 y hyB
    · exact le_antisymm (not_lt.1 (hnot hyB)) ((alg3Level_invariant pXY x₀ N).1 y)
  have hinv := (alg3Level_invariant pXY x₀ N).2.2.2 y
  rw [hlN, zero_add] at hinv; exact hinv

/-- Iteration-count bounds for the greedy water-filling procedure when $|\mathcal{X}| = 2$, $Y$
has full support, and $I(X; Y) \ne 0$:
$$1 \le N \le |\mathcal{Y}| - |\mathcal{B}| - 1 \quad \text{and} \quad
|\mathcal{B}| + N \le |\mathcal{Y}| - 1.$$ -/
theorem alg3Steps_bounds [Fintype X] [DecidableEq Y] (hX : Fintype.card X = 2)
    {pXY : PMF (X × Y)} (hY : ∀ y : Y, jointSnd pXY y ≠ 0) (hI : mutualInfo2 pXY ≠ 0)
    (x₀ : X) :
    1 ≤ alg3Steps pXY x₀ ∧
      alg3Steps pXY x₀ ≤ Fintype.card Y - (alg3EqualSet pXY x₀).card - 1 ∧
      (alg3EqualSet pXY x₀).card + alg3Steps pXY x₀ ≤ Fintype.card Y - 1 := by
  let N := alg3Steps pXY x₀
  obtain ⟨⟨y₀, hy₀⟩, _⟩ := alg3_sides_nonempty hX hY hI x₀
  have hpos0 : (alg3PosSet pXY x₀ 0).Nonempty := by
    have hnot : y₀ ∉ alg3EqualSet pXY x₀ := fun heq ↦ by
      rw [mem_alg3EqualSet] at heq; rw [mem_alg3BelowSet] at hy₀; linarith
    exact ⟨y₀, mem_alg3PosSet.2 ⟨hnot, by
      rw [alg3Level, ite_eq_right hnot]; exact (pmfReal_pos_iff _ _).2 (hY y₀)⟩⟩
  have hN_pos : 1 ≤ N := Nat.pos_of_ne_zero fun h0 ↦ by
    have hspec := alg3Steps_spec pXY x₀
    change alg3StepPair pXY x₀ (alg3Level pXY x₀ N) = none at hspec
    rw [h0] at hspec; exact (alg3Active_iff pXY x₀ 0).2.2 hpos0 hspec
  have hpos_ge2 : ∀ i, i < N → 2 ≤ (alg3PosSet pXY x₀ i).card := fun i hi ↦ by
    obtain ⟨⟨a, b⟩, hsome⟩ := Option.ne_none_iff_exists'.1 (alg3Steps_min pXY x₀ hi)
    obtain ⟨ha, ha_pos, hb, hb_pos, hab⟩ := alg3StepPair_some_spec hsome
    calc 2 = ({a, b} : Finset Y).card := (Finset.card_pair hab).symm
      _ ≤ (alg3PosSet pXY x₀ i).card := Finset.card_le_card fun z hz ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact mem_alg3PosSet.2 ⟨fun heq ↦ by
            rw [mem_alg3EqualSet] at heq; rw [mem_alg3BelowSet] at ha; linarith, ha_pos⟩
        · exact mem_alg3PosSet.2 ⟨fun heq ↦ by
            rw [mem_alg3EqualSet] at heq; rw [mem_alg3AboveSet] at hb; linarith, hb_pos⟩
  have hchain : ∀ k, k < N → (alg3PosSet pXY x₀ k).card + k ≤ (alg3PosSet pXY x₀ 0).card :=
    fun k ↦ by
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have := ih (Nat.lt_of_succ_lt hk)
        have := Finset.card_lt_card (alg3PosSet_ssubset (alg3Level_invariant pXY x₀ k).1
          (alg3Steps_min pXY x₀ (Nat.lt_of_succ_lt hk)))
        omega
  have := hchain (N - 1) (Nat.sub_lt hN_pos zero_lt_one)
  have := hpos_ge2 (N - 1) (Nat.sub_lt hN_pos zero_lt_one)
  have : (alg3PosSet pXY x₀ 0).card ≤ Fintype.card Y - (alg3EqualSet pXY x₀).card :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq
      (by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ])
  have := Finset.card_le_univ (alg3EqualSet pXY x₀)
  omega

private def alg3ActiveWeight [DecidableEq Y] (pXY : PMF (X × Y)) (x₀ : X) (y : Y) :
    alg3EqualSet pXY x₀ ⊕ Fin (alg3Steps pXY x₀) → ℝ
  | Sum.inl b => if y = b.1 then 1 else 0
  | Sum.inr k => alg3StepJoint pXY x₀ (alg3Level pXY x₀ k.1) y / pmfReal (jointSnd pXY) y

private lemma alg3ActiveWeight_nonneg [DecidableEq Y] (pXY : PMF (X × Y)) (x₀ : X)
    (y : Y) (s : alg3EqualSet pXY x₀ ⊕ Fin (alg3Steps pXY x₀)) :
    0 ≤ alg3ActiveWeight pXY x₀ y s := by
  rcases s with b | k
  · dsimp only [alg3ActiveWeight]; split_ifs <;> norm_num
  · exact div_nonneg (alg3StepJoint_le pXY x₀ _ (alg3Level_invariant pXY x₀ _).1 y).1
      (pmfReal_nonneg _ _)

private lemma alg3ActiveWeight_sum [DecidableEq Y] {pXY : PMF (X × Y)}
    (hY : ∀ y : Y, jointSnd pXY y ≠ 0) (x₀ : X) (y : Y) :
    ∑ s : alg3EqualSet pXY x₀ ⊕ Fin (alg3Steps pXY x₀), alg3ActiveWeight pXY x₀ y s = 1 := by
  let B := alg3EqualSet pXY x₀; rw [Fintype.sum_sum_type]
  have hsumB : (∑ b : B, alg3ActiveWeight pXY x₀ y (Sum.inl b)) = if y ∈ B then 1 else 0 := by
    dsimp only [alg3ActiveWeight]; split_ifs with hyB
    · have hflt : (B.attach.filter fun b ↦ y = b.1) = {⟨y, hyB⟩} :=
        Finset.ext fun ⟨z, hz⟩ ↦ by simp [eq_comm]
      simp [hflt]
    · exact Finset.sum_eq_zero fun b _ ↦ ite_eq_right fun (h : y = b.1) ↦ hyB (h ▸ b.2)
  have hsumN : (∑ k : Fin (alg3Steps pXY x₀), alg3ActiveWeight pXY x₀ y (Sum.inr k)) =
      if y ∈ B then 0 else 1 := by
    dsimp only [alg3ActiveWeight]; rw [← Finset.sum_div, sum_alg3StepJoint_univ]
    split_ifs <;> [simp; exact div_self ((pmfReal_pos_iff _ _).2 (hY y)).ne']
  rw [hsumB, hsumN]; split_ifs <;> norm_num

private def alg3ActiveChannel [DecidableEq Y] (pXY : PMF (X × Y)) (x₀ : X)
    (hY : ∀ y : Y, jointSnd pXY y ≠ 0) :
    Y → PMF (alg3EqualSet pXY x₀ ⊕ Fin (alg3Steps pXY x₀)) :=
  fun y ↦ PMF.ofFintype (fun s ↦ ENNReal.ofReal (alg3ActiveWeight pXY x₀ y s)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun s _ ↦ alg3ActiveWeight_nonneg pXY x₀ y s,
      alg3ActiveWeight_sum hY x₀ y, ENNReal.ofReal_one])

private def alg3Embed [DecidableEq Y] (pXY : PMF (X × Y)) (x₀ : X)
    (hBN : (alg3EqualSet pXY x₀).card + alg3Steps pXY x₀ ≤ Fintype.card Y - 1) :
    alg3EqualSet pXY x₀ ⊕ Fin (alg3Steps pXY x₀) → Fin (Fintype.card Y - 1)
  | Sum.inl b => ⟨((Fintype.equivFinOfCardEq (Fintype.card_coe (alg3EqualSet pXY x₀))) b).1,
      by have := ((Fintype.equivFinOfCardEq (Fintype.card_coe (alg3EqualSet pXY x₀))) b).2; omega⟩
  | Sum.inr k => ⟨(alg3EqualSet pXY x₀).card + k.1, by omega⟩

private lemma alg3Embed_injective [DecidableEq Y] (pXY : PMF (X × Y)) (x₀ : X)
    (hBN : (alg3EqualSet pXY x₀).card + alg3Steps pXY x₀ ≤ Fintype.card Y - 1) :
    Function.Injective (alg3Embed pXY x₀ hBN) := by
  let eB := Fintype.equivFinOfCardEq (Fintype.card_coe (alg3EqualSet pXY x₀))
  rintro (b₁ | k₁) (b₂ | k₂) h <;> have hval := Fin.mk.inj h
  · exact congrArg Sum.inl (eB.injective (Fin.ext hval))
  · have := (eB b₁).2; omega
  · have := (eB b₂).2; omega
  · exact congrArg Sum.inr (Fin.ext (by omega))

private def alg3AtomEnt [DecidableEq Y] (pXY : PMF (X × Y)) (x₀ : X) :
    alg3EqualSet pXY x₀ ⊕ Fin (alg3Steps pXY x₀) → ℝ
  | Sum.inl _ => 0
  | Sum.inr k =>
    alg3StepMass pXY x₀ (alg3Level pXY x₀ k.1) * alg3StepEntropy pXY x₀ (alg3Level pXY x₀ k.1)

variable [Fintype X]

/-- Greedy water-filling perfect-privacy channel
$p_{U \mid Y} : \mathcal{Y} \to \Delta([|\mathcal{Y}| - 1])$ for binary private data. -/
@[nolint defsWithUnderscore]
def alg3Channel [DecidableEq Y] (pXY : PMF (X × Y)) (x₀ : X)
    (hX : Fintype.card X = 2) (hY : ∀ y : Y, jointSnd pXY y ≠ 0) (hI : mutualInfo2 pXY ≠ 0) :
    Y → PMF (Fin (Fintype.card Y - 1)) :=
  fun y ↦ (alg3ActiveChannel pXY x₀ hY y).map
    (alg3Embed pXY x₀ (alg3Steps_bounds hX hY hI x₀).2.2)

private lemma alg3ActiveChannel_atom_spec [DecidableEq Y] (pXY : PMF (X × Y)) (x₀ : X)
    (hX : Fintype.card X = 2) (hY : ∀ y : Y, jointSnd pXY y ≠ 0)
    (s : alg3EqualSet pXY x₀ ⊕ Fin (alg3Steps pXY x₀)) :
    let W₀ := alg3ActiveChannel pXY x₀ hY
    ∃ hs : publicU pXY W₀ s ≠ 0,
      condPMF (publicYU pXY W₀) s (by simpa [jointSnd_publicYU] using hs) ∈
        publicPerfectPrivacyPolytope pXY ∧
      pmfReal (publicU pXY W₀) s *
        entropy2 (condPMF (publicYU pXY W₀) s (by simpa [jointSnd_publicYU] using hs)) =
        alg3AtomEnt pXY x₀ s := by
  classical
  intro W₀
  have hW₀ : ∀ y t, pmfReal (alg3ActiveChannel pXY x₀ hY y) t = alg3ActiveWeight pXY x₀ y t :=
    fun y t ↦ by rw [pmfReal_def, alg3ActiveChannel, PMF.ofFintype_apply,
      ENNReal.toReal_ofReal (alg3ActiveWeight_nonneg pXY x₀ y t)]
  rcases s with b | k
  · have hjoint : ∀ y : Y, pmfReal (publicYU pXY W₀) (y, Sum.inl b) =
        if y = b.1 then pmfReal (jointSnd pXY) b.1 else 0 := fun y ↦ by
      dsimp only [W₀]; rw [pmfReal_publicYU, hW₀]; dsimp only [alg3ActiveWeight]
      split_ifs with heq <;> [subst heq; skip] <;> ring
    have hs_mass : pmfReal (publicU pXY W₀) (Sum.inl b) = pmfReal (jointSnd pXY) b.1 := by
      rw [← jointSnd_publicYU, pmfReal_jointSnd]; simp_rw [hjoint]
      exact (Finset.sum_ite_eq' Finset.univ b.1 _).trans (ite_eq_left (Finset.mem_univ _))
    have hs_ne : publicU pXY W₀ (Sum.inl b) ≠ 0 :=
      (pmfReal_pos_iff _ _).1 (hs_mass ▸ (pmfReal_pos_iff _ _).2 (hY b.1))
    have hcond : condPMF (publicYU pXY W₀) (Sum.inl b) (by simpa [jointSnd_publicYU] using hs_ne) =
        PMF.pure b.1 := pmf_ext_real fun y ↦ by
      have hpure : pmfReal (PMF.pure b.1) y = if y = b.1 then 1 else 0 := by
        rw [pmfReal_def, PMF.pure_apply]; split_ifs <;> simp
      rw [pmfReal_condPMF, jointSnd_publicYU, hjoint, hs_mass, hpure]; split_ifs with hy
      · subst hy; exact div_self ((pmfReal_pos_iff _ _).2 (hY b.1)).ne'
      · exact zero_div _
    refine ⟨hs_ne, ?_, by rw [hcond, entropy2_pure, mul_zero]; rfl⟩; rw [hcond]
    refine polytope_mem_of_binary_eq hX pXY x₀ (PMF.pure b.1) (fun y hy ↦ absurd hy (hY y)) ?_
    rw [← Finset.sum_subset (Finset.subset_univ {b.1}) fun y _ hy ↦ by
      simp only [Finset.mem_singleton] at hy; simp [pmfReal_def, PMF.pure_apply, hy]]
    have hb_eq : condMatrixXY pXY x₀ b.1 = pmfReal (jointFst pXY) x₀ := mem_alg3EqualSet.1 b.2
    simp only [Finset.sum_singleton, pmfReal_def, PMF.pure_apply, ite_true, ENNReal.toReal_one,
      mul_one]
    rw [← pmfReal_def, ← hb_eq, sub_self]
  · obtain ⟨⟨y₀, y₀'⟩, hsome⟩ := Option.ne_none_iff_exists'.1 (alg3Steps_min pXY x₀ k.2)
    obtain ⟨hy₀, ha₀, hy₀', ha₀', hne⟩ := alg3StepPair_some_spec hsome
    obtain ⟨hf0, hf1⟩ := alg3PairWeight_bounds hy₀ hy₀'
    have hf1' : 0 < 1 - alg3PairWeight pXY x₀ y₀ y₀' := sub_pos.mpr hf1
    let c := alg3StepMass pXY x₀ (alg3Level pXY x₀ k.1)
    have hc_eq : c = min (alg3Level pXY x₀ k.1 y₀ / alg3PairWeight pXY x₀ y₀ y₀')
        (alg3Level pXY x₀ k.1 y₀' / (1 - alg3PairWeight pXY x₀ y₀ y₀')) := by
      dsimp only [c, alg3StepMass]; rw [hsome]
    have hc_pos : 0 < c := hc_eq ▸ lt_min (div_pos ha₀ hf0) (div_pos ha₀' hf1')
    have hjoint : ∀ y : Y, pmfReal (publicYU pXY W₀) (y, Sum.inr k) =
        alg3StepJoint pXY x₀ (alg3Level pXY x₀ k.1) y := fun y ↦ by
      dsimp only [W₀]; rw [pmfReal_publicYU, hW₀]; dsimp only [alg3ActiveWeight]
      exact mul_div_cancel₀ _ ((pmfReal_pos_iff _ _).2 (hY y)).ne'
    have hs_mass : pmfReal (publicU pXY W₀) (Sum.inr k) = c := by
      rw [← jointSnd_publicYU, pmfReal_jointSnd]; simp_rw [hjoint]
      simpa [c] using sum_alg3StepJoint_mul hsome (fun _ ↦ (1 : ℝ))
    have hs_ne : publicU pXY W₀ (Sum.inr k) ≠ 0 := (pmfReal_pos_iff _ _).1 (hs_mass ▸ hc_pos)
    have hcond : ∀ y, pmfReal (condPMF (publicYU pXY W₀) (Sum.inr k)
        (by simpa [jointSnd_publicYU] using hs_ne)) y =
        if y = y₀ then alg3PairWeight pXY x₀ y₀ y₀'
        else if y = y₀' then 1 - alg3PairWeight pXY x₀ y₀ y₀' else 0 := fun y ↦ by
      rw [pmfReal_condPMF, jointSnd_publicYU, hjoint, hs_mass]
      dsimp only [alg3StepJoint]; rw [hsome]; dsimp only; rw [← hc_eq]
      split_ifs <;> [exact mul_div_cancel_left₀ _ hc_pos.ne';
        exact mul_div_cancel_left₀ _ hc_pos.ne'; exact zero_div _]
    refine ⟨hs_ne, alg3PairWeight_two_point_polytope hX pXY x₀ hy₀ hy₀' (hY y₀) (hY y₀') _
        (by simpa using hcond y₀) (by simpa [ite_eq_right hne.symm] using hcond y₀')
        (fun z hz1 hz2 ↦ by simpa [hz1, hz2] using hcond z), ?_⟩
    rw [hs_mass, entropy2_two_point _ hne (by simpa using hcond y₀)
      (by simpa [ite_eq_right hne.symm] using hcond y₀')
      (fun z hz1 hz2 ↦ by simpa [hz1, hz2] using hcond z)]
    dsimp only [alg3AtomEnt, alg3StepEntropy, c]; rw [hsome]

/-- Perfect privacy $I(X; U) = 0$ of the greedy water-filling channel `alg3Channel`. -/
theorem mutualInfo2_publicXU_alg3Channel [DecidableEq Y] (pXY : PMF (X × Y)) (x₀ : X)
    (hX : Fintype.card X = 2) (hY : ∀ y : Y, jointSnd pXY y ≠ 0) (hI : mutualInfo2 pXY ≠ 0) :
    mutualInfo2 (publicXU pXY (alg3Channel pXY x₀ hX hY hI)) = 0 := by
  have hW : alg3Channel pXY x₀ hX hY hI = fun y ↦ (alg3ActiveChannel pXY x₀ hY y).map
      (alg3Embed pXY x₀ (alg3Steps_bounds hX hY hI x₀).2.2) := rfl
  rw [hW, (mutualInfo2_public_map_inj pXY (alg3ActiveChannel pXY x₀ hY)
    (alg3Embed_injective pXY x₀ (alg3Steps_bounds hX hY hI x₀).2.2)).1]
  refine mutualInfo2_publicXU_eq_zero_of_mem_polytope fun s hs ↦ ?_
  obtain ⟨_, hmem, _⟩ := alg3ActiveChannel_atom_spec pXY x₀ hX hY s
  convert hmem

private lemma condEntropy2_publicYU_alg3Channel_eq [DecidableEq Y] (pXY : PMF (X × Y))
    (x₀ : X) (hX : Fintype.card X = 2) (hY : ∀ y : Y, jointSnd pXY y ≠ 0)
    (hI : mutualInfo2 pXY ≠ 0) :
    condEntropy2 (publicYU pXY (alg3Channel pXY x₀ hX hY hI)) =
      ∑ k : Fin (alg3Steps pXY x₀),
        alg3StepMass pXY x₀ (alg3Level pXY x₀ k.1) *
          alg3StepEntropy pXY x₀ (alg3Level pXY x₀ k.1) := by
  let W₀ := alg3ActiveChannel pXY x₀ hY
  have hW : alg3Channel pXY x₀ hX hY hI = fun y ↦ (W₀ y).map
      (alg3Embed pXY x₀ (alg3Steps_bounds hX hY hI x₀).2.2) := rfl
  have hI_eq : mutualInfo2 (publicYU pXY (alg3Channel pXY x₀ hX hY hI)) =
      mutualInfo2 (publicYU pXY W₀) := by
    rw [hW]; exact (mutualInfo2_public_map_inj pXY W₀
      (alg3Embed_injective pXY x₀ (alg3Steps_bounds hX hY hI x₀).2.2)).2
  rw [mutualInfo2_eq_entropy_sub_condEntropy, mutualInfo2_eq_entropy_sub_condEntropy,
    jointFst_publicYU, jointFst_publicYU] at hI_eq
  have hce : condEntropy2 (publicYU pXY (alg3Channel pXY x₀ hX hY hI)) =
      condEntropy2 (publicYU pXY W₀) := by linarith
  rw [hce, condEntropy2_publicYU_eq, Fintype.sum_sum_type]
  have hterm : ∀ s : alg3EqualSet pXY x₀ ⊕ Fin (alg3Steps pXY x₀),
      (if hs : publicU pXY W₀ s ≠ 0 then pmfReal (publicU pXY W₀) s *
        entropy2 (condPMF (publicYU pXY W₀) s (by simpa [jointSnd_publicYU] using hs)) else 0) =
      alg3AtomEnt pXY x₀ s := fun s ↦ by
    obtain ⟨hs, _, heq⟩ := alg3ActiveChannel_atom_spec pXY x₀ hX hY s
    rw [dite_eq_left hs]; exact heq
  simp_rw [hterm, alg3AtomEnt, Finset.sum_const_zero, zero_add]

omit [Fintype X] in
private lemma sum_alg3StepMass [DecidableEq Y] (pXY : PMF (X × Y)) (x₀ : X) :
    (∑ k : Fin (alg3Steps pXY x₀), alg3StepMass pXY x₀ (alg3Level pXY x₀ k.1)) =
      1 - ∑ y ∈ alg3EqualSet pXY x₀, pmfReal (jointSnd pXY) y := by
  let B := alg3EqualSet pXY x₀
  have hstep : ∀ k : Fin (alg3Steps pXY x₀), alg3StepMass pXY x₀ (alg3Level pXY x₀ k.1) =
      ∑ y : Y, alg3StepJoint pXY x₀ (alg3Level pXY x₀ k.1) y := fun k ↦ by
    obtain ⟨⟨y₀, y₀'⟩, hsome⟩ := Option.ne_none_iff_exists'.1 (alg3Steps_min pXY x₀ k.2)
    simpa using (sum_alg3StepJoint_mul hsome (fun _ ↦ (1 : ℝ))).symm
  simp_rw [hstep]; rw [Finset.sum_comm]; simp_rw [sum_alg3StepJoint_univ]
  have hsplit : (∑ y : Y, if y ∈ B then pmfReal (jointSnd pXY) y else 0) +
      (∑ y : Y, if y ∈ B then 0 else pmfReal (jointSnd pXY) y) = 1 := by
    rw [← Finset.sum_add_distrib]
    exact (Finset.sum_congr rfl fun y _ ↦ by by_cases hy : y ∈ B <;> simp [hy]).trans
      (sum_pmfReal_eq_one (jointSnd pXY))
  have hBsum : (∑ y : Y, if y ∈ B then pmfReal (jointSnd pXY) y else 0) =
      ∑ y ∈ B, pmfReal (jointSnd pXY) y := by rw [← Finset.sum_filter, Finset.filter_univ_mem]
  linarith

/-- Conditional entropy upper bound for `alg3Channel`:
$$H(Y \mid U) \le \left(1 - \sum_{y \in \mathcal{B}} p_Y(y)\right)
\max_{(y_0, y_0') \in \mathcal{Y}_0 \times \mathcal{Y}_0'} H_b(f(y_0, y_0')) \le 1.$$ -/
theorem condEntropy2_publicYU_alg3Channel_le [DecidableEq Y] (pXY : PMF (X × Y)) (x₀ : X)
    (hX : Fintype.card X = 2) (hY : ∀ y : Y, jointSnd pXY y ≠ 0) (hI : mutualInfo2 pXY ≠ 0) :
    condEntropy2 (publicYU pXY (alg3Channel pXY x₀ hX hY hI)) ≤
      (1 - ∑ y ∈ alg3EqualSet pXY x₀, pmfReal (jointSnd pXY) y) * alg3MaxCondEntropy pXY x₀ ∧
      (1 - ∑ y ∈ alg3EqualSet pXY x₀, pmfReal (jointSnd pXY) y) *
        alg3MaxCondEntropy pXY x₀ ≤ 1 := by
  let B := alg3EqualSet pXY x₀
  obtain ⟨⟨y₀, hy₀⟩, ⟨y₀', hy₀'⟩⟩ := alg3_sides_nonempty hX hY hI x₀
  have hprod_ne : ((alg3BelowSet pXY x₀) ×ˢ (alg3AboveSet pXY x₀)).Nonempty :=
    ⟨(y₀, y₀'), Finset.mem_product.2 ⟨hy₀, hy₀'⟩⟩
  have hle_max : ∀ k : Fin (alg3Steps pXY x₀),
      alg3StepMass pXY x₀ (alg3Level pXY x₀ k.1) *
        alg3StepEntropy pXY x₀ (alg3Level pXY x₀ k.1) ≤
      alg3StepMass pXY x₀ (alg3Level pXY x₀ k.1) * alg3MaxCondEntropy pXY x₀ := fun k ↦ by
    obtain ⟨⟨a, b⟩, hsome⟩ := Option.ne_none_iff_exists'.1 (alg3Steps_min pXY x₀ k.2)
    obtain ⟨ha, ha_pos, hb, hb_pos, _⟩ := alg3StepPair_some_spec hsome
    obtain ⟨hf0, hf1⟩ := alg3PairWeight_bounds ha hb
    have hmass_nn : 0 ≤ alg3StepMass pXY x₀ (alg3Level pXY x₀ k.1) := by
      dsimp only [alg3StepMass]; rw [hsome]
      exact le_min (div_nonneg ha_pos.le hf0.le) (div_nonneg hb_pos.le (sub_pos.mpr hf1).le)
    dsimp only [alg3StepEntropy]; rw [hsome]; refine mul_le_mul_of_nonneg_left ?_ hmass_nn
    dsimp only [alg3MaxCondEntropy]; rw [dite_eq_left hprod_ne]
    exact Finset.le_max' (((alg3BelowSet pXY x₀) ×ˢ (alg3AboveSet pXY x₀)).image
      fun p : Y × Y ↦ binEntropy2 (alg3PairWeight pXY x₀ p.1 p.2)) _
      (Finset.mem_image.2 ⟨(a, b), Finset.mem_product.2 ⟨ha, hb⟩, rfl⟩)
  have h1 : condEntropy2 (publicYU pXY (alg3Channel pXY x₀ hX hY hI)) ≤
      (1 - ∑ y ∈ B, pmfReal (jointSnd pXY) y) * alg3MaxCondEntropy pXY x₀ := by
    rw [condEntropy2_publicYU_alg3Channel_eq]
    calc (∑ k : Fin (alg3Steps pXY x₀), _)
        ≤ ∑ k : Fin (alg3Steps pXY x₀),
            alg3StepMass pXY x₀ (alg3Level pXY x₀ k.1) * alg3MaxCondEntropy pXY x₀ :=
          Finset.sum_le_sum fun k _ ↦ hle_max k
      _ = (1 - ∑ y ∈ B, pmfReal (jointSnd pXY) y) * alg3MaxCondEntropy pXY x₀ := by
          rw [← Finset.sum_mul, sum_alg3StepMass]
  have hmax_mem := Finset.max'_mem (((alg3BelowSet pXY x₀) ×ˢ (alg3AboveSet pXY x₀)).image
    (fun p : Y × Y ↦ binEntropy2 (alg3PairWeight pXY x₀ p.1 p.2))) (hprod_ne.image _)
  obtain ⟨p, hp, hp_eq⟩ := Finset.mem_image.1 hmax_mem
  obtain ⟨hf0, hf1⟩ := alg3PairWeight_bounds (Finset.mem_product.1 hp).1 (Finset.mem_product.1 hp).2
  have hm0 : 0 ≤ alg3MaxCondEntropy pXY x₀ := by
    dsimp only [alg3MaxCondEntropy]; rw [dite_eq_left hprod_ne, ← hp_eq]
    exact binEntropy2_nonneg hf0.le hf1.le
  have hm1 : alg3MaxCondEntropy pXY x₀ ≤ 1 := by
    dsimp only [alg3MaxCondEntropy]; rw [dite_eq_left hprod_ne, ← hp_eq]; exact binEntropy2_le_one _
  have hrem_le : 1 - ∑ y ∈ B, pmfReal (jointSnd pXY) y ≤ 1 := by
    linarith [Finset.sum_nonneg (s := B) fun y _ ↦ pmfReal_nonneg (jointSnd pXY) y]
  exact ⟨h1, (mul_le_mul hrem_le hm1 hm0 zero_le_one).trans_eq (one_mul 1)⟩

/-- When $f_{\max} \le 1/2$, `alg3MaxCondEntropy` is bounded by $H_b(f_{\max})$, yielding
$H(Y \mid U) \le (1 - \sum_{y \in \mathcal{B}} p_Y(y)) H_b(f_{\max})$. -/
theorem condEntropy2_publicYU_alg3Channel_le_of_le_half [DecidableEq Y]
    (pXY : PMF (X × Y)) (x₀ : X) (hX : Fintype.card X = 2)
    (hY : ∀ y : Y, jointSnd pXY y ≠ 0) (hI : mutualInfo2 pXY ≠ 0)
    (hhalf : alg3MaxWeight pXY x₀ ≤ 2⁻¹) :
    condEntropy2 (publicYU pXY (alg3Channel pXY x₀ hX hY hI)) ≤
      (1 - ∑ y ∈ alg3EqualSet pXY x₀, pmfReal (jointSnd pXY) y) *
        binEntropy2 (alg3MaxWeight pXY x₀) := by
  obtain ⟨⟨y₀, hy₀⟩, ⟨y₀', hy₀'⟩⟩ := alg3_sides_nonempty hX hY hI x₀
  have hprod_ne : ((alg3BelowSet pXY x₀) ×ˢ (alg3AboveSet pXY x₀)).Nonempty :=
    ⟨(y₀, y₀'), Finset.mem_product.2 ⟨hy₀, hy₀'⟩⟩
  have hle : alg3MaxCondEntropy pXY x₀ ≤ binEntropy2 (alg3MaxWeight pXY x₀) := by
    dsimp only [alg3MaxCondEntropy]; rw [dite_eq_left hprod_ne]
    refine Finset.max'_le _ _ _ fun v hv ↦ ?_
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨hf0, _⟩ := alg3PairWeight_bounds (Finset.mem_product.1 hab).1
      (Finset.mem_product.1 hab).2
    have hfab_le : alg3PairWeight pXY x₀ a b ≤ alg3MaxWeight pXY x₀ := by
      dsimp only [alg3MaxWeight]; rw [dite_eq_left hprod_ne]; exact Finset.le_max' _ _
        (Finset.mem_image_of_mem (fun p : Y × Y ↦ alg3PairWeight pXY x₀ p.1 p.2) hab)
    exact binEntropy2_monoOn ⟨hf0.le, hfab_le.trans hhalf⟩ ⟨hf0.le.trans hfab_le, hhalf⟩ hfab_le
  have hrem_nn : 0 ≤ 1 - ∑ y ∈ alg3EqualSet pXY x₀, pmfReal (jointSnd pXY) y := by
    have hle1 : ∑ y ∈ alg3EqualSet pXY x₀, pmfReal (jointSnd pXY) y ≤ 1 := by
      rw [← sum_pmfReal_eq_one (jointSnd pXY)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun _ _ _ ↦ pmfReal_nonneg _ _
    linarith
  exact (condEntropy2_publicYU_alg3Channel_le pXY x₀ hX hY hI).1.trans
    (mul_le_mul_of_nonneg_left hle hrem_nn)

/-- Perfect-privacy utility lower bound for `alg3Channel`:
$$(H(Y) - 1)^+ \le \left(H(Y) - \left(1 - \sum_{y \in \mathcal{B}} p_Y(y)\right)
\max_{(y_0, y_0') \in \mathcal{Y}_0 \times \mathcal{Y}_0'} H_b(f(y_0, y_0'))\right)^+
\le I(Y; U) \le g_0(X, Y).$$ -/
theorem alg3_mutualInfo2_ge [DecidableEq Y] (pXY : PMF (X × Y)) (x₀ : X)
    (hX : Fintype.card X = 2) (hY : ∀ y : Y, jointSnd pXY y ≠ 0) (hI : mutualInfo2 pXY ≠ 0) :
    posPart (entropy2 (jointSnd pXY) - 1) ≤
      posPart (entropy2 (jointSnd pXY) -
        (1 - ∑ y ∈ alg3EqualSet pXY x₀, pmfReal (jointSnd pXY) y) * alg3MaxCondEntropy pXY x₀) ∧
      posPart (entropy2 (jointSnd pXY) -
        (1 - ∑ y ∈ alg3EqualSet pXY x₀, pmfReal (jointSnd pXY) y) * alg3MaxCondEntropy pXY x₀) ≤
      mutualInfo2 (publicYU pXY (alg3Channel pXY x₀ hX hY hI)) ∧
      mutualInfo2 (publicYU pXY (alg3Channel pXY x₀ hX hY hI)) ≤ publicTradeoff pXY 0 := by
  let W := alg3Channel pXY x₀ hX hY hI
  obtain ⟨hce1, hce2⟩ := condEntropy2_publicYU_alg3Channel_le pXY x₀ hX hY hI
  have hI_eq : mutualInfo2 (publicYU pXY W) =
      entropy2 (jointSnd pXY) - condEntropy2 (publicYU pXY W) := by
    rw [mutualInfo2_eq_entropy_sub_condEntropy, jointFst_publicYU]
  refine ⟨posPart_le_posPart (by linarith), ?_,
    le_publicTradeoff (by rw [mutualInfo2_publicXU_alg3Channel])⟩
  rw [posPart_def]; exact max_le (mutualInfo2_nonneg _) (by linarith)

/-- Full-support distribution on `Fin 2 × Fin 3` with $f_{\max} = 5/8 > 1/2$ for which the
unrestricted upper bound $(1 - \sum_{y \in \mathcal{B}} p_Y(y)) H_b(f_{\max})$ is strictly smaller
than $H(Y \mid U)$. -/
theorem prop2_fMax_counterexample :
    ∃ (pXY : PMF (Fin 2 × Fin 3)) (hY : ∀ y : Fin 3, jointSnd pXY y ≠ 0)
      (hI : mutualInfo2 pXY ≠ 0),
      alg3MaxWeight pXY 0 = 5 / 8 ∧
      (1 - ∑ y ∈ alg3EqualSet pXY 0, pmfReal (jointSnd pXY) y) *
        binEntropy2 (alg3MaxWeight pXY 0) <
        condEntropy2 (publicYU pXY (alg3Channel pXY 0 rfl hY hI)) := by
  let tbl : Fin 2 → Fin 3 → ℝ := fun x y ↦
    match x, y with
    | 0, 0 => 1 / 7 | 1, 0 => 3 / 7
    | 0, 1 => 9 / 56 | 1, 1 => 3 / 56
    | 0, 2 => 11 / 56 | 1, 2 => 1 / 56
  obtain ⟨pXY, hpXY⟩ := pmf_ofFintype_real_eq (fun p : Fin 2 × Fin 3 ↦ tbl p.1 p.2)
    (fun ⟨x, y⟩ ↦ by fin_cases x <;> fin_cases y <;> norm_num [tbl])
    (by rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_three]
        norm_num [tbl])
  have hpY : ∀ y : Fin 3, pmfReal (jointSnd pXY) y = ![4 / 7, 3 / 14, 3 / 14] y := fun y ↦ by
    rw [pmfReal_jointSnd, Fin.sum_univ_two, hpXY, hpXY]; fin_cases y <;> norm_num [tbl]
  have hY : ∀ y : Fin 3, jointSnd pXY y ≠ 0 := fun y ↦ by
    rw [← pmfReal_pos_iff, hpY y]; fin_cases y <;> norm_num
  have hpX0 : pmfReal (jointFst pXY) 0 = 1 / 2 := by
    rw [pmfReal_jointFst, Fin.sum_univ_three, hpXY, hpXY, hpXY]; norm_num [tbl]
  have hI : mutualInfo2 pXY ≠ 0 := fun h0 ↦ by
    rw [mutualInfo2_eq_zero_iff] at h0
    have h00 := h0 0 0; rw [hpXY (0, 0), hpX0, hpY 0] at h00; norm_num [tbl] at h00
  have hc : ∀ y : Fin 3, condMatrixXY pXY 0 y = ![1 / 4, 3 / 4, 11 / 12] y := fun y ↦ by
    rw [condMatrixXY_apply, dite_eq_left (hY y), pmfReal_condPMF, hpXY (0, y), hpY y]
    fin_cases y <;> norm_num [tbl]
  have hB : alg3EqualSet pXY 0 = ∅ := by
    ext y; rw [mem_alg3EqualSet, hpX0, hc y]; fin_cases y <;> simp <;> norm_num
  have hbel : alg3BelowSet pXY 0 = {0} := by
    ext y; rw [mem_alg3BelowSet, hpX0, hc y]; fin_cases y <;> simp <;> norm_num
  have habv : alg3AboveSet pXY 0 = {1, 2} := by
    ext y; rw [mem_alg3AboveSet, hpX0, hc y]; fin_cases y <;> simp <;> norm_num
  have hf01 : alg3PairWeight pXY 0 0 1 = 1 / 2 := by
    unfold alg3PairWeight; rw [hc 0, hc 1, hpX0]; norm_num
  have hf02 : alg3PairWeight pXY 0 0 2 = 5 / 8 := by
    unfold alg3PairWeight; rw [hc 0, hc 2, hpX0]; norm_num
  have hfMax : alg3MaxWeight pXY 0 = 5 / 8 := by
    have hprod_ne : ((alg3BelowSet pXY 0) ×ˢ (alg3AboveSet pXY 0)).Nonempty :=
      ⟨(0, 1), by simp [hbel, habv]⟩
    dsimp only [alg3MaxWeight]; rw [dite_eq_left hprod_ne]
    refine le_antisymm (Finset.max'_le _ _ _ fun v hv ↦ ?_) (Finset.le_max' _ _
      (Finset.mem_image.2 ⟨(0, 2), Finset.mem_product.2 ⟨by simp [hbel], by simp [habv]⟩, hf02⟩))
    obtain ⟨⟨a, b⟩, hp, rfl⟩ := Finset.mem_image.1 hv
    rw [hbel, habv, Finset.mem_product, Finset.mem_singleton, Finset.mem_insert,
      Finset.mem_singleton] at hp
    rcases hp with ⟨rfl, rfl | rfl⟩ <;> [linarith; rw [hf02]]
  let hX2 : Fintype.card (Fin 2) = 2 := rfl
  refine ⟨pXY, hY, hI, hfMax, ?_⟩; rw [hB, Finset.sum_empty, sub_zero, one_mul, hfMax]
  let N := alg3Steps pXY 0
  have hstep_cases : ∀ k : Fin N, ∃ y₀' : Fin 3, (y₀' = 1 ∨ y₀' = 2) ∧
      alg3StepPair pXY 0 (alg3Level pXY 0 k.1) = some (0, y₀') := fun k ↦ by
    obtain ⟨⟨a, b⟩, hsome⟩ := Option.ne_none_iff_exists'.1 (alg3Steps_min pXY 0 k.2)
    obtain ⟨ha, _, hb, _, _⟩ := alg3StepPair_some_spec hsome
    rw [hbel, Finset.mem_singleton] at ha; rw [habv, Finset.mem_insert, Finset.mem_singleton] at hb
    subst ha; exact ⟨b, hb, hsome⟩
  let g : Fin N → Fin 3 := fun k ↦ (hstep_cases k).choose
  have hg_spec : ∀ k : Fin N, (g k = 1 ∨ g k = 2) ∧
      alg3StepPair pXY 0 (alg3Level pXY 0 k.1) = some (0, g k) :=
    fun k ↦ (hstep_cases k).choose_spec
  have hmarg : ∀ y : Fin 3, (∑ k : Fin N,
      alg3StepJoint pXY 0 (alg3Level pXY 0 k.1) y) = pmfReal (jointSnd pXY) y := fun y ↦ by
    rw [sum_alg3StepJoint_univ, hB, ite_eq_right (Finset.notMem_empty y)]
  have hj1 : ∀ k : Fin N, alg3StepJoint pXY 0 (alg3Level pXY 0 k.1) 1 =
      if g k = 1 then (1 / 2 : ℝ) * alg3StepMass pXY 0 (alg3Level pXY 0 k.1) else 0 := fun k ↦ by
    dsimp only [alg3StepJoint, alg3StepMass]; rw [(hg_spec k).2]; dsimp only
    rcases (hg_spec k).1 with hgk | hgk <;> rw [hgk] <;> dsimp
    rw [hf01]; ring
  have hj2 : ∀ k : Fin N, alg3StepJoint pXY 0 (alg3Level pXY 0 k.1) 2 =
      if g k = 2 then (3 / 8 : ℝ) * alg3StepMass pXY 0 (alg3Level pXY 0 k.1) else 0 := fun k ↦ by
    dsimp only [alg3StepJoint, alg3StepMass]; rw [(hg_spec k).2]; dsimp only
    rcases (hg_spec k).1 with hgk | hgk <;> rw [hgk] <;> dsimp
    rw [hf02]; ring
  have hm1 : (∑ k : Fin N, if g k = 1 then (1 / 2 : ℝ) *
      alg3StepMass pXY 0 (alg3Level pXY 0 k.1) else 0) = 3 / 14 := by
    simpa [hj1, hpY 1] using hmarg 1
  have hm2 : (∑ k : Fin N, if g k = 2 then (3 / 8 : ℝ) *
      alg3StepMass pXY 0 (alg3Level pXY 0 k.1) else 0) = 3 / 14 := by
    simpa [hj2, hpY 2] using hmarg 2
  have hce_val : condEntropy2 (publicYU pXY (alg3Channel pXY 0 hX2 hY hI)) =
      3 / 7 + (4 / 7) * binEntropy2 (5 / 8) := by
    rw [condEntropy2_publicYU_alg3Channel_eq]
    have hterm : ∀ k : Fin N, alg3StepMass pXY 0 (alg3Level pXY 0 k.1) *
        alg3StepEntropy pXY 0 (alg3Level pXY 0 k.1) =
        (if g k = 1 then (1 / 2 : ℝ) * alg3StepMass pXY 0 (alg3Level pXY 0 k.1) else 0) * 2 +
        (if g k = 2 then (3 / 8 : ℝ) * alg3StepMass pXY 0 (alg3Level pXY 0 k.1) else 0) *
          (8 / 3 * binEntropy2 (5 / 8)) := fun k ↦ by
      dsimp only [alg3StepEntropy]; rw [(hg_spec k).2]
      rcases (hg_spec k).1 with hgk | hgk
      · rw [hgk, ite_eq_left rfl, ite_eq_right (by decide : (1 : Fin 3) ≠ 2)]; dsimp only
        rw [hf01, show (1 / 2 : ℝ) = 2⁻¹ by norm_num, binEntropy2_half]; ring
      · rw [hgk, ite_eq_right (by decide : (2 : Fin 3) ≠ 1), ite_eq_left rfl]; dsimp only
        rw [hf02]; ring
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.sum_mul, hm1, hm2]; ring
  have hlt_one : binEntropy2 (5 / 8) < 1 := binEntropy2_lt_one_iff.2 (by norm_num)
  linarith

/-- Explicit step-by-step evaluation of `alg3Channel` when $\mathcal{B} = \emptyset$ and each
iteration selects a strictly unique active minimizer $(y_0(k), y_0'(k))$ on $\mathcal{Y}_0$ and
$\mathcal{Y}_0'$. -/
lemma alg3Channel_eq_of_steps [DecidableEq Y] {pXY : PMF (X × Y)} {x₀ : X}
    (hX : Fintype.card X = 2) (hY : ∀ y : Y, jointSnd pXY y ≠ 0) (hI : mutualInfo2 pXY ≠ 0)
    (hB : alg3EqualSet pXY x₀ = ∅) {N : ℕ} (a : Fin (N + 1) → Y → ℝ)
    (y₀ y₀' : Fin N → Y)
    (ha0 : ∀ y, a 0 y = pmfReal (jointSnd pXY) y)
    (hbel : ∀ k : Fin N, y₀ k ∈ alg3BelowSet pXY x₀ ∧ 0 < a k.castSucc (y₀ k) ∧
      ∀ y ∈ alg3BelowSet pXY x₀, 0 < a k.castSucc y → y ≠ y₀ k →
        condMatrixXY pXY x₀ (y₀ k) < condMatrixXY pXY x₀ y)
    (habv : ∀ k : Fin N, y₀' k ∈ alg3AboveSet pXY x₀ ∧ 0 < a k.castSucc (y₀' k) ∧
      ∀ y ∈ alg3AboveSet pXY x₀, 0 < a k.castSucc y → y ≠ y₀' k →
        condMatrixXY pXY x₀ (y₀' k) < condMatrixXY pXY x₀ y)
    (hstep : ∀ (k : Fin N) (y : Y),
      let f := alg3PairWeight pXY x₀ (y₀ k) (y₀' k)
      let c := min (a k.castSucc (y₀ k) / f) (a k.castSucc (y₀' k) / (1 - f))
      a k.succ y = a k.castSucc y -
        if y = y₀ k then c * f else if y = y₀' k then c * (1 - f) else 0)
    (haN : ∀ y, a (Fin.last N) y ≤ 0) :
    alg3Steps pXY x₀ = N ∧
      ∀ (y : Y) (u : Fin (Fintype.card Y - 1)),
        pmfReal (alg3Channel pXY x₀ hX hY hI y) u =
          if hk : u.1 < N then
            (a (⟨u.1, hk⟩ : Fin N).castSucc y - a (⟨u.1, hk⟩ : Fin N).succ y) /
              pmfReal (jointSnd pXY) y
          else 0 := by
  have hpair_a : ∀ k : Fin N, alg3StepPair pXY x₀ (a k.castSucc) = some (y₀ k, y₀' k) := fun k ↦ by
    have hy0_m : y₀ k ∈ alg3ActiveBelow pXY x₀ (a k.castSucc) :=
      Finset.mem_filter.2 ⟨(hbel k).1, (hbel k).2.1⟩
    have hy0'_m : y₀' k ∈ alg3ActiveAbove pXY x₀ (a k.castSucc) :=
      Finset.mem_filter.2 ⟨(habv k).1, (habv k).2.1⟩
    have hact : (alg3ActiveBelow pXY x₀ (a k.castSucc)).Nonempty ∧
        (alg3ActiveAbove pXY x₀ (a k.castSucc)).Nonempty := ⟨⟨y₀ k, hy0_m⟩, ⟨y₀' k, hy0'_m⟩⟩
    dsimp only [alg3StepPair]; rw [dite_eq_left hact]
    congr 1; apply Prod.ext
    · obtain ⟨hz_m, hz_min⟩ :=
        ((alg3ActiveBelow pXY x₀ (a k.castSucc)).exists_min_image (condMatrixXY pXY x₀)
          hact.1).choose_spec
      by_contra hne
      exact not_lt_of_ge (hz_min (y₀ k) hy0_m)
        ((hbel k).2.2 _ (Finset.mem_filter.1 hz_m).1 (Finset.mem_filter.1 hz_m).2 hne)
    · obtain ⟨hz_m, hz_min⟩ :=
        ((alg3ActiveAbove pXY x₀ (a k.castSucc)).exists_min_image (condMatrixXY pXY x₀)
          hact.2).choose_spec
      by_contra hne
      exact not_lt_of_ge (hz_min (y₀' k) hy0'_m)
        ((habv k).2.2 _ (Finset.mem_filter.1 hz_m).1 (Finset.mem_filter.1 hz_m).2 hne)
  have hjoint_a : ∀ (k : Fin N) (y : Y),
      alg3StepJoint pXY x₀ (a k.castSucc) y = a k.castSucc y - a k.succ y := fun k y ↦ by
    dsimp only [alg3StepJoint]; rw [hpair_a k]; dsimp only
    linarith [hstep k y]
  have hlvl : ∀ (i : ℕ) (hi : i ≤ N), alg3Level pXY x₀ i = a ⟨i, Nat.lt_succ_of_le hi⟩ := fun i ↦ by
    induction i with
    | zero =>
      intro _; ext y; dsimp only [alg3Level]
      rw [hB, ite_eq_right (Finset.notMem_empty y), ← ha0 y]; rfl
    | succ i ih =>
      intro hi; ext y; let k : Fin N := ⟨i, hi⟩
      rw [alg3Level.eq_2, ih (Nat.le_of_succ_le hi)]
      change a k.castSucc y - alg3StepJoint pXY x₀ (a k.castSucc) y = a k.succ y
      rw [hjoint_a k y]; ring
  have hnone_N : alg3StepPair pXY x₀ (alg3Level pXY x₀ N) = none := by
    rw [hlvl N le_rfl]; dsimp only [alg3StepPair]; split_ifs with hact
    · obtain ⟨y, hy⟩ := hact.1
      exact absurd (Finset.mem_filter.1 hy).2 (not_lt_of_ge (haN y))
    · rfl
  have hN_eq : alg3Steps pXY x₀ = N := (Nat.find_eq_iff _).2 ⟨hnone_N, fun i hi ↦ by
    let k : Fin N := ⟨i, hi⟩
    rw [hlvl i (Nat.le_of_lt hi)]
    change alg3StepPair pXY x₀ (a k.castSucc) ≠ none
    simp [hpair_a k]⟩
  refine ⟨hN_eq, fun y u ↦ ?_⟩
  let hBN := (alg3Steps_bounds hX hY hI x₀).2.2
  have hW₀ : ∀ s, pmfReal (alg3ActiveChannel pXY x₀ hY y) s = alg3ActiveWeight pXY x₀ y s :=
    fun s ↦ by rw [pmfReal_def, alg3ActiveChannel, PMF.ofFintype_apply,
      ENNReal.toReal_ofReal (alg3ActiveWeight_nonneg pXY x₀ y s)]
  have hB0 : (alg3EqualSet pXY x₀).card = 0 := by simp [hB]
  by_cases hk : u.1 < N
  · rw [dite_eq_left hk]
    let k' : Fin (alg3Steps pXY x₀) := ⟨u.1, hN_eq.symm ▸ hk⟩
    have hemb : alg3Embed pXY x₀ hBN (Sum.inr k') = u :=
      Fin.ext (by dsimp only [alg3Embed, k']; omega)
    change pmfReal ((alg3ActiveChannel pXY x₀ hY y).map (alg3Embed pXY x₀ hBN)) u = _
    nth_rw 1 [← hemb]
    rw [pmfReal_map_inj _ (alg3Embed_injective pXY x₀ hBN), hW₀]
    dsimp only [alg3ActiveWeight, k']
    rw [hlvl u.1 (Nat.le_of_lt hk)]
    change alg3StepJoint pXY x₀ (a (⟨u.1, hk⟩ : Fin N).castSucc) y / pmfReal (jointSnd pXY) y = _
    rw [hjoint_a ⟨u.1, hk⟩ y]
  · rw [dite_eq_right hk]
    change pmfReal ((alg3ActiveChannel pXY x₀ hY y).map (alg3Embed pXY x₀ hBN)) u = 0
    refine pmfReal_map_not_mem _ fun ⟨s, hs⟩ ↦ ?_
    rcases s with b | k'
    · exact Finset.notMem_empty b.1 (hB ▸ b.2)
    · have hval : (alg3EqualSet pXY x₀).card + k'.1 = u.1 := Fin.mk.inj hs
      exact hk (by omega)

/-- Conditional-entropy evaluation of `alg3Channel` for ternary public alphabets
($|\mathcal{Y}| = 3$) when $\mathcal{B} = \{y_1\}$ has cardinality $1$. -/
lemma condEntropy2_alg3Channel_of_card_three_eq_one [DecidableEq Y]
    (hX : Fintype.card X = 2) (hY_card : Fintype.card Y = 3)
    {pXY : PMF (X × Y)} (hY : ∀ y : Y, jointSnd pXY y ≠ 0) (hI : mutualInfo2 pXY ≠ 0)
    (x₀ : X) {y₁ : Y} (hB : alg3EqualSet pXY x₀ = {y₁}) :
    ∃ y₃ y₂ : Y, y₁ ≠ y₃ ∧ y₁ ≠ y₂ ∧ y₃ ≠ y₂ ∧
      y₃ ∈ alg3BelowSet pXY x₀ ∧ y₂ ∈ alg3AboveSet pXY x₀ ∧
      condEntropy2 (publicYU pXY (alg3Channel pXY x₀ hX hY hI)) =
        (1 - pmfReal (jointSnd pXY) y₁) * binEntropy2 (alg3PairWeight pXY x₀ y₃ y₂) := by
  have hd1 : Disjoint (alg3EqualSet pXY x₀) (alg3BelowSet pXY x₀) :=
    Finset.disjoint_filter.2 fun y _ h1 h2 ↦ by linarith
  have hd2 : Disjoint (alg3EqualSet pXY x₀ ∪ alg3BelowSet pXY x₀) (alg3AboveSet pXY x₀) :=
    Finset.disjoint_left.2 fun y hy h3 ↦ by
      simp only [Finset.mem_union, mem_alg3EqualSet, mem_alg3BelowSet] at hy
      rw [mem_alg3AboveSet] at h3; rcases hy with h | h <;> linarith
  have huniv : alg3EqualSet pXY x₀ ∪ alg3BelowSet pXY x₀ ∪ alg3AboveSet pXY x₀ = Finset.univ :=
    Finset.eq_univ_iff_forall.2 fun y ↦ by
      simp only [Finset.mem_union, mem_alg3EqualSet, mem_alg3BelowSet, mem_alg3AboveSet]
      rcases lt_trichotomy (condMatrixXY pXY x₀ y) (pmfReal (jointFst pXY) x₀) with h | h | h <;>
        tauto
  obtain ⟨⟨yb, hyb⟩, ⟨ya, hya⟩⟩ := alg3_sides_nonempty hX hY hI x₀
  have hsum_card :
      (alg3EqualSet pXY x₀).card + (alg3BelowSet pXY x₀).card + (alg3AboveSet pXY x₀).card = 3 := by
    rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2, huniv,
      Finset.card_univ, hY_card]
  have hB1 : (alg3EqualSet pXY x₀).card = 1 := by simp [hB]
  have := Finset.card_pos.2 ⟨yb, hyb⟩
  have := Finset.card_pos.2 ⟨ya, hya⟩
  obtain ⟨y₃, hy₃⟩ := Finset.card_eq_one.1 (show (alg3BelowSet pXY x₀).card = 1 by omega)
  obtain ⟨y₂, hy₂⟩ := Finset.card_eq_one.1 (show (alg3AboveSet pXY x₀).card = 1 by omega)
  have hy₁m : y₁ ∈ alg3EqualSet pXY x₀ := by simp [hB]
  have hy₃m : y₃ ∈ alg3BelowSet pXY x₀ := by simp [hy₃]
  have hy₂m : y₂ ∈ alg3AboveSet pXY x₀ := by simp [hy₂]
  refine ⟨y₃, y₂, fun h ↦ Finset.disjoint_left.1 hd1 hy₁m (h ▸ hy₃m),
    fun h ↦ Finset.disjoint_left.1 hd2 (Finset.mem_union_left _ hy₁m) (h ▸ hy₂m),
    fun h ↦ Finset.disjoint_left.1 hd2 (Finset.mem_union_right _ hy₃m) (h ▸ hy₂m), hy₃m, hy₂m, ?_⟩
  rw [condEntropy2_publicYU_alg3Channel_eq]
  have hent_k : ∀ k : Fin (alg3Steps pXY x₀),
      alg3StepEntropy pXY x₀ (alg3Level pXY x₀ k.1) =
        binEntropy2 (alg3PairWeight pXY x₀ y₃ y₂) := fun k ↦ by
    obtain ⟨⟨a, b⟩, hsome⟩ := Option.ne_none_iff_exists'.1 (alg3Steps_min pXY x₀ k.2)
    obtain ⟨ha, _, hb, _, _⟩ := alg3StepPair_some_spec hsome
    rw [hy₃, Finset.mem_singleton] at ha; rw [hy₂, Finset.mem_singleton] at hb
    rw [ha, hb] at hsome; dsimp only [alg3StepEntropy]; rw [hsome]
  simp_rw [hent_k, ← Finset.sum_mul, sum_alg3StepMass, hB, Finset.sum_singleton]

/-- Conditional-entropy evaluation of `alg3Channel` when $\mathcal{B} = \emptyset$,
$\mathcal{Y}_0 = \{y_2, y_3\}$ ($y_2 \ne y_3$), and $\mathcal{Y}_0' = \{y_1\}$. -/
lemma condEntropy2_alg3Channel_of_empty_singleton_above [DecidableEq Y]
    (hX : Fintype.card X = 2) {pXY : PMF (X × Y)}
    (hY : ∀ y : Y, jointSnd pXY y ≠ 0) (hI : mutualInfo2 pXY ≠ 0) (x₀ : X)
    (hBe : alg3EqualSet pXY x₀ = ∅) {y₁ y₂ y₃ : Y} (hy23 : y₂ ≠ y₃)
    (hbel : alg3BelowSet pXY x₀ = {y₂, y₃}) (habv : alg3AboveSet pXY x₀ = {y₁}) :
    condEntropy2 (publicYU pXY (alg3Channel pXY x₀ hX hY hI)) =
      (pmfReal (jointSnd pXY) y₂ / alg3PairWeight pXY x₀ y₂ y₁) *
        binEntropy2 (alg3PairWeight pXY x₀ y₂ y₁) +
      (pmfReal (jointSnd pXY) y₃ / alg3PairWeight pXY x₀ y₃ y₁) *
        binEntropy2 (alg3PairWeight pXY x₀ y₃ y₁) := by
  have hy₂m : y₂ ∈ alg3BelowSet pXY x₀ := hbel.symm ▸ Finset.mem_insert_self y₂ {y₃}
  have hy₃m : y₃ ∈ alg3BelowSet pXY x₀ :=
    hbel.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y₃)
  have hy₁m : y₁ ∈ alg3AboveSet pXY x₀ := habv.symm ▸ Finset.mem_singleton_self y₁
  have hy12 : y₁ ≠ y₂ := fun h ↦ by
    rw [mem_alg3BelowSet] at hy₂m; rw [mem_alg3AboveSet] at hy₁m; linarith [h ▸ hy₁m]
  have hy13 : y₁ ≠ y₃ := fun h ↦ by
    rw [mem_alg3BelowSet] at hy₃m; rw [mem_alg3AboveSet] at hy₁m; linarith [h ▸ hy₁m]
  obtain ⟨hf₂0, _⟩ := alg3PairWeight_bounds hy₂m hy₁m
  obtain ⟨hf₃0, _⟩ := alg3PairWeight_bounds hy₃m hy₁m
  let f₂ := alg3PairWeight pXY x₀ y₂ y₁; let f₃ := alg3PairWeight pXY x₀ y₃ y₁
  have hmarg : ∀ y : Y,
      (∑ k : Fin (alg3Steps pXY x₀), alg3StepJoint pXY x₀ (alg3Level pXY x₀ k.1) y) =
        pmfReal (jointSnd pXY) y := fun y ↦ by
    rw [sum_alg3StepJoint_univ, ite_eq_right (show y ∉ alg3EqualSet pXY x₀ by simp [hBe])]
  rw [condEntropy2_publicYU_alg3Channel_eq]
  have hterm : ∀ k : Fin (alg3Steps pXY x₀), alg3StepMass pXY x₀ (alg3Level pXY x₀ k.1) *
      alg3StepEntropy pXY x₀ (alg3Level pXY x₀ k.1) =
      (alg3StepJoint pXY x₀ (alg3Level pXY x₀ k.1) y₂ / f₂) * binEntropy2 f₂ +
      (alg3StepJoint pXY x₀ (alg3Level pXY x₀ k.1) y₃ / f₃) * binEntropy2 f₃ := fun k ↦ by
    obtain ⟨⟨a, b⟩, hsome⟩ := Option.ne_none_iff_exists'.1 (alg3Steps_min pXY x₀ k.2)
    obtain ⟨ha, _, hb, _, _⟩ := alg3StepPair_some_spec hsome
    rw [habv, Finset.mem_singleton] at hb; rw [hb] at hsome
    rw [hbel, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with ha' | ha' <;> rw [ha'] at hsome
    · simp only [alg3StepJoint, alg3StepMass, alg3StepEntropy, hsome, hy23.symm, hy13.symm,
        ↓reduceIte, f₂, mul_div_cancel_right₀ _ hf₂0.ne', zero_div, zero_mul, add_zero]
    · simp only [alg3StepJoint, alg3StepMass, alg3StepEntropy, hsome, hy23, hy12.symm,
        ↓reduceIte, f₃, mul_div_cancel_right₀ _ hf₃0.ne', zero_div, zero_mul, zero_add]
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.sum_mul, ← Finset.sum_div, ← Finset.sum_div, hmarg y₂, hmarg y₃]

/-- Conditional-entropy evaluation of `alg3Channel` when $\mathcal{B} = \emptyset$,
$\mathcal{Y}_0 = \{y_1\}$, and $\mathcal{Y}_0' = \{y_2, y_3\}$ ($y_2 \ne y_3$). -/
lemma condEntropy2_alg3Channel_of_empty_singleton_below [DecidableEq Y]
    (hX : Fintype.card X = 2) {pXY : PMF (X × Y)}
    (hY : ∀ y : Y, jointSnd pXY y ≠ 0) (hI : mutualInfo2 pXY ≠ 0) (x₀ : X)
    (hBe : alg3EqualSet pXY x₀ = ∅) {y₁ y₂ y₃ : Y} (hy23 : y₂ ≠ y₃)
    (hbel : alg3BelowSet pXY x₀ = {y₁}) (habv : alg3AboveSet pXY x₀ = {y₂, y₃}) :
    condEntropy2 (publicYU pXY (alg3Channel pXY x₀ hX hY hI)) =
      (pmfReal (jointSnd pXY) y₂ / (1 - alg3PairWeight pXY x₀ y₁ y₂)) *
        binEntropy2 (alg3PairWeight pXY x₀ y₁ y₂) +
      (pmfReal (jointSnd pXY) y₃ / (1 - alg3PairWeight pXY x₀ y₁ y₃)) *
        binEntropy2 (alg3PairWeight pXY x₀ y₁ y₃) := by
  have hy₁m : y₁ ∈ alg3BelowSet pXY x₀ := hbel.symm ▸ Finset.mem_singleton_self y₁
  have hy₂m : y₂ ∈ alg3AboveSet pXY x₀ := habv.symm ▸ Finset.mem_insert_self y₂ {y₃}
  have hy₃m : y₃ ∈ alg3AboveSet pXY x₀ :=
    habv.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y₃)
  have hy12 : y₁ ≠ y₂ := fun h ↦ by
    rw [mem_alg3BelowSet] at hy₁m; rw [mem_alg3AboveSet] at hy₂m; linarith [h ▸ hy₁m]
  have hy13 : y₁ ≠ y₃ := fun h ↦ by
    rw [mem_alg3BelowSet] at hy₁m; rw [mem_alg3AboveSet] at hy₃m; linarith [h ▸ hy₁m]
  obtain ⟨_, hf₂1⟩ := alg3PairWeight_bounds hy₁m hy₂m
  obtain ⟨_, hf₃1⟩ := alg3PairWeight_bounds hy₁m hy₃m
  let f₂ := alg3PairWeight pXY x₀ y₁ y₂; let f₃ := alg3PairWeight pXY x₀ y₁ y₃
  have hg₂ : 0 < 1 - f₂ := sub_pos.mpr hf₂1; have hg₃ : 0 < 1 - f₃ := sub_pos.mpr hf₃1
  have hmarg : ∀ y : Y,
      (∑ k : Fin (alg3Steps pXY x₀), alg3StepJoint pXY x₀ (alg3Level pXY x₀ k.1) y) =
        pmfReal (jointSnd pXY) y := fun y ↦ by
    rw [sum_alg3StepJoint_univ, ite_eq_right (show y ∉ alg3EqualSet pXY x₀ by simp [hBe])]
  rw [condEntropy2_publicYU_alg3Channel_eq]
  have hterm : ∀ k : Fin (alg3Steps pXY x₀), alg3StepMass pXY x₀ (alg3Level pXY x₀ k.1) *
      alg3StepEntropy pXY x₀ (alg3Level pXY x₀ k.1) =
      (alg3StepJoint pXY x₀ (alg3Level pXY x₀ k.1) y₂ / (1 - f₂)) * binEntropy2 f₂ +
      (alg3StepJoint pXY x₀ (alg3Level pXY x₀ k.1) y₃ / (1 - f₃)) * binEntropy2 f₃ := fun k ↦ by
    obtain ⟨⟨a, b⟩, hsome⟩ := Option.ne_none_iff_exists'.1 (alg3Steps_min pXY x₀ k.2)
    obtain ⟨ha, _, hb, _, _⟩ := alg3StepPair_some_spec hsome
    rw [hbel, Finset.mem_singleton] at ha; rw [ha] at hsome
    rw [habv, Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with hb' | hb' <;> rw [hb'] at hsome
    · simp only [alg3StepJoint, alg3StepMass, alg3StepEntropy, hsome, hy12.symm, hy13.symm,
        hy23.symm, ↓reduceIte, f₂, mul_div_cancel_right₀ _ hg₂.ne', zero_div, zero_mul, add_zero]
    · simp only [alg3StepJoint, alg3StepMass, alg3StepEntropy, hsome, hy12.symm, hy13.symm,
        hy23, ↓reduceIte, f₃, mul_div_cancel_right₀ _ hg₃.ne', zero_div, zero_mul, zero_add]
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.sum_mul, ← Finset.sum_div, ← Finset.sum_div, hmarg y₂, hmarg y₃]

end Algorithm3AndProp2

end Papers.arxiv_2301_11754

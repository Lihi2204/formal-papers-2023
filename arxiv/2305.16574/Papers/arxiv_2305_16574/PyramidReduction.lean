module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulio Camillo, Víctor H. Cervantes,
   "Measures of contextuality in cyclic systems and the negative probabilities measure CNT3",
   arXiv:2305.16574 (v1), https://arxiv.org/abs/2305.16574v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_16574.CycleParity

/-!
# Pyramid Decomposition and Linear Programming Reductions in Section 2

Geometric decomposition of the quasi-coupling pyramid $\mathcal{Q}_n = \mathcal{Q}_U \cap
\mathcal{Q}_{U'}$, active affine hyperplane $\mathcal{H}_v$, linear programming reductions
`lp:y_to_z_full` and `lp:y_to_z_short` (including the guarded formulation enforcing
$\mathbf{w}^* - \mathbf{x} \ge \mathbf{0}$), and Section 2 errata counterexamples (Eq. (27),
Eq. (29), and Eqs. (30)–(31)) for Section 2 of Giulio Camillo and Víctor H. Cervantes,
*"Measures of contextuality in cyclic systems and the negative probabilities measure CNT3"*
(`arXiv:2305.16574v1`, `main.tex`) under standard Lean axioms.

## Main declarations

- **Geometric setup**: `activeRowSet`, `mem_activeRowSet`, `card_activeRowSet`,
  `activeJointRow`, `activeJointRows`, `card_activeJointRows`, `shiftedProbVec`,
  `pyramidActiveHalfspaces`, `pyramidInactiveHalfspaces`, `pyramidInactiveHalfspacesLiteral`,
  `quasiCouplingPyramid_eq_inter`, `quasiCouplingPyramid_eq_inter_literal`,
  `activeAffineHyperplane`, `mem_activeAffineHyperplane`, `mem_activeAffineHyperplane_location`,
  `cnt3_le_one`.
- **LP reductions (`lp:y_to_z_full`, `lp:y_to_z_short`)**: `IsYToZFullFeasible`,
  `IsYToZShortFeasible`, `IsYToZGuardedFeasible`, `isYToZFullFeasible_iff_short`,
  `isYToZGuardedFeasible_iff_cntfFeasible_le`.
- **Section 2 errata checks**: `literalHv`, `not_isCNT3QuasiCoupling_of_mem_literalHv`,
  `add_unit_mem_literalHv`, `exists_literalHv_of_single_neg_quasiCoupling`,
  `card_badEdges_eq_of_nonneg_shiftedProbVec`,
  `no_nonneg_activeAffineHyperplane_of_card_badEdges_ne`, `exists_y_to_z_unguarded_gap_witness`.

## Source correspondence

- Section 2 (`\label{lem:single_neg}`, `main.tex:701-917`).

## Formalization Notes

- **Eq. (27) (`main.tex:730-743`)**: subtracting $\mathbf{e}_v$ inside $\mathcal{H}_v$ forces
  $\mathbf{1}^\top \mathbf{x} = 2 + \tfrac{1}{2}\mathrm{CNT}_3$, so
  $\mathbf{x} - \tfrac{1}{2}\mathrm{CNT}_3 \mathbf{e}_v$ sums to $2 \ne 1$
  (`not_isCNT3QuasiCoupling_of_mem_literalHv`, `exists_literalHv_of_single_neg_quasiCoupling`);
  moreover arbitrary $v \in V$ fails nonnegative feasibility unless `v` has $2n - 1$ bad edges
  (`card_badEdges_eq_of_nonneg_shiftedProbVec`,
  `no_nonneg_activeAffineHyperplane_of_card_badEdges_ne`). Later Eq. `main.tex:813` uses the
  intended unshifted hyperplane (`activeAffineHyperplane`).
- **Eq. (29) (`main.tex:798-815`)**: including $\mathbf{1}^\top \mathbf{x} \le 1$ in
  $\mathcal{Q}_{U'}$ violates $\mathbf{w}^* \in \mathcal{Q}_{U'}$ for contextual systems
  (`mem_activeAffineHyperplane_location`); dropping that redundant constraint preserves
  $\mathcal{Q}_n = \mathcal{Q}_U \cap \mathcal{Q}_{U'}$ (`quasiCouplingPyramid_eq_inter`) and
  restores $\mathbf{w}^* \in \mathcal{Q}_{U'}$.
- **Eqs. (30)–(31) (`main.tex:818-914`)**: omitting $\mathbf{w}^* - \mathbf{x} \ge \mathbf{0}$
  allows fractional solutions for every contextual rank $n \ge 3$ with
  $\mathbf{1}^\top \mathbf{x} = \tfrac{3}{4}\mathrm{CNT}_3 < \mathrm{CNT}_3 = -2\mathbf{y}^*_v$
  and negative $\mathbf{w}^* - \mathbf{x}$ (`exists_y_to_z_unguarded_gap_witness`); guarding by
  $\mathbf{x} \le \mathbf{w}^*$ (`IsYToZGuardedFeasible`) restores optimality and produces a
  $(2n - 1)$-sparse $\mathbf{x}^*$ satisfying $\mathbf{M}_w \mathbf{x}^* \ge \mathbf{M}_w
  \mathbf{w}^* - \mathbf{p}^*_w$.
-/

public section

namespace Papers.arxiv_2305_16574

open scoped BigOperators Matrix

section Section2Geometry

/-- Set `U` of rows `r : FullRow n` where `r.holds v` (equivalently `M_{(.), r, v} = 1`). -/
def activeRowSet {n : ℕ} [NeZero n] (v : CyclicState n) : Finset (FullRow n) :=
  Finset.univ.filter fun r ↦ r.holds v

/-- Membership characterization for `activeRowSet v`. -/
@[simp]
lemma mem_activeRowSet {n : ℕ} [NeZero n] {v : CyclicState n} {r : FullRow n} :
    r ∈ activeRowSet v ↔ r.holds v := by
  simp [activeRowSet]

private def activeRowFun {n : ℕ} (v : CyclicState n) :
    ((ZMod n × Bool) ⊕ ZMod n ⊕ ZMod n) → FullRow n
  | Sum.inl (i, side) => FullRow.margin i side (v (i, side))
  | Sum.inr (Sum.inl i) => FullRow.bunch i (v (i, false)) (v (i, true))
  | Sum.inr (Sum.inr i) => FullRow.conn i (v (i, false)) (v (i - 1, true))

private lemma activeRowFun_injective {n : ℕ} (v : CyclicState n) :
    Function.Injective (activeRowFun v) := by
  rintro (⟨i₁, s₁⟩ | i₁ | i₁) (⟨i₂, s₂⟩ | i₂ | i₂) h <;>
    simp only [activeRowFun] at h <;> cases h <;> rfl

/-- The active row set `U` for any state `v : CyclicState n` has cardinality `4 * n`. -/
theorem card_activeRowSet {n : ℕ} [NeZero n] (v : CyclicState n) :
    (activeRowSet v).card = 4 * n := by
  let emb : ((ZMod n × Bool) ⊕ ZMod n ⊕ ZMod n) ↪ FullRow n :=
    ⟨activeRowFun v, activeRowFun_injective v⟩
  have himg : Finset.univ.map emb = activeRowSet v := by
    ext r
    simp only [Finset.mem_map, Finset.mem_univ, true_and, mem_activeRowSet]
    constructor
    · rintro ⟨⟨i, s⟩ | i | i, rfl⟩
      · exact (FullRow.holds_margin _ _ _ _).mpr rfl
      · exact (FullRow.holds_bunch _ _ _ _).mpr ⟨rfl, rfl⟩
      · exact (FullRow.holds_conn _ _ _ _).mpr ⟨rfl, rfl⟩
    · intro hr
      cases r with
      | margin i side val =>
        rw [FullRow.holds_margin] at hr
        exact ⟨Sum.inl (i, side), by simp [emb, activeRowFun, hr]⟩
      | bunch i a b =>
        rw [FullRow.holds_bunch] at hr
        exact ⟨Sum.inr (Sum.inl i), by simp [emb, activeRowFun, hr.1, hr.2]⟩
      | conn i a b =>
        rw [FullRow.holds_conn] at hr
        exact ⟨Sum.inr (Sum.inr i), by simp [emb, activeRowFun, hr.1, hr.2]⟩
  rw [← himg, Finset.card_map, Finset.card_univ, Fintype.card_sum, Fintype.card_sum,
    Fintype.card_prod, Fintype.card_bool, ZMod.card]
  ring

/-- Index `Bool × ZMod n` into the `2n` active joint (bunch and connection) rows of `v`. -/
def activeJointRow {n : ℕ} (v : CyclicState n) (p : Bool × ZMod n) : FullRow n :=
  if p.1 then FullRow.conn p.2 (v (p.2, false)) (v (p.2 - 1, true))
  else FullRow.bunch p.2 (v (p.2, false)) (v (p.2, true))

lemma activeJointRow_def {n : ℕ} (v : CyclicState n) (p : Bool × ZMod n) :
    activeJointRow v p =
      if p.1 then FullRow.conn p.2 (v (p.2, false)) (v (p.2 - 1, true))
      else FullRow.bunch p.2 (v (p.2, false)) (v (p.2, true)) := by
  rfl

/-- Injectivity of `activeJointRow v`. -/
theorem activeJointRow_injective {n : ℕ} (v : CyclicState n) :
    Function.Injective (activeJointRow v) := by
  rintro ⟨_ | _, i₁⟩ ⟨_ | _, i₂⟩ h <;> simp only [activeJointRow_def] at h <;> cases h <;> rfl

/-- Every active joint row holds at state `v`. -/
@[simp]
lemma activeJointRow_holds {n : ℕ} (v : CyclicState n) (p : Bool × ZMod n) :
    (activeJointRow v p).holds v := by
  rcases p with ⟨_ | _, i⟩ <;> simp [activeJointRow_def]

/-- The `2n`-element set of active bunch and connection rows indexing `M_w`. -/
def activeJointRows {n : ℕ} [NeZero n] (v : CyclicState n) : Finset (FullRow n) :=
  Finset.univ.image (activeJointRow v)

lemma activeJointRows_def {n : ℕ} [NeZero n] (v : CyclicState n) :
    activeJointRows v = Finset.univ.image (activeJointRow v) := by
  rfl

/-- Membership characterization for `activeJointRows v`. -/
@[simp]
lemma mem_activeJointRows {n : ℕ} [NeZero n] {v : CyclicState n} {r : FullRow n} :
    r ∈ activeJointRows v ↔ ∃ p : Bool × ZMod n, activeJointRow v p = r := by
  simp [activeJointRows_def]

/-- Every row in `activeJointRows v` belongs to `activeRowSet v`. -/
theorem activeJointRows_subset_activeRowSet {n : ℕ} [NeZero n] (v : CyclicState n) :
    activeJointRows v ⊆ activeRowSet v := by
  intro r hr
  rw [mem_activeJointRows] at hr
  obtain ⟨p, rfl⟩ := hr
  exact mem_activeRowSet.mpr (activeJointRow_holds v p)

/-- The active joint row set `U_w` has cardinality `2 * n`. -/
theorem card_activeJointRows {n : ℕ} [NeZero n] (v : CyclicState n) :
    (activeJointRows v).card = 2 * n := by
  rw [activeJointRows, Finset.card_image_of_injective _ (activeJointRow_injective v),
    Finset.card_univ, Fintype.card_prod, Fintype.card_bool, ZMod.card]

/-- Shifted probability vector `\mathbf{q}^*_{(.)}` adding `\frac{1}{2}\mathrm{CNT}_3` to every
row `r ∈ activeRowSet v`. -/
noncomputable def shiftedProbVec {n : ℕ} [NeZero n] (R : CyclicSystem n) (v : CyclicState n)
    (r : FullRow n) : ℝ :=
  R.fullProbVec r + if r.holds v then cnt3 R / 2 else 0

lemma shiftedProbVec_apply {n : ℕ} [NeZero n] (R : CyclicSystem n) (v : CyclicState n)
    (r : FullRow n) :
    shiftedProbVec R v r = R.fullProbVec r + if r.holds v then cnt3 R / 2 else 0 := by
  rfl

/-- Half-space region `\mathcal{Q}_U` defined by active rows `activeRowSet v` and
`\mathbf{1}^\top \mathbf{x} ≤ 1`. -/
def pyramidActiveHalfspaces {n : ℕ} [NeZero n] (R : CyclicSystem n) (v : CyclicState n) :
    Set (CyclicState n → ℝ) :=
  {x | (∀ r ∈ activeRowSet v, (fullIncidenceMatrix n *ᵥ x) r ≤ R.fullProbVec r) ∧ ∑ s, x s ≤ 1}

/-- Membership characterization for `pyramidActiveHalfspaces R v`. -/
@[simp]
lemma mem_pyramidActiveHalfspaces {n : ℕ} [NeZero n] {R : CyclicSystem n} {v : CyclicState n}
    {x : CyclicState n → ℝ} :
    x ∈ pyramidActiveHalfspaces R v ↔
      (∀ r ∈ activeRowSet v, (fullIncidenceMatrix n *ᵥ x) r ≤ R.fullProbVec r) ∧
        ∑ s, x s ≤ 1 := by
  exact Iff.rfl

/-- Inactive half-space region `\mathcal{Q}_{U'}` defined by rows `r ∉ activeRowSet v`. -/
def pyramidInactiveHalfspaces {n : ℕ} [NeZero n] (R : CyclicSystem n) (v : CyclicState n) :
    Set (CyclicState n → ℝ) :=
  {x | ∀ r ∉ activeRowSet v, (fullIncidenceMatrix n *ᵥ x) r ≤ R.fullProbVec r}

/-- Membership characterization for `pyramidInactiveHalfspaces R v`. -/
@[simp]
lemma mem_pyramidInactiveHalfspaces {n : ℕ} [NeZero n] {R : CyclicSystem n} {v : CyclicState n}
    {x : CyclicState n → ℝ} :
    x ∈ pyramidInactiveHalfspaces R v ↔
      ∀ r ∉ activeRowSet v, (fullIncidenceMatrix n *ᵥ x) r ≤ R.fullProbVec r := by
  exact Iff.rfl

/-- Literal inactive half-space region additionally intersecting with `\mathbf{1}^\top x ≤ 1`. -/
def pyramidInactiveHalfspacesLiteral {n : ℕ} [NeZero n] (R : CyclicSystem n)
    (v : CyclicState n) : Set (CyclicState n → ℝ) :=
  {x | (∀ r ∉ activeRowSet v, (fullIncidenceMatrix n *ᵥ x) r ≤ R.fullProbVec r) ∧ ∑ s, x s ≤ 1}

/-- Membership characterization for `pyramidInactiveHalfspacesLiteral R v`. -/
@[simp]
lemma mem_pyramidInactiveHalfspacesLiteral {n : ℕ} [NeZero n] {R : CyclicSystem n}
    {v : CyclicState n} {x : CyclicState n → ℝ} :
    x ∈ pyramidInactiveHalfspacesLiteral R v ↔
      (∀ r ∉ activeRowSet v, (fullIncidenceMatrix n *ᵥ x) r ≤ R.fullProbVec r) ∧
        ∑ s, x s ≤ 1 := by
  exact Iff.rfl

/-- Pyramid decomposition `\mathcal{Q}_n = \mathcal{Q}_U ∩ \mathcal{Q}_{U'}`. -/
theorem quasiCouplingPyramid_eq_inter {n : ℕ} [NeZero n] (R : CyclicSystem n) (v : CyclicState n) :
    quasiCouplingPyramid R = pyramidActiveHalfspaces R v ∩ pyramidInactiveHalfspaces R v := by
  ext x
  simp only [mem_quasiCouplingPyramid_iff, Set.mem_inter_iff, mem_pyramidActiveHalfspaces,
    mem_pyramidInactiveHalfspaces]
  exact ⟨fun ⟨hle, hsum⟩ ↦ ⟨⟨fun r _ ↦ hle r, hsum⟩, fun r _ ↦ hle r⟩,
    fun ⟨⟨ha, hsum⟩, hb⟩ ↦ ⟨fun r ↦ if hr : r ∈ activeRowSet v then ha r hr else hb r hr, hsum⟩⟩

/-- Pyramid decomposition using `pyramidInactiveHalfspacesLiteral`. -/
theorem quasiCouplingPyramid_eq_inter_literal {n : ℕ} [NeZero n] (R : CyclicSystem n)
    (v : CyclicState n) :
    quasiCouplingPyramid R =
      pyramidActiveHalfspaces R v ∩ pyramidInactiveHalfspacesLiteral R v := by
  ext x
  simp only [mem_quasiCouplingPyramid_iff, Set.mem_inter_iff, mem_pyramidActiveHalfspaces,
    mem_pyramidInactiveHalfspacesLiteral]
  exact ⟨fun ⟨hle, hsum⟩ ↦ ⟨⟨fun r _ ↦ hle r, hsum⟩, ⟨fun r _ ↦ hle r, hsum⟩⟩,
    fun ⟨⟨ha, hsum⟩, ⟨hb, _⟩⟩ ↦
      ⟨fun r ↦ if hr : r ∈ activeRowSet v then ha r hr else hb r hr, hsum⟩⟩

/-- Shifted affine hyperplane `\mathcal{H}_v` of vectors `w` satisfying
`\mathbf{1}^\top \mathbf{w} = 1 + \frac{1}{2}\mathrm{CNT}_3` and
`\mathbf{M}_{(.)}\mathbf{w} = \mathbf{q}^*_{(.)}`. -/
def activeAffineHyperplane {n : ℕ} [NeZero n] (R : CyclicSystem n) (v : CyclicState n) :
    Set (CyclicState n → ℝ) :=
  {w | ∑ s, w s = 1 + cnt3 R / 2 ∧ fullIncidenceMatrix n *ᵥ w = shiftedProbVec R v}

/-- Membership characterization for `activeAffineHyperplane R v`. -/
@[simp]
lemma mem_activeAffineHyperplane {n : ℕ} [NeZero n] {R : CyclicSystem n} {v : CyclicState n}
    {w : CyclicState n → ℝ} :
    w ∈ activeAffineHyperplane R v ↔
      ∑ s, w s = 1 + cnt3 R / 2 ∧ fullIncidenceMatrix n *ᵥ w = shiftedProbVec R v := by
  exact Iff.rfl

/-- For contextual `R`, any `w ∈ activeAffineHyperplane R v` lies outside `\mathcal{Q}_n`,
outside `\mathcal{Q}_U`, inside `pyramidInactiveHalfspaces R v`, and outside
`pyramidInactiveHalfspacesLiteral R v`. -/
theorem mem_activeAffineHyperplane_location {n : ℕ} [NeZero n] {R : CyclicSystem n}
    (hc : IsContextual R) {v : CyclicState n} {w : CyclicState n → ℝ}
    (hw : w ∈ activeAffineHyperplane R v) :
    w ∉ quasiCouplingPyramid R ∧
      w ∉ pyramidActiveHalfspaces R v ∧
      w ∈ pyramidInactiveHalfspaces R v ∧
      w ∉ pyramidInactiveHalfspacesLiteral R v := by
  rw [mem_activeAffineHyperplane] at hw
  have hcnt_pos : 0 < cnt3 R := hc.cnt3_pos
  have hnot_pyr : w ∉ quasiCouplingPyramid R := fun hm ↦ by
    linarith [(mem_quasiCouplingPyramid_iff R w).mp hm |>.2, hw.1]
  have hnot_act : w ∉ pyramidActiveHalfspaces R v := fun hm ↦ by
    linarith [(mem_pyramidActiveHalfspaces.mp hm).2, hw.1]
  have hin_inact : w ∈ pyramidInactiveHalfspaces R v := fun r hr ↦ by
    have hrow := congrFun hw.2 r
    rw [mem_activeRowSet] at hr
    rw [shiftedProbVec_apply, ite_eq_right hr, add_zero] at hrow
    exact le_of_eq hrow
  have hnot_lit : w ∉ pyramidInactiveHalfspacesLiteral R v := fun hm ↦ by
    linarith [(mem_pyramidInactiveHalfspacesLiteral.mp hm).2, hw.1]
  exact ⟨hnot_pyr, hnot_act, hin_inact, hnot_lit⟩

/-- Literal affine hyperplane shifting `x` by `e_v` inside the constraint. -/
def literalHv {n : ℕ} [NeZero n] (R : CyclicSystem n) (v : CyclicState n) :
    Set (CyclicState n → ℝ) :=
  {x | ∑ s, (x s - if s = v then 1 else 0) = 1 + cnt3 R / 2 ∧
    fullIncidenceMatrix n *ᵥ (x - fun s ↦ if s = v then 1 else 0) = shiftedProbVec R v}

/-- Membership characterization for `literalHv R v`. -/
@[simp]
lemma mem_literalHv {n : ℕ} [NeZero n] {R : CyclicSystem n} {v : CyclicState n}
    {x : CyclicState n → ℝ} :
    x ∈ literalHv R v ↔
      ∑ s, (x s - if s = v then 1 else 0) = 1 + cnt3 R / 2 ∧
        fullIncidenceMatrix n *ᵥ (x - fun s ↦ if s = v then 1 else 0) = shiftedProbVec R v := by
  exact Iff.rfl

/-- Upper bound `cnt3 R ≤ 1` for every cyclic system `R`. -/
theorem cnt3_le_one {n : ℕ} [NeZero n] (R : CyclicSystem n) : cnt3 R ≤ 1 := by
  by_cases hnc : IsNoncontextual R
  · rw [hnc.cnt3_eq_zero]; exact zero_le_one
  · have hc : IsContextual R := (isContextual_iff R).mpr hnc
    rw [hc.cnt3_eq_maxOddViolation_div]
    obtain ⟨F, _, hFmax⟩ := exists_mem_oddSubsets_oddViolation_eq R
    have hodd : oddViolation R F ≤ 1 := by
      rw [oddViolation_def]
      linarith [Finset.sum_nonneg fun e (_ : e ∈ Finset.univ) ↦ edgeBadProb_nonneg R F e]
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast R.two_le
    exact (div_le_one (by linarith)).mpr (by linarith)

/-- Every `x ∈ literalHv R v` fails to produce a normalized quasi-coupling after subtracting
`(cnt3 R / 2) e_v`, since the total coordinate sum is `(2 + cnt3 R / 2) - cnt3 R / 2 = 2 ≠ 1`. -/
theorem not_isCNT3QuasiCoupling_of_mem_literalHv {n : ℕ} [NeZero n] (R : CyclicSystem n)
    (v : CyclicState n) {x : CyclicState n → ℝ} (hx : x ∈ literalHv R v) :
    ¬ IsCNT3QuasiCoupling R (fun s ↦ x s - if s = v then cnt3 R / 2 else 0) := by
  intro hy
  have hsum_x : ∑ s : CyclicState n, x s = 2 + cnt3 R / 2 := by
    have hs := (mem_literalHv.mp hx).1
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ v)] at hs
    linarith
  have hsum_y := hy.sum_eq_one
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ v),
    hsum_x] at hsum_y
  linarith

/-- Shifting any `w ∈ activeAffineHyperplane R v` by `+e_v` gives an element of `literalHv R v`. -/
theorem add_unit_mem_literalHv {n : ℕ} [NeZero n] {R : CyclicSystem n} {v : CyclicState n}
    {w : CyclicState n → ℝ} (hw : w ∈ activeAffineHyperplane R v) :
    (fun s ↦ w s + if s = v then 1 else 0) ∈ literalHv R v := by
  rw [mem_activeAffineHyperplane] at hw
  rw [mem_literalHv]
  have hsub : (fun s ↦ w s + if s = v then 1 else 0) - (fun s ↦ if s = v then 1 else 0) = w := by
    funext s; simp
  refine ⟨?_, ?_⟩
  · simpa [Finset.sum_add_distrib] using hw.1
  · rw [hsub]; exact hw.2

/-- Any quasi-coupling `y` whose sole negative coordinate is `y v = -(cnt3 R / 2)` lifts to a
nonnegative `x ∈ literalHv R v` whose shifted quasi-coupling candidate fails normalization. -/
theorem exists_literalHv_of_single_neg_quasiCoupling {n : ℕ} [NeZero n] {R : CyclicSystem n}
    {y : CyclicState n → ℝ} (hy : IsCNT3QuasiCoupling R y) {v : CyclicState n}
    (hyv : y v = -(cnt3 R / 2)) (hyn : ∀ s, s ≠ v → 0 ≤ y s) :
    ∃ x : CyclicState n → ℝ, (∀ s, 0 ≤ x s) ∧ x ∈ literalHv R v ∧
      ¬ IsCNT3QuasiCoupling R (fun s ↦ x s - if s = v then cnt3 R / 2 else 0) := by
  let w : CyclicState n → ℝ := fun s ↦ y s + if s = v then cnt3 R / 2 else 0
  have hw_nn : ∀ s, 0 ≤ w s := fun s ↦ by
    by_cases hs : s = v
    · subst hs; simp [w, hyv]
    · simp [w, hs, hyn s hs]
  have hw_mem : w ∈ activeAffineHyperplane R v := by
    rw [mem_activeAffineHyperplane]
    refine ⟨?_, ?_⟩
    · simp only [w, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      linarith [hy.sum_eq_one]
    · ext r
      rw [show w = y + fun s ↦ if s = v then cnt3 R / 2 else 0 from rfl,
        Matrix.mulVec_add, Pi.add_apply, (isCNT3QuasiCoupling_iff R y).mp hy, shiftedProbVec_apply]
      congr 1
      simp only [Matrix.mulVec, dotProduct, fullIncidenceMatrix_apply, mul_ite, mul_zero]
      rw [Finset.sum_ite_eq' Finset.univ v]
      simp only [Finset.mem_univ, ↓reduceIte]
      split_ifs <;> ring
  refine ⟨fun s ↦ w s + if s = v then 1 else 0,
    fun s ↦ add_nonneg (hw_nn s) (by split_ifs <;> norm_num),
    add_unit_mem_literalHv hw_mem,
    not_isCNT3QuasiCoupling_of_mem_literalHv R v (add_unit_mem_literalHv hw_mem)⟩

/-- Any nonnegative `w` satisfying `M_{(.)} w = shiftedProbVec R v` on a contextual system `R` with
maximizing odd subset `F` forces `(badEdges F v).card = 2 * n - 1`. -/
theorem card_badEdges_eq_of_nonneg_shiftedProbVec {n : ℕ} [NeZero n] {R : CyclicSystem n}
    (hc : IsContextual R) {F : Finset (ZMod (2 * n))} (hF : F ∈ oddSubsets n)
    (hFmax : oddViolation R F = maxOddViolation R) {v : CyclicState n} {w : CyclicState n → ℝ}
    (hw_nn : ∀ s, 0 ≤ w s) (hw_sum : ∑ s, w s = 1 + cnt3 R / 2)
    (hw_eq : fullIncidenceMatrix n *ᵥ w = shiftedProbVec R v) :
    (badEdges F v).card = 2 * n - 1 := by
  have hbad_w := sum_mulVec_cycleEdgeRow_bad_eq F w
  have hmul : ∀ e a b, (fullIncidenceMatrix n *ᵥ w) (cycleEdgeRow e a b) =
      cycleEdgeProb R e a b + if (cycleEdgeRow e a b).holds v then cnt3 R / 2 else 0 :=
    fun e a b ↦ by rw [hw_eq, shiftedProbVec_apply, cycleEdgeProb_def]
  have hterm : ∀ e : ZMod (2 * n), (∑ p : Bool × Bool,
      if Bool.xor p.1 p.2 ≠ decide (e ∈ F) then
        (fullIncidenceMatrix n *ᵥ w) (cycleEdgeRow e p.1 p.2) else 0) =
      edgeBadProb R F e + if e ∈ badEdges F v then cnt3 R / 2 else 0 := fun e ↦ by
    simp only [hmul, edgeBadProb_def, mem_badEdges, ite_add_zero, Finset.sum_add_distrib]
    congr 1
    have hsub : ∀ p : Bool × Bool, (if Bool.xor p.1 p.2 ≠ decide (e ∈ F) then
        if (cycleEdgeRow e p.1 p.2).holds v then cnt3 R / 2 else 0 else 0) =
        if Bool.xor (v (cycleVertex e)) (v (cycleVertex (e + 1))) ≠ decide (e ∈ F) then
          if v (cycleVertex e) = p.1 ∧ v (cycleVertex (e + 1)) = p.2 then cnt3 R / 2 else 0
        else 0 := fun p ↦ by
      simp only [cycleEdgeRow_holds]; split_ifs <;> simp_all
    simp_rw [hsub]; split_ifs
    · simp only [Fintype.sum_prod_type, Fintype.sum_bool]
      rcases Bool.dichotomy (v (cycleVertex e)) with h0 | h0 <;>
        rcases Bool.dichotomy (v (cycleVertex (e + 1))) with h1 | h1 <;> simp [h0, h1]
    · exact Finset.sum_const_zero
  simp only [hterm, Finset.sum_add_distrib] at hbad_w
  have hbad_sum : (∑ e : ZMod (2 * n), if e ∈ badEdges F v then cnt3 R / 2 else 0) =
      ((badEdges F v).card : ℝ) * (cnt3 R / 2) := by
    rw [show (fun e : ZMod (2 * n) ↦ if e ∈ badEdges F v then cnt3 R / 2 else 0) =
        fun e ↦ (if e ∈ badEdges F v then (1 : ℝ) else 0) * (cnt3 R / 2) from by
      funext e; split_ifs <;> ring, ← Finset.sum_mul, Finset.sum_boole, Finset.filter_mem_eq_inter,
      Finset.univ_inter]
  rw [hbad_sum] at hbad_w
  have hle : ∑ s, w s ≤ ∑ s, ((badEdges F s).card : ℝ) * w s := Finset.sum_le_sum fun s _ ↦ by
    have h1 : (1 : ℝ) ≤ ((badEdges F s).card : ℝ) := by
      exact_mod_cast one_le_card_badEdges (mem_oddSubsets.mp hF) s
    nlinarith [hw_nn s]
  have hcnt_pos : 0 < cnt3 R := hc.cnt3_pos
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast R.two_le
  have hviol : oddViolation R F = ((n : ℝ) - 1) * cnt3 R := by
    rw [hFmax, hc.cnt3_eq_maxOddViolation_div]
    field_simp [ne_of_gt (by linarith : (0 : ℝ) < n - 1)]
  have hodd := oddViolation_def R F
  have hge_real : 2 * (n : ℝ) - 1 ≤ ((badEdges F v).card : ℝ) := by
    have h1 : (2 * (n : ℝ) - 1) * (cnt3 R / 2) ≤ ((badEdges F v).card : ℝ) * (cnt3 R / 2) := by
      linarith
    exact le_of_mul_le_mul_right h1 (by linarith)
  have hle_nat := card_badEdges_le_two_mul_sub_one (mem_oddSubsets.mp hF) v
  have hcast : ((2 * n - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by have := NeZero.pos n; omega)]; push_cast; ring
  have hge_nat : 2 * n - 1 ≤ (badEdges F v).card := by
    exact_mod_cast (by linarith : ((2 * n - 1 : ℕ) : ℝ) ≤ ((badEdges F v).card : ℝ))
  omega

/-- On contextual `R` with maximizing odd subset `F`, any `v` whose bad-edge count differs from
`2 * n - 1` admits no nonnegative vector in `activeAffineHyperplane R v`. -/
theorem no_nonneg_activeAffineHyperplane_of_card_badEdges_ne {n : ℕ} [NeZero n]
    {R : CyclicSystem n} (hc : IsContextual R) {F : Finset (ZMod (2 * n))} (hF : F ∈ oddSubsets n)
    (hFmax : oddViolation R F = maxOddViolation R) {v : CyclicState n}
    (hne : (badEdges F v).card ≠ 2 * n - 1) :
    ¬ ∃ w : CyclicState n → ℝ, (∀ s, 0 ≤ w s) ∧ w ∈ activeAffineHyperplane R v := by
  rintro ⟨w, hw_nn, hw⟩
  rw [mem_activeAffineHyperplane] at hw
  exact hne (card_badEdges_eq_of_nonneg_shiftedProbVec hc hF hFmax hw_nn hw.1 hw.2)

end Section2Geometry

section YToZReduction

/-- Feasibility of `x` in the full reduction linear program relative to `w` and negative index `v`.
-/
def IsYToZFullFeasible {n : ℕ} [NeZero n] (R : CyclicSystem n) (v : CyclicState n)
    (w x : CyclicState n → ℝ) : Prop :=
  (∀ r ∈ activeRowSet v, (fullIncidenceMatrix n *ᵥ (w - x)) r ≤ R.fullProbVec r) ∧
  (∀ r ∉ activeRowSet v, (fullIncidenceMatrix n *ᵥ (w - x)) r ≤ R.fullProbVec r) ∧
  (∀ s, 0 ≤ x s) ∧
  (∑ s, (w s - x s) ≤ 1) ∧
  x v = 0

/-- Unfolding characterization of `IsYToZFullFeasible`. -/
@[simp]
lemma isYToZFullFeasible_iff {n : ℕ} [NeZero n] (R : CyclicSystem n) (v : CyclicState n)
    (w x : CyclicState n → ℝ) :
    IsYToZFullFeasible R v w x ↔
      (∀ r ∈ activeRowSet v, (fullIncidenceMatrix n *ᵥ (w - x)) r ≤ R.fullProbVec r) ∧
      (∀ r ∉ activeRowSet v, (fullIncidenceMatrix n *ᵥ (w - x)) r ≤ R.fullProbVec r) ∧
      (∀ s, 0 ≤ x s) ∧ (∑ s, (w s - x s) ≤ 1) ∧ x v = 0 := by
  exact Iff.rfl

/-- Feasibility of `x` in the reduced `2n`-row reduction linear program relative to `w` and negative
index `v`. -/
def IsYToZShortFeasible {n : ℕ} [NeZero n] (R : CyclicSystem n) (v : CyclicState n)
    (w x : CyclicState n → ℝ) : Prop :=
  (∀ r ∈ activeJointRows v, (fullIncidenceMatrix n *ᵥ (w - x)) r ≤ R.fullProbVec r) ∧
  (∀ s, 0 ≤ x s) ∧
  x v = 0

/-- Unfolding characterization of `IsYToZShortFeasible`. -/
@[simp]
lemma isYToZShortFeasible_iff {n : ℕ} [NeZero n] (R : CyclicSystem n) (v : CyclicState n)
    (w x : CyclicState n → ℝ) :
    IsYToZShortFeasible R v w x ↔
      (∀ r ∈ activeJointRows v, (fullIncidenceMatrix n *ᵥ (w - x)) r ≤ R.fullProbVec r) ∧
      (∀ s, 0 ≤ x s) ∧ x v = 0 := by
  exact Iff.rfl

/-- Guarded feasibility of `x` in the reduction linear program enforcing nonnegativity `0 ≤ w - x`.
-/
def IsYToZGuardedFeasible {n : ℕ} [NeZero n] (R : CyclicSystem n) (v : CyclicState n)
    (w x : CyclicState n → ℝ) : Prop :=
  IsYToZFullFeasible R v w x ∧ ∀ s, x s ≤ w s

/-- Unfolding characterization of `IsYToZGuardedFeasible`. -/
@[simp]
lemma isYToZGuardedFeasible_iff {n : ℕ} [NeZero n] (R : CyclicSystem n) (v : CyclicState n)
    (w x : CyclicState n → ℝ) :
    IsYToZGuardedFeasible R v w x ↔ IsYToZFullFeasible R v w x ∧ ∀ s, x s ≤ w s := by
  exact Iff.rfl

private lemma mulVec_le_of_holds_imp {n : ℕ} [NeZero n] {r₁ r₂ : FullRow n}
    (himp : ∀ s, r₁.holds s → r₂.holds s) {x : CyclicState n → ℝ} (hx : ∀ s, 0 ≤ x s) :
    (fullIncidenceMatrix n *ᵥ x) r₁ ≤ (fullIncidenceMatrix n *ᵥ x) r₂ := by
  simp only [Matrix.mulVec, dotProduct, fullIncidenceMatrix_apply]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact False.elim (h2 (himp s h1))
  · simpa using hx s
  · exact le_rfl

/-- Exact equivalence between full (`IsYToZFullFeasible`) and reduced (`IsYToZShortFeasible`)
reduction feasibility whenever `w ∈ activeAffineHyperplane R v`. -/
theorem isYToZFullFeasible_iff_short {n : ℕ} [NeZero n] {R : CyclicSystem n} {v : CyclicState n}
    {w : CyclicState n → ℝ} (hw : w ∈ activeAffineHyperplane R v) (x : CyclicState n → ℝ) :
    IsYToZFullFeasible R v w x ↔ IsYToZShortFeasible R v w x := by
  rw [mem_activeAffineHyperplane] at hw
  rw [isYToZFullFeasible_iff, isYToZShortFeasible_iff]
  constructor
  · intro ⟨hact, _, hx_nn, _, hxv⟩
    exact ⟨fun r hr ↦ hact r (activeJointRows_subset_activeRowSet v hr), hx_nn, hxv⟩
  · intro ⟨hjoint, hx_nn, hxv⟩
    have hge_joint : ∀ r ∈ activeJointRows v, cnt3 R / 2 ≤ (fullIncidenceMatrix n *ᵥ x) r := by
      intro r hr
      have hrow := hjoint r hr
      have hr_hold : r.holds v := mem_activeRowSet.mp (activeJointRows_subset_activeRowSet v hr)
      have hw_r : (fullIncidenceMatrix n *ᵥ w) r = R.fullProbVec r + cnt3 R / 2 := by
        simpa [shiftedProbVec_apply, hr_hold] using congrFun hw.2 r
      rw [Matrix.mulVec_sub, Pi.sub_apply, hw_r] at hrow
      linarith
    have hge_act : ∀ r ∈ activeRowSet v, cnt3 R / 2 ≤ (fullIncidenceMatrix n *ᵥ x) r := by
      intro r hr
      rw [mem_activeRowSet] at hr
      cases r with
      | bunch i a b =>
        rw [FullRow.holds_bunch] at hr
        obtain ⟨rfl, rfl⟩ := hr
        exact hge_joint _ (Finset.mem_image.mpr ⟨(false, i), Finset.mem_univ _, rfl⟩)
      | conn i a b =>
        rw [FullRow.holds_conn] at hr
        obtain ⟨rfl, rfl⟩ := hr
        exact hge_joint _ (Finset.mem_image.mpr ⟨(true, i), Finset.mem_univ _, rfl⟩)
      | margin i side val =>
        rw [FullRow.holds_margin] at hr
        have hval : val = v (i, side) := hr.symm
        subst hval
        let rb := activeJointRow v (false, i)
        have hrb_mem : rb ∈ activeJointRows v :=
          Finset.mem_image.mpr ⟨(false, i), Finset.mem_univ _, rfl⟩
        have himp : ∀ s, rb.holds s → (FullRow.margin i side (v (i, side))).holds s := by
          intro s hs
          simp only [rb, activeJointRow_def, Bool.false_eq_true, ↓reduceIte,
            FullRow.holds_bunch] at hs
          cases side <;> simp only [FullRow.holds_margin]
          · exact hs.1
          · exact hs.2
        exact (hge_joint rb hrb_mem).trans (mulVec_le_of_holds_imp himp hx_nn)
    refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_, hx_nn, ?_, hxv⟩
    · have hr_hold := mem_activeRowSet.mp hr
      have hw_r : (fullIncidenceMatrix n *ᵥ w) r = R.fullProbVec r + cnt3 R / 2 := by
        simpa [shiftedProbVec_apply, hr_hold] using congrFun hw.2 r
      rw [Matrix.mulVec_sub, Pi.sub_apply, hw_r]
      linarith [hge_act r hr]
    · rw [mem_activeRowSet] at hr
      have hw_r : (fullIncidenceMatrix n *ᵥ w) r = R.fullProbVec r := by
        simpa [shiftedProbVec_apply, hr] using congrFun hw.2 r
      have hx_nonneg : 0 ≤ (fullIncidenceMatrix n *ᵥ x) r := by
        simp only [Matrix.mulVec, dotProduct, fullIncidenceMatrix_apply]
        exact Finset.sum_nonneg fun s _ ↦ mul_nonneg (by split_ifs <;> norm_num) (hx_nn s)
      rw [Matrix.mulVec_sub, Pi.sub_apply, hw_r]
      linarith
    · have hsum_x_ge : cnt3 R / 2 ≤ ∑ s, x s := by
        have hm := hge_act (FullRow.margin 0 false (v (0, false))) (by simp)
        have hle : (fullIncidenceMatrix n *ᵥ x) (FullRow.margin 0 false (v (0, false))) ≤
            ∑ s, x s := by
          simp only [Matrix.mulVec, dotProduct, fullIncidenceMatrix_apply]
          exact Finset.sum_le_sum fun s _ ↦ by
            split_ifs
            · rw [one_mul]
            · rw [zero_mul]; exact hx_nn s
        exact hm.trans hle
      rw [Finset.sum_sub_distrib, hw.1]
      linarith

/-- Guarded `IsYToZGuardedFeasible` solutions yield `CNTF`-feasible couplings `z = w - x` bounded
by `w` with `z v = 0`. -/
theorem isYToZGuardedFeasible_iff_cntfFeasible_le {n : ℕ} [NeZero n] {R : CyclicSystem n}
    {v : CyclicState n} {w : CyclicState n → ℝ} (hw : w ∈ activeAffineHyperplane R v)
    (x : CyclicState n → ℝ) :
    IsYToZGuardedFeasible R v w x ↔
      IsCNTFFeasible R (w - x) ∧ (∀ s, 0 ≤ x s) ∧ x v = 0 := by
  constructor
  · rintro ⟨⟨hact, hinact, hx_nn, hsum, hxv⟩, hx_le⟩
    rw [isCNTFFeasible_iff, mem_quasiCouplingPyramid_iff]
    refine ⟨⟨⟨fun r ↦ ?_, by simpa [Finset.sum_sub_distrib] using hsum⟩,
      fun s ↦ sub_nonneg.mpr (hx_le s)⟩, hx_nn, hxv⟩
    exact if hr : r ∈ activeRowSet v then hact r hr else hinact r hr
  · rintro ⟨hzf, hx_nn, hxv⟩
    obtain ⟨hpyr, hznn⟩ := (isCNTFFeasible_iff R (w - x)).mp hzf
    obtain ⟨hle, _⟩ := (mem_quasiCouplingPyramid_iff R (w - x)).mp hpyr
    have hx_le : ∀ s, x s ≤ w s := fun s ↦ by
      have := hznn s; simp only [Pi.sub_apply] at this; linarith
    refine ⟨(isYToZFullFeasible_iff_short hw x).mpr ⟨fun r _ ↦ hle r, hx_nn, hxv⟩, hx_le⟩

/-- Every active joint row `activeJointRow v p` equals `cycleEdgeRow e` evaluated on `(v, v)` at
the directed edge endpoints. -/
lemma activeJointRow_eq_cycleEdgeRow {n : ℕ} [NeZero n] (v : CyclicState n) (p : Bool × ZMod n) :
    ∃ e : ZMod (2 * n), activeJointRow v p =
      cycleEdgeRow e (v (cycleVertex e)) (v (cycleVertex (e + 1))) := by
  rcases p with ⟨_ | _, i⟩
  · refine ⟨(2 * i.val : ℕ), ?_⟩
    rw [cycleEdgeRow_two_mul]
    have hk : i.val < n := ZMod.val_lt i
    have hval : ((2 * i.val : ℕ) : ZMod (2 * n)).val = 2 * i.val :=
      ZMod.val_natCast_of_lt (by omega)
    have he : Even ((2 * i.val : ℕ) : ZMod (2 * n)).val := ⟨i.val, by omega⟩
    have hv1 : cycleVertex (2 * i.val : ℕ) = (i, false) := by
      rw [cycleVertex_def, ite_eq_left he, hval, Nat.mul_div_right _ zero_lt_two,
        ZMod.natCast_zmod_val]
    have hv2 : cycleVertex ((2 * i.val : ℕ) + 1) = (i, true) := by
      have ho : ¬ Even (((2 * i.val : ℕ) : ZMod (2 * n)) + 1).val := by
        rw [even_zmod_two_mul_add_one]; exact not_not.mpr he
      rw [cycleVertex_def, ite_eq_right ho, div_two_zmod_two_mul_add_one_of_even _ he,
        hval, Nat.mul_div_right _ zero_lt_two, ZMod.natCast_zmod_val]
    rw [hv1, hv2]; rfl
  · refine ⟨(2 * (i - 1).val + 1 : ℕ), ?_⟩
    rw [cycleEdgeRow_two_mul_add_one]
    have hk : (i - 1).val < n := ZMod.val_lt (i - 1)
    have hval : ((2 * (i - 1).val + 1 : ℕ) : ZMod (2 * n)).val = 2 * (i - 1).val + 1 :=
      ZMod.val_natCast_of_lt (by omega)
    have ho : ¬ Even ((2 * (i - 1).val + 1 : ℕ) : ZMod (2 * n)).val := by
      rw [hval]; rintro ⟨m, hm⟩; omega
    have hv1 : cycleVertex (2 * (i - 1).val + 1 : ℕ) = (i - 1, true) := by
      rw [cycleVertex_def, ite_eq_right ho, hval,
        show (2 * (i - 1).val + 1) / 2 = (i - 1).val by omega, ZMod.natCast_zmod_val]
    have hv2 : cycleVertex ((2 * (i - 1).val + 1 : ℕ) + 1) = (i, false) := by
      have he : Even (((2 * (i - 1).val + 1 : ℕ) : ZMod (2 * n)) + 1).val :=
        (even_zmod_two_mul_add_one _).mpr ho
      rw [cycleVertex_def, ite_eq_left he, div_two_zmod_two_mul_add_one_of_odd _ ho,
        hval, show (2 * (i - 1).val + 1) / 2 = (i - 1).val by omega, ZMod.natCast_zmod_val,
        sub_add_cancel]
    rw [hv1, hv2]; rfl

private def flipCycleVertex {n : ℕ} (v : CyclicState n)
    (j₀ : ZMod (2 * n)) : CyclicState n :=
  fun p ↦ if p = cycleVertex j₀ then !(v p) else v p

private lemma flipCycleVertex_ne {n : ℕ} (v : CyclicState n) (j₀ : ZMod (2 * n)) :
    flipCycleVertex v j₀ ≠ v := by
  intro h
  have := congrFun h (cycleVertex j₀)
  simp [flipCycleVertex] at this

/-- For every contextual cyclic system of rank `n ≥ 3`, the unguarded reduction tasks
`IsYToZFullFeasible` and `IsYToZShortFeasible` admit a 3-state fractional cover `x` with
`∑ s, x s = (3 / 4) * cnt3 R < cnt3 R` and non-nonnegative `w - x`, refuting `1^T x* ≥ -2 y*_v`
and `CNTF`-feasibility of `w* - x*` when `w* - x ≥ 0` is omitted. -/
theorem exists_y_to_z_unguarded_gap_witness {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {R : CyclicSystem n} (hc : IsContextual R) {v : CyclicState n} {w : CyclicState n → ℝ}
    (hw : w ∈ activeAffineHyperplane R v) :
    ∃ x : CyclicState n → ℝ,
      IsYToZFullFeasible R v w x ∧
      IsYToZShortFeasible R v w x ∧
      ∑ s, x s = (3 / 4 : ℝ) * cnt3 R ∧
      ∑ s, x s < cnt3 R ∧
      ¬ ∀ s, 0 ≤ w s - x s := by
  have hcnt_pos : 0 < cnt3 R := hc.cnt3_pos
  let α : ℝ := cnt3 R / 2
  let s₀ := flipCycleVertex v (0 : ZMod (2 * n))
  let s₂ := flipCycleVertex v (2 : ZMod (2 * n))
  let s₄ := flipCycleVertex v (4 : ZMod (2 * n))
  let x : CyclicState n → ℝ := fun s ↦
    (if s = s₀ then α / 2 else 0) + (if s = s₂ then α / 2 else 0) + (if s = s₄ then α / 2 else 0)
  have h2n6 : 6 ≤ 2 * n := by omega
  have hval_ne : ∀ a b : ℕ, a < 6 → b < 6 → a ≠ b → (a : ZMod (2 * n)) ≠ (b : ZMod (2 * n)) :=
    fun a b ha hb hab h ↦ by
      have hv := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv; omega
  have hne02 : (0 : ZMod (2 * n)) ≠ 2 := by simpa using hval_ne 0 2 (by omega) (by omega) (by omega)
  have hne04 : (0 : ZMod (2 * n)) ≠ 4 := by simpa using hval_ne 0 4 (by omega) (by omega) (by omega)
  have hne24 : (2 : ZMod (2 * n)) ≠ 4 := by simpa using hval_ne 2 4 (by omega) (by omega) (by omega)
  have hxv : x v = 0 := by
    have hv0 : v ≠ s₀ := (flipCycleVertex_ne v 0).symm
    have hv2 : v ≠ s₂ := (flipCycleVertex_ne v 2).symm
    have hv4 : v ≠ s₄ := (flipCycleVertex_ne v 4).symm
    simp [x, hv0, hv2, hv4]
  have hx_nn : ∀ s, 0 ≤ x s := fun s ↦ by dsimp [x, α]; split_ifs <;> linarith [hcnt_pos]
  have hsum_x : ∑ s : CyclicState n, x s = (3 / 4 : ℝ) * cnt3 R := by
    simp only [x, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, α]
    ring
  have hcov : ∀ r ∈ activeJointRows v, α ≤ (fullIncidenceMatrix n *ᵥ x) r := by
    intro r hr
    rw [mem_activeJointRows] at hr
    obtain ⟨p, rfl⟩ := hr
    obtain ⟨e, he_eq⟩ := activeJointRow_eq_cycleEdgeRow v p
    rw [he_eq]
    have hold_of_ne : ∀ j : ZMod (2 * n), j ≠ e → j ≠ e + 1 →
        (cycleEdgeRow e (v (cycleVertex e)) (v (cycleVertex (e + 1)))).holds
          (flipCycleVertex v j) := fun j hje hje1 ↦ by
      rw [cycleEdgeRow_holds]
      have h1 : cycleVertex e ≠ cycleVertex j := fun h ↦ hje (cycleVertex_bijective.1 h.symm)
      have h2 : cycleVertex (e + 1) ≠ cycleVertex j :=
        fun h ↦ hje1 (cycleVertex_bijective.1 h.symm)
      exact ⟨by simp [flipCycleVertex, h1], by simp [flipCycleVertex, h2]⟩
    have hmul_sum : (fullIncidenceMatrix n *ᵥ x)
        (cycleEdgeRow e (v (cycleVertex e)) (v (cycleVertex (e + 1)))) =
        (if (cycleEdgeRow e (v (cycleVertex e)) (v (cycleVertex (e + 1)))).holds s₀ then
          α / 2 else 0) +
        (if (cycleEdgeRow e (v (cycleVertex e)) (v (cycleVertex (e + 1)))).holds s₂ then
          α / 2 else 0) +
        (if (cycleEdgeRow e (v (cycleVertex e)) (v (cycleVertex (e + 1)))).holds s₄ then
          α / 2 else 0) := by
      simp only [Matrix.mulVec, dotProduct, fullIncidenceMatrix_apply, x]
      have hterm : ∀ s : CyclicState n,
          (if (cycleEdgeRow e (v (cycleVertex e)) (v (cycleVertex (e + 1)))).holds s then
            (1 : ℝ) else 0) *
          ((if s = s₀ then α / 2 else 0) + (if s = s₂ then α / 2 else 0) +
            (if s = s₄ then α / 2 else 0)) =
          (if s = s₀ then
            (if (cycleEdgeRow e (v (cycleVertex e)) (v (cycleVertex (e + 1)))).holds s₀ then
              α / 2 else 0) else 0) +
          (if s = s₂ then
            (if (cycleEdgeRow e (v (cycleVertex e)) (v (cycleVertex (e + 1)))).holds s₂ then
              α / 2 else 0) else 0) +
          (if s = s₄ then
            (if (cycleEdgeRow e (v (cycleVertex e)) (v (cycleVertex (e + 1)))).holds s₄ then
              α / 2 else 0) else 0) := fun s ↦ by
        split_ifs <;> simp_all
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hmul_sum]
    have hno_adj : ∀ a b : ℕ, a < 5 → b < 6 → (a + 1 ≠ b) →
        (a : ZMod (2 * n)) + 1 ≠ (b : ZMod (2 * n)) := by
      intro a b ha hb hab h
      have hv := congrArg ZMod.val h
      rw [ZMod.val_add, ZMod.val_one'' (by omega), ZMod.val_natCast_of_lt (by omega),
        ZMod.val_natCast_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
    by_cases h0 : (0 : ZMod (2 * n)) = e ∨ (0 : ZMod (2 * n)) = e + 1
    · have h02 : (2 : ZMod (2 * n)) ≠ e ∧ (2 : ZMod (2 * n)) ≠ e + 1 := by
        rcases h0 with rfl | h0
        · exact ⟨hne02.symm, by simpa using (hno_adj 0 2 (by omega) (by omega) (by omega)).symm⟩
        · exact ⟨fun h ↦ by
            have := hno_adj 2 0 (by omega) (by omega) (by omega)
            simp [h, ← h0] at this,
            fun h ↦ hne02 (h0.trans h.symm)⟩
      have h04 : (4 : ZMod (2 * n)) ≠ e ∧ (4 : ZMod (2 * n)) ≠ e + 1 := by
        rcases h0 with rfl | h0
        · exact ⟨hne04.symm, by simpa using (hno_adj 0 4 (by omega) (by omega) (by omega)).symm⟩
        · exact ⟨fun h ↦ by
            have := hno_adj 4 0 (by omega) (by omega) (by omega)
            simp [h, ← h0] at this,
            fun h ↦ hne04 (h0.trans h.symm)⟩
      rw [ite_eq_left (hold_of_ne 2 h02.1 h02.2), ite_eq_left (hold_of_ne 4 h04.1 h04.2)]
      dsimp [α]; split_ifs <;> linarith [hcnt_pos]
    · push Not at h0
      have hs0_h := hold_of_ne 0 h0.1 h0.2
      by_cases h2 : (2 : ZMod (2 * n)) = e ∨ (2 : ZMod (2 * n)) = e + 1
      · have h24 : (4 : ZMod (2 * n)) ≠ e ∧ (4 : ZMod (2 * n)) ≠ e + 1 := by
          rcases h2 with rfl | h2
          · exact ⟨hne24.symm, by simpa using (hno_adj 2 4 (by omega) (by omega) (by omega)).symm⟩
          · exact ⟨fun h ↦ by
              have := hno_adj 4 2 (by omega) (by omega) (by omega)
              simp [h, ← h2] at this,
              fun h ↦ hne24 (h2.trans h.symm)⟩
        rw [ite_eq_left hs0_h, ite_eq_left (hold_of_ne 4 h24.1 h24.2)]
        dsimp [α]; split_ifs <;> linarith [hcnt_pos]
      · push Not at h2
        rw [ite_eq_left hs0_h, ite_eq_left (hold_of_ne 2 h2.1 h2.2)]
        dsimp [α]; split_ifs <;> linarith [hcnt_pos]
  have hshort : IsYToZShortFeasible R v w x := by
    rw [isYToZShortFeasible_iff]
    refine ⟨fun r hr ↦ ?_, hx_nn, hxv⟩
    have hr_act := activeJointRows_subset_activeRowSet v hr
    have hr_hold := mem_activeRowSet.mp hr_act
    have hw_r : (fullIncidenceMatrix n *ᵥ w) r = R.fullProbVec r + α := by
      simpa [shiftedProbVec_apply, hr_hold, α] using
        congrFun ((mem_activeAffineHyperplane.mp hw).2) r
    rw [Matrix.mulVec_sub, Pi.sub_apply, hw_r]
    linarith [hcov r hr]
  have hfull : IsYToZFullFeasible R v w x := (isYToZFullFeasible_iff_short hw x).mpr hshort
  have hnot_nn : ¬ ∀ s, 0 ≤ w s - x s := by
    intro hle
    have hzf : IsCNTFFeasible R (w - x) := by
      rw [isCNTFFeasible_iff, mem_quasiCouplingPyramid_iff]
      refine ⟨⟨fun r ↦ if hr : r ∈ activeRowSet v then hfull.1 r hr else hfull.2.1 r hr, ?_⟩,
        fun s ↦ by simp [hle s]⟩
      simpa [Finset.sum_sub_distrib] using hfull.2.2.2.1
    have hle_cntf : maxOddViolation R ≤ cntf R := maxOddViolation_le_cntf R
    have heq_cntf : cntf R ≤ 1 - ∑ s, (w s - x s) := hzf.one_sub_sum_ge_cntf
    have hsum_w : ∑ s, w s = 1 + cnt3 R / 2 := (mem_activeAffineHyperplane.mp hw).1
    have hsum_zx : ∑ s, (w s - x s) = 1 - (1 / 4 : ℝ) * cnt3 R := by
      rw [Finset.sum_sub_distrib, hsum_w, hsum_x]; ring
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hmax : maxOddViolation R = ((n : ℝ) - 1) * cnt3 R := by
      rw [hc.cnt3_eq_maxOddViolation_div]
      field_simp [ne_of_gt (by linarith : (0 : ℝ) < (n : ℝ) - 1)]
    nlinarith
  exact ⟨x, hfull, hshort, hsum_x, by linarith, hnot_nn⟩

end YToZReduction

end Papers.arxiv_2305_16574

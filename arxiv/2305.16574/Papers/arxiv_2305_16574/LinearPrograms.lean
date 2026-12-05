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

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2305_16574.Defs

/-!
# Vectorial Representations and Linear Programs for $\mathrm{CNT}_3$ and $\mathrm{CNTF}$

Vectorial incidence matrices, noncontextuality characterizations, linear programming tasks for the
negative probabilities contextuality measure $\mathrm{CNT}_3$ and the contextual fraction
$\mathrm{CNTF}$, and the defective quasi-coupling pyramid $\mathcal{Q}_n$, formalizing Section 1.2
and the geometric setup of Section 2 of Giulio Camillo and Víctor H. Cervantes, *"Measures of
contextuality in cyclic systems and the negative probabilities measure CNT3"* (`arXiv:2305.16574v1`,
`main.tex`) under standard Lean axioms.

## Main declarations

- **Vectorial representation & incidence matrices**: `CyclicState`, `FullRow`, `ReducedRow`,
  `ReducedRow.toFullRow`, `CyclicSystem.fullProbVec`, `CyclicSystem.reducedProbVec`,
  `FullRow.holds`, `fullIncidenceMatrix`, `reducedIncidenceMatrix`,
  `fullIncidence_mulVec_eq_iff_reduced`.
- **Noncontextuality**: `IsNoncontextual`, `IsContextual`, `isNoncontextual_iff_reduced`.
- **Linear programs `CNT3` and `CNTF`**: `IsCNT3SplitFeasible`, `IsCNT3SplitOptimal`,
  `IsCNT3QuasiCoupling`, `IsCNT3Optimal`, `cnt3`, `isCNT3SplitOptimal_iff`,
  `quasiCouplingPyramid`, `convex_quasiCouplingPyramid`, `IsCNTFFeasible`, `IsCNTFOptimal`,
  `cntf`, `isCNT3QuasiCoupling_iff_mem_pyramid_and_sum_eq_one`.

## Source correspondence

- Section 1.2:
  full $12n \times 2^{2n}$ and reduced $4n \times 2^{2n}$ incidence matrices and equivalence of
  noncontextuality criteria.
- Section 1.2: linear programming tasks for $\mathrm{CNT}_3$
  and $\mathrm{CNTF}$ and Hahn–Jordan split equivalence.
- Section 2: convex pyramid $\mathcal{Q}_n$
  of defective quasi-couplings and slice characterizations of task solutions.

## Formalization Notes

None in Section 1.2 or the definition of $\mathcal{Q}_n$.
-/

public section

namespace Papers.arxiv_2305_16574

open scoped BigOperators Matrix

/-- A deterministic global truth-value assignment (`s ∈ {0, 1}^{2n}`) to the `2n` variables
`(S_i^i, S_{i ⊕ 1}^i)` (`i : ZMod n`) of a rank-`n` cyclic system (`false` = first variable
`S_i^i`, `true` = second variable `S_{i ⊕ 1}^i`). -/
abbrev CyclicState (n : ℕ) := ZMod n × Bool → Bool

/-- Row index of the full `12n`-row incidence matrix `\mathbf{M}_{(.)}`:
- `margin i side val`: `\Pr(R_{i ⊕ side}^i = val)` (`4n` rows)
- `bunch i a b`: `\Pr(R_i^i = a, R_{i ⊕ 1}^i = b)` (`4n` rows)
- `conn i a b`: `\Pr(T_i^i = a, T_i^{i ⊖ 1} = b)` (`4n` rows). -/
inductive FullRow (n : ℕ) where
  /-- Single-variable marginal row `\Pr(R_{i ⊕ side}^i = val)`. -/
  | margin (i : ZMod n) (side : Bool) (val : Bool)
  /-- Bunch joint row `\Pr(R_i^i = a, R_{i ⊕ 1}^i = b)`. -/
  | bunch (i : ZMod n) (a b : Bool)
  /-- Multimaximal connection row `\Pr(T_i^i = a, T_i^{i ⊖ 1} = b)`. -/
  | conn (i : ZMod n) (a b : Bool)
  deriving DecidableEq

/-- Finite enumeration of the `12n` rows of `FullRow n`. -/
instance instFintypeFullRow {n : ℕ} [NeZero n] : Fintype (FullRow n) :=
  Fintype.ofEquiv ((ZMod n × Bool × Bool) ⊕ (ZMod n × Bool × Bool) ⊕ (ZMod n × Bool × Bool))
    { toFun := fun x ↦ match x with
        | Sum.inl (i, s, v) => FullRow.margin i s v
        | Sum.inr (Sum.inl (i, a, b)) => FullRow.bunch i a b
        | Sum.inr (Sum.inr (i, a, b)) => FullRow.conn i a b
      invFun := fun r ↦ match r with
        | FullRow.margin i s v => Sum.inl (i, s, v)
        | FullRow.bunch i a b => Sum.inr (Sum.inl (i, a, b))
        | FullRow.conn i a b => Sum.inr (Sum.inr (i, a, b))
      left_inv := fun x ↦ by rcases x with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> rfl
      right_inv := fun r ↦ by cases r <;> rfl }

/-- Row index of the reduced `4n`-row incidence matrix `\mathbf{M}`:
- `margin i side`: `\Pr(R_{i ⊕ side}^i = 1)` (`2n` rows)
- `bunch i`: `\Pr(R_i^i = 1, R_{i ⊕ 1}^i = 1)` (`n` rows)
- `conn i`: `\Pr(T_i^i = 1, T_i^{i ⊖ 1} = 1)` (`n` rows). -/
inductive ReducedRow (n : ℕ) where
  /-- Reduced marginal row `\Pr(R_{i ⊕ side}^i = 1)`. -/
  | margin (i : ZMod n) (side : Bool)
  /-- Reduced bunch row `\Pr(R_i^i = 1, R_{i ⊕ 1}^i = 1)`. -/
  | bunch (i : ZMod n)
  /-- Reduced connection row `\Pr(T_i^i = 1, T_i^{i ⊖ 1} = 1)`. -/
  | conn (i : ZMod n)
  deriving DecidableEq

/-- Finite enumeration of the `4n` rows of `ReducedRow n`. -/
instance instFintypeReducedRow {n : ℕ} [NeZero n] : Fintype (ReducedRow n) :=
  Fintype.ofEquiv ((ZMod n × Bool) ⊕ ZMod n ⊕ ZMod n)
    { toFun := fun x ↦ match x with
        | Sum.inl (i, s) => ReducedRow.margin i s
        | Sum.inr (Sum.inl i) => ReducedRow.bunch i
        | Sum.inr (Sum.inr i) => ReducedRow.conn i
      invFun := fun r ↦ match r with
        | ReducedRow.margin i s => Sum.inl (i, s)
        | ReducedRow.bunch i => Sum.inr (Sum.inl i)
        | ReducedRow.conn i => Sum.inr (Sum.inr i)
      left_inv := fun x ↦ by rcases x with ⟨_, _⟩ | _ | _ <;> rfl
      right_inv := fun r ↦ by cases r <;> rfl }

/-- Embed a reduced row index into its corresponding `= true` row of `FullRow n`. -/
def ReducedRow.toFullRow {n : ℕ} : ReducedRow n → FullRow n
  | ReducedRow.margin i side => FullRow.margin i side true
  | ReducedRow.bunch i => FullRow.bunch i true true
  | ReducedRow.conn i => FullRow.conn i true true

@[simp]
lemma ReducedRow.toFullRow_margin {n : ℕ} (i : ZMod n) (side : Bool) :
    (ReducedRow.margin i side).toFullRow = FullRow.margin i side true := by
  rfl

@[simp]
lemma ReducedRow.toFullRow_bunch {n : ℕ} (i : ZMod n) :
    (ReducedRow.bunch i).toFullRow = FullRow.bunch i true true := by
  rfl

@[simp]
lemma ReducedRow.toFullRow_conn {n : ℕ} (i : ZMod n) :
    (ReducedRow.conn i).toFullRow = FullRow.conn i true true := by
  rfl

/-- Full `12n`-component probability vector `\mathbf{p}_{(.)}^*` concatenating the marginals
`\mathbf{l}_{(.)}`, bunches `\mathbf{b}_{(.)}`, and multimaximal connections `\mathbf{c}_{(.)}`. -/
noncomputable def CyclicSystem.fullProbVec {n : ℕ} [NeZero n] (R : CyclicSystem n)
    (r : FullRow n) : ℝ :=
  match r with
  | FullRow.margin i false val => (R.fstMarginal i val).toReal
  | FullRow.margin i true val => (R.sndMarginal i val).toReal
  | FullRow.bunch i a b => (R.bunch i (a, b)).toReal
  | FullRow.conn i a b => (R.connectionCoupling i (a, b)).toReal

@[simp]
lemma CyclicSystem.fullProbVec_margin_false {n : ℕ} [NeZero n] (R : CyclicSystem n)
    (i : ZMod n) (val : Bool) :
    R.fullProbVec (FullRow.margin i false val) = (R.fstMarginal i val).toReal := by
  rfl

@[simp]
lemma CyclicSystem.fullProbVec_margin_true {n : ℕ} [NeZero n] (R : CyclicSystem n)
    (i : ZMod n) (val : Bool) :
    R.fullProbVec (FullRow.margin i true val) = (R.sndMarginal i val).toReal := by
  rfl

@[simp]
lemma CyclicSystem.fullProbVec_bunch {n : ℕ} [NeZero n] (R : CyclicSystem n)
    (i : ZMod n) (a b : Bool) :
    R.fullProbVec (FullRow.bunch i a b) = (R.bunch i (a, b)).toReal := by
  rfl

@[simp]
lemma CyclicSystem.fullProbVec_conn {n : ℕ} [NeZero n] (R : CyclicSystem n)
    (i : ZMod n) (a b : Bool) :
    R.fullProbVec (FullRow.conn i a b) = (R.connectionCoupling i (a, b)).toReal := by
  rfl

/-- Reduced `4n`-component probability vector `\mathbf{p}^*` concatenating `\mathbf{l}^*`,
`\mathbf{b}^*`, and `\mathbf{c}^*`. -/
noncomputable def CyclicSystem.reducedProbVec {n : ℕ} [NeZero n] (R : CyclicSystem n)
    (r : ReducedRow n) : ℝ :=
  R.fullProbVec r.toFullRow

@[simp]
lemma CyclicSystem.reducedProbVec_apply {n : ℕ} [NeZero n] (R : CyclicSystem n)
    (r : ReducedRow n) :
    R.reducedProbVec r = R.fullProbVec r.toFullRow := by
  rfl

/-- Event indicator predicate on `CyclicState n` corresponding to row `r : FullRow n`. -/
def FullRow.holds {n : ℕ} (r : FullRow n) (s : CyclicState n) : Prop :=
  match r with
  | FullRow.margin i side val => s (i, side) = val
  | FullRow.bunch i a b => s (i, false) = a ∧ s (i, true) = b
  | FullRow.conn i a b => s (i, false) = a ∧ s (i - 1, true) = b

@[simp]
lemma FullRow.holds_margin {n : ℕ} (i : ZMod n) (side val : Bool) (s : CyclicState n) :
    (FullRow.margin i side val).holds s ↔ s (i, side) = val := by
  exact Iff.rfl

@[simp]
lemma FullRow.holds_bunch {n : ℕ} (i : ZMod n) (a b : Bool) (s : CyclicState n) :
    (FullRow.bunch i a b).holds s ↔ s (i, false) = a ∧ s (i, true) = b := by
  exact Iff.rfl

@[simp]
lemma FullRow.holds_conn {n : ℕ} (i : ZMod n) (a b : Bool) (s : CyclicState n) :
    (FullRow.conn i a b).holds s ↔ s (i, false) = a ∧ s (i - 1, true) = b := by
  exact Iff.rfl

/-- Decidability of row event membership `r.holds s`. -/
instance instDecidableFullRowHolds {n : ℕ} (r : FullRow n) (s : CyclicState n) :
    Decidable (r.holds s) := by
  cases r with
  | margin i side val => exact inferInstanceAs (Decidable (s (i, side) = val))
  | bunch i a b => exact inferInstanceAs (Decidable (s (i, false) = a ∧ s (i, true) = b))
  | conn i a b => exact inferInstanceAs (Decidable (s (i, false) = a ∧ s (i - 1, true) = b))

/-- Full `(0/1)` incidence matrix `\mathbf{M}_{(.)}` of size `12n × 2^{2n}`. -/
def fullIncidenceMatrix (n : ℕ) : Matrix (FullRow n) (CyclicState n) ℝ :=
  fun r s ↦ if r.holds s then 1 else 0

@[simp]
lemma fullIncidenceMatrix_apply (n : ℕ) (r : FullRow n) (s : CyclicState n) :
    fullIncidenceMatrix n r s = if r.holds s then 1 else 0 := by
  rfl

/-- Reduced `(0/1)` incidence matrix `\mathbf{M}` of size `4n × 2^{2n}`. -/
def reducedIncidenceMatrix (n : ℕ) : Matrix (ReducedRow n) (CyclicState n) ℝ :=
  fun r s ↦ fullIncidenceMatrix n r.toFullRow s

@[simp]
lemma reducedIncidenceMatrix_apply (n : ℕ) (r : ReducedRow n) (s : CyclicState n) :
    reducedIncidenceMatrix n r s = fullIncidenceMatrix n r.toFullRow s := by
  rfl

lemma fullProbVec_nonneg {n : ℕ} [NeZero n] (R : CyclicSystem n) (r : FullRow n) :
    0 ≤ R.fullProbVec r := by
  cases r with
  | margin i side val => cases side <;> exact ENNReal.toReal_nonneg
  | bunch i a b => exact ENNReal.toReal_nonneg
  | conn i a b => exact ENNReal.toReal_nonneg

lemma fullProbVec_margin_sum {n : ℕ} [NeZero n] (R : CyclicSystem n)
    (i : ZMod n) (side : Bool) :
    R.fullProbVec (FullRow.margin i side false) +
      R.fullProbVec (FullRow.margin i side true) = 1 := by
  cases side
  · have h := PMF.sum_toReal_eq_one (R.fstMarginal i)
    simp only [Fintype.sum_bool] at h
    simp only [CyclicSystem.fullProbVec_margin_false]
    linarith
  · have h := PMF.sum_toReal_eq_one (R.sndMarginal i)
    simp only [Fintype.sum_bool] at h
    simp only [CyclicSystem.fullProbVec_margin_true]
    linarith

lemma fullProbVec_bunch_fst_sum {n : ℕ} [NeZero n] (R : CyclicSystem n)
    (i : ZMod n) (a : Bool) :
    R.fullProbVec (FullRow.bunch i a false) + R.fullProbVec (FullRow.bunch i a true) =
      R.fullProbVec (FullRow.margin i false a) := by
  simp only [CyclicSystem.fullProbVec_bunch, CyclicSystem.fullProbVec_margin_false,
    CyclicSystem.fstMarginal_apply]
  rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]

lemma fullProbVec_bunch_snd_sum {n : ℕ} [NeZero n] (R : CyclicSystem n)
    (i : ZMod n) (b : Bool) :
    R.fullProbVec (FullRow.bunch i false b) + R.fullProbVec (FullRow.bunch i true b) =
      R.fullProbVec (FullRow.margin i true b) := by
  simp only [CyclicSystem.fullProbVec_bunch, CyclicSystem.fullProbVec_margin_true,
    CyclicSystem.sndMarginal_apply]
  rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]

lemma fullProbVec_conn_fst_sum {n : ℕ} [NeZero n] (R : CyclicSystem n)
    (i : ZMod n) (a : Bool) :
    R.fullProbVec (FullRow.conn i a false) + R.fullProbVec (FullRow.conn i a true) =
      R.fullProbVec (FullRow.margin i false a) := by
  have hm := congrArg (fun p : PMF Bool ↦ (p a).toReal) (R.connectionCoupling_map_fst i)
  rw [PMF.map_fst_apply_fintype, Fintype.sum_bool,
    ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)] at hm
  simp only [CyclicSystem.fullProbVec_conn, CyclicSystem.fullProbVec_margin_false]
  linarith

lemma fullProbVec_conn_snd_sum {n : ℕ} [NeZero n] (R : CyclicSystem n)
    (i : ZMod n) (b : Bool) :
    R.fullProbVec (FullRow.conn i false b) + R.fullProbVec (FullRow.conn i true b) =
      R.fullProbVec (FullRow.margin (i - 1) true b) := by
  have hm := congrArg (fun p : PMF Bool ↦ (p b).toReal) (R.connectionCoupling_map_snd i)
  rw [PMF.map_snd_apply_fintype, Fintype.sum_bool,
    ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)] at hm
  simp only [CyclicSystem.fullProbVec_conn, CyclicSystem.fullProbVec_margin_true]
  linarith

lemma fullIncidenceMatrix_margin_sum {n : ℕ} [NeZero n] (i : ZMod n) (side : Bool)
    (y : CyclicState n → ℝ) :
    (fullIncidenceMatrix n *ᵥ y) (FullRow.margin i side false) +
      (fullIncidenceMatrix n *ᵥ y) (FullRow.margin i side true) = ∑ s, y s := by
  simp only [Matrix.mulVec, dotProduct, fullIncidenceMatrix_apply, FullRow.holds_margin,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rcases Bool.dichotomy (s (i, side)) with hs | hs <;> simp [hs]

lemma fullIncidenceMatrix_bunch_fst_sum {n : ℕ} [NeZero n] (i : ZMod n) (a : Bool)
    (y : CyclicState n → ℝ) :
    (fullIncidenceMatrix n *ᵥ y) (FullRow.bunch i a false) +
      (fullIncidenceMatrix n *ᵥ y) (FullRow.bunch i a true) =
      (fullIncidenceMatrix n *ᵥ y) (FullRow.margin i false a) := by
  simp only [Matrix.mulVec, dotProduct, fullIncidenceMatrix_apply, FullRow.holds_bunch,
    FullRow.holds_margin, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rcases Bool.dichotomy (s (i, false)) with ha | ha <;>
    rcases Bool.dichotomy (s (i, true)) with hb | hb <;>
    cases a <;> simp [ha, hb]

lemma fullIncidenceMatrix_bunch_snd_sum {n : ℕ} [NeZero n] (i : ZMod n) (b : Bool)
    (y : CyclicState n → ℝ) :
    (fullIncidenceMatrix n *ᵥ y) (FullRow.bunch i false b) +
      (fullIncidenceMatrix n *ᵥ y) (FullRow.bunch i true b) =
      (fullIncidenceMatrix n *ᵥ y) (FullRow.margin i true b) := by
  simp only [Matrix.mulVec, dotProduct, fullIncidenceMatrix_apply, FullRow.holds_bunch,
    FullRow.holds_margin, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rcases Bool.dichotomy (s (i, false)) with ha | ha <;>
    rcases Bool.dichotomy (s (i, true)) with hb | hb <;>
    cases b <;> simp [ha, hb]

lemma fullIncidenceMatrix_conn_fst_sum {n : ℕ} [NeZero n] (i : ZMod n) (a : Bool)
    (y : CyclicState n → ℝ) :
    (fullIncidenceMatrix n *ᵥ y) (FullRow.conn i a false) +
      (fullIncidenceMatrix n *ᵥ y) (FullRow.conn i a true) =
      (fullIncidenceMatrix n *ᵥ y) (FullRow.margin i false a) := by
  simp only [Matrix.mulVec, dotProduct, fullIncidenceMatrix_apply, FullRow.holds_conn,
    FullRow.holds_margin, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rcases Bool.dichotomy (s (i, false)) with ha | ha <;>
    rcases Bool.dichotomy (s (i - 1, true)) with hb | hb <;>
    cases a <;> simp [ha, hb]

lemma fullIncidenceMatrix_conn_snd_sum {n : ℕ} [NeZero n] (i : ZMod n) (b : Bool)
    (y : CyclicState n → ℝ) :
    (fullIncidenceMatrix n *ᵥ y) (FullRow.conn i false b) +
      (fullIncidenceMatrix n *ᵥ y) (FullRow.conn i true b) =
      (fullIncidenceMatrix n *ᵥ y) (FullRow.margin (i - 1) true b) := by
  simp only [Matrix.mulVec, dotProduct, fullIncidenceMatrix_apply, FullRow.holds_conn,
    FullRow.holds_margin, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rcases Bool.dichotomy (s (i, false)) with ha | ha <;>
    rcases Bool.dichotomy (s (i - 1, true)) with hb | hb <;>
    cases b <;> simp [ha, hb]

/-- Equivalence of the full `12n`-equation system `\mathbf{M}_{(.)}\mathbf{y} = \mathbf{p}_{(.)}^*`
and the reduced `4n`-equation system `\mathbf{M}\mathbf{y} = \mathbf{p}^*` together with
normalization `\mathbf{1}^\top \mathbf{y} = 1`. -/
theorem fullIncidence_mulVec_eq_iff_reduced {n : ℕ} [NeZero n] (R : CyclicSystem n)
    (y : CyclicState n → ℝ) :
    fullIncidenceMatrix n *ᵥ y = R.fullProbVec ↔
      reducedIncidenceMatrix n *ᵥ y = R.reducedProbVec ∧ ∑ s, y s = 1 := by
  constructor
  · intro hfull
    refine ⟨?_, ?_⟩
    · ext r
      exact congrFun hfull r.toFullRow
    · have hm0 := congrFun hfull (FullRow.margin 0 false false)
      have hm1 := congrFun hfull (FullRow.margin 0 false true)
      have hsum_lhs := fullIncidenceMatrix_margin_sum (0 : ZMod n) false y
      have hsum_rhs := fullProbVec_margin_sum R (0 : ZMod n) false
      linarith
  · rintro ⟨hred, hsum⟩
    have hm : ∀ i side val,
        (fullIncidenceMatrix n *ᵥ y) (FullRow.margin i side val) =
          R.fullProbVec (FullRow.margin i side val) := by
      intro i side val
      cases val
      · have h1 := fullIncidenceMatrix_margin_sum i side y
        have h2 := fullProbVec_margin_sum R i side
        have htrue : (fullIncidenceMatrix n *ᵥ y) (FullRow.margin i side true) =
            R.fullProbVec (FullRow.margin i side true) :=
          congrFun hred (ReducedRow.margin i side)
        linarith
      · exact congrFun hred (ReducedRow.margin i side)
    ext r
    cases r with
    | margin i side val => exact hm i side val
    | bunch i a b =>
      have hb11 : (fullIncidenceMatrix n *ᵥ y) (FullRow.bunch i true true) =
          R.fullProbVec (FullRow.bunch i true true) := congrFun hred (ReducedRow.bunch i)
      have hb10 : (fullIncidenceMatrix n *ᵥ y) (FullRow.bunch i true false) =
          R.fullProbVec (FullRow.bunch i true false) := by
        linarith [fullIncidenceMatrix_bunch_fst_sum i true y,
          fullProbVec_bunch_fst_sum R i true, hm i false true]
      have hb01 : (fullIncidenceMatrix n *ᵥ y) (FullRow.bunch i false true) =
          R.fullProbVec (FullRow.bunch i false true) := by
        linarith [fullIncidenceMatrix_bunch_snd_sum i true y,
          fullProbVec_bunch_snd_sum R i true, hm i true true]
      have hb00 : (fullIncidenceMatrix n *ᵥ y) (FullRow.bunch i false false) =
          R.fullProbVec (FullRow.bunch i false false) := by
        linarith [fullIncidenceMatrix_bunch_fst_sum i false y,
          fullProbVec_bunch_fst_sum R i false, hm i false false]
      cases a <;> cases b <;> assumption
    | conn i a b =>
      have hc11 : (fullIncidenceMatrix n *ᵥ y) (FullRow.conn i true true) =
          R.fullProbVec (FullRow.conn i true true) := congrFun hred (ReducedRow.conn i)
      have hc10 : (fullIncidenceMatrix n *ᵥ y) (FullRow.conn i true false) =
          R.fullProbVec (FullRow.conn i true false) := by
        linarith [fullIncidenceMatrix_conn_fst_sum i true y,
          fullProbVec_conn_fst_sum R i true, hm i false true]
      have hc01 : (fullIncidenceMatrix n *ᵥ y) (FullRow.conn i false true) =
          R.fullProbVec (FullRow.conn i false true) := by
        linarith [fullIncidenceMatrix_conn_snd_sum i true y,
          fullProbVec_conn_snd_sum R i true, hm (i - 1) true true]
      have hc00 : (fullIncidenceMatrix n *ᵥ y) (FullRow.conn i false false) =
          R.fullProbVec (FullRow.conn i false false) := by
        linarith [fullIncidenceMatrix_conn_fst_sum i false y,
          fullProbVec_conn_fst_sum R i false, hm i false false]
      cases a <;> cases b <;> assumption

/-- A cyclic system `R` is *noncontextual* if there exists a nonnegative global coupling `h ≥ 0`
on `CyclicState n` satisfying `\mathbf{M}_{(.)}\mathbf{h} = \mathbf{p}_{(.)}^*`. -/
def IsNoncontextual {n : ℕ} [NeZero n] (R : CyclicSystem n) : Prop :=
  ∃ h : CyclicState n → ℝ, (∀ s, 0 ≤ h s) ∧ fullIncidenceMatrix n *ᵥ h = R.fullProbVec

@[simp]
lemma isNoncontextual_iff {n : ℕ} [NeZero n] (R : CyclicSystem n) :
    IsNoncontextual R ↔
      ∃ h : CyclicState n → ℝ, (∀ s, 0 ≤ h s) ∧ fullIncidenceMatrix n *ᵥ h = R.fullProbVec := by
  exact Iff.rfl

/-- A cyclic system is *contextual* if it is not noncontextual. -/
def IsContextual {n : ℕ} [NeZero n] (R : CyclicSystem n) : Prop :=
  ¬ IsNoncontextual R

@[simp]
lemma isContextual_iff {n : ℕ} [NeZero n] (R : CyclicSystem n) :
    IsContextual R ↔ ¬ IsNoncontextual R := by
  exact Iff.rfl

/-- Noncontextuality is equivalent to existence of `h ≥ 0` satisfying the reduced equation
`\mathbf{M}\mathbf{h} = \mathbf{p}^*` and `\mathbf{1}^\top \mathbf{h} = 1`. -/
theorem isNoncontextual_iff_reduced {n : ℕ} [NeZero n] (R : CyclicSystem n) :
    IsNoncontextual R ↔
      ∃ h : CyclicState n → ℝ,
        (∀ s, 0 ≤ h s) ∧ reducedIncidenceMatrix n *ᵥ h = R.reducedProbVec ∧ ∑ s, h s = 1 := by
  simp only [isNoncontextual_iff, fullIncidence_mulVec_eq_iff_reduced]

/-- Feasibility of a split vector `(yPos, yNeg)` in the linear programming task for `\mathrm{CNT}_3`
(`\mathbf{M}(y_+ - y_-) = \mathbf{p}^*`, `\mathbf{1}^\top(y_+ - y_-) = 1`, `y_+, y_- ≥ 0`). -/
def IsCNT3SplitFeasible {n : ℕ} [NeZero n] (R : CyclicSystem n)
    (yPos yNeg : CyclicState n → ℝ) : Prop :=
  (∀ s, 0 ≤ yPos s) ∧ (∀ s, 0 ≤ yNeg s) ∧
  reducedIncidenceMatrix n *ᵥ (yPos - yNeg) = R.reducedProbVec ∧
  ∑ s, (yPos s - yNeg s) = 1

@[simp]
lemma isCNT3SplitFeasible_iff {n : ℕ} [NeZero n] (R : CyclicSystem n)
    (yPos yNeg : CyclicState n → ℝ) :
    IsCNT3SplitFeasible R yPos yNeg ↔
      (∀ s, 0 ≤ yPos s) ∧ (∀ s, 0 ≤ yNeg s) ∧
      reducedIncidenceMatrix n *ᵥ (yPos - yNeg) = R.reducedProbVec ∧
      ∑ s, (yPos s - yNeg s) = 1 := by
  exact Iff.rfl

/-- Feasibility of a signed quasi-coupling `y` in the linear program for `\mathrm{CNT}_3`, i.e.,
`\mathbf{M}_{(.)}\mathbf{y} = \mathbf{p}_{(.)}^*`. -/
def IsCNT3QuasiCoupling {n : ℕ} [NeZero n] (R : CyclicSystem n) (y : CyclicState n → ℝ) : Prop :=
  fullIncidenceMatrix n *ᵥ y = R.fullProbVec

@[simp]
lemma isCNT3QuasiCoupling_iff {n : ℕ} [NeZero n] (R : CyclicSystem n)
    (y : CyclicState n → ℝ) :
    IsCNT3QuasiCoupling R y ↔ fullIncidenceMatrix n *ᵥ y = R.fullProbVec := by
  exact Iff.rfl

/-- Total negative mass `\mathbf{1}^\top \mathbf{y}_-` minimized in the split `\mathrm{CNT}_3`
linear program. -/
def cnt3NegMass {n : ℕ} [NeZero n] (yNeg : CyclicState n → ℝ) : ℝ :=
  ∑ s, yNeg s

@[simp]
lemma cnt3NegMass_apply {n : ℕ} [NeZero n] (yNeg : CyclicState n → ℝ) :
    cnt3NegMass yNeg = ∑ s, yNeg s := by
  rfl

/-- `\ell_1`-norm `\Vert y \Vert_1 = \sum_s |y_s|` on `CyclicState n → ℝ`. -/
def l1Norm {n : ℕ} [NeZero n] (y : CyclicState n → ℝ) : ℝ :=
  ∑ s, |y s|

@[simp]
lemma l1Norm_apply {n : ℕ} [NeZero n] (y : CyclicState n → ℝ) :
    l1Norm y = ∑ s, |y s| := by
  rfl

/-- `\ell_1`-distance `\Vert y - z \Vert_1 = \sum_s |y_s - z_s|` on `CyclicState n → ℝ`. -/
def l1Dist {n : ℕ} [NeZero n] (y z : CyclicState n → ℝ) : ℝ :=
  ∑ s, |y s - z s|

@[simp]
lemma l1Dist_apply {n : ℕ} [NeZero n] (y z : CyclicState n → ℝ) :
    l1Dist y z = ∑ s, |y s - z s| := by
  rfl

/-- The negative probabilities contextuality measure `\mathrm{CNT}_3(\mathcal{R}_n)` defined as the
infimum of `\Vert \mathbf{y} \Vert_1 - 1` over all quasi-couplings `y` of `R`. -/
noncomputable def cnt3 {n : ℕ} [NeZero n] (R : CyclicSystem n) : ℝ :=
  sInf ((fun y : CyclicState n → ℝ ↦ l1Norm y - 1) '' {y | IsCNT3QuasiCoupling R y})

lemma cnt3_def {n : ℕ} [NeZero n] (R : CyclicSystem n) :
    cnt3 R =
      sInf ((fun y : CyclicState n → ℝ ↦ l1Norm y - 1) '' {y | IsCNT3QuasiCoupling R y}) := by
  rfl

/-- A signed quasi-coupling `y` is an optimal solution of the `\mathrm{CNT}_3` linear program if it
is a feasible quasi-coupling and achieves `\Vert \mathbf{y} \Vert_1 - 1 = \mathrm{CNT}_3(R)`. -/
def IsCNT3Optimal {n : ℕ} [NeZero n] (R : CyclicSystem n) (y : CyclicState n → ℝ) : Prop :=
  IsCNT3QuasiCoupling R y ∧ l1Norm y - 1 = cnt3 R

@[simp]
lemma isCNT3Optimal_iff {n : ℕ} [NeZero n] (R : CyclicSystem n) (y : CyclicState n → ℝ) :
    IsCNT3Optimal R y ↔ IsCNT3QuasiCoupling R y ∧ l1Norm y - 1 = cnt3 R := by
  exact Iff.rfl

/-- Optimality of a split pair `(yPos, yNeg)` in the split `\mathrm{CNT}_3` linear program
minimizing `\mathbf{1}^\top \mathbf{y}_-`. -/
def IsCNT3SplitOptimal {n : ℕ} [NeZero n] (R : CyclicSystem n)
    (yPos yNeg : CyclicState n → ℝ) : Prop :=
  IsCNT3SplitFeasible R yPos yNeg ∧
    ∀ uPos uNeg, IsCNT3SplitFeasible R uPos uNeg → cnt3NegMass yNeg ≤ cnt3NegMass uNeg

/-- The convex pyramid `\mathcal{Q}_n` of defective quasi-couplings satisfying
`\mathbf{M}_{(.)}\mathbf{x} ≤ \mathbf{p}_{(.)}^*` and `\mathbf{1}^\top \mathbf{x} ≤ 1`. -/
def quasiCouplingPyramid {n : ℕ} [NeZero n] (R : CyclicSystem n) : Set (CyclicState n → ℝ) :=
  {x | (∀ r, (fullIncidenceMatrix n *ᵥ x) r ≤ R.fullProbVec r) ∧ ∑ s, x s ≤ 1}

@[simp]
lemma mem_quasiCouplingPyramid_iff {n : ℕ} [NeZero n] (R : CyclicSystem n)
    (x : CyclicState n → ℝ) :
    x ∈ quasiCouplingPyramid R ↔
      (∀ r, (fullIncidenceMatrix n *ᵥ x) r ≤ R.fullProbVec r) ∧ ∑ s, x s ≤ 1 := by
  exact Iff.rfl

/-- The pyramid `\mathcal{Q}_n` of defective quasi-couplings is a convex set. -/
theorem convex_quasiCouplingPyramid {n : ℕ} [NeZero n] (R : CyclicSystem n) :
    Convex ℝ (quasiCouplingPyramid R) := by
  intro x hx y hy a b ha hb hab
  rw [mem_quasiCouplingPyramid_iff] at hx hy ⊢
  refine ⟨fun r ↦ ?_, ?_⟩
  · rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.add_apply,
      Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    calc a * (fullIncidenceMatrix n *ᵥ x) r + b * (fullIncidenceMatrix n *ᵥ y) r
      _ ≤ a * R.fullProbVec r + b * R.fullProbVec r :=
        add_le_add (mul_le_mul_of_nonneg_left (hx.1 r) ha) (mul_le_mul_of_nonneg_left (hy.1 r) hb)
      _ = (a + b) * R.fullProbVec r := by ring
      _ = R.fullProbVec r := by rw [hab, one_mul]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    calc a * ∑ s, x s + b * ∑ s, y s
      _ ≤ a * 1 + b * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left hx.2 ha) (mul_le_mul_of_nonneg_left hy.2 hb)
      _ = 1 := by linarith

/-- Feasibility of a defective coupling `z` in the `\mathrm{CNTF}` linear program:
`z ∈ \mathcal{Q}_n` and `z ≥ 0`. -/
def IsCNTFFeasible {n : ℕ} [NeZero n] (R : CyclicSystem n) (z : CyclicState n → ℝ) : Prop :=
  z ∈ quasiCouplingPyramid R ∧ ∀ s, 0 ≤ z s

@[simp]
lemma isCNTFFeasible_iff {n : ℕ} [NeZero n] (R : CyclicSystem n) (z : CyclicState n → ℝ) :
    IsCNTFFeasible R z ↔ z ∈ quasiCouplingPyramid R ∧ ∀ s, 0 ≤ z s := by
  exact Iff.rfl

/-- The contextual fraction `\mathrm{CNTF}(\mathcal{R}_n)` defined as
`1 - \sup \{ \mathbf{1}^\top \mathbf{z} : \mathbf{z} \text{ feasible} \}`. -/
noncomputable def cntf {n : ℕ} [NeZero n] (R : CyclicSystem n) : ℝ :=
  1 - sSup ((fun z : CyclicState n → ℝ ↦ ∑ s, z s) '' {z | IsCNTFFeasible R z})

lemma cntf_def {n : ℕ} [NeZero n] (R : CyclicSystem n) :
    cntf R = 1 - sSup ((fun z : CyclicState n → ℝ ↦ ∑ s, z s) '' {z | IsCNTFFeasible R z}) := by
  rfl

/-- A defective coupling `z` is an optimal solution of the `\mathrm{CNTF}` linear program if it lies
in the intersection of `\mathcal{Q}_n`, the nonnegative orthant, and the slice
`1 - \mathbf{1}^\top \mathbf{z} = \mathrm{CNTF}(R)`. -/
def IsCNTFOptimal {n : ℕ} [NeZero n] (R : CyclicSystem n) (z : CyclicState n → ℝ) : Prop :=
  IsCNTFFeasible R z ∧ 1 - ∑ s, z s = cntf R

@[simp]
lemma isCNTFOptimal_iff {n : ℕ} [NeZero n] (R : CyclicSystem n) (z : CyclicState n → ℝ) :
    IsCNTFOptimal R z ↔ IsCNTFFeasible R z ∧ 1 - ∑ s, z s = cntf R := by
  exact Iff.rfl

lemma IsCNTFFeasible.zero {n : ℕ} [NeZero n] (R : CyclicSystem n) :
    IsCNTFFeasible R 0 := by
  refine ⟨⟨fun r ↦ ?_, ?_⟩, fun _ ↦ le_rfl⟩
  · rw [Matrix.mulVec_zero]
    exact fullProbVec_nonneg R r
  · simp

lemma IsCNTFFeasible.sum_le_one {n : ℕ} [NeZero n] {R : CyclicSystem n}
    {z : CyclicState n → ℝ} (hz : IsCNTFFeasible R z) :
    ∑ s, z s ≤ 1 := by
  exact hz.1.2

lemma IsCNTFFeasible.sum_nonneg {n : ℕ} [NeZero n] {R : CyclicSystem n}
    {z : CyclicState n → ℝ} (hz : IsCNTFFeasible R z) :
    0 ≤ ∑ s, z s := by
  exact Finset.sum_nonneg fun s _ ↦ hz.2 s

lemma IsCNTFFeasible.one_sub_sum_ge_cntf {n : ℕ} [NeZero n] {R : CyclicSystem n}
    {z : CyclicState n → ℝ} (hz : IsCNTFFeasible R z) :
    cntf R ≤ 1 - ∑ s, z s := by
  rw [cntf_def]
  have hle : ∑ s, z s ≤
      sSup ((fun w : CyclicState n → ℝ ↦ ∑ s, w s) '' {w | IsCNTFFeasible R w}) :=
    le_csSup ⟨1, by rintro _ ⟨w, hw, rfl⟩; exact hw.sum_le_one⟩ ⟨z, hz, rfl⟩
  linarith

lemma cntf_nonneg {n : ℕ} [NeZero n] (R : CyclicSystem n) : 0 ≤ cntf R := by
  have hne : ((fun z : CyclicState n → ℝ ↦ ∑ s, z s) '' {z | IsCNTFFeasible R z}).Nonempty :=
    ⟨0, ⟨0, IsCNTFFeasible.zero R, by simp⟩⟩
  have hle : sSup ((fun z : CyclicState n → ℝ ↦ ∑ s, z s) '' {z | IsCNTFFeasible R z}) ≤ 1 :=
    csSup_le hne (by rintro _ ⟨z, hz, rfl⟩; exact hz.sum_le_one)
  rw [cntf_def]
  linarith

lemma cntf_le_one {n : ℕ} [NeZero n] (R : CyclicSystem n) : cntf R ≤ 1 := by
  simpa using (IsCNTFFeasible.zero R).one_sub_sum_ge_cntf

lemma IsCNT3QuasiCoupling.sum_eq_one {n : ℕ} [NeZero n] {R : CyclicSystem n}
    {y : CyclicState n → ℝ} (hy : IsCNT3QuasiCoupling R y) :
    ∑ s, y s = 1 := by
  exact ((fullIncidence_mulVec_eq_iff_reduced R y).mp hy).2

/-- Quasi-couplings of `R` are precisely the points of the pyramid `\mathcal{Q}_n` lying on the
hyperplane `\mathbf{1}^\top \mathbf{y} = 1`. -/
theorem isCNT3QuasiCoupling_iff_mem_pyramid_and_sum_eq_one {n : ℕ} [NeZero n]
    (R : CyclicSystem n) (y : CyclicState n → ℝ) :
    IsCNT3QuasiCoupling R y ↔ y ∈ quasiCouplingPyramid R ∧ ∑ s, y s = 1 := by
  constructor
  · intro hy
    exact ⟨⟨fun r ↦ le_of_eq (congrFun hy r), le_of_eq hy.sum_eq_one⟩, hy.sum_eq_one⟩
  · rintro ⟨⟨hle, _⟩, hsum⟩
    have hm : ∀ i side val,
        (fullIncidenceMatrix n *ᵥ y) (FullRow.margin i side val) =
          R.fullProbVec (FullRow.margin i side val) := by
      intro i side val
      have h0 := hle (FullRow.margin i side false)
      have h1 := hle (FullRow.margin i side true)
      have hlhs := fullIncidenceMatrix_margin_sum i side y
      have hrhs := fullProbVec_margin_sum R i side
      cases val <;> linarith
    ext r
    cases r with
    | margin i side val => exact hm i side val
    | bunch i a b =>
      have h0 := hle (FullRow.bunch i a false)
      have h1 := hle (FullRow.bunch i a true)
      have hlhs := fullIncidenceMatrix_bunch_fst_sum i a y
      have hrhs := fullProbVec_bunch_fst_sum R i a
      have hma := hm i false a
      cases b <;> linarith
    | conn i a b =>
      have h0 := hle (FullRow.conn i a false)
      have h1 := hle (FullRow.conn i a true)
      have hlhs := fullIncidenceMatrix_conn_fst_sum i a y
      have hrhs := fullProbVec_conn_fst_sum R i a
      have hma := hm i false a
      cases b <;> linarith

lemma IsCNT3QuasiCoupling.one_le_l1Norm {n : ℕ} [NeZero n] {R : CyclicSystem n}
    {y : CyclicState n → ℝ} (hy : IsCNT3QuasiCoupling R y) :
    1 ≤ l1Norm y := by
  calc (1 : ℝ) = ∑ s, y s := hy.sum_eq_one.symm
    _ ≤ ∑ s, |y s| := Finset.sum_le_sum fun s _ ↦ le_abs_self (y s)

lemma IsCNT3QuasiCoupling.l1Norm_sub_one_eq_two_mul_neg {n : ℕ} [NeZero n] {R : CyclicSystem n}
    {y : CyclicState n → ℝ} (hy : IsCNT3QuasiCoupling R y) :
    l1Norm y - 1 = 2 * ∑ s, max (-y s) 0 := by
  have hsum : ∑ s, y s = 1 := hy.sum_eq_one
  have habs : ∀ x : ℝ, |x| = x + 2 * max (-x) 0 := by
    intro x
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx, max_eq_right (neg_nonpos.mpr hx)]; ring
    · rw [abs_of_nonpos hx, max_eq_left (neg_nonneg.mpr hx)]; ring
  simp only [l1Norm_apply, habs, Finset.sum_add_distrib, ← Finset.mul_sum, hsum]
  ring

lemma IsCNT3QuasiCoupling.cnt3_le_l1Norm_sub_one {n : ℕ} [NeZero n] {R : CyclicSystem n}
    {y : CyclicState n → ℝ} (hy : IsCNT3QuasiCoupling R y) :
    cnt3 R ≤ l1Norm y - 1 := by
  rw [cnt3_def]
  refine csInf_le ⟨0, ?_⟩ ⟨y, hy, rfl⟩
  rintro _ ⟨w, hw, rfl⟩
  linarith [hw.one_le_l1Norm]

lemma IsCNT3SplitFeasible.toQuasiCoupling {n : ℕ} [NeZero n] {R : CyclicSystem n}
    {yPos yNeg : CyclicState n → ℝ} (h : IsCNT3SplitFeasible R yPos yNeg) :
    IsCNT3QuasiCoupling R (yPos - yNeg) := by
  exact (fullIncidence_mulVec_eq_iff_reduced R (yPos - yNeg)).mpr ⟨h.2.2.1, h.2.2.2⟩

lemma IsCNT3QuasiCoupling.toSplitFeasible {n : ℕ} [NeZero n] {R : CyclicSystem n}
    {y : CyclicState n → ℝ} (hy : IsCNT3QuasiCoupling R y) :
    IsCNT3SplitFeasible R (fun s ↦ max (y s) 0) (fun s ↦ max (-y s) 0) := by
  have hdiff : (fun s ↦ max (y s) 0) - (fun s ↦ max (-y s) 0) = y := by
    funext s
    simp only [Pi.sub_apply]
    rcases le_total 0 (y s) with hs | hs
    · rw [max_eq_left hs, max_eq_right (neg_nonpos.mpr hs), sub_zero]
    · rw [max_eq_right hs, max_eq_left (neg_nonneg.mpr hs), zero_sub, neg_neg]
  obtain ⟨hred, hsum⟩ := (fullIncidence_mulVec_eq_iff_reduced R y).mp hy
  refine ⟨fun _ ↦ le_max_right _ _, fun _ ↦ le_max_right _ _, ?_, ?_⟩
  · rwa [hdiff]
  · simpa [Pi.sub_apply] using (congrArg (fun f : CyclicState n → ℝ ↦ ∑ s, f s) hdiff).trans hsum

/-- Equivalence between optimal split solutions `(yPos, yNeg)` of the `\mathrm{CNT}_3` linear
program and optimal quasi-couplings `y = yPos - yNeg` with disjoint Hahn–Jordan support
(`yNeg s = max (-y s) 0`). -/
theorem isCNT3SplitOptimal_iff {n : ℕ} [NeZero n] (R : CyclicSystem n)
    (yPos yNeg : CyclicState n → ℝ) :
    IsCNT3SplitOptimal R yPos yNeg ↔
      IsCNT3Optimal R (yPos - yNeg) ∧
        yPos = (fun s ↦ max ((yPos - yNeg) s) 0) ∧
        yNeg = (fun s ↦ max (-(yPos - yNeg) s) 0) := by
  constructor
  · rintro ⟨hfeas, hmin⟩
    set y := yPos - yNeg
    have hy : IsCNT3QuasiCoupling R y := hfeas.toQuasiCoupling
    have hsplit_y := hy.toSplitFeasible
    have hle_neg : ∀ s, max (-y s) 0 ≤ yNeg s := by
      intro s
      simp only [y, Pi.sub_apply, neg_sub]
      exact max_le (by linarith [hfeas.1 s]) (hfeas.2.1 s)
    have hsum_eq : ∑ s, max (-y s) 0 = ∑ s, yNeg s := by
      apply le_antisymm (Finset.sum_le_sum fun s _ ↦ hle_neg s)
      exact hmin _ _ hsplit_y
    have hyNeg_eq : yNeg = fun s ↦ max (-y s) 0 := by
      funext s
      by_contra hne
      have hlt : max (-y s) 0 < yNeg s := lt_of_le_of_ne (hle_neg s) (Ne.symm hne)
      have := Finset.sum_lt_sum (fun u _ ↦ hle_neg u) ⟨s, Finset.mem_univ s, hlt⟩
      linarith
    have hyPos_eq : yPos = fun s ↦ max (y s) 0 := by
      funext s
      have hs : yNeg s = max (-y s) 0 := congrFun hyNeg_eq s
      have hys : y s = yPos s - yNeg s := rfl
      rcases le_total 0 (y s) with h0 | h0
      · rw [max_eq_right (neg_nonpos.mpr h0)] at hs
        rw [max_eq_left h0]; linarith
      · rw [max_eq_left (neg_nonneg.mpr h0)] at hs
        rw [max_eq_right h0]; linarith
    refine ⟨⟨hy, ?_⟩, hyPos_eq, hyNeg_eq⟩
    apply le_antisymm _ hy.cnt3_le_l1Norm_sub_one
    rw [cnt3_def]
    refine le_csInf ⟨l1Norm y - 1, ⟨y, hy, rfl⟩⟩ ?_
    rintro _ ⟨w, hw, rfl⟩
    have hw' : IsCNT3QuasiCoupling R w := hw
    have hw_min := hmin _ _ hw'.toSplitFeasible
    dsimp only
    rw [hy.l1Norm_sub_one_eq_two_mul_neg, hw'.l1Norm_sub_one_eq_two_mul_neg]
    simp only [cnt3NegMass_apply] at hw_min
    linarith
  · rintro ⟨⟨hy, hopt⟩, hyPos, hyNeg⟩
    have hfeas : IsCNT3SplitFeasible R yPos yNeg := by
      have hsp := hy.toSplitFeasible
      rwa [← hyPos, ← hyNeg] at hsp
    refine ⟨hfeas, fun uPos uNeg hu ↦ ?_⟩
    let w := uPos - uNeg
    have hw : IsCNT3QuasiCoupling R w := hu.toQuasiCoupling
    have hw_ge : l1Norm (yPos - yNeg) - 1 ≤ l1Norm w - 1 := by
      rw [hopt]; exact hw.cnt3_le_l1Norm_sub_one
    rw [hy.l1Norm_sub_one_eq_two_mul_neg, hw.l1Norm_sub_one_eq_two_mul_neg] at hw_ge
    have hu_le : ∑ s, max (-w s) 0 ≤ ∑ s, uNeg s :=
      Finset.sum_le_sum fun s _ ↦ by
        simp only [w, Pi.sub_apply, neg_sub]
        exact max_le (by linarith [hu.1 s]) (hu.2.1 s)
    rw [cnt3NegMass_apply, cnt3NegMass_apply]
    have hneg_sum : ∑ s, yNeg s = ∑ s, max (-(yPos - yNeg) s) 0 :=
      congrArg (fun f : CyclicState n → ℝ ↦ ∑ s, f s) hyNeg
    linarith

end Papers.arxiv_2305_16574

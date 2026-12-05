module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacek Miękisz, Javad Mohamadichamgavi,
   Raffi Vardanyan, "Small time delay approximation in replicator dynamics", arXiv:2303.08200
   (v1), https://arxiv.org/abs/2303.08200v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.EvolutionaryStability
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul

import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Symmetric Two-Strategy Games and Strategy-Dependent Delayed Replicator Dynamics

This module formalizes Section 2 of Jacek Miękisz, Javad Mohamadichamgavi,
and Raffi Vardanyan, *"Small time delay approximation in replicator dynamics"*
(`arXiv:2303.08200v1`):

- **Symmetric two-strategy payoff matrix and delay-free interior equilibrium**:
  `payoffMatrix a b c d : Matrix (Fin 2) (Fin 2) ℝ` with strategies `0` ($C$) and `1` ($D$),
  expected strategy payoffs `strategyPayoffC` and `strategyPayoffD`, standing interior-equilibrium
  condition `HasUniqueInteriorNash a b c d`, unique interior mixed equilibrium
  `noDelayInteriorEquilibrium a b c d = (b - d) / (b - d + c - a)`, and connection to
  `GameTheory.replicatorVecField`, `GameTheory.IsReplicatorEquilibrium`, and
  `GameTheory.IsEvolutionarilyStableOn`.
- **Discrete-time delayed population dynamics**: `discreteStepC`, `discreteStepD`, and
  `discreteStepTotal` corresponding to Equations (1)–(2).
- **Continuous-time $\varepsilon \to 0$ limit**: rigorous derivation of the coupled delay
  differential equations (3)–(5) for the
  frequency $x(t) = p_C(t) / p(t)$ and strategy population sizes $p_C(t), p_D(t), p(t)$.

## Main declarations

- `Papers.arxiv_2303_08200.payoffMatrix`: payoff matrix
  $\begin{pmatrix} a & b \\ c & d \end{pmatrix}$.
- `Papers.arxiv_2303_08200.strategyPayoffC`, `Papers.arxiv_2303_08200.strategyPayoffD`:
  average payoffs $U_C(x) = a x + b (1 - x)$ and $U_D(x) = c x + d (1 - x)$.
- `Papers.arxiv_2303_08200.HasUniqueInteriorNash`,
  `Papers.arxiv_2303_08200.noDelayInteriorEquilibrium`: standing interior equilibrium condition
  and unique interior stationary state $\bar{x} = (b - d) / (b - d + c - a)$.
- `Papers.arxiv_2303_08200.isReplicatorEquilibrium_payoffMatrix_iff`: equivalence with
  `GameTheory.IsReplicatorEquilibrium` on `Matrix (Fin 2) (Fin 2) ℝ`.
- `Papers.arxiv_2303_08200.discreteStepC`, `Papers.arxiv_2303_08200.discreteStepD`,
  `Papers.arxiv_2303_08200.discreteStepTotal`: discrete-time updates (1)–(2).
- `Papers.arxiv_2303_08200.tendsto_discreteFreqDiffQuot`,
  `Papers.arxiv_2303_08200.tendsto_discretePopDiffQuotC`,
  `Papers.arxiv_2303_08200.tendsto_discretePopDiffQuotD`,
  `Papers.arxiv_2303_08200.tendsto_discreteTotalPopDiffQuot`: continuous-time $\varepsilon \to 0$
  limits (3)–(5).

## Source correspondence

- `smalldelaysBioPhysMath.tex` lines 85–142.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_08200

open Filter Topology

/-! ### Symmetric $2 \times 2$ Payoff Matrix and Delay-Free Replicator Dynamics -/

/-- The symmetric two-strategy payoff matrix
$$U = \begin{pmatrix} a & b \\ c & d \end{pmatrix}$$
with row/column index `0` representing strategy $C$ and `1` representing strategy $D$. -/
noncomputable def payoffMatrix (a b c d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![a, b], ![c, d]]

/-- Definitional unfolding of `payoffMatrix`. -/
theorem payoffMatrix_def (a b c d : ℝ) :
    payoffMatrix a b c d = ![![a, b], ![c, d]] := rfl

@[simp]
theorem payoffMatrix_zero_zero (a b c d : ℝ) : payoffMatrix a b c d 0 0 = a := rfl

@[simp]
theorem payoffMatrix_zero_one (a b c d : ℝ) : payoffMatrix a b c d 0 1 = b := rfl

@[simp]
theorem payoffMatrix_one_zero (a b c d : ℝ) : payoffMatrix a b c d 1 0 = c := rfl

@[simp]
theorem payoffMatrix_one_one (a b c d : ℝ) : payoffMatrix a b c d 1 1 = d := rfl

/-- Average payoff $U_C(x) = a x + b (1 - x)$ received by a player using strategy $C$ when the
population proportion of strategy $C$ is $x$. -/
noncomputable def strategyPayoffC (a b x : ℝ) : ℝ :=
  a * x + b * (1 - x)

/-- Definitional unfolding of `strategyPayoffC`. -/
theorem strategyPayoffC_def (a b x : ℝ) :
    strategyPayoffC a b x = a * x + b * (1 - x) := rfl

/-- Average payoff $U_D(x) = c x + d (1 - x)$ received by a player using strategy $D$ when the
population proportion of strategy $C$ is $x$. -/
noncomputable def strategyPayoffD (c d x : ℝ) : ℝ :=
  c * x + d * (1 - x)

/-- Definitional unfolding of `strategyPayoffD`. -/
theorem strategyPayoffD_def (c d x : ℝ) :
    strategyPayoffD c d x = c * x + d * (1 - x) := rfl

/-- Matrix-vector multiplication `(payoffMatrix a b c d).mulVec ![x, 1 - x] 0` equals
`strategyPayoffC a b x`. -/
@[simp]
theorem payoffMatrix_mulVec_zero (a b c d x : ℝ) :
    (payoffMatrix a b c d).mulVec ![x, 1 - x] 0 = strategyPayoffC a b x := by
  simp [payoffMatrix, strategyPayoffC, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Matrix-vector multiplication `(payoffMatrix a b c d).mulVec ![x, 1 - x] 1` equals
`strategyPayoffD c d x`. -/
@[simp]
theorem payoffMatrix_mulVec_one (a b c d x : ℝ) :
    (payoffMatrix a b c d).mulVec ![x, 1 - x] 1 = strategyPayoffD c d x := by
  simp [payoffMatrix, strategyPayoffD, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Mean population payoff $x U_C(x) + (1 - x) U_D(x)$ equals the quadratic form
`dotProduct ![x, 1 - x] ((payoffMatrix a b c d).mulVec ![x, 1 - x])`. -/
theorem dotProduct_payoffMatrix_mulVec (a b c d x : ℝ) :
    dotProduct ![x, 1 - x] ((payoffMatrix a b c d).mulVec ![x, 1 - x]) =
      x * strategyPayoffC a b x + (1 - x) * strategyPayoffD c d x := by
  simp [dotProduct, Fin.sum_univ_two]

/-- First coordinate of `GameTheory.replicatorVecField (payoffMatrix a b c d) ![x, 1 - x]`. -/
theorem replicatorVecField_payoffMatrix_zero (a b c d x : ℝ) :
    GameTheory.replicatorVecField (payoffMatrix a b c d) ![x, 1 - x] 0 =
      x * (1 - x) * (strategyPayoffC a b x - strategyPayoffD c d x) := by
  rw [GameTheory.replicatorVecField_apply, payoffMatrix_mulVec_zero,
    dotProduct_payoffMatrix_mulVec]
  simp only [Matrix.cons_val_zero]
  ring

/-- Standing assumption of Section 2 guaranteeing a unique interior mixed Nash equilibrium:
either anti-coordination ($a < c$ and $d < b$) or coordination ($c < a$ and $b < d$). -/
def HasUniqueInteriorNash (a b c d : ℝ) : Prop :=
  (a < c ∧ d < b) ∨ (c < a ∧ b < d)

/-- Definitional unfolding of `HasUniqueInteriorNash`. -/
theorem hasUniqueInteriorNash_def (a b c d : ℝ) :
    HasUniqueInteriorNash a b c d = ((a < c ∧ d < b) ∨ (c < a ∧ b < d)) := rfl

/-- The unique interior stationary state $\bar{x} = \frac{b - d}{b - d + c - a}$ of the
delay-free replicator dynamics. -/
noncomputable def noDelayInteriorEquilibrium (a b c d : ℝ) : ℝ :=
  (b - d) / (b - d + c - a)

/-- Definitional unfolding of `noDelayInteriorEquilibrium`. -/
theorem noDelayInteriorEquilibrium_def (a b c d : ℝ) :
    noDelayInteriorEquilibrium a b c d = (b - d) / (b - d + c - a) := rfl

/-- Under `HasUniqueInteriorNash a b c d`, the denominator $b - d + c - a$ is nonzero. -/
theorem HasUniqueInteriorNash.denom_ne_zero {a b c d : ℝ} (h : HasUniqueInteriorNash a b c d) :
    b - d + c - a ≠ 0 := by
  rcases h with ⟨hac, hdb⟩ | ⟨hca, hbd⟩ <;> linarith

/-- Under `HasUniqueInteriorNash a b c d`, the delay-free equilibrium lies strictly in $(0, 1)$. -/
theorem HasUniqueInteriorNash.noDelayInteriorEquilibrium_mem_Ioo {a b c d : ℝ}
    (h : HasUniqueInteriorNash a b c d) :
    noDelayInteriorEquilibrium a b c d ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [noDelayInteriorEquilibrium_def, Set.mem_Ioo]
  rcases h with ⟨hac, hdb⟩ | ⟨hca, hbd⟩
  · constructor
    · exact div_pos (by linarith) (by linarith)
    · rw [div_lt_one (by linarith)]
      linarith
  · constructor
    · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
    · rw [div_lt_one_of_neg (by linarith)]
      linarith

/-- Payoff indifference $U_C(x) = U_D(x)$ characterizes `noDelayInteriorEquilibrium` under
`HasUniqueInteriorNash`. -/
theorem HasUniqueInteriorNash.strategyPayoffC_eq_strategyPayoffD_iff {a b c d x : ℝ}
    (h : HasUniqueInteriorNash a b c d) :
    strategyPayoffC a b x = strategyPayoffD c d x ↔
      x = noDelayInteriorEquilibrium a b c d := by
  have hden : b - d + c - a ≠ 0 := h.denom_ne_zero
  rw [strategyPayoffC_def, strategyPayoffD_def, noDelayInteriorEquilibrium_def]
  constructor
  · intro heq
    rw [eq_div_iff hden]
    linarith
  · intro hx
    have hmul : x * (b - d + c - a) = b - d := by
      rw [hx, div_mul_cancel₀ _ hden]
    linarith

/-- Characterization of delay-free replicator rest points (`GameTheory.IsReplicatorEquilibrium`)
on the two-strategy simplex: $x = 0$, $x = 1$, or $x = \bar{x}$. -/
theorem isReplicatorEquilibrium_payoffMatrix_iff {a b c d x : ℝ}
    (h : HasUniqueInteriorNash a b c d) :
    GameTheory.IsReplicatorEquilibrium (payoffMatrix a b c d) ![x, 1 - x] ↔
      x = 0 ∨ x = 1 ∨ x = noDelayInteriorEquilibrium a b c d := by
  rw [GameTheory.isReplicatorEquilibrium_iff, Fin.forall_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    payoffMatrix_mulVec_zero, payoffMatrix_mulVec_one, dotProduct_payoffMatrix_mulVec]
  rw [← h.strategyPayoffC_eq_strategyPayoffD_iff, strategyPayoffC_def, strategyPayoffD_def]
  constructor
  · rintro ⟨h0, _⟩
    rcases h0 with hx0 | heq
    · exact Or.inl hx0
    · have hfac : (1 - x) * (a * x + b * (1 - x) - (c * x + d * (1 - x))) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with hx1 | hdiff
      · exact Or.inr (Or.inl (by linarith))
      · exact Or.inr (Or.inr (by linarith))
  · rintro (rfl | rfl | heq)
    · exact ⟨Or.inl rfl, Or.inr (by ring)⟩
    · exact ⟨Or.inr (by ring), Or.inl (by ring)⟩
    · refine ⟨Or.inr ?_, Or.inr ?_⟩
      · rw [heq]; ring
      · rw [heq]; ring

/-- **Unique symmetric interior mixed Nash equilibrium (Section 2, line 101)**: under
`HasUniqueInteriorNash a b c d`, an interior strategy profile `(![x, 1 - x], ![x, 1 - x])` with
$x \in (0, 1)$ is a symmetric mixed Nash equilibrium on `GameTheory.simplexSet (Fin 2)` if and
only if $x = \bar{x} = (b - d) / (b - d + c - a)$. -/
theorem isNashEquilibriumOn_payoffMatrix_iff {a b c d x : ℝ}
    (h : HasUniqueInteriorNash a b c d) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    GameTheory.IsNashEquilibriumOn (fun _ ↦ GameTheory.simplexSet (Fin 2))
        (GameTheory.twoPlayerSymmGame (fun i j ↦
          dotProduct i ((payoffMatrix a b c d).mulVec j)))
        (fun _ ↦ ![x, 1 - x]) ↔
      x = noDelayInteriorEquilibrium a b c d := by
  rw [GameTheory.isNashEquilibriumOn_const_twoPlayerSymmGame_iff]
  have hmem : ![x, 1 - x] ∈ GameTheory.simplexSet (Fin 2) := by
    rw [GameTheory.mem_simplexSet_iff, Fin.forall_fin_two, Fin.sum_univ_two]
    exact ⟨⟨le_of_lt hx.1, sub_nonneg.mpr (le_of_lt hx.2)⟩, add_sub_cancel _ _⟩
  rw [and_iff_right hmem]
  constructor
  · intro hle
    have h0 : ![(1 : ℝ), 0] ∈ GameTheory.simplexSet (Fin 2) := by
      rw [GameTheory.mem_simplexSet_iff, Fin.forall_fin_two, Fin.sum_univ_two]
      norm_num
    have h1 : ![(0 : ℝ), 1] ∈ GameTheory.simplexSet (Fin 2) := by
      rw [GameTheory.mem_simplexSet_iff, Fin.forall_fin_two, Fin.sum_univ_two]
      norm_num
    have hc := hle ![(1 : ℝ), 0] h0
    have hd := hle ![(0 : ℝ), 1] h1
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      payoffMatrix_mulVec_zero, payoffMatrix_mulVec_one, one_mul, zero_mul, add_zero,
      zero_add] at hc hd
    have hle' : strategyPayoffC a b x ≤ strategyPayoffD c d x := by
      have hsub : 0 ≤ (1 - x) * (strategyPayoffD c d x - strategyPayoffC a b x) := by
        have : (1 - x) * (strategyPayoffD c d x - strategyPayoffC a b x) =
            (x * strategyPayoffC a b x + (1 - x) * strategyPayoffD c d x) -
              strategyPayoffC a b x := by ring
        linarith
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hsub (by linarith [hx.2]))
    have hge : strategyPayoffD c d x ≤ strategyPayoffC a b x := by
      have hsub : 0 ≤ x * (strategyPayoffC a b x - strategyPayoffD c d x) := by
        have : x * (strategyPayoffC a b x - strategyPayoffD c d x) =
            (x * strategyPayoffC a b x + (1 - x) * strategyPayoffD c d x) -
              strategyPayoffD c d x := by ring
        linarith
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hsub hx.1)
    exact (h.strategyPayoffC_eq_strategyPayoffD_iff).mp (le_antisymm hle' hge)
  · intro heq y hy
    have hindiff : strategyPayoffC a b x = strategyPayoffD c d x :=
      (h.strategyPayoffC_eq_strategyPayoffD_iff).mpr heq
    rw [GameTheory.mem_simplexSet_iff, Fin.forall_fin_two, Fin.sum_univ_two] at hy
    have hy1 : y 1 = 1 - y 0 := by linarith [hy.2]
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      payoffMatrix_mulVec_zero, payoffMatrix_mulVec_one, hy1]
    rw [hindiff]
    ring_nf
    exact le_rfl

/-- In the anti-coordination regime ($a < c$ and $d < b$), the interior state
$(\bar{x}, 1 - \bar{x})$ is an evolutionarily stable strategy on `GameTheory.simplexSet (Fin 2)`.
-/
theorem isEvolutionarilyStableOn_noDelayInteriorEquilibrium {a b c d : ℝ}
    (hac : a < c) (hdb : d < b) :
    GameTheory.IsEvolutionarilyStableOn (GameTheory.simplexSet (Fin 2))
      (fun y z ↦ dotProduct y ((payoffMatrix a b c d).mulVec z))
      ![noDelayInteriorEquilibrium a b c d, 1 - noDelayInteriorEquilibrium a b c d] := by
  have h : HasUniqueInteriorNash a b c d := Or.inl ⟨hac, hdb⟩
  have hmem := h.noDelayInteriorEquilibrium_mem_Ioo
  have hindiff : strategyPayoffC a b (noDelayInteriorEquilibrium a b c d) =
      strategyPayoffD c d (noDelayInteriorEquilibrium a b c d) :=
    (h.strategyPayoffC_eq_strategyPayoffD_iff).mpr rfl
  refine ⟨?_, ?_⟩
  · rw [GameTheory.mem_simplexSet_iff, Fin.forall_fin_two, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨⟨le_of_lt hmem.1, sub_nonneg.mpr (le_of_lt hmem.2)⟩, add_sub_cancel _ _⟩
  · intro y hy hyne
    rw [GameTheory.mem_simplexSet_iff, Fin.forall_fin_two, Fin.sum_univ_two] at hy
    obtain ⟨⟨hy0, _⟩, hysum⟩ := hy
    have hy1 : y 1 = 1 - y 0 := by linarith
    have hy0ne : y 0 ≠ noDelayInteriorEquilibrium a b c d := by
      intro heq
      apply hyne
      ext i
      fin_cases i
      · exact heq
      · simp [hy1, heq]
    set x₀ := noDelayInteriorEquilibrium a b c d
    have hdot_yx₀ : dotProduct y ((payoffMatrix a b c d).mulVec ![x₀, 1 - x₀]) =
        dotProduct ![x₀, 1 - x₀] ((payoffMatrix a b c d).mulVec ![x₀, 1 - x₀]) := by
      simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        payoffMatrix_mulVec_zero, payoffMatrix_mulVec_one, hy1]
      rw [hindiff]
      ring
    refine Or.inr ⟨hdot_yx₀, ?_⟩
    have hdiff : dotProduct ![x₀, 1 - x₀] ((payoffMatrix a b c d).mulVec y) -
        dotProduct y ((payoffMatrix a b c d).mulVec y) =
        (b - d + c - a) * (y 0 - x₀) ^ 2 := by
      simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        payoffMatrix, Matrix.mulVec, hy1,
        Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one]
      have hx₀_eq : x₀ * (b - d + c - a) = b - d :=
        div_mul_cancel₀ _ h.denom_ne_zero
      calc
        x₀ * (a * y 0 + b * (1 - y 0)) + (1 - x₀) * (c * y 0 + d * (1 - y 0)) -
            (y 0 * (a * y 0 + b * (1 - y 0)) + (1 - y 0) * (c * y 0 + d * (1 - y 0)))
          = (y 0 - x₀) * ((b - d + c - a) * y 0 - (b - d)) := by ring
        _ = (y 0 - x₀) * ((b - d + c - a) * y 0 - x₀ * (b - d + c - a)) := by rw [hx₀_eq]
        _ = (b - d + c - a) * (y 0 - x₀) ^ 2 := by ring
    have hpos : 0 < (b - d + c - a) * (y 0 - x₀) ^ 2 :=
      mul_pos (by linarith) (sq_pos_of_ne_zero (sub_ne_zero.mpr hy0ne))
    linarith

/-- **Instability in the coordination regime (Section 2, line 102)**: when $c < a$ and $b < d$,
the interior equilibrium $(\bar{x}, 1 - \bar{x})$ is **not** evolutionarily stable on
`GameTheory.simplexSet (Fin 2)` (every mutant $y \ne \bar{x}$ strictly outperforms it when
played against itself). -/
theorem not_isEvolutionarilyStableOn_noDelayInteriorEquilibrium {a b c d : ℝ}
    (hca : c < a) (hbd : b < d) :
    ¬ GameTheory.IsEvolutionarilyStableOn (GameTheory.simplexSet (Fin 2))
      (fun y z ↦ dotProduct y ((payoffMatrix a b c d).mulVec z))
      ![noDelayInteriorEquilibrium a b c d, 1 - noDelayInteriorEquilibrium a b c d] := by
  intro hess
  have h : HasUniqueInteriorNash a b c d := Or.inr ⟨hca, hbd⟩
  have hmem := h.noDelayInteriorEquilibrium_mem_Ioo
  have hindiff : strategyPayoffC a b (noDelayInteriorEquilibrium a b c d) =
      strategyPayoffD c d (noDelayInteriorEquilibrium a b c d) :=
    (h.strategyPayoffC_eq_strategyPayoffD_iff).mpr rfl
  have hmem1 : ![(1 : ℝ), 0] ∈ GameTheory.simplexSet (Fin 2) := by
    rw [GameTheory.mem_simplexSet_iff, Fin.forall_fin_two, Fin.sum_univ_two]
    norm_num
  have hne : ![(1 : ℝ), 0] ≠
      ![noDelayInteriorEquilibrium a b c d, 1 - noDelayInteriorEquilibrium a b c d] := by
    intro heq
    have h0 := congrFun heq 0
    simp only [Matrix.cons_val_zero] at h0
    linarith [hmem.2]
  have hagainst := hess.against hmem1 hne
  set x₀ := noDelayInteriorEquilibrium a b c d
  have hdot_eq : dotProduct ![(1 : ℝ), 0] ((payoffMatrix a b c d).mulVec ![x₀, 1 - x₀]) =
      dotProduct ![x₀, 1 - x₀] ((payoffMatrix a b c d).mulVec ![x₀, 1 - x₀]) := by
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      payoffMatrix_mulVec_zero, payoffMatrix_mulVec_one, one_mul, zero_mul, add_zero]
    rw [hindiff]
    ring
  have hdot_self : dotProduct ![x₀, 1 - x₀] ((payoffMatrix a b c d).mulVec ![(1 : ℝ), 0]) -
      dotProduct ![(1 : ℝ), 0] ((payoffMatrix a b c d).mulVec ![(1 : ℝ), 0]) =
      (b - d + c - a) * (1 - x₀) ^ 2 := by
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      payoffMatrix, Matrix.mulVec, Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one,
      mul_one, mul_zero, add_zero, one_mul, zero_mul]
    have hx₀_eq : x₀ * (b - d + c - a) = b - d := div_mul_cancel₀ _ h.denom_ne_zero
    calc
      x₀ * a + (1 - x₀) * c - a = (1 - x₀) * (c - a) := by ring
      _ = (1 - x₀) * ((b - d + c - a) - (b - d)) := by ring
      _ = (1 - x₀) * ((b - d + c - a) - x₀ * (b - d + c - a)) := by rw [hx₀_eq]
      _ = (b - d + c - a) * (1 - x₀) ^ 2 := by ring
  have hneg : (b - d + c - a) * (1 - x₀) ^ 2 < 0 :=
    mul_neg_of_neg_of_pos (by linarith) (sq_pos_of_ne_zero (by linarith [hmem.2]))
  rcases hagainst with hlt | ⟨_, hgt⟩
  · linarith
  · linarith

private lemma replicatorVecField_payoffMatrix_eq_mul_sub {a b c d : ℝ}
    (h : HasUniqueInteriorNash a b c d) (x : ℝ) :
    GameTheory.replicatorVecField (payoffMatrix a b c d) ![x, 1 - x] 0 =
      x * (1 - x) * ((b - d + c - a) * (noDelayInteriorEquilibrium a b c d - x)) := by
  have hx₀_eq : noDelayInteriorEquilibrium a b c d * (b - d + c - a) = b - d :=
    div_mul_cancel₀ _ h.denom_ne_zero
  rw [replicatorVecField_payoffMatrix_zero, strategyPayoffC_def, strategyPayoffD_def]
  have hdiff : a * x + b * (1 - x) - (c * x + d * (1 - x)) =
      (b - d + c - a) * (noDelayInteriorEquilibrium a b c d - x) := by
    calc
      a * x + b * (1 - x) - (c * x + d * (1 - x)) = (b - d) - (b - d + c - a) * x := by ring
      _ = noDelayInteriorEquilibrium a b c d * (b - d + c - a) - (b - d + c - a) * x := by
          rw [hx₀_eq]
      _ = (b - d + c - a) * (noDelayInteriorEquilibrium a b c d - x) := by ring
  rw [hdiff]

/-- **Phase-line sign trichotomy for the delay-free replicator vector field (Section 2,
line 102)**:
- in the anti-coordination regime ($a < c, d < b$), `replicatorVecField` is strictly positive on
  $(0, \bar{x})$ and strictly negative on $(\bar{x}, 1)$ (restoring flow toward $\bar{x}$);
- in the coordination regime ($c < a, b < d$), `replicatorVecField` is strictly negative on
  $(0, \bar{x})$ and strictly positive on $(\bar{x}, 1)$ (repelling flow away from $\bar{x}$). -/
theorem replicatorVecField_payoffMatrix_pos_of_antiCoord_lt {a b c d x : ℝ}
    (hac : a < c) (hdb : d < b) (hx0 : 0 < x)
    (hx : x < noDelayInteriorEquilibrium a b c d) :
    0 < GameTheory.replicatorVecField (payoffMatrix a b c d) ![x, 1 - x] 0 := by
  have h : HasUniqueInteriorNash a b c d := Or.inl ⟨hac, hdb⟩
  have hmem := h.noDelayInteriorEquilibrium_mem_Ioo
  rw [replicatorVecField_payoffMatrix_eq_mul_sub h]
  exact mul_pos (mul_pos hx0 (by linarith [hmem.2])) (mul_pos (by linarith) (by linarith))

/-- Anti-coordination restoring sign above $\bar{x}$: `replicatorVecField < 0` on
$(\bar{x}, 1)$. -/
theorem replicatorVecField_payoffMatrix_neg_of_antiCoord_gt {a b c d x : ℝ}
    (hac : a < c) (hdb : d < b) (hx1 : x < 1)
    (hx : noDelayInteriorEquilibrium a b c d < x) :
    GameTheory.replicatorVecField (payoffMatrix a b c d) ![x, 1 - x] 0 < 0 := by
  have h : HasUniqueInteriorNash a b c d := Or.inl ⟨hac, hdb⟩
  have hmem := h.noDelayInteriorEquilibrium_mem_Ioo
  rw [replicatorVecField_payoffMatrix_eq_mul_sub h]
  exact mul_neg_of_pos_of_neg (mul_pos (by linarith [hmem.1]) (by linarith))
    (mul_neg_of_pos_of_neg (by linarith) (by linarith))

/-- Coordination repelling sign below $\bar{x}$: `replicatorVecField < 0` on $(0, \bar{x})$. -/
theorem replicatorVecField_payoffMatrix_neg_of_coord_lt {a b c d x : ℝ}
    (hca : c < a) (hbd : b < d) (hx0 : 0 < x)
    (hx : x < noDelayInteriorEquilibrium a b c d) :
    GameTheory.replicatorVecField (payoffMatrix a b c d) ![x, 1 - x] 0 < 0 := by
  have h : HasUniqueInteriorNash a b c d := Or.inr ⟨hca, hbd⟩
  have hmem := h.noDelayInteriorEquilibrium_mem_Ioo
  rw [replicatorVecField_payoffMatrix_eq_mul_sub h]
  exact mul_neg_of_pos_of_neg (mul_pos hx0 (by linarith [hmem.2]))
    (mul_neg_of_neg_of_pos (by linarith) (by linarith))

/-- Coordination repelling sign above $\bar{x}$: `replicatorVecField > 0` on $(\bar{x}, 1)$. -/
theorem replicatorVecField_payoffMatrix_pos_of_coord_gt {a b c d x : ℝ}
    (hca : c < a) (hbd : b < d) (hx1 : x < 1)
    (hx : noDelayInteriorEquilibrium a b c d < x) :
    0 < GameTheory.replicatorVecField (payoffMatrix a b c d) ![x, 1 - x] 0 := by
  have h : HasUniqueInteriorNash a b c d := Or.inr ⟨hca, hbd⟩
  have hmem := h.noDelayInteriorEquilibrium_mem_Ioo
  rw [replicatorVecField_payoffMatrix_eq_mul_sub h]
  exact mul_pos (mul_pos (by linarith [hmem.1]) (by linarith))
    (mul_pos_of_neg_of_neg (by linarith) (by linarith))

/-! ### Discrete-Time Model with Strategy-Dependent Delays (Equations 1–2) -/

/-- Discrete-time update (Equation 1) for strategy $C$ population size:
$p_C(t + \varepsilon) = (1 - \varepsilon) p_C(t) + \varepsilon p_C(t - \tau_C) U_C(t - \tau_C)$. -/
noncomputable def discreteStepC (a b τC ε : ℝ) (pC x : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 - ε) * pC t + ε * (pC (t - τC) * strategyPayoffC a b (x (t - τC)))

/-- Definitional unfolding of `discreteStepC`. -/
theorem discreteStepC_def (a b τC ε : ℝ) (pC x : ℝ → ℝ) (t : ℝ) :
    discreteStepC a b τC ε pC x t =
      (1 - ε) * pC t + ε * (pC (t - τC) * strategyPayoffC a b (x (t - τC))) := rfl

/-- Discrete-time update (Equation 1) for strategy $D$ population size:
$p_D(t + \varepsilon) = (1 - \varepsilon) p_D(t) + \varepsilon p_D(t - \tau_D) U_D(t - \tau_D)$. -/
noncomputable def discreteStepD (c d τD ε : ℝ) (pD x : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 - ε) * pD t + ε * (pD (t - τD) * strategyPayoffD c d (x (t - τD)))

/-- Definitional unfolding of `discreteStepD`. -/
theorem discreteStepD_def (c d τD ε : ℝ) (pD x : ℝ → ℝ) (t : ℝ) :
    discreteStepD c d τD ε pD x t =
      (1 - ε) * pD t + ε * (pD (t - τD) * strategyPayoffD c d (x (t - τD))) := rfl

/-- Discrete-time update (Equation 2) for total population size
$p(t) = p_C(t) + p_D(t)$:
$p(t + \varepsilon) = (1 - \varepsilon) p(t) + \varepsilon (p_C(t - \tau_C) U_C(t - \tau_C) +
p_D(t - \tau_D) U_D(t - \tau_D))$. -/
noncomputable def discreteStepTotal (a b c d τC τD ε : ℝ) (pC pD x : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 - ε) * (pC t + pD t) +
    ε * (pC (t - τC) * strategyPayoffC a b (x (t - τC)) +
      pD (t - τD) * strategyPayoffD c d (x (t - τD)))

/-- Definitional unfolding of `discreteStepTotal`. -/
theorem discreteStepTotal_def (a b c d τC τD ε : ℝ) (pC pD x : ℝ → ℝ) (t : ℝ) :
    discreteStepTotal a b c d τC τD ε pC pD x t =
      (1 - ε) * (pC t + pD t) +
        ε * (pC (t - τC) * strategyPayoffC a b (x (t - τC)) +
          pD (t - τD) * strategyPayoffD c d (x (t - τD))) := rfl

/-- Summing Equation (1) over $C$ and $D$ yields Equation (2). -/
theorem discreteStepC_add_discreteStepD (a b c d τC τD ε : ℝ) (pC pD x : ℝ → ℝ) (t : ℝ) :
    discreteStepC a b τC ε pC x t + discreteStepD c d τD ε pD x t =
      discreteStepTotal a b c d τC τD ε pC pD x t := by
  rw [discreteStepC_def, discreteStepD_def, discreteStepTotal_def]
  ring

/-! ### Continuous-Time $\varepsilon \to 0$ Limit (Equations 3–5) -/

/-- Exact algebraic identity for the discrete-time frequency difference quotient
$(x(t + \varepsilon) - x(t)) / \varepsilon$ under Equations (1)–(2) when $\varepsilon \ne 0$,
$p(t) \ne 0$, and $p(t + \varepsilon) \ne 0$. -/
theorem discreteFreqDiffQuot_eq (a b c d τC τD ε : ℝ) (pC pD x : ℝ → ℝ) (t : ℝ)
    (hε : ε ≠ 0) (hp : pC t + pD t ≠ 0)
    (hp_eps : discreteStepTotal a b c d τC τD ε pC pD x t ≠ 0)
    (hx : x t = pC t / (pC t + pD t)) :
    (discreteStepC a b τC ε pC x t / discreteStepTotal a b c d τC τD ε pC pD x t - x t) / ε =
      (pC (t - τC) * strategyPayoffC a b (x (t - τC)) * (1 - x t) -
        pD (t - τD) * strategyPayoffD c d (x (t - τD)) * x t) /
        discreteStepTotal a b c d τC τD ε pC pD x t := by
  have h1x : 1 - x t = pD t / (pC t + pD t) := by
    rw [hx, one_sub_div hp]
    ring
  rw [discreteStepTotal_def] at hp_eps
  rw [discreteStepC_def, discreteStepTotal_def, h1x, hx]
  field_simp [hε, hp, hp_eps]
  ring

/-- **Continuous-time frequency delay differential equation (Equation 3)**:
as $\varepsilon \to 0$, the discrete frequency difference quotient converges to
$\bigl(p_C(t - \tau_C) U_C(t - \tau_C)(1 - x(t)) -
p_D(t - \tau_D) U_D(t - \tau_D) x(t)\bigr) / p(t)$. -/
theorem tendsto_discreteFreqDiffQuot (a b c d τC τD : ℝ) (pC pD x : ℝ → ℝ) (t : ℝ)
    (hp : pC t + pD t ≠ 0) (hx : x t = pC t / (pC t + pD t)) :
    Tendsto (fun ε ↦
        (discreteStepC a b τC ε pC x t /
          discreteStepTotal a b c d τC τD ε pC pD x t - x t) / ε)
      (𝓝[≠] 0)
      (𝓝 ((pC (t - τC) * strategyPayoffC a b (x (t - τC)) * (1 - x t) -
        pD (t - τD) * strategyPayoffD c d (x (t - τD)) * x t) / (pC t + pD t))) := by
  have hcont_tot : Continuous (fun ε ↦ discreteStepTotal a b c d τC τD ε pC pD x t) := by
    unfold discreteStepTotal
    fun_prop
  have htot0 : discreteStepTotal a b c d τC τD 0 pC pD x t = pC t + pD t := by
    simp [discreteStepTotal]
  have hlim_tot : Tendsto (fun ε ↦ discreteStepTotal a b c d τC τD ε pC pD x t)
      (𝓝[≠] 0) (𝓝 (pC t + pD t)) := by
    rw [← htot0]
    exact (hcont_tot.tendsto 0).mono_left nhdsWithin_le_nhds
  have hev_ne : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), discreteStepTotal a b c d τC τD ε pC pD x t ≠ 0 :=
    hlim_tot.eventually_ne hp
  have hlim_rhs : Tendsto (fun ε ↦
        (pC (t - τC) * strategyPayoffC a b (x (t - τC)) * (1 - x t) -
          pD (t - τD) * strategyPayoffD c d (x (t - τD)) * x t) /
          discreteStepTotal a b c d τC τD ε pC pD x t)
      (𝓝[≠] 0)
      (𝓝 ((pC (t - τC) * strategyPayoffC a b (x (t - τC)) * (1 - x t) -
        pD (t - τD) * strategyPayoffD c d (x (t - τD)) * x t) / (pC t + pD t))) :=
    tendsto_const_nhds.div hlim_tot hp
  refine hlim_rhs.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hev_ne] with ε hε htot_ne
  exact (discreteFreqDiffQuot_eq a b c d τC τD ε pC pD x t hε hp htot_ne hx).symm

/-- **Continuous-time strategy-$C$ population DDE (Equation 4, `\label{bpieq}` for $i = C$)**:
as $\varepsilon \to 0$, $(p_C(t + \varepsilon) - p_C(t)) / \varepsilon$ converges to
$-p_C(t) + p_C(t - \tau_C) U_C(t - \tau_C)$. -/
theorem tendsto_discretePopDiffQuotC (a b τC : ℝ) (pC x : ℝ → ℝ) (t : ℝ) :
    Tendsto (fun ε ↦ (discreteStepC a b τC ε pC x t - pC t) / ε) (𝓝[≠] 0)
      (𝓝 (-pC t + pC (t - τC) * strategyPayoffC a b (x (t - τC)))) := by
  have hlim : Tendsto (fun _ : ℝ ↦ -pC t + pC (t - τC) * strategyPayoffC a b (x (t - τC)))
      (𝓝[≠] 0) (𝓝 (-pC t + pC (t - τC) * strategyPayoffC a b (x (t - τC)))) :=
    tendsto_const_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [discreteStepC_def]
  have hε' : ε ≠ 0 := hε
  field_simp [hε']
  ring

/-- **Continuous-time strategy-$D$ population DDE (Equation 4, `\label{bpieq}` for $i = D$)**:
as $\varepsilon \to 0$, $(p_D(t + \varepsilon) - p_D(t)) / \varepsilon$ converges to
$-p_D(t) + p_D(t - \tau_D) U_D(t - \tau_D)$. -/
theorem tendsto_discretePopDiffQuotD (c d τD : ℝ) (pD x : ℝ → ℝ) (t : ℝ) :
    Tendsto (fun ε ↦ (discreteStepD c d τD ε pD x t - pD t) / ε) (𝓝[≠] 0)
      (𝓝 (-pD t + pD (t - τD) * strategyPayoffD c d (x (t - τD)))) := by
  have hlim : Tendsto (fun _ : ℝ ↦ -pD t + pD (t - τD) * strategyPayoffD c d (x (t - τD)))
      (𝓝[≠] 0) (𝓝 (-pD t + pD (t - τD) * strategyPayoffD c d (x (t - τD)))) :=
    tendsto_const_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [discreteStepD_def]
  have hε' : ε ≠ 0 := hε
  field_simp [hε']
  ring

/-- **Continuous-time total population DDE (Equation 5)**:
as $\varepsilon \to 0$, $(p(t + \varepsilon) - p(t)) / \varepsilon$ converges to
$-p(t) + p_C(t - \tau_C) U_C(t - \tau_C) + p_D(t - \tau_D) U_D(t - \tau_D)$. -/
theorem tendsto_discreteTotalPopDiffQuot (a b c d τC τD : ℝ) (pC pD x : ℝ → ℝ) (t : ℝ) :
    Tendsto (fun ε ↦ (discreteStepTotal a b c d τC τD ε pC pD x t - (pC t + pD t)) / ε)
      (𝓝[≠] 0)
      (𝓝 (-(pC t + pD t) + pC (t - τC) * strategyPayoffC a b (x (t - τC)) +
        pD (t - τD) * strategyPayoffD c d (x (t - τD)))) := by
  have hlim : Tendsto (fun _ : ℝ ↦
        -(pC t + pD t) + pC (t - τC) * strategyPayoffC a b (x (t - τC)) +
          pD (t - τD) * strategyPayoffD c d (x (t - τD)))
      (𝓝[≠] 0)
      (𝓝 (-(pC t + pD t) + pC (t - τC) * strategyPayoffC a b (x (t - τC)) +
        pD (t - τD) * strategyPayoffD c d (x (t - τD)))) :=
    tendsto_const_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [discreteStepTotal_def]
  have hε' : ε ≠ 0 := hε
  field_simp [hε']
  ring

end Papers.arxiv_2303_08200

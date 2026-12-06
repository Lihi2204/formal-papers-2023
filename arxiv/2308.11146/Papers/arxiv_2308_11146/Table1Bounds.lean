module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ke Chen, Adrian Dumitrescu, Andrzej Lingas,
   "Finding Small Complete Subgraphs Efficiently", arXiv:2308.11146,
   https://arxiv.org/abs/2308.11146. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Arithmetic
public import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.Exponent
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Papers.arxiv_2308_11146.Defs
public import Papers.arxiv_2308_11146.HybridTriangles
public import Papers.arxiv_2308_11146.Constructions
public import Papers.arxiv_2308_11146.RectMatMul
public import Papers.arxiv_2308_11146.RectOmegaAPI
public import Papers.arxiv_2308_11146.SchonhageRect
public import Papers.arxiv_2308_11146.CliqueMethods
public import Papers.arxiv_2308_11146.SmallCliques

import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.NineQuarters
import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.StrassenRank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dominance Intervals, Table 1 Bounds, Counterexamples, and Witnesses

This module formalizes the arboricity dominance intervals `I_j`, edge-count dominance bounds,
concrete examples (`ℓ = 10`, `ℓ = 12`), Table 1 complexity instantiations (`ℓ = 3..16`),
source-note counterexamples, and non-degenerate concrete witnesses for Section 4
(`main.tex:673–940`) of Chen, Dumitrescu, and Lingas, *"Finding Small Complete Subgraphs
Efficiently"* (`arXiv:2308.11146`).

## Main definitions

* `Papers.arxiv_2308_11146.arboricityInterval`: the dominance interval
  `I_j = ((ω - 1) / (j(3 - ω) + 2(ω - 1)), 1/2)` (`main.tex:674`).

## Main results

* `Papers.arxiv_2308_11146.arboricityInterval_dominates`,
  `Papers.arxiv_2308_11146.arboricityInterval_concrete_subintervals`,
  `Papers.arxiv_2308_11146.arboricityInterval_at_two`: strict improvement of General Cases
  (i)–(iii) over both `m^{(jω + r)/2}` and `α^{3j - 2 + r} m` (`main.tex:692–799`).
* `Papers.arxiv_2308_11146.edgeCount_dominates_ell8`,
  `Papers.arxiv_2308_11146.edgeCount_dominates_ell12_ell16`,
  `Papers.arxiv_2308_11146.concrete_examples_ell10_ell12`: edge-count dominance and concrete
  `ℓ = 10, 12` examples (`main.tex:800–801, 886–898, 932–940`).
* `Papers.arxiv_2308_11146.table1_dense_bounds`,
  `Papers.arxiv_2308_11146.table1_ell5_parametric`,
  `Papers.arxiv_2308_11146.table1_sparse_exponents_strict`,
  `Papers.arxiv_2308_11146.table1_arboricity_exponents`: Table 1 complexity bounds for
  `ℓ = 3..16` (`main.tex:812–920`).
* `Papers.arxiv_2308_11146.completeGraph_one_arboricity_eq_zero`,
  `Papers.arxiv_2308_11146.abbreviated_inequality_counterexample_j2`,
  `Papers.arxiv_2308_11146.witness_completeGraph_four`,
  `Papers.arxiv_2308_11146.witness_completeGraph_five`: compiling counterexamples and
  non-degenerate concrete witnesses.
-/

namespace Papers.arxiv_2308_11146

open scoped Finset
open Cslib.Circuits Cslib.Circuits.Arithmetic.MatrixMultiplication

public section

/-! ### 1. Arboricity Intervals `I_j`, Dominance, and Examples (`main.tex:673–801, 886–940`) -/

section DominanceAndIntervals

/-- **Arboricity dominance interval `I_j`** (`main.tex:674`):
`I_j = ((w - 1) / (j * (3 - w) + 2 * (w - 1)), 1 / 2)`. -/
@[expose] noncomputable def arboricityInterval (w : ℝ) (j : ℕ) : Set ℝ :=
  Set.Ioo ((w - 1) / ((j : ℝ) * (3 - w) + 2 * (w - 1))) (1 / 2)

/-- Exact equivalence for the full upper-endpoint inequality (`main.tex:699, 746, 784`):
for `w > 0`, `j ≥ 2`, `r ∈ {0, 1, 2}` with `(j ≥ 3 ∨ r ≥ 1)`,
`((j - 2) x + 1) w + r x < (j w + r) / 2 ↔ x < 1 / 2`. -/
theorem arboricityInterval_lt_half_iff {w x : ℝ} {j r : ℕ}
    (hw : 0 < w) (hjr : 3 ≤ j ∨ 1 ≤ r) (hj : 2 ≤ j) :
    (((j : ℝ) - 2) * x + 1) * w + (r : ℝ) * x < ((j : ℝ) * w + (r : ℝ)) / 2 ↔ x < 1 / 2 := by
  have hpos : 0 < ((j : ℝ) - 2) * w + (r : ℝ) := by
    rcases hjr with hj3 | hr1
    · have hj3R : (3 : ℝ) ≤ j := by exact_mod_cast hj3
      have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      nlinarith
    · have hj2R : (2 : ℝ) ≤ j := by exact_mod_cast hj
      have hr1R : (1 : ℝ) ≤ r := by exact_mod_cast hr1
      nlinarith
  have hdiff : ((j : ℝ) * w + (r : ℝ)) / 2 - ((((j : ℝ) - 2) * x + 1) * w + (r : ℝ) * x) =
      (((j : ℝ) - 2) * w + (r : ℝ)) * (1 / 2 - x) := by ring
  constructor <;> intro h
  · have hmul : 0 < (((j : ℝ) - 2) * w + (r : ℝ)) * (1 / 2 - x) := by linarith
    have : 0 < 1 / 2 - x := (mul_pos_iff_of_pos_left hpos).mp hmul
    linarith
  · have : 0 < (((j : ℝ) - 2) * w + (r : ℝ)) * (1 / 2 - x) := mul_pos hpos (by linarith)
    linarith

/-- **Dominance of General Cases (i)–(iii) on `I_j`** (`main.tex:692–799`):
for `w ∈ [2, 3)`, `j ≥ 2`, `r ∈ ℕ` with `j ≥ 3 ∨ r ≥ 1`, and `x ∈ I_j`, the arboricity-sensitive
exponent `((j - 2) x + 1) w + r x` is strictly smaller than BOTH the sparse bound `(j w + r) / 2`
and the Chiba–Nishizeki bound `(3 j - 2 + r) x + 1`. -/
theorem arboricityInterval_dominates {w x : ℝ} {j r : ℕ}
    (hw2 : 2 ≤ w) (hw3 : w < 3) (hj : 2 ≤ j) (hjr : 3 ≤ j ∨ 1 ≤ r)
    (hx : x ∈ arboricityInterval w j) :
    (((j : ℝ) - 2) * x + 1) * w + (r : ℝ) * x < ((j : ℝ) * w + (r : ℝ)) / 2 ∧
    (((j : ℝ) - 2) * x + 1) * w + (r : ℝ) * x < (3 * (j : ℝ) - 2 + (r : ℝ)) * x + 1 := by
  refine ⟨(arboricityInterval_lt_half_iff (by linarith) hjr hj).mpr hx.2, ?_⟩
  have hdenom : 0 < (j : ℝ) * (3 - w) + 2 * (w - 1) := by
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    nlinarith
  have hlo : (w - 1) < x * ((j : ℝ) * (3 - w) + 2 * (w - 1)) :=
    (div_lt_iff₀ hdenom).mp hx.1
  linarith

/-- **Concrete subintervals of `I_j`** (`main.tex:723–725, 762–764, 794–796`):
for every `w ≤ 2.372`, `(0.344, 0.5) ⊆ I_2`, `(0.297, 0.5) ⊆ I_3`, `(0.262, 0.5) ⊆ I_4`,
and `(0.234, 0.5) ⊆ I_5`. -/
theorem arboricityInterval_concrete_subintervals {w : ℝ} (hw : w ≤ 2.372) :
    Set.Ioo (0.344 : ℝ) 0.5 ⊆ arboricityInterval w 2 ∧
    Set.Ioo (0.297 : ℝ) 0.5 ⊆ arboricityInterval w 3 ∧
    Set.Ioo (0.262 : ℝ) 0.5 ⊆ arboricityInterval w 4 ∧
    Set.Ioo (0.234 : ℝ) 0.5 ⊆ arboricityInterval w 5 := by
  have hsub : ∀ {j : ℕ} {a : ℝ},
      (w - 1) ≤ a * ((j : ℝ) * (3 - w) + 2 * (w - 1)) →
      0 < (j : ℝ) * (3 - w) + 2 * (w - 1) →
      Set.Ioo a 0.5 ⊆ arboricityInterval w j := by
    intro j a hle hden x hx
    refine ⟨lt_of_le_of_lt ((div_le_iff₀ hden).mpr hle) hx.1, ?_⟩
    have : (0.5 : ℝ) = 1 / 2 := by norm_num
    linarith [hx.2]
  refine ⟨hsub ?_ ?_, hsub ?_ ?_, hsub ?_ ?_, hsub ?_ ?_⟩ <;> push_cast <;> linarith

/-- **Exact `I_j` intervals if `ω = 2`** (`main.tex:726–727, 765–766, 797–798`):
`I_2 = (1/4, 1/2)`, `I_3 = (1/5, 1/2)`, `I_4 = (1/6, 1/2)`, `I_5 = (1/7, 1/2)`. -/
theorem arboricityInterval_at_two :
    arboricityInterval 2 2 = Set.Ioo (1 / 4 : ℝ) (1 / 2) ∧
    arboricityInterval 2 3 = Set.Ioo (1 / 5 : ℝ) (1 / 2) ∧
    arboricityInterval 2 4 = Set.Ioo (1 / 6 : ℝ) (1 / 2) ∧
    arboricityInterval 2 5 = Set.Ioo (1 / 7 : ℝ) (1 / 2) := by
  unfold arboricityInterval
  refine ⟨?_, ?_, ?_, ?_⟩ <;> congr 1 <;> norm_num

/-- **Edge-count dominance for `ℓ = 8` (`j = 2`, `main.tex:800–801, 933–936`)**:
for every graph `G` with `m ≥ 1` and every `w ≥ 2`,
`α^{w + 1} * m^{(w + 1)/2} ≤ 2^{(w - 1)/2} * α^2 * m^w`, so the edge-count bound supersedes
`O(α^2 * m^w)` across the entire range of `α`. -/
theorem edgeCount_dominates_ell8 {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hm : 1 ≤ #G.edgeFinset) {w : ℝ} (hw : 2 ≤ w) :
    (arboricity G : ℝ) ^ (w + 1) * (#G.edgeFinset : ℝ) ^ ((w + 1) / 2) ≤
      (2 : ℝ) ^ ((w - 1) / 2) * (arboricity G : ℝ) ^ 2 * (#G.edgeFinset : ℝ) ^ w := by
  set αR : ℝ := (arboricity G : ℝ) with hαR_def
  set mR : ℝ := (#G.edgeFinset : ℝ) with hmR_def
  have hαp : 0 < αR := by rw [hαR_def]; exact_mod_cast arboricity_pos_of_edges_pos G hm
  have hmp : 0 < mR := by rw [hmR_def]; exact_mod_cast hm
  have hα_le : αR ≤ Real.sqrt (2 * mR) :=
    (Nat.cast_le.mpr (arboricity_le_degeneracy G)).trans (degeneracy_le_sqrt_two_mul_edges G)
  have hα_pow : αR ^ (w - 1) ≤ (2 : ℝ) ^ ((w - 1) / 2) * mR ^ ((w - 1) / 2) := by
    calc αR ^ (w - 1)
        ≤ (Real.sqrt (2 * mR)) ^ (w - 1) :=
          Real.rpow_le_rpow hαp.le hα_le (by linarith)
      _ = (2 * mR) ^ ((w - 1) / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
          congr 1; ring
      _ = (2 : ℝ) ^ ((w - 1) / 2) * mR ^ ((w - 1) / 2) :=
          Real.mul_rpow (by norm_num) hmp.le
  have hsplit : αR ^ (w + 1) = αR ^ 2 * αR ^ (w - 1) := by
    rw [← Real.rpow_natCast αR 2, ← Real.rpow_add hαp]
    congr 1; push_cast; ring
  have hm_split : mR ^ ((w - 1) / 2) * mR ^ ((w + 1) / 2) = mR ^ w := by
    rw [← Real.rpow_add hmp]
    congr 1; ring
  calc αR ^ (w + 1) * mR ^ ((w + 1) / 2)
      = αR ^ 2 * (αR ^ (w - 1) * mR ^ ((w + 1) / 2)) := by rw [hsplit]; ring
    _ ≤ αR ^ 2 * (((2 : ℝ) ^ ((w - 1) / 2) * mR ^ ((w - 1) / 2)) * mR ^ ((w + 1) / 2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hα_pow (by positivity)) (by positivity)
    _ = (2 : ℝ) ^ ((w - 1) / 2) * αR ^ 2 * (mR ^ ((w - 1) / 2) * mR ^ ((w + 1) / 2)) := by ring
    _ = (2 : ℝ) ^ ((w - 1) / 2) * αR ^ 2 * mR ^ w := by rw [hm_split]

/-- **Edge-count dominance for `ℓ = 12` (`j = 3`) and `ℓ = 16` (`j = 4`) (`main.tex:937–940`)**:
whenever `α > 0`, `m > 0`, and `α < m ^ ((w - 1) / 4)`:
- `α^{2(w + 1)} * m^{(w + 1)/2} < α^{2w} * m^w` (`j = 3, ℓ = 12`), and
- `α^{3(w + 1)} * m^{(w + 1)/2} < α^{3w + 1} * m^w` (`j = 4, ℓ = 16`). -/
theorem edgeCount_dominates_ell12_ell16 {w α m : ℝ} (hα : 0 < α) (hm : 0 < m)
    (hlt : α < m ^ ((w - 1) / 4)) :
    α ^ (2 * (w + 1)) * m ^ ((w + 1) / 2) < α ^ (2 * w) * m ^ w ∧
    α ^ (3 * (w + 1)) * m ^ ((w + 1) / 2) < α ^ (3 * w + 1) * m ^ w := by
  have hsq : α ^ (2 : ℝ) < m ^ ((w - 1) / 2) := by
    calc α ^ (2 : ℝ)
        < (m ^ ((w - 1) / 4)) ^ (2 : ℝ) := Real.rpow_lt_rpow hα.le hlt (by norm_num)
      _ = m ^ ((w - 1) / 2) := by rw [← Real.rpow_mul hm.le]; congr 1; ring
  have hm_eq : m ^ ((w - 1) / 2) * m ^ ((w + 1) / 2) = m ^ w := by
    rw [← Real.rpow_add hm]; congr 1; ring
  constructor
  · have hα_eq : α ^ (2 * (w + 1)) = α ^ (2 * w) * α ^ (2 : ℝ) := by
      rw [← Real.rpow_add hα]; congr 1; ring
    calc α ^ (2 * (w + 1)) * m ^ ((w + 1) / 2)
        = α ^ (2 * w) * (α ^ (2 : ℝ) * m ^ ((w + 1) / 2)) := by rw [hα_eq]; ring
      _ < α ^ (2 * w) * (m ^ ((w - 1) / 2) * m ^ ((w + 1) / 2)) :=
          mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hsq (by positivity)) (by positivity)
      _ = α ^ (2 * w) * m ^ w := by rw [hm_eq]
  · have hα_eq : α ^ (3 * (w + 1)) = α ^ (3 * w + 1) * α ^ (2 : ℝ) := by
      rw [← Real.rpow_add hα]; congr 1; ring
    calc α ^ (3 * (w + 1)) * m ^ ((w + 1) / 2)
        = α ^ (3 * w + 1) * (α ^ (2 : ℝ) * m ^ ((w + 1) / 2)) := by rw [hα_eq]; ring
      _ < α ^ (3 * w + 1) * (m ^ ((w - 1) / 2) * m ^ ((w + 1) / 2)) :=
          mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hsq (by positivity)) (by positivity)
      _ = α ^ (3 * w + 1) * m ^ w := by rw [hm_eq]

/-- **Concrete examples (`main.tex:886–887, 896–898`)**:
- For `ℓ = 10` with `α = O(m^{3/8})`, `(3/8)(ω + 1) + ω < 3.636`, strictly improving on `O(m^4)`.
- For `ℓ = 12` with `α = O(m^{0.4})`, `1.8 ω < 4.269`, strictly improving on `O(m^{4.744})`. -/
theorem concrete_examples_ell10_ell12 :
    (3 / 8 : ℝ) * (omega ℝ + 1) + omega ℝ < 3.636 ∧
    (1.8 : ℝ) * omega ℝ < 4.269 := by
  have hw := omega_le_nine_quarters ℝ
  constructor <;> linarith

end DominanceAndIntervals

/-! ### 2. Table 1 Instantiated Small-`ℓ` Complexity Bounds (`main.tex:812–920`) -/

section Table1Instantiations

/-- **Table 1 dense complexity bounds (`ℓ = 3, 4, 5`, `main.tex:817–819, 845–863`)**:
unconditional circuit-backed complexity bounds for `ℓ = 3` (`O(n^{2.372})`), `ℓ = 4`
(`O(n^{3.251})`), and `ℓ = 5` (`O(n^{4.220})`, unconditionally improving on `EG04`'s `4.220` via
`β(5) ≤ 4.218`). -/
theorem table1_dense_bounds.{u} :
    (∃ C > (0 : ℝ), ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], 1 ≤ Fintype.card V →
      ∃ (e : Fin (Fintype.card V) ≃ V) (circ : Circuit (arithSignature ℝ) _ _),
        ComputesMatMul ℝ circ ∧
        let A := adjMatReal (G.comap e)
        (∑ i, ∑ j, circ.eval (arithInterpretation ℝ) (matrixInputs ℝ A A)
          (finProdFinEquiv (i, j)) * A j i) = 6 * (#(G.cliqueFinset 3) : ℝ) ∧
        ((circ.size + Fintype.card V ^ 2 : ℕ) : ℝ) ≤ C * (Fintype.card V : ℝ) ^ (2.372 : ℝ)) ∧
    (∃ C > (0 : ℝ), ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], 1 ≤ Fintype.card V →
      let n := Fintype.card V
      ∃ (e₁ : Fin #(G.cliqueFinset 1) ≃ _) (e₂ : Fin #(G.cliqueFinset 1) ≃ _)
        (e₃ : Fin #(G.cliqueFinset 2) ≃ _)
        (circ : Circuit (arithSignature ℝ) (n ^ 1 * n ^ 1 + n ^ 1 * n ^ 2) (n ^ 1 * n ^ 2)),
        #(G.cliqueFinset 1) ≤ n ^ 1 ∧ #(G.cliqueFinset 1) ≤ n ^ 1 ∧ #(G.cliqueFinset 2) ≤ n ^ 2 ∧
        ComputesRectMatMul ℝ circ ∧
        tripartiteCliqueTrace G e₁ e₂ e₃ circ =
          (((4 : ℕ).choose 1 * (1 + 2).choose 1 * #(G.cliqueFinset 4) : ℕ) : ℝ) ∧
        ((circ.size + n ^ 1 * n ^ 2 : ℕ) : ℝ) ≤ C * (n : ℝ) ^ (3.251 : ℝ)) ∧
    (∃ C > (0 : ℝ), ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], 1 ≤ Fintype.card V →
      let n := Fintype.card V
      ∃ (e₁ : Fin #(G.cliqueFinset 1) ≃ _) (e₂ : Fin #(G.cliqueFinset 2) ≃ _)
        (e₃ : Fin #(G.cliqueFinset 2) ≃ _)
        (circ : Circuit (arithSignature ℝ) (n ^ 1 * n ^ 2 + n ^ 2 * n ^ 2) (n ^ 1 * n ^ 2)),
        #(G.cliqueFinset 1) ≤ n ^ 1 ∧ #(G.cliqueFinset 2) ≤ n ^ 2 ∧ #(G.cliqueFinset 2) ≤ n ^ 2 ∧
        ComputesRectMatMul ℝ circ ∧
        tripartiteCliqueTrace G e₁ e₂ e₃ circ =
          (((5 : ℕ).choose 1 * (2 + 2).choose 2 * #(G.cliqueFinset 5) : ℕ) : ℝ) ∧
        ((circ.size + n ^ 1 * n ^ 2 : ℕ) : ℝ) ≤ C * (n : ℝ) ^ (4.220 : ℝ)) := by
  have hw := omega_le_nine_quarters ℝ
  have h3 := itaiRodeh_triangle_complexity.{u} (τ := 2.372) (by linarith)
  have h4 := eisenbrandGrandoni_dense_clique_complexity.{u} (ℓ := 4) (by decide)
    (ε := 0.0005) (by norm_num)
  have h5 := eisenbrandGrandoni_dense_clique_complexity.{u} (ℓ := 5) (by decide)
    (ε := 0.001) (by norm_num)
  have hβ4 : beta ℝ 4 + 0.0005 ≤ 3.251 := by
    have hsq := rectOmega_le_square_block ℝ (p := 1) (q := 1) (r := 2)
      (by norm_num) (by norm_num) (by norm_num)
    have hmin : min (1 : ℝ) (min 1 2) = 1 := by norm_num
    rw [beta_four]; rw [hmin] at hsq; linarith
  have hβ5 : beta ℝ 5 + 0.001 ≤ 4.220 := by
    have h := rectOmega_one_half_one_le ℝ
    rw [beta_five]; linarith
  refine ⟨h3, ?_, ?_⟩
  · obtain ⟨C, hC, hEG⟩ := h4
    refine ⟨C, hC, fun {V} _ _ G _ hn ↦ ?_⟩
    obtain ⟨e₁, e₂, e₃, circ, hP, hQ, hR, hCm, htr, hsz⟩ := hEG G hn
    refine ⟨e₁, e₂, e₃, circ, hP, hQ, hR, hCm, htr, hsz.trans ?_⟩
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hβ4) hC.le
  · obtain ⟨C, hC, hEG⟩ := h5
    refine ⟨C, hC, fun {V} _ _ G _ hn ↦ ?_⟩
    obtain ⟨e₁, e₂, e₃, circ, hP, hQ, hR, hCm, htr, hsz⟩ := hEG G hn
    refine ⟨e₁, e₂, e₃, circ, hP, hQ, hR, hCm, htr, hsz.trans ?_⟩
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hβ5) hC.le

/-- **Parametric `ℓ = 5` dense bound (`main.tex:859–862`)**: any bound `ω(1, 1/2, 1) ≤ u`
(e.g. `u = 2.043` from `[VXXZ24, Table 1]`) yields exact `K_5` counting in `O(n^{2 u + ε})`
time (`O(n^{4.086 + ε})`). -/
theorem table1_ell5_parametric.{u} {u ε : ℝ} (hu : rectOmega ℝ 1 (1 / 2) 1 ≤ u) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], 1 ≤ Fintype.card V →
      let n := Fintype.card V
      ∃ (e₁ : Fin #(G.cliqueFinset 1) ≃ _) (e₂ : Fin #(G.cliqueFinset 2) ≃ _)
        (e₃ : Fin #(G.cliqueFinset 2) ≃ _)
        (circ : Circuit (arithSignature ℝ) (n ^ 1 * n ^ 2 + n ^ 2 * n ^ 2) (n ^ 1 * n ^ 2)),
        #(G.cliqueFinset 1) ≤ n ^ 1 ∧ #(G.cliqueFinset 2) ≤ n ^ 2 ∧ #(G.cliqueFinset 2) ≤ n ^ 2 ∧
        ComputesRectMatMul ℝ circ ∧
        tripartiteCliqueTrace G e₁ e₂ e₃ circ =
          (((5 : ℕ).choose 1 * (2 + 2).choose 2 * #(G.cliqueFinset 5) : ℕ) : ℝ) ∧
        ((circ.size + n ^ 1 * n ^ 2 : ℕ) : ℝ) ≤ C * (n : ℝ) ^ (2 * u + ε) := by
  obtain ⟨C, hC, hEG⟩ := eisenbrandGrandoni_dense_clique_complexity.{u} (ℓ := 5) (by decide) hε
  refine ⟨C, hC, fun {V} _ _ G _ hn ↦ ?_⟩
  obtain ⟨e₁, e₂, e₃, circ, hP, hQ, hR, hCm, htr, hsz⟩ := hEG G hn
  refine ⟨e₁, e₂, e₃, circ, hP, hQ, hR, hCm, htr, hsz.trans ?_⟩
  have hβ5 := beta_five_le_of_rectOmega_one_half ℝ hu
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)) hC.le

/-- **Table 1 sparse exponents (`ℓ = 6, 7, 8, 10, 11, 13, 14, 16`, `main.tex:820–830, 869–919`)**:
for every `ℓ ∈ {6, 7, 8, 10, 11, 13, 14, 16}`, the published Table 1 exponent `e(ℓ)` strictly
exceeds `β(ℓ) / 2`, so `eisenbrandGrandoni_sparse_clique_complexity` yields an unconditional
`O(m^{e(ℓ)})` circuit-backed algorithm. -/
theorem table1_sparse_exponents_strict :
    beta ℝ 6 / 2 < 2.372 ∧
    beta ℝ 7 / 2 < 2.795 ∧
    beta ℝ 8 / 2 < 3.251 ∧
    beta ℝ 10 / 2 < 4 ∧
    beta ℝ 11 / 2 < 4.372 ∧
    beta ℝ 13 / 2 < 5.16 ∧
    beta ℝ 14 / 2 < 5.553 ∧
    beta ℝ 16 / 2 < 6.338 := by
  have hw := omega_le_nine_quarters ℝ
  have hsq : ∀ p q r : ℝ, 0 ≤ p → 0 ≤ q → 0 ≤ r →
      rectOmega ℝ p q r ≤ p + q + r - min p (min q r) * (3 - omega ℝ) :=
    fun p q r hp hq hr ↦ rectOmega_le_square_block ℝ hp hq hr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h6 := beta_three_mul ℝ 2
    norm_num at h6; linarith
  · rw [beta_seven]
    have h := hsq 1 (3 / 2) 1 (by norm_num) (by norm_num) (by norm_num)
    have hm : min (1 : ℝ) (min (3 / 2) 1) = 1 := by norm_num
    rw [hm] at h; linarith
  · rw [beta_eq_rectOmega]
    have h := hsq 2 3 3 (by norm_num) (by norm_num) (by norm_num)
    have hm : min (2 : ℝ) (min 3 3) = 2 := by norm_num
    norm_num at h hm ⊢; linarith
  · rw [beta_eq_rectOmega]
    have h := hsq 3 3 4 (by norm_num) (by norm_num) (by norm_num)
    have hm : min (3 : ℝ) (min 3 4) = 3 := by norm_num
    norm_num at h hm ⊢; linarith
  · rw [beta_eleven]
    have h := rectOmega_one_three_quarters_one_le ℝ
    linarith
  · rw [beta_eq_rectOmega]
    have h := hsq 4 4 5 (by norm_num) (by norm_num) (by norm_num)
    have hm : min (4 : ℝ) (min 4 5) = 4 := by norm_num
    norm_num at h hm ⊢; linarith
  · rw [beta_eq_rectOmega]
    have h := hsq 4 5 5 (by norm_num) (by norm_num) (by norm_num)
    have hm : min (4 : ℝ) (min 5 5) = 4 := by norm_num
    norm_num at h hm ⊢; linarith
  · rw [beta_eq_rectOmega]
    have h := hsq 5 5 6 (by norm_num) (by norm_num) (by norm_num)
    have hm : min (5 : ℝ) (min 5 6) = 5 := by norm_num
    norm_num at h hm ⊢; linarith

/-- **Sharpened Table 1 sparse exponents (`ℓ = 10, 14`)**: `β(10) / 2 ≤ 3.875 < 3.976` and
`β(14) / 2 ≤ 5.5 < 5.552`, covering the tighter `[GU18]`/`[ADW+25]` cutoffs unconditionally. -/
theorem table1_sparse_ell10_ell14_sharpened :
    beta ℝ 10 / 2 < 3.976 ∧ beta ℝ 14 / 2 < 5.552 := by
  have h := table1_exponent_bounds_sharpened ℝ
  exact ⟨by linarith, by linarith⟩

/-- **Parametric `ℓ = 8` sparse bound**: any upper bound `ω(1, 2/3, 1) ≤ u` (so `β(8) ≤ 3 u`,
e.g. `(3 / 2) * u < 3.199` from `[ADW+25]`) yields exact `K_8` counting in
`O(m ^ ((3 * u + ε) / 2))` time via `eisenbrandGrandoni_sparse_clique_complexity`. -/
theorem table1_ell8_parametric.{u} {u ε : ℝ} (hu : rectOmega ℝ 1 (2 / 3) 1 ≤ u) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], 1 ≤ #G.edgeFinset →
      let N := Nat.ceil (2 * Real.sqrt (#G.edgeFinset : ℝ))
      ∃ (e₁ : Fin #(G.cliqueFinset 2) ≃ (G.cliqueFinset 2 : Set (Finset V)))
        (e₂ : Fin #(G.cliqueFinset 3) ≃ (G.cliqueFinset 3 : Set (Finset V)))
        (e₃ : Fin #(G.cliqueFinset 3) ≃ (G.cliqueFinset 3 : Set (Finset V)))
        (circ : Circuit (arithSignature ℝ) (N ^ 2 * N ^ 3 + N ^ 3 * N ^ 3) (N ^ 2 * N ^ 3)),
        #(G.cliqueFinset 2) ≤ N ^ 2 ∧ #(G.cliqueFinset 3) ≤ N ^ 3 ∧
        #(G.cliqueFinset 3) ≤ N ^ 3 ∧ ComputesRectMatMul ℝ circ ∧
        tripartiteCliqueTrace G e₁ e₂ e₃ circ =
          (((8 : ℕ).choose 2 * (3 + 3).choose 3 * #(G.cliqueFinset 8) : ℕ) : ℝ) ∧
        (((G.degeneracy ^ (2 - 2) + 1) * #G.edgeFinset +
          (G.degeneracy ^ (3 - 2) + 1) * #G.edgeFinset +
          (G.degeneracy ^ (3 - 2) + 1) * #G.edgeFinset +
          circ.size + N ^ 2 * N ^ 3 : ℕ) : ℝ) ≤
          C * (#G.edgeFinset : ℝ) ^ ((3 * u + ε) / 2) := by
  obtain ⟨C, hC, hEG⟩ := eisenbrandGrandoni_sparse_clique_complexity.{u} (ℓ := 8) (by decide) hε
  refine ⟨C, hC, fun {V} _ _ G _ hm ↦ ?_⟩
  obtain ⟨e₁, e₂, e₃, circ, hP, hQ, hR, hCm, htr, hsz⟩ := hEG G hm
  refine ⟨e₁, e₂, e₃, circ, hP, hQ, hR, hCm, htr, hsz.trans ?_⟩
  have hβ8 : beta ℝ 8 ≤ 3 * u := by rw [beta_eight]; linarith
  have hmR : (1 : ℝ) ≤ (#G.edgeFinset : ℝ) := by exact_mod_cast hm
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hmR (by linarith)) hC.le

/-- **Table 1 arboricity-sensitive & edge-count numerical exponents (`ℓ = 7..16`,
`main.tex:821–830`)**: choosing `τ = 2.371` (valid unconditionally since `omega ℝ ≤ 9/4 < 2.371`)
satisfies every Table 1 numerical exponent simultaneously (`ℓ = 7..16` general cases and `ℓ = 8,
12, 16` edge-count method). -/
theorem table1_arboricity_exponents :
    omega ℝ < 2.371 ∧
    (2.371 : ℝ) ≤ 2.372 ∧
    (2.371 + 1 : ℝ) ≤ 3.372 ∧
    ((2.371 + 1) / 2 : ℝ) ≤ 1.686 ∧
    (2 * 2.371 : ℝ) ≤ 4.744 ∧
    (2 * (2.371 + 1) : ℝ) ≤ 6.744 ∧
    (2 * 2.371 + 1 : ℝ) ≤ 5.744 ∧
    (2 * 2.371 + 2 : ℝ) ≤ 6.744 ∧
    (3 * 2.371 : ℝ) ≤ 7.116 ∧
    (3 * 2.371 + 1 : ℝ) ≤ 8.115 ∧
    (3 * (2.371 + 1) : ℝ) ≤ 10.115 := by
  have hw := omega_le_nine_quarters ℝ
  refine ⟨by linarith, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

end Table1Instantiations

/-! ### 3. Source-Note Counterexamples and Concrete Non-Degenerate Witnesses -/

section CounterexamplesAndWitnesses

/-- **Source note counterexample (`main.tex:281`)**: the formula `α(K_n) = ⌈n / 2⌉` stated for
complete graphs requires `n ≥ 2`; for `n = 1`, `K_1` has `0` edges, so `α(K_1) = 0 ≠ 1 = ⌈1/2⌉`. -/
theorem completeGraph_one_arboricity_eq_zero :
    arboricity (⊤ : SimpleGraph (Fin 1)) = 0 ∧ (1 + 1) / 2 = 1 := by
  refine ⟨arboricity_eq_zero_iff.mpr ?_, by decide⟩
  ext u v
  have : u = v := Subsingleton.elim u v
  simp [this]

/-- **Source note counterexample (`main.tex:746, 784`)**: in General Cases (ii) and (iii) for
`j = 2` (`ℓ = 7, 8`), the abbreviated intermediate inequality `((j - 2) x + 1) ω < j ω / 2`
simplifies to `ω < ω` and fails for every `x ∈ I_2` (e.g. `x = 0.4`), whereas the full exponent
comparison `((j - 2) x + 1) ω + r x < (j ω + r) / 2` (`r ∈ {1, 2}`) holds strictly and is
equivalent to `x < 1 / 2` (`arboricityInterval_lt_half_iff`). -/
theorem abbreviated_inequality_counterexample_j2 :
    (0.4 : ℝ) ∈ arboricityInterval (omega ℝ) 2 ∧
    ¬ ((((2 : ℕ) : ℝ) - 2) * (0.4 : ℝ) + 1) * omega ℝ < ((2 : ℕ) : ℝ) * omega ℝ / 2 ∧
    ((((2 : ℕ) : ℝ) - 2) * (0.4 : ℝ) + 1) * omega ℝ + 1 * (0.4 : ℝ) <
      (((2 : ℕ) : ℝ) * omega ℝ + 1) / 2 ∧
    ((((2 : ℕ) : ℝ) - 2) * (0.4 : ℝ) + 1) * omega ℝ + 2 * (0.4 : ℝ) <
      (((2 : ℕ) : ℝ) * omega ℝ + 2) / 2 := by
  have hw94 : omega ℝ ≤ 9 / 4 := omega_le_nine_quarters ℝ
  have hmem : (0.4 : ℝ) ∈ arboricityInterval (omega ℝ) 2 :=
    (arboricityInterval_concrete_subintervals (by linarith)).1 (by norm_num)
  refine ⟨hmem, ?_, ?_, ?_⟩
  · push_cast; linarith
  · push_cast; linarith
  · push_cast; linarith

/-- **Concrete non-degenerate witness on `K_4` (`Fin 4`)**: simultaneously verifies
`arboricity K_4 = 2`, `hybridListTrianglesM` returning all `4` triangles in `18 = F(K_4)` steps,
`cliqueAuxGraph K_4 2` having `3` edges (the `3` pairings of `K_4` into two edges), and the
exact Itai–Rodeh trace `tr(A^3) = 24 = 6 * #K_3(K_4)`. -/
theorem witness_completeGraph_four :
    let K4 : SimpleGraph (Fin 4) := ⊤
    arboricity K4 = 2 ∧
    #K4.edgeFinset = 6 ∧
    #(K4.cliqueFinset 3) = 4 ∧
    #(K4.cliqueFinset 4) = 1 ∧
    (hybridListTrianglesM (HybridGraphRep.ofSimpleGraph K4)).ret.length = 4 ∧
    (hybridListTrianglesM (HybridGraphRep.ofSimpleGraph K4)).time = 18 ∧
    #(cliqueAuxGraph K4 2).edgeFinset = 3 ∧
    (∑ u : Fin 4, ∑ v : Fin 4,
      (adjMatReal K4 * adjMatReal K4) u v * adjMatReal K4 v u) = 24 := by
  intro K4
  have hα : arboricity K4 = 2 := by
    have := arboricity_completeGraph (n := 4) (by decide)
    simpa [K4] using this
  have hE : #K4.edgeFinset = 6 := by decide
  have hK3 : #(K4.cliqueFinset 3) = 4 := by decide
  have hK4 : #(K4.cliqueFinset 4) = 1 := by decide
  have hhyb_len : (hybridListTrianglesM (HybridGraphRep.ofSimpleGraph K4)).ret.length = 4 := by
    rw [length_hybridListTrianglesM_eq_card_cliqueFinset_three]
    have hclq : (HybridGraphRep.ofSimpleGraph K4).graph.cliqueFinset 3 = K4.cliqueFinset 3 := by
      ext s
      simp [SimpleGraph.mem_cliqueFinset_iff]
    rw [hclq]
    exact hK3
  have hhyb_time : (hybridListTrianglesM (HybridGraphRep.ofSimpleGraph K4)).time = 18 := by
    rw [hybridListTrianglesM_time_eq_edgeMinDegSum, edgeMinDegSum_eq_sum]
    have hE' : (HybridGraphRep.ofSimpleGraph K4).graph.edgeFinset = K4.edgeFinset := by
      ext e
      simp [SimpleGraph.mem_edgeFinset]
    have h3 : ∀ e ∈ (HybridGraphRep.ofSimpleGraph K4).graph.edgeFinset,
        edgeMinDeg (HybridGraphRep.ofSimpleGraph K4).graph e = 3 := by
      intro e he
      refine Sym2.inductionOn e (fun u v _ ↦ ?_) he
      rw [edgeMinDeg_mk]
      have hd : ∀ w : Fin 4, (HybridGraphRep.ofSimpleGraph K4).graph.degree w = K4.degree w :=
        fun w ↦ by
          rw [← SimpleGraph.card_neighborFinset_eq_degree,
            ← SimpleGraph.card_neighborFinset_eq_degree]
          congr 1; ext x; simp [SimpleGraph.mem_neighborFinset]
      rw [hd u, hd v]
      have hu : K4.degree u = 3 := by fin_cases u <;> decide
      have hv : K4.degree v = 3 := by fin_cases v <;> decide
      rw [hu, hv, min_self]
    rw [Finset.sum_congr rfl h3, Finset.sum_const, hE', hE]
    norm_num
  have haux : #(cliqueAuxGraph K4 2).edgeFinset = 3 := by
    have h2 := two_mul_card_edgeFinset_cliqueAuxGraph K4 (j := 2) (by decide)
    rw [show 2 * 2 = 4 by rfl, hK4] at h2
    have hch : (4 : ℕ).choose 2 = 6 := by decide
    rw [hch] at h2
    omega
  have htr : (∑ u : Fin 4, ∑ v : Fin 4,
      (adjMatReal K4 * adjMatReal K4) u v * adjMatReal K4 v u) = 24 := by
    rw [itaiRodeh_trace_eq K4, hK3]
    norm_num
  exact ⟨hα, hE, hK3, hK4, hhyb_len, hhyb_time, haux, htr⟩

/-- **Concrete non-degenerate witness on `K_5` (`Fin 5`)**: verifies `arboricity K_5 = 3`,
`#E = 10`, `#K_5 = 1`, and the exact tripartite compatibility trace for `(ℓ₁, ℓ₂, ℓ₃) = (1, 2, 2)`
recovering `5.choose 1 * 4.choose 2 * 1 = 30`. -/
theorem witness_completeGraph_five :
    let K5 : SimpleGraph (Fin 5) := ⊤
    arboricity K5 = 3 ∧
    #K5.edgeFinset = 10 ∧
    #(K5.cliqueFinset 5) = 1 ∧
    (∑ C₁ : (K5.cliqueFinset 1 : Set (Finset (Fin 5))),
      ∑ C₃ : (K5.cliqueFinset 2 : Set (Finset (Fin 5))),
        (cliqueCompatMat K5 1 2 * cliqueCompatMat K5 2 2) C₁ C₃ *
          cliqueCompatMat K5 2 1 C₃ C₁) = 30 := by
  intro K5
  have hα : arboricity K5 = 3 := by
    have := arboricity_completeGraph (n := 5) (by decide)
    simpa [K5] using this
  have hE : #K5.edgeFinset = 10 := by decide
  have hK5 : #(K5.cliqueFinset 5) = 1 := by decide
  have htr : (∑ C₁ : (K5.cliqueFinset 1 : Set (Finset (Fin 5))),
      ∑ C₃ : (K5.cliqueFinset 2 : Set (Finset (Fin 5))),
        (cliqueCompatMat K5 1 2 * cliqueCompatMat K5 2 2) C₁ C₃ *
          cliqueCompatMat K5 2 1 C₃ C₁) = 30 := by
    rw [trace_cliqueCompatMat_mul_eq K5 1 2 2, show 1 + 2 + 2 = 5 by rfl, hK5]
    have hch : (4 : ℕ).choose 2 = 6 := by decide
    rw [show 2 + 2 = 4 by rfl, hch]
    norm_num
  exact ⟨hα, hE, hK5, htr⟩

end CounterexamplesAndWitnesses

end

end Papers.arxiv_2308_11146

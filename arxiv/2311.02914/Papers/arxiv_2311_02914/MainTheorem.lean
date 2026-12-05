module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seog-Jin Kim, Xiaopan Lian, "Tight Upper
   Bound on the Clique Size in the Square of 2-Degenerate Graphs", arXiv:2311.02914,
   https://arxiv.org/abs/2311.02914, DOI: https://doi.org/10.1002/jgt.23201. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_02914.Defs
public import Papers.arxiv_2311_02914.TightConstruction
public import Papers.arxiv_2311_02914.NiceBound
public import Papers.arxiv_2311_02914.Discharging
public import Papers.arxiv_2311_02914.FinalStep
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Main Theorems and Joint Non-Vacuity Witnesses

Headline theorems of Seog-Jin Kim and Xiaopan Lian, *"Tight Upper Bound on the Clique Size in the
Square of 2-Degenerate Graphs"* (`arXiv:2311.02914`, Journal of Graph Theory,
DOI: `10.1002/jgt.23201`), together with exact tightness and joint intended-domain non-vacuity
witnesses.

## Main declarations

- `cliqueNum_graphPower_two_le_five_halves`, `cliqueNum_graphPower_two_le_five_halves_rat`,
  `cliqueNum_graphPower_two_le_five_halves_real`: explicit-threshold Theorem `\label{thm:Main}`
  for all `D ≥ squareCliqueThreshold = 3,292,872`.
- `thm_main`, `thm_main_real`: existential Theorem `\label{thm:Main}` (`∃ D₀ > 0, ...`).
- `maxSquareCliqueNum_eq_five_halves`: exact evaluation `f(D) = ⌊5 D / 2⌋` for all
  `D ≥ squareCliqueThreshold`, combining the upper bound with Construction `\cite{HKP}`.
- `thm_main_tight`: tightness of Theorem `\label{thm:Main}` for all `D ≥ squareCliqueThreshold`,
  attaining exact equality `2 * ω(G^2) = 5 * D` for even `D` and `ω(G^2) = ⌊5 D / 2⌋` for all `D`.
- `nonvacuous_thm_main_even`, `nonvacuous_thm_main_odd`, `nonvacuous_thm_cynice`,
  `nonvacuous_thm_CY`: joint intended-domain non-vacuity witnesses on concrete `hkpGraph D` graphs.

## Source correspondence

Corresponds to `Clique-bound-2-generate-graph-Nov6.tex`:
- Theorem `\label{thm:Main}` (lines 183–190): `cliqueNum_graphPower_two_le_five_halves`,
  `cliqueNum_graphPower_two_le_five_halves_rat`, `cliqueNum_graphPower_two_le_five_halves_real`,
  `thm_main`, `thm_main_real`, `maxSquareCliqueNum_eq_five_halves`, `thm_main_tight`.
- Theorems `\label{CY-thm}`, and
  `\label{thm:modify}` are proved in `NiceBound` and `Discharging` and witnessed non-vacuously
  below (noting that the antecedent `5 * D < 2 * f(D)` of `\label{thm:modify}` is vacuously false
  for `D ≥ squareCliqueThreshold` by `maxSquareCliqueNum_eq_five_halves`, as it serves as the
  reductio ad absurdum hypothesis of Section 3).

## Formalization Notes

None in the main theorem statements; see `README.md#formalization-notes` for four intermediate
proof-step and auxiliary-claim discrepancies repaired in `Discharging`, `JStar`, and `FinalStep`.
-/

public section

namespace Papers.arxiv_2311_02914

open SimpleGraph

/-! ### 1. Theorem `thm:Main`: Tight Upper Bound on `ω(G^2)` -/

section MainTheorem

/-- Theorem `\label{thm:Main}` (explicit threshold, integer form): for every `D ≥ D₀ = 3,292,872`
and every finite `2`-degenerate graph `G` with `Δ(G) ≤ D`, we have
`2 * (G.graphPower 2).cliqueNum ≤ 5 * D`, equivalently `(G.graphPower 2).cliqueNum ≤ 5 * D / 2`. -/
theorem cliqueNum_graphPower_two_le_five_halves {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {D : ℕ} (hD : squareCliqueThreshold ≤ D) (hG : G.IsDegenerate 2)
    (hΔ : G.maxDegree ≤ D) : 2 * (G.graphPower 2).cliqueNum ≤ 5 * D := by
  by_contra! hgt
  exact not_exists_counterexample_ge_threshold hD hG hΔ hgt

/-- Theorem `\label{thm:Main}` (explicit threshold, rational form): for every `D ≥ D₀` and every
finite `2`-degenerate graph `G` with `Δ(G) ≤ D`, `ω(G^2) ≤ (5 / 2) D` in `ℚ`. -/
theorem cliqueNum_graphPower_two_le_five_halves_rat {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {D : ℕ} (hD : squareCliqueThreshold ≤ D) (hG : G.IsDegenerate 2)
    (hΔ : G.maxDegree ≤ D) : ((G.graphPower 2).cliqueNum : ℚ) ≤ (5 / 2 : ℚ) * D := by
  have h := cliqueNum_graphPower_two_le_five_halves hD hG hΔ
  have hq : (2 : ℚ) * ((G.graphPower 2).cliqueNum : ℚ) ≤ 5 * (D : ℚ) := by exact_mod_cast h
  linarith

/-- Theorem `\label{thm:Main}` (explicit threshold, real form): for every `D ≥ D₀` and every
finite `2`-degenerate graph `G` with `Δ(G) ≤ D`, `ω(G^2) ≤ (5 / 2) D` in `ℝ`. -/
theorem cliqueNum_graphPower_two_le_five_halves_real {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {D : ℕ} (hD : squareCliqueThreshold ≤ D) (hG : G.IsDegenerate 2)
    (hΔ : G.maxDegree ≤ D) : ((G.graphPower 2).cliqueNum : ℝ) ≤ (5 / 2 : ℝ) * D := by
  have h := cliqueNum_graphPower_two_le_five_halves hD hG hΔ
  have hr : (2 : ℝ) * ((G.graphPower 2).cliqueNum : ℝ) ≤ 5 * (D : ℝ) := by exact_mod_cast h
  linarith

/-- Theorem `\label{thm:Main}` (existential integer form, universe-polymorphic): there exists a
constant `D₀ > 0` such that for every `D ≥ D₀` and every finite `2`-degenerate graph `G` with
`Δ(G) ≤ D`, `2 * (G.graphPower 2).cliqueNum ≤ 5 * D`. -/
theorem thm_main.{u} :
    ∃ D₀ : ℕ, 0 < D₀ ∧ ∀ D : ℕ, D₀ ≤ D →
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.IsDegenerate 2 → G.maxDegree ≤ D → 2 * (G.graphPower 2).cliqueNum ≤ 5 * D :=
  ⟨squareCliqueThreshold, squareCliqueThreshold_pos,
    fun _ hD _ _ _ _ hG hΔ ↦ cliqueNum_graphPower_two_le_five_halves hD hG hΔ⟩

/-- Theorem `\label{thm:Main}` (existential real form, universe-polymorphic): there exists a
constant `D₀ > 0` such that for every `D ≥ D₀` and every finite `2`-degenerate graph `G` with
`Δ(G) ≤ D`, `ω(G^2) ≤ (5 / 2) D`. -/
theorem thm_main_real.{u} :
    ∃ D₀ : ℕ, 0 < D₀ ∧ ∀ D : ℕ, D₀ ≤ D →
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.IsDegenerate 2 → G.maxDegree ≤ D →
          ((G.graphPower 2).cliqueNum : ℝ) ≤ (5 / 2 : ℝ) * D :=
  ⟨squareCliqueThreshold, squareCliqueThreshold_pos,
    fun _ hD _ _ _ _ hG hΔ ↦ cliqueNum_graphPower_two_le_five_halves_real hD hG hΔ⟩

/-- Exact determination of the extremal square-clique number `f(D)` for `D ≥ D₀`: combining
Theorem `\label{thm:Main}` with Construction `\cite{HKP}` gives
`maxSquareCliqueNum D = ⌊5 D / 2⌋`. -/
theorem maxSquareCliqueNum_eq_five_halves {D : ℕ} (hD : squareCliqueThreshold ≤ D) :
    maxSquareCliqueNum D = 5 * D / 2 := by
  classical
  have hD_val : 3292872 ≤ D := squareCliqueThreshold_eq ▸ hD
  refine le_antisymm ?_ ?_
  · obtain ⟨_, G, S, hG, hdeg, hS, hcard, _⟩ :=
      exists_graph_attaining_maxSquareCliqueNum (D := D) (by omega)
    have hΔ : G.maxDegree ≤ D := G.maxDegree_le_of_forall_degree_le D fun v ↦ by simpa using hdeg v
    have hle : maxSquareCliqueNum D ≤ (G.graphPower 2).cliqueNum := hcard ▸ hS.card_le_cliqueNum
    have h5 := cliqueNum_graphPower_two_le_five_halves hD hG hΔ
    omega
  · have hD8 : 8 ≤ D := by omega
    have hle := cliqueNum_graphPower_two_le_maxSquareCliqueNum (D := D) (by omega)
      (hkpGraph_isDegenerate_two D) (by rw [hkpGraph_maxDegree_eq hD8])
    rwa [hkpGraph_cliqueNum_graphPower_two_eq hD8] at hle

/-- Tightness of Theorem `\label{thm:Main}` via Construction `\cite{HKP}`: for every `D ≥ D₀`,
`hkpGraph D` is a finite `2`-degenerate graph with `Δ(hkpGraph D) = D` and
`ω((hkpGraph D)^2) = ⌊5 D / 2⌋` (hence `2 * ω((hkpGraph D)^2) = 5 * D` whenever `D` is even). -/
theorem thm_main_tight {D : ℕ} (hD : squareCliqueThreshold ≤ D) :
    (hkpGraph D).IsDegenerate 2 ∧ (hkpGraph D).maxDegree = D ∧
      ((hkpGraph D).graphPower 2).cliqueNum = 5 * D / 2 ∧
      (Even D → 2 * ((hkpGraph D).graphPower 2).cliqueNum = 5 * D) := by
  have hD8 : 8 ≤ D := by rw [squareCliqueThreshold_eq] at hD; omega
  refine ⟨hkpGraph_isDegenerate_two D, hkpGraph_maxDegree_eq hD8,
    hkpGraph_cliqueNum_graphPower_two_eq hD8, fun ⟨k, hk⟩ ↦ ?_⟩
  rw [hkpGraph_cliqueNum_graphPower_two_eq hD8, hk]
  omega

end MainTheorem

/-! ### 2. Joint Intended-Domain Non-Vacuity Witnesses -/

section NonVacuity

/-- Joint non-vacuity witness for Theorem `\label{thm:Main}` at the even threshold
`D = D₀ = 3,292,872`: `hkpGraph D₀` is `2`-degenerate with `Δ = D₀` and attains exact equality
`2 * ω(G^2) = 5 * D₀` (`ω(G^2) = 8,232,180`). -/
theorem nonvacuous_thm_main_even :
    squareCliqueThreshold ≤ squareCliqueThreshold ∧
      (hkpGraph squareCliqueThreshold).IsDegenerate 2 ∧
      (hkpGraph squareCliqueThreshold).maxDegree = squareCliqueThreshold ∧
      ((hkpGraph squareCliqueThreshold).graphPower 2).cliqueNum = 8232180 ∧
      2 * ((hkpGraph squareCliqueThreshold).graphPower 2).cliqueNum =
        5 * squareCliqueThreshold := by
  have h := thm_main_tight (D := squareCliqueThreshold) le_rfl
  refine ⟨le_rfl, h.1, h.2.1, ?_, h.2.2.2 ⟨1646436, by rw [squareCliqueThreshold_eq]⟩⟩
  rw [h.2.2.1, squareCliqueThreshold_eq]

/-- Joint non-vacuity witness for Theorem `\label{thm:Main}` at the odd degree bound
`D = D₀ + 1 = 3,292,873`: `hkpGraph (D₀ + 1)` is `2`-degenerate with `Δ = D₀ + 1` and achieves
`ω(G^2) = ⌊5 (D₀ + 1) / 2⌋ = 8,232,182`. -/
theorem nonvacuous_thm_main_odd :
    squareCliqueThreshold ≤ squareCliqueThreshold + 1 ∧
      (hkpGraph (squareCliqueThreshold + 1)).IsDegenerate 2 ∧
      (hkpGraph (squareCliqueThreshold + 1)).maxDegree = squareCliqueThreshold + 1 ∧
      ((hkpGraph (squareCliqueThreshold + 1)).graphPower 2).cliqueNum = 8232182 := by
  have h := thm_main_tight (D := squareCliqueThreshold + 1) (Nat.le_succ _)
  refine ⟨Nat.le_succ _, h.1, h.2.1, ?_⟩
  rw [h.2.2.1, squareCliqueThreshold_eq]

/-- Joint non-vacuity witness for Theorem `\label{thm:cynice}` (`NiceBound`): `hkpGraph 8` is a
non-trivial `2`-degenerate graph with `Δ = 8` that is nice with respect to its maximum
square-clique `hkpClique 8` of size `20 = 5 * 8 / 2`. -/
theorem nonvacuous_thm_cynice :
    (hkpGraph 8).IsDegenerate 2 ∧ (hkpGraph 8).maxDegree = 8 ∧
      IsNice (hkpGraph 8) (hkpClique 8 : Set (HKPVertex 8)) ∧
      (hkpClique 8).card = ((hkpGraph 8).graphPower 2).cliqueNum ∧
      2 * ((hkpGraph 8).graphPower 2).cliqueNum = 5 * 8 := by
  have hcl := hkpGraph_cliqueNum_graphPower_two_eq (D := 8) le_rfl
  refine ⟨hkpGraph_isDegenerate_two 8, hkpGraph_maxDegree_eq le_rfl, hkpGraph_isNice 8,
    by rw [card_hkpClique, hcl], by omega⟩

/-- Joint non-vacuity witness for Theorem `\label{CY-thm}` (`Discharging`) at `D = 1729`:
`hkpGraph 1729` satisfies all hypotheses of both parts of `CY-thm` with `Δ = 1729` and
`ω(G^2) = 4322`, while `2 * ω(G^2) = 8644 ≤ 5 * 1729 + 120`. -/
theorem nonvacuous_thm_CY :
    1729 ≤ 1729 ∧ (hkpGraph 1729).IsDegenerate 2 ∧ (hkpGraph 1729).maxDegree = 1729 ∧
      ((hkpGraph 1729).graphPower 2).cliqueNum = 4322 ∧
      2 * ((hkpGraph 1729).graphPower 2).cliqueNum ≤ 5 * 1729 + 120 := by
  have hcl := hkpGraph_cliqueNum_graphPower_two_eq (D := 1729) (by omega)
  refine ⟨le_rfl, hkpGraph_isDegenerate_two 1729, hkpGraph_maxDegree_eq (by omega),
    by omega, by omega⟩

end NonVacuity

end Papers.arxiv_2311_02914

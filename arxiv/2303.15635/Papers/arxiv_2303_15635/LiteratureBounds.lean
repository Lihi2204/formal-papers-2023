module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dheer Noal Desai, "Spectral Turán problems
   for intersecting even cycles", arXiv:2303.15635, https://arxiv.org/abs/2303.15635, DOI:
   https://doi.org/10.1016/j.laa.2023.11.018. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.BipartiteMaxDegree.Basic
public import PaperLib.Combinatorics.ExtremalGraphTheory.BipartiteMaxDegree.ConlonLee
public import PaperLib.Combinatorics.ExtremalGraphTheory.SubdivisionAsymptotics.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2303_15635.Definitions

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Literature Turán Bounds and Template Freeness (`arXiv:2303.15635`)

This module formalizes the positive and repaired external literature Turán bounds cited in
Dheer Noal Desai, *Spectral Turán problems for intersecting even cycles*
(`main.tex`), together with quantitative Alon–Krivelevich–Sudakov
corollaries and repaired cycle–path template-freeness for $F_{n, t_1 + t_2}$, under standard Lean
axioms.

## Main declarations

- **Alon–Krivelevich–Sudakov containment and quantitative bounds**:
  `isContained_of_bipartite_maxDegree_le_avgDegree_repaired`,
  `extremalNumber_bipartite_maxDegree_two_le_aks_exact`,
  `extremalNumber_bipartite_maxDegree_two_le_aks_asymp`,
  `extremalNumber_intersectingEvenCycle_zero`,
  `extremalNumber_intersectingEvenCycle_le_aks_exact`,
  `extremalNumber_intersectingEvenCycle_le_aks_asymp`,
  `extremalNumber_intersectingEvenCycle_le_aks_const`.
- **Conlon–Janzer–Lee and Sudakov–Tomon / Füredi–AKS bounds**:
  `isLittleO_extremalNumber_of_bipartite_maxDegree_free_cycleGraph_four`,
  `tendsto_extremalNumber_div_of_bipartite_maxDegree_free_cycleGraph_four`,
  `exists_const_extremalNumber_le_of_bipartite_maxDegree_le`,
  `isBigO_extremalNumber_of_bipartite_maxDegree_le`.
- **Degree-two bipartite and Conlon–Lee $C_4$-free upper bounds**:
  `exists_const_extremalNumber_le_rpow_three_halves_of_bipartite_maxDegree_two`,
  `exists_const_delta_extremalNumber_le_of_free_cycleGraph_four_deg_le_two`,
  `exists_const_delta_extremalNumber_le_intersectingEvenCycle`.
- **Cycle–path template freeness on $F_{n, t_1 + t_2}$**:
  `free_intersectingEvenCyclePath_const_two_fnkGraph`.

## Source correspondence

Corresponds to `main.tex`:
- `\label{alonturan}` (`lines 77–85`): `isContained_of_bipartite_maxDegree_le_avgDegree_repaired`,
  `extremalNumber_bipartite_maxDegree_two_le_aks_exact`,
  `extremalNumber_bipartite_maxDegree_two_le_aks_asymp`.
- `\label{AKS bounds}` (`lines 87–90`): `extremalNumber_intersectingEvenCycle_zero`,
  `extremalNumber_intersectingEvenCycle_le_aks_exact`,
  `extremalNumber_intersectingEvenCycle_le_aks_asymp`,
  `extremalNumber_intersectingEvenCycle_le_aks_const`.
- `\label{bounds on turan number for max degree r no C4}` (`lines 96–101`):
  `isLittleO_extremalNumber_of_bipartite_maxDegree_free_cycleGraph_four`,
  `tendsto_extremalNumber_div_of_bipartite_maxDegree_free_cycleGraph_four`.
- `\label{No C4 bounds on turan number for max degree r}` (`lines 105–109`):
  `exists_const_extremalNumber_le_of_bipartite_maxDegree_le`,
  `isBigO_extremalNumber_of_bipartite_maxDegree_le`.
- `\label{extremal containing C4}` (`lines 334–339`),
  `\label{bounds on turan number for 1-subdivisions}` (`lines 341–346`), and
  `\label{extremal not containing C4}` (`lines 349–355`):
  `exists_const_extremalNumber_le_rpow_three_halves_of_bipartite_maxDegree_two`,
  `exists_const_delta_extremalNumber_le_of_free_cycleGraph_four_deg_le_two`,
  `exists_const_delta_extremalNumber_le_intersectingEvenCycle`.
- `\label{theorem intersecting even cycles and paths 4 vert}` (`lines 161–165`):
  `free_intersectingEvenCyclePath_const_two_fnkGraph`.

## Formalization Notes

Statement discrepancies and sharp counterexamples for literal source formulations are formalized
in `Papers.arxiv_2303_15635.SourceErrata` and documented in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2303_15635

open Asymptotics Filter Finset SimpleGraph
open scoped Topology

/-! ### 1. Alon–Krivelevich–Sudakov Containment and Quantitative Turán Bounds -/

section AlonTuranAndAKS

/-- Repaired Alon–Krivelevich–Sudakov containment criterion: if `H` is bipartite on `(A, B)`
covering `W` with `1 ≤ r`, `r ≤ #A`, and `H.degree y ≤ r` for all `y ∈ B`, and `G` on `n ≥ 1`
vertices has average degree `d = 2 * #G.edgeFinset / n` satisfying
`d ^ r / n ^ (r - 1) - choose n r * ((#A + #B - 1) / n) ^ r > #A - 1`, then `H ⊑ G`. -/
theorem isContained_of_bipartite_maxDegree_le_avgDegree_repaired {W V : Type*}
    [Fintype W] [Fintype V] {H : SimpleGraph W} [DecidableRel H.Adj]
    {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Finset W}
    (hBip : H.IsBipartiteWith (A : Set W) (B : Set W))
    (hcov : (A : Set W) ∪ (B : Set W) = Set.univ)
    {r : ℕ} (hr1 : 1 ≤ r) (hra : r ≤ #A) (hdeg : ∀ y ∈ B, H.degree y ≤ r)
    (hn : 1 ≤ Fintype.card V)
    (hineq : (2 * (#G.edgeFinset : ℝ) / (Fintype.card V : ℝ)) ^ r /
        (Fintype.card V : ℝ) ^ (r - 1) -
      ((Fintype.card V).choose r : ℝ) *
        (((#A + #B - 1 : ℕ) : ℝ) / (Fintype.card V : ℝ)) ^ r > (#A : ℝ) - 1) : H ⊑ G :=
  isContained_of_bipartite_maxDegree_le_avgDegree hBip hcov hr1 hra hdeg hn hineq

/-- Quantitative `r = 2` Alon–Krivelevich–Sudakov upper bound for any bipartite graph `H` on
`(A, B)` covering `W` with `2 ≤ #A` and maximum right degree at most `2`: for `1 ≤ n`,
`ex(n, H) ≤ (1 / 2) * √((#A - 1) + (#A + #B - 1)^2 / 2 - (#A + #B - 1)^2 / (2n)) * n^(3/2)`. -/
theorem extremalNumber_bipartite_maxDegree_two_le_aks_exact {W : Type*} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {A B : Finset W}
    (hBip : H.IsBipartiteWith (A : Set W) (B : Set W))
    (hcov : (A : Set W) ∪ (B : Set W) = Set.univ)
    (hA2 : 2 ≤ #A) (hdeg : ∀ y ∈ B, H.degree y ≤ 2) {n : ℕ} (hn : 1 ≤ n) :
    (extremalNumber n H : ℝ) ≤
      (1 / 2 : ℝ) * Real.sqrt (((#A : ℝ) - 1) +
        (((#A + #B - 1 : ℕ) : ℝ)) ^ 2 / 2 -
        (((#A + #B - 1 : ℕ) : ℝ)) ^ 2 / (2 * (n : ℝ))) *
      (n : ℝ) ^ ((3 : ℝ) / 2) := by
  let s : ℝ := ((#A + #B - 1 : ℕ) : ℝ)
  have hA1 : (1 : ℝ) ≤ (#A : ℝ) := by exact_mod_cast (by omega : 1 ≤ #A)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hrad_nonneg : 0 ≤ ((#A : ℝ) - 1) + s ^ 2 / 2 - s ^ 2 / (2 * (n : ℝ)) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    have hdiv : s ^ 2 / (2 * (n : ℝ)) ≤ s ^ 2 / 2 := by
      gcongr
      linarith
    linarith
  have hrhs_nonneg : 0 ≤ (1 / 2 : ℝ) *
      Real.sqrt (((#A : ℝ) - 1) + s ^ 2 / 2 - s ^ 2 / (2 * (n : ℝ))) *
      (n : ℝ) ^ ((3 : ℝ) / 2) := by
    positivity
  conv_lhs => rw [← Fintype.card_fin n]
  rw [extremalNumber_le_iff_of_nonneg (V := Fin n) _ hrhs_nonneg]
  intro G _ hfree
  have hnot : ¬ ((2 * (#G.edgeFinset : ℝ) / (Fintype.card (Fin n) : ℝ)) ^ 2 /
      (Fintype.card (Fin n) : ℝ) ^ (2 - 1) -
    ((Fintype.card (Fin n)).choose 2 : ℝ) *
      (s / (Fintype.card (Fin n) : ℝ)) ^ 2 > (#A : ℝ) - 1) := fun hgt ↦
    hfree (isContained_of_bipartite_maxDegree_le_avgDegree_repaired hBip hcov (r := 2)
      (by omega) hA2 hdeg (by rw [Fintype.card_fin]; exact hn) hgt)
  rw [Fintype.card_fin] at hnot
  have hchoose : (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    rw [Nat.choose_two_right]
    have hdvd : 2 ∣ n * (n - 1) := (Nat.even_mul_pred_self n).two_dvd
    rw [Nat.cast_div hdvd (by norm_num), Nat.cast_mul, Nat.cast_sub hn, Nat.cast_one,
      Nat.cast_ofNat]
  rw [hchoose, show 2 - 1 = 1 by rfl, pow_one] at hnot
  have hle : (2 * (#G.edgeFinset : ℝ) / (n : ℝ)) ^ 2 / (n : ℝ) -
      ((n : ℝ) * ((n : ℝ) - 1) / 2) * (s / (n : ℝ)) ^ 2 ≤ (#A : ℝ) - 1 :=
    not_lt.mp hnot
  have hid1 : (n : ℝ) * ((n : ℝ) - 1) / 2 * (s / (n : ℝ)) ^ 2 =
      s ^ 2 / 2 - s ^ 2 / (2 * (n : ℝ)) := by
    field_simp [hn_pos.ne']
  have hid2 : (2 * (#G.edgeFinset : ℝ) / (n : ℝ)) ^ 2 / (n : ℝ) =
      4 * (#G.edgeFinset : ℝ) ^ 2 / (n : ℝ) ^ 3 := by
    field_simp [hn_pos.ne']
    ring
  rw [hid1, hid2] at hle
  have hsq : (#G.edgeFinset : ℝ) ^ 2 ≤
      (1 / 4 : ℝ) * (((#A : ℝ) - 1) + s ^ 2 / 2 - s ^ 2 / (2 * (n : ℝ))) * (n : ℝ) ^ 3 := by
    have h4 : 4 * (#G.edgeFinset : ℝ) ^ 2 ≤
        (((#A : ℝ) - 1) + s ^ 2 / 2 - s ^ 2 / (2 * (n : ℝ))) * (n : ℝ) ^ 3 := by
      have hdiv := (div_le_iff₀ (pow_pos hn_pos 3)).mp (by linarith :
        4 * (#G.edgeFinset : ℝ) ^ 2 / (n : ℝ) ^ 3 ≤
          ((#A : ℝ) - 1) + s ^ 2 / 2 - s ^ 2 / (2 * (n : ℝ)))
      linarith
    linarith
  have hrhs_sq : ((1 / 2 : ℝ) *
      Real.sqrt (((#A : ℝ) - 1) + s ^ 2 / 2 - s ^ 2 / (2 * (n : ℝ))) *
      (n : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 =
      (1 / 4 : ℝ) * (((#A : ℝ) - 1) + s ^ 2 / 2 - s ^ 2 / (2 * (n : ℝ))) * (n : ℝ) ^ 3 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hrad_nonneg,
      ← Real.rpow_natCast ((n : ℝ) ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul hn_pos.le]
    norm_num
  exact le_of_pow_le_pow_left₀ (by norm_num) hrhs_nonneg (hsq.trans_eq hrhs_sq.symm)

/-- Asymptotic `O(1 / n)` form of the `r = 2` Alon–Krivelevich–Sudakov bound for bipartite graphs
`H` on `(A, B)` with `2 ≤ #A` and maximum right degree at most `2`. -/
theorem extremalNumber_bipartite_maxDegree_two_le_aks_asymp {W : Type*} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {A B : Finset W}
    (hBip : H.IsBipartiteWith (A : Set W) (B : Set W))
    (hcov : (A : Set W) ∪ (B : Set W) = Set.univ)
    (hA2 : 2 ≤ #A) (hdeg : ∀ y ∈ B, H.degree y ≤ 2) :
    ∃ f : ℕ → ℝ, (f =O[atTop] fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) ∧
      ∀ n : ℕ, 1 ≤ n →
        (extremalNumber n H : ℝ) ≤
          (1 / 2 : ℝ) * Real.sqrt (((#A : ℝ) - 1) +
            (((#A + #B - 1 : ℕ) : ℝ)) ^ 2 / 2 - f n) * (n : ℝ) ^ ((3 : ℝ) / 2) := by
  let C : ℝ := (((#A + #B - 1 : ℕ) : ℝ)) ^ 2 / 2
  refine ⟨fun n : ℕ ↦ C / (n : ℝ), ?_, fun n hn ↦ ?_⟩
  · refine Asymptotics.IsBigO.of_bound (|C| + 1) (Filter.Eventually.of_forall fun n ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, one_div, abs_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr (abs_nonneg _))
  · have h := extremalNumber_bipartite_maxDegree_two_le_aks_exact hBip hcov hA2 hdeg hn
    simpa only [C, div_div, mul_comm (2 : ℝ) (n : ℝ)] using h

/-- At order `n = 0`, `extremalNumber 0 (intersectingEvenCycle k) = 0`. -/
theorem extremalNumber_intersectingEvenCycle_zero {t : ℕ} (k : Fin t → ℕ) :
    extremalNumber 0 (intersectingEvenCycle k) = 0 := by
  refine Nat.eq_zero_of_le_zero ?_
  rw [← Fintype.card_fin 0, extremalNumber_le_iff]
  intro G _ _
  have hle := G.card_edgeFinset_le_card_choose_two
  simp only [Fintype.card_fin, Nat.choose_zero_succ] at hle
  exact hle

/-- Quantitative Alon–Krivelevich–Sudakov upper bound for intersecting even cycles: for `1 ≤ t`,
`∀ i, 2 ≤ k i`, and `1 ≤ n`,
`ex(n, C_{2k₁,…,2k_t}) ≤ (1/2) * √(κ + (2κ + t)^2 / 2 - (2κ + t)^2 / (2n)) * n^(3/2)`. -/
theorem extremalNumber_intersectingEvenCycle_le_aks_exact {t : ℕ} (ht : 1 ≤ t)
    {k : Fin t → ℕ} (hk : ∀ i, 2 ≤ k i) {n : ℕ} (hn : 1 ≤ n) :
    (extremalNumber n (intersectingEvenCycle k) : ℝ) ≤
      (1 / 2 : ℝ) * Real.sqrt ((kappaVal k : ℝ) +
        (2 * (kappaVal k : ℝ) + (t : ℝ)) ^ 2 / 2 -
        (2 * (kappaVal k : ℝ) + (t : ℝ)) ^ 2 / (2 * (n : ℝ))) *
      (n : ℝ) ^ ((3 : ℝ) / 2) := by
  have hκ1 : 1 ≤ kappaVal k := ht.trans (le_kappaVal_of_two_le hk)
  have hbip := isBipartiteWith_intersectingEvenCycle k
  have hA : #(iecEvenPart k) = kappaVal k + 1 := card_iecEvenPart hk
  have hB : #(iecOddPart k) = kappaVal k + t := card_iecOddPart hk
  have hdeg : ∀ y ∈ iecOddPart k, (intersectingEvenCycle k).degree y ≤ 2 := fun y hy ↦
    (degree_intersectingEvenCycle_oddPart hk hy).le
  have h := extremalNumber_bipartite_maxDegree_two_le_aks_exact hbip.1 hbip.2
    (by rw [hA]; omega) hdeg hn
  have hab : (((#(iecEvenPart k) + #(iecOddPart k) - 1 : ℕ) : ℝ)) =
      2 * (kappaVal k : ℝ) + (t : ℝ) := by
    rw [hA, hB, show kappaVal k + 1 + (kappaVal k + t) - 1 = 2 * kappaVal k + t by omega]
    push_cast
    ring
  have hcastA : (#(iecEvenPart k) : ℝ) - 1 = (kappaVal k : ℝ) := by
    rw [hA]
    push_cast
    ring
  rwa [hab, hcastA] at h

/-- Asymptotic `O(1 / n)` form of the Alon–Krivelevich–Sudakov bound for intersecting even cycles:
there exists `f =O[atTop] (fun n ↦ 1 / n)` (explicitly `f n = (2κ + t)^2 / (2n)`) giving the upper
bound for all `1 ≤ n`. -/
theorem extremalNumber_intersectingEvenCycle_le_aks_asymp {t : ℕ} (ht : 1 ≤ t)
    {k : Fin t → ℕ} (hk : ∀ i, 2 ≤ k i) :
    ∃ f : ℕ → ℝ, (f =O[atTop] fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) ∧
      ∀ n : ℕ, 1 ≤ n →
        (extremalNumber n (intersectingEvenCycle k) : ℝ) ≤
          (1 / 2 : ℝ) * Real.sqrt ((kappaVal k : ℝ) +
            (2 * (kappaVal k : ℝ) + (t : ℝ)) ^ 2 / 2 - f n) * (n : ℝ) ^ ((3 : ℝ) / 2) := by
  let C : ℝ := (2 * (kappaVal k : ℝ) + (t : ℝ)) ^ 2 / 2
  refine ⟨fun n : ℕ ↦ C / (n : ℝ), ?_, fun n hn ↦ ?_⟩
  · refine Asymptotics.IsBigO.of_bound (|C| + 1) (Filter.Eventually.of_forall fun n ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, one_div, abs_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr (abs_nonneg _))
  · have h := extremalNumber_intersectingEvenCycle_le_aks_exact ht hk hn
    simpa only [C, div_div, mul_comm (2 : ℝ) (n : ℝ)] using h

/-- Constant-coefficient Alon–Krivelevich–Sudakov upper bound for intersecting even cycles, valid
for every `n : ℕ` (including `n = 0`). -/
theorem extremalNumber_intersectingEvenCycle_le_aks_const {t : ℕ} (ht : 1 ≤ t)
    {k : Fin t → ℕ} (hk : ∀ i, 2 ≤ k i) (n : ℕ) :
    (extremalNumber n (intersectingEvenCycle k) : ℝ) ≤
      (1 / 2 : ℝ) * Real.sqrt ((kappaVal k : ℝ) +
        (2 * (kappaVal k : ℝ) + (t : ℝ)) ^ 2 / 2) * (n : ℝ) ^ ((3 : ℝ) / 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [extremalNumber_intersectingEvenCycle_zero, Nat.cast_zero, Real.zero_rpow (by norm_num),
      mul_zero]
  · refine (extremalNumber_intersectingEvenCycle_le_aks_exact ht hk hn).trans ?_
    gcongr
    have hnonneg : 0 ≤ (2 * (kappaVal k : ℝ) + (t : ℝ)) ^ 2 / (2 * (n : ℝ)) := by positivity
    linarith

end AlonTuranAndAKS

/-! ### 2. Conlon–Janzer–Lee and Sudakov–Tomon / Füredi–AKS Bounds -/

section ConlonJanzerLeeAndSudakovTomon

/-- Repaired Conlon–Janzer–Lee theorem (`IsLittleO` form): for `2 ≤ r` and any `C_4`-free
bipartite graph `H` on `(A, B)` covering `W` with `H.degree y ≤ r` for all `y ∈ B`,
`ex(n, H) = o(n ^ (2 - 1 / r))`. -/
theorem isLittleO_extremalNumber_of_bipartite_maxDegree_free_cycleGraph_four
    {W : Type*} [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj] {A B : Finset W}
    (hBip : H.IsBipartiteWith (A : Set W) (B : Set W))
    (hcov : (A : Set W) ∪ (B : Set W) = Set.univ)
    {r : ℕ} (hr : 2 ≤ r) (hdeg : ∀ y ∈ B, H.degree y ≤ r)
    (hfree : (cycleGraph 4).Free H) :
    (fun n : ℕ ↦ (extremalNumber n H : ℝ)) =o[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (2 - 1 / (r : ℝ)) := by
  classical
  have huniv : A ∪ B = Finset.univ := by
    ext w
    have hw : w ∈ (A : Set W) ∪ (B : Set W) := hcov.symm ▸ Set.mem_univ w
    simpa using hw
  exact isLittleO_extremalNumber_rpow_of_bipartite_maxDegree_free_cycleGraph_four
    hBip huniv hr hdeg hfree

/-- Repaired Conlon–Janzer–Lee theorem (`Tendsto` form): for `2 ≤ r` and any `C_4`-free bipartite
graph `H` on `(A, B)` covering `W` with `H.degree y ≤ r` for all `y ∈ B`,
`ex(n, H) / n ^ (2 - 1 / r) → 0` as `n → ∞`. -/
theorem tendsto_extremalNumber_div_of_bipartite_maxDegree_free_cycleGraph_four
    {W : Type*} [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj] {A B : Finset W}
    (hBip : H.IsBipartiteWith (A : Set W) (B : Set W))
    (hcov : (A : Set W) ∪ (B : Set W) = Set.univ)
    {r : ℕ} (hr : 2 ≤ r) (hdeg : ∀ y ∈ B, H.degree y ≤ r)
    (hfree : (cycleGraph 4).Free H) :
    Tendsto (fun n : ℕ ↦ (extremalNumber n H : ℝ) / (n : ℝ) ^ (2 - 1 / (r : ℝ)))
      atTop (𝓝 0) := by
  classical
  have huniv : A ∪ B = Finset.univ := by
    ext w
    have hw : w ∈ (A : Set W) ∪ (B : Set W) := hcov.symm ▸ Set.mem_univ w
    simpa using hw
  exact tendsto_extremalNumber_div_rpow_of_bipartite_maxDegree_free_cycleGraph_four
    hBip huniv hr hdeg hfree

/-- Füredi / Alon–Krivelevich–Sudakov / Sudakov–Tomon upper bound: for any `1 ≤ t` and any
bipartite graph `H` on `(A, B)` covering `W` with `H.degree y ≤ t` for all `y ∈ B`, there exists
`C > 0` such that `ex(n, H) ≤ C * n ^ (2 - 1 / t)` for all `n : ℕ` (in particular covering the
`2 ≤ t`, `K_{t,t}`-free case without requiring `K_{t,t}`-freeness). -/
theorem exists_const_extremalNumber_le_of_bipartite_maxDegree_le {W : Type*} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {A B : Finset W}
    (hBip : H.IsBipartiteWith (A : Set W) (B : Set W))
    (hcov : (A : Set W) ∪ (B : Set W) = Set.univ)
    {t : ℕ} (ht : 1 ≤ t) (hdeg : ∀ y ∈ B, H.degree y ≤ t) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (extremalNumber n H : ℝ) ≤ C * (n : ℝ) ^ (2 - 1 / (t : ℝ)) :=
  extremalNumber_le_const_rpow_of_bipartite_maxDegree_le hBip hcov ht hdeg

/-- `IsBigO` form of the bipartite bounded-right-degree Turán upper bound: for any `1 ≤ t` and any
bipartite graph `H` on `(A, B)` covering `W` with `H.degree y ≤ t` for all `y ∈ B`,
`ex(n, H) = O(n ^ (2 - 1 / t))`. -/
theorem isBigO_extremalNumber_of_bipartite_maxDegree_le {W : Type*} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {A B : Finset W}
    (hBip : H.IsBipartiteWith (A : Set W) (B : Set W))
    (hcov : (A : Set W) ∪ (B : Set W) = Set.univ)
    {t : ℕ} (ht : 1 ≤ t) (hdeg : ∀ y ∈ B, H.degree y ≤ t) :
    (fun n : ℕ ↦ (extremalNumber n H : ℝ)) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (2 - 1 / (t : ℝ)) := by
  obtain ⟨C, _, hC⟩ := exists_const_extremalNumber_le_of_bipartite_maxDegree_le hBip hcov ht hdeg
  refine Asymptotics.IsBigO.of_bound C (Filter.Eventually.of_forall fun n ↦ ?_)
  have hrpow_nn : 0 ≤ (n : ℝ) ^ (2 - 1 / (t : ℝ)) :=
    Real.rpow_nonneg (Nat.cast_nonneg n) _
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hrpow_nn]
  exact hC n

end ConlonJanzerLeeAndSudakovTomon

/-! ### 3. Degree-Two Bipartite and Conlon–Lee $C_4$-Free Upper Bounds -/

section DegreeTwoAndConlonLeeBounds

/-- For any bipartite graph `H` on `(A, B)` covering `W` with maximum degree at most `2` on `B`,
there exists `C > 0` such that `ex(n, H) ≤ C * n ^ (3 / 2)` for all `n : ℕ`. -/
theorem exists_const_extremalNumber_le_rpow_three_halves_of_bipartite_maxDegree_two
    {W : Type*} [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    {A B : Finset W} (hBip : H.IsBipartiteWith (A : Set W) (B : Set W))
    (hcov : (A : Set W) ∪ (B : Set W) = Set.univ)
    (hdeg : ∀ y ∈ B, H.degree y ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (extremalNumber n H : ℝ) ≤ C * (n : ℝ) ^ ((3 : ℝ) / 2) := by
  obtain ⟨C, hC, hbound⟩ :=
    exists_const_extremalNumber_le_of_bipartite_maxDegree_le hBip hcov (by decide : 1 ≤ 2) hdeg
  refine ⟨C, hC, fun n ↦ ?_⟩
  have hexp : (2 : ℝ) - 1 / ((2 : ℕ) : ℝ) = (3 : ℝ) / 2 := by norm_num
  simpa only [hexp] using hbound n

/-- Repaired Conlon–Lee upper bound: for any `C_4`-free bipartite graph `H` on `(A, B)` covering
`W` with maximum degree at most `2` on `B`, there exist `C > 0` and `δ > 0` such that
`ex(n, H) ≤ C * n ^ (3 / 2 - δ)` for all `n : ℕ`. -/
theorem exists_const_delta_extremalNumber_le_of_free_cycleGraph_four_deg_le_two
    {W : Type*} [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    {A B : Finset W} (hBip : H.IsBipartiteWith (A : Set W) (B : Set W))
    (hcov : (A : Set W) ∪ (B : Set W) = Set.univ)
    (hdeg : ∀ y ∈ B, H.degree y ≤ 2) (hfree : (cycleGraph 4).Free H) :
    ∃ C : ℝ, 0 < C ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ n : ℕ, (extremalNumber n H : ℝ) ≤ C * (n : ℝ) ^ ((3 : ℝ) / 2 - δ) :=
  exists_const_delta_extremalNumber_le_of_bipartite_maxDegree_two_free_cycleGraph_four
    hBip hcov hdeg hfree

/-- Repaired Conlon–Lee upper bound for `C_4`-free intersecting even cycles: for any
`k : Fin t → ℕ` with `∀ i, 3 ≤ k i`, there exist `C > 0` and `δ > 0` such that
`ex(n, C_{2k₁,…,2k_t}) ≤ C * n ^ (3 / 2 - δ)` for all `n : ℕ`. -/
theorem exists_const_delta_extremalNumber_le_intersectingEvenCycle
    {t : ℕ} {k : Fin t → ℕ} (hk : ∀ i, 3 ≤ k i) :
    ∃ C : ℝ, 0 < C ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ n : ℕ, (extremalNumber n (intersectingEvenCycle k) : ℝ) ≤
        C * (n : ℝ) ^ ((3 : ℝ) / 2 - δ) := by
  have hk2 : ∀ i, 2 ≤ k i := fun i ↦ (by omega : 2 ≤ 3).trans (hk i)
  have hbip := isBipartiteWith_intersectingEvenCycle k
  exact exists_const_delta_extremalNumber_le_of_bipartite_maxDegree_two_free_cycleGraph_four
    hbip.1 hbip.2 (fun y hy ↦ (degree_intersectingEvenCycle_oddPart hk2 hy).le)
    (free_cycleGraph_four_intersectingEvenCycle hk)

end DegreeTwoAndConlonLeeBounds

/-! ### 4. Cycle–Path Template Freeness on $F_{n, t_1 + t_2}$ -/

section CyclePathTemplateFreeness

private lemma not_three_inr_wedge {W : Type*} {H : SimpleGraph W} {n K : ℕ}
    (φ : Copy H (fnkGraph n K)) {a b c : W} (hab : H.Adj a b) (hac : H.Adj a c)
    (hbc : b ≠ c) (ha : ¬ (φ a).isLeft) (hb : ¬ (φ b).isLeft)
    (hc : ¬ (φ c).isLeft) : False := by
  rcases hfa : φ a with x | xa; · simp [hfa] at ha
  rcases hfb : φ b with x | xb; · simp [hfb] at hb
  rcases hfc : φ c with x | xc; · simp [hfc] at hc
  have hne : xb ≠ xc := fun h ↦ hbc (φ.injective (hfb.trans (h ▸ hfc.symm)))
  have hsub : ({xb, xc} : Finset (Fin (n - K))) ⊆
      (maxMatchingGraph (n - K)).neighborFinset xa := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact (mem_neighborFinset _ _ _).mpr (by simpa [hfa, hfb] using φ.toHom.map_adj hab)
    · rw [Finset.mem_singleton.mp hy]
      exact (mem_neighborFinset _ _ _).mpr (by simpa [hfa, hfc] using φ.toHom.map_adj hac)
  have h2 : 2 ≤ (maxMatchingGraph (n - K)).degree xa := by
    rw [← card_neighborFinset_eq_degree, ← Finset.card_pair hne]
    exact Finset.card_le_card hsub
  have h1 := degree_maxMatchingGraph_le_one (n - K) xa
  omega

/-- Positive template-freeness under `1 ≤ t₁`: when `1 ≤ t₁`, `∀ i, k i = 2`, and `∀ j, p j = 2`,
`fnkGraph n (t₁ + t₂)` is `(intersectingEvenCyclePath k p)`-free for all `n : ℕ`. -/
theorem free_intersectingEvenCyclePath_const_two_fnkGraph {t₁ t₂ : ℕ} (ht₁ : 1 ≤ t₁)
    {k : Fin t₁ → ℕ} {p : Fin t₂ → ℕ} (hk : ∀ i, k i = 2) (hp : ∀ j, p j = 2) (n : ℕ) :
    (intersectingEvenCyclePath k p).Free (fnkGraph n (t₁ + t₂)) := by
  classical
  rintro ⟨φ⟩
  let V := Option (Σ i : Fin t₁ ⊕ Fin t₂, Fin (2 * Sum.elim k p i - 1))
  let H := intersectingEvenCyclePath k p
  let S_L : Finset V := Finset.univ.filter fun x ↦ (φ x).isLeft
  have hSL_le : #S_L ≤ t₁ + t₂ := by
    let g : V → Fin (t₁ + t₂) := fun x ↦
      match φ x with | .inl a => a | .inr _ => ⟨0, by omega⟩
    have hg_inj : Set.InjOn g (S_L : Set V) := fun x hx y hy hxy ↦ by
      rcases hfx : φ x with ax | bx
      · rcases hfy : φ y with ay | by'
        · exact φ.injective (hfx.trans ((by simpa [g, hfx, hfy] using hxy : ax = ay) ▸ hfy.symm))
        · exfalso; have := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2; simp [hfy] at this
      · exfalso; have := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2; simp [hfx] at this
    calc #S_L ≤ #(Finset.univ : Finset (Fin (t₁ + t₂))) :=
          Finset.card_le_card_of_injOn g (fun _ _ ↦ Finset.mem_univ _) hg_inj
      _ = t₁ + t₂ := by simp
  let cV : Fin t₁ → Fin 3 → V := fun i m ↦
    some ⟨.inl i, ⟨m.1, by simp [hk i]⟩⟩
  let pV : Fin t₂ → Fin 3 → V := fun j m ↦
    some ⟨.inr j, ⟨m.1, by simp [hp j]⟩⟩
  have hV_inj : ∀ {q : Fin t₁ ⊕ Fin t₂} {f : Fin 3 → V},
      (∀ m, ∃ j, f m = some ⟨q, j⟩ ∧ j.1 = m.1) → Function.Injective f := fun hf m₁ m₂ h ↦ by
    obtain ⟨j₁, hj₁, hv₁⟩ := hf m₁; obtain ⟨j₂, hj₂, hv₂⟩ := hf m₂
    have hEq := congrArg (fun x : V ↦ match x with | none => 0 | some r => r.2.1) h
    simp only [hj₁, hj₂, hv₁, hv₂] at hEq; exact Fin.ext hEq
  have hcV_inj : ∀ i, Function.Injective (cV i) := fun i ↦
    hV_inj fun m ↦ ⟨_, rfl, rfl⟩
  have hpV_inj : ∀ j, Function.Injective (pV j) := fun j ↦
    hV_inj fun m ↦ ⟨_, rfl, rfl⟩
  have hcp_disj : ∀ i₁ i₂ m₁ m₂, cV i₁ m₁ ≠ pV i₂ m₂ := fun i₁ i₂ m₁ m₂ h ↦ by
    have := congrArg Sigma.fst (Option.some.inj h); simp at this
  have hcc_disj : ∀ {i₁ i₂ : Fin t₁}, i₁ ≠ i₂ → ∀ m₁ m₂, cV i₁ m₁ ≠ cV i₂ m₂ :=
    fun h m₁ m₂ heq ↦ h (Sum.inl.inj (congrArg Sigma.fst (Option.some.inj heq)))
  have hpp_disj : ∀ {j₁ j₂ : Fin t₂}, j₁ ≠ j₂ → ∀ m₁ m₂, pV j₁ m₁ ≠ pV j₂ m₂ :=
    fun h m₁ m₂ heq ↦ h (Sum.inr.inj (congrArg Sigma.fst (Option.some.inj heq)))
  have hc_adj01 : ∀ i, H.Adj (cV i 0) (cV i 1) := fun i ↦
    intersectingEvenCyclePath_adj_some_some.mpr ⟨rfl, by simp [hk i], Or.inl (by simp)⟩
  have hc_adj12 : ∀ i, H.Adj (cV i 1) (cV i 2) := fun i ↦
    intersectingEvenCyclePath_adj_some_some.mpr ⟨rfl, by simp [hk i], Or.inl (by simp)⟩
  have hc_adj0 : ∀ i, H.Adj none (cV i 0) := fun i ↦
    intersectingEvenCyclePath_adj_none_some_inl.mpr ⟨by simp [hk i], Or.inl rfl⟩
  have hc_adj2 : ∀ i, H.Adj none (cV i 2) := fun i ↦
    intersectingEvenCyclePath_adj_none_some_inl.mpr ⟨by simp [hk i], Or.inr (by simp [hk i])⟩
  have hp_adj01 : ∀ j, H.Adj (pV j 0) (pV j 1) := fun j ↦
    intersectingEvenCyclePath_adj_some_some.mpr ⟨rfl, by simp [hp j], Or.inl (by simp)⟩
  have hp_adj12 : ∀ j, H.Adj (pV j 1) (pV j 2) := fun j ↦
    intersectingEvenCyclePath_adj_some_some.mpr ⟨rfl, by simp [hp j], Or.inl (by simp)⟩
  have hp_adj0 : ∀ j, H.Adj none (pV j 0) := fun j ↦
    intersectingEvenCyclePath_adj_none_some_inr.mpr ⟨by simp [hp j], rfl⟩
  let cB (i : Fin t₁) : Finset V := (Finset.univ : Finset (Fin 3)).image (cV i)
  let pB (j : Fin t₂) : Finset V := (Finset.univ : Finset (Fin 3)).image (pV j)
  have hmem_SL : ∀ {x : V}, (φ x).isLeft → x ∈ S_L := fun hL ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL⟩
  by_cases hnone : (φ none).isLeft
  · have hc_ex : ∀ i : Fin t₁, (cB i ∩ S_L).Nonempty := fun i ↦ by
      by_contra! hemp
      have hnS : ∀ m : Fin 3, ¬ (φ (cV i m)).isLeft := fun m hL ↦
        (Finset.eq_empty_iff_forall_notMem.mp hemp (cV i m))
          (Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ m), hmem_SL hL⟩)
      exact not_three_inr_wedge φ (hc_adj01 i).symm (hc_adj12 i)
        (fun h ↦ by have := hcV_inj i h; omega) (hnS 1) (hnS 0) (hnS 2)
    have hp_ex : ∀ j : Fin t₂, (pB j ∩ S_L).Nonempty := fun j ↦ by
      by_contra! hemp
      have hnS : ∀ m : Fin 3, ¬ (φ (pV j m)).isLeft := fun m hL ↦
        (Finset.eq_empty_iff_forall_notMem.mp hemp (pV j m))
          (Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ m), hmem_SL hL⟩)
      exact not_three_inr_wedge φ (hp_adj01 j).symm (hp_adj12 j)
        (fun h ↦ by have := hpV_inj j h; omega) (hnS 1) (hnS 0) (hnS 2)
    let pick : Fin t₁ ⊕ Fin t₂ → V := Sum.elim (fun i ↦ (hc_ex i).choose)
      (fun j ↦ (hp_ex j).choose)
    have hpick_spec : ∀ q, pick q ∈ (match q with | .inl i => cB i | .inr j => pB j) ∩ S_L :=
      fun q ↦ by
        cases q with
        | inl i => exact (hc_ex i).choose_spec
        | inr j => exact (hp_ex j).choose_spec
    have hpick_inj : Function.Injective pick := by
      intro q₁ q₂ hEq
      have h1 := (Finset.mem_inter.mp (hpick_spec q₁)).1
      have h2 := (Finset.mem_inter.mp (hpick_spec q₂)).1
      rcases q₁ with i₁ | j₁ <;> rcases q₂ with i₂ | j₂
      · obtain ⟨m₁, _, hm₁⟩ := Finset.mem_image.mp h1
        obtain ⟨m₂, _, hm₂⟩ := Finset.mem_image.mp h2
        by_contra hne; exact hcc_disj (fun h ↦ hne (congrArg Sum.inl h)) m₁ m₂
          (hm₁.trans (hEq.trans hm₂.symm))
      · obtain ⟨m₁, _, hm₁⟩ := Finset.mem_image.mp h1
        obtain ⟨m₂, _, hm₂⟩ := Finset.mem_image.mp h2
        exact False.elim (hcp_disj i₁ j₂ m₁ m₂ (hm₁.trans (hEq.trans hm₂.symm)))
      · obtain ⟨m₁, _, hm₁⟩ := Finset.mem_image.mp h1
        obtain ⟨m₂, _, hm₂⟩ := Finset.mem_image.mp h2
        exact False.elim (hcp_disj i₂ j₁ m₂ m₁ (hm₂.trans (hEq.symm.trans hm₁.symm)))
      · obtain ⟨m₁, _, hm₂'⟩ := Finset.mem_image.mp h1
        obtain ⟨m₂, _, hm₂⟩ := Finset.mem_image.mp h2
        by_contra hne; exact hpp_disj (fun h ↦ hne (congrArg Sum.inr h)) m₁ m₂
          (hm₂'.trans (hEq.trans hm₂.symm))
    have hnot : none ∉ Finset.univ.image pick := fun h ↦ by
      obtain ⟨q, _, hq⟩ := Finset.mem_image.mp h
      cases q with
      | inl i =>
        obtain ⟨m, _, hm⟩ := Finset.mem_image.mp (Finset.mem_inter.mp (hpick_spec (.inl i))).1
        rw [hq] at hm; dsimp [cV] at hm; cases hm
      | inr j =>
        obtain ⟨m, _, hm⟩ := Finset.mem_image.mp (Finset.mem_inter.mp (hpick_spec (.inr j))).1
        rw [hq] at hm; dsimp [pV] at hm; cases hm
    have hsub : insert none (Finset.univ.image pick) ⊆ S_L := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hmem_SL hnone
      · obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hx; exact (Finset.mem_inter.mp (hpick_spec q)).2
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ hpick_inj,
      Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hle
    omega
  · have hc_two : ∀ i : Fin t₁, 2 ≤ #(cB i ∩ S_L) := fun i ↦ by
      have h02 : cV i 0 ∈ S_L ∨ cV i 2 ∈ S_L := by
        by_contra! h; exact not_three_inr_wedge φ (hc_adj0 i) (hc_adj2 i)
          (fun heq ↦ by have := hcV_inj i heq; omega) hnone
          (fun hL ↦ h.1 (hmem_SL hL)) (fun hL ↦ h.2 (hmem_SL hL))
      have h01 : cV i 0 ∈ S_L ∨ cV i 1 ∈ S_L := by
        by_contra! h; exact not_three_inr_wedge φ (hc_adj0 i).symm (hc_adj01 i)
          (by simp [cV]) (fun hL ↦ h.1 (hmem_SL hL)) hnone (fun hL ↦ h.2 (hmem_SL hL))
      have h12 : cV i 1 ∈ S_L ∨ cV i 2 ∈ S_L := by
        by_contra! h; exact not_three_inr_wedge φ (hc_adj2 i).symm (hc_adj12 i).symm
          (by simp [cV]) (fun hL ↦ h.2 (hmem_SL hL)) hnone (fun hL ↦ h.1 (hmem_SL hL))
      have hpairs : ∀ {a b : Fin 3}, a ≠ b → cV i a ∈ S_L → cV i b ∈ S_L → 2 ≤ #(cB i ∩ S_L) :=
        fun {a b} hab ha hb ↦ by
          have hsub : {cV i a, cV i b} ⊆ cB i ∩ S_L := Finset.insert_subset_iff.mpr
            ⟨Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ a), ha⟩,
              Finset.singleton_subset_iff.mpr
                (Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ b), hb⟩)⟩
          have h2 : ({cV i a, cV i b} : Finset V).card = 2 :=
            Finset.card_pair (fun h ↦ hab (hcV_inj i h))
          exact h2.symm.trans_le (Finset.card_le_card hsub)
      by_cases h0 : cV i 0 ∈ S_L
      · by_cases h1 : cV i 1 ∈ S_L
        · exact hpairs (by decide) h0 h1
        · exact hpairs (by decide) h0 (h12.resolve_left h1)
      · exact hpairs (by decide) (h01.resolve_left h0) (h02.resolve_left h0)
    have hp_one : ∀ j : Fin t₂, 1 ≤ #(pB j ∩ S_L) := fun j ↦ by
      by_contra! hlt
      have hnS : ∀ x, x ∈ pB j → ¬ (φ x).isLeft := fun x hx hL ↦ by
        have := Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hx, hmem_SL hL⟩⟩
        omega
      exact not_three_inr_wedge φ (hp_adj0 j).symm (hp_adj01 j) (by simp [pV])
        (hnS _ (Finset.mem_image_of_mem _ (Finset.mem_univ 0))) hnone
        (hnS _ (Finset.mem_image_of_mem _ (Finset.mem_univ 1)))
    have hdisj_c : Set.PairwiseDisjoint (Finset.univ : Finset (Fin t₁)) (fun i ↦ cB i ∩ S_L) :=
      fun i₁ _ i₂ _ hne ↦ Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
        obtain ⟨m₁, _, hm₁⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hx₁).1
        obtain ⟨m₂, _, hm₂⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hx₂).1
        exact hcc_disj hne m₁ m₂ (hm₁.trans hm₂.symm)
    have hdisj_p : Set.PairwiseDisjoint (Finset.univ : Finset (Fin t₂)) (fun j ↦ pB j ∩ S_L) :=
      fun j₁ _ j₂ _ hne ↦ Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
        obtain ⟨m₁, _, hm₁⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hx₁).1
        obtain ⟨m₂, _, hm₂⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hx₂).1
        exact hpp_disj hne m₁ m₂ (hm₁.trans hm₂.symm)
    have hdisj_cp : Disjoint ((Finset.univ : Finset (Fin t₁)).biUnion fun i ↦ cB i ∩ S_L)
        ((Finset.univ : Finset (Fin t₂)).biUnion fun j ↦ pB j ∩ S_L) :=
      Finset.disjoint_left.mpr fun x hxc hxp ↦ by
        obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hxc
        obtain ⟨j, _, hxj⟩ := Finset.mem_biUnion.mp hxp
        obtain ⟨m₁, _, hm₁⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hxi).1
        obtain ⟨m₂, _, hm₂⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hxj).1
        exact hcp_disj i j m₁ m₂ (hm₁.trans hm₂.symm)
    have hallB_sub : ((Finset.univ : Finset (Fin t₁)).biUnion fun i ↦ cB i ∩ S_L) ∪
        ((Finset.univ : Finset (Fin t₂)).biUnion fun j ↦ pB j ∩ S_L) ⊆ S_L := fun x hx ↦ by
      rcases Finset.mem_union.mp hx with h | h
      · obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp h; exact (Finset.mem_inter.mp hxi).2
      · obtain ⟨j, _, hxj⟩ := Finset.mem_biUnion.mp h; exact (Finset.mem_inter.mp hxj).2
    have hcard_ge : 2 * t₁ + t₂ ≤ #S_L := calc
      2 * t₁ + t₂ = (∑ _i : Fin t₁, 2) + (∑ _j : Fin t₂, 1) := by simp [mul_comm]
      _ ≤ (∑ i : Fin t₁, #(cB i ∩ S_L)) + (∑ j : Fin t₂, #(pB j ∩ S_L)) :=
          Nat.add_le_add (Finset.sum_le_sum fun i _ ↦ hc_two i)
            (Finset.sum_le_sum fun j _ ↦ hp_one j)
      _ = #(((Finset.univ : Finset (Fin t₁)).biUnion fun i ↦ cB i ∩ S_L) ∪
            ((Finset.univ : Finset (Fin t₂)).biUnion fun j ↦ pB j ∩ S_L)) := by
          rw [Finset.card_union_of_disjoint hdisj_cp, Finset.card_biUnion hdisj_c,
            Finset.card_biUnion hdisj_p]
      _ ≤ #S_L := Finset.card_le_card hallB_sub
    omega

end CyclePathTemplateFreeness

end Papers.arxiv_2303_15635

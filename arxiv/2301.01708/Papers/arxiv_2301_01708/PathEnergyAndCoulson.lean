module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iswar Mahato, M. Rajesh Kannan, "Extremal
   problems for the eccentricity matrices of complements of trees", arXiv:2301.01708 (v1),
   https://arxiv.org/abs/2301.01708. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.MatchingEnumeration.MatchingEnergy
public import PaperLib.Combinatorics.SimpleGraph.Energy
public import PaperLib.Combinatorics.SpectralGraph.CollatzSinogowitz
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.SimpleGraph.Star

import Mathlib.Tactic.Linter.Style
import PaperLib.Combinatorics.SpectralGraph.BridgeSpectrum
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Path Adjacency Energy, Cotangent Lower Bound, Acyclic Coulson Order, and Tree Energy Extremals

This module formalizes under standard Lean axioms the adjacency-energy, spectral-radius, and
matching-polynomial results used in Sections 2 and 5 of Iswar Mahato and M. Rajesh Kannan,
*Extremal problems for the eccentricity matrices of complements of trees* (`arXiv:2301.01708v1`):

1. **Path adjacency energy and cotangent lower bound**: Dirichlet's cosine sum identity, the exact
   closed-form formula for `(pathGraph n).energy` in terms of `Real.cot` (odd `n`) and
   `(Real.sin ·)⁻¹` (even `n`), the elementary calculus proof of
   `1 / x + 1 / (x - Real.pi) < Real.cot x` on `(0, π / 2)`, and the resulting algebraic lower
   bounds `4 * (4 * n * (n + 1) / ((2 * n + 1) * π) - 1) < 2 * (pathGraph n).energy` (`n ≥ 1`) and
   `2 * Real.sqrt (8 * n - 7) < 2 * (pathGraph n).energy` (`n ≥ 7`).
2. **Lovász–Pelikán minimum tree spectral radius**: sharp lower bound
   `2 * Real.cos (Real.pi / (Fintype.card V + 1)) ≤ T.adjSpectralRadius` (and for the top ordered
   eigenvalue `T.adjEigenvalues ⟨0, ...⟩`) on any finite tree `T`, with equality if and only if
   `Nonempty (T ≃g pathGraph (Fintype.card V))`.
3. **Acyclic Sachs identity and Gutman–Coulson matching quasi-order**: for every finite acyclic
   graph `F`, `(F.adjMatrix ℝ).charpoly = F.matchingPoly` and `F.energy = F.matchingEnergy`,
   transferring `SimpleGraph.MatchingLe` and `SimpleGraph.MatchingLt` to weak and strict adjacency
   energy inequalities across arbitrary finite vertex types.
4. **Gutman's extremal star and path energy bounds for trees**: closed-form matching counts,
   characteristic polynomials, and energy `2 * Real.sqrt m` for star graphs
   (`completeBipartiteGraph (Fin 1) (Fin m)` and `SimpleGraph.starGraph r`), acyclic matching
   maximality `F.MatchingLe (pathGraph (Fintype.card V))`, and strict star/path adjacency energy
   bounds `(star).energy < T.energy < (pathGraph n).energy` for every finite tree `T` that is
   neither a star nor a path (together with weak inequalities, equality characterizations, and a
   concrete `5`-vertex non-star non-path tree witness).

## Main declarations

- **Path adjacency energy & cotangent bound**:
  `Papers.arxiv_2301_01708.two_mul_sin_mul_sum_cos_Icc`,
  `Papers.arxiv_2301_01708.energy_pathGraph`,
  `Papers.arxiv_2301_01708.energy_pathGraph_of_odd`,
  `Papers.arxiv_2301_01708.energy_pathGraph_of_even`,
  `Papers.arxiv_2301_01708.two_mul_cot_sub_one_le_energy_pathGraph`,
  `Papers.arxiv_2301_01708.cot_gt_one_div_add_one_div_sub_pi`,
  `Papers.arxiv_2301_01708.energy_pathGraph_gt`,
  `Papers.arxiv_2301_01708.two_mul_energy_pathGraph_gt`,
  `Papers.arxiv_2301_01708.four_mul_path_bound_gt_two_mul_sqrt`,
  `Papers.arxiv_2301_01708.two_mul_energy_pathGraph_gt_two_mul_sqrt`.
- **Lovász–Pelikán tree spectral radius**:
  `Papers.arxiv_2301_01708.isTree_two_mul_cos_le_adjSpectralRadius`,
  `Papers.arxiv_2301_01708.isTree_adjSpectralRadius_eq_two_mul_cos_iff_iso_pathGraph`,
  `Papers.arxiv_2301_01708.isTree_two_mul_cos_le_adjEigenvalues_zero`,
  `Papers.arxiv_2301_01708.isTree_adjEigenvalues_zero_eq_two_mul_cos_iff_iso_pathGraph`.
- **Acyclic matching polynomial & Coulson quasi-order**:
  `Papers.arxiv_2301_01708.isAcyclic_charpoly_adjMatrix_eq_matchingPoly`,
  `Papers.arxiv_2301_01708.isAcyclic_energy_eq_matchingEnergy`,
  `Papers.arxiv_2301_01708.isAcyclic_energy_le_of_matchingLe`,
  `Papers.arxiv_2301_01708.isAcyclic_energy_lt_of_matchingLt`,
  `Papers.arxiv_2301_01708.isAcyclic_energy_eq_of_edgeMatchingCount_eq`,
  `Papers.arxiv_2301_01708.isAcyclic_energy_eq_iff_of_matchingLe`,
  `Papers.arxiv_2301_01708.isAcyclic_charpoly_adjMatrix_eq_of_edgeMatchingCount_eq`.
- **Gutman's star & path tree energy bounds**:
  `Papers.arxiv_2301_01708.starGraphOptionIsoFin`,
  `Papers.arxiv_2301_01708.starGraphIsoCompleteBipartite`,
  `Papers.arxiv_2301_01708.energy_starGraph`,
  `Papers.arxiv_2301_01708.energy_starGraph_fin`,
  `Papers.arxiv_2301_01708.isAcyclic_matchingLe_pathGraph`,
  `Papers.arxiv_2301_01708.isAcyclic_energy_le_pathGraph`,
  `Papers.arxiv_2301_01708.isTree_matchingLt_pathGraph_of_not_iso`,
  `Papers.arxiv_2301_01708.isTree_energy_lt_pathGraph_of_not_iso`,
  `Papers.arxiv_2301_01708.isTree_energy_eq_pathGraph_iff_iso`,
  `Papers.arxiv_2301_01708.isTree_matchingLe_of_completeBipartiteGraph_one_left`,
  `Papers.arxiv_2301_01708.isTree_matchingLt_of_not_iso_completeBipartiteGraph_one_left`,
  `Papers.arxiv_2301_01708.isTree_energy_starGraph_option_le`,
  `Papers.arxiv_2301_01708.isTree_energy_starGraph_option_lt_of_not_iso`,
  `Papers.arxiv_2301_01708.isTree_energy_eq_starGraph_option_iff_iso`,
  `Papers.arxiv_2301_01708.isTree_energy_gt_and_lt`,
  `Papers.arxiv_2301_01708.isTree_energy_starGraph_le`,
  `Papers.arxiv_2301_01708.isTree_energy_starGraph_lt_of_not_iso`,
  `Papers.arxiv_2301_01708.isTree_energy_eq_starGraph_iff_iso`,
  `Papers.arxiv_2301_01708.isTree_energy_starGraph_lt_and_lt_pathGraph`,
  `Papers.arxiv_2301_01708.exists_tree_fin_five_not_iso_star_not_iso_path`.

## Source correspondence

- Section 2, Theorem 2.2 (`24-12-22.tex`, lines 163–192):
  `two_mul_sin_mul_sum_cos_Icc`, `energy_pathGraph`, `energy_pathGraph_of_odd`,
  `energy_pathGraph_of_even`.
- Section 2, Theorem 2.3 (`24-12-22.tex`, lines 196–198):
  `isTree_two_mul_cos_le_adjSpectralRadius`,
  `isTree_adjSpectralRadius_eq_two_mul_cos_iff_iso_pathGraph`,
  `isTree_two_mul_cos_le_adjEigenvalues_zero`,
  `isTree_adjEigenvalues_zero_eq_two_mul_cos_iff_iso_pathGraph`.
- Section 2, Lemma 2.3 (`24-12-22.tex`, lines 221–224) and Gutman's acyclic Coulson
  energy quasi-order (`gutman1977acyclic`):
  `isAcyclic_charpoly_adjMatrix_eq_matchingPoly`, `isAcyclic_energy_eq_matchingEnergy`,
  `isAcyclic_energy_le_of_matchingLe`, `isAcyclic_energy_lt_of_matchingLt`,
  `isAcyclic_matchingLe_pathGraph`, `isTree_energy_gt_and_lt`,
  `isTree_energy_starGraph_lt_and_lt_pathGraph`.
- Section 5, Eq. (1) (`24-12-22.tex`, lines 631–648):
  `two_mul_cot_sub_one_le_energy_pathGraph`, `cot_gt_one_div_add_one_div_sub_pi`,
  `energy_pathGraph_gt`, `two_mul_energy_pathGraph_gt`,
  `four_mul_path_bound_gt_two_mul_sqrt`, `two_mul_energy_pathGraph_gt_two_mul_sqrt`.
-/

public section

open SimpleGraph
open scoped Finset Polynomial

namespace Papers.arxiv_2301_01708

/-! ### 1. Path Adjacency Energy and Cotangent Lower Bound -/

/-- **Dirichlet's cosine sum identity**: for any real angle `x` and `m : ℕ`,
`2 * sin (x / 2) * ∑_{k=1}^m cos (k * x) = sin ((2 * m + 1) * (x / 2)) - sin (x / 2)`. -/
theorem two_mul_sin_mul_sum_cos_Icc (x : ℝ) (m : ℕ) :
    2 * Real.sin (x / 2) * (∑ k ∈ Finset.Icc 1 m, Real.cos ((k : ℝ) * x)) =
      Real.sin (((2 * m + 1 : ℕ) : ℝ) * (x / 2)) - Real.sin (x / 2) := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m), mul_add, ih]
    have hprod := Real.two_mul_sin_mul_cos (x / 2) (((m + 1 : ℕ) : ℝ) * x)
    have hdiff :
        x / 2 - ((m + 1 : ℕ) : ℝ) * x = -(((2 * m + 1 : ℕ) : ℝ) * (x / 2)) := by
      push_cast; ring
    have hsum :
        x / 2 + ((m + 1 : ℕ) : ℝ) * x = ((2 * (m + 1) + 1 : ℕ) : ℝ) * (x / 2) := by
      push_cast; ring
    rw [hprod, hdiff, hsum, Real.sin_neg]
    ring

private lemma energy_pathGraph_eq_two_mul_sum_abs_cos (n : ℕ) :
    (pathGraph n).energy =
      2 * ∑ i : Fin n, |Real.cos (((i.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1))| := by
  rw [SimpleGraph.energy_def]
  have hsum :
      ∑ j : Fin (Fintype.card (Fin n)), |(pathGraph n).adjEigenvalues j| =
        ∑ i : Fin n, |pathAdjEigenvalue n i| := by
    refine Fintype.sum_equiv (finCongr (Fintype.card_fin n)) _ _ fun j ↦ ?_
    simpa using congrArg abs
      (SimpleGraph.adjEigenvalues_pathGraph_eq_pathAdjEigenvalue n
        (finCongr (Fintype.card_fin n) j))
  rw [hsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [SimpleGraph.pathAdjEigenvalue_apply, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

private lemma abs_cos_path_rev (n : ℕ) (i : Fin n) :
    |Real.cos (((i.rev.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1))| =
      |Real.cos (((i.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1))| := by
  have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hrev : ((i.rev.val : ℝ) + 1) = ((n : ℝ) + 1) - ((i.val : ℝ) + 1) := by
    rw [Fin.val_rev, Nat.cast_sub i.isLt]
    push_cast; ring
  have harg :
      ((i.rev.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1) =
        Real.pi - ((i.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1) := by
    rw [hrev]; field_simp [hne]
  rw [harg, Real.cos_pi_sub, abs_neg]

private lemma sum_abs_cos_path_eq_two_mul_sum_Icc (n : ℕ) :
    ∑ i : Fin n, |Real.cos (((i.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1))| =
      2 * ∑ k ∈ Finset.Icc 1 (n / 2),
        Real.cos ((k : ℝ) * (Real.pi / ((n : ℝ) + 1))) := by
  let f : Fin n → ℝ := fun i ↦ |Real.cos (((i.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1))|
  let L : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.val < n / 2
  let R : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ n - n / 2 ≤ i.val
  let M : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ n / 2 ≤ i.val ∧ i.val < n - n / 2
  have hdisjLR : Disjoint L R :=
    Finset.disjoint_filter.mpr fun i _ hL hR ↦ by omega
  have hdisjLM : Disjoint L M :=
    Finset.disjoint_filter.mpr fun i _ hL hM ↦ by omega
  have hdisjRM : Disjoint R M :=
    Finset.disjoint_filter.mpr fun i _ hR hM ↦ by omega
  have hunion : (Finset.univ : Finset (Fin n)) = (L ∪ R) ∪ M := by
    ext i
    simp only [L, R, M, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, true_iff]
    have := i.isLt
    omega
  have hM_zero : ∑ i ∈ M, f i = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hiM := (Finset.mem_filter.mp hi).2
    have hn_odd : n = 2 * i.val + 1 := by omega
    have harg : ((i.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1) = Real.pi / 2 := by
      have hn_real : (n : ℝ) = 2 * (i.val : ℝ) + 1 := by exact_mod_cast hn_odd
      have hn_cast : ((n : ℝ) + 1) = 2 * ((i.val : ℝ) + 1) := by linarith
      rw [hn_cast]
      have hpos : ((i.val : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hpos]
    simp [f, harg]
  have hR_eq_L : ∑ i ∈ R, f i = ∑ i ∈ L, f i := by
    refine Finset.sum_bij (fun i _ ↦ i.rev)
      (fun i hi ↦ ?_)
      (fun i₁ _ i₂ _ h ↦ Fin.rev_injective h)
      (fun j hj ↦ ⟨j.rev, ?_, Fin.rev_rev j⟩)
      (fun i _ ↦ (abs_cos_path_rev n i).symm)
    · have hiR := (Finset.mem_filter.mp hi).2
      have hlt := i.isLt
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Fin.val_rev]; omega⟩
    · have hjL := (Finset.mem_filter.mp hj).2
      have hlt := j.isLt
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Fin.val_rev]; omega⟩
  have hL_eq_Icc :
      ∑ i ∈ L, f i =
        ∑ k ∈ Finset.Icc 1 (n / 2), Real.cos ((k : ℝ) * (Real.pi / ((n : ℝ) + 1))) := by
    refine Finset.sum_bij (fun i _ ↦ i.val + 1)
      (fun i hi ↦ Finset.mem_Icc.mpr ⟨by omega, by
        have := (Finset.mem_filter.mp hi).2; omega⟩)
      (fun i₁ _ i₂ _ h ↦ Fin.ext (by omega))
      (fun k hk ↦ ?_)
      (fun i hi ↦ ?_)
    · obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
      exact ⟨⟨k - 1, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
        by dsimp only; omega⟩
    · have hiL : i.val < n / 2 := (Finset.mem_filter.mp hi).2
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hnonneg : 0 ≤ Real.cos (((i.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)) := by
        refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩
        · linarith [Real.pi_pos, show (0 : ℝ) ≤ ((i.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1) by
            positivity]
        · rw [div_le_div_iff₀ hn_pos two_pos]
          have hle_nat : 2 * (i.val + 1) ≤ n + 1 := by omega
          have hle_real : (2 : ℝ) * ((i.val : ℝ) + 1) ≤ (n : ℝ) + 1 := by exact_mod_cast hle_nat
          nlinarith [Real.pi_pos]
      dsimp only [f]
      rw [abs_of_nonneg hnonneg, Nat.cast_add, Nat.cast_one, mul_div_assoc]
  change ∑ i ∈ (Finset.univ : Finset (Fin n)), f i = _
  rw [hunion, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisjLM, hdisjRM⟩),
    Finset.sum_union hdisjLR, hM_zero, add_zero, hR_eq_L, ← two_mul, hL_eq_Icc]

/-- Adjacency energy of the path graph `pathGraph n` for odd `n`:
`(pathGraph n).energy = 2 * (Real.cot (π / (2 * (n + 1))) - 1)`. -/
theorem energy_pathGraph_of_odd {n : ℕ} (hn : Odd n) :
    (pathGraph n).energy = 2 * (Real.cot (Real.pi / (2 * ((n : ℝ) + 1))) - 1) := by
  rcases hn with ⟨m, rfl⟩
  set θ : ℝ := Real.pi / (2 * (((2 * m + 1 : ℕ) : ℝ) + 1))
  have hdn : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) + 1 := by positivity
  have hθ_pos : 0 < θ := by dsimp [θ]; positivity
  have hθ_lt_pi : θ < Real.pi := by
    dsimp [θ]
    rw [div_lt_iff₀ (by positivity)]
    have hge : (4 : ℝ) ≤ 2 * (((2 * m + 1 : ℕ) : ℝ) + 1) := by push_cast; linarith
    nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi
  have hsin_ne : Real.sin θ ≠ 0 := hsin_pos.ne'
  have hdiv : (2 * m + 1) / 2 = m := by omega
  have hx_half : (Real.pi / (((2 * m + 1 : ℕ) : ℝ) + 1)) / 2 = θ := by
    dsimp [θ]; rw [div_div, mul_comm]
  have hdir := two_mul_sin_mul_sum_cos_Icc (Real.pi / (((2 * m + 1 : ℕ) : ℝ) + 1)) m
  rw [hx_half] at hdir
  have harg : ((2 * m + 1 : ℕ) : ℝ) * θ = Real.pi / 2 - θ := by
    dsimp [θ]
    field_simp [hdn.ne']
    push_cast; ring
  rw [harg, Real.sin_pi_div_two_sub] at hdir
  rw [energy_pathGraph_eq_two_mul_sum_abs_cos, sum_abs_cos_path_eq_two_mul_sum_Icc, hdiv]
  have hmul :
      Real.sin θ *
          (2 * (2 * ∑ k ∈ Finset.Icc 1 m,
            Real.cos ((k : ℝ) * (Real.pi / (((2 * m + 1 : ℕ) : ℝ) + 1))))) =
        Real.sin θ * (2 * (Real.cot θ - 1)) := by
    calc
      Real.sin θ *
            (2 * (2 * ∑ k ∈ Finset.Icc 1 m,
              Real.cos ((k : ℝ) * (Real.pi / (((2 * m + 1 : ℕ) : ℝ) + 1)))))
          = 2 * (2 * Real.sin θ *
              ∑ k ∈ Finset.Icc 1 m,
                Real.cos ((k : ℝ) * (Real.pi / (((2 * m + 1 : ℕ) : ℝ) + 1)))) := by ring
      _ = 2 * (Real.cos θ - Real.sin θ) := by rw [hdir]
      _ = Real.sin θ * (2 * (Real.cot θ - 1)) := by
            rw [Real.cot_eq_cos_div_sin]
            field_simp [hsin_ne]
  exact mul_left_cancel₀ hsin_ne hmul

/-- Adjacency energy of the path graph `pathGraph n` for even `n`:
`(pathGraph n).energy = 2 * ((Real.sin (π / (2 * (n + 1))))⁻¹ - 1)`. -/
theorem energy_pathGraph_of_even {n : ℕ} (hn : Even n) :
    (pathGraph n).energy = 2 * ((Real.sin (Real.pi / (2 * ((n : ℝ) + 1))))⁻¹ - 1) := by
  rcases hn with ⟨m, rfl⟩
  have h2m : m + m = 2 * m := by ring
  rw [h2m]
  set θ : ℝ := Real.pi / (2 * (((2 * m : ℕ) : ℝ) + 1))
  have hdn : (0 : ℝ) < ((2 * m : ℕ) : ℝ) + 1 := by positivity
  have hθ_pos : 0 < θ := by dsimp [θ]; positivity
  have hθ_lt_pi : θ < Real.pi := by
    dsimp [θ]
    rw [div_lt_iff₀ (by positivity)]
    have hge : (2 : ℝ) ≤ 2 * (((2 * m : ℕ) : ℝ) + 1) := by push_cast; linarith
    nlinarith [Real.pi_pos]
  have hsin_ne : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi).ne'
  have hdiv : (2 * m) / 2 = m := by omega
  have hx_half : (Real.pi / (((2 * m : ℕ) : ℝ) + 1)) / 2 = θ := by
    dsimp [θ]; rw [div_div, mul_comm]
  have hdir := two_mul_sin_mul_sum_cos_Icc (Real.pi / (((2 * m : ℕ) : ℝ) + 1)) m
  rw [hx_half] at hdir
  have harg : ((2 * m + 1 : ℕ) : ℝ) * θ = Real.pi / 2 := by
    dsimp [θ]
    field_simp [hdn.ne']
    push_cast; ring
  rw [harg, Real.sin_pi_div_two] at hdir
  rw [energy_pathGraph_eq_two_mul_sum_abs_cos, sum_abs_cos_path_eq_two_mul_sum_Icc, hdiv]
  have hmul :
      Real.sin θ *
          (2 * (2 * ∑ k ∈ Finset.Icc 1 m,
            Real.cos ((k : ℝ) * (Real.pi / (((2 * m : ℕ) : ℝ) + 1))))) =
        Real.sin θ * (2 * ((Real.sin θ)⁻¹ - 1)) := by
    calc
      Real.sin θ *
            (2 * (2 * ∑ k ∈ Finset.Icc 1 m,
              Real.cos ((k : ℝ) * (Real.pi / (((2 * m : ℕ) : ℝ) + 1)))))
          = 2 * (2 * Real.sin θ *
              ∑ k ∈ Finset.Icc 1 m,
                Real.cos ((k : ℝ) * (Real.pi / (((2 * m : ℕ) : ℝ) + 1)))) := by ring
      _ = 2 * (1 - Real.sin θ) := by rw [hdir]
      _ = Real.sin θ * (2 * ((Real.sin θ)⁻¹ - 1)) := by
            field_simp [hsin_ne]
  exact mul_left_cancel₀ hsin_ne hmul

/-- Exact closed-form formula for the adjacency energy of the path graph `pathGraph n` for all
`n : ℕ`, splitting into cotangent (odd `n`) and cosecant (even `n`) branches. -/
theorem energy_pathGraph (n : ℕ) :
    (pathGraph n).energy =
      if Odd n then 2 * (Real.cot (Real.pi / (2 * ((n : ℝ) + 1))) - 1)
      else 2 * ((Real.sin (Real.pi / (2 * ((n : ℝ) + 1))))⁻¹ - 1) := by
  split_ifs with hn
  · exact energy_pathGraph_of_odd hn
  · exact energy_pathGraph_of_even (Nat.not_odd_iff_even.mp hn)

/-- Unified cotangent lower bound on `(pathGraph n).energy` valid for every `n : ℕ`:
`2 * (Real.cot (π / (2 * (n + 1))) - 1) ≤ (pathGraph n).energy`. -/
theorem two_mul_cot_sub_one_le_energy_pathGraph (n : ℕ) :
    2 * (Real.cot (Real.pi / (2 * ((n : ℝ) + 1))) - 1) ≤ (pathGraph n).energy := by
  rw [energy_pathGraph]
  split_ifs with hn
  · exact le_rfl
  · set θ : ℝ := Real.pi / (2 * ((n : ℝ) + 1))
    have hθ_pos : 0 < θ := by dsimp [θ]; positivity
    have hθ_lt_pi : θ < Real.pi := by
      dsimp [θ]
      rw [div_lt_iff₀ (by positivity)]
      have hge : (2 : ℝ) ≤ 2 * ((n : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) n]
      nlinarith [Real.pi_pos]
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi
    have hcot_le : Real.cot θ ≤ (Real.sin θ)⁻¹ := by
      rw [Real.cot_eq_cos_div_sin, div_eq_mul_inv]
      simpa using mul_le_mul_of_nonneg_right (Real.cos_le_one θ) (inv_nonneg.mpr hsin_pos.le)
    linarith

/-- **Cotangent two-pole lower bound**: for every `x ∈ (0, π / 2)`,
`1 / x + 1 / (x - π) < Real.cot x` (equivalently `Real.cot x > 1 / x + 1 / (x - π)`). -/
theorem cot_gt_one_div_add_one_div_sub_pi {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    Real.cot x > 1 / x + 1 / (x - Real.pi) := by
  obtain ⟨hx0, hx_pi2⟩ := hx
  set a : ℝ := Real.pi / 2
  set y : ℝ := a - x
  have hy0 : 0 < y := sub_pos.mpr hx_pi2
  have hya : y < a := by dsimp [y]; linarith
  have ha2_gt : 2 < a ^ 2 := by
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    dsimp [a]
    nlinarith
  set c : ℝ := Real.sqrt (a ^ 2 - 2)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by linarith)
  have hc_sq : c ^ 2 = a ^ 2 - 2 := Real.sq_sqrt (by linarith)
  have hc_lt_a : c < a := by
    have ha_pos : 0 < a := by dsimp [a]; positivity
    nlinarith [sq_nonneg (a - c)]
  let g : ℝ → ℝ := fun t ↦ (a ^ 2 - t ^ 2) * Real.sin t - 2 * t * Real.cos t
  have hg_cont : Continuous g := by fun_prop
  have hg_deriv : ∀ t : ℝ, HasDerivAt g ((a ^ 2 - 2 - t ^ 2) * Real.cos t) t := fun t ↦ by
    have hd1 : HasDerivAt (fun s : ℝ ↦ a ^ 2 - s ^ 2) (0 - 2 * t) t :=
      (hasDerivAt_const t (a ^ 2)).sub (by simpa using hasDerivAt_pow 2 t)
    have hd2 : HasDerivAt (fun s : ℝ ↦ 2 * s) (2 * 1) t :=
      (hasDerivAt_id t).const_mul 2
    have hd := (hd1.mul (Real.hasDerivAt_sin t)).sub (hd2.mul (Real.hasDerivAt_cos t))
    convert hd using 1
    ring
  have hg0 : g 0 = 0 := by simp [g]
  have hga : g a = 0 := by simp [g, a]
  have hg_mono : StrictMonoOn g (Set.Icc 0 c) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 c) hg_cont.continuousOn ?_
    rw [interior_Icc]
    rintro t ⟨ht0, htc⟩
    rw [(hg_deriv t).deriv]
    have ht_sq : t ^ 2 < a ^ 2 - 2 := by
      rw [← hc_sq]
      nlinarith
    have hcos_pos : 0 < Real.cos t :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by dsimp [a] at hc_lt_a; linarith⟩
    exact mul_pos (by linarith) hcos_pos
  have hg_anti : StrictAntiOn g (Set.Icc c a) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc c a) hg_cont.continuousOn ?_
    rw [interior_Icc]
    rintro t ⟨htc, hta⟩
    rw [(hg_deriv t).deriv]
    have ht_sq : a ^ 2 - 2 < t ^ 2 := by
      rw [← hc_sq]
      nlinarith
    have hcos_pos : 0 < Real.cos t :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hta⟩
    exact mul_neg_of_neg_of_pos (by linarith) hcos_pos
  have hgy_pos : 0 < g y := by
    rcases le_total y c with hyc | hcy
    · rw [← hg0]
      exact hg_mono ⟨le_rfl, hc_pos.le⟩ ⟨hy0.le, hyc⟩ hy0
    · rw [← hga]
      exact hg_anti ⟨hcy, hya.le⟩ ⟨hc_lt_a.le, le_rfl⟩ hya
  have hcot_eq : Real.cot x = Real.sin y / Real.cos y := by
    rw [Real.cot_eq_cos_div_sin, ← Real.sin_pi_div_two_sub x, ← Real.cos_pi_div_two_sub x]
  have hcos_y_pos : 0 < Real.cos y :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hya⟩
  have hden_pos : 0 < a ^ 2 - y ^ 2 := by nlinarith
  have hrhs_eq : 1 / x + 1 / (x - Real.pi) = 2 * y / (a ^ 2 - y ^ 2) := by
    have hx_ne : x ≠ 0 := hx0.ne'
    have hxpi_ne : x - Real.pi ≠ 0 := by dsimp [a] at hx_pi2; linarith
    have hden_ne : a ^ 2 - y ^ 2 ≠ 0 := hden_pos.ne'
    rw [div_add_div _ _ hx_ne hxpi_ne, div_eq_div_iff (mul_ne_zero hx_ne hxpi_ne) hden_ne]
    dsimp [y, a]; ring
  rw [hcot_eq, hrhs_eq]
  change 2 * y / (a ^ 2 - y ^ 2) < Real.sin y / Real.cos y
  rw [div_lt_div_iff₀ hden_pos hcos_y_pos]
  dsimp [g] at hgy_pos
  linarith

/-- Rational lower bound on `(pathGraph n).energy` for `n ≥ 1`:
`(pathGraph n).energy > 2 * (4 * n * (n + 1) / ((2 * n + 1) * π) - 1)`. -/
theorem energy_pathGraph_gt {n : ℕ} (hn : 1 ≤ n) :
    (pathGraph n).energy >
      2 * (4 * (n : ℝ) * ((n : ℝ) + 1) / ((2 * (n : ℝ) + 1) * Real.pi) - 1) := by
  set θ : ℝ := Real.pi / (2 * ((n : ℝ) + 1))
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hθ_mem : θ ∈ Set.Ioo 0 (Real.pi / 2) := by
    refine ⟨by dsimp [θ]; positivity, ?_⟩
    dsimp [θ]
    rw [div_lt_div_iff₀ (by positivity) two_pos]
    nlinarith [Real.pi_pos]
  have hcot := cot_gt_one_div_add_one_div_sub_pi hθ_mem
  have hrat :
      1 / θ + 1 / (θ - Real.pi) =
        4 * (n : ℝ) * ((n : ℝ) + 1) / ((2 * (n : ℝ) + 1) * Real.pi) := by
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have hdn_ne : (2 : ℝ) * ((n : ℝ) + 1) ≠ 0 := by positivity
    have h2n1_ne : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
    have hθ_sub : θ - Real.pi = -(Real.pi * (2 * (n : ℝ) + 1)) / (2 * ((n : ℝ) + 1)) := by
      dsimp [θ]
      field_simp [hdn_ne]
      ring
    have h1θ : 1 / θ = 2 * ((n : ℝ) + 1) / Real.pi := by
      dsimp [θ]
      field_simp [hpi_ne, hdn_ne]
    rw [h1θ, hθ_sub]
    field_simp [hpi_ne, hdn_ne, h2n1_ne]
    ring
  rw [hrat] at hcot
  have hle := two_mul_cot_sub_one_le_energy_pathGraph n
  linarith

/-- Scaled rational lower bound on `2 * (pathGraph n).energy` for `n ≥ 1` (matching `E_ℰ(P_n^c)`
when `n ≥ 4`):
`2 * (pathGraph n).energy > 4 * (4 * n * (n + 1) / ((2 * n + 1) * π) - 1)`. -/
theorem two_mul_energy_pathGraph_gt {n : ℕ} (hn : 1 ≤ n) :
    2 * (pathGraph n).energy >
      4 * (4 * (n : ℝ) * ((n : ℝ) + 1) / ((2 * (n : ℝ) + 1) * Real.pi) - 1) := by
  have h := energy_pathGraph_gt hn
  linarith

/-- Algebraic comparison for `n ≥ 7`:
`4 * (4 * n * (n + 1) / ((2 * n + 1) * π) - 1) > 2 * √(8 * n - 7)`. -/
theorem four_mul_path_bound_gt_two_mul_sqrt {n : ℕ} (hn : 7 ≤ n) :
    4 * (4 * (n : ℝ) * ((n : ℝ) + 1) / ((2 * (n : ℝ) + 1) * Real.pi) - 1) >
      2 * Real.sqrt (8 * (n : ℝ) - 7) := by
  have hn_real : (7 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set t : ℝ := (n : ℝ) - 7
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have hx : (n : ℝ) = t + 7 := by dsimp [t]; ring
  have hpi_lt : Real.pi < 63 / 20 := by
    have h := Real.pi_lt_d2
    norm_num at h
    exact h
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have h2x1_pos : 0 < 2 * (n : ℝ) + 1 := by linarith
  have h80_pos : 0 < 80 * (n : ℝ) * ((n : ℝ) + 1) := by positivity
  have hfrac_gt :
      80 * (n : ℝ) * ((n : ℝ) + 1) / (63 * (2 * (n : ℝ) + 1)) <
        4 * (n : ℝ) * ((n : ℝ) + 1) / ((2 * (n : ℝ) + 1) * Real.pi) := by
    rw [div_lt_div_iff₀ (by positivity) (mul_pos h2x1_pos hpi_pos)]
    have h1 := mul_lt_mul_of_pos_left hpi_lt h2x1_pos
    have h2 := mul_lt_mul_of_pos_left h1 h80_pos
    linarith
  suffices hrat :
      2 * Real.sqrt (8 * (n : ℝ) - 7) <
        4 * (80 * (n : ℝ) * ((n : ℝ) + 1) / (63 * (2 * (n : ℝ) + 1)) - 1) by
    linarith
  have hden63_pos : 0 < 63 * (2 * (n : ℝ) + 1) := by positivity
  have hrhs_eq :
      4 * (80 * (n : ℝ) * ((n : ℝ) + 1) / (63 * (2 * (n : ℝ) + 1)) - 1) =
        4 * (80 * (n : ℝ) ^ 2 - 46 * (n : ℝ) - 63) / (63 * (2 * (n : ℝ) + 1)) := by
    field_simp [hden63_pos.ne']
    ring
  rw [hrhs_eq, lt_div_iff₀ hden63_pos]
  have hpoly_pos :
      0 < (4 * (80 * (n : ℝ) ^ 2 - 46 * (n : ℝ) - 63)) ^ 2 -
        (2 * Real.sqrt (8 * (n : ℝ) - 7) * (63 * (2 * (n : ℝ) + 1))) ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by linarith), hx]
    have hring :
        4 ^ 2 * (80 * (t + 7) ^ 2 - 46 * (t + 7) - 63) ^ 2 -
            2 ^ 2 * (8 * (t + 7) - 7) * (63 * (2 * (t + 7) + 1)) ^ 2 =
          102400 * t ^ 4 + 2241408 * t ^ 3 + 16773040 * t ^ 2 + 46238640 * t + 24906700 := by
      ring
    rw [hring]
    positivity
  have hrhs_pos : 0 < 4 * (80 * (n : ℝ) ^ 2 - 46 * (n : ℝ) - 63) := by
    rw [hx]; nlinarith
  have hlhs_nonneg : 0 ≤ 2 * Real.sqrt (8 * (n : ℝ) - 7) * (63 * (2 * (n : ℝ) + 1)) := by
    positivity
  nlinarith

/-- For every `n ≥ 7`, `2 * (pathGraph n).energy > 2 * √(8 * n - 7)`. -/
theorem two_mul_energy_pathGraph_gt_two_mul_sqrt {n : ℕ} (hn : 7 ≤ n) :
    2 * (pathGraph n).energy > 2 * Real.sqrt (8 * (n : ℝ) - 7) :=
  (four_mul_path_bound_gt_two_mul_sqrt hn).trans
    (two_mul_energy_pathGraph_gt (by omega))

/-- Unscaled corollary for `n ≥ 7`: `(pathGraph n).energy > √(8 * n - 7)`. -/
theorem energy_pathGraph_gt_sqrt {n : ℕ} (hn : 7 ≤ n) :
    (pathGraph n).energy > Real.sqrt (8 * (n : ℝ) - 7) := by
  have h := two_mul_energy_pathGraph_gt_two_mul_sqrt hn
  linarith

/-! ### 2. Lovász–Pelikán Minimum Tree Spectral Radius -/

/-- **Lovász–Pelikán spectral-radius lower bound**: every finite tree `T` on `V` satisfies
`2 * cos (π / (|V| + 1)) ≤ T.adjSpectralRadius`. -/
theorem isTree_two_mul_cos_le_adjSpectralRadius {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) :
    2 * Real.cos (Real.pi / ((Fintype.card V : ℝ) + 1)) ≤ T.adjSpectralRadius :=
  hT.two_mul_cos_pi_div_le_adjSpectralRadius

/-- **Lovász–Pelikán equality characterization**: for any finite tree `T` on `V`,
`T.adjSpectralRadius = 2 * cos (π / (|V| + 1))` if and only if `T` is isomorphic to
`pathGraph (Fintype.card V)`. -/
theorem isTree_adjSpectralRadius_eq_two_mul_cos_iff_iso_pathGraph {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) :
    T.adjSpectralRadius = 2 * Real.cos (Real.pi / ((Fintype.card V : ℝ) + 1)) ↔
      Nonempty (T ≃g pathGraph (Fintype.card V)) :=
  hT.adjSpectralRadius_eq_two_mul_cos_pi_div_iff_nonempty_iso

/-- Ordered-eigenvalue form of the Lovász–Pelikán lower bound on `λ₁(T)`. -/
theorem isTree_two_mul_cos_le_adjEigenvalues_zero {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) :
    2 * Real.cos (Real.pi / ((Fintype.card V : ℝ) + 1)) ≤
      T.adjEigenvalues ⟨0, @Fintype.card_pos V _ hT.connected.nonempty⟩ := by
  let _ : Nonempty V := hT.connected.nonempty
  rw [← T.adjSpectralRadius_eq_adjEigenvalues_zero]
  exact hT.two_mul_cos_pi_div_le_adjSpectralRadius

/-- Ordered-eigenvalue form of the Lovász–Pelikán equality characterization on `λ₁(T)`. -/
theorem isTree_adjEigenvalues_zero_eq_two_mul_cos_iff_iso_pathGraph {V : Type*} [Fintype V]
    [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) :
    T.adjEigenvalues ⟨0, @Fintype.card_pos V _ hT.connected.nonempty⟩ =
        2 * Real.cos (Real.pi / ((Fintype.card V : ℝ) + 1)) ↔
      Nonempty (T ≃g pathGraph (Fintype.card V)) := by
  let _ : Nonempty V := hT.connected.nonempty
  rw [← T.adjSpectralRadius_eq_adjEigenvalues_zero]
  exact hT.adjSpectralRadius_eq_two_mul_cos_pi_div_iff_nonempty_iso

/-! ### 3. Acyclic Matching Polynomial = Characteristic Polynomial and Gutman Quasi-Order -/

private def equivUnitSumSubtypeNe {V : Type*} [DecidableEq V] (v : V) :
    V ≃ Unit ⊕ {w : V | w ≠ v} where
  toFun x := if h : x = v then .inl () else .inr ⟨x, h⟩
  invFun
    | .inl () => v
    | .inr w => w.1
  left_inv x := by by_cases h : x = v <;> simp [h]
  right_inv
    | .inl () => by simp
    | .inr w => by
        dsimp only
        split_ifs with h
        · exact (w.2 h).elim
        · rfl

private def induceErasePairIso {V : Type*} (G : SimpleGraph V) (v u : V) (huv : u ≠ v) :
    (G.induce {w : V | w ≠ v}).induce {w : {w : V | w ≠ v} | w ≠ ⟨u, huv⟩} ≃g
      G.induce {w : V | w ≠ v ∧ w ≠ u} where
  toFun w := ⟨w.1.1, w.1.2, fun h ↦ w.2 (Subtype.ext h)⟩
  invFun w := ⟨⟨w.1, w.2.1⟩, fun h ↦ w.2.2 (congrArg Subtype.val h)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private lemma card_subtype_ne {V : Type*} [Fintype V] [DecidableEq V] (v : V) :
    Fintype.card {w : V | w ≠ v} = Fintype.card V - 1 := by
  rw [Fintype.card_of_subtype (Finset.univ.erase v) (fun w ↦ by simp),
    Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]

private lemma card_subtype_ne_pair {V : Type*} [Fintype V] [DecidableEq V] {v u : V}
    (hvu : v ≠ u) :
    Fintype.card {w : V | w ≠ v ∧ w ≠ u} = Fintype.card V - 2 := by
  rw [Fintype.card_of_subtype ((Finset.univ.erase v).erase u) (fun w ↦ by simp [and_comm]),
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hvu.symm, Finset.mem_univ u⟩),
    Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
  omega

private def isoSumOfDegreeZero {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v : V} (hv : G.degree v = 0) :
    G ≃g (⊥ : SimpleGraph Unit) ⊕g G.induce {w : V | w ≠ v} where
  toEquiv := equivUnitSumSubtypeNe v
  map_rel_iff' {x y} := by
    have hno : ∀ z : V, ¬ G.Adj v z := fun z hz ↦ by
      have hpos : 0 < G.degree v := by
        rw [← G.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨z, (G.mem_neighborFinset v z).mpr hz⟩
      omega
    dsimp [equivUnitSumSubtypeNe]
    split_ifs with hxv hyv hyv
    · subst hxv hyv; simp
    · subst hxv; simp [hno y]
    · subst hyv
      exact ⟨fun h ↦ by simp at h, fun hadj ↦ False.elim (hno x hadj.symm)⟩
    · simp

private def isoBridgeJoinOfDegreeOne {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {v u : V} (hvu : G.Adj v u) (huniq : ∀ w : V, G.Adj v w → w = u) :
    G ≃g SimpleGraph.bridgeJoin (⊥ : SimpleGraph Unit) (G.induce {w : V | w ≠ v})
      () ⟨u, hvu.ne.symm⟩ where
  toEquiv := equivUnitSumSubtypeNe v
  map_rel_iff' {x y} := by
    dsimp [equivUnitSumSubtypeNe]
    split_ifs with hxv hyv hyv
    · subst hxv hyv; simp
    · subst hxv
      simp only [SimpleGraph.bridgeJoin_adj_inl_inr, true_and, Subtype.mk.injEq]
      exact ⟨fun h ↦ by subst h; exact hvu, huniq y⟩
    · subst hyv
      simp only [SimpleGraph.bridgeJoin_adj_inr_inl, true_and, Subtype.mk.injEq]
      exact ⟨fun h ↦ by subst h; exact hvu.symm, fun h ↦ huniq x h.symm⟩
    · simp

private lemma isAcyclic_charpoly_eq_matchingPoly_aux :
    ∀ (n : ℕ) {V : Type*} [Fintype V] [DecidableEq V] {F : SimpleGraph V}
      [DecidableRel F.Adj], F.IsAcyclic → Fintype.card V = n →
      (F.adjMatrix ℝ).charpoly = F.matchingPoly := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V _ _ F _ hF hn
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hn
      rw [Matrix.charpoly_isEmpty, SimpleGraph.matchingPoly_def, hn]
      simp
    · have : Nonempty V := Fintype.card_pos_iff.mp (hn ▸ hn_pos)
      obtain ⟨v, hv⟩ := hF.exists_degree_le_one
      have hcv : Fintype.card {w : V | w ≠ v} = n - 1 := by rw [card_subtype_ne, hn]
      have hlt1 : Fintype.card {w : V | w ≠ v} < n := by omega
      have hih1 := ih _ hlt1 (hF.induce _) rfl
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hv with hv0 | hv1
      · have hnb : F.neighborFinset v = ∅ :=
          Finset.card_eq_zero.mp (F.card_neighborFinset_eq_degree v ▸ hv0)
        rw [(isoSumOfDegreeZero hv0).charpoly_adjMatrix_eq ℝ,
          SimpleGraph.charpoly_adjMatrix_sum, SimpleGraph.charpoly_adjMatrix_of_unique,
          F.matchingPoly_eq_X_mul_induce_sub_sum_neighbors v, hnb, Finset.sum_empty, sub_zero,
          hih1]
      · obtain ⟨u, hvu, huniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hv1
        have hnb : F.neighborFinset v = {u} := by
          ext w
          simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
          exact ⟨huniq w, fun h ↦ h ▸ hvu⟩
        have hcvu : Fintype.card {w : V | w ≠ v ∧ w ≠ u} = n - 2 := by
          rw [card_subtype_ne_pair hvu.ne, hn]
        have hlt2 : Fintype.card {w : V | w ≠ v ∧ w ≠ u} < n := by omega
        have hih2 := ih _ hlt2 (hF.induce _) rfl
        have hiso1 := (isoBridgeJoinOfDegreeOne hvu huniq).charpoly_adjMatrix_eq ℝ
        have hiso2 := (induceErasePairIso F v u hvu.ne.symm).charpoly_adjMatrix_eq ℝ
        have hempty : IsEmpty {x : Unit | x ≠ ()} := ⟨fun x ↦ x.2 rfl⟩
        rw [hiso1, SimpleGraph.charpoly_adjMatrix_bridgeJoin,
          SimpleGraph.charpoly_adjMatrix_of_unique,
          SimpleGraph.charpoly_adjMatrix_of_isEmpty
            (G := (⊥ : SimpleGraph Unit).induce {x : Unit | x ≠ ()}),
          one_mul, hiso2, hih1, hih2, F.matchingPoly_eq_X_mul_induce_sub_sum_neighbors v,
          hnb, Finset.sum_singleton]

/-- **Sachs's theorem for acyclic graphs**: for every finite acyclic simple graph `F`, the monic
characteristic polynomial of `F.adjMatrix ℝ` equals the matching polynomial `F.matchingPoly`. -/
theorem isAcyclic_charpoly_adjMatrix_eq_matchingPoly {V : Type*} [Fintype V] [DecidableEq V]
    {F : SimpleGraph V} [DecidableRel F.Adj] (hF : F.IsAcyclic) :
    (F.adjMatrix ℝ).charpoly = F.matchingPoly :=
  isAcyclic_charpoly_eq_matchingPoly_aux (Fintype.card V) hF rfl

/-- **Gutman–Coulson energy identity for acyclic graphs**: for every finite acyclic simple graph
`F`, the adjacency energy `F.energy` equals the Coulson matching energy `F.matchingEnergy`. -/
theorem isAcyclic_energy_eq_matchingEnergy {V : Type*} [Fintype V] [DecidableEq V]
    {F : SimpleGraph V} [DecidableRel F.Adj] (hF : F.IsAcyclic) :
    F.energy = F.matchingEnergy := by
  rw [SimpleGraph.matchingEnergy_eq_sum_abs_roots,
    ← isAcyclic_charpoly_adjMatrix_eq_matchingPoly hF,
    F.roots_charpoly_adjMatrix_real, Multiset.map_map, SimpleGraph.energy_def]
  rfl

/-- Weak monotonicity of adjacency energy on finite acyclic graphs with respect to the matching
quasi-order `SimpleGraph.MatchingLe` (across arbitrary finite vertex types `V` and `W`). -/
theorem isAcyclic_energy_le_of_matchingLe {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {F₁ : SimpleGraph V} {F₂ : SimpleGraph W}
    [DecidableRel F₁.Adj] [DecidableRel F₂.Adj]
    (hF₁ : F₁.IsAcyclic) (hF₂ : F₂.IsAcyclic) (h : F₁.MatchingLe F₂) :
    F₁.energy ≤ F₂.energy := by
  rw [isAcyclic_energy_eq_matchingEnergy hF₁, isAcyclic_energy_eq_matchingEnergy hF₂]
  exact h.matchingEnergy_le

/-- Strict monotonicity of adjacency energy on finite acyclic graphs with respect to the strict
matching quasi-order `SimpleGraph.MatchingLt` (across arbitrary finite vertex types `V` and `W`).
-/
theorem isAcyclic_energy_lt_of_matchingLt {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {F₁ : SimpleGraph V} {F₂ : SimpleGraph W}
    [DecidableRel F₁.Adj] [DecidableRel F₂.Adj]
    (hF₁ : F₁.IsAcyclic) (hF₂ : F₂.IsAcyclic) (h : F₁.MatchingLt F₂) :
    F₁.energy < F₂.energy := by
  rw [isAcyclic_energy_eq_matchingEnergy hF₁, isAcyclic_energy_eq_matchingEnergy hF₂]
  exact h.matchingEnergy_lt

/-- Two finite acyclic graphs with identical `k`-edge matching counts for all `k : ℕ` have equal
adjacency energy. -/
theorem isAcyclic_energy_eq_of_edgeMatchingCount_eq {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {F₁ : SimpleGraph V} {F₂ : SimpleGraph W}
    [DecidableRel F₁.Adj] [DecidableRel F₂.Adj]
    (hF₁ : F₁.IsAcyclic) (hF₂ : F₂.IsAcyclic)
    (hm : ∀ k : ℕ, F₁.edgeMatchingCount k = F₂.edgeMatchingCount k) :
    F₁.energy = F₂.energy :=
  le_antisymm
    (isAcyclic_energy_le_of_matchingLe hF₁ hF₂ fun k ↦ (hm k).le)
    (isAcyclic_energy_le_of_matchingLe hF₂ hF₁ fun k ↦ (hm k).ge)

/-- Under `F₁.MatchingLe F₂`, two finite acyclic graphs have equal adjacency energy if and only if
all their `k`-edge matching counts coincide. -/
theorem isAcyclic_energy_eq_iff_of_matchingLe {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {F₁ : SimpleGraph V} {F₂ : SimpleGraph W}
    [DecidableRel F₁.Adj] [DecidableRel F₂.Adj]
    (hF₁ : F₁.IsAcyclic) (hF₂ : F₂.IsAcyclic) (hle : F₁.MatchingLe F₂) :
    F₁.energy = F₂.energy ↔ ∀ k : ℕ, F₁.edgeMatchingCount k = F₂.edgeMatchingCount k := by
  refine ⟨fun heq k ↦ ?_, isAcyclic_energy_eq_of_edgeMatchingCount_eq hF₁ hF₂⟩
  by_contra hne
  have hlt : F₁.MatchingLt F₂ := ⟨hle, k, lt_of_le_of_ne (hle k) hne⟩
  exact (isAcyclic_energy_lt_of_matchingLt hF₁ hF₂ hlt).ne heq

/-- Two finite acyclic graphs of the same order with equal `k`-edge matching counts for all `k : ℕ`
are cospectral (`charpoly` equality). -/
theorem isAcyclic_charpoly_adjMatrix_eq_of_edgeMatchingCount_eq {V W : Type*}
    [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {F₁ : SimpleGraph V} {F₂ : SimpleGraph W} [DecidableRel F₁.Adj] [DecidableRel F₂.Adj]
    (hF₁ : F₁.IsAcyclic) (hF₂ : F₂.IsAcyclic) (hcard : Fintype.card V = Fintype.card W)
    (hm : ∀ k : ℕ, F₁.edgeMatchingCount k = F₂.edgeMatchingCount k) :
    (F₁.adjMatrix ℝ).charpoly = (F₂.adjMatrix ℝ).charpoly := by
  rw [isAcyclic_charpoly_adjMatrix_eq_matchingPoly hF₁,
    isAcyclic_charpoly_adjMatrix_eq_matchingPoly hF₂,
    F₁.matchingPoly_eq_sum_edgeMatchingCount, F₂.matchingPoly_eq_sum_edgeMatchingCount, hcard]
  exact Finset.sum_congr rfl fun t _ ↦ by rw [hm t]

/-! ### 4. Gutman's Star and Path Energy Extremal Theorem -/

/-- Canonical isomorphism between `SimpleGraph.starGraph r` (centered at `r : V`) and
`SimpleGraph.starGraph (0 : Fin (|V| - 1 + 1))`. -/
@[nolint defsWithUnderscore]
noncomputable def starGraphIsoFin {V : Type*} [Fintype V] [DecidableEq V] (r : V) :
    SimpleGraph.starGraph r ≃g SimpleGraph.starGraph (0 : Fin (Fintype.card V - 1 + 1)) where
  toEquiv :=
    (equivUnitSumSubtypeNe r).trans
      { toFun
          | .inl () => 0
          | .inr w => (Fintype.equivFinOfCardEq (card_subtype_ne r) w).succ
        invFun i :=
          if hi : i = 0 then .inl ()
          else .inr ((Fintype.equivFinOfCardEq (card_subtype_ne r)).symm (i.pred hi))
        left_inv
          | .inl () => by simp
          | .inr w => by simp [Fin.succ_ne_zero]
        right_inv i := by by_cases hi : i = 0 <;> simp [hi] }
  map_rel_iff' {x y} := by
    dsimp [equivUnitSumSubtypeNe]
    split_ifs with hxr hyr hyr
    · subst hxr hyr; simp
    · subst hxr
      simp [(Fin.succ_ne_zero _).symm, Ne.symm hyr]
    · subst hyr
      simp [Fin.succ_ne_zero, hxr]
    · simp only [SimpleGraph.starGraph_adj, Fin.succ_ne_zero, or_self, and_false, false_iff,
        not_and, not_or]
      exact fun _ ↦ ⟨hxr, hyr⟩

/-- Canonical isomorphism between `completeBipartiteGraph (Fin 1) (Fin m)` and
`SimpleGraph.starGraph (0 : Fin (m + 1))`. -/
@[nolint defsWithUnderscore]
def completeBipartiteOneLeftIsoStarFin (m : ℕ) :
    completeBipartiteGraph (Fin 1) (Fin m) ≃g SimpleGraph.starGraph (0 : Fin (m + 1)) where
  toEquiv :=
    { toFun
        | .inl _ => 0
        | .inr j => j.succ
      invFun i := if hi : i = 0 then .inl 0 else .inr (i.pred hi)
      left_inv
        | .inl a => by simp [Subsingleton.elim a 0]
        | .inr j => by simp [Fin.succ_ne_zero]
      right_inv i := by by_cases hi : i = 0 <;> simp [hi] }
  map_rel_iff' {x y} := by
    rcases x with a | b <;> rcases y with c | d
    · simp
    · simp [(Fin.succ_ne_zero d).symm]
    · simp [Fin.succ_ne_zero b]
    · simp [Fin.succ_ne_zero]

/-- Canonical isomorphism between `SimpleGraph.starGraph r` (centered at `r : V`) and the complete
bipartite star `completeBipartiteGraph (Fin 1) (Fin (Fintype.card V - 1))`. -/
@[nolint defsWithUnderscore]
noncomputable def starGraphIsoCompleteBipartite {V : Type*} [Fintype V] [DecidableEq V] (r : V) :
    SimpleGraph.starGraph r ≃g completeBipartiteGraph (Fin 1) (Fin (Fintype.card V - 1)) :=
  (starGraphIsoFin r).trans (completeBipartiteOneLeftIsoStarFin (Fintype.card V - 1)).symm

/-- Every complete bipartite star `completeBipartiteGraph (Fin 1) (Fin m)` is a tree. -/
theorem isTree_completeBipartiteGraph_one_left (m : ℕ) :
    (completeBipartiteGraph (Fin 1) (Fin m)).IsTree := by
  let iso := (completeBipartiteOneLeftIsoStarFin m).symm
  have htree := SimpleGraph.isTree_starGraph (0 : Fin (m + 1))
  exact ⟨htree.connected.map iso.toHom iso.surjective,
    htree.isAcyclic.comap iso.symm.toHom iso.symm.injective⟩

/-- Exact `1`-edge matching count of `completeBipartiteGraph (Fin 1) (Fin m)`: `m_1(K_{1,m}) = m`.
-/
@[simp]
theorem edgeMatchingCount_completeBipartiteGraph_one_left_one (m : ℕ) :
    (completeBipartiteGraph (Fin 1) (Fin m)).edgeMatchingCount 1 = m := by
  rw [SimpleGraph.edgeMatchingCount_completeBipartiteGraph]
  simp

/-- Vanishing of higher matching counts of `completeBipartiteGraph (Fin 1) (Fin m)`:
`m_k(K_{1,m}) = 0` for all `2 ≤ k`. -/
theorem edgeMatchingCount_completeBipartiteGraph_one_left_of_two_le (m : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    (completeBipartiteGraph (Fin 1) (Fin m)).edgeMatchingCount k = 0 := by
  rw [SimpleGraph.edgeMatchingCount_completeBipartiteGraph, Fintype.card_fin,
    Nat.choose_eq_zero_of_lt (by omega : 1 < k), zero_mul, zero_mul]

/-- Exact `1`-edge matching count of `SimpleGraph.starGraph r`: `Fintype.card V - 1`. -/
theorem edgeMatchingCount_starGraph_one {V : Type*} [Fintype V] (r : V) :
    (SimpleGraph.starGraph r).edgeMatchingCount 1 = Fintype.card V - 1 := by
  classical
  rw [(starGraphIsoCompleteBipartite r).edgeMatchingCount_eq,
    edgeMatchingCount_completeBipartiteGraph_one_left_one]

/-- Vanishing of higher matching counts of `SimpleGraph.starGraph r` for `2 ≤ k`. -/
theorem edgeMatchingCount_starGraph_of_two_le {V : Type*} [Fintype V] (r : V)
    {k : ℕ} (hk : 2 ≤ k) :
    (SimpleGraph.starGraph r).edgeMatchingCount k = 0 := by
  classical
  rw [(starGraphIsoCompleteBipartite r).edgeMatchingCount_eq,
    edgeMatchingCount_completeBipartiteGraph_one_left_of_two_le _ hk]

/-- Monic characteristic polynomial of `SimpleGraph.starGraph (0 : Fin (m + 1))` for `1 ≤ m`:
`X ^ (m - 1) * (X ^ 2 - C m)`. -/
theorem charpoly_adjMatrix_starGraph_fin {m : ℕ} (hm : 1 ≤ m) :
    ((SimpleGraph.starGraph (0 : Fin (m + 1))).adjMatrix ℝ).charpoly =
      Polynomial.X ^ (m - 1) * (Polynomial.X ^ 2 - Polynomial.C (m : ℝ)) := by
  have hacyc := SimpleGraph.isAcyclic_starGraph (0 : Fin (m + 1))
  rw [isAcyclic_charpoly_adjMatrix_eq_matchingPoly hacyc,
    SimpleGraph.matchingPoly_eq_sum_edgeMatchingCount, Fintype.card_fin]
  have hsum :
      ∑ t ∈ Finset.range ((m + 1) / 2 + 1),
          Polynomial.C ((-1 : ℝ) ^ t *
            ((SimpleGraph.starGraph (0 : Fin (m + 1))).edgeMatchingCount t : ℝ)) *
            Polynomial.X ^ (m + 1 - 2 * t) =
        ∑ t ∈ Finset.range 2,
          Polynomial.C ((-1 : ℝ) ^ t *
            ((SimpleGraph.starGraph (0 : Fin (m + 1))).edgeMatchingCount t : ℝ)) *
            Polynomial.X ^ (m + 1 - 2 * t) := by
    refine (Finset.sum_subset (Finset.range_mono (by omega)) fun t _ ht ↦ ?_).symm
    rw [Finset.mem_range, not_lt] at ht
    rw [edgeMatchingCount_starGraph_of_two_le _ ht]
    simp
  rw [hsum, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [pow_zero, one_mul, SimpleGraph.edgeMatchingCount_zero, Nat.cast_one, map_one,
    Nat.mul_zero, Nat.sub_zero, pow_one, mul_one, edgeMatchingCount_starGraph_one,
    Fintype.card_fin, Nat.add_sub_cancel, neg_one_mul, map_neg]
  have hexp : m + 1 = (m - 1) + 2 := by omega
  have hsub : m + 1 - 2 = m - 1 := by omega
  rw [hsub]
  nth_rw 1 [hexp]
  rw [pow_add]
  ring

/-- Canonical isomorphism between `SimpleGraph.starGraph (none : Option (Fin m))` and
`SimpleGraph.starGraph (0 : Fin (m + 1))`. -/
@[nolint defsWithUnderscore]
def starGraphOptionIsoFin (m : ℕ) :
    SimpleGraph.starGraph (none : Option (Fin m)) ≃g SimpleGraph.starGraph (0 : Fin (m + 1)) where
  toEquiv :=
    { toFun
        | none => 0
        | some j => j.succ
      invFun i := if hi : i = 0 then none else some (i.pred hi)
      left_inv
        | none => by simp
        | some j => by simp [Fin.succ_ne_zero]
      right_inv i := by by_cases hi : i = 0 <;> simp [hi] }
  map_rel_iff' {x y} := by
    rcases x with _ | b <;> rcases y with _ | d
    · simp
    · simp [(Fin.succ_ne_zero d).symm]
    · simp [Fin.succ_ne_zero b]
    · simp [Fin.succ_ne_zero]

/-- Adjacency energy of `SimpleGraph.starGraph (0 : Fin (m + 1))` on `m + 1` vertices:
`2 * √m`. -/
theorem energy_starGraph_fin (m : ℕ) :
    (SimpleGraph.starGraph (0 : Fin (m + 1))).energy = 2 * Real.sqrt (m : ℝ) := by
  have hacyc := SimpleGraph.isAcyclic_starGraph (0 : Fin (m + 1))
  rw [isAcyclic_energy_eq_matchingEnergy hacyc, SimpleGraph.matchingEnergy_eq_sum_abs_roots]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hmp : (SimpleGraph.starGraph (0 : Fin 1)).matchingPoly = Polynomial.X := by
      rw [SimpleGraph.matchingPoly_eq_sum_edgeMatchingCount, Fintype.card_fin]
      simp
    rw [hmp, Polynomial.roots_X]
    simp
  · rw [← isAcyclic_charpoly_adjMatrix_eq_matchingPoly hacyc, charpoly_adjMatrix_starGraph_fin hm]
    set s : ℝ := Real.sqrt (m : ℝ)
    have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
    have hfac :
        (Polynomial.X : ℝ[X]) ^ 2 - Polynomial.C (m : ℝ) =
          (Polynomial.X - Polynomial.C s) * (Polynomial.X - Polynomial.C (-s)) := by
      rw [← Real.sq_sqrt (Nat.cast_nonneg m)]
      simp only [s, map_neg, map_pow]
      ring
    rw [hfac]
    have hne1 : (Polynomial.X : ℝ[X]) ^ (m - 1) ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
    have hne2 : (Polynomial.X - Polynomial.C s) * (Polynomial.X - Polynomial.C (-s)) ≠ 0 :=
      mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)
    rw [Polynomial.roots_mul (mul_ne_zero hne1 hne2), Polynomial.roots_X_pow,
      Polynomial.roots_mul hne2, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    simp [Multiset.map_nsmul, Multiset.sum_nsmul, abs_of_nonneg hs_nonneg, two_mul]

/-- Adjacency energy of `SimpleGraph.starGraph r` on a finite vertex type `V`:
`2 * √(|V| - 1)`. -/
theorem energy_starGraph {V : Type*} [Fintype V] [DecidableEq V] (r : V) :
    (SimpleGraph.starGraph r).energy = 2 * Real.sqrt ((Fintype.card V - 1 : ℕ) : ℝ) := by
  rw [(starGraphIsoFin r).energy_eq, energy_starGraph_fin]

private def pathGraphInduceNeZeroIso (n : ℕ) :
    (pathGraph (n + 1)).induce {w : Fin (n + 1) | w ≠ 0} ≃g pathGraph n where
  toEquiv :=
    { toFun := fun w ↦ ⟨w.1.val - 1, by
        have hpos : 0 < w.1.val := Nat.pos_of_ne_zero fun h ↦ w.2 (Fin.ext h)
        omega⟩
      invFun := fun i ↦ ⟨i.succ, Fin.succ_ne_zero i⟩
      left_inv := fun w ↦ Subtype.ext <| Fin.ext <| by
        have hpos : 0 < w.1.val := Nat.pos_of_ne_zero fun h ↦ w.2 (Fin.ext h)
        dsimp only [Fin.val_succ]; omega
      right_inv := fun i ↦ Fin.ext <| by dsimp only [Fin.val_succ]; omega }
  map_rel_iff' {x y} := by
    have hx : 0 < x.1.val := Nat.pos_of_ne_zero fun h ↦ x.2 (Fin.ext h)
    have hy : 0 < y.1.val := Nat.pos_of_ne_zero fun h ↦ y.2 (Fin.ext h)
    simp only [Equiv.coe_fn_mk, pathGraph_adj, comap_adj, Function.Embedding.coe_subtype]
    omega

private def pathGraphInduceNeZeroOneIso (n : ℕ) :
    (pathGraph (n + 2)).induce {w : Fin (n + 2) | w ≠ 0 ∧ w ≠ ⟨1, by omega⟩} ≃g pathGraph n where
  toEquiv :=
    { toFun := fun w ↦ ⟨w.1.val - 2, by
        have h0 : w.1.val ≠ 0 := fun h ↦ w.2.1 (Fin.ext h)
        have h1 : w.1.val ≠ 1 := fun h ↦ w.2.2 (Fin.ext h)
        omega⟩
      invFun := fun i ↦ ⟨i.succ.succ, ⟨Fin.succ_ne_zero _, fun h ↦ by
        have hv := congrArg Fin.val h; simp at hv⟩⟩
      left_inv := fun w ↦ Subtype.ext <| Fin.ext <| by
        have h0 : w.1.val ≠ 0 := fun h ↦ w.2.1 (Fin.ext h)
        have h1 : w.1.val ≠ 1 := fun h ↦ w.2.2 (Fin.ext h)
        simp only [Fin.val_succ]; omega
      right_inv := fun i ↦ Fin.ext <| by simp }
  map_rel_iff' {x y} := by
    have hx0 : x.1.val ≠ 0 := fun h ↦ x.2.1 (Fin.ext h)
    have hx1 : x.1.val ≠ 1 := fun h ↦ x.2.2 (Fin.ext h)
    have hy0 : y.1.val ≠ 0 := fun h ↦ y.2.1 (Fin.ext h)
    have hy1 : y.1.val ≠ 1 := fun h ↦ y.2.2 (Fin.ext h)
    simp only [Equiv.coe_fn_mk, pathGraph_adj, comap_adj, Function.Embedding.coe_subtype]
    omega

private lemma edgeMatchingCount_pathGraph_add_two (m t : ℕ) :
    (pathGraph (m + 2)).edgeMatchingCount (t + 1) =
      (pathGraph (m + 1)).edgeMatchingCount (t + 1) + (pathGraph m).edgeMatchingCount t := by
  rw [(pathGraph (m + 2)).edgeMatchingCount_eq_induce_add_sum_neighbors 0 t,
    (pathGraphInduceNeZeroIso (m + 1)).edgeMatchingCount_eq]
  have hnb : (pathGraph (m + 2)).neighborFinset 0 = {⟨1, by omega⟩} := by
    ext j
    simp only [SimpleGraph.mem_neighborFinset, pathGraph_adj, Fin.val_zero, zero_add,
      Finset.mem_singleton]
    refine ⟨fun h ↦ ?_, fun h ↦ by subst h; left; rfl⟩
    rcases h with h | h
    · exact Fin.ext h.symm
    · omega
  rw [hnb, Finset.sum_singleton, (pathGraphInduceNeZeroOneIso m).edgeMatchingCount_eq]

private lemma isAcyclic_matchingLe_pathGraph_aux :
    ∀ (n : ℕ) {V : Type*} [Fintype V] {F : SimpleGraph V},
      F.IsAcyclic → Fintype.card V = n → F.MatchingLe (pathGraph n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V _ F hF hn t
    classical
    cases t with
    | zero => simp
    | succ t =>
      rcases n with _ | _ | m
      · rw [F.edgeMatchingCount_eq_zero_of_gt (by omega)]; exact Nat.zero_le _
      · rw [F.edgeMatchingCount_eq_zero_of_gt (by omega)]; exact Nat.zero_le _
      · have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
        obtain ⟨v, hv⟩ := hF.exists_degree_le_one
        have hcv : Fintype.card {w : V | w ≠ v} = m + 1 := by rw [card_subtype_ne, hn]; omega
        have hle1 := ih (m + 1) (by omega) (hF.induce _) hcv (t + 1)
        rw [F.edgeMatchingCount_eq_induce_add_sum_neighbors v t,
          edgeMatchingCount_pathGraph_add_two]
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hv with hv0 | hv1
        · have hnb : F.neighborFinset v = ∅ :=
            Finset.card_eq_zero.mp (F.card_neighborFinset_eq_degree v ▸ hv0)
          rw [hnb, Finset.sum_empty, add_zero]
          exact hle1.trans (Nat.le_add_right _ _)
        · obtain ⟨u, hvu, huniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hv1
          have hnb : F.neighborFinset v = {u} := by
            ext w; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
            exact ⟨huniq w, fun h ↦ h ▸ hvu⟩
          have hcvu : Fintype.card {w : V | w ≠ v ∧ w ≠ u} = m := by
            rw [card_subtype_ne_pair hvu.ne, hn]; omega
          rw [hnb, Finset.sum_singleton]
          exact Nat.add_le_add hle1 (ih m (by omega) (hF.induce _) hcvu t)

/-- **Gutman's acyclic matching maximality theorem**: every finite acyclic simple graph `F` on `V`
satisfies `F.MatchingLe (pathGraph (Fintype.card V))`. -/
theorem isAcyclic_matchingLe_pathGraph {V : Type*} [Fintype V]
    {F : SimpleGraph V} (hF : F.IsAcyclic) :
    F.MatchingLe (pathGraph (Fintype.card V)) :=
  isAcyclic_matchingLe_pathGraph_aux (Fintype.card V) hF rfl

/-- Every finite acyclic simple graph `F` on `V` has adjacency energy at most
`(pathGraph (Fintype.card V)).energy`. -/
theorem isAcyclic_energy_le_pathGraph {V : Type*} [Fintype V] [DecidableEq V]
    {F : SimpleGraph V} [DecidableRel F.Adj] (hF : F.IsAcyclic) :
    F.energy ≤ (pathGraph (Fintype.card V)).energy :=
  isAcyclic_energy_le_of_matchingLe hF (SimpleGraph.isAcyclic_pathGraph _)
    (isAcyclic_matchingLe_pathGraph hF)

private lemma sub_one_lt_choose_two {d : ℕ} (hd : 3 ≤ d) : d - 1 < d.choose 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  simp only [Nat.choose_succ_succ, Nat.choose_one_right, Nat.choose_zero_right]
  omega

private lemma sub_one_le_choose_two {d : ℕ} (hd : 1 ≤ d) : d - 1 ≤ d.choose 2 := by
  rcases d with _ | _ | _ | k
  · omega
  · decide
  · decide
  · exact (sub_one_lt_choose_two (by omega)).le

private lemma degree_pathGraph_le_two (n : ℕ) (i : Fin n) :
    (pathGraph n).degree i ≤ 2 := by
  rw [← (pathGraph n).card_neighborFinset_eq_degree]
  have hsub :
      (pathGraph n).neighborFinset i ⊆
        Finset.univ.filter fun j : Fin n ↦ j.val + 1 = i.val ∨ i.val + 1 = j.val := by
    intro j hj
    rw [SimpleGraph.mem_neighborFinset, pathGraph_adj] at hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj.symm⟩
  refine (Finset.card_le_card hsub).trans ?_
  by_cases hi0 : 0 < i.val <;> by_cases hin : i.val + 1 < n
  · refine (Finset.card_le_card (t := {⟨i.val - 1, by omega⟩, ⟨i.val + 1, hin⟩})
      fun j hj ↦ ?_).trans Finset.card_le_two
    rcases (Finset.mem_filter.mp hj).2 with h | h
    · exact Finset.mem_insert.mpr (Or.inl (Fin.ext (by dsimp only; omega)))
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Fin.ext h.symm)))
  · refine (Finset.card_le_card (t := {⟨i.val - 1, by omega⟩}) fun j hj ↦ ?_).trans (by simp)
    rcases (Finset.mem_filter.mp hj).2 with h | h
    · exact Finset.mem_singleton.mpr (Fin.ext (by dsimp only; omega))
    · have := j.isLt; omega
  · refine (Finset.card_le_card (t := {⟨i.val + 1, hin⟩}) fun j hj ↦ ?_).trans (by simp)
    rcases (Finset.mem_filter.mp hj).2 with h | h
    · omega
    · exact Finset.mem_singleton.mpr (Fin.ext h.symm)
  · have hempty :
        (Finset.univ.filter fun j : Fin n ↦ j.val + 1 = i.val ∨ i.val + 1 = j.val) = ∅ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      have := j.isLt; omega
    simp [hempty]

private lemma isTree_degree_pos_of_nontrivial {V : Type*} [Fintype V] [Nontrivial V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (v : V) :
    1 ≤ T.degree v := by
  obtain ⟨w, hvw⟩ := exists_ne v
  obtain ⟨p⟩ := hT.connected v w
  cases p with
  | nil => exact absurd rfl hvw
  | @cons _ u _ hvu _ =>
    rw [← T.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨u, (T.mem_neighborFinset v u).mpr hvu⟩

private lemma isTree_sum_degree_sub_one {V : Type*} [Fintype V] [Nontrivial V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) :
    ∑ v : V, (T.degree v - 1) = Fintype.card V - 2 := by
  classical
  have h1 : ∀ v : V, 1 ≤ T.degree v := isTree_degree_pos_of_nontrivial hT
  have hadd : ∑ v : V, (T.degree v - 1) + Fintype.card V = ∑ v : V, T.degree v := by
    calc
      ∑ v : V, (T.degree v - 1) + Fintype.card V
          = ∑ v : V, (T.degree v - 1) + ∑ _v : V, 1 := by simp
      _ = ∑ v : V, (T.degree v - 1 + 1) := Finset.sum_add_distrib.symm
      _ = ∑ v : V, T.degree v := Finset.sum_congr rfl fun v _ ↦ Nat.sub_add_cancel (h1 v)
  have hhand := T.sum_degrees_eq_twice_card_edges
  have hedge := hT.card_edgeFinset
  omega

/-- Every finite tree `T` on `V` not isomorphic to `pathGraph (Fintype.card V)` satisfies
`T.MatchingLt (pathGraph (Fintype.card V))` (strictly fewer `2`-edge matchings). -/
theorem isTree_matchingLt_pathGraph_of_not_iso {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree)
    (hnot_path : ¬ Nonempty (T ≃g pathGraph (Fintype.card V))) :
    T.MatchingLt (pathGraph (Fintype.card V)) := by
  classical
  have hc_ex : ∃ c : V, 3 ≤ T.degree c := by
    by_contra hle; push Not at hle
    exact hnot_path (hT.nonempty_iso_pathGraph_of_degree_le_two fun x ↦ by have := hle x; omega)
  obtain ⟨c, hc3⟩ := hc_ex
  have h4 : 4 ≤ Fintype.card V := by
    have hle := Finset.card_le_card (Finset.subset_univ (insert c (T.neighborFinset c)))
    rw [Finset.card_insert_of_notMem (by simp), T.card_neighborFinset_eq_degree,
      Finset.card_univ] at hle
    omega
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let n := Fintype.card V
  have hnt_fin : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have htreeP : (pathGraph n).IsTree := SimpleGraph.isTree_pathGraph.mpr (by omega)
  have hsumP : ∑ i : Fin n, ((pathGraph n).degree i).choose 2 = n - 2 := by
    have h1P := isTree_degree_pos_of_nontrivial htreeP
    have h2P := degree_pathGraph_le_two n
    calc
      ∑ i : Fin n, ((pathGraph n).degree i).choose 2
          = ∑ i : Fin n, ((pathGraph n).degree i - 1) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hlo := h1P i; have hhi := h2P i
            interval_cases (pathGraph n).degree i <;> decide
      _ = n - 2 := by simpa [Fintype.card_fin] using isTree_sum_degree_sub_one htreeP
  have hsumT : n - 2 < ∑ v : V, (T.degree v).choose 2 := by
    rw [← isTree_sum_degree_sub_one hT]
    exact Finset.sum_lt_sum
      (fun v _ ↦ sub_one_le_choose_two (isTree_degree_pos_of_nontrivial hT v))
      ⟨c, Finset.mem_univ c, sub_one_lt_choose_two hc3⟩
  have hm2_T := T.edgeMatchingCount_two
  have hm2_P := (pathGraph n).edgeMatchingCount_two
  have he_T : T.edgeFinset.card = n - 1 := by have := hT.card_edgeFinset; omega
  have he_P : (pathGraph n).edgeFinset.card = n - 1 := by
    have := htreeP.card_edgeFinset; rw [Fintype.card_fin] at this; omega
  rw [he_T] at hm2_T
  rw [he_P, hsumP] at hm2_P
  refine ⟨isAcyclic_matchingLe_pathGraph hT.isAcyclic, 2, ?_⟩
  change T.edgeMatchingCount 2 < (pathGraph n).edgeMatchingCount 2
  omega

/-- Strict path upper bound on tree adjacency energy: if `T` is a finite tree not isomorphic to
`pathGraph (Fintype.card V)`, then `T.energy < (pathGraph (Fintype.card V)).energy`. -/
theorem isTree_energy_lt_pathGraph_of_not_iso {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree)
    (hnot_path : ¬ Nonempty (T ≃g pathGraph (Fintype.card V))) :
    T.energy < (pathGraph (Fintype.card V)).energy :=
  isAcyclic_energy_lt_of_matchingLt hT.isAcyclic (SimpleGraph.isAcyclic_pathGraph _)
    (isTree_matchingLt_pathGraph_of_not_iso hT hnot_path)

/-- Equality characterization for the path adjacency energy upper bound among finite trees. -/
theorem isTree_energy_eq_pathGraph_iff_iso {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) :
    T.energy = (pathGraph (Fintype.card V)).energy ↔
      Nonempty (T ≃g pathGraph (Fintype.card V)) := by
  refine ⟨fun heq ↦ ?_, fun ⟨φ⟩ ↦ φ.energy_eq⟩
  by_contra hnot
  exact (isTree_energy_lt_pathGraph_of_not_iso hT hnot).ne heq

/-- Every finite tree `T` on `V` dominates the star `completeBipartiteGraph (Fin 1) (Fin (|V| - 1))`
in the matching quasi-order `SimpleGraph.MatchingLe`. -/
theorem isTree_matchingLe_of_completeBipartiteGraph_one_left {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) :
    (completeBipartiteGraph (Fin 1) (Fin (Fintype.card V - 1))).MatchingLe T := by
  classical
  intro t
  rcases t with _ | _ | k
  · simp
  · rw [edgeMatchingCount_completeBipartiteGraph_one_left_one, T.edgeMatchingCount_one]
    have := hT.card_edgeFinset; omega
  · rw [edgeMatchingCount_completeBipartiteGraph_one_left_of_two_le _ (by omega)]
    exact Nat.zero_le _

/-- Every finite tree `T` on `V` dominates `SimpleGraph.starGraph r` (`r : V`) in the matching
quasi-order `SimpleGraph.MatchingLe`. -/
theorem isTree_matchingLe_of_starGraph {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (r : V) :
    (SimpleGraph.starGraph r).MatchingLe T := by
  classical
  exact (starGraphIsoCompleteBipartite r).matchingLe.trans
    (isTree_matchingLe_of_completeBipartiteGraph_one_left hT)

private lemma exists_eq_starGraph_of_isTree_of_edgeMatchingCount_two_eq_zero {V : Type*}
    [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hm2 : T.edgeMatchingCount 2 = 0) :
    ∃ r : V, T = SimpleGraph.starGraph r := by
  classical
  have : Nonempty V := hT.connected.nonempty
  have hno_disj :
      ∀ {a b c d : V}, T.Adj a b → T.Adj c d →
        a ≠ c → a ≠ d → b ≠ c → b ≠ d → False := by
    intro a b c d hab hcd hac had hbc hbd
    have hne_edge : s(a, b) ≠ s(c, d) := by rw [ne_eq, Sym2.eq_iff]; tauto
    have hdisj : Disjoint (s(a, b).toFinset) (s(c, d).toFinset) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      rw [Sym2.mem_toFinset, Sym2.mem_iff] at hz1 hz2
      rcases hz1 with rfl | rfl <;> rcases hz2 with rfl | rfl <;> contradiction
    have hmem : ({s(a, b), s(c, d)} : Finset (Sym2 V)) ∈ T.edgeMatchings 2 := by
      rw [SimpleGraph.mem_edgeMatchings_iff, SimpleGraph.isEdgeMatching_iff_card]
      refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ ?_, Finset.card_pair hne_edge⟩
      · rcases Finset.mem_insert.mp he with rfl | h
        · exact hab
        · rw [Finset.mem_singleton.mp h]; exact hcd
      · rcases Finset.mem_insert.mp he₁ with rfl | h1 <;>
          rcases Finset.mem_insert.mp he₂ with rfl | h2
        · exact absurd rfl hne
        · rw [Finset.mem_singleton.mp h2]; exact hdisj
        · rw [Finset.mem_singleton.mp h1]; exact hdisj.symm
        · rw [Finset.mem_singleton.mp h1, Finset.mem_singleton.mp h2] at hne
          exact absurd rfl hne
    have hpos : 0 < T.edgeMatchingCount 2 := by
      rw [T.edgeMatchingCount_eq_card_edgeMatchings]
      exact Finset.card_pos.mpr ⟨_, hmem⟩
    omega
  by_cases hcard : Fintype.card V ≤ 2
  · obtain ⟨r⟩ := ‹Nonempty V›
    refine ⟨r, SimpleGraph.eq_starGraph_of_isUniversal_of_cliqueFree_three ?_
      hT.isAcyclic.cliqueFree_three⟩
    intro x hrx
    have : Nontrivial V := ⟨⟨r, x, hrx⟩⟩
    have h2 : Fintype.card V = 2 := by have := Fintype.one_lt_card (α := V); omega
    obtain ⟨w, hrw⟩ : ∃ w : V, T.Adj r w := by
      have hdeg := isTree_degree_pos_of_nontrivial hT r
      rw [← T.card_neighborFinset_eq_degree] at hdeg
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hdeg
      exact ⟨w, (T.mem_neighborFinset r w).mp hw⟩
    have huniv : ({r, x} : Finset V) = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        (by rw [Finset.card_univ, h2, Finset.card_pair hrx])
    have hwx : w = x := by
      have hwm : w ∈ ({r, x} : Finset V) := huniv.symm ▸ Finset.mem_univ w
      rcases Finset.mem_insert.mp hwm with rfl | hw'
      · exact absurd rfl hrw.ne
      · exact Finset.mem_singleton.mp hw'
    exact hwx ▸ hrw
  · have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨r, -, hr_max⟩ :=
      Finset.exists_max_image Finset.univ (fun v : V ↦ T.degree v) Finset.univ_nonempty
    have hr_deg2 : 2 ≤ T.degree r := by
      by_contra hlt2
      have hall1 : ∀ v : V, T.degree v ≤ 1 := fun v ↦
        (hr_max v (Finset.mem_univ v)).trans (by omega)
      have hsum_le : ∑ v : V, T.degree v ≤ Fintype.card V :=
        (Finset.sum_le_sum fun v _ ↦ hall1 v).trans (by simp)
      have hhand := T.sum_degrees_eq_twice_card_edges
      have hedge := hT.card_edgeFinset
      omega
    rw [← T.card_neighborFinset_eq_degree] at hr_deg2
    obtain ⟨a, ha, b, hb, hab_ne⟩ :=
      Finset.one_lt_card.mp (by omega : 1 < (T.neighborFinset r).card)
    have hra : T.Adj r a := (T.mem_neighborFinset r a).mp ha
    have hrb : T.Adj r b := (T.mem_neighborFinset r b).mp hb
    refine ⟨r, SimpleGraph.eq_starGraph_of_isUniversal_of_cliqueFree_three ?_
      hT.isAcyclic.cliqueFree_three⟩
    intro x hrx
    by_cases hxa : x = a
    · exact hxa ▸ hra
    · by_cases hxb : x = b
      · exact hxb ▸ hrb
      · have hx_deg := isTree_degree_pos_of_nontrivial hT x
        rw [← T.card_neighborFinset_eq_degree] at hx_deg
        obtain ⟨y, hy⟩ := Finset.card_pos.mp hx_deg
        have hxy : T.Adj x y := (T.mem_neighborFinset x y).mp hy
        by_cases hyr : y = r
        · exact (hyr ▸ hxy).symm
        · have hya : y = a := by
            by_contra hya; exact hno_disj hxy hra hrx.symm hxa hyr hya
          have hyb : y = b := by
            by_contra hyb; exact hno_disj hxy hrb hrx.symm hxb hyr hyb
          exact absurd (hya.symm.trans hyb) hab_ne

/-- Equivalence between star-graph isomorphism formulations for a finite graph `G` on `V` at any
chosen vertex `r : V`. -/
theorem nonempty_iso_starGraph_iff_completeBipartiteGraph {V : Type*} [Fintype V]
    (G : SimpleGraph V) (r : V) :
    Nonempty (G ≃g SimpleGraph.starGraph r) ↔
      Nonempty (G ≃g completeBipartiteGraph (Fin 1) (Fin (Fintype.card V - 1))) := by
  classical
  exact ⟨fun ⟨φ⟩ ↦ ⟨φ.trans (starGraphIsoCompleteBipartite r)⟩,
    fun ⟨ψ⟩ ↦ ⟨ψ.trans (starGraphIsoCompleteBipartite r).symm⟩⟩

/-- Every finite tree `T` on `V` not isomorphic to the star
`completeBipartiteGraph (Fin 1) (Fin (|V| - 1))` strictly dominates that star in
`SimpleGraph.MatchingLt` (with `1 ≤ T.edgeMatchingCount 2`). -/
theorem isTree_matchingLt_of_not_iso_completeBipartiteGraph_one_left {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree)
    (hnot_star : ¬ Nonempty (T ≃g completeBipartiteGraph (Fin 1) (Fin (Fintype.card V - 1)))) :
    (completeBipartiteGraph (Fin 1) (Fin (Fintype.card V - 1))).MatchingLt T := by
  classical
  refine ⟨isTree_matchingLe_of_completeBipartiteGraph_one_left hT, 2, ?_⟩
  rw [edgeMatchingCount_completeBipartiteGraph_one_left_of_two_le _ le_rfl]
  refine Nat.pos_of_ne_zero fun hm2 ↦ ?_
  obtain ⟨r, rfl⟩ := exists_eq_starGraph_of_isTree_of_edgeMatchingCount_two_eq_zero hT hm2
  exact hnot_star ⟨starGraphIsoCompleteBipartite r⟩

/-- Weak star lower bound on tree adjacency energy (`SimpleGraph.starGraph r` form). -/
theorem isTree_energy_starGraph_le {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (r : V) :
    (SimpleGraph.starGraph r).energy ≤ T.energy :=
  isAcyclic_energy_le_of_matchingLe (SimpleGraph.isAcyclic_starGraph r) hT.isAcyclic
    (isTree_matchingLe_of_starGraph hT r)

/-- Strict star lower bound on tree adjacency energy (`SimpleGraph.starGraph r` form). -/
theorem isTree_energy_starGraph_lt_of_not_iso {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (r : V)
    (hnot_star : ¬ Nonempty (T ≃g SimpleGraph.starGraph r)) :
    (SimpleGraph.starGraph r).energy < T.energy := by
  refine isAcyclic_energy_lt_of_matchingLt (SimpleGraph.isAcyclic_starGraph r) hT.isAcyclic ?_
  have hlt := isTree_matchingLt_of_not_iso_completeBipartiteGraph_one_left hT
    (mt (nonempty_iso_starGraph_iff_completeBipartiteGraph T r).mpr hnot_star)
  exact ⟨isTree_matchingLe_of_starGraph hT r,
    let ⟨k, hk⟩ := hlt.2
    ⟨k, by rwa [(starGraphIsoCompleteBipartite r).edgeMatchingCount_eq]⟩⟩

/-- Equality characterization for the star lower bound on tree adjacency energy
(`SimpleGraph.starGraph r` form). -/
theorem isTree_energy_eq_starGraph_iff_iso {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (r : V) :
    T.energy = (SimpleGraph.starGraph r).energy ↔
      Nonempty (T ≃g SimpleGraph.starGraph r) := by
  refine ⟨fun heq ↦ ?_, fun ⟨φ⟩ ↦ φ.energy_eq⟩
  by_contra hnot
  exact (isTree_energy_starGraph_lt_of_not_iso hT r hnot).ne' heq

/-- **Gutman's star and path extremal energy bounds for trees** (`SimpleGraph.starGraph r` form):
for every finite tree `T` on `V` (`r : V`) that is neither isomorphic to `SimpleGraph.starGraph r`
nor to `pathGraph (Fintype.card V)`,
`(SimpleGraph.starGraph r).energy < T.energy ∧ T.energy < (pathGraph (Fintype.card V)).energy`. -/
theorem isTree_energy_starGraph_lt_and_lt_pathGraph {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (r : V)
    (hnot_star : ¬ Nonempty (T ≃g SimpleGraph.starGraph r))
    (hnot_path : ¬ Nonempty (T ≃g pathGraph (Fintype.card V))) :
    (SimpleGraph.starGraph r).energy < T.energy ∧
      T.energy < (pathGraph (Fintype.card V)).energy :=
  ⟨isTree_energy_starGraph_lt_of_not_iso hT r hnot_star,
    isTree_energy_lt_pathGraph_of_not_iso hT hnot_path⟩

/-- Weak star lower bound on tree adjacency energy (`SimpleGraph.starGraph (none : Option ...)`
canonical $K_{1, n - 1}$ form). -/
theorem isTree_energy_starGraph_option_le {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) :
    (SimpleGraph.starGraph (none : Option (Fin (Fintype.card V - 1)))).energy ≤ T.energy := by
  let r : V := hT.connected.nonempty.some
  let iso : SimpleGraph.starGraph r ≃g
      SimpleGraph.starGraph (none : Option (Fin (Fintype.card V - 1))) :=
    (starGraphIsoFin r).trans (starGraphOptionIsoFin (Fintype.card V - 1)).symm
  exact iso.energy_eq.symm.trans_le (isTree_energy_starGraph_le hT r)

/-- Strict star lower bound on tree adjacency energy (`SimpleGraph.starGraph (none : Option ...)`
canonical $K_{1, n - 1}$ form). -/
theorem isTree_energy_starGraph_option_lt_of_not_iso {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree)
    (hnot_star :
      ¬ Nonempty (T ≃g SimpleGraph.starGraph (none : Option (Fin (Fintype.card V - 1))))) :
    (SimpleGraph.starGraph (none : Option (Fin (Fintype.card V - 1)))).energy < T.energy := by
  let r : V := hT.connected.nonempty.some
  let iso : SimpleGraph.starGraph r ≃g
      SimpleGraph.starGraph (none : Option (Fin (Fintype.card V - 1))) :=
    (starGraphIsoFin r).trans (starGraphOptionIsoFin (Fintype.card V - 1)).symm
  exact iso.energy_eq.symm.trans_lt
    (isTree_energy_starGraph_lt_of_not_iso hT r fun ⟨φ⟩ ↦ hnot_star ⟨φ.trans iso⟩)

/-- Equality characterization for the star lower bound on tree adjacency energy
(`SimpleGraph.starGraph (none : Option ...)` canonical $K_{1, n - 1}$ form). -/
theorem isTree_energy_eq_starGraph_option_iff_iso {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) :
    T.energy = (SimpleGraph.starGraph (none : Option (Fin (Fintype.card V - 1)))).energy ↔
      Nonempty (T ≃g SimpleGraph.starGraph (none : Option (Fin (Fintype.card V - 1)))) := by
  refine ⟨fun heq ↦ ?_, fun ⟨φ⟩ ↦ φ.energy_eq⟩
  by_contra hnot
  exact (isTree_energy_starGraph_option_lt_of_not_iso hT hnot).ne' heq

/-- **Gutman's star and path extremal energy bounds for trees** (Lemma 2.3):
for every finite tree `T` on `n = Fintype.card V` vertices that is neither isomorphic to
`K_{1, n - 1}` (`SimpleGraph.starGraph (none : Option (Fin (n - 1)))`) nor to `pathGraph n`,
`E(K_{1, n - 1}) < E(T) < E(P_n)`. -/
theorem isTree_energy_gt_and_lt {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree)
    (hnot_star :
      ¬ Nonempty (T ≃g SimpleGraph.starGraph (none : Option (Fin (Fintype.card V - 1)))))
    (hnot_path : ¬ Nonempty (T ≃g pathGraph (Fintype.card V))) :
    (SimpleGraph.starGraph (none : Option (Fin (Fintype.card V - 1)))).energy < T.energy ∧
      T.energy < (pathGraph (Fintype.card V)).energy :=
  ⟨isTree_energy_starGraph_option_lt_of_not_iso hT hnot_star,
    isTree_energy_lt_pathGraph_of_not_iso hT hnot_path⟩

/-- Concrete `5`-vertex non-vacuity witness: the fork tree on `Fin 5` (with edges `0-1`, `1-2`,
`2-3`, `2-4`) satisfies all hypotheses of `isTree_energy_starGraph_lt_and_lt_pathGraph`
simultaneously. -/
theorem exists_tree_fin_five_not_iso_star_not_iso_path :
    ∃ (T : SimpleGraph (Fin 5)) (dT : DecidableRel T.Adj),
      T.IsTree ∧
        ¬ Nonempty (T ≃g SimpleGraph.starGraph (0 : Fin 5)) ∧
        ¬ Nonempty (T ≃g pathGraph (Fintype.card (Fin 5))) ∧
        (SimpleGraph.starGraph (0 : Fin 5)).energy < @SimpleGraph.energy _ _ _ T dT ∧
        @SimpleGraph.energy _ _ _ T dT < (pathGraph (Fintype.card (Fin 5))).energy := by
  let F : SimpleGraph (Fin 5) :=
    SimpleGraph.fromEdgeSet {s(0, 1), s(1, 2), s(2, 3), s(2, 4)}
  let dF : DecidableRel F.Adj := inferInstance
  have hadj01 : F.Adj 0 1 := by simp [F]
  have hadj12 : F.Adj 1 2 := by simp [F]
  have hadj23 : F.Adj 2 3 := by simp [F]
  have hadj24 : F.Adj 2 4 := by simp [F]
  have hconn : F.Connected := by
    refine ⟨fun u v ↦ ?_⟩
    have hr2 : ∀ x : Fin 5, F.Reachable x 2 := fun x ↦ by
      fin_cases x
      · exact hadj01.reachable.trans hadj12.reachable
      · exact hadj12.reachable
      · exact SimpleGraph.Reachable.refl 2
      · exact hadj23.symm.reachable
      · exact hadj24.symm.reachable
    exact (hr2 u).trans (hr2 v).symm
  have htree : F.IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨hconn, ?_⟩
    have hedge : F.edgeFinset = {s(0, 1), s(1, 2), s(2, 3), s(2, 4)} := by
      ext e
      induction e using Sym2.inductionOn with
      | _ a b => fin_cases a <;> fin_cases b <;> simp [SimpleGraph.mem_edgeFinset, F]
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, hedge]
    decide
  have hdeg2 : F.degree 2 = 3 := by
    have hnb : F.neighborFinset 2 = {1, 3, 4} := by
      ext x; fin_cases x <;> simp [SimpleGraph.mem_neighborFinset, F]
    rw [← F.card_neighborFinset_eq_degree, hnb]; decide
  have hnot_star : ¬ Nonempty (F ≃g SimpleGraph.starGraph (0 : Fin 5)) := by
    rintro ⟨φ⟩
    have h1 : (SimpleGraph.starGraph (0 : Fin 5)).Adj (φ 0) (φ 1) := φ.map_rel_iff.mpr hadj01
    have h2 : (SimpleGraph.starGraph (0 : Fin 5)).Adj (φ 2) (φ 3) := φ.map_rel_iff.mpr hadj23
    rw [SimpleGraph.starGraph_adj] at h1 h2
    rcases h1.2 with h0 | h0 <;> rcases h2.2 with h3 | h3 <;>
      exact absurd (φ.injective (h0.trans h3.symm)) (by decide)
  have hnot_path : ¬ Nonempty (F ≃g pathGraph (Fintype.card (Fin 5))) := by
    rintro ⟨ψ⟩
    have hdegP := degree_pathGraph_le_two (Fintype.card (Fin 5)) (ψ 2)
    have hdeg_eq : F.degree 2 = (pathGraph (Fintype.card (Fin 5))).degree (ψ 2) :=
      (ψ.degree_eq 2).symm
    omega
  have hbounds := isTree_energy_starGraph_lt_and_lt_pathGraph htree 0 hnot_star hnot_path
  exact ⟨F, dF, htree, hnot_star, hnot_path, hbounds.1, hbounds.2⟩

end Papers.arxiv_2301_01708

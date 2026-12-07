module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chikara Nakayama, Tsuyoshi Yoneda,
   "Universality of almost periodic orbits in certain composite functions", arXiv:2310.00290
   (v7), https://arxiv.org/abs/2310.00290. Original paper copyright (c) 2025 the author(s),
   licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Grid Discretization, Pattern Approximations, and Trigonometric Expansion

Formalization of the discrete-time dynamical system setup, Lipschitz orbit estimate, uniform
hypercube grid discretization, finite pattern extraction, approximating orbit construction,
exponential error bound, eventual periodicity, and finite trigonometric expansion from
Chikara Nakayama and Tsuyoshi Yoneda, *Universality of almost periodic orbits in certain
composite functions* (`arXiv:2310.00290v7`, `main.tex`).

## Main declarations

- `Papers.arxiv_2310_00290.hypercube`, `Papers.arxiv_2310_00290.compositeOrbit`,
  `Papers.arxiv_2310_00290.lipschitzOn_of_sSup_quotient`,
  `Papers.arxiv_2310_00290.norm_iterate_sub_le_of_lipschitzOn`,
  `Papers.arxiv_2310_00290.norm_compositeOrbit_sub_le`: hypercube $[-1, 1]^d \subset \mathbb{R}^d$
  in Euclidean $L^2$ norm, composite orbit $y(t) = \Phi^t(y_0)$, Lipschitz supremum bridge, and the
  optimal Lipschitz iterate bound.
- `Papers.arxiv_2310_00290.gridPoint`, `Papers.arxiv_2310_00290.gridFinset`,
  `Papers.arxiv_2310_00290.gridCube`, `Papers.arxiv_2310_00290.discretizeIdx`,
  `Papers.arxiv_2310_00290.discretizeCoord`, `Papers.arxiv_2310_00290.discretizeVec`,
  `Papers.arxiv_2310_00290.discretizedOrbit`: uniform mesh $A = \{2k/K - 1\}_{k=0}^K$,
  coordinatewise and Euclidean nearest-grid-point discretization $\bar y_K(t) \in A^d$, exact
  tie-breaking optimality for $a - \varepsilon$, and the approximation bound $\sqrt{d}/K$.
- `Papers.arxiv_2310_00290.patternSet`, `Papers.arxiv_2310_00290.exists_pattern_enumeration`,
  `Papers.arxiv_2310_00290.nextPattern`, `Papers.arxiv_2310_00290.approxOrbit`,
  `Papers.arxiv_2310_00290.exists_step_alignment_approxOrbit`,
  `Papers.arxiv_2310_00290.norm_approxOrbit_sub_compositeOrbit_succ_le`: finite pattern set in
  $A^d$, explicit enumeration with $N \le (K+1)^d$, next-pattern map, approximating orbit
  $y_K^*(t)$, step-alignment lemma, and one-step error recurrence.
- `Papers.arxiv_2310_00290.errorFactor`,
  `Papers.arxiv_2310_00290.norm_approxOrbit_sub_compositeOrbit_le`,
  `Papers.arxiv_2310_00290.exists_periodic_approxOrbit`,
  `Papers.arxiv_2310_00290.trigSinCoeff`, `Papers.arxiv_2310_00290.trigCosCoeff`,
  `Papers.arxiv_2310_00290.periodic_eq_trig_sum`,
  `Papers.arxiv_2310_00290.exists_approxOrbit_trig_expansion_and_error_bound`,
  `Papers.arxiv_2310_00290.trig_expansion_nonvacuity_dim_two`: error factor
  $C(t) < 2\gamma/(\gamma - 1)$, global error bound $|y_K^*(t) - y(t)| \le C(t)\gamma^t \sqrt{d}/K$,
  eventual periodicity of $y_K^*$, discrete trigonometric expansion for eventually periodic
  sequences, the full trigonometric-expansion and error-bound theorem, and a two-dimensional
  nonlinear non-vacuity benchmark.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2310.00290v7`, lines 120–172 and
319–523):
- `\label{Phi}`, `\label{optimal estimate}`: `Papers.arxiv_2310_00290.hypercube`,
  `Papers.arxiv_2310_00290.compositeOrbit`,
  `Papers.arxiv_2310_00290.compositeOrbit_mem_hypercube`,
  `Papers.arxiv_2310_00290.lipschitzOn_of_sSup_quotient`,
  `Papers.arxiv_2310_00290.norm_iterate_sub_le_of_lipschitzOn`,
  `Papers.arxiv_2310_00290.norm_compositeOrbit_sub_le`.
- `\label{discrete}`: `Papers.arxiv_2310_00290.gridPoint`,
  `Papers.arxiv_2310_00290.gridFinset`, `Papers.arxiv_2310_00290.gridCube`,
  `Papers.arxiv_2310_00290.discretizeIdx`, `Papers.arxiv_2310_00290.discretizeCoord`,
  `Papers.arxiv_2310_00290.discretizeVec`, `Papers.arxiv_2310_00290.discretizedOrbit`,
  `Papers.arxiv_2310_00290.norm_sub_discretizeVec_le`,
  `Papers.arxiv_2310_00290.norm_sub_discretizeVec_le_of_mem_gridCube`,
  `Papers.arxiv_2310_00290.exists_eps_norm_sub_discretizeVec_lt_of_mem_gridCube`,
  `Papers.arxiv_2310_00290.norm_compositeOrbit_sub_discretizedOrbit_le`.
- `\label{all patterns}`,
  `\label{uniform estimates}`: `Papers.arxiv_2310_00290.patternSet`,
  `Papers.arxiv_2310_00290.exists_pattern_enumeration`,
  `Papers.arxiv_2310_00290.nextPattern`, `Papers.arxiv_2310_00290.approxOrbit`,
  `Papers.arxiv_2310_00290.approxOrbit_mem_patternSet`,
  `Papers.arxiv_2310_00290.exists_step_alignment_approxOrbit`,
  `Papers.arxiv_2310_00290.norm_approxOrbit_sub_compositeOrbit_succ_le`.
- `\label{ineq}`, `\label{Theorem 1}`: `Papers.arxiv_2310_00290.errorFactor`,
  `Papers.arxiv_2310_00290.errorFactor_lt_two_mul_div`,
  `Papers.arxiv_2310_00290.errorFactor_mul_pow_le_two_mul_add_one`,
  `Papers.arxiv_2310_00290.norm_approxOrbit_sub_compositeOrbit_le`,
  `Papers.arxiv_2310_00290.exists_periodic_approxOrbit`,
  `Papers.arxiv_2310_00290.periodic_eq_trig_sum`,
  `Papers.arxiv_2310_00290.exists_approxOrbit_trig_expansion_and_error_bound`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_00290

/-! ### 1. Hypercube, composite orbits, and Lipschitz iterate bounds -/

/-- The closed unit hypercube $[-1, 1]^d$ inside `EuclideanSpace ℝ (Fin d)`. -/
def hypercube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {w | ∀ i : Fin d, w i ∈ Set.Icc (-1 : ℝ) 1}

/-- Definitional equality for `hypercube`. -/
lemma hypercube_def (d : ℕ) :
    hypercube d = {w | ∀ i : Fin d, w i ∈ Set.Icc (-1 : ℝ) 1} := by
  rfl

/-- Membership in `hypercube` is coordinatewise containment in $[-1, 1]$. -/
@[simp, grind =]
lemma mem_hypercube_iff {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) :
    w ∈ hypercube d ↔ ∀ i : Fin d, w i ∈ Set.Icc (-1 : ℝ) 1 :=
  Iff.rfl

/-- The origin belongs to `hypercube d`. -/
lemma zero_mem_hypercube (d : ℕ) : (0 : EuclideanSpace ℝ (Fin d)) ∈ hypercube d := by
  intro i
  simp

/-- `hypercube d` is nonempty for every dimension `d`. -/
lemma hypercube_nonempty (d : ℕ) : (hypercube d).Nonempty :=
  ⟨0, zero_mem_hypercube d⟩

/-- Composite orbit $t \mapsto \Phi^{[t]}(y_0)$ generated by a self-map `Φ` from `y₀`. -/
def compositeOrbit {d : ℕ}
    (Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (y₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  Φ^[t] y₀

/-- Definitional equality for `compositeOrbit`. -/
lemma compositeOrbit_def {d : ℕ}
    (Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (y₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    compositeOrbit Φ y₀ t = Φ^[t] y₀ := by
  rfl

/-- At time `0`, `compositeOrbit` equals the initial point `y₀`. -/
@[simp]
lemma compositeOrbit_zero {d : ℕ}
    (Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (y₀ : EuclideanSpace ℝ (Fin d)) :
    compositeOrbit Φ y₀ 0 = y₀ := by
  rfl

/-- Step recurrence for `compositeOrbit`: `compositeOrbit Φ y₀ (t + 1) = Φ (...)`. -/
@[simp]
lemma compositeOrbit_succ {d : ℕ}
    (Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (y₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    compositeOrbit Φ y₀ (t + 1) = Φ (compositeOrbit Φ y₀ t) :=
  Function.iterate_succ_apply' Φ t y₀

/-- Time-shift composition identity for `compositeOrbit`. -/
lemma compositeOrbit_add {d : ℕ}
    (Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (y₀ : EuclideanSpace ℝ (Fin d)) (s t : ℕ) :
    compositeOrbit Φ y₀ (s + t) = compositeOrbit Φ (compositeOrbit Φ y₀ t) s :=
  Function.iterate_add_apply Φ s t y₀

/-- If `Φ` maps `hypercube d` into itself and `y₀ ∈ hypercube d`, then every point on
the composite orbit remains in `hypercube d`. -/
lemma compositeOrbit_mem_hypercube {d : ℕ}
    {Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hΦ : Set.MapsTo Φ (hypercube d) (hypercube d))
    {y₀ : EuclideanSpace ℝ (Fin d)} (hy₀ : y₀ ∈ hypercube d) (t : ℕ) :
    compositeOrbit Φ y₀ t ∈ hypercube d := by
  induction t with
  | zero => simpa using hy₀
  | succ t ih =>
    rw [compositeOrbit_succ]
    exact hΦ ih

/-- Lipschitz iterate bound on `hypercube d`: if `Φ` maps `hypercube d` into itself
with Lipschitz constant `γ ≥ 0`, then `‖Φ^[t] W - Φ^[t] W'‖ ≤ γ ^ t * ‖W - W'‖` for all
`W, W' ∈ hypercube d` and `t : ℕ`. -/
theorem norm_iterate_sub_le_of_lipschitzOn {d : ℕ}
    {Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hΦ : Set.MapsTo Φ (hypercube d) (hypercube d))
    {γ : ℝ} (hγ : 0 ≤ γ)
    (hLip : ∀ W ∈ hypercube d, ∀ W' ∈ hypercube d, ‖Φ W - Φ W'‖ ≤ γ * ‖W - W'‖)
    {W W' : EuclideanSpace ℝ (Fin d)} (hW : W ∈ hypercube d) (hW' : W' ∈ hypercube d)
    (t : ℕ) :
    ‖Φ^[t] W - Φ^[t] W'‖ ≤ γ ^ t * ‖W - W'‖ := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hWt : Φ^[t] W ∈ hypercube d := compositeOrbit_mem_hypercube hΦ hW t
    have hW't : Φ^[t] W' ∈ hypercube d := compositeOrbit_mem_hypercube hΦ hW' t
    calc
      ‖Φ (Φ^[t] W) - Φ (Φ^[t] W')‖
        ≤ γ * ‖Φ^[t] W - Φ^[t] W'‖ := hLip _ hWt _ hW't
      _ ≤ γ * (γ ^ t * ‖W - W'‖) := mul_le_mul_of_nonneg_left ih hγ
      _ = γ ^ (t + 1) * ‖W - W'‖ := by rw [pow_succ', mul_assoc]

/-- Lipschitz orbit separation bound in terms of `compositeOrbit`. -/
theorem norm_compositeOrbit_sub_le {d : ℕ}
    {Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hΦ : Set.MapsTo Φ (hypercube d) (hypercube d))
    {γ : ℝ} (hγ : 0 ≤ γ)
    (hLip : ∀ W ∈ hypercube d, ∀ W' ∈ hypercube d, ‖Φ W - Φ W'‖ ≤ γ * ‖W - W'‖)
    {W W' : EuclideanSpace ℝ (Fin d)} (hW : W ∈ hypercube d) (hW' : W' ∈ hypercube d)
    (t : ℕ) :
    ‖compositeOrbit Φ W t - compositeOrbit Φ W' t‖ ≤ γ ^ t * ‖W - W'‖ :=
  norm_iterate_sub_le_of_lipschitzOn hΦ hγ hLip hW hW' t

/-- Bridge from the supremum Lipschitz quotient definition
`γ = sSup {‖Φ W - Φ W'‖ / ‖W - W'‖ | W, W' ∈ hypercube d, W ≠ W'}` to the pairwise Lipschitz
inequality on `hypercube d`. -/
theorem lipschitzOn_of_sSup_quotient {d : ℕ}
    {Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hbdd : BddAbove
      {r : ℝ | ∃ W ∈ hypercube d, ∃ W' ∈ hypercube d, W ≠ W' ∧ r = ‖Φ W - Φ W'‖ / ‖W - W'‖}) :
    ∀ W ∈ hypercube d, ∀ W' ∈ hypercube d,
      ‖Φ W - Φ W'‖ ≤
        sSup {r : ℝ | ∃ U ∈ hypercube d, ∃ U' ∈ hypercube d, U ≠ U' ∧
          r = ‖Φ U - Φ U'‖ / ‖U - U'‖} * ‖W - W'‖ := by
  intro W hW W' hW'
  rcases eq_or_ne W W' with rfl | hne
  · simp
  · have hpos : 0 < ‖W - W'‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hmem : ‖Φ W - Φ W'‖ / ‖W - W'‖ ∈
        {r : ℝ | ∃ U ∈ hypercube d, ∃ U' ∈ hypercube d, U ≠ U' ∧
          r = ‖Φ U - Φ U'‖ / ‖U - U'‖} :=
      ⟨W, hW, W', hW', hne, rfl⟩
    exact (div_le_iff₀ hpos).mp (le_csSup hbdd hmem)

/-! ### 2. Grid discretization -/

/-- The `k`-th uniform grid point $2k/K - 1$ on $[-1, 1]$. -/
noncomputable def gridPoint (K k : ℕ) : ℝ :=
  2 * (k : ℝ) / (K : ℝ) - 1

/-- Definitional equality for `gridPoint`. -/
lemma gridPoint_def (K k : ℕ) :
    gridPoint K k = 2 * (k : ℝ) / (K : ℝ) - 1 := by
  rfl

/-- At index `0`, `gridPoint` equals `-1`. -/
@[simp]
lemma gridPoint_zero (K : ℕ) : gridPoint K 0 = -1 := by
  simp [gridPoint]

/-- At index `K` (for `K > 0`), `gridPoint` equals `1`. -/
lemma gridPoint_self {K : ℕ} (hK : 0 < K) : gridPoint K K = 1 := by
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  rw [gridPoint, mul_div_cancel_right₀ _ hK0]
  norm_num

/-- For `K > 0`, `gridPoint K` is strictly increasing in `k`. -/
lemma gridPoint_strictMono {K : ℕ} (hK : 0 < K) : StrictMono (gridPoint K) := by
  intro a b hab
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hab' : (a : ℝ) < (b : ℝ) := Nat.cast_lt.mpr hab
  unfold gridPoint
  linarith [div_lt_div_of_pos_right (by linarith : 2 * (a : ℝ) < 2 * (b : ℝ)) hKpos]

/-- For `K > 0` and `k ≤ K`, `gridPoint K k` lies in `[-1, 1]`. -/
lemma gridPoint_mem_Icc {K k : ℕ} (hK : 0 < K) (hk : k ≤ K) :
    gridPoint K k ∈ Set.Icc (-1 : ℝ) 1 := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hk' : (k : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hk
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  rw [Set.mem_Icc, gridPoint]
  constructor
  · have : 0 ≤ 2 * (k : ℝ) / (K : ℝ) := div_nonneg (by linarith) hKpos.le
    linarith
  · have : 2 * (k : ℝ) / (K : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hKpos]
      linarith
    linarith

/-- Consecutive grid points have spacing `2 / K` when `0 < K`. -/
lemma abs_gridPoint_sub_succ {K : ℕ} (hK : 0 < K) (k : ℕ) :
    |gridPoint K k - gridPoint K (k + 1)| = 2 / (K : ℝ) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hK0 : (K : ℝ) ≠ 0 := hKpos.ne'
  have hdiff : gridPoint K k - gridPoint K (k + 1) = -(2 / (K : ℝ)) := by
    simp only [gridPoint, Nat.cast_add, Nat.cast_one]
    field_simp [hK0]
    ring
  rw [hdiff, abs_neg, abs_of_pos (div_pos zero_lt_two hKpos)]

/-- Finite set $A = \{2k/K - 1 \mid 0 \le k \le K\}$ of grid points in `ℝ`. -/
noncomputable def gridFinset (K : ℕ) : Finset ℝ :=
  (Finset.range (K + 1)).image (gridPoint K)

/-- Definitional equality for `gridFinset`. -/
lemma gridFinset_def (K : ℕ) :
    gridFinset K = (Finset.range (K + 1)).image (gridPoint K) := by
  rfl

/-- Membership in `gridFinset K` characterizes points of the form `gridPoint K k` with
`k ≤ K`. -/
lemma mem_gridFinset_iff {K : ℕ} {a : ℝ} :
    a ∈ gridFinset K ↔ ∃ k ≤ K, gridPoint K k = a := by
  simp [gridFinset]

/-- The cardinality of `gridFinset K` is at most `K + 1`. -/
lemma card_gridFinset_le (K : ℕ) : (gridFinset K).card ≤ K + 1 := by
  calc
    (gridFinset K).card ≤ (Finset.range (K + 1)).card := Finset.card_image_le
    _ = K + 1 := Finset.card_range (K + 1)

/-- The discrete product grid $A^d \subset \mathbb{R}^d$ inside `EuclideanSpace ℝ (Fin d)`. -/
def gridCube (d K : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {w | ∀ i : Fin d, w i ∈ (gridFinset K : Set ℝ)}

/-- Definitional equality for `gridCube`. -/
lemma gridCube_def (d K : ℕ) :
    gridCube d K = {w | ∀ i : Fin d, w i ∈ (gridFinset K : Set ℝ)} := by
  rfl

/-- Membership in `gridCube d K` is coordinatewise membership in `gridFinset K`. -/
@[simp, grind =]
lemma mem_gridCube_iff {d K : ℕ} (w : EuclideanSpace ℝ (Fin d)) :
    w ∈ gridCube d K ↔ ∀ i : Fin d, w i ∈ gridFinset K :=
  Iff.rfl

/-- For `K > 0`, the discrete grid cube `gridCube d K` is contained in
`hypercube d`. -/
lemma gridCube_subset_hypercube {d K : ℕ} (hK : 0 < K) :
    gridCube d K ⊆ hypercube d := by
  intro w hw i
  obtain ⟨k, hk, hki⟩ := mem_gridFinset_iff.mp (hw i)
  rw [← hki]
  exact gridPoint_mem_Icc hK hk

/-- Explicit finite set of Euclidean vectors with coordinates in `gridFinset K`. -/
private noncomputable def gridCubeFinset (d K : ℕ) : Finset (EuclideanSpace ℝ (Fin d)) :=
  (Fintype.piFinset fun _ : Fin d ↦ gridFinset K).map
    (WithLp.equiv 2 (Fin d → ℝ)).symm.toEmbedding

private lemma mem_gridCubeFinset_iff {d K : ℕ} (w : EuclideanSpace ℝ (Fin d)) :
    w ∈ gridCubeFinset d K ↔ w ∈ gridCube d K := by
  simp only [gridCubeFinset, Finset.mem_map, Fintype.mem_piFinset, mem_gridCube_iff,
    Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨f, hf, rfl⟩ i
    exact hf i
  · intro hw
    refine ⟨WithLp.equiv 2 (Fin d → ℝ) w, fun i ↦ hw i, ?_⟩
    exact (WithLp.equiv 2 (Fin d → ℝ)).symm_apply_apply w

/-- The discrete product grid `gridCube d K` is finite. -/
lemma finite_gridCube (d K : ℕ) : (gridCube d K).Finite := by
  rw [show gridCube d K = (gridCubeFinset d K : Set (EuclideanSpace ℝ (Fin d))) by
    ext w
    exact (mem_gridCubeFinset_iff w).symm]
  exact (gridCubeFinset d K).finite_toSet

private lemma card_gridCube_toFinset_le (d K : ℕ) :
    (finite_gridCube d K).toFinset.card ≤ (K + 1) ^ d := by
  classical
  have hsub : (finite_gridCube d K).toFinset = gridCubeFinset d K := by
    ext w
    rw [Set.Finite.mem_toFinset, mem_gridCubeFinset_iff]
  rw [hsub]
  calc
    (gridCubeFinset d K).card
      = (Fintype.piFinset fun _ : Fin d ↦ gridFinset K).card := Finset.card_map _
    _ = (gridFinset K).card ^ d := Fintype.card_piFinset_const (gridFinset K) d
    _ ≤ (K + 1) ^ d := Nat.pow_le_pow_left (card_gridFinset_le K) d

/-- Nearest grid index in `{0, ..., K}` for a coordinate `x : ℝ`. -/
noncomputable def discretizeIdx (K : ℕ) (x : ℝ) : ℕ :=
  min K ⌊(x + 1) * (K : ℝ) / 2 + 1 / 2⌋₊

/-- Definitional equality for `discretizeIdx`. -/
lemma discretizeIdx_def (K : ℕ) (x : ℝ) :
    discretizeIdx K x = min K ⌊(x + 1) * (K : ℝ) / 2 + 1 / 2⌋₊ := by
  rfl

/-- `discretizeIdx K x` is always at most `K`. -/
lemma discretizeIdx_le (K : ℕ) (x : ℝ) : discretizeIdx K x ≤ K :=
  min_le_left _ _

/-- Nearest grid point in `gridFinset K` to a real coordinate `x`. -/
noncomputable def discretizeCoord (K : ℕ) (x : ℝ) : ℝ :=
  gridPoint K (discretizeIdx K x)

/-- Definitional equality for `discretizeCoord`. -/
lemma discretizeCoord_def (K : ℕ) (x : ℝ) :
    discretizeCoord K x = gridPoint K (discretizeIdx K x) := by
  rfl

/-- For every `x : ℝ`, `discretizeCoord K x` belongs to `gridFinset K`. -/
lemma discretizeCoord_mem_gridFinset {K : ℕ} (x : ℝ) :
    discretizeCoord K x ∈ gridFinset K :=
  mem_gridFinset_iff.mpr ⟨discretizeIdx K x, discretizeIdx_le K x, rfl⟩

private lemma discretizeIdx_eq_floor {K : ℕ} (hK : 0 < K) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    discretizeIdx K x = ⌊(x + 1) * (K : ℝ) / 2 + 1 / 2⌋₊ := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hx0 : 0 ≤ x + 1 := by linarith [hx.1]
  have hx2 : x + 1 ≤ 2 := by linarith [hx.2]
  have hu_le : (x + 1) * (K : ℝ) / 2 ≤ (K : ℝ) := by
    have hmul : (x + 1) * (K : ℝ) ≤ 2 * (K : ℝ) :=
      mul_le_mul_of_nonneg_right hx2 hKpos.le
    linarith
  have hlt : (x + 1) * (K : ℝ) / 2 + 1 / 2 < ((K + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]
    linarith
  have hfloor_lt : ⌊(x + 1) * (K : ℝ) / 2 + 1 / 2⌋₊ < K + 1 :=
    Nat.floor_lt' (by omega) |>.mpr hlt
  exact min_eq_right (Nat.lt_succ_iff.mp hfloor_lt)

private lemma abs_u_sub_floor_le_half {u : ℝ} (hu : 0 ≤ u) :
    |u - (⌊u + 1 / 2⌋₊ : ℝ)| ≤ 1 / 2 := by
  have hnn : 0 ≤ u + 1 / 2 := by linarith
  have hle : (⌊u + 1 / 2⌋₊ : ℝ) ≤ u + 1 / 2 := Nat.floor_le hnn
  have hlt : u + 1 / 2 < (⌊u + 1 / 2⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (u + 1 / 2)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Coordinatewise discretization error bound: for `K > 0` and `x ∈ [-1, 1]`,
`|x - discretizeCoord K x| ≤ 1 / K`. -/
lemma abs_sub_discretizeCoord_le {K : ℕ} (hK : 0 < K) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |x - discretizeCoord K x| ≤ 1 / (K : ℝ) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hK0 : (K : ℝ) ≠ 0 := hKpos.ne'
  let u : ℝ := (x + 1) * (K : ℝ) / 2
  have hu : 0 ≤ u := by
    dsimp [u]
    have hx0 : 0 ≤ x + 1 := by linarith [hx.1]
    positivity
  have hidx : discretizeIdx K x = ⌊u + 1 / 2⌋₊ := discretizeIdx_eq_floor hK hx
  have hx_eq : x - discretizeCoord K x = 2 * (u - (⌊u + 1 / 2⌋₊ : ℝ)) / (K : ℝ) := by
    rw [discretizeCoord, hidx, gridPoint]
    dsimp [u]
    field_simp [hK0]
    ring
  rw [hx_eq, abs_div, abs_mul, abs_of_pos zero_lt_two, abs_of_pos hKpos]
  have habs := abs_u_sub_floor_le_half hu
  have hmul : 2 * |u - (⌊u + 1 / 2⌋₊ : ℝ)| ≤ 1 := by linarith
  exact div_le_div_of_nonneg_right hmul hKpos.le

/-- Nearest-point property on `gridFinset K`: for `K > 0` and `x ∈ [-1, 1]`, `discretizeCoord K x`
minimizes `|x - a|` over all `a ∈ gridFinset K`. -/
lemma abs_sub_discretizeCoord_le_of_mem_gridFinset {K : ℕ} (hK : 0 < K) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) {a : ℝ} (ha : a ∈ gridFinset K) :
    |x - discretizeCoord K x| ≤ |x - a| := by
  obtain ⟨j, -, rfl⟩ := mem_gridFinset_iff.mp ha
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hK0 : (K : ℝ) ≠ 0 := hKpos.ne'
  let u : ℝ := (x + 1) * (K : ℝ) / 2
  have hu : 0 ≤ u := by
    dsimp [u]
    have hx0 : 0 ≤ x + 1 := by linarith [hx.1]
    positivity
  let m : ℕ := ⌊u + 1 / 2⌋₊
  have hidx : discretizeIdx K x = m := discretizeIdx_eq_floor hK hx
  have h1 : x - discretizeCoord K x = 2 * (u - (m : ℝ)) / (K : ℝ) := by
    rw [discretizeCoord, hidx, gridPoint]
    dsimp [u, m]
    field_simp [hK0]
    ring
  have h2 : x - gridPoint K j = 2 * (u - (j : ℝ)) / (K : ℝ) := by
    rw [gridPoint]
    dsimp [u]
    field_simp [hK0]
    ring
  rw [h1, h2, abs_div, abs_div, abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_of_pos hKpos]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ zero_le_two) hKpos.le
  have hm_le : |u - (m : ℝ)| ≤ 1 / 2 := abs_u_sub_floor_le_half hu
  have hfloor_le : (m : ℝ) ≤ u + 1 / 2 := Nat.floor_le (by linarith)
  have hfloor_lt : u + 1 / 2 < (m : ℝ) + 1 := Nat.lt_floor_add_one (u + 1 / 2)
  rcases lt_trichotomy j m with hjm | rfl | hmj
  · have hj_le : (j : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hjm
    have hdiff : 1 / 2 ≤ u - (j : ℝ) := by linarith
    exact hm_le.trans (hdiff.trans (le_abs_self _))
  · exact le_rfl
  · have hm_le_j : (m : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hmj
    have hdiff : 1 / 2 ≤ (j : ℝ) - u := by linarith
    exact hm_le.trans (hdiff.trans (neg_le_abs (u - (j : ℝ)) |>.trans_eq' (by ring_nf)))

/-- Coordinatewise discretization of a vector in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def discretizeVec {d : ℕ} (K : ℕ)
    (w : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm (fun i ↦ discretizeCoord K (w i))

/-- Definitional equality for `discretizeVec`. -/
lemma discretizeVec_def {d : ℕ} (K : ℕ) (w : EuclideanSpace ℝ (Fin d)) :
    discretizeVec K w = (WithLp.equiv 2 (Fin d → ℝ)).symm (fun i ↦ discretizeCoord K (w i)) := by
  rfl

/-- Coordinate evaluation of `discretizeVec`. -/
@[simp]
lemma discretizeVec_apply {d : ℕ} (K : ℕ) (w : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    discretizeVec K w i = discretizeCoord K (w i) := by
  rfl

/-- Every discretized vector `discretizeVec K w` lies in `gridCube d K`. -/
lemma discretizeVec_mem_gridCube {d K : ℕ} (w : EuclideanSpace ℝ (Fin d)) :
    discretizeVec K w ∈ gridCube d K :=
  fun i ↦ discretizeCoord_mem_gridFinset (w i)

/-- Euclidean $L^2$ approximation error bound for `discretizeVec`:
`‖w - discretizeVec K w‖ ≤ Real.sqrt d / K` for `K > 0` and `w ∈ hypercube d`. -/
lemma norm_sub_discretizeVec_le {d K : ℕ} (hK : 0 < K)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ hypercube d) :
    ‖w - discretizeVec K w‖ ≤ Real.sqrt d / (K : ℝ) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hrhs : 0 ≤ Real.sqrt d / (K : ℝ) := div_nonneg (Real.sqrt_nonneg d) hKpos.le
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.mpr ⟨hrhs, ?_⟩
  have hterm : ∀ i : Fin d, ‖(w - discretizeVec K w) i‖ ^ 2 ≤ (1 / (K : ℝ)) ^ 2 := by
    intro i
    simp only [PiLp.sub_apply, discretizeVec_apply, Real.norm_eq_abs, sq_abs]
    have hcoord := abs_sub_discretizeCoord_le hK (hw i)
    have hsq : |w i - discretizeCoord K (w i)| ^ 2 ≤ (1 / (K : ℝ)) ^ 2 :=
      sq_le_sq' (by linarith [abs_nonneg (w i - discretizeCoord K (w i))]) hcoord
    simpa [sq_abs] using hsq
  calc
    ∑ i : Fin d, ‖(w - discretizeVec K w) i‖ ^ 2
      ≤ ∑ _i : Fin d, (1 / (K : ℝ)) ^ 2 := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (d : ℝ) * (1 / (K : ℝ)) ^ 2 := by simp
    _ = (Real.sqrt d / (K : ℝ)) ^ 2 := by
      field_simp [hKpos.ne']
      rw [Real.sq_sqrt (Nat.cast_nonneg d)]

/-- Euclidean optimality of `discretizeVec` on `gridCube d K`: for `K > 0` and
`w ∈ hypercube d`, `discretizeVec K w` minimizes `‖w - a‖` over all `a ∈ gridCube d K`. -/
lemma norm_sub_discretizeVec_le_of_mem_gridCube {d K : ℕ} (hK : 0 < K)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ hypercube d)
    {a : EuclideanSpace ℝ (Fin d)} (ha : a ∈ gridCube d K) :
    ‖w - discretizeVec K w‖ ≤ ‖w - a‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [PiLp.sub_apply, discretizeVec_apply, Real.norm_eq_abs, sq_abs]
  have hcoord := abs_sub_discretizeCoord_le_of_mem_gridFinset hK (hw i) (ha i)
  have hsq : |w i - discretizeCoord K (w i)| ^ 2 ≤ |w i - a i| ^ 2 :=
    sq_le_sq' (by linarith [abs_nonneg (w i - discretizeCoord K (w i))]) hcoord
  simpa [sq_abs] using hsq

private lemma abs_sub_discretizeCoord_lt_of_eps {K : ℕ} (hK : 0 < K) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) {a : ℝ} (ha : a ∈ gridFinset K)
    (hne : a ≠ discretizeCoord K x) {ε : ℝ} (hε0 : 0 < ε)
    (hεx : ε < discretizeCoord K x + 1 / (K : ℝ) - x) :
    |x - (discretizeCoord K x - ε)| < |x - (a - ε)| := by
  obtain ⟨j, -, rfl⟩ := mem_gridFinset_iff.mp ha
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hK0 : (K : ℝ) ≠ 0 := hKpos.ne'
  have h2K : 2 / (K : ℝ) = 2 * (1 / (K : ℝ)) := by ring
  let u : ℝ := (x + 1) * (K : ℝ) / 2
  let m : ℕ := ⌊u + 1 / 2⌋₊
  have hidx : discretizeIdx K x = m := discretizeIdx_eq_floor hK hx
  have hdc : discretizeCoord K x = gridPoint K m := by rw [discretizeCoord, hidx]
  have hjm_ne : j ≠ m := fun h ↦ hne (by rw [hdc, h])
  have hlo : discretizeCoord K x - 1 / (K : ℝ) ≤ x := by
    have h1 := (abs_le.mp (abs_sub_discretizeCoord_le hK hx)).1
    linarith
  have hlhs : |x - (discretizeCoord K x - ε)| < 1 / (K : ℝ) :=
    abs_lt.mpr ⟨by linarith, by linarith⟩
  have hdiff_grid :
      ∀ r s : ℕ, gridPoint K r - gridPoint K s = 2 * ((r : ℝ) - (s : ℝ)) / (K : ℝ) := by
    intro r s
    rw [gridPoint, gridPoint]
    field_simp [hK0]
    ring
  refine hlhs.trans_le ?_
  rcases lt_or_gt_of_ne hjm_ne with hjm | hmj
  · have hj_le : (j : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hjm
    have hgap : gridPoint K j ≤ discretizeCoord K x - 2 * (1 / (K : ℝ)) := by
      have h1 := hdiff_grid m j
      have h2 : 2 / (K : ℝ) ≤ 2 * ((m : ℝ) - (j : ℝ)) / (K : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hKpos.le
      rw [← hdc] at h1
      linarith
    exact le_trans (by linarith : 1 / (K : ℝ) ≤ x - (gridPoint K j - ε)) (le_abs_self _)
  · have hm_le : (m : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hmj
    have hgap : discretizeCoord K x + 2 * (1 / (K : ℝ)) ≤ gridPoint K j := by
      have h1 := hdiff_grid j m
      have h2 : 2 / (K : ℝ) ≤ 2 * ((j : ℝ) - (m : ℝ)) / (K : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hKpos.le
      rw [← hdc] at h1
      linarith
    have hrhs : 1 / (K : ℝ) ≤ (gridPoint K j - ε) - x := by linarith
    exact le_trans hrhs (by rw [← abs_neg, neg_sub]; exact le_abs_self _)

/-- Strict tie-breaking optimality matching `\argmin_{a ∈ A^d} |w - (a - ε)|` for sufficiently
small `ε > 0`: for every `K > 0` and `w ∈ hypercube d`, there exists `ε₀ > 0` such that for all
`0 < ε < ε₀` and every `a ∈ gridCube d K` with `a ≠ discretizeVec K w`, `discretizeVec K w` is
strictly closer to `w` than `a` after subtracting `ε` from every grid coordinate. -/
lemma exists_eps_norm_sub_discretizeVec_lt_of_mem_gridCube {d K : ℕ} (hK : 0 < K)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ hypercube d) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ a ∈ gridCube d K, a ≠ discretizeVec K w →
        let shift : EuclideanSpace ℝ (Fin d) := (WithLp.equiv 2 (Fin d → ℝ)).symm fun _ ↦ ε
        ‖w - (discretizeVec K w - shift)‖ < ‖w - (a - shift)‖ := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hK0 : (K : ℝ) ≠ 0 := hKpos.ne'
  have hmargin : ∀ i : Fin d, 0 < discretizeCoord K (w i) + 1 / (K : ℝ) - w i := by
    intro i
    let u : ℝ := (w i + 1) * (K : ℝ) / 2
    have hidx : discretizeIdx K (w i) = ⌊u + 1 / 2⌋₊ := discretizeIdx_eq_floor hK (hw i)
    have hlt : u + 1 / 2 < (⌊u + 1 / 2⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (u + 1 / 2)
    have heq : discretizeCoord K (w i) + 1 / (K : ℝ) - w i =
        2 * ((⌊u + 1 / 2⌋₊ : ℝ) + 1 - (u + 1 / 2)) / (K : ℝ) := by
      rw [discretizeCoord, hidx, gridPoint]
      dsimp [u]
      field_simp [hK0]
      ring
    rw [heq]
    exact div_pos (mul_pos zero_lt_two (by linarith)) hKpos
  let S : Finset ℝ := insert (1 / (K : ℝ))
    (Finset.univ.image fun i : Fin d ↦ discretizeCoord K (w i) + 1 / (K : ℝ) - w i)
  have hS_ne : S.Nonempty := Finset.insert_nonempty _ _
  refine ⟨S.min' hS_ne, ?_, fun ε hε0 hε_lt a ha hne ↦ ?_⟩
  · change 0 < S.min' hS_ne
    rw [Finset.lt_min'_iff]
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr'
    · exact div_pos zero_lt_one hKpos
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hr'
      exact hmargin i
  · intro shift
    have hεi : ∀ i : Fin d, ε < discretizeCoord K (w i) + 1 / (K : ℝ) - w i := fun i ↦
      lt_of_lt_of_le hε_lt <|
        Finset.min'_le S _
          (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    have hex : ∃ i : Fin d, a i ≠ discretizeCoord K (w i) := by
      by_contra hall
      push Not at hall
      exact hne (by ext i; exact hall i)
    obtain ⟨i₀, hi₀⟩ := hex
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_lt_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) ?_
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · simp only [PiLp.sub_apply, discretizeVec_apply, Real.norm_eq_abs, sq_abs, shift,
        WithLp.equiv_symm_apply]
      rcases eq_or_ne (a i) (discretizeCoord K (w i)) with hEq | hNe
      · rw [hEq]
      · exact (sq_lt_sq.mpr
          (abs_sub_discretizeCoord_lt_of_eps hK (hw i) (ha i) hNe hε0 (hεi i))).le
    · simp only [PiLp.sub_apply, discretizeVec_apply, Real.norm_eq_abs, sq_abs, shift,
        WithLp.equiv_symm_apply]
      exact sq_lt_sq.mpr
        (abs_sub_discretizeCoord_lt_of_eps hK (hw i₀) (ha i₀) hi₀ hε0 (hεi i₀))

/-- Discretized orbit $\bar y_K(t)$ obtained by rounding `compositeOrbit Φ y₀ t` to
`gridCube d K`. -/
noncomputable def discretizedOrbit {d : ℕ}
    (Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (y₀ : EuclideanSpace ℝ (Fin d)) (K t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  discretizeVec K (compositeOrbit Φ y₀ t)

/-- Definitional equality for `discretizedOrbit`. -/
lemma discretizedOrbit_def {d : ℕ}
    (Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (y₀ : EuclideanSpace ℝ (Fin d)) (K t : ℕ) :
    discretizedOrbit Φ y₀ K t = discretizeVec K (compositeOrbit Φ y₀ t) := by
  rfl

/-- Every point of `discretizedOrbit` lies in `gridCube d K`. -/
lemma discretizedOrbit_mem_gridCube {d : ℕ}
    (Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (y₀ : EuclideanSpace ℝ (Fin d)) (K t : ℕ) :
    discretizedOrbit Φ y₀ K t ∈ gridCube d K :=
  discretizeVec_mem_gridCube (compositeOrbit Φ y₀ t)

/-- Discretization error along the composite orbit: if `Φ` preserves `hypercube d`,
`y₀ ∈ hypercube d`, and `K > 0`, then `‖compositeOrbit Φ y₀ t - discretizedOrbit Φ y₀ K t‖ ≤
Real.sqrt d / K`. -/
lemma norm_compositeOrbit_sub_discretizedOrbit_le {d : ℕ}
    {Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hΦ : Set.MapsTo Φ (hypercube d) (hypercube d))
    {y₀ : EuclideanSpace ℝ (Fin d)} (hy₀ : y₀ ∈ hypercube d)
    {K : ℕ} (hK : 0 < K) (t : ℕ) :
    ‖compositeOrbit Φ y₀ t - discretizedOrbit Φ y₀ K t‖ ≤ Real.sqrt d / (K : ℝ) :=
  norm_sub_discretizeVec_le hK (compositeOrbit_mem_hypercube hΦ hy₀ t)

/-! ### 3. Pattern classification, next-value operator, and approximating sequence -/

/-- Set of all discretized orbit states $\{\bar y_K(t) \mid t \in \mathbb{N}\}$. -/
noncomputable def patternSet {d : ℕ}
    (Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (y₀ : EuclideanSpace ℝ (Fin d)) (K : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  Set.range (discretizedOrbit Φ y₀ K)

/-- Definitional equality for `patternSet`. -/
lemma patternSet_def {d : ℕ}
    (Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (y₀ : EuclideanSpace ℝ (Fin d)) (K : ℕ) :
    patternSet Φ y₀ K = Set.range (discretizedOrbit Φ y₀ K) := by
  rfl

/-- Membership in `patternSet` characterizes points realized by
`discretizedOrbit`. -/
@[simp, grind =]
lemma mem_patternSet_iff {d : ℕ}
    (Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (y₀ : EuclideanSpace ℝ (Fin d)) (K : ℕ) (w : EuclideanSpace ℝ (Fin d)) :
    w ∈ patternSet Φ y₀ K ↔ ∃ t : ℕ, discretizedOrbit Φ y₀ K t = w :=
  Iff.rfl

/-- Every pattern realized in `patternSet` lies in `gridCube d K`. -/
lemma patternSet_subset_gridCube {d : ℕ}
    (Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (y₀ : EuclideanSpace ℝ (Fin d)) (K : ℕ) :
    patternSet Φ y₀ K ⊆ gridCube d K := by
  rintro w ⟨t, rfl⟩
  exact discretizedOrbit_mem_gridCube Φ y₀ K t

/-- The set of realized discretized patterns `patternSet` is finite. -/
lemma finite_patternSet {d : ℕ}
    (Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (y₀ : EuclideanSpace ℝ (Fin d)) (K : ℕ) :
    (patternSet Φ y₀ K).Finite :=
  (finite_gridCube d K).subset (patternSet_subset_gridCube Φ y₀ K)

/-- Explicit finite enumeration of all distinct discretized patterns in `patternSet`
with `N ≤ (K + 1) ^ d`. -/
theorem exists_pattern_enumeration {d : ℕ}
    (Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (y₀ : EuclideanSpace ℝ (Fin d)) (K : ℕ) :
    ∃ (N : ℕ) (σ : Fin N → EuclideanSpace ℝ (Fin d)),
      N ≤ (K + 1) ^ d ∧ Function.Injective σ ∧
        (∀ n : Fin N, σ n ∈ gridCube d K) ∧
        (∀ t : ℕ, ∃ n : Fin N, σ n = discretizedOrbit Φ y₀ K t) ∧
        (∀ n : Fin N, ∃ t : ℕ, σ n = discretizedOrbit Φ y₀ K t) := by
  classical
  let S : Finset (EuclideanSpace ℝ (Fin d)) := (finite_patternSet Φ y₀ K).toFinset
  let e : S ≃ Fin S.card := S.equivFin
  let σ : Fin S.card → EuclideanSpace ℝ (Fin d) := fun n ↦ (e.symm n).1
  refine ⟨S.card, σ, ?_, ?_, ?_, ?_, ?_⟩
  · have hsub : S ⊆ (finite_gridCube d K).toFinset := by
      intro w hw
      rw [Set.Finite.mem_toFinset] at hw ⊢
      exact patternSet_subset_gridCube Φ y₀ K hw
    exact (Finset.card_le_card hsub).trans (card_gridCube_toFinset_le d K)
  · intro n₁ n₂ h
    exact e.symm.injective (Subtype.ext h)
  · intro n
    have hn : (e.symm n).1 ∈ patternSet Φ y₀ K :=
      (Set.Finite.mem_toFinset (finite_patternSet Φ y₀ K)).mp (e.symm n).2
    exact patternSet_subset_gridCube Φ y₀ K hn
  · intro t
    have ht : discretizedOrbit Φ y₀ K t ∈ S :=
      (Set.Finite.mem_toFinset (finite_patternSet Φ y₀ K)).mpr ⟨t, rfl⟩
    refine ⟨e ⟨discretizedOrbit Φ y₀ K t, ht⟩, ?_⟩
    simp [σ]
  · intro n
    have hn : (e.symm n).1 ∈ patternSet Φ y₀ K :=
      (Set.Finite.mem_toFinset (finite_patternSet Φ y₀ K)).mp (e.symm n).2
    obtain ⟨t, ht⟩ := hn
    exact ⟨t, ht.symm⟩

/-- Deterministic next-pattern transition operator on `EuclideanSpace ℝ (Fin d)`: for a pattern
`w` realized by `discretizedOrbit Φ y₀ K`, selects `discretizedOrbit Φ y₀ K (t₀ + 1)` at its
first occurrence `t₀`; leaves unrealized vectors fixed. -/
noncomputable def nextPattern {d : ℕ}
    (Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (y₀ : EuclideanSpace ℝ (Fin d)) (K : ℕ)
    (w : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  let := Classical.propDecidable
  if h : ∃ t : ℕ, discretizedOrbit Φ y₀ K t = w then
    discretizedOrbit Φ y₀ K (Nat.find h + 1)
  else w

/-- Definitional equality for `nextPattern`. -/
lemma nextPattern_def {d : ℕ}
    (Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (y₀ : EuclideanSpace ℝ (Fin d)) (K : ℕ)
    (w : EuclideanSpace ℝ (Fin d)) :
    nextPattern Φ y₀ K w =
      let := Classical.propDecidable
      if h : ∃ t : ℕ, discretizedOrbit Φ y₀ K t = w then
        discretizedOrbit Φ y₀ K (Nat.find h + 1)
      else w := by
  rfl

/-- Approximating sequence $y_K^*(t)$ defined inductively from $\bar y_K(0)$ by iterating
`nextPattern`. -/
noncomputable def approxOrbit {d : ℕ}
    (Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (y₀ : EuclideanSpace ℝ (Fin d)) (K : ℕ) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => discretizedOrbit Φ y₀ K 0
  | t + 1 => nextPattern Φ y₀ K (approxOrbit Φ y₀ K t)

/-- At time `0`, `approxOrbit` starts at `discretizedOrbit Φ y₀ K 0`. -/
@[simp]
lemma approxOrbit_zero {d : ℕ}
    (Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (y₀ : EuclideanSpace ℝ (Fin d)) (K : ℕ) :
    approxOrbit Φ y₀ K 0 = discretizedOrbit Φ y₀ K 0 := by
  rfl

/-- Step relation for `approxOrbit`. -/
@[simp]
lemma approxOrbit_succ {d : ℕ}
    (Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (y₀ : EuclideanSpace ℝ (Fin d)) (K t : ℕ) :
    approxOrbit Φ y₀ K (t + 1) = nextPattern Φ y₀ K (approxOrbit Φ y₀ K t) := by
  rfl

/-- Every point of `approxOrbit` lies in `patternSet`. -/
lemma approxOrbit_mem_patternSet {d : ℕ}
    (Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (y₀ : EuclideanSpace ℝ (Fin d)) (K t : ℕ) :
    approxOrbit Φ y₀ K t ∈ patternSet Φ y₀ K := by
  let := Classical.propDecidable
  induction t with
  | zero => exact ⟨0, rfl⟩
  | succ t ih =>
    have h : ∃ s : ℕ, discretizedOrbit Φ y₀ K s = approxOrbit Φ y₀ K t := ih
    rw [approxOrbit_succ, nextPattern, dite_eq_left h]
    exact ⟨Nat.find h + 1, rfl⟩

/-- Every point of `approxOrbit` lies in `gridCube d K`. -/
lemma approxOrbit_mem_gridCube {d : ℕ}
    (Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (y₀ : EuclideanSpace ℝ (Fin d)) (K t : ℕ) :
    approxOrbit Φ y₀ K t ∈ gridCube d K :=
  patternSet_subset_gridCube Φ y₀ K (approxOrbit_mem_patternSet Φ y₀ K t)

/-- For `K > 0`, every point of `approxOrbit` lies in `hypercube d`. -/
lemma approxOrbit_mem_hypercube {d : ℕ}
    (Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (y₀ : EuclideanSpace ℝ (Fin d)) {K : ℕ} (hK : 0 < K) (t : ℕ) :
    approxOrbit Φ y₀ K t ∈ hypercube d :=
  gridCube_subset_hypercube hK (approxOrbit_mem_gridCube Φ y₀ K t)

/-- Step-alignment lemma for `approxOrbit`: for each `t : ℕ`, there exists `t' : ℕ`
aligning `discretizedOrbit Φ y₀ K t'` with `approxOrbit Φ y₀ K t` and `discretizedOrbit Φ y₀ K
(t' + 1)` with `approxOrbit Φ y₀ K (t + 1)` together with the corresponding discretization error
bounds. -/
theorem exists_step_alignment_approxOrbit {d : ℕ}
    {Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hΦ : Set.MapsTo Φ (hypercube d) (hypercube d))
    {y₀ : EuclideanSpace ℝ (Fin d)} (hy₀ : y₀ ∈ hypercube d)
    {K : ℕ} (hK : 0 < K) (t : ℕ) :
    ∃ t' : ℕ,
      discretizedOrbit Φ y₀ K (t' + 1) = approxOrbit Φ y₀ K (t + 1) ∧
      ‖compositeOrbit Φ y₀ (t' + 1) - discretizedOrbit Φ y₀ K (t' + 1)‖ ≤
        Real.sqrt d / (K : ℝ) ∧
      compositeOrbit Φ y₀ (t' + 1) = Φ (compositeOrbit Φ y₀ t') ∧
      discretizedOrbit Φ y₀ K t' = approxOrbit Φ y₀ K t ∧
      ‖compositeOrbit Φ y₀ t' - discretizedOrbit Φ y₀ K t'‖ ≤ Real.sqrt d / (K : ℝ) := by
  let := Classical.propDecidable
  have h : ∃ s : ℕ, discretizedOrbit Φ y₀ K s = approxOrbit Φ y₀ K t :=
    approxOrbit_mem_patternSet Φ y₀ K t
  refine ⟨Nat.find h, ?_, ?_, ?_, ?_, ?_⟩
  · rw [approxOrbit_succ, nextPattern, dite_eq_left h]
  · exact norm_compositeOrbit_sub_discretizedOrbit_le hΦ hy₀ hK (Nat.find h + 1)
  · exact compositeOrbit_succ Φ y₀ (Nat.find h)
  · exact Nat.find_spec h
  · exact norm_compositeOrbit_sub_discretizedOrbit_le hΦ hy₀ hK (Nat.find h)

/-- One-step recurrence inequality comparing `approxOrbit` and `compositeOrbit`. -/
theorem norm_approxOrbit_sub_compositeOrbit_succ_le {d : ℕ}
    {Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hΦ : Set.MapsTo Φ (hypercube d) (hypercube d))
    {y₀ : EuclideanSpace ℝ (Fin d)} (hy₀ : y₀ ∈ hypercube d)
    {K : ℕ} (hK : 0 < K) {γ : ℝ} (hγ : 0 ≤ γ)
    (hLip : ∀ W ∈ hypercube d, ∀ W' ∈ hypercube d, ‖Φ W - Φ W'‖ ≤ γ * ‖W - W'‖)
    (t : ℕ) :
    ‖approxOrbit Φ y₀ K (t + 1) - compositeOrbit Φ y₀ (t + 1)‖ ≤
      γ * ‖approxOrbit Φ y₀ K t - compositeOrbit Φ y₀ t‖ +
        γ * (Real.sqrt d / (K : ℝ)) + Real.sqrt d / (K : ℝ) := by
  obtain ⟨t', hstep1, hbd1, hΦt', hstep0, hbd0⟩ :=
    exists_step_alignment_approxOrbit hΦ hy₀ hK t
  have hmem_t' : compositeOrbit Φ y₀ t' ∈ hypercube d :=
    compositeOrbit_mem_hypercube hΦ hy₀ t'
  have hmem_t : compositeOrbit Φ y₀ t ∈ hypercube d :=
    compositeOrbit_mem_hypercube hΦ hy₀ t
  have h1 : ‖approxOrbit Φ y₀ K (t + 1) - compositeOrbit Φ y₀ (t + 1)‖ ≤
      ‖compositeOrbit Φ y₀ (t' + 1) - compositeOrbit Φ y₀ (t + 1)‖ +
        Real.sqrt d / (K : ℝ) := by
    rw [← hstep1]
    have htri := norm_sub_le_norm_sub_add_norm_sub (discretizedOrbit Φ y₀ K (t' + 1))
      (compositeOrbit Φ y₀ (t' + 1)) (compositeOrbit Φ y₀ (t + 1))
    rw [norm_sub_rev (discretizedOrbit Φ y₀ K (t' + 1)) (compositeOrbit Φ y₀ (t' + 1))] at htri
    linarith
  have h2 : ‖compositeOrbit Φ y₀ (t' + 1) - compositeOrbit Φ y₀ (t + 1)‖ ≤
      γ * ‖compositeOrbit Φ y₀ t' - compositeOrbit Φ y₀ t‖ := by
    rw [hΦt', compositeOrbit_succ]
    exact hLip _ hmem_t' _ hmem_t
  have h3 : ‖compositeOrbit Φ y₀ t' - compositeOrbit Φ y₀ t‖ ≤
      ‖approxOrbit Φ y₀ K t - compositeOrbit Φ y₀ t‖ + Real.sqrt d / (K : ℝ) := by
    have htri := norm_sub_le_norm_sub_add_norm_sub (compositeOrbit Φ y₀ t')
      (discretizedOrbit Φ y₀ K t') (compositeOrbit Φ y₀ t)
    rw [hstep0] at hbd0 htri
    linarith
  have hmul : γ * ‖compositeOrbit Φ y₀ t' - compositeOrbit Φ y₀ t‖ ≤
      γ * (‖approxOrbit Φ y₀ K t - compositeOrbit Φ y₀ t‖ + Real.sqrt d / (K : ℝ)) :=
    mul_le_mul_of_nonneg_left h3 hγ
  linarith

/-! ### 4. Error bound, eventual periodicity, and trigonometric expansion -/

/-- Time-dependent constant factor
$C(t) = \frac{2(\gamma - \gamma^{-t + 1})}{\gamma - 1} + \gamma^{-t}$ in the error estimate. -/
noncomputable def errorFactor (γ : ℝ) (t : ℕ) : ℝ :=
  2 * (γ - γ ^ (-(t : ℤ) + 1)) / (γ - 1) + γ ^ (-(t : ℤ))

/-- Definitional equality for `errorFactor`. -/
lemma errorFactor_def (γ : ℝ) (t : ℕ) :
    errorFactor γ t = 2 * (γ - γ ^ (-(t : ℤ) + 1)) / (γ - 1) + γ ^ (-(t : ℤ)) := by
  rfl

/-- At `t = 0`, `errorFactor γ 0` equals `1` when `1 < γ`. -/
lemma errorFactor_zero {γ : ℝ} (hγ : 1 < γ) : errorFactor γ 0 = 1 := by
  have hsub : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ.ne'
  rw [errorFactor]
  simp only [Nat.cast_zero, neg_zero, zero_add, zpow_one, zpow_zero]
  field_simp [hsub]
  ring

/-- Polynomial identity for `errorFactor γ t * γ ^ t` when `1 < γ`. -/
lemma errorFactor_mul_pow_eq {γ : ℝ} (hγ : 1 < γ) (t : ℕ) :
    errorFactor γ t * γ ^ t = 2 * (∑ j ∈ Finset.Icc 1 t, γ ^ j) + 1 := by
  have hγ0 : γ ≠ 0 := (zero_lt_one.trans hγ).ne'
  have hsub : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ.ne'
  have hsum : (∑ j ∈ Finset.Icc 1 t, γ ^ j) * (γ - 1) = γ * (γ ^ t - 1) := by
    have hshift :
        ∑ j ∈ Finset.Icc 1 t, γ ^ j = γ * ∑ k ∈ Finset.range t, γ ^ k := by
      have himg : Finset.Icc 1 t = (Finset.range t).image (· + 1) := by
        ext j
        simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨hj1, hjt⟩
          exact ⟨j - 1, by omega, by omega⟩
        · rintro ⟨k, hkt, rfl⟩
          omega
      rw [himg, Finset.sum_image (fun a _ b _ hab ↦ by omega), Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pow_succ']
    rw [hshift, mul_assoc, geom_sum_mul]
  have hz1 : γ ^ (-(t : ℤ)) * γ ^ t = 1 := by
    rw [← zpow_natCast γ t, ← zpow_add₀ hγ0, neg_add_cancel, zpow_zero]
  have hz2 : γ ^ (-(t : ℤ) + 1) * γ ^ t = γ := by
    rw [← zpow_natCast γ t, ← zpow_add₀ hγ0]
    simp
  rw [errorFactor, add_mul, hz1]
  have hdiv :
      (2 * (γ - γ ^ (-(t : ℤ) + 1)) / (γ - 1)) * γ ^ t = 2 * ∑ j ∈ Finset.Icc 1 t, γ ^ j := by
    rw [div_mul_eq_mul_div, div_eq_iff hsub]
    calc
      2 * (γ - γ ^ (-(t : ℤ) + 1)) * γ ^ t
        = 2 * (γ * γ ^ t - γ ^ (-(t : ℤ) + 1) * γ ^ t) := by ring
      _ = 2 * (γ * γ ^ t - γ) := by rw [hz2]
      _ = 2 * (γ * (γ ^ t - 1)) := by ring
      _ = 2 * ((∑ j ∈ Finset.Icc 1 t, γ ^ j) * (γ - 1)) := by rw [hsum]
      _ = 2 * (∑ j ∈ Finset.Icc 1 t, γ ^ j) * (γ - 1) := by ring
  rw [hdiv]

/-- Recurrence identity for `errorFactor γ (t + 1) * γ ^ (t + 1)` when `1 < γ`. -/
lemma errorFactor_mul_pow_succ {γ : ℝ} (hγ : 1 < γ) (t : ℕ) :
    errorFactor γ (t + 1) * γ ^ (t + 1) = γ * (errorFactor γ t * γ ^ t) + γ + 1 := by
  rw [errorFactor_mul_pow_eq hγ (t + 1), errorFactor_mul_pow_eq hγ t]
  have hsum :
      ∑ j ∈ Finset.Icc 1 (t + 1), γ ^ j = γ + γ * ∑ j ∈ Finset.Icc 1 t, γ ^ j := by
    have hsplit : Finset.Icc 1 (t + 1) = insert 1 ((Finset.Icc 1 t).image (· + 1)) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image]
      constructor
      · rintro ⟨hj1, hjt⟩
        rcases eq_or_lt_of_le hj1 with rfl | hjgt
        · left; rfl
        · right; exact ⟨j - 1, ⟨by omega, by omega⟩, by omega⟩
      · rintro (rfl | ⟨k, ⟨hk1, hkt⟩, rfl⟩)
        · exact ⟨le_rfl, by omega⟩
        · exact ⟨by omega, by omega⟩
    have hnot : (1 : ℕ) ∉ (Finset.Icc 1 t).image (· + 1) := by
      simp only [Finset.mem_image, Finset.mem_Icc, not_exists, not_and]
      intro k hk _
      omega
    rw [hsplit, Finset.sum_insert hnot, pow_one,
      Finset.sum_image (fun a _ b _ hab ↦ by omega), Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_succ']
  rw [hsum]
  ring

/-- Uniform upper bound $C(t) < \frac{2\gamma}{\gamma - 1}$ for `1 < γ`. -/
lemma errorFactor_lt_two_mul_div {γ : ℝ} (hγ : 1 < γ) (t : ℕ) :
    errorFactor γ t < 2 * γ / (γ - 1) := by
  have hγpos : 0 < γ := zero_lt_one.trans hγ
  have hsubpos : 0 < γ - 1 := sub_pos.mpr hγ
  have hpowpos : 0 < γ ^ (-(t : ℤ)) := zpow_pos hγpos _
  have hz : γ ^ (-(t : ℤ) + 1) = γ ^ (-(t : ℤ)) * γ := by
    rw [zpow_add₀ hγpos.ne', zpow_one]
  have hdiff : 2 * γ / (γ - 1) - errorFactor γ t =
      γ ^ (-(t : ℤ)) * ((γ + 1) / (γ - 1)) := by
    rw [errorFactor, hz]
    field_simp [hsubpos.ne']
    ring
  have hpos : 0 < 2 * γ / (γ - 1) - errorFactor γ t := by
    rw [hdiff]
    exact mul_pos hpowpos (div_pos (by linarith) hsubpos)
  linarith

/-- Polynomial comparison bound $C(t)\gamma^t \le (2t + 1)\gamma^t$ for `1 < γ`. -/
lemma errorFactor_mul_pow_le_two_mul_add_one {γ : ℝ} (hγ : 1 < γ) (t : ℕ) :
    errorFactor γ t * γ ^ t ≤ (2 * (t : ℝ) + 1) * γ ^ t := by
  rw [errorFactor_mul_pow_eq hγ t]
  have hγ1 : 1 ≤ γ := hγ.le
  have hpow_le : ∀ j ∈ Finset.Icc 1 t, γ ^ j ≤ γ ^ t := fun j hj ↦
    pow_le_pow_right₀ hγ1 (Finset.mem_Icc.mp hj).2
  have hsum : ∑ j ∈ Finset.Icc 1 t, γ ^ j ≤ (t : ℝ) * γ ^ t := by
    calc
      ∑ j ∈ Finset.Icc 1 t, γ ^ j
        ≤ ∑ _j ∈ Finset.Icc 1 t, γ ^ t := Finset.sum_le_sum hpow_le
      _ = ((Finset.Icc 1 t).card : ℝ) * γ ^ t := by simp
      _ = (t : ℝ) * γ ^ t := by simp [Nat.card_Icc]
  have h1_le : 1 ≤ γ ^ t := one_le_pow₀ hγ1
  linarith

/-- Main error bound for the approximating orbit: under `1 < γ`, `0 < K`, `y₀ ∈ hypercube d`, and
the `γ`-Lipschitz condition on `Φ`, `‖approxOrbit Φ y₀ K t - compositeOrbit Φ y₀ t‖ ≤
errorFactor γ t * γ ^ t * (Real.sqrt d / K)` for all `t : ℕ`. -/
theorem norm_approxOrbit_sub_compositeOrbit_le {d : ℕ}
    {Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hΦ : Set.MapsTo Φ (hypercube d) (hypercube d))
    {y₀ : EuclideanSpace ℝ (Fin d)} (hy₀ : y₀ ∈ hypercube d)
    {γ : ℝ} (hγ : 1 < γ)
    (hLip : ∀ W ∈ hypercube d, ∀ W' ∈ hypercube d, ‖Φ W - Φ W'‖ ≤ γ * ‖W - W'‖)
    {K : ℕ} (hK : 0 < K) (t : ℕ) :
    ‖approxOrbit Φ y₀ K t - compositeOrbit Φ y₀ t‖ ≤
      errorFactor γ t * γ ^ t * (Real.sqrt d / (K : ℝ)) := by
  have hγ0 : 0 ≤ γ := (zero_lt_one.trans hγ).le
  induction t with
  | zero =>
    rw [approxOrbit_zero, errorFactor_zero hγ, pow_zero, one_mul, one_mul, norm_sub_rev]
    exact norm_compositeOrbit_sub_discretizedOrbit_le hΦ hy₀ hK 0
  | succ t ih =>
    have hrec := norm_approxOrbit_sub_compositeOrbit_succ_le hΦ hy₀ hK hγ0 hLip t
    have hstep :
        γ * ‖approxOrbit Φ y₀ K t - compositeOrbit Φ y₀ t‖ ≤
          γ * (errorFactor γ t * γ ^ t * (Real.sqrt d / (K : ℝ))) :=
      mul_le_mul_of_nonneg_left ih hγ0
    calc
      ‖approxOrbit Φ y₀ K (t + 1) - compositeOrbit Φ y₀ (t + 1)‖
        ≤ γ * ‖approxOrbit Φ y₀ K t - compositeOrbit Φ y₀ t‖ +
            γ * (Real.sqrt d / (K : ℝ)) + Real.sqrt d / (K : ℝ) := hrec
      _ ≤ γ * (errorFactor γ t * γ ^ t * (Real.sqrt d / (K : ℝ))) +
            γ * (Real.sqrt d / (K : ℝ)) + Real.sqrt d / (K : ℝ) := by linarith
      _ = (γ * (errorFactor γ t * γ ^ t) + γ + 1) * (Real.sqrt d / (K : ℝ)) := by ring
      _ = errorFactor γ (t + 1) * γ ^ (t + 1) * (Real.sqrt d / (K : ℝ)) := by
        rw [errorFactor_mul_pow_succ hγ t]

/-- Eventual periodicity of `approxOrbit`: for every `Φ`, `y₀`, and `K`, there exist
`T ≥ 1` and `L ≥ 1` such that `approxOrbit Φ y₀ K (t + L) = approxOrbit Φ y₀ K t` for all
`t ≥ T`. -/
theorem exists_periodic_approxOrbit {d : ℕ}
    (Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (y₀ : EuclideanSpace ℝ (Fin d)) (K : ℕ) :
    ∃ T L : ℕ, 1 ≤ T ∧ 1 ≤ L ∧
      ∀ t ≥ T, approxOrbit Φ y₀ K (t + L) = approxOrbit Φ y₀ K t := by
  obtain ⟨m, M, hmM, heq⟩ :=
    (finite_gridCube d K).exists_lt_map_eq_of_forall_mem
      (f := fun t : ℕ ↦ approxOrbit Φ y₀ K (t + 1))
      fun t ↦ approxOrbit_mem_gridCube Φ y₀ K (t + 1)
  refine ⟨m + 1, M - m, by omega, by omega, ?_⟩
  intro t ht
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, t = m + 1 + k := ⟨t - (m + 1), by omega⟩
  clear ht
  induction k with
  | zero =>
    have hadd : m + 1 + 0 + (M - m) = M + 1 := by omega
    rw [hadd, add_zero, heq]
  | succ k ih =>
    have hL : m + 1 + (k + 1) + (M - m) = (m + 1 + k + (M - m)) + 1 := by omega
    have hR : m + 1 + (k + 1) = (m + 1 + k) + 1 := by omega
    rw [hL, hR, approxOrbit_succ, approxOrbit_succ, ih]

/-- Discrete sine Fourier coefficient $a_m$ on the window `[T, T + L)` for a sequence `u`. -/
noncomputable def trigSinCoeff {d : ℕ}
    (u : ℕ → EuclideanSpace ℝ (Fin d)) (T L m : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (1 / (L : ℝ)) • ∑ s ∈ Finset.range L,
    Real.sin (2 * Real.pi * (m : ℝ) * ((T + s : ℕ) : ℝ) / (L : ℝ)) • u (T + s)

/-- Definitional equality for `trigSinCoeff`. -/
lemma trigSinCoeff_def {d : ℕ}
    (u : ℕ → EuclideanSpace ℝ (Fin d)) (T L m : ℕ) :
    trigSinCoeff u T L m = (1 / (L : ℝ)) • ∑ s ∈ Finset.range L,
      Real.sin (2 * Real.pi * (m : ℝ) * ((T + s : ℕ) : ℝ) / (L : ℝ)) • u (T + s) := by
  rfl

/-- Discrete cosine Fourier coefficient $b_m$ on the window `[T, T + L)` for a sequence `u`. -/
noncomputable def trigCosCoeff {d : ℕ}
    (u : ℕ → EuclideanSpace ℝ (Fin d)) (T L m : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (1 / (L : ℝ)) • ∑ s ∈ Finset.range L,
    Real.cos (2 * Real.pi * (m : ℝ) * ((T + s : ℕ) : ℝ) / (L : ℝ)) • u (T + s)

/-- Definitional equality for `trigCosCoeff`. -/
lemma trigCosCoeff_def {d : ℕ}
    (u : ℕ → EuclideanSpace ℝ (Fin d)) (T L m : ℕ) :
    trigCosCoeff u T L m = (1 / (L : ℝ)) • ∑ s ∈ Finset.range L,
      Real.cos (2 * Real.pi * (m : ℝ) * ((T + s : ℕ) : ℝ) / (L : ℝ)) • u (T + s) := by
  rfl

private lemma sum_range_cos_two_pi_mul_int_div {L : ℕ} (hL : 0 < L) (k : ℤ) :
    ∑ m ∈ Finset.range L, Real.cos (2 * Real.pi * (m : ℝ) * (k : ℝ) / (L : ℝ)) =
      if (L : ℤ) ∣ k then (L : ℝ) else 0 := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hL0 : (L : ℝ) ≠ 0 := hLpos.ne'
  split_ifs with hdiv
  · obtain ⟨q, rfl⟩ := hdiv
    have hterm : ∀ m ∈ Finset.range L,
        Real.cos (2 * Real.pi * (m : ℝ) * (((L : ℤ) * q : ℤ) : ℝ) / (L : ℝ)) = 1 := by
      intro m _
      have harg :
          2 * Real.pi * (m : ℝ) * (((L : ℤ) * q : ℤ) : ℝ) / (L : ℝ) =
            ((m : ℤ) * q : ℤ) * (2 * Real.pi) := by
        push_cast
        field_simp [hL0]
      rw [harg, Real.cos_int_mul_two_pi]
    rw [Finset.sum_congr rfl hterm]
    simp
  · let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (L : ℂ))
    have hω_ne : ω ≠ 1 := by
      intro hω1
      rw [Complex.exp_eq_one_iff] at hω1
      obtain ⟨q, hq⟩ := hω1
      have hL_c : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
      have hpi_c : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hk_eq : (k : ℂ) = (q : ℂ) * (L : ℂ) := by
        have hmul : 2 * Real.pi * Complex.I * (k : ℂ) =
            (q : ℂ) * (2 * Real.pi * Complex.I) * (L : ℂ) := by
          calc
            2 * Real.pi * Complex.I * (k : ℂ)
              = (2 * Real.pi * Complex.I * (k : ℂ) / (L : ℂ)) * (L : ℂ) :=
                (div_mul_cancel₀ _ hL_c).symm
            _ = ((q : ℂ) * (2 * Real.pi * Complex.I)) * (L : ℂ) := by rw [hq]
            _ = (q : ℂ) * (2 * Real.pi * Complex.I) * (L : ℂ) := rfl
        have hc2 : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
          mul_ne_zero (mul_ne_zero two_ne_zero hpi_c) Complex.I_ne_zero
        exact mul_left_cancel₀ hc2 (by linear_combination hmul)
      have hk_int : k = (L : ℤ) * q := by
        exact_mod_cast (by push_cast; linear_combination hk_eq : (k : ℂ) = ((L : ℤ) * q : ℤ))
      exact hdiv ⟨q, hk_int⟩
    have hω_pow : ω ^ L = 1 := by
      dsimp [ω]
      rw [← Complex.exp_nat_mul]
      have hL_c : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
      have harg : (L : ℂ) * (2 * Real.pi * Complex.I * (k : ℂ) / (L : ℂ)) =
          (k : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hL_c]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    have hgeom : ∑ m ∈ Finset.range L, ω ^ m = 0 := by
      rw [geom_sum_eq hω_ne L, hω_pow, sub_self, zero_div]
    have hre :
        (∑ m ∈ Finset.range L, ω ^ m).re =
          ∑ m ∈ Finset.range L, Real.cos (2 * Real.pi * (m : ℝ) * (k : ℝ) / (L : ℝ)) := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      dsimp [ω]
      rw [← Complex.exp_nat_mul]
      have harg :
          (m : ℂ) * (2 * Real.pi * Complex.I * (k : ℂ) / (L : ℂ)) =
            ((2 * Real.pi * (m : ℝ) * (k : ℝ) / (L : ℝ) : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [harg, Complex.exp_ofReal_mul_I_re]
    rw [← hre, hgeom, Complex.zero_re]

private lemma periodic_shift_eq_mod {α : Type*} (u : ℕ → α) {T L : ℕ}
    (hper : ∀ t ≥ T, u (t + L) = u t) {t : ℕ} (ht : T ≤ t) :
    u t = u (T + (t - T) % L) := by
  let q : ℕ := (t - T) / L
  let r : ℕ := (t - T) % L
  have hdecomp : t = T + r + q * L := by
    have hdiv : q * L + r = t - T := by
      rw [mul_comm]
      exact Nat.div_add_mod (t - T) L
    dsimp [q, r] at hdiv ⊢
    omega
  nth_rw 1 [hdecomp]
  clear hdecomp
  induction q with
  | zero => simp [r]
  | succ q ih =>
    rw [Nat.succ_mul, ← add_assoc, hper _ (by omega)]
    exact ih

/-- Discrete Fourier expansion for any sequence `u : ℕ → EuclideanSpace ℝ (Fin d)` that is
`L`-periodic for `t ≥ T` (with `0 < L`): for all `t ≥ T`, `u t` equals the finite trigonometric
sum over `m ∈ Finset.Iic (L - 1)` with coefficients `trigSinCoeff u T L m` and
`trigCosCoeff u T L m`. -/
theorem periodic_eq_trig_sum {d : ℕ} (u : ℕ → EuclideanSpace ℝ (Fin d))
    {T L : ℕ} (hL : 0 < L) (hper : ∀ t ≥ T, u (t + L) = u t) :
    ∀ t ≥ T,
      u t = ∑ m ∈ Finset.Iic (L - 1),
        (Real.sin (2 * Real.pi * (m : ℝ) * (t : ℝ) / (L : ℝ)) • trigSinCoeff u T L m +
          Real.cos (2 * Real.pi * (m : ℝ) * (t : ℝ) / (L : ℝ)) • trigCosCoeff u T L m) := by
  intro t ht
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hL0 : (L : ℝ) ≠ 0 := hLpos.ne'
  have hIic : Finset.Iic (L - 1) = Finset.range L := by
    ext m
    simp only [Finset.mem_Iic, Finset.mem_range]
    omega
  rw [hIic]
  have hcombine :
      ∑ m ∈ Finset.range L,
        (Real.sin (2 * Real.pi * (m : ℝ) * (t : ℝ) / (L : ℝ)) • trigSinCoeff u T L m +
          Real.cos (2 * Real.pi * (m : ℝ) * (t : ℝ) / (L : ℝ)) • trigCosCoeff u T L m) =
        (1 / (L : ℝ)) • ∑ s ∈ Finset.range L,
          (∑ m ∈ Finset.range L,
            Real.cos (2 * Real.pi * (m : ℝ) * (((t : ℤ) - (T + s : ℤ) : ℤ) : ℝ) / (L : ℝ))) •
            u (T + s) := by
    have hinner : ∀ m ∈ Finset.range L,
        Real.sin (2 * Real.pi * (m : ℝ) * (t : ℝ) / (L : ℝ)) • trigSinCoeff u T L m +
          Real.cos (2 * Real.pi * (m : ℝ) * (t : ℝ) / (L : ℝ)) • trigCosCoeff u T L m =
          (1 / (L : ℝ)) • ∑ s ∈ Finset.range L,
            Real.cos (2 * Real.pi * (m : ℝ) * (((t : ℤ) - (T + s : ℤ) : ℤ) : ℝ) / (L : ℝ)) •
              u (T + s) := by
      intro m _
      simp only [trigSinCoeff, trigCosCoeff, smul_smul, Finset.smul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← add_smul]
      congr 1
      have harg :
          2 * Real.pi * (m : ℝ) * (((t : ℤ) - (T + s : ℤ) : ℤ) : ℝ) / (L : ℝ) =
            2 * Real.pi * (m : ℝ) * (t : ℝ) / (L : ℝ) -
              2 * Real.pi * (m : ℝ) * ((T + s : ℕ) : ℝ) / (L : ℝ) := by
        push_cast
        ring
      rw [harg, Real.cos_sub]
      ring
    rw [Finset.sum_congr rfl hinner, ← Finset.smul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_smul]
  rw [hcombine]
  let s₀ : ℕ := (t - T) % L
  have hs₀_mem : s₀ ∈ Finset.range L := Finset.mem_range.mpr (Nat.mod_lt (t - T) hL)
  have hsingle : ∀ s ∈ Finset.range L, s ≠ s₀ →
      (∑ m ∈ Finset.range L,
        Real.cos (2 * Real.pi * (m : ℝ) * (((t : ℤ) - (T + s : ℤ) : ℤ) : ℝ) / (L : ℝ))) •
        u (T + s) = 0 := by
    intro s hs hne
    rw [sum_range_cos_two_pi_mul_int_div hL]
    have hnot : ¬ (L : ℤ) ∣ ((t : ℤ) - (T + s : ℤ)) := by
      intro hdiv
      have hs_lt : s < L := Finset.mem_range.mp hs
      have hdiff : ((t : ℤ) - (T + s : ℤ)) = ((t - T : ℕ) : ℤ) - (s : ℤ) := by omega
      rw [hdiff] at hdiv
      have hmod : ((t - T : ℕ) : ℤ) % (L : ℤ) = (s : ℤ) % (L : ℤ) :=
        Int.ModEq.eq (Int.modEq_iff_dvd.mpr hdiv).symm
      have hnat : (t - T) % L = s % L := by exact_mod_cast hmod
      rw [Nat.mod_eq_of_lt hs_lt] at hnat
      exact hne hnat.symm
    rw [ite_eq_right hnot, zero_smul]
  rw [Finset.sum_eq_single s₀ hsingle (fun h ↦ (h hs₀_mem).elim)]
  rw [sum_range_cos_two_pi_mul_int_div hL]
  have hdvd : (L : ℤ) ∣ ((t : ℤ) - (T + s₀ : ℤ)) := by
    have hdiff : ((t : ℤ) - (T + s₀ : ℤ)) = ((t - T : ℕ) : ℤ) - (s₀ : ℤ) := by omega
    rw [hdiff]
    refine Int.modEq_iff_dvd.mp ?_
    have hmod : s₀ % L = (t - T) % L := by
      dsimp [s₀]
      exact Nat.mod_mod (t - T) L
    exact_mod_cast hmod
  rw [ite_eq_left hdvd, smul_smul, one_div_mul_cancel hL0, one_smul]
  exact periodic_shift_eq_mod u hper ht

/-- For every `Φ : [-1, 1]^d → [-1, 1]^d` with Lipschitz constant `γ > 1` on `[-1, 1]^d` and
initial point `y₀ ∈ [-1, 1]^d`, the family of approximating sequences `approxOrbit Φ y₀ K` is
eventually periodic for each `K ≥ 1` (hence admits a finite trigonometric expansion for
`t ≥ T_K`) and satisfies the global error estimate
`‖approxOrbit Φ y₀ K t - compositeOrbit Φ y₀ t‖ ≤ errorFactor γ t * γ ^ t * (Real.sqrt d / K)`
with `errorFactor γ t < 2 * γ / (γ - 1)` for all `t : ℕ`. -/
theorem exists_approxOrbit_trig_expansion_and_error_bound {d : ℕ}
    {Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hΦ : Set.MapsTo Φ (hypercube d) (hypercube d))
    {y₀ : EuclideanSpace ℝ (Fin d)} (hy₀ : y₀ ∈ hypercube d)
    {γ : ℝ} (hγ : 1 < γ)
    (hLip : ∀ W ∈ hypercube d, ∀ W' ∈ hypercube d, ‖Φ W - Φ W'‖ ≤ γ * ‖W - W'‖) :
    ∃ (L T M : ℕ → ℕ) (a b : ℕ → ℕ → EuclideanSpace ℝ (Fin d)),
      (∀ t : ℕ, errorFactor γ t < 2 * γ / (γ - 1)) ∧
      ∀ K : ℕ, 1 ≤ K →
        (1 ≤ L K ∧ 1 ≤ T K) ∧
        (∀ t : ℕ, approxOrbit Φ y₀ K t ∈ hypercube d) ∧
        (∀ t ≥ T K, approxOrbit Φ y₀ K (t + L K) = approxOrbit Φ y₀ K t) ∧
        (∀ t ≥ T K,
          approxOrbit Φ y₀ K t =
            ∑ m ∈ Finset.Iic (M K),
              (Real.sin (2 * Real.pi * (m : ℝ) * (t : ℝ) / (L K : ℝ)) • a K m +
                Real.cos (2 * Real.pi * (m : ℝ) * (t : ℝ) / (L K : ℝ)) • b K m)) ∧
        (∀ t : ℕ,
          ‖approxOrbit Φ y₀ K t - compositeOrbit Φ y₀ t‖ ≤
            errorFactor γ t * γ ^ t * (Real.sqrt d / (K : ℝ))) := by
  classical
  let hper_spec := fun K : ℕ ↦ exists_periodic_approxOrbit Φ y₀ K
  let T : ℕ → ℕ := fun K ↦ (hper_spec K).choose
  let L : ℕ → ℕ := fun K ↦ (hper_spec K).choose_spec.choose
  let M : ℕ → ℕ := fun K ↦ L K - 1
  let a : ℕ → ℕ → EuclideanSpace ℝ (Fin d) :=
    fun K m ↦ trigSinCoeff (approxOrbit Φ y₀ K) (T K) (L K) m
  let b : ℕ → ℕ → EuclideanSpace ℝ (Fin d) :=
    fun K m ↦ trigCosCoeff (approxOrbit Φ y₀ K) (T K) (L K) m
  refine ⟨L, T, M, a, b, errorFactor_lt_two_mul_div hγ, ?_⟩
  intro K hK
  obtain ⟨hT1, hL1, hper⟩ := (hper_spec K).choose_spec.choose_spec
  refine ⟨⟨hL1, hT1⟩, ?_, hper, ?_, ?_⟩
  · exact approxOrbit_mem_hypercube Φ y₀ hK
  · exact periodic_eq_trig_sum (approxOrbit Φ y₀ K) hL1 hper
  · exact norm_approxOrbit_sub_compositeOrbit_le hΦ hy₀ hγ hLip hK

/-- Concrete intended-domain non-vacuity check in dimension `d = 2` with Lipschitz constant
`γ = 2 > 1`: the nonlinear map `W ↦ (sin (2 * W 0), sin (2 * W 1))` from `hypercube 2` to itself
and initial state `(1/2, -1/3)` jointly satisfy all hypotheses of
`exists_approxOrbit_trig_expansion_and_error_bound`, yielding the full periodic trigonometric
expansion and error estimate for `approxOrbit`. -/
theorem trig_expansion_nonvacuity_dim_two :
    let Φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun w ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm (fun i ↦ Real.sin (2 * w i))
    let y₀ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1 / 2, -1 / 3]
    Set.MapsTo Φ (hypercube 2) (hypercube 2) ∧
      y₀ ∈ hypercube 2 ∧
      (1 : ℝ) < 2 ∧
      (∀ W ∈ hypercube 2, ∀ W' ∈ hypercube 2, ‖Φ W - Φ W'‖ ≤ 2 * ‖W - W'‖) ∧
      ∃ (L T M : ℕ → ℕ) (a b : ℕ → ℕ → EuclideanSpace ℝ (Fin 2)),
        (∀ t : ℕ, errorFactor 2 t < 2 * (2 : ℝ) / ((2 : ℝ) - 1)) ∧
        ∀ K : ℕ, 1 ≤ K →
          (1 ≤ L K ∧ 1 ≤ T K) ∧
          (∀ t : ℕ, approxOrbit Φ y₀ K t ∈ hypercube 2) ∧
          (∀ t ≥ T K, approxOrbit Φ y₀ K (t + L K) = approxOrbit Φ y₀ K t) ∧
          (∀ t ≥ T K,
            approxOrbit Φ y₀ K t =
              ∑ m ∈ Finset.Iic (M K),
                (Real.sin (2 * Real.pi * (m : ℝ) * (t : ℝ) / (L K : ℝ)) • a K m +
                  Real.cos (2 * Real.pi * (m : ℝ) * (t : ℝ) / (L K : ℝ)) • b K m)) ∧
          (∀ t : ℕ,
            ‖approxOrbit Φ y₀ K t - compositeOrbit Φ y₀ t‖ ≤
              errorFactor 2 t * (2 : ℝ) ^ t * (Real.sqrt 2 / (K : ℝ))) := by
  intro Φ y₀
  have hΦ : Set.MapsTo Φ (hypercube 2) (hypercube 2) := by
    intro w _ i
    exact ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩
  have hy₀ : y₀ ∈ hypercube 2 := by
    intro i
    fin_cases i <;> simp [y₀] <;> norm_num
  have hγ : (1 : ℝ) < 2 := by norm_num
  have hLip : ∀ W ∈ hypercube 2, ∀ W' ∈ hypercube 2, ‖Φ W - Φ W'‖ ≤ 2 * ‖W - W'‖ := by
    intro W _ W' _
    have hnorm : ‖Φ W - Φ W'‖ ^ 2 ≤ (2 * ‖W - W'‖) ^ 2 := by
      rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hsin : |Real.sin (2 * W i) - Real.sin (2 * W' i)| ≤ 2 * |W i - W' i| := by
        calc
          |Real.sin (2 * W i) - Real.sin (2 * W' i)|
            ≤ |2 * W i - 2 * W' i| := Real.abs_sin_sub_sin_le _ _
          _ = |2 * (W i - W' i)| := by ring_nf
          _ = 2 * |W i - W' i| := by rw [abs_mul, abs_of_pos zero_lt_two]
      have hsq : |Real.sin (2 * W i) - Real.sin (2 * W' i)| ^ 2 ≤ (2 * |W i - W' i|) ^ 2 :=
        sq_le_sq' (by linarith [abs_nonneg (Real.sin (2 * W i) - Real.sin (2 * W' i))]) hsin
      calc
        ((Φ W - Φ W') i) ^ 2
          = |Real.sin (2 * W i) - Real.sin (2 * W' i)| ^ 2 := by
            simp [Φ, sq_abs]
        _ ≤ (2 * |W i - W' i|) ^ 2 := hsq
        _ = (2 : ℝ) ^ 2 * ((W - W') i) ^ 2 := by
            simp [mul_pow, sq_abs]
    exact le_of_sq_le_sq hnorm (mul_nonneg zero_le_two (norm_nonneg _))
  exact ⟨hΦ, hy₀, hγ, hLip,
    exists_approxOrbit_trig_expansion_and_error_bound hΦ hy₀ hγ hLip⟩

end Papers.arxiv_2310_00290

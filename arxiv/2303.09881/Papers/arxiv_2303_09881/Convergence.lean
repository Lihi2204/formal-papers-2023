module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timo Kreimeier, Sebastian Pokutta, Andrea
   Walther, Zev Woodstock, "On a Frank-Wolfe Approach for Abs-smooth Functions",
   arXiv:2303.09881, https://arxiv.org/abs/2303.09881. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_09881.Defs
public import PaperLib.Optimization.Nonconvex.AbsSmooth.Calculus

/-!
# Convergence Analysis for Abs-Smooth Frank-Wolfe (`arXiv:2303.09881v2`)

Formalizes the quadratic piecewise-linear approximation bound (Theorem 1.4), per-step and
telescoped generalized Frank-Wolfe gap bounds (Lemma 2.4), open-loop $O(1/\sqrt{t})$ convergence
(Theorem 2.5), fixed-horizon, monotone, and short-step variants (Remark 2.6(1)–(3)), $O(1/t)$
convergence under star-convexity, and one-step Adapted Active Signature Method (AASM) gap
convergence (Lemma 3.1).

## Main declarations

- `Papers.arxiv_2303_09881.exists_piecewiseLinear_quadratic_approx`,
  `Papers.arxiv_2303_09881.exists_quadratic_approx_on_compact_convex`:
  quadratic piecewise-linear remainder bound (Theorem 1.4).
- `Papers.arxiv_2303_09881.minGapOverHorizon`,
  `Papers.arxiv_2303_09881.HasSqrtHorizonConvergence`,
  `Papers.arxiv_2303_09881.asfw_step_gap_bounds`,
  `Papers.arxiv_2303_09881.asfw_sum_gap_bounds`:
  minimum horizon gap, $O(1/\sqrt{t})$ horizon convergence predicate, per-step, and telescoped
  ASFW gap bounds (Lemma 2.4).
- `Papers.arxiv_2303_09881.sum_one_div_sqrt_add_one_le`,
  `Papers.arxiv_2303_09881.openLoop_asfw_convergence_explicit`,
  `Papers.arxiv_2303_09881.openLoop_asfw_convergence`:
  open-loop $O(1/\sqrt{t})$ convergence (Theorem 2.5).
- `Papers.arxiv_2303_09881.fixedHorizon_asfw_convergence_explicit`,
  `Papers.arxiv_2303_09881.fixedHorizon_asfw_convergence`,
  `Papers.arxiv_2303_09881.monotone_asfw_mem`,
  `Papers.arxiv_2303_09881.monotone_asfw_antitone`,
  `Papers.arxiv_2303_09881.monotone_asfw_step_gap_bounds`,
  `Papers.arxiv_2303_09881.monotone_asfw_convergence`,
  `Papers.arxiv_2303_09881.shortStep_asfw_mem`,
  `Papers.arxiv_2303_09881.shortStep_asfw_sufficient_decrease`,
  `Papers.arxiv_2303_09881.shortStep_asfw_antitone`,
  `Papers.arxiv_2303_09881.shortStep_asfw_convergence_explicit`,
  `Papers.arxiv_2303_09881.shortStep_asfw_convergence`:
  convergence of the fixed-horizon, monotone, and short-step ASFW variants (Remark 2.6(1)–(3);
  with the short-step formula repaired by adding the minus sign as noted in
  `README.md#formalization-notes`).
- `Papers.arxiv_2303_09881.openLoop_asfw_starConvex_rate_explicit`,
  `Papers.arxiv_2303_09881.openLoop_asfw_starConvex_rate`:
  $O(1/t)$ objective convergence for $\alpha_t = 2/(t+2)$ under star-convexity.
- `Papers.arxiv_2303_09881.oneStep_aasm_absLinearize_nonpos`,
  `Papers.arxiv_2303_09881.oneStep_aasm_mem`,
  `Papers.arxiv_2303_09881.oneStep_aasm_convergence`:
  sign lemma (Lemma 3.1) and $O(1/\sqrt{t})$ surrogate gap convergence for one inner iteration
  of Algorithm 3 (AASM).

## Source correspondence

Corresponds to `arXiv:2303.09881v2`:
- Theorem 1.4: `exists_piecewiseLinear_quadratic_approx`,
  `exists_quadratic_approx_on_compact_convex`.
- Corollary 2.3 & Lemma 2.4: `minGapOverHorizon`, `HasSqrtHorizonConvergence`,
  `asfw_step_gap_bounds`, `asfw_sum_gap_bounds`.
- Theorem 2.5: `sum_one_div_sqrt_add_one_le`, `openLoop_asfw_convergence_explicit`,
  `openLoop_asfw_convergence`.
- Remark 2.6(1)–(3) & $\alpha_t = 2/(t+2)$ rate: `fixedHorizon_asfw_convergence_explicit`,
  `fixedHorizon_asfw_convergence`, `monotone_asfw_mem`, `monotone_asfw_antitone`,
  `monotone_asfw_step_gap_bounds`, `monotone_asfw_convergence`, `shortStep_asfw_mem`,
  `shortStep_asfw_sufficient_decrease`, `shortStep_asfw_antitone`,
  `shortStep_asfw_convergence_explicit`, `shortStep_asfw_convergence`,
  `openLoop_asfw_starConvex_rate_explicit`, `openLoop_asfw_starConvex_rate`.
- Lemma 3.1 & Section 3.2 convergence: `oneStep_aasm_absLinearize_nonpos`, `oneStep_aasm_mem`,
  `oneStep_aasm_convergence`.
-/

public section

open Filter Finset Metric Set Topology
open scoped BigOperators NNReal

namespace Papers.arxiv_2303_09881

open PaperLib.Optimization PaperLib.Optimization.AbsSmoothForm

/-! ### Quadratic piecewise-linear approximation (Theorem 1.4) -/

section QuadraticApprox

variable {d n s : ℕ}

/-- Quadratic approximation property of the piecewise-linear model `f(x̄) + Δf(x̄; x - x̄)` on a
subset `D` contained in a compact convex set `K` (Theorem 1.4).

Note: requires `2 ≤ d` (sharpening the paper's `d ≥ 1` remark in Definition 1.1, line 397, to
match Griewank [Gr13, Proposition 1]) because the quadratic remainder bound fails for general
`C^1` functions; see `theorem14_d_eq_1_counterexample` and `README.md#formalization-notes`. -/
theorem exists_piecewiseLinear_quadratic_approx (hd : 2 ≤ d) (R : AbsSmoothForm d n s)
    {D K : Set (EuclideanSpace ℝ (Fin n))} (hDK : D ⊆ K) (_hD : IsOpen D)
    (hK : IsCompact K) (_hKconv : Convex ℝ K) :
    ∃ γ > 0, ∀ x ∈ D, ∀ xBar ∈ D,
      |R.eval x - R.eval xBar - R.absLinearize xBar (x - xBar)| ≤ γ * ‖x - xBar‖ ^ 2 := by
  obtain ⟨γ, hγ, hbound⟩ := R.exists_quadratic_approx_on_compact hd hK
  exact ⟨γ, hγ, fun x hx xBar hxBar ↦ hbound x (hDK hx) xBar (hDK hxBar)⟩

/-- Direct specialization of the quadratic piecewise-linear approximation bound to a compact set
`C` (`2 ≤ d`; see `README.md#formalization-notes`). -/
theorem exists_quadratic_approx_on_compact_convex (hd : 2 ≤ d) (R : AbsSmoothForm d n s)
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsCompact C) :
    ∃ γ > 0, ∀ x ∈ C, ∀ xBar ∈ C,
      |R.eval x - R.eval xBar - R.absLinearize xBar (x - xBar)| ≤ γ * ‖x - xBar‖ ^ 2 :=
  R.exists_quadratic_approx_on_compact hd hC

end QuadraticApprox

/-! ### Minimum horizon gap, `O(1 / √t)` predicate, and harmonic square-root inequality -/

section HorizonDefinitions

variable {d n s : ℕ}

/-- Minimum pointwise generalized Frank-Wolfe gap `\min_{0 ≤ k < t} -Δf(x_k; α_k(v_k - x_k)) / α_k`
over iterations `0, …, t - 1` (`1 ≤ t`). -/
@[nolint defsWithUnderscore]
noncomputable def minGapOverHorizon (R : AbsSmoothForm d n s)
    (α : ℕ → ℝ) (x v : ℕ → EuclideanSpace ℝ (Fin n)) (t : ℕ) (ht : 1 ≤ t) : ℝ :=
  Finset.inf' (Finset.range t) (Finset.nonempty_range_iff.mpr (by omega))
    (fun k ↦ genFrankWolfeGapAt R (x k) (v k) (α k))

/-- Definitional unfolding lemma for `minGapOverHorizon`. -/
theorem minGapOverHorizon_def (R : AbsSmoothForm d n s)
    (α : ℕ → ℝ) (x v : ℕ → EuclideanSpace ℝ (Fin n)) (t : ℕ) (ht : 1 ≤ t) :
    minGapOverHorizon R α x v t ht =
      Finset.inf' (Finset.range t) (Finset.nonempty_range_iff.mpr (by omega))
        (fun k ↦ genFrankWolfeGapAt R (x k) (v k) (α k)) := by
  rfl

/-- Horizon-`t` (`1 ≤ t`) $\mathcal{O}(1/\sqrt{t})$ generalized Frank-Wolfe gap bound with
prefactor `C₀`:
`0 ≤ min_{0 ≤ k < t} gap_k ≤ (1/t) ∑_{k=0}^{t-1} gap_k ≤ C₀ / √t`. -/
@[nolint defsWithUnderscore]
noncomputable def HasSqrtHorizonConvergence (R : AbsSmoothForm d n s)
    (α : ℕ → ℝ) (x v : ℕ → EuclideanSpace ℝ (Fin n))
    (C₀ : ℝ) (t : ℕ) (ht : 1 ≤ t) : Prop :=
  0 ≤ minGapOverHorizon R α x v t ht ∧
    minGapOverHorizon R α x v t ht ≤
      (1 / (t : ℝ)) * ∑ k ∈ Finset.range t, genFrankWolfeGapAt R (x k) (v k) (α k) ∧
    (1 / (t : ℝ)) * ∑ k ∈ Finset.range t, genFrankWolfeGapAt R (x k) (v k) (α k) ≤
      C₀ / Real.sqrt (t : ℝ)

/-- Definitional unfolding lemma for `HasSqrtHorizonConvergence`. -/
theorem hasSqrtHorizonConvergence_def (R : AbsSmoothForm d n s)
    (α : ℕ → ℝ) (x v : ℕ → EuclideanSpace ℝ (Fin n))
    (C₀ : ℝ) (t : ℕ) (ht : 1 ≤ t) :
    HasSqrtHorizonConvergence R α x v C₀ t ht ↔
      0 ≤ minGapOverHorizon R α x v t ht ∧
        minGapOverHorizon R α x v t ht ≤
          (1 / (t : ℝ)) * ∑ k ∈ Finset.range t, genFrankWolfeGapAt R (x k) (v k) (α k) ∧
        (1 / (t : ℝ)) * ∑ k ∈ Finset.range t, genFrankWolfeGapAt R (x k) (v k) (α k) ≤
          C₀ / Real.sqrt (t : ℝ) := by
  rfl

/-- Sharp integral-test upper bound $\sum_{k=0}^{t-1} 1/\sqrt{1+k} \le 2\sqrt{t}$ for all
`t : ℕ` (used in the proof of Theorem 2.5). -/
theorem sum_one_div_sqrt_add_one_le :
    ∀ t : ℕ, ∑ k ∈ Finset.range t, (1 : ℝ) / Real.sqrt (1 + (k : ℝ)) ≤ 2 * Real.sqrt (t : ℝ)
  | 0 => by simp
  | t + 1 => by
      rw [Finset.sum_range_succ]
      have ih := sum_one_div_sqrt_add_one_le t
      set a : ℝ := Real.sqrt (t : ℝ)
      set b : ℝ := Real.sqrt (1 + (t : ℝ))
      have ha0 : 0 ≤ a := Real.sqrt_nonneg _
      have hb_pos : 0 < b := Real.sqrt_pos.mpr (by positivity)
      have ha_sq : a ^ 2 = (t : ℝ) := Real.sq_sqrt (Nat.cast_nonneg t)
      have hb_sq : b ^ 2 = 1 + (t : ℝ) := Real.sq_sqrt (by positivity)
      have hab_sq : (2 * a * b) ^ 2 ≤ (2 * (t : ℝ) + 1) ^ 2 := by
        calc
          (2 * a * b) ^ 2 = 4 * a ^ 2 * b ^ 2 := by ring
          _ = 4 * (t : ℝ) * (1 + (t : ℝ)) := by rw [ha_sq, hb_sq]
          _ ≤ (2 * (t : ℝ) + 1) ^ 2 := by nlinarith
      have hab : 2 * a * b ≤ 2 * (t : ℝ) + 1 :=
        (sq_le_sq₀ (by positivity) (by positivity)).mp hab_sq
      have hstep : 2 * a + 1 / b ≤ 2 * b := by
        calc
          2 * a + 1 / b = (2 * a * b + 1) / b := by field_simp [hb_pos.ne']
          _ ≤ (2 * (t : ℝ) + 2) / b := div_le_div_of_nonneg_right (by linarith) hb_pos.le
          _ = (2 * b ^ 2) / b := by rw [hb_sq]; ring
          _ = 2 * b := by field_simp [hb_pos.ne']
      have hcast : Real.sqrt ((t + 1 : ℕ) : ℝ) = b := by
        simp [b, add_comm]
      rw [hcast]
      linarith

end HorizonDefinitions

/-! ### Internal helpers: subproblem sign, compactness Lipschitz bound, Abel summation -/

section InternalHelpers

variable {d n s : ℕ}

/-- Corollary 2.3: if `x ∈ C` and `v` solves the ASFW subproblem at `(x, α)`, then
`Δf(x; α(v - x)) ≤ 0`. -/
private lemma absLinearize_subproblem_nonpos {R : AbsSmoothForm d n s}
    {C : Set (EuclideanSpace ℝ (Fin n))} {x v : EuclideanSpace ℝ (Fin n)} {α : ℝ}
    (hx : x ∈ C) (hsub : IsASFWSubproblemSol R C x α v) :
    R.absLinearize x (α • (v - x)) ≤ 0 := by
  have hmin := ((isASFWSubproblemSol_def R C x α v).mp hsub).2 x hx
  simpa [R.absLinearize_zero] using hmin

/-- Nonnegativity of `genFrankWolfeGapAt R x v α` when `0 < α`, `x ∈ C`, and `v` solves the ASFW
subproblem. -/
private lemma genFrankWolfeGapAt_nonneg_of_subproblem {R : AbsSmoothForm d n s}
    {C : Set (EuclideanSpace ℝ (Fin n))} {x v : EuclideanSpace ℝ (Fin n)} {α : ℝ}
    (hα : 0 < α) (hx : x ∈ C) (hsub : IsASFWSubproblemSol R C x α v) :
    0 ≤ genFrankWolfeGapAt R x v α := by
  rw [genFrankWolfeGapAt_def]
  exact div_nonneg (neg_nonneg.mpr (absLinearize_subproblem_nonpos hx hsub)) hα.le

/-- Any `AbsSmoothForm` (`1 ≤ d`) is globally Lipschitz on any compact set `C`. -/
private lemma exists_lipschitz_on_compact (hd : 1 ≤ d) (R : AbsSmoothForm d n s)
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsCompact C) :
    ∃ β > 0, ∀ u ∈ C, ∀ w ∈ C, |R.eval u - R.eval w| ≤ β * ‖u - w‖ := by
  have hloc := R.locallyLipschitz_eval hd
  have hball : ∀ x : EuclideanSpace ℝ (Fin n),
      ∃ (K : ℝ≥0) (r : ℝ), 0 < r ∧ LipschitzOnWith K R.eval (Metric.ball x r) := by
    intro x
    obtain ⟨K, U, hU, hK⟩ := hloc x
    obtain ⟨r, hr0, hrU⟩ := Metric.nhds_basis_ball.mem_iff.mp hU
    exact ⟨K, r, hr0, hK.mono hrU⟩
  choose K r hr0 hK using hball
  obtain ⟨S, hcov⟩ := hC.elim_finite_subcover
    (fun x : EuclideanSpace ℝ (Fin n) ↦ Metric.ball x (r x / 2))
    (fun _ ↦ Metric.isOpen_ball)
    (fun x _ ↦ Set.mem_iUnion_of_mem x (Metric.mem_ball_self (half_pos (hr0 x))))
  obtain ⟨M, hM⟩ := (hC.image (R.continuous_eval hd)).isBounded.subset_closedBall 0
  have hM_bound : ∀ u ∈ C, |R.eval u| ≤ |M| := fun u hu ↦ by
    have hmem : dist (R.eval u) 0 ≤ M := by
      simpa [Metric.mem_closedBall] using hM (Set.mem_image_of_mem _ hu)
    rw [Real.dist_eq, sub_zero] at hmem
    exact hmem.trans (le_abs_self M)
  let δ : ℝ := if hS : S.Nonempty then S.inf' hS (fun x ↦ r x / 2) else 1
  have hδ : 0 < δ := by
    dsimp [δ]
    split_ifs with hS
    · rw [Finset.lt_inf'_iff]
      exact fun x _ ↦ half_pos (hr0 x)
    · exact zero_lt_one
  let Kmax : ℝ := (S.sup K : ℝ≥0)
  let β : ℝ := max Kmax (2 * |M| / δ) + 1
  refine ⟨β, by positivity, fun u hu w hw ↦ ?_⟩
  by_cases hdist : dist u w < δ
  · obtain ⟨x, hxS, hux⟩ := Set.mem_iUnion₂.mp (hcov hu)
    rw [Metric.mem_ball] at hux
    have hδ_le : δ ≤ r x / 2 := by
      dsimp [δ]
      split_ifs with hS'
      · exact Finset.inf'_le (fun y ↦ r y / 2) hxS
      · exact absurd ⟨x, hxS⟩ hS'
    have hu_ball : u ∈ Metric.ball x (r x) := by
      rw [Metric.mem_ball]
      linarith [hr0 x]
    have hw_ball : w ∈ Metric.ball x (r x) := by
      rw [Metric.mem_ball]
      calc
        dist w x ≤ dist w u + dist u x := dist_triangle w u x
        _ = dist u w + dist u x := by rw [dist_comm]
        _ < δ + r x / 2 := add_lt_add hdist hux
        _ ≤ r x / 2 + r x / 2 := by linarith
        _ = r x := add_halves (r x)
    have hlip := (hK x).dist_le_mul u hu_ball w hw_ball
    rw [Real.dist_eq, dist_eq_norm] at hlip
    have hKx_le : (K x : ℝ) ≤ β := by
      have h1 : K x ≤ S.sup K := Finset.le_sup hxS
      have h2 : (K x : ℝ) ≤ Kmax := by exact_mod_cast h1
      dsimp [β]
      linarith [le_max_left Kmax (2 * |M| / δ)]
    exact hlip.trans (mul_le_mul_of_nonneg_right hKx_le (norm_nonneg _))
  · push Not at hdist
    rw [← dist_eq_norm]
    have h1 : |R.eval u - R.eval w| ≤ 2 * |M| := by
      calc
        |R.eval u - R.eval w| ≤ |R.eval u| + |R.eval w| := abs_sub _ _
        _ ≤ |M| + |M| := add_le_add (hM_bound u hu) (hM_bound w hw)
        _ = 2 * |M| := by ring
    have h2 : 2 * |M| / δ ≤ β := by
      dsimp [β]
      linarith [le_max_right Kmax (2 * |M| / δ)]
    calc
      |R.eval u - R.eval w| ≤ 2 * |M| := h1
      _ = (2 * |M| / δ) * δ := by field_simp [hδ.ne']
      _ ≤ (2 * |M| / δ) * dist u w := mul_le_mul_of_nonneg_left hdist (by positivity)
      _ ≤ β * dist u w := mul_le_mul_of_nonneg_right h2 dist_nonneg

/-- Abel summation by parts for a nonnegative bounded sequence `0 ≤ g k ≤ B` against a
nonnegative nondecreasing weight sequence `invα`. -/
private lemma abel_sum_diff_mul_le_sub (g invα : ℕ → ℝ) (B : ℝ)
    (hg0 : ∀ k : ℕ, 0 ≤ g k) (hgB : ∀ k : ℕ, g k ≤ B)
    (hinv0 : 0 ≤ invα 0) (hinv_mono : ∀ k : ℕ, invα k ≤ invα (k + 1)) :
    ∀ m : ℕ,
      ∑ k ∈ Finset.range (m + 1), (g k - g (k + 1)) * invα k ≤ B * invα m - g (m + 1) * invα m
  | 0 => by
      rw [Finset.sum_range_one]
      have h0 : g 0 * invα 0 ≤ B * invα 0 := mul_le_mul_of_nonneg_right (hgB 0) hinv0
      linarith
  | m + 1 => by
      have ih := abel_sum_diff_mul_le_sub g invα B hg0 hgB hinv0 hinv_mono m
      rw [Finset.sum_range_succ]
      have hstep_diff : 0 ≤ invα (m + 1) - invα m := sub_nonneg.mpr (hinv_mono m)
      have hgm1 : g (m + 1) * (invα (m + 1) - invα m) ≤ B * (invα (m + 1) - invα m) :=
        mul_le_mul_of_nonneg_right (hgB (m + 1)) hstep_diff
      linarith

/-- Corollary of `abel_sum_diff_mul_le_sub` dropping the nonpositive trailing term. -/
private lemma abel_sum_diff_div_le (g α : ℕ → ℝ) (B : ℝ)
    (hg0 : ∀ k : ℕ, 0 ≤ g k) (hgB : ∀ k : ℕ, g k ≤ B)
    (hα_pos : ∀ k : ℕ, 0 < α k) (hα_anti : ∀ k : ℕ, α (k + 1) ≤ α k)
    {t : ℕ} (ht : 1 ≤ t) :
    ∑ k ∈ Finset.range t, (g k - g (k + 1)) / α k ≤ B / α (t - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
  have hinv0 : 0 ≤ (1 : ℝ) / α 0 := div_nonneg zero_le_one (hα_pos 0).le
  have hinv_mono : ∀ k : ℕ, (1 : ℝ) / α k ≤ 1 / α (k + 1) := fun k ↦
    one_div_le_one_div_of_le (hα_pos (k + 1)) (hα_anti k)
  have hmain := abel_sum_diff_mul_le_sub g (fun k ↦ 1 / α k) B hg0 hgB hinv0 hinv_mono m
  have hrew : ∀ k : ℕ, (g k - g (k + 1)) / α k = (g k - g (k + 1)) * (1 / α k) := fun k ↦ by
    ring
  simp_rw [hrew]
  have hnonneg : 0 ≤ g (m + 1) * (1 / α m) :=
    mul_nonneg (hg0 (m + 1)) (div_nonneg zero_le_one (hα_pos m).le)
  rw [Nat.add_sub_cancel]
  calc
    ∑ k ∈ Finset.range (m + 1), (g k - g (k + 1)) * (1 / α k)
        ≤ B * (1 / α m) - g (m + 1) * (1 / α m) := hmain
    _ ≤ B * (1 / α m) := sub_le_self _ hnonneg
    _ = B / α m := by ring

/-- Shared `O(1 / √t)` open-loop convergence deduction from per-step gap bounds for
`α_k = 1 / √(1 + k)` and iterate feasibility `x k ∈ C`. -/
private lemma openLoop_sqrt_rate_of_step_bounds {R : AbsSmoothForm d n s}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hCne : C.Nonempty) (hCcomp : IsCompact C)
    (hRcont : ContinuousOn R.eval C)
    {D : ℝ} (hD : ∀ u ∈ C, ∀ w ∈ C, ‖u - w‖ ≤ D)
    {γ : ℝ} (hγ : 0 < γ)
    {β : ℝ} (hβ : 0 < β) (hlip : ∀ u ∈ C, ∀ w ∈ C, |R.eval u - R.eval w| ≤ β * ‖u - w‖)
    {x v : ℕ → EuclideanSpace ℝ (Fin n)} (hxC : ∀ k : ℕ, x k ∈ C)
    (hstep_gap : ∀ k : ℕ,
      let αk := 1 / Real.sqrt (1 + (k : ℝ))
      0 ≤ genFrankWolfeGapAt R (x k) (v k) αk ∧
        genFrankWolfeGapAt R (x k) (v k) αk ≤
          (R.eval (x k) - R.eval (x (k + 1))) / αk + αk * γ * D ^ 2)
    {t : ℕ} (ht : 1 ≤ t) :
    HasSqrtHorizonConvergence R (fun k ↦ 1 / Real.sqrt (1 + (k : ℝ))) x v
      (β * D + 2 * γ * D ^ 2) t ht := by
  rw [hasSqrtHorizonConvergence_def]
  let α : ℕ → ℝ := fun k ↦ 1 / Real.sqrt (1 + (k : ℝ))
  obtain ⟨xStar, hxStarC, hxStarMin⟩ := hCcomp.exists_isMinOn hCne hRcont
  let g : ℕ → ℝ := fun k ↦ R.eval (x k) - R.eval xStar
  have hg0 : ∀ k : ℕ, 0 ≤ g k := fun k ↦ sub_nonneg.mpr (hxStarMin (hxC k))
  have hgB : ∀ k : ℕ, g k ≤ β * D := fun k ↦ by
    calc
      g k ≤ |R.eval (x k) - R.eval xStar| := le_abs_self _
      _ ≤ β * ‖x k - xStar‖ := hlip (x k) (hxC k) xStar hxStarC
      _ ≤ β * D := mul_le_mul_of_nonneg_left (hD (x k) (hxC k) xStar hxStarC) hβ.le
  have hα_pos : ∀ k : ℕ, 0 < α k := fun k ↦
    div_pos zero_lt_one (Real.sqrt_pos.mpr (by positivity))
  have hα_anti : ∀ k : ℕ, α (k + 1) ≤ α k := fun k ↦ by
    dsimp [α]
    exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity))
      (Real.sqrt_le_sqrt (by push_cast; linarith))
  have habel := abel_sum_diff_div_le g α (β * D) hg0 hgB hα_pos hα_anti ht
  have hα_tm1 : (β * D) / α (t - 1) = β * D * Real.sqrt (t : ℝ) := by
    dsimp [α]
    rw [div_eq_mul_inv, one_div, inv_inv]
    congr 1
    obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
    simp [add_comm]
  have hgap_diff : ∀ k : ℕ,
      (R.eval (x k) - R.eval (x (k + 1))) / α k = (g k - g (k + 1)) / α k := fun k ↦ by
    dsimp [g]
    ring
  have hsum_α := sum_one_div_sqrt_add_one_le t
  have htot : ∑ k ∈ Finset.range t, genFrankWolfeGapAt R (x k) (v k) (α k) ≤
      (β * D + 2 * γ * D ^ 2) * Real.sqrt (t : ℝ) := by
    calc
      ∑ k ∈ Finset.range t, genFrankWolfeGapAt R (x k) (v k) (α k)
          ≤ ∑ k ∈ Finset.range t, ((R.eval (x k) - R.eval (x (k + 1))) / α k + α k * γ * D ^ 2) :=
            Finset.sum_le_sum fun k _ ↦ (hstep_gap k).2
      _ = ∑ k ∈ Finset.range t, (g k - g (k + 1)) / α k +
            γ * D ^ 2 * ∑ k ∈ Finset.range t, α k := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
            simp_rw [hgap_diff]
            congr 1
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            ring
      _ ≤ β * D * Real.sqrt (t : ℝ) + γ * D ^ 2 * (2 * Real.sqrt (t : ℝ)) := by
            refine add_le_add (habel.trans_eq hα_tm1) ?_
            exact mul_le_mul_of_nonneg_left hsum_α (mul_nonneg hγ.le (sq_nonneg D))
      _ = (β * D + 2 * γ * D ^ 2) * Real.sqrt (t : ℝ) := by ring
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt (t : ℝ) := Real.sqrt_pos.mpr ht_pos
  have hsqrt_sq : Real.sqrt (t : ℝ) * Real.sqrt (t : ℝ) = (t : ℝ) :=
    Real.mul_self_sqrt ht_pos.le
  have hmin0 : 0 ≤ minGapOverHorizon R α x v t ht := by
    rw [minGapOverHorizon_def, Finset.le_inf'_iff]
    exact fun k _ ↦ (hstep_gap k).1
  have hmin_avg : minGapOverHorizon R α x v t ht ≤ (1 / (t : ℝ)) *
      ∑ k ∈ Finset.range t, genFrankWolfeGapAt R (x k) (v k) (α k) := by
    rw [minGapOverHorizon_def, one_div, inv_mul_eq_div, le_div_iff₀ ht_pos]
    have hsum_le :
        ∑ k ∈ Finset.range t,
          Finset.inf' (Finset.range t) (Finset.nonempty_range_iff.mpr (by omega))
            (fun j ↦ genFrankWolfeGapAt R (x j) (v j) (α j)) ≤
        ∑ k ∈ Finset.range t, genFrankWolfeGapAt R (x k) (v k) (α k) :=
      Finset.sum_le_sum fun k hk ↦ Finset.inf'_le _ hk
    simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm] using hsum_le
  refine ⟨hmin0, hmin_avg, ?_⟩
  calc
    (1 / (t : ℝ)) * ∑ k ∈ Finset.range t, genFrankWolfeGapAt R (x k) (v k) (α k)
        ≤ (1 / (t : ℝ)) * ((β * D + 2 * γ * D ^ 2) * Real.sqrt (t : ℝ)) :=
          mul_le_mul_of_nonneg_left htot (by positivity)
    _ = ((β * D + 2 * γ * D ^ 2) * Real.sqrt (t : ℝ)) /
          (Real.sqrt (t : ℝ) * Real.sqrt (t : ℝ)) := by
          rw [hsqrt_sq]
          ring
    _ = (β * D + 2 * γ * D ^ 2) / Real.sqrt (t : ℝ) := by
          field_simp [hsqrt_pos.ne']

/-- Relaxing the prefactor in `HasSqrtHorizonConvergence`. -/
private lemma hasSqrtHorizonConvergence_mono {R : AbsSmoothForm d n s}
    {α : ℕ → ℝ} {x v : ℕ → EuclideanSpace ℝ (Fin n)}
    {C₁ C₂ : ℝ} (hC : C₁ ≤ C₂) {t : ℕ} (ht : 1 ≤ t)
    (h : HasSqrtHorizonConvergence R α x v C₁ t ht) :
    HasSqrtHorizonConvergence R α x v C₂ t ht := by
  rw [hasSqrtHorizonConvergence_def] at h ⊢
  have hsqrt_pos : 0 < Real.sqrt (t : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  exact ⟨h.1, h.2.1, h.2.2.trans (div_le_div_of_nonneg_right hC hsqrt_pos.le)⟩

/-- Secant inequality at `0` for convex abs-linearizations: `Δf(x; α u) ≤ α Δf(x; u)` for
`α ∈ [0, 1]`. -/
private lemma convexOn_absLinearize_smul_le (R : AbsSmoothForm d n s)
    (x : EuclideanSpace ℝ (Fin n)) (hconv : ConvexOn ℝ Set.univ (R.absLinearize x))
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (u : EuclideanSpace ℝ (Fin n)) :
    R.absLinearize x (α • u) ≤ α * R.absLinearize x u := by
  have h01 : (1 - α) • (0 : EuclideanSpace ℝ (Fin n)) + α • u = α • u := by simp
  rw [← h01]
  calc
    R.absLinearize x ((1 - α) • 0 + α • u)
        ≤ (1 - α) * R.absLinearize x 0 + α * R.absLinearize x u :=
          hconv.2 (Set.mem_univ _) (Set.mem_univ _) (sub_nonneg.mpr hα1) hα0
            (sub_add_cancel 1 α)
    _ = α * R.absLinearize x u := by simp [R.absLinearize_zero]

end InternalHelpers

/-! ### Lemma 2.4: Per-step and telescoped ASFW gap bounds -/

section StepAndSumBounds

variable {d n s : ℕ}

/-- Lemma 2.4 (per-step bound): nonnegativity and upper bound for the generalized Frank-Wolfe gap
along an ASFW sequence on a convex set `C` of diameter at most `D`. -/
theorem asfw_step_gap_bounds {R : AbsSmoothForm d n s}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hCconv : Convex ℝ C)
    {D : ℝ} (hD : ∀ u ∈ C, ∀ w ∈ C, ‖u - w‖ ≤ D)
    {γ : ℝ} (hγ : 0 < γ)
    (happrox : ∀ u ∈ C, ∀ w ∈ C,
      |R.eval u - R.eval w - R.absLinearize w (u - w)| ≤ γ * ‖u - w‖ ^ 2)
    {α : ℕ → ℝ} {x v : ℕ → EuclideanSpace ℝ (Fin n)} (hseq : IsASFWSequence R C α x v)
    (t : ℕ) :
    0 ≤ genFrankWolfeGapAt R (x t) (v t) (α t) ∧
      genFrankWolfeGapAt R (x t) (v t) (α t) ≤
        (R.eval (x t) - R.eval (x (t + 1))) / α t + α t * γ * D ^ 2 := by
  have hxt : x t ∈ C := hseq.mem_of_convex hCconv t
  have hxt1 : x (t + 1) ∈ C := hseq.mem_of_convex hCconv (t + 1)
  obtain ⟨_, hα, hsub, hstep⟩ := (isASFWSequence_def R C α x v).mp hseq
  obtain ⟨hα0, _⟩ := hα t
  have hvt : v t ∈ C := ((isASFWSubproblemSol_def R C (x t) (α t) (v t)).mp (hsub t)).1
  have hnonneg : 0 ≤ genFrankWolfeGapAt R (x t) (v t) (α t) :=
    genFrankWolfeGapAt_nonneg_of_subproblem hα0 hxt (hsub t)
  refine ⟨hnonneg, ?_⟩
  have hdiff : x (t + 1) - x t = α t • (v t - x t) := by
    rw [hstep t]
    module
  have hquad := (abs_le.mp (happrox (x (t + 1)) hxt1 (x t) hxt)).2
  rw [hdiff] at hquad
  have hnorm_le : ‖α t • (v t - x t)‖ ≤ α t * D := by
    rw [norm_smul, Real.norm_of_nonneg hα0.le]
    exact mul_le_mul_of_nonneg_left (hD (v t) hvt (x t) hxt) hα0.le
  have hsq_le : ‖α t • (v t - x t)‖ ^ 2 ≤ (α t * D) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg hα0.le ((norm_nonneg _).trans (hD (x t) hxt (x t) hxt)))).mpr hnorm_le
  have hlin : -R.absLinearize (x t) (α t • (v t - x t)) ≤
      R.eval (x t) - R.eval (x (t + 1)) + γ * (α t * D) ^ 2 := by
    have hγsq : γ * ‖α t • (v t - x t)‖ ^ 2 ≤ γ * (α t * D) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq_le hγ.le
    linarith
  rw [genFrankWolfeGapAt_def]
  calc
    -R.absLinearize (x t) (α t • (v t - x t)) / α t
        ≤ (R.eval (x t) - R.eval (x (t + 1)) + γ * (α t * D) ^ 2) / α t :=
          div_le_div_of_nonneg_right hlin hα0.le
    _ = (R.eval (x t) - R.eval (x (t + 1))) / α t + α t * γ * D ^ 2 := by
          field_simp [hα0.ne']

/-- Lemma 2.4 (summed bound): telescoped generalized Frank-Wolfe gap bound over iterations
`0, …, t - 1` (`1 ≤ t`). -/
theorem asfw_sum_gap_bounds {R : AbsSmoothForm d n s}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hCconv : Convex ℝ C)
    {D : ℝ} (hD : ∀ u ∈ C, ∀ w ∈ C, ‖u - w‖ ≤ D)
    {γ : ℝ} (hγ : 0 < γ)
    (happrox : ∀ u ∈ C, ∀ w ∈ C,
      |R.eval u - R.eval w - R.absLinearize w (u - w)| ≤ γ * ‖u - w‖ ^ 2)
    {α : ℕ → ℝ} {x v : ℕ → EuclideanSpace ℝ (Fin n)} (hseq : IsASFWSequence R C α x v)
    {t : ℕ} (ht : 1 ≤ t) :
    0 ≤ minGapOverHorizon R α x v t ht ∧
      (t : ℝ) * minGapOverHorizon R α x v t ht ≤
        ∑ k ∈ Finset.range t, genFrankWolfeGapAt R (x k) (v k) (α k) ∧
      ∑ k ∈ Finset.range t, genFrankWolfeGapAt R (x k) (v k) (α k) ≤
        ∑ k ∈ Finset.range t, (R.eval (x k) - R.eval (x (k + 1))) / α k +
          γ * D ^ 2 * ∑ k ∈ Finset.range t, α k := by
  have hstep := asfw_step_gap_bounds hCconv hD hγ happrox hseq
  refine ⟨?_, ?_, ?_⟩
  · rw [minGapOverHorizon_def, Finset.le_inf'_iff]
    exact fun k _ ↦ (hstep k).1
  · rw [minGapOverHorizon_def]
    have hsum_le :
        ∑ k ∈ Finset.range t,
          Finset.inf' (Finset.range t) (Finset.nonempty_range_iff.mpr (by omega))
            (fun j ↦ genFrankWolfeGapAt R (x j) (v j) (α j)) ≤
        ∑ k ∈ Finset.range t, genFrankWolfeGapAt R (x k) (v k) (α k) :=
      Finset.sum_le_sum fun k hk ↦ Finset.inf'_le _ hk
    simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using hsum_le
  · calc
      ∑ k ∈ Finset.range t, genFrankWolfeGapAt R (x k) (v k) (α k)
          ≤ ∑ k ∈ Finset.range t, ((R.eval (x k) - R.eval (x (k + 1))) / α k + α k * γ * D ^ 2) :=
            Finset.sum_le_sum fun k _ ↦ (hstep k).2
      _ = ∑ k ∈ Finset.range t, (R.eval (x k) - R.eval (x (k + 1))) / α k +
            γ * D ^ 2 * ∑ k ∈ Finset.range t, α k := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            ring

end StepAndSumBounds

/-! ### Theorem 2.5: Open-loop `O(1 / √t)` convergence -/

section OpenLoopConvergence

variable {d n s : ℕ}

/-- Explicit prefactor version of Theorem 2.5 for open-loop step sizes `α_k = 1 / √(1 + k)` with
quadratic approximation constant `γ` and Lipschitz constant `β` on `C`, yielding prefactor
`β * D + 2 * γ * D ^ 2`. -/
theorem openLoop_asfw_convergence_explicit {R : AbsSmoothForm d n s}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hCne : C.Nonempty) (hCcomp : IsCompact C)
    (hCconv : Convex ℝ C) (hRcont : ContinuousOn R.eval C)
    {D : ℝ} (hD : ∀ u ∈ C, ∀ w ∈ C, ‖u - w‖ ≤ D)
    {γ : ℝ} (hγ : 0 < γ)
    (happrox : ∀ u ∈ C, ∀ w ∈ C,
      |R.eval u - R.eval w - R.absLinearize w (u - w)| ≤ γ * ‖u - w‖ ^ 2)
    {β : ℝ} (hβ : 0 < β) (hlip : ∀ u ∈ C, ∀ w ∈ C, |R.eval u - R.eval w| ≤ β * ‖u - w‖)
    {x v : ℕ → EuclideanSpace ℝ (Fin n)}
    (hseq : IsASFWSequence R C (fun k ↦ 1 / Real.sqrt (1 + (k : ℝ))) x v)
    {t : ℕ} (ht : 1 ≤ t) :
    HasSqrtHorizonConvergence R (fun k ↦ 1 / Real.sqrt (1 + (k : ℝ))) x v
      (β * D + 2 * γ * D ^ 2) t ht :=
  openLoop_sqrt_rate_of_step_bounds hCne hCcomp hRcont hD hγ hβ hlip
    (hseq.mem_of_convex hCconv)
    (asfw_step_gap_bounds hCconv hD hγ happrox hseq) ht

/-- Theorem 2.5: open-loop $O(1/\sqrt{t})$ convergence of Algorithm 2 (ASFW) with
$\alpha_t = 1/\sqrt{1+t}$ for any abs-smooth function (`2 ≤ d`) on a nonempty compact convex set
`C`. Note: `2 ≤ d` is required for invoking Theorem 1.4 (`exists_quadratic_approx_on_compact`);
`openLoop_asfw_convergence_explicit` holds for arbitrary `d` given `happrox` directly (see
`README.md#formalization-notes`). -/
theorem openLoop_asfw_convergence (hd : 2 ≤ d) (R : AbsSmoothForm d n s)
    {C : Set (EuclideanSpace ℝ (Fin n))} (hCne : C.Nonempty) (hCcomp : IsCompact C)
    (hCconv : Convex ℝ C) {D : ℝ} (hD0 : 0 ≤ D) (hD : ∀ u ∈ C, ∀ w ∈ C, ‖u - w‖ ≤ D)
    {x v : ℕ → EuclideanSpace ℝ (Fin n)}
    (hseq : IsASFWSequence R C (fun k ↦ 1 / Real.sqrt (1 + (k : ℝ))) x v) :
    ∃ C₀ > 0, ∀ (t : ℕ) (ht : 1 ≤ t),
      HasSqrtHorizonConvergence R (fun k ↦ 1 / Real.sqrt (1 + (k : ℝ))) x v C₀ t ht := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨γ, hγ, happrox⟩ := R.exists_quadratic_approx_on_compact hd hCcomp
  obtain ⟨β, hβ, hlip⟩ := exists_lipschitz_on_compact hd1 R hCcomp
  have hRcont : ContinuousOn R.eval C := (R.continuous_eval hd1).continuousOn
  refine ⟨β * D + 2 * γ * D ^ 2 + 1, by positivity, fun t ht ↦ ?_⟩
  exact hasSqrtHorizonConvergence_mono (by linarith) ht
    (openLoop_asfw_convergence_explicit hCne hCcomp hCconv hRcont hD hγ happrox hβ hlip hseq ht)

end OpenLoopConvergence

/-! ### Remark 2.6(1): Fixed-horizon ASFW -/

section FixedHorizonASFW

variable {d n s : ℕ}

/-- Explicit prefactor version of Remark 2.6(1): fixed-horizon ASFW with constant
step size `α_k = 1 / √T` achieves average and minimum gap at most `(β * D + γ * D ^ 2) / √T`. -/
theorem fixedHorizon_asfw_convergence_explicit {R : AbsSmoothForm d n s}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hCne : C.Nonempty) (hCcomp : IsCompact C)
    (hCconv : Convex ℝ C) (hRcont : ContinuousOn R.eval C)
    {D : ℝ} (hD : ∀ u ∈ C, ∀ w ∈ C, ‖u - w‖ ≤ D)
    {γ : ℝ} (hγ : 0 < γ)
    (happrox : ∀ u ∈ C, ∀ w ∈ C,
      |R.eval u - R.eval w - R.absLinearize w (u - w)| ≤ γ * ‖u - w‖ ^ 2)
    {β : ℝ} (hβ : 0 < β) (hlip : ∀ u ∈ C, ∀ w ∈ C, |R.eval u - R.eval w| ≤ β * ‖u - w‖)
    {T : ℕ} (hT : 1 ≤ T) {x v : ℕ → EuclideanSpace ℝ (Fin n)}
    (hseq : IsASFWSequence R C (fun _ ↦ 1 / Real.sqrt (T : ℝ)) x v) :
    HasSqrtHorizonConvergence R (fun _ ↦ 1 / Real.sqrt (T : ℝ)) x v
      (β * D + γ * D ^ 2) T hT := by
  rw [hasSqrtHorizonConvergence_def]
  let α : ℕ → ℝ := fun _ ↦ 1 / Real.sqrt (T : ℝ)
  obtain ⟨xStar, hxStarC, hxStarMin⟩ := hCcomp.exists_isMinOn hCne hRcont
  have hxC : ∀ k : ℕ, x k ∈ C := hseq.mem_of_convex hCconv
  let g : ℕ → ℝ := fun k ↦ R.eval (x k) - R.eval xStar
  have hg0 : ∀ k : ℕ, 0 ≤ g k := fun k ↦ sub_nonneg.mpr (hxStarMin (hxC k))
  have hgB : ∀ k : ℕ, g k ≤ β * D := fun k ↦ by
    calc
      g k ≤ |R.eval (x k) - R.eval xStar| := le_abs_self _
      _ ≤ β * ‖x k - xStar‖ := hlip (x k) (hxC k) xStar hxStarC
      _ ≤ β * D := mul_le_mul_of_nonneg_left (hD (x k) (hxC k) xStar hxStarC) hβ.le
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hT_pos
  have hsqrt_sq : Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ) = (T : ℝ) :=
    Real.mul_self_sqrt hT_pos.le
  have hα_pos : ∀ k : ℕ, 0 < α k := fun _ ↦ div_pos zero_lt_one hsqrt_pos
  have habel := abel_sum_diff_div_le g α (β * D) hg0 hgB hα_pos (fun _ ↦ le_rfl) hT
  have hα_Tm1 : (β * D) / α (T - 1) = β * D * Real.sqrt (T : ℝ) := by
    dsimp [α]
    rw [div_eq_mul_inv, one_div, inv_inv]
  have hsum_bounds := asfw_sum_gap_bounds hCconv hD hγ happrox hseq hT
  have hgap_diff : ∀ k : ℕ,
      (R.eval (x k) - R.eval (x (k + 1))) / α k = (g k - g (k + 1)) / α k := fun k ↦ by
    dsimp [g]
    ring
  have hsum_α : ∑ _k ∈ Finset.range T, α _k = Real.sqrt (T : ℝ) := by
    calc
      ∑ _k ∈ Finset.range T, α _k = (T : ℝ) * (1 / Real.sqrt (T : ℝ)) := by
        simp [α]
      _ = (Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ)) * (1 / Real.sqrt (T : ℝ)) := by
        rw [hsqrt_sq]
      _ = Real.sqrt (T : ℝ) := by field_simp [hsqrt_pos.ne']
  have htot : ∑ k ∈ Finset.range T, genFrankWolfeGapAt R (x k) (v k) (α k) ≤
      (β * D + γ * D ^ 2) * Real.sqrt (T : ℝ) := by
    calc
      ∑ k ∈ Finset.range T, genFrankWolfeGapAt R (x k) (v k) (α k)
          ≤ ∑ k ∈ Finset.range T, (R.eval (x k) - R.eval (x (k + 1))) / α k +
              γ * D ^ 2 * ∑ k ∈ Finset.range T, α k := hsum_bounds.2.2
      _ = ∑ k ∈ Finset.range T, (g k - g (k + 1)) / α k +
            γ * D ^ 2 * Real.sqrt (T : ℝ) := by
            simp_rw [hgap_diff, hsum_α]
      _ ≤ β * D * Real.sqrt (T : ℝ) + γ * D ^ 2 * Real.sqrt (T : ℝ) := by
            refine add_le_add (habel.trans_eq hα_Tm1) le_rfl
      _ = (β * D + γ * D ^ 2) * Real.sqrt (T : ℝ) := by ring
  have hmin_le : (T : ℝ) * minGapOverHorizon R α x v T hT ≤
      ∑ k ∈ Finset.range T, genFrankWolfeGapAt R (x k) (v k) (α k) := hsum_bounds.2.1
  refine ⟨hsum_bounds.1, ?_, ?_⟩
  · rw [one_div (T : ℝ), inv_mul_eq_div, le_div_iff₀ hT_pos]
    linarith
  · calc
      (1 / (T : ℝ)) * ∑ k ∈ Finset.range T, genFrankWolfeGapAt R (x k) (v k) (α k)
          ≤ (1 / (T : ℝ)) * ((β * D + γ * D ^ 2) * Real.sqrt (T : ℝ)) :=
            mul_le_mul_of_nonneg_left htot (by positivity)
      _ = ((β * D + γ * D ^ 2) * Real.sqrt (T : ℝ)) /
            (Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ)) := by
            rw [hsqrt_sq]
            ring
      _ = (β * D + γ * D ^ 2) / Real.sqrt (T : ℝ) := by
            field_simp [hsqrt_pos.ne']

/-- Remark 2.6(1): fixed-horizon ASFW with step size `1 / √T` achieves $O(1/\sqrt{T})$ gap
convergence (`2 ≤ d` for Theorem 1.4; `fixedHorizon_asfw_convergence_explicit` holds for arbitrary
`d` given `happrox`; see `README.md#formalization-notes`). -/
theorem fixedHorizon_asfw_convergence (hd : 2 ≤ d) (R : AbsSmoothForm d n s)
    {C : Set (EuclideanSpace ℝ (Fin n))} (hCne : C.Nonempty) (hCcomp : IsCompact C)
    (hCconv : Convex ℝ C) {D : ℝ} (hD0 : 0 ≤ D) (hD : ∀ u ∈ C, ∀ w ∈ C, ‖u - w‖ ≤ D) :
    ∃ C₀ > 0, ∀ (T : ℕ) (hT : 1 ≤ T) (x v : ℕ → EuclideanSpace ℝ (Fin n)),
      IsASFWSequence R C (fun _ ↦ 1 / Real.sqrt (T : ℝ)) x v →
        HasSqrtHorizonConvergence R (fun _ ↦ 1 / Real.sqrt (T : ℝ)) x v C₀ T hT := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨γ, hγ, happrox⟩ := R.exists_quadratic_approx_on_compact hd hCcomp
  obtain ⟨β, hβ, hlip⟩ := exists_lipschitz_on_compact hd1 R hCcomp
  have hRcont : ContinuousOn R.eval C := (R.continuous_eval hd1).continuousOn
  refine ⟨β * D + γ * D ^ 2 + 1, by positivity, fun T hT x v hseq ↦ ?_⟩
  exact hasSqrtHorizonConvergence_mono (by linarith) hT
    (fixedHorizon_asfw_convergence_explicit hCne hCcomp hCconv hRcont hD hγ happrox hβ hlip hT hseq)

end FixedHorizonASFW

/-! ### Remark 2.6(2): Monotone ASFW -/

section MonotoneASFW

variable {d n s : ℕ}

/-- Every iterate of the monotone ASFW variant remains in `C` when `C` is convex. -/
theorem monotone_asfw_mem {R : AbsSmoothForm d n s}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hCconv : Convex ℝ C)
    {α : ℕ → ℝ} {x v : ℕ → EuclideanSpace ℝ (Fin n)}
    (hx0 : x 0 ∈ C) (hα : ∀ t : ℕ, 0 < α t ∧ α t ≤ 1)
    (hsub : ∀ t : ℕ, IsASFWSubproblemSol R C (x t) (α t) (v t))
    (hstep : ∀ t : ℕ,
      let y := (1 - α t) • x t + α t • v t
      x (t + 1) = if R.eval y < R.eval (x t) then y else x t) :
    ∀ t : ℕ, x t ∈ C
  | 0 => hx0
  | t + 1 => by
      have hxt : x t ∈ C := monotone_asfw_mem hCconv hx0 hα hsub hstep t
      have hvt : v t ∈ C := ((isASFWSubproblemSol_def R C (x t) (α t) (v t)).mp (hsub t)).1
      obtain ⟨hα0, hα1⟩ := hα t
      have hy : (1 - α t) • x t + α t • v t ∈ C :=
        hCconv hxt hvt (sub_nonneg.mpr hα1) hα0.le (sub_add_cancel 1 (α t))
      have ht := hstep t
      dsimp only at ht
      rw [ht]
      split_ifs
      · exact hy
      · exact hxt

/-- Objective values along the monotone ASFW variant are antitone (`f(x_{t+1}) ≤ f(x_t)`). -/
theorem monotone_asfw_antitone {R : AbsSmoothForm d n s}
    {α : ℕ → ℝ} {x v : ℕ → EuclideanSpace ℝ (Fin n)}
    (hstep : ∀ t : ℕ,
      let y := (1 - α t) • x t + α t • v t
      x (t + 1) = if R.eval y < R.eval (x t) then y else x t) :
    Antitone (fun t : ℕ ↦ R.eval (x t)) := by
  refine antitone_nat_of_succ_le fun t ↦ ?_
  have ht := hstep t
  dsimp only at ht
  rw [ht]
  split_ifs with hlt
  · exact hlt.le
  · exact le_rfl

/-- The per-step gap bound of Lemma 2.4 holds in both branches of the monotone ASFW update
(Remark 2.6(2)). -/
theorem monotone_asfw_step_gap_bounds {R : AbsSmoothForm d n s}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hCconv : Convex ℝ C)
    {D : ℝ} (hD0 : 0 ≤ D) (hD : ∀ u ∈ C, ∀ w ∈ C, ‖u - w‖ ≤ D)
    {γ : ℝ} (hγ : 0 < γ)
    (happrox : ∀ u ∈ C, ∀ w ∈ C,
      |R.eval u - R.eval w - R.absLinearize w (u - w)| ≤ γ * ‖u - w‖ ^ 2)
    {α : ℕ → ℝ} {x v : ℕ → EuclideanSpace ℝ (Fin n)}
    (hx0 : x 0 ∈ C) (hα : ∀ t : ℕ, 0 < α t ∧ α t ≤ 1)
    (hsub : ∀ t : ℕ, IsASFWSubproblemSol R C (x t) (α t) (v t))
    (hstep : ∀ t : ℕ,
      let y := (1 - α t) • x t + α t • v t
      x (t + 1) = if R.eval y < R.eval (x t) then y else x t)
    (t : ℕ) :
    0 ≤ genFrankWolfeGapAt R (x t) (v t) (α t) ∧
      genFrankWolfeGapAt R (x t) (v t) (α t) ≤
        (R.eval (x t) - R.eval (x (t + 1))) / α t + α t * γ * D ^ 2 := by
  have hxt : x t ∈ C := monotone_asfw_mem hCconv hx0 hα hsub hstep t
  obtain ⟨hα0, hα1⟩ := hα t
  have hvt : v t ∈ C := ((isASFWSubproblemSol_def R C (x t) (α t) (v t)).mp (hsub t)).1
  refine ⟨genFrankWolfeGapAt_nonneg_of_subproblem hα0 hxt (hsub t), ?_⟩
  let y := (1 - α t) • x t + α t • v t
  have hyC : y ∈ C := hCconv hxt hvt (sub_nonneg.mpr hα1) hα0.le (sub_add_cancel 1 (α t))
  have hdiff : y - x t = α t • (v t - x t) := by
    dsimp [y]
    module
  have hquad := (abs_le.mp (happrox y hyC (x t) hxt)).2
  rw [hdiff] at hquad
  have hnorm_le : ‖α t • (v t - x t)‖ ≤ α t * D := by
    rw [norm_smul, Real.norm_of_nonneg hα0.le]
    exact mul_le_mul_of_nonneg_left (hD (v t) hvt (x t) hxt) hα0.le
  have hsq_le : ‖α t • (v t - x t)‖ ^ 2 ≤ (α t * D) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hα0.le hD0)).mpr hnorm_le
  have hy_bound : genFrankWolfeGapAt R (x t) (v t) (α t) ≤
      (R.eval (x t) - R.eval y) / α t + α t * γ * D ^ 2 := by
    have hlin : -R.absLinearize (x t) (α t • (v t - x t)) ≤
        R.eval (x t) - R.eval y + γ * (α t * D) ^ 2 := by
      have hγsq : γ * ‖α t • (v t - x t)‖ ^ 2 ≤ γ * (α t * D) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq_le hγ.le
      linarith
    rw [genFrankWolfeGapAt_def]
    calc
      -R.absLinearize (x t) (α t • (v t - x t)) / α t
          ≤ (R.eval (x t) - R.eval y + γ * (α t * D) ^ 2) / α t :=
            div_le_div_of_nonneg_right hlin hα0.le
      _ = (R.eval (x t) - R.eval y) / α t + α t * γ * D ^ 2 := by
            field_simp [hα0.ne']
  have ht := hstep t
  dsimp only at ht
  rw [ht]
  split_ifs with hlt
  · exact hy_bound
  · push Not at hlt
    have hy_nonpos : (R.eval (x t) - R.eval y) / α t ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlt) hα0.le
    calc
      genFrankWolfeGapAt R (x t) (v t) (α t)
          ≤ (R.eval (x t) - R.eval y) / α t + α t * γ * D ^ 2 := hy_bound
      _ ≤ 0 + α t * γ * D ^ 2 := by linarith
      _ = (R.eval (x t) - R.eval (x t)) / α t + α t * γ * D ^ 2 := by simp

/-- Remark 2.6(2): monotone ASFW with open-loop step sizes `α_t = 1 / √(1 + t)`
achieves $O(1/\sqrt{t})$ generalized Frank-Wolfe gap convergence (`2 ≤ d` for Theorem 1.4;
`monotone_asfw_step_gap_bounds` holds for arbitrary `d` given `happrox`; see
`README.md#formalization-notes`). -/
theorem monotone_asfw_convergence (hd : 2 ≤ d) (R : AbsSmoothForm d n s)
    {C : Set (EuclideanSpace ℝ (Fin n))} (hCne : C.Nonempty) (hCcomp : IsCompact C)
    (hCconv : Convex ℝ C) {D : ℝ} (hD0 : 0 ≤ D) (hD : ∀ u ∈ C, ∀ w ∈ C, ‖u - w‖ ≤ D)
    {x v : ℕ → EuclideanSpace ℝ (Fin n)}
    (hx0 : x 0 ∈ C)
    (hsub : ∀ t : ℕ,
      IsASFWSubproblemSol R C (x t) (1 / Real.sqrt (1 + (t : ℝ))) (v t))
    (hstep : ∀ t : ℕ,
      let αt := 1 / Real.sqrt (1 + (t : ℝ))
      let y := (1 - αt) • x t + αt • v t
      x (t + 1) = if R.eval y < R.eval (x t) then y else x t) :
    ∃ C₀ > 0, ∀ (t : ℕ) (ht : 1 ≤ t),
      HasSqrtHorizonConvergence R (fun k ↦ 1 / Real.sqrt (1 + (k : ℝ))) x v C₀ t ht := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨γ, hγ, happrox⟩ := R.exists_quadratic_approx_on_compact hd hCcomp
  obtain ⟨β, hβ, hlip⟩ := exists_lipschitz_on_compact hd1 R hCcomp
  have hRcont : ContinuousOn R.eval C := (R.continuous_eval hd1).continuousOn
  let α : ℕ → ℝ := fun k ↦ 1 / Real.sqrt (1 + (k : ℝ))
  have hα_both : ∀ k : ℕ, 0 < α k ∧ α k ≤ 1 := fun k ↦ by
    refine ⟨div_pos zero_lt_one (Real.sqrt_pos.mpr (by positivity)), ?_⟩
    dsimp [α]
    rw [div_le_one (Real.sqrt_pos.mpr (by positivity))]
    exact Real.le_sqrt_of_sq_le (by linarith [Nat.cast_nonneg (α := ℝ) k])
  refine ⟨β * D + 2 * γ * D ^ 2 + 1, by positivity, fun t ht ↦ ?_⟩
  exact hasSqrtHorizonConvergence_mono (by linarith) ht
    (openLoop_sqrt_rate_of_step_bounds hCne hCcomp hRcont hD hγ hβ hlip
      (monotone_asfw_mem hCconv hx0 hα_both hsub hstep)
      (monotone_asfw_step_gap_bounds hCconv hD0 hD hγ happrox hx0 hα_both hsub hstep) ht)

end MonotoneASFW

/-! ### Remark 2.6(3): Short-step ASFW -/

section ShortStepASFW

variable {d n s : ℕ}

/-- Every iterate of the short-step ASFW variant remains in `C` when `C` is convex. -/
theorem shortStep_asfw_mem {R : AbsSmoothForm d n s}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hCconv : Convex ℝ C)
    {α : ℕ → ℝ} {x v : ℕ → EuclideanSpace ℝ (Fin n)}
    (hx0 : x 0 ∈ C) (hsub : ∀ t : ℕ, IsASFWSubproblemSol R C (x t) 1 (v t))
    (hα_bounds : ∀ t : ℕ, 0 ≤ α t ∧ α t ≤ 1)
    (hstep : ∀ t : ℕ, x (t + 1) = (1 - α t) • x t + α t • v t) :
    ∀ t : ℕ, x t ∈ C
  | 0 => hx0
  | t + 1 => by
      have hxt : x t ∈ C := shortStep_asfw_mem hCconv hx0 hsub hα_bounds hstep t
      have hvt : v t ∈ C := ((isASFWSubproblemSol_def R C (x t) 1 (v t)).mp (hsub t)).1
      obtain ⟨hα0, hα1⟩ := hα_bounds t
      rw [hstep t]
      exact hCconv hxt hvt (sub_nonneg.mpr hα1) hα0 (sub_add_cancel 1 (α t))

/-- Per-step sufficient decrease for the short-step ASFW variant (Remark 2.6(3), repaired
with `-Δf(x_t; v_t - x_t) / (2 γ ‖v_t - x_t‖^2)`) when `Δf(x_t; ·)` is convex. -/
theorem shortStep_asfw_sufficient_decrease {R : AbsSmoothForm d n s}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hCconv : Convex ℝ C)
    {D : ℝ} (hD0 : 0 ≤ D) (hD : ∀ u ∈ C, ∀ w ∈ C, ‖u - w‖ ≤ D)
    {γ : ℝ} (hγ : 0 < γ)
    (happrox : ∀ u ∈ C, ∀ w ∈ C,
      |R.eval u - R.eval w - R.absLinearize w (u - w)| ≤ γ * ‖u - w‖ ^ 2)
    {α : ℕ → ℝ} {x v : ℕ → EuclideanSpace ℝ (Fin n)}
    (hconv : ∀ t : ℕ, ConvexOn ℝ Set.univ (R.absLinearize (x t)))
    (hx0 : x 0 ∈ C) (hsub : ∀ t : ℕ, IsASFWSubproblemSol R C (x t) 1 (v t))
    (hα_bounds : ∀ t : ℕ, 0 ≤ α t ∧ α t ≤ 1)
    (hα_eq : ∀ t : ℕ, v t ≠ x t →
      α t = min 1 (-R.absLinearize (x t) (v t - x t) / (2 * γ * ‖v t - x t‖ ^ 2)))
    (hstep : ∀ t : ℕ, x (t + 1) = (1 - α t) • x t + α t • v t)
    (t : ℕ) :
    let gt := -R.absLinearize (x t) (v t - x t)
    0 ≤ gt ∧
      R.eval (x (t + 1)) ≤ R.eval (x t) ∧
      (0 < D → min (gt ^ 2 / (4 * γ * D ^ 2)) (gt / 2) ≤ R.eval (x t) - R.eval (x (t + 1))) := by
  intro gt
  have hgt_def : gt = -R.absLinearize (x t) (v t - x t) := rfl
  have hxt : x t ∈ C := shortStep_asfw_mem hCconv hx0 hsub hα_bounds hstep t
  have hxt1 : x (t + 1) ∈ C := shortStep_asfw_mem hCconv hx0 hsub hα_bounds hstep (t + 1)
  have hvt : v t ∈ C := ((isASFWSubproblemSol_def R C (x t) 1 (v t)).mp (hsub t)).1
  have hsub1 : R.absLinearize (x t) (v t - x t) ≤ 0 := by
    simpa only [one_smul] using absLinearize_subproblem_nonpos hxt (hsub t)
  have hgt0 : 0 ≤ gt := neg_nonneg.mpr hsub1
  refine ⟨hgt0, ?_, ?_⟩
  · by_cases hne : v t = x t
    · have hx_eq : x (t + 1) = x t := by
        rw [hstep t, hne]
        module
      rw [hx_eq]
    · obtain ⟨hα0, hα1⟩ := hα_bounds t
      have hdiff : x (t + 1) - x t = α t • (v t - x t) := by
        rw [hstep t]
        module
      have hquad := (abs_le.mp (happrox (x (t + 1)) hxt1 (x t) hxt)).2
      rw [hdiff] at hquad
      have hlin_conv := convexOn_absLinearize_smul_le R (x t) (hconv t) hα0 hα1 (v t - x t)
      have hnorm_smul : ‖α t • (v t - x t)‖ ^ 2 = α t ^ 2 * ‖v t - x t‖ ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg hα0, mul_pow]
      rw [hnorm_smul] at hquad
      have hN_pos : 0 < ‖v t - x t‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      have hden_pos : 0 < 2 * γ * ‖v t - x t‖ ^ 2 := by positivity
      have hα_formula := hα_eq t hne
      have hquad2 : R.eval (x (t + 1)) - R.eval (x t) ≤
          -α t * gt + γ * ‖v t - x t‖ ^ 2 * α t ^ 2 := by
        rw [hgt_def]
        linarith
      rcases le_total (-R.absLinearize (x t) (v t - x t) / (2 * γ * ‖v t - x t‖ ^ 2)) 1 with
        hle1 | hgt1
      · have hαv : α t = gt / (2 * γ * ‖v t - x t‖ ^ 2) := by
          rw [hα_formula, min_eq_right hle1]
        have hdrop : -α t * gt + γ * ‖v t - x t‖ ^ 2 * α t ^ 2 =
            -(gt ^ 2 / (4 * γ * ‖v t - x t‖ ^ 2)) := by
          rw [hαv]
          field_simp [hden_pos.ne']
          ring
        have hnonpos : -(gt ^ 2 / (4 * γ * ‖v t - x t‖ ^ 2)) ≤ 0 :=
          neg_nonpos.mpr (div_nonneg (sq_nonneg _) (by positivity))
        linarith
      · have hαv : α t = 1 := by
          rw [hα_formula, min_eq_left hgt1]
        have hgt_large : 2 * γ * ‖v t - x t‖ ^ 2 ≤ gt := by
          rw [one_le_div hden_pos] at hgt1
          exact hgt1
        have hdrop : -α t * gt + γ * ‖v t - x t‖ ^ 2 * α t ^ 2 ≤ -(gt / 2) := by
          rw [hαv]
          linarith
        linarith
  · intro hD_pos
    by_cases hne : v t = x t
    · have hgt_zero : gt = 0 := by
        rw [hgt_def]
        simp [hne, R.absLinearize_zero]
      have hx_eq : x (t + 1) = x t := by
        rw [hstep t, hne]
        module
      rw [hx_eq, sub_self, hgt_zero]
      simp
    · obtain ⟨hα0, hα1⟩ := hα_bounds t
      have hdiff : x (t + 1) - x t = α t • (v t - x t) := by
        rw [hstep t]
        module
      have hquad := (abs_le.mp (happrox (x (t + 1)) hxt1 (x t) hxt)).2
      rw [hdiff] at hquad
      have hlin_conv := convexOn_absLinearize_smul_le R (x t) (hconv t) hα0 hα1 (v t - x t)
      have hnorm_smul : ‖α t • (v t - x t)‖ ^ 2 = α t ^ 2 * ‖v t - x t‖ ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg hα0, mul_pow]
      rw [hnorm_smul] at hquad
      have hN_pos : 0 < ‖v t - x t‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      have hN_le : ‖v t - x t‖ ≤ D := hD (v t) hvt (x t) hxt
      have hNsq_le : ‖v t - x t‖ ^ 2 ≤ D ^ 2 := (sq_le_sq₀ hN_pos.le hD0).mpr hN_le
      have hden_pos : 0 < 2 * γ * ‖v t - x t‖ ^ 2 := by positivity
      have hα_formula := hα_eq t hne
      have hquad2 : R.eval (x (t + 1)) - R.eval (x t) ≤
          -α t * gt + γ * ‖v t - x t‖ ^ 2 * α t ^ 2 := by
        rw [hgt_def]
        linarith
      rcases le_total (-R.absLinearize (x t) (v t - x t) / (2 * γ * ‖v t - x t‖ ^ 2)) 1 with
        hle1 | hgt1
      · have hαv : α t = gt / (2 * γ * ‖v t - x t‖ ^ 2) := by
          rw [hα_formula, min_eq_right hle1]
        have hdrop : -α t * gt + γ * ‖v t - x t‖ ^ 2 * α t ^ 2 =
            -(gt ^ 2 / (4 * γ * ‖v t - x t‖ ^ 2)) := by
          rw [hαv]
          field_simp [hden_pos.ne']
          ring
        have hquad_D : gt ^ 2 / (4 * γ * D ^ 2) ≤ gt ^ 2 / (4 * γ * ‖v t - x t‖ ^ 2) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
            (mul_le_mul_of_nonneg_left hNsq_le (by positivity))
        calc
          min (gt ^ 2 / (4 * γ * D ^ 2)) (gt / 2)
              ≤ gt ^ 2 / (4 * γ * D ^ 2) := min_le_left _ _
          _ ≤ gt ^ 2 / (4 * γ * ‖v t - x t‖ ^ 2) := hquad_D
          _ ≤ R.eval (x t) - R.eval (x (t + 1)) := by linarith
      · have hαv : α t = 1 := by
          rw [hα_formula, min_eq_left hgt1]
        have hgt_large : 2 * γ * ‖v t - x t‖ ^ 2 ≤ gt := by
          rw [one_le_div hden_pos] at hgt1
          exact hgt1
        have hdrop : -α t * gt + γ * ‖v t - x t‖ ^ 2 * α t ^ 2 ≤ -(gt / 2) := by
          rw [hαv]
          linarith
        calc
          min (gt ^ 2 / (4 * γ * D ^ 2)) (gt / 2)
              ≤ gt / 2 := min_le_right _ _
          _ ≤ R.eval (x t) - R.eval (x (t + 1)) := by linarith

/-- Objective values along the short-step ASFW variant are antitone (Remark 2.6(3)). -/
theorem shortStep_asfw_antitone {R : AbsSmoothForm d n s}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hCconv : Convex ℝ C)
    {D : ℝ} (hD0 : 0 ≤ D) (hD : ∀ u ∈ C, ∀ w ∈ C, ‖u - w‖ ≤ D)
    {γ : ℝ} (hγ : 0 < γ)
    (happrox : ∀ u ∈ C, ∀ w ∈ C,
      |R.eval u - R.eval w - R.absLinearize w (u - w)| ≤ γ * ‖u - w‖ ^ 2)
    {α : ℕ → ℝ} {x v : ℕ → EuclideanSpace ℝ (Fin n)}
    (hconv : ∀ t : ℕ, ConvexOn ℝ Set.univ (R.absLinearize (x t)))
    (hx0 : x 0 ∈ C) (hsub : ∀ t : ℕ, IsASFWSubproblemSol R C (x t) 1 (v t))
    (hα_bounds : ∀ t : ℕ, 0 ≤ α t ∧ α t ≤ 1)
    (hα_eq : ∀ t : ℕ, v t ≠ x t →
      α t = min 1 (-R.absLinearize (x t) (v t - x t) / (2 * γ * ‖v t - x t‖ ^ 2)))
    (hstep : ∀ t : ℕ, x (t + 1) = (1 - α t) • x t + α t • v t) :
    Antitone (fun t : ℕ ↦ R.eval (x t)) :=
  antitone_nat_of_succ_le fun t ↦
    (shortStep_asfw_sufficient_decrease hCconv hD0 hD hγ happrox hconv hx0 hsub hα_bounds hα_eq
      hstep t).2.1

/-- Explicit prefactor $O(1/\sqrt{t})$ gap convergence for short-step ASFW (Remark 2.6(3)). -/
theorem shortStep_asfw_convergence_explicit {R : AbsSmoothForm d n s}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hCne : C.Nonempty) (hCcomp : IsCompact C)
    (hCconv : Convex ℝ C) (hRcont : ContinuousOn R.eval C)
    {D : ℝ} (hD0 : 0 ≤ D) (hD : ∀ u ∈ C, ∀ w ∈ C, ‖u - w‖ ≤ D)
    {γ : ℝ} (hγ : 0 < γ)
    (happrox : ∀ u ∈ C, ∀ w ∈ C,
      |R.eval u - R.eval w - R.absLinearize w (u - w)| ≤ γ * ‖u - w‖ ^ 2)
    {α : ℕ → ℝ} {x v : ℕ → EuclideanSpace ℝ (Fin n)}
    (hconv : ∀ t : ℕ, ConvexOn ℝ Set.univ (R.absLinearize (x t)))
    (hx0 : x 0 ∈ C) (hsub : ∀ t : ℕ, IsASFWSubproblemSol R C (x t) 1 (v t))
    (hα_bounds : ∀ t : ℕ, 0 ≤ α t ∧ α t ≤ 1)
    (hα_eq : ∀ t : ℕ, v t ≠ x t →
      α t = min 1 (-R.absLinearize (x t) (v t - x t) / (2 * γ * ‖v t - x t‖ ^ 2)))
    (hstep : ∀ t : ℕ, x (t + 1) = (1 - α t) • x t + α t • v t) :
    ∃ xStar ∈ C, IsMinOn R.eval C xStar ∧
      ∀ (t : ℕ) (ht : 1 ≤ t),
        let Δ₀ := R.eval (x 0) - R.eval xStar
        0 ≤ minGapOverHorizon R (fun _ ↦ 1) x v t ht ∧
          minGapOverHorizon R (fun _ ↦ 1) x v t ht ≤
            max (2 * D * Real.sqrt (γ * Δ₀)) (2 * Δ₀) / Real.sqrt (t : ℝ) := by
  obtain ⟨xStar, hxStarC, hxStarMin⟩ := hCcomp.exists_isMinOn hCne hRcont
  refine ⟨xStar, hxStarC, hxStarMin, fun t ht ↦ ?_⟩
  intro Δ₀
  have hxC : ∀ k : ℕ, x k ∈ C := shortStep_asfw_mem hCconv hx0 hsub hα_bounds hstep
  have hdec := shortStep_asfw_sufficient_decrease hCconv hD0 hD hγ happrox hconv hx0 hsub hα_bounds
    hα_eq hstep
  have hgap_eq : ∀ k : ℕ, genFrankWolfeGapAt R (x k) (v k) 1 =
      -R.absLinearize (x k) (v k - x k) := fun k ↦ by
    simp [genFrankWolfeGapAt_def]
  have hmin0 : 0 ≤ minGapOverHorizon R (fun _ ↦ 1) x v t ht := by
    rw [minGapOverHorizon_def, Finset.le_inf'_iff]
    exact fun k _ ↦ (hgap_eq k).symm ▸ (hdec k).1
  refine ⟨hmin0, ?_⟩
  have hΔ₀ : 0 ≤ Δ₀ := sub_nonneg.mpr (hxStarMin hx0)
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt (t : ℝ) := Real.sqrt_pos.mpr ht_pos
  have hsqrt_le : Real.sqrt (t : ℝ) ≤ (t : ℝ) := by
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    nlinarith [Real.mul_self_sqrt ht_pos.le]
  rcases eq_or_lt_of_le hD0 with rfl | hD_pos
  · have h0_eq : v 0 = x 0 := by
      rw [← sub_eq_zero, ← norm_eq_zero]
      exact le_antisymm (hD (v 0) ((isASFWSubproblemSol_def R C (x 0) 1 (v 0)).mp (hsub 0)).1
        (x 0) hx0) (norm_nonneg _)
    have hmin_le0 : minGapOverHorizon R (fun _ ↦ 1) x v t ht ≤ 0 := by
      rw [minGapOverHorizon_def]
      have hmem0 : 0 ∈ Finset.range t := Finset.mem_range.mpr (by omega)
      calc
        Finset.inf' (Finset.range t) (Finset.nonempty_range_iff.mpr (by omega))
            (fun k ↦ genFrankWolfeGapAt R (x k) (v k) 1)
            ≤ genFrankWolfeGapAt R (x 0) (v 0) 1 := Finset.inf'_le _ hmem0
        _ = 0 := by simp [h0_eq]
    exact hmin_le0.trans (div_nonneg (le_max_of_le_right (by positivity)) hsqrt_pos.le)
  · have hterm_le : ∀ k ∈ Finset.range t,
        min (minGapOverHorizon R (fun _ ↦ 1) x v t ht ^ 2 / (4 * γ * D ^ 2))
            (minGapOverHorizon R (fun _ ↦ 1) x v t ht / 2) ≤
          R.eval (x k) - R.eval (x (k + 1)) := by
      intro k hk
      have hmk : minGapOverHorizon R (fun _ ↦ 1) x v t ht ≤ -R.absLinearize (x k) (v k - x k) := by
        rw [minGapOverHorizon_def, ← hgap_eq k]
        exact Finset.inf'_le _ hk
      have hmono_min :
          min (minGapOverHorizon R (fun _ ↦ 1) x v t ht ^ 2 / (4 * γ * D ^ 2))
            (minGapOverHorizon R (fun _ ↦ 1) x v t ht / 2) ≤
          min ((-R.absLinearize (x k) (v k - x k)) ^ 2 / (4 * γ * D ^ 2))
            ((-R.absLinearize (x k) (v k - x k)) / 2) := by
        refine min_le_min ?_ (by linarith)
        exact div_le_div_of_nonneg_right
          ((sq_le_sq₀ hmin0 ((hdec k).1)).mpr hmk) (by positivity)
      exact hmono_min.trans ((hdec k).2.2 hD_pos)
    have htele : ∑ k ∈ Finset.range t, (R.eval (x k) - R.eval (x (k + 1))) =
        R.eval (x 0) - R.eval (x t) :=
      Finset.sum_range_sub' (fun k ↦ R.eval (x k)) t
    have hsum_bound :
        (t : ℝ) * min (minGapOverHorizon R (fun _ ↦ 1) x v t ht ^ 2 / (4 * γ * D ^ 2))
          (minGapOverHorizon R (fun _ ↦ 1) x v t ht / 2) ≤ Δ₀ := by
      have hsum := Finset.sum_le_sum hterm_le
      rw [htele, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
      have hxt_min : R.eval xStar ≤ R.eval (x t) := hxStarMin (hxC t)
      dsimp [Δ₀]
      linarith
    rcases le_total (minGapOverHorizon R (fun _ ↦ 1) x v t ht ^ 2 / (4 * γ * D ^ 2))
        (minGapOverHorizon R (fun _ ↦ 1) x v t ht / 2) with hquad_min | hlin_min
    · rw [min_eq_left hquad_min] at hsum_bound
      have hsq_bound : minGapOverHorizon R (fun _ ↦ 1) x v t ht ^ 2 ≤
          (2 * D * Real.sqrt (γ * Δ₀) / Real.sqrt (t : ℝ)) ^ 2 := by
        have h1 : (t : ℝ) * minGapOverHorizon R (fun _ ↦ 1) x v t ht ^ 2 ≤ 4 * γ * D ^ 2 * Δ₀ := by
          have h4γD : (0 : ℝ) < 4 * γ * D ^ 2 := by positivity
          have hmul := mul_le_mul_of_nonneg_left hsum_bound h4γD.le
          have hcancel :
              4 * γ * D ^ 2 * ((t : ℝ) * (minGapOverHorizon R (fun _ ↦ 1) x v t ht ^ 2 /
                (4 * γ * D ^ 2))) =
              (t : ℝ) * minGapOverHorizon R (fun _ ↦ 1) x v t ht ^ 2 := by
            field_simp [h4γD.ne']
          linarith
        have hrhs : (2 * D * Real.sqrt (γ * Δ₀) / Real.sqrt (t : ℝ)) ^ 2 =
            4 * γ * D ^ 2 * Δ₀ / (t : ℝ) := by
          rw [div_pow, Real.sq_sqrt ht_pos.le]
          have hsq2 : Real.sqrt (γ * Δ₀) ^ 2 = γ * Δ₀ := Real.sq_sqrt (by positivity)
          calc
            (2 * D * Real.sqrt (γ * Δ₀)) ^ 2 / (t : ℝ)
                = 4 * D ^ 2 * Real.sqrt (γ * Δ₀) ^ 2 / (t : ℝ) := by ring
            _ = 4 * γ * D ^ 2 * Δ₀ / (t : ℝ) := by rw [hsq2]; ring
        rw [hrhs, le_div_iff₀ ht_pos]
        linarith
      have h1 := (sq_le_sq₀ hmin0 (by positivity)).mp hsq_bound
      exact h1.trans (div_le_div_of_nonneg_right (le_max_left _ _) hsqrt_pos.le)
    · rw [min_eq_right hlin_min] at hsum_bound
      have hlin_bound : minGapOverHorizon R (fun _ ↦ 1) x v t ht ≤ 2 * Δ₀ / Real.sqrt (t : ℝ) := by
        have h1 : minGapOverHorizon R (fun _ ↦ 1) x v t ht ≤ 2 * Δ₀ / (t : ℝ) := by
          rw [le_div_iff₀ ht_pos]
          linarith
        calc
          minGapOverHorizon R (fun _ ↦ 1) x v t ht ≤ 2 * Δ₀ / (t : ℝ) := h1
          _ ≤ 2 * Δ₀ / Real.sqrt (t : ℝ) :=
            div_le_div_of_nonneg_left (mul_nonneg zero_le_two hΔ₀) hsqrt_pos hsqrt_le
      exact hlin_bound.trans (div_le_div_of_nonneg_right (le_max_right _ _) hsqrt_pos.le)

/-- Remark 2.6(3): short-step ASFW under convex abs-linearizations (`1 ≤ d`, given quadratic
remainder bound `happrox`) achieves $O(1/\sqrt{t})$ generalized Frank-Wolfe gap convergence. -/
theorem shortStep_asfw_convergence (hd : 1 ≤ d) (R : AbsSmoothForm d n s)
    {C : Set (EuclideanSpace ℝ (Fin n))} (hCne : C.Nonempty) (hCcomp : IsCompact C)
    (hCconv : Convex ℝ C) {D : ℝ} (hD0 : 0 ≤ D) (hD : ∀ u ∈ C, ∀ w ∈ C, ‖u - w‖ ≤ D)
    {γ : ℝ} (hγ : 0 < γ)
    (happrox : ∀ u ∈ C, ∀ w ∈ C,
      |R.eval u - R.eval w - R.absLinearize w (u - w)| ≤ γ * ‖u - w‖ ^ 2)
    {α : ℕ → ℝ} {x v : ℕ → EuclideanSpace ℝ (Fin n)}
    (hconv : ∀ t : ℕ, ConvexOn ℝ Set.univ (R.absLinearize (x t)))
    (hx0 : x 0 ∈ C) (hsub : ∀ t : ℕ, IsASFWSubproblemSol R C (x t) 1 (v t))
    (hα_bounds : ∀ t : ℕ, 0 ≤ α t ∧ α t ≤ 1)
    (hα_eq : ∀ t : ℕ, v t ≠ x t →
      α t = min 1 (-R.absLinearize (x t) (v t - x t) / (2 * γ * ‖v t - x t‖ ^ 2)))
    (hstep : ∀ t : ℕ, x (t + 1) = (1 - α t) • x t + α t • v t) :
    ∃ C₀ > 0, ∀ (t : ℕ) (ht : 1 ≤ t),
      0 ≤ minGapOverHorizon R (fun _ ↦ 1) x v t ht ∧
        minGapOverHorizon R (fun _ ↦ 1) x v t ht ≤ C₀ / Real.sqrt (t : ℝ) := by
  have hRcont : ContinuousOn R.eval C := (R.continuous_eval hd).continuousOn
  obtain ⟨xStar, _, _, hbound⟩ := shortStep_asfw_convergence_explicit hCne hCcomp hCconv hRcont
    hD0 hD hγ happrox hconv hx0 hsub hα_bounds hα_eq hstep
  let Δ₀ := R.eval (x 0) - R.eval xStar
  refine ⟨max (2 * D * Real.sqrt (γ * Δ₀)) (2 * Δ₀) + 1, by positivity, fun t ht ↦ ?_⟩
  obtain ⟨h0, h1⟩ := hbound t ht
  have hsqrt_pos : 0 < Real.sqrt (t : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  refine ⟨h0, h1.trans ?_⟩
  exact div_le_div_of_nonneg_right (by linarith) hsqrt_pos.le

end ShortStepASFW

/-! ### `O(1 / t)` objective convergence under `α_t = 2 / (t + 2)` and star-convexity -/

section StarConvexRate

variable {d n s : ℕ}

/-- Explicit $\mathcal{O}(1/t)$ objective gap bound
`R.eval (x t) - R.eval xStar ≤ 4 γ D^2 / (t + 2)` for `t ≥ 1` under open-loop step sizes
`α_t = 2 / (t + 2)`, convex abs-linearizations, and the star-convexity inequality
`Δf(x_t; x_* - x_t) ≤ f(x_*) - f(x_t)` (Section 2.3, lines 952–956).

Note: `hconv : ∀ t, ConvexOn ℝ Set.univ (R.absLinearize (x t))` is required alongside `hstar`
because Algorithm 2 minimizes the scaled subproblem `Δf(x_t; α_t (v - x_t))`; without convexity
(or subhomogeneity) of `Δf(x_t; ·)`, the $\mathcal{O}(1/t)$ bound fails even for 1D $C^\infty$
abs-smooth objectives (see `starConvex_rate_without_convex_absLinearize_counterexample` and
`README.md#formalization-notes`). -/
theorem openLoop_asfw_starConvex_rate_explicit {R : AbsSmoothForm d n s}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hCconv : Convex ℝ C)
    {D : ℝ} (hD0 : 0 ≤ D) (hD : ∀ u ∈ C, ∀ w ∈ C, ‖u - w‖ ≤ D)
    {γ : ℝ} (hγ : 0 < γ)
    (happrox : ∀ u ∈ C, ∀ w ∈ C,
      |R.eval u - R.eval w - R.absLinearize w (u - w)| ≤ γ * ‖u - w‖ ^ 2)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ C)
    {x v : ℕ → EuclideanSpace ℝ (Fin n)}
    (hconv : ∀ t : ℕ, ConvexOn ℝ Set.univ (R.absLinearize (x t)))
    (hstar : ∀ t : ℕ, R.absLinearize (x t) (xStar - x t) ≤ R.eval xStar - R.eval (x t))
    (hseq : IsASFWSequence R C (fun k ↦ 2 / ((k : ℝ) + 2)) x v) :
    ∀ t : ℕ, 1 ≤ t → R.eval (x t) - R.eval xStar ≤ 4 * γ * D ^ 2 / ((t : ℝ) + 2) := by
  have hxC : ∀ t : ℕ, x t ∈ C := hseq.mem_of_convex hCconv
  obtain ⟨_, hα, hsub, hstep⟩ :=
    (isASFWSequence_def R C (fun k ↦ 2 / ((k : ℝ) + 2)) x v).mp hseq
  have hrec : ∀ t : ℕ,
      R.eval (x (t + 1)) - R.eval xStar ≤
        (1 - 2 / ((t : ℝ) + 2)) * (R.eval (x t) - R.eval xStar) +
          γ * (2 / ((t : ℝ) + 2) * D) ^ 2 := by
    intro t
    obtain ⟨hα0, hα1⟩ := hα t
    have hdiff : x (t + 1) - x t = (2 / ((t : ℝ) + 2)) • (v t - x t) := by
      rw [hstep t]
      module
    have hquad := (abs_le.mp (happrox (x (t + 1)) (hxC (t + 1)) (x t) (hxC t))).2
    rw [hdiff] at hquad
    have hvt : v t ∈ C :=
      ((isASFWSubproblemSol_def R C (x t) (2 / ((t : ℝ) + 2)) (v t)).mp (hsub t)).1
    have hnorm_le : ‖(2 / ((t : ℝ) + 2)) • (v t - x t)‖ ≤ (2 / ((t : ℝ) + 2)) * D := by
      rw [norm_smul, Real.norm_of_nonneg hα0.le]
      exact mul_le_mul_of_nonneg_left (hD (v t) hvt (x t) (hxC t)) hα0.le
    have hsq_le : ‖(2 / ((t : ℝ) + 2)) • (v t - x t)‖ ^ 2 ≤ ((2 / ((t : ℝ) + 2)) * D) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hα0.le hD0)).mpr hnorm_le
    have hsub_min := ((isASFWSubproblemSol_def R C (x t) (2 / ((t : ℝ) + 2)) (v t)).mp
      (hsub t)).2 xStar hxStar
    have hlin_conv := convexOn_absLinearize_smul_le R (x t) (hconv t) hα0.le hα1
      (xStar - x t)
    have hstar_mul : (2 / ((t : ℝ) + 2)) * R.absLinearize (x t) (xStar - x t) ≤
        (2 / ((t : ℝ) + 2)) * (R.eval xStar - R.eval (x t)) :=
      mul_le_mul_of_nonneg_left (hstar t) hα0.le
    have hγsq : γ * ‖(2 / ((t : ℝ) + 2)) • (v t - x t)‖ ^ 2 ≤
        γ * ((2 / ((t : ℝ) + 2)) * D) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq_le hγ.le
    linarith
  intro t ht
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
  induction m with
  | zero =>
      have h0 := hrec 0
      norm_num at h0 ⊢
      linarith [mul_nonneg hγ.le (sq_nonneg D)]
  | succ m ih =>
      have hih := ih (by omega)
      have hm := hrec (m + 1)
      let s : ℝ := ((m + 1 : ℕ) : ℝ)
      have hs0 : 0 ≤ s := Nat.cast_nonneg _
      have hs2_pos : 0 < s + 2 := by linarith
      have hs3_pos : 0 < s + 3 := by linarith
      have h1m : 1 - 2 / (s + 2) = s / (s + 2) := by
        field_simp [hs2_pos.ne']
        ring
      have h1m_nonneg : 0 ≤ 1 - 2 / (s + 2) := by
        rw [h1m]
        positivity
      have hmul_ih : (1 - 2 / (s + 2)) * (R.eval (x (m + 1)) - R.eval xStar) ≤
          (1 - 2 / (s + 2)) * (4 * γ * D ^ 2 / (s + 2)) :=
        mul_le_mul_of_nonneg_left hih h1m_nonneg
      have hstep_le : R.eval (x (m + 2)) - R.eval xStar ≤
          4 * γ * D ^ 2 * (s + 1) / (s + 2) ^ 2 := by
        calc
          R.eval (x (m + 2)) - R.eval xStar
              ≤ (1 - 2 / (s + 2)) * (R.eval (x (m + 1)) - R.eval xStar) +
                  γ * (2 / (s + 2) * D) ^ 2 := by simpa [s] using hm
          _ ≤ (1 - 2 / (s + 2)) * (4 * γ * D ^ 2 / (s + 2)) +
                γ * (2 / (s + 2) * D) ^ 2 := by linarith
          _ = 4 * γ * D ^ 2 * (s + 1) / (s + 2) ^ 2 := by
              rw [h1m]
              field_simp [hs2_pos.ne']
              ring
      have hfrac : (s + 1) / (s + 2) ^ 2 ≤ 1 / (s + 3) := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hs2_pos) hs3_pos]
        nlinarith
      have hcast : ((m + 1 + 1 : ℕ) : ℝ) + 2 = s + 3 := by
        dsimp [s]
        push_cast
        ring
      rw [hcast]
      calc
        R.eval (x (m + 2)) - R.eval xStar
            ≤ 4 * γ * D ^ 2 * ((s + 1) / (s + 2) ^ 2) := by
              simpa [mul_div_assoc] using hstep_le
        _ ≤ 4 * γ * D ^ 2 * (1 / (s + 3)) :=
              mul_le_mul_of_nonneg_left hfrac (by positivity)
        _ = 4 * γ * D ^ 2 / (s + 3) := by ring

/-- $\mathcal{O}(1/t)$ objective gap convergence for `α_t = 2 / (t + 2)` under convex
abs-linearizations and the star-convexity inequality (Section 2.3, lines 952–956).

Note: requires `2 ≤ d` for Theorem 1.4 (`exists_quadratic_approx_on_compact`) and `hconv` for
subhomogeneity of the scaled subproblem (see `theorem14_d_eq_1_counterexample`,
`starConvex_rate_without_convex_absLinearize_counterexample`, and
`README.md#formalization-notes`). -/
theorem openLoop_asfw_starConvex_rate (hd : 2 ≤ d) (R : AbsSmoothForm d n s)
    {C : Set (EuclideanSpace ℝ (Fin n))} (hCcomp : IsCompact C) (hCconv : Convex ℝ C)
    {D : ℝ} (hD0 : 0 ≤ D) (hD : ∀ u ∈ C, ∀ w ∈ C, ‖u - w‖ ≤ D)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ C)
    {x v : ℕ → EuclideanSpace ℝ (Fin n)}
    (hconv : ∀ t : ℕ, ConvexOn ℝ Set.univ (R.absLinearize (x t)))
    (hstar : ∀ t : ℕ, R.absLinearize (x t) (xStar - x t) ≤ R.eval xStar - R.eval (x t))
    (hseq : IsASFWSequence R C (fun k ↦ 2 / ((k : ℝ) + 2)) x v) :
    ∃ C₀ > 0, ∀ t : ℕ, 1 ≤ t → R.eval (x t) - R.eval xStar ≤ C₀ / ((t : ℝ) + 2) := by
  obtain ⟨γ, hγ, happrox⟩ := R.exists_quadratic_approx_on_compact hd hCcomp
  refine ⟨4 * γ * D ^ 2 + 1, by positivity, fun t ht ↦ ?_⟩
  have h1 := openLoop_asfw_starConvex_rate_explicit hCconv hD0 hD hγ happrox hxStar hconv hstar
    hseq t ht
  exact h1.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))

end StarConvexRate

/-! ### Lemma 3.1 and one-step AASM surrogate gap convergence -/

section OneStepAASMConvergence

variable {d n s : ℕ}

/-- Lemma 3.1 (Section 3.2): after one iteration of Algorithm 3 (AASM) from `xBar ∈ C`, the
re-centered abs-linearization satisfies `Δf(xBar; α(v₁ - xBar)) ≤ 0`. -/
theorem oneStep_aasm_absLinearize_nonpos {R : AbsSmoothForm d n s}
    {C : Set (EuclideanSpace ℝ (Fin n))} {xBar v₁ : EuclideanSpace ℝ (Fin n)}
    (hxBar : xBar ∈ C) (α : ℝ) (haasm : IsOneStepAASMSol R C xBar α v₁) :
    R.absLinearize xBar (α • (v₁ - xBar)) ≤ 0 := by
  have hmin := ((isOneStepAASMSol_def R C xBar α v₁).mp haasm).2 xBar
    (mem_initial_aasm_slice_self R hxBar α)
  simpa [R.absLinearize_zero] using hmin

/-- Every iterate generated using one step of AASM remains in `C` when `C` is convex. -/
theorem oneStep_aasm_mem {R : AbsSmoothForm d n s}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hCconv : Convex ℝ C)
    {α : ℕ → ℝ} {x v : ℕ → EuclideanSpace ℝ (Fin n)}
    (hx0 : x 0 ∈ C) (hα : ∀ t : ℕ, 0 < α t ∧ α t ≤ 1)
    (haasm : ∀ t : ℕ, IsOneStepAASMSol R C (x t) (α t) (v t))
    (hstep : ∀ t : ℕ, x (t + 1) = (1 - α t) • x t + α t • v t) :
    ∀ t : ℕ, x t ∈ C
  | 0 => hx0
  | t + 1 => by
      have hxt : x t ∈ C := oneStep_aasm_mem hCconv hx0 hα haasm hstep t
      have hvt : v t ∈ C := ((isOneStepAASMSol_def R C (x t) (α t) (v t)).mp (haasm t)).1.2
      obtain ⟨hα0, hα1⟩ := hα t
      rw [hstep t]
      exact hCconv hxt hvt (sub_nonneg.mpr hα1) hα0.le (sub_add_cancel 1 (α t))

/-- Section 3.2: replacing the exact global subproblem solve in Algorithm 2 (ASFW) with a single
iteration of Algorithm 3 (AASM) with `α_t = 1 / √(1 + t)` still guarantees $O(1/\sqrt{t})$
convergence to zero of the surrogate quantity `-Δf(x_t; α_t(v_t - x_t)) / α_t` (`2 ≤ d` for
Theorem 1.4; see `README.md#formalization-notes`). -/
theorem oneStep_aasm_convergence (hd : 2 ≤ d) (R : AbsSmoothForm d n s)
    {C : Set (EuclideanSpace ℝ (Fin n))} (hCne : C.Nonempty) (hCcomp : IsCompact C)
    (hCconv : Convex ℝ C) {D : ℝ} (hD0 : 0 ≤ D) (hD : ∀ u ∈ C, ∀ w ∈ C, ‖u - w‖ ≤ D)
    {x v : ℕ → EuclideanSpace ℝ (Fin n)}
    (hx0 : x 0 ∈ C)
    (haasm : ∀ t : ℕ,
      IsOneStepAASMSol R C (x t) (1 / Real.sqrt (1 + (t : ℝ))) (v t))
    (hstep : ∀ t : ℕ,
      let αt := 1 / Real.sqrt (1 + (t : ℝ))
      x (t + 1) = (1 - αt) • x t + αt • v t) :
    ∃ C₀ > 0, ∀ (t : ℕ) (ht : 1 ≤ t),
      HasSqrtHorizonConvergence R (fun k ↦ 1 / Real.sqrt (1 + (k : ℝ))) x v C₀ t ht := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨γ, hγ, happrox⟩ := R.exists_quadratic_approx_on_compact hd hCcomp
  obtain ⟨β, hβ, hlip⟩ := exists_lipschitz_on_compact hd1 R hCcomp
  have hRcont : ContinuousOn R.eval C := (R.continuous_eval hd1).continuousOn
  let α : ℕ → ℝ := fun k ↦ 1 / Real.sqrt (1 + (k : ℝ))
  have hα_pos : ∀ k : ℕ, 0 < α k := fun k ↦
    div_pos zero_lt_one (Real.sqrt_pos.mpr (by positivity))
  have hα_both : ∀ k : ℕ, 0 < α k ∧ α k ≤ 1 := fun k ↦ by
    refine ⟨hα_pos k, ?_⟩
    dsimp [α]
    rw [div_le_one (Real.sqrt_pos.mpr (by positivity))]
    exact Real.le_sqrt_of_sq_le (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hxC : ∀ k : ℕ, x k ∈ C := oneStep_aasm_mem hCconv hx0 hα_both haasm hstep
  have hstep_gap : ∀ k : ℕ,
      let αk := 1 / Real.sqrt (1 + (k : ℝ))
      0 ≤ genFrankWolfeGapAt R (x k) (v k) αk ∧
        genFrankWolfeGapAt R (x k) (v k) αk ≤
          (R.eval (x k) - R.eval (x (k + 1))) / αk + αk * γ * D ^ 2 := by
    intro k αk
    have hnonpos := oneStep_aasm_absLinearize_nonpos (hxC k) αk (haasm k)
    refine ⟨?_, ?_⟩
    · rw [genFrankWolfeGapAt_def]
      exact div_nonneg (neg_nonneg.mpr hnonpos) (hα_pos k).le
    · have hvk : v k ∈ C := ((isOneStepAASMSol_def R C (x k) αk (v k)).mp (haasm k)).1.2
      have hdiff : x (k + 1) - x k = αk • (v k - x k) := by
        rw [hstep k]
        module
      have hquad := (abs_le.mp (happrox (x (k + 1)) (hxC (k + 1)) (x k) (hxC k))).2
      rw [hdiff] at hquad
      have hnorm_le : ‖αk • (v k - x k)‖ ≤ αk * D := by
        rw [norm_smul, Real.norm_of_nonneg (hα_pos k).le]
        exact mul_le_mul_of_nonneg_left (hD (v k) hvk (x k) (hxC k)) (hα_pos k).le
      have hsq_le : ‖αk • (v k - x k)‖ ^ 2 ≤ (αk * D) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (hα_pos k).le hD0)).mpr hnorm_le
      have hlin : -R.absLinearize (x k) (αk • (v k - x k)) ≤
          R.eval (x k) - R.eval (x (k + 1)) + γ * (αk * D) ^ 2 := by
        have hγsq : γ * ‖αk • (v k - x k)‖ ^ 2 ≤ γ * (αk * D) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq_le hγ.le
        linarith
      rw [genFrankWolfeGapAt_def]
      calc
        -R.absLinearize (x k) (αk • (v k - x k)) / αk
            ≤ (R.eval (x k) - R.eval (x (k + 1)) + γ * (αk * D) ^ 2) / αk :=
              div_le_div_of_nonneg_right hlin (hα_pos k).le
        _ = (R.eval (x k) - R.eval (x (k + 1))) / αk + αk * γ * D ^ 2 := by
              field_simp [(hα_pos k).ne']
  refine ⟨β * D + 2 * γ * D ^ 2 + 1, by positivity, fun t ht ↦ ?_⟩
  exact hasSqrtHorizonConvergence_mono (by linarith) ht
    (openLoop_sqrt_rate_of_step_bounds hCne hCcomp hRcont hD hγ hβ hlip hxC hstep_gap ht)

end OneStepAASMConvergence

end Papers.arxiv_2303_09881

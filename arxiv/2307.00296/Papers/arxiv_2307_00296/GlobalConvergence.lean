module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yongcun Song, Xiaoming Yuan, Hangrui Yue,
"Accelerated primal-dual methods with enlarged step sizes and operator learning for nonsmooth
optimal control problems", arXiv:2307.00296 (v2), https://arxiv.org/abs/2307.00296v2.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2307_00296.LyapunovEstimates

/-!
# Global Strong Convergence of Linearized ADMM and Primal-Dual Iterations

Telescoping Lyapunov summability, asymptotic regularity, iterate boundedness, and global strong
convergence of both the linearized ADMM sequence (`ladmmIter`) and the Chambolle–Pock primal-dual
sequence (`pdIter`) under the enlarged step-size condition $r s \|S\|^2 < \frac{4 + 2\alpha r}{3}$
(and its reciprocal-norm form $r s < \frac{4 + 2\alpha r}{3} \cdot \frac{1}{\|S\|^2}$), proved
under standard Lean axioms:

- **Energy properties, telescoping, and asymptotic regularity**: `ladmmStepEnergy_nonneg`,
  `ladmmEnergy_nonneg`, `ladmmEnergy_antitone`, `ladmmEnergy_le_one`,
  `ladmmLyapunovDelta_mul_sum_sq_le`, `summable_ladmmIter_diff_norm_sq`,
  `ladmmIter_u_diff_norm_tendsto_zero`, `ladmmIter_lam_diff_norm_tendsto_zero`,
  `isBounded_range_ladmmIter_u`, and `isBounded_range_ladmmIter_lam`.
- **Linearized ADMM global strong convergence**: `ladmmIter_lam_sub_lamStar_eq`,
  `exists_not_ladmmIter_lam_sub_lamStar_norm_eq_literal`, `ladmmIter_tendsto_strong`,
  `ladmmIter_tendsto_strong_div`, and `existsUnique_saddle_and_ladmmIter_tendsto`.
- **Primal-dual global strong convergence**: `pdIter_tendsto_strong`,
  `pdIter_tendsto_strong_div`, and `existsUnique_pdSaddle_and_pdIter_tendsto`.

## Main declarations

- `Papers.arxiv_2307_00296.ladmmEnergy_nonneg`,
  `Papers.arxiv_2307_00296.ladmmEnergy_antitone`,
  `Papers.arxiv_2307_00296.ladmmLyapunovDelta_mul_sum_sq_le`,
  `Papers.arxiv_2307_00296.summable_ladmmIter_diff_norm_sq`,
  `Papers.arxiv_2307_00296.ladmmIter_u_diff_norm_tendsto_zero`,
  `Papers.arxiv_2307_00296.ladmmIter_lam_diff_norm_tendsto_zero`,
  `Papers.arxiv_2307_00296.isBounded_range_ladmmIter_u`,
  `Papers.arxiv_2307_00296.isBounded_range_ladmmIter_lam`.
- `Papers.arxiv_2307_00296.ladmmIter_lam_sub_lamStar_eq`,
  `Papers.arxiv_2307_00296.ladmmIter_tendsto_strong`,
  `Papers.arxiv_2307_00296.ladmmIter_tendsto_strong_div`,
  `Papers.arxiv_2307_00296.existsUnique_saddle_and_ladmmIter_tendsto`.
- `Papers.arxiv_2307_00296.pdIter_tendsto_strong`,
  `Papers.arxiv_2307_00296.pdIter_tendsto_strong_div`,
  `Papers.arxiv_2307_00296.existsUnique_pdSaddle_and_pdIter_tendsto`.

## Source correspondence

Anchored to `PDOL_final_1.tex` (`arXiv:2307.00296v2`, lines
590–635): global strong convergence theorem and proof under `\label{o_con_bound}` via
`\label{MainRes}`, and `\label{opt}`.

## Formalization Notes

- In `arXiv:2307.00296v2` (`PDOL_final_1.tex`, line 630), subtracting $\lambda^\star = y^\star -
  y_d$ from the $y$-subproblem identity $\lambda^k = -s S u^k + y^{k+1} - y_d + s y^{k+1}$ (line
  626) yields $\lambda^k - \lambda^\star = -s(S u^k - y^{k+1}) + (y^{k+1} - y^\star)$
  (`ladmmIter_lam_sub_lamStar_eq`). Line 630 misprints $y^k$ for $y^{k+1}$ inside $-s(S u^k -
  y^k)$, which fails at $k = 0$ when $y^0 \ne y^1$
  (`exists_not_ladmmIter_lam_sub_lamStar_norm_eq_literal`), though the theorem conclusion holds
  verbatim because both $S u^k - y^{k+1} \to 0$ and $y^{k+1} - y^\star \to 0$.
-/

public section

namespace Papers.arxiv_2307_00296

open Filter Set Topology
open scoped NNReal InnerProductSpace

/-! ### Telescoping Bounds, Summability, Asymptotic Regularity, and Boundedness -/

section AsymptoticRegularity

variable {U Y : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] (S : U →L[ℝ] Y) (y_d : Y)

omit y_d in
/-- Nonnegativity of the single-step energy `ladmmStepEnergy` under
$r s \|S\|^2 \le \frac{4 + 2\alpha r}{3}$. -/
theorem ladmmStepEnergy_nonneg {α r s : ℝ} (hα : 0 ≤ α) (hr : 0 < r) (hs : 0 < s)
    (hrs : r * s * ‖S‖ ^ 2 ≤ (4 + 2 * α * r) / 3) (uStar : U) (lamStar : Y)
    (uPrev uCur : U) (lamCur : Y) :
    0 ≤ ladmmStepEnergy S α r s uStar lamStar uPrev uCur lamCur := by
  rw [ladmmStepEnergy_def]
  have h1 : 0 ≤ (1 / r + α) * ‖uCur - uStar‖ ^ 2 := by positivity
  have h2 : 0 ≤ (1 / s) * ‖lamCur - lamStar‖ ^ 2 := by positivity
  have h3 : 0 ≤ (1 / 2) * ladmmMetricSq S α r s (uCur - uPrev) :=
    mul_nonneg (by norm_num) (ladmmMetricSq_nonneg S hα hr hs.le hrs (uCur - uPrev))
  have h4 : 0 ≤ (1 / 8) * ladmmSigma α r s * ‖S (uCur - uPrev)‖ ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) (ladmmSigma_pos hα hr hs).le) (sq_nonneg _)
  linarith

/-- Nonnegativity of the Lyapunov energy sequence $E_k \ge 0$ for all $k \in \mathbb{N}$ under
$r s \|S\|^2 \le \frac{4 + 2\alpha r}{3}$. -/
theorem ladmmEnergy_nonneg {α : ℝ} (hα : 0 ≤ α) (θ : U → EReal) {r s : ℝ} (hr : 0 < r)
    (hs : 0 < s) (hrs : r * s * ‖S‖ ^ 2 ≤ (4 + 2 * α * r) / 3) (u0 : U) (y0 lam0 : Y)
    (uStar : U) (lamStar : Y) (k : ℕ) :
    0 ≤ ladmmEnergy S y_d α θ r s u0 y0 lam0 uStar lamStar k := by
  cases k with
  | zero => rw [ladmmEnergy_zero]; positivity
  | succ n =>
    rw [ladmmEnergy_succ]
    exact ladmmStepEnergy_nonneg S hα hr hs hrs uStar lamStar _ _ _

/-- Nonnegativity of `ladmmDissipation` for $\delta \ge 0$. -/
theorem ladmmDissipation_nonneg (α : ℝ) (θ : U → EReal) (r s : ℝ) (u0 : U) (y0 lam0 : Y)
    {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ) :
    0 ≤ ladmmDissipation S y_d α θ r s u0 y0 lam0 δ k := by
  rw [ladmmDissipation_def]; positivity

/-- Stepwise monotonicity $E_{k+1} \le E_k$ for all $k \ge 1$ under the enlarged step-size
condition. -/
theorem ladmmEnergy_antitone {α : ℝ} (hα : 0 < α) {θ : U → EReal}
    (hθ_prop : VariationalAnalysis.IsProperPotential θ)
    (hθ_conv : Convex ℝ {p : U × ℝ | θ p.1 ≤ p.2}) (hθ_lsc : LowerSemicontinuous θ)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hrs : r * s * ‖S‖ ^ 2 < (4 + 2 * α * r) / 3)
    (u0 : U) (y0 lam0 : Y) {uStar : U} {yStar lamStar : Y}
    (hsad : IsControlSaddlePoint S y_d α θ uStar yStar lamStar) {k : ℕ} (hk : 1 ≤ k) :
    ladmmEnergy S y_d α θ r s u0 y0 lam0 uStar lamStar (k + 1) ≤
      ladmmEnergy S y_d α θ r s u0 y0 lam0 uStar lamStar k := by
  have hdec := ladmmEnergy_succ_le S y_d hα hθ_prop hθ_conv hθ_lsc hr hs hrs u0 y0 lam0 hsad hk
  have hdiss := ladmmDissipation_nonneg S y_d α θ r s u0 y0 lam0
    (ladmmLyapunovDelta_mem_Ioo S hα hr hs hrs).1.le k
  linarith

/-- Uniform upper bound $E_k \le E_1$ for all $k \ge 1$. -/
theorem ladmmEnergy_le_one {α : ℝ} (hα : 0 < α) {θ : U → EReal}
    (hθ_prop : VariationalAnalysis.IsProperPotential θ)
    (hθ_conv : Convex ℝ {p : U × ℝ | θ p.1 ≤ p.2}) (hθ_lsc : LowerSemicontinuous θ)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hrs : r * s * ‖S‖ ^ 2 < (4 + 2 * α * r) / 3)
    (u0 : U) (y0 lam0 : Y) {uStar : U} {yStar lamStar : Y}
    (hsad : IsControlSaddlePoint S y_d α θ uStar yStar lamStar) {k : ℕ} (hk : 1 ≤ k) :
    ladmmEnergy S y_d α θ r s u0 y0 lam0 uStar lamStar k ≤
      ladmmEnergy S y_d α θ r s u0 y0 lam0 uStar lamStar 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction m with
  | zero => simp
  | succ m ihm =>
    rw [show 1 + (m + 1) = (1 + m) + 1 by omega]
    exact (ladmmEnergy_antitone S y_d hα hθ_prop hθ_conv hθ_lsc hr hs hrs u0 y0 lam0 hsad
      (by omega)).trans (ihm (by omega))

/-- Finite-horizon telescoping bound $\delta \sum_{k=1}^N (\|u^{k+1} - u^k\|^2 +
\|\lambda^{k+1} - \lambda^k\|^2) \le E_1$ for every $N \in \mathbb{N}$. -/
theorem ladmmLyapunovDelta_mul_sum_sq_le {α : ℝ} (hα : 0 < α) {θ : U → EReal}
    (hθ_prop : VariationalAnalysis.IsProperPotential θ)
    (hθ_conv : Convex ℝ {p : U × ℝ | θ p.1 ≤ p.2}) (hθ_lsc : LowerSemicontinuous θ)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hrs : r * s * ‖S‖ ^ 2 < (4 + 2 * α * r) / 3)
    (u0 : U) (y0 lam0 : Y) {uStar : U} {yStar lamStar : Y}
    (hsad : IsControlSaddlePoint S y_d α θ uStar yStar lamStar) (N : ℕ) :
    let ad := ladmmIter S y_d α θ r s u0 y0 lam0
    ladmmLyapunovDelta S α r s *
        ∑ k ∈ Finset.Icc 1 N, (‖(ad (k + 1)).1 - (ad k).1‖ ^ 2 +
          ‖(ad (k + 1)).2.2 - (ad k).2.2‖ ^ 2) ≤
      ladmmEnergy S y_d α θ r s u0 y0 lam0 uStar lamStar 1 := by
  intro ad
  set δ := ladmmLyapunovDelta S α r s
  set E := ladmmEnergy S y_d α θ r s u0 y0 lam0 uStar lamStar
  set V := ladmmDissipation S y_d α θ r s u0 y0 lam0 δ
  have htel : ∀ n : ℕ, E (n + 1) + ∑ k ∈ Finset.Icc 1 n, V k ≤ E 1 := by
    intro n; induction n with
    | zero => simp
    | succ n ihn =>
      have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext m; simp; omega
      have hmem : n + 1 ∉ Finset.Icc 1 n := by simp
      have hstep : E (n + 2) ≤ E (n + 1) - V (n + 1) :=
        ladmmEnergy_succ_le S y_d hα hθ_prop hθ_conv hθ_lsc hr hs hrs u0 y0 lam0 hsad (by omega)
      rw [hIcc, Finset.sum_insert hmem]
      linarith
  have hEN_nonneg : 0 ≤ E (N + 1) :=
    ladmmEnergy_nonneg S y_d hα.le θ hr hs hrs.le u0 y0 lam0 uStar lamStar (N + 1)
  have hsum_eq : δ * ∑ k ∈ Finset.Icc 1 N, (‖(ad (k + 1)).1 - (ad k).1‖ ^ 2 +
        ‖(ad (k + 1)).2.2 - (ad k).2.2‖ ^ 2) = ∑ k ∈ Finset.Icc 1 N, V k := by
    rw [Finset.mul_sum]; simp only [V, ladmmDissipation_apply, ad]
  linarith [htel N]

/-- Summability of the squared step-difference sequence
$k \mapsto \|u^{k+1} - u^k\|^2 + \|\lambda^{k+1} - \lambda^k\|^2$. -/
theorem summable_ladmmIter_diff_norm_sq {α : ℝ} (hα : 0 < α) {θ : U → EReal}
    (hθ_prop : VariationalAnalysis.IsProperPotential θ)
    (hθ_conv : Convex ℝ {p : U × ℝ | θ p.1 ≤ p.2}) (hθ_lsc : LowerSemicontinuous θ)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hrs : r * s * ‖S‖ ^ 2 < (4 + 2 * α * r) / 3)
    (u0 : U) (y0 lam0 : Y) {uStar : U} {yStar lamStar : Y}
    (hsad : IsControlSaddlePoint S y_d α θ uStar yStar lamStar) :
    let ad := ladmmIter S y_d α θ r s u0 y0 lam0
    Summable (fun k : ℕ ↦
      ‖(ad (k + 1)).1 - (ad k).1‖ ^ 2 + ‖(ad (k + 1)).2.2 - (ad k).2.2‖ ^ 2) := by
  intro ad
  set f : ℕ → ℝ := fun k ↦ ‖(ad (k + 1)).1 - (ad k).1‖ ^ 2 + ‖(ad (k + 1)).2.2 - (ad k).2.2‖ ^ 2
  set δ := ladmmLyapunovDelta S α r s
  have hδ_pos : 0 < δ := (ladmmLyapunovDelta_mem_Ioo S hα hr hs hrs).1
  set E1 := ladmmEnergy S y_d α θ r s u0 y0 lam0 uStar lamStar 1
  have hE1_nonneg : 0 ≤ E1 :=
    ladmmEnergy_nonneg S y_d hα.le θ hr hs hrs.le u0 y0 lam0 uStar lamStar 1
  refine summable_of_sum_range_le (fun k ↦ by dsimp only [f]; positivity) (c := f 0 + E1 / δ)
    fun n ↦ ?_
  cases n with
  | zero =>
    have hf0 : 0 ≤ f 0 := by dsimp only [f]; positivity
    have hq : 0 ≤ E1 / δ := div_nonneg hE1_nonneg hδ_pos.le
    simp only [Finset.range_zero, Finset.sum_empty]; linarith
  | succ N =>
    have hrange : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by ext m; simp; omega
    have h0mem : (0 : ℕ) ∉ Finset.Icc 1 N := by simp
    rw [hrange, Finset.sum_insert h0mem]
    have htel := ladmmLyapunovDelta_mul_sum_sq_le S y_d hα hθ_prop hθ_conv hθ_lsc hr hs hrs
      u0 y0 lam0 hsad N
    have hdiv : ∑ k ∈ Finset.Icc 1 N, f k ≤ E1 / δ := (le_div_iff₀' hδ_pos).2 htel
    linarith

/-- Primal asymptotic regularity $\|u^{k+1} - u^k\| \to 0$ as $k \to \infty$. -/
theorem ladmmIter_u_diff_norm_tendsto_zero {α : ℝ} (hα : 0 < α) {θ : U → EReal}
    (hθ_prop : VariationalAnalysis.IsProperPotential θ)
    (hθ_conv : Convex ℝ {p : U × ℝ | θ p.1 ≤ p.2}) (hθ_lsc : LowerSemicontinuous θ)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hrs : r * s * ‖S‖ ^ 2 < (4 + 2 * α * r) / 3)
    (u0 : U) (y0 lam0 : Y) {uStar : U} {yStar lamStar : Y}
    (hsad : IsControlSaddlePoint S y_d α θ uStar yStar lamStar) :
    let ad := ladmmIter S y_d α θ r s u0 y0 lam0
    Tendsto (fun k ↦ ‖(ad (k + 1)).1 - (ad k).1‖) atTop (𝓝 0) := by
  intro ad
  have hsum := (summable_ladmmIter_diff_norm_sq S y_d hα hθ_prop hθ_conv hθ_lsc hr hs hrs
    u0 y0 lam0 hsad).tendsto_atTop_zero
  have hsq : Tendsto (fun k ↦ ‖(ad (k + 1)).1 - (ad k).1‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ sq_nonneg _)
      (fun k ↦ le_add_of_nonneg_right (sq_nonneg ‖(ad (k + 1)).2.2 - (ad k).2.2‖)) hsum
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at hsqrt
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using hsqrt

/-- Multiplier asymptotic regularity $\|\lambda^{k+1} - \lambda^k\| \to 0$ as $k \to \infty$. -/
theorem ladmmIter_lam_diff_norm_tendsto_zero {α : ℝ} (hα : 0 < α) {θ : U → EReal}
    (hθ_prop : VariationalAnalysis.IsProperPotential θ)
    (hθ_conv : Convex ℝ {p : U × ℝ | θ p.1 ≤ p.2}) (hθ_lsc : LowerSemicontinuous θ)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hrs : r * s * ‖S‖ ^ 2 < (4 + 2 * α * r) / 3)
    (u0 : U) (y0 lam0 : Y) {uStar : U} {yStar lamStar : Y}
    (hsad : IsControlSaddlePoint S y_d α θ uStar yStar lamStar) :
    let ad := ladmmIter S y_d α θ r s u0 y0 lam0
    Tendsto (fun k ↦ ‖(ad (k + 1)).2.2 - (ad k).2.2‖) atTop (𝓝 0) := by
  intro ad
  have hsum := (summable_ladmmIter_diff_norm_sq S y_d hα hθ_prop hθ_conv hθ_lsc hr hs hrs
    u0 y0 lam0 hsad).tendsto_atTop_zero
  have hsq : Tendsto (fun k ↦ ‖(ad (k + 1)).2.2 - (ad k).2.2‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ sq_nonneg _)
      (fun k ↦ le_add_of_nonneg_left (sq_nonneg ‖(ad (k + 1)).1 - (ad k).1‖)) hsum
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at hsqrt
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using hsqrt

/-- Metric boundedness of the primal iterate sequence $\{u^k\}_{k \in \mathbb{N}}$. -/
theorem isBounded_range_ladmmIter_u {α : ℝ} (hα : 0 < α) {θ : U → EReal}
    (hθ_prop : VariationalAnalysis.IsProperPotential θ)
    (hθ_conv : Convex ℝ {p : U × ℝ | θ p.1 ≤ p.2}) (hθ_lsc : LowerSemicontinuous θ)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hrs : r * s * ‖S‖ ^ 2 < (4 + 2 * α * r) / 3)
    (u0 : U) (y0 lam0 : Y) {uStar : U} {yStar lamStar : Y}
    (hsad : IsControlSaddlePoint S y_d α θ uStar yStar lamStar) :
    let ad := ladmmIter S y_d α θ r s u0 y0 lam0
    Bornology.IsBounded (Set.range fun k ↦ (ad k).1) := by
  intro ad
  set E1 := ladmmEnergy S y_d α θ r s u0 y0 lam0 uStar lamStar 1
  have hc : 0 < 1 / r + α := by positivity
  refine isBounded_iff_forall_norm_le.2 ⟨max ‖u0‖ (‖uStar‖ + (1 + E1 / (1 / r + α))), ?_⟩
  rintro _ ⟨k, rfl⟩
  cases k with
  | zero => dsimp only [ad]; rw [ladmmIter_zero]; exact le_max_left _ _
  | succ m =>
    refine le_trans ?_ (le_max_right _ _)
    have hE := ladmmEnergy_le_one S y_d hα hθ_prop hθ_conv hθ_lsc hr hs hrs u0 y0 lam0 hsad
      (Nat.succ_pos m)
    rw [ladmmEnergy_succ, ladmmStepEnergy_def] at hE
    have h1 : 0 ≤ (1 / s) * ‖(ad (m + 1)).2.2 - lamStar‖ ^ 2 := by positivity
    have h2 : 0 ≤ (1 / 2) * ladmmMetricSq S α r s ((ad (m + 1)).1 - (ad m).1) :=
      mul_nonneg (by norm_num) (ladmmMetricSq_nonneg S hα.le hr hs.le hrs.le _)
    have h3 : 0 ≤ (1 / 8) * ladmmSigma α r s * ‖S ((ad (m + 1)).1 - (ad m).1)‖ ^ 2 :=
      mul_nonneg (mul_nonneg (by norm_num) (ladmmSigma_pos hα.le hr hs).le) (sq_nonneg _)
    have hsq : ‖(ad (m + 1)).1 - uStar‖ ^ 2 ≤ E1 / (1 / r + α) :=
      (le_div_iff₀' hc).2 (by linarith)
    have hlin : ‖(ad (m + 1)).1 - uStar‖ ≤ 1 + E1 / (1 / r + α) := by
      nlinarith [sq_nonneg (‖(ad (m + 1)).1 - uStar‖ - 1 / 2)]
    have htri : ‖(ad (m + 1)).1‖ ≤ ‖uStar‖ + ‖(ad (m + 1)).1 - uStar‖ := by
      simpa only [add_sub_cancel] using norm_add_le uStar ((ad (m + 1)).1 - uStar)
    linarith

/-- Metric boundedness of the multiplier iterate sequence $\{\lambda^k\}_{k \in \mathbb{N}}$. -/
theorem isBounded_range_ladmmIter_lam {α : ℝ} (hα : 0 < α) {θ : U → EReal}
    (hθ_prop : VariationalAnalysis.IsProperPotential θ)
    (hθ_conv : Convex ℝ {p : U × ℝ | θ p.1 ≤ p.2}) (hθ_lsc : LowerSemicontinuous θ)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hrs : r * s * ‖S‖ ^ 2 < (4 + 2 * α * r) / 3)
    (u0 : U) (y0 lam0 : Y) {uStar : U} {yStar lamStar : Y}
    (hsad : IsControlSaddlePoint S y_d α θ uStar yStar lamStar) :
    let ad := ladmmIter S y_d α θ r s u0 y0 lam0
    Bornology.IsBounded (Set.range fun k ↦ (ad k).2.2) := by
  intro ad
  set E1 := ladmmEnergy S y_d α θ r s u0 y0 lam0 uStar lamStar 1
  have hc : 0 < 1 / s := by positivity
  refine isBounded_iff_forall_norm_le.2 ⟨max ‖lam0‖ (‖lamStar‖ + (1 + E1 / (1 / s))), ?_⟩
  rintro _ ⟨k, rfl⟩
  cases k with
  | zero => dsimp only [ad]; rw [ladmmIter_zero]; exact le_max_left _ _
  | succ m =>
    refine le_trans ?_ (le_max_right _ _)
    have hE := ladmmEnergy_le_one S y_d hα hθ_prop hθ_conv hθ_lsc hr hs hrs u0 y0 lam0 hsad
      (Nat.succ_pos m)
    rw [ladmmEnergy_succ, ladmmStepEnergy_def] at hE
    have h1 : 0 ≤ (1 / r + α) * ‖(ad (m + 1)).1 - uStar‖ ^ 2 := by positivity
    have h2 : 0 ≤ (1 / 2) * ladmmMetricSq S α r s ((ad (m + 1)).1 - (ad m).1) :=
      mul_nonneg (by norm_num) (ladmmMetricSq_nonneg S hα.le hr hs.le hrs.le _)
    have h3 : 0 ≤ (1 / 8) * ladmmSigma α r s * ‖S ((ad (m + 1)).1 - (ad m).1)‖ ^ 2 :=
      mul_nonneg (mul_nonneg (by norm_num) (ladmmSigma_pos hα.le hr hs).le) (sq_nonneg _)
    have hsq : ‖(ad (m + 1)).2.2 - lamStar‖ ^ 2 ≤ E1 / (1 / s) :=
      (le_div_iff₀' hc).2 (by linarith)
    have hlin : ‖(ad (m + 1)).2.2 - lamStar‖ ≤ 1 + E1 / (1 / s) := by
      nlinarith [sq_nonneg (‖(ad (m + 1)).2.2 - lamStar‖ - 1 / 2)]
    have htri : ‖(ad (m + 1)).2.2‖ ≤ ‖lamStar‖ + ‖(ad (m + 1)).2.2 - lamStar‖ := by
      simpa only [add_sub_cancel] using norm_add_le lamStar ((ad (m + 1)).2.2 - lamStar)
    linarith

end AsymptoticRegularity

/-! ### Global Strong Convergence of Linearized ADMM and Primal-Dual Schemes -/

section GlobalConvergence

/-- Counterexample showing that the literal expression $\|-s(S u^k - y^k) + (y^{k+1} - y^\star)\|$
differs from $\|\lambda^k - \lambda^\star\|$ at $k = 0$ when $y^0 \ne y^1$. -/
theorem exists_not_ladmmIter_lam_sub_lamStar_norm_eq_literal :
    ∃ (y_d u0 y0 lam0 : ℝ),
      let ad := ladmmIter (ContinuousLinearMap.id ℝ ℝ) y_d 1 (fun _ ↦ (0 : EReal)) 1 1 u0 y0 lam0
      IsControlSaddlePoint (ContinuousLinearMap.id ℝ ℝ) y_d 1 (fun _ ↦ (0 : EReal)) 0 0 0 ∧
        ‖(ad 0).2.2 - (0 : ℝ)‖ ≠
          ‖-(1 : ℝ) • (ContinuousLinearMap.id ℝ ℝ (ad 0).1 - (ad 0).2.1) +
            ((ad 1).2.1 - (0 : ℝ))‖ := by
  refine ⟨0, 0, 1, 0, ?_⟩
  refine ⟨(isControlSaddlePoint_iff_isControlVIPoint zero_le_one
    ⟨fun _ ↦ EReal.coe_ne_bot 0, 0, EReal.coe_ne_top 0⟩ (by
      intro ⟨x₁, t₁⟩ h₁ ⟨x₂, t₂⟩ h₂ a b ha hb _
      simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, EReal.coe_le_coe_iff]
        at h₁ h₂ ⊢
      nlinarith)).2 ?_, ?_⟩
  · simp [isControlVIPoint_iff]
  · simp [ladmmIter_zero, ladmmIter_succ]

variable {U Y : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] (S : U →L[ℝ] Y) (y_d : Y)

/-- Exact multiplier error decomposition $\lambda^k - \lambda^\star = -s(S u^k - y^{k+1}) +
(y^{k+1} - y^\star)$ along `ladmmIter`. -/
theorem ladmmIter_lam_sub_lamStar_eq {α : ℝ} (hα : 0 ≤ α) {θ : U → EReal}
    (hθ_prop : VariationalAnalysis.IsProperPotential θ)
    (hθ_conv : Convex ℝ {p : U × ℝ | θ p.1 ≤ p.2}) (r : ℝ) {s : ℝ} (hs : 0 < s)
    (u0 : U) (y0 lam0 : Y) {uStar : U} {yStar lamStar : Y}
    (hsad : IsControlSaddlePoint S y_d α θ uStar yStar lamStar) (k : ℕ) :
    let ad := ladmmIter S y_d α θ r s u0 y0 lam0
    (ad k).2.2 - lamStar = -s • (S (ad k).1 - (ad (k + 1)).2.1) + ((ad (k + 1)).2.1 - yStar) := by
  intro ad
  have hy_sub := ladmmIter_yNext_sub_eq_zero S y_d α θ r hs u0 y0 lam0 k; dsimp only at hy_sub
  have hkkt := (isControlKKTPoint_iff.1
    ((isControlSaddlePoint_iff_isControlKKTPoint hα hθ_prop hθ_conv).1 hsad)).2.1
  exact eq_of_sub_eq_zero (by
    rw [show ((ad k).2.2 - lamStar) -
        (-s • (S (ad k).1 - (ad (k + 1)).2.1) + ((ad (k + 1)).2.1 - yStar)) =
      -((ad (k + 1)).2.1 - y_d - s • (S (ad k).1 - (ad (k + 1)).2.1) - (ad k).2.2) +
        (yStar - y_d - lamStar) by module, hy_sub, hkkt, neg_zero, add_zero])

/-- Global strong convergence of all three iterate sequences $(u^k, y^k, \lambda^k)$ of
`ladmmIter` to the saddle solution $(u^\star, y^\star, \lambda^\star)$ under
$r s \|S\|^2 < \frac{4 + 2\alpha r}{3}$. -/
theorem ladmmIter_tendsto_strong {α : ℝ} (hα : 0 < α) {θ : U → EReal}
    (hθ_prop : VariationalAnalysis.IsProperPotential θ)
    (hθ_conv : Convex ℝ {p : U × ℝ | θ p.1 ≤ p.2}) (hθ_lsc : LowerSemicontinuous θ)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hrs : r * s * ‖S‖ ^ 2 < (4 + 2 * α * r) / 3)
    (u0 : U) (y0 lam0 : Y) {uStar : U} {yStar lamStar : Y}
    (hsad : IsControlSaddlePoint S y_d α θ uStar yStar lamStar) :
    let ad := ladmmIter S y_d α θ r s u0 y0 lam0
    Tendsto (fun k ↦ (ad k).1) atTop (𝓝 uStar) ∧
      Tendsto (fun k ↦ (ad k).2.1) atTop (𝓝 yStar) ∧
      Tendsto (fun k ↦ (ad k).2.2) atTop (𝓝 lamStar) := by
  intro ad
  have hdu := ladmmIter_u_diff_norm_tendsto_zero S y_d hα hθ_prop hθ_conv hθ_lsc hr hs hrs
    u0 y0 lam0 hsad
  have hdlam := ladmmIter_lam_diff_norm_tendsto_zero S y_d hα hθ_prop hθ_conv hθ_lsc hr hs hrs
    u0 y0 lam0 hsad
  obtain ⟨Mu, hMu⟩ := isBounded_iff_forall_norm_le.1 (isBounded_range_ladmmIter_u S y_d hα
    hθ_prop hθ_conv hθ_lsc hr hs hrs u0 y0 lam0 hsad)
  obtain ⟨Mlam, hMlam⟩ := isBounded_iff_forall_norm_le.1 (isBounded_range_ladmmIter_lam S y_d hα
    hθ_prop hθ_conv hθ_lsc hr hs hrs u0 y0 lam0 hsad)
  set C : ℝ := max (Mu + ‖uStar‖) (Mlam + ‖lamStar‖)
  have hu_bd : ∀ k : ℕ, ‖(ad (k + 1)).1 - uStar‖ ≤ C := fun k ↦
    (norm_sub_le _ _).trans ((add_le_add_left (hMu _ ⟨k + 1, rfl⟩) _).trans (le_max_left _ _))
  have hlam_bd : ∀ k : ℕ, ‖(ad (k + 1)).2.2 - lamStar‖ ≤ C := fun k ↦
    (norm_sub_le _ _).trans ((add_le_add_left (hMlam _ ⟨k + 1, rfl⟩) _).trans (le_max_right _ _))
  have huNext_sq : Tendsto (fun k ↦ ‖(ad (k + 1)).1 - uStar‖ ^ 2) atTop (𝓝 0) := by
    set upper : ℕ → ℝ := fun k ↦ (1 / α) *
      (‖S‖ * ‖(ad (k + 1)).1 - (ad k).1‖ * ‖(ad (k + 1)).2.2 - (ad k).2.2‖ +
        (1 / r) * C * ‖(ad (k + 1)).1 - (ad k).1‖ +
        (1 / s) * C * ‖(ad (k + 1)).2.2 - (ad k).2.2‖)
    have hupper_lim : Tendsto upper atTop (𝓝 0) := by
      have h1 : Tendsto (fun k ↦ ‖S‖ * ‖(ad (k + 1)).1 - (ad k).1‖ *
          ‖(ad (k + 1)).2.2 - (ad k).2.2‖) atTop (𝓝 0) := by
        simpa only [mul_zero] using ((tendsto_const_nhds (x := ‖S‖)).mul hdu).mul hdlam
      have h2 : Tendsto (fun k ↦ (1 / r) * C * ‖(ad (k + 1)).1 - (ad k).1‖) atTop (𝓝 0) := by
        simpa only [mul_zero] using (tendsto_const_nhds (x := (1 / r) * C)).mul hdu
      have h3 : Tendsto (fun k ↦ (1 / s) * C * ‖(ad (k + 1)).2.2 - (ad k).2.2‖) atTop (𝓝 0) := by
        simpa only [mul_zero] using (tendsto_const_nhds (x := (1 / s) * C)).mul hdlam
      simpa only [upper, add_zero, mul_zero] using
        (tendsto_const_nhds (x := 1 / α)).mul ((h1.add h2).add h3)
    refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) hupper_lim
    have hseq := ladmmIter_inner_diff_ge S y_d hα.le hθ_prop hθ_conv hθ_lsc hr hs u0 y0 lam0 hsad k
    dsimp only at hseq
    have hcs1 : ⟪S ((ad (k + 1)).1 - (ad k).1), (ad (k + 1)).2.2 - (ad k).2.2⟫_ℝ ≤
        ‖S‖ * ‖(ad (k + 1)).1 - (ad k).1‖ * ‖(ad (k + 1)).2.2 - (ad k).2.2‖ :=
      (real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (S.le_opNorm _) (norm_nonneg _))
    have hcs2 : -⟪(ad (k + 1)).1 - uStar, (ad (k + 1)).1 - (ad k).1⟫_ℝ ≤
        C * ‖(ad (k + 1)).1 - (ad k).1‖ := by
      rw [← inner_neg_left]
      exact (real_inner_le_norm _ _).trans
        (by rw [norm_neg]; exact mul_le_mul_of_nonneg_right (hu_bd k) (norm_nonneg _))
    have hcs3 : -⟪(ad (k + 1)).2.2 - lamStar, (ad (k + 1)).2.2 - (ad k).2.2⟫_ℝ ≤
        C * ‖(ad (k + 1)).2.2 - (ad k).2.2‖ := by
      rw [← inner_neg_left]
      exact (real_inner_le_norm _ _).trans
        (by rw [norm_neg]; exact mul_le_mul_of_nonneg_right (hlam_bd k) (norm_nonneg _))
    have hα_mul : α * ‖(ad (k + 1)).1 - uStar‖ ^ 2 ≤
        ‖S‖ * ‖(ad (k + 1)).1 - (ad k).1‖ * ‖(ad (k + 1)).2.2 - (ad k).2.2‖ +
          (1 / r) * C * ‖(ad (k + 1)).1 - (ad k).1‖ +
          (1 / s) * C * ‖(ad (k + 1)).2.2 - (ad k).2.2‖ := by
      linarith [mul_le_mul_of_nonneg_left hcs2 (by positivity : 0 ≤ 1 / r),
        mul_le_mul_of_nonneg_left hcs3 (by positivity : 0 ≤ 1 / s)]
    dsimp only [upper]; rw [one_div_mul_eq_div]; exact (le_div_iff₀' hα).2 hα_mul
  have huNext_norm : Tendsto (fun k ↦ ‖(ad (k + 1)).1 - uStar‖) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp huNext_sq
    rw [Real.sqrt_zero] at hsqrt
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using hsqrt
  have huNext_lim : Tendsto (fun k ↦ (ad (k + 1)).1) atTop (𝓝 uStar) :=
    tendsto_iff_norm_sub_tendsto_zero.2 huNext_norm
  have hu_lim : Tendsto (fun k ↦ (ad k).1) atTop (𝓝 uStar) :=
    (tendsto_add_atTop_iff_nat 1).1 huNext_lim
  have hkkt := isControlKKTPoint_iff.1
    ((isControlSaddlePoint_iff_isControlKKTPoint hα.le hθ_prop hθ_conv).1 hsad)
  have hyStar_eq : yStar = S uStar := eq_of_sub_eq_zero (by rw [← hkkt.2.2]; abel)
  have hSuNext_lim : Tendsto (fun k ↦ S (ad (k + 1)).1) atTop (𝓝 yStar) := by
    rw [hyStar_eq]; exact (S.continuous.tendsto uStar).comp huNext_lim
  have hres_lim : Tendsto (fun k ↦ S (ad (k + 1)).1 - (ad (k + 1)).2.1) atTop (𝓝 0) := by
    have heq : ∀ k : ℕ, S (ad (k + 1)).1 - (ad (k + 1)).2.1 =
        (1 / s) • ((ad (k + 1)).2.2 - (ad k).2.2) := fun k ↦ by
      have h3 := ladmmIter_vi_org3 S y_d α θ r hs u0 y0 lam0 k; dsimp only at h3
      exact (sub_eq_zero.1 h3).symm
    simp_rw [heq]
    have hdlam_vec : Tendsto (fun k ↦ (ad (k + 1)).2.2 - (ad k).2.2) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.2 (by simpa only [sub_zero] using hdlam)
    simpa only [smul_zero] using hdlam_vec.const_smul (1 / s)
  have hyNext_lim : Tendsto (fun k ↦ (ad (k + 1)).2.1) atTop (𝓝 yStar) := by
    simpa only [sub_sub_cancel, sub_zero] using hSuNext_lim.sub hres_lim
  have hy_lim : Tendsto (fun k ↦ (ad k).2.1) atTop (𝓝 yStar) :=
    (tendsto_add_atTop_iff_nat 1).1 hyNext_lim
  have hSu_lim : Tendsto (fun k ↦ S (ad k).1) atTop (𝓝 yStar) := by
    rw [hyStar_eq]; exact (S.continuous.tendsto uStar).comp hu_lim
  have hlam_diff_lim : Tendsto (fun k ↦ (ad k).2.2 - lamStar) atTop (𝓝 0) := by
    have heq : (fun k ↦ (ad k).2.2 - lamStar) =
        fun k ↦ -s • (S (ad k).1 - (ad (k + 1)).2.1) + ((ad (k + 1)).2.1 - yStar) :=
      funext (ladmmIter_lam_sub_lamStar_eq S y_d hα.le hθ_prop hθ_conv r hs u0 y0 lam0 hsad)
    rw [heq]
    have h1 : Tendsto (fun k ↦ S (ad k).1 - (ad (k + 1)).2.1) atTop (𝓝 0) := by
      simpa only [sub_self] using hSu_lim.sub hyNext_lim
    have h2 : Tendsto (fun k ↦ (ad (k + 1)).2.1 - yStar) atTop (𝓝 0) := by
      simpa only [sub_self] using hyNext_lim.sub (tendsto_const_nhds (x := yStar))
    simpa only [smul_zero, add_zero] using (h1.const_smul (-s)).add h2
  have hlam_lim : Tendsto (fun k ↦ (ad k).2.2) atTop (𝓝 lamStar) := by
    simpa only [sub_add_cancel, zero_add] using
      hlam_diff_lim.add (tendsto_const_nhds (x := lamStar))
  exact ⟨hu_lim, hy_lim, hlam_lim⟩

/-- Global strong convergence of `ladmmIter` under the literal reciprocal-norm step-size bound
$r s < \frac{4 + 2\alpha r}{3} \cdot \frac{1}{\|S\|^2}$ without an auxiliary $S \ne 0$ binder. -/
theorem ladmmIter_tendsto_strong_div {α : ℝ} (hα : 0 < α) {θ : U → EReal}
    (hθ_prop : VariationalAnalysis.IsProperPotential θ)
    (hθ_conv : Convex ℝ {p : U × ℝ | θ p.1 ≤ p.2}) (hθ_lsc : LowerSemicontinuous θ)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hrs : r * s < ((4 + 2 * α * r) / 3) * (1 / ‖S‖ ^ 2))
    (u0 : U) (y0 lam0 : Y) {uStar : U} {yStar lamStar : Y}
    (hsad : IsControlSaddlePoint S y_d α θ uStar yStar lamStar) :
    let ad := ladmmIter S y_d α θ r s u0 y0 lam0
    Tendsto (fun k ↦ (ad k).1) atTop (𝓝 uStar) ∧
      Tendsto (fun k ↦ (ad k).2.1) atTop (𝓝 yStar) ∧
      Tendsto (fun k ↦ (ad k).2.2) atTop (𝓝 lamStar) :=
  ladmmIter_tendsto_strong S y_d hα hθ_prop hθ_conv hθ_lsc hr hs
    (stepSize_mul_lt_of_lt_div hr hs hrs).2 u0 y0 lam0 hsad

/-- Unique existence of the ADMM saddle triple $(u^\star, y^\star, \lambda^\star)$ together with
global strong convergence of `ladmmIter` from every initial state $(u^0, y^0, \lambda^0)$. -/
theorem existsUnique_saddle_and_ladmmIter_tendsto {α : ℝ} (hα : 0 < α) {θ : U → EReal}
    (hθ_prop : VariationalAnalysis.IsProperPotential θ)
    (hθ_conv : Convex ℝ {p : U × ℝ | θ p.1 ≤ p.2}) (hθ_lsc : LowerSemicontinuous θ)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hrs : r * s * ‖S‖ ^ 2 < (4 + 2 * α * r) / 3) :
    ∃! p : U × Y × Y, IsControlSaddlePoint S y_d α θ p.1 p.2.1 p.2.2 ∧
      ∀ (u0 : U) (y0 lam0 : Y),
        let ad := ladmmIter S y_d α θ r s u0 y0 lam0
        Tendsto (fun k ↦ (ad k).1) atTop (𝓝 p.1) ∧
          Tendsto (fun k ↦ (ad k).2.1) atTop (𝓝 p.2.1) ∧
          Tendsto (fun k ↦ (ad k).2.2) atTop (𝓝 p.2.2) := by
  obtain ⟨p, hp, huniq⟩ := existsUnique_isControlSaddlePoint S y_d hα hθ_prop hθ_conv hθ_lsc
  exact ⟨p, ⟨hp, fun u0 y0 lam0 ↦
    ladmmIter_tendsto_strong S y_d hα hθ_prop hθ_conv hθ_lsc hr hs hrs u0 y0 lam0 hp⟩,
    fun q hq ↦ huniq q hq.1⟩

/-- Global strong convergence of the Chambolle–Pock primal-dual iteration `pdIter` to the saddle
point $(u^\star, p^\star)$ under $r s \|S\|^2 < \frac{4 + 2\alpha r}{3}$. -/
theorem pdIter_tendsto_strong {α : ℝ} (hα : 0 < α) {θ : U → EReal}
    (hθ_prop : VariationalAnalysis.IsProperPotential θ)
    (hθ_conv : Convex ℝ {p : U × ℝ | θ p.1 ≤ p.2}) (hθ_lsc : LowerSemicontinuous θ)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hrs : r * s * ‖S‖ ^ 2 < (4 + 2 * α * r) / 3)
    (u0 : U) (p0 : Y) {uStar : U} {pStar : Y}
    (hsad : IsPdSaddlePoint S y_d α θ uStar pStar) :
    let pd := pdIter S y_d α θ r s u0 p0
    Tendsto (fun k ↦ (pd k).1) atTop (𝓝 uStar) ∧
      Tendsto (fun k ↦ (pd k).2) atTop (𝓝 pStar) := by
  intro pd
  have hctrl : IsControlSaddlePoint S y_d α θ uStar (S uStar) pStar :=
    (isControlSaddlePoint_iff_isPdSaddlePoint hθ_prop.ne_bot hθ_prop.exists_ne_top).2 ⟨rfl, hsad⟩
  have hpStar : pStar = S uStar - y_d :=
    (pdSaddlePoint_dual_eq hθ_prop.ne_bot hθ_prop.exists_ne_top hsad).2
  set lam0 := pdInitToLadmmLam S y_d s u0 p0
  set ad := ladmmIter S y_d α θ r s u0 0 lam0
  obtain ⟨hu_ad, hy_ad, _⟩ := ladmmIter_tendsto_strong S y_d hα hθ_prop hθ_conv hθ_lsc hr hs hrs
    u0 0 lam0 hctrl
  have hbij := pdIter_to_ladmmIter S y_d α θ r hs u0 p0 0
  have hu_eq : (fun k ↦ (pd k).1) = (fun k ↦ (ad k).1) :=
    funext fun k ↦ (hbij k).1.symm
  have hp_eq : ∀ k : ℕ, (pd k).2 = (ad (k + 1)).2.1 - y_d := fun k ↦ by
    rw [(hbij k).2.2.1, add_sub_cancel_right]
  have hyNext_ad : Tendsto (fun k ↦ (ad (k + 1)).2.1) atTop (𝓝 (S uStar)) :=
    (tendsto_add_atTop_iff_nat 1).2 hy_ad
  refine ⟨hu_eq ▸ hu_ad, ?_⟩
  simp_rw [hp_eq]; rw [hpStar]; exact hyNext_ad.sub tendsto_const_nhds

/-- Global strong convergence of `pdIter` under the literal reciprocal-norm step-size bound
$r s < \frac{4 + 2\alpha r}{3} \cdot \frac{1}{\|S\|^2}$ without an auxiliary $S \ne 0$ binder. -/
theorem pdIter_tendsto_strong_div {α : ℝ} (hα : 0 < α) {θ : U → EReal}
    (hθ_prop : VariationalAnalysis.IsProperPotential θ)
    (hθ_conv : Convex ℝ {p : U × ℝ | θ p.1 ≤ p.2}) (hθ_lsc : LowerSemicontinuous θ)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hrs : r * s < ((4 + 2 * α * r) / 3) * (1 / ‖S‖ ^ 2))
    (u0 : U) (p0 : Y) {uStar : U} {pStar : Y}
    (hsad : IsPdSaddlePoint S y_d α θ uStar pStar) :
    let pd := pdIter S y_d α θ r s u0 p0
    Tendsto (fun k ↦ (pd k).1) atTop (𝓝 uStar) ∧
      Tendsto (fun k ↦ (pd k).2) atTop (𝓝 pStar) :=
  pdIter_tendsto_strong S y_d hα hθ_prop hθ_conv hθ_lsc hr hs
    (stepSize_mul_lt_of_lt_div hr hs hrs).2 u0 p0 hsad

/-- Unique existence of the primal-dual saddle point $(u^\star, p^\star)$ together with global
strong convergence of `pdIter` from every initial pair $(u^0, p^0)$. -/
theorem existsUnique_pdSaddle_and_pdIter_tendsto {α : ℝ} (hα : 0 < α) {θ : U → EReal}
    (hθ_prop : VariationalAnalysis.IsProperPotential θ)
    (hθ_conv : Convex ℝ {p : U × ℝ | θ p.1 ≤ p.2}) (hθ_lsc : LowerSemicontinuous θ)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hrs : r * s * ‖S‖ ^ 2 < (4 + 2 * α * r) / 3) :
    ∃! q : U × Y, IsPdSaddlePoint S y_d α θ q.1 q.2 ∧
      ∀ (u0 : U) (p0 : Y),
        let pd := pdIter S y_d α θ r s u0 p0
        Tendsto (fun k ↦ (pd k).1) atTop (𝓝 q.1) ∧
          Tendsto (fun k ↦ (pd k).2) atTop (𝓝 q.2) := by
  obtain ⟨q, hq, huniq⟩ := existsUnique_isPdSaddlePoint S y_d hα hθ_prop hθ_conv hθ_lsc
  exact ⟨q, ⟨hq, fun u0 p0 ↦
    pdIter_tendsto_strong S y_d hα hθ_prop hθ_conv hθ_lsc hr hs hrs u0 p0 hq⟩,
    fun q' hq' ↦ huniq q' hq'.1⟩

end GlobalConvergence

end Papers.arxiv_2307_00296

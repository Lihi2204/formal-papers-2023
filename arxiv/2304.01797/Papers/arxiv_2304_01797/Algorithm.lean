module

public import Papers.arxiv_2304_01797.LocalFeasible

import PaperLib.Optimization.NonlinearProgramming.MeritFunction

/-!
# Tightening-Constant Lower Bound and Sufficient Decrease for `SZO-LP`

This module formalizes the two core analytical estimates for the LP subproblem and safe step
length `stepGamma`:

1. **Tightening-constant lower bound (`eps_ge_one_eighth_sSup_of_not_hasLPDescent`)**: feasibility
   and sufficient descent of an LP subproblem at $\epsilon_\alpha$ inherit down to every
   $0 < \epsilon_\beta \le \epsilon_\alpha / 4$. Consequently, any $\epsilon > 0$ failing the
   doubling test `HasLPDescent ... (2 * ε)` satisfies
   $\epsilon \ge \frac{1}{8} \sup \{\epsilon' > 0 : \text{LP}(x, \epsilon')
   \text{ achieves }-2\epsilon'\text{ descent}\}$, with the supremum bounded above by
   $\|\nabla f_0(x)\|$.
2. **Sufficient decrease along `stepGamma` (`stepGamma_segment_isStrictlyFeasible`,
   `stepGamma_sufficient_decrease`)**: whenever $s$ achieves $-2\epsilon$ descent in `LP(x, ε)`,
   the entire segment $x + [0, \gamma(\epsilon)] s$ remains strictly feasible and
   $f_0(x + \gamma(\epsilon) s) - f_0(x) < -\epsilon^2 / (8(M_{\max} + L_{\max}))$.

## Main declarations

- `Papers.arxiv_2304_01797.lpDescentEpsSet`,
  `Papers.arxiv_2304_01797.hasLPDescent_of_le_quarter`,
  `Papers.arxiv_2304_01797.le_norm_grad_of_hasLPDescent`,
  `Papers.arxiv_2304_01797.bddAbove_lpDescentEpsSet`,
  `Papers.arxiv_2304_01797.eps_ge_one_eighth_sSup_of_not_hasLPDescent`.
- `Papers.arxiv_2304_01797.stepGamma_segment_isStrictlyFeasible`,
  `Papers.arxiv_2304_01797.stepGamma_sufficient_decrease`.

## Source correspondence

Corresponds to Section 3.2 (Proposition 1), Section 4 (Lemma 2), and Appendices A and B of
Baiwei Guo, Yang Wang, Yuning Jiang, Maryam Kamgarpour, and Giancarlo Ferrari-Trecate,
*Safe Zeroth-Order Optimization Using Linear Programs* (`root.tex`,
`arXiv:2304.01797`):
- Proposition 1 (`\label{prop: lower_bound_for_epsilon}` and Appendix A): `lpDescentEpsSet`,
  `hasLPDescent_of_le_quarter`, `eps_ge_one_eighth_sSup_of_not_hasLPDescent`.
- Lemma 2 (`\label{lmm: sufficient_decrease}` and Appendix B):
  `stepGamma_segment_isStrictlyFeasible`, `stepGamma_sufficient_decrease`.

## Formalization Notes

Section 2 defines $M_{\max} = \max_{i \ge 1} M_i$ omitting $M_0$. Both Proposition 1 and Lemma 2
rely on `‖gradError f₀ (nuStar ...) x‖ ≤ ε` and `M₀ ≤ Mmax`; here the statements accept any
`Mmax` dominating $M_0$ and every $M_i$ (instantiated in `Iteration.lean` with `mMax M₀ M`).
-/

@[expose] public section

open Filter Metric Set
open scoped BigOperators Gradient InnerProductSpace

namespace Papers.arxiv_2304_01797

/-! ### 1. Tightening-Constant Lower Bound and Upper Bound -/

section Proposition1

variable {d m : ℕ}

/-- The set of positive tightening constants $\epsilon > 0$ at which `lpSolve` achieves $-2\epsilon$
sufficient descent at `x`:
$\{\epsilon > 0 : \exists s,\; \mathtt{lpSolve}(x, \epsilon) = \mathrm{some}\,s \land
\langle \nabla^{\nu^*(x,\epsilon)} f_0(x), s \rangle \le -2\epsilon\}$. -/
def lpDescentEpsSet [NeZero m] (f₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (Lmax Mmax : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Set ℝ :=
  {ε : ℝ | 0 < ε ∧ ∃ s, lpSolve f₀ f Lmax Mmax x ε = some s ∧
    ⟪gradApprox f₀ (nuStar f Lmax Mmax x ε) x, s⟫_ℝ ≤ -2 * ε}

/-- Definitional unfolding of `lpDescentEpsSet`. -/
theorem lpDescentEpsSet_def [NeZero m] (f₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (Lmax Mmax : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    lpDescentEpsSet f₀ f Lmax Mmax x =
      {ε : ℝ | 0 < ε ∧ ∃ s, lpSolve f₀ f Lmax Mmax x ε = some s ∧
        ⟪gradApprox f₀ (nuStar f Lmax Mmax x ε) x, s⟫_ℝ ≤ -2 * ε} := rfl

@[simp, grind =]
theorem mem_lpDescentEpsSet_iff [NeZero m] {f₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {Lmax Mmax : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {ε : ℝ} :
    ε ∈ lpDescentEpsSet f₀ f Lmax Mmax x ↔ 0 < ε ∧ HasLPDescent f₀ f Lmax Mmax x ε := by
  rw [lpDescentEpsSet_def, mem_ofPred_eq, lpSolve_descent_iff]

/-- Downward inheritance of LP sufficient descent: if `HasLPDescent` holds at `(x, εα)` and
`0 < εβ ≤ εα / 4`, then the same LP optimizer `s₁` remains feasible and yields `-2 * εβ` descent
at `(x, εβ)`. -/
theorem hasLPDescent_of_le_quarter [NeZero d] [NeZero m]
    {f₀ : EuclideanSpace ℝ (Fin d) → ℝ} {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {L₀ M₀ Mmax : ℝ} {L M : Fin m → ℝ}
    (hsmooth : IsSzoSmooth f₀ f L₀ M₀ L M) (hM₀_le : M₀ ≤ Mmax) (hM_le : ∀ i, M i ≤ Mmax)
    {x : EuclideanSpace ℝ (Fin d)} (hx : IsStrictlyFeasible f x)
    {εα εβ : ℝ} (hεβ : 0 < εβ) (hε_le : εβ ≤ εα / 4)
    (hdesc : HasLPDescent f₀ f (lMax L) Mmax x εα) :
    HasLPDescent f₀ f (lMax L) Mmax x εβ := by
  obtain ⟨s₁, hs₁_mem, hs₁_desc⟩ := hdesc
  have hεα : 0 < εα := by linarith
  have hMmax : 0 < Mmax := lt_of_lt_of_le hsmooth.2.2.2.1.1 hM₀_le
  have hf_cont : ∀ i : Fin m, Continuous (f i) := fun i ↦ (hsmooth.2.1 i).continuous
  have hL : ∀ i : Fin m, IsTightLipValueOn (f i) (L i) (feasibleSet f) := hsmooth.2.2.2.2.1
  have hs₁_norm : ‖s₁‖ ≤ 1 := norm_le_one_of_mem_lpFeasibleSet hs₁_mem
  have herr₀_α : ‖gradError f₀ (nuStar f (lMax L) Mmax x εα) x‖ ≤ εα :=
    norm_gradError_nuStar_le hsmooth.1 hsmooth.2.2.2.1.2.1 hM₀_le hf_cont hL hMmax hεα hx
  have herr₀_β : ‖gradError f₀ (nuStar f (lMax L) Mmax x εβ) x‖ ≤ εβ :=
    norm_gradError_nuStar_le hsmooth.1 hsmooth.2.2.2.1.2.1 hM₀_le hf_cont hL hMmax hεβ hx
  have herr_i_α : ∀ i : Fin m, ‖gradError (f i) (nuStar f (lMax L) Mmax x εα) x‖ ≤ εα :=
    fun i ↦ norm_gradError_nuStar_le (hsmooth.2.1 i) (hsmooth.2.2.2.2.2 i).2.1 (hM_le i)
      hf_cont hL hMmax hεα hx
  have herr_i_β : ∀ i : Fin m, ‖gradError (f i) (nuStar f (lMax L) Mmax x εβ) x‖ ≤ εβ :=
    fun i ↦ norm_gradError_nuStar_le (hsmooth.2.1 i) (hsmooth.2.2.2.2.2 i).2.1 (hM_le i)
      hf_cont hL hMmax hεβ hx
  have hshift : ∀ g : EuclideanSpace ℝ (Fin d) → ℝ,
      ⟪gradApprox g (nuStar f (lMax L) Mmax x εβ) x, s₁⟫_ℝ ≤
      ⟪gradApprox g (nuStar f (lMax L) Mmax x εα) x, s₁⟫_ℝ +
        ‖gradError g (nuStar f (lMax L) Mmax x εα) x‖ * ‖s₁‖ +
        ‖gradError g (nuStar f (lMax L) Mmax x εβ) x‖ * ‖s₁‖ := fun g ↦ by
    have hsplit : gradApprox g (nuStar f (lMax L) Mmax x εβ) x -
        gradApprox g (nuStar f (lMax L) Mmax x εα) x =
        gradError g (nuStar f (lMax L) Mmax x εβ) x -
          gradError g (nuStar f (lMax L) Mmax x εα) x := by
      rw [gradError_def, gradError_def]; abel
    have hcs1 : ⟪gradError g (nuStar f (lMax L) Mmax x εβ) x, s₁⟫_ℝ ≤
        ‖gradError g (nuStar f (lMax L) Mmax x εβ) x‖ * ‖s₁‖ :=
      (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    have hcs2 : -⟪gradError g (nuStar f (lMax L) Mmax x εα) x, s₁⟫_ℝ ≤
        ‖gradError g (nuStar f (lMax L) Mmax x εα) x‖ * ‖s₁‖ :=
      (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
    have hin : ⟪gradApprox g (nuStar f (lMax L) Mmax x εβ) x, s₁⟫_ℝ -
        ⟪gradApprox g (nuStar f (lMax L) Mmax x εα) x, s₁⟫_ℝ =
        ⟪gradError g (nuStar f (lMax L) Mmax x εβ) x, s₁⟫_ℝ -
          ⟪gradError g (nuStar f (lMax L) Mmax x εα) x, s₁⟫_ℝ := by
      rw [← inner_sub_left, hsplit, inner_sub_left]
    linarith
  refine ⟨s₁, ⟨hs₁_mem.1, fun i hi ↦ ?_⟩, ?_⟩
  · have hi_α : i ∈ nearActiveSet f x εα := nearActiveSet_mono (by linarith) hi
    have hcon_α := hs₁_mem.2 i hi_α
    have hsh := hshift (f i)
    have hm1 : ‖gradError (f i) (nuStar f (lMax L) Mmax x εα) x‖ * ‖s₁‖ ≤ εα :=
      (mul_le_mul_of_nonneg_right (herr_i_α i) (norm_nonneg _)).trans
        (by simpa using mul_le_mul_of_nonneg_left hs₁_norm hεα.le)
    have hm2 : ‖gradError (f i) (nuStar f (lMax L) Mmax x εβ) x‖ * ‖s₁‖ ≤ εβ :=
      (mul_le_mul_of_nonneg_right (herr_i_β i) (norm_nonneg _)).trans
        (by simpa using mul_le_mul_of_nonneg_left hs₁_norm hεβ.le)
    linarith
  · have hsh := hshift f₀
    have hm1 : ‖gradError f₀ (nuStar f (lMax L) Mmax x εα) x‖ * ‖s₁‖ ≤ εα :=
      (mul_le_mul_of_nonneg_right herr₀_α (norm_nonneg _)).trans
        (by simpa using mul_le_mul_of_nonneg_left hs₁_norm hεα.le)
    have hm2 : ‖gradError f₀ (nuStar f (lMax L) Mmax x εβ) x‖ * ‖s₁‖ ≤ εβ :=
      (mul_le_mul_of_nonneg_right herr₀_β (norm_nonneg _)).trans
        (by simpa using mul_le_mul_of_nonneg_left hs₁_norm hεβ.le)
    linarith

/-- Any `ε > 0` satisfying `HasLPDescent` at strictly feasible `x` obeys `ε ≤ ‖∇ f₀ x‖`. -/
theorem le_norm_grad_of_hasLPDescent [NeZero d] [NeZero m]
    {f₀ : EuclideanSpace ℝ (Fin d) → ℝ} {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {L₀ M₀ Mmax : ℝ} {L M : Fin m → ℝ}
    (hsmooth : IsSzoSmooth f₀ f L₀ M₀ L M) (hM₀_le : M₀ ≤ Mmax)
    {x : EuclideanSpace ℝ (Fin d)} (hx : IsStrictlyFeasible f x)
    {ε : ℝ} (hε : 0 < ε) (hdesc : HasLPDescent f₀ f (lMax L) Mmax x ε) :
    ε ≤ ‖∇ f₀ x‖ := by
  obtain ⟨s, hs_mem, hs_desc⟩ := hdesc
  have hMmax : 0 < Mmax := lt_of_lt_of_le hsmooth.2.2.2.1.1 hM₀_le
  have herr₀ : ‖gradError f₀ (nuStar f (lMax L) Mmax x ε) x‖ ≤ ε :=
    norm_gradError_nuStar_le hsmooth.1 hsmooth.2.2.2.1.2.1 hM₀_le
      (fun i ↦ (hsmooth.2.1 i).continuous) hsmooth.2.2.2.2.1 hMmax hε hx
  have hs_norm : ‖s‖ ≤ 1 := norm_le_one_of_mem_lpFeasibleSet hs_mem
  have hcs_err : -⟪gradError f₀ (nuStar f (lMax L) Mmax x ε) x, s⟫_ℝ ≤ ε := by
    have h1 := (neg_le_abs _).trans (abs_real_inner_le_norm
      (gradError f₀ (nuStar f (lMax L) Mmax x ε) x) s)
    have h2 : ‖gradError f₀ (nuStar f (lMax L) Mmax x ε) x‖ * ‖s‖ ≤ ε * 1 :=
      mul_le_mul herr₀ hs_norm (norm_nonneg _) hε.le
    linarith
  have hsplit : ∇ f₀ x = gradApprox f₀ (nuStar f (lMax L) Mmax x ε) x -
      gradError f₀ (nuStar f (lMax L) Mmax x ε) x := by
    rw [gradError_def]; abel
  have hinner_neg : ⟪∇ f₀ x, s⟫_ℝ ≤ -ε := by
    rw [hsplit, inner_sub_left]
    linarith
  have hcs_grad : -(‖∇ f₀ x‖ * 1) ≤ ⟪∇ f₀ x, s⟫_ℝ := by
    have h1 := (neg_le_abs _).trans (abs_real_inner_le_norm (∇ f₀ x) s)
    have h2 : ‖∇ f₀ x‖ * ‖s‖ ≤ ‖∇ f₀ x‖ * 1 :=
      mul_le_mul_of_nonneg_left hs_norm (norm_nonneg _)
    linarith
  linarith

/-- The set `lpDescentEpsSet f₀ f (lMax L) Mmax x` is bounded above by `‖∇ f₀ x‖` at any
strictly feasible point `x`. -/
theorem bddAbove_lpDescentEpsSet [NeZero d] [NeZero m]
    {f₀ : EuclideanSpace ℝ (Fin d) → ℝ} {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {L₀ M₀ Mmax : ℝ} {L M : Fin m → ℝ}
    (hsmooth : IsSzoSmooth f₀ f L₀ M₀ L M) (hM₀_le : M₀ ≤ Mmax)
    {x : EuclideanSpace ℝ (Fin d)} (hx : IsStrictlyFeasible f x) :
    BddAbove (lpDescentEpsSet f₀ f (lMax L) Mmax x) := by
  refine ⟨‖∇ f₀ x‖, fun ε hε ↦ ?_⟩
  rw [mem_lpDescentEpsSet_iff] at hε
  exact le_norm_grad_of_hasLPDescent hsmooth hM₀_le hx hε.1 hε.2

/-- Lower bound on the tightening constant when doubling fails: if `ε > 0` satisfies
`¬ HasLPDescent f₀ f (lMax L) Mmax x (2 * ε)` at strictly feasible `x`, then
`(1 / 8 : ℝ) * sSup (lpDescentEpsSet f₀ f (lMax L) Mmax x) ≤ ε`. -/
theorem eps_ge_one_eighth_sSup_of_not_hasLPDescent [NeZero d] [NeZero m]
    {f₀ : EuclideanSpace ℝ (Fin d) → ℝ} {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {L₀ M₀ Mmax : ℝ} {L M : Fin m → ℝ}
    (hsmooth : IsSzoSmooth f₀ f L₀ M₀ L M) (hM₀_le : M₀ ≤ Mmax) (hM_le : ∀ i, M i ≤ Mmax)
    {x : EuclideanSpace ℝ (Fin d)} (hx : IsStrictlyFeasible f x)
    {ε : ℝ} (hε : 0 < ε) (hnot : ¬ HasLPDescent f₀ f (lMax L) Mmax x (2 * ε)) :
    (1 / 8 : ℝ) * sSup (lpDescentEpsSet f₀ f (lMax L) Mmax x) ≤ ε := by
  have hsup_le : sSup (lpDescentEpsSet f₀ f (lMax L) Mmax x) ≤ 8 * ε := by
    by_cases hne : (lpDescentEpsSet f₀ f (lMax L) Mmax x).Nonempty
    · refine csSup_le hne fun ε' hε' ↦ ?_
      rw [mem_lpDescentEpsSet_iff] at hε'
      by_contra hgt
      push Not at hgt
      exact hnot (hasLPDescent_of_le_quarter hsmooth hM₀_le hM_le hx (by positivity)
        (by linarith) hε'.2)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
      linarith
  linarith

end Proposition1

/-! ### 2. Strict Feasibility and Sufficient Decrease Along `stepGamma` -/

section SufficientDecrease

variable {d m : ℕ}

/-- Segment strict feasibility along `stepGamma`: if `s` achieves `-2ε` sufficient descent for
`LP(x, ε)` at strictly feasible `x` (`0 < ε`), then every point `x + t • s` for
`0 ≤ t ≤ stepGamma (lMax L) Mmax ε` is strictly feasible. -/
theorem stepGamma_segment_isStrictlyFeasible [NeZero d] [NeZero m]
    {f₀ : EuclideanSpace ℝ (Fin d) → ℝ} {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {L₀ M₀ Mmax : ℝ} {L M : Fin m → ℝ}
    (hsmooth : IsSzoSmooth f₀ f L₀ M₀ L M) (hM₀_le : M₀ ≤ Mmax) (hM_le : ∀ i, M i ≤ Mmax)
    {x s : EuclideanSpace ℝ (Fin d)} {ε : ℝ} (hx : IsStrictlyFeasible f x) (hε : 0 < ε)
    (hs_mem : s ∈ lpFeasibleSet f (lMax L) Mmax x ε)
    (hs_desc : ⟪gradApprox f₀ (nuStar f (lMax L) Mmax x ε) x, s⟫_ℝ ≤ -2 * ε) :
    ∀ t ∈ Icc (0 : ℝ) (stepGamma (lMax L) Mmax ε), IsStrictlyFeasible f (x + t • s) := by
  intro τ hτ
  rcases eq_or_lt_of_le hτ.1 with rfl | hτ_pos
  · simpa using hx
  have hf_cont : ∀ i : Fin m, Continuous (f i) := fun i ↦ (hsmooth.2.1 i).continuous
  have hL : ∀ i : Fin m, IsTightLipValueOn (f i) (L i) (feasibleSet f) := hsmooth.2.2.2.2.1
  have hlMax : 0 < lMax L := lMax_pos fun i ↦ (hL i).1
  have hMmax : 0 < Mmax := lt_of_lt_of_le hsmooth.2.2.2.1.1 hM₀_le
  have hs_ne : s ≠ 0 := fun h0 ↦ by
    rw [h0, inner_zero_right] at hs_desc
    linarith
  have hs_norm : ‖s‖ ≤ 1 := norm_le_one_of_mem_lpFeasibleSet hs_mem
  have hs_norm_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs_ne
  by_contra hnot
  obtain ⟨u, hu, hseg_u, i, hfi⟩ :=
    exists_firstExit_of_not_isStrictlyFeasible hf_cont hx hnot
  set t : ℝ := u * τ
  have ht_pos : 0 < t := mul_pos hu.1 hτ_pos
  have ht_le_γ : t ≤ stepGamma (lMax L) Mmax ε := by
    calc t = u * τ := rfl
      _ ≤ 1 * τ := mul_le_mul_of_nonneg_right hu.2 hτ_pos.le
      _ = τ := one_mul _
      _ ≤ stepGamma (lMax L) Mmax ε := hτ.2
  have hseg_t : ∀ r ∈ Icc (0 : ℝ) t, x + r • s ∈ feasibleSet f := fun r hr ↦ by
    have hdiv_mem : r / τ ∈ Icc (0 : ℝ) u :=
      ⟨div_nonneg hr.1 hτ_pos.le, (div_le_iff₀ hτ_pos).mpr (by simpa [t] using hr.2)⟩
    have hpt := hseg_u (r / τ) hdiv_mem
    have heq : x + (r / τ) • ((x + τ • s) - x) = x + r • s := by
      rw [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ hτ_pos.ne']
    rwa [heq] at hpt
  have hfit : f i (x + t • s) = 0 := by
    have heq : x + u • ((x + τ • s) - x) = x + t • s := by
      rw [add_sub_cancel_left, smul_smul]
    rwa [heq] at hfi
  by_cases hi_act : i ∈ nearActiveSet f x ε
  · have hcon_lp := hs_mem.2 i hi_act
    have herr_i : ‖gradError (f i) (nuStar f (lMax L) Mmax x ε) x‖ ≤ ε :=
      norm_gradError_nuStar_le (hsmooth.2.1 i) (hsmooth.2.2.2.2.2 i).2.1 (hM_le i)
        hf_cont hL hMmax hε hx
    have hcs_err : -⟪gradError (f i) (nuStar f (lMax L) Mmax x ε) x, s⟫_ℝ ≤ ε := by
      have h1 := (neg_le_abs _).trans
        (abs_real_inner_le_norm (gradError (f i) (nuStar f (lMax L) Mmax x ε) x) s)
      have h2 : ‖gradError (f i) (nuStar f (lMax L) Mmax x ε) x‖ * ‖s‖ ≤ ε * 1 :=
        mul_le_mul herr_i hs_norm (norm_nonneg _) hε.le
      linarith
    have hgrad_le : ⟪∇ (f i) x, s⟫_ℝ ≤ -ε := by
      have hsplit : ∇ (f i) x = gradApprox (f i) (nuStar f (lMax L) Mmax x ε) x -
          gradError (f i) (nuStar f (lMax L) Mmax x ε) x := by
        rw [gradError_def]; abel
      rw [hsplit, inner_sub_left]
      linarith
    have hrem := Optimization.abs_sub_inner_gradient_le_of_gradient_lipschitzOn_segment
      ht_pos.le hseg_t (fun z _ ↦ ((hsmooth.2.1 i).differentiable one_ne_zero) z)
      (fun y₁ hy₁ y₂ hy₂ ↦
        hasLipGradOn_iff.mp (hsmooth.2.2.2.2.2 i).2.1 y₁ hy₁ y₂ hy₂)
    have hf_up : f i (x + t • s) ≤
        f i x + t * ⟪∇ (f i) x, s⟫_ℝ + (M i / 2) * t ^ 2 * ‖s‖ ^ 2 := by
      linarith [(abs_le.mp hrem).2]
    have hsq_s : ‖s‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg s]
    have hMi_nonneg : 0 ≤ M i / 2 := by linarith [(hsmooth.2.2.2.2.2 i).1]
    have hquad_bound : (M i / 2) * t ^ 2 * ‖s‖ ^ 2 ≤ (Mmax / 2) * t ^ 2 := by
      calc (M i / 2) * t ^ 2 * ‖s‖ ^ 2
          ≤ (M i / 2) * t ^ 2 * 1 := mul_le_mul_of_nonneg_left hsq_s (by positivity)
        _ = (M i / 2) * t ^ 2 := mul_one _
        _ ≤ (Mmax / 2) * t ^ 2 := mul_le_mul_of_nonneg_right (by linarith [hM_le i]) (sq_nonneg _)
    have ht_γ : t ≤ ε / (4 * (Mmax + lMax L)) := by simpa [stepGamma_def] using ht_le_γ
    have hstep_mul : (Mmax + lMax L) * t ≤ ε / 4 := by
      have hden : 0 < 4 * (Mmax + lMax L) := by linarith
      linarith [(le_div_iff₀ hden).mp ht_γ]
    have ht_Mmax : (Mmax / 2) * t ≤ ε / 4 := by
      nlinarith [hlMax]
    have hneg_rhs : -ε * t + (Mmax / 2) * t ^ 2 < 0 := by
      nlinarith [ht_pos, hε]
    have ht_inner : t * ⟪∇ (f i) x, s⟫_ℝ ≤ t * (-ε) :=
      mul_le_mul_of_nonneg_left hgrad_le ht_pos.le
    linarith [hx i]
  · rw [mem_nearActiveSet_iff, not_le] at hi_act
    have hlip := hasLipValueOn_iff.mp (hL i).2.1
      (x + t • s) (hseg_t t ⟨ht_pos.le, le_rfl⟩) x hx.mem_feasibleSet
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le] at hlip
    have hL_pos : 0 ≤ L i := (hL i).1.le
    have hbound1 : L i * (t * ‖s‖) ≤ lMax L * stepGamma (lMax L) Mmax ε := by
      calc L i * (t * ‖s‖) ≤ L i * (t * 1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs_norm ht_pos.le) hL_pos
        _ = L i * t := by rw [mul_one]
        _ ≤ lMax L * stepGamma (lMax L) Mmax ε :=
            mul_le_mul (le_lMax L i) ht_le_γ ht_pos.le hlMax.le
    have hbound2 : lMax L * stepGamma (lMax L) Mmax ε ≤ ε / 4 := by
      rw [stepGamma_def]
      have hden : 0 < 4 * (Mmax + lMax L) := by linarith
      rw [mul_div_assoc', div_le_iff₀ hden]
      nlinarith [hMmax, hε]
    linarith [(abs_le.mp hlip).2]

/-- Sufficient objective decrease and strict feasibility along `stepGamma`: if `s` achieves
`-2ε` sufficient descent for `LP(x, ε)` at strictly feasible `x` (`0 < ε`), then
`x + stepGamma (lMax L) Mmax ε • s` is strictly feasible and satisfies
`f₀ (x + stepGamma (lMax L) Mmax ε • s) - f₀ x < -(ε ^ 2) / (8 * (Mmax + lMax L))`. -/
theorem stepGamma_sufficient_decrease [NeZero d] [NeZero m]
    {f₀ : EuclideanSpace ℝ (Fin d) → ℝ} {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {L₀ M₀ Mmax : ℝ} {L M : Fin m → ℝ}
    (hsmooth : IsSzoSmooth f₀ f L₀ M₀ L M) (hM₀_le : M₀ ≤ Mmax) (hM_le : ∀ i, M i ≤ Mmax)
    {x s : EuclideanSpace ℝ (Fin d)} {ε : ℝ} (hx : IsStrictlyFeasible f x) (hε : 0 < ε)
    (hs_mem : s ∈ lpFeasibleSet f (lMax L) Mmax x ε)
    (hs_desc : ⟪gradApprox f₀ (nuStar f (lMax L) Mmax x ε) x, s⟫_ℝ ≤ -2 * ε) :
    IsStrictlyFeasible f (x + stepGamma (lMax L) Mmax ε • s) ∧
      f₀ (x + stepGamma (lMax L) Mmax ε • s) - f₀ x <
        -(ε ^ 2) / (8 * (Mmax + lMax L)) := by
  have hlMax : 0 < lMax L := lMax_pos fun i ↦ (hsmooth.2.2.2.2.1 i).1
  have hMmax : 0 < Mmax := lt_of_lt_of_le hsmooth.2.2.2.1.1 hM₀_le
  set γ : ℝ := stepGamma (lMax L) Mmax ε
  have hγ : 0 < γ := stepGamma_pos hlMax hMmax hε
  have hseg_strict := stepGamma_segment_isStrictlyFeasible hsmooth hM₀_le hM_le hx hε
    hs_mem hs_desc
  refine ⟨hseg_strict γ ⟨hγ.le, le_rfl⟩, ?_⟩
  have hseg : ∀ t ∈ Icc (0 : ℝ) γ, x + t • s ∈ feasibleSet f :=
    fun t ht ↦ (hseg_strict t ht).mem_feasibleSet
  have herr₀ : ‖gradError f₀ (nuStar f (lMax L) Mmax x ε) x‖ ≤ ε :=
    norm_gradError_nuStar_le hsmooth.1 hsmooth.2.2.2.1.2.1 hM₀_le
      (fun i ↦ (hsmooth.2.1 i).continuous) hsmooth.2.2.2.2.1 hMmax hε hx
  have hs_norm : ‖s‖ ≤ 1 := norm_le_one_of_mem_lpFeasibleSet hs_mem
  have hcs_err : -⟪gradError f₀ (nuStar f (lMax L) Mmax x ε) x, s⟫_ℝ ≤ ε := by
    have h1 := (neg_le_abs _).trans
      (abs_real_inner_le_norm (gradError f₀ (nuStar f (lMax L) Mmax x ε) x) s)
    have h2 : ‖gradError f₀ (nuStar f (lMax L) Mmax x ε) x‖ * ‖s‖ ≤ ε * 1 :=
      mul_le_mul herr₀ hs_norm (norm_nonneg _) hε.le
    linarith
  have hgrad_le : ⟪∇ f₀ x, s⟫_ℝ ≤ -ε := by
    have hsplit : ∇ f₀ x = gradApprox f₀ (nuStar f (lMax L) Mmax x ε) x -
        gradError f₀ (nuStar f (lMax L) Mmax x ε) x := by
      rw [gradError_def]; abel
    rw [hsplit, inner_sub_left]
    linarith
  have hrem := Optimization.abs_sub_inner_gradient_le_of_gradient_lipschitzOn_segment
    hγ.le hseg (fun z _ ↦ (hsmooth.1.differentiable one_ne_zero) z)
    (fun y₁ hy₁ y₂ hy₂ ↦ hasLipGradOn_iff.mp hsmooth.2.2.2.1.2.1 y₁ hy₁ y₂ hy₂)
  have hf_up : f₀ (x + γ • s) - f₀ x ≤ γ * ⟪∇ f₀ x, s⟫_ℝ + (M₀ / 2) * γ ^ 2 * ‖s‖ ^ 2 := by
    linarith [(abs_le.mp hrem).2]
  have hsq_s : ‖s‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg s]
  have hM₀_pos : 0 ≤ M₀ / 2 := by linarith [hsmooth.2.2.2.1.1]
  have hquad_lt : (M₀ / 2) * γ ^ 2 * ‖s‖ ^ 2 < 2 * (Mmax + lMax L) * γ ^ 2 := by
    have hle1 : (M₀ / 2) * γ ^ 2 * ‖s‖ ^ 2 ≤ (M₀ / 2) * γ ^ 2 := by
      simpa using mul_le_mul_of_nonneg_left hsq_s (by positivity : 0 ≤ (M₀ / 2) * γ ^ 2)
    have hcoeff : M₀ / 2 < 2 * (Mmax + lMax L) := by linarith
    have hlt2 : (M₀ / 2) * γ ^ 2 < 2 * (Mmax + lMax L) * γ ^ 2 :=
      mul_lt_mul_of_pos_right hcoeff (sq_pos_of_pos hγ)
    exact hle1.trans_lt hlt2
  have hlin : γ * ⟪∇ f₀ x, s⟫_ℝ ≤ -ε * γ := by
    nlinarith [mul_le_mul_of_nonneg_left hgrad_le hγ.le]
  have hid : -ε * γ + 2 * (Mmax + lMax L) * γ ^ 2 = -(ε ^ 2) / (8 * (Mmax + lMax L)) := by
    have hsum_ne : Mmax + lMax L ≠ 0 := by linarith
    rw [show γ = ε / (4 * (Mmax + lMax L)) from stepGamma_def (lMax L) Mmax ε]
    field_simp [hsum_ne]
    ring
  linarith

end SufficientDecrease

end Papers.arxiv_2304_01797

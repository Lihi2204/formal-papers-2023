module

public import Papers.arxiv_2307_04581.SemiDiscreteODE

/-!
# Numerical Test Problems, Refinement Error Norms, and Symmetry Analysis

Formalizes Section 3 (`Numerical Examples and Applications`) of Hazrat Ali, Nilormy Gupta Trisha,
and Md. Shafiqul Islam, *Galerkin-Bernstein Approximations of the System of Time Dependent
Nonlinear Parabolic PDEs* (`arXiv:2307.04581`): continuous and discrete time-refinement error norms,
spatial reflection symmetry of the modified Bernstein basis and Galerkin projections, and the full
analytical structure of Test Problem 1 (Manaa et al. system) and Test Problem 2 (Gray-Scott model).

## Main declarations

- Refinement error norms: `Papers.arxiv_2307_04581.l2RefinementNorm`,
  `Papers.arxiv_2307_04581.linfRefinementNorm`,
  `Papers.arxiv_2307_04581.discreteL2RefinementNorm`,
  `Papers.arxiv_2307_04581.discreteLinfRefinementNorm` (each with `_def`, `_nonneg`, `_self`,
  `_comm`), `Papers.arxiv_2307_04581.l2RefinementNorm_le_sqrt_len_mul_linfRefinementNorm`,
  `Papers.arxiv_2307_04581.discreteLinfRefinementNorm_le_discreteL2RefinementNorm`,
  `Papers.arxiv_2307_04581.discreteL2RefinementNorm_le_sqrt_card_mul_discreteLinfRefinementNorm`,
  `Papers.arxiv_2307_04581.l2RefinementNorm_trialApprox_eq`, and
  `Papers.arxiv_2307_04581.l2RefinementNorm_trialApprox_eq_zero_iff`.
- Spatial reflection symmetry: `Papers.arxiv_2307_04581.modifiedBernstein_reflect`,
  `Papers.arxiv_2307_04581.trialApprox_reflect_of_symm`,
  `Papers.arxiv_2307_04581.massMatrix_rev_rev`,
  `Papers.arxiv_2307_04581.initLoadVec_rev_of_symm`, and
  `Papers.arxiv_2307_04581.initProjection_rev_eq_of_symm`.
- Test Problem 1 (Manaa et al. system): `Papers.arxiv_2307_04581.testProb1InitM`,
  `Papers.arxiv_2307_04581.testProb1InitN` (`_def`, `_apply`, `_left`, `_right`, `_reflect`,
  `continuous_*`, interior bounds), `Papers.arxiv_2307_04581.testProb1ResidualM`,
  `Papers.arxiv_2307_04581.testProb1ResidualN` (`_def`, `_apply`, `_eq_residualTwo`,
  `_eq_residualOne`), `Papers.arxiv_2307_04581.integral_residuals_testProb1_iff_ode`,
  `Papers.arxiv_2307_04581.posDef_testProb1_massMatrix`,
  `Papers.arxiv_2307_04581.posDef_testProb1_stiffnessOne`,
  `Papers.arxiv_2307_04581.posDef_testProb1_stiffnessTwo`,
  `Papers.arxiv_2307_04581.existsUnique_testProb1_initProjectionM`,
  `Papers.arxiv_2307_04581.existsUnique_testProb1_initProjectionN`, and
  `Papers.arxiv_2307_04581.testProb1_wellPosed_six`.
- Test Problem 2 (Gray-Scott model): `Papers.arxiv_2307_04581.testProb2InitM`,
  `Papers.arxiv_2307_04581.testProb2InitN` (`_def`, `_apply`, `_left`, `_right`, `_neg`, `_zero`,
  `_mem_Icc`, `continuous_*`), `Papers.arxiv_2307_04581.loadVecOne_testProb2_eq_zero`,
  `Papers.arxiv_2307_04581.loadVecTwo_testProb2_apply`,
  `Papers.arxiv_2307_04581.testProb2_residuals_iff_ode`,
  `Papers.arxiv_2307_04581.posDef_testProb2_massMatrix`,
  `Papers.arxiv_2307_04581.posDef_testProb2_stiffnessOne`,
  `Papers.arxiv_2307_04581.posDef_testProb2_stiffnessTwo`,
  `Papers.arxiv_2307_04581.existsUnique_testProb2_initProjectionM`,
  `Papers.arxiv_2307_04581.existsUnique_testProb2_initProjectionN`,
  `Papers.arxiv_2307_04581.testProb2_wellPosed_six`, and
  `Papers.arxiv_2307_04581.testProb2_trivialEquilibrium_residuals_zero`.

## Source correspondence

From `main.tex` (Section 3, lines 265-616):
- Lines 266-271: time-refinement $L_2$ and $L_\infty$ error norms (`l2RefinementNorm`,
  `linfRefinementNorm`, `discreteL2RefinementNorm`, `discreteLinfRefinementNorm`).
- `eq:4.1`, `eq:4.2`, `eq:4.3` (lines 273-308): Test Problem 1 PDE system, boundary/initial data,
  component-swap equivalence to the Section 2 canonical system, and $m = 6$ well-posedness.
- `eq:4.5`, `eq:4.6`, `eq:4.7` (lines 484-560): Test Problem 2 Gray-Scott PDE system,
  boundary/initial data, simplified load vectors, $m = 6$ well-posedness, and equilibrium state.

## Formalization Notes

Minor cross-reference and typographical slips in Section 3 of
`main.tex`:
- Line 284 (`eq:4.1`) swaps the roles of $(M, N)$ and the sign of $f(M, N) = M^2 N$ relative to
  Section 2 (`eq:3.1`) and Test Problem 2 (`eq:4.5`). Under the component swap
  $(M, N) \mapsto (N, M)$ with $f(u, v) = u v^2$, `eq:4.1` matches `eq:3.1` verbatim and satisfies
  the affine-in-first-slot splitting condition (`integral_residuals_testProb1_iff_ode`).
- Line 307 cites `(\ref{eq:4.2})` (the boundary conditions) when referring to the initial
  conditions `(\ref{eq:4.3})`.
- Line 521 refers to `(\ref{eq:4.1})` when introducing tabulated approximations for Test Problem 2
  `(\ref{eq:4.5})`, and line 613 repeats the `[0, 2] \times [0, 2]` / `(\ref{eq:4.1})` caption
  text from Figure `fig:1m`.
- Line 407 prints `-1.08650` instead of `1.08650` in the tabulated values of $N(x, 1)$ at
  $x = 1.4$ (which violates the verified positivity $N_0 > 1$ and spatial reflection symmetry).
-/

@[expose] public section

namespace Papers.arxiv_2307_04581

open PaperLib.NumericalAnalysis
open scoped Matrix

section RefinementNorms

/-- Continuous $L^2([a, b])$ time-refinement error norm
$\|u - v\|_{L^2([a, b])} = \bigl(\int_a^b (u(x) - v(x))^2\,\mathrm{d}x\bigr)^{1/2}$. -/
noncomputable def l2RefinementNorm (a b : ℝ) (u v : ℝ → ℝ) : ℝ :=
  Real.sqrt (∫ x in a..b, (u x - v x) ^ 2)

/-- Definitional unfolding of `Papers.arxiv_2307_04581.l2RefinementNorm`. -/
lemma l2RefinementNorm_def (a b : ℝ) (u v : ℝ → ℝ) :
    l2RefinementNorm a b u v = Real.sqrt (∫ x in a..b, (u x - v x) ^ 2) := rfl

/-- Nonnegativity of `l2RefinementNorm a b u v`. -/
theorem l2RefinementNorm_nonneg (a b : ℝ) (u v : ℝ → ℝ) : 0 ≤ l2RefinementNorm a b u v :=
  Real.sqrt_nonneg _

/-- Vanishing of `l2RefinementNorm a b u u` on equal functions. -/
@[simp, grind =]
theorem l2RefinementNorm_self (a b : ℝ) (u : ℝ → ℝ) : l2RefinementNorm a b u u = 0 := by
  rw [l2RefinementNorm_def]
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    intervalIntegral.integral_zero, Real.sqrt_zero]

/-- Symmetry `l2RefinementNorm a b u v = l2RefinementNorm a b v u`. -/
theorem l2RefinementNorm_comm (a b : ℝ) (u v : ℝ → ℝ) :
    l2RefinementNorm a b u v = l2RefinementNorm a b v u := by
  rw [l2RefinementNorm_def, l2RefinementNorm_def]
  simp_rw [show ∀ x : ℝ, (u x - v x) ^ 2 = (v x - u x) ^ 2 from fun x ↦ by ring]

/-- Continuous $L^\infty([a, b])$ time-refinement error norm
$\|u - v\|_{L^\infty([a, b])} = \sup_{x \in [a, b]} |u(x) - v(x)|$. -/
noncomputable def linfRefinementNorm (a b : ℝ) (u v : ℝ → ℝ) : ℝ :=
  sSup ((fun x ↦ |u x - v x|) '' Set.Icc a b)

/-- Definitional unfolding of `Papers.arxiv_2307_04581.linfRefinementNorm`. -/
lemma linfRefinementNorm_def (a b : ℝ) (u v : ℝ → ℝ) :
    linfRefinementNorm a b u v = sSup ((fun x ↦ |u x - v x|) '' Set.Icc a b) := rfl

private lemma bddAbove_abs_sub_Icc {a b : ℝ} {u v : ℝ → ℝ}
    (hu : ContinuousOn u (Set.Icc a b)) (hv : ContinuousOn v (Set.Icc a b)) :
    BddAbove ((fun x ↦ |u x - v x|) '' Set.Icc a b) :=
  (isCompact_Icc.image_of_continuousOn (hu.sub hv).abs).bddAbove

/-- Nonnegativity of `linfRefinementNorm a b u v` for $a \le b$ and continuous $u, v$ on
$[a, b]$. -/
theorem linfRefinementNorm_nonneg {a b : ℝ} (hab : a ≤ b) {u v : ℝ → ℝ}
    (hu : ContinuousOn u (Set.Icc a b)) (hv : ContinuousOn v (Set.Icc a b)) :
    0 ≤ linfRefinementNorm a b u v := by
  rw [linfRefinementNorm_def]
  exact (abs_nonneg _).trans
    (le_csSup (bddAbove_abs_sub_Icc hu hv) ⟨a, Set.left_mem_Icc.mpr hab, rfl⟩)

/-- Vanishing of `linfRefinementNorm a b u u` on equal functions when $a \le b$. -/
@[simp, grind =]
theorem linfRefinementNorm_self {a b : ℝ} (hab : a ≤ b) (u : ℝ → ℝ) :
    linfRefinementNorm a b u u = 0 := by
  rw [linfRefinementNorm_def]
  have himg : ((fun x ↦ |u x - u x|) '' Set.Icc a b) = {0} := by
    ext y
    simp only [sub_self, abs_zero, Set.mem_image, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, hy⟩ ↦ hy.symm, fun hy ↦ ⟨a, Set.left_mem_Icc.mpr hab, hy.symm⟩⟩
  rw [himg, csSup_singleton]

/-- Symmetry `linfRefinementNorm a b u v = linfRefinementNorm a b v u`. -/
theorem linfRefinementNorm_comm (a b : ℝ) (u v : ℝ → ℝ) :
    linfRefinementNorm a b u v = linfRefinementNorm a b v u := by
  rw [linfRefinementNorm_def, linfRefinementNorm_def]
  simp_rw [abs_sub_comm]

/-- Discrete $\ell^2$ refinement error norm $\bigl(\sum_{i = 0}^{k - 1} (u_i - v_i)^2\bigr)^{1/2}$
on a finite sample grid `Fin k → ℝ`. -/
noncomputable def discreteL2RefinementNorm {k : ℕ} (u v : Fin k → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin k, (u i - v i) ^ 2)

/-- Definitional unfolding of `Papers.arxiv_2307_04581.discreteL2RefinementNorm`. -/
lemma discreteL2RefinementNorm_def {k : ℕ} (u v : Fin k → ℝ) :
    discreteL2RefinementNorm u v = Real.sqrt (∑ i : Fin k, (u i - v i) ^ 2) := rfl

/-- Nonnegativity of `discreteL2RefinementNorm u v`. -/
theorem discreteL2RefinementNorm_nonneg {k : ℕ} (u v : Fin k → ℝ) :
    0 ≤ discreteL2RefinementNorm u v :=
  Real.sqrt_nonneg _

/-- Vanishing of `discreteL2RefinementNorm u u` on equal grid vectors. -/
@[simp, grind =]
theorem discreteL2RefinementNorm_self {k : ℕ} (u : Fin k → ℝ) :
    discreteL2RefinementNorm u u = 0 := by
  rw [discreteL2RefinementNorm_def]
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero, Real.sqrt_zero]

/-- Symmetry `discreteL2RefinementNorm u v = discreteL2RefinementNorm v u`. -/
theorem discreteL2RefinementNorm_comm {k : ℕ} (u v : Fin k → ℝ) :
    discreteL2RefinementNorm u v = discreteL2RefinementNorm v u := by
  rw [discreteL2RefinementNorm_def, discreteL2RefinementNorm_def]
  simp_rw [show ∀ i : Fin k, (u i - v i) ^ 2 = (v i - u i) ^ 2 from fun i ↦ by ring]

/-- Discrete $\ell^\infty$ refinement error norm `‖u - v‖` on a finite sample grid `Fin k → ℝ`.
-/
noncomputable def discreteLinfRefinementNorm {k : ℕ} (u v : Fin k → ℝ) : ℝ :=
  ‖u - v‖

/-- Definitional unfolding of `Papers.arxiv_2307_04581.discreteLinfRefinementNorm`. -/
lemma discreteLinfRefinementNorm_def {k : ℕ} (u v : Fin k → ℝ) :
    discreteLinfRefinementNorm u v = ‖u - v‖ := rfl

/-- Nonnegativity of `discreteLinfRefinementNorm u v`. -/
theorem discreteLinfRefinementNorm_nonneg {k : ℕ} (u v : Fin k → ℝ) :
    0 ≤ discreteLinfRefinementNorm u v :=
  norm_nonneg _

/-- Vanishing of `discreteLinfRefinementNorm u u` on equal grid vectors. -/
@[simp, grind =]
theorem discreteLinfRefinementNorm_self {k : ℕ} (u : Fin k → ℝ) :
    discreteLinfRefinementNorm u u = 0 := by
  rw [discreteLinfRefinementNorm_def, sub_self, norm_zero]

/-- Symmetry `discreteLinfRefinementNorm u v = discreteLinfRefinementNorm v u`. -/
theorem discreteLinfRefinementNorm_comm {k : ℕ} (u v : Fin k → ℝ) :
    discreteLinfRefinementNorm u v = discreteLinfRefinementNorm v u := by
  rw [discreteLinfRefinementNorm_def, discreteLinfRefinementNorm_def, norm_sub_rev]

/-- Continuous $L^2$-to-$L^\infty$ norm comparison on $[a, b]$ ($a \le b$):
$\|u - v\|_{L^2([a, b])} \le \sqrt{b - a}\,\|u - v\|_{L^\infty([a, b])}$. -/
theorem l2RefinementNorm_le_sqrt_len_mul_linfRefinementNorm {a b : ℝ} (hab : a ≤ b)
    {u v : ℝ → ℝ} (hu : ContinuousOn u (Set.Icc a b)) (hv : ContinuousOn v (Set.Icc a b)) :
    l2RefinementNorm a b u v ≤ Real.sqrt (b - a) * linfRefinementNorm a b u v := by
  let M : ℝ := linfRefinementNorm a b u v
  have hM_nonneg : 0 ≤ M := linfRefinementNorm_nonneg hab hu hv
  have hbdd := bddAbove_abs_sub_Icc hu hv
  have hpt : ∀ x ∈ Set.Icc a b, (u x - v x) ^ 2 ≤ M ^ 2 := fun x hx ↦ by
    have hle : |u x - v x| ≤ M := by
      rw [show M = sSup ((fun y ↦ |u y - v y|) '' Set.Icc a b) from linfRefinementNorm_def a b u v]
      exact le_csSup hbdd ⟨x, hx, rfl⟩
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hle 2
  have hint_sq : IntervalIntegrable (fun x ↦ (u x - v x) ^ 2) MeasureTheory.volume a b :=
    ((hu.sub hv).pow 2).intervalIntegrable_of_Icc hab
  have hint_c : IntervalIntegrable (fun _ : ℝ ↦ M ^ 2) MeasureTheory.volume a b :=
    continuousOn_const.intervalIntegrable_of_Icc hab
  have hint_le : ∫ x in a..b, (u x - v x) ^ 2 ≤ (b - a) * M ^ 2 := by
    calc
      ∫ x in a..b, (u x - v x) ^ 2
          ≤ ∫ _x in a..b, M ^ 2 := intervalIntegral.integral_mono_on hab hint_sq hint_c hpt
      _ = (b - a) * M ^ 2 := by simp only [intervalIntegral.integral_const, smul_eq_mul]
  rw [l2RefinementNorm_def]
  calc
    Real.sqrt (∫ x in a..b, (u x - v x) ^ 2)
        ≤ Real.sqrt ((b - a) * M ^ 2) := Real.sqrt_le_sqrt hint_le
    _ = Real.sqrt (b - a) * Real.sqrt (M ^ 2) := Real.sqrt_mul (sub_nonneg.mpr hab) _
    _ = Real.sqrt (b - a) * M := by rw [Real.sqrt_sq hM_nonneg]

/-- Discrete $\ell^\infty \le \ell^2$ refinement norm inequality on `Fin k → ℝ`. -/
theorem discreteLinfRefinementNorm_le_discreteL2RefinementNorm {k : ℕ} (u v : Fin k → ℝ) :
    discreteLinfRefinementNorm u v ≤ discreteL2RefinementNorm u v := by
  rw [discreteLinfRefinementNorm_def, discreteL2RefinementNorm_def,
    pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro i
  rw [Pi.sub_apply, Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt
    (Finset.single_le_sum (fun j _ ↦ sq_nonneg (u j - v j)) (Finset.mem_univ i))

/-- Discrete $\ell^2 \le \sqrt{k}\,\ell^\infty$ refinement norm inequality on `Fin k → ℝ`. -/
theorem discreteL2RefinementNorm_le_sqrt_card_mul_discreteLinfRefinementNorm {k : ℕ}
    (u v : Fin k → ℝ) :
    discreteL2RefinementNorm u v ≤ Real.sqrt k * discreteLinfRefinementNorm u v := by
  rw [discreteL2RefinementNorm_def, discreteLinfRefinementNorm_def]
  have hsum : ∑ i : Fin k, (u i - v i) ^ 2 ≤ (k : ℝ) * ‖u - v‖ ^ 2 := by
    calc
      ∑ i : Fin k, (u i - v i) ^ 2
          ≤ ∑ _i : Fin k, ‖u - v‖ ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hi : |u i - v i| ≤ ‖u - v‖ := by
              simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (u - v) i
            simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hi 2
      _ = (k : ℝ) * ‖u - v‖ ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc
    Real.sqrt (∑ i : Fin k, (u i - v i) ^ 2)
        ≤ Real.sqrt ((k : ℝ) * ‖u - v‖ ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt k * Real.sqrt (‖u - v‖ ^ 2) := Real.sqrt_mul (Nat.cast_nonneg k) _
    _ = Real.sqrt k * ‖u - v‖ := by rw [Real.sqrt_sq (norm_nonneg _)]

/-- Mass-matrix quadratic form representation of the $L^2([a, b])$ refinement norm between two
modified Bernstein trial approximations sharing the boundary value $\theta_0$ ($a \le b$). -/
theorem l2RefinementNorm_trialApprox_eq {a b : ℝ} (hab : a ≤ b) (θ₀ : ℝ) (m : ℕ)
    (c₁ c₂ : Fin (m + 1) → ℝ → ℝ) (t : ℝ) :
    l2RefinementNorm a b (fun x ↦ trialApprox θ₀ a b m c₁ x t)
        (fun x ↦ trialApprox θ₀ a b m c₂ x t) =
      Real.sqrt
        (dotProduct (fun j ↦ c₁ j t - c₂ j t)
          (massMatrix a b m *ᵥ (fun j ↦ c₁ j t - c₂ j t))) := by
  rw [l2RefinementNorm_def, massMatrix_def,
    dotProduct_modifiedBernsteinGram_mulVec_self hab m (fun j ↦ c₁ j t - c₂ j t)]
  congr 1
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [trialApprox_def, trialApprox_def]
  have hdiff :
      (θ₀ + ∑ j : Fin (m + 1), c₁ j t * modifiedBernstein a b m j x) -
          (θ₀ + ∑ j : Fin (m + 1), c₂ j t * modifiedBernstein a b m j x) =
        ∑ j : Fin (m + 1), (c₁ j t - c₂ j t) * modifiedBernstein a b m j x := by
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hdiff]

/-- Non-degeneracy of the $L^2([a, b])$ refinement norm on modified Bernstein trial spaces when
$a < b$: two approximations agree in $L^2([a, b])$ iff all coefficient vectors match at time $t$.
-/
theorem l2RefinementNorm_trialApprox_eq_zero_iff {a b : ℝ} (hab : a < b) (θ₀ : ℝ) (m : ℕ)
    (c₁ c₂ : Fin (m + 1) → ℝ → ℝ) (t : ℝ) :
    l2RefinementNorm a b (fun x ↦ trialApprox θ₀ a b m c₁ x t)
        (fun x ↦ trialApprox θ₀ a b m c₂ x t) = 0 ↔
      ∀ j : Fin (m + 1), c₁ j t = c₂ j t := by
  let w : Fin (m + 1) → ℝ := fun j ↦ c₁ j t - c₂ j t
  have hnonneg : 0 ≤ dotProduct w (massMatrix a b m *ᵥ w) := by
    rw [massMatrix_def]
    simpa only [star_trivial] using
      (modifiedBernsteinGram_posSemidef hab.le m).dotProduct_mulVec_nonneg w
  rw [l2RefinementNorm_trialApprox_eq hab.le, Real.sqrt_eq_zero hnonneg]
  constructor
  · intro hdot j
    have hw0 : w = 0 := by
      by_contra hw
      have hpos : 0 < dotProduct w (massMatrix a b m *ᵥ w) := by
        rw [massMatrix_def]
        simpa only [star_trivial] using
          (posDef_modifiedBernsteinGram hab m).dotProduct_mulVec_pos hw
      linarith
    exact sub_eq_zero.mp (congrFun hw0 j)
  · intro heq
    have hw0 : w = 0 := funext fun j ↦ sub_eq_zero.mpr (heq j)
    rw [hw0, zero_dotProduct]

end RefinementNorms

section SpatialSymmetry

/-- Spatial reflection symmetry $B_{m - j, m}(a + b - x) = B_{j, m}(x)$ of the modified
Bernstein basis on $[a, b]$ ($a < b$). -/
theorem modifiedBernstein_reflect {a b : ℝ} (hab : a < b) (m : ℕ) (j : Fin (m + 1)) (x : ℝ) :
    modifiedBernstein a b m (Fin.rev j) (a + b - x) = modifiedBernstein a b m j x := by
  have hj_le : j.val ≤ m := Nat.lt_succ_iff.mp j.isLt
  have hrev_val : (Fin.rev j : ℕ) = m - j.val := by have hadd := j.add_rev_cast; omega
  have hrev_le : (Fin.rev j : ℕ) ≤ m := by omega
  rw [modifiedBernstein_apply hab hrev_le, modifiedBernstein_apply hab hj_le, hrev_val,
    Nat.choose_symm hj_le, Nat.sub_sub_self hj_le,
    show a + b - x - a = b - x by ring, show b - (a + b - x) = x - a by ring]
  ring

/-- Spatial reflection symmetry of `trialApprox` when the coefficient vector is palindromic
($c_{\mathrm{rev}\, j}(t) = c_j(t)$). -/
theorem trialApprox_reflect_of_symm {a b : ℝ} (hab : a < b) (θ₀ : ℝ) (m : ℕ)
    {c : Fin (m + 1) → ℝ → ℝ} {t : ℝ}
    (hsymm : ∀ j : Fin (m + 1), c (Fin.rev j) t = c j t) (x : ℝ) :
    trialApprox θ₀ a b m c (a + b - x) t = trialApprox θ₀ a b m c x t := by
  rw [trialApprox_def, trialApprox_def]
  congr 1
  rw [← Equiv.sum_comp Fin.revPerm
    (fun j : Fin (m + 1) ↦ c j t * modifiedBernstein a b m j (a + b - x))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Fin.revPerm_apply]
  rw [hsymm j, modifiedBernstein_reflect hab m j x]

private lemma integral_comp_add_sub (a b : ℝ) (g : ℝ → ℝ) :
    ∫ x in a..b, g (a + b - x) = ∫ x in a..b, g x := by
  rw [intervalIntegral.integral_comp_sub_left g (a + b),
    show a + b - b = a by ring, show a + b - a = b by ring]

/-- Centrosymmetry of the Galerkin mass matrix on $[a, b]$ ($a < b$):
$C_{\mathrm{rev}\,i,\,\mathrm{rev}\,j} = C_{i, j}$. -/
theorem massMatrix_rev_rev {a b : ℝ} (hab : a < b) (m : ℕ) (i j : Fin (m + 1)) :
    massMatrix a b m (Fin.rev i) (Fin.rev j) = massMatrix a b m i j := by
  rw [massMatrix_apply, massMatrix_apply,
    ← integral_comp_add_sub a b
      (fun x ↦ modifiedBernstein a b m (Fin.rev j) x * modifiedBernstein a b m (Fin.rev i) x)]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [modifiedBernstein_reflect hab m j x, modifiedBernstein_reflect hab m i x]

/-- Reflection symmetry of the Galerkin initial-condition load vector when the initial datum
$M_0$ is symmetric about the midpoint $(a + b) / 2$ on $[a, b]$ ($a < b$). -/
theorem initLoadVec_rev_of_symm {a b : ℝ} (hab : a < b) (θ₀ : ℝ) {M₀ : ℝ → ℝ} (m : ℕ)
    (hsymm : ∀ x ∈ Set.Icc a b, M₀ (a + b - x) = M₀ x) (i : Fin (m + 1)) :
    initLoadVec a b θ₀ M₀ m (Fin.rev i) = initLoadVec a b θ₀ M₀ m i := by
  rw [initLoadVec_apply, initLoadVec_apply]
  have hI1 :
      ∫ x in a..b, M₀ x * modifiedBernstein a b m (Fin.rev i) x =
        ∫ x in a..b, M₀ x * modifiedBernstein a b m i x := by
    rw [← integral_comp_add_sub a b (fun x ↦ M₀ x * modifiedBernstein a b m (Fin.rev i) x)]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [hsymm x (Set.uIcc_of_le hab.le ▸ hx), modifiedBernstein_reflect hab m i x]
  have hI2 :
      ∫ x in a..b, θ₀ * modifiedBernstein a b m (Fin.rev i) x =
        ∫ x in a..b, θ₀ * modifiedBernstein a b m i x := by
    rw [← integral_comp_add_sub a b (fun x ↦ θ₀ * modifiedBernstein a b m (Fin.rev i) x)]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [modifiedBernstein_reflect hab m i x]
  rw [hI1, hI2]

/-- Palindromic symmetry of the unique Galerkin $L^2([a, b])$ initial-projection coefficient
vector $c_0$ whenever $M_0(a + b - x) = M_0(x)$ on $[a, b]$ ($a < b$). -/
theorem initProjection_rev_eq_of_symm {a b : ℝ} (hab : a < b) (θ₀ : ℝ) {M₀ : ℝ → ℝ} (m : ℕ)
    (hsymm : ∀ x ∈ Set.Icc a b, M₀ (a + b - x) = M₀ x) {c₀ : Fin (m + 1) → ℝ}
    (hc₀ : massMatrix a b m *ᵥ c₀ = initLoadVec a b θ₀ M₀ m) :
    ∀ j : Fin (m + 1), c₀ (Fin.rev j) = c₀ j := by
  let c₀Rev : Fin (m + 1) → ℝ := fun j ↦ c₀ (Fin.rev j)
  have hsolRev : massMatrix a b m *ᵥ c₀Rev = initLoadVec a b θ₀ M₀ m := by
    ext i
    simp only [Matrix.mulVec, dotProduct, c₀Rev]
    rw [← Equiv.sum_comp Fin.revPerm (fun j : Fin (m + 1) ↦ massMatrix a b m i j * c₀ (Fin.rev j))]
    have hsum :
        ∑ j : Fin (m + 1), massMatrix a b m i (Fin.revPerm j) * c₀ (Fin.rev (Fin.revPerm j)) =
          ∑ j : Fin (m + 1), massMatrix a b m (Fin.rev i) j * c₀ j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Fin.revPerm_apply, Fin.rev_rev]
      rw [← massMatrix_rev_rev hab m (Fin.rev i) j, Fin.rev_rev]
    rw [hsum]
    have hi : (massMatrix a b m *ᵥ c₀) (Fin.rev i) = initLoadVec a b θ₀ M₀ m (Fin.rev i) :=
      congrFun hc₀ (Fin.rev i)
    simp only [Matrix.mulVec, dotProduct] at hi
    rw [hi, initLoadVec_rev_of_symm hab θ₀ m hsymm i]
  have heq : c₀Rev = c₀ :=
    (posDef_modifiedBernsteinGram hab m).mulVec_injective
      (by rw [← massMatrix_def, hsolRev, hc₀])
  exact congrFun heq

end SpatialSymmetry

section GrayScottBoundaryHelpers

private lemma loadVecOne_one_zero_grayScott_eq_zero (a b p : ℝ) (m : ℕ)
    (c d : Fin (m + 1) → ℝ) :
    loadVecOne a b p 1 0 grayScottGamma m c d = 0 := by
  ext i
  rw [loadVecOne_apply, Pi.zero_apply]
  simp only [grayScottGamma_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, zero_mul, intervalIntegral.integral_zero, neg_zero, zero_add, mul_one, sub_self]

private lemma loadVecTwo_one_zero_grayScott_apply (a b p q : ℝ) (m : ℕ)
    (d : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    loadVecTwo a b p q 1 0 grayScottPi m d i =
      ∫ x in a..b,
        (∑ l : Fin (m + 1), d l * modifiedBernstein a b m l x) ^ 2 *
          modifiedBernstein a b m i x := by
  rw [loadVecTwo_apply]
  simp only [grayScottPi_apply, zero_add, one_mul, mul_zero, zero_mul,
    intervalIntegral.integral_zero, sub_zero]

end GrayScottBoundaryHelpers

section TestProblem1

/-- Initial concentration $M_0(x) = 0.01 \sin(\pi (x - 2) / 2)$ for Test Problem 1 on $[0, 2]$.
-/
noncomputable def testProb1InitM (x : ℝ) : ℝ :=
  (1 / 100 : ℝ) * Real.sin (Real.pi * (x - 2) / 2)

/-- Definitional unfolding of `Papers.arxiv_2307_04581.testProb1InitM`. -/
lemma testProb1InitM_def :
    testProb1InitM = fun x ↦ (1 / 100 : ℝ) * Real.sin (Real.pi * (x - 2) / 2) := rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2307_04581.testProb1InitM`. -/
@[simp, grind =]
theorem testProb1InitM_apply (x : ℝ) :
    testProb1InitM x = (1 / 100 : ℝ) * Real.sin (Real.pi * (x - 2) / 2) := rfl

/-- Initial concentration $N_0(x) = 1 - 0.12 \sin(\pi (x - 2) / 2)$ for Test Problem 1 on
$[0, 2]$. -/
noncomputable def testProb1InitN (x : ℝ) : ℝ :=
  1 - (12 / 100 : ℝ) * Real.sin (Real.pi * (x - 2) / 2)

/-- Definitional unfolding of `Papers.arxiv_2307_04581.testProb1InitN`. -/
lemma testProb1InitN_def :
    testProb1InitN = fun x ↦ 1 - (12 / 100 : ℝ) * Real.sin (Real.pi * (x - 2) / 2) := rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2307_04581.testProb1InitN`. -/
@[simp, grind =]
theorem testProb1InitN_apply (x : ℝ) :
    testProb1InitN x = 1 - (12 / 100 : ℝ) * Real.sin (Real.pi * (x - 2) / 2) := rfl

private lemma sin_testProb1_reflect (x : ℝ) :
    Real.sin (Real.pi * (2 - x - 2) / 2) = Real.sin (Real.pi * (x - 2) / 2) := by
  have harg : Real.pi * (2 - x - 2) / 2 = -(Real.pi * (x - 2) / 2 + Real.pi) := by ring
  rw [harg, Real.sin_neg, Real.sin_add_pi, neg_neg]

/-- Left-endpoint boundary compatibility `testProb1InitM 0 = 0`. -/
theorem testProb1InitM_left : testProb1InitM 0 = 0 := by
  rw [testProb1InitM_apply, show Real.pi * ((0 : ℝ) - 2) / 2 = -Real.pi by ring,
    Real.sin_neg, Real.sin_pi, neg_zero, mul_zero]

/-- Right-endpoint boundary compatibility `testProb1InitM 2 = 0`. -/
theorem testProb1InitM_right : testProb1InitM 2 = 0 := by
  rw [testProb1InitM_apply, show Real.pi * ((2 : ℝ) - 2) / 2 = 0 by ring, Real.sin_zero, mul_zero]

/-- Left-endpoint boundary compatibility `testProb1InitN 0 = 1`. -/
theorem testProb1InitN_left : testProb1InitN 0 = 1 := by
  rw [testProb1InitN_apply, show Real.pi * ((0 : ℝ) - 2) / 2 = -Real.pi by ring,
    Real.sin_neg, Real.sin_pi, neg_zero, mul_zero, sub_zero]

/-- Right-endpoint boundary compatibility `testProb1InitN 2 = 1`. -/
theorem testProb1InitN_right : testProb1InitN 2 = 1 := by
  rw [testProb1InitN_apply, show Real.pi * ((2 : ℝ) - 2) / 2 = 0 by ring,
    Real.sin_zero, mul_zero, sub_zero]

/-- Spatial reflection symmetry `testProb1InitM (2 - x) = testProb1InitM x` about $x = 1$. -/
theorem testProb1InitM_reflect (x : ℝ) : testProb1InitM (2 - x) = testProb1InitM x := by
  rw [testProb1InitM_apply, testProb1InitM_apply, sin_testProb1_reflect]

/-- Spatial reflection symmetry `testProb1InitN (2 - x) = testProb1InitN x` about $x = 1$. -/
theorem testProb1InitN_reflect (x : ℝ) : testProb1InitN (2 - x) = testProb1InitN x := by
  rw [testProb1InitN_apply, testProb1InitN_apply, sin_testProb1_reflect]

/-- Global continuity of `testProb1InitM` on $\mathbb{R}$. -/
theorem continuous_testProb1InitM : Continuous testProb1InitM := by
  rw [testProb1InitM_def]
  exact continuous_const.mul (Real.continuous_sin.comp
    ((continuous_const.mul (continuous_id.sub continuous_const)).div_const 2))

/-- Global continuity of `testProb1InitN` on $\mathbb{R}$. -/
theorem continuous_testProb1InitN : Continuous testProb1InitN := by
  rw [testProb1InitN_def]
  exact continuous_const.sub (continuous_const.mul (Real.continuous_sin.comp
    ((continuous_const.mul (continuous_id.sub continuous_const)).div_const 2)))

private lemma sin_testProb1_neg_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo 0 2) :
    Real.sin (Real.pi * (x - 2) / 2) < 0 := by
  have hneg : Real.pi * (x - 2) / 2 < 0 := by
    have hx2 : x - 2 < 0 := sub_neg.mpr hx.2
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg Real.pi_pos hx2) two_pos
  have hgt : -Real.pi < Real.pi * (x - 2) / 2 := by
    have hdiff : 0 < Real.pi * (x - 2) / 2 - (-Real.pi) := by
      rw [show Real.pi * (x - 2) / 2 - (-Real.pi) = Real.pi * x / 2 by ring]
      exact div_pos (mul_pos Real.pi_pos hx.1) two_pos
    linarith
  exact Real.sin_neg_of_neg_of_neg_pi_lt hneg hgt

/-- Interior negativity `testProb1InitM x < 0` on $(0, 2)$. -/
theorem testProb1InitM_neg_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo 0 2) : testProb1InitM x < 0 := by
  rw [testProb1InitM_apply]
  exact mul_neg_of_pos_of_neg (by norm_num) (sin_testProb1_neg_of_mem_Ioo hx)

/-- Interior bound `1 < testProb1InitN x` on $(0, 2)$. -/
theorem one_lt_testProb1InitN_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo 0 2) :
    1 < testProb1InitN x := by
  rw [testProb1InitN_apply]
  have hs := sin_testProb1_neg_of_mem_Ioo hx
  linarith [mul_neg_of_pos_of_neg (by norm_num : (0 : ℝ) < 12 / 100) hs]

/-- First PDE residual of Test Problem 1 (Manaa et al. system):
$\partial_t M - \varepsilon_1 \partial_{xx} M - M^2 N + (p + q) M$. -/
noncomputable def testProb1ResidualM (ε₁ p q : ℝ) (M N : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun s ↦ M x s) t - ε₁ * deriv (deriv (fun y ↦ M y t)) x -
    M x t ^ 2 * N x t + (p + q) * M x t

/-- Definitional unfolding of `Papers.arxiv_2307_04581.testProb1ResidualM`. -/
lemma testProb1ResidualM_def (ε₁ p q : ℝ) (M N : ℝ → ℝ → ℝ) :
    testProb1ResidualM ε₁ p q M N = fun x t ↦
      deriv (fun s ↦ M x s) t - ε₁ * deriv (deriv (fun y ↦ M y t)) x -
        M x t ^ 2 * N x t + (p + q) * M x t := rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2307_04581.testProb1ResidualM`. -/
@[simp, grind =]
theorem testProb1ResidualM_apply (ε₁ p q : ℝ) (M N : ℝ → ℝ → ℝ) (x t : ℝ) :
    testProb1ResidualM ε₁ p q M N x t =
      deriv (fun s ↦ M x s) t - ε₁ * deriv (deriv (fun y ↦ M y t)) x -
        M x t ^ 2 * N x t + (p + q) * M x t := rfl

/-- Second PDE residual of Test Problem 1 (Manaa et al. system):
$\partial_t N - \varepsilon_2 \partial_{xx} N + M^2 N - p (1 - N)$. -/
noncomputable def testProb1ResidualN (ε₂ p : ℝ) (M N : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun s ↦ N x s) t - ε₂ * deriv (deriv (fun y ↦ N y t)) x +
    M x t ^ 2 * N x t - p * (1 - N x t)

/-- Definitional unfolding of `Papers.arxiv_2307_04581.testProb1ResidualN`. -/
lemma testProb1ResidualN_def (ε₂ p : ℝ) (M N : ℝ → ℝ → ℝ) :
    testProb1ResidualN ε₂ p M N = fun x t ↦
      deriv (fun s ↦ N x s) t - ε₂ * deriv (deriv (fun y ↦ N y t)) x +
        M x t ^ 2 * N x t - p * (1 - N x t) := rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2307_04581.testProb1ResidualN`. -/
@[simp, grind =]
theorem testProb1ResidualN_apply (ε₂ p : ℝ) (M N : ℝ → ℝ → ℝ) (x t : ℝ) :
    testProb1ResidualN ε₂ p M N x t =
      deriv (fun s ↦ N x s) t - ε₂ * deriv (deriv (fun y ↦ N y t)) x +
        M x t ^ 2 * N x t - p * (1 - N x t) := rfl

/-- Component-swap identification of `testProb1ResidualM` with `residualTwo` on $(N, M)$ and
reaction $f(u, v) = u v^2$. -/
theorem testProb1ResidualM_eq_residualTwo (ε₁ p q : ℝ) (M N : ℝ → ℝ → ℝ) (x t : ℝ) :
    testProb1ResidualM ε₁ p q M N x t = residualTwo ε₁ p q (fun u v ↦ u * v ^ 2) N M x t := by
  rw [testProb1ResidualM_apply, residualTwo_def]; ring

/-- Component-swap identification of `testProb1ResidualN` with `residualOne` on $(N, M)$ and
reaction $f(u, v) = u v^2$. -/
theorem testProb1ResidualN_eq_residualOne (ε₂ p : ℝ) (M N : ℝ → ℝ → ℝ) (x t : ℝ) :
    testProb1ResidualN ε₂ p M N x t = residualOne ε₂ p (fun u v ↦ u * v ^ 2) N M x t := by
  rw [testProb1ResidualN_apply, residualOne_def]; ring

/-- Equivalence between vanishing Galerkin weighted residuals for Test Problem 1 on
$(M, N) = (\mathrm{trialApprox}\, 0\, 0\, 2\, m\, d,\, \mathrm{trialApprox}\, 1\, 0\, 2\, m\, c)$
and the Section 2 Gray-Scott semi-discrete ODE system after swapping $M$ and $N$. -/
theorem integral_residuals_testProb1_iff_ode {ε₁ ε₂ p q : ℝ} {m : ℕ}
    {c d : Fin (m + 1) → ℝ → ℝ} {t : ℝ}
    (hc : ∀ j, DifferentiableAt ℝ (c j) t) (hd : ∀ j, DifferentiableAt ℝ (d j) t) :
    ((∀ i : Fin (m + 1),
        ∫ x in (0 : ℝ)..2,
          testProb1ResidualM ε₁ p q (trialApprox 0 0 2 m d) (trialApprox 1 0 2 m c) x t *
            modifiedBernstein 0 2 m i x = 0) ∧
      (∀ i : Fin (m + 1),
        ∫ x in (0 : ℝ)..2,
          testProb1ResidualN ε₂ p (trialApprox 0 0 2 m d) (trialApprox 1 0 2 m c) x t *
            modifiedBernstein 0 2 m i x = 0)) ↔
      (massMatrix 0 2 m *ᵥ (fun j ↦ deriv (c j) t) +
          stiffnessOne 0 2 ε₂ p m *ᵥ (fun j ↦ c j t) +
          nonlinearMatOne 0 2 1 0 grayScottOmega m (fun j ↦ c j t) (fun j ↦ d j t) *ᵥ
            (fun j ↦ d j t) =
          loadVecOne 0 2 p 1 0 grayScottGamma m (fun j ↦ c j t) (fun j ↦ d j t) ∧
        massMatrix 0 2 m *ᵥ (fun j ↦ deriv (d j) t) +
          nonlinearMatTwo 0 2 0 grayScottPhi m (fun j ↦ d j t) *ᵥ (fun j ↦ c j t) +
          stiffnessTwo 0 2 ε₁ p q m *ᵥ (fun j ↦ d j t) =
          loadVecTwo 0 2 p q 1 0 grayScottPi m (fun j ↦ d j t)) := by
  simp_rw [testProb1ResidualM_eq_residualTwo, testProb1ResidualN_eq_residualOne]
  rw [and_comm]
  exact integral_residuals_grayScott_iff_ode (θ₀ := 1) (γ₀ := 0) (a := 0) (b := 2)
    (ε₁ := ε₂) (ε₂ := ε₁) (p := p) (q := q) (by norm_num : (0 : ℝ) ≤ 2) hc hd

/-- Positive definiteness of the Test Problem 1 mass matrix on $[0, 2]$. -/
theorem posDef_testProb1_massMatrix (m : ℕ) : (massMatrix 0 2 m).PosDef :=
  massMatrix_def 0 2 m ▸ posDef_modifiedBernsteinGram (by norm_num : (0 : ℝ) < 2) m

/-- Positive definiteness of the Test Problem 1 first-equation canonical stiffness matrix
($\varepsilon_2 = 0.01$, $p = 0.09$) on $[0, 2]$. -/
theorem posDef_testProb1_stiffnessOne (m : ℕ) :
    (stiffnessOne 0 2 (1 / 100) (9 / 100) m).PosDef :=
  posDef_stiffnessOne (by norm_num : (0 : ℝ) < 2) m (by norm_num) (by norm_num)

/-- Positive definiteness of the Test Problem 1 second-equation canonical stiffness matrix
($\varepsilon_1 = 0.01$, $p = 0.09$, $q = -0.004$, $p + q = 43 / 500 > 0$) on $[0, 2]$. -/
theorem posDef_testProb1_stiffnessTwo (m : ℕ) :
    (stiffnessTwo 0 2 (1 / 100) (9 / 100) (-1 / 250) m).PosDef :=
  posDef_stiffnessTwo (by norm_num : (0 : ℝ) < 2) m (by norm_num) (by norm_num)

/-- Unique existence and palindromic symmetry of the Test Problem 1 initial Galerkin projection
for $M_0$ on $[0, 2]$ with boundary shift $\theta_0 = 0$. -/
theorem existsUnique_testProb1_initProjectionM (m : ℕ) :
    ∃! d₀ : Fin (m + 1) → ℝ,
      massMatrix 0 2 m *ᵥ d₀ = initLoadVec 0 2 0 testProb1InitM m ∧
        MeasureTheory.IsL2LeastSquaresCoeff 0 2 testProb1InitM
          (fun j : Fin (m + 1) ↦ modifiedBernstein 0 2 m j) d₀ ∧
        (∀ j : Fin (m + 1), d₀ (Fin.rev j) = d₀ j) := by
  obtain ⟨d₀, ⟨hd₀_norm, hd₀_ls⟩, huniq⟩ :=
    existsUnique_initProjection (by norm_num : (0 : ℝ) < 2) 0
      continuous_testProb1InitM.continuousOn m
  have hd₀_ls' : MeasureTheory.IsL2LeastSquaresCoeff 0 2 testProb1InitM
      (fun j : Fin (m + 1) ↦ modifiedBernstein 0 2 m j) d₀ := by
    simpa only [sub_zero] using hd₀_ls
  have hd₀_symm : ∀ j : Fin (m + 1), d₀ (Fin.rev j) = d₀ j :=
    initProjection_rev_eq_of_symm (by norm_num : (0 : ℝ) < 2) 0 m
      (fun x _ ↦ by simpa only [zero_add] using testProb1InitM_reflect x) hd₀_norm
  refine ⟨d₀, ⟨hd₀_norm, hd₀_ls', hd₀_symm⟩, fun d' hd' ↦ huniq d' ⟨hd'.1, ?_⟩⟩
  simpa only [sub_zero] using hd'.2.1

/-- Unique existence and palindromic symmetry of the Test Problem 1 initial Galerkin projection
for $N_0$ on $[0, 2]$ with boundary shift $\gamma_0 = 1$. -/
theorem existsUnique_testProb1_initProjectionN (m : ℕ) :
    ∃! c₀ : Fin (m + 1) → ℝ,
      massMatrix 0 2 m *ᵥ c₀ = initLoadVec 0 2 1 testProb1InitN m ∧
        MeasureTheory.IsL2LeastSquaresCoeff 0 2 (fun x ↦ testProb1InitN x - 1)
          (fun j : Fin (m + 1) ↦ modifiedBernstein 0 2 m j) c₀ ∧
        (∀ j : Fin (m + 1), c₀ (Fin.rev j) = c₀ j) := by
  obtain ⟨c₀, ⟨hc₀_norm, hc₀_ls⟩, huniq⟩ :=
    existsUnique_initProjection (by norm_num : (0 : ℝ) < 2) 1
      continuous_testProb1InitN.continuousOn m
  have hc₀_symm : ∀ j : Fin (m + 1), c₀ (Fin.rev j) = c₀ j :=
    initProjection_rev_eq_of_symm (by norm_num : (0 : ℝ) < 2) 1 m
      (fun x _ ↦ by simpa only [zero_add] using testProb1InitN_reflect x) hc₀_norm
  exact ⟨c₀, ⟨hc₀_norm, hc₀_ls, hc₀_symm⟩, fun c' hc' ↦ huniq c' ⟨hc'.1, hc'.2.1⟩⟩

/-- Well-posedness and symmetry instantiation of Test Problem 1 for $m = 6$ ($7$ modified
Bernstein basis polynomials). -/
theorem testProb1_wellPosed_six :
    (massMatrix 0 2 6).PosDef ∧
      (stiffnessOne 0 2 (1 / 100) (9 / 100) 6).PosDef ∧
      (stiffnessTwo 0 2 (1 / 100) (9 / 100) (-1 / 250) 6).PosDef ∧
      (∃! d₀ : Fin 7 → ℝ,
        massMatrix 0 2 6 *ᵥ d₀ = initLoadVec 0 2 0 testProb1InitM 6 ∧
          MeasureTheory.IsL2LeastSquaresCoeff 0 2 testProb1InitM
            (fun j : Fin 7 ↦ modifiedBernstein 0 2 6 j) d₀ ∧
          (∀ j : Fin 7, d₀ (Fin.rev j) = d₀ j)) ∧
      (∃! c₀ : Fin 7 → ℝ,
        massMatrix 0 2 6 *ᵥ c₀ = initLoadVec 0 2 1 testProb1InitN 6 ∧
          MeasureTheory.IsL2LeastSquaresCoeff 0 2 (fun x ↦ testProb1InitN x - 1)
            (fun j : Fin 7 ↦ modifiedBernstein 0 2 6 j) c₀ ∧
          (∀ j : Fin 7, c₀ (Fin.rev j) = c₀ j)) :=
  ⟨posDef_testProb1_massMatrix 6, posDef_testProb1_stiffnessOne 6,
    posDef_testProb1_stiffnessTwo 6, existsUnique_testProb1_initProjectionM 6,
    existsUnique_testProb1_initProjectionN 6⟩

end TestProblem1

section TestProblem2

/-- Initial concentration $M_0(x) = 1 - 0.5 \sin^{100}(\pi (x - 50) / 100)$ for Test Problem 2 on
$[-50, 50]$. -/
noncomputable def testProb2InitM (x : ℝ) : ℝ :=
  1 - (1 / 2 : ℝ) * Real.sin (Real.pi * (x - 50) / 100) ^ 100

/-- Definitional unfolding of `Papers.arxiv_2307_04581.testProb2InitM`. -/
lemma testProb2InitM_def :
    testProb2InitM = fun x ↦ 1 - (1 / 2 : ℝ) * Real.sin (Real.pi * (x - 50) / 100) ^ 100 := rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2307_04581.testProb2InitM`. -/
@[simp, grind =]
theorem testProb2InitM_apply (x : ℝ) :
    testProb2InitM x = 1 - (1 / 2 : ℝ) * Real.sin (Real.pi * (x - 50) / 100) ^ 100 := rfl

/-- Initial concentration $N_0(x) = 0.25 \sin^{100}(\pi (x - 50) / 100)$ for Test Problem 2 on
$[-50, 50]$. -/
noncomputable def testProb2InitN (x : ℝ) : ℝ :=
  (1 / 4 : ℝ) * Real.sin (Real.pi * (x - 50) / 100) ^ 100

/-- Definitional unfolding of `Papers.arxiv_2307_04581.testProb2InitN`. -/
lemma testProb2InitN_def :
    testProb2InitN = fun x ↦ (1 / 4 : ℝ) * Real.sin (Real.pi * (x - 50) / 100) ^ 100 := rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2307_04581.testProb2InitN`. -/
@[simp, grind =]
theorem testProb2InitN_apply (x : ℝ) :
    testProb2InitN x = (1 / 4 : ℝ) * Real.sin (Real.pi * (x - 50) / 100) ^ 100 := rfl

private lemma sin_testProb2_neg (x : ℝ) :
    Real.sin (Real.pi * (-x - 50) / 100) = Real.sin (Real.pi * (x - 50) / 100) := by
  have harg : Real.pi * (-x - 50) / 100 = -(Real.pi * (x - 50) / 100 + Real.pi) := by ring
  rw [harg, Real.sin_neg, Real.sin_add_pi, neg_neg]

/-- Left-endpoint boundary compatibility `testProb2InitM (-50) = 1`. -/
theorem testProb2InitM_left : testProb2InitM (-50) = 1 := by
  rw [testProb2InitM_apply, show Real.pi * ((-50 : ℝ) - 50) / 100 = -Real.pi by ring,
    Real.sin_neg, Real.sin_pi, neg_zero, zero_pow (by decide), mul_zero, sub_zero]

/-- Right-endpoint boundary compatibility `testProb2InitM 50 = 1`. -/
theorem testProb2InitM_right : testProb2InitM 50 = 1 := by
  rw [testProb2InitM_apply, show Real.pi * ((50 : ℝ) - 50) / 100 = 0 by ring,
    Real.sin_zero, zero_pow (by decide), mul_zero, sub_zero]

/-- Left-endpoint boundary compatibility `testProb2InitN (-50) = 0`. -/
theorem testProb2InitN_left : testProb2InitN (-50) = 0 := by
  rw [testProb2InitN_apply, show Real.pi * ((-50 : ℝ) - 50) / 100 = -Real.pi by ring,
    Real.sin_neg, Real.sin_pi, neg_zero, zero_pow (by decide), mul_zero]

/-- Right-endpoint boundary compatibility `testProb2InitN 50 = 0`. -/
theorem testProb2InitN_right : testProb2InitN 50 = 0 := by
  rw [testProb2InitN_apply, show Real.pi * ((50 : ℝ) - 50) / 100 = 0 by ring,
    Real.sin_zero, zero_pow (by decide), mul_zero]

/-- Even symmetry `testProb2InitM (-x) = testProb2InitM x` about $x = 0$. -/
theorem testProb2InitM_neg (x : ℝ) : testProb2InitM (-x) = testProb2InitM x := by
  rw [testProb2InitM_apply, testProb2InitM_apply, sin_testProb2_neg]

/-- Even symmetry `testProb2InitN (-x) = testProb2InitN x` about $x = 0$. -/
theorem testProb2InitN_neg (x : ℝ) : testProb2InitN (-x) = testProb2InitN x := by
  rw [testProb2InitN_apply, testProb2InitN_apply, sin_testProb2_neg]

/-- Midpoint value `testProb2InitM 0 = 1 / 2`. -/
theorem testProb2InitM_zero : testProb2InitM 0 = 1 / 2 := by
  rw [testProb2InitM_apply, show Real.pi * ((0 : ℝ) - 50) / 100 = -(Real.pi / 2) by ring,
    Real.sin_neg, Real.sin_pi_div_two]
  norm_num

/-- Midpoint value `testProb2InitN 0 = 1 / 4`. -/
theorem testProb2InitN_zero : testProb2InitN 0 = 1 / 4 := by
  rw [testProb2InitN_apply, show Real.pi * ((0 : ℝ) - 50) / 100 = -(Real.pi / 2) by ring,
    Real.sin_neg, Real.sin_pi_div_two]
  norm_num

private lemma sin_testProb2_pow_mem_Icc (x : ℝ) :
    Real.sin (Real.pi * (x - 50) / 100) ^ 100 ∈ Set.Icc (0 : ℝ) 1 := by
  have hsq : Real.sin (Real.pi * (x - 50) / 100) ^ 2 ≤ 1 := Real.sin_sq_le_one _
  rw [show Real.sin (Real.pi * (x - 50) / 100) ^ 100 =
      (Real.sin (Real.pi * (x - 50) / 100) ^ 2) ^ 50 by rw [← pow_mul]]
  exact ⟨pow_nonneg (sq_nonneg _) 50, pow_le_one₀ (sq_nonneg _) hsq⟩

/-- Range bound `testProb2InitM x ∈ Set.Icc (1 / 2) 1` for all $x \in \mathbb{R}$. -/
theorem testProb2InitM_mem_Icc (x : ℝ) : testProb2InitM x ∈ Set.Icc (1 / 2) 1 := by
  rw [testProb2InitM_apply]
  obtain ⟨h0, h1⟩ := sin_testProb2_pow_mem_Icc x
  exact ⟨by linarith, by linarith⟩

/-- Range bound `testProb2InitN x ∈ Set.Icc 0 (1 / 4)` for all $x \in \mathbb{R}$. -/
theorem testProb2InitN_mem_Icc (x : ℝ) : testProb2InitN x ∈ Set.Icc 0 (1 / 4) := by
  rw [testProb2InitN_apply]
  obtain ⟨h0, h1⟩ := sin_testProb2_pow_mem_Icc x
  exact ⟨by linarith, by linarith⟩

/-- Global continuity of `testProb2InitM` on $\mathbb{R}$. -/
theorem continuous_testProb2InitM : Continuous testProb2InitM := by
  rw [testProb2InitM_def]
  exact continuous_const.sub (continuous_const.mul ((Real.continuous_sin.comp
    ((continuous_const.mul (continuous_id.sub continuous_const)).div_const 100)).pow 100))

/-- Global continuity of `testProb2InitN` on $\mathbb{R}$. -/
theorem continuous_testProb2InitN : Continuous testProb2InitN := by
  rw [testProb2InitN_def]
  exact continuous_const.mul ((Real.continuous_sin.comp
    ((continuous_const.mul (continuous_id.sub continuous_const)).div_const 100)).pow 100)

/-- Vanishing of the first-equation Gray-Scott Galerkin load vector in Test Problem 2 due to
$\theta_0 = 1$ and $\gamma_0 = 0$. -/
theorem loadVecOne_testProb2_eq_zero (m : ℕ) (c d : Fin (m + 1) → ℝ) :
    loadVecOne (-50) 50 (1 / 100) 1 0 grayScottGamma m c d = 0 :=
  loadVecOne_one_zero_grayScott_eq_zero (-50) 50 (1 / 100) m c d

/-- Simplified entry formula for the second-equation Gray-Scott Galerkin load vector in Test
Problem 2 ($\theta_0 = 1$, $\gamma_0 = 0$). -/
theorem loadVecTwo_testProb2_apply (m : ℕ) (d : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    loadVecTwo (-50) 50 (1 / 100) (12 / 100) 1 0 grayScottPi m d i =
      ∫ x in (-50 : ℝ)..50,
        (∑ l : Fin (m + 1), d l * modifiedBernstein (-50) 50 m l x) ^ 2 *
          modifiedBernstein (-50) 50 m i x :=
  loadVecTwo_one_zero_grayScott_apply (-50) 50 (1 / 100) (12 / 100) m d i

/-- Equivalence between vanishing Galerkin weighted residuals for Test Problem 2 (Gray-Scott model
on $[-50, 50]$ with $\varepsilon_1 = 1$, $\varepsilon_2 = 0.01$, $p = 0.01$, $q = 0.12$,
$\theta_0 = 1$, $\gamma_0 = 0$) and the simplified semi-discrete ODE system. -/
theorem testProb2_residuals_iff_ode {m : ℕ} {c d : Fin (m + 1) → ℝ → ℝ} {t : ℝ}
    (hc : ∀ j, DifferentiableAt ℝ (c j) t) (hd : ∀ j, DifferentiableAt ℝ (d j) t) :
    ((∀ i : Fin (m + 1),
        ∫ x in (-50 : ℝ)..50,
          residualOne 1 (1 / 100) (fun M N ↦ M * N ^ 2)
              (trialApprox 1 (-50) 50 m c) (trialApprox 0 (-50) 50 m d) x t *
            modifiedBernstein (-50) 50 m i x = 0) ∧
      (∀ i : Fin (m + 1),
        ∫ x in (-50 : ℝ)..50,
          residualTwo (1 / 100) (1 / 100) (12 / 100) (fun M N ↦ M * N ^ 2)
              (trialApprox 1 (-50) 50 m c) (trialApprox 0 (-50) 50 m d) x t *
            modifiedBernstein (-50) 50 m i x = 0)) ↔
      (massMatrix (-50) 50 m *ᵥ (fun j ↦ deriv (c j) t) +
          stiffnessOne (-50) 50 1 (1 / 100) m *ᵥ (fun j ↦ c j t) +
          nonlinearMatOne (-50) 50 1 0 grayScottOmega m (fun j ↦ c j t) (fun j ↦ d j t) *ᵥ
            (fun j ↦ d j t) = 0 ∧
        massMatrix (-50) 50 m *ᵥ (fun j ↦ deriv (d j) t) +
          nonlinearMatTwo (-50) 50 0 grayScottPhi m (fun j ↦ d j t) *ᵥ (fun j ↦ c j t) +
          stiffnessTwo (-50) 50 (1 / 100) (1 / 100) (12 / 100) m *ᵥ (fun j ↦ d j t) =
          fun i : Fin (m + 1) ↦
            ∫ x in (-50 : ℝ)..50,
              (∑ l : Fin (m + 1), d l t * modifiedBernstein (-50) 50 m l x) ^ 2 *
                modifiedBernstein (-50) 50 m i x) := by
  rw [integral_residuals_grayScott_iff_ode (by norm_num : (-50 : ℝ) ≤ 50) hc hd,
    loadVecOne_testProb2_eq_zero]
  refine and_congr Iff.rfl ?_
  have hF2 :
      loadVecTwo (-50) 50 (1 / 100) (12 / 100) 1 0 grayScottPi m (fun j ↦ d j t) =
        fun i : Fin (m + 1) ↦
          ∫ x in (-50 : ℝ)..50,
            (∑ l : Fin (m + 1), d l t * modifiedBernstein (-50) 50 m l x) ^ 2 *
              modifiedBernstein (-50) 50 m i x :=
    funext (loadVecTwo_testProb2_apply m (fun j ↦ d j t))
  rw [hF2]

/-- Positive definiteness of the Test Problem 2 mass matrix on $[-50, 50]$. -/
theorem posDef_testProb2_massMatrix (m : ℕ) : (massMatrix (-50) 50 m).PosDef :=
  massMatrix_def (-50) 50 m ▸ posDef_modifiedBernsteinGram (by norm_num : (-50 : ℝ) < 50) m

/-- Positive definiteness of the Test Problem 2 first-equation stiffness matrix
($\varepsilon_1 = 1$, $p = 0.01$) on $[-50, 50]$. -/
theorem posDef_testProb2_stiffnessOne (m : ℕ) :
    (stiffnessOne (-50) 50 1 (1 / 100) m).PosDef :=
  posDef_stiffnessOne (by norm_num : (-50 : ℝ) < 50) m (by norm_num) (by norm_num)

/-- Positive definiteness of the Test Problem 2 second-equation stiffness matrix
($\varepsilon_2 = 0.01$, $p = 0.01$, $q = 0.12$) on $[-50, 50]$. -/
theorem posDef_testProb2_stiffnessTwo (m : ℕ) :
    (stiffnessTwo (-50) 50 (1 / 100) (1 / 100) (12 / 100) m).PosDef :=
  posDef_stiffnessTwo (by norm_num : (-50 : ℝ) < 50) m (by norm_num) (by norm_num)

/-- Unique existence and even palindromic symmetry of the Test Problem 2 initial Galerkin
projection for $M_0$ on $[-50, 50]$ with boundary shift $\theta_0 = 1$. -/
theorem existsUnique_testProb2_initProjectionM (m : ℕ) :
    ∃! c₀ : Fin (m + 1) → ℝ,
      massMatrix (-50) 50 m *ᵥ c₀ = initLoadVec (-50) 50 1 testProb2InitM m ∧
        MeasureTheory.IsL2LeastSquaresCoeff (-50) 50 (fun x ↦ testProb2InitM x - 1)
          (fun j : Fin (m + 1) ↦ modifiedBernstein (-50) 50 m j) c₀ ∧
        (∀ j : Fin (m + 1), c₀ (Fin.rev j) = c₀ j) := by
  obtain ⟨c₀, ⟨hc₀_norm, hc₀_ls⟩, huniq⟩ :=
    existsUnique_initProjection (by norm_num : (-50 : ℝ) < 50) 1
      continuous_testProb2InitM.continuousOn m
  have hc₀_symm : ∀ j : Fin (m + 1), c₀ (Fin.rev j) = c₀ j :=
    initProjection_rev_eq_of_symm (by norm_num : (-50 : ℝ) < 50) 1 m
      (fun x _ ↦ by simpa only [neg_add_cancel, zero_sub] using testProb2InitM_neg x) hc₀_norm
  exact ⟨c₀, ⟨hc₀_norm, hc₀_ls, hc₀_symm⟩, fun c' hc' ↦ huniq c' ⟨hc'.1, hc'.2.1⟩⟩

/-- Unique existence and even palindromic symmetry of the Test Problem 2 initial Galerkin
projection for $N_0$ on $[-50, 50]$ with boundary shift $\gamma_0 = 0$. -/
theorem existsUnique_testProb2_initProjectionN (m : ℕ) :
    ∃! d₀ : Fin (m + 1) → ℝ,
      massMatrix (-50) 50 m *ᵥ d₀ = initLoadVec (-50) 50 0 testProb2InitN m ∧
        MeasureTheory.IsL2LeastSquaresCoeff (-50) 50 testProb2InitN
          (fun j : Fin (m + 1) ↦ modifiedBernstein (-50) 50 m j) d₀ ∧
        (∀ j : Fin (m + 1), d₀ (Fin.rev j) = d₀ j) := by
  obtain ⟨d₀, ⟨hd₀_norm, hd₀_ls⟩, huniq⟩ :=
    existsUnique_initProjection (by norm_num : (-50 : ℝ) < 50) 0
      continuous_testProb2InitN.continuousOn m
  have hd₀_ls' : MeasureTheory.IsL2LeastSquaresCoeff (-50) 50 testProb2InitN
      (fun j : Fin (m + 1) ↦ modifiedBernstein (-50) 50 m j) d₀ := by
    simpa only [sub_zero] using hd₀_ls
  have hd₀_symm : ∀ j : Fin (m + 1), d₀ (Fin.rev j) = d₀ j :=
    initProjection_rev_eq_of_symm (by norm_num : (-50 : ℝ) < 50) 0 m
      (fun x _ ↦ by simpa only [neg_add_cancel, zero_sub] using testProb2InitN_neg x) hd₀_norm
  refine ⟨d₀, ⟨hd₀_norm, hd₀_ls', hd₀_symm⟩, fun d' hd' ↦ huniq d' ⟨hd'.1, ?_⟩⟩
  simpa only [sub_zero] using hd'.2.1

/-- Well-posedness and symmetry instantiation of Test Problem 2 for $m = 6$ ($7$ modified
Bernstein basis polynomials). -/
theorem testProb2_wellPosed_six :
    (massMatrix (-50) 50 6).PosDef ∧
      (stiffnessOne (-50) 50 1 (1 / 100) 6).PosDef ∧
      (stiffnessTwo (-50) 50 (1 / 100) (1 / 100) (12 / 100) 6).PosDef ∧
      (∃! c₀ : Fin 7 → ℝ,
        massMatrix (-50) 50 6 *ᵥ c₀ = initLoadVec (-50) 50 1 testProb2InitM 6 ∧
          MeasureTheory.IsL2LeastSquaresCoeff (-50) 50 (fun x ↦ testProb2InitM x - 1)
            (fun j : Fin 7 ↦ modifiedBernstein (-50) 50 6 j) c₀ ∧
          (∀ j : Fin 7, c₀ (Fin.rev j) = c₀ j)) ∧
      (∃! d₀ : Fin 7 → ℝ,
        massMatrix (-50) 50 6 *ᵥ d₀ = initLoadVec (-50) 50 0 testProb2InitN 6 ∧
          MeasureTheory.IsL2LeastSquaresCoeff (-50) 50 testProb2InitN
            (fun j : Fin 7 ↦ modifiedBernstein (-50) 50 6 j) d₀ ∧
          (∀ j : Fin 7, d₀ (Fin.rev j) = d₀ j)) :=
  ⟨posDef_testProb2_massMatrix 6, posDef_testProb2_stiffnessOne 6,
    posDef_testProb2_stiffnessTwo 6, existsUnique_testProb2_initProjectionM 6,
    existsUnique_testProb2_initProjectionN 6⟩

/-- Exact trivial steady-state equilibrium $(M(x, t), N(x, t)) = (1, 0)$ of Test Problem 2: the
zero-coefficient modified Bernstein trial functions have identically zero PDE residuals everywhere.
-/
theorem testProb2_trivialEquilibrium_residuals_zero (m : ℕ) (x t : ℝ) :
    residualOne 1 (1 / 100) (fun M N ↦ M * N ^ 2)
        (trialApprox 1 (-50) 50 m 0) (trialApprox 0 (-50) 50 m 0) x t = 0 ∧
      residualTwo (1 / 100) (1 / 100) (12 / 100) (fun M N ↦ M * N ^ 2)
        (trialApprox 1 (-50) 50 m 0) (trialApprox 0 (-50) 50 m 0) x t = 0 := by
  have hconst : ∀ θ₀ : ℝ, ∀ y s : ℝ, trialApprox θ₀ (-50) 50 m 0 y s = θ₀ := fun θ₀ y s ↦ by
    rw [trialApprox_def]
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  have hderiv_t : ∀ θ₀ : ℝ, deriv (fun s ↦ trialApprox θ₀ (-50) 50 m 0 x s) t = 0 := fun θ₀ ↦ by
    rw [show (fun s ↦ trialApprox θ₀ (-50) 50 m 0 x s) = fun _ ↦ θ₀ from funext (hconst θ₀ x),
      deriv_const]
  have hderiv_xx : ∀ θ₀ : ℝ, deriv (deriv (fun y ↦ trialApprox θ₀ (-50) 50 m 0 y t)) x = 0 :=
    fun θ₀ ↦ by
      have hfn : deriv (fun y ↦ trialApprox θ₀ (-50) 50 m 0 y t) = fun _ ↦ (0 : ℝ) := by
        ext y
        rw [show (fun z ↦ trialApprox θ₀ (-50) 50 m 0 z t) = fun _ ↦ θ₀ from
          funext fun z ↦ hconst θ₀ z t, deriv_const]
      rw [hfn, deriv_const]
  refine ⟨?_, ?_⟩
  · rw [residualOne_def, hderiv_t 1, hderiv_xx 1, hconst 1 x t, hconst 0 x t]
    norm_num
  · rw [residualTwo_def, hderiv_t 0, hderiv_xx 0, hconst 1 x t, hconst 0 x t]
    norm_num

end TestProblem2

end Papers.arxiv_2307_04581

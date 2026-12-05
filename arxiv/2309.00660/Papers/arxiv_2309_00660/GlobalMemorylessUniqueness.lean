module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Beneduci, Giovanni Mascali,
   "Forest fire spreading: a nonlinear stochastic model continuous in space and time",
   arXiv:2309.00660 (v1), https://arxiv.org/abs/2309.00660. Original paper copyright (c) 2023
   Roberto Beneduci, Giovanni Mascali, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2309_00660.BanachFieldSpace
public import Papers.arxiv_2309_00660.BurningProcess
public import Papers.arxiv_2309_00660.MemorylessModel
public import Papers.arxiv_2309_00660.MemorylessOperators
public import Papers.arxiv_2309_00660.ExistenceMemoryless
public import Papers.arxiv_2309_00660.PositiveDefiniteness
public import Papers.arxiv_2309_00660.GlobalMemorylessExistence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Global Uniqueness of Solutions in the Memoryless Forest Fire Model

Formalization in Lean 4 (under standard Lean axioms) of the global operator fixed-point identity
$\hat{F}(\bar{\psi}^F, \bar{\psi}^G) = (\bar{\psi}^F, \bar{\psi}^G)$ on $[0, \infty) \times X$,
the inductive window-by-window restriction reduction to the local contraction operators
$\hat{F}_{[nT, (n+1)T]}$, and global existence and uniqueness of both the $|\psi^F|$ and signed
memoryless forest-fire integral systems from the Appendix of Roberto Beneduci and Giovanni
Mascali, *Forest fire spreading: a nonlinear stochastic model continuous in space and time*
(`arXiv:2309.00660v1`).

## Main declarations

* `Papers.arxiv_2309_00660.memorylessIntegralOp_memorylessGlobalSol_eq`:
  global fixed-point evaluation identity for `memorylessGlobalSol hg` under the global memoryless
  integral operator `memorylessIntegralOp` on $[0, \infty) \times X$.
* `Papers.arxiv_2309_00660.memorylessGlobalSol_unique`:
  global uniqueness on $[0, \infty) \times X$ of time-continuous, spatially measurable solutions
  $(\psi^F, \psi^G)$ of the $|\psi^F|$ memoryless integral system satisfying $0 \le \psi^G \le M$
  and $|\psi^F| \le 2M$.
* `Papers.arxiv_2309_00660.memorylessGlobalSol_unique_signed`:
  global uniqueness on $[0, \infty) \times X$ for non-negative solutions of the signed memoryless
  integral system without $|\cdot|$.
* `Papers.arxiv_2309_00660.memoryless_global_solution_existsUnique`,
  `Papers.arxiv_2309_00660.memoryless_signed_global_solution_existsUnique`:
  bundled global existence, non-negativity, total-density cap $\psi^F + \psi^G \le M$, time
  continuity on $[0, \infty)$, spatial measurability, integral-equation satisfaction, and
  uniqueness on $[0, \infty) \times X$ under `MemorylessGlobalAssumptions`.

## Source correspondence

- `Beneduci_Mascali_Manuscript_Arxiv.tex` (`arXiv:2309.00660v1`), Appendix Subsection "Existence
  and uniqueness of solutions I" (lines 1085–1226).

## Formalization Notes

None.
-/

public section

open MeasureTheory Filter Set Function
open scoped Topology Interval

namespace Papers.arxiv_2309_00660

/-! ### 1. Global Operator Evaluation on `memorylessGlobalSol` -/

section GlobalUniqueness

variable {X : Type*} [MeasurableSpace X]
variable {μ : Measure X} {alpha : ℝ → X → ℝ} {W : ℝ → X → X → ℝ}
  {T M W_bar : ℝ} {f g : X → ℝ}

/-- Global fixed-point evaluation of `memorylessIntegralOp` on `memorylessGlobalSol hg`: for all
$t \ge 0$ and $\mathbf{x} \in X$, applying the global memoryless integral operator $\hat{F}$ with
initial densities $(f, g)$ to `memorylessGlobalSol hg` reproduces
`memorylessGlobalSolF hg t x` and `memorylessGlobalSolG hg t x`. -/
theorem memorylessIntegralOp_memorylessGlobalSol_eq
    (hg : MemorylessGlobalAssumptions μ alpha W T M W_bar f g)
    {t : ℝ} (ht : 0 ≤ t) (x : X) :
    (memorylessIntegralOp μ alpha W f g (memorylessGlobalSol hg)).1 t x =
      memorylessGlobalSolF hg t x ∧
    (memorylessIntegralOp μ alpha W f g (memorylessGlobalSol hg)).2 t x =
      memorylessGlobalSolG hg t x := by
  have hsys := memorylessGlobalSol_solves_system1 hg t ht x
  rw [memorylessIntegralOp_fst, memorylessIntegralOp_snd,
    memorylessGlobalSol_fst, memorylessGlobalSol_snd,
    memorylessIntegralOpF_def, memorylessIntegralOpG_def]
  exact ⟨hsys.1.symm, hsys.2.symm⟩

/-! ### 2. Prefix Integrability and Window Restriction Fixed-Point Reduction -/

private lemma intervalIntegrable_burnt_prefix
    (hg : MemorylessGlobalAssumptions μ alpha W T M W_bar f g)
    {psiF : ℝ → X → ℝ} (hF_cont : ∀ x, ContinuousOn (fun t ↦ psiF t x) (Ici 0))
    (k : ℕ) (x : X) :
    IntervalIntegrable (fun tau ↦ alpha tau x * psiF tau x) volume 0 ((k : ℝ) * T + T) := by
  have hwin : ∀ m : ℕ, IntervalIntegrable (fun tau ↦ alpha tau x * psiF tau x) volume
      ((m : ℝ) * T) ((m : ℝ) * T + T) := fun m ↦ by
    have hm_nn : 0 ≤ (m : ℝ) * T := mul_nonneg (Nat.cast_nonneg m) hg.T_pos.le
    have hsub : uIcc ((m : ℝ) * T) ((m : ℝ) * T + T) ⊆ Ici 0 := by
      rw [uIcc_of_le (by linarith [hg.T_pos])]; exact fun s hs ↦ hm_nn.trans hs.1
    exact (hg.alpha_intervalIntegrable m x).mul_continuousOn ((hF_cont x).mono hsub)
  induction k with
  | zero => simpa only [Nat.cast_zero, zero_mul] using hwin 0
  | succ k ih =>
    have ha_eq : (k : ℝ) * T + T = ((k + 1 : ℕ) : ℝ) * T := by push_cast; ring
    rw [ha_eq] at ih; exact ih.trans (hwin (k + 1))

private lemma intervalIntegrable_flux_prefix
    (hg : MemorylessGlobalAssumptions μ alpha W T M W_bar f g) {psiF psiG : ℝ → X → ℝ}
    (hF_cont : ∀ x, ContinuousOn (fun t ↦ psiF t x) (Ici 0))
    (hG_cont : ∀ x, ContinuousOn (fun t ↦ psiG t x) (Ici 0))
    (hG_nn : ∀ t, 0 ≤ t → ∀ x, 0 ≤ psiG t x) (hG_le : ∀ t, 0 ≤ t → ∀ x, psiG t x ≤ M)
    (hF_bdd : ∀ t, 0 ≤ t → ∀ x, |psiF t x| ≤ 2 * M)
    (hF_meas : ∀ t, 0 ≤ t → Measurable (psiF t)) (hG_meas : ∀ t, 0 ≤ t → Measurable (psiG t))
    (k : ℕ) (x : X) :
    IntervalIntegrable (fun tau ↦ fireSpreadingFlux μ psiG W (fun s y ↦ |psiF s y|) tau x)
      volume 0 ((k : ℝ) * T + T) := by
  have : IsFiniteMeasure μ := hg.isFiniteMeasure
  have hk_nn : 0 ≤ (k : ℝ) * T + T :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg k) hg.T_pos.le) hg.T_pos.le
  have hflux_int_y : ∀ tau, 0 ≤ tau →
      Integrable (fun y ↦ psiG tau x * W tau x y * |psiF tau y|) μ := fun tau htau ↦ by
    have hmeas_y : Measurable (fun y ↦ psiG tau x * W tau x y * |psiF tau y|) :=
      (measurable_const.mul
        (hg.W_meas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))).mul
          (hF_meas tau htau).norm
    refine Integrable.of_bound hmeas_y.aestronglyMeasurable (M * W_bar * (2 * M))
      (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_abs,
      abs_of_nonneg (hG_nn tau htau x), abs_of_nonneg (hg.W_nonneg tau htau x y)]
    exact mul_le_mul (mul_le_mul (hG_le tau htau x) (hg.W_le tau htau x y)
      (hg.W_nonneg tau htau x y) hg.M_pos.le) (hF_bdd tau htau y) (abs_nonneg _)
      (mul_nonneg hg.M_pos.le hg.W_bar_nonneg)
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hk_nn]
  let fF : BoundedTimeField X 0 ((k : ℝ) * T + T) := boundedTimeFieldMk psiF
    (fun y ↦ (hF_cont y).mono Icc_subset_Ici_self) (2 * M) (fun tau htau y ↦ hF_bdd tau htau.1 y)
  let fG : BoundedTimeField X 0 ((k : ℝ) * T + T) := boundedTimeFieldMk psiG
    (fun y ↦ (hG_cont y).mono Icc_subset_Ici_self) M
    (fun tau htau y ↦ by rw [abs_of_nonneg (hG_nn tau htau.1 y)]; exact hG_le tau htau.1 y)
  have hfF_m : Measurable (Function.uncurry (boundedTimeFieldExtend hk_nn fF)) :=
    measurable_boundedTimeFieldExtend_of_measurable hk_nn fun t ↦ hF_meas t.1 t.2.1
  have hfG_m : Measurable (Function.uncurry (boundedTimeFieldExtend hk_nn fG)) :=
    measurable_boundedTimeFieldExtend_of_measurable hk_nn fun t ↦ hG_meas t.1 t.2.1
  have hprod_m : StronglyMeasurable (fun q : ℝ × X ↦
      boundedTimeFieldExtend hk_nn fG q.1 x * W q.1 x q.2 *
        |boundedTimeFieldExtend hk_nn fF q.1 q.2|) :=
    (((hfG_m.comp (measurable_fst.prodMk measurable_const)).mul
      (hg.W_meas.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))).mul
        hfF_m.norm).stronglyMeasurable
  have hint_m : Measurable (fun tau ↦ ∫ y, boundedTimeFieldExtend hk_nn fG tau x * W tau x y *
      |boundedTimeFieldExtend hk_nn fF tau y| ∂μ) :=
    (hprod_m.integral_prod_right' (ν := μ)).measurable
  have hmeas : AEStronglyMeasurable
      (fun tau ↦ fireSpreadingFlux μ psiG W (fun s y ↦ |psiF s y|) tau x)
      (volume.restrict (Icc 0 ((k : ℝ) * T + T))) := by
    refine hint_m.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with tau htau
    simp only [fireSpreadingFlux_def]; congr 1; ext y
    rw [boundedTimeFieldExtend_of_mem hk_nn fG htau, boundedTimeFieldExtend_of_mem hk_nn fF htau]
    rfl
  refine IntegrableOn.of_bound measure_Icc_lt_top hmeas
    (μ.real Set.univ * (M * W_bar * (2 * M))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with tau htau
  rw [Real.norm_eq_abs, fireSpreadingFlux_def]
  calc |∫ y, psiG tau x * W tau x y * |psiF tau y| ∂μ|
      ≤ ∫ y, ‖psiG tau x * W tau x y * |psiF tau y|‖ ∂μ :=
        (Real.norm_eq_abs _).symm ▸ norm_integral_le_integral_norm _
    _ ≤ ∫ _, M * W_bar * (2 * M) ∂μ := by
        refine integral_mono (hflux_int_y tau htau.1).norm (integrable_const _) fun y ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_abs,
          abs_of_nonneg (hG_nn tau htau.1 x), abs_of_nonneg (hg.W_nonneg tau htau.1 x y)]
        exact mul_le_mul (mul_le_mul (hG_le tau htau.1 x) (hg.W_le tau htau.1 x y)
          (hg.W_nonneg tau htau.1 x y) hg.M_pos.le) (hF_bdd tau htau.1 y) (abs_nonneg _)
          (mul_nonneg hg.M_pos.le hg.W_bar_nonneg)
    _ = μ.real Set.univ * (M * W_bar * (2 * M)) := by rw [integral_const, smul_eq_mul]

private lemma window_restriction_eq_windowIter
    (hg : MemorylessGlobalAssumptions μ alpha W T M W_bar f g) {psiF psiG : ℝ → X → ℝ}
    (hF_cont : ∀ x, ContinuousOn (fun t ↦ psiF t x) (Ici 0))
    (hG_cont : ∀ x, ContinuousOn (fun t ↦ psiG t x) (Ici 0))
    (hG_nn : ∀ t, 0 ≤ t → ∀ x, 0 ≤ psiG t x) (hG_le : ∀ t, 0 ≤ t → ∀ x, psiG t x ≤ M)
    (hF_bdd : ∀ t, 0 ≤ t → ∀ x, |psiF t x| ≤ 2 * M)
    (hF_meas : ∀ t, 0 ≤ t → Measurable (psiF t)) (hG_meas : ∀ t, 0 ≤ t → Measurable (psiG t))
    (hsol : ∀ t, 0 ≤ t → ∀ x,
      psiF t x = f x - burntDensity alpha psiF t x +
        cumulativeIgnitedDensity μ psiG W (fun tau y ↦ |psiF tau y|) t x ∧
      psiG t x = g x - cumulativeIgnitedDensity μ psiG W (fun tau y ↦ |psiF tau y|) t x)
    (n : ℕ)
    (hmatch : ∀ x, psiF ((n : ℝ) * T) x = (memorylessWindowIterInit hg n).1 x ∧
      psiG ((n : ℝ) * T) x = (memorylessWindowIterInit hg n).2.1 x) :
    ∀ t ∈ Icc ((n : ℝ) * T) ((n : ℝ) * T + T), ∀ x,
      psiF t x = memorylessGlobalSolF hg t x ∧ psiG t x = memorylessGlobalSolG hg t x := by
  have ha_nn : 0 ≤ (n : ℝ) * T := mul_nonneg (Nat.cast_nonneg n) hg.T_pos.le
  have hb_nn : 0 ≤ (n : ℝ) * T + T := add_nonneg ha_nn hg.T_pos.le
  have hB_pref := intervalIntegrable_burnt_prefix hg hF_cont n
  have hI_pref :=
    intervalIntegrable_flux_prefix hg hF_cont hG_cont hG_nn hG_le hF_bdd hF_meas hG_meas n
  have h_win_ops : ∀ t ∈ Icc ((n : ℝ) * T) ((n : ℝ) * T + T), ∀ x,
      psiF t x = memorylessWindowOpF μ alpha W ((n : ℝ) * T)
        (memorylessWindowIterInit hg n).1 psiF psiG t x ∧
      psiG t x = memorylessWindowOpG μ W ((n : ℝ) * T)
        (memorylessWindowIterInit hg n).2.1 psiF psiG t x := by
    intro t ht x
    have ht_nn : 0 ≤ t := ha_nn.trans ht.1
    have hst := hsol t ht_nn x
    have hsa := hsol ((n : ℝ) * T) ha_nn x
    have hsub_0a : uIcc 0 ((n : ℝ) * T) ⊆ uIcc 0 ((n : ℝ) * T + T) := by
      rw [uIcc_of_le ha_nn, uIcc_of_le hb_nn]; exact Icc_subset_Icc_right (by linarith [hg.T_pos])
    have hsub_0t : uIcc 0 t ⊆ uIcc 0 ((n : ℝ) * T + T) := by
      rw [uIcc_of_le ht_nn, uIcc_of_le hb_nn]; exact Icc_subset_Icc_right ht.2
    have hB_sub : burntDensity alpha psiF t x - burntDensity alpha psiF ((n : ℝ) * T) x =
        memorylessWindowBurnt alpha ((n : ℝ) * T) psiF t x := by
      rw [burntDensity_def, burntDensity_def, memorylessWindowBurnt_def]
      exact intervalIntegral.integral_interval_sub_left
        ((hB_pref x).mono_set hsub_0t) ((hB_pref x).mono_set hsub_0a)
    have hI_sub : cumulativeIgnitedDensity μ psiG W (fun s y ↦ |psiF s y|) t x -
          cumulativeIgnitedDensity μ psiG W (fun s y ↦ |psiF s y|) ((n : ℝ) * T) x =
        memorylessWindowIgnited μ W ((n : ℝ) * T) psiF psiG t x := by
      rw [cumulativeIgnitedDensity_def, cumulativeIgnitedDensity_def,
        memorylessWindowIgnited_def]
      exact intervalIntegral.integral_interval_sub_left
        ((hI_pref x).mono_set hsub_0t) ((hI_pref x).mono_set hsub_0a)
    rw [memorylessWindowOpF_def, memorylessWindowOpG_def, ← (hmatch x).1, ← (hmatch x).2]
    exact ⟨by linarith, by linarith⟩
  have h_G_le_init : ∀ t ∈ Icc ((n : ℝ) * T) ((n : ℝ) * T + T), ∀ x,
      psiG t x ≤ (memorylessWindowIterInit hg n).2.1 x := by
    intro t ht x
    have he := (h_win_ops t ht x).2
    rw [memorylessWindowOpG_def] at he
    have hI_nn : 0 ≤ memorylessWindowIgnited μ W ((n : ℝ) * T) psiF psiG t x := by
      rw [memorylessWindowIgnited_def]
      refine intervalIntegral.integral_nonneg ht.1 fun tau htau ↦ ?_
      rw [fireSpreadingFlux_def]
      exact integral_nonneg fun y ↦
        mul_nonneg (mul_nonneg (hG_nn tau (ha_nn.trans htau.1) x)
          (hg.W_nonneg tau (ha_nn.trans htau.1) x y)) (abs_nonneg _)
    linarith
  set hp_n := memorylessWindowAssumptionsAt hg n
  let psi_n : memorylessInvariantSet ((n : ℝ) * T) ((n : ℝ) * T + T) M
      (memorylessWindowIterInit hg n).2.1 :=
    ⟨(boundedTimeFieldMk psiF
        (fun x ↦ (hF_cont x).mono fun s hs ↦ ha_nn.trans hs.1)
        (2 * M) (fun t ht x ↦ hF_bdd t (ha_nn.trans ht.1) x),
      boundedTimeFieldMk psiG
        (fun x ↦ (hG_cont x).mono fun s hs ↦ ha_nn.trans hs.1)
        M (fun t ht x ↦ by
          rw [abs_of_nonneg (hG_nn t (ha_nn.trans ht.1) x)]; exact hG_le t (ha_nn.trans ht.1) x)),
     ⟨fun t x ↦ ⟨hG_nn t.1 (ha_nn.trans t.2.1) x, h_G_le_init t.1 t.2 x⟩,
      fun t x ↦ hF_bdd t.1 (ha_nn.trans t.2.1) x,
      fun t ↦ hF_meas t.1 (ha_nn.trans t.2.1),
      fun t ↦ hG_meas t.1 (ha_nn.trans t.2.1)⟩⟩
  have hI_congr : ∀ (t : Icc ((n : ℝ) * T) ((n : ℝ) * T + T)) (x : X),
      memorylessWindowIgnited μ W ((n : ℝ) * T)
        (boundedTimeFieldExtend hp_n.a_lt_b.le psi_n.1.1)
        (boundedTimeFieldExtend hp_n.a_lt_b.le psi_n.1.2) t.1 x =
      memorylessWindowIgnited μ W ((n : ℝ) * T) psiF psiG t.1 x := by
    intro t x
    rw [memorylessWindowIgnited_def, memorylessWindowIgnited_def]
    refine intervalIntegral.integral_congr fun tau htau ↦ ?_
    rw [uIcc_of_le t.2.1] at htau
    have hmem : tau ∈ Icc ((n : ℝ) * T) ((n : ℝ) * T + T) := ⟨htau.1, htau.2.trans t.2.2⟩
    simp only [fireSpreadingFlux_def]; congr 1; ext y
    rw [boundedTimeFieldExtend_of_mem _ _ hmem, boundedTimeFieldExtend_of_mem _ _ hmem]; rfl
  have hfix_n : IsFixedPt (memorylessWindowMap hp_n) psi_n := by
    refine Subtype.ext (Prod.ext ?_ ?_)
    · ext x t
      have hB_congr : memorylessWindowBurnt alpha ((n : ℝ) * T)
          (boundedTimeFieldExtend hp_n.a_lt_b.le psi_n.1.1) t.1 x =
          memorylessWindowBurnt alpha ((n : ℝ) * T) psiF t.1 x := by
        rw [memorylessWindowBurnt_def, memorylessWindowBurnt_def]
        refine intervalIntegral.integral_congr fun tau htau ↦ ?_
        rw [uIcc_of_le t.2.1] at htau
        have hmem : tau ∈ Icc ((n : ℝ) * T) ((n : ℝ) * T + T) := ⟨htau.1, htau.2.trans t.2.2⟩
        rw [boundedTimeFieldExtend_of_mem _ _ hmem]; rfl
      change (memorylessWindowMap hp_n psi_n).1.1 x t = psiF t.1 x
      rw [memorylessWindowMap_fst_apply, memorylessWindowOpF_def, hB_congr, hI_congr t x,
        ← memorylessWindowOpF_def]
      exact (h_win_ops t.1 t.2 x).1.symm
    · ext x t
      change (memorylessWindowMap hp_n psi_n).1.2 x t = psiG t.1 x
      rw [memorylessWindowMap_snd_apply, memorylessWindowOpG_def, hI_congr t x,
        ← memorylessWindowOpG_def]
      exact (h_win_ops t.1 t.2 x).2.symm
  have heq_n : psi_n = memorylessWindowIter hg n := memorylessWindowFixedPt_unique hp_n hfix_n
  intro t ht x
  have hsol_eq := memorylessGlobalSol_eq_windowIter hg n ht x
  have h1 : psiF t x = boundedTimeFieldExtend hp_n.a_lt_b.le psi_n.1.1 t x := by
    rw [boundedTimeFieldExtend_of_mem _ _ ht]; rfl
  have h2 : psiG t x = boundedTimeFieldExtend hp_n.a_lt_b.le psi_n.1.2 t x := by
    rw [boundedTimeFieldExtend_of_mem _ _ ht]; rfl
  rw [hsol_eq.1, hsol_eq.2, h1, h2, heq_n]; exact ⟨rfl, rfl⟩

/-! ### 3. Global Uniqueness and Existence-Uniqueness Theorems -/

/-- Global uniqueness of solutions across all windows $[nT, (n+1)T]$: under
`hg : MemorylessGlobalAssumptions μ alpha W T M W_bar f g`, any time-continuous, spatially
measurable pair $(\psi^F, \psi^G)$ satisfying $0 \le \psi^G \le M$, $|\psi^F| \le 2M$, and the
nonlinear memoryless integral system with $|\psi^F|$ on $[0, \infty) \times X$ coincides with
`(memorylessGlobalSolF hg, memorylessGlobalSolG hg)` for all $t \ge 0$ and $\mathbf{x} \in X$. -/
theorem memorylessGlobalSol_unique
    (hg : MemorylessGlobalAssumptions μ alpha W T M W_bar f g)
    {psiF psiG : ℝ → X → ℝ}
    (hF_cont : ∀ x, ContinuousOn (fun t ↦ psiF t x) (Ici 0))
    (hG_cont : ∀ x, ContinuousOn (fun t ↦ psiG t x) (Ici 0))
    (hG_nn : ∀ t, 0 ≤ t → ∀ x, 0 ≤ psiG t x)
    (hG_le : ∀ t, 0 ≤ t → ∀ x, psiG t x ≤ M)
    (hF_bdd : ∀ t, 0 ≤ t → ∀ x, |psiF t x| ≤ 2 * M)
    (hF_meas : ∀ t, 0 ≤ t → Measurable (psiF t))
    (hG_meas : ∀ t, 0 ≤ t → Measurable (psiG t))
    (hsol : ∀ t, 0 ≤ t → ∀ x,
      psiF t x = f x - burntDensity alpha psiF t x +
        cumulativeIgnitedDensity μ psiG W (fun tau y ↦ |psiF tau y|) t x ∧
      psiG t x = g x - cumulativeIgnitedDensity μ psiG W (fun tau y ↦ |psiF tau y|) t x) :
    ∀ t, 0 ≤ t → ∀ x,
      psiF t x = memorylessGlobalSolF hg t x ∧ psiG t x = memorylessGlobalSolG hg t x := by
  have hwin : ∀ (n : ℕ), ∀ t ∈ Icc ((n : ℝ) * T) ((n : ℝ) * T + T), ∀ x,
      psiF t x = memorylessGlobalSolF hg t x ∧ psiG t x = memorylessGlobalSolG hg t x := by
    intro n
    induction n with
    | zero =>
      refine window_restriction_eq_windowIter hg hF_cont hG_cont hG_nn hG_le hF_bdd hF_meas
        hG_meas hsol 0 fun x ↦ ?_
      have hs0 := hsol 0 le_rfl x
      simp only [burntDensity_zero, cumulativeIgnitedDensity_zero, sub_zero, add_zero] at hs0
      simpa only [Nat.cast_zero, zero_mul, memorylessWindowIterInit_zero_fst,
        memorylessWindowIterInit_zero_snd] using hs0
    | succ n ih =>
      refine window_restriction_eq_windowIter hg hF_cont hG_cont hG_nn hG_le hF_bdd hF_meas
        hG_meas hsol (n + 1) fun x ↦ ?_
      have hn_mem : (n : ℝ) * T + T ∈ Icc ((n : ℝ) * T) ((n : ℝ) * T + T) :=
        ⟨by linarith [hg.T_pos], le_rfl⟩
      have ha_eq : ((n + 1 : ℕ) : ℝ) * T = (n : ℝ) * T + T := by push_cast; ring
      have heq_prev := ih ((n : ℝ) * T + T) hn_mem x
      have hsol_prev := memorylessGlobalSol_eq_windowIter hg n hn_mem x
      rw [ha_eq, memorylessWindowIterInit_succ_fst, memorylessWindowIterInit_succ_snd]
      exact ⟨heq_prev.1.trans hsol_prev.1, heq_prev.2.trans hsol_prev.2⟩
  intro t ht x
  exact hwin (memorylessWindowIndex T t) t (mem_window_memorylessWindowIndex hg.T_pos ht) x

/-- Global uniqueness of non-negative solutions of the signed memoryless integral system without
$|\cdot|$: under `hg : MemorylessGlobalAssumptions μ alpha W T M W_bar f g`, any time-continuous,
spatially measurable pair $(\psi^F, \psi^G)$ satisfying $0 \le \psi^F \le 2M$,
$0 \le \psi^G \le M$, and the signed firing and green integral equations on $[0, \infty) \times X$
coincides with `(memorylessGlobalSolF hg, memorylessGlobalSolG hg)` for all $t \ge 0$ and
$\mathbf{x} \in X$. -/
theorem memorylessGlobalSol_unique_signed
    (hg : MemorylessGlobalAssumptions μ alpha W T M W_bar f g)
    {psiF psiG : ℝ → X → ℝ}
    (hF_cont : ∀ x, ContinuousOn (fun t ↦ psiF t x) (Ici 0))
    (hG_cont : ∀ x, ContinuousOn (fun t ↦ psiG t x) (Ici 0))
    (hF_nn : ∀ t, 0 ≤ t → ∀ x, 0 ≤ psiF t x)
    (hF_le : ∀ t, 0 ≤ t → ∀ x, psiF t x ≤ 2 * M)
    (hG_nn : ∀ t, 0 ≤ t → ∀ x, 0 ≤ psiG t x)
    (hG_le : ∀ t, 0 ≤ t → ∀ x, psiG t x ≤ M)
    (hF_meas : ∀ t, 0 ≤ t → Measurable (psiF t))
    (hG_meas : ∀ t, 0 ≤ t → Measurable (psiG t))
    (hsol : ∀ t, 0 ≤ t → ∀ x,
      psiF t x = f x - burntDensity alpha psiF t x +
        cumulativeIgnitedDensity μ psiG W psiF t x ∧
      psiG t x = g x - cumulativeIgnitedDensity μ psiG W psiF t x) :
    ∀ t, 0 ≤ t → ∀ x,
      psiF t x = memorylessGlobalSolF hg t x ∧ psiG t x = memorylessGlobalSolG hg t x := by
  have hF_bdd : ∀ t, 0 ≤ t → ∀ x, |psiF t x| ≤ 2 * M := fun t ht x ↦ by
    rw [abs_of_nonneg (hF_nn t ht x)]; exact hF_le t ht x
  have hsol_abs : ∀ t, 0 ≤ t → ∀ x,
      psiF t x = f x - burntDensity alpha psiF t x +
        cumulativeIgnitedDensity μ psiG W (fun tau y ↦ |psiF tau y|) t x ∧
      psiG t x = g x -
        cumulativeIgnitedDensity μ psiG W (fun tau y ↦ |psiF tau y|) t x := fun t ht x ↦ by
    have habs : cumulativeIgnitedDensity μ psiG W (fun tau y ↦ |psiF tau y|) t x =
        cumulativeIgnitedDensity μ psiG W psiF t x :=
      cumulativeIgnitedDensity_abs_eq x fun tau htau y ↦ by
        rw [uIcc_of_le ht] at htau; exact hF_nn tau htau.1 y
    rw [habs]; exact hsol t ht x
  exact memorylessGlobalSol_unique hg hF_cont hG_cont hG_nn hG_le hF_bdd hF_meas hG_meas hsol_abs

/-- Global existence and uniqueness for the nonlinear memoryless forest-fire integral system with
$|\psi^F|$ on $[0, \infty) \times X$: under `MemorylessGlobalAssumptions`, there exists a pair
$(\psi^F, \psi^G)$ that is time-continuous on $[0, \infty)$, spatially measurable at every
$t \ge 0$, non-negative with $\psi^F + \psi^G \le M$, solves the $|\psi^F|$ integral system on
$[0, \infty) \times X$, and is unique among all time-continuous, spatially measurable solutions
satisfying $0 \le \phi^G$ and $|\phi^F| \le 2M$ (with $\phi^G \le g \le M$ derived automatically
from the green evolution equation). -/
theorem memoryless_global_solution_existsUnique
    (hg : MemorylessGlobalAssumptions μ alpha W T M W_bar f g) :
    ∃ psiF psiG : ℝ → X → ℝ,
      (∀ x, ContinuousOn (fun t ↦ psiF t x) (Ici 0)) ∧
      (∀ x, ContinuousOn (fun t ↦ psiG t x) (Ici 0)) ∧
      (∀ t, 0 ≤ t → Measurable (psiF t) ∧ Measurable (psiG t)) ∧
      (∀ t, 0 ≤ t → ∀ x, 0 ≤ psiF t x ∧ 0 ≤ psiG t x ∧ psiF t x + psiG t x ≤ M) ∧
      (∀ t, 0 ≤ t → ∀ x,
        psiF t x = f x - burntDensity alpha psiF t x +
          cumulativeIgnitedDensity μ psiG W (fun tau y ↦ |psiF tau y|) t x ∧
        psiG t x = g x -
          cumulativeIgnitedDensity μ psiG W (fun tau y ↦ |psiF tau y|) t x) ∧
      (∀ phiF phiG : ℝ → X → ℝ,
        (∀ x, ContinuousOn (fun t ↦ phiF t x) (Ici 0)) →
        (∀ x, ContinuousOn (fun t ↦ phiG t x) (Ici 0)) →
        (∀ t, 0 ≤ t → Measurable (phiF t)) →
        (∀ t, 0 ≤ t → Measurable (phiG t)) →
        (∀ t, 0 ≤ t → ∀ x, 0 ≤ phiG t x) →
        (∀ t, 0 ≤ t → ∀ x, |phiF t x| ≤ 2 * M) →
        (∀ t, 0 ≤ t → ∀ x,
          phiF t x = f x - burntDensity alpha phiF t x +
            cumulativeIgnitedDensity μ phiG W (fun tau y ↦ |phiF tau y|) t x ∧
          phiG t x = g x -
            cumulativeIgnitedDensity μ phiG W (fun tau y ↦ |phiF tau y|) t x) →
        ∀ t, 0 ≤ t → ∀ x, phiF t x = psiF t x ∧ phiG t x = psiG t x) := by
  refine ⟨memorylessGlobalSolF hg, memorylessGlobalSolG hg,
    fun x ↦ (memorylessGlobalSol_continuousOn hg x).1,
    fun x ↦ (memorylessGlobalSol_continuousOn hg x).2,
    fun _ ht ↦ memorylessGlobalSol_measurable hg ht,
    fun _ ht x ↦ memorylessGlobalSol_bounds hg ht x,
    memorylessGlobalSol_solves_system1 hg, ?_⟩
  intro phiF phiG hFc hGc hFm hGm hGnn hFbdd hsol
  have hGle : ∀ t, 0 ≤ t → ∀ x, phiG t x ≤ M := fun t ht x ↦ by
    have hI_nn : 0 ≤ cumulativeIgnitedDensity μ phiG W (fun tau y ↦ |phiF tau y|) t x := by
      rw [cumulativeIgnitedDensity_def]
      refine intervalIntegral.integral_nonneg ht fun tau htau ↦ ?_
      rw [fireSpreadingFlux_def]
      exact integral_nonneg fun y ↦
        mul_nonneg (mul_nonneg (hGnn tau htau.1 x) (hg.W_nonneg tau htau.1 x y)) (abs_nonneg _)
    linarith [(hsol t ht x).2, hI_nn, hg.f_nonneg x, hg.f_add_g_le x]
  exact memorylessGlobalSol_unique hg hFc hGc hGnn hGle hFbdd hFm hGm hsol

/-- Global existence and uniqueness for the signed memoryless forest-fire integral system without
$|\cdot|$ on $[0, \infty) \times X$: under `MemorylessGlobalAssumptions`, there exists a pair
$(\psi^F, \psi^G)$ that is time-continuous on $[0, \infty)$, spatially measurable at every
$t \ge 0$, non-negative with $\psi^F + \psi^G \le M$, solves the signed integral system on
$[0, \infty) \times X$, and is unique among all non-negative time-continuous, spatially measurable
solutions (with upper bounds $\phi^F \le M \le 2M$ and $\phi^G \le M$ derived automatically from
mass balance). -/
theorem memoryless_signed_global_solution_existsUnique
    (hg : MemorylessGlobalAssumptions μ alpha W T M W_bar f g) :
    ∃ psiF psiG : ℝ → X → ℝ,
      (∀ x, ContinuousOn (fun t ↦ psiF t x) (Ici 0)) ∧
      (∀ x, ContinuousOn (fun t ↦ psiG t x) (Ici 0)) ∧
      (∀ t, 0 ≤ t → Measurable (psiF t) ∧ Measurable (psiG t)) ∧
      (∀ t, 0 ≤ t → ∀ x, 0 ≤ psiF t x ∧ 0 ≤ psiG t x ∧ psiF t x + psiG t x ≤ M) ∧
      (∀ t, 0 ≤ t → ∀ x,
        psiF t x = f x - burntDensity alpha psiF t x +
          cumulativeIgnitedDensity μ psiG W psiF t x ∧
        psiG t x = g x - cumulativeIgnitedDensity μ psiG W psiF t x) ∧
      (∀ phiF phiG : ℝ → X → ℝ,
        (∀ x, ContinuousOn (fun t ↦ phiF t x) (Ici 0)) →
        (∀ x, ContinuousOn (fun t ↦ phiG t x) (Ici 0)) →
        (∀ t, 0 ≤ t → Measurable (phiF t)) →
        (∀ t, 0 ≤ t → Measurable (phiG t)) →
        (∀ t, 0 ≤ t → ∀ x, 0 ≤ phiF t x) →
        (∀ t, 0 ≤ t → ∀ x, 0 ≤ phiG t x) →
        (∀ t, 0 ≤ t → ∀ x,
          phiF t x = f x - burntDensity alpha phiF t x +
            cumulativeIgnitedDensity μ phiG W phiF t x ∧
          phiG t x = g x - cumulativeIgnitedDensity μ phiG W phiF t x) →
        ∀ t, 0 ≤ t → ∀ x, phiF t x = psiF t x ∧ phiG t x = psiG t x) := by
  refine ⟨memorylessGlobalSolF hg, memorylessGlobalSolG hg,
    fun x ↦ (memorylessGlobalSol_continuousOn hg x).1,
    fun x ↦ (memorylessGlobalSol_continuousOn hg x).2,
    fun _ ht ↦ memorylessGlobalSol_measurable hg ht,
    fun _ ht x ↦ memorylessGlobalSol_bounds hg ht x,
    memorylessGlobalSol_solves_signed_system hg, ?_⟩
  intro phiF phiG hFc hGc hFm hGm hFnn hGnn hsol
  have hsum_le : ∀ t, 0 ≤ t → ∀ x, phiF t x + phiG t x ≤ M := fun t ht x ↦ by
    have hB_nn : 0 ≤ burntDensity alpha phiF t x := by
      rw [burntDensity_def]
      exact intervalIntegral.integral_nonneg ht fun tau htau ↦
        mul_nonneg (hg.alpha_nonneg tau htau.1 x) (hFnn tau htau.1 x)
    linarith [(hsol t ht x).1, (hsol t ht x).2, hB_nn, hg.f_add_g_le x]
  have hFle : ∀ t, 0 ≤ t → ∀ x, phiF t x ≤ 2 * M := fun t ht x ↦ by
    linarith [hsum_le t ht x, hGnn t ht x, hg.M_pos]
  have hGle : ∀ t, 0 ≤ t → ∀ x, phiG t x ≤ M := fun t ht x ↦ by
    linarith [hsum_le t ht x, hFnn t ht x]
  exact memorylessGlobalSol_unique_signed hg hFc hGc hFnn hFle hGnn hGle hFm hGm hsol

end GlobalUniqueness

end Papers.arxiv_2309_00660

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Imre Fekete, Lajos Lóczi, "Linear multistep
   methods with repeated global Richardson extrapolation", arXiv:2307.01345 (v1),
   https://arxiv.org/abs/2307.01345. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.GeneralLinear.ErrorExpansion
public import Papers.arxiv_2307_01345.BaseMethods
public import Papers.arxiv_2307_01345.Defs
public import Papers.arxiv_2307_01345.GLMReformulation

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Convergence Acceleration of LMM-RGRE Methods

Complete formalization of Section 2 (`\label{secconv}`) of `arXiv:2307.01345v1`:

1. **Starting-value asymptotic expansions (`HasLMMStartingExpansion`)**: characterization of
   asymptotic starting-value error expansions in powers of $h$ and derivation from $C^{p+\ell}$
   smoothness together with the $\mathcal{O}(h^p)$ closeness bound `\boxed{a3}` via
   `NumericalAnalysis.hasStageStartingExpansion_of_contDiff`.
2. **Theorem `\label{convergencethm}` (`hasAsymptoticErrorExpansion_of_lmm`,
   `convergencethm_general`, `convergencethm`)**: asymptotic global error expansion along LMM
   trajectories on $[t_0, t_{\mathrm{final}}]$ and order-$p + \ell$ convergence acceleration of
   $r_n^{[\ell]}(h)$ (and specifically $r_n^{[1]}(h)$, $r_n^{[2]}(h)$, $r_n^{[3]}(h)$ in
   `\eqref{egyszeresRE}`–`\eqref{haromszorosRE}`).
3. **Corollary `\label{maincorollary}` (`maincorollary_abGeneral`, `maincorollary_amGeneral`,
   `maincorollary_bdfGeneral`)**: verification of `\boxed{a2}` and `\boxed{a4}` and convergence
   acceleration for $\mathrm{AB}k$ ($k \ge 2$), $\mathrm{AM}k$ ($k \ge 2$), and $\mathrm{BDF}k$
   ($2 \le k \le 6$).
4. **Sharpness counterexample and non-degenerate 2D witness**: counterexample showing that
   `\boxed{a3}` without a starting-value asymptotic expansion is insufficient for order $p + 1$,
   and a concrete non-scalar $2$-dimensional ODE witness jointly satisfying all hypotheses.

## Main declarations

- `Papers.arxiv_2307_01345.HasLMMStartingExpansion`,
  `Papers.arxiv_2307_01345.hasLMMStartingExpansion_of_contDiff`: asymptotic starting-value error
  expansions and smooth starting-procedure criterion.
- `Papers.arxiv_2307_01345.hasAsymptoticErrorExpansion_of_lmm`,
  `Papers.arxiv_2307_01345.convergencethm_general`,
  `Papers.arxiv_2307_01345.convergencethm`: Theorem `\label{convergencethm}` for general $\ell$
  and $\ell = 1, 2, 3$.
- `Papers.arxiv_2307_01345.satisfiesPaperStrictRootCondition_abGeneral`,
  `Papers.arxiv_2307_01345.satisfiesPaperStrictRootCondition_amGeneral`,
  `Papers.arxiv_2307_01345.satisfiesPaperStrictRootCondition_bdfGeneral`,
  `Papers.arxiv_2307_01345.maincorollary_abGeneral`,
  `Papers.arxiv_2307_01345.maincorollary_amGeneral`,
  `Papers.arxiv_2307_01345.maincorollary_bdfGeneral`: Corollary `\label{maincorollary}`.
- `Papers.arxiv_2307_01345.convergencethm_counterexample_without_starting_expansion`,
  `Papers.arxiv_2307_01345.convergencethm_nonvacuous_harmonic_ab2`: counterexample to
  unaugmented `\boxed{a3}` and non-degenerate $2$-dimensional joint witness.

## Source correspondence

- `FL_ArXiv.tex` (`arXiv:2307.01345v1`):
  - Assumptions `\boxed{a1}`–`\boxed{a4}` (`FL_ArXiv.tex:180-187`) and Theorem
    `\label{convergencethm}` (`FL_ArXiv.tex:194-232`): `HasLMMStartingExpansion`,
    `hasLMMStartingExpansion_of_contDiff`, `hasAsymptoticErrorExpansion_of_lmm`,
    `convergencethm_general`, `convergencethm_general_of_contDiff_start`, `convergencethm`.
  - Section 2 remark and Corollary `\label{maincorollary}` (`FL_ArXiv.tex:263-272`):
    `charpoly_paperCompanionMatrix_abGeneral`, `charpoly_paperCompanionMatrix_amGeneral`,
    `satisfiesPaperStrictRootCondition_abGeneral`, `satisfiesPaperStrictRootCondition_amGeneral`,
    `satisfiesPaperStrictRootCondition_bdfGeneral`, `maincorollary_abGeneral`,
    `maincorollary_amGeneral`, `maincorollary_bdfGeneral`, `maincorollary_ab2`,
    `maincorollary_ab3`, `maincorollary_am2`, `maincorollary_bdf2`, `maincorollary_bdf3`.

## Formalization notes

- `FL_ArXiv.tex:184-198` and `FL_ArXiv.tex:219`: assumption `\boxed{a3}` requires only
  $\mathcal{O}(h^p)$-closeness of the $k$ starting values (also written with $t_0 = 0$ shift
  $y(j h)$ in place of $y(t_0 + j h)$), without requiring an asymptotic expansion of the starting
  values in powers of $h$ as needed by Hairer--Nørsett--Wanner Section III.9, Theorem 9.1.
  Formalized in `convergencethm_counterexample_without_starting_expansion` and resolved by
  `HasLMMStartingExpansion` / `hasLMMStartingExpansion_of_contDiff`.
-/

public section

namespace Papers.arxiv_2307_01345

open Polynomial

section StartingExpansion

/-- Asymptotic starting-value error expansion of order $p$ and length $\ell$ for a $k$-step
linear multistep method: there exist step-size-independent vectors $c_q \in E^k$ ($0 \le q < \ell$)
and a bounded remainder $R_0 : \mathbb{R} \to E^k$ such that for all $h \in (0, h_0]$ and
$j \in \mathrm{Fin}\,k$,
$y_j(h) - y(t_0 + j h) = \sum_{q=0}^{\ell-1} h^{p+q} c_{q,j} + h^{p+\ell} R_{0,j}(h)$ with
$\|R_{0,j}(h)\| \le C_{\mathrm{init}}$. -/
def HasLMMStartingExpansion {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k p ℓ : ℕ) (y : ℝ → E) (ySeq : ℝ → ℕ → E) (t₀ h₀ C_init : ℝ) : Prop :=
  ∃ (c : ℕ → Fin k → E) (R₀ : ℝ → Fin k → E),
    ∀ h ∈ Set.Ioc (0 : ℝ) h₀, ∀ j : Fin k,
      ySeq h j - y (t₀ + ((j : ℕ) : ℝ) * h) =
        (∑ q ∈ Finset.range ℓ, (h ^ (p + q)) • c q j) + (h ^ (p + ℓ)) • R₀ h j ∧
      ‖R₀ h j‖ ≤ C_init

/-- Definitional unfolding of `HasLMMStartingExpansion`. -/
lemma hasLMMStartingExpansion_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k p ℓ : ℕ) (y : ℝ → E) (ySeq : ℝ → ℕ → E) (t₀ h₀ C_init : ℝ) :
    HasLMMStartingExpansion k p ℓ y ySeq t₀ h₀ C_init =
      (∃ (c : ℕ → Fin k → E) (R₀ : ℝ → Fin k → E),
        ∀ h ∈ Set.Ioc (0 : ℝ) h₀, ∀ j : Fin k,
          ySeq h j - y (t₀ + ((j : ℕ) : ℝ) * h) =
            (∑ q ∈ Finset.range ℓ, (h ^ (p + q)) • c q j) + (h ^ (p + ℓ)) • R₀ h j ∧
          ‖R₀ h j‖ ≤ C_init) := by rfl

/-- Logical characterization of `HasLMMStartingExpansion`. -/
@[simp, grind =] lemma hasLMMStartingExpansion_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k p ℓ : ℕ} {y : ℝ → E} {ySeq : ℝ → ℕ → E} {t₀ h₀ C_init : ℝ} :
    HasLMMStartingExpansion k p ℓ y ySeq t₀ h₀ C_init ↔
      ∃ (c : ℕ → Fin k → E) (R₀ : ℝ → Fin k → E),
        ∀ h ∈ Set.Ioc (0 : ℝ) h₀, ∀ j : Fin k,
          ySeq h j - y (t₀ + ((j : ℕ) : ℝ) * h) =
            (∑ q ∈ Finset.range ℓ, (h ^ (p + q)) • c q j) + (h ^ (p + ℓ)) • R₀ h j ∧
          ‖R₀ h j‖ ≤ C_init := by rfl

/-- Smooth starting procedures satisfying the $\mathcal{O}(h^p)$ closeness bound `\boxed{a3}`
automatically admit an asymptotic starting-value expansion `HasLMMStartingExpansion` of any
order length $\ell$. -/
theorem hasLMMStartingExpansion_of_contDiff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {k p : ℕ} (ℓ : ℕ) (hp : 1 ≤ p)
    {y : ℝ → E} {ySeq : ℝ → ℕ → E} {t₀ h₀ C₀ : ℝ}
    (hh₀ : 0 < h₀)
    (hcd : ∀ j : Fin k,
      ContDiff ℝ (p + ℓ : ℕ) (fun h ↦ ySeq h j - y (t₀ + ((j : ℕ) : ℝ) * h)))
    (hbound : ∀ h ∈ Set.Ioc (0 : ℝ) h₀, ∀ j : Fin k,
      ‖ySeq h j - y (t₀ + ((j : ℕ) : ℝ) * h)‖ ≤ C₀ * h ^ p) :
    ∃ C_init ≥ (0 : ℝ), HasLMMStartingExpansion k p ℓ y ySeq t₀ h₀ C_init := by
  have _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let Z : ℝ → ℝ → Fin k → E := fun _ h r ↦ y (t₀ + ((Fin.rev r : ℕ) : ℝ) * h)
  let Y₀ : ℝ → Fin k → E := fun h r ↦ ySeq h (Fin.rev r)
  have hpi_cd : ContDiff ℝ (p + ℓ : ℕ) (fun h ↦ Y₀ h - Z t₀ h) := by
    rw [contDiff_pi]
    intro r
    exact hcd (Fin.rev r)
  let C₀' : ℝ := max C₀ 0
  have hpi_bound : ∀ h ∈ Set.Ioc (0 : ℝ) h₀, ‖Y₀ h - Z t₀ h‖ ≤ C₀' * h ^ p := by
    intro h hh
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg (le_max_right C₀ 0) (pow_nonneg hh.1.le p))).mpr
      fun r ↦ ?_
    exact (hbound h hh (Fin.rev r)).trans
      (mul_le_mul_of_nonneg_right (le_max_left C₀ 0) (pow_nonneg hh.1.le p))
  obtain ⟨C_init, hC_init, hexp⟩ :=
    NumericalAnalysis.hasStageStartingExpansion_of_contDiff (Z := Z) (Y₀ := Y₀) (t₀ := t₀)
      ℓ hp hh₀ hpi_cd hpi_bound
  rw [NumericalAnalysis.hasStageStartingExpansion_iff] at hexp
  obtain ⟨c, R₀, hspec⟩ := hexp
  refine ⟨C_init, hC_init, fun q j ↦ c q (Fin.rev j), fun h j ↦ R₀ h (Fin.rev j), ?_⟩
  intro h hh j
  obtain ⟨heq, hnorm⟩ := hspec h hh
  have heq_j := congr_fun heq (Fin.rev j)
  simp only [Pi.sub_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
    Y₀, Z, Fin.rev_rev] at heq_j
  exact ⟨heq_j, (norm_le_pi_norm (R₀ h) (Fin.rev j)).trans hnorm⟩

private lemma hasStageStartingExpansion_lmmRefProfile_of_hasLMMStartingExpansion
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k p ℓ : ℕ} (hk : 1 ≤ k)
    {y yExt : ℝ → E} {ySeq : ℝ → ℕ → E} {t₀ tFinal h₀ h₁ C_init : ℝ}
    (hh₁_h₀ : h₁ ≤ h₀) (hh₁_step : h₁ ≤ (tFinal - t₀) / (k : ℝ))
    (hyExt_eq : ∀ t ∈ Set.Icc t₀ tFinal, yExt t = y t)
    (hstart : HasLMMStartingExpansion k p ℓ y ySeq t₀ h₀ C_init) :
    NumericalAnalysis.HasStageStartingExpansion p ℓ (lmmRefProfile k yExt)
      (fun h r ↦ ySeq h (Fin.rev r)) t₀ h₁ C_init := by
  rw [NumericalAnalysis.hasStageStartingExpansion_iff]
  obtain ⟨c, R₀, hc⟩ := hstart
  refine ⟨fun q r ↦ c q (Fin.rev r), fun h r ↦ R₀ h (Fin.rev r), fun h hh ↦ ?_⟩
  have hh_h₀ : h ∈ Set.Ioc (0 : ℝ) h₀ := ⟨hh.1, hh.2.trans hh₁_h₀⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hkh_le : (k : ℝ) * h ≤ tFinal - t₀ := by
    calc (k : ℝ) * h ≤ (k : ℝ) * h₁ := mul_le_mul_of_nonneg_left hh.2 hk_pos.le
      _ ≤ (k : ℝ) * ((tFinal - t₀) / (k : ℝ)) := mul_le_mul_of_nonneg_left hh₁_step hk_pos.le
      _ = tFinal - t₀ := mul_div_cancel₀ _ hk_pos.ne'
  refine ⟨?_, ?_⟩
  · ext r
    obtain ⟨heq, _⟩ := hc h hh_h₀ (Fin.rev r)
    have hidx : k - 1 - (r : ℕ) = (Fin.rev r : ℕ) := by
      rw [Fin.val_rev]
      omega
    have hrev_le : ((Fin.rev r : ℕ) : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast (Fin.rev r).isLt.le
    have ht_mem : t₀ + ((Fin.rev r : ℕ) : ℝ) * h ∈ Set.Icc t₀ tFinal :=
      ⟨by linarith [mul_nonneg (Nat.cast_nonneg (Fin.rev r : ℕ)) hh.1.le],
        by linarith [mul_le_mul_of_nonneg_right hrev_le hh.1.le]⟩
    have href : lmmRefProfile k yExt t₀ h r = y (t₀ + ((Fin.rev r : ℕ) : ℝ) * h) := by
      rw [lmmRefProfile_apply, hidx, hyExt_eq _ ht_mem]
    simp only [Pi.sub_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, href]
    exact heq
  · refine (pi_norm_le_iff_of_nonneg ?_).mpr fun r ↦ (hc h hh_h₀ (Fin.rev r)).2
    exact le_trans (norm_nonneg (R₀ h ⟨0, hk⟩)) (hc h hh_h₀ ⟨0, hk⟩).2

end StartingExpansion

section ConvergenceTheorem

private lemma isConsistent_of_isConsistentOfOrder {k p : ℕ} {M : LinearMultistep k}
    (hp : 1 ≤ p) (hord : M.IsConsistentOfOrder p) : M.IsConsistent := by
  rw [LinearMultistep.isConsistent_def]
  have h := LinearMultistep.isConsistentOfOrder_iff.mp hord
  exact ⟨h 0 (by omega), h 1 hp⟩

/-- Core asymptotic global error expansion along LMM trajectories on $[t_0, t_{\mathrm{final}}]$
under `\boxed{a1}`–`\boxed{a4}` (with asymptotic starting-value expansion `hstart` and local
root-branch proximity `hbranch` for implicit methods). -/
theorem hasAsymptoticErrorExpansion_of_lmm
    {k : ℕ} (hk : 1 ≤ k) (M : LinearMultistep k)
    (hαk : M.alpha (Fin.last k) ≠ 0)
    {p : ℕ} (hp : 1 ≤ p) (hordp : M.IsConsistentOfOrder p)
    (ha4 : SatisfiesPaperStrictRootCondition M)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (f : ℝ → E → E) (ℓ : ℕ)
    (hf : ContDiff ℝ (p + 2 * ℓ + 2 : ℕ) (Function.uncurry f))
    {t₀ tFinal : ℝ} (ht : t₀ < tFinal)
    {U : Set ℝ} (hU : IsOpen U) (hsub : Set.Icc t₀ tFinal ⊆ U)
    {y : ℝ → E} (hy : ∀ t ∈ U, HasDerivAt y (f t (y t)) t)
    {h₀ C_init : ℝ} (hh₀ : 0 < h₀)
    (ySeq : ℝ → ℕ → E)
    (hstart : HasLMMStartingExpansion k p ℓ y ySeq t₀ h₀ C_init)
    (hlmm : ∀ h ∈ Set.Ioc (0 : ℝ) h₀, ∀ N : ℕ,
      t₀ + ((N + (k - 1) : ℕ) : ℝ) * h ≤ tFinal →
      IsLMMTrajectory M f t₀ h (ySeq h) N)
    (hbranch : ¬ M.IsExplicit →
      ∀ r > (0 : ℝ), ∃ h_br > (0 : ℝ),
        ∀ h ∈ Set.Ioc (0 : ℝ) h_br, ∀ n : ℕ,
          t₀ + (n : ℝ) * h ≤ tFinal →
          ‖ySeq h n - y (t₀ + (n : ℝ) * h)‖ ≤ r)
    {tStar : ℝ} (htStar : tStar ∈ Set.Icc t₀ tFinal) :
    ∃ hStar > (0 : ℝ), ∃ C_rem ≥ (0 : ℝ),
      HasAsymptoticErrorExpansion p ℓ (dyadicGridFamily ySeq) (y tStar) t₀ tStar hStar C_rem := by
  classical
  rcases eq_or_lt_of_le htStar.1 with rfl | htStar_gt
  · refine ⟨h₀, hh₀, max C_init 0, le_max_right _ _, ?_⟩
    rw [hasAsymptoticErrorExpansion_def]
    obtain ⟨c, R₀, hc⟩ := hstart
    refine ⟨fun q ↦ c q ⟨0, hk⟩, fun j h ↦ R₀ (h / (2 : ℝ) ^ j) ⟨0, hk⟩, ?_⟩
    intro h hh n hn j _
    have hn_mul : (n : ℝ) * h = 0 := by linarith
    have hn0 : n = 0 := Nat.cast_eq_zero.mp ((mul_eq_zero.mp hn_mul).resolve_right hh.1.ne')
    subst hn0
    have h2j_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    have hh_j : h / (2 : ℝ) ^ j ∈ Set.Ioc (0 : ℝ) h₀ :=
      ⟨div_pos hh.1 (by positivity), (div_le_self hh.1.le h2j_ge1).trans hh.2⟩
    obtain ⟨heq, hnorm⟩ := hc (h / (2 : ℝ) ^ j) hh_j ⟨0, hk⟩
    simp only [Nat.mul_zero, dyadicGridFamily_apply]
    simp only [CharP.cast_eq_zero, zero_mul, add_zero] at heq
    exact ⟨heq, hnorm.trans (le_max_left _ _)⟩
  · have hδ_pos : 0 < tStar - t₀ := sub_pos.mpr htStar_gt
    have hcons : M.IsConsistent := isConsistent_of_isConsistentOfOrder hp hordp
    obtain ⟨G, Ω, yExt, h₀_glm, r_branch, _, hh₀_glm, hr_branch_pos, hyExt_cd, hyExt_eq,
      hΩ_open, hΩ_curve, hΦ_smooth, hloc_all, hstab_imp, htraj_agree⟩ :=
      exists_lmm_glm_reformulation hk M hαk hcons f (m := p + 2 * ℓ + 2) (by omega) hf ht hU hsub
        hy
    obtain ⟨C_loc, _, hloc_glm⟩ := hloc_all hp (by omega) hordp
    have hstab : G.IsStrictlyStable := hstab_imp ha4
    have hZ_smooth : ContDiff ℝ (p + 2 * ℓ + 2 : ℕ) (Function.uncurry (lmmRefProfile k yExt)) :=
      (contDiff_lmmRefProfile k hyExt_cd).of_le (by exact_mod_cast Nat.le_succ _)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
    let h₁ : ℝ := min h₀ (min h₀_glm ((tFinal - t₀) / (k : ℝ)))
    have hh₁_pos : 0 < h₁ := lt_min hh₀ (lt_min hh₀_glm (div_pos (sub_pos.mpr ht) hk_pos))
    have hh₁_h₀ : h₁ ≤ h₀ := min_le_left _ _
    have hh₁_glm : h₁ ≤ h₀_glm := (min_le_right _ _).trans (min_le_left _ _)
    have hh₁_step : h₁ ≤ (tFinal - t₀) / (k : ℝ) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hloc : ∀ t ∈ Set.Icc t₀ tFinal, ∀ h ∈ Set.Ioc (0 : ℝ) h₁,
        t + (k : ℝ) * h ≤ tFinal →
        ‖lmmRefProfile k yExt (t + h) h - G.step t h (lmmRefProfile k yExt t h)‖ ≤
          C_loc * h ^ (p + 1) :=
      fun t ht_icc h hh htk ↦ hloc_glm t ht_icc h ⟨hh.1, hh.2.trans hh₁_glm⟩ htk
    have hinit_stage := hasStageStartingExpansion_lmmRefProfile_of_hasLMMStartingExpansion
      hk hh₁_h₀ hh₁_step hyExt_eq hstart
    obtain ⟨hStar_glm, eComp, hhStar_glm, _, hδ_all⟩ :=
      G.exists_shifted_component_error_expansion ℓ ⟨0, hk⟩ hk hp ht hh₁_pos hstab
        hΩ_open hΩ_curve hZ_smooth hΦ_smooth hloc hinit_stage
    obtain ⟨hδ, hhδ, C_rem, hC_rem, hbound⟩ := hδ_all (tStar - t₀) hδ_pos
    have hbranch_sub : ∃ h_br > (0 : ℝ), ¬ M.IsExplicit →
        ∀ h ∈ Set.Ioc (0 : ℝ) h_br, ∀ n : ℕ,
          t₀ + (n : ℝ) * h ≤ tFinal → ‖ySeq h n - y (t₀ + (n : ℝ) * h)‖ ≤ r_branch := by
      by_cases hexp : M.IsExplicit
      · exact ⟨1, zero_lt_one, fun hne ↦ absurd hexp hne⟩
      · obtain ⟨h_br, hh_br_pos, hbr⟩ := hbranch hexp r_branch hr_branch_pos
        exact ⟨h_br, hh_br_pos, fun _ ↦ hbr⟩
    obtain ⟨h_br, hh_br_pos, hbr⟩ := hbranch_sub
    let hFinal : ℝ := min hδ h_br
    have hhFinal_pos : 0 < hFinal := lt_min hhδ.1 hh_br_pos
    refine ⟨hFinal, hhFinal_pos, C_rem, hC_rem, ?_⟩
    rw [hasAsymptoticErrorExpansion_def]
    let nOf : ℝ → ℕ := fun h ↦ if hn : ∃ m : ℕ, t₀ + (m : ℝ) * h = tStar then hn.choose else 0
    refine ⟨fun q ↦ eComp q tStar, fun j h ↦ ((h / (2 : ℝ) ^ j) ^ (p + ℓ))⁻¹ •
      (ySeq (h / (2 : ℝ) ^ j) (2 ^ j * nOf h) - y tStar -
        ∑ q ∈ Finset.range ℓ, ((h / (2 : ℝ) ^ j) ^ (p + q)) • eComp q tStar), ?_⟩
    intro h hh n hn j _
    have hnOf : nOf h = n := by
      dsimp only [nOf]
      split_ifs with h_ex
      · have hspec := h_ex.choose_spec
        have heq_mul : ((h_ex.choose : ℝ) - (n : ℝ)) * h = 0 := by linarith
        exact Nat.cast_injective
          (sub_eq_zero.mp ((mul_eq_zero.mp heq_mul).resolve_right hh.1.ne'))
      · exact absurd ⟨n, hn⟩ h_ex
    let h_j : ℝ := h / (2 : ℝ) ^ j
    let n_j : ℕ := 2 ^ j * n
    have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    have h2j_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    have hh_j_pos : 0 < h_j := div_pos hh.1 h2j_pos
    have hh_j_le : h_j ≤ h := div_le_self hh.1.le h2j_ge1
    have hh_j_δ : h_j ∈ Set.Ioc (0 : ℝ) hδ :=
      ⟨hh_j_pos, hh_j_le.trans (hh.2.trans (min_le_left _ _))⟩
    have hh_j_glm : h_j ∈ Set.Ioc (0 : ℝ) h₀_glm :=
      ⟨hh_j_pos, hh_j_δ.2.trans (hhδ.2.trans (hhStar_glm.2.trans hh₁_glm))⟩
    have hh_j_h₀ : h_j ∈ Set.Ioc (0 : ℝ) h₀ :=
      ⟨hh_j_pos, hh_j_δ.2.trans (hhδ.2.trans (hhStar_glm.2.trans hh₁_h₀))⟩
    have hh_j_br : h_j ∈ Set.Ioc (0 : ℝ) h_br :=
      ⟨hh_j_pos, hh_j_le.trans (hh.2.trans (min_le_right _ _))⟩
    have htn_j : t₀ + (n_j : ℝ) * h_j = tStar := by
      dsimp only [n_j, h_j]
      push_cast
      have h2j_ne : (2 : ℝ) ^ j ≠ 0 := h2j_pos.ne'
      calc t₀ + (2 : ℝ) ^ j * (n : ℝ) * (h / (2 : ℝ) ^ j)
          = t₀ + (n : ℝ) * h := by field_simp [h2j_ne]
        _ = tStar := hn
    obtain ⟨hk_le, herr_bound⟩ := hbound h_j hh_j_δ n_j (by linarith) (by linarith [htStar.2])
    let N_j : ℕ := n_j - (k - 1)
    have hN_add : N_j + (k - 1) = n_j := Nat.sub_add_cancel hk_le
    have hN_grid : t₀ + ((N_j + (k - 1) : ℕ) : ℝ) * h_j ≤ tFinal := by
      rw [hN_add]
      linarith [htStar.2]
    have htraj_j := htraj_agree hh_j_glm hN_grid (hlmm h_j hh_j_h₀ N_j hN_grid)
      (fun hne m hm ↦ hbr hne h_j hh_j_br m (by
        have hm' : (m : ℝ) ≤ ((N_j + (k - 1) : ℕ) : ℝ) := by exact_mod_cast hm
        linarith [hN_grid, mul_le_mul_of_nonneg_right hm' hh_j_pos.le]))
      N_j le_rfl
    have hcomp_traj :
        G.trajectory t₀ h_j (fun r : Fin k ↦ ySeq h_j (Fin.rev r)) N_j ⟨0, hk⟩ = ySeq h_j n_j := by
      rw [congr_fun htraj_j ⟨0, hk⟩]
      exact congrArg (ySeq h_j) hN_add
    have hcomp_ref :
        lmmRefProfile k yExt (t₀ + ((N_j : ℕ) : ℝ) * h_j) h_j ⟨0, hk⟩ = y tStar := by
      rw [lmmRefProfile_shifted_top hk yExt t₀ h_j hk_le, htn_j, hyExt_eq tStar htStar]
    rw [hcomp_traj, hcomp_ref, htn_j] at herr_bound
    have hh_pow_ne : h_j ^ (p + ℓ) ≠ 0 := pow_ne_zero (p + ℓ) hh_j_pos.ne'
    have hh_pow_pos : 0 < h_j ^ (p + ℓ) := pow_pos hh_j_pos (p + ℓ)
    refine ⟨?_, ?_⟩
    · dsimp only
      rw [dyadicGridFamily_apply, hnOf]
      change ySeq h_j n_j - y tStar =
        (∑ q ∈ Finset.range ℓ, (h_j ^ (p + q)) • eComp q tStar) +
          (h_j ^ (p + ℓ)) • ((h_j ^ (p + ℓ))⁻¹ •
            (ySeq h_j n_j - y tStar - ∑ q ∈ Finset.range ℓ, (h_j ^ (p + q)) • eComp q tStar))
      rw [smul_smul, mul_inv_cancel₀ hh_pow_ne, one_smul]
      abel
    · dsimp only
      rw [hnOf]
      change ‖(h_j ^ (p + ℓ))⁻¹ •
        (ySeq h_j n_j - y tStar - ∑ q ∈ Finset.range ℓ, (h_j ^ (p + q)) • eComp q tStar)‖ ≤ C_rem
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh_pow_pos),
        inv_mul_le_iff₀ hh_pow_pos]
      exact herr_bound.trans_eq (mul_comm _ _)

/-- General-$\ell$ version of Theorem `\label{convergencethm}`: under `\boxed{a1}`–`\boxed{a4}`
and an asymptotic starting-value expansion `HasLMMStartingExpansion`, the $\ell$-fold RGRE
sequence $r_n^{[\ell]}(h)$ converges to $y(t^*)$ with order $p + \ell$ at every fixed grid point
$t^* \in [t_0, t_{\mathrm{final}}]$. -/
theorem convergencethm_general
    {k : ℕ} (hk : 1 ≤ k) (M : LinearMultistep k)
    (hαk : M.alpha (Fin.last k) ≠ 0)
    {p : ℕ} (hp : 1 ≤ p) (hordp : M.IsConsistentOfOrder p)
    (ha4 : SatisfiesPaperStrictRootCondition M)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (f : ℝ → E → E) (ℓ : ℕ)
    (hf : ContDiff ℝ (p + 2 * ℓ + 2 : ℕ) (Function.uncurry f))
    {t₀ tFinal : ℝ} (ht : t₀ < tFinal)
    {U : Set ℝ} (hU : IsOpen U) (hsub : Set.Icc t₀ tFinal ⊆ U)
    {y : ℝ → E} (hy : ∀ t ∈ U, HasDerivAt y (f t (y t)) t)
    {h₀ C_init : ℝ} (hh₀ : 0 < h₀)
    (ySeq : ℝ → ℕ → E)
    (hstart : HasLMMStartingExpansion k p ℓ y ySeq t₀ h₀ C_init)
    (hlmm : ∀ h ∈ Set.Ioc (0 : ℝ) h₀, ∀ N : ℕ,
      t₀ + ((N + (k - 1) : ℕ) : ℝ) * h ≤ tFinal →
      IsLMMTrajectory M f t₀ h (ySeq h) N)
    (hbranch : ¬ M.IsExplicit →
      ∀ r > (0 : ℝ), ∃ h_br > (0 : ℝ),
        ∀ h ∈ Set.Ioc (0 : ℝ) h_br, ∀ n : ℕ,
          t₀ + (n : ℝ) * h ≤ tFinal →
          ‖ySeq h n - y (t₀ + (n : ℝ) * h)‖ ≤ r)
    {tStar : ℝ} (htStar : tStar ∈ Set.Icc t₀ tFinal) :
    ∃ hStar > (0 : ℝ), ∃ C ≥ (0 : ℝ),
      ∀ h ∈ Set.Ioc (0 : ℝ) hStar, ∀ n : ℕ,
        t₀ + (n : ℝ) * h = tStar →
        ‖rgreSeq p ℓ (dyadicGridFamily ySeq h) n - y tStar‖ ≤ C * h ^ (p + ℓ) := by
  obtain ⟨hStar, hhStar, C_rem, hC_rem, hexp⟩ :=
    hasAsymptoticErrorExpansion_of_lmm hk M hαk hp hordp ha4 f ℓ hf ht hU hsub hy
      hh₀ ySeq hstart hlmm hbranch htStar
  exact ⟨hStar, hhStar, rgreLeadConst p ℓ * C_rem, mul_nonneg (rgreLeadConst_nonneg p ℓ) hC_rem,
    fun h hh n hn ↦ rgreSeq_sub_exact_norm_le hp hexp hh n hn⟩

/-- General-$\ell$ version of Theorem `\label{convergencethm}` assuming `\boxed{a3}` together
with $C^{p+\ell}$ smoothness of the starting-value errors. -/
theorem convergencethm_general_of_contDiff_start
    {k : ℕ} (hk : 1 ≤ k) (M : LinearMultistep k)
    (hαk : M.alpha (Fin.last k) ≠ 0)
    {p : ℕ} (hp : 1 ≤ p) (hordp : M.IsConsistentOfOrder p)
    (ha4 : SatisfiesPaperStrictRootCondition M)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (f : ℝ → E → E) (ℓ : ℕ)
    (hf : ContDiff ℝ (p + 2 * ℓ + 2 : ℕ) (Function.uncurry f))
    {t₀ tFinal : ℝ} (ht : t₀ < tFinal)
    {U : Set ℝ} (hU : IsOpen U) (hsub : Set.Icc t₀ tFinal ⊆ U)
    {y : ℝ → E} (hy : ∀ t ∈ U, HasDerivAt y (f t (y t)) t)
    {h₀ C₀ : ℝ} (hh₀ : 0 < h₀)
    (ySeq : ℝ → ℕ → E)
    (hstart_cd : ∀ j : Fin k,
      ContDiff ℝ (p + ℓ : ℕ) (fun h ↦ ySeq h j - y (t₀ + ((j : ℕ) : ℝ) * h)))
    (hstart_bound : ∀ h ∈ Set.Ioc (0 : ℝ) h₀, ∀ j : Fin k,
      ‖ySeq h j - y (t₀ + ((j : ℕ) : ℝ) * h)‖ ≤ C₀ * h ^ p)
    (hlmm : ∀ h ∈ Set.Ioc (0 : ℝ) h₀, ∀ N : ℕ,
      t₀ + ((N + (k - 1) : ℕ) : ℝ) * h ≤ tFinal →
      IsLMMTrajectory M f t₀ h (ySeq h) N)
    (hbranch : ¬ M.IsExplicit →
      ∀ r > (0 : ℝ), ∃ h_br > (0 : ℝ),
        ∀ h ∈ Set.Ioc (0 : ℝ) h_br, ∀ n : ℕ,
          t₀ + (n : ℝ) * h ≤ tFinal →
          ‖ySeq h n - y (t₀ + (n : ℝ) * h)‖ ≤ r)
    {tStar : ℝ} (htStar : tStar ∈ Set.Icc t₀ tFinal) :
    ∃ hStar > (0 : ℝ), ∃ C ≥ (0 : ℝ),
      ∀ h ∈ Set.Ioc (0 : ℝ) hStar, ∀ n : ℕ,
        t₀ + (n : ℝ) * h = tStar →
        ‖rgreSeq p ℓ (dyadicGridFamily ySeq h) n - y tStar‖ ≤ C * h ^ (p + ℓ) := by
  obtain ⟨C_init, _, hstart⟩ :=
    hasLMMStartingExpansion_of_contDiff ℓ hp hh₀ hstart_cd hstart_bound
  exact convergencethm_general hk M hαk hp hordp ha4 f ℓ hf ht hU hsub hy
    hh₀ ySeq hstart hlmm hbranch htStar

/-- Theorem `\label{convergencethm}` (`FL_ArXiv.tex:194-198`): under assumptions
`\boxed{a1}`–`\boxed{a4}` (with $C^{p+3}$ starting-value error smoothness and local branch
proximity for implicit LMMs) and for any fixed grid point $t^* \in [t_0, t_{\mathrm{final}}]$,
the sequences `\eqref{egyszeresRE}`–`\eqref{haromszorosRE}` satisfy
$r_n^{[1]}(h) - y(t^*) = \mathcal{O}(h^{p+1})$,
$r_n^{[2]}(h) - y(t^*) = \mathcal{O}(h^{p+2})$, and
$r_n^{[3]}(h) - y(t^*) = \mathcal{O}(h^{p+3})$. -/
theorem convergencethm
    {k : ℕ} (hk : 1 ≤ k) (M : LinearMultistep k)
    (hαk : M.alpha (Fin.last k) ≠ 0)
    {p : ℕ} (hp : 1 ≤ p) (hordp : M.IsConsistentOfOrder p)
    (ha4 : SatisfiesPaperStrictRootCondition M)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (f : ℝ → E → E)
    (hf : ContDiff ℝ (p + 8 : ℕ) (Function.uncurry f))
    {t₀ tFinal : ℝ} (ht : t₀ < tFinal)
    {U : Set ℝ} (hU : IsOpen U) (hsub : Set.Icc t₀ tFinal ⊆ U)
    {y : ℝ → E} (hy : ∀ t ∈ U, HasDerivAt y (f t (y t)) t)
    {h₀ C₀ : ℝ} (hh₀ : 0 < h₀)
    (ySeq : ℝ → ℕ → E)
    (hstart_cd : ∀ j : Fin k,
      ContDiff ℝ (p + 3 : ℕ) (fun h ↦ ySeq h j - y (t₀ + ((j : ℕ) : ℝ) * h)))
    (hstart_bound : ∀ h ∈ Set.Ioc (0 : ℝ) h₀, ∀ j : Fin k,
      ‖ySeq h j - y (t₀ + ((j : ℕ) : ℝ) * h)‖ ≤ C₀ * h ^ p)
    (hlmm : ∀ h ∈ Set.Ioc (0 : ℝ) h₀, ∀ N : ℕ,
      t₀ + ((N + (k - 1) : ℕ) : ℝ) * h ≤ tFinal →
      IsLMMTrajectory M f t₀ h (ySeq h) N)
    (hbranch : ¬ M.IsExplicit →
      ∀ r > (0 : ℝ), ∃ h_br > (0 : ℝ),
        ∀ h ∈ Set.Ioc (0 : ℝ) h_br, ∀ n : ℕ,
          t₀ + (n : ℝ) * h ≤ tFinal →
          ‖ySeq h n - y (t₀ + (n : ℝ) * h)‖ ≤ r)
    {tStar : ℝ} (htStar : tStar ∈ Set.Icc t₀ tFinal) :
    ∃ hStar > (0 : ℝ), ∃ C₁ ≥ (0 : ℝ), ∃ C₂ ≥ (0 : ℝ), ∃ C₃ ≥ (0 : ℝ),
      ∀ h ∈ Set.Ioc (0 : ℝ) hStar, ∀ n : ℕ,
        t₀ + (n : ℝ) * h = tStar →
        ‖rgreOne p (dyadicGridFamily ySeq h) n - y tStar‖ ≤ C₁ * h ^ (p + 1) ∧
        ‖rgreTwo p (dyadicGridFamily ySeq h) n - y tStar‖ ≤ C₂ * h ^ (p + 2) ∧
        ‖rgreThree p (dyadicGridFamily ySeq h) n - y tStar‖ ≤ C₃ * h ^ (p + 3) := by
  have hf1 : ContDiff ℝ (p + 2 * 1 + 2 : ℕ) (Function.uncurry f) :=
    hf.of_le (by exact_mod_cast (by omega : p + 2 * 1 + 2 ≤ p + 8))
  have hf2 : ContDiff ℝ (p + 2 * 2 + 2 : ℕ) (Function.uncurry f) :=
    hf.of_le (by exact_mod_cast (by omega : p + 2 * 2 + 2 ≤ p + 8))
  have hf3 : ContDiff ℝ (p + 2 * 3 + 2 : ℕ) (Function.uncurry f) :=
    hf.of_le (by exact_mod_cast (by omega : p + 2 * 3 + 2 ≤ p + 8))
  have hcd1 : ∀ j : Fin k, ContDiff ℝ (p + 1 : ℕ) (fun h ↦ ySeq h j - y (t₀ + ((j : ℕ) : ℝ) * h)) :=
    fun j ↦ (hstart_cd j).of_le (by exact_mod_cast (by omega : p + 1 ≤ p + 3))
  have hcd2 : ∀ j : Fin k, ContDiff ℝ (p + 2 : ℕ) (fun h ↦ ySeq h j - y (t₀ + ((j : ℕ) : ℝ) * h)) :=
    fun j ↦ (hstart_cd j).of_le (by exact_mod_cast (by omega : p + 2 ≤ p + 3))
  obtain ⟨h₁, hh₁, C₁, hC₁, hbound1⟩ :=
    convergencethm_general_of_contDiff_start hk M hαk hp hordp ha4 f 1 hf1 ht hU hsub hy
      hh₀ ySeq hcd1 hstart_bound hlmm hbranch htStar
  obtain ⟨h₂, hh₂, C₂, hC₂, hbound2⟩ :=
    convergencethm_general_of_contDiff_start hk M hαk hp hordp ha4 f 2 hf2 ht hU hsub hy
      hh₀ ySeq hcd2 hstart_bound hlmm hbranch htStar
  obtain ⟨h₃, hh₃, C₃, hC₃, hbound3⟩ :=
    convergencethm_general_of_contDiff_start hk M hαk hp hordp ha4 f 3 hf3 ht hU hsub hy
      hh₀ ySeq hstart_cd hstart_bound hlmm hbranch htStar
  let hStar : ℝ := min h₁ (min h₂ h₃)
  have hhStar : 0 < hStar := lt_min hh₁ (lt_min hh₂ hh₃)
  refine ⟨hStar, hhStar, C₁, hC₁, C₂, hC₂, C₃, hC₃, fun h hh n hn ↦ ⟨?_, ?_, ?_⟩⟩
  · rw [← rgreSeq_one]
    exact hbound1 h ⟨hh.1, hh.2.trans (min_le_left _ _)⟩ n hn
  · rw [← rgreSeq_two hp]
    exact hbound2 h ⟨hh.1, hh.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩ n hn
  · rw [← rgreSeq_three hp]
    exact hbound3 h ⟨hh.1, hh.2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩ n hn

end ConvergenceTheorem

section MainCorollary

/-- Characteristic polynomial of `paperCompanionMatrix (abGeneral k)` is
$\zeta^{k-1}(\zeta - 1)$ for $k \ge 1$, so $1$ is the unique non-zero eigenvalue and has
algebraic multiplicity $1$ (`FL_ArXiv.tex:263-264`). -/
theorem charpoly_paperCompanionMatrix_abGeneral {k : ℕ} (hk : 1 ≤ k) :
    (paperCompanionMatrix (abGeneral k)).charpoly = X ^ (k - 1) * (X - 1) := by
  rw [charpoly_paperCompanionMatrix_of_isNormalized (isNormalized_abGeneral k),
    rhoPoly_abGeneral hk]
  have hpow : (X : ℝ[X]) ^ k = X ^ (k - 1) * X := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
  rw [hpow]
  ring

/-- Characteristic polynomial of `paperCompanionMatrix (amGeneral k)` is
$\zeta^{k-1}(\zeta - 1)$ for $k \ge 1$, so $1$ is the unique non-zero eigenvalue and has
algebraic multiplicity $1$ (`FL_ArXiv.tex:263-264`). -/
theorem charpoly_paperCompanionMatrix_amGeneral {k : ℕ} (hk : 1 ≤ k) :
    (paperCompanionMatrix (amGeneral k)).charpoly = X ^ (k - 1) * (X - 1) := by
  rw [charpoly_paperCompanionMatrix_of_isNormalized (isNormalized_amGeneral k),
    rhoPoly_amGeneral hk]
  have hpow : (X : ℝ[X]) ^ k = X ^ (k - 1) * X := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
  rw [hpow]
  ring

/-- Every $k$-step Adams--Bashforth method `abGeneral k` ($k \ge 1$) satisfies assumption
`\boxed{a4}` (`SatisfiesPaperStrictRootCondition`). -/
theorem satisfiesPaperStrictRootCondition_abGeneral {k : ℕ} (hk : 1 ≤ k) :
    SatisfiesPaperStrictRootCondition (abGeneral k) := by
  have hαk : (abGeneral k).alpha (Fin.last k) ≠ 0 := by
    rw [LinearMultistep.isNormalized_iff.mp (isNormalized_abGeneral k)]
    exact one_ne_zero
  exact (satisfiesPaperStrictRootCondition_iff_rhoPoly hαk).mpr (abGeneral_strict_root_structure hk)

/-- Every $k$-step Adams--Moulton method `amGeneral k` ($k \ge 1$) satisfies assumption
`\boxed{a4}` (`SatisfiesPaperStrictRootCondition`). -/
theorem satisfiesPaperStrictRootCondition_amGeneral {k : ℕ} (hk : 1 ≤ k) :
    SatisfiesPaperStrictRootCondition (amGeneral k) := by
  have hαk : (amGeneral k).alpha (Fin.last k) ≠ 0 := by
    rw [LinearMultistep.isNormalized_iff.mp (isNormalized_amGeneral k)]
    exact one_ne_zero
  exact (satisfiesPaperStrictRootCondition_iff_rhoPoly hαk).mpr (amGeneral_strict_root_structure hk)

/-- Every $k$-step BDF method `bdfGeneral k` with $1 \le k \le 6$ satisfies assumption
`\boxed{a4}` (`SatisfiesPaperStrictRootCondition`). -/
theorem satisfiesPaperStrictRootCondition_bdfGeneral {k : ℕ} (hk1 : 1 ≤ k) (hk6 : k ≤ 6) :
    SatisfiesPaperStrictRootCondition (bdfGeneral k) := by
  have hαk : (bdfGeneral k).alpha (Fin.last k) ≠ 0 := by
    rw [LinearMultistep.isNormalized_iff.mp (isNormalized_bdfGeneral hk1)]
    exact one_ne_zero
  exact (satisfiesPaperStrictRootCondition_iff_rhoPoly hαk).mpr
    (bdfGeneral_strict_root_structure hk1 hk6)

/-- The canonical $2$-step BDF method `LinearMultistep.bdf2` satisfies `\boxed{a4}`. -/
theorem satisfiesPaperStrictRootCondition_bdf2 :
    SatisfiesPaperStrictRootCondition LinearMultistep.bdf2 := by
  rw [← bdfGeneral_two]
  exact satisfiesPaperStrictRootCondition_bdfGeneral (by decide) (by decide)

/-- The canonical $3$-step BDF method `LinearMultistep.bdf3` satisfies `\boxed{a4}`. -/
theorem satisfiesPaperStrictRootCondition_bdf3 :
    SatisfiesPaperStrictRootCondition LinearMultistep.bdf3 := by
  rw [← bdfGeneral_three]
  exact satisfiesPaperStrictRootCondition_bdfGeneral (by decide) (by decide)

/-- Corollary `\label{maincorollary}` for $\mathrm{AB}k$ ($k \ge 2$): $k$-step explicit
Adams--Bashforth methods (order $p = k$, requiring no implicit branch assumption) achieve
convergence order $k + \ell$ under $\ell$-fold RGRE and orders $k + 1, k + 2, k + 3$ under
`\eqref{egyszeresRE}`–`\eqref{haromszorosRE}`. -/
theorem maincorollary_abGeneral
    {k : ℕ} (hk : 2 ≤ k)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (f : ℝ → E → E)
    (hf : ContDiff ℝ (k + 8 : ℕ) (Function.uncurry f))
    {t₀ tFinal : ℝ} (ht : t₀ < tFinal)
    {U : Set ℝ} (hU : IsOpen U) (hsub : Set.Icc t₀ tFinal ⊆ U)
    {y : ℝ → E} (hy : ∀ t ∈ U, HasDerivAt y (f t (y t)) t)
    {h₀ C₀ : ℝ} (hh₀ : 0 < h₀)
    (ySeq : ℝ → ℕ → E)
    (hstart_cd : ∀ j : Fin k,
      ContDiff ℝ (k + 3 : ℕ) (fun h ↦ ySeq h j - y (t₀ + ((j : ℕ) : ℝ) * h)))
    (hstart_bound : ∀ h ∈ Set.Ioc (0 : ℝ) h₀, ∀ j : Fin k,
      ‖ySeq h j - y (t₀ + ((j : ℕ) : ℝ) * h)‖ ≤ C₀ * h ^ k)
    (hlmm : ∀ h ∈ Set.Ioc (0 : ℝ) h₀, ∀ N : ℕ,
      t₀ + ((N + (k - 1) : ℕ) : ℝ) * h ≤ tFinal →
      IsLMMTrajectory (abGeneral k) f t₀ h (ySeq h) N)
    {tStar : ℝ} (htStar : tStar ∈ Set.Icc t₀ tFinal) :
    ∃ hStar > (0 : ℝ), ∃ C₁ ≥ (0 : ℝ), ∃ C₂ ≥ (0 : ℝ), ∃ C₃ ≥ (0 : ℝ),
      ∀ h ∈ Set.Ioc (0 : ℝ) hStar, ∀ n : ℕ,
        t₀ + (n : ℝ) * h = tStar →
        ‖rgreOne k (dyadicGridFamily ySeq h) n - y tStar‖ ≤ C₁ * h ^ (k + 1) ∧
        ‖rgreTwo k (dyadicGridFamily ySeq h) n - y tStar‖ ≤ C₂ * h ^ (k + 2) ∧
        ‖rgreThree k (dyadicGridFamily ySeq h) n - y tStar‖ ≤ C₃ * h ^ (k + 3) := by
  have hk1 : 1 ≤ k := by omega
  have hαk : (abGeneral k).alpha (Fin.last k) ≠ 0 := by
    rw [LinearMultistep.isNormalized_iff.mp (isNormalized_abGeneral k)]
    exact one_ne_zero
  exact convergencethm hk1 (abGeneral k) hαk hk1 (isConsistentOfOrder_abGeneral hk1)
    (satisfiesPaperStrictRootCondition_abGeneral hk1) f hf ht hU hsub hy hh₀ ySeq
    hstart_cd hstart_bound hlmm (fun hne ↦ absurd (isExplicit_abGeneral k) hne) htStar

/-- Corollary `\label{maincorollary}` for $\mathrm{AM}k$ ($k \ge 2$): $k$-step implicit
Adams--Moulton methods (order $p = k + 1$) achieve convergence orders $k + 2, k + 3, k + 4$
under `\eqref{egyszeresRE}`–`\eqref{haromszorosRE}`. -/
theorem maincorollary_amGeneral
    {k : ℕ} (hk : 2 ≤ k)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (f : ℝ → E → E)
    (hf : ContDiff ℝ ((k + 1) + 8 : ℕ) (Function.uncurry f))
    {t₀ tFinal : ℝ} (ht : t₀ < tFinal)
    {U : Set ℝ} (hU : IsOpen U) (hsub : Set.Icc t₀ tFinal ⊆ U)
    {y : ℝ → E} (hy : ∀ t ∈ U, HasDerivAt y (f t (y t)) t)
    {h₀ C₀ : ℝ} (hh₀ : 0 < h₀)
    (ySeq : ℝ → ℕ → E)
    (hstart_cd : ∀ j : Fin k,
      ContDiff ℝ ((k + 1) + 3 : ℕ) (fun h ↦ ySeq h j - y (t₀ + ((j : ℕ) : ℝ) * h)))
    (hstart_bound : ∀ h ∈ Set.Ioc (0 : ℝ) h₀, ∀ j : Fin k,
      ‖ySeq h j - y (t₀ + ((j : ℕ) : ℝ) * h)‖ ≤ C₀ * h ^ (k + 1))
    (hlmm : ∀ h ∈ Set.Ioc (0 : ℝ) h₀, ∀ N : ℕ,
      t₀ + ((N + (k - 1) : ℕ) : ℝ) * h ≤ tFinal →
      IsLMMTrajectory (amGeneral k) f t₀ h (ySeq h) N)
    (hbranch : ∀ r > (0 : ℝ), ∃ h_br > (0 : ℝ),
      ∀ h ∈ Set.Ioc (0 : ℝ) h_br, ∀ n : ℕ,
        t₀ + (n : ℝ) * h ≤ tFinal →
        ‖ySeq h n - y (t₀ + (n : ℝ) * h)‖ ≤ r)
    {tStar : ℝ} (htStar : tStar ∈ Set.Icc t₀ tFinal) :
    ∃ hStar > (0 : ℝ), ∃ C₁ ≥ (0 : ℝ), ∃ C₂ ≥ (0 : ℝ), ∃ C₃ ≥ (0 : ℝ),
      ∀ h ∈ Set.Ioc (0 : ℝ) hStar, ∀ n : ℕ,
        t₀ + (n : ℝ) * h = tStar →
        ‖rgreOne (k + 1) (dyadicGridFamily ySeq h) n - y tStar‖ ≤ C₁ * h ^ ((k + 1) + 1) ∧
        ‖rgreTwo (k + 1) (dyadicGridFamily ySeq h) n - y tStar‖ ≤ C₂ * h ^ ((k + 1) + 2) ∧
        ‖rgreThree (k + 1) (dyadicGridFamily ySeq h) n - y tStar‖ ≤ C₃ * h ^ ((k + 1) + 3) := by
  have hk1 : 1 ≤ k := by omega
  have hαk : (amGeneral k).alpha (Fin.last k) ≠ 0 := by
    rw [LinearMultistep.isNormalized_iff.mp (isNormalized_amGeneral k)]
    exact one_ne_zero
  exact convergencethm hk1 (amGeneral k) hαk (by omega) (isConsistentOfOrder_amGeneral hk1)
    (satisfiesPaperStrictRootCondition_amGeneral hk1) f hf ht hU hsub hy hh₀ ySeq
    hstart_cd hstart_bound hlmm (fun _ ↦ hbranch) htStar

/-- Corollary `\label{maincorollary}` for $\mathrm{BDF}k$ ($2 \le k \le 6$): $k$-step implicit
BDF methods (order $p = k$) achieve convergence orders $k + 1, k + 2, k + 3$ under
`\eqref{egyszeresRE}`–`\eqref{haromszorosRE}`. -/
theorem maincorollary_bdfGeneral
    {k : ℕ} (hk2 : 2 ≤ k) (hk6 : k ≤ 6)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (f : ℝ → E → E)
    (hf : ContDiff ℝ (k + 8 : ℕ) (Function.uncurry f))
    {t₀ tFinal : ℝ} (ht : t₀ < tFinal)
    {U : Set ℝ} (hU : IsOpen U) (hsub : Set.Icc t₀ tFinal ⊆ U)
    {y : ℝ → E} (hy : ∀ t ∈ U, HasDerivAt y (f t (y t)) t)
    {h₀ C₀ : ℝ} (hh₀ : 0 < h₀)
    (ySeq : ℝ → ℕ → E)
    (hstart_cd : ∀ j : Fin k,
      ContDiff ℝ (k + 3 : ℕ) (fun h ↦ ySeq h j - y (t₀ + ((j : ℕ) : ℝ) * h)))
    (hstart_bound : ∀ h ∈ Set.Ioc (0 : ℝ) h₀, ∀ j : Fin k,
      ‖ySeq h j - y (t₀ + ((j : ℕ) : ℝ) * h)‖ ≤ C₀ * h ^ k)
    (hlmm : ∀ h ∈ Set.Ioc (0 : ℝ) h₀, ∀ N : ℕ,
      t₀ + ((N + (k - 1) : ℕ) : ℝ) * h ≤ tFinal →
      IsLMMTrajectory (bdfGeneral k) f t₀ h (ySeq h) N)
    (hbranch : ∀ r > (0 : ℝ), ∃ h_br > (0 : ℝ),
      ∀ h ∈ Set.Ioc (0 : ℝ) h_br, ∀ n : ℕ,
        t₀ + (n : ℝ) * h ≤ tFinal →
        ‖ySeq h n - y (t₀ + (n : ℝ) * h)‖ ≤ r)
    {tStar : ℝ} (htStar : tStar ∈ Set.Icc t₀ tFinal) :
    ∃ hStar > (0 : ℝ), ∃ C₁ ≥ (0 : ℝ), ∃ C₂ ≥ (0 : ℝ), ∃ C₃ ≥ (0 : ℝ),
      ∀ h ∈ Set.Ioc (0 : ℝ) hStar, ∀ n : ℕ,
        t₀ + (n : ℝ) * h = tStar →
        ‖rgreOne k (dyadicGridFamily ySeq h) n - y tStar‖ ≤ C₁ * h ^ (k + 1) ∧
        ‖rgreTwo k (dyadicGridFamily ySeq h) n - y tStar‖ ≤ C₂ * h ^ (k + 2) ∧
        ‖rgreThree k (dyadicGridFamily ySeq h) n - y tStar‖ ≤ C₃ * h ^ (k + 3) := by
  have hk1 : 1 ≤ k := by omega
  have hαk : (bdfGeneral k).alpha (Fin.last k) ≠ 0 := by
    rw [LinearMultistep.isNormalized_iff.mp (isNormalized_bdfGeneral hk1)]
    exact one_ne_zero
  exact convergencethm hk1 (bdfGeneral k) hαk hk1 (isConsistentOfOrder_bdfGeneral hk1)
    (satisfiesPaperStrictRootCondition_bdfGeneral hk1 hk6) f hf ht hU hsub hy hh₀ ySeq
    hstart_cd hstart_bound hlmm (fun _ ↦ hbranch) htStar

/-- Corollary `\label{maincorollary}` specialized to the canonical $2$-step explicit
Adams--Bashforth method `LinearMultistep.ab2` (order $p = 2$). -/
theorem maincorollary_ab2
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (f : ℝ → E → E)
    (hf : ContDiff ℝ (2 + 8 : ℕ) (Function.uncurry f))
    {t₀ tFinal : ℝ} (ht : t₀ < tFinal)
    {U : Set ℝ} (hU : IsOpen U) (hsub : Set.Icc t₀ tFinal ⊆ U)
    {y : ℝ → E} (hy : ∀ t ∈ U, HasDerivAt y (f t (y t)) t)
    {h₀ C₀ : ℝ} (hh₀ : 0 < h₀)
    (ySeq : ℝ → ℕ → E)
    (hstart_cd : ∀ j : Fin 2,
      ContDiff ℝ (2 + 3 : ℕ) (fun h ↦ ySeq h j - y (t₀ + ((j : ℕ) : ℝ) * h)))
    (hstart_bound : ∀ h ∈ Set.Ioc (0 : ℝ) h₀, ∀ j : Fin 2,
      ‖ySeq h j - y (t₀ + ((j : ℕ) : ℝ) * h)‖ ≤ C₀ * h ^ 2)
    (hlmm : ∀ h ∈ Set.Ioc (0 : ℝ) h₀, ∀ N : ℕ,
      t₀ + ((N + 1 : ℕ) : ℝ) * h ≤ tFinal →
      IsLMMTrajectory LinearMultistep.ab2 f t₀ h (ySeq h) N)
    {tStar : ℝ} (htStar : tStar ∈ Set.Icc t₀ tFinal) :
    ∃ hStar > (0 : ℝ), ∃ C₁ ≥ (0 : ℝ), ∃ C₂ ≥ (0 : ℝ), ∃ C₃ ≥ (0 : ℝ),
      ∀ h ∈ Set.Ioc (0 : ℝ) hStar, ∀ n : ℕ,
        t₀ + (n : ℝ) * h = tStar →
        ‖rgreOne 2 (dyadicGridFamily ySeq h) n - y tStar‖ ≤ C₁ * h ^ 3 ∧
        ‖rgreTwo 2 (dyadicGridFamily ySeq h) n - y tStar‖ ≤ C₂ * h ^ 4 ∧
        ‖rgreThree 2 (dyadicGridFamily ySeq h) n - y tStar‖ ≤ C₃ * h ^ 5 := by
  rw [← abGeneral_two] at hlmm
  exact maincorollary_abGeneral (k := 2) le_rfl f hf ht hU hsub hy hh₀ ySeq
    hstart_cd hstart_bound hlmm htStar

/-- Corollary `\label{maincorollary}` specialized to the canonical $3$-step explicit
Adams--Bashforth method `LinearMultistep.ab3` (order $p = 3$). -/
theorem maincorollary_ab3
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (f : ℝ → E → E)
    (hf : ContDiff ℝ (3 + 8 : ℕ) (Function.uncurry f))
    {t₀ tFinal : ℝ} (ht : t₀ < tFinal)
    {U : Set ℝ} (hU : IsOpen U) (hsub : Set.Icc t₀ tFinal ⊆ U)
    {y : ℝ → E} (hy : ∀ t ∈ U, HasDerivAt y (f t (y t)) t)
    {h₀ C₀ : ℝ} (hh₀ : 0 < h₀)
    (ySeq : ℝ → ℕ → E)
    (hstart_cd : ∀ j : Fin 3,
      ContDiff ℝ (3 + 3 : ℕ) (fun h ↦ ySeq h j - y (t₀ + ((j : ℕ) : ℝ) * h)))
    (hstart_bound : ∀ h ∈ Set.Ioc (0 : ℝ) h₀, ∀ j : Fin 3,
      ‖ySeq h j - y (t₀ + ((j : ℕ) : ℝ) * h)‖ ≤ C₀ * h ^ 3)
    (hlmm : ∀ h ∈ Set.Ioc (0 : ℝ) h₀, ∀ N : ℕ,
      t₀ + ((N + 2 : ℕ) : ℝ) * h ≤ tFinal →
      IsLMMTrajectory LinearMultistep.ab3 f t₀ h (ySeq h) N)
    {tStar : ℝ} (htStar : tStar ∈ Set.Icc t₀ tFinal) :
    ∃ hStar > (0 : ℝ), ∃ C₁ ≥ (0 : ℝ), ∃ C₂ ≥ (0 : ℝ), ∃ C₃ ≥ (0 : ℝ),
      ∀ h ∈ Set.Ioc (0 : ℝ) hStar, ∀ n : ℕ,
        t₀ + (n : ℝ) * h = tStar →
        ‖rgreOne 3 (dyadicGridFamily ySeq h) n - y tStar‖ ≤ C₁ * h ^ 4 ∧
        ‖rgreTwo 3 (dyadicGridFamily ySeq h) n - y tStar‖ ≤ C₂ * h ^ 5 ∧
        ‖rgreThree 3 (dyadicGridFamily ySeq h) n - y tStar‖ ≤ C₃ * h ^ 6 := by
  rw [← abGeneral_three] at hlmm
  exact maincorollary_abGeneral (k := 3) (by decide) f hf ht hU hsub hy hh₀ ySeq
    hstart_cd hstart_bound hlmm htStar

/-- Corollary `\label{maincorollary}` specialized to the canonical $2$nd-order implicit
Adams--Moulton trapezoidal method `LinearMultistep.am2` ($1$-step, order $p = 2$). -/
theorem maincorollary_am2
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (f : ℝ → E → E)
    (hf : ContDiff ℝ (2 + 8 : ℕ) (Function.uncurry f))
    {t₀ tFinal : ℝ} (ht : t₀ < tFinal)
    {U : Set ℝ} (hU : IsOpen U) (hsub : Set.Icc t₀ tFinal ⊆ U)
    {y : ℝ → E} (hy : ∀ t ∈ U, HasDerivAt y (f t (y t)) t)
    {h₀ C₀ : ℝ} (hh₀ : 0 < h₀)
    (ySeq : ℝ → ℕ → E)
    (hstart_cd : ∀ j : Fin 1,
      ContDiff ℝ (2 + 3 : ℕ) (fun h ↦ ySeq h j - y (t₀ + ((j : ℕ) : ℝ) * h)))
    (hstart_bound : ∀ h ∈ Set.Ioc (0 : ℝ) h₀, ∀ j : Fin 1,
      ‖ySeq h j - y (t₀ + ((j : ℕ) : ℝ) * h)‖ ≤ C₀ * h ^ 2)
    (hlmm : ∀ h ∈ Set.Ioc (0 : ℝ) h₀, ∀ N : ℕ,
      t₀ + (N : ℝ) * h ≤ tFinal →
      IsLMMTrajectory LinearMultistep.am2 f t₀ h (ySeq h) N)
    (hbranch : ∀ r > (0 : ℝ), ∃ h_br > (0 : ℝ),
      ∀ h ∈ Set.Ioc (0 : ℝ) h_br, ∀ n : ℕ,
        t₀ + (n : ℝ) * h ≤ tFinal →
        ‖ySeq h n - y (t₀ + (n : ℝ) * h)‖ ≤ r)
    {tStar : ℝ} (htStar : tStar ∈ Set.Icc t₀ tFinal) :
    ∃ hStar > (0 : ℝ), ∃ C₁ ≥ (0 : ℝ), ∃ C₂ ≥ (0 : ℝ), ∃ C₃ ≥ (0 : ℝ),
      ∀ h ∈ Set.Ioc (0 : ℝ) hStar, ∀ n : ℕ,
        t₀ + (n : ℝ) * h = tStar →
        ‖rgreOne 2 (dyadicGridFamily ySeq h) n - y tStar‖ ≤ C₁ * h ^ 3 ∧
        ‖rgreTwo 2 (dyadicGridFamily ySeq h) n - y tStar‖ ≤ C₂ * h ^ 4 ∧
        ‖rgreThree 2 (dyadicGridFamily ySeq h) n - y tStar‖ ≤ C₃ * h ^ 5 := by
  have hαk : LinearMultistep.am2.alpha (Fin.last 1) ≠ 0 := by
    rw [LinearMultistep.isNormalized_iff.mp LinearMultistep.isNormalized_am2]
    exact one_ne_zero
  exact convergencethm le_rfl LinearMultistep.am2 hαk (by decide)
    LinearMultistep.isConsistentOfOrder_am2 satisfiesPaperStrictRootCondition_am2
    f hf ht hU hsub hy hh₀ ySeq hstart_cd hstart_bound
    (fun h hh N hN ↦ hlmm h hh N (by simpa using hN)) (fun _ ↦ hbranch) htStar

/-- Corollary `\label{maincorollary}` specialized to the canonical $2$-step implicit
BDF method `LinearMultistep.bdf2` (order $p = 2$). -/
theorem maincorollary_bdf2
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (f : ℝ → E → E)
    (hf : ContDiff ℝ (2 + 8 : ℕ) (Function.uncurry f))
    {t₀ tFinal : ℝ} (ht : t₀ < tFinal)
    {U : Set ℝ} (hU : IsOpen U) (hsub : Set.Icc t₀ tFinal ⊆ U)
    {y : ℝ → E} (hy : ∀ t ∈ U, HasDerivAt y (f t (y t)) t)
    {h₀ C₀ : ℝ} (hh₀ : 0 < h₀)
    (ySeq : ℝ → ℕ → E)
    (hstart_cd : ∀ j : Fin 2,
      ContDiff ℝ (2 + 3 : ℕ) (fun h ↦ ySeq h j - y (t₀ + ((j : ℕ) : ℝ) * h)))
    (hstart_bound : ∀ h ∈ Set.Ioc (0 : ℝ) h₀, ∀ j : Fin 2,
      ‖ySeq h j - y (t₀ + ((j : ℕ) : ℝ) * h)‖ ≤ C₀ * h ^ 2)
    (hlmm : ∀ h ∈ Set.Ioc (0 : ℝ) h₀, ∀ N : ℕ,
      t₀ + ((N + 1 : ℕ) : ℝ) * h ≤ tFinal →
      IsLMMTrajectory LinearMultistep.bdf2 f t₀ h (ySeq h) N)
    (hbranch : ∀ r > (0 : ℝ), ∃ h_br > (0 : ℝ),
      ∀ h ∈ Set.Ioc (0 : ℝ) h_br, ∀ n : ℕ,
        t₀ + (n : ℝ) * h ≤ tFinal →
        ‖ySeq h n - y (t₀ + (n : ℝ) * h)‖ ≤ r)
    {tStar : ℝ} (htStar : tStar ∈ Set.Icc t₀ tFinal) :
    ∃ hStar > (0 : ℝ), ∃ C₁ ≥ (0 : ℝ), ∃ C₂ ≥ (0 : ℝ), ∃ C₃ ≥ (0 : ℝ),
      ∀ h ∈ Set.Ioc (0 : ℝ) hStar, ∀ n : ℕ,
        t₀ + (n : ℝ) * h = tStar →
        ‖rgreOne 2 (dyadicGridFamily ySeq h) n - y tStar‖ ≤ C₁ * h ^ 3 ∧
        ‖rgreTwo 2 (dyadicGridFamily ySeq h) n - y tStar‖ ≤ C₂ * h ^ 4 ∧
        ‖rgreThree 2 (dyadicGridFamily ySeq h) n - y tStar‖ ≤ C₃ * h ^ 5 := by
  rw [← bdfGeneral_two] at hlmm
  exact maincorollary_bdfGeneral (k := 2) le_rfl (by decide) f hf ht hU hsub hy hh₀ ySeq
    hstart_cd hstart_bound hlmm hbranch htStar

/-- Corollary `\label{maincorollary}` specialized to the canonical $3$-step implicit
BDF method `LinearMultistep.bdf3` (order $p = 3$). -/
theorem maincorollary_bdf3
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (f : ℝ → E → E)
    (hf : ContDiff ℝ (3 + 8 : ℕ) (Function.uncurry f))
    {t₀ tFinal : ℝ} (ht : t₀ < tFinal)
    {U : Set ℝ} (hU : IsOpen U) (hsub : Set.Icc t₀ tFinal ⊆ U)
    {y : ℝ → E} (hy : ∀ t ∈ U, HasDerivAt y (f t (y t)) t)
    {h₀ C₀ : ℝ} (hh₀ : 0 < h₀)
    (ySeq : ℝ → ℕ → E)
    (hstart_cd : ∀ j : Fin 3,
      ContDiff ℝ (3 + 3 : ℕ) (fun h ↦ ySeq h j - y (t₀ + ((j : ℕ) : ℝ) * h)))
    (hstart_bound : ∀ h ∈ Set.Ioc (0 : ℝ) h₀, ∀ j : Fin 3,
      ‖ySeq h j - y (t₀ + ((j : ℕ) : ℝ) * h)‖ ≤ C₀ * h ^ 3)
    (hlmm : ∀ h ∈ Set.Ioc (0 : ℝ) h₀, ∀ N : ℕ,
      t₀ + ((N + 2 : ℕ) : ℝ) * h ≤ tFinal →
      IsLMMTrajectory LinearMultistep.bdf3 f t₀ h (ySeq h) N)
    (hbranch : ∀ r > (0 : ℝ), ∃ h_br > (0 : ℝ),
      ∀ h ∈ Set.Ioc (0 : ℝ) h_br, ∀ n : ℕ,
        t₀ + (n : ℝ) * h ≤ tFinal →
        ‖ySeq h n - y (t₀ + (n : ℝ) * h)‖ ≤ r)
    {tStar : ℝ} (htStar : tStar ∈ Set.Icc t₀ tFinal) :
    ∃ hStar > (0 : ℝ), ∃ C₁ ≥ (0 : ℝ), ∃ C₂ ≥ (0 : ℝ), ∃ C₃ ≥ (0 : ℝ),
      ∀ h ∈ Set.Ioc (0 : ℝ) hStar, ∀ n : ℕ,
        t₀ + (n : ℝ) * h = tStar →
        ‖rgreOne 3 (dyadicGridFamily ySeq h) n - y tStar‖ ≤ C₁ * h ^ 4 ∧
        ‖rgreTwo 3 (dyadicGridFamily ySeq h) n - y tStar‖ ≤ C₂ * h ^ 5 ∧
        ‖rgreThree 3 (dyadicGridFamily ySeq h) n - y tStar‖ ≤ C₃ * h ^ 6 := by
  rw [← bdfGeneral_three] at hlmm
  exact maincorollary_bdfGeneral (k := 3) (by decide) (by decide) f hf ht hU hsub hy hh₀ ySeq
    hstart_cd hstart_bound hlmm hbranch htStar

end MainCorollary

section CounterexampleAndWitness

/-- Counterexample demonstrating that assumption `\boxed{a3}` (`FL_ArXiv.tex:184-185`) without an
asymptotic expansion of the starting values in powers of $h$ does not imply order-$p + 1$
convergence of $r_n^{[1]}(h)$: for Forward Euler (`abGeneral 1 = LinearMultistep.ab1`, $k = 1$,
$p = 1$) applied to $y'(t) = 0$, $y(0) = 0$ on $[0, 1]$ with oscillatory starting value
$y_0(h) = h \sin(\pi / (2 h))$ ($y_0(0) = 0$), assumptions `\boxed{a1}`–`\boxed{a4}` all hold
with constant $C_0 = 1$, yet $r_n^{[1]}(h) - y(1) = -h$ along $h_m = 1/(4m+1)$. -/
theorem convergencethm_counterexample_without_starting_expansion :
    let M : LinearMultistep 1 := abGeneral 1
    let f : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let y : ℝ → ℝ := fun _ ↦ 0
    let ySeq : ℝ → ℕ → ℝ := fun h _ ↦ if h = 0 then 0 else h * Real.sin (Real.pi / (2 * h))
    M.alpha (Fin.last 1) ≠ 0 ∧
    ContDiff ℝ (1 + 8 : ℕ) (Function.uncurry f) ∧
    M.IsConsistentOfOrder 1 ∧
    SatisfiesPaperStrictRootCondition M ∧
    (∀ t : ℝ, HasDerivAt y (f t (y t)) t) ∧
    (∀ h ∈ Set.Icc (0 : ℝ) 1, ∀ j : Fin 1,
      ‖ySeq h j - y (0 + ((j : ℕ) : ℝ) * h)‖ ≤ 1 * h ^ 1) ∧
    (∀ h : ℝ, ∀ N : ℕ, IsLMMTrajectory M f 0 h (ySeq h) N) ∧
    ¬ ∃ hStar > (0 : ℝ), ∃ C ≥ (0 : ℝ),
        ∀ h ∈ Set.Ioc (0 : ℝ) hStar, ∀ n : ℕ,
          (0 : ℝ) + (n : ℝ) * h = 1 →
          ‖rgreOne 1 (dyadicGridFamily ySeq h) n - y 1‖ ≤ C * h ^ 2 := by
  intro M f y ySeq
  have hαk : M.alpha (Fin.last 1) ≠ 0 := by
    rw [LinearMultistep.isNormalized_iff.mp (isNormalized_abGeneral 1)]
    exact one_ne_zero
  have hf_cd : ContDiff ℝ (1 + 8 : ℕ) (Function.uncurry f) := contDiff_const
  have hord : M.IsConsistentOfOrder 1 := isConsistentOfOrder_abGeneral le_rfl
  have ha4 : SatisfiesPaperStrictRootCondition M :=
    satisfiesPaperStrictRootCondition_abGeneral le_rfl
  have hy_deriv : ∀ t : ℝ, HasDerivAt y (f t (y t)) t := fun t ↦ hasDerivAt_const t 0
  have ha3 : ∀ h ∈ Set.Icc (0 : ℝ) 1, ∀ j : Fin 1,
      ‖ySeq h j - y (0 + ((j : ℕ) : ℝ) * h)‖ ≤ 1 * h ^ 1 := by
    intro h hh _
    simp only [y, sub_zero, one_mul, pow_one, Real.norm_eq_abs]
    by_cases hh0 : h = 0
    · simp [ySeq, hh0]
    · simp only [ySeq, hh0, ↓reduceIte, abs_mul, abs_of_nonneg hh.1]
      exact mul_le_of_le_one_right hh.1 (Real.abs_sin_le_one _)
  have hlmm : ∀ h : ℝ, ∀ N : ℕ, IsLMMTrajectory M f 0 h (ySeq h) N := by
    intro h N
    rw [isLMMTrajectory_iff]
    intro n _
    have hM1 : M = LinearMultistep.ab1 := abGeneral_one
    rw [hM1, LinearMultistep.ab1_def, Fin.sum_univ_two]
    simp [f, LinearMultistep.adamsBashforth_alpha, LinearMultistep.adamsAlpha_def, ySeq]
    split_ifs <;> ring
  refine ⟨hαk, hf_cd, hord, ha4, hy_deriv, ha3, hlmm, ?_⟩
  rintro ⟨hStar, hhStar, C, hC, hbound⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (max (1 / hStar) (C + 1))
  have hm_hStar : 1 / hStar < (m : ℝ) := lt_of_le_of_lt (le_max_left _ _) hm
  have hm_C : C + 1 < (m : ℝ) := lt_of_le_of_lt (le_max_right _ _) hm
  let n : ℕ := 4 * m + 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    dsimp [n]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) m]
  let h : ℝ := 1 / (n : ℝ)
  have hh_pos : 0 < h := div_pos zero_lt_one hn_pos
  have hn_gt : 1 / hStar < (n : ℝ) := by
    dsimp [n]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hh_lt : h < hStar := by
    have h1 := one_div_lt_one_div_of_lt (div_pos zero_lt_one hhStar) hn_gt
    rwa [one_div_one_div] at h1
  have hnh : (0 : ℝ) + (n : ℝ) * h = 1 := by
    dsimp [h]
    rw [zero_add, mul_one_div_cancel hn_pos.ne']
  have hsin_h : Real.sin (Real.pi / (2 * h)) = 1 := by
    have harg : Real.pi / (2 * h) = Real.pi / 2 + (m : ℝ) * (2 * Real.pi) := by
      dsimp [h, n]
      push_cast
      field_simp
      ring
    rw [harg, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
  have hsin_half : Real.sin (Real.pi / (2 * (h / 2))) = 0 := by
    have harg : Real.pi / (2 * (h / 2)) = (n : ℝ) * Real.pi := by
      dsimp [h]
      field_simp
    rw [harg, Real.sin_nat_mul_pi]
  have hhalf_ne : h / 2 ≠ 0 := (half_pos hh_pos).ne'
  have hy0 : dyadicGridFamily ySeq h 0 n = h := by
    simp [dyadicGridFamily_apply, ySeq, hh_pos.ne', hsin_h]
  have hy1 : dyadicGridFamily ySeq h 1 (2 * n) = 0 := by
    simp [dyadicGridFamily_apply, ySeq, hhalf_ne, hsin_half]
  have hrgre_eq : rgreOne 1 (dyadicGridFamily ySeq h) n - y 1 = -h := by
    rw [rgreOne_def, hy0, hy1]
    simp only [y, pow_one, smul_eq_mul]
    norm_num
  have hb := hbound h ⟨hh_pos, hh_lt.le⟩ n hnh
  rw [hrgre_eq, norm_neg, Real.norm_eq_abs, abs_of_pos hh_pos] at hb
  have h1_le : 1 ≤ C * h := by
    have hmul : h * 1 ≤ h * (C * h) := by
      calc h * 1 = h := mul_one h
        _ ≤ C * h ^ 2 := hb
        _ = h * (C * h) := by ring
    exact le_of_mul_le_mul_left hmul hh_pos
  have hCh_lt : C * h < 1 := by
    have hn_gt_C : C + 1 < (n : ℝ) := by
      dsimp [n]
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) m]
    dsimp [h]
    rw [mul_one_div, div_lt_one hn_pos]
    linarith
  linarith

/-- Non-degenerate $2$-dimensional intended-domain witness jointly satisfying all hypotheses of
Theorem `\label{convergencethm}` and Corollary `\label{maincorollary}`: the $2$-step explicit
Adams--Bashforth method $\mathrm{AB}2$ (`abGeneral 2`, order $p = 2$) with $\ell = 2$ repeated
global Richardson extrapolation applied to the coupled harmonic oscillator system
$y_1'(t) = y_2(t)$, $y_2'(t) = -y_1(t)$ on $E = \mathrm{Fin}\,2 \to \mathbb{R}$ over $[0, 1]$ with
exact solution $y(t) = (\cos t, -\sin t)$ and exact starting values $y_0(h) = y(0)$,
$y_1(h) = y(h)$ achieves fourth-order global convergence $\|r_n^{[2]}(h) - y(t^*)\| \le C h^4$. -/
theorem convergencethm_nonvacuous_harmonic_ab2 :
    let E := Fin 2 → ℝ
    let f : ℝ → E → E := fun _ v i ↦ if (i : ℕ) = 0 then v 1 else -v 0
    let y : ℝ → E := fun t i ↦ if (i : ℕ) = 0 then Real.cos t else -Real.sin t
    let pairAB2 : ℝ → ℕ → E × E := fun h ↦
      Nat.rec (y 0, y h) fun _ p ↦
        (p.2, LinearMultistep.adamsBashforthStep (abGeneralLagWeight 2) h p.2
          (fun ℓ ↦ if (ℓ : ℕ) = 0 then f 0 p.2 else f 0 p.1))
    let stepAB2 : ℝ → ℕ → E := fun h n ↦ (pairAB2 h n).1
    ∀ tStar ∈ Set.Icc (0 : ℝ) 1,
      ∃ hStar > (0 : ℝ), ∃ C ≥ (0 : ℝ),
        ∀ h ∈ Set.Ioc (0 : ℝ) hStar, ∀ n : ℕ,
          (0 : ℝ) + (n : ℝ) * h = tStar →
          ‖rgreTwo 2 (dyadicGridFamily stepAB2 h) n - y tStar‖ ≤ C * h ^ 4 := by
  intro E f y pairAB2 stepAB2 tStar htStar
  have hf_cd : ContDiff ℝ (2 + 8 : ℕ) (Function.uncurry f) := by
    rw [contDiff_pi]
    intro i
    fin_cases i
    · change ContDiff ℝ (2 + 8 : ℕ) (fun p : ℝ × E ↦ p.2 1)
      exact (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2)
        (φ := fun _ ↦ ℝ) 1).contDiff.comp contDiff_snd
    · change ContDiff ℝ (2 + 8 : ℕ) (fun p : ℝ × E ↦ -p.2 0)
      exact ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2)
        (φ := fun _ ↦ ℝ) 0).contDiff.comp contDiff_snd).neg
  have hy_deriv : ∀ t ∈ (Set.univ : Set ℝ), HasDerivAt y (f t (y t)) t := by
    intro t _
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · simpa [y, f] using Real.hasDerivAt_cos t
    · simpa [y, f] using
        (show HasDerivAt (fun s ↦ -Real.sin s) (-Real.cos t) t from (Real.hasDerivAt_sin t).neg)
  have hstart_eq : ∀ (j : Fin 2) (h : ℝ),
      stepAB2 h j - y (0 + ((j : ℕ) : ℝ) * h) = 0 := fun j h ↦ by
    fin_cases j <;> simp [stepAB2, pairAB2]
  have hstart_cd : ∀ j : Fin 2,
      ContDiff ℝ (2 + 3 : ℕ) (fun h ↦ stepAB2 h j - y (0 + ((j : ℕ) : ℝ) * h)) := fun j ↦ by
    simpa only [hstart_eq j] using contDiff_const
  have hstart_bound : ∀ h ∈ Set.Ioc (0 : ℝ) 1, ∀ j : Fin 2,
      ‖stepAB2 h j - y (0 + ((j : ℕ) : ℝ) * h)‖ ≤ 0 * h ^ 2 := fun h _ j ↦ by
    rw [hstart_eq j h, norm_zero]
    positivity
  have hlmm : ∀ h ∈ Set.Ioc (0 : ℝ) 1, ∀ N : ℕ,
      (0 : ℝ) + ((N + (2 - 1) : ℕ) : ℝ) * h ≤ 1 →
      IsLMMTrajectory (abGeneral 2) f 0 h (stepAB2 h) N := by
    intro h _ N _
    rw [isLMMTrajectory_iff]
    intro n _
    have hrec : stepAB2 h (n + 2) =
        LinearMultistep.adamsBashforthStep (abGeneralLagWeight 2) h (stepAB2 h (n + 1))
          (fun ℓ : Fin 2 ↦ f 0 (stepAB2 h (n + 1 - (ℓ : ℕ)))) := by
      change (pairAB2 h (n + 2)).1 =
        LinearMultistep.adamsBashforthStep (abGeneralLagWeight 2) h (pairAB2 h (n + 1)).1
          (fun ℓ : Fin 2 ↦ f 0 (pairAB2 h (n + 1 - (ℓ : ℕ))).1)
      have hp : (pairAB2 h (n + 2)).1 =
          LinearMultistep.adamsBashforthStep (abGeneralLagWeight 2) h (pairAB2 h n).2
            (fun ℓ ↦ if (ℓ : ℕ) = 0 then f 0 (pairAB2 h n).2 else f 0 (pairAB2 h n).1) := rfl
      rw [hp]
      have h1 : (pairAB2 h (n + 1)).1 = (pairAB2 h n).2 := rfl
      rw [h1]
      congr 1
      ext ℓ
      fin_cases ℓ <;> simp [h1]
    have hstep := (LinearMultistep.adamsBashforth_step_eq_iff (k := 2) (by decide)
      (abGeneralLagWeight 2) (f 0) (stepAB2 h) h n).mpr hrec
    simpa [abGeneral_def, f] using hstep
  obtain ⟨hStar, hhStar, _, _, C₂, hC₂, _, _, hbound⟩ :=
    maincorollary_abGeneral (k := 2) le_rfl f hf_cd zero_lt_one isOpen_univ
      (Set.subset_univ _) hy_deriv zero_lt_one stepAB2 hstart_cd hstart_bound hlmm htStar
  exact ⟨hStar, hhStar, C₂, hC₂, fun h hh n hn ↦ (hbound h hh n hn).2.1⟩

end CounterexampleAndWitness

end Papers.arxiv_2307_01345

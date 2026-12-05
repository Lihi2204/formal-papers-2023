module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Wu, "Thouless-Anderson-Palmer
   equations for the Multi-species Sherrington-Kirkpatrick model", arXiv:2308.09099 (v1),
   https://arxiv.org/abs/2308.09099. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_09099.CavityPerturbation

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Basic

/-!
# Thouless--Anderson--Palmer Equations for the Multi-Species Sherrington--Kirkpatrick Model

This module completes the formalization of Section 1 and Section 2.2 of Wu (`arXiv:2308.09099v1`),
proving the high-temperature Thouless--Anderson--Palmer (TAP) equations for both convex and
indefinite multi-species Sherrington--Kirkpatrick (MSK) spin glass models, their specializations to
multiple copies of the single-species SK model and to the bipartite SK model, canonical Gaussian
disorder existence and joint non-vacuity witnesses, and a positive-temperature Gaussian-disorder
counterexample documenting the missing hypothesis $0 \le \gamma$ in the overlap concentration
statement, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2308_09099.tapEffectiveField`: species-structured TAP effective local field with
  Onsager reaction correction $-\beta^2 (\Delta^2 \Lambda (\mathbf{1} - \mathbf{q}))_s \langle
  \sigma_i \rangle$.
- `Papers.arxiv_2308_09099.thm_main_tap_equations_of_approx`,
  `Papers.arxiv_2308_09099.thm_main_tap_equations`,
  `Papers.arxiv_2308_09099.thm_main_tap_equations_symm`: main $(2k)$-th moment TAP equations with
  $N$- and $h$-independent constant $C / N^k$ in the high-temperature regime $0 \le \beta <
  \beta_0(\Delta^2, \lambda)$.
- `Papers.arxiv_2308_09099.example_decoupled_tap_equations`,
  `Papers.arxiv_2308_09099.example_bipartite_tap_equations`: decoupled two-copy and bipartite
  two-species TAP specializations.
- `Papers.arxiv_2308_09099.exists_isMskDisorder`,
  `Papers.arxiv_2308_09099.exists_nonvacuous_thm_main`: canonical product-Gaussian MSK disorder
  construction and concrete indefinite-model non-vacuity witness.
- `Papers.arxiv_2308_09099.erratum_thm1_negative_gamma_positive_beta`: positive-temperature
  ($0 < \beta < \beta_0$) Gaussian-disorder counterexample refuting exponential overlap
  concentration when $0 \le \gamma$ is omitted.

## Source correspondence

In `main.tex` (`arXiv:2308.09099v1`, Sections 1 and 2.2):
- `\label{thm:main}` (`main.tex:111-117`, proof `main.tex:470-496`):
  `thm_main_tap_equations_of_approx`, `thm_main_tap_equations`, `thm_main_tap_equations_symm`.
- Decoupled example (`main.tex:125-147`): `example_decoupled_tap_equations`.
- Bipartite example (`main.tex:151-173`): `example_bipartite_tap_equations`.

## Formalization Notes

- `main.tex:97-106`: omits $0 \le \gamma$; refuted for $0 < \beta < \beta_0$ under
  Gaussian disorder by `erratum_thm1_negative_gamma_positive_beta`.
- Minor typographical slips in Section 2.2 (`main.tex:477, 481, 490`): intermediate display
  `main.tex:477` omits the factor $\langle \sigma_i \rangle$ on the Onsager term (restored on
  `main.tex:481`), `main.tex:481` writes summation index $i \in I_t$ for $j \in I_t$, and
  `main.tex:490` omits $+ h$ inside the second $\tanh$ (present in `main.tex:473`).
-/

public section

namespace Papers.arxiv_2308_09099

open Finset Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators Topology Matrix.Norms.L2Operator

/-! ### 1. TAP Effective Local Field and Pointwise Cavity Decomposition -/

section TapPointwiseAndStep

private lemma abs_tanh_sub_tanh_le (x y : ℝ) :
    |Real.tanh x - Real.tanh y| ≤ |x - y| := by
  have hderiv : ∀ z ∈ (Set.univ : Set ℝ),
      HasDerivWithinAt Real.tanh (1 - Real.tanh z ^ 2) Set.univ z := fun z _ ↦ by
    have hd : HasDerivAt Real.tanh (1 - Real.tanh z ^ 2) z := by
      simpa [Real.one_sub_tanh_sq] using Real.hasDerivAt_tanh z
    exact hd.hasDerivWithinAt
  have hbdd : ∀ z ∈ (Set.univ : Set ℝ), ‖1 - Real.tanh z ^ 2‖ ≤ 1 := fun z _ ↦ by
    have h0 : 0 ≤ Real.tanh z ^ 2 := sq_nonneg _
    have h1 : Real.tanh z ^ 2 ≤ 1 := by rw [← tanhSq_apply]; exact tanhSq_le_one z
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h1)]
    linarith
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbdd convex_univ
    (Set.mem_univ y) (Set.mem_univ x)
  simpa only [Real.norm_eq_abs, one_mul] using hmv

/-- Species-structured TAP effective local field at site $i$ of species $s$:
$$\frac{\beta}{\sqrt{N}} \sum_{t=1}^m \sum_{j \in I_t, j \ne i} g^{\mathrm{sym}}_{i, j}
\langle \sigma_j \rangle + h - \beta^2 (\Delta^2 \Lambda (\mathbf{1} - \mathbf{q}))_s
\langle \sigma_i \rangle,$$
where $g^{\mathrm{sym}}_{i, j} = g_{i, j}$ for $i < j$ and $g_{j, i}$ for $j < i$. -/
noncomputable def tapEffectiveField {m N : ℕ} (β h : ℝ)
    (Δ2 : Matrix (Fin m) (Fin m) ℝ) (lam q : Fin m → ℝ)
    (species : Fin N → Fin m) (g : Fin N → Fin N → ℝ)
    (s : Fin m) (i : Fin N) : ℝ :=
  (β / Real.sqrt N) *
    (∑ t : Fin m, ∑ j ∈ (speciesSet species t).erase i,
      (if i < j then g i j else g j i) *
        mskExpect β h N g (fun τ ↦ isingSpin (τ j))) + h -
    β ^ 2 * (Δ2 * Matrix.diagonal lam).mulVec (1 - q) s *
      mskExpect β h N g (fun σ ↦ isingSpin (σ i))

/-- Definitional unfolding of `tapEffectiveField`. -/
theorem tapEffectiveField_def {m N : ℕ} (β h : ℝ)
    (Δ2 : Matrix (Fin m) (Fin m) ℝ) (lam q : Fin m → ℝ)
    (species : Fin N → Fin m) (g : Fin N → Fin N → ℝ)
    (s : Fin m) (i : Fin N) :
    tapEffectiveField β h Δ2 lam q species g s i =
      (β / Real.sqrt N) *
        (∑ t : Fin m, ∑ j ∈ (speciesSet species t).erase i,
          (if i < j then g i j else g j i) *
            mskExpect β h N g (fun τ ↦ isingSpin (τ j))) + h -
        β ^ 2 * (Δ2 * Matrix.diagonal lam).mulVec (1 - q) s *
          mskExpect β h N g (fun σ ↦ isingSpin (σ i)) := by rfl

/-- When the disorder array $g$ is symmetric ($g_{a, b} = g_{b, a}$), `tapEffectiveField` uses
$g_{i, j}$ directly on every pair $j \ne i$. -/
theorem tapEffectiveField_eq_of_isSymm {m N : ℕ} (β h : ℝ)
    (Δ2 : Matrix (Fin m) (Fin m) ℝ) (lam q : Fin m → ℝ)
    (species : Fin N → Fin m) {g : Fin N → Fin N → ℝ} (hg : ∀ a b, g a b = g b a)
    (s : Fin m) (i : Fin N) :
    tapEffectiveField β h Δ2 lam q species g s i =
      (β / Real.sqrt N) *
        (∑ t : Fin m, ∑ j ∈ (speciesSet species t).erase i,
          g i j * mskExpect β h N g (fun τ ↦ isingSpin (τ j))) + h -
        β ^ 2 * (Δ2 * Matrix.diagonal lam).mulVec (1 - q) s *
          mskExpect β h N g (fun σ ↦ isingSpin (σ i)) := by
  rw [tapEffectiveField_def]
  have hsum : (∑ t : Fin m, ∑ j ∈ (speciesSet species t).erase i,
      (if i < j then g i j else g j i) * mskExpect β h N g (fun τ ↦ isingSpin (τ j))) =
      ∑ t : Fin m, ∑ j ∈ (speciesSet species t).erase i,
        g i j * mskExpect β h N g (fun τ ↦ isingSpin (τ j)) :=
    Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp [hg]
  rw [hsum]

private lemma tapResidual_measurable_and_bdd {m N : ℕ} (β h : ℝ)
    (Δ2 : Matrix (Fin m) (Fin m) ℝ) (lam q : Fin m → ℝ)
    (species : Fin N → Fin m) {Ω : Type*} [MeasurableSpace Ω]
    {g : Ω → Fin N → Fin N → ℝ} (hmeas_g : ∀ a b, Measurable (fun ω ↦ g ω a b))
    (s : Fin m) (i : Fin N) :
    Measurable (fun ω : Ω ↦
      mskExpect β h N (g ω) (fun σ ↦ isingSpin (σ i)) -
        Real.tanh (tapEffectiveField β h Δ2 lam q species (g ω) s i)) ∧
      ∀ ω : Ω, |mskExpect β h N (g ω) (fun σ ↦ isingSpin (σ i)) -
        Real.tanh (tapEffectiveField β h Δ2 lam q species (g ω) s i)| ≤ 2 := by
  have hm_spin : ∀ j : Fin N,
      Measurable (fun ω : Ω ↦ mskExpect β h N (g ω) (fun τ ↦ isingSpin (τ j))) :=
    fun j ↦ measurable_mskExpect_of_measurable hmeas_g β h _
  have hm_eff : Measurable (fun ω : Ω ↦ tapEffectiveField β h Δ2 lam q species (g ω) s i) := by
    simp only [tapEffectiveField_def]
    refine ((measurable_const.mul (Finset.measurable_sum _ fun t _ ↦
      Finset.measurable_sum _ fun j _ ↦ ?_)).add measurable_const).sub
      (measurable_const.mul (hm_spin i))
    split_ifs
    · exact (hmeas_g i j).mul (hm_spin j)
    · exact (hmeas_g j i).mul (hm_spin j)
  refine ⟨(hm_spin i).sub (Real.continuous_tanh.measurable.comp hm_eff), fun ω ↦ ?_⟩
  have h1 : |mskExpect β h N (g ω) (fun σ ↦ isingSpin (σ i))| ≤ 1 :=
    abs_mskExpect_spin_le_one β h (g ω) i
  have h2 : |Real.tanh (tapEffectiveField β h Δ2 lam q species (g ω) s i)| ≤ 1 := by
    have hsq := tanhSq_le_one (tapEffectiveField β h Δ2 lam q species (g ω) s i)
    rw [tanhSq_apply, ← sq_abs] at hsq
    nlinarith [abs_nonneg (Real.tanh (tapEffectiveField β h Δ2 lam q species (g ω) s i))]
  exact (abs_sub _ _).trans (by linarith)

private lemma abs_tapResidual_pointwise_le {m M : ℕ} (hM_pos : 0 < M)
    {β : ℝ} (hβ0 : 0 ≤ β) (h vs' : ℝ)
    (Δ2 : Matrix (Fin m) (Fin m) ℝ) (lam q : Fin m → ℝ)
    (species : Fin (M + 1) → Fin m) (g₀ : Fin (M + 1) → Fin (M + 1) → ℝ)
    (s : Fin m) (i : Fin (M + 1)) :
    let β' := βMinus β M
    let g' := cavityCouplingG g₀ i
    let η := fun k' : Fin M ↦
      if i < i.succAbove k' then g₀ i (i.succAbove k') else g₀ (i.succAbove k') i
    let vs := (Δ2 * Matrix.diagonal lam).mulVec (1 - q) s
    |mskExpect β h (M + 1) g₀ (fun σ ↦ isingSpin (σ i)) -
        Real.tanh (tapEffectiveField β h Δ2 lam q species g₀ s i)| ≤
      |mskExpect β' h M g'
          (fun σ ↦ spinAvg fun ε ↦ isingSpin ε * cavityTiltExp β' h η ε σ) /
        mskExpect β' h M g' (fun σ ↦ spinAvg fun ε ↦ cavityTiltExp β' h η ε σ) -
        Real.tanh ((β' / Real.sqrt M) *
          (∑ k' : Fin M, η k' * mskExpect β' h M g' (fun τ ↦ isingSpin (τ k'))) + h)| +
      β * |(1 / Real.sqrt M) *
          (∑ k' : Fin M, η k' *
            (mskExpect β' h M g'
              (fun σ ↦ isingSpin (σ k') * spinAvg (fun ε ↦ cavityTiltExp β' h η ε σ)) /
              mskExpect β' h M g' (fun σ ↦ spinAvg fun ε ↦ cavityTiltExp β' h η ε σ))) -
        (β' * vs') * (mskExpect β' h M g'
            (fun σ ↦ spinAvg fun ε ↦ isingSpin ε * cavityTiltExp β' h η ε σ) /
          mskExpect β' h M g' (fun σ ↦ spinAvg fun ε ↦ cavityTiltExp β' h η ε σ)) -
        (1 / Real.sqrt M) *
          ∑ k' : Fin M, η k' * mskExpect β' h M g' (fun τ ↦ isingSpin (τ k'))| +
      |β ^ 2 * vs - β' ^ 2 * vs'| := by
  intro β' g' η vs
  have hβ'0 : 0 ≤ β' := by dsimp only [β']; rw [βMinus_def]; positivity
  have hβ'le : β' ≤ β := βMinus_le hβ0 M
  have hcw_eq : ∀ (ε : Bool) (τ : Fin M → Bool),
      cavityFieldWeight β h M g₀ i ε τ = cavityTiltExp β' h η ε τ :=
    cavityFieldWeight_eq_cavityTiltExp β h hM_pos g₀ i
  have hmag_i : mskExpect β h (M + 1) g₀ (fun σ ↦ isingSpin (σ i)) =
      mskExpect β' h M g'
        (fun σ ↦ spinAvg fun ε ↦ isingSpin ε * cavityTiltExp β' h η ε σ) /
      mskExpect β' h M g' (fun σ ↦ spinAvg fun ε ↦ cavityTiltExp β' h η ε σ) := by
    simpa only [g', β', hcw_eq] using cavity_identity β h M g₀ i
  have hmag_k : ∀ k' : Fin M,
      mskExpect β h (M + 1) g₀ (fun σ ↦ isingSpin (σ (i.succAbove k'))) =
        mskExpect β' h M g'
          (fun σ ↦ isingSpin (σ k') * spinAvg (fun ε ↦ cavityTiltExp β' h η ε σ)) /
        mskExpect β' h M g' (fun σ ↦ spinAvg fun ε ↦ cavityTiltExp β' h η ε σ) := fun k' ↦ by
    simpa only [g', β', hcw_eq] using cavity_surviving_spin_identity β h M g₀ i k'
  have hsum_eff : tapEffectiveField β h Δ2 lam q species g₀ s i =
      (β' / Real.sqrt M) *
        (∑ k' : Fin M, η k' *
          mskExpect β h (M + 1) g₀ (fun τ ↦ isingSpin (τ (i.succAbove k')))) + h -
        β ^ 2 * vs * mskExpect β h (M + 1) g₀ (fun σ ↦ isingSpin (σ i)) := by
    rw [tapEffectiveField_def,
      sum_speciesSet_erase_eq_succAbove species i (fun j ↦
        (if i < j then g₀ i j else g₀ j i) *
          mskExpect β h (M + 1) g₀ (fun τ ↦ isingSpin (τ j))),
      ← βMinus_div_sqrt β hM_pos]
  set X_arg := tapEffectiveField β h Δ2 lam q species g₀ s i
  set Y_arg := (β' / Real.sqrt M) *
    (∑ k' : Fin M, η k' * mskExpect β' h M g' (fun τ ↦ isingSpin (τ k'))) + h
  set R_ons := (1 / Real.sqrt M) *
      (∑ k' : Fin M, η k' *
        (mskExpect β' h M g'
          (fun σ ↦ isingSpin (σ k') * spinAvg (fun ε ↦ cavityTiltExp β' h η ε σ)) /
          mskExpect β' h M g' (fun σ ↦ spinAvg fun ε ↦ cavityTiltExp β' h η ε σ))) -
    (β' * vs') * (mskExpect β' h M g'
        (fun σ ↦ spinAvg fun ε ↦ isingSpin ε * cavityTiltExp β' h η ε σ) /
      mskExpect β' h M g' (fun σ ↦ spinAvg fun ε ↦ cavityTiltExp β' h η ε σ)) -
    (1 / Real.sqrt M) *
      ∑ k' : Fin M, η k' * mskExpect β' h M g' (fun τ ↦ isingSpin (τ k'))
  have hXY : X_arg - Y_arg =
      β' * R_ons - (β ^ 2 * vs - β' ^ 2 * vs') *
        mskExpect β h (M + 1) g₀ (fun σ ↦ isingSpin (σ i)) := by
    rw [hsum_eff]; dsimp only [Y_arg, R_ons]; simp_rw [← hmag_k, ← hmag_i]; ring
  have hmag_abs : |mskExpect β h (M + 1) g₀ (fun σ ↦ isingSpin (σ i))| ≤ 1 :=
    abs_mskExpect_spin_le_one β h g₀ i
  have hXY_abs : |X_arg - Y_arg| ≤ β * |R_ons| + |β ^ 2 * vs - β' ^ 2 * vs'| := by
    rw [hXY]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg hβ'0]
      exact mul_le_mul_of_nonneg_right hβ'le (abs_nonneg _)
    · rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left hmag_abs (abs_nonneg _)).trans_eq (mul_one _)
  have htri1 : |mskExpect β h (M + 1) g₀ (fun σ ↦ isingSpin (σ i)) - Real.tanh X_arg| ≤
      |mskExpect β h (M + 1) g₀ (fun σ ↦ isingSpin (σ i)) - Real.tanh Y_arg| +
        |Real.tanh Y_arg - Real.tanh X_arg| := by
    have hs : mskExpect β h (M + 1) g₀ (fun σ ↦ isingSpin (σ i)) - Real.tanh X_arg =
        (mskExpect β h (M + 1) g₀ (fun σ ↦ isingSpin (σ i)) - Real.tanh Y_arg) +
          (Real.tanh Y_arg - Real.tanh X_arg) := by ring
    rw [hs]; exact abs_add_le _ _
  have htanh_lip : |Real.tanh Y_arg - Real.tanh X_arg| ≤ |X_arg - Y_arg| := by
    rw [abs_sub_comm (Real.tanh Y_arg)]; exact abs_tanh_sub_tanh_le X_arg Y_arg
  rw [← hmag_i, add_assoc]
  exact htri1.trans (add_le_add le_rfl (htanh_lip.trans hXY_abs))

private lemma tapResidual_cavity_step_moment_le {m M : ℕ} (hM_pos : 0 < M)
    {Δ2 : Matrix (Fin m) (Fin m) ℝ} {lam q : Fin m → ℝ}
    {β h C_tanh C_ons C_vs : ℝ} (hβ0 : 0 ≤ β) (hCt_nn : 0 ≤ C_tanh) (hCo_nn : 0 ≤ C_ons)
    (hCv_nn : 0 ≤ C_vs) {species : Fin (M + 1) → Fin m} {s : Fin m} {i : Fin (M + 1)} {k : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {g : Ω → Fin (M + 1) → Fin (M + 1) → ℝ}
    (hres_m : Measurable (fun ω : Ω ↦
      mskExpect β h (M + 1) (g ω) (fun σ ↦ isingSpin (σ i)) -
        Real.tanh (tapEffectiveField β h Δ2 lam q species (g ω) s i)))
    {vs' : ℝ}
    (hvs_bound : |β ^ 2 * (Δ2 * Matrix.diagonal lam).mulVec (1 - q) s -
      (βMinus β M) ^ 2 * vs'| ≤ C_vs / ((M + 1 : ℕ) : ℝ))
    (ht_int : Integrable (fun ω ↦
      (mskExpect (βMinus β M) h M (cavityCouplingG (g ω) i)
          (fun σ ↦ spinAvg fun ε ↦ isingSpin ε * cavityTiltExp (βMinus β M) h
            (fun k' ↦ if i < i.succAbove k' then g ω i (i.succAbove k')
              else g ω (i.succAbove k') i) ε σ) /
        mskExpect (βMinus β M) h M (cavityCouplingG (g ω) i)
          (fun σ ↦ spinAvg fun ε ↦ cavityTiltExp (βMinus β M) h
            (fun k' ↦ if i < i.succAbove k' then g ω i (i.succAbove k')
              else g ω (i.succAbove k') i) ε σ) -
        Real.tanh (((βMinus β M) / Real.sqrt M) *
          (∑ k' : Fin M, (if i < i.succAbove k' then g ω i (i.succAbove k')
              else g ω (i.succAbove k') i) *
            mskExpect (βMinus β M) h M (cavityCouplingG (g ω) i)
              (fun τ ↦ isingSpin (τ k'))) + h)) ^ (2 * k)) P)
    (ht_le : ∫ ω, (mskExpect (βMinus β M) h M (cavityCouplingG (g ω) i)
          (fun σ ↦ spinAvg fun ε ↦ isingSpin ε * cavityTiltExp (βMinus β M) h
            (fun k' ↦ if i < i.succAbove k' then g ω i (i.succAbove k')
              else g ω (i.succAbove k') i) ε σ) /
        mskExpect (βMinus β M) h M (cavityCouplingG (g ω) i)
          (fun σ ↦ spinAvg fun ε ↦ cavityTiltExp (βMinus β M) h
            (fun k' ↦ if i < i.succAbove k' then g ω i (i.succAbove k')
              else g ω (i.succAbove k') i) ε σ) -
        Real.tanh (((βMinus β M) / Real.sqrt M) *
          (∑ k' : Fin M, (if i < i.succAbove k' then g ω i (i.succAbove k')
              else g ω (i.succAbove k') i) *
            mskExpect (βMinus β M) h M (cavityCouplingG (g ω) i)
              (fun τ ↦ isingSpin (τ k'))) + h)) ^ (2 * k) ∂P ≤ C_tanh / (M : ℝ) ^ k)
    (ho_int : Integrable (fun ω ↦
      ((1 / Real.sqrt M) *
          (∑ k' : Fin M, (if i < i.succAbove k' then g ω i (i.succAbove k')
              else g ω (i.succAbove k') i) *
            (mskExpect (βMinus β M) h M (cavityCouplingG (g ω) i)
              (fun σ ↦ isingSpin (σ k') * spinAvg (fun ε ↦ cavityTiltExp (βMinus β M) h
                (fun j ↦ if i < i.succAbove j then g ω i (i.succAbove j)
                  else g ω (i.succAbove j) i) ε σ)) /
              mskExpect (βMinus β M) h M (cavityCouplingG (g ω) i)
                (fun σ ↦ spinAvg fun ε ↦ cavityTiltExp (βMinus β M) h
                  (fun j ↦ if i < i.succAbove j then g ω i (i.succAbove j)
                    else g ω (i.succAbove j) i) ε σ))) -
        ((βMinus β M) * vs') * (mskExpect (βMinus β M) h M (cavityCouplingG (g ω) i)
            (fun σ ↦ spinAvg fun ε ↦ isingSpin ε * cavityTiltExp (βMinus β M) h
              (fun j ↦ if i < i.succAbove j then g ω i (i.succAbove j)
                else g ω (i.succAbove j) i) ε σ) /
          mskExpect (βMinus β M) h M (cavityCouplingG (g ω) i)
            (fun σ ↦ spinAvg fun ε ↦ cavityTiltExp (βMinus β M) h
              (fun j ↦ if i < i.succAbove j then g ω i (i.succAbove j)
                else g ω (i.succAbove j) i) ε σ)) -
        (1 / Real.sqrt M) *
          ∑ k' : Fin M, (if i < i.succAbove k' then g ω i (i.succAbove k')
              else g ω (i.succAbove k') i) *
            mskExpect (βMinus β M) h M (cavityCouplingG (g ω) i)
              (fun τ ↦ isingSpin (τ k'))) ^ (2 * k)) P)
    (ho_le : ∫ ω, ((1 / Real.sqrt M) *
          (∑ k' : Fin M, (if i < i.succAbove k' then g ω i (i.succAbove k')
              else g ω (i.succAbove k') i) *
            (mskExpect (βMinus β M) h M (cavityCouplingG (g ω) i)
              (fun σ ↦ isingSpin (σ k') * spinAvg (fun ε ↦ cavityTiltExp (βMinus β M) h
                (fun j ↦ if i < i.succAbove j then g ω i (i.succAbove j)
                  else g ω (i.succAbove j) i) ε σ)) /
              mskExpect (βMinus β M) h M (cavityCouplingG (g ω) i)
                (fun σ ↦ spinAvg fun ε ↦ cavityTiltExp (βMinus β M) h
                  (fun j ↦ if i < i.succAbove j then g ω i (i.succAbove j)
                    else g ω (i.succAbove j) i) ε σ))) -
        ((βMinus β M) * vs') * (mskExpect (βMinus β M) h M (cavityCouplingG (g ω) i)
            (fun σ ↦ spinAvg fun ε ↦ isingSpin ε * cavityTiltExp (βMinus β M) h
              (fun j ↦ if i < i.succAbove j then g ω i (i.succAbove j)
                else g ω (i.succAbove j) i) ε σ) /
          mskExpect (βMinus β M) h M (cavityCouplingG (g ω) i)
            (fun σ ↦ spinAvg fun ε ↦ cavityTiltExp (βMinus β M) h
              (fun j ↦ if i < i.succAbove j then g ω i (i.succAbove j)
                else g ω (i.succAbove j) i) ε σ)) -
        (1 / Real.sqrt M) *
          ∑ k' : Fin M, (if i < i.succAbove k' then g ω i (i.succAbove k')
              else g ω (i.succAbove k') i) *
            mskExpect (βMinus β M) h M (cavityCouplingG (g ω) i)
              (fun τ ↦ isingSpin (τ k'))) ^ (2 * k) ∂P ≤ C_ons / (M : ℝ) ^ k) :
    ∫ ω, (mskExpect β h (M + 1) (g ω) (fun σ ↦ isingSpin (σ i)) -
        Real.tanh (tapEffectiveField β h Δ2 lam q species (g ω) s i)) ^ (2 * k) ∂P ≤
      ((3 : ℝ) ^ (2 * k) *
        ((2 : ℝ) ^ k * C_tanh + (2 : ℝ) ^ k * (β ^ (2 * k) * C_ons) + C_vs ^ (2 * k))) /
        ((M + 1 : ℕ) : ℝ) ^ k := by
  let β' : ℝ := βMinus β M
  let g' : Ω → Fin M → Fin M → ℝ := fun ω ↦ cavityCouplingG (g ω) i
  let η : Ω → Fin M → ℝ := fun ω k' ↦
    if i < i.succAbove k' then g ω i (i.succAbove k') else g ω (i.succAbove k') i
  let vs : ℝ := (Δ2 * Matrix.diagonal lam).mulVec (1 - q) s
  let g1 : Ω → ℝ := fun ω ↦ |mskExpect β' h M (g' ω)
      (fun σ ↦ spinAvg fun ε ↦ isingSpin ε * cavityTiltExp β' h (η ω) ε σ) /
    mskExpect β' h M (g' ω) (fun σ ↦ spinAvg fun ε ↦ cavityTiltExp β' h (η ω) ε σ) -
    Real.tanh ((β' / Real.sqrt M) *
      (∑ k' : Fin M, η ω k' * mskExpect β' h M (g' ω) (fun τ ↦ isingSpin (τ k'))) + h)|
  let g2 : Ω → ℝ := fun ω ↦ β * |(1 / Real.sqrt M) *
      (∑ k' : Fin M, η ω k' *
        (mskExpect β' h M (g' ω)
          (fun σ ↦ isingSpin (σ k') * spinAvg (fun ε ↦ cavityTiltExp β' h (η ω) ε σ)) /
          mskExpect β' h M (g' ω) (fun σ ↦ spinAvg fun ε ↦ cavityTiltExp β' h (η ω) ε σ))) -
    (β' * vs') * (mskExpect β' h M (g' ω)
        (fun σ ↦ spinAvg fun ε ↦ isingSpin ε * cavityTiltExp β' h (η ω) ε σ) /
      mskExpect β' h M (g' ω) (fun σ ↦ spinAvg fun ε ↦ cavityTiltExp β' h (η ω) ε σ)) -
    (1 / Real.sqrt M) *
      ∑ k' : Fin M, η ω k' * mskExpect β' h M (g' ω) (fun τ ↦ isingSpin (τ k'))|
  let g3 : Ω → ℝ := fun _ ↦ |β ^ 2 * vs - β' ^ 2 * vs'|
  let g_tri : Fin 3 → Ω → ℝ := fun idx ↦ match idx.1 with | 0 => g1 | 1 => g2 | _ => g3
  have hpt_le : ∀ ω : Ω,
      |mskExpect β h (M + 1) (g ω) (fun σ ↦ isingSpin (σ i)) -
        Real.tanh (tapEffectiveField β h Δ2 lam q species (g ω) s i)| ≤
      ∑ idx : Fin 3, g_tri idx ω := fun ω ↦ by
    have hg0 : g_tri 0 = g1 := rfl
    have hg1' : g_tri 1 = g2 := rfl
    have hg2' : g_tri 2 = g3 := rfl
    rw [Fin.sum_univ_three, hg0, hg1', hg2']
    exact abs_tapResidual_pointwise_le hM_pos hβ0 h vs' Δ2 lam q species (g ω) s i
  have hM_ratio : ∀ {A : ℝ}, 0 ≤ A →
      A / (M : ℝ) ^ k ≤ ((2 : ℝ) ^ k * A) / ((M + 1 : ℕ) : ℝ) ^ k := fun {A} hA ↦ by
    have hM1_le : ((M + 1 : ℕ) : ℝ) ≤ 2 * (M : ℝ) := by
      push_cast; have : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM_pos; linarith
    have hp_le : ((M + 1 : ℕ) : ℝ) ^ k ≤ (2 : ℝ) ^ k * (M : ℝ) ^ k :=
      (pow_le_pow_left₀ (by positivity) hM1_le k).trans_eq (mul_pow 2 (M : ℝ) k)
    rw [div_le_div_iff₀ (pow_pos (Nat.cast_pos.mpr hM_pos) k) (by positivity)]
    calc A * ((M + 1 : ℕ) : ℝ) ^ k
        ≤ A * ((2 : ℝ) ^ k * (M : ℝ) ^ k) := mul_le_mul_of_nonneg_left hp_le hA
      _ = (2 : ℝ) ^ k * A * (M : ℝ) ^ k := by ring
  have habs_pow : ∀ x : ℝ, |x| ^ (2 * k) = x ^ (2 * k) := fun x ↦ by
    rw [pow_mul (|x|), sq_abs, ← pow_mul]
  have hmul_abs_pow : ∀ (a x : ℝ), (a * |x|) ^ (2 * k) = a ^ (2 * k) * x ^ (2 * k) :=
    fun a x ↦ by rw [mul_pow, habs_pow]
  let C_tri : Fin 3 → ℝ := fun idx ↦ match idx.1 with
    | 0 => (2 : ℝ) ^ k * C_tanh
    | 1 => (2 : ℝ) ^ k * (β ^ (2 * k) * C_ons)
    | _ => C_vs ^ (2 * k)
  obtain ⟨_, hf_le⟩ := even_pow_sum_fin_le (by norm_num : 0 < 3) (g_fn := g_tri) hres_m
    (fun idx ω ↦ by
      fin_cases idx
      · change 0 ≤ g1 ω; exact abs_nonneg _
      · change 0 ≤ g2 ω; exact mul_nonneg hβ0 (abs_nonneg _)
      · change 0 ≤ g3 ω; exact abs_nonneg _)
    hpt_le (C_fn := C_tri) (N := M + 1)
    (fun idx ↦ by
      fin_cases idx
      · change Integrable (fun ω ↦ g1 ω ^ (2 * k)) P
        dsimp only [g1]; simp only [habs_pow]; exact ht_int
      · change Integrable (fun ω ↦ g2 ω ^ (2 * k)) P
        dsimp only [g2]; simp only [hmul_abs_pow]; exact ho_int.const_mul _
      · change Integrable (fun ω ↦ g3 ω ^ (2 * k)) P
        dsimp only [g3]; exact integrable_const (μ := P) _)
    (fun idx ↦ by
      fin_cases idx
      · change ∫ ω, g1 ω ^ (2 * k) ∂P ≤ ((2 : ℝ) ^ k * C_tanh) / ((M + 1 : ℕ) : ℝ) ^ k
        dsimp only [g1]; simp only [habs_pow]
        exact ht_le.trans (hM_ratio hCt_nn)
      · change ∫ ω, g2 ω ^ (2 * k) ∂P ≤
            ((2 : ℝ) ^ k * (β ^ (2 * k) * C_ons)) / ((M + 1 : ℕ) : ℝ) ^ k
        dsimp only [g2]; simp only [hmul_abs_pow]; rw [integral_const_mul]
        exact ((mul_le_mul_of_nonneg_left ho_le (pow_nonneg hβ0 (2 * k))).trans_eq
          (mul_div_assoc _ _ _).symm).trans
          (hM_ratio (mul_nonneg (pow_nonneg hβ0 (2 * k)) hCo_nn))
      · change ∫ ω, g3 ω ^ (2 * k) ∂P ≤ C_vs ^ (2 * k) / ((M + 1 : ℕ) : ℝ) ^ k
        dsimp only [g3]; rw [integral_const, probReal_univ, one_smul]
        have hM1_ge1 : (1 : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos M
        have hpow_M1 : ((M + 1 : ℕ) : ℝ) ^ k ≤ ((M + 1 : ℕ) : ℝ) ^ (2 * k) :=
          pow_le_pow_right₀ hM1_ge1 (by omega)
        calc |β ^ 2 * vs - β' ^ 2 * vs'| ^ (2 * k)
            ≤ (C_vs / ((M + 1 : ℕ) : ℝ)) ^ (2 * k) :=
              pow_le_pow_left₀ (abs_nonneg _) hvs_bound (2 * k)
          _ = C_vs ^ (2 * k) / ((M + 1 : ℕ) : ℝ) ^ (2 * k) := div_pow _ _ _
          _ ≤ C_vs ^ (2 * k) / ((M + 1 : ℕ) : ℝ) ^ k :=
              div_le_div_of_nonneg_left (pow_nonneg hCv_nn (2 * k)) (by positivity) hpow_M1)
  refine hf_le.trans_eq ?_
  have hc0 : C_tri 0 = (2 : ℝ) ^ k * C_tanh := rfl
  have hc1 : C_tri 1 = (2 : ℝ) ^ k * (β ^ (2 * k) * C_ons) := rfl
  have hc2 : C_tri 2 = C_vs ^ (2 * k) := rfl
  rw [Fin.sum_univ_three, hc0, hc1, hc2]
  push_cast; ring

end TapPointwiseAndStep

/-! ### 2. Main TAP Theorem and Decoupled / Bipartite Examples -/

section MainTapTheoremAndExamples

/-- **High-temperature TAP equations for the MSK model** (uniform across $O(1 / N)$ empirical
species-weight approximations): for $0 \le \beta < \beta_0(\Delta^2, \lambda)$, species $s$, and
$k \ge 1$, there exists a constant $C \ge 0$ depending only on $(k, \beta, \Delta^2, \lambda,
C_{\mathrm{lam}})$ (independent of $N$ and $h$) such that for all $N > 0$, all species assignments
with $|\lambda_{t, N} - \lambda_t| \le C_{\mathrm{lam}} / N$, all sites $i \in I_s$, and all
external fields $h \in \mathbb{R}$, the $(2k)$-th moment of the TAP residual is bounded by
$C / N^k$. -/
theorem thm_main_tap_equations_of_approx {m : ℕ}
    {Δ2 : Matrix (Fin m) (Fin m) ℝ} (hΔ2 : ∀ a b, 0 ≤ Δ2 a b) (hΔ2_symm : Δ2.IsSymm)
    {lam : Fin m → ℝ} (hlam : IsSpeciesWeights lam)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β < β₀ Δ2 lam)
    (s : Fin m) {k : ℕ} (hk : 1 ≤ k) {C_lam : ℝ} (hC_lam : 0 ≤ C_lam) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ}, 0 < N → ∀ {species : Fin N → Fin m},
      (∀ t, |lamN N species t - lam t| ≤ C_lam / (N : ℝ)) →
      ∀ {i : Fin N}, species i = s →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
        {g : Ω → Fin N → Fin N → ℝ},
        IsMskDisorder Δ2 species P g →
        ∀ (h : ℝ),
        let q := mskFixedPoint Δ2 lam β h
        Integrable (fun ω ↦
          (mskExpect β h N (g ω) (fun σ ↦ isingSpin (σ i)) -
            Real.tanh (tapEffectiveField β h Δ2 lam q species (g ω) s i)) ^ (2 * k)) P ∧
        ∫ ω, (mskExpect β h N (g ω) (fun σ ↦ isingSpin (σ i)) -
            Real.tanh (tapEffectiveField β h Δ2 lam q species (g ω) s i)) ^ (2 * k) ∂P ≤
          C / (N : ℝ) ^ k := by
  have hm_pos : 0 < m := by linarith [(isSpeciesWeights_iff.mp hlam).1]
  have : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
  obtain ⟨t_min, _, ht_min⟩ := Finset.exists_min_image Finset.univ lam Finset.univ_nonempty
  let cLam : ℝ := lam t_min / 2
  have hcLam : 0 < cLam := half_pos ((isSpeciesWeights_iff.mp hlam).2.1 t_min).1
  have hβc_pos : 0 < βc Δ2 lam := by linarith [lt_of_le_of_lt hβ0 hβ, β₀_le_half_βc Δ2 lam]
  have hρ_pos : 0 < mskSpectralRadius Δ2 lam := by
    rw [βc_def, inv_pos, Real.sqrt_pos] at hβc_pos; exact hβc_pos
  have hΔ2_ne : ∃ a b, Δ2 a b ≠ 0 := by
    by_contra hall; push Not at hall
    have hzero : symmScaledMatrix Δ2 lam = 0 := by ext a b; simp [symmScaledMatrix_apply, hall a b]
    rw [mskSpectralRadius_def, hzero, norm_zero] at hρ_pos; exact lt_irrefl 0 hρ_pos
  have hα_pos : 0 < 4 * indefiniteIndicator Δ2 := by linarith [one_le_indefiniteIndicator Δ2]
  have h4αβ : 4 * indefiniteIndicator Δ2 * β ^ 2 < (βc Δ2 lam) ^ 2 := by
    have hbm : β * Real.sqrt (4 * indefiniteIndicator Δ2) < βc Δ2 lam := by
      rw [β₀_def] at hβ; exact (lt_div_iff₀ (Real.sqrt_pos.mpr hα_pos)).mp hβ
    have hsq := pow_lt_pow_left₀ hbm (mul_nonneg hβ0 (Real.sqrt_nonneg _)) (by norm_num : 2 ≠ 0)
    rw [mul_pow, Real.sq_sqrt hα_pos.le] at hsq; linarith
  let γ : ℝ := ((βc Δ2 lam) ^ 2 - 4 * indefiniteIndicator Δ2 * β ^ 2) / 4
  have hγ : 0 < γ := by dsimp [γ]; linarith
  let A_coef : ℝ := 2 * γ + 4 * indefiniteIndicator Δ2 * β ^ 2
  have hA_pos : 0 < A_coef := by positivity
  have hAρ_lt : A_coef * mskSpectralRadius Δ2 lam < 1 := by
    calc A_coef * mskSpectralRadius Δ2 lam
        < (βc Δ2 lam) ^ 2 * mskSpectralRadius Δ2 lam :=
          mul_lt_mul_of_pos_right (by dsimp [A_coef, γ]; linarith) hρ_pos
      _ = 1 := βc_sq_mul_mskSpectralRadius hρ_pos
  let ε_ρ : ℝ := (1 - A_coef * mskSpectralRadius Δ2 lam) / (2 * A_coef)
  have hε_pos : 0 < ε_ρ := div_pos (by linarith) (by positivity)
  let ρMax : ℝ := mskSpectralRadius Δ2 lam + ε_ρ
  have hρMax_pos : 0 < ρMax := add_pos hρ_pos hε_pos
  let θ : ℝ := A_coef * ρMax
  have hθ_lt : θ < 1 := by
    dsimp only [θ, ρMax, ε_ρ]
    have hmul : A_coef * ((1 - A_coef * mskSpectralRadius Δ2 lam) / (2 * A_coef)) =
        (1 - A_coef * mskSpectralRadius Δ2 lam) / 2 := by field_simp [hA_pos.ne']
    linarith
  obtain ⟨δ_ρ, hδ_ρ_pos, hδ_ρ⟩ :=
    Metric.continuousAt_iff.mp (continuous_mskSpectralRadius Δ2).continuousAt ε_ρ hε_pos
  let δ : ℝ := min cLam (δ_ρ / 2)
  have hδ_pos : 0 < δ := lt_min hcLam (half_pos hδ_ρ_pos)
  let N₀ : ℕ := max 2 (Nat.ceil ((C_lam + 1) / δ) + 1)
  obtain ⟨C_tanh, hCt_nn, hCt⟩ := cor2_tanh_uniform_cavity hΔ2 hΔ2_symm hΔ2_ne hcLam hρMax_pos
    hβ0 hγ le_rfl hθ_lt s hk
  obtain ⟨C_ons, hCo_nn, hCo⟩ := cor2_onsager_uniform_cavity hΔ2 hΔ2_symm hΔ2_ne hcLam hρMax_pos
    hβ0 hγ le_rfl hθ_lt s hk
  obtain ⟨C_vs, hCv_nn, hCv⟩ := abs_onsager_coeff_cavity_sub_le hΔ2 hΔ2_symm hlam hβ0 hβ s
    (K := C_lam + 1) (by positivity)
  let C_large : ℝ := (3 : ℝ) ^ (2 * k) *
    ((2 : ℝ) ^ k * C_tanh + (2 : ℝ) ^ k * (β ^ (2 * k) * C_ons) + C_vs ^ (2 * k))
  let C_small : ℝ := (2 : ℝ) ^ (2 * k) * (N₀ : ℝ) ^ k
  let C_final : ℝ := max C_large C_small
  refine ⟨C_final, le_max_of_le_right (by positivity),
    fun {N} hN {species} hlam_approx {i} his {Ω} _ {P} {g} hg h ↦ ?_⟩
  dsimp only
  obtain ⟨hP, hmeas_g, _, _⟩ := (isMskDisorder_def Δ2 species P g).mp hg
  have : IsProbabilityMeasure P := hP
  set q := mskFixedPoint Δ2 lam β h
  obtain ⟨hres_m, hres_bdd⟩ := tapResidual_measurable_and_bdd β h Δ2 lam q species hmeas_g s i
  have hres_int : Integrable (fun ω ↦
      (mskExpect β h N (g ω) (fun σ ↦ isingSpin (σ i)) -
        Real.tanh (tapEffectiveField β h Δ2 lam q species (g ω) s i)) ^ (2 * k)) P := by
    refine Integrable.of_bound (hres_m.pow_const (2 * k)).aestronglyMeasurable ((2 : ℝ) ^ (2 * k))
      (ae_of_all _ fun ω ↦ ?_)
    have hnn : 0 ≤ (mskExpect β h N (g ω) (fun σ ↦ isingSpin (σ i)) -
        Real.tanh (tapEffectiveField β h Δ2 lam q species (g ω) s i)) ^ (2 * k) := by
      rw [pow_mul]; exact pow_nonneg (sq_nonneg _) k
    rw [Real.norm_of_nonneg hnn, pow_mul (_ - _), ← sq_abs, ← pow_mul]
    exact pow_le_pow_left₀ (abs_nonneg _) (hres_bdd ω) (2 * k)
  refine ⟨hres_int, ?_⟩
  by_cases hN_ge : N₀ ≤ N
  · obtain ⟨M, rfl⟩ : ∃ M : ℕ, N = M + 1 := ⟨N - 1, (Nat.sub_add_cancel hN).symm⟩
    have h2_le : 2 ≤ M + 1 := (le_max_left 2 _).trans hN_ge
    have hM_pos : 0 < M := by omega
    let species' : Fin M → Fin m := species ∘ i.succAbove
    obtain ⟨hg', hprobe'⟩ := cavity_isMskDisorder_and_probe hΔ2_symm his hg
    have hlam'_diff : ∀ r : Fin m,
        |lam r - lamN M species' r| ≤ (C_lam + 1) / ((M + 1 : ℕ) : ℝ) := fun r ↦ by
      have htri : |lam r - lamN M species' r| ≤
          |lamN (M + 1) species r - lam r| +
            |lamN M species' r - lamN (M + 1) species r| := by
        rw [abs_sub_comm (lam r)]
        exact (abs_sub_le (lamN M species' r) (lamN (M + 1) species r) (lam r)).trans_eq
          (add_comm _ _)
      exact (htri.trans (add_le_add (hlam_approx r)
        (lamN_cavity_sub_le hM_pos species i r))).trans_eq (by ring)
    have hfrac_lt_δ : (C_lam + 1) / ((M + 1 : ℕ) : ℝ) < δ := by
      have hceil : Nat.ceil ((C_lam + 1) / δ) + 1 ≤ M + 1 := (le_max_right 2 _).trans hN_ge
      have hgt : (C_lam + 1) / δ < ((M + 1 : ℕ) : ℝ) :=
        (Nat.le_ceil _).trans_lt ((by push_cast; linarith :
          (Nat.ceil ((C_lam + 1) / δ) : ℝ) < ((Nat.ceil ((C_lam + 1) / δ) + 1 : ℕ) : ℝ)).trans_le
          (Nat.cast_le.mpr hceil))
      rw [div_lt_iff₀ (by positivity), mul_comm, ← div_lt_iff₀ hδ_pos]
      exact hgt
    have hlb' : ∀ r : Fin m, cLam ≤ lamN M species' r := fun r ↦ by
      have hmin : 2 * cLam ≤ lam r := by
        have := ht_min r (Finset.mem_univ r); dsimp [cLam]; linarith
      have hd : lam r - lamN M species' r < cLam :=
        (le_abs_self _).trans_lt ((hlam'_diff r).trans_lt (hfrac_lt_δ.trans_le (min_le_left _ _)))
      linarith
    have hρ_le' : mskSpectralRadius Δ2 (lamN M species') ≤ ρMax := by
      have hdist : dist (lamN M species') lam < δ_ρ := by
        rw [dist_pi_lt_iff hδ_ρ_pos]; intro r; rw [Real.dist_eq, abs_sub_comm]
        exact lt_of_le_of_lt (hlam'_diff r)
          (lt_trans (lt_of_lt_of_le hfrac_lt_δ (min_le_right _ _)) (half_lt_self hδ_ρ_pos))
      have hd_ρ := hδ_ρ hdist; rw [Real.dist_eq] at hd_ρ
      dsimp only [ρMax]; linarith [(abs_lt.mp hd_ρ).2]
    have hβ'_spec : 0 ≤ βMinus β M ∧ βMinus β M ≤ β ∧ β - βMinus β M ≤ β / (M : ℝ) ∧
        β - βMinus β M ≤ β / ((M + 1 : ℕ) : ℝ) := by
      have hcav := cavityBeta_sub_le hβ0 h2_le
      have heq_b : βMinus β M = β * Real.sqrt ((((M + 1 : ℕ) : ℝ) - 1) / ((M + 1 : ℕ) : ℝ)) := by
        rw [βMinus_def]; congr 2; push_cast; ring
      rw [← heq_b] at hcav
      exact ⟨hcav.1, hcav.2.1, hcav.2.2.2.trans
        (div_le_div_of_nonneg_left hβ0 (Nat.cast_pos.mpr hM_pos)
          (by exact_mod_cast Nat.le_succ M)), hcav.2.2.2⟩
    have hβ'_lt : βMinus β M < β₀ Δ2 (lamN M species') := by
      have hρ'_pos := mskSpectralRadius_pos Δ2 (fun r ↦ lt_of_lt_of_le hcLam (hlb' r)) hΔ2_ne
      have hβc'_sq := βc_sq_mul_mskSpectralRadius hρ'_pos
      have hβ'sq : (βMinus β M) ^ 2 ≤ β ^ 2 := pow_le_pow_left₀ hβ'_spec.1 hβ'_spec.2.1 2
      have hmul : (2 * γ + 4 * indefiniteIndicator Δ2 * (βMinus β M) ^ 2) *
          mskSpectralRadius Δ2 (lamN M species') ≤ θ :=
        (mul_le_mul_of_nonneg_right (by dsimp only [A_coef]; gcongr) hρ'_pos.le).trans
          (mul_le_mul_of_nonneg_left hρ_le' (by positivity))
      have h4 : 4 * indefiniteIndicator Δ2 * (βMinus β M) ^ 2 < (βc Δ2 (lamN M species')) ^ 2 :=
        lt_of_mul_lt_mul_right (by nlinarith) hρ'_pos.le
      rw [β₀_def, lt_div_iff₀ (Real.sqrt_pos.mpr hα_pos)]
      by_contra hnot; push Not at hnot
      have hsq2 := pow_le_pow_left₀ (βc_nonneg Δ2 (lamN M species')) hnot 2
      rw [mul_pow, Real.sq_sqrt hα_pos.le] at hsq2; linarith
    obtain ⟨ht_int, ht_le⟩ := hCt hM_pos hlb' hρ_le' hβ'_spec.1 hβ'_spec.2.1 hβ'_spec.2.2.1
      hg' hprobe' h
    obtain ⟨ho_int, ho_le⟩ := hCo hM_pos hlb' hρ_le' hβ'_spec.1 hβ'_spec.2.1 hβ'_spec.2.2.1
      hg' hprobe' h
    have hvs_bound := hCv (Nat.succ_pos M) (fun r ↦ lt_of_lt_of_le hcLam (hlb' r))
      (fun r ↦ lamN_le_one M species' r) hlam'_diff hβ'_spec.1 hβ'_spec.2.1 hβ'_spec.2.2.2
      hβ'_lt h
    exact (tapResidual_cavity_step_moment_le hM_pos hβ0 hCt_nn hCo_nn hCv_nn hres_m hvs_bound
      ht_int ht_le ho_int ho_le).trans
      (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
  · push Not at hN_ge
    have hN_le_N0 : (N : ℝ) ^ k ≤ (N₀ : ℝ) ^ k :=
      pow_le_pow_left₀ (Nat.cast_nonneg N) (Nat.cast_le.mpr hN_ge.le) k
    have hpt2 : ∀ ω : Ω,
        (mskExpect β h N (g ω) (fun σ ↦ isingSpin (σ i)) -
          Real.tanh (tapEffectiveField β h Δ2 lam q species (g ω) s i)) ^ (2 * k) ≤
        (2 : ℝ) ^ (2 * k) := fun ω ↦ by
      rw [pow_mul (_ - _), ← sq_abs, ← pow_mul]
      exact pow_le_pow_left₀ (abs_nonneg _) (hres_bdd ω) (2 * k)
    calc ∫ ω, (mskExpect β h N (g ω) (fun σ ↦ isingSpin (σ i)) -
            Real.tanh (tapEffectiveField β h Δ2 lam q species (g ω) s i)) ^ (2 * k) ∂P
        ≤ ∫ _ω, (2 : ℝ) ^ (2 * k) ∂P := integral_mono hres_int (integrable_const _) hpt2
      _ = (2 : ℝ) ^ (2 * k) := by rw [integral_const, probReal_univ, one_smul]
      _ ≤ C_small / (N : ℝ) ^ k := by
          dsimp only [C_small]
          rw [le_div_iff₀ (pow_pos (Nat.cast_pos.mpr hN) k)]
          exact mul_le_mul_of_nonneg_left hN_le_N0 (by positivity)
      _ ≤ C_final / (N : ℝ) ^ k :=
          div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)

/-- **High-temperature TAP equations for the MSK model** at exact species proportions
$\lambda_{t, N} = \lambda_t$: for $0 \le \beta < \beta_0(\Delta^2, \lambda)$, any species $s$, and
$k \ge 1$, there exists an $N$- and $h$-independent constant $C \ge 0$ bounding the $(2k)$-th
moment of the TAP residual by $C / N^k$. -/
theorem thm_main_tap_equations {m : ℕ}
    {Δ2 : Matrix (Fin m) (Fin m) ℝ} (hΔ2 : ∀ a b, 0 ≤ Δ2 a b) (hΔ2_symm : Δ2.IsSymm)
    {lam : Fin m → ℝ} (hlam : IsSpeciesWeights lam)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β < β₀ Δ2 lam)
    (s : Fin m) {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ}, 0 < N → ∀ {species : Fin N → Fin m},
      (∀ t, lamN N species t = lam t) →
      ∀ {i : Fin N}, species i = s →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
        {g : Ω → Fin N → Fin N → ℝ},
        IsMskDisorder Δ2 species P g →
        ∀ (h : ℝ),
        let q := mskFixedPoint Δ2 lam β h
        Integrable (fun ω ↦
          (mskExpect β h N (g ω) (fun σ ↦ isingSpin (σ i)) -
            Real.tanh (tapEffectiveField β h Δ2 lam q species (g ω) s i)) ^ (2 * k)) P ∧
        ∫ ω, (mskExpect β h N (g ω) (fun σ ↦ isingSpin (σ i)) -
            Real.tanh (tapEffectiveField β h Δ2 lam q species (g ω) s i)) ^ (2 * k) ∂P ≤
          C / (N : ℝ) ^ k := by
  obtain ⟨C, hC_nn, hC⟩ := thm_main_tap_equations_of_approx hΔ2 hΔ2_symm hlam hβ0 hβ s hk
    (C_lam := 0) le_rfl
  refine ⟨C, hC_nn, fun {N} hN {species} hlam_eq {i} his {Ω} _ {P} {g} hg h ↦ ?_⟩
  exact hC hN (fun t ↦ by rw [hlam_eq t, sub_self, abs_zero, zero_div]) his hg h

/-- Symmetric-disorder form of the high-temperature MSK TAP equations ($g_{a, b} = g_{b, a}$):
$$\mathbb{E}\left(\langle \sigma_i \rangle - \tanh\left(\frac{\beta}{\sqrt{N}} \sum_{t=1}^m
\sum_{j \in I_t, j \ne i} g_{i, j} \langle \sigma_j \rangle + h - \beta^2 (\Delta^2 \Lambda
(\mathbf{1} - \mathbf{q}))_s \langle \sigma_i \rangle\right)\right)^{2k} \le \frac{C}{N^k}.$$ -/
theorem thm_main_tap_equations_symm {m : ℕ}
    {Δ2 : Matrix (Fin m) (Fin m) ℝ} (hΔ2 : ∀ a b, 0 ≤ Δ2 a b) (hΔ2_symm : Δ2.IsSymm)
    {lam : Fin m → ℝ} (hlam : IsSpeciesWeights lam)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β < β₀ Δ2 lam)
    (s : Fin m) {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ}, 0 < N → ∀ {species : Fin N → Fin m},
      (∀ t, lamN N species t = lam t) →
      ∀ {i : Fin N}, species i = s →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
        {g : Ω → Fin N → Fin N → ℝ},
        IsMskDisorder Δ2 species P g →
        (∀ ω a b, g ω a b = g ω b a) →
        ∀ (h : ℝ),
        let q := mskFixedPoint Δ2 lam β h
        Integrable (fun ω ↦
          (mskExpect β h N (g ω) (fun σ ↦ isingSpin (σ i)) -
            Real.tanh ((β / Real.sqrt N) *
              (∑ t : Fin m, ∑ j ∈ (speciesSet species t).erase i,
                g ω i j * mskExpect β h N (g ω) (fun τ ↦ isingSpin (τ j))) + h -
              β ^ 2 * (Δ2 * Matrix.diagonal lam).mulVec (1 - q) s *
                mskExpect β h N (g ω) (fun σ ↦ isingSpin (σ i)))) ^ (2 * k)) P ∧
        ∫ ω, (mskExpect β h N (g ω) (fun σ ↦ isingSpin (σ i)) -
            Real.tanh ((β / Real.sqrt N) *
              (∑ t : Fin m, ∑ j ∈ (speciesSet species t).erase i,
                g ω i j * mskExpect β h N (g ω) (fun τ ↦ isingSpin (τ j))) + h -
              β ^ 2 * (Δ2 * Matrix.diagonal lam).mulVec (1 - q) s *
                mskExpect β h N (g ω) (fun σ ↦ isingSpin (σ i)))) ^ (2 * k) ∂P ≤
          C / (N : ℝ) ^ k := by
  obtain ⟨C, hC_nn, hC⟩ := thm_main_tap_equations hΔ2 hΔ2_symm hlam hβ0 hβ s hk
  refine ⟨C, hC_nn, fun {N} hN {species} hlam_eq {i} his {Ω} _ {P} {g} hg hsym h ↦ ?_⟩
  obtain ⟨hint, hle⟩ := hC hN hlam_eq his hg h
  have hrew : ∀ ω : Ω, tapEffectiveField β h Δ2 lam (mskFixedPoint Δ2 lam β h) species (g ω) s i =
      (β / Real.sqrt N) *
        (∑ t : Fin m, ∑ j ∈ (speciesSet species t).erase i,
          g ω i j * mskExpect β h N (g ω) (fun τ ↦ isingSpin (τ j))) + h -
        β ^ 2 * (Δ2 * Matrix.diagonal lam).mulVec (1 - mskFixedPoint Δ2 lam β h) s *
          mskExpect β h N (g ω) (fun σ ↦ isingSpin (σ i)) :=
    fun ω ↦ tapEffectiveField_eq_of_isSymm β h Δ2 lam _ species (hsym ω) s i
  simp_rw [hrew] at hint hle
  exact ⟨hint, hle⟩

private lemma ae_eq_zero_of_hasLaw_gaussian_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {v : ℝ} (hv : v ≤ 0)
    (hX : HasLaw X (gaussianReal 0 (Real.toNNReal v)) P) :
    X =ᵐ[P] 0 := by
  have hv0 : Real.toNNReal v = 0 := Real.toNNReal_eq_zero.mpr hv
  rw [hv0, gaussianReal_zero_var] at hX
  change ∀ᵐ ω ∂P, X ω = 0
  rw [ae_iff]
  have hm : MeasurableSet ({x : ℝ | x ≠ 0}) := (measurableSet_singleton (0 : ℝ)).compl
  have hpre : {ω : Ω | ¬ X ω = 0} = X ⁻¹' {x : ℝ | x ≠ 0} := rfl
  rw [hpre, ← Measure.map_apply_of_aemeasurable hX.aemeasurable hm, hX.map_eq]
  simp

/-- **Decoupled two-species TAP equations** (two copies of the single-species SK model,
`decoupledDelta2 d₁ d₂`): for a spin $i \in I_0$, both the disorder field sum and the Onsager
reaction correction $\beta^2 \lambda_0 d_1 (1 - q_0) \langle \sigma_i \rangle$ decouple to species
$0$ alone. -/
theorem example_decoupled_tap_equations {d₁ d₂ : ℝ} (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    {lam : Fin 2 → ℝ} (hlam : IsSpeciesWeights lam)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β < β₀ (decoupledDelta2 d₁ d₂) lam)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ}, 0 < N → ∀ {species : Fin N → Fin 2},
      (∀ t, lamN N species t = lam t) →
      ∀ {i : Fin N}, species i = 0 →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
        {g : Ω → Fin N → Fin N → ℝ},
        IsMskDisorder (decoupledDelta2 d₁ d₂) species P g →
        (∀ ω a b, g ω a b = g ω b a) →
        ∀ (h : ℝ),
        let q := mskFixedPoint (decoupledDelta2 d₁ d₂) lam β h
        Integrable (fun ω ↦
          (mskExpect β h N (g ω) (fun σ ↦ isingSpin (σ i)) -
            Real.tanh ((β / Real.sqrt N) *
              (∑ j ∈ (speciesSet species 0).erase i,
                g ω i j * mskExpect β h N (g ω) (fun τ ↦ isingSpin (τ j))) + h -
              β ^ 2 * (lam 0 * d₁ * (1 - q 0)) *
                mskExpect β h N (g ω) (fun σ ↦ isingSpin (σ i)))) ^ (2 * k)) P ∧
        ∫ ω, (mskExpect β h N (g ω) (fun σ ↦ isingSpin (σ i)) -
            Real.tanh ((β / Real.sqrt N) *
              (∑ j ∈ (speciesSet species 0).erase i,
                g ω i j * mskExpect β h N (g ω) (fun τ ↦ isingSpin (τ j))) + h -
              β ^ 2 * (lam 0 * d₁ * (1 - q 0)) *
                mskExpect β h N (g ω) (fun σ ↦ isingSpin (σ i)))) ^ (2 * k) ∂P ≤
          C / (N : ℝ) ^ k := by
  have hΔ2_nn : ∀ a b, 0 ≤ decoupledDelta2 d₁ d₂ a b := fun a b ↦ by
    simp only [decoupledDelta2_apply]; split_ifs <;> linarith
  obtain ⟨C, hC_nn, hC⟩ := thm_main_tap_equations_symm hΔ2_nn (decoupledDelta2_isSymm d₁ d₂)
    hlam hβ0 hβ 0 hk
  refine ⟨C, hC_nn, fun {N} hN {species} hlam_eq {i} his {Ω} _ {P} {g} hg hsym h ↦ ?_⟩
  obtain ⟨hint, hle⟩ := hC hN hlam_eq his hg hsym h
  obtain ⟨_, _, _, hlaw⟩ := (isMskDisorder_def (decoupledDelta2 d₁ d₂) species P g).mp hg
  have hae_j : ∀ j ∈ (speciesSet species 1).erase i, (fun ω ↦ g ω i j) =ᵐ[P] 0 := fun j hj ↦ by
    have hj_ne : j ≠ i := (Finset.mem_erase.mp hj).1
    have hjs : species j = 1 := mem_speciesSet_iff.mp (Finset.mem_erase.mp hj).2
    rcases lt_or_gt_of_ne hj_ne.symm with hij | hji
    · refine ae_eq_zero_of_hasLaw_gaussian_zero ?_ (hlaw i j hij)
      simp [his, hjs, decoupledDelta2_apply]
    · have hl := hlaw j i hji
      have heq : (fun ω ↦ g ω j i) = fun ω ↦ g ω i j := funext fun ω ↦ hsym ω j i
      rw [heq] at hl
      refine ae_eq_zero_of_hasLaw_gaussian_zero ?_ hl
      simp [his, hjs, decoupledDelta2_apply]
  have hae_sum : ∀ᵐ ω ∂P,
      ∑ j ∈ (speciesSet species 1).erase i,
        g ω i j * mskExpect β h N (g ω) (fun τ ↦ isingSpin (τ j)) = 0 := by
    have hall : ∀ᵐ ω ∂P, ∀ j ∈ (speciesSet species 1).erase i, g ω i j = 0 :=
      (Finset.eventually_all _).mpr fun j hj ↦ hae_j j hj
    filter_upwards [hall] with ω hω
    exact Finset.sum_eq_zero fun j hj ↦ by rw [hω j hj, zero_mul]
  set q := mskFixedPoint (decoupledDelta2 d₁ d₂) lam β h
  have hae_eq : (fun ω ↦ (mskExpect β h N (g ω) (fun σ ↦ isingSpin (σ i)) -
        Real.tanh ((β / Real.sqrt N) *
          (∑ t : Fin 2, ∑ j ∈ (speciesSet species t).erase i,
            g ω i j * mskExpect β h N (g ω) (fun τ ↦ isingSpin (τ j))) + h -
          β ^ 2 * (decoupledDelta2 d₁ d₂ * Matrix.diagonal lam).mulVec (1 - q) 0 *
            mskExpect β h N (g ω) (fun σ ↦ isingSpin (σ i)))) ^ (2 * k)) =ᵐ[P]
      fun ω ↦ (mskExpect β h N (g ω) (fun σ ↦ isingSpin (σ i)) -
        Real.tanh ((β / Real.sqrt N) *
          (∑ j ∈ (speciesSet species 0).erase i,
            g ω i j * mskExpect β h N (g ω) (fun τ ↦ isingSpin (τ j))) + h -
          β ^ 2 * (lam 0 * d₁ * (1 - q 0)) *
            mskExpect β h N (g ω) (fun σ ↦ isingSpin (σ i)))) ^ (2 * k) := by
    filter_upwards [hae_sum] with ω hω
    rw [Fin.sum_univ_two, hω, add_zero, decoupled_onsagerCorrection_zero]
  exact ⟨hint.congr hae_eq, (integral_congr_ae hae_eq).symm.trans_le hle⟩

/-- **Bipartite two-species TAP equations** (pure inter-species interactions, `bipartiteDelta2 d`):
for a spin $i \in I_0$, the disorder field sum runs exclusively over $j \in I_1$ and the Onsager
reaction correction $\beta^2 \lambda_1 d (1 - q_1) \langle \sigma_i \rangle$ is driven exclusively
by species $1$. -/
theorem example_bipartite_tap_equations {d : ℝ} (hd : 0 ≤ d)
    {lam : Fin 2 → ℝ} (hlam : IsSpeciesWeights lam)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β < β₀ (bipartiteDelta2 d) lam)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ}, 0 < N → ∀ {species : Fin N → Fin 2},
      (∀ t, lamN N species t = lam t) →
      ∀ {i : Fin N}, species i = 0 →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
        {g : Ω → Fin N → Fin N → ℝ},
        IsMskDisorder (bipartiteDelta2 d) species P g →
        (∀ ω a b, g ω a b = g ω b a) →
        ∀ (h : ℝ),
        let q := mskFixedPoint (bipartiteDelta2 d) lam β h
        Integrable (fun ω ↦
          (mskExpect β h N (g ω) (fun σ ↦ isingSpin (σ i)) -
            Real.tanh ((β / Real.sqrt N) *
              (∑ j ∈ speciesSet species 1,
                g ω i j * mskExpect β h N (g ω) (fun τ ↦ isingSpin (τ j))) + h -
              β ^ 2 * (lam 1 * d * (1 - q 1)) *
                mskExpect β h N (g ω) (fun σ ↦ isingSpin (σ i)))) ^ (2 * k)) P ∧
        ∫ ω, (mskExpect β h N (g ω) (fun σ ↦ isingSpin (σ i)) -
            Real.tanh ((β / Real.sqrt N) *
              (∑ j ∈ speciesSet species 1,
                g ω i j * mskExpect β h N (g ω) (fun τ ↦ isingSpin (τ j))) + h -
              β ^ 2 * (lam 1 * d * (1 - q 1)) *
                mskExpect β h N (g ω) (fun σ ↦ isingSpin (σ i)))) ^ (2 * k) ∂P ≤
          C / (N : ℝ) ^ k := by
  have hΔ2_nn : ∀ a b, 0 ≤ bipartiteDelta2 d a b := fun a b ↦ by
    simp only [bipartiteDelta2_apply]; split_ifs <;> linarith
  obtain ⟨C, hC_nn, hC⟩ := thm_main_tap_equations_symm hΔ2_nn (bipartiteDelta2_isSymm d)
    hlam hβ0 hβ 0 hk
  refine ⟨C, hC_nn, fun {N} hN {species} hlam_eq {i} his {Ω} _ {P} {g} hg hsym h ↦ ?_⟩
  obtain ⟨hint, hle⟩ := hC hN hlam_eq his hg hsym h
  obtain ⟨_, _, _, hlaw⟩ := (isMskDisorder_def (bipartiteDelta2 d) species P g).mp hg
  have hae_j : ∀ j ∈ (speciesSet species 0).erase i, (fun ω ↦ g ω i j) =ᵐ[P] 0 := fun j hj ↦ by
    have hj_ne : j ≠ i := (Finset.mem_erase.mp hj).1
    have hjs : species j = 0 := mem_speciesSet_iff.mp (Finset.mem_erase.mp hj).2
    rcases lt_or_gt_of_ne hj_ne.symm with hij | hji
    · refine ae_eq_zero_of_hasLaw_gaussian_zero ?_ (hlaw i j hij)
      simp [his, hjs, bipartiteDelta2_apply]
    · have hl := hlaw j i hji
      have heq : (fun ω ↦ g ω j i) = fun ω ↦ g ω i j := funext fun ω ↦ hsym ω j i
      rw [heq] at hl
      refine ae_eq_zero_of_hasLaw_gaussian_zero ?_ hl
      simp [his, hjs, bipartiteDelta2_apply]
  have hae_sum : ∀ᵐ ω ∂P,
      ∑ j ∈ (speciesSet species 0).erase i,
        g ω i j * mskExpect β h N (g ω) (fun τ ↦ isingSpin (τ j)) = 0 := by
    have hall : ∀ᵐ ω ∂P, ∀ j ∈ (speciesSet species 0).erase i, g ω i j = 0 :=
      (Finset.eventually_all _).mpr fun j hj ↦ hae_j j hj
    filter_upwards [hall] with ω hω
    exact Finset.sum_eq_zero fun j hj ↦ by rw [hω j hj, zero_mul]
  have herase1 : (speciesSet species 1).erase i = speciesSet species 1 :=
    Finset.erase_eq_of_notMem fun hi1 ↦ zero_ne_one (his.symm.trans (mem_speciesSet_iff.mp hi1))
  set q := mskFixedPoint (bipartiteDelta2 d) lam β h
  have hae_eq : (fun ω ↦ (mskExpect β h N (g ω) (fun σ ↦ isingSpin (σ i)) -
        Real.tanh ((β / Real.sqrt N) *
          (∑ t : Fin 2, ∑ j ∈ (speciesSet species t).erase i,
            g ω i j * mskExpect β h N (g ω) (fun τ ↦ isingSpin (τ j))) + h -
          β ^ 2 * (bipartiteDelta2 d * Matrix.diagonal lam).mulVec (1 - q) 0 *
            mskExpect β h N (g ω) (fun σ ↦ isingSpin (σ i)))) ^ (2 * k)) =ᵐ[P]
      fun ω ↦ (mskExpect β h N (g ω) (fun σ ↦ isingSpin (σ i)) -
        Real.tanh ((β / Real.sqrt N) *
          (∑ j ∈ speciesSet species 1,
            g ω i j * mskExpect β h N (g ω) (fun τ ↦ isingSpin (τ j))) + h -
          β ^ 2 * (lam 1 * d * (1 - q 1)) *
            mskExpect β h N (g ω) (fun σ ↦ isingSpin (σ i)))) ^ (2 * k) := by
    filter_upwards [hae_sum] with ω hω
    rw [Fin.sum_univ_two, hω, zero_add, herase1, bipartite_onsagerCorrection_zero]
  exact ⟨hint.congr hae_eq, (integral_congr_ae hae_eq).symm.trans_le hle⟩

end MainTapTheoremAndExamples

/-! ### 3. Product-Gaussian Disorder Existence, Non-Vacuity, and Positive-`β` Erratum Witness -/

section DisorderExistenceNonVacuityAndErratum

/-- Canonical product-Gaussian construction of a symmetric MSK disorder array `g` satisfying
`IsMskDisorder Δ2 species P g` for any variance profile `Δ2` and species assignment `species`. -/
theorem exists_isMskDisorder {m N : ℕ} (Δ2 : Matrix (Fin m) (Fin m) ℝ)
    (species : Fin N → Fin m) :
    ∃ (P : Measure ({p : Fin N × Fin N // p.1 < p.2} → ℝ))
      (g : ({p : Fin N × Fin N // p.1 < p.2} → ℝ) → Fin N → Fin N → ℝ),
      IsMskDisorder Δ2 species P g ∧ ∀ ω a b, g ω a b = g ω b a := by
  let Idx := {p : Fin N × Fin N // p.1 < p.2}
  let μ_fn : Idx → Measure ℝ :=
    fun p ↦ gaussianReal 0 (Real.toNNReal (Δ2 (species p.1.1) (species p.1.2)))
  let P : Measure (Idx → ℝ) := Measure.pi μ_fn
  let g : (Idx → ℝ) → Fin N → Fin N → ℝ := matOfUpper
  have hsym : ∀ ω a b, g ω a b = g ω b a := fun ω a b ↦ by
    simp only [g, matOfUpper_def]
    rcases lt_trichotomy a b with hab | rfl | hba
    · simp [hab, lt_asymm hab]
    · simp
    · simp [hba, lt_asymm hba]
  refine ⟨P, g, ?_, hsym⟩
  rw [isMskDisorder_def]
  refine ⟨inferInstance, fun a b ↦ (continuous_matOfUpper_apply a b).measurable, ?_, ?_⟩
  · have heq : (fun (p : Idx) (ω : Idx → ℝ) ↦ g ω p.1.1 p.1.2) = fun p ω ↦ ω p := by
      ext p ω; simp [g, matOfUpper_def, p.2]
    rw [heq]
    exact iIndepFun_pi fun _ ↦ aemeasurable_id
  · intro a b hab
    let p_ab : Idx := ⟨(a, b), hab⟩
    have heq : (fun ω : Idx → ℝ ↦ g ω a b) = fun ω ↦ ω p_ab := by
      ext ω; simp [g, matOfUpper_def, p_ab, hab]
    rw [heq]
    exact ⟨(measurable_pi_apply p_ab).aemeasurable, (measurePreserving_eval μ_fn p_ab).map_eq⟩

/-- **Joint non-vacuity witness for the main MSK TAP theorem**: a concrete $4$-spin, $2$-species
indefinite (non-convex) bipartite MSK model with $\beta = 1 / 4 \in (0, \beta_0)$ and a concrete
symmetric product-Gaussian disorder law satisfying all hypotheses and the conclusion of
`thm_main_tap_equations_symm`. -/
theorem exists_nonvacuous_thm_main :
    ∃ (Δ2 : Matrix (Fin 2) (Fin 2) ℝ) (lam : Fin 2 → ℝ) (β : ℝ)
      (species : Fin 4 → Fin 2) (i : Fin 4)
      (P : Measure ({p : Fin 4 × Fin 4 // p.1 < p.2} → ℝ))
      (g : ({p : Fin 4 × Fin 4 // p.1 < p.2} → ℝ) → Fin 4 → Fin 4 → ℝ) (C : ℝ),
      IsSpeciesWeights lam ∧
      (∀ a b, 0 ≤ Δ2 a b) ∧
      Δ2.IsSymm ∧
      ¬ Δ2.PosSemidef ∧
      0 < β ∧
      β < β₀ Δ2 lam ∧
      (∀ t, lamN 4 species t = lam t) ∧
      species i = 0 ∧
      IsMskDisorder Δ2 species P g ∧
      (∀ ω a b, g ω a b = g ω b a) ∧
      0 ≤ C ∧
      ∀ h : ℝ,
        let q := mskFixedPoint Δ2 lam β h
        ∫ ω, (mskExpect β h 4 (g ω) (fun σ ↦ isingSpin (σ i)) -
            Real.tanh ((β / Real.sqrt 4) *
              (∑ t : Fin 2, ∑ j ∈ (speciesSet species t).erase i,
                g ω i j * mskExpect β h 4 (g ω) (fun τ ↦ isingSpin (τ j))) + h -
              β ^ 2 * (Δ2 * Matrix.diagonal lam).mulVec (1 - q) 0 *
                mskExpect β h 4 (g ω) (fun σ ↦ isingSpin (σ i)))) ^ 2 ∂P ≤
          C / 4 := by
  let Δ2 : Matrix (Fin 2) (Fin 2) ℝ := bipartiteDelta2 1
  let lam : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)
  let β : ℝ := 1 / 4
  let species : Fin 4 → Fin 2 := ![0, 0, 1, 1]
  have hlam : IsSpeciesWeights lam := ⟨le_rfl, fun _ ↦ ⟨by norm_num, by norm_num⟩, by simp [lam]⟩
  have hΔ2_nn : ∀ a b, 0 ≤ Δ2 a b := fun a b ↦ by
    simp only [Δ2, bipartiteDelta2_apply]; split_ifs <;> norm_num
  have hΔ2_symm : Δ2.IsSymm := bipartiteDelta2_isSymm 1
  have hnot_psd : ¬ Δ2.PosSemidef := not_bipartiteDelta2_posSemidef zero_lt_one
  have hβ_lt : β < β₀ Δ2 lam := by
    have hρ : mskSpectralRadius Δ2 lam = 1 / 2 := by
      rw [bipartite_mskSpectralRadius zero_le_one (by norm_num)]
      have hsq : Real.sqrt ((1 / 2 : ℝ) * (1 / 2 : ℝ)) = 1 / 2 := by
        rw [show (1 / 2 : ℝ) * (1 / 2 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
      rw [hsq]; norm_num
    have hα : indefiniteIndicator Δ2 = 2 := indefiniteIndicator_eq_two_of_not_posSemidef hnot_psd
    rw [β₀_def, βc_def, hρ, hα]
    have hs1 : (Real.sqrt (1 / 2 : ℝ))⁻¹ = Real.sqrt 2 := by
      rw [Real.sqrt_div zero_le_one 2, Real.sqrt_one, one_div, inv_inv]
    have hs2 : Real.sqrt (4 * 2) = 2 * Real.sqrt 2 := by
      rw [show (4 * 2 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by norm_num)]
    rw [hs1, hs2, div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 4)
      (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num)))]
    have h1_lt : 1 < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  have hc0 : (Finset.univ.filter (fun j : Fin 4 ↦ species j = 0)).card = 2 := by decide
  have hc1 : (Finset.univ.filter (fun j : Fin 4 ↦ species j = 1)).card = 2 := by decide
  have hlamN : ∀ t, lamN 4 species t = lam t := fun t ↦ by
    rw [lamN_def, speciesSet_def]
    fin_cases t
    · change ((Finset.univ.filter (fun j : Fin 4 ↦ species j = 0)).card : ℝ) / (4 : ℕ) = 1 / 2
      rw [hc0]; norm_num
    · change ((Finset.univ.filter (fun j : Fin 4 ↦ species j = 1)).card : ℝ) / (4 : ℕ) = 1 / 2
      rw [hc1]; norm_num
  obtain ⟨P, g, hg, hsym⟩ := exists_isMskDisorder Δ2 species
  obtain ⟨C, hC_nn, hC⟩ := thm_main_tap_equations_symm hΔ2_nn hΔ2_symm hlam
    (by norm_num : (0 : ℝ) ≤ β) hβ_lt 0 (le_rfl : 1 ≤ 1)
  refine ⟨Δ2, lam, β, species, 0, P, g, C, hlam, hΔ2_nn, hΔ2_symm, hnot_psd, by norm_num,
    hβ_lt, hlamN, rfl, hg, hsym, hC_nn, fun h ↦ ?_⟩
  simpa using (hC (by norm_num : 0 < 4) hlamN (i := 0) rfl hg hsym h).2

private lemma replicaOverlapMgf_pos_beta_pt_ge
    (Δ2 : Matrix (Fin 2) (Fin 2) ℝ) (lam : Fin 2 → ℝ) (γ : ℝ)
    (g₀ : Fin 4 → Fin 4 → ℝ) :
    (1 / 256 : ℝ) *
        (1 - (1 / 100 : ℝ) * ∑ p : {p : Fin 4 × Fin 4 // p.1 < p.2}, |g₀ p.1.1 p.1.2|) ≤
      replicaOverlapMgf Δ2 lam (![0, 0, 1, 1] : Fin 4 → Fin 2) 0 0 γ
        (mskField (1 / 200) 4 g₀) := by
  let Idx := {p : Fin 4 × Fin 4 // p.1 < p.2}
  let species : Fin 4 → Fin 2 := ![0, 0, 1, 1]
  let S_val : ℝ := ∑ p : Idx, |g₀ p.1.1 p.1.2|
  have hfield_bdd : ∀ τ : Fin 4 → Bool,
      |mskField (1 / 200) 4 g₀ τ| ≤ (1 / 400 : ℝ) * S_val := fun τ ↦ by
    have hsub : mskField (1 / 200) 4 g₀ τ = (1 / 400 : ℝ) *
        ∑ p : Idx, g₀ p.1.1 p.1.2 * isingSpin (τ p.1.1) * isingSpin (τ p.1.2) := by
      rw [mskField_def]
      have hs4 : (1 / 200 : ℝ) / Real.sqrt ((4 : ℕ) : ℝ) = 1 / 400 := by
        push_cast; rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
      rw [hs4]; congr 1; symm
      calc (∑ p : Idx, g₀ p.1.1 p.1.2 * isingSpin (τ p.1.1) * isingSpin (τ p.1.2))
          = ∑ p ∈ Finset.univ.filter (fun p : Fin 4 × Fin 4 ↦ p.1 < p.2),
              g₀ p.1 p.2 * isingSpin (τ p.1) * isingSpin (τ p.2) :=
            Finset.sum_bij (fun p _ ↦ p.1)
              (fun p _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩)
              (fun _ _ _ _ hp ↦ Subtype.ext hp)
              (fun p hp ↦ ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩)
              (fun _ _ ↦ rfl)
        _ = _ := by
            rw [Finset.sum_filter, Fintype.sum_prod_type]
            exact Finset.sum_congr rfl fun a _ ↦ (Finset.sum_filter _ _).symm
    rw [hsub, abs_mul, abs_of_nonneg (by norm_num)]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (by norm_num)
    refine Finset.sum_le_sum fun p _ ↦ ?_
    rw [abs_mul, abs_mul, abs_isingSpin, abs_isingSpin, mul_one, mul_one]
  have hZ_le : replicaPartition 0 (mskField (1 / 200) 4 g₀) ≤
      16 * Real.exp ((1 / 400 : ℝ) * S_val) := by
    rw [replicaPartition_def]
    calc ∑ τ : Fin 4 → Bool, Real.exp (mskField (1 / 200) 4 g₀ τ + 0 * ∑ j, isingSpin (τ j))
        ≤ ∑ _τ : Fin 4 → Bool, Real.exp ((1 / 400 : ℝ) * S_val) := by
          refine Finset.sum_le_sum fun τ _ ↦ Real.exp_le_exp.mpr ?_
          rw [zero_mul, add_zero]; exact (le_abs_self _).trans (hfield_bdd τ)
      _ = 16 * Real.exp ((1 / 400 : ℝ) * S_val) := by simp [Fintype.card_pi, Fintype.card_bool]
  have hw_ge : ∀ τ : Fin 4 → Bool,
      (1 / 16 : ℝ) * Real.exp (-(1 / 200 : ℝ) * S_val) ≤
        replicaWeight 0 (mskField (1 / 200) 4 g₀) τ := fun τ ↦ by
    rw [replicaWeight_def]
    have hnum_ge : Real.exp (-(1 / 400 : ℝ) * S_val) ≤
        Real.exp (mskField (1 / 200) 4 g₀ τ + 0 * ∑ j, isingSpin (τ j)) := by
      refine Real.exp_le_exp.mpr ?_
      rw [zero_mul, add_zero]; linarith [(abs_le.mp (hfield_bdd τ)).1]
    have hZ_pos : 0 < replicaPartition 0 (mskField (1 / 200) 4 g₀) := by
      rw [replicaPartition_def]
      exact Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
    calc (1 / 16 : ℝ) * Real.exp (-(1 / 200 : ℝ) * S_val)
        = Real.exp (-(1 / 400 : ℝ) * S_val) / (16 * Real.exp ((1 / 400 : ℝ) * S_val)) := by
          rw [eq_div_iff (by positivity)]
          calc (1 / 16 : ℝ) * Real.exp (-(1 / 200 : ℝ) * S_val) *
                (16 * Real.exp ((1 / 400 : ℝ) * S_val))
              = Real.exp (-(1 / 200 : ℝ) * S_val) * Real.exp ((1 / 400 : ℝ) * S_val) := by ring
            _ = Real.exp (-(1 / 200 : ℝ) * S_val + (1 / 400 : ℝ) * S_val) :=
                (Real.exp_add _ _).symm
            _ = Real.exp (-(1 / 400 : ℝ) * S_val) := by congr 1; ring
      _ ≤ _ := div_le_div₀ (Real.exp_pos _).le hnum_ge hZ_pos hZ_le
  let σ₁ : Fin 4 → Bool := ![true, true, true, true]
  let σ₂ : Fin 4 → Bool := ![true, false, true, false]
  have hR0 : (fun s ↦ speciesOverlap species σ₁ σ₂ s - (0 : Fin 2 → ℝ) s) = 0 := by
    ext s; fin_cases s <;>
      simp [speciesOverlap_def, speciesSet_def, Finset.sum_filter, Fin.sum_univ_four,
        species, σ₁, σ₂, isingSpin_def]
  rw [replicaOverlapMgf_def]
  have hw_nn := (replicaWeight_bounds 0 (mskField (1 / 200) 4 g₀)).1
  have hsingle : replicaWeight 0 (mskField (1 / 200) 4 g₀) σ₁ *
      replicaWeight 0 (mskField (1 / 200) 4 g₀) σ₂ *
      mskOverlapWeight Δ2 lam species 0 γ σ₁ σ₂ ≤
    ∑ τ₁ : Fin 4 → Bool, ∑ τ₂ : Fin 4 → Bool,
      replicaWeight 0 (mskField (1 / 200) 4 g₀) τ₁ *
        replicaWeight 0 (mskField (1 / 200) 4 g₀) τ₂ *
        mskOverlapWeight Δ2 lam species 0 γ τ₁ τ₂ := by
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun τ₁ ↦ ∑ τ₂ : Fin 4 → Bool, replicaWeight 0 (mskField (1 / 200) 4 g₀) τ₁ *
        replicaWeight 0 (mskField (1 / 200) 4 g₀) τ₂ * mskOverlapWeight Δ2 lam species 0 γ τ₁ τ₂)
      (fun τ₁ _ ↦ Finset.sum_nonneg fun τ₂ _ ↦
        mul_nonneg (mul_nonneg (hw_nn τ₁) (hw_nn τ₂))
          (by rw [mskOverlapWeight_def]; exact (Real.exp_pos _).le))
      (Finset.mem_univ σ₁))
    exact Finset.single_le_sum
      (fun τ₂ _ ↦ mul_nonneg (mul_nonneg (hw_nn σ₁) (hw_nn τ₂))
        (by rw [mskOverlapWeight_def]; exact (Real.exp_pos _).le))
      (Finset.mem_univ σ₂)
  have hW1 : mskOverlapWeight Δ2 lam species 0 γ σ₁ σ₂ = 1 := by
    rw [mskOverlapWeight_def, hR0, overlapQuadForm_def]; simp
  rw [hW1, mul_one] at hsingle
  have hprod_w : (1 / 256 : ℝ) * Real.exp (-(1 / 100 : ℝ) * S_val) ≤
      replicaWeight 0 (mskField (1 / 200) 4 g₀) σ₁ *
        replicaWeight 0 (mskField (1 / 200) 4 g₀) σ₂ := by
    calc (1 / 256 : ℝ) * Real.exp (-(1 / 100 : ℝ) * S_val)
        = ((1 / 16 : ℝ) * Real.exp (-(1 / 200 : ℝ) * S_val)) *
            ((1 / 16 : ℝ) * Real.exp (-(1 / 200 : ℝ) * S_val)) := by
          have he : -(1 / 100 : ℝ) * S_val =
              -(1 / 200 : ℝ) * S_val + -(1 / 200 : ℝ) * S_val := by ring
          rw [he, Real.exp_add]; ring
      _ ≤ _ := mul_le_mul (hw_ge σ₁) (hw_ge σ₂) (by positivity)
          ((by positivity : (0 : ℝ) ≤ (1 / 16 : ℝ) *
            Real.exp (-(1 / 200 : ℝ) * S_val)).trans (hw_ge σ₁))
  have hexp_lin : 1 - (1 / 100 : ℝ) * S_val ≤ Real.exp (-(1 / 100 : ℝ) * S_val) := by
    linarith [Real.add_one_le_exp (-(1 / 100 : ℝ) * S_val)]
  exact (mul_le_mul_of_nonneg_left hexp_lin (by norm_num)).trans (hprod_w.trans hsingle)

/-- **Positive-temperature Gaussian-disorder counterexample for negative $\gamma$**:
Even at strictly positive inverse temperature $0 < \beta = 1 / 200 < \beta_0(\Delta^2, \lambda)$
under a genuine product-Gaussian disorder law `IsMskDisorder`, omitting $0 \le \gamma$ makes the
exponential overlap concentration bound false at $\gamma = -500$: the determinant bound on the
right-hand side is strictly smaller than the quenched-averaged two-replica overlap MGF at the fixed
point `q = mskFixedPoint Δ2 lam β 0`. -/
theorem erratum_thm1_negative_gamma_positive_beta :
    let Δ2 : Matrix (Fin 2) (Fin 2) ℝ := 1
    let lam : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)
    let species : Fin 4 → Fin 2 := ![0, 0, 1, 1]
    let β : ℝ := 1 / 200
    let h : ℝ := 0
    let γ : ℝ := -500
    let q : Fin 2 → ℝ := mskFixedPoint Δ2 lam β h
    ∃ (P : Measure ({p : Fin 4 × Fin 4 // p.1 < p.2} → ℝ))
      (g : ({p : Fin 4 × Fin 4 // p.1 < p.2} → ℝ) → Fin 4 → Fin 4 → ℝ),
      IsSpeciesWeights lam ∧
      (∀ s t, 0 ≤ Δ2 s t) ∧
      Δ2.IsSymm ∧
      (∀ s, lamN 4 species s = lam s) ∧
      0 < β ∧
      β < β₀ Δ2 lam ∧
      IsMskDisorder Δ2 species P g ∧
      2 * γ < (βc Δ2 lam) ^ 2 - 4 * indefiniteIndicator Δ2 * β ^ 2 ∧
      ((1 - (2 * γ + 4 * indefiniteIndicator Δ2 * β ^ 2) • symmProfileAbs Δ2 lam).det) ^
        (-(1 / 2 : ℝ)) <
      ∫ ω, replicaOverlapMgf Δ2 lam species q h γ (mskField β 4 (g ω)) ∂P := by
  intro Δ2 lam species β h γ q
  obtain ⟨P, g, hg, _⟩ := exists_isMskDisorder Δ2 species
  have hlam : IsSpeciesWeights lam := ⟨le_rfl, fun _ ↦ ⟨by norm_num, by norm_num⟩, by simp [lam]⟩
  have hΔ2_nn : ∀ s t, 0 ≤ Δ2 s t := fun s t ↦ by
    simp only [Δ2, Matrix.one_apply]; split_ifs <;> norm_num
  have hΔ2_symm : Δ2.IsSymm := Matrix.isSymm_one
  have hc0 : (Finset.univ.filter (fun j : Fin 4 ↦ species j = 0)).card = 2 := by decide
  have hc1 : (Finset.univ.filter (fun j : Fin 4 ↦ species j = 1)).card = 2 := by decide
  have hlamN : ∀ s, lamN 4 species s = lam s := fun s ↦ by
    rw [lamN_def, speciesSet_def]
    fin_cases s
    · change ((Finset.univ.filter (fun j : Fin 4 ↦ species j = 0)).card : ℝ) / (4 : ℕ) = 1 / 2
      rw [hc0]; norm_num
    · change ((Finset.univ.filter (fun j : Fin 4 ↦ species j = 1)).card : ℝ) / (4 : ℕ) = 1 / 2
      rw [hc1]; norm_num
  have hsymm_eq : symmProfile Δ2 lam = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext s t; fin_cases s <;> fin_cases t <;>
      simp [symmProfile_eq_symmScaledMatrix, symmScaledMatrix_apply, Δ2, lam, ← mul_inv,
        Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hρ : mskSpectralRadius Δ2 lam = 1 / 2 := by
    rw [mskSpectralRadius_def, ← symmProfile_eq_symmScaledMatrix, hsymm_eq, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hone : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = 1 := CStarRing.norm_one
    rw [hone, mul_one]
  have hβc_sq : (βc Δ2 lam) ^ 2 = 2 := by
    rw [βc_def, hρ, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num
  have hΔ2_psd : Δ2.PosSemidef := by
    have heq_dec : Δ2 = decoupledDelta2 1 1 := by
      ext s t; fin_cases s <;> fin_cases t <;> simp [Δ2, decoupledDelta2_apply]
    rw [heq_dec]; exact decoupledDelta2_posSemidef zero_le_one zero_le_one
  have hα_one : indefiniteIndicator Δ2 = 1 :=
    indefiniteIndicator_eq_one_of_posSemidef hΔ2_psd
  have hβ_lt : β < β₀ Δ2 lam := by
    rw [β₀_def, hα_one, βc_def, hρ]
    have hs1 : (Real.sqrt (1 / 2 : ℝ))⁻¹ = Real.sqrt 2 := by
      rw [Real.sqrt_div zero_le_one 2, Real.sqrt_one, one_div, inv_inv]
    have hs2 : Real.sqrt (4 * 1) = 2 := by
      rw [mul_one, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hs1, hs2, div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 200) (by norm_num : (0 : ℝ) < 2)]
    have h1_lt : 1 < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    linarith
  have hq_zero : q = 0 := by
    symm
    refine eq_mskFixedPoint_of_fpStep hΔ2_nn hΔ2_symm (fun _ ↦ by norm_num)
      (by norm_num : (0 : ℝ) ≤ β) hβ_lt h ⟨fun _ ↦ le_rfl, fun _ ↦ zero_le_one⟩ ?_
    ext s; simp [fpStep_def, h]
  refine ⟨P, g, hlam, hΔ2_nn, hΔ2_symm, hlamN, by norm_num, hβ_lt, hg,
    by rw [hβc_sq, hα_one]; dsimp [β, γ]; norm_num, ?_⟩
  have hV_eq : symmProfileAbs Δ2 lam = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [symmProfileAbs_eq_symmProfile_of_posSemidef hΔ2_psd, hsymm_eq]
  set d_diag : ℝ := 1 - (2 * γ + 4 * indefiniteIndicator Δ2 * β ^ 2) * (1 / 2)
  have hd_gt : (500 : ℝ) < d_diag := by dsimp [d_diag, γ, β]; rw [hα_one]; norm_num
  have hdet_eq : ((1 - (2 * γ + 4 * indefiniteIndicator Δ2 * β ^ 2) •
      symmProfileAbs Δ2 lam).det) ^ (-(1 / 2 : ℝ)) = d_diag⁻¹ := by
    have hmat : (1 : Matrix (Fin 2) (Fin 2) ℝ) -
        (2 * γ + 4 * indefiniteIndicator Δ2 * β ^ 2) • symmProfileAbs Δ2 lam =
        Matrix.diagonal (fun _ : Fin 2 ↦ d_diag) := by
      rw [hV_eq]; ext s t
      by_cases hst : s = t
      · subst hst
        simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply,
          Matrix.diagonal_apply_eq, smul_eq_mul]
        dsimp only [d_diag]; ring
      · simp only [Matrix.sub_apply, Matrix.one_apply_ne hst, Matrix.smul_apply,
          Matrix.diagonal_apply_ne _ hst, smul_eq_mul, mul_zero, sub_zero]
    rw [hmat, Matrix.det_diagonal, Fin.prod_univ_two]
    have hsq : d_diag * d_diag = d_diag ^ (2 : ℝ) := by norm_num; ring
    rw [hsq, ← Real.rpow_mul (by linarith)]
    norm_num; exact Real.rpow_neg_one d_diag
  have hrhs_lt : ((1 - (2 * γ + 4 * indefiniteIndicator Δ2 * β ^ 2) •
      symmProfileAbs Δ2 lam).det) ^ (-(1 / 2 : ℝ)) < 1 / 500 := by
    rw [hdet_eq, one_div]; exact inv_strictAnti₀ (by norm_num) hd_gt
  obtain ⟨hP, hmeas_g, _, hlaw⟩ := (isMskDisorder_def Δ2 species P g).mp hg
  have : IsProbabilityMeasure P := hP
  let Idx := {p : Fin 4 × Fin 4 // p.1 < p.2}
  let S_fn : (Idx → ℝ) → ℝ := fun ω ↦ ∑ p : Idx, |g ω p.1.1 p.1.2|
  have hp_int_le : ∀ p : Idx,
      Integrable (fun ω ↦ |g ω p.1.1 p.1.2|) P ∧ ∫ ω, |g ω p.1.1 p.1.2| ∂P ≤ 4 := fun p ↦ by
    have hl := hlaw p.1.1 p.1.2 p.2
    have hv_le : (Real.toNNReal (Δ2 (species p.1.1) (species p.1.2)) : ℝ) ≤ 1 := by
      rw [Real.coe_toNNReal _ (hΔ2_nn _ _)]
      simp only [Δ2, Matrix.one_apply]; split_ifs <;> norm_num
    have hm1 : Integrable (fun ω ↦ Real.exp (1 * g ω p.1.1 p.1.2)) P := by
      rw [← mgf_pos_iff, mgf_gaussianReal hl 1]; exact Real.exp_pos _
    have hm2 : Integrable (fun ω ↦ Real.exp ((-1 : ℝ) * g ω p.1.1 p.1.2)) P := by
      rw [← mgf_pos_iff, mgf_gaussianReal hl (-1)]; exact Real.exp_pos _
    have hdom : ∀ ω, |g ω p.1.1 p.1.2| ≤
        Real.exp (1 * g ω p.1.1 p.1.2) + Real.exp ((-1 : ℝ) * g ω p.1.1 p.1.2) := fun ω ↦ by
      simpa only [one_mul, neg_one_mul] using abs_le_exp_add_exp_neg (g ω p.1.1 p.1.2)
    have hint : Integrable (fun ω ↦ |g ω p.1.1 p.1.2|) P :=
      (hm1.add hm2).mono'
        (continuous_abs.measurable.comp (hmeas_g p.1.1 p.1.2)).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hdom ω)
    refine ⟨hint, ?_⟩
    have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have h1 := Real.add_one_le_exp (-1 / 2 : ℝ)
      have h2 : Real.exp (1 / 2 : ℝ) * Real.exp (-1 / 2 : ℝ) = 1 := by
        rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    calc ∫ ω, |g ω p.1.1 p.1.2| ∂P
        ≤ ∫ ω, (Real.exp (1 * g ω p.1.1 p.1.2) + Real.exp ((-1 : ℝ) * g ω p.1.1 p.1.2)) ∂P :=
          integral_mono hint (hm1.add hm2) hdom
      _ = mgf (fun ω ↦ g ω p.1.1 p.1.2) P 1 + mgf (fun ω ↦ g ω p.1.1 p.1.2) P (-1) :=
          integral_add hm1 hm2
      _ ≤ 2 + 2 := by
          rw [mgf_gaussianReal hl 1, mgf_gaussianReal hl (-1)]
          have he1 : Real.exp (0 * 1 +
              (Real.toNNReal (Δ2 (species p.1.1) (species p.1.2)) : ℝ) * 1 ^ 2 / 2) ≤
              Real.exp (1 / 2 : ℝ) := Real.exp_le_exp.mpr (by linarith)
          have he2 : Real.exp (0 * (-1) +
              (Real.toNNReal (Δ2 (species p.1.1) (species p.1.2)) : ℝ) * (-1) ^ 2 / 2) ≤
              Real.exp (1 / 2 : ℝ) := Real.exp_le_exp.mpr (by linarith)
          linarith
      _ = 4 := by norm_num
  have hS_int : Integrable S_fn P := integrable_finsetSum _ fun p _ ↦ (hp_int_le p).1
  have hS_le : ∫ ω, S_fn ω ∂P ≤ 24 := by
    dsimp only [S_fn]; rw [integral_finsetSum _ fun p _ ↦ (hp_int_le p).1]
    have hcard : (Finset.univ : Finset Idx).card = 6 := by decide
    calc ∑ p : Idx, ∫ ω, |g ω p.1.1 p.1.2| ∂P
        ≤ ∑ _p : Idx, (4 : ℝ) := Finset.sum_le_sum fun p _ ↦ (hp_int_le p).2
      _ = 24 := by simp [hcard]; norm_num
  have hmgf_int : Integrable (fun ω ↦
      replicaOverlapMgf Δ2 lam species q h γ (mskField β 4 (g ω))) P := by
    have heq : (fun ω ↦ replicaOverlapMgf Δ2 lam species q h γ (mskField β 4 (g ω))) =
        fun ω ↦ ∑ σ₁, ∑ σ₂, replicaWeight h (mskField β 4 (g ω)) σ₁ *
          replicaWeight h (mskField β 4 (g ω)) σ₂ * mskOverlapWeight Δ2 lam species q γ σ₁ σ₂ :=
      funext fun _ ↦ replicaOverlapMgf_def _ _ _ _ _ _ _
    rw [heq]; exact integrable_replicaWeight_sum hg β h _
  have hlb_int : Integrable (fun ω ↦ (1 / 256 : ℝ) * (1 - (1 / 100 : ℝ) * S_fn ω)) P :=
    ((integrable_const 1).sub (hS_int.const_mul _)).const_mul _
  have hpt : ∀ ω, (1 / 256 : ℝ) * (1 - (1 / 100 : ℝ) * S_fn ω) ≤
      replicaOverlapMgf Δ2 lam species q h γ (mskField β 4 (g ω)) := fun ω ↦ by
    rw [hq_zero]; exact replicaOverlapMgf_pos_beta_pt_ge Δ2 lam γ (g ω)
  have hlhs_ge : (19 / 6400 : ℝ) ≤
      ∫ ω, replicaOverlapMgf Δ2 lam species q h γ (mskField β 4 (g ω)) ∂P := by
    have hi := integral_mono hlb_int hmgf_int hpt
    rw [integral_const_mul, integral_sub (integrable_const 1) (hS_int.const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul] at hi
    linarith
  linarith

end DisorderExistenceNonVacuityAndErratum

end Papers.arxiv_2308_09099

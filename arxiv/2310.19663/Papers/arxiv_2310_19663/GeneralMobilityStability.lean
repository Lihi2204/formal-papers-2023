module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dianming Hou, Zhonghua Qiao, Lili Ju, "A
   linear doubly stabilized Crank-Nicolson scheme for the Allen-Cahn equation with a general
   mobility", arXiv:2310.19663 (v1), https://arxiv.org/abs/2310.19663. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.NeumannLaplacian2D.Basic
public import Papers.arxiv_2310_19663.ContinuousModel
public import Papers.arxiv_2310_19663.ContinuousMBP
public import Papers.arxiv_2310_19663.EnergyAndTruncation
public import Papers.arxiv_2310_19663.GeneralMobilityError
public import Papers.arxiv_2310_19663.SchemeAndMBP

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# General-Mobility Discrete Energy Stability and Non-Vacuity Witnesses

Discrete free-energy stability on non-uniform temporal partitions and concrete Section 3–4
non-vacuity witnesses for the linear doubly stabilized Crank–Nicolson scheme applied to the 2D
Allen–Cahn equation with general strictly positive mobility $M(\phi) \ge M_0 > 0$:

1. **Discrete free-energy stability**:
   - `Papers.arxiv_2310_19663.generalMobility_energy_stability`
   - `Papers.arxiv_2310_19663.generalMobility_energy_stability_of_mesh`
2. **Section 3 and Section 4 non-vacuity witnesses**:
   - `Papers.arxiv_2310_19663.section3_and_4_nonvacuity_witnesses`: instantiates the
     general-mobility $\ell^\infty$ error and discrete energy stability theorems on the genuinely
     $(x, y, t)$-varying exact solution `exactSolCos` with smooth non-constant mobility
     `varMobilityCos` (`M(ρ) = (2 + ρ^2)⁻¹`) on `[0, π]^2 × [0, 1]`, yielding uniform constants
     `C₁, C₂, C ≥ 0` across all temporal partitions `(N, pt)` as well as an explicit trajectory on a
     strictly non-uniform 3-step partition and adaptive time-step bounds.

## Source correspondence

- `CN-AC-older-version.tex` (`arXiv:2310.19663v1`):
  - Section 3.2, Theorem 3.4, Equations (3.38)–(3.45): discrete energy stability
    $E_h(\Phi^{n+1}) - E_h(\Phi^n) \le C \tau_{n+1}(h^4 + \tau^2)$ and
    $E_h(\Phi^{n+1}) \le E_h(\Phi^0) + C T(h^4 + \tau^2)$ under $S_2 \ge L^2 / 8$.
  - Section 4.1–4.2: non-uniform temporal mesh experiments and energy-variation adaptive stepping.

## Formalization Notes

See `README.md#formalization-notes` (`arXiv:2310.19663v1`): Item 1 (`HasSection3Regularity`
mixed regularity $\partial_t^2 \Delta \phi \in L^\infty$) and Item 2 (dependence of $C$ on the
stabilization parameter $S_2$).
-/

@[expose] public section

namespace Papers.arxiv_2310_19663

open scoped BigOperators Matrix Topology Interval

/-! ### 1. Local Lipschitz and Partition Helpers -/

private lemma exists_lipschitz_on_Icc_of_contDiffOn {mob : ℝ → ℝ}
    (hmob_diff : ContDiffOn ℝ 1 mob (Set.Icc (-1 : ℝ) 1)) :
    ∃ M₁ : ℝ, 0 ≤ M₁ ∧
      ∀ a ∈ Set.Icc (-1 : ℝ) 1, ∀ b ∈ Set.Icc (-1 : ℝ) 1, |mob a - mob b| ≤ M₁ * |a - b| := by
  have hcont_d := hmob_diff.continuousOn_derivWithin (uniqueDiffOn_Icc (by norm_num)) le_rfl
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.bddAbove_image hcont_d.abs
  refine ⟨max M₀ 0, le_max_right M₀ 0, fun a ha b hb ↦ ?_⟩
  have hbd : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      ‖derivWithin mob (Set.Icc (-1 : ℝ) 1) x‖ ≤ max M₀ 0 := fun x hx ↦ by
    rw [Real.norm_eq_abs]; exact le_trans (hM₀ (Set.mem_image_of_mem _ hx)) (le_max_left M₀ 0)
  simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx ↦ (hmob_diff.differentiableOn one_ne_zero x hx).hasDerivWithinAt)
    hbd (convex_Icc (-1 : ℝ) 1) hb ha

private lemma step_le_terminal {T : ℝ} {N : ℕ} (pt : TimePartition T N) (n : Fin N) :
    pt.step n ≤ T :=
  (Finset.single_le_sum (fun k _ ↦ (pt.step_pos k).le) (Finset.mem_univ n)).trans_eq
    pt.sum_steps_eq

private lemma nonneg_of_box_bound {LΩ T : ℝ} (hLΩ : 0 < LΩ) (hT : 0 < T)
    {g : ℝ → ℝ → ℝ → ℝ} {B : ℝ}
    (hB : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc 0 T, |g x y t| ≤ B) :
    0 ≤ B :=
  le_trans (abs_nonneg _)
    (hB 0 (Set.left_mem_Icc.2 hLΩ.le) 0 (Set.left_mem_Icc.2 hLΩ.le) 0 (Set.left_mem_Icc.2 hT.le))

/-! ### 2. Discrete Free-Energy Stability -/

private lemma cellInner_neg_laplacian_avg_sub_eq
    (M : ℕ) (h : ℝ) (V U : Fin M × Fin M → ℝ) :
    -NumericalAnalysis.cellInner M h
        (NumericalAnalysis.neumannLaplacian2DApply M h ((1 / 2 : ℝ) • (V + U))) (V - U) =
      (1 / 2 : ℝ) * (NumericalAnalysis.gradNormSq M h V - NumericalAnalysis.gradNormSq M h U) := by
  rw [NumericalAnalysis.neumannLaplacian2DApply_smul,
    NumericalAnalysis.neumannLaplacian2DApply_add, NumericalAnalysis.cellInner_smul_left,
    NumericalAnalysis.cellInner_add_left, NumericalAnalysis.cellInner_sub_right,
    NumericalAnalysis.cellInner_sub_right,
    NumericalAnalysis.cellInner_neumannLaplacian2DApply_self M h V,
    NumericalAnalysis.cellInner_neumannLaplacian2DApply_self M h U,
    NumericalAnalysis.cellInner_neumannLaplacian2DApply_comm M h U V,
    NumericalAnalysis.cellInner_comm M h U (NumericalAnalysis.neumannLaplacian2DApply M h V)]
  ring

private lemma energy_step_inequality_pointwise
    (v u w : ℝ) {m M₀ L S₁ S₂ τ : ℝ}
    (hv : v ∈ Set.Icc (-1 : ℝ) 1) (hw : w ∈ Set.Icc (-1 : ℝ) 1)
    (hM₀ : 0 < M₀) (hm_low : M₀ ≤ m) (hm_high : m ≤ L)
    (hS₁ : 0 ≤ S₁) (hτ : 0 < τ) (hS₂ : L ^ 2 / 8 ≤ S₂) :
    (doubleWellDeriv v - doubleWellDeriv w) * (v - u) -
        (1 / τ + S₂ * τ) * ((v - u) ^ 2 / m) -
        S₁ * (((v + u) / 2 - w) * (v - u) / m) + (1 / 2 : ℝ) * (v - u) ^ 2 ≤
      4 * τ * L * (v - w) ^ 2 +
        (S₁ ^ 2 * L * τ / M₀ ^ 2) * ((v + u) / 2 - w) ^ 2 := by
  have hm_pos : 0 < m := lt_of_lt_of_le hM₀ hm_low
  have hL_pos : 0 < L := lt_of_lt_of_le hm_pos hm_high
  set d := v - u; set a := v - w; set b := (v + u) / 2 - w
  have hF' : (doubleWellDeriv v - doubleWellDeriv w) * d ≤ 2 * |a| * |d| := by
    calc (doubleWellDeriv v - doubleWellDeriv w) * d
        ≤ |doubleWellDeriv v - doubleWellDeriv w| * |d| := by
          rw [← abs_mul]; exact le_abs_self _
      _ ≤ (2 * |a|) * |d| :=
          mul_le_mul_of_nonneg_right (abs_doubleWellDeriv_sub_le hv hw) (abs_nonneg d)
      _ = 2 * |a| * |d| := by ring
  have hy1 : 2 * |a| * |d| ≤ 4 * τ * L * a ^ 2 + d ^ 2 / (4 * τ * L) := by
    have hsq : 0 ≤ (4 * τ * L * |a| - |d|) ^ 2 / (4 * τ * L) := by positivity
    have hid : 4 * τ * L * a ^ 2 + d ^ 2 / (4 * τ * L) - 2 * |a| * |d| =
        (4 * τ * L * |a| - |d|) ^ 2 / (4 * τ * L) := by
      rw [← sq_abs a, ← sq_abs d]; field_simp; ring
    linarith
  have hm1 : -(1 / τ + S₂ * τ) * (d ^ 2 / m) ≤ -(1 / τ + S₂ * τ) * (d ^ 2 / L) := by
    have hS₂_nn : 0 ≤ S₂ := le_trans (by positivity : 0 ≤ L ^ 2 / 8) hS₂
    have hcoef : 0 < 1 / τ + S₂ * τ := by positivity
    nlinarith [div_le_div_of_nonneg_left (sq_nonneg d) hm_pos hm_high]
  have hm2 : -S₁ * (b * d / m) ≤ (S₁ / M₀) * |b| * |d| := by
    have hbd : -(b * d) ≤ |b| * |d| := by rw [← abs_mul b d]; exact neg_le_abs _
    calc -S₁ * (b * d / m) = S₁ * (-(b * d) / m) := by ring
      _ ≤ S₁ * (|b| * |d| / m) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hbd hm_pos.le) hS₁
      _ ≤ S₁ * (|b| * |d| / M₀) := mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg b) (abs_nonneg d)) hM₀ hm_low) hS₁
      _ = (S₁ / M₀) * |b| * |d| := by ring
  have hy2 : (S₁ / M₀) * |b| * |d| ≤
      (S₁ ^ 2 * L * τ / M₀ ^ 2) * b ^ 2 + d ^ 2 / (4 * τ * L) := by
    have hsq : 0 ≤ (2 * (S₁ * L * τ / M₀) * |b| - |d|) ^ 2 / (4 * τ * L) := by positivity
    have hid : (S₁ ^ 2 * L * τ / M₀ ^ 2) * b ^ 2 + d ^ 2 / (4 * τ * L) -
        (S₁ / M₀) * |b| * |d| =
        (2 * (S₁ * L * τ / M₀) * |b| - |d|) ^ 2 / (4 * τ * L) := by
      rw [← sq_abs b, ← sq_abs d]; field_simp; ring
    linarith
  have hd_nonpos :
      d ^ 2 / (4 * τ * L) - (1 / τ + S₂ * τ) * (d ^ 2 / L) +
        d ^ 2 / (4 * τ * L) + (1 / 2 : ℝ) * d ^ 2 ≤ 0 := by
    have hquad : 0 ≤ 1 / (2 * τ) + S₂ * τ - L / 2 := by
      have hsq : 0 ≤ (2 - L * τ) ^ 2 / (8 * τ) := by positivity
      have hid : 1 / (2 * τ) + (L ^ 2 / 8) * τ - L / 2 = (2 - L * τ) ^ 2 / (8 * τ) := by
        field_simp; ring
      nlinarith
    rw [show d ^ 2 / (4 * τ * L) - (1 / τ + S₂ * τ) * (d ^ 2 / L) +
        d ^ 2 / (4 * τ * L) + (1 / 2 : ℝ) * d ^ 2 =
        -(1 / (2 * τ) + S₂ * τ - L / 2) * (d ^ 2 / L) from by field_simp; ring]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hquad) (div_nonneg (sq_nonneg d) hL_pos.le)
  linarith

private lemma discreteFreeEnergy_sub_le_of_cnStep
    {M : ℕ} {h ε : ℝ} {mob : ℝ → ℝ} {M₀ L S₁ S₂ τ : ℝ}
    (hM₀ : 0 < M₀) (hS₁ : 0 ≤ S₁) (hτ : 0 < τ) (hS₂ : L ^ 2 / 8 ≤ S₂)
    (hmob_low : ∀ ρ ∈ Set.Icc (-1 : ℝ) 1, M₀ ≤ mob ρ)
    (hmob_high : ∀ ρ ∈ Set.Icc (-1 : ℝ) 1, mob ρ ≤ L)
    {U W V : Fin M × Fin M → ℝ}
    (hW_mbp : NumericalAnalysis.gridLinftyNorm W ≤ 1)
    (hV_mbp : NumericalAnalysis.gridLinftyNorm V ≤ 1)
    (hstep2 : ∀ p : Fin M × Fin M,
      (V p - U p) / τ -
        ε ^ 2 * mob (W p) *
          NumericalAnalysis.neumannLaplacian2DApply M h ((1 / 2 : ℝ) • (V + U)) p +
        allenCahnReaction mob (W p) +
        S₁ * ((V p + U p) / 2 - W p) +
        S₂ * τ * (V p - U p) = 0) :
    discreteFreeEnergy M h ε V - discreteFreeEnergy M h ε U ≤
      4 * τ * L * NumericalAnalysis.cellNormSq M h (V - W) +
        (S₁ ^ 2 * L * τ / M₀ ^ 2) *
          NumericalAnalysis.cellNormSq M h ((1 / 2 : ℝ) • (V + U) - W) := by
  have hW_mem : ∀ p, W p ∈ Set.Icc (-1 : ℝ) 1 := fun p ↦
    abs_le.1 ((NumericalAnalysis.abs_apply_le_gridLinftyNorm W p).trans hW_mbp)
  have hV_mem : ∀ p, V p ∈ Set.Icc (-1 : ℝ) 1 := fun p ↦
    abs_le.1 ((NumericalAnalysis.abs_apply_le_gridLinftyNorm V p).trans hV_mbp)
  have hpde_div : ∀ p : Fin M × Fin M,
      (1 / τ + S₂ * τ) * ((V p - U p) / mob (W p)) -
        ε ^ 2 * NumericalAnalysis.neumannLaplacian2DApply M h ((1 / 2 : ℝ) • (V + U)) p +
        doubleWellDeriv (W p) + S₁ * (((V p + U p) / 2 - W p) / mob (W p)) = 0 := by
    intro p; have hm_pos := lt_of_lt_of_le hM₀ (hmob_low (W p) (hW_mem p))
    have hp := hstep2 p; rw [allenCahnReaction_def] at hp
    rw [show (1 / τ + S₂ * τ) * ((V p - U p) / mob (W p)) -
        ε ^ 2 * NumericalAnalysis.neumannLaplacian2DApply M h ((1 / 2 : ℝ) • (V + U)) p +
        doubleWellDeriv (W p) + S₁ * (((V p + U p) / 2 - W p) / mob (W p)) =
        ((V p - U p) / τ - ε ^ 2 * mob (W p) *
            NumericalAnalysis.neumannLaplacian2DApply M h ((1 / 2 : ℝ) • (V + U)) p +
          mob (W p) * doubleWellDeriv (W p) + S₁ * ((V p + U p) / 2 - W p) +
          S₂ * τ * (V p - U p)) / mob (W p) from by field_simp; ring, hp, zero_div]
  have hinner_zero :
      -ε ^ 2 * NumericalAnalysis.cellInner M h
          (NumericalAnalysis.neumannLaplacian2DApply M h ((1 / 2 : ℝ) • (V + U))) (V - U) +
        NumericalAnalysis.cellInner M h (fun p ↦ doubleWellDeriv (W p)) (V - U) =
      -(1 / τ + S₂ * τ) * (h ^ 2 * ∑ p : Fin M × Fin M, (V p - U p) ^ 2 / mob (W p)) -
        S₁ * (h ^ 2 * ∑ p : Fin M × Fin M,
          ((V p + U p) / 2 - W p) * (V p - U p) / mob (W p)) := by
    have hsum0 : h ^ 2 * ∑ p : Fin M × Fin M,
        ((1 / τ + S₂ * τ) * ((V p - U p) / mob (W p)) -
          ε ^ 2 * NumericalAnalysis.neumannLaplacian2DApply M h ((1 / 2 : ℝ) • (V + U)) p +
          doubleWellDeriv (W p) +
          S₁ * (((V p + U p) / 2 - W p) / mob (W p))) * (V p - U p) = 0 :=
      mul_eq_zero_of_right _ (Finset.sum_eq_zero fun p _ ↦ by rw [hpde_div p, zero_mul])
    have hsplit : h ^ 2 * ∑ p : Fin M × Fin M,
        ((1 / τ + S₂ * τ) * ((V p - U p) / mob (W p)) -
          ε ^ 2 * NumericalAnalysis.neumannLaplacian2DApply M h ((1 / 2 : ℝ) • (V + U)) p +
          doubleWellDeriv (W p) +
          S₁ * (((V p + U p) / 2 - W p) / mob (W p))) * (V p - U p) =
        (1 / τ + S₂ * τ) * (h ^ 2 * ∑ p : Fin M × Fin M, (V p - U p) ^ 2 / mob (W p)) +
          (-ε ^ 2 * NumericalAnalysis.cellInner M h
            (NumericalAnalysis.neumannLaplacian2DApply M h ((1 / 2 : ℝ) • (V + U))) (V - U) +
            NumericalAnalysis.cellInner M h (fun p ↦ doubleWellDeriv (W p)) (V - U)) +
          S₁ * (h ^ 2 * ∑ p : Fin M × Fin M,
            ((V p + U p) / 2 - W p) * (V p - U p) / mob (W p)) := by
      rw [NumericalAnalysis.cellInner_apply, NumericalAnalysis.cellInner_apply]
      simp only [Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ ↦ by ring
    linarith
  have hgrad_part :
      (ε ^ 2 / 2) * (NumericalAnalysis.gradNormSq M h V - NumericalAnalysis.gradNormSq M h U) =
      -ε ^ 2 * NumericalAnalysis.cellInner M h
        (NumericalAnalysis.neumannLaplacian2DApply M h ((1 / 2 : ℝ) • (V + U))) (V - U) := by
    calc (ε ^ 2 / 2) * (NumericalAnalysis.gradNormSq M h V - NumericalAnalysis.gradNormSq M h U)
        = ε ^ 2 * ((1 / 2 : ℝ) *
            (NumericalAnalysis.gradNormSq M h V - NumericalAnalysis.gradNormSq M h U)) := by ring
      _ = -ε ^ 2 * NumericalAnalysis.cellInner M h
            (NumericalAnalysis.neumannLaplacian2DApply M h ((1 / 2 : ℝ) • (V + U))) (V - U) := by
          rw [← cellInner_neg_laplacian_avg_sub_eq M h V U]; ring
  have hwell_part :
      h ^ 2 * ∑ p : Fin M × Fin M, doubleWell (V p) -
        h ^ 2 * ∑ p : Fin M × Fin M, doubleWell (U p) ≤
      NumericalAnalysis.cellInner M h (fun p ↦ doubleWellDeriv (V p)) (V - U) +
        (1 / 2 : ℝ) * (h ^ 2 * ∑ p : Fin M × Fin M, (V p - U p) ^ 2) := by
    have hsum_le := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) fun p _ ↦
      show doubleWell (V p) - doubleWell (U p) ≤
        doubleWellDeriv (V p) * (V p - U p) + (1 / 2 : ℝ) * (V p - U p) ^ 2 from by
        linarith [doubleWell_sub_le_mul_sub (V p) (U p)]) (sq_nonneg h)
    rw [Finset.sum_sub_distrib, mul_sub] at hsum_le
    rw [NumericalAnalysis.cellInner_apply]; simp only [Pi.sub_apply]
    have hrhs : h ^ 2 * ∑ p : Fin M × Fin M,
          (doubleWellDeriv (V p) * (V p - U p) + (1 / 2 : ℝ) * (V p - U p) ^ 2) =
        h ^ 2 * ∑ p : Fin M × Fin M, doubleWellDeriv (V p) * (V p - U p) +
          (1 / 2 : ℝ) * (h ^ 2 * ∑ p : Fin M × Fin M, (V p - U p) ^ 2) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    linarith
  have hcomb_sum : discreteFreeEnergy M h ε V - discreteFreeEnergy M h ε U ≤
      h ^ 2 * ∑ p : Fin M × Fin M,
        ((doubleWellDeriv (V p) - doubleWellDeriv (W p)) * (V p - U p) -
          (1 / τ + S₂ * τ) * ((V p - U p) ^ 2 / mob (W p)) -
          S₁ * (((V p + U p) / 2 - W p) * (V p - U p) / mob (W p)) +
          (1 / 2 : ℝ) * (V p - U p) ^ 2) := by
    rw [discreteFreeEnergy_apply, discreteFreeEnergy_apply]
    have hF'_diff : NumericalAnalysis.cellInner M h (fun p ↦ doubleWellDeriv (V p)) (V - U) -
        NumericalAnalysis.cellInner M h (fun p ↦ doubleWellDeriv (W p)) (V - U) =
        h ^ 2 * ∑ p : Fin M × Fin M,
          (doubleWellDeriv (V p) - doubleWellDeriv (W p)) * (V p - U p) := by
      rw [NumericalAnalysis.cellInner_apply, NumericalAnalysis.cellInner_apply,
        ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; exact Finset.sum_congr rfl fun p _ ↦ by simp only [Pi.sub_apply]; ring
    have hrhs_eq : h ^ 2 * ∑ p : Fin M × Fin M,
        ((doubleWellDeriv (V p) - doubleWellDeriv (W p)) * (V p - U p) -
          (1 / τ + S₂ * τ) * ((V p - U p) ^ 2 / mob (W p)) -
          S₁ * (((V p + U p) / 2 - W p) * (V p - U p) / mob (W p)) +
          (1 / 2 : ℝ) * (V p - U p) ^ 2) =
        (NumericalAnalysis.cellInner M h (fun p ↦ doubleWellDeriv (V p)) (V - U) -
          NumericalAnalysis.cellInner M h (fun p ↦ doubleWellDeriv (W p)) (V - U)) -
          (1 / τ + S₂ * τ) * (h ^ 2 * ∑ p : Fin M × Fin M, (V p - U p) ^ 2 / mob (W p)) -
          S₁ * (h ^ 2 * ∑ p : Fin M × Fin M,
            ((V p + U p) / 2 - W p) * (V p - U p) / mob (W p)) +
          (1 / 2 : ℝ) * (h ^ 2 * ∑ p : Fin M × Fin M, (V p - U p) ^ 2) := by
      rw [hF'_diff]; simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      ring
    linarith
  have hsum_le := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) fun p _ ↦
    energy_step_inequality_pointwise (V p) (U p) (W p) (hV_mem p) (hW_mem p) hM₀
      (hmob_low (W p) (hW_mem p)) (hmob_high (W p) (hW_mem p)) hS₁ hτ hS₂) (sq_nonneg h)
  have hrhs_norm : h ^ 2 * ∑ p : Fin M × Fin M,
      (4 * τ * L * (V p - W p) ^ 2 +
        (S₁ ^ 2 * L * τ / M₀ ^ 2) * ((V p + U p) / 2 - W p) ^ 2) =
      4 * τ * L * NumericalAnalysis.cellNormSq M h (V - W) +
        (S₁ ^ 2 * L * τ / M₀ ^ 2) *
          NumericalAnalysis.cellNormSq M h ((1 / 2 : ℝ) • (V + U) - W) := by
    rw [NumericalAnalysis.cellNormSq_apply, NumericalAnalysis.cellNormSq_apply,
      show (∑ p : Fin M × Fin M, ((1 / 2 : ℝ) • (V + U) - W) p ^ 2) =
        ∑ p : Fin M × Fin M, ((V p + U p) / 2 - W p) ^ 2 from
        Finset.sum_congr rfl fun p _ ↦ by
          simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring]
    simp only [Pi.sub_apply, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  linarith

private lemma cellNormSq_bound_of_linfty_bound {M : ℕ} (hM : 0 < M) {LΩ E₁ E₂ Mt1 T τmax : ℝ}
    (hτ_nn : 0 ≤ τmax) (hτT : τmax ≤ T) {U : Fin M × Fin M → ℝ}
    (hU : NumericalAnalysis.gridLinftyNorm U ≤
      (E₁ + E₂) * (τmax ^ 2 + (LΩ / (M : ℝ)) ^ 2) + (Mt1 / 2) * τmax) :
    NumericalAnalysis.cellNormSq M (LΩ / (M : ℝ)) U ≤
      LΩ ^ 2 * (4 * (E₁ + E₂) ^ 2 * max 1 (T ^ 2) + Mt1 ^ 2 / 2) *
        ((LΩ / (M : ℝ)) ^ 4 + τmax ^ 2) := by
  set h : ℝ := LΩ / (M : ℝ)
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have harea : ((M : ℝ) * h) ^ 2 = LΩ ^ 2 := by dsimp only [h]; field_simp
  have h1 := pow_le_pow_left₀ (NumericalAnalysis.gridLinftyNorm_nonneg U) hU 2
  have h2 : ((E₁ + E₂) * (τmax ^ 2 + h ^ 2) + (Mt1 / 2) * τmax) ^ 2 ≤
      2 * ((E₁ + E₂) * (τmax ^ 2 + h ^ 2)) ^ 2 + 2 * ((Mt1 / 2) * τmax) ^ 2 := by
    linarith [sq_nonneg ((E₁ + E₂) * (τmax ^ 2 + h ^ 2) - (Mt1 / 2) * τmax)]
  have hm4 : τmax ^ 4 ≤ T ^ 2 * τmax ^ 2 :=
    calc τmax ^ 4 = τmax ^ 2 * τmax ^ 2 := by ring
      _ ≤ T ^ 2 * τmax ^ 2 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hτ_nn hτT 2) (sq_nonneg _)
  have hpoly : (τmax ^ 2 + h ^ 2) ^ 2 ≤ 2 * max 1 (T ^ 2) * (h ^ 4 + τmax ^ 2) := by
    have hs : (τmax ^ 2 + h ^ 2) ^ 2 ≤ 2 * (τmax ^ 4 + h ^ 4) := by
      linarith [sq_nonneg (τmax ^ 2 - h ^ 2)]
    have hm1 : τmax ^ 4 + h ^ 4 ≤ max 1 (T ^ 2) * (h ^ 4 + τmax ^ 2) := by
      calc τmax ^ 4 + h ^ 4 ≤ T ^ 2 * τmax ^ 2 + 1 * h ^ 4 := by linarith
        _ ≤ max 1 (T ^ 2) * τmax ^ 2 + max 1 (T ^ 2) * h ^ 4 :=
            add_le_add (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
        _ = max 1 (T ^ 2) * (h ^ 4 + τmax ^ 2) := by ring
    linarith
  have hA : 2 * ((E₁ + E₂) * (τmax ^ 2 + h ^ 2)) ^ 2 ≤
      4 * (E₁ + E₂) ^ 2 * max 1 (T ^ 2) * (h ^ 4 + τmax ^ 2) := by
    calc 2 * ((E₁ + E₂) * (τmax ^ 2 + h ^ 2)) ^ 2
        = 2 * (E₁ + E₂) ^ 2 * (τmax ^ 2 + h ^ 2) ^ 2 := by ring
      _ ≤ 2 * (E₁ + E₂) ^ 2 * (2 * max 1 (T ^ 2) * (h ^ 4 + τmax ^ 2)) :=
          mul_le_mul_of_nonneg_left hpoly (by positivity)
      _ = 4 * (E₁ + E₂) ^ 2 * max 1 (T ^ 2) * (h ^ 4 + τmax ^ 2) := by ring
  have hB : 2 * ((Mt1 / 2) * τmax) ^ 2 ≤ (Mt1 ^ 2 / 2) * (h ^ 4 + τmax ^ 2) := by
    calc 2 * ((Mt1 / 2) * τmax) ^ 2 = (Mt1 ^ 2 / 2) * τmax ^ 2 := by ring
      _ ≤ (Mt1 ^ 2 / 2) * (h ^ 4 + τmax ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith [show 0 ≤ h ^ 4 by positivity]) (by positivity)
  have hlinf_sq : NumericalAnalysis.gridLinftyNorm U ^ 2 ≤
      (4 * (E₁ + E₂) ^ 2 * max 1 (T ^ 2) + Mt1 ^ 2 / 2) * (h ^ 4 + τmax ^ 2) := by linarith
  calc NumericalAnalysis.cellNormSq M h U
      ≤ ((M : ℝ) * h) ^ 2 * NumericalAnalysis.gridLinftyNorm U ^ 2 :=
        NumericalAnalysis.cellNormSq_le_area_mul_gridLinftyNorm_sq M h U
    _ = LΩ ^ 2 * NumericalAnalysis.gridLinftyNorm U ^ 2 := by rw [harea]
    _ ≤ LΩ ^ 2 * ((4 * (E₁ + E₂) ^ 2 * max 1 (T ^ 2) + Mt1 ^ 2 / 2) * (h ^ 4 + τmax ^ 2)) :=
        mul_le_mul_of_nonneg_left hlinf_sq (sq_nonneg LΩ)
    _ = LΩ ^ 2 * (4 * (E₁ + E₂) ^ 2 * max 1 (T ^ 2) + Mt1 ^ 2 / 2) * (h ^ 4 + τmax ^ 2) := by ring

private lemma generalMobility_energy_step_bound
    {LΩ T ε : ℝ} {M N : ℕ} (hM : 0 < M) (pt : TimePartition T N)
    {mob : ℝ → ℝ} {M₀ S₁ S₂ L Mt1 E_full E_half : ℝ}
    (hM₀ : 0 < M₀) (hS₁_nn : 0 ≤ S₁) (hS₂_energy : L ^ 2 / 8 ≤ S₂)
    (hmob_pos : ∀ ρ ∈ Set.Icc (-1 : ℝ) 1, M₀ ≤ mob ρ)
    (hL : ∀ ρ ∈ Set.Icc (-1 : ℝ) 1, mob ρ ≤ L)
    {φ : ℝ × ℝ × ℝ → ℝ} (hφ : IsAllenCahnSolution LΩ T ε mob φ)
    (hMt1 : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc 0 T,
      |derivWithin (fun s ↦ φ (x, y, s)) (Set.Icc 0 T) t| ≤ Mt1)
    {Φ Φhalf : ℕ → Fin M × Fin M → ℝ}
    (hΦ_mbp : ∀ n ≤ N, NumericalAnalysis.gridLinftyNorm (Φ n) ≤ 1)
    (hΦhalf_mbp : ∀ n : Fin N, NumericalAnalysis.gridLinftyNorm (Φhalf n) ≤ 1)
    (htraj : IsCNTrajectory LΩ T ε M mob S₁ S₂ pt Φ Φhalf)
    (he_full : ∀ (n : ℕ) (hn : n ≤ N), NumericalAnalysis.gridLinftyNorm
      (Φ n - exactGrid M (LΩ / (M : ℝ)) φ (pt.nodes ⟨n, Nat.lt_succ_of_le hn⟩)) ≤
        E_full * (pt.maxStep ^ 2 + (LΩ / (M : ℝ)) ^ 2))
    (he_half : ∀ k : Fin N, NumericalAnalysis.gridLinftyNorm
      (Φhalf k.1 - exactGrid M (LΩ / (M : ℝ)) φ (pt.midpoint k)) ≤
        E_half * (pt.maxStep ^ 2 + (LΩ / (M : ℝ)) ^ 2))
    (k : Fin N) :
    discreteFreeEnergy M (LΩ / (M : ℝ)) ε (Φ (k.1 + 1)) -
        discreteFreeEnergy M (LΩ / (M : ℝ)) ε (Φ k.1) ≤
      ((4 * L + S₁ ^ 2 * L / M₀ ^ 2) * LΩ ^ 2 *
        (4 * (E_full + E_half) ^ 2 * max 1 (T ^ 2) + Mt1 ^ 2 / 2)) *
        pt.step k * ((LΩ / (M : ℝ)) ^ 4 + pt.maxStep ^ 2) := by
  set h : ℝ := LΩ / (M : ℝ); have hMt1_nn := nonneg_of_box_bound hφ.LΩ_pos hφ.T_pos hMt1
  have hL_pos : 0 < L := lt_of_lt_of_le hM₀
    ((hmob_pos 0 ⟨by norm_num, by norm_num⟩).trans (hL 0 ⟨by norm_num, by norm_num⟩))
  set U : Fin M × Fin M → ℝ := Φ k.1; set W : Fin M × Fin M → ℝ := Φhalf k.1
  set V : Fin M × Fin M → ℝ := Φ (k.1 + 1)
  set Φ0 : Fin M × Fin M → ℝ := exactGrid M h φ (pt.nodes k.castSucc)
  set Φmid : Fin M × Fin M → ℝ := exactGrid M h φ (pt.midpoint k)
  set Φ1 : Fin M × Fin M → ℝ := exactGrid M h φ (pt.nodes k.succ)
  have he0_bd : NumericalAnalysis.gridLinftyNorm (U - Φ0) ≤
      E_full * (pt.maxStep ^ 2 + h ^ 2) := he_full k.1 (Nat.le_of_lt k.isLt)
  have he1_bd : NumericalAnalysis.gridLinftyNorm (V - Φ1) ≤
      E_full * (pt.maxStep ^ 2 + h ^ 2) := he_full (k.1 + 1) k.isLt
  have hehalf_bd : NumericalAnalysis.gridLinftyNorm (W - Φmid) ≤
      E_half * (pt.maxStep ^ 2 + h ^ 2) := he_half k
  have hex_vw : NumericalAnalysis.gridLinftyNorm (Φ1 - Φmid) ≤ (Mt1 / 2) * pt.maxStep := by
    rw [NumericalAnalysis.gridLinftyNorm_le_iff (mul_nonneg (by positivity) pt.maxStep_nonneg)]
    intro p
    have h1 := exactGrid_sub_abs_le hφ hMt1 M
      (pt.nodes_mem_Icc k.succ) (Set.Ioo_subset_Icc_self (pt.midpoint_mem_Ioo_terminal k)) p
    rw [show pt.nodes k.succ - pt.midpoint k = pt.step k / 2 from by
      rw [TimePartition.midpoint_def, TimePartition.step_def]; ring,
      abs_of_pos (half_pos (pt.step_pos k))] at h1
    calc |Φ1 p - Φmid p| ≤ Mt1 * (pt.step k / 2) := h1
      _ ≤ Mt1 * (pt.maxStep / 2) := mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (pt.step_le_maxStep k) (by norm_num)) hMt1_nn
      _ = (Mt1 / 2) * pt.maxStep := by ring
  have hex_avg : NumericalAnalysis.gridLinftyNorm ((1 / 2 : ℝ) • (Φ1 + Φ0) - Φmid) ≤
      (Mt1 / 2) * pt.maxStep := by
    rw [NumericalAnalysis.gridLinftyNorm_le_iff (mul_nonneg (by positivity) pt.maxStep_nonneg)]
    intro p
    rw [show ((1 / 2 : ℝ) • (Φ1 + Φ0) - Φmid) p = (Φ1 p + Φ0 p) / 2 - Φmid p from by
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring]
    calc |(Φ1 p + Φ0 p) / 2 - Φmid p| ≤ Mt1 * (pt.step k / 2) :=
          exactGrid_midpoint_avg_diff_le hφ hMt1 M pt k p
      _ ≤ Mt1 * (pt.maxStep / 2) := mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (pt.step_le_maxStep k) (by norm_num)) hMt1_nn
      _ = (Mt1 / 2) * pt.maxStep := by ring
  have hvw_linf : NumericalAnalysis.gridLinftyNorm (V - W) ≤
      (E_full + E_half) * (pt.maxStep ^ 2 + h ^ 2) + (Mt1 / 2) * pt.maxStep := by
    rw [show V - W = (V - Φ1) - (W - Φmid) + (Φ1 - Φmid) from by ext p; simp; ring]
    linarith [NumericalAnalysis.gridLinftyNorm_add_le ((V - Φ1) - (W - Φmid)) (Φ1 - Φmid),
      NumericalAnalysis.gridLinftyNorm_sub_le (V - Φ1) (W - Φmid)]
  have havg_linf : NumericalAnalysis.gridLinftyNorm ((1 / 2 : ℝ) • (V + U) - W) ≤
      (E_full + E_half) * (pt.maxStep ^ 2 + h ^ 2) + (Mt1 / 2) * pt.maxStep := by
    rw [show (1 / 2 : ℝ) • (V + U) - W =
        ((1 / 2 : ℝ) • (V - Φ1) + (1 / 2 : ℝ) • (U - Φ0)) - (W - Φmid) +
          ((1 / 2 : ℝ) • (Φ1 + Φ0) - Φmid) from by
      ext p; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring]
    have h3 := NumericalAnalysis.gridLinftyNorm_add_le
      ((1 / 2 : ℝ) • (V - Φ1)) ((1 / 2 : ℝ) • (U - Φ0))
    rw [NumericalAnalysis.gridLinftyNorm_smul, NumericalAnalysis.gridLinftyNorm_smul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h3
    linarith [NumericalAnalysis.gridLinftyNorm_add_le
      (((1 / 2 : ℝ) • (V - Φ1) + (1 / 2 : ℝ) • (U - Φ0)) - (W - Φmid))
      ((1 / 2 : ℝ) • (Φ1 + Φ0) - Φmid),
      NumericalAnalysis.gridLinftyNorm_sub_le
        ((1 / 2 : ℝ) • (V - Φ1) + (1 / 2 : ℝ) • (U - Φ0)) (W - Φmid)]
  have hm_le_T := pt.maxStep_le hφ.T_pos.le (step_le_terminal pt)
  have hnorm_vw := cellNormSq_bound_of_linfty_bound hM pt.maxStep_nonneg hm_le_T hvw_linf
  have hnorm_avg := cellNormSq_bound_of_linfty_bound hM pt.maxStep_nonneg hm_le_T havg_linf
  set K_vw := 4 * (E_full + E_half) ^ 2 * max 1 (T ^ 2) + Mt1 ^ 2 / 2
  have hK_vw_nn : 0 ≤ K_vw := by dsimp only [K_vw]; positivity
  have hsub := discreteFreeEnergy_sub_le_of_cnStep hM₀ hS₁_nn (pt.step_pos k) hS₂_energy
    hmob_pos hL (hΦhalf_mbp k) (hΦ_mbp (k.1 + 1) k.isLt) (htraj k).2
  have hτ_nn := (pt.step_pos k).le
  calc discreteFreeEnergy M h ε V - discreteFreeEnergy M h ε U
      ≤ 4 * pt.step k * L * NumericalAnalysis.cellNormSq M h (V - W) +
          (S₁ ^ 2 * L * pt.step k / M₀ ^ 2) *
            NumericalAnalysis.cellNormSq M h ((1 / 2 : ℝ) • (V + U) - W) := hsub
    _ ≤ 4 * pt.step k * L * (LΩ ^ 2 * K_vw * (h ^ 4 + pt.maxStep ^ 2)) +
          (S₁ ^ 2 * L * pt.step k / M₀ ^ 2) *
            (LΩ ^ 2 * K_vw * (h ^ 4 + pt.maxStep ^ 2)) :=
        add_le_add (mul_le_mul_of_nonneg_left hnorm_vw (by positivity))
          (mul_le_mul_of_nonneg_left hnorm_avg (by positivity))
    _ = ((4 * L + S₁ ^ 2 * L / M₀ ^ 2) * LΩ ^ 2 * K_vw) *
          pt.step k * (h ^ 4 + pt.maxStep ^ 2) := by ring

private lemma energy_telescoping_le {M N : ℕ} {h ε C T τmax : ℝ}
    (pt : TimePartition T N) (hC : 0 ≤ C) {Φ : ℕ → Fin M × Fin M → ℝ}
    (hstep_bd : ∀ k : Fin N,
      discreteFreeEnergy M h ε (Φ (k.1 + 1)) - discreteFreeEnergy M h ε (Φ k.1) ≤
        C * pt.step k * (h ^ 4 + τmax ^ 2))
    (n : Fin N) :
    discreteFreeEnergy M h ε (Φ (n.1 + 1)) ≤
      discreteFreeEnergy M h ε (Φ 0) + C * T * (h ^ 4 + τmax ^ 2) := by
  have hteles : discreteFreeEnergy M h ε (Φ (n.1 + 1)) - discreteFreeEnergy M h ε (Φ 0) =
      ∑ k ∈ Finset.range (n.1 + 1),
        (discreteFreeEnergy M h ε (Φ (k + 1)) - discreteFreeEnergy M h ε (Φ k)) :=
    (Finset.sum_range_sub (fun k ↦ discreteFreeEnergy M h ε (Φ k)) (n.1 + 1)).symm
  have hsum_le : (∑ k ∈ Finset.range (n.1 + 1),
        (discreteFreeEnergy M h ε (Φ (k + 1)) - discreteFreeEnergy M h ε (Φ k))) ≤
      ∑ k ∈ Finset.range (n.1 + 1),
        if hk : k < N then (C * (h ^ 4 + τmax ^ 2)) * pt.step ⟨k, hk⟩ else 0 := by
    refine Finset.sum_le_sum fun k hk_mem ↦ ?_
    have hk_lt := Nat.lt_of_lt_of_le (Finset.mem_range.1 hk_mem) n.isLt
    rw [dite_eq_left hk_lt]
    linarith [hstep_bd ⟨k, hk_lt⟩, show C * pt.step ⟨k, hk_lt⟩ * (h ^ 4 + τmax ^ 2) =
      C * (h ^ 4 + τmax ^ 2) * pt.step ⟨k, hk_lt⟩ by ring]
  have hprod_le := sum_step_mul_le pt (mul_nonneg hC (by positivity : 0 ≤ h ^ 4 + τmax ^ 2)) n.isLt
  linarith [show C * (h ^ 4 + τmax ^ 2) * T = C * T * (h ^ 4 + τmax ^ 2) by ring]

/-- Discrete free-energy stability for the linear doubly stabilized Crank–Nicolson scheme with
general $C^1(\mathbb{R})$ mobility under `0 < M₀ ≤ M(ρ) ≤ L` and `L^2 / 8 ≤ S₂`, with a fixed-`S₂`
constant `C ≥ 0` uniform across all temporal partitions `pt` and spatial meshes `M` satisfying
`(S₁ / 4 + L * ε^2 / (LΩ / M)^2)^2 ≤ S₂`. -/
theorem generalMobility_energy_stability
    {LΩ T ε : ℝ} {mob : ℝ → ℝ} {M₀ S₁ S₂ L : ℝ} {φ : ℝ × ℝ × ℝ → ℝ}
    (hM₀ : 0 < M₀)
    (hmob_diff : ContDiff ℝ 1 mob)
    (hmob_pos : ∀ ρ ∈ Set.Icc (-1 : ℝ) 1, M₀ ≤ mob ρ)
    (hL : ∀ ρ ∈ Set.Icc (-1 : ℝ) 1, mob ρ ≤ L)
    (hS₁ : ∀ ρ ∈ Set.Icc (-1 : ℝ) 1,
      derivWithin mob (Set.Icc (-1 : ℝ) 1) ρ * doubleWellDeriv ρ +
        mob ρ * doubleWellSecondDeriv ρ ≤ S₁)
    (hS₂_energy : L ^ 2 / 8 ≤ S₂)
    (hφ : IsAllenCahnSolution LΩ T ε mob φ)
    (hreg : HasSection3Regularity LΩ T φ)
    (hinit_mbp : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, |φ (x, y, 0)| ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {M N : ℕ}, 0 < M → ∀ (pt : TimePartition T N),
        (S₁ / 4 + L * ε ^ 2 / (LΩ / (M : ℝ)) ^ 2) ^ 2 ≤ S₂ →
        ∀ {Φ Φhalf : ℕ → Fin M × Fin M → ℝ},
          Φ 0 = exactGrid M (LΩ / (M : ℝ)) φ 0 →
          IsCNTrajectory LΩ T ε M mob S₁ S₂ pt Φ Φhalf →
          ∀ n : Fin N,
            let h : ℝ := LΩ / (M : ℝ)
            discreteFreeEnergy M h ε (Φ (n.1 + 1)) - discreteFreeEnergy M h ε (Φ n.1) ≤
              C * pt.step n * (h ^ 4 + pt.maxStep ^ 2) ∧
            discreteFreeEnergy M h ε (Φ (n.1 + 1)) ≤
              discreteFreeEnergy M h ε (Φ 0) + C * T * (h ^ 4 + pt.maxStep ^ 2) := by
  have hmob_on : ContDiffOn ℝ 1 mob (Set.Icc (-1 : ℝ) 1) := hmob_diff.contDiffOn
  have hmob_strict : ∀ ρ ∈ Set.Icc (-1 : ℝ) 1, 0 < mob ρ :=
    fun ρ hρ ↦ lt_of_lt_of_le hM₀ (hmob_pos ρ hρ)
  have hmbp : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc 0 T, |φ (x, y, t)| ≤ 1 :=
    hφ.abs_le_one_of_init hmob_diff.continuous.continuousAt hmob_diff.continuous.continuousAt
      (hmob_strict 1 ⟨by norm_num, le_rfl⟩) (hmob_strict (-1) ⟨le_rfl, by norm_num⟩) hinit_mbp
  obtain ⟨hS₁_nn, _⟩ := abs_stabilizer_sub_allenCahnReaction_le hmob_on hS₁
  obtain ⟨M₁, hM₁_nn, hM₁⟩ := exists_lipschitz_on_Icc_of_contDiffOn hmob_on
  obtain ⟨Mt1, Mt2, _Mt3, Mx2, My2, Mx4, My4, _Mt2Lap,
    hMt1_nn, hMt2_nn, _hMt3_nn, hMx2_nn, hMy2_nn, hMx4_nn, _hMy4_nn, _hMt2Lap_nn, hbounds⟩ :=
    hφ.exists_derivative_bounds hreg
  obtain ⟨C₁, C₂, hC₁_nn, hC₂_nn, hLinf_le⟩ :=
    generalMobility_Linfty_error_estimate_le hmob_diff hmob_strict hL hS₁ hφ hreg hinit_mbp
  have hL_pos : 0 < L := lt_of_lt_of_le hM₀
    ((hmob_pos 0 ⟨by norm_num, by norm_num⟩).trans (hL 0 ⟨by norm_num, by norm_num⟩))
  have hT_nn := hφ.T_pos.le; have hM4_nn := le_trans hMx4_nn (le_max_left Mx4 My4)
  let E_full := C₁ * Real.exp (C₂ * T); let C₃ := 2 * ε ^ 2 * (Mx2 + My2) + 1
  let C₅ := S₁ + 2 * L + M₁ * C₃; let C₇ := 1 + C₅ * T / 2
  let C₈ := C₅ * Mt1 / 4 + Mt2 / 8; let K_half := L * ε ^ 2 * (max Mx4 My4 / 12) * T
  let E_half := C₇ * E_full + max C₈ K_half
  let C := (4 * L + S₁ ^ 2 * L / M₀ ^ 2) * LΩ ^ 2 *
    (4 * (E_full + E_half) ^ 2 * max 1 (T ^ 2) + Mt1 ^ 2 / 2)
  have hE_full_nn : 0 ≤ E_full := mul_nonneg hC₁_nn (Real.exp_pos _).le
  have hC₃_nn : 0 ≤ C₃ := by dsimp only [C₃]; positivity
  have hC₅_nn : 0 ≤ C₅ := by dsimp only [C₅]; positivity
  have hC₇_nn : 0 ≤ C₇ := by dsimp only [C₇]; positivity
  have hC₈_nn : 0 ≤ C₈ := by dsimp only [C₈]; positivity
  have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C, hC_nn, ?_⟩
  intro M N hM pt hS₂ Φ Φhalf hinit htraj
  set h : ℝ := LΩ / (M : ℝ)
  have hΦ0_mbp : NumericalAnalysis.gridLinftyNorm (Φ 0) ≤ 1 := by
    rw [hinit]; exact gridLinftyNorm_exactGrid_le_one hφ.LΩ_pos hinit_mbp M
  obtain ⟨hΦ_mbp, hΦhalf_mbp⟩ := cn_mbp_unconditional pt hφ.LΩ_pos hM
    hmob_on (fun ρ hρ ↦ (hmob_strict ρ hρ).le) hS₁ hL hS₂ hΦ0_mbp htraj
  have he_half : ∀ k : Fin N, NumericalAnalysis.gridLinftyNorm
      (Φhalf k.1 - exactGrid M h φ (pt.midpoint k)) ≤ E_half * (pt.maxStep ^ 2 + h ^ 2) := by
    intro k
    have hraw := halfStep_error_linfty_le hM pt hS₁_nn hmob_on hmob_strict hL hM₁ hφ hreg hmbp
      (fun x hx y hy t ht ↦ (hbounds x hx y hy t ht).1)
      (fun x hx y hy t ht ↦ (hbounds x hx y hy t ht).2.1)
      (fun x hx y hy t ht ↦ (hbounds x hx y hy t ht).2.2.2.1)
      (fun x hx y hy t ht ↦ (hbounds x hx y hy t ht).2.2.2.2.1)
      (fun x hx y hy t ht ↦ (hbounds x hx y hy t ht).2.2.2.2.2.1)
      (fun x hx y hy t ht ↦ (hbounds x hx y hy t ht).2.2.2.2.2.2.1)
      (hΦ_mbp k.1 (Nat.le_of_lt k.isLt)) k (htraj k).1
    have he0 : NumericalAnalysis.gridLinftyNorm
        (Φ k.1 - exactGrid M h φ (pt.nodes k.castSucc)) ≤ E_full * (pt.maxStep ^ 2 + h ^ 2) :=
      hLinf_le hM pt hS₂ hinit htraj k.1 (Nat.le_of_lt k.isLt)
    have hτ_max := pow_le_pow_left₀ (pt.step_pos k).le (pt.step_le_maxStep k) 2
    have hm_nn := le_trans hC₈_nn (le_max_left C₈ K_half)
    have h1 := mul_le_mul_of_nonneg_left he0 hC₇_nn
    have h2 : C₈ * pt.step k ^ 2 + K_half * h ^ 2 ≤
        max C₈ K_half * (pt.maxStep ^ 2 + h ^ 2) := by
      calc C₈ * pt.step k ^ 2 + K_half * h ^ 2
          ≤ max C₈ K_half * pt.step k ^ 2 + max C₈ K_half * h ^ 2 :=
            add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg h))
        _ ≤ max C₈ K_half * pt.maxStep ^ 2 + max C₈ K_half * h ^ 2 :=
            add_le_add (mul_le_mul_of_nonneg_left hτ_max hm_nn) le_rfl
        _ = max C₈ K_half * (pt.maxStep ^ 2 + h ^ 2) := by ring
    change NumericalAnalysis.gridLinftyNorm (Φhalf k.1 - exactGrid M h φ (pt.midpoint k)) ≤
      (C₇ * E_full + max C₈ K_half) * (pt.maxStep ^ 2 + h ^ 2)
    change NumericalAnalysis.gridLinftyNorm (Φhalf k.1 - exactGrid M h φ (pt.midpoint k)) ≤
      C₇ * NumericalAnalysis.gridLinftyNorm (Φ k.1 - exactGrid M h φ (pt.nodes k.castSucc)) +
        C₈ * pt.step k ^ 2 + K_half * h ^ 2 at hraw
    linarith
  have hstep_bd : ∀ k : Fin N,
      discreteFreeEnergy M h ε (Φ (k.1 + 1)) - discreteFreeEnergy M h ε (Φ k.1) ≤
        C * pt.step k * (h ^ 4 + pt.maxStep ^ 2) := fun k ↦
    generalMobility_energy_step_bound hM pt hM₀ hS₁_nn hS₂_energy hmob_pos hL hφ
      (fun x hx y hy t ht ↦ (hbounds x hx y hy t ht).1)
      hΦ_mbp hΦhalf_mbp htraj (fun m hm ↦ hLinf_le hM pt hS₂ hinit htraj m hm) he_half k
  exact fun n ↦ ⟨hstep_bd n, energy_telescoping_le pt hC_nn hstep_bd n⟩

/-- Fixed-spatial-mesh discrete free-energy stability for a fixed spatial grid `M` and stabilizer
`S₂` satisfying both `(S₁ / 4 + L * ε^2 / h^2)^2 ≤ S₂` and `L^2 / 8 ≤ S₂`, with constant `C ≥ 0`
uniform over all temporal partitions `(N, pt)` and trajectories `(Φ, Φhalf)`. -/
theorem generalMobility_energy_stability_of_mesh
    {LΩ T ε : ℝ} {M : ℕ} (hM : 0 < M) {mob : ℝ → ℝ} {M₀ S₁ S₂ L : ℝ}
    {φ : ℝ × ℝ × ℝ → ℝ}
    (hM₀ : 0 < M₀)
    (hmob_diff : ContDiff ℝ 1 mob)
    (hmob_pos : ∀ ρ ∈ Set.Icc (-1 : ℝ) 1, M₀ ≤ mob ρ)
    (hL : ∀ ρ ∈ Set.Icc (-1 : ℝ) 1, mob ρ ≤ L)
    (hS₁ : ∀ ρ ∈ Set.Icc (-1 : ℝ) 1,
      derivWithin mob (Set.Icc (-1 : ℝ) 1) ρ * doubleWellDeriv ρ +
        mob ρ * doubleWellSecondDeriv ρ ≤ S₁)
    (hS₂ : (S₁ / 4 + L * ε ^ 2 / (LΩ / (M : ℝ)) ^ 2) ^ 2 ≤ S₂)
    (hS₂_energy : L ^ 2 / 8 ≤ S₂)
    (hφ : IsAllenCahnSolution LΩ T ε mob φ)
    (hreg : HasSection3Regularity LΩ T φ)
    (hinit_mbp : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, |φ (x, y, 0)| ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {N : ℕ} (pt : TimePartition T N) {Φ Φhalf : ℕ → Fin M × Fin M → ℝ},
        Φ 0 = exactGrid M (LΩ / (M : ℝ)) φ 0 →
        IsCNTrajectory LΩ T ε M mob S₁ S₂ pt Φ Φhalf →
        ∀ n : Fin N,
          let h : ℝ := LΩ / (M : ℝ)
          discreteFreeEnergy M h ε (Φ (n.1 + 1)) - discreteFreeEnergy M h ε (Φ n.1) ≤
            C * pt.step n * (h ^ 4 + pt.maxStep ^ 2) ∧
          discreteFreeEnergy M h ε (Φ (n.1 + 1)) ≤
            discreteFreeEnergy M h ε (Φ 0) + C * T * (h ^ 4 + pt.maxStep ^ 2) := by
  obtain ⟨C, hC, hbound⟩ :=
    generalMobility_energy_stability hM₀ hmob_diff hmob_pos hL hS₁ hS₂_energy hφ hreg hinit_mbp
  exact ⟨C, hC, fun {N} pt {Φ Φhalf} hinit htraj n ↦ hbound hM pt hS₂ hinit htraj n⟩

/-! ### 3. Section 3 and Section 4 Non-Vacuity Witnesses -/

/-- Concrete non-vacuity witnesses on `[0, π]^2 × [0, 1]` (`LΩ = π`, `T = 1`, `ε = √3`, `M = 2`)
verifying all hypotheses of the general-mobility $\ell^\infty$ error and discrete energy stability
theorems on the genuinely $(x, y, t)$-varying exact solution `exactSolCos` with smooth non-constant
mobility `varMobilityCos` (`M(ρ) = (2 + ρ^2)⁻¹`, `M₀ = 1/3`, `L = 1/2`, `S₁ = 1`, `S₂ = 4`),
establishing constants `C₁, C₂, C ≥ 0` uniform across all temporal partitions `(N, pt)` as well as
an explicit trajectory on the strictly non-uniform 3-step partition (`steps = 1/6, 1/3, 1/2`),
strictly positive initial discrete free energy, discrete MBP, and Section 4 adaptive time-step
bounds. -/
theorem section3_and_4_nonvacuity_witnesses :
    let ptNonunif : TimePartition 1 3 :=
      { nodes := ![0, 1 / 6, 1 / 2, 1], zero_eq := by norm_num, last_eq := by norm_num,
        strictMono := fun i j hij ↦ by
          fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num }
    let h : ℝ := Real.pi / 2
    ptNonunif.step 0 = 1 / 6 ∧ ptNonunif.step 1 = 1 / 3 ∧ ptNonunif.step 2 = 1 / 2 ∧
      ptNonunif.maxStep = 1 / 2 ∧
      ContDiff ℝ 1 varMobilityCos ∧
      (∀ ρ ∈ Set.Icc (-1 : ℝ) 1, (1 / 3 : ℝ) ≤ varMobilityCos ρ ∧ varMobilityCos ρ ≤ 1 / 2) ∧
      (∀ ρ ∈ Set.Icc (-1 : ℝ) 1,
        derivWithin varMobilityCos (Set.Icc (-1 : ℝ) 1) ρ * doubleWellDeriv ρ +
          varMobilityCos ρ * doubleWellSecondDeriv ρ ≤ 1) ∧
      ((1 / 4 + (1 / 2) * (Real.sqrt 3) ^ 2 / (Real.pi / (2 : ℝ)) ^ 2) ^ 2 ≤ (4 : ℝ) ∧
        (1 / 2 : ℝ) ^ 2 / 8 ≤ 4) ∧
      IsAllenCahnSolution Real.pi 1 (Real.sqrt 3) varMobilityCos exactSolCos ∧
      HasSection3Regularity Real.pi 1 exactSolCos ∧
      (∃ (Φ Φhalf : ℕ → Fin 2 × Fin 2 → ℝ) (C₁ C₂ C : ℝ),
        0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ C ∧ Φ 0 = exactGrid 2 h exactSolCos 0 ∧
        0 < discreteFreeEnergy 2 h (Real.sqrt 3) (Φ 0) ∧
        IsCNTrajectory Real.pi 1 (Real.sqrt 3) 2 varMobilityCos 1 4 ptNonunif Φ Φhalf ∧
        (∀ n ≤ 3, NumericalAnalysis.gridLinftyNorm (Φ n) ≤ 1) ∧
        (∀ {N : ℕ} (pt : TimePartition 1 N) {Ψ Ψhalf : ℕ → Fin 2 × Fin 2 → ℝ},
          Ψ 0 = exactGrid 2 h exactSolCos 0 →
          IsCNTrajectory Real.pi 1 (Real.sqrt 3) 2 varMobilityCos 1 4 pt Ψ Ψhalf →
          ∀ n : Fin N,
            NumericalAnalysis.gridLinftyNorm
                (Ψ (n.1 + 1) - exactGrid 2 h exactSolCos (pt.nodes n.succ)) ≤
              C₁ * Real.exp (C₂ * 1) * (pt.maxStep ^ 2 + h ^ 2) ∧
            discreteFreeEnergy 2 h (Real.sqrt 3) (Ψ (n.1 + 1)) ≤
              discreteFreeEnergy 2 h (Real.sqrt 3) (Ψ 0) +
                C * 1 * (h ^ 4 + pt.maxStep ^ 2))) ∧
      (1 / 100000 ≤ adaptiveTimeStep (1 / 100000) (1 / 10) (10 ^ 5) (-2) ∧
        adaptiveTimeStep (1 / 100000) (1 / 10) (10 ^ 5) (-2) ≤ 1 / 10) := by
  intro ptNonunif h
  have hs0 : ptNonunif.step 0 = 1 / 6 := by simp [TimePartition.step_def, ptNonunif]
  have hs1 : ptNonunif.step 1 = 1 / 3 := by simp [TimePartition.step_def, ptNonunif]; norm_num
  have hs2 : ptNonunif.step 2 = 1 / 2 := by simp [TimePartition.step_def, ptNonunif]; norm_num
  have hmax : ptNonunif.maxStep = 1 / 2 := by
    refine le_antisymm (ptNonunif.maxStep_le (by norm_num) fun n ↦ ?_)
      (by rw [← hs2]; exact ptNonunif.step_le_maxStep 2)
    fin_cases n <;> dsimp
    · rw [hs0]; norm_num
    · rw [hs1]; norm_num
    · rw [hs2]
  obtain ⟨hmob_top, hmob_bd, hS₁⟩ := varMobilityCos_props
  have hmob_cd : ContDiff ℝ 1 varMobilityCos := hmob_top.of_le le_top
  have hS₂_cond :
      (1 / 4 + (1 / 2) * (Real.sqrt 3) ^ 2 / (Real.pi / (2 : ℝ)) ^ 2) ^ 2 ≤ (4 : ℝ) ∧
        (1 / 2 : ℝ) ^ 2 / 8 ≤ 4 := by
    refine ⟨?_, by norm_num⟩
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    have hpi2 : (1 : ℝ) ≤ Real.pi / 2 := by linarith [Real.two_le_pi]
    have hsq : (1 : ℝ) ≤ (Real.pi / (2 : ℝ)) ^ 2 := by nlinarith
    have hdiv : (1 / 2 : ℝ) * 3 / (Real.pi / (2 : ℝ)) ^ 2 ≤ 3 / 2 := by
      have := div_le_one_of_le₀ hsq (by positivity)
      calc (1 / 2 : ℝ) * 3 / (Real.pi / (2 : ℝ)) ^ 2
          = (3 / 2 : ℝ) * (1 / (Real.pi / (2 : ℝ)) ^ 2) := by ring
        _ ≤ (3 / 2 : ℝ) * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            rwa [one_div, inv_le_one₀ (by positivity)]
        _ = 3 / 2 := mul_one _
    have hsum_pos : 0 ≤ 1 / 4 + (1 / 2 : ℝ) * 3 / (Real.pi / (2 : ℝ)) ^ 2 := by positivity
    have hsum_le : 1 / 4 + (1 / 2 : ℝ) * 3 / (Real.pi / (2 : ℝ)) ^ 2 ≤ 7 / 4 := by linarith
    nlinarith
  have hφ := isAllenCahnSolution_exactSolCos one_pos
  have hreg := hasSection3Regularity_exactSolCos one_pos
  have hinit_mbp : ∀ x ∈ Set.Icc (0 : ℝ) Real.pi, ∀ y ∈ Set.Icc (0 : ℝ) Real.pi,
      |exactSolCos (x, y, 0)| ≤ 1 := fun x _ y _ ↦ exactSolCos_init_abs_le_one x y
  have hh_cast : Real.pi / (2 : ℕ) = h := by dsimp only [h]; norm_num
  have hS₂_cast :
      (1 / 4 + (1 / 2) * (Real.sqrt 3) ^ 2 / (Real.pi / (2 : ℕ)) ^ 2) ^ 2 ≤ (4 : ℝ) := by
    simpa only [Nat.cast_ofNat] using hS₂_cond.1
  have hinit_bd : NumericalAnalysis.gridLinftyNorm (exactGrid 2 h exactSolCos 0) ≤ 1 := by
    simpa only [hh_cast] using gridLinftyNorm_exactGrid_le_one Real.pi_pos hinit_mbp 2
  obtain ⟨Φ, Φhalf, hΦ0, htraj, hΦ_mbp, _⟩ := exists_cnTrajectory_unconditional
    (LΩ := Real.pi) (T := 1) (ε := Real.sqrt 3) (M := 2) (S₁ := 1) (S₂ := 4) (L := 1 / 2)
    ptNonunif Real.pi_pos (by norm_num : 0 < 2) hmob_cd.contDiffOn
    (fun ρ hρ ↦ by linarith [(hmob_bd ρ hρ).1]) hS₁ (fun ρ hρ ↦ (hmob_bd ρ hρ).2)
    hS₂_cast (exactGrid 2 h exactSolCos 0) hinit_bd
  obtain ⟨C₁, C₂, hC₁, hC₂, herr⟩ := generalMobility_Linfty_error_estimate_of_mesh
    (S₂ := 4) (by norm_num : 0 < 2) hmob_cd (fun ρ hρ ↦ by linarith [(hmob_bd ρ hρ).1])
    (fun ρ hρ ↦ (hmob_bd ρ hρ).2) hS₁ hS₂_cast hφ hreg hinit_mbp
  obtain ⟨C, hC, hstab⟩ := generalMobility_energy_stability_of_mesh
    (S₂ := 4) (by norm_num : 0 < 2) (by norm_num : (0 : ℝ) < 1 / 3) hmob_cd
    (fun ρ hρ ↦ (hmob_bd ρ hρ).1) (fun ρ hρ ↦ (hmob_bd ρ hρ).2) hS₁ hS₂_cast hS₂_cond.2
    hφ hreg hinit_mbp
  have hE0 : 0 < discreteFreeEnergy 2 h (Real.sqrt 3) (Φ 0) := by
    rw [hΦ0, discreteFreeEnergy_apply]
    have hg := NumericalAnalysis.gradNormSq_nonneg 2 h (exactGrid 2 h exactSolCos 0)
    have hgnn : 0 ≤ (Real.sqrt 3) ^ 2 / 2 * NumericalAnalysis.gradNormSq 2 h
        (exactGrid 2 h exactSolCos 0) := by positivity
    have hp0 : (0 : ℝ) < doubleWell (exactGrid 2 h exactSolCos 0 (0, 0)) := by
      rw [exactGrid_apply]
      have hx : NumericalAnalysis.neumannCellCoord h (0 : Fin 2) = Real.pi / 4 := by
        simp [NumericalAnalysis.neumannCellCoord_apply, h]; ring
      rw [hx, exactSolCos_def, neg_zero, Real.exp_zero, mul_one, Real.cos_pi_div_four]
      have hval : (1 / 4 : ℝ) * (Real.sqrt 2 / 2 + Real.sqrt 2 / 2) = Real.sqrt 2 / 4 := by ring
      rw [hval, doubleWell_def]
      have hsq : (Real.sqrt 2 / 4) ^ 2 = 1 / 8 := by
        rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
      rw [hsq]; norm_num
    have hsum_pos : 0 < ∑ p : Fin 2 × Fin 2, doubleWell (exactGrid 2 h exactSolCos 0 p) :=
      lt_of_lt_of_le hp0 (Finset.single_le_sum (fun p _ ↦ doubleWell_nonneg _) (Finset.mem_univ _))
    have hh_pos : 0 < h ^ 2 := by dsimp only [h]; positivity
    linarith [mul_pos hh_pos hsum_pos]
  have hadp := adaptiveTimeStep_bounds (tauMin := (1 / 100000 : ℝ)) (tauMax := (1 / 10 : ℝ))
    (alpha := (10 ^ 5 : ℝ)) (by norm_num) (by norm_num) (-2)
  rw [max_eq_right (by norm_num : (1 / 100000 : ℝ) ≤ 1 / 10)] at hadp
  refine ⟨hs0, hs1, hs2, hmax, hmob_cd, hmob_bd, hS₁, hS₂_cond, hφ, hreg,
    ⟨Φ, Φhalf, C₁, C₂, C, hC₁, hC₂, hC, hΦ0, hE0, htraj, hΦ_mbp,
      fun {N} pt {Ψ Ψhalf} hΨ0 hΨt n ↦ ?_⟩, hadp⟩
  have hΨ0' : Ψ 0 = exactGrid 2 (Real.pi / (2 : ℕ)) exactSolCos 0 := by
    simpa only [hh_cast] using hΨ0
  exact ⟨by simpa only [hh_cast] using herr pt hΨ0' hΨt n,
    by simpa only [hh_cast] using (hstab pt hΨ0' hΨt n).2⟩

end Papers.arxiv_2310_19663

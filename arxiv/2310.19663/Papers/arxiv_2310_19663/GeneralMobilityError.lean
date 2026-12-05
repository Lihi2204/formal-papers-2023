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
public import Papers.arxiv_2310_19663.EnergyAndTruncation
public import Papers.arxiv_2310_19663.SchemeAndMBP

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Papers.arxiv_2310_19663.ContinuousMBP

/-!
# General-Mobility $\ell^\infty$ Error Estimate

Fully discrete $\ell^\infty$ error analysis on non-uniform temporal partitions for the linear doubly
stabilized Crank–Nicolson scheme applied to the 2D Allen–Cahn equation with general strictly
positive mobility $M(\phi) > 0$:

1. **Time-increment and half-step $\ell^\infty$ error bounds**:
   - `Papers.arxiv_2310_19663.exactGrid_sub_abs_le`,
     `Papers.arxiv_2310_19663.exactGrid_midpoint_avg_diff_le`,
     `Papers.arxiv_2310_19663.halfStep_error_linfty_le`,
     `Papers.arxiv_2310_19663.sum_step_mul_le`.
2. **Discrete $\ell^\infty$ error estimate**:
   - `Papers.arxiv_2310_19663.generalMobility_Linfty_error_estimate`
   - `Papers.arxiv_2310_19663.generalMobility_Linfty_error_estimate_le`
   - `Papers.arxiv_2310_19663.generalMobility_Linfty_error_estimate_of_mesh`
   - `Papers.arxiv_2310_19663.generalMobility_Linfty_error_estimate_of_mesh_le`

## Source correspondence

- `CN-AC-older-version.tex` (`arXiv:2310.19663v1`):
  - Section 3.2, Theorem 3.3, Equations (3.23)–(3.37): discrete $\ell^\infty$
    error recurrence for $e^{n+1/2}$ and $e^{n+1}$, diagonally dominant $M$-matrix inversion, and
    discrete Grönwall estimate $\|\vec{e}^{n+1}\|_\infty \le C_1 \exp(C_2 T)(\tau^2 + h^2)$ for
    $C^1(\mathbb{R})$ positive mobility.

## Formalization Notes

See `README.md#formalization-notes` (`arXiv:2310.19663v1`): Item 1 (`HasSection3Regularity`
mixed regularity $\partial_t^2 \Delta \phi \in L^\infty$) and Item 2 (dependence of $C_1, C_2$ on
the stabilization parameter $S_2$).
-/

@[expose] public section

namespace Papers.arxiv_2310_19663

open scoped BigOperators Matrix Topology Interval

/-! ### 1. Lipschitz, Time-Increment, and Algebraic Helpers -/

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

/-- Pointwise temporal Lipschitz bound on cell-centered exact solution restrictions:
`|Φ(t₁) p - Φ(t₂) p| ≤ Mt1 * |t₁ - t₂|` for `t₁, t₂ ∈ [0, T]`. -/
lemma exactGrid_sub_abs_le {LΩ T ε : ℝ} {mob : ℝ → ℝ} {φ : ℝ × ℝ × ℝ → ℝ}
    (hφ : IsAllenCahnSolution LΩ T ε mob φ) {Mt1 : ℝ}
    (hMt1 : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc 0 T,
      |derivWithin (fun s ↦ φ (x, y, s)) (Set.Icc 0 T) t| ≤ Mt1)
    (M : ℕ) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Icc 0 T) (ht₂ : t₂ ∈ Set.Icc 0 T)
    (p : Fin M × Fin M) :
    |exactGrid M (LΩ / (M : ℝ)) φ t₁ p - exactGrid M (LΩ / (M : ℝ)) φ t₂ p| ≤
      Mt1 * |t₁ - t₂| := by
  set h : ℝ := LΩ / (M : ℝ)
  set x : ℝ := NumericalAnalysis.neumannCellCoord h p.1
  set y : ℝ := NumericalAnalysis.neumannCellCoord h p.2
  have hx := Set.Ioo_subset_Icc_self (NumericalAnalysis.neumannCellCoord_mem_Ioo hφ.LΩ_pos p.1)
  have hy := Set.Ioo_subset_Icc_self (NumericalAnalysis.neumannCellCoord_mem_Ioo hφ.LΩ_pos p.2)
  have hcd : ContDiffOn ℝ 2 (fun s ↦ φ (x, y, s)) (Set.Icc 0 T) :=
    hφ.contDiff.comp (f := fun s : ℝ ↦ (x, y, s)) (by fun_prop) fun s hs ↦ ⟨hx, hy, hs⟩
  have hdiff := hcd.differentiableOn (by norm_num)
  have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs ↦ (hdiff s hs).hasDerivWithinAt)
    (fun s hs ↦ by rw [Real.norm_eq_abs]; exact hMt1 x hx y hy s hs)
    (convex_Icc (0 : ℝ) T) ht₂ ht₁
  rw [exactGrid_apply, exactGrid_apply]
  simpa only [Real.norm_eq_abs] using hlip

private lemma exactGrid_halfStep_diff_le {LΩ T ε : ℝ} {mob : ℝ → ℝ} {φ : ℝ × ℝ × ℝ → ℝ}
    (hφ : IsAllenCahnSolution LΩ T ε mob φ) {Mt1 : ℝ}
    (hMt1 : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc 0 T,
      |derivWithin (fun s ↦ φ (x, y, s)) (Set.Icc 0 T) t| ≤ Mt1)
    (M : ℕ) {N : ℕ} (pt : TimePartition T N) (n : Fin N) (p : Fin M × Fin M) :
    |exactGrid M (LΩ / (M : ℝ)) φ (pt.midpoint n) p -
        exactGrid M (LΩ / (M : ℝ)) φ (pt.nodes n.castSucc) p| ≤ Mt1 * (pt.step n / 2) := by
  have hlip := exactGrid_sub_abs_le hφ hMt1 M
    (Set.Ioo_subset_Icc_self (pt.midpoint_mem_Ioo_terminal n)) (pt.nodes_mem_Icc n.castSucc) p
  rwa [show pt.midpoint n - pt.nodes n.castSucc = pt.step n / 2 from by
    rw [TimePartition.midpoint_def, TimePartition.step_def]; ring,
    abs_of_pos (half_pos (pt.step_pos n))] at hlip

private lemma exactGrid_fullStep_diff_le {LΩ T ε : ℝ} {mob : ℝ → ℝ} {φ : ℝ × ℝ × ℝ → ℝ}
    (hφ : IsAllenCahnSolution LΩ T ε mob φ) {Mt1 : ℝ}
    (hMt1 : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc 0 T,
      |derivWithin (fun s ↦ φ (x, y, s)) (Set.Icc 0 T) t| ≤ Mt1)
    (M : ℕ) {N : ℕ} (pt : TimePartition T N) (n : Fin N) (p : Fin M × Fin M) :
    |exactGrid M (LΩ / (M : ℝ)) φ (pt.nodes n.succ) p -
        exactGrid M (LΩ / (M : ℝ)) φ (pt.nodes n.castSucc) p| ≤ Mt1 * pt.step n := by
  have hlip := exactGrid_sub_abs_le hφ hMt1 M
    (pt.nodes_mem_Icc n.succ) (pt.nodes_mem_Icc n.castSucc) p
  rwa [← TimePartition.step_def, abs_of_pos (pt.step_pos n)] at hlip

/-- Pointwise bound on the difference between the endpoint average `(Φ(t_{n+1}) + Φ(t_n)) / 2` and
the midpoint restriction `Φ(t_{n+1/2})`. -/
lemma exactGrid_midpoint_avg_diff_le {LΩ T ε : ℝ} {mob : ℝ → ℝ} {φ : ℝ × ℝ × ℝ → ℝ}
    (hφ : IsAllenCahnSolution LΩ T ε mob φ) {Mt1 : ℝ}
    (hMt1 : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc 0 T,
      |derivWithin (fun s ↦ φ (x, y, s)) (Set.Icc 0 T) t| ≤ Mt1)
    (M : ℕ) {N : ℕ} (pt : TimePartition T N) (n : Fin N) (p : Fin M × Fin M) :
    |(exactGrid M (LΩ / (M : ℝ)) φ (pt.nodes n.succ) p +
          exactGrid M (LΩ / (M : ℝ)) φ (pt.nodes n.castSucc) p) / 2 -
        exactGrid M (LΩ / (M : ℝ)) φ (pt.midpoint n) p| ≤ Mt1 * (pt.step n / 2) := by
  set h : ℝ := LΩ / (M : ℝ)
  have h1 := exactGrid_sub_abs_le hφ hMt1 M
    (pt.nodes_mem_Icc n.succ) (Set.Ioo_subset_Icc_self (pt.midpoint_mem_Ioo_terminal n)) p
  have h2 := exactGrid_halfStep_diff_le hφ hMt1 M pt n p
  rw [show pt.nodes n.succ - pt.midpoint n = pt.step n / 2 from by
    rw [TimePartition.midpoint_def, TimePartition.step_def]; ring,
    abs_of_pos (half_pos (pt.step_pos n))] at h1
  rw [show (exactGrid M h φ (pt.nodes n.succ) p + exactGrid M h φ (pt.nodes n.castSucc) p) / 2 -
      exactGrid M h φ (pt.midpoint n) p =
      (1 / 2 : ℝ) * (exactGrid M h φ (pt.nodes n.succ) p - exactGrid M h φ (pt.midpoint n) p) -
      (1 / 2 : ℝ) * (exactGrid M h φ (pt.midpoint n) p -
        exactGrid M h φ (pt.nodes n.castSucc) p) from by ring]
  calc |(1 / 2 : ℝ) * (exactGrid M h φ (pt.nodes n.succ) p - exactGrid M h φ (pt.midpoint n) p) -
        (1 / 2 : ℝ) * (exactGrid M h φ (pt.midpoint n) p -
          exactGrid M h φ (pt.nodes n.castSucc) p)|
      ≤ |(1 / 2 : ℝ) * (exactGrid M h φ (pt.nodes n.succ) p - exactGrid M h φ (pt.midpoint n) p)| +
          |(1 / 2 : ℝ) * (exactGrid M h φ (pt.midpoint n) p -
            exactGrid M h φ (pt.nodes n.castSucc) p)| := abs_sub _ _
    _ = (1 / 2 : ℝ) * |exactGrid M h φ (pt.nodes n.succ) p - exactGrid M h φ (pt.midpoint n) p| +
          (1 / 2 : ℝ) * |exactGrid M h φ (pt.midpoint n) p -
            exactGrid M h φ (pt.nodes n.castSucc) p| := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    _ ≤ (1 / 2 : ℝ) * (Mt1 * (pt.step n / 2)) + (1 / 2 : ℝ) * (Mt1 * (pt.step n / 2)) := by
        gcongr
    _ = Mt1 * (pt.step n / 2) := by ring

private lemma exactGrid_midpoint_avg_second_diff_le
    {LΩ T ε : ℝ} {mob : ℝ → ℝ} {φ : ℝ × ℝ × ℝ → ℝ}
    (hφ : IsAllenCahnSolution LΩ T ε mob φ) {Mt2 : ℝ}
    (hMt2 : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc 0 T,
      |iteratedDerivWithin 2 (fun s ↦ φ (x, y, s)) (Set.Icc 0 T) t| ≤ Mt2)
    (M : ℕ) {N : ℕ} (pt : TimePartition T N) (n : Fin N) (p : Fin M × Fin M) :
    |exactGrid M (LΩ / (M : ℝ)) φ (pt.midpoint n) p -
        (exactGrid M (LΩ / (M : ℝ)) φ (pt.nodes n.succ) p +
          exactGrid M (LΩ / (M : ℝ)) φ (pt.nodes n.castSucc) p) / 2| ≤
      (1 / 8 : ℝ) * Mt2 * pt.step n ^ 2 := by
  set h : ℝ := LΩ / (M : ℝ)
  set x : ℝ := NumericalAnalysis.neumannCellCoord h p.1
  set y : ℝ := NumericalAnalysis.neumannCellCoord h p.2
  have hx := Set.Ioo_subset_Icc_self (NumericalAnalysis.neumannCellCoord_mem_Ioo hφ.LΩ_pos p.1)
  have hy := Set.Ioo_subset_Icc_self (NumericalAnalysis.neumannCellCoord_mem_Ioo hφ.LΩ_pos p.2)
  have hcd : ContDiffOn ℝ 2 (fun s ↦ φ (x, y, s)) (Set.Icc 0 T) :=
    hφ.contDiff.comp (f := fun s : ℝ ↦ (x, y, s)) (by fun_prop) fun s hs ↦ ⟨hx, hy, hs⟩
  have hmid := midpoint_eval_time_trunc_le pt n hcd (fun s hs ↦ hMt2 x hx y hy s hs)
  rwa [exactGrid_apply, exactGrid_apply, exactGrid_apply, abs_sub_comm,
    add_comm (φ (x, y, pt.nodes n.succ))]

private lemma step_le_terminal {T : ℝ} {N : ℕ} (pt : TimePartition T N) (n : Fin N) :
    pt.step n ≤ T :=
  (Finset.single_le_sum (fun k _ ↦ (pt.step_pos k).le) (Finset.mem_univ n)).trans_eq
    pt.sum_steps_eq

private lemma nonneg_of_lipschitz_Icc {mob : ℝ → ℝ} {M₁ : ℝ}
    (hM₁ : ∀ a ∈ Set.Icc (-1 : ℝ) 1, ∀ b ∈ Set.Icc (-1 : ℝ) 1, |mob a - mob b| ≤ M₁ * |a - b|) :
    0 ≤ M₁ := by
  have h0 := hM₁ 0 ⟨by norm_num, by norm_num⟩ 1 ⟨by norm_num, by norm_num⟩
  rw [show |(0 : ℝ) - 1| = 1 from by norm_num, mul_one] at h0
  exact le_trans (abs_nonneg _) h0

private lemma nonneg_of_box_bound {LΩ T : ℝ} (hLΩ : 0 < LΩ) (hT : 0 < T)
    {g : ℝ → ℝ → ℝ → ℝ} {B : ℝ}
    (hB : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc 0 T, |g x y t| ≤ B) :
    0 ≤ B :=
  le_trans (abs_nonneg _)
    (hB 0 (Set.left_mem_Icc.2 hLΩ.le) 0 (Set.left_mem_Icc.2 hLΩ.le) 0 (Set.left_mem_Icc.2 hT.le))

private lemma abs_sub6_le (a b c d e f : ℝ) :
    |a - b - c - d + e - f| ≤ |a| + |b| + |c| + |d| + |e| + |f| := by
  linarith [abs_sub (a - b - c - d + e) f, abs_add_le (a - b - c - d) e,
    abs_sub (a - b - c) d, abs_sub (a - b) c, abs_sub a b]

private lemma abs_sub8_le (a b c d e f g k : ℝ) :
    |a + b + c - d - e - f + g - k| ≤ |a| + |b| + |c| + |d| + |e| + |f| + |g| + |k| := by
  linarith [abs_sub (a + b + c - d - e - f + g) k, abs_add_le (a + b + c - d - e - f) g,
    abs_sub (a + b + c - d - e) f, abs_sub (a + b + c - d) e, abs_sub (a + b + c) d,
    abs_add_le (a + b) c, abs_add_le a b]

private lemma nonlinear_mobility_term_le {mob : ℝ → ℝ} {L M₁ Mx2 My2 ε : ℝ}
    (hL_nn : 0 ≤ L) (hM₁_nn : 0 ≤ M₁)
    (hL : ∀ ρ ∈ Set.Icc (-1 : ℝ) 1, mob ρ ≤ L)
    (hM₁ : ∀ a ∈ Set.Icc (-1 : ℝ) 1, ∀ b ∈ Set.Icc (-1 : ℝ) 1,
      |mob a - mob b| ≤ M₁ * |a - b|)
    {u v lap : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) (hv : v ∈ Set.Icc (-1 : ℝ) 1)
    (hu_nn : 0 ≤ mob u) (hlap : |lap| ≤ 2 * (Mx2 + My2)) :
    |mob u * (doubleWellDeriv u - doubleWellDeriv v)| +
      |(mob u - mob v) * (-ε ^ 2 * lap + doubleWellDeriv v)| ≤
    (2 * L + M₁ * (2 * ε ^ 2 * (Mx2 + My2) + 1)) * |u - v| := by
  have ht1 : |mob u * (doubleWellDeriv u - doubleWellDeriv v)| ≤ 2 * L * |u - v| := by
    rw [abs_mul, abs_of_nonneg hu_nn]
    calc mob u * |doubleWellDeriv u - doubleWellDeriv v|
        ≤ L * (2 * |u - v|) :=
          mul_le_mul (hL u hu) (abs_doubleWellDeriv_sub_le hu hv) (abs_nonneg _) hL_nn
      _ = 2 * L * |u - v| := by ring
  have hcoef : |-ε ^ 2 * lap + doubleWellDeriv v| ≤ 2 * ε ^ 2 * (Mx2 + My2) + 1 := by
    calc |-ε ^ 2 * lap + doubleWellDeriv v|
        ≤ |-ε ^ 2 * lap| + |doubleWellDeriv v| := abs_add_le _ _
      _ = ε ^ 2 * |lap| + |doubleWellDeriv v| := by
          rw [neg_mul, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg ε)]
      _ ≤ ε ^ 2 * (2 * (Mx2 + My2)) + 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hlap (sq_nonneg ε)) (abs_doubleWellDeriv_le_one hv)
      _ = 2 * ε ^ 2 * (Mx2 + My2) + 1 := by ring
  have ht2 : |(mob u - mob v) * (-ε ^ 2 * lap + doubleWellDeriv v)| ≤
      M₁ * (2 * ε ^ 2 * (Mx2 + My2) + 1) * |u - v| := by
    rw [abs_mul]
    calc |mob u - mob v| * |-ε ^ 2 * lap + doubleWellDeriv v|
        ≤ (M₁ * |u - v|) * (2 * ε ^ 2 * (Mx2 + My2) + 1) :=
          mul_le_mul (hM₁ u hu v hv) hcoef (abs_nonneg _) (mul_nonneg hM₁_nn (abs_nonneg _))
      _ = M₁ * (2 * ε ^ 2 * (Mx2 + My2) + 1) * |u - v| := by ring
  linarith

private lemma div_mmatrix_coerc_le {a b x y R : ℝ} (ha : 0 < a) (hb : 0 < b) (hba : b ≤ a)
    (hR : 0 ≤ R) (hcomb : a * x ≤ a * y + R) : x ≤ y + R / b := by
  calc x ≤ (a * y + R) / a := (le_div_iff₀' ha).2 hcomb
    _ = y + R / a := by rw [add_div, mul_div_cancel_left₀ _ ha.ne']
    _ ≤ y + R / b := add_le_add_right (div_le_div_of_nonneg_left hR hb hba) y

private lemma qdiag_ge_of_S2 {S₁ S₂ L ε h τ : ℝ} (hτ : 0 < τ)
    (hS₂ : (S₁ / 4 + L * ε ^ 2 / h ^ 2) ^ 2 ≤ S₂) :
    2 * L * ε ^ 2 / h ^ 2 ≤ 1 / τ - S₁ / 2 + S₂ * τ := by
  have hS₂_nn : 0 ≤ S₂ := le_trans (sq_nonneg _) hS₂
  set c : ℝ := S₁ / 2 + 2 * L * ε ^ 2 / h ^ 2
  have h4S₂ : c ^ 2 ≤ 4 * S₂ := by
    linarith [show c ^ 2 = 4 * (S₁ / 4 + L * ε ^ 2 / h ^ 2) ^ 2 from by dsimp only [c]; ring]
  have hamgm : c ^ 2 ≤ (1 / τ + S₂ * τ) ^ 2 := by
    have hprod : (1 / τ) * (S₂ * τ) = S₂ := by field_simp
    linarith [sq_nonneg (1 / τ - S₂ * τ),
      show (1 / τ + S₂ * τ) ^ 2 - 4 * ((1 / τ) * (S₂ * τ)) = (1 / τ - S₂ * τ) ^ 2 by ring]
  have hle := (abs_le_of_sq_le_sq' hamgm (by positivity)).2
  dsimp only [c] at hle; linarith

/-! ### 2. Half-Step and Full-Step $\ell^\infty$ Error Recurrences -/

/-- Half-step BDF1 predictor $\ell^\infty$ error bound controlling
`‖Φhalf - Φ(t_{n+1/2})‖_∞` in terms of `‖Φn - Φ(t_n)‖_∞`, `τ_{n+1}^2`, and `h^2`. -/
lemma halfStep_error_linfty_le
    {LΩ T ε : ℝ} {M N : ℕ} (hM : 0 < M) (pt : TimePartition T N)
    {mob : ℝ → ℝ} {S₁ L M₁ Mt1 Mt2 Mx2 My2 Mx4 My4 : ℝ}
    (hS₁_nn : 0 ≤ S₁)
    (hmob_diff : ContDiffOn ℝ 1 mob (Set.Icc (-1 : ℝ) 1))
    (hmob_pos : ∀ ρ ∈ Set.Icc (-1 : ℝ) 1, 0 < mob ρ)
    (hL : ∀ ρ ∈ Set.Icc (-1 : ℝ) 1, mob ρ ≤ L)
    (hM₁ : ∀ a ∈ Set.Icc (-1 : ℝ) 1, ∀ b ∈ Set.Icc (-1 : ℝ) 1,
      |mob a - mob b| ≤ M₁ * |a - b|)
    {φ : ℝ × ℝ × ℝ → ℝ} (hφ : IsAllenCahnSolution LΩ T ε mob φ)
    (hreg : HasSection3Regularity LΩ T φ)
    (hmbp : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc 0 T, |φ (x, y, t)| ≤ 1)
    (hMt1 : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc 0 T,
      |derivWithin (fun s ↦ φ (x, y, s)) (Set.Icc 0 T) t| ≤ Mt1)
    (hMt2 : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc 0 T,
      |iteratedDerivWithin 2 (fun s ↦ φ (x, y, s)) (Set.Icc 0 T) t| ≤ Mt2)
    (hMx2 : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc 0 T,
      |iteratedDerivWithin 2 (fun ξ ↦ φ (ξ, y, t)) (Set.Icc 0 LΩ) x| ≤ Mx2)
    (hMy2 : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc 0 T,
      |iteratedDerivWithin 2 (fun η ↦ φ (x, η, t)) (Set.Icc 0 LΩ) y| ≤ My2)
    (hMx4 : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc 0 T,
      |iteratedDerivWithin 4 (fun ξ ↦ φ (ξ, y, t)) (Set.Icc 0 LΩ) x| ≤ Mx4)
    (hMy4 : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc 0 T,
      |iteratedDerivWithin 4 (fun η ↦ φ (x, η, t)) (Set.Icc 0 LΩ) y| ≤ My4)
    {Φn Φhalf : Fin M × Fin M → ℝ}
    (hΦn_mbp : NumericalAnalysis.gridLinftyNorm Φn ≤ 1)
    (n : Fin N)
    (hbdf1 : IsBDF1Step M (LΩ / (M : ℝ)) ε mob S₁ (pt.step n / 2) Φn Φhalf) :
    NumericalAnalysis.gridLinftyNorm
        (Φhalf - exactGrid M (LΩ / (M : ℝ)) φ (pt.midpoint n)) ≤
      (1 + (S₁ + 2 * L + M₁ * (2 * ε ^ 2 * (Mx2 + My2) + 1)) * T / 2) *
          NumericalAnalysis.gridLinftyNorm
            (Φn - exactGrid M (LΩ / (M : ℝ)) φ (pt.nodes n.castSucc)) +
        ((S₁ + 2 * L + M₁ * (2 * ε ^ 2 * (Mx2 + My2) + 1)) * Mt1 / 4 + Mt2 / 8) *
          pt.step n ^ 2 +
        (L * ε ^ 2 * (max Mx4 My4 / 12) * T) * (LΩ / (M : ℝ)) ^ 2 := by
  set h := LΩ / (M : ℝ); set C₃ := 2 * ε ^ 2 * (Mx2 + My2) + 1
  set C₅ := S₁ + 2 * L + M₁ * C₃; set τ := pt.step n; have hτ := pt.step_pos n
  set Φ0 := exactGrid M h φ (pt.nodes n.castSucc); set Φmid := exactGrid M h φ (pt.midpoint n)
  set e0 := Φn - Φ0; set ehalf := Φhalf - Φmid
  have hΦmid_mbp := gridLinftyNorm_exactGrid_le_one hφ.LΩ_pos
    (fun x hx y hy ↦
      hmbp x hx y hy _ (Set.Ioo_subset_Icc_self (pt.midpoint_mem_Ioo_terminal n))) M
  have hΦn_mem : ∀ p, Φn p ∈ Set.Icc (-1 : ℝ) 1 := fun p ↦
    abs_le.1 ((NumericalAnalysis.abs_apply_le_gridLinftyNorm Φn p).trans hΦn_mbp)
  have hΦmid_mem : ∀ p, Φmid p ∈ Set.Icc (-1 : ℝ) 1 := fun p ↦
    abs_le.1 ((NumericalAnalysis.abs_apply_le_gridLinftyNorm Φmid p).trans hΦmid_mbp)
  have hmob_n_nn : ∀ p, 0 ≤ mob (Φn p) := fun p ↦ (hmob_pos (Φn p) (hΦn_mem p)).le
  have hM₁_nn := nonneg_of_lipschitz_Icc hM₁
  have hMt1_nn := nonneg_of_box_bound hφ.LΩ_pos hφ.T_pos hMt1
  have hMt2_nn := nonneg_of_box_bound hφ.LΩ_pos hφ.T_pos hMt2
  have hMx2_nn := nonneg_of_box_bound hφ.LΩ_pos hφ.T_pos hMx2
  have hMy2_nn := nonneg_of_box_bound hφ.LΩ_pos hφ.T_pos hMy2
  have hMx4_nn := nonneg_of_box_bound hφ.LΩ_pos hφ.T_pos hMx4
  have hL_nn : 0 ≤ L := le_trans (hmob_n_nn (⟨0, hM⟩, ⟨0, hM⟩)) (hL _ (hΦn_mem (⟨0, hM⟩, ⟨0, hM⟩)))
  have hM4_nn := le_trans hMx4_nn (le_max_left Mx4 My4)
  have he0_nn := NumericalAnalysis.gridLinftyNorm_nonneg e0
  have hC₃_nn : 0 ≤ C₃ := by dsimp only [C₃]; positivity
  have hC₅_nn : 0 ≤ C₅ := by dsimp only [C₅]; positivity
  let a := 2 / τ + S₁; have ha : 0 < a := by positivity
  let B := weightedNeumannMatrix M h ε (fun p ↦ mob (Φn p))
  have hcoerc := mmatrix_linfty_coercivity (weightedNeumannMatrix_diag_nonpos M h ε hmob_n_nn)
    (weightedNeumannMatrix_diagDom M h ε hmob_n_nn) ha ehalf
  have hlap_mid := gridLinftyNorm_laplacian_exactGrid_le hφ hMx2 hMy2 hM
    (Set.Ioo_subset_Icc_self (pt.midpoint_mem_Ioo_terminal n))
  have hT1 := gridLinftyNorm_truncErr1_le hφ hMt2_nn hMt2 M pt n
  have hT2 := gridLinftyNorm_truncErr2_le hφ hreg hmbp hmob_diff hmob_pos hMx4_nn hMx4 hMy4 hM pt n
  have hrow_eq : ∀ p : Fin M × Fin M, ((a • (1 : Matrix _ _ ℝ) - B) *ᵥ ehalf) p =
      a * e0 p - S₁ * (Φmid p - Φ0 p) -
        mob (Φn p) * (doubleWellDeriv (Φn p) - doubleWellDeriv (Φmid p)) -
        (mob (Φn p) - mob (Φmid p)) *
          (-ε ^ 2 * NumericalAnalysis.neumannLaplacian2DApply M h Φmid p +
            doubleWellDeriv (Φmid p)) +
        truncErr1 LΩ T M φ pt n p - mob (Φmid p) * truncErr2 LΩ M ε φ pt n p := by
    intro p
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, weightedNeumannMatrix_mulVec_eq]
    have h1 := hbdf1 p; have h2 := exactGrid_bdf1_identity hφ M pt n p
    dsimp only at h2; rw [allenCahnReaction_def] at h1 h2
    rw [show NumericalAnalysis.neumannLaplacian2DApply M h ehalf p =
        NumericalAnalysis.neumannLaplacian2DApply M h Φhalf p -
          NumericalAnalysis.neumannLaplacian2DApply M h Φmid p from by
      rw [show ehalf = Φhalf - Φmid from rfl, NumericalAnalysis.neumannLaplacian2DApply_sub]
      rfl]
    dsimp only [a, e0, ehalf, h, Φ0, Φmid] at h1 h2 ⊢
    have h1' : (2 / τ + S₁) * Φhalf p -
        ε ^ 2 * mob (Φn p) * NumericalAnalysis.neumannLaplacian2DApply M (LΩ / (M : ℝ)) Φhalf p =
        (2 / τ + S₁) * Φn p - mob (Φn p) * doubleWellDeriv (Φn p) := by
      linarith [show (Φhalf p - Φn p) / (τ / 2) = (2 / τ) * (Φhalf p - Φn p) by ring]
    have h2' : (2 / τ) * exactGrid M (LΩ / (M : ℝ)) φ (pt.midpoint n) p =
        (2 / τ) * exactGrid M (LΩ / (M : ℝ)) φ (pt.nodes n.castSucc) p +
        ε ^ 2 * mob (exactGrid M (LΩ / (M : ℝ)) φ (pt.midpoint n) p) *
          NumericalAnalysis.neumannLaplacian2DApply M (LΩ / (M : ℝ))
            (exactGrid M (LΩ / (M : ℝ)) φ (pt.midpoint n)) p -
        mob (exactGrid M (LΩ / (M : ℝ)) φ (pt.midpoint n) p) *
          doubleWellDeriv (exactGrid M (LΩ / (M : ℝ)) φ (pt.midpoint n) p) -
        truncErr1 LΩ T M φ pt n p +
        mob (exactGrid M (LΩ / (M : ℝ)) φ (pt.midpoint n) p) * truncErr2 LΩ M ε φ pt n p := by
      linarith [show (exactGrid M (LΩ / (M : ℝ)) φ (pt.midpoint n) p -
        exactGrid M (LΩ / (M : ℝ)) φ (pt.nodes n.castSucc) p) / (τ / 2) =
        (2 / τ) * (exactGrid M (LΩ / (M : ℝ)) φ (pt.midpoint n) p -
          exactGrid M (LΩ / (M : ℝ)) φ (pt.nodes n.castSucc) p) by ring]
    simp only [Pi.sub_apply]; linear_combination h1' - h2'
  have hrem_nn : 0 ≤ (2 * L + M₁ * C₃) * NumericalAnalysis.gridLinftyNorm e0 +
      C₅ * (Mt1 * (τ / 2)) + (1 / 4 : ℝ) * Mt2 * τ +
      L * (ε ^ 2 * (max Mx4 My4 / 6) * h ^ 2) := by positivity
  have hrhs_bd : NumericalAnalysis.gridLinftyNorm ((a • (1 : Matrix _ _ ℝ) - B) *ᵥ ehalf) ≤
      a * NumericalAnalysis.gridLinftyNorm e0 +
        ((2 * L + M₁ * C₃) * NumericalAnalysis.gridLinftyNorm e0 +
          C₅ * (Mt1 * (τ / 2)) + (1 / 4 : ℝ) * Mt2 * τ +
          L * (ε ^ 2 * (max Mx4 My4 / 6) * h ^ 2)) := by
    rw [NumericalAnalysis.gridLinftyNorm_le_iff (by positivity)]
    intro p; rw [hrow_eq p]
    have ht1 : |a * e0 p| ≤ a * NumericalAnalysis.gridLinftyNorm e0 := by
      rw [abs_mul, abs_of_pos ha]
      exact mul_le_mul_of_nonneg_left (NumericalAnalysis.abs_apply_le_gridLinftyNorm e0 p) ha.le
    have ht2 : |S₁ * (Φmid p - Φ0 p)| ≤ S₁ * (Mt1 * (τ / 2)) := by
      rw [abs_mul, abs_of_nonneg hS₁_nn]
      exact mul_le_mul_of_nonneg_left (exactGrid_halfStep_diff_le hφ hMt1 M pt n p) hS₁_nn
    have hdiff_n_mid : |Φn p - Φmid p| ≤ NumericalAnalysis.gridLinftyNorm e0 + Mt1 * (τ / 2) := by
      rw [show Φn p - Φmid p = e0 p - (Φmid p - Φ0 p) from by
        dsimp only [e0]; rw [Pi.sub_apply]; ring]
      exact (abs_sub _ _).trans (add_le_add (NumericalAnalysis.abs_apply_le_gridLinftyNorm e0 p)
        (exactGrid_halfStep_diff_le hφ hMt1 M pt n p))
    have hnl' := (nonlinear_mobility_term_le hL_nn hM₁_nn hL hM₁ (hΦn_mem p) (hΦmid_mem p)
      (hmob_n_nn p) ((NumericalAnalysis.abs_apply_le_gridLinftyNorm _ p).trans hlap_mid)).trans
      (mul_le_mul_of_nonneg_left hdiff_n_mid (by positivity : 0 ≤ 2 * L + M₁ * C₃))
    have ht5 := (NumericalAnalysis.abs_apply_le_gridLinftyNorm _ p).trans hT1
    have ht6 : |mob (Φmid p) * truncErr2 LΩ M ε φ pt n p| ≤
        L * (ε ^ 2 * (max Mx4 My4 / 6) * h ^ 2) := by
      rw [abs_mul, abs_of_pos (hmob_pos _ (hΦmid_mem p))]
      exact mul_le_mul (hL _ (hΦmid_mem p))
        ((NumericalAnalysis.abs_apply_le_gridLinftyNorm _ p).trans hT2) (abs_nonneg _) hL_nn
    have htri := abs_sub6_le (a * e0 p) (S₁ * (Φmid p - Φ0 p))
      (mob (Φn p) * (doubleWellDeriv (Φn p) - doubleWellDeriv (Φmid p)))
      ((mob (Φn p) - mob (Φmid p)) *
        (-ε ^ 2 * NumericalAnalysis.neumannLaplacian2DApply M h Φmid p + doubleWellDeriv (Φmid p)))
      (truncErr1 LΩ T M φ pt n p) (mob (Φmid p) * truncErr2 LΩ M ε φ pt n p)
    have hsum : a * NumericalAnalysis.gridLinftyNorm e0 + S₁ * (Mt1 * (τ / 2)) +
        (2 * L + M₁ * C₃) * (NumericalAnalysis.gridLinftyNorm e0 + Mt1 * (τ / 2)) +
        (1 / 4 : ℝ) * Mt2 * τ + L * (ε ^ 2 * (max Mx4 My4 / 6) * h ^ 2) =
        a * NumericalAnalysis.gridLinftyNorm e0 +
          ((2 * L + M₁ * C₃) * NumericalAnalysis.gridLinftyNorm e0 +
            C₅ * (Mt1 * (τ / 2)) + (1 / 4 : ℝ) * Mt2 * τ +
            L * (ε ^ 2 * (max Mx4 My4 / 6) * h ^ 2)) := by dsimp only [C₅]; ring
    linarith
  have hdiv := div_mmatrix_coerc_le ha (by positivity : 0 < 2 / τ)
    (by dsimp only [a]; linarith) hrem_nn (hcoerc.trans hrhs_bd)
  have hcoef_le : (τ / 2) * (2 * L + M₁ * C₃) ≤ C₅ * T / 2 :=
    calc (τ / 2) * (2 * L + M₁ * C₃)
        ≤ (τ / 2) * C₅ := mul_le_mul_of_nonneg_left (by dsimp only [C₅]; linarith) (by positivity)
      _ ≤ (T / 2) * C₅ := mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (step_le_terminal pt n) (by norm_num)) hC₅_nn
      _ = C₅ * T / 2 := by ring
  have halg : NumericalAnalysis.gridLinftyNorm e0 +
      ((2 * L + M₁ * C₃) * NumericalAnalysis.gridLinftyNorm e0 +
        C₅ * (Mt1 * (τ / 2)) + (1 / 4 : ℝ) * Mt2 * τ +
        L * (ε ^ 2 * (max Mx4 My4 / 6) * h ^ 2)) / (2 / τ) =
      (1 + (τ / 2) * (2 * L + M₁ * C₃)) * NumericalAnalysis.gridLinftyNorm e0 +
        (C₅ * Mt1 / 4 + Mt2 / 8) * τ ^ 2 + (L * ε ^ 2 * (max Mx4 My4 / 12) * τ) * h ^ 2 := by
    field_simp; ring
  have hτ_le := step_le_terminal pt n
  rw [halg] at hdiv
  calc NumericalAnalysis.gridLinftyNorm ehalf
      ≤ (1 + (τ / 2) * (2 * L + M₁ * C₃)) * NumericalAnalysis.gridLinftyNorm e0 +
          (C₅ * Mt1 / 4 + Mt2 / 8) * τ ^ 2 + (L * ε ^ 2 * (max Mx4 My4 / 12) * τ) * h ^ 2 := hdiv
    _ ≤ (1 + C₅ * T / 2) * NumericalAnalysis.gridLinftyNorm e0 +
          (C₅ * Mt1 / 4 + Mt2 / 8) * τ ^ 2 +
          (L * ε ^ 2 * (max Mx4 My4 / 12) * T) * h ^ 2 := by gcongr

private lemma qMatrix_mulVec_linfty_le {M : ℕ} (hM : 0 < M) {h ε L qdiag : ℝ}
    {w U : Fin M × Fin M → ℝ}
    (hw_nn : ∀ p, 0 ≤ w p) (hw_le : ∀ p, w p ≤ (1 / 2 : ℝ) * L)
    (hqdiag : 2 * L * ε ^ 2 / h ^ 2 ≤ qdiag) :
    NumericalAnalysis.gridLinftyNorm
        ((qdiag • (1 : Matrix (Fin M × Fin M) (Fin M × Fin M) ℝ) +
          weightedNeumannMatrix M h ε w) *ᵥ U) ≤
      qdiag * NumericalAnalysis.gridLinftyNorm U := by
  let B := weightedNeumannMatrix M h ε w
  let Q := qdiag • (1 : Matrix (Fin M × Fin M) (Fin M × Fin M) ℝ) + B
  have hL_nn : 0 ≤ L := by linarith [hw_nn (⟨0, hM⟩, ⟨0, hM⟩), hw_le (⟨0, hM⟩, ⟨0, hM⟩)]
  have hq_nn : 0 ≤ qdiag := le_trans (by positivity) hqdiag
  have hQ_nn : ∀ p q : Fin M × Fin M, 0 ≤ Q p q := by
    intro p q; by_cases hpq : p = q
    · subst hpq
      simp only [Q, B, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, ite_true,
        smul_eq_mul, mul_one, weightedNeumannMatrix_apply]
      have hdiag_ge := NumericalAnalysis.neumannLaplacian2DMatrix_diag_ge M h p
      have hdp := NumericalAnalysis.neumannLaplacian2DMatrix_diag_nonpos M h p
      have hB_ge : -(2 * L * ε ^ 2 / h ^ 2) ≤
          ε ^ 2 * w p * NumericalAnalysis.neumannLaplacian2DMatrix M h p p := by
        calc -(2 * L * ε ^ 2 / h ^ 2)
            = ε ^ 2 * ((1 / 2 : ℝ) * L) * (-4 / h ^ 2) := by ring
          _ ≤ ε ^ 2 * ((1 / 2 : ℝ) * L) * NumericalAnalysis.neumannLaplacian2DMatrix M h p p :=
              mul_le_mul_of_nonneg_left hdiag_ge (by positivity)
          _ ≤ ε ^ 2 * w p * NumericalAnalysis.neumannLaplacian2DMatrix M h p p := by
              nlinarith [mul_le_mul_of_nonneg_left (hw_le p) (sq_nonneg ε)]
      linarith
    · simp only [Q, B, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, hpq, ite_false,
        smul_eq_mul, mul_zero, zero_add, weightedNeumannMatrix_apply]
      exact mul_nonneg (mul_nonneg (sq_nonneg ε) (hw_nn p))
        (NumericalAnalysis.neumannLaplacian2DMatrix_offDiag_nonneg M h hpq)
  have hQ_rowsum : ∀ p : Fin M × Fin M, ∑ q : Fin M × Fin M, Q p q = qdiag := by
    intro p
    have hB_row : ∑ q : Fin M × Fin M, B p q = 0 := by
      have h1 : (∑ q : Fin M × Fin M, B p q) = (B *ᵥ fun _ ↦ 1) p := by
        simp [Matrix.mulVec, dotProduct]
      rw [h1, weightedNeumannMatrix_mulVec_eq,
        NumericalAnalysis.neumannLaplacian2DApply_const, Pi.zero_apply, mul_zero]
    simp only [Q, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, hB_row, add_zero]
  rw [NumericalAnalysis.gridLinftyNorm_le_iff
    (mul_nonneg hq_nn (NumericalAnalysis.gridLinftyNorm_nonneg U))]
  intro p; change |(Q *ᵥ U) p| ≤ qdiag * NumericalAnalysis.gridLinftyNorm U
  rw [Matrix.mulVec, dotProduct]
  calc |∑ q : Fin M × Fin M, Q p q * U q|
      ≤ ∑ q : Fin M × Fin M, |Q p q * U q| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ q : Fin M × Fin M, Q p q * |U q| :=
        Finset.sum_congr rfl fun q _ ↦ by rw [abs_mul, abs_of_nonneg (hQ_nn p q)]
    _ ≤ ∑ q : Fin M × Fin M, Q p q * NumericalAnalysis.gridLinftyNorm U :=
        Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_left
          (NumericalAnalysis.abs_apply_le_gridLinftyNorm U q) (hQ_nn p q)
    _ = qdiag * NumericalAnalysis.gridLinftyNorm U := by rw [← Finset.sum_mul, hQ_rowsum p]

private lemma fullStep_error_linfty_le
    {LΩ T ε : ℝ} {M N : ℕ} (hM : 0 < M) (pt : TimePartition T N)
    {mob : ℝ → ℝ} {S₁ S₂ L M₁ Mt1 Mt2 Mt3 Mx2 My2 Mx4 My4 Mt2Lap : ℝ}
    (hS₁_nn : 0 ≤ S₁) (hS₂_nn : 0 ≤ S₂)
    (hmob_diff : ContDiffOn ℝ 1 mob (Set.Icc (-1 : ℝ) 1))
    (hmob_pos : ∀ ρ ∈ Set.Icc (-1 : ℝ) 1, 0 < mob ρ)
    (hL : ∀ ρ ∈ Set.Icc (-1 : ℝ) 1, mob ρ ≤ L)
    (hS₂ : (S₁ / 4 + L * ε ^ 2 / (LΩ / (M : ℝ)) ^ 2) ^ 2 ≤ S₂)
    (hM₁ : ∀ a ∈ Set.Icc (-1 : ℝ) 1, ∀ b ∈ Set.Icc (-1 : ℝ) 1,
      |mob a - mob b| ≤ M₁ * |a - b|)
    {φ : ℝ × ℝ × ℝ → ℝ} (hφ : IsAllenCahnSolution LΩ T ε mob φ)
    (hreg : HasSection3Regularity LΩ T φ)
    (hmbp : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc 0 T, |φ (x, y, t)| ≤ 1)
    (hMt1 : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc 0 T,
      |derivWithin (fun s ↦ φ (x, y, s)) (Set.Icc 0 T) t| ≤ Mt1)
    (hMt2 : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc 0 T,
      |iteratedDerivWithin 2 (fun s ↦ φ (x, y, s)) (Set.Icc 0 T) t| ≤ Mt2)
    (hMt3 : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc 0 T,
      |iteratedDerivWithin 3 (fun s ↦ φ (x, y, s)) (Set.Icc 0 T) t| ≤ Mt3)
    (hMx2 : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc 0 T,
      |iteratedDerivWithin 2 (fun ξ ↦ φ (ξ, y, t)) (Set.Icc 0 LΩ) x| ≤ Mx2)
    (hMy2 : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc 0 T,
      |iteratedDerivWithin 2 (fun η ↦ φ (x, η, t)) (Set.Icc 0 LΩ) y| ≤ My2)
    (hMx4 : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc 0 T,
      |iteratedDerivWithin 4 (fun ξ ↦ φ (ξ, y, t)) (Set.Icc 0 LΩ) x| ≤ Mx4)
    (hMy4 : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc 0 T,
      |iteratedDerivWithin 4 (fun η ↦ φ (x, η, t)) (Set.Icc 0 LΩ) y| ≤ My4)
    (hMt2Lap : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc 0 T,
      |iteratedDerivWithin 2 (fun s ↦ laplacianWithinφ φ LΩ x y s) (Set.Icc 0 T) t| ≤ Mt2Lap)
    {Φn Φhalf Φnext : Fin M × Fin M → ℝ}
    (hΦn_mbp : NumericalAnalysis.gridLinftyNorm Φn ≤ 1)
    (hΦhalf_mbp : NumericalAnalysis.gridLinftyNorm Φhalf ≤ 1)
    (n : Fin N)
    (hcn : IsCNStep M (LΩ / (M : ℝ)) ε mob S₁ S₂ (pt.step n) Φn Φhalf Φnext) :
    NumericalAnalysis.gridLinftyNorm
        (Φnext - exactGrid M (LΩ / (M : ℝ)) φ (pt.nodes n.succ)) ≤
      (1 + (S₁ / 2 + S₂ * T + (S₁ + 2 * L + M₁ * (2 * ε ^ 2 * (Mx2 + My2) + 1)) *
          (1 + (S₁ + 2 * L + M₁ * (2 * ε ^ 2 * (Mx2 + My2) + 1)) * T / 2)) * pt.step n) *
          NumericalAnalysis.gridLinftyNorm
            (Φn - exactGrid M (LΩ / (M : ℝ)) φ (pt.nodes n.castSucc)) +
        max ((S₁ + 2 * L + M₁ * (2 * ε ^ 2 * (Mx2 + My2) + 1)) *
              ((S₁ + 2 * L + M₁ * (2 * ε ^ 2 * (Mx2 + My2) + 1)) * Mt1 / 4 + Mt2 / 8) +
              (S₁ * Mt2 / 8 + S₂ * Mt1 + Mt3 / 24 + L * ε ^ 2 * (Mt2Lap / 8)))
            ((S₁ + 2 * L + M₁ * (2 * ε ^ 2 * (Mx2 + My2) + 1)) *
              (L * ε ^ 2 * (max Mx4 My4 / 12) * T) + L * ε ^ 2 * (max Mx4 My4 / 6)) *
          pt.step n * (pt.maxStep ^ 2 + (LΩ / (M : ℝ)) ^ 2) := by
  set h : ℝ := LΩ / (M : ℝ); set C₃ : ℝ := 2 * ε ^ 2 * (Mx2 + My2) + 1
  set C₄ : ℝ := S₁ / 2 + S₂ * T; set C₅ : ℝ := S₁ + 2 * L + M₁ * C₃
  set C₆ : ℝ := S₁ * Mt2 / 8 + S₂ * Mt1 + Mt3 / 24 + L * ε ^ 2 * (Mt2Lap / 8)
  set C₇ : ℝ := 1 + C₅ * T / 2; set C₈ : ℝ := C₅ * Mt1 / 4 + Mt2 / 8
  set K_half : ℝ := L * ε ^ 2 * (max Mx4 My4 / 12) * T
  set K_full : ℝ := L * ε ^ 2 * (max Mx4 My4 / 6)
  set C₂ : ℝ := C₄ + C₅ * C₇; set C_err : ℝ := max (C₅ * C₈ + C₆) (C₅ * K_half + K_full)
  set τ : ℝ := pt.step n; have hτ : 0 < τ := pt.step_pos n
  set Φ0 : Fin M × Fin M → ℝ := exactGrid M h φ (pt.nodes n.castSucc)
  set Φmid : Fin M × Fin M → ℝ := exactGrid M h φ (pt.midpoint n)
  set Φ1 : Fin M × Fin M → ℝ := exactGrid M h φ (pt.nodes n.succ)
  set e0 : Fin M × Fin M → ℝ := Φn - Φ0; set ehalf : Fin M × Fin M → ℝ := Φhalf - Φmid
  set e1 : Fin M × Fin M → ℝ := Φnext - Φ1
  have hΦmid_mbp := gridLinftyNorm_exactGrid_le_one hφ.LΩ_pos
    (fun x hx y hy ↦
      hmbp x hx y hy _ (Set.Ioo_subset_Icc_self (pt.midpoint_mem_Ioo_terminal n))) M
  have hΦhalf_mem : ∀ p, Φhalf p ∈ Set.Icc (-1 : ℝ) 1 := fun p ↦
    abs_le.1 ((NumericalAnalysis.abs_apply_le_gridLinftyNorm Φhalf p).trans hΦhalf_mbp)
  have hΦmid_mem : ∀ p, Φmid p ∈ Set.Icc (-1 : ℝ) 1 := fun p ↦
    abs_le.1 ((NumericalAnalysis.abs_apply_le_gridLinftyNorm Φmid p).trans hΦmid_mbp)
  have hw_nn : ∀ p, 0 ≤ (1 / 2 : ℝ) * mob (Φhalf p) := fun p ↦
    mul_nonneg (by norm_num) (hmob_pos (Φhalf p) (hΦhalf_mem p)).le
  have hw_le : ∀ p, (1 / 2 : ℝ) * mob (Φhalf p) ≤ (1 / 2 : ℝ) * L := fun p ↦
    mul_le_mul_of_nonneg_left (hL (Φhalf p) (hΦhalf_mem p)) (by norm_num)
  have hM₁_nn := nonneg_of_lipschitz_Icc hM₁
  have hMt1_nn := nonneg_of_box_bound hφ.LΩ_pos hφ.T_pos hMt1
  have hMt2_nn := nonneg_of_box_bound hφ.LΩ_pos hφ.T_pos hMt2
  have hMt3_nn := nonneg_of_box_bound hφ.LΩ_pos hφ.T_pos hMt3
  have hMx2_nn := nonneg_of_box_bound hφ.LΩ_pos hφ.T_pos hMx2
  have hMy2_nn := nonneg_of_box_bound hφ.LΩ_pos hφ.T_pos hMy2
  have hMx4_nn := nonneg_of_box_bound hφ.LΩ_pos hφ.T_pos hMx4
  have hMt2Lap_nn := nonneg_of_box_bound hφ.LΩ_pos hφ.T_pos hMt2Lap
  have hL_nn : 0 ≤ L := by linarith [hw_nn (⟨0, hM⟩, ⟨0, hM⟩), hw_le (⟨0, hM⟩, ⟨0, hM⟩)]
  have hT_nn := hφ.T_pos.le; have hM4_nn := le_trans hMx4_nn (le_max_left Mx4 My4)
  have he0_nn := NumericalAnalysis.gridLinftyNorm_nonneg e0
  have hehalf_nn := NumericalAnalysis.gridLinftyNorm_nonneg ehalf
  have hC₃_nn : 0 ≤ C₃ := by dsimp only [C₃]; positivity
  have hC₅_nn : 0 ≤ C₅ := by dsimp only [C₅]; positivity
  let a : ℝ := 1 / τ + S₁ / 2 + S₂ * τ; have ha : 0 < a := by positivity
  let w : Fin M × Fin M → ℝ := fun p ↦ (1 / 2 : ℝ) * mob (Φhalf p)
  let B : Matrix (Fin M × Fin M) (Fin M × Fin M) ℝ := weightedNeumannMatrix M h ε w
  let qdiag : ℝ := 1 / τ - S₁ / 2 + S₂ * τ
  let Q : Matrix (Fin M × Fin M) (Fin M × Fin M) ℝ :=
    qdiag • (1 : Matrix (Fin M × Fin M) (Fin M × Fin M) ℝ) + B
  have hcoerc := mmatrix_linfty_coercivity (weightedNeumannMatrix_diag_nonpos M h ε hw_nn)
    (weightedNeumannMatrix_diagDom M h ε hw_nn) ha e1
  have hdiag_Q : 2 * L * ε ^ 2 / h ^ 2 ≤ qdiag := qdiag_ge_of_S2 hτ hS₂
  have hq_nn : 0 ≤ qdiag := le_trans (by positivity) hdiag_Q
  have hQ_bd := qMatrix_mulVec_linfty_le hM hw_nn hw_le hdiag_Q (U := e0)
  have hlap1 := gridLinftyNorm_laplacian_exactGrid_le hφ hMx2 hMy2 hM (pt.nodes_mem_Icc n.succ)
  have hlap0 := gridLinftyNorm_laplacian_exactGrid_le hφ hMx2 hMy2 hM (pt.nodes_mem_Icc n.castSucc)
  have hlap_avg : NumericalAnalysis.gridLinftyNorm
      (NumericalAnalysis.neumannLaplacian2DApply M h ((1 / 2 : ℝ) • (Φ1 + Φ0))) ≤
      2 * (Mx2 + My2) := by
    rw [NumericalAnalysis.neumannLaplacian2DApply_smul,
      NumericalAnalysis.neumannLaplacian2DApply_add, NumericalAnalysis.gridLinftyNorm_smul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [NumericalAnalysis.gridLinftyNorm_add_le
      (NumericalAnalysis.neumannLaplacian2DApply M h Φ1)
      (NumericalAnalysis.neumannLaplacian2DApply M h Φ0)]
  have hT3 := gridLinftyNorm_truncErr3_le hφ hreg hMt3_nn hMt3 M pt n
  have hT4 := gridLinftyNorm_truncErr4_le hφ hreg hmbp hmob_diff hmob_pos hMx4_nn hMt2Lap_nn
    hMx4 hMy4 hMt2Lap hM pt n
  have hrow_eq : ∀ p : Fin M × Fin M, ((a • (1 : Matrix _ _ ℝ) - B) *ᵥ e1) p =
      (Q *ᵥ e0) p + S₁ * ehalf p +
        S₁ * (Φmid p - (Φ1 p + Φ0 p) / 2) - S₂ * τ * (Φ1 p - Φ0 p) -
        mob (Φhalf p) * (doubleWellDeriv (Φhalf p) - doubleWellDeriv (Φmid p)) -
        (mob (Φhalf p) - mob (Φmid p)) *
          (-ε ^ 2 * NumericalAnalysis.neumannLaplacian2DApply M h ((1 / 2 : ℝ) • (Φ1 + Φ0)) p +
            doubleWellDeriv (Φmid p)) +
        truncErr3 LΩ T M φ pt n p - mob (Φmid p) * truncErr4 LΩ M ε φ pt n p := by
    intro p
    have hQe0 : (Q *ᵥ e0) p = qdiag * e0 p + (B *ᵥ e0) p := by
      simp only [Q, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, hQe0, weightedNeumannMatrix_mulVec_eq, weightedNeumannMatrix_mulVec_eq]
    have h1 := hcn.2 p; have h2 := exactGrid_cn_identity hφ M pt n p
    dsimp only at h2; rw [allenCahnReaction_def] at h1 h2
    rw [show NumericalAnalysis.neumannLaplacian2DApply M h e1 p =
        NumericalAnalysis.neumannLaplacian2DApply M h Φnext p -
          NumericalAnalysis.neumannLaplacian2DApply M h Φ1 p from by
      rw [show e1 = Φnext - Φ1 from rfl, NumericalAnalysis.neumannLaplacian2DApply_sub]; rfl,
      show NumericalAnalysis.neumannLaplacian2DApply M h e0 p =
        NumericalAnalysis.neumannLaplacian2DApply M h Φn p -
          NumericalAnalysis.neumannLaplacian2DApply M h Φ0 p from by
      rw [show e0 = Φn - Φ0 from rfl, NumericalAnalysis.neumannLaplacian2DApply_sub]; rfl]
    have havg1 : NumericalAnalysis.neumannLaplacian2DApply M h ((1 / 2 : ℝ) • (Φnext + Φn)) p =
        (1 / 2 : ℝ) * (NumericalAnalysis.neumannLaplacian2DApply M h Φnext p +
          NumericalAnalysis.neumannLaplacian2DApply M h Φn p) := by
      rw [NumericalAnalysis.neumannLaplacian2DApply_smul,
        NumericalAnalysis.neumannLaplacian2DApply_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    have havg2 : NumericalAnalysis.neumannLaplacian2DApply M h ((1 / 2 : ℝ) • (Φ1 + Φ0)) p =
        (1 / 2 : ℝ) * (NumericalAnalysis.neumannLaplacian2DApply M h Φ1 p +
          NumericalAnalysis.neumannLaplacian2DApply M h Φ0 p) := by
      rw [NumericalAnalysis.neumannLaplacian2DApply_smul,
        NumericalAnalysis.neumannLaplacian2DApply_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    dsimp only [a, qdiag, w, e0, ehalf, e1, h, Φ0, Φmid, Φ1] at h1 h2 havg1 havg2 ⊢
    rw [havg1] at h1; rw [havg2] at h2 ⊢
    have h1' : (1 / τ + S₁ / 2 + S₂ * τ) * Φnext p -
        ε ^ 2 * ((1 / 2 : ℝ) * mob (Φhalf p)) *
          NumericalAnalysis.neumannLaplacian2DApply M (LΩ / (M : ℝ)) Φnext p =
        (1 / τ - S₁ / 2 + S₂ * τ) * Φn p +
          ε ^ 2 * ((1 / 2 : ℝ) * mob (Φhalf p)) *
            NumericalAnalysis.neumannLaplacian2DApply M (LΩ / (M : ℝ)) Φn p +
          S₁ * Φhalf p - mob (Φhalf p) * doubleWellDeriv (Φhalf p) := by
      linarith [show (Φnext p - Φn p) / τ = (1 / τ) * (Φnext p - Φn p) by ring]
    have h2' : (1 / τ) * exactGrid M (LΩ / (M : ℝ)) φ (pt.nodes n.succ) p =
        (1 / τ) * exactGrid M (LΩ / (M : ℝ)) φ (pt.nodes n.castSucc) p +
        ε ^ 2 * mob (exactGrid M (LΩ / (M : ℝ)) φ (pt.midpoint n) p) * ((1 / 2 : ℝ) *
          (NumericalAnalysis.neumannLaplacian2DApply M (LΩ / (M : ℝ))
              (exactGrid M (LΩ / (M : ℝ)) φ (pt.nodes n.succ)) p +
            NumericalAnalysis.neumannLaplacian2DApply M (LΩ / (M : ℝ))
              (exactGrid M (LΩ / (M : ℝ)) φ (pt.nodes n.castSucc)) p)) -
        mob (exactGrid M (LΩ / (M : ℝ)) φ (pt.midpoint n) p) *
          doubleWellDeriv (exactGrid M (LΩ / (M : ℝ)) φ (pt.midpoint n) p) -
        truncErr3 LΩ T M φ pt n p +
        mob (exactGrid M (LΩ / (M : ℝ)) φ (pt.midpoint n) p) * truncErr4 LΩ M ε φ pt n p := by
      linarith [show (exactGrid M (LΩ / (M : ℝ)) φ (pt.nodes n.succ) p -
        exactGrid M (LΩ / (M : ℝ)) φ (pt.nodes n.castSucc) p) / τ =
        (1 / τ) * (exactGrid M (LΩ / (M : ℝ)) φ (pt.nodes n.succ) p -
          exactGrid M (LΩ / (M : ℝ)) φ (pt.nodes n.castSucc) p) by ring]
    simp only [Pi.sub_apply]; linear_combination h1' - h2'
  have hrhs_bd : NumericalAnalysis.gridLinftyNorm ((a • (1 : Matrix _ _ ℝ) - B) *ᵥ e1) ≤
      qdiag * NumericalAnalysis.gridLinftyNorm e0 +
        C₅ * NumericalAnalysis.gridLinftyNorm ehalf + C₆ * τ ^ 2 + K_full * h ^ 2 := by
    rw [NumericalAnalysis.gridLinftyNorm_le_iff (by dsimp only [C₆, K_full]; positivity)]
    intro p; rw [hrow_eq p]
    have ht1 := (NumericalAnalysis.abs_apply_le_gridLinftyNorm (Q *ᵥ e0) p).trans hQ_bd
    have ht2 : |S₁ * ehalf p| ≤ S₁ * NumericalAnalysis.gridLinftyNorm ehalf := by
      rw [abs_mul, abs_of_nonneg hS₁_nn]
      exact mul_le_mul_of_nonneg_left (NumericalAnalysis.abs_apply_le_gridLinftyNorm ehalf p) hS₁_nn
    have ht3 : |S₁ * (Φmid p - (Φ1 p + Φ0 p) / 2)| ≤ (S₁ * Mt2 / 8) * τ ^ 2 := by
      rw [abs_mul, abs_of_nonneg hS₁_nn]
      calc S₁ * |Φmid p - (Φ1 p + Φ0 p) / 2| ≤ S₁ * ((1 / 8 : ℝ) * Mt2 * τ ^ 2) :=
            mul_le_mul_of_nonneg_left
              (exactGrid_midpoint_avg_second_diff_le hφ hMt2 M pt n p) hS₁_nn
        _ = (S₁ * Mt2 / 8) * τ ^ 2 := by ring
    have ht4 : |S₂ * τ * (Φ1 p - Φ0 p)| ≤ (S₂ * Mt1) * τ ^ 2 := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg hS₂_nn hτ.le)]
      calc S₂ * τ * |Φ1 p - Φ0 p| ≤ S₂ * τ * (Mt1 * τ) :=
            mul_le_mul_of_nonneg_left (exactGrid_fullStep_diff_le hφ hMt1 M pt n p)
              (mul_nonneg hS₂_nn hτ.le)
        _ = (S₂ * Mt1) * τ ^ 2 := by ring
    have hnl' : |mob (Φhalf p) * (doubleWellDeriv (Φhalf p) - doubleWellDeriv (Φmid p))| +
        |(mob (Φhalf p) - mob (Φmid p)) *
          (-ε ^ 2 * NumericalAnalysis.neumannLaplacian2DApply M h ((1 / 2 : ℝ) • (Φ1 + Φ0)) p +
            doubleWellDeriv (Φmid p))| ≤
        (2 * L + M₁ * C₃) * NumericalAnalysis.gridLinftyNorm ehalf :=
      (nonlinear_mobility_term_le hL_nn hM₁_nn hL hM₁ (hΦhalf_mem p) (hΦmid_mem p)
        (hmob_pos _ (hΦhalf_mem p)).le
        ((NumericalAnalysis.abs_apply_le_gridLinftyNorm _ p).trans hlap_avg)).trans
        (mul_le_mul_of_nonneg_left (NumericalAnalysis.abs_apply_le_gridLinftyNorm ehalf p)
          (by positivity))
    have ht7 : |truncErr3 LΩ T M φ pt n p| ≤ (Mt3 / 24) * τ ^ 2 := by
      linarith [(NumericalAnalysis.abs_apply_le_gridLinftyNorm _ p).trans hT3]
    have ht8 : |mob (Φmid p) * truncErr4 LΩ M ε φ pt n p| ≤
        (L * ε ^ 2 * (Mt2Lap / 8)) * τ ^ 2 + K_full * h ^ 2 := by
      rw [abs_mul, abs_of_pos (hmob_pos _ (hΦmid_mem p))]
      calc mob (Φmid p) * |truncErr4 LΩ M ε φ pt n p|
          ≤ L * (ε ^ 2 * ((Mt2Lap / 8) * τ ^ 2 + (max Mx4 My4 / 6) * h ^ 2)) :=
            mul_le_mul (hL _ (hΦmid_mem p))
              ((NumericalAnalysis.abs_apply_le_gridLinftyNorm _ p).trans hT4) (abs_nonneg _) hL_nn
        _ = (L * ε ^ 2 * (Mt2Lap / 8)) * τ ^ 2 + K_full * h ^ 2 := by dsimp only [K_full]; ring
    have htri := abs_sub8_le ((Q *ᵥ e0) p) (S₁ * ehalf p)
      (S₁ * (Φmid p - (Φ1 p + Φ0 p) / 2)) (S₂ * τ * (Φ1 p - Φ0 p))
      (mob (Φhalf p) * (doubleWellDeriv (Φhalf p) - doubleWellDeriv (Φmid p)))
      ((mob (Φhalf p) - mob (Φmid p)) *
        (-ε ^ 2 * NumericalAnalysis.neumannLaplacian2DApply M h ((1 / 2 : ℝ) • (Φ1 + Φ0)) p +
          doubleWellDeriv (Φmid p)))
      (truncErr3 LΩ T M φ pt n p) (mob (Φmid p) * truncErr4 LΩ M ε φ pt n p)
    have hsum_alg : qdiag * NumericalAnalysis.gridLinftyNorm e0 +
        S₁ * NumericalAnalysis.gridLinftyNorm ehalf +
        (S₁ * Mt2 / 8) * τ ^ 2 + (S₂ * Mt1) * τ ^ 2 +
        (2 * L + M₁ * C₃) * NumericalAnalysis.gridLinftyNorm ehalf +
        (Mt3 / 24) * τ ^ 2 + ((L * ε ^ 2 * (Mt2Lap / 8)) * τ ^ 2 + K_full * h ^ 2) =
        qdiag * NumericalAnalysis.gridLinftyNorm e0 +
          C₅ * NumericalAnalysis.gridLinftyNorm ehalf + C₆ * τ ^ 2 + K_full * h ^ 2 := by
      dsimp only [C₅, C₆]; ring
    linarith
  have hhalf : NumericalAnalysis.gridLinftyNorm ehalf ≤
      C₇ * NumericalAnalysis.gridLinftyNorm e0 + C₈ * τ ^ 2 + K_half * h ^ 2 :=
    halfStep_error_linfty_le hM pt hS₁_nn hmob_diff hmob_pos hL hM₁ hφ hreg hmbp
      hMt1 hMt2 hMx2 hMy2 hMx4 hMy4 hΦn_mbp n hcn.1
  have h1τ_bd : (1 / τ) * NumericalAnalysis.gridLinftyNorm e1 ≤
      a * NumericalAnalysis.gridLinftyNorm e1 :=
    mul_le_mul_of_nonneg_right (by dsimp only [a]; nlinarith [hS₁_nn, hS₂_nn, hτ])
      (NumericalAnalysis.gridLinftyNorm_nonneg e1)
  have hq_le : qdiag ≤ 1 / τ + C₄ := by
    have hS₂τ := mul_le_mul_of_nonneg_left (step_le_terminal pt n) hS₂_nn
    dsimp only [qdiag, C₄]; linarith
  have hq_e0 := mul_le_mul_of_nonneg_right hq_le he0_nn
  have hcomb_e1 : (1 / τ) * NumericalAnalysis.gridLinftyNorm e1 ≤
      (1 / τ + C₂) * NumericalAnalysis.gridLinftyNorm e0 +
        (C₅ * C₈ + C₆) * τ ^ 2 + (C₅ * K_half + K_full) * h ^ 2 := by
    have h1 := h1τ_bd.trans (hcoerc.trans hrhs_bd)
    have h2 := mul_le_mul_of_nonneg_left hhalf hC₅_nn
    have halg : (1 / τ + C₄) * NumericalAnalysis.gridLinftyNorm e0 +
        C₅ * (C₇ * NumericalAnalysis.gridLinftyNorm e0 + C₈ * τ ^ 2 + K_half * h ^ 2) +
        C₆ * τ ^ 2 + K_full * h ^ 2 =
        (1 / τ + C₂) * NumericalAnalysis.gridLinftyNorm e0 +
          (C₅ * C₈ + C₆) * τ ^ 2 + (C₅ * K_half + K_full) * h ^ 2 := by
      dsimp only [C₂]; ring
    linarith
  clear Q B w qdiag a hQ_bd hrhs_bd hrow_eq ha hdiag_Q hq_nn h1τ_bd hq_le hq_e0 hcoerc
  have hτ_max : τ ^ 2 ≤ pt.maxStep ^ 2 := pow_le_pow_left₀ hτ.le (pt.step_le_maxStep n) 2
  have hC_err_1 : C₅ * C₈ + C₆ ≤ C_err := le_max_left _ _
  have hC_err_2 : C₅ * K_half + K_full ≤ C_err := le_max_right _ _
  have hC_err_nn : 0 ≤ C_err := le_trans (by dsimp only [C₆, C₈]; positivity) hC_err_1
  have herr_quad : (C₅ * C₈ + C₆) * τ ^ 2 + (C₅ * K_half + K_full) * h ^ 2 ≤
      C_err * (pt.maxStep ^ 2 + h ^ 2) := by
    calc (C₅ * C₈ + C₆) * τ ^ 2 + (C₅ * K_half + K_full) * h ^ 2
        ≤ C_err * τ ^ 2 + C_err * h ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_right hC_err_1 (sq_nonneg τ))
            (mul_le_mul_of_nonneg_right hC_err_2 (sq_nonneg h))
      _ ≤ C_err * pt.maxStep ^ 2 + C_err * h ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left hτ_max hC_err_nn) le_rfl
      _ = C_err * (pt.maxStep ^ 2 + h ^ 2) := by ring
  have hmul_τ := mul_le_mul_of_nonneg_left (by linarith :
    (1 / τ) * NumericalAnalysis.gridLinftyNorm e1 ≤
      (1 / τ + C₂) * NumericalAnalysis.gridLinftyNorm e0 + C_err * (pt.maxStep ^ 2 + h ^ 2)) hτ.le
  have hlhs_τ : τ * ((1 / τ) * NumericalAnalysis.gridLinftyNorm e1) =
      NumericalAnalysis.gridLinftyNorm e1 := by
    rw [← mul_assoc, mul_one_div_cancel hτ.ne', one_mul]
  have hrhs_τ : τ * ((1 / τ + C₂) * NumericalAnalysis.gridLinftyNorm e0 +
        C_err * (pt.maxStep ^ 2 + h ^ 2)) =
      (1 + C₂ * τ) * NumericalAnalysis.gridLinftyNorm e0 +
        C_err * τ * (pt.maxStep ^ 2 + h ^ 2) := by
    rw [mul_add, ← mul_assoc, mul_add, mul_one_div_cancel hτ.ne']; ring
  dsimp only [e1, Φ1, e0, Φ0, C_err, C₂, K_full, K_half, C₈, C₇, C₆, C₅, C₄, C₃]
    at hmul_τ hlhs_τ hrhs_τ ⊢
  linarith

/-! ### 3. Discrete $\ell^\infty$ Error Estimate (Theorem 3.3 / `\label{th3}`) -/

private lemma sum_steps_range_le {T : ℝ} {N : ℕ} (pt : TimePartition T N) {m : ℕ} (hm : m ≤ N) :
    (∑ k ∈ Finset.range m, if hk : k < N then pt.step ⟨k, hk⟩ else 0) ≤ T := by
  have hsum_N : (∑ k ∈ Finset.range N, if hk : k < N then pt.step ⟨k, hk⟩ else 0) = T := by
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ if hk : k < N then pt.step ⟨k, hk⟩ else 0)]
    rw [Finset.sum_congr rfl fun i _ ↦ dite_eq_left i.isLt, pt.sum_steps_eq]
  calc (∑ k ∈ Finset.range m, if hk : k < N then pt.step ⟨k, hk⟩ else 0)
      ≤ ∑ k ∈ Finset.range N, if hk : k < N then pt.step ⟨k, hk⟩ else 0 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm) fun k _ _ ↦ by
          split_ifs with hk
          · exact (pt.step_pos ⟨k, hk⟩).le
          · exact le_rfl
    _ = T := hsum_N

/-- Partial sum of non-negative weighted local time steps `c * τ_{k+1}` over `k < n ≤ N` is bounded
above by `c * T`. -/
lemma sum_step_mul_le {T c : ℝ} {N : ℕ} (pt : TimePartition T N) (hc : 0 ≤ c)
    {n : ℕ} (hn : n ≤ N) :
    (∑ k ∈ Finset.range n, if hk : k < N then c * pt.step ⟨k, hk⟩ else 0) ≤ c * T := by
  have heq : (∑ k ∈ Finset.range n, if hk : k < N then c * pt.step ⟨k, hk⟩ else 0) =
      c * ∑ k ∈ Finset.range n, if hk : k < N then pt.step ⟨k, hk⟩ else 0 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_; split_ifs <;> ring
  rw [heq]; exact mul_le_mul_of_nonneg_left (sum_steps_range_le pt hn) hc

/-- Discrete $\ell^\infty$ error estimate for the linear doubly stabilized Crank–Nicolson scheme
with general $C^1(\mathbb{R})$ mobility across all discrete time levels `0 ≤ n ≤ N`, with fixed-`S₂`
constants `C₁, C₂ ≥ 0` uniform across all temporal partitions `pt` and spatial meshes `M`
satisfying `(S₁ / 4 + L * ε^2 / (LΩ / M)^2)^2 ≤ S₂`. -/
theorem generalMobility_Linfty_error_estimate_le
    {LΩ T ε : ℝ} {mob : ℝ → ℝ} {S₁ S₂ L : ℝ} {φ : ℝ × ℝ × ℝ → ℝ}
    (hmob_diff : ContDiff ℝ 1 mob)
    (hmob_pos : ∀ ρ ∈ Set.Icc (-1 : ℝ) 1, 0 < mob ρ)
    (hL : ∀ ρ ∈ Set.Icc (-1 : ℝ) 1, mob ρ ≤ L)
    (hS₁ : ∀ ρ ∈ Set.Icc (-1 : ℝ) 1,
      derivWithin mob (Set.Icc (-1 : ℝ) 1) ρ * doubleWellDeriv ρ +
        mob ρ * doubleWellSecondDeriv ρ ≤ S₁)
    (hφ : IsAllenCahnSolution LΩ T ε mob φ)
    (hreg : HasSection3Regularity LΩ T φ)
    (hinit_mbp : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, |φ (x, y, 0)| ≤ 1) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ {M N : ℕ}, 0 < M → ∀ (pt : TimePartition T N),
        (S₁ / 4 + L * ε ^ 2 / (LΩ / (M : ℝ)) ^ 2) ^ 2 ≤ S₂ →
        ∀ {Φ Φhalf : ℕ → Fin M × Fin M → ℝ},
          Φ 0 = exactGrid M (LΩ / (M : ℝ)) φ 0 →
          IsCNTrajectory LΩ T ε M mob S₁ S₂ pt Φ Φhalf →
          ∀ (n : ℕ) (hn : n ≤ N),
            NumericalAnalysis.gridLinftyNorm
                (Φ n - exactGrid M (LΩ / (M : ℝ)) φ (pt.nodes ⟨n, Nat.lt_succ_of_le hn⟩)) ≤
              C₁ * Real.exp (C₂ * T) * (pt.maxStep ^ 2 + (LΩ / (M : ℝ)) ^ 2) := by
  by_cases hS₂_neg : S₂ < 0
  · refine ⟨0, 0, le_rfl, le_rfl, fun {M N} _ _ hS₂ _ _ _ _ _ _ ↦ ?_⟩
    exfalso; linarith [sq_nonneg (S₁ / 4 + L * ε ^ 2 / (LΩ / (M : ℝ)) ^ 2)]
  · have hS₂_nn : 0 ≤ S₂ := not_lt.1 hS₂_neg
    have hmob_on : ContDiffOn ℝ 1 mob (Set.Icc (-1 : ℝ) 1) := hmob_diff.contDiffOn
    have hmbp : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc 0 T, |φ (x, y, t)| ≤ 1 :=
      hφ.abs_le_one_of_init hmob_diff.continuous.continuousAt hmob_diff.continuous.continuousAt
        (hmob_pos 1 ⟨by norm_num, le_rfl⟩) (hmob_pos (-1) ⟨le_rfl, by norm_num⟩) hinit_mbp
    obtain ⟨hS₁_nn, _⟩ := abs_stabilizer_sub_allenCahnReaction_le hmob_on hS₁
    obtain ⟨M₁, hM₁_nn, hM₁⟩ := exists_lipschitz_on_Icc_of_contDiffOn hmob_on
    obtain ⟨Mt1, Mt2, Mt3, Mx2, My2, Mx4, My4, Mt2Lap,
      hMt1_nn, hMt2_nn, hMt3_nn, hMx2_nn, hMy2_nn, hMx4_nn, _hMy4_nn, hMt2Lap_nn, hbounds⟩ :=
      hφ.exists_derivative_bounds hreg
    have hL_nn : 0 ≤ L :=
      le_trans (hmob_pos 0 ⟨by norm_num, by norm_num⟩).le (hL 0 ⟨by norm_num, by norm_num⟩)
    have hT_nn := hφ.T_pos.le; have hM4_nn := le_trans hMx4_nn (le_max_left Mx4 My4)
    let C₃ : ℝ := 2 * ε ^ 2 * (Mx2 + My2) + 1; let C₄ : ℝ := S₁ / 2 + S₂ * T
    let C₅ : ℝ := S₁ + 2 * L + M₁ * C₃
    let C₆ : ℝ := S₁ * Mt2 / 8 + S₂ * Mt1 + Mt3 / 24 + L * ε ^ 2 * (Mt2Lap / 8)
    let C₇ : ℝ := 1 + C₅ * T / 2; let C₈ : ℝ := C₅ * Mt1 / 4 + Mt2 / 8
    let K_half : ℝ := L * ε ^ 2 * (max Mx4 My4 / 12) * T
    let K_full : ℝ := L * ε ^ 2 * (max Mx4 My4 / 6)
    let C₂ : ℝ := C₄ + C₅ * C₇; let C_err : ℝ := max (C₅ * C₈ + C₆) (C₅ * K_half + K_full)
    have hC₃_nn : 0 ≤ C₃ := by dsimp only [C₃]; positivity
    have hC₅_nn : 0 ≤ C₅ := by dsimp only [C₅]; positivity
    have hC₆_nn : 0 ≤ C₆ := by dsimp only [C₆]; positivity
    have hC₇_nn : 0 ≤ C₇ := by dsimp only [C₇]; positivity
    have hC₈_nn : 0 ≤ C₈ := by dsimp only [C₈]; positivity
    have hC₂_nn : 0 ≤ C₂ := by dsimp only [C₂, C₄]; positivity
    have hC_err_nn : 0 ≤ C_err := le_trans (by positivity : 0 ≤ C₅ * C₈ + C₆) (le_max_left _ _)
    refine ⟨C_err * T, C₂, mul_nonneg hC_err_nn hT_nn, hC₂_nn, ?_⟩
    intro M N hM pt hS₂ Φ Φhalf hinit htraj n hn
    set h : ℝ := LΩ / (M : ℝ)
    have hΦ0_mbp : NumericalAnalysis.gridLinftyNorm (Φ 0) ≤ 1 := by
      rw [hinit]; exact gridLinftyNorm_exactGrid_le_one hφ.LΩ_pos hinit_mbp M
    obtain ⟨hΦ_mbp, hΦhalf_mbp⟩ := cn_mbp_unconditional pt hφ.LΩ_pos hM
      hmob_on (fun ρ hρ ↦ (hmob_pos ρ hρ).le) hS₁ hL hS₂ hΦ0_mbp htraj
    let u : ℕ → ℝ := fun k ↦ if hk : k ≤ N then
      NumericalAnalysis.gridLinftyNorm
        (Φ k - exactGrid M h φ (pt.nodes ⟨k, Nat.lt_succ_of_le hk⟩)) else 0
    let a : ℕ → ℝ := fun k ↦ if hk : k < N then C₂ * pt.step ⟨k, hk⟩ else 0
    let b : ℕ → ℝ := fun k ↦
      if hk : k < N then (C_err * (pt.maxStep ^ 2 + h ^ 2)) * pt.step ⟨k, hk⟩ else 0
    have hu0 : 0 ≤ u 0 := by
      dsimp only [u]; rw [dite_eq_left (Nat.zero_le N)]
      exact NumericalAnalysis.gridLinftyNorm_nonneg _
    have hu0_eq : u 0 = 0 := by
      dsimp only [u]; rw [dite_eq_left (Nat.zero_le N)]
      have hz : (⟨0, Nat.lt_succ_of_le (Nat.zero_le N)⟩ : Fin (N + 1)) = 0 := rfl
      rw [hz, pt.zero_eq, hinit, sub_self, NumericalAnalysis.gridLinftyNorm_zero]
    have ha_nn : ∀ k < n, 0 ≤ a k := fun k _ ↦ by
      dsimp only [a]; split_ifs with hk
      · exact mul_nonneg hC₂_nn (pt.step_pos ⟨k, hk⟩).le
      · exact le_rfl
    have hb_nn : ∀ k < n, 0 ≤ b k := fun k _ ↦ by
      dsimp only [b]; split_ifs with hk
      · exact mul_nonneg (mul_nonneg hC_err_nn (by positivity)) (pt.step_pos ⟨k, hk⟩).le
      · exact le_rfl
    have hstep : ∀ k < n, u (k + 1) ≤ (1 + a k) * u k + b k := by
      intro k hk_n
      have hk_N : k < N := Nat.lt_of_lt_of_le hk_n hn
      have hk1_N : k + 1 ≤ N := hk_N
      dsimp only [u, a, b]
      rw [dite_eq_left hk1_N, dite_eq_left (Nat.le_of_lt hk_N), dite_eq_left hk_N,
        dite_eq_left hk_N]
      have hrec : NumericalAnalysis.gridLinftyNorm
          (Φ (k + 1) - exactGrid M h φ (pt.nodes ⟨k + 1, Nat.lt_succ_of_le hk1_N⟩)) ≤
          (1 + C₂ * pt.step ⟨k, hk_N⟩) * NumericalAnalysis.gridLinftyNorm
            (Φ k - exactGrid M h φ (pt.nodes ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hk_N)⟩)) +
          C_err * pt.step ⟨k, hk_N⟩ * (pt.maxStep ^ 2 + h ^ 2) :=
        fullStep_error_linfty_le hM pt hS₁_nn hS₂_nn hmob_on hmob_pos hL hS₂ hM₁ hφ hreg hmbp
          (fun x hx y hy t ht ↦ (hbounds x hx y hy t ht).1)
          (fun x hx y hy t ht ↦ (hbounds x hx y hy t ht).2.1)
          (fun x hx y hy t ht ↦ (hbounds x hx y hy t ht).2.2.1)
          (fun x hx y hy t ht ↦ (hbounds x hx y hy t ht).2.2.2.1)
          (fun x hx y hy t ht ↦ (hbounds x hx y hy t ht).2.2.2.2.1)
          (fun x hx y hy t ht ↦ (hbounds x hx y hy t ht).2.2.2.2.2.1)
          (fun x hx y hy t ht ↦ (hbounds x hx y hy t ht).2.2.2.2.2.2.1)
          (fun x hx y hy t ht ↦ (hbounds x hx y hy t ht).2.2.2.2.2.2.2)
          (hΦ_mbp k (Nat.le_of_lt hk_N)) (hΦhalf_mbp ⟨k, hk_N⟩) ⟨k, hk_N⟩ (htraj ⟨k, hk_N⟩)
      linarith [show C_err * pt.step ⟨k, hk_N⟩ * (pt.maxStep ^ 2 + h ^ 2) =
        C_err * (pt.maxStep ^ 2 + h ^ 2) * pt.step ⟨k, hk_N⟩ by ring]
    have hgr := NumericalAnalysis.discrete_gronwall_step_le hu0 ha_nn hb_nn hstep
    have hun : u n = NumericalAnalysis.gridLinftyNorm
        (Φ n - exactGrid M h φ (pt.nodes ⟨n, Nat.lt_succ_of_le hn⟩)) := dite_eq_left hn
    rw [hun, hu0_eq, zero_add] at hgr
    have hsum_a := sum_step_mul_le pt hC₂_nn hn
    have hsum_b := sum_step_mul_le pt
      (mul_nonneg hC_err_nn (by positivity : 0 ≤ pt.maxStep ^ 2 + h ^ 2)) hn
    calc NumericalAnalysis.gridLinftyNorm
            (Φ n - exactGrid M h φ (pt.nodes ⟨n, Nat.lt_succ_of_le hn⟩))
        ≤ (∑ k ∈ Finset.range n, b k) * Real.exp (∑ k ∈ Finset.range n, a k) := hgr
      _ ≤ (C_err * (pt.maxStep ^ 2 + h ^ 2) * T) * Real.exp (C₂ * T) :=
          mul_le_mul hsum_b (Real.exp_le_exp.2 hsum_a) (Real.exp_pos _).le
            (mul_nonneg (mul_nonneg hC_err_nn (by positivity)) hT_nn)
      _ = C_err * T * Real.exp (C₂ * T) * (pt.maxStep ^ 2 + h ^ 2) := by ring

/-- Discrete $\ell^\infty$ error estimate for the linear doubly stabilized Crank–Nicolson scheme
with general $C^1(\mathbb{R})$ strictly positive mobility on non-uniform temporal partitions, with
fixed-`S₂` constants `C₁, C₂ ≥ 0` uniform across all temporal partitions `pt` and admissible spatial
meshes `M`. -/
theorem generalMobility_Linfty_error_estimate
    {LΩ T ε : ℝ} {mob : ℝ → ℝ} {S₁ S₂ L : ℝ} {φ : ℝ × ℝ × ℝ → ℝ}
    (hmob_diff : ContDiff ℝ 1 mob)
    (hmob_pos : ∀ ρ ∈ Set.Icc (-1 : ℝ) 1, 0 < mob ρ)
    (hL : ∀ ρ ∈ Set.Icc (-1 : ℝ) 1, mob ρ ≤ L)
    (hS₁ : ∀ ρ ∈ Set.Icc (-1 : ℝ) 1,
      derivWithin mob (Set.Icc (-1 : ℝ) 1) ρ * doubleWellDeriv ρ +
        mob ρ * doubleWellSecondDeriv ρ ≤ S₁)
    (hφ : IsAllenCahnSolution LΩ T ε mob φ)
    (hreg : HasSection3Regularity LΩ T φ)
    (hinit_mbp : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, |φ (x, y, 0)| ≤ 1) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ {M N : ℕ}, 0 < M → ∀ (pt : TimePartition T N),
        (S₁ / 4 + L * ε ^ 2 / (LΩ / (M : ℝ)) ^ 2) ^ 2 ≤ S₂ →
        ∀ {Φ Φhalf : ℕ → Fin M × Fin M → ℝ},
          Φ 0 = exactGrid M (LΩ / (M : ℝ)) φ 0 →
          IsCNTrajectory LΩ T ε M mob S₁ S₂ pt Φ Φhalf →
          ∀ n : Fin N,
            NumericalAnalysis.gridLinftyNorm
                (Φ (n.1 + 1) - exactGrid M (LΩ / (M : ℝ)) φ (pt.nodes n.succ)) ≤
              C₁ * Real.exp (C₂ * T) * (pt.maxStep ^ 2 + (LΩ / (M : ℝ)) ^ 2) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hbound⟩ :=
    generalMobility_Linfty_error_estimate_le hmob_diff hmob_pos hL hS₁ hφ hreg hinit_mbp
  exact ⟨C₁, C₂, hC₁, hC₂, fun {M N} hM pt hS₂ {Φ Φhalf} hinit htraj n ↦
    hbound hM pt hS₂ hinit htraj (n.1 + 1) n.isLt⟩

/-- Fixed-spatial-mesh discrete $\ell^\infty$ error estimate across all discrete time levels
`0 ≤ n ≤ N` for a fixed spatial grid `M` and stabilizer `S₂`, with constants `C₁, C₂ ≥ 0` uniform
over all temporal partitions `(N, pt)` and trajectories `(Φ, Φhalf)`. -/
theorem generalMobility_Linfty_error_estimate_of_mesh_le
    {LΩ T ε : ℝ} {M : ℕ} (hM : 0 < M) {mob : ℝ → ℝ} {S₁ S₂ L : ℝ}
    {φ : ℝ × ℝ × ℝ → ℝ}
    (hmob_diff : ContDiff ℝ 1 mob)
    (hmob_pos : ∀ ρ ∈ Set.Icc (-1 : ℝ) 1, 0 < mob ρ)
    (hL : ∀ ρ ∈ Set.Icc (-1 : ℝ) 1, mob ρ ≤ L)
    (hS₁ : ∀ ρ ∈ Set.Icc (-1 : ℝ) 1,
      derivWithin mob (Set.Icc (-1 : ℝ) 1) ρ * doubleWellDeriv ρ +
        mob ρ * doubleWellSecondDeriv ρ ≤ S₁)
    (hS₂ : (S₁ / 4 + L * ε ^ 2 / (LΩ / (M : ℝ)) ^ 2) ^ 2 ≤ S₂)
    (hφ : IsAllenCahnSolution LΩ T ε mob φ)
    (hreg : HasSection3Regularity LΩ T φ)
    (hinit_mbp : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, |φ (x, y, 0)| ≤ 1) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ {N : ℕ} (pt : TimePartition T N) {Φ Φhalf : ℕ → Fin M × Fin M → ℝ},
        Φ 0 = exactGrid M (LΩ / (M : ℝ)) φ 0 →
        IsCNTrajectory LΩ T ε M mob S₁ S₂ pt Φ Φhalf →
        ∀ (n : ℕ) (hn : n ≤ N),
          NumericalAnalysis.gridLinftyNorm
              (Φ n - exactGrid M (LΩ / (M : ℝ)) φ (pt.nodes ⟨n, Nat.lt_succ_of_le hn⟩)) ≤
            C₁ * Real.exp (C₂ * T) * (pt.maxStep ^ 2 + (LΩ / (M : ℝ)) ^ 2) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hbound⟩ :=
    generalMobility_Linfty_error_estimate_le hmob_diff hmob_pos hL hS₁ hφ hreg hinit_mbp
  exact ⟨C₁, C₂, hC₁, hC₂, fun {N} pt {Φ Φhalf} hinit htraj n hn ↦
    hbound hM pt hS₂ hinit htraj n hn⟩

/-- Fixed-spatial-mesh discrete $\ell^\infty$ error estimate for a fixed spatial grid `M` and
stabilizer `S₂` across arbitrary non-uniform temporal partitions. -/
theorem generalMobility_Linfty_error_estimate_of_mesh
    {LΩ T ε : ℝ} {M : ℕ} (hM : 0 < M) {mob : ℝ → ℝ} {S₁ S₂ L : ℝ}
    {φ : ℝ × ℝ × ℝ → ℝ}
    (hmob_diff : ContDiff ℝ 1 mob)
    (hmob_pos : ∀ ρ ∈ Set.Icc (-1 : ℝ) 1, 0 < mob ρ)
    (hL : ∀ ρ ∈ Set.Icc (-1 : ℝ) 1, mob ρ ≤ L)
    (hS₁ : ∀ ρ ∈ Set.Icc (-1 : ℝ) 1,
      derivWithin mob (Set.Icc (-1 : ℝ) 1) ρ * doubleWellDeriv ρ +
        mob ρ * doubleWellSecondDeriv ρ ≤ S₁)
    (hS₂ : (S₁ / 4 + L * ε ^ 2 / (LΩ / (M : ℝ)) ^ 2) ^ 2 ≤ S₂)
    (hφ : IsAllenCahnSolution LΩ T ε mob φ)
    (hreg : HasSection3Regularity LΩ T φ)
    (hinit_mbp : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, |φ (x, y, 0)| ≤ 1) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ {N : ℕ} (pt : TimePartition T N) {Φ Φhalf : ℕ → Fin M × Fin M → ℝ},
        Φ 0 = exactGrid M (LΩ / (M : ℝ)) φ 0 →
        IsCNTrajectory LΩ T ε M mob S₁ S₂ pt Φ Φhalf →
        ∀ n : Fin N,
          NumericalAnalysis.gridLinftyNorm
              (Φ (n.1 + 1) - exactGrid M (LΩ / (M : ℝ)) φ (pt.nodes n.succ)) ≤
            C₁ * Real.exp (C₂ * T) * (pt.maxStep ^ 2 + (LΩ / (M : ℝ)) ^ 2) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hbound⟩ :=
    generalMobility_Linfty_error_estimate hmob_diff hmob_pos hL hS₁ hφ hreg hinit_mbp
  exact ⟨C₁, C₂, hC₁, hC₂, fun {N} pt {Φ Φhalf} hinit htraj n ↦
    hbound hM pt hS₂ hinit htraj n⟩

end Papers.arxiv_2310_19663

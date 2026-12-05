module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamas G. Molnar, Aaron D. Ames,
   "Safety-Critical Control with Bounded Inputs via Reduced Order Models", arXiv:2303.03247
   (v1), https://arxiv.org/abs/2303.03247v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_03247.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Counterexamples for Unguarded Lemma 2, Theorem 2, and Theorem 3

Concrete counterexamples to unguarded statements in Molnar and Ames, *Safety-Critical Control
with Bounded Inputs via Reduced Order Models* (`arXiv:2303.03247v1`):

1. **Lemma 2 without compactness (`Lemma2Counterexample`)**:
   smooth 2D system $\dot{x}_1 = -x_1 x_2^2$, $\dot{x}_2 = 0$ with $g \equiv 0$, $C^1$ backup
   closed-loop field $f + g k_{\rm b}$, $h = h_{\rm b} = x_1$, $k_{\rm b} \equiv 0$, and
   $\phi_{\rm b}(\theta, x) = (x_1 \mathrm{e}^{-\theta x_2^2}, x_2)$ on the unbounded set
   $\mathcal{S}_{\rm I}(0) = \{x_1 \ge 0\}$, where no $\alpha \in \mathcal{K}_\infty$ satisfies
   $\dot{h}(\phi_{\rm b}(0, x), k_{\rm b}(x)) \ge -\alpha(h(x))$.
2. **Theorem 2 and Theorem 3 (, $A = 0$) without a
   boundary constraint qualification (`PinchCounterexample`)**:
   smooth 3D system on $\mathbb{R}^3$ with compact convex input box $\mathcal{U} = [-25, 25]^3$,
   horizon $T = 2$, regular $0$-superlevel barriers $h, h_{\rm b}$ with
   $\mathcal{S}_{\rm b} \subseteq \mathcal{S}$, compact enlarged set $\mathcal{S}_{\rm I}(2)$,
   jointly $C^1$ backup flow $\phi_{\rm b}$ with bijective spatial Jacobian and continuous
   sensitivity gradient, and globally Lipschitz admissible controller
   $k : \mathbb{R}^3 \to \mathcal{U}$ satisfying the backup CBF inequalities for **all**
   $\alpha, \alpha_{\rm b} \in \mathcal{K}_\infty$, yet the closed-loop trajectory from the pinch
   point $x_0 = 0 \in \mathcal{S}_{\rm I}(2)$ exits $\mathcal{S}_{\rm I}(2)$ for $t > 0$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2303_03247.unboundedBackupDrift`, `unboundedBackupInput`,
  `unboundedBackupBarrier`, `unboundedBackupFlow`, `unboundedBackup_isBackupData`,
  `lemma2_false_without_compactness`: 2D unbounded counterexample to unguarded Lemma 2.
- `Papers.arxiv_2303_03247.pinchInputSet`, `pinchDrift`, `pinchInput`, `pinchFlow`,
  `pinchH`, `pinchHb`, `pinchCtrl`, `pinchTraj`, `pinchBackup_isBackupData`,
  `pinchBackup_closedLoopField_contDiff`, `pinchFlow_contDiff_and_bijective`,
  `pinchBackup_isCompact_enlargedSet`, `pinchCtrl_satisfies_backup_condition`,
  `thm2_false_without_inwardDirection`, `thm3_false_at_zero_without_inwardDirection`:
  3D compact pinch counterexample to unguarded Theorem 2 and Theorem 3 ($A = 0$).

## Source correspondence & formalization notes

- `2022_acc.tex` (`arXiv:2303.03247v1`), Section II-B and Section III-A; see
  `Papers/arxiv_2303_03247/README.md` (`## Formalization Notes`).
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Matrix.Norms.Elementwise

namespace Papers.arxiv_2303_03247

section Lemma2Counterexample

/-- Smooth drift vector field $f(x_1, x_2) = (-x_1 x_2^2, 0)^\top$ on $\mathbb{R}^2$. -/
def unboundedBackupDrift (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-(x 0) * (x 1) ^ 2, 0]

/-- Zero input matrix $g(x) = 0 \in \mathbb{R}^{2 \times 1}$. -/
def unboundedBackupInput (_ : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 1) ℝ :=
  0

/-- Safe and backup barrier function $h(x_1, x_2) = h_{\rm b}(x_1, x_2) = x_1$. -/
def unboundedBackupBarrier (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  x 0

/-- Exact global backup flow $\phi_{\rm b}(\theta, (x_1, x_2)) =
(x_1 \mathrm{e}^{-\theta x_2^2}, x_2)$ of $\dot{x} = f(x)$. -/
def unboundedBackupFlow (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 0 * Real.exp (-θ * (x 1) ^ 2), x 1]

private lemma unboundedBackupBarrier_regular : IsRegularZeroLevel unboundedBackupBarrier := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  have hclm : unboundedBackupBarrier = L := by
    ext x
    rfl
  refine ⟨?_, fun x _ hzero ↦ ?_⟩
  · rw [hclm]
    exact L.contDiff
  · rw [hclm, L.hasFDerivAt.fderiv] at hzero
    have h1 := congr_arg (fun f : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ ↦
      f (WithLp.toLp 2 ![1, 0])) hzero
    simp [L] at h1

private lemma unboundedBackupDrift_contDiff : ContDiff ℝ 1 unboundedBackupDrift := by
  let L0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let L1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have h0 : ContDiff ℝ 1 L0 := L0.contDiff
  have h1 : ContDiff ℝ 1 L1 := L1.contDiff
  have hcomp0 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ -(x 0) * (x 1) ^ 2) :=
    h0.neg.mul (h1.pow 2)
  have hcomp1 : ContDiff ℝ 1 (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) := contDiff_const
  let fLin : (ℝ × ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun p ↦ WithLp.toLp 2 ![p.1, p.2]
      map_add' := fun p q ↦ by
        ext i
        fin_cases i <;> simp
      map_smul' := fun r p ↦ by
        ext i
        fin_cases i <;> simp }
  let e : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) := fLin.toContinuousLinearMap
  have heq : unboundedBackupDrift = fun x ↦ e (-(x 0) * (x 1) ^ 2, 0) := by
    ext x i
    fin_cases i <;> rfl
  rw [heq]
  exact e.contDiff.comp (hcomp0.prodMk hcomp1)

/-- All standing assumptions of Section II-B (`IsBackupData`) hold for the 2D system
$\dot{x}_1 = -x_1 x_2^2$, $\dot{x}_2 = 0$ on the unbounded safe/backup set
$\mathcal{S}_{\rm b} = \mathcal{S} = \{x \in \mathbb{R}^2 : x_1 \ge 0\}$. -/
theorem unboundedBackup_isBackupData :
    IsBackupData unboundedBackupDrift unboundedBackupInput {0}
      unboundedBackupBarrier unboundedBackupBarrier (fun _ ↦ 0) unboundedBackupFlow := by
  refine
    { reg_h := unboundedBackupBarrier_regular
      reg_hb := unboundedBackupBarrier_regular
      subset_safe := Subset.rfl
      lip_f := unboundedBackupDrift_contDiff.locallyLipschitz
      lip_g := (LipschitzWith.const 0).locallyLipschitz
      lip_kb := (LipschitzWith.const 0).locallyLipschitz
      kb_mem_U := fun _ _ ↦ Set.mem_singleton 0
      flow_sol := fun x₀ ↦ ⟨?_, fun _ _ ↦ Set.mem_univ _, fun t _ ↦ ?_⟩
      backup_inv := fun x hx θ _ ↦ ?_ }
  · ext i
    fin_cases i <;> simp [unboundedBackupFlow]
  · have harg : HasDerivAt (fun s : ℝ ↦ -s * (x₀ 1) ^ 2) (-((x₀ 1) ^ 2)) t := by
      simpa using ((hasDerivAt_id t).neg.mul_const ((x₀ 1) ^ 2))
    have hexp : HasDerivAt (fun s : ℝ ↦ x₀ 0 * Real.exp (-s * (x₀ 1) ^ 2))
        (-(x₀ 0 * Real.exp (-t * (x₀ 1) ^ 2)) * (x₀ 1) ^ 2) t := by
      convert harg.exp.const_mul (x₀ 0) using 1
      ring
    rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhds]
    intro ε hε
    rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhds] at hexp
    filter_upwards [nhdsWithin_mono t (fun _ (hs : _ ∈ Ici 0 \ {t}) ↦ hs.2) (hexp ε hε)] with s hs
    rw [dist_eq_norm, Real.norm_eq_abs] at hs
    rw [dist_eq_norm]
    have hsq :
        ‖slope (fun τ ↦ unboundedBackupFlow τ x₀) t s -
          closedLoopField unboundedBackupDrift unboundedBackupInput (fun _ ↦ 0)
            (unboundedBackupFlow t x₀)‖ ^ 2 ≤
        |slope (fun τ ↦ x₀ 0 * Real.exp (-τ * (x₀ 1) ^ 2)) t s -
          -(x₀ 0 * Real.exp (-t * (x₀ 1) ^ 2)) * (x₀ 1) ^ 2| ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two, slope_def_module, PiLp.sub_apply, smul_eq_mul,
        unboundedBackupFlow, closedLoopField_apply, controlAffineRhs_apply, unboundedBackupDrift,
        unboundedBackupInput]
    have hle :
        ‖slope (fun τ ↦ unboundedBackupFlow τ x₀) t s -
          closedLoopField unboundedBackupDrift unboundedBackupInput (fun _ ↦ 0)
            (unboundedBackupFlow t x₀)‖ ≤
        |slope (fun τ ↦ x₀ 0 * Real.exp (-τ * (x₀ 1) ^ 2)) t s -
          -(x₀ 0 * Real.exp (-t * (x₀ 1) ^ 2)) * (x₀ 1) ^ 2| := by
      nlinarith [norm_nonneg (slope (fun τ ↦ unboundedBackupFlow τ x₀) t s -
        closedLoopField unboundedBackupDrift unboundedBackupInput (fun _ ↦ 0)
          (unboundedBackupFlow t x₀)),
        abs_nonneg (slope (fun τ ↦ x₀ 0 * Real.exp (-τ * (x₀ 1) ^ 2)) t s -
          -(x₀ 0 * Real.exp (-t * (x₀ 1) ^ 2)) * (x₀ 1) ^ 2)]
    linarith
  · simp only [mem_superlevelSet_iff, unboundedBackupBarrier, unboundedBackupFlow,
      Matrix.cons_val_zero] at hx ⊢
    exact mul_nonneg hx (Real.exp_nonneg _)

/-- **Counterexample to unguarded Lemma 2 (`lemma:backup_feasibility`)**: at horizon $T = 0$,
$\mathcal{S}_{\rm I} = \mathcal{S}_{\rm b} = \{x \in \mathbb{R}^2 : x_1 \ge 0\}$ is unbounded
(while $f + g k_{\rm b}$ is $C^1$ and all standing `IsBackupData` hypotheses hold), and on the
slice $x = (1, y) \in \mathcal{S}_{\rm I}$ we have $h(x) = 1$ while
$\dot{h}(x, k_{\rm b}(x)) = -y^2 \to -\infty$ as $y \to \infty$, so no class-$\mathcal{K}_\infty$
function $\alpha$ can satisfy $\dot{h}(\phi_{\rm b}(0, x), k_{\rm b}(x)) \ge -\alpha(h(x))$ on
$\mathcal{S}_{\rm I}$. -/
theorem lemma2_false_without_compactness :
    IsBackupData unboundedBackupDrift unboundedBackupInput {0}
      unboundedBackupBarrier unboundedBackupBarrier (fun _ ↦ 0) unboundedBackupFlow ∧
    ContDiff ℝ 1 (closedLoopField unboundedBackupDrift unboundedBackupInput (fun _ ↦ 0)) ∧
    Convex ℝ ({0} : Set (EuclideanSpace ℝ (Fin 1))) ∧
    (superlevelSet unboundedBackupBarrier).Nonempty ∧
    ¬ ∃ α α_b : ℝ → ℝ, ODE.IsClassKInf α ∧ ODE.IsClassKInf α_b ∧
      ∀ x ∈ backupEnlargedSet unboundedBackupBarrier unboundedBackupBarrier unboundedBackupFlow 0,
        (∀ θ ∈ Icc (0 : ℝ) 0,
          -(α (unboundedBackupBarrier (unboundedBackupFlow θ x))) ≤
            composedHDot unboundedBackupBarrier unboundedBackupDrift unboundedBackupInput
              unboundedBackupFlow θ x 0) ∧
        -(α_b (unboundedBackupBarrier (unboundedBackupFlow 0 x))) ≤
          composedHDot unboundedBackupBarrier unboundedBackupDrift unboundedBackupInput
            unboundedBackupFlow 0 x 0 := by
  refine ⟨unboundedBackup_isBackupData, ?_, convex_singleton 0,
    ⟨0, by simp [unboundedBackupBarrier]⟩, ?_⟩
  · rw [show closedLoopField unboundedBackupDrift unboundedBackupInput (fun _ ↦ 0) =
        unboundedBackupDrift from by
      ext x
      simp [closedLoopField_apply, controlAffineRhs_apply, unboundedBackupInput]]
    exact unboundedBackupDrift_contDiff
  rintro ⟨α, _, _, _, hbound⟩
  let y : ℝ := Real.sqrt (|α 1| + 1)
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, y]
  have hx_mem :
      x ∈ backupEnlargedSet unboundedBackupBarrier unboundedBackupBarrier
        unboundedBackupFlow 0 := by
    rw [mem_backupEnlargedSet_iff]
    refine ⟨fun θ hθ ↦ ?_, ?_⟩
    · rw [Icc_self, mem_singleton_iff] at hθ
      subst hθ
      simp [unboundedBackupBarrier, unboundedBackupFlow, x]
    · simp [unboundedBackupBarrier, unboundedBackupFlow, x]
  let L0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  have hflow0 : (fun z ↦ unboundedBackupBarrier (unboundedBackupFlow 0 z)) = L0 := by
    ext z
    simp [unboundedBackupBarrier, unboundedBackupFlow, L0]
  have hval0 : unboundedBackupBarrier (unboundedBackupFlow 0 x) = 1 := by
    simp [unboundedBackupBarrier, unboundedBackupFlow, x]
  have hdot :
      composedHDot unboundedBackupBarrier unboundedBackupDrift unboundedBackupInput
        unboundedBackupFlow 0 x 0 = -(y ^ 2) := by
    rw [composedHDot_apply, hflow0, L0.hasFDerivAt.fderiv]
    simp [controlAffineRhs_apply, unboundedBackupDrift, unboundedBackupInput, x, L0]
  have h1 := (hbound x hx_mem).1 0 ⟨le_rfl, le_rfl⟩
  rw [hval0, hdot] at h1
  have hy_sq : y ^ 2 = |α 1| + 1 := Real.sq_sqrt (by positivity)
  linarith [le_abs_self (α 1)]

end Lemma2Counterexample

section PinchCounterexample

open scoped Topology

/-- Compact convex input box $\mathcal{U} = [-25, 25]^3 \subset \mathbb{R}^3$. -/
def pinchInputSet : Set (EuclideanSpace ℝ (Fin 3)) :=
  {u | ∀ i, u i ∈ Set.Icc (-25) 25}

/-- Smooth drift $f(x) = (3 - x_1, 0, 0)^\top$ on $\mathbb{R}^3$. -/
def pinchDrift (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![3 - x 0, 0, 0]

/-- Constant identity input matrix $g(x) = I_3 \in \mathbb{R}^{3 \times 3}$. -/
def pinchInput (_ : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  1

/-- Exact global backup flow $\phi_{\rm b}(\theta, x) =
(3 + (x_1 - 3)\mathrm{e}^{-\theta}, x_2, x_3)^\top$ under $k_{\rm b} \equiv 0$. -/
def pinchFlow (θ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![3 + (x 0 - 3) * Real.exp (-θ), x 1, x 2]

/-- Safe barrier function $h(x) = (x_1 - 1)^2 + x_2^2 - \frac{1}{5} x_2$ on $\mathbb{R}^3$. -/
def pinchH (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (x 0 - 1) ^ 2 + (x 1) ^ 2 - (1 / 5 : ℝ) * x 1

private def flatCup (s : ℝ) : ℝ :=
  (max (s - 1 / 2) 0) ^ 2 + (max (-s - 1 / 2) 0) ^ 2

private def flatCupDeriv (s : ℝ) : ℝ :=
  2 * max (s - 1 / 2) 0 - 2 * max (-s - 1 / 2) 0

/-- Backup barrier function $h_{\rm b}(x) = 1 - \psi(x_1 - 3) - (x_2 - 1)^2 - x_3^2$
on $\mathbb{R}^3$, where $\psi$ is the $C^1$ flat-bottom quadratic cutoff vanishing on
$[-1/2, 1/2]$. -/
def pinchHb (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  1 - ((max (x 0 - 3 - 1 / 2) 0) ^ 2 + (max (-(x 0 - 3) - 1 / 2) 0) ^ 2) -
    (x 1 - 1) ^ 2 - (x 2) ^ 2

/-- Globally Lipschitz admissible feedback controller
$k(x) = (\mathrm{clip}_{[-25, 25]}(x_1 - 3), 0, \max(0, 1 - 20 \|x\|))^\top$. -/
def pinchCtrl (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![max (-25) (min 25 (x 0 - 3)), 0, max 0 (1 - 20 * ‖x‖)]

/-- Exiting closed-loop trajectory
$x(t) = (0, 0, \frac{1}{20}(1 - \mathrm{e}^{-20 t}))^\top$ starting at $x(0) = 0$. -/
def pinchTraj (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, 0, (1 / 20 : ℝ) * (1 - Real.exp (-20 * t))]

private lemma pinchHb_eq_flatCup (x : EuclideanSpace ℝ (Fin 3)) :
    pinchHb x = 1 - flatCup (x 0 - 3) - (x 1 - 1) ^ 2 - (x 2) ^ 2 := rfl
private lemma toLp3_0 (a b c : ℝ) :
    (WithLp.toLp 2 ![a, b, c] : EuclideanSpace ℝ (Fin 3)) 0 = a := rfl
private lemma toLp3_1 (a b c : ℝ) :
    (WithLp.toLp 2 ![a, b, c] : EuclideanSpace ℝ (Fin 3)) 1 = b := rfl
private lemma toLp3_2 (a b c : ℝ) :
    (WithLp.toLp 2 ![a, b, c] : EuclideanSpace ℝ (Fin 3)) 2 = c := rfl
private def proj3 (i : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj i
private lemma proj3_apply (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) : proj3 i x = x i := rfl

private lemma pinch_rhs_eq (x u : EuclideanSpace ℝ (Fin 3)) :
    controlAffineRhs pinchDrift pinchInput x u = WithLp.toLp 2 ![3 - x 0 + u 0, u 1, u 2] := by
  ext i; fin_cases i <;> simp [controlAffineRhs_apply, pinchDrift, pinchInput]

private lemma flatCup_eq_sq_max (s : ℝ) : flatCup s = (max (|s| - 1 / 2) 0) ^ 2 := by
  rw [flatCup]; rcases le_total 0 s with hs | hs
  · rw [abs_of_nonneg hs, max_eq_right (by linarith : -s - 1 / 2 ≤ 0)]; ring
  · rw [abs_of_nonpos hs, max_eq_right (by linarith : s - 1 / 2 ≤ 0)]; ring

private lemma flatCup_nonneg (s : ℝ) : 0 ≤ flatCup s := by rw [flatCup]; positivity

private lemma flatCup_mono_abs {s₁ s₂ : ℝ} (h : |s₁| ≤ |s₂|) : flatCup s₁ ≤ flatCup s₂ := by
  rw [flatCup_eq_sq_max, flatCup_eq_sq_max]
  nlinarith [le_max_right (|s₁| - 1 / 2) 0,
    max_le_max (sub_le_sub_right h (1 / 2 : ℝ)) (le_refl (0 : ℝ))]

private lemma abs_le_of_flatCup_le_one {s : ℝ} (h : flatCup s ≤ 1) : |s| ≤ 3 / 2 := by
  rw [flatCup_eq_sq_max] at h
  have h1 : max (|s| - 1 / 2) 0 ≤ 1 := by nlinarith [le_max_right (|s| - 1 / 2) 0]
  linarith [le_max_left (|s| - 1 / 2) 0]

private lemma flatCup_of_abs_le {s : ℝ} (h : |s| ≤ 1 / 2) : flatCup s = 0 := by
  rw [flatCup_eq_sq_max, max_eq_right (by linarith), sq_eq_zero_iff]

private lemma flatCupDeriv_eq_zero_iff (s : ℝ) : flatCupDeriv s = 0 ↔ |s| ≤ 1 / 2 := by
  simp only [flatCupDeriv]; rcases le_total 0 s with hs | hs
  · rw [abs_of_nonneg hs, max_eq_right (by linarith : -s - 1 / 2 ≤ 0), mul_zero, sub_zero]
    exact ⟨fun h ↦ by linarith [le_max_left (s - 1 / 2) 0],
      fun h ↦ by rw [max_eq_right (by linarith)]; ring⟩
  · rw [abs_of_nonpos hs, max_eq_right (by linarith : s - 1 / 2 ≤ 0), mul_zero, zero_sub,
      neg_eq_zero]
    exact ⟨fun h ↦ by linarith [le_max_left (-s - 1 / 2) 0],
      fun h ↦ by rw [max_eq_right (by linarith)]; ring⟩

private lemma hasDerivAt_posPartSq (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (max t 0) ^ 2) (2 * max u 0) u := by
  have hg (t : ℝ) : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t :=
    ((hasDerivAt_id t).pow 2).congr_deriv (by simp)
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · rw [max_eq_right hu.le, mul_zero]
    exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq
      (Eventually.mono (Iio_mem_nhds hu) fun _ ht ↦ by dsimp; rw [max_eq_right ht.le]; norm_num)
  · rw [max_self, mul_zero, ← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (0 : ℝ))]
    exact ((hasDerivWithinAt_const (0 : ℝ) (Iic 0) 0).congr_of_eventuallyEq
      (Eventually.mono self_mem_nhdsWithin fun _ ht ↦ by
        dsimp; rw [max_eq_right (mem_Iic.mp ht)]; norm_num) (by norm_num)).union
      (((hg 0).hasDerivWithinAt.congr_deriv (by norm_num)).congr
        (fun _ ht ↦ by rw [max_eq_left (mem_Ici.mp ht)]) (by norm_num))
  · rw [max_eq_left hu.le]
    exact (hg u).congr_of_eventuallyEq
      (Eventually.mono (Ioi_mem_nhds hu) fun _ ht ↦ by dsimp; rw [max_eq_left ht.le])

private lemma hasDerivAt_flatCup (s : ℝ) : HasDerivAt flatCup (flatCupDeriv s) s := by
  have h1 := (hasDerivAt_posPartSq (s - 1 / 2)).comp s ((hasDerivAt_id s).sub_const (1 / 2 : ℝ))
  have h2 := (hasDerivAt_posPartSq (-s - 1 / 2)).comp s ((hasDerivAt_neg s).sub_const (1 / 2 : ℝ))
  refine (h1.add h2).congr_deriv ?_; simp only [flatCupDeriv]; ring

private lemma contDiff_flatCup : ContDiff ℝ 1 flatCup := by
  rw [contDiff_one_iff_hasFDerivAt]
  have hc : Continuous flatCupDeriv := by delta flatCupDeriv; fun_prop
  exact ⟨fun s ↦ (flatCupDeriv s) • ContinuousLinearMap.id ℝ ℝ, hc.smul continuous_const,
    fun s ↦ by convert (hasDerivAt_flatCup s).hasFDerivAt using 1; ext; simp⟩

private def pinchFlowLin (θ : ℝ) : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ({ toFun := fun v ↦ WithLp.toLp 2 ![v 0 * Real.exp (-θ), v 1, v 2]
     map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp [add_mul]
     map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp [mul_assoc] } :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)).toContinuousLinearMap

private lemma hasFDerivAt_pinchFlow (θ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (pinchFlow θ) (pinchFlowLin θ) x := by
  let c : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![3 * (1 - Real.exp (-θ)), 0, 0]
  rw [show pinchFlow θ = fun y ↦ c + pinchFlowLin θ y from by
    ext y i; fin_cases i <;> simp [pinchFlow, pinchFlowLin, c]; ring]
  exact (pinchFlowLin θ).hasFDerivAt.const_add c

private lemma hasFDerivAt_pinchH (x : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt pinchH ((2 * (x 0 - 1)) • proj3 0 + (2 * x 1 - 1 / 5) • proj3 1) x := by
  refine (((((proj3 0).hasFDerivAt.sub_const 1).pow 2).add ((proj3 1).hasFDerivAt.pow 2)).sub
    ((proj3 1).hasFDerivAt.const_mul (1 / 5 : ℝ))).congr_fderiv ?_
  ext v; simp [proj3]; ring

private lemma fderiv_pinchH_comp_pinchFlow (θ : ℝ) (x v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (fun y ↦ pinchH (pinchFlow θ y)) x v =
      2 * (3 + (x 0 - 3) * Real.exp (-θ) - 1) * (v 0 * Real.exp (-θ)) +
        (2 * x 1 - 1 / 5) * v 1 := by
  rw [show (fun y ↦ pinchH (pinchFlow θ y)) = pinchH ∘ pinchFlow θ from rfl,
    ((hasFDerivAt_pinchH (pinchFlow θ x)).comp x (hasFDerivAt_pinchFlow θ x)).fderiv]
  simp [pinchFlow, pinchFlowLin, proj3, toLp3_0, toLp3_1]

private lemma hasFDerivAt_pinchHb (x : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt pinchHb (-(flatCupDeriv (x 0 - 3)) • proj3 0 -
      (2 * (x 1 - 1)) • proj3 1 - (2 * x 2) • proj3 2) x := by
  have h0 := (hasDerivAt_flatCup (x 0 - 3)).comp_hasFDerivAt x ((proj3 0).hasFDerivAt.sub_const 3)
  refine ((((hasFDerivAt_const (1 : ℝ) x).sub h0).sub
    (((proj3 1).hasFDerivAt.sub_const 1).pow 2)).sub
    ((proj3 2).hasFDerivAt.pow 2)).congr_fderiv ?_
  ext v; simp [proj3]

private lemma fderiv_pinchHb_comp_pinchFlow (θ : ℝ) (x v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (fun y ↦ pinchHb (pinchFlow θ y)) x v =
      -(flatCupDeriv ((x 0 - 3) * Real.exp (-θ))) * (v 0 * Real.exp (-θ)) -
        2 * (x 1 - 1) * v 1 - 2 * x 2 * v 2 := by
  rw [show (fun y ↦ pinchHb (pinchFlow θ y)) = pinchHb ∘ pinchFlow θ from rfl,
    ((hasFDerivAt_pinchHb (pinchFlow θ x)).comp x (hasFDerivAt_pinchFlow θ x)).fderiv]
  simp [pinchFlow, pinchFlowLin, proj3, toLp3_0, toLp3_1, toLp3_2]

private lemma pinchH_regular : IsRegularZeroLevel pinchH := by
  refine ⟨((((proj3 0).contDiff.sub contDiff_const).pow 2).add ((proj3 1).contDiff.pow 2)).sub
    (contDiff_const.mul (proj3 1).contDiff), fun x hx0 hfd ↦ ?_⟩
  rw [(hasFDerivAt_pinchH x).fderiv] at hfd
  have hv0 : 2 * (x 0 - 1) = 0 := by
    simpa [proj3] using DFunLike.congr_fun hfd (WithLp.toLp 2 ![1, 0, 0])
  have hv1 : 2 * x 1 - 1 / 5 = 0 := by
    simpa [proj3] using DFunLike.congr_fun hfd (WithLp.toLp 2 ![0, 1, 0])
  simp only [pinchH] at hx0; nlinarith

private lemma pinchHb_regular : IsRegularZeroLevel pinchHb := by
  refine ⟨(((contDiff_const (c := (1 : ℝ))).sub
    (contDiff_flatCup.comp ((proj3 0).contDiff.sub contDiff_const))).sub
    (((proj3 1).contDiff.sub contDiff_const).pow 2)).sub
    ((proj3 2).contDiff.pow 2), fun x hx0 hfd ↦ ?_⟩
  rw [(hasFDerivAt_pinchHb x).fderiv] at hfd
  have hv0 : -(flatCupDeriv (x 0 - 3)) = 0 := by
    simpa [proj3] using DFunLike.congr_fun hfd (WithLp.toLp 2 ![1, 0, 0])
  have hv1 : -(2 * (x 1 - 1)) = 0 := by
    simpa [proj3] using DFunLike.congr_fun hfd (WithLp.toLp 2 ![0, 1, 0])
  have hv2 : -(2 * x 2) = 0 := by
    simpa [proj3] using DFunLike.congr_fun hfd (WithLp.toLp 2 ![0, 0, 1])
  have hcup0 := flatCup_of_abs_le ((flatCupDeriv_eq_zero_iff (x 0 - 3)).mp (neg_eq_zero.mp hv0))
  rw [pinchHb_eq_flatCup, hcup0] at hx0; nlinarith

private lemma pinchDrift_contDiff : ContDiff ℝ 1 pinchDrift := by
  rw [show pinchDrift = fun x ↦ (3 - proj3 0 x) •
      (WithLp.toLp 2 ![1, 0, 0] : EuclideanSpace ℝ (Fin 3)) from by
    ext x i; fin_cases i <;> simp [pinchDrift, proj3]]
  exact (contDiff_const.sub (proj3 0).contDiff).smul contDiff_const

/-- All standing assumptions of Section II-B (`IsBackupData`) hold for the 3D pinch system on
$\mathbb{R}^3$ with compact convex input box $\mathcal{U} = [-25, 25]^3$, backup controller
$k_{\rm b} \equiv 0$, and smooth regular barriers $h, h_{\rm b}$ with
$\mathcal{S}_{\rm b} \subseteq \mathcal{S}$. -/
theorem pinchBackup_isBackupData :
    IsBackupData pinchDrift pinchInput pinchInputSet pinchH pinchHb (fun _ ↦ 0) pinchFlow := by
  refine ⟨pinchH_regular, pinchHb_regular, fun x hx ↦ ?_, pinchDrift_contDiff.locallyLipschitz,
    (LipschitzWith.const (1 : Matrix (Fin 3) (Fin 3) ℝ)).locallyLipschitz,
    (LipschitzWith.const 0).locallyLipschitz, fun _ _ i ↦ by simp,
    fun x₀ ↦ ⟨by ext i; fin_cases i <;> simp [pinchFlow], fun _ _ ↦ Set.mem_univ _, fun t _ ↦ ?_⟩,
    fun x hx θ hθ ↦ ?_⟩
  · rw [mem_superlevelSet_iff, pinchHb_eq_flatCup] at hx; rw [mem_superlevelSet_iff, pinchH]
    have hx0 := (abs_le.mp (abs_le_of_flatCup_le_one
      (by nlinarith [sq_nonneg (x 1 - 1), sq_nonneg (x 2)]))).1
    nlinarith [sq_nonneg (x 0 - 3 / 2), sq_nonneg (x 1 - 1 / 10)]
  · let c₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![3, x₀ 1, x₀ 2]
    let v₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![x₀ 0 - 3, 0, 0]
    have hd : HasDerivAt (fun τ ↦ pinchFlow τ x₀) ((Real.exp (-t) * -1) • v₀) t := by
      rw [show (fun τ ↦ pinchFlow τ x₀) = fun τ ↦ c₀ + (Real.exp (-τ)) • v₀ from by
        ext τ i; fin_cases i <;> simp [pinchFlow, c₀, v₀]; ring]
      exact ((hasDerivAt_neg t).exp.smul_const v₀).const_add c₀
    rw [show (Real.exp (-t) * -1) • v₀ =
        closedLoopField pinchDrift pinchInput (fun _ ↦ 0) (pinchFlow t x₀) from by
      rw [closedLoopField_apply, pinch_rhs_eq]
      ext i; fin_cases i <;> simp [v₀, pinchFlow, toLp3_0]; ring] at hd
    exact hd.hasDerivWithinAt
  · rw [mem_superlevelSet_iff, pinchHb_eq_flatCup] at hx ⊢
    rw [pinchFlow, toLp3_0, toLp3_1, toLp3_2, add_sub_cancel_left]
    have habs : |(x 0 - 3) * Real.exp (-θ)| ≤ |x 0 - 3| := by
      rw [abs_mul, abs_of_pos (Real.exp_pos (-θ))]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hθ))
    linarith [flatCup_mono_abs habs]

/-- The backup closed-loop vector field $f(x) + g(x) k_{\rm b}(x)$ of the 3D pinch system is
$C^1$ (in fact equal to `pinchDrift`). -/
theorem pinchBackup_closedLoopField_contDiff :
    ContDiff ℝ 1 (closedLoopField pinchDrift pinchInput (fun _ ↦ 0)) := by
  rw [show closedLoopField pinchDrift pinchInput (fun _ ↦ 0) = pinchDrift from by
    ext x; simp [closedLoopField_apply, controlAffineRhs_apply]]
  exact pinchDrift_contDiff

/-- The pinch backup flow $\phi_{\rm b}(\theta, x)$ is jointly $C^1$ on $\mathbb{R} \times
\mathbb{R}^3$, has bijective spatial Jacobian $\mathrm{D}_x \phi_{\rm b}(\theta, x)$ everywhere,
and has continuous sensitivity gradient $(\theta, x) \mapsto \mathrm{D}_x (h \circ
\phi_{\rm b}(\theta, \cdot))(x)$ on $[0, 2] \times \mathbb{R}^3$. -/
theorem pinchFlow_contDiff_and_bijective :
    ContDiff ℝ 1 (Function.uncurry pinchFlow) ∧
    (∀ θ x, Function.Bijective (fderiv ℝ (fun y ↦ pinchFlow θ y) x)) ∧
    ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ fderiv ℝ (fun y ↦ pinchH (pinchFlow p.1 y)) p.2)
      (Icc 0 2 ×ˢ univ) := by
  refine ⟨?_, ?_, ?_⟩
  · let fLin : ((ℝ × ℝ) × ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
      { toFun := fun p ↦ WithLp.toLp 2 ![p.1.1, p.1.2, p.2]
        map_add' := fun p q ↦ by ext i; fin_cases i <;> simp
        map_smul' := fun r p ↦ by ext i; fin_cases i <;> simp }
    let e : ((ℝ × ℝ) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) := fLin.toContinuousLinearMap
    have h0 : ContDiff ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦
        3 + (proj3 0 p.2 - 3) * Real.exp (-p.1)) :=
      contDiff_const.add
        ((((proj3 0).contDiff.comp contDiff_snd).sub contDiff_const).mul
          (Real.contDiff_exp.comp contDiff_fst.neg))
    have h1 : ContDiff ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ proj3 1 p.2) :=
      (proj3 1).contDiff.comp contDiff_snd
    have h2 : ContDiff ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ proj3 2 p.2) :=
      (proj3 2).contDiff.comp contDiff_snd
    have heq : Function.uncurry pinchFlow =
        fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦
          e ((3 + (proj3 0 p.2 - 3) * Real.exp (-p.1), proj3 1 p.2), proj3 2 p.2) := by
      funext ⟨θ, x⟩
      ext i
      fin_cases i <;> rfl
    rw [heq]
    exact e.contDiff.comp ((h0.prodMk h1).prodMk h2)
  · intro θ x
    rw [show (fun y ↦ pinchFlow θ y) = pinchFlow θ from rfl, (hasFDerivAt_pinchFlow θ x).fderiv]
    have hinv : ∀ u, pinchFlowLin (-θ) (pinchFlowLin θ u) = u := fun u ↦ by
      ext i
      fin_cases i <;> simp [pinchFlowLin, mul_assoc, ← Real.exp_add]
    have hinv' : ∀ w, pinchFlowLin θ (pinchFlowLin (-θ) w) = w := fun w ↦ by
      ext i
      fin_cases i <;> simp [pinchFlowLin, mul_assoc, ← Real.exp_add]
    exact ⟨fun u v huv ↦ by rw [← hinv u, ← hinv v, huv],
      fun w ↦ ⟨pinchFlowLin (-θ) w, hinv' w⟩⟩
  · have hfd_eq :
        (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ fderiv ℝ (fun y ↦ pinchH (pinchFlow p.1 y)) p.2) =
        fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦
          (2 * (3 + (proj3 0 p.2 - 3) * Real.exp (-p.1) - 1) * Real.exp (-p.1)) • proj3 0 +
            (2 * proj3 1 p.2 - 1 / 5) • proj3 1 := by
      funext p
      ext v
      rw [fderiv_pinchH_comp_pinchFlow]
      simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, proj3_apply,
        smul_eq_mul]
      ring
    rw [hfd_eq]
    refine Continuous.continuousOn ?_
    have hc0 : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦
        2 * (3 + (proj3 0 p.2 - 3) * Real.exp (-p.1) - 1) * Real.exp (-p.1)) := by
      fun_prop
    have hc1 : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ 2 * proj3 1 p.2 - 1 / 5) := by
      fun_prop
    exact (hc0.smul continuous_const).add (hc1.smul continuous_const)

private lemma exp_two_bounds : (7 : ℝ) < Real.exp 2 ∧ Real.exp 2 < 8 := by
  rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  constructor <;> nlinarith [lt_trans (by norm_num : (2.7 : ℝ) < _) Real.exp_one_gt_d9,
    lt_trans Real.exp_one_lt_d9 (by norm_num : _ < (2.75 : ℝ))]

private lemma pinch_enlargedSet_bounds {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ backupEnlargedSet pinchH pinchHb pinchFlow 2) :
    |x 0 - 3| ≤ 12 ∧ |(x 0 - 3) * Real.exp (-2)| ≤ 3 / 2 ∧ |x 1| ≤ 2 ∧ |x 2| ≤ 1 := by
  have hx2 := (mem_backupEnlargedSet_iff.mp hx).2
  rw [mem_superlevelSet_iff, pinchHb_eq_flatCup, pinchFlow, toLp3_0, toLp3_1, toLp3_2,
    add_sub_cancel_left] at hx2
  have hcup_nonneg := flatCup_nonneg ((x 0 - 3) * Real.exp (-2))
  have habs := abs_le_of_flatCup_le_one (by nlinarith [sq_nonneg (x 1 - 1), sq_nonneg (x 2)])
  have hx0_le : |x 0 - 3| ≤ (3 / 2) * Real.exp 2 := by
    have h1 := habs; rw [abs_mul, abs_of_pos (Real.exp_pos (-2)), Real.exp_neg] at h1
    simpa [mul_assoc, inv_mul_cancel₀ (Real.exp_pos 2).ne'] using
      mul_le_mul_of_nonneg_right h1 (Real.exp_pos 2).le
  exact ⟨by linarith [exp_two_bounds.2], habs,
    abs_le.mpr ⟨by nlinarith [sq_nonneg (x 2)], by nlinarith [sq_nonneg (x 2)]⟩,
    abs_le.mpr ⟨by nlinarith [sq_nonneg (x 1 - 1)], by nlinarith [sq_nonneg (x 1 - 1)]⟩⟩

/-- The enlarged backup invariant set $\mathcal{S}_{\rm I}(2)$ of the 3D pinch system is
compact. -/
theorem pinchBackup_isCompact_enlargedSet :
    IsCompact (backupEnlargedSet pinchH pinchHb pinchFlow 2) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · rw [show backupEnlargedSet pinchH pinchHb pinchFlow 2 =
        (⋂ θ ∈ Icc (0 : ℝ) 2, {x | 0 ≤ pinchH (pinchFlow θ x)}) ∩
          {x | 0 ≤ pinchHb (pinchFlow 2 x)} from by ext x; simp [mem_backupEnlargedSet_iff]]
    exact IsClosed.inter
      (isClosed_biInter fun θ _ ↦ isClosed_Ici.preimage (pinchH_regular.1.continuous.comp
        (Differentiable.continuous fun y ↦ (hasFDerivAt_pinchFlow θ y).differentiableAt)))
      (isClosed_Ici.preimage (pinchHb_regular.1.continuous.comp
        (Differentiable.continuous fun y ↦ (hasFDerivAt_pinchFlow 2 y).differentiableAt)))
  · refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 3))) (r := 16)).subset
      fun x hx ↦ ?_
    obtain ⟨hx0, _, hx1, hx2⟩ := pinch_enlargedSet_bounds hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖x‖ ^ 2 ≤ 16 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp only [Real.norm_eq_abs, sq_abs]
      nlinarith [abs_le.mp hx0, abs_le.mp hx1, abs_le.mp hx2]
    nlinarith [norm_nonneg x]

private lemma closedLoopField_pinchCtrl_of_mem {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ backupEnlargedSet pinchH pinchHb pinchFlow 2) :
    closedLoopField pinchDrift pinchInput pinchCtrl x =
      WithLp.toLp 2 ![0, 0, max 0 (1 - 20 * ‖x‖)] := by
  have hx0 := abs_le.mp (pinch_enlargedSet_bounds hx).1
  have hmax : max (-25) (min 25 (x 0 - 3)) = x 0 - 3 := by
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  rw [closedLoopField_apply, pinch_rhs_eq]
  ext i; fin_cases i <;> simp [pinchCtrl, toLp3_0, toLp3_1, toLp3_2, hmax]

private lemma pinch_x2_eq_zero_of_norm_lt {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ backupEnlargedSet pinchH pinchHb pinchFlow 2) (hnorm : ‖x‖ < 1 / 20) :
    x 2 = 0 := by
  have hcoord (i : Fin 3) : |x i| < 1 / 20 :=
    lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i) hnorm
  have hx0_abs := abs_lt.mp (hcoord 0); have hx1_abs := abs_lt.mp (hcoord 1)
  have hexp_lt : Real.exp (-2) < 1 / 7 := by
    rw [Real.exp_neg, one_div]; exact inv_strictAnti₀ (by norm_num) exp_two_bounds.1
  let g : ℝ → ℝ := fun θ ↦ 3 + (x 0 - 3) * Real.exp (-θ)
  have hg2 : (1 : ℝ) ≤ g 2 := by
    have hmul : (x 0 - 3) * Real.exp (-2) > -(61 / 20) * (1 / 7) := by nlinarith
    simp only [g]; linarith
  obtain ⟨θstar, hθstar, hval⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 2)
    (by fun_prop : Continuous g).continuousOn
    ⟨by simp only [g, neg_zero, Real.exp_zero, mul_one]; linarith, hg2⟩
  have hh := (mem_backupEnlargedSet_iff.mp hx).1 θstar hθstar
  rw [mem_superlevelSet_iff, pinchH, pinchFlow, toLp3_0, toLp3_1] at hh
  change 0 ≤ (g θstar - 1) ^ 2 + (x 1) ^ 2 - (1 / 5 : ℝ) * x 1 at hh; rw [hval] at hh
  have hx1_nonpos : x 1 ≤ 0 := by nlinarith
  have hhb := (mem_backupEnlargedSet_iff.mp hx).2
  rw [mem_superlevelSet_iff, pinchHb_eq_flatCup, pinchFlow, toLp3_0, toLp3_1, toLp3_2,
    add_sub_cancel_left] at hhb
  have habs : |(x 0 - 3) * Real.exp (-2)| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos (Real.exp_pos (-2))]
    nlinarith [abs_lt.mpr ⟨(by linarith : -(61 / 20 : ℝ) < x 0 - 3),
      (by linarith : x 0 - 3 < 61 / 20)⟩, Real.exp_pos (-2)]
  rw [flatCup_of_abs_le habs] at hhb; nlinarith

/-- For **every** pair of class-$\mathcal{K}_\infty$ comparison functions
$\alpha, \alpha_{\rm b}$, the controller `pinchCtrl` satisfies the backup CBF inequalities
`(eq:backup_condition)` at every state $x \in \mathcal{S}_{\rm I}(2)$. -/
theorem pinchCtrl_satisfies_backup_condition :
    ∀ (α α_b : ℝ → ℝ), ODE.IsClassKInf α → ODE.IsClassKInf α_b →
      ∀ x ∈ backupEnlargedSet pinchH pinchHb pinchFlow 2,
        (∀ θ ∈ Icc (0 : ℝ) 2,
          -(α (pinchH (pinchFlow θ x))) ≤
            composedHDot pinchH pinchDrift pinchInput pinchFlow θ x (pinchCtrl x)) ∧
        -(α_b (pinchHb (pinchFlow 2 x))) ≤
          composedHDot pinchHb pinchDrift pinchInput pinchFlow 2 x (pinchCtrl x) := by
  intro α α_b hα hαb x hx; have hcl := closedLoopField_pinchCtrl_of_mem hx
  refine ⟨fun θ hθ ↦ ?_, ?_⟩
  · have hdot : composedHDot pinchH pinchDrift pinchInput pinchFlow θ x (pinchCtrl x) = 0 := by
      rw [composedHDot_apply, ← closedLoopField_apply, hcl, fderiv_pinchH_comp_pinchFlow,
        toLp3_0, toLp3_1]; ring
    linarith [hα.isClassK.nonneg
      (mem_superlevelSet_iff.mp ((mem_backupEnlargedSet_iff.mp hx).1 θ hθ))]
  · have hdot : composedHDot pinchHb pinchDrift pinchInput pinchFlow 2 x (pinchCtrl x) = 0 := by
      rw [composedHDot_apply, ← closedLoopField_apply, hcl, fderiv_pinchHb_comp_pinchFlow,
        toLp3_0, toLp3_1, toLp3_2]
      by_cases hnorm : ‖x‖ < 1 / 20
      · rw [pinch_x2_eq_zero_of_norm_lt hx hnorm]; ring
      · rw [max_eq_left (by linarith [not_lt.mp hnorm] : 1 - 20 * ‖x‖ ≤ 0)]; ring
    linarith [hαb.isClassK.nonneg (mem_superlevelSet_iff.mp (mem_backupEnlargedSet_iff.mp hx).2)]

private lemma convex_pinchInputSet : Convex ℝ pinchInputSet := by
  rw [show pinchInputSet =
      ⋂ i : Fin 3, {u : EuclideanSpace ℝ (Fin 3) | (proj3 i).toLinearMap u ∈ Icc (-25) 25}
    from by ext u; simp [pinchInputSet, proj3]]
  exact convex_iInter fun i ↦ (convex_Icc (-25 : ℝ) 25).linear_preimage (proj3 i).toLinearMap

private lemma isBounded_pinchInputSet : Bornology.IsBounded pinchInputSet := by
  refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 3))) (r := 45)).subset
    fun u hu ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  have hi (i : Fin 3) : u i ^ 2 ≤ 25 ^ 2 := by nlinarith [(hu i).1, (hu i).2]
  have hsq : ‖u‖ ^ 2 ≤ 45 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    linarith [hi 0, hi 1, hi 2]
  nlinarith [norm_nonneg u]

private lemma locallyLipschitz_pinchCtrl : LocallyLipschitz pinchCtrl := by
  refine (LipschitzWith.of_dist_le' (K := 21) fun x y ↦ ?_).locallyLipschitz
  have hc0 : |max (-25 : ℝ) (min 25 (x 0 - 3)) - max (-25 : ℝ) (min 25 (y 0 - 3))| ≤
      ‖x - y‖ := by
    have h1 := (LipschitzWith.id.const_max (-25 : ℝ)).dist_le_mul
      (min 25 (x 0 - 3)) (min 25 (y 0 - 3))
    have h2 := (LipschitzWith.id.const_min (25 : ℝ)).dist_le_mul (x 0 - 3) (y 0 - 3)
    simp only [Real.dist_eq, NNReal.coe_one, one_mul, id_eq] at h1 h2
    rw [show (x 0 - 3) - (y 0 - 3) = x 0 - y 0 by ring] at h2
    exact h1.trans (h2.trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0))
  have hc2 : |max (0 : ℝ) (1 - 20 * ‖x‖) - max (0 : ℝ) (1 - 20 * ‖y‖)| ≤ 20 * ‖x - y‖ := by
    have h1 := (LipschitzWith.id.const_max (0 : ℝ)).dist_le_mul (1 - 20 * ‖x‖) (1 - 20 * ‖y‖)
    simp only [Real.dist_eq, NNReal.coe_one, one_mul, id_eq] at h1
    rw [show (1 - 20 * ‖x‖) - (1 - 20 * ‖y‖) = -(20 * (‖x‖ - ‖y‖)) by ring, abs_neg, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 20)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le x y) (by norm_num))
  simp only [dist_eq_norm]
  have hsum : ‖pinchCtrl x - pinchCtrl y‖ ^ 2 ≤ (21 * ‖x - y‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [pinchCtrl, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    change (max (-25) (min 25 (x 0 - 3)) - max (-25) (min 25 (y 0 - 3))) ^ 2 +
      (0 - 0 : ℝ) ^ 2 + (max 0 (1 - 20 * ‖x‖) - max 0 (1 - 20 * ‖y‖)) ^ 2 ≤
      (21 * ‖x - y‖) ^ 2
    nlinarith [abs_le.mp hc0, abs_le.mp hc2, sq_nonneg ‖x - y‖]
  nlinarith [norm_nonneg (pinchCtrl x - pinchCtrl y), norm_nonneg (x - y)]

private lemma pinchCtrl_mem_inputSet (x : EuclideanSpace ℝ (Fin 3)) :
    pinchCtrl x ∈ pinchInputSet := by
  intro i; fin_cases i
  · exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  · change (0 : ℝ) ∈ Icc (-25) 25; norm_num
  · exact ⟨le_trans (by norm_num) (le_max_left _ _),
      max_le (by norm_num) (by linarith [norm_nonneg x])⟩

private lemma zero_mem_pinchEnlargedSet :
    (0 : EuclideanSpace ℝ (Fin 3)) ∈ backupEnlargedSet pinchH pinchHb pinchFlow 2 := by
  rw [mem_backupEnlargedSet_iff]; refine ⟨fun θ _ ↦ ?_, ?_⟩
  · rw [mem_superlevelSet_iff, pinchH, pinchFlow, toLp3_0, toLp3_1]
    simp only [PiLp.zero_apply]
    nlinarith [sq_nonneg (3 + (0 - 3 : ℝ) * Real.exp (-θ) - 1)]
  · rw [mem_superlevelSet_iff, pinchHb_eq_flatCup, pinchFlow, toLp3_0, toLp3_1, toLp3_2]
    simp only [PiLp.zero_apply, zero_sub, add_sub_cancel_left]
    have habs : |-3 * Real.exp (-2)| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_neg (by norm_num), abs_of_pos (Real.exp_pos (-2)), Real.exp_neg]
      linarith [inv_strictAnti₀ (by norm_num : (0 : ℝ) < 7) exp_two_bounds.1]
    rw [flatCup_of_abs_le habs]; norm_num

private lemma pinchTraj_isGlobalForwardODESol :
    ODE.IsGlobalForwardODESol (closedLoopField pinchDrift pinchInput pinchCtrl)
      univ 0 pinchTraj := by
  refine ODE.isGlobalForwardODESol_iff.mpr ⟨by ext i; fin_cases i <;> simp [pinchTraj],
    fun _ _ ↦ Set.mem_univ _, fun t ht ↦ ?_⟩
  let e2 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
  have he2 : ‖e2‖ = 1 := by
    have h : ‖e2‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [e2, Fin.sum_univ_three]
    nlinarith [norm_nonneg e2]
  have htraj : pinchTraj = fun τ ↦ ((1 / 20 : ℝ) * (1 - Real.exp (-20 * τ))) • e2 := by
    ext τ i; fin_cases i <;> simp [pinchTraj, e2]
  have hnorm : ‖pinchTraj t‖ = (1 / 20 : ℝ) * (1 - Real.exp (-20 * t)) := by
    rw [htraj, norm_smul, he2, mul_one, Real.norm_eq_abs, abs_of_nonneg (by
      linarith [Real.exp_le_one_iff.mpr (by linarith [mem_Ici.mp ht] : -20 * t ≤ 0)])]
  have hds : HasDerivAt (fun τ : ℝ ↦ (1 / 20 : ℝ) * (1 - Real.exp (-20 * τ)))
      (Real.exp (-20 * t)) t := by
    have h1 : HasDerivAt (fun τ : ℝ ↦ -20 * τ) (-20) t :=
      ((hasDerivAt_id t).const_mul (-20 : ℝ)).congr_deriv (mul_one (-20))
    convert ((h1.exp).const_sub (1 : ℝ)).const_mul (1 / 20 : ℝ) using 1; ring
  have hdv : HasDerivAt pinchTraj ((Real.exp (-20 * t)) • e2) t := by
    rw [htraj]; exact hds.smul_const e2
  rw [show (Real.exp (-20 * t)) • e2 =
      closedLoopField pinchDrift pinchInput pinchCtrl (pinchTraj t) from by
    have hc2 : max (0 : ℝ) (1 - 20 * ‖pinchTraj t‖) = Real.exp (-20 * t) := by
      rw [hnorm, show 1 - 20 * ((1 / 20 : ℝ) * (1 - Real.exp (-20 * t))) =
        Real.exp (-20 * t) by ring, max_eq_right (Real.exp_pos _).le]
    rw [closedLoopField_apply, pinch_rhs_eq]; ext i; fin_cases i
    · simp [e2, pinchCtrl, pinchTraj, toLp3_0]; norm_num
    · simp [e2, pinchCtrl, pinchTraj, toLp3_1]
    · change Real.exp (-20 * t) * 1 = max 0 (1 - 20 * ‖pinchTraj t‖); rw [mul_one, hc2]] at hdv
  exact hdv.hasDerivWithinAt

private lemma pinchTraj_one_not_mem_enlargedSet :
    pinchTraj 1 ∉ backupEnlargedSet pinchH pinchHb pinchFlow 2 := by
  intro hmem; have hx2 := (mem_backupEnlargedSet_iff.mp hmem).2
  rw [mem_superlevelSet_iff, pinchHb_eq_flatCup, pinchFlow, pinchTraj,
    toLp3_0, toLp3_1, toLp3_2, toLp3_0, toLp3_1, toLp3_2, add_sub_cancel_left] at hx2
  have habs : |(0 - 3 : ℝ) * Real.exp (-2)| ≤ 1 / 2 := by
    rw [show (0 : ℝ) - 3 = -3 by norm_num, abs_mul, abs_of_neg (by norm_num),
      abs_of_pos (Real.exp_pos (-2)), Real.exp_neg]
    linarith [inv_strictAnti₀ (by norm_num : (0 : ℝ) < 7) exp_two_bounds.1]
  rw [flatCup_of_abs_le habs] at hx2
  linarith [sq_pos_of_pos (mul_pos (by norm_num : (0 : ℝ) < 1 / 20)
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num : (-20 : ℝ) * 1 < 0))))]

/-- **Counterexample to unguarded Theorem 2 (`thm:backup`)**: on the compact enlarged backup
invariant set $\mathcal{S}_{\rm I}(2) \subset \mathbb{R}^3$ with compact convex input box
$\mathcal{U} = [-25, 25]^3$, the globally Lipschitz controller `pinchCtrl` takes values in
$\mathcal{U}$ and satisfies the backup CBF inequalities for **all** $\alpha, \alpha_{\rm b} \in
\mathcal{K}_\infty$, yet fails to render $\mathcal{S}_{\rm I}(2)$ forward invariant because
$\mathcal{S}_{\rm I}(2)$ has a pinch singularity at $x = 0$ where
`HasInwardBackupDirection` fails. -/
theorem thm2_false_without_inwardDirection :
    IsBackupData pinchDrift pinchInput pinchInputSet pinchH pinchHb (fun _ ↦ 0) pinchFlow ∧
    ContDiff ℝ 1 (closedLoopField pinchDrift pinchInput (fun _ ↦ 0)) ∧
    IsCompact (backupEnlargedSet pinchH pinchHb pinchFlow 2) ∧
    Bornology.IsBounded pinchInputSet ∧
    Convex ℝ pinchInputSet ∧
    pinchInputSet.Nonempty ∧
    (superlevelSet pinchHb).Nonempty ∧
    ContinuousOn (Function.uncurry pinchFlow) (Icc (0 : ℝ) 2 ×ˢ univ) ∧
    (∀ θ x, Function.Bijective (fderiv ℝ (fun y ↦ pinchFlow θ y) x)) ∧
    LocallyLipschitz pinchCtrl ∧
    (∀ x, pinchCtrl x ∈ pinchInputSet) ∧
    (∀ (α α_b : ℝ → ℝ), ODE.IsClassKInf α → ODE.IsClassKInf α_b →
      ∀ x ∈ backupEnlargedSet pinchH pinchHb pinchFlow 2,
        (∀ θ ∈ Icc (0 : ℝ) 2,
          -(α (pinchH (pinchFlow θ x))) ≤
            composedHDot pinchH pinchDrift pinchInput pinchFlow θ x (pinchCtrl x)) ∧
        -(α_b (pinchHb (pinchFlow 2 x))) ≤
          composedHDot pinchHb pinchDrift pinchInput pinchFlow 2 x (pinchCtrl x)) ∧
    ¬ IsForwardInvariantClosedLoop pinchDrift pinchInput pinchCtrl
        (backupEnlargedSet pinchH pinchHb pinchFlow 2) :=
  ⟨pinchBackup_isBackupData, pinchBackup_closedLoopField_contDiff,
    pinchBackup_isCompact_enlargedSet, isBounded_pinchInputSet, convex_pinchInputSet,
    ⟨0, fun _ ↦ ⟨by norm_num, by norm_num⟩⟩,
    ⟨WithLp.toLp 2 ![3, 1, 0], by
      rw [mem_superlevelSet_iff, pinchHb_eq_flatCup, toLp3_0, toLp3_1, toLp3_2, sub_self,
        flatCup_of_abs_le (by norm_num)]; norm_num⟩,
    pinchFlow_contDiff_and_bijective.1.continuous.continuousOn,
    pinchFlow_contDiff_and_bijective.2.1,
    locallyLipschitz_pinchCtrl, pinchCtrl_mem_inputSet, pinchCtrl_satisfies_backup_condition,
    fun hinv ↦ pinchTraj_one_not_mem_enlargedSet
      (hinv 0 zero_mem_pinchEnlargedSet pinchTraj
        pinchTraj_isGlobalForwardODESol 1 (by norm_num))⟩

private lemma norm_fderiv_pinchH_comp_le {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ backupEnlargedSet pinchH pinchHb pinchFlow 2) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 2) :
    ‖fderiv ℝ (fun y ↦ pinchH (pinchFlow θ y)) x‖ ≤ 30 := by
  obtain ⟨hx0, _, hx1, _⟩ := pinch_enlargedSet_bounds hx
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
  rw [Real.norm_eq_abs, fderiv_pinchH_comp_pinchFlow]
  have hexp_pos : 0 < Real.exp (-θ) := Real.exp_pos (-θ)
  have hexp_le : Real.exp (-θ) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hθ.1)
  have h1 : |3 + (x 0 - 3) * Real.exp (-θ) - 1| ≤ 14 :=
    abs_le.mpr ⟨by nlinarith [(abs_le.mp hx0).1], by nlinarith [(abs_le.mp hx0).2]⟩
  have hc0 : |2 * (3 + (x 0 - 3) * Real.exp (-θ) - 1) * Real.exp (-θ)| ≤ 28 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num), abs_of_pos hexp_pos]; nlinarith
  have hc1 : |2 * x 1 - 1 / 5| ≤ 21 / 5 :=
    abs_le.mpr ⟨by linarith [(abs_le.mp hx1).1], by linarith [(abs_le.mp hx1).2]⟩
  have hv0 : |v 0| ^ 2 + |v 1| ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]; nlinarith [sq_nonneg (v 2)]
  have ha : |2 * (3 + (x 0 - 3) * Real.exp (-θ) - 1) * (v 0 * Real.exp (-θ))| ≤ 28 * |v 0| := by
    rw [show 2 * (3 + (x 0 - 3) * Real.exp (-θ) - 1) * (v 0 * Real.exp (-θ)) =
      (2 * (3 + (x 0 - 3) * Real.exp (-θ) - 1) * Real.exp (-θ)) * v 0 by ring, abs_mul]
    exact mul_le_mul_of_nonneg_right hc0 (abs_nonneg _)
  have hb : |(2 * x 1 - 1 / 5) * v 1| ≤ (21 / 5) * |v 1| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hc1 (abs_nonneg _)
  have hval := (abs_add_le _ _).trans (add_le_add ha hb)
  have hsq : (28 * |v 0| + (21 / 5) * |v 1|) ^ 2 ≤ (30 * ‖v‖) ^ 2 := by
    nlinarith [sq_nonneg (28 * |v 1| - (21 / 5) * |v 0|)]
  exact hval.trans (by nlinarith [norm_nonneg v, abs_nonneg (v 0), abs_nonneg (v 1)])

private lemma norm_fderiv_pinchHb_comp_le {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ backupEnlargedSet pinchH pinchHb pinchFlow 2) :
    ‖fderiv ℝ (fun y ↦ pinchHb (pinchFlow 2 y)) x‖ ≤ 30 := by
  obtain ⟨_, hprod, hx1, hx2⟩ := pinch_enlargedSet_bounds hx
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
  rw [Real.norm_eq_abs, fderiv_pinchHb_comp_pinchFlow]
  have hcup : |flatCupDeriv ((x 0 - 3) * Real.exp (-2))| ≤ 2 := by
    have hs := abs_le.mp hprod
    have hm1 : max ((x 0 - 3) * Real.exp (-2) - 1 / 2) 0 ≤ 1 := max_le (by linarith) (by norm_num)
    have hm2 : max (-((x 0 - 3) * Real.exp (-2)) - 1 / 2) 0 ≤ 1 :=
      max_le (by linarith) (by norm_num)
    rw [flatCupDeriv]
    exact abs_le.mpr ⟨by linarith [le_max_right ((x 0 - 3) * Real.exp (-2) - 1 / 2) 0],
      by linarith [le_max_right (-((x 0 - 3) * Real.exp (-2)) - 1 / 2) 0]⟩
  have hvi (i : Fin 3) : |v i| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i
  have h0 : |-(flatCupDeriv ((x 0 - 3) * Real.exp (-2))) * (v 0 * Real.exp (-2))| ≤ 2 * ‖v‖ := by
    rw [abs_mul, abs_neg, abs_mul, abs_of_pos (Real.exp_pos (-2))]
    exact (mul_le_mul hcup (mul_le_mul (hvi 0) (Real.exp_le_one_iff.mpr (by norm_num))
      (Real.exp_pos (-2)).le (norm_nonneg v)) (by positivity) (by norm_num)).trans
      (by linarith [norm_nonneg v])
  have h1 : |2 * (x 1 - 1) * v 1| ≤ 6 * ‖v‖ := by
    rw [abs_mul]; exact mul_le_mul (abs_le.mpr ⟨by linarith [(abs_le.mp hx1).1],
      by linarith [(abs_le.mp hx1).2]⟩) (hvi 1) (abs_nonneg _) (by norm_num)
  have h2 : |2 * x 2 * v 2| ≤ 2 * ‖v‖ := by
    rw [abs_mul]; exact mul_le_mul (abs_le.mpr ⟨by linarith [(abs_le.mp hx2).1],
      by linarith [(abs_le.mp hx2).2]⟩) (hvi 2) (abs_nonneg _) (by norm_num)
  linarith [abs_sub (-(flatCupDeriv ((x 0 - 3) * Real.exp (-2))) * (v 0 * Real.exp (-2)) -
    2 * (x 1 - 1) * v 1) (2 * x 2 * v 2), abs_sub (-(flatCupDeriv ((x 0 - 3) * Real.exp (-2))) *
    (v 0 * Real.exp (-2))) (2 * (x 1 - 1) * v 1), norm_nonneg v]

/-- **Counterexample to unguarded Theorem 3 (`thm:tracking`) at $A = 0$**: taking the same 3D
pinch system as both FOS and ROM ($P = \mathrm{id}$, $K(X, u) = u$, $A = 0$, $\lambda = 2$,
$\gamma = \gamma_{\rm b} = 1$), all standing, compactness, backup-CBF, uniform gradient-bound
($D = D_{\rm b} = 30$), and exact tracking ($d \equiv 0$) hypotheses hold, yet the closed-loop
trajectory starting at $X_0 = 0 \in \mathcal{C}_{\rm d}(0)$ exits $\mathcal{C}_{\rm d}(t)$ at
$t = 1$. -/
theorem thm3_false_at_zero_without_inwardDirection :
    IsBackupData pinchDrift pinchInput pinchInputSet pinchH pinchHb (fun _ ↦ 0) pinchFlow ∧
    ContDiff ℝ 1 (closedLoopField pinchDrift pinchInput (fun _ ↦ 0)) ∧
    IsCompact (backupEnlargedSet pinchH pinchHb pinchFlow 2) ∧
    Bornology.IsBounded pinchInputSet ∧
    Convex ℝ pinchInputSet ∧
    pinchInputSet.Nonempty ∧
    LocallyLipschitz pinchCtrl ∧
    (∀ x, pinchCtrl x ∈ pinchInputSet) ∧
    ContinuousOn (Function.uncurry pinchFlow) (Icc (0 : ℝ) 2 ×ˢ univ) ∧
    (∀ θ x, Function.Bijective (fderiv ℝ (fun y ↦ pinchFlow θ y) x)) ∧
    (∀ x ∈ backupEnlargedSet pinchH pinchHb pinchFlow 2,
      (∀ θ ∈ Icc (0 : ℝ) 2,
        -(1 * pinchH (pinchFlow θ x)) ≤
          composedHDot pinchH pinchDrift pinchInput pinchFlow θ x (pinchCtrl x)) ∧
      -(1 * pinchHb (pinchFlow 2 x)) ≤
        composedHDot pinchHb pinchDrift pinchInput pinchFlow 2 x (pinchCtrl x)) ∧
    ContDiff ℝ 1 (id : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) ∧
    ∃ D D_b : ℝ, 0 ≤ D ∧ 0 ≤ D_b ∧
      (∀ x ∈ backupEnlargedSet pinchH pinchHb pinchFlow 2,
        (∀ θ ∈ Icc (0 : ℝ) 2,
          ‖fderiv ℝ (fun y ↦ pinchH (pinchFlow θ y)) x‖ ≤ D) ∧
        ‖fderiv ℝ (fun y ↦ pinchHb (pinchFlow 2 y)) x‖ ≤ D_b) ∧
      ODE.IsGlobalForwardODESol
        (fosClosedLoopField pinchDrift pinchInput (fun _ u ↦ u) pinchCtrl id)
        univ 0 pinchTraj ∧
      IdealTrackingBound 0 2
        (fun t ↦ romDiscrepancy pinchDrift pinchInput pinchDrift pinchInput id
          (fun _ u ↦ u) (pinchTraj t) (pinchCtrl (id (pinchTraj t)))) ∧
      pinchTraj 0 ∈ idealTrackingSafeSet pinchH pinchHb pinchFlow id 2 D D_b 0 2 1 1 0 ∧
      ¬ ∀ t ≥ (0 : ℝ),
        pinchTraj t ∈ idealTrackingSafeSet pinchH pinchHb pinchFlow id 2 D D_b 0 2 1 1 t := by
  refine ⟨pinchBackup_isBackupData, pinchBackup_closedLoopField_contDiff,
    pinchBackup_isCompact_enlargedSet, isBounded_pinchInputSet, convex_pinchInputSet,
    ⟨0, fun _ ↦ ⟨by norm_num, by norm_num⟩⟩, locallyLipschitz_pinchCtrl, pinchCtrl_mem_inputSet,
    pinchFlow_contDiff_and_bijective.1.continuous.continuousOn,
    pinchFlow_contDiff_and_bijective.2.1, ?_, contDiff_id,
    30, 30, by norm_num, by norm_num,
    fun x hx ↦ ⟨fun θ hθ ↦ norm_fderiv_pinchH_comp_le hx hθ, norm_fderiv_pinchHb_comp_le hx⟩,
    pinchTraj_isGlobalForwardODESol, ⟨le_rfl, by norm_num, fun t _ ↦ ?_⟩, ?_, ?_⟩
  · simpa using
      pinchCtrl_satisfies_backup_condition id id ODE.isClassKInf_id ODE.isClassKInf_id
  · simp [romDiscrepancy_apply]
  · rw [show pinchTraj 0 = 0 from by ext i; fin_cases i <;> simp [pinchTraj]]
    have hz := zero_mem_pinchEnlargedSet
    simp only [mem_backupEnlargedSet_iff, mem_superlevelSet_iff] at hz
    simp only [mem_idealTrackingSafeSet_iff, idealTrackingBarrier_apply, id_eq,
      mul_zero, zero_mul, zero_div, sub_zero]
    exact hz
  · intro hsafe
    have h1 := hsafe 1 (by norm_num)
    simp only [mem_idealTrackingSafeSet_iff, idealTrackingBarrier_apply, id_eq,
      mul_zero, zero_mul, zero_div, sub_zero] at h1
    exact pinchTraj_one_not_mem_enlargedSet
      (mem_backupEnlargedSet_iff.mpr ⟨fun θ hθ ↦ mem_superlevelSet_iff.mpr (h1.1 θ hθ),
        mem_superlevelSet_iff.mpr h1.2⟩)

end PinchCounterexample

end Papers.arxiv_2303_03247

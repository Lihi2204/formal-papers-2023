module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Backes, Davor Dragičević, Xiao Tang,
   "Parameterized shadowing for nonautonomous dynamics", arXiv:2302.12603,
   https://arxiv.org/abs/2302.12603, DOI: https://doi.org/10.1016/j.jmaa.2023.127584. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.NonautonomousDichotomy.LinearPropagator

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Parameterized Continuous-Time Shadowing and Hyers–Ulam Stability for Semilinear ODEs

This module formalizes continuous-time shadowing and parameterized Hyers–Ulam stability for
nonautonomous semilinear ODEs $x'(t) = A(t) x(t) + f_\lambda(t, x(t))$ on an arbitrary real Banach
space $X$, together with the Green integral operator on $\mathbb{R} \to_b X$ and the
variation-of-constants representation of the shadowing operator $\mathcal{T}_\lambda$.

## Main declarations

- `Papers.arxiv_2302_12603.IsLinearODESol`,
  `Papers.arxiv_2302_12603.HasNoNonzeroBoundedLinearODESol`,
  `Papers.arxiv_2302_12603.isLinearODESol_iff_linearODEEvol`,
  `Papers.arxiv_2302_12603.odeGreenKernel`, `Papers.arxiv_2302_12603.IsSemilinearODESol`,
  `Papers.arxiv_2302_12603.odeContractionConst`, `Papers.arxiv_2302_12603.odeErrorConst`.
- `Papers.arxiv_2302_12603.odeGreenIntegral`,
  `Papers.arxiv_2302_12603.odeGreenIntegral_eq_sub_Iic_Ioi`,
  `Papers.arxiv_2302_12603.integrable_odeGreenKernel_apply`,
  `Papers.arxiv_2302_12603.odeGreenIntegral_eq_linearODEEvol_zero`,
  `Papers.arxiv_2302_12603.continuous_odeGreenIntegral`,
  `Papers.arxiv_2302_12603.odeGreenIntegralBCF`.
- `Papers.arxiv_2302_12603.odeResidual`, `Papers.arxiv_2302_12603.odeShadowingOpFun`,
  `Papers.arxiv_2302_12603.odeShadowingOp`, `Papers.arxiv_2302_12603.odeShadowingFixedPoint`,
  `Papers.arxiv_2302_12603.odeShadowedSol`,
  `Papers.arxiv_2302_12603.existsUnique_isSemilinearODESol`,
  `Papers.arxiv_2302_12603.HasODEExponentialDichotomy`,
  `Papers.arxiv_2302_12603.existsUnique_isSemilinearODESol_of_exponentialDichotomy`,
  `Papers.arxiv_2302_12603.hasODEExponentialDichotomy_prodMap_neg_id_id`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2302.12603`) Sections 2
(`\label{lde}`–`\label{PR}`) and 3.2 (Definition 1 and `\label{hh}`).

-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2302_12603

open BoundedContinuousFunction Dynamics Filter Function MeasureTheory Set
open scoped NNReal Topology

/-! ### 1. Linear and semilinear ODE carriers, Green kernel, and integral constants -/

section LinearAndSemilinearODE
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- `IsLinearODESol A x` states that $x'(t) = A(t) x(t)$ holds for all $t \in \mathbb{R}$. -/
def IsLinearODESol (A : ℝ → X →L[ℝ] X) (x : ℝ → X) : Prop := ∀ t : ℝ, HasDerivAt x (A t (x t)) t
lemma isLinearODESol_def (A : ℝ → X →L[ℝ] X) (x : ℝ → X) :
    IsLinearODESol A x = ∀ t : ℝ, HasDerivAt x (A t (x t)) t := rfl
@[simp, grind =] lemma isLinearODESol_iff {A : ℝ → X →L[ℝ] X} {x : ℝ → X} :
    IsLinearODESol A x ↔ ∀ t : ℝ, HasDerivAt x (A t (x t)) t := Iff.rfl

/-- `HasNoNonzeroBoundedLinearODESol A` asserts that every globally bounded solution of
$x'(t) = A(t) x(t)$ vanishes identically. -/
def HasNoNonzeroBoundedLinearODESol (A : ℝ → X →L[ℝ] X) : Prop :=
  ∀ x : ℝ → X, IsLinearODESol A x → Bornology.IsBounded (Set.range x) → x = 0
lemma hasNoNonzeroBoundedLinearODESol_def (A : ℝ → X →L[ℝ] X) : HasNoNonzeroBoundedLinearODESol A =
    (∀ x : ℝ → X, IsLinearODESol A x → Bornology.IsBounded (Set.range x) → x = 0) := rfl
@[simp, grind =] lemma hasNoNonzeroBoundedLinearODESol_iff {A : ℝ → X →L[ℝ] X} :
    HasNoNonzeroBoundedLinearODESol A ↔
      ∀ x : ℝ → X, IsLinearODESol A x → Bornology.IsBounded (Set.range x) → x = 0 := Iff.rfl

/-- Piecewise Green operator kernel $\mathcal{G}(t, s)$: equal to $T(t, s) \circ P(s)$ for
$s \le t$ and $-(T(t, s) \circ (\mathrm{Id} - P(s)))$ for $t < s$. -/
def odeGreenKernel (A P : ℝ → X →L[ℝ] X) (t s : ℝ) : X →L[ℝ] X :=
  if s ≤ t then (linearODEEvol A t s).comp (P s)
  else -((linearODEEvol A t s).comp (ContinuousLinearMap.id ℝ X - P s))
lemma odeGreenKernel_def (A P : ℝ → X →L[ℝ] X) (t s : ℝ) :
    odeGreenKernel A P t s = if s ≤ t then (linearODEEvol A t s).comp (P s)
      else -((linearODEEvol A t s).comp (ContinuousLinearMap.id ℝ X - P s)) := rfl
@[simp, grind =] lemma odeGreenKernel_of_le (A P : ℝ → X →L[ℝ] X) {t s : ℝ} (h : s ≤ t) :
    odeGreenKernel A P t s = (linearODEEvol A t s).comp (P s) := by simp [odeGreenKernel_def, h]
@[simp, grind =] lemma odeGreenKernel_of_lt (A P : ℝ → X →L[ℝ] X) {t s : ℝ} (h : t < s) :
    odeGreenKernel A P t s = -((linearODEEvol A t s).comp (ContinuousLinearMap.id ℝ X - P s)) := by
  simp [odeGreenKernel_def, not_le.mpr h]

/-- `IsSemilinearODESol A f x` states that $x'(t) = A(t) x(t) + f(t, x(t))$ for all $t$. -/
def IsSemilinearODESol (A : ℝ → X →L[ℝ] X) (f : ℝ × X → X) (x : ℝ → X) : Prop :=
  ∀ t : ℝ, HasDerivAt x (A t (x t) + f (t, x t)) t
lemma isSemilinearODESol_def (A : ℝ → X →L[ℝ] X) (f : ℝ × X → X) (x : ℝ → X) :
    IsSemilinearODESol A f x = ∀ t : ℝ, HasDerivAt x (A t (x t) + f (t, x t)) t := rfl
@[simp, grind =] lemma isSemilinearODESol_iff {A : ℝ → X →L[ℝ] X} {f : ℝ × X → X} {x : ℝ → X} :
    IsSemilinearODESol A f x ↔ ∀ t : ℝ, HasDerivAt x (A t (x t) + f (t, x t)) t := Iff.rfl

/-- Contraction constant
$q = \sup_{t \in \mathbb{R}} \int c(s) \|\mathcal{G}(t, s)\|\,\mathrm{d}s$. -/
def odeContractionConst (A P : ℝ → X →L[ℝ] X) (c : ℝ → ℝ) : ℝ :=
  ⨆ t : ℝ, ∫ s, c s * ‖odeGreenKernel A P t s‖
lemma odeContractionConst_def (A P : ℝ → X →L[ℝ] X) (c : ℝ → ℝ) :
    odeContractionConst A P c = ⨆ t : ℝ, ∫ s, c s * ‖odeGreenKernel A P t s‖ := rfl
/-- Residual error constant $L = \sup_{t \in \mathbb{R}} \int \varepsilon(s)
\|\mathcal{G}(t, s)\|\,\mathrm{d}s$. -/
def odeErrorConst (A P : ℝ → X →L[ℝ] X) (ε : ℝ → ℝ) : ℝ :=
  ⨆ t : ℝ, ∫ s, ε s * ‖odeGreenKernel A P t s‖
lemma odeErrorConst_def (A P : ℝ → X →L[ℝ] X) (ε : ℝ → ℝ) :
    odeErrorConst A P ε = ⨆ t : ℝ, ∫ s, ε s * ‖odeGreenKernel A P t s‖ := rfl
lemma odeContractionConst_nonneg {A P : ℝ → X →L[ℝ] X} {c : ℝ → ℝ} (hc_nonneg : ∀ s : ℝ, 0 ≤ c s)
    (hq_bdd : BddAbove (Set.range fun t : ℝ ↦ ∫ s, c s * ‖odeGreenKernel A P t s‖)) :
    0 ≤ odeContractionConst A P c :=
  (integral_nonneg fun s ↦ mul_nonneg (hc_nonneg s) (norm_nonneg _)).trans (le_ciSup hq_bdd 0)
lemma odeErrorConst_nonneg {A P : ℝ → X →L[ℝ] X} {ε : ℝ → ℝ} (hε_pos : ∀ s : ℝ, 0 < ε s)
    (hL_bdd : BddAbove (Set.range fun t : ℝ ↦ ∫ s, ε s * ‖odeGreenKernel A P t s‖)) :
    0 ≤ odeErrorConst A P ε :=
  (integral_nonneg fun s ↦ mul_nonneg (hε_pos s).le (norm_nonneg _)).trans (le_ciSup hL_bdd 0)
end LinearAndSemilinearODE

section PropagatorCharacterization
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
private lemma continuous_linearODEEvol_fst {A : ℝ → X →L[ℝ] X} (hA : Continuous A) (s : ℝ) :
    Continuous (fun t ↦ linearODEEvol A t s) :=
  continuous_iff_continuousAt.mpr fun t ↦
    ((isLinearODEEvol_linearODEEvol hA).hasDerivAt_fst t s).continuousAt
private lemma continuous_linearODEEvol_snd {A : ℝ → X →L[ℝ] X} (hA : Continuous A) (t : ℝ) :
    Continuous (fun s ↦ linearODEEvol A t s) :=
  continuous_iff_continuousAt.mpr fun s ↦
    ((isLinearODEEvol_linearODEEvol hA).hasDerivAt_snd hA t s).continuousAt

/-- Propagator characterization of solutions to $x'(t) = A(t) x(t)$: when $A$ is continuous on a
Banach space $X$, `IsLinearODESol A x` holds iff $x(t) = T(t, s) x(s)$ for all $t, s$. -/
theorem isLinearODESol_iff_linearODEEvol {A : ℝ → X →L[ℝ] X} (hA : Continuous A) {x : ℝ → X} :
    IsLinearODESol A x ↔ ∀ t s : ℝ, x t = linearODEEvol A t s (x s) := by
  have hT := isLinearODEEvol_linearODEEvol hA; constructor
  · intro hx t s
    have hd : ∀ σ : ℝ, HasDerivAt (fun τ ↦ linearODEEvol A t τ (x τ)) 0 σ := fun σ ↦
      ((hT.hasDerivAt_snd hA t σ).clm_apply (hx σ)).congr_deriv (by simp)
    simpa [hT.diag t] using (is_const_of_deriv_eq_zero (fun σ ↦ (hd σ).differentiableAt)
      (fun σ ↦ (hd σ).deriv) s t).symm
  · intro hevol t
    have hx_eq : x = fun τ ↦ linearODEEvol A τ 0 (x 0) := funext fun τ ↦ hevol τ 0
    have hd : HasDerivAt (fun τ ↦ linearODEEvol A τ 0 (x 0))
        (A t (linearODEEvol A t 0 (x 0))) t := by
      simpa only [ContinuousLinearMap.comp_apply, map_zero, add_zero] using
        (hT.hasDerivAt_fst t 0).clm_apply (hasDerivAt_const t (x 0))
    simpa only [← hevol t 0, ← hx_eq] using hd
end PropagatorCharacterization

/-! ### 2. Reusable Green integral operator on $\mathbb{R} \to_b X$ -/

section GreenIntegralBasic
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Whole-line Green integral operator
$(\mathcal{G} g)(t) = \int \mathcal{G}(t, s) g(s)\,\mathrm{d}s$. -/
def odeGreenIntegral (A P : ℝ → X →L[ℝ] X) (g : ℝ → X) (t : ℝ) : X :=
  ∫ s, odeGreenKernel A P t s (g s)
lemma odeGreenIntegral_def (A P : ℝ → X →L[ℝ] X) (g : ℝ → X) (t : ℝ) :
    odeGreenIntegral A P g t = ∫ s, odeGreenKernel A P t s (g s) := rfl

/-- Splitting of `odeGreenIntegral` into integration over $(-\infty, t]$ and $(t, \infty)$. -/
theorem odeGreenIntegral_eq_sub_Iic_Ioi {A P : ℝ → X →L[ℝ] X} {g : ℝ → X} {t : ℝ}
    (hg_int : Integrable (fun s ↦ odeGreenKernel A P t s (g s))) :
    odeGreenIntegral A P g t = (∫ s in Iic t, linearODEEvol A t s (P s (g s))) -
      ∫ s in Ioi t, linearODEEvol A t s ((ContinuousLinearMap.id ℝ X - P s) (g s)) := by
  have h1 : ∫ s in Iic t, odeGreenKernel A P t s (g s) =
      ∫ s in Iic t, linearODEEvol A t s (P s (g s)) :=
    setIntegral_congr_fun measurableSet_Iic fun s hs ↦ by simp [odeGreenKernel_of_le A P hs]
  have h2 : ∫ s in Ioi t, odeGreenKernel A P t s (g s) =
      -(∫ s in Ioi t, linearODEEvol A t s ((ContinuousLinearMap.id ℝ X - P s) (g s))) := by
    rw [← integral_neg]
    exact setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ by simp [odeGreenKernel_of_lt A P hs]
  have hsplit := integral_add_compl (s := Iic t) measurableSet_Iic hg_int
  rw [compl_Iic, h1, h2] at hsplit; rw [odeGreenIntegral_def, ← hsplit, sub_eq_add_neg]

@[simp, grind =] lemma odeGreenIntegral_zero (A P : ℝ → X →L[ℝ] X) (t : ℝ) :
    odeGreenIntegral A P 0 t = 0 := by simp [odeGreenIntegral_def]
lemma odeGreenIntegral_add {A P : ℝ → X →L[ℝ] X} {g₁ g₂ : ℝ → X} {t : ℝ}
    (hg₁ : Integrable (fun s ↦ odeGreenKernel A P t s (g₁ s)))
    (hg₂ : Integrable (fun s ↦ odeGreenKernel A P t s (g₂ s))) :
    odeGreenIntegral A P (g₁ + g₂) t = odeGreenIntegral A P g₁ t + odeGreenIntegral A P g₂ t := by
  simp only [odeGreenIntegral_def, Pi.add_apply, map_add]; exact integral_add hg₁ hg₂
lemma odeGreenIntegral_sub {A P : ℝ → X →L[ℝ] X} {g₁ g₂ : ℝ → X} {t : ℝ}
    (hg₁ : Integrable (fun s ↦ odeGreenKernel A P t s (g₁ s)))
    (hg₂ : Integrable (fun s ↦ odeGreenKernel A P t s (g₂ s))) :
    odeGreenIntegral A P (g₁ - g₂) t = odeGreenIntegral A P g₁ t - odeGreenIntegral A P g₂ t := by
  simp only [odeGreenIntegral_def, Pi.sub_apply, map_sub]; exact integral_sub hg₁ hg₂
lemma odeGreenIntegral_smul {A P : ℝ → X →L[ℝ] X} (r : ℝ) (g : ℝ → X) (t : ℝ) :
    odeGreenIntegral A P (r • g) t = r • odeGreenIntegral A P g t := by
  simp only [odeGreenIntegral_def, Pi.smul_apply, map_smul, integral_smul]

private lemma stronglyMeasurable_clm_apply {L : ℝ → X →L[ℝ] X} {g : ℝ → X}
    (hL : StronglyMeasurable L) (hg : StronglyMeasurable g) :
    StronglyMeasurable (fun s ↦ L s (g s)) :=
  (isBoundedBilinearMap_apply (E := X) (F := X) (𝕜 := ℝ)).continuous.comp_stronglyMeasurable
    (hL.prodMk hg)
private lemma intervalIntegrable_clm_apply_of_loc_bdd {L : ℝ → X →L[ℝ] X} (hL : Continuous L)
    {g : ℝ → X} (hg_meas : StronglyMeasurable g)
    (hg_loc : ∀ a b : ℝ, ∃ M : ℝ, ∀ s ∈ uIcc a b, ‖g s‖ ≤ M) (a b : ℝ) :
    IntervalIntegrable (fun s ↦ L s (g s)) volume a b := by
  rw [intervalIntegrable_iff]; obtain ⟨M, hM⟩ := hg_loc a b
  obtain ⟨C₁, hC₁⟩ := (isCompact_uIcc (a := a) (b := b)).exists_bound_of_continuousOn
    hL.continuousOn
  have hmeas := stronglyMeasurable_clm_apply hL.stronglyMeasurable hg_meas
  have hfin : volume (uIoc a b) < ⊤ := by rw [uIoc]; exact measure_Ioc_lt_top
  refine (integrableOn_const (C := max C₁ 0 * max M 0) (hs := hfin.ne)).mono'
    hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
  exact ((L s).le_opNorm (g s)).trans (mul_le_mul
    ((hC₁ s (uIoc_subset_uIcc hs)).trans (le_max_left _ _))
    ((hM s (uIoc_subset_uIcc hs)).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _))
end GreenIntegralBasic

section GreenIntegralComplete
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- For continuous $A, P$, $s \mapsto \mathcal{G}(t, s)$ is strongly measurable on $\mathbb{R}$. -/
theorem stronglyMeasurable_odeGreenKernel {A P : ℝ → X →L[ℝ] X}
    (hA : Continuous A) (hP : Continuous P) (t : ℝ) :
    StronglyMeasurable (odeGreenKernel A P t) := by
  have hc1 : Continuous (fun s ↦ (linearODEEvol A t s).comp (P s)) :=
    (ContinuousLinearMap.compL ℝ X X X).continuous₂.comp
      ((continuous_linearODEEvol_snd hA t).prodMk hP)
  have hc2 : Continuous
      (fun s ↦ -((linearODEEvol A t s).comp (ContinuousLinearMap.id ℝ X - P s))) :=
    ((ContinuousLinearMap.compL ℝ X X X).continuous₂.comp
      ((continuous_linearODEEvol_snd hA t).prodMk (continuous_const.sub hP))).neg
  have hpw : odeGreenKernel A P t = (Iic t).piecewise (fun s ↦ (linearODEEvol A t s).comp (P s))
      (fun s ↦ -((linearODEEvol A t s).comp (ContinuousLinearMap.id ℝ X - P s))) := by
    ext s x; by_cases hst : s ≤ t <;> simp [Set.piecewise, hst, lt_of_not_ge]
  rw [hpw]
  exact StronglyMeasurable.piecewise measurableSet_Iic hc1.stronglyMeasurable hc2.stronglyMeasurable

/-- Integrability and norm bound for $s \mapsto \mathcal{G}(t, s) g(s)$ under
$\|g(s)\| \le w(s)$. -/
theorem integrable_odeGreenKernel_apply {A P : ℝ → X →L[ℝ] X} {g : ℝ → X} {w : ℝ → ℝ} {t : ℝ}
    (hA : Continuous A) (hP : Continuous P) (hg_meas : StronglyMeasurable g)
    (hw : ∀ s : ℝ, ‖g s‖ ≤ w s) (hw_int : Integrable (fun s ↦ w s * ‖odeGreenKernel A P t s‖)) :
    Integrable (fun s ↦ odeGreenKernel A P t s (g s)) ∧
      ‖odeGreenIntegral A P g t‖ ≤ ∫ s, w s * ‖odeGreenKernel A P t s‖ := by
  have hmeas := stronglyMeasurable_clm_apply (stronglyMeasurable_odeGreenKernel hA hP t) hg_meas
  have hdom : ∀ᵐ s ∂volume, ‖odeGreenKernel A P t s (g s)‖ ≤ w s * ‖odeGreenKernel A P t s‖ :=
    Eventually.of_forall fun s ↦ (((odeGreenKernel A P t s).le_opNorm (g s)).trans
      (mul_le_mul_of_nonneg_left (hw s) (norm_nonneg _))).trans_eq (mul_comm _ _)
  exact ⟨hw_int.mono' hmeas.aestronglyMeasurable hdom, norm_integral_le_of_norm_le hw_int hdom⟩

private lemma odeGreenIntegral_eq_linearODEEvol_aux {A P : ℝ → X →L[ℝ] X} {g : ℝ → X}
    (hA : Continuous A) (hg_int : ∀ t : ℝ, Integrable (fun s ↦ odeGreenKernel A P t s (g s)))
    (hp_int : ∀ t : ℝ, IntegrableOn (fun s ↦ linearODEEvol A 0 s (P s (g s))) (Iic t))
    (hm_int : ∀ t : ℝ, IntegrableOn
      (fun s ↦ linearODEEvol A 0 s ((ContinuousLinearMap.id ℝ X - P s) (g s))) (Ioi t)) (t : ℝ) :
    odeGreenIntegral A P g t = linearODEEvol A t 0
      (((∫ s in Iic 0, linearODEEvol A 0 s (P s (g s))) +
          ∫ s in (0 : ℝ)..t, linearODEEvol A 0 s (P s (g s))) -
        ((∫ s in Ioi 0, linearODEEvol A 0 s ((ContinuousLinearMap.id ℝ X - P s) (g s))) -
          ∫ s in (0 : ℝ)..t, linearODEEvol A 0 s ((ContinuousLinearMap.id ℝ X - P s) (g s)))) := by
  have hT := isLinearODEEvol_linearODEEvol hA; rw [odeGreenIntegral_eq_sub_Iic_Ioi (hg_int t)]
  have hf1 : ∫ s in Iic t, linearODEEvol A t s (P s (g s)) =
      linearODEEvol A t 0 (∫ s in Iic t, linearODEEvol A 0 s (P s (g s))) := by
    rw [← (linearODEEvol A t 0).integral_comp_comm (hp_int t)]
    exact setIntegral_congr_fun measurableSet_Iic fun s _ ↦ (hT.comp_apply hA t 0 s _).symm
  have hf2 : ∫ s in Ioi t, linearODEEvol A t s ((ContinuousLinearMap.id ℝ X - P s) (g s)) =
      linearODEEvol A t 0
        (∫ s in Ioi t, linearODEEvol A 0 s ((ContinuousLinearMap.id ℝ X - P s) (g s))) := by
    rw [← (linearODEEvol A t 0).integral_comp_comm (hm_int t)]
    exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ (hT.comp_apply hA t 0 s _).symm
  rw [hf1, hf2, ← map_sub,
    eq_add_of_sub_eq' (intervalIntegral.integral_Iic_sub_Iic (hp_int 0) (hp_int t)),
    eq_sub_of_add_eq' (intervalIntegral.integral_interval_add_Ioi (hm_int 0) (hm_int t))]

/-- Propagator factorization of `odeGreenIntegral` through $t = 0$: whenever $A$ is continuous and
$s \mapsto \mathcal{G}(t, s) g(s)$ is integrable for every $t \in \mathbb{R}$,
$(\mathcal{G} g)(t) = T(t, 0)((\mathcal{G} g)(0) + \int_0^t T(0, s) g(s)\,\mathrm{d}s)$. -/
theorem odeGreenIntegral_eq_linearODEEvol_zero {A P : ℝ → X →L[ℝ] X} {g : ℝ → X}
    (hA : Continuous A) (hg_int : ∀ t : ℝ, Integrable (fun s ↦ odeGreenKernel A P t s (g s))) :
    (∀ a b : ℝ, IntervalIntegrable (fun s ↦ linearODEEvol A 0 s (g s)) volume a b) ∧
      ∀ t : ℝ, odeGreenIntegral A P g t = linearODEEvol A t 0
        (odeGreenIntegral A P g 0 + ∫ s in (0 : ℝ)..t, linearODEEvol A 0 s (g s)) := by
  have hT := isLinearODEEvol_linearODEEvol hA
  set hp : ℝ → X := fun s ↦ linearODEEvol A 0 s (P s (g s))
  set hm : ℝ → X := fun s ↦ linearODEEvol A 0 s ((ContinuousLinearMap.id ℝ X - P s) (g s))
  have hp_int : ∀ t : ℝ, IntegrableOn hp (Iic t) := fun t ↦
    (integrableOn_congr_fun (fun s hs ↦ by
      dsimp only [Function.comp_def, hp]
      rw [odeGreenKernel_of_le A P hs, ContinuousLinearMap.comp_apply, hT.comp_apply hA 0 t s])
      measurableSet_Iic).mp ((linearODEEvol A 0 t).integrable_comp (hg_int t).integrableOn)
  have hm_int : ∀ t : ℝ, IntegrableOn hm (Ioi t) := fun t ↦
    (integrableOn_congr_fun (fun s hs ↦ by
      dsimp only [Function.comp_def, hm]
      simp only [odeGreenKernel_of_lt A P hs, neg_apply, map_neg, neg_neg,
        ContinuousLinearMap.comp_apply, hT.comp_apply hA 0 t s])
      measurableSet_Ioi).mp ((-(linearODEEvol A 0 t)).integrable_comp (hg_int t).integrableOn)
  have hp_ii : ∀ a b : ℝ, IntervalIntegrable hp volume a b := fun a b ↦
    intervalIntegrable_iff.mpr <| (hp_int (max a b)).mono_set fun _ hs ↦ hs.2
  have hm_ii : ∀ a b : ℝ, IntervalIntegrable hm volume a b := fun a b ↦
    intervalIntegrable_iff.mpr <| (hm_int (min a b)).mono_set fun _ hs ↦ hs.1
  have hsum : ∀ s : ℝ, hp s + hm s = linearODEEvol A 0 s (g s) := fun s ↦ by
    simp only [hp, hm, ← map_add, sub_apply, ContinuousLinearMap.id_apply, add_sub_cancel]
  refine ⟨fun a b ↦ ((hp_ii a b).add (hm_ii a b)).congr fun s _ ↦ hsum s, fun t ↦ ?_⟩
  rw [odeGreenIntegral_eq_linearODEEvol_aux hA hg_int hp_int hm_int t,
    odeGreenIntegral_eq_sub_Iic_Ioi (hg_int 0)]
  have hint_sum : (∫ s in (0 : ℝ)..t, hp s) + (∫ s in (0 : ℝ)..t, hm s) =
      ∫ s in (0 : ℝ)..t, linearODEEvol A 0 s (g s) := by
    rw [← intervalIntegral.integral_add (hp_ii 0 t) (hm_ii 0 t)]
    exact intervalIntegral.integral_congr fun s _ ↦ hsum s
  congr 1; rw [← hint_sum]; abel

/-- Continuity of `odeGreenIntegral A P g` on $\mathbb{R}$. -/
theorem continuous_odeGreenIntegral {A P : ℝ → X →L[ℝ] X} {g : ℝ → X}
    (hA : Continuous A) (hP : Continuous P) (hg_meas : StronglyMeasurable g)
    (hg_loc : ∀ a b : ℝ, ∃ M : ℝ, ∀ s ∈ uIcc a b, ‖g s‖ ≤ M)
    (hg_int : ∀ t : ℝ, Integrable (fun s ↦ odeGreenKernel A P t s (g s))) :
    Continuous (odeGreenIntegral A P g) := by
  set hp : ℝ → X := fun s ↦ ((linearODEEvol A 0 s).comp (P s)) (g s)
  set hm : ℝ → X := fun s ↦ ((linearODEEvol A 0 s).comp (ContinuousLinearMap.id ℝ X - P s)) (g s)
  have hcp : Continuous (fun s ↦ (linearODEEvol A 0 s).comp (P s)) :=
    (ContinuousLinearMap.compL ℝ X X X).continuous₂.comp
      ((continuous_linearODEEvol_snd hA 0).prodMk hP)
  have hcm : Continuous (fun s ↦ (linearODEEvol A 0 s).comp (ContinuousLinearMap.id ℝ X - P s)) :=
    (ContinuousLinearMap.compL ℝ X X X).continuous₂.comp
      ((continuous_linearODEEvol_snd hA 0).prodMk (continuous_const.sub hP))
  have hp_ii := intervalIntegrable_clm_apply_of_loc_bdd hcp hg_meas hg_loc
  have hm_ii := intervalIntegrable_clm_apply_of_loc_bdd hcm hg_meas hg_loc
  have hp_int0 : IntegrableOn hp (Iic 0) := (integrableOn_congr_fun
    (fun s hs ↦ by simp [hp, odeGreenKernel_of_le A P hs]) measurableSet_Iic).mp
    (hg_int 0).integrableOn
  have hm_int0 : IntegrableOn hm (Ioi 0) := (integrableOn_congr_fun
    (fun s hs ↦ by simp [hm, odeGreenKernel_of_lt A P hs]) measurableSet_Ioi).mp
    (hg_int 0).integrableOn.neg
  have hp_int : ∀ t : ℝ, IntegrableOn hp (Iic t) := fun t ↦ (le_total t 0).elim
    (fun ht0 ↦ hp_int0.mono_set (Iic_subset_Iic.mpr ht0)) fun h0t ↦ by
      rw [← Iic_union_Ioc_eq_Iic h0t]
      exact hp_int0.union ((intervalIntegrable_iff_integrableOn_Ioc_of_le h0t).mp (hp_ii 0 t))
  have hm_int : ∀ t : ℝ, IntegrableOn hm (Ioi t) := fun t ↦ (le_total 0 t).elim
    (fun h0t ↦ hm_int0.mono_set (Ioi_subset_Ioi h0t)) fun ht0 ↦ by
      rw [← Ioc_union_Ioi_eq_Ioi ht0]
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht0).mp (hm_ii t 0)).union hm_int0
  rw [funext (odeGreenIntegral_eq_linearODEEvol_aux hA hg_int hp_int hm_int)]
  exact (continuous_linearODEEvol_fst hA 0).clm_apply
    ((continuous_const.add (intervalIntegral.continuous_primitive hp_ii 0)).sub
      (continuous_const.sub (intervalIntegral.continuous_primitive hm_ii 0)))

section BCFAPI
variable {A P : ℝ → X →L[ℝ] X} (hA : Continuous A) (hP : Continuous P)

section BCFUnary
variable {g : ℝ → X} (hg_meas : StronglyMeasurable g)
  (hg_loc : ∀ a b : ℝ, ∃ K : ℝ, ∀ s ∈ uIcc a b, ‖g s‖ ≤ K)
  (hg_int : ∀ t : ℝ, Integrable (fun s ↦ odeGreenKernel A P t s (g s)))

/-- Bundled bounded continuous function in $\mathbb{R} \to_b X$ induced by
`odeGreenIntegral A P g`. -/
def odeGreenIntegralBCF {M : ℝ} (hM : ∀ t : ℝ, ‖odeGreenIntegral A P g t‖ ≤ M) :
    ℝ →ᵇ X := BoundedContinuousFunction.ofNormedAddCommGroup (odeGreenIntegral A P g)
  (continuous_odeGreenIntegral hA hP hg_meas hg_loc hg_int) M hM
lemma odeGreenIntegralBCF_def {M : ℝ} (hM : ∀ t : ℝ, ‖odeGreenIntegral A P g t‖ ≤ M) :
    odeGreenIntegralBCF hA hP hg_meas hg_loc hg_int hM =
      BoundedContinuousFunction.ofNormedAddCommGroup (odeGreenIntegral A P g)
        (continuous_odeGreenIntegral hA hP hg_meas hg_loc hg_int) M hM := rfl
@[simp, grind =] lemma odeGreenIntegralBCF_apply {M : ℝ}
    (hM : ∀ t : ℝ, ‖odeGreenIntegral A P g t‖ ≤ M) (t : ℝ) :
    odeGreenIntegralBCF hA hP hg_meas hg_loc hg_int hM t = odeGreenIntegral A P g t := rfl

/-- Uniform norm bound $\| \mathrm{odeGreenIntegralBCF}\dots \| \le M$. -/
theorem norm_odeGreenIntegralBCF_le {M : ℝ}
    (hM : ∀ t : ℝ, ‖odeGreenIntegral A P g t‖ ≤ M) :
    ‖odeGreenIntegralBCF hA hP hg_meas hg_loc hg_int hM‖ ≤ M :=
  BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ ((norm_nonneg _).trans (hM 0)) hM
lemma odeGreenIntegralBCF_smul (r : ℝ)
    (hrg_loc : ∀ a b : ℝ, ∃ K : ℝ, ∀ s ∈ uIcc a b, ‖(r • g) s‖ ≤ K)
    (hrg_int : ∀ t : ℝ, Integrable (fun s ↦ odeGreenKernel A P t s ((r • g) s)))
    {M Mr : ℝ} (hM : ∀ t : ℝ, ‖odeGreenIntegral A P g t‖ ≤ M)
    (hMr : ∀ t : ℝ, ‖odeGreenIntegral A P (r • g) t‖ ≤ Mr) :
    odeGreenIntegralBCF hA hP (hg_meas.const_smul r) hrg_loc hrg_int hMr =
      r • odeGreenIntegralBCF hA hP hg_meas hg_loc hg_int hM := by
  ext t; exact odeGreenIntegral_smul r g t
end BCFUnary

section BCFBinary
variable {g₁ g₂ : ℝ → X} (hg₁_meas : StronglyMeasurable g₁) (hg₂_meas : StronglyMeasurable g₂)
  (hg₁_loc : ∀ a b : ℝ, ∃ K : ℝ, ∀ s ∈ uIcc a b, ‖g₁ s‖ ≤ K)
  (hg₂_loc : ∀ a b : ℝ, ∃ K : ℝ, ∀ s ∈ uIcc a b, ‖g₂ s‖ ≤ K)
  (hg₁_int : ∀ t : ℝ, Integrable (fun s ↦ odeGreenKernel A P t s (g₁ s)))
  (hg₂_int : ∀ t : ℝ, Integrable (fun s ↦ odeGreenKernel A P t s (g₂ s)))
lemma odeGreenIntegralBCF_add (h₁₂_loc : ∀ a b : ℝ, ∃ K : ℝ, ∀ s ∈ uIcc a b, ‖(g₁ + g₂) s‖ ≤ K)
    (h₁₂_int : ∀ t : ℝ, Integrable (fun s ↦ odeGreenKernel A P t s ((g₁ + g₂) s)))
    {M₁ M₂ M₁₂ : ℝ} (hM₁ : ∀ t : ℝ, ‖odeGreenIntegral A P g₁ t‖ ≤ M₁)
    (hM₂ : ∀ t : ℝ, ‖odeGreenIntegral A P g₂ t‖ ≤ M₂)
    (hM₁₂ : ∀ t : ℝ, ‖odeGreenIntegral A P (g₁ + g₂) t‖ ≤ M₁₂) :
    odeGreenIntegralBCF hA hP (hg₁_meas.add hg₂_meas) h₁₂_loc h₁₂_int hM₁₂ =
      odeGreenIntegralBCF hA hP hg₁_meas hg₁_loc hg₁_int hM₁ +
        odeGreenIntegralBCF hA hP hg₂_meas hg₂_loc hg₂_int hM₂ := by
  ext t; exact odeGreenIntegral_add (hg₁_int t) (hg₂_int t)
lemma odeGreenIntegralBCF_sub (h₁₂_loc : ∀ a b : ℝ, ∃ K : ℝ, ∀ s ∈ uIcc a b, ‖(g₁ - g₂) s‖ ≤ K)
    (h₁₂_int : ∀ t : ℝ, Integrable (fun s ↦ odeGreenKernel A P t s ((g₁ - g₂) s)))
    {M₁ M₂ M₁₂ : ℝ} (hM₁ : ∀ t : ℝ, ‖odeGreenIntegral A P g₁ t‖ ≤ M₁)
    (hM₂ : ∀ t : ℝ, ‖odeGreenIntegral A P g₂ t‖ ≤ M₂)
    (hM₁₂ : ∀ t : ℝ, ‖odeGreenIntegral A P (g₁ - g₂) t‖ ≤ M₁₂) :
    odeGreenIntegralBCF hA hP (hg₁_meas.sub hg₂_meas) h₁₂_loc h₁₂_int hM₁₂ =
      odeGreenIntegralBCF hA hP hg₁_meas hg₁_loc hg₁_int hM₁ -
        odeGreenIntegralBCF hA hP hg₂_meas hg₂_loc hg₂_int hM₂ := by
  ext t; exact odeGreenIntegral_sub (hg₁_int t) (hg₂_int t)
end BCFBinary
end BCFAPI
end GreenIntegralComplete

/-! ### 3. Parameterized shadowing operator $\mathcal{T}_\lambda$ and variation of constants -/

section ShadowingOperatorDefs
variable {E X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Pointwise residual $A(s) y_\lambda(s) + f_\lambda(s, y_\lambda(s) + z(s)) - y_\lambda'(s)$. -/
def odeResidual (A : ℝ → X →L[ℝ] X) (f : E → ℝ × X → X) (y : E → ℝ → X) (lam : E) (z : ℝ →ᵇ X)
    (s : ℝ) : X := A s (y lam s) + f lam (s, y lam s + z s) - deriv (y lam) s
lemma odeResidual_def (A : ℝ → X →L[ℝ] X) (f : E → ℝ × X → X) (y : E → ℝ → X) (lam : E)
    (z : ℝ →ᵇ X) (s : ℝ) :
    odeResidual A f y lam z s = A s (y lam s) + f lam (s, y lam s + z s) - deriv (y lam) s := rfl
@[simp, grind =] lemma odeResidual_apply (A : ℝ → X →L[ℝ] X) (f : E → ℝ × X → X) (y : E → ℝ → X)
    (lam : E) (z : ℝ →ᵇ X) (s : ℝ) :
    odeResidual A f y lam z s = A s (y lam s) + f lam (s, y lam s + z s) - deriv (y lam) s := rfl

/-- Pointwise shadowing integral operator
$(\mathcal{T}_\lambda z)(t) = \int \mathcal{G}(t, s)\,\mathrm{odeResidual}(s)\,\mathrm{d}s$. -/
def odeShadowingOpFun (A P : ℝ → X →L[ℝ] X) (f : E → ℝ × X → X) (y : E → ℝ → X) (lam : E)
    (z : ℝ →ᵇ X) (t : ℝ) : X := odeGreenIntegral A P (odeResidual A f y lam z) t
lemma odeShadowingOpFun_def (A P : ℝ → X →L[ℝ] X) (f : E → ℝ × X → X) (y : E → ℝ → X) (lam : E)
    (z : ℝ →ᵇ X) (t : ℝ) :
    odeShadowingOpFun A P f y lam z t = odeGreenIntegral A P (odeResidual A f y lam z) t := rfl
@[simp, grind =] lemma odeShadowingOpFun_apply (A P : ℝ → X →L[ℝ] X) (f : E → ℝ × X → X)
    (y : E → ℝ → X) (lam : E) (z : ℝ →ᵇ X) (t : ℝ) :
    odeShadowingOpFun A P f y lam z t = odeGreenIntegral A P (odeResidual A f y lam z) t := rfl

/-- Non-dependent bundled shadowing operator
$\mathcal{T}_\lambda : (\mathbb{R} \to_b X) \to (\mathbb{R} \to_b X)$. -/
def odeShadowingOp (A P : ℝ → X →L[ℝ] X) (f : E → ℝ × X → X) (y : E → ℝ → X)
    (lam : E) (z : ℝ →ᵇ X) : ℝ →ᵇ X := by
  classical
  exact if h : Continuous (odeShadowingOpFun A P f y lam z) ∧
      ∃ M : ℝ, ∀ t : ℝ, ‖odeShadowingOpFun A P f y lam z t‖ ≤ M
    then BoundedContinuousFunction.ofNormedAddCommGroup
      (odeShadowingOpFun A P f y lam z) h.1 h.2.choose h.2.choose_spec else 0
lemma odeShadowingOp_def (A P : ℝ → X →L[ℝ] X) (f : E → ℝ × X → X) (y : E → ℝ → X)
    (lam : E) (z : ℝ →ᵇ X) : odeShadowingOp A P f y lam z = by
      classical
      exact if h : Continuous (odeShadowingOpFun A P f y lam z) ∧
          ∃ M : ℝ, ∀ t : ℝ, ‖odeShadowingOpFun A P f y lam z t‖ ≤ M
        then BoundedContinuousFunction.ofNormedAddCommGroup
          (odeShadowingOpFun A P f y lam z) h.1 h.2.choose h.2.choose_spec else 0 := rfl

lemma odeShadowingOp_apply_of_continuous_bounded {A P : ℝ → X →L[ℝ] X} {f : E → ℝ × X → X}
    {y : E → ℝ → X} {lam : E} {z : ℝ →ᵇ X} (hc : Continuous (odeShadowingOpFun A P f y lam z))
    (hb : ∃ M : ℝ, ∀ t : ℝ, ‖odeShadowingOpFun A P f y lam z t‖ ≤ M) (t : ℝ) :
    odeShadowingOp A P f y lam z t = odeShadowingOpFun A P f y lam z t := by
  rw [odeShadowingOp_def]; split_ifs with h
  · rfl
  · exact absurd ⟨hc, hb⟩ h
private lemma norm_odeResidual_le {A : ℝ → X →L[ℝ] X} {f : E → ℝ × X → X} {c ε : ℝ → ℝ}
    {y : E → ℝ → X} {lam : E} (hc_nonneg : ∀ s : ℝ, 0 ≤ c s)
    (hf_lip : ∀ s : ℝ, ∀ x₁ x₂ : X, ‖f lam (s, x₁) - f lam (s, x₂)‖ ≤ c s * ‖x₁ - x₂‖)
    (hy_pse : ∀ s : ℝ, ‖deriv (y lam) s - A s (y lam s) - f lam (s, y lam s)‖ ≤ ε s)
    (z : ℝ →ᵇ X) (s : ℝ) : ‖odeResidual A f y lam z s‖ ≤ ε s + c s * ‖z‖ := by
  set r₀ : X := deriv (y lam) s - A s (y lam s) - f lam (s, y lam s)
  set r₁ : X := f lam (s, y lam s + z s) - f lam (s, y lam s)
  have hsplit : odeResidual A f y lam z s = -r₀ + r₁ := by simp only [odeResidual_def, r₀, r₁]; abel
  rw [hsplit]; refine (norm_add_le (-r₀) r₁).trans ?_; rw [norm_neg]
  refine (add_le_add (hy_pse s) (hf_lip s (y lam s + z s) (y lam s))).trans ?_
  rw [add_sub_cancel_left]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (z.norm_coe_le_norm s) (hc_nonneg s))

/-- Non-dependent fixed point $z_\lambda \in \mathbb{R} \to_b X$ of `odeShadowingOp A P f y lam`. -/
def odeShadowingFixedPoint (A P : ℝ → X →L[ℝ] X) (f : E → ℝ × X → X) (y : E → ℝ → X)
    (lam : E) : ℝ →ᵇ X := by
  classical exact if h : ∃! z : ℝ →ᵇ X, odeShadowingOp A P f y lam z = z then h.choose else 0
lemma odeShadowingFixedPoint_def (A P : ℝ → X →L[ℝ] X) (f : E → ℝ × X → X) (y : E → ℝ → X)
    (lam : E) : odeShadowingFixedPoint A P f y lam = by
      classical
      exact if h : ∃! z : ℝ →ᵇ X, odeShadowingOp A P f y lam z = z then h.choose else 0 := rfl

/-- Non-dependent shadowed solution $x_\lambda(t) = y_\lambda(t) + z_\lambda(t)$. -/
def odeShadowedSol (A P : ℝ → X →L[ℝ] X) (f : E → ℝ × X → X) (y : E → ℝ → X)
    (lam : E) (t : ℝ) : X := y lam t + odeShadowingFixedPoint A P f y lam t
lemma odeShadowedSol_def (A P : ℝ → X →L[ℝ] X) (f : E → ℝ × X → X) (y : E → ℝ → X)
    (lam : E) (t : ℝ) :
    odeShadowedSol A P f y lam t = y lam t + odeShadowingFixedPoint A P f y lam t := rfl
@[simp, grind =] lemma odeShadowedSol_apply (A P : ℝ → X →L[ℝ] X) (f : E → ℝ × X → X)
    (y : E → ℝ → X) (lam : E) (t : ℝ) :
    odeShadowedSol A P f y lam t = y lam t + odeShadowingFixedPoint A P f y lam t := rfl

/-- Exponential dichotomy for $x' = A(t) x$ on $\mathbb{R}$ with projection family
$P : \mathbb{R} \to X \to_L[\mathbb{R}] X$ and constants $D, \rho > 0$. -/
def HasODEExponentialDichotomy (A P : ℝ → X →L[ℝ] X) (D ρ : ℝ) : Prop :=
  0 < D ∧ 0 < ρ ∧ (∀ t : ℝ, IsIdempotentElem (P t)) ∧
    (∀ t s : ℝ, (linearODEEvol A t s).comp (P s) = (P t).comp (linearODEEvol A t s)) ∧
    ∀ t s : ℝ, ‖odeGreenKernel A P t s‖ ≤ D * Real.exp (-ρ * |t - s|)
lemma hasODEExponentialDichotomy_def (A P : ℝ → X →L[ℝ] X) (D ρ : ℝ) :
    HasODEExponentialDichotomy A P D ρ = (0 < D ∧ 0 < ρ ∧ (∀ t : ℝ, IsIdempotentElem (P t)) ∧
      (∀ t s : ℝ, (linearODEEvol A t s).comp (P s) = (P t).comp (linearODEEvol A t s)) ∧
      ∀ t s : ℝ, ‖odeGreenKernel A P t s‖ ≤ D * Real.exp (-ρ * |t - s|)) := rfl
@[simp, grind =] lemma hasODEExponentialDichotomy_iff {A P : ℝ → X →L[ℝ] X} {D ρ : ℝ} :
    HasODEExponentialDichotomy A P D ρ ↔ 0 < D ∧ 0 < ρ ∧ (∀ t : ℝ, IsIdempotentElem (P t)) ∧
      (∀ t s : ℝ, (linearODEEvol A t s).comp (P s) = (P t).comp (linearODEEvol A t s)) ∧
      ∀ t s : ℝ, ‖odeGreenKernel A P t s‖ ≤ D * Real.exp (-ρ * |t - s|) := Iff.rfl
end ShadowingOperatorDefs

section ShadowingOperatorEstimates
variable {E X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {A P : ℝ → X →L[ℝ] X} {f : E → ℝ × X → X} {c ε : ℝ → ℝ} {y : E → ℝ → X}
private lemma stronglyMeasurable_odeResidual {lam : E} (hA : Continuous A)
    (hf_cont : Continuous (f lam)) (hy_diff : Differentiable ℝ (y lam)) (z : ℝ →ᵇ X) :
    StronglyMeasurable (odeResidual A f y lam z) :=
  ((hA.clm_apply hy_diff.continuous).add (hf_cont.comp
    (continuous_id.prodMk (hy_diff.continuous.add z.continuous)))).stronglyMeasurable.sub
    (stronglyMeasurable_deriv (y lam))
private lemma integrable_and_norm_odeShadowingOpFun_le {lam : E} (hA : Continuous A)
    (hP : Continuous P) (hf_cont : Continuous (f lam)) (hc_nonneg : ∀ s : ℝ, 0 ≤ c s)
    (hf_lip : ∀ s : ℝ, ∀ x₁ x₂ : X, ‖f lam (s, x₁) - f lam (s, x₂)‖ ≤ c s * ‖x₁ - x₂‖)
    (hc_int : ∀ t : ℝ, Integrable (fun s ↦ c s * ‖odeGreenKernel A P t s‖))
    (hq_bdd : BddAbove (Set.range fun t : ℝ ↦ ∫ s, c s * ‖odeGreenKernel A P t s‖))
    (hε_int : ∀ t : ℝ, Integrable (fun s ↦ ε s * ‖odeGreenKernel A P t s‖))
    (hL_bdd : BddAbove (Set.range fun t : ℝ ↦ ∫ s, ε s * ‖odeGreenKernel A P t s‖))
    (hy_diff : Differentiable ℝ (y lam))
    (hy_pse : ∀ s : ℝ, ‖deriv (y lam) s - A s (y lam s) - f lam (s, y lam s)‖ ≤ ε s)
    (z : ℝ →ᵇ X) (t : ℝ) :
    Integrable (fun s ↦ odeGreenKernel A P t s (odeResidual A f y lam z s)) ∧
      ‖odeShadowingOpFun A P f y lam z t‖ ≤
        odeErrorConst A P ε + odeContractionConst A P c * ‖z‖ := by
  have hw_eq : (fun s ↦ (ε s + c s * ‖z‖) * ‖odeGreenKernel A P t s‖) =
      fun s ↦ ε s * ‖odeGreenKernel A P t s‖ + ‖z‖ * (c s * ‖odeGreenKernel A P t s‖) :=
    funext fun s ↦ by ring
  have hw_int : Integrable (fun s ↦ (ε s + c s * ‖z‖) * ‖odeGreenKernel A P t s‖) := by
    rw [hw_eq]; exact (hε_int t).add ((hc_int t).const_mul ‖z‖)
  obtain ⟨hg_int, hnorm⟩ := integrable_odeGreenKernel_apply hA hP
    (stronglyMeasurable_odeResidual hA hf_cont hy_diff z)
    (norm_odeResidual_le hc_nonneg hf_lip hy_pse z) hw_int
  refine ⟨hg_int, hnorm.trans ?_⟩
  rw [hw_eq, integral_add (hε_int t) ((hc_int t).const_mul ‖z‖), integral_const_mul, mul_comm ‖z‖]
  exact add_le_add (le_ciSup hL_bdd t)
    (mul_le_mul_of_nonneg_right (le_ciSup hq_bdd t) (norm_nonneg z))
section WithBaseHyps
variable {lam : E} (hA : Continuous A) (hP : Continuous P) (hf_cont : Continuous (f lam))
  (hc_cont : Continuous c) (hc_nonneg : ∀ s : ℝ, 0 ≤ c s)
  (hf_lip : ∀ s : ℝ, ∀ x₁ x₂ : X, ‖f lam (s, x₁) - f lam (s, x₂)‖ ≤ c s * ‖x₁ - x₂‖)
  (hc_int : ∀ t : ℝ, Integrable (fun s ↦ c s * ‖odeGreenKernel A P t s‖))
  (hq_bdd : BddAbove (Set.range fun t : ℝ ↦ ∫ s, c s * ‖odeGreenKernel A P t s‖))
  (hε_cont : Continuous ε) (hε_int : ∀ t : ℝ, Integrable (fun s ↦ ε s * ‖odeGreenKernel A P t s‖))
  (hL_bdd : BddAbove (Set.range fun t : ℝ ↦ ∫ s, ε s * ‖odeGreenKernel A P t s‖))
  (hy_diff : Differentiable ℝ (y lam))
  (hy_pse : ∀ s : ℝ, ‖deriv (y lam) s - A s (y lam s) - f lam (s, y lam s)‖ ≤ ε s)
include hA hP hf_cont hc_cont hc_nonneg hf_lip hc_int hq_bdd hε_cont hε_int hL_bdd hy_diff hy_pse

/-- Pointwise evaluation of `odeShadowingOp`. -/
theorem odeShadowingOp_apply (z : ℝ →ᵇ X) (t : ℝ) :
    odeShadowingOp A P f y lam z t = odeShadowingOpFun A P f y lam z t := by
  have hg := integrable_and_norm_odeShadowingOpFun_le hA hP hf_cont hc_nonneg hf_lip
    hc_int hq_bdd hε_int hL_bdd hy_diff hy_pse z
  have hg_loc : ∀ a b : ℝ, ∃ M : ℝ, ∀ s ∈ uIcc a b, ‖odeResidual A f y lam z s‖ ≤ M := fun a b ↦ by
    obtain ⟨M, hM⟩ := (isCompact_uIcc (a := a) (b := b)).exists_bound_of_continuousOn
      (hε_cont.add (hc_cont.mul continuous_const) : Continuous fun s ↦ ε s + c s * ‖z‖).continuousOn
    exact ⟨M, fun s hs ↦ (norm_odeResidual_le hc_nonneg hf_lip hy_pse z s).trans
      ((le_abs_self _).trans (hM s hs))⟩
  exact odeShadowingOp_apply_of_continuous_bounded
    (continuous_odeGreenIntegral hA hP (stronglyMeasurable_odeResidual hA hf_cont hy_diff z)
      hg_loc fun τ ↦ (hg τ).1) ⟨_, fun τ ↦ (hg τ).2⟩ t

/-- Growth bound $\|\mathcal{T}_\lambda z\|_\infty \le L + q \|z\|_\infty$ (`\label{z}`). -/
theorem norm_odeShadowingOp_le (z : ℝ →ᵇ X) :
    ‖odeShadowingOp A P f y lam z‖ ≤ odeErrorConst A P ε + odeContractionConst A P c * ‖z‖ := by
  have hg := integrable_and_norm_odeShadowingOpFun_le hA hP hf_cont hc_nonneg hf_lip
    hc_int hq_bdd hε_int hL_bdd hy_diff hy_pse z
  refine (BoundedContinuousFunction.norm_le ((norm_nonneg _).trans (hg 0).2)).mpr fun t ↦ ?_
  rw [odeShadowingOp_apply hA hP hf_cont hc_cont hc_nonneg hf_lip hc_int hq_bdd hε_cont
    hε_int hL_bdd hy_diff hy_pse z t]; exact (hg t).2
/-- Origin bound $\|\mathcal{T}_\lambda 0\|_\infty \le L$ (`\label{zero}`). -/
theorem norm_odeShadowingOp_zero_le : ‖odeShadowingOp A P f y lam 0‖ ≤ odeErrorConst A P ε := by
  simpa using norm_odeShadowingOp_le hA hP hf_cont hc_cont hc_nonneg hf_lip
    hc_int hq_bdd hε_cont hε_int hL_bdd hy_diff hy_pse 0
/-- Lipschitz difference bound
$\|\mathcal{T}_\lambda z_1 - \mathcal{T}_\lambda z_2\|_\infty \le q \|z_1 - z_2\|_\infty$
(`\label{ss}`). -/
theorem norm_odeShadowingOp_sub_le (z₁ z₂ : ℝ →ᵇ X) :
    ‖odeShadowingOp A P f y lam z₁ - odeShadowingOp A P f y lam z₂‖ ≤
      odeContractionConst A P c * ‖z₁ - z₂‖ := by
  have hq0 := odeContractionConst_nonneg hc_nonneg hq_bdd
  refine (BoundedContinuousFunction.norm_le (mul_nonneg hq0 (norm_nonneg _))).mpr fun t ↦ ?_
  rw [sub_apply,
    odeShadowingOp_apply hA hP hf_cont hc_cont hc_nonneg hf_lip hc_int hq_bdd hε_cont
      hε_int hL_bdd hy_diff hy_pse z₁ t,
    odeShadowingOp_apply hA hP hf_cont hc_cont hc_nonneg hf_lip hc_int hq_bdd hε_cont
      hε_int hL_bdd hy_diff hy_pse z₂ t, odeShadowingOpFun_def, odeShadowingOpFun_def,
    ← odeGreenIntegral_sub
      (integrable_and_norm_odeShadowingOpFun_le hA hP hf_cont hc_nonneg hf_lip
        hc_int hq_bdd hε_int hL_bdd hy_diff hy_pse z₁ t).1
      (integrable_and_norm_odeShadowingOpFun_le hA hP hf_cont hc_nonneg hf_lip
        hc_int hq_bdd hε_int hL_bdd hy_diff hy_pse z₂ t).1]
  have hdiff_eq : odeResidual A f y lam z₁ - odeResidual A f y lam z₂ =
      fun s ↦ f lam (s, y lam s + z₁ s) - f lam (s, y lam s + z₂ s) := by
    ext s; simp only [Pi.sub_apply, odeResidual_def]; abel
  rw [hdiff_eq]; have hy_cont := hy_diff.continuous
  have hmeas : StronglyMeasurable
      (fun s ↦ f lam (s, y lam s + z₁ s) - f lam (s, y lam s + z₂ s)) :=
    ((hf_cont.comp (continuous_id.prodMk (hy_cont.add z₁.continuous))).sub
      (hf_cont.comp (continuous_id.prodMk (hy_cont.add z₂.continuous)))).stronglyMeasurable
  have hw : ∀ s : ℝ,
      ‖f lam (s, y lam s + z₁ s) - f lam (s, y lam s + z₂ s)‖ ≤ c s * ‖z₁ - z₂‖ := fun s ↦ by
    refine (hf_lip s _ _).trans ?_; rw [add_sub_add_left_eq_sub, ← sub_apply]
    exact mul_le_mul_of_nonneg_left ((z₁ - z₂).norm_coe_le_norm s) (hc_nonneg s)
  have hw_eq : (fun s ↦ c s * ‖z₁ - z₂‖ * ‖odeGreenKernel A P t s‖) =
      fun s ↦ ‖z₁ - z₂‖ * (c s * ‖odeGreenKernel A P t s‖) := funext fun s ↦ by ring
  have hw_int : Integrable (fun s ↦ c s * ‖z₁ - z₂‖ * ‖odeGreenKernel A P t s‖) := by
    rw [hw_eq]; exact (hc_int t).const_mul ‖z₁ - z₂‖
  refine (integrable_odeGreenKernel_apply hA hP hmeas hw hw_int).2.trans ?_
  rw [hw_eq, integral_const_mul, mul_comm ‖z₁ - z₂‖]
  exact mul_le_mul_of_nonneg_right (le_ciSup hq_bdd t) (norm_nonneg _)
/-- Forward invariance of $\overline{B}(0, L / (1 - q))$ under `odeShadowingOp A P f y lam`. -/
theorem mapsTo_odeShadowingOp_closedBall (hq : odeContractionConst A P c < 1) :
    MapsTo (odeShadowingOp A P f y lam)
      (Metric.closedBall (0 : ℝ →ᵇ X) (odeErrorConst A P ε / (1 - odeContractionConst A P c)))
      (Metric.closedBall (0 : ℝ →ᵇ X) (odeErrorConst A P ε / (1 - odeContractionConst A P c))) := by
  intro z hz; rw [Metric.mem_closedBall, dist_zero_right] at hz ⊢
  set q := odeContractionConst A P c; set L := odeErrorConst A P ε
  have h1q : 0 < 1 - q := sub_pos.mpr hq
  calc ‖odeShadowingOp A P f y lam z‖
      ≤ L + q * ‖z‖ := norm_odeShadowingOp_le hA hP hf_cont hc_cont hc_nonneg hf_lip
          hc_int hq_bdd hε_cont hε_int hL_bdd hy_diff hy_pse z
    _ ≤ L + q * (L / (1 - q)) := add_le_add le_rfl
          (mul_le_mul_of_nonneg_left hz (odeContractionConst_nonneg hc_nonneg hq_bdd))
    _ = L / (1 - q) := by field_simp [h1q.ne']; ring
/-- Global contraction property `ContractingWith` of `odeShadowingOp A P f y lam`. -/
theorem contractingWith_odeShadowingOp (hq : odeContractionConst A P c < 1) :
    ContractingWith ⟨odeContractionConst A P c, odeContractionConst_nonneg hc_nonneg hq_bdd⟩
      (odeShadowingOp A P f y lam) := by
  refine ⟨hq, LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_⟩
  change dist (odeShadowingOp A P f y lam z₁) (odeShadowingOp A P f y lam z₂) ≤
    odeContractionConst A P c * dist z₁ z₂
  rw [dist_eq_norm, dist_eq_norm]; exact norm_odeShadowingOp_sub_le hA hP hf_cont hc_cont hc_nonneg
    hf_lip hc_int hq_bdd hε_cont hε_int hL_bdd hy_diff hy_pse z₁ z₂

/-- Variation-of-constants identity for any differentiable pseudo-trajectory $y_\lambda$. -/
theorem add_odeShadowingOp_eq_linearODEEvol_zero (z : ℝ →ᵇ X) (t : ℝ) :
    y lam t + odeShadowingOp A P f y lam z t =
      linearODEEvol A t 0 (odeShadowingOp A P f y lam z 0 + y lam 0 +
        ∫ s in (0 : ℝ)..t, linearODEEvol A 0 s (f lam (s, y lam s + z s))) := by
  have hT := isLinearODEEvol_linearODEEvol hA
  have hg_int : ∀ τ : ℝ,
      Integrable (fun s ↦ odeGreenKernel A P τ s (odeResidual A f y lam z s)) := fun τ ↦
    (integrable_and_norm_odeShadowingOpFun_le hA hP hf_cont hc_nonneg hf_lip
      hc_int hq_bdd hε_int hL_bdd hy_diff hy_pse z τ).1
  obtain ⟨hg_ii, hrep⟩ := odeGreenIntegral_eq_linearODEEvol_zero hA hg_int
  rw [odeShadowingOp_apply hA hP hf_cont hc_cont hc_nonneg hf_lip hc_int hq_bdd hε_cont
      hε_int hL_bdd hy_diff hy_pse z t,
    odeShadowingOp_apply hA hP hf_cont hc_cont hc_nonneg hf_lip hc_int hq_bdd hε_cont
      hε_int hL_bdd hy_diff hy_pse z 0, odeShadowingOpFun_def, odeShadowingOpFun_def, hrep t]
  set u₁ : ℝ → X := fun s ↦ linearODEEvol A 0 s (f lam (s, y lam s + z s))
  set u₂ : ℝ → X := fun s ↦ linearODEEvol A 0 s (A s (y lam s) - deriv (y lam) s)
  have hu₁_ii : IntervalIntegrable u₁ volume 0 t := ((continuous_linearODEEvol_snd hA 0).clm_apply
    (hf_cont.comp (continuous_id.prodMk
      (hy_diff.continuous.add z.continuous)))).intervalIntegrable 0 t
  have hsum_u : ∀ s : ℝ, linearODEEvol A 0 s (odeResidual A f y lam z s) = u₁ s + u₂ s := fun s ↦ by
    simp only [u₁, u₂, odeResidual_def, ← map_add]; congr 1; abel
  have hu₂_ii : IntervalIntegrable u₂ volume 0 t := ((hg_ii 0 t).sub hu₁_ii).congr fun s _ ↦ by
    show linearODEEvol A 0 s (odeResidual A f y lam z s) - u₁ s = u₂ s
    rw [hsum_u s, add_sub_cancel_left]
  have hderiv_neg : ∀ s ∈ uIcc 0 t,
      HasDerivAt (fun σ ↦ -(linearODEEvol A 0 σ (y lam σ))) (u₂ s) s := fun s _ ↦ by
    refine (((hT.hasDerivAt_snd hA 0 s).clm_apply (hy_diff s).hasDerivAt).neg).congr_deriv ?_
    simp only [u₂, neg_apply, ContinuousLinearMap.comp_apply, map_sub]; abel
  have hint_split : ∫ s in (0 : ℝ)..t, linearODEEvol A 0 s (odeResidual A f y lam z s) =
      (∫ s in (0 : ℝ)..t, u₁ s) + (y lam 0 - linearODEEvol A 0 t (y lam t)) := by
    rw [intervalIntegral.integral_congr fun s _ ↦ hsum_u s,
      intervalIntegral.integral_add hu₁_ii hu₂_ii,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_neg hu₂_ii, hT.diag 0,
      ContinuousLinearMap.id_apply]; abel
  rw [hint_split]
  have hsub_map : linearODEEvol A t 0 (odeGreenIntegral A P (odeResidual A f y lam z) 0 +
      ((∫ s in (0 : ℝ)..t, u₁ s) + (y lam 0 - linearODEEvol A 0 t (y lam t)))) =
      linearODEEvol A t 0 (odeGreenIntegral A P (odeResidual A f y lam z) 0 + y lam 0 +
        ∫ s in (0 : ℝ)..t, u₁ s) - linearODEEvol A t 0 (linearODEEvol A 0 t (y lam t)) := by
    rw [← map_sub]; congr 1; abel
  rw [hsub_map, hT.comp_symm_apply hA t 0 (y lam t)]; abel

/-- Pointwise derivative of $t \mapsto y_\lambda(t) + (\mathcal{T}_\lambda z)(t)$. -/
theorem hasDerivAt_add_odeShadowingOp (z : ℝ →ᵇ X) (t : ℝ) :
    HasDerivAt (fun τ ↦ y lam τ + odeShadowingOp A P f y lam z τ)
      (A t (y lam t + odeShadowingOp A P f y lam z t) + f lam (t, y lam t + z t)) t := by
  have hT := isLinearODEEvol_linearODEEvol hA
  have hvoc := fun τ ↦ add_odeShadowingOp_eq_linearODEEvol_zero hA hP hf_cont hc_cont hc_nonneg
    hf_lip hc_int hq_bdd hε_cont hε_int hL_bdd hy_diff hy_pse z τ
  set u : ℝ → X := fun s ↦ linearODEEvol A 0 s (f lam (s, y lam s + z s))
  have hu_cont : Continuous u := (continuous_linearODEEvol_snd hA 0).clm_apply
    (hf_cont.comp (continuous_id.prodMk (hy_diff.continuous.add z.continuous)))
  have hint_d : HasDerivAt
      (fun τ ↦ (odeShadowingOp A P f y lam z 0 + y lam 0) + ∫ s in (0 : ℝ)..τ, u s) (u t) t :=
    ((hasDerivAt_const t (odeShadowingOp A P f y lam z 0 + y lam 0)).add
      (intervalIntegral.integral_hasDerivAt_right (hu_cont.intervalIntegrable 0 t)
        (hu_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hu_cont.continuousAt)).congr_deriv
      (zero_add _)
  rw [funext hvoc]; refine ((hT.hasDerivAt_fst t 0).clm_apply hint_d).congr_deriv ?_
  rw [hvoc t]; simp only [u, ContinuousLinearMap.comp_apply, hT.comp_symm_apply hA t 0]

/-- Equivalence between fixed points $z \in \mathbb{R} \to_b X$ of `odeShadowingOp A P f y lam`
and bounded perturbations solving `IsSemilinearODESol A (f lam)`. -/
theorem odeShadowingOp_eq_self_iff_isSemilinearODESol
    (hlin : HasNoNonzeroBoundedLinearODESol A) (z : ℝ →ᵇ X) :
    odeShadowingOp A P f y lam z = z ↔ IsSemilinearODESol A (f lam) (fun t ↦ y lam t + z t) := by
  have hd_op := hasDerivAt_add_odeShadowingOp hA hP hf_cont hc_cont hc_nonneg hf_lip
    hc_int hq_bdd hε_cont hε_int hL_bdd hy_diff hy_pse z
  constructor
  · intro hfix t; simpa only [hfix] using hd_op t
  · intro hsol; set w : ℝ →ᵇ X := odeShadowingOp A P f y lam z
    have hd_diff : IsLinearODESol A (fun t ↦ (z - w : ℝ →ᵇ X) t) := fun t ↦ by
      have hsub := (hsol t).sub (hd_op t)
      have hfn : ((fun τ ↦ y lam τ + z τ) - fun τ ↦ y lam τ + w τ) =
          fun τ ↦ (z - w : ℝ →ᵇ X) τ := by ext τ; dsimp only [Pi.sub_apply]; rw [sub_apply]; abel
      rw [hfn] at hsub; exact hsub.congr_deriv (by simp only [sub_apply, map_add, map_sub]; abel)
    have hzero : (fun t ↦ (z - w : ℝ →ᵇ X) t) = 0 := hlin _ hd_diff (z - w).isBounded_range
    ext t; have ht := congrFun hzero t
    simp only [sub_apply, Pi.zero_apply, sub_eq_zero] at ht; exact ht.symm

/-! ### 4. Main shadowing theorem, exponential dichotomy, and Hyers–Ulam stability -/

/-- Specification of `odeShadowingFixedPoint`: $z_\lambda$ is the unique fixed point of
$\mathcal{T}_\lambda$ in $\mathbb{R} \to_b X$ and lies in $\overline{B}(0, L / (1 - q))$. -/
theorem odeShadowingFixedPoint_spec (hq : odeContractionConst A P c < 1)
    (hε_pos : ∀ s : ℝ, 0 < ε s) :
    odeShadowingOp A P f y lam (odeShadowingFixedPoint A P f y lam) =
        odeShadowingFixedPoint A P f y lam ∧
      ‖odeShadowingFixedPoint A P f y lam‖ ≤
        odeErrorConst A P ε / (1 - odeContractionConst A P c) ∧
      ∀ z : ℝ →ᵇ X, odeShadowingOp A P f y lam z = z → z = odeShadowingFixedPoint A P f y lam := by
  classical
  set D := Metric.closedBall (0 : ℝ →ᵇ X) (odeErrorConst A P ε / (1 - odeContractionConst A P c))
  have h0D : (0 : ℝ →ᵇ X) ∈ D := Metric.mem_closedBall_self
    (div_nonneg (odeErrorConst_nonneg hε_pos hL_bdd) (sub_nonneg.mpr hq.le))
  have hD_comp : IsComplete D := Metric.isClosed_closedBall.isComplete
  have hmaps := mapsTo_odeShadowingOp_closedBall hA hP hf_cont hc_cont hc_nonneg hf_lip
    hc_int hq_bdd hε_cont hε_int hL_bdd hy_diff hy_pse hq
  have hcontr := contractingWith_odeShadowingOp hA hP hf_cont hc_cont hc_nonneg hf_lip
    hc_int hq_bdd hε_cont hε_int hL_bdd hy_diff hy_pse hq
  have hcontr_D := hcontr.restrict hmaps
  have hed : edist (0 : ℝ →ᵇ X) (odeShadowingOp A P f y lam 0) ≠ ⊤ := edist_ne_top _ _
  set z₀ : ℝ →ᵇ X := ContractingWith.efixedPoint' (odeShadowingOp A P f y lam)
    hD_comp hmaps hcontr_D 0 h0D hed
  have hz₀_mem : z₀ ∈ D := ContractingWith.efixedPoint_mem' hD_comp hmaps hcontr_D h0D hed
  have hz₀_fix : IsFixedPt (odeShadowingOp A P f y lam) z₀ :=
    ContractingWith.efixedPoint_isFixedPt' hD_comp hmaps hcontr_D h0D hed
  have hexu : ∃! z : ℝ →ᵇ X, odeShadowingOp A P f y lam z = z :=
    ⟨z₀, hz₀_fix, fun z hz ↦ hcontr.fixedPoint_unique' hz hz₀_fix⟩
  have heq : odeShadowingFixedPoint A P f y lam = z₀ := by
    rw [odeShadowingFixedPoint_def]; split_ifs
    exact hcontr.fixedPoint_unique' hexu.choose_spec.1 hz₀_fix
  rw [heq]; rw [Metric.mem_closedBall, dist_zero_right] at hz₀_mem
  exact ⟨hz₀_fix, hz₀_mem, fun z hz ↦ hcontr.fixedPoint_unique' hz hz₀_fix⟩

/-- Specification and global bounded-perturbation uniqueness of `odeShadowedSol`. -/
theorem odeShadowedSol_spec_of_differentiable (hlin : HasNoNonzeroBoundedLinearODESol A)
    (hq : odeContractionConst A P c < 1) (hε_pos : ∀ s : ℝ, 0 < ε s) :
    IsSemilinearODESol A (f lam) (odeShadowedSol A P f y lam) ∧
      (∀ t : ℝ, ‖odeShadowedSol A P f y lam t - y lam t‖ ≤
        odeErrorConst A P ε / (1 - odeContractionConst A P c)) ∧
      ∀ x : ℝ → X, IsSemilinearODESol A (f lam) x →
        Bornology.IsBounded (Set.range fun t ↦ x t - y lam t) → x = odeShadowedSol A P f y lam := by
  obtain ⟨hfix, hnorm, huniq⟩ := odeShadowingFixedPoint_spec hA hP hf_cont hc_cont hc_nonneg
    hf_lip hc_int hq_bdd hε_cont hε_int hL_bdd hy_diff hy_pse hq hε_pos
  have hsol := (odeShadowingOp_eq_self_iff_isSemilinearODESol hA hP hf_cont hc_cont hc_nonneg
    hf_lip hc_int hq_bdd hε_cont hε_int hL_bdd hy_diff hy_pse hlin
    (odeShadowingFixedPoint A P f y lam)).mp hfix
  refine ⟨hsol, fun t ↦ ?_, fun x hx hbdd ↦ ?_⟩
  · rw [odeShadowedSol_def, add_sub_cancel_left]
    exact ((odeShadowingFixedPoint A P f y lam).norm_coe_le_norm t).trans hnorm
  · obtain ⟨M, hM⟩ := hbdd.exists_norm_le
    have hx_cont : Continuous x := continuous_iff_continuousAt.mpr fun t ↦ (hx t).continuousAt
    let z : ℝ →ᵇ X := BoundedContinuousFunction.ofNormedAddCommGroup (fun t ↦ x t - y lam t)
      (hx_cont.sub hy_diff.continuous) M (fun t ↦ hM _ (mem_range_self t))
    have hx_eq : x = fun t ↦ y lam t + z t := funext fun t ↦ by simp [z]
    rw [hx_eq] at hx
    have hz_fix := (odeShadowingOp_eq_self_iff_isSemilinearODESol hA hP hf_cont hc_cont hc_nonneg
      hf_lip hc_int hq_bdd hε_cont hε_int hL_bdd hy_diff hy_pse hlin z).mpr hx
    ext t; rw [hx_eq, odeShadowedSol_def, huniq z hz_fix]

/-- Unique continuous-time shadowing for differentiable pseudo-trajectories $y_\lambda$. -/
theorem existsUnique_isSemilinearODESol_of_differentiable
    (hlin : HasNoNonzeroBoundedLinearODESol A) (hq : odeContractionConst A P c < 1)
    (hε_pos : ∀ s : ℝ, 0 < ε s) : ∃! x : ℝ → X, IsSemilinearODESol A (f lam) x ∧
      ∀ t : ℝ, ‖x t - y lam t‖ ≤ odeErrorConst A P ε / (1 - odeContractionConst A P c) := by
  obtain ⟨hsol, hbd, huniq⟩ := odeShadowedSol_spec_of_differentiable hA hP hf_cont hc_cont
    hc_nonneg hf_lip hc_int hq_bdd hε_cont hε_int hL_bdd hy_diff hy_pse hlin hq hε_pos
  refine ⟨odeShadowedSol A P f y lam, ⟨hsol, hbd⟩, fun x ⟨hx, hx_bd⟩ ↦ huniq x hx ?_⟩
  rw [Metric.isBounded_iff_subset_closedBall 0]
  exact ⟨_, by rintro _ ⟨t, rfl⟩; rw [Metric.mem_closedBall, dist_zero_right]; exact hx_bd t⟩
end WithBaseHyps

section WithC1Hyps
variable (lam : E) (hA : Continuous A) (hP : Continuous P) (hf_cont : Continuous (f lam))
  (hc_cont : Continuous c) (hc_nonneg : ∀ s : ℝ, 0 ≤ c s)
  (hf_lip : ∀ s : ℝ, ∀ x₁ x₂ : X, ‖f lam (s, x₁) - f lam (s, x₂)‖ ≤ c s * ‖x₁ - x₂‖)
  (hlin : HasNoNonzeroBoundedLinearODESol A)
  (hc_int : ∀ t : ℝ, Integrable (fun s ↦ c s * ‖odeGreenKernel A P t s‖))
  (hq_bdd : BddAbove (Set.range fun t : ℝ ↦ ∫ s, c s * ‖odeGreenKernel A P t s‖))
  (hq : odeContractionConst A P c < 1) (hε_cont : Continuous ε) (hε_pos : ∀ s : ℝ, 0 < ε s)
  (hε_int : ∀ t : ℝ, Integrable (fun s ↦ ε s * ‖odeGreenKernel A P t s‖))
  (hL_bdd : BddAbove (Set.range fun t : ℝ ↦ ∫ s, ε s * ‖odeGreenKernel A P t s‖))
  (hy_c1 : ContDiff ℝ 1 (y lam))
  (hy_pse : ∀ s : ℝ, ‖deriv (y lam) s - A s (y lam s) - f lam (s, y lam s)‖ ≤ ε s)
include hA hP hf_cont hc_cont hc_nonneg hf_lip hlin hc_int hq_bdd hq hε_cont hε_pos hε_int hL_bdd
  hy_c1 hy_pse

/-- Continuous-time semilinear ODE shadowing (`\label{PR}`). -/
theorem existsUnique_isSemilinearODESol : ∃! x : ℝ → X, IsSemilinearODESol A (f lam) x ∧
    ∀ t : ℝ, ‖x t - y lam t‖ ≤ odeErrorConst A P ε / (1 - odeContractionConst A P c) :=
  existsUnique_isSemilinearODESol_of_differentiable hA hP hf_cont hc_cont hc_nonneg hf_lip
    hc_int hq_bdd hε_cont hε_int hL_bdd (hy_c1.differentiable one_ne_zero) hy_pse hlin hq hε_pos

/-- Specification of `odeShadowedSol` for $C^1$ pseudo-trajectories $y_\lambda$. -/
theorem odeShadowedSol_spec : IsSemilinearODESol A (f lam) (odeShadowedSol A P f y lam) ∧
    (∀ t : ℝ, ‖odeShadowedSol A P f y lam t - y lam t‖ ≤
      odeErrorConst A P ε / (1 - odeContractionConst A P c)) ∧
    ∀ x : ℝ → X, IsSemilinearODESol A (f lam) x →
      Bornology.IsBounded (Set.range fun t ↦ x t - y lam t) → x = odeShadowedSol A P f y lam :=
  odeShadowedSol_spec_of_differentiable hA hP hf_cont hc_cont hc_nonneg hf_lip
    hc_int hq_bdd hε_cont hε_int hL_bdd (hy_c1.differentiable one_ne_zero) hy_pse hlin hq hε_pos
end WithC1Hyps

/-- An exponential dichotomy projection family $P$ of a continuous generator $A$ satisfies
$P(t) = T(t, 0) \circ P(0) \circ T(0, t)$ and is therefore continuous on $\mathbb{R}$. -/
theorem HasODEExponentialDichotomy.continuous_proj {D ρ : ℝ}
    (hdich : HasODEExponentialDichotomy A P D ρ) (hA : Continuous A) : Continuous P := by
  have hT := isLinearODEEvol_linearODEEvol hA
  have hconj : P = fun t ↦ ((linearODEEvol A t 0).comp (P 0)).comp (linearODEEvol A 0 t) := by
    ext t x
    calc P t x = ((P t).comp ((linearODEEvol A t 0).comp (linearODEEvol A 0 t))) x := by
          rw [hT.comp_symm hA t 0, ContinuousLinearMap.comp_id]
      _ = (((linearODEEvol A t 0).comp (P 0)).comp (linearODEEvol A 0 t)) x := by
          rw [← ContinuousLinearMap.comp_assoc, ← hdich.2.2.2.1 t 0]
  rw [hconj]; exact (ContinuousLinearMap.compL ℝ X X X).continuous₂.comp
    ((((ContinuousLinearMap.compL ℝ X X X).flip (P 0)).continuous.comp
      (continuous_linearODEEvol_fst hA 0)).prodMk (continuous_linearODEEvol_snd hA 0))

/-- Any linear ODE admitting an exponential dichotomy on $\mathbb{R}$ has no nonzero bounded
solutions on $\mathbb{R}$. -/
theorem HasODEExponentialDichotomy.hasNoNonzeroBoundedLinearODESol {D ρ : ℝ}
    (hdich : HasODEExponentialDichotomy A P D ρ) (hA : Continuous A) :
    HasNoNonzeroBoundedLinearODESol A := by
  rcases hdich with ⟨hD, hρ, -, hcomm, hbound⟩
  intro x hx hbdd; obtain ⟨M₀, hM₀⟩ := hbdd.exists_norm_le; set M := max M₀ 0
  have hM : ∀ s : ℝ, ‖x s‖ ≤ M := fun s ↦ (hM₀ _ (mem_range_self s)).trans (le_max_left M₀ 0)
  have hevol := (isLinearODESol_iff_linearODEEvol hA).mp hx
  have htend : Tendsto (fun u : ℝ ↦ D * Real.exp (-ρ * u) * M) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hρ))).const_mul D).mul_const M
  ext t
  have hPx : P t (x t) = 0 := by
    refine norm_le_zero_iff.mp (le_of_tendsto_of_tendsto tendsto_const_nhds htend ?_)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
    have heq : P t (x t) = odeGreenKernel A P t (t - u) (x (t - u)) := by
      rw [odeGreenKernel_of_le A P (sub_le_self t hu), hcomm t (t - u),
        ContinuousLinearMap.comp_apply, ← hevol t (t - u)]
    have hb1 : ‖odeGreenKernel A P t (t - u)‖ ≤ D * Real.exp (-ρ * u) := by
      simpa only [sub_sub_cancel, abs_of_nonneg hu] using hbound t (t - u)
    rw [heq]; exact ((odeGreenKernel A P t (t - u)).le_opNorm _).trans
      (mul_le_mul hb1 (hM (t - u)) (norm_nonneg _) (mul_nonneg hD.le (Real.exp_nonneg _)))
  have hQx : (ContinuousLinearMap.id ℝ X - P t) (x t) = 0 := by
    refine norm_le_zero_iff.mp (le_of_tendsto_of_tendsto tendsto_const_nhds htend ?_)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    have hc := DFunLike.congr_fun (hcomm t (t + u)) (x (t + u))
    simp only [ContinuousLinearMap.comp_apply] at hc
    have heq : (ContinuousLinearMap.id ℝ X - P t) (x t) =
        -(odeGreenKernel A P t (t + u) (x (t + u))) := by
      rw [odeGreenKernel_of_lt A P (lt_add_of_pos_right t hu), neg_apply, neg_neg,
        ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply, sub_apply,
        ContinuousLinearMap.id_apply, hevol t (t + u), ← hc, map_sub]
    have hb2 : ‖odeGreenKernel A P t (t + u)‖ ≤ D * Real.exp (-ρ * u) := by
      simpa only [sub_add_cancel_left, abs_neg, abs_of_pos hu] using hbound t (t + u)
    rw [heq, norm_neg]; exact ((odeGreenKernel A P t (t + u)).le_opNorm _).trans
      (mul_le_mul hb2 (hM (t + u)) (norm_nonneg _) (mul_nonneg hD.le (Real.exp_nonneg _)))
  calc x t = P t (x t) + (ContinuousLinearMap.id ℝ X - P t) (x t) := by simp
    _ = 0 := by rw [hPx, hQx, add_zero]

/-- Under an exponential dichotomy with constants $D, \rho > 0$, $s \mapsto \|\mathcal{G}(t, s)\|$
is integrable on $\mathbb{R}$ with $\int \|\mathcal{G}(t, s)\|\,\mathrm{d}s \le 2 D / \rho$. -/
theorem HasODEExponentialDichotomy.integral_norm_odeGreenKernel_le {D ρ : ℝ}
    (hdich : HasODEExponentialDichotomy A P D ρ) (hA : Continuous A) (t : ℝ) :
    Integrable (fun s ↦ ‖odeGreenKernel A P t s‖) ∧
      ∫ s, ‖odeGreenKernel A P t s‖ ≤ 2 * D / ρ := by
  have hP := hdich.continuous_proj hA; have hρ : 0 < ρ := hdich.2.1; have hbound := hdich.2.2.2.2 t
  have hiic_eq : EqOn (fun s ↦ D * Real.exp (-ρ * |t - s|))
      (fun s ↦ (D * Real.exp (-ρ * t)) * Real.exp (ρ * s)) (Iic t) := fun s hs ↦ by
    dsimp only; rw [abs_of_nonneg (sub_nonneg.mpr hs), mul_assoc, ← Real.exp_add]; congr 2; ring
  have hioi_eq : EqOn (fun s ↦ D * Real.exp (-ρ * |t - s|))
      (fun s ↦ (D * Real.exp (ρ * t)) * Real.exp (-ρ * s)) (Ioi t) := fun s hs ↦ by
    dsimp only; rw [abs_of_neg (sub_neg.mpr hs), mul_assoc, ← Real.exp_add]; congr 2; ring
  have hexp_int : Integrable (fun s ↦ D * Real.exp (-ρ * |t - s|)) := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := t)]
    exact ((integrableOn_congr_fun hiic_eq measurableSet_Iic).mpr
      ((integrableOn_exp_mul_Iic hρ t).const_mul _)).union
      ((integrableOn_congr_fun hioi_eq measurableSet_Ioi).mpr
        ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hρ) t).const_mul _))
  have hexp_val : ∫ s, D * Real.exp (-ρ * |t - s|) = 2 * D / ρ := by
    rw [← integral_add_compl measurableSet_Iic hexp_int, compl_Iic,
      setIntegral_congr_fun measurableSet_Iic hiic_eq,
      setIntegral_congr_fun measurableSet_Ioi hioi_eq, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul, integral_exp_mul_Iic hρ t,
      integral_exp_mul_Ioi (neg_lt_zero.mpr hρ) t]
    have hc1 : Real.exp (-ρ * t) * Real.exp (ρ * t) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    have hc2 : Real.exp (ρ * t) * Real.exp (-ρ * t) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    calc D * Real.exp (-ρ * t) * (Real.exp (ρ * t) / ρ) +
          D * Real.exp (ρ * t) * (-Real.exp (-ρ * t) / -ρ)
        = D * (Real.exp (-ρ * t) * Real.exp (ρ * t)) / ρ +
          D * (Real.exp (ρ * t) * Real.exp (-ρ * t)) / ρ := by ring
      _ = 2 * D / ρ := by rw [hc1, hc2]; ring
  have hmeas := (stronglyMeasurable_odeGreenKernel hA hP t).norm
  have hdom : ∀ᵐ s ∂volume, ‖‖odeGreenKernel A P t s‖‖ ≤ D * Real.exp (-ρ * |t - s|) :=
    Eventually.of_forall fun s ↦ by simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hbound s
  exact ⟨hexp_int.mono' hmeas.aestronglyMeasurable hdom,
    (integral_mono_ae (hexp_int.mono' hmeas.aestronglyMeasurable hdom) hexp_int
      (Eventually.of_forall hbound)).trans_eq hexp_val⟩

section WithDichotomyHyps
variable {D ρ c₀ ε₀ : ℝ} (lam : E) (hA : Continuous A) (hdich : HasODEExponentialDichotomy A P D ρ)
  (hf_cont : Continuous (f lam)) (hc_nonneg : 0 ≤ c₀)
  (hf_lip : ∀ s : ℝ, ∀ x₁ x₂ : X, ‖f lam (s, x₁) - f lam (s, x₂)‖ ≤ c₀ * ‖x₁ - x₂‖)
  (hq : 2 * c₀ * D / ρ < 1) (hε : 0 < ε₀) (hy_diff : Differentiable ℝ (y lam))
  (hy_pse : ∀ s : ℝ, ‖deriv (y lam) s - A s (y lam s) - f lam (s, y lam s)‖ ≤ ε₀)
include hA hdich hf_cont hc_nonneg hf_lip hq hε hy_diff hy_pse

/-- Specification of `odeShadowedSol` under exponential dichotomy (`\label{hh}`). -/
theorem odeShadowedSol_spec_of_exponentialDichotomy :
    IsSemilinearODESol A (f lam) (odeShadowedSol A P f y lam) ∧
      (∀ t : ℝ, ‖odeShadowedSol A P f y lam t - y lam t‖ ≤
        (2 * ε₀ * D / ρ) / (1 - 2 * c₀ * D / ρ)) ∧
      ∀ x : ℝ → X, IsSemilinearODESol A (f lam) x →
        Bornology.IsBounded (Set.range fun t ↦ x t - y lam t) → x = odeShadowedSol A P f y lam := by
  have hP := hdich.continuous_proj hA; have hlin := hdich.hasNoNonzeroBoundedLinearODESol hA
  have hintG := hdich.integral_norm_odeGreenKernel_le hA
  have hc_le : ∀ t : ℝ, ∫ s, c₀ * ‖odeGreenKernel A P t s‖ ≤ 2 * c₀ * D / ρ := fun t ↦ by
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (hintG t).2 hc_nonneg).trans_eq (by ring)
  have hε_le : ∀ t : ℝ, ∫ s, ε₀ * ‖odeGreenKernel A P t s‖ ≤ 2 * ε₀ * D / ρ := fun t ↦ by
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (hintG t).2 hε.le).trans_eq (by ring)
  have hq_bdd : BddAbove (Set.range fun t : ℝ ↦ ∫ s, c₀ * ‖odeGreenKernel A P t s‖) :=
    ⟨_, by rintro _ ⟨t, rfl⟩; exact hc_le t⟩
  have hL_bdd : BddAbove (Set.range fun t : ℝ ↦ ∫ s, ε₀ * ‖odeGreenKernel A P t s‖) :=
    ⟨_, by rintro _ ⟨t, rfl⟩; exact hε_le t⟩
  have hq_const_le : odeContractionConst A P (fun _ ↦ c₀) ≤ 2 * c₀ * D / ρ := ciSup_le hc_le
  have hL_const_le : odeErrorConst A P (fun _ ↦ ε₀) ≤ 2 * ε₀ * D / ρ := ciSup_le hε_le
  have hq_lt : odeContractionConst A P (fun _ ↦ c₀) < 1 := hq_const_le.trans_lt hq
  obtain ⟨hsol, hbd, huniq⟩ := odeShadowedSol_spec_of_differentiable hA hP hf_cont
    continuous_const (fun _ ↦ hc_nonneg) hf_lip (fun t ↦ (hintG t).1.const_mul c₀)
    hq_bdd continuous_const (fun t ↦ (hintG t).1.const_mul ε₀) hL_bdd hy_diff hy_pse
    hlin hq_lt (fun _ ↦ hε)
  have hratio_le : odeErrorConst A P (fun _ ↦ ε₀) /
      (1 - odeContractionConst A P (fun _ ↦ c₀)) ≤ (2 * ε₀ * D / ρ) / (1 - 2 * c₀ * D / ρ) := by
    have hD : 0 < D := hdich.1; have hρ : 0 < ρ := hdich.2.1
    exact (div_le_div_of_nonneg_right hL_const_le (sub_pos.mpr hq_lt).le).trans
      (div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr hq) (sub_le_sub_left hq_const_le 1))
  exact ⟨hsol, fun t ↦ (hbd t).trans hratio_le, huniq⟩

/-- Parameterized Hyers–Ulam stability under exponential dichotomy (`\label{hh}`). -/
theorem existsUnique_isSemilinearODESol_of_exponentialDichotomy :
    ∃! x : ℝ → X, IsSemilinearODESol A (f lam) x ∧
      ∀ t : ℝ, ‖x t - y lam t‖ ≤ (2 * ε₀ * D / ρ) / (1 - 2 * c₀ * D / ρ) := by
  obtain ⟨hsol, hbd, huniq⟩ := odeShadowedSol_spec_of_exponentialDichotomy lam hA hdich hf_cont
    hc_nonneg hf_lip hq hε hy_diff hy_pse
  refine ⟨odeShadowedSol A P f y lam, ⟨hsol, hbd⟩, fun x ⟨hx, hx_bd⟩ ↦ huniq x hx ?_⟩
  rw [Metric.isBounded_iff_subset_closedBall 0]
  exact ⟨_, by rintro _ ⟨t, rfl⟩; rw [Metric.mem_closedBall, dist_zero_right]; exact hx_bd t⟩
end WithDichotomyHyps
end ShadowingOperatorEstimates

/-! ### 5. Hyperbolic splitting witness on $X \times X$ for arbitrary Banach spaces -/

section HyperbolicWitness
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Canonical two-sided hyperbolic generator $(u, v) \mapsto (-u, v)$ on $X \times X$ admits an
exponential dichotomy with projection $(u, v) \mapsto (u, 0)$ and constants $D = \rho = 1$. -/
theorem hasODEExponentialDichotomy_prodMap_neg_id_id :
    HasODEExponentialDichotomy
      (fun _ : ℝ ↦ (-(ContinuousLinearMap.fst ℝ X X)).prod (ContinuousLinearMap.snd ℝ X X))
      (fun _ : ℝ ↦ (ContinuousLinearMap.fst ℝ X X).prod 0) 1 1 := by
  set P₀ : (X × X) →L[ℝ] (X × X) := (ContinuousLinearMap.fst ℝ X X).prod 0
  set Q₀ : (X × X) →L[ℝ] (X × X) := (0 : (X × X) →L[ℝ] X).prod (ContinuousLinearMap.snd ℝ X X)
  set A : ℝ → (X × X) →L[ℝ] (X × X) := fun _ ↦ (-(ContinuousLinearMap.fst ℝ X X)).prod
    (ContinuousLinearMap.snd ℝ X X)
  set P : ℝ → (X × X) →L[ℝ] (X × X) := fun _ ↦ P₀
  set T : ℝ → ℝ → (X × X) →L[ℝ] (X × X) := fun t s ↦
    Real.exp (-(t - s)) • P₀ + Real.exp (t - s) • Q₀
  have hT_evol : IsLinearODEEvol A T := by
    refine ⟨fun t ↦ ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ by simp [T, P₀, Q₀], fun t s ↦ ?_⟩
    have hd1 : HasDerivAt (fun τ ↦ Real.exp (-(τ - s))) (-Real.exp (-(t - s))) t := by
      simpa using (((hasDerivAt_id t).sub_const s).neg).exp
    have hd2 : HasDerivAt (fun τ ↦ Real.exp (τ - s)) (Real.exp (t - s)) t := by
      simpa using ((hasDerivAt_id t).sub_const s).exp
    exact (((hd1.smul_const P₀).add (hd2.smul_const Q₀)).congr_deriv
      (ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ by simp [A, T, P₀, Q₀, neg_smul]))
  have hTeq : linearODEEvol A = T := (hT_evol.eq_linearODEEvol continuous_const).symm
  have hP₀_norm : ‖P₀‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ⟨u, v⟩ ↦ by
    change ‖(u, (0 : X))‖ ≤ 1 * ‖(u, v)‖
    simp only [Prod.norm_mk, norm_zero, one_mul]; exact max_le_max le_rfl (norm_nonneg v)
  have hQ₀_norm : ‖Q₀‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ⟨u, v⟩ ↦ by
    change ‖((0 : X), v)‖ ≤ 1 * ‖(u, v)‖
    simp only [Prod.norm_mk, norm_zero, one_mul]; exact max_le_max (norm_nonneg u) le_rfl
  refine ⟨zero_lt_one, zero_lt_one, fun _ ↦ ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ rfl,
    fun t s ↦ by rw [hTeq]; exact ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ by simp [T, P, P₀, Q₀],
    fun t s ↦ ?_⟩
  by_cases hst : s ≤ t
  · have hcomp : (T t s).comp (P s) = Real.exp (-(t - s)) • P₀ :=
      ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ by simp [T, P, P₀, Q₀]
    rw [odeGreenKernel_of_le A P hst, hTeq, hcomp, one_mul, neg_one_mul,
      abs_of_nonneg (sub_nonneg.mpr hst), norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact (mul_le_mul_of_nonneg_left hP₀_norm (Real.exp_nonneg _)).trans_eq (mul_one _)
  · have hts : t < s := lt_of_not_ge hst
    have hcomp : -((T t s).comp (ContinuousLinearMap.id ℝ (X × X) - P s)) =
        -(Real.exp (t - s) • Q₀) :=
      ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ by simp [T, P, P₀, Q₀]
    rw [odeGreenKernel_of_lt A P hts, hTeq, hcomp, one_mul, neg_one_mul,
      abs_of_neg (sub_neg.mpr hts), neg_neg, norm_neg, norm_smul,
      Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact (mul_le_mul_of_nonneg_left hQ₀_norm (Real.exp_nonneg _)).trans_eq (mul_one _)
end HyperbolicWitness
end Papers.arxiv_2302_12603
end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hristina Topalova, Nadia Zlateva,
   "Simultaneous perturbed minimization of a convergent sequence of functions",
   arXiv:2310.19749, https://arxiv.org/abs/2310.19749, DOI:
   https://doi.org/10.1080/02331934.2024.2386112. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2310_19749.GateauxPerturbationSpace
public import Papers.arxiv_2310_19749.SmoothPerturbationSpace

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Simultaneous Perturbed Minimization: Main Theorems and Examples

Main simultaneous perturbed minimization theorem, its Fréchet-smooth, Gâteaux-smooth, and bounded
Lipschitz corollaries, illustrative uniform-convergence and indicator examples, the Rockafellar–Wets
non-example, and an intended-domain non-vacuity instantiation on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `Papers.arxiv_2310_19749.dense_isGδ_tendsto_strongMin`: simultaneous perturbed minimization
  theorem showing that for any perturbation space `P` on a complete metric space `X` and any
  sequence `(f n)` converging to `fInf` under `ConvergesCond1` and `ConvergesCond2`, the set of
  perturbations `g : P` for which all `f n + ι g` and `fInf + ι g` attain strong minima with
  `x n → xInf` and `f n (x n) → fInf xInf` contains a dense $G_\delta$ subset of `P`.
- `Papers.arxiv_2310_19749.exists_boundedLipschitzFDeriv_norm_lt_tendsto_strongMin` and
  `Papers.arxiv_2310_19749.exists_fderiv_lt_tendsto_strongMin`: Fréchet-smooth simultaneous
  perturbed minimization corollaries producing `g : E → ℝ` with `|g x| < ε`, `‖fderiv ℝ g x‖ < ε`,
  unique strong minima `x n`, `xInf`, and `x n → xInf`, `f n (x n) → fInf xInf`.
- `Papers.arxiv_2310_19749.exists_boundedLipschitzGDeriv_norm_lt_tendsto_strongMin`,
  `Papers.arxiv_2310_19749.exists_boundedLipschitzGDeriv_norm_lt_tendsto_strongMin_of_bump`, and
  `Papers.arxiv_2310_19749.exists_boundedLipschitz_norm_lt_tendsto_strongMin`: Gâteaux
  ($\mathcal{P}_1^G$) and bounded-Lipschitz ($\mathcal{P}_2$) simultaneous perturbed minimization
  corollaries.
- `Papers.arxiv_2310_19749.convergesCond_of_tendstoUniformly`: uniform convergence implies
  `ConvergesCond1` and `ConvergesCond2`.
- `Papers.arxiv_2310_19749.indicatorEReal`,
  `Papers.arxiv_2310_19749.convergesCond1_indicatorIcc`,
  `Papers.arxiv_2310_19749.convergesCond2_indicatorIcc`,
  `Papers.arxiv_2310_19749.not_eventually_eq_indicatorIcc`: indicator functions of
  `[0, 1 / (n + 1)]` converge to that of `{0}` under `ConvergesCond1` and `ConvergesCond2` without
  uniform convergence.
- `Papers.arxiv_2310_19749.rockafellarWetsSeq`, `Papers.arxiv_2310_19749.rockafellarWetsLim`,
  `Papers.arxiv_2310_19749.convergesCond1_rockafellarWets`,
  `Papers.arxiv_2310_19749.not_convergesCond2_rockafellarWets`,
  `Papers.arxiv_2310_19749.not_thm_minconv_rockafellarWets`: Rockafellar–Wets epi-convergent
  non-example failing `ConvergesCond2` and perturbed minimization.
- `Papers.arxiv_2310_19749.doubleWellSeq`, `Papers.arxiv_2310_19749.doubleWellLim`,
  `Papers.arxiv_2310_19749.exists_fderiv_lt_tendsto_strongMin_doubleWell`: non-vacuity witness
  on `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

- `main.tex`: Section 1 (`thm:minconv`, smooth corollary at
  line 94, examples and non-example at lines 96–102) and Section 4 (lines 392–404).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology
open scoped BoundedContinuousFunction

namespace Papers.arxiv_2310_19749

open VariationalAnalysis

section Helpers

private lemma ne_top_of_isStrongMinAt_add_real {X : Type*} [TopologicalSpace X]
    {h : X → EReal} {g : X → ℝ} {z : X}
    (hh_prop : IsFiniteProper h) (hstrong : IsStrongMinAt (fun y ↦ h y + (g y : EReal)) z) :
    h z ≠ ⊤ := by
  obtain ⟨x₀, hx₀⟩ := hh_prop
  have hle : h z + (g z : EReal) ≤ h x₀ + (g x₀ : EReal) :=
    hstrong.isMinOn (mem_univ x₀)
  have hsum_ne_top : h z + (g z : EReal) ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.add_ne_top hx₀.2 (EReal.coe_ne_top (g x₀))) hle
  intro htop
  rw [htop, EReal.top_add_of_ne_bot (EReal.coe_ne_bot (g z))] at hsum_ne_top
  exact hsum_ne_top rfl

private lemma tendsto_of_tendsto_add_real {α : Type*} {l : Filter α}
    {u : α → EReal} {a : α → ℝ} {u₀ : EReal} {a₀ : ℝ}
    (hu_bot : ∀ x, u x ≠ ⊥) (hu_top : ∀ x, u x ≠ ⊤) (hu₀_bot : u₀ ≠ ⊥) (hu₀_top : u₀ ≠ ⊤)
    (hsum : Tendsto (fun x ↦ u x + (a x : EReal)) l (𝓝 (u₀ + (a₀ : EReal))))
    (ha : Tendsto a l (𝓝 a₀)) :
    Tendsto u l (𝓝 u₀) := by
  have hu_eq : ∀ x, ((u x).toReal : EReal) = u x := fun x ↦
    EReal.coe_toReal (hu_top x) (hu_bot x)
  have hu₀_eq : (u₀.toReal : EReal) = u₀ := EReal.coe_toReal hu₀_top hu₀_bot
  have hsum_real : Tendsto (fun x ↦ (u x).toReal + a x) l (𝓝 (u₀.toReal + a₀)) := by
    rw [← EReal.tendsto_coe]
    refine hsum.congr' (Eventually.of_forall fun x ↦ ?_) |>.trans_eq ?_
    · rw [EReal.coe_add, hu_eq x]
    · rw [EReal.coe_add, hu₀_eq]
  have hreal : Tendsto (fun x ↦ (u x).toReal) l (𝓝 u₀.toReal) := by
    simpa only [add_sub_cancel_right] using hsum_real.sub ha
  rw [← hu₀_eq]
  exact (EReal.tendsto_coe.mpr hreal).congr fun x ↦ hu_eq x

end Helpers

section MainTheorem

/-- Let `(X, d)` be a complete metric space and `(P, ι)` be a perturbation space on `X`. If the
functionals `f n : X → EReal` and `fInf : X → EReal` are finitely proper, lower semicontinuous,
and real-bounded below, and satisfy `ConvergesCond1 f fInf` and `ConvergesCond2 f fInf`, then
there exists a dense $G_\delta$ subset `U` of `P` such that for every `g ∈ U`, all perturbed
functionals `f n + ι g` and `fInf + ι g` attain strong minima on `X` at points `x n` and `xInf`
satisfying `x n → xInf` and `f n (x n) → fInf xInf`. -/
theorem dense_isGδ_tendsto_strongMin {X P : Type*} [MetricSpace X] [CompleteSpace X]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    {ι : P →ₗ[ℝ] BoundedContinuousFunction.uniformContinuousSubmodule ℝ X ℝ}
    (hP : IsPerturbationSpace X P ι)
    {f : ℕ → X → EReal} {fInf : X → EReal}
    (hf_prop : ∀ n : ℕ, IsFiniteProper (f n))
    (hf_bdd : ∀ n : ℕ, IsRealBoundedBelow (f n))
    (hf_lsc : ∀ n : ℕ, LowerSemicontinuous (f n))
    (hfInf_prop : IsFiniteProper fInf)
    (hfInf_bdd : IsRealBoundedBelow fInf)
    (hfInf_lsc : LowerSemicontinuous fInf)
    (h1 : ConvergesCond1 f fInf)
    (h2 : ConvergesCond2 f fInf) :
    ∃ U : Set P, IsGδ U ∧ Dense U ∧ ∀ g ∈ U, ∃ (x : ℕ → X) (xInf : X),
      (∀ n : ℕ, IsStrongMinAt (fun y ↦ f n y + (((ι g : X →ᵇ ℝ) y : ℝ) : EReal)) (x n)) ∧
      IsStrongMinAt (fun y ↦ fInf y + (((ι g : X →ᵇ ℝ) y : ℝ) : EReal)) xInf ∧
      Tendsto x atTop (𝓝 xInf) ∧
      Tendsto (fun n ↦ f n (x n)) atTop (𝓝 (fInf xInf)) := by
  let _ : CompleteSpace P := hP.1
  let U_seq : ℕ → Set P := fun n ↦
    {g : P | ∃ x : X, IsStrongMinAt (fun y ↦ f n y + (((ι g : X →ᵇ ℝ) y : ℝ) : EReal)) x}
  let U_inf : Set P :=
    {g : P | ∃ x : X, IsStrongMinAt (fun y ↦ fInf y + (((ι g : X →ᵇ ℝ) y : ℝ) : EReal)) x}
  have hU_seq : ∀ n : ℕ, IsGδ (U_seq n) ∧ Dense (U_seq n) := fun n ↦
    dense_isGδ_isStrongMinAt hP (hf_prop n) (hf_bdd n) (hf_lsc n)
  have hU_inf : IsGδ U_inf ∧ Dense U_inf :=
    dense_isGδ_isStrongMinAt hP hfInf_prop hfInf_bdd hfInf_lsc
  let U : Set P := U_inf ∩ ⋂ n : ℕ, U_seq n
  have hU_gdelta : IsGδ U := hU_inf.1.inter (IsGδ.iInter fun n ↦ (hU_seq n).1)
  have hU_dense : Dense U :=
    hU_inf.2.inter_of_Gδ hU_inf.1 (IsGδ.iInter fun n ↦ (hU_seq n).1)
      (dense_iInter_of_Gδ (fun n ↦ (hU_seq n).1) (fun n ↦ (hU_seq n).2))
  refine ⟨U, hU_gdelta, hU_dense, fun g hg ↦ ?_⟩
  rcases hg with ⟨hg_inf, hg_seq⟩
  rw [mem_iInter] at hg_seq
  choose x hx_strong using hg_seq
  obtain ⟨xInf, hxInf_strong⟩ := hg_inf
  have hg_uc : UniformContinuous ((ι g : X →ᵇ ℝ) : X → ℝ) :=
    ((BoundedContinuousFunction.mem_uniformContinuousSubmodule _).mp (ι g).2)
  have h1g : ConvergesCond1 (fun n y ↦ f n y + (((ι g : X →ᵇ ℝ) y : ℝ) : EReal))
      (fun y ↦ fInf y + (((ι g : X →ᵇ ℝ) y : ℝ) : EReal)) :=
    h1.add_real _
  have h2g : ConvergesCond2 (fun n y ↦ f n y + (((ι g : X →ᵇ ℝ) y : ℝ) : EReal))
      (fun y ↦ fInf y + (((ι g : X →ᵇ ℝ) y : ℝ) : EReal)) :=
    h2.add_real_of_uniformContinuous hg_uc
  obtain ⟨c, _, hc_bound⟩ := hP.2.1
  have hfInf_g_prop : IsFiniteProper (fun y ↦ fInf y + (((ι g : X →ᵇ ℝ) y : ℝ) : EReal)) := by
    obtain ⟨x₀, hx₀⟩ := hfInf_prop
    exact ⟨x₀, EReal.add_ne_bot_iff.mpr ⟨hx₀.1, EReal.coe_ne_bot _⟩,
      EReal.add_ne_top hx₀.2 (EReal.coe_ne_top _)⟩
  have hfInf_g_bdd :
      IsRealBoundedBelow (fun y ↦ fInf y + (((ι g : X →ᵇ ℝ) y : ℝ) : EReal)) := by
    obtain ⟨m, hm⟩ := hfInf_bdd
    refine ⟨m - c * ‖g‖, fun y ↦ ?_⟩
    have h1y := hm y
    have h2y : -(c * ‖g‖) ≤ ((ι g : X →ᵇ ℝ) y) := (abs_le.mp (hc_bound g y)).1
    have h3y : ((m - c * ‖g‖ : ℝ) : EReal) ≤
        (m : EReal) + (((ι g : X →ᵇ ℝ) y : ℝ) : EReal) := by
      rw [← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith
    exact h3y.trans (add_le_add h1y le_rfl)
  obtain ⟨hx_tendsto, hval_tendsto⟩ := tendsto_strongMin_of_convergesCond
    hfInf_g_prop hfInf_g_bdd h1g h2g hx_strong hxInf_strong
  have hg_tendsto :
      Tendsto (fun n ↦ ((ι g : X →ᵇ ℝ) (x n))) atTop (𝓝 ((ι g : X →ᵇ ℝ) xInf)) :=
    ((ι g : X →ᵇ ℝ).continuous.tendsto xInf).comp hx_tendsto
  have hfn_top : ∀ n : ℕ, f n (x n) ≠ ⊤ := fun n ↦
    ne_top_of_isStrongMinAt_add_real (hf_prop n) (hx_strong n)
  have hfInf_top : fInf xInf ≠ ⊤ :=
    ne_top_of_isStrongMinAt_add_real hfInf_prop hxInf_strong
  have hf_val_tendsto : Tendsto (fun n ↦ f n (x n)) atTop (𝓝 (fInf xInf)) :=
    tendsto_of_tendsto_add_real (fun n ↦ (hf_bdd n).ne_bot (x n)) hfn_top
      (hfInf_bdd.ne_bot xInf) hfInf_top hval_tendsto hg_tendsto
  exact ⟨x, xInf, hx_strong, hxInf_strong, hx_tendsto, hf_val_tendsto⟩

/-- Corollary of `dense_isGδ_tendsto_strongMin`: whenever a dense $G_\delta$ perturbation `g`
yields strong minima `x n` and `xInf` as above, those strong minima are also the unique global
minimizers of `f n + ι g` and `fInf + ι g`. -/
theorem dense_isGδ_tendsto_strongMin_unique {X P : Type*} [MetricSpace X] [CompleteSpace X]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    {ι : P →ₗ[ℝ] BoundedContinuousFunction.uniformContinuousSubmodule ℝ X ℝ}
    (hP : IsPerturbationSpace X P ι)
    {f : ℕ → X → EReal} {fInf : X → EReal}
    (hf_prop : ∀ n : ℕ, IsFiniteProper (f n))
    (hf_bdd : ∀ n : ℕ, IsRealBoundedBelow (f n))
    (hf_lsc : ∀ n : ℕ, LowerSemicontinuous (f n))
    (hfInf_prop : IsFiniteProper fInf)
    (hfInf_bdd : IsRealBoundedBelow fInf)
    (hfInf_lsc : LowerSemicontinuous fInf)
    (h1 : ConvergesCond1 f fInf)
    (h2 : ConvergesCond2 f fInf) :
    ∃ U : Set P, IsGδ U ∧ Dense U ∧ ∀ g ∈ U, ∃ (x : ℕ → X) (xInf : X),
      (∀ n : ℕ, IsStrongMinAt (fun y ↦ f n y + (((ι g : X →ᵇ ℝ) y : ℝ) : EReal)) (x n) ∧
        (∀ y : X, IsMinOn (fun z ↦ f n z + (((ι g : X →ᵇ ℝ) z : ℝ) : EReal)) univ y →
          y = x n)) ∧
      (IsStrongMinAt (fun y ↦ fInf y + (((ι g : X →ᵇ ℝ) y : ℝ) : EReal)) xInf ∧
        (∀ y : X, IsMinOn (fun z ↦ fInf z + (((ι g : X →ᵇ ℝ) z : ℝ) : EReal)) univ y →
          y = xInf)) ∧
      Tendsto x atTop (𝓝 xInf) ∧
      Tendsto (fun n ↦ f n (x n)) atTop (𝓝 (fInf xInf)) := by
  obtain ⟨U, hU_gdelta, hU_dense, hU_spec⟩ :=
    dense_isGδ_tendsto_strongMin hP hf_prop hf_bdd hf_lsc hfInf_prop hfInf_bdd hfInf_lsc h1 h2
  refine ⟨U, hU_gdelta, hU_dense, fun g hg ↦ ?_⟩
  obtain ⟨x, xInf, hx_strong, hxInf_strong, hx_tendsto, hf_tendsto⟩ := hU_spec g hg
  refine ⟨x, xInf, fun n ↦ ⟨hx_strong n, fun y hy ↦ (hx_strong n).eq_of_isMinOn hy⟩,
    ⟨hxInf_strong, fun y hy ↦ hxInf_strong.eq_of_isMinOn hy⟩, hx_tendsto, hf_tendsto⟩

end MainTheorem

section SmoothAndMetricCorollaries

private lemma exists_norm_lt_tendsto_strongMin_of_perturbationSpace
    {X P : Type*} [MetricSpace X] [CompleteSpace X]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    {ι : P →ₗ[ℝ] BoundedContinuousFunction.uniformContinuousSubmodule ℝ X ℝ}
    (hP : IsPerturbationSpace X P ι)
    {f : ℕ → X → EReal} {fInf : X → EReal}
    (hf_prop : ∀ n : ℕ, IsFiniteProper (f n))
    (hf_bdd : ∀ n : ℕ, IsRealBoundedBelow (f n))
    (hf_lsc : ∀ n : ℕ, LowerSemicontinuous (f n))
    (hfInf_prop : IsFiniteProper fInf)
    (hfInf_bdd : IsRealBoundedBelow fInf)
    (hfInf_lsc : LowerSemicontinuous fInf)
    (h1 : ConvergesCond1 f fInf)
    (h2 : ConvergesCond2 f fInf)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : P, ‖g‖ < ε ∧ ∃ (x : ℕ → X) (xInf : X),
      (∀ n : ℕ, IsStrongMinAt (fun y ↦ f n y + (((ι g : X →ᵇ ℝ) y : ℝ) : EReal)) (x n) ∧
        (∀ y : X, IsMinOn (fun z ↦ f n z + (((ι g : X →ᵇ ℝ) z : ℝ) : EReal)) univ y →
          y = x n)) ∧
      (IsStrongMinAt (fun y ↦ fInf y + (((ι g : X →ᵇ ℝ) y : ℝ) : EReal)) xInf ∧
        (∀ y : X, IsMinOn (fun z ↦ fInf z + (((ι g : X →ᵇ ℝ) z : ℝ) : EReal)) univ y →
          y = xInf)) ∧
      Tendsto x atTop (𝓝 xInf) ∧
      Tendsto (fun n ↦ f n (x n)) atTop (𝓝 (fInf xInf)) := by
  obtain ⟨U, _, hU_dense, hU_spec⟩ := dense_isGδ_tendsto_strongMin_unique
    hP hf_prop hf_bdd hf_lsc hfInf_prop hfInf_bdd hfInf_lsc h1 h2
  obtain ⟨g, hg_ball, hgU⟩ := Metric.dense_iff.mp hU_dense 0 ε hε
  rw [Metric.mem_ball, dist_zero_right] at hg_ball
  exact ⟨g, hg_ball, hU_spec g hgU⟩

/-- Fréchet-smooth simultaneous perturbed minimization corollary (`BoundedLipschitzFDerivFunction`
form): when `E` is a Banach space whose norm is Fréchet differentiable away from `0`, every `ε > 0`
admits `g : BoundedLipschitzFDerivFunction E` with `‖g‖ < ε` (hence `|g x| < ε` and
`‖fderiv ℝ g x‖ < ε` everywhere) such that `f n + g` and `fInf + g` attain unique strong minima
converging in point and value. -/
theorem exists_boundedLipschitzFDeriv_norm_lt_tendsto_strongMin
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hdiff : ∀ x : E, x ≠ 0 → DifferentiableAt ℝ (‖·‖) x)
    {f : ℕ → E → EReal} {fInf : E → EReal}
    (hf_prop : ∀ n : ℕ, IsFiniteProper (f n))
    (hf_bdd : ∀ n : ℕ, IsRealBoundedBelow (f n))
    (hf_lsc : ∀ n : ℕ, LowerSemicontinuous (f n))
    (hfInf_prop : IsFiniteProper fInf)
    (hfInf_bdd : IsRealBoundedBelow fInf)
    (hfInf_lsc : LowerSemicontinuous fInf)
    (h1 : ConvergesCond1 f fInf)
    (h2 : ConvergesCond2 f fInf)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : BoundedLipschitzFDerivFunction E, ‖g‖ < ε ∧
      ∃ (x : ℕ → E) (xInf : E),
        (∀ n : ℕ, IsStrongMinAt (fun y ↦ f n y + (g y : EReal)) (x n) ∧
          (∀ y : E, IsMinOn (fun z ↦ f n z + (g z : EReal)) univ y → y = x n)) ∧
        (IsStrongMinAt (fun y ↦ fInf y + (g y : EReal)) xInf ∧
          (∀ y : E, IsMinOn (fun z ↦ fInf z + (g z : EReal)) univ y → y = xInf)) ∧
        Tendsto x atTop (𝓝 xInf) ∧
        Tendsto (fun n ↦ f n (x n)) atTop (𝓝 (fInf xInf)) :=
  exists_norm_lt_tendsto_strongMin_of_perturbationSpace
    (BoundedLipschitzFDerivFunction.isPerturbationSpace E hdiff)
    hf_prop hf_bdd hf_lsc hfInf_prop hfInf_bdd hfInf_lsc h1 h2 hε

/-- On a real Banach space `E` whose norm is Fréchet differentiable away from `0`, if `(f n)` and
`fInf` are finitely proper, lower semicontinuous, real-bounded below, and satisfy `ConvergesCond1`
and `ConvergesCond2`, then for each `ε > 0` there is a Fréchet-differentiable globally Lipschitz
function `g : E → ℝ` with `|g x| < ε` and `‖fderiv ℝ g x‖ < ε` for all `x : E` such that each
`f n + g` and `fInf + g` attains a unique strong minimum at `x n` and `xInf` with `x n → xInf`
and `f n (x n) → fInf xInf`. -/
theorem exists_fderiv_lt_tendsto_strongMin
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hdiff : ∀ x : E, x ≠ 0 → DifferentiableAt ℝ (‖·‖) x)
    {f : ℕ → E → EReal} {fInf : E → EReal}
    (hf_prop : ∀ n : ℕ, IsFiniteProper (f n))
    (hf_bdd : ∀ n : ℕ, IsRealBoundedBelow (f n))
    (hf_lsc : ∀ n : ℕ, LowerSemicontinuous (f n))
    (hfInf_prop : IsFiniteProper fInf)
    (hfInf_bdd : IsRealBoundedBelow fInf)
    (hfInf_lsc : LowerSemicontinuous fInf)
    (h1 : ConvergesCond1 f fInf)
    (h2 : ConvergesCond2 f fInf)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : E → ℝ, Differentiable ℝ g ∧ Metric.IsLipschitz g ∧
      (∀ x : E, |g x| < ε) ∧ (∀ x : E, ‖fderiv ℝ g x‖ < ε) ∧
      ∃ (x : ℕ → E) (xInf : E),
        (∀ n : ℕ, IsStrongMinAt (fun y ↦ f n y + (g y : EReal)) (x n) ∧
          (∀ y : E, IsMinOn (fun z ↦ f n z + (g z : EReal)) univ y → y = x n)) ∧
        (IsStrongMinAt (fun y ↦ fInf y + (g y : EReal)) xInf ∧
          (∀ y : E, IsMinOn (fun z ↦ fInf z + (g z : EReal)) univ y → y = xInf)) ∧
        Tendsto x atTop (𝓝 xInf) ∧
        Tendsto (fun n ↦ f n (x n)) atTop (𝓝 (fInf xInf)) := by
  obtain ⟨g, hg_lt, x, xInf, hx, hxInf, hxt, hft⟩ :=
    exists_boundedLipschitzFDeriv_norm_lt_tendsto_strongMin
      hdiff hf_prop hf_bdd hf_lsc hfInf_prop hfInf_bdd hfInf_lsc h1 h2 hε
  refine ⟨g, g.differentiable, g.isLipschitz, fun y ↦ (g.norm_apply_le y).trans_lt hg_lt,
    fun y ↦ (g.norm_fderiv_le y).trans_lt hg_lt, x, xInf, hx, hxInf, hxt, hft⟩

/-- Gâteaux-smooth simultaneous perturbed minimization corollary on a Banach space whose norm is
Gâteaux differentiable away from `0`. -/
theorem exists_boundedLipschitzGDeriv_norm_lt_tendsto_strongMin
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hdiff : ∀ x : E, x ≠ 0 → GateauxDifferentiableAt ℝ (‖·‖) x)
    {f : ℕ → E → EReal} {fInf : E → EReal}
    (hf_prop : ∀ n : ℕ, IsFiniteProper (f n))
    (hf_bdd : ∀ n : ℕ, IsRealBoundedBelow (f n))
    (hf_lsc : ∀ n : ℕ, LowerSemicontinuous (f n))
    (hfInf_prop : IsFiniteProper fInf)
    (hfInf_bdd : IsRealBoundedBelow fInf)
    (hfInf_lsc : LowerSemicontinuous fInf)
    (h1 : ConvergesCond1 f fInf)
    (h2 : ConvergesCond2 f fInf)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : BoundedLipschitzGDerivFunction E, ‖g‖ < ε ∧
      ∃ (x : ℕ → E) (xInf : E),
        (∀ n : ℕ, IsStrongMinAt (fun y ↦ f n y + (g y : EReal)) (x n) ∧
          (∀ y : E, IsMinOn (fun z ↦ f n z + (g z : EReal)) univ y → y = x n)) ∧
        (IsStrongMinAt (fun y ↦ fInf y + (g y : EReal)) xInf ∧
          (∀ y : E, IsMinOn (fun z ↦ fInf z + (g z : EReal)) univ y → y = xInf)) ∧
        Tendsto x atTop (𝓝 xInf) ∧
        Tendsto (fun n ↦ f n (x n)) atTop (𝓝 (fInf xInf)) :=
  exists_norm_lt_tendsto_strongMin_of_perturbationSpace
    (BoundedLipschitzGDerivFunction.isPerturbationSpace E hdiff)
    hf_prop hf_bdd hf_lsc hfInf_prop hfInf_bdd hfInf_lsc h1 h2 hε

/-- Gâteaux-smooth simultaneous perturbed minimization corollary on a Banach space admitting a
Lipschitz bump function Gâteaux differentiable away from `0`. -/
theorem exists_boundedLipschitzGDeriv_norm_lt_tendsto_strongMin_of_bump
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (b : E → ℝ) (hb_lip : Metric.IsLipschitz b) (hb_zero : b 0 ≠ 0)
    (r : ℝ) (hr_pos : 0 < r) (hb_supp : ∀ y : E, r ≤ ‖y‖ → b y = 0)
    (hb_diff : ∀ y : E, y ≠ 0 → GateauxDifferentiableAt ℝ b y)
    {f : ℕ → E → EReal} {fInf : E → EReal}
    (hf_prop : ∀ n : ℕ, IsFiniteProper (f n))
    (hf_bdd : ∀ n : ℕ, IsRealBoundedBelow (f n))
    (hf_lsc : ∀ n : ℕ, LowerSemicontinuous (f n))
    (hfInf_prop : IsFiniteProper fInf)
    (hfInf_bdd : IsRealBoundedBelow fInf)
    (hfInf_lsc : LowerSemicontinuous fInf)
    (h1 : ConvergesCond1 f fInf)
    (h2 : ConvergesCond2 f fInf)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : BoundedLipschitzGDerivFunction E, ‖g‖ < ε ∧
      ∃ (x : ℕ → E) (xInf : E),
        (∀ n : ℕ, IsStrongMinAt (fun y ↦ f n y + (g y : EReal)) (x n) ∧
          (∀ y : E, IsMinOn (fun z ↦ f n z + (g z : EReal)) univ y → y = x n)) ∧
        (IsStrongMinAt (fun y ↦ fInf y + (g y : EReal)) xInf ∧
          (∀ y : E, IsMinOn (fun z ↦ fInf z + (g z : EReal)) univ y → y = xInf)) ∧
        Tendsto x atTop (𝓝 xInf) ∧
        Tendsto (fun n ↦ f n (x n)) atTop (𝓝 (fInf xInf)) :=
  exists_norm_lt_tendsto_strongMin_of_perturbationSpace
    (BoundedLipschitzGDerivFunction.isPerturbationSpace_of_bump
      E b hb_lip hb_zero r hr_pos hb_supp hb_diff)
    hf_prop hf_bdd hf_lsc hfInf_prop hfInf_bdd hfInf_lsc h1 h2 hε

/-- Bounded-Lipschitz simultaneous perturbed minimization corollary ($\mathcal{P}_2$) on an
arbitrary complete metric space `X`. -/
theorem exists_boundedLipschitz_norm_lt_tendsto_strongMin
    {X : Type*} [MetricSpace X] [CompleteSpace X]
    {f : ℕ → X → EReal} {fInf : X → EReal}
    (hf_prop : ∀ n : ℕ, IsFiniteProper (f n))
    (hf_bdd : ∀ n : ℕ, IsRealBoundedBelow (f n))
    (hf_lsc : ∀ n : ℕ, LowerSemicontinuous (f n))
    (hfInf_prop : IsFiniteProper fInf)
    (hfInf_bdd : IsRealBoundedBelow fInf)
    (hfInf_lsc : LowerSemicontinuous fInf)
    (h1 : ConvergesCond1 f fInf)
    (h2 : ConvergesCond2 f fInf)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : BoundedLipschitzFunction X, ‖g‖ < ε ∧
      ∃ (x : ℕ → X) (xInf : X),
        (∀ n : ℕ, IsStrongMinAt (fun y ↦ f n y + (g y : EReal)) (x n) ∧
          (∀ y : X, IsMinOn (fun z ↦ f n z + (g z : EReal)) univ y → y = x n)) ∧
        (IsStrongMinAt (fun y ↦ fInf y + (g y : EReal)) xInf ∧
          (∀ y : X, IsMinOn (fun z ↦ fInf z + (g z : EReal)) univ y → y = xInf)) ∧
        Tendsto x atTop (𝓝 xInf) ∧
        Tendsto (fun n ↦ f n (x n)) atTop (𝓝 (fInf xInf)) :=
  exists_norm_lt_tendsto_strongMin_of_perturbationSpace
    (BoundedLipschitzFunction.isPerturbationSpace X)
    hf_prop hf_bdd hf_lsc hfInf_prop hfInf_bdd hfInf_lsc h1 h2 hε

end SmoothAndMetricCorollaries

section SectionOneExamples

/-- Uniform convergence on `X` implies both `ConvergesCond1` and `ConvergesCond2`. -/
theorem convergesCond_of_tendstoUniformly {X : Type*} [PseudoMetricSpace X]
    {f : ℕ → X → ℝ} {fInf : X → ℝ} (hunif : TendstoUniformly f fInf atTop) :
    ConvergesCond1 (fun n x ↦ (f n x : EReal)) (fun x ↦ (fInf x : EReal)) ∧
      ConvergesCond2 (fun n x ↦ (f n x : EReal)) (fun x ↦ (fInf x : EReal)) := by
  refine ⟨fun x ↦ EReal.tendsto_coe.mpr (hunif.tendsto_at x), fun ε hε ↦ ?_⟩
  rw [Metric.tendstoUniformly_iff] at hunif
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hunif ε hε)
  refine ⟨N, fun n hn x ↦ ?_⟩
  have hdist : dist (fInf x) (f n x) < ε := hN n hn x
  rw [Real.dist_eq, abs_lt] at hdist
  have hle1 : closedBallInf (fun y ↦ (fInf y : EReal)) ε x ≤ (fInf x : EReal) :=
    closedBallInf_le_self hε.le x
  have hle2 : (fInf x : EReal) - (ε : EReal) ≤ (f n x : EReal) := by
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
    linarith
  exact (EReal.sub_le_sub hle1 le_rfl).trans hle2

/-- Extended-real indicator function of a set `A : Set X`, taking `0` on `A` and `⊤` outside `A`.
-/
noncomputable def indicatorEReal {X : Type*} (A : Set X) (x : X) : EReal :=
  by classical exact if x ∈ A then 0 else ⊤

@[simp]
lemma indicatorEReal_of_mem {X : Type*} {A : Set X} {x : X} (hx : x ∈ A) :
    indicatorEReal A x = 0 := by
  classical simp [indicatorEReal, hx]

@[simp]
lemma indicatorEReal_of_notMem {X : Type*} {A : Set X} {x : X} (hx : x ∉ A) :
    indicatorEReal A x = ⊤ := by
  classical simp [indicatorEReal, hx]

/-- The extended-real indicator of a nonempty closed set is finitely proper, real-bounded below,
and lower semicontinuous. -/
theorem indicatorEReal_props {X : Type*} [TopologicalSpace X] {A : Set X}
    (hA_ne : A.Nonempty) (hA_closed : IsClosed A) :
    IsFiniteProper (indicatorEReal A) ∧ IsRealBoundedBelow (indicatorEReal A) ∧
      LowerSemicontinuous (indicatorEReal A) := by
  refine ⟨⟨hA_ne.some, ?_⟩, ⟨0, fun x ↦ ?_⟩, ?_⟩
  · simp [hA_ne.some_mem]
  · by_cases hx : x ∈ A
    · simp [hx]
    · simp [hx]
  · intro x a ha
    by_cases hx : x ∈ A
    · rw [indicatorEReal_of_mem hx] at ha
      exact Eventually.of_forall fun y ↦ ha.trans_le (by by_cases hy : y ∈ A <;> simp [hy])
    · rw [indicatorEReal_of_notMem hx] at ha
      refine Eventually.mono (hA_closed.isOpen_compl.mem_nhds hx) fun y hy ↦ ?_
      change a < indicatorEReal A y
      rw [indicatorEReal_of_notMem hy]
      exact ha

/-- Indicator functional of `[0, 1 / (n + 1)]` on `ℝ`. -/
noncomputable def indicatorIcc (n : ℕ) : ℝ → EReal :=
  indicatorEReal (Icc (0 : ℝ) (1 / ((n : ℝ) + 1)))

/-- Indicator functional of `{0}` on `ℝ`. -/
noncomputable def indicatorZero : ℝ → EReal :=
  indicatorEReal {(0 : ℝ)}

/-- Properness, boundedness below, and lower semicontinuity of `indicatorIcc n`. -/
theorem indicatorIcc_props (n : ℕ) :
    IsFiniteProper (indicatorIcc n) ∧ IsRealBoundedBelow (indicatorIcc n) ∧
      LowerSemicontinuous (indicatorIcc n) :=
  indicatorEReal_props ⟨0, left_mem_Icc.mpr (by positivity)⟩ isClosed_Icc

/-- Properness, boundedness below, and lower semicontinuity of `indicatorZero`. -/
theorem indicatorZero_props :
    IsFiniteProper indicatorZero ∧ IsRealBoundedBelow indicatorZero ∧
      LowerSemicontinuous indicatorZero :=
  indicatorEReal_props ⟨0, mem_singleton 0⟩ isClosed_singleton

/-- Pointwise convergence (`ConvergesCond1`) for `indicatorIcc n → indicatorZero`. -/
theorem convergesCond1_indicatorIcc : ConvergesCond1 indicatorIcc indicatorZero := by
  intro x
  by_cases hx : x = 0
  · subst hx
    have hev : ∀ n : ℕ, indicatorIcc n 0 = 0 := fun n ↦
      indicatorEReal_of_mem (left_mem_Icc.mpr (by positivity))
    simp_rw [hev, indicatorZero, indicatorEReal_of_mem (mem_singleton (0 : ℝ))]
    exact tendsto_const_nhds
  · have hev_notMem : ∀ᶠ n : ℕ in atTop, x ∉ Icc (0 : ℝ) (1 / ((n : ℝ) + 1)) := by
      rcases lt_or_gt_of_ne hx with hx0 | hx0
      · exact Eventually.of_forall fun _ hmem ↦ hx0.not_ge hmem.1
      · obtain ⟨N, hN⟩ := exists_nat_one_div_lt hx0
        refine eventually_atTop.mpr ⟨N, fun n hn hmem ↦ ?_⟩
        have hle : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by gcongr)
        linarith [hmem.2]
    have hev_eq : ∀ᶠ n : ℕ in atTop, indicatorIcc n x = indicatorZero x := by
      refine hev_notMem.mono fun n hn ↦ ?_
      change indicatorEReal (Icc (0 : ℝ) (1 / ((n : ℝ) + 1))) x = indicatorEReal {(0 : ℝ)} x
      rw [indicatorEReal_of_notMem hn,
        indicatorEReal_of_notMem (mem_singleton_iff.not.mpr hx)]
    exact tendsto_const_nhds.congr' (hev_eq.mono fun _ h ↦ h.symm)

/-- Lower-envelope convergence (`ConvergesCond2`) for `indicatorIcc n → indicatorZero`. -/
theorem convergesCond2_indicatorIcc : ConvergesCond2 indicatorIcc indicatorZero := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun n hn x ↦ ?_⟩
  by_cases hx : x ∈ Icc (0 : ℝ) (1 / ((n : ℝ) + 1))
  · have hle : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by gcongr)
    have hdist : dist (0 : ℝ) x ≤ ε := by
      rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hx.1]
      linarith [hx.2]
    have hcb : closedBallInf indicatorZero ε x ≤ (0 : EReal) :=
      (closedBallInf_le_of_dist_le hdist).trans_eq
        (indicatorEReal_of_mem (mem_singleton (0 : ℝ)))
    have hsub : closedBallInf indicatorZero ε x - (ε : EReal) ≤ (0 : EReal) := by
      refine (EReal.sub_le_sub hcb le_rfl).trans ?_
      rw [← EReal.coe_zero, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      linarith
    have hmem_ind : indicatorIcc n x = 0 := indicatorEReal_of_mem hx
    rw [hmem_ind]
    exact hsub
  · have htop : indicatorIcc n x = ⊤ := indicatorEReal_of_notMem hx
    rw [htop]
    exact le_top

/-- `indicatorIcc n` does not coincide eventually with `indicatorZero` uniformly: at
`x = 1 / (n + 1)` the two indicators differ for every `n`. -/
theorem not_eventually_eq_indicatorIcc :
    ¬ ∃ N : ℕ, ∀ n ≥ N, ∀ x : ℝ, indicatorIcc n x = indicatorZero x := by
  rintro ⟨N, hN⟩
  have hmem : (1 / ((N : ℝ) + 1)) ∈ Icc (0 : ℝ) (1 / ((N : ℝ) + 1)) :=
    ⟨by positivity, le_rfl⟩
  have hne : (1 / ((N : ℝ) + 1) : ℝ) ≠ 0 := by positivity
  have h0 : indicatorIcc N (1 / ((N : ℝ) + 1)) = 0 :=
    indicatorEReal_of_mem hmem
  have htop : indicatorZero (1 / ((N : ℝ) + 1)) = ⊤ :=
    indicatorEReal_of_notMem (mem_singleton_iff.not.mpr hne)
  have heq := hN N le_rfl (1 / ((N : ℝ) + 1))
  rw [h0, htop] at heq
  exact EReal.coe_ne_top 0 heq

/-- Rockafellar–Wets epi-convergent sequence `f n x = max (-1) (x / (n + 1))` on `ℝ`. -/
noncomputable def rockafellarWetsSeq (n : ℕ) (x : ℝ) : EReal :=
  ((max (-1 : ℝ) (x / ((n : ℝ) + 1)) : ℝ) : EReal)

/-- Constant zero limit function in the Rockafellar–Wets example. -/
noncomputable def rockafellarWetsLim (_ : ℝ) : EReal := 0

/-- Properness, boundedness below, and lower semicontinuity of `rockafellarWetsSeq n`. -/
theorem rockafellarWetsSeq_props (n : ℕ) :
    IsFiniteProper (rockafellarWetsSeq n) ∧ IsRealBoundedBelow (rockafellarWetsSeq n) ∧
      LowerSemicontinuous (rockafellarWetsSeq n) := by
  refine ⟨⟨0, EReal.coe_ne_bot _, EReal.coe_ne_top _⟩,
    ⟨-1, fun x ↦ EReal.coe_le_coe_iff.mpr (le_max_left _ _)⟩, ?_⟩
  have hcont : Continuous fun x : ℝ ↦ max (-1 : ℝ) (x / ((n : ℝ) + 1)) :=
    continuous_const.max (continuous_id.div_const _)
  exact (EReal.continuous_coe_iff.mpr hcont).lowerSemicontinuous

/-- Properness, boundedness below, and lower semicontinuity of `rockafellarWetsLim`. -/
theorem rockafellarWetsLim_props :
    IsFiniteProper rockafellarWetsLim ∧ IsRealBoundedBelow rockafellarWetsLim ∧
      LowerSemicontinuous rockafellarWetsLim :=
  ⟨⟨0, EReal.coe_ne_bot _, EReal.coe_ne_top _⟩, ⟨0, fun _ ↦ le_rfl⟩,
    continuous_const.lowerSemicontinuous⟩

/-- Pointwise convergence (`ConvergesCond1`) holds for the Rockafellar–Wets sequence. -/
theorem convergesCond1_rockafellarWets :
    ConvergesCond1 rockafellarWetsSeq rockafellarWetsLim := by
  intro x
  have hdiv : Tendsto (fun n : ℕ ↦ x / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have hmul : Tendsto (fun n : ℕ ↦ x * (1 / ((n : ℝ) + 1))) atTop (𝓝 (x * 0)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.const_mul x
    rw [mul_zero] at hmul
    refine hmul.congr fun n ↦ ?_
    ring
  have hmax : Tendsto (fun n : ℕ ↦ max (-1 : ℝ) (x / ((n : ℝ) + 1))) atTop (𝓝 (max (-1) 0)) :=
    (tendsto_const_nhds (x := (-1 : ℝ))).max hdiv
  have h0 : max (-1 : ℝ) 0 = 0 := max_eq_right (by norm_num)
  rw [h0] at hmax
  exact EReal.tendsto_coe.mpr hmax

/-- Condition `ConvergesCond2` fails for the Rockafellar–Wets sequence. -/
theorem not_convergesCond2_rockafellarWets :
    ¬ ConvergesCond2 rockafellarWetsSeq rockafellarWetsLim := by
  intro h2
  obtain ⟨N, hN⟩ := h2 (1 / 2) (by norm_num)
  have hcb : closedBallInf rockafellarWetsLim (1 / 2) (-((N : ℝ) + 1)) = 0 := by
    refine le_antisymm ?_ (le_iInf fun _ ↦ le_rfl)
    exact closedBallInf_le_self (by norm_num) (-((N : ℝ) + 1))
  have hineq := hN N le_rfl (-((N : ℝ) + 1))
  rw [hcb, rockafellarWetsSeq] at hineq
  have hval : -((N : ℝ) + 1) / ((N : ℝ) + 1) = -1 := by
    have hpos : (N : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hpos]
  rw [hval, max_self, ← EReal.coe_zero, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hineq
  linarith

/-- Global infimum of `rockafellarWetsSeq n` equals `-1`. -/
theorem iInf_rockafellarWetsSeq (n : ℕ) : (⨅ x : ℝ, rockafellarWetsSeq n x) = (-1 : EReal) := by
  refine le_antisymm ?_ (le_iInf fun x ↦ EReal.coe_le_coe_iff.mpr (le_max_left _ _))
  refine (iInf_le (rockafellarWetsSeq n) (-((n : ℝ) + 1))).trans_eq ?_
  have hpos : (n : ℝ) + 1 ≠ 0 := by positivity
  have hval : -((n : ℝ) + 1) / ((n : ℝ) + 1) = -1 := by field_simp [hpos]
  dsimp [rockafellarWetsSeq]
  rw [hval, max_self]
  rfl

/-- Global infimum of `rockafellarWetsLim` equals `0`. -/
theorem iInf_rockafellarWetsLim : (⨅ x : ℝ, rockafellarWetsLim x) = 0 := by
  simp [rockafellarWetsLim]

/-- Global infima fail to converge in the Rockafellar–Wets example. -/
theorem not_tendsto_iInf_rockafellarWets :
    ¬ Tendsto (fun n : ℕ ↦ ⨅ x : ℝ, rockafellarWetsSeq n x) atTop
        (𝓝 (⨅ x : ℝ, rockafellarWetsLim x)) := by
  simp_rw [iInf_rockafellarWetsSeq, iInf_rockafellarWetsLim]
  intro hlim
  have h0 : (-1 : EReal) = 0 :=
    tendsto_nhds_unique (f := fun _ : ℕ ↦ (-1 : EReal)) tendsto_const_nhds hlim
  have h0' : ((-1 : ℝ) : EReal) = (0 : ℝ) := h0
  rw [EReal.coe_eq_coe_iff] at h0'
  norm_num at h0'

/-- No dense subset `U` of `BoundedLipschitzFunction ℝ` can yield perturbed minimizers satisfying
`f n (x n) → fInf xInf` for the Rockafellar–Wets sequence. -/
theorem not_thm_minconv_rockafellarWets :
    ¬ ∃ U : Set (BoundedLipschitzFunction ℝ), Dense U ∧
      ∀ g ∈ U, ∃ (x : ℕ → ℝ) (xInf : ℝ),
        (∀ n : ℕ, IsStrongMinAt (fun y ↦ rockafellarWetsSeq n y + (g y : EReal)) (x n)) ∧
        IsStrongMinAt (fun y ↦ rockafellarWetsLim y + (g y : EReal)) xInf ∧
        Tendsto x atTop (𝓝 xInf) ∧
        Tendsto (fun n ↦ rockafellarWetsSeq n (x n)) atTop (𝓝 (rockafellarWetsLim xInf)) := by
  rintro ⟨U, hU_dense, hU_spec⟩
  obtain ⟨g, hg_ball, hgU⟩ :=
    (Metric.dense_iff.mp hU_dense) (0 : BoundedLipschitzFunction ℝ) (1 / 4) (by norm_num)
  rw [Metric.mem_ball, dist_zero_right] at hg_ball
  obtain ⟨x, xInf, hx_strong, _, _, hval_lim⟩ := hU_spec g hgU
  have hle : ∀ n : ℕ, rockafellarWetsSeq n (x n) ≤ ((-1 / 2 : ℝ) : EReal) := by
    intro n
    let z : ℝ := -((n : ℝ) + 1)
    have hpos : (n : ℝ) + 1 ≠ 0 := by positivity
    have hval : z / ((n : ℝ) + 1) = -1 := by
      dsimp [z]
      field_simp [hpos]
    have hfz : rockafellarWetsSeq n z = (-1 : EReal) := by
      dsimp [rockafellarWetsSeq]
      rw [hval, max_self]
      rfl
    have hmin := (hx_strong n).isMinOn (mem_univ z)
    change rockafellarWetsSeq n (x n) + (g (x n) : EReal) ≤
      rockafellarWetsSeq n z + (g z : EReal) at hmin
    rw [hfz] at hmin
    have hgx : -(1 / 4 : ℝ) ≤ g (x n) := by
      linarith [(abs_le.mp ((g.norm_apply_le (x n)).trans hg_ball.le)).1]
    have hgz : g z ≤ 1 / 4 := by
      linarith [(abs_le.mp ((g.norm_apply_le z).trans hg_ball.le)).2]
    have hle_sum : rockafellarWetsSeq n (x n) + ((-1 / 4 : ℝ) : EReal) ≤
        ((-1 + 1 / 4 : ℝ) : EReal) := by
      have h1 : rockafellarWetsSeq n (x n) + ((-1 / 4 : ℝ) : EReal) ≤
          rockafellarWetsSeq n (x n) + (g (x n) : EReal) :=
        add_le_add le_rfl (EReal.coe_le_coe_iff.mpr (by linarith))
      have h2 : (-1 : EReal) + (g z : EReal) ≤ ((-1 + 1 / 4 : ℝ) : EReal) := by
        rw [← EReal.coe_one, ← EReal.coe_neg, ← EReal.coe_add, EReal.coe_le_coe_iff]
        linarith
      exact h1.trans (hmin.trans h2)
    have hbot : rockafellarWetsSeq n (x n) ≠ ⊥ :=
      (rockafellarWetsSeq_props n).2.1.ne_bot (x n)
    have htop : rockafellarWetsSeq n (x n) ≠ ⊤ := by
      dsimp [rockafellarWetsSeq]
      exact EReal.coe_ne_top _
    have hr_lt : (rockafellarWetsSeq n (x n)).toReal ≤ -1 / 2 := by
      rw [← EReal.coe_toReal htop hbot, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle_sum
      linarith
    rw [← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff]
    exact hr_lt
  have hlim_le : rockafellarWetsLim xInf ≤ ((-1 / 2 : ℝ) : EReal) :=
    le_of_tendsto hval_lim (Eventually.of_forall hle)
  rw [rockafellarWetsLim, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hlim_le
  norm_num at hlim_le

end SectionOneExamples

section IntendedDomainWitness

/-- Smooth perturbation space holds unconditionally on `EuclideanSpace ℝ (Fin 2)` since its
Euclidean norm is Fréchet differentiable away from `0`. -/
theorem isPerturbationSpace_euclideanSpace :
    IsPerturbationSpace (EuclideanSpace ℝ (Fin 2))
      (BoundedLipschitzFDerivFunction (EuclideanSpace ℝ (Fin 2)))
      (BoundedLipschitzFDerivFunction.toUniformContinuous (EuclideanSpace ℝ (Fin 2))) :=
  BoundedLipschitzFDerivFunction.isPerturbationSpace (EuclideanSpace ℝ (Fin 2))
    fun _ hx ↦ (differentiableAt_id (𝕜 := ℝ)).norm ℝ hx

/-- Non-convex double-well sequence on `EuclideanSpace ℝ (Fin 2)` whose limit attains its minimum
along the entire unit circle (hence lacks a strong minimum before perturbation). -/
noncomputable def doubleWellSeq (n : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : EReal :=
  (((‖x‖ ^ 2 - 1) ^ 2 + (1 / ((n : ℝ) + 1)) * min 1 ‖x‖ : ℝ) : EReal)

/-- Limiting double-well functional on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def doubleWellLim (x : EuclideanSpace ℝ (Fin 2)) : EReal :=
  (((‖x‖ ^ 2 - 1) ^ 2 : ℝ) : EReal)

/-- The unperturbed limiting double-well functional attains its minimum at multiple distinct points,
so it does not have a strong minimum prior to perturbation. -/
theorem doubleWellLim_nonunique_min :
    let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.equiv (Fin 2) ℝ |>.symm ![1, 0]
    let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.equiv (Fin 2) ℝ |>.symm ![-1, 0]
    IsMinOn doubleWellLim univ e0 ∧ IsMinOn doubleWellLim univ e1 ∧ e0 ≠ e1 := by
  intro e0 e1
  have he0_norm : ‖e0‖ = 1 := by
    rw [PiLp.norm_eq_of_L2]
    simp [e0, Real.sqrt_one]
  have he1_norm : ‖e1‖ = 1 := by
    rw [PiLp.norm_eq_of_L2]
    simp [e1, Real.sqrt_one]
  have hge0 : ∀ x : EuclideanSpace ℝ (Fin 2), (0 : EReal) ≤ doubleWellLim x := fun x ↦ by
    rw [doubleWellLim, ← EReal.coe_zero, EReal.coe_le_coe_iff]
    exact sq_nonneg _
  refine ⟨fun x _ ↦ ?_, fun x _ ↦ ?_, fun h ↦ ?_⟩
  · have hz : doubleWellLim e0 = 0 := by simp [doubleWellLim, he0_norm]
    rw [hz]
    exact hge0 x
  · have hz : doubleWellLim e1 = 0 := by simp [doubleWellLim, he1_norm]
    rw [hz]
    exact hge0 x
  · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [e0, e1] at h0
    linarith

/-- Intended-domain joint-satisfiability witness for simultaneous perturbed minimization and its
Fréchet-smooth corollary on `EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_fderiv_lt_tendsto_strongMin_doubleWell {ε : ℝ} (hε : 0 < ε) :
    ∃ g : EuclideanSpace ℝ (Fin 2) → ℝ, Differentiable ℝ g ∧ Metric.IsLipschitz g ∧
      (∀ x, |g x| < ε) ∧ (∀ x, ‖fderiv ℝ g x‖ < ε) ∧
      ∃ (x : ℕ → EuclideanSpace ℝ (Fin 2)) (xInf : EuclideanSpace ℝ (Fin 2)),
        (∀ n : ℕ, IsStrongMinAt (fun y ↦ doubleWellSeq n y + (g y : EReal)) (x n) ∧
          (∀ y, IsMinOn (fun z ↦ doubleWellSeq n z + (g z : EReal)) univ y → y = x n)) ∧
        (IsStrongMinAt (fun y ↦ doubleWellLim y + (g y : EReal)) xInf ∧
          (∀ y, IsMinOn (fun z ↦ doubleWellLim z + (g z : EReal)) univ y → y = xInf)) ∧
        Tendsto x atTop (𝓝 xInf) ∧
        Tendsto (fun n ↦ doubleWellSeq n (x n)) atTop (𝓝 (doubleWellLim xInf)) := by
  have hf_prop : ∀ n : ℕ, IsFiniteProper (doubleWellSeq n) := fun n ↦
    ⟨0, EReal.coe_ne_bot _, EReal.coe_ne_top _⟩
  have hf_bdd : ∀ n : ℕ, IsRealBoundedBelow (doubleWellSeq n) := fun n ↦
    ⟨0, fun y ↦ by
      have hmin : 0 ≤ min (1 : ℝ) ‖y‖ := le_min zero_le_one (norm_nonneg y)
      change ((0 : ℝ) : EReal) ≤
        (((‖y‖ ^ 2 - 1) ^ 2 + (1 / ((n : ℝ) + 1)) * min 1 ‖y‖ : ℝ) : EReal)
      rw [EReal.coe_le_coe_iff]
      positivity⟩
  have hf_lsc : ∀ n : ℕ, LowerSemicontinuous (doubleWellSeq n) := fun n ↦ by
    have hcont : Continuous fun y : EuclideanSpace ℝ (Fin 2) ↦
        (‖y‖ ^ 2 - 1) ^ 2 + (1 / ((n : ℝ) + 1)) * min 1 ‖y‖ :=
      (((continuous_norm.pow 2).sub continuous_const).pow 2).add
        (continuous_const.mul (continuous_const.min continuous_norm))
    exact (EReal.continuous_coe_iff.mpr hcont).lowerSemicontinuous
  have hfInf_prop : IsFiniteProper doubleWellLim := ⟨0, EReal.coe_ne_bot _, EReal.coe_ne_top _⟩
  have hfInf_bdd : IsRealBoundedBelow doubleWellLim :=
    ⟨0, fun y ↦ by
      dsimp [doubleWellLim]
      rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
      exact sq_nonneg _⟩
  have hfInf_lsc : LowerSemicontinuous doubleWellLim := by
    have hcont : Continuous fun y : EuclideanSpace ℝ (Fin 2) ↦ (‖y‖ ^ 2 - 1) ^ 2 :=
      ((continuous_norm.pow 2).sub continuous_const).pow 2
    exact (EReal.continuous_coe_iff.mpr hcont).lowerSemicontinuous
  have hunif : TendstoUniformly
      (fun (n : ℕ) (y : EuclideanSpace ℝ (Fin 2)) ↦
        (‖y‖ ^ 2 - 1) ^ 2 + (1 / ((n : ℝ) + 1)) * min 1 ‖y‖)
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ (‖y‖ ^ 2 - 1) ^ 2) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    refine eventually_atTop.mpr ⟨N, fun n hn y ↦ ?_⟩
    rw [Real.dist_eq]
    have hsub : (‖y‖ ^ 2 - 1) ^ 2 - ((‖y‖ ^ 2 - 1) ^ 2 + (1 / ((n : ℝ) + 1)) * min 1 ‖y‖) =
        -((1 / ((n : ℝ) + 1)) * min 1 ‖y‖) := by ring
    rw [hsub, abs_neg, abs_of_nonneg (by positivity)]
    have hmin_le : min (1 : ℝ) ‖y‖ ≤ 1 := min_le_left _ _
    have hinv_le : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
    calc
      (1 / ((n : ℝ) + 1)) * min 1 ‖y‖ ≤ (1 / ((n : ℝ) + 1)) * 1 := by gcongr
      _ = 1 / ((n : ℝ) + 1) := mul_one _
      _ ≤ 1 / ((N : ℝ) + 1) := hinv_le
      _ < δ := hN
  obtain ⟨h1, h2⟩ := convergesCond_of_tendstoUniformly hunif
  exact exists_fderiv_lt_tendsto_strongMin
    (fun x hx ↦ (differentiableAt_id (𝕜 := ℝ)).norm ℝ hx)
    hf_prop hf_bdd hf_lsc hfInf_prop hfInf_bdd hfInf_lsc h1 h2 hε

end IntendedDomainWitness

end Papers.arxiv_2310_19749

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jialin Hong, Baohui Hou, Liying Sun,
   Xiaojing Zhang, "Novel structure-preserving schemes for stochastic
   Klein--Gordon--Schr\"odinger equations with additive noise", arXiv:2305.05117,
   https://arxiv.org/abs/2305.05117. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05117.ContinuousProperties
public import Mathlib.Data.Matrix.Basic

import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Probability.Process.TimeMeasure

/-!
# Infinite-Dimensional Symplecticity and Multi-Symplecticity of Stochastic KGS

Formalization of Section 2.3–2.4 (Lemmas 2.3 and 2.4) of Jialin Hong, Baohui Hou, Liying Sun,
and Xiaojing Zhang, *"Novel structure-preserving schemes for stochastic Klein--Gordon--Schrödinger
equations with additive noise"* (`arXiv:2305.05117v1`, lines 273–362):

1. Infinite-dimensional stochastic Hamiltonian formulation and symplecticity (Lemma 2.3:
   `idshsH`, `idshsH0`, `idshsH1`, `idshsH2`, `IsStochKGSVariationalTan`, `symplecticFormBar`,
   `symplectic_conservation_cont`).
2. Stochastic multi-symplectic formulation and local conservation law (Lemma 2.4: `msK`, `msL`,
   `msS`, `msS0`, `msS1`, `msS2`, `IsMultiSymplecticSol`, `multiSymplectic_iff_skgs`,
   `multi_symplectic_conservation_cont`).
3. Non-vacuity domain witnesses (`exists_deterministic_kgs_and_symplectic_witness`,
   `exists_stochastic_multiWiener_charge_evolution_witness`).

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2305_05117

open MeasureTheory ProbabilityTheory Filter Set Finset intervalIntegral
open TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

private lemma ioc_subset_uIcc_self (a b : ℝ) : Set.Ioc a b ⊆ Set.uIcc a b :=
  fun _ hx ↦ ⟨(min_le_left a b).trans hx.1.le, hx.2.trans (le_max_right a b)⟩
private lemma ioc_subset_uIcc_swap (a b : ℝ) : Set.Ioc b a ⊆ Set.uIcc a b :=
  fun _ hx ↦ ⟨(min_le_right a b).trans hx.1.le, hx.2.trans (le_max_left a b)⟩
private lemma continuousOn_of_hasDerivAt {a b : ℝ} {f f' : ℝ → ℝ}
    (h : ∀ x ∈ Set.uIcc a b, HasDerivAt f (f' x) x) : ContinuousOn f (Set.uIcc a b) :=
  fun x hx ↦ (h x hx).continuousAt.continuousWithinAt

private lemma isMultiItoProcess_congr_eq {ι : Type*} [Fintype ι] {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hW : ∀ j : ι, IsFilteredPreBrownianReal ℱ (W j) P}
    {X X' : ℝ≥0 → Ω → ℝ} {X₀ X₀' : Ω → ℝ} {a a' : ℝ≥0 → Ω → ℝ} {b b' : ι → ℝ≥0 → Ω → ℝ}
    (hX : X = X') (hX₀ : X₀ = X₀') (ha : a = a') (hb : b = b') :
    IsMultiItoProcess ℱ W P hW X X₀ a b = IsMultiItoProcess ℱ W P hW X' X₀' a' b' := by
  subst hX hX₀ ha hb; rfl

private lemma isMultiItoProcess_const_mul {ι : Type*} [Fintype ι] {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hW : ∀ j : ι, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {X : ℝ≥0 → Ω → ℝ} {X₀ : Ω → ℝ} {a : ℝ≥0 → Ω → ℝ} {b : ι → ℝ≥0 → Ω → ℝ}
    (hX : IsMultiItoProcess ℱ W P hW X X₀ a b) (c : ℝ) :
    IsMultiItoProcess ℱ W P hW (fun t ω ↦ c * X t ω) (fun ω ↦ c * X₀ ω)
      (fun t ω ↦ c * a t ω) (fun j t ω ↦ c * b j t ω) := by
  rw [isMultiItoProcess_iff]
  refine ⟨hX.stronglyMeasurable_init.const_mul c, hX.memLp_init.const_mul c,
    hX.isStronglyPredictable_X.const_mul c,
    hX.ae_continuous_X.mono fun ω hω ↦ continuous_const.mul hω,
    fun t ↦ (hX.memLp_X t).const_mul c, hX.brownianIntegrable_drift.const_mul c,
    fun j ↦ (hX.brownianIntegrable_diff j).const_mul c, fun t ↦ ?_⟩
  have hito : ∀ᵐ ω ∂P, ∀ j : ι,
      (hW j).itoIntegral (fun s ω' ↦ c * b j s ω') t ω = c * (hW j).itoIntegral (b j) t ω :=
    ae_all_iff.mpr fun j ↦
      ((hW j).itoIntegral_const_mul_indist (hW_cont j)
        (hX.brownianIntegrable_diff j) c).ae_eq_eval t
  filter_upwards [hX.ae_eq t, hito] with ω hx hito_ω
  rw [hx, MeasureTheory.integral_const_mul]; simp_rw [hito_ω, ← Finset.mul_sum]; ring

/-! ### 5. Infinite-Dimensional Stochastic Hamiltonian System and Symplecticity (Lemma 2.3) -/

section InfiniteDimHamiltonian
/-- Infinite-dimensional drift Hamiltonian
$\mathbb{H}(p, q, u, v) = \frac{1}{2}\langle u, |\varphi|^2\rangle -
\frac{1}{4}(\|u\|^2 + 4\|v\|^2 + \|u\|_1^2 + 2\|p\|_1^2 + 2\|q\|_1^2)$. -/
@[expose] def idshsH (a b : ℝ) (p q p_x q_x u u_x v : ℝ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * realL2Inner a b u (fun x ↦ p x ^ 2 + q x ^ 2) -
    (1 / 4 : ℝ) * (realL2NormSq a b u + 4 * realL2NormSq a b v +
      realH01NormSq a b u_x + 2 * realH01NormSq a b p_x + 2 * realH01NormSq a b q_x)
/-- Diffusion Hamiltonian $\mathbb{H}_0(p, q, u, v) = -C_1 \int_a^b p\,dx$. -/
@[expose] def idshsH0 (a b C₁ : ℝ) (p : ℝ → ℝ) : ℝ := -C₁ * ∫ x in a..b, p x
/-- Diffusion Hamiltonian $\mathbb{H}_1(p, q, u, v) = -C_1 \int_a^b q\,dx$. -/
@[expose] def idshsH1 (a b C₁ : ℝ) (q : ℝ → ℝ) : ℝ := -C₁ * ∫ x in a..b, q x
/-- Diffusion Hamiltonian $\mathbb{H}_2(p, q, u, v) = \frac{C_2}{2} \int_a^b u\,dx$. -/
@[expose] def idshsH2 (a b C₂ : ℝ) (u : ℝ → ℝ) : ℝ := (C₂ / 2) * ∫ x in a..b, u x
/-- Identity $\mathbb{H}(p, q, u, v) = \frac{1}{4}\mathbf{H}(\varphi, u, v)$. -/
theorem idshsH_eq_quarter_contEnergy {a b : ℝ} {p q p_x q_x u u_x v : ℝ → ℝ}
    (hpx : IntervalIntegrable (fun x ↦ p_x x ^ 2) MeasureTheory.volume a b)
    (hqx : IntervalIntegrable (fun x ↦ q_x x ^ 2) MeasureTheory.volume a b) :
    idshsH a b p q p_x q_x u u_x v =
      (1 / 4 : ℝ) * contEnergy a b (fun x ↦ ⟨p x, q x⟩) (fun x ↦ ⟨p_x x, q_x x⟩) u u_x v := by
  rw [contEnergy_real_form hpx hqx]; simp only [idshsH]; ring
/-- Variational derivative $\frac{\delta \mathbb{H}}{\delta p} = p_{xx} + u p$. -/
@[expose] def varDerivH_p (p_xx u p : ℝ → ℝ) (x : ℝ) : ℝ := p_xx x + u x * p x
/-- Variational derivative $\frac{\delta \mathbb{H}}{\delta q} = q_{xx} + u q$. -/
@[expose] def varDerivH_q (q_xx u q : ℝ → ℝ) (x : ℝ) : ℝ := q_xx x + u x * q x
/-- Variational derivative $\frac{\delta \mathbb{H}}{\delta u} =
\frac{1}{2}(p^2 + q^2 - u + u_{xx})$. -/
@[expose] def varDerivH_u (p q u u_xx : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (p x ^ 2 + q x ^ 2 - u x + u_xx x)
/-- Variational derivative $\frac{\delta \mathbb{H}}{\delta v} = -2 v$. -/
@[expose] def varDerivH_v (v : ℝ → ℝ) (x : ℝ) : ℝ := -2 * v x
/-- Variational derivative $\frac{\delta \mathbb{H}_0}{\delta p} = -C_1$. -/
@[expose] def varDerivH0_p (C₁ : ℝ) (_x : ℝ) : ℝ := -C₁
/-- Variational derivative $\frac{\delta \mathbb{H}_1}{\delta q} = -C_1$. -/
@[expose] def varDerivH1_q (C₁ : ℝ) (_x : ℝ) : ℝ := -C₁
/-- Variational derivative $\frac{\delta \mathbb{H}_2}{\delta u} = \frac{C_2}{2}$. -/
@[expose] def varDerivH2_u (C₂ : ℝ) (_x : ℝ) : ℝ := C₂ / 2
/-- Exact coefficient match between the infinite-dimensional stochastic Hamiltonian system
\eqref{idshs} and the real stochastic KGS system \eqref{SKGS}. -/
theorem idshs_eq_skgs (C₁ C₂ : ℝ) (η₁ η₂ p q p_xx q_xx u v u_xx : ℝ → ℝ) (x : ℝ) :
    -varDerivH_q q_xx u q x = -(q_xx x + u x * q x) ∧ -varDerivH1_q C₁ x * η₁ x = C₁ * η₁ x ∧
    -varDerivH_v v x = 2 * v x ∧ varDerivH_p p_xx u p x = p_xx x + u x * p x ∧
    varDerivH0_p C₁ x * η₁ x = -C₁ * η₁ x ∧
    varDerivH_u p q u u_xx x = (1 / 2 : ℝ) * (u_xx x - u x + p x ^ 2 + q x ^ 2) ∧
    varDerivH2_u C₂ x * η₂ x = (1 / 2 : ℝ) * C₂ * η₂ x := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [varDerivH_p, varDerivH_q, varDerivH_u, varDerivH_v, varDerivH0_p, varDerivH1_q,
      varDerivH2_u] <;> ring
/-- First-variation tangent PDE along a trajectory $(p, q, u, v)$ with respect to initial data,
where variations of the additive noise terms vanish. -/
@[expose] def IsStochKGSVariationalTan (a b : ℝ) (p q u : ℝ → ℝ → ℝ)
    (δp δq δu δv δp_x δp_xx δq_x δq_xx δu_x δu_xx : ℝ → ℝ → ℝ) : Prop :=
  (∀ t : ℝ, ∀ x ∈ Set.uIcc a b,
    HasDerivAt (fun s ↦ δq s x) (δp_xx t x + u t x * δp t x + p t x * δu t x) t ∧
    HasDerivAt (fun s ↦ δp s x) (-(δq_xx t x + u t x * δq t x + q t x * δu t x)) t ∧
    HasDerivAt (fun s ↦ δv s x)
      ((1 / 2 : ℝ) * (δu_xx t x - δu t x + 2 * p t x * δp t x + 2 * q t x * δq t x)) t ∧
    HasDerivAt (fun s ↦ δu s x) (2 * δv t x) t) ∧
  (∀ t : ℝ, ∀ x ∈ Set.uIcc a b,
    HasDerivAt (δp t) (δp_x t x) x ∧ HasDerivAt (δp_x t) (δp_xx t x) x ∧
    HasDerivAt (δq t) (δq_x t x) x ∧ HasDerivAt (δq_x t) (δq_xx t x) x ∧
    HasDerivAt (δu t) (δu_x t x) x ∧ HasDerivAt (δu_x t) (δu_xx t x) x) ∧
  (∀ t : ℝ, IntervalIntegrable (δp_x t) MeasureTheory.volume a b ∧
    IntervalIntegrable (δp_xx t) MeasureTheory.volume a b ∧
    IntervalIntegrable (δq_x t) MeasureTheory.volume a b ∧
    IntervalIntegrable (δq_xx t) MeasureTheory.volume a b ∧
    IntervalIntegrable (δu_x t) MeasureTheory.volume a b ∧
    IntervalIntegrable (δu_xx t) MeasureTheory.volume a b) ∧
  (∀ t : ℝ, δp t a = 0 ∧ δp t b = 0 ∧ δq t a = 0 ∧ δq t b = 0 ∧ δu t a = 0 ∧ δu t b = 0)
/-- Spatially integrated symplectic two-form
$\bar{\omega}(\xi_1, \xi_2) = \int_a^b \bigl((\delta q_1\,\delta p_2 - \delta q_2\,\delta p_1) +
(\delta v_1\,\delta u_2 - \delta v_2\,\delta u_1)\bigr)\,dx$. -/
@[expose] def symplecticFormBar (a b : ℝ) (δp₁ δq₁ δu₁ δv₁ δp₂ δq₂ δu₂ δv₂ : ℝ → ℝ) : ℝ :=
  ∫ x in a..b, ((δq₁ x * δp₂ x - δq₂ x * δp₁ x) + (δv₁ x * δu₂ x - δv₂ x * δu₁ x))
/-- Definitional unfolding of `symplecticFormBar`. -/
theorem symplecticFormBar_def (a b : ℝ) (δp₁ δq₁ δu₁ δv₁ δp₂ δq₂ δu₂ δv₂ : ℝ → ℝ) :
    symplecticFormBar a b δp₁ δq₁ δu₁ δv₁ δp₂ δq₂ δu₂ δv₂ =
      ∫ x in a..b, ((δq₁ x * δp₂ x - δq₂ x * δp₁ x) + (δv₁ x * δu₂ x - δv₂ x * δu₁ x)) := rfl

private lemma hasDerivAt_setIntegral_Ioc {a b : ℝ} {S : Set ℝ} {F F' : ℝ → ℝ → ℝ}
    {s₀ ε C : ℝ} (hε : 0 < ε) (hsub : S ⊆ Set.uIcc a b) (hS : MeasurableSet S)
    (hmeasF : ∀ t ∈ Metric.ball s₀ ε,
      AEStronglyMeasurable (F t) (MeasureTheory.volume.restrict (Set.uIcc a b)))
    (hintF0 : Integrable (F s₀) (MeasureTheory.volume.restrict (Set.uIcc a b)))
    (hmeasF' : AEStronglyMeasurable (F' s₀) (MeasureTheory.volume.restrict (Set.uIcc a b)))
    (hbound : ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.uIcc a b)),
      ∀ t ∈ Metric.ball s₀ ε, ‖F' t x‖ ≤ C)
    (hderiv : ∀ t, ∀ x ∈ Set.uIcc a b, HasDerivAt (fun r ↦ F r x) (F' t x) t) :
    HasDerivAt (fun r ↦ ∫ x in S, F r x) (∫ x in S, F' s₀ x) s₀ := by
  have hfin : MeasureTheory.volume S < ⊤ := lt_of_le_of_lt (measure_mono hsub) measure_Icc_lt_top
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s₀ hε)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds s₀ hε) fun r hr ↦
      (hmeasF r hr).mono_measure (Measure.restrict_mono hsub le_rfl))
    (hintF0.mono_measure (Measure.restrict_mono hsub le_rfl))
    (hmeasF'.mono_measure (Measure.restrict_mono hsub le_rfl))
    ?_ (integrableOn_const (C := C) (hs := hfin.ne)) ?_).2
  · filter_upwards [ae_restrict_mem hS, ae_mono (Measure.restrict_mono hsub le_rfl) hbound] with
      x _ hb r hr; exact hb r hr
  · filter_upwards [ae_restrict_mem hS] with x hx r _; exact hderiv r x (hsub hx)

/-- **Lemma 2.3 (Infinite-dimensional stochastic symplectic conservation law)**:
for any two first-variation tangent solutions $\xi_1, \xi_2$ along a trajectory of \eqref{KGS},
the spatially integrated symplectic two-form is conserved in time:
$\bar{\omega}(t)(\xi_1, \xi_2) = \bar{\omega}(0)(\xi_1, \xi_2)$.

*Note on source notation*: line 302 of `SKGSAdd.tex` writes $\mathrm{d}\mu_0 \wedge \mathrm{d}u_0$
for $\mathrm{d}v(0) \wedge \mathrm{d}u(0)$ where $v(0) = \frac{1}{2}\mu_0$ (line 179). -/
theorem symplectic_conservation_cont {a b : ℝ} {p q u : ℝ → ℝ → ℝ}
    {δp₁ δq₁ δu₁ δv₁ δp₁_x δp₁_xx δq₁_x δq₁_xx δu₁_x δu₁_xx : ℝ → ℝ → ℝ}
    {δp₂ δq₂ δu₂ δv₂ δp₂_x δp₂_xx δq₂_x δq₂_xx δu₂_x δu₂_xx : ℝ → ℝ → ℝ}
    (htan₁ : IsStochKGSVariationalTan a b p q u
      δp₁ δq₁ δu₁ δv₁ δp₁_x δp₁_xx δq₁_x δq₁_xx δu₁_x δu₁_xx)
    (htan₂ : IsStochKGSVariationalTan a b p q u
      δp₂ δq₂ δu₂ δv₂ δp₂_x δp₂_xx δq₂_x δq₂_xx δu₂_x δu₂_xx)
    (hdom : ∀ t₀ : ℝ, ∃ (ε : ℝ) (C : ℝ), 0 < ε ∧ (∀ t ∈ Metric.ball t₀ ε,
        AEStronglyMeasurable (fun x ↦ (δq₁ t x * δp₂ t x - δq₂ t x * δp₁ t x) +
          (δv₁ t x * δu₂ t x - δv₂ t x * δu₁ t x))
          (MeasureTheory.volume.restrict (Set.uIcc a b))) ∧
      Integrable (fun x ↦ (δq₁ t₀ x * δp₂ t₀ x - δq₂ t₀ x * δp₁ t₀ x) +
        (δv₁ t₀ x * δu₂ t₀ x - δv₂ t₀ x * δu₁ t₀ x))
        (MeasureTheory.volume.restrict (Set.uIcc a b)) ∧
      AEStronglyMeasurable (fun x ↦ (δp₁_xx t₀ x * δp₂ t₀ x - δp₂_xx t₀ x * δp₁ t₀ x) +
        (δq₂ t₀ x * δq₁_xx t₀ x - δq₁ t₀ x * δq₂_xx t₀ x) +
        (1 / 2 : ℝ) * (δu₁_xx t₀ x * δu₂ t₀ x - δu₂_xx t₀ x * δu₁ t₀ x))
        (MeasureTheory.volume.restrict (Set.uIcc a b)) ∧
      ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.uIcc a b)), ∀ t ∈ Metric.ball t₀ ε,
        ‖(δp₁_xx t x * δp₂ t x - δp₂_xx t x * δp₁ t x) +
          (δq₂ t x * δq₁_xx t x - δq₁ t x * δq₂_xx t x) +
          (1 / 2 : ℝ) * (δu₁_xx t x * δu₂ t x - δu₂_xx t x * δu₁ t x)‖ ≤ C)
    (t : ℝ) :
    symplecticFormBar a b (δp₁ t) (δq₁ t) (δu₁ t) (δv₁ t) (δp₂ t) (δq₂ t) (δu₂ t) (δv₂ t) =
      symplecticFormBar a b (δp₁ 0) (δq₁ 0) (δu₁ 0) (δv₁ 0) (δp₂ 0) (δq₂ 0) (δu₂ 0) (δv₂ 0) := by
  let F (s x : ℝ) :=
    (δq₁ s x * δp₂ s x - δq₂ s x * δp₁ s x) + (δv₁ s x * δu₂ s x - δv₂ s x * δu₁ s x)
  let F' (s x : ℝ) := (δp₁_xx s x * δp₂ s x - δp₂_xx s x * δp₁ s x) +
      (δq₂ s x * δq₁_xx s x - δq₁ s x * δq₂_xx s x) +
      (1 / 2 : ℝ) * (δu₁_xx s x * δu₂ s x - δu₂_xx s x * δu₁ s x)
  have hF_deriv : ∀ s : ℝ, ∀ x ∈ Set.uIcc a b, HasDerivAt (fun r ↦ F r x) (F' s x) s := by
    intro s x hx; obtain ⟨h1q, h1p, h1v, h1u⟩ := htan₁.1 s x hx
    obtain ⟨h2q, h2p, h2v, h2u⟩ := htan₂.1 s x hx
    convert ((h1q.mul h2p).sub (h2q.mul h1p)).add ((h1v.mul h2u).sub (h2v.mul h1u)) using 1
    simp only [F']; ring
  have hF'_int_zero : ∀ s : ℝ, (∫ x in a..b, F' s x) = 0 := fun s ↦ by
    obtain ⟨hi1px, hi1pxx, hi1qx, hi1qxx, hi1ux, hi1uxx⟩ := htan₁.2.2.1 s
    obtain ⟨hi2px, hi2pxx, hi2qx, hi2qxx, hi2ux, hi2uxx⟩ := htan₂.2.2.1 s
    obtain ⟨hb1pa, hb1pb, hb1qa, hb1qb, hb1ua, hb1ub⟩ := htan₁.2.2.2 s
    obtain ⟨hb2pa, hb2pb, hb2qa, hb2qb, hb2ua, hb2ub⟩ := htan₂.2.2.2 s
    have c1p := continuousOn_of_hasDerivAt fun x hx ↦ (htan₁.2.1 s x hx).1
    have c2p := continuousOn_of_hasDerivAt fun x hx ↦ (htan₂.2.1 s x hx).1
    have c1q := continuousOn_of_hasDerivAt fun x hx ↦ (htan₁.2.1 s x hx).2.2.1
    have c2q := continuousOn_of_hasDerivAt fun x hx ↦ (htan₂.2.1 s x hx).2.2.1
    have c1u := continuousOn_of_hasDerivAt fun x hx ↦ (htan₁.2.1 s x hx).2.2.2.2.1
    have c2u := continuousOn_of_hasDerivAt fun x hx ↦ (htan₂.2.1 s x hx).2.2.2.2.1
    have j1a : IntervalIntegrable (fun x ↦ δp₁_xx s x * δp₂ s x) MeasureTheory.volume a b := by
      simpa only [mul_comm] using hi1pxx.continuousOn_mul c2p
    have j1b : IntervalIntegrable (fun x ↦ δp₂_xx s x * δp₁ s x) MeasureTheory.volume a b := by
      simpa only [mul_comm] using hi2pxx.continuousOn_mul c1p
    have j2a := hi1qxx.continuousOn_mul c2q; have j2b := hi2qxx.continuousOn_mul c1q
    have j3a : IntervalIntegrable (fun x ↦ δu₁_xx s x * δu₂ s x) MeasureTheory.volume a b := by
      simpa only [mul_comm] using hi1uxx.continuousOn_mul c2u
    have j3b : IntervalIntegrable (fun x ↦ δu₂_xx s x * δu₁ s x) MeasureTheory.volume a b := by
      simpa only [mul_comm] using hi2uxx.continuousOn_mul c1u
    have sp := realL2Inner_second_deriv_symm
      (fun x hx ↦ (htan₁.2.1 s x hx).1) (fun x hx ↦ (htan₁.2.1 s x hx).2.1)
      (fun x hx ↦ (htan₂.2.1 s x hx).1) (fun x hx ↦ (htan₂.2.1 s x hx).2.1)
      hi1px hi1pxx hi2px hi2pxx hb1pa hb1pb hb2pa hb2pb
    have sq := realL2Inner_second_deriv_symm
      (fun x hx ↦ (htan₁.2.1 s x hx).2.2.1) (fun x hx ↦ (htan₁.2.1 s x hx).2.2.2.1)
      (fun x hx ↦ (htan₂.2.1 s x hx).2.2.1) (fun x hx ↦ (htan₂.2.1 s x hx).2.2.2.1)
      hi1qx hi1qxx hi2qx hi2qxx hb1qa hb1qb hb2qa hb2qb
    have su := realL2Inner_second_deriv_symm
      (fun x hx ↦ (htan₁.2.1 s x hx).2.2.2.2.1) (fun x hx ↦ (htan₁.2.1 s x hx).2.2.2.2.2)
      (fun x hx ↦ (htan₂.2.1 s x hx).2.2.2.2.1) (fun x hx ↦ (htan₂.2.1 s x hx).2.2.2.2.2)
      hi1ux hi1uxx hi2ux hi2uxx hb1ua hb1ub hb2ua hb2ub
    simp only [F']
    rw [intervalIntegral.integral_add ((j1a.sub j1b).add (j2a.sub j2b))
        ((j3a.sub j3b).const_mul (1 / 2 : ℝ)),
      intervalIntegral.integral_add (j1a.sub j1b) (j2a.sub j2b),
      intervalIntegral.integral_sub j1a j1b, intervalIntegral.integral_sub j2a j2b,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_sub j3a j3b,
      ← realL2Inner_def, ← realL2Inner_def, ← realL2Inner_def, ← realL2Inner_def,
      ← realL2Inner_def, ← realL2Inner_def, realL2Inner_comm a b (δq₂ s) (δq₁_xx s),
      realL2Inner_comm a b (δq₁ s) (δq₂_xx s), ← sp, ← sq, ← su,
      realL2Inner_comm a b (δp₂_xx s) (δp₁ s), realL2Inner_comm a b (δq₂_xx s) (δq₁ s),
      realL2Inner_comm a b (δu₂_xx s) (δu₁ s)]; ring
  have hderiv_zero : ∀ s : ℝ, HasDerivAt (fun r ↦ ∫ x in a..b, F r x) 0 s := fun s₀ ↦ by
    obtain ⟨ε, C, hε, hmeasF, hintF0, hmeasF', hbound⟩ := hdom s₀
    have hsub_d := (hasDerivAt_setIntegral_Ioc hε (ioc_subset_uIcc_self a b) measurableSet_Ioc
        hmeasF hintF0 hmeasF' hbound hF_deriv).sub
      (hasDerivAt_setIntegral_Ioc hε (ioc_subset_uIcc_swap a b) measurableSet_Ioc
        hmeasF hintF0 hmeasF' hbound hF_deriv)
    change HasDerivAt (fun r ↦ ∫ x in a..b, F r x) (∫ x in a..b, F' s₀ x) s₀ at hsub_d
    rwa [hF'_int_zero s₀] at hsub_d
  exact is_const_of_deriv_eq_zero
    (fun s ↦ (hderiv_zero s).differentiableAt) (fun s ↦ (hderiv_zero s).deriv) t 0
end InfiniteDimHamiltonian

/-! ### 6. Stochastic Multi-Symplectic Formulation and Conservation Law (Lemma 2.4) -/

section MultiSymplectic
/-- Skew-symmetric $7 \times 7$ temporal structure matrix $K$ of \eqref{multi-symplectic}. -/
@[expose] def msK : Matrix (Fin 7) (Fin 7) ℝ :=
  Matrix.of fun i j ↦ match i.val, j.val with
    | 0, 1 => -1 | 1, 0 => 1 | 4, 5 => -(1 / 2 : ℝ) | 5, 4 => (1 / 2 : ℝ) | _, _ => 0
/-- Skew-symmetric $7 \times 7$ spatial structure matrix $L$ of \eqref{multi-symplectic}. -/
@[expose] def msL : Matrix (Fin 7) (Fin 7) ℝ :=
  Matrix.of fun i j ↦ match i.val, j.val with
    | 0, 2 => 1 | 2, 0 => -1 | 1, 3 => 1 | 3, 1 => -1
    | 4, 6 => (1 / 2 : ℝ) | 6, 4 => -(1 / 2 : ℝ) | _, _ => 0
/-- Skew-symmetry $K^\top = -K$. -/
theorem msK_transpose : msK.transpose = -msK := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [msK, Matrix.transpose_apply]
/-- Skew-symmetry $(-K)^\top = -(-K)$ of the negated temporal structure matrix. -/
theorem neg_msK_transpose : (-msK).transpose = -(-msK) := by
  rw [Matrix.transpose_neg, msK_transpose]
/-- Skew-symmetry $L^\top = -L$. -/
theorem msL_transpose : msL.transpose = -msL := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [msL, Matrix.transpose_apply]
/-- Skew-symmetry $(-L)^\top = -(-L)$ of the negated spatial structure matrix. -/
theorem neg_msL_transpose : (-msL).transpose = -(-msL) := by
  rw [Matrix.transpose_neg, msL_transpose]
/-- Multi-symplectic drift potential
$S(\mathbf{z}) = -\frac{1}{2} u (p^2 + q^2) - \frac{1}{2}(f^2 + g^2) +
\frac{1}{4}(u^2 + r^2 - w^2)$ for $\mathbf{z} = (p, q, f, g, u, r, w)^\top$. -/
@[expose] def msS (z : Fin 7 → ℝ) : ℝ :=
  -(1 / 2 : ℝ) * z 4 * (z 0 ^ 2 + z 1 ^ 2) - (1 / 2 : ℝ) * (z 2 ^ 2 + z 3 ^ 2) +
    (1 / 4 : ℝ) * (z 4 ^ 2 + z 5 ^ 2 - z 6 ^ 2)
/-- Multi-symplectic diffusion potential $S_0(\mathbf{z}) = C_1 p$. -/
@[expose] def msS0 (C₁ : ℝ) (z : Fin 7 → ℝ) : ℝ := C₁ * z 0
/-- Multi-symplectic diffusion potential $S_1(\mathbf{z}) = C_1 q$. -/
@[expose] def msS1 (C₁ : ℝ) (z : Fin 7 → ℝ) : ℝ := C₁ * z 1
/-- Multi-symplectic diffusion potential $S_2(\mathbf{z}) = -\frac{1}{2} C_2 u$. -/
@[expose] def msS2 (C₂ : ℝ) (z : Fin 7 → ℝ) : ℝ := -(1 / 2 : ℝ) * C₂ * z 4
/-- Gradient $\nabla S(\mathbf{z}) = (-u p, -u q, -f, -g, -\frac{1}{2}(p^2+q^2)+\frac{1}{2}u,
\frac{1}{2}r, -\frac{1}{2}w)^\top$. -/
@[expose] def msGradS (z : Fin 7 → ℝ) : Fin 7 → ℝ
  | 0 => -z 4 * z 0 | 1 => -z 4 * z 1 | 2 => -z 2 | 3 => -z 3
  | 4 => -(1 / 2 : ℝ) * (z 0 ^ 2 + z 1 ^ 2) + (1 / 2 : ℝ) * z 4
  | 5 => (1 / 2 : ℝ) * z 5 | 6 => -(1 / 2 : ℝ) * z 6
/-- Gradient $\nabla S_0(\mathbf{z}) = (C_1, 0, 0, 0, 0, 0, 0)^\top$. -/
@[expose] def msGradS0 (C₁ : ℝ) : Fin 7 → ℝ | 0 => C₁ | _ => 0
/-- Gradient $\nabla S_1(\mathbf{z}) = (0, C_1, 0, 0, 0, 0, 0)^\top$. -/
@[expose] def msGradS1 (C₁ : ℝ) : Fin 7 → ℝ | 1 => C₁ | _ => 0
/-- Gradient $\nabla S_2(\mathbf{z}) = (0, 0, 0, 0, -\frac{1}{2} C_2, 0, 0)^\top$. -/
@[expose] def msGradS2 (C₂ : ℝ) : Fin 7 → ℝ | 4 => -(1 / 2 : ℝ) * C₂ | _ => 0
/-- Directional derivative verification that `msGradS z` is the Euclidean gradient of `msS` at
`z`: $\left.\frac{d}{d\varepsilon}\right|_{\varepsilon=0} S(\mathbf{z} + \varepsilon \zeta) =
\langle \nabla S(\mathbf{z}), \zeta\rangle$. -/
theorem hasDerivAt_msS_line (z ζ : Fin 7 → ℝ) :
    HasDerivAt (fun ε : ℝ ↦ msS (z + ε • ζ)) (∑ i : Fin 7, msGradS z i * ζ i) 0 := by
  let c₂ := -(1 / 2 : ℝ) * (ζ 4 * (2 * z 0 * ζ 0 + 2 * z 1 * ζ 1) +
    z 4 * (ζ 0 ^ 2 + ζ 1 ^ 2) + ζ 2 ^ 2 + ζ 3 ^ 2) + (1 / 4 : ℝ) * (ζ 4 ^ 2 + ζ 5 ^ 2 - ζ 6 ^ 2)
  let c₃ := -(1 / 2 : ℝ) * ζ 4 * (ζ 0 ^ 2 + ζ 1 ^ 2)
  have hpoly : (fun ε : ℝ ↦ msS (z + ε • ζ)) = fun ε : ℝ ↦
      msS z + ε * (∑ i : Fin 7, msGradS z i * ζ i) + ε ^ 2 * c₂ + ε ^ 3 * c₃ := by
    ext ε; simp only [c₂, c₃, msS, Fin.sum_univ_seven, msGradS, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]; ring
  rw [hpoly]
  convert ((((hasDerivAt_id (0 : ℝ)).mul_const (∑ i : Fin 7, msGradS z i * ζ i)).const_add
    (msS z)).add ((hasDerivAt_pow 2 (0 : ℝ)).mul_const c₂)).add
    ((hasDerivAt_pow 3 (0 : ℝ)).mul_const c₃) using 1
  · ext ε; simp
  · simp
/-- Symmetric $7 \times 7$ Hessian matrix $\mathrm{Hess}\,S(\mathbf{z})$ of `msS` at `z`. -/
@[expose] def msHessS (z : Fin 7 → ℝ) : Matrix (Fin 7) (Fin 7) ℝ :=
  Matrix.of fun i j ↦ match i.val, j.val with
    | 0, 0 => -z 4 | 0, 4 => -z 0 | 4, 0 => -z 0
    | 1, 1 => -z 4 | 1, 4 => -z 1 | 4, 1 => -z 1 | 2, 2 => -1 | 3, 3 => -1
    | 4, 4 => (1 / 2 : ℝ) | 5, 5 => (1 / 2 : ℝ) | 6, 6 => -(1 / 2 : ℝ) | _, _ => 0
/-- Symmetry of the Hessian matrix $\mathrm{Hess}\,S(\mathbf{z})$. -/
theorem msHessS_isSymm (z : Fin 7 → ℝ) : (msHessS z).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [msHessS, Matrix.transpose_apply]
/-- State vector $\mathbf{z} = (p, q, f, g, u, r, w)^\top : \mathrm{Fin}\,7 \to \mathbb{R}$. -/
@[expose] def msStateVec (p q f g u r w : ℝ) : Fin 7 → ℝ
  | 0 => p | 1 => q | 2 => f | 3 => g | 4 => u | 5 => r | 6 => w
/-- Diffusion coefficient vector on `Fin 3` for row $i \in \mathrm{Fin}\,7$ of
\eqref{multi-symplectic}. -/
@[expose] def msRowDiff {Ω : Type*} (C₁ C₂ : ℝ) (η₁ η₂ : ℝ → ℝ) (x : ℝ) (i : Fin 7) :
    Fin 3 → ℝ≥0 → Ω → ℝ
  | 0 => fun _ _ ↦ msGradS0 C₁ i * η₁ x
  | 1 => fun _ _ ↦ msGradS1 C₁ i * η₁ x
  | 2 => fun _ _ ↦ msGradS2 C₂ i * η₂ x
/-- Stochastic multi-symplectic system \eqref{multi-symplectic} on $[a, b]$ with homogeneous
Dirichlet boundary conditions on $(p, q, u)$ and $\eta_1$. -/
@[expose] def IsMultiSymplecticSol {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (B : Fin 3 → ℝ≥0 → Ω → ℝ)
    (P : Measure Ω) (hB : ∀ j : Fin 3, IsFilteredPreBrownianReal ℱ (B j) P)
    (a b C₁ C₂ : ℝ) (η₁ η₂ : ℝ → ℝ) (p q f g u r w p_x q_x f_x g_x u_x r_x w_x : ℝ≥0 → Ω → ℝ → ℝ)
    (p₀ q₀ f₀ g₀ u₀ r₀ w₀ : Ω → ℝ → ℝ) : Prop :=
  (∀ x ∈ Set.uIcc a b, ∀ i : Fin 7,
    let z (t : ℝ≥0) (ω : Ω) : Fin 7 → ℝ :=
      msStateVec (p t ω x) (q t ω x) (f t ω x) (g t ω x) (u t ω x) (r t ω x) (w t ω x)
    let zx (t : ℝ≥0) (ω : Ω) : Fin 7 → ℝ :=
      msStateVec (p_x t ω x) (q_x t ω x) (f_x t ω x) (g_x t ω x)
        (u_x t ω x) (r_x t ω x) (w_x t ω x)
    let z₀ (ω : Ω) : Fin 7 → ℝ :=
      msStateVec (p₀ ω x) (q₀ ω x) (f₀ ω x) (g₀ ω x) (u₀ ω x) (r₀ ω x) (w₀ ω x)
    IsMultiItoProcess ℱ B P hB (fun t ω ↦ (msK.mulVec (z t ω)) i) (fun ω ↦ (msK.mulVec (z₀ ω)) i)
      (fun t ω ↦ msGradS (z t ω) i - (msL.mulVec (zx t ω)) i) (msRowDiff C₁ C₂ η₁ η₂ x i)) ∧
  (∀ t ω, p t ω a = 0 ∧ p t ω b = 0 ∧ q t ω a = 0 ∧ q t ω b = 0 ∧ u t ω a = 0 ∧ u t ω b = 0) ∧
  (η₁ a = 0 ∧ η₁ b = 0)

private lemma msRowDiff_eq {Ω : Type*} (C₁ C₂ : ℝ) (η₁ η₂ : ℝ → ℝ) (x : ℝ) (i : Fin 7) :
    (msRowDiff C₁ C₂ η₁ η₂ x i : Fin 3 → ℝ≥0 → Ω → ℝ) =
      match i.val with
      | 0 => fun j t ω ↦ -skgsDiffQ C₁ η₁ x j t ω
      | 1 => skgsDiffP C₁ η₁ x
      | 4 => fun j t ω ↦ -skgsDiffV C₂ η₂ x j t ω
      | 5 => fun j t ω ↦ (1 / 2 : ℝ) * skgsDiffU j t ω
      | _ => fun _ _ _ ↦ 0 := by
  fin_cases i <;> (ext j _ _; fin_cases j <;>
    simp only [msRowDiff, msGradS0, msGradS1, msGradS2, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      skgsDiffQ_apply_zero, skgsDiffQ_apply_one, skgsDiffQ_apply_two,
      skgsDiffP_apply_zero, skgsDiffP_apply_one, skgsDiffP_apply_two,
      skgsDiffV_apply_zero, skgsDiffV_apply_one, skgsDiffV_apply_two,
      skgsDiffU_apply, mul_zero] <;> ring)

private lemma isMultiItoProcess_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 3 → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hB : ∀ j : Fin 3, IsFilteredPreBrownianReal ℱ (B j) P}
    (hB_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω)) :
    IsMultiItoProcess ℱ B P hB (fun _ _ ↦ (0 : ℝ)) (fun _ ↦ (0 : ℝ))
      (fun _ _ ↦ (0 : ℝ)) (fun _ _ _ ↦ (0 : ℝ)) := by
  rw [isMultiItoProcess_iff]
  have hbi : BrownianIntegrable ℱ P (fun _ _ ↦ (0 : ℝ)) :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 0⟩
  refine ⟨stronglyMeasurable_zero, MemLp.zero,
    StronglyAdapted.isStronglyPredictable_of_continuous
      (fun _ ↦ stronglyMeasurable_zero) (fun _ ↦ continuous_const),
    .of_forall fun _ ↦ continuous_const, fun _ ↦ MemLp.zero, hbi, fun _ ↦ hbi, fun t ↦ ?_⟩
  have h0j (j : Fin 3) : ∀ᵐ ω ∂P, (hB j).itoIntegral (fun _ _ ↦ (0 : ℝ)) t ω = 0 :=
    ((hB j).itoIntegral_zero_indist (hB_cont j)).ae_eq_eval t
  filter_upwards [ae_all_iff.mpr h0j] with ω hω
  have hsum : (∑ j : Fin 3, (hB j).itoIntegral (fun _ _ ↦ (0 : ℝ)) t ω) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ hω j
  simp [hsum]

/-- Exact equivalence between the stochastic multi-symplectic system \eqref{multi-symplectic}
(`IsMultiSymplecticSol`) and the real stochastic KGS system \eqref{SKGS} (`IsStochKGSRealSol`)
under $f = p_x$, $g = q_x$, $r = 2 v$, $w = u_x$, $f_x = p_{xx}$, $g_x = q_{xx}$, $w_x = u_{xx}$,
and initial data $r_0 = 2 v_0$. -/
theorem multiSymplectic_iff_skgs {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 3 → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hB : ∀ j : Fin 3, IsFilteredPreBrownianReal ℱ (B j) P}
    (hB_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω)) (a b C₁ C₂ : ℝ) (η₁ η₂ : ℝ → ℝ)
    (p q p_x q_x p_xx q_xx u v u_x u_xx r_x : ℝ≥0 → Ω → ℝ → ℝ)
    (p₀ q₀ f₀ g₀ u₀ v₀ w₀ : Ω → ℝ → ℝ) :
    IsMultiSymplecticSol ℱ B P hB a b C₁ C₂ η₁ η₂
      p q p_x q_x u (fun t ω x ↦ 2 * v t ω x) u_x
      p_x q_x p_xx q_xx u_x r_x u_xx
      p₀ q₀ f₀ g₀ u₀ (fun ω x ↦ 2 * v₀ ω x) w₀ ↔
    IsStochKGSRealSol ℱ B P hB a b C₁ C₂ η₁ η₂ p q p_xx q_xx u v u_xx p₀ q₀ u₀ v₀ := by
  have htriv := isMultiItoProcess_zero (ℱ := ℱ) (B := B) (P := P) (hB := hB) hB_cont
  have hK_row (i : Fin 7) (p' q' f' g' u' r' w' : ℝ) :
      (msK.mulVec (msStateVec p' q' f' g' u' r' w')) i = match i.val with
        | 0 => -q' | 1 => p' | 4 => -(1 / 2 : ℝ) * r' | 5 => (1 / 2 : ℝ) * u' | _ => 0 := by
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, msK, Matrix.of_apply, msStateVec, Fin.sum_univ_seven]
  have hG_row (i : Fin 7) (p' q' f' g' u' r' w' px' qx' fx' gx' ux' rx' wx' : ℝ) :
      msGradS (msStateVec p' q' f' g' u' r' w') i -
        (msL.mulVec (msStateVec px' qx' fx' gx' ux' rx' wx')) i = match i.val with
        | 0 => -(fx' + u' * p') | 1 => -(gx' + u' * q')
        | 2 => px' - f' | 3 => qx' - g'
        | 4 => -(1 / 2 : ℝ) * (wx' - u' + p' ^ 2 + q' ^ 2)
        | 5 => (1 / 2 : ℝ) * r' | 6 => (1 / 2 : ℝ) * (ux' - w') | _ => 0 := by
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, msL, Matrix.of_apply, msGradS, msStateVec,
        Fin.sum_univ_seven] <;> ring
  simp only [IsMultiSymplecticSol, isStochKGSRealSol_def, Fin.forall_fin_succ, Fin.isValue,
    hK_row, hG_row, msRowDiff_eq, Fin.val_zero, Fin.val_succ]
  refine ⟨fun ⟨hrows, hbc, hη⟩ ↦ ⟨fun x hx ↦ ?_, hbc, hη⟩,
    fun ⟨hpde, hbc, hη⟩ ↦ ⟨fun x hx ↦ ?_, hbc, hη⟩⟩
  · obtain ⟨h0, h1, _, _, h4, h5, _⟩ := hrows x hx; refine ⟨?_, h1, ?_, ?_⟩
    · convert isMultiItoProcess_const_mul hB_cont h0 (-1 : ℝ) using 1 <;> (ext; ring)
    · convert isMultiItoProcess_const_mul hB_cont h4 (-1 : ℝ) using 1 <;> (ext; ring)
    · convert isMultiItoProcess_const_mul hB_cont h5 (2 : ℝ) using 1 <;> (ext; ring)
  · obtain ⟨hq, hp, hv, hu⟩ := hpde x hx
    refine ⟨?_, hp, ?_, ?_, ?_, ?_, ?_, fun i ↦ Fin.elim0 i⟩
    · convert isMultiItoProcess_const_mul hB_cont hq (-1 : ℝ) using 1 <;> (ext; ring)
    · convert htriv using 1; ext; ring
    · convert htriv using 1; ext; ring
    · convert isMultiItoProcess_const_mul hB_cont hv (-1 : ℝ) using 1 <;> (ext; ring)
    · exact isMultiItoProcess_const_mul hB_cont hu (1 / 2 : ℝ)
    · convert htriv using 1; ext; ring

/-- Temporal multi-symplectic two-form $\omega_K(\zeta_1, \zeta_2) =
\langle \zeta_1, K \zeta_2\rangle$. -/
@[expose] def msOmegaK (ζ₁ ζ₂ : Fin 7 → ℝ) : ℝ := ∑ i : Fin 7, ζ₁ i * (msK.mulVec ζ₂ i)
/-- Spatial multi-symplectic two-form $\omega_L(\zeta_1, \zeta_2) =
\langle \zeta_1, L \zeta_2\rangle$. -/
@[expose] def msOmegaL (ζ₁ ζ₂ : Fin 7 → ℝ) : ℝ := ∑ i : Fin 7, ζ₁ i * (msL.mulVec ζ₂ i)
/-- Component-wise expansion $2\,\omega_K(\zeta_1, \zeta_2) =
2\,\mathrm{d}q \wedge \mathrm{d}p + \mathrm{d}r \wedge \mathrm{d}u$. -/
theorem two_mul_msOmegaK_eq (ζ₁ ζ₂ : Fin 7 → ℝ) :
    2 * msOmegaK ζ₁ ζ₂ =
      2 * (ζ₁ 1 * ζ₂ 0 - ζ₂ 1 * ζ₁ 0) + (ζ₁ 5 * ζ₂ 4 - ζ₂ 5 * ζ₁ 4) := by
  simp [msOmegaK, Matrix.mulVec, dotProduct, msK, Matrix.of_apply, Fin.sum_univ_seven]; ring
/-- Component-wise expansion $2\,\omega_L(\zeta_1, \zeta_2) =
2\,\mathrm{d}p \wedge \mathrm{d}f + 2\,\mathrm{d}q \wedge \mathrm{d}g +
\mathrm{d}u \wedge \mathrm{d}w$. -/
theorem two_mul_msOmegaL_eq (ζ₁ ζ₂ : Fin 7 → ℝ) :
    2 * msOmegaL ζ₁ ζ₂ =
      2 * (ζ₁ 0 * ζ₂ 2 - ζ₂ 0 * ζ₁ 2) + 2 * (ζ₁ 1 * ζ₂ 3 - ζ₂ 1 * ζ₁ 3) +
        (ζ₁ 4 * ζ₂ 6 - ζ₂ 4 * ζ₁ 6) := by
  simp [msOmegaL, Matrix.mulVec, dotProduct, msL, Matrix.of_apply, Fin.sum_univ_seven]; ring

/-- **Lemma 2.4 (Local stochastic multi-symplectic conservation law)**:
for any two first-variation solutions $\zeta_1, \zeta_2 : \mathbb{R} \to \mathbb{R} \to
\mathrm{Fin}\,7 \to \mathbb{R}$ of the linearized multi-symplectic system
$K\,\partial_t \zeta_k + L\,\partial_x \zeta_k = \mathrm{Hess}\,S(\mathbf{z})\,\zeta_k$,
$$\partial_t (\mathrm{d}\mathbf{z} \wedge K\,\mathrm{d}\mathbf{z}) +
\partial_x (\mathrm{d}\mathbf{z} \wedge L\,\mathrm{d}\mathbf{z}) = 0$$
and equivalently
$$\partial_t (2\,\mathrm{d}q \wedge \mathrm{d}p + \mathrm{d}r \wedge \mathrm{d}u) +
\partial_x (2\,\mathrm{d}p \wedge \mathrm{d}f + 2\,\mathrm{d}q \wedge \mathrm{d}g +
\mathrm{d}u \wedge \mathrm{d}w) = 0.$$ -/
theorem multi_symplectic_conservation_cont
    {z : ℝ → ℝ → Fin 7 → ℝ} {ζ₁ ζ₁_t ζ₁_x ζ₂ ζ₂_t ζ₂_x : ℝ → ℝ → Fin 7 → ℝ}
    (h1_t : ∀ t x i, HasDerivAt (fun s ↦ ζ₁ s x i) (ζ₁_t t x i) t)
    (h1_x : ∀ t x i, HasDerivAt (fun y ↦ ζ₁ t y i) (ζ₁_x t x i) x)
    (h2_t : ∀ t x i, HasDerivAt (fun s ↦ ζ₂ s x i) (ζ₂_t t x i) t)
    (h2_x : ∀ t x i, HasDerivAt (fun y ↦ ζ₂ t y i) (ζ₂_x t x i) x)
    (hvar₁ : ∀ t x, msK.mulVec (ζ₁_t t x) + msL.mulVec (ζ₁_x t x) =
      (msHessS (z t x)).mulVec (ζ₁ t x))
    (hvar₂ : ∀ t x, msK.mulVec (ζ₂_t t x) + msL.mulVec (ζ₂_x t x) =
      (msHessS (z t x)).mulVec (ζ₂ t x))
    (t x : ℝ) :
    HasDerivAt (fun s ↦ msOmegaK (ζ₁ s x) (ζ₂ s x))
        (msOmegaK (ζ₁_t t x) (ζ₂ t x) + msOmegaK (ζ₁ t x) (ζ₂_t t x)) t ∧
      HasDerivAt (fun y ↦ msOmegaL (ζ₁ t y) (ζ₂ t y))
        (msOmegaL (ζ₁_x t x) (ζ₂ t x) + msOmegaL (ζ₁ t x) (ζ₂_x t x)) x ∧
      (msOmegaK (ζ₁_t t x) (ζ₂ t x) + msOmegaK (ζ₁ t x) (ζ₂_t t x)) +
        (msOmegaL (ζ₁_x t x) (ζ₂ t x) + msOmegaL (ζ₁ t x) (ζ₂_x t x)) = 0 ∧
      (2 * (ζ₁_t t x 1 * ζ₂ t x 0 - ζ₂_t t x 1 * ζ₁ t x 0) +
        (ζ₁_t t x 5 * ζ₂ t x 4 - ζ₂_t t x 5 * ζ₁ t x 4) +
        2 * (ζ₁ t x 1 * ζ₂_t t x 0 - ζ₂ t x 1 * ζ₁_t t x 0) +
        (ζ₁ t x 5 * ζ₂_t t x 4 - ζ₂ t x 5 * ζ₁_t t x 4)) +
      (2 * (ζ₁_x t x 0 * ζ₂ t x 2 - ζ₂_x t x 0 * ζ₁ t x 2) +
        2 * (ζ₁_x t x 1 * ζ₂ t x 3 - ζ₂_x t x 1 * ζ₁ t x 3) +
        (ζ₁_x t x 4 * ζ₂ t x 6 - ζ₂_x t x 4 * ζ₁ t x 6) +
        2 * (ζ₁ t x 0 * ζ₂_x t x 2 - ζ₂ t x 0 * ζ₁_x t x 2) +
        2 * (ζ₁ t x 1 * ζ₂_x t x 3 - ζ₂ t x 1 * ζ₁_x t x 3) +
        (ζ₁ t x 4 * ζ₂_x t x 6 - ζ₂ t x 4 * ζ₁_x t x 6)) = 0 := by
  have hd_bilin (M : Matrix (Fin 7) (Fin 7) ℝ) (u v : ℝ → Fin 7 → ℝ) (u' v' : Fin 7 → ℝ) (s₀ : ℝ)
      (hu : ∀ i, HasDerivAt (fun s ↦ u s i) (u' i) s₀)
      (hv : ∀ i, HasDerivAt (fun s ↦ v s i) (v' i) s₀) :
      HasDerivAt (fun s ↦ ∑ i : Fin 7, u s i * (M.mulVec (v s) i))
        ((∑ i : Fin 7, u' i * (M.mulVec (v s₀) i)) +
          ∑ i : Fin 7, u s₀ i * (M.mulVec v' i)) s₀ := by
    convert HasDerivAt.sum (u := Finset.univ) fun i _ ↦
      (hu i).mul (HasDerivAt.sum (u := Finset.univ) fun j _ ↦ (hv j).const_mul (M i j)) using 1
    · ext s; simp [Matrix.mulVec, dotProduct]
    · simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Finset.mul_sum,
        Finset.sum_add_distrib]
  have hH_symm (a b : Fin 7 → ℝ) : (∑ i : Fin 7, a i * ((msHessS (z t x)).mulVec b i)) =
      ∑ i : Fin 7, b i * ((msHessS (z t x)).mulVec a i) := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hsym : msHessS (z t x) i j = msHessS (z t x) j i := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun (msHessS_isSymm (z t x)) j) i
    rw [hsym]; ring
  have hpair (a b_t b_x : Fin 7 → ℝ) :
      (∑ i : Fin 7, a i * (msK.mulVec b_t i)) + (∑ i : Fin 7, a i * (msL.mulVec b_x i)) =
      ∑ i : Fin 7, a i * ((msK.mulVec b_t + msL.mulVec b_x) i) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_add]
  have hzero : (msOmegaK (ζ₁_t t x) (ζ₂ t x) + msOmegaK (ζ₁ t x) (ζ₂_t t x)) +
      (msOmegaL (ζ₁_x t x) (ζ₂ t x) + msOmegaL (ζ₁ t x) (ζ₂_x t x)) = 0 := by
    have hk : msOmegaK (ζ₁_t t x) (ζ₂ t x) = -msOmegaK (ζ₂ t x) (ζ₁_t t x) := by
      have := two_mul_msOmegaK_eq (ζ₁_t t x) (ζ₂ t x)
      have := two_mul_msOmegaK_eq (ζ₂ t x) (ζ₁_t t x); linarith
    have hl : msOmegaL (ζ₁_x t x) (ζ₂ t x) = -msOmegaL (ζ₂ t x) (ζ₁_x t x) := by
      have := two_mul_msOmegaL_eq (ζ₁_x t x) (ζ₂ t x)
      have := two_mul_msOmegaL_eq (ζ₂ t x) (ζ₁_x t x); linarith
    rw [hk, hl]
    have h1 := hpair (ζ₁ t x) (ζ₂_t t x) (ζ₂_x t x); have h2 := hpair (ζ₂ t x) (ζ₁_t t x) (ζ₁_x t x)
    simp only [msOmegaK, msOmegaL] at h1 h2 ⊢
    rw [hvar₂ t x] at h1; rw [hvar₁ t x] at h2
    have hH := hH_symm (ζ₁ t x) (ζ₂ t x); linarith
  refine ⟨hd_bilin msK (fun s ↦ ζ₁ s x) (fun s ↦ ζ₂ s x) (ζ₁_t t x) (ζ₂_t t x) t
      (h1_t t x) (h2_t t x),
    hd_bilin msL (fun y ↦ ζ₁ t y) (fun y ↦ ζ₂ t y) (ζ₁_x t x) (ζ₂_x t x) x
      (h1_x t x) (h2_x t x), hzero, ?_⟩
  have h2K1 := two_mul_msOmegaK_eq (ζ₁_t t x) (ζ₂ t x)
  have h2K2 := two_mul_msOmegaK_eq (ζ₁ t x) (ζ₂_t t x)
  have h2L1 := two_mul_msOmegaL_eq (ζ₁_x t x) (ζ₂ t x)
  have h2L2 := two_mul_msOmegaL_eq (ζ₁ t x) (ζ₂_x t x)
  have hcomb : 2 * msOmegaK (ζ₁_t t x) (ζ₂ t x) + 2 * msOmegaK (ζ₁ t x) (ζ₂_t t x) +
      (2 * msOmegaL (ζ₁_x t x) (ζ₂ t x) + 2 * msOmegaL (ζ₁ t x) (ζ₂_x t x)) = 0 := by
    linear_combination 2 * hzero
  rw [h2K1, h2K2, h2L1, h2L2] at hcomb
  linear_combination hcomb
end MultiSymplectic

/-! ### 7. Non-Vacuity Domain Witnesses -/

section NonVacuityWitnesses

private def detModeP (α β t x : ℝ) : ℝ :=
  (α * Real.cos (Real.pi ^ 2 * t) + β * Real.sin (Real.pi ^ 2 * t)) * Real.sin (Real.pi * x)
private def detModeQ (α β t x : ℝ) : ℝ :=
  (-α * Real.sin (Real.pi ^ 2 * t) + β * Real.cos (Real.pi ^ 2 * t)) * Real.sin (Real.pi * x)
private def detModePX (α β t x : ℝ) : ℝ :=
  Real.pi * (α * Real.cos (Real.pi ^ 2 * t) + β * Real.sin (Real.pi ^ 2 * t)) *
    Real.cos (Real.pi * x)
private def detModePXX (α β t x : ℝ) : ℝ := -Real.pi ^ 2 * detModeP α β t x
private def detModeQX (α β t x : ℝ) : ℝ :=
  Real.pi * (-α * Real.sin (Real.pi ^ 2 * t) + β * Real.cos (Real.pi ^ 2 * t)) *
    Real.cos (Real.pi * x)
private def detModeQXX (α β t x : ℝ) : ℝ := -Real.pi ^ 2 * detModeQ α β t x

private lemma hasDerivAt_cos_mul (c a t : ℝ) :
    HasDerivAt (fun s ↦ c * Real.cos (a * s)) (-c * a * Real.sin (a * t)) t := by
  convert ((Real.hasDerivAt_cos (a * t)).comp t ((hasDerivAt_id t).const_mul a)).const_mul c using 1
  · ext s; simp
  · ring
private lemma hasDerivAt_sin_mul (c a t : ℝ) :
    HasDerivAt (fun s ↦ c * Real.sin (a * s)) (c * a * Real.cos (a * t)) t := by
  convert ((Real.hasDerivAt_sin (a * t)).comp t ((hasDerivAt_id t).const_mul a)).const_mul c using 1
  · ext s; simp
  · ring

private lemma detMode_isVariationalTan (α β : ℝ) :
    IsStochKGSVariationalTan 0 1 (fun _ _ ↦ ((0 : ℂ)).re) (fun _ _ ↦ ((0 : ℂ)).im) (fun _ _ ↦ 0)
      (detModeP α β) (detModeQ α β) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
      (detModePX α β) (detModePXX α β) (detModeQX α β) (detModeQXX α β)
      (fun _ _ ↦ 0) (fun _ _ ↦ 0) :=
  ⟨fun t x _ ↦ ⟨by
      convert ((hasDerivAt_sin_mul (-α * Real.sin (Real.pi * x)) (Real.pi ^ 2) t).add
        (hasDerivAt_cos_mul (β * Real.sin (Real.pi * x)) (Real.pi ^ 2) t)) using 1
      · ext s; unfold detModeQ; simp only [Pi.add_apply]; ring
      · unfold detModePXX detModeP; simp only [Complex.zero_re]; ring,
    by
      convert ((hasDerivAt_cos_mul (α * Real.sin (Real.pi * x)) (Real.pi ^ 2) t).add
        (hasDerivAt_sin_mul (β * Real.sin (Real.pi * x)) (Real.pi ^ 2) t)) using 1
      · ext s; unfold detModeP; simp only [Pi.add_apply]; ring
      · unfold detModeQXX detModeQ; simp only [Complex.zero_im]; ring,
    by simpa using hasDerivAt_const t (0 : ℝ), by simpa using hasDerivAt_const t (0 : ℝ)⟩,
   fun t x _ ↦ ⟨
    by convert hasDerivAt_sin_mul (α * Real.cos (Real.pi ^ 2 * t) + β * Real.sin (Real.pi ^ 2 * t))
        Real.pi x using 1
       · ext s; unfold detModeP; ring
       · unfold detModePX; ring,
    by convert hasDerivAt_cos_mul (Real.pi * (α * Real.cos (Real.pi ^ 2 * t) +
        β * Real.sin (Real.pi ^ 2 * t))) Real.pi x using 1
       · ext s; unfold detModePX; ring
       · unfold detModePXX detModeP; ring,
    by convert hasDerivAt_sin_mul (-α * Real.sin (Real.pi ^ 2 * t) + β * Real.cos (Real.pi ^ 2 * t))
        Real.pi x using 1
       · ext s; unfold detModeQ; ring
       · unfold detModeQX; ring,
    by convert hasDerivAt_cos_mul (Real.pi * (-α * Real.sin (Real.pi ^ 2 * t) +
        β * Real.cos (Real.pi ^ 2 * t))) Real.pi x using 1
       · ext s; unfold detModeQX; ring
       · unfold detModeQXX detModeQ; ring,
    hasDerivAt_const x 0, hasDerivAt_const x 0⟩,
   fun t ↦ ⟨
      Continuous.intervalIntegrable (by unfold detModePX; fun_prop) 0 1,
      Continuous.intervalIntegrable (by unfold detModePXX detModeP; fun_prop) 0 1,
      Continuous.intervalIntegrable (by unfold detModeQX; fun_prop) 0 1,
      Continuous.intervalIntegrable (by unfold detModeQXX detModeQ; fun_prop) 0 1,
      intervalIntegrable_const, intervalIntegrable_const⟩,
   fun t ↦ by simp [detModeP, detModeQ]⟩

/-- **Non-vacuity witness 1 (Deterministic KGS and non-trivial symplectic 2-form)**:
on $[0, 1]$ with $C_1 = 0, C_2 = 0$, the vacuum state $(\varphi, u) = (0, 0)$ satisfies
`IsStochKGSComplexSol` and `IsStochKGSRealSol`, and carries two non-trivial oscillating
Schrödinger tangent modes $\xi_1, \xi_2$ with conserved non-zero symplectic pairing
$\bar{\omega}(t)(\xi_1, \xi_2) = -\frac{1}{2} \ne 0$. -/
theorem exists_deterministic_kgs_and_symplectic_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ) (_ : @IsProbabilityMeasure Ω mΩ P)
      (ℱ : Filtration ℝ≥0 mΩ) (B : Fin 3 → ℝ≥0 → Ω → ℝ)
      (hB : ∀ j, IsFilteredPreBrownianReal ℱ (B j) P)
      (φ φ_xx : ℝ≥0 → Ω → ℝ → ℂ) (u u_t u_xx : ℝ≥0 → Ω → ℝ → ℝ)
      (φ₀ : Ω → ℝ → ℂ) (u₀ μ₀ : Ω → ℝ → ℝ)
      (δp₁ δq₁ δu₁ δv₁ δp₁_x δp₁_xx δq₁_x δq₁_xx δu₁_x δu₁_xx : ℝ → ℝ → ℝ)
      (δp₂ δq₂ δu₂ δv₂ δp₂_x δp₂_xx δq₂_x δq₂_xx δu₂_x δu₂_xx : ℝ → ℝ → ℝ),
      IsStochKGSComplexSol ℱ B P hB 0 1 0 0 (fun _ ↦ 0) (fun _ ↦ 0) φ φ_xx u u_t u_xx φ₀ u₀ μ₀ ∧
      IsStochKGSRealSol ℱ B P hB 0 1 0 0 (fun _ ↦ 0) (fun _ ↦ 0)
        (fun t ω x ↦ (φ t ω x).re) (fun t ω x ↦ (φ t ω x).im)
        (fun t ω x ↦ (φ_xx t ω x).re) (fun t ω x ↦ (φ_xx t ω x).im)
        u (fun t ω x ↦ (1 / 2 : ℝ) * u_t t ω x) u_xx
        (fun ω x ↦ (φ₀ ω x).re) (fun ω x ↦ (φ₀ ω x).im) u₀ (fun ω x ↦ (1 / 2 : ℝ) * μ₀ ω x) ∧
      (∀ ω, IsStochKGSVariationalTan 0 1 (fun t x ↦ (φ (Real.toNNReal t) ω x).re)
        (fun t x ↦ (φ (Real.toNNReal t) ω x).im) (fun t x ↦ u (Real.toNNReal t) ω x)
        δp₁ δq₁ δu₁ δv₁ δp₁_x δp₁_xx δq₁_x δq₁_xx δu₁_x δu₁_xx) ∧
      (∀ ω, IsStochKGSVariationalTan 0 1 (fun t x ↦ (φ (Real.toNNReal t) ω x).re)
        (fun t x ↦ (φ (Real.toNNReal t) ω x).im) (fun t x ↦ u (Real.toNNReal t) ω x)
        δp₂ δq₂ δu₂ δv₂ δp₂_x δp₂_xx δq₂_x δq₂_xx δu₂_x δu₂_xx) ∧
      ∀ t : ℝ, symplecticFormBar 0 1 (δp₁ t) (δq₁ t) (δu₁ t) (δv₁ t)
        (δp₂ t) (δq₂ t) (δu₂ t) (δv₂ t) = -(1 / 2 : ℝ) := by
  let Ω := MultiWienerSpace (Fin 3); let P := multiWienerMeasure (Fin 3)
  let ℱ := multiWienerFiltration (Fin 3); let B := multiWienerCoord (κ := Fin 3)
  let hB := fun j : Fin 3 ↦ isFilteredPreBrownianReal_multiWienerCoord (κ := Fin 3) j
  have hB_cont : ∀ j : Fin 3, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω) :=
    fun j ↦ .of_forall (continuous_multiWienerCoord j)
  have hzero_ito := isMultiItoProcess_zero (ℱ := ℱ) (B := B) (P := P) (hB := hB) hB_cont
  have hcx : IsStochKGSComplexSol ℱ B P hB 0 1 0 0 (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0)
      (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) :=
    ⟨fun x _ ↦ ⟨
      (isMultiItoProcess_congr_eq rfl rfl (by ext; simp)
        (by ext j; fin_cases j <;>
          simp [skgsDiffP_apply_zero, skgsDiffP_apply_one, skgsDiffP_apply_two])).mp hzero_ito,
      (isMultiItoProcess_congr_eq rfl rfl (by ext; simp)
        (by ext j; fin_cases j <;>
          simp [skgsDiffQ_apply_zero, skgsDiffQ_apply_one, skgsDiffQ_apply_two])).mp hzero_ito,
      (isMultiItoProcess_congr_eq rfl rfl (by ext; simp)
        (by ext j; fin_cases j <;>
          simp [skgsDiffUT_apply_zero, skgsDiffUT_apply_one, skgsDiffUT_apply_two])).mp hzero_ito,
      (isMultiItoProcess_congr_eq rfl rfl (by ext; simp)
        (by ext j; simp [skgsDiffU_apply])).mp hzero_ito⟩,
      fun _ _ ↦ ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl⟩⟩
  have hsymp_val (t : ℝ) : symplecticFormBar 0 1 (detModeP 1 0 t) (detModeQ 1 0 t)
      (fun _ ↦ 0) (fun _ ↦ 0) (detModeP 0 1 t) (detModeQ 0 1 t) (fun _ ↦ 0) (fun _ ↦ 0) =
      -(1 / 2 : ℝ) := by
    have hpt (x : ℝ) : (detModeQ 1 0 t x * detModeP 0 1 t x - detModeQ 0 1 t x * detModeP 1 0 t x)
        + (0 * 0 - 0 * 0) = -(1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * x) := by
      dsimp only [detModeP, detModeQ]
      have := Real.sin_sq_add_cos_sq (Real.pi ^ 2 * t); have := Real.sin_sq_add_cos_sq (Real.pi * x)
      have hcos2 : Real.cos (2 * Real.pi * x) = 1 - 2 * Real.sin (Real.pi * x) ^ 2 := by
        rw [show 2 * Real.pi * x = 2 * (Real.pi * x) by ring, Real.cos_two_mul']; linarith
      nlinarith
    rw [symplecticFormBar_def]; simp_rw [hpt]
    let G : ℝ → ℝ := fun y ↦ -(1 / 2 : ℝ) * y + (1 / (4 * Real.pi)) * Real.sin (2 * Real.pi * y)
    have hftc : (∫ x in (0 : ℝ)..1, (-(1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * x))) =
        G 1 - G 0 := by
      refine integral_eq_sub_of_hasDerivAt (fun x _ ↦ ?_)
        ((by continuity : Continuous _).intervalIntegrable 0 1)
      convert ((hasDerivAt_id x).const_mul (-(1 / 2 : ℝ))).add
        (hasDerivAt_sin_mul (1 / (4 * Real.pi)) (2 * Real.pi) x) using 1
      · ext y; dsimp only [G, Pi.add_apply, id_eq]
      · have hpi := Real.pi_ne_zero; field_simp [hpi]; ring
    rw [hftc]; simp [G, Real.sin_two_pi]
  exact ⟨Ω, inferInstance, P, inferInstance, ℱ, B, hB, (fun _ _ _ ↦ 0), (fun _ _ _ ↦ 0),
    (fun _ _ _ ↦ 0), (fun _ _ _ ↦ 0), (fun _ _ _ ↦ 0), (fun _ _ ↦ 0), (fun _ _ ↦ 0),
    (fun _ _ ↦ 0), detModeP 1 0, detModeQ 1 0, (fun _ _ ↦ 0), (fun _ _ ↦ 0),
    detModePX 1 0, detModePXX 1 0, detModeQX 1 0, detModeQXX 1 0, (fun _ _ ↦ 0), (fun _ _ ↦ 0),
    detModeP 0 1, detModeQ 0 1, (fun _ _ ↦ 0), (fun _ _ ↦ 0), detModePX 0 1, detModePXX 0 1,
    detModeQX 0 1, detModeQXX 0 1, (fun _ _ ↦ 0), (fun _ _ ↦ 0), hcx,
    (isStochKGSComplexSol_iff_real hB_cont 0 1 0 0 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ _ ↦ 0)
      (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (fun _ _ ↦ 0)
      (fun _ _ ↦ 0) (fun _ _ ↦ 0)).mp hcx,
    fun _ ↦ detMode_isVariationalTan 1 0, fun _ ↦ detMode_isVariationalTan 0 1, hsymp_val⟩

/-- **Non-vacuity witness 2 (Genuine stochastic $C_1 \ne 0, C_2 \ne 0$ multi-Brownian Itô
process on `MultiWienerSpace (Fin 3)`)**: with $a = 0, b = 1$, $C_1 = 1 \ne 0$, $C_2 = 1 \ne 0$,
cross-orthogonal coordinate Brownian motions $(B_0, B_1, B_2)$ on `MultiWienerSpace (Fin 3)`, and
homogeneous Dirichlet spatial noise profile $\eta_1(x) = x(1 - x)$, the linear additive-noise
processes $p(t, \omega, x) = \eta_1(x) B_1(t, \omega)$ and
$q(t, \omega, x) = -\eta_1(x) B_0(t, \omega)$ satisfy `IsCrossOrthogonalBrownian`,
`IsMultiItoProcess`, homogeneous Dirichlet boundary conditions, and linear averaged charge growth
$\mathbb{E}[\|\varphi(t)\|^2] = 2 C_1^2 \|\eta_1\|^2 t = \frac{1}{15} t > 0$ for every $t > 0$. -/
theorem exists_stochastic_multiWiener_charge_evolution_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ) (_ : @IsProbabilityMeasure Ω mΩ P)
      (ℱ : Filtration ℝ≥0 mΩ) (B : Fin 3 → ℝ≥0 → Ω → ℝ)
      (hB : ∀ j, IsFilteredPreBrownianReal ℱ (B j) P)
      (C₁ C₂ : ℝ) (η₁ _η₂ : ℝ → ℝ) (p q : ℝ≥0 → Ω → ℝ → ℝ),
      C₁ ≠ 0 ∧ C₂ ≠ 0 ∧ η₁ 0 = 0 ∧ η₁ 1 = 0 ∧ IsCrossOrthogonalBrownian ℱ B P hB ∧
      (∀ x ∈ Set.uIcc (0 : ℝ) 1,
        IsMultiItoProcess ℱ B P hB (fun t ω ↦ q t ω x) 0 0 (skgsDiffQ C₁ η₁ x) ∧
        IsMultiItoProcess ℱ B P hB (fun t ω ↦ p t ω x) 0 0 (skgsDiffP C₁ η₁ x)) ∧
      (∀ t ω, p t ω 0 = 0 ∧ p t ω 1 = 0 ∧ q t ω 0 = 0 ∧ q t ω 1 = 0) ∧
      realL2NormSq 0 1 η₁ = 1 / 30 ∧
      ∀ t : ℝ≥0, ∫ ω, (realL2NormSq 0 1 (p t ω) + realL2NormSq 0 1 (q t ω)) ∂P =
        2 * C₁ ^ 2 * realL2NormSq 0 1 η₁ * (t : ℝ) := by
  let Ω := MultiWienerSpace (Fin 3); let P := multiWienerMeasure (Fin 3)
  let ℱ := multiWienerFiltration (Fin 3); let B := multiWienerCoord (κ := Fin 3)
  let hB := fun j : Fin 3 ↦ isFilteredPreBrownianReal_multiWienerCoord (κ := Fin 3) j
  have hB_cont : ∀ j : Fin 3, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω) :=
    fun j ↦ .of_forall (continuous_multiWienerCoord j)
  let η₁ : ℝ → ℝ := fun x ↦ x * (1 - x); let p : ℝ≥0 → Ω → ℝ → ℝ := fun t ω x ↦ η₁ x * B 1 t ω
  let q : ℝ≥0 → Ω → ℝ → ℝ := fun t ω x ↦ -η₁ x * B 0 t ω
  have hbi_const (r : ℝ) : BrownianIntegrable ℱ P (fun _ _ ↦ r) :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const r⟩
  have hB_lp (j : Fin 3) (t : ℝ≥0) : MemLp (B j t) 2 P := by
    simpa only [ENNReal.coe_ofNat, multiWienerCoord_zero, sub_zero] using
      memLp_sub_multiWienerCoord (κ := Fin 3) j (zero_le : (0 : ℝ≥0) ≤ t) 2
  have hB_ito (j : Fin 3) : IsMultiItoProcess ℱ B P hB (fun s ω ↦ B j s ω) 0 0
      (fun k _ _ ↦ if k = j then 1 else 0) := by
    rw [isMultiItoProcess_iff]
    refine ⟨stronglyMeasurable_zero, MemLp.zero,
      StronglyAdapted.isStronglyPredictable_of_continuous
        (fun t ↦ (adapted_multiWienerCoord j t).stronglyMeasurable)
        (continuous_multiWienerCoord j),
      hB_cont j, hB_lp j, hbi_const 0,
      fun k ↦ by by_cases hkj : k = j <;> simp [hkj, hbi_const], fun s ↦ ?_⟩
    have h1j : ∀ᵐ ω ∂P, (hB j).itoIntegral (fun _ _ ↦ (1 : ℝ)) s ω = B j s ω :=
      ((hB j).itoIntegral_one_indist (hB_cont j)).ae_eq_eval s
    have h0k (k : Fin 3) : ∀ᵐ ω ∂P, (hB k).itoIntegral (fun _ _ ↦ (0 : ℝ)) s ω = 0 :=
      ((hB k).itoIntegral_zero_indist (hB_cont k)).ae_eq_eval s
    filter_upwards [h1j, ae_all_iff.mpr h0k] with ω hω1 hω0
    have hsum :
        (∑ k : Fin 3, (hB k).itoIntegral (fun _ _ ↦ if k = j then (1 : ℝ) else (0 : ℝ)) s ω) =
        (hB j).itoIntegral (fun _ _ ↦ (1 : ℝ)) s ω := by
      rw [Finset.sum_eq_single
        (f := fun k ↦ (hB k).itoIntegral (fun _ _ ↦ if k = j then (1 : ℝ) else (0 : ℝ)) s ω) j
        (fun k _ hkj ↦ by simp only [hkj, ↓reduceIte, hω0 k])
        (fun hj ↦ (hj (Finset.mem_univ j)).elim)]
      simp only [↓reduceIte]
    simp [hsum, hω1]
  have hq_ito (x : ℝ) : IsMultiItoProcess ℱ B P hB (fun t ω ↦ q t ω x) 0 0 (skgsDiffQ 1 η₁ x) :=
    (isMultiItoProcess_congr_eq (by ext; simp [q]) (by ext; simp) (by ext; simp)
      (by ext j; fin_cases j <;> simp)).mp
      (isMultiItoProcess_const_mul hB_cont (hB_ito 0) (-η₁ x))
  have hp_ito (x : ℝ) : IsMultiItoProcess ℱ B P hB (fun t ω ↦ p t ω x) 0 0 (skgsDiffP 1 η₁ x) :=
    (isMultiItoProcess_congr_eq (by ext; simp [p]) (by ext; simp) (by ext; simp)
      (by ext j; fin_cases j <;> simp)).mp
      (isMultiItoProcess_const_mul hB_cont (hB_ito 1) (η₁ x))
  have hη₁_norm : realL2NormSq 0 1 η₁ = 1 / 30 := by
    rw [realL2NormSq_eq_integral_sq]
    let F : ℝ → ℝ := fun y ↦ y ^ 3 / 3 - y ^ 4 / 2 + y ^ 5 / 5
    have hftc : (∫ x in (0 : ℝ)..1, (x * (1 - x)) ^ 2) = F 1 - F 0 := by
      refine integral_eq_sub_of_hasDerivAt (fun x _ ↦ ?_)
        ((by continuity : Continuous (fun y : ℝ ↦ (y * (1 - y)) ^ 2)).intervalIntegrable 0 1)
      convert (((hasDerivAt_pow 3 x).div_const 3).sub ((hasDerivAt_pow 4 x).div_const 2)).add
        ((hasDerivAt_pow 5 x).div_const 5) using 1; ring
    rw [hftc]; norm_num [F]
  have hev (t : ℝ≥0) : ∫ ω, (realL2NormSq 0 1 (p t ω) + realL2NormSq 0 1 (q t ω)) ∂P =
      2 * 1 ^ 2 * realL2NormSq 0 1 η₁ * (t : ℝ) := by
    have hB_sq (j : Fin 3) : ∫ ω, B j t ω ^ 2 ∂P = (t : ℝ) := by
      have hibp := (hB_ito j).integral_mul_sub_eq hB_cont
        isCrossOrthogonalBrownian_multiWienerCoord (hB_ito j) t
      simp only [Pi.zero_apply, mul_zero, MeasureTheory.integral_zero, add_zero, zero_add,
        Fin.sum_univ_three, sub_zero, sq] at hibp ⊢
      have huniv : ((timeMeasure t).prod P) Set.univ = (t : ℝ≥0∞) := by
        rw [← Set.univ_prod_univ, Measure.prod_prod, timeMeasure_univ, measure_univ, mul_one]
      have hsum1 : (fun _ : ℝ≥0 × Ω ↦
          ((if (0 : Fin 3) = j then (1 : ℝ) else 0) * (if (0 : Fin 3) = j then 1 else 0) +
            (if (1 : Fin 3) = j then (1 : ℝ) else 0) * (if (1 : Fin 3) = j then 1 else 0)) +
            (if (2 : Fin 3) = j then (1 : ℝ) else 0) * (if (2 : Fin 3) = j then 1 else 0)) =
          fun _ ↦ (1 : ℝ) := by ext _; fin_cases j <;> simp
      rw [hibp, hsum1, MeasureTheory.integral_const, smul_eq_mul, mul_one, Measure.real,
        huniv, ENNReal.coe_toReal]
    have hpt_ω (ω : Ω) : realL2NormSq 0 1 (p t ω) + realL2NormSq 0 1 (q t ω) =
        realL2NormSq 0 1 η₁ * (B 1 t ω ^ 2 + B 0 t ω ^ 2) := by
      simp only [realL2NormSq_eq_integral_sq, p, q]
      have h1 : (fun x ↦ (η₁ x * B 1 t ω) ^ 2) = fun x ↦ B 1 t ω ^ 2 * η₁ x ^ 2 := by ext; ring
      have h2 : (fun x ↦ (-η₁ x * B 0 t ω) ^ 2) = fun x ↦ B 0 t ω ^ 2 * η₁ x ^ 2 := by ext; ring
      rw [h1, h2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]; ring
    simp_rw [hpt_ω]
    rw [MeasureTheory.integral_const_mul,
      integral_add (hB_lp 1 t).integrable_sq (hB_lp 0 t).integrable_sq,
      hB_sq 1, hB_sq 0]; ring
  exact ⟨Ω, inferInstance, P, inferInstance, ℱ, B, hB, 1, 1, η₁, (fun _ ↦ 1), p, q,
    one_ne_zero, one_ne_zero, by simp [η₁], by simp [η₁],
    isCrossOrthogonalBrownian_multiWienerCoord,
    fun x _ ↦ ⟨hq_ito x, hp_ito x⟩, fun t ω ↦ by simp [p, q, η₁], hη₁_norm, hev⟩
end NonVacuityWitnesses

end Papers.arxiv_2305_05117
end
end

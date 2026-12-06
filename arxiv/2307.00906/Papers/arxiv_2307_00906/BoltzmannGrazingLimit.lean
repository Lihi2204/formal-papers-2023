module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Albi, Elisa Calzola, Giacomo
   Dimarco, "A data-driven kinetic model for opinion dynamics with social network contacts",
   arXiv:2307.00906 (v1), https://arxiv.org/abs/2307.00906, DOI:
   https://doi.org/10.1017/S0956792524000068. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_00906.GrazingRemainder
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Outer-Integral Boltzmann-to-Fokker–Planck Grazing Limit

Formalization of the outer-integral quasi-invariant grazing limit $\epsilon \to 0^+$ passing
outside the state-space integral against $f_\epsilon(v, c) f_\epsilon(v_*, c_*)$ in Section 3.2
of Giacomo Albi, Elisa Calzola, and Giacomo Dimarco, *"A data-driven kinetic model for opinion
dynamics with social network contacts"*, `arXiv:2307.00906v1` (*Eur. J. Appl. Math.* 36 (2025),
264–290), proved under standard Lean axioms.

## Main results

* `Papers.arxiv_2307_00906.scaledJointBoltzmannWeakRHS_div_eps_eq`: outer-integral decomposition
  (Eqs. (3.36)–(3.37)) of $\frac{1}{\epsilon} Q_\epsilon(f, f)(\varphi)$ into the pre-limit
  weak Fokker–Planck operator and the integrated remainder $\mathcal{R}_\epsilon(\varphi)$.
* `Papers.arxiv_2307_00906.tendsto_jointFokkerPlanckScaledRemainder_zero`: dominated-convergence
  proof that $\mathcal{R}_\epsilon(\varphi) \to 0$ as $\epsilon \to 0^+$.
* `Papers.arxiv_2307_00906.tendsto_scaledJointBoltzmannWeakRHS_div_eps`: convergence of
  $\frac{1}{\epsilon} Q_\epsilon(f_\epsilon, f_\epsilon)(\varphi)$ to
  `jointFokkerPlanckWeakMainRHS` as $\epsilon \to 0^+$ (Eq. (3.39)).

## Source correspondence

* Section 3.2 (`arxiv_v2.tex:418-564`): Eqs. (3.36)–(3.39) (`arxiv_v2.tex:512-562`).
-/

public section

namespace Papers.arxiv_2307_00906

open Filter MeasureTheory ProbabilityTheory Set Topology

/-- Quasi-invariant scaled weak Boltzmann-like right-hand side with collision frequency scaling
$\alpha \mapsto \epsilon \alpha$ and contact loss scaling $\Psi_\delta^\epsilon(c / \bar c)$. -/
noncomputable def scaledJointBoltzmannWeakRHS (ε α μ δ cBar : ℝ)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ) (D : ℝ → ℝ → ℝ)
    (Pnoise : Measure (ℝ × ℝ × ℝ × ℝ)) (f : ℝ → ℝ → ℝ) (φ : ℝ × ℝ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ ω,
    (∫ z, (∫ zStar,
      (φ (opinionPost (ε * α) P D z.1 zStar.1 z.2 zStar.2 ω.1,
            rescaledContactPost ε μ δ cBar z.2 ω.2.2.1) +
        φ (opinionPostPartner (ε * α) P D z.1 zStar.1 z.2 zStar.2 ω.2.1,
            rescaledContactPost ε μ δ cBar zStar.2 ω.2.2.2) -
        φ z - φ zStar) * f zStar.1 zStar.2 * f z.1 z.2 ∂stateMeasure) ∂stateMeasure) ∂Pnoise

theorem scaledJointBoltzmannWeakRHS_def (ε α μ δ cBar : ℝ)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ) (D : ℝ → ℝ → ℝ)
    (Pnoise : Measure (ℝ × ℝ × ℝ × ℝ)) (f : ℝ → ℝ → ℝ) (φ : ℝ × ℝ → ℝ) :
    scaledJointBoltzmannWeakRHS ε α μ δ cBar P D Pnoise f φ =
      (1 / 2 : ℝ) * ∫ ω,
        (∫ z, (∫ zStar,
          (φ (opinionPost (ε * α) P D z.1 zStar.1 z.2 zStar.2 ω.1,
                rescaledContactPost ε μ δ cBar z.2 ω.2.2.1) +
            φ (opinionPostPartner (ε * α) P D z.1 zStar.1 z.2 zStar.2 ω.2.1,
                rescaledContactPost ε μ δ cBar zStar.2 ω.2.2.2) -
            φ z - φ zStar) * f zStar.1 zStar.2 * f z.1 z.2 ∂stateMeasure) ∂stateMeasure)
        ∂Pnoise := by rfl

@[simp]
theorem scaledJointBoltzmannWeakRHS_one (α μ δ cBar : ℝ)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ) (D : ℝ → ℝ → ℝ)
    (Pnoise : Measure (ℝ × ℝ × ℝ × ℝ)) (f : ℝ → ℝ → ℝ) (φ : ℝ × ℝ → ℝ) :
    scaledJointBoltzmannWeakRHS 1 α μ δ cBar P D Pnoise f φ =
      jointBoltzmannWeakRHS α μ δ cBar P D Pnoise f φ := by
  simp [scaledJointBoltzmannWeakRHS_def, jointBoltzmannWeakRHS_def]

/-- Pre-limit weak Fokker–Planck right-hand side at scale $\epsilon > 0$ (Eq. (3.36) of
`arxiv_v2.tex`), featuring the nonlocal drift $\mathcal{E}[f](v, c)$ and scaled contact loss
$\mu L_\epsilon(c) / \epsilon$. -/
noncomputable def jointFokkerPlanckWeakPreLimitRHS (ε α μ δ cBar σ ν : ℝ)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ) (D : ℝ → ℝ → ℝ)
    (f : ℝ → ℝ → ℝ) (φ : ℝ × ℝ → ℝ) : ℝ :=
  ∫ z,
    (nonlocalOpinionDrift α P f z.1 z.2 * deriv (fun w ↦ φ (w, z.2)) z.1 -
      μ * (contactLossFun ε μ δ cBar z.2 / ε) * deriv (fun y ↦ φ (z.1, y)) z.2 +
      (1 / 2) * σ ^ 2 * D z.1 z.2 ^ 2 * iteratedDeriv 2 (fun w ↦ φ (w, z.2)) z.1 +
      (1 / 2) * ν ^ 2 * z.2 ^ 2 * iteratedDeriv 2 (fun y ↦ φ (z.1, y)) z.2) *
    f z.1 z.2 ∂stateMeasure

theorem jointFokkerPlanckWeakPreLimitRHS_def (ε α μ δ cBar σ ν : ℝ)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ) (D : ℝ → ℝ → ℝ)
    (f : ℝ → ℝ → ℝ) (φ : ℝ × ℝ → ℝ) :
    jointFokkerPlanckWeakPreLimitRHS ε α μ δ cBar σ ν P D f φ =
      ∫ z,
        (nonlocalOpinionDrift α P f z.1 z.2 * deriv (fun w ↦ φ (w, z.2)) z.1 -
          μ * (contactLossFun ε μ δ cBar z.2 / ε) * deriv (fun y ↦ φ (z.1, y)) z.2 +
          (1 / 2) * σ ^ 2 * D z.1 z.2 ^ 2 * iteratedDeriv 2 (fun w ↦ φ (w, z.2)) z.1 +
          (1 / 2) * ν ^ 2 * z.2 ^ 2 * iteratedDeriv 2 (fun y ↦ φ (z.1, y)) z.2) *
        f z.1 z.2 ∂stateMeasure := by rfl

/-- Scaled grazing-collision remainder $\mathcal{R}_\epsilon(\varphi)$ integrated against
$f(v, c) f(v_*, c_*)$ (Eq. (3.37) of `arxiv_v2.tex`, with repaired mixed-derivative factor
$-2\mu\alpha$). -/
noncomputable def jointFokkerPlanckScaledRemainder (ε α μ δ cBar σ ν : ℝ)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ) (D : ℝ → ℝ → ℝ)
    (Pnoise : Measure (ℝ × ℝ × ℝ × ℝ)) (f : ℝ → ℝ → ℝ) (φ : ℝ × ℝ → ℝ) : ℝ :=
  (ε / 2) * ∫ p : (ℝ × ℝ) × (ℝ × ℝ),
    (α ^ 2 * opinionDriftKernel P p.1.1 p.2.1 p.1.2 p.2.2 ^ 2 *
        iteratedDeriv 2 (fun w ↦ φ (w, p.1.2)) p.1.1 +
      μ ^ 2 * (contactLossFun ε μ δ cBar p.1.2 / ε) ^ 2 *
        iteratedDeriv 2 (fun y ↦ φ (p.1.1, y)) p.1.2 -
      2 * μ * α * (contactLossFun ε μ δ cBar p.1.2 / ε) *
        opinionDriftKernel P p.1.1 p.2.1 p.1.2 p.2.2 *
        deriv (fun w ↦ deriv (fun y ↦ φ (w, y)) p.1.2) p.1.1) *
      f p.2.1 p.2.2 * f p.1.1 p.1.2 ∂(stateMeasure.prod stateMeasure) +
  (1 / ε) * ∫ p : (ℝ × ℝ) × (ℝ × ℝ),
    taylorRemainder Pnoise (fun ω ↦ ω.1) (fun ω ↦ ω.2.2.1)
      ε α μ δ cBar σ ν P D p.1.1 p.2.1 p.1.2 p.2.2 φ *
      f p.2.1 p.2.2 * f p.1.1 p.1.2 ∂(stateMeasure.prod stateMeasure)

theorem jointFokkerPlanckScaledRemainder_def (ε α μ δ cBar σ ν : ℝ)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ) (D : ℝ → ℝ → ℝ)
    (Pnoise : Measure (ℝ × ℝ × ℝ × ℝ)) (f : ℝ → ℝ → ℝ) (φ : ℝ × ℝ → ℝ) :
    jointFokkerPlanckScaledRemainder ε α μ δ cBar σ ν P D Pnoise f φ =
      (ε / 2) * ∫ p : (ℝ × ℝ) × (ℝ × ℝ),
        (α ^ 2 * opinionDriftKernel P p.1.1 p.2.1 p.1.2 p.2.2 ^ 2 *
            iteratedDeriv 2 (fun w ↦ φ (w, p.1.2)) p.1.1 +
          μ ^ 2 * (contactLossFun ε μ δ cBar p.1.2 / ε) ^ 2 *
            iteratedDeriv 2 (fun y ↦ φ (p.1.1, y)) p.1.2 -
          2 * μ * α * (contactLossFun ε μ δ cBar p.1.2 / ε) *
            opinionDriftKernel P p.1.1 p.2.1 p.1.2 p.2.2 *
            deriv (fun w ↦ deriv (fun y ↦ φ (w, y)) p.1.2) p.1.1) *
          f p.2.1 p.2.2 * f p.1.1 p.1.2 ∂(stateMeasure.prod stateMeasure) +
      (1 / ε) * ∫ p : (ℝ × ℝ) × (ℝ × ℝ),
        taylorRemainder Pnoise (fun ω ↦ ω.1) (fun ω ↦ ω.2.2.1)
          ε α μ δ cBar σ ν P D p.1.1 p.2.1 p.1.2 p.2.2 φ *
          f p.2.1 p.2.2 * f p.1.1 p.1.2 ∂(stateMeasure.prod stateMeasure) := by rfl

/-- Pointwise $\epsilon$-uniform envelope $|c| \cdot 2|a| e^{|a|}$ bounding
$|L_\epsilon(c) / \epsilon|$ for $\epsilon \in (0, 1]$ and $\mu \in [0, 1]$, where
$a = ((c / \bar c)^{-\delta} - 1) / \delta$. -/
noncomputable def contactLossEnvelope (δ cBar c : ℝ) : ℝ :=
  |c| * (2 * |((c / cBar) ^ (-δ) - 1) / δ| * Real.exp (|((c / cBar) ^ (-δ) - 1) / δ|))

theorem contactLossEnvelope_def (δ cBar c : ℝ) :
    contactLossEnvelope δ cBar c =
      |c| * (2 * |((c / cBar) ^ (-δ) - 1) / δ| * Real.exp (|((c / cBar) ^ (-δ) - 1) / δ|)) := by
  rfl

theorem contactLossEnvelope_nonneg (δ cBar : ℝ) {c : ℝ} :
    0 ≤ contactLossEnvelope δ cBar c := by
  dsimp only [contactLossEnvelope]; positivity

private lemma abs_contactLossFun_div_eps_le {ε μ δ cBar c : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    |contactLossFun ε μ δ cBar c / ε| ≤ contactLossEnvelope δ cBar c := by
  rw [abs_div, abs_of_pos hε0, div_le_iff₀ hε0]
  exact abs_contactLossFun_le hε0 hε1 hμ0 hμ1

private noncomputable def jointOepsBracket (ε α μ δ cBar : ℝ)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ) (φ : ℝ × ℝ → ℝ) (p : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  α ^ 2 * opinionDriftKernel P p.1.1 p.2.1 p.1.2 p.2.2 ^ 2 *
      iteratedDeriv 2 (fun w ↦ φ (w, p.1.2)) p.1.1 +
    μ ^ 2 * (contactLossFun ε μ δ cBar p.1.2 / ε) ^ 2 *
      iteratedDeriv 2 (fun y ↦ φ (p.1.1, y)) p.1.2 -
    2 * μ * α * (contactLossFun ε μ δ cBar p.1.2 / ε) *
      opinionDriftKernel P p.1.1 p.2.1 p.1.2 p.2.2 *
      deriv (fun w ↦ deriv (fun y ↦ φ (w, y)) p.1.2) p.1.1

private noncomputable def jointOepsEnvBracket (α μ δ cBar : ℝ)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ) (φ : ℝ × ℝ → ℝ) (p : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  α ^ 2 * opinionDriftKernel P p.1.1 p.2.1 p.1.2 p.2.2 ^ 2 *
      |iteratedDeriv 2 (fun w ↦ φ (w, p.1.2)) p.1.1| +
    μ ^ 2 * contactLossEnvelope δ cBar p.1.2 ^ 2 *
      |iteratedDeriv 2 (fun y ↦ φ (p.1.1, y)) p.1.2| +
    2 * |μ * α| * contactLossEnvelope δ cBar p.1.2 *
      |opinionDriftKernel P p.1.1 p.2.1 p.1.2 p.2.2| *
      |deriv (fun w ↦ deriv (fun y ↦ φ (w, y)) p.1.2) p.1.1|

private lemma integrable_prod_mul' {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SigmaFinite ν]
    {g₁ : α → ℝ} {g₂ : β → ℝ} (hg₁ : Integrable g₁ μ) (hg₂ : Integrable g₂ ν) :
    Integrable (fun p : α × β ↦ g₁ p.1 * g₂ p.2) (μ.prod ν) := by
  have hm : AEStronglyMeasurable (fun p : α × β ↦ g₁ p.1 * g₂ p.2) (μ.prod ν) :=
    (hg₁.aestronglyMeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst).mul
      (hg₂.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd)
  rw [integrable_prod_iff hm]
  refine ⟨ae_of_all _ fun x ↦ hg₂.const_mul (g₁ x), ?_⟩
  have heq : (fun x ↦ ∫ y, ‖g₁ x * g₂ y‖ ∂ν) = fun x ↦ ‖g₁ x‖ * ∫ y, ‖g₂ y‖ ∂ν := by
    ext x; simp_rw [norm_mul, integral_const_mul]
  rw [heq]
  exact hg₁.norm.mul_const _

private lemma scaledJointBoltzmannWeakRHS_eq_single_gain_loss (ε α μ δ cBar : ℝ)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ) (D : ℝ → ℝ → ℝ)
    (Pnoise : Measure (ℝ × ℝ × ℝ × ℝ)) (f : ℝ → ℝ → ℝ) (φ : ℝ × ℝ → ℝ)
    (hSymm : Pnoise.map (fun ω ↦ (ω.2.1, ω.1, ω.2.2.2, ω.2.2.1)) = Pnoise)
    (hIntZ : ∀ ω : ℝ × ℝ × ℝ × ℝ, Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
      (φ (opinionPost (ε * α) P D p.1.1 p.2.1 p.1.2 p.2.2 ω.1,
            rescaledContactPost ε μ δ cBar p.1.2 ω.2.2.1) -
        φ p.1) * f p.2.1 p.2.2 * f p.1.1 p.1.2) (stateMeasure.prod stateMeasure))
    (hIntΩ : Integrable (fun ω ↦ ∫ z, (∫ zStar,
      (φ (opinionPost (ε * α) P D z.1 zStar.1 z.2 zStar.2 ω.1,
            rescaledContactPost ε μ δ cBar z.2 ω.2.2.1) -
        φ z) * f zStar.1 zStar.2 * f z.1 z.2 ∂stateMeasure) ∂stateMeasure) Pnoise) :
    scaledJointBoltzmannWeakRHS ε α μ δ cBar P D Pnoise f φ =
      ∫ ω, (∫ z, (∫ zStar,
        (φ (opinionPost (ε * α) P D z.1 zStar.1 z.2 zStar.2 ω.1,
              rescaledContactPost ε μ δ cBar z.2 ω.2.2.1) -
          φ z) * f zStar.1 zStar.2 * f z.1 z.2 ∂stateMeasure) ∂stateMeasure) ∂Pnoise := by
  have : SigmaFinite stateMeasure := by rw [stateMeasure_def]; infer_instance
  set σSwap : ℝ × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ × ℝ := fun ω ↦ (ω.2.1, ω.1, ω.2.2.2, ω.2.2.1)
  have hMeasSwap : Measurable σSwap := by fun_prop
  set G : (ℝ × ℝ × ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun ω z zStar ↦
    (φ (opinionPost (ε * α) P D z.1 zStar.1 z.2 zStar.2 ω.1,
          rescaledContactPost ε μ δ cBar z.2 ω.2.2.1) - φ z) *
      f zStar.1 zStar.2 * f z.1 z.2
  set I : (ℝ × ℝ × ℝ × ℝ) → ℝ := fun ω ↦ ∫ z, (∫ zStar, G ω z zStar ∂stateMeasure) ∂stateMeasure
  have hInner : ∀ ω,
      ∫ z, (∫ zStar,
        (φ (opinionPost (ε * α) P D z.1 zStar.1 z.2 zStar.2 ω.1,
              rescaledContactPost ε μ δ cBar z.2 ω.2.2.1) +
          φ (opinionPostPartner (ε * α) P D z.1 zStar.1 z.2 zStar.2 ω.2.1,
              rescaledContactPost ε μ δ cBar zStar.2 ω.2.2.2) -
          φ z - φ zStar) * f zStar.1 zStar.2 * f z.1 z.2 ∂stateMeasure) ∂stateMeasure =
        I ω + I (σSwap ω) := by
    intro ω
    have hInt1 : Integrable (Function.uncurry (G ω)) (stateMeasure.prod stateMeasure) := hIntZ ω
    have hInt2 : Integrable (Function.uncurry fun z zStar ↦ G (σSwap ω) zStar z)
        (stateMeasure.prod stateMeasure) :=
      Measure.measurePreserving_swap.integrable_comp_of_integrable (hIntZ (σSwap ω))
    have hcongr : (fun z ↦ ∫ zStar,
        (φ (opinionPost (ε * α) P D z.1 zStar.1 z.2 zStar.2 ω.1,
              rescaledContactPost ε μ δ cBar z.2 ω.2.2.1) +
          φ (opinionPostPartner (ε * α) P D z.1 zStar.1 z.2 zStar.2 ω.2.1,
              rescaledContactPost ε μ δ cBar zStar.2 ω.2.2.2) -
          φ z - φ zStar) * f zStar.1 zStar.2 * f z.1 z.2 ∂stateMeasure) =ᵐ[stateMeasure]
        fun z ↦ (∫ zStar, G ω z zStar ∂stateMeasure) +
          (∫ zStar, G (σSwap ω) zStar z ∂stateMeasure) := by
      filter_upwards [hInt1.prod_right_ae, hInt2.prod_right_ae] with z hz1 hz2
      have hpt : ∀ zStar,
          (φ (opinionPost (ε * α) P D z.1 zStar.1 z.2 zStar.2 ω.1,
                rescaledContactPost ε μ δ cBar z.2 ω.2.2.1) +
            φ (opinionPostPartner (ε * α) P D z.1 zStar.1 z.2 zStar.2 ω.2.1,
                rescaledContactPost ε μ δ cBar zStar.2 ω.2.2.2) -
            φ z - φ zStar) * f zStar.1 zStar.2 * f z.1 z.2 =
          G ω z zStar + G (σSwap ω) zStar z := fun zStar ↦ by
        rw [opinionPostPartner_eq_opinionPost]; dsimp only [G, σSwap]; ring
      simp_rw [hpt]; exact integral_add hz1 hz2
    rw [integral_congr_ae hcongr,
      integral_add (f := fun z ↦ ∫ zStar, G ω z zStar ∂stateMeasure)
        (g := fun z ↦ ∫ zStar, G (σSwap ω) zStar z ∂stateMeasure)
        hInt1.integral_prod_left hInt2.integral_prod_left,
      integral_integral_swap hInt2]
  rw [scaledJointBoltzmannWeakRHS_def]
  simp_rw [hInner]
  have hPres : MeasurePreserving σSwap Pnoise Pnoise := ⟨hMeasSwap, hSymm⟩
  have hMapEq : ∫ ω, I (σSwap ω) ∂Pnoise = ∫ ω, I ω ∂Pnoise := by
    have hmap := integral_map hMeasSwap.aemeasurable
      (show AEStronglyMeasurable I (Pnoise.map σSwap) by
        rw [hSymm]; exact hIntΩ.aestronglyMeasurable)
    linarith [show ∫ x, I x ∂(Pnoise.map σSwap) = ∫ x, I x ∂Pnoise by rw [hSymm]]
  rw [integral_add (f := I) (g := fun ω ↦ I (σSwap ω)) hIntΩ
    (hPres.integrable_comp_of_integrable hIntΩ), hMapEq]
  dsimp only [I, G]; ring

/-- Outer-integral decomposition (Eqs. (3.36)–(3.37) of `arxiv_v2.tex`) expressing the scaled
weak Boltzmann operator $\frac{1}{\epsilon} Q_\epsilon(f, f)(\varphi)$ as the pre-limit weak
Fokker–Planck operator plus the integrated remainder $\mathcal{R}_\epsilon(\varphi)$. -/
theorem scaledJointBoltzmannWeakRHS_div_eps_eq (ε α μ δ cBar σ ν : ℝ)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ) (D : ℝ → ℝ → ℝ)
    (Pnoise : Measure (ℝ × ℝ × ℝ × ℝ)) [IsProbabilityMeasure Pnoise]
    (f : ℝ → ℝ → ℝ) (φ : ℝ × ℝ → ℝ) (hε : ε ≠ 0)
    (hSymm : Pnoise.map (fun ω ↦ (ω.2.1, ω.1, ω.2.2.2, ω.2.2.1)) = Pnoise)
    (hIntF : Integrable (fun z : ℝ × ℝ ↦ f z.1 z.2) stateMeasure)
    (hMass : ∫ zStar : ℝ × ℝ, f zStar.1 zStar.2 ∂stateMeasure = 1)
    (hIntZ : ∀ ω : ℝ × ℝ × ℝ × ℝ, Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
      (φ (opinionPost (ε * α) P D p.1.1 p.2.1 p.1.2 p.2.2 ω.1,
            rescaledContactPost ε μ δ cBar p.1.2 ω.2.2.1) -
        φ p.1) * f p.2.1 p.2.2 * f p.1.1 p.1.2) (stateMeasure.prod stateMeasure))
    (hIntProd : Integrable (fun q : (ℝ × ℝ × ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) ↦
      (φ (opinionPost (ε * α) P D q.2.1.1 q.2.2.1 q.2.1.2 q.2.2.2 q.1.1,
            rescaledContactPost ε μ δ cBar q.2.1.2 q.1.2.2.1) -
        φ q.2.1) * f q.2.2.1 q.2.2.2 * f q.2.1.1 q.2.1.2)
      (Pnoise.prod (stateMeasure.prod stateMeasure)))
    (hIntDrift : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
      (α * opinionDriftKernel P p.1.1 p.2.1 p.1.2 p.2.2 *
        deriv (fun w ↦ φ (w, p.1.2)) p.1.1) * f p.2.1 p.2.2 * f p.1.1 p.1.2)
      (stateMeasure.prod stateMeasure))
    (hIntLocal : Integrable (fun z : ℝ × ℝ ↦
      (-μ * (contactLossFun ε μ δ cBar z.2 / ε) * deriv (fun y ↦ φ (z.1, y)) z.2 +
        (1 / 2) * σ ^ 2 * D z.1 z.2 ^ 2 * iteratedDeriv 2 (fun w ↦ φ (w, z.2)) z.1 +
        (1 / 2) * ν ^ 2 * z.2 ^ 2 * iteratedDeriv 2 (fun y ↦ φ (z.1, y)) z.2) *
      f z.1 z.2) stateMeasure)
    (hIntOeps : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
      (α ^ 2 * opinionDriftKernel P p.1.1 p.2.1 p.1.2 p.2.2 ^ 2 *
          iteratedDeriv 2 (fun w ↦ φ (w, p.1.2)) p.1.1 +
        μ ^ 2 * (contactLossFun ε μ δ cBar p.1.2 / ε) ^ 2 *
          iteratedDeriv 2 (fun y ↦ φ (p.1.1, y)) p.1.2 -
        2 * μ * α * (contactLossFun ε μ δ cBar p.1.2 / ε) *
          opinionDriftKernel P p.1.1 p.2.1 p.1.2 p.2.2 *
          deriv (fun w ↦ deriv (fun y ↦ φ (w, y)) p.1.2) p.1.1) *
        f p.2.1 p.2.2 * f p.1.1 p.1.2) (stateMeasure.prod stateMeasure)) :
    scaledJointBoltzmannWeakRHS ε α μ δ cBar P D Pnoise f φ / ε =
      jointFokkerPlanckWeakPreLimitRHS ε α μ δ cBar σ ν P D f φ +
        jointFokkerPlanckScaledRemainder ε α μ δ cBar σ ν P D Pnoise f φ := by
  have : SigmaFinite stateMeasure := by rw [stateMeasure_def]; infer_instance
  let G : (ℝ × ℝ × ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun ω z zStar ↦
    (φ (opinionPost (ε * α) P D z.1 zStar.1 z.2 zStar.2 ω.1,
          rescaledContactPost ε μ δ cBar z.2 ω.2.2.1) - φ z) *
      f zStar.1 zStar.2 * f z.1 z.2
  have hIntΩ : Integrable (fun ω ↦ ∫ z, (∫ zStar, G ω z zStar ∂stateMeasure) ∂stateMeasure)
      Pnoise := by
    refine hIntProd.integral_prod_left.congr (ae_of_all _ fun ω ↦ ?_)
    exact integral_prod (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ G ω p.1 p.2) (hIntZ ω)
  have hSingle := scaledJointBoltzmannWeakRHS_eq_single_gain_loss ε α μ δ cBar P D Pnoise f φ
    hSymm hIntZ hIntΩ
  have hSwap : scaledJointBoltzmannWeakRHS ε α μ δ cBar P D Pnoise f φ =
      ∫ p : (ℝ × ℝ) × (ℝ × ℝ), (∫ ω, G ω p.1 p.2 ∂Pnoise) ∂(stateMeasure.prod stateMeasure) := by
    rw [hSingle]
    have hEqω : (fun ω ↦ ∫ z, (∫ zStar, G ω z zStar ∂stateMeasure) ∂stateMeasure) =
        fun ω ↦ ∫ p : (ℝ × ℝ) × (ℝ × ℝ), G ω p.1 p.2 ∂(stateMeasure.prod stateMeasure) :=
      funext fun ω ↦ (integral_prod (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ G ω p.1 p.2) (hIntZ ω)).symm
    rw [hEqω]
    exact integral_integral_swap hIntProd
  let preDrift : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun p ↦
    (α * opinionDriftKernel P p.1.1 p.2.1 p.1.2 p.2.2 *
      deriv (fun w ↦ φ (w, p.1.2)) p.1.1) * f p.2.1 p.2.2 * f p.1.1 p.1.2
  let locZ : ℝ × ℝ → ℝ := fun z ↦
    (-μ * (contactLossFun ε μ δ cBar z.2 / ε) * deriv (fun y ↦ φ (z.1, y)) z.2 +
      (1 / 2) * σ ^ 2 * D z.1 z.2 ^ 2 * iteratedDeriv 2 (fun w ↦ φ (w, z.2)) z.1 +
      (1 / 2) * ν ^ 2 * z.2 ^ 2 * iteratedDeriv 2 (fun y ↦ φ (z.1, y)) z.2) * f z.1 z.2
  let preLoc : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun p ↦ locZ p.1 * f p.2.1 p.2.2
  let oepsTerm : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun p ↦
    jointOepsBracket ε α μ δ cBar P φ p * f p.2.1 p.2.2 * f p.1.1 p.1.2
  let remTerm : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun p ↦
    taylorRemainder Pnoise (fun ω ↦ ω.1) (fun ω ↦ ω.2.2.1)
      ε α μ δ cBar σ ν P D p.1.1 p.2.1 p.1.2 p.2.2 φ * f p.2.1 p.2.2 * f p.1.1 p.1.2
  have hPreLoc_int : Integrable preLoc (stateMeasure.prod stateMeasure) :=
    integrable_prod_mul' hIntLocal hIntF
  have hTot_int : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
      (1 / ε) * ∫ ω, G ω p.1 p.2 ∂Pnoise) (stateMeasure.prod stateMeasure) :=
    hIntProd.integral_prod_right.const_mul (1 / ε)
  have hSplit_pt : ∀ p : (ℝ × ℝ) × (ℝ × ℝ),
      (1 / ε) * ∫ ω, G ω p.1 p.2 ∂Pnoise =
        ((preDrift p + preLoc p) + (ε / 2) * oepsTerm p) + (1 / ε) * remTerm p := by
    intro p
    have hω_eq : (∫ ω, G ω p.1 p.2 ∂Pnoise) =
        (expectedTaylorMain ε α μ δ cBar σ ν P D p.1.1 p.2.1 p.1.2 p.2.2 φ +
          taylorRemainder Pnoise (fun ω ↦ ω.1) (fun ω ↦ ω.2.2.1)
            ε α μ δ cBar σ ν P D p.1.1 p.2.1 p.1.2 p.2.2 φ) *
          (f p.2.1 p.2.2 * f p.1.1 p.1.2) := by
      have hG : (fun ω ↦ G ω p.1 p.2) = fun ω ↦
          (φ (opinionPost (ε * α) P D p.1.1 p.2.1 p.1.2 p.2.2 ω.1,
                rescaledContactPost ε μ δ cBar p.1.2 ω.2.2.1) - φ p.1) *
            (f p.2.1 p.2.2 * f p.1.1 p.1.2) := funext fun ω ↦ by dsimp only [G]; ring
      rw [hG, integral_mul_const, taylorRemainder_def]; ring
    rw [hω_eq, expectedTaylorMain_def]
    dsimp only [preDrift, preLoc, locZ, oepsTerm, jointOepsBracket, remTerm]
    field_simp [hε]; ring
  have h1 : Integrable (fun p ↦ preDrift p + preLoc p) (stateMeasure.prod stateMeasure) :=
    hIntDrift.add hPreLoc_int
  have hOeps_int : Integrable oepsTerm (stateMeasure.prod stateMeasure) := hIntOeps
  have h12 : Integrable (fun p ↦ (preDrift p + preLoc p) + (ε / 2) * oepsTerm p)
      (stateMeasure.prod stateMeasure) :=
    h1.add (hOeps_int.const_mul (ε / 2))
  have hRem_int : Integrable (fun p ↦ (1 / ε) * remTerm p) (stateMeasure.prod stateMeasure) := by
    refine (hTot_int.sub h12).congr (ae_of_all _ fun p ↦ ?_)
    dsimp only [Pi.sub_apply]
    rw [hSplit_pt p]; ring
  have hDiv_eq : scaledJointBoltzmannWeakRHS ε α μ δ cBar P D Pnoise f φ / ε =
      (∫ p, preDrift p ∂(stateMeasure.prod stateMeasure) +
        ∫ p, preLoc p ∂(stateMeasure.prod stateMeasure)) +
        ((ε / 2) * ∫ p, oepsTerm p ∂(stateMeasure.prod stateMeasure) +
          (1 / ε) * ∫ p, remTerm p ∂(stateMeasure.prod stateMeasure)) := by
    rw [hSwap, div_eq_inv_mul, one_div, ← integral_const_mul]
    have hEqfn : (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ ε⁻¹ * ∫ ω, G ω p.1 p.2 ∂Pnoise) =
        fun p ↦ ((preDrift p + preLoc p) + (ε / 2) * oepsTerm p) + (1 / ε) * remTerm p :=
      funext fun p ↦ by rw [← one_div, hSplit_pt p]
    rw [hEqfn, integral_add h12 hRem_int,
      integral_add h1 (hOeps_int.const_mul (ε / 2)),
      integral_add hIntDrift hPreLoc_int,
      integral_const_mul, integral_const_mul]
    dsimp only [preDrift]; simp only [one_div]; ring
  have hDrift_eq : ∫ p, preDrift p ∂(stateMeasure.prod stateMeasure) =
      ∫ z, (nonlocalOpinionDrift α P f z.1 z.2 * deriv (fun w ↦ φ (w, z.2)) z.1) *
        f z.1 z.2 ∂stateMeasure := by
    rw [integral_prod _ hIntDrift]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    have hinner : (fun zStar : ℝ × ℝ ↦
        (α * opinionDriftKernel P z.1 zStar.1 z.2 zStar.2 *
          deriv (fun w ↦ φ (w, z.2)) z.1) * f zStar.1 zStar.2 * f z.1 z.2) = fun zStar ↦
        (opinionDriftKernel P z.1 zStar.1 z.2 zStar.2 * f zStar.1 zStar.2) *
          (α * deriv (fun w ↦ φ (w, z.2)) z.1 * f z.1 z.2) :=
      funext fun zStar ↦ by ring
    dsimp only; rw [hinner, integral_mul_const, nonlocalOpinionDrift_def]; ring
  have hPreLoc_eq : ∫ p, preLoc p ∂(stateMeasure.prod stateMeasure) =
      ∫ z, locZ z ∂stateMeasure := by
    dsimp only [preLoc]
    rw [integral_prod_mul (f := locZ) (g := fun zStar : ℝ × ℝ ↦ f zStar.1 zStar.2),
      hMass, mul_one]
  have hDriftZ_int : Integrable (fun z : ℝ × ℝ ↦
      (nonlocalOpinionDrift α P f z.1 z.2 * deriv (fun w ↦ φ (w, z.2)) z.1) *
        f z.1 z.2) stateMeasure := by
    refine hIntDrift.integral_prod_left.congr (ae_of_all _ fun z ↦ ?_)
    have hinner : (fun zStar : ℝ × ℝ ↦
        (α * opinionDriftKernel P z.1 zStar.1 z.2 zStar.2 *
          deriv (fun w ↦ φ (w, z.2)) z.1) * f zStar.1 zStar.2 * f z.1 z.2) = fun zStar ↦
        (opinionDriftKernel P z.1 zStar.1 z.2 zStar.2 * f zStar.1 zStar.2) *
          (α * deriv (fun w ↦ φ (w, z.2)) z.1 * f z.1 z.2) :=
      funext fun zStar ↦ by ring
    dsimp only; rw [hinner, integral_mul_const, nonlocalOpinionDrift_def]; ring
  have hPre_eq : ∫ p, preDrift p ∂(stateMeasure.prod stateMeasure) +
      ∫ p, preLoc p ∂(stateMeasure.prod stateMeasure) =
      jointFokkerPlanckWeakPreLimitRHS ε α μ δ cBar σ ν P D f φ := by
    rw [hDrift_eq, hPreLoc_eq, ← integral_add hDriftZ_int hIntLocal,
      jointFokkerPlanckWeakPreLimitRHS_def]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only [locZ]; ring
  rw [hDiv_eq, hPre_eq, jointFokkerPlanckScaledRemainder_def]
  rfl

private lemma tendsto_taylorRemainder_div_eps_family {Ω : Type*} [MeasurableSpace Ω]
    {Pprob : ℝ → Measure Ω} [∀ ε, IsProbabilityMeasure (Pprob ε)]
    {ξ η : Ω → ℝ} {α μ δ cBar σ ν M Cξ Cη : ℝ}
    {P : ℝ → ℝ → ℝ → ℝ → ℝ} {D : ℝ → ℝ → ℝ} {v vStar c cStar : ℝ} {φ : ℝ × ℝ → ℝ}
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hM : 0 ≤ M)
    (hφ : ContDiff ℝ 3 φ) (hB : ∀ z, ‖iteratedFDeriv ℝ 3 φ z‖ ≤ M)
    (hIntφ : ∀ ε ∈ Ioc (0 : ℝ) 1, Integrable (fun ω ↦
      φ (opinionPost (ε * α) P D v vStar c cStar (ξ ω),
         rescaledContactPost ε μ δ cBar c (η ω)) - φ (v, c)) (Pprob ε))
    (hIndep : ∀ ε ∈ Ioc (0 : ℝ) 1, IndepFun ξ η (Pprob ε))
    (hξLp : ∀ ε ∈ Ioc (0 : ℝ) 1, MemLp ξ 3 (Pprob ε))
    (hηLp : ∀ ε ∈ Ioc (0 : ℝ) 1, MemLp η 3 (Pprob ε))
    (hξ1 : ∀ ε ∈ Ioc (0 : ℝ) 1, ∫ ω, ξ ω ∂(Pprob ε) = 0)
    (hξ2 : ∀ ε ∈ Ioc (0 : ℝ) 1, ∫ ω, ξ ω ^ 2 ∂(Pprob ε) = ε * σ ^ 2)
    (hξ3 : ∀ ε ∈ Ioc (0 : ℝ) 1, ∫ ω, |ξ ω| ^ 3 ∂(Pprob ε) ≤ Cξ * ε ^ (3 / 2 : ℝ))
    (hη1 : ∀ ε ∈ Ioc (0 : ℝ) 1, ∫ ω, η ω ∂(Pprob ε) = 0)
    (hη2 : ∀ ε ∈ Ioc (0 : ℝ) 1, ∫ ω, η ω ^ 2 ∂(Pprob ε) = ε * ν ^ 2)
    (hη3 : ∀ ε ∈ Ioc (0 : ℝ) 1, ∫ ω, |η ω| ^ 3 ∂(Pprob ε) ≤ Cη * ε ^ (3 / 2 : ℝ)) :
    Tendsto (fun ε ↦ taylorRemainder (Pprob ε) ξ η ε α μ δ cBar σ ν P D v vStar c cStar φ / ε)
      (𝓝[>] 0) (𝓝 0) := by
  let K : ℝ := 8 * M * ((|α * opinionDriftKernel P v vStar c cStar| +
    μ * contactLossEnvelope δ cBar c) ^ 3 + |D v c| ^ 3 * Cξ + |c| ^ 3 * Cη)
  have hK_lim : Tendsto (fun ε : ℝ ↦ K * ε ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun ε : ℝ ↦ ε ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) :=
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).rpow_const_nhds_zero (by norm_num)
    simpa using tendsto_const_nhds.mul h0
  have hK_neg : Tendsto (fun ε : ℝ ↦ -(K * ε ^ (1 / 2 : ℝ))) (𝓝[>] 0) (𝓝 0) := by
    simpa using hK_lim.neg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hK_neg hK_lim ?_ ?_
  · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε hε
    have hbd := abs_taylorRemainder_le (Pprob ε) hε.1 hε.2 hμ0 hμ1 hM hφ hB
      (hIntφ ε hε) (hIndep ε hε) (hξLp ε hε) (hηLp ε hε) (hξ1 ε hε) (hξ2 ε hε) (hξ3 ε hε)
      (hη1 ε hε) (hη2 ε hε) (hη3 ε hε)
    have hdiv : |taylorRemainder (Pprob ε) ξ η ε α μ δ cBar σ ν P D v vStar c cStar φ / ε| ≤
        K * ε ^ (1 / 2 : ℝ) := by
      rw [abs_div, abs_of_pos hε.1, div_le_iff₀ hε.1]
      refine hbd.trans_eq ?_
      rw [mul_assoc K (ε ^ (1 / 2 : ℝ)) ε, ← Real.rpow_add_one hε.1.ne',
        show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num]
      rfl
    exact (abs_le.mp hdiv).1
  · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε hε
    have hbd := abs_taylorRemainder_le (Pprob ε) hε.1 hε.2 hμ0 hμ1 hM hφ hB
      (hIntφ ε hε) (hIndep ε hε) (hξLp ε hε) (hηLp ε hε) (hξ1 ε hε) (hξ2 ε hε) (hξ3 ε hε)
      (hη1 ε hε) (hη2 ε hε) (hη3 ε hε)
    rw [abs_le] at hbd
    rw [div_le_iff₀ hε.1]
    refine hbd.2.trans_eq ?_
    rw [mul_assoc K (ε ^ (1 / 2 : ℝ)) ε, ← Real.rpow_add_one hε.1.ne',
      show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num]
    rfl

private lemma abs_oeps_bracket_le {α μ L Lenv E dvv dcc dvc : ℝ} (hL : |L| ≤ Lenv) :
    |α ^ 2 * E ^ 2 * dvv + μ ^ 2 * L ^ 2 * dcc - 2 * μ * α * L * E * dvc| ≤
      α ^ 2 * E ^ 2 * |dvv| + μ ^ 2 * Lenv ^ 2 * |dcc| +
        2 * |μ * α| * Lenv * |E| * |dvc| := by
  have hL_nn : 0 ≤ Lenv := (abs_nonneg _).trans hL
  have htri := abs_sub (α ^ 2 * E ^ 2 * dvv + μ ^ 2 * L ^ 2 * dcc) (2 * μ * α * L * E * dvc)
  have htri1 := abs_add_le (α ^ 2 * E ^ 2 * dvv) (μ ^ 2 * L ^ 2 * dcc)
  have ha1 : |α ^ 2 * E ^ 2 * dvv| = α ^ 2 * E ^ 2 * |dvv| := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
  have ha2 : |μ ^ 2 * L ^ 2 * dcc| ≤ μ ^ 2 * Lenv ^ 2 * |dcc| := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _), abs_pow]
    gcongr
  have ha3 : |2 * μ * α * L * E * dvc| ≤ 2 * |μ * α| * Lenv * |E| * |dvc| := by
    rw [show 2 * μ * α * L * E * dvc = (2 * (μ * α)) * L * E * dvc by ring,
      abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    gcongr
  linarith

/-- Vanishing of the integrated grazing-collision remainder $\mathcal{R}_\epsilon(\varphi) \to 0$
as $\epsilon \to 0^+$ outside the state-space integral against
$f_\epsilon(v, c) f_\epsilon(v_*, c_*)$ (Eqs. (3.37)–(3.39) of `arxiv_v2.tex`). -/
theorem tendsto_jointFokkerPlanckScaledRemainder_zero {α μ δ cBar σ ν M Cξ Cη : ℝ}
    {P : ℝ → ℝ → ℝ → ℝ → ℝ} {D : ℝ → ℝ → ℝ}
    {Pnoise : ℝ → Measure (ℝ × ℝ × ℝ × ℝ)} [∀ ε, IsProbabilityMeasure (Pnoise ε)]
    {fε : ℝ → ℝ → ℝ → ℝ} {Fenv : ℝ × ℝ → ℝ} {φ : ℝ × ℝ → ℝ}
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hM : 0 ≤ M)
    (hφ : ContDiff ℝ 3 φ) (hB : ∀ z, ‖iteratedFDeriv ℝ 3 φ z‖ ≤ M)
    (hIntφ_pt : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ z zStar : ℝ × ℝ,
      Integrable (fun ω ↦ φ (opinionPost (ε * α) P D z.1 zStar.1 z.2 zStar.2 ω.1,
        rescaledContactPost ε μ δ cBar z.2 ω.2.2.1) - φ z) (Pnoise ε))
    (hIndep : ∀ ε ∈ Ioc (0 : ℝ) 1,
      IndepFun (fun ω : ℝ × ℝ × ℝ × ℝ ↦ ω.1) (fun ω : ℝ × ℝ × ℝ × ℝ ↦ ω.2.2.1) (Pnoise ε))
    (hξLp : ∀ ε ∈ Ioc (0 : ℝ) 1, MemLp (fun ω : ℝ × ℝ × ℝ × ℝ ↦ ω.1) 3 (Pnoise ε))
    (hηLp : ∀ ε ∈ Ioc (0 : ℝ) 1, MemLp (fun ω : ℝ × ℝ × ℝ × ℝ ↦ ω.2.2.1) 3 (Pnoise ε))
    (hξ1 : ∀ ε ∈ Ioc (0 : ℝ) 1, ∫ ω, ω.1 ∂(Pnoise ε) = 0)
    (hξ2 : ∀ ε ∈ Ioc (0 : ℝ) 1, ∫ ω, ω.1 ^ 2 ∂(Pnoise ε) = ε * σ ^ 2)
    (hξ3 : ∀ ε ∈ Ioc (0 : ℝ) 1, ∫ ω, |ω.1| ^ 3 ∂(Pnoise ε) ≤ Cξ * ε ^ (3 / 2 : ℝ))
    (hη1 : ∀ ε ∈ Ioc (0 : ℝ) 1, ∫ ω, ω.2.2.1 ∂(Pnoise ε) = 0)
    (hη2 : ∀ ε ∈ Ioc (0 : ℝ) 1, ∫ ω, ω.2.2.1 ^ 2 ∂(Pnoise ε) = ε * ν ^ 2)
    (hη3 : ∀ ε ∈ Ioc (0 : ℝ) 1, ∫ ω, |ω.2.2.1| ^ 3 ∂(Pnoise ε) ≤ Cη * ε ^ (3 / 2 : ℝ))
    (hf_dom : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ z : ℝ × ℝ, |fε ε z.1 z.2| ≤ Fenv z)
    (hAESM_Oeps : ∀ ε ∈ Ioc (0 : ℝ) 1, AEStronglyMeasurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
      (α ^ 2 * opinionDriftKernel P p.1.1 p.2.1 p.1.2 p.2.2 ^ 2 *
          iteratedDeriv 2 (fun w ↦ φ (w, p.1.2)) p.1.1 +
        μ ^ 2 * (contactLossFun ε μ δ cBar p.1.2 / ε) ^ 2 *
          iteratedDeriv 2 (fun y ↦ φ (p.1.1, y)) p.1.2 -
        2 * μ * α * (contactLossFun ε μ δ cBar p.1.2 / ε) *
          opinionDriftKernel P p.1.1 p.2.1 p.1.2 p.2.2 *
          deriv (fun w ↦ deriv (fun y ↦ φ (w, y)) p.1.2) p.1.1) *
        fε ε p.2.1 p.2.2 * fε ε p.1.1 p.1.2) (stateMeasure.prod stateMeasure))
    (hAESM_Rem : ∀ ε ∈ Ioc (0 : ℝ) 1, AEStronglyMeasurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
      taylorRemainder (Pnoise ε) (fun ω ↦ ω.1) (fun ω ↦ ω.2.2.1)
        ε α μ δ cBar σ ν P D p.1.1 p.2.1 p.1.2 p.2.2 φ *
        fε ε p.2.1 p.2.2 * fε ε p.1.1 p.1.2) (stateMeasure.prod stateMeasure))
    (hIntOepsEnv : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
      (1 / 2 : ℝ) * (α ^ 2 * opinionDriftKernel P p.1.1 p.2.1 p.1.2 p.2.2 ^ 2 *
          |iteratedDeriv 2 (fun w ↦ φ (w, p.1.2)) p.1.1| +
        μ ^ 2 * contactLossEnvelope δ cBar p.1.2 ^ 2 *
          |iteratedDeriv 2 (fun y ↦ φ (p.1.1, y)) p.1.2| +
        2 * |μ * α| * contactLossEnvelope δ cBar p.1.2 *
          |opinionDriftKernel P p.1.1 p.2.1 p.1.2 p.2.2| *
          |deriv (fun w ↦ deriv (fun y ↦ φ (w, y)) p.1.2) p.1.1|) *
        Fenv p.2 * Fenv p.1) (stateMeasure.prod stateMeasure))
    (hIntRemEnv : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
      (8 * M * ((|α * opinionDriftKernel P p.1.1 p.2.1 p.1.2 p.2.2| +
          μ * contactLossEnvelope δ cBar p.1.2) ^ 3 +
        |D p.1.1 p.1.2| ^ 3 * Cξ + |p.1.2| ^ 3 * Cη)) *
        Fenv p.2 * Fenv p.1) (stateMeasure.prod stateMeasure)) :
    Tendsto (fun ε ↦ jointFokkerPlanckScaledRemainder ε α μ δ cBar σ ν P D
      (Pnoise ε) (fε ε) φ) (𝓝[>] 0) (𝓝 0) := by
  have hFenv_nn : ∀ z : ℝ × ℝ, 0 ≤ Fenv z := fun z ↦
    (abs_nonneg _).trans (hf_dom 1 (right_mem_Ioc.mpr zero_lt_one) z)
  let G1 : ℝ → (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun ε p ↦
    (ε / 2) * jointOepsBracket ε α μ δ cBar P φ p * fε ε p.2.1 p.2.2 * fε ε p.1.1 p.1.2
  let bound1 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun p ↦
    (1 / 2 : ℝ) * jointOepsEnvBracket α μ δ cBar P φ p * Fenv p.2 * Fenv p.1
  have hG1_pt : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ p : (ℝ × ℝ) × (ℝ × ℝ),
      |G1 ε p| ≤ ε * bound1 p := by
    intro ε hε p
    have hL := abs_contactLossFun_div_eps_le hε.1 hε.2 hμ0 hμ1 (δ := δ) (cBar := cBar)
      (c := p.1.2)
    have hL_nn : 0 ≤ contactLossEnvelope δ cBar p.1.2 := (abs_nonneg _).trans hL
    have hbr : |jointOepsBracket ε α μ δ cBar P φ p| ≤ jointOepsEnvBracket α μ δ cBar P φ p :=
      abs_oeps_bracket_le hL
    have hbr_nn : 0 ≤ jointOepsEnvBracket α μ δ cBar P φ p := by
      dsimp only [jointOepsEnvBracket]; positivity
    have hf1 := hf_dom ε hε p.1
    have hf2 := hf_dom ε hε p.2
    have hf2_nn : 0 ≤ Fenv p.2 := hFenv_nn p.2
    dsimp only [G1, bound1]
    rw [abs_mul, abs_mul, abs_mul, abs_div, abs_of_pos hε.1,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc (ε / 2) * |jointOepsBracket ε α μ δ cBar P φ p| *
          |fε ε p.2.1 p.2.2| * |fε ε p.1.1 p.1.2|
        ≤ (ε / 2) * jointOepsEnvBracket α μ δ cBar P φ p * Fenv p.2 * Fenv p.1 := by
          exact mul_le_mul
            (mul_le_mul
              (mul_le_mul_of_nonneg_left hbr (div_nonneg hε.1.le (by norm_num)))
              hf2 (abs_nonneg _)
              (mul_nonneg (div_nonneg hε.1.le (by norm_num)) hbr_nn))
            hf1 (abs_nonneg _)
            (mul_nonneg (mul_nonneg (div_nonneg hε.1.le (by norm_num)) hbr_nn) hf2_nn)
      _ = ε * ((1 / 2 : ℝ) * jointOepsEnvBracket α μ δ cBar P φ p * Fenv p.2 * Fenv p.1) := by
          ring
  have hG1_lim : Tendsto (fun ε ↦ ∫ p, G1 ε p ∂(stateMeasure.prod stateMeasure))
      (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun ε ↦ ∫ p, G1 ε p ∂(stateMeasure.prod stateMeasure)) (𝓝[>] 0)
        (𝓝 (∫ _ : (ℝ × ℝ) × (ℝ × ℝ), (0 : ℝ) ∂(stateMeasure.prod stateMeasure))) := by
      refine tendsto_integral_filter_of_dominated_convergence bound1 ?_ ?_ hIntOepsEnv ?_
      · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε hε
        have heq : G1 ε = fun p ↦ (ε / 2) *
            (jointOepsBracket ε α μ δ cBar P φ p * fε ε p.2.1 p.2.2 * fε ε p.1.1 p.1.2) :=
          funext fun _ ↦ by dsimp only [G1]; ring
        rw [heq]; exact (hAESM_Oeps ε hε).const_mul (ε / 2)
      · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε hε
        refine ae_of_all _ fun p ↦ ?_
        rw [Real.norm_eq_abs]
        have hL_nn : 0 ≤ contactLossEnvelope δ cBar p.1.2 :=
          (abs_nonneg _).trans (abs_contactLossFun_div_eps_le hε.1 hε.2 hμ0 hμ1)
        have hf1_nn : 0 ≤ Fenv p.1 := hFenv_nn p.1
        have hf2_nn : 0 ≤ Fenv p.2 := hFenv_nn p.2
        have hbn : 0 ≤ bound1 p := by dsimp only [bound1, jointOepsEnvBracket]; positivity
        exact (hG1_pt ε hε p).trans (mul_le_of_le_one_left hbn hε.2)
      · refine ae_of_all _ fun p ↦ ?_
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have h0 : Tendsto (fun ε : ℝ ↦ ε * bound1 p) (𝓝[>] 0) (𝓝 (0 * bound1 p)) :=
          (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul tendsto_const_nhds
        rw [zero_mul] at h0
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
          (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε hε
        rw [Real.norm_eq_abs]; exact hG1_pt ε hε p
    simpa using h0
  let G2 : ℝ → (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun ε p ↦
    (1 / ε) * taylorRemainder (Pnoise ε) (fun ω ↦ ω.1) (fun ω ↦ ω.2.2.1)
      ε α μ δ cBar σ ν P D p.1.1 p.2.1 p.1.2 p.2.2 φ *
      fε ε p.2.1 p.2.2 * fε ε p.1.1 p.1.2
  let bound2 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun p ↦
    (8 * M * ((|α * opinionDriftKernel P p.1.1 p.2.1 p.1.2 p.2.2| +
        μ * contactLossEnvelope δ cBar p.1.2) ^ 3 +
      |D p.1.1 p.1.2| ^ 3 * Cξ + |p.1.2| ^ 3 * Cη)) *
      Fenv p.2 * Fenv p.1
  have hG2_lim : Tendsto (fun ε ↦ ∫ p, G2 ε p ∂(stateMeasure.prod stateMeasure))
      (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun ε ↦ ∫ p, G2 ε p ∂(stateMeasure.prod stateMeasure)) (𝓝[>] 0)
        (𝓝 (∫ _ : (ℝ × ℝ) × (ℝ × ℝ), (0 : ℝ) ∂(stateMeasure.prod stateMeasure))) := by
      refine tendsto_integral_filter_of_dominated_convergence bound2 ?_ ?_ hIntRemEnv ?_
      · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε hε
        have heq : G2 ε = fun p ↦ (1 / ε) *
            (taylorRemainder (Pnoise ε) (fun ω ↦ ω.1) (fun ω ↦ ω.2.2.1)
              ε α μ δ cBar σ ν P D p.1.1 p.2.1 p.1.2 p.2.2 φ *
              fε ε p.2.1 p.2.2 * fε ε p.1.1 p.1.2) := funext fun _ ↦ by dsimp only [G2]; ring
        rw [heq]; exact (hAESM_Rem ε hε).const_mul (1 / ε)
      · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε hε
        refine ae_of_all _ fun p ↦ ?_
        rw [Real.norm_eq_abs]
        have hrem := abs_taylorRemainder_le (Pnoise ε) hε.1 hε.2 hμ0 hμ1 hM hφ hB
          (hIntφ_pt ε hε p.1 p.2) (hIndep ε hε) (hξLp ε hε) (hηLp ε hε)
          (hξ1 ε hε) (hξ2 ε hε) (hξ3 ε hε) (hη1 ε hε) (hη2 ε hε) (hη3 ε hε)
        have hrpow_le : ε ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one hε.1.le hε.2 (by norm_num)
        have hK_nn : 0 ≤ 8 * M * ((|α * opinionDriftKernel P p.1.1 p.2.1 p.1.2 p.2.2| +
            μ * contactLossEnvelope δ cBar p.1.2) ^ 3 +
            |D p.1.1 p.1.2| ^ 3 * Cξ + |p.1.2| ^ 3 * Cη) := by
          have hrpow_pos : 0 < ε ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hε.1 _
          exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hrem) hrpow_pos
        have hdiv_le : |taylorRemainder (Pnoise ε) (fun ω ↦ ω.1) (fun ω ↦ ω.2.2.1)
            ε α μ δ cBar σ ν P D p.1.1 p.2.1 p.1.2 p.2.2 φ / ε| ≤
            8 * M * ((|α * opinionDriftKernel P p.1.1 p.2.1 p.1.2 p.2.2| +
              μ * contactLossEnvelope δ cBar p.1.2) ^ 3 +
              |D p.1.1 p.1.2| ^ 3 * Cξ + |p.1.2| ^ 3 * Cη) := by
          rw [abs_div, abs_of_pos hε.1, div_le_iff₀ hε.1]
          refine hrem.trans ?_
          calc (8 * M * ((|α * opinionDriftKernel P p.1.1 p.2.1 p.1.2 p.2.2| +
                μ * contactLossEnvelope δ cBar p.1.2) ^ 3 +
                |D p.1.1 p.1.2| ^ 3 * Cξ + |p.1.2| ^ 3 * Cη)) * ε ^ (3 / 2 : ℝ)
              = (8 * M * ((|α * opinionDriftKernel P p.1.1 p.2.1 p.1.2 p.2.2| +
                  μ * contactLossEnvelope δ cBar p.1.2) ^ 3 +
                  |D p.1.1 p.1.2| ^ 3 * Cξ + |p.1.2| ^ 3 * Cη)) * ε ^ (1 / 2 : ℝ) * ε := by
                rw [mul_assoc _ (ε ^ (1 / 2 : ℝ)) ε, ← Real.rpow_add_one hε.1.ne',
                  show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num]
            _ ≤ (8 * M * ((|α * opinionDriftKernel P p.1.1 p.2.1 p.1.2 p.2.2| +
                  μ * contactLossEnvelope δ cBar p.1.2) ^ 3 +
                  |D p.1.1 p.1.2| ^ 3 * Cξ + |p.1.2| ^ 3 * Cη)) * 1 * ε := by
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hrpow_le hK_nn) hε.1.le
            _ = _ := by rw [mul_one]
        have hf1 := hf_dom ε hε p.1
        have hf2 := hf_dom ε hε p.2
        have hf2_nn : 0 ≤ Fenv p.2 := hFenv_nn p.2
        dsimp only [G2, bound2]
        rw [show (1 / ε) * taylorRemainder (Pnoise ε) (fun ω ↦ ω.1) (fun ω ↦ ω.2.2.1)
            ε α μ δ cBar σ ν P D p.1.1 p.2.1 p.1.2 p.2.2 φ * fε ε p.2.1 p.2.2 *
            fε ε p.1.1 p.1.2 =
            (taylorRemainder (Pnoise ε) (fun ω ↦ ω.1) (fun ω ↦ ω.2.2.1)
              ε α μ δ cBar σ ν P D p.1.1 p.2.1 p.1.2 p.2.2 φ / ε) *
              fε ε p.2.1 p.2.2 * fε ε p.1.1 p.1.2 by ring,
          abs_mul, abs_mul]
        exact mul_le_mul (mul_le_mul hdiv_le hf2 (abs_nonneg _) hK_nn) hf1 (abs_nonneg _)
          (mul_nonneg hK_nn hf2_nn)
      · refine ae_of_all _ fun p ↦ ?_
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hrem_lim : Tendsto (fun ε ↦
            taylorRemainder (Pnoise ε) (fun ω ↦ ω.1) (fun ω ↦ ω.2.2.1)
              ε α μ δ cBar σ ν P D p.1.1 p.2.1 p.1.2 p.2.2 φ / ε) (𝓝[>] 0) (𝓝 0) :=
          tendsto_taylorRemainder_div_eps_family hμ0 hμ1 hM hφ hB
            (fun ε hε ↦ hIntφ_pt ε hε p.1 p.2) hIndep hξLp hηLp hξ1 hξ2 hξ3 hη1 hη2 hη3
        have hbd : Tendsto (fun ε ↦ |taylorRemainder (Pnoise ε) (fun ω ↦ ω.1) (fun ω ↦ ω.2.2.1)
            ε α μ δ cBar σ ν P D p.1.1 p.2.1 p.1.2 p.2.2 φ / ε| * Fenv p.2 * Fenv p.1)
            (𝓝[>] 0) (𝓝 0) := by
          simpa only [abs_zero, zero_mul] using
            (hrem_lim.abs.mul_const (Fenv p.2)).mul_const (Fenv p.1)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbd
          (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε hε
        dsimp only [G2]
        rw [Real.norm_eq_abs, show (1 / ε) * taylorRemainder (Pnoise ε) (fun ω ↦ ω.1)
            (fun ω ↦ ω.2.2.1) ε α μ δ cBar σ ν P D p.1.1 p.2.1 p.1.2 p.2.2 φ *
            fε ε p.2.1 p.2.2 * fε ε p.1.1 p.1.2 =
            (taylorRemainder (Pnoise ε) (fun ω ↦ ω.1) (fun ω ↦ ω.2.2.1)
              ε α μ δ cBar σ ν P D p.1.1 p.2.1 p.1.2 p.2.2 φ / ε) *
              fε ε p.2.1 p.2.2 * fε ε p.1.1 p.1.2 by ring,
          abs_mul, abs_mul]
        have hf1 := hf_dom ε hε p.1
        have hf2 := hf_dom ε hε p.2
        have hf2_nn : 0 ≤ Fenv p.2 := hFenv_nn p.2
        exact mul_le_mul (mul_le_mul_of_nonneg_left hf2 (abs_nonneg _)) hf1 (abs_nonneg _)
          (mul_nonneg (abs_nonneg _) hf2_nn)
    simpa using h0
  have hsum := hG1_lim.add hG2_lim
  rw [add_zero] at hsum
  refine hsum.congr fun ε ↦ ?_
  rw [jointFokkerPlanckScaledRemainder_def, ← integral_const_mul, ← integral_const_mul]
  congr 1 <;> exact integral_congr_ae (ae_of_all _ fun p ↦ by
    dsimp only [G1, G2, jointOepsBracket]; ring)

/-- Outer-integral Boltzmann-to-Fokker–Planck grazing limit (Eqs. (3.36)–(3.39) of
`arxiv_v2.tex`): passing $\epsilon \to 0^+$ outside the state-space integral against
$f_\epsilon(v, c) f_\epsilon(v_*, c_*)$ yields convergence of
$\frac{1}{\epsilon} Q_\epsilon(f_\epsilon, f_\epsilon)(\varphi)$ to
`jointFokkerPlanckWeakMainRHS`. -/
theorem tendsto_scaledJointBoltzmannWeakRHS_div_eps {α μ δ cBar σ ν M Cξ Cη : ℝ}
    {P : ℝ → ℝ → ℝ → ℝ → ℝ} {D : ℝ → ℝ → ℝ}
    {Pnoise : ℝ → Measure (ℝ × ℝ × ℝ × ℝ)} [∀ ε, IsProbabilityMeasure (Pnoise ε)]
    {fε : ℝ → ℝ → ℝ → ℝ} {f : ℝ → ℝ → ℝ} {Fenv : ℝ × ℝ → ℝ} {φ : ℝ × ℝ → ℝ}
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hδ : δ ≠ 0) (hM : 0 ≤ M)
    (hφ : ContDiff ℝ 3 φ) (hB : ∀ z, ‖iteratedFDeriv ℝ 3 φ z‖ ≤ M)
    (hSymm : ∀ ε ∈ Ioc (0 : ℝ) 1,
      (Pnoise ε).map (fun ω ↦ (ω.2.1, ω.1, ω.2.2.2, ω.2.2.1)) = Pnoise ε)
    (hIntF : ∀ ε ∈ Ioc (0 : ℝ) 1, Integrable (fun z : ℝ × ℝ ↦ fε ε z.1 z.2) stateMeasure)
    (hMass : ∀ ε ∈ Ioc (0 : ℝ) 1, ∫ zStar : ℝ × ℝ, fε ε zStar.1 zStar.2 ∂stateMeasure = 1)
    (hf_dom : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ z : ℝ × ℝ, |fε ε z.1 z.2| ≤ Fenv z)
    (hf_lim : ∀ᵐ z ∂stateMeasure, Tendsto (fun ε ↦ fε ε z.1 z.2) (𝓝[>] 0) (𝓝 (f z.1 z.2)))
    (hIndep : ∀ ε ∈ Ioc (0 : ℝ) 1,
      IndepFun (fun ω : ℝ × ℝ × ℝ × ℝ ↦ ω.1) (fun ω : ℝ × ℝ × ℝ × ℝ ↦ ω.2.2.1) (Pnoise ε))
    (hξLp : ∀ ε ∈ Ioc (0 : ℝ) 1, MemLp (fun ω : ℝ × ℝ × ℝ × ℝ ↦ ω.1) 3 (Pnoise ε))
    (hηLp : ∀ ε ∈ Ioc (0 : ℝ) 1, MemLp (fun ω : ℝ × ℝ × ℝ × ℝ ↦ ω.2.2.1) 3 (Pnoise ε))
    (hξ1 : ∀ ε ∈ Ioc (0 : ℝ) 1, ∫ ω, ω.1 ∂(Pnoise ε) = 0)
    (hξ2 : ∀ ε ∈ Ioc (0 : ℝ) 1, ∫ ω, ω.1 ^ 2 ∂(Pnoise ε) = ε * σ ^ 2)
    (hξ3 : ∀ ε ∈ Ioc (0 : ℝ) 1, ∫ ω, |ω.1| ^ 3 ∂(Pnoise ε) ≤ Cξ * ε ^ (3 / 2 : ℝ))
    (hη1 : ∀ ε ∈ Ioc (0 : ℝ) 1, ∫ ω, ω.2.2.1 ∂(Pnoise ε) = 0)
    (hη2 : ∀ ε ∈ Ioc (0 : ℝ) 1, ∫ ω, ω.2.2.1 ^ 2 ∂(Pnoise ε) = ε * ν ^ 2)
    (hη3 : ∀ ε ∈ Ioc (0 : ℝ) 1, ∫ ω, |ω.2.2.1| ^ 3 ∂(Pnoise ε) ≤ Cη * ε ^ (3 / 2 : ℝ))
    (hIntφ_pt : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ z zStar : ℝ × ℝ,
      Integrable (fun ω ↦ φ (opinionPost (ε * α) P D z.1 zStar.1 z.2 zStar.2 ω.1,
        rescaledContactPost ε μ δ cBar z.2 ω.2.2.1) - φ z) (Pnoise ε))
    (hIntZ : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ ω : ℝ × ℝ × ℝ × ℝ, Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
      (φ (opinionPost (ε * α) P D p.1.1 p.2.1 p.1.2 p.2.2 ω.1,
            rescaledContactPost ε μ δ cBar p.1.2 ω.2.2.1) -
        φ p.1) * fε ε p.2.1 p.2.2 * fε ε p.1.1 p.1.2) (stateMeasure.prod stateMeasure))
    (hIntProd : ∀ ε ∈ Ioc (0 : ℝ) 1, Integrable (fun q : (ℝ × ℝ × ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) ↦
      (φ (opinionPost (ε * α) P D q.2.1.1 q.2.2.1 q.2.1.2 q.2.2.2 q.1.1,
            rescaledContactPost ε μ δ cBar q.2.1.2 q.1.2.2.1) -
        φ q.2.1) * fε ε q.2.2.1 q.2.2.2 * fε ε q.2.1.1 q.2.1.2)
      ((Pnoise ε).prod (stateMeasure.prod stateMeasure)))
    (hIntDrift : ∀ ε ∈ Ioc (0 : ℝ) 1, Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
      (α * opinionDriftKernel P p.1.1 p.2.1 p.1.2 p.2.2 *
        deriv (fun w ↦ φ (w, p.1.2)) p.1.1) * fε ε p.2.1 p.2.2 * fε ε p.1.1 p.1.2)
      (stateMeasure.prod stateMeasure))
    (hIntLocal : ∀ ε ∈ Ioc (0 : ℝ) 1, Integrable (fun z : ℝ × ℝ ↦
      (-μ * (contactLossFun ε μ δ cBar z.2 / ε) * deriv (fun y ↦ φ (z.1, y)) z.2 +
        (1 / 2) * σ ^ 2 * D z.1 z.2 ^ 2 * iteratedDeriv 2 (fun w ↦ φ (w, z.2)) z.1 +
        (1 / 2) * ν ^ 2 * z.2 ^ 2 * iteratedDeriv 2 (fun y ↦ φ (z.1, y)) z.2) *
      fε ε z.1 z.2) stateMeasure)
    (hIntOeps : ∀ ε ∈ Ioc (0 : ℝ) 1, Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
      (α ^ 2 * opinionDriftKernel P p.1.1 p.2.1 p.1.2 p.2.2 ^ 2 *
          iteratedDeriv 2 (fun w ↦ φ (w, p.1.2)) p.1.1 +
        μ ^ 2 * (contactLossFun ε μ δ cBar p.1.2 / ε) ^ 2 *
          iteratedDeriv 2 (fun y ↦ φ (p.1.1, y)) p.1.2 -
        2 * μ * α * (contactLossFun ε μ δ cBar p.1.2 / ε) *
          opinionDriftKernel P p.1.1 p.2.1 p.1.2 p.2.2 *
          deriv (fun w ↦ deriv (fun y ↦ φ (w, y)) p.1.2) p.1.1) *
        fε ε p.2.1 p.2.2 * fε ε p.1.1 p.1.2) (stateMeasure.prod stateMeasure))
    (hAESM_driftZ : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ z : ℝ × ℝ, AEStronglyMeasurable (fun zStar : ℝ × ℝ ↦
      opinionDriftKernel P z.1 zStar.1 z.2 zStar.2 * fε ε zStar.1 zStar.2) stateMeasure)
    (hIntDriftZ : ∀ z : ℝ × ℝ, Integrable (fun zStar : ℝ × ℝ ↦
      |opinionDriftKernel P z.1 zStar.1 z.2 zStar.2| * Fenv zStar) stateMeasure)
    (hIntDriftEnv : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
      |α * opinionDriftKernel P p.1.1 p.2.1 p.1.2 p.2.2| *
        |deriv (fun w ↦ φ (w, p.1.2)) p.1.1| * Fenv p.2 * Fenv p.1)
      (stateMeasure.prod stateMeasure))
    (hIntLocalEnv : Integrable (fun z : ℝ × ℝ ↦
      (μ * contactLossEnvelope δ cBar z.2 * |deriv (fun y ↦ φ (z.1, y)) z.2| +
        (1 / 2) * σ ^ 2 * D z.1 z.2 ^ 2 * |iteratedDeriv 2 (fun w ↦ φ (w, z.2)) z.1| +
        (1 / 2) * ν ^ 2 * z.2 ^ 2 * |iteratedDeriv 2 (fun y ↦ φ (z.1, y)) z.2|) *
      Fenv z) stateMeasure)
    (hIntOepsEnv : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
      (1 / 2 : ℝ) * (α ^ 2 * opinionDriftKernel P p.1.1 p.2.1 p.1.2 p.2.2 ^ 2 *
          |iteratedDeriv 2 (fun w ↦ φ (w, p.1.2)) p.1.1| +
        μ ^ 2 * contactLossEnvelope δ cBar p.1.2 ^ 2 *
          |iteratedDeriv 2 (fun y ↦ φ (p.1.1, y)) p.1.2| +
        2 * |μ * α| * contactLossEnvelope δ cBar p.1.2 *
          |opinionDriftKernel P p.1.1 p.2.1 p.1.2 p.2.2| *
          |deriv (fun w ↦ deriv (fun y ↦ φ (w, y)) p.1.2) p.1.1|) *
        Fenv p.2 * Fenv p.1) (stateMeasure.prod stateMeasure))
    (hIntRemEnv : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
      (8 * M * ((|α * opinionDriftKernel P p.1.1 p.2.1 p.1.2 p.2.2| +
          μ * contactLossEnvelope δ cBar p.1.2) ^ 3 +
        |D p.1.1 p.1.2| ^ 3 * Cξ + |p.1.2| ^ 3 * Cη)) *
        Fenv p.2 * Fenv p.1) (stateMeasure.prod stateMeasure)) :
    Tendsto (fun ε ↦ scaledJointBoltzmannWeakRHS ε α μ δ cBar P D (Pnoise ε) (fε ε) φ / ε)
      (𝓝[>] 0) (𝓝 (jointFokkerPlanckWeakMainRHS α μ δ cBar σ ν P D f (fun v c ↦ φ (v, c)))) := by
  have : SigmaFinite stateMeasure := by rw [stateMeasure_def]; infer_instance
  have hFenv_nn : ∀ z : ℝ × ℝ, 0 ≤ Fenv z := fun z ↦
    (abs_nonneg _).trans (hf_dom 1 (right_mem_Ioc.mpr zero_lt_one) z)
  have hAESM_Oeps : ∀ ε ∈ Ioc (0 : ℝ) 1, AEStronglyMeasurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
      jointOepsBracket ε α μ δ cBar P φ p * fε ε p.2.1 p.2.2 * fε ε p.1.1 p.1.2)
      (stateMeasure.prod stateMeasure) :=
    fun ε hε ↦ (hIntOeps ε hε).aestronglyMeasurable
  have hAESM_Rem : ∀ ε ∈ Ioc (0 : ℝ) 1, AEStronglyMeasurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
      taylorRemainder (Pnoise ε) (fun ω ↦ ω.1) (fun ω ↦ ω.2.2.1)
        ε α μ δ cBar σ ν P D p.1.1 p.2.1 p.1.2 p.2.2 φ *
        fε ε p.2.1 p.2.2 * fε ε p.1.1 p.1.2) (stateMeasure.prod stateMeasure) := by
    intro ε hε
    let G : (ℝ × ℝ × ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun ω z zStar ↦
      (φ (opinionPost (ε * α) P D z.1 zStar.1 z.2 zStar.2 ω.1,
            rescaledContactPost ε μ δ cBar z.2 ω.2.2.1) - φ z) *
        fε ε zStar.1 zStar.2 * fε ε z.1 z.2
    have hPreLoc_int : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
        ((-μ * (contactLossFun ε μ δ cBar p.1.2 / ε) * deriv (fun y ↦ φ (p.1.1, y)) p.1.2 +
          (1 / 2) * σ ^ 2 * D p.1.1 p.1.2 ^ 2 *
            iteratedDeriv 2 (fun w ↦ φ (w, p.1.2)) p.1.1 +
          (1 / 2) * ν ^ 2 * p.1.2 ^ 2 *
            iteratedDeriv 2 (fun y ↦ φ (p.1.1, y)) p.1.2) * fε ε p.1.1 p.1.2) *
          fε ε p.2.1 p.2.2) (stateMeasure.prod stateMeasure) :=
      integrable_prod_mul' (hIntLocal ε hε) (hIntF ε hε)
    have hTot_int : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
        (1 / ε) * ∫ ω, G ω p.1 p.2 ∂(Pnoise ε)) (stateMeasure.prod stateMeasure) :=
      (hIntProd ε hε).integral_prod_right.const_mul (1 / ε)
    have hdiff := (hTot_int.sub (((hIntDrift ε hε).add hPreLoc_int).add
      ((hIntOeps ε hε).const_mul (ε / 2)))).const_mul ε
    refine hdiff.aestronglyMeasurable.congr (ae_of_all _ fun p ↦ ?_)
    have hω_eq : (∫ ω, G ω p.1 p.2 ∂(Pnoise ε)) =
        (expectedTaylorMain ε α μ δ cBar σ ν P D p.1.1 p.2.1 p.1.2 p.2.2 φ +
          taylorRemainder (Pnoise ε) (fun ω ↦ ω.1) (fun ω ↦ ω.2.2.1)
            ε α μ δ cBar σ ν P D p.1.1 p.2.1 p.1.2 p.2.2 φ) *
          (fε ε p.2.1 p.2.2 * fε ε p.1.1 p.1.2) := by
      have hG : (fun ω ↦ G ω p.1 p.2) = fun ω ↦
          (φ (opinionPost (ε * α) P D p.1.1 p.2.1 p.1.2 p.2.2 ω.1,
                rescaledContactPost ε μ δ cBar p.1.2 ω.2.2.1) - φ p.1) *
            (fε ε p.2.1 p.2.2 * fε ε p.1.1 p.1.2) := funext fun ω ↦ by dsimp only [G]; ring
      rw [hG, integral_mul_const, taylorRemainder_def]; ring
    dsimp only [Pi.sub_apply, Pi.add_apply]
    rw [hω_eq, expectedTaylorMain_def]
    field_simp [hε.1.ne']; ring
  have hRem := tendsto_jointFokkerPlanckScaledRemainder_zero hμ0 hμ1 hM hφ hB hIntφ_pt hIndep
    hξLp hηLp hξ1 hξ2 hξ3 hη1 hη2 hη3 hf_dom hAESM_Oeps hAESM_Rem hIntOepsEnv hIntRemEnv
  let preBound : ℝ × ℝ → ℝ := fun z ↦
    (∫ zStar : ℝ × ℝ, |α * opinionDriftKernel P z.1 zStar.1 z.2 zStar.2| *
        |deriv (fun w ↦ φ (w, z.2)) z.1| * Fenv zStar * Fenv z ∂stateMeasure) +
      (μ * contactLossEnvelope δ cBar z.2 * |deriv (fun y ↦ φ (z.1, y)) z.2| +
        (1 / 2) * σ ^ 2 * D z.1 z.2 ^ 2 * |iteratedDeriv 2 (fun w ↦ φ (w, z.2)) z.1| +
        (1 / 2) * ν ^ 2 * z.2 ^ 2 * |iteratedDeriv 2 (fun y ↦ φ (z.1, y)) z.2|) * Fenv z
  have hPreBound_int : Integrable preBound stateMeasure :=
    hIntDriftEnv.integral_prod_left.add hIntLocalEnv
  have hPre_lim : Tendsto (fun ε ↦ jointFokkerPlanckWeakPreLimitRHS ε α μ δ cBar σ ν P D
      (fε ε) φ) (𝓝[>] 0)
      (𝓝 (jointFokkerPlanckWeakMainRHS α μ δ cBar σ ν P D f (fun v c ↦ φ (v, c)))) := by
    simp_rw [jointFokkerPlanckWeakPreLimitRHS_def]
    rw [jointFokkerPlanckWeakMainRHS_def]
    refine tendsto_integral_filter_of_dominated_convergence preBound ?_ ?_ hPreBound_int ?_
    · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε hε
      have hDriftZ : Integrable (fun z : ℝ × ℝ ↦
          (nonlocalOpinionDrift α P (fε ε) z.1 z.2 * deriv (fun w ↦ φ (w, z.2)) z.1) *
            fε ε z.1 z.2) stateMeasure := by
        refine (hIntDrift ε hε).integral_prod_left.congr (ae_of_all _ fun z ↦ ?_)
        have hinner : (fun zStar : ℝ × ℝ ↦
            (α * opinionDriftKernel P z.1 zStar.1 z.2 zStar.2 *
              deriv (fun w ↦ φ (w, z.2)) z.1) * fε ε zStar.1 zStar.2 * fε ε z.1 z.2) =
            fun zStar ↦ (opinionDriftKernel P z.1 zStar.1 z.2 zStar.2 * fε ε zStar.1 zStar.2) *
              (α * deriv (fun w ↦ φ (w, z.2)) z.1 * fε ε z.1 z.2) :=
          funext fun zStar ↦ by ring
        dsimp only; rw [hinner, integral_mul_const, nonlocalOpinionDrift_def]; ring
      refine (hDriftZ.add (hIntLocal ε hε)).aestronglyMeasurable.congr (ae_of_all _ fun z ↦ ?_)
      dsimp only [Pi.add_apply]; ring
    · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε hε
      refine ae_of_all _ fun z ↦ ?_
      rw [Real.norm_eq_abs]
      have hL := abs_contactLossFun_div_eps_le hε.1 hε.2 hμ0 hμ1 (δ := δ) (cBar := cBar)
        (c := z.2)
      have hL_nn : 0 ≤ contactLossEnvelope δ cBar z.2 := (abs_nonneg _).trans hL
      have hf1 := hf_dom ε hε z
      have hE_le : |nonlocalOpinionDrift α P (fε ε) z.1 z.2| *
          |deriv (fun w ↦ φ (w, z.2)) z.1| * |fε ε z.1 z.2| ≤
          ∫ zStar : ℝ × ℝ, |α * opinionDriftKernel P z.1 zStar.1 z.2 zStar.2| *
            |deriv (fun w ↦ φ (w, z.2)) z.1| * Fenv zStar * Fenv z ∂stateMeasure := by
        have hint : Integrable (fun zStar : ℝ × ℝ ↦
            |opinionDriftKernel P z.1 zStar.1 z.2 zStar.2| * Fenv zStar) stateMeasure :=
          hIntDriftZ z
        have h1 : |∫ zStar : ℝ × ℝ,
            opinionDriftKernel P z.1 zStar.1 z.2 zStar.2 * fε ε zStar.1 zStar.2 ∂stateMeasure| ≤
            ∫ zStar : ℝ × ℝ,
              |opinionDriftKernel P z.1 zStar.1 z.2 zStar.2| * Fenv zStar ∂stateMeasure := by
          refine (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans ?_
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) hint
            (ae_of_all _ fun zStar ↦ ?_)
          dsimp only; rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left (hf_dom ε hε zStar) (abs_nonneg _)
        have h2 : |nonlocalOpinionDrift α P (fε ε) z.1 z.2| ≤
            |α| * ∫ zStar : ℝ × ℝ,
              |opinionDriftKernel P z.1 zStar.1 z.2 zStar.2| * Fenv zStar ∂stateMeasure := by
          rw [nonlocalOpinionDrift_def, abs_mul]
          exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        have h3 : (|α| * ∫ zStar : ℝ × ℝ,
              |opinionDriftKernel P z.1 zStar.1 z.2 zStar.2| * Fenv zStar ∂stateMeasure) *
              |deriv (fun w ↦ φ (w, z.2)) z.1| * Fenv z =
            ∫ zStar : ℝ × ℝ, |α * opinionDriftKernel P z.1 zStar.1 z.2 zStar.2| *
              |deriv (fun w ↦ φ (w, z.2)) z.1| * Fenv zStar * Fenv z ∂stateMeasure := by
          rw [← integral_const_mul, ← integral_mul_const, ← integral_mul_const]
          refine integral_congr_ae (ae_of_all _ fun zStar ↦ ?_)
          dsimp only; rw [abs_mul]; ring
        rw [← h3]
        have h_nn1 : 0 ≤ ∫ zStar : ℝ × ℝ,
            |opinionDriftKernel P z.1 zStar.1 z.2 zStar.2| * Fenv zStar ∂stateMeasure :=
          integral_nonneg fun zStar ↦ mul_nonneg (abs_nonneg _) (hFenv_nn zStar)
        exact mul_le_mul (mul_le_mul_of_nonneg_right h2 (abs_nonneg _)) hf1 (abs_nonneg _)
          (mul_nonneg (mul_nonneg (abs_nonneg _) h_nn1) (abs_nonneg _))
      have hLoc_le : |(-μ * (contactLossFun ε μ δ cBar z.2 / ε) * deriv (fun y ↦ φ (z.1, y)) z.2 +
            (1 / 2) * σ ^ 2 * D z.1 z.2 ^ 2 * iteratedDeriv 2 (fun w ↦ φ (w, z.2)) z.1 +
            (1 / 2) * ν ^ 2 * z.2 ^ 2 * iteratedDeriv 2 (fun y ↦ φ (z.1, y)) z.2) *
            fε ε z.1 z.2| ≤
          (μ * contactLossEnvelope δ cBar z.2 * |deriv (fun y ↦ φ (z.1, y)) z.2| +
            (1 / 2) * σ ^ 2 * D z.1 z.2 ^ 2 * |iteratedDeriv 2 (fun w ↦ φ (w, z.2)) z.1| +
            (1 / 2) * ν ^ 2 * z.2 ^ 2 * |iteratedDeriv 2 (fun y ↦ φ (z.1, y)) z.2|) *
            Fenv z := by
        rw [abs_mul]
        have htri := abs_add_le
          (-μ * (contactLossFun ε μ δ cBar z.2 / ε) * deriv (fun y ↦ φ (z.1, y)) z.2 +
            (1 / 2) * σ ^ 2 * D z.1 z.2 ^ 2 * iteratedDeriv 2 (fun w ↦ φ (w, z.2)) z.1)
          ((1 / 2) * ν ^ 2 * z.2 ^ 2 * iteratedDeriv 2 (fun y ↦ φ (z.1, y)) z.2)
        have htri1 := abs_add_le
          (-μ * (contactLossFun ε μ δ cBar z.2 / ε) * deriv (fun y ↦ φ (z.1, y)) z.2)
          ((1 / 2) * σ ^ 2 * D z.1 z.2 ^ 2 * iteratedDeriv 2 (fun w ↦ φ (w, z.2)) z.1)
        have ha1 : |-μ * (contactLossFun ε μ δ cBar z.2 / ε) * deriv (fun y ↦ φ (z.1, y)) z.2| ≤
            μ * contactLossEnvelope δ cBar z.2 * |deriv (fun y ↦ φ (z.1, y)) z.2| := by
          rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hμ0]
          gcongr
        have ha2 : |(1 / 2) * σ ^ 2 * D z.1 z.2 ^ 2 *
              iteratedDeriv 2 (fun w ↦ φ (w, z.2)) z.1| =
            (1 / 2) * σ ^ 2 * D z.1 z.2 ^ 2 *
              |iteratedDeriv 2 (fun w ↦ φ (w, z.2)) z.1| := by
          rw [abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
            (sq_nonneg _))]
        have ha3 : |(1 / 2) * ν ^ 2 * z.2 ^ 2 *
              iteratedDeriv 2 (fun y ↦ φ (z.1, y)) z.2| =
            (1 / 2) * ν ^ 2 * z.2 ^ 2 * |iteratedDeriv 2 (fun y ↦ φ (z.1, y)) z.2| := by
          rw [abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
            (sq_nonneg _))]
        have hsum_le : |-μ * (contactLossFun ε μ δ cBar z.2 / ε) *
              deriv (fun y ↦ φ (z.1, y)) z.2 +
            (1 / 2) * σ ^ 2 * D z.1 z.2 ^ 2 * iteratedDeriv 2 (fun w ↦ φ (w, z.2)) z.1 +
            (1 / 2) * ν ^ 2 * z.2 ^ 2 * iteratedDeriv 2 (fun y ↦ φ (z.1, y)) z.2| ≤
            μ * contactLossEnvelope δ cBar z.2 * |deriv (fun y ↦ φ (z.1, y)) z.2| +
            (1 / 2) * σ ^ 2 * D z.1 z.2 ^ 2 * |iteratedDeriv 2 (fun w ↦ φ (w, z.2)) z.1| +
            (1 / 2) * ν ^ 2 * z.2 ^ 2 * |iteratedDeriv 2 (fun y ↦ φ (z.1, y)) z.2| := by
          linarith
        exact mul_le_mul hsum_le hf1 (abs_nonneg _) (by positivity)
      have htot_eq :
          (nonlocalOpinionDrift α P (fε ε) z.1 z.2 * deriv (fun w ↦ φ (w, z.2)) z.1 -
            μ * (contactLossFun ε μ δ cBar z.2 / ε) * deriv (fun y ↦ φ (z.1, y)) z.2 +
            (1 / 2) * σ ^ 2 * D z.1 z.2 ^ 2 * iteratedDeriv 2 (fun w ↦ φ (w, z.2)) z.1 +
            (1 / 2) * ν ^ 2 * z.2 ^ 2 * iteratedDeriv 2 (fun y ↦ φ (z.1, y)) z.2) *
            fε ε z.1 z.2 =
          nonlocalOpinionDrift α P (fε ε) z.1 z.2 * deriv (fun w ↦ φ (w, z.2)) z.1 *
            fε ε z.1 z.2 +
          (-μ * (contactLossFun ε μ δ cBar z.2 / ε) * deriv (fun y ↦ φ (z.1, y)) z.2 +
            (1 / 2) * σ ^ 2 * D z.1 z.2 ^ 2 * iteratedDeriv 2 (fun w ↦ φ (w, z.2)) z.1 +
            (1 / 2) * ν ^ 2 * z.2 ^ 2 * iteratedDeriv 2 (fun y ↦ φ (z.1, y)) z.2) *
            fε ε z.1 z.2 := by ring
      rw [htot_eq]
      refine (abs_add_le _ _).trans (add_le_add ?_ hLoc_le)
      rw [abs_mul, abs_mul]
      exact hE_le
    · filter_upwards [hf_lim] with z hfz
      have hDrift_lim : Tendsto (fun ε ↦ nonlocalOpinionDrift α P (fε ε) z.1 z.2)
          (𝓝[>] 0) (𝓝 (nonlocalOpinionDrift α P f z.1 z.2)) := by
        simp_rw [nonlocalOpinionDrift_def]
        refine tendsto_const_nhds.mul ?_
        refine tendsto_integral_filter_of_dominated_convergence
          (fun zStar : ℝ × ℝ ↦ |opinionDriftKernel P z.1 zStar.1 z.2 zStar.2| * Fenv zStar)
          ?_ ?_ (hIntDriftZ z) ?_
        · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε hε
          exact hAESM_driftZ ε hε z
        · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε hε
          refine ae_of_all _ fun zStar ↦ ?_
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left (hf_dom ε hε zStar) (abs_nonneg _)
        · filter_upwards [hf_lim] with zStar hfzStar
          exact tendsto_const_nhds.mul hfzStar
      have hL_lim := tendsto_contactLossFun_div_eps (μ := μ) (δ := δ) (cBar := cBar) (c := z.2) hδ
      exact (((((hDrift_lim.mul tendsto_const_nhds).sub (hL_lim.mul tendsto_const_nhds)).add
        tendsto_const_nhds).add tendsto_const_nhds).mul hfz)
  have htot := hPre_lim.add hRem
  rw [add_zero] at htot
  refine htot.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε hε
  exact (scaledJointBoltzmannWeakRHS_div_eps_eq ε α μ δ cBar σ ν P D (Pnoise ε) (fε ε) φ hε.1.ne'
    (hSymm ε hε) (hIntF ε hε) (hMass ε hε) (hIntZ ε hε) (hIntProd ε hε)
    (hIntDrift ε hε) (hIntLocal ε hε) (hIntOeps ε hε)).symm

end Papers.arxiv_2307_00906

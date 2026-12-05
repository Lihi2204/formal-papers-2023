module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fangyuan Lin, "Applications of the Theory
   of Aggregated Markov Processes in Stochastic Learning Theory", arXiv:2311.01476 (v1),
   https://arxiv.org/abs/2311.01476. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2311_01476.ZHLModel

/-!
# Zeaman–House–Lovejoy (ZHL) Model: Cameron Lumpability and Dimensionality Reduction

This module completes the formalization of the Claim and dimensionality reduction from $[0, 1]^3$
to $[0, 1]^2$ for the Zeaman–House–Lovejoy (ZHL) T-maze learning model in Fangyuan Lin,
*Applications of the Theory of Aggregated Markov Processes in Stochastic Learning Theory*
(`arXiv:2311.01476v1`), Section 2.1 (`main.tex:200-259`).

## Main definitions

* `Papers.«arxiv-2311.01476».zhlSampleRate`, `zhlSampleState`, `zhlSampleStateAlt`: interior
  benchmark parameters and same-fiber initial states on $[0, 1]^3$.
* `Papers.«arxiv-2311.01476».unitIntervalLeb`, `zhlUniformInit`: continuous non-atomic uniform
  Lebesgue probability measure on $[0, 1]$ and $[0, 1]^3$.

## Main results

* `Papers.«arxiv-2311.01476».zhlStateKernel_map_zhlStateProj`,
  `Papers.«arxiv-2311.01476».fstLumpedKernel_zhlStateKernel`,
  `Papers.«arxiv-2311.01476».sectionLumpedKernel_zhlStateKernel`: one-step state kernel
  intertwining and identification of Cameron's lumped kernel with `zhlReducedStateKernel`.
* `Papers.«arxiv-2311.01476».zhlStateKernel_pow_map_zhlStateProj`,
  `Papers.«arxiv-2311.01476».isCameronLumpable_zhlStateKernel`,
  `Papers.«arxiv-2311.01476».zhl_cameron_n_step_eq`: Cameron's (1973) $n$-step lumpability on the
  uncountable state space $[0, 1]^3$.
* `Papers.«arxiv-2311.01476».zhl_reduced_aggregated_markov`,
  `Papers.«arxiv-2311.01476».isMarkovChain_zhl_reduced`,
  `Papers.«arxiv-2311.01476».zhl_reduced_condExp_markov`,
  `Papers.«arxiv-2311.01476».zhl_reduced_cond_markov`: path-law, filtered Markov chain,
  conditional-expectation, and history-event conditional proofs that the 2D process $(V_n, Y_n)$
  is Markov.
* `Papers.«arxiv-2311.01476».isCameronLumpable_zhlStateEventKernel`,
  `Papers.«arxiv-2311.01476».zhl_joint_reduced_aggregated_markov`,
  `Papers.«arxiv-2311.01476».isMarkovChain_zhl_joint_reduced`: joint state-event reduction
  $((V_n, Y_n, Z_n), (S_n, A_n, R_n)) \mapsto ((V_n, Y_n), (A_n, R_n))$.
* `Papers.«arxiv-2311.01476».zhlSample_nonvacuity_witness`,
  `Papers.«arxiv-2311.01476».zhl_uniformInit_nonvacuity`: intended-domain non-vacuity on both
  interior states and non-atomic continuous initial distributions on $[0, 1]^3$.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal unitInterval

namespace Papers.arxiv_2311_01476

private theorem markovChainLaw_kernel_congr {α : Type*} [MeasurableSpace α] (ν : Measure α)
    (κ₁ κ₂ : Kernel α α) [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] (h : κ₁ = κ₂) :
    markovChainLaw ν κ₁ = markovChainLaw ν κ₂ := by
  subst h; rfl

private theorem isMarkovChain_kernel_congr {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (ℱ : Filtration ℕ ‹_›) (X : ℕ → Ω → α) (κ₁ κ₂ : Kernel α α)
    [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] (μ : Measure Ω) (h : κ₁ = κ₂) :
    IsMarkovChain ℱ X κ₁ μ ↔ IsMarkovChain ℱ X κ₂ μ := by
  subst h; rfl

section StateDimensionality

variable (φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂ : Set.Ioo (0 : ℝ) 1)

/-! ### State Kernel Intertwining and Cameron $n$-Step Lumpability (`main.tex:233-259`) -/

/-- **One-step state kernel intertwining under $\Phi((v, y), z) = (v, y)$.** Pushing
`zhlStateKernel x` forward along `zhlStateProj` yields `zhlReducedStateKernel (zhlStateProj x)`,
independent of $z$. -/
theorem zhlStateKernel_map_zhlStateProj (x : ZHLState) :
    (zhlStateKernel φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂ x).map zhlStateProj =
      zhlReducedStateKernel φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ (zhlStateProj x) := by
  have hm1 : Measurable (zhlUpdate φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂ x) :=
    (measurable_zhlUpdate φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂).comp measurable_prodMk_left
  have hm2 : Measurable (zhlReducedUpdate φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ (zhlStateProj x)) :=
    (measurable_zhlReducedUpdate φ₁ φ₂ φ₃ φ₄ θ₁ θ₂).comp measurable_prodMk_left
  rw [zhlStateKernel_apply, zhlReducedStateKernel_apply,
    Measure.map_map measurable_zhlStateProj hm1]
  have hcomp : zhlStateProj ∘ zhlUpdate φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂ x =
      zhlReducedUpdate φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ (zhlStateProj x) ∘ zhlEventProj := by
    funext e
    exact zhlStateProj_zhlUpdate φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂ x e
  rw [hcomp, ← Measure.map_map hm2 measurable_zhlEventProj, zhlEventKernel_map_zhlEventProj]

/-- The full 3D ZHL transition kernel `zhlStateKernel` satisfies Burke–Rosenblatt one-step
lumpability with respect to `zhlStateProj`. -/
theorem isBurkeRosenblattLumpable_zhlStateKernel :
    IsBurkeRosenblattLumpable (zhlStateKernel φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂) zhlStateProj := by
  rw [isBurkeRosenblattLumpable_iff]
  intro x x' hxx'
  rw [zhlStateKernel_map_zhlStateProj, zhlStateKernel_map_zhlStateProj, hxx']

/-- For any reference coordinate $r_0 \in [0, 1]$, Cameron's `fstLumpedKernel` of `zhlStateKernel`
equals `zhlReducedStateKernel`. -/
theorem fstLumpedKernel_zhlStateKernel (r₀ : unitInterval) :
    fstLumpedKernel (zhlStateKernel φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂) r₀ =
      zhlReducedStateKernel φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ := by
  ext vy B hB
  rw [fstLumpedKernel_apply, ← zhlStateProj_eq_fst, zhlStateKernel_map_zhlStateProj,
    zhlStateProj_apply]

/-- For any reference coordinate $r_0 \in [0, 1]$, Cameron's `sectionLumpedKernel` along the
measurable section `vy ↦ (vy, r₀)` coincides with `zhlReducedStateKernel`. -/
theorem sectionLumpedKernel_zhlStateKernel (r₀ : unitInterval) :
    sectionLumpedKernel (zhlStateKernel φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂) zhlStateProj
        measurable_zhlStateProj (fun vy ↦ (vy, r₀)) (measurable_id.prodMk measurable_const) =
      zhlReducedStateKernel φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ := by
  ext vy B hB
  rw [sectionLumpedKernel_apply, zhlStateKernel_map_zhlStateProj, zhlStateProj_apply]

/-- **$n$-step state kernel intertwining (`main.tex:233-259`).** For every $n \in \mathbb{N}$ and
state $x \in [0, 1]^3$, pushing forward the $n$-step transition kernel of the 3D ZHL model under
$\Phi$ equals the $n$-step transition kernel of the reduced 2D ZHL model at $\Phi(x)$. -/
theorem zhlStateKernel_pow_map_zhlStateProj (n : ℕ) (x : ZHLState) :
    (((zhlStateKernel φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂) ^ n) x).map zhlStateProj =
      ((zhlReducedStateKernel φ₁ φ₂ φ₃ φ₄ θ₁ θ₂) ^ n) (zhlStateProj x) :=
  pow_map_eq_of_map_eq (zhlStateKernel φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂)
    (zhlReducedStateKernel φ₁ φ₂ φ₃ φ₄ θ₁ θ₂) measurable_zhlStateProj
    (zhlStateKernel_map_zhlStateProj φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂) n x

/-- **Cameron's (1973) multi-step lumpability for the 3D ZHL model.** On the uncountable state
space $[0, 1]^3$, `zhlStateKernel` satisfies `IsCameronLumpable` with respect to $\Phi$. -/
theorem isCameronLumpable_zhlStateKernel :
    IsCameronLumpable (zhlStateKernel φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂) zhlStateProj :=
  isCameronLumpable_of_intertwine (zhlStateKernel φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂)
    (zhlReducedStateKernel φ₁ φ₂ φ₃ φ₄ θ₁ θ₂) measurable_zhlStateProj
    (zhlStateKernel_map_zhlStateProj φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂)

/-- **$n$-step conditional distribution equality for the ZHL model (`main.tex:192-195, 233-259`).**
For any reachable state $x \in [0, 1]^3$ at step $n$ and measurable $B \subseteq [0, 1]^2$,
the $k$-step conditional laws of $(V_{n+k}, Y_{n+k})$ given $X_n = x$, $(V_n, Y_n) = \Phi(x)$,
and $X_n \in \Phi^{-1}(\{\Phi(x)\})$ coincide. -/
theorem zhl_cameron_n_step_eq (ν : Measure ZHLState) [IsFiniteMeasure ν] (n k : ℕ) (x : ZHLState)
    {B : Set ZHLReducedState} (hB : MeasurableSet B)
    (hx : markovChainLaw ν (zhlStateKernel φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂) {ω | ω n = x} ≠ 0) :
    ((markovChainLaw ν (zhlStateKernel φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂))[|{ω | ω n = x}])
        {ω | zhlStateProj (ω (n + k)) ∈ B} =
      ((markovChainLaw ν (zhlStateKernel φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂))[|
          {ω | zhlStateProj (ω n) = zhlStateProj x}])
        {ω | zhlStateProj (ω (n + k)) ∈ B} ∧
    ((markovChainLaw ν (zhlStateKernel φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂))[|
          {ω | zhlStateProj (ω n) = zhlStateProj x}])
        {ω | zhlStateProj (ω (n + k)) ∈ B} =
      ((markovChainLaw ν (zhlStateKernel φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂))[|
          {ω | ω n ∈ zhlStateProj ⁻¹' {zhlStateProj x}}])
        {ω | zhlStateProj (ω (n + k)) ∈ B} :=
  (isCameronLumpable_zhlStateKernel φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂).cond_eq_chain ν
    (zhlStateKernel φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂) measurable_zhlStateProj n k x hB hx

/-- **Past-history invariance for the reduced 2D ZHL process.** Conditioning $(V_{n+k}, Y_{n+k})
\in B$ on any measurable past event $E \subseteq \{(V_n, Y_n) = \Phi(x)\}$ gives the same
conditional probability as conditioning on $\{(V_n, Y_n) = \Phi(x)\}$ alone. -/
theorem zhl_reduced_cond_history_eq_fiber (ν : Measure ZHLState) [IsFiniteMeasure ν] (n k : ℕ)
    (x : ZHLState) {E : Set (ℕ → ZHLState)} (hE : MeasurableSet[Filtration.piLE n] E)
    (hE_sub : E ⊆ {ω | zhlStateProj (ω n) = zhlStateProj x})
    (hE_pos : markovChainLaw ν (zhlStateKernel φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂) E ≠ 0)
    {B : Set ZHLReducedState} (hB : MeasurableSet B) :
    ((markovChainLaw ν (zhlStateKernel φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂))[|E])
        {ω | zhlStateProj (ω (n + k)) ∈ B} =
      ((markovChainLaw ν (zhlStateKernel φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂))[|
          {ω | zhlStateProj (ω n) = zhlStateProj x}])
        {ω | zhlStateProj (ω (n + k)) ∈ B} :=
  (isCameronLumpable_zhlStateKernel φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂).cond_history_eq_fiber ν
    (zhlStateKernel φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂) measurable_zhlStateProj n k x hE hE_sub hE_pos hB

/-- **Main ZHL Claim (path-law form, `main.tex:233-259`).** Projecting the full 3D ZHL Markov
chain law along $\Phi((v, y), z) = (v, y)$ gives the exact Markov path law on $[0, 1]^2$ with
initial distribution $\nu.\mathrm{map}\ \Phi$ and transition kernel `zhlReducedStateKernel`. -/
theorem zhl_reduced_aggregated_markov (ν : Measure ZHLState) [IsFiniteMeasure ν] :
    aggregatedChainLaw ν (zhlStateKernel φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂) zhlStateProj =
      markovChainLaw (ν.map zhlStateProj) (zhlReducedStateKernel φ₁ φ₂ φ₃ φ₄ θ₁ θ₂) := by
  have h := cameron_aggregated_markov_of_section ν (zhlStateKernel φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂)
    measurable_zhlStateProj (measurable_id.prodMk measurable_const)
    (fun x ↦ by simp [zhlStateProj_apply])
    (isCameronLumpable_zhlStateKernel φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂) (s := fun vy ↦ (vy, 0))
  exact h.trans (markovChainLaw_kernel_congr (ν.map zhlStateProj) _ _
    (sectionLumpedKernel_zhlStateKernel φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂ 0))

/-- Pushing forward the `stateChainLaw` of the 3D ZHL random system along `aggregatedPath Φ`
coincides with the `stateChainLaw` of the reduced 2D ZHL random system. -/
theorem zhl_stateChainLaw_map_zhlStateProj (ν : Measure ZHLState) [IsFiniteMeasure ν] :
    ((zhlRandomSystem φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂).stateChainLaw ν).map
        (aggregatedPath zhlStateProj) =
      (zhlReducedRandomSystem φ₁ φ₂ φ₃ φ₄ θ₁ θ₂).stateChainLaw (ν.map zhlStateProj) := by
  rw [RandomSystemCompleteConnection.stateChainLaw_def,
    RandomSystemCompleteConnection.stateChainLaw_def,
    markovChainLaw_kernel_congr ν _ _ (zhlStateKernel_def φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂).symm,
    markovChainLaw_kernel_congr (ν.map zhlStateProj) _ _
      (zhlReducedStateKernel_def φ₁ φ₂ φ₃ φ₄ θ₁ θ₂).symm,
    ← aggregatedChainLaw_def]
  exact zhl_reduced_aggregated_markov φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂ ν

/-- **Main ZHL Claim (filtered Markov chain form, `main.tex:233-259`).** The reduced 2D ZHL
process $n \mapsto \Phi(X_n) = (V_n, Y_n)$ on $[0, 1]^2$ is a homogeneous Markov chain with
transition kernel `zhlReducedStateKernel` relative to its own natural history filtration
`aggregatedFiltration zhlStateProj measurable_zhlStateProj`. -/
theorem isMarkovChain_zhl_reduced (ν : Measure ZHLState) [IsFiniteMeasure ν] :
    IsMarkovChain (aggregatedFiltration zhlStateProj measurable_zhlStateProj)
      (fun n (ω : ℕ → ZHLState) ↦ zhlStateProj (ω n))
      (zhlReducedStateKernel φ₁ φ₂ φ₃ φ₄ θ₁ θ₂)
      (markovChainLaw ν (zhlStateKernel φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂)) := by
  have h := isMarkovChain_aggregated_of_cameron_of_section ν
    (zhlStateKernel φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂) measurable_zhlStateProj
    (measurable_id.prodMk measurable_const) (fun x ↦ by simp [zhlStateProj_apply])
    (isCameronLumpable_zhlStateKernel φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂) (s := fun vy ↦ (vy, 0))
  exact (isMarkovChain_kernel_congr _ _ _ _ _
    (sectionLumpedKernel_zhlStateKernel φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂ 0)).1 h

/-- **Main ZHL Claim (full-history filtration form, `main.tex:233-259`).** The reduced 2D ZHL
process $n \mapsto (V_n, Y_n)$ is also a Markov chain with respect to the full 3D coordinate
prefix filtration `Filtration.piLE`. -/
theorem isMarkovChain_zhl_reduced_piLE (ν : Measure ZHLState) [IsFiniteMeasure ν] :
    IsMarkovChain Filtration.piLE (fun n (ω : ℕ → ZHLState) ↦ zhlStateProj (ω n))
      (zhlReducedStateKernel φ₁ φ₂ φ₃ φ₄ θ₁ θ₂)
      (markovChainLaw ν (zhlStateKernel φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂)) := by
  have h := isMarkovChain_piLE_of_cameron_of_section ν
    (zhlStateKernel φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂) measurable_zhlStateProj
    (measurable_id.prodMk measurable_const) (fun x ↦ by simp [zhlStateProj_apply])
    (isCameronLumpable_zhlStateKernel φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂) (s := fun vy ↦ (vy, 0))
  exact (isMarkovChain_kernel_congr _ _ _ _ _
    (sectionLumpedKernel_zhlStateKernel φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂ 0)).1 h

/-- **Main ZHL Claim (conditional-expectation Markov property, `main.tex:233-259`).** For any
$n, k \in \mathbb{N}$ and bounded measurable $g : [0, 1]^2 \to \mathbb{R}$, the conditional
expectation of $g(V_{n+k}, Y_{n+k})$ given the reduced history $\sigma(V_0, Y_0, \dots, V_n,
Y_n)$ equals its conditional expectation given $(V_n, Y_n)$ alone almost surely. -/
theorem zhl_reduced_condExp_markov (ν : Measure ZHLState) [IsFiniteMeasure ν] (n k : ℕ)
    {g : ZHLReducedState → ℝ} (hg : Measurable g)
    (hb : ∃ C : ℝ, ∀ vy : ZHLReducedState, ‖g vy‖ ≤ C) :
    (markovChainLaw ν (zhlStateKernel φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂))[
        fun ω : ℕ → ZHLState ↦ g (zhlStateProj (ω (n + k))) |
        aggregatedFiltration zhlStateProj measurable_zhlStateProj n] =ᵐ[
      markovChainLaw ν (zhlStateKernel φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂)]
      (markovChainLaw ν (zhlStateKernel φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂))[
        fun ω : ℕ → ZHLState ↦ g (zhlStateProj (ω (n + k))) |
        MeasurableSpace.comap (fun ω : ℕ → ZHLState ↦ zhlStateProj (ω n)) inferInstance] :=
  condExp_add_aggregated_eq_condExp_present_of_cameron_of_section ν
    (zhlStateKernel φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂) measurable_zhlStateProj
    (measurable_id.prodMk measurable_const) (fun x ↦ by simp [zhlStateProj_apply])
    (isCameronLumpable_zhlStateKernel φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂) n k hg hb
    (s := fun vy ↦ (vy, 0))

/-- **Main ZHL Claim (elementary conditional probability form, `main.tex:233-239`).** Every
reduced-history event $E$ in `aggregatedFiltration zhlStateProj measurable_zhlStateProj n` (which
is `Filtration.piLE n`-measurable by `aggregatedFiltration_le_piLE`, with `adapted_piLE_comp`
ensuring measurability of each coordinate) satisfying $E \subseteq \{(V_n, Y_n) = \Phi(x)\}$ and
positive probability yields the same conditional distribution for $(V_{n+k}, Y_{n+k}) \in B$ as
conditioning on $\{(V_n, Y_n) = \Phi(x)\}$, and both equal the $k$-step reduced kernel
`((zhlReducedStateKernel ... ^ k) (zhlStateProj x)) B`. -/
theorem zhl_reduced_cond_markov (ν : Measure ZHLState) [IsFiniteMeasure ν] (n k : ℕ)
    (x : ZHLState) {E : Set (ℕ → ZHLState)}
    (hE : MeasurableSet[aggregatedFiltration zhlStateProj measurable_zhlStateProj n] E)
    (hE_sub : E ⊆ {ω | zhlStateProj (ω n) = zhlStateProj x})
    (hE_pos : markovChainLaw ν (zhlStateKernel φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂) E ≠ 0)
    {B : Set ZHLReducedState} (hB : MeasurableSet B) :
    ((markovChainLaw ν (zhlStateKernel φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂))[|E])
        {ω | zhlStateProj (ω (n + k)) ∈ B} =
      ((markovChainLaw ν (zhlStateKernel φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂))[|
          {ω | zhlStateProj (ω n) = zhlStateProj x}])
        {ω | zhlStateProj (ω (n + k)) ∈ B} ∧
    ((markovChainLaw ν (zhlStateKernel φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂))[|
          {ω | zhlStateProj (ω n) = zhlStateProj x}])
        {ω | zhlStateProj (ω (n + k)) ∈ B} =
      ((zhlReducedStateKernel φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ^ k) (zhlStateProj x)) B := by
  let P := zhlStateKernel φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂
  let μ := markovChainLaw ν P
  have hcam : IsCameronLumpable P zhlStateProj :=
    isCameronLumpable_zhlStateKernel φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂
  have hE_pi : MeasurableSet[Filtration.piLE n] E :=
    aggregatedFiltration_le_piLE zhlStateProj measurable_zhlStateProj n E hE
  refine ⟨hcam.cond_history_eq_fiber ν P measurable_zhlStateProj n k x hE_pi hE_sub hE_pos hB, ?_⟩
  have hfib_meas : MeasurableSet ({ω : ℕ → ZHLState | zhlStateProj (ω n) = zhlStateProj x}) :=
    Filtration.le Filtration.piLE n _
      (adapted_piLE_comp zhlStateProj measurable_zhlStateProj n
        (measurableSet_singleton (zhlStateProj x)))
  have hfib_pos : μ {ω : ℕ → ZHLState | zhlStateProj (ω n) = zhlStateProj x} ≠ 0 :=
    fun h0 ↦ hE_pos (measure_mono_null hE_sub h0)
  rw [cond_apply hfib_meas,
    hcam.markovChainLaw_inter_fiber_preimage_add ν P measurable_zhlStateProj n k x hB,
    ← mul_assoc, ENNReal.inv_mul_cancel hfib_pos (measure_ne_top _ _), one_mul,
    ← Measure.map_apply measurable_zhlStateProj hB, zhlStateKernel_pow_map_zhlStateProj]

end StateDimensionality

/-! ### Joint State–Event Dimensionality Reduction (`main.tex:250-259`) -/

section JointDimensionality

variable (φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂ : Set.Ioo (0 : ℝ) 1)

/-- At $q = (x, e)$, `(zhlRandomSystem ...).stateEventKernel q` is the product of the point mass
at `zhlUpdate ... x e` and `zhlEventKernel` evaluated at that updated state. -/
theorem zhlStateEventKernel_apply (q : ZHLState × ZHLEvent) :
    (zhlRandomSystem φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂).stateEventKernel q =
      (Measure.dirac (zhlUpdate φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂ q.1 q.2)).prod
        (zhlEventKernel (zhlUpdate φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂ q.1 q.2)) := by
  ext A hA
  rw [RandomSystemCompleteConnection.stateEventKernel_apply, zhlRandomSystem_kernel,
    zhlRandomSystem_update, Measure.compProd_apply hA,
    lintegral_dirac' _ (Kernel.measurable_kernel_prodMk_left hA),
    Measure.prod_apply hA, lintegral_dirac' _ (measurable_measure_prodMk_left hA)]

/-- At $q' = (vy, ar)$, `(zhlReducedRandomSystem ...).stateEventKernel q'` is the product of the
point mass at `zhlReducedUpdate ... vy ar` and `zhlReducedEventKernel` at that updated state. -/
theorem zhlReducedStateEventKernel_apply (q' : ZHLReducedState × ZHLReducedEvent) :
    (zhlReducedRandomSystem φ₁ φ₂ φ₃ φ₄ θ₁ θ₂).stateEventKernel q' =
      (Measure.dirac (zhlReducedUpdate φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ q'.1 q'.2)).prod
        (zhlReducedEventKernel (zhlReducedUpdate φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ q'.1 q'.2)) := by
  ext A hA
  rw [RandomSystemCompleteConnection.stateEventKernel_apply, zhlReducedRandomSystem_kernel,
    zhlReducedRandomSystem_update, Measure.compProd_apply hA,
    lintegral_dirac' _ (Kernel.measurable_kernel_prodMk_left hA),
    Measure.prod_apply hA, lintegral_dirac' _ (measurable_measure_prodMk_left hA)]

/-- Pushing forward the initial state-event joint distribution $\nu \otimes_{\mathrm{m}}
\mathrm{zhlEventKernel}$ under `zhlJointProj` gives
$(\nu.\mathrm{map}\ \mathrm{zhlStateProj}) \otimes_{\mathrm{m}} \mathrm{zhlReducedEventKernel}$. -/
theorem compProd_zhlEventKernel_map_zhlJointProj (ν : Measure ZHLState) [SFinite ν] :
    (ν ⊗ₘ zhlEventKernel).map zhlJointProj =
      (ν.map zhlStateProj) ⊗ₘ zhlReducedEventKernel := by
  ext A hA
  rw [Measure.map_apply measurable_zhlJointProj hA,
    Measure.compProd_apply (measurable_zhlJointProj hA), Measure.compProd_apply hA,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hA) measurable_zhlStateProj]
  refine lintegral_congr fun x ↦ ?_
  rw [← zhlEventKernel_map_zhlEventProj x,
    Measure.map_apply measurable_zhlEventProj (measurable_prodMk_left hA)]
  congr 1
  ext e; simp [zhlJointProj_apply]

/-- **Joint state-event intertwining under $\Phi \times \Psi$.** Pushing
`(zhlRandomSystem ...).stateEventKernel q` forward along `zhlJointProj` yields
`(zhlReducedRandomSystem ...).stateEventKernel (zhlJointProj q)`. -/
theorem zhlStateEventKernel_map_zhlJointProj (q : ZHLState × ZHLEvent) :
    ((zhlRandomSystem φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂).stateEventKernel q).map zhlJointProj =
      (zhlReducedRandomSystem φ₁ φ₂ φ₃ φ₄ θ₁ θ₂).stateEventKernel (zhlJointProj q) := by
  have hjp : zhlJointProj = Prod.map zhlStateProj zhlEventProj :=
    funext fun ⟨x, e⟩ ↦ zhlJointProj_def (x, e)
  rw [zhlStateEventKernel_apply, zhlReducedStateEventKernel_apply, zhlJointProj_def, hjp,
    ← Measure.map_prod_map _ _ measurable_zhlStateProj measurable_zhlEventProj,
    Measure.map_dirac _, zhlEventKernel_map_zhlEventProj,
    zhlStateProj_zhlUpdate]

/-- The full 3D ZHL state-event transition kernel satisfies Cameron's multi-step lumpability
condition with respect to the joint projection $\Phi \times \Psi$. -/
theorem isCameronLumpable_zhlStateEventKernel :
    IsCameronLumpable (zhlRandomSystem φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂).stateEventKernel zhlJointProj :=
  isCameronLumpable_of_intertwine (zhlRandomSystem φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂).stateEventKernel
    (zhlReducedRandomSystem φ₁ φ₂ φ₃ φ₄ θ₁ θ₂).stateEventKernel measurable_zhlJointProj
    (zhlStateEventKernel_map_zhlJointProj φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂)

/-- **Joint state-event reduction (path-law form, `main.tex:250-259`).** Starting from any finite
joint initial distribution $\mu$ on $\mathrm{ZHLState} \times \mathrm{ZHLEvent}$, the aggregated
joint process `zhlJointProj (ω n) = ((V_n, Y_n), (A_n, R_n))` has the exact Markov path law of the
reduced 2D ZHL random system. -/
theorem zhl_joint_reduced_aggregated_markov (μ : Measure (ZHLState × ZHLEvent))
    [IsFiniteMeasure μ] :
    aggregatedChainLaw μ (zhlRandomSystem φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂).stateEventKernel
        zhlJointProj =
      markovChainLaw (μ.map zhlJointProj)
        (zhlReducedRandomSystem φ₁ φ₂ φ₃ φ₄ θ₁ θ₂).stateEventKernel := by
  have hpath : aggregatedPath zhlJointProj = fun ω n ↦ zhlJointProj (ω n) :=
    funext fun ω ↦ aggregatedPath_def zhlJointProj ω
  rw [aggregatedChainLaw_def, hpath]
  exact Measure.markovChainLaw_map_comp μ
    (zhlRandomSystem φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂).stateEventKernel
    (zhlReducedRandomSystem φ₁ φ₂ φ₃ φ₄ θ₁ θ₂).stateEventKernel measurable_zhlJointProj
    (zhlStateEventKernel_map_zhlJointProj φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂)

/-- Projecting the full state-event trajectory `(zhlRandomSystem ...).stateEventChainLaw ν` along
`aggregatedPath zhlJointProj` gives `(zhlReducedRandomSystem ...).stateEventChainLaw (ν.map Φ)`. -/
theorem zhl_stateEventChainLaw_map_zhlJointProj (ν : Measure ZHLState) [IsFiniteMeasure ν] :
    ((zhlRandomSystem φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂).stateEventChainLaw ν).map
        (aggregatedPath zhlJointProj) =
      (zhlReducedRandomSystem φ₁ φ₂ φ₃ φ₄ θ₁ θ₂).stateEventChainLaw (ν.map zhlStateProj) := by
  have hpath : aggregatedPath zhlJointProj = fun ω n ↦ zhlJointProj (ω n) :=
    funext fun ω ↦ aggregatedPath_def zhlJointProj ω
  rw [hpath, RandomSystemCompleteConnection.stateEventChainLaw_def,
    RandomSystemCompleteConnection.stateEventChainLaw_def,
    zhlRandomSystem_kernel, zhlReducedRandomSystem_kernel,
    ← compProd_zhlEventKernel_map_zhlJointProj ν]
  exact Measure.markovChainLaw_map_comp (ν ⊗ₘ zhlEventKernel)
    (zhlRandomSystem φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂).stateEventKernel
    (zhlReducedRandomSystem φ₁ φ₂ φ₃ φ₄ θ₁ θ₂).stateEventKernel measurable_zhlJointProj
    (zhlStateEventKernel_map_zhlJointProj φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂)

/-- **Joint state-event reduction (filtered Markov chain form, `main.tex:250-259`).** Under the
3D ZHL state-event chain law, the projected sequence $n \mapsto ((V_n, Y_n), (A_n, R_n))$ is a
homogeneous Markov chain with transition kernel `(zhlReducedRandomSystem ...).stateEventKernel`
relative to its own natural aggregated filtration. -/
theorem isMarkovChain_zhl_joint_reduced (μ : Measure (ZHLState × ZHLEvent))
    [IsFiniteMeasure μ] :
    IsMarkovChain (aggregatedFiltration zhlJointProj measurable_zhlJointProj)
      (fun n (ω : ℕ → ZHLState × ZHLEvent) ↦ zhlJointProj (ω n))
      (zhlReducedRandomSystem φ₁ φ₂ φ₃ φ₄ θ₁ θ₂).stateEventKernel
      (markovChainLaw μ (zhlRandomSystem φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂).stateEventKernel) :=
  isMarkovChain_aggregatedFiltration_of_map_eq μ
    (zhlRandomSystem φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂).stateEventKernel
    (zhlReducedRandomSystem φ₁ φ₂ φ₃ φ₄ θ₁ θ₂).stateEventKernel measurable_zhlJointProj
    (zhlStateEventKernel_map_zhlJointProj φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂)

end JointDimensionality

/-! ### Intended-Domain Non-Vacuity Witnesses (Interior and Continuous Lebesgue on $[0, 1]^3$) -/

section NonVacuity

/-- Interior open-unit learning rate $1/4 \in (0, 1)$ used in ZHL non-vacuity witnesses. -/
def zhlSampleRate : Set.Ioo (0 : ℝ) 1 := ⟨1 / 4, by norm_num, by norm_num⟩

/-- Interior point $((1/2, 1/3), 1/4) \in [0, 1]^2 \times [0, 1]$ in the ZHL state space. -/
def zhlSampleState : ZHLState :=
  ((⟨1 / 2, by norm_num, by norm_num⟩, ⟨1 / 3, by norm_num, by norm_num⟩),
   ⟨1 / 4, by norm_num, by norm_num⟩)

/-- Distinct same-fiber interior point $((1/2, 1/3), 3/4) \in [0, 1]^2 \times [0, 1]$ sharing
`zhlStateProj` with `zhlSampleState`. -/
def zhlSampleStateAlt : ZHLState :=
  ((⟨1 / 2, by norm_num, by norm_num⟩, ⟨1 / 3, by norm_num, by norm_num⟩),
   ⟨3 / 4, by norm_num, by norm_num⟩)

/-- On an interior state and `((B, W), pos, white)` trial, `zhlUpdate` strictly increases the
position-bias coordinate $Z_n$. -/
theorem zhlSampleState_Z_update_nontrivial :
    zhlSampleState.2 <
      (zhlUpdate zhlSampleRate zhlSampleRate zhlSampleRate zhlSampleRate
        zhlSampleRate zhlSampleRate zhlSampleRate zhlSampleRate
        zhlSampleState (.blackLeftWhiteRight, .pos, .white)).2 := by
  rw [zhlUpdate_Z_pos_blackLeft]
  exact lt_linearInc (by norm_num [zhlSampleRate]) (by norm_num [zhlSampleState])

/-- Concrete interior-state non-vacuity witness for the ZHL model:
1. `zhlSampleState` and `zhlSampleStateAlt` are distinct states with the same $\Phi$-projection
   (so $\Phi$ is genuinely many-to-one), and `zhlEventKernel` differs strictly on their fibers.
2. Conditioning `zhlEventKernel` on $A_n = \mathrm{pos}$ cancels $Z_n$ and equals $1/2$ on both
   white and black arms, while `zhlUpdate` strictly changes $Z_n$ on position trials.
3. The 3D ZHL state and state-event kernels satisfy `IsCameronLumpable`, and the reduced 2D process
   is Markov under both `zhl_reduced_aggregated_markov` and `isMarkovChain_zhl_reduced`. -/
theorem zhlSample_nonvacuity_witness :
    zhlSampleState ≠ zhlSampleStateAlt ∧
      zhlStateProj zhlSampleState = zhlStateProj zhlSampleStateAlt ∧
      zhlEventKernel zhlSampleState {(.whiteLeftBlackRight, .pos, .white)} ≠
        zhlEventKernel zhlSampleStateAlt {(.whiteLeftBlackRight, .pos, .white)} ∧
      ((zhlEventKernel zhlSampleState)[|{e | e.2.1 = .pos}]) {e | e.2.2 = .white} =
        (2 : ℝ≥0∞)⁻¹ ∧
      ((zhlEventKernel zhlSampleState)[|{e | e.2.1 = .pos}]) {e | e.2.2 = .black} =
        (2 : ℝ≥0∞)⁻¹ ∧
      IsCameronLumpable
        (zhlStateKernel zhlSampleRate zhlSampleRate zhlSampleRate zhlSampleRate
          zhlSampleRate zhlSampleRate zhlSampleRate zhlSampleRate)
        zhlStateProj ∧
      aggregatedChainLaw (Measure.dirac zhlSampleState)
          (zhlStateKernel zhlSampleRate zhlSampleRate zhlSampleRate zhlSampleRate
            zhlSampleRate zhlSampleRate zhlSampleRate zhlSampleRate)
          zhlStateProj =
        markovChainLaw ((Measure.dirac zhlSampleState).map zhlStateProj)
          (zhlReducedStateKernel zhlSampleRate zhlSampleRate zhlSampleRate zhlSampleRate
            zhlSampleRate zhlSampleRate) ∧
      IsMarkovChain (aggregatedFiltration zhlStateProj measurable_zhlStateProj)
        (fun n ω ↦ zhlStateProj (ω n))
        (zhlReducedStateKernel zhlSampleRate zhlSampleRate zhlSampleRate zhlSampleRate
          zhlSampleRate zhlSampleRate)
        (markovChainLaw (Measure.dirac zhlSampleState)
          (zhlStateKernel zhlSampleRate zhlSampleRate zhlSampleRate zhlSampleRate
            zhlSampleRate zhlSampleRate zhlSampleRate zhlSampleRate)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_,
    isCameronLumpable_zhlStateKernel _ _ _ _ _ _ _ _,
    zhl_reduced_aggregated_markov _ _ _ _ _ _ _ _ _,
    isMarkovChain_zhl_reduced _ _ _ _ _ _ _ _ _⟩
  · intro h
    have hz := congrArg (fun x : ZHLState ↦ (x.2 : ℝ)) h
    norm_num [zhlSampleState, zhlSampleStateAlt] at hz
  · simp [zhlStateProj_apply, zhlSampleState, zhlSampleStateAlt]
  · rw [zhlEventKernel_apply_singleton, zhlEventKernel_apply_singleton,
      zhlEventProb_def, zhlEventProb_def]
    simp only [zhlEventProbReal_pos, zhlCondChoiceGivenPosReal_whiteLeft_white]
    have h1 : (1 / 2 : ℝ) * (1 - (zhlSampleState.1.1 : ℝ)) * (zhlSampleState.2 : ℝ) = 1 / 16 := by
      norm_num [zhlSampleState]
    have h2 : (1 / 2 : ℝ) * (1 - (zhlSampleStateAlt.1.1 : ℝ)) * (zhlSampleStateAlt.2 : ℝ) =
        3 / 16 := by
      norm_num [zhlSampleStateAlt]
    rw [h1, h2]
    intro heq
    have hinj := ENNReal.ofReal_eq_ofReal_iff (by norm_num) (by norm_num) |>.1 heq
    norm_num at hinj
  · exact zhlEventKernel_cond_pos_white zhlSampleState (by norm_num [zhlSampleState])
  · exact zhlEventKernel_cond_pos_black zhlSampleState (by norm_num [zhlSampleState])

/-- Continuous non-atomic Lebesgue probability measure on $[0, 1]$ (`unitInterval`), obtained by
restricting Lebesgue measure `volume` on $\mathbb{R}$ via `Subtype.val`. -/
def unitIntervalLeb : Measure unitInterval :=
  Measure.comap (Subtype.val : unitInterval → ℝ) volume

instance : IsProbabilityMeasure unitIntervalLeb := by
  refine ⟨?_⟩
  rw [unitIntervalLeb, (MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply,
    Set.image_univ, Subtype.range_coe, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]

instance : NullSingletonClass unitIntervalLeb := by
  refine ⟨fun y ↦ ?_⟩
  rw [unitIntervalLeb, (MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply,
    Set.image_singleton, Real.volume_singleton]

/-- Continuous non-atomic Lebesgue product probability measure on the 3D ZHL state space
$\mathrm{ZHLState} = ([0, 1] \times [0, 1]) \times [0, 1]$. -/
def zhlUniformInit : Measure ZHLState :=
  (unitIntervalLeb.prod unitIntervalLeb).prod unitIntervalLeb

instance : IsProbabilityMeasure zhlUniformInit := by
  unfold zhlUniformInit; infer_instance

instance : NullSingletonClass zhlUniformInit := by
  refine ⟨fun x ↦ ?_⟩
  have hsing : ({x} : Set ZHLState) = (({x.1.1} ×ˢ {x.1.2}) ×ˢ {x.2}) := by
    ext ⟨⟨v, y⟩, z⟩
    simp [Prod.ext_iff]
  rw [zhlUniformInit, hsing, Measure.prod_prod, Measure.prod_prod]
  simp [measure_singleton]

/-- **Continuous non-atomic non-vacuity witness on $[0, 1]^3$.** Starting from the uniform
Lebesgue product distribution `zhlUniformInit` on $[0, 1]^3$ (every singleton has measure $0$),
the 3D ZHL model satisfies Cameron lumpability and reduces faithfully to the 2D Markov chain on
$[0, 1]^2$, in path-law, filtered Markov chain, and conditional-expectation forms. -/
theorem zhl_uniformInit_nonvacuity :
    IsProbabilityMeasure zhlUniformInit ∧
      NullSingletonClass zhlUniformInit ∧
      IsCameronLumpable
        (zhlStateKernel zhlSampleRate zhlSampleRate zhlSampleRate zhlSampleRate
          zhlSampleRate zhlSampleRate zhlSampleRate zhlSampleRate)
        zhlStateProj ∧
      aggregatedChainLaw zhlUniformInit
          (zhlStateKernel zhlSampleRate zhlSampleRate zhlSampleRate zhlSampleRate
            zhlSampleRate zhlSampleRate zhlSampleRate zhlSampleRate)
          zhlStateProj =
        markovChainLaw (zhlUniformInit.map zhlStateProj)
          (zhlReducedStateKernel zhlSampleRate zhlSampleRate zhlSampleRate zhlSampleRate
            zhlSampleRate zhlSampleRate) ∧
      IsMarkovChain (aggregatedFiltration zhlStateProj measurable_zhlStateProj)
        (fun n ω ↦ zhlStateProj (ω n))
        (zhlReducedStateKernel zhlSampleRate zhlSampleRate zhlSampleRate zhlSampleRate
          zhlSampleRate zhlSampleRate)
        (markovChainLaw zhlUniformInit
          (zhlStateKernel zhlSampleRate zhlSampleRate zhlSampleRate zhlSampleRate
            zhlSampleRate zhlSampleRate zhlSampleRate zhlSampleRate)) ∧
      (∀ (n k : ℕ) {g : ZHLReducedState → ℝ},
        Measurable g → (∃ C : ℝ, ∀ vy : ZHLReducedState, ‖g vy‖ ≤ C) →
        (markovChainLaw zhlUniformInit
            (zhlStateKernel zhlSampleRate zhlSampleRate zhlSampleRate zhlSampleRate
              zhlSampleRate zhlSampleRate zhlSampleRate zhlSampleRate))[
            fun ω : ℕ → ZHLState ↦ g (zhlStateProj (ω (n + k))) |
            aggregatedFiltration zhlStateProj measurable_zhlStateProj n] =ᵐ[
          markovChainLaw zhlUniformInit
            (zhlStateKernel zhlSampleRate zhlSampleRate zhlSampleRate zhlSampleRate
              zhlSampleRate zhlSampleRate zhlSampleRate zhlSampleRate)]
          (markovChainLaw zhlUniformInit
            (zhlStateKernel zhlSampleRate zhlSampleRate zhlSampleRate zhlSampleRate
              zhlSampleRate zhlSampleRate zhlSampleRate zhlSampleRate))[
            fun ω : ℕ → ZHLState ↦ g (zhlStateProj (ω (n + k))) |
            MeasurableSpace.comap (fun ω : ℕ → ZHLState ↦ zhlStateProj (ω n)) inferInstance]) :=
  ⟨inferInstance,
   inferInstance,
   isCameronLumpable_zhlStateKernel _ _ _ _ _ _ _ _,
   zhl_reduced_aggregated_markov _ _ _ _ _ _ _ _ _,
   isMarkovChain_zhl_reduced _ _ _ _ _ _ _ _ _,
   fun n k _ hg hb ↦ zhl_reduced_condExp_markov _ _ _ _ _ _ _ _ zhlUniformInit n k hg hb⟩

end NonVacuity

end Papers.arxiv_2311_01476

end

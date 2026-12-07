module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junhyung Park, Simon Buchholz, Bernhard
   Schölkopf, Krikamol Muandet, "A Measure-Theoretic Axiomatisation of Causality",
   arXiv:2305.17139 (v1), https://arxiv.org/abs/2305.17139. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_17139.Defs

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.Kernel.Condexp

/-!
# Interventional Counterfactual Causal Spaces (Appendix E)

This module formalizes Appendix E (`\label{Scounterfactuals}`, Definition E.1 and its accompanying
remarks, lines 719–747 of `neurips2023_final.tex`) of Park, Buchholz, Schölkopf, and Muandet,
*A Measure-Theoretic Axiomatisation of Causality* (`arXiv:2305.17139v3`), under standard Lean
axioms:

1. **Basic consequences of Definition E.1**: nonemptiness of the sample space (`nonempty_space`),
   interventional determinism on $\mathscr{H}_S$ (`apply_of_measurableSet`), constancy in the
   observed argument at the trivial $\sigma$-algebra $\mathscr{F} = \bot$ (`K_bot_eq`), and
   recovery of the observational distribution at $S = \emptyset$ and $\mathscr{F} = \bot$
   (`K_empty_bot`).
2. **Recovery of `ProbabilityTheory.CausalSpace`**: specializing $\mathscr{F} = \bot$ in any
   `CounterfactualCausalSpace` induces a canonical `ProbabilityTheory.CausalSpace`
   (`toCausalSpace`, `toCausalSpace_obs`, `toCausalSpace_kernel_apply`).
3. **Canonical realization and non-vacuity (`ofStandardBorel`)**: on any standard Borel product
   space $\Omega = \prod_{t \in T} E_t$ equipped with a probability measure $\mathbb{P}$, pushing
   the regular conditional probability kernel `condExpKernel P mF η` forward along the coordinate
   patch map $\eta' \mapsto \mathrm{patchConfig}\,S\,\omega\,\eta'$ satisfies all six axioms of
   Definition E.1.

## Main declarations

- `Papers.arxiv_2305_17139.CounterfactualCausalSpace.nonempty_space`
- `Papers.arxiv_2305_17139.CounterfactualCausalSpace.apply_of_measurableSet`
- `Papers.arxiv_2305_17139.CounterfactualCausalSpace.K_bot_eq`
- `Papers.arxiv_2305_17139.CounterfactualCausalSpace.K_empty_bot`
- `Papers.arxiv_2305_17139.CounterfactualCausalSpace.toCausalSpace`
- `Papers.arxiv_2305_17139.CounterfactualCausalSpace.toCausalSpace_obs`
- `Papers.arxiv_2305_17139.CounterfactualCausalSpace.toCausalSpace_kernel_apply`
- `Papers.arxiv_2305_17139.CounterfactualCausalSpace.ofStandardBorel`

## Source correspondence

- `neurips2023_final.tex`, Appendix E, Definition E.1 (`\label{Dcounterfactual}`, lines 725–739):
  `CounterfactualCausalSpace` (defined in `Papers.arxiv-2305.17139.Defs`), `nonempty_space`,
  `apply_of_measurableSet`.
- `neurips2023_final.tex`, Appendix E, discussion after Definition E.1 (lines 740–747):
  `K_bot_eq`, `K_empty_bot`, `toCausalSpace`, `toCausalSpace_obs`, `toCausalSpace_kernel_apply`,
  and the canonical conditional-kernel realization `ofStandardBorel`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_17139

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

namespace CounterfactualCausalSpace

section BasicProperties

variable {T : Type*} {E : T → Type*} [∀ t, MeasurableSpace (E t)]

/-- The sample space of a `CounterfactualCausalSpace` is nonempty because $\mathbb{P}(\Omega) = 1$.
-/
theorem nonempty_space (CC : CounterfactualCausalSpace E) : Nonempty (∀ t, E t) :=
  CC.P.nonempty_of_neZero

/-- Counterfactual interventional determinism on $\mathscr{H}_S$: for $A \in \mathscr{H}_S$,
$K_{S, \mathscr{F}}(\omega, \eta, A) = 1_A(\omega)$. -/
theorem apply_of_measurableSet (CC : CounterfactualCausalSpace E) (S : Set T)
    (mF : MeasurableSpace (∀ t, E t)) (hmF : mF ≤ MeasurableSpace.pi) (ω η : ∀ t, E t)
    {A : Set (∀ t, E t)} (hA : MeasurableSet[cylinderEvents S] A) :
    CC.K S mF hmF ω η A = A.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω := by
  have h := CC.apply_inter S mF hmF ω η hA (@MeasurableSet.univ _ MeasurableSpace.pi)
  rwa [inter_univ, measure_univ, mul_one] at h

/-- At the trivial observation $\sigma$-algebra $\mathscr{F} = \bot$, $K_{S, \bot}(\omega, \eta)$
is independent of the observed outcome $\eta$. -/
theorem K_bot_eq (CC : CounterfactualCausalSpace E) (S : Set T) (ω η₁ η₂ : ∀ t, E t) :
    CC.K S ⊥ bot_le ω η₁ = CC.K S ⊥ bot_le ω η₂ := by
  ext A hA
  let f : (∀ t, E t) → ℝ≥0∞ := fun η ↦ CC.K S ⊥ bot_le ω η A
  have hf : Measurable[⊥] f := CC.measurable_snd S ⊥ bot_le ω hA
  have hpre : MeasurableSet[⊥] (f ⁻¹' {f η₁}) := hf (measurableSet_singleton (f η₁))
  rcases MeasurableSpace.measurableSet_bot_iff.mp hpre with hemp | huniv
  · exact False.elim (eq_empty_iff_forall_notMem.mp hemp η₁ rfl)
  · have hmem : η₂ ∈ f ⁻¹' {f η₁} := huniv ▸ trivial
    exact hmem.symm

/-- At $S = \emptyset$ and $\mathscr{F} = \bot$, $K_{\emptyset, \bot}(\omega, \eta) = \mathbb{P}$
for all $\omega, \eta \in \Omega$. -/
@[simp]
theorem K_empty_bot (CC : CounterfactualCausalSpace E) (ω η : ∀ t, E t) :
    CC.K ∅ ⊥ bot_le ω η = CC.P := by
  ext A hA
  rw [← measureReal_eq_measureReal_iff]
  have hae := CC.apply_empty ⊥ bot_le ω hA
  rw [condExp_bot, integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one] at hae
  have hconst : ∀ η', (CC.K ∅ ⊥ bot_le ω η').real A = (CC.K ∅ ⊥ bot_le ω η).real A := fun η' ↦ by
    rw [CC.K_bot_eq ∅ ω η' η]
  obtain ⟨η₀, hη₀⟩ := hae.exists
  dsimp only at hη₀
  rw [← hconst η₀, hη₀]

/-- Setting $\mathscr{F} = \bot = \{\emptyset, \Omega\}$ in a `CounterfactualCausalSpace` recovers
a `ProbabilityTheory.CausalSpace`. -/
@[expose] noncomputable def toCausalSpace (CC : CounterfactualCausalSpace E) : CausalSpace E :=
  let η₀ : ∀ t, E t := Classical.choice CC.nonempty_space
  { obs := CC.P
    isProbabilityMeasure_obs := CC.isProbabilityMeasure_P
    kernel := fun S ↦
      @Kernel.mk (∀ t, E t) (∀ t, E t) (cylinderEvents S) MeasurableSpace.pi
        (fun ω ↦ CC.K S ⊥ bot_le ω η₀)
        (by
          let _ : MeasurableSpace (∀ t, E t) := cylinderEvents S
          exact Measure.measurable_of_measurable_coe _ fun A hA ↦
            CC.measurable_fst S ⊥ bot_le η₀ hA)
    isMarkovKernel_kernel := fun S ↦ ⟨fun ω ↦ CC.isProbabilityMeasure_K S ⊥ bot_le ω η₀⟩
    kernel_empty := fun ω ↦ CC.K_empty_bot ω η₀
    kernel_inter_eq_indicator_mul := fun S ω _ _ hA hB ↦
      CC.apply_inter S ⊥ bot_le ω η₀ hA hB }

/-- The observational measure of `CC.toCausalSpace` is `CC.P`. -/
@[simp]
theorem toCausalSpace_obs (CC : CounterfactualCausalSpace E) :
    CC.toCausalSpace.obs = CC.P := rfl

/-- Evaluating the induced causal kernel `CC.toCausalSpace.kernel S ω` equals
`CC.K S ⊥ bot_le ω η` for any $\eta \in \Omega$. -/
theorem toCausalSpace_kernel_apply (CC : CounterfactualCausalSpace E) (S : Set T)
    (ω η : ∀ t, E t) :
    CC.toCausalSpace.kernel S ω = CC.K S ⊥ bot_le ω η := by
  dsimp [toCausalSpace]
  exact CC.K_bot_eq S ω (Classical.choice CC.nonempty_space) η

end BasicProperties

section StandardBorelRealization

variable {T : Type*} {E : T → Type*} [∀ t, MeasurableSpace (E t)]

private theorem measurable_patchConfig_right (S : Set T) (ω : ∀ t, E t) :
    Measurable (patchConfig S ω) := by
  refine measurable_pi_iff.mpr fun t ↦ ?_
  by_cases htS : t ∈ S
  · simp_rw [patchConfig_of_mem ω _ htS]
    exact measurable_const
  · simp_rw [patchConfig_of_notMem ω _ htS]
    exact measurable_pi_apply t

private theorem measurable_patchConfig_pi (S : Set T) :
    @Measurable ((∀ t, E t) × (∀ t, E t)) (∀ t, E t)
      ((cylinderEvents S).prod MeasurableSpace.pi) MeasurableSpace.pi
      (fun p ↦ patchConfig S p.1 p.2) := by
  have h := measurable_patchConfig_cylinderEvents (E := E) S Set.univ
  rwa [Set.union_univ, cylinderEvents_univ] at h

/-- Canonical realization of a `CounterfactualCausalSpace` on any standard Borel product space
$\Omega = \prod_{t \in T} E_t$ from any probability measure $\mathbb{P}$, defining
$K_{S, \mathscr{F}}(\omega, \eta, \cdot)$ as the pushforward of the regular conditional probability
kernel `condExpKernel P mF η` along $\eta' \mapsto \mathrm{patchConfig}\,S\,\omega\,\eta'$. -/
noncomputable def ofStandardBorel [StandardBorelSpace (∀ t, E t)]
    (P : Measure (∀ t, E t)) [IsProbabilityMeasure P] :
    CounterfactualCausalSpace E where
  P := P
  K S mF _ ω η :=
    @Measure.map _ _ MeasurableSpace.pi MeasurableSpace.pi
      (patchConfig S ω) (condExpKernel (mΩ := MeasurableSpace.pi) P mF η)
  isProbabilityMeasure_K S mF _ ω η :=
    ⟨by
      rw [@Measure.map_apply _ _ MeasurableSpace.pi MeasurableSpace.pi _ _
        (measurable_patchConfig_right S ω) univ (@MeasurableSet.univ _ MeasurableSpace.pi),
        preimage_univ, measure_univ]⟩
  measurable_fst S mF _ η {A} hA := by
    let μ := condExpKernel (mΩ := MeasurableSpace.pi) P mF η
    have heq : (fun ω ↦ @Measure.map _ _ MeasurableSpace.pi MeasurableSpace.pi
          (patchConfig S ω) μ A) =
        fun ω ↦ @lintegral _ MeasurableSpace.pi μ
          (fun η' ↦ A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (patchConfig S ω η')) := by
      ext ω
      rw [@Measure.map_apply _ _ MeasurableSpace.pi MeasurableSpace.pi μ _
        (measurable_patchConfig_right S ω) A hA]
      have hpre : (fun η' ↦ A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (patchConfig S ω η')) =
          (patchConfig S ω ⁻¹' A).indicator 1 := rfl
      rw [hpre, @lintegral_indicator_one _ MeasurableSpace.pi μ _
        (measurable_patchConfig_right S ω hA)]
    rw [heq]
    have hfg : @Measurable ((∀ t, E t) × (∀ t, E t)) ℝ≥0∞
        ((cylinderEvents S).prod MeasurableSpace.pi) _
        (fun p ↦ A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (patchConfig S p.1 p.2)) :=
      ((@measurable_const ℝ≥0∞ (∀ t, E t) _ MeasurableSpace.pi 1).indicator hA).comp
        (measurable_patchConfig_pi S)
    exact @Measurable.lintegral_prod_right' _ _ (cylinderEvents S) MeasurableSpace.pi μ _ _ hfg
  measurable_snd S mF _ ω {A} hA := by
    have heq : (fun η ↦ @Measure.map _ _ MeasurableSpace.pi MeasurableSpace.pi
          (patchConfig S ω) (condExpKernel (mΩ := MeasurableSpace.pi) P mF η) A) =
        fun η ↦ condExpKernel (mΩ := MeasurableSpace.pi) P mF η (patchConfig S ω ⁻¹' A) := by
      ext η
      exact @Measure.map_apply _ _ MeasurableSpace.pi MeasurableSpace.pi _ _
        (measurable_patchConfig_right S ω) A hA
    rw [heq]
    exact measurable_condExpKernel (mΩ := MeasurableSpace.pi)
      (measurable_patchConfig_right S ω hA)
  apply_empty mF hmF ω {A} hA := by
    have heq : (fun η ↦ (@Measure.map _ _ MeasurableSpace.pi MeasurableSpace.pi
          (patchConfig ∅ ω) (condExpKernel (mΩ := MeasurableSpace.pi) P mF η)).real A) =
        fun η ↦ (condExpKernel (mΩ := MeasurableSpace.pi) P mF η).real A := by
      ext η
      have hfn : patchConfig ∅ ω = id := funext fun η' ↦ patchConfig_empty ω η'
      have hmap_id : @Measure.map _ _ MeasurableSpace.pi MeasurableSpace.pi
          (patchConfig ∅ ω) (condExpKernel (mΩ := MeasurableSpace.pi) P mF η) =
          condExpKernel (mΩ := MeasurableSpace.pi) P mF η := by
        rw [hfn]
        exact @Measure.map_id _ MeasurableSpace.pi _
      rw [hmap_id]
    rw [heq]
    exact condExpKernel_ae_eq_condExp (mΩ := MeasurableSpace.pi) hmF hA
  apply_inter S mF _ ω η {A B} hA hB := by
    have hApi : MeasurableSet[MeasurableSpace.pi] A := cylinderEvents_le_pi A hA
    rw [@Measure.map_apply _ _ MeasurableSpace.pi MeasurableSpace.pi _ _
        (measurable_patchConfig_right S ω) (A ∩ B) (hApi.inter hB),
      @Measure.map_apply _ _ MeasurableSpace.pi MeasurableSpace.pi _ _
        (measurable_patchConfig_right S ω) B hB]
    by_cases hω : ω ∈ A
    · have hpre : patchConfig S ω ⁻¹' (A ∩ B) = patchConfig S ω ⁻¹' B := by
        ext η'
        simp [patchConfig_mem_cylinderEvents_iff hA ω η', hω]
      rw [hpre, indicator_of_mem hω, Pi.one_apply, one_mul]
    · have hpre : patchConfig S ω ⁻¹' (A ∩ B) = ∅ := by
        ext η'
        simp [patchConfig_mem_cylinderEvents_iff hA ω η', hω]
      rw [hpre, measure_empty, indicator_of_notMem hω, zero_mul]
  condExp_K_eq S {mF mG} hmFG hmG ω {A} hA := by
    let Aω : Set (∀ t, E t) := patchConfig S ω ⁻¹' A
    have hAω : MeasurableSet[MeasurableSpace.pi] Aω := measurable_patchConfig_right S ω hA
    have hmap : ∀ (m : MeasurableSpace (∀ t, E t)) (η : ∀ t, E t),
        (@Measure.map _ _ MeasurableSpace.pi MeasurableSpace.pi (patchConfig S ω)
          (condExpKernel (mΩ := MeasurableSpace.pi) P m η)).real A =
          (condExpKernel (mΩ := MeasurableSpace.pi) P m η).real Aω := fun m η ↦ by
      simp_rw [measureReal_def,
        @Measure.map_apply _ _ MeasurableSpace.pi MeasurableSpace.pi _ _
          (measurable_patchConfig_right S ω) A hA]
      rfl
    simp_rw [hmap]
    exact (condExp_congr_ae (m₀ := MeasurableSpace.pi) (m := mF)
        (condExpKernel_ae_eq_condExp (mΩ := MeasurableSpace.pi) hmG hAω)).trans
      ((condExp_condExp_of_le (m₀ := MeasurableSpace.pi) hmFG hmG).trans
        (condExpKernel_ae_eq_condExp (mΩ := MeasurableSpace.pi) (hmFG.trans hmG) hAω).symm)

end StandardBorelRealization

end CounterfactualCausalSpace

end Papers.arxiv_2305_17139

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Łukasz Stępień, "Adaptive step-size control
   for global approximation of SDEs driven by countably dimensional Wiener process",
   arXiv:2303.13171 (v1), https://arxiv.org/abs/2303.13171. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_13171.WienerIntegral
public import PaperLib.Probability.SDE.PathwiseFlow

import PaperLib.Probability.VariationalSPDE.CylindricalBdg

/-!
# Truncated Countably Dimensional SDEs, Solution Moments, and Truncation Error

This module formalizes Section 2 (`\label{findim_equation}`, Lemma 1 `\label{lemma_sol}`, and
Proposition 1 `\label{prop:infdim}`) of Łukasz Stępień, *Adaptive step-size control for global
approximation of SDEs driven by countably dimensional Wiener process* (`arXiv:2303.13171`,
submitted 2023-03-23) under standard Lean axioms:

1. **Strong solutions $X^M$ and $X = X^\infty$**: constructs
   `truncSol` ($X^M$) and `sol` ($X$) via the pathwise additive-noise flow `timeDepAdditiveFlow`,
   proving the integral equation `SolvesTimeDepAdditiveEqOn`, pathwise uniqueness,
   $\mathcal{F}_t$-strong measurability, and $L^2(P)$ membership (`memLp_truncSol`, `memLp_sol`).
2. **Lemma 1**: establishes uniform
   $L^2$-supremum bounds and $1/2$-Hölder $L^2$ increment regularity on $[0, T]$ independent of $M$
   and $\delta$ (`lemma_sol_bound_trunc`, `lemma_sol_bound_inf`, `lemma_sol_regularity_trunc`,
   `lemma_sol_regularity_inf`).
3. **Proposition 1**: establishes the $O(\delta(M))$ strong truncation
   error estimate `sup_{0 ≤ t ≤ T} ‖X(t) - X^M(t)‖_{L^2(Ω)} ≤ K₁ * δ(M)` (`prop_infdim`).

## Main declarations

* `Papers.arxiv_2303_13171.truncSol`, `Papers.arxiv_2303_13171.sol`,
  `Papers.arxiv_2303_13171.solvesTimeDepAdditiveEqOn_truncSol`,
  `Papers.arxiv_2303_13171.solvesTimeDepAdditiveEqOn_sol`,
  `Papers.arxiv_2303_13171.eqOn_truncSol_of_solvesTimeDepAdditiveEqOn`,
  `Papers.arxiv_2303_13171.eqOn_sol_of_solvesTimeDepAdditiveEqOn`,
  `Papers.arxiv_2303_13171.stronglyMeasurable_truncSol`,
  `Papers.arxiv_2303_13171.stronglyMeasurable_sol`, `Papers.arxiv_2303_13171.memLp_truncSol`,
  `Papers.arxiv_2303_13171.memLp_sol`: truncated and infinite-dimensional strong solutions.
* `Papers.arxiv_2303_13171.lemma_sol_bound_trunc`,
  `Papers.arxiv_2303_13171.lemma_sol_bound_inf`,
  `Papers.arxiv_2303_13171.lemma_sol_regularity_trunc`,
  `Papers.arxiv_2303_13171.lemma_sol_regularity_inf`, `Papers.arxiv_2303_13171.prop_infdim`:
  Lemma 1 and Proposition 1.

## Source correspondence

* `main.tex` (`arXiv:2303.13171`, submitted 2023-03-23):
  * `\label{findim_equation}`: `truncSol`, `sol`, `solvesTimeDepAdditiveEqOn_truncSol`,
    `solvesTimeDepAdditiveEqOn_sol`, `eqOn_truncSol_of_solvesTimeDepAdditiveEqOn`,
    `eqOn_sol_of_solvesTimeDepAdditiveEqOn`.
  * `\label{lemma_sol}`, `\label{lemma_sol_regularity}`:
    `lemma_sol_bound_trunc`, `lemma_sol_bound_inf`, `lemma_sol_regularity_trunc`,
    `lemma_sol_regularity_inf`.
  * `\label{prop:infdim}`: `prop_infdim`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2303_13171

/-! ### Section 1: Strong solutions $X^M$ and $X = X^\infty$ -/

section StrongSolutions

/-- Truncated strong solution $X^M$ (`M ∈ ℕ`) of `\label{findim_equation}` driven by the first
`M` Wiener coordinates. -/
noncomputable def truncSol {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (W : ℕ → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (T : ℝ) (a : ℝ → ℝ → ℝ) (σ : ℝ → SeqL2) (x₀ : ℝ) (M : ℕ) (t : ℝ) (ω : Ω) : ℝ :=
  timeDepAdditiveFlow T a (fun s ↦ wienerInt ℱ W P T σ M s.toNNReal ω) x₀ t

/-- Infinite-dimensional strong solution $X = X^\infty$ of `\label{main_equation}` /
`\label{findim_equation}` driven by the full countably dimensional Wiener process. -/
noncomputable def sol {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (W : ℕ → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (T : ℝ) (a : ℝ → ℝ → ℝ) (σ : ℝ → SeqL2) (x₀ : ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  timeDepAdditiveFlow T a (fun s ↦ wienerIntInf ℱ W P T σ s.toNNReal ω) x₀ t

/-- Definitional expansion of `truncSol`. -/
theorem truncSol_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (W : ℕ → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (T : ℝ) (a : ℝ → ℝ → ℝ) (σ : ℝ → SeqL2) (x₀ : ℝ) (M : ℕ) (t : ℝ) (ω : Ω) :
    truncSol ℱ W P T a σ x₀ M t ω =
      timeDepAdditiveFlow T a (fun s ↦ wienerInt ℱ W P T σ M s.toNNReal ω) x₀ t := by
  rw [truncSol]

/-- Definitional expansion of `sol`. -/
theorem sol_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (W : ℕ → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (T : ℝ) (a : ℝ → ℝ → ℝ) (σ : ℝ → SeqL2) (x₀ : ℝ) (t : ℝ) (ω : Ω) :
    sol ℱ W P T a σ x₀ t ω =
      timeDepAdditiveFlow T a (fun s ↦ wienerIntInf ℱ W P T σ s.toNNReal ω) x₀ t := by
  rw [sol]

/-- Initial condition `truncSol ... 0 ω = x₀`. -/
@[simp, grind =]
theorem truncSol_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (W : ℕ → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (T : ℝ) (a : ℝ → ℝ → ℝ) (σ : ℝ → SeqL2) (x₀ : ℝ) (M : ℕ) (ω : Ω) :
    truncSol ℱ W P T a σ x₀ M 0 ω = x₀ := by
  rw [truncSol_def, timeDepAdditiveFlow_zero]

/-- Initial condition `sol ... 0 ω = x₀`. -/
@[simp, grind =]
theorem sol_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (W : ℕ → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (T : ℝ) (a : ℝ → ℝ → ℝ) (σ : ℝ → SeqL2) (x₀ : ℝ) (ω : Ω) :
    sol ℱ W P T a σ x₀ 0 ω = x₀ := by
  rw [sol_def, timeDepAdditiveFlow_zero]

/-- Pathwise integral equation satisfied by `truncSol` on `[0, T]`. -/
theorem solvesTimeDepAdditiveEqOn_truncSol {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T C₁ C₂ : ℝ} {δ : ℕ → ℝ}
    {a : ℝ → ℝ → ℝ} {σ : ℝ → SeqL2} (ha : DriftHypotheses T C₁ a)
    (hσ : DiffusionHypotheses T C₂ δ σ) (x₀ : ℝ) (M : ℕ) (ω : Ω) :
    SolvesTimeDepAdditiveEqOn T a (fun s ↦ wienerInt ℱ W P T σ M s.toNNReal ω) x₀
      (fun t ↦ truncSol ℱ W P T a σ x₀ M t ω) :=
  solvesTimeDepAdditiveEqOn_timeDepAdditiveFlow ha.pos_T.le ha.cont_uncurry ha.a3
    (continuousOn_wienerInt hW hσ M ω) x₀

/-- Pathwise integral equation satisfied by `sol` on `[0, T]`. -/
theorem solvesTimeDepAdditiveEqOn_sol {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T C₁ C₂ : ℝ} {δ : ℕ → ℝ}
    {a : ℝ → ℝ → ℝ} {σ : ℝ → SeqL2} (ha : DriftHypotheses T C₁ a)
    (hσ : DiffusionHypotheses T C₂ δ σ) (x₀ : ℝ) (ω : Ω) :
    SolvesTimeDepAdditiveEqOn T a (fun s ↦ wienerIntInf ℱ W P T σ s.toNNReal ω) x₀
      (fun t ↦ sol ℱ W P T a σ x₀ t ω) :=
  solvesTimeDepAdditiveEqOn_timeDepAdditiveFlow ha.pos_T.le ha.cont_uncurry ha.a3
    (continuousOn_wienerIntInf hW hσ ω) x₀

/-- Sample-path continuity of `truncSol` on `[0, T]`. -/
theorem continuousOn_truncSol {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T C₁ C₂ : ℝ} {δ : ℕ → ℝ}
    {a : ℝ → ℝ → ℝ} {σ : ℝ → SeqL2} (ha : DriftHypotheses T C₁ a)
    (hσ : DiffusionHypotheses T C₂ δ σ) (x₀ : ℝ) (M : ℕ) (ω : Ω) :
    ContinuousOn (fun t ↦ truncSol ℱ W P T a σ x₀ M t ω) (Icc 0 T) :=
  (solvesTimeDepAdditiveEqOn_truncSol hW ha hσ x₀ M ω).continuousOn

/-- Sample-path continuity of `sol` on `[0, T]`. -/
theorem continuousOn_sol {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T C₁ C₂ : ℝ} {δ : ℕ → ℝ}
    {a : ℝ → ℝ → ℝ} {σ : ℝ → SeqL2} (ha : DriftHypotheses T C₁ a)
    (hσ : DiffusionHypotheses T C₂ δ σ) (x₀ : ℝ) (ω : Ω) :
    ContinuousOn (fun t ↦ sol ℱ W P T a σ x₀ t ω) (Icc 0 T) :=
  (solvesTimeDepAdditiveEqOn_sol hW ha hσ x₀ ω).continuousOn

/-- Pathwise uniqueness for `truncSol` on `[0, T]`. -/
theorem eqOn_truncSol_of_solvesTimeDepAdditiveEqOn {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T C₁ C₂ : ℝ} {δ : ℕ → ℝ}
    {a : ℝ → ℝ → ℝ} {σ : ℝ → SeqL2} (ha : DriftHypotheses T C₁ a)
    (hσ : DiffusionHypotheses T C₂ δ σ) (x₀ : ℝ) (M : ℕ) {γ : ℝ → ℝ} (ω : Ω)
    (hγ : SolvesTimeDepAdditiveEqOn T a (fun s ↦ wienerInt ℱ W P T σ M s.toNNReal ω) x₀ γ) :
    EqOn γ (fun t ↦ truncSol ℱ W P T a σ x₀ M t ω) (Icc 0 T) :=
  eqOn_timeDepAdditiveFlow_of_solvesTimeDepAdditiveEqOn ha.pos_T.le ha.cont_uncurry ha.a3
    (continuousOn_wienerInt hW hσ M ω) hγ

/-- Pathwise uniqueness for `sol` on `[0, T]`. -/
theorem eqOn_sol_of_solvesTimeDepAdditiveEqOn {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T C₁ C₂ : ℝ} {δ : ℕ → ℝ}
    {a : ℝ → ℝ → ℝ} {σ : ℝ → SeqL2} (ha : DriftHypotheses T C₁ a)
    (hσ : DiffusionHypotheses T C₂ δ σ) (x₀ : ℝ) {γ : ℝ → ℝ} (ω : Ω)
    (hγ : SolvesTimeDepAdditiveEqOn T a (fun s ↦ wienerIntInf ℱ W P T σ s.toNNReal ω) x₀ γ) :
    EqOn γ (fun t ↦ sol ℱ W P T a σ x₀ t ω) (Icc 0 T) :=
  eqOn_timeDepAdditiveFlow_of_solvesTimeDepAdditiveEqOn ha.pos_T.le ha.cont_uncurry ha.a3
    (continuousOn_wienerIntInf hW hσ ω) hγ

private lemma stronglyMeasurable_timeDepAdditiveFlow_of_Iic {T L : ℝ} (hT : 0 ≤ T)
    {a : ℝ → ℝ → ℝ} (ha_cont : ContinuousOn (Function.uncurry a) (Icc 0 T ×ˢ univ))
    (ha_lip : ∀ s ∈ Icc 0 T, ∀ x y, |a s x - a s y| ≤ L * |x - y|) (x₀ : ℝ)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {w : ℝ≥0 → Ω → ℝ}
    (hw_adap : ∀ s ≤ (⟨T, hT⟩ : ℝ≥0), StronglyMeasurable[ℱ s] (w s))
    (hw_cont : ∀ ω, ContinuousOn (fun s : ℝ≥0 ↦ w s ω) (Iic ⟨T, hT⟩))
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    StronglyMeasurable[ℱ t.toNNReal]
      (fun ω ↦ timeDepAdditiveFlow T a (fun s ↦ w s.toNNReal ω) x₀ t) := by
  let w' : ℝ≥0 → Ω → ℝ := fun s ω ↦ w (min s ⟨T, hT⟩) ω
  have hw'_adap : Adapted ℱ w' := fun s ↦
    ((hw_adap (min s ⟨T, hT⟩) (min_le_right s _)).mono (ℱ.mono (min_le_left s _))).measurable
  have hw'_cont : ∀ ω, Continuous (w' · ω) := fun ω ↦
    (hw_cont ω).comp_continuous (continuous_id.min continuous_const) fun s ↦ min_le_right s _
  have hsm := stronglyMeasurable_timeDepAdditiveFlow_of_nonneg ha_cont ha_lip x₀
    hw'_adap hw'_cont ht0 htT
  have heq : (fun ω ↦ timeDepAdditiveFlow T a (fun s ↦ w' s.toNNReal ω) x₀ t) =
      (fun ω ↦ timeDepAdditiveFlow T a (fun s ↦ w s.toNNReal ω) x₀ t) := by
    ext ω
    have hw1 : ContinuousOn (fun s ↦ w' s.toNNReal ω) (Icc 0 T) :=
      ((hw'_cont ω).comp continuous_real_toNNReal).continuousOn
    have hw2 : ContinuousOn (fun s ↦ w s.toNNReal ω) (Icc 0 T) :=
      (hw_cont ω).comp continuous_real_toNNReal.continuousOn fun s hs ↦
        Real.toNNReal_le_iff_le_coe.mpr hs.2
    have hcongr : EqOn (fun s ↦ w' s.toNNReal ω) (fun s ↦ w s.toNNReal ω) (Icc 0 T) := by
      intro s hs
      have hle : s.toNNReal ≤ ⟨T, hT⟩ := Real.toNNReal_le_iff_le_coe.mpr hs.2
      simp [w', min_eq_left hle]
    exact timeDepAdditiveFlow_congr_on_Icc hT le_rfl ha_cont ha_lip hw1 hw2 hcongr x₀ ⟨ht0, htT⟩
  rwa [heq] at hsm

/-- `ℱ_{t}`-strong measurability of `truncSol ... t` for `0 ≤ t ≤ T`. -/
theorem stronglyMeasurable_truncSol {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T C₁ C₂ : ℝ} {δ : ℕ → ℝ}
    {a : ℝ → ℝ → ℝ} {σ : ℝ → SeqL2} (ha : DriftHypotheses T C₁ a)
    (hσ : DiffusionHypotheses T C₂ δ σ) (x₀ : ℝ) (M : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    StronglyMeasurable[ℱ t.toNNReal] (truncSol ℱ W P T a σ x₀ M t) := by
  have hI := isCylindricalHSWienerIntegral_wienerInt hW hσ M
  exact stronglyMeasurable_timeDepAdditiveFlow_of_Iic ha.pos_T.le ha.cont_uncurry ha.a3 x₀
    (fun _ hs ↦ hI.hasContinuousSupMoment.stronglyAdapted hs)
    hI.hasContinuousSupMoment.continuousOn_path ht0 htT

/-- `ℱ_{t}`-strong measurability of `sol ... t` for `0 ≤ t ≤ T`. -/
theorem stronglyMeasurable_sol {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T C₁ C₂ : ℝ} {δ : ℕ → ℝ}
    {a : ℝ → ℝ → ℝ} {σ : ℝ → SeqL2} (ha : DriftHypotheses T C₁ a)
    (hσ : DiffusionHypotheses T C₂ δ σ) (x₀ : ℝ) {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    StronglyMeasurable[ℱ t.toNNReal] (sol ℱ W P T a σ x₀ t) := by
  have hI := isCylindricalHSWienerIntegral_wienerIntInf hW hσ
  exact stronglyMeasurable_timeDepAdditiveFlow_of_Iic ha.pos_T.le ha.cont_uncurry ha.a3 x₀
    (fun _ hs ↦ hI.hasContinuousSupMoment.stronglyAdapted hs)
    hI.hasContinuousSupMoment.continuousOn_path ht0 htT

end StrongSolutions

/-! ### Section 2: Lemma 1 and Proposition 1 -/

section Lemma1AndProp1

private lemma sq_add_le_two_sq_add_two_sq (a b : ℝ) :
    (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

private lemma sSup_abs_image_Iic_le {T : ℝ} (hT : 0 ≤ T) {f : ℝ≥0 → ℝ}
    (hf : ContinuousOn (fun s : ℝ ↦ f s.toNNReal) (Icc 0 T)) {s : ℝ} (hs : s ∈ Icc 0 T) :
    |f s.toNNReal| ≤ sSup ((fun u : ℝ≥0 ↦ |f u|) '' Iic ⟨T, hT⟩) := by
  have hcont : ContinuousOn f (Iic ⟨T, hT⟩) := by
    have hcomp : f = (fun r : ℝ ↦ f r.toNNReal) ∘ ((↑) : ℝ≥0 → ℝ) := by
      ext u; simp
    rw [hcomp]
    exact hf.comp continuous_subtype_val.continuousOn fun u hu ↦
      ⟨NNReal.coe_nonneg u, NNReal.coe_le_coe.mpr hu⟩
  exact abs_le_sSup_image_Iic (Real.toNNReal_le_iff_le_coe.mpr hs.2) hcont

private lemma zero_le_sSup_abs_image_Iic {T : ℝ} (hT : 0 ≤ T) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 T)) :
    0 ≤ sSup ((fun t : ℝ≥0 ↦ |g (t : ℝ)|) '' Iic ⟨T, hT⟩) := by
  have hcont : ContinuousOn (fun t : ℝ≥0 ↦ g (t : ℝ)) (Iic ⟨T, hT⟩) :=
    hg.comp continuous_subtype_val.continuousOn fun u hu ↦
      ⟨NNReal.coe_nonneg u, NNReal.coe_le_coe.mpr hu⟩
  exact (abs_nonneg _).trans (abs_le_sSup_image_Iic (t := 0) (NNReal.coe_nonneg _) hcont)

/-- Lemma 1: uniform $L^2$-supremum bound on `[0, T]` for `truncSol`,
with a constant `K > 0` independent of the truncation dimension `M` and decay sequence `δ`. -/
theorem lemma_sol_bound_trunc {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T C₁ C₂ : ℝ} {δ : ℕ → ℝ}
    {a : ℝ → ℝ → ℝ} {σ : ℝ → SeqL2} (ha : DriftHypotheses T C₁ a)
    (hσ : DiffusionHypotheses T C₂ δ σ) (x₀ : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ M : ℕ,
      ∫ ω, (sSup ((fun t : ℝ≥0 ↦ |truncSol ℱ W P T a σ x₀ M (t : ℝ) ω|) ''
        Iic ⟨T, hσ.pos_T.le⟩)) ^ 2 ∂P ≤ K := by
  have := hW.isProbabilityMeasure
  let A₀ : ℝ := (|x₀| + C₁ * T) * Real.exp (C₁ * T)
  let B₀ : ℝ := Real.exp (C₁ * T)
  let K : ℝ := max 1 (2 * A₀ ^ 2 + 2 * B₀ ^ 2 * (4 * (C₂ * (1 + T)) ^ 2 * T))
  refine ⟨K, by positivity, fun M ↦ ?_⟩
  let S_W (ω : Ω) : ℝ :=
    sSup ((fun t : ℝ≥0 ↦ |wienerInt ℱ W P T σ M t ω|) '' Iic ⟨T, hσ.pos_T.le⟩)
  let S_X (ω : Ω) : ℝ :=
    sSup ((fun t : ℝ≥0 ↦ |truncSol ℱ W P T a σ x₀ M (t : ℝ) ω|) '' Iic ⟨T, hσ.pos_T.le⟩)
  obtain ⟨hSW_mem, hSW_int⟩ := integral_sq_sSup_wienerInt_le hW hσ M
  have hSX_le (ω : Ω) : S_X ω ≤ A₀ + B₀ * S_W ω := by
    have hne : ((fun t : ℝ≥0 ↦ |truncSol ℱ W P T a σ x₀ M (t : ℝ) ω|) ''
        Iic ⟨T, hσ.pos_T.le⟩).Nonempty :=
      ⟨|truncSol ℱ W P T a σ x₀ M 0 ω|, 0, NNReal.coe_nonneg _, rfl⟩
    refine csSup_le hne ?_
    rintro _ ⟨t, ht, rfl⟩
    have htT : (t : ℝ) ∈ Icc 0 T := ⟨NNReal.coe_nonneg t, NNReal.coe_le_coe.mpr ht⟩
    have hw_bd : ∀ s ∈ Icc 0 T,
        |wienerInt ℱ W P T σ M s.toNNReal ω - wienerInt ℱ W P T σ M 0 ω| ≤ S_W ω := by
      intro s hs
      rw [wienerInt_zero, sub_zero]
      exact sSup_abs_image_Iic_le (f := fun v : ℝ≥0 ↦ wienerInt ℱ W P T σ M v ω)
        hσ.pos_T.le (continuousOn_wienerInt hW hσ M ω) hs
    have hw_bd' : ∀ s ∈ Icc 0 T,
        |wienerInt ℱ W P T σ M s.toNNReal ω -
          wienerInt ℱ W P T σ M (0 : ℝ).toNNReal ω| ≤ S_W ω := by
      simpa [Real.toNNReal_zero] using hw_bd
    have hflow := abs_timeDepAdditiveFlow_le ha.pos_T.le ha.cont_uncurry ha.a2 ha.a3
      (continuousOn_wienerInt hW hσ M ω) hw_bd' x₀ htT
    have hexp : Real.exp (C₁ * (t : ℝ)) ≤ Real.exp (C₁ * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht) ha.pos_C₁.le)
    have hnn : 0 ≤ |x₀| + C₁ * T + S_W ω := by
      have hSW0 : 0 ≤ S_W ω := (abs_nonneg _).trans (hw_bd 0 ⟨le_rfl, ha.pos_T.le⟩)
      positivity [ha.pos_C₁.le, ha.pos_T.le]
    calc |truncSol ℱ W P T a σ x₀ M (t : ℝ) ω|
        ≤ (|x₀| + C₁ * T + S_W ω) * Real.exp (C₁ * (t : ℝ)) := hflow
      _ ≤ (|x₀| + C₁ * T + S_W ω) * Real.exp (C₁ * T) :=
          mul_le_mul_of_nonneg_left hexp hnn
      _ = A₀ + B₀ * S_W ω := by dsimp only [A₀, B₀]; ring
  have hSX_nn (ω : Ω) : 0 ≤ S_X ω :=
    zero_le_sSup_abs_image_Iic hσ.pos_T.le (continuousOn_truncSol hW ha hσ x₀ M ω)
  have hSX_sq (ω : Ω) : S_X ω ^ 2 ≤ 2 * A₀ ^ 2 + 2 * B₀ ^ 2 * S_W ω ^ 2 := by
    calc S_X ω ^ 2 ≤ (A₀ + B₀ * S_W ω) ^ 2 := pow_le_pow_left₀ (hSX_nn ω) (hSX_le ω) 2
      _ ≤ 2 * A₀ ^ 2 + 2 * (B₀ * S_W ω) ^ 2 := sq_add_le_two_sq_add_two_sq _ _
      _ = 2 * A₀ ^ 2 + 2 * B₀ ^ 2 * S_W ω ^ 2 := by ring
  have hSX_meas : AEStronglyMeasurable S_X P := by
    refine (measurable_sSup_abs_image_Iic (T := ⟨T, hσ.pos_T.le⟩)
      (fun t ht ↦ ?_)
      (fun ω ↦ (continuousOn_truncSol hW ha hσ x₀ M ω).comp continuous_subtype_val.continuousOn
        fun u hu ↦ ⟨NNReal.coe_nonneg u, NNReal.coe_le_coe.mpr hu⟩)).aestronglyMeasurable
    have hsm := stronglyMeasurable_truncSol hW ha hσ x₀ M (NNReal.coe_nonneg t)
      (NNReal.coe_le_coe.mpr ht)
    rw [Real.toNNReal_coe] at hsm
    exact hsm.mono (ℱ.le t)
  have hrhs1 : Integrable (fun _ : Ω ↦ 2 * A₀ ^ 2) P := integrable_const _
  have hrhs2 : Integrable (fun ω ↦ 2 * B₀ ^ 2 * S_W ω ^ 2) P := hSW_mem.integrable_sq.const_mul _
  have hrhs_int : Integrable (fun ω ↦ 2 * A₀ ^ 2 + 2 * B₀ ^ 2 * S_W ω ^ 2) P := hrhs1.add hrhs2
  have hSX_int_sq : Integrable (fun ω ↦ S_X ω ^ 2) P := by
    refine Integrable.mono' hrhs_int (hSX_meas.pow 2) (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hSX_sq ω
  calc ∫ ω, S_X ω ^ 2 ∂P
      ≤ ∫ ω, (2 * A₀ ^ 2 + 2 * B₀ ^ 2 * S_W ω ^ 2) ∂P := integral_mono hSX_int_sq hrhs_int hSX_sq
    _ = 2 * A₀ ^ 2 + 2 * B₀ ^ 2 * ∫ ω, S_W ω ^ 2 ∂P := by
        rw [integral_add hrhs1 hrhs2, integral_const, integral_const_mul]
        simp
    _ ≤ 2 * A₀ ^ 2 + 2 * B₀ ^ 2 * (4 * (C₂ * (1 + T)) ^ 2 * T) := by
        gcongr
    _ ≤ K := le_max_right _ _

/-- Lemma 1: $L^2$-supremum bound on `[0, T]` for `sol`. -/
theorem lemma_sol_bound_inf {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T C₁ C₂ : ℝ} {δ : ℕ → ℝ}
    {a : ℝ → ℝ → ℝ} {σ : ℝ → SeqL2} (ha : DriftHypotheses T C₁ a)
    (hσ : DiffusionHypotheses T C₂ δ σ) (x₀ : ℝ) :
    ∃ K : ℝ, 0 < K ∧
      ∫ ω, (sSup ((fun t : ℝ≥0 ↦ |sol ℱ W P T a σ x₀ (t : ℝ) ω|) ''
        Iic ⟨T, hσ.pos_T.le⟩)) ^ 2 ∂P ≤ K := by
  have := hW.isProbabilityMeasure
  let A₀ : ℝ := (|x₀| + C₁ * T) * Real.exp (C₁ * T)
  let B₀ : ℝ := Real.exp (C₁ * T)
  let K : ℝ := max 1 (2 * A₀ ^ 2 + 2 * B₀ ^ 2 * (4 * (C₂ * (1 + T)) ^ 2 * T))
  refine ⟨K, by positivity, ?_⟩
  let S_W (ω : Ω) : ℝ :=
    sSup ((fun t : ℝ≥0 ↦ |wienerIntInf ℱ W P T σ t ω|) '' Iic ⟨T, hσ.pos_T.le⟩)
  let S_X (ω : Ω) : ℝ :=
    sSup ((fun t : ℝ≥0 ↦ |sol ℱ W P T a σ x₀ (t : ℝ) ω|) '' Iic ⟨T, hσ.pos_T.le⟩)
  obtain ⟨hSW_mem, hSW_int⟩ := integral_sq_sSup_wienerIntInf_le hW hσ
  have hSX_le (ω : Ω) : S_X ω ≤ A₀ + B₀ * S_W ω := by
    have hne : ((fun t : ℝ≥0 ↦ |sol ℱ W P T a σ x₀ (t : ℝ) ω|) ''
        Iic ⟨T, hσ.pos_T.le⟩).Nonempty :=
      ⟨|sol ℱ W P T a σ x₀ 0 ω|, 0, NNReal.coe_nonneg _, rfl⟩
    refine csSup_le hne ?_
    rintro _ ⟨t, ht, rfl⟩
    have htT : (t : ℝ) ∈ Icc 0 T := ⟨NNReal.coe_nonneg t, NNReal.coe_le_coe.mpr ht⟩
    have hw_bd : ∀ s ∈ Icc 0 T,
        |wienerIntInf ℱ W P T σ s.toNNReal ω - wienerIntInf ℱ W P T σ 0 ω| ≤ S_W ω := by
      intro s hs
      rw [wienerIntInf_zero, sub_zero]
      exact sSup_abs_image_Iic_le (f := fun v : ℝ≥0 ↦ wienerIntInf ℱ W P T σ v ω)
        hσ.pos_T.le (continuousOn_wienerIntInf hW hσ ω) hs
    have hw_bd' : ∀ s ∈ Icc 0 T,
        |wienerIntInf ℱ W P T σ s.toNNReal ω -
          wienerIntInf ℱ W P T σ (0 : ℝ).toNNReal ω| ≤ S_W ω := by
      simpa [Real.toNNReal_zero] using hw_bd
    have hflow := abs_timeDepAdditiveFlow_le ha.pos_T.le ha.cont_uncurry ha.a2 ha.a3
      (continuousOn_wienerIntInf hW hσ ω) hw_bd' x₀ htT
    have hexp : Real.exp (C₁ * (t : ℝ)) ≤ Real.exp (C₁ * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht) ha.pos_C₁.le)
    have hnn : 0 ≤ |x₀| + C₁ * T + S_W ω := by
      have hSW0 : 0 ≤ S_W ω := (abs_nonneg _).trans (hw_bd 0 ⟨le_rfl, ha.pos_T.le⟩)
      positivity [ha.pos_C₁.le, ha.pos_T.le]
    calc |sol ℱ W P T a σ x₀ (t : ℝ) ω|
        ≤ (|x₀| + C₁ * T + S_W ω) * Real.exp (C₁ * (t : ℝ)) := hflow
      _ ≤ (|x₀| + C₁ * T + S_W ω) * Real.exp (C₁ * T) :=
          mul_le_mul_of_nonneg_left hexp hnn
      _ = A₀ + B₀ * S_W ω := by dsimp only [A₀, B₀]; ring
  have hSX_nn (ω : Ω) : 0 ≤ S_X ω :=
    zero_le_sSup_abs_image_Iic hσ.pos_T.le (continuousOn_sol hW ha hσ x₀ ω)
  have hSX_sq (ω : Ω) : S_X ω ^ 2 ≤ 2 * A₀ ^ 2 + 2 * B₀ ^ 2 * S_W ω ^ 2 := by
    calc S_X ω ^ 2 ≤ (A₀ + B₀ * S_W ω) ^ 2 := pow_le_pow_left₀ (hSX_nn ω) (hSX_le ω) 2
      _ ≤ 2 * A₀ ^ 2 + 2 * (B₀ * S_W ω) ^ 2 := sq_add_le_two_sq_add_two_sq _ _
      _ = 2 * A₀ ^ 2 + 2 * B₀ ^ 2 * S_W ω ^ 2 := by ring
  have hSX_meas : AEStronglyMeasurable S_X P := by
    refine (measurable_sSup_abs_image_Iic (T := ⟨T, hσ.pos_T.le⟩)
      (fun t ht ↦ ?_)
      (fun ω ↦ (continuousOn_sol hW ha hσ x₀ ω).comp continuous_subtype_val.continuousOn
        fun u hu ↦ ⟨NNReal.coe_nonneg u, NNReal.coe_le_coe.mpr hu⟩)).aestronglyMeasurable
    have hsm := stronglyMeasurable_sol hW ha hσ x₀ (NNReal.coe_nonneg t)
      (NNReal.coe_le_coe.mpr ht)
    rw [Real.toNNReal_coe] at hsm
    exact hsm.mono (ℱ.le t)
  have hrhs1 : Integrable (fun _ : Ω ↦ 2 * A₀ ^ 2) P := integrable_const _
  have hrhs2 : Integrable (fun ω ↦ 2 * B₀ ^ 2 * S_W ω ^ 2) P := hSW_mem.integrable_sq.const_mul _
  have hrhs_int : Integrable (fun ω ↦ 2 * A₀ ^ 2 + 2 * B₀ ^ 2 * S_W ω ^ 2) P := hrhs1.add hrhs2
  have hSX_int_sq : Integrable (fun ω ↦ S_X ω ^ 2) P := by
    refine Integrable.mono' hrhs_int (hSX_meas.pow 2) (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hSX_sq ω
  calc ∫ ω, S_X ω ^ 2 ∂P
      ≤ ∫ ω, (2 * A₀ ^ 2 + 2 * B₀ ^ 2 * S_W ω ^ 2) ∂P := integral_mono hSX_int_sq hrhs_int hSX_sq
    _ = 2 * A₀ ^ 2 + 2 * B₀ ^ 2 * ∫ ω, S_W ω ^ 2 ∂P := by
        rw [integral_add hrhs1 hrhs2, integral_const, integral_const_mul]
        simp
    _ ≤ 2 * A₀ ^ 2 + 2 * B₀ ^ 2 * (4 * (C₂ * (1 + T)) ^ 2 * T) := by
        gcongr
    _ ≤ K := le_max_right _ _

/-- `MemLp (truncSol ... t) 2 P` for every `t ∈ [0, T]`. -/
theorem memLp_truncSol {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T C₁ C₂ : ℝ} {δ : ℕ → ℝ}
    {a : ℝ → ℝ → ℝ} {σ : ℝ → SeqL2} (ha : DriftHypotheses T C₁ a)
    (hσ : DiffusionHypotheses T C₂ δ σ) (x₀ : ℝ) (M : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    MemLp (truncSol ℱ W P T a σ x₀ M t) 2 P := by
  have := hW.isProbabilityMeasure
  let A₀ : ℝ := (|x₀| + C₁ * T) * Real.exp (C₁ * T)
  let B₀ : ℝ := Real.exp (C₁ * T)
  let S_W (ω : Ω) : ℝ :=
    sSup ((fun u : ℝ≥0 ↦ |wienerInt ℱ W P T σ M u ω|) '' Iic ⟨T, hσ.pos_T.le⟩)
  obtain ⟨hSW_mem, _⟩ := integral_sq_sSup_wienerInt_le hW hσ M
  have hmeas : AEStronglyMeasurable (truncSol ℱ W P T a σ x₀ M t) P :=
    ((stronglyMeasurable_truncSol hW ha hσ x₀ M ht.1 ht.2).mono
      (ℱ.le t.toNNReal)).aestronglyMeasurable
  have hrhs_int : Integrable (fun ω ↦ 2 * A₀ ^ 2 + 2 * B₀ ^ 2 * S_W ω ^ 2) P :=
    (integrable_const _).add (hSW_mem.integrable_sq.const_mul _)
  refine (memLp_two_iff_integrable_sq hmeas).mpr
    (Integrable.mono' hrhs_int (hmeas.pow 2) (.of_forall fun ω ↦ ?_))
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hw_bd : ∀ s ∈ Icc 0 T,
      |wienerInt ℱ W P T σ M s.toNNReal ω - wienerInt ℱ W P T σ M 0 ω| ≤ S_W ω := by
    intro s hs; rw [wienerInt_zero, sub_zero]
    exact sSup_abs_image_Iic_le (f := fun v : ℝ≥0 ↦ wienerInt ℱ W P T σ M v ω)
      hσ.pos_T.le (continuousOn_wienerInt hW hσ M ω) hs
  have hw_bd' : ∀ s ∈ Icc 0 T,
      |wienerInt ℱ W P T σ M s.toNNReal ω - wienerInt ℱ W P T σ M (0 : ℝ).toNNReal ω| ≤ S_W ω := by
    simpa [Real.toNNReal_zero] using hw_bd
  have hflow := abs_timeDepAdditiveFlow_le ha.pos_T.le ha.cont_uncurry ha.a2 ha.a3
    (continuousOn_wienerInt hW hσ M ω) hw_bd' x₀ ht
  have hexp : Real.exp (C₁ * t) ≤ Real.exp (C₁ * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 ha.pos_C₁.le)
  have hnn : 0 ≤ |x₀| + C₁ * T + S_W ω := by
    have hSW0 : 0 ≤ S_W ω := (abs_nonneg _).trans (hw_bd 0 ⟨le_rfl, ha.pos_T.le⟩)
    positivity [ha.pos_C₁.le, ha.pos_T.le]
  have habs : |truncSol ℱ W P T a σ x₀ M t ω| ≤ A₀ + B₀ * S_W ω := by
    calc |truncSol ℱ W P T a σ x₀ M t ω|
        ≤ (|x₀| + C₁ * T + S_W ω) * Real.exp (C₁ * t) := hflow
      _ ≤ (|x₀| + C₁ * T + S_W ω) * Real.exp (C₁ * T) := mul_le_mul_of_nonneg_left hexp hnn
      _ = A₀ + B₀ * S_W ω := by dsimp only [A₀, B₀]; ring
  calc truncSol ℱ W P T a σ x₀ M t ω ^ 2
      = |truncSol ℱ W P T a σ x₀ M t ω| ^ 2 := (sq_abs _).symm
    _ ≤ (A₀ + B₀ * S_W ω) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
    _ ≤ 2 * A₀ ^ 2 + 2 * (B₀ * S_W ω) ^ 2 := sq_add_le_two_sq_add_two_sq _ _
    _ = 2 * A₀ ^ 2 + 2 * B₀ ^ 2 * S_W ω ^ 2 := by ring

/-- `MemLp (sol ... t) 2 P` for every `t ∈ [0, T]`. -/
theorem memLp_sol {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T C₁ C₂ : ℝ} {δ : ℕ → ℝ}
    {a : ℝ → ℝ → ℝ} {σ : ℝ → SeqL2} (ha : DriftHypotheses T C₁ a)
    (hσ : DiffusionHypotheses T C₂ δ σ) (x₀ : ℝ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    MemLp (sol ℱ W P T a σ x₀ t) 2 P := by
  have := hW.isProbabilityMeasure
  let A₀ : ℝ := (|x₀| + C₁ * T) * Real.exp (C₁ * T)
  let B₀ : ℝ := Real.exp (C₁ * T)
  let S_W (ω : Ω) : ℝ :=
    sSup ((fun u : ℝ≥0 ↦ |wienerIntInf ℱ W P T σ u ω|) '' Iic ⟨T, hσ.pos_T.le⟩)
  obtain ⟨hSW_mem, _⟩ := integral_sq_sSup_wienerIntInf_le hW hσ
  have hmeas : AEStronglyMeasurable (sol ℱ W P T a σ x₀ t) P :=
    ((stronglyMeasurable_sol hW ha hσ x₀ ht.1 ht.2).mono (ℱ.le t.toNNReal)).aestronglyMeasurable
  have hrhs_int : Integrable (fun ω ↦ 2 * A₀ ^ 2 + 2 * B₀ ^ 2 * S_W ω ^ 2) P :=
    (integrable_const _).add (hSW_mem.integrable_sq.const_mul _)
  refine (memLp_two_iff_integrable_sq hmeas).mpr
    (Integrable.mono' hrhs_int (hmeas.pow 2) (.of_forall fun ω ↦ ?_))
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hw_bd : ∀ s ∈ Icc 0 T,
      |wienerIntInf ℱ W P T σ s.toNNReal ω - wienerIntInf ℱ W P T σ 0 ω| ≤ S_W ω := by
    intro s hs; rw [wienerIntInf_zero, sub_zero]
    exact sSup_abs_image_Iic_le (f := fun v : ℝ≥0 ↦ wienerIntInf ℱ W P T σ v ω)
      hσ.pos_T.le (continuousOn_wienerIntInf hW hσ ω) hs
  have hw_bd' : ∀ s ∈ Icc 0 T,
      |wienerIntInf ℱ W P T σ s.toNNReal ω -
        wienerIntInf ℱ W P T σ (0 : ℝ).toNNReal ω| ≤ S_W ω := by
    simpa [Real.toNNReal_zero] using hw_bd
  have hflow := abs_timeDepAdditiveFlow_le ha.pos_T.le ha.cont_uncurry ha.a2 ha.a3
    (continuousOn_wienerIntInf hW hσ ω) hw_bd' x₀ ht
  have hexp : Real.exp (C₁ * t) ≤ Real.exp (C₁ * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 ha.pos_C₁.le)
  have hnn : 0 ≤ |x₀| + C₁ * T + S_W ω := by
    have hSW0 : 0 ≤ S_W ω := (abs_nonneg _).trans (hw_bd 0 ⟨le_rfl, ha.pos_T.le⟩)
    positivity [ha.pos_C₁.le, ha.pos_T.le]
  have habs : |sol ℱ W P T a σ x₀ t ω| ≤ A₀ + B₀ * S_W ω := by
    calc |sol ℱ W P T a σ x₀ t ω|
        ≤ (|x₀| + C₁ * T + S_W ω) * Real.exp (C₁ * t) := hflow
      _ ≤ (|x₀| + C₁ * T + S_W ω) * Real.exp (C₁ * T) := mul_le_mul_of_nonneg_left hexp hnn
      _ = A₀ + B₀ * S_W ω := by dsimp only [A₀, B₀]; ring
  calc sol ℱ W P T a σ x₀ t ω ^ 2
      = |sol ℱ W P T a σ x₀ t ω| ^ 2 := (sq_abs _).symm
    _ ≤ (A₀ + B₀ * S_W ω) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
    _ ≤ 2 * A₀ ^ 2 + 2 * (B₀ * S_W ω) ^ 2 := sq_add_le_two_sq_add_two_sq _ _
    _ = 2 * A₀ ^ 2 + 2 * B₀ ^ 2 * S_W ω ^ 2 := by ring

private lemma lemma_sol_regularity_trunc_of_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T C₁ C₂ : ℝ} {δ : ℕ → ℝ}
    {a : ℝ → ℝ → ℝ} {σ : ℝ → SeqL2} (ha : DriftHypotheses T C₁ a)
    (hσ : DiffusionHypotheses T C₂ δ σ) (x₀ : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ M : ℕ, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t →
      ∫ ω, |truncSol ℱ W P T a σ x₀ M t ω - truncSol ℱ W P T a σ x₀ M s ω| ^ 2 ∂P ≤
        K * (t - s) := by
  have := hW.isProbabilityMeasure
  obtain ⟨K_sup, hK_sup_pos, hK_sup⟩ := lemma_sol_bound_trunc hW ha hσ x₀
  let K : ℝ := 4 * C₁ ^ 2 * T * (1 + K_sup) + 2 * (C₂ * (1 + T)) ^ 2
  refine ⟨K, by positivity [ha.pos_C₁, ha.pos_T], fun M s hs t ht hst ↦ ?_⟩
  let S_X (ω : Ω) : ℝ :=
    sSup ((fun u : ℝ≥0 ↦ |truncSol ℱ W P T a σ x₀ M (u : ℝ) ω|) '' Iic ⟨T, hσ.pos_T.le⟩)
  have hS_X_nn (ω : Ω) : 0 ≤ S_X ω :=
    zero_le_sSup_abs_image_Iic hσ.pos_T.le (continuousOn_truncSol hW ha hσ x₀ M ω)
  have hpt (ω : Ω) :
      |truncSol ℱ W P T a σ x₀ M t ω - truncSol ℱ W P T a σ x₀ M s ω| ^ 2 ≤
        4 * C₁ ^ 2 * T * (1 + S_X ω ^ 2) * (t - s) +
          2 * (wienerInt ℱ W P T σ M t.toNNReal ω - wienerInt ℱ W P T σ M s.toNNReal ω) ^ 2 := by
    have hsol := solvesTimeDepAdditiveEqOn_truncSol hW ha hσ x₀ M ω
    have hc_drift : ContinuousOn (fun r ↦ a r (truncSol ℱ W P T a σ x₀ M r ω)) (Icc 0 T) :=
      ha.cont_uncurry.comp (continuousOn_id.prodMk hsol.1) fun _ hr ↦ ⟨hr, mem_univ _⟩
    have hi0s : IntervalIntegrable (fun r ↦ a r (truncSol ℱ W P T a σ x₀ M r ω)) volume 0 s := by
      refine (hc_drift.mono ?_).intervalIntegrable
      rw [uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2
    have hist : IntervalIntegrable (fun r ↦ a r (truncSol ℱ W P T a σ x₀ M r ω)) volume s t := by
      refine (hc_drift.mono ?_).intervalIntegrable
      rw [uIcc_of_le hst]; exact Icc_subset_Icc hs.1 ht.2
    have hsplit : (∫ r in (0 : ℝ)..t, a r (truncSol ℱ W P T a σ x₀ M r ω)) -
        (∫ r in (0 : ℝ)..s, a r (truncSol ℱ W P T a σ x₀ M r ω)) =
        ∫ r in s..t, a r (truncSol ℱ W P T a σ x₀ M r ω) :=
      sub_eq_of_eq_add' (intervalIntegral.integral_add_adjacent_intervals hi0s hist).symm
    have hdiff_eq : truncSol ℱ W P T a σ x₀ M t ω - truncSol ℱ W P T a σ x₀ M s ω =
        (∫ r in s..t, a r (truncSol ℱ W P T a σ x₀ M r ω)) +
          (wienerInt ℱ W P T σ M t.toNNReal ω - wienerInt ℱ W P T σ M s.toNNReal ω) := by
      have ht_eq := hsol.2 t ht
      have hs_eq := hsol.2 s hs
      dsimp only at ht_eq hs_eq
      rw [ht_eq, hs_eq]
      linarith [hsplit]
    have hint_bd : |∫ r in s..t, a r (truncSol ℱ W P T a σ x₀ M r ω)| ≤
        C₁ * (1 + S_X ω) * (t - s) := by
      rw [← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_of_norm_le
        (g := fun _ ↦ C₁ * (1 + S_X ω)) hst (.of_forall fun r hr ↦ ?_)
        intervalIntegrable_const).trans_eq ?_
      · have hrT : r ∈ Icc 0 T := ⟨hs.1.trans hr.1.le, hr.2.trans ht.2⟩
        rw [Real.norm_eq_abs]
        have hx_le : |truncSol ℱ W P T a σ x₀ M r ω| ≤ S_X ω := by
          have hc' : ContinuousOn (fun q : ℝ ↦ truncSol ℱ W P T a σ x₀ M (q.toNNReal : ℝ) ω)
              (Icc 0 T) :=
            (continuousOn_truncSol hW ha hσ x₀ M ω).congr fun q hq ↦ by
              rw [Real.coe_toNNReal q hq.1]
          have h1 := sSup_abs_image_Iic_le (f := fun v : ℝ≥0 ↦ truncSol ℱ W P T a σ x₀ M v ω)
            hσ.pos_T.le hc' hrT
          rwa [Real.coe_toNNReal r hrT.1] at h1
        calc |a r (truncSol ℱ W P T a σ x₀ M r ω)|
            ≤ C₁ * (1 + |truncSol ℱ W P T a σ x₀ M r ω|) := ha.abs_le hrT _
          _ ≤ C₁ * (1 + S_X ω) := mul_le_mul_of_nonneg_left
              (add_le_add_right hx_le 1) ha.pos_C₁.le
      · rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    have hint_sq : (∫ r in s..t, a r (truncSol ℱ W P T a σ x₀ M r ω)) ^ 2 ≤
        2 * C₁ ^ 2 * T * (1 + S_X ω ^ 2) * (t - s) := by
      have h1 : (1 + S_X ω) ^ 2 ≤ 2 * (1 + S_X ω ^ 2) := by
        nlinarith [sq_nonneg (1 - S_X ω)]
      have hts_le : (t - s) ^ 2 ≤ T * (t - s) := by
        have hts0 : 0 ≤ t - s := sub_nonneg.mpr hst
        have htsT : t - s ≤ T := by linarith [hs.1, ht.2]
        nlinarith
      calc (∫ r in s..t, a r (truncSol ℱ W P T a σ x₀ M r ω)) ^ 2
          = |∫ r in s..t, a r (truncSol ℱ W P T a σ x₀ M r ω)| ^ 2 := (sq_abs _).symm
        _ ≤ (C₁ * (1 + S_X ω) * (t - s)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hint_bd 2
        _ = C₁ ^ 2 * (1 + S_X ω) ^ 2 * (t - s) ^ 2 := by ring
        _ ≤ C₁ ^ 2 * (2 * (1 + S_X ω ^ 2)) * (T * (t - s)) := by gcongr
        _ = 2 * C₁ ^ 2 * T * (1 + S_X ω ^ 2) * (t - s) := by ring
    rw [sq_abs, hdiff_eq]
    calc ((∫ r in s..t, a r (truncSol ℱ W P T a σ x₀ M r ω)) +
            (wienerInt ℱ W P T σ M t.toNNReal ω - wienerInt ℱ W P T σ M s.toNNReal ω)) ^ 2
        ≤ 2 * (∫ r in s..t, a r (truncSol ℱ W P T a σ x₀ M r ω)) ^ 2 +
            2 * (wienerInt ℱ W P T σ M t.toNNReal ω -
              wienerInt ℱ W P T σ M s.toNNReal ω) ^ 2 := sq_add_le_two_sq_add_two_sq _ _
      _ ≤ 2 * (2 * C₁ ^ 2 * T * (1 + S_X ω ^ 2) * (t - s)) +
            2 * (wienerInt ℱ W P T σ M t.toNNReal ω -
              wienerInt ℱ W P T σ M s.toNNReal ω) ^ 2 := by gcongr
      _ = 4 * C₁ ^ 2 * T * (1 + S_X ω ^ 2) * (t - s) +
            2 * (wienerInt ℱ W P T σ M t.toNNReal ω -
              wienerInt ℱ W P T σ M s.toNNReal ω) ^ 2 := by ring
  have hSX_meas : AEStronglyMeasurable S_X P := by
    refine (measurable_sSup_abs_image_Iic (T := ⟨T, hσ.pos_T.le⟩)
      (fun u hu ↦ ?_)
      (fun ω ↦ (continuousOn_truncSol hW ha hσ x₀ M ω).comp continuous_subtype_val.continuousOn
        fun v hv ↦ ⟨NNReal.coe_nonneg v, NNReal.coe_le_coe.mpr hv⟩)).aestronglyMeasurable
    have hsm := stronglyMeasurable_truncSol hW ha hσ x₀ M (NNReal.coe_nonneg u)
      (NNReal.coe_le_coe.mpr hu)
    rw [Real.toNNReal_coe] at hsm
    exact hsm.mono (ℱ.le u)
  obtain ⟨hSW_mem, _⟩ := integral_sq_sSup_wienerInt_le hW hσ M
  have hdom : Integrable (fun ω ↦ 2 * ((|x₀| + C₁ * T) * Real.exp (C₁ * T)) ^ 2 +
      2 * (Real.exp (C₁ * T)) ^ 2 * (sSup ((fun u : ℝ≥0 ↦
        |wienerInt ℱ W P T σ M u ω|) '' Iic ⟨T, hσ.pos_T.le⟩)) ^ 2) P :=
    (integrable_const _).add (hSW_mem.integrable_sq.const_mul _)
  have hSX_int_sq : Integrable (fun ω ↦ S_X ω ^ 2) P := by
    refine Integrable.mono' hdom (hSX_meas.pow 2) (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hw_bd : ∀ u ∈ Icc 0 T,
        |wienerInt ℱ W P T σ M u.toNNReal ω - wienerInt ℱ W P T σ M 0 ω| ≤
          sSup ((fun v : ℝ≥0 ↦ |wienerInt ℱ W P T σ M v ω|) '' Iic ⟨T, hσ.pos_T.le⟩) := by
      intro u hu; rw [wienerInt_zero, sub_zero]
      exact sSup_abs_image_Iic_le (f := fun v : ℝ≥0 ↦ wienerInt ℱ W P T σ M v ω)
        hσ.pos_T.le (continuousOn_wienerInt hW hσ M ω) hu
    have hw_bd' : ∀ u ∈ Icc 0 T,
        |wienerInt ℱ W P T σ M u.toNNReal ω - wienerInt ℱ W P T σ M (0 : ℝ).toNNReal ω| ≤
          sSup ((fun v : ℝ≥0 ↦ |wienerInt ℱ W P T σ M v ω|) '' Iic ⟨T, hσ.pos_T.le⟩) := by
      simpa [Real.toNNReal_zero] using hw_bd
    have hne : ((fun u : ℝ≥0 ↦ |truncSol ℱ W P T a σ x₀ M (u : ℝ) ω|) ''
        Iic ⟨T, hσ.pos_T.le⟩).Nonempty :=
      ⟨|truncSol ℱ W P T a σ x₀ M 0 ω|, 0, NNReal.coe_nonneg _, rfl⟩
    have hle1 : S_X ω ≤ (|x₀| + C₁ * T) * Real.exp (C₁ * T) +
        Real.exp (C₁ * T) * sSup ((fun u : ℝ≥0 ↦
          |wienerInt ℱ W P T σ M u ω|) '' Iic ⟨T, hσ.pos_T.le⟩) := by
      refine csSup_le hne ?_
      rintro _ ⟨u, hu, rfl⟩
      have hflow := abs_timeDepAdditiveFlow_le ha.pos_T.le ha.cont_uncurry ha.a2 ha.a3
        (continuousOn_wienerInt hW hσ M ω) hw_bd' x₀
        ⟨NNReal.coe_nonneg u, NNReal.coe_le_coe.mpr hu⟩
      have hexp : Real.exp (C₁ * (u : ℝ)) ≤ Real.exp (C₁ * T) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hu) ha.pos_C₁.le)
      have hnn : 0 ≤ |x₀| + C₁ * T + sSup ((fun v : ℝ≥0 ↦
          |wienerInt ℱ W P T σ M v ω|) '' Iic ⟨T, hσ.pos_T.le⟩) := by
        have h0 : 0 ≤ sSup ((fun v : ℝ≥0 ↦
            |wienerInt ℱ W P T σ M v ω|) '' Iic ⟨T, hσ.pos_T.le⟩) :=
          (abs_nonneg _).trans (hw_bd 0 ⟨le_rfl, ha.pos_T.le⟩)
        positivity [ha.pos_C₁.le, ha.pos_T.le]
      calc |truncSol ℱ W P T a σ x₀ M (u : ℝ) ω|
          ≤ _ * Real.exp (C₁ * (u : ℝ)) := hflow
        _ ≤ _ * Real.exp (C₁ * T) := mul_le_mul_of_nonneg_left hexp hnn
        _ = _ := by ring
    calc S_X ω ^ 2 ≤ _ ^ 2 := pow_le_pow_left₀ (hS_X_nn ω) hle1 2
      _ ≤ _ := by
          have hsq2 := sq_add_le_two_sq_add_two_sq ((|x₀| + C₁ * T) * Real.exp (C₁ * T))
            (Real.exp (C₁ * T) * sSup ((fun u : ℝ≥0 ↦
              |wienerInt ℱ W P T σ M u ω|) '' Iic ⟨T, hσ.pos_T.le⟩))
          linarith [show 2 * (Real.exp (C₁ * T) * sSup ((fun u : ℝ≥0 ↦
            |wienerInt ℱ W P T σ M u ω|) '' Iic ⟨T, hσ.pos_T.le⟩)) ^ 2 =
            2 * (Real.exp (C₁ * T)) ^ 2 * (sSup ((fun u : ℝ≥0 ↦
              |wienerInt ℱ W P T σ M u ω|) '' Iic ⟨T, hσ.pos_T.le⟩)) ^ 2 by ring]
  have hI_mem_t :=
    (isCylindricalHSWienerIntegral_wienerInt hW hσ M).hasContinuousSupMoment.memLp_eval
      (Real.toNNReal_le_iff_le_coe.mpr ht.2)
  have hI_mem_s :=
    (isCylindricalHSWienerIntegral_wienerInt hW hσ M).hasContinuousSupMoment.memLp_eval
      (Real.toNNReal_le_iff_le_coe.mpr hs.2)
  have hrhs1 : Integrable (fun ω ↦ 4 * C₁ ^ 2 * T * (1 + S_X ω ^ 2) * (t - s)) P :=
    ((integrable_const _).add hSX_int_sq).const_mul _ |>.mul_const _
  have hrhs2 : Integrable (fun ω ↦
      2 * (wienerInt ℱ W P T σ M t.toNNReal ω - wienerInt ℱ W P T σ M s.toNNReal ω) ^ 2) P :=
    (hI_mem_t.sub hI_mem_s).integrable_sq.const_mul _
  have hrhs_int : Integrable (fun ω ↦
      4 * C₁ ^ 2 * T * (1 + S_X ω ^ 2) * (t - s) +
        2 * (wienerInt ℱ W P T σ M t.toNNReal ω - wienerInt ℱ W P T σ M s.toNNReal ω) ^ 2) P :=
    hrhs1.add hrhs2
  have hlhs_int : Integrable (fun ω ↦
      |truncSol ℱ W P T a σ x₀ M t ω - truncSol ℱ W P T a σ x₀ M s ω| ^ 2) P := by
    simpa [sq_abs] using ((memLp_truncSol hW ha hσ x₀ M ht).sub
      (memLp_truncSol hW ha hσ x₀ M hs)).integrable_sq
  have hlin : ∫ ω, (4 * C₁ ^ 2 * T * (1 + S_X ω ^ 2) * (t - s) +
      2 * (wienerInt ℱ W P T σ M t.toNNReal ω - wienerInt ℱ W P T σ M s.toNNReal ω) ^ 2) ∂P =
      4 * C₁ ^ 2 * T * (1 + ∫ ω, S_X ω ^ 2 ∂P) * (t - s) +
        2 * ∫ ω, (wienerInt ℱ W P T σ M t.toNNReal ω -
          wienerInt ℱ W P T σ M s.toNNReal ω) ^ 2 ∂P := by
    rw [integral_add hrhs1 hrhs2, integral_mul_const, integral_const_mul,
      integral_add (integrable_const _) hSX_int_sq, integral_const, integral_const_mul]
    simp
  have hterm1 : 4 * C₁ ^ 2 * T * (1 + ∫ ω, S_X ω ^ 2 ∂P) * (t - s) ≤
      4 * C₁ ^ 2 * T * (1 + K_sup) * (t - s) := by
    have hts0 : 0 ≤ t - s := sub_nonneg.mpr hst
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add_right (hK_sup M) 1)
        (by positivity [ha.pos_C₁, ha.pos_T])) hts0
  have hterm2 : 2 * ∫ ω, (wienerInt ℱ W P T σ M t.toNNReal ω -
      wienerInt ℱ W P T σ M s.toNNReal ω) ^ 2 ∂P ≤ 2 * ((C₂ * (1 + T)) ^ 2 * (t - s)) :=
    mul_le_mul_of_nonneg_left (integral_sq_wienerInt_sub_le hW hσ M hs.1 hst ht.2) (by norm_num)
  calc ∫ ω, |truncSol ℱ W P T a σ x₀ M t ω - truncSol ℱ W P T a σ x₀ M s ω| ^ 2 ∂P
      ≤ ∫ ω, (4 * C₁ ^ 2 * T * (1 + S_X ω ^ 2) * (t - s) +
          2 * (wienerInt ℱ W P T σ M t.toNNReal ω - wienerInt ℱ W P T σ M s.toNNReal ω) ^ 2) ∂P :=
        integral_mono hlhs_int hrhs_int hpt
    _ = 4 * C₁ ^ 2 * T * (1 + ∫ ω, S_X ω ^ 2 ∂P) * (t - s) +
          2 * ∫ ω, (wienerInt ℱ W P T σ M t.toNNReal ω -
            wienerInt ℱ W P T σ M s.toNNReal ω) ^ 2 ∂P := hlin
    _ ≤ 4 * C₁ ^ 2 * T * (1 + K_sup) * (t - s) + 2 * ((C₂ * (1 + T)) ^ 2 * (t - s)) :=
        add_le_add hterm1 hterm2
    _ = K * (t - s) := by dsimp only [K]; ring

/-- Lemma 1: uniform $L^2$ $1/2$-Hölder increment bound on
`[0, T]` for `truncSol`, independent of `M` and `δ`. -/
theorem lemma_sol_regularity_trunc {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T C₁ C₂ : ℝ} {δ : ℕ → ℝ}
    {a : ℝ → ℝ → ℝ} {σ : ℝ → SeqL2} (ha : DriftHypotheses T C₁ a)
    (hσ : DiffusionHypotheses T C₂ δ σ) (x₀ : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ M : ℕ, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      ∫ ω, |truncSol ℱ W P T a σ x₀ M t ω - truncSol ℱ W P T a σ x₀ M s ω| ^ 2 ∂P ≤
        K * |t - s| := by
  obtain ⟨K, hK_pos, hK⟩ := lemma_sol_regularity_trunc_of_le hW ha hσ x₀
  refine ⟨K, hK_pos, fun M s hs t ht ↦ ?_⟩
  rcases le_total s t with hst | hts
  · rw [abs_of_nonneg (sub_nonneg.mpr hst)]
    exact hK M s hs t ht hst
  · rw [abs_of_nonpos (sub_nonpos.mpr hts), neg_sub]
    have hsymm : (fun ω ↦ |truncSol ℱ W P T a σ x₀ M t ω - truncSol ℱ W P T a σ x₀ M s ω| ^ 2) =
        fun ω ↦ |truncSol ℱ W P T a σ x₀ M s ω - truncSol ℱ W P T a σ x₀ M t ω| ^ 2 := by
      ext ω; rw [abs_sub_comm]
    rw [hsymm]
    exact hK M t ht s hs hts

private lemma lemma_sol_regularity_inf_of_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T C₁ C₂ : ℝ} {δ : ℕ → ℝ}
    {a : ℝ → ℝ → ℝ} {σ : ℝ → SeqL2} (ha : DriftHypotheses T C₁ a)
    (hσ : DiffusionHypotheses T C₂ δ σ) (x₀ : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ u ∈ Icc 0 T, ∀ v ∈ Icc 0 T, u ≤ v →
      ∫ ω, |sol ℱ W P T a σ x₀ v ω - sol ℱ W P T a σ x₀ u ω| ^ 2 ∂P ≤ K * (v - u) := by
  have := hW.isProbabilityMeasure
  obtain ⟨K_sup, hK_sup_pos, hK_sup⟩ := lemma_sol_bound_inf hW ha hσ x₀
  let K : ℝ := 4 * C₁ ^ 2 * T * (1 + K_sup) + 2 * (C₂ * (1 + T)) ^ 2
  refine ⟨K, by positivity [ha.pos_C₁, ha.pos_T], fun u hu v hv huv ↦ ?_⟩
  let S_X (ω : Ω) : ℝ :=
    sSup ((fun r : ℝ≥0 ↦ |sol ℱ W P T a σ x₀ (r : ℝ) ω|) '' Iic ⟨T, hσ.pos_T.le⟩)
  have hS_X_nn (ω : Ω) : 0 ≤ S_X ω :=
    zero_le_sSup_abs_image_Iic hσ.pos_T.le (continuousOn_sol hW ha hσ x₀ ω)
  have hpt (ω : Ω) :
      |sol ℱ W P T a σ x₀ v ω - sol ℱ W P T a σ x₀ u ω| ^ 2 ≤
        4 * C₁ ^ 2 * T * (1 + S_X ω ^ 2) * (v - u) +
          2 * (wienerIntInf ℱ W P T σ v.toNNReal ω - wienerIntInf ℱ W P T σ u.toNNReal ω) ^ 2 := by
    have hsol := solvesTimeDepAdditiveEqOn_sol hW ha hσ x₀ ω
    have hc_drift : ContinuousOn (fun r ↦ a r (sol ℱ W P T a σ x₀ r ω)) (Icc 0 T) :=
      ha.cont_uncurry.comp (continuousOn_id.prodMk hsol.1) fun _ hr ↦ ⟨hr, mem_univ _⟩
    have hi0u : IntervalIntegrable (fun r ↦ a r (sol ℱ W P T a σ x₀ r ω)) volume 0 u := by
      refine (hc_drift.mono ?_).intervalIntegrable
      rw [uIcc_of_le hu.1]; exact Icc_subset_Icc_right hu.2
    have hiuv : IntervalIntegrable (fun r ↦ a r (sol ℱ W P T a σ x₀ r ω)) volume u v := by
      refine (hc_drift.mono ?_).intervalIntegrable
      rw [uIcc_of_le huv]; exact Icc_subset_Icc hu.1 hv.2
    have hsplit : (∫ r in (0 : ℝ)..v, a r (sol ℱ W P T a σ x₀ r ω)) -
        (∫ r in (0 : ℝ)..u, a r (sol ℱ W P T a σ x₀ r ω)) =
        ∫ r in u..v, a r (sol ℱ W P T a σ x₀ r ω) :=
      sub_eq_of_eq_add' (intervalIntegral.integral_add_adjacent_intervals hi0u hiuv).symm
    have hdiff_eq : sol ℱ W P T a σ x₀ v ω - sol ℱ W P T a σ x₀ u ω =
        (∫ r in u..v, a r (sol ℱ W P T a σ x₀ r ω)) +
          (wienerIntInf ℱ W P T σ v.toNNReal ω - wienerIntInf ℱ W P T σ u.toNNReal ω) := by
      have hv_eq := hsol.2 v hv
      have hu_eq := hsol.2 u hu
      dsimp only at hv_eq hu_eq
      rw [hv_eq, hu_eq]
      linarith [hsplit]
    have hint_bd : |∫ r in u..v, a r (sol ℱ W P T a σ x₀ r ω)| ≤ C₁ * (1 + S_X ω) * (v - u) := by
      rw [← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_of_norm_le
        (g := fun _ ↦ C₁ * (1 + S_X ω)) huv (.of_forall fun r hr ↦ ?_)
        intervalIntegrable_const).trans_eq ?_
      · have hrT : r ∈ Icc 0 T := ⟨hu.1.trans hr.1.le, hr.2.trans hv.2⟩
        rw [Real.norm_eq_abs]
        have hx_le : |sol ℱ W P T a σ x₀ r ω| ≤ S_X ω := by
          have hc' : ContinuousOn (fun q : ℝ ↦ sol ℱ W P T a σ x₀ (q.toNNReal : ℝ) ω)
              (Icc 0 T) :=
            (continuousOn_sol hW ha hσ x₀ ω).congr fun q hq ↦ by
              rw [Real.coe_toNNReal q hq.1]
          have h1 := sSup_abs_image_Iic_le (f := fun q : ℝ≥0 ↦ sol ℱ W P T a σ x₀ q ω)
            hσ.pos_T.le hc' hrT
          rwa [Real.coe_toNNReal r hrT.1] at h1
        calc |a r (sol ℱ W P T a σ x₀ r ω)|
            ≤ C₁ * (1 + |sol ℱ W P T a σ x₀ r ω|) := ha.abs_le hrT _
          _ ≤ C₁ * (1 + S_X ω) := mul_le_mul_of_nonneg_left
              (add_le_add_right hx_le 1) ha.pos_C₁.le
      · rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    have hint_sq : (∫ r in u..v, a r (sol ℱ W P T a σ x₀ r ω)) ^ 2 ≤
        2 * C₁ ^ 2 * T * (1 + S_X ω ^ 2) * (v - u) := by
      have h1 : (1 + S_X ω) ^ 2 ≤ 2 * (1 + S_X ω ^ 2) := by nlinarith [sq_nonneg (1 - S_X ω)]
      have huv_le : (v - u) ^ 2 ≤ T * (v - u) := by
        have huv0 : 0 ≤ v - u := sub_nonneg.mpr huv
        have huvT : v - u ≤ T := by linarith [hu.1, hv.2]
        nlinarith
      calc (∫ r in u..v, a r (sol ℱ W P T a σ x₀ r ω)) ^ 2
          = |∫ r in u..v, a r (sol ℱ W P T a σ x₀ r ω)| ^ 2 := (sq_abs _).symm
        _ ≤ (C₁ * (1 + S_X ω) * (v - u)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hint_bd 2
        _ = C₁ ^ 2 * (1 + S_X ω) ^ 2 * (v - u) ^ 2 := by ring
        _ ≤ C₁ ^ 2 * (2 * (1 + S_X ω ^ 2)) * (T * (v - u)) := by gcongr
        _ = 2 * C₁ ^ 2 * T * (1 + S_X ω ^ 2) * (v - u) := by ring
    rw [sq_abs, hdiff_eq]
    calc ((∫ r in u..v, a r (sol ℱ W P T a σ x₀ r ω)) +
            (wienerIntInf ℱ W P T σ v.toNNReal ω - wienerIntInf ℱ W P T σ u.toNNReal ω)) ^ 2
        ≤ 2 * (∫ r in u..v, a r (sol ℱ W P T a σ x₀ r ω)) ^ 2 +
            2 * (wienerIntInf ℱ W P T σ v.toNNReal ω -
              wienerIntInf ℱ W P T σ u.toNNReal ω) ^ 2 := sq_add_le_two_sq_add_two_sq _ _
      _ ≤ 2 * (2 * C₁ ^ 2 * T * (1 + S_X ω ^ 2) * (v - u)) +
            2 * (wienerIntInf ℱ W P T σ v.toNNReal ω -
              wienerIntInf ℱ W P T σ u.toNNReal ω) ^ 2 := by gcongr
      _ = 4 * C₁ ^ 2 * T * (1 + S_X ω ^ 2) * (v - u) +
            2 * (wienerIntInf ℱ W P T σ v.toNNReal ω -
              wienerIntInf ℱ W P T σ u.toNNReal ω) ^ 2 := by ring
  have hSX_meas : AEStronglyMeasurable S_X P := by
    refine (measurable_sSup_abs_image_Iic (T := ⟨T, hσ.pos_T.le⟩)
      (fun r hr ↦ ?_)
      (fun ω ↦ (continuousOn_sol hW ha hσ x₀ ω).comp continuous_subtype_val.continuousOn
        fun q hq ↦ ⟨NNReal.coe_nonneg q, NNReal.coe_le_coe.mpr hq⟩)).aestronglyMeasurable
    have hsm := stronglyMeasurable_sol hW ha hσ x₀ (NNReal.coe_nonneg r)
      (NNReal.coe_le_coe.mpr hr)
    rw [Real.toNNReal_coe] at hsm
    exact hsm.mono (ℱ.le r)
  obtain ⟨hSW_mem, _⟩ := integral_sq_sSup_wienerIntInf_le hW hσ
  have hdom : Integrable (fun ω ↦ 2 * ((|x₀| + C₁ * T) * Real.exp (C₁ * T)) ^ 2 +
      2 * (Real.exp (C₁ * T)) ^ 2 * (sSup ((fun r : ℝ≥0 ↦
        |wienerIntInf ℱ W P T σ r ω|) '' Iic ⟨T, hσ.pos_T.le⟩)) ^ 2) P :=
    (integrable_const _).add (hSW_mem.integrable_sq.const_mul _)
  have hSX_int_sq : Integrable (fun ω ↦ S_X ω ^ 2) P := by
    refine Integrable.mono' hdom (hSX_meas.pow 2) (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hw_bd : ∀ r ∈ Icc 0 T,
        |wienerIntInf ℱ W P T σ r.toNNReal ω - wienerIntInf ℱ W P T σ 0 ω| ≤
          sSup ((fun q : ℝ≥0 ↦ |wienerIntInf ℱ W P T σ q ω|) '' Iic ⟨T, hσ.pos_T.le⟩) := by
      intro r hr; rw [wienerIntInf_zero, sub_zero]
      exact sSup_abs_image_Iic_le (f := fun q : ℝ≥0 ↦ wienerIntInf ℱ W P T σ q ω)
        hσ.pos_T.le (continuousOn_wienerIntInf hW hσ ω) hr
    have hw_bd' : ∀ r ∈ Icc 0 T,
        |wienerIntInf ℱ W P T σ r.toNNReal ω - wienerIntInf ℱ W P T σ (0 : ℝ).toNNReal ω| ≤
          sSup ((fun q : ℝ≥0 ↦ |wienerIntInf ℱ W P T σ q ω|) '' Iic ⟨T, hσ.pos_T.le⟩) := by
      simpa [Real.toNNReal_zero] using hw_bd
    have hne : ((fun r : ℝ≥0 ↦ |sol ℱ W P T a σ x₀ (r : ℝ) ω|) ''
        Iic ⟨T, hσ.pos_T.le⟩).Nonempty :=
      ⟨|sol ℱ W P T a σ x₀ 0 ω|, 0, NNReal.coe_nonneg _, rfl⟩
    have hle1 : S_X ω ≤ (|x₀| + C₁ * T) * Real.exp (C₁ * T) +
        Real.exp (C₁ * T) * sSup ((fun r : ℝ≥0 ↦
          |wienerIntInf ℱ W P T σ r ω|) '' Iic ⟨T, hσ.pos_T.le⟩) := by
      refine csSup_le hne ?_
      rintro _ ⟨r, hr, rfl⟩
      have hflow := abs_timeDepAdditiveFlow_le ha.pos_T.le ha.cont_uncurry ha.a2 ha.a3
        (continuousOn_wienerIntInf hW hσ ω) hw_bd' x₀
        ⟨NNReal.coe_nonneg r, NNReal.coe_le_coe.mpr hr⟩
      have hexp : Real.exp (C₁ * (r : ℝ)) ≤ Real.exp (C₁ * T) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hr) ha.pos_C₁.le)
      have hnn : 0 ≤ |x₀| + C₁ * T + sSup ((fun q : ℝ≥0 ↦
          |wienerIntInf ℱ W P T σ q ω|) '' Iic ⟨T, hσ.pos_T.le⟩) := by
        have h0 : 0 ≤ sSup ((fun q : ℝ≥0 ↦
            |wienerIntInf ℱ W P T σ q ω|) '' Iic ⟨T, hσ.pos_T.le⟩) :=
          (abs_nonneg _).trans (hw_bd 0 ⟨le_rfl, ha.pos_T.le⟩)
        positivity [ha.pos_C₁.le, ha.pos_T.le]
      calc |sol ℱ W P T a σ x₀ (r : ℝ) ω|
          ≤ _ * Real.exp (C₁ * (r : ℝ)) := hflow
        _ ≤ _ * Real.exp (C₁ * T) := mul_le_mul_of_nonneg_left hexp hnn
        _ = _ := by ring
    calc S_X ω ^ 2 ≤ _ ^ 2 := pow_le_pow_left₀ (hS_X_nn ω) hle1 2
      _ ≤ _ := by
          have hsq2 := sq_add_le_two_sq_add_two_sq ((|x₀| + C₁ * T) * Real.exp (C₁ * T))
            (Real.exp (C₁ * T) * sSup ((fun r : ℝ≥0 ↦
              |wienerIntInf ℱ W P T σ r ω|) '' Iic ⟨T, hσ.pos_T.le⟩))
          linarith [show 2 * (Real.exp (C₁ * T) * sSup ((fun r : ℝ≥0 ↦
            |wienerIntInf ℱ W P T σ r ω|) '' Iic ⟨T, hσ.pos_T.le⟩)) ^ 2 =
            2 * (Real.exp (C₁ * T)) ^ 2 * (sSup ((fun r : ℝ≥0 ↦
              |wienerIntInf ℱ W P T σ r ω|) '' Iic ⟨T, hσ.pos_T.le⟩)) ^ 2 by ring]
  have hI_mem_v :=
    (isCylindricalHSWienerIntegral_wienerIntInf hW hσ).hasContinuousSupMoment.memLp_eval
      (Real.toNNReal_le_iff_le_coe.mpr hv.2)
  have hI_mem_u :=
    (isCylindricalHSWienerIntegral_wienerIntInf hW hσ).hasContinuousSupMoment.memLp_eval
      (Real.toNNReal_le_iff_le_coe.mpr hu.2)
  have hrhs1 : Integrable (fun ω ↦ 4 * C₁ ^ 2 * T * (1 + S_X ω ^ 2) * (v - u)) P :=
    ((integrable_const _).add hSX_int_sq).const_mul _ |>.mul_const _
  have hrhs2 : Integrable (fun ω ↦
      2 * (wienerIntInf ℱ W P T σ v.toNNReal ω - wienerIntInf ℱ W P T σ u.toNNReal ω) ^ 2) P :=
    (hI_mem_v.sub hI_mem_u).integrable_sq.const_mul _
  have hrhs_int : Integrable (fun ω ↦
      4 * C₁ ^ 2 * T * (1 + S_X ω ^ 2) * (v - u) +
        2 * (wienerIntInf ℱ W P T σ v.toNNReal ω - wienerIntInf ℱ W P T σ u.toNNReal ω) ^ 2) P :=
    hrhs1.add hrhs2
  have hlhs_int : Integrable (fun ω ↦
      |sol ℱ W P T a σ x₀ v ω - sol ℱ W P T a σ x₀ u ω| ^ 2) P := by
    simpa [sq_abs] using ((memLp_sol hW ha hσ x₀ hv).sub (memLp_sol hW ha hσ x₀ hu)).integrable_sq
  have hlin : ∫ ω, (4 * C₁ ^ 2 * T * (1 + S_X ω ^ 2) * (v - u) +
      2 * (wienerIntInf ℱ W P T σ v.toNNReal ω - wienerIntInf ℱ W P T σ u.toNNReal ω) ^ 2) ∂P =
      4 * C₁ ^ 2 * T * (1 + ∫ ω, S_X ω ^ 2 ∂P) * (v - u) +
        2 * ∫ ω, (wienerIntInf ℱ W P T σ v.toNNReal ω -
          wienerIntInf ℱ W P T σ u.toNNReal ω) ^ 2 ∂P := by
    rw [integral_add hrhs1 hrhs2, integral_mul_const, integral_const_mul,
      integral_add (integrable_const _) hSX_int_sq, integral_const, integral_const_mul]
    simp
  have hterm1 : 4 * C₁ ^ 2 * T * (1 + ∫ ω, S_X ω ^ 2 ∂P) * (v - u) ≤
      4 * C₁ ^ 2 * T * (1 + K_sup) * (v - u) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add_right hK_sup 1) (by positivity [ha.pos_C₁, ha.pos_T]))
      (sub_nonneg.mpr huv)
  have hterm2 : 2 * ∫ ω, (wienerIntInf ℱ W P T σ v.toNNReal ω -
      wienerIntInf ℱ W P T σ u.toNNReal ω) ^ 2 ∂P ≤ 2 * ((C₂ * (1 + T)) ^ 2 * (v - u)) :=
    mul_le_mul_of_nonneg_left (integral_sq_wienerIntInf_sub_le hW hσ hu.1 huv hv.2) (by norm_num)
  calc ∫ ω, |sol ℱ W P T a σ x₀ v ω - sol ℱ W P T a σ x₀ u ω| ^ 2 ∂P
      ≤ ∫ ω, (4 * C₁ ^ 2 * T * (1 + S_X ω ^ 2) * (v - u) +
          2 * (wienerIntInf ℱ W P T σ v.toNNReal ω - wienerIntInf ℱ W P T σ u.toNNReal ω) ^ 2) ∂P :=
        integral_mono hlhs_int hrhs_int hpt
    _ = 4 * C₁ ^ 2 * T * (1 + ∫ ω, S_X ω ^ 2 ∂P) * (v - u) +
          2 * ∫ ω, (wienerIntInf ℱ W P T σ v.toNNReal ω -
            wienerIntInf ℱ W P T σ u.toNNReal ω) ^ 2 ∂P := hlin
    _ ≤ 4 * C₁ ^ 2 * T * (1 + K_sup) * (v - u) + 2 * ((C₂ * (1 + T)) ^ 2 * (v - u)) :=
        add_le_add hterm1 hterm2
    _ = K * (v - u) := by dsimp only [K]; ring

/-- Lemma 1: $L^2$ $1/2$-Hölder increment bound on `[0, T]` for
`sol`. -/
theorem lemma_sol_regularity_inf {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T C₁ C₂ : ℝ} {δ : ℕ → ℝ}
    {a : ℝ → ℝ → ℝ} {σ : ℝ → SeqL2} (ha : DriftHypotheses T C₁ a)
    (hσ : DiffusionHypotheses T C₂ δ σ) (x₀ : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      ∫ ω, |sol ℱ W P T a σ x₀ t ω - sol ℱ W P T a σ x₀ s ω| ^ 2 ∂P ≤ K * |t - s| := by
  obtain ⟨K, hK_pos, hK⟩ := lemma_sol_regularity_inf_of_le hW ha hσ x₀
  refine ⟨K, hK_pos, fun s hs t ht ↦ ?_⟩
  rcases le_total s t with hst | hts
  · rw [abs_of_nonneg (sub_nonneg.mpr hst)]
    exact hK s hs t ht hst
  · rw [abs_of_nonpos (sub_nonpos.mpr hts), neg_sub]
    have hsymm : (fun ω ↦ |sol ℱ W P T a σ x₀ t ω - sol ℱ W P T a σ x₀ s ω| ^ 2) =
        fun ω ↦ |sol ℱ W P T a σ x₀ s ω - sol ℱ W P T a σ x₀ t ω| ^ 2 := by
      ext ω; rw [abs_sub_comm]
    rw [hsymm]
    exact hK t ht s hs hts

/-- Proposition 1: strong $L^2(\Omega)$ truncation error bound
`sup_{0 ≤ t ≤ T} ‖X(t) - X^M(t)‖_{L^2(Ω)} ≤ K₁ * δ(M)` for all `M ∈ ℕ`. -/
theorem prop_infdim {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T C₁ C₂ : ℝ} {δ : ℕ → ℝ}
    {a : ℝ → ℝ → ℝ} {σ : ℝ → SeqL2} (ha : DriftHypotheses T C₁ a)
    (hσ : DiffusionHypotheses T C₂ δ σ) (x₀ : ℝ) :
    ∃ K₁ : ℝ, 0 < K₁ ∧ ∀ M : ℕ, ∀ t ∈ Icc 0 T,
      Real.sqrt (∫ ω, |sol ℱ W P T a σ x₀ t ω - truncSol ℱ W P T a σ x₀ M t ω| ^ 2 ∂P) ≤
        K₁ * δ M := by
  have := hW.isProbabilityMeasure
  let K₁ : ℝ := 2 * C₂ * Real.sqrt T * Real.exp (C₁ * T)
  refine ⟨K₁, by positivity [hσ.pos_C₂, hσ.pos_T], fun M t ht ↦ ?_⟩
  let D (ω : Ω) : ℝ :=
    sSup ((fun s : ℝ≥0 ↦
      |wienerIntInf ℱ W P T σ s ω - wienerInt ℱ W P T σ M s ω|) '' Iic ⟨T, hσ.pos_T.le⟩)
  obtain ⟨hD_mem, hD_int⟩ := integral_sq_sSup_wienerIntInf_sub_wienerInt_le hW hσ M
  have hpt (ω : Ω) :
      |sol ℱ W P T a σ x₀ t ω - truncSol ℱ W P T a σ x₀ M t ω| ^ 2 ≤
        (Real.exp (C₁ * T)) ^ 2 * D ω ^ 2 := by
    have hw_bd : ∀ s ∈ Icc 0 T,
        |(wienerIntInf ℱ W P T σ s.toNNReal ω - wienerIntInf ℱ W P T σ 0 ω) -
          (wienerInt ℱ W P T σ M s.toNNReal ω - wienerInt ℱ W P T σ M 0 ω)| ≤ D ω := by
      intro s hs
      rw [wienerIntInf_zero, wienerInt_zero, sub_zero, sub_zero]
      exact sSup_abs_image_Iic_le
        (f := fun q : ℝ≥0 ↦ wienerIntInf ℱ W P T σ q ω - wienerInt ℱ W P T σ M q ω)
        hσ.pos_T.le
        ((continuousOn_wienerIntInf hW hσ ω).sub (continuousOn_wienerInt hW hσ M ω)) hs
    have hw_bd' : ∀ s ∈ Icc 0 T,
        |(wienerIntInf ℱ W P T σ s.toNNReal ω - wienerIntInf ℱ W P T σ (0 : ℝ).toNNReal ω) -
          (wienerInt ℱ W P T σ M s.toNNReal ω - wienerInt ℱ W P T σ M (0 : ℝ).toNNReal ω)| ≤
          D ω := by
      simpa [Real.toNNReal_zero] using hw_bd
    have hflow := abs_timeDepAdditiveFlow_sub_le ha.pos_T.le ha.cont_uncurry ha.a3
      (continuousOn_wienerIntInf hW hσ ω) (continuousOn_wienerInt hW hσ M ω) hw_bd' x₀ x₀ ht
    simp only [sub_self, abs_zero, zero_add] at hflow
    have hexp : Real.exp (C₁ * t) ≤ Real.exp (C₁ * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 ha.pos_C₁.le)
    have hD0 : 0 ≤ D ω := (abs_nonneg _).trans (hw_bd 0 ⟨le_rfl, ha.pos_T.le⟩)
    have habs : |sol ℱ W P T a σ x₀ t ω - truncSol ℱ W P T a σ x₀ M t ω| ≤
        Real.exp (C₁ * T) * D ω := by
      calc |sol ℱ W P T a σ x₀ t ω - truncSol ℱ W P T a σ x₀ M t ω|
          ≤ D ω * Real.exp (C₁ * t) := hflow
        _ ≤ D ω * Real.exp (C₁ * T) := mul_le_mul_of_nonneg_left hexp hD0
        _ = Real.exp (C₁ * T) * D ω := mul_comm _ _
    calc |sol ℱ W P T a σ x₀ t ω - truncSol ℱ W P T a σ x₀ M t ω| ^ 2
        ≤ (Real.exp (C₁ * T) * D ω) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ = (Real.exp (C₁ * T)) ^ 2 * D ω ^ 2 := by ring
  have hlhs_int : Integrable (fun ω ↦
      |sol ℱ W P T a σ x₀ t ω - truncSol ℱ W P T a σ x₀ M t ω| ^ 2) P := by
    simpa [sq_abs] using ((memLp_sol hW ha hσ x₀ ht).sub
      (memLp_truncSol hW ha hσ x₀ M ht)).integrable_sq
  have hint_le : ∫ ω, |sol ℱ W P T a σ x₀ t ω - truncSol ℱ W P T a σ x₀ M t ω| ^ 2 ∂P ≤
      (K₁ * δ M) ^ 2 := by
    calc ∫ ω, |sol ℱ W P T a σ x₀ t ω - truncSol ℱ W P T a σ x₀ M t ω| ^ 2 ∂P
        ≤ ∫ ω, (Real.exp (C₁ * T)) ^ 2 * D ω ^ 2 ∂P :=
          integral_mono hlhs_int (hD_mem.integrable_sq.const_mul _) hpt
      _ = (Real.exp (C₁ * T)) ^ 2 * ∫ ω, D ω ^ 2 ∂P := integral_const_mul _ _
      _ ≤ (Real.exp (C₁ * T)) ^ 2 * (4 * (C₂ * δ M) ^ 2 * T) :=
          mul_le_mul_of_nonneg_left hD_int (sq_nonneg _)
      _ = (K₁ * δ M) ^ 2 := by
          have hsq : (K₁ * δ M) ^ 2 =
              (2 * C₂) ^ 2 * (Real.sqrt T) ^ 2 * (Real.exp (C₁ * T)) ^ 2 * (δ M) ^ 2 := by
            dsimp only [K₁]; ring
          rw [hsq, Real.sq_sqrt hσ.pos_T.le]
          ring
  have hK₁δ_nn : 0 ≤ K₁ * δ M :=
    mul_nonneg (by positivity [hσ.pos_C₂, hσ.pos_T]) (hσ.decay.pos M).le
  calc Real.sqrt (∫ ω, |sol ℱ W P T a σ x₀ t ω - truncSol ℱ W P T a σ x₀ M t ω| ^ 2 ∂P)
      ≤ Real.sqrt ((K₁ * δ M) ^ 2) := Real.sqrt_le_sqrt hint_le
    _ = K₁ * δ M := Real.sqrt_sq hK₁δ_nn

/-- Lemma 1: unified uniform $L^2(\Omega)$ running-supremum and $1/2$-Hölder
time-regularity bounds on `[0, T]` for both `sol` and all truncated solutions `truncSol`. -/
theorem lemma_sol {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T C₁ C₂ : ℝ} {δ : ℕ → ℝ}
    {a : ℝ → ℝ → ℝ} {σ : ℝ → SeqL2} (ha : DriftHypotheses T C₁ a)
    (hσ : DiffusionHypotheses T C₂ δ σ) (x₀ : ℝ) :
    ∃ K : ℝ, 0 < K ∧
      (∀ M : ℕ,
        ∫ ω, (sSup ((fun t : ℝ≥0 ↦ |sol ℱ W P T a σ x₀ (t : ℝ) ω|) ''
          Iic ⟨T, hσ.pos_T.le⟩)) ^ 2 ∂P +
        ∫ ω, (sSup ((fun t : ℝ≥0 ↦ |truncSol ℱ W P T a σ x₀ M (t : ℝ) ω|) ''
          Iic ⟨T, hσ.pos_T.le⟩)) ^ 2 ∂P ≤ K) ∧
      (∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
        ∫ ω, |sol ℱ W P T a σ x₀ t ω - sol ℱ W P T a σ x₀ s ω| ^ 2 ∂P ≤ K * |t - s|) ∧
      (∀ M : ℕ, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
        ∫ ω, |truncSol ℱ W P T a σ x₀ M t ω - truncSol ℱ W P T a σ x₀ M s ω| ^ 2 ∂P ≤
          K * |t - s|) := by
  obtain ⟨K₁, hK₁_pos, hK₁⟩ := lemma_sol_bound_inf hW ha hσ x₀
  obtain ⟨K₂, hK₂_pos, hK₂⟩ := lemma_sol_bound_trunc hW ha hσ x₀
  obtain ⟨K₃, _, hK₃⟩ := lemma_sol_regularity_inf hW ha hσ x₀
  obtain ⟨K₄, _, hK₄⟩ := lemma_sol_regularity_trunc hW ha hσ x₀
  let K : ℝ := max (K₁ + K₂) (max K₃ K₄)
  have h12 : K₁ + K₂ ≤ K := le_max_left _ _
  have h3 : K₃ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have h4 : K₄ ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨K, lt_of_lt_of_le (add_pos hK₁_pos hK₂_pos) h12,
    fun M ↦ (add_le_add hK₁ (hK₂ M)).trans h12,
    fun s hs t ht ↦ (hK₃ s hs t ht).trans (mul_le_mul_of_nonneg_right h3 (abs_nonneg _)),
    fun M s hs t ht ↦ (hK₄ M s hs t ht).trans (mul_le_mul_of_nonneg_right h4 (abs_nonneg _))⟩

end Lemma1AndProp1

end Papers.arxiv_2303_13171

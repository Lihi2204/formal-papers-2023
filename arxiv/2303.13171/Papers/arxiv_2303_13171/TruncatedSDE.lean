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

import Papers.arxiv_2303_13171.WienerLpBounds
import PaperLib.Probability.VariationalSPDE.CylindricalBdg

/-!
# Truncated Countably Dimensional SDEs, Solution Moments, and Truncation Error

This module formalizes Section 2 (Eq. (5), Lemma 1, and
Proposition 1) of Łukasz Stępień, *Adaptive step-size control for global
approximation of SDEs driven by countably dimensional Wiener process* (`arXiv:2303.13171v1`,
submitted 2023-03-23) under standard Lean axioms:

1. **Strong solutions $X^M$ and $X = X^\infty$**: constructs
   `truncSol` ($X^M$) and `sol` ($X$) via the pathwise additive-noise flow `timeDepAdditiveFlow`,
   proving the integral equation `SolvesTimeDepAdditiveEqOn`, pathwise uniqueness,
   $\mathcal{F}_t$-strong measurability, and $L^p(P)$ membership (`memLp_truncSol`, `memLp_sol`,
   `memLp_truncSol_lp`, `memLp_sol_lp`).
2. **Lemma 1 (`p = 2` and general `p ∈ [2, ∞)`)**: establishes uniform
   $L^2$ and arbitrary-$L^p$ (`2 ≤ p`, `[PPMSLS]`) supremum bounds and $1/2$-Hölder increment
   regularity on $[0, T]$ independent of $M$ and $\delta$ (`lemma_sol`, `lemma_sol_lp`, and their
   individual components).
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
  `Papers.arxiv_2303_13171.memLp_sol`, `Papers.arxiv_2303_13171.memLp_truncSol_lp`,
  `Papers.arxiv_2303_13171.memLp_sol_lp`: truncated and infinite-dimensional strong solutions.
* `Papers.arxiv_2303_13171.lemma_sol_bound_trunc`,
  `Papers.arxiv_2303_13171.lemma_sol_bound_inf`,
  `Papers.arxiv_2303_13171.lemma_sol_regularity_trunc`,
  `Papers.arxiv_2303_13171.lemma_sol_regularity_inf`,
  `Papers.arxiv_2303_13171.lemma_sol`,
  `Papers.arxiv_2303_13171.lemma_sol_bound_trunc_lp`,
  `Papers.arxiv_2303_13171.lemma_sol_bound_inf_lp`,
  `Papers.arxiv_2303_13171.lemma_sol_regularity_trunc_lp`,
  `Papers.arxiv_2303_13171.lemma_sol_regularity_inf_lp`,
  `Papers.arxiv_2303_13171.lemma_sol_lp`, `Papers.arxiv_2303_13171.prop_infdim`:
  Lemma 1 (`p = 2` and `2 ≤ p`) and Proposition 1.

## Source correspondence

* `main.tex` (`arXiv:2303.13171v1`, submitted 2023-03-23):
  * Eq. (5): `truncSol`, `sol`, `solvesTimeDepAdditiveEqOn_truncSol`,
    `solvesTimeDepAdditiveEqOn_sol`, `eqOn_truncSol_of_solvesTimeDepAdditiveEqOn`,
    `eqOn_sol_of_solvesTimeDepAdditiveEqOn`.
  * Lemma 1 (Eqs. (6)–(7)):
    `lemma_sol`, `lemma_sol_lp`, `lemma_sol_bound_trunc`, `lemma_sol_bound_inf`,
    `lemma_sol_regularity_trunc`, `lemma_sol_regularity_inf`.
  * Proposition 1: `prop_infdim`.

## Formalization Notes

`main.tex:247-259` states Lemma 1 literally for `p = 2` (and Proposition 2 in the Appendix uses
`p = 4`), while citing `[PPMSLS]` where the result holds for arbitrary `p ∈ [2, ∞)`. Both the
literal `p = 2` statement (`lemma_sol`) and the full `2 ≤ p` generalization (`lemma_sol_lp`) are
provided.
-/

public section

open Filter MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2303_13171

/-! ### Section 1: Strong solutions $X^M$ and $X = X^\infty$ -/

section StrongSolutions

/-- Truncated strong solution $X^M$ (`M ∈ ℕ`) of Eq. (5) driven by the first
`M` Wiener coordinates. -/
noncomputable def truncSol {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (W : ℕ → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (T : ℝ) (a : ℝ → ℝ → ℝ) (σ : ℝ → SeqL2) (x₀ : ℝ) (M : ℕ) (t : ℝ) (ω : Ω) : ℝ :=
  timeDepAdditiveFlow T a (fun s ↦ wienerInt ℱ W P T σ M s.toNNReal ω) x₀ t

/-- Infinite-dimensional strong solution $X = X^\infty$ of Eq. (1) / Eq. (5) driven by the
full countably dimensional Wiener process. -/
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

private lemma add_rpow_le_two_rpow {p : ℝ} (hp : 0 ≤ p) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x + y) ^ p ≤ 2 ^ p * (x ^ p + y ^ p) := by
  have h1 : (x + y) ^ p ≤ (2 * max x y) ^ p :=
    Real.rpow_le_rpow (add_nonneg hx hy) (by linarith [le_max_left x y, le_max_right x y]) hp
  have h2 : (max x y) ^ p ≤ x ^ p + y ^ p := by
    rcases le_total x y with hxy | hyx
    · rw [max_eq_right hxy]; linarith [Real.rpow_nonneg hx p]
    · rw [max_eq_left hyx]; linarith [Real.rpow_nonneg hy p]
  calc (x + y) ^ p ≤ 2 ^ p * (max x y) ^ p :=
        h1.trans_eq (Real.mul_rpow (by norm_num) (le_max_of_le_left hx))
    _ ≤ 2 ^ p * (x ^ p + y ^ p) := mul_le_mul_of_nonneg_left h2 (by positivity)

private lemma abs_timeDepAdditiveFlow_le_affine
    {T C₁ : ℝ} {a : ℝ → ℝ → ℝ} (ha : DriftHypotheses T C₁ a) (x₀ : ℝ)
    {I : ℝ → ℝ} (hI_zero : I 0 = 0) (hI_cont : ContinuousOn I (Icc 0 T))
    (S_W : ℝ) (hS_W : ∀ s ∈ Icc 0 T, |I s| ≤ S_W) {t : ℝ} (ht : t ∈ Icc 0 T) :
    |timeDepAdditiveFlow T a I x₀ t| ≤
      (|x₀| + C₁ * T) * Real.exp (C₁ * T) + Real.exp (C₁ * T) * S_W := by
  have hw_bd' : ∀ s ∈ Icc 0 T, |I s - I 0| ≤ S_W := by
    intro s hs; rw [hI_zero, sub_zero]; exact hS_W s hs
  have hflow := abs_timeDepAdditiveFlow_le ha.pos_T.le ha.cont_uncurry ha.a2 ha.a3
    hI_cont hw_bd' x₀ ht
  have hexp : Real.exp (C₁ * t) ≤ Real.exp (C₁ * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 ha.pos_C₁.le)
  have hSW_nn : 0 ≤ S_W := (abs_nonneg _).trans (hS_W 0 ⟨le_rfl, ha.pos_T.le⟩)
  have hnn : 0 ≤ |x₀| + C₁ * T + S_W := by positivity [ha.pos_C₁.le, ha.pos_T.le]
  calc |timeDepAdditiveFlow T a I x₀ t|
      ≤ (|x₀| + C₁ * T + S_W) * Real.exp (C₁ * t) := hflow
    _ ≤ (|x₀| + C₁ * T + S_W) * Real.exp (C₁ * T) := mul_le_mul_of_nonneg_left hexp hnn
    _ = (|x₀| + C₁ * T) * Real.exp (C₁ * T) + Real.exp (C₁ * T) * S_W := by ring

private lemma rpow_sSup_timeDepAdditiveFlow_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {T C₁ : ℝ} {a : ℝ → ℝ → ℝ} (ha : DriftHypotheses T C₁ a) (x₀ : ℝ)
    {I : ℝ≥0 → Ω → ℝ} (hI_zero : ∀ ω, I 0 ω = 0)
    (hI_cont : ∀ ω, ContinuousOn (fun t : ℝ ↦ I t.toNNReal ω) (Icc 0 T))
    {p B_W : ℝ} (hp : 1 < p) (_hB_W_nn : 0 ≤ B_W)
    (hSW_mem : MemLp (fun ω ↦ sSup ((fun t : ℝ≥0 ↦ |I t ω|) '' Iic ⟨T, ha.pos_T.le⟩))
      (ENNReal.ofReal p) P)
    (hSW_int : ∫ ω, (sSup ((fun t : ℝ≥0 ↦ |I t ω|) '' Iic ⟨T, ha.pos_T.le⟩)) ^ p ∂P ≤ B_W)
    (hSX_meas : AEStronglyMeasurable (fun ω ↦ sSup ((fun t : ℝ≥0 ↦
      |timeDepAdditiveFlow T a (fun s ↦ I s.toNNReal ω) x₀ (t : ℝ)|) ''
        Iic ⟨T, ha.pos_T.le⟩)) P) :
    let S_X := fun ω ↦ sSup ((fun t : ℝ≥0 ↦
      |timeDepAdditiveFlow T a (fun s ↦ I s.toNNReal ω) x₀ (t : ℝ)|) ''
        Iic ⟨T, ha.pos_T.le⟩)
    Integrable (fun ω ↦ S_X ω ^ p) P ∧
      ∫ ω, S_X ω ^ p ∂P ≤
        2 ^ p * (((|x₀| + C₁ * T) * Real.exp (C₁ * T)) ^ p +
          (Real.exp (C₁ * T)) ^ p * B_W) := by
  have hp_pos : 0 < p := by linarith
  let A₀ : ℝ := (|x₀| + C₁ * T) * Real.exp (C₁ * T)
  let B₀ : ℝ := Real.exp (C₁ * T)
  let S_W (ω : Ω) : ℝ := sSup ((fun t : ℝ≥0 ↦ |I t ω|) '' Iic ⟨T, ha.pos_T.le⟩)
  let S_X (ω : Ω) : ℝ := sSup ((fun t : ℝ≥0 ↦
    |timeDepAdditiveFlow T a (fun s ↦ I s.toNNReal ω) x₀ (t : ℝ)|) '' Iic ⟨T, ha.pos_T.le⟩)
  have hSW_nn (ω : Ω) : 0 ≤ S_W ω := by
    simpa [S_W, Real.toNNReal_coe] using zero_le_sSup_abs_image_Iic ha.pos_T.le (hI_cont ω)
  have hSW_bd (ω : Ω) {s : ℝ} (hs : s ∈ Icc 0 T) : |I s.toNNReal ω| ≤ S_W ω := by
    simpa [S_W, Real.toNNReal_coe] using
      sSup_abs_image_Iic_le (f := fun t : ℝ≥0 ↦ I t ω) ha.pos_T.le
        (by simpa [Real.toNNReal_coe] using hI_cont ω) hs
  have hSX_le (ω : Ω) : S_X ω ≤ A₀ + B₀ * S_W ω := by
    refine csSup_le ⟨|timeDepAdditiveFlow T a (fun s ↦ I s.toNNReal ω) x₀ 0|,
      0, NNReal.coe_nonneg _, rfl⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    exact abs_timeDepAdditiveFlow_le_affine ha x₀ (by simpa [Real.toNNReal_zero] using hI_zero ω)
      (hI_cont ω) (S_W ω) (fun s hs ↦ hSW_bd ω hs)
      ⟨NNReal.coe_nonneg t, NNReal.coe_le_coe.mpr ht⟩
  have hSX_nn (ω : Ω) : 0 ≤ S_X ω := zero_le_sSup_abs_image_Iic ha.pos_T.le
    ((solvesTimeDepAdditiveEqOn_timeDepAdditiveFlow ha.pos_T.le ha.cont_uncurry ha.a3
      (hI_cont ω) x₀).continuousOn)
  have hSX_p (ω : Ω) : S_X ω ^ p ≤ 2 ^ p * (A₀ ^ p + B₀ ^ p * S_W ω ^ p) := by
    have h2 := add_rpow_le_two_rpow hp_pos.le (by positivity [ha.pos_C₁.le, ha.pos_T.le] : 0 ≤ A₀)
      (mul_nonneg (Real.exp_nonneg (C₁ * T)) (hSW_nn ω))
    rw [Real.mul_rpow (Real.exp_nonneg (C₁ * T)) (hSW_nn ω)] at h2
    exact (Real.rpow_le_rpow (hSX_nn ω) (hSX_le ω) hp_pos.le).trans h2
  have hSW_int_p : Integrable (fun ω ↦ S_W ω ^ p) P := by
    have h := hSW_mem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top
    refine h.congr (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [S_W]
    rw [ENNReal.toReal_ofReal hp_pos.le, Real.norm_of_nonneg (hSW_nn ω)]
  have hrhs_int : Integrable (fun ω ↦ 2 ^ p * (A₀ ^ p + B₀ ^ p * S_W ω ^ p)) P :=
    ((integrable_const _).add (hSW_int_p.const_mul _)).const_mul _
  have hSX_int_p : Integrable (fun ω ↦ S_X ω ^ p) P :=
    hrhs_int.mono' ((continuous_id.rpow_const fun _ ↦ Or.inr hp_pos.le).comp_aestronglyMeasurable
      hSX_meas) (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hSX_nn ω) _)]; exact hSX_p ω)
  refine ⟨hSX_int_p, (integral_mono hSX_int_p hrhs_int hSX_p).trans ?_⟩
  rw [integral_const_mul, integral_add (integrable_const _) (hSW_int_p.const_mul _),
    integral_const, integral_const_mul]
  simp only [probReal_univ, one_smul]
  gcongr

private lemma memLp_timeDepAdditiveFlow_rpow
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {T C₁ : ℝ} {a : ℝ → ℝ → ℝ} (ha : DriftHypotheses T C₁ a) (x₀ : ℝ)
    {I : ℝ≥0 → Ω → ℝ} (hI_zero : ∀ ω, I 0 ω = 0)
    (hI_cont : ∀ ω, ContinuousOn (fun t : ℝ ↦ I t.toNNReal ω) (Icc 0 T))
    {p : ℝ} (_hp : 1 < p)
    (hSW_mem : MemLp (fun ω ↦ sSup ((fun t : ℝ≥0 ↦ |I t ω|) '' Iic ⟨T, ha.pos_T.le⟩))
      (ENNReal.ofReal p) P)
    {t : ℝ} (ht : t ∈ Icc 0 T)
    (hX_meas : AEStronglyMeasurable (fun ω ↦
      timeDepAdditiveFlow T a (fun s ↦ I s.toNNReal ω) x₀ t) P) :
    MemLp (fun ω ↦ timeDepAdditiveFlow T a (fun s ↦ I s.toNNReal ω) x₀ t) (ENNReal.ofReal p) P := by
  let S_W (ω : Ω) : ℝ := sSup ((fun s : ℝ≥0 ↦ |I s ω|) '' Iic ⟨T, ha.pos_T.le⟩)
  refine ((memLp_const ((|x₀| + C₁ * T) * Real.exp (C₁ * T))).add
    (hSW_mem.const_mul (Real.exp (C₁ * T)))).mono hX_meas (.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  have hSW_bd : ∀ s ∈ Icc 0 T, |I s.toNNReal ω| ≤ S_W ω := fun s hs ↦ by
    simpa [S_W, Real.toNNReal_coe] using
      sSup_abs_image_Iic_le (f := fun r : ℝ≥0 ↦ I r ω) ha.pos_T.le
        (by simpa [Real.toNNReal_coe] using hI_cont ω) hs
  exact (abs_timeDepAdditiveFlow_le_affine ha x₀ (by simpa [Real.toNNReal_zero] using hI_zero ω)
    (hI_cont ω) (S_W ω) hSW_bd ht).trans (le_abs_self _)

private lemma rpow_regularity_timeDepAdditiveFlow_of_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {T C₁ : ℝ} {a : ℝ → ℝ → ℝ} (ha : DriftHypotheses T C₁ a) (x₀ : ℝ)
    {I : ℝ≥0 → Ω → ℝ}
    (hI_cont : ∀ ω, ContinuousOn (fun t : ℝ ↦ I t.toNNReal ω) (Icc 0 T))
    {p B_W K_sup : ℝ} (hp : 2 ≤ p) (_hB_W_pos : 0 < B_W) (_hK_sup_pos : 0 < K_sup)
    (hSX_int_p : Integrable (fun ω ↦ (sSup ((fun r : ℝ≥0 ↦
      |timeDepAdditiveFlow T a (fun s ↦ I s.toNNReal ω) x₀ (r : ℝ)|) ''
        Iic ⟨T, ha.pos_T.le⟩)) ^ p) P)
    (hSX_bd : ∫ ω, (sSup ((fun r : ℝ≥0 ↦
      |timeDepAdditiveFlow T a (fun s ↦ I s.toNNReal ω) x₀ (r : ℝ)|) ''
        Iic ⟨T, ha.pos_T.le⟩)) ^ p ∂P ≤ K_sup)
    (hI_inc : ∀ u ∈ Icc 0 T, ∀ v ∈ Icc 0 T, u ≤ v →
      MemLp (fun ω ↦ I v.toNNReal ω - I u.toNNReal ω) (ENNReal.ofReal p) P ∧
      ∫ ω, |I v.toNNReal ω - I u.toNNReal ω| ^ p ∂P ≤ B_W * (v - u) ^ (p / 2))
    (hX_mem : ∀ t ∈ Icc 0 T, MemLp (fun ω ↦
      timeDepAdditiveFlow T a (fun s ↦ I s.toNNReal ω) x₀ t) (ENNReal.ofReal p) P)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    ∫ ω, |timeDepAdditiveFlow T a (fun r ↦ I r.toNNReal ω) x₀ t -
      timeDepAdditiveFlow T a (fun r ↦ I r.toNNReal ω) x₀ s| ^ p ∂P ≤
      (2 ^ p * (C₁ ^ p * 2 ^ p * (1 + K_sup) * T ^ (p / 2)) + 2 ^ p * B_W) *
        |t - s| ^ (p / 2) := by
  have hp_pos : 0 < p := by linarith
  let X (t : ℝ) (ω : Ω) : ℝ := timeDepAdditiveFlow T a (fun s ↦ I s.toNNReal ω) x₀ t
  let S_X (ω : Ω) : ℝ := sSup ((fun r : ℝ≥0 ↦ |X (r : ℝ) ω|) '' Iic ⟨T, ha.pos_T.le⟩)
  have hcont_X (ω : Ω) := (solvesTimeDepAdditiveEqOn_timeDepAdditiveFlow ha.pos_T.le
    ha.cont_uncurry ha.a3 (hI_cont ω) x₀).continuousOn
  have hS_X_nn (ω : Ω) : 0 ≤ S_X ω := zero_le_sSup_abs_image_Iic ha.pos_T.le (hcont_X ω)
  have hordered {u v : ℝ} (hu : u ∈ Icc 0 T) (hv : v ∈ Icc 0 T) (huv : u ≤ v) :
      ∫ ω, |X v ω - X u ω| ^ p ∂P ≤
        (2 ^ p * (C₁ ^ p * 2 ^ p * (1 + K_sup) * T ^ (p / 2)) + 2 ^ p * B_W) *
          (v - u) ^ (p / 2) := by
    have huv_p : (v - u) ^ p ≤ T ^ (p / 2) * (v - u) ^ (p / 2) := by
      have h1 : (v - u) ^ p = (v - u) ^ (p / 2) * (v - u) ^ (p / 2) := by
        rw [← Real.rpow_add' (sub_nonneg.mpr huv) (by linarith : p / 2 + p / 2 ≠ 0)]; ring_nf
      rw [h1]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (sub_nonneg.mpr huv) (by linarith [hu.1, hv.2]) (by linarith))
        (Real.rpow_nonneg (sub_nonneg.mpr huv) _)
    have hpt (ω : Ω) : |X v ω - X u ω| ^ p ≤
        2 ^ p * (C₁ ^ p * 2 ^ p * (1 + S_X ω ^ p) * T ^ (p / 2) * (v - u) ^ (p / 2)) +
          2 ^ p * |I v.toNNReal ω - I u.toNNReal ω| ^ p := by
      have hsol := solvesTimeDepAdditiveEqOn_timeDepAdditiveFlow ha.pos_T.le ha.cont_uncurry ha.a3
        (hI_cont ω) x₀
      have hc_drift : ContinuousOn (fun r ↦ a r (X r ω)) (Icc 0 T) :=
        ha.cont_uncurry.comp (continuousOn_id.prodMk hsol.1) fun _ hr ↦ ⟨hr, mem_univ _⟩
      have hsplit : (∫ r in (0 : ℝ)..v, a r (X r ω)) - (∫ r in (0 : ℝ)..u, a r (X r ω)) =
          ∫ r in u..v, a r (X r ω) :=
        sub_eq_of_eq_add' (intervalIntegral.integral_add_adjacent_intervals
          ((hc_drift.mono (by rw [uIcc_of_le hu.1]; exact Icc_subset_Icc_right hu.2)
            ).intervalIntegrable)
          ((hc_drift.mono (by rw [uIcc_of_le huv]; exact Icc_subset_Icc hu.1 hv.2)
            ).intervalIntegrable)).symm
      have hdiff_eq : X v ω - X u ω =
          (∫ r in u..v, a r (X r ω)) + (I v.toNNReal ω - I u.toNNReal ω) := by
        dsimp only [X]; rw [hsol.2 v hv, hsol.2 u hu]; linarith [hsplit]
      have hint_bd : |∫ r in u..v, a r (X r ω)| ≤ C₁ * (1 + S_X ω) * (v - u) := by
        rw [← Real.norm_eq_abs]
        refine (intervalIntegral.norm_integral_le_of_norm_le (g := fun _ ↦ C₁ * (1 + S_X ω)) huv
          (.of_forall fun r hr ↦ ?_) intervalIntegrable_const).trans_eq ?_
        · have hrT : r ∈ Icc 0 T := ⟨hu.1.trans hr.1.le, hr.2.trans hv.2⟩
          have hx_le : |X r ω| ≤ S_X ω := by
            have hc' : ContinuousOn (fun q : ℝ ↦ X (q.toNNReal : ℝ) ω) (Icc 0 T) :=
              (hcont_X ω).congr fun q hq ↦ by rw [Real.coe_toNNReal q hq.1]
            simpa [Real.coe_toNNReal r hrT.1] using
              sSup_abs_image_Iic_le (f := fun q : ℝ≥0 ↦ X q ω) ha.pos_T.le hc' hrT
          rw [Real.norm_eq_abs]
          exact (ha.abs_le hrT _).trans
            (mul_le_mul_of_nonneg_left (add_le_add_right hx_le 1) ha.pos_C₁.le)
        · rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      have htri : |X v ω - X u ω| ≤
          C₁ * (1 + S_X ω) * (v - u) + |I v.toNNReal ω - I u.toNNReal ω| := by
        rw [hdiff_eq]
        exact (abs_add_le _ _).trans (add_le_add hint_bd le_rfl)
      have hrpow_tri := (Real.rpow_le_rpow (abs_nonneg _) htri hp_pos.le).trans
        (add_rpow_le_two_rpow hp_pos.le
          (by positivity [ha.pos_C₁.le, hS_X_nn ω, sub_nonneg.mpr huv]) (abs_nonneg _))
      have h2 : (1 + S_X ω) ^ p ≤ 2 ^ p * (1 + S_X ω ^ p) := by
        simpa using add_rpow_le_two_rpow hp_pos.le zero_le_one (hS_X_nn ω)
      have hdrift_p : (C₁ * (1 + S_X ω) * (v - u)) ^ p ≤
          C₁ ^ p * 2 ^ p * (1 + S_X ω ^ p) * T ^ (p / 2) * (v - u) ^ (p / 2) := by
        rw [Real.mul_rpow (by positivity [ha.pos_C₁.le, hS_X_nn ω]) (sub_nonneg.mpr huv),
          Real.mul_rpow ha.pos_C₁.le (by positivity [hS_X_nn ω])]
        calc C₁ ^ p * (1 + S_X ω) ^ p * (v - u) ^ p
            ≤ C₁ ^ p * (2 ^ p * (1 + S_X ω ^ p)) * (T ^ (p / 2) * (v - u) ^ (p / 2)) := by
              gcongr <;> positivity [ha.pos_C₁.le, ha.pos_T.le, hS_X_nn ω, sub_nonneg.mpr huv]
          _ = _ := by ring
      calc |X v ω - X u ω| ^ p
          ≤ 2 ^ p * ((C₁ * (1 + S_X ω) * (v - u)) ^ p + |I v.toNNReal ω - I u.toNNReal ω| ^ p) :=
            hrpow_tri
        _ ≤ _ := by rw [mul_add]; gcongr
    obtain ⟨hΔI_mem, hΔI_bd⟩ := hI_inc u hu v hv huv
    have hΔI_int : Integrable (fun ω ↦ |I v.toNNReal ω - I u.toNNReal ω| ^ p) P := by
      simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hp_pos.le] using
        hΔI_mem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top
    have hlhs_int : Integrable (fun ω ↦ |X v ω - X u ω| ^ p) P := by
      simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hp_pos.le] using
        ((hX_mem v hv).sub (hX_mem u hu)).integrable_norm_rpow
          (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top
    have hrhs1 : Integrable (fun ω ↦
        2 ^ p * (C₁ ^ p * 2 ^ p * (1 + S_X ω ^ p) * T ^ (p / 2) * (v - u) ^ (p / 2))) P :=
      (((((integrable_const 1).add hSX_int_p).const_mul (C₁ ^ p * 2 ^ p)).mul_const _).mul_const _
        ).const_mul _
    have hrhs2 : Integrable (fun ω ↦ 2 ^ p * |I v.toNNReal ω - I u.toNNReal ω| ^ p) P :=
      hΔI_int.const_mul _
    calc ∫ ω, |X v ω - X u ω| ^ p ∂P
        ≤ ∫ ω, (2 ^ p * (C₁ ^ p * 2 ^ p * (1 + S_X ω ^ p) * T ^ (p / 2) * (v - u) ^ (p / 2)) +
            2 ^ p * |I v.toNNReal ω - I u.toNNReal ω| ^ p) ∂P :=
          integral_mono hlhs_int (hrhs1.add hrhs2) hpt
      _ = 2 ^ p * (C₁ ^ p * 2 ^ p * (1 + ∫ ω, S_X ω ^ p ∂P) * T ^ (p / 2) * (v - u) ^ (p / 2)) +
            2 ^ p * ∫ ω, |I v.toNNReal ω - I u.toNNReal ω| ^ p ∂P := by
          rw [integral_add hrhs1 hrhs2, integral_const_mul, integral_mul_const, integral_mul_const,
            integral_const_mul, integral_add (integrable_const _) hSX_int_p, integral_const,
            integral_const_mul]
          simp only [probReal_univ, one_smul]; ring
      _ ≤ 2 ^ p * (C₁ ^ p * 2 ^ p * (1 + K_sup) * T ^ (p / 2) * (v - u) ^ (p / 2)) +
            2 ^ p * (B_W * (v - u) ^ (p / 2)) := by
          gcongr
          · positivity [ha.pos_T.le]
          · positivity [ha.pos_C₁.le]
      _ = _ := by ring
  rcases le_total s t with hst | hts
  · rw [abs_of_nonneg (sub_nonneg.mpr hst)]; exact hordered hs ht hst
  · rw [abs_of_nonpos (sub_nonpos.mpr hts), neg_sub]
    have hsymm : (fun ω ↦ |X t ω - X s ω| ^ p) = fun ω ↦ |X s ω - X t ω| ^ p := by
      ext ω; rw [abs_sub_comm]
    simpa only [X, hsymm] using hordered ht hs hts

private lemma aestronglyMeasurable_sSup_process
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ}
    (hT : 0 < T) {Y : ℝ → Ω → ℝ}
    (hY_sm : ∀ t ∈ Icc 0 T, StronglyMeasurable[ℱ t.toNNReal] (Y t))
    (hY_cont : ∀ ω, ContinuousOn (fun t ↦ Y t ω) (Icc 0 T)) :
    AEStronglyMeasurable (fun ω ↦ sSup ((fun t : ℝ≥0 ↦ |Y (t : ℝ) ω|) '' Iic ⟨T, hT.le⟩)) P := by
  refine (measurable_sSup_abs_image_Iic (T := ⟨T, hT.le⟩) (fun t ht ↦ ?_)
    (fun ω ↦ (hY_cont ω).comp continuous_subtype_val.continuousOn
      fun u hu ↦ ⟨NNReal.coe_nonneg u, NNReal.coe_le_coe.mpr hu⟩)).aestronglyMeasurable
  have hsm := hY_sm ↑t ⟨NNReal.coe_nonneg t, NNReal.coe_le_coe.mpr ht⟩
  rw [Real.toNNReal_coe] at hsm
  exact hsm.mono (ℱ.le t)

/-- Lemma 1 (arbitrary `p > 1`, in particular `p ∈ [2, ∞)`): uniform $L^p$-supremum bound on
`[0, T]` for `truncSol`, independent of `M` and `δ`. -/
theorem lemma_sol_bound_trunc_lp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T C₁ C₂ : ℝ} {δ : ℕ → ℝ}
    {a : ℝ → ℝ → ℝ} {σ : ℝ → SeqL2} (ha : DriftHypotheses T C₁ a)
    (hσ : DiffusionHypotheses T C₂ δ σ) (x₀ : ℝ) {p : ℝ} (hp : 1 < p) :
    ∃ K : ℝ, 0 < K ∧ ∀ M : ℕ,
      Integrable (fun ω ↦ (sSup ((fun t : ℝ≥0 ↦ |truncSol ℱ W P T a σ x₀ M (t : ℝ) ω|) ''
        Iic ⟨T, hσ.pos_T.le⟩)) ^ p) P ∧
      ∫ ω, (sSup ((fun t : ℝ≥0 ↦ |truncSol ℱ W P T a σ x₀ M (t : ℝ) ω|) ''
        Iic ⟨T, hσ.pos_T.le⟩)) ^ p ∂P ≤ K := by
  have := hW.isProbabilityMeasure
  obtain ⟨B_W, hB_W_pos, hSW⟩ := integral_rpow_sSup_wienerInt_le hW hσ hp
  let K : ℝ := 2 ^ p * (((|x₀| + C₁ * T) * Real.exp (C₁ * T)) ^ p + (Real.exp (C₁ * T)) ^ p * B_W)
  refine ⟨K, by positivity [ha.pos_C₁.le, ha.pos_T.le], fun M ↦ ?_⟩
  exact rpow_sSup_timeDepAdditiveFlow_le ha x₀ (wienerInt_zero ℱ W P T σ M)
    (continuousOn_wienerInt hW hσ M) hp hB_W_pos.le (hSW M).1 (hSW M).2
    (aestronglyMeasurable_sSup_process hσ.pos_T
      (fun _ ht ↦ stronglyMeasurable_truncSol hW ha hσ x₀ M ht.1 ht.2)
      (continuousOn_truncSol hW ha hσ x₀ M))

/-- Lemma 1 (arbitrary `p > 1`, in particular `p ∈ [2, ∞)`): $L^p$-supremum bound on `[0, T]` for
`sol`. -/
theorem lemma_sol_bound_inf_lp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T C₁ C₂ : ℝ} {δ : ℕ → ℝ}
    {a : ℝ → ℝ → ℝ} {σ : ℝ → SeqL2} (ha : DriftHypotheses T C₁ a)
    (hσ : DiffusionHypotheses T C₂ δ σ) (x₀ : ℝ) {p : ℝ} (hp : 1 < p) :
    ∃ K : ℝ, 0 < K ∧
      Integrable (fun ω ↦ (sSup ((fun t : ℝ≥0 ↦ |sol ℱ W P T a σ x₀ (t : ℝ) ω|) ''
        Iic ⟨T, hσ.pos_T.le⟩)) ^ p) P ∧
      ∫ ω, (sSup ((fun t : ℝ≥0 ↦ |sol ℱ W P T a σ x₀ (t : ℝ) ω|) ''
        Iic ⟨T, hσ.pos_T.le⟩)) ^ p ∂P ≤ K := by
  have := hW.isProbabilityMeasure
  obtain ⟨B_W, hB_W_pos, hSW_mem, hSW_int⟩ := integral_rpow_sSup_wienerIntInf_le hW hσ hp
  let K : ℝ := 2 ^ p * (((|x₀| + C₁ * T) * Real.exp (C₁ * T)) ^ p + (Real.exp (C₁ * T)) ^ p * B_W)
  refine ⟨K, by positivity [ha.pos_C₁.le, ha.pos_T.le], ?_⟩
  exact rpow_sSup_timeDepAdditiveFlow_le ha x₀ (wienerIntInf_zero ℱ W P T σ)
    (continuousOn_wienerIntInf hW hσ) hp hB_W_pos.le hSW_mem hSW_int
    (aestronglyMeasurable_sSup_process hσ.pos_T
      (fun _ ht ↦ stronglyMeasurable_sol hW ha hσ x₀ ht.1 ht.2) (continuousOn_sol hW ha hσ x₀))

/-- `MemLp (truncSol ... t) (ENNReal.ofReal p) P` for every `p > 1` and `t ∈ [0, T]`. -/
theorem memLp_truncSol_lp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T C₁ C₂ : ℝ} {δ : ℕ → ℝ}
    {a : ℝ → ℝ → ℝ} {σ : ℝ → SeqL2} (ha : DriftHypotheses T C₁ a)
    (hσ : DiffusionHypotheses T C₂ δ σ) (x₀ : ℝ) (M : ℕ) {p : ℝ} (hp : 1 < p)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    MemLp (truncSol ℱ W P T a σ x₀ M t) (ENNReal.ofReal p) P := by
  have := hW.isProbabilityMeasure
  obtain ⟨_, _, hSW⟩ := integral_rpow_sSup_wienerInt_le hW hσ hp
  exact memLp_timeDepAdditiveFlow_rpow ha x₀ (wienerInt_zero ℱ W P T σ M)
    (continuousOn_wienerInt hW hσ M) hp (hSW M).1 ht
    ((stronglyMeasurable_truncSol hW ha hσ x₀ M ht.1 ht.2).mono
      (ℱ.le t.toNNReal)).aestronglyMeasurable

/-- `MemLp (sol ... t) (ENNReal.ofReal p) P` for every `p > 1` and `t ∈ [0, T]`. -/
theorem memLp_sol_lp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T C₁ C₂ : ℝ} {δ : ℕ → ℝ}
    {a : ℝ → ℝ → ℝ} {σ : ℝ → SeqL2} (ha : DriftHypotheses T C₁ a)
    (hσ : DiffusionHypotheses T C₂ δ σ) (x₀ : ℝ) {p : ℝ} (hp : 1 < p)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    MemLp (sol ℱ W P T a σ x₀ t) (ENNReal.ofReal p) P := by
  have := hW.isProbabilityMeasure
  obtain ⟨_, _, hSW_mem, _⟩ := integral_rpow_sSup_wienerIntInf_le hW hσ hp
  exact memLp_timeDepAdditiveFlow_rpow ha x₀ (wienerIntInf_zero ℱ W P T σ)
    (continuousOn_wienerIntInf hW hσ) hp hSW_mem ht
    ((stronglyMeasurable_sol hW ha hσ x₀ ht.1 ht.2).mono (ℱ.le t.toNNReal)).aestronglyMeasurable

/-- Lemma 1 (`[PPMSLS]`, arbitrary `2 ≤ p`): uniform $L^p$ $1/2$-Hölder increment bound
`𝔼[|X^M(t) - X^M(s)|^p] ≤ K * |t - s|^(p/2)` on `[0, T]` for `truncSol`, independent of `M` and
`δ`. -/
theorem lemma_sol_regularity_trunc_lp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T C₁ C₂ : ℝ} {δ : ℕ → ℝ}
    {a : ℝ → ℝ → ℝ} {σ : ℝ → SeqL2} (ha : DriftHypotheses T C₁ a)
    (hσ : DiffusionHypotheses T C₂ δ σ) (x₀ : ℝ) {p : ℝ} (hp : 2 ≤ p) :
    ∃ K : ℝ, 0 < K ∧ ∀ M : ℕ, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      ∫ ω, |truncSol ℱ W P T a σ x₀ M t ω - truncSol ℱ W P T a σ x₀ M s ω| ^ p ∂P ≤
        K * |t - s| ^ (p / 2) := by
  have := hW.isProbabilityMeasure
  have hp1 : 1 < p := by linarith
  obtain ⟨K_sup, hK_sup_pos, hsup⟩ := lemma_sol_bound_trunc_lp hW ha hσ x₀ hp1
  obtain ⟨B_W, hB_W_pos, hΔW⟩ := memLp_rpow_wienerInt_sub hW hσ hp1
  exact ⟨_, by positivity [ha.pos_C₁, ha.pos_T], fun M s hs t ht ↦
    rpow_regularity_timeDepAdditiveFlow_of_le ha x₀ (continuousOn_wienerInt hW hσ M)
      hp hB_W_pos hK_sup_pos (hsup M).1 (hsup M).2 (hΔW M)
      (fun r hr ↦ memLp_truncSol_lp hW ha hσ x₀ M hp1 hr) hs ht⟩

/-- Lemma 1 (`[PPMSLS]`, arbitrary `2 ≤ p`): $L^p$ $1/2$-Hölder increment bound
`𝔼[|X(t) - X(s)|^p] ≤ K * |t - s|^(p/2)` on `[0, T]` for `sol`. -/
theorem lemma_sol_regularity_inf_lp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T C₁ C₂ : ℝ} {δ : ℕ → ℝ}
    {a : ℝ → ℝ → ℝ} {σ : ℝ → SeqL2} (ha : DriftHypotheses T C₁ a)
    (hσ : DiffusionHypotheses T C₂ δ σ) (x₀ : ℝ) {p : ℝ} (hp : 2 ≤ p) :
    ∃ K : ℝ, 0 < K ∧ ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      ∫ ω, |sol ℱ W P T a σ x₀ t ω - sol ℱ W P T a σ x₀ s ω| ^ p ∂P ≤
        K * |t - s| ^ (p / 2) := by
  have := hW.isProbabilityMeasure
  have hp1 : 1 < p := by linarith
  obtain ⟨K_sup, hK_sup_pos, hsup_int, hsup_bd⟩ := lemma_sol_bound_inf_lp hW ha hσ x₀ hp1
  obtain ⟨B_W, hB_W_pos, hΔW⟩ := memLp_rpow_wienerIntInf_sub hW hσ hp1
  exact ⟨_, by positivity [ha.pos_C₁, ha.pos_T], fun s hs t ht ↦
    rpow_regularity_timeDepAdditiveFlow_of_le ha x₀ (continuousOn_wienerIntInf hW hσ)
      hp hB_W_pos hK_sup_pos hsup_int hsup_bd hΔW (fun r hr ↦ memLp_sol_lp hW ha hσ x₀ hp1 hr)
      hs ht⟩

/-- Lemma 1 (full `[PPMSLS]` moment generality for all `p ∈ [2, ∞)`): unified uniform
$L^p(\Omega)$ running-supremum and $1/2$-Hölder time-regularity bounds on `[0, T]` for both
`sol` and all truncated solutions `truncSol`, extending `lemma_sol` (`p = 2` in `main.tex:247-259`)
to arbitrary exponents `2 ≤ p`. -/
theorem lemma_sol_lp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T C₁ C₂ : ℝ} {δ : ℕ → ℝ}
    {a : ℝ → ℝ → ℝ} {σ : ℝ → SeqL2} (ha : DriftHypotheses T C₁ a)
    (hσ : DiffusionHypotheses T C₂ δ σ) (x₀ : ℝ) {p : ℝ} (hp : 2 ≤ p) :
    ∃ K : ℝ, 0 < K ∧
      Integrable (fun ω ↦ (sSup ((fun t : ℝ≥0 ↦ |sol ℱ W P T a σ x₀ (t : ℝ) ω|) ''
        Iic ⟨T, hσ.pos_T.le⟩)) ^ p) P ∧
      (∀ M : ℕ,
        Integrable (fun ω ↦ (sSup ((fun t : ℝ≥0 ↦ |truncSol ℱ W P T a σ x₀ M (t : ℝ) ω|) ''
          Iic ⟨T, hσ.pos_T.le⟩)) ^ p) P ∧
        ∫ ω, (sSup ((fun t : ℝ≥0 ↦ |sol ℱ W P T a σ x₀ (t : ℝ) ω|) ''
          Iic ⟨T, hσ.pos_T.le⟩)) ^ p ∂P +
        ∫ ω, (sSup ((fun t : ℝ≥0 ↦ |truncSol ℱ W P T a σ x₀ M (t : ℝ) ω|) ''
          Iic ⟨T, hσ.pos_T.le⟩)) ^ p ∂P ≤ K) ∧
      (∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
        Integrable (fun ω ↦ |sol ℱ W P T a σ x₀ t ω - sol ℱ W P T a σ x₀ s ω| ^ p) P ∧
        ∫ ω, |sol ℱ W P T a σ x₀ t ω - sol ℱ W P T a σ x₀ s ω| ^ p ∂P ≤
          K * |t - s| ^ (p / 2)) ∧
      (∀ M : ℕ, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
        Integrable (fun ω ↦ |truncSol ℱ W P T a σ x₀ M t ω -
          truncSol ℱ W P T a σ x₀ M s ω| ^ p) P ∧
        ∫ ω, |truncSol ℱ W P T a σ x₀ M t ω - truncSol ℱ W P T a σ x₀ M s ω| ^ p ∂P ≤
          K * |t - s| ^ (p / 2)) := by
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  obtain ⟨K₁, hK₁_pos, hK₁_int, hK₁⟩ := lemma_sol_bound_inf_lp hW ha hσ x₀ hp1
  obtain ⟨K₂, hK₂_pos, hK₂⟩ := lemma_sol_bound_trunc_lp hW ha hσ x₀ hp1
  obtain ⟨K₃, _, hK₃⟩ := lemma_sol_regularity_inf_lp hW ha hσ x₀ hp
  obtain ⟨K₄, _, hK₄⟩ := lemma_sol_regularity_trunc_lp hW ha hσ x₀ hp
  refine ⟨max (K₁ + K₂) (max K₃ K₄),
    lt_of_lt_of_le (add_pos hK₁_pos hK₂_pos) (le_max_left _ _),
    hK₁_int,
    fun M ↦ ⟨(hK₂ M).1, (add_le_add hK₁ (hK₂ M).2).trans (le_max_left _ _)⟩,
    fun s hs t ht ↦ ⟨?_, (hK₃ s hs t ht).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (by positivity))⟩,
    fun M s hs t ht ↦ ⟨?_, (hK₄ M s hs t ht).trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (by positivity))⟩⟩
  · have hmem := (memLp_sol_lp hW ha hσ x₀ hp1 ht).sub (memLp_sol_lp hW ha hσ x₀ hp1 hs)
    simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hp0.le] using
      hmem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
  · have hmem := (memLp_truncSol_lp hW ha hσ x₀ M hp1 ht).sub
      (memLp_truncSol_lp hW ha hσ x₀ M hp1 hs)
    simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hp0.le] using
      hmem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top

end Lemma1AndProp1

end Papers.arxiv_2303_13171

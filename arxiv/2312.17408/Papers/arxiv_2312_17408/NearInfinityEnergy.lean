module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yannis Angelopoulos, "Supersonic flow past
   an airfoil", arXiv:2312.17408, https://arxiv.org/abs/2312.17408. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_17408.EnergyAndBootstrap

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Near-Infinity Multiplier Energy Absorption and Bootstrap Closure

Formalization of the near-infinity multiplier energy absorption step and bootstrap closure bound
in Subsection 6.3 (`supersonic.tex`, lines 740–755) of Yannis Angelopoulos,
*Supersonic flow past an airfoil* (`arXiv:2312.17408v2`,
`supersonic.tex`).

Combining the characteristic rectangle energy identity (`dynEnergy_rectangle_identity`),
null-frame energy density coercivity (`nullEnergyDensity_lower_bound`,
`nullEnergyDensity_upper_bound`), deformation contraction (`abs_deformationContraction_le`), and
the `\eqref{est:muboot}` / `\eqref{boot:non4}` smallness hypotheses on a finite characteristic
strip $R = [0, T] \times [U_1, U_0]$, we establish the Grönwall-ready supremum-energy absorption
inequality and close the smallness absorption step.

## Main declarations

- `Papers.arxiv_2312_17408.dynEnergy_near_infinity_absorption_step`: Grönwall-ready supremum
  energy absorption bound on $[0, T] \times [U_1, U_0]$.
- `Papers.arxiv_2312_17408.dynEnergy_bootstrap_closure_bound`: closed energy bound
  $\sup_{t \in [0, T]} E(t) \le 8(1 + 2 C_\mu) E(0) + 2\,\mathrm{Flux}(U_1)$ under the
  smallness hypothesis on $\varepsilon^2 T$.

## Source correspondence

- Subsection 6.3 (`supersonic.tex`, lines 740–755, `\eqref{eq:enestPsi1}`–`\eqref{est:muboot}`):
  `dynEnergy_near_infinity_absorption_step` (lines 740–754) and
  `dynEnergy_bootstrap_closure_bound` (lines 744, 754).

## Formalization Notes

- In `arXiv:2312.17408v2` (`supersonic.tex`, Subsection 6.3,
  lines 737 and 741–743), the paper prints $\check{X}$ where $X = \mu \check{X}$ is required in
  the energy density $Q_\mu(L\psi, X\psi)$ and wave-source multiplier
  $(1 + 2\mu)(L\Psi_i) + 2(X\Psi_i)$.
- In `supersonic.tex` line 737 (`\eqref{eq:enestPsi1}`), dropping the cross term
  $2\mu(L\Psi_i)(X\Psi_i)$ on the left-hand side requires reducing the diagonal weights from
  $\frac{1}{2}(1 + 2\mu)\mu(L\Psi_i)^2 + 2(X\Psi_i)^2$ to
  $\frac{1}{2}\mu(L\Psi_i)^2 + (X\Psi_i)^2$ (repaired via `nullEnergyDensity_lower_bound`).
- In `supersonic.tex` lines 740–741, `\eqref{boot:non4}` claims an $O(\varepsilon^2 |L\Psi|)$
  bound for $\mathbf{N}_2(\Psi_1, \Psi_2)$ that fails near a nonzero background $(0, K)$
  (see `README.md`, `## Formalization Notes`); accordingly,
  `dynEnergy_near_infinity_absorption_step` and
  `dynEnergy_bootstrap_closure_bound` take the wave-operator smallness bound `hN` explicitly.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2312_17408

open Filter MeasureTheory Set
open scoped Topology

section NearInfinityEnergyAbsorption

private lemma continuousOn_slice_partials {f : ℝ × ℝ → ℝ} {R : Set (ℝ × ℝ)}
    (hf : ∀ p ∈ R, ContDiffAt ℝ 1 f p) :
    ContinuousOn f R ∧ ContinuousOn (partialX f) R ∧ ContinuousOn (partialY f) R :=
  ⟨fun p hp ↦ (hf p hp).continuousAt.continuousWithinAt,
   fun p hp ↦ (continuousAt_partialX_one (hf p hp)).continuousWithinAt,
   fun p hp ↦ (continuousAt_partialY_one (hf p hp)).continuousWithinAt⟩

private lemma continuousOn_dynStripEnergy {μ Ψ₁ Ψ₂ : ℝ × ℝ → ℝ} {T U₁ U₀ : ℝ}
    (hU : U₁ ≤ U₀) (hμ : ∀ p ∈ Icc 0 T ×ˢ Icc U₁ U₀, ContDiffAt ℝ 1 μ p)
    (hΨ₁ : ∀ p ∈ Icc 0 T ×ˢ Icc U₁ U₀, ContDiffAt ℝ 2 Ψ₁ p)
    (hΨ₂ : ∀ p ∈ Icc 0 T ×ˢ Icc U₁ U₀, ContDiffAt ℝ 2 Ψ₂ p) :
    ContinuousOn (dynStripEnergy μ Ψ₁ Ψ₂ U₁ U₀) (Icc 0 T) := by
  let R : Set (ℝ × ℝ) := Icc 0 T ×ˢ Icc U₁ U₀
  let e : ℝ × ℝ → ℝ := fun q ↦
    (1 / 2) * μ q * dynL Ψ₁ q ^ 2 + dynX Ψ₁ q ^ 2 +
      ((1 / 2) * μ q * dynL Ψ₂ q ^ 2 + dynX Ψ₂ q ^ 2)
  have hμc := (continuousOn_slice_partials hμ).1
  have hL1c := (continuousOn_slice_partials fun p hp ↦ contDiffAt_partialX_two (hΨ₁ p hp)).1
  have hX1c := (continuousOn_slice_partials fun p hp ↦ contDiffAt_partialY_two (hΨ₁ p hp)).1
  have hL2c := (continuousOn_slice_partials fun p hp ↦ contDiffAt_partialX_two (hΨ₂ p hp)).1
  have hX2c := (continuousOn_slice_partials fun p hp ↦ contDiffAt_partialY_two (hΨ₂ p hp)).1
  have he_cont : ContinuousOn e R :=
    (((continuousOn_const.mul hμc).mul (hL1c.pow 2)).add (hX1c.pow 2)).add
      (((continuousOn_const.mul hμc).mul (hL2c.pow 2)).add (hX2c.pow 2))
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image he_cont.norm
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_iff_continuousAt.mpr fun t₀ ↦
    intervalIntegral.continuousAt_of_dominated_interval
      (F := fun (t : Icc 0 T) u ↦ e (t.1, u)) (bound := fun _ ↦ M) (a := U₁) (b := U₀)
      (Filter.Eventually.of_forall fun t ↦ by
        rw [uIoc_of_le hU]
        exact
          (rect_intervalIntegrable_snd hU he_cont t.2).1.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t ↦ ae_of_all volume fun u hu ↦
        hM ⟨(t.1, u), ⟨t.2, Ioc_subset_Icc_self (uIoc_of_le hU ▸ hu)⟩, rfl⟩)
      intervalIntegrable_const
      (ae_of_all volume fun u hu ↦ (continuousOn_iff_continuous_domRestrict.mp
        (he_cont.comp (continuousOn_id.prodMk continuousOn_const)
          fun t ht ↦ ⟨ht, Ioc_subset_Icc_self (uIoc_of_le hU ▸ hu)⟩)).continuousAt)

private lemma continuousOn_dynWaveOp {μ ψ : ℝ × ℝ → ℝ} {R : Set (ℝ × ℝ)}
    (hμne : ∀ p ∈ R, μ p ≠ 0) (hμ : ∀ p ∈ R, ContDiffAt ℝ 1 μ p)
    (hψ : ∀ p ∈ R, ContDiffAt ℝ 2 ψ p) : ContinuousOn (dynWaveOp μ ψ) R := by
  obtain ⟨hμc, hμxc, _⟩ := continuousOn_slice_partials hμ
  obtain ⟨hψxc, hψxxc, hψxyc⟩ :=
    continuousOn_slice_partials fun p hp ↦ contDiffAt_partialX_two (hψ p hp)
  have hcont : ContinuousOn
      (fun p ↦ -(1 / μ p) * (partialX μ p * partialX ψ p + μ p * partialX (partialX ψ) p +
        partialY (partialX ψ) p + partialY (partialX ψ) p)) R :=
    ((continuousOn_const (c := (1 : ℝ))).div hμc hμne).neg.mul
      ((((hμxc.mul hψxc).add (hμc.mul hψxxc)).add hψxyc).add hψxyc)
  refine hcont.congr fun p hp ↦ ?_
  have hdμx := hasDerivAt_partialX_of_differentiableAt ((hμ p hp).differentiableAt one_ne_zero)
  have hsum : HasDerivAt (fun x ↦ μ (x, p.2) * partialX ψ (x, p.2) + partialY ψ (x, p.2))
      (partialX μ p * partialX ψ p + μ p * partialXX ψ p + partialXY ψ p) p.1 :=
    (hdμx.mul (hasDerivAt_partialX_x (hψ p hp))).add (hasDerivAt_partialY_x (hψ p hp))
  dsimp only
  rw [dynWaveOp_def, partialX_def (fun q ↦ μ q * partialX ψ q + partialY ψ q), hsum.deriv,
    partialXX_def, partialXY_def, partialYX_eq_partialXY (hψ p hp)]

private lemma nullEnergyDensity_le_mul_coercive {μ Cμ : ℝ} (hμ0 : 0 ≤ μ) (hμC : μ ≤ Cμ)
    (Lψ Xψ : ℝ) :
    nullEnergyDensity μ Lψ Xψ ≤ 4 * (1 + 2 * Cμ) * ((1 / 2) * μ * Lψ ^ 2 + Xψ ^ 2) := by
  have hu := nullEnergyDensity_upper_bound hμ0 Lψ Xψ
  have hm : (1 + 2 * μ) * (μ * Lψ ^ 2) ≤ (1 + 2 * Cμ) * (μ * Lψ ^ 2) := by gcongr
  have h1C : (1 : ℝ) ≤ 1 + 2 * Cμ := by linarith
  have hX : 4 * Xψ ^ 2 ≤ 4 * (1 + 2 * Cμ) * Xψ ^ 2 := by
    calc 4 * Xψ ^ 2 = 4 * 1 * Xψ ^ 2 := by ring
      _ ≤ 4 * (1 + 2 * Cμ) * Xψ ^ 2 := by gcongr
  linarith

private lemma dynDeformation_sum_le {μ Lμ XCheckμ L1 L2 X1 X2 cμ C₁ ε : ℝ}
    (hcμ : 0 < cμ) (hμ : cμ ≤ μ) (hC₁ : 0 ≤ C₁)
    (hμd : |Lμ| + |μ| * |XCheckμ| ≤ C₁ * ε ^ 2) :
    |deformationContraction μ Lμ XCheckμ L1| + |deformationContraction μ Lμ XCheckμ L2| ≤
      (2 * C₁ / cμ) * ε ^ 2 *
        ((1 / 2) * μ * L1 ^ 2 + X1 ^ 2 + ((1 / 2) * μ * L2 ^ 2 + X2 ^ 2)) := by
  set e := (1 / 2) * μ * L1 ^ 2 + X1 ^ 2 + ((1 / 2) * μ * L2 ^ 2 + X2 ^ 2)
  have hL_le : L1 ^ 2 + L2 ^ 2 ≤ (2 / cμ) * e := by
    have hm1 : cμ * L1 ^ 2 ≤ μ * L1 ^ 2 := mul_le_mul_of_nonneg_right hμ (sq_nonneg _)
    have hm2 : cμ * L2 ^ 2 ≤ μ * L2 ^ 2 := mul_le_mul_of_nonneg_right hμ (sq_nonneg _)
    have h1 : cμ * (L1 ^ 2 + L2 ^ 2) ≤ 2 * e := by
      dsimp only [e]; linarith [sq_nonneg X1, sq_nonneg X2]
    rw [show (2 / cμ) * e = (2 * e) / cμ by ring, le_div_iff₀ hcμ]; linarith
  have hd1 := abs_deformationContraction_le μ Lμ XCheckμ L1
  have hd2 := abs_deformationContraction_le μ Lμ XCheckμ L2
  have hm := mul_le_mul hμd hL_le (by positivity) (mul_nonneg hC₁ (sq_nonneg ε))
  have hm' : C₁ * ε ^ 2 * (2 / cμ * e) = 2 * C₁ / cμ * ε ^ 2 * e := by ring
  linarith

private lemma dynWaveSource_sum_le {μ Cμ C₂ ε N1 N2 L1 L2 X1 X2 : ℝ}
    (hμ0 : 0 ≤ μ) (hμC : μ ≤ Cμ) (hC₂ : 0 ≤ C₂)
    (hN : |N1| + |N2| ≤ C₂ * ε ^ 2 * (|L1| + |L2|)) :
    |-μ * N1 * ((1 + 2 * μ) * L1 + 2 * X1)| + |-μ * N2 * ((1 + 2 * μ) * L2 + 2 * X2)| ≤
      (6 + 12 * Cμ) * C₂ * ε ^ 2 *
        ((1 / 2) * μ * L1 ^ 2 + X1 ^ 2 + ((1 / 2) * μ * L2 ^ 2 + X2 ^ 2)) := by
  have hCμ : 0 ≤ Cμ := hμ0.trans hμC
  set e := (1 / 2) * μ * L1 ^ 2 + X1 ^ 2 + ((1 / 2) * μ * L2 ^ 2 + X2 ^ 2)
  set SL := |L1| + |L2|; set SX := |X1| + |X2|
  have h_one : ∀ N L X : ℝ, |L| ≤ SL → |X| ≤ SX →
      |-μ * N * ((1 + 2 * μ) * L + 2 * X)| ≤ |N| * (μ * (1 + 2 * Cμ) * SL + 2 * μ * SX) := by
    intro N L X hL hX
    have h12 : 0 ≤ 1 + 2 * μ := by linarith
    rw [show |-μ * N * ((1 + 2 * μ) * L + 2 * X)| = |N| * (μ * |(1 + 2 * μ) * L + 2 * X|) by
      rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hμ0]; ring]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    calc μ * |(1 + 2 * μ) * L + 2 * X|
        ≤ μ * (|(1 + 2 * μ) * L| + |2 * X|) := mul_le_mul_of_nonneg_left (abs_add_le _ _) hμ0
      _ = μ * ((1 + 2 * μ) * |L| + 2 * |X|) := by
          rw [abs_mul, abs_of_nonneg h12, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ μ * ((1 + 2 * Cμ) * SL + 2 * SX) := by gcongr
      _ = μ * (1 + 2 * Cμ) * SL + 2 * μ * SX := by ring
  have hw1 := h_one N1 L1 X1 (le_add_of_nonneg_right (abs_nonneg _))
    (le_add_of_nonneg_right (abs_nonneg _))
  have hw2 := h_one N2 L2 X2 (le_add_of_nonneg_left (abs_nonneg _))
    (le_add_of_nonneg_left (abs_nonneg _))
  have hSL_sq : SL ^ 2 ≤ 2 * (L1 ^ 2 + L2 ^ 2) := by
    rw [← sq_abs L1, ← sq_abs L2]; linarith [sq_nonneg (|L1| - |L2|)]
  have hSX_sq : SX ^ 2 ≤ 2 * (X1 ^ 2 + X2 ^ 2) := by
    rw [← sq_abs X1, ← sq_abs X2]; linarith [sq_nonneg (|X1| - |X2|)]
  have hcs : 2 * μ * SL * SX ≤ μ ^ 2 * SL ^ 2 + SX ^ 2 := by linarith [sq_nonneg (μ * SL - SX)]
  have hμsq : μ ^ 2 * SL ^ 2 ≤ Cμ * μ * SL ^ 2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hμC hμ0) (sq_nonneg SL)
  have hLX : μ * (L1 ^ 2 + L2 ^ 2) ≤ 2 * e := by
    dsimp only [e]; linarith [sq_nonneg X1, sq_nonneg X2]
  have hXX : X1 ^ 2 + X2 ^ 2 ≤ e := by
    have hm1 : 0 ≤ (1 / 2) * μ * L1 ^ 2 := by positivity
    have hm2 : 0 ≤ (1 / 2) * μ * L2 ^ 2 := by positivity
    dsimp only [e]; linarith
  have hquad : μ * (1 + 2 * Cμ) * SL ^ 2 + 2 * μ * SL * SX ≤ (6 + 12 * Cμ) * e := by
    calc μ * (1 + 2 * Cμ) * SL ^ 2 + 2 * μ * SL * SX
        ≤ μ * (1 + 2 * Cμ) * SL ^ 2 + (Cμ * μ * SL ^ 2 + SX ^ 2) := by linarith
      _ = (1 + 3 * Cμ) * (μ * SL ^ 2) + SX ^ 2 := by ring
      _ ≤ (1 + 3 * Cμ) * (μ * (2 * (L1 ^ 2 + L2 ^ 2))) + 2 * (X1 ^ 2 + X2 ^ 2) := by gcongr
      _ = 2 * (1 + 3 * Cμ) * (μ * (L1 ^ 2 + L2 ^ 2)) + 2 * (X1 ^ 2 + X2 ^ 2) := by ring
      _ ≤ 2 * (1 + 3 * Cμ) * (2 * e) + 2 * e := by gcongr
      _ = (6 + 12 * Cμ) * e := by ring
  calc |-μ * N1 * ((1 + 2 * μ) * L1 + 2 * X1)| + |-μ * N2 * ((1 + 2 * μ) * L2 + 2 * X2)|
      ≤ (|N1| + |N2|) * (μ * (1 + 2 * Cμ) * SL + 2 * μ * SX) := by linarith
    _ ≤ (C₂ * ε ^ 2 * SL) * (μ * (1 + 2 * Cμ) * SL + 2 * μ * SX) :=
        mul_le_mul_of_nonneg_right hN (by positivity)
    _ = C₂ * ε ^ 2 * (μ * (1 + 2 * Cμ) * SL ^ 2 + 2 * μ * SL * SX) := by ring
    _ ≤ C₂ * ε ^ 2 * ((6 + 12 * Cμ) * e) :=
        mul_le_mul_of_nonneg_left hquad (mul_nonneg hC₂ (sq_nonneg ε))
    _ = (6 + 12 * Cμ) * C₂ * ε ^ 2 * e := by ring

/-- **Section 6.3 Gronwall-ready energy absorption inequality on a finite characteristic strip**
(`supersonic.tex` lines 740–755): combining `dynEnergy_rectangle_identity`,
`nullEnergyDensity_lower_bound`, `nullEnergyDensity_upper_bound`, `abs_deformationContraction_le`,
and the `\eqref{est:muboot}` / `\eqref{boot:non4}` smallness assumptions on
$R = [0, T] \times [U_1, U_0]$, the supremum energy $E_{\sup} = \sup_{t \in [0, T]} E(t)$
satisfies
$$\sup_{t \in [0, T]} E(t) \le 4(1 + 2 C_\mu) E(0) + \mathrm{Flux}(U_1) +
\left(\frac{2 C_1}{c_\mu} + (6 + 12 C_\mu) C_2\right) \varepsilon^2 T
\sup_{t \in [0, T]} E(t).$$ -/
theorem dynEnergy_near_infinity_absorption_step
    {μ Ψ₁ Ψ₂ : ℝ × ℝ → ℝ} {T U₁ U₀ cμ Cμ C₁ C₂ ε : ℝ}
    (hT : 0 ≤ T) (hU : U₁ ≤ U₀)
    (hcμ : 0 < cμ) (hμ_bounds : ∀ p ∈ Icc 0 T ×ˢ Icc U₁ U₀, cμ ≤ μ p ∧ μ p ≤ Cμ)
    (hμ : ∀ p ∈ Icc 0 T ×ˢ Icc U₁ U₀, ContDiffAt ℝ 1 μ p)
    (hΨ₁ : ∀ p ∈ Icc 0 T ×ˢ Icc U₁ U₀, ContDiffAt ℝ 2 Ψ₁ p)
    (hΨ₂ : ∀ p ∈ Icc 0 T ×ˢ Icc U₁ U₀, ContDiffAt ℝ 2 Ψ₂ p)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hμ_deriv : ∀ p ∈ Icc 0 T ×ˢ Icc U₁ U₀, |dynL μ p| + |μ p| * |dynX μ p / μ p| ≤ C₁ * ε ^ 2)
    (hN : ∀ p ∈ Icc 0 T ×ˢ Icc U₁ U₀,
      |dynWaveOp μ Ψ₁ p| + |dynWaveOp μ Ψ₂ p| ≤ C₂ * ε ^ 2 * (|dynL Ψ₁ p| + |dynL Ψ₂ p|)) :
    sSup ((dynStripEnergy μ Ψ₁ Ψ₂ U₁ U₀) '' Icc 0 T) ≤
      4 * (1 + 2 * Cμ) * dynStripEnergy μ Ψ₁ Ψ₂ U₁ U₀ 0 + dynNullFlux μ Ψ₁ Ψ₂ T U₁ +
        (2 * C₁ / cμ + (6 + 12 * Cμ) * C₂) * ε ^ 2 * T *
          sSup ((dynStripEnergy μ Ψ₁ Ψ₂ U₁ U₀) '' Icc 0 T) := by
  let R : Set (ℝ × ℝ) := Icc 0 T ×ˢ Icc U₁ U₀
  let E : ℝ → ℝ := dynStripEnergy μ Ψ₁ Ψ₂ U₁ U₀
  let S_E : ℝ := sSup (E '' Icc 0 T)
  let C_bulk : ℝ := 2 * C₁ / cμ + (6 + 12 * Cμ) * C₂
  have hE_cont : ContinuousOn E (Icc 0 T) := continuousOn_dynStripEnergy hU hμ hΨ₁ hΨ₂
  have hE_bdd : BddAbove (E '' Icc 0 T) := (isCompact_Icc.image_of_continuousOn hE_cont).bddAbove
  have hCμ_nonneg : 0 ≤ Cμ :=
    (hcμ.trans_le (hμ_bounds (0, U₁) ⟨left_mem_Icc.mpr hT, left_mem_Icc.mpr hU⟩).1).le.trans
      (hμ_bounds (0, U₁) ⟨left_mem_Icc.mpr hT, left_mem_Icc.mpr hU⟩).2
  have hCbulk_nonneg : 0 ≤ C_bulk := by positivity
  have hμne : ∀ p ∈ R, μ p ≠ 0 := fun p hp ↦ (hcμ.trans_le (hμ_bounds p hp).1).ne'
  obtain ⟨hμc, hLμc, hXμc⟩ := continuousOn_slice_partials hμ
  obtain ⟨hL1c, _, _⟩ := continuousOn_slice_partials fun p hp ↦ contDiffAt_partialX_two (hΨ₁ p hp)
  obtain ⟨hX1c, _, _⟩ := continuousOn_slice_partials fun p hp ↦ contDiffAt_partialY_two (hΨ₁ p hp)
  obtain ⟨hL2c, _, _⟩ := continuousOn_slice_partials fun p hp ↦ contDiffAt_partialX_two (hΨ₂ p hp)
  obtain ⟨hX2c, _, _⟩ := continuousOn_slice_partials fun p hp ↦ contDiffAt_partialY_two (hΨ₂ p hp)
  let e : ℝ × ℝ → ℝ := fun q ↦
    (1 / 2) * μ q * dynL Ψ₁ q ^ 2 + dynX Ψ₁ q ^ 2 +
      ((1 / 2) * μ q * dynL Ψ₂ q ^ 2 + dynX Ψ₂ q ^ 2)
  let Q : (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ := fun ψ q ↦ nullEnergyDensity (μ q) (dynL ψ q) (dynX ψ q)
  let B : (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ := fun ψ q ↦
    -μ q * dynWaveOp μ ψ q * ((1 + 2 * μ q) * dynL ψ q + 2 * dynX ψ q) +
      deformationContraction (μ q) (dynL μ q) (dynX μ q / μ q) (dynL ψ q)
  have he_cont : ContinuousOn e R :=
    (((continuousOn_const.mul hμc).mul (hL1c.pow 2)).add (hX1c.pow 2)).add
      (((continuousOn_const.mul hμc).mul (hL2c.pow 2)).add (hX2c.pow 2))
  have hQ_cont : ∀ {ψ}, ContinuousOn (dynL ψ) R → ContinuousOn (dynX ψ) R →
      ContinuousOn (Q ψ) R := fun hLc hXc ↦
    ((((continuousOn_const.mul (continuousOn_const.add (continuousOn_const.mul hμc))).mul hμc).mul
      (hLc.pow 2)).add (((continuousOn_const.mul hμc).mul hLc).mul hXc)).add
      (continuousOn_const.mul (hXc.pow 2))
  have hB_cont : ∀ {ψ}, (∀ p ∈ R, ContDiffAt ℝ 2 ψ p) →
      ContinuousOn (dynL ψ) R → ContinuousOn (dynX ψ) R → ContinuousOn (B ψ) R :=
    fun hψ hLc hXc ↦
      ((hμc.neg.mul (continuousOn_dynWaveOp hμne hμ hψ)).mul
        (((continuousOn_const.add (continuousOn_const.mul hμc)).mul hLc).add
          (continuousOn_const.mul hXc))).add
        ((hLc.pow 2).mul ((continuousOn_const.mul hLμc).add (hμc.mul (hXμc.div hμc hμne))))
  have hS_E_nonneg : 0 ≤ S_E := by
    have hE0 : 0 ≤ E 0 := intervalIntegral.integral_nonneg hU fun u hu ↦ by
      have hlo := (hcμ.trans_le (hμ_bounds (0, u) ⟨left_mem_Icc.mpr hT, hu⟩).1).le; positivity
    exact hE0.trans (le_csSup hE_bdd ⟨0, left_mem_Icc.mpr hT, rfl⟩)
  refine csSup_le ⟨E 0, 0, left_mem_Icc.mpr hT, rfl⟩ ?_
  rintro _ ⟨τ, hτ, rfl⟩
  have hsub : Icc 0 τ ×ˢ Icc U₁ U₀ ⊆ R := Set.prod_mono (Icc_subset_Icc_right hτ.2) Subset.rfl
  have hid1 := dynEnergy_rectangle_identity hτ.1 hU (fun p hp ↦ hμne p (hsub hp))
    (fun p hp ↦ hμ p (hsub hp)) (fun p hp ↦ hΨ₁ p (hsub hp))
  have hid2 := dynEnergy_rectangle_identity hτ.1 hU (fun p hp ↦ hμne p (hsub hp))
    (fun p hp ↦ hμ p (hsub hp)) (fun p hp ↦ hΨ₂ p (hsub hp))
  have hEτ_le : E τ ≤ (∫ u in U₁..U₀, Q Ψ₁ (τ, u)) + ∫ u in U₁..U₀, Q Ψ₂ (τ, u) := by
    rw [← intervalIntegral.integral_add (rect_intervalIntegrable_snd hU (hQ_cont hL1c hX1c) hτ)
      (rect_intervalIntegrable_snd hU (hQ_cont hL2c hX2c) hτ)]
    exact intervalIntegral.integral_mono_on hU (rect_intervalIntegrable_snd hU he_cont hτ)
      ((rect_intervalIntegrable_snd hU (hQ_cont hL1c hX1c) hτ).add
        (rect_intervalIntegrable_snd hU (hQ_cont hL2c hX2c) hτ)) fun u _ ↦
      add_le_add (nullEnergyDensity_lower_bound _ _ _) (nullEnergyDensity_lower_bound _ _ _)
  have hU0_nonneg : 0 ≤ (∫ t in (0 : ℝ)..τ, (1 + μ (t, U₀)) * dynL Ψ₁ (t, U₀) ^ 2) +
      ∫ t in (0 : ℝ)..τ, (1 + μ (t, U₀)) * dynL Ψ₂ (t, U₀) ^ 2 :=
    add_nonneg (intervalIntegral.integral_nonneg hτ.1 fun t ht ↦ mul_nonneg (by
        linarith [(hμ_bounds (t, U₀) ⟨Icc_subset_Icc_right hτ.2 ht, right_mem_Icc.mpr hU⟩).1])
        (sq_nonneg _))
      (intervalIntegral.integral_nonneg hτ.1 fun t ht ↦ mul_nonneg (by
        linarith [(hμ_bounds (t, U₀) ⟨Icc_subset_Icc_right hτ.2 ht, right_mem_Icc.mpr hU⟩).1])
        (sq_nonneg _))
  have h0_le : (∫ u in U₁..U₀, Q Ψ₁ (0, u)) + ∫ u in U₁..U₀, Q Ψ₂ (0, u) ≤
      4 * (1 + 2 * Cμ) * E 0 := by
    have h0mem := left_mem_Icc.mpr hT
    rw [← intervalIntegral.integral_add (rect_intervalIntegrable_snd hU (hQ_cont hL1c hX1c) h0mem)
      (rect_intervalIntegrable_snd hU (hQ_cont hL2c hX2c) h0mem)]
    change (∫ u in U₁..U₀, Q Ψ₁ (0, u) + Q Ψ₂ (0, u)) ≤ 4 * (1 + 2 * Cμ) * ∫ u in U₁..U₀, e (0, u)
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hU
      ((rect_intervalIntegrable_snd hU (hQ_cont hL1c hX1c) h0mem).add
        (rect_intervalIntegrable_snd hU (hQ_cont hL2c hX2c) h0mem))
      ((rect_intervalIntegrable_snd hU he_cont h0mem).const_mul _) fun u hu ↦ ?_
    obtain ⟨hlo, hhi⟩ := hμ_bounds (0, u) ⟨h0mem, hu⟩
    have hμ0 : 0 ≤ μ (0, u) := (hcμ.trans_le hlo).le
    have hu1 := nullEnergyDensity_le_mul_coercive hμ0 hhi (dynL Ψ₁ (0, u)) (dynX Ψ₁ (0, u))
    have hu2 := nullEnergyDensity_le_mul_coercive hμ0 hhi (dynL Ψ₂ (0, u)) (dynX Ψ₂ (0, u))
    dsimp only [Q, e]; linarith
  have hflux_le : (∫ t in (0 : ℝ)..τ, (1 + μ (t, U₁)) * dynL Ψ₁ (t, U₁) ^ 2) +
      (∫ t in (0 : ℝ)..τ, (1 + μ (t, U₁)) * dynL Ψ₂ (t, U₁) ^ 2) ≤
      dynNullFlux μ Ψ₁ Ψ₂ T U₁ := by
    have hU1 := left_mem_Icc.mpr hU
    have hF1 : IntervalIntegrable (fun t ↦ (1 + μ (t, U₁)) * dynL Ψ₁ (t, U₁) ^ 2) volume 0 τ :=
      (rect_intervalIntegrable_fst hT
        (((continuousOn_const (c := (1 : ℝ))).add hμc).mul (hL1c.pow 2))
        hU1).mono_set (uIcc_of_le hτ.1 ▸ uIcc_of_le hT ▸ Icc_subset_Icc_right hτ.2)
    have hF2 : IntervalIntegrable (fun t ↦ (1 + μ (t, U₁)) * dynL Ψ₂ (t, U₁) ^ 2) volume 0 τ :=
      (rect_intervalIntegrable_fst hT
        (((continuousOn_const (c := (1 : ℝ))).add hμc).mul (hL2c.pow 2))
        hU1).mono_set (uIcc_of_le hτ.1 ▸ uIcc_of_le hT ▸ Icc_subset_Icc_right hτ.2)
    have hadd : (∫ t in (0 : ℝ)..τ, (1 + μ (t, U₁)) * dynL Ψ₁ (t, U₁) ^ 2) +
        (∫ t in (0 : ℝ)..τ, (1 + μ (t, U₁)) * dynL Ψ₂ (t, U₁) ^ 2) =
        ∫ t in (0 : ℝ)..τ, (1 + μ (t, U₁)) * (dynL Ψ₁ (t, U₁) ^ 2 + dynL Ψ₂ (t, U₁) ^ 2) := by
      rw [← intervalIntegral.integral_add hF1 hF2]
      exact intervalIntegral.integral_congr fun t _ ↦ by ring
    rw [hadd, dynNullFlux_def]
    refine intervalIntegral.integral_mono_interval le_rfl hτ.1 hτ.2 ?_
      (rect_intervalIntegrable_fst hT
        (((continuousOn_const (c := (1 : ℝ))).add hμc).mul ((hL1c.pow 2).add (hL2c.pow 2))) hU1)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hlo := (hcμ.trans_le (hμ_bounds (t, U₁) ⟨Ioc_subset_Icc_self ht, hU1⟩).1).le
    positivity
  have hB1c := hB_cont hΨ₁ hL1c hX1c; have hB2c := hB_cont hΨ₂ hL2c hX2c
  have hB1_R := rect_integrableOn_prod hτ.1 hU (hB1c.mono hsub)
  have hB2_R := rect_integrableOn_prod hτ.1 hU (hB2c.mono hsub)
  have he_R := rect_integrableOn_prod hτ.1 hU (he_cont.mono hsub)
  have hbulk_le :
      (∫ u in U₁..U₀, ∫ t in (0 : ℝ)..τ, B Ψ₁ (t, u)) +
        (∫ u in U₁..U₀, ∫ t in (0 : ℝ)..τ, B Ψ₂ (t, u)) ≤ C_bulk * ε ^ 2 * T * S_E := by
    have h2 : (∫ u in U₁..U₀, (∫ t in (0 : ℝ)..τ, B Ψ₁ (t, u)) + ∫ t in (0 : ℝ)..τ, B Ψ₂ (t, u)) ≤
        ∫ u in U₁..U₀, C_bulk * ε ^ 2 * ∫ t in (0 : ℝ)..τ, e (t, u) := by
      refine intervalIntegral.integral_mono_on hU
        ((rect_intervalIntegrable_outer hτ.1 hU hB1_R).add
          (rect_intervalIntegrable_outer hτ.1 hU hB2_R))
        ((rect_intervalIntegrable_outer hτ.1 hU he_R).const_mul _) fun u hu ↦ ?_
      rw [← intervalIntegral.integral_add (rect_intervalIntegrable_fst hτ.1 (hB1c.mono hsub) hu)
        (rect_intervalIntegrable_fst hτ.1 (hB2c.mono hsub) hu),
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hτ.1
        ((rect_intervalIntegrable_fst hτ.1 (hB1c.mono hsub) hu).add
          (rect_intervalIntegrable_fst hτ.1 (hB2c.mono hsub) hu))
        ((rect_intervalIntegrable_fst hτ.1 (he_cont.mono hsub) hu).const_mul _) fun t ht ↦ ?_
      have hp : (t, u) ∈ R := ⟨Icc_subset_Icc_right hτ.2 ht, hu⟩
      obtain ⟨hlo, hhi⟩ := hμ_bounds (t, u) hp
      have hμ0 : 0 ≤ μ (t, u) := (hcμ.trans_le hlo).le
      have hd := dynDeformation_sum_le hcμ hlo hC₁ (hμ_deriv (t, u) hp)
        (X1 := dynX Ψ₁ (t, u)) (X2 := dynX Ψ₂ (t, u))
        (L1 := dynL Ψ₁ (t, u)) (L2 := dynL Ψ₂ (t, u))
      have hw := dynWaveSource_sum_le hμ0 hhi hC₂ (hN (t, u) hp)
        (X1 := dynX Ψ₁ (t, u)) (X2 := dynX Ψ₂ (t, u))
      have hab1 : B Ψ₁ (t, u) ≤ |-μ (t, u) * dynWaveOp μ Ψ₁ (t, u) *
          ((1 + 2 * μ (t, u)) * dynL Ψ₁ (t, u) + 2 * dynX Ψ₁ (t, u))| +
          |deformationContraction (μ (t, u)) (dynL μ (t, u)) (dynX μ (t, u) / μ (t, u))
            (dynL Ψ₁ (t, u))| := add_le_add (le_abs_self _) (le_abs_self _)
      have hab2 : B Ψ₂ (t, u) ≤ |-μ (t, u) * dynWaveOp μ Ψ₂ (t, u) *
          ((1 + 2 * μ (t, u)) * dynL Ψ₂ (t, u) + 2 * dynX Ψ₂ (t, u))| +
          |deformationContraction (μ (t, u)) (dynL μ (t, u)) (dynX μ (t, u) / μ (t, u))
            (dynL Ψ₂ (t, u))| := add_le_add (le_abs_self _) (le_abs_self _)
      calc B Ψ₁ (t, u) + B Ψ₂ (t, u)
          ≤ (6 + 12 * Cμ) * C₂ * ε ^ 2 * e (t, u) + (2 * C₁ / cμ) * ε ^ 2 * e (t, u) := by
            dsimp only [B] at hab1 hab2; dsimp only [e]; linarith
        _ = C_bulk * ε ^ 2 * e (t, u) := by dsimp only [C_bulk]; ring
    have h4 : ∫ t in (0 : ℝ)..τ, E t ≤ T * S_E := by
      have hτ_le : ∫ t in (0 : ℝ)..τ, E t ≤ τ * S_E := by
        have hEτ : IntervalIntegrable E volume 0 τ := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hτ.1]
          exact ((hE_cont.mono (Icc_subset_Icc_right hτ.2)).integrableOn_Icc).mono_set
            Ioc_subset_Icc_self
        have hInt := intervalIntegral.integral_mono_on hτ.1 hEτ intervalIntegrable_const
          fun t ht ↦ le_csSup hE_bdd ⟨t, Icc_subset_Icc_right hτ.2 ht, rfl⟩
        simpa [sub_zero, smul_eq_mul] using hInt
      exact hτ_le.trans (mul_le_mul_of_nonneg_right hτ.2 hS_E_nonneg)
    calc (∫ u in U₁..U₀, ∫ t in (0 : ℝ)..τ, B Ψ₁ (t, u)) +
          (∫ u in U₁..U₀, ∫ t in (0 : ℝ)..τ, B Ψ₂ (t, u))
        = ∫ u in U₁..U₀, (∫ t in (0 : ℝ)..τ, B Ψ₁ (t, u)) + ∫ t in (0 : ℝ)..τ, B Ψ₂ (t, u) :=
          (intervalIntegral.integral_add (rect_intervalIntegrable_outer hτ.1 hU hB1_R)
            (rect_intervalIntegrable_outer hτ.1 hU hB2_R)).symm
      _ ≤ ∫ u in U₁..U₀, C_bulk * ε ^ 2 * ∫ t in (0 : ℝ)..τ, e (t, u) := h2
      _ = C_bulk * ε ^ 2 * ∫ t in (0 : ℝ)..τ, E t := by
          rw [intervalIntegral.integral_const_mul,
            ← MeasureTheory.intervalIntegral_intervalIntegral_swap (F := fun t u ↦ e (t, u)) he_R]
          rfl
      _ ≤ C_bulk * ε ^ 2 * (T * S_E) :=
          mul_le_mul_of_nonneg_left h4 (mul_nonneg hCbulk_nonneg (sq_nonneg ε))
      _ = C_bulk * ε ^ 2 * T * S_E := by ring
  linarith

/-- **Section 6.3 bootstrap energy closure bound** (`supersonic.tex` lines 740–755): under the
hypotheses of `dynEnergy_near_infinity_absorption_step`, whenever $\varepsilon^2 T$ satisfies the
smallness condition
$$\left(\frac{2 C_1}{c_\mu} + (6 + 12 C_\mu) C_2\right) \varepsilon^2 T \le \frac{1}{2},$$
absorbing the bulk integral into the left-hand side yields
$$\sup_{t \in [0, T]} E(t) \le 8(1 + 2 C_\mu) E(0) + 2\,\mathrm{Flux}(U_1).$$ -/
theorem dynEnergy_bootstrap_closure_bound
    {μ Ψ₁ Ψ₂ : ℝ × ℝ → ℝ} {T U₁ U₀ cμ Cμ C₁ C₂ ε : ℝ}
    (hT : 0 ≤ T) (hU : U₁ ≤ U₀)
    (hcμ : 0 < cμ) (hμ_bounds : ∀ p ∈ Icc 0 T ×ˢ Icc U₁ U₀, cμ ≤ μ p ∧ μ p ≤ Cμ)
    (hμ : ∀ p ∈ Icc 0 T ×ˢ Icc U₁ U₀, ContDiffAt ℝ 1 μ p)
    (hΨ₁ : ∀ p ∈ Icc 0 T ×ˢ Icc U₁ U₀, ContDiffAt ℝ 2 Ψ₁ p)
    (hΨ₂ : ∀ p ∈ Icc 0 T ×ˢ Icc U₁ U₀, ContDiffAt ℝ 2 Ψ₂ p)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hμ_deriv : ∀ p ∈ Icc 0 T ×ˢ Icc U₁ U₀, |dynL μ p| + |μ p| * |dynX μ p / μ p| ≤ C₁ * ε ^ 2)
    (hN : ∀ p ∈ Icc 0 T ×ˢ Icc U₁ U₀,
      |dynWaveOp μ Ψ₁ p| + |dynWaveOp μ Ψ₂ p| ≤ C₂ * ε ^ 2 * (|dynL Ψ₁ p| + |dynL Ψ₂ p|))
    (hsmall : (2 * C₁ / cμ + (6 + 12 * Cμ) * C₂) * ε ^ 2 * T ≤ 1 / 2) :
    sSup ((dynStripEnergy μ Ψ₁ Ψ₂ U₁ U₀) '' Icc 0 T) ≤
      2 * (4 * (1 + 2 * Cμ)) * dynStripEnergy μ Ψ₁ Ψ₂ U₁ U₀ 0 +
        2 * dynNullFlux μ Ψ₁ Ψ₂ T U₁ := by
  have habs := dynEnergy_near_infinity_absorption_step hT hU hcμ hμ_bounds hμ hΨ₁ hΨ₂
    hC₁ hC₂ hμ_deriv hN
  have hE_bdd : BddAbove ((dynStripEnergy μ Ψ₁ Ψ₂ U₁ U₀) '' Icc 0 T) :=
    (isCompact_Icc.image_of_continuousOn (continuousOn_dynStripEnergy hU hμ hΨ₁ hΨ₂)).bddAbove
  have hE0_nonneg : 0 ≤ dynStripEnergy μ Ψ₁ Ψ₂ U₁ U₀ 0 := by
    refine intervalIntegral.integral_nonneg hU fun u hu ↦ ?_
    have hlo := (hcμ.trans_le (hμ_bounds (0, u) ⟨left_mem_Icc.mpr hT, hu⟩).1).le; positivity
  have hS_nonneg : 0 ≤ sSup ((dynStripEnergy μ Ψ₁ Ψ₂ U₁ U₀) '' Icc 0 T) :=
    hE0_nonneg.trans (le_csSup hE_bdd ⟨0, left_mem_Icc.mpr hT, rfl⟩)
  simpa only [mul_assoc] using energy_absorption_closure hS_nonneg habs hsmall

end NearInfinityEnergyAbsorption

end Papers.arxiv_2312_17408

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dionysis Kalogerias, Spyridon Pougkakiotis,
   "Strong Duality Relations in Nonconvex Risk-Constrained Learning", arXiv:2312.01110 (v1),
   https://arxiv.org/abs/2312.01110. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.Convex.FenchelMoreau
public import TauCeti.MeasureTheory.Function.L1Space.Dual

import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Topology.Baire.Lemmas

/-!
# Convex Lower-Semicontinuous Risk Measures and Dual Envelope Representation

This module formalizes the real-valued convex, lower-semicontinuous, positively homogeneous risk
measures $\rho : \mathcal{L}_1(\mathrm{P}, \mathbb{R}) \to \mathbb{R}$ from Sections II–III of
Dionysis Kalogerias and Spyridon Pougkakiotis, *"Strong Duality Relations in Nonconvex
Risk-Constrained Learning"* (`arXiv:2312.01110v1`, `article.tex:146, 206–214, 279, 349–371`),
together with the dual representation theorem deriving bounded $L^\infty(\mathrm{P})$ risk envelopes
from convexity, lower semicontinuity, and positive homogeneity:

1. **`ConvexLscPosHomRisk P`**: a finite-valued functional $\rho : \mathcal{L}_1(\mathrm{P},
   \mathbb{R}) \to \mathbb{R}$ that is convex, $L^1(\mathrm{P})$-lower-semicontinuous, and
   positively homogeneous, with properness ($\rho(0) = 0$), subadditivity, and concavity of
   $Z \mapsto -\rho(-Z)$.
2. **`RiskEnvelopeMeasure P`**: a dual uncertainty set representation
   $\rho(Z) = \sup_{\zeta \in \mathbb{A}} \int \zeta Z\,d\mathrm{P}$ over a nonempty uniformly
   bounded measurable subset $\mathbb{A} \subseteq \mathcal{L}_\infty(\mathrm{P}, \mathbb{R})$,
   together with $L^1$-Lipschitz continuity and $L^1(\mathrm{P})$-precompactness
   (`IsL1Precompact`).
3. **Dual Representation Theorem (`ConvexLscPosHomRisk.toRiskEnvelopeMeasure`)**:
   for every finite measure $\mathrm{P}$, Baire-category automatic continuity on the Banach space
   $\mathcal{L}_1(\mathrm{P}, \mathbb{R})$, Hahn–Banach affine separation
   (`TauCeti.exists_affine_le_of_lt`), and the isometric duality
   $\mathcal{L}_1(\mathrm{P})^* \cong \mathcal{L}_\infty(\mathrm{P})$
   (`MeasureTheory.Lp.dualOneEquiv`) yield a uniformly bounded measurable risk envelope
   $\mathbb{A} \subseteq \mathcal{L}_\infty(\mathrm{P}, \mathbb{R})$ representing $\rho$.

## Main declarations

- `Papers.arxiv_2312_01110.ConvexLscPosHomRisk`
- `Papers.arxiv_2312_01110.RiskEnvelopeMeasure`
- `Papers.arxiv_2312_01110.ConvexLscPosHomRisk.toRiskEnvelopeMeasure`
- `Papers.arxiv_2312_01110.ConvexLscPosHomRisk.HasL1PrecompactDualEnvelope`
- `Papers.arxiv_2312_01110.ConvexLscPosHomRisk.HasSingletonDualEnvelope`
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2312_01110

section ConvexLscPosHomRisks

/-- A real-valued convex, $L^1(\mathrm{P})$-lower-semicontinuous, positively homogeneous risk
measure $\rho : \mathcal{L}_1(\mathrm{P}, \mathbb{R}) \to \mathbb{R}$ (`article.tex:206–214,
279`). -/
@[ext]
structure ConvexLscPosHomRisk {α : Type*} [MeasurableSpace α] (P : Measure α) where
  /-- Functional evaluation on $L^1(\mathrm{P})$. -/
  toFun : Lp ℝ 1 P → ℝ
  /-- Global convexity on $L^1(\mathrm{P})$ (`article.tex:207, 279`). -/
  convex : ConvexOn ℝ Set.univ toFun
  /-- Lower semicontinuity in the $L^1(\mathrm{P})$ norm topology (`article.tex:208, 279`). -/
  lsc : LowerSemicontinuous toFun
  /-- Positive homogeneity: $\rho(c Z) = c \rho(Z)$ for all $c \ge 0$ (`article.tex:208, 279`). -/
  posHom : ∀ ⦃c : ℝ⦄, 0 ≤ c → ∀ Z : Lp ℝ 1 P, toFun (c • Z) = c * toFun Z

namespace ConvexLscPosHomRisk

variable {α : Type*} [MeasurableSpace α] {P : Measure α} (ρ : ConvexLscPosHomRisk P)

/-- Properness at zero: $\rho(0) = 0$. -/
@[simp]
theorem map_zero : ρ.toFun 0 = 0 := by
  have h := ρ.posHom le_rfl 0
  simpa using h

/-- Subadditivity on $L^1(\mathrm{P})$: $\rho(Z_1 + Z_2) \le \rho(Z_1) + \rho(Z_2)$. -/
theorem map_add_le (Z₁ Z₂ : Lp ℝ 1 P) :
    ρ.toFun (Z₁ + Z₂) ≤ ρ.toFun Z₁ + ρ.toFun Z₂ := by
  have hhalf : (1 / 2 : ℝ) • (Z₁ + Z₂) = (1 / 2 : ℝ) • Z₁ + (1 / 2 : ℝ) • Z₂ := by
    rw [smul_add]
  have hconv := ρ.convex.2 (mem_univ Z₁) (mem_univ Z₂)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hlhs : ρ.toFun ((1 / 2 : ℝ) • Z₁ + (1 / 2 : ℝ) • Z₂) = (1 / 2 : ℝ) * ρ.toFun (Z₁ + Z₂) := by
    rw [← hhalf, ρ.posHom (by norm_num)]
  simp only [smul_eq_mul] at hconv
  linarith

/-- Convex combination inequality on $L^1(\mathrm{P})$. -/
theorem map_convexComb_le (Z₁ Z₂ : Lp ℝ 1 P) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ρ.toFun (a • Z₁ + (1 - a) • Z₂) ≤ a * ρ.toFun Z₁ + (1 - a) * ρ.toFun Z₂ := by
  have hconv := ρ.convex.2 (mem_univ Z₁) (mem_univ Z₂) ha0 (sub_nonneg.mpr ha1) (by ring)
  simpa [smul_eq_mul] using hconv

/-- Evaluation of $\rho$ on a measurable integrable representative $Z : \alpha \to \mathbb{R}$,
returning $0$ outside $\mathcal{L}_1(\mathrm{P}, \mathbb{R})$. -/
noncomputable def eval (Z : α → ℝ) : ℝ := by
  classical
  exact if hZ : Integrable Z P then ρ.toFun (hZ.toL1 Z) else 0

theorem eval_eq_toL1 {Z : α → ℝ} (hZ : Integrable Z P) :
    ρ.eval Z = ρ.toFun (hZ.toL1 Z) := by
  classical
  dsimp [eval]
  split_ifs
  rfl

theorem eval_of_not_integrable {Z : α → ℝ} (hZ : ¬ Integrable Z P) :
    ρ.eval Z = 0 := by
  classical
  dsimp [eval]
  split_ifs
  rfl

@[simp]
theorem eval_coeFn (Z : Lp ℝ 1 P) : ρ.eval Z = ρ.toFun Z := by
  rw [ρ.eval_eq_toL1 (L1.integrable_coeFn Z), Integrable.toL1_coeFn]

/-- Almost-everywhere invariance of `eval` on $\mathcal{L}_1(\mathrm{P}, \mathbb{R})$. -/
theorem eval_congr_ae {Z₁ Z₂ : α → ℝ} (h : Z₁ =ᵐ[P] Z₂) :
    ρ.eval Z₁ = ρ.eval Z₂ := by
  by_cases h1 : Integrable Z₁ P
  · have h2 : Integrable Z₂ P := h1.congr h
    rw [ρ.eval_eq_toL1 h1, ρ.eval_eq_toL1 h2]
    congr 1
    exact Lp.ext ((h1.coeFn_toL1.trans h).trans h2.coeFn_toL1.symm)
  · have h2 : ¬ Integrable Z₂ P := fun h2' ↦ h1 (h2'.congr h.symm)
    rw [ρ.eval_of_not_integrable h1, ρ.eval_of_not_integrable h2]

@[simp]
theorem eval_zero : ρ.eval (fun _ ↦ 0) = 0 := by
  have hz : Integrable (fun _ : α ↦ (0 : ℝ)) P := integrable_zero α ℝ P
  rw [ρ.eval_eq_toL1 hz]
  have h0 : hz.toL1 (fun _ ↦ (0 : ℝ)) = 0 := by
    ext1
    filter_upwards [hz.coeFn_toL1, Lp.coeFn_zero ℝ 1 P] with x hx1 hx2
    rw [hx1, hx2, Pi.zero_apply]
  rw [h0, ρ.map_zero]

/-- Positive homogeneity of `eval`: $\rho(c Z) = c \rho(Z)$ for all $c \ge 0$. -/
theorem eval_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (Z : α → ℝ) :
    ρ.eval (fun h ↦ c * Z h) = c * ρ.eval Z := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp [ρ.eval_zero]
  by_cases hZ : Integrable Z P
  · have hcZ : Integrable (fun h ↦ c * Z h) P := hZ.const_mul c
    rw [ρ.eval_eq_toL1 hcZ, ρ.eval_eq_toL1 hZ]
    have hL1 : hcZ.toL1 (fun h ↦ c * Z h) = c • hZ.toL1 Z := by
      ext1
      filter_upwards [hcZ.coeFn_toL1, Lp.coeFn_smul c (hZ.toL1 Z), hZ.coeFn_toL1]
        with x hx1 hx2 hx3
      rw [hx1, hx2, Pi.smul_apply, smul_eq_mul, hx3]
    rw [hL1, ρ.posHom hc_pos.le]
  · have hncZ : ¬ Integrable (fun h ↦ c * Z h) P := fun hcZ ↦ by
      have heq : Z = fun h ↦ c⁻¹ * (c * Z h) := by
        ext h; rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul]
      exact hZ (heq ▸ hcZ.const_mul c⁻¹)
    rw [ρ.eval_of_not_integrable hncZ, ρ.eval_of_not_integrable hZ, mul_zero]

/-- Subadditivity of `eval` on integrable functions. -/
theorem eval_add_le {Z₁ Z₂ : α → ℝ} (hZ₁ : Integrable Z₁ P) (hZ₂ : Integrable Z₂ P) :
    ρ.eval (fun h ↦ Z₁ h + Z₂ h) ≤ ρ.eval Z₁ + ρ.eval Z₂ := by
  have h12 : Integrable (fun h ↦ Z₁ h + Z₂ h) P := hZ₁.add hZ₂
  rw [ρ.eval_eq_toL1 h12, ρ.eval_eq_toL1 hZ₁, ρ.eval_eq_toL1 hZ₂]
  have hL1 : h12.toL1 (fun h ↦ Z₁ h + Z₂ h) = hZ₁.toL1 Z₁ + hZ₂.toL1 Z₂ := by
    ext1
    filter_upwards [h12.coeFn_toL1, Lp.coeFn_add (hZ₁.toL1 Z₁) (hZ₂.toL1 Z₂),
      hZ₁.coeFn_toL1, hZ₂.coeFn_toL1] with x hx1 hx2 hx3 hx4
    rw [hx1, hx2, Pi.add_apply, hx3, hx4]
  rw [hL1]
  exact ρ.map_add_le _ _

/-- Convexity of `eval`: for integrable $Z_1, Z_2$ and $a \in [0, 1]$,
$\rho(a Z_1 + (1 - a) Z_2) \le a \rho(Z_1) + (1 - a) \rho(Z_2)$. -/
theorem eval_convexComb_le {Z₁ Z₂ : α → ℝ} (hZ₁ : Integrable Z₁ P) (hZ₂ : Integrable Z₂ P)
    {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ρ.eval (fun h ↦ a * Z₁ h + (1 - a) * Z₂ h) ≤ a * ρ.eval Z₁ + (1 - a) * ρ.eval Z₂ := by
  calc ρ.eval (fun h ↦ a * Z₁ h + (1 - a) * Z₂ h)
      ≤ ρ.eval (fun h ↦ a * Z₁ h) + ρ.eval (fun h ↦ (1 - a) * Z₂ h) :=
        ρ.eval_add_le (hZ₁.const_mul a) (hZ₂.const_mul (1 - a))
    _ = a * ρ.eval Z₁ + (1 - a) * ρ.eval Z₂ := by
        rw [ρ.eval_smul_of_nonneg ha0, ρ.eval_smul_of_nonneg (sub_nonneg.mpr ha1)]

/-- Concavity of $Z \mapsto -\rho(-Z)$ on integrable functions. -/
theorem neg_eval_neg_concave {Z₁ Z₂ : α → ℝ} (hZ₁ : Integrable Z₁ P) (hZ₂ : Integrable Z₂ P)
    {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    -a * ρ.eval (fun h ↦ -Z₁ h) - (1 - a) * ρ.eval (fun h ↦ -Z₂ h) ≤
      -ρ.eval (fun h ↦ -(a * Z₁ h + (1 - a) * Z₂ h)) := by
  have heq : (fun h ↦ -(a * Z₁ h + (1 - a) * Z₂ h)) =
      (fun h ↦ a * (-Z₁ h) + (1 - a) * (-Z₂ h)) := by ext h; ring
  rw [heq]
  have h1n : Integrable (fun h ↦ -Z₁ h) P := hZ₁.neg
  have h2n : Integrable (fun h ↦ -Z₂ h) P := hZ₂.neg
  have h := ρ.eval_convexComb_le h1n h2n ha0 ha1
  linarith

end ConvexLscPosHomRisk

end ConvexLscPosHomRisks

section RiskEnvelopeMeasures

/-- Dual risk-envelope representation of a real-valued convex, lower-semicontinuous, positively
homogeneous risk measure $\rho : \mathcal{L}_1(\mathrm{P}, \mathbb{R}) \to \mathbb{R}$ as
$\rho(Z) = \sup_{\zeta \in \mathbb{A}} \int \zeta(h) Z(h)\,d\mathrm{P}(h)$ over a nonempty
uniformly bounded measurable uncertainty set $\mathbb{A} \subseteq
\mathcal{L}_\infty(\mathrm{P}, \mathbb{R})$ (`article.tex:146, 361–371`). -/
structure RiskEnvelopeMeasure {α : Type*} [MeasurableSpace α] (P : Measure α) where
  /-- Uniform $L^\infty(\mathrm{P})$ risk-envelope bound $\gamma > 0$. -/
  bound : ℝ
  /-- Positivity of the uniform bound $\gamma > 0$. -/
  bound_pos : 0 < bound
  /-- Dual risk envelope (uncertainty set) $\mathbb{A} \subseteq
  \mathcal{L}_\infty(\mathrm{P}, \mathbb{R})$. -/
  envelope : Set (α → ℝ)
  /-- Nonemptiness of the risk envelope $\mathbb{A}$. -/
  envelope_nonempty : envelope.Nonempty
  /-- Borel measurability of every density $\zeta \in \mathbb{A}$. -/
  measurable_of_mem : ∀ ⦃ζ⦄, ζ ∈ envelope → Measurable ζ
  /-- Uniform $\mathrm{P}$-almost-everywhere bound $|\zeta(h)| \le \gamma$ for all
  $\zeta \in \mathbb{A}$. -/
  ae_abs_le_of_mem : ∀ ⦃ζ⦄, ζ ∈ envelope → ∀ᵐ h ∂P, |ζ h| ≤ bound

namespace RiskEnvelopeMeasure

variable {α : Type*} [MeasurableSpace α] {P : Measure α} (ρ : RiskEnvelopeMeasure P)

/-- Dual support-function evaluation of the risk envelope measure:
$\rho(Z) = \sup_{\zeta \in \mathbb{A}} \int \zeta(h) Z(h)\,d\mathrm{P}(h)$
(`article.tex:363–370`). -/
noncomputable def risk (Z : α → ℝ) : ℝ :=
  sSup ((fun ζ ↦ ∫ h, ζ h * Z h ∂P) '' ρ.envelope)

theorem risk_def (Z : α → ℝ) :
    ρ.risk Z = sSup ((fun ζ ↦ ∫ h, ζ h * Z h ∂P) '' ρ.envelope) := by rfl

/-- Almost-everywhere invariance of `RiskEnvelopeMeasure.risk`. -/
theorem risk_congr_ae {Z₁ Z₂ : α → ℝ} (h : Z₁ =ᵐ[P] Z₂) :
    ρ.risk Z₁ = ρ.risk Z₂ := by
  rw [risk_def, risk_def]
  congr 1
  ext v
  simp only [mem_image]
  constructor <;> rintro ⟨ζ, hζ, rfl⟩ <;> refine ⟨ζ, hζ, ?_⟩
  · exact integral_congr_ae (h.symm.mono fun x hx ↦ by dsimp only; rw [hx])
  · exact integral_congr_ae (h.mono fun x hx ↦ by dsimp only; rw [hx])

/-- For every $\zeta \in \mathbb{A}$ and integrable $Z$, the product $\zeta \cdot Z$ is
$\mathrm{P}$-integrable. -/
theorem integrable_mul_of_mem {ζ : α → ℝ} (hζ : ζ ∈ ρ.envelope)
    {Z : α → ℝ} (hZ : Integrable Z P) :
    Integrable (fun h ↦ ζ h * Z h) P := by
  refine Integrable.mono' (hZ.norm.const_mul ρ.bound)
    ((ρ.measurable_of_mem hζ).aestronglyMeasurable.mul hZ.aestronglyMeasurable) ?_
  filter_upwards [ρ.ae_abs_le_of_mem hζ] with h hh
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right hh (abs_nonneg _)

/-- For every $\zeta \in \mathbb{A}$ and integrable $Z$,
$\left|\int \zeta(h) Z(h)\,d\mathrm{P}(h)\right| \le \gamma \int |Z(h)|\,d\mathrm{P}(h)$. -/
theorem abs_integral_mul_le_of_mem {ζ : α → ℝ} (hζ : ζ ∈ ρ.envelope)
    {Z : α → ℝ} (hZ : Integrable Z P) :
    |∫ h, ζ h * Z h ∂P| ≤ ρ.bound * ∫ h, |Z h| ∂P := by
  calc |∫ h, ζ h * Z h ∂P|
      ≤ ∫ h, |ζ h * Z h| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ h, ρ.bound * |Z h| ∂P := by
        refine integral_mono_ae ((ρ.integrable_mul_of_mem hζ hZ).abs)
          (hZ.abs.const_mul ρ.bound) ?_
        filter_upwards [ρ.ae_abs_le_of_mem hζ] with h hh
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right hh (abs_nonneg _)
    _ = ρ.bound * ∫ h, |Z h| ∂P := integral_const_mul _ _

/-- For every integrable $Z$, the pairing image $\{\int \zeta Z\,d\mathrm{P} \mid
\zeta \in \mathbb{A}\}$ is bounded above by $\gamma \int |Z|\,d\mathrm{P}$. -/
theorem bddAbove_pairing_image {Z : α → ℝ} (hZ : Integrable Z P) :
    BddAbove ((fun ζ ↦ ∫ h, ζ h * Z h ∂P) '' ρ.envelope) := by
  refine ⟨ρ.bound * ∫ h, |Z h| ∂P, ?_⟩
  rintro _ ⟨ζ, hζ, rfl⟩
  exact (le_abs_self _).trans (ρ.abs_integral_mul_le_of_mem hζ hZ)

/-- For every integrable $Z$, the pairing image $\{\int \zeta Z\,d\mathrm{P} \mid
\zeta \in \mathbb{A}\}$ is bounded below by $-\gamma \int |Z|\,d\mathrm{P}$. -/
theorem bddBelow_pairing_image {Z : α → ℝ} (hZ : Integrable Z P) :
    BddBelow ((fun ζ ↦ ∫ h, ζ h * Z h ∂P) '' ρ.envelope) := by
  refine ⟨-(ρ.bound * ∫ h, |Z h| ∂P), ?_⟩
  rintro _ ⟨ζ, hζ, rfl⟩
  exact (neg_le_neg (ρ.abs_integral_mul_le_of_mem hζ hZ)).trans (neg_abs_le _)

/-- For every $\zeta \in \mathbb{A}$ and integrable $Z$,
$\int \zeta(h) Z(h)\,d\mathrm{P}(h) \le \rho(Z)$. -/
theorem integral_mul_le_risk {Z : α → ℝ} (hZ : Integrable Z P)
    {ζ : α → ℝ} (hζ : ζ ∈ ρ.envelope) :
    ∫ h, ζ h * Z h ∂P ≤ ρ.risk Z :=
  le_csSup (ρ.bddAbove_pairing_image hZ) ⟨ζ, hζ, rfl⟩

/-- Dual infimum representation of $-\rho(-Z)$:
$-\rho(-Z) = \inf_{\zeta \in \mathbb{A}} \int \zeta(h) Z(h)\,d\mathrm{P}(h)$. -/
theorem neg_risk_neg_eq_sInf (Z : α → ℝ) :
    -ρ.risk (fun h ↦ -Z h) = sInf ((fun ζ ↦ ∫ h, ζ h * Z h ∂P) '' ρ.envelope) := by
  rw [risk_def, ← Real.sInf_neg]
  congr 1
  ext y
  simp only [Set.mem_neg, mem_image]
  constructor
  · rintro ⟨ζ, hζ, hy⟩
    refine ⟨ζ, hζ, ?_⟩
    have : ∫ h, ζ h * -Z h ∂P = -∫ h, ζ h * Z h ∂P := by simp_rw [mul_neg, integral_neg]
    linarith
  · rintro ⟨ζ, hζ, rfl⟩
    refine ⟨ζ, hζ, ?_⟩
    simp_rw [mul_neg, integral_neg]

/-- For every $\zeta \in \mathbb{A}$ and integrable $Z$,
$-\rho(-Z) \le \int \zeta(h) Z(h)\,d\mathrm{P}(h)$. -/
theorem neg_risk_neg_le_integral {Z : α → ℝ} (hZ : Integrable Z P)
    {ζ : α → ℝ} (hζ : ζ ∈ ρ.envelope) :
    -ρ.risk (fun h ↦ -Z h) ≤ ∫ h, ζ h * Z h ∂P := by
  rw [ρ.neg_risk_neg_eq_sInf]
  exact csInf_le (ρ.bddBelow_pairing_image hZ) ⟨ζ, hζ, rfl⟩

/-- Properness at zero: $\rho(0) = 0$. -/
@[simp]
theorem risk_zero : ρ.risk (fun _ ↦ 0) = 0 := by
  obtain ⟨ζ₀, hζ₀⟩ := ρ.envelope_nonempty
  have himg : ((fun ζ ↦ ∫ h, ζ h * (0 : ℝ) ∂P) '' ρ.envelope) = {0} := by
    ext y
    simp only [mul_zero, integral_zero, mem_image, mem_singleton_iff]
    exact ⟨fun ⟨_, _, hy⟩ ↦ hy.symm, fun hy ↦ ⟨ζ₀, hζ₀, hy.symm⟩⟩
  rw [risk_def, himg, csSup_singleton]

/-- Subadditivity: $\rho(Z_1 + Z_2) \le \rho(Z_1) + \rho(Z_2)$ for integrable $Z_1, Z_2$. -/
theorem risk_add_le {Z₁ Z₂ : α → ℝ} (hZ₁ : Integrable Z₁ P) (hZ₂ : Integrable Z₂ P) :
    ρ.risk (fun h ↦ Z₁ h + Z₂ h) ≤ ρ.risk Z₁ + ρ.risk Z₂ := by
  obtain ⟨ζ₀, hζ₀⟩ := ρ.envelope_nonempty
  refine csSup_le ⟨∫ h, ζ₀ h * (Z₁ h + Z₂ h) ∂P, ⟨ζ₀, hζ₀, rfl⟩⟩ ?_
  rintro _ ⟨ζ, hζ, rfl⟩
  have h1 := ρ.integrable_mul_of_mem hζ hZ₁
  have h2 := ρ.integrable_mul_of_mem hζ hZ₂
  have heq : (fun h ↦ ζ h * (Z₁ h + Z₂ h)) = (fun h ↦ ζ h * Z₁ h + ζ h * Z₂ h) := by
    ext h; ring
  change ∫ h, ζ h * (Z₁ h + Z₂ h) ∂P ≤ ρ.risk Z₁ + ρ.risk Z₂
  rw [heq, integral_add h1 h2]
  exact add_le_add (ρ.integral_mul_le_risk hZ₁ hζ) (ρ.integral_mul_le_risk hZ₂ hζ)

/-- Positive homogeneity: $\rho(c Z) = c \rho(Z)$ for all $c \ge 0$ (`article.tex:208`). -/
theorem risk_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (Z : α → ℝ) :
    ρ.risk (fun h ↦ c * Z h) = c * ρ.risk Z := by
  rw [risk_def, risk_def, ← smul_eq_mul, ← Real.sSup_smul_of_nonneg hc]
  congr 1
  ext y
  simp only [mem_image]
  constructor
  · rintro ⟨ζ, hζ, rfl⟩
    refine ⟨∫ h, ζ h * Z h ∂P, ⟨ζ, hζ, rfl⟩, ?_⟩
    have heq : (fun h ↦ ζ h * (c * Z h)) = (fun h ↦ c * (ζ h * Z h)) := by ext h; ring
    change c * ∫ h, ζ h * Z h ∂P = ∫ h, ζ h * (c * Z h) ∂P
    rw [heq, integral_const_mul]
  · rintro ⟨_, ⟨ζ, hζ, rfl⟩, rfl⟩
    refine ⟨ζ, hζ, ?_⟩
    have heq : (fun h ↦ ζ h * (c * Z h)) = (fun h ↦ c * (ζ h * Z h)) := by ext h; ring
    change ∫ h, ζ h * (c * Z h) ∂P = c * ∫ h, ζ h * Z h ∂P
    rw [heq, integral_const_mul]

/-- Convexity of $\rho$: for integrable $Z_1, Z_2$ and $\alpha \in [0, 1]$,
$\rho(\alpha Z_1 + (1 - \alpha) Z_2) \le \alpha \rho(Z_1) + (1 - \alpha) \rho(Z_2)$
(`article.tex:207`). -/
theorem risk_convexComb_le {Z₁ Z₂ : α → ℝ} (hZ₁ : Integrable Z₁ P)
    (hZ₂ : Integrable Z₂ P) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ρ.risk (fun h ↦ a * Z₁ h + (1 - a) * Z₂ h) ≤ a * ρ.risk Z₁ + (1 - a) * ρ.risk Z₂ := by
  calc ρ.risk (fun h ↦ a * Z₁ h + (1 - a) * Z₂ h)
      ≤ ρ.risk (fun h ↦ a * Z₁ h) + ρ.risk (fun h ↦ (1 - a) * Z₂ h) :=
        ρ.risk_add_le (hZ₁.const_mul a) (hZ₂.const_mul (1 - a))
    _ = a * ρ.risk Z₁ + (1 - a) * ρ.risk Z₂ := by
        rw [ρ.risk_smul_of_nonneg ha0, ρ.risk_smul_of_nonneg (sub_nonneg.mpr ha1)]

/-- $L^1(\mathrm{P})$-Lipschitz continuity (and hence lower-semicontinuity) of $\rho$:
$|\rho(Z_1) - \rho(Z_2)| \le \gamma \int |Z_1(h) - Z_2(h)|\,d\mathrm{P}(h)$
(`article.tex:207–208`). -/
theorem abs_risk_sub_risk_le {Z₁ Z₂ : α → ℝ} (hZ₁ : Integrable Z₁ P)
    (hZ₂ : Integrable Z₂ P) :
    |ρ.risk Z₁ - ρ.risk Z₂| ≤ ρ.bound * ∫ h, |Z₁ h - Z₂ h| ∂P := by
  have hbound : ∀ ⦃A B : α → ℝ⦄, Integrable A P → Integrable B P →
      ρ.risk A ≤ ρ.risk B + ρ.bound * ∫ h, |A h - B h| ∂P := by
    intro A B hA hB
    have h1 : A = fun h ↦ B h + (A h - B h) := by ext h; ring
    calc ρ.risk A
        = ρ.risk (fun h ↦ B h + (A h - B h)) := by rw [← h1]
      _ ≤ ρ.risk B + ρ.risk (fun h ↦ A h - B h) := ρ.risk_add_le hB (hA.sub hB)
      _ ≤ ρ.risk B + ρ.bound * ∫ h, |A h - B h| ∂P := by
          gcongr
          obtain ⟨ζ₀, hζ₀⟩ := ρ.envelope_nonempty
          refine csSup_le ⟨∫ h, ζ₀ h * (A h - B h) ∂P, ⟨ζ₀, hζ₀, rfl⟩⟩ ?_
          rintro _ ⟨ζ, hζ, rfl⟩
          exact (le_abs_self _).trans (ρ.abs_integral_mul_le_of_mem hζ (hA.sub hB))
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have h := hbound hZ₂ hZ₁
    have heq : (∫ h, |Z₂ h - Z₁ h| ∂P) = ∫ h, |Z₁ h - Z₂ h| ∂P :=
      integral_congr_ae (Eventually.of_forall fun h ↦ abs_sub_comm _ _)
    rw [heq] at h
    linarith
  · have h := hbound hZ₁ hZ₂
    linarith

/-- Package a `RiskEnvelopeMeasure P` as a genuine `ConvexLscPosHomRisk P` on $L^1(\mathrm{P})$. -/
noncomputable def toConvexLscPosHomRisk : ConvexLscPosHomRisk P where
  toFun Z := ρ.risk Z
  convex := by
    refine ⟨convex_univ, fun Z₁ _ Z₂ _ a b ha hb hab ↦ ?_⟩
    have hb_eq : b = 1 - a := by linarith
    subst hb_eq
    have ha1 : a ≤ 1 := by linarith
    have hcomb : ((a • Z₁ + (1 - a) • Z₂ : Lp ℝ 1 P) : α → ℝ) =ᵐ[P]
        fun h ↦ a * Z₁ h + (1 - a) * Z₂ h := by
      filter_upwards [Lp.coeFn_add (a • Z₁) ((1 - a) • Z₂),
        Lp.coeFn_smul a Z₁, Lp.coeFn_smul (1 - a) Z₂] with h h1 h2 h3
      simp only [h1, Pi.add_apply, h2, h3, Pi.smul_apply, smul_eq_mul]
    change ρ.risk ((a • Z₁ + (1 - a) • Z₂ : Lp ℝ 1 P) : α → ℝ) ≤
      a * ρ.risk Z₁ + (1 - a) * ρ.risk Z₂
    rw [ρ.risk_congr_ae hcomb]
    exact ρ.risk_convexComb_le (L1.integrable_coeFn Z₁) (L1.integrable_coeFn Z₂) ha ha1
  lsc := by
    have hLip : Continuous fun Z : Lp ℝ 1 P ↦ ρ.risk Z := by
      rw [Metric.continuous_iff]
      intro Z₀ ε hε
      refine ⟨ε / ρ.bound, div_pos hε ρ.bound_pos, fun Z hZ ↦ ?_⟩
      rw [Real.dist_eq]
      have hsub := ρ.abs_risk_sub_risk_le (L1.integrable_coeFn Z) (L1.integrable_coeFn Z₀)
      have hdist : ∫ h, |Z h - Z₀ h| ∂P = dist Z Z₀ := by
        rw [dist_eq_norm, L1.norm_eq_integral_norm]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub Z Z₀] with h hh
        rw [hh, Pi.sub_apply, Real.norm_eq_abs]
      rw [hdist] at hsub
      calc |ρ.risk Z - ρ.risk Z₀|
          ≤ ρ.bound * dist Z Z₀ := hsub
        _ < ρ.bound * (ε / ρ.bound) := mul_lt_mul_of_pos_left hZ ρ.bound_pos
        _ = ε := mul_div_cancel₀ _ ρ.bound_pos.ne'
    exact hLip.lowerSemicontinuous
  posHom c hc Z := by
    rw [ρ.risk_congr_ae (Lp.coeFn_smul c Z)]
    exact ρ.risk_smul_of_nonneg hc (Z : α → ℝ)

@[simp]
theorem toConvexLscPosHomRisk_eval {Z : α → ℝ} (hZ : Integrable Z P) :
    ρ.toConvexLscPosHomRisk.eval Z = ρ.risk Z := by
  rw [ConvexLscPosHomRisk.eval_eq_toL1 _ hZ]
  exact ρ.risk_congr_ae hZ.coeFn_toL1

/-- **Singleton-envelope formula**: if $\mathbb{A} = \{\zeta_0\}$, then
$\rho(Z) = \int \zeta_0(h) Z(h)\,d\mathrm{P}(h)$. -/
theorem risk_eq_integral_of_singleton {ζ₀ : α → ℝ}
    (h : ρ.envelope = {ζ₀}) (Z : α → ℝ) :
    ρ.risk Z = ∫ h, ζ₀ h * Z h ∂P := by
  simp [risk_def, h]

/-- **$L^1(\mathrm{P})$-precompactness (total boundedness)** of the risk envelope $\mathbb{A}$:
for every tolerance $\delta > 0$, there exists a finite $\delta$-net in $\mathbb{A}$ in the
$L^1(\mathrm{P})$ norm. -/
def IsL1Precompact : Prop :=
  ∀ ⦃δ : ℝ⦄, 0 < δ →
    ∃ (M : ℕ) (lam : Fin M → α → ℝ),
      (∀ k, lam k ∈ ρ.envelope) ∧
      ∀ ⦃ζ⦄, ζ ∈ ρ.envelope → ∃ k : Fin M, ∫ h, |ζ h - lam k h| ∂P < δ

theorem isL1Precompact_def :
    ρ.IsL1Precompact =
      (∀ ⦃δ : ℝ⦄, 0 < δ →
        ∃ (M : ℕ) (lam : Fin M → α → ℝ),
          (∀ k, lam k ∈ ρ.envelope) ∧
          ∀ ⦃ζ⦄, ζ ∈ ρ.envelope → ∃ k : Fin M, ∫ h, |ζ h - lam k h| ∂P < δ) := by rfl

@[simp]
theorem isL1Precompact_iff :
    ρ.IsL1Precompact ↔
      ∀ ⦃δ : ℝ⦄, 0 < δ →
        ∃ (M : ℕ) (lam : Fin M → α → ℝ),
          (∀ k, lam k ∈ ρ.envelope) ∧
          ∀ ⦃ζ⦄, ζ ∈ ρ.envelope → ∃ k : Fin M, ∫ h, |ζ h - lam k h| ∂P < δ := by
  exact Iff.rfl

/-- Every singleton risk envelope $\mathbb{A} = \{\zeta_0\}$ is $L^1(\mathrm{P})$-precompact. -/
theorem isL1Precompact_of_singleton {ζ₀ : α → ℝ} (h : ρ.envelope = {ζ₀}) :
    ρ.IsL1Precompact := by
  intro δ hδ
  refine ⟨1, fun _ ↦ ζ₀, fun _ ↦ by simp [h], ?_⟩
  intro ζ hζ
  rw [h, mem_singleton_iff] at hζ
  subst hζ
  refine ⟨0, ?_⟩
  simpa using hδ

end RiskEnvelopeMeasure

end RiskEnvelopeMeasures

section DualRepresentationTheorem

namespace ConvexLscPosHomRisk

variable {α : Type*} [MeasurableSpace α] {P : Measure α} (ρ : ConvexLscPosHomRisk P)

/-- Subdifferential set at zero in the continuous dual $(L^1(\mathrm{P}))^*$:
$\{ \ell \in (L^1(\mathrm{P}))^* \mid \forall Z \in L^1(\mathrm{P}),\; \ell(Z) \le \rho(Z) \}$. -/
def dualFunctionalSet : Set (StrongDual ℝ (Lp ℝ 1 P)) :=
  { ℓ | ∀ Z : Lp ℝ 1 P, ℓ Z ≤ ρ.toFun Z }

@[simp]
theorem mem_dualFunctionalSet_iff {ℓ : StrongDual ℝ (Lp ℝ 1 P)} :
    ℓ ∈ ρ.dualFunctionalSet ↔ ∀ Z : Lp ℝ 1 P, ℓ Z ≤ ρ.toFun Z :=
  Iff.rfl

/-- **Baire Category Automatic Uniform Continuity Bound**:
Every finite-valued convex lower-semicontinuous positively homogeneous functional $\rho$ on the
Banach space $L^1(\mathrm{P})$ is uniformly bounded above on a neighborhood of $0$, yielding a
uniform operator-norm bound $B > 0$ on $\partial \rho(0) \subseteq (L^1(\mathrm{P}))^*$. -/
theorem exists_pos_bound_dualFunctionalSet :
    ∃ B : ℝ, 0 < B ∧ ∀ ℓ ∈ ρ.dualFunctionalSet, ‖ℓ‖ ≤ B := by
  let A : ℕ → Set (Lp ℝ 1 P) := fun n ↦ { Z | ρ.toFun Z ≤ (n : ℝ) }
  have hA_closed : ∀ n : ℕ, IsClosed (A n) := fun n ↦ by
    have hopen : IsOpen { Z : Lp ℝ 1 P | (n : ℝ) < ρ.toFun Z } :=
      ρ.lsc.isOpen_preimage (n : ℝ)
    have hcompl : A n = { Z : Lp ℝ 1 P | (n : ℝ) < ρ.toFun Z }ᶜ := by
      ext Z; simp [A]
    rw [hcompl]
    exact hopen.isClosed_compl
  have hA_union : ⋃ n : ℕ, A n = Set.univ := by
    ext Z
    simp only [mem_iUnion, mem_ofPred, mem_univ, iff_true, A]
    exact exists_nat_ge (ρ.toFun Z)
  have _ : BaireSpace (Lp ℝ 1 P) := BaireSpace.of_completelyPseudoMetrizable
  obtain ⟨N, Z₀, hZ₀⟩ := nonempty_interior_of_iUnion_of_closed hA_closed hA_union
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hZ₀
  obtain ⟨r, hr_pos, hr_ball⟩ := hZ₀
  let M : ℝ := max ((N : ℝ) + ρ.toFun (-Z₀)) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hball_bound : ∀ Z : Lp ℝ 1 P, ‖Z‖ < r → ρ.toFun Z ≤ M := by
    intro Z hZ
    have hZ₀_mem : Z₀ + Z ∈ Metric.ball Z₀ r := by
      simpa [Metric.mem_ball, dist_eq_norm] using hZ
    have hρ_add : ρ.toFun (Z₀ + Z) ≤ (N : ℝ) := hr_ball hZ₀_mem
    have hhalf : (1 / 2 : ℝ) • Z = (1 / 2 : ℝ) • (Z₀ + Z) + (1 / 2 : ℝ) • (-Z₀) := by
      module
    have hconv := ρ.map_convexComb_le (Z₀ + Z) (-Z₀) (a := 1 / 2) (by norm_num) (by norm_num)
    have h12 : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
    rw [h12, ← hhalf, ρ.posHom (by norm_num)] at hconv
    have hM_ge : (N : ℝ) + ρ.toFun (-Z₀) ≤ M := le_max_left _ _
    linarith
  let B : ℝ := (2 * M) / r
  refine ⟨B, div_pos (by positivity) hr_pos, fun ℓ hℓ ↦ ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound ℓ (div_nonneg (by positivity) hr_pos.le) fun Z ↦ ?_
  by_cases hZ0 : Z = 0
  · simp [hZ0]
  have hZ_norm_pos : 0 < ‖Z‖ := norm_pos_iff.mpr hZ0
  let s : ℝ := (r / 2) / ‖Z‖
  have hs_pos : 0 < s := div_pos (half_pos hr_pos) hZ_norm_pos
  have hnorm_sZ : ‖s • Z‖ < r := by
    rw [norm_smul, Real.norm_of_nonneg hs_pos.le]
    dsimp [s]
    rw [div_mul_cancel₀ _ hZ_norm_pos.ne']
    exact half_lt_self hr_pos
  have hnorm_neg_sZ : ‖-(s • Z)‖ < r := by simpa [norm_neg] using hnorm_sZ
  have hle_pos : ℓ (s • Z) ≤ M := (hℓ (s • Z)).trans (hball_bound (s • Z) hnorm_sZ)
  have hle_neg : -(ℓ (s • Z)) ≤ M := by
    simpa only [map_neg] using (hℓ (-(s • Z))).trans (hball_bound (-(s • Z)) hnorm_neg_sZ)
  have habs : s * ‖ℓ Z‖ ≤ M := by
    have habs_s : |ℓ (s • Z)| ≤ M := abs_le.mpr ⟨by linarith, hle_pos⟩
    rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos hs_pos] at habs_s
    rwa [Real.norm_eq_abs]
  have habs_div : ‖ℓ Z‖ ≤ M / s := (le_div_iff₀' hs_pos).mpr habs
  have hB_eq : M / s = B * ‖Z‖ := by
    dsimp [s, B]
    field_simp [hr_pos.ne', hZ_norm_pos.ne']
  simpa [Real.norm_eq_abs, hB_eq] using habs_div

/-- **Fenchel–Moreau Support Separation**: for any $Z_0 \in L^1(\mathrm{P})$ and $t < \rho(Z_0)$,
there exists $\ell \in \partial \rho(0)$ (`dualFunctionalSet`) with $t \le \ell(Z_0)$. -/
theorem exists_mem_dualFunctionalSet_le {Z₀ : Lp ℝ 1 P} {t : ℝ} (ht : t < ρ.toFun Z₀) :
    ∃ ℓ ∈ ρ.dualFunctionalSet, t ≤ ℓ Z₀ := by
  let f : Lp ℝ 1 P → EReal := fun Z ↦ (ρ.toFun Z : EReal)
  have hf_conv : Convex ℝ { p : Lp ℝ 1 P × ℝ | f p.1 ≤ (p.2 : EReal) } := by
    rintro ⟨Z₁, r₁⟩ hr₁ ⟨Z₂, r₂⟩ hr₂ a b ha hb hab
    simp only [mem_ofPred, f, EReal.coe_le_coe_iff] at hr₁ hr₂ ⊢
    change ρ.toFun (a • Z₁ + b • Z₂) ≤ a * r₁ + b * r₂
    have hconv := ρ.convex.2 (mem_univ Z₁) (mem_univ Z₂) ha hb hab
    change ρ.toFun (a • Z₁ + b • Z₂) ≤ a • ρ.toFun Z₁ + b • ρ.toFun Z₂ at hconv
    simp only [smul_eq_mul] at hconv
    nlinarith
  have hf_lsc : LowerSemicontinuous f := by
    rw [lowerSemicontinuous_iff_isOpen_preimage]
    intro a
    induction a using EReal.rec with
    | bot =>
      have heq : f ⁻¹' Ioi (⊥ : EReal) = Set.univ := by
        ext Z; simp [f]
      rw [heq]; exact isOpen_univ
    | top =>
      have heq : f ⁻¹' Ioi (⊤ : EReal) = ∅ := by
        ext Z; simp [f]
      rw [heq]; exact isOpen_empty
    | coe r =>
      have heq : f ⁻¹' Ioi (r : EReal) = { Z : Lp ℝ 1 P | r < ρ.toFun Z } := by
        ext Z; simp [f]
      rw [heq]
      exact ρ.lsc.isOpen_preimage r
  have hf_bot : ∀ Z, f Z ≠ ⊥ := fun Z ↦ EReal.coe_ne_bot _
  obtain ⟨ℓ, c, hle, hZ₀_eq⟩ := TauCeti.exists_affine_le_of_lt hf_conv hf_lsc hf_bot
    (EReal.coe_lt_coe_iff.mpr ht)
  have hle_real : ∀ Z : Lp ℝ 1 P, ℓ Z + c ≤ ρ.toFun Z := fun Z ↦
    EReal.coe_le_coe_iff.mp (hle Z)
  have hc_nonpos : c ≤ 0 := by
    have h0 := hle_real 0
    rw [ContinuousLinearMap.map_zero, ρ.map_zero] at h0
    linarith
  refine ⟨ℓ, fun Z ↦ ?_, by linarith⟩
  by_contra hgt
  push Not at hgt
  have hdiff_pos : 0 < ℓ Z - ρ.toFun Z := sub_pos.mpr hgt
  let r : ℝ := (|c| + 1) / (ℓ Z - ρ.toFun Z)
  have hr_pos : 0 < r := div_pos (by positivity) hdiff_pos
  have hr_ineq := hle_real (r • Z)
  rw [map_smul, smul_eq_mul, ρ.posHom hr_pos.le Z] at hr_ineq
  have hmul : r * (ℓ Z - ρ.toFun Z) = |c| + 1 := by
    dsimp [r]; exact div_mul_cancel₀ _ hdiff_pos.ne'
  have hc_le : -c ≤ |c| := neg_le_abs c
  linarith

/-- Nonemptiness of $\partial \rho(0)$. -/
theorem dualFunctionalSet_nonempty : ρ.dualFunctionalSet.Nonempty := by
  obtain ⟨ℓ, hℓ, _⟩ := ρ.exists_mem_dualFunctionalSet_le (Z₀ := 0) (t := -1) (by simp)
  exact ⟨ℓ, hℓ⟩

/-- **Dual Envelope Representation (`article.tex:146, 361–371`)**:
For any finite measure $\mathrm{P}$ (in particular any probability measure), a convex,
$L^1(\mathrm{P})$-lower-semicontinuous, positively homogeneous risk measure
`ρ : ConvexLscPosHomRisk P` admits a bounded measurable dual risk envelope
`ρ.toRiskEnvelopeMeasure : RiskEnvelopeMeasure P` such that
$\rho(Z) = \sup_{\zeta \in \mathbb{A}} \int \zeta Z\,d\mathrm{P}$ for all integrable $Z$. -/
noncomputable def toRiskEnvelopeMeasure [IsFiniteMeasure P] : RiskEnvelopeMeasure P :=
  let B := (ρ.exists_pos_bound_dualFunctionalSet).choose
  have hB : 0 < B ∧ ∀ ℓ ∈ ρ.dualFunctionalSet, ‖ℓ‖ ≤ B :=
    (ρ.exists_pos_bound_dualFunctionalSet).choose_spec
  { bound := B
    bound_pos := hB.1
    envelope := (fun ℓ : StrongDual ℝ (Lp ℝ 1 P) ↦
      let g := (MeasureTheory.Lp.dualOneEquiv ℝ P).symm ℓ
      (Lp.aestronglyMeasurable g).mk (g : α → ℝ)) '' ρ.dualFunctionalSet
    envelope_nonempty := by
      obtain ⟨ℓ₀, hℓ₀⟩ := ρ.dualFunctionalSet_nonempty
      exact ⟨_, ℓ₀, hℓ₀, rfl⟩
    measurable_of_mem := by
      rintro _ ⟨ℓ, _, rfl⟩
      exact (Lp.aestronglyMeasurable
        ((MeasureTheory.Lp.dualOneEquiv ℝ P).symm ℓ)).stronglyMeasurable_mk.measurable
    ae_abs_le_of_mem := by
      rintro _ ⟨ℓ, hℓ, rfl⟩
      let g := (MeasureTheory.Lp.dualOneEquiv ℝ P).symm ℓ
      have hg_norm : ‖g‖ ≤ B := by
        simpa [g, LinearIsometryEquiv.norm_map] using hB.2 ℓ hℓ
      have hg_ae_norm : ∀ᵐ x ∂P, |g x| ≤ ‖g‖ := by
        have hae := ae_le_eLpNormEssSup (f := (g : α → ℝ)) (μ := P)
        have heq_norm : eLpNorm (g : α → ℝ) ∞ P = ENNReal.ofReal ‖g‖ := by
          rw [Lp.norm_def]
          exact (ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top g)).symm
        rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable g), heq_norm] at hae
        filter_upwards [hae] with x hx
        rw [Real.eNorm_eq_ofReal_abs] at hx
        exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg g)).mp hx
      have hmk_ae := (Lp.aestronglyMeasurable g).ae_eq_mk
      filter_upwards [hmk_ae, hg_ae_norm] with x hx1 hx2
      rw [← hx1]
      exact hx2.trans hg_norm }

/-- **Dual Representation Theorem (`article.tex:361–371`)**:
for every finite measure $\mathrm{P}$ and every $Z \in \mathcal{L}_1(\mathrm{P}, \mathbb{R})$,
`ρ.toRiskEnvelopeMeasure.risk Z = ρ.eval Z`. -/
theorem toRiskEnvelopeMeasure_risk [IsFiniteMeasure P] {Z : α → ℝ} (hZ : Integrable Z P) :
    ρ.toRiskEnvelopeMeasure.risk Z = ρ.eval Z := by
  have hpair_eq : ∀ ℓ : StrongDual ℝ (Lp ℝ 1 P),
      ∫ x, ((Lp.aestronglyMeasurable ((MeasureTheory.Lp.dualOneEquiv ℝ P).symm ℓ)).mk
        ((MeasureTheory.Lp.dualOneEquiv ℝ P).symm ℓ : α → ℝ) x) * Z x ∂P = ℓ (hZ.toL1 Z) := by
    intro ℓ
    let g := (MeasureTheory.Lp.dualOneEquiv ℝ P).symm ℓ
    have hmk : (Lp.aestronglyMeasurable g).mk (g : α → ℝ) =ᵐ[P] g :=
      (Lp.aestronglyMeasurable g).ae_eq_mk.symm
    have hmul_ae : (fun x ↦ (Lp.aestronglyMeasurable g).mk (g : α → ℝ) x * Z x) =ᵐ[P]
        fun x ↦ g x * (hZ.toL1 Z) x := by
      filter_upwards [hmk, hZ.coeFn_toL1] with x hx1 hx2
      rw [hx1, hx2]
    rw [integral_congr_ae hmul_ae]
    exact MeasureTheory.Lp.integral_dualOneEquiv_symm_mul ℓ (hZ.toL1 Z)
  rw [ρ.eval_eq_toL1 hZ]
  apply le_antisymm
  · rw [RiskEnvelopeMeasure.risk_def]
    obtain ⟨ℓ₀, hℓ₀⟩ := ρ.dualFunctionalSet_nonempty
    refine csSup_le ⟨_, _, ⟨ℓ₀, hℓ₀, rfl⟩, rfl⟩ ?_
    rintro _ ⟨_, ⟨ℓ, hℓ, rfl⟩, rfl⟩
    dsimp only
    rw [hpair_eq ℓ]
    exact hℓ (hZ.toL1 Z)
  · refine le_of_forall_lt_imp_le_of_dense fun t ht ↦ ?_
    obtain ⟨ℓ, hℓ, hlt⟩ := ρ.exists_mem_dualFunctionalSet_le ht
    refine hlt.trans ?_
    have hmem : ((Lp.aestronglyMeasurable ((MeasureTheory.Lp.dualOneEquiv ℝ P).symm ℓ)).mk
        ((MeasureTheory.Lp.dualOneEquiv ℝ P).symm ℓ : α → ℝ)) ∈
        ρ.toRiskEnvelopeMeasure.envelope :=
      ⟨ℓ, hℓ, rfl⟩
    have hle := ρ.toRiskEnvelopeMeasure.integral_mul_le_risk hZ hmem
    rwa [hpair_eq ℓ] at hle

/-- Exact equivalence between `toRiskEnvelopeMeasure.toConvexLscPosHomRisk` and `ρ`. -/
theorem toRiskEnvelopeMeasure_toConvexLscPosHomRisk [IsFiniteMeasure P] :
    ρ.toRiskEnvelopeMeasure.toConvexLscPosHomRisk = ρ := by
  ext Z
  change ρ.toRiskEnvelopeMeasure.risk Z = ρ.toFun Z
  rw [ρ.toRiskEnvelopeMeasure_risk (L1.integrable_coeFn Z), ρ.eval_coeFn]

/-- Existence of an $L^1(\mathrm{P})$-precompact dual risk envelope representing $\rho$
(`README.md#formalization-notes`). -/
def HasL1PrecompactDualEnvelope : Prop :=
  ∃ env : RiskEnvelopeMeasure P,
    (∀ Z, Integrable Z P → env.risk Z = ρ.eval Z) ∧ env.IsL1Precompact

theorem hasL1PrecompactDualEnvelope_def :
    ρ.HasL1PrecompactDualEnvelope =
      (∃ env : RiskEnvelopeMeasure P,
        (∀ Z, Integrable Z P → env.risk Z = ρ.eval Z) ∧ env.IsL1Precompact) := by rfl

@[simp]
theorem hasL1PrecompactDualEnvelope_iff :
    ρ.HasL1PrecompactDualEnvelope ↔
      ∃ env : RiskEnvelopeMeasure P,
        (∀ Z, Integrable Z P → env.risk Z = ρ.eval Z) ∧ env.IsL1Precompact :=
  Iff.rfl

/-- Every `RiskEnvelopeMeasure P` with an $L^1$-precompact envelope induces a
`ConvexLscPosHomRisk P` satisfying `HasL1PrecompactDualEnvelope`. -/
theorem hasL1PrecompactDualEnvelope_of_envelope {env : RiskEnvelopeMeasure P}
    (h : env.IsL1Precompact) :
    env.toConvexLscPosHomRisk.HasL1PrecompactDualEnvelope :=
  ⟨env, fun _ hZ ↦ (env.toConvexLscPosHomRisk_eval hZ).symm, h⟩

/-- Existence of a singleton dual risk envelope $\mathbb{A} = \{\zeta_0\}$ representing $\rho$. -/
def HasSingletonDualEnvelope : Prop :=
  ∃ env : RiskEnvelopeMeasure P,
    (∀ Z, Integrable Z P → env.risk Z = ρ.eval Z) ∧ ∃ ζ₀, env.envelope = {ζ₀}

theorem hasSingletonDualEnvelope_def :
    ρ.HasSingletonDualEnvelope =
      (∃ env : RiskEnvelopeMeasure P,
        (∀ Z, Integrable Z P → env.risk Z = ρ.eval Z) ∧ ∃ ζ₀, env.envelope = {ζ₀}) := by rfl

@[simp]
theorem hasSingletonDualEnvelope_iff :
    ρ.HasSingletonDualEnvelope ↔
      ∃ env : RiskEnvelopeMeasure P,
        (∀ Z, Integrable Z P → env.risk Z = ρ.eval Z) ∧ ∃ ζ₀, env.envelope = {ζ₀} :=
  Iff.rfl

/-- Any `ConvexLscPosHomRisk P` represented by a singleton dual risk envelope satisfies
`HasL1PrecompactDualEnvelope`. -/
theorem HasSingletonDualEnvelope.hasL1PrecompactDualEnvelope
    (h : ρ.HasSingletonDualEnvelope) :
    ρ.HasL1PrecompactDualEnvelope := by
  rcases h with ⟨env, hrep, ζ₀, hsing⟩
  exact ⟨env, hrep, env.isL1Precompact_of_singleton hsing⟩

/-- **Automatic $L^1(\mathrm{P})$-Lipschitz continuity** of any finite-valued convex, l.s.c.,
positively homogeneous risk measure on a finite measure space (via `toRiskEnvelopeMeasure`). -/
theorem abs_eval_sub_eval_le [IsFiniteMeasure P] {Z₁ Z₂ : α → ℝ}
    (hZ₁ : Integrable Z₁ P) (hZ₂ : Integrable Z₂ P) :
    |ρ.eval Z₁ - ρ.eval Z₂| ≤ ρ.toRiskEnvelopeMeasure.bound * ∫ h, |Z₁ h - Z₂ h| ∂P := by
  rw [← ρ.toRiskEnvelopeMeasure_risk hZ₁, ← ρ.toRiskEnvelopeMeasure_risk hZ₂]
  exact ρ.toRiskEnvelopeMeasure.abs_risk_sub_risk_le hZ₁ hZ₂

end ConvexLscPosHomRisk

end DualRepresentationTheorem

end Papers.arxiv_2312_01110

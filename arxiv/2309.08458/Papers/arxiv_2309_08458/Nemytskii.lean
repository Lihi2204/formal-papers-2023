module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shengda Zeng, Stanislaw Migorski, Domingo
   A. Tarzia, Lang Zou, Van Thien Nguyen, "A class of elliptic mixed boundary value problems
   with $(p,q)$-Laplacian: existence, comparison and optimal control", arXiv:2309.08458,
   https://arxiv.org/abs/2309.08458, DOI: https://doi.org/10.1007/s00033-022-01789-7. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.Vector
public import PaperLib.Analysis.Sobolev.Stampacchia.Lattice
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Basic.ENNReal.Holder
public import Mathlib.Basic.Real.ConjExponents
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual

import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Operator.Compact.Basic
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Lebesgue.Subsequence

/-!
# Nemytskii Operators for `(p, q)`-Laplace Flux, Reaction, and Robin Boundary Terms

Nonlinear `L^r → L^{r'}` Nemytskii operators, weak-to-norm compact-operator continuity, and
Tartar–Lindqvist `(S)_+` strong `L^r` convergence for `arXiv:2309.08458v1` (*A class of elliptic
mixed boundary value problems with $(p,q)$-Laplacian: existence, comparison and optimal control*,
Sections 2–3).

## Main declarations

* **Compact operators and `Fact` helper**:
  `tendsto_of_isCompactOperator_of_tendsto_toWeakSpace`, `fact_one_le_ofReal`.
* **Vector `p`-Laplace flux Nemytskii and Tartar–Lindqvist strong `L^r` convergence**:
  `pLaplaceFluxLp`, `pLaplaceFluxLp_ae_eq`, `pLaplaceFluxLp_zero`, `norm_pLaplaceFluxLp`,
  `continuous_pLaplaceFluxLp`, `integrable_inner_pLaplaceFluxLp`,
  `abs_integral_inner_pLaplaceFluxLp_le`, `integral_inner_pLaplaceFluxLp_self`,
  `integral_inner_pLaplaceFluxLp_sub_nonneg`, `integral_inner_pLaplaceFluxLp_sub_pos_of_ne`,
  `tendsto_lp_of_tendsto_integral_inner_pLaplaceFluxLp_sub`.
* **Scalar signed-power Nemytskii**:
  `signedPowerLp`, `signedPowerLp_ae_eq`, `norm_signedPowerLp`, `continuous_signedPowerLp`,
  `integrable_signedPowerLp_mul`, `abs_integral_signedPowerLp_mul_le`,
  `integral_signedPowerLp_mul_self`, `integral_signedPowerLp_sub_mul_nonneg`.
* **Carathéodory Robin boundary kernels and power-law model**:
  `IsRobinBoundaryKernel`, `isRobinBoundaryKernel_iff`, `robinBoundaryKernel_apply_eq_zero`,
  `robinBoundaryKernel_sub_mul_nonneg`, `robinBoundaryKernel_pos_of_gt`,
  `robinBoundaryKernel_neg_of_lt`, `robinNemytskiiLp`, `robinNemytskiiLp_ae_eq`,
  `exists_norm_robinNemytskiiLp_le`, `continuous_robinNemytskiiLp`,
  `integrable_robinNemytskiiLp_mul`, `abs_integral_robinNemytskiiLp_mul_le`,
  `integral_robinNemytskiiLp_sub_mul_nonneg`, `powerRobinKernel`,
  `isRobinBoundaryKernel_powerRobinKernel`.

## Source correspondence

* `main.tex`, `\label{operator_representation}` and `\label{proA}`
  (lines 459–475): `pLaplaceFluxLp`, `norm_pLaplaceFluxLp`, `continuous_pLaplaceFluxLp`,
  `integral_inner_pLaplaceFluxLp_sub_pos_of_ne`,
  `tendsto_lp_of_tendsto_integral_inner_pLaplaceFluxLp_sub`.
* `main.tex`, `\label{eqnss3.2}` and lines 642–651: `signedPowerLp`, `norm_signedPowerLp`,
  `continuous_signedPowerLp`, `integral_signedPowerLp_sub_mul_nonneg`,
  `tendsto_of_isCompactOperator_of_tendsto_toWeakSpace`.
* `main.tex`, `\label{eqnss3.021}` and hypotheses `H(l)` (lines 498–502, 537–558, 652–688):
  `IsRobinBoundaryKernel`, `robinBoundaryKernel_pos_of_gt`, `robinBoundaryKernel_neg_of_lt`,
  `robinNemytskiiLp`, `exists_norm_robinNemytskiiLp_le`, `continuous_robinNemytskiiLp`,
  `integral_robinNemytskiiLp_sub_mul_nonneg`.
* `main.tex`, lines 561–579: `powerRobinKernel`, `isRobinBoundaryKernel_powerRobinKernel`.

-/

public section

noncomputable section

namespace Papers.arxiv_2309_08458

open Bornology Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace NNReal

/-! ### Compact linear operator weak-to-norm convergence -/

section CompactWeakToNorm

/-- Every compact continuous linear operator maps weakly convergent sequences in a real normed
space to norm-convergent sequences. -/
theorem tendsto_of_isCompactOperator_of_tendsto_toWeakSpace
    {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {T : X →L[ℝ] Z} (hT : IsCompactOperator T) {u : ℕ → X} {u₀ : X}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X u₀))) :
    Tendsto (fun n ↦ T (u n)) atTop (𝓝 (T u₀)) := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hweak.isBounded_range_of_toWeakSpace
  have hu_norm (n : ℕ) : ‖u n‖ ≤ R := hR (u n) (mem_range_self n)
  refine Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨z, ms, hms, hz⟩ :=
    hT.exists_subseq_tendsto (u := fun k ↦ u (ns k)) fun k ↦ hu_norm (ns k)
  have hz_eq : z = T u₀ := by
    by_contra hne
    obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_separating_of_ne (R := ℝ) hne
    have hlim₁ : Tendsto (fun k ↦ ℓ (T (u (ns (ms k))))) atTop (𝓝 (ℓ z)) :=
      (ℓ.continuous.tendsto z).comp hz
    let φ : StrongDual ℝ X := ℓ.comp T
    have hlim₂ : Tendsto (fun k ↦ ℓ (T (u (ns (ms k))))) atTop (𝓝 (ℓ (T u₀))) :=
      (((WeakBilin.eval_continuous (topDualPairing ℝ X).flip φ).tendsto
        (toWeakSpace ℝ X u₀)).comp hweak).comp (hns.comp hms.tendsto_atTop)
    exact hℓ (tendsto_nhds_unique hlim₁ hlim₂)
  exact ⟨ms, hz_eq ▸ hz⟩

end CompactWeakToNorm

/-! ### `Fact` packaging helper for `L^r` -/

section ConjExponent

/-- Packaging `1 ≤ r` as `Fact (1 ≤ ENNReal.ofReal r)` for `Lp` norm and topology synthesis. -/
theorem fact_one_le_ofReal {r : ℝ} (hr : 1 ≤ r) : Fact (1 ≤ ENNReal.ofReal r) :=
  ⟨ENNReal.one_le_ofReal.mpr hr⟩

end ConjExponent

/-! ### Dominated-subsequence helpers in `L^r` -/

section DominatedSubsequence

private lemma memLp_rpow_sub_one_of_memLp
    {α E₁ : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E₁]
    {r : ℝ} (hr : 1 < r) {f : α → E₁} (hf : MemLp f (ENNReal.ofReal r) μ) :
    MemLp (fun x ↦ ‖f x‖ ^ (r - 1)) (ENNReal.ofReal (Real.conjExponent r)) μ := by
  have hr₁ : 0 < r - 1 := sub_pos.mpr hr
  have hdiv : ENNReal.ofReal r / ENNReal.ofReal (r - 1) = ENNReal.ofReal (Real.conjExponent r) := by
    rw [Real.conjExponent, ENNReal.ofReal_div_of_pos hr₁]
  have htoReal : (ENNReal.ofReal (r - 1)).toReal = r - 1 := ENNReal.toReal_ofReal hr₁.le
  simpa only [hdiv, htoReal] using hf.norm_rpow_div (ENNReal.ofReal (r - 1))

private lemma exists_subseq_ae_tendsto_and_memLp_bound
    {α E₁ : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E₁]
    {r : ℝ} (hr : 1 ≤ r) [Fact (1 ≤ ENNReal.ofReal r)]
    {u : ℕ → Lp E₁ (ENNReal.ofReal r) μ} {u₀ : Lp E₁ (ENNReal.ofReal r) μ}
    (hu : Tendsto u atTop (𝓝 u₀)) :
    ∃ (φ : ℕ → ℕ) (M : α → ℝ), StrictMono φ ∧ MemLp M (ENNReal.ofReal r) μ ∧
      (∀ᵐ x ∂μ, 0 ≤ M x) ∧
      (∀ j : ℕ, ∀ᵐ x ∂μ, ‖u (φ j) x‖ ≤ M x) ∧
      (∀ᵐ x ∂μ, ‖u₀ x‖ ≤ M x) ∧
      (∀ᵐ x ∂μ, Tendsto (fun j ↦ u (φ j) x) atTop (𝓝 (u₀ x))) := by
  let q : ℝ≥0∞ := ENNReal.ofReal r
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have hq₀ : q ≠ 0 := by simp [q, hr₀]
  have hq_top : q ≠ ∞ := ENNReal.ofReal_ne_top
  have hq_toReal : q.toReal = r := ENNReal.toReal_ofReal hr₀.le
  have heLp : Tendsto (fun n ↦ eLpNorm ((u n : α → E₁) - (u₀ : α → E₁)) q μ) atTop (𝓝 0) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm' u u₀).mp hu
  let D : ℕ → α → ℝ≥0∞ := fun n x ↦ ‖(u n : α → E₁) x - (u₀ : α → E₁) x‖ₑ ^ r
  have hD_meas (n : ℕ) : AEMeasurable (D n) μ :=
    (((Lp.aestronglyMeasurable (u n)).sub (Lp.aestronglyMeasurable u₀)).eNorm).pow_const r
  have hD_lint : Tendsto (fun n ↦ ∫⁻ x, D n x ∂μ) atTop (𝓝 0) := by
    have hpow : Tendsto (fun n ↦ eLpNorm ((u n : α → E₁) - (u₀ : α → E₁)) q μ ^ r) atTop (𝓝 0) := by
      simpa only [ENNReal.zero_rpow_of_pos hr₀] using heLp.ennrpow_const r
    refine hpow.congr fun n ↦ ?_
    have hmeas_n : AEStronglyMeasurable ((u n : α → E₁) - (u₀ : α → E₁)) μ :=
      (Lp.aestronglyMeasurable (u n)).sub (Lp.aestronglyMeasurable u₀)
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq₀ hq_top hmeas_n, hq_toReal,
      ← ENNReal.rpow_mul, one_div_mul_cancel hr₀.ne', ENNReal.rpow_one]
    rfl
  obtain ⟨φ, hφ, hS_fin⟩ :=
    TauCeti.exists_strictMono_lintegral_tsum_ne_top_of_tendsto_lintegral hD_meas hD_lint
  let S : α → ℝ≥0∞ := fun x ↦ ∑' j, D (φ j) x
  have hS_meas : AEMeasurable S μ := AEMeasurable.tsum fun j ↦ hD_meas (φ j)
  let s : α → ℝ := fun x ↦ (S x).toReal ^ (1 / r)
  have hs_meas : AEStronglyMeasurable s μ :=
    (continuous_id.rpow_const fun _ ↦ Or.inr (one_div_nonneg.mpr hr₀.le)).comp_aestronglyMeasurable
      (ENNReal.measurable_toReal.comp_aemeasurable hS_meas).aestronglyMeasurable
  have hs_mem : MemLp s q μ := by
    change eLpNorm s q μ < ∞
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq₀ hq_top hs_meas, hq_toReal]
    have hle : (∫⁻ x, ‖s x‖ₑ ^ r ∂μ) ≤ ∫⁻ x, S x ∂μ := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_lt_top' hS_meas hS_fin] with x hx
      have hs_nn : 0 ≤ s x := Real.rpow_nonneg ENNReal.toReal_nonneg _
      rw [Real.eNorm_eq_ofReal hs_nn, ENNReal.ofReal_rpow_of_nonneg hs_nn hr₀.le]
      dsimp only [s]
      rw [← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel hr₀.ne', Real.rpow_one,
        ENNReal.ofReal_toReal hx.ne]
    exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hr₀.le)
      (hle.trans_lt hS_fin.lt_top).ne
  let M : α → ℝ := fun x ↦ ‖u₀ x‖ + s x
  refine ⟨φ, M, hφ, (Lp.memLp u₀).norm.add hs_mem, ?_, ?_, ?_, ?_⟩
  · exact Eventually.of_forall fun x ↦
      add_nonneg (norm_nonneg _) (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  · intro j
    filter_upwards [ae_lt_top' hS_meas hS_fin] with x hx
    have hDj : D (φ j) x ≤ S x := _root_.le_tsum (fun i ↦ D (φ i) x) j
    have hdiff_pow : ‖u (φ j) x - u₀ x‖ ^ r ≤ (S x).toReal := by
      have h1 : ENNReal.ofReal (‖u (φ j) x - u₀ x‖ ^ r) = D (φ j) x := by
        rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr₀.le, ofReal_norm]
      exact (ENNReal.ofReal_le_iff_le_toReal hx.ne).mp (h1 ▸ hDj)
    have hdiff : ‖u (φ j) x - u₀ x‖ ≤ s x := by
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hdiff_pow
        (one_div_nonneg.mpr hr₀.le)
      rwa [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hr₀.ne', Real.rpow_one] at h1
    calc ‖u (φ j) x‖ = ‖u₀ x + (u (φ j) x - u₀ x)‖ := by rw [add_sub_cancel]
      _ ≤ ‖u₀ x‖ + ‖u (φ j) x - u₀ x‖ := norm_add_le _ _
      _ ≤ ‖u₀ x‖ + s x := add_le_add_right hdiff _
  · exact Eventually.of_forall fun x ↦
      le_add_of_nonneg_right (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  · filter_upwards [ae_lt_top' hS_meas hS_fin] with x hx
    have hD0 : Tendsto (fun j ↦ D (φ j) x) atTop (𝓝 0) :=
      ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne
    have hinv := ((ENNReal.continuous_rpow_const (y := r⁻¹)).tendsto 0).comp hD0
    simp only [Function.comp_def, D, ← ENNReal.rpow_mul, mul_inv_cancel₀ hr₀.ne',
      ENNReal.rpow_one, ENNReal.zero_rpow_of_pos (inv_pos.mpr hr₀)] at hinv
    rw [tendsto_iff_edist_tendsto_0]
    simpa only [eDist_eq_eNorm_sub] using hinv

end DominatedSubsequence

/-! ### Vector `p`-Laplace flux Nemytskii operator and Tartar–Lindqvist `(S)_+` convergence -/

section PLaplaceFluxLp

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma memLp_pLaplaceVec {r : ℝ} (hr : 1 < r) (F : Lp E (ENNReal.ofReal r) μ) :
    MemLp (fun x ↦ TauCeti.PDE.pLaplaceVec r (F x)) (ENNReal.ofReal (Real.conjExponent r)) μ := by
  have hmeas : AEStronglyMeasurable (fun x ↦ TauCeti.PDE.pLaplaceVec r (F x)) μ :=
    (TauCeti.PDE.continuous_pLaplaceVec hr).comp_aestronglyMeasurable (Lp.aestronglyMeasurable F)
  exact (memLp_rpow_sub_one_of_memLp hr (Lp.memLp F)).mono' hmeas
    (Eventually.of_forall fun x ↦ (TauCeti.PDE.norm_pLaplaceVec hr (F x)).le)

/-- The vector `p`-Laplace flux Nemytskii map `F ↦ (x ↦ ‖F x‖ ^ (r - 2) • F x)` from
`L^r(μ; E)` into `L^{r'}(μ; E)` for `1 < r`. -/
def pLaplaceFluxLp {r : ℝ} (hr : 1 < r) (F : Lp E (ENNReal.ofReal r) μ) :
    Lp E (ENNReal.ofReal (Real.conjExponent r)) μ :=
  (memLp_pLaplaceVec hr F).toLp (fun x ↦ TauCeti.PDE.pLaplaceVec r (F x))

/-- Almost-everywhere evaluation of `pLaplaceFluxLp` via `TauCeti.PDE.pLaplaceVec`. -/
theorem pLaplaceFluxLp_ae_eq {r : ℝ} (hr : 1 < r) (F : Lp E (ENNReal.ofReal r) μ) :
    pLaplaceFluxLp hr F =ᵐ[μ] fun x ↦ TauCeti.PDE.pLaplaceVec r (F x) :=
  (memLp_pLaplaceVec hr F).coeFn_toLp

@[simp]
theorem pLaplaceFluxLp_zero {r : ℝ} (hr : 1 < r) :
    pLaplaceFluxLp hr (0 : Lp E (ENNReal.ofReal r) μ) = 0 := by
  rw [Lp.ext_iff]
  refine (pLaplaceFluxLp_ae_eq hr 0).trans ?_
  filter_upwards [Lp.coeFn_zero E (ENNReal.ofReal r) μ,
    Lp.coeFn_zero E (ENNReal.ofReal (Real.conjExponent r)) μ] with x hx0 hxr'
  rw [hx0, Pi.zero_apply, TauCeti.PDE.pLaplaceVec_zero, hxr', Pi.zero_apply]

/-- Exact `L^{r'}` norm identity `‖pLaplaceFluxLp hr F‖ = ‖F‖ ^ (r - 1)` for `1 < r`. -/
theorem norm_pLaplaceFluxLp {r : ℝ} (hr : 1 < r) (F : Lp E (ENNReal.ofReal r) μ) :
    ‖pLaplaceFluxLp hr F‖ = ‖F‖ ^ (r - 1) := by
  have hr₁ : 0 < r - 1 := sub_pos.mpr hr
  have hrc₀ : 0 ≤ Real.conjExponent r := (Real.HolderConjugate.conjExponent hr).symm.pos.le
  have hmul : ENNReal.ofReal (Real.conjExponent r) * ENNReal.ofReal (r - 1) = ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_mul hrc₀, mul_comm,
      (Real.HolderConjugate.conjExponent hr).sub_one_mul_conj]
  rw [pLaplaceFluxLp, Lp.norm_toLp,
    ← eLpNorm_norm _ ((TauCeti.PDE.continuous_pLaplaceVec hr).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable F))]
  have hnorm_eq : (fun x ↦ ‖TauCeti.PDE.pLaplaceVec r (F x)‖) = fun x ↦ ‖F x‖ ^ (r - 1) := by
    ext x; exact TauCeti.PDE.norm_pLaplaceVec hr (F x)
  rw [hnorm_eq, eLpNorm_norm_rpow F (Lp.aestronglyMeasurable F) hr₁, hmul,
    ← ENNReal.toReal_rpow, ← Lp.norm_def]

/-- Norm-to-norm continuity of `pLaplaceFluxLp : L^r(μ; E) → L^{r'}(μ; E)` for `1 < r`. -/
theorem continuous_pLaplaceFluxLp {r : ℝ} (hr : 1 < r)
    [Fact (1 ≤ ENNReal.ofReal r)] [Fact (1 ≤ ENNReal.ofReal (Real.conjExponent r))] :
    Continuous (pLaplaceFluxLp (μ := μ) (E := E) hr) := by
  refine SeqContinuous.continuous fun u u₀ hu ↦ ?_
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  refine Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨φ, M, hφ, hM_mem, hM_nn, hu_le, hu₀_le, hae_lim⟩ :=
    exists_subseq_ae_tendsto_and_memLp_bound hr.le (hu.comp hns)
  refine ⟨φ, ?_⟩
  have hbound_mem : MemLp (fun x ↦ ‖M x‖ ^ (r - 1)) (ENNReal.ofReal (Real.conjExponent r)) μ :=
    memLp_rpow_sub_one_of_memLp hr hM_mem
  refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto ENNReal.ofReal_ne_top
    (Eventually.of_forall fun j ↦ Lp.aestronglyMeasurable _) hbound_mem (C := 2)
    (Eventually.of_forall fun j ↦ ?_) ?_
  · filter_upwards [pLaplaceFluxLp_ae_eq hr (u (ns (φ j))), pLaplaceFluxLp_ae_eq hr u₀,
      hu_le j, hu₀_le, hM_nn] with x h1 h2 hj h0 hMx
    have hr₁ : 0 ≤ r - 1 := (sub_pos.mpr hr).le
    have hreal : ‖pLaplaceFluxLp hr (u (ns (φ j))) x - pLaplaceFluxLp hr u₀ x‖ ≤
        2 * ‖‖M x‖ ^ (r - 1)‖ := by
      rw [h1, h2, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        Real.norm_of_nonneg hMx]
      calc ‖TauCeti.PDE.pLaplaceVec r (u (ns (φ j)) x) - TauCeti.PDE.pLaplaceVec r (u₀ x)‖
          ≤ ‖TauCeti.PDE.pLaplaceVec r (u (ns (φ j)) x)‖ +
              ‖TauCeti.PDE.pLaplaceVec r (u₀ x)‖ := norm_sub_le _ _
        _ = ‖u (ns (φ j)) x‖ ^ (r - 1) + ‖u₀ x‖ ^ (r - 1) := by
              rw [TauCeti.PDE.norm_pLaplaceVec hr, TauCeti.PDE.norm_pLaplaceVec hr]
        _ ≤ M x ^ (r - 1) + M x ^ (r - 1) :=
              add_le_add (Real.rpow_le_rpow (norm_nonneg _) hj hr₁)
                (Real.rpow_le_rpow (norm_nonneg _) h0 hr₁)
        _ = 2 * M x ^ (r - 1) := by ring
    have hofReal := ENNReal.ofReal_le_ofReal hreal
    rwa [ofReal_norm, ENNReal.ofReal_mul zero_le_two, ofReal_norm, ENNReal.ofReal_ofNat] at hofReal
  · filter_upwards [ae_all_iff.mpr fun j ↦ pLaplaceFluxLp_ae_eq hr (u (ns (φ j))),
      pLaplaceFluxLp_ae_eq hr u₀, hae_lim] with x h1 h2 hlim
    have hcont := ((TauCeti.PDE.continuous_pLaplaceVec hr).tendsto (u₀ x)).comp hlim
    exact (hcont.congr fun j ↦ (h1 j).symm).trans (by rw [h2])

/-- Bochner integrability of `x ↦ ⟪pLaplaceFluxLp hr F x, G x⟫_ℝ` for `F, G ∈ L^r(μ; E)`. -/
theorem integrable_inner_pLaplaceFluxLp {r : ℝ} (hr : 1 < r)
    (F G : Lp E (ENNReal.ofReal r) μ) :
    Integrable (fun x ↦ ⟪pLaplaceFluxLp hr F x, G x⟫_ℝ) μ := by
  have hconj := (Real.HolderConjugate.conjExponent hr).ennrealOfReal.symm
  have hmul : Integrable (fun x ↦ ‖pLaplaceFluxLp hr F x‖ * ‖G x‖) μ :=
    (Lp.memLp (pLaplaceFluxLp hr F)).norm.integrable_mul (Lp.memLp G).norm
  exact hmul.mono'
    ((Lp.aestronglyMeasurable (pLaplaceFluxLp hr F)).inner (Lp.aestronglyMeasurable G))
    (Eventually.of_forall fun x ↦ norm_inner_le_norm _ _)

/-- Hölder bound `|∫ x, ⟪pLaplaceFluxLp hr F x, G x⟫_ℝ ∂μ| ≤ ‖F‖ ^ (r - 1) * ‖G‖` for `1 < r`. -/
theorem abs_integral_inner_pLaplaceFluxLp_le {r : ℝ} (hr : 1 < r)
    (F G : Lp E (ENNReal.ofReal r) μ) :
    |∫ x, ⟪pLaplaceFluxLp hr F x, G x⟫_ℝ ∂μ| ≤ ‖F‖ ^ (r - 1) * ‖G‖ := by
  have := (Real.HolderConjugate.conjExponent hr).ennrealOfReal.symm
  have henorm := TauCeti.enorm_integral_inner_le (𝕜 := ℝ) (μ := μ)
    (p := ENNReal.ofReal (Real.conjExponent r)) (q := ENNReal.ofReal r)
    (u := pLaplaceFluxLp hr F) (v := G)
  have hfin : eLpNorm (pLaplaceFluxLp hr F) (ENNReal.ofReal (Real.conjExponent r)) μ *
      eLpNorm G (ENNReal.ofReal r) μ ≠ ∞ :=
    ENNReal.mul_ne_top (Lp.eLpNorm_lt_top _).ne (Lp.eLpNorm_lt_top G).ne
  have hreal := ENNReal.toReal_mono hfin henorm
  rw [ENNReal.toReal_mul, ← Lp.norm_def, ← Lp.norm_def, norm_pLaplaceFluxLp hr F] at hreal
  simpa only [Real.eNorm_eq_ofReal_abs,
    ENNReal.toReal_ofReal (abs_nonneg _)] using hreal

/-- Diagonal energy identity `∫ x, ⟪pLaplaceFluxLp hr F x, F x⟫_ℝ ∂μ = ‖F‖ ^ r` for `1 < r`. -/
theorem integral_inner_pLaplaceFluxLp_self {r : ℝ} (hr : 1 < r)
    (F : Lp E (ENNReal.ofReal r) μ) :
    ∫ x, ⟪pLaplaceFluxLp hr F x, F x⟫_ℝ ∂μ = ‖F‖ ^ r := by
  have hr₀ : 0 < r := zero_lt_one.trans hr
  have hp0 : ENNReal.ofReal r ≠ 0 := by simp [hr₀]
  have hae : (fun x ↦ ⟪pLaplaceFluxLp hr F x, F x⟫_ℝ) =ᵐ[μ] fun x ↦ ‖F x‖ ^ r := by
    filter_upwards [pLaplaceFluxLp_ae_eq hr F] with x hx
    rw [hx, TauCeti.PDE.inner_pLaplaceVec_self hr]
  rw [integral_congr_ae hae]
  simpa only [ENNReal.toReal_ofReal hr₀.le] using
    MeasureTheory.Lp.integral_norm_rpow_eq_norm_rpow hp0 ENNReal.ofReal_ne_top F

private lemma integrable_inner_pLaplaceFluxLp_sub {r : ℝ} (hr : 1 < r)
    (F G : Lp E (ENNReal.ofReal r) μ) :
    Integrable (fun x ↦ ⟪pLaplaceFluxLp hr F x - pLaplaceFluxLp hr G x, F x - G x⟫_ℝ) μ := by
  have heq (x : α) : ⟪pLaplaceFluxLp hr F x - pLaplaceFluxLp hr G x, F x - G x⟫_ℝ =
      (⟪pLaplaceFluxLp hr F x, F x⟫_ℝ - ⟪pLaplaceFluxLp hr F x, G x⟫_ℝ) -
        (⟪pLaplaceFluxLp hr G x, F x⟫_ℝ - ⟪pLaplaceFluxLp hr G x, G x⟫_ℝ) := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right]
  simp_rw [heq]
  exact ((integrable_inner_pLaplaceFluxLp hr F F).sub
    (integrable_inner_pLaplaceFluxLp hr F G)).sub
    ((integrable_inner_pLaplaceFluxLp hr G F).sub (integrable_inner_pLaplaceFluxLp hr G G))

/-- Monotonicity `0 ≤ ∫ x, ⟪pLaplaceFluxLp hr F x - pLaplaceFluxLp hr G x, F x - G x⟫_ℝ ∂μ`
for `1 < r`. -/
theorem integral_inner_pLaplaceFluxLp_sub_nonneg {r : ℝ} (hr : 1 < r)
    (F G : Lp E (ENNReal.ofReal r) μ) :
    0 ≤ ∫ x, ⟪pLaplaceFluxLp hr F x - pLaplaceFluxLp hr G x, F x - G x⟫_ℝ ∂μ := by
  refine integral_nonneg_of_ae ?_
  filter_upwards [pLaplaceFluxLp_ae_eq hr F, pLaplaceFluxLp_ae_eq hr G] with x hF hG
  rw [hF, hG]
  exact TauCeti.PDE.inner_pLaplaceVec_sub_nonneg hr (F x) (G x)

/-- Strict monotonicity of `pLaplaceFluxLp`: for `1 < r` and `F ≠ G` in `L^r(μ; E)`,
`0 < ∫ x, ⟪pLaplaceFluxLp hr F x - pLaplaceFluxLp hr G x, F x - G x⟫_ℝ ∂μ`. -/
theorem integral_inner_pLaplaceFluxLp_sub_pos_of_ne {r : ℝ} (hr : 1 < r)
    {F G : Lp E (ENNReal.ofReal r) μ} (hne : F ≠ G) :
    0 < ∫ x, ⟪pLaplaceFluxLp hr F x - pLaplaceFluxLp hr G x, F x - G x⟫_ℝ ∂μ := by
  have hnn : 0 ≤ᵐ[μ] fun x ↦ ⟪pLaplaceFluxLp hr F x - pLaplaceFluxLp hr G x, F x - G x⟫_ℝ := by
    filter_upwards [pLaplaceFluxLp_ae_eq hr F, pLaplaceFluxLp_ae_eq hr G] with x hF hG
    rw [hF, hG]
    exact TauCeti.PDE.inner_pLaplaceVec_sub_nonneg hr (F x) (G x)
  refine lt_of_le_of_ne (integral_inner_pLaplaceFluxLp_sub_nonneg hr F G) fun h0 ↦ hne ?_
  have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnn
    (integrable_inner_pLaplaceFluxLp_sub hr F G)).mp h0.symm
  rw [Lp.ext_iff]
  filter_upwards [hae0, pLaplaceFluxLp_ae_eq hr F, pLaplaceFluxLp_ae_eq hr G] with x hx hF hG
  rw [hF, hG, Pi.zero_apply] at hx
  exact (TauCeti.PDE.inner_pLaplaceVec_sub_eq_zero_iff hr).mp hx

/-- **Tartar–Lindqvist `(S)_+` strong `L^r` convergence.** For `1 < r`, if `F : ℕ → L^r(μ; E)` is
norm-bounded and `∫ x, ⟪pLaplaceFluxLp hr (F n) x - pLaplaceFluxLp hr F₀ x, F n x - F₀ x⟫_ℝ ∂μ`
tends to `0`, then `F n → F₀` strongly in `L^r(μ; E)`. -/
theorem tendsto_lp_of_tendsto_integral_inner_pLaplaceFluxLp_sub {r : ℝ} (hr : 1 < r)
    [Fact (1 ≤ ENNReal.ofReal r)]
    {F : ℕ → Lp E (ENNReal.ofReal r) μ} {F₀ : Lp E (ENNReal.ofReal r) μ}
    (hbdd : IsBounded (range F))
    (hlim : Tendsto (fun n ↦
        ∫ x, ⟪pLaplaceFluxLp hr (F n) x - pLaplaceFluxLp hr F₀ x, F n x - F₀ x⟫_ℝ ∂μ)
      atTop (𝓝 0)) :
    Tendsto F atTop (𝓝 F₀) := by
  have hr₀ : 0 < r := zero_lt_one.trans hr
  have hp0 : ENNReal.ofReal r ≠ 0 := by simp [hr₀]
  have hnorm_pow_eq (n : ℕ) : ‖F n - F₀‖ ^ r = ∫ x, ‖F n x - F₀ x‖ ^ r ∂μ := by
    have h1 := MeasureTheory.Lp.integral_norm_rpow_eq_norm_rpow hp0 ENNReal.ofReal_ne_top (F n - F₀)
    rw [ENNReal.toReal_ofReal hr₀.le] at h1
    refine h1.symm.trans (integral_congr_ae ?_)
    filter_upwards [Lp.coeFn_sub (F n) F₀] with x hx
    rw [hx, Pi.sub_apply]
  have hint_diff (n : ℕ) : Integrable (fun x ↦ ‖F n x - F₀ x‖ ^ r) μ := by
    have h1 := (Lp.memLp (F n - F₀)).integrable_norm_rpow hp0 ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hr₀.le] at h1
    refine h1.congr ?_
    filter_upwards [Lp.coeFn_sub (F n) F₀] with x hx
    rw [hx, Pi.sub_apply]
  have hrpow_zero : Tendsto (fun n ↦ ‖F n - F₀‖ ^ r) atTop (𝓝 0) := by
    rcases le_or_gt 2 r with hr2 | hr2
    · refine squeeze_zero (fun n ↦ Real.rpow_nonneg (norm_nonneg _) _) (fun n ↦ ?_)
        (by simpa using hlim.const_mul ((2 : ℝ) ^ (r - 1)))
      rw [hnorm_pow_eq n]
      have hle : (fun x ↦ (2 : ℝ) ^ (1 - r) * ‖F n x - F₀ x‖ ^ r) ≤ᵐ[μ]
          fun x ↦ ⟪pLaplaceFluxLp hr (F n) x - pLaplaceFluxLp hr F₀ x, F n x - F₀ x⟫_ℝ := by
        filter_upwards [pLaplaceFluxLp_ae_eq hr (F n), pLaplaceFluxLp_ae_eq hr F₀] with x hFn hF0
        rw [hFn, hF0]
        exact TauCeti.PDE.two_rpow_mul_norm_sub_rpow_le_inner_pLaplaceVec_sub hr2 _ _
      have hint_le := integral_mono_ae ((hint_diff n).const_mul ((2 : ℝ) ^ (1 - r)))
        (integrable_inner_pLaplaceFluxLp_sub hr (F n) F₀) hle
      rw [integral_const_mul] at hint_le
      have h2_cancel : (2 : ℝ) ^ (r - 1) * (2 : ℝ) ^ (1 - r) = 1 := by
        rw [← Real.rpow_add zero_lt_two, show (r - 1) + (1 - r) = 0 by ring, Real.rpow_zero]
      calc ∫ x, ‖F n x - F₀ x‖ ^ r ∂μ
          = (2 : ℝ) ^ (r - 1) * ((2 : ℝ) ^ (1 - r) * ∫ x, ‖F n x - F₀ x‖ ^ r ∂μ) := by
              linear_combination -(∫ x, ‖F n x - F₀ x‖ ^ r ∂μ) * h2_cancel
        _ ≤ (2 : ℝ) ^ (r - 1) *
              ∫ x, ⟪pLaplaceFluxLp hr (F n) x - pLaplaceFluxLp hr F₀ x, F n x - F₀ x⟫_ℝ ∂μ :=
              mul_le_mul_of_nonneg_left hint_le (by positivity)
    · obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbdd
      set K : ℝ := max C 0 + ‖F₀‖ + 1
      have hK_pos : 0 < K := by positivity
      have hr1_pos : 0 < r - 1 := sub_pos.mpr hr
      have hr2_pos : 0 < 2 - r := sub_pos.mpr hr2
      have hconj : (2 / r).HolderConjugate (2 / (2 - r)) := by
        rw [Real.holderConjugate_iff]
        refine ⟨(one_lt_div hr₀).mpr hr2, ?_⟩
        field_simp [hr₀.ne', hr2_pos.ne']
        ring
      have hupper_lim : Tendsto (fun n ↦ (r - 1)⁻¹ *
          ((∫ x, ⟪pLaplaceFluxLp hr (F n) x - pLaplaceFluxLp hr F₀ x, F n x - F₀ x⟫_ℝ ∂μ) ^
            (r / 2) * K ^ (r * (2 - r) / 2))) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n ↦
            (∫ x, ⟪pLaplaceFluxLp hr (F n) x - pLaplaceFluxLp hr F₀ x, F n x - F₀ x⟫_ℝ ∂μ) ^
              (r / 2)) atTop (𝓝 0) := by
          simpa only [Function.comp_def, Real.zero_rpow (half_pos hr₀).ne'] using
            ((Real.continuousAt_rpow_const 0 (r / 2) (Or.inr (half_pos hr₀).le)).tendsto).comp hlim
        simpa using (h1.mul_const (K ^ (r * (2 - r) / 2))).const_mul (r - 1)⁻¹
      refine squeeze_zero (fun n ↦ Real.rpow_nonneg (norm_nonneg _) _) (fun n ↦ ?_) hupper_lim
      rw [hnorm_pow_eq n]
      let Dn : α → ℝ := fun x ↦
        ⟪pLaplaceFluxLp hr (F n) x - pLaplaceFluxLp hr F₀ x, F n x - F₀ x⟫_ℝ
      let Sn : α → ℝ := fun x ↦ ‖F n x‖ + ‖F₀ x‖
      have hDn_nn : 0 ≤ᵐ[μ] Dn := by
        filter_upwards [pLaplaceFluxLp_ae_eq hr (F n), pLaplaceFluxLp_ae_eq hr F₀] with x h1 h2
        dsimp only [Dn]; rw [h1, h2]
        exact TauCeti.PDE.inner_pLaplaceVec_sub_nonneg hr _ _
      have hDn_mem : MemLp (fun x ↦ Dn x ^ (r / 2)) (ENNReal.ofReal (2 / r)) μ := by
        have h1 : MemLp Dn 1 μ :=
          memLp_one_iff_integrable.mpr (integrable_inner_pLaplaceFluxLp_sub hr (F n) F₀)
        have hdiv : (1 : ℝ≥0∞) / ENNReal.ofReal (r / 2) = ENNReal.ofReal (2 / r) := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_div_of_pos (half_pos hr₀)]
          congr 1; field_simp [hr₀.ne']
        have hpow := h1.norm_rpow_div (ENNReal.ofReal (r / 2))
        rw [hdiv, ENNReal.toReal_ofReal (half_pos hr₀).le] at hpow
        refine hpow.ae_eq ?_
        filter_upwards [hDn_nn] with x hx
        rw [Real.norm_of_nonneg hx]
      have hSn_mem0 : MemLp Sn (ENNReal.ofReal r) μ := (Lp.memLp (F n)).norm.add (Lp.memLp F₀).norm
      have hexp_pos : 0 < r * (2 - r) / 2 := by positivity
      have hSn_mem : MemLp (fun x ↦ Sn x ^ (r * (2 - r) / 2))
          (ENNReal.ofReal (2 / (2 - r))) μ := by
        have hdiv : ENNReal.ofReal r / ENNReal.ofReal (r * (2 - r) / 2) =
            ENNReal.ofReal (2 / (2 - r)) := by
          rw [← ENNReal.ofReal_div_of_pos hexp_pos]
          congr 1; field_simp [hr₀.ne', hr2_pos.ne']
        have hpow := hSn_mem0.norm_rpow_div (ENNReal.ofReal (r * (2 - r) / 2))
        rw [hdiv, ENNReal.toReal_ofReal hexp_pos.le] at hpow
        refine hpow.ae_eq (Eventually.of_forall fun x ↦ ?_)
        rw [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      have hpt : (fun x ↦ (r - 1) * ‖F n x - F₀ x‖ ^ r) ≤ᵐ[μ]
          fun x ↦ Dn x ^ (r / 2) * Sn x ^ (r * (2 - r) / 2) := by
        filter_upwards [pLaplaceFluxLp_ae_eq hr (F n), pLaplaceFluxLp_ae_eq hr F₀] with x h1 h2
        dsimp only [Dn, Sn]; rw [h1, h2]
        exact TauCeti.PDE.subquadratic_mul_norm_sub_rpow_le_rpow_inner_pLaplaceVec_sub
          hr hr2.le _ _
      have hint_prod : Integrable (fun x ↦ Dn x ^ (r / 2) * Sn x ^ (r * (2 - r) / 2)) μ := by
        have := hconj.ennrealOfReal
        exact hDn_mem.integrable_mul hSn_mem
      have hI_le := (integral_mono_ae ((hint_diff n).const_mul (r - 1)) hint_prod hpt).trans <|
        MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hconj
          (hDn_nn.mono fun _ hx ↦ Real.rpow_nonneg hx _)
          (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (by positivity) _) hDn_mem hSn_mem
      rw [integral_const_mul] at hI_le
      have hD_simp : (∫ x, (Dn x ^ (r / 2)) ^ (2 / r) ∂μ) ^ (1 / (2 / r)) =
          (∫ x, Dn x ∂μ) ^ (r / 2) := by
        have hae_D : (fun x ↦ (Dn x ^ (r / 2)) ^ (2 / r)) =ᵐ[μ] Dn := by
          filter_upwards [hDn_nn] with x hx
          rw [← Real.rpow_mul hx, show (r / 2) * (2 / r) = 1 by field_simp [hr₀.ne'], Real.rpow_one]
        rw [integral_congr_ae hae_D, one_div_div]
      have hS_le : (∫ x, (Sn x ^ (r * (2 - r) / 2)) ^ (2 / (2 - r)) ∂μ) ^
          (1 / (2 / (2 - r))) ≤ K ^ (r * (2 - r) / 2) := by
        have hae_S : (fun x ↦ (Sn x ^ (r * (2 - r) / 2)) ^ (2 / (2 - r))) =ᵐ[μ]
            fun x ↦ ‖hSn_mem0.toLp Sn x‖ ^ r := by
          filter_upwards [hSn_mem0.coeFn_toLp] with x hx
          have hSn_nn : 0 ≤ Sn x := add_nonneg (norm_nonneg _) (norm_nonneg _)
          rw [← Real.rpow_mul hSn_nn,
            show (r * (2 - r) / 2) * (2 / (2 - r)) = r by field_simp [hr2_pos.ne'], hx,
            Real.norm_of_nonneg hSn_nn]
        have hint_S := MeasureTheory.Lp.integral_norm_rpow_eq_norm_rpow hp0 ENNReal.ofReal_ne_top
          (hSn_mem0.toLp Sn)
        rw [ENNReal.toReal_ofReal hr₀.le] at hint_S
        rw [integral_congr_ae hae_S, hint_S, one_div_div,
          ← Real.rpow_mul (norm_nonneg _), show r * ((2 - r) / 2) = r * (2 - r) / 2 by ring]
        have hSn_norm : ‖hSn_mem0.toLp Sn‖ ≤ K := by
          let Fn_norm : Lp ℝ (ENNReal.ofReal r) μ := (Lp.memLp (F n)).norm.toLp (fun x ↦ ‖F n x‖)
          let F₀_norm : Lp ℝ (ENNReal.ofReal r) μ := (Lp.memLp F₀).norm.toLp (fun x ↦ ‖F₀ x‖)
          have hFn_norm : ‖Fn_norm‖ = ‖F n‖ := by
            rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable (F n)), ← Lp.norm_def]
          have hF₀_norm : ‖F₀_norm‖ = ‖F₀‖ := by
            rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable F₀), ← Lp.norm_def]
          have hle_lp : ‖hSn_mem0.toLp Sn‖ ≤ ‖Fn_norm + F₀_norm‖ := by
            refine Lp.norm_le_norm_of_ae_le ?_
            filter_upwards [hSn_mem0.coeFn_toLp, (Lp.memLp (F n)).norm.coeFn_toLp,
              (Lp.memLp F₀).norm.coeFn_toLp, Lp.coeFn_add Fn_norm F₀_norm] with x h1 h2 h3 h4
            rw [h1, h4, Pi.add_apply, h2, h3]
          have htri : ‖hSn_mem0.toLp Sn‖ ≤ ‖F n‖ + ‖F₀‖ :=
            hle_lp.trans ((norm_add_le Fn_norm F₀_norm).trans_eq
              (congrArg₂ (· + ·) hFn_norm hF₀_norm))
          have hFn_le : ‖F n‖ ≤ max C 0 :=
            (hC (F n) (mem_range_self n)).trans (le_max_left C 0)
          linarith
        exact Real.rpow_le_rpow (norm_nonneg _) hSn_norm hexp_pos.le
      rw [hD_simp] at hI_le
      have hprod_le : (r - 1) * ∫ x, ‖F n x - F₀ x‖ ^ r ∂μ ≤
          (∫ x, Dn x ∂μ) ^ (r / 2) * K ^ (r * (2 - r) / 2) :=
        hI_le.trans (mul_le_mul_of_nonneg_left hS_le
          (Real.rpow_nonneg (integral_nonneg_of_ae hDn_nn) _))
      calc ∫ x, ‖F n x - F₀ x‖ ^ r ∂μ
          = (r - 1)⁻¹ * ((r - 1) * ∫ x, ‖F n x - F₀ x‖ ^ r ∂μ) := by
              rw [inv_mul_cancel_left₀ hr1_pos.ne']
        _ ≤ (r - 1)⁻¹ * ((∫ x, Dn x ∂μ) ^ (r / 2) * K ^ (r * (2 - r) / 2)) :=
              mul_le_mul_of_nonneg_left hprod_le (inv_nonneg.mpr hr1_pos.le)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm_lim :=
    ((Real.continuousAt_rpow_const 0 (1 / r) (Or.inr (one_div_pos.mpr hr₀).le)).tendsto).comp
      hrpow_zero
  simp only [Real.zero_rpow (one_div_pos.mpr hr₀).ne'] at hnorm_lim
  refine hnorm_lim.congr fun n ↦ ?_
  dsimp only [Function.comp_def]
  rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hr₀.ne', Real.rpow_one]

end PLaplaceFluxLp

/-! ### Scalar signed-power Nemytskii operator (`|s| ^ (θ - 2) * s`) -/

section SignedPowerLp

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

private lemma real_inner_eq_mul (a b : ℝ) : ⟪a, b⟫_ℝ = a * b := by
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

/-- Scalar signed-power Nemytskii operator `u ↦ (x ↦ |u x| ^ (θ - 2) * u x)` from `L^θ(μ; ℝ)`
into `L^{θ'}(μ; ℝ)` for `1 < θ`. -/
def signedPowerLp {θ : ℝ} (hθ : 1 < θ) (u : Lp ℝ (ENNReal.ofReal θ) μ) :
    Lp ℝ (ENNReal.ofReal (Real.conjExponent θ)) μ :=
  pLaplaceFluxLp hθ u

/-- Definitional specialization of `signedPowerLp` to `pLaplaceFluxLp (E := ℝ)`. -/
theorem signedPowerLp_def {θ : ℝ} (hθ : 1 < θ) (u : Lp ℝ (ENNReal.ofReal θ) μ) :
    signedPowerLp hθ u = pLaplaceFluxLp hθ u := by rfl

@[simp]
theorem signedPowerLp_zero {θ : ℝ} (hθ : 1 < θ) :
    signedPowerLp hθ (0 : Lp ℝ (ENNReal.ofReal θ) μ) = 0 :=
  pLaplaceFluxLp_zero hθ

/-- Almost-everywhere evaluation `signedPowerLp hθ u =ᵐ[μ] fun x ↦ |u x| ^ (θ - 2) * u x`. -/
theorem signedPowerLp_ae_eq {θ : ℝ} (hθ : 1 < θ) (u : Lp ℝ (ENNReal.ofReal θ) μ) :
    signedPowerLp hθ u =ᵐ[μ] fun x ↦ |u x| ^ (θ - 2) * u x := by
  filter_upwards [pLaplaceFluxLp_ae_eq hθ u] with x hx
  rw [signedPowerLp_def, hx, TauCeti.PDE.pLaplaceVec_def, Real.norm_eq_abs, smul_eq_mul]

/-- Exact `L^{θ'}` norm identity `‖signedPowerLp hθ u‖ = ‖u‖ ^ (θ - 1)` for `1 < θ`. -/
theorem norm_signedPowerLp {θ : ℝ} (hθ : 1 < θ) (u : Lp ℝ (ENNReal.ofReal θ) μ) :
    ‖signedPowerLp hθ u‖ = ‖u‖ ^ (θ - 1) :=
  norm_pLaplaceFluxLp hθ u

/-- Norm-to-norm continuity of `signedPowerLp : L^θ(μ; ℝ) → L^{θ'}(μ; ℝ)` for `1 < θ`. -/
theorem continuous_signedPowerLp {θ : ℝ} (hθ : 1 < θ)
    [Fact (1 ≤ ENNReal.ofReal θ)] [Fact (1 ≤ ENNReal.ofReal (Real.conjExponent θ))] :
    Continuous (signedPowerLp (μ := μ) hθ) :=
  continuous_pLaplaceFluxLp hθ

/-- Integrability of `x ↦ signedPowerLp hθ u x * v x` for `u, v ∈ L^θ(μ; ℝ)`. -/
theorem integrable_signedPowerLp_mul {θ : ℝ} (hθ : 1 < θ)
    (u v : Lp ℝ (ENNReal.ofReal θ) μ) :
    Integrable (fun x ↦ signedPowerLp hθ u x * v x) μ := by
  simpa only [signedPowerLp_def, real_inner_eq_mul] using integrable_inner_pLaplaceFluxLp hθ u v

/-- Hölder bound `|∫ x, signedPowerLp hθ u x * v x ∂μ| ≤ ‖u‖ ^ (θ - 1) * ‖v‖` for `1 < θ`. -/
theorem abs_integral_signedPowerLp_mul_le {θ : ℝ} (hθ : 1 < θ)
    (u v : Lp ℝ (ENNReal.ofReal θ) μ) :
    |∫ x, signedPowerLp hθ u x * v x ∂μ| ≤ ‖u‖ ^ (θ - 1) * ‖v‖ := by
  simpa only [signedPowerLp_def, real_inner_eq_mul] using
    abs_integral_inner_pLaplaceFluxLp_le hθ u v

/-- Diagonal energy identity `∫ x, signedPowerLp hθ u x * u x ∂μ = ‖u‖ ^ θ` for `1 < θ`. -/
theorem integral_signedPowerLp_mul_self {θ : ℝ} (hθ : 1 < θ)
    (u : Lp ℝ (ENNReal.ofReal θ) μ) :
    ∫ x, signedPowerLp hθ u x * u x ∂μ = ‖u‖ ^ θ := by
  simpa only [signedPowerLp_def, real_inner_eq_mul] using integral_inner_pLaplaceFluxLp_self hθ u

/-- Monotonicity `0 ≤ ∫ x, (signedPowerLp hθ u x - signedPowerLp hθ v x) * (u x - v x) ∂μ`
for `1 < θ`. -/
theorem integral_signedPowerLp_sub_mul_nonneg {θ : ℝ} (hθ : 1 < θ)
    (u v : Lp ℝ (ENNReal.ofReal θ) μ) :
    0 ≤ ∫ x, (signedPowerLp hθ u x - signedPowerLp hθ v x) * (u x - v x) ∂μ := by
  simpa only [signedPowerLp_def, real_inner_eq_mul] using
    integral_inner_pLaplaceFluxLp_sub_nonneg hθ u v

end SignedPowerLp

/-! ### Carathéodory Robin boundary kernels `H(l)` and power-law model -/

section RobinBoundaryKernel

variable {α : Type*} [MeasurableSpace α]

/-- Carathéodory boundary nonlinearity hypotheses `H(l)` on `(α, ν)` with growth exponent `p` and
equilibrium threshold `b : ℝ`:
1. `x ↦ l x s` is `ν`-a.e. strongly measurable for every `s : ℝ`;
2. `s ↦ l x s` is continuous for `ν`-a.e. `x`;
3. `|l x s| ≤ a_l x + b_l * (1 + |s| ^ (p - 1))` for `ν`-a.e. `x` and all `s : ℝ`, with
   `0 ≤ a_l` `ν`-a.e., `a_l ∈ L^{p'}(ν)`, and `0 < b_l`;
4. `s ↦ l x s` is nondecreasing for `ν`-a.e. `x`;
5. `l x s = 0 ↔ s = b` for `ν`-a.e. `x` and all `s : ℝ`. -/
def IsRobinBoundaryKernel (ν : Measure α) (p b : ℝ) (l : α → ℝ → ℝ) : Prop :=
  (∀ s : ℝ, AEStronglyMeasurable (fun x ↦ l x s) ν) ∧
    (∀ᵐ x ∂ν, Continuous (fun s ↦ l x s)) ∧
    (∃ a_l : α → ℝ, MemLp a_l (ENNReal.ofReal (Real.conjExponent p)) ν ∧
      (∀ᵐ x ∂ν, 0 ≤ a_l x) ∧
      ∃ b_l : ℝ, 0 < b_l ∧
        ∀ᵐ x ∂ν, ∀ s : ℝ, |l x s| ≤ a_l x + b_l * (1 + |s| ^ (p - 1))) ∧
    (∀ᵐ x ∂ν, Monotone (fun s ↦ l x s)) ∧
    (∀ᵐ x ∂ν, ∀ s : ℝ, l x s = 0 ↔ s = b)

/-- Definitional expansion of `IsRobinBoundaryKernel`. -/
theorem isRobinBoundaryKernel_def (ν : Measure α) (p b : ℝ) (l : α → ℝ → ℝ) :
    IsRobinBoundaryKernel ν p b l =
      ((∀ s : ℝ, AEStronglyMeasurable (fun x ↦ l x s) ν) ∧
        (∀ᵐ x ∂ν, Continuous (fun s ↦ l x s)) ∧
        (∃ a_l : α → ℝ, MemLp a_l (ENNReal.ofReal (Real.conjExponent p)) ν ∧
          (∀ᵐ x ∂ν, 0 ≤ a_l x) ∧
          ∃ b_l : ℝ, 0 < b_l ∧
            ∀ᵐ x ∂ν, ∀ s : ℝ, |l x s| ≤ a_l x + b_l * (1 + |s| ^ (p - 1))) ∧
        (∀ᵐ x ∂ν, Monotone (fun s ↦ l x s)) ∧
        (∀ᵐ x ∂ν, ∀ s : ℝ, l x s = 0 ↔ s = b)) := by rfl

@[grind =]
theorem isRobinBoundaryKernel_iff {ν : Measure α} {p b : ℝ} {l : α → ℝ → ℝ} :
    IsRobinBoundaryKernel ν p b l ↔
      (∀ s : ℝ, AEStronglyMeasurable (fun x ↦ l x s) ν) ∧
        (∀ᵐ x ∂ν, Continuous (fun s ↦ l x s)) ∧
        (∃ a_l : α → ℝ, MemLp a_l (ENNReal.ofReal (Real.conjExponent p)) ν ∧
          (∀ᵐ x ∂ν, 0 ≤ a_l x) ∧
          ∃ b_l : ℝ, 0 < b_l ∧
            ∀ᵐ x ∂ν, ∀ s : ℝ, |l x s| ≤ a_l x + b_l * (1 + |s| ^ (p - 1))) ∧
        (∀ᵐ x ∂ν, Monotone (fun s ↦ l x s)) ∧
        (∀ᵐ x ∂ν, ∀ s : ℝ, l x s = 0 ↔ s = b) := by rfl

/-- At `ν`-a.e. boundary point `x`, a Robin boundary kernel vanishes at the equilibrium
value `b`. -/
theorem robinBoundaryKernel_apply_eq_zero {ν : Measure α} {p b : ℝ} {l : α → ℝ → ℝ}
    (hl : IsRobinBoundaryKernel ν p b l) :
    ∀ᵐ x ∂ν, l x b = 0 :=
  hl.2.2.2.2.mono fun _ hzero ↦ (hzero b).mpr rfl

/-- Monotonicity product inequality `0 ≤ (l x s₁ - l x s₂) * (s₁ - s₂)` for `ν`-a.e. `x` and all
`s₁, s₂ : ℝ`. -/
theorem robinBoundaryKernel_sub_mul_nonneg {ν : Measure α} {p b : ℝ} {l : α → ℝ → ℝ}
    (hl : IsRobinBoundaryKernel ν p b l) :
    ∀ᵐ x ∂ν, ∀ s₁ s₂ : ℝ, 0 ≤ (l x s₁ - l x s₂) * (s₁ - s₂) := by
  filter_upwards [hl.2.2.2.1] with x hmono s₁ s₂
  rcases le_total s₂ s₁ with hle | hge
  · exact mul_nonneg (sub_nonneg.mpr (hmono hle)) (sub_nonneg.mpr hle)
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hmono hge)) (sub_nonpos.mpr hge)

/-- For a Robin boundary kernel with equilibrium threshold `b`, `0 < l x s` whenever `b < s` at
`ν`-a.e. boundary point `x`. -/
theorem robinBoundaryKernel_pos_of_gt {ν : Measure α} {p b : ℝ} {l : α → ℝ → ℝ}
    (hl : IsRobinBoundaryKernel ν p b l) :
    ∀ᵐ x ∂ν, ∀ s : ℝ, b < s → 0 < l x s := by
  filter_upwards [hl.2.2.2.1, hl.2.2.2.2] with x hmono hzero s hbs
  have hlb : l x b = 0 := (hzero b).mpr rfl
  have hge : 0 ≤ l x s := hlb ▸ hmono hbs.le
  have hne : l x s ≠ 0 := fun h0 ↦ hbs.ne' ((hzero s).mp h0)
  exact lt_of_le_of_ne hge hne.symm

/-- For a Robin boundary kernel with equilibrium threshold `b`, `l x s < 0` whenever `s < b` at
`ν`-a.e. boundary point `x`. -/
theorem robinBoundaryKernel_neg_of_lt {ν : Measure α} {p b : ℝ} {l : α → ℝ → ℝ}
    (hl : IsRobinBoundaryKernel ν p b l) :
    ∀ᵐ x ∂ν, ∀ s : ℝ, s < b → l x s < 0 := by
  filter_upwards [hl.2.2.2.1, hl.2.2.2.2] with x hmono hzero s hsb
  have hlb : l x b = 0 := (hzero b).mpr rfl
  have hle : l x s ≤ 0 := hlb ▸ hmono hsb.le
  have hne : l x s ≠ 0 := fun h0 ↦ hsb.ne ((hzero s).mp h0)
  exact lt_of_le_of_ne hle hne

private lemma aestronglyMeasurable_caratheodory {ν : Measure α} {l : α → ℝ → ℝ}
    (hmeas : ∀ s : ℝ, AEStronglyMeasurable (fun x ↦ l x s) ν)
    (hcont : ∀ᵐ x ∂ν, Continuous (fun s ↦ l x s))
    {w : α → ℝ} (hw : AEStronglyMeasurable w ν) :
    AEStronglyMeasurable (fun x ↦ l x (w x)) ν := by
  let w' : α → ℝ := hw.mk w
  have hw'_meas : Measurable w' := hw.stronglyMeasurable_mk.measurable
  let φ : ℕ → SimpleFunc α ℝ :=
    SimpleFunc.approxOn w' hw'_meas univ (0 : ℝ) (mem_univ 0)
  have hφ_meas (n : ℕ) : AEStronglyMeasurable (fun x ↦ l x (φ n x)) ν := by
    have heq : (fun x ↦ l x (φ n x)) =
        ∑ s ∈ (φ n).range, ((φ n) ⁻¹' {s}).indicator (fun y ↦ l y s) := by
      ext x
      rw [Finset.sum_apply, Finset.sum_eq_single (φ n x)]
      · simp
      · intro s _ hs
        exact indicator_of_notMem (by simpa [mem_preimage, mem_singleton_iff] using hs.symm) _
      · intro hnot
        exact absurd ((φ n).mem_range_self x) hnot
    rw [heq]
    exact Finset.aestronglyMeasurable_sum (φ n).range fun s _ ↦
      (hmeas s).indicator ((φ n).measurableSet_fiber s)
  refine aestronglyMeasurable_of_tendsto_ae atTop hφ_meas ?_
  filter_upwards [hcont, hw.ae_eq_mk] with x hx_cont hwx
  have happrox : Tendsto (fun n ↦ φ n x) atTop (𝓝 (w' x)) :=
    SimpleFunc.tendsto_approxOn hw'_meas (mem_univ (0 : ℝ)) (by simp)
  rw [hwx]
  exact (hx_cont.tendsto (w' x)).comp happrox

private lemma memLp_robinKernel {ν : Measure α} [IsFiniteMeasure ν] {p b : ℝ} (hp : 1 < p)
    {l : α → ℝ → ℝ} (hl : IsRobinBoundaryKernel ν p b l) (w : Lp ℝ (ENNReal.ofReal p) ν) :
    MemLp (fun x ↦ l x (w x)) (ENNReal.ofReal (Real.conjExponent p)) ν := by
  obtain ⟨a_l, ha_mem, _, b_l, hb_pos, hbound⟩ := hl.2.2.1
  have hmeas := aestronglyMeasurable_caratheodory hl.1 hl.2.1 (Lp.aestronglyMeasurable w)
  have hmaj_mem : MemLp (fun x ↦ a_l x + b_l * (1 + ‖w x‖ ^ (p - 1)))
      (ENNReal.ofReal (Real.conjExponent p)) ν :=
    ha_mem.add (((memLp_const (1 : ℝ)).add
      (memLp_rpow_sub_one_of_memLp hp (Lp.memLp w))).const_mul b_l)
  refine hmaj_mem.mono' hmeas ?_
  filter_upwards [hbound] with x hx
  simpa only [Real.norm_eq_abs] using hx (w x)

/-- Nemytskii operator `w ↦ (x ↦ l x (w x))` from `L^p(ν; ℝ)` into `L^{p'}(ν; ℝ)` induced by a
Carathéodory Robin boundary kernel on a finite measure space `(α, ν)` for `1 < p`. -/
def robinNemytskiiLp {ν : Measure α} [IsFiniteMeasure ν] {p b : ℝ} (hp : 1 < p)
    {l : α → ℝ → ℝ} (hl : IsRobinBoundaryKernel ν p b l)
    (w : Lp ℝ (ENNReal.ofReal p) ν) : Lp ℝ (ENNReal.ofReal (Real.conjExponent p)) ν :=
  (memLp_robinKernel hp hl w).toLp (fun x ↦ l x (w x))

/-- Almost-everywhere evaluation `robinNemytskiiLp hp hl w =ᵐ[ν] fun x ↦ l x (w x)`. -/
theorem robinNemytskiiLp_ae_eq {ν : Measure α} [IsFiniteMeasure ν] {p b : ℝ} (hp : 1 < p)
    {l : α → ℝ → ℝ} (hl : IsRobinBoundaryKernel ν p b l)
    (w : Lp ℝ (ENNReal.ofReal p) ν) :
    robinNemytskiiLp hp hl w =ᵐ[ν] fun x ↦ l x (w x) :=
  (memLp_robinKernel hp hl w).coeFn_toLp

/-- Polynomial `L^{p'}` growth bound `‖robinNemytskiiLp hp hl w‖ ≤ C₀ + C₁ * ‖w‖ ^ (p - 1)` on a
finite measure space for `1 < p`. -/
theorem exists_norm_robinNemytskiiLp_le {ν : Measure α} [IsFiniteMeasure ν] {p b : ℝ}
    (hp : 1 < p) {l : α → ℝ → ℝ} (hl : IsRobinBoundaryKernel ν p b l) :
    ∃ C₀ C₁ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧
      ∀ w : Lp ℝ (ENNReal.ofReal p) ν,
        ‖robinNemytskiiLp hp hl w‖ ≤ C₀ + C₁ * ‖w‖ ^ (p - 1) := by
  have := fact_one_le_ofReal (Real.HolderConjugate.conjExponent hp).symm.lt.le
  obtain ⟨a_l, ha_mem, ha_nn, b_l, hb_pos, hbound⟩ := hl.2.2.1
  let A : Lp ℝ (ENNReal.ofReal (Real.conjExponent p)) ν := ha_mem.toLp a_l
  let oneLp : Lp ℝ (ENNReal.ofReal (Real.conjExponent p)) ν :=
    (memLp_const (1 : ℝ)).toLp (fun _ ↦ 1)
  refine ⟨‖A‖ + b_l * ‖oneLp‖, b_l, by positivity, hb_pos.le, fun w ↦ ?_⟩
  let Wpow : Lp ℝ (ENNReal.ofReal (Real.conjExponent p)) ν :=
    signedPowerLp hp ((Lp.memLp w).norm.toLp fun x ↦ ‖w x‖)
  have hWpow_norm : ‖Wpow‖ = ‖w‖ ^ (p - 1) := by
    rw [norm_signedPowerLp hp, Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable w),
      ← Lp.norm_def]
  have hWpow_ae : Wpow =ᵐ[ν] fun x ↦ |w x| ^ (p - 1) := by
    filter_upwards [signedPowerLp_ae_eq hp ((Lp.memLp w).norm.toLp fun x ↦ ‖w x‖),
      (Lp.memLp w).norm.coeFn_toLp] with x hx₁ hx₂
    rw [hx₁, hx₂, Real.norm_eq_abs, abs_abs]
    rcases eq_or_ne |w x| 0 with h0 | hne
    · rw [h0, mul_zero, Real.zero_rpow (sub_ne_zero.mpr hp.ne')]
    · rw [← Real.rpow_add_one hne (p - 2)]; congr 1; ring
  have hle_lp : ‖robinNemytskiiLp hp hl w‖ ≤ ‖(A + b_l • oneLp) + b_l • Wpow‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [robinNemytskiiLp_ae_eq hp hl w, hbound, ha_nn, ha_mem.coeFn_toLp,
      (memLp_const (1 : ℝ)).coeFn_toLp, hWpow_ae,
      Lp.coeFn_add (A + b_l • oneLp) (b_l • Wpow), Lp.coeFn_add A (b_l • oneLp),
      Lp.coeFn_smul b_l oneLp, Lp.coeFn_smul b_l Wpow] with x hlw hbx hax hAx hone hWx hadd₁
      hadd₂ hsm₁ hsm₂
    rw [hlw, Real.norm_eq_abs, hadd₁, Pi.add_apply, hadd₂, Pi.add_apply, hsm₁, hsm₂,
      Pi.smul_apply, Pi.smul_apply, hAx, hone, hWx, smul_eq_mul, smul_eq_mul]
    have hrhs_nn : 0 ≤ (a_l x + b_l * 1) + b_l * |w x| ^ (p - 1) := by positivity
    rw [Real.norm_of_nonneg hrhs_nn]
    linarith [hbx (w x)]
  calc ‖robinNemytskiiLp hp hl w‖
      ≤ ‖(A + b_l • oneLp) + b_l • Wpow‖ := hle_lp
    _ ≤ ‖A + b_l • oneLp‖ + ‖b_l • Wpow‖ := norm_add_le _ _
    _ ≤ (‖A‖ + ‖b_l • oneLp‖) + ‖b_l • Wpow‖ := by gcongr; exact norm_add_le _ _
    _ = (‖A‖ + b_l * ‖oneLp‖) + b_l * ‖w‖ ^ (p - 1) := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hb_pos.le, hWpow_norm]

/-- Norm-to-norm continuity of `robinNemytskiiLp : L^p(ν; ℝ) → L^{p'}(ν; ℝ)` on a finite measure
space for `1 < p`. -/
theorem continuous_robinNemytskiiLp {ν : Measure α} [IsFiniteMeasure ν] {p b : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal (Real.conjExponent p))]
    {l : α → ℝ → ℝ} (hl : IsRobinBoundaryKernel ν p b l) :
    Continuous (robinNemytskiiLp hp hl) := by
  obtain ⟨a_l, ha_mem, ha_nn, b_l, hb_pos, hbound⟩ := hl.2.2.1
  refine SeqContinuous.continuous fun w w₀ hw ↦ ?_
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  refine Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨φ, M, hφ, hM_mem, hM_nn, hw_le, hw₀_le, hae_lim⟩ :=
    exists_subseq_ae_tendsto_and_memLp_bound hp.le (hw.comp hns)
  refine ⟨φ, ?_⟩
  let B : α → ℝ := fun x ↦ a_l x + b_l * (1 + ‖M x‖ ^ (p - 1))
  have hB_mem : MemLp B (ENNReal.ofReal (Real.conjExponent p)) ν :=
    ha_mem.add (((memLp_const (1 : ℝ)).add
      (memLp_rpow_sub_one_of_memLp hp hM_mem)).const_mul b_l)
  refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto ENNReal.ofReal_ne_top
    (Eventually.of_forall fun j ↦ Lp.aestronglyMeasurable _) hB_mem (C := 2)
    (Eventually.of_forall fun j ↦ ?_) ?_
  · filter_upwards [robinNemytskiiLp_ae_eq hp hl (w (ns (φ j))), robinNemytskiiLp_ae_eq hp hl w₀,
      hbound, ha_nn, hw_le j, hw₀_le, hM_nn] with x h1 h2 hbx hax hwj hw0 hMx
    have hp₁ : 0 ≤ p - 1 := (sub_pos.mpr hp).le
    have hB_nn : 0 ≤ B x := by
      dsimp only [B]; positivity
    have hj_le : |l x (w (ns (φ j)) x)| ≤ B x := by
      refine (hbx _).trans ?_
      dsimp only [B]
      rw [Real.norm_of_nonneg hMx]
      have hpow : |w (ns (φ j)) x| ^ (p - 1) ≤ M x ^ (p - 1) :=
        Real.rpow_le_rpow (abs_nonneg _)
          (by simpa only [Function.comp_def, Real.norm_eq_abs] using hwj) hp₁
      nlinarith [hb_pos]
    have h0_le : |l x (w₀ x)| ≤ B x := by
      refine (hbx _).trans ?_
      dsimp only [B]
      rw [Real.norm_of_nonneg hMx]
      have hpow : |w₀ x| ^ (p - 1) ≤ M x ^ (p - 1) :=
        Real.rpow_le_rpow (abs_nonneg _) (by simpa only [Real.norm_eq_abs] using hw0) hp₁
      nlinarith [hb_pos]
    have hreal : ‖robinNemytskiiLp hp hl (w (ns (φ j))) x - robinNemytskiiLp hp hl w₀ x‖ ≤
        2 * ‖B x‖ := by
      rw [h1, h2, Real.norm_eq_abs, Real.norm_of_nonneg hB_nn]
      linarith [abs_sub (l x (w (ns (φ j)) x)) (l x (w₀ x))]
    have hofReal := ENNReal.ofReal_le_ofReal hreal
    rwa [ofReal_norm, ENNReal.ofReal_mul zero_le_two, ofReal_norm, ENNReal.ofReal_ofNat] at hofReal
  · filter_upwards [ae_all_iff.mpr fun j ↦ robinNemytskiiLp_ae_eq hp hl (w (ns (φ j))),
      robinNemytskiiLp_ae_eq hp hl w₀, hl.2.1, hae_lim] with x h1 h2 hx_cont hlim
    have hcont := (hx_cont.tendsto (w₀ x)).comp hlim
    exact (hcont.congr fun j ↦ (h1 j).symm).trans (by rw [h2])

/-- Integrability of `x ↦ robinNemytskiiLp hp hl w x * v x` on a finite measure space for `1 < p`
and `w, v ∈ L^p(ν; ℝ)`. -/
theorem integrable_robinNemytskiiLp_mul {ν : Measure α} [IsFiniteMeasure ν] {p b : ℝ}
    (hp : 1 < p) {l : α → ℝ → ℝ} (hl : IsRobinBoundaryKernel ν p b l)
    (w v : Lp ℝ (ENNReal.ofReal p) ν) :
    Integrable (fun x ↦ robinNemytskiiLp hp hl w x * v x) ν := by
  have := (Real.HolderConjugate.conjExponent hp).ennrealOfReal.symm
  exact (Lp.memLp (robinNemytskiiLp hp hl w)).integrable_mul (Lp.memLp v)

/-- Hölder bound `|∫ x, robinNemytskiiLp hp hl w x * v x ∂ν| ≤ ‖robinNemytskiiLp hp hl w‖ * ‖v‖`
on a finite measure space for `1 < p`. -/
theorem abs_integral_robinNemytskiiLp_mul_le {ν : Measure α} [IsFiniteMeasure ν] {p b : ℝ}
    (hp : 1 < p) {l : α → ℝ → ℝ} (hl : IsRobinBoundaryKernel ν p b l)
    (w v : Lp ℝ (ENNReal.ofReal p) ν) :
    |∫ x, robinNemytskiiLp hp hl w x * v x ∂ν| ≤ ‖robinNemytskiiLp hp hl w‖ * ‖v‖ := by
  have := (Real.HolderConjugate.conjExponent hp).ennrealOfReal.symm
  have henorm := TauCeti.enorm_integral_mul_le (𝕜 := ℝ) (μ := ν)
    (p := ENNReal.ofReal (Real.conjExponent p)) (q := ENNReal.ofReal p)
    (u := robinNemytskiiLp hp hl w) (v := v)
  have hfin : eLpNorm (robinNemytskiiLp hp hl w) (ENNReal.ofReal (Real.conjExponent p)) ν *
      eLpNorm v (ENNReal.ofReal p) ν ≠ ∞ :=
    ENNReal.mul_ne_top (Lp.eLpNorm_lt_top _).ne (Lp.eLpNorm_lt_top v).ne
  have hreal := ENNReal.toReal_mono hfin henorm
  rw [ENNReal.toReal_mul, ← Lp.norm_def, ← Lp.norm_def] at hreal
  simpa only [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] using hreal

/-- Monotonicity `0 ≤ ∫ x, (robinNemytskiiLp hp hl w₁ x - robinNemytskiiLp hp hl w₂ x) *
(w₁ x - w₂ x) ∂ν` on a finite measure space for `1 < p`. -/
theorem integral_robinNemytskiiLp_sub_mul_nonneg {ν : Measure α} [IsFiniteMeasure ν] {p b : ℝ}
    (hp : 1 < p) {l : α → ℝ → ℝ} (hl : IsRobinBoundaryKernel ν p b l)
    (w₁ w₂ : Lp ℝ (ENNReal.ofReal p) ν) :
    0 ≤ ∫ x, (robinNemytskiiLp hp hl w₁ x - robinNemytskiiLp hp hl w₂ x) * (w₁ x - w₂ x) ∂ν := by
  refine integral_nonneg_of_ae ?_
  filter_upwards [robinNemytskiiLp_ae_eq hp hl w₁, robinNemytskiiLp_ae_eq hp hl w₂,
    hl.2.2.2.1] with x h1 h2 hmono
  rw [h1, h2]
  rcases le_total (w₂ x) (w₁ x) with hle | hge
  · exact mul_nonneg (sub_nonneg.mpr (hmono hle)) (sub_nonneg.mpr hle)
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hmono hge)) (sub_nonpos.mpr hge)

end RobinBoundaryKernel

section PowerRobinKernel

/-- Concrete power-law Robin boundary kernel
`l(x, s) = ω(x) * sgn(s - b) * |s - b| ^ (p - 1)`. -/
def powerRobinKernel {α : Type*} (ω : α → ℝ) (b p : ℝ) (x : α) (s : ℝ) : ℝ :=
  ω x * TauCeti.realSign (s - b) * |s - b| ^ (p - 1)

/-- Definitional formula for `powerRobinKernel`. -/
theorem powerRobinKernel_def {α : Type*} (ω : α → ℝ) (b p : ℝ) :
    powerRobinKernel ω b p = fun x s ↦ ω x * TauCeti.realSign (s - b) * |s - b| ^ (p - 1) := by
  rfl

@[simp]
theorem powerRobinKernel_apply {α : Type*} (ω : α → ℝ) (b p : ℝ) (x : α) (s : ℝ) :
    powerRobinKernel ω b p x s = ω x * TauCeti.realSign (s - b) * |s - b| ^ (p - 1) := by
  rfl

private lemma realSign_mul_abs_rpow_eq_pLaplaceVec {p : ℝ} (hp : 1 < p) (t : ℝ) :
    TauCeti.realSign t * |t| ^ (p - 1) = TauCeti.PDE.pLaplaceVec (E := ℝ) p t := by
  rw [TauCeti.PDE.pLaplaceVec_def, Real.norm_eq_abs, smul_eq_mul]
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hpos : 0 < |t| := abs_pos.mpr ht.ne
    have hpow : |t| ^ (p - 1) = |t| ^ (p - 2) * |t| := by
      rw [← Real.rpow_add_one hpos.ne' (p - 2)]; congr 1; ring
    rw [TauCeti.realSign_of_neg ht, hpow]
    have habs : |t| = -t := abs_of_neg ht
    linear_combination -(|t| ^ (p - 2) * habs)
  · simp [Real.zero_rpow (sub_ne_zero.mpr hp.ne')]
  · have hpos : 0 < |t| := abs_pos.mpr ht.ne'
    have hpow : |t| ^ (p - 1) = |t| ^ (p - 2) * |t| := by
      rw [← Real.rpow_add_one hpos.ne' (p - 2)]; congr 1; ring
    rw [TauCeti.realSign_of_pos ht, one_mul, hpow, abs_of_pos ht]

/-- For `1 < p`, any weight `ω ∈ L^∞(ν)` with `0 < ω` `ν`-a.e., and any threshold `b : ℝ`, the
power-law kernel `powerRobinKernel ω b p` satisfies all Robin boundary hypotheses `H(l)`. -/
theorem isRobinBoundaryKernel_powerRobinKernel {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {p : ℝ} (hp : 1 < p)
    {ω : α → ℝ} (hω_mem : MemLp ω ∞ ν) (hω_pos : ∀ᵐ x ∂ν, 0 < ω x) (b : ℝ) :
    IsRobinBoundaryKernel ν p b (powerRobinKernel ω b p) := by
  have hp₁ : 0 < p - 1 := sub_pos.mpr hp
  have heq (x : α) (s : ℝ) :
      powerRobinKernel ω b p x s = ω x * TauCeti.PDE.pLaplaceVec (E := ℝ) p (s - b) := by
    rw [powerRobinKernel_apply, mul_assoc, realSign_mul_abs_rpow_eq_pLaplaceVec hp]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro s
    exact (hω_mem.aestronglyMeasurable.mul_const _).mul_const _
  · refine Eventually.of_forall fun x ↦ ?_
    simp_rw [heq x]
    exact continuous_const.mul
      ((TauCeti.PDE.continuous_pLaplaceVec hp).comp (continuous_id.sub continuous_const))
  · let W : Lp ℝ ∞ ν := hω_mem.toLp ω
    set M : ℝ := max ‖W‖ 1
    set B : ℝ := max |b| 1
    set C_b : ℝ := (2 : ℝ) ^ (p - 1) * B ^ (p - 1)
    refine ⟨0, MemLp.zero, Eventually.of_forall fun _ ↦ le_rfl, M * C_b, by positivity, ?_⟩
    filter_upwards [hω_mem.coeFn_toLp, MeasureTheory.Lp.ae_norm_le_norm_top W] with x hWx hWnorm s
    have hω_le : |ω x| ≤ M := by
      have h1 : |W x| ≤ ‖W‖ := by simpa only [Real.norm_eq_abs] using hWnorm
      exact (hWx ▸ h1).trans (le_max_left _ _)
    have hsb_le : |s - b| ^ (p - 1) ≤ C_b * (1 + |s| ^ (p - 1)) := by
      have htri : |s - b| ≤ 2 * max |s| B := by
        have h1 : |s - b| ≤ |s| + |b| := abs_sub s b
        have h2 : |b| ≤ B := le_max_left _ _
        linarith [le_max_left |s| B, le_max_right |s| B]
      have hmax_pow : (max |s| B) ^ (p - 1) ≤ B ^ (p - 1) * (1 + |s| ^ (p - 1)) := by
        have hB1 : 1 ≤ B ^ (p - 1) :=
          Real.one_le_rpow (le_max_right |b| 1) hp₁.le
        rcases max_cases |s| B with ⟨hm, -⟩ | ⟨hm, -⟩ <;> rw [hm]
        · calc |s| ^ (p - 1) ≤ B ^ (p - 1) * |s| ^ (p - 1) :=
                le_mul_of_one_le_left (Real.rpow_nonneg (abs_nonneg s) _) hB1
            _ ≤ B ^ (p - 1) * (1 + |s| ^ (p - 1)) := by
                gcongr; linarith
        · calc B ^ (p - 1) = B ^ (p - 1) * 1 := (mul_one _).symm
            _ ≤ B ^ (p - 1) * (1 + |s| ^ (p - 1)) := by
                gcongr; linarith [Real.rpow_nonneg (abs_nonneg s) (p - 1)]
      calc |s - b| ^ (p - 1)
          ≤ (2 * max |s| B) ^ (p - 1) := Real.rpow_le_rpow (abs_nonneg _) htri hp₁.le
        _ = (2 : ℝ) ^ (p - 1) * (max |s| B) ^ (p - 1) :=
            Real.mul_rpow zero_le_two ((abs_nonneg s).trans (le_max_left _ _))
        _ ≤ (2 : ℝ) ^ (p - 1) * (B ^ (p - 1) * (1 + |s| ^ (p - 1))) :=
            mul_le_mul_of_nonneg_left hmax_pow (by positivity)
        _ = C_b * (1 + |s| ^ (p - 1)) := by dsimp only [C_b]; ring
    rw [Pi.zero_apply, zero_add, powerRobinKernel_apply, abs_mul, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    have hsign : |TauCeti.realSign (s - b)| ≤ 1 := TauCeti.abs_realSign_le_one (s - b)
    calc |ω x| * |TauCeti.realSign (s - b)| * |s - b| ^ (p - 1)
        ≤ M * 1 * (C_b * (1 + |s| ^ (p - 1))) := by
          refine mul_le_mul (mul_le_mul hω_le hsign (abs_nonneg _) (by positivity)) hsb_le
            (Real.rpow_nonneg (abs_nonneg _) _) (by positivity)
      _ = M * C_b * (1 + |s| ^ (p - 1)) := by ring
  · filter_upwards [hω_pos] with x hωx s₁ s₂ hs
    dsimp only
    rw [heq, heq]
    refine mul_le_mul_of_nonneg_left ?_ hωx.le
    rcases eq_or_lt_of_le hs with rfl | hlt
    · exact le_rfl
    · have hpos := TauCeti.PDE.inner_pLaplaceVec_sub_pos_of_ne (E := ℝ) hp
        (ξ := s₂ - b) (η := s₁ - b) (by linarith)
      rw [real_inner_eq_mul, show (s₂ - b) - (s₁ - b) = s₂ - s₁ by ring] at hpos
      have hsub_nn : 0 ≤ TauCeti.PDE.pLaplaceVec (E := ℝ) p (s₂ - b) -
          TauCeti.PDE.pLaplaceVec (E := ℝ) p (s₁ - b) :=
        nonneg_of_mul_nonneg_left hpos.le (sub_pos.mpr hlt)
      linarith
  · filter_upwards [hω_pos] with x hωx s
    rw [heq, mul_eq_zero, or_iff_right hωx.ne']
    constructor
    · intro h0
      by_contra hne
      have hnorm : ‖TauCeti.PDE.pLaplaceVec (E := ℝ) p (s - b)‖ = |s - b| ^ (p - 1) := by
        simpa only [Real.norm_eq_abs] using TauCeti.PDE.norm_pLaplaceVec (E := ℝ) hp (s - b)
      rw [h0, norm_zero] at hnorm
      exact (Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (p - 1)).ne hnorm
    · rintro rfl
      simp

end PowerRobinKernel

end Papers.arxiv_2309_08458

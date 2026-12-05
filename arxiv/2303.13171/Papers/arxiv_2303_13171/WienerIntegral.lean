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

public import Papers.arxiv_2303_13171.Basic
public import PaperLib.Probability.VariationalSPDE.Solution
public import Mathlib.Analysis.InnerProductSpace.l2Space

import PaperLib.Probability.VariationalSPDE.CylindricalAlgebra
import PaperLib.Probability.VariationalSPDE.CylindricalBdg
import PaperLib.Probability.VariationalSPDE.CylindricalDensity
import PaperLib.Probability.VariationalSPDE.CylindricalExistence
import PaperLib.Probability.VariationalSPDE.CylindricalIntegral

/-!
# Cylindrical Wiener Integrals and Doob Maximal Bounds on $\ell^2(\mathbb{R})$

This module constructs the canonical orthonormal Hilbert basis on $\ell^2(\mathbb{R})$, the
Hilbert–Schmidt diffusion operators $\sigma(s)$ and $\sigma^M(s)$, and the cylindrical Wiener
integrals $\int_0^t \sigma(s)\,\mathrm{d}W(s)$ and $\int_0^t \sigma^M(s)\,\mathrm{d}W(s)$ for
Łukasz Stępień, *Adaptive step-size control for global approximation of SDEs driven by countably
dimensional Wiener process* (`arXiv:2303.13171`, submitted 2023-03-23) under standard Lean axioms:

1. **Orthonormal Hilbert basis and Hilbert–Schmidt diffusion operators**: constructs
   `seqBasis : HilbertBasis ℕ ℝ SeqL2` and the Riesz-dual diffusion operators `diffOpInf` and
   `diffOp M`, proving Hilbert–Schmidt regularity, exact Hilbert–Schmidt norms, strong
   progressiveness, and $L^2([0, T])$ Bochner integrability under `DiffusionHypotheses`.
2. **Cylindrical stochastic integrals `wienerIntInf` and `wienerInt`**: constructs the
   $\ell^2(\mathbb{R})$-cylindrical Wiener integrals $\int_0^t \sigma(s)\,\mathrm{d}W(s)$ and
   $\int_0^t \sigma^M(s)\,\mathrm{d}W(s)$, proving sample-path continuity, stopped martingale
   structure, Doob $L^2$ maximal bounds (`integral_sq_sSup_wienerInt_le`,
   `integral_sq_sSup_wienerIntInf_le`, `integral_sq_sSup_wienerIntInf_sub_wienerInt_le`), and
   $L^2$ increment bounds (`integral_sq_wienerInt_sub_le`, `integral_sq_wienerIntInf_sub_le`).

## Main declarations

* `Papers.arxiv_2303_13171.seqBasis`, `Papers.arxiv_2303_13171.diffOpInf`,
  `Papers.arxiv_2303_13171.diffOp`, `Papers.arxiv_2303_13171.hilbertSchmidtNorm_diffOpInf`,
  `Papers.arxiv_2303_13171.hilbertSchmidtNorm_diffOp`,
  `Papers.arxiv_2303_13171.hilbertSchmidtNorm_diffOpInf_sub_diffOp`: canonical Hilbert basis on
  $\ell^2(\mathbb{R})$ and Hilbert–Schmidt diffusion operators.
* `Papers.arxiv_2303_13171.wienerIntInf`, `Papers.arxiv_2303_13171.wienerInt`,
  `Papers.arxiv_2303_13171.integral_sq_sSup_wienerInt_le`,
  `Papers.arxiv_2303_13171.integral_sq_sSup_wienerIntInf_le`,
  `Papers.arxiv_2303_13171.integral_sq_sSup_wienerIntInf_sub_wienerInt_le`,
  `Papers.arxiv_2303_13171.integral_sq_wienerInt_sub_le`,
  `Papers.arxiv_2303_13171.integral_sq_wienerIntInf_sub_le`: cylindrical Wiener integrals,
  Doob $L^2$ maximal bounds, and increment $L^2$ bounds.

## Source correspondence

* `main.tex` (`arXiv:2303.13171`, submitted 2023-03-23):
  * `\label{sec:preliminaries}`, `\label{findim_equation}`: `seqBasis`, `diffOpInf`, `diffOp`,
    `wienerIntInf`, `wienerInt`, `integral_sq_sSup_wienerInt_le`,
    `integral_sq_sSup_wienerIntInf_le`, `integral_sq_sSup_wienerIntInf_sub_wienerInt_le`,
    `integral_sq_wienerInt_sub_le`, `integral_sq_wienerIntInf_sub_le`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2303_13171

/-! ### Section 1: Orthonormal Hilbert basis on `SeqL2` and diffusion operators -/

section DiffusionOperators

private lemma orthonormal_lp_single :
    Orthonormal ℝ (fun k : ℕ ↦ lp.single 2 k (1 : ℝ)) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [lp.inner_single_left, lp.single_apply]
  simp [Pi.single_apply]

private lemma orthogonal_span_lp_single_eq_bot :
    (Submodule.span ℝ (Set.range fun k : ℕ ↦ lp.single 2 k (1 : ℝ)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro v hv
  ext k
  have hk : lp.single 2 k (1 : ℝ) ∈
      Submodule.span ℝ (Set.range fun j : ℕ ↦ lp.single 2 j (1 : ℝ)) :=
    Submodule.subset_span ⟨k, rfl⟩
  have h0 := Submodule.inner_right_of_mem_orthogonal hk hv
  simpa [lp.inner_single_left] using h0

/-- Canonical orthonormal Hilbert basis `(e_k)_{k ∈ ℕ}` of $\ell^2(\mathbb{R})$. -/
noncomputable def seqBasis : HilbertBasis ℕ ℝ SeqL2 :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_lp_single orthogonal_span_lp_single_eq_bot

/-- Evaluation of `seqBasis` at index `k`. -/
@[simp, grind =]
theorem seqBasis_apply (k : ℕ) : (seqBasis k : SeqL2) = lp.single 2 k (1 : ℝ) := by
  simp [seqBasis]

/-- Inner product with `seqBasis k` on the left extracts the `k`-th coordinate. -/
@[grind =]
theorem inner_seqBasis_left (k : ℕ) (v : SeqL2) : ⟪(seqBasis k : SeqL2), v⟫_ℝ = v k := by
  simp [lp.inner_single_left]

/-- Inner product with `seqBasis k` on the right extracts the `k`-th coordinate. -/
@[grind =]
theorem inner_seqBasis_right (v : SeqL2) (k : ℕ) : ⟪v, (seqBasis k : SeqL2)⟫_ℝ = v k := by
  rw [real_inner_comm, inner_seqBasis_left]

/-- Coordinate representation in `seqBasis` extracts the `k`-th entry. -/
@[simp, grind =]
theorem seqBasis_repr_apply (v : SeqL2) (k : ℕ) : seqBasis.repr v k = v k := by
  rw [HilbertBasis.repr_apply_apply, inner_seqBasis_left]

/-- Every Riesz functional `innerSL ℝ u` on $\ell^2(\mathbb{R})$ is Hilbert–Schmidt. -/
theorem isHilbertSchmidt_innerSL (u : SeqL2) : (innerSL ℝ u).IsHilbertSchmidt := by
  rw [(innerSL ℝ u).isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top seqBasis,
    ContinuousLinearMap.hilbertSchmidtEnergy_def]
  have hsum : Summable fun k : ℕ ↦ ‖u k‖ ^ 2 := by
    simpa using (memℓp_gen_iff (by norm_num)).mp (lp.memℓp u)
  have heq : (∑' k : ℕ, ‖(innerSL ℝ u) (seqBasis k)‖ₑ ^ 2) =
      ENNReal.ofReal (∑' k : ℕ, ‖u k‖ ^ 2) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum]
    refine tsum_congr fun k ↦ ?_
    rw [innerSL_apply_apply, inner_seqBasis_right, ← ofReal_norm,
      ← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [heq]
  exact ENNReal.ofReal_ne_top

/-- The Hilbert–Schmidt norm of `innerSL ℝ u` equals `‖u‖` on $\ell^2(\mathbb{R})$. -/
theorem hilbertSchmidtNorm_innerSL (u : SeqL2) :
    (innerSL ℝ u).hilbertSchmidtNorm = ‖u‖ := by
  have hhs := isHilbertSchmidt_innerSL u
  have hsq : (innerSL ℝ u).hilbertSchmidtNorm ^ 2 = ‖u‖ ^ 2 := by
    rw [← hhs.tsum_norm_sq_apply seqBasis, lp.norm_eq_tsum_rpow (by norm_num) u]
    have htwo : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    simp only [htwo]
    have hnn : 0 ≤ ∑' k : ℕ, ‖u k‖ ^ (2 : ℝ) := tsum_nonneg fun _ ↦ by positivity
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnn]
    have hone : (1 / (2 : ℝ)) * (2 : ℕ) = 1 := by norm_num
    rw [hone, Real.rpow_one]
    refine tsum_congr fun k ↦ ?_
    rw [innerSL_apply_apply, inner_seqBasis_right]
    simp [sq_abs]
  nlinarith [ContinuousLinearMap.hilbertSchmidtNorm_nonneg (innerSL ℝ u), norm_nonneg u]

/-- Infinite-dimensional diffusion operator $\sigma(s) \in L_2(\ell^2(\mathbb{R}), \mathbb{R})$
associated with `σ : ℝ → SeqL2`. -/
noncomputable def diffOpInf {Ω : Type*} (σ : ℝ → SeqL2) (s : ℝ≥0) (_ : Ω) : SeqL2 →L[ℝ] ℝ :=
  innerSL ℝ (σ (s : ℝ))

/-- Truncated diffusion operator
$\sigma^M(s) = \sigma(s) \circ P_M \in L_2(\ell^2(\mathbb{R}), \mathbb{R})$
retaining the first `M` coordinates. -/
noncomputable def diffOp {Ω : Type*} (M : ℕ) (σ : ℝ → SeqL2) (s : ℝ≥0) (_ : Ω) :
    SeqL2 →L[ℝ] ℝ :=
  innerSL ℝ (projL2 M (σ (s : ℝ)))

/-- Definitional expansion of `diffOpInf`. -/
theorem diffOpInf_def {Ω : Type*} (σ : ℝ → SeqL2) (s : ℝ≥0) (ω : Ω) :
    diffOpInf σ s ω = innerSL ℝ (σ (s : ℝ)) := by
  rw [diffOpInf]

/-- Definitional expansion of `diffOp`. -/
theorem diffOp_def {Ω : Type*} (M : ℕ) (σ : ℝ → SeqL2) (s : ℝ≥0) (ω : Ω) :
    diffOp M σ s ω = innerSL ℝ (projL2 M (σ (s : ℝ))) := by
  rw [diffOp]

/-- Pointwise evaluation of `diffOpInf`. -/
@[simp, grind =]
theorem diffOpInf_apply {Ω : Type*} (σ : ℝ → SeqL2) (s : ℝ≥0) (ω : Ω) (v : SeqL2) :
    diffOpInf σ s ω v = ⟪σ (s : ℝ), v⟫_ℝ := by
  rw [diffOpInf_def, innerSL_apply_apply]

/-- Pointwise evaluation of `diffOp`. -/
@[simp, grind =]
theorem diffOp_apply {Ω : Type*} (M : ℕ) (σ : ℝ → SeqL2) (s : ℝ≥0) (ω : Ω) (v : SeqL2) :
    diffOp M σ s ω v = ⟪projL2 M (σ (s : ℝ)), v⟫_ℝ := by
  rw [diffOp_def, innerSL_apply_apply]

/-- Evaluation of `diffOpInf` on basis vector `seqBasis k`. -/
theorem diffOpInf_apply_seqBasis {Ω : Type*} (σ : ℝ → SeqL2) (s : ℝ≥0) (ω : Ω) (k : ℕ) :
    diffOpInf σ s ω (seqBasis k) = σ (s : ℝ) k := by
  rw [diffOpInf_apply, inner_seqBasis_right]

/-- Evaluation of `diffOp M` on basis vector `seqBasis k`. -/
theorem diffOp_apply_seqBasis {Ω : Type*} (M : ℕ) (σ : ℝ → SeqL2) (s : ℝ≥0) (ω : Ω) (k : ℕ) :
    diffOp M σ s ω (seqBasis k) = if k < M then σ (s : ℝ) k else 0 := by
  rw [diffOp_apply, inner_seqBasis_right, projL2_apply]

/-- `diffOpInf σ s ω` is Hilbert–Schmidt. -/
theorem isHilbertSchmidt_diffOpInf {Ω : Type*} (σ : ℝ → SeqL2) (s : ℝ≥0) (ω : Ω) :
    (diffOpInf σ s ω).IsHilbertSchmidt := by
  rw [diffOpInf_def]
  exact isHilbertSchmidt_innerSL (σ (s : ℝ))

/-- `diffOp M σ s ω` is Hilbert–Schmidt. -/
theorem isHilbertSchmidt_diffOp {Ω : Type*} (M : ℕ) (σ : ℝ → SeqL2) (s : ℝ≥0) (ω : Ω) :
    (diffOp M σ s ω).IsHilbertSchmidt := by
  rw [diffOp_def]
  exact isHilbertSchmidt_innerSL (projL2 M (σ (s : ℝ)))

/-- Exact Hilbert–Schmidt norm of `diffOpInf`. -/
theorem hilbertSchmidtNorm_diffOpInf {Ω : Type*} (σ : ℝ → SeqL2) (s : ℝ≥0) (ω : Ω) :
    (diffOpInf σ s ω).hilbertSchmidtNorm = ‖σ (s : ℝ)‖ := by
  rw [diffOpInf_def]
  exact hilbertSchmidtNorm_innerSL (σ (s : ℝ))

/-- Exact Hilbert–Schmidt norm of `diffOp M`. -/
theorem hilbertSchmidtNorm_diffOp {Ω : Type*} (M : ℕ) (σ : ℝ → SeqL2) (s : ℝ≥0) (ω : Ω) :
    (diffOp M σ s ω).hilbertSchmidtNorm = ‖projL2 M (σ (s : ℝ))‖ := by
  rw [diffOp_def]
  exact hilbertSchmidtNorm_innerSL (projL2 M (σ (s : ℝ)))

/-- Difference identity `diffOpInf σ s ω - diffOp M σ s ω = innerSL ℝ (σ s - projL2 M (σ s))`. -/
theorem diffOpInf_sub_diffOp {Ω : Type*} (M : ℕ) (σ : ℝ → SeqL2) (s : ℝ≥0) (ω : Ω) :
    diffOpInf σ s ω - diffOp M σ s ω = innerSL ℝ (σ (s : ℝ) - projL2 M (σ (s : ℝ))) := by
  ext v
  simp

/-- Exact Hilbert–Schmidt norm of the tail operator `diffOpInf σ s ω - diffOp M σ s ω`. -/
theorem hilbertSchmidtNorm_diffOpInf_sub_diffOp {Ω : Type*} (M : ℕ) (σ : ℝ → SeqL2)
    (s : ℝ≥0) (ω : Ω) :
    (diffOpInf σ s ω - diffOp M σ s ω).hilbertSchmidtNorm =
      ‖σ (s : ℝ) - projL2 M (σ (s : ℝ))‖ := by
  rw [diffOpInf_sub_diffOp, hilbertSchmidtNorm_innerSL]

private lemma isStronglyProgressiveOn_innerSL_of_continuousOn
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ)
    {T : ℝ} {f : ℝ → SeqL2} (hf : ContinuousOn f (Icc 0 T)) (hT : 0 ≤ T) :
    IsStronglyProgressiveOn ℱ ⟨T, hT⟩ (fun (s : ℝ≥0) (_ : Ω) ↦ innerSL ℝ (f (s : ℝ))) := by
  intro t ht
  let g : Icc (0 : ℝ) T → (SeqL2 →L[ℝ] ℝ) := fun r ↦ innerSL ℝ (f r.1)
  have hg_cont : Continuous g :=
    ((innerSL ℝ).continuous.comp_continuousOn hf).domRestrict
  let proj : Iic t × Ω → Icc (0 : ℝ) T := fun p ↦
    ⟨(p.1.1 : ℝ), ⟨NNReal.coe_nonneg p.1.1, NNReal.coe_le_coe.mpr (p.1.2.trans ht)⟩⟩
  have hproj_meas : @Measurable (Iic t × Ω) (Icc (0 : ℝ) T)
      (Subtype.instMeasurableSpace.prod (ℱ t)) inferInstance proj :=
    (NNReal.continuous_coe.measurable.comp (measurable_subtype_coe.comp measurable_fst)).subtype_mk
  exact hg_cont.stronglyMeasurable.comp_measurable hproj_meas

/-- Under `DiffusionHypotheses`, `diffOpInf σ` is strongly progressive on `[0, T]`. -/
theorem isStronglyProgressiveOn_diffOpInf {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) {T C₂ : ℝ} {δ : ℕ → ℝ} {σ : ℝ → SeqL2}
    (hσ : DiffusionHypotheses T C₂ δ σ) :
    IsStronglyProgressiveOn ℱ ⟨T, hσ.pos_T.le⟩ (diffOpInf (Ω := Ω) σ) := by
  have heq : diffOpInf (Ω := Ω) σ = fun (s : ℝ≥0) (_ : Ω) ↦ innerSL ℝ (σ (s : ℝ)) := by
    ext s ω v; simp
  rw [heq]
  exact isStronglyProgressiveOn_innerSL_of_continuousOn ℱ hσ.continuousOn hσ.pos_T.le

/-- Under `DiffusionHypotheses`, `diffOp M σ` is strongly progressive on `[0, T]`. -/
theorem isStronglyProgressiveOn_diffOp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) {T C₂ : ℝ} {δ : ℕ → ℝ} {σ : ℝ → SeqL2}
    (hσ : DiffusionHypotheses T C₂ δ σ) (M : ℕ) :
    IsStronglyProgressiveOn ℱ ⟨T, hσ.pos_T.le⟩ (diffOp (Ω := Ω) M σ) := by
  have heq : diffOp (Ω := Ω) M σ =
      fun (s : ℝ≥0) (_ : Ω) ↦ innerSL ℝ (projL2 M (σ (s : ℝ))) := by
    ext s ω v; simp
  rw [heq]
  have hcont : ContinuousOn (fun s ↦ projL2 M (σ s)) (Icc 0 T) := by
    refine Continuous.comp_continuousOn ?_ hσ.continuousOn
    exact LipschitzWith.continuous (K := 1)
      (lipschitzWith_iff_dist_le_mul.mpr fun u v ↦ by
        simpa [dist_eq_norm] using norm_projL2_sub_projL2_le M u v)
  exact isStronglyProgressiveOn_innerSL_of_continuousOn ℱ hcont hσ.pos_T.le

/-- Pathwise `IntegrableOn` of `‖diffOpInf σ s ω‖_HS ^ 2` on `[0, T]`. -/
theorem ae_integrableOn_hilbertSchmidtNorm_sq_diffOpInf {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {T C₂ : ℝ} {δ : ℕ → ℝ} {σ : ℝ → SeqL2}
    (hσ : DiffusionHypotheses T C₂ δ σ) :
    ∀ᵐ ω ∂P, IntegrableOn
      (fun s : ℝ ↦ (diffOpInf σ s.toNNReal ω).hilbertSchmidtNorm ^ 2)
      (Icc 0 (⟨T, hσ.pos_T.le⟩ : ℝ≥0)) := by
  refine Eventually.of_forall fun ω ↦ ?_
  have hcongr : EqOn (fun s : ℝ ↦ (diffOpInf σ s.toNNReal ω).hilbertSchmidtNorm ^ 2)
      (fun s : ℝ ↦ ‖σ s‖ ^ 2) (Icc 0 T) := by
    intro s hs
    simp [hilbertSchmidtNorm_diffOpInf, Real.coe_toNNReal s hs.1]
  exact ((hσ.continuousOn.norm.pow 2).integrableOn_Icc).congr_fun hcongr.symm measurableSet_Icc

/-- Pathwise `IntegrableOn` of `‖diffOp M σ s ω‖_HS ^ 2` on `[0, T]`. -/
theorem ae_integrableOn_hilbertSchmidtNorm_sq_diffOp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {T C₂ : ℝ} {δ : ℕ → ℝ} {σ : ℝ → SeqL2}
    (hσ : DiffusionHypotheses T C₂ δ σ) (M : ℕ) :
    ∀ᵐ ω ∂P, IntegrableOn
      (fun s : ℝ ↦ (diffOp M σ s.toNNReal ω).hilbertSchmidtNorm ^ 2)
      (Icc 0 (⟨T, hσ.pos_T.le⟩ : ℝ≥0)) := by
  refine Eventually.of_forall fun ω ↦ ?_
  have hcongr : EqOn (fun s : ℝ ↦ (diffOp M σ s.toNNReal ω).hilbertSchmidtNorm ^ 2)
      (fun s : ℝ ↦ ‖projL2 M (σ s)‖ ^ 2) (Icc 0 T) := by
    intro s hs
    simp [hilbertSchmidtNorm_diffOp, Real.coe_toNNReal s hs.1]
  have hcont : ContinuousOn (fun s ↦ ‖projL2 M (σ s)‖ ^ 2) (Icc 0 T) := by
    refine (Continuous.comp_continuousOn ?_ hσ.continuousOn).norm.pow 2
    exact LipschitzWith.continuous (K := 1)
      (lipschitzWith_iff_dist_le_mul.mpr fun u v ↦ by
        simpa [dist_eq_norm] using norm_projL2_sub_projL2_le M u v)
  exact hcont.integrableOn_Icc.congr_fun hcongr.symm measurableSet_Icc

/-- Outer `P`-integrability of `∫ s in Icc 0 T, ‖diffOpInf σ s ω‖_HS ^ 2`. -/
theorem integrable_integral_hilbertSchmidtNorm_sq_diffOpInf {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T C₂ : ℝ} {δ : ℕ → ℝ} {σ : ℝ → SeqL2}
    (hσ : DiffusionHypotheses T C₂ δ σ) :
    Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) (⟨T, hσ.pos_T.le⟩ : ℝ≥0),
      (diffOpInf σ s.toNNReal ω).hilbertSchmidtNorm ^ 2) P := by
  have := hW.isProbabilityMeasure
  have heq : (fun ω : Ω ↦ ∫ s in Icc (0 : ℝ) (⟨T, hσ.pos_T.le⟩ : ℝ≥0),
      (diffOpInf σ s.toNNReal ω).hilbertSchmidtNorm ^ 2) =
      fun _ ↦ ∫ s in Icc (0 : ℝ) T, ‖σ s‖ ^ 2 := by
    ext ω
    refine setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
    simp [hilbertSchmidtNorm_diffOpInf, Real.coe_toNNReal s hs.1]
  rw [heq]
  exact integrable_const _

/-- Outer `P`-integrability of `∫ s in Icc 0 T, ‖diffOp M σ s ω‖_HS ^ 2`. -/
theorem integrable_integral_hilbertSchmidtNorm_sq_diffOp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T C₂ : ℝ} {δ : ℕ → ℝ} {σ : ℝ → SeqL2}
    (hσ : DiffusionHypotheses T C₂ δ σ) (M : ℕ) :
    Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) (⟨T, hσ.pos_T.le⟩ : ℝ≥0),
      (diffOp M σ s.toNNReal ω).hilbertSchmidtNorm ^ 2) P := by
  have := hW.isProbabilityMeasure
  have heq : (fun ω : Ω ↦ ∫ s in Icc (0 : ℝ) (⟨T, hσ.pos_T.le⟩ : ℝ≥0),
      (diffOp M σ s.toNNReal ω).hilbertSchmidtNorm ^ 2) =
      fun _ ↦ ∫ s in Icc (0 : ℝ) T, ‖projL2 M (σ s)‖ ^ 2 := by
    ext ω
    refine setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
    simp [hilbertSchmidtNorm_diffOp, Real.coe_toNNReal s hs.1]
  rw [heq]
  exact integrable_const _

end DiffusionOperators

/-! ### Section 2: Cylindrical Wiener integrals and Doob $L^2$ maximal bounds -/

section CylindricalWienerIntegrals

private noncomputable instance instSeparableSpaceSeqL2 :
    TopologicalSpace.SeparableSpace SeqL2 := by
  refine ⟨Set.range (fun p : Σ M : ℕ, (Fin M → ℚ) ↦
    ∑ i : Fin p.1, (p.2 i : ℝ) • seqBasis i.1), Set.countable_range _, ?_⟩
  rw [Metric.dense_iff]
  intro v ε hε
  obtain ⟨N, hN⟩ := tendsto_atTop_nhds.mp (seqBasis.hasSum_repr v).tendsto_sum_nat
    (Metric.ball v (ε / 2)) (Metric.mem_ball_self (half_pos hε)) Metric.isOpen_ball
  let M : ℕ := max N 1
  have hM : N ≤ M := le_max_left _ _
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hball1 : dist (∑ i ∈ Finset.range M, seqBasis.repr v i • seqBasis i) v < ε / 2 :=
    Metric.mem_ball.mp (hN M hM)
  have hex : ∀ i : Fin M, ∃ q : ℚ, |seqBasis.repr v i.1 - (q : ℝ)| < ε / (2 * (M : ℝ)) := by
    intro i
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
      (sub_lt_self (seqBasis.repr v i.1) (show 0 < ε / (2 * (M : ℝ)) by positivity))
    refine ⟨q, abs_lt.mpr ⟨?_, ?_⟩⟩
    · linarith
    · linarith
  choose q hq using hex
  refine ⟨∑ i : Fin M, (q i : ℝ) • seqBasis i.1, ?_, ⟨⟨M, q⟩, rfl⟩⟩
  rw [Metric.mem_ball]
  have hsum_eq : ∑ i ∈ Finset.range M, seqBasis.repr v i • seqBasis i =
      ∑ i : Fin M, seqBasis.repr v i.1 • seqBasis i.1 := by
    rw [← Fin.sum_univ_eq_sum_range]
  have hdiff : dist (∑ i : Fin M, (q i : ℝ) • seqBasis i.1)
      (∑ i ∈ Finset.range M, seqBasis.repr v i • seqBasis i) < ε / 2 := by
    rw [hsum_eq, dist_eq_norm, ← Finset.sum_sub_distrib]
    calc ‖∑ i : Fin M, ((q i : ℝ) • seqBasis i.1 - seqBasis.repr v i.1 • seqBasis i.1)‖
        ≤ ∑ i : Fin M, ‖(q i : ℝ) • seqBasis i.1 - seqBasis.repr v i.1 • seqBasis i.1‖ :=
          norm_sum_le _ _
      _ = ∑ i : Fin M, |seqBasis.repr v i.1 - (q i : ℝ)| := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← sub_smul, norm_smul, Real.norm_eq_abs, abs_sub_comm,
            seqBasis.orthonormal.1 i.1, mul_one]
      _ < ∑ _ : Fin M, (ε / (2 * (M : ℝ))) :=
          Finset.sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun i _ ↦ hq i
      _ = (M : ℝ) * (ε / (2 * (M : ℝ))) := by simp
      _ = ε / 2 := by field_simp
  exact (dist_triangle _ _ _).trans_lt (by linarith)

/-- Infinite-dimensional cylindrical Wiener integral $\int_0^t \sigma(s)\,\mathrm{d}W(s)$ on
`[0, T]`. -/
noncomputable def wienerIntInf {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (W : ℕ → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (T : ℝ) (σ : ℝ → SeqL2) : ℝ≥0 → Ω → ℝ := by
  classical
  exact if h : IsNormalCylindricalBrownian ℱ W P ∧ ∃ C₂ δ, DiffusionHypotheses T C₂ δ σ then
    (exists_isCylindricalHSWienerIntegral_martingale h.1 seqBasis
      ⟨T, h.2.choose_spec.choose_spec.pos_T.le⟩
      (isStronglyProgressiveOn_diffOpInf ℱ h.2.choose_spec.choose_spec)
      (fun s _ ω ↦ isHilbertSchmidt_diffOpInf σ s ω)
      (ae_integrableOn_hilbertSchmidtNorm_sq_diffOpInf h.2.choose_spec.choose_spec)
      (integrable_integral_hilbertSchmidtNorm_sq_diffOpInf h.1
        h.2.choose_spec.choose_spec)).choose
  else
    0

/-- Finite-dimensional truncated cylindrical Wiener integral
$\int_0^t \sigma^M(s)\,\mathrm{d}W(s)$ on `[0, T]`. -/
noncomputable def wienerInt {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (W : ℕ → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (T : ℝ) (σ : ℝ → SeqL2) (M : ℕ) : ℝ≥0 → Ω → ℝ := by
  classical
  exact if h : IsNormalCylindricalBrownian ℱ W P ∧ ∃ C₂ δ, DiffusionHypotheses T C₂ δ σ then
    (exists_isCylindricalHSWienerIntegral_martingale h.1 seqBasis
      ⟨T, h.2.choose_spec.choose_spec.pos_T.le⟩
      (isStronglyProgressiveOn_diffOp ℱ h.2.choose_spec.choose_spec M)
      (fun s _ ω ↦ isHilbertSchmidt_diffOp M σ s ω)
      (ae_integrableOn_hilbertSchmidtNorm_sq_diffOp h.2.choose_spec.choose_spec M)
      (integrable_integral_hilbertSchmidtNorm_sq_diffOp h.1
        h.2.choose_spec.choose_spec M)).choose
  else
    0

/-- `wienerIntInf` is a cylindrical Hilbert–Schmidt Wiener integral of `diffOpInf σ`. -/
theorem isCylindricalHSWienerIntegral_wienerIntInf {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T C₂ : ℝ} {δ : ℕ → ℝ} {σ : ℝ → SeqL2}
    (hσ : DiffusionHypotheses T C₂ δ σ) :
    IsCylindricalHSWienerIntegral ℱ P W seqBasis ⟨T, hσ.pos_T.le⟩
      (diffOpInf σ) (wienerIntInf ℱ W P T σ) := by
  classical
  have hex : IsNormalCylindricalBrownian ℱ W P ∧ ∃ C₂' δ', DiffusionHypotheses T C₂' δ' σ :=
    ⟨hW, C₂, δ, hσ⟩
  have hspec := (exists_isCylindricalHSWienerIntegral_martingale hex.1 seqBasis
    ⟨T, hex.2.choose_spec.choose_spec.pos_T.le⟩
    (isStronglyProgressiveOn_diffOpInf ℱ hex.2.choose_spec.choose_spec)
    (fun s _ ω ↦ isHilbertSchmidt_diffOpInf σ s ω)
    (ae_integrableOn_hilbertSchmidtNorm_sq_diffOpInf hex.2.choose_spec.choose_spec)
    (integrable_integral_hilbertSchmidtNorm_sq_diffOpInf hex.1
      hex.2.choose_spec.choose_spec)).choose_spec.1
  have heq : wienerIntInf ℱ W P T σ =
      (exists_isCylindricalHSWienerIntegral_martingale hex.1 seqBasis
        ⟨T, hex.2.choose_spec.choose_spec.pos_T.le⟩
        (isStronglyProgressiveOn_diffOpInf ℱ hex.2.choose_spec.choose_spec)
        (fun s _ ω ↦ isHilbertSchmidt_diffOpInf σ s ω)
        (ae_integrableOn_hilbertSchmidtNorm_sq_diffOpInf hex.2.choose_spec.choose_spec)
        (integrable_integral_hilbertSchmidtNorm_sq_diffOpInf hex.1
          hex.2.choose_spec.choose_spec)).choose := by
    rw [wienerIntInf, dite_eq_left hex]
  rwa [heq]

/-- `wienerInt` is a cylindrical Hilbert–Schmidt Wiener integral of `diffOp M σ`. -/
theorem isCylindricalHSWienerIntegral_wienerInt {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T C₂ : ℝ} {δ : ℕ → ℝ} {σ : ℝ → SeqL2}
    (hσ : DiffusionHypotheses T C₂ δ σ) (M : ℕ) :
    IsCylindricalHSWienerIntegral ℱ P W seqBasis ⟨T, hσ.pos_T.le⟩
      (diffOp M σ) (wienerInt ℱ W P T σ M) := by
  classical
  have hex : IsNormalCylindricalBrownian ℱ W P ∧ ∃ C₂' δ', DiffusionHypotheses T C₂' δ' σ :=
    ⟨hW, C₂, δ, hσ⟩
  have hspec := (exists_isCylindricalHSWienerIntegral_martingale hex.1 seqBasis
    ⟨T, hex.2.choose_spec.choose_spec.pos_T.le⟩
    (isStronglyProgressiveOn_diffOp ℱ hex.2.choose_spec.choose_spec M)
    (fun s _ ω ↦ isHilbertSchmidt_diffOp M σ s ω)
    (ae_integrableOn_hilbertSchmidtNorm_sq_diffOp hex.2.choose_spec.choose_spec M)
    (integrable_integral_hilbertSchmidtNorm_sq_diffOp hex.1
      hex.2.choose_spec.choose_spec M)).choose_spec.1
  have heq : wienerInt ℱ W P T σ M =
      (exists_isCylindricalHSWienerIntegral_martingale hex.1 seqBasis
        ⟨T, hex.2.choose_spec.choose_spec.pos_T.le⟩
        (isStronglyProgressiveOn_diffOp ℱ hex.2.choose_spec.choose_spec M)
        (fun s _ ω ↦ isHilbertSchmidt_diffOp M σ s ω)
        (ae_integrableOn_hilbertSchmidtNorm_sq_diffOp hex.2.choose_spec.choose_spec M)
        (integrable_integral_hilbertSchmidtNorm_sq_diffOp hex.1
          hex.2.choose_spec.choose_spec M)).choose := by
    rw [wienerInt, dite_eq_left hex]
  rwa [heq]

/-- Stopping `wienerIntInf` at `T` yields an `ℱ`-martingale. -/
theorem martingale_wienerIntInf_min {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T C₂ : ℝ} {δ : ℕ → ℝ} {σ : ℝ → SeqL2}
    (hσ : DiffusionHypotheses T C₂ δ σ) :
    Martingale (fun t ω ↦ wienerIntInf ℱ W P T σ (min t ⟨T, hσ.pos_T.le⟩) ω) ℱ P :=
  (isCylindricalHSWienerIntegral_wienerIntInf hW hσ).martingale_min hW

/-- Stopping `wienerInt` at `T` yields an `ℱ`-martingale. -/
theorem martingale_wienerInt_min {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T C₂ : ℝ} {δ : ℕ → ℝ} {σ : ℝ → SeqL2}
    (hσ : DiffusionHypotheses T C₂ δ σ) (M : ℕ) :
    Martingale (fun t ω ↦ wienerInt ℱ W P T σ M (min t ⟨T, hσ.pos_T.le⟩) ω) ℱ P :=
  (isCylindricalHSWienerIntegral_wienerInt hW hσ M).martingale_min hW

/-- Initial value `wienerIntInf ... 0 ω = 0`. -/
@[simp, grind =]
theorem wienerIntInf_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (W : ℕ → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (T : ℝ) (σ : ℝ → SeqL2) (ω : Ω) :
    wienerIntInf ℱ W P T σ 0 ω = 0 := by
  classical
  by_cases h : IsNormalCylindricalBrownian ℱ W P ∧ ∃ C₂ δ, DiffusionHypotheses T C₂ δ σ
  · rcases h with ⟨hW, C₂, δ, hσ⟩
    exact (isCylindricalHSWienerIntegral_wienerIntInf hW hσ).eval_zero ω
  · rw [wienerIntInf, dite_eq_right h]
    rfl

/-- Initial value `wienerInt ... 0 ω = 0`. -/
@[simp, grind =]
theorem wienerInt_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (W : ℕ → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (T : ℝ) (σ : ℝ → SeqL2) (M : ℕ) (ω : Ω) :
    wienerInt ℱ W P T σ M 0 ω = 0 := by
  classical
  by_cases h : IsNormalCylindricalBrownian ℱ W P ∧ ∃ C₂ δ, DiffusionHypotheses T C₂ δ σ
  · rcases h with ⟨hW, C₂, δ, hσ⟩
    exact (isCylindricalHSWienerIntegral_wienerInt hW hσ M).eval_zero ω
  · rw [wienerInt, dite_eq_right h]
    rfl

/-- Every sample path of `wienerIntInf` is continuous on `[0, T]`. -/
theorem continuousOn_wienerIntInf {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T C₂ : ℝ} {δ : ℕ → ℝ} {σ : ℝ → SeqL2}
    (hσ : DiffusionHypotheses T C₂ δ σ) (ω : Ω) :
    ContinuousOn (fun t : ℝ ↦ wienerIntInf ℱ W P T σ t.toNNReal ω) (Icc 0 T) :=
  ((isCylindricalHSWienerIntegral_wienerIntInf hW hσ).hasContinuousSupMoment.continuousOn_path
    ω).comp continuous_real_toNNReal.continuousOn fun _ hx ↦
      Real.toNNReal_le_iff_le_coe.mpr hx.2

/-- Every sample path of `wienerInt` is continuous on `[0, T]`. -/
theorem continuousOn_wienerInt {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T C₂ : ℝ} {δ : ℕ → ℝ} {σ : ℝ → SeqL2}
    (hσ : DiffusionHypotheses T C₂ δ σ) (M : ℕ) (ω : Ω) :
    ContinuousOn (fun t : ℝ ↦ wienerInt ℱ W P T σ M t.toNNReal ω) (Icc 0 T) :=
  ((isCylindricalHSWienerIntegral_wienerInt hW hσ M).hasContinuousSupMoment.continuousOn_path
    ω).comp continuous_real_toNNReal.continuousOn fun _ hx ↦
      Real.toNNReal_le_iff_le_coe.mpr hx.2

private lemma integral_sq_sSup_Iic_le_of_hs {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T : ℝ≥0}
    {Φ : ℝ≥0 → Ω → (SeqL2 →L[ℝ] ℝ)} {I : ℝ≥0 → Ω → ℝ}
    (hI : IsCylindricalHSWienerIntegral ℱ P W seqBasis T Φ I)
    {B : ℝ}
    (hΦ_int : ∀ ω, IntegrableOn (fun s : ℝ ↦ (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) (Icc 0 T))
    (hΦ_bd : ∀ s ∈ Icc (0 : ℝ) T, ∀ ω, (Φ s.toNNReal ω).hilbertSchmidtNorm ≤ B) :
    MemLp (fun ω ↦ sSup ((fun t : ℝ≥0 ↦ |I t ω|) '' Iic T)) 2 P ∧
      ∫ ω, (sSup ((fun t : ℝ≥0 ↦ |I t ω|) '' Iic T)) ^ 2 ∂P ≤ 4 * B ^ 2 * (T : ℝ) := by
  have := hW.isProbabilityMeasure
  let M_stop : ℝ≥0 → Ω → ℝ := fun t ω ↦ I (min t T) ω
  have hM_mart : Martingale M_stop ℱ P := hI.martingale_min hW
  have hM_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ M_stop t ω) :=
    Eventually.of_forall fun ω ↦
      (hI.hasContinuousSupMoment.continuousOn_path ω).comp_continuous
        (continuous_id.min continuous_const) fun t ↦ min_le_right t T
  have hMT : MemLp (M_stop T) 2 P := by
    simpa [M_stop] using hI.hasContinuousSupMoment.memLp_eval le_rfl
  obtain ⟨hmem, hint_le⟩ := memLp_and_integral_sq_sSup_norm_Iic_le hM_mart hM_cont T hMT
  have hsup_eq (ω : Ω) :
      sSup ((fun t : ℝ≥0 ↦ ‖M_stop t ω‖) '' Iic T) =
        sSup ((fun t : ℝ≥0 ↦ |I t ω|) '' Iic T) := by
    congr 1
    ext x
    simp only [mem_image, mem_Iic, M_stop, Real.norm_eq_abs]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, ht, by simp [min_eq_left ht]⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, ht, by simp [min_eq_left ht]⟩
  simp_rw [hsup_eq] at hmem hint_le
  refine ⟨hmem, hint_le.trans ?_⟩
  have hMT_eq : ∫ ω, ‖M_stop T ω‖ ^ 2 ∂P = ∫ ω, ‖I T ω‖ ^ 2 ∂P := by
    simp [M_stop]
  rw [hMT_eq, hI.integral_norm_sq_eq le_rfl]
  have hinner_le (ω : Ω) :
      (∫ s in Icc (0 : ℝ) T, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) ≤ B ^ 2 * (T : ℝ) := by
    have hcont_bd : IntervalIntegrable (fun _ : ℝ ↦ B ^ 2) volume 0 (T : ℝ) :=
      intervalIntegrable_const
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le T.coe_nonneg]
    have hint_iv : IntervalIntegrable (fun s : ℝ ↦ (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2)
        volume 0 (T : ℝ) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg]
      exact (hΦ_int ω).mono_set Ioc_subset_Icc_self
    refine (intervalIntegral.integral_mono_on T.coe_nonneg hint_iv hcont_bd fun s hs ↦ ?_).trans_eq
      ?_
    · exact pow_le_pow_left₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _) (hΦ_bd s hs ω) 2
    · rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
  calc 4 * ∫ ω, (∫ s in Icc (0 : ℝ) T, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P
      ≤ 4 * ∫ _ : Ω, B ^ 2 * (T : ℝ) ∂P :=
        mul_le_mul_of_nonneg_left
          (integral_mono hI.integrable_integral_hilbertSchmidtNorm_sq
            (integrable_const _) hinner_le)
          (by norm_num)
    _ = 4 * B ^ 2 * (T : ℝ) := by
        simp [mul_assoc]

/-- Doob $L^2$ maximal bound on `[0, T]` for `wienerInt`:
`E[sup_{0 ≤ t ≤ T} |∫_0^t σ^M(s) dW(s)|^2] ≤ 4 * (C₂ * (1 + T)) ^ 2 * T`. -/
theorem integral_sq_sSup_wienerInt_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T C₂ : ℝ} {δ : ℕ → ℝ} {σ : ℝ → SeqL2}
    (hσ : DiffusionHypotheses T C₂ δ σ) (M : ℕ) :
    MemLp (fun ω ↦ sSup ((fun t : ℝ≥0 ↦ |wienerInt ℱ W P T σ M t ω|) ''
      Iic ⟨T, hσ.pos_T.le⟩)) 2 P ∧
      ∫ ω, (sSup ((fun t : ℝ≥0 ↦ |wienerInt ℱ W P T σ M t ω|) ''
        Iic ⟨T, hσ.pos_T.le⟩)) ^ 2 ∂P ≤ 4 * (C₂ * (1 + T)) ^ 2 * T := by
  refine integral_sq_sSup_Iic_le_of_hs hW (isCylindricalHSWienerIntegral_wienerInt hW hσ M)
    (fun ω ↦ ?_) (fun s hs ω ↦ ?_)
  · have hcongr : EqOn (fun s : ℝ ↦ (diffOp M σ s.toNNReal ω).hilbertSchmidtNorm ^ 2)
        (fun s : ℝ ↦ ‖projL2 M (σ s)‖ ^ 2) (Icc 0 T) := by
      intro s hs; simp [hilbertSchmidtNorm_diffOp, Real.coe_toNNReal s hs.1]
    have hcont : ContinuousOn (fun s : ℝ ↦ ‖projL2 M (σ s)‖ ^ 2) (Icc 0 T) := by
      refine (Continuous.comp_continuousOn ?_ hσ.continuousOn).norm.pow 2
      exact LipschitzWith.continuous (K := 1)
        (lipschitzWith_iff_dist_le_mul.mpr fun u v ↦ by
          simpa [dist_eq_norm] using norm_projL2_sub_projL2_le M u v)
    exact hcont.integrableOn_Icc.congr_fun hcongr.symm measurableSet_Icc
  · rw [hilbertSchmidtNorm_diffOp, Real.coe_toNNReal s hs.1]
    exact (norm_projL2_le M (σ s)).trans (hσ.norm_le hs)

/-- Doob $L^2$ maximal bound on `[0, T]` for `wienerIntInf`:
`E[sup_{0 ≤ t ≤ T} |∫_0^t σ(s) dW(s)|^2] ≤ 4 * (C₂ * (1 + T)) ^ 2 * T`. -/
theorem integral_sq_sSup_wienerIntInf_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T C₂ : ℝ} {δ : ℕ → ℝ} {σ : ℝ → SeqL2}
    (hσ : DiffusionHypotheses T C₂ δ σ) :
    MemLp (fun ω ↦ sSup ((fun t : ℝ≥0 ↦ |wienerIntInf ℱ W P T σ t ω|) ''
      Iic ⟨T, hσ.pos_T.le⟩)) 2 P ∧
      ∫ ω, (sSup ((fun t : ℝ≥0 ↦ |wienerIntInf ℱ W P T σ t ω|) ''
        Iic ⟨T, hσ.pos_T.le⟩)) ^ 2 ∂P ≤ 4 * (C₂ * (1 + T)) ^ 2 * T := by
  refine integral_sq_sSup_Iic_le_of_hs hW (isCylindricalHSWienerIntegral_wienerIntInf hW hσ)
    (fun ω ↦ ?_) (fun s hs ω ↦ ?_)
  · have hcongr : EqOn (fun s : ℝ ↦ (diffOpInf σ s.toNNReal ω).hilbertSchmidtNorm ^ 2)
        (fun s : ℝ ↦ ‖σ s‖ ^ 2) (Icc 0 T) := by
      intro s hs; simp [hilbertSchmidtNorm_diffOpInf, Real.coe_toNNReal s hs.1]
    exact ((hσ.continuousOn.norm.pow 2).integrableOn_Icc).congr_fun hcongr.symm measurableSet_Icc
  · rw [hilbertSchmidtNorm_diffOpInf, Real.coe_toNNReal s hs.1]
    exact hσ.norm_le hs

/-- Doob $L^2$ maximal tail bound on `[0, T]` for `wienerIntInf - wienerInt`:
`E[sup_{0 ≤ t ≤ T} |∫_0^t (σ(s) - σ^M(s)) dW(s)|^2] ≤ 4 * (C₂ * δ M) ^ 2 * T`. -/
theorem integral_sq_sSup_wienerIntInf_sub_wienerInt_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T C₂ : ℝ} {δ : ℕ → ℝ} {σ : ℝ → SeqL2}
    (hσ : DiffusionHypotheses T C₂ δ σ) (M : ℕ) :
    MemLp (fun ω ↦ sSup ((fun t : ℝ≥0 ↦
      |wienerIntInf ℱ W P T σ t ω - wienerInt ℱ W P T σ M t ω|) ''
        Iic ⟨T, hσ.pos_T.le⟩)) 2 P ∧
      ∫ ω, (sSup ((fun t : ℝ≥0 ↦
        |wienerIntInf ℱ W P T σ t ω - wienerInt ℱ W P T σ M t ω|) ''
          Iic ⟨T, hσ.pos_T.le⟩)) ^ 2 ∂P ≤ 4 * (C₂ * δ M) ^ 2 * T := by
  have hdiff := (isCylindricalHSWienerIntegral_wienerIntInf hW hσ).sub hW
    (isCylindricalHSWienerIntegral_wienerInt hW hσ M)
  refine integral_sq_sSup_Iic_le_of_hs hW hdiff (fun ω ↦ ?_) (fun s hs ω ↦ ?_)
  · have hcongr : EqOn (fun s : ℝ ↦
        (diffOpInf σ s.toNNReal ω - diffOp M σ s.toNNReal ω).hilbertSchmidtNorm ^ 2)
        (fun s : ℝ ↦ ‖σ s - projL2 M (σ s)‖ ^ 2) (Icc 0 T) := by
      intro s hs; simp [hilbertSchmidtNorm_diffOpInf_sub_diffOp, Real.coe_toNNReal s hs.1]
    have hcont_proj : ContinuousOn (fun s : ℝ ↦ projL2 M (σ s)) (Icc 0 T) := by
      refine Continuous.comp_continuousOn ?_ hσ.continuousOn
      exact LipschitzWith.continuous (K := 1)
        (lipschitzWith_iff_dist_le_mul.mpr fun u v ↦ by
          simpa [dist_eq_norm] using norm_projL2_sub_projL2_le M u v)
    exact ((hσ.continuousOn.sub hcont_proj).norm.pow 2).integrableOn_Icc.congr_fun
      hcongr.symm measurableSet_Icc
  · rw [hilbertSchmidtNorm_diffOpInf_sub_diffOp, Real.coe_toNNReal s hs.1]
    exact hσ.s3 M s hs

/-- Increment $L^2$ isometry bound on `[s, t] ⊆ [0, T]` for `wienerInt`. -/
theorem integral_sq_wienerInt_sub_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T C₂ : ℝ} {δ : ℕ → ℝ} {σ : ℝ → SeqL2}
    (hσ : DiffusionHypotheses T C₂ δ σ) (M : ℕ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ T) :
    ∫ ω, (wienerInt ℱ W P T σ M t.toNNReal ω - wienerInt ℱ W P T σ M s.toNNReal ω) ^ 2 ∂P ≤
      (C₂ * (1 + T)) ^ 2 * (t - s) := by
  have := hW.isProbabilityMeasure
  have hs't' : s.toNNReal ≤ t.toNNReal := Real.toNNReal_le_toNNReal hst
  have ht'T : t.toNNReal ≤ ⟨T, hσ.pos_T.le⟩ := Real.toNNReal_le_iff_le_coe.mpr ht
  have hiso := (isCylindricalHSWienerIntegral_wienerInt hW hσ M).integral_norm_sub_sq_eq
    hW hs't' ht'T
  simp only [Real.norm_eq_abs, sq_abs] at hiso
  rw [hiso, Real.coe_toNNReal s hs, Real.coe_toNNReal t (hs.trans hst)]
  have hinner (ω : Ω) :
      (∫ r in Icc s t, (diffOp M σ r.toNNReal ω).hilbertSchmidtNorm ^ 2) ≤
        (C₂ * (1 + T)) ^ 2 * (t - s) := by
    have hcongr : EqOn (fun r : ℝ ↦ (diffOp M σ r.toNNReal ω).hilbertSchmidtNorm ^ 2)
        (fun r : ℝ ↦ ‖projL2 M (σ r)‖ ^ 2) (Icc s t) := by
      intro r hr; simp [hilbertSchmidtNorm_diffOp, Real.coe_toNNReal r (hs.trans hr.1)]
    have hcont : ContinuousOn (fun r : ℝ ↦ ‖projL2 M (σ r)‖ ^ 2) (Icc s t) := by
      refine (Continuous.comp_continuousOn ?_ (hσ.continuousOn.mono
        (Icc_subset_Icc hs ht))).norm.pow 2
      exact LipschitzWith.continuous (K := 1)
        (lipschitzWith_iff_dist_le_mul.mpr fun u v ↦ by
          simpa [dist_eq_norm] using norm_projL2_sub_projL2_le M u v)
    rw [setIntegral_congr_fun measurableSet_Icc hcongr, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hst]
    refine (intervalIntegral.integral_mono_on (g := fun _ : ℝ ↦ (C₂ * (1 + T)) ^ 2) hst
      (hcont.intervalIntegrable_of_Icc hst) intervalIntegrable_const fun r hr ↦ ?_).trans_eq ?_
    · have hrT : r ∈ Icc 0 T := ⟨hs.trans hr.1, hr.2.trans ht⟩
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_projL2_le M (σ r)).trans (hσ.norm_le hrT)) 2
    · rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  calc ∫ ω, (∫ r in Icc s t, (diffOp M σ r.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P
      ≤ ∫ _ : Ω, (C₂ * (1 + T)) ^ 2 * (t - s) ∂P := by
        refine integral_mono ?_ (integrable_const _) hinner
        have hconst : (fun ω : Ω ↦ ∫ r in Icc s t,
            (diffOp M σ r.toNNReal ω).hilbertSchmidtNorm ^ 2) =
            fun _ ↦ ∫ r in Icc s t, ‖projL2 M (σ r)‖ ^ 2 := by
          ext ω
          refine setIntegral_congr_fun measurableSet_Icc fun r hr ↦ ?_
          simp [hilbertSchmidtNorm_diffOp, Real.coe_toNNReal r (hs.trans hr.1)]
        rw [hconst]
        exact integrable_const _
    _ = (C₂ * (1 + T)) ^ 2 * (t - s) := by simp

/-- Increment $L^2$ isometry bound on `[s, t] ⊆ [0, T]` for `wienerIntInf`. -/
theorem integral_sq_wienerIntInf_sub_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T C₂ : ℝ} {δ : ℕ → ℝ} {σ : ℝ → SeqL2}
    (hσ : DiffusionHypotheses T C₂ δ σ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    ∫ ω, (wienerIntInf ℱ W P T σ t.toNNReal ω - wienerIntInf ℱ W P T σ s.toNNReal ω) ^ 2 ∂P ≤
      (C₂ * (1 + T)) ^ 2 * (t - s) := by
  have := hW.isProbabilityMeasure
  have hs't' : s.toNNReal ≤ t.toNNReal := Real.toNNReal_le_toNNReal hst
  have ht'T : t.toNNReal ≤ ⟨T, hσ.pos_T.le⟩ := Real.toNNReal_le_iff_le_coe.mpr ht
  have hiso := (isCylindricalHSWienerIntegral_wienerIntInf hW hσ).integral_norm_sub_sq_eq
    hW hs't' ht'T
  simp only [Real.norm_eq_abs, sq_abs] at hiso
  rw [hiso, Real.coe_toNNReal s hs, Real.coe_toNNReal t (hs.trans hst)]
  have hinner (ω : Ω) :
      (∫ r in Icc s t, (diffOpInf σ r.toNNReal ω).hilbertSchmidtNorm ^ 2) ≤
        (C₂ * (1 + T)) ^ 2 * (t - s) := by
    have hcongr : EqOn (fun r : ℝ ↦ (diffOpInf σ r.toNNReal ω).hilbertSchmidtNorm ^ 2)
        (fun r : ℝ ↦ ‖σ r‖ ^ 2) (Icc s t) := by
      intro r hr; simp [hilbertSchmidtNorm_diffOpInf, Real.coe_toNNReal r (hs.trans hr.1)]
    have hcont : ContinuousOn (fun r : ℝ ↦ ‖σ r‖ ^ 2) (Icc s t) :=
      (hσ.continuousOn.mono (Icc_subset_Icc hs ht)).norm.pow 2
    rw [setIntegral_congr_fun measurableSet_Icc hcongr, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hst]
    refine (intervalIntegral.integral_mono_on (g := fun _ : ℝ ↦ (C₂ * (1 + T)) ^ 2) hst
      (hcont.intervalIntegrable_of_Icc hst) intervalIntegrable_const fun r hr ↦ ?_).trans_eq ?_
    · exact pow_le_pow_left₀ (norm_nonneg _) (hσ.norm_le ⟨hs.trans hr.1, hr.2.trans ht⟩) 2
    · rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  calc ∫ ω, (∫ r in Icc s t, (diffOpInf σ r.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P
      ≤ ∫ _ : Ω, (C₂ * (1 + T)) ^ 2 * (t - s) ∂P := by
        refine integral_mono ?_ (integrable_const _) hinner
        have hconst : (fun ω : Ω ↦ ∫ r in Icc s t,
            (diffOpInf σ r.toNNReal ω).hilbertSchmidtNorm ^ 2) =
            fun _ ↦ ∫ r in Icc s t, ‖σ r‖ ^ 2 := by
          ext ω
          refine setIntegral_congr_fun measurableSet_Icc fun r hr ↦ ?_
          simp [hilbertSchmidtNorm_diffOpInf, Real.coe_toNNReal r (hs.trans hr.1)]
        rw [hconst]
        exact integrable_const _
    _ = (C₂ * (1 + T)) ^ 2 * (t - s) := by simp

end CylindricalWienerIntegrals

end Papers.arxiv_2303_13171

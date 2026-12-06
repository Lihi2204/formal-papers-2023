module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subham De, "Meromorphic Continuation Of
   Global Zeta Function For Number Fields", arXiv:2307.12007 (v1),
   https://arxiv.org/abs/2307.12007v1, DOI: https://doi.org/10.51483/IJPAMR.4.1.2024.109-125.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_2.FourierInversion
public import PaperLib.Topology.ContinuousMap.StoneWeierstrass.Approximation
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import Papers.arxiv_2307_12007.RestrictedFourier

import PaperLib.Topology.CompactOpen.Ascoli
import PaperLib.Topology.LocallyCompactGroupLie.DixmierMalliavin
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Topology.MetricSpace.Equicontinuity

/-!
# Positive-Type Function Spaces $V(G)$, $V^1(G)$, and Riemann–Lebesgue Density

This module formalizes the positive-type function spaces $V(G)$ and $V^1(G)$ entering Theorem 1.3.3
(`main.tex` lines 278–283) of Subham De, *Meromorphic Continuation Of Global Zeta
Function For Number Fields* (`arXiv:2307.12007v1`), together with the Riemann–Lebesgue lemma and
Stone–Weierstrass density of $\{ \hat{a} \mid a \in C_c(G_0, \mathbb{C}) \}$ in
$C_0(\widehat{G_0}, \mathbb{C})$ used in `Papers.arxiv_2307_12007.FourierInversion`.

## Main declarations

* `Papers.arxiv_2307_12007.positiveTypeSubmodule`,
  `Papers.arxiv_2307_12007.positiveTypeL1Submodule`: the space $V(G)$ of complex linear
  combinations of continuous positive-definite functions and its integrable subspace $V^1(G)$.
* `Papers.arxiv_2307_12007.continuous_of_mem_positiveTypeSubmodule`,
  `Papers.arxiv_2307_12007.selfConv_mem_positiveTypeL1Submodule`: continuity of elements of
  $V(G)$ and membership of compactly supported self-convolutions $h * h^*$ in $V^1(G)$.
* `Papers.arxiv_2307_12007.l1FourierTransformC0`,
  `Papers.arxiv_2307_12007.ccConv`,
  `Papers.arxiv_2307_12007.l1FourierTransform_ccConv`,
  `Papers.arxiv_2307_12007.exists_cc_eq_of_mem_adjoin`,
  `Papers.arxiv_2307_12007.fourierTransformC0_adjoin_topologicalClosure_eq_top`: $C_0$-valued
  $L^1$ Fourier transform on $C_c(G_0, \mathbb{C})$, convolution algebra structure, and density in
  $C_0(\widehat{G_0}, \mathbb{C})$.

## Source correspondence

* Section 1.3 (`arXiv:2307.12007v1`, lines 278–283):
  - Theorem 1.3.3 (line 279): `positiveTypeSubmodule`, `positiveTypeL1Submodule`,
    `continuous_of_mem_positiveTypeSubmodule`, `selfConv_mem_positiveTypeL1Submodule`.
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory MeasureTheory.Measure PontryaginDual Set Topology
open scoped BigOperators ENNReal NNReal Pointwise RestrictedProduct ZeroAtInfty

namespace Papers.arxiv_2307_12007

attribute [local instance] Classical.propDecidable

/-! ### Part 1: Positive-Type Function Spaces $V(G)$ and $V^1(G)$ -/

section PositiveTypeSpaces

/-- The space $V(G_0)$ of complex linear combinations of continuous functions of positive type on
a topological abelian group `G₀` (Theorem 1.3.3, `main.tex` line 279). -/
@[expose, nolint defsWithUnderscore]
def positiveTypeSubmodule (G₀ : Type*) [CommGroup G₀] [TopologicalSpace G₀] :
    Submodule ℂ (G₀ → ℂ) :=
  Submodule.span ℂ {φ : G₀ → ℂ | Continuous φ ∧ PontryaginDual.IsPositiveDefiniteMul φ}

theorem positiveTypeSubmodule_def (G₀ : Type*) [CommGroup G₀] [TopologicalSpace G₀] :
    positiveTypeSubmodule G₀ =
      Submodule.span ℂ {φ : G₀ → ℂ | Continuous φ ∧ PontryaginDual.IsPositiveDefiniteMul φ} :=
  rfl

/-- Every function in `positiveTypeSubmodule G₀` is continuous. -/
theorem continuous_of_mem_positiveTypeSubmodule {G₀ : Type*} [CommGroup G₀] [TopologicalSpace G₀]
    {f : G₀ → ℂ} (hf : f ∈ positiveTypeSubmodule G₀) : Continuous f := by
  refine Submodule.span_induction (fun _ hφ ↦ hφ.1) continuous_zero
    (fun _ _ _ _ ha hb ↦ ha.add hb) (fun c _ _ ha ↦ continuous_const.mul ha) hf

/-- The space $V^1(G_0) = V(G_0) \cap L^1(G_0, \mu_0)$ of integrable functions in the complex span
of continuous functions of positive type (Theorem 1.3.3, `main.tex` line 279). -/
@[expose, nolint defsWithUnderscore]
def positiveTypeL1Submodule (G₀ : Type*) [CommGroup G₀] [TopologicalSpace G₀]
    [MeasurableSpace G₀] (μ₀ : Measure G₀) : Submodule ℂ (G₀ → ℂ) where
  carrier := {f : G₀ → ℂ | f ∈ positiveTypeSubmodule G₀ ∧ Integrable f μ₀}
  zero_mem' := ⟨(positiveTypeSubmodule G₀).zero_mem, integrable_zero G₀ ℂ μ₀⟩
  add_mem' ha hb := ⟨(positiveTypeSubmodule G₀).add_mem ha.1 hb.1, ha.2.add hb.2⟩
  smul_mem' c {_} ha := ⟨(positiveTypeSubmodule G₀).smul_mem c ha.1, ha.2.smul c⟩

@[simp]
theorem mem_positiveTypeL1Submodule_iff {G₀ : Type*} [CommGroup G₀] [TopologicalSpace G₀]
    [MeasurableSpace G₀] {μ₀ : Measure G₀} {f : G₀ → ℂ} :
    f ∈ positiveTypeL1Submodule G₀ μ₀ ↔ f ∈ positiveTypeSubmodule G₀ ∧ Integrable f μ₀ :=
  Iff.rfl

/-- Every compactly supported self-convolution $h * h^*$ ($h \in C_c(G_0, \mathbb{C})$) lies in
$V^1(G_0)$. -/
theorem selfConv_mem_positiveTypeL1Submodule {G₀ : Type*} [CommGroup G₀] [TopologicalSpace G₀]
    [IsTopologicalGroup G₀] [T2Space G₀] [MeasurableSpace G₀] [BorelSpace G₀]
    (μ₀ : Measure G₀) [μ₀.IsHaarMeasure] (h : CompactlySupportedContinuousMap G₀ ℂ) :
    PontryaginDual.selfConv μ₀ h ∈ positiveTypeL1Submodule G₀ μ₀ := by
  refine ⟨Submodule.subset_span ⟨PontryaginDual.continuous_selfConv μ₀ h,
    PontryaginDual.isPositiveDefiniteMul_selfConv μ₀ h⟩, ?_⟩
  exact (PontryaginDual.continuous_selfConv μ₀ h).integrable_of_hasCompactSupport
    (PontryaginDual.hasCompactSupport_selfConv μ₀ h)

end PositiveTypeSpaces

/-! ### Part 2: Riemann–Lebesgue Lemma and Stone–Weierstrass Density on $C_0(\widehat{G_0})$ -/

section FourierC0Density

variable {G₀ : Type*} [CommGroup G₀] [TopologicalSpace G₀] [IsTopologicalGroup G₀]
  [LocallyCompactSpace G₀] [T2Space G₀] [MeasurableSpace G₀] [BorelSpace G₀]
  [MeasurableSpace (PontryaginDual G₀)] [BorelSpace (PontryaginDual G₀)]

private lemma norm_sub_one_le_of_forall_pow_le {z : ℂ} (N : ℕ)
    (hpow : ∀ k ∈ Finset.Icc 1 (N + 1), ‖z ^ k - 1‖ ≤ 1 / 2) :
    ‖z - 1‖ ≤ 1 / (N + 1 : ℝ) := by
  have hsum_norm : ((N + 1 : ℝ) / 2) ≤ ‖∑ k ∈ Finset.range (N + 1), z ^ k‖ := by
    have hsplit : (∑ k ∈ Finset.range (N + 1), z ^ k) =
        ((N + 1 : ℝ) : ℂ) + ∑ k ∈ Finset.range (N + 1), (z ^ k - 1) := by
      simp [Finset.sum_sub_distrib]
    have herr_le : ‖∑ k ∈ Finset.range (N + 1), (z ^ k - 1)‖ ≤ (N + 1 : ℝ) / 2 := by
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ k ∈ Finset.range (N + 1), ‖z ^ k - 1‖ ≤ 1 / 2 := fun k hk ↦ by
        rcases eq_or_ne k 0 with rfl | hk0
        · simp
        · exact hpow k (Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hk0,
            (Finset.mem_range.mp hk).le⟩)
      refine (Finset.sum_le_sum hterm).trans ?_
      simp [Finset.card_range, div_eq_mul_inv]
    have htri := norm_sub_norm_le (((N + 1 : ℝ) : ℂ))
      (-∑ k ∈ Finset.range (N + 1), (z ^ k - 1))
    rw [sub_neg_eq_add, ← hsplit, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)] at htri
    linarith
  have hprod : ‖z - 1‖ * ((N + 1 : ℝ) / 2) ≤ 1 / 2 := by
    calc ‖z - 1‖ * ((N + 1 : ℝ) / 2)
        ≤ ‖z - 1‖ * ‖∑ k ∈ Finset.range (N + 1), z ^ k‖ :=
          mul_le_mul_of_nonneg_left hsum_norm (norm_nonneg _)
      _ = ‖(z - 1) * ∑ k ∈ Finset.range (N + 1), z ^ k‖ := (norm_mul _ _).symm
      _ = ‖z ^ (N + 1) - 1‖ := by rw [mul_geom_sum]
      _ ≤ 1 / 2 := hpow (N + 1) (Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 N, le_rfl⟩)
  rw [le_div_iff₀ (by positivity)]
  linarith

omit [T2Space G₀] [MeasurableSpace G₀] [BorelSpace G₀]
  [MeasurableSpace (PontryaginDual G₀)] [BorelSpace (PontryaginDual G₀)] in
private lemma isCompact_nhds_ball_pontryaginDual {V₀ : Set G₀} (hV₀_open : IsOpen V₀)
    (h1V₀ : (1 : G₀) ∈ V₀) :
    IsCompact {γ : PontryaginDual G₀ | ∀ u ∈ V₀, ‖(γ u : ℂ) - 1‖ ≤ 1 / 2} := by
  let K_dual : Set (PontryaginDual G₀) := {γ | ∀ u ∈ V₀, ‖(γ u : ℂ) - 1‖ ≤ 1 / 2}
  let S : Set C(G₀, Circle) := ContinuousMonoidHom.toContinuousMap '' K_dual
  have hS_eq : S =
      {f : C(G₀, Circle) | f 1 = 1} ∩
      (⋂ (x : G₀) (y : G₀), {f : C(G₀, Circle) | f (x * y) = f x * f y}) ∩
      (⋂ u ∈ V₀, {f : C(G₀, Circle) | ‖(f u : ℂ) - 1‖ ≤ 1 / 2}) := by
    ext f
    simp only [S, mem_inter_iff, mem_iInter, mem_ofPred_eq, K_dual]
    refine ⟨?_, fun ⟨⟨hf1, hfmul⟩, hfbnd⟩ ↦
      ⟨⟨{ toFun := f, map_one' := hf1, map_mul' := hfmul }, f.continuous⟩, hfbnd, rfl⟩⟩
    rintro ⟨γ, hγ, hfeq⟩
    subst hfeq
    exact ⟨⟨γ.map_one, fun x y ↦ γ.map_mul x y⟩, hγ⟩
  have hS_closed : IsClosed S := by
    rw [hS_eq]
    refine ((isClosed_eq (continuous_eval_const 1) continuous_const).inter
      (isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
        isClosed_eq (continuous_eval_const (x * y))
          ((continuous_eval_const x).mul (continuous_eval_const y)))).inter
      (isClosed_iInter fun u ↦ isClosed_iInter fun _ ↦
        isClosed_le ((continuous_subtype_val.comp
          (continuous_eval_const u)).sub continuous_const).norm continuous_const)
  have hS_equi : Equicontinuous (fun f : S ↦ (f.1 : G₀ → Circle)) := by
    intro x₀
    have hbas : (uniformity Circle).HasBasis (fun ε : ℝ ↦ 0 < ε)
        (fun ε ↦ {p : Circle × Circle | dist p.1 p.2 < ε}) := Metric.uniformity_basis_dist
    rw [hbas.equicontinuousAt_iff_right]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    let W : Set G₀ := ⋂ k ∈ Finset.Icc 1 (N + 1), (fun u : G₀ ↦ u ^ k) ⁻¹' V₀
    have hW_nhds : W ∈ 𝓝 (1 : G₀) := (Filter.biInter_finset_mem _).mpr fun k _ ↦
      (continuous_pow k).continuousAt.preimage_mem_nhds
        (by simpa [one_pow] using hV₀_open.mem_nhds h1V₀)
    have hU_nhds : (fun x : G₀ ↦ x₀⁻¹ * x) ⁻¹' W ∈ 𝓝 x₀ :=
      (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds
        (by simpa [inv_mul_cancel] using hW_nhds)
    filter_upwards [hU_nhds] with x hxU f
    obtain ⟨γ, hγ, hγ_eq⟩ := f.2
    rw [dist_comm, ← hγ_eq]
    change dist ((γ x : Circle) : ℂ) ((γ x₀ : Circle) : ℂ) < ε
    rw [Complex.dist_eq]
    let z : Circle := γ (x₀⁻¹ * x)
    have hpow_le : ∀ k ∈ Finset.Icc 1 (N + 1), ‖((z : ℂ)) ^ k - 1‖ ≤ 1 / 2 := fun k hk ↦ by
      have hzk : ((z : ℂ)) ^ k = ((γ ((x₀⁻¹ * x) ^ k) : Circle) : ℂ) := by
        simp [z, _root_.map_pow]
      rw [hzk]
      exact hγ ((x₀⁻¹ * x) ^ k) (Set.mem_iInter₂.mp hxU k hk)
    have hmul_eq : (γ x : ℂ) - (γ x₀ : ℂ) = (γ x₀ : ℂ) * ((z : ℂ) - 1) := by
      conv_lhs => rw [(mul_inv_cancel_left x₀ x).symm, _root_.map_mul γ, Circle.coe_mul]
      ring
    rw [hmul_eq, norm_mul, Circle.norm_coe, one_mul]
    exact (norm_sub_one_le_of_forall_pow_le N hpow_le).trans_lt (by simpa [one_div] using hN)
  have hS_comp : IsCompact S := PaperLib.ContinuousMap.isCompact_iff_equicontinuous.mpr
    ⟨hS_closed, hS_equi, fun _ ↦
      IsCompact.of_isClosed_subset isCompact_univ isClosed_closure (subset_univ _)⟩
  exact (⟨rfl⟩ : IsInducing
    (ContinuousMonoidHom.toContinuousMap : PontryaginDual G₀ → C(G₀, Circle))).isCompact_iff.mpr
    hS_comp

omit [MeasurableSpace (PontryaginDual G₀)] [BorelSpace (PontryaginDual G₀)] in
/-- Riemann–Lebesgue lemma for $C_c(G_0, \mathbb{C})$: `l1FourierTransform μ₀ a` vanishes at
infinity on `PontryaginDual G₀`. -/
private lemma tendsto_cocompact_l1FourierTransform_cc (μ₀ : Measure G₀) [μ₀.IsHaarMeasure]
    (a : CompactlySupportedContinuousMap G₀ ℂ) :
    Tendsto (l1FourierTransform μ₀ a) (cocompact (PontryaginDual G₀)) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨K₀, hK₀_comp, hK₀_nhds⟩ := exists_compact_mem_nhds (1 : G₀)
  let S : Set G₀ := K₀⁻¹ * tsupport (a : G₀ → ℂ)
  have hS_comp : IsCompact S := hK₀_comp.inv.mul a.hasCompactSupport
  have hS_meas : MeasurableSet S := hS_comp.isClosed.measurableSet
  let C : ℝ := μ₀.real S + 1
  have hC_pos : 0 < C := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg one_pos
  let W : Set (G₀ × G₀) := {p : G₀ × G₀ | ‖a (p.1 * p.2) - a p.2‖ < ε / (4 * C)}
  have hW_open : IsOpen W :=
    isOpen_lt ((a.continuous.comp (continuous_fst.mul continuous_snd)).sub
      (a.continuous.comp continuous_snd)).norm continuous_const
  have h1S : ({(1 : G₀)} : Set G₀) ×ˢ S ⊆ W := by
    rintro ⟨u, x⟩ ⟨hu, _⟩
    rw [Set.mem_singleton_iff] at hu
    subst hu
    simp only [W, mem_ofPred_eq, one_mul, sub_self, norm_zero]
    positivity
  obtain ⟨U₀, V₀, hU₀_open, _, h1U₀, hSV₀, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton hS_comp hW_open h1S
  have h1V_mem : (1 : G₀) ∈ U₀ ∩ interior K₀ :=
    ⟨h1U₀ (Set.mem_singleton 1), mem_interior_iff_mem_nhds.mpr hK₀_nhds⟩
  let K_dual : Set (PontryaginDual G₀) :=
    {γ : PontryaginDual G₀ | ∀ u ∈ U₀ ∩ interior K₀,
      ‖(γ u : ℂ) - ((1 : PontryaginDual G₀) u : ℂ)‖ ≤ 1 / 2}
  have hK_dual_comp : IsCompact K_dual := by
    have heq : K_dual =
        {γ : PontryaginDual G₀ | ∀ u ∈ U₀ ∩ interior K₀, ‖(γ u : ℂ) - 1‖ ≤ 1 / 2} := by
      ext γ
      simp only [K_dual, mem_ofPred_eq, PontryaginDual.one_apply, Circle.coe_one]
    rw [heq]
    exact isCompact_nhds_ball_pontryaginDual (hU₀_open.inter isOpen_interior) h1V_mem
  rw [Filter.eventually_iff_exists_mem]
  refine ⟨K_dualᶜ, Filter.mem_cocompact.mpr ⟨K_dual, hK_dual_comp, subset_rfl⟩, fun χ hχ ↦ ?_⟩
  simp only [K_dual, mem_compl_iff, mem_ofPred_eq, not_forall, not_le, PontryaginDual.one_apply,
    Circle.coe_one] at hχ
  obtain ⟨u, ⟨huU₀, huK₀_int⟩, hχu⟩ := hχ
  have huK₀ : u ∈ K₀ := interior_subset huK₀_int
  have ha_int : Integrable (a : G₀ → ℂ) μ₀ :=
    a.continuous.integrable_of_hasCompactSupport a.hasCompactSupport
  have hshift_int : Integrable (fun x : G₀ ↦ a (u * x)) μ₀ :=
    ((MeasureTheory.measurePreserving_mul_left μ₀ u).integrable_comp_emb
      (Homeomorph.mulLeft u).measurableEmbedding).mpr ha_int
  have hdiff_eq : (1 - (χ u : ℂ)) * l1FourierTransform μ₀ a χ =
      l1FourierTransform μ₀ (fun x ↦ a x - a (u * x)) χ := by
    rw [l1FourierTransform_def, l1FourierTransform_def, ← integral_const_mul]
    have hsub_int : Integrable (fun x : G₀ ↦ (a x - a (u * x)) * star (χ x : ℂ)) μ₀ :=
      PontryaginDual.integrable_mul_star_char (ha_int.sub hshift_int) χ
    have h1_int : Integrable (fun x : G₀ ↦ a x * star (χ x : ℂ)) μ₀ :=
      PontryaginDual.integrable_mul_star_char ha_int χ
    have h2_int : Integrable (fun x : G₀ ↦ a (u * x) * star (χ x : ℂ)) μ₀ :=
      PontryaginDual.integrable_mul_star_char hshift_int χ
    have hlin : (∫ x, (a x - a (u * x)) * star (χ x : ℂ) ∂μ₀) =
        (∫ x, a x * star (χ x : ℂ) ∂μ₀) - ∫ x, a (u * x) * star (χ x : ℂ) ∂μ₀ := by
      rw [← integral_sub h1_int h2_int]
      refine integral_congr_ae (.of_forall fun x ↦ by ring)
    rw [hlin]
    have hmul_left : (∫ x, a (u * x) * star (χ x : ℂ) ∂μ₀) =
        (χ u : ℂ) * ∫ x, a x * star (χ x : ℂ) ∂μ₀ := by
      have hrew : (fun x : G₀ ↦ a (u * x) * star (χ x : ℂ)) =
          fun x : G₀ ↦ (χ u : ℂ) * (a (u * x) * star (χ (u * x) : ℂ)) := by
        ext x
        calc a (u * x) * star (χ x : ℂ)
            = a (u * x) * (star (χ x : ℂ) * ((χ u : ℂ) * star (χ u : ℂ))) := by
                rw [RCLike.star_def, Complex.mul_conj', Circle.norm_coe]
                norm_num
          _ = (χ u : ℂ) * (a (u * x) * (star (χ u : ℂ) * star (χ x : ℂ))) := by ring
          _ = (χ u : ℂ) * (a (u * x) * star (χ (u * x) : ℂ)) := by
                rw [← star_mul, mul_comm (χ x : ℂ) (χ u : ℂ), ← Circle.coe_mul, ← map_mul χ u x]
      rw [hrew, integral_const_mul,
        MeasureTheory.integral_mul_left_eq_self (fun x : G₀ ↦ a x * star (χ x : ℂ)) u]
    rw [hmul_left, ← integral_const_mul, ← integral_sub h1_int (h1_int.const_mul (χ u : ℂ))]
    exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; ring)
  have hnorm_prod : ‖(1 - (χ u : ℂ)) * l1FourierTransform μ₀ a χ‖ ≤ ε / 4 := by
    rw [hdiff_eq]
    refine (PontryaginDual.norm_l1FourierTransform_le μ₀ _ χ).trans ?_
    have hdom : (fun x : G₀ ↦ ‖a x - a (u * x)‖) ≤ S.indicator (fun _ ↦ ε / (4 * C)) := by
      intro x
      by_cases hxS : x ∈ S
      · rw [Set.indicator_of_mem hxS]
        dsimp only
        rw [norm_sub_rev]
        exact (hUV (Set.mk_mem_prod huU₀ (hSV₀ hxS))).le
      · rw [Set.indicator_of_notMem hxS]
        have hx1 : x ∉ tsupport (a : G₀ → ℂ) := fun hm ↦
          hxS (Set.mem_mul.mpr ⟨1, Set.mem_inv.mpr
            (by rw [inv_one]; exact mem_of_mem_nhds hK₀_nhds), x, hm, one_mul x⟩)
        have hx2 : u * x ∉ tsupport (a : G₀ → ℂ) := fun hm ↦
          hxS (Set.mem_mul.mpr ⟨u⁻¹, Set.mem_inv.mpr (by rw [inv_inv]; exact huK₀),
            u * x, hm, inv_mul_cancel_left u x⟩)
        dsimp only
        rw [image_eq_zero_of_notMem_tsupport hx1, image_eq_zero_of_notMem_tsupport hx2,
          sub_zero, norm_zero]
    have hind_int : Integrable (S.indicator fun _ ↦ ε / (4 * C)) μ₀ :=
      (integrableOn_const hS_comp.measure_lt_top.ne).integrable_indicator hS_meas
    refine (integral_mono (ha_int.sub hshift_int).norm hind_int hdom).trans ?_
    rw [integral_indicator_const _ hS_meas, smul_eq_mul]
    have hle : μ₀.real S * (ε / (4 * C)) ≤ C * (ε / (4 * C)) :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
    refine hle.trans_eq ?_
    dsimp only [C]
    field_simp [hC_pos.ne']
  rw [dist_zero_right]
  have hhalf : (1 / 2 : ℝ) < ‖1 - (χ u : ℂ)‖ := by rwa [norm_sub_rev]
  have hmul_lt : (1 / 2 : ℝ) * ‖l1FourierTransform μ₀ a χ‖ ≤ ε / 4 := by
    calc (1 / 2 : ℝ) * ‖l1FourierTransform μ₀ a χ‖
        ≤ ‖1 - (χ u : ℂ)‖ * ‖l1FourierTransform μ₀ a χ‖ :=
          mul_le_mul_of_nonneg_right hhalf.le (norm_nonneg _)
      _ = ‖(1 - (χ u : ℂ)) * l1FourierTransform μ₀ a χ‖ := (norm_mul _ _).symm
      _ ≤ ε / 4 := hnorm_prod
  linarith

/-- The $L^1$ Fourier transform of `a : CompactlySupportedContinuousMap G₀ ℂ` viewed as an element
of `C₀(PontryaginDual G₀, ℂ)`. -/
@[nolint defsWithUnderscore]
def l1FourierTransformC0 (μ₀ : Measure G₀) [μ₀.IsHaarMeasure] [μ₀.Regular]
    (a : CompactlySupportedContinuousMap G₀ ℂ) : C₀(PontryaginDual G₀, ℂ) where
  toFun := l1FourierTransform μ₀ a
  continuous_toFun := PontryaginDual.continuous_l1FourierTransform
    (a.continuous.integrable_of_hasCompactSupport a.hasCompactSupport)
  zero_at_infty' := tendsto_cocompact_l1FourierTransform_cc μ₀ a

omit [MeasurableSpace (PontryaginDual G₀)] [BorelSpace (PontryaginDual G₀)] in
@[simp]
theorem l1FourierTransformC0_apply (μ₀ : Measure G₀) [μ₀.IsHaarMeasure] [μ₀.Regular]
    (a : CompactlySupportedContinuousMap G₀ ℂ) (χ : PontryaginDual G₀) :
    l1FourierTransformC0 μ₀ a χ = l1FourierTransform μ₀ a χ := by rfl

omit [T2Space G₀] [MeasurableSpace (PontryaginDual G₀)] [BorelSpace (PontryaginDual G₀)] in
private lemma exists_cc_l1FourierTransform_ne_zero (μ₀ : Measure G₀) [μ₀.IsHaarMeasure]
    (χ₀ : PontryaginDual G₀) :
    ∃ a : CompactlySupportedContinuousMap G₀ ℂ, l1FourierTransform μ₀ a χ₀ ≠ 0 := by
  obtain ⟨g, hg1, _, hg_supp, hg_range⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_singleton (x := (1 : G₀))) isClosed_empty (disjoint_empty _)
  refine ⟨⟨⟨fun x ↦ (g x : ℂ) * (χ₀ x : ℂ), (Complex.continuous_ofReal.comp g.continuous).mul
    (continuous_subtype_val.comp (map_continuous χ₀))⟩,
    HasCompactSupport.of_support_subset_isCompact hg_supp fun x hx ↦ by
      by_contra hnot; exact hx (by simp [image_eq_zero_of_notMem_tsupport hnot])⟩, ?_⟩
  have hpos := g.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (μ := μ₀) hg_supp
    (fun x ↦ (hg_range x).1) (x := 1) (by simp [hg1 (mem_singleton 1)])
  have hval : l1FourierTransform μ₀ (fun x ↦ (g x : ℂ) * (χ₀ x : ℂ)) χ₀ =
      ((∫ x, g x ∂μ₀ : ℝ) : ℂ) := by
    rw [l1FourierTransform_def, ← Complex.ofRealCLM_apply, ← Complex.ofRealCLM.integral_comp_comm
      (g.continuous.integrable_of_hasCompactSupport (μ := μ₀) hg_supp)]
    exact integral_congr_ae (.of_forall fun x ↦ by
      dsimp only; rw [mul_assoc, RCLike.star_def, Complex.mul_conj', Circle.norm_coe]; norm_num)
  exact hval ▸ Complex.ofReal_ne_zero.mpr hpos.ne'

private def ccStar (a : CompactlySupportedContinuousMap G₀ ℂ) :
    CompactlySupportedContinuousMap G₀ ℂ where
  toFun x := star (a x⁻¹)
  continuous_toFun := continuous_star.comp (a.continuous.comp continuous_inv)
  hasCompactSupport' := by
    refine HasCompactSupport.of_support_subset_isCompact a.hasCompactSupport.inv fun x hx ↦ ?_
    by_contra hnot
    exact hx (by simp [image_eq_zero_of_notMem_tsupport (fun hm ↦ hnot (Set.mem_inv.mpr hm))])

omit [T2Space G₀] [MeasurableSpace (PontryaginDual G₀)] [BorelSpace (PontryaginDual G₀)] in
private lemma l1FourierTransform_ccStar (μ₀ : Measure G₀) [μ₀.IsHaarMeasure] [μ₀.Regular]
    (a : CompactlySupportedContinuousMap G₀ ℂ) (χ : PontryaginDual G₀) :
    l1FourierTransform μ₀ (ccStar a) χ = star (l1FourierTransform μ₀ a χ) := by
  have huni := MeasureTheory.isUnimodularGroup_of_commGroup G₀
  have _ : μ₀.IsInvInvariant := by
    refine ⟨?_⟩
    rw [MeasureTheory.Measure.inv_eq_withDensity_modularCharacter_of_regular μ₀]
    have h1 : (fun x : G₀ ↦ (MeasureTheory.Measure.modularCharacter x : ℝ≥0∞)) = 1 :=
      funext fun x ↦ by rw [huni x, ENNReal.coe_one]; rfl
    rw [h1, MeasureTheory.withDensity_one]
  rw [l1FourierTransform_def, l1FourierTransform_def, RCLike.star_def, ← integral_conj]
  rw [← MeasureTheory.integral_inv_eq_self
    (fun x : G₀ ↦ (starRingEnd ℂ) (a x * (starRingEnd ℂ) ↑(χ x))) μ₀]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  have hpt : (star (a x⁻¹)) * (starRingEnd ℂ) (χ x : ℂ) =
      (starRingEnd ℂ) (a x⁻¹ * (starRingEnd ℂ) (χ x⁻¹ : ℂ)) := by
    rw [map_mul (starRingEnd ℂ), Complex.conj_conj, map_inv χ x, Circle.coe_inv_eq_conj]
    rfl
  exact hpt

/-- Compactly supported group convolution $(a * b)(x) = \int_{G_0} a(xy)\,b(y^{-1})\,d\mu_0(y)$
for `a b : CompactlySupportedContinuousMap G₀ ℂ`. -/
@[nolint defsWithUnderscore]
def ccConv (μ₀ : Measure G₀) [μ₀.IsHaarMeasure]
    (a b : CompactlySupportedContinuousMap G₀ ℂ) : CompactlySupportedContinuousMap G₀ ℂ where
  toFun x := ∫ y : G₀, a (x * y) * star (ccStar b y) ∂μ₀
  continuous_toFun := by
    let sb : CompactlySupportedContinuousMap G₀ ℂ := ccStar b
    have h_eq : (fun x : G₀ ↦ ∫ y : G₀, a (x * y) * star (sb y) ∂μ₀) =
        fun x : G₀ ↦ ∫ y : G₀, a y * star (sb (x⁻¹ * y)) ∂μ₀ := by
      ext x
      rw [← MeasureTheory.integral_mul_left_eq_self
        (fun y : G₀ ↦ a y * star (sb (x⁻¹ * y))) x]
      exact integral_congr_ae (.of_forall fun y ↦ by dsimp only; rw [inv_mul_cancel_left])
    rw [h_eq, continuous_iff_continuousAt]
    intro x₀
    let M : ℝ := ∫ y : G₀, ‖a y‖ ∂μ₀
    have hM_nonneg : 0 ≤ M := integral_nonneg fun _ ↦ norm_nonneg _
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have hC_pos : 0 < M + 1 := by linarith
    let δ : ℝ := ε / (2 * (M + 1))
    have hδ_pos : 0 < δ := by positivity
    let W : Set (G₀ × G₀) := {p : G₀ × G₀ | ‖sb (p.1⁻¹ * p.2) - sb (x₀⁻¹ * p.2)‖ < δ}
    have hW_open : IsOpen W :=
      isOpen_lt ((sb.continuous.comp (continuous_fst.inv.mul continuous_snd)).sub
        (sb.continuous.comp (continuous_const.mul continuous_snd))).norm continuous_const
    have hx₀_sub : ({x₀} : Set G₀) ×ˢ tsupport (a : G₀ → ℂ) ⊆ W := by
      rintro ⟨x, y⟩ ⟨hx, _⟩
      rw [Set.mem_singleton_iff] at hx
      subst hx
      simp only [W, Set.mem_ofPred_eq, sub_self, norm_zero, hδ_pos]
    obtain ⟨U₀, V₀, hU₀_open, _, h1U₀, hSV₀, hUV⟩ :=
      generalized_tube_lemma isCompact_singleton a.hasCompactSupport hW_open hx₀_sub
    filter_upwards [hU₀_open.mem_nhds (h1U₀ (Set.mem_singleton x₀))] with x hxU₀
    have ha_int : Integrable (a : G₀ → ℂ) μ₀ :=
      a.continuous.integrable_of_hasCompactSupport a.hasCompactSupport
    obtain ⟨Msb, hMsb⟩ := sb.continuous.bounded_above_of_compact_support sb.hasCompactSupport
    have hint : ∀ z : G₀, Integrable (fun y : G₀ ↦ a y * star (sb (z⁻¹ * y))) μ₀ := fun z ↦
      (ha_int.norm.const_mul Msb).mono'
        (ha_int.aestronglyMeasurable.mul
          (continuous_star.comp (sb.continuous.comp
            (continuous_const.mul continuous_id))).aestronglyMeasurable)
        (.of_forall fun y ↦ by
          rw [norm_mul, norm_star, mul_comm]
          exact mul_le_mul_of_nonneg_right (hMsb (z⁻¹ * y)) (norm_nonneg _))
    rw [dist_eq_norm, ← integral_sub (hint x) (hint x₀)]
    calc ‖∫ y : G₀, (a y * star (sb (x⁻¹ * y)) - a y * star (sb (x₀⁻¹ * y))) ∂μ₀‖
        ≤ ∫ y : G₀, ‖a y * star (sb (x⁻¹ * y)) - a y * star (sb (x₀⁻¹ * y))‖ ∂μ₀ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ y : G₀, δ * ‖a y‖ ∂μ₀ := by
          refine integral_mono ((hint x).sub (hint x₀)).norm (ha_int.norm.const_mul δ) fun y ↦ ?_
          by_cases hy : y ∈ tsupport (a : G₀ → ℂ)
          · have hdiff : a y * star (sb (x⁻¹ * y)) - a y * star (sb (x₀⁻¹ * y)) =
                a y * star (sb (x⁻¹ * y) - sb (x₀⁻¹ * y)) := by rw [star_sub, mul_sub]
            rw [hdiff, norm_mul, norm_star, mul_comm]
            exact mul_le_mul_of_nonneg_right (hUV (Set.mk_mem_prod hxU₀ (hSV₀ hy))).le
              (norm_nonneg _)
          · rw [image_eq_zero_of_notMem_tsupport hy, zero_mul, zero_mul, sub_zero, norm_zero,
              mul_zero]
      _ = δ * M := integral_const_mul δ _
      _ ≤ δ * (M + 1) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hδ_pos.le
      _ = ε / 2 := by dsimp only [δ]; field_simp [hC_pos.ne']
      _ < ε := half_lt_self hε
  hasCompactSupport' := PontryaginDual.hasCompactSupport_convStar μ₀ a (ccStar b)

omit [T2Space G₀] [MeasurableSpace (PontryaginDual G₀)] [BorelSpace (PontryaginDual G₀)] in
/-- Multiplicativity of `l1FourierTransform` on `ccConv μ₀ a b`. -/
theorem l1FourierTransform_ccConv (μ₀ : Measure G₀) [μ₀.IsHaarMeasure] [μ₀.Regular]
    (a b : CompactlySupportedContinuousMap G₀ ℂ) (χ : PontryaginDual G₀) :
    l1FourierTransform μ₀ (ccConv μ₀ a b) χ =
      l1FourierTransform μ₀ a χ * l1FourierTransform μ₀ b χ := by
  change l1FourierTransform μ₀ (fun x : G₀ ↦ ∫ y : G₀, a (x * y) * star (ccStar b y) ∂μ₀) χ =
    l1FourierTransform μ₀ a χ * l1FourierTransform μ₀ b χ
  rw [PontryaginDual.l1FourierTransform_convStar μ₀ a (ccStar b) χ,
    l1FourierTransform_ccStar μ₀ b χ, star_star]

omit [MeasurableSpace (PontryaginDual G₀)] [BorelSpace (PontryaginDual G₀)] in
/-- Every element of the non-unital star-subalgebra generated by `{l1FourierTransformC0 μ₀ a}`
is the Fourier transform of some `a : CompactlySupportedContinuousMap G₀ ℂ`. -/
theorem exists_cc_eq_of_mem_adjoin (μ₀ : Measure G₀) [μ₀.IsHaarMeasure] [μ₀.Regular]
    {g : C₀(PontryaginDual G₀, ℂ)}
    (hg : g ∈ NonUnitalStarAlgebra.adjoin ℂ (Set.range (l1FourierTransformC0 μ₀))) :
    ∃ a : CompactlySupportedContinuousMap G₀ ℂ, g = l1FourierTransformC0 μ₀ a := by
  induction hg using NonUnitalStarAlgebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    exact ⟨a, rfl⟩
  | add x y _ _ ha hb =>
    obtain ⟨a, ha⟩ := ha
    obtain ⟨b, hb⟩ := hb
    refine ⟨a + b, ?_⟩
    ext χ
    rw [ha, hb]
    change l1FourierTransform μ₀ a χ + l1FourierTransform μ₀ b χ =
      l1FourierTransform μ₀ (a + b : CompactlySupportedContinuousMap G₀ ℂ) χ
    rw [l1FourierTransform_def, l1FourierTransform_def, l1FourierTransform_def]
    have ha_int := PontryaginDual.integrable_mul_star_char
      (a.continuous.integrable_of_hasCompactSupport (μ := μ₀) a.hasCompactSupport) χ
    have hb_int := PontryaginDual.integrable_mul_star_char
      (b.continuous.integrable_of_hasCompactSupport (μ := μ₀) b.hasCompactSupport) χ
    have hsum : (∫ t : G₀, a t * star (χ t : ℂ) ∂μ₀) + ∫ t : G₀, b t * star (χ t : ℂ) ∂μ₀ =
        ∫ t : G₀, (a t * star (χ t : ℂ) + b t * star (χ t : ℂ)) ∂μ₀ :=
      (integral_add ha_int hb_int).symm
    refine hsum.trans (integral_congr_ae (.of_forall fun t ↦ ?_))
    change a t * star (χ t : ℂ) + b t * star (χ t : ℂ) = (a t + b t) * star (χ t : ℂ)
    ring
  | zero =>
    refine ⟨(0 : CompactlySupportedContinuousMap G₀ ℂ), ?_⟩
    ext χ
    change (0 : ℂ) = l1FourierTransform μ₀ (0 : G₀ → ℂ) χ
    exact (PontryaginDual.l1FourierTransform_zero μ₀ χ).symm
  | mul x y _ _ ha hb =>
    obtain ⟨a, ha⟩ := ha
    obtain ⟨b, hb⟩ := hb
    refine ⟨ccConv μ₀ a b, ?_⟩
    ext χ
    rw [ha, hb]
    change (l1FourierTransformC0 μ₀ a * l1FourierTransformC0 μ₀ b) χ =
      l1FourierTransform μ₀ (ccConv μ₀ a b) χ
    exact (l1FourierTransform_ccConv μ₀ a b χ).symm
  | smul c x _ ha =>
    obtain ⟨a, ha⟩ := ha
    refine ⟨c • a, ?_⟩
    ext χ
    rw [ha]
    change c * l1FourierTransform μ₀ a χ =
      l1FourierTransform μ₀ (c • a : CompactlySupportedContinuousMap G₀ ℂ) χ
    rw [l1FourierTransform_def, l1FourierTransform_def, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun t ↦ by
      change c * (a t * star (χ t : ℂ)) = (c * a t) * star (χ t : ℂ)
      ring)
  | star x _ ha =>
    obtain ⟨a, ha⟩ := ha
    refine ⟨ccStar a, ?_⟩
    ext χ
    rw [ha]
    change star (l1FourierTransform μ₀ a χ) = l1FourierTransform μ₀ (ccStar a) χ
    exact (l1FourierTransform_ccStar μ₀ a χ).symm

omit [MeasurableSpace (PontryaginDual G₀)] [BorelSpace (PontryaginDual G₀)] in
/-- Density of `{l1FourierTransformC0 μ₀ a | a : CompactlySupportedContinuousMap G₀ ℂ}` in
`C₀(PontryaginDual G₀, ℂ)`. -/
theorem fourierTransformC0_adjoin_topologicalClosure_eq_top
    (μ₀ : Measure G₀) [μ₀.IsHaarMeasure] [μ₀.Regular] :
    (NonUnitalStarAlgebra.adjoin ℂ (Set.range (l1FourierTransformC0 μ₀))).topologicalClosure =
      (⊤ : NonUnitalStarSubalgebra ℂ C₀(PontryaginDual G₀, ℂ)) := by
  let A := NonUnitalStarAlgebra.adjoin ℂ (Set.range (l1FourierTransformC0 μ₀))
  refine ZeroAtInftyContinuousMap.nonUnitalStarSubalgebra_topologicalClosure_eq_top A ?_ ?_
  · intro χ₁ χ₂ hne
    have hdiff : ∃ x₀ : G₀, χ₁ x₀ ≠ χ₂ x₀ := by
      by_contra hall
      push Not at hall
      exact hne (PontryaginDual.ext hall)
    obtain ⟨x₀, hx₀⟩ := hdiff
    obtain ⟨a₀, ha₀⟩ := exists_cc_l1FourierTransform_ne_zero μ₀ χ₁
    by_cases h12 : l1FourierTransform μ₀ a₀ χ₁ ≠ l1FourierTransform μ₀ a₀ χ₂
    · exact ⟨l1FourierTransformC0 μ₀ a₀,
        NonUnitalStarAlgebra.subset_adjoin ℂ _ ⟨a₀, rfl⟩, h12⟩
    · push Not at h12
      let a₁ : CompactlySupportedContinuousMap G₀ ℂ :=
        ⟨⟨fun x ↦ a₀ (x₀⁻¹ * x), a₀.continuous.comp (continuous_const.mul continuous_id)⟩,
          HasCompactSupport.of_support_subset_isCompact
            ((Homeomorph.mulLeft x₀⁻¹).isClosedEmbedding.isCompact_preimage a₀.hasCompactSupport)
            fun _ hx ↦ subset_tsupport _ hx⟩
      refine ⟨l1FourierTransformC0 μ₀ a₁,
        NonUnitalStarAlgebra.subset_adjoin ℂ _ ⟨a₁, rfl⟩, ?_⟩
      dsimp only [l1FourierTransformC0, ZeroAtInftyContinuousMap.coe_mk]
      have hshift : ∀ χ : PontryaginDual G₀,
          l1FourierTransform μ₀ a₁ χ = star (χ x₀ : ℂ) * l1FourierTransform μ₀ a₀ χ := by
        intro χ
        rw [l1FourierTransform_def, l1FourierTransform_def]
        have hrew : (fun x : G₀ ↦ a₀ (x₀⁻¹ * x) * star (χ x : ℂ)) =
            fun x : G₀ ↦ star (χ x₀ : ℂ) * (a₀ (x₀⁻¹ * x) * star (χ (x₀⁻¹ * x) : ℂ)) := by
          ext x
          calc a₀ (x₀⁻¹ * x) * star (χ x : ℂ)
              = a₀ (x₀⁻¹ * x) * (star (χ x : ℂ) * ((χ x₀ : ℂ) * star (χ x₀ : ℂ))) := by
                  rw [RCLike.star_def, Complex.mul_conj', Circle.norm_coe]
                  norm_num
            _ = star (χ x₀ : ℂ) * (a₀ (x₀⁻¹ * x) * ((χ x₀ : ℂ) * star (χ x : ℂ))) := by ring
            _ = star (χ x₀ : ℂ) * (a₀ (x₀⁻¹ * x) * star (χ (x₀⁻¹ * x) : ℂ)) := by
                  have hx' : (χ x₀ : ℂ) * star (χ x : ℂ) = star (χ (x₀⁻¹ * x) : ℂ) := by
                    rw [_root_.map_mul χ x₀⁻¹ x, Circle.coe_mul, star_mul,
                      _root_.map_inv χ x₀, Circle.coe_inv_eq_conj, ← RCLike.star_def,
                      star_star, mul_comm]
                  rw [hx']
        have hfun : (fun x : G₀ ↦ a₁ x * star (χ x : ℂ)) =
            fun x : G₀ ↦ a₀ (x₀⁻¹ * x) * star (χ x : ℂ) := rfl
        have hleft := MeasureTheory.integral_mul_left_eq_self
          (fun x : G₀ ↦ a₀ x * star (χ x : ℂ)) x₀⁻¹ (μ := μ₀)
        calc ∫ x : G₀, a₁ x * star (χ x : ℂ) ∂μ₀
            = ∫ x : G₀, a₀ (x₀⁻¹ * x) * star (χ x : ℂ) ∂μ₀ := by rw [hfun]
          _ = ∫ x : G₀, star (χ x₀ : ℂ) * (a₀ (x₀⁻¹ * x) * star (χ (x₀⁻¹ * x) : ℂ)) ∂μ₀ := by
              rw [hrew]
          _ = star (χ x₀ : ℂ) * ∫ x : G₀, a₀ (x₀⁻¹ * x) * star (χ (x₀⁻¹ * x) : ℂ) ∂μ₀ :=
              integral_const_mul _ _
          _ = star (χ x₀ : ℂ) * ∫ x : G₀, a₀ x * star (χ x : ℂ) ∂μ₀ := by rw [hleft]
      rw [hshift χ₁, hshift χ₂, ← h12]
      intro heq
      exact hx₀ (Subtype.ext (star_injective (mul_right_cancel₀ ha₀ heq)))
  · intro χ₀
    obtain ⟨a₀, ha₀⟩ := exists_cc_l1FourierTransform_ne_zero μ₀ χ₀
    exact ⟨l1FourierTransformC0 μ₀ a₀, NonUnitalStarAlgebra.subset_adjoin ℂ _ ⟨a₀, rfl⟩, ha₀⟩

end FourierC0Density

end Papers.arxiv_2307_12007

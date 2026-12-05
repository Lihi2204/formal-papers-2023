module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Ciaci, "On the transfinite
   symmetric strong diameter two property", arXiv:2302.14414, https://arxiv.org/abs/2302.14414v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_14414.Defs
public import PaperLib.Topology.Metrizable.CardinalInvariants
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic

import PaperLib.MeasureTheory.Measure.C0RieszMarkov
import PaperLib.Topology.ContinuousMap.Cocompact.Density
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Separation.Regular

/-!
# Transfinite Symmetric Strong Diameter Two Properties in $C_0(X)$ Spaces

This module formalizes the cardinal invariants and Theorem 3.1 from Section 3 of Stefano Ciaci,
*On the transfinite symmetric strong diameter
two property* (`arXiv:2302.14414`):

- `Papers.arxiv_2302_14414.densityChar`, `Papers.arxiv_2302_14414.cellularityChar`,
  `Papers.arxiv_2302_14414.cellularityChar_le_densityChar`: the infinite-normalized density
  character $\mathrm{dens}(X) := d(X) + \aleph_0$, cellularity
  $\mathrm{cell}(X) := c(X) + \aleph_0$, and the fundamental inequality
  $\mathrm{cell}(X) \le \mathrm{dens}(X)$.
- `Papers.arxiv_2302_14414.c0_not_hasTransfiniteSSD2P_succ_density`,
  `Papers.arxiv_2302_14414.c0_hasTransfiniteASSD2P_cellularity`
  (Theorem 3.1): for any locally compact Hausdorff space $X$
  (and in particular any $T_4$ locally compact space), $C_0(X, \mathbb{R})$ fails
  $\mathrm{SSD2P}_{\mathrm{dens}(X)^+}$, whereas for any $T_4$ locally compact space $X$ with
  $\mathrm{cell}(X) > \aleph_0$, $C_0(X, \mathbb{R})$ enjoys
  $\mathrm{1\text{-}ASSD2P}_{\mathrm{cell}(X)}$.

## Source correspondence

- `main.tex`, `\label{section: C_0(X) spaces}` (lines 388–442).

## Formalization notes

None.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped Cardinal ENNReal ZeroAtInfty

namespace Papers.arxiv_2302_14414

universe u

/-! ### Density character and cellularity (`\label{section: C_0(X) spaces}`, lines 392–400) -/

section CardinalInvariants

variable (X : Type u) [TopologicalSpace X]

/-- The **density character** $\mathrm{dens}(X) := \min\{|\mathscr{D}| : \mathscr{D} \subset X
\text{ dense}\} + \aleph_0$ (line 394 of `main.tex`). -/
noncomputable def densityChar : Cardinal.{u} :=
  TopologicalSpace.topologicalDensity X + ℵ₀

/-- The **cellularity** $\mathrm{cell}(X) := \sup\{|\mathscr{C}| : \mathscr{C} \text{ cellular
family in } X\} + \aleph_0$ (line 398 of `main.tex`). -/
noncomputable def cellularityChar : Cardinal.{u} :=
  TopologicalSpace.cellularity X + ℵ₀

variable {X}

/-- Definitional unfolding of `densityChar`. -/
@[simp, grind =]
theorem densityChar_def :
    densityChar X = TopologicalSpace.topologicalDensity X + ℵ₀ :=
  rfl

/-- Definitional unfolding of `cellularityChar`. -/
@[simp, grind =]
theorem cellularityChar_def :
    cellularityChar X = TopologicalSpace.cellularity X + ℵ₀ :=
  rfl

/-- `densityChar X` is always an infinite cardinal (`≥ ℵ₀`). -/
theorem aleph0_le_densityChar : ℵ₀ ≤ densityChar X :=
  le_add_self

/-- `cellularityChar X` is always an infinite cardinal (`≥ ℵ₀`). -/
theorem aleph0_le_cellularityChar : ℵ₀ ≤ cellularityChar X :=
  le_add_self

/-- Fundamental inequality $\mathrm{cell}(X) \le \mathrm{dens}(X)$ (line 400 of `main.tex`). -/
theorem cellularityChar_le_densityChar : cellularityChar X ≤ densityChar X := by
  classical
  have hle : TopologicalSpace.cellularity X ≤ TopologicalSpace.topologicalDensity X := by
    refine csSup_le (TopologicalSpace.nonempty_cellularity_set (X := X)) ?_
    rintro _ ⟨C, hC, rfl⟩
    refine le_csInf (TopologicalSpace.nonempty_topologicalDensity_set (X := X)) ?_
    rintro _ ⟨D, hD, rfl⟩
    have hex : ∀ U : C, ∃ x : D, x.1 ∈ U.1 := fun U ↦ by
      obtain ⟨x, hxU, hxD⟩ := hD.inter_open_nonempty U.1 (hC.1 U.1 U.2).1 (hC.1 U.1 U.2).2
      exact ⟨⟨x, hxD⟩, hxU⟩
    choose f hf using hex
    refine Cardinal.mk_le_of_injective (f := f) fun U V hUV ↦ Subtype.ext ?_
    by_contra hne
    have hdisj : Disjoint U.1 V.1 := hC.2 U.2 V.2 hne
    have hmemU : (f U).1 ∈ U.1 := hf U
    have hmemV : (f U).1 ∈ V.1 := hUV ▸ hf V
    exact Set.disjoint_left.mp hdisj hmemU hmemV
  exact add_le_add_left hle ℵ₀

end CardinalInvariants

/-! ### Theorem 3.1: $\mathrm{SSD2P}_\kappa$ and $\mathrm{1\text{-}ASSD2P}_\kappa$ in $C_0(X)$ -/

section TheoremC0Spaces

/-- Theorem 3.1, `(i)`: for any locally compact Hausdorff
space $X$ (and in particular any $T_4$ locally compact space), $C_0(X, \mathbb{R})$ fails
$\mathrm{SSD2P}_{\mathrm{dens}(X)^+}$. -/
theorem c0_not_hasTransfiniteSSD2P_succ_density {X : Type u} [TopologicalSpace X]
    [T2Space X] [LocallyCompactSpace X] :
    ¬ HasTransfiniteSSD2P C₀(X, ℝ) (Order.succ (densityChar X)) := by
  intro hssd
  obtain ⟨D, hD_dense, hD_card⟩ := TopologicalSpace.exists_dense_card_eq_topologicalDensity X
  let δ (x : X) : StrongDual ℝ C₀(X, ℝ) := ZeroAtInftyContinuousMap.evalCLM ℝ x
  have hδ_norm : ∀ x : X, ‖δ x‖ = 1 := by
    intro x
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
      simp only [δ, ZeroAtInftyContinuousMap.evalCLM_apply, one_mul]
      exact ZeroAtInftyContinuousMap.norm_coe_le_norm f x
    · obtain ⟨u, hux, hu_norm⟩ := ZeroAtInftyContinuousMap.exists_apply_eq_one (𝕜 := ℝ) x
      calc (1 : ℝ) = |δ x u| := by simp [δ, hux]
        _ ≤ ‖δ x‖ * ‖u‖ := by
              rw [← Real.norm_eq_abs]
              exact (δ x).le_opNorm u
        _ ≤ ‖δ x‖ * 1 := mul_le_mul_of_nonneg_left hu_norm (norm_nonneg _)
        _ = ‖δ x‖ := mul_one _
  let A : Set (StrongDual ℝ C₀(X, ℝ)) := δ '' D
  have hA_sph : A ⊆ Metric.sphere (0 : StrongDual ℝ C₀(X, ℝ)) 1 := by
    rintro _ ⟨x, _, rfl⟩
    rw [mem_sphere_zero_iff_norm]
    exact hδ_norm x
  have hA_card : #A < Order.succ (densityChar X) := by
    calc #A ≤ #D := Cardinal.mk_image_le
      _ = TopologicalSpace.topologicalDensity X := hD_card
      _ ≤ densityChar X := le_self_add
      _ < Order.succ (densityChar X) := Order.lt_succ _
  obtain ⟨B, g, _, hB_rnorm, _, hBg_ball, hg_norm⟩ :=
    hssd A hA_sph hA_card (1 / 3) (by norm_num)
  have hg_gt : (1 / 3 : ℝ) < ‖g‖ := by linarith
  have hex_x0 : ∃ x₀ : X, (1 / 3 : ℝ) < |g x₀| := by
    by_contra hnone
    push Not at hnone
    have hle : ‖g‖ ≤ 1 / 3 :=
      (ZeroAtInftyContinuousMap.norm_le (by norm_num)).mpr fun x ↦ by
        rw [Real.norm_eq_abs]
        exact hnone x
    linarith
  obtain ⟨x₀, hx₀⟩ := hex_x0
  have hW_open : IsOpen {x : X | (1 / 3 : ℝ) < |g x|} :=
    isOpen_lt continuous_const (map_continuous g).abs
  obtain ⟨x, hgx, hxD⟩ := hD_dense.inter_open_nonempty _ hW_open ⟨x₀, hx₀⟩
  obtain ⟨fx, hfxB, hfx_eval⟩ := hB_rnorm (δ x) ⟨x, hxD, rfl⟩
  have hfx_ge : (2 / 3 : ℝ) ≤ fx x := by
    have h1 : 1 - (1 / 3 : ℝ) ≤ δ x fx := hfx_eval
    simp only [δ, ZeroAtInftyContinuousMap.evalCLM_apply] at h1
    linarith
  have hadd_le : |fx x + g x| ≤ 1 := by
    have hb : ‖fx + g‖ ≤ 1 := by simpa using (hBg_ball fx hfxB).1
    have hpt := ZeroAtInftyContinuousMap.norm_coe_le_norm (fx + g) x
    rw [Real.norm_eq_abs] at hpt
    exact hpt.trans hb
  have hsub_le : |fx x - g x| ≤ 1 := by
    have hb : ‖fx - g‖ ≤ 1 := by simpa using (hBg_ball fx hfxB).2
    have hpt := ZeroAtInftyContinuousMap.norm_coe_le_norm (fx - g) x
    rw [Real.norm_eq_abs] at hpt
    exact hpt.trans hb
  rw [abs_le] at hadd_le hsub_le
  change (1 / 3 : ℝ) < |g x| at hgx
  by_cases hgx_sign : 0 ≤ g x
  · rw [abs_of_nonneg hgx_sign] at hgx; linarith
  · rw [abs_of_neg (not_le.mp hgx_sign)] at hgx; linarith

private noncomputable def mulC0 {X : Type*} [TopologicalSpace X]
    (f g : C₀(X, ℝ)) : C₀(X, ℝ) where
  toFun x := f x * g x
  continuous_toFun := (map_continuous f).mul (map_continuous g)
  zero_at_infty' := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hdom : Tendsto (fun x : X ↦ ‖f x‖ * ‖g‖) (cocompact X) (𝓝 0) := by
      have hf0 : Tendsto (fun x : X ↦ ‖f x‖) (cocompact X) (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mp f.zero_at_infty'
      simpa using hf0.mul_const ‖g‖
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun x ↦ ?_) hdom
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (ZeroAtInftyContinuousMap.norm_coe_le_norm g x)
      (norm_nonneg _)

/-- A unit-norm continuous linear functional attains values arbitrarily close to `1` on the
unit sphere. -/
private lemma exists_sphere_eval_ge_of_unit {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : StrongDual ℝ E} (hf : ‖f‖ = 1) {r : ℝ} (hr : r < 1) :
    ∃ x ∈ Metric.sphere (0 : E) 1, r < f x := by
  let r' : ℝ := max r 0
  obtain ⟨w, hw⟩ :=
    f.exists_mul_lt_of_lt_opNorm (le_max_right r 0) (by rw [hf]; exact max_lt hr zero_lt_one)
  have hw_pos : 0 < ‖w‖ := by
    by_contra hle
    have hw0 : ‖w‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg w)
    rw [hw0, norm_eq_zero.mp hw0, map_zero, norm_zero, mul_zero] at hw
    exact lt_irrefl 0 hw
  let sgn : ℝ := if 0 ≤ f w then 1 else -1
  have hsgn_abs : |sgn| = 1 := by dsimp [sgn]; split_ifs <;> norm_num
  refine ⟨(sgn * ‖w‖⁻¹) • w, ?_, ?_⟩
  · rw [mem_sphere_zero_iff_norm, norm_smul, norm_mul, Real.norm_eq_abs, hsgn_abs, one_mul,
      Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
  · have hmul : sgn * f w = |f w| := by
      dsimp [sgn]; split_ifs with h0
      · rw [one_mul, abs_of_nonneg h0]
      · rw [neg_one_mul, abs_of_neg (not_le.mp h0)]
    have hfx : f ((sgn * ‖w‖⁻¹) • w) = |f w| * ‖w‖⁻¹ := by
      rw [map_smul, smul_eq_mul, mul_comm sgn ‖w‖⁻¹, mul_assoc, hmul, mul_comm]
    have hlt : r' < |f w| * ‖w‖⁻¹ := by
      rw [← Real.norm_eq_abs]
      exact (lt_mul_inv_iff₀ hw_pos).mpr hw
    exact (le_max_left r 0).trans_lt (hlt.trans_eq hfx.symm)

/-- Theorem 3.1, `(ii)`: for any $T_4$ locally compact space
$X$ with $\mathrm{cell}(X) > \aleph_0$, $C_0(X, \mathbb{R})$ enjoys
$\mathrm{1\text{-}ASSD2P}_{\mathrm{cell}(X)}$. -/
theorem c0_hasTransfiniteASSD2P_cellularity {X : Type u} [TopologicalSpace X]
    [T4Space X] [LocallyCompactSpace X] (hcell : ℵ₀ < cellularityChar X) :
    HasTransfiniteASSD2P C₀(X, ℝ) (cellularityChar X) := by
  classical
  have hcell_eq : TopologicalSpace.cellularity X = cellularityChar X := by
    by_cases hle : TopologicalSpace.cellularity X ≤ ℵ₀
    · have heq : cellularityChar X = ℵ₀ := Cardinal.add_eq_right le_rfl hle
      rw [heq] at hcell
      exact absurd hcell (lt_irrefl _)
    · push Not at hle
      exact le_antisymm le_self_add (Cardinal.add_le_of_le hle.le le_rfl hle.le)
  intro A hA_sph hA_card
  let κ₀ : Cardinal.{u} := max #A ℵ₀
  have hκ₀_lt : κ₀ < TopologicalSpace.cellularity X := by
    rw [hcell_eq]
    exact max_lt hA_card hcell
  obtain ⟨_, ⟨Cfam, hCfam, rfl⟩, hCfam_gt⟩ :=
    (lt_csSup_iff (TopologicalSpace.bddAbove_cellularity_set (X := X))
      (TopologicalSpace.nonempty_cellularity_set (X := X))).mp hκ₀_lt
  let _ : MeasurableSpace X := borel X
  have _ : BorelSpace X := ⟨rfl⟩
  let σ (μ : A) : MeasureTheory.RadonSignedMeasure X :=
    MeasureTheory.c0DualToRadonSignedMeasure μ.1
  let posM (μ : A) : MeasureTheory.Measure X :=
    (σ μ).toSignedMeasure.toJordanDecomposition.posPart
  let negM (μ : A) : MeasureTheory.Measure X :=
    (σ μ).toSignedMeasure.toJordanDecomposition.negPart
  let ν (μ : A) : MeasureTheory.Measure X := posM μ + negM μ
  have hpos_reg : ∀ μ : A, (posM μ).Regular := fun μ ↦
    MeasureTheory.posPart_c0DualToRadonSignedMeasure_regular μ.1
  have hneg_reg : ∀ μ : A, (negM μ).Regular := fun μ ↦
    MeasureTheory.negPart_c0DualToRadonSignedMeasure_regular μ.1
  have hν_fin : ∀ μ : A, MeasureTheory.IsFiniteMeasure (ν μ) := fun μ ↦ by
    dsimp [ν]; infer_instance
  have hν_reg : ∀ μ : A, (ν μ).Regular := fun μ ↦ by
    have := hpos_reg μ; have := hneg_reg μ; dsimp [ν]; infer_instance
  have hν_univ_real : ∀ μ : A, (ν μ).real Set.univ = 1 := fun μ ↦ by
    have hnorm : ‖σ μ‖ = ‖μ.1‖ := MeasureTheory.c0DualToRadonSignedMeasure.norm_map' μ.1
    have hμ1 : ‖μ.1‖ = 1 := by simpa using hA_sph μ.2
    rw [MeasureTheory.RadonSignedMeasure.norm_def,
      MeasureTheory.SignedMeasure.radonNorm_def,
      MeasureTheory.SignedMeasure.totalVariation] at hnorm
    dsimp [ν, MeasureTheory.Measure.real] at hnorm ⊢
    rw [add_apply, ENNReal.toReal_add
      (MeasureTheory.measure_ne_top (posM μ) Set.univ)
      (MeasureTheory.measure_ne_top (negM μ) Set.univ)] at hnorm ⊢
    linarith
  let bad (p : A × ℕ) : Set (Set X) :=
    {C ∈ Cfam | ENNReal.ofReal ((p.2 + 1 : ℝ)⁻¹) < ν p.1 C}
  have hbad_fin : ∀ p : A × ℕ, (bad p).Finite := by
    intro p
    let δp : ℝ≥0∞ := ENNReal.ofReal ((p.2 + 1 : ℝ)⁻¹)
    have hδp_pos : 0 < δp := ENNReal.ofReal_pos.mpr (by positivity)
    obtain ⟨M, hM⟩ := exists_nat_gt ((ν p.1 Set.univ).toReal / ((p.2 + 1 : ℝ)⁻¹))
    by_contra hinf
    obtain ⟨F, hF_sub, hF_card⟩ := (Set.not_finite.mp hinf).exists_subset_card_eq (M + 1)
    have hsum_le : (F.card : ℝ≥0∞) * δp ≤ ν p.1 Set.univ := by
      calc (F.card : ℝ≥0∞) * δp
          = ∑ _C ∈ F, δp := by simp
        _ ≤ ∑ C ∈ F, ν p.1 C := Finset.sum_le_sum fun C hCF ↦ (hF_sub hCF).2.le
        _ = ν p.1 (⋃ C ∈ F, C) := by
              symm
              refine MeasureTheory.measure_biUnion_finset ?_ (fun C hCF ↦
                (hCfam.1 C (hF_sub hCF).1).1.measurableSet)
              intro C₁ hC₁ C₂ hC₂ hne
              exact hCfam.2 (hF_sub hC₁).1 (hF_sub hC₂).1 hne
        _ ≤ ν p.1 Set.univ := MeasureTheory.measure_mono (Set.subset_univ _)
    have hsum_real : (F.card : ℝ) * ((p.2 + 1 : ℝ)⁻¹) ≤ (ν p.1 Set.univ).toReal := by
      have htoReal := ENNReal.toReal_mono (MeasureTheory.measure_ne_top (ν p.1) Set.univ) hsum_le
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast,
        ENNReal.toReal_ofReal (by positivity)] at htoReal
      exact htoReal
    rw [hF_card] at hsum_real
    push_cast at hsum_real
    have hlt_real : (ν p.1 Set.univ).toReal < (M + 1 : ℝ) * ((p.2 + 1 : ℝ)⁻¹) := by
      have h1 := (div_lt_iff₀ (by positivity : (0 : ℝ) < (p.2 + 1 : ℝ)⁻¹)).mp hM
      have h2 : (M : ℝ) < (M + 1 : ℕ) := by exact_mod_cast Nat.lt_succ_self M
      nlinarith [show (0 : ℝ) < (p.2 + 1 : ℝ)⁻¹ by positivity]
    linarith
  have hex_C : ∃ C ∈ Cfam, ∀ μ : A, ν μ C = 0 := by
    have hunion_lt : #(⋃ p : A × ℕ, bad p) < #Cfam := by
      by_cases hA_empty : IsEmpty A
      · simp [Set.iUnion_of_empty, pos_of_gt hCfam_gt]
      · have : Nonempty A := not_isEmpty_iff.mp hA_empty
        have hprod_le : #(A × ℕ) ≤ κ₀ := by
          rw [Cardinal.mk_prod, Cardinal.mk_denumerable ℕ]
          exact Cardinal.mul_le_of_le (le_max_right #A ℵ₀ : ℵ₀ ≤ κ₀)
            (by dsimp [κ₀]; simp) (by dsimp [κ₀]; simp)
        refine (Cardinal.mk_iUnion_le _).trans_lt ?_
        have hsup : (⨆ p : A × ℕ, #(bad p)) ≤ ℵ₀ :=
          ciSup_le fun p ↦ (Cardinal.lt_aleph0_iff_finite.mpr (hbad_fin p)).le
        calc #(A × ℕ) * (⨆ p : A × ℕ, #(bad p))
            ≤ κ₀ * ℵ₀ := mul_le_mul' hprod_le hsup
          _ = κ₀ := Cardinal.mul_eq_left (le_max_right _ _) (le_max_right _ _) (by simp)
          _ < #Cfam := hCfam_gt
    have hnot_sub : ¬ Cfam ⊆ ⋃ p : A × ℕ, bad p := fun hsub ↦
      not_lt_of_ge (Cardinal.mk_le_mk_of_subset hsub) hunion_lt
    obtain ⟨C, hC_mem, hC_not⟩ := Set.not_subset.mp hnot_sub
    refine ⟨C, hC_mem, fun μ ↦ ?_⟩
    by_contra hne
    have hpos : 0 < (ν μ C).toReal :=
      ENNReal.toReal_pos hne (MeasureTheory.measure_ne_top (ν μ) C)
    obtain ⟨m, hm⟩ := exists_nat_gt ((ν μ C).toReal⁻¹)
    have hlt : ((m + 1 : ℝ)⁻¹) < (ν μ C).toReal := by
      rw [inv_lt_comm₀ (by positivity) hpos]
      linarith
    have hlt_enn : ENNReal.ofReal ((m + 1 : ℝ)⁻¹) < ν μ C :=
      (ENNReal.ofReal_lt_iff_lt_toReal (by positivity)
        (MeasureTheory.measure_ne_top (ν μ) C)).mpr hlt
    exact hC_not (Set.mem_iUnion.mpr ⟨(μ, m), hC_mem, hlt_enn⟩)
  obtain ⟨C, hC_mem, hνC_zero⟩ := hex_C
  obtain ⟨x₀, hx₀C⟩ := (hCfam.1 C hC_mem).2
  obtain ⟨K₀, hK₀_comp, hx₀_K₀, hK₀_sub⟩ :=
    exists_compact_subset (hCfam.1 C hC_mem).1 hx₀C
  let C' : Set X := interior K₀
  have hC'_open : IsOpen C' := isOpen_interior
  have hx₀_C' : x₀ ∈ C' := hx₀_K₀
  have hclosure_sub : closure C' ⊆ C :=
    (closure_mono interior_subset).trans ((hK₀_comp.isClosed.closure_eq).le.trans hK₀_sub)
  have hν_cl_zero : ∀ μ : A, ν μ (closure C') = 0 := fun μ ↦
    MeasureTheory.measure_mono_null hclosure_sub (hνC_zero μ)
  obtain ⟨h, hh_x₀, hh_out, hh_Icc⟩ :=
    ZeroAtInftyContinuousMap.exists_apply_eq_one_of_isOpen hC'_open hx₀_C'
  have hh_sph : h ∈ Metric.sphere (0 : C₀(X, ℝ)) 1 := by
    rw [mem_sphere_zero_iff_norm]
    refine le_antisymm ?_ ?_
    · refine (ZeroAtInftyContinuousMap.norm_le zero_le_one).mpr fun z ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (hh_Icc z).1]
      exact (hh_Icc z).2
    · calc (1 : ℝ) = ‖h x₀‖ := by simp [hh_x₀]
        _ ≤ ‖h‖ := ZeroAtInftyContinuousMap.norm_coe_le_norm h x₀
  let B : Set C₀(X, ℝ) := {i ∈ Metric.sphere (0 : C₀(X, ℝ)) 1 | ∀ z ∈ C', i z = 0}
  refine ⟨B, h, fun _ hi ↦ hi.1, fun r hr ↦ ?_, hh_sph, fun i hi ↦ ?_⟩
  · intro μ hμA
    let μA : A := ⟨μ, hμA⟩
    obtain ⟨m, hm⟩ := exists_nat_gt ((1 - r)⁻¹)
    have hm_bound : r ≤ 1 - ((m + 1 : ℝ)⁻¹) := by
      have h1 : ((m + 1 : ℝ)⁻¹) < 1 - r := by
        rw [inv_lt_comm₀ (by positivity) (by linarith [hr.2])]
        linarith
      linarith
    let εm : ℝ := (3 * (m + 1 : ℝ))⁻¹
    have hεm_pos : 0 < εm := by positivity
    have hεm_lt : εm < 1 := by
      dsimp [εm]
      rw [inv_lt_one_iff₀]
      right; linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m]
    have hμ1 : ‖μ‖ = 1 := by simpa using hA_sph hμA
    obtain ⟨f, hf_sph, hf_lt⟩ := exists_sphere_eval_ge_of_unit hμ1 (by linarith : 1 - εm < 1)
    have hf_eval : 1 - εm ≤ μ f := hf_lt.le
    have hf_norm : ‖f‖ = 1 := by simpa using hf_sph
    have hcompl_real : (ν μA).real (closure C')ᶜ = 1 := by
      have hcompl_meas : ν μA (closure C')ᶜ = ν μA Set.univ - ν μA (closure C') :=
        MeasureTheory.measure_compl isClosed_closure.measurableSet
          (MeasureTheory.measure_ne_top (ν μA) _)
      dsimp [MeasureTheory.Measure.real]
      rw [hcompl_meas, hν_cl_zero μA, tsub_zero]
      exact hν_univ_real μA
    have hir := MeasureTheory.Measure.innerRegularCompactLTTop_of_regular (ν μA)
    have hlt_open : ENNReal.ofReal (1 - εm) < ν μA (closure C')ᶜ := by
      refine (ENNReal.ofReal_lt_iff_lt_toReal (by linarith)
        (MeasureTheory.measure_ne_top (ν μA) _)).mpr ?_
      change 1 - εm < (ν μA).real (closure C')ᶜ
      linarith
    obtain ⟨K_μ, hK_μ_sub, hK_μ_comp, hK_μ_gt⟩ :=
      hir.innerRegular ⟨isClosed_closure.isOpen_compl.measurableSet,
        MeasureTheory.measure_ne_top (ν μA) _⟩ _ hlt_open
    obtain ⟨g, hg_K, hg_supp, hg_Icc⟩ :=
      ZeroAtInftyContinuousMap.exists_eqOn_one_of_isCompact_subset_isOpen
        hK_μ_comp isClosed_closure.isOpen_compl hK_μ_sub
    let fg : C₀(X, ℝ) := mulC0 f g
    have hfg_le1 : ‖fg‖ ≤ 1 := by
      refine (ZeroAtInftyContinuousMap.norm_le zero_le_one).mpr fun z ↦ ?_
      change |f z * g z| ≤ 1
      rw [abs_mul, abs_of_nonneg (hg_Icc z).1]
      have hfz : |f z| ≤ 1 := by
        rw [← Real.norm_eq_abs, ← hf_norm]
        exact ZeroAtInftyContinuousMap.norm_coe_le_norm f z
      calc |f z| * g z ≤ 1 * 1 := mul_le_mul hfz (hg_Icc z).2 (hg_Icc z).1 zero_le_one
        _ = 1 := mul_one 1
    have hdiff_bound : |μ f - μ fg| ≤ εm := by
      have h1 := MeasureTheory.c0DualToRadonSignedMeasure_apply_integral μ f
      have h2 := MeasureTheory.c0DualToRadonSignedMeasure_apply_integral μ fg
      have hsub_eq : μ f - μ fg =
          (∫ z, (f z - fg z) ∂posM μA) - (∫ z, (f z - fg z) ∂negM μA) := by
        have hint_pos : MeasureTheory.Integrable (fun z ↦ f z) (posM μA) :=
          MeasureTheory.Integrable.of_bound (map_continuous f).aestronglyMeasurable ‖f‖
            (Filter.Eventually.of_forall fun z ↦ ZeroAtInftyContinuousMap.norm_coe_le_norm f z)
        have hint_fg_pos : MeasureTheory.Integrable (fun z ↦ fg z) (posM μA) :=
          MeasureTheory.Integrable.of_bound (map_continuous fg).aestronglyMeasurable ‖fg‖
            (Filter.Eventually.of_forall fun z ↦ ZeroAtInftyContinuousMap.norm_coe_le_norm fg z)
        have hint_neg : MeasureTheory.Integrable (fun z ↦ f z) (negM μA) :=
          MeasureTheory.Integrable.of_bound (map_continuous f).aestronglyMeasurable ‖f‖
            (Filter.Eventually.of_forall fun z ↦ ZeroAtInftyContinuousMap.norm_coe_le_norm f z)
        have hint_fg_neg : MeasureTheory.Integrable (fun z ↦ fg z) (negM μA) :=
          MeasureTheory.Integrable.of_bound (map_continuous fg).aestronglyMeasurable ‖fg‖
            (Filter.Eventually.of_forall fun z ↦ ZeroAtInftyContinuousMap.norm_coe_le_norm fg z)
        rw [MeasureTheory.integral_sub hint_pos hint_fg_pos,
          MeasureTheory.integral_sub hint_neg hint_fg_neg]
        dsimp [posM, negM, σ, μA]
        linarith
      have hpt_le : ∀ z : X, |f z - fg z| ≤ K_μᶜ.indicator (fun _ ↦ (1 : ℝ)) z := by
        intro z
        have hfac : f z - fg z = f z * (1 - g z) := by
          change f z - f z * g z = f z * (1 - g z); ring
        rw [hfac, abs_mul, abs_of_nonneg (sub_nonneg.mpr (hg_Icc z).2)]
        by_cases hzK : z ∈ K_μ
        · rw [hg_K hzK, Pi.one_apply, sub_self, mul_zero,
            Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hzK)]
        · rw [Set.indicator_of_mem hzK]
          have hfz : |f z| ≤ 1 := by
            rw [← Real.norm_eq_abs, ← hf_norm]
            exact ZeroAtInftyContinuousMap.norm_coe_le_norm f z
          calc |f z| * (1 - g z) ≤ 1 * 1 :=
                mul_le_mul hfz (sub_le_self 1 (hg_Icc z).1)
                  (sub_nonneg.mpr (hg_Icc z).2) zero_le_one
            _ = 1 := mul_one 1
      have hpos_int : |∫ z, (f z - fg z) ∂posM μA| ≤ (posM μA).real K_μᶜ := by
        calc |∫ z, (f z - fg z) ∂posM μA|
            ≤ ∫ z, |f z - fg z| ∂posM μA := MeasureTheory.abs_integral_le_integral_abs
          _ ≤ ∫ z, K_μᶜ.indicator (fun _ ↦ (1 : ℝ)) z ∂posM μA := by
                refine MeasureTheory.integral_mono_of_nonneg
                  (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
                  ((MeasureTheory.integrable_indicator_iff
                    hK_μ_comp.isClosed.measurableSet.compl).mpr
                    (MeasureTheory.integrable_const 1))
                  (Filter.Eventually.of_forall hpt_le)
          _ = (posM μA).real K_μᶜ := by
                rw [MeasureTheory.integral_indicator_const _
                  hK_μ_comp.isClosed.measurableSet.compl, smul_eq_mul, mul_one]
      have hneg_int : |∫ z, (f z - fg z) ∂negM μA| ≤ (negM μA).real K_μᶜ := by
        calc |∫ z, (f z - fg z) ∂negM μA|
            ≤ ∫ z, |f z - fg z| ∂negM μA := MeasureTheory.abs_integral_le_integral_abs
          _ ≤ ∫ z, K_μᶜ.indicator (fun _ ↦ (1 : ℝ)) z ∂negM μA := by
                refine MeasureTheory.integral_mono_of_nonneg
                  (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
                  ((MeasureTheory.integrable_indicator_iff
                    hK_μ_comp.isClosed.measurableSet.compl).mpr
                    (MeasureTheory.integrable_const 1))
                  (Filter.Eventually.of_forall hpt_le)
          _ = (negM μA).real K_μᶜ := by
                rw [MeasureTheory.integral_indicator_const _
                  hK_μ_comp.isClosed.measurableSet.compl, smul_eq_mul, mul_one]
      have hν_compl : (posM μA).real K_μᶜ + (negM μA).real K_μᶜ ≤ εm := by
        have hsum_real : (ν μA).real K_μᶜ = (posM μA).real K_μᶜ + (negM μA).real K_μᶜ := by
          dsimp [ν, MeasureTheory.Measure.real]
          rw [add_apply, ENNReal.toReal_add
            (MeasureTheory.measure_ne_top (posM μA) _)
            (MeasureTheory.measure_ne_top (negM μA) _)]
        have hcompl_meas2 : ν μA K_μᶜ = ν μA Set.univ - ν μA K_μ :=
          MeasureTheory.measure_compl hK_μ_comp.isClosed.measurableSet
            (MeasureTheory.measure_ne_top (ν μA) _)
        have hcompl2 : (ν μA).real K_μᶜ = 1 - (ν μA).real K_μ := by
          have huniv : ((ν μA) Set.univ).toReal = 1 := hν_univ_real μA
          dsimp [MeasureTheory.Measure.real]
          rw [hcompl_meas2, ENNReal.toReal_sub_of_le
            (MeasureTheory.measure_mono (Set.subset_univ K_μ))
            (MeasureTheory.measure_ne_top (ν μA) _), huniv]
        have hK_real : 1 - εm ≤ (ν μA).real K_μ :=
          (ENNReal.ofReal_le_iff_le_toReal
            (MeasureTheory.measure_ne_top (ν μA) K_μ)).mp hK_μ_gt.le
        linarith
      calc |μ f - μ fg|
          ≤ |∫ z, (f z - fg z) ∂posM μA| + |∫ z, (f z - fg z) ∂negM μA| := by
              rw [hsub_eq]; exact abs_sub _ _
        _ ≤ (posM μA).real K_μᶜ + (negM μA).real K_μᶜ := add_le_add hpos_int hneg_int
        _ ≤ εm := hν_compl
    have hfg_eval : r ≤ μ fg := by
      rw [abs_le] at hdiff_bound
      have h23 : 2 * εm ≤ ((m + 1 : ℝ)⁻¹) := by
        dsimp [εm]
        have hm_pos : (0 : ℝ) < m + 1 := by positivity
        field_simp
        linarith
      linarith
    have hfg_pos : 0 < ‖fg‖ := by
      by_contra hle0
      have hfg0 : fg = 0 := norm_le_zero_iff.mp (not_lt.mp hle0)
      rw [hfg0, map_zero] at hfg_eval
      linarith [hr.1]
    refine ⟨‖fg‖⁻¹ • fg, ⟨?_, ?_⟩, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hfg_pos.le), inv_mul_cancel₀ hfg_pos.ne']
    · intro z hzC'
      have hz_cl : z ∈ closure C' := subset_closure hzC'
      have hgz0 : g z = 0 :=
        Function.notMem_support.mp fun hsup ↦ hg_supp hsup hz_cl
      change ‖fg‖⁻¹ * (f z * g z) = 0
      rw [hgz0, mul_zero, mul_zero]
    · rw [map_smul, smul_eq_mul, inv_mul_eq_div, le_div_iff₀ hfg_pos, mul_comm]
      have h1 : r * ‖fg‖ ≤ r * 1 := mul_le_mul_of_nonneg_left hfg_le1 hr.1.le
      linarith
  · have hi_norm : ‖i‖ = 1 := by simpa using hi.1
    refine ⟨?_, ?_⟩
    · rw [mem_sphere_zero_iff_norm]
      refine le_antisymm ?_ ?_
      · refine (ZeroAtInftyContinuousMap.norm_le zero_le_one).mpr fun z ↦ ?_
        change |i z + h z| ≤ 1
        by_cases hz : z ∈ C'
        · rw [hi.2 z hz, zero_add, abs_of_nonneg (hh_Icc z).1]
          exact (hh_Icc z).2
        · rw [hh_out z hz, add_zero, ← Real.norm_eq_abs, ← hi_norm]
          exact ZeroAtInftyContinuousMap.norm_coe_le_norm i z
      · calc (1 : ℝ) = ‖(i + h) x₀‖ := by
              symm; change ‖i x₀ + h x₀‖ = 1
              rw [hi.2 x₀ hx₀_C', hh_x₀, zero_add, norm_one]
          _ ≤ ‖i + h‖ := ZeroAtInftyContinuousMap.norm_coe_le_norm (i + h) x₀
    · rw [mem_sphere_zero_iff_norm]
      refine le_antisymm ?_ ?_
      · refine (ZeroAtInftyContinuousMap.norm_le zero_le_one).mpr fun z ↦ ?_
        change |i z - h z| ≤ 1
        by_cases hz : z ∈ C'
        · rw [hi.2 z hz, zero_sub, abs_neg, abs_of_nonneg (hh_Icc z).1]
          exact (hh_Icc z).2
        · rw [hh_out z hz, sub_zero, ← Real.norm_eq_abs, ← hi_norm]
          exact ZeroAtInftyContinuousMap.norm_coe_le_norm i z
      · calc (1 : ℝ) = ‖(i - h) x₀‖ := by
              symm; change ‖i x₀ - h x₀‖ = 1
              rw [hi.2 x₀ hx₀_C', hh_x₀, zero_sub, norm_neg, norm_one]
          _ ≤ ‖i - h‖ := ZeroAtInftyContinuousMap.norm_coe_le_norm (i - h) x₀

end TheoremC0Spaces

end Papers.arxiv_2302_14414

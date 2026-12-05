module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexandre Magueresse and Santiago Badia, "Adaptive quadratures for nonlinear approximation of
low-dimensional PDEs using smooth neural networks", arXiv:2303.11617,
https://arxiv.org/abs/2303.11617. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Papers.arxiv_2303_11617.IntegrationError
public import Papers.arxiv_2303_11617.MeshDecomposition
public import Papers.arxiv_2303_11617.Preliminaries

import PaperLib.Geometry.Polygon.Basic
import PaperLib.Geometry.Polygon.Convex.Basic
import PaperLib.Geometry.Polygon.Convex.FanDissection
import PaperLib.Geometry.Polygon.SignedArea
import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto
import PaperLib.NumericalAnalysis.Quadrature.LagrangeInterpolation
import PaperLib.NumericalAnalysis.Quadrature.SimplexPrism
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Algebra.Module.Determinant
import Mathlib.Topology.ContinuousOn

/-!
# Adaptive Quadrature Witnesses for Dirichlet Weak Poisson (`arXiv:2303.11617`, §5.8.1)

Concrete 1D and 2D adaptive quadrature witnesses instantiating `integration_error_dirichletWeak`
(`IntegrationError.lean`) on canonical Gauss–Legendre and Stroud triangle quadrature rules:

- `norm_le_toReal_eLpNorm_top_of_continuousOn`: pointwise norm bound from `L^∞` norm on open
  subsets of `Ω`.
- `exists_aq_dirichletWeak_1d_witness`: 1D `[1, 1, 1]` network with `reluSmoothSqrt 1` on
  `Ω₁ = [-1, 1]`, piecewise Gauss–Legendre quadrature with `C_Q = 2`, exact on `u_π`, and
  achieving `|I u_ρ u_ρ - Q u_ρ u_ρ| ≤ C_err / n` for all `2 ≤ n`.
- `exists_aq_dirichletWeak_2d_witness`: 2D `[2, 1, 1]` network with `Real.tanh` on
  `Ω₂ = [-1, 1]²`, adaptive strip triangulation + Stroud triangle quadrature with `C_Q = 4`,
  exact on `u_π`, and achieving `|I u_ρ u_ρ - Q u_ρ u_ρ| ≤ C_err / n` for all `3 ≤ n`.

## Source correspondence

- `src/5.decomposition.tex`: Section 5.6, Section 5.8 (L84–94),
  Section 5.8.1 (L111–120).

## Formalization Notes

See `README.md#formalization-notes`. Both witnesses avoid the `L^2`-to-`L^\infty` rate-transfer
gap of Proposition 1 by using `integration_error_dirichletWeak_reluSmoothSqrt` and
`integration_error_dirichletWeak_tanh`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2303_11617

open EuclideanGeometry Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### Pointwise `L^∞` Norm Bound on Open Subsets -/

section OpenPointwiseBound

/-- If `O ⊆ Ω` is open, `g` is continuous on `O`, `x ↦ ‖g x‖` is `AEStronglyMeasurable` with
finite `L^∞(Ω)` norm, then `‖g p‖ ≤ (eLpNorm (fun x ↦ ‖g x‖) ⊤ (volume.restrict Ω)).toReal`
at every `p ∈ O`. -/
theorem norm_le_toReal_eLpNorm_top_of_continuousOn {d : ℕ}
    {Ω O : Set (EuclideanSpace ℝ (Fin d))} {E : Type*} [NormedAddCommGroup E]
    (hO : IsOpen O) (hsub : O ⊆ Ω) {g : EuclideanSpace ℝ (Fin d) → E}
    (hg : ContinuousOn g O)
    (hm : AEStronglyMeasurable (fun x ↦ ‖g x‖) (volume.restrict Ω))
    (hne : eLpNorm (fun x ↦ ‖g x‖) ⊤ (volume.restrict Ω) ≠ ⊤) {p : EuclideanSpace ℝ (Fin d)}
    (hp : p ∈ O) :
    ‖g p‖ ≤ (eLpNorm (fun x ↦ ‖g x‖) ⊤ (volume.restrict Ω)).toReal := by
  by_contra! hlt
  let M : ℝ := (eLpNorm (fun x ↦ ‖g x‖) ⊤ (volume.restrict Ω)).toReal
  let U : Set (EuclideanSpace ℝ (Fin d)) := O ∩ (fun x ↦ ‖g x‖) ⁻¹' Set.Ioi M
  have hU_open : IsOpen U := hg.norm.isOpen_inter_preimage hO isOpen_Ioi
  have hU_ne : U.Nonempty := ⟨p, hp, hlt⟩
  have hU_pos : 0 < volume U := hU_open.measure_pos volume hU_ne
  have hae : ∀ᵐ x ∂(volume.restrict Ω), ‖‖g x‖‖ₑ ≤ ENNReal.ofReal M := by
    have h1 := MeasureTheory.ae_le_eLpNormEssSup (f := fun x ↦ ‖g x‖) (μ := volume.restrict Ω)
    rwa [← eLpNorm_exponent_top hm, ← ENNReal.ofReal_toReal hne] at h1
  have hae' : ∀ᵐ x ∂(volume.restrict Ω), ‖g x‖ ≤ M := hae.mono fun x hx ↦ by
    have hx' : ENNReal.ofReal ‖g x‖ ≤ ENNReal.ofReal M := by
      simpa [Real.eNorm_eq_ofReal (norm_nonneg _)] using hx
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hx'
  have hU_null : volume U = 0 := by
    have hcompl : ∀ᵐ x ∂(volume.restrict Ω), ¬ (M < ‖g x‖) :=
      hae'.mono fun x hx ↦ not_lt_of_ge hx
    have hnull_set : volume.restrict Ω {x | M < ‖g x‖} = 0 := by
      have h' : volume.restrict Ω {x | ¬ ¬ (M < ‖g x‖)} = 0 := ae_iff.mp hcompl
      simpa only [not_not] using h'
    have hres : volume.restrict Ω U = 0 :=
      measure_mono_null (fun x hx ↦ hx.2) hnull_set
    rwa [Measure.restrict_apply hU_open.measurableSet,
      Set.inter_eq_left.mpr (Set.inter_subset_left.trans hsub)] at hres
  exact hU_pos.ne' hU_null

end OpenPointwiseBound

/-! ### Sorted Breakpoint Grid on `[-1, 1]` and Piecewise Gradient `AddSubgroup` -/

section SortedBreakpointsAndSubgroup

private noncomputable def sortedBreakpoints (B : Finset ℝ) :
    Σ k : ℕ, {l : Fin (k + 2) → ℝ //
      StrictMono l ∧ l 0 = -1 ∧ l (Fin.last (k + 1)) = 1 ∧
        (∀ x ∈ B, x ∈ Set.Icc (-1 : ℝ) 1 → x ∈ Set.range l)} := by
  classical
  let S : Finset ℝ := {-1, 1} ∪ B.filter (fun x ↦ -1 ≤ x ∧ x ≤ 1)
  have hneg1 : (-1 : ℝ) ∈ S := Finset.mem_union_left _ (by simp)
  have hpos1 : (1 : ℝ) ∈ S := Finset.mem_union_left _ (by simp)
  have htwo : 2 ≤ S.card := by
    have hsub : ({-1, 1} : Finset ℝ) ⊆ S := Finset.subset_union_left
    have h2 : ({-1, 1} : Finset ℝ).card = 2 := Finset.card_pair (by norm_num)
    exact h2 ▸ Finset.card_le_card hsub
  let k : ℕ := S.card - 2
  have hk : S.card = k + 2 := by dsimp [k]; omega
  let l : Fin (k + 2) → ℝ := fun i ↦ S.orderEmbOfFin hk i
  refine ⟨k, ⟨l, (S.orderEmbOfFin hk).strictMono, ?_, ?_, ?_⟩⟩
  · have hmin : S.min' ⟨-1, hneg1⟩ = -1 := by
      refine le_antisymm (S.min'_le _ hneg1) (Finset.le_min' S _ _ fun y hy ↦ ?_)
      rcases Finset.mem_union.mp hy with hy2 | hyB
      · rcases Finset.mem_insert.mp hy2 with rfl | hy1
        · exact le_rfl
        · rw [Finset.mem_singleton.mp hy1]; norm_num
      · exact (Finset.mem_filter.mp hyB).2.1
    rw [← hmin]
    exact S.orderEmbOfFin_zero hk (Nat.zero_lt_succ _)
  · have hmax : S.max' ⟨1, hpos1⟩ = 1 := by
      refine le_antisymm (Finset.max'_le S _ _ fun y hy ↦ ?_) (S.le_max' _ hpos1)
      rcases Finset.mem_union.mp hy with hy2 | hyB
      · rcases Finset.mem_insert.mp hy2 with rfl | hy1
        · norm_num
        · rw [Finset.mem_singleton.mp hy1]
      · exact (Finset.mem_filter.mp hyB).2.2
    rw [← hmax]
    exact S.orderEmbOfFin_last hk (Nat.zero_lt_succ _)
  · intro x hx hxI
    have hxS : x ∈ S := Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, hxI⟩)
    have hxmem : x ∈ Set.range (S.orderEmbOfFin hk) := by
      rwa [Finset.range_orderEmbOfFin]
    exact hxmem

private lemma sortedBreakpoints_mem_Icc {k : ℕ} {l : Fin (k + 2) → ℝ}
    (hmono : StrictMono l) (hl0 : l 0 = -1) (hl1 : l (Fin.last (k + 1)) = 1)
    (i : Fin (k + 2)) : l i ∈ Set.Icc (-1 : ℝ) 1 :=
  ⟨hl0 ▸ hmono.monotone (Fin.zero_le i), hl1 ▸ hmono.monotone (Fin.le_last i)⟩

private lemma sortedBreakpoints_no_mem_Ioo {B : Finset ℝ} (k : ℕ) (l : Fin (k + 2) → ℝ)
    (hmono : StrictMono l) (hl0 : l 0 = -1) (hl1 : l (Fin.last (k + 1)) = 1)
    (hcov : ∀ x ∈ B, x ∈ Set.Icc (-1 : ℝ) 1 → x ∈ Set.range l)
    (j : Fin (k + 1)) {x : ℝ} (hxB : x ∈ B) :
    x ∉ Set.Ioo (l j.castSucc) (l j.succ) := by
  intro hxIoo
  have h0 := (sortedBreakpoints_mem_Icc hmono hl0 hl1 j.castSucc).1
  have h1 := (sortedBreakpoints_mem_Icc hmono hl0 hl1 j.succ).2
  obtain ⟨m, rfl⟩ := hcov x hxB ⟨h0.trans hxIoo.1.le, hxIoo.2.le.trans h1⟩
  have hm1 : j.castSucc < m := hmono.lt_iff_lt.mp hxIoo.1
  have hm2 : m < j.succ := hmono.lt_iff_lt.mp hxIoo.2
  change j.1 < m.1 at hm1
  change m.1 < j.1 + 1 at hm2
  omega

private lemma cpwlActivation_interval_dichotomy {a : CPWLActivation} {c d : ℝ} (hcd : c < d)
    (hno : ∀ i : Fin (a.numPieces - 1), a.breakpoints i ∉ Set.Ioo c d) :
    ∃ p : Fin a.numPieces, Set.Ioo c d ⊆ a.pieceInterval p ∧ Set.Icc c d ⊆ a.pieceInterval p := by
  let mid : ℝ := (c + d) / 2
  have hmid : mid ∈ Set.Ioo c d := by dsimp [mid]; exact ⟨by linarith, by linarith⟩
  let p := a.pieceIdx mid
  have hp_mem := a.mem_pieceInterval_pieceIdx mid
  have hp_Icc : Set.Icc c d ⊆ a.pieceInterval p := by
    intro t ht
    refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · have hk_not : a.breakpoints k ∉ Set.Ioo c d := hno k
      have hk_le_mid : a.breakpoints k ≤ mid := hp_mem.1 k hk
      by_contra! htc
      exact hk_not ⟨ht.1.trans_lt htc, hk_le_mid.trans_lt hmid.2⟩
    · have hk_not : a.breakpoints k ∉ Set.Ioo c d := hno k
      have hmid_le_k : mid ≤ a.breakpoints k := hp_mem.2 k hk
      by_contra! hkt
      exact hk_not ⟨hmid.1.trans_le hmid_le_k, hkt.trans_le ht.2⟩
  exact ⟨p, Set.Ioo_subset_Icc_self.trans hp_Icc, hp_Icc⟩

/-- `AddSubgroup` of `EuclideanSpace ℝ (Fin d) → ℝ` functions that are differentiable a.e. on `Ω`,
differentiable on every open cell `cells i` with continuous gradient on `cells i`, and have
finite `L^∞(Ω)` gradient norm. -/
private def openCellsGradSubgroup {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {ι : Type*} (cells : ι → Set (EuclideanSpace ℝ (Fin d))) :
    AddSubgroup (EuclideanSpace ℝ (Fin d) → ℝ) where
  carrier := {w |
    (∀ᵐ x ∂(volume.restrict Ω), DifferentiableAt ℝ w x) ∧
    eLpNorm (fun x ↦ ‖gradient w x‖) ⊤ (volume.restrict Ω) ≠ ⊤ ∧
    ∀ i : ι, ContinuousOn (gradient w) (cells i) ∧ (∀ x ∈ cells i, DifferentiableAt ℝ w x)}
  zero_mem' := by
    have hgrad0 : gradient (0 : EuclideanSpace ℝ (Fin d) → ℝ) = 0 := by
      ext x i
      rw [show (0 : EuclideanSpace ℝ (Fin d) → ℝ) = fun _ ↦ 0 from rfl, gradient_fun_const']
      rfl
    refine ⟨ae_of_all _ fun _ ↦ differentiableAt_const _, ?_,
      fun i ↦ ⟨continuousOn_const.congr fun x _ ↦ by rw [hgrad0]; rfl,
        fun x _ ↦ differentiableAt_const _⟩⟩
    have hz : (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖gradient (0 : EuclideanSpace ℝ (Fin d) → ℝ) x‖) =
        0 := funext fun x ↦ by rw [hgrad0]; simp
    rw [hz, eLpNorm_zero]; simp
  add_mem' := by
    intro u v ⟨hu_ae, hu_ne, hu_c⟩ ⟨hv_ae, hv_ne, hv_c⟩
    refine ⟨(hu_ae.and hv_ae).mono fun x hx ↦ hx.1.add hx.2, ?_, fun i ↦ ?_⟩
    · have htri : eLpNorm (fun x ↦ ‖gradient u x‖ + ‖gradient v x‖) ⊤ (volume.restrict Ω) ≤
          eLpNorm (fun x ↦ ‖gradient u x‖) ⊤ (volume.restrict Ω) +
          eLpNorm (fun x ↦ ‖gradient v x‖) ⊤ (volume.restrict Ω) :=
        eLpNorm_add_le le_top
      have hle : eLpNorm (fun x ↦ ‖gradient (u + v) x‖) ⊤ (volume.restrict Ω) ≤
          eLpNorm (fun x ↦ ‖gradient u x‖ + ‖gradient v x‖) ⊤ (volume.restrict Ω) := by
        refine eLpNorm_mono_ae (aestronglyMeasurable_gradient_norm Ω (u + v))
          ((hu_ae.and hv_ae).mono fun x ⟨hdu, hdv⟩ ↦ ?_)
        have hadd : gradient (u + v) x = gradient u x + gradient v x := by
          simp only [gradient, fderiv_add hdu hdv, map_add]
        rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (add_nonneg (norm_nonneg _)
          (norm_nonneg _)), hadd]
        exact norm_add_le _ _
      exact (lt_of_le_of_lt (hle.trans htri)
        (ENNReal.add_lt_top.mpr ⟨hu_ne.lt_top, hv_ne.lt_top⟩)).ne
    · refine ⟨((hu_c i).1.add (hv_c i).1).congr fun x hx ↦ ?_,
        fun x hx ↦ ((hu_c i).2 x hx).add ((hv_c i).2 x hx)⟩
      simp only [Pi.add_apply, gradient, fderiv_add ((hu_c i).2 x hx) ((hv_c i).2 x hx), map_add]
  neg_mem' := by
    intro u ⟨hu_ae, hu_ne, hu_c⟩
    refine ⟨hu_ae.mono fun _ hx ↦ hx.neg, ?_,
      fun i ↦ ⟨(hu_c i).1.neg.congr fun x _ ↦ by
          simp only [Pi.neg_apply, gradient, fderiv_neg, map_neg],
        fun x hx ↦ ((hu_c i).2 x hx).neg⟩⟩
    have hnorm : (fun x ↦ ‖gradient (-u) x‖) = fun x ↦ ‖gradient u x‖ := funext fun x ↦ by
      simp only [gradient, fderiv_neg, map_neg, norm_neg]
    rwa [hnorm]

end SortedBreakpointsAndSubgroup

/-! ### 1D Adaptive Quadrature Witness (`reluSmoothSqrt 1`, `[1, 1, 1]`, `C_Q = 2`) -/

section Witness1D

open NeuralNetwork (ANN ANNChain AffineLayer)

private def vec1 (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ t)

@[simp] private lemma vec1_zero (t : ℝ) : vec1 t 0 = t := rfl

private noncomputable def equiv1D : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

private lemma equiv1D_mp : MeasurePreserving equiv1D volume volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).trans
    (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ)

private lemma integral_unitIntervalEuclid1D (h : ℝ → ℝ) :
    (∫ p in unitIntervalEuclid1D, h (p 0) ∂volume) = ∫ t in (-1 : ℝ)..1, h t := by
  have hmem : ∀ t : ℝ, t ∈ unitInterval1D ↔ t ∈ Set.Icc (-1 : ℝ) 1 := fun _ ↦ mem_unitInterval1D_iff
  have huniv : unitInterval1D = Set.Icc (-1 : ℝ) 1 := Set.ext hmem
  rw [show unitIntervalEuclid1D = equiv1D ⁻¹' unitInterval1D from rfl,
    show (fun p : EuclideanSpace ℝ (Fin 1) ↦ h (p 0)) = fun p ↦ h (equiv1D p) from rfl,
    equiv1D_mp.setIntegral_preimage_emb equiv1D.measurableEmbedding h unitInterval1D,
    huniv, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  exact integral_Icc_eq_integral_Ioc

private lemma isOpen_vec1_image_Ioo {a b : ℝ} :
    IsOpen (vec1 '' Set.Ioo a b) := by
  have heq : vec1 '' Set.Ioo a b = {x : EuclideanSpace ℝ (Fin 1) | a < x 0 ∧ x 0 < b} := by
    ext x; simp only [Set.mem_image, Set.mem_Ioo, Set.mem_ofPred_eq]
    refine ⟨?_, fun ⟨ha, hb⟩ ↦ ⟨x 0, ⟨ha, hb⟩, ?_⟩⟩
    · rintro ⟨t, ⟨ha, hb⟩, rfl⟩; exact ⟨ha, hb⟩
    · ext i; rw [Fin.eq_zero i]; rfl
  rw [heq]
  have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0 := PiLp.continuous_apply 2 _ 0
  exact (isOpen_lt continuous_const h0).inter (isOpen_lt h0 continuous_const)

private lemma vec1_image_Ioo_subset_unitInterval {a b : ℝ} (ha : -1 ≤ a) (hb : b ≤ 1) :
    vec1 '' Set.Ioo a b ⊆ unitIntervalEuclid1D := by
  rintro x ⟨t, ht, rfl⟩
  exact ⟨ha.trans ht.1.le, ht.2.le.trans hb⟩

private lemma nnRealize_witness1D_eq (σ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    let L : AffineLayer 1 1 := ⟨1, 0⟩
    let Φ : ANN := ⟨1, 1, ANNChain.cons L (ANNChain.single L)⟩
    nnRealize Φ rfl rfl σ x = σ (x 0) := by
  intro L Φ
  rw [nnRealize_cons, show nnRealize ⟨1, 1, ANNChain.single L⟩ rfl rfl σ =
      nnRealize (ANN.single L) rfl rfl σ from rfl, nnRealize_single]
  simp [L, AffineLayer.eval_def, NeuralNetwork.multidimAct_apply]

private lemma sum_adjacent_sub {k : ℕ} (l : Fin (k + 2) → ℝ)
    (hl0 : l 0 = -1) (hl1 : l (Fin.last (k + 1)) = 1) :
    ∑ j : Fin (k + 1), (l j.succ - l j.castSucc) = 2 := by
  let lNat : ℕ → ℝ := fun j ↦ if hj : j < k + 2 then l ⟨j, hj⟩ else 1
  have hconv : (∑ j : Fin (k + 1), (l j.succ - l j.castSucc)) =
      ∑ j ∈ Finset.range (k + 1), (lNat (j + 1) - lNat j) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ lNat (j + 1) - lNat j)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj := j.isLt
    dsimp only [lNat, Fin.castSucc, Fin.succ]
    simp [show j.1 + 1 < k + 2 by omega, show j.1 < k + 2 by omega]
    rfl
  rw [hconv, Finset.sum_range_sub lNat (k + 1)]
  have hl0' : lNat 0 = -1 := by simp [lNat, hl0]
  have hl1' : lNat (k + 1) = 1 := by
    have : lNat (k + 1) = l (Fin.last (k + 1)) := by simp [lNat, Fin.last]
    rw [this, hl1]
  rw [hl1', hl0']; norm_num

private lemma isBounded_unitIntervalEuclid1D :
    Bornology.IsBounded unitIntervalEuclid1D := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨1, fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  have hx0 : |x 0| ≤ 1 := abs_le.mpr hx
  simp only [Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
  exact (Real.sqrt_le_sqrt (sq_le_one_iff_abs_le_one _ |>.mpr hx0)).trans_eq Real.sqrt_one

private lemma isBounded_unitSquareEuclid2D :
    Bornology.IsBounded unitSquareEuclid2D := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨2, fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  have hx' := mem_unitSquareEuclid2D_iff.mp hx
  have h0 : x 0 ^ 2 ≤ 1 := sq_le_one_iff_abs_le_one _ |>.mpr (abs_le.mpr hx'.1)
  have h1 : x 1 ^ 2 ≤ 1 := sq_le_one_iff_abs_le_one _ |>.mpr (abs_le.mpr hx'.2)
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  have hsum : x 0 ^ 2 + x 1 ^ 2 ≤ 4 := by linarith
  exact (Real.sqrt_le_sqrt hsum).trans_eq
    (by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])

private lemma eLpNorm_top_continuous_ne_top_bdd {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : Bornology.IsBounded Ω)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f) :
    eLpNorm f ⊤ (volume.restrict Ω) ≠ ⊤ := by
  obtain ⟨C, hC⟩ := hΩ.isCompact_closure.bddAbove_image hf.abs.continuousOn
  refine ne_top_of_le_ne_top ?_
    (eLpNorm_mono_measure f (Measure.restrict_mono subset_closure le_rfl))
  rw [eLpNorm_exponent_top hf.aestronglyMeasurable]
  refine (eLpNormEssSup_lt_top_of_ae_bound (C := C) ?_).ne
  rw [ae_restrict_iff' isClosed_closure.measurableSet]
  exact ae_of_all _ fun x hx ↦ by simpa [Real.norm_eq_abs] using hC ⟨x, hx, rfl⟩

/-- **1D adaptive quadrature witness** (`5.decomposition.tex` §5.8 & §5.8.1): for `Ω = [-1, 1]`
and the `[1, 1, 1]` network with `reluSmoothSqrt 1`,
`integration_error_dirichletWeak_reluSmoothSqrt` is instantiated on an explicit `AddSubgroup U` of
piecewise-$C^0(\nabla)$ / $W^{1,\infty}$ functions and a composite `1`-point Gauss–Legendre
quadrature `Q` over the CPWL breakpoint grid, yielding exact integration on `u_π` and
`|I u_ρ u_ρ - Q u_ρ u_ρ| ≤ C_err / n` for all `2 ≤ n`. -/
theorem exists_aq_dirichletWeak_1d_witness :
    ∃ (Φ : ANN) (hin : Φ.inDim = 1) (hout : Φ.outDim = 1) (C_Q C_err : ℝ),
      Φ.dims = [1, 1, 1] ∧ Φ.HasPosDims ∧ 0 ≤ C_Q ∧ 0 ≤ C_err ∧
      ∀ {n : ℕ}, 2 ≤ n →
        ∃ (π : ℝ → ℝ) (U : AddSubgroup (EuclideanSpace ℝ (Fin 1) → ℝ))
          (Q : (EuclideanSpace ℝ (Fin 1) → ℝ) → (EuclideanSpace ℝ (Fin 1) → ℝ) → ℝ),
          let u_ρ := nnRealize Φ hin hout (reluSmoothSqrt 1)
          let u_π := nnRealize Φ hin hout π
          let I := dirichletWeakBilinear (volume.restrict unitIntervalEuclid1D)
          π ∈ cpwlApproxSpace (reluSmoothSqrt 1) n ∧
          u_ρ ∈ U ∧ u_π ∈ U ∧
          (∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, Q (x + y) z = Q x z + Q y z) ∧
          (∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, Q x (y + z) = Q x y + Q x z) ∧
          (∀ x ∈ U, ∀ y ∈ U, |Q x y| ≤ C_Q * w1InfNorm unitIntervalEuclid1D x *
            w1InfNorm unitIntervalEuclid1D y) ∧
          Q u_π u_π = I u_π u_π ∧
          |I u_ρ u_ρ - Q u_ρ u_ρ| ≤ C_err / (n : ℝ) := by
  let L : AffineLayer 1 1 := ⟨1, 0⟩
  let Φ : ANN := ⟨1, 1, ANNChain.cons L (ANNChain.single L)⟩
  obtain ⟨C_err, hCerr_nn, hex⟩ := integration_error_dirichletWeak_reluSmoothSqrt
    Φ rfl rfl isBounded_unitIntervalEuclid1D zero_lt_one (C_Q := 2) (by norm_num)
  refine ⟨Φ, rfl, rfl, 2, C_err, by simp [Φ], by simp [Φ], by norm_num, hCerr_nn, ?_⟩
  intro n hn
  obtain ⟨π, hπ_mem, hπ_bound⟩ := hex hn
  obtain ⟨S, rfl⟩ := (mem_cpwlApproxSpace_iff).mp hπ_mem
  let a : CPWLActivation :=
    CPWLActivation.ofTangentNodes zero_lt_one (inAsymptoticClass_reluSmoothSqrt zero_lt_one) S
  have ha_eval : a.eval = cpwlFromNodes S :=
    CPWLActivation.eval_ofTangentNodes zero_lt_one (inAsymptoticClass_reluSmoothSqrt zero_lt_one) S
  let B : Finset ℝ := Finset.univ.image a.breakpoints
  obtain ⟨k, l, hl_mono, hl0, hl1, hl_cov⟩ := sortedBreakpoints B
  let segOpen : Fin (k + 1) → Set (EuclideanSpace ℝ (Fin 1)) :=
    fun j ↦ vec1 '' Set.Ioo (l j.castSucc) (l j.succ)
  let U := openCellsGradSubgroup unitIntervalEuclid1D segOpen
  let Q : (EuclideanSpace ℝ (Fin 1) → ℝ) → (EuclideanSpace ℝ (Fin 1) → ℝ) → ℝ :=
    fun w₁ w₂ ↦ ∑ j : Fin (k + 1), (Quadrature.gaussLegendreUnitRule 0).evalInterval
      (l j.castSucc) (l j.succ - l j.castSucc)
      (fun t ↦ ⟪gradient w₁ (vec1 t), gradient w₂ (vec1 t)⟫_ℝ)
  let u_ρ := nnRealize Φ rfl rfl (reluSmoothSqrt 1)
  let u_π := nnRealize Φ rfl rfl (cpwlFromNodes S)
  let I := dirichletWeakBilinear (volume.restrict unitIntervalEuclid1D)
  have hseg_open : ∀ j : Fin (k + 1), IsOpen (segOpen j) := fun _ ↦ isOpen_vec1_image_Ioo
  have hseg_sub : ∀ j : Fin (k + 1), segOpen j ⊆ unitIntervalEuclid1D := fun j ↦
    vec1_image_Ioo_subset_unitInterval
      (sortedBreakpoints_mem_Icc hl_mono hl0 hl1 j.castSucc).1
      (sortedBreakpoints_mem_Icc hl_mono hl0 hl1 j.succ).2
  have hnode_mem : ∀ j : Fin (k + 1),
      l j.castSucc + (l j.succ - l j.castSucc) * (Quadrature.gaussLegendreUnitRule 0).nodes 0 ∈
        Set.Ioo (l j.castSucc) (l j.succ) := fun j ↦ by
    have hlt : l j.castSucc < l j.succ := hl_mono j.castSucc_lt_succ
    rw [Quadrature.gaussLegendreUnitRule_nodes, Quadrature.gaussLegendreUnitNodes_zero_zero]
    exact ⟨by linarith, by linarith⟩
  have hseg_piece : ∀ j : Fin (k + 1),
      ∃ p : Fin a.numPieces, Set.Ioo (l j.castSucc) (l j.succ) ⊆ a.pieceInterval p := fun j ↦
    (cpwlActivation_interval_dichotomy (hl_mono j.castSucc_lt_succ) fun i ↦
      sortedBreakpoints_no_mem_Ioo k l hl_mono hl0 hl1 hl_cov j (Finset.mem_image_of_mem _
        (Finset.mem_univ i))).imp fun _ hp ↦ hp.1
  have huπ_const : ∀ j : Fin (k + 1),
      ∃ slope : ℝ, ∀ x ∈ segOpen j,
        DifferentiableAt ℝ u_π x ∧
        gradient u_π x = slope • EuclideanSpace.single (0 : Fin 1) 1 := by
    intro j
    obtain ⟨p, hp⟩ := hseg_piece j
    refine ⟨a.slopes p, fun x hx ↦ ?_⟩
    obtain ⟨t, ht, rfl⟩ := hx
    have hopen : IsOpen {y : EuclideanSpace ℝ (Fin 1) |
        l j.castSucc < y 0 ∧ y 0 < l j.succ} := by
      have h0 : Continuous fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0 := PiLp.continuous_apply 2 _ 0
      exact (isOpen_lt continuous_const h0).inter (isOpen_lt h0 continuous_const)
    have haff : Set.EqOn u_π (fun y ↦ a.slopes p * y 0 + a.intercepts p)
        {y : EuclideanSpace ℝ (Fin 1) | l j.castSucc < y 0 ∧ y 0 < l j.succ} := by
      intro y hy
      dsimp only [u_π]
      rw [nnRealize_witness1D_eq, ← ha_eval]
      exact a.eval_eq_on_pieceInterval (hp hy)
    have hp_lin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ a.slopes p * y 0 + a.intercepts p)
        (a.slopes p • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) (vec1 t) :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt (x := vec1 t)).const_mul
        (a.slopes p)).add_const (a.intercepts p)
    have hfd : HasFDerivAt u_π (a.slopes p • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))
        (vec1 t) := by
      refine hp_lin.congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds (by simpa using ht)] with y hy
      exact haff hy
    refine ⟨hfd.differentiableAt, ?_⟩
    ext i
    rw [Fin.eq_zero i]
    have hin : gradient u_π (vec1 t) 0 =
        ⟪gradient u_π (vec1 t), EuclideanSpace.single (0 : Fin 1) 1⟫_ℝ := by
      rw [EuclideanSpace.inner_single_right]; simp
    rw [hin, gradient_inner_eq_fderiv, hfd.fderiv]
    simp
  have huρ_mem : u_ρ ∈ U := by
    have hcd : ContDiff ℝ 2 u_ρ :=
      contDiff_nnRealize Φ rfl rfl ((contDiff_reluSmoothSqrt zero_lt_one).of_le le_top)
    have hdiff : ∀ x, DifferentiableAt ℝ u_ρ x := fun x ↦ hcd.differentiable (by simp) x
    have hcont : Continuous (gradient u_ρ) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))).symm.continuous.comp
        ((hcd.fderiv_right (m := 1) le_rfl).continuous)
    refine ⟨ae_of_all _ hdiff,
      eLpNorm_top_continuous_ne_top_bdd isBounded_unitIntervalEuclid1D hcont.norm,
      fun j ↦ ⟨hcont.continuousOn, fun x _ ↦ hdiff x⟩⟩
  have huπ_mem : u_π ∈ U := by
    obtain ⟨K, hK⟩ : ∃ K : ℝ≥0, LipschitzWith K (cpwlFromNodes S) :=
      ⟨_, ha_eval ▸ a.lipschitzWith_eval⟩
    have hae_diff : ∀ᵐ x ∂(volume.restrict unitIntervalEuclid1D), DifferentiableAt ℝ u_π x :=
      ae_restrict_of_ae (lipschitz_nnRealize Φ rfl rfl hK).2
    have hgrad_ne :
        eLpNorm (fun x ↦ ‖gradient u_π x‖) ⊤ (volume.restrict unitIntervalEuclid1D) ≠ ⊤ :=
      ((eLpNorm_gradient_nnRealize_le Φ rfl rfl unitIntervalEuclid1D hK).trans_lt
        ENNReal.ofReal_lt_top).ne
    refine ⟨hae_diff, hgrad_ne, fun j ↦ ?_⟩
    obtain ⟨slope, hs⟩ := huπ_const j
    exact ⟨continuousOn_const.congr fun x hx ↦ (hs x hx).2, fun x hx ↦ (hs x hx).1⟩
  have hQ_add_l : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, Q (x + y) z = Q x z + Q y z := by
    intro x ⟨_, _, hx⟩ y ⟨_, _, hy⟩ z _
    dsimp only [Q]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Quadrature.UnitRule.evalInterval_add]
    refine Quadrature.UnitRule.evalInterval_congr _ _ _ fun i ↦ ?_
    rw [Fin.eq_zero i]
    have hmem : vec1 (l j.castSucc + (l j.succ - l j.castSucc) *
        (Quadrature.gaussLegendreUnitRule 0).nodes 0) ∈ segOpen j :=
      Set.mem_image_of_mem _ (hnode_mem j)
    have hdx := (hx j).2 _ hmem
    have hdy := (hy j).2 _ hmem
    simp only [gradient, fderiv_add hdx hdy, map_add, inner_add_left]
  have hQ_add_r : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, Q x (y + z) = Q x y + Q x z := by
    intro x _ y ⟨_, _, hy⟩ z ⟨_, _, hz⟩
    dsimp only [Q]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Quadrature.UnitRule.evalInterval_add]
    refine Quadrature.UnitRule.evalInterval_congr _ _ _ fun i ↦ ?_
    rw [Fin.eq_zero i]
    have hmem : vec1 (l j.castSucc + (l j.succ - l j.castSucc) *
        (Quadrature.gaussLegendreUnitRule 0).nodes 0) ∈ segOpen j :=
      Set.mem_image_of_mem _ (hnode_mem j)
    have hdy := (hy j).2 _ hmem
    have hdz := (hz j).2 _ hmem
    simp only [gradient, fderiv_add hdy hdz, map_add, inner_add_right]
  have hQ_bd : ∀ x ∈ U, ∀ y ∈ U, |Q x y| ≤ 2 * w1InfNorm unitIntervalEuclid1D x *
      w1InfNorm unitIntervalEuclid1D y := by
    intro x ⟨_, hx_ne, hx_c⟩ y ⟨_, hy_ne, hy_c⟩
    let Nx := (eLpNorm (fun p ↦ ‖gradient x p‖) ⊤ (volume.restrict unitIntervalEuclid1D)).toReal
    let Ny := (eLpNorm (fun p ↦ ‖gradient y p‖) ⊤ (volume.restrict unitIntervalEuclid1D)).toReal
    have hseg_bd : ∀ j : Fin (k + 1),
        |(Quadrature.gaussLegendreUnitRule 0).evalInterval (l j.castSucc)
          (l j.succ - l j.castSucc) (fun t ↦ ⟪gradient x (vec1 t), gradient y (vec1 t)⟫_ℝ)| ≤
          (l j.succ - l j.castSucc) * (Nx * Ny) := fun j ↦ by
      have hdt : 0 ≤ l j.succ - l j.castSucc :=
        sub_nonneg.mpr (hl_mono j.castSucc_lt_succ).le
      have hle := (Quadrature.gaussLegendreUnitRule 0).norm_evalInterval_le hdt (C := Nx * Ny)
        (f := fun t ↦ ⟪gradient x (vec1 t), gradient y (vec1 t)⟫_ℝ) fun i ↦ by
          rw [Fin.eq_zero i]
          have hmem : vec1 (l j.castSucc + (l j.succ - l j.castSucc) *
              (Quadrature.gaussLegendreUnitRule 0).nodes 0) ∈ segOpen j :=
            Set.mem_image_of_mem _ (hnode_mem j)
          have hnx := norm_le_toReal_eLpNorm_top_of_continuousOn (hseg_open j) (hseg_sub j)
            (hx_c j).1 (aestronglyMeasurable_gradient_norm _ _) hx_ne hmem
          have hny := norm_le_toReal_eLpNorm_top_of_continuousOn (hseg_open j) (hseg_sub j)
            (hy_c j).1 (aestronglyMeasurable_gradient_norm _ _) hy_ne hmem
          rw [Real.norm_eq_abs]
          exact (abs_real_inner_le_norm _ _).trans (mul_le_mul hnx hny (norm_nonneg _)
            ENNReal.toReal_nonneg)
      rwa [Real.norm_eq_abs, Quadrature.weightNorm_gaussLegendreUnitRule, mul_one] at hle
    have hsum_len : ∑ j : Fin (k + 1), (l j.succ - l j.castSucc) = 2 :=
      sum_adjacent_sub l hl0 hl1
    have hnx_le : Nx ≤ w1InfNorm unitIntervalEuclid1D x := eLpNorm_gradient_top_le_w1InfNorm _ _
    have hny_le : Ny ≤ w1InfNorm unitIntervalEuclid1D y := eLpNorm_gradient_top_le_w1InfNorm _ _
    have hxy_le : Nx * Ny ≤ w1InfNorm unitIntervalEuclid1D x * w1InfNorm unitIntervalEuclid1D y :=
      mul_le_mul hnx_le hny_le ENNReal.toReal_nonneg (w1InfNorm_nonneg _ _)
    calc |Q x y|
        ≤ ∑ j : Fin (k + 1), |(Quadrature.gaussLegendreUnitRule 0).evalInterval (l j.castSucc)
            (l j.succ - l j.castSucc) (fun t ↦ ⟪gradient x (vec1 t), gradient y (vec1 t)⟫_ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin (k + 1), (l j.succ - l j.castSucc) * (Nx * Ny) :=
          Finset.sum_le_sum fun j _ ↦ hseg_bd j
      _ = 2 * (Nx * Ny) := by rw [← Finset.sum_mul, hsum_len]
      _ ≤ 2 * (w1InfNorm unitIntervalEuclid1D x * w1InfNorm unitIntervalEuclid1D y) := by
          gcongr
      _ = 2 * w1InfNorm unitIntervalEuclid1D x * w1InfNorm unitIntervalEuclid1D y := by ring
  have hQ_exact : Q u_π u_π = I u_π u_π := by
    have hcell : ∀ j : Fin (k + 1),
        (Quadrature.gaussLegendreUnitRule 0).evalInterval (l j.castSucc)
          (l j.succ - l j.castSucc) (fun t ↦ ⟪gradient u_π (vec1 t), gradient u_π (vec1 t)⟫_ℝ) =
          ∫ t in (l j.castSucc)..(l j.succ),
            ⟪gradient u_π (vec1 t), gradient u_π (vec1 t)⟫_ℝ := fun j ↦ by
      obtain ⟨slope, hslope⟩ := huπ_const j
      have hconst_on : ∀ t ∈ Set.Ioo (l j.castSucc) (l j.succ),
          ⟪gradient u_π (vec1 t), gradient u_π (vec1 t)⟫_ℝ = slope ^ 2 := fun t ht ↦ by
        rw [(hslope _ (Set.mem_image_of_mem _ ht)).2, real_inner_smul_left, real_inner_smul_right,
          EuclideanSpace.inner_single_right]
        simp [sq]
      have hquad_val :
          (Quadrature.gaussLegendreUnitRule 0).evalInterval (l j.castSucc)
            (l j.succ - l j.castSucc)
            (fun t ↦ ⟪gradient u_π (vec1 t), gradient u_π (vec1 t)⟫_ℝ) =
            (l j.succ - l j.castSucc) * slope ^ 2 := by
        rw [Quadrature.UnitRule.evalInterval_eq_smul_eval, Quadrature.UnitRule.eval_apply,
          Fin.sum_univ_one, Quadrature.gaussLegendreUnitRule_zero_weights_zero, smul_eq_mul,
          smul_eq_mul, one_mul, hconst_on _ (hnode_mem j)]
      have hint_val :
          (∫ t in (l j.castSucc)..(l j.succ),
            ⟪gradient u_π (vec1 t), gradient u_π (vec1 t)⟫_ℝ) =
            (l j.succ - l j.castSucc) * slope ^ 2 := by
        have hlt := hl_mono j.castSucc_lt_succ
        rw [intervalIntegral.integral_of_le hlt.le, integral_Ioc_eq_integral_Ioo,
          setIntegral_congr_fun measurableSet_Ioo hconst_on, setIntegral_const,
          Real.volume_real_Ioo_of_le hlt.le, smul_eq_mul]
      rw [hquad_val, hint_val]
    have hI_eq : I u_π u_π =
        ∫ t in (-1 : ℝ)..1, ⟪gradient u_π (vec1 t), gradient u_π (vec1 t)⟫_ℝ := by
      dsimp only [I]
      rw [dirichletWeakBilinear_def]
      have hrew : (fun p : EuclideanSpace ℝ (Fin 1) ↦ ⟪gradient u_π p, gradient u_π p⟫_ℝ) =
          fun p ↦ (fun t ↦ ⟪gradient u_π (vec1 t), gradient u_π (vec1 t)⟫_ℝ) (p 0) := by
        ext p; congr 1 <;> exact congrArg (gradient u_π) (by ext i; rw [Fin.eq_zero i]; rfl)
      rw [hrew]
      exact integral_unitIntervalEuclid1D (fun t ↦ ⟪gradient u_π (vec1 t), gradient u_π (vec1 t)⟫_ℝ)
    have hint_adj : ∀ j : ℕ, (hj : j < k + 1) →
        IntervalIntegrable (fun t ↦ ⟪gradient u_π (vec1 t), gradient u_π (vec1 t)⟫_ℝ) volume
          (l ⟨j, by omega⟩) (l ⟨j + 1, by omega⟩) := fun j hj ↦ by
      obtain ⟨slope, hslope⟩ := huπ_const ⟨j, hj⟩
      have hlt : l ⟨j, by omega⟩ < l ⟨j + 1, by omega⟩ :=
        hl_mono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j))
      refine (intervalIntegrable_iff_integrableOn_Ioo_of_le hlt.le).mpr ?_
      refine (integrableOn_const (C := slope ^ 2) (hs := by simp [Real.volume_Ioo])).congr_fun
        (fun t ht ↦ ?_) measurableSet_Ioo
      rw [(hslope _ (Set.mem_image_of_mem _ ht)).2, real_inner_smul_left, real_inner_smul_right,
        EuclideanSpace.inner_single_right]
      simp [sq]
    have hsum_int :
        ∑ j : Fin (k + 1), ∫ t in (l j.castSucc)..(l j.succ),
          ⟪gradient u_π (vec1 t), gradient u_π (vec1 t)⟫_ℝ =
          ∫ t in (-1 : ℝ)..1, ⟪gradient u_π (vec1 t), gradient u_π (vec1 t)⟫_ℝ := by
      let lNat : ℕ → ℝ := fun j ↦ if hj : j < k + 2 then l ⟨j, hj⟩ else 1
      have hconv :
          (∑ j : Fin (k + 1), ∫ t in (l j.castSucc)..(l j.succ),
            ⟪gradient u_π (vec1 t), gradient u_π (vec1 t)⟫_ℝ) =
          ∑ j ∈ Finset.range (k + 1), ∫ t in (lNat j)..(lNat (j + 1)),
            ⟪gradient u_π (vec1 t), gradient u_π (vec1 t)⟫_ℝ := by
        rw [← Fin.sum_univ_eq_sum_range
          (fun j ↦ ∫ t in (lNat j)..(lNat (j + 1)),
            ⟪gradient u_π (vec1 t), gradient u_π (vec1 t)⟫_ℝ)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj := j.isLt
        dsimp only [lNat, Fin.castSucc, Fin.succ]
        simp [show j.1 < k + 2 by omega, show j.1 + 1 < k + 2 by omega]
        rfl
      have hint_nat : ∀ j : ℕ, j < k + 1 →
          IntervalIntegrable (fun t ↦ ⟪gradient u_π (vec1 t), gradient u_π (vec1 t)⟫_ℝ) volume
            (lNat j) (lNat (j + 1)) := fun j hj ↦ by
        dsimp only [lNat]
        simp only [show j < k + 2 by omega, show j + 1 < k + 2 by omega, ↓reduceDIte]
        exact hint_adj j hj
      have hl0' : lNat 0 = -1 := by simp [lNat, hl0]
      have hl1' : lNat (k + 1) = 1 := by
        have : lNat (k + 1) = l (Fin.last (k + 1)) := by simp [lNat, Fin.last]
        rw [this, hl1]
      rw [hconv, intervalIntegral.sum_integral_adjacent_intervals hint_nat, hl0', hl1']
    rw [show Q u_π u_π = ∑ j : Fin (k + 1), ∫ t in (l j.castSucc)..(l j.succ),
        ⟪gradient u_π (vec1 t), gradient u_π (vec1 t)⟫_ℝ from
        Finset.sum_congr rfl fun j _ ↦ hcell j,
      hsum_int, ← hI_eq]
  have hfinal := hπ_bound U Q huρ_mem huπ_mem hQ_add_l hQ_add_r hQ_bd
  rw [hQ_exact, sub_self, abs_zero, add_zero] at hfinal
  exact ⟨cpwlFromNodes S, U, Q, hπ_mem, huρ_mem, huπ_mem, hQ_add_l, hQ_add_r, hQ_bd,
    hQ_exact, hfinal⟩

end Witness1D

/-! ### 2D Adaptive Quadrature Witness (`Real.tanh`, `[2, 1, 1]`, `C_Q = 4`) -/

section Witness2D

open NeuralNetwork (ANN ANNChain AffineLayer)

private noncomputable def equiv2D : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private lemma equiv2D_mp : MeasurePreserving equiv2D volume volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
    (MeasureTheory.volume_preserving_finTwoArrow ℝ)

private lemma equiv2D_symm_apply (t₀ t₁ : ℝ) : equiv2D.symm (t₀, t₁) = !₂[t₀, t₁] := by
  ext i; fin_cases i <;> rfl

private lemma integral_unitSquareEuclid2D {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg : IntegrableOn g unitSquareEuclid2D volume) :
    (∫ p in unitSquareEuclid2D, g p ∂volume) =
      ∫ t₀ in (-1 : ℝ)..1, ∫ t₁ in (-1 : ℝ)..1, g !₂[t₀, t₁] := by
  let S : Set (ℝ × ℝ) := Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1
  have hpre : unitSquareEuclid2D = equiv2D ⁻¹' S := by
    ext p
    simp only [mem_unitSquareEuclid2D_iff, Set.mem_preimage, S, Set.mem_prod, Set.mem_Icc,
      equiv2D, MeasurableEquiv.trans_apply, MeasurableEquiv.coe_toLp_symm,
      MeasurableEquiv.finTwoArrow_apply]
  have hg_eq : IntegrableOn (fun p ↦ g (equiv2D.symm (equiv2D p))) (equiv2D ⁻¹' S) volume := by
    simpa only [equiv2D.symm_apply_apply, ← hpre] using hg
  have hg_prod : IntegrableOn (fun q : ℝ × ℝ ↦ g (equiv2D.symm q)) S (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (equiv2D_mp.integrableOn_comp_preimage equiv2D.measurableEmbedding).mp hg_eq
  rw [hpre]
  calc ∫ p in equiv2D ⁻¹' S, g p ∂volume
      = ∫ p in equiv2D ⁻¹' S, g (equiv2D.symm (equiv2D p)) ∂volume := by
        simp only [equiv2D.symm_apply_apply]
    _ = ∫ q in S, g (equiv2D.symm q) ∂volume :=
        equiv2D_mp.setIntegral_preimage_emb equiv2D.measurableEmbedding
          (fun q ↦ g (equiv2D.symm q)) S
    _ = ∫ q in S, g (equiv2D.symm q) ∂(volume.prod volume) := by rw [Measure.volume_eq_prod]
    _ = ∫ t₀ in Set.Icc (-1 : ℝ) 1, ∫ t₁ in Set.Icc (-1 : ℝ) 1, g !₂[t₀, t₁] := by
        rw [setIntegral_prod _ hg_prod]
        simp_rw [equiv2D_symm_apply]
    _ = ∫ t₀ in (-1 : ℝ)..1, ∫ t₁ in (-1 : ℝ)..1, g !₂[t₀, t₁] := by
        have hinner : ∀ t₀ : ℝ,
            (∫ t₁ in Set.Icc (-1 : ℝ) 1, g !₂[t₀, t₁]) = ∫ t₁ in (-1 : ℝ)..1, g !₂[t₀, t₁] :=
          fun t₀ ↦ by
            rw [integral_Icc_eq_integral_Ioc,
              intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
        simp_rw [hinner]
        rw [integral_Icc_eq_integral_Ioc,
          intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]

private lemma isOpen_stripOpen {a b : ℝ} :
    IsOpen ({x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Ioo a b ∧ x 1 ∈ Set.Ioo (-1 : ℝ) 1}) := by
  have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 := PiLp.continuous_apply 2 _ 0
  have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 := PiLp.continuous_apply 2 _ 1
  exact ((isOpen_lt continuous_const h0).inter (isOpen_lt h0 continuous_const)).inter
    ((isOpen_lt continuous_const h1).inter (isOpen_lt h1 continuous_const))

private lemma stripOpen_subset_unitSquare {a b : ℝ} (ha : -1 ≤ a) (hb : b ≤ 1) :
    {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Ioo a b ∧ x 1 ∈ Set.Ioo (-1 : ℝ) 1} ⊆
      unitSquareEuclid2D := fun _ hx ↦
  mem_unitSquareEuclid2D_iff.mpr
    ⟨⟨ha.trans hx.1.1.le, hx.1.2.le.trans hb⟩, ⟨hx.2.1.le, hx.2.2.le⟩⟩

private def triLower {a b : ℝ} (hab : a < b) : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  ⟨![!₂[a, -1], !₂[b, -1], !₂[b, 1]],
    (stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent _ _ _).mp (by
      have hne : b - a ≠ 0 := (sub_pos.mpr hab).ne'
      simp [vsub_eq_sub]; linarith)⟩

private def triUpper {a b : ℝ} (hab : a < b) : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  ⟨![!₂[a, -1], !₂[b, 1], !₂[a, 1]],
    (stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent _ _ _).mp (by
      have hne : b - a ≠ 0 := (sub_pos.mpr hab).ne'
      simp [vsub_eq_sub]; linarith)⟩

private lemma refToTriangleMap_triLower_mem {a b : ℝ} (hab : a < b)
    (p : Fin 1 × Fin 1) :
    refToTriangleMap (triLower hab) (Quadrature.triangleStroudNode 1 p) ∈
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Ioo a b ∧ x 1 ∈ Set.Ioo (-1 : ℝ) 1} := by
  obtain ⟨hz0, hz1, hzsum⟩ := Quadrature.triangleStroudNode_mem_interior 1 p
  set z := Quadrature.triangleStroudNode 1 p
  have hc0 : refToTriangleMap (triLower hab) z 0 = a + (b - a) * (z 0 + z 1) := by
    simp [triLower]; ring
  have hc1 : refToTriangleMap (triLower hab) z 1 = -1 + 2 * z 1 := by
    simp [triLower]; ring
  rw [Set.mem_ofPred_eq, Set.mem_Ioo, Set.mem_Ioo, hc0, hc1]
  exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma refToTriangleMap_triUpper_mem {a b : ℝ} (hab : a < b)
    (p : Fin 1 × Fin 1) :
    refToTriangleMap (triUpper hab) (Quadrature.triangleStroudNode 1 p) ∈
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Ioo a b ∧ x 1 ∈ Set.Ioo (-1 : ℝ) 1} := by
  obtain ⟨hz0, hz1, hzsum⟩ := Quadrature.triangleStroudNode_mem_interior 1 p
  set z := Quadrature.triangleStroudNode 1 p
  have hc0 : refToTriangleMap (triUpper hab) z 0 = a + (b - a) * z 0 := by
    simp [triUpper]; ring
  have hc1 : refToTriangleMap (triUpper hab) z 1 = -1 + 2 * (z 0 + z 1) := by
    simp [triUpper]; ring
  rw [Set.mem_ofPred_eq, Set.mem_Ioo, Set.mem_Ioo, hc0, hc1]
  exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma nnRealize_witness2D_eq (σ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    let L₁ : AffineLayer 2 1 := ⟨Matrix.of fun _ j ↦ if j = 0 then 1 else 0, 0⟩
    let L₂ : AffineLayer 1 1 := ⟨1, 0⟩
    let Φ : ANN := ⟨2, 1, ANNChain.cons L₁ (ANNChain.single L₂)⟩
    nnRealize Φ rfl rfl σ x = σ (x 0) := by
  intro L₁ L₂ Φ
  rw [nnRealize_cons, show nnRealize ⟨1, 1, ANNChain.single L₂⟩ rfl rfl σ =
      nnRealize (ANN.single L₂) rfl rfl σ from rfl, nnRealize_single]
  simp [L₁, L₂, AffineLayer.eval_def, NeuralNetwork.multidimAct_apply, Matrix.mulVec, dotProduct]

private lemma triangleStroudQuad_one_bound {d : ℕ}
    {Ω O : Set (EuclideanSpace ℝ (Fin d))} (hO : IsOpen O) (hsub : O ⊆ Ω)
    {φ : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin d)}
    (hnode : ∀ p : Fin 1 × Fin 1, φ (Quadrature.triangleStroudNode 1 p) ∈ O)
    {x y : EuclideanSpace ℝ (Fin d) → ℝ}
    (hx_c : ContinuousOn (gradient x) O) (hy_c : ContinuousOn (gradient y) O)
    (hx_ne : eLpNorm (fun p ↦ ‖gradient x p‖) ⊤ (volume.restrict Ω) ≠ ⊤)
    (hy_ne : eLpNorm (fun p ↦ ‖gradient y p‖) ⊤ (volume.restrict Ω) ≠ ⊤) :
    let Nx := (eLpNorm (fun p ↦ ‖gradient x p‖) ⊤ (volume.restrict Ω)).toReal
    let Ny := (eLpNorm (fun p ↦ ‖gradient y p‖) ⊤ (volume.restrict Ω)).toReal
    |Quadrature.triangleStroudQuad 1 (fun z ↦ ⟪gradient x (φ z), gradient y (φ z)⟫_ℝ)| ≤
      (1 / 2 : ℝ) * (Nx * Ny) := by
  intro Nx Ny
  rw [Quadrature.triangleStroudQuad_def]
  calc |∑ p : Fin 1 × Fin 1, Quadrature.triangleStroudWeight 1 p *
          ⟪gradient x (φ (Quadrature.triangleStroudNode 1 p)),
           gradient y (φ (Quadrature.triangleStroudNode 1 p))⟫_ℝ|
      ≤ ∑ p : Fin 1 × Fin 1,
          |Quadrature.triangleStroudWeight 1 p *
            ⟪gradient x (φ (Quadrature.triangleStroudNode 1 p)),
             gradient y (φ (Quadrature.triangleStroudNode 1 p))⟫_ℝ| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p : Fin 1 × Fin 1, Quadrature.triangleStroudWeight 1 p * (Nx * Ny) := by
        refine Finset.sum_le_sum fun p _ ↦ ?_
        have hw := (Quadrature.triangleStroudWeight_pos 1 p).le
        rw [abs_mul, abs_of_nonneg hw]
        refine mul_le_mul_of_nonneg_left ?_ hw
        have hnx := norm_le_toReal_eLpNorm_top_of_continuousOn hO hsub hx_c
          (aestronglyMeasurable_gradient_norm _ _) hx_ne (hnode p)
        have hny := norm_le_toReal_eLpNorm_top_of_continuousOn hO hsub hy_c
          (aestronglyMeasurable_gradient_norm _ _) hy_ne (hnode p)
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul hnx hny (norm_nonneg _) ENNReal.toReal_nonneg)
    _ = (1 / 2 : ℝ) * (Nx * Ny) := by
        rw [← Finset.sum_mul, Quadrature.sum_triangleStroudWeight zero_lt_one]

/-- **2D adaptive quadrature witness** (`5.decomposition.tex` §5.6 & §5.8.1): for
`Ω = [-1, 1]²` and a `[2, 1, 1]` network with `Real.tanh`,
`integration_error_dirichletWeak_tanh` is instantiated on an explicit `AddSubgroup U` of
piecewise-$C^0(\nabla)$ / $W^{1,\infty}$ functions and a composite `1`-point Stroud triangle
quadrature `Q` (`Quadrature.triangleStroudQuad 1`) over an adaptive strip triangulation along the
CPWL breakpoint grid, yielding exact integration on `u_π` and `|I u_ρ u_ρ - Q u_ρ u_ρ| ≤ C_err / n`
for all `3 ≤ n`. -/
theorem exists_aq_dirichletWeak_2d_witness :
    ∃ (Φ : ANN) (hin : Φ.inDim = 2) (hout : Φ.outDim = 1) (C_Q C_err : ℝ),
      Φ.dims = [2, 1, 1] ∧ Φ.HasPosDims ∧ 0 ≤ C_Q ∧ 0 ≤ C_err ∧
      ∀ {n : ℕ}, 3 ≤ n →
        ∃ (π : ℝ → ℝ) (U : AddSubgroup (EuclideanSpace ℝ (Fin 2) → ℝ))
          (Q : (EuclideanSpace ℝ (Fin 2) → ℝ) → (EuclideanSpace ℝ (Fin 2) → ℝ) → ℝ),
          let u_ρ := nnRealize Φ hin hout Real.tanh
          let u_π := nnRealize Φ hin hout π
          let I := dirichletWeakBilinear (volume.restrict unitSquareEuclid2D)
          π ∈ cpwlApproxSpace Real.tanh n ∧
          u_ρ ∈ U ∧ u_π ∈ U ∧
          (∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, Q (x + y) z = Q x z + Q y z) ∧
          (∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, Q x (y + z) = Q x y + Q x z) ∧
          (∀ x ∈ U, ∀ y ∈ U, |Q x y| ≤ C_Q * w1InfNorm unitSquareEuclid2D x *
            w1InfNorm unitSquareEuclid2D y) ∧
          Q u_π u_π = I u_π u_π ∧
          |I u_ρ u_ρ - Q u_ρ u_ρ| ≤ C_err / (n : ℝ) := by
  let L₁ : AffineLayer 2 1 := ⟨Matrix.of fun _ j ↦ if j = 0 then 1 else 0, 0⟩
  let L₂ : AffineLayer 1 1 := ⟨1, 0⟩
  let Φ : ANN := ⟨2, 1, ANNChain.cons L₁ (ANNChain.single L₂)⟩
  obtain ⟨C_err, hCerr_nn, hex⟩ := integration_error_dirichletWeak_tanh
    Φ rfl rfl isBounded_unitSquareEuclid2D (C_Q := 4) (by norm_num)
  refine ⟨Φ, rfl, rfl, 4, C_err, by simp [Φ], by simp [Φ], by norm_num, hCerr_nn, ?_⟩
  intro n hn
  obtain ⟨π, hπ_mem, hπ_bound⟩ := hex hn
  obtain ⟨S, rfl⟩ := (mem_cpwlApproxSpace_iff).mp hπ_mem
  let a : CPWLActivation :=
    CPWLActivation.ofTangentNodes zero_lt_one (inAsymptoticClass_tanh zero_lt_one) S
  have ha_eval : a.eval = cpwlFromNodes S :=
    CPWLActivation.eval_ofTangentNodes zero_lt_one (inAsymptoticClass_tanh zero_lt_one) S
  let B : Finset ℝ := Finset.univ.image a.breakpoints
  obtain ⟨k, l, hl_mono, hl0, hl1, hl_cov⟩ := sortedBreakpoints B
  let stripOpen : Fin (k + 1) → Set (EuclideanSpace ℝ (Fin 2)) := fun j ↦
    {x | x 0 ∈ Set.Ioo (l j.castSucc) (l j.succ) ∧ x 1 ∈ Set.Ioo (-1 : ℝ) 1}
  let U := openCellsGradSubgroup unitSquareEuclid2D stripOpen
  let φ₀ : Fin (k + 1) → (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2) :=
    fun j z ↦ refToTriangleMap (triLower (hl_mono j.castSucc_lt_succ)) z
  let φ₁ : Fin (k + 1) → (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2) :=
    fun j z ↦ refToTriangleMap (triUpper (hl_mono j.castSucc_lt_succ)) z
  let Q : (EuclideanSpace ℝ (Fin 2) → ℝ) → (EuclideanSpace ℝ (Fin 2) → ℝ) → ℝ :=
    fun w₁ w₂ ↦ ∑ j : Fin (k + 1),
      (2 * (l j.succ - l j.castSucc)) *
        (Quadrature.triangleStroudQuad 1 (fun z ↦ ⟪gradient w₁ (φ₀ j z), gradient w₂ (φ₀ j z)⟫_ℝ) +
         Quadrature.triangleStroudQuad 1 (fun z ↦ ⟪gradient w₁ (φ₁ j z), gradient w₂ (φ₁ j z)⟫_ℝ))
  let u_ρ := nnRealize Φ rfl rfl Real.tanh
  let u_π := nnRealize Φ rfl rfl (cpwlFromNodes S)
  let I := dirichletWeakBilinear (volume.restrict unitSquareEuclid2D)
  have hstrip_open : ∀ j : Fin (k + 1), IsOpen (stripOpen j) := fun _ ↦ isOpen_stripOpen
  have hstrip_sub : ∀ j : Fin (k + 1), stripOpen j ⊆ unitSquareEuclid2D := fun j ↦
    stripOpen_subset_unitSquare
      (sortedBreakpoints_mem_Icc hl_mono hl0 hl1 j.castSucc).1
      (sortedBreakpoints_mem_Icc hl_mono hl0 hl1 j.succ).2
  have hnode₀ : ∀ j : Fin (k + 1), ∀ p : Fin 1 × Fin 1,
      φ₀ j (Quadrature.triangleStroudNode 1 p) ∈ stripOpen j := fun j p ↦
    refToTriangleMap_triLower_mem (hl_mono j.castSucc_lt_succ) p
  have hnode₁ : ∀ j : Fin (k + 1), ∀ p : Fin 1 × Fin 1,
      φ₁ j (Quadrature.triangleStroudNode 1 p) ∈ stripOpen j := fun j p ↦
    refToTriangleMap_triUpper_mem (hl_mono j.castSucc_lt_succ) p
  have hstrip_piece : ∀ j : Fin (k + 1),
      ∃ p : Fin a.numPieces, Set.Ioo (l j.castSucc) (l j.succ) ⊆ a.pieceInterval p := fun j ↦
    (cpwlActivation_interval_dichotomy (hl_mono j.castSucc_lt_succ) fun i ↦
      sortedBreakpoints_no_mem_Ioo k l hl_mono hl0 hl1 hl_cov j (Finset.mem_image_of_mem _
        (Finset.mem_univ i))).imp fun _ hp ↦ hp.1
  have huπ_const : ∀ j : Fin (k + 1),
      ∃ slope : ℝ, ∀ x ∈ stripOpen j,
        DifferentiableAt ℝ u_π x ∧
        gradient u_π x = slope • EuclideanSpace.single (0 : Fin 2) 1 := by
    intro j
    obtain ⟨p, hp⟩ := hstrip_piece j
    refine ⟨a.slopes p, fun x hx ↦ ?_⟩
    have haff : Set.EqOn u_π (fun y ↦ a.slopes p * y 0 + a.intercepts p) (stripOpen j) := by
      intro y hy
      dsimp only [u_π]
      rw [nnRealize_witness2D_eq, ← ha_eval]
      exact a.eval_eq_on_pieceInterval (hp hy.1)
    have hp_lin : HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin 2) ↦ a.slopes p * y 0 + a.intercepts p)
        (a.slopes p • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := x)).const_mul
        (a.slopes p)).add_const (a.intercepts p)
    have hfd : HasFDerivAt u_π
        (a.slopes p • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x := by
      refine hp_lin.congr_of_eventuallyEq ?_
      filter_upwards [(hstrip_open j).mem_nhds hx] with y hy
      exact haff hy
    refine ⟨hfd.differentiableAt, ?_⟩
    ext i
    have hin : gradient u_π x i = ⟪gradient u_π x, EuclideanSpace.single i 1⟫_ℝ := by
      rw [EuclideanSpace.inner_single_right]; simp
    rw [hin, gradient_inner_eq_fderiv, hfd.fderiv]
    fin_cases i <;> simp
  have huρ_mem : u_ρ ∈ U := by
    have hcd : ContDiff ℝ 2 u_ρ :=
      contDiff_nnRealize Φ rfl rfl ((NeuralNetwork.contDiff_tanh (k := ⊤)).of_le le_top)
    have hdiff : ∀ x, DifferentiableAt ℝ u_ρ x := fun x ↦ hcd.differentiable (by simp) x
    have hcont : Continuous (gradient u_ρ) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.continuous.comp
        ((hcd.fderiv_right (m := 1) le_rfl).continuous)
    refine ⟨ae_of_all _ hdiff,
      eLpNorm_top_continuous_ne_top_bdd isBounded_unitSquareEuclid2D hcont.norm,
      fun j ↦ ⟨hcont.continuousOn, fun x _ ↦ hdiff x⟩⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ≥0, LipschitzWith K (cpwlFromNodes S) :=
    ⟨_, ha_eval ▸ a.lipschitzWith_eval⟩
  have huπ_mem : u_π ∈ U := by
    have hae_diff : ∀ᵐ x ∂(volume.restrict unitSquareEuclid2D), DifferentiableAt ℝ u_π x :=
      ae_restrict_of_ae (lipschitz_nnRealize Φ rfl rfl hK).2
    have hgrad_ne :
        eLpNorm (fun x ↦ ‖gradient u_π x‖) ⊤ (volume.restrict unitSquareEuclid2D) ≠ ⊤ :=
      ((eLpNorm_gradient_nnRealize_le Φ rfl rfl unitSquareEuclid2D hK).trans_lt
        ENNReal.ofReal_lt_top).ne
    refine ⟨hae_diff, hgrad_ne, fun j ↦ ?_⟩
    obtain ⟨slope, hs⟩ := huπ_const j
    exact ⟨continuousOn_const.congr fun x hx ↦ (hs x hx).2, fun x hx ↦ (hs x hx).1⟩
  have hQ_add_l : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, Q (x + y) z = Q x z + Q y z := by
    intro x ⟨_, _, hx⟩ y ⟨_, _, hy⟩ z _
    dsimp only [Q]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h0 : Quadrature.triangleStroudQuad 1
          (fun z_1 ↦ ⟪gradient (x + y) (φ₀ j z_1), gradient z (φ₀ j z_1)⟫_ℝ) =
        Quadrature.triangleStroudQuad 1
          (fun z_1 ↦ ⟪gradient x (φ₀ j z_1), gradient z (φ₀ j z_1)⟫_ℝ) +
        Quadrature.triangleStroudQuad 1
          (fun z_1 ↦ ⟪gradient y (φ₀ j z_1), gradient z (φ₀ j z_1)⟫_ℝ) := by
      rw [← Quadrature.triangleStroudQuad_add]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hdx := (hx j).2 _ (hnode₀ j p)
      have hdy := (hy j).2 _ (hnode₀ j p)
      simp only [gradient, fderiv_add hdx hdy, map_add, inner_add_left]
    have h1 : Quadrature.triangleStroudQuad 1
          (fun z_1 ↦ ⟪gradient (x + y) (φ₁ j z_1), gradient z (φ₁ j z_1)⟫_ℝ) =
        Quadrature.triangleStroudQuad 1
          (fun z_1 ↦ ⟪gradient x (φ₁ j z_1), gradient z (φ₁ j z_1)⟫_ℝ) +
        Quadrature.triangleStroudQuad 1
          (fun z_1 ↦ ⟪gradient y (φ₁ j z_1), gradient z (φ₁ j z_1)⟫_ℝ) := by
      rw [← Quadrature.triangleStroudQuad_add]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hdx := (hx j).2 _ (hnode₁ j p)
      have hdy := (hy j).2 _ (hnode₁ j p)
      simp only [gradient, fderiv_add hdx hdy, map_add, inner_add_left]
    rw [h0, h1]; ring
  have hQ_add_r : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, Q x (y + z) = Q x y + Q x z := by
    intro x _ y ⟨_, _, hy⟩ z ⟨_, _, hz⟩
    dsimp only [Q]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h0 : Quadrature.triangleStroudQuad 1
          (fun z_1 ↦ ⟪gradient x (φ₀ j z_1), gradient (y + z) (φ₀ j z_1)⟫_ℝ) =
        Quadrature.triangleStroudQuad 1
          (fun z_1 ↦ ⟪gradient x (φ₀ j z_1), gradient y (φ₀ j z_1)⟫_ℝ) +
        Quadrature.triangleStroudQuad 1
          (fun z_1 ↦ ⟪gradient x (φ₀ j z_1), gradient z (φ₀ j z_1)⟫_ℝ) := by
      rw [← Quadrature.triangleStroudQuad_add]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hdy := (hy j).2 _ (hnode₀ j p)
      have hdz := (hz j).2 _ (hnode₀ j p)
      simp only [gradient, fderiv_add hdy hdz, map_add, inner_add_right]
    have h1 : Quadrature.triangleStroudQuad 1
          (fun z_1 ↦ ⟪gradient x (φ₁ j z_1), gradient (y + z) (φ₁ j z_1)⟫_ℝ) =
        Quadrature.triangleStroudQuad 1
          (fun z_1 ↦ ⟪gradient x (φ₁ j z_1), gradient y (φ₁ j z_1)⟫_ℝ) +
        Quadrature.triangleStroudQuad 1
          (fun z_1 ↦ ⟪gradient x (φ₁ j z_1), gradient z (φ₁ j z_1)⟫_ℝ) := by
      rw [← Quadrature.triangleStroudQuad_add]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hdy := (hy j).2 _ (hnode₁ j p)
      have hdz := (hz j).2 _ (hnode₁ j p)
      simp only [gradient, fderiv_add hdy hdz, map_add, inner_add_right]
    rw [h0, h1]; ring
  have hQ_bd : ∀ x ∈ U, ∀ y ∈ U, |Q x y| ≤ 4 * w1InfNorm unitSquareEuclid2D x *
      w1InfNorm unitSquareEuclid2D y := by
    intro x ⟨_, hx_ne, hx_c⟩ y ⟨_, hy_ne, hy_c⟩
    let Nx := (eLpNorm (fun p ↦ ‖gradient x p‖) ⊤ (volume.restrict unitSquareEuclid2D)).toReal
    let Ny := (eLpNorm (fun p ↦ ‖gradient y p‖) ⊤ (volume.restrict unitSquareEuclid2D)).toReal
    have hseg_bd : ∀ j : Fin (k + 1),
        |(2 * (l j.succ - l j.castSucc)) *
          (Quadrature.triangleStroudQuad 1
            (fun z ↦ ⟪gradient x (φ₀ j z), gradient y (φ₀ j z)⟫_ℝ) +
           Quadrature.triangleStroudQuad 1
            (fun z ↦ ⟪gradient x (φ₁ j z), gradient y (φ₁ j z)⟫_ℝ))| ≤
          2 * (l j.succ - l j.castSucc) * (Nx * Ny) := fun j ↦ by
      have hdt : 0 ≤ 2 * (l j.succ - l j.castSucc) :=
        mul_nonneg zero_le_two (sub_nonneg.mpr (hl_mono j.castSucc_lt_succ).le)
      have hb0 := triangleStroudQuad_one_bound (hstrip_open j) (hstrip_sub j) (hnode₀ j)
        (hx_c j).1 (hy_c j).1 hx_ne hy_ne
      have hb1 := triangleStroudQuad_one_bound (hstrip_open j) (hstrip_sub j) (hnode₁ j)
        (hx_c j).1 (hy_c j).1 hx_ne hy_ne
      rw [abs_mul, abs_of_nonneg hdt]
      calc 2 * (l j.succ - l j.castSucc) *
            |Quadrature.triangleStroudQuad 1 _ + Quadrature.triangleStroudQuad 1 _|
          ≤ 2 * (l j.succ - l j.castSucc) *
              (|Quadrature.triangleStroudQuad 1 _| + |Quadrature.triangleStroudQuad 1 _|) :=
            mul_le_mul_of_nonneg_left (abs_add_le _ _) hdt
        _ ≤ 2 * (l j.succ - l j.castSucc) * ((1 / 2 : ℝ) * (Nx * Ny) + (1 / 2 : ℝ) * (Nx * Ny)) :=
            mul_le_mul_of_nonneg_left (add_le_add hb0 hb1) hdt
        _ = 2 * (l j.succ - l j.castSucc) * (Nx * Ny) := by ring
    have hsum_len : ∑ j : Fin (k + 1), (l j.succ - l j.castSucc) = 2 :=
      sum_adjacent_sub l hl0 hl1
    have hnx_le : Nx ≤ w1InfNorm unitSquareEuclid2D x := eLpNorm_gradient_top_le_w1InfNorm _ _
    have hny_le : Ny ≤ w1InfNorm unitSquareEuclid2D y := eLpNorm_gradient_top_le_w1InfNorm _ _
    have hxy_le : Nx * Ny ≤ w1InfNorm unitSquareEuclid2D x * w1InfNorm unitSquareEuclid2D y :=
      mul_le_mul hnx_le hny_le ENNReal.toReal_nonneg (w1InfNorm_nonneg _ _)
    calc |Q x y|
        ≤ ∑ j : Fin (k + 1), |(2 * (l j.succ - l j.castSucc)) *
            (Quadrature.triangleStroudQuad 1
              (fun z ↦ ⟪gradient x (φ₀ j z), gradient y (φ₀ j z)⟫_ℝ) +
             Quadrature.triangleStroudQuad 1
              (fun z ↦ ⟪gradient x (φ₁ j z), gradient y (φ₁ j z)⟫_ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin (k + 1), 2 * (l j.succ - l j.castSucc) * (Nx * Ny) :=
          Finset.sum_le_sum fun j _ ↦ hseg_bd j
      _ = 2 * (∑ j : Fin (k + 1), (l j.succ - l j.castSucc)) * (Nx * Ny) := by
          simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
      _ = 4 * (Nx * Ny) := by rw [hsum_len]; ring
      _ ≤ 4 * (w1InfNorm unitSquareEuclid2D x * w1InfNorm unitSquareEuclid2D y) := by gcongr
      _ = 4 * w1InfNorm unitSquareEuclid2D x * w1InfNorm unitSquareEuclid2D y := by ring
  have hQ_exact : Q u_π u_π = I u_π u_π := by
    have hstrip_val : ∀ j : Fin (k + 1), ∀ x ∈ stripOpen j,
        ⟪gradient u_π x, gradient u_π x⟫_ℝ = (Classical.choose (huπ_const j)) ^ 2 := by
      intro j x hx
      rw [(Classical.choose_spec (huπ_const j) x hx).2, real_inner_smul_left,
        real_inner_smul_right, EuclideanSpace.inner_single_right]
      simp [sq]
    have hQ_sum : Q u_π u_π = ∑ j : Fin (k + 1),
        (l j.succ - l j.castSucc) * (2 * (Classical.choose (huπ_const j)) ^ 2) := by
      dsimp only [Q]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      set c := Classical.choose (huπ_const j)
      have hq0 : Quadrature.triangleStroudQuad 1
            (fun z ↦ ⟪gradient u_π (φ₀ j z), gradient u_π (φ₀ j z)⟫_ℝ) = c ^ 2 / 2 := by
        calc Quadrature.triangleStroudQuad 1
              (fun z ↦ ⟪gradient u_π (φ₀ j z), gradient u_π (φ₀ j z)⟫_ℝ)
            = Quadrature.triangleStroudQuad 1 (fun _ ↦ c ^ 2) := by
              simp only [Quadrature.triangleStroudQuad_def]
              exact Finset.sum_congr rfl fun p _ ↦ by rw [hstrip_val j _ (hnode₀ j p)]
          _ = c ^ 2 / 2 := Quadrature.triangleStroudQuad_const zero_lt_one _
      have hq1 : Quadrature.triangleStroudQuad 1
            (fun z ↦ ⟪gradient u_π (φ₁ j z), gradient u_π (φ₁ j z)⟫_ℝ) = c ^ 2 / 2 := by
        calc Quadrature.triangleStroudQuad 1
              (fun z ↦ ⟪gradient u_π (φ₁ j z), gradient u_π (φ₁ j z)⟫_ℝ)
            = Quadrature.triangleStroudQuad 1 (fun _ ↦ c ^ 2) := by
              simp only [Quadrature.triangleStroudQuad_def]
              exact Finset.sum_congr rfl fun p _ ↦ by rw [hstrip_val j _ (hnode₁ j p)]
          _ = c ^ 2 / 2 := Quadrature.triangleStroudQuad_const zero_lt_one _
      rw [hq0, hq1]; ring
    have hg_int : IntegrableOn (fun p ↦ ⟪gradient u_π p, gradient u_π p⟫_ℝ)
        unitSquareEuclid2D volume := by
      obtain ⟨L_u, hLu⟩ := (lipschitz_nnRealize Φ rfl rfl hK).1
      have : IsFiniteMeasure (volume.restrict unitSquareEuclid2D) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact isBounded_unitSquareEuclid2D.measure_lt_top⟩
      have hm : AEStronglyMeasurable (fun p ↦ ⟪gradient u_π p, gradient u_π p⟫_ℝ)
          (volume.restrict unitSquareEuclid2D) :=
        ((continuous_fst.inner continuous_snd).measurable.comp
          ((measurable_gradient u_π).prodMk (measurable_gradient u_π))).aestronglyMeasurable
      refine Integrable.of_bound hm ((L_u : ℝ) ^ 2) (ae_of_all _ fun p ↦ ?_)
      have hfn : ‖gradient u_π p‖ ≤ (L_u : ℝ) := by
        rw [gradient, LinearIsometryEquiv.norm_map]
        exact norm_fderiv_le_of_lipschitz ℝ hLu
      rw [Real.norm_eq_abs, real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) hfn 2
    have hI_fub : I u_π u_π = ∫ t₀ in (-1 : ℝ)..1,
        ∫ t₁ in (-1 : ℝ)..1, ⟪gradient u_π !₂[t₀, t₁], gradient u_π !₂[t₀, t₁]⟫_ℝ := by
      dsimp only [I]
      rw [dirichletWeakBilinear_def]
      exact integral_unitSquareEuclid2D hg_int
    have hstrip_int : ∀ j : Fin (k + 1), ∀ t₀ ∈ Set.Ioo (l j.castSucc) (l j.succ),
        (∫ t₁ in (-1 : ℝ)..1, ⟪gradient u_π !₂[t₀, t₁], gradient u_π !₂[t₀, t₁]⟫_ℝ) =
          2 * (Classical.choose (huπ_const j)) ^ 2 := fun j t₀ ht₀ ↦ by
      have hfun : ∀ t₁ ∈ Set.Ioo (-1 : ℝ) 1,
          ⟪gradient u_π !₂[t₀, t₁], gradient u_π !₂[t₀, t₁]⟫_ℝ =
            (Classical.choose (huπ_const j)) ^ 2 := fun t₁ ht₁ ↦
        hstrip_val j !₂[t₀, t₁] ⟨by simpa using ht₀, by simpa using ht₁⟩
      rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
        integral_Ioc_eq_integral_Ioo, setIntegral_congr_fun measurableSet_Ioo hfun,
        setIntegral_const, Real.volume_real_Ioo_of_le (by norm_num : (-1 : ℝ) ≤ 1), smul_eq_mul]
      norm_num
    let F : ℝ → ℝ := fun t₀ ↦
      ∫ t₁ in (-1 : ℝ)..1, ⟪gradient u_π !₂[t₀, t₁], gradient u_π !₂[t₀, t₁]⟫_ℝ
    have hint_adj : ∀ j : ℕ, (hj : j < k + 1) →
        IntervalIntegrable F volume (l ⟨j, by omega⟩) (l ⟨j + 1, by omega⟩) := fun j hj ↦ by
      have hlt : l ⟨j, by omega⟩ < l ⟨j + 1, by omega⟩ :=
        hl_mono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j))
      refine (intervalIntegrable_iff_integrableOn_Ioo_of_le hlt.le).mpr ?_
      refine (integrableOn_const (C := 2 * (Classical.choose (huπ_const ⟨j, hj⟩)) ^ 2)
        (hs := by simp [Real.volume_Ioo])).congr_fun (fun t₀ ht₀ ↦ ?_) measurableSet_Ioo
      exact (hstrip_int ⟨j, hj⟩ t₀ ht₀).symm
    have hcell_int : ∀ j : Fin (k + 1),
        (∫ t₀ in (l j.castSucc)..(l j.succ), F t₀) =
          (l j.succ - l j.castSucc) * (2 * (Classical.choose (huπ_const j)) ^ 2) := fun j ↦ by
      have hlt := hl_mono j.castSucc_lt_succ
      rw [intervalIntegral.integral_of_le hlt.le, integral_Ioc_eq_integral_Ioo,
        setIntegral_congr_fun measurableSet_Ioo (hstrip_int j), setIntegral_const,
        Real.volume_real_Ioo_of_le hlt.le, smul_eq_mul]
    have hsum_int :
        ∑ j : Fin (k + 1), (∫ t₀ in (l j.castSucc)..(l j.succ), F t₀) =
          ∫ t₀ in (-1 : ℝ)..1, F t₀ := by
      let lNat : ℕ → ℝ := fun j ↦ if hj : j < k + 2 then l ⟨j, hj⟩ else 1
      have hconv :
          (∑ j : Fin (k + 1), ∫ t₀ in (l j.castSucc)..(l j.succ), F t₀) =
          ∑ j ∈ Finset.range (k + 1), ∫ t₀ in (lNat j)..(lNat (j + 1)), F t₀ := by
        rw [← Fin.sum_univ_eq_sum_range (fun j ↦ ∫ t₀ in (lNat j)..(lNat (j + 1)), F t₀)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj := j.isLt
        dsimp only [lNat, Fin.castSucc, Fin.succ]
        simp [show j.1 < k + 2 by omega, show j.1 + 1 < k + 2 by omega]
        rfl
      have hint_nat : ∀ j : ℕ, j < k + 1 →
          IntervalIntegrable F volume (lNat j) (lNat (j + 1)) := fun j hj ↦ by
        dsimp only [lNat]
        simp only [show j < k + 2 by omega, show j + 1 < k + 2 by omega, ↓reduceDIte]
        exact hint_adj j hj
      have hl0' : lNat 0 = -1 := by simp [lNat, hl0]
      have hl1' : lNat (k + 1) = 1 := by
        have : lNat (k + 1) = l (Fin.last (k + 1)) := by simp [lNat, Fin.last]
        rw [this, hl1]
      rw [hconv, intervalIntegral.sum_integral_adjacent_intervals hint_nat, hl0', hl1']
    rw [hQ_sum, show ∑ j : Fin (k + 1),
        (l j.succ - l j.castSucc) * (2 * (Classical.choose (huπ_const j)) ^ 2) =
        ∑ j : Fin (k + 1), ∫ t₀ in (l j.castSucc)..(l j.succ), F t₀ from
        Finset.sum_congr rfl fun j _ ↦ (hcell_int j).symm,
      hsum_int, ← hI_fub]
  have hfinal := hπ_bound U Q huρ_mem huπ_mem hQ_add_l hQ_add_r hQ_bd
  rw [hQ_exact, sub_self, abs_zero, add_zero] at hfinal
  exact ⟨cpwlFromNodes S, U, Q, hπ_mem, huρ_mem, huπ_mem, hQ_add_l, hQ_add_r, hQ_bd,
    hQ_exact, hfinal⟩

end Witness2D

end Papers.arxiv_2303_11617

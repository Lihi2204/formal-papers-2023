module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Fominyh, "A method for finding a
   solution to the nonsmooth differential inclusion of a special structure", arXiv:2305.01781,
   https://arxiv.org/abs/2305.01781v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.FiniteMin
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Papers.arxiv_2305_01781.TrajectorySpace

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Finite-Dimensional Superdifferential Steepest Descent and 1D Functional Example

Finite-dimensional superdifferential steepest descent for $\varphi(x) = \min_{i \in s} f_i(x)$ on
$\mathbb{R}^n$ (`template.tex:790–884, 1007–1009`, `\label{6.2}`–`\label{6.9}`)
and the worked 1D functional example (`template.tex:908–940`) of `arXiv:2305.01781v1`.

## Main declarations

* `Papers.arxiv_2305_01781.hasSuperdiffAt_finsetMinEnvelope`,
  `Papers.arxiv_2305_01781.finiteMinSuperdiff`,
  `Papers.arxiv_2305_01781.finiteMinSteepestSlope`: superdifferential, steepest
  slope, optimality, max-norm vertex, and descent.
* `Papers.arxiv_2305_01781.IsFiniteSteepestDescentSeq`,
  `Papers.arxiv_2305_01781.liminf_finiteMinSteepestSlope_ge_zero`,
  `Papers.arxiv_2305_01781.tendsto_finiteMinSteepestSlope_zero`: stationarity.
* `Papers.arxiv_2305_01781.toyMinSqFunctional`, `Papers.arxiv_2305_01781.toyDirG`,
  `Papers.arxiv_2305_01781.toyMajorantFunctional`, `Papers.arxiv_2305_01781.toyNextIter`:
  worked 1D functional example (`template.tex:908–940`).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped Gradient Pointwise RealInnerProductSpace

namespace Papers.arxiv_2305_01781

namespace TauCeti
export PaperLib.Convex (finsetMinEnvelope finsetMinEnvelope_le exists_mem_eq_finsetMinEnvelope
  continuous_finsetMinEnvelope activeMinSet activeMinSet_subset activeMinSet_nonempty)
end TauCeti

section FiniteMin

variable {ι : Type*} {n : ℕ}

/-- Attainment of $\min_{i \in R(x_0)} \langle v_i, g \rangle =
\min_{w \in \mathrm{co}\{v_i \mid i \in R(x_0)\}} \langle w, g \rangle$. -/
theorem isLeast_activeMinSet_and_convexHull_inner (s : Finset ι) (hs : s.Nonempty)
    (f : ι → PhaseVec n → ℝ) (v : ι → PhaseVec n) (x₀ g : PhaseVec n) :
    IsLeast ((fun i ↦ ⟪v i, g⟫) '' TauCeti.activeMinSet s hs f x₀)
      (sInf ((fun i ↦ ⟪v i, g⟫) '' TauCeti.activeMinSet s hs f x₀)) ∧
    IsLeast ((fun w : PhaseVec n ↦ ⟪w, g⟫) '' convexHull ℝ (v '' TauCeti.activeMinSet s hs f x₀))
      (sInf ((fun i ↦ ⟪v i, g⟫) '' TauCeti.activeMinSet s hs f x₀)) := by
  set R₀ := TauCeti.activeMinSet s hs f x₀
  set m := sInf ((fun i ↦ ⟪v i, g⟫) '' R₀)
  have hI := ((s.finite_toSet.subset (TauCeti.activeMinSet_subset s hs f x₀)).image
    fun i ↦ ⟪v i, g⟫).isCompact
  have hm_lb : ∀ y ∈ (fun i ↦ ⟪v i, g⟫) '' R₀, m ≤ y := fun _ hy ↦ csInf_le hI.bddBelow hy
  obtain ⟨i₀, hi₀, hi₀_eq⟩ := hI.sInf_mem ((TauCeti.activeMinSet_nonempty s hs f x₀).image _)
  refine ⟨⟨⟨i₀, hi₀, hi₀_eq⟩, hm_lb⟩,
    ⟨⟨v i₀, subset_convexHull ℝ (v '' R₀) ⟨i₀, hi₀, rfl⟩, hi₀_eq⟩, ?_⟩⟩
  rintro _ ⟨w, hw, rfl⟩
  refine convexHull_min (t := {u : PhaseVec n | m ≤ ⟪u, g⟫})
    (by rintro _ ⟨i, hi, rfl⟩; exact hm_lb _ ⟨i, hi, rfl⟩)
    (fun u₁ hu₁ u₂ hu₂ a b ha hb hab ↦ ?_) hw
  change m ≤ ⟪a • u₁ + b • u₂, g⟫
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  exact (show m = a * m + b * m by linear_combination -m * hab).trans_le
    (add_le_add (mul_le_mul_of_nonneg_left hu₁ ha) (mul_le_mul_of_nonneg_left hu₂ hb))

private lemma hasRightDirDerivAt_finsetMinEnvelope_aux (s : Finset ι) (hs : s.Nonempty)
    {f : ι → PhaseVec n → ℝ} {f' : ι → PhaseVec n →L[ℝ] ℝ} {x₀ : PhaseVec n}
    (hf : ∀ i ∈ s, HasFDerivAt (f i) (f' i) x₀) (g : PhaseVec n) :
    HasRightDirDerivAt (TauCeti.finsetMinEnvelope s hs f) x₀ g
      (sInf ((fun i ↦ ⟪(InnerProductSpace.toDual ℝ (PhaseVec n)).symm (f' i), g⟫) ''
        TauCeti.activeMinSet s hs f x₀)) := by
  let v := fun i ↦ (InnerProductSpace.toDual ℝ (PhaseVec n)).symm (f' i)
  let φ := TauCeti.finsetMinEnvelope s hs f
  obtain ⟨⟨⟨i₀, hi₀, hi₀_eq⟩, hm_lb⟩, _⟩ := isLeast_activeMinSet_and_convexHull_inner s hs f v x₀ g
  dsimp only at hi₀_eq
  have hdir : ∀ i ∈ s,
      Tendsto (fun α : ℝ ↦ α⁻¹ * (f i (x₀ + α • g) - f i x₀)) (𝓝[>] 0) (𝓝 ⟪v i, g⟫) := fun i hi ↦ by
    obtain ⟨_, hd, ⟨⟨_, rfl, rfl⟩, _⟩⟩ :=
      ((hasSuperdiffAt_def _ _ _).mp (hasSuperdiffAt_of_hasFDerivAt (hf i hi))).2.2.2 g
    exact (hasRightDirDerivAt_def _ _ _ _).mp hd
  rw [hasRightDirDerivAt_def, tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · classical
    have hall : ∀ i ∈ s, ∀ᶠ α : ℝ in 𝓝[>] 0, a < α⁻¹ * (f i (x₀ + α • g) - φ x₀) := fun i hi ↦ by
      by_cases hact : i ∈ TauCeti.activeMinSet s hs f x₀
      · filter_upwards [(hdir i hi).eventually (lt_mem_nhds (ha.trans_le (hm_lb ⟨i, hact, rfl⟩)))]
          with α hα
        dsimp only [φ]; rwa [← hact.2]
      · have hgt : φ x₀ < f i x₀ := lt_of_le_of_ne
          (TauCeti.finsetMinEnvelope_le s hs f x₀ hi) fun h ↦ hact ⟨hi, h.symm⟩
        let δ := (f i x₀ - φ x₀) / 2
        have hδ : 0 < δ := by positivity
        have hlt_δ : φ x₀ + δ < f i x₀ := by linarith [show δ = (f i x₀ - φ x₀) / 2 from rfl]
        have hcont : Tendsto (fun α : ℝ ↦ f i (x₀ + α • g)) (𝓝[>] 0) (𝓝 (f i x₀)) :=
          tendsto_nhdsWithin_of_tendsto_nhds ((hf i hi).continuousAt.tendsto.comp
            (by simpa using tendsto_const_nhds.add ((continuous_id.tendsto (0 : ℝ)).smul_const g)))
        filter_upwards [Ioo_mem_nhdsGT (div_pos hδ (by positivity : 0 < |a| + 1)),
            hcont.eventually (lt_mem_nhds hlt_δ)] with α hα hfi
        have hmul1 : α * (|a| + 1) < δ := (lt_div_iff₀ (by positivity)).mp hα.2
        have hmul2 : α * a < f i (x₀ + α • g) - φ x₀ := by
          nlinarith [le_abs_self a, hα.1, show δ = (f i x₀ - φ x₀) / 2 from rfl]
        exact (inv_mul_cancel_left₀ hα.1.ne' a).symm.trans_lt
          (mul_lt_mul_of_pos_left hmul2 (inv_pos.mpr hα.1))
    filter_upwards [(Filter.eventually_all_finset s).mpr hall] with α hα
    obtain ⟨i, hi, hmin⟩ := TauCeti.exists_mem_eq_finsetMinEnvelope s hs f (x₀ + α • g)
    simpa [hmin] using hα i hi
  · filter_upwards [self_mem_nhdsWithin,
        (hdir i₀ hi₀.1).eventually (gt_mem_nhds (hi₀_eq.symm ▸ hb))] with α (hα : 0 < α) hlt
    have hle := TauCeti.finsetMinEnvelope_le s hs f (x₀ + α • g) hi₀.1
    exact (show α⁻¹ * (φ (x₀ + α • g) - φ x₀) ≤ α⁻¹ * (f i₀ (x₀ + α • g) - f i₀ x₀) by
      dsimp only [φ]; rw [← hi₀.2]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right hle _) (inv_nonneg.mpr hα.le)).trans_lt hlt

/-- Superdifferential and directional-derivative formula (`template.tex:800–805`). -/
theorem hasSuperdiffAt_finsetMinEnvelope (s : Finset ι) (hs : s.Nonempty)
    {f : ι → PhaseVec n → ℝ} {f' : ι → PhaseVec n →L[ℝ] ℝ} {x₀ : PhaseVec n}
    (hf : ∀ i ∈ s, HasFDerivAt (f i) (f' i) x₀) :
    HasSuperdiffAt (TauCeti.finsetMinEnvelope s hs f) x₀
      (convexHull ℝ ((fun i ↦ (InnerProductSpace.toDual ℝ (PhaseVec n)).symm (f' i)) ''
        TauCeti.activeMinSet s hs f x₀)) ∧
    ∀ g : PhaseVec n, rightDirDeriv (TauCeti.finsetMinEnvelope s hs f) x₀ g =
      sInf ((fun i ↦ ⟪(InnerProductSpace.toDual ℝ (PhaseVec n)).symm (f' i), g⟫) ''
        TauCeti.activeMinSet s hs f x₀) := by
  let v := fun i ↦ (InnerProductSpace.toDual ℝ (PhaseVec n)).symm (f' i)
  have hR_fin := s.finite_toSet.subset (TauCeti.activeMinSet_subset s hs f x₀)
  refine ⟨(hasSuperdiffAt_def _ _ _).mpr
    ⟨((TauCeti.activeMinSet_nonempty s hs f x₀).image v).convexHull (𝕜 := ℝ),
     convex_convexHull ℝ _, Set.Finite.isCompact_convexHull (𝕜 := ℝ) (hR_fin.image v),
     fun g ↦ ⟨_, hasRightDirDerivAt_finsetMinEnvelope_aux s hs hf g,
       (isLeast_activeMinSet_and_convexHull_inner s hs f v x₀ g).2⟩⟩,
    fun g ↦ (hasRightDirDerivAt_finsetMinEnvelope_aux s hs hf g).rightDirDeriv_eq⟩

/-- Convex-hull superdifferential $\overline\partial \varphi(x)$ (`template.tex:805`). -/
noncomputable def finiteMinSuperdiff (s : Finset ι) (hs : s.Nonempty) (f : ι → PhaseVec n → ℝ)
    (x : PhaseVec n) : Set (PhaseVec n) :=
  convexHull ℝ ((fun i ↦ ∇ (f i) x) '' TauCeti.activeMinSet s hs f x)
theorem finiteMinSuperdiff_def (s : Finset ι) (hs : s.Nonempty) (f : ι → PhaseVec n → ℝ)
    (x : PhaseVec n) : finiteMinSuperdiff s hs f x =
      convexHull ℝ ((fun i ↦ ∇ (f i) x) '' TauCeti.activeMinSet s hs f x) := by rfl

/-- Specialization of `\label{6.2}` to `Fin M` (`[NeZero M]`) and `gradient`. -/
theorem hasSuperdiffAt_finMinEnvelope {M : ℕ} [NeZero M] {f : Fin M → PhaseVec n → ℝ}
    {x₀ : PhaseVec n} (hf : ∀ i : Fin M, DifferentiableAt ℝ (f i) x₀) :
    HasSuperdiffAt (TauCeti.finsetMinEnvelope Finset.univ Finset.univ_nonempty f) x₀
      (finiteMinSuperdiff Finset.univ Finset.univ_nonempty f x₀) :=
  (hasSuperdiffAt_finsetMinEnvelope Finset.univ Finset.univ_nonempty
    (f' := fun i ↦ fderiv ℝ (f i) x₀) fun i _ ↦ (hf i).hasFDerivAt).1

/-- Directional derivative formula in terms of `gradient`. -/
theorem rightDirDeriv_finsetMinEnvelope (s : Finset ι) (hs : s.Nonempty) {f : ι → PhaseVec n → ℝ}
    {x₀ : PhaseVec n} (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x₀) (g : PhaseVec n) :
    rightDirDeriv (TauCeti.finsetMinEnvelope s hs f) x₀ g =
      sInf ((fun i ↦ ⟪∇ (f i) x₀, g⟫) '' TauCeti.activeMinSet s hs f x₀) :=
  (hasSuperdiffAt_finsetMinEnvelope s hs
    (f' := fun i ↦ fderiv ℝ (f i) x₀) fun i hi ↦ (hf i hi).hasFDerivAt).2 g

/-- Steepest-descent directional slope $\Psi(x)$ (`template.tex:815`). -/
noncomputable def finiteMinSteepestSlope (s : Finset ι) (hs : s.Nonempty)
    (f : ι → PhaseVec n → ℝ) (x : PhaseVec n) : ℝ :=
  sInf ((fun g : PhaseVec n ↦ sInf ((fun i ↦ ⟪∇ (f i) x, g⟫) '' TauCeti.activeMinSet s hs f x)) ''
    Metric.sphere (0 : PhaseVec n) 1)
theorem finiteMinSteepestSlope_def (s : Finset ι) (hs : s.Nonempty)
    (f : ι → PhaseVec n → ℝ) (x : PhaseVec n) : finiteMinSteepestSlope s hs f x =
      sInf ((fun g ↦ sInf ((fun i ↦ ⟪∇ (f i) x, g⟫) '' TauCeti.activeMinSet s hs f x)) ''
        Metric.sphere (0 : PhaseVec n) 1) := by rfl

/-- Attainment of $\max_{w \in \overline\partial \varphi(x_0)} \|w\|$ at an active gradient vertex
$\nabla f_{i_0}(x_0)$. -/
theorem exists_activeMinSet_isGreatest_norm_superdiff (s : Finset ι) (hs : s.Nonempty)
    (f : ι → PhaseVec n → ℝ) (x₀ : PhaseVec n) :
    ∃ i₀ ∈ TauCeti.activeMinSet s hs f x₀, ∇ (f i₀) x₀ ∈ finiteMinSuperdiff s hs f x₀ ∧
      IsGreatest ((fun w : PhaseVec n ↦ ‖w‖) '' finiteMinSuperdiff s hs f x₀) ‖∇ (f i₀) x₀‖ := by
  have hN := ((s.finite_toSet.subset (TauCeti.activeMinSet_subset s hs f x₀)).image
    fun i ↦ ‖∇ (f i) x₀‖).isCompact
  obtain ⟨i₀, hi₀, hi₀_eq⟩ := hN.sSup_mem ((TauCeti.activeMinSet_nonempty s hs f x₀).image _)
  dsimp only at hi₀_eq
  have hw₀ : ∇ (f i₀) x₀ ∈ finiteMinSuperdiff s hs f x₀ := subset_convexHull ℝ _ ⟨i₀, hi₀, rfl⟩
  refine ⟨i₀, hi₀, hw₀, ⟨⟨∇ (f i₀) x₀, hw₀, rfl⟩, ?_⟩⟩
  rintro _ ⟨w, hw, rfl⟩
  have hsub : (fun i ↦ ∇ (f i) x₀) '' TauCeti.activeMinSet s hs f x₀ ⊆
      Metric.closedBall (0 : PhaseVec n) ‖∇ (f i₀) x₀‖ := by
    rintro _ ⟨i, hi, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, hi₀_eq]; exact le_csSup hN.bddAbove ⟨i, hi, rfl⟩
  simpa [Metric.mem_closedBall, dist_zero_right] using
    convexHull_min hsub (convex_closedBall (0 : PhaseVec n) ‖∇ (f i₀) x₀‖) hw

/-- Unit-sphere minimum attainment and $\Psi(x_0) = -\|w_0\|$. -/
theorem isLeast_sphere_finiteMinSteepestSlope [NeZero n] (s : Finset ι) (hs : s.Nonempty)
    (f : ι → PhaseVec n → ℝ) (x₀ : PhaseVec n) {w₀ : PhaseVec n}
    (hw₀ : w₀ ∈ finiteMinSuperdiff s hs f x₀)
    (hmax : IsGreatest ((fun w : PhaseVec n ↦ ‖w‖) '' finiteMinSuperdiff s hs f x₀) ‖w₀‖) :
    IsLeast ((fun g : PhaseVec n ↦
      sInf ((fun i ↦ ⟪∇ (f i) x₀, g⟫) '' TauCeti.activeMinSet s hs f x₀)) ''
      Metric.sphere (0 : PhaseVec n) 1) (-‖w₀‖) ∧
    finiteMinSteepestSlope s hs f x₀ = -‖w₀‖ ∧
    (w₀ ≠ 0 → sInf ((fun i ↦ ⟪∇ (f i) x₀, -(‖w₀‖⁻¹ • w₀)⟫) ''
      TauCeti.activeMinSet s hs f x₀) = -‖w₀‖) := by
  classical
  let dirMin : PhaseVec n → ℝ :=
    fun g ↦ sInf ((fun i ↦ ⟪∇ (f i) x₀, g⟫) '' TauCeti.activeMinSet s hs f x₀)
  have hlb : ∀ g ∈ Metric.sphere (0 : PhaseVec n) 1, -‖w₀‖ ≤ dirMin g := fun g hg ↦ by
    have hg_norm : ‖g‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hg
    obtain ⟨⟨⟨i₁, hi₁, hi₁_eq⟩, _⟩, _⟩ :=
      isLeast_activeMinSet_and_convexHull_inner s hs f (fun i ↦ ∇ (f i) x₀) x₀ g
    have hnorm_le := hmax.2 ⟨∇ (f i₁) x₀, subset_convexHull ℝ _ ⟨i₁, hi₁, rfl⟩, rfl⟩
    have hcs : -⟪∇ (f i₁) x₀, g⟫ ≤ ‖∇ (f i₁) x₀‖ := by
      simpa [inner_neg_right, norm_neg, hg_norm] using real_inner_le_norm (∇ (f i₁) x₀) (-g)
    dsimp only [dirMin] at hi₁_eq ⊢; linarith
  let g₀ : PhaseVec n :=
    if w₀ = 0 then EuclideanSpace.single ⟨0, NeZero.pos n⟩ 1 else -(‖w₀‖⁻¹ • w₀)
  have hg₀ : g₀ ∈ Metric.sphere (0 : PhaseVec n) 1 := by
    by_cases hw0 : w₀ = 0
    · simp [g₀, hw0]
    · rw [Metric.mem_sphere, dist_zero_right]; simp [g₀, hw0, norm_smul]
  have hle := (isLeast_activeMinSet_and_convexHull_inner s hs f
    (fun i ↦ ∇ (f i) x₀) x₀ g₀).2.2 ⟨w₀, hw₀, rfl⟩
  have hval : ⟪w₀, g₀⟫ = -‖w₀‖ := by
    by_cases hw0 : w₀ = 0
    · simp [g₀, hw0]
    · simp only [g₀, hw0, ↓reduceIte, inner_neg_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq]; field_simp [norm_ne_zero_iff.mpr hw0]
  have heq : dirMin g₀ = -‖w₀‖ := le_antisymm (hle.trans_eq hval) (hlb g₀ hg₀)
  have hisLeast : IsLeast (dirMin '' Metric.sphere (0 : PhaseVec n) 1) (-‖w₀‖) :=
    ⟨⟨g₀, hg₀, heq⟩, by rintro _ ⟨g, hg, rfl⟩; exact hlb g hg⟩
  refine ⟨hisLeast, hisLeast.csInf_eq, fun hw0 ↦ ?_⟩
  simp only [g₀, hw0, ↓reduceIte] at heq; exact heq

/-- Equality $\Psi(x_0) = -\|w_0\|$ for a max-norm supergradient (`\label{6.4}`–`\label{6.6}`). -/
theorem finiteMinSteepestSlope_eq_neg_max_norm [NeZero n] (s : Finset ι) (hs : s.Nonempty)
    (f : ι → PhaseVec n → ℝ) (x₀ : PhaseVec n) {w₀ : PhaseVec n}
    (hw₀ : w₀ ∈ finiteMinSuperdiff s hs f x₀)
    (hmax : IsGreatest ((fun w : PhaseVec n ↦ ‖w‖) '' finiteMinSuperdiff s hs f x₀) ‖w₀‖) :
    finiteMinSteepestSlope s hs f x₀ = -‖w₀‖ :=
  (isLeast_sphere_finiteMinSteepestSlope s hs f x₀ hw₀ hmax).2.1

/-- The steepest-descent directional slope $\Psi(x)$ is everywhere nonpositive. -/
theorem finiteMinSteepestSlope_nonpos [NeZero n] (s : Finset ι) (hs : s.Nonempty)
    (f : ι → PhaseVec n → ℝ) (x : PhaseVec n) : finiteMinSteepestSlope s hs f x ≤ 0 := by
  obtain ⟨_, _, hw₀, hmax⟩ := exists_activeMinSet_isGreatest_norm_superdiff s hs f x
  rw [finiteMinSteepestSlope_eq_neg_max_norm s hs f x hw₀ hmax]
  exact neg_nonpos.mpr (norm_nonneg _)

/-- Necessary optimality condition $0 \le \Psi(x^*)$ and $\Psi(x^*) = 0$ at any local minimizer
$x^*$ of $\varphi(x) = \min_{i \in s} f_i(x)$ (`template.tex:810, 817`). -/
theorem finiteMinSteepestSlope_nonneg_of_isLocalMin [NeZero n] (s : Finset ι) (hs : s.Nonempty)
    {f : ι → PhaseVec n → ℝ} {xStar : PhaseVec n} (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) xStar)
    (hmin : IsLocalMin (TauCeti.finsetMinEnvelope s hs f) xStar) :
    0 ≤ finiteMinSteepestSlope s hs f xStar ∧ finiteMinSteepestSlope s hs f xStar = 0 := by
  have hnn : 0 ≤ finiteMinSteepestSlope s hs f xStar := by
    obtain ⟨_, _, hw₀, hmax⟩ := exists_activeMinSet_isGreatest_norm_superdiff s hs f xStar
    obtain ⟨⟨⟨g₀, _, hg₀_eq⟩, _⟩, hsl_eq, _⟩ :=
      isLeast_sphere_finiteMinSteepestSlope s hs f xStar hw₀ hmax
    dsimp only at hg₀_eq; rw [hsl_eq, ← hg₀_eq]
    have hdir := (hasRightDirDerivAt_def _ _ _ _).mp (hasRightDirDerivAt_finsetMinEnvelope_aux s hs
      (f' := fun i ↦ fderiv ℝ (f i) xStar) (fun i hi ↦ (hf i hi).hasFDerivAt) g₀)
    have hline : Tendsto (fun α : ℝ ↦ xStar + α • g₀) (𝓝[>] 0) (𝓝 xStar) :=
      tendsto_nhdsWithin_of_tendsto_nhds
        (by simpa using tendsto_const_nhds.add ((continuous_id.tendsto (0 : ℝ)).smul_const g₀))
    refine ge_of_tendsto hdir ?_
    filter_upwards [self_mem_nhdsWithin, hline.eventually hmin] with α (hα : 0 < α) hle
    exact mul_nonneg (inv_nonneg.mpr hα.le) (sub_nonneg.mpr hle)
  exact ⟨hnn, le_antisymm (finiteMinSteepestSlope_nonpos s hs f xStar) hnn⟩

/-- Stationarity $\Psi(x^*) = 0$ at any global minimizer $x^*$. -/
theorem finiteMinSteepestSlope_eq_zero_of_isMinOn_univ [NeZero n] (s : Finset ι) (hs : s.Nonempty)
    {f : ι → PhaseVec n → ℝ} {xStar : PhaseVec n} (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) xStar)
    (hmin : IsMinOn (TauCeti.finsetMinEnvelope s hs f) Set.univ xStar) :
    finiteMinSteepestSlope s hs f xStar = 0 :=
  (finiteMinSteepestSlope_nonneg_of_isLocalMin s hs hf (hmin.isLocalMin Filter.univ_mem)).2

/-- When $\Psi(x_0) < 0$ and $w_0 \in \overline\partial \varphi(x_0)$ maximizes $\|w\|$,
$g_0 = -\|w_0\|^{-1} w_0$ has unit norm and slope $\Psi(x_0) = -\|w_0\| < 0$. -/
theorem steepestDescentDir_mem_sphere_and_slope [NeZero n] (s : Finset ι) (hs : s.Nonempty)
    {f : ι → PhaseVec n → ℝ} {x₀ w₀ : PhaseVec n} (hw₀ : w₀ ∈ finiteMinSuperdiff s hs f x₀)
    (hmax : IsGreatest ((fun w : PhaseVec n ↦ ‖w‖) '' finiteMinSuperdiff s hs f x₀) ‖w₀‖)
    (hneg : finiteMinSteepestSlope s hs f x₀ < 0) :
    let g₀ := -(‖w₀‖⁻¹ • w₀)
    w₀ ≠ 0 ∧ ‖g₀‖ = 1 ∧
      sInf ((fun i ↦ ⟪∇ (f i) x₀, g₀⟫) '' TauCeti.activeMinSet s hs f x₀) =
        finiteMinSteepestSlope s hs f x₀ ∧
      finiteMinSteepestSlope s hs f x₀ = -‖w₀‖ := by
  obtain ⟨_, hsl, hne_eq⟩ := isLeast_sphere_finiteMinSteepestSlope s hs f x₀ hw₀ hmax
  have hpos : 0 < ‖w₀‖ := by linarith
  have hw0_ne : w₀ ≠ 0 := norm_ne_zero_iff.mp hpos.ne'
  have hnorm_g₀ : ‖-(‖w₀‖⁻¹ • w₀)‖ = 1 := by
    rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hpos.ne']
  exact ⟨hw0_ne, hnorm_g₀, (hne_eq hw0_ne).trans hsl.symm, hsl⟩

/-- Existence of an exact line-search step $\alpha_k \ge 0$ minimizing $\alpha \mapsto
\varphi(x_k + \alpha g_k)$ on $[0, \infty)$ (`template.tex:832–837`). -/
theorem exists_exactLineSearch_finsetMinEnvelope (s : Finset ι) (hs : s.Nonempty)
    {f : ι → PhaseVec n → ℝ} (hcont : ∀ i ∈ s, Continuous (f i)) {x₁ xk g : PhaseVec n}
    (hbdd : Bornology.IsBounded {x : PhaseVec n |
      TauCeti.finsetMinEnvelope s hs f x ≤ TauCeti.finsetMinEnvelope s hs f x₁})
    (hxk : TauCeti.finsetMinEnvelope s hs f xk ≤ TauCeti.finsetMinEnvelope s hs f x₁)
    (hg : ‖g‖ = 1) :
    ∃ αk : ℝ, 0 ≤ αk ∧
      IsMinOn (fun α : ℝ ↦ TauCeti.finsetMinEnvelope s hs f (xk + α • g)) (Set.Ici 0) αk := by
  set φ := TauCeti.finsetMinEnvelope s hs f
  have hψ_cont : Continuous fun α : ℝ ↦ φ (xk + α • g) :=
    (TauCeti.continuous_finsetMinEnvelope hs hcont).comp
      (continuous_const.add (continuous_id.smul continuous_const))
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : PhaseVec n)).mp hbdd
  let A : ℝ := max R 0 + ‖xk‖ + 1
  have hA : 0 ≤ A := add_nonneg (add_nonneg (le_max_right R 0) (norm_nonneg xk)) zero_le_one
  obtain ⟨αk, hαk_mem, hαk_min⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hA) hψ_cont.continuousOn
  refine ⟨αk, hαk_mem.1, fun α (hα : 0 ≤ α) ↦ ?_⟩
  change φ (xk + αk • g) ≤ φ (xk + α • g)
  by_cases hle : α ≤ A
  · exact hαk_min ⟨hα, hle⟩
  · push Not at hle
    have h0 : φ (xk + αk • g) ≤ φ (xk + (0 : ℝ) • g) := hαk_min ⟨le_rfl, hA⟩
    rw [zero_smul, add_zero] at h0
    by_contra hlt; push Not at hlt
    have hball := (Metric.mem_closedBall.mp (hR ((hlt.le.trans h0).trans hxk))).trans
      (le_max_left R 0)
    rw [dist_zero_right] at hball
    have hstep : α = ‖α • g‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hA.trans_lt hle), hg, mul_one]
    have htri : ‖α • g‖ ≤ ‖xk + α • g‖ + ‖xk‖ := by
      simpa [add_sub_cancel_left] using norm_sub_le (xk + α • g) xk
    linarith [show A = max R 0 + ‖xk‖ + 1 from rfl]

/-- Strict decrease $\varphi(x_k + \alpha_k g_k) < \varphi(x_k)$ when $\Psi(x_k) < 0$
(`template.tex:838`). -/
theorem strict_descent_of_exactLineSearch (s : Finset ι) (hs : s.Nonempty)
    {f : ι → PhaseVec n → ℝ} {xk g : PhaseVec n} {αk : ℝ}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) xk) (hneg : finiteMinSteepestSlope s hs f xk < 0)
    (hg_dir : rightDirDeriv (TauCeti.finsetMinEnvelope s hs f) xk g =
      finiteMinSteepestSlope s hs f xk)
    (hmin : IsMinOn (fun α : ℝ ↦ TauCeti.finsetMinEnvelope s hs f (xk + α • g)) (Set.Ici 0) αk) :
    TauCeti.finsetMinEnvelope s hs f (xk + αk • g) < TauCeti.finsetMinEnvelope s hs f xk := by
  have haux := hasRightDirDerivAt_finsetMinEnvelope_aux s hs
    (f' := fun i ↦ fderiv ℝ (f i) xk) (fun i hi ↦ (hf i hi).hasFDerivAt) g
  have heq := (rightDirDeriv_finsetMinEnvelope s hs hf g).symm.trans hg_dir
  obtain ⟨α₀, hα₀, hdesc⟩ := exists_pos_lt_of_hasRightDirDerivAt_neg (heq ▸ haux) hneg
  exact (hmin (half_pos hα₀).le).trans_lt (hdesc (α₀ / 2) ⟨half_pos hα₀, half_lt_self hα₀⟩)

/-- Superdifferential steepest-descent sequence $\{x_k\}_{k \in \mathbb{N}}$
(`template.tex:832–838`). -/
def IsFiniteSteepestDescentSeq (s : Finset ι) (hs : s.Nonempty)
    (f : ι → PhaseVec n → ℝ) (x : ℕ → PhaseVec n) : Prop :=
  let φ := TauCeti.finsetMinEnvelope s hs f
  ∀ k : ℕ, (finiteMinSteepestSlope s hs f (x k) = 0 ∧ x (k + 1) = x k) ∨
    (finiteMinSteepestSlope s hs f (x k) < 0 ∧ ∃ (αk : ℝ) (gk : PhaseVec n),
      0 ≤ αk ∧ ‖gk‖ = 1 ∧ rightDirDeriv φ (x k) gk = finiteMinSteepestSlope s hs f (x k) ∧
      x (k + 1) = x k + αk • gk ∧ ∀ α : ℝ, 0 ≤ α → φ (x (k + 1)) ≤ φ (x k + α • gk))
theorem isFiniteSteepestDescentSeq_def (s : Finset ι) (hs : s.Nonempty)
    (f : ι → PhaseVec n → ℝ) (x : ℕ → PhaseVec n) :
    IsFiniteSteepestDescentSeq s hs f x = (let φ := TauCeti.finsetMinEnvelope s hs f
      ∀ k : ℕ, (finiteMinSteepestSlope s hs f (x k) = 0 ∧ x (k + 1) = x k) ∨
        (finiteMinSteepestSlope s hs f (x k) < 0 ∧ ∃ (αk : ℝ) (gk : PhaseVec n),
          0 ≤ αk ∧ ‖gk‖ = 1 ∧ rightDirDeriv φ (x k) gk = finiteMinSteepestSlope s hs f (x k) ∧
          x (k + 1) = x k + αk • gk ∧ ∀ α : ℝ, 0 ≤ α → φ (x (k + 1)) ≤ φ (x k + α • gk))) := by rfl

/-- Objective values $\varphi(x_k)$ along any steepest-descent sequence are nonincreasing. -/
theorem IsFiniteSteepestDescentSeq.antitone_obj {s : Finset ι} {hs : s.Nonempty}
    {f : ι → PhaseVec n → ℝ} {x : ℕ → PhaseVec n} (hseq : IsFiniteSteepestDescentSeq s hs f x) :
    Antitone (fun k ↦ TauCeti.finsetMinEnvelope s hs f (x k)) :=
  antitone_nat_of_succ_le fun k ↦ by
    rcases hseq k with ⟨_, hxk⟩ | ⟨_, _, _, _, _, _, _, hmin⟩
    · rw [hxk]
    · have h0 := hmin 0 le_rfl; rwa [zero_smul, add_zero] at h0

/-- Existence of a steepest-descent sequence from $x_0$ under sublevel boundedness
(`template.tex:832–838`). -/
theorem exists_finiteSteepestDescentSeq [NeZero n] (s : Finset ι) (hs : s.Nonempty)
    {f : ι → PhaseVec n → ℝ} (hf : ∀ i ∈ s, Differentiable ℝ (f i)) (x₀ : PhaseVec n)
    (hbdd : Bornology.IsBounded {y : PhaseVec n |
      TauCeti.finsetMinEnvelope s hs f y ≤ TauCeti.finsetMinEnvelope s hs f x₀}) :
    ∃ x : ℕ → PhaseVec n, x 0 = x₀ ∧ IsFiniteSteepestDescentSeq s hs f x := by
  classical
  set φ := TauCeti.finsetMinEnvelope s hs f
  let Sub := {y : PhaseVec n // φ y ≤ φ x₀}
  have hstep : ∀ u : Sub, ∃ v : Sub,
      (finiteMinSteepestSlope s hs f u.1 = 0 ∧ v.1 = u.1) ∨
        (finiteMinSteepestSlope s hs f u.1 < 0 ∧ ∃ (αk : ℝ) (gk : PhaseVec n),
          0 ≤ αk ∧ ‖gk‖ = 1 ∧ rightDirDeriv φ u.1 gk = finiteMinSteepestSlope s hs f u.1 ∧
          v.1 = u.1 + αk • gk ∧ ∀ α : ℝ, 0 ≤ α → φ v.1 ≤ φ (u.1 + α • gk)) := fun u ↦ by
    by_cases h0 : finiteMinSteepestSlope s hs f u.1 = 0
    · exact ⟨u, Or.inl ⟨h0, rfl⟩⟩
    · have hneg := lt_of_le_of_ne (finiteMinSteepestSlope_nonpos s hs f u.1) h0
      obtain ⟨i₀, _, hw₀, hmax⟩ := exists_activeMinSet_isGreatest_norm_superdiff s hs f u.1
      obtain ⟨_, hg_norm, hg_sInf, _⟩ := steepestDescentDir_mem_sphere_and_slope s hs hw₀ hmax hneg
      set gk := -(‖∇ (f i₀) u.1‖⁻¹ • ∇ (f i₀) u.1)
      have hg_dir :=
        (rightDirDeriv_finsetMinEnvelope s hs (fun i hi ↦ hf i hi u.1) gk).trans hg_sInf
      obtain ⟨αk, hαk_nn, hαk_min⟩ := exists_exactLineSearch_finsetMinEnvelope s hs
        (fun i hi ↦ (hf i hi).continuous) hbdd u.2 hg_norm
      have h0_le : φ (u.1 + αk • gk) ≤ φ (u.1 + (0 : ℝ) • gk) := hαk_min (le_rfl : (0 : ℝ) ≤ 0)
      rw [zero_smul, add_zero] at h0_le
      exact ⟨⟨u.1 + αk • gk, h0_le.trans u.2⟩,
        Or.inr ⟨hneg, αk, gk, hαk_nn, hg_norm, hg_dir, rfl, fun α hα ↦ hαk_min hα⟩⟩
  choose next hnext using hstep
  let seq : ℕ → Sub := fun k ↦ Nat.rec ⟨x₀, le_rfl⟩ (fun _ u ↦ next u) k
  exact ⟨fun k ↦ (seq k).1, rfl, fun k ↦ hnext (seq k)⟩

private lemma continuous_grad_of_contDiff {h : PhaseVec n → ℝ} (hh : ContDiff ℝ 1 h) :
    Continuous (∇ h) :=
  (InnerProductSpace.toDual ℝ (PhaseVec n)).symm.continuous.comp (hh.continuous_fderiv one_ne_zero)

/-- Range and filter boundedness of $\{\Psi(x_k)\}_{k \in \mathbb{N}}$, guarding `Filter.liminf`. -/
theorem bddBelow_and_bddAbove_finiteMinSteepestSlope [NeZero n] (s : Finset ι) (hs : s.Nonempty)
    {f : ι → PhaseVec n → ℝ} (hf : ∀ i ∈ s, ContDiff ℝ 1 (f i)) {x : ℕ → PhaseVec n}
    (hseq : IsFiniteSteepestDescentSeq s hs f x)
    (hbdd : Bornology.IsBounded {y : PhaseVec n |
      TauCeti.finsetMinEnvelope s hs f y ≤ TauCeti.finsetMinEnvelope s hs f (x 0)}) :
    BddBelow (Set.range fun k ↦ finiteMinSteepestSlope s hs f (x k)) ∧
      BddAbove (Set.range fun k ↦ finiteMinSteepestSlope s hs f (x k)) ∧
      IsCoboundedUnder (· ≥ ·) atTop (fun k ↦ finiteMinSteepestSlope s hs f (x k)) ∧
      IsBoundedUnder (· ≥ ·) atTop (fun k ↦ finiteMinSteepestSlope s hs f (x k)) := by
  set φ := TauCeti.finsetMinEnvelope s hs f
  have hφ_cont := TauCeti.continuous_finsetMinEnvelope hs fun i hi ↦ (hf i hi).continuous
  have hS₀_comp := Metric.isCompact_of_isClosed_isBounded (isClosed_Iic.preimage hφ_cont) hbdd
  have hgrad_bdd : ∀ i : ι, ∃ C : ℝ, i ∈ s → ∀ y, φ y ≤ φ (x 0) → ‖∇ (f i) y‖ ≤ C := fun i ↦ by
    by_cases hi : i ∈ s
    · obtain ⟨yM, _, hyM⟩ := hS₀_comp.exists_isMaxOn ⟨x 0, show φ (x 0) ≤ φ (x 0) from le_rfl⟩
        (continuous_norm.comp (continuous_grad_of_contDiff (hf i hi))).continuousOn
      exact ⟨‖∇ (f i) yM‖, fun _ _ hy ↦ hyM hy⟩
    · exact ⟨0, fun h ↦ absurd h hi⟩
  choose C hC using hgrad_bdd
  have hbb : ∀ k, -(s.sup' hs C) ≤ finiteMinSteepestSlope s hs f (x k) := fun k ↦ by
    obtain ⟨i₀, hi₀, hw₀, hmax⟩ := exists_activeMinSet_isGreatest_norm_superdiff s hs f (x k)
    rw [finiteMinSteepestSlope_eq_neg_max_norm s hs f (x k) hw₀ hmax, neg_le_neg_iff]
    exact (hC i₀ hi₀.1 (x k) (hseq.antitone_obj (Nat.zero_le k))).trans (s.le_sup' C hi₀.1)
  have hle : IsBoundedUnder (· ≤ ·) atTop (fun k ↦ finiteMinSteepestSlope s hs f (x k)) :=
    ⟨0, eventually_map.mpr
      (Eventually.of_forall fun k ↦ finiteMinSteepestSlope_nonpos s hs f (x k))⟩
  exact ⟨⟨-(s.sup' hs C), by rintro _ ⟨k, rfl⟩; exact hbb k⟩,
    ⟨0, by rintro _ ⟨k, rfl⟩; exact finiteMinSteepestSlope_nonpos s hs f (x k)⟩,
    hle.isCobounded_ge, ⟨-(s.sup' hs C), eventually_map.mpr (Eventually.of_forall hbb)⟩⟩

/-- Lower-limit convergence $\liminf_{k \to \infty} \Psi(x_k) \ge 0$ (`template.tex:840–884`). -/
theorem liminf_finiteMinSteepestSlope_ge_zero [NeZero n] (s : Finset ι) (hs : s.Nonempty)
    {f : ι → PhaseVec n → ℝ} (hf : ∀ i ∈ s, ContDiff ℝ 1 (f i)) {x : ℕ → PhaseVec n}
    (hseq : IsFiniteSteepestDescentSeq s hs f x)
    (hbdd : Bornology.IsBounded {y : PhaseVec n |
      TauCeti.finsetMinEnvelope s hs f y ≤ TauCeti.finsetMinEnvelope s hs f (x 0)}) :
    0 ≤ Filter.liminf (fun k ↦ finiteMinSteepestSlope s hs f (x k)) Filter.atTop := by
  let φ := TauCeti.finsetMinEnvelope s hs f
  let ψ : ℕ → ℝ := fun k ↦ finiteMinSteepestSlope s hs f (x k)
  obtain ⟨_, _, hcob_ge, _⟩ := bddBelow_and_bddAbove_finiteMinSteepestSlope s hs hf hseq hbdd
  by_contra hlt; push Not at hlt
  let b : ℝ := -(Filter.liminf ψ atTop) / 2
  have hb_pos : 0 < b := by linarith [show b = -(Filter.liminf ψ atTop) / 2 from rfl]
  have hfreq : ∃ᶠ k in atTop, ψ k < -b := frequently_lt_of_liminf_lt hcob_ge
    (by linarith [show b = -(Filter.liminf ψ atTop) / 2 from rfl])
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : PhaseVec n)).mp hbdd
  let K : Set (PhaseVec n) := Metric.closedBall (0 : PhaseVec n) (max R 0 + 1)
  have hunif : ∀ i : ι, ∃ δ : ℝ, 0 < δ ∧
      (i ∈ s → ∀ u ∈ K, ∀ v ∈ K, dist u v < δ → ‖∇ (f i) u - ∇ (f i) v‖ < b / 2) := fun i ↦ by
    by_cases hi : i ∈ s
    · obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.mp
        ((isCompact_closedBall (0 : PhaseVec n) (max R 0 + 1)).uniformContinuousOn_of_continuous
          (continuous_grad_of_contDiff (hf i hi)).continuousOn) (b / 2) (half_pos hb_pos)
      exact ⟨δ, hδ, fun _ ↦ hu⟩
    · exact ⟨1, zero_lt_one, fun h ↦ absurd h hi⟩
  choose δ hδ_pos hδ_unif using hunif
  let αBar : ℝ := min 1 ((s.inf' hs δ) / 2)
  have hinf_pos : 0 < s.inf' hs δ := (Finset.lt_inf'_iff hs).mpr fun i _ ↦ hδ_pos i
  have hαBar_pos : 0 < αBar := lt_min zero_lt_one (half_pos hinf_pos)
  have hstep_dec : ∀ k : ℕ, ψ k < -b → φ (x (k + 1)) ≤ φ (x k) - αBar * b / 2 := fun k hk_lt ↦ by
    rcases hseq k with ⟨hk0, _⟩ | ⟨_, αk, gk, _, hgk_norm, hgk_dir, _, hgk_min⟩
    · exact absurd hk0 (hk_lt.trans (neg_lt_zero.mpr hb_pos)).ne
    rw [rightDirDeriv_finsetMinEnvelope s hs
      (fun i hi ↦ (hf i hi).differentiable one_ne_zero (x k)) gk] at hgk_dir
    obtain ⟨⟨⟨iBar, hiBar, hiBar_eq⟩, _⟩, _⟩ :=
      isLeast_activeMinSet_and_convexHull_inner s hs f (fun i ↦ ∇ (f i) (x k)) (x k) gk
    dsimp only at hiBar_eq
    have hinner_le : ⟪∇ (f iBar) (x k), gk⟫ ≤ -b := by change sInf _ = ψ k at hgk_dir; linarith
    have hγ_deriv : ∀ t : ℝ, HasDerivAt (fun τ : ℝ ↦ f iBar (x k + τ • gk))
        ⟪∇ (f iBar) (x k + t • gk), gk⟫ t := fun t ↦ by
      have hline : HasDerivAt (fun τ : ℝ ↦ x k + τ • gk) gk t := by
        simpa using ((hasDerivAt_id t).smul_const gk).const_add (x k)
      have hfd : HasFDerivAt (f iBar) (InnerProductSpace.toDual ℝ (PhaseVec n)
          (∇ (f iBar) (x k + t • gk))) (x k + t • gk) := by
        rw [toDual_gradient]
        exact ((hf iBar hiBar.1).differentiable one_ne_zero (x k + t • gk)).hasFDerivAt
      exact hfd.comp_hasDerivAt t hline
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun τ : ℝ ↦ f iBar (x k + τ • gk))
      (fun τ : ℝ ↦ ⟪∇ (f iBar) (x k + τ • gk), gk⟫) hαBar_pos
      (fun t _ ↦ (hγ_deriv t).continuousAt.continuousWithinAt) (fun t _ ↦ hγ_deriv t)
    simp only [zero_smul, add_zero, sub_zero] at hslope
    have hball_K : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → x k + t • gk ∈ K := fun t ht0 ht1 ↦ by
      have hm := (Metric.mem_closedBall.mp (hR (hseq.antitone_obj (Nat.zero_le k)))).trans
        (le_max_left R 0)
      rw [dist_zero_right] at hm; rw [Metric.mem_closedBall, dist_zero_right]
      have ht_le : ‖t • gk‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0, hgk_norm, mul_one]; exact ht1
      exact (norm_add_le (x k) (t • gk)).trans (by linarith)
    have hdist : dist (x k + ξ • gk) (x k) < δ iBar := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hξ.1,
        hgk_norm, mul_one]
      exact hξ.2.trans ((min_le_right 1 _).trans_lt
        ((half_lt_self hinf_pos).trans_le (s.inf'_le δ hiBar.1)))
    have hgrad_diff := hδ_unif iBar hiBar.1 (x k + ξ • gk)
      (hball_K ξ hξ.1.le (hξ.2.le.trans (min_le_left _ _))) (x k)
      (by simpa using hball_K 0 le_rfl zero_le_one) hdist
    have hcs := real_inner_le_norm (∇ (f iBar) (x k + ξ • gk) - ∇ (f iBar) (x k)) gk
    rw [inner_sub_left, hgk_norm, mul_one] at hcs
    have hmul := (div_lt_iff₀ hαBar_pos).mp
      (hslope ▸ (show ⟪∇ (f iBar) (x k + ξ • gk), gk⟫ < -(b / 2) by linarith))
    have hbr := TauCeti.finsetMinEnvelope_le s hs f (x k + αBar • gk) hiBar.1
    exact (hgk_min αBar hαBar_pos.le).trans (hbr.trans (by linarith [hiBar.2]))
  have hφ_cont := TauCeti.continuous_finsetMinEnvelope hs fun i hi ↦ (hf i hi).continuous
  obtain ⟨yMin, _, hyMin⟩ := (Metric.isCompact_of_isClosed_isBounded
    (isClosed_Iic.preimage hφ_cont) hbdd).exists_isMinOn
    ⟨x 0, show φ (x 0) ≤ φ (x 0) from le_rfl⟩ hφ_cont.continuousOn
  have hφ_bdd : BddBelow (Set.range fun k ↦ φ (x k)) :=
    ⟨φ yMin, by rintro _ ⟨k, rfl⟩; exact hyMin (hseq.antitone_obj (Nat.zero_le k))⟩
  set φStar : ℝ := ⨅ k, φ (x k)
  have hev_close : ∀ᶠ k in atTop, φ (x k) < φStar + αBar * b / 2 :=
    (tendsto_atTop_ciInf hseq.antitone_obj hφ_bdd).eventually
      (gt_mem_nhds (by linarith [mul_pos hαBar_pos hb_pos]))
  obtain ⟨kBar, hkBar_lt, hkBar_close⟩ := (hfreq.and_eventually hev_close).exists
  linarith [hstep_dec kBar hkBar_lt, ciInf_le hφ_bdd (kBar + 1)]

/-- Full-limit stationarity $\lim_{k \to \infty} \Psi(x_k) = 0$ (`template.tex:1007–1009`). -/
theorem tendsto_finiteMinSteepestSlope_zero [NeZero n] (s : Finset ι) (hs : s.Nonempty)
    {f : ι → PhaseVec n → ℝ} (hf : ∀ i ∈ s, ContDiff ℝ 1 (f i)) {x : ℕ → PhaseVec n}
    (hseq : IsFiniteSteepestDescentSeq s hs f x)
    (hbdd : Bornology.IsBounded {y : PhaseVec n |
      TauCeti.finsetMinEnvelope s hs f y ≤ TauCeti.finsetMinEnvelope s hs f (x 0)}) :
    Filter.Tendsto (fun k ↦ finiteMinSteepestSlope s hs f (x k)) Filter.atTop (𝓝 0) := by
  obtain ⟨_, _, _, hbdd_ge⟩ := bddBelow_and_bddAbove_finiteMinSteepestSlope s hs hf hseq hbdd
  have hliminf := liminf_finiteMinSteepestSlope_ge_zero s hs hf hseq hbdd
  refine tendsto_order.mpr ⟨fun a ha ↦ eventually_lt_of_lt_liminf (ha.trans_le hliminf) hbdd_ge, ?_⟩
  exact fun b hb ↦ Eventually.of_forall fun k ↦
    (finiteMinSteepestSlope_nonpos s hs f (x k)).trans_lt hb

/-- Specialization of $\Psi(x_k) \to 0$ (`template.tex:1007–1009`) to `Fin M` (`[NeZero M]`). -/
theorem tendsto_finMinSteepestSlope_zero {M : ℕ} [NeZero M] [NeZero n]
    {f : Fin M → PhaseVec n → ℝ} (hf : ∀ i : Fin M, ContDiff ℝ 1 (f i)) {x : ℕ → PhaseVec n}
    (hseq : IsFiniteSteepestDescentSeq Finset.univ Finset.univ_nonempty f x)
    (hbdd : Bornology.IsBounded {y : PhaseVec n |
      TauCeti.finsetMinEnvelope Finset.univ Finset.univ_nonempty f y ≤
        TauCeti.finsetMinEnvelope Finset.univ Finset.univ_nonempty f (x 0)}) :
    Filter.Tendsto (fun k ↦ finiteMinSteepestSlope Finset.univ Finset.univ_nonempty f (x k))
      Filter.atTop (𝓝 0) :=
  tendsto_finiteMinSteepestSlope_zero Finset.univ Finset.univ_nonempty (fun i _ ↦ hf i) hseq hbdd

/-- Joint non-trivial non-vacuity witness for `IsFiniteSteepestDescentSeq` and
`tendsto_finiteMinSteepestSlope_zero` (`template.tex:832–884, 1007–1009`): for $n = 1$, $M = 2$,
$f_0(x) = x^2 - 2x + 1 = (x - 1)^2$, $f_1(x) = x^2 + 2x + 1 = (x + 1)^2$, starting at the
nonsmooth active kink $x_0 = 0$ (where $R(0) = \{0, 1\}$, $\Psi(0) = -2 < 0$, and steepest
descent takes $\alpha_0 = 1$ along $g_0 = 1$ to $x_1 = 1$, then stays stationary at $1$). -/
theorem finiteMinSteepestDescent_nonvacuous :
    let f : Fin 2 → PhaseVec 1 → ℝ := fun i x ↦
      if i = 0 then (x 0 - 1) ^ 2 else (x 0 + 1) ^ 2
    let xSeq : ℕ → PhaseVec 1 := fun k ↦ if k = 0 then 0 else WithLp.toLp 2 ![1]
    (∀ i : Fin 2, ContDiff ℝ 1 (f i)) ∧
      Bornology.IsBounded {y : PhaseVec 1 |
        TauCeti.finsetMinEnvelope Finset.univ Finset.univ_nonempty f y ≤
          TauCeti.finsetMinEnvelope Finset.univ Finset.univ_nonempty f (xSeq 0)} ∧
      finiteMinSteepestSlope Finset.univ Finset.univ_nonempty f (xSeq 0) = -2 ∧
      IsFiniteSteepestDescentSeq Finset.univ Finset.univ_nonempty f xSeq ∧
      Filter.Tendsto (fun k ↦ finiteMinSteepestSlope Finset.univ Finset.univ_nonempty f (xSeq k))
        Filter.atTop (𝓝 0) := by
  intro f xSeq
  let x₁ : PhaseVec 1 := WithLp.toLp 2 ![1]
  have hx1_0 : x₁ 0 = 1 := rfl
  have hf_cd : ∀ i : Fin 2, ContDiff ℝ 1 (f i) := fun i ↦ by
    have hp : ContDiff ℝ 1 (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) : PhaseVec 1 →L[ℝ] ℝ) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) : PhaseVec 1 →L[ℝ] ℝ).contDiff
    fin_cases i
    · exact (hp.sub contDiff_const).pow 2
    · exact (hp.add contDiff_const).pow 2
  have hphi_eq : ∀ y : PhaseVec 1,
      TauCeti.finsetMinEnvelope Finset.univ Finset.univ_nonempty f y =
        min ((y 0 - 1) ^ 2) ((y 0 + 1) ^ 2) := fun y ↦ by
    refine le_antisymm ?_ ?_
    · exact le_min (TauCeti.finsetMinEnvelope_le _ _ f y (Finset.mem_univ 0))
        (TauCeti.finsetMinEnvelope_le _ _ f y (Finset.mem_univ 1))
    · obtain ⟨i, _, hi⟩ := TauCeti.exists_mem_eq_finsetMinEnvelope Finset.univ
        Finset.univ_nonempty f y
      rw [← hi]; fin_cases i <;> [exact min_le_left _ _; exact min_le_right _ _]
  have hgrad0 : ∀ y : PhaseVec 1,
      ∇ (f 0) y = WithLp.toLp 2 ![2 * (y 0 - 1)] := fun y ↦ by
    have hfd : HasFDerivAt (f 0)
        ((2 * (y 0 - 1)) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) : PhaseVec 1 →L[ℝ] ℝ)) y := by
      have h0 : f 0 = fun u : PhaseVec 1 ↦ (u 0 - 1) ^ 2 := rfl
      rw [h0]
      refine (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) :
        PhaseVec 1 →L[ℝ] ℝ).hasFDerivAt.sub_const 1).pow 2).congr_fderiv ?_
      ext v; simp [smul_apply]
    apply (InnerProductSpace.toDual ℝ (PhaseVec 1)).injective; ext v
    rw [toDual_gradient, hfd.fderiv, InnerProductSpace.toDual_apply_apply]
    simp only [smul_apply, smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_one]
    change (2 * (y 0 - 1)) * v 0 = v 0 * (WithLp.toLp 2 ![2 * (y 0 - 1)] : PhaseVec 1) 0
    simp [mul_comm]
  have hgrad1 : ∀ y : PhaseVec 1,
      ∇ (f 1) y = WithLp.toLp 2 ![2 * (y 0 + 1)] := fun y ↦ by
    have hfd : HasFDerivAt (f 1)
        ((2 * (y 0 + 1)) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) : PhaseVec 1 →L[ℝ] ℝ)) y := by
      have h1 : f 1 = fun u : PhaseVec 1 ↦ (u 0 + 1) ^ 2 := rfl
      rw [h1]
      refine (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) :
        PhaseVec 1 →L[ℝ] ℝ).hasFDerivAt.add_const 1).pow 2).congr_fderiv ?_
      ext v
      simp only [Fin.isValue, PiLp.proj_apply, Nat.add_one_sub_one, pow_one, smul_add,
        nsmul_eq_mul, Nat.cast_ofNat, mul_one, smul_apply, smul_eq_mul]
      ring
    apply (InnerProductSpace.toDual ℝ (PhaseVec 1)).injective; ext v
    rw [toDual_gradient, hfd.fderiv, InnerProductSpace.toDual_apply_apply]
    simp only [smul_apply, smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_one]
    change (2 * (y 0 + 1)) * v 0 = v 0 * (WithLp.toLp 2 ![2 * (y 0 + 1)] : PhaseVec 1) 0
    simp [mul_comm]
  have hx1_norm : ‖x₁‖ = 1 := by
    have hsq : ‖x₁‖ ^ 2 = 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, hx1_0]; norm_num
    nlinarith [norm_nonneg x₁]
  have hx1_sph : x₁ ∈ Metric.sphere (0 : PhaseVec 1) 1 := by
    simpa [Metric.mem_sphere, dist_zero_right] using hx1_norm
  have hbdd : Bornology.IsBounded {y : PhaseVec 1 |
      TauCeti.finsetMinEnvelope Finset.univ Finset.univ_nonempty f y ≤
        TauCeti.finsetMinEnvelope Finset.univ Finset.univ_nonempty f (xSeq 0)} := by
    refine (Metric.isBounded_iff_subset_closedBall (0 : PhaseVec 1)).mpr ⟨2, fun y hy ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    rw [Set.mem_ofPred_eq, hphi_eq y, hphi_eq (xSeq 0)] at hy
    have h0 : xSeq 0 0 = 0 := by simp [xSeq]
    rw [h0] at hy; norm_num at hy
    have hy_abs : |y 0| ≤ 2 := by
      rcases hy with h | h
      · have h1 : |y 0 - 1| ≤ 1 := h
        rw [abs_le] at h1 ⊢; constructor <;> linarith
      · have h1 : |y 0 + 1| ≤ 1 := h
        rw [abs_le] at h1 ⊢; constructor <;> linarith
    have hyn : ‖y‖ = |y 0| := by
      have hn : ‖y‖ ^ 2 = |y 0| ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs]
      nlinarith [norm_nonneg y, abs_nonneg (y 0)]
    linarith
  have hR0 : TauCeti.activeMinSet Finset.univ Finset.univ_nonempty f 0 = {0, 1} := by
    ext i; fin_cases i <;> simp [hphi_eq, f]
  have hinner0 : ∀ g : PhaseVec 1, ⟪∇ (f 0) 0, g⟫ = -2 * g 0 := fun g ↦ by
    rw [hgrad0 0, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one]
    simp only [star_trivial]
    change g 0 * (WithLp.toLp 2 ![2 * ((0 : PhaseVec 1) 0 - 1)] : PhaseVec 1) 0 = -2 * g 0
    simp; ring
  have hinner1 : ∀ g : PhaseVec 1, ⟪∇ (f 1) 0, g⟫ = 2 * g 0 := fun g ↦ by
    rw [hgrad1 0, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one]
    simp only [star_trivial]
    change g 0 * (WithLp.toLp 2 ![2 * ((0 : PhaseVec 1) 0 + 1)] : PhaseVec 1) 0 = 2 * g 0
    simp; ring
  have hdir_img : ∀ g : PhaseVec 1,
      (fun i ↦ ⟪∇ (f i) 0, g⟫) '' TauCeti.activeMinSet Finset.univ Finset.univ_nonempty f 0 =
        {-2 * g 0, 2 * g 0} := fun g ↦ by
    rw [hR0]; ext v
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl | rfl, rfl⟩
      · exact Or.inl (hinner0 g)
      · exact Or.inr (hinner1 g)
    · rintro (rfl | rfl)
      · exact ⟨0, Or.inl rfl, hinner0 g⟩
      · exact ⟨1, Or.inr rfl, hinner1 g⟩
  have hslope0 : finiteMinSteepestSlope Finset.univ Finset.univ_nonempty f 0 = -2 := by
    let dirMin : PhaseVec 1 → ℝ := fun g ↦ sInf ((fun i ↦ ⟪∇ (f i) 0, g⟫) ''
      TauCeti.activeMinSet Finset.univ Finset.univ_nonempty f 0)
    have hdir_eq : ∀ g : PhaseVec 1, dirMin g = -2 * |g 0| := fun g ↦ by
      rw [show dirMin g = sInf ((fun i ↦ ⟪∇ (f i) 0, g⟫) ''
          TauCeti.activeMinSet Finset.univ Finset.univ_nonempty f 0) from rfl, hdir_img g]
      have hne : ({-2 * g 0, 2 * g 0} : Set ℝ).Nonempty := ⟨-2 * g 0, by simp⟩
      have hbb : BddBelow ({-2 * g 0, 2 * g 0} : Set ℝ) :=
        (Set.Finite.bddBelow (by simp))
      refine le_antisymm ?_ ?_
      · rcases le_total 0 (g 0) with hg | hg
        · rw [abs_of_nonneg hg]; exact csInf_le hbb (by simp)
        · rw [abs_of_nonpos hg]
          exact (csInf_le hbb (by right; rfl)).trans_eq (by ring)
      · refine le_csInf hne ?_
        rintro y (rfl | rfl) <;> [nlinarith [le_abs_self (g 0)]; nlinarith [neg_le_abs (g 0)]]
    have hsph : ∀ g ∈ Metric.sphere (0 : PhaseVec 1) 1, dirMin g = -2 := fun g hg ↦ by
      have hg1 : ‖g‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hg
      have hga : |g 0| = 1 := by
        have hn : ‖g‖ ^ 2 = |g 0| ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs]
        nlinarith [abs_nonneg (g 0)]
      rw [hdir_eq g, hga, mul_one]
    rw [finiteMinSteepestSlope_def]
    refine le_antisymm ?_ ?_
    · exact csInf_le ⟨-2, by rintro _ ⟨g, hg, rfl⟩; exact (hsph g hg).ge⟩
        ⟨x₁, hx1_sph, hsph x₁ hx1_sph⟩
    · refine le_csInf ⟨-2, x₁, hx1_sph, hsph x₁ hx1_sph⟩ ?_
      rintro _ ⟨g, hg, rfl⟩; exact (hsph g hg).ge
  have hslope1 : finiteMinSteepestSlope Finset.univ Finset.univ_nonempty f x₁ = 0 := by
    apply finiteMinSteepestSlope_eq_zero_of_isMinOn_univ Finset.univ Finset.univ_nonempty
      (fun i _ ↦ (hf_cd i).differentiable one_ne_zero x₁)
    intro y _; change min ((x₁ 0 - 1) ^ 2) ((x₁ 0 + 1) ^ 2) ≤
      TauCeti.finsetMinEnvelope Finset.univ Finset.univ_nonempty f y
    rw [hphi_eq y, hx1_0]; norm_num; exact ⟨sq_nonneg _, sq_nonneg _⟩
  have hseq : IsFiniteSteepestDescentSeq Finset.univ Finset.univ_nonempty f xSeq := fun k ↦ by
    cases k with
    | zero =>
      refine Or.inr ⟨by simpa [xSeq] using hslope0.trans_lt (by norm_num),
        1, x₁, zero_le_one, hx1_norm, ?_, ?_, fun α _ ↦ ?_⟩
      · rw [rightDirDeriv_finsetMinEnvelope Finset.univ Finset.univ_nonempty
          (fun i _ ↦ (hf_cd i).differentiable one_ne_zero (xSeq 0)) x₁]
        rw [show xSeq 0 = 0 from rfl, hdir_img x₁, hx1_0, hslope0]
        exact IsLeast.csInf_eq ⟨by simp, by rintro y (rfl | rfl) <;> norm_num⟩
      · ext i; fin_cases i; simp [xSeq, x₁]
      · rw [show xSeq 1 = x₁ from rfl, hphi_eq x₁, hx1_0, hphi_eq (xSeq 0 + α • x₁)]
        norm_num; exact ⟨sq_nonneg _, sq_nonneg _⟩
    | succ k =>
      refine Or.inl ⟨?_, by simp [xSeq]⟩
      change finiteMinSteepestSlope Finset.univ Finset.univ_nonempty f x₁ = 0
      exact hslope1
  exact ⟨hf_cd, hbdd, by simpa [xSeq] using hslope0, hseq,
    tendsto_finMinSteepestSlope_zero hf_cd hseq hbdd⟩

end FiniteMin

/-! ### Worked 1D functional example (`template.tex:908–940`) -/

/-- Worked 1D nonsmooth functional $\int_0^1 \frac{1}{2} \min\{x(t) + 1, -x(t) + 1\}^2 \, dt$. -/
noncomputable def toyMinSqFunctional (x : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, 2⁻¹ * (min (x t + 1) (-x t + 1)) ^ 2
theorem toyMinSqFunctional_def (x : ℝ → ℝ) :
    toyMinSqFunctional x = ∫ t in (0 : ℝ)..1, 2⁻¹ * (min (x t + 1) (-x t + 1)) ^ 2 := by rfl

/-- Steepest-descent direction $G(t) = -1$ on $(-\infty, 1/2]$ and $1$ on $(1/2, \infty)$. -/
noncomputable def toyDirG (t : ℝ) : ℝ := if t ≤ (2⁻¹ : ℝ) then -1 else 1
theorem toyDirG_def (t : ℝ) : toyDirG t = if t ≤ (2⁻¹ : ℝ) then -1 else 1 := by rfl

/-- Piecewise-smooth active-branch majorant functional $\hat I(x)$ (`template.tex:923`). -/
noncomputable def toyMajorantFunctional (x : ℝ → ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..(2⁻¹ : ℝ), 2⁻¹ * (x t + 1) ^ 2) + (∫ t in (2⁻¹ : ℝ)..1, 2⁻¹ * (-x t + 1) ^ 2)
theorem toyMajorantFunctional_def (x : ℝ → ℝ) : toyMajorantFunctional x =
    (∫ t in (0 : ℝ)..(2⁻¹ : ℝ), 2⁻¹ * (x t + 1) ^ 2) +
      (∫ t in (2⁻¹ : ℝ)..1, 2⁻¹ * (-x t + 1) ^ 2) := by rfl

/-- Next iterate $x_{(2)} = G$ obtained from $x_{(1)} = 0$ at $\alpha_{(1)} = 1$. -/
noncomputable def toyNextIter : ℝ → ℝ := toyDirG
theorem toyNextIter_def : toyNextIter = toyDirG := by rfl

private lemma min_add_one_eq_one_sub_abs (y : ℝ) : min (y + 1) (-y + 1) = 1 - |y| := by
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy, min_eq_right (by linarith)]; ring
  · rw [abs_of_nonpos hy, min_eq_left (by linarith)]; ring

private lemma min_self_neg_eq_neg_abs (y : ℝ) : min y (-y) = -|y| := by
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy, min_eq_right (by linarith)]
  · rw [abs_of_nonpos hy, min_eq_left (by linarith), neg_neg]

/-- Unit $L^2[0, 1]$ normalization $\int_0^1 G(t)^2 \, dt = 1$ (`template.tex:911–920`). -/
theorem integral_toyDirG_sq : ∫ t in (0 : ℝ)..1, (toyDirG t) ^ 2 = 1 := by
  have hsq : ∀ t : ℝ, (toyDirG t) ^ 2 = 1 := fun t ↦ by simp only [toyDirG]; split_ifs <;> norm_num
  simp [hsq]

/-- `toyDirG` is piecewise continuous on $[0, 1]$ (`template.tex:914`). -/
theorem isPiecewiseContinuousOn_toyDirG : IsPiecewiseContinuousOn toyDirG 0 1 := by
  rw [isPiecewiseContinuousOn_def]
  refine ⟨(Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mpr ⟨1, ?_⟩,
    ⟨{(2⁻¹ : ℝ)}, fun t₀ ht₀ ↦ ?_⟩, fun t _ ↦ ?_, fun t _ ↦ ?_⟩
  · rintro _ ⟨t, _, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    simp only [toyDirG]; split_ifs <;> norm_num
  · rcases lt_or_gt_of_ne (by simpa using ht₀.2 : t₀ ≠ (2⁻¹ : ℝ)) with hlt | hgt
    · refine ((continuousAt_const (y := (-1 : ℝ))).congr ?_).continuousWithinAt
      filter_upwards [(isOpen_gt' (2⁻¹ : ℝ)).mem_nhds hlt] with t (ht : t < 2⁻¹)
      simp [toyDirG, ht.le]
    · refine ((continuousAt_const (y := (1 : ℝ))).congr ?_).continuousWithinAt
      filter_upwards [(isOpen_lt' (2⁻¹ : ℝ)).mem_nhds hgt] with t (ht : 2⁻¹ < t)
      simp [toyDirG, not_le.mpr ht]
  · by_cases ht : t < 2⁻¹
    · refine ⟨-1, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds ht)] with τ (hτ : τ < 2⁻¹)
      simp [toyDirG, hτ.le]
    · refine ⟨1, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with τ (hτ : t < τ)
      simp [toyDirG, not_le.mpr ((le_of_not_gt ht).trans_lt hτ)]
  · by_cases ht : t ≤ 2⁻¹
    · refine ⟨-1, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with τ (hτ : τ < t)
      simp [toyDirG, hτ.le.trans ht]
    · refine ⟨1, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (lt_of_not_ge ht))] with
        τ (hτ : 2⁻¹ < τ)
      simp [toyDirG, not_le.mpr hτ]

/-- `toyDirG` (hence `toyNextIter`) is discontinuous on $[0, 1]$ (`template.tex:914–939`). -/
theorem not_continuousOn_toyDirG : ¬ ContinuousOn toyDirG (Set.Icc 0 1) := fun hc ↦ by
  have h0 : toyDirG 0 = -1 := by simp [toyDirG]
  have h1 : toyDirG 1 = 1 := by simp [toyDirG]; norm_num
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hc
    (by rw [h0, h1]; exact ⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Icc (toyDirG 0) (toyDirG 1))
  simp only [toyDirG] at ht; split_ifs at ht <;> norm_num at ht

private lemma memLp_toy_integrable {g : ℝ → ℝ} (hg : MemLp g 2 (volume.restrict (Set.Icc 0 1))) :
    IntervalIntegrable (fun t ↦ |g t|) volume 0 1 ∧
      IntervalIntegrable (fun t ↦ (g t) ^ 2) volume 0 1 :=
  ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr (hg.integrable one_le_two).norm,
   (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hg.integrable_sq⟩

/-- Right-hand directional derivative of `toyMinSqFunctional` at $0$ along any $g \in L^2[0, 1]$
(`template.tex:912`). -/
theorem hasRightDirDerivAt_toyMinSqFunctional_zero {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Set.Icc 0 1))) :
    HasRightDirDerivAt toyMinSqFunctional 0 g
      (∫ t in (0 : ℝ)..1, min ((0 : ℝ) + 1) (-(0 : ℝ) + 1) * min (g t) (-g t)) := by
  obtain ⟨hint_abs, hint_sq⟩ := memLp_toy_integrable hg
  rw [show (fun t ↦ min ((0 : ℝ) + 1) (-(0 : ℝ) + 1) * min (g t) (-g t)) = fun t ↦ -|g t| by
    ext t; simp [min_self_neg_eq_neg_abs], intervalIntegral.integral_neg, hasRightDirDerivAt_def]
  have hzero : toyMinSqFunctional 0 = 2⁻¹ := by simp [toyMinSqFunctional]
  have hev : (fun α : ℝ ↦ α⁻¹ * (toyMinSqFunctional (0 + α • g) - toyMinSqFunctional 0)) =ᶠ[𝓝[>] 0]
      fun α : ℝ ↦ -(∫ t in (0 : ℝ)..1, |g t|) + (2⁻¹ * ∫ t in (0 : ℝ)..1, (g t) ^ 2) * α := by
    filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
    have hexp : (fun t : ℝ ↦ 2⁻¹ * (min ((0 + α • g) t + 1) (-((0 + α • g) t) + 1)) ^ 2) =
        fun t : ℝ ↦ ((2⁻¹ : ℝ) - α * |g t|) + (2⁻¹ * α ^ 2) * (g t) ^ 2 := by
      ext t; simp only [Pi.add_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul, zero_add,
        min_add_one_eq_one_sub_abs, abs_mul, abs_of_pos hα]; nlinarith [sq_abs (g t)]
    have hval : toyMinSqFunctional (0 + α • g) =
        2⁻¹ - α * (∫ t in (0 : ℝ)..1, |g t|) + (2⁻¹ * α ^ 2) * (∫ t in (0 : ℝ)..1, (g t) ^ 2) := by
      rw [toyMinSqFunctional, hexp,
        intervalIntegral.integral_add (intervalIntegrable_const.sub (hint_abs.const_mul α))
          (hint_sq.const_mul (2⁻¹ * α ^ 2)),
        intervalIntegral.integral_sub intervalIntegrable_const (hint_abs.const_mul α),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]; simp
    rw [hval, hzero]; field_simp [hα.ne']; ring
  have hmul : Tendsto (fun α : ℝ ↦ (2⁻¹ * ∫ t in (0 : ℝ)..1, (g t) ^ 2) * α) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.tendsto (0 : ℝ))).const_mul
      (2⁻¹ * ∫ t in (0 : ℝ)..1, (g t) ^ 2)
  have hlim := (tendsto_const_nhds (x := -(∫ t in (0 : ℝ)..1, |g t|))).add hmul
  rw [add_zero] at hlim; exact hlim.congr' hev.symm

/-- Directional derivative of `toyMinSqFunctional` at $0$ along `toyDirG` is $-1$
(`template.tex:921`). -/
theorem rightDirDeriv_toyMinSqFunctional_zero_toyDirG :
    HasRightDirDerivAt toyMinSqFunctional 0 toyDirG (-1) ∧
      rightDirDeriv toyMinSqFunctional 0 toyDirG = -1 := by
  have h := hasRightDirDerivAt_toyMinSqFunctional_zero isPiecewiseContinuousOn_toyDirG.memLp_two
  have hc : ∀ t ∈ uIcc (0 : ℝ) 1,
      min ((0 : ℝ) + 1) (-(0 : ℝ) + 1) * min (toyDirG t) (-toyDirG t) = -1 := fun t _ ↦ by
    simp only [zero_add, neg_zero, min_self, one_mul, toyDirG]; split_ifs <;> norm_num
  have hval : (∫ t in (0 : ℝ)..1, min ((0 : ℝ) + 1) (-(0 : ℝ) + 1) * min (toyDirG t) (-toyDirG t)) =
      -1 := by rw [intervalIntegral.integral_congr hc]; norm_num
  exact ⟨hval ▸ h, (hval ▸ h).rightDirDeriv_eq⟩

/-- Optimality $\Psi(0) = -1$: `toyDirG` minimizes the directional derivative at $0$ over all
$g \in L^2[0, 1]$ with $\int_0^1 g(t)^2 \, dt = 1$ (`template.tex:911–921`). -/
theorem toyDirG_minimizes_rightDirDeriv_at_zero {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Set.Icc 0 1))) (hnorm : ∫ t in (0 : ℝ)..1, (g t) ^ 2 = 1) :
    rightDirDeriv toyMinSqFunctional 0 toyDirG ≤ rightDirDeriv toyMinSqFunctional 0 g := by
  obtain ⟨hint_abs, hint_sq⟩ := memLp_toy_integrable hg
  rw [rightDirDeriv_toyMinSqFunctional_zero_toyDirG.2,
    (hasRightDirDerivAt_toyMinSqFunctional_zero hg).rightDirDeriv_eq,
    show (fun t ↦ min ((0 : ℝ) + 1) (-(0 : ℝ) + 1) * min (g t) (-g t)) = fun t ↦ -|g t| by
      ext t; simp [min_self_neg_eq_neg_abs], intervalIntegral.integral_neg, neg_le_neg_iff]
  have hmono : (∫ t in (0 : ℝ)..1, |g t|) ≤ ∫ t in (0 : ℝ)..1, (2⁻¹ * (g t) ^ 2 + (2⁻¹ : ℝ)) :=
    intervalIntegral.integral_mono_on zero_le_one hint_abs
      ((hint_sq.const_mul 2⁻¹).add intervalIntegrable_const) fun t _ ↦ by
        nlinarith [sq_nonneg (|g t| - 1), sq_abs (g t)]
  rw [intervalIntegral.integral_add (hint_sq.const_mul 2⁻¹) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, hnorm] at hmono
  norm_num at hmono; exact hmono

/-- Values $\hat I(0) = I(0) = 1/2$ (`template.tex:923–925`). -/
theorem toyMajorantFunctional_zero_and_toyMinSqFunctional_zero :
    toyMajorantFunctional 0 = 2⁻¹ ∧ toyMinSqFunctional 0 = 2⁻¹ ∧
      toyMajorantFunctional 0 = toyMinSqFunctional 0 :=
  ⟨by simp [toyMajorantFunctional]; norm_num, by simp [toyMinSqFunctional],
    by simp [toyMajorantFunctional, toyMinSqFunctional]; norm_num⟩

private lemma intervalIntegrable_comp_piecewise {x : ℝ → ℝ} (hx : IsPiecewiseContinuousOn x 0 1)
    (φ : ℝ → ℝ) (hφ : Continuous φ) (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    IntervalIntegrable (fun t ↦ φ (x t)) volume a b :=
  ((hx.comp_continuous hφ).intervalIntegrable zero_le_one).mono_set
    (by rw [uIcc_of_le zero_le_one, uIcc_of_le hab]; exact Icc_subset_Icc ha hb)

/-- Majorization $I(x) \le \hat I(x)$ for every $x \in P[0, 1]$ (`template.tex:904, 923`). -/
theorem toyMinSqFunctional_le_toyMajorantFunctional {x : ℝ → ℝ}
    (hx : IsPiecewiseContinuousOn x 0 1) :
    toyMinSqFunctional x ≤ toyMajorantFunctional x := by
  have hiMin₁ := intervalIntegrable_comp_piecewise hx
    (fun y ↦ 2⁻¹ * (min (y + 1) (-y + 1)) ^ 2) (by fun_prop) 0 2⁻¹ le_rfl
    (by norm_num) (by norm_num)
  have hiMin₂ := intervalIntegrable_comp_piecewise hx
    (fun y ↦ 2⁻¹ * (min (y + 1) (-y + 1)) ^ 2) (by fun_prop) 2⁻¹ 1
    (by norm_num) (by norm_num) le_rfl
  have hi₁ := intervalIntegrable_comp_piecewise hx
    (fun y ↦ 2⁻¹ * (y + 1) ^ 2) (by fun_prop) 0 2⁻¹ le_rfl (by norm_num) (by norm_num)
  have hi₂ := intervalIntegrable_comp_piecewise hx
    (fun y ↦ 2⁻¹ * (-y + 1) ^ 2) (by fun_prop) 2⁻¹ 1 (by norm_num) (by norm_num) le_rfl
  rw [toyMinSqFunctional, ← intervalIntegral.integral_add_adjacent_intervals hiMin₁ hiMin₂,
    toyMajorantFunctional]
  refine add_le_add (intervalIntegral.integral_mono_on (by norm_num) hiMin₁ hi₁ fun t _ ↦ ?_)
    (intervalIntegral.integral_mono_on (by norm_num) hiMin₂ hi₂ fun t _ ↦ ?_)
  · rw [min_add_one_eq_one_sub_abs]; nlinarith [sq_abs (x t), neg_abs_le (x t)]
  · rw [min_add_one_eq_one_sub_abs]; nlinarith [sq_abs (x t), le_abs_self (x t)]

/-- Quadratic expansion $\hat I(0 + \alpha G) = \frac{1}{2} - \alpha + \frac{1}{2}\alpha^2$
(`template.tex:925`). -/
theorem toyMajorantFunctional_line_toyDirG (α : ℝ) :
    toyMajorantFunctional (fun t ↦ 0 + α * toyDirG t) = 2⁻¹ - α + 2⁻¹ * α ^ 2 := by
  rw [toyMajorantFunctional]
  have h1 :
      (∫ t in (0 : ℝ)..(2⁻¹ : ℝ), 2⁻¹ * ((0 + α * toyDirG t) + 1) ^ 2) = 4⁻¹ * (1 - α) ^ 2 := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2⁻¹),
      setIntegral_congr_fun measurableSet_Ioc (g := fun _ ↦ 2⁻¹ * (1 - α) ^ 2)
        (fun t ht ↦ by simp only [toyDirG, ht.2, ↓reduceIte]; ring),
      MeasureTheory.setIntegral_const]; simp; norm_num; ring
  have h2 : (∫ t in (2⁻¹ : ℝ)..1, 2⁻¹ * (-(0 + α * toyDirG t) + 1) ^ 2) = 4⁻¹ * (1 - α) ^ 2 := by
    rw [intervalIntegral.integral_of_le (by norm_num : (2⁻¹ : ℝ) ≤ 1),
      setIntegral_congr_fun measurableSet_Ioc (g := fun _ ↦ 2⁻¹ * (1 - α) ^ 2)
        (fun t ht ↦ by simp only [toyDirG, not_le.mpr ht.1, ↓reduceIte]; ring),
      MeasureTheory.setIntegral_const]; simp; norm_num; ring
  rw [h1, h2]; ring

/-- Global nonnegativity $0 \le I(x)$ and global minimum $I(x_{(2)}) = 0$ achieved at
$\alpha_{(1)} = 1$ (`template.tex:909, 932–940`). -/
theorem toyMinSqFunctional_toyNextIter_globalMin :
    (∀ x : ℝ → ℝ, 0 ≤ toyMinSqFunctional x) ∧
      toyMinSqFunctional toyNextIter = 0 ∧ IsMinOn toyMinSqFunctional Set.univ toyNextIter := by
  have hnn : ∀ x : ℝ → ℝ, 0 ≤ toyMinSqFunctional x := fun x ↦
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ by positivity
  have h0 : toyMinSqFunctional toyNextIter = 0 := by
    have hz : (fun t : ℝ ↦ 2⁻¹ * (min (toyNextIter t + 1) (-toyNextIter t + 1)) ^ 2) =
        fun _ ↦ (0 : ℝ) := by ext t; simp only [toyNextIter, toyDirG]; split_ifs <;> norm_num
    simp [toyMinSqFunctional, hz]
  exact ⟨hnn, h0, fun x _ ↦ by simpa [h0] using hnn x⟩

end Papers.arxiv_2305_01781

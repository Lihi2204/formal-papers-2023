module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: François Lamothe, Alain Haït, Emmanuel
   Rachelson, Claudio Contardo, Bernard Gendron, "On the integration of Dantzig-Wolfe and
   Fenchel decompositions via directional normalizations", arXiv:2303.15573,
   https://arxiv.org/abs/2303.15573. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_15573.Defs
public import PaperLib.Analysis.Convex.NormSubgradientAngle
public import PaperLib.Optimization.IntegerProgramming.PolyhedronFacetCount
public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import TauCeti.LinearAlgebra.AffineSpace.Codimension

/-!
# Iterative Resolution of the Directionally Normalized Fenchel Subproblem

Formalizes Section 5 (Algorithm 1) and Appendix A (finite convergence under facet-generating and
norm-based secondary normalizations) of Lamothe, Haït, Rachelson, Contardo, and Gendron
(arXiv:2303.15573) under standard Lean axioms.
- **Section 5**: `segPt`, `cutProjParam`, `cutProjParam_step_bounds`, `algoParam`, `algoPt`,
  `algoParam_mem_Icc`, `algoParam_mono`, `algoPt_mem_segment`,
  `algoParam_strictMono_while_notMem`, `algo_cut_le_of_lt`, `algo_stop_optimality`,
  `dirNorm_segment_invariance`.
- **Appendix A.1**: `contactFace`, `contactFace_isFace`, `same_facet_positive_smul_of_fullDim`,
  `algo_facet_never_repeats`, `algo_terminates_facet_secondary`,
  `algo_facet_secondary_yields_dirNorm_optimal`.
- **Appendix A.2**: `seminormToLp`, `exists_boyd_lemma1_literal_counterexample`,
  `boyd_lemma1_subgradient_repaired`, `exists_boyd_lemma2_literal_ge_counterexample`,
  `boyd_lemma2_angle_repaired`, `algo_norm_step1_hits_face`, `algo_norm_step2_angle_and_progress`,
  `exists_minDist_disjoint_faces`, `algo_terminates_norm_secondary_of_bounds`,
  `algo_terminates_norm_secondary`, `algo_norm_secondary_yields_dirNorm_optimal`.
-/

public section

namespace Papers.arxiv_2303_15573

open Set Topology Optimization Optimization.IntegerProgramming Convex InnerProductGeometry
open scoped Matrix InnerProductSpace RealInnerProductSpace

/-! ### 1. Iterative directional Fenchel subproblem (Section 5, Algorithm 1) -/

section AlgorithmOne

variable {n : Type*}

/-- Affine parameterization `t ↦ (1 - t) • xCheck + t • xHat` through `xCheck` and `xHat`. -/
def segPt (xCheck xHat : n → ℝ) (t : ℝ) : n → ℝ := (1 - t) • xCheck + t • xHat
lemma segPt_def (xCheck xHat : n → ℝ) (t : ℝ) :
    segPt xCheck xHat t = (1 - t) • xCheck + t • xHat := by rfl
@[simp] lemma segPt_zero (xCheck xHat : n → ℝ) :
    segPt xCheck xHat 0 = xCheck := by simp [segPt_def]
@[simp] lemma segPt_one (xCheck xHat : n → ℝ) : segPt xCheck xHat 1 = xHat := by simp [segPt_def]

/-- Characterization of membership in `segment ℝ xCheck xHat` via `segPt`. -/
theorem segPt_mem_segment_iff {xCheck xHat y : n → ℝ} :
    y ∈ segment ℝ xCheck xHat ↔ ∃ t ∈ Icc (0 : ℝ) 1, segPt xCheck xHat t = y := by
  rw [segment_eq_image]; exact exists_congr fun _ ↦ by rw [segPt_def]

lemma segPt_sub_segPt (xCheck xHat : n → ℝ) (s t : ℝ) :
    segPt xCheck xHat s - segPt xCheck xHat t = (s - t) • (xHat - xCheck) := by
  rw [segPt_def, segPt_def]; ext i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

variable [Fintype n]

lemma dotProduct_segPt (v xCheck xHat : n → ℝ) (t : ℝ) :
    v ⬝ᵥ segPt xCheck xHat t = v ⬝ᵥ xCheck + t * ((xHat - xCheck) ⬝ᵥ v) := by
  rw [segPt_def, dotProduct_add, dotProduct_smul, dotProduct_smul, sub_dotProduct,
    dotProduct_comm xHat v, dotProduct_comm xCheck v, smul_eq_mul, smul_eq_mul]; ring

/-- Line parameter where `segPt xCheck xHat` intersects `cut.coeff ⬝ᵥ x = cut.rhs`. -/
noncomputable def cutProjParam (xCheck xHat : n → ℝ) (cut : LinearCut n) : ℝ :=
  (cut.rhs - cut.coeff ⬝ᵥ xCheck) / ((xHat - xCheck) ⬝ᵥ cut.coeff)
lemma cutProjParam_def (xCheck xHat : n → ℝ) (cut : LinearCut n) :
    cutProjParam xCheck xHat cut =
      (cut.rhs - cut.coeff ⬝ᵥ xCheck) / ((xHat - xCheck) ⬝ᵥ cut.coeff) := by rfl
@[simp] lemma cutProjParam_apply (xCheck xHat : n → ℝ) (cut : LinearCut n) :
    cutProjParam xCheck xHat cut =
      (cut.rhs - cut.coeff ⬝ᵥ xCheck) / ((xHat - xCheck) ⬝ᵥ cut.coeff) := by rfl

/-- Monotonicity, boundary-intersection, and validity bounds for one projection step. -/
theorem cutProjParam_step_bounds {Q₂ : Set (n → ℝ)} {xHat xCheck : n → ℝ}
    {cut : LinearCut n} {t : ℝ} (hxHat : xHat ∈ Q₂) (hvalid : cut.ValidFor Q₂)
    (ht : t ∈ Ico (0 : ℝ) 1) (hsep : cut.Separates (segPt xCheck xHat t)) :
    (xHat - xCheck) ⬝ᵥ cut.coeff < 0 ∧ t < cutProjParam xCheck xHat cut ∧
    cutProjParam xCheck xHat cut ≤ 1 ∧
    cut.coeff ⬝ᵥ segPt xCheck xHat (cutProjParam xCheck xHat cut) = cut.rhs ∧
    ∀ u, cutProjParam xCheck xHat cut ≤ u → cut.coeff ⬝ᵥ segPt xCheck xHat u ≤ cut.rhs := by
  have h1 := LinearCut.validFor_iff.mp hvalid _ hxHat; have h2 := LinearCut.separates_iff.mp hsep
  have hdt : cut.coeff ⬝ᵥ segPt xCheck xHat t - cut.coeff ⬝ᵥ xHat =
      -(1 - t) * ((xHat - xCheck) ⬝ᵥ cut.coeff) := by
    rw [dotProduct_segPt, sub_dotProduct, dotProduct_comm xHat, dotProduct_comm xCheck]; ring
  have hneg : (xHat - xCheck) ⬝ᵥ cut.coeff < 0 := by nlinarith [sub_pos.mpr ht.2]
  have hs : cut.coeff ⬝ᵥ segPt xCheck xHat (cutProjParam xCheck xHat cut) = cut.rhs := by
    rw [dotProduct_segPt, cutProjParam_apply, div_mul_cancel₀ _ hneg.ne]; ring
  have hds (u : ℝ) : cut.coeff ⬝ᵥ segPt xCheck xHat u - cut.rhs =
      (u - cutProjParam xCheck xHat cut) * ((xHat - xCheck) ⬝ᵥ cut.coeff) := by
    rw [← hs, dotProduct_segPt, dotProduct_segPt]; ring
  exact ⟨hneg, by nlinarith [hds t], by have h := hds 1; rw [segPt_one] at h; nlinarith, hs,
    fun u hu ↦ by nlinarith [hds u]⟩

private lemma smul_dirNorm_feasible {Q₂ : Set (n → ℝ)} {xHat x₀ : n → ℝ} {c : LinearCut n}
    (hv : c.ValidFor Q₂) (hpos : 0 < |(xHat - x₀) ⬝ᵥ c.coeff|) :
    let β := |(xHat - x₀) ⬝ᵥ c.coeff|
    IsDirNormCutFeasible Q₂ xHat x₀ ⟨β⁻¹ • c.coeff, β⁻¹ * c.rhs⟩ :=
  isDirNormCutFeasible_iff.mpr ⟨isSepCutFeasible_iff.mp (smul_mem_isSepCutFeasible
    (inv_nonneg.mpr hpos.le) (isSepCutFeasible_iff.mpr (LinearCut.validFor_iff.mp hv))), by
    rw [dotProduct_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hpos),
      inv_mul_cancel₀ hpos.ne']⟩

section AlgoDefs
variable (Q₂ : Set (n → ℝ)) (xHat xCheck : n → ℝ) (sep : (x : n → ℝ) → x ∉ Q₂ → LinearCut n)

/-- Recursive segment-parameter sequence generated by the iterative directional subproblem. -/
noncomputable def algoParam : ℕ → ℝ
  | 0 => 0
  | i + 1 => by
      classical
      let t := algoParam i
      exact if h : segPt xCheck xHat t ∉ Q₂ then
        cutProjParam xCheck xHat (sep (segPt xCheck xHat t) h) else t
@[simp] lemma algoParam_zero : algoParam Q₂ xHat xCheck sep 0 = 0 := by rfl

/-- Iterates of the iterative directional subproblem along the segment from `xCheck` to `xHat`. -/
noncomputable def algoPt (i : ℕ) : n → ℝ := segPt xCheck xHat (algoParam Q₂ xHat xCheck sep i)
lemma algoPt_def (i : ℕ) :
    algoPt Q₂ xHat xCheck sep i = segPt xCheck xHat (algoParam Q₂ xHat xCheck sep i) := by rfl
@[simp] lemma algoPt_apply (i : ℕ) :
    algoPt Q₂ xHat xCheck sep i = segPt xCheck xHat (algoParam Q₂ xHat xCheck sep i) := by rfl
lemma algoPt_zero : algoPt Q₂ xHat xCheck sep 0 = xCheck := by simp
end AlgoDefs

section AlgoProps
variable {Q₂ : Set (n → ℝ)} {xHat xCheck : n → ℝ} {sep : (x : n → ℝ) → x ∉ Q₂ → LinearCut n}

lemma algoParam_succ_of_notMem {i : ℕ} (h : algoPt Q₂ xHat xCheck sep i ∉ Q₂) :
    algoParam Q₂ xHat xCheck sep (i + 1) =
      cutProjParam xCheck xHat (sep (algoPt Q₂ xHat xCheck sep i) h) := by
  simp only [algoParam]
  split_ifs with h'
  · exact absurd h' h
  · rfl

lemma algoParam_succ_of_mem {i : ℕ} (h : algoPt Q₂ xHat xCheck sep i ∈ Q₂) :
    algoParam Q₂ xHat xCheck sep (i + 1) = algoParam Q₂ xHat xCheck sep i := by
  simp only [algoParam]
  split_ifs with h'
  · rfl
  · exact absurd h h'

variable (hxHat : xHat ∈ Q₂)
  (hsep : ∀ x (hx : x ∉ Q₂), (sep x hx).ValidFor Q₂ ∧ (sep x hx).Separates x)
include hxHat hsep

/-- Every iterate parameter `algoParam i` lies in `[0, 1]`. -/
theorem algoParam_mem_Icc (xCheck : n → ℝ) (i : ℕ) :
    algoParam Q₂ xHat xCheck sep i ∈ Icc (0 : ℝ) 1 := by
  induction i with
  | zero => simp
  | succ k ih =>
    by_cases hk : algoPt Q₂ xHat xCheck sep k ∉ Q₂
    · rw [algoParam_succ_of_notMem hk]
      have hb := cutProjParam_step_bounds hxHat (hsep _ hk).1 ⟨ih.1, lt_of_le_of_ne ih.2 fun h ↦
        hk (by rw [algoPt_apply, h, segPt_one]; exact hxHat)⟩ (hsep _ hk).2
      exact ⟨ih.1.trans hb.2.1.le, hb.2.2.1⟩
    · rw [not_not] at hk; rwa [algoParam_succ_of_mem hk]

private lemma algo_step_bounds_at {i : ℕ} (hi : algoPt Q₂ xHat xCheck sep i ∉ Q₂) :
    let cut := sep (algoPt Q₂ xHat xCheck sep i) hi
    (xHat - xCheck) ⬝ᵥ cut.coeff < 0 ∧
    algoParam Q₂ xHat xCheck sep i < cutProjParam xCheck xHat cut ∧
    cutProjParam xCheck xHat cut ≤ 1 ∧
    cut.coeff ⬝ᵥ segPt xCheck xHat (cutProjParam xCheck xHat cut) = cut.rhs ∧
    ∀ u, cutProjParam xCheck xHat cut ≤ u → cut.coeff ⬝ᵥ segPt xCheck xHat u ≤ cut.rhs := by
  have hIcc := algoParam_mem_Icc hxHat hsep xCheck i
  exact cutProjParam_step_bounds hxHat (hsep _ hi).1 ⟨hIcc.1, lt_of_le_of_ne hIcc.2 fun h ↦
    hi (by rw [algoPt_apply, h, segPt_one]; exact hxHat)⟩ (hsep _ hi).2

/-- The parameter sequence `algoParam` is nondecreasing. -/
theorem algoParam_mono (xCheck : n → ℝ) : Monotone (algoParam Q₂ xHat xCheck sep) :=
  monotone_nat_of_le_succ fun i ↦ by
    by_cases hi : algoPt Q₂ xHat xCheck sep i ∉ Q₂
    · rw [algoParam_succ_of_notMem hi]; exact (algo_step_bounds_at hxHat hsep hi).2.1.le
    · rw [not_not] at hi; rw [algoParam_succ_of_mem hi]

/-- Every iterate `algoPt i` lies on `segment ℝ xCheck xHat`. -/
theorem algoPt_mem_segment (xCheck : n → ℝ) (i : ℕ) :
    algoPt Q₂ xHat xCheck sep i ∈ segment ℝ xCheck xHat :=
  segPt_mem_segment_iff.mpr ⟨_, algoParam_mem_Icc hxHat hsep xCheck i, rfl⟩

/-- While `algoPt i ∉ Q₂`, the parameter increases strictly at step `i + 1`. -/
theorem algoParam_strictMono_while_notMem {i : ℕ} (hi : algoPt Q₂ xHat xCheck sep i ∉ Q₂) :
    algoParam Q₂ xHat xCheck sep i < algoParam Q₂ xHat xCheck sep (i + 1) := by
  rw [algoParam_succ_of_notMem hi]; exact (algo_step_bounds_at hxHat hsep hi).2.1

/-- Once a cut is generated at step `i`, every later iterate `algoPt j` (`i < j`) satisfies it. -/
theorem algo_cut_le_of_lt {i j : ℕ} (hij : i < j) (hi : algoPt Q₂ xHat xCheck sep i ∉ Q₂) :
    (sep (algoPt Q₂ xHat xCheck sep i) hi).coeff ⬝ᵥ algoPt Q₂ xHat xCheck sep j ≤
      (sep (algoPt Q₂ xHat xCheck sep i) hi).rhs :=
  (algo_step_bounds_at hxHat hsep hi).2.2.2.2 _
    (algoParam_succ_of_notMem hi ▸ algoParam_mono hxHat hsep xCheck hij)

/-- Stopping optimality: when `algoPt (N - 1) ∉ Q₂` and `algoPt N ∈ Q₂` (`1 ≤ N`), `algoPt N` is
the boundary entry point into `Q₂`, satisfies the final cut at equality, and rescaling by
`|(xHat - xCheck) ⬝ᵥ cut.coeff|⁻¹` yields a directionally optimal cut at `xCheck`. -/
theorem algo_stop_optimality {N : ℕ} (hN : 1 ≤ N)
    (hprev : algoPt Q₂ xHat xCheck sep (N - 1) ∉ Q₂) (hcurr : algoPt Q₂ xHat xCheck sep N ∈ Q₂) :
    let cut := sep (algoPt Q₂ xHat xCheck sep (N - 1)) hprev
    let d := |(xHat - xCheck) ⬝ᵥ cut.coeff|
    let cutNorm : LinearCut n := ⟨d⁻¹ • cut.coeff, d⁻¹ * cut.rhs⟩
    (algoPt Q₂ xHat xCheck sep N ∈ frontier Q₂ ∩ segment ℝ xCheck xHat) ∧
    (∀ s ∈ Ico (0 : ℝ) (algoParam Q₂ xHat xCheck sep N), segPt xCheck xHat s ∉ Q₂) ∧
    (cut.coeff ⬝ᵥ algoPt Q₂ xHat xCheck sep N = cut.rhs) ∧
    IsDirNormCutFeasible Q₂ xHat xCheck cutNorm ∧ cutNorm.Separates xCheck ∧
    sepObj xCheck cutNorm = algoParam Q₂ xHat xCheck sep N ∧
    ∀ c, IsDirNormCutFeasible Q₂ xHat xCheck c → sepObj xCheck c ≤ sepObj xCheck cutNorm := by
  set cut := sep (algoPt Q₂ xHat xCheck sep (N - 1)) hprev
  set d := |(xHat - xCheck) ⬝ᵥ cut.coeff|
  set cutNorm : LinearCut n := ⟨d⁻¹ • cut.coeff, d⁻¹ * cut.rhs⟩
  have hb := algo_step_bounds_at hxHat hsep hprev
  have hparamN : algoParam Q₂ xHat xCheck sep N = cutProjParam xCheck xHat cut := by
    rw [← Nat.sub_add_cancel hN, algoParam_succ_of_notMem hprev]
  have htN_pos : 0 < algoParam Q₂ xHat xCheck sep N :=
    hparamN ▸ lt_of_le_of_lt (algoParam_mem_Icc hxHat hsep xCheck (N - 1)).1 hb.2.1
  have hactive : cut.coeff ⬝ᵥ algoPt Q₂ xHat xCheck sep N = cut.rhs := by
    rw [algoPt_apply, hparamN]; exact hb.2.2.2.1
  have hnotMem_lt : ∀ s < algoParam Q₂ xHat xCheck sep N, segPt xCheck xHat s ∉ Q₂ := fun s hs h ↦
    by have hle := LinearCut.validFor_iff.mp (hsep _ hprev).1 _ h
       have hact := hactive; rw [algoPt_apply, dotProduct_segPt] at hact
       rw [dotProduct_segPt] at hle; nlinarith [hb.1]
  have hfr : algoPt Q₂ xHat xCheck sep N ∈ frontier Q₂ := ⟨subset_closure hcurr, fun hint ↦ by
    have htend : Filter.Tendsto (segPt xCheck xHat) (𝓝[<] algoParam Q₂ xHat xCheck sep N)
        (𝓝 (algoPt Q₂ xHat xCheck sep N)) := algoPt_apply Q₂ xHat xCheck sep N ▸
      (show Continuous (fun t : ℝ ↦ (1 - t) • xCheck + t • xHat) from by fun_prop
        ).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    obtain ⟨s, hs_lt, hs_mem⟩ := (Filter.Eventually.and (self_mem_nhdsWithin (s := Iio _))
      (htend.eventually (mem_interior_iff_mem_nhds.mp hint))).exists
    exact hnotMem_lt s hs_lt hs_mem⟩
  have hd_eq : d = -((xHat - xCheck) ⬝ᵥ cut.coeff) := abs_of_neg hb.1
  have hd_pos : 0 < d := abs_pos.mpr hb.1.ne
  have hobj : sepObj xCheck cutNorm = algoParam Q₂ xHat xCheck sep N := by
    rw [show cutNorm = ⟨d⁻¹ • cut.coeff, d⁻¹ * cut.rhs⟩ from rfl, sepObj_smul, sepObj_apply]
    have hact := hactive; rw [algoPt_apply, dotProduct_segPt] at hact
    rw [show cut.coeff ⬝ᵥ xCheck - cut.rhs = algoParam Q₂ xHat xCheck sep N * d by nlinarith]
    field_simp [hd_pos.ne']
  refine ⟨⟨hfr, algoPt_mem_segment hxHat hsep xCheck N⟩, fun s hs ↦ hnotMem_lt s hs.2, hactive,
    smul_dirNorm_feasible (hsep _ hprev).1 hd_pos,
    by rwa [← LinearCut.violation_pos_iff, ← sepObj_def, hobj], hobj, fun c hc ↦ ?_⟩
  rw [isDirNormCutFeasible_iff] at hc; rw [sepObj_apply, hobj]
  have hcN := hc.1 _ hcurr; rw [algoPt_apply, dotProduct_segPt] at hcN
  nlinarith [hc.2, neg_le_abs ((xHat - xCheck) ⬝ᵥ c.coeff)]

end AlgoProps

private lemma dirNorm_opt_iff_cutProjParam {Q₂ : Set (n → ℝ)} {xHat x₀ : n → ℝ}
    {cut : LinearCut n} (hxHat : xHat ∈ Q₂) (hfeas : IsDirNormCutFeasible Q₂ xHat x₀ cut)
    (hsep : cut.Separates x₀) :
    (∀ c, IsDirNormCutFeasible Q₂ xHat x₀ c → sepObj x₀ c ≤ sepObj x₀ cut) ↔
      |(xHat - x₀) ⬝ᵥ cut.coeff| = 1 ∧
      ∀ c, c.ValidFor Q₂ → c.Separates x₀ →
        cutProjParam x₀ xHat c ≤ cutProjParam x₀ xHat cut := by
  have hdiv (c : LinearCut n) (hv : c.ValidFor Q₂) (hs : c.Separates x₀) :
      0 < |(xHat - x₀) ⬝ᵥ c.coeff| ∧
        cutProjParam x₀ xHat c = sepObj x₀ c / |(xHat - x₀) ⬝ᵥ c.coeff| := by
    have hneg := (cutProjParam_step_bounds hxHat hv ⟨le_rfl, zero_lt_one⟩ (by simpa using hs)).1
    exact ⟨abs_pos.mpr hneg.ne, by
      rw [cutProjParam_apply, sepObj_apply, abs_of_neg hneg, div_neg, ← neg_div, neg_sub]⟩
  have hvalid : cut.ValidFor Q₂ := (isDirNormCutFeasible_def Q₂ xHat x₀ cut ▸ hfeas).1
  obtain ⟨hα_pos, hcut_eq⟩ := hdiv cut hvalid hsep
  have hpos_obj : 0 < sepObj x₀ cut := by rw [sepObj_def, LinearCut.violation_pos_iff]; exact hsep
  refine ⟨fun hopt ↦ ?_, fun ⟨hα_eq, hmax⟩ c hc ↦ ?_⟩
  · have hle_self := hopt _ (smul_dirNorm_feasible hvalid hα_pos); rw [sepObj_smul] at hle_self
    have hα_eq : |(xHat - x₀) ⬝ᵥ cut.coeff| = 1 :=
      le_antisymm (isDirNormCutFeasible_iff.mp hfeas).2
        ((inv_le_one₀ hα_pos).mp (le_of_mul_le_mul_right (by simpa using hle_self) hpos_obj))
    refine ⟨hα_eq, fun c hv hcs ↦ ?_⟩
    obtain ⟨hβ_pos, hc_eq⟩ := hdiv c hv hcs
    have hle := hopt _ (smul_dirNorm_feasible hv hβ_pos)
    rwa [sepObj_smul, ← div_eq_inv_mul, ← hc_eq, ← div_one (sepObj x₀ cut), ← hα_eq,
      ← hcut_eq] at hle
  · by_cases hcp : 0 < sepObj x₀ c
    · have hcs : c.Separates x₀ := by rwa [← LinearCut.violation_pos_iff, ← sepObj_def]
      obtain ⟨hβ_pos, hc_eq⟩ := hdiv c (isDirNormCutFeasible_def Q₂ xHat x₀ c ▸ hc).1 hcs
      have hle := hmax c (isDirNormCutFeasible_def Q₂ xHat x₀ c ▸ hc).1 hcs
      rw [hc_eq, hcut_eq, hα_eq, div_one, div_le_iff₀ hβ_pos] at hle
      exact hle.trans (mul_le_of_le_one_right hpos_obj.le (isDirNormCutFeasible_iff.mp hc).2)
    · push Not at hcp; exact hcp.trans hpos_obj.le

/-- Directional normalization invariance along the segment: for `t ∈ [0, 1)` and
`x' = segPt xCheck xHat t`, rescaling a cut separating `x'` by `(1 - t)⁻¹` preserves directional
feasibility and optimality between `xCheck` and `x'`. -/
theorem dirNorm_segment_invariance {Q₂ : Set (n → ℝ)} {xHat xCheck : n → ℝ}
    (hxHat : xHat ∈ Q₂) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (cut : LinearCut n)
    (hsep : cut.Separates (segPt xCheck xHat t)) :
    let x' := segPt xCheck xHat t
    let cut' : LinearCut n := ⟨(1 - t)⁻¹ • cut.coeff, (1 - t)⁻¹ * cut.rhs⟩
    (IsDirNormCutFeasible Q₂ xHat xCheck cut ↔ IsDirNormCutFeasible Q₂ xHat x' cut') ∧
    ((IsDirNormCutFeasible Q₂ xHat xCheck cut ∧
        ∀ c, IsDirNormCutFeasible Q₂ xHat xCheck c → sepObj xCheck c ≤ sepObj xCheck cut) ↔
      (IsDirNormCutFeasible Q₂ xHat x' cut' ∧
        ∀ c', IsDirNormCutFeasible Q₂ xHat x' c' → sepObj x' c' ≤ sepObj x' cut')) := by
  set x' := segPt xCheck xHat t
  set cut' : LinearCut n := ⟨(1 - t)⁻¹ • cut.coeff, (1 - t)⁻¹ * cut.rhs⟩
  have h1t : 0 < 1 - t := sub_pos.mpr ht.2
  have hxHat_sub : xHat - x' = (1 - t) • (xHat - xCheck) := by
    have h := segPt_sub_segPt xCheck xHat 1 t; rwa [segPt_one] at h
  have hdir_eq : (xHat - x') ⬝ᵥ cut'.coeff = (xHat - xCheck) ⬝ᵥ cut.coeff := by
    change (xHat - x') ⬝ᵥ ((1 - t)⁻¹ • cut.coeff) = _
    rw [hxHat_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ h1t.ne', one_mul]
  have hfeas_iff :
      IsDirNormCutFeasible Q₂ xHat xCheck cut ↔ IsDirNormCutFeasible Q₂ xHat x' cut' := by
    rw [isDirNormCutFeasible_iff, isDirNormCutFeasible_iff, hdir_eq]
    exact and_congr_left' (forall₂_congr fun y _ ↦ by
      change cut.coeff ⬝ᵥ y ≤ cut.rhs ↔ ((1 - t)⁻¹ • cut.coeff) ⬝ᵥ y ≤ (1 - t)⁻¹ * cut.rhs
      rw [smul_dotProduct, smul_eq_mul, mul_le_mul_iff_right₀ (inv_pos.mpr h1t)])
  have hproj_rel (c : LinearCut n) (hne : (xHat - xCheck) ⬝ᵥ c.coeff ≠ 0) :
      cutProjParam x' xHat c = (cutProjParam xCheck xHat c - t) / (1 - t) := by
    rw [cutProjParam_apply, cutProjParam_apply, hxHat_sub, smul_dotProduct, smul_eq_mul,
      dotProduct_segPt]; field_simp [h1t.ne', hne]; ring
  have hproj_cut' : cutProjParam x' xHat cut' = cutProjParam x' xHat cut := by
    change ((1 - t)⁻¹ * cut.rhs - ((1 - t)⁻¹ • cut.coeff) ⬝ᵥ x') /
      ((xHat - x') ⬝ᵥ ((1 - t)⁻¹ • cut.coeff)) = _
    rw [cutProjParam_apply, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_sub,
      mul_div_mul_left _ _ (inv_ne_zero h1t.ne')]
  have hsep' : cut'.Separates x' := by
    rw [← LinearCut.violation_pos_iff, ← sepObj_def,
      show cut' = ⟨(1 - t)⁻¹ • cut.coeff, (1 - t)⁻¹ * cut.rhs⟩ from rfl, sepObj_smul]
    exact mul_pos (inv_pos.mpr h1t) (by rw [sepObj_def, LinearCut.violation_pos_iff]; exact hsep)
  have hsep_back (c : LinearCut n) (hc : c.ValidFor Q₂) (hcs : c.Separates x') :
      c.Separates xCheck ∧ (xHat - xCheck) ⬝ᵥ c.coeff < 0 := by
    have hbc := cutProjParam_step_bounds hxHat hc ht hcs
    have h1 := LinearCut.separates_iff.mp hcs; rw [dotProduct_segPt] at h1
    exact ⟨LinearCut.separates_iff.mpr (by nlinarith [ht.1, hbc.1]), hbc.1⟩
  refine ⟨hfeas_iff, ⟨fun ⟨hfeas, hopt⟩ ↦ ?_, fun ⟨hfeas', hopt'⟩ ↦ ?_⟩⟩
  · obtain ⟨hsep0, hdir_neg⟩ :=
      hsep_back cut (isDirNormCutFeasible_def Q₂ xHat xCheck cut ▸ hfeas).1 hsep
    obtain ⟨habs, hmax⟩ := (dirNorm_opt_iff_cutProjParam hxHat hfeas hsep0).mp hopt
    have hfeas' := hfeas_iff.mp hfeas
    refine ⟨hfeas', (dirNorm_opt_iff_cutProjParam hxHat hfeas' hsep').mpr
      ⟨by rwa [hdir_eq], fun c hc hcs ↦ ?_⟩⟩
    obtain ⟨hcs0, hdir_c⟩ := hsep_back c hc hcs
    rw [hproj_cut', hproj_rel c hdir_c.ne, hproj_rel cut hdir_neg.ne]
    exact div_le_div_of_nonneg_right (sub_le_sub_right (hmax c hc hcs0) t) h1t.le
  · have hfeas := hfeas_iff.mpr hfeas'
    have hvalid : cut.ValidFor Q₂ := (isDirNormCutFeasible_def Q₂ xHat xCheck cut ▸ hfeas).1
    have hbc := cutProjParam_step_bounds hxHat hvalid ht hsep
    obtain ⟨hsep0, hdir_neg⟩ := hsep_back cut hvalid hsep
    obtain ⟨habs', hmax'⟩ := (dirNorm_opt_iff_cutProjParam hxHat hfeas' hsep').mp hopt'
    refine ⟨hfeas, (dirNorm_opt_iff_cutProjParam hxHat hfeas hsep0).mpr
      ⟨by rwa [← hdir_eq], fun c hc hcs0 ↦ ?_⟩⟩
    by_cases hcs' : c.Separates x'
    · obtain ⟨_, hdir_c⟩ := hsep_back c hc hcs'
      have hle := hmax' c hc hcs'
      rw [hproj_cut', hproj_rel c hdir_c.ne, hproj_rel cut hdir_neg.ne,
        div_le_div_iff_of_pos_right h1t] at hle; linarith
    · have hle_x' : c.coeff ⬝ᵥ x' ≤ c.rhs := by simpa [LinearCut.separates_iff] using hcs'
      have hbc0 := cutProjParam_step_bounds hxHat hc ⟨le_rfl, zero_lt_one⟩ (by simpa using hcs0)
      have hact := hbc0.2.2.2.1; rw [dotProduct_segPt] at hact hle_x'
      exact (show cutProjParam xCheck xHat c ≤ t by nlinarith [hbc0.1]).trans hbc.2.1.le

end AlgorithmOne

/-! ### 2. Facet-generating secondary normalization (Appendix A.1) -/

section FacetSecondary

variable {n : Type*} [Fintype n]

/-- Contact face `{y ∈ Q₂ | cut.coeff ⬝ᵥ y = cut.rhs}` induced by a linear cut on `Q₂`. -/
def contactFace (Q₂ : Set (n → ℝ)) (cut : LinearCut n) : Set (n → ℝ) :=
  {y ∈ Q₂ | cut.coeff ⬝ᵥ y = cut.rhs}
lemma contactFace_def (Q₂ : Set (n → ℝ)) (cut : LinearCut n) :
    contactFace Q₂ cut = {y ∈ Q₂ | cut.coeff ⬝ᵥ y = cut.rhs} := by rfl
@[simp, grind =] lemma mem_contactFace_iff {Q₂ : Set (n → ℝ)} {cut : LinearCut n} {y : n → ℝ} :
    y ∈ contactFace Q₂ cut ↔ y ∈ Q₂ ∧ cut.coeff ⬝ᵥ y = cut.rhs := by rfl

/-- Every valid cut induces an exposed face `contactFace Q₂ cut` of `Q₂`. -/
theorem contactFace_isFace {Q₂ : Set (n → ℝ)} {cut : LinearCut n} (hvalid : cut.ValidFor Q₂) :
    IsFace Q₂ (contactFace Q₂ cut) := by
  rw [isFace_iff]; rintro ⟨x₀, hx₀Q, hx₀eq⟩
  let l : StrongDual ℝ (n → ℝ) :=
    ∑ j : n, cut.coeff j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) j
  refine ⟨l, ?_⟩
  ext y; simp only [mem_contactFace_iff, mem_ofPred_eq,
    show ∀ z : n → ℝ, l z = cut.coeff ⬝ᵥ z from fun z ↦ by simp [l, dotProduct, mul_comm]]
  exact and_congr_right fun hyQ ↦
    ⟨fun hyeq z hzQ ↦ hyeq ▸ LinearCut.validFor_iff.mp hvalid z hzQ,
     fun hmax ↦ le_antisymm (LinearCut.validFor_iff.mp hvalid y hyQ) (hx₀eq ▸ hmax x₀ hx₀Q)⟩

/-- Uniqueness of facet-defining valid cuts up to positive scaling on a full-dimensional set
`Q₂ ⊆ ℝⁿ`: valid cuts inducing the same facet `F` are positive scalar multiples of each other. -/
theorem same_facet_positive_smul_of_fullDim {Q₂ F : Set (n → ℝ)}
    (hfull : affineSpan ℝ Q₂ = ⊤) (hF : IsFacet Q₂ F) {c₁ c₂ : LinearCut n}
    (hc₁ : c₁.ValidFor Q₂) (hc₂ : c₂.ValidFor Q₂)
    (hF₁ : contactFace Q₂ c₁ = F) (hF₂ : contactFace Q₂ c₂ = F) :
    ∃ r : ℝ, 0 < r ∧ c₂.coeff = r • c₁.coeff ∧ c₂.rhs = r * c₁.rhs ∧
      c₁.halfspace = c₂.halfspace := by
  obtain ⟨hFace, ⟨x₀, hx₀F⟩, hFneQ, hdim⟩ := isFacet_iff.mp hF
  have hx₀₁ := mem_contactFace_iff.mp (hF₁.symm ▸ hx₀F)
  have hx₀₂ := mem_contactFace_iff.mp (hF₂.symm ▸ hx₀F)
  obtain ⟨y₀, hy₀Q, hy₀notF⟩ : ∃ y₀ ∈ Q₂, y₀ ∉ F := by
    by_contra hall; push Not at hall
    exact hFneQ (Subset.antisymm (isFace_iff.mp hFace).subset hall)
  have hneg (c : LinearCut n) (hc : c.ValidFor Q₂) (hFc : contactFace Q₂ c = F)
      (hx₀c : c.coeff ⬝ᵥ x₀ = c.rhs) : c.coeff ⬝ᵥ (y₀ - x₀) < 0 := by
    rw [dotProduct_sub, hx₀c]
    exact sub_neg.mpr (lt_of_le_of_ne (LinearCut.validFor_iff.mp hc y₀ hy₀Q) fun h ↦
      hy₀notF (hFc ▸ mem_contactFace_iff.mpr ⟨hy₀Q, h⟩))
  have h1_neg := hneg c₁ hc₁ hF₁ hx₀₁.2; have h2_neg := hneg c₂ hc₂ hF₂ hx₀₂.2
  let mkLin (a : n → ℝ) : (n → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ a ⬝ᵥ v, map_add' := dotProduct_add a,
      map_smul' := fun s v ↦ by simp [dotProduct_smul] }
  set φ₁ := mkLin c₁.coeff; set φ₂ := mkLin c₂.coeff
  have hker (c : LinearCut n) (hFc : contactFace Q₂ c = F) (hnegc : c.coeff ⬝ᵥ (y₀ - x₀) < 0) :
      vectorSpan ℝ F = LinearMap.ker (mkLin c.coeff) := by
    have hle : vectorSpan ℝ F ≤ LinearMap.ker (mkLin c.coeff) := by
      rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨a, ha, b, hb, rfl⟩
      change c.coeff ⬝ᵥ (a - b) = 0
      rw [dotProduct_sub, (mem_contactFace_iff.mp (hFc.symm ▸ ha)).2,
        (mem_contactFace_iff.mp (hFc.symm ▸ hb)).2, sub_self]
    have h1 := Module.Dual.finrank_ker_add_one_of_ne_zero (f := mkLin c.coeff) fun h0 ↦
      hnegc.ne (by simpa [mkLin] using LinearMap.congr_fun h0 (y₀ - x₀))
    rw [affineDim_def, affineDim_eq_finrank_direction_affineSpan, hfull,
      AffineSubspace.direction_top, finrank_top] at hdim
    exact Submodule.eq_of_le_of_finrank_eq hle (by omega)
  have hker_eq : LinearMap.ker φ₁ = LinearMap.ker φ₂ :=
    (hker c₁ hF₁ h1_neg).symm.trans (hker c₂ hF₂ h2_neg)
  set r : ℝ := (c₂.coeff ⬝ᵥ (y₀ - x₀)) / (c₁.coeff ⬝ᵥ (y₀ - x₀))
  have hr_pos : 0 < r := div_pos_of_neg_of_neg h2_neg h1_neg
  have hφ_eq (v : n → ℝ) : φ₂ v = r * φ₁ v := by
    have h1_ne : φ₁ (y₀ - x₀) ≠ 0 := h1_neg.ne
    have hw₁ : v - (φ₁ v / φ₁ (y₀ - x₀)) • (y₀ - x₀) ∈ LinearMap.ker φ₁ := by
      rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ h1_ne, sub_self]
    have hw₂ := LinearMap.mem_ker.mp (hker_eq ▸ hw₁)
    rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hw₂; rw [hw₂]
    change (φ₁ v / φ₁ (y₀ - x₀)) * φ₂ (y₀ - x₀) = (φ₂ (y₀ - x₀) / φ₁ (y₀ - x₀)) * φ₁ v; ring
  have hcoeff : c₂.coeff = r • c₁.coeff := by
    classical
    ext j; simpa [φ₁, φ₂, mkLin, dotProduct_single] using hφ_eq (Pi.single j 1)
  have hrhs : c₂.rhs = r * c₁.rhs := by
    rw [← hx₀₂.2, hcoeff, smul_dotProduct, smul_eq_mul, hx₀₁.2]
  exact ⟨r, hr_pos, hcoeff, hrhs, by
    ext x; rw [LinearCut.mem_halfspace_iff, LinearCut.mem_halfspace_iff, hcoeff, hrhs,
      smul_dotProduct, smul_eq_mul]
    exact (mul_le_mul_iff_right₀ hr_pos).symm⟩

section FacetAlgo
variable {Q₂ : Set (n → ℝ)} {xHat xCheck : n → ℝ} {sep : (x : n → ℝ) → x ∉ Q₂ → LinearCut n}
  (hfull : affineSpan ℝ Q₂ = ⊤) (hxHat : xHat ∈ Q₂)
  (hsep : ∀ x (hx : x ∉ Q₂), (sep x hx).ValidFor Q₂ ∧ (sep x hx).Separates x ∧
    IsFacet Q₂ (contactFace Q₂ (sep x hx)))
include hfull hxHat hsep

/-- No facet repetition: on a full-dimensional polyhedron `Q₂`, distinct exterior iterations
`i < j` under a facet-generating oracle produce distinct facets. -/
theorem algo_facet_never_repeats {i j : ℕ} (hij : i < j)
    (hi : algoPt Q₂ xHat xCheck sep i ∉ Q₂) (hj : algoPt Q₂ xHat xCheck sep j ∉ Q₂) :
    contactFace Q₂ (sep (algoPt Q₂ xHat xCheck sep i) hi) ≠
      contactFace Q₂ (sep (algoPt Q₂ xHat xCheck sep j) hj) := fun heq ↦ by
  obtain ⟨r, hr_pos, hcoeff, hrhs, _⟩ := same_facet_positive_smul_of_fullDim hfull (hsep _ hi).2.2
    (hsep _ hi).1 (hsep _ hj).1 rfl heq.symm
  have hle := algo_cut_le_of_lt hxHat (fun x hx ↦ ⟨(hsep x hx).1, (hsep x hx).2.1⟩) hij hi
  have hgt := LinearCut.separates_iff.mp (hsep _ hj).2.1
  rw [hcoeff, hrhs, smul_dotProduct, smul_eq_mul] at hgt; nlinarith

/-- Finite convergence for facet-generating secondary normalizations: on a full-dimensional convex
polyhedron `Q₂`, the iterative subproblem enters `Q₂` in at most `polyhedronFacetCount Q₂`
iterations. -/
theorem algo_terminates_facet_secondary (hPoly : TauCeti.IsConvexPolyhedron Q₂) :
    ∃ N ≤ polyhedronFacetCount Q₂, algoPt Q₂ xHat xCheck sep N ∈ Q₂ := by
  set m := polyhedronFacetCount Q₂; by_contra hnone; push Not at hnone
  let f : Fin (m + 1) → Set (n → ℝ) := fun k ↦
    contactFace Q₂ (sep (algoPt Q₂ xHat xCheck sep k.1) (hnone k.1 (Nat.lt_succ_iff.mp k.2)))
  have hinj : Function.Injective f := fun a b hab ↦ by
    by_contra hne
    exact (lt_or_gt_of_ne (Fin.val_ne_of_ne hne)).elim
      (fun h ↦ algo_facet_never_repeats hfull hxHat hsep h _ _ hab)
      (fun h ↦ algo_facet_never_repeats hfull hxHat hsep h _ _ hab.symm)
  have hle := ncard_le_ncard (show range f ⊆ {F | IsFacet Q₂ F} from by
    rintro _ ⟨k, rfl⟩; exact (hsep _ _).2.2) (finite_setOf_isFacet_of_isConvexPolyhedron hPoly)
  rw [ncard_range_of_injective hinj, Nat.card_fin, ← polyhedronFacetCount_def] at hle; omega

/-- End-to-end directional optimality for facet-generating secondary normalizations: when
`xCheck ∉ Q₂`, the first iterate `N ≥ 1` entering `Q₂` satisfies `N ≤ polyhedronFacetCount Q₂`
and rescaling its final cut yields a directionally optimal separating cut at `xCheck`. -/
theorem algo_facet_secondary_yields_dirNorm_optimal (hPoly : TauCeti.IsConvexPolyhedron Q₂)
    (hxCheck : xCheck ∉ Q₂) :
    ∃ N : ℕ, 1 ≤ N ∧ N ≤ polyhedronFacetCount Q₂ ∧
      ∃ hprev : algoPt Q₂ xHat xCheck sep (N - 1) ∉ Q₂,
        let cut := sep (algoPt Q₂ xHat xCheck sep (N - 1)) hprev
        let d := |(xHat - xCheck) ⬝ᵥ cut.coeff|
        let cutNorm : LinearCut n := ⟨d⁻¹ • cut.coeff, d⁻¹ * cut.rhs⟩
        algoPt Q₂ xHat xCheck sep N ∈ Q₂ ∧
        IsDirNormCutFeasible Q₂ xHat xCheck cutNorm ∧ cutNorm.Separates xCheck ∧
        ∀ c, IsDirNormCutFeasible Q₂ xHat xCheck c → sepObj xCheck c ≤ sepObj xCheck cutNorm := by
  classical
  obtain ⟨M, hMle, hMmem⟩ := algo_terminates_facet_secondary hfull hxHat hsep hPoly
  have hex : ∃ k : ℕ, algoPt Q₂ xHat xCheck sep k ∈ Q₂ := ⟨M, hMmem⟩
  let N := Nat.find hex
  have hNmem : algoPt Q₂ xHat xCheck sep N ∈ Q₂ := Nat.find_spec hex
  have hNle : N ≤ polyhedronFacetCount Q₂ := (Nat.find_min' hex hMmem).trans hMle
  have hNpos : 1 ≤ N := Nat.pos_of_ne_zero fun h0 ↦
    hxCheck (by rwa [h0, algoPt_zero] at hNmem)
  have hprev : algoPt Q₂ xHat xCheck sep (N - 1) ∉ Q₂ :=
    Nat.find_min hex (Nat.sub_lt hNpos zero_lt_one)
  have hopt := algo_stop_optimality hxHat (fun x hx ↦ ⟨(hsep x hx).1, (hsep x hx).2.1⟩)
    hNpos hprev hNmem
  exact ⟨N, hNpos, hNle, hprev, hNmem, hopt.2.2.2.1, hopt.2.2.2.2.1, hopt.2.2.2.2.2.2⟩
end FacetAlgo

end FacetSecondary

/-! ### 3. Boyd Lemmas 1–2 and norm-based secondary normalization (Appendix A.2) -/

section BoydLemmas

/-- Transfer a seminorm on `n → ℝ` to `EuclideanSpace ℝ n` along `WithLp.ofLp`. -/
def seminormToLp {n : Type*} (p : Seminorm ℝ (n → ℝ)) : Seminorm ℝ (EuclideanSpace ℝ n) :=
  p.comp (WithLp.linearEquiv 2 ℝ (n → ℝ)).toLinearMap
lemma seminormToLp_def {n : Type*} (p : Seminorm ℝ (n → ℝ)) :
    seminormToLp p = p.comp (WithLp.linearEquiv 2 ℝ (n → ℝ)).toLinearMap := by rfl
@[simp] lemma seminormToLp_apply {n : Type*} (p : Seminorm ℝ (n → ℝ)) (x : EuclideanSpace ℝ n) :
    seminormToLp p x = p (WithLp.ofLp x) := by rfl
lemma seminormToLp_definite {n : Type*} {p : Seminorm ℝ (n → ℝ)} (hp : ∀ x, p x = 0 → x = 0) :
    ∀ x : EuclideanSpace ℝ n, seminormToLp p x = 0 → x = 0 := fun x hx ↦
  (WithLp.equiv 2 (n → ℝ)).injective (hp (WithLp.ofLp x) hx)

/-- Counterexample to the mismatched-point subgradient statement on the 2D unit simplex. -/
theorem exists_boyd_lemma1_literal_counterexample :
    let E := EuclideanSpace ℝ (Fin 2)
    let p := normSeminorm ℝ E
    let hp : ∀ x : E, p x = 0 → x = 0 := fun _ h ↦ norm_eq_zero.mp h
    ∃ (Q₂ : Set E) (xHat xCheck xStar lamStar : E),
      IsCompactPolyhedron Q₂ ∧ xHat ∉ Q₂ ∧ xCheck ∉ Q₂ ∧ xStar ∈ Q₂ ∧
      (∀ y ∈ Q₂, p.dualNorm hp (xStar - xHat) ≤ p.dualNorm hp (y - xHat)) ∧ p lamStar ≤ 1 ∧
      (∀ y ∈ Q₂, ⟪lamStar, y⟫_ℝ ≤ ⟪lamStar, xStar⟫_ℝ) ∧
      ⟪lamStar, xHat - xStar⟫_ℝ = p.dualNorm hp (xStar - xHat) ∧
      -lamStar ∉ TauCeti.subdifferential (innerₗ E)
        (fun z ↦ (p.dualNorm hp (z - xCheck) : EReal)) xStar := by
  let E := EuclideanSpace ℝ (Fin 2); let p := normSeminorm ℝ E
  let hp : ∀ x : E, p x = 0 → x = 0 := fun _ h ↦ norm_eq_zero.mp h
  let S : Finset E := {0, WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]}
  let Q₂ : Set E := convexHull ℝ (S : Set E)
  let xHat : E := WithLp.toLp 2 ![-1, 0]; let xCheck : E := WithLp.toLp 2 ![0, -1]
  have h0 : (0 : E) ∈ Q₂ := subset_convexHull ℝ (S : Set E) (by simp [S])
  have hQ₂_nn : Q₂ ⊆ {y : E | 0 ≤ y.ofLp 0 ∧ 0 ≤ y.ofLp 1} :=
    convexHull_min (fun y hy ↦ by
      simp only [Finset.mem_coe, S, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl <;> simp)
      (fun a ha b hb u v hu hv _ ↦
        ⟨by change 0 ≤ u * a.ofLp 0 + v * b.ofLp 0; nlinarith [ha.1, hb.1],
         by change 0 ≤ u * a.ofLp 1 + v * b.ofLp 1; nlinarith [ha.2, hb.2]⟩)
  have hinner (a b : E) : ⟪a, b⟫_ℝ = a.ofLp 0 * b.ofLp 0 + a.ofLp 1 * b.ofLp 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
  have hnh : ‖xHat‖ = 1 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [xHat]
  refine ⟨Q₂, xHat, xCheck, 0, xHat,
    isCompactPolyhedron_iff_nonempty_and_isPolytope.mpr ⟨⟨0, h0⟩, ⟨S, rfl⟩⟩,
    fun h ↦ by have := (hQ₂_nn h).1; simp [xHat] at this; linarith,
    fun h ↦ by have := (hQ₂_nn h).2; simp [xCheck] at this; linarith,
    h0, fun y hy ↦ ?_, by simp [hnh], fun y hy ↦ ?_, ?_, fun hmem ↦ ?_⟩
  · rw [Seminorm.dualNorm_normSeminorm, Seminorm.dualNorm_normSeminorm, zero_sub, norm_neg, hnh,
      EuclideanSpace.norm_eq, Fin.sum_univ_two]
    refine Real.le_sqrt_of_sq_le ?_
    simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply, xHat, Matrix.cons_val_zero,
      Matrix.cons_val_one, sub_neg_eq_add, sub_zero]; nlinarith [(hQ₂_nn hy).1]
  · rw [hinner, hinner]; simp only [xHat, PiLp.zero_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_zero, add_zero, zero_mul]; linarith [(hQ₂_nn hy).1]
  · rw [Seminorm.dualNorm_normSeminorm, zero_sub, norm_neg, hnh, hinner]; simp [xHat]
  · rw [mem_subdifferential_seminorm_sub_iff, mem_subdifferential_dualNorm_iff] at hmem
    have heq := hmem.2
    rw [Seminorm.dualNorm_normSeminorm, zero_sub, norm_neg, hinner, show ‖xCheck‖ = 1 by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [xCheck]] at heq
    simp [xCheck, xHat] at heq

/-- Repaired subgradient characterization of primal-dual optimal norm-normalized cuts. -/
theorem boyd_lemma1_subgradient_repaired
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (p : Seminorm ℝ E) (hp : ∀ x, p x = 0 → x = 0)
    {Q : Set E} (hQ_ne : Q.Nonempty) (hQ_closed : IsClosed Q) (hQ_conv : Convex ℝ Q)
    {xCheck xStar lamStar : E} {π₀ : ℝ} (hx : xCheck ∉ Q) (hxStar : xStar ∈ Q)
    (hdual : ∀ y ∈ Q, p.dualNorm hp (xStar - xCheck) ≤ p.dualNorm hp (y - xCheck))
    (hlam : p lamStar ≤ 1) (hvalid : ∀ y ∈ Q, ⟪lamStar, y⟫_ℝ ≤ π₀)
    (hprimal : ∀ (π : E) (r : ℝ), p π ≤ 1 → (∀ y ∈ Q, ⟪π, y⟫_ℝ ≤ r) →
      ⟪π, xCheck⟫_ℝ - r ≤ ⟪lamStar, xCheck⟫_ℝ - π₀) :
    ⟪lamStar, xStar⟫_ℝ = π₀ ∧ ⟪lamStar, xCheck - xStar⟫_ℝ = p.dualNorm hp (xStar - xCheck) ∧
    -lamStar ∈ TauCeti.subdifferential (innerₗ E)
      (fun z ↦ (p.dualNorm hp (z - xCheck) : EReal)) xStar := by
  obtain ⟨xOpt, hxOptQ, lamOpt, hminOpt, hlamOpt, hcutOpt, hvalOpt, hmaxOpt⟩ :=
    normCut_strong_duality p hp hQ_ne hQ_closed hQ_conv hx
  have hviol_eq : ⟪lamStar, xCheck⟫_ℝ - π₀ = p.dualNorm hp (xStar - xCheck) := by
    rw [le_antisymm (hdual xOpt hxOptQ) (hminOpt xStar hxStar), ← hvalOpt]
    exact le_antisymm (hmaxOpt lamStar π₀ hlam hvalid)
      (hprimal lamOpt ⟪lamOpt, xOpt⟫_ℝ hlamOpt hcutOpt)
  have hcs : ⟪lamStar, xCheck - xStar⟫_ℝ ≤ p.dualNorm hp (xStar - xCheck) := by
    have h1 := p.inner_le_mul_dualNorm_right hp lamStar (xCheck - xStar)
    rw [show p.dualNorm hp (xCheck - xStar) = p.dualNorm hp (xStar - xCheck) by
      rw [← neg_sub, map_neg_eq_map]] at h1
    exact h1.trans (mul_le_of_le_one_left (apply_nonneg (p.dualNorm hp) _) hlam)
  have heq : ⟪lamStar, xCheck - xStar⟫_ℝ = p.dualNorm hp (xStar - xCheck) := by
    linarith [inner_sub_right (𝕜 := ℝ) lamStar xCheck xStar, hvalid xStar hxStar]
  exact ⟨by linarith [inner_sub_right (𝕜 := ℝ) lamStar xCheck xStar], heq,
    mem_subdifferential_dualNorm_sub_of_minDist p hp hlam heq⟩

/-- Counterexample to the reversed angle inequality for the Euclidean norm on `ℝ²`. -/
theorem exists_boyd_lemma2_literal_ge_counterexample :
    ∀ θmin ∈ Ioo (0 : ℝ) (Real.pi / 2),
      ¬ ∀ (x g : EuclideanSpace ℝ (Fin 2)), x ≠ 0 →
        g ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
          (fun z ↦ (normSeminorm ℝ (EuclideanSpace ℝ (Fin 2)) z : EReal)) x →
        Real.pi / 2 - θmin ≤ angle g x := fun θmin hθ hall ↦ by
  obtain ⟨x, g, hx, hg, hang⟩ := exists_subgradient_angle_zero_fin_two
  linarith [hall x g hx hg, hθ.2]

/-- Repaired subgradient angle bound for any definite seminorm on a finite-dimensional real inner
product space. -/
theorem boyd_lemma2_angle_repaired
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (q : Seminorm ℝ E) (hq : ∀ x, q x = 0 → x = 0) :
    ∃ θmin ∈ Ioo (0 : ℝ) (Real.pi / 2),
      ∀ ⦃x g : E⦄, x ≠ 0 →
        g ∈ TauCeti.subdifferential (innerₗ E) (fun z ↦ (q z : EReal)) x →
        angle g x ≤ Real.pi / 2 - θmin := by
  obtain ⟨θmin, hpos, hlt, hbound⟩ := exists_angle_subdifferential_seminorm_le q hq
  exact ⟨θmin, ⟨hpos, hlt⟩, hbound⟩

end BoydLemmas

section NormSecondary

variable {n : Type*} [Fintype n] {Q₂ : Set (n → ℝ)} {xHat xCheck : n → ℝ}
  {p : Seminorm ℝ (n → ℝ)} {sep : (x : n → ℝ) → x ∉ Q₂ → LinearCut n}
  {dualOpt : (x : n → ℝ) → x ∉ Q₂ → (n → ℝ)}

private lemma inner_toLp_eq_dotProduct (u v : n → ℝ) :
    ⟪WithLp.toLp 2 u, WithLp.toLp 2 v⟫_ℝ = u ⬝ᵥ v := by
  rw [PiLp.inner_apply, dotProduct]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]

private lemma angle_and_dist_of_orth_and_acute {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {lam vi vnext : E} {θmin : ℝ}
    (hθ : θmin ∈ Ioo (0 : ℝ) (Real.pi / 2)) (hlam : lam ≠ 0) (hvi : vi ≠ 0)
    (horth : ⟪lam, vnext⟫_ℝ = 0) (hang : angle lam vi ≤ Real.pi / 2 - θmin) :
    θmin ≤ angle vnext vi ∧ angle vnext vi ≤ Real.pi - θmin ∧
    ‖vi‖ * Real.sin θmin ≤ ‖vnext - vi‖ := by
  have hlam_n : 0 < ‖lam‖ := norm_pos_iff.mpr hlam; have hvi_n : 0 < ‖vi‖ := norm_pos_iff.mpr hvi
  set u : E := ‖lam‖⁻¹ • lam; set α : ℝ := ⟪u, vi⟫_ℝ
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlam_n.le), inv_mul_cancel₀ hlam_n.ne']
  have hu_orth : ⟪u, vnext⟫_ℝ = 0 := by rw [real_inner_smul_left, horth, mul_zero]
  have hα_ge : ‖vi‖ * Real.sin θmin ≤ α := by
    have hsc : Real.sin θmin ≤ Real.cos (angle lam vi) := by
      rw [← Real.cos_pi_div_two_sub]
      exact Real.strictAntiOn_cos.antitoneOn ⟨angle_nonneg _ _, angle_le_pi _ _⟩
        ⟨by linarith [hθ.2], by linarith [hθ.1, Real.pi_pos]⟩ hang
    rw [cos_angle] at hsc; have hmul := mul_le_mul_of_nonneg_left hsc hvi_n.le
    rw [show ‖vi‖ * (⟪lam, vi⟫_ℝ / (‖lam‖ * ‖vi‖)) = ⟪lam, vi⟫_ℝ / ‖lam‖ by
      field_simp [hlam_n.ne', hvi_n.ne']] at hmul
    rwa [show α = ⟪lam, vi⟫_ℝ / ‖lam‖ by simp [α, u, real_inner_smul_left, div_eq_inv_mul]]
  have hdist : ‖vi‖ * Real.sin θmin ≤ ‖vnext - vi‖ := by
    have h2 := real_inner_le_norm u (vi - vnext)
    rw [hu_norm, one_mul, norm_sub_rev, inner_sub_right, hu_orth, sub_zero] at h2; linarith
  by_cases hvnext : vnext = 0
  · rw [hvnext, angle_zero_left]
    exact ⟨hθ.2.le, by linarith [hθ.2], by simpa [hvnext] using hdist⟩
  · have hvnext_n : 0 < ‖vnext‖ := norm_pos_iff.mpr hvnext
    have hcos_pos := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    have hsin_pos := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
    have hperp_le : ‖vi - α • u‖ ≤ ‖vi‖ * Real.cos θmin := by
      have hperp_sq : ‖vi - α • u‖ ^ 2 = ‖vi‖ ^ 2 - α ^ 2 := by
        rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm u vi, norm_smul,
          Real.norm_eq_abs, hu_norm, mul_one, sq_abs]; ring
      have hα_sq := pow_le_pow_left₀ (mul_nonneg hvi_n.le hsin_pos.le) hα_ge 2
      have hsq : ‖vi - α • u‖ ^ 2 ≤ (‖vi‖ * Real.cos θmin) ^ 2 := by
        rw [mul_pow] at hα_sq; rw [hperp_sq, mul_pow, Real.cos_sq']; linarith
      nlinarith [norm_nonneg (vi - α • u), mul_nonneg hvi_n.le hcos_pos.le]
    have hcos_abs : |Real.cos (angle vnext vi)| ≤ Real.cos θmin := by
      have habs : |⟪vnext, vi⟫_ℝ| ≤ ‖vnext‖ * (‖vi‖ * Real.cos θmin) := by
        rw [show ⟪vnext, vi⟫_ℝ = ⟪vnext, vi - α • u⟫_ℝ by
          rw [inner_sub_right, real_inner_smul_right, real_inner_comm u vnext, hu_orth, mul_zero,
            sub_zero]]
        exact (abs_real_inner_le_norm vnext _).trans
          (mul_le_mul_of_nonneg_left hperp_le hvnext_n.le)
      rw [cos_angle, abs_div, abs_of_pos (mul_pos hvnext_n hvi_n),
        div_le_iff₀ (mul_pos hvnext_n hvi_n)]; linarith
    have hmem_ang : angle vnext vi ∈ Icc 0 Real.pi := ⟨angle_nonneg _ _, angle_le_pi _ _⟩
    exact ⟨(Real.strictAntiOn_cos.le_iff_ge hmem_ang
        ⟨hθ.1.le, by linarith [hθ.2, Real.pi_pos]⟩).mp (abs_le.mp hcos_abs).2,
      (Real.strictAntiOn_cos.le_iff_ge ⟨by linarith [hθ.2, Real.pi_pos], by linarith [hθ.1]⟩
        hmem_ang).mp (by rw [Real.cos_pi_sub]; exact (abs_le.mp hcos_abs).1), hdist⟩

/-- If the contact face generated at step `i` intersects `segment ℝ xCheck xHat`, then the next
iterate `algoPt (i + 1)` lands on that face (and hence in `Q₂`). -/
theorem algo_norm_step1_hits_face (hxHat : xHat ∈ Q₂)
    (hsep : ∀ x (hx : x ∉ Q₂), (sep x hx).ValidFor Q₂ ∧ (sep x hx).Separates x)
    {i : ℕ} (hi : algoPt Q₂ xHat xCheck sep i ∉ Q₂)
    (hhit : (contactFace Q₂ (sep (algoPt Q₂ xHat xCheck sep i) hi) ∩
      segment ℝ xCheck xHat).Nonempty) :
    algoPt Q₂ xHat xCheck sep (i + 1) ∈
      contactFace Q₂ (sep (algoPt Q₂ xHat xCheck sep i) hi) := by
  set cut := sep (algoPt Q₂ xHat xCheck sep i) hi
  obtain ⟨y, hyF, hySeg⟩ := hhit; obtain ⟨s, _, rfl⟩ := segPt_mem_segment_iff.mp hySeg
  have hb := algo_step_bounds_at hxHat hsep hi
  have hact : cut.coeff ⬝ᵥ segPt xCheck xHat (algoParam Q₂ xHat xCheck sep (i + 1)) =
      cut.rhs := by rw [algoParam_succ_of_notMem hi]; exact hb.2.2.2.1
  have hdiff :
      (s - algoParam Q₂ xHat xCheck sep (i + 1)) * ((xHat - xCheck) ⬝ᵥ cut.coeff) = 0 := by
    have hs_eq := (mem_contactFace_iff.mp hyF).2; rw [dotProduct_segPt] at hs_eq hact; linarith
  rw [algoPt_apply, ← sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hb.1.ne)]; exact hyF

/-- Positive distance separation from disjoint faces: for a compact convex polyhedron `Q₂`, when
the finite family of nonempty faces disjoint from `segment ℝ xCheck xHat` is nonempty, the
Euclidean distance between the segment and their union attains a positive minimum `dmin > 0`. -/
theorem exists_minDist_disjoint_faces (hQ₂ : IsCompactPolyhedron Q₂) (xCheck xHat : n → ℝ)
    (hS : ({F : Set (n → ℝ) | IsFace Q₂ F ∧ F.Nonempty ∧
      Disjoint F (segment ℝ xCheck xHat)}).Nonempty) :
    let S := {F : Set (n → ℝ) | IsFace Q₂ F ∧ F.Nonempty ∧
      Disjoint F (segment ℝ xCheck xHat)}
    ∃ dmin : ℝ, 0 < dmin ∧
      (∀ x ∈ segment ℝ xCheck xHat,
        dmin ≤ Metric.infDist (WithLp.toLp 2 x) (WithLp.toLp 2 '' ⋃₀ S)) ∧
      (∀ F, IsFace Q₂ F → Disjoint F (segment ℝ xCheck xHat) →
        ∀ x ∈ segment ℝ xCheck xHat, ∀ y ∈ F, dmin ≤ ‖WithLp.toLp 2 (x - y)‖) := by
  set S := {F : Set (n → ℝ) | IsFace Q₂ F ∧ F.Nonempty ∧ Disjoint F (segment ℝ xCheck xHat)}
  have hS_fin : S.Finite :=
    (isCompactPolyhedron_iff_nonempty_and_isPolytope.mp hQ₂).2.finite_faces.subset fun _ h ↦ h.1
  have hU_closed : IsClosed (⋃₀ S) :=
    hS_fin.isClosed_sUnion fun F hF ↦ (hQ₂.of_isFace hF.1 hF.2.1).isClosed
  let e : (n → ℝ) ≃L[ℝ] EuclideanSpace ℝ n := (EuclideanSpace.equiv n ℝ).symm
  set segE := e '' segment ℝ xCheck xHat; set UE := e '' ⋃₀ S
  have hUE_ne : UE.Nonempty := by
    obtain ⟨F, hFS⟩ := hS; obtain ⟨y, hyF⟩ := hFS.2.1
    exact ⟨e y, y, mem_sUnion.mpr ⟨F, hFS, hyF⟩, rfl⟩
  have hdisj : Disjoint segE UE := disjoint_left.mpr fun _ ⟨x, hx, hxe⟩ ⟨y, hy, hye⟩ ↦ by
    obtain ⟨F, hFS, hyF⟩ := mem_sUnion.mp hy
    exact disjoint_left.mp hFS.2.2 (e.injective (hye.trans hxe.symm) ▸ hyF) hx
  have hseg_comp : IsCompact (segment ℝ xCheck xHat) := by
    rw [segment_eq_image]; exact isCompact_Icc.image (by fun_prop)
  obtain ⟨z₀, hz₀_seg, hz₀_min⟩ := (hseg_comp.image e.continuous).exists_isMinOn
    ⟨e xCheck, xCheck, left_mem_segment ℝ xCheck xHat, rfl⟩
    (Metric.continuous_infDist_pt UE).continuousOn
  refine ⟨Metric.infDist z₀ UE,
    ((e.toHomeomorph.isClosed_image.mpr hU_closed).notMem_iff_infDist_pos hUE_ne).mp
      fun h ↦ disjoint_left.mp hdisj hz₀_seg h,
    fun x hx ↦ hz₀_min ⟨x, hx, rfl⟩, fun F hF hFdisj x hx y hy ↦ (hz₀_min ⟨x, hx, rfl⟩).trans ?_⟩
  have hyUE : WithLp.toLp 2 y ∈ UE := ⟨y, mem_sUnion.mpr ⟨F, ⟨hF, ⟨y, hy⟩, hFdisj⟩, hy⟩, rfl⟩
  exact (Metric.infDist_le_dist_of_mem hyUE).trans (by rw [dist_eq_norm]; rfl)

section NormOracle
variable (hp : ∀ x, p x = 0 → x = 0)
  (horacle : ∀ x (hx : x ∉ Q₂),
    IsNormCutFeasible Q₂ p (sep x hx) ∧ dualOpt x hx ∈ Q₂ ∧
    (sep x hx).coeff ⬝ᵥ dualOpt x hx = (sep x hx).rhs ∧
    (sep x hx).violation x = (seminormToLp p).dualNorm (seminormToLp_definite hp)
      (WithLp.toLp 2 (dualOpt x hx - x)))
include hp horacle

private lemma normOracle_sep :
    ∀ x (hx : x ∉ Q₂), (sep x hx).ValidFor Q₂ ∧ (sep x hx).Separates x := fun x hx ↦ by
  obtain ⟨hfeas, hxS, -, hviol⟩ := horacle x hx
  have hne : WithLp.toLp 2 (dualOpt x hx - x) ≠ 0 := fun h0 ↦
    hx (sub_eq_zero.mp (congrArg WithLp.ofLp h0) ▸ hxS)
  have hqpos : 0 < (seminormToLp p).dualNorm (seminormToLp_definite hp)
      (WithLp.toLp 2 (dualOpt x hx - x)) :=
    lt_of_le_of_ne (apply_nonneg _ _) fun h0 ↦
      hne (((seminormToLp p).dualNorm_eq_zero_iff (seminormToLp_definite hp) _).mp h0.symm)
  exact ⟨(isNormCutFeasible_def Q₂ p _ ▸ hfeas).1, LinearCut.violation_pos_iff.mp (hviol ▸ hqpos)⟩

/-- Angle and Euclidean-progress bounds for one exterior step under a primal-dual optimal `p`-norm
separation oracle and subgradient angle constant `θmin ∈ (0, π / 2)` for the dual norm. -/
theorem algo_norm_step2_angle_and_progress (hxHat : xHat ∈ Q₂)
    {θmin : ℝ} (hθ : θmin ∈ Ioo (0 : ℝ) (Real.pi / 2))
    (hBoyd : ∀ ⦃x g : EuclideanSpace ℝ n⦄, x ≠ 0 →
      g ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ n))
        (fun z ↦ ((seminormToLp p).dualNorm (seminormToLp_definite hp) z : EReal)) x →
      angle g x ≤ Real.pi / 2 - θmin)
    {i : ℕ} (hi : algoPt Q₂ xHat xCheck sep i ∉ Q₂) :
    let x_i := algoPt Q₂ xHat xCheck sep i
    let x_next := algoPt Q₂ xHat xCheck sep (i + 1)
    let xStar := dualOpt x_i hi
    θmin ≤ angle (WithLp.toLp 2 (x_next - xStar)) (WithLp.toLp 2 (x_i - xStar)) ∧
    angle (WithLp.toLp 2 (x_next - xStar)) (WithLp.toLp 2 (x_i - xStar)) ≤ Real.pi - θmin ∧
    ‖WithLp.toLp 2 (x_i - xStar)‖ * Real.sin θmin ≤ ‖WithLp.toLp 2 (x_next - x_i)‖ := by
  have hsep := normOracle_sep hp horacle
  set x_i := algoPt Q₂ xHat xCheck sep i; set x_next := algoPt Q₂ xHat xCheck sep (i + 1)
  set cut := sep x_i hi; set xStar := dualOpt x_i hi
  obtain ⟨hfeas, hxStarQ, hactStar, hviol⟩ := horacle x_i hi
  set vi : EuclideanSpace ℝ n := WithLp.toLp 2 (x_i - xStar)
  set vnext : EuclideanSpace ℝ n := WithLp.toLp 2 (x_next - xStar)
  set lam : EuclideanSpace ℝ n := WithLp.toLp 2 cut.coeff
  have hvi_ne : vi ≠ 0 := fun h0 ↦ hi (sub_eq_zero.mp (congrArg WithLp.ofLp h0) ▸ hxStarQ)
  have hlam_vi : ⟪lam, vi⟫_ℝ = (seminormToLp p).dualNorm (seminormToLp_definite hp) (-vi) := by
    rw [inner_toLp_eq_dotProduct, dotProduct_sub, hactStar,
      show -vi = WithLp.toLp 2 (xStar - x_i) by ext j; simp [vi],
      ← LinearCut.violation_def, hviol]
  have hang_lam : angle lam vi ≤ Real.pi / 2 - θmin := by
    have h1 := mem_subdifferential_dualNorm_sub_of_minDist (seminormToLp p)
      (seminormToLp_definite hp) (xCheck := WithLp.toLp 2 x_i) (xStar := WithLp.toLp 2 xStar)
      (lamStar := lam) (isNormCutFeasible_def Q₂ p cut ▸ hfeas).2 (by
        rw [show WithLp.toLp 2 x_i - WithLp.toLp 2 xStar = vi by ext j; simp [vi],
          show WithLp.toLp 2 xStar - WithLp.toLp 2 x_i = -vi by ext j; simp [vi]]; exact hlam_vi)
    rw [mem_subdifferential_seminorm_sub_iff,
      show WithLp.toLp 2 xStar - WithLp.toLp 2 x_i = -vi by ext j; simp [vi]] at h1
    have h := hBoyd (neg_ne_zero.mpr hvi_ne) h1; rwa [angle_neg_neg] at h
  have hlam_ne : lam ≠ 0 := fun h0 ↦ (neg_ne_zero.mpr hvi_ne)
    (((seminormToLp p).dualNorm_eq_zero_iff (seminormToLp_definite hp) _).mp
      (by have h := hlam_vi; rw [h0, inner_zero_left] at h; exact h.symm))
  have horth : ⟪lam, vnext⟫_ℝ = 0 := by
    have hact_next : cut.coeff ⬝ᵥ x_next = cut.rhs := by
      change cut.coeff ⬝ᵥ segPt xCheck xHat (algoParam Q₂ xHat xCheck sep (i + 1)) = cut.rhs
      rw [algoParam_succ_of_notMem hi]; exact (algo_step_bounds_at hxHat hsep hi).2.2.2.1
    rw [inner_toLp_eq_dotProduct, dotProduct_sub, hact_next, hactStar, sub_self]
  have hres := angle_and_dist_of_orth_and_acute hθ hlam_ne hvi_ne horth hang_lam
  exact ⟨hres.1, hres.2.1, by
    rw [show WithLp.toLp 2 (x_next - x_i) = vnext - vi by ext j; simp [vnext, vi]]
    exact hres.2.2⟩

/-- Explicit iteration bound for norm-based secondary normalizations given a subgradient angle
constant `θmin ∈ (0, π / 2)` and a positive distance lower bound `dmin` from `[xCheck, xHat]` to
all disjoint faces of `Q₂`. -/
theorem algo_terminates_norm_secondary_of_bounds (hxHat : xHat ∈ Q₂)
    {θmin dmin : ℝ} (hθ : θmin ∈ Ioo (0 : ℝ) (Real.pi / 2)) (hd : 0 < dmin)
    (hBoyd : ∀ ⦃x g : EuclideanSpace ℝ n⦄, x ≠ 0 →
      g ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ n))
        (fun z ↦ ((seminormToLp p).dualNorm (seminormToLp_definite hp) z : EReal)) x →
      angle g x ≤ Real.pi / 2 - θmin)
    (hDist : ∀ F, IsFace Q₂ F → Disjoint F (segment ℝ xCheck xHat) →
      ∀ x ∈ segment ℝ xCheck xHat, ∀ y ∈ F, dmin ≤ ‖WithLp.toLp 2 (x - y)‖) :
    ∃ N ≤ Nat.ceil (‖WithLp.toLp 2 (xHat - xCheck)‖ / (dmin * Real.sin θmin)) + 1,
      algoPt Q₂ xHat xCheck sep N ∈ Q₂ := by
  have hsep := normOracle_sep hp horacle
  set B : ℕ := Nat.ceil (‖WithLp.toLp 2 (xHat - xCheck)‖ / (dmin * Real.sin θmin)) + 1
  have hsin_pos := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  by_contra hnone; push Not at hnone
  have hstep : ∀ k < B, dmin * Real.sin θmin ≤
      (algoParam Q₂ xHat xCheck sep (k + 1) - algoParam Q₂ xHat xCheck sep k) *
        ‖WithLp.toLp 2 (xHat - xCheck)‖ := fun k hk ↦ by
    have hk_not := hnone k hk.le
    set Fk := contactFace Q₂ (sep (algoPt Q₂ xHat xCheck sep k) hk_not)
    have hFk_disj : Disjoint Fk (segment ℝ xCheck xHat) :=
      disjoint_iff_inter_eq_empty.mpr <| by_contra fun hne ↦ hnone (k + 1) hk
        (mem_contactFace_iff.mp
          (algo_norm_step1_hits_face hxHat hsep hk_not (nonempty_iff_ne_empty.mpr hne))).1
    have hd_le := hDist Fk (contactFace_isFace (hsep _ hk_not).1) hFk_disj _
      (algoPt_mem_segment hxHat hsep xCheck k) _
      (mem_contactFace_iff.mpr ⟨(horacle _ hk_not).2.1, (horacle _ hk_not).2.2.1⟩)
    have hprog := (algo_norm_step2_angle_and_progress hp horacle hxHat hθ hBoyd hk_not).2.2
    rw [show WithLp.toLp 2 (algoPt Q₂ xHat xCheck sep (k + 1) - algoPt Q₂ xHat xCheck sep k) =
        (algoParam Q₂ xHat xCheck sep (k + 1) - algoParam Q₂ xHat xCheck sep k) •
          WithLp.toLp 2 (xHat - xCheck) by rw [algoPt_apply, algoPt_apply, segPt_sub_segPt]; rfl,
      norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr
        (algoParam_mono hxHat hsep xCheck (Nat.le_succ k)))] at hprog
    exact (mul_le_mul_of_nonneg_right hd_le hsin_pos.le).trans hprog
  have hsum_le : (B : ℝ) * (dmin * Real.sin θmin) ≤ ‖WithLp.toLp 2 (xHat - xCheck)‖ := by
    have h1 := Finset.sum_le_sum fun k (hk : k ∈ Finset.range B) ↦
      hstep k (Finset.mem_range.mp hk)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.sum_mul,
      Finset.sum_range_sub (algoParam Q₂ xHat xCheck sep), algoParam_zero, sub_zero] at h1
    exact h1.trans (mul_le_of_le_one_left (norm_nonneg _)
      (algoParam_mem_Icc hxHat hsep xCheck B).2)
  have hdiv := (le_div_iff₀ (mul_pos hd hsin_pos)).mpr hsum_le
  have hceil := Nat.le_ceil (‖WithLp.toLp 2 (xHat - xCheck)‖ / (dmin * Real.sin θmin))
  have hBcast : (B : ℝ) =
      (Nat.ceil (‖WithLp.toLp 2 (xHat - xCheck)‖ / (dmin * Real.sin θmin)) : ℝ) + 1 := by simp [B]
  linarith

/-- Finite convergence for any norm-based secondary normalization on a compact convex polyhedron
`Q₂` and definite seminorm `p`, with an explicit iteration bound in terms of the subgradient angle
constant `θmin` and face distance `dmin`. -/
theorem algo_terminates_norm_secondary (hQ₂ : IsCompactPolyhedron Q₂) (hxHat : xHat ∈ Q₂) :
    ∃ θmin ∈ Ioo (0 : ℝ) (Real.pi / 2), ∃ dmin : ℝ, 0 < dmin ∧
      (∀ F, IsFace Q₂ F → Disjoint F (segment ℝ xCheck xHat) →
        ∀ x ∈ segment ℝ xCheck xHat, ∀ y ∈ F, dmin ≤ ‖WithLp.toLp 2 (x - y)‖) ∧
      ∃ N ≤ Nat.ceil (‖WithLp.toLp 2 (xHat - xCheck)‖ / (dmin * Real.sin θmin)) + 1,
        algoPt Q₂ xHat xCheck sep N ∈ Q₂ := by
  set hpLp := seminormToLp_definite hp
  obtain ⟨θmin, hθ, hBoyd⟩ := boyd_lemma2_angle_repaired ((seminormToLp p).dualNorm hpLp)
    fun y hy ↦ ((seminormToLp p).dualNorm_eq_zero_iff hpLp y).mp hy
  set S := {F : Set (n → ℝ) | IsFace Q₂ F ∧ F.Nonempty ∧ Disjoint F (segment ℝ xCheck xHat)}
  obtain ⟨dmin, hd_pos, hDist⟩ : ∃ dmin : ℝ, 0 < dmin ∧
      ∀ F, IsFace Q₂ F → Disjoint F (segment ℝ xCheck xHat) →
        ∀ x ∈ segment ℝ xCheck xHat, ∀ y ∈ F, dmin ≤ ‖WithLp.toLp 2 (x - y)‖ := by
    rcases S.eq_empty_or_nonempty with hS_empty | hS_ne
    · exact ⟨1, zero_lt_one, fun F hF hFdisj _ _ y hyF ↦ by
        have hmem : F ∈ S := ⟨hF, ⟨y, hyF⟩, hFdisj⟩; rw [hS_empty] at hmem; exact hmem.elim⟩
    · obtain ⟨dmin, hd_pos, -, hDist⟩ := exists_minDist_disjoint_faces hQ₂ xCheck xHat hS_ne
      exact ⟨dmin, hd_pos, hDist⟩
  obtain ⟨N, hNle, hNmem⟩ :=
    algo_terminates_norm_secondary_of_bounds hp horacle hxHat hθ hd_pos hBoyd hDist
  exact ⟨θmin, hθ, dmin, hd_pos, hDist, N, hNle, hNmem⟩

/-- End-to-end directional optimality for norm-based secondary normalizations: when `xCheck ∉ Q₂`,
the first iterate `N ≥ 1` entering `Q₂` satisfies the explicit geometric iteration bound and
rescaling its final cut yields a directionally optimal separating cut at `xCheck`. -/
theorem algo_norm_secondary_yields_dirNorm_optimal (hQ₂ : IsCompactPolyhedron Q₂)
    (hxHat : xHat ∈ Q₂) (hxCheck : xCheck ∉ Q₂) :
    ∃ θmin ∈ Ioo (0 : ℝ) (Real.pi / 2), ∃ dmin : ℝ, 0 < dmin ∧
      ∃ N : ℕ, 1 ≤ N ∧
        N ≤ Nat.ceil (‖WithLp.toLp 2 (xHat - xCheck)‖ / (dmin * Real.sin θmin)) + 1 ∧
        ∃ hprev : algoPt Q₂ xHat xCheck sep (N - 1) ∉ Q₂,
          let cut := sep (algoPt Q₂ xHat xCheck sep (N - 1)) hprev
          let d := |(xHat - xCheck) ⬝ᵥ cut.coeff|
          let cutNorm : LinearCut n := ⟨d⁻¹ • cut.coeff, d⁻¹ * cut.rhs⟩
          algoPt Q₂ xHat xCheck sep N ∈ Q₂ ∧
          IsDirNormCutFeasible Q₂ xHat xCheck cutNorm ∧ cutNorm.Separates xCheck ∧
          ∀ c, IsDirNormCutFeasible Q₂ xHat xCheck c → sepObj xCheck c ≤ sepObj xCheck cutNorm := by
  classical
  obtain ⟨θmin, hθ, dmin, hd_pos, -, M, hMle, hMmem⟩ :=
    algo_terminates_norm_secondary hp horacle hQ₂ hxHat
  have hex : ∃ k : ℕ, algoPt Q₂ xHat xCheck sep k ∈ Q₂ := ⟨M, hMmem⟩
  let N := Nat.find hex
  have hNmem : algoPt Q₂ xHat xCheck sep N ∈ Q₂ := Nat.find_spec hex
  have hNle : N ≤ Nat.ceil (‖WithLp.toLp 2 (xHat - xCheck)‖ / (dmin * Real.sin θmin)) + 1 :=
    (Nat.find_min' hex hMmem).trans hMle
  have hNpos : 1 ≤ N := Nat.pos_of_ne_zero fun h0 ↦
    hxCheck (by rwa [h0, algoPt_zero] at hNmem)
  have hprev : algoPt Q₂ xHat xCheck sep (N - 1) ∉ Q₂ :=
    Nat.find_min hex (Nat.sub_lt hNpos zero_lt_one)
  have hopt := algo_stop_optimality hxHat (normOracle_sep hp horacle) hNpos hprev hNmem
  exact ⟨θmin, hθ, dmin, hd_pos, N, hNpos, hNle, hprev, hNmem,
    hopt.2.2.2.1, hopt.2.2.2.2.1, hopt.2.2.2.2.2.2⟩
end NormOracle

end NormSecondary

end Papers.arxiv_2303_15573

end

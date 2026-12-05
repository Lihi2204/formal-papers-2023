module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifan Shi, Li Shen, Kang Wei, Yan Sun, Bo
   Yuan, Xueqian Wang, Dacheng Tao, "Improving the Model Consistency of Decentralized Federated
   Learning", arXiv:2302.04083 (v1), https://arxiv.org/abs/2302.04083. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2302_04083.Assumptions

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Genuine-Carrier Counterexamples to Literal Printed Claims

Concrete counterexamples on the canonical Euclidean, graph, gossip-matrix, and probability-measure
carriers demonstrating where literal printed formulas in `arXiv:2302.04083v1` (*Improving the Model
Consistency of Decentralized Federated Learning*) fail under all standing paper assumptions,
motivating the sharp repairs documented in `Papers/arxiv_2302_04083/README.md`
(`## Formalization Notes`).

## Main declarations

* `Papers.arxiv_2302_04083.counterexample_printed_two_point_variance`: disproof of the two-point
  variance condition `HasPrintedTwoPointVariance` on `F_i(x; ξ) = ‖x‖^2 / 2`.
* `Papers.arxiv_2302_04083.counterexample_unaveraged_perturbed_variance`: disproof of the
  unaveraged per-client perturbed-gradient bound `‖∇ f_i(x + δ_i) - ∇ f(x + δ)‖^2 ≤ 3 σ_g^2 +
  6 L^2 ρ^2`.
* `Papers.arxiv_2302_04083.counterexample_normalized_sam_drift`: disproof of the normalized SAM
  perturbation drift bound `(1 / m) ∑_i ‖δ_{i,k} - δ‖^2 ≤ 2 K^2 β^2 η^2 ρ^2`.
* `Papers.arxiv_2302_04083.counterexample_local_drift_sigma_g_distinct_points`: disproof of the
  local inner-loop drift bound when client initializations `x^t(i)` differ across clients.
* `Papers.arxiv_2302_04083.counterexample_consensus_unbounded_eta`: disproof of the consensus
  bounds without consensus initialization `IsConsensusInit x₀` for both single and multiple gossip
  steps on a two-node gossip matrix with explicit spectral parameter `1 - 2 p`.
* `Papers.arxiv_2302_04083.counterexample_printed_theorem_convergence`: invariant-polytope
  disproof of the literal printed convergence inequality under consensus initialization `x₀ = 0`
  when `1 - λ = η`.
* `Papers.arxiv_2302_04083.counterexample_printed_corollary_sam_rate`: stationary trigonometric
  family with `ρ_T = 1 / √T` refuting the `O(1 / T^{3/2})` perturbation term in the printed
  rate corollaries.

## Source correspondence

Counterexamples corresponding to `main.tex` (`arXiv:2302.04083v1`):

* Assumption `\label{Bounded_variance}` (`main.tex:370`):
  `counterexample_printed_two_point_variance`.
* Lemma `\label{lemma:sigmag}` (`main.tex:784-789`):
  `counterexample_unaveraged_perturbed_variance`.
* Lemma `\label{lemma:deltadrift}` (`main.tex:790-796`):
  `counterexample_normalized_sam_drift`.
* Lemma `\label{y_x_delta}` (`main.tex:799-807`):
  `counterexample_local_drift_sigma_g_distinct_points`.
* Lemmas `\label{bounded_e_x}` and `\label{bounded_e_x_MG}` (`main.tex:854-925`):
  `counterexample_consensus_unbounded_eta`.
* Theorem `\label{th:conve_DFedSAM}` (`main.tex:382-407`):
  `counterexample_printed_theorem_convergence`.
* Corollaries `\label{proc:DFedSAM}` and `\label{co:mgs}` (`main.tex:412-423, 478-488`):
  `counterexample_printed_corollary_sam_rate`.

## Formalization notes

Each theorem in this module provides the formal counterexample accompanying the corresponding entry
in `Papers/arxiv_2302_04083/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2302_04083

open Filter MeasureTheory Metric Set
open scoped Matrix RealInnerProductSpace Topology

/-! ### 1. One-dimensional Euclidean calculus and Dirac-measure helpers -/

private abbrev E1 := EuclideanSpace ℝ (Fin 1)

private def e0 : E1 := EuclideanSpace.single 0 1

@[simp]
private theorem e0_ofLp : e0.ofLp 0 = 1 := by simp [e0]

private theorem eq_ofLp_smul_e0 (x : E1) : x = (x.ofLp 0) • e0 := by
  ext i; fin_cases i; simp [e0]

private theorem ofLp_smul_e0 (c : ℝ) : (c • e0).ofLp 0 = c := by simp [e0]

private theorem norm_smul_e0 (c : ℝ) : ‖c • e0‖ = |c| := by
  have he0 : ‖e0‖ = 1 := by simp [e0]
  rw [norm_smul, he0, mul_one, Real.norm_eq_abs]

private theorem norm_eq_abs_ofLp (x : E1) : ‖x‖ = |x.ofLp 0| := by
  conv_lhs => rw [eq_ofLp_smul_e0 x]
  exact norm_smul_e0 (x.ofLp 0)

private theorem norm_sq_eq_ofLp_sq (x : E1) : ‖x‖ ^ 2 = (x.ofLp 0) ^ 2 := by
  rw [norm_eq_abs_ofLp, sq_abs]

private theorem samPerturbation_smul_e0_pos (ρ : ℝ) {c : ℝ} (hc : 0 < c) :
    samPerturbation ρ (c • e0) = ρ • e0 := by
  rw [samPerturbation_def, norm_smul_e0, abs_of_pos hc, smul_smul, div_mul_cancel₀ _ hc.ne']

private theorem samPerturbation_smul_e0_neg (ρ : ℝ) {c : ℝ} (hc : c < 0) :
    samPerturbation ρ (c • e0) = (-ρ) • e0 := by
  rw [samPerturbation_def, norm_smul_e0, abs_of_neg hc, smul_smul]
  congr 1
  have hc0 : c ≠ 0 := hc.ne
  field_simp [hc0]

private theorem hasGradientAt_1d {φ φ' : ℝ → ℝ} (hφ : ∀ u : ℝ, HasDerivAt φ (φ' u) u) (x : E1) :
    HasGradientAt (fun y : E1 ↦ φ (y.ofLp 0)) (φ' (x.ofLp 0) • e0) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let L0 : E1 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  have hproj : HasFDerivAt (fun y : E1 ↦ y.ofLp 0) L0 x :=
    (L0.hasFDerivAt (x := x)).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by simp [L0])
  refine ((hφ (x.ofLp 0)).comp_hasFDerivAt x hproj).congr_fderiv ?_
  ext v
  simp [L0, e0, EuclideanSpace.inner_single_left]

private theorem differentiable_1d {φ φ' : ℝ → ℝ} (hφ : ∀ u : ℝ, HasDerivAt φ (φ' u) u) :
    Differentiable ℝ (fun y : E1 ↦ φ (y.ofLp 0)) :=
  fun x ↦ (hasGradientAt_1d hφ x).differentiableAt

private theorem gradient_1d {φ φ' : ℝ → ℝ} (hφ : ∀ u : ℝ, HasDerivAt φ (φ' u) u) (x : E1) :
    gradient (fun y : E1 ↦ φ (y.ofLp 0)) x = φ' (x.ofLp 0) • e0 :=
  (hasGradientAt_1d hφ x).gradient

private theorem gradient_zero_1d (x : E1) : gradient (0 : E1 → ℝ) x = 0 := by
  have h : (0 : E1 → ℝ) = fun _ : E1 ↦ (0 : ℝ) := rfl
  rw [h, gradient_1d (fun u ↦ hasDerivAt_const u (0 : ℝ)) x, zero_smul]

private theorem isLipschitzSmooth_1d {m : ℕ} {φ φ' : Fin m → ℝ → ℝ} {L : ℝ}
    (hL : 0 ≤ L) (hderiv : ∀ (i : Fin m) (u : ℝ), HasDerivAt (φ i) (φ' i u) u)
    (hlip : ∀ (i : Fin m) (u v : ℝ), |φ' i u - φ' i v| ≤ L * |u - v|) :
    IsLipschitzSmooth (fun i (x : E1) ↦ φ i (x.ofLp 0)) L := by
  rw [isLipschitzSmooth_iff]
  refine ⟨hL, fun i ↦ differentiable_1d (hderiv i), fun i x y ↦ ?_⟩
  rw [gradient_1d (hderiv i) x, gradient_1d (hderiv i) y, ← sub_smul, norm_smul_e0]
  have hxy : ‖x - y‖ = |x.ofLp 0 - y.ofLp 0| := by rw [norm_eq_abs_ofLp]; rfl
  rw [hxy]
  exact hlip i (x.ofLp 0) (y.ofLp 0)

private theorem isSampleLipschitzSmooth_const_1d {m : ℕ} {φ φ' : Fin m → ℝ → ℝ} {L : ℝ}
    (hL : 0 ≤ L) (hderiv : ∀ (i : Fin m) (u : ℝ), HasDerivAt (φ i) (φ' i u) u)
    (hlip : ∀ (i : Fin m) (u v : ℝ), |φ' i u - φ' i v| ≤ L * |u - v|) :
    IsSampleLipschitzSmooth (fun i (x : E1) (_ : Unit) ↦ φ i (x.ofLp 0)) L := by
  have hs := isLipschitzSmooth_iff.mp (isLipschitzSmooth_1d hL hderiv hlip)
  rw [isSampleLipschitzSmooth_iff]
  refine ⟨hL, fun i _ ↦ hs.2.1 i, fun i _ x y ↦ ?_⟩
  simpa [sampleGrad_def] using hs.2.2 i x y

private theorem localObj_dirac_1d {m : ℕ} (φ : Fin m → ℝ → ℝ) :
    localObj (fun _ : Fin m ↦ Measure.dirac ())
      (fun i (x : E1) (_ : Unit) ↦ φ i (x.ofLp 0)) =
      fun i (x : E1) ↦ φ i (x.ofLp 0) := by
  ext i x; simp [localObj_apply]

private theorem hasBoundedVariance_dirac_1d {m : ℕ} {φ φ' : Fin m → ℝ → ℝ} {σ_g : ℝ}
    (hderiv : ∀ (i : Fin m) (u : ℝ), HasDerivAt (φ i) (φ' i u) u)
    (hvar : HasBoundedGlobalVariance (fun i (x : E1) ↦ φ i (x.ofLp 0)) σ_g) :
    HasBoundedVariance (fun _ : Fin m ↦ Measure.dirac ())
      (fun i (x : E1) (_ : Unit) ↦ φ i (x.ofLp 0)) 0 σ_g := by
  let 𝒟 : Fin m → Measure Unit := fun _ ↦ Measure.dirac ()
  let F : Fin m → E1 → Unit → ℝ := fun i x _ ↦ φ i (x.ofLp 0)
  have hloc : localObj 𝒟 F = fun i (x : E1) ↦ φ i (x.ofLp 0) := localObj_dirac_1d φ
  have hvar0 : 0 ≤ σ_g := (hasBoundedGlobalVariance_iff.mp hvar).1
  rw [hasBoundedVariance_iff]
  refine ⟨le_rfl, hvar0, fun _ _ ↦ measurable_const,
    fun _ _ ↦ integrable_dirac (by simp),
    fun i ↦ by rw [hloc]; exact differentiable_1d (hderiv i),
    fun i x ↦ ⟨integrable_dirac (by simp), ?_⟩,
    fun i x ↦ ⟨integrable_dirac (by simp), ?_⟩,
    by rwa [hloc]⟩
  · rw [integral_dirac, hloc, sampleGrad_def]
  · rw [integral_dirac, hloc, sampleGrad_def]; simp

/-! ### 2. Smooth clamped-slope Huber potential and compactly-supported bump -/

private def clampSlope (u : ℝ) : ℝ := max (-1) (min 1 u)

private def clampPotential (u : ℝ) : ℝ :=
  if u ≤ -1 then -u - 1 / 2 else if u ≤ 1 then u ^ 2 / 2 else u - 1 / 2

private theorem clampSlope_of_le_neg_one {u : ℝ} (hu : u ≤ -1) : clampSlope u = -1 := by
  rw [clampSlope, min_eq_right (by linarith), max_eq_left hu]

private theorem clampSlope_of_mem_Icc {u : ℝ} (h1 : -1 ≤ u) (h2 : u ≤ 1) : clampSlope u = u := by
  rw [clampSlope, min_eq_right h2, max_eq_right h1]

private theorem clampSlope_of_one_le {u : ℝ} (hu : 1 ≤ u) : clampSlope u = 1 := by
  rw [clampSlope, min_eq_left hu, max_eq_right (by linarith)]

private theorem abs_clampSlope_le (u : ℝ) : |clampSlope u| ≤ 1 := by
  rw [abs_le]
  exact ⟨le_max_left (-1) (min 1 u), max_le (by norm_num) (min_le_left 1 u)⟩

private theorem clampSlope_mono : Monotone clampSlope :=
  fun _ _ huv ↦ max_le_max_left (-1) (min_le_min_left 1 huv)

private theorem abs_clampSlope_sub_le (u v : ℝ) : |clampSlope u - clampSlope v| ≤ |u - v| := by
  have haux : ∀ a b : ℝ, a ≤ b → |clampSlope a - clampSlope b| ≤ |a - b| := by
    intro a b hab
    rw [abs_of_nonpos (sub_nonpos.mpr hab), neg_sub, abs_le]
    constructor <;> simp only [clampSlope, max_def, min_def] <;> split_ifs <;> linarith
  rcases le_total u v with huv | hvu
  · exact haux u v huv
  · rw [abs_sub_comm, abs_sub_comm u v]; exact haux v u hvu

private theorem hasDerivAt_clampPotential (u : ℝ) :
    HasDerivAt clampPotential (clampSlope u) u := by
  have hleft : ∀ x ∈ Iic (-1 : ℝ), HasDerivWithinAt clampPotential (-1) (Iic (-1)) x := by
    intro x hx
    have hbase : HasDerivWithinAt (fun t : ℝ ↦ -t - 1 / 2) (-1) (Iic (-1)) x := by
      simpa using ((hasDerivAt_id x).neg.sub_const (1 / 2 : ℝ)).hasDerivWithinAt
    exact hbase.congr (fun t ht ↦ by simp [clampPotential, mem_Iic.mp ht])
      (by simp [clampPotential, mem_Iic.mp hx])
  have hmid : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivWithinAt clampPotential x (Icc (-1) 1) x := by
    intro x hx
    have hbase : HasDerivWithinAt (fun t : ℝ ↦ t ^ 2 / 2) x (Icc (-1) 1) x :=
      (((hasDerivAt_pow 2 x).div_const (2 : ℝ)).hasDerivWithinAt).congr_deriv (by ring)
    refine hbase.congr (fun t ht ↦ ?_) ?_
    · rcases eq_or_lt_of_le ht.1 with rfl | hgt
      · norm_num [clampPotential]
      · simp [clampPotential, not_le.mpr hgt, ht.2]
    · rcases eq_or_lt_of_le hx.1 with rfl | hgt
      · norm_num [clampPotential]
      · simp [clampPotential, not_le.mpr hgt, hx.2]
  have hright : ∀ x ∈ Ici (1 : ℝ), HasDerivWithinAt clampPotential 1 (Ici 1) x := by
    intro x hx
    have hbase : HasDerivWithinAt (fun t : ℝ ↦ t - 1 / 2) 1 (Ici 1) x := by
      simpa using ((hasDerivAt_id x).sub_const (1 / 2 : ℝ)).hasDerivWithinAt
    refine hbase.congr (fun t ht ↦ ?_) ?_
    · rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | hgt
      · norm_num [clampPotential]
      · simp [clampPotential, show ¬ t ≤ -1 by linarith, not_le.mpr hgt]
    · rcases eq_or_lt_of_le (mem_Ici.mp hx) with rfl | hgt
      · norm_num [clampPotential]
      · simp [clampPotential, show ¬ x ≤ -1 by linarith, not_le.mpr hgt]
  rcases lt_trichotomy u (-1) with hlt | rfl | hgt
  · rw [clampSlope_of_le_neg_one hlt.le]
    exact (hleft u hlt.le).hasDerivAt (Iic_mem_nhds hlt)
  · rw [clampSlope_of_le_neg_one le_rfl]
    have hunion : Iic (-1 : ℝ) ∪ Icc (-1) 1 = Iic 1 := by
      ext t; simp only [mem_union, mem_Iic, mem_Icc]; constructor <;> intro h
      · rcases h with h | h <;> linarith
      · by_cases ht : t ≤ -1
        · exact Or.inl ht
        · exact Or.inr ⟨by linarith, h⟩
    have hd := (hleft (-1) le_rfl).union (by simpa using hmid (-1) ⟨le_rfl, by norm_num⟩)
    rw [hunion] at hd
    exact hd.hasDerivAt (Iic_mem_nhds (by norm_num))
  · rcases lt_trichotomy u 1 with hlt1 | rfl | hgt1
    · rw [clampSlope_of_mem_Icc hgt.le hlt1.le]
      exact (hmid u ⟨hgt.le, hlt1.le⟩).hasDerivAt (Icc_mem_nhds hgt hlt1)
    · rw [clampSlope_of_one_le le_rfl]
      have hunion : Icc (-1 : ℝ) 1 ∪ Ici 1 = Ici (-1) := by
        ext t; simp only [mem_union, mem_Icc, mem_Ici]; constructor <;> intro h
        · rcases h with h | h <;> linarith
        · by_cases ht : t ≤ 1
          · exact Or.inl ⟨h, ht⟩
          · exact Or.inr (by linarith)
      have hd := (hmid 1 ⟨by norm_num, le_rfl⟩).union (hright 1 le_rfl)
      rw [hunion] at hd
      exact hd.hasDerivAt (Ici_mem_nhds (by norm_num))
    · rw [clampSlope_of_one_le hgt1.le]
      exact (hright u hgt1.le).hasDerivAt (Ici_mem_nhds hgt1)

private theorem hasDerivAt_comp_shift {g g' : ℝ → ℝ} (hg : ∀ w : ℝ, HasDerivAt g (g' w) w)
    (b u : ℝ) : HasDerivAt (fun t : ℝ ↦ g (t + b)) (g' (u + b)) u :=
  ((hg (u + b)).scomp u ((hasDerivAt_id' u).add_const b)).congr_deriv (one_smul ℝ _)

private theorem hasDerivAt_quad_shift (c u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (t - c) ^ 2 / 2) (u - c) u := by
  have hp := (((hasDerivAt_id' u).sub_const c).pow 2).div_const (2 : ℝ)
  exact hp.congr_deriv (by dsimp; ring)

private theorem hasDerivAt_quad_clamp (c a b u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (t - c) ^ 2 / 2 + a * clampPotential (t + b))
      ((u - c) + a * clampSlope (u + b)) u :=
  (hasDerivAt_quad_shift c u).add
    ((hasDerivAt_comp_shift hasDerivAt_clampPotential b u).const_mul a)

private theorem abs_quad_clamp_sub_le (c a b u v : ℝ) :
    |((u - c) + a * clampSlope (u + b)) - ((v - c) + a * clampSlope (v + b))| ≤
      (1 + |a|) * |u - v| := by
  have hc : |clampSlope (u + b) - clampSlope (v + b)| ≤ |u - v| := by
    simpa [add_sub_add_right_eq_sub] using abs_clampSlope_sub_le (u + b) (v + b)
  calc |((u - c) + a * clampSlope (u + b)) - ((v - c) + a * clampSlope (v + b))|
      = |(u - v) + a * (clampSlope (u + b) - clampSlope (v + b))| := by ring_nf
    _ ≤ |u - v| + |a * (clampSlope (u + b) - clampSlope (v + b))| := abs_add_le _ _
    _ = |u - v| + |a| * |clampSlope (u + b) - clampSlope (v + b)| := by rw [abs_mul]
    _ ≤ |u - v| + |a| * |u - v| :=
        add_le_add_right (mul_le_mul_of_nonneg_left hc (abs_nonneg a)) _
    _ = (1 + |a|) * |u - v| := by ring

private def bumpSlope (u : ℝ) : ℝ := clampSlope (u + 1) - clampSlope u

private def bumpPotential (u : ℝ) : ℝ := clampPotential (u + 1) - clampPotential u

private theorem hasDerivAt_bumpPotential (u : ℝ) :
    HasDerivAt bumpPotential (bumpSlope u) u :=
  (hasDerivAt_comp_shift hasDerivAt_clampPotential 1 u).sub (hasDerivAt_clampPotential u)

private theorem bumpSlope_zero : bumpSlope 0 = 1 := by
  rw [bumpSlope, zero_add, clampSlope_of_one_le le_rfl,
    clampSlope_of_mem_Icc (by norm_num) (by norm_num)]
  norm_num

private theorem bumpSlope_nonneg (u : ℝ) : 0 ≤ bumpSlope u :=
  sub_nonneg.mpr (clampSlope_mono (by linarith))

private theorem bumpSlope_le_one (u : ℝ) : bumpSlope u ≤ 1 := by
  rw [bumpSlope]
  have h := abs_clampSlope_sub_le (u + 1) u
  have habs := le_abs_self (clampSlope (u + 1) - clampSlope u)
  have hdiff : |(u + 1) - u| = 1 := by rw [add_sub_cancel_left]; norm_num
  linarith

private theorem abs_bumpSlope_sub_le (u v : ℝ) : |bumpSlope u - bumpSlope v| ≤ |u - v| := by
  have haux : ∀ a b : ℝ, a ≤ b → |bumpSlope a - bumpSlope b| ≤ |a - b| := by
    intro a b hab
    rw [abs_of_nonpos (sub_nonpos.mpr hab), neg_sub, abs_le]
    constructor <;> simp only [bumpSlope, clampSlope, max_def, min_def] <;> split_ifs <;> linarith
  rcases le_total u v with huv | hvu
  · exact haux u v huv
  · rw [abs_sub_comm, abs_sub_comm u v]; exact haux v u hvu

private theorem bumpSlope_eq_zero_of_outside {u : ℝ} (hu : u ≤ -2 ∨ 1 ≤ u) :
    bumpSlope u = 0 := by
  rcases hu with hle | hge
  · rw [bumpSlope, clampSlope_of_le_neg_one (by linarith), clampSlope_of_le_neg_one (by linarith),
      sub_self]
  · rw [bumpSlope, clampSlope_of_one_le (by linarith), clampSlope_of_one_le hge, sub_self]

private theorem sum_range_two_mul {M : Type*} [AddCommMonoid M] (g : ℕ → M) (n : ℕ) :
    ∑ k ∈ Finset.range (2 * n), g k = ∑ r ∈ Finset.range n, (g (2 * r) + g (2 * r + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ,
      add_assoc]

/-! ### 3. Two-node gossip matrix and exact spectral parameter -/

private def twoNodeGossip (p : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 - p else p

private theorem isGossipMatrix_twoNodeGossip {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    IsGossipMatrix (SimpleGraph.completeGraph (Fin 2)) (twoNodeGossip p) := by
  rw [isGossipMatrix_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [twoNodeGossip] <;> constructor <;> linarith
  · intro i j
    refine ⟨fun h ↦ (h.2 (by simpa [SimpleGraph.completeGraph] using h.1)).elim, fun _ ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> simp [twoNodeGossip] <;> linarith
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [twoNodeGossip]
  · intro v
    constructor
    · intro hv
      have h0 := congr_fun hv 0
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, twoNodeGossip] at h0
      have heq : v 0 = v 1 := by nlinarith
      refine ⟨v 0, ?_⟩
      ext i; fin_cases i <;> simp [heq]
    · rintro ⟨c, rfl⟩
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, twoNodeGossip]
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x ↦ ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [twoNodeGossip]
    · simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, twoNodeGossip]
      nlinarith [sq_nonneg (x 0 - x 1)]
  · rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx ↦ ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [twoNodeGossip]
    · have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
        by_contra h
        push Not at h
        apply hx
        ext i; fin_cases i <;> simp [h]
      have hsq_pos : 0 < x 0 ^ 2 + x 1 ^ 2 := by
        rcases hne with h0 | h1
        · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (sq_nonneg _)
        · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1)
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, twoNodeGossip]
      nlinarith [sq_nonneg (x 0 + x 1)]

private theorem spectralParam_twoNodeGossip {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    spectralParam (isGossipMatrix_twoNodeGossip hp0 hp1) = 1 - 2 * p := by
  set hW := isGossipMatrix_twoNodeGossip hp0 hp1
  let j0 : Fin (Fintype.card (Fin 2)) := ⟨0, by simp⟩
  let j1 : Fin (Fintype.card (Fin 2)) := ⟨1, by simp⟩
  have hj_ne : j0 ≠ j1 := by simp [j0, j1]
  have huniv : (Finset.univ : Finset (Fin (Fintype.card (Fin 2)))) = {j0, j1} := by
    ext k
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff, Fin.ext_iff,
      j0, j1]
    have hk := k.isLt
    simp only [Fintype.card_fin] at hk
    omega
  let eqv := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 2)))).symm
  have htr : hW.isHermitian.eigenvalues₀ j0 + hW.isHermitian.eigenvalues₀ j1 = 2 - 2 * p := by
    have h1 := hW.isHermitian.trace_eq_sum_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, id_eq] at h1
    have h2 : (∑ i : Fin 2, hW.isHermitian.eigenvalues i) =
        ∑ j : Fin (Fintype.card (Fin 2)), hW.isHermitian.eigenvalues₀ j :=
      Equiv.sum_comp eqv hW.isHermitian.eigenvalues₀
    rw [huniv, Finset.sum_pair hj_ne] at h2
    have h3 : (twoNodeGossip p).trace = 2 - 2 * p := by
      simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, twoNodeGossip, Matrix.of_apply,
        ↓reduceIte]
      ring
    linarith
  have hdet : hW.isHermitian.eigenvalues₀ j0 * hW.isHermitian.eigenvalues₀ j1 = 1 - 2 * p := by
    have h1 := hW.isHermitian.det_eq_prod_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, id_eq] at h1
    have h2 : (∏ i : Fin 2, hW.isHermitian.eigenvalues i) =
        ∏ j : Fin (Fintype.card (Fin 2)), hW.isHermitian.eigenvalues₀ j :=
      Equiv.prod_comp eqv hW.isHermitian.eigenvalues₀
    rw [huniv, Finset.prod_pair hj_ne] at h2
    have h3 : (twoNodeGossip p).det = 1 - 2 * p := by
      rw [Matrix.det_fin_two]
      simp only [twoNodeGossip, Matrix.of_apply, ↓reduceIte, Fin.isValue, zero_ne_one, one_ne_zero]
      ring
    linarith
  have hanti : hW.isHermitian.eigenvalues₀ j1 ≤ hW.isHermitian.eigenvalues₀ j0 :=
    hW.isHermitian.eigenvalues₀_antitone (by simp [j0, j1])
  have hprod_zero :
      (hW.isHermitian.eigenvalues₀ j0 - 1) * (hW.isHermitian.eigenvalues₀ j1 - 1) = 0 := by
    linarith
  have he1 : hW.isHermitian.eigenvalues₀ j1 = 1 - 2 * p := by
    rcases mul_eq_zero.mp hprod_zero with h0 | h1 <;> linarith
  rw [spectralParam_def]
  split_ifs with h2
  · change max |hW.isHermitian.eigenvalues₀ j1| |hW.isHermitian.eigenvalues₀ j1| = 1 - 2 * p
    rw [max_self, he1, abs_of_pos (by linarith)]
  · omega

/-! ### 4. Public counterexample theorems -/

/-- The literal two-point variance inequality `HasPrintedTwoPointVariance` fails for every `σ_l`
even on the deterministic quadratic objective `F_i(x; ξ) = ‖x‖^2 / 2`, which satisfies samplewise
`1`-Lipschitz smoothness, zero single-point variance, and lower boundedness by `0`. -/
theorem counterexample_printed_two_point_variance :
    let 𝒟 : Fin 2 → Measure Unit := fun _ ↦ Measure.dirac ()
    let F : Fin 2 → EuclideanSpace ℝ (Fin 1) → Unit → ℝ := fun _ x _ ↦ ‖x‖ ^ 2 / 2
    (∀ i : Fin 2, IsProbabilityMeasure (𝒟 i)) ∧
    IsSampleLipschitzSmooth F 1 ∧
    IsLipschitzSmooth (localObj 𝒟 F) 1 ∧
    HasBoundedVariance 𝒟 F 0 0 ∧
    IsLowerBoundedBy (globalObj 𝒟 F) 0 ∧
    ∀ σ_l : ℝ, ¬ HasPrintedTwoPointVariance 𝒟 F σ_l := by
  intro 𝒟 F
  have hF_eq : F = fun _ (x : E1) (_ : Unit) ↦ (x.ofLp 0) ^ 2 / 2 := by
    ext i x z; simp [F, norm_sq_eq_ofLp_sq]
  have hderiv : ∀ (_ : Fin 2) (u : ℝ), HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) u u :=
    fun _ u ↦ by simpa using hasDerivAt_quad_shift 0 u
  have hlip : ∀ (_ : Fin 2) (u v : ℝ), |u - v| ≤ 1 * |u - v| := fun _ _ _ ↦ by simp
  have hss : IsSampleLipschitzSmooth F 1 := by
    rw [hF_eq]; exact isSampleLipschitzSmooth_const_1d zero_le_one hderiv hlip
  have hloc_eq : localObj 𝒟 F = fun _ (x : E1) ↦ (x.ofLp 0) ^ 2 / 2 := by
    change localObj (fun _ : Fin 2 ↦ Measure.dirac ()) F = _
    rw [hF_eq]; exact localObj_dirac_1d (fun _ u ↦ u ^ 2 / 2)
  have hls : IsLipschitzSmooth (localObj 𝒟 F) 1 := by
    rw [hloc_eq]; exact isLipschitzSmooth_1d zero_le_one hderiv hlip
  have hgvar : HasBoundedGlobalVariance (fun _ : Fin 2 ↦ fun x : E1 ↦ (x.ofLp 0) ^ 2 / 2) 0 := by
    rw [hasBoundedGlobalVariance_iff]
    refine ⟨le_rfl, fun x ↦ ?_⟩
    have havg : avgFun (fun _ : Fin 2 ↦ fun y : E1 ↦ (y.ofLp 0) ^ 2 / 2) =
        fun y : E1 ↦ (y.ofLp 0) ^ 2 / 2 := by
      ext y; simp [avgFun_apply]
    rw [havg]; simp
  have hvar : HasBoundedVariance 𝒟 F 0 0 := by
    change HasBoundedVariance (fun _ : Fin 2 ↦ Measure.dirac ()) F 0 0
    rw [hF_eq]; exact hasBoundedVariance_dirac_1d hderiv hgvar
  refine ⟨fun _ ↦ inferInstance, hss, hls, hvar,
    isLowerBoundedBy_iff.mpr fun x ↦ by
      simp only [globalObj_apply, localObj_apply, 𝒟, integral_dirac, F, Fin.sum_univ_two]
      positivity,
    fun σ_l htwo ↦ ?_⟩
  rw [hasPrintedTwoPointVariance_def] at htwo
  have h0 := htwo.1
  let y : E1 := (σ_l + 1) • e0
  have hy := (htwo.2 0 0 y).2
  rw [integral_dirac, hloc_eq, hF_eq] at hy
  dsimp only at hy
  have hsy : sampleGrad (fun (_ : Fin 2) (x : E1) (_ : Unit) ↦ (x.ofLp 0) ^ 2 / 2) 0 y () =
      (σ_l + 1) • e0 := by
    rw [sampleGrad_def, gradient_1d (hderiv 0) y, ofLp_smul_e0]
  have hg0 : gradient (fun x : E1 ↦ (x.ofLp 0) ^ 2 / 2) 0 = 0 := by
    rw [gradient_1d (hderiv 0) 0]; simp
  rw [hsy, hg0, sub_zero, norm_smul_e0, sq_abs] at hy
  nlinarith

/-- Bounded client-averaged global variance `HasBoundedGlobalVariance f σ_g` does not bound an
individual unaveraged client gradient deviation `‖∇ f_i(x) - ∇ f(x)‖^2` by `3 σ_g^2 + 6 L^2 ρ^2`,
even at `ρ = 0`. -/
theorem counterexample_unaveraged_perturbed_variance :
    ∃ f : Fin 8 → EuclideanSpace ℝ (Fin 1) → ℝ,
      IsLipschitzSmooth f 4 ∧
      HasBoundedGlobalVariance f (3 / 2) ∧
      IsLowerBoundedBy (avgFun f) 0 ∧
      3 * (3 / 2 : ℝ) ^ 2 + 6 * (4 : ℝ) ^ 2 * (0 : ℝ) ^ 2 <
        ‖gradient (f 0) 0 - gradient (avgFun f) 0‖ ^ 2 := by
  let coeff : Fin 8 → ℝ := fun i ↦ if i.val = 0 then 3 else if i.val = 1 then -3 else 0
  let φ : Fin 8 → ℝ → ℝ := fun i u ↦ (u - 0) ^ 2 / 2 + coeff i * clampPotential (u + (-1))
  let φ' : Fin 8 → ℝ → ℝ := fun i u ↦ (u - 0) + coeff i * clampSlope (u + (-1))
  have hderiv : ∀ (i : Fin 8) (u : ℝ), HasDerivAt (φ i) (φ' i u) u :=
    fun i u ↦ hasDerivAt_quad_clamp 0 (coeff i) (-1) u
  have hlip : ∀ (i : Fin 8) (u v : ℝ), |φ' i u - φ' i v| ≤ 4 * |u - v| := by
    intro i u v
    have hcoef : 1 + |coeff i| ≤ 4 := by
      simp only [coeff]; split_ifs <;> norm_num
    exact (abs_quad_clamp_sub_le 0 (coeff i) (-1) u v).trans
      (mul_le_mul_of_nonneg_right hcoef (abs_nonneg _))
  let f : Fin 8 → E1 → ℝ := fun i x ↦ φ i (x.ofLp 0)
  have hquad : ∀ u : ℝ, HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) u u :=
    fun u ↦ by simpa using hasDerivAt_quad_shift 0 u
  have havg : avgFun f = fun x : E1 ↦ (x.ofLp 0) ^ 2 / 2 := by
    ext x
    simp [avgFun_apply, f, φ, coeff, Fin.sum_univ_eight]
    ring
  refine ⟨f, isLipschitzSmooth_1d (by norm_num) hderiv hlip,
    hasBoundedGlobalVariance_iff.mpr ⟨by norm_num, fun x ↦ ?_⟩,
    isLowerBoundedBy_iff.mpr fun x ↦ by rw [havg]; positivity, ?_⟩
  · have hsum : ∑ i : Fin 8, ‖gradient (f i) x - gradient (avgFun f) x‖ ^ 2 =
        18 * clampSlope (x.ofLp 0 + (-1)) ^ 2 := by
      have hg : ∀ i : Fin 8, ‖gradient (f i) x - gradient (avgFun f) x‖ ^ 2 =
          (φ' i (x.ofLp 0) - x.ofLp 0) ^ 2 := by
        intro i
        rw [havg, gradient_1d (hderiv i) x, gradient_1d hquad x, ← sub_smul, norm_smul_e0, sq_abs]
      simp only [hg, Fin.sum_univ_eight, φ', coeff, Fin.val_zero, Fin.val_one, Fin.val_two]
      norm_num
      ring
    rw [hsum]
    have hcs := abs_clampSlope_le (x.ofLp 0 + (-1))
    rw [abs_le] at hcs
    nlinarith
  · rw [havg, gradient_1d (hderiv 0) 0, gradient_1d hquad 0, ← sub_smul, norm_smul_e0, sq_abs]
    have hz : (0 : E1).ofLp 0 = 0 := rfl
    have hc0 : clampSlope (0 + (-1 : ℝ)) = -1 := clampSlope_of_le_neg_one (by norm_num)
    simp only [φ', coeff, Fin.val_zero, ↓reduceIte, hz, hc0]
    norm_num

/-- Normalized sharpness-aware perturbations `samPerturbation ρ` are discontinuous across the origin
and can point in opposite directions across clients even at `k = 0` under consensus initialization,
violating `(1 / m) ∑_i ‖δ_{i,k} - δ‖^2 ≤ 2 K^2 β^2 η^2 ρ^2`. -/
theorem counterexample_normalized_sam_drift :
    let 𝒟 : Fin 2 → Measure Unit := fun _ ↦ Measure.dirac ()
    let L : ℝ := 2
    let K : ℕ := 1
    let ρ : ℝ := 1
    let η : ℝ := 1 / 8
    ∃ (F : Fin 2 → EuclideanSpace ℝ (Fin 1) → Unit → ℝ)
      (x₀ : Fin 2 → EuclideanSpace ℝ (Fin 1)),
      0 < η ∧ η ≤ 1 / (4 * (K : ℝ) * L) ∧
      IsSampleLipschitzSmooth F L ∧
      HasBoundedVariance 𝒟 F 0 1 ∧
      HasHomogeneityBound (localObj 𝒟 F) 1 ∧
      IsLowerBoundedBy (globalObj 𝒟 F) 0 ∧
      IsConsensusInit x₀ ∧
      2 * (K : ℝ) ^ 2 * (1 : ℝ) ^ 2 * η ^ 2 * ρ ^ 2 <
        (2 : ℝ)⁻¹ * ∑ i : Fin 2,
          ‖samPerturbation ρ (sampleGrad F i (x₀ i) ()) -
            samPerturbation ρ (gradient (globalObj 𝒟 F) (avgModel x₀))‖ ^ 2 := by
  intro 𝒟 L K ρ η
  let coeff : Fin 2 → ℝ := fun i ↦ if i.val = 0 then 1 else -1
  let φ : Fin 2 → ℝ → ℝ := fun i u ↦ (u - 0) ^ 2 / 2 + coeff i * clampPotential (u + 1)
  let φ' : Fin 2 → ℝ → ℝ := fun i u ↦ (u - 0) + coeff i * clampSlope (u + 1)
  have hderiv : ∀ (i : Fin 2) (u : ℝ), HasDerivAt (φ i) (φ' i u) u :=
    fun i u ↦ hasDerivAt_quad_clamp 0 (coeff i) 1 u
  have hlip : ∀ (i : Fin 2) (u v : ℝ), |φ' i u - φ' i v| ≤ L * |u - v| := by
    intro i u v
    have hcoef : 1 + |coeff i| ≤ L := by simp only [coeff, L]; split_ifs <;> norm_num
    exact (abs_quad_clamp_sub_le 0 (coeff i) 1 u v).trans
      (mul_le_mul_of_nonneg_right hcoef (abs_nonneg _))
  let F : Fin 2 → E1 → Unit → ℝ := fun i x _ ↦ φ i (x.ofLp 0)
  let x₀ : Fin 2 → E1 := fun _ ↦ (1 / 2 : ℝ) • e0
  have hquad : ∀ u : ℝ, HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) u u :=
    fun u ↦ by simpa using hasDerivAt_quad_shift 0 u
  have hloc : localObj 𝒟 F = fun i (x : E1) ↦ φ i (x.ofLp 0) := localObj_dirac_1d φ
  have havg : avgFun (localObj 𝒟 F) = fun x : E1 ↦ (x.ofLp 0) ^ 2 / 2 := by
    ext x; rw [hloc]; simp [avgFun_apply, φ, coeff, Fin.sum_univ_two]; ring
  have hhom : HasHomogeneityBound (localObj 𝒟 F) 1 := by
    rw [hasHomogeneityBound_iff]
    refine ⟨zero_le_one, fun i x ↦ ?_⟩
    rw [havg, hloc, gradient_1d (hderiv i) x, gradient_1d hquad x, ← sub_smul, norm_smul_e0]
    have hc : |coeff i| = 1 := by simp only [coeff]; split_ifs <;> norm_num
    rw [show φ' i (x.ofLp 0) - x.ofLp 0 = coeff i * clampSlope (x.ofLp 0 + 1) by dsimp [φ']; ring,
      abs_mul, hc, one_mul]
    exact abs_clampSlope_le _
  have hvar : HasBoundedVariance 𝒟 F 0 1 := by
    have hgvar := hasBoundedGlobalVariance_of_hasHomogeneityBound hhom
    rw [hloc] at hgvar
    exact hasBoundedVariance_dirac_1d hderiv hgvar
  refine ⟨F, x₀, by norm_num [η], by norm_num [η, K, L],
    isSampleLipschitzSmooth_const_1d (by norm_num [L]) hderiv hlip, hvar, hhom,
    isLowerBoundedBy_iff.mpr fun x ↦ by rw [globalObj_def, havg]; positivity,
    isConsensusInit_const (by decide) _, ?_⟩
  have hcs : clampSlope (3 / 2) = 1 := clampSlope_of_one_le (by norm_num)
  have hsg0 : sampleGrad F 0 (x₀ 0) () = (3 / 2 : ℝ) • e0 := by
    rw [sampleGrad_def, gradient_1d (hderiv 0) (x₀ 0)]
    congr 1; simp [x₀, φ', coeff]; norm_num [hcs]
  have hsg1 : sampleGrad F 1 (x₀ 1) () = (-(1 / 2) : ℝ) • e0 := by
    rw [sampleGrad_def, gradient_1d (hderiv 1) (x₀ 1)]
    congr 1; simp [x₀, φ', coeff]; norm_num [hcs]
  have hgg : gradient (globalObj 𝒟 F) (avgModel x₀) = (1 / 2 : ℝ) • e0 := by
    rw [globalObj_def, havg, avgModel_const (by decide), gradient_1d hquad, ofLp_smul_e0]
  rw [Fin.sum_univ_two, hsg0, hsg1, hgg,
    samPerturbation_smul_e0_pos ρ (show (0 : ℝ) < 3 / 2 by norm_num),
    samPerturbation_smul_e0_neg ρ (show (-(1 / 2) : ℝ) < 0 by norm_num),
    samPerturbation_smul_e0_pos ρ (show (0 : ℝ) < 1 / 2 by norm_num)]
  simp only [← sub_smul, norm_smul_e0, sq_abs]
  norm_num [K, η, ρ]

/-- Evaluating client gradient variance across distinct client iterates `x^t(i)` rather than a
common point can exceed `σ_g^2` by up to a factor of `m`, refuting the printed constant `8 K η^2
σ_g^2` in the local inner-loop drift bound when client initializations differ. -/
theorem counterexample_local_drift_sigma_g_distinct_points :
    let 𝒟 : Fin 200 → Measure Unit := fun _ ↦ Measure.dirac ()
    let s : ℕ → ℕ → Fin 200 → Unit := fun _ _ _ ↦ ()
    let L : ℝ := 10
    let K : ℕ := 2
    let ρ : ℝ := 0
    let σ_l : ℝ := 0
    let σ_g : ℝ := 1
    let η : ℝ := 1 / 200
    ∃ (F : Fin 200 → EuclideanSpace ℝ (Fin 1) → Unit → ℝ)
      (x₀ : Fin 200 → EuclideanSpace ℝ (Fin 1)),
      0 < η ∧ η ≤ 1 / (10 * (K : ℝ) * L) ∧
      IsSampleLipschitzSmooth F L ∧
      HasBoundedVariance 𝒟 F σ_l σ_g ∧
      IsLowerBoundedBy (globalObj 𝒟 F) 0 ∧
      2 * (K : ℝ) * (4 * (K : ℝ) ^ 3 * L ^ 2 * η ^ 2 * ρ ^ 4 / (2 * (K : ℝ) - 1) +
          8 * (K : ℝ) * η ^ 2 * (L ^ 2 * ρ ^ 2 + σ_g ^ 2 + σ_l ^ 2) +
          8 * (K : ℝ) * η ^ 2 * (200 : ℝ)⁻¹ *
            ∑ i : Fin 200, ‖gradient (globalObj 𝒟 F) (x₀ i)‖ ^ 2) +
          2 * (K : ℝ) * ρ ^ 2 / (2 * (K : ℝ) - 1) <
        (200 : ℝ)⁻¹ * ∑ i : Fin 200,
          ‖(localSAMIter F η ρ s x₀ 0 i 1 +
              samPerturbation ρ (sampleGrad F i (localSAMIter F η ρ s x₀ 0 i 1) ())) -
            x₀ i‖ ^ 2 := by
  intro 𝒟 s L K ρ σ_l σ_g η
  let sgn : ℕ → ℝ := fun k ↦ if k % 2 = 0 then 1 else -1
  let φNat : ℕ → ℝ → ℝ := fun k u ↦ 10 * sgn k * bumpPotential (u + -(4 * ((k / 2 : ℕ) : ℝ)))
  let φ'Nat : ℕ → ℝ → ℝ := fun k u ↦ 10 * sgn k * bumpSlope (u + -(4 * ((k / 2 : ℕ) : ℝ)))
  let φ : Fin 200 → ℝ → ℝ := fun i ↦ φNat i.val
  let φ' : Fin 200 → ℝ → ℝ := fun i ↦ φ'Nat i.val
  have hsgn_abs : ∀ k : ℕ, |sgn k| = 1 := fun k ↦ by simp only [sgn]; split_ifs <;> norm_num
  have hderiv : ∀ (i : Fin 200) (u : ℝ), HasDerivAt (φ i) (φ' i u) u := by
    intro i u
    have hb := hasDerivAt_comp_shift hasDerivAt_bumpPotential (-(4 * ((i.val / 2 : ℕ) : ℝ))) u
    simpa [φ, φ', φNat, φ'Nat, mul_assoc] using hb.const_mul (10 * sgn i.val)
  have hlip : ∀ (i : Fin 200) (u v : ℝ), |φ' i u - φ' i v| ≤ L * |u - v| := by
    intro i u v
    set c := -(4 * ((i.val / 2 : ℕ) : ℝ))
    have hb : |bumpSlope (u + c) - bumpSlope (v + c)| ≤ |u - v| := by
      simpa [add_sub_add_right_eq_sub] using abs_bumpSlope_sub_le (u + c) (v + c)
    calc |φ' i u - φ' i v|
        = |10 * sgn i.val * (bumpSlope (u + c) - bumpSlope (v + c))| := by
          dsimp [φ', φ'Nat, c]; ring_nf
      _ = 10 * |bumpSlope (u + c) - bumpSlope (v + c)| := by
          rw [abs_mul, abs_mul, hsgn_abs]; norm_num
      _ ≤ L * |u - v| := by dsimp [L]; linarith
  have havg : avgFun (fun i (x : E1) ↦ φ i (x.ofLp 0)) = 0 := by
    ext x
    rw [avgFun_apply, Pi.zero_apply]
    have hsum : (∑ i : Fin 200, φNat i.val (x.ofLp 0)) = 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ φNat k (x.ofLp 0)) 200,
        show (200 : ℕ) = 2 * 100 by rfl, sum_range_two_mul]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      have hd0 : (2 * r) / 2 = r := by omega
      have hd1 : (2 * r + 1) / 2 = r := by omega
      have hm0 : (2 * r) % 2 = 0 := by omega
      have hm1 : (2 * r + 1) % 2 = 1 := by omega
      simp only [φNat, sgn, hd0, hd1, hm0, hm1, ↓reduceIte, one_ne_zero]
      ring
    simp [φ, hsum]
  have hgvar : HasBoundedGlobalVariance (fun i (x : E1) ↦ φ i (x.ofLp 0)) σ_g := by
    rw [hasBoundedGlobalVariance_iff]
    refine ⟨by norm_num [σ_g], fun x ↦ ?_⟩
    rw [havg, gradient_zero_1d x]
    have hterm : ∀ i : Fin 200,
        ‖gradient (fun y : E1 ↦ φ i (y.ofLp 0)) x - 0‖ ^ 2 =
          100 * bumpSlope (x.ofLp 0 + -(4 * ((i.val / 2 : ℕ) : ℝ))) ^ 2 := by
      intro i
      rw [sub_zero, gradient_1d (hderiv i) x, norm_smul_e0, sq_abs]
      have hs2 : sgn i.val ^ 2 = 1 := by simp only [sgn]; split_ifs <;> norm_num
      dsimp [φ', φ'Nat]
      linear_combination 100 * bumpSlope (x.ofLp 0 + -(4 * ((i.val / 2 : ℕ) : ℝ))) ^ 2 * hs2
    simp_rw [hterm]
    rw [Fin.sum_univ_eq_sum_range
      (fun k ↦ 100 * bumpSlope (x.ofLp 0 + -(4 * ((k / 2 : ℕ) : ℝ))) ^ 2) 200,
      show (200 : ℕ) = 2 * 100 by rfl, sum_range_two_mul]
    have hpair : ∀ r : ℕ,
        100 * bumpSlope (x.ofLp 0 + -(4 * (((2 * r) / 2 : ℕ) : ℝ))) ^ 2 +
          100 * bumpSlope (x.ofLp 0 + -(4 * (((2 * r + 1) / 2 : ℕ) : ℝ))) ^ 2 =
          200 * bumpSlope (x.ofLp 0 + -(4 * (r : ℝ))) ^ 2 := by
      intro r
      have hd0 : (2 * r) / 2 = r := by omega
      have hd1 : (2 * r + 1) / 2 = r := by omega
      rw [hd0, hd1]; ring
    simp_rw [hpair, ← Finset.mul_sum]
    have hsum_le : ∑ r ∈ Finset.range 100, bumpSlope (x.ofLp 0 + -(4 * (r : ℝ))) ^ 2 ≤ 1 := by
      by_cases hex : ∃ r0 ∈ Finset.range 100, bumpSlope (x.ofLp 0 + -(4 * (r0 : ℝ))) ≠ 0
      · rcases hex with ⟨r0, hr0_mem, hr0_ne⟩
        rw [Finset.sum_eq_single r0]
        · have hb0 := bumpSlope_nonneg (x.ofLp 0 + -(4 * (r0 : ℝ)))
          have hb1 := bumpSlope_le_one (x.ofLp 0 + -(4 * (r0 : ℝ)))
          nlinarith
        · intro r _ hne
          have h0_in : -2 < x.ofLp 0 + -(4 * (r0 : ℝ)) ∧ x.ofLp 0 + -(4 * (r0 : ℝ)) < 1 := by
            by_contra hout
            apply hr0_ne
            apply bumpSlope_eq_zero_of_outside
            by_cases hleft : x.ofLp 0 + -(4 * (r0 : ℝ)) ≤ -2
            · exact Or.inl hleft
            · push Not at hout
              exact Or.inr (hout (lt_of_not_ge hleft))
          have hr_out : x.ofLp 0 + -(4 * (r : ℝ)) ≤ -2 ∨ 1 ≤ x.ofLp 0 + -(4 * (r : ℝ)) := by
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have hle : (r : ℝ) + 1 ≤ (r0 : ℝ) := by exact_mod_cast hlt
              exact Or.inr (by linarith)
            · have hle : (r0 : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast hgt
              exact Or.inl (by linarith)
          rw [bumpSlope_eq_zero_of_outside hr_out, sq, mul_zero]
        · intro hnot; exact (hnot hr0_mem).elim
      · push Not at hex
        rw [Finset.sum_eq_zero fun r hr ↦ by rw [hex r hr, sq, mul_zero]]
        norm_num
    dsimp [σ_g]; linarith
  let F : Fin 200 → E1 → Unit → ℝ := fun i x _ ↦ φ i (x.ofLp 0)
  let x₀ : Fin 200 → E1 := fun i ↦ (4 * ((i.val / 2 : ℕ) : ℝ)) • e0
  have hglob : globalObj 𝒟 F = 0 := by rw [globalObj_def, localObj_dirac_1d, havg]
  refine ⟨F, x₀, by norm_num [η], by norm_num [η, K, L],
    isSampleLipschitzSmooth_const_1d (by norm_num [L]) hderiv hlip,
    hasBoundedVariance_dirac_1d hderiv hgvar,
    isLowerBoundedBy_iff.mpr fun x ↦ by rw [hglob]; simp, ?_⟩
  have hg0 : ∀ x : E1, gradient (globalObj 𝒟 F) x = 0 := fun x ↦ by
    rw [hglob]; exact gradient_zero_1d x
  have hstep : ∀ i : Fin 200,
      ‖(localSAMIter F η ρ s x₀ 0 i 1 +
          samPerturbation ρ (sampleGrad F i (localSAMIter F η ρ s x₀ 0 i 1) ())) -
        x₀ i‖ ^ 2 = 100 * η ^ 2 := by
    intro i
    dsimp [ρ]
    rw [samPerturbation_zero_radius, add_zero, localSAMIter_succ, localSAMIter_zero,
      localSAMStep_def, perturbedSampleGrad_zero_radius, sub_sub_cancel_left, norm_neg,
      sampleGrad_def, gradient_1d (hderiv i) (x₀ i), smul_smul, norm_smul_e0, sq_abs]
    have hcoord : (x₀ i).ofLp 0 + -(4 * ((i.val / 2 : ℕ) : ℝ)) = 0 := by simp [x₀]
    have hs2 : sgn i.val ^ 2 = 1 := by simp only [sgn]; split_ifs <;> norm_num
    dsimp [φ', φ'Nat]
    rw [hcoord, bumpSlope_zero]
    linear_combination 100 * η ^ 2 * hs2
  simp_rw [hg0, norm_zero, hstep]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  norm_num [K, L, ρ, σ_l, σ_g, η]

/-- Without consensus initialization `IsConsensusInit x₀`, both single-gossip (`Q = 1`) and
multiple-gossip (`Q ≥ 2`) iterates retain strictly positive consensus error `(1 - 2 p)^{2 Q}` at
`t = 1` on `F = 0`, whereas the printed `C_2 * η^2 * ...` consensus upper bounds evaluate to `0`
for every `K ≥ 1` and `η > 0`. -/
theorem counterexample_consensus_unbounded_eta {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    {K : ℕ} (hK : 1 ≤ K) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / (10 * (K : ℝ))) :
    let G : SimpleGraph (Fin 2) := SimpleGraph.completeGraph (Fin 2)
    let 𝒟 : Fin 2 → Measure Unit := fun _ ↦ Measure.dirac ()
    let F : Fin 2 → EuclideanSpace ℝ (Fin 1) → Unit → ℝ := fun _ _ _ ↦ 0
    let s : ℕ → ℕ → Fin 2 → Unit := fun _ _ _ ↦ ()
    ∃ (W : Matrix (Fin 2) (Fin 2) ℝ) (hW : IsGossipMatrix G W)
      (x₀ : Fin 2 → EuclideanSpace ℝ (Fin 1)),
      0 < η ∧ η ≤ 1 / (10 * (K : ℝ) * 1) ∧
      0 < 2 * (K : ℝ) - 1 ∧
      spectralParam hW = 1 - 2 * p ∧
      IsSampleLipschitzSmooth F 1 ∧
      HasBoundedVariance 𝒟 F 0 0 ∧
      IsLowerBoundedBy (globalObj 𝒟 F) 0 ∧
      (∀ Q : ℕ, 1 ≤ Q →
        let x₁ := dfedSAMMGSTraj W F η 0 K Q s x₀ 1
        let c₂ : ℝ := 2 * (K : ℝ) *
          (4 * (K : ℝ) ^ 3 * (1 : ℝ) ^ 2 * (0 : ℝ) ^ 4 / (2 * (K : ℝ) - 1) +
            8 * (K : ℝ) * ((1 : ℝ) ^ 2 * (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2) +
            8 * (K : ℝ) * (2 : ℝ)⁻¹ *
              ∑ i : Fin 2, ‖gradient (globalObj 𝒟 F) (x₁ i)‖ ^ 2) +
          2 * (K : ℝ) * (0 : ℝ) ^ 2 / (η ^ 2 * (2 * (K : ℝ) - 1))
        c₂ * η ^ 2 / (1 - spectralParam hW) ^ 2 = 0 ∧
        c₂ * η ^ 2 * phiMetric (spectralParam hW) 2 Q = 0 ∧
        0 < (2 : ℝ)⁻¹ * ∑ i : Fin 2, ‖x₁ i - avgModel x₁‖ ^ 2) := by
  intro G 𝒟 F s
  let W := twoNodeGossip p
  let hW := isGossipMatrix_twoNodeGossip hp0 hp1
  let x₀ : Fin 2 → E1 := fun i ↦ if i = 0 then e0 else -e0
  have hderiv0 : ∀ (_ : Fin 2) (u : ℝ), HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 u :=
    fun _ u ↦ hasDerivAt_const u 0
  have hlip0 : ∀ (_ : Fin 2) (u v : ℝ), |(0 : ℝ) - 0| ≤ 1 * |u - v| := fun _ _ _ ↦ by simp
  have hgvar0 : HasBoundedGlobalVariance (fun _ : Fin 2 ↦ fun _ : E1 ↦ (0 : ℝ)) 0 := by
    rw [hasBoundedGlobalVariance_iff]
    refine ⟨le_rfl, fun x ↦ ?_⟩
    have havg0 : avgFun (fun _ : Fin 2 ↦ fun _ : E1 ↦ (0 : ℝ)) = 0 := by
      ext y; simp [avgFun_apply]
    have hg0 : gradient (fun _ : E1 ↦ (0 : ℝ)) x = 0 := gradient_zero_1d x
    rw [havg0, gradient_zero_1d x, hg0]; simp
  have hglob0 : globalObj 𝒟 F = 0 := by ext x; simp [globalObj_apply, localObj_apply, F]
  have hgradF : ∀ (i : Fin 2) (y : E1), sampleGrad F i y () = 0 := by
    intro i y
    rw [sampleGrad_def]
    exact gradient_zero_1d y
  have hiter : ∀ (i : Fin 2) (k : ℕ), localSAMIter F η 0 s x₀ 0 i k = x₀ i := by
    intro i k
    induction k with
    | zero => rw [localSAMIter_zero]
    | succ k ih =>
      rw [localSAMIter_succ, ih, localSAMStep_def, perturbedSampleGrad_zero_radius, hgradF,
        smul_zero, sub_zero]
  have hout : localSAMOut F η 0 K s x₀ 0 = x₀ := by
    funext i; rw [localSAMOut_apply, hiter i K]
  have hmgs : ∀ q : ℕ, multiGossipIter W x₀ q =
      fun i : Fin 2 ↦ if i = 0 then ((1 - 2 * p) ^ q) • e0 else -(((1 - 2 * p) ^ q) • e0) := by
    intro q
    induction q with
    | zero =>
      rw [multiGossipIter_zero]
      ext i j; fin_cases i <;> simp [x₀]
    | succ q ih =>
      rw [multiGossipIter_succ, ih]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [gossipStep_apply, Fin.sum_univ_two, W, twoNodeGossip, pow_succ, e0] <;> ring
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  refine ⟨W, hW, x₀, hη0, by rwa [mul_one], by linarith, spectralParam_twoNodeGossip hp0 hp1,
    isSampleLipschitzSmooth_const_1d zero_le_one hderiv0 hlip0,
    hasBoundedVariance_dirac_1d hderiv0 hgvar0,
    isLowerBoundedBy_iff.mpr fun x ↦ by rw [hglob0]; exact le_rfl,
    fun Q _hQ ↦ ?_⟩
  intro x₁ c₂
  have hx1 : x₁ = multiGossipIter W x₀ Q := by
    simp [x₁, dfedSAMMGSTraj_succ, dfedSAMMGSTraj_zero, hout]
  have hgg0 : ∀ y : E1, gradient (globalObj 𝒟 F) y = 0 := fun y ↦ by
    rw [hglob0]; exact gradient_zero_1d y
  have hc2 : c₂ = 0 := by simp [c₂, hgg0]
  have havg1 : avgModel x₁ = 0 := by
    rw [avgModel_def, hx1, hmgs Q, Fin.sum_univ_two]; simp
  refine ⟨by simp [hc2], by simp [hc2], ?_⟩
  rw [havg1, hx1, hmgs Q, Fin.sum_univ_two]
  simp only [sub_zero, ↓reduceIte, Fin.isValue, one_ne_zero, norm_neg, norm_smul_e0, sq_abs]
  have hpos : 0 < (1 - 2 * p) ^ Q := pow_pos (by linarith) Q
  nlinarith [sq_pos_of_pos hpos]

/-- Under consensus initialization `x₀ = 0` and all standing smoothness, variance, homogeneity, and
learning-rate hypotheses, the literal printed convergence inequality fails on a two-node gossip
network with `1 - λ = η = 10⁻⁶`, where client iterates remain trapped in a rational invariant
polytope bounded away from the global minimizer for every communication round `t`. -/
theorem counterexample_printed_theorem_convergence :
    let G : SimpleGraph (Fin 2) := SimpleGraph.completeGraph (Fin 2)
    let 𝒟 : Fin 2 → Measure Unit := fun _ ↦ Measure.dirac ()
    let s : ℕ → ℕ → Fin 2 → Unit := fun _ _ _ ↦ ()
    let x₀ : Fin 2 → EuclideanSpace ℝ (Fin 1) := 0
    let L : ℝ := 2
    let σ_l : ℝ := 0
    let σ_g : ℝ := 1
    let ρ : ℝ := 0
    let fStar : ℝ := 0
    let K : ℕ := 1
    let Q : ℕ := 1
    let η : ℝ := 1 / 1000000
    let T : ℕ := 100000000
    ∃ (W : Matrix (Fin 2) (Fin 2) ℝ) (hW : IsGossipMatrix G W)
      (F : Fin 2 → EuclideanSpace ℝ (Fin 1) → Unit → ℝ),
      0 < η ∧ η ≤ 1 / (10 * (K : ℝ) * L) ∧
      IsSampleLipschitzSmooth F L ∧
      IsLipschitzSmooth (localObj 𝒟 F) L ∧
      HasBoundedVariance 𝒟 F σ_l σ_g ∧
      HasHomogeneityBound (localObj 𝒟 F) σ_g ∧
      IsLowerBoundedBy (globalObj 𝒟 F) fStar ∧
      IsConsensusInit x₀ ∧
      0 < paperDenom K L η ∧
      (∀ t : ℕ, 9 / 2500 ≤
        ‖gradient (globalObj 𝒟 F) (avgModel (dfedSAMTraj W F η ρ K s x₀ t))‖ ^ 2) ∧
      2 * (globalObj 𝒟 F (avgModel (dfedSAMTraj W F η ρ K s x₀ 1)) - fStar) /
          ((T : ℝ) * paperDenom K L η) +
        paperAlpha K L σ_l σ_g ρ η +
        phiMetric (spectralParam hW) 2 Q * paperBeta K L σ_l σ_g ρ η < 9 / 2500 := by
  intro G 𝒟 s x₀ L σ_l σ_g ρ fStar K Q η T
  let p : ℝ := 1 / 2000000
  have hp0 : 0 < p := by norm_num [p]
  have hp1 : p < 1 / 2 := by norm_num [p]
  let W := twoNodeGossip p
  let hW := isGossipMatrix_twoNodeGossip hp0 hp1
  let coeff : Fin 2 → ℝ := fun i ↦ if i.val = 0 then 1 else -1
  let φ : Fin 2 → ℝ → ℝ := fun i u ↦
    (u - 1 / 10) ^ 2 / 2 + coeff i * clampPotential (u + (-1))
  let φ' : Fin 2 → ℝ → ℝ := fun i u ↦
    (u - 1 / 10) + coeff i * clampSlope (u + (-1))
  have hshift : ∀ u : ℝ, HasDerivAt (fun t : ℝ ↦ (t - 1 / 10) ^ 2 / 2) (u - 1 / 10) u :=
    fun u ↦ hasDerivAt_quad_shift (1 / 10) u
  have hderiv : ∀ (i : Fin 2) (u : ℝ), HasDerivAt (φ i) (φ' i u) u :=
    fun i u ↦ hasDerivAt_quad_clamp (1 / 10) (coeff i) (-1) u
  have hlip : ∀ (i : Fin 2) (u v : ℝ), |φ' i u - φ' i v| ≤ L * |u - v| := by
    intro i u v
    have hcoef : 1 + |coeff i| ≤ L := by simp only [coeff, L]; split_ifs <;> norm_num
    exact (abs_quad_clamp_sub_le (1 / 10) (coeff i) (-1) u v).trans
      (mul_le_mul_of_nonneg_right hcoef (abs_nonneg _))
  let F : Fin 2 → E1 → Unit → ℝ := fun i x _ ↦ φ i (x.ofLp 0)
  have hloc : localObj 𝒟 F = fun i (x : E1) ↦ φ i (x.ofLp 0) := localObj_dirac_1d φ
  have havg : avgFun (localObj 𝒟 F) = fun x : E1 ↦ (x.ofLp 0 - 1 / 10) ^ 2 / 2 := by
    ext x; rw [hloc]; simp [avgFun_apply, φ, coeff, Fin.sum_univ_two]; ring
  have hhom : HasHomogeneityBound (localObj 𝒟 F) σ_g := by
    rw [hasHomogeneityBound_iff]
    refine ⟨by norm_num [σ_g], fun i x ↦ ?_⟩
    rw [havg, hloc, gradient_1d (hderiv i) x, gradient_1d hshift x, ← sub_smul, norm_smul_e0]
    have hc : |coeff i| = 1 := by simp only [coeff]; split_ifs <;> norm_num
    rw [show φ' i (x.ofLp 0) - (x.ofLp 0 - 1 / 10) =
        coeff i * clampSlope (x.ofLp 0 + (-1)) by dsimp [φ']; ring,
      abs_mul, hc, one_mul]
    simpa [σ_g] using abs_clampSlope_le _
  have hvar : HasBoundedVariance 𝒟 F σ_l σ_g := by
    have hgvar := hasBoundedGlobalVariance_of_hasHomogeneityBound hhom
    rw [hloc] at hgvar
    exact hasBoundedVariance_dirac_1d hderiv hgvar
  have hss : IsSampleLipschitzSmooth F L :=
    isSampleLipschitzSmooth_const_1d (by norm_num [L]) hderiv hlip
  have hls : IsLipschitzSmooth (localObj 𝒟 F) L := by
    rw [hloc]; exact isLipschitzSmooth_1d (by norm_num [L]) hderiv hlip
  let xt : ℕ → Fin 2 → E1 := dfedSAMTraj W F η ρ K s x₀
  have hpoly : ∀ t : ℕ,
      let u := (xt t 0).ofLp 0
      let v := (xt t 1).ofLp 0
      0 ≤ u ∧ u ≤ 2 / 5 ∧ -3 / 5 ≤ v ∧ v ≤ 0 ∧ (4 / 5) * u + v ≤ 0 := by
    intro t
    induction t with
    | zero =>
      have hu0 : (xt 0 0).ofLp 0 = 0 := by simp [xt, x₀]
      have hv0 : (xt 0 1).ofLp 0 = 0 := by simp [xt, x₀]
      dsimp only; rw [hu0, hv0]; norm_num
    | succ t ih =>
      rcases ih with ⟨hu0, hu1, hv0, hv1, huv⟩
      set u := (xt t 0).ofLp 0
      set v := (xt t 1).ofLp 0
      have hcu : clampSlope (u + (-1)) = u - 1 := by
        rw [clampSlope_of_mem_Icc (by linarith) (by linarith)]; ring
      have hcv : clampSlope (v + (-1)) = -1 := clampSlope_of_le_neg_one (by linarith)
      have hz0 : (localSAMOut F η ρ K s (xt t) t 0).ofLp 0 = u - η * (2 * u - 11 / 10) := by
        dsimp [K, ρ]
        rw [localSAMOut_apply, localSAMIter_succ, localSAMIter_zero, localSAMStep_def,
          perturbedSampleGrad_zero_radius, sampleGrad_def, gradient_1d (hderiv 0) (xt t 0)]
        simp only [φ', coeff, Fin.val_zero, ↓reduceIte, u, hcu]
        simp [η]; ring
      have hz1 : (localSAMOut F η ρ K s (xt t) t 1).ofLp 0 = v - η * (v + 9 / 10) := by
        dsimp [K, ρ]
        rw [localSAMOut_apply, localSAMIter_succ, localSAMIter_zero, localSAMStep_def,
          perturbedSampleGrad_zero_radius, sampleGrad_def, gradient_1d (hderiv 1) (xt t 1)]
        simp only [φ', coeff, Fin.val_one, one_ne_zero, ↓reduceIte, v, hcv]
        simp [η]; ring
      have hstep : xt (t + 1) = gossipStep W (localSAMOut F η ρ K s (xt t) t) :=
        dfedSAMTraj_succ W F η ρ K s x₀ t
      have hu_next : (xt (t + 1) 0).ofLp 0 =
          (1 - p) * (u - η * (2 * u - 11 / 10)) + p * (v - η * (v + 9 / 10)) := by
        rw [hstep, gossipStep_apply, Fin.sum_univ_two]
        simp only [W, twoNodeGossip, Matrix.of_apply, ↓reduceIte, Fin.isValue, zero_ne_one]
        change (1 - p) * (localSAMOut F η ρ K s (xt t) t 0).ofLp 0 +
          p * (localSAMOut F η ρ K s (xt t) t 1).ofLp 0 = _
        rw [hz0, hz1]
      have hv_next : (xt (t + 1) 1).ofLp 0 =
          p * (u - η * (2 * u - 11 / 10)) + (1 - p) * (v - η * (v + 9 / 10)) := by
        rw [hstep, gossipStep_apply, Fin.sum_univ_two]
        simp only [W, twoNodeGossip, Matrix.of_apply, ↓reduceIte, Fin.isValue, one_ne_zero]
        change p * (localSAMOut F η ρ K s (xt t) t 0).ofLp 0 +
          (1 - p) * (localSAMOut F η ρ K s (xt t) t 1).ofLp 0 = _
        rw [hz0, hz1]
      dsimp only; rw [hu_next, hv_next]; dsimp only [η, p]
      refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have havg_coord : ∀ z : Fin 2 → E1, (avgModel z).ofLp 0 = ((z 0).ofLp 0 + (z 1).ofLp 0) / 2 := by
    intro z
    rw [avgModel_def, Fin.sum_univ_two]
    change (2 : ℝ)⁻¹ * ((z 0).ofLp 0 + (z 1).ofLp 0) = _
    ring
  have hden : 0 < paperDenom K L η := by rw [paperDenom_def]; norm_num [K, L, η]
  refine ⟨W, hW, F, by norm_num [η], by norm_num [η, K, L], hss, hls, hvar, hhom,
    isLowerBoundedBy_iff.mpr fun x ↦ by rw [globalObj_def, havg]; dsimp [fStar]; positivity,
    isConsensusInit_zero, hden, fun t ↦ ?_, ?_⟩
  · rcases hpoly t with ⟨_, hu1, _, _, huv⟩
    rw [globalObj_def, havg, gradient_1d hshift, norm_smul_e0, sq_abs, havg_coord]
    have hbar : ((xt t 0).ofLp 0 + (xt t 1).ofLp 0) / 2 ≤ 1 / 25 := by linarith
    nlinarith
  · rcases hpoly 1 with ⟨_, hu1, hv0, _, huv⟩
    have hf1 : globalObj 𝒟 F (avgModel (xt 1)) ≤ 2 / 25 := by
      rw [globalObj_def, havg]; dsimp only; rw [havg_coord]
      have hlo : -3 / 10 ≤ ((xt 1 0).ofLp 0 + (xt 1 1).ofLp 0) / 2 := by linarith
      have hhi : ((xt 1 0).ofLp 0 + (xt 1 1).ofLp 0) / 2 ≤ 1 / 25 := by linarith
      nlinarith
    have hsp : spectralParam hW = 1 - η := by
      rw [spectralParam_twoNodeGossip hp0 hp1]; norm_num [p, η]
    have hden_pos : 0 < (T : ℝ) * paperDenom K L η := mul_pos (by norm_num [T]) hden
    have hterm1 : 2 * (globalObj 𝒟 F (avgModel (xt 1)) - fStar) / ((T : ℝ) * paperDenom K L η) ≤
        2 * (2 / 25 - fStar) / ((T : ℝ) * paperDenom K L η) :=
      div_le_div_of_nonneg_right (by linarith) hden_pos.le
    calc 2 * (globalObj 𝒟 F (avgModel (xt 1)) - fStar) / ((T : ℝ) * paperDenom K L η) +
          paperAlpha K L σ_l σ_g ρ η +
          phiMetric (spectralParam hW) 2 Q * paperBeta K L σ_l σ_g ρ η
        ≤ 2 * (2 / 25 - fStar) / ((T : ℝ) * paperDenom K L η) +
            paperAlpha K L σ_l σ_g ρ η +
            phiMetric (1 - η) 2 Q * paperBeta K L σ_l σ_g ρ η := by
          rw [hsp]; linarith
      _ < 9 / 2500 := by
          rw [phiMetric_one, paperAlpha_def, paperBeta_def, paperDenom_def]
          norm_num [K, Q, L, σ_l, σ_g, ρ, fStar, η, T]

/-- Setting `ρ_T = 1 / √T` on a `1`-Lipschitz-smooth deterministic family with `σ_l = 0`,
`σ_g = 0`, `β = 0`, and `f_T(0) - f^* ≤ 2 / T` leaves the `DFedSAM-MGS` trajectory frozen at `0`
for all `K, Q, η, t`, yielding `‖∇ f_T(x̄^t)‖^2 = (sin 1)^2 / T` which is not `O(1 / T^{3/2})`. -/
theorem counterexample_printed_corollary_sam_rate :
    let G : SimpleGraph (Fin 2) := SimpleGraph.completeGraph (Fin 2)
    let 𝒟 : Fin 2 → Measure Unit := fun _ ↦ Measure.dirac ()
    let s : ℕ → ℕ → Fin 2 → Unit := fun _ _ _ ↦ ()
    let x₀ : Fin 2 → EuclideanSpace ℝ (Fin 1) := 0
    ∃ (W : Matrix (Fin 2) (Fin 2) ℝ) (hW : IsGossipMatrix G W)
      (F : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 1) → Unit → ℝ),
      spectralParam hW = 1 / 2 ∧
      IsConsensusInit x₀ ∧
      (∀ T : ℕ, 1 ≤ T →
        let ρ : ℝ := 1 / Real.sqrt (T : ℝ)
        IsSampleLipschitzSmooth (F T) 1 ∧
        IsLipschitzSmooth (localObj 𝒟 (F T)) 1 ∧
        HasBoundedVariance 𝒟 (F T) 0 0 ∧
        HasHomogeneityBound (localObj 𝒟 (F T)) 0 ∧
        IsLowerBoundedBy (globalObj 𝒟 (F T)) 0 ∧
        globalObj 𝒟 (F T) (avgModel x₀) ≤ 2 / (T : ℝ) ∧
        ∀ (K Q : ℕ) (η : ℝ) (t : ℕ),
          dfedSAMMGSTraj W (F T) η ρ K Q s x₀ t = 0 ∧
          ‖gradient (globalObj 𝒟 (F T))
            (avgModel (dfedSAMMGSTraj W (F T) η ρ K Q s x₀ t))‖ ^ 2 =
            Real.sin 1 ^ 2 / (T : ℝ)) ∧
      ¬ Asymptotics.IsBigO Filter.atTop
          (fun T : ℕ ↦ Real.sin 1 ^ 2 / (T : ℝ))
          (fun T : ℕ ↦ 1 / ((T : ℝ) ^ (3 / 2 : ℝ))) := by
  intro G 𝒟 s x₀
  have hp0 : (0 : ℝ) < 1 / 4 := by norm_num
  have hp1 : (1 / 4 : ℝ) < 1 / 2 := by norm_num
  let W := twoNodeGossip (1 / 4)
  let hW := isGossipMatrix_twoNodeGossip hp0 hp1
  let φ : ℕ → ℝ → ℝ := fun T u ↦
    (1 / (T : ℝ)) * (1 + Real.cos (Real.sqrt (T : ℝ) * u - 1))
  let φ' : ℕ → ℝ → ℝ := fun T u ↦
    -(Real.sqrt (T : ℝ) / (T : ℝ)) * Real.sin (Real.sqrt (T : ℝ) * u - 1)
  let F : ℕ → Fin 2 → E1 → Unit → ℝ := fun T _ x _ ↦ φ T (x.ofLp 0)
  have hsin1 : 0 < Real.sin 1 :=
    Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])
  refine ⟨W, hW, F, by rw [spectralParam_twoNodeGossip hp0 hp1]; norm_num,
    isConsensusInit_zero, fun T hT ↦ ?_, ?_⟩
  · intro ρ
    have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
    have hsq_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hT_pos
    have hderiv : ∀ (_ : Fin 2) (u : ℝ), HasDerivAt (φ T) (φ' T u) u := by
      intro _ u
      have hin : HasDerivAt (fun t : ℝ ↦ Real.sqrt (T : ℝ) * t - 1) (Real.sqrt (T : ℝ)) u := by
        have h1 := ((hasDerivAt_id' u).const_mul (Real.sqrt (T : ℝ))).sub_const 1
        exact h1.congr_deriv (mul_one _)
      have hcos := ((Real.hasDerivAt_cos (Real.sqrt (T : ℝ) * u - 1)).scomp u hin).congr_deriv
        (smul_eq_mul _ _)
      exact ((hcos.const_add 1).const_mul (1 / (T : ℝ))).congr_deriv (by dsimp [φ']; ring)
    have hlip : ∀ (_ : Fin 2) (u v : ℝ), |φ' T u - φ' T v| ≤ 1 * |u - v| := by
      intro _ u v
      have hsin_lip :=
        Real.abs_sin_sub_sin_le (Real.sqrt (T : ℝ) * u - 1) (Real.sqrt (T : ℝ) * v - 1)
      have harg : (Real.sqrt (T : ℝ) * u - 1) - (Real.sqrt (T : ℝ) * v - 1) =
          Real.sqrt (T : ℝ) * (u - v) := by ring
      rw [harg, abs_mul, abs_of_pos hsq_pos] at hsin_lip
      have hdiff : |φ' T u - φ' T v| =
          (Real.sqrt (T : ℝ) / (T : ℝ)) *
            |Real.sin (Real.sqrt (T : ℝ) * u - 1) - Real.sin (Real.sqrt (T : ℝ) * v - 1)| := by
        dsimp [φ']
        rw [show -(Real.sqrt (T : ℝ) / (T : ℝ)) * Real.sin (Real.sqrt (T : ℝ) * u - 1) -
            -(Real.sqrt (T : ℝ) / (T : ℝ)) * Real.sin (Real.sqrt (T : ℝ) * v - 1) =
          -(Real.sqrt (T : ℝ) / (T : ℝ)) *
            (Real.sin (Real.sqrt (T : ℝ) * u - 1) - Real.sin (Real.sqrt (T : ℝ) * v - 1)) by ring,
          abs_mul, abs_neg, abs_of_pos (div_pos hsq_pos hT_pos)]
      rw [hdiff]
      calc (Real.sqrt (T : ℝ) / (T : ℝ)) *
            |Real.sin (Real.sqrt (T : ℝ) * u - 1) - Real.sin (Real.sqrt (T : ℝ) * v - 1)|
          ≤ (Real.sqrt (T : ℝ) / (T : ℝ)) * (Real.sqrt (T : ℝ) * |u - v|) :=
            mul_le_mul_of_nonneg_left hsin_lip (div_nonneg hsq_pos.le hT_pos.le)
        _ = (Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ) / (T : ℝ)) * |u - v| := by ring
        _ = 1 * |u - v| := by rw [Real.mul_self_sqrt hT_pos.le, div_self hT_pos.ne']
    have hloc : localObj 𝒟 (F T) = fun _ (x : E1) ↦ φ T (x.ofLp 0) := localObj_dirac_1d _
    have havg : avgFun (localObj 𝒟 (F T)) = fun x : E1 ↦ φ T (x.ofLp 0) := by
      ext x; rw [hloc]; simp [avgFun_apply]
    have hhom : HasHomogeneityBound (localObj 𝒟 (F T)) 0 := by
      rw [hasHomogeneityBound_iff]
      exact ⟨le_rfl, fun _ x ↦ by rw [havg, hloc, sub_self, norm_zero]⟩
    have hvar : HasBoundedVariance 𝒟 (F T) 0 0 := by
      have hgvar := hasBoundedGlobalVariance_of_hasHomogeneityBound hhom
      rw [hloc] at hgvar
      exact hasBoundedVariance_dirac_1d hderiv hgvar
    have hss : IsSampleLipschitzSmooth (F T) 1 :=
      isSampleLipschitzSmooth_const_1d zero_le_one hderiv hlip
    have hls : IsLipschitzSmooth (localObj 𝒟 (F T)) 1 := by
      rw [hloc]; exact isLipschitzSmooth_1d zero_le_one hderiv hlip
    have hlb : IsLowerBoundedBy (globalObj 𝒟 (F T)) 0 := by
      rw [isLowerBoundedBy_iff]
      intro x; rw [globalObj_def, havg]
      have hcos : 0 ≤ 1 + Real.cos (Real.sqrt (T : ℝ) * x.ofLp 0 - 1) := by
        linarith [Real.neg_one_le_cos (Real.sqrt (T : ℝ) * x.ofLp 0 - 1)]
      exact mul_nonneg (by positivity) hcos
    have hinit_le : globalObj 𝒟 (F T) (avgModel x₀) ≤ 2 / (T : ℝ) := by
      rw [globalObj_def, havg]
      have hcos : 1 + Real.cos (Real.sqrt (T : ℝ) * (avgModel x₀).ofLp 0 - 1) ≤ 2 := by
        linarith [Real.cos_le_one (Real.sqrt (T : ℝ) * (avgModel x₀).ofLp 0 - 1)]
      calc (1 / (T : ℝ)) * (1 + Real.cos (Real.sqrt (T : ℝ) * (avgModel x₀).ofLp 0 - 1))
          ≤ (1 / (T : ℝ)) * 2 := mul_le_mul_of_nonneg_left hcos (by positivity)
        _ = 2 / (T : ℝ) := by ring
    have hpgrad0 : ∀ i : Fin 2, perturbedSampleGrad (F T) ρ i 0 () = 0 := by
      intro i
      have hsg0 : sampleGrad (F T) i 0 () =
          ((Real.sqrt (T : ℝ) / (T : ℝ)) * Real.sin 1) • e0 := by
        rw [sampleGrad_def, gradient_1d (hderiv i) 0]
        congr 1; dsimp [φ']; simp [Real.sin_neg]
      have hc_pos : 0 < (Real.sqrt (T : ℝ) / (T : ℝ)) * Real.sin 1 :=
        mul_pos (div_pos hsq_pos hT_pos) hsin1
      rw [perturbedSampleGrad_def, hsg0, samPerturbation_smul_e0_pos ρ hc_pos, zero_add,
        sampleGrad_def, gradient_1d (hderiv i) (ρ • e0), ofLp_smul_e0]
      have harg0 : Real.sqrt (T : ℝ) * ρ - 1 = 0 := by
        dsimp [ρ]; rw [mul_one_div_cancel hsq_pos.ne', sub_self]
      simp [φ', harg0]
    have htraj0 : ∀ (K Q : ℕ) (η : ℝ) (t : ℕ), dfedSAMMGSTraj W (F T) η ρ K Q s x₀ t = 0 := by
      intro K Q η t
      have hiter0 : ∀ (r : ℕ) (i : Fin 2) (k : ℕ),
          localSAMIter (F T) η ρ s 0 r i k = 0 := by
        intro r i k
        induction k with
        | zero => rw [localSAMIter_zero]; rfl
        | succ k ih => rw [localSAMIter_succ, ih, localSAMStep_def, hpgrad0 i, smul_zero, sub_zero]
      have hmgs0 : ∀ q : ℕ, multiGossipIter W (0 : Fin 2 → E1) q = 0 := by
        intro q
        induction q with
        | zero => rw [multiGossipIter_zero]
        | succ q ih => rw [multiGossipIter_succ, ih]; ext i; simp [gossipStep_apply]
      induction t with
      | zero => rw [dfedSAMMGSTraj_zero]
      | succ t ih =>
        rw [dfedSAMMGSTraj_succ, ih]
        have hout0 : localSAMOut (F T) η ρ K s 0 t = 0 := by
          funext i; rw [localSAMOut_apply, hiter0 t i K]; rfl
        rw [hout0, hmgs0 Q]
    refine ⟨hss, hls, hvar, hhom, hlb, hinit_le, fun K Q η t ↦ ⟨htraj0 K Q η t, ?_⟩⟩
    rw [htraj0 K Q η t]
    have havg0 : avgModel (0 : Fin 2 → E1) = 0 := by simp [avgModel_def]
    rw [havg0, globalObj_def, havg, gradient_1d (hderiv 0) 0, norm_smul_e0, sq_abs]
    dsimp [φ']
    simp only [mul_zero, zero_sub, Real.sin_neg]
    calc (-(Real.sqrt (T : ℝ) / (T : ℝ)) * -Real.sin 1) ^ 2
        = (Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ)) / (T : ℝ) ^ 2 * Real.sin 1 ^ 2 := by ring
      _ = (T : ℝ) / (T : ℝ) ^ 2 * Real.sin 1 ^ 2 := by rw [Real.mul_self_sqrt hT_pos.le]
      _ = Real.sin 1 ^ 2 / (T : ℝ) := by field_simp [hT_pos.ne']
  · intro hbig
    rcases Asymptotics.isBigO_iff.mp hbig with ⟨C, hC⟩
    rcases Filter.eventually_atTop.mp hC with ⟨N, hCN⟩
    let M : ℝ := max C 1
    have hc_pos : 0 < Real.sin 1 ^ 2 := sq_pos_of_pos hsin1
    obtain ⟨K0, hK0⟩ := exists_nat_gt ((M / Real.sin 1 ^ 2) ^ 2)
    let T : ℕ := max K0 (max N 1)
    have hTN : N ≤ T := le_trans (le_max_left N 1) (le_max_right K0 _)
    have hT1 : 1 ≤ T := le_trans (le_max_right N 1) (le_max_right K0 _)
    have hTK0 : (K0 : ℝ) ≤ (T : ℝ) := by exact_mod_cast le_max_left K0 (max N 1)
    have hT_gt : (M / Real.sin 1 ^ 2) ^ 2 < (T : ℝ) := lt_of_lt_of_le hK0 hTK0
    have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
    have hsq_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hT_pos
    have hbound := hCN T hTN
    have hrpow : (T : ℝ) ^ (3 / 2 : ℝ) = (T : ℝ) * Real.sqrt (T : ℝ) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hT_pos, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
    rw [hrpow, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hbound
    have hboundM : Real.sin 1 ^ 2 / (T : ℝ) ≤ M * (1 / ((T : ℝ) * Real.sqrt (T : ℝ))) :=
      hbound.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (by positivity))
    have hmul : Real.sin 1 ^ 2 * Real.sqrt (T : ℝ) ≤ M := by
      have h1 := mul_le_mul_of_nonneg_right hboundM (mul_nonneg hT_pos.le hsq_pos.le)
      have hne1 : (T : ℝ) ≠ 0 := hT_pos.ne'
      have hne2 : Real.sqrt (T : ℝ) ≠ 0 := hsq_pos.ne'
      have hlhs : Real.sin 1 ^ 2 / (T : ℝ) * ((T : ℝ) * Real.sqrt (T : ℝ)) =
          Real.sin 1 ^ 2 * Real.sqrt (T : ℝ) := by field_simp [hne1]
      have hrhs : M * (1 / ((T : ℝ) * Real.sqrt (T : ℝ))) * ((T : ℝ) * Real.sqrt (T : ℝ)) =
          M := by field_simp [hne1, hne2]
      linarith
    have hdiv : Real.sqrt (T : ℝ) ≤ M / Real.sin 1 ^ 2 := (le_div_iff₀' hc_pos).mpr hmul
    have hsq_le : (T : ℝ) ≤ (M / Real.sin 1 ^ 2) ^ 2 := by
      have h2 := pow_le_pow_left₀ hsq_pos.le hdiv 2
      simpa [Real.sq_sqrt hT_pos.le] using h2
    linarith

end Papers.arxiv_2302_04083

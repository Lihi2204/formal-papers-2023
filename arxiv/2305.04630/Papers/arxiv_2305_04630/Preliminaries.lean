module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Halil Yigit Oksuz, Fabio Molinari, Henning
   Sprekeler, Jörg Raisch, "Federated Learning in Wireless Networks via Over-the-Air
   Computations", arXiv:2305.04630 (v1), https://arxiv.org/abs/2305.04630v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_04630.Model
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Probability.IdentDistrib
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import PaperLib.Optimization.FirstOrder.ConvexGradient
import PaperLib.Optimization.NonlinearProgramming.MeritFunction

/-!
# Preliminary Structural, Smoothness, and Channel Expectation Results

Formalization of the structural properties, strong convexity and Lipschitz gradient preservation
under federated averaging, gradient boundedness on compact constraint sets, the convex descent
lemma, parameter ordering `μ ≤ L`, and the expected normalized channel gain `E[h_i(k)] = 1 / N`
from Section III-B of Halil Yigit Oksuz, Fabio Molinari, Henning Sprekeler, and Jörg Raisch,
*Federated Learning in Wireless Networks via Over-the-Air Computations* (`arXiv:2305.04630v1`).

## Main declarations

- `Papers.arxiv_2305_04630.isClosed_and_isBounded_of_isCompact`: Consequence of Assumption 1
  that a compact constraint set `Θ ⊂ ℝ^m` is closed and bounded.
- `Papers.arxiv_2305_04630.contDiff_globalCost`, `Papers.arxiv_2305_04630.gradient_globalCost`,
  `Papers.arxiv_2305_04630.strongConvexOn_globalCost`,
  `Papers.arxiv_2305_04630.lipschitzOn_gradient_globalCost`: Remark 1,
  showing `L(θ)` is `C^1`, `μ`-strongly convex with `μ = (1 / N) ∑_{i=1}^N μ_i`, and has
  `L`-Lipschitz gradient with `L = (1 / N) ∑_{i=1}^N L_i`.
- `Papers.arxiv_2305_04630.existsUnique_mem_optimalSet_of_strongConvexOn`: Uniqueness of the
  global minimizer `θ* ∈ Θ*` when `Θ` is nonempty, compact, and
  convex and the average strong convexity parameter `(1 / N) ∑_{i=1}^N μ_i` is positive.
- `Papers.arxiv_2305_04630.exists_gradient_bound_on_isCompact`,
  `Papers.arxiv_2305_04630.exists_diam_bound_on_isCompact`,
  `Papers.arxiv_2305_04630.norm_gradient_globalCost_le_of_bound`: Remark 2,
  uniform upper bounds `‖∇ f_i(θ)‖ ≤ M`, `‖∇ L(θ)‖ ≤ M`, and `‖θ_1 - θ_2‖ ≤ D_Θ` on compact `Θ`.
- `descent_lemma_of_convexOn_lipschitzGradient`: Lemma 1, `0 ≤ f(θ_2) - f(θ_1) - ⟪∇ f(θ_1), θ_2
  - θ_1⟫ ≤ (L / 2) ‖θ_1 - θ_2‖^2`.
- `Papers.arxiv_2305_04630.strongConvex_le_lipschitz_gradient`: Remark 3,
  `μ ≤ L` and `η_c ≤ 1 / L ≤ 1 / μ`.
- `integral_normalizedChannel_eq_inv_card`: Lemma 2, `E[h_i(k)] = 1 / N` under i.i.d. positive
  channel coefficients.

## Source correspondence

- : `existsUnique_mem_optimalSet_of_strongConvexOn`.
- : `isClosed_and_isBounded_of_isCompact`, `exists_diam_bound_on_isCompact`.
- : `contDiff_globalCost`, `gradient_globalCost`, `strongConvexOn_globalCost`,
  `lipschitzOn_gradient_globalCost`.
- : `exists_gradient_bound_on_isCompact`, `norm_gradient_globalCost_le_of_bound`.
- : `descent_lemma_of_convexOn_lipschitzGradient`.
- : `strongConvex_le_lipschitz_gradient`, `stepSize_const_le_inv_strongConvex`.
- : `integral_normalizedChannel_eq_inv_card`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open PaperLib.Optimization.FirstOrder

namespace Papers.arxiv_2305_04630

section CompactnessAndGlobalProperties

variable {m N : ℕ}

/-- Consequence of Assumption 1: any compact constraint set `Θ ⊂ ℝ^m` is
closed and bounded. -/
theorem isClosed_and_isBounded_of_isCompact {Θ : Set (EuclideanSpace ℝ (Fin m))}
    (hcomp : IsCompact Θ) :
    IsClosed Θ ∧ Bornology.IsBounded Θ :=
  ⟨hcomp.isClosed, hcomp.isBounded⟩

/-- Compactness of `Θ` implies the existence of a positive diameter bound `D_Θ > 0` with
`‖θ_1 - θ_2‖ ≤ D_Θ` for all `θ_1, θ_2 ∈ Θ`. -/
theorem exists_diam_bound_on_isCompact {Θ : Set (EuclideanSpace ℝ (Fin m))}
    (hcomp : IsCompact Θ) :
    ∃ D_Θ : ℝ, 0 < D_Θ ∧ ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ‖θ₁ - θ₂‖ ≤ D_Θ := by
  obtain ⟨R, hR⟩ := hcomp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin m))
  refine ⟨2 * max R 0 + 1, by positivity, fun θ₁ hθ₁ θ₂ hθ₂ ↦ ?_⟩
  have h₁ : ‖θ₁‖ ≤ max R 0 := by
    have := mem_closedBall_zero_iff.mp (hR hθ₁)
    exact this.trans (le_max_left _ _)
  have h₂ : ‖θ₂‖ ≤ max R 0 := by
    have := mem_closedBall_zero_iff.mp (hR hθ₂)
    exact this.trans (le_max_left _ _)
  calc ‖θ₁ - θ₂‖
      ≤ ‖θ₁‖ + ‖θ₂‖ := norm_sub_le θ₁ θ₂
    _ ≤ max R 0 + max R 0 := add_le_add h₁ h₂
    _ ≤ 2 * max R 0 + 1 := by linarith

/-- Continuous differentiability of `globalCost f` when each local cost `f i` is `C^1`. -/
theorem contDiff_globalCost {f : Fin N → EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : ∀ i : Fin N, ContDiff ℝ 1 (f i)) :
    ContDiff ℝ 1 (globalCost f) := by
  rw [globalCost_def]
  refine contDiff_const.mul ?_
  induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
  | empty => simpa using contDiff_const
  | @insert a s _ ih =>
      simp only [Finset.sum_insert ‹a ∉ s›]
      exact (hf a).add ih

/-- The gradient of `globalCost f` is the average of the local gradients:
`∇ L(θ) = (1 / N) ∑_{i=1}^N ∇ f_i(θ)`. -/
theorem gradient_globalCost {f : Fin N → EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : ∀ i : Fin N, ContDiff ℝ 1 (f i)) (θ : EuclideanSpace ℝ (Fin m)) :
    gradient (globalCost f) θ = (1 / (N : ℝ)) • ∑ i : Fin N, gradient (f i) θ := by
  have hdiff : ∀ i : Fin N, DifferentiableAt ℝ (f i) θ :=
    fun i ↦ (hf i).differentiable one_ne_zero θ
  have hsum_fderiv :
      fderiv ℝ (fun x ↦ ∑ i : Fin N, f i x) θ = ∑ i : Fin N, fderiv ℝ (f i) θ :=
    fderiv_fun_sum fun i _ ↦ hdiff i
  rw [globalCost_def]
  have hdiff_sum : DifferentiableAt ℝ (fun x ↦ ∑ i : Fin N, f i x) θ :=
    DifferentiableAt.fun_sum fun i _ ↦ hdiff i
  have hconst_fderiv :
      fderiv ℝ (fun x ↦ (1 / (N : ℝ)) • ∑ i : Fin N, f i x) θ =
        (1 / (N : ℝ)) • fderiv ℝ (fun x ↦ ∑ i : Fin N, f i x) θ :=
    fderiv_const_smul hdiff_sum (1 / (N : ℝ))
  simp only [smul_eq_mul] at hconst_fderiv
  simp only [gradient, hconst_fderiv, map_smul, hsum_fderiv, map_sum]

/-- Strong convexity of the global cost `L(θ)` with parameter `μ = (1 / N) ∑_{i=1}^N μ_i` when
each local cost `f_i` is `μ_i`-strongly convex on `Θ`. -/
theorem strongConvexOn_globalCost {Θ : Set (EuclideanSpace ℝ (Fin m))} (hΘ : Convex ℝ Θ)
    {f : Fin N → EuclideanSpace ℝ (Fin m) → ℝ} {μ : Fin N → ℝ}
    (hf : ∀ i : Fin N, StrongConvexOn Θ (μ i) (f i)) :
    StrongConvexOn Θ ((1 / (N : ℝ)) * ∑ i : Fin N, μ i) (globalCost f) := by
  simp only [strongConvexOn_iff_convex] at hf ⊢
  have heq :
      (fun x : EuclideanSpace ℝ (Fin m) ↦
        globalCost f x - ((1 / (N : ℝ)) * ∑ i : Fin N, μ i) / 2 * ‖x‖ ^ 2) =
      fun x ↦ (1 / (N : ℝ)) * ∑ i : Fin N, (f i x - μ i / 2 * ‖x‖ ^ 2) := by
    funext x
    rw [globalCost_apply, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div, mul_sub]
    ring
  rw [heq]
  have hsum_conv :
      ConvexOn ℝ Θ
        (fun x ↦ ∑ i ∈ (Finset.univ : Finset (Fin N)), (f i x - μ i / 2 * ‖x‖ ^ 2)) := by
    induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
    | empty => simpa using convexOn_const (0 : ℝ) hΘ
    | @insert a s _ ih =>
        simp only [Finset.sum_insert ‹a ∉ s›]
        exact (hf a).add ih
  exact hsum_conv.smul (by positivity)

/-- Lipschitz continuity of `∇ L` on `Θ` with constant `L = (1 / N) ∑_{i=1}^N L_i` when each
`∇ f_i` is `L_i`-Lipschitz on `Θ`. -/
theorem lipschitzOn_gradient_globalCost {Θ : Set (EuclideanSpace ℝ (Fin m))}
    {f : Fin N → EuclideanSpace ℝ (Fin m) → ℝ} (hf : ∀ i : Fin N, ContDiff ℝ 1 (f i))
    {L : Fin N → ℝ}
    (hL : ∀ i : Fin N, ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ,
      ‖gradient (f i) θ₁ - gradient (f i) θ₂‖ ≤ L i * ‖θ₁ - θ₂‖) :
    ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ,
      ‖gradient (globalCost f) θ₁ - gradient (globalCost f) θ₂‖ ≤
        ((1 / (N : ℝ)) * ∑ i : Fin N, L i) * ‖θ₁ - θ₂‖ := by
  intro θ₁ hθ₁ θ₂ hθ₂
  rw [gradient_globalCost hf θ₁, gradient_globalCost hf θ₂, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (by positivity), ← Finset.sum_sub_distrib]
  calc (1 / (N : ℝ)) * ‖∑ i : Fin N, (gradient (f i) θ₁ - gradient (f i) θ₂)‖
      ≤ (1 / (N : ℝ)) * ∑ i : Fin N, ‖gradient (f i) θ₁ - gradient (f i) θ₂‖ := by
        gcongr
        exact norm_sum_le _ _
    _ ≤ (1 / (N : ℝ)) * ∑ i : Fin N, L i * ‖θ₁ - θ₂‖ := by
        gcongr with i _
        exact hL i θ₁ hθ₁ θ₂ hθ₂
    _ = ((1 / (N : ℝ)) * ∑ i : Fin N, L i) * ‖θ₁ - θ₂‖ := by
        rw [← Finset.sum_mul, mul_assoc]

/-- Remark 2: under compactness of `Θ` and continuous differentiability of
each `f_i`, there exists `M > 0` bounding `‖∇ f_i(θ)‖ ≤ M` uniformly for all `i` and `θ ∈ Θ`. -/
theorem exists_gradient_bound_on_isCompact {Θ : Set (EuclideanSpace ℝ (Fin m))}
    (hcomp : IsCompact Θ) {f : Fin N → EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : ∀ i : Fin N, ContDiff ℝ 1 (f i)) :
    ∃ M : ℝ, 0 < M ∧ ∀ i : Fin N, ∀ θ ∈ Θ, ‖gradient (f i) θ‖ ≤ M := by
  have hcont : ∀ i : Fin N, Continuous (fun θ : EuclideanSpace ℝ (Fin m) ↦ ‖gradient (f i) θ‖) :=
    fun i ↦ continuous_norm.comp
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm.continuous.comp
        ((hf i).continuous_fderiv one_ne_zero))
  have hbdd : ∀ i : Fin N, BddAbove ((fun θ ↦ ‖gradient (f i) θ‖) '' Θ) :=
    fun i ↦ (hcomp.image (hcont i)).bddAbove
  let term : Fin N → ℝ := fun i ↦ max (sSup ((fun θ ↦ ‖gradient (f i) θ‖) '' Θ)) 0
  let M : ℝ := 1 + ∑ i : Fin N, term i
  have hM_pos : 0 < M := by
    have : 0 ≤ ∑ i : Fin N, term i := Finset.sum_nonneg fun i _ ↦ le_max_right _ _
    linarith
  refine ⟨M, hM_pos, fun i θ hθ ↦ ?_⟩
  have hi_le : ‖gradient (f i) θ‖ ≤ term i :=
    (le_csSup (hbdd i) ⟨θ, hθ, rfl⟩).trans (le_max_left _ _)
  have hsum_ge : term i ≤ ∑ j : Fin N, term j :=
    Finset.single_le_sum (f := term) (fun j _ ↦ le_max_right _ _) (Finset.mem_univ i)
  linarith

/-- Uniqueness of the global minimizer: when `Θ` is nonempty,
compact, and convex, each local cost `f_i` is `C^1` and `μ_i`-strongly convex on `Θ`, and the
average strong convexity parameter `(1 / N) ∑_{i=1}^N μ_i` is positive, there exists a unique
`θ* ∈ optimalSet Θ f`. -/
theorem existsUnique_mem_optimalSet_of_strongConvexOn {Θ : Set (EuclideanSpace ℝ (Fin m))}
    (hne : Θ.Nonempty) (hcomp : IsCompact Θ) (hconv : Convex ℝ Θ)
    {f : Fin N → EuclideanSpace ℝ (Fin m) → ℝ} (hf : ∀ i : Fin N, ContDiff ℝ 1 (f i))
    {μ : Fin N → ℝ} (hstrong : ∀ i : Fin N, StrongConvexOn Θ (μ i) (f i))
    (hμ_pos : 0 < (1 / (N : ℝ)) * ∑ i : Fin N, μ i) :
    ∃! θ_star, θ_star ∈ optimalSet Θ f := by
  have hcont : ∀ i : Fin N, ContinuousOn (f i) Θ := fun i ↦ (hf i).continuous.continuousOn
  obtain ⟨θ_star, hstar⟩ := exists_mem_optimalSet hne hcomp hcont
  refine ⟨θ_star, hstar, fun θ hθ ↦ ?_⟩
  let μ_avg : ℝ := (1 / (N : ℝ)) * ∑ i : Fin N, μ i
  have hL_strong : StrongConvexOn Θ μ_avg (globalCost f) :=
    strongConvexOn_globalCost hconv hstrong
  let θ_mid : EuclideanSpace ℝ (Fin m) := (1 / 2 : ℝ) • θ_star + (1 / 2 : ℝ) • θ
  have hmid_mem : θ_mid ∈ Θ :=
    hconv hstar.1 hθ.1 (by norm_num) (by norm_num) (by norm_num)
  have hmid_ge : globalCost f θ_star ≤ globalCost f θ_mid :=
    globalCost_le_of_mem_optimalSet hcomp hcont hstar hmid_mem
  have hmid_le := (hL_strong.2) (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) hstar.1 hθ.1
    (by norm_num) (by norm_num) (by norm_num)
  dsimp only [smul_eq_mul] at hmid_le
  have hval_star : globalCost f θ_star = optimalValue Θ f := hstar.2
  have hval_θ : globalCost f θ = optimalValue Θ f := hθ.2
  have hnorm_sq : ‖θ_star - θ‖ ^ 2 = 0 := by
    have hsq_nonneg : 0 ≤ ‖θ_star - θ‖ ^ 2 := sq_nonneg _
    nlinarith
  have hsub : θ_star - θ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq)
  exact (sub_eq_zero.mp hsub).symm

/-- Consequence of Remark 2: if each local gradient satisfies
`‖∇ f_i(θ)‖ ≤ M` for all `θ ∈ Θ` with `0 ≤ M`, then the global cost gradient satisfies
`‖∇ L(θ)‖ ≤ M` for all `θ ∈ Θ`. -/
theorem norm_gradient_globalCost_le_of_bound [NeZero N] {Θ : Set (EuclideanSpace ℝ (Fin m))}
    {f : Fin N → EuclideanSpace ℝ (Fin m) → ℝ} (hf : ∀ i : Fin N, ContDiff ℝ 1 (f i))
    {M : ℝ} (hM_nonneg : 0 ≤ M)
    (hM : ∀ i : Fin N, ∀ θ ∈ Θ, ‖gradient (f i) θ‖ ≤ M) :
    ∀ θ ∈ Θ, ‖gradient (globalCost f) θ‖ ≤ M := by
  intro θ hθ
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  calc ‖gradient (globalCost f) θ‖
      = (1 / (N : ℝ)) * ‖∑ i : Fin N, gradient (f i) θ‖ := by
          rw [gradient_globalCost hf θ, norm_smul, Real.norm_of_nonneg (by positivity)]
    _ ≤ (1 / (N : ℝ)) * ∑ i : Fin N, ‖gradient (f i) θ‖ := by
          gcongr
          exact norm_sum_le _ _
    _ ≤ (1 / (N : ℝ)) * ∑ _i : Fin N, M := by
          gcongr with i _
          exact hM i θ hθ
    _ = ((1 / (N : ℝ)) * (N : ℝ)) * M := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
    _ ≤ M := mul_le_of_le_one_left hM_nonneg (by rw [one_div_mul_cancel hN])

end CompactnessAndGlobalProperties

section DescentLemmaAndParameterOrder

variable {m : ℕ}

/-- Lemma 1: if `f : ℝ^m → ℝ` is continuously differentiable, convex on a
convex set `S` (in particular `S = univ`), with `L`-Lipschitz gradient on `S`, then for all
`θ_1, θ_2 ∈ S`,
`0 ≤ f(θ_2) - f(θ_1) - ⟪∇ f(θ_1), θ_2 - θ_1⟫ ≤ (L / 2) ‖θ_1 - θ_2‖^2`. -/
theorem descent_lemma_of_convexOn_lipschitzGradient {S : Set (EuclideanSpace ℝ (Fin m))}
    (hS : Convex ℝ S) {f : EuclideanSpace ℝ (Fin m) → ℝ} (hf : ContDiff ℝ 1 f)
    (hconv : ConvexOn ℝ S f) {L : ℝ}
    (hlip : ∀ θ₁ ∈ S, ∀ θ₂ ∈ S, ‖gradient f θ₁ - gradient f θ₂‖ ≤ L * ‖θ₁ - θ₂‖)
    {θ₁ θ₂ : EuclideanSpace ℝ (Fin m)} (hθ₁ : θ₁ ∈ S) (hθ₂ : θ₂ ∈ S) :
    0 ≤ f θ₂ - f θ₁ - inner ℝ (gradient f θ₁) (θ₂ - θ₁) ∧
      f θ₂ - f θ₁ - inner ℝ (gradient f θ₁) (θ₂ - θ₁) ≤ (L / 2) * ‖θ₁ - θ₂‖ ^ 2 := by
  have hdiff : ∀ z ∈ S, DifferentiableAt ℝ f z :=
    fun z _ ↦ (hf.differentiable one_ne_zero z)
  have hgrad : ∀ z ∈ S, HasGradientAt f (gradient f z) z :=
    fun z hz ↦ (hdiff z hz).hasGradientAt
  constructor
  · have htan := (convexOn_iff_tangent_le_of_hasGradientAt hS hgrad).mp hconv
      θ₁ hθ₁ θ₂ hθ₂
    linarith
  · have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, θ₁ + t • (θ₂ - θ₁) ∈ S := by
      intro t ht
      have hcomb : θ₁ + t • (θ₂ - θ₁) = (1 - t) • θ₁ + t • θ₂ := by module
      rw [hcomb]
      exact hS hθ₁ hθ₂ (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    have hdesc := Optimization.descent_lemma_of_gradient_lipschitzOn_segment
      zero_le_one hseg hdiff hlip
    have hend : θ₁ + (1 : ℝ) • (θ₂ - θ₁) = θ₂ := by module
    rw [hend, one_mul, one_pow, mul_one, norm_sub_rev θ₂ θ₁] at hdesc
    linarith

/-- Remark 3: if `f` is `C^1`, `μ`-strongly convex, and has `L`-Lipschitz
gradient (`0 ≤ L`) on a convex set `S` containing at least two distinct points (in particular
`S = univ`), then `μ ≤ L`. -/
theorem strongConvex_le_lipschitz_gradient {S : Set (EuclideanSpace ℝ (Fin m))}
    (hS : Convex ℝ S) {θ₁ θ₂ : EuclideanSpace ℝ (Fin m)} (hθ₁ : θ₁ ∈ S) (hθ₂ : θ₂ ∈ S)
    (hne : θ₁ ≠ θ₂) {f : EuclideanSpace ℝ (Fin m) → ℝ} (hf : ContDiff ℝ 1 f)
    {μ L : ℝ} (hL_nonneg : 0 ≤ L) (hstrong : StrongConvexOn S μ f)
    (hlip : ∀ x ∈ S, ∀ y ∈ S, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖) :
    μ ≤ L := by
  rcases le_or_gt μ 0 with hμ_nonpos | hμ_pos
  · exact hμ_nonpos.trans hL_nonneg
  · have hgrad : ∀ z ∈ S, HasGradientAt f (gradient f z) z :=
      fun z _ ↦ (hf.differentiable one_ne_zero z).hasGradientAt
    have hlow := (strongConvexOn_iff_tangent_le_of_hasGradientAt hS hgrad).mp hstrong
      θ₁ hθ₁ θ₂ hθ₂
    have hconv : ConvexOn ℝ S f := hstrong.convexOn fun r ↦ by positivity
    have hhigh := (descent_lemma_of_convexOn_lipschitzGradient hS hf hconv hlip hθ₁ hθ₂).2
    have hdist_pos : 0 < ‖θ₂ - θ₁‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm))
    rw [norm_sub_rev θ₁ θ₂] at hhigh
    nlinarith

/-- Consequence of Remark 3: under the hypotheses of
`strongConvex_le_lipschitz_gradient`, if `0 < μ` and `η_c ≤ 1 / L`, then `η_c ≤ 1 / μ`. -/
theorem stepSize_const_le_inv_strongConvex {S : Set (EuclideanSpace ℝ (Fin m))}
    (hS : Convex ℝ S) {θ₁ θ₂ : EuclideanSpace ℝ (Fin m)} (hθ₁ : θ₁ ∈ S) (hθ₂ : θ₂ ∈ S)
    (hne : θ₁ ≠ θ₂) {f : EuclideanSpace ℝ (Fin m) → ℝ} (hf : ContDiff ℝ 1 f)
    {μ L η_c : ℝ} (hμ : 0 < μ) (hL_nonneg : 0 ≤ L) (hstrong : StrongConvexOn S μ f)
    (hlip : ∀ x ∈ S, ∀ y ∈ S, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖)
    (hηL : η_c ≤ 1 / L) :
    η_c ≤ 1 / μ :=
  hηL.trans (one_div_le_one_div_of_le hμ
    (strongConvex_le_lipschitz_gradient hS hθ₁ hθ₂ hne hf hL_nonneg hstrong hlip))

end DescentLemmaAndParameterOrder

section ChannelExpectation

variable {N : ℕ}

/-- Lemma 2: when the positive channel coefficients `α_1, ..., α_N` are
independent and identically distributed, each normalized channel coefficient satisfies
`E[h_i] = 1 / N`. -/
theorem integral_normalizedChannel_eq_inv_card [NeZero N]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α : Fin N → Ω → ℝ}
    (hpos : ∀ i : Fin N, ∀ ω : Ω, 0 < α i ω)
    (hindep : iIndepFun α P)
    (hident : ∀ i j : Fin N, IdentDistrib (α i) (α j) P P)
    (hmeas : ∀ i : Fin N, Measurable (α i)) (i : Fin N) :
    ∫ ω, normalizedChannel (fun j ↦ α j ω) i ∂P = 1 / (N : ℝ) := by
  have hint : ∀ j : Fin N, Integrable (fun ω ↦ normalizedChannel (fun k ↦ α k ω) j) P := by
    intro j
    refine Integrable.of_bound (measurable_normalizedChannel hmeas j).aestronglyMeasurable 1 ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (normalizedChannel_nonneg (fun k ↦ hpos k ω) j)]
    exact normalizedChannel_le_one (fun k ↦ hpos k ω) j
  have heq_all : ∀ j : Fin N,
      ∫ ω, normalizedChannel (fun k ↦ α k ω) i ∂P =
        ∫ ω, normalizedChannel (fun k ↦ α k ω) j ∂P := by
    intro j
    let σ : Equiv.Perm (Fin N) := Equiv.swap i j
    have hindep_perm : iIndepFun (fun k : Fin N ↦ α (σ k)) P :=
      hindep.precomp σ.injective
    have hmap_perm : P.map (fun ω (k : Fin N) ↦ α (σ k) ω) =
        P.map (fun ω (k : Fin N) ↦ α k ω) := by
      rw [hindep_perm.map_fun_eq_pi_map (fun k ↦ (hmeas (σ k)).aemeasurable),
        hindep.map_fun_eq_pi_map (fun k ↦ (hmeas k).aemeasurable)]
      congr 1
      funext k
      exact (hident (σ k) k).map_eq
    have hid_vec : IdentDistrib (fun ω (k : Fin N) ↦ α (σ k) ω)
        (fun ω (k : Fin N) ↦ α k ω) P P :=
      { aemeasurable_fst := (Measurable.of_eval fun k ↦ hmeas (σ k)).aemeasurable
        aemeasurable_snd := (Measurable.of_eval fun k ↦ hmeas k).aemeasurable
        map_eq := hmap_perm }
    let Φ : (Fin N → ℝ) → ℝ := fun v ↦ normalizedChannel v j
    have hΦ : Measurable Φ :=
      (measurable_pi_apply j).div (Finset.measurable_sum _ fun k _ ↦ measurable_pi_apply k)
    have hid_norm : IdentDistrib (Φ ∘ fun ω (k : Fin N) ↦ α (σ k) ω)
        (Φ ∘ fun ω (k : Fin N) ↦ α k ω) P P :=
      hid_vec.comp hΦ
    have hperm_apply : (Φ ∘ fun ω (k : Fin N) ↦ α (σ k) ω) =
        fun ω ↦ normalizedChannel (fun k ↦ α k ω) i := by
      funext ω
      simp only [Function.comp_apply, Φ, normalizedChannel_def, σ, Equiv.swap_apply_right]
      congr 1
      exact Equiv.sum_comp (Equiv.swap i j) (fun k ↦ α k ω)
    rw [← hperm_apply]
    exact hid_norm.integral_eq
  have hint_sum : ∀ s : Finset (Fin N),
      Integrable (fun ω ↦ ∑ j ∈ s, normalizedChannel (fun k ↦ α k ω) j) P ∧
        ∫ ω, ∑ j ∈ s, normalizedChannel (fun k ↦ α k ω) j ∂P =
          ∑ j ∈ s, ∫ ω, normalizedChannel (fun k ↦ α k ω) j ∂P := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact ⟨(hint a).add ih.1, by rw [integral_add (hint a) ih.1, ih.2]⟩
  have hsum : ∑ j : Fin N, ∫ ω, normalizedChannel (fun k ↦ α k ω) j ∂P = 1 := by
    rw [← (hint_sum Finset.univ).2]
    simp only [sum_normalizedChannel_eq_one (fun k ↦ hpos k _), integral_const, probReal_univ,
      one_smul]
  have hconst_sum : ∑ j : Fin N, ∫ ω, normalizedChannel (fun k ↦ α k ω) j ∂P =
      (N : ℝ) * ∫ ω, normalizedChannel (fun k ↦ α k ω) i ∂P := by
    simp only [← heq_all, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [hconst_sum] at hsum
  exact (eq_div_iff_mul_eq hN_ne).mpr (by linarith)

end ChannelExpectation

end Papers.arxiv_2305_04630

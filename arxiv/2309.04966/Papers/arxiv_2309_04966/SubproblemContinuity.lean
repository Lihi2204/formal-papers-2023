module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian-Wen Peng, Jen-Chih Yao, "The
   Quasi-Newton Method for the Composite Multiobjective Optimization Problems",
   arXiv:2309.04966 (v1), https://arxiv.org/abs/2309.04966v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_04966.Subproblem

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Sequences
import TauCeti.Analysis.Calculus.Gradient

/-!
# Parametric Continuity and Sequential Closedness of the Quasi-Newton Subproblem

This module formalizes the parametric continuity and sequential closedness of the quasi-Newton
search direction `quasiNewtonDir g h B` and optimal subproblem value `quasiNewtonVal g h B` on
`EuclideanSpace ℝ (Fin n)`:

1. **Joint continuity of the subproblem objective**: `(x, d) ↦ subproblemComp g h B i x d` and
   `(x, d) ↦ subproblemObj g h B x d` when `g i` are `C¹`, `h i` are convex, and `B i` are
   continuous.
2. **Parametric continuity and sequential closedness**: continuity of `quasiNewtonDir g h B` and
   `quasiNewtonVal g h B` (with `C²` specializations) and sequential closedness under convergent
   iterates `xSeq → xStar`, `d(xSeq k) → dStar`, `α(xSeq k) → αStar`.
3. **Discontinuity counterexample**: a `1`-dimensional (`n = 1, m = 1`) witness with `C²`
   `1`-strongly convex `g`, `h = 0`, and uniformly `1`-positive-definite step-discontinuous `B`
   showing that omitting continuity of `B` breaks continuity and sequential closedness of both
   `quasiNewtonDir` and `quasiNewtonVal`.
4. **Non-degenerate composite subproblem witness**: an explicit `n = 2, m = 2` instance with
   nonsmooth norm regularizers simultaneously satisfying the subproblem hypotheses, parametric
   continuity, strict descent, quadratic decrease, and a positive Armijo interval.

## Main declarations

- `Papers.arxiv_2309_04966.continuous_uncurry_subproblemComp`,
  `Papers.arxiv_2309_04966.continuous_uncurry_subproblemObj`.
- `Papers.arxiv_2309_04966.continuous_quasiNewtonDir`,
  `Papers.arxiv_2309_04966.continuous_quasiNewtonVal`,
  `Papers.arxiv_2309_04966.continuous_quasiNewtonDir_of_contDiff_two`,
  `Papers.arxiv_2309_04966.continuous_quasiNewtonVal_of_contDiff_two`,
  `Papers.arxiv_2309_04966.quasiNewtonDir_eq_of_tendsto`,
  `Papers.arxiv_2309_04966.quasiNewtonVal_eq_of_tendsto`.
- `Papers.arxiv_2309_04966.counterexample_discontinuous_quasiNewtonDir_and_val`,
  `Papers.arxiv_2309_04966.exists_nontrivial_subproblem_witness`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2309.04966v1`):

- Section 3, Lemma 3.5 and Corollary 3.1(i)–(ii): `continuous_uncurry_subproblemComp`,
  `continuous_uncurry_subproblemObj`, `continuous_quasiNewtonDir`, `continuous_quasiNewtonVal`,
  `continuous_quasiNewtonDir_of_contDiff_two`, `continuous_quasiNewtonVal_of_contDiff_two`,
  `quasiNewtonDir_eq_of_tendsto`, `quasiNewtonVal_eq_of_tendsto`.

## Formalization Notes

Anchored to `main.tex` (`arXiv:2309.04966v1`):

1. **Lemma 3.5 and Corollary 3.1 (`main.tex` lines 343–359)**: The proof of Lemma 3.5 states that
   `θ(x, d)` is jointly continuous in `(x, d)` without assuming continuity of `x ↦ B_i(x)`. When
   `B_i(x)` is uniformly positive definite at every `x` (`σ_i = 1`) with a jump discontinuity at
   `0`, both `d(·)` and `α(·)` fail to be continuous and Corollary 3.1(i)–(ii) fails along a
   convergent sequence (`counterexample_discontinuous_quasiNewtonDir_and_val`). Adding
   `∀ i, Continuous (B i)` restores joint continuity of `θ` and continuity of `d(·)` and `α(·)`.
-/

@[expose] public section

namespace Papers.arxiv_2309_04966

open Filter Set Matrix
open scoped Topology InnerProductSpace

/-! ### Parametric Continuity and Sequential Closedness of `d(·)` and `α(·)` -/

section ParametricContinuityHelpers

private lemma continuousAt_of_isMinOn {n : ℕ}
    {θ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {dMap : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    (hθ : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ θ p.1 p.2))
    (hmin : ∀ x, IsMinOn (θ x) Set.univ (dMap x))
    (huniq : ∀ dBar, IsMinOn (θ x₀) Set.univ dBar → dBar = dMap x₀)
    (hbound : ∀ x ∈ Metric.closedBall x₀ 1, ‖dMap x‖ ≤ R) :
    ContinuousAt dMap x₀ := by
  rw [ContinuousAt, tendsto_nhds_iff_seq_tendsto]
  intro xSeq hxSeq
  let C : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 R
  have hC_comp : IsCompact C := isCompact_closedBall 0 R
  have hev_C : ∀ᶠ k in atTop, dMap (xSeq k) ∈ C := by
    filter_upwards [hxSeq.eventually (Metric.closedBall_mem_nhds x₀ zero_lt_one)] with k hk
    simpa [C] using hbound (xSeq k) hk
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε_pos, hfreq_dist⟩ := hnot
  have hfreq : ∃ᶠ k in atTop, ε ≤ dist (dMap (xSeq k)) (dMap x₀) ∧ dMap (xSeq k) ∈ C := by
    rw [Filter.frequently_atTop]
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev_C
    intro N
    obtain ⟨k, hk_ge, hk_dist⟩ := hfreq_dist (max N N₀)
    exact ⟨k, (le_max_left N N₀).trans hk_ge, hk_dist, hN₀ k ((le_max_right N N₀).trans hk_ge)⟩
  obtain ⟨φ, hφ_mono, hφ_mem⟩ := extraction_of_frequently_atTop hfreq
  obtain ⟨dBar, _, ψ, hψ_mono, hdBar_lim⟩ :=
    hC_comp.tendsto_subseq (x := fun j ↦ dMap (xSeq (φ j))) (fun j ↦ (hφ_mem j).2)
  let ySeq : ℕ → EuclideanSpace ℝ (Fin n) := fun j ↦ xSeq (φ (ψ j))
  let vSeq : ℕ → EuclideanSpace ℝ (Fin n) := fun j ↦ dMap (ySeq j)
  have hySeq : Tendsto ySeq atTop (𝓝 x₀) :=
    (hxSeq.comp (hφ_mono.comp hψ_mono).tendsto_atTop).congr fun _ ↦ rfl
  have hvSeq : Tendsto vSeq atTop (𝓝 dBar) := hdBar_lim.congr fun _ ↦ rfl
  have hdBar_min : IsMinOn (θ x₀) Set.univ dBar := fun u _ ↦ by
    have hleft : Tendsto (fun j ↦ θ (ySeq j) (vSeq j)) atTop (𝓝 (θ x₀ dBar)) :=
      ((hθ.tendsto (x₀, dBar)).comp (hySeq.prodMk_nhds hvSeq)).congr fun _ ↦ rfl
    have hright : Tendsto (fun j ↦ θ (ySeq j) u) atTop (𝓝 (θ x₀ u)) :=
      ((hθ.tendsto (x₀, u)).comp (hySeq.prodMk_nhds tendsto_const_nhds)).congr fun _ ↦ rfl
    exact le_of_tendsto_of_tendsto hleft hright
      (Eventually.of_forall fun j ↦ hmin (ySeq j) (mem_univ u))
  have hdBar_eq : dBar = dMap x₀ := huniq dBar hdBar_min
  have hdist_lim : Tendsto (fun j ↦ dist (vSeq j) (dMap x₀)) atTop (𝓝 (dist dBar (dMap x₀))) :=
    hvSeq.dist tendsto_const_nhds
  rw [hdBar_eq, dist_self] at hdist_lim
  have hε_le_zero : ε ≤ 0 :=
    ge_of_tendsto hdist_lim (Eventually.of_forall fun j ↦ (hφ_mem (ψ j)).1)
  linarith

private lemma continuous_diag_apply {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {F : X → Y → Z} {dMap : X → Y}
    (hF : Continuous (fun p : X × Y ↦ F p.1 p.2)) (hd : Continuous dMap) :
    Continuous (fun x ↦ F x (dMap x)) :=
  hF.comp (continuous_id.prodMk hd)

end ParametricContinuityHelpers

section ParametricContinuity

private lemma continuous_finset_sup'_aux {X ι : Type*} [TopologicalSpace X] {s : Finset ι}
    (hs : s.Nonempty) {φ : ι → X → ℝ} (hφ : ∀ i ∈ s, Continuous (φ i)) :
    Continuous (fun p : X ↦ s.sup' hs (fun i ↦ φ i p)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hφ a (Finset.mem_singleton_self a)
  | cons a t hat ht ih =>
    have hmax := (hφ a (Finset.mem_cons_self a t)).sup
      (ih fun i hi ↦ hφ i (Finset.mem_cons_of_mem hi))
    simpa only [Finset.sup'_cons ht] using hmax

private lemma continuous_finset_inf'_aux {X ι : Type*} [TopologicalSpace X] {s : Finset ι}
    (hs : s.Nonempty) {φ : ι → X → ℝ} (hφ : ∀ i ∈ s, Continuous (φ i)) :
    Continuous (fun p : X ↦ s.inf' hs (fun i ↦ φ i p)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hφ a (Finset.mem_singleton_self a)
  | cons a t hat ht ih =>
    have hmin := (hφ a (Finset.mem_cons_self a t)).inf
      (ih fun i hi ↦ hφ i (Finset.mem_cons_of_mem hi))
    simpa only [Finset.inf'_cons ht] using hmin

private lemma quadForm_continuous_of_continuous {X : Type*} [TopologicalSpace X] {n : ℕ}
    {M : X → Matrix (Fin n) (Fin n) ℝ} {v : X → EuclideanSpace ℝ (Fin n)}
    (hM : Continuous M) (hv : Continuous v) :
    Continuous (fun p : X ↦ (v p).ofLp ⬝ᵥ (M p *ᵥ (v p).ofLp)) := by
  have hcoord : ∀ q : Fin n, Continuous (fun p : X ↦ (v p).ofLp q) :=
    fun q ↦ (EuclideanSpace.proj (𝕜 := ℝ) q).continuous.comp hv
  have hentry : ∀ q r : Fin n, Continuous (fun p : X ↦ M p q r) :=
    fun q r ↦ (continuous_apply r).comp ((continuous_apply q).comp hM)
  have heq : (fun p : X ↦ (v p).ofLp ⬝ᵥ (M p *ᵥ (v p).ofLp)) =
      fun p : X ↦ ∑ q : Fin n, (v p).ofLp q * ∑ r : Fin n, M p q r * (v p).ofLp r := by
    ext p; simp [dotProduct, mulVec]
  rw [heq]
  exact continuous_finsetSum _ fun q _ ↦
    (hcoord q).mul (continuous_finsetSum _ fun r _ ↦ (hentry q r).mul (hcoord r))

private lemma quadForm_smul {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (c : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    (c • z).ofLp ⬝ᵥ (M *ᵥ (c • z).ofLp) = c ^ 2 * (z.ofLp ⬝ᵥ (M *ᵥ z.ofLp)) := by
  change (c • z.ofLp) ⬝ᵥ (M *ᵥ (c • z.ofLp)) = _
  rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- Joint continuity of `(x, d) ↦ subproblemComp g h B i x d` when `g i` is `C¹`, `h i` is convex,
and `B i` is continuous. -/
theorem continuous_uncurry_subproblemComp {m n : ℕ}
    {g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {B : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {i : Fin m}
    (hg : ContDiff ℝ 1 (g i)) (hh : ConvexOn ℝ Set.univ (h i)) (hB : Continuous (B i)) :
    Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      subproblemComp g h B i p.1 p.2) := by
  have hh_cont : Continuous (h i) := continuousOn_univ.mp (hh.continuousOn isOpen_univ)
  have hgrad_cont : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      gradient (g i) p.1) := (hg.continuous_gradient one_ne_zero).comp continuous_fst
  have hlin : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ⟪gradient (g i) p.1, p.2⟫_ℝ) := hgrad_cont.inner continuous_snd
  have hquad : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      (1 / 2 : ℝ) * (p.2.ofLp ⬝ᵥ (B i p.1 *ᵥ p.2.ofLp))) :=
    continuous_const.mul
      (quadForm_continuous_of_continuous (hB.comp continuous_fst) continuous_snd)
  exact ((hlin.add hquad).add (hh_cont.comp (continuous_fst.add continuous_snd))).sub
    (hh_cont.comp continuous_fst)

variable {m n : ℕ} [NeZero m]

/-- Joint continuity of `(x, d) ↦ subproblemObj g h B x d` when every `g i` is `C¹`, every `h i`
is convex, and every `B i` is continuous. -/
theorem continuous_uncurry_subproblemObj {g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {B : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hg : ∀ i : Fin m, ContDiff ℝ 1 (g i)) (hh : ∀ i : Fin m, ConvexOn ℝ Set.univ (h i))
    (hB : ∀ i : Fin m, Continuous (B i)) :
    Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      subproblemObj g h B p.1 p.2) :=
  continuous_finset_sup'_aux Finset.univ_nonempty fun i _ ↦
    continuous_uncurry_subproblemComp (hg i) (hh i) (hB i)

private lemma exists_local_uniform_modulus
    {B : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hB_pos : ∀ x : EuclideanSpace ℝ (Fin n), IsUniformlyPosDefApprox B x)
    (hB_cont : ∀ i : Fin m, Continuous (B i)) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∃ σ₀ > 0, ∀ x ∈ Metric.closedBall x₀ 1, ∀ i : Fin m, ∀ z : EuclideanSpace ℝ (Fin n),
      σ₀ * ‖z‖ ^ 2 ≤ z.ofLp ⬝ᵥ (B i x *ᵥ z.ofLp) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, zero_lt_one, fun _ _ _ z ↦ ?_⟩
    have hz : z = 0 := Subsingleton.elim z 0
    subst hz; simp
  · let K : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall x₀ 1
    let S : Set (EuclideanSpace ℝ (Fin n)) := Metric.sphere 0 1
    let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
    have hKS_comp : IsCompact (K ×ˢ S) := (isCompact_closedBall x₀ 1).prod (isCompact_sphere 0 1)
    have hKS_ne : (K ×ˢ S).Nonempty :=
      ⟨(x₀, e₀), Metric.mem_closedBall_self zero_le_one, by simp [S, e₀]⟩
    let ψ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ :=
      fun p ↦ Finset.univ.inf' Finset.univ_nonempty (fun i ↦ p.2.ofLp ⬝ᵥ (B i p.1 *ᵥ p.2.ofLp))
    have hψ_cont : Continuous ψ :=
      continuous_finset_inf'_aux Finset.univ_nonempty fun i _ ↦
        quadForm_continuous_of_continuous ((hB_cont i).comp continuous_fst) continuous_snd
    obtain ⟨⟨x₁, z₁⟩, hmem, hmin⟩ := hKS_comp.exists_isMinOn hKS_ne hψ_cont.continuousOn
    have hz₁_norm : ‖z₁‖ = 1 := by simpa [S] using hmem.2
    have hz₁_ne : z₁.ofLp ≠ 0 := fun h0 ↦ by
      have : z₁ = 0 := by ext k; exact congrFun h0 k
      simp [this] at hz₁_norm
    have hσ₀_pos : 0 < ψ (x₁, z₁) := by
      rw [Finset.lt_inf'_iff]
      intro i _
      simpa using ((hB_pos x₁).posDef i).dotProduct_mulVec_pos hz₁_ne
    refine ⟨ψ (x₁, z₁), hσ₀_pos, fun x hx i z ↦ ?_⟩
    by_cases hz : z = 0
    · subst hz; simp
    · have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have hu_mem : (x, ‖z‖⁻¹ • z) ∈ K ×ˢ S :=
        ⟨hx, by simp [S, norm_smul, inv_mul_cancel₀ hnz.ne']⟩
      have hle : ψ (x₁, z₁) ≤ (‖z‖⁻¹ • z).ofLp ⬝ᵥ (B i x *ᵥ (‖z‖⁻¹ • z).ofLp) :=
        (hmin hu_mem).trans (Finset.inf'_le _ (Finset.mem_univ i))
      rw [quadForm_smul] at hle
      have hmul := mul_le_mul_of_nonneg_right hle (sq_nonneg ‖z‖)
      have hcancel : (‖z‖⁻¹) ^ 2 * (z.ofLp ⬝ᵥ (B i x *ᵥ z.ofLp)) * ‖z‖ ^ 2 =
          z.ofLp ⬝ᵥ (B i x *ᵥ z.ofLp) := by field_simp [hnz.ne']
      rwa [hcancel] at hmul

private lemma exists_local_dir_bound {g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {B : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hg : ∀ i : Fin m, ContDiff ℝ 1 (g i)) (hh : ∀ i : Fin m, ConvexOn ℝ Set.univ (h i))
    (hB_pos : ∀ x : EuclideanSpace ℝ (Fin n), IsUniformlyPosDefApprox B x)
    (hB_cont : ∀ i : Fin m, Continuous (B i)) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∃ R ≥ 0, ∀ x ∈ Metric.closedBall x₀ 1, ‖quasiNewtonDir g h B x‖ ≤ R := by
  let K : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall x₀ 1
  have hK_comp : IsCompact K := isCompact_closedBall x₀ 1
  have hK_ne : K.Nonempty := ⟨x₀, Metric.mem_closedBall_self zero_le_one⟩
  obtain ⟨σ₀, hσ₀_pos, hσ₀_le⟩ := exists_local_uniform_modulus hB_pos hB_cont x₀
  obtain ⟨ξ₀, hξ₀⟩ := nonempty_convexSubdiff_of_convexOn (hh 0) (x := x₀)
  have hh0_cont : Continuous (h 0) := continuousOn_univ.mp ((hh 0).continuousOn isOpen_univ)
  let φ₁ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ‖gradient (g 0) x‖ + ‖ξ₀‖
  let φ₂ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ |h 0 x - h 0 x₀| + ‖ξ₀‖ * ‖x - x₀‖
  have hφ₁_cont : Continuous φ₁ :=
    ((hg 0).continuous_gradient one_ne_zero).norm.add continuous_const
  have hφ₂_cont : Continuous φ₂ :=
    (hh0_cont.sub continuous_const).abs.add
      (continuous_const.mul (continuous_id.sub continuous_const).norm)
  obtain ⟨y₁, _, hy₁_max⟩ := hK_comp.exists_isMaxOn hK_ne hφ₁_cont.continuousOn
  obtain ⟨y₂, _, hy₂_max⟩ := hK_comp.exists_isMaxOn hK_ne hφ₂_cont.continuousOn
  let C₁ : ℝ := φ₁ y₁
  let C₂ : ℝ := φ₂ y₂
  have hC₂_nn : 0 ≤ C₂ := by dsimp [C₂, φ₂]; positivity
  let R : ℝ := max 1 ((2 / σ₀) * (C₁ + C₂))
  refine ⟨R, zero_le_one.trans (le_max_left _ _), fun x hx ↦ ?_⟩
  let d := quasiNewtonDir g h B x
  have hcomp_le : subproblemComp g h B 0 x d ≤ 0 :=
    (subproblemComp_quasiNewtonDir_le g h B 0 x).trans
      (quasiNewtonVal_nonpos (g := g) hh (hB_pos x))
  rw [subproblemComp_apply] at hcomp_le
  have hquad_ge : (σ₀ / 2) * ‖d‖ ^ 2 ≤ (1 / 2 : ℝ) * (d.ofLp ⬝ᵥ (B 0 x *ᵥ d.ofLp)) := by
    linarith [hσ₀_le x hx 0 d]
  have hlin_ge : -‖gradient (g 0) x‖ * ‖d‖ ≤ ⟪gradient (g 0) x, d⟫_ℝ := by
    linarith [(abs_le.mp (abs_real_inner_le_norm (gradient (g 0) x) d)).1]
  have hsub_ge := mem_convexSubdiff_iff.mp hξ₀ (x + d)
  rw [show x + d - x₀ = (x - x₀) + d by abel, inner_add_right] at hsub_ge
  have hξ_x : -‖ξ₀‖ * ‖x - x₀‖ ≤ ⟪ξ₀, x - x₀⟫_ℝ := by
    linarith [(abs_le.mp (abs_real_inner_le_norm ξ₀ (x - x₀))).1]
  have hξ_d : -‖ξ₀‖ * ‖d‖ ≤ ⟪ξ₀, d⟫_ℝ := by
    linarith [(abs_le.mp (abs_real_inner_le_norm ξ₀ d)).1]
  have hC₁_le : ‖gradient (g 0) x‖ + ‖ξ₀‖ ≤ C₁ := hy₁_max hx
  have hC₂_le : h 0 x - h 0 x₀ + ‖ξ₀‖ * ‖x - x₀‖ ≤ C₂ := by
    have hmax : φ₂ x ≤ C₂ := hy₂_max hx
    dsimp [φ₂] at hmax
    linarith [le_abs_self (h 0 x - h 0 x₀)]
  have hquad_ineq : (σ₀ / 2) * ‖d‖ ^ 2 ≤ C₁ * ‖d‖ + C₂ := by
    have h1 : (σ₀ / 2) * ‖d‖ ^ 2 ≤
        (‖gradient (g 0) x‖ + ‖ξ₀‖) * ‖d‖ + (h 0 x - h 0 x₀ + ‖ξ₀‖ * ‖x - x₀‖) := by nlinarith
    linarith [mul_le_mul_of_nonneg_right hC₁_le (norm_nonneg d)]
  by_cases hd1 : ‖d‖ ≤ 1
  · exact hd1.trans (le_max_left _ _)
  · push Not at hd1
    refine (le_max_right 1 ((2 / σ₀) * (C₁ + C₂))).trans' ?_
    have hC₂_mul : C₂ ≤ C₂ * ‖d‖ := le_mul_of_one_le_right hC₂_nn hd1.le
    have hdiv : (σ₀ / 2) * ‖d‖ ≤ C₁ + C₂ := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left hdiv (div_nonneg zero_le_two hσ₀_pos.le)
    have hcancel : (2 / σ₀) * ((σ₀ / 2) * ‖d‖) = ‖d‖ := by field_simp [hσ₀_pos.ne']
    rwa [hcancel] at hmul

/-- Parametric continuity of the quasi-Newton direction `x ↦ quasiNewtonDir g h B x` when every
`g i` is `C¹`, every `h i` is convex on `ℝⁿ`, `B` is pointwise positive definite, and every `B i`
is continuous. -/
theorem continuous_quasiNewtonDir {g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {B : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hg : ∀ i : Fin m, ContDiff ℝ 1 (g i)) (hh : ∀ i : Fin m, ConvexOn ℝ Set.univ (h i))
    (hB_pos : ∀ x : EuclideanSpace ℝ (Fin n), IsUniformlyPosDefApprox B x)
    (hB_cont : ∀ i : Fin m, Continuous (B i)) :
    Continuous (quasiNewtonDir g h B) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  obtain ⟨R, _, hR⟩ := exists_local_dir_bound hg hh hB_pos hB_cont x₀
  exact continuousAt_of_isMinOn
    (continuous_uncurry_subproblemObj hg hh hB_cont)
    (fun x ↦ isMinOn_quasiNewtonDir hh (hB_pos x))
    (fun _ hd ↦ ((quasiNewtonDir_eq_iff_isMinOn hh (hB_pos x₀)).mpr hd).symm)
    hR

/-- Parametric continuity of the optimal subproblem value `x ↦ quasiNewtonVal g h B x` when every
`g i` is `C¹`, every `h i` is convex on `ℝⁿ`, `B` is pointwise positive definite, and every `B i`
is continuous. -/
theorem continuous_quasiNewtonVal {g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {B : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hg : ∀ i : Fin m, ContDiff ℝ 1 (g i)) (hh : ∀ i : Fin m, ConvexOn ℝ Set.univ (h i))
    (hB_pos : ∀ x : EuclideanSpace ℝ (Fin n), IsUniformlyPosDefApprox B x)
    (hB_cont : ∀ i : Fin m, Continuous (B i)) :
    Continuous (quasiNewtonVal g h B) :=
  continuous_diag_apply
    (F := subproblemObj g h B)
    (continuous_uncurry_subproblemObj hg hh hB_cont)
    (continuous_quasiNewtonDir hg hh hB_pos hB_cont)

/-- `C²` specialization of `continuous_quasiNewtonDir`. -/
theorem continuous_quasiNewtonDir_of_contDiff_two {g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {B : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hg : ∀ i : Fin m, ContDiff ℝ 2 (g i)) (hh : ∀ i : Fin m, ConvexOn ℝ Set.univ (h i))
    (hB_pos : ∀ x : EuclideanSpace ℝ (Fin n), IsUniformlyPosDefApprox B x)
    (hB_cont : ∀ i : Fin m, Continuous (B i)) :
    Continuous (quasiNewtonDir g h B) :=
  continuous_quasiNewtonDir (fun i ↦ (hg i).of_le (by norm_num)) hh hB_pos hB_cont

/-- `C²` specialization of `continuous_quasiNewtonVal`. -/
theorem continuous_quasiNewtonVal_of_contDiff_two {g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {B : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hg : ∀ i : Fin m, ContDiff ℝ 2 (g i)) (hh : ∀ i : Fin m, ConvexOn ℝ Set.univ (h i))
    (hB_pos : ∀ x : EuclideanSpace ℝ (Fin n), IsUniformlyPosDefApprox B x)
    (hB_cont : ∀ i : Fin m, Continuous (B i)) :
    Continuous (quasiNewtonVal g h B) :=
  continuous_quasiNewtonVal (fun i ↦ (hg i).of_le (by norm_num)) hh hB_pos hB_cont

/-- Sequential closedness of `quasiNewtonDir`: if `xSeq → xStar` and `d(xSeq k) → dStar`, then
`dStar = d(xStar)`. -/
theorem quasiNewtonDir_eq_of_tendsto {g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {B : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} {xStar dStar : EuclideanSpace ℝ (Fin n)}
    (hg : ∀ i : Fin m, ContDiff ℝ 1 (g i)) (hh : ∀ i : Fin m, ConvexOn ℝ Set.univ (h i))
    (hB_pos : ∀ x : EuclideanSpace ℝ (Fin n), IsUniformlyPosDefApprox B x)
    (hB_cont : ∀ i : Fin m, Continuous (B i))
    (hx : Tendsto xSeq atTop (𝓝 xStar))
    (hd : Tendsto (fun k ↦ quasiNewtonDir g h B (xSeq k)) atTop (𝓝 dStar)) :
    dStar = quasiNewtonDir g h B xStar :=
  tendsto_nhds_unique hd (((continuous_quasiNewtonDir hg hh hB_pos hB_cont).tendsto xStar).comp hx)

/-- Sequential closedness of `quasiNewtonVal`: if `xSeq → xStar` and `α(xSeq k) → αStar`, then
`αStar = α(xStar)`. -/
theorem quasiNewtonVal_eq_of_tendsto {g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {B : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} {xStar : EuclideanSpace ℝ (Fin n)} {αStar : ℝ}
    (hg : ∀ i : Fin m, ContDiff ℝ 1 (g i)) (hh : ∀ i : Fin m, ConvexOn ℝ Set.univ (h i))
    (hB_pos : ∀ x : EuclideanSpace ℝ (Fin n), IsUniformlyPosDefApprox B x)
    (hB_cont : ∀ i : Fin m, Continuous (B i))
    (hx : Tendsto xSeq atTop (𝓝 xStar))
    (hα : Tendsto (fun k ↦ quasiNewtonVal g h B (xSeq k)) atTop (𝓝 αStar)) :
    αStar = quasiNewtonVal g h B xStar :=
  tendsto_nhds_unique hα (((continuous_quasiNewtonVal hg hh hB_pos hB_cont).tendsto xStar).comp hx)

end ParametricContinuity

section Erratum2Counterexample

/-- One-dimensional counterexample (`n = 1, m = 1`) with `C²` `1`-strongly convex `g`, convex
`h = 0`, and uniformly `1`-positive-definite step-discontinuous `B`, demonstrating that omitting
continuity of `B` breaks continuity and sequential closedness of both `quasiNewtonDir` and
`quasiNewtonVal`. -/
theorem counterexample_discontinuous_quasiNewtonDir_and_val :
    ∃ (g h : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ)
      (B : Fin 1 → EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ)
      (xSeq : ℕ → EuclideanSpace ℝ (Fin 1))
      (xStar dStar : EuclideanSpace ℝ (Fin 1)) (αStar : ℝ),
      (∀ i, ContDiff ℝ 2 (g i)) ∧
      (∀ i, StrongConvexOn Set.univ 1 (g i)) ∧
      (∀ i, ConvexOn ℝ Set.univ (h i)) ∧
      (∀ x, HasPosDefModuli B x (fun _ ↦ 1)) ∧
      Tendsto xSeq atTop (𝓝 xStar) ∧
      Tendsto (fun k ↦ quasiNewtonDir g h B (xSeq k)) atTop (𝓝 dStar) ∧
      dStar ≠ quasiNewtonDir g h B xStar ∧
      Tendsto (fun k ↦ quasiNewtonVal g h B (xSeq k)) atTop (𝓝 αStar) ∧
      αStar ≠ quasiNewtonVal g h B xStar ∧
      ¬ Continuous (quasiNewtonDir g h B) ∧
      ¬ Continuous (quasiNewtonVal g h B) := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let g : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ (1 / 2 : ℝ) * ‖x - e₀‖ ^ 2
  let h : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ ↦ 0
  let B : Fin 1 → EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ := fun _ x ↦
    if x.ofLp 0 ≤ 0 then (1 : Matrix (Fin 1) (Fin 1) ℝ) else (2 : Matrix (Fin 1) (Fin 1) ℝ)
  let xSeq : ℕ → EuclideanSpace ℝ (Fin 1) := fun k ↦ EuclideanSpace.single 0 (1 / ((k : ℝ) + 1))
  let dStar : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 / 2 : ℝ)
  have hsingle0 : ∀ t : ℝ, (EuclideanSpace.single (0 : Fin 1) t).ofLp 0 = t := fun t ↦ by simp
  have dinner1 : ∀ u v : EuclideanSpace ℝ (Fin 1), ⟪u, v⟫_ℝ = u.ofLp 0 * v.ofLp 0 := fun u v ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    have huniv : (Finset.univ : Finset (Fin 1)) = {0} := rfl
    simp only [dotProduct, huniv, Finset.sum_singleton, star_trivial]; ring
  have dquad1 : ∀ (M : Matrix (Fin 1) (Fin 1) ℝ) (u : EuclideanSpace ℝ (Fin 1)),
      u.ofLp ⬝ᵥ (M *ᵥ u.ofLp) = M 0 0 * (u.ofLp 0) ^ 2 := fun M u ↦ by
    have huniv : (Finset.univ : Finset (Fin 1)) = {0} := rfl
    simp only [dotProduct, mulVec, huniv, Finset.sum_singleton]; ring
  have hnorm_sq_fin1 : ∀ z : EuclideanSpace ℝ (Fin 1), ‖z‖ ^ 2 = (z.ofLp 0) ^ 2 := fun z ↦ by
    rw [← real_inner_self_eq_norm_sq, dinner1]; ring
  have hg_c2 : ∀ i, ContDiff ℝ 2 (g i) :=
    fun _ ↦ contDiff_const.mul ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const))
  have hg_sc : ∀ i, StrongConvexOn Set.univ 1 (g i) := fun _ ↦ by
    rw [strongConvexOn_iff_convex]
    have haff : (fun x : EuclideanSpace ℝ (Fin 1) ↦ g 0 x - 1 / 2 * ‖x‖ ^ 2) =
        fun x ↦ ⟪-e₀, x⟫_ℝ + (1 / 2 : ℝ) * ‖e₀‖ ^ 2 := by
      ext x; dsimp [g]; rw [norm_sub_sq_real, inner_neg_left, real_inner_comm x e₀]; ring
    rw [haff]
    exact ((innerSL ℝ (-e₀)).toLinearMap.convexOn convex_univ).add
      (convexOn_const ((1 / 2 : ℝ) * ‖e₀‖ ^ 2) convex_univ)
  have hh_cvx : ∀ i, ConvexOn ℝ Set.univ (h i) := fun _ ↦ convexOn_const (0 : ℝ) convex_univ
  have hB_mod : ∀ x, HasPosDefModuli B x (fun _ ↦ 1) := fun x _ ↦ by
    refine ⟨?_, zero_lt_one, fun z ↦ ?_⟩
    · dsimp [B]; split_ifs; exacts [Matrix.isSymm_one, by ext p q; fin_cases p; fin_cases q; rfl]
    · rw [one_mul, hnorm_sq_fin1 z, dquad1]
      dsimp [B]; split_ifs
      · simp
      · have htwo : (2 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = 2 := rfl
        rw [htwo]; nlinarith [sq_nonneg (z.ofLp 0)]
  have hgrad : ∀ x : EuclideanSpace ℝ (Fin 1), gradient (g 0) x = x - e₀ := fun x ↦ by
    have hg_smul : g 0 = (1 / 2 : ℝ) • fun y : EuclideanSpace ℝ (Fin 1) ↦ ‖y - e₀‖ ^ 2 := by
      ext y; simp [g]
    rw [hg_smul, TauCeti.gradient_const_smul,
      (TauCeti.hasGradientAt_norm_sq_sub (x₀ := e₀) x).gradient]
    simp [smul_smul]
  have hobj_eval : ∀ x d : EuclideanSpace ℝ (Fin 1),
      subproblemObj g h B x d =
        (x.ofLp 0 - 1) * d.ofLp 0 + (1 / 2 : ℝ) * (B 0 x 0 0 * (d.ofLp 0) ^ 2) := fun x d ↦ by
    have huniv : (Finset.univ : Finset (Fin 1)) = {0} := rfl
    rw [subproblemObj_def]
    simp only [huniv, Finset.sup'_singleton, subproblemComp_apply, hgrad, h, add_zero, sub_zero,
      dinner1, dquad1, WithLp.ofLp_sub, Pi.sub_apply, e₀, hsingle0]
  have hd_zero : quasiNewtonDir g h B 0 = e₀ := by
    rw [quasiNewtonDir_eq_iff_isMinOn hh_cvx ⟨fun _ ↦ 1, hB_mod 0⟩]
    intro d _
    change subproblemObj g h B 0 e₀ ≤ subproblemObj g h B 0 d
    rw [hobj_eval, hobj_eval]
    have hB0 : B 0 0 0 0 = 1 := by simp [B]
    have he0 : e₀.ofLp 0 = 1 := hsingle0 1
    have hz0 : (0 : EuclideanSpace ℝ (Fin 1)).ofLp 0 = 0 := rfl
    rw [hB0, he0, hz0]
    nlinarith [sq_nonneg (d.ofLp 0 - 1)]
  have hval_zero : quasiNewtonVal g h B 0 = -(1 / 2 : ℝ) := by
    rw [quasiNewtonVal_def, hd_zero, hobj_eval]
    have hB0 : B 0 0 0 0 = 1 := by simp [B]
    have he0 : e₀.ofLp 0 = 1 := hsingle0 1
    have hz0 : (0 : EuclideanSpace ℝ (Fin 1)).ofLp 0 = 0 := rfl
    rw [hB0, he0, hz0]; ring
  have hd_pos : ∀ x : EuclideanSpace ℝ (Fin 1), 0 < x.ofLp 0 →
      quasiNewtonDir g h B x = EuclideanSpace.single 0 ((1 - x.ofLp 0) / 2) := fun x hx ↦ by
    let dₓ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 ((1 - x.ofLp 0) / 2)
    change quasiNewtonDir g h B x = dₓ
    rw [quasiNewtonDir_eq_iff_isMinOn hh_cvx ⟨fun _ ↦ 1, hB_mod x⟩]
    intro d _
    change subproblemObj g h B x dₓ ≤ subproblemObj g h B x d
    rw [hobj_eval, hobj_eval]
    have hBx : B 0 x 0 0 = 2 := by
      have hnot : ¬ x.ofLp 0 ≤ 0 := not_le.mpr hx
      simp only [B, hnot, ↓reduceIte]; rfl
    rw [hBx, hsingle0]
    nlinarith [sq_nonneg (d.ofLp 0 - (1 - x.ofLp 0) / 2)]
  have hval_pos : ∀ x : EuclideanSpace ℝ (Fin 1), 0 < x.ofLp 0 →
      quasiNewtonVal g h B x = -((1 - x.ofLp 0) / 2) ^ 2 := fun x hx ↦ by
    rw [quasiNewtonVal_def, hd_pos x hx, hobj_eval, hsingle0]
    have hBx : B 0 x 0 0 = 2 := by
      have hnot : ¬ x.ofLp 0 ≤ 0 := not_le.mpr hx
      simp only [B, hnot, ↓reduceIte]; rfl
    rw [hBx]; ring
  have hinv_lim : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hsingle_cont : Continuous (fun t : ℝ ↦ (EuclideanSpace.single (0 : Fin 1) t :
      EuclideanSpace ℝ (Fin 1))) := by
    have heq : (fun t : ℝ ↦ (EuclideanSpace.single (0 : Fin 1) t : EuclideanSpace ℝ (Fin 1))) =
        fun t ↦ t • e₀ := by ext t p; fin_cases p; simp [e₀]
    rw [heq]; exact continuous_id.smul continuous_const
  have hxSeq_lim : Tendsto xSeq atTop (𝓝 0) := by
    have h0_eq : (EuclideanSpace.single (0 : Fin 1) (0 : ℝ)) = 0 := by
      ext p; fin_cases p; simp
    have h1 := (hsingle_cont.tendsto 0).comp hinv_lim
    rw [h0_eq] at h1
    exact h1.congr fun _ ↦ rfl
  have hxSeq_pos : ∀ k : ℕ, 0 < (xSeq k).ofLp 0 := fun k ↦ by
    change 0 < (EuclideanSpace.single (0 : Fin 1) (1 / ((k : ℝ) + 1))).ofLp 0
    rw [hsingle0]; positivity
  have hdSeq_lim : Tendsto (fun k ↦ quasiNewtonDir g h B (xSeq k)) atTop (𝓝 dStar) := by
    have hcoef : Tendsto (fun k : ℕ ↦ (1 - 1 / ((k : ℝ) + 1)) / 2) atTop (𝓝 (1 / 2 : ℝ)) := by
      have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv_lim).div_const 2
      have hnum : (1 - (0 : ℝ)) / 2 = (1 / 2 : ℝ) := by norm_num
      rwa [hnum] at h1
    exact ((hsingle_cont.tendsto (1 / 2 : ℝ)).comp hcoef).congr fun k ↦ by
      dsimp only [Function.comp_apply]
      rw [hd_pos (xSeq k) (hxSeq_pos k)]
      change EuclideanSpace.single (0 : Fin 1) ((1 - 1 / ((k : ℝ) + 1)) / 2) =
        EuclideanSpace.single (0 : Fin 1)
          ((1 - (EuclideanSpace.single (0 : Fin 1) (1 / ((k : ℝ) + 1))).ofLp 0) / 2)
      rw [hsingle0]
  have hvalSeq_lim : Tendsto (fun k ↦ quasiNewtonVal g h B (xSeq k)) atTop (𝓝 (-(1 / 4 : ℝ))) := by
    have h1 := ((((tendsto_const_nhds (x := (1 : ℝ))).sub hinv_lim).div_const 2).pow 2).neg
    have hnum : -(((1 - (0 : ℝ)) / 2) ^ 2) = -(1 / 4 : ℝ) := by norm_num
    rw [hnum] at h1
    exact h1.congr fun k ↦ by
      rw [hval_pos (xSeq k) (hxSeq_pos k)]
      change -((1 - 1 / ((k : ℝ) + 1)) / 2) ^ 2 =
        -((1 - (EuclideanSpace.single (0 : Fin 1) (1 / ((k : ℝ) + 1))).ofLp 0) / 2) ^ 2
      rw [hsingle0]
  have hd_ne : dStar ≠ quasiNewtonDir g h B 0 := by
    rw [hd_zero]; intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) heq
    rw [hsingle0, hsingle0] at h0; norm_num at h0
  have hval_ne : -(1 / 4 : ℝ) ≠ quasiNewtonVal g h B 0 := by rw [hval_zero]; norm_num
  exact ⟨g, h, B, xSeq, 0, dStar, -(1 / 4 : ℝ), hg_c2, hg_sc, hh_cvx, hB_mod,
    hxSeq_lim, hdSeq_lim, hd_ne, hvalSeq_lim, hval_ne,
    fun hc ↦ hd_ne (tendsto_nhds_unique hdSeq_lim ((hc.tendsto 0).comp hxSeq_lim)),
    fun hc ↦ hval_ne (tendsto_nhds_unique hvalSeq_lim ((hc.tendsto 0).comp hxSeq_lim))⟩

end Erratum2Counterexample

/-! ### Non-Degenerate Composite Subproblem Benchmark Witness -/

section SubproblemWitness

/-- Non-degenerate composite multiobjective subproblem witness on `n = 2, m = 2` with `C²`
`1`-strongly convex smooth parts, nonsmooth norm regularizers, continuous positive-definite matrix
approximations, and a nonstationary iterate simultaneously inhabiting the subproblem hypotheses,
parametric continuity, strict descent, quadratic decrease, and positive Armijo interval. -/
theorem exists_nontrivial_subproblem_witness :
    ∃ (g h : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (B : Fin 2 → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
      (σ : Fin 2 → ℝ) (x : EuclideanSpace ℝ (Fin 2)) (lamBar : ℝ),
      (∀ i, ContDiff ℝ 2 (g i)) ∧
      (∀ i, StrongConvexOn Set.univ 1 (g i)) ∧
      (∀ i, ConvexOn ℝ Set.univ (h i)) ∧
      (∀ i, ¬ DifferentiableAt ℝ (h i) 0) ∧
      (∀ y, HasPosDefModuli B y σ) ∧
      (∀ i, Continuous (B i)) ∧
      ¬ IsParetoStationary (cmopObj g h) x ∧
      quasiNewtonDir g h B x ≠ 0 ∧
      quasiNewtonVal g h B x ≤ -(minModulus σ / 2) * ‖quasiNewtonDir g h B x‖ ^ 2 ∧
      quasiNewtonVal g h B x < 0 ∧
      Continuous (quasiNewtonDir g h B) ∧
      Continuous (quasiNewtonVal g h B) ∧
      0 < lamBar ∧
      (∀ lam ∈ Set.Ioc 0 lamBar, ∀ i : Fin 2,
        cmopComp g h i (x + lam • quasiNewtonDir g h B x) ≤
          cmopComp g h i x + lam * (1 / 2 : ℝ) * quasiNewtonVal g h B x) := by
  let g : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2
  let h : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ y ↦ ‖y‖
  let B : Fin 2 → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ 1
  let σ : Fin 2 → ℝ := fun _ ↦ 1
  let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 2
  have hg_c2 : ∀ i : Fin 2, ContDiff ℝ 2 (g i) := fun _ ↦ contDiff_const.mul (contDiff_norm_sq ℝ)
  have hg_sc : ∀ i : Fin 2, StrongConvexOn Set.univ 1 (g i) := fun _ ↦ by
    rw [strongConvexOn_iff_convex]; simpa [g] using convexOn_const (0 : ℝ) convex_univ
  have hh_cvx : ∀ i : Fin 2, ConvexOn ℝ Set.univ (h i) := fun _ ↦ convexOn_univ_norm
  have hh_ndiff : ∀ i : Fin 2, ¬ DifferentiableAt ℝ (h i) 0 := fun _ hdiff ↦ by
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    have hlim_pos : HasDirectionalDerivAt (fun y ↦ ‖y‖) 1 0 e₀ :=
      hasDirectionalDerivAt_iff_tendsto.mpr <| tendsto_const_nhds.congr' <| by
        filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
        rw [zero_add, norm_zero, sub_zero, norm_smul, Real.norm_of_nonneg hα.le, he₀, mul_one,
          div_self hα.ne']
    have hlim_neg : HasDirectionalDerivAt (fun y ↦ ‖y‖) 1 0 (-e₀) :=
      hasDirectionalDerivAt_iff_tendsto.mpr <| tendsto_const_nhds.congr' <| by
        filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
        rw [zero_add, norm_zero, sub_zero, norm_smul, Real.norm_of_nonneg hα.le, norm_neg, he₀,
          mul_one, div_self hα.ne']
    have eq1 := (hasDirectionalDerivAt_of_differentiableAt (d := e₀) hdiff).directionalDeriv_eq.symm
      |>.trans hlim_pos.directionalDeriv_eq
    have eq2 :=
      (hasDirectionalDerivAt_of_differentiableAt (d := -e₀) hdiff).directionalDeriv_eq.symm
      |>.trans hlim_neg.directionalDeriv_eq
    rw [inner_neg_right] at eq2; linarith
  have hB_mod : ∀ y, HasPosDefModuli B y σ := fun y _ ↦ by
    refine ⟨Matrix.isSymm_one, zero_lt_one, fun z ↦ ?_⟩
    dsimp [σ, B]
    rw [one_mul, one_mulVec]
    have hid : z.ofLp ⬝ᵥ z.ofLp = ‖z‖ ^ 2 := by
      have h1 := real_inner_self_eq_norm_sq z
      rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h1
    exact hid.symm.le
  have hB_pos : ∀ y, IsUniformlyPosDefApprox B y := fun y ↦ ⟨σ, hB_mod y⟩
  have hB_cont : ∀ i : Fin 2, Continuous (B i) := fun _ ↦ continuous_const
  have hg_diff : ∀ i : Fin 2, DifferentiableAt ℝ (g i) x :=
    fun i ↦ ((hg_c2 i).differentiable (by norm_num)).differentiableAt
  have hnot_stat : ¬ IsParetoStationary (cmopObj g h) x := fun hstat ↦ by
    have hw := hstat.isWeaklyParetoOptimum_of_convex fun i ↦
      convexOn_cmopComp zero_le_one (hg_sc i) (hh_cvx i)
    rw [isWeaklyParetoOptimum_iff] at hw
    refine hw ⟨0, fun i ↦ ?_⟩
    rw [cmopObj_apply, cmopObj_apply]
    have hx_norm : ‖x‖ = 2 := by simp [x]
    dsimp [g, h]; rw [norm_zero, hx_norm]; norm_num
  obtain ⟨hd_ne, hval_neg⟩ :=
    (not_isParetoStationary_iff_quasiNewtonDir_ne_zero_and_val_neg
      hg_diff hh_cvx (hB_pos x)).mp hnot_stat
  obtain ⟨lamBar, hlamBar_pos, hlamBar⟩ :=
    exists_pos_armijo_interval_of_not_isParetoStationary (ρ := (1 / 2 : ℝ))
      (by constructor <;> norm_num) hg_diff hh_cvx (hB_pos x) hnot_stat
  exact ⟨g, h, B, σ, x, lamBar, hg_c2, hg_sc, hh_cvx, hh_ndiff, hB_mod, hB_cont, hnot_stat,
    hd_ne, quasiNewtonVal_le_neg_half_minModulus_mul_norm_sq hh_cvx (hB_mod x), hval_neg,
    continuous_quasiNewtonDir_of_contDiff_two hg_c2 hh_cvx hB_pos hB_cont,
    continuous_quasiNewtonVal_of_contDiff_two hg_c2 hh_cvx hB_pos hB_cont,
    hlamBar_pos, hlamBar⟩

end SubproblemWitness

end Papers.arxiv_2309_04966

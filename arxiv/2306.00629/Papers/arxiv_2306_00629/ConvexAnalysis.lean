module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andreas Schlaginhaufen and Maryam Kamgarpour, "Identifiability and Generalizability in Constrained
Inverse Reinforcement Learning", arXiv:2306.00629 (v1), https://arxiv.org/abs/2306.00629. Original
paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.Convex.FenchelRockafellar
public import PaperLib.Analysis.Convex.LegendreDuality
public import Mathlib.Analysis.Convex.Intrinsic

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Convex-Analytic Tools, Fenchel–Young Duality, and Moreau–Rockafellar Calculus

Formalization of Appendix A (relative interior, relative boundary, normal cones, subdifferentials,
and Rockafellar's Theorem 25.6 boundary subdifferential emptiness) and Appendix C.1 (Fenchel–Young
duality `\label{app:thm:convex_conjugate}` and the finite-dimensional relative-interior
Moreau–Rockafellar sum rule `\label{app:thm:moreau-rockafeller}`) from Schlaginhaufen and
Kamgarpour, *"Identifiability and Generalizability in Constrained Inverse Reinforcement Learning"*
(`arXiv:2306.00629v1`).

## Main declarations

- `Papers.arxiv_2306_00629.relint`, `Papers.arxiv_2306_00629.relbd`,
  `Papers.arxiv_2306_00629.normalCone`, `Papers.arxiv_2306_00629.erealExt`,
  `Papers.arxiv_2306_00629.subdiffOn`: Appendix A convex-analytic definitions.
- `Papers.arxiv_2306_00629.relint_subset_interior_of_inter_interior_nonempty`,
  `Papers.arxiv_2306_00629.subdiffOn_eq_singleton_gradient`,
  `Papers.arxiv_2306_00629.norm_gradient_le_of_mem_subdiffOn`,
  `Papers.arxiv_2306_00629.subdiffOn_eq_empty_of_tendsto_norm_gradient`: interior/boundary
  gradient and subdifferential lemmas for Corollary 4.10.
- `Papers.arxiv_2306_00629.fenchelYoung_subdifferential_iff`,
  `Papers.arxiv_2306_00629.fenchelYoung_biconjugate_subdifferential_iff`: Appendix C.1.
- `Papers.arxiv_2306_00629.subdifferential_add_eq_of_inter_relint_nonempty`: finite-dimensional
  Moreau–Rockafellar sum rule.

## Source correspondence

- Appendix A: `relint`, `relbd`, `normalCone`, `erealExt`,
  `subdiffOn`, `mem_relint_iff_ball`, `relbd_eq_sdiff_relint`.
- Section 3.2: `relint_nonempty_iff_nonempty`.
- Appendix C.1:
  `fenchelYoung_subdifferential_iff`, `fenchelYoung_biconjugate_subdifferential_iff`,
  `subdifferential_add_eq_of_inter_relint_nonempty`.
- Corollary 4.10 / Appendix C.5:
  `subdiffOn_eq_empty_of_tendsto_norm_gradient`,
  `relint_subset_interior_of_inter_interior_nonempty`.

## Formalization Notes

None (see `FeasibleGeometry.lean` and `Duality.lean` for the Assumption 3.2 strict Slater
discussion).
-/

@[expose] public section
noncomputable section

open Filter InnerProductSpace Metric Set TauCeti
open scoped BigOperators Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2306_00629

/-! ### Appendix A: Relative Interior, Relative Boundary, Normal Cone, and Subdifferential -/

section ERealExtension

variable {E : Type*}

/-- Extended-real extension $\bar{f} : E \to [-\infty, \infty]$ of $f : E \to \mathbb{R}$ by
$+\infty$ outside $\mathcal{X}$. -/
def erealExt (X : Set E) (f : E → ℝ) (x : E) : EReal :=
  @ite EReal (x ∈ X) (Classical.propDecidable _) (f x : EReal) ⊤

/-- Definitional unfolding of `erealExt`. -/
lemma erealExt_def (X : Set E) (f : E → ℝ) (x : E) :
    erealExt X f x = @ite EReal (x ∈ X) (Classical.propDecidable _) (f x : EReal) ⊤ := rfl

/-- Evaluation of `erealExt` on $\mathcal{X}$. -/
@[simp, grind =] lemma erealExt_of_mem {X : Set E} (f : E → ℝ) {x : E} (hx : x ∈ X) :
    erealExt X f x = (f x : EReal) := by
  rw [erealExt_def]
  exact ite_eq_left hx

/-- Evaluation of `erealExt` outside $\mathcal{X}$. -/
@[simp, grind =] lemma erealExt_of_notMem {X : Set E} (f : E → ℝ) {x : E} (hx : x ∉ X) :
    erealExt X f x = ⊤ := by
  rw [erealExt_def]
  exact ite_eq_right hx

/-- `erealExt` never takes the value $\bot$. -/
@[simp] lemma erealExt_ne_bot (X : Set E) (f : E → ℝ) (x : E) : erealExt X f x ≠ ⊥ := by
  by_cases hx : x ∈ X <;> simp [hx]

/-- Effective domain `{x | erealExt X f x ≠ ⊤}` equals `X`. -/
@[simp] lemma setOf_erealExt_ne_top (X : Set E) (f : E → ℝ) :
    {x : E | erealExt X f x ≠ ⊤} = X := by
  ext x
  by_cases hx : x ∈ X <;> simp [hx]

/-- `erealExt X f` has convex real epigraph iff `ConvexOn ℝ X f`. -/
lemma convex_epigraph_erealExt_iff [AddCommMonoid E] [SMul ℝ E] {X : Set E} {f : E → ℝ} :
    Convex ℝ {p : E × ℝ | erealExt X f p.1 ≤ p.2} ↔ ConvexOn ℝ X f := by
  classical
  have heq : erealExt X f = fun x ↦ if x ∈ X then (f x : EReal) else ⊤ := by
    ext x
    by_cases hx : x ∈ X <;> simp [hx]
  rw [heq]
  exact convexOn_iff_convex_epigraph_ite.symm

/-- If `X` is closed and `f` is continuous on `X`, then `erealExt X f` is lower semicontinuous. -/
lemma lowerSemicontinuous_erealExt_of_continuousOn [TopologicalSpace E] {X : Set E}
    (hX : IsClosed X) {f : E → ℝ} (hf : ContinuousOn f X) :
    LowerSemicontinuous (erealExt X f) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro y
  rcases eq_or_ne y ⊤ with rfl | hy_top
  · simp [isClosed_univ]
  rcases eq_or_ne y ⊥ with rfl | hy_bot
  · have hemp : erealExt X f ⁻¹' Iic ⊥ = ∅ := by
      ext x
      simp [erealExt_ne_bot]
    rw [hemp]
    exact isClosed_empty
  lift y to ℝ using ⟨hy_top, hy_bot⟩
  have hpre : erealExt X f ⁻¹' Iic (y : EReal) = {x ∈ X | f x ≤ y} := by
    ext x
    by_cases hx : x ∈ X <;> simp [hx]
  rw [hpre]
  exact hf.preimage_isClosed_of_isClosed hX isClosed_Iic

end ERealExtension

section AppendixA

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Relative interior $\mathbf{relint}\,\mathcal{X}$ of a subset $\mathcal{X} \subseteq E$. -/
def relint (X : Set E) : Set E := intrinsicInterior ℝ X

/-- Definitional unfolding of `relint`. -/
lemma relint_def (X : Set E) : relint X = intrinsicInterior ℝ X := rfl

/-- Inclusion $\mathbf{relint}\,\mathcal{X} \subseteq \mathcal{X}$. -/
lemma relint_subset {X : Set E} : relint X ⊆ X := intrinsicInterior_subset

/-- Topological interior is contained in relative interior. -/
lemma interior_subset_relint {X : Set E} : interior X ⊆ relint X :=
  interior_subset_intrinsicInterior

/-- Convexity of `relint X` when `X` is convex. -/
lemma convex_relint {X : Set E} (hX : Convex ℝ X) : Convex ℝ (relint X) := by
  intro x hx y hy a b ha hb hab
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    simpa [hb1] using hy
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    simpa [ha1] using hx
  exact hX.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hx
    (subset_intrinsicClosure (relint_subset hy)) ⟨a, b, ha_pos, hb_pos, hab, rfl⟩

/-- Relative interior coincides with the open-ball intersection with the affine hull. -/
lemma mem_relint_iff_ball (X : Set E) (x : E) :
    x ∈ relint X ↔ x ∈ X ∧ ∃ r > 0, Metric.ball x r ∩ (affineSpan ℝ X : Set E) ⊆ X := by
  rw [relint_def, TauCeti.mem_intrinsicInterior_iff_eventually]
  constructor
  · rintro ⟨hx, hev⟩
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hev
    exact ⟨hball (mem_ball_self hr) hx, r, hr, fun y ⟨hyb, hyA⟩ ↦ hball hyb hyA⟩
  · rintro ⟨hx, r, hr, hsub⟩
    exact ⟨subset_affineSpan ℝ X hx,
      Filter.eventually_of_mem (Metric.ball_mem_nhds x hr) fun y hyb hyA ↦ hsub ⟨hyb, hyA⟩⟩

/-- Relative boundary $\mathbf{relbd}\,\mathcal{X}$ of $\mathcal{X} \subseteq E$. -/
def relbd (X : Set E) : Set E := intrinsicFrontier ℝ X

/-- Definitional unfolding of `relbd`. -/
lemma relbd_def (X : Set E) : relbd X = intrinsicFrontier ℝ X := rfl

/-- For a closed set $\mathcal{X}$, $\mathbf{relbd}\,\mathcal{X} = \mathcal{X} \setminus
\mathbf{relint}\,\mathcal{X}$. -/
lemma relbd_eq_sdiff_relint {X : Set E} (hX : IsClosed X) :
    relbd X = X \ relint X :=
  (hX.sdiff_intrinsicInterior (𝕜 := ℝ)).symm

/-- For a closed set $\mathcal{X}$, $\mathbf{relbd}\,\mathcal{X} \subseteq \mathcal{X}$. -/
lemma relbd_subset {X : Set E} (hX : IsClosed X) : relbd X ⊆ X := by
  rw [relbd_eq_sdiff_relint hX]
  exact Set.sdiff_subset

/-- In finite dimensions, a convex set has nonempty relative interior iff it is nonempty
(showing that literal $\mathbf{relint}\,\mathcal{F} \neq \emptyset$ reduces to
$\mathcal{F} \neq \emptyset$). -/
theorem relint_nonempty_iff_nonempty [FiniteDimensional ℝ E] {X : Set E} (hX : Convex ℝ X) :
    (relint X).Nonempty ↔ X.Nonempty :=
  ⟨fun ⟨x, hx⟩ ↦ ⟨x, relint_subset hx⟩, fun hne ↦ hne.intrinsicInterior hX⟩

/-- If convex `M ⊆ X` meets `interior X`, then `relint M ⊆ interior X`. -/
theorem relint_subset_interior_of_inter_interior_nonempty {M X : Set E} (hX : Convex ℝ X)
    (hMX : M ⊆ X) (hne : (M ∩ interior X).Nonempty) :
    relint M ⊆ interior X := by
  obtain ⟨μ₀, hμ₀M, hμ₀_int⟩ := hne
  intro μ hμ
  rcases eq_or_ne μ μ₀ with rfl | hne_pts
  · exact hμ₀_int
  obtain ⟨hμM, r, hr, hball⟩ := (mem_relint_iff_ball M μ).1 hμ
  have hnorm : 0 < ‖μ - μ₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hne_pts)
  let ε : ℝ := r / (2 * ‖μ - μ₀‖)
  have hε : 0 < ε := by positivity
  let y : E := (1 + ε) • μ - ε • μ₀
  have hy_ball : y ∈ Metric.ball μ r := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hdiff : y - μ = ε • (μ - μ₀) := by dsimp [y]; module
    rw [hdiff, norm_smul, Real.norm_of_nonneg hε.le, show ε * ‖μ - μ₀‖ = r / 2 by
      dsimp [ε]; field_simp [hnorm.ne']]
    linarith
  have hy_aff : y ∈ (affineSpan ℝ M : Set E) := by
    have heq : y = AffineMap.lineMap μ₀ μ (1 + ε) := by
      rw [AffineMap.lineMap_apply_module]
      dsimp [y]
      module
    rw [heq]
    exact AffineMap.lineMap_mem (1 + ε) (subset_affineSpan ℝ M hμ₀M) (subset_affineSpan ℝ M hμM)
  have hyX : y ∈ X := hMX (hball ⟨hy_ball, hy_aff⟩)
  have h1ε : (1 : ℝ) + ε ≠ 0 := by positivity
  have hμ_comb : μ = (1 / (1 + ε)) • y + (ε / (1 + ε)) • μ₀ := by
    dsimp [y]
    rw [smul_sub, smul_smul, smul_smul]
    have hmul : (1 / (1 + ε)) * (1 + ε) = 1 := one_div_mul_cancel h1ε
    have heq1 : (1 / (1 + ε)) * ε = ε / (1 + ε) := by ring
    rw [hmul, one_smul, heq1, sub_add_cancel]
  rw [hμ_comb]
  exact hX.combo_self_interior_mem_interior hyX hμ₀_int (by positivity) (by positivity)
    (by field_simp [h1ε])

/-- Normal cone $N_{\mathcal{X}}(\mathbf{x}) = \{\mathbf{h} : \forall \tilde{\mathbf{x}} \in
\mathcal{X},\; \langle \mathbf{h}, \tilde{\mathbf{x}} - \mathbf{x} \rangle \le 0\}$. -/
def normalCone (X : Set E) (x : E) : Set E := {h | ∀ y ∈ X, ⟪h, y - x⟫_ℝ ≤ 0}

/-- Definitional unfolding of `normalCone`. -/
lemma normalCone_def (X : Set E) (x : E) :
    normalCone X x = {h : E | ∀ y ∈ X, ⟪h, y - x⟫_ℝ ≤ 0} := rfl

/-- Membership characterization of `normalCone`. -/
@[simp, grind =] lemma mem_normalCone_iff {X : Set E} {x h : E} :
    h ∈ normalCone X x ↔ ∀ y ∈ X, ⟪h, y - x⟫_ℝ ≤ 0 := Iff.rfl

/-- At `x ∈ X`, `normalCone X x` equals `TauCeti.subdifferential (innerₗ E)
(erealIndicator X) x`. -/
lemma normalCone_eq_subdifferential_erealIndicator {X : Set E} {x : E} (hx : x ∈ X) :
    normalCone X x = subdifferential (innerₗ E) (erealIndicator X) x := by
  classical
  ext h
  have heq : erealIndicator X = fun z ↦ if z ∈ X then ((0 : ℝ) : EReal) else ⊤ := by
    ext z
    by_cases hz : z ∈ X <;> simp [hz]
  rw [heq, mem_subdifferential_ite_iff (B := innerₗ E) hx]
  simp only [zero_add, innerₗ_apply_apply, mem_normalCone_iff]
  exact ⟨fun H y hy ↦ (real_inner_comm (y - x) h) ▸ H y hy,
    fun H y hy ↦ (real_inner_comm h (y - x)) ▸ H y hy⟩

/-- Subdifferential $\partial f(\mathbf{x})$ of $f : \mathcal{X} \to \mathbb{R}$ at $\mathbf{x}
\in \mathcal{X}$. -/
def subdiffOn (X : Set E) (f : E → ℝ) (x : E) : Set E :=
  {g | x ∈ X ∧ ∀ y ∈ X, f x + ⟪g, y - x⟫_ℝ ≤ f y}

/-- Definitional unfolding of `subdiffOn`. -/
lemma subdiffOn_def (X : Set E) (f : E → ℝ) (x : E) :
    subdiffOn X f x = {g : E | x ∈ X ∧ ∀ y ∈ X, f x + ⟪g, y - x⟫_ℝ ≤ f y} := rfl

/-- Membership characterization of `subdiffOn`. -/
@[simp, grind =] lemma mem_subdiffOn_iff {X : Set E} {f : E → ℝ} {x g : E} :
    g ∈ subdiffOn X f x ↔ x ∈ X ∧ ∀ y ∈ X, f x + ⟪g, y - x⟫_ℝ ≤ f y := Iff.rfl

/-- `subdiffOn X f x` agrees with `TauCeti.subdifferential (innerₗ E) (erealExt X f) x`. -/
lemma subdiffOn_eq_subdifferential_erealExt (X : Set E) (f : E → ℝ) (x : E) :
    subdiffOn X f x = subdifferential (innerₗ E) (erealExt X f) x := by
  classical
  have heq : erealExt X f = fun z ↦ if z ∈ X then (f z : EReal) else ⊤ := by
    ext z
    by_cases hz : z ∈ X <;> simp [hz]
  ext g
  rw [heq]
  by_cases hx : x ∈ X
  · rw [mem_subdifferential_ite_iff (B := innerₗ E) hx]
    simp only [mem_subdiffOn_iff, hx, true_and, innerₗ_apply_apply]
    exact ⟨fun H y hy ↦ (real_inner_comm (y - x) g) ▸ H y hy,
      fun H y hy ↦ (real_inner_comm g (y - x)) ▸ H y hy⟩
  · have htop : (if x ∈ X then (f x : EReal) else ⊤) = ⊤ := ite_eq_right hx
    rw [subdifferential_eq_empty_of_eq_top (innerₗ E) htop]
    simp [hx]

/-- At an interior point of $\mathcal{X}$ where a convex function $f$ on $\mathcal{X}$ is
differentiable, its subdifferential reduces to $\{\nabla f(\mathbf{x})\}$. -/
theorem subdiffOn_eq_singleton_gradient [CompleteSpace E] {X : Set E}
    {f : E → ℝ} (hf : ConvexOn ℝ X f) {x : E} (hx_int : x ∈ interior X)
    (hd : DifferentiableAt ℝ f x) :
    subdiffOn X f x = {gradient f x} := by
  have hx : x ∈ X := interior_subset hx_int
  have hdom : ∀ᶠ x' in 𝓝 x, erealExt X f x' ≠ ⊤ :=
    Filter.eventually_of_mem (mem_interior_iff_mem_nhds.1 hx_int) fun x' hx' ↦ by
      simp [hx']
  have hf_eq : (fun x' ↦ (erealExt X f x').toReal) =ᶠ[𝓝 x] f :=
    Filter.eventually_of_mem (mem_interior_iff_mem_nhds.1 hx_int) fun x' hx' ↦ by
      simp [hx']
  have hd_toReal : DifferentiableAt ℝ (fun x' ↦ (erealExt X f x').toReal) x :=
    hd.congr_of_eventuallyEq hf_eq
  have hgrad_eq : gradient (fun x' ↦ (erealExt X f x').toReal) x = gradient f x := by
    rw [gradient, gradient, Filter.EventuallyEq.fderiv_eq hf_eq]
  rw [subdiffOn_eq_subdifferential_erealExt]
  ext g
  refine ⟨fun hg ↦ ?_, fun hg ↦ ?_⟩
  · have hg_eq := gradient_toReal_eq_of_mem_subdifferential hg hdom hd_toReal
    exact hg_eq.symm.trans hgrad_eq
  · rw [mem_singleton_iff] at hg
    subst hg
    rw [← hgrad_eq]
    exact gradient_toReal_mem_subdifferential (convex_epigraph_erealExt_iff.2 hf)
      (erealExt_ne_bot X f) (by simp [hx]) hd_toReal

/-- Uniform gradient bound along the ray from a boundary point $\boldsymbol{\mu} \in \mathcal{X}$
to an interior point $\boldsymbol{\mu}_0 \in \mathbf{int}\,\mathcal{X}$ whenever
$\partial_{\mathcal{X}} f(\boldsymbol{\mu}) \neq \emptyset$. -/
theorem norm_gradient_le_of_mem_subdiffOn [FiniteDimensional ℝ E] {X : Set E} (hX : Convex ℝ X)
    {f : E → ℝ} (hf : ConvexOn ℝ X f) {μ₀ μ : E} (hμ₀ : μ₀ ∈ interior X) (hμ : μ ∈ X)
    {g : E} (hg : g ∈ subdiffOn X f μ) :
    ∃ C : ℝ, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      let x := (1 - t) • μ + t • μ₀
      DifferentiableAt ℝ f x → ‖gradient f x‖ ≤ C := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hμ₀)
  have hcb_sub : Metric.closedBall μ₀ (r / 3) ⊆ interior X :=
    (Metric.closedBall_subset_ball (by linarith : r / 3 < r)).trans
      (interior_maximal hball Metric.isOpen_ball)
  have hcb_cont : ContinuousOn f (Metric.closedBall μ₀ (r / 3)) :=
    hf.continuousOn_interior.mono hcb_sub
  obtain ⟨M, hM⟩ := (isCompact_closedBall μ₀ (r / 3)).exists_bound_of_continuousOn hcb_cont
  have hM0 : 0 ≤ M :=
    (norm_nonneg (f μ₀)).trans (hM μ₀ (Metric.mem_closedBall_self (by positivity)))
  refine ⟨(3 / r) * (M + |f μ| + |⟪g, μ₀ - μ⟫_ℝ|), fun t ht hdiff ↦ ?_⟩
  set x : E := (1 - t) • μ + t • μ₀
  have hx_int : x ∈ interior X :=
    hX.combo_self_interior_mem_interior hμ hμ₀ (sub_nonneg.2 ht.2.le) ht.1 (by ring)
  have hsub_x : gradient f x ∈ subdiffOn X f x :=
    (subdiffOn_eq_singleton_gradient hf hx_int hdiff).symm ▸ mem_singleton (gradient f x)
  have hdiff_pts : x - μ = t • (μ₀ - μ) := by dsimp [x]; module
  have hlower_g : t * ⟪g, μ₀ - μ⟫_ℝ ≤ f x - f μ := by
    have hg_x := (mem_subdiffOn_iff.1 hg).2 x (interior_subset hx_int)
    rw [hdiff_pts, real_inner_smul_right] at hg_x
    linarith
  have hlin_bound : ∀ u : E, ‖u‖ ≤ r / 3 →
      ⟪gradient f x, u⟫_ℝ ≤ f (μ₀ + u) - f μ - ⟪g, μ₀ - μ⟫_ℝ := fun u hu ↦ by
    have hu_cb : μ₀ + u ∈ Metric.closedBall μ₀ (r / 3) := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hu
    have hu_mem : μ₀ + u ∈ X := interior_subset (hcb_sub hu_cb)
    have heq_y : x + t • u = (1 - t) • μ + t • (μ₀ + u) := by dsimp [x]; module
    have hy_mem : x + t • u ∈ X :=
      heq_y ▸ hX hμ hu_mem (sub_nonneg.2 ht.2.le) ht.1.le (by ring)
    have hgx := (mem_subdiffOn_iff.1 hsub_x).2 (x + t • u) hy_mem
    have hcy : f (x + t • u) ≤ (1 - t) * f μ + t * f (μ₀ + u) :=
      heq_y ▸ hf.2 hμ hu_mem (sub_nonneg.2 ht.2.le) ht.1.le (by ring)
    rw [add_sub_cancel_left, real_inner_smul_right] at hgx
    exact le_of_mul_le_mul_left (by linarith : t * ⟪gradient f x, u⟫_ℝ ≤
      t * (f (μ₀ + u) - f μ - ⟪g, μ₀ - μ⟫_ℝ)) ht.1
  by_cases hgnz : gradient f x = 0
  · simp only [hgnz, norm_zero]
    positivity
  · have hgnorm_pos : 0 < ‖gradient f x‖ := norm_pos_iff.2 hgnz
    set v : E := ((r / 3) / ‖gradient f x‖) • gradient f x
    have hv_norm : ‖v‖ = r / 3 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hgnorm_pos.ne']
    have hv_cb : μ₀ + v ∈ Metric.closedBall μ₀ (r / 3) := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hv_norm.le
    have hbv := hlin_bound v hv_norm.le
    have hfv : f (μ₀ + v) ≤ M := (le_abs_self _).trans (hM (μ₀ + v) hv_cb)
    have hinner_v : ⟪gradient f x, v⟫_ℝ = (r / 3) * ‖gradient f x‖ := by
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq]
      field_simp [hgnorm_pos.ne']
    have hle_rhs : (r / 3) * ‖gradient f x‖ ≤ M + |f μ| + |⟪g, μ₀ - μ⟫_ℝ| := by
      linarith [neg_abs_le (f μ), neg_abs_le ⟪g, μ₀ - μ⟫_ℝ]
    rw [← le_div_iff₀' (by positivity : 0 < r / 3)] at hle_rhs
    linarith [show (M + |f μ| + |⟪g, μ₀ - μ⟫_ℝ|) / (r / 3) =
      (3 / r) * (M + |f μ| + |⟪g, μ₀ - μ⟫_ℝ|) by ring]

/-- If $\boldsymbol{\mu}_0 \in \mathbf{int}\,\mathcal{X}$ and every interior sequence converging
to $\boldsymbol{\mu} \in \mathcal{X}$ has diverging gradient norm, then
$\partial_{\mathcal{X}} f(\boldsymbol{\mu}) = \emptyset$. -/
theorem subdiffOn_eq_empty_of_tendsto_norm_gradient [FiniteDimensional ℝ E] {X : Set E}
    (hX : Convex ℝ X) {f : E → ℝ} (hf : ConvexOn ℝ X f)
    (hdiff : DifferentiableOn ℝ f (interior X)) {μ₀ μ : E} (hμ₀ : μ₀ ∈ interior X) (hμ : μ ∈ X)
    (htend : ∀ seq : ℕ → E, (∀ k, seq k ∈ interior X) →
      Tendsto seq atTop (nhds μ) → Tendsto (fun k ↦ ‖gradient f (seq k)‖) atTop atTop) :
    subdiffOn X f μ = ∅ := by
  refine eq_empty_of_forall_notMem fun g hg ↦ ?_
  obtain ⟨C, hC⟩ := norm_gradient_le_of_mem_subdiffOn hX hf hμ₀ hμ hg
  let t : ℕ → ℝ := fun k ↦ (1 : ℝ) / ((k : ℝ) + 2)
  let seq : ℕ → E := fun k ↦ (1 - t k) • μ + t k • μ₀
  have ht_mem : ∀ k : ℕ, t k ∈ Set.Ioo (0 : ℝ) 1 := fun k ↦ by
    have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have h1 : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    exact ⟨one_div_pos.2 hk, (div_lt_one hk).2 h1⟩
  have hseq_int : ∀ k : ℕ, seq k ∈ interior X := fun k ↦
    hX.combo_self_interior_mem_interior hμ hμ₀
      (sub_nonneg.2 (ht_mem k).2.le) (ht_mem k).1 (by ring)
  have hseq_tend : Tendsto seq atTop (nhds μ) := by
    have ht0 : Tendsto t atTop (nhds (0 : ℝ)) := by
      simpa only [t, add_comm] using
        (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
    have hlim : Tendsto (fun k ↦ (1 - t k) • μ + t k • μ₀) atTop
        (nhds ((1 - (0 : ℝ)) • μ + (0 : ℝ) • μ₀)) :=
      ((tendsto_const_nhds.sub ht0).smul_const μ).add (ht0.smul_const μ₀)
    simpa only [sub_zero, one_smul, zero_smul, add_zero] using hlim
  have hdiv := htend seq hseq_int hseq_tend
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 (Filter.tendsto_atTop.1 hdiv (C + 1))
  have hle := hC (t K) (ht_mem K) ((hdiff (seq K) (hseq_int K)).differentiableAt
    (isOpen_interior.mem_nhds (hseq_int K)))
  linarith [hK K le_rfl]

end AppendixA

/-! ### Appendix C.1: Fenchel–Young Duality and Moreau–Rockafellar Calculus -/

section FenchelAndMoreauRockafellar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Fenchel–Young equality characterizing $\partial h(\mathbf{x})$ in terms of the Fenchel
conjugate $h^*$. -/
theorem fenchelYoung_subdifferential_iff (h : E → EReal) (x y : E) :
    fenchelConjugate (innerₗ E) h y = (⟪x, y⟫_ℝ : EReal) - h x ∧ h x ≠ ⊥ ∧ h x ≠ ⊤ ↔
      y ∈ subdifferential (innerₗ E) h x := by
  have heq := mem_subdifferential_iff_add_fenchelConjugate_eq (innerₗ E) (f := h) (x := x) (y := y)
  simp only [innerₗ_apply_apply] at heq
  rw [heq]
  constructor
  · rintro ⟨hconj, hbot, htop⟩
    rw [hconj, ← EReal.coe_toReal htop hbot, ← EReal.coe_sub, ← EReal.coe_add,
      add_sub_cancel]
  · intro hadd
    have hbot : h x ≠ ⊥ := fun hb ↦ EReal.coe_ne_bot ⟪x, y⟫_ℝ (by simpa [hb] using hadd.symm)
    have htop : h x ≠ ⊤ := fun ht ↦ by
      rw [ht] at hadd
      rcases eq_or_ne (fenchelConjugate (innerₗ E) h y) ⊥ with hfb | hfb
      · rw [hfb, EReal.add_bot] at hadd
        exact EReal.coe_ne_bot _ hadd.symm
      · rw [EReal.top_add_of_ne_bot hfb] at hadd
        exact EReal.coe_ne_top _ hadd.symm
    have hfc_top : fenchelConjugate (innerₗ E) h y ≠ ⊤ := fun ht ↦ by
      rw [ht, EReal.add_top_of_ne_bot hbot] at hadd
      exact EReal.coe_ne_top _ hadd.symm
    have hfc_bot : fenchelConjugate (innerₗ E) h y ≠ ⊥ := fun hb ↦ by
      rw [hb, EReal.add_bot] at hadd
      exact EReal.coe_ne_bot _ hadd.symm
    refine ⟨?_, hbot, htop⟩
    rw [← EReal.coe_toReal htop hbot, ← EReal.coe_toReal hfc_top hfc_bot, ← EReal.coe_add,
      EReal.coe_eq_coe_iff] at hadd
    rw [← EReal.coe_toReal htop hbot, ← EReal.coe_toReal hfc_top hfc_bot, ← EReal.coe_sub,
      EReal.coe_eq_coe_iff]
    linarith

/-- Fenchel–Young reciprocity for lower semicontinuous proper convex functions:
$\mathbf{y} \in \partial h(\mathbf{x}) \iff \mathbf{x} \in \partial h^*(\mathbf{y})$. -/
theorem fenchelYoung_biconjugate_subdifferential_iff [CompleteSpace E] {h : E → EReal}
    (hconv : Convex ℝ {p : E × ℝ | h p.1 ≤ p.2}) (hlsc : LowerSemicontinuous h)
    (hbot : ∀ z, h z ≠ ⊥) (x y : E) :
    y ∈ subdifferential (innerₗ E) h x ↔
      x ∈ subdifferential (innerₗ E) (fenchelConjugate (innerₗ E) h) y := by
  have hbiconj := fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hconv hlsc hbot
  have hflip : fenchelConjugate (innerₗ E).flip (fenchelConjugate (innerₗ E) h) x = h x := by
    rw [flip_innerₗ]
    exact congrFun hbiconj x
  have hrec := (mem_subdifferential_fenchelConjugate_iff (innerₗ E) (y := y) hflip).symm
  rwa [flip_innerₗ] at hrec

end FenchelAndMoreauRockafellar

section FiniteDimMoreauRockafellar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- Convexity of the shifted and tilted epigraph
`{p | h (p.1 + x) - (h x).toReal - ⟪g, p.1⟫ ≤ p.2}`. -/
lemma shifted_epigraph_convex {h : E → EReal}
    (hc : Convex ℝ {p : E × ℝ | h p.1 ≤ p.2}) (hb : ∀ z, h z ≠ ⊥)
    (x g : E) :
    Convex ℝ {p : E × ℝ | h (p.1 + x) - ((h x).toReal : EReal) - (⟪g, p.1⟫_ℝ : EReal) ≤ p.2} := by
  rintro ⟨u₁, r₁⟩ hu₁ ⟨u₂, r₂⟩ hu₂ a b ha hb_nn hab
  change h (u₁ + x) - ((h x).toReal : EReal) - (⟪g, u₁⟫_ℝ : EReal) ≤ (r₁ : EReal) at hu₁
  change h (u₂ + x) - ((h x).toReal : EReal) - (⟪g, u₂⟫_ℝ : EReal) ≤ (r₂ : EReal) at hu₂
  have hne1 : h (u₁ + x) ≠ ⊤ := fun ht ↦ by simp [ht] at hu₁
  have hne2 : h (u₂ + x) ≠ ⊤ := fun ht ↦ by simp [ht] at hu₂
  have hu1R : (h (u₁ + x)).toReal ≤ r₁ + (h x).toReal + ⟪g, u₁⟫_ℝ := by
    rw [← EReal.coe_toReal hne1 (hb _), ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      at hu₁
    linarith
  have hu2R : (h (u₂ + x)).toReal ≤ r₂ + (h x).toReal + ⟪g, u₂⟫_ℝ := by
    rw [← EReal.coe_toReal hne2 (hb _), ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      at hu₂
    linarith
  have hp1 : (u₁ + x, r₁ + (h x).toReal + ⟪g, u₁⟫_ℝ) ∈ {p : E × ℝ | h p.1 ≤ p.2} := by
    rw [mem_ofPred_eq, ← EReal.coe_toReal hne1 (hb _), EReal.coe_le_coe_iff]
    exact hu1R
  have hp2 : (u₂ + x, r₂ + (h x).toReal + ⟪g, u₂⟫_ℝ) ∈ {p : E × ℝ | h p.1 ≤ p.2} := by
    rw [mem_ofPred_eq, ← EReal.coe_toReal hne2 (hb _), EReal.coe_le_coe_iff]
    exact hu2R
  have hcomb := hc hp1 hp2 ha hb_nn hab
  have hfst : (a • (u₁ + x, r₁ + (h x).toReal + ⟪g, u₁⟫_ℝ) +
      b • (u₂ + x, r₂ + (h x).toReal + ⟪g, u₂⟫_ℝ)).1 = (a • u₁ + b • u₂) + x := by
    simp only [Prod.fst_add, Prod.smul_fst]
    rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
  have hsnd : (a • (u₁ + x, r₁ + (h x).toReal + ⟪g, u₁⟫_ℝ) +
      b • (u₂ + x, r₂ + (h x).toReal + ⟪g, u₂⟫_ℝ)).2 =
      (a * r₁ + b * r₂) + (h x).toReal + ⟪g, a • u₁ + b • u₂⟫_ℝ := by
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    calc
      a * (r₁ + (h x).toReal + ⟪g, u₁⟫_ℝ) + b * (r₂ + (h x).toReal + ⟪g, u₂⟫_ℝ)
        = (a * r₁ + b * r₂) + (a + b) * (h x).toReal +
            (a * ⟪g, u₁⟫_ℝ + b * ⟪g, u₂⟫_ℝ) := by ring
      _ = (a * r₁ + b * r₂) + (h x).toReal + (a * ⟪g, u₁⟫_ℝ + b * ⟪g, u₂⟫_ℝ) := by
            rw [hab, one_mul]
  rw [mem_ofPred_eq, hfst, hsnd] at hcomb
  change h ((a • u₁ + b • u₂) + x) - ((h x).toReal : EReal) - (⟪g, a • u₁ + b • u₂⟫_ℝ : EReal) ≤
    ((a * r₁ + b * r₂ : ℝ) : EReal)
  have hne_comb : h ((a • u₁ + b • u₂) + x) ≠ ⊤ := fun ht ↦ by
    rw [ht] at hcomb
    exact EReal.coe_ne_top _ (top_le_iff.1 hcomb)
  rw [← EReal.coe_toReal hne_comb (hb _), EReal.coe_le_coe_iff] at hcomb
  rw [← EReal.coe_toReal hne_comb (hb _), ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff]
  linarith

/-- On a finite-dimensional real inner-product space, a proper convex `h` is finite and bounded
above on a small ball inside `(affineSpan ℝ dom h).direction` centered at a `relint` point. -/
lemma exists_ball_lt_of_mem_relint {h : E → EReal}
    (hc : Convex ℝ {p : E × ℝ | h p.1 ≤ p.2}) (hb : ∀ z, h z ≠ ⊥)
    {D : Set E} (hD : D = {z | h z ≠ ⊤}) (h0 : (0 : E) ∈ D) {z₀ : E} (hz₀ : z₀ ∈ relint D) :
    ∃ (δ M : ℝ), 0 < δ ∧
      ∀ v : (affineSpan ℝ D).direction, dist (v : E) z₀ < δ →
        (v : E) ∈ D ∧ (h (v : E)).toReal < M := by
  let V := (affineSpan ℝ D).direction
  let D_V : Set V := (↑) ⁻¹' D
  obtain ⟨hz₀D, r, hr, hball⟩ := (mem_relint_iff_ball D z₀).1 hz₀
  have hz₀V : z₀ ∈ V := by
    have hmem : z₀ -ᵥ (0 : E) ∈ V := AffineSubspace.vsub_mem_direction
      (subset_affineSpan ℝ D hz₀D) (subset_affineSpan ℝ D h0)
    simpa only [vsub_eq_sub, sub_zero] using hmem
  let z₀_V : V := ⟨z₀, hz₀V⟩
  have hsub_D_V : Metric.ball z₀_V r ⊆ D_V := fun v hv ↦ by
    have hv_ball : (v : E) ∈ Metric.ball z₀ r := by simpa [Metric.mem_ball, dist_eq_norm] using hv
    have hv_aff : (v : E) ∈ (affineSpan ℝ D : Set E) := by
      have hsum : (v : E) +ᵥ (0 : E) ∈ affineSpan ℝ D :=
        AffineSubspace.vadd_mem_of_mem_direction v.2 (subset_affineSpan ℝ D h0)
      simpa only [vadd_eq_add, add_zero] using (SetLike.mem_coe.2 hsum)
    exact hball ⟨hv_ball, hv_aff⟩
  have hconv_DV : Convex ℝ D_V := by
    have hD_conv : Convex ℝ D := hD ▸ TauCeti.convex_setOf_ne_top hc
    exact hD_conv.linear_preimage V.subtype
  have hconv_u : ConvexOn ℝ D_V (fun v : V ↦ (h (v : E)).toReal) := by
    have hu := TauCeti.convexOn_toReal hc hb
    rw [← hD] at hu
    exact hu.comp_linearMap V.subtype
  have hcb_sub : Metric.closedBall z₀_V (r / 2) ⊆ interior D_V :=
    (Metric.closedBall_subset_ball (by linarith : r / 2 < r)).trans
      (interior_maximal hsub_D_V Metric.isOpen_ball)
  have hcb_cont : ContinuousOn (fun v : V ↦ (h (v : E)).toReal) (Metric.closedBall z₀_V (r / 2)) :=
    hconv_u.continuousOn_interior.mono hcb_sub
  obtain ⟨M, hM⟩ := (isCompact_closedBall z₀_V (r / 2)).exists_bound_of_continuousOn hcb_cont
  refine ⟨r / 2, M + 1, by positivity, fun v hv ↦ ?_⟩
  have hv_cb : v ∈ Metric.closedBall z₀_V (r / 2) := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hv.le
  have hv_int : (v : E) ∈ D := interior_subset (s := D_V) (hcb_sub hv_cb)
  refine ⟨hv_int, ?_⟩
  have hle : (h (v : E)).toReal ≤ M := (le_abs_self _).trans (hM v hv_cb)
  linarith

/-- Finite-dimensional relative-interior Moreau–Rockafellar subdifferential sum rule: if
$h_1, h_2 : E \to [-\infty, \infty]$ are convex, never take $\bot$, and
$\mathbf{relint}(\mathbf{dom}\,h_1) \cap \mathbf{relint}(\mathbf{dom}\,h_2) \neq \emptyset$, then
$\partial(h_1 + h_2)(\mathbf{x}) = \partial h_1(\mathbf{x}) + \partial h_2(\mathbf{x})$ for
all $\mathbf{x} \in E$. -/
theorem subdifferential_add_eq_of_inter_relint_nonempty
    {h₁ h₂ : E → EReal}
    (hc₁ : Convex ℝ {p : E × ℝ | h₁ p.1 ≤ p.2}) (hc₂ : Convex ℝ {p : E × ℝ | h₂ p.1 ≤ p.2})
    (hb₁ : ∀ z, h₁ z ≠ ⊥) (hb₂ : ∀ z, h₂ z ≠ ⊥)
    (hqual : ((relint {z | h₁ z ≠ ⊤}) ∩ (relint {z | h₂ z ≠ ⊤})).Nonempty) (x : E) :
    subdifferential (innerₗ E) (h₁ + h₂) x =
      subdifferential (innerₗ E) h₁ x + subdifferential (innerₗ E) h₂ x := by
  refine Subset.antisymm (fun g hg ↦ ?_) (subdifferential_add_subset (innerₗ E) h₁ h₂ x)
  obtain ⟨x₀, hx₀₁, hx₀₂⟩ := hqual
  have hsum_top : (h₁ + h₂) x ≠ ⊤ :=
    ne_top_of_mem_subdifferential (innerₗ E) (f := h₁ + h₂) hg
  have hx₁_top : h₁ x ≠ ⊤ :=
    fun ht ↦ hsum_top (by simp [Pi.add_apply, ht, EReal.top_add_of_ne_bot (hb₂ x)])
  have hx₂_top : h₂ x ≠ ⊤ :=
    fun ht ↦ hsum_top (by simp [Pi.add_apply, ht, EReal.add_top_of_ne_bot (hb₁ x)])
  let h₁' : E → EReal := fun z ↦ h₁ (z + x) - ((h₁ x).toReal : EReal) - (⟪g, z⟫_ℝ : EReal)
  let h₂' : E → EReal := fun z ↦ h₂ (z + x) - ((h₂ x).toReal : EReal)
  have hb₁' : ∀ z, h₁' z ≠ ⊥ := fun z ↦ by
    dsimp only [h₁']
    rw [sub_eq_add_neg, sub_eq_add_neg, ← EReal.coe_neg, ← EReal.coe_neg,
      EReal.add_ne_bot_iff, EReal.add_ne_bot_iff]
    exact ⟨⟨hb₁ (z + x), EReal.coe_ne_bot _⟩, EReal.coe_ne_bot _⟩
  have hb₂' : ∀ z, h₂' z ≠ ⊥ := fun z ↦ by
    dsimp only [h₂']
    rw [sub_eq_add_neg, ← EReal.coe_neg, EReal.add_ne_bot_iff]
    exact ⟨hb₂ (z + x), EReal.coe_ne_bot _⟩
  have hx₁R : h₁ x = ((h₁ x).toReal : EReal) := (EReal.coe_toReal hx₁_top (hb₁ x)).symm
  have hx₂R : h₂ x = ((h₂ x).toReal : EReal) := (EReal.coe_toReal hx₂_top (hb₂ x)).symm
  have h₁'_zero : h₁' 0 = 0 := by
    dsimp only [h₁']
    rw [zero_add, inner_zero_right, EReal.coe_zero, sub_zero]
    conv_lhs => lhs; rw [hx₁R]
    rw [← EReal.coe_sub, sub_self, EReal.coe_zero]
  have h₂'_zero : h₂' 0 = 0 := by
    dsimp only [h₂']
    rw [zero_add]
    conv_lhs => lhs; rw [hx₂R]
    rw [← EReal.coe_sub, sub_self, EReal.coe_zero]
  have h0_sum : ∀ z : E, (0 : EReal) ≤ h₁' z + h₂' z := fun z ↦ by
    rcases eq_or_ne (h₁ (z + x)) ⊤ with hz₁ | hz₁
    · have hz₁' : h₁' z = ⊤ := by
        dsimp only [h₁']
        rw [hz₁, EReal.top_sub_coe, EReal.top_sub_coe]
      rw [hz₁', EReal.top_add_of_ne_bot (hb₂' z)]
      exact le_top
    rcases eq_or_ne (h₂ (z + x)) ⊤ with hz₂ | hz₂
    · have hz₂' : h₂' z = ⊤ := by
        dsimp only [h₂']
        rw [hz₂, EReal.top_sub_coe]
      rw [hz₂', EReal.add_top_of_ne_bot (hb₁' z)]
      exact le_top
    have hsub := add_le_of_mem_subdifferential (innerₗ E) hg (z + x)
    simp only [Pi.add_apply, innerₗ_apply_apply, add_sub_cancel_right] at hsub
    rw [← EReal.coe_toReal hx₁_top (hb₁ x), ← EReal.coe_toReal hx₂_top (hb₂ x),
      ← EReal.coe_toReal hz₁ (hb₁ (z + x)), ← EReal.coe_toReal hz₂ (hb₂ (z + x))] at hsub
    have hsubR : (h₁ x).toReal + (h₂ x).toReal + ⟪z, g⟫_ℝ ≤
        (h₁ (z + x)).toReal + (h₂ (z + x)).toReal :=
      EReal.coe_le_coe_iff.1 (by simpa [← EReal.coe_add] using hsub)
    dsimp only [h₁', h₂']
    rw [← EReal.coe_toReal hz₁ (hb₁ (z + x)), ← EReal.coe_toReal hz₂ (hb₂ (z + x)),
      ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_add, ← EReal.coe_zero,
      EReal.coe_le_coe_iff]
    rw [real_inner_comm] at hsubR
    linarith
  let D₁ : Set E := {z | h₁' z ≠ ⊤}
  let D₂ : Set E := {z | h₂' z ≠ ⊤}
  have h1'_dom : D₁ = (Homeomorph.subRight x) '' {z | h₁ z ≠ ⊤} := by
    ext z
    simp only [D₁, h₁', mem_ofPred_eq, mem_image, ne_eq, Homeomorph.subRight_apply]
    constructor
    · intro hz
      refine ⟨z + x, ?_, by abel⟩
      intro ht
      exact hz (by simp [ht])
    · rintro ⟨w, hw, rfl⟩
      rw [sub_add_cancel w x, sub_eq_add_neg, sub_eq_add_neg, ← EReal.coe_neg, ← EReal.coe_neg]
      exact EReal.add_ne_top (EReal.add_ne_top hw (EReal.coe_ne_top _)) (EReal.coe_ne_top _)
  have h2'_dom : D₂ = (Homeomorph.subRight x) '' {z | h₂ z ≠ ⊤} := by
    ext z
    simp only [D₂, h₂', mem_ofPred_eq, mem_image, ne_eq, Homeomorph.subRight_apply]
    constructor
    · intro hz
      refine ⟨z + x, ?_, by abel⟩
      intro ht
      exact hz (by simp [ht])
    · rintro ⟨w, hw, rfl⟩
      rw [sub_add_cancel w x, sub_eq_add_neg, ← EReal.coe_neg]
      exact EReal.add_ne_top hw (EReal.coe_ne_top _)
  have h0_D1 : (0 : E) ∈ D₁ := by simp [D₁, h₁'_zero]
  have h0_D2 : (0 : E) ∈ D₂ := by simp [D₂, h₂'_zero]
  let z₀ : E := x₀ - x
  have hz₀₁ : z₀ ∈ relint D₁ := by
    rw [relint_def, h1'_dom]
    have himg : (Homeomorph.subRight x) '' intrinsicInterior ℝ {z | h₁ z ≠ ⊤} =
        intrinsicInterior ℝ ((Homeomorph.subRight x) '' {z | h₁ z ≠ ⊤}) := by
      have hadj := AffineEquiv.intrinsicInterior_image (AffineEquiv.vaddConst ℝ (-x))
        {z | h₁ z ≠ ⊤}
      simpa [sub_eq_add_neg, add_comm] using hadj.symm
    rw [← himg]
    exact ⟨x₀, hx₀₁, rfl⟩
  have hz₀₂ : z₀ ∈ relint D₂ := by
    rw [relint_def, h2'_dom]
    have himg : (Homeomorph.subRight x) '' intrinsicInterior ℝ {z | h₂ z ≠ ⊤} =
        intrinsicInterior ℝ ((Homeomorph.subRight x) '' {z | h₂ z ≠ ⊤}) := by
      have hadj := AffineEquiv.intrinsicInterior_image (AffineEquiv.vaddConst ℝ (-x))
        {z | h₂ z ≠ ⊤}
      simpa [sub_eq_add_neg, add_comm] using hadj.symm
    rw [← himg]
    exact ⟨x₀, hx₀₂, rfl⟩
  have hconv_epi1 : Convex ℝ {p : E × ℝ | h₁' p.1 ≤ p.2} :=
    shifted_epigraph_convex hc₁ hb₁ x g
  have hconv_epi2 : Convex ℝ {p : E × ℝ | h₂' p.1 ≤ p.2} := by
    simpa [h₂'] using shifted_epigraph_convex hc₂ hb₂ x 0
  obtain ⟨δ₁, M₁, hδ₁, hball₁⟩ := exists_ball_lt_of_mem_relint hconv_epi1 hb₁' rfl h0_D1 hz₀₁
  obtain ⟨δ₂, M₂, hδ₂, hball₂⟩ := exists_ball_lt_of_mem_relint hconv_epi2 hb₂' rfl h0_D2 hz₀₂
  let V₁ := (affineSpan ℝ D₁).direction
  let V₂ := (affineSpan ℝ D₂).direction
  let W := V₁ ⊔ V₂
  let B₁ : Set V₁ := {v : V₁ | dist (v : E) z₀ < δ₁}
  let B₂ : Set V₂ := {v : V₂ | dist (v : E) z₀ < δ₂}
  have hB₁_open : IsOpen B₁ := isOpen_lt
    ((continuous_subtype_val : Continuous (fun v : V₁ ↦ (v : E))).dist continuous_const)
    continuous_const
  have hB₂_open : IsOpen B₂ := isOpen_lt
    ((continuous_subtype_val : Continuous (fun v : V₂ ↦ (v : E))).dist continuous_const)
    continuous_const
  have hz₀₁_mem : z₀ ∈ V₁ := by
    simpa only [vsub_eq_sub, sub_zero] using AffineSubspace.vsub_mem_direction
      (subset_affineSpan ℝ D₁ (relint_subset hz₀₁)) (subset_affineSpan ℝ D₁ h0_D1)
  have hz₀₂_mem : z₀ ∈ V₂ := by
    simpa only [vsub_eq_sub, sub_zero] using AffineSubspace.vsub_mem_direction
      (subset_affineSpan ℝ D₂ (relint_subset hz₀₂)) (subset_affineSpan ℝ D₂ h0_D2)
  have hz₀₁_B₁ : (⟨z₀, hz₀₁_mem⟩ : V₁) ∈ B₁ := by simpa [B₁] using hδ₁
  have hz₀₂_B₂ : (⟨z₀, hz₀₂_mem⟩ : V₂) ∈ B₂ := by simpa [B₂] using hδ₂
  let Φₗ : (V₁ × V₂) →ₗ[ℝ] W :=
    { toFun := fun p ↦ ⟨(p.1 : E) - (p.2 : E),
        sub_mem ((le_sup_left : V₁ ≤ W) p.1.2) ((le_sup_right : V₂ ≤ W) p.2.2)⟩
      map_add' := fun p q ↦ Subtype.ext (by
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add]
        abel)
      map_smul' := fun c p ↦ Subtype.ext (by
        simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, RingHom.id_apply]
        module) }
  let Φ : (V₁ × V₂) →L[ℝ] W := ⟨Φₗ, LinearMap.continuous_of_finiteDimensional Φₗ⟩
  have hΦ_surj : Function.Surjective Φ := fun w ↦ by
    obtain ⟨v₁, hv₁, v₂, hv₂, hsum⟩ := Submodule.mem_sup.1 w.2
    refine ⟨(⟨v₁, hv₁⟩, ⟨-v₂, neg_mem hv₂⟩), Subtype.ext ?_⟩
    simpa [Φ, Φₗ, sub_neg_eq_add] using hsum
  have hΦ_open : IsOpenMap Φ := ContinuousLinearMap.isOpenMap Φ hΦ_surj
  let O : Set W := Φ '' (B₁ ×ˢ B₂)
  have hO_open : IsOpen O := hΦ_open _ (hB₁_open.prod hB₂_open)
  have h0_O : (0 : W) ∈ O :=
    ⟨(⟨z₀, hz₀₁_mem⟩, ⟨z₀, hz₀₂_mem⟩), ⟨hz₀₁_B₁, hz₀₂_B₂⟩, Subtype.ext (sub_self z₀)⟩
  let K : Set (W × ℝ) :=
    {q | ∃ u ∈ D₁, ∃ v ∈ D₂, (u - v : E) = (q.1 : E) ∧ (h₁' u).toReal + (h₂' v).toReal < q.2}
  have hK_conv : Convex ℝ K := by
    rintro ⟨w₁, t₁⟩ ⟨u₁, hu₁, v₁, hv₁, hdiff₁, hlt₁⟩
      ⟨w₂, t₂⟩ ⟨u₂, hu₂, v₂, hv₂, hdiff₂, hlt₂⟩ a b ha hb hab
    have hu_comb : a • u₁ + b • u₂ ∈ D₁ :=
      (TauCeti.convex_setOf_ne_top hconv_epi1) hu₁ hu₂ ha hb hab
    have hv_comb : a • v₁ + b • v₂ ∈ D₂ :=
      (TauCeti.convex_setOf_ne_top hconv_epi2) hv₁ hv₂ ha hb hab
    have h1_comb : (h₁' (a • u₁ + b • u₂)).toReal ≤ a * (h₁' u₁).toReal + b * (h₁' u₂).toReal :=
      (TauCeti.convexOn_toReal hconv_epi1 hb₁').2 hu₁ hu₂ ha hb hab
    have h2_comb : (h₂' (a • v₁ + b • v₂)).toReal ≤ a * (h₂' v₁).toReal + b * (h₂' v₂).toReal :=
      (TauCeti.convexOn_toReal hconv_epi2 hb₂').2 hv₁ hv₂ ha hb hab
    refine ⟨a • u₁ + b • u₂, hu_comb, a • v₁ + b • v₂, hv_comb, ?_, ?_⟩
    · simp only [Prod.smul_fst, Prod.fst_add, SetLike.val_smul, Submodule.coe_add]
      rw [← hdiff₁, ← hdiff₂]
      module
    · have hlt_ab : a * ((h₁' u₁).toReal + (h₂' v₁).toReal) +
          b * ((h₁' u₂).toReal + (h₂' v₂).toReal) < a * t₁ + b * t₂ := by
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · have hb1 : b = 1 := by linarith
          simpa [hb1] using hlt₂
        · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hlt₁ ha_pos)
            (mul_le_mul_of_nonneg_left hlt₂.le hb)
      simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]
      linarith
  let T : ℝ := max (M₁ + M₂ + 1) 1
  have hT_gt : M₁ + M₂ < T := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hT_pos : 0 < T := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hsub_K : O ×ˢ Ioi (M₁ + M₂) ⊆ K := by
    rintro ⟨w, t⟩ ⟨⟨⟨u, v⟩, ⟨huB, hvB⟩, hΦuv⟩, ht⟩
    obtain ⟨huD, huM⟩ := hball₁ u huB
    obtain ⟨hvD, hvM⟩ := hball₂ v hvB
    exact ⟨u, huD, v, hvD, congrArg Subtype.val hΦuv, (add_lt_add huM hvM).trans ht⟩
  have hp0_int : ((0 : W), T) ∈ interior K :=
    interior_maximal hsub_K (hO_open.prod isOpen_Ioi) ⟨h0_O, hT_gt⟩
  have h00_not : ((0 : W), (0 : ℝ)) ∉ K := by
    rintro ⟨u, hu, v, hv, hdiff, hlt⟩
    have huv : u = v := sub_eq_zero.1 hdiff
    subst huv
    have h0le := h0_sum u
    rw [← EReal.coe_toReal hu (hb₁' u), ← EReal.coe_toReal hv (hb₂' u), ← EReal.coe_add,
      ← EReal.coe_zero, EReal.coe_le_coe_iff] at h0le
    linarith
  obtain ⟨f, hf_sep⟩ := geometric_hahn_banach_point_open hK_conv.interior isOpen_interior
    (fun h ↦ h00_not (interior_subset h))
  have hf_sep_pos : ∀ b ∈ interior K, 0 < f b := fun b hb ↦ by
    simpa only [Prod.mk_zero_zero, map_zero] using hf_sep b hb
  have hf_p0 : 0 < f ((0 : W), T) := hf_sep_pos ((0 : W), T) hp0_int
  have hc_pos : 0 < f ((0 : W), (1 : ℝ)) := by
    have hsm : ((0 : W), T) = T • ((0 : W), (1 : ℝ)) := by ext <;> simp
    rw [hsm, f.map_smul, smul_eq_mul] at hf_p0
    exact pos_of_mul_pos_right hf_p0 hT_pos.le
  let c : ℝ := f ((0 : W), (1 : ℝ))
  have hf_K : ∀ q ∈ K, 0 ≤ f q := fun q hq ↦ by
    by_contra hneg
    push Not at hneg
    let p₀ : W × ℝ := ((0 : W), T)
    let θ : ℝ := (-f q) / (2 * (f p₀ - f q))
    have hden : 0 < f p₀ - f q := by linarith
    have hθ_pos : 0 < θ := div_pos (neg_pos.2 hneg) (by positivity)
    have hθ_lt : θ < 1 := (div_lt_one (by positivity)).2 (by linarith)
    have hmem_int := hK_conv.combo_self_interior_mem_interior hq hp0_int
      (sub_nonneg.2 hθ_lt.le) hθ_pos (by ring)
    have hpos_val := hf_sep_pos _ hmem_int
    simp only [map_add, f.map_smul, smul_eq_mul] at hpos_val
    have hcal : (1 - θ) * f q + θ * f p₀ = f q / 2 := by
      dsimp [θ]; field_simp [hden.ne']; ring
    linarith
  let ℓ_E : E →L[ℝ] ℝ :=
    { toFun := fun z ↦ -f (W.orthogonalProjectionOnto z, 0) / c
      map_add' := fun z₁ z₂ ↦ by
        simp only [map_add]
        have hmk : (W.orthogonalProjectionOnto z₁ + W.orthogonalProjectionOnto z₂, (0 : ℝ)) =
            (W.orthogonalProjectionOnto z₁, (0 : ℝ)) +
              (W.orthogonalProjectionOnto z₂, (0 : ℝ)) := by
          ext <;> simp
        rw [hmk, f.map_add]
        ring
      map_smul' := fun r z ↦ by
        simp only [map_smul, smul_eq_mul, RingHom.id_apply]
        have hmk : (r • W.orthogonalProjectionOnto z, (0 : ℝ)) =
            r • (W.orthogonalProjectionOnto z, (0 : ℝ)) := by
          ext <;> simp
        rw [hmk, f.map_smul, smul_eq_mul]
        ring
      cont := by fun_prop }
  let y : E := (InnerProductSpace.toDual ℝ E).symm ℓ_E
  have hy_ineq : ∀ u ∈ D₁, ∀ v ∈ D₂, ⟪y, u - v⟫_ℝ ≤ (h₁' u).toReal + (h₂' v).toReal :=
    fun u hu v hv ↦ by
      have huW : u ∈ W := (le_sup_left : V₁ ≤ W) (by
        simpa only [vsub_eq_sub, sub_zero] using
          AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ D₁ hu)
            (subset_affineSpan ℝ D₁ h0_D1))
      have hvW : v ∈ W := (le_sup_right : V₂ ≤ W) (by
        simpa only [vsub_eq_sub, sub_zero] using
          AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ D₂ hv)
            (subset_affineSpan ℝ D₂ h0_D2))
      have huvW : u - v ∈ W := sub_mem huW hvW
      have hproj : W.orthogonalProjectionOnto (u - v) = ⟨u - v, huvW⟩ :=
        W.orthogonalProjectionOnto_mem_subspace_eq_self ⟨u - v, huvW⟩
      have hy_val : ⟪y, u - v⟫_ℝ = -f (⟨u - v, huvW⟩, 0) / c := by
        rw [InnerProductSpace.toDual_symm_apply]
        change ℓ_E (u - v) = -f (⟨u - v, huvW⟩, 0) / c
        simp [ℓ_E, hproj]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have h0q := hf_K (⟨u - v, huvW⟩, (h₁' u).toReal + (h₂' v).toReal + ε)
        ⟨u, hu, v, hv, rfl, by linarith⟩
      have hsum_q : (⟨u - v, huvW⟩, (h₁' u).toReal + (h₂' v).toReal + ε) =
          (⟨u - v, huvW⟩, (0 : ℝ)) +
            ((h₁' u).toReal + (h₂' v).toReal + ε) • ((0 : W), (1 : ℝ)) := by
        ext <;> simp
      rw [hsum_q, f.map_add, f.map_smul, smul_eq_mul] at h0q
      rw [hy_val]
      exact (div_le_iff₀ hc_pos).2 (by linarith : -f (⟨u - v, huvW⟩, 0) ≤
        ((h₁' u).toReal + (h₂' v).toReal + ε) * c)
  refine ⟨g + y, ?_, -y, ?_, add_neg_cancel_right g y⟩
  · rw [mem_subdifferential_iff_forall_toReal_add_le (innerₗ E) hb₁ hx₁_top]
    intro x' hx'
    have huD : x' - x ∈ D₁ := by
      rw [mem_ofPred_eq]
      dsimp only [h₁']
      rw [sub_add_cancel, sub_eq_add_neg, sub_eq_add_neg, ← EReal.coe_neg, ← EReal.coe_neg]
      exact EReal.add_ne_top (EReal.add_ne_top hx' (EReal.coe_ne_top _)) (EReal.coe_ne_top _)
    have hineq := hy_ineq (x' - x) huD 0 h0_D2
    rw [sub_zero, h₂'_zero, EReal.toReal_zero, add_zero] at hineq
    have hx'R : h₁ x' = ((h₁ x').toReal : EReal) := (EReal.coe_toReal hx' (hb₁ x')).symm
    have htoReal : (h₁' (x' - x)).toReal = (h₁ x').toReal - (h₁ x).toReal - ⟪g, x' - x⟫_ℝ := by
      dsimp [h₁']
      rw [sub_add_cancel]
      conv_lhs => rw [hx'R, ← EReal.coe_sub, ← EReal.coe_sub]
      exact EReal.toReal_coe _
    rw [htoReal, real_inner_comm (x' - x) y, real_inner_comm (x' - x) g] at hineq
    simp only [innerₗ_apply_apply, inner_add_right]
    linarith
  · rw [mem_subdifferential_iff_forall_toReal_add_le (innerₗ E) hb₂ hx₂_top]
    intro x' hx'
    have hvD : x' - x ∈ D₂ := by
      rw [mem_ofPred_eq]
      dsimp only [h₂']
      rw [sub_add_cancel, sub_eq_add_neg, ← EReal.coe_neg]
      exact EReal.add_ne_top hx' (EReal.coe_ne_top _)
    have hineq := hy_ineq 0 h0_D1 (x' - x) hvD
    rw [zero_sub, h₁'_zero, EReal.toReal_zero, zero_add, inner_neg_right] at hineq
    have hx'R : h₂ x' = ((h₂ x').toReal : EReal) := (EReal.coe_toReal hx' (hb₂ x')).symm
    have htoReal : (h₂' (x' - x)).toReal = (h₂ x').toReal - (h₂ x).toReal := by
      dsimp [h₂']
      rw [sub_add_cancel]
      conv_lhs => rw [hx'R, ← EReal.coe_sub]
      exact EReal.toReal_coe _
    rw [htoReal, real_inner_comm (x' - x) y] at hineq
    simp only [innerₗ_apply_apply, inner_neg_right]
    linarith

end FiniteDimMoreauRockafellar

end Papers.arxiv_2306_00629
end

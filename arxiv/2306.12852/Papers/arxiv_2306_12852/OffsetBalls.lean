module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claudio A. DiMarco, "Zygmund graphs are
   thin for doubling measures", arXiv:2306.12852 (v1), https://arxiv.org/abs/2306.12852.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FunctionalSpaces.NormedZygmund
public import PaperLib.Topology.UniformSpace.ExtendedRealCompression

/-!
# Euclidean Graphs, Affine Gradients, and Offset Balls for Zygmund Functions

This module develops the Euclidean graph geometry and quantitative offset-ball existence estimates
for real-valued Zygmund functions $f : \mathbb{R}^d \to \mathbb{R}$ embedded into
$\mathbb{R}^{d+1}$ via `EuclideanSpace.snocHomeomorph`, formalizing the offset-ball section of
`arXiv:2306.12852v1`:

1. **Euclidean graph carrier and coordinate/metric API**: defines
   `Papers.«arxiv-2306.12852».euclideanGraph` as the range of $x \mapsto (x, f(x))$ under
   `EuclideanSpace.snocHomeomorph`, establishes coordinate projections
   (`Papers.«arxiv-2306.12852».snocHomeomorph_ofLp_castSucc`,
   `Papers.«arxiv-2306.12852».snocHomeomorph_ofLp_last`) and $\ell^2$ Pythagorean identities
   (`Papers.«arxiv-2306.12852».dist_snocHomeomorph_sq`,
   `Papers.«arxiv-2306.12852».norm_snocHomeomorph_sub_sq`), and proves closedness of the graph of
   any continuous map (`Papers.«arxiv-2306.12852».isClosed_euclideanGraph`).
2. **Euclidean affine gradient**: defines `Papers.«arxiv-2306.12852».affineGradient` representing
   the linear part of an affine map $P : \mathbb{R}^d \to^{\mathrm{aff}} \mathbb{R}$ in the
   canonical inner product (`Papers.«arxiv-2306.12852».affineMap_sub_eq_inner_affineGradient`),
   together with Cauchy–Schwarz pointwise and squared oscillation bounds
   (`Papers.«arxiv-2306.12852».abs_affineMap_sub_le`,
   `Papers.«arxiv-2306.12852».sq_affineMap_sub_le`).
3. **Thickening offset balls for Zygmund graphs**: proves that for every function $f$ in
   `TauCeti.IsHomZygmund` or `TauCeti.MemZygmundClass`, there exists $M > 1$ such that around every
   graph point $z_0 = (x_0, f(x_0))$, every thickening scale $\delta > 0$, and every radius cap
   $r_0 > 0$, there exist $r \in (0, r_0)$ and an open ball $B(z, r)$ contained in the deleted
   $\delta$-thickening of the graph at controlled relative distance (`2 * M + 1` vertically or at
   most `5 * M + 1` in general, as well as the unified `5 * M + 1` form).

## Main declarations

* `Papers.«arxiv-2306.12852».snocHomeomorph_ofLp_castSucc`,
  `Papers.«arxiv-2306.12852».snocHomeomorph_ofLp_last`,
  `Papers.«arxiv-2306.12852».dist_snocHomeomorph_sq`,
  `Papers.«arxiv-2306.12852».norm_snocHomeomorph_sub_sq`
* `Papers.«arxiv-2306.12852».euclideanGraph`, `Papers.«arxiv-2306.12852».euclideanGraph_def`,
  `Papers.«arxiv-2306.12852».mem_euclideanGraph_iff`,
  `Papers.«arxiv-2306.12852».snocHomeomorph_mem_euclideanGraph_iff`,
  `Papers.«arxiv-2306.12852».toLp_snoc_mem_euclideanGraph_iff`,
  `Papers.«arxiv-2306.12852».snocHomeomorph_mem_euclideanGraph`,
  `Papers.«arxiv-2306.12852».euclideanGraph_nonempty`,
  `Papers.«arxiv-2306.12852».isClosed_euclideanGraph`
* `Papers.«arxiv-2306.12852».affineGradient`, `Papers.«arxiv-2306.12852».affineGradient_def`,
  `Papers.«arxiv-2306.12852».affineGradient_ofLp`,
  `Papers.«arxiv-2306.12852».affineMap_sub_eq_inner_affineGradient`,
  `Papers.«arxiv-2306.12852».abs_affineMap_sub_le`,
  `Papers.«arxiv-2306.12852».sq_affineMap_sub_le`,
  `Papers.«arxiv-2306.12852».exists_affineMap_sub_sq_ne_and_sum_abs_sq_gt`
* `Papers.«arxiv-2306.12852».exists_offset_ball_euclideanGraph_of_isHomZygmund`,
  `Papers.«arxiv-2306.12852».exists_offset_ball_euclideanGraph`
* `Papers.«arxiv-2306.12852».exists_offset_ball_euclideanGraph_five_mul_of_isHomZygmund`,
  `Papers.«arxiv-2306.12852».exists_offset_ball_euclideanGraph_five_mul`,
  `Papers.«arxiv-2306.12852».exists_offset_ball_euclideanGraph_le_of_isHomZygmund`,
  `Papers.«arxiv-2306.12852».exists_offset_ball_euclideanGraph_le`

## Source correspondence

* `main.tex` (`arXiv:2306.12852v1`):
  - `\label{diff_in_P}`: `Papers.«arxiv-2306.12852».affineGradient`,
    `Papers.«arxiv-2306.12852».affineMap_sub_eq_inner_affineGradient`,
    `Papers.«arxiv-2306.12852».abs_affineMap_sub_le`,
    `Papers.«arxiv-2306.12852».sq_affineMap_sub_le`,
    `Papers.«arxiv-2306.12852».exists_affineMap_sub_sq_ne_and_sum_abs_sq_gt`.
  - `\label{P_balls}`:
    `Papers.«arxiv-2306.12852».exists_offset_ball_euclideanGraph_of_isHomZygmund`,
    `Papers.«arxiv-2306.12852».exists_offset_ball_euclideanGraph`.
  - `\label{5M_remark}`:
    `Papers.«arxiv-2306.12852».exists_offset_ball_euclideanGraph_five_mul_of_isHomZygmund`,
    `Papers.«arxiv-2306.12852».exists_offset_ball_euclideanGraph_five_mul`,
    `Papers.«arxiv-2306.12852».exists_offset_ball_euclideanGraph_le_of_isHomZygmund`,
    `Papers.«arxiv-2306.12852».exists_offset_ball_euclideanGraph_le`.
-/

public section

namespace Papers.arxiv_2306_12852

open EuclideanSpace TauCeti

/-! ### 1. Coordinate, Metric, and Graph API for `EuclideanSpace.snocHomeomorph` -/

/-- The first `d` coordinates of `EuclideanSpace.snocHomeomorph d (x, y)` agree with `x`. -/
theorem snocHomeomorph_ofLp_castSucc (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) (y : ℝ)
    (i : Fin d) :
    (snocHomeomorph d (x, y)).ofLp i.castSucc = x.ofLp i := by
  rw [snocHomeomorph_apply, WithLp.ofLp_toLp, Fin.snoc_castSucc]

/-- The final coordinate of `EuclideanSpace.snocHomeomorph d (x, y)` equals `y`. -/
theorem snocHomeomorph_ofLp_last (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) (y : ℝ) :
    (snocHomeomorph d (x, y)).ofLp (Fin.last d) = y := by
  rw [snocHomeomorph_apply, WithLp.ofLp_toLp, Fin.snoc_last]

/-- Squared Euclidean distance identity for `EuclideanSpace.snocHomeomorph`, expressing the squared
distance in $\mathbb{R}^{d+1}$ as the sum of squared horizontal and vertical distances. -/
theorem dist_snocHomeomorph_sq (d : ℕ) (p q : EuclideanSpace ℝ (Fin d) × ℝ) :
    dist (snocHomeomorph d p) (snocHomeomorph d q) ^ 2 =
      dist p.1 q.1 ^ 2 + dist p.2 q.2 ^ 2 := by
  rw [snocHomeomorph_eq_snocLinearIsometryEquiv, snocHomeomorph_eq_snocLinearIsometryEquiv,
    (snocLinearIsometryEquiv d).isometry.dist_eq, dist_eq_norm, WithLp.prod_norm_sq_eq_of_L2]
  simp [dist_eq_norm]

/-- Squared Euclidean norm identity for differences of `EuclideanSpace.snocHomeomorph` points. -/
theorem norm_snocHomeomorph_sub_sq (d : ℕ) (x₁ x₂ : EuclideanSpace ℝ (Fin d)) (y₁ y₂ : ℝ) :
    ‖snocHomeomorph d (x₁, y₁) - snocHomeomorph d (x₂, y₂)‖ ^ 2 =
      ‖x₁ - x₂‖ ^ 2 + (y₁ - y₂) ^ 2 := by
  simpa only [dist_eq_norm, Real.norm_eq_abs, sq_abs] using
    dist_snocHomeomorph_sq d (x₁, y₁) (x₂, y₂)

/-- The Euclidean graph $\{(x, f(x)) : x \in \mathbb{R}^d\} \subseteq \mathbb{R}^{d+1}$ of a
real-valued function $f : \mathbb{R}^d \to \mathbb{R}$, embedded via
`EuclideanSpace.snocHomeomorph`. -/
noncomputable def euclideanGraph {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    Set (EuclideanSpace ℝ (Fin (d + 1))) :=
  Set.range fun x ↦ snocHomeomorph d (x, f x)

/-- Definitional unfolding of `euclideanGraph`. -/
theorem euclideanGraph_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    euclideanGraph f = Set.range fun x ↦ snocHomeomorph d (x, f x) := by
  rw [euclideanGraph]

/-- Membership characterization for `euclideanGraph`. -/
@[grind =] theorem mem_euclideanGraph_iff {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {z : EuclideanSpace ℝ (Fin (d + 1))} :
    z ∈ euclideanGraph f ↔ ∃ x : EuclideanSpace ℝ (Fin d), snocHomeomorph d (x, f x) = z :=
  Iff.rfl

/-- A concatenated point `(x, y)` belongs to `euclideanGraph f` if and only if `y = f x`. -/
@[grind =] theorem snocHomeomorph_mem_euclideanGraph_iff {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} {y : ℝ} :
    snocHomeomorph d (x, y) ∈ euclideanGraph f ↔ y = f x := by
  rw [mem_euclideanGraph_iff]
  refine ⟨fun ⟨x', hx'⟩ ↦ ?_, fun hy ↦ ⟨x, congrArg (fun t ↦ snocHomeomorph d (x, t)) hy.symm⟩⟩
  rcases Prod.mk.inj ((snocHomeomorph d).injective hx') with ⟨rfl, rfl⟩
  rfl

/-- Simp-normal-form membership characterization for `WithLp.toLp 2 (Fin.snoc x.ofLp y)` in
`euclideanGraph f`. -/
@[simp, grind =] theorem toLp_snoc_mem_euclideanGraph_iff {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} {y : ℝ} :
    WithLp.toLp 2 (Fin.snoc x.ofLp y) ∈ euclideanGraph f ↔ y = f x := by
  simpa only [snocHomeomorph_apply] using
    (snocHomeomorph_mem_euclideanGraph_iff (f := f) (x := x) (y := y))

/-- Every graph point `(x, f x)` belongs to `euclideanGraph f`. -/
theorem snocHomeomorph_mem_euclideanGraph {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    snocHomeomorph d (x, f x) ∈ euclideanGraph f :=
  ⟨x, rfl⟩

/-- The Euclidean graph of any function $f : \mathbb{R}^d \to \mathbb{R}$ is nonempty. -/
theorem euclideanGraph_nonempty {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    (euclideanGraph f).Nonempty :=
  ⟨snocHomeomorph d (0, f 0), 0, rfl⟩

/-- For every continuous function $f : \mathbb{R}^d \to \mathbb{R}$, its Euclidean graph
`euclideanGraph f` is closed in `EuclideanSpace ℝ (Fin (d + 1))`. -/
theorem isClosed_euclideanGraph {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Continuous f) : IsClosed (euclideanGraph f) := by
  have heq : euclideanGraph f =
      snocHomeomorph d '' {p : EuclideanSpace ℝ (Fin d) × ℝ | f p.1 = p.2} := by
    ext q
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨(x, f x), rfl, rfl⟩
    · rintro ⟨⟨x, y⟩, hxy : f x = y, rfl⟩
      exact ⟨x, congrArg (fun t ↦ snocHomeomorph d (x, t)) hxy⟩
  rw [heq]
  exact (snocHomeomorph d).isClosed_image.mpr
    (isClosed_eq (hf.comp continuous_fst) continuous_snd)

/-! ### 2. Affine Gradient on `EuclideanSpace ℝ (Fin d)` -/

/-- The gradient vector in `EuclideanSpace ℝ (Fin d)` representing the linear part of an affine
functional $P : \mathbb{R}^d \to^{\mathrm{aff}} \mathbb{R}$ with respect to the standard Euclidean
inner product. -/
noncomputable def affineGradient {d : ℕ} (P : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  ∑ i : Fin d, P.linear (EuclideanSpace.single i 1) • EuclideanSpace.single i 1

/-- Definitional unfolding of `affineGradient`. -/
theorem affineGradient_def {d : ℕ} (P : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ) :
    affineGradient P =
      ∑ i : Fin d, P.linear (EuclideanSpace.single i 1) • EuclideanSpace.single i 1 := by
  rw [affineGradient]

/-- Coordinate evaluation of `affineGradient` at `i : Fin d`. -/
@[simp, grind =] theorem affineGradient_ofLp {d : ℕ} (P : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ)
    (i : Fin d) :
    (affineGradient P).ofLp i = P.linear (EuclideanSpace.single i 1) := by
  simp [affineGradient_def, Pi.single_apply]

/-- For every affine functional $P : \mathbb{R}^d \to^{\mathrm{aff}} \mathbb{R}$ and points
$x, x_0 \in \mathbb{R}^d$, the difference $P(x) - P(x_0)$ equals the Euclidean inner product of
`affineGradient P` with $x - x_0$. -/
theorem affineMap_sub_eq_inner_affineGradient {d : ℕ} (P : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ)
    (x x₀ : EuclideanSpace ℝ (Fin d)) :
    P x - P x₀ = inner ℝ (affineGradient P) (x - x₀) := by
  have hvadd : P x = P.linear (x - x₀) + P x₀ := by
    simpa only [vadd_eq_add, sub_add_cancel] using P.map_vadd x₀ (x - x₀)
  have hdecomp : x - x₀ = ∑ i : Fin d, (x - x₀).ofLp i • EuclideanSpace.single i 1 := by
    ext i
    simp [Pi.single_apply]
  have hlin : P.linear (x - x₀) =
      ∑ i : Fin d, (x - x₀).ofLp i * P.linear (EuclideanSpace.single i 1) := by
    conv_lhs => rw [hdecomp]
    simp only [map_sum, map_smul, smul_eq_mul]
  rw [hvadd, add_sub_cancel_right, hlin, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [affineGradient_ofLp, real_inner_eq_re_inner ℝ, RCLike.inner_apply, conj_trivial,
    RCLike.re_to_real]

/-- Pointwise Cauchy–Schwarz oscillation bound for an affine functional on
`EuclideanSpace ℝ (Fin d)`. -/
theorem abs_affineMap_sub_le {d : ℕ} (P : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ)
    (x x₀ : EuclideanSpace ℝ (Fin d)) :
    |P x - P x₀| ≤ ‖affineGradient P‖ * ‖x - x₀‖ := by
  rw [affineMap_sub_eq_inner_affineGradient]
  exact abs_real_inner_le_norm (affineGradient P) (x - x₀)

/-- Squared Cauchy–Schwarz oscillation bound for an affine functional on
`EuclideanSpace ℝ (Fin d)`. -/
theorem sq_affineMap_sub_le {d : ℕ} (P : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ)
    (x x₀ : EuclideanSpace ℝ (Fin d)) :
    (P x - P x₀) ^ 2 ≤ ‖x - x₀‖ ^ 2 * ‖affineGradient P‖ ^ 2 := by
  have h := abs_affineMap_sub_le P x x₀
  have hsq : |P x - P x₀| ^ 2 ≤ (‖affineGradient P‖ * ‖x - x₀‖) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, mul_pow, mul_comm] at hsq
  exact hsq

/-- Concrete counterexample to the two intermediate algebraic steps in the affine oscillation
estimate: (1) for the constant affine functional `P ≡ 1` on `ℝ²`,
`|P x - P x₀| ^ 2 = 0 ≠ 1 = |P (x - x₀)| ^ 2`; and (2) on `Fin 2` with `a = (1, 1)` and
`y = (1, 1)`, `(∑ i : Fin 2, |a i| * |y i|) ^ 2 = 4 > 2 = ∑ i : Fin 2, a i ^ 2 * y i ^ 2`. -/
theorem exists_affineMap_sub_sq_ne_and_sum_abs_sq_gt :
    (∃ (P : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ) (x x₀ : EuclideanSpace ℝ (Fin 2)),
      |P x - P x₀| ^ 2 ≠ |P (x - x₀)| ^ 2) ∧
    (∃ a y : Fin 2 → ℝ,
      (∑ i : Fin 2, a i ^ 2 * y i ^ 2) < (∑ i : Fin 2, |a i| * |y i|) ^ 2) := by
  refine ⟨⟨AffineMap.const ℝ (EuclideanSpace ℝ (Fin 2)) (1 : ℝ), 0, 0, by norm_num⟩,
    ⟨fun _ ↦ 1, fun _ ↦ 1, ?_⟩⟩
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  norm_num

/-! ### 3. Thickening Offset Balls for Zygmund Graphs -/

section OffsetBalls

private lemma vertical_offset_ball_spec {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {P : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ}
    {M₀ R δ s : ℝ} (hM₀ : 0 ≤ M₀) (hR_pos : 0 < R)
    (hP : ∀ x ∈ Metric.ball x₀ R, |f x - P x| ≤ M₀ * R)
    (hs_lb : 2 * M₀ + ‖affineGradient P‖ + 1 ≤ s)
    (hs_δ : (s + 1) * R < δ) :
    let z₀ := EuclideanSpace.snocHomeomorph d (x₀, f x₀)
    let z := EuclideanSpace.snocHomeomorph d (x₀, f x₀ + s * R)
    (∀ i : Fin d, z.ofLp i.castSucc = x₀.ofLp i) ∧
      ‖z - z₀‖ = s * R ∧
      Metric.ball z₀ R ⊆ Metric.thickening δ (euclideanGraph f) ∧
      Metric.ball z R ⊆
        Metric.thickening δ (euclideanGraph f) \ euclideanGraph f := by
  intro z₀ z
  have hG_nonneg : 0 ≤ ‖affineGradient P‖ := norm_nonneg _
  have hs_pos : 0 < s := by linarith
  have hR_lt_δ : R < δ := by nlinarith
  have hz₀_mem : z₀ ∈ euclideanGraph f :=
    snocHomeomorph_mem_euclideanGraph f x₀
  have hball_z₀_δ : Metric.ball z₀ δ ⊆ Metric.thickening δ (euclideanGraph f) :=
    Metric.ball_subset_thickening hz₀_mem δ
  have hcoord : ∀ i : Fin d, z.ofLp i.castSucc = x₀.ofLp i := fun i ↦
    snocHomeomorph_ofLp_castSucc d x₀ (f x₀ + s * R) i
  have hnorm_z : ‖z - z₀‖ = s * R := by
    have hsq : ‖z - z₀‖ ^ 2 = (s * R) ^ 2 := by
      dsimp only [z, z₀]
      rw [norm_snocHomeomorph_sub_sq, sub_self, norm_zero, add_sub_cancel_left]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) (mul_pos hs_pos hR_pos).le).mp hsq
  have hsub_z₀ : Metric.ball z₀ R ⊆ Metric.thickening δ (euclideanGraph f) :=
    (Metric.ball_subset_ball hR_lt_δ.le).trans hball_z₀_δ
  refine ⟨hcoord, hnorm_z, hsub_z₀, fun w hw ↦ ⟨?_, ?_⟩⟩
  · apply hball_z₀_δ
    rw [Metric.mem_ball] at hw ⊢
    have hdist_z : dist z z₀ = s * R := by rw [dist_eq_norm, hnorm_z]
    calc dist w z₀
      _ ≤ dist w z + dist z z₀ := dist_triangle w z z₀
      _ < R + s * R := add_lt_add_of_lt_of_le hw hdist_z.le
      _ = (s + 1) * R := by ring
      _ < δ := hs_δ
  · rintro ⟨x, rfl⟩
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have hw_sq : ‖x - x₀‖ ^ 2 + (f x - (f x₀ + s * R)) ^ 2 < R ^ 2 := by
      have hlt : ‖EuclideanSpace.snocHomeomorph d (x, f x) - z‖ ^ 2 < R ^ 2 :=
        pow_lt_pow_left₀ hw (norm_nonneg _) (by decide)
      rwa [norm_snocHomeomorph_sub_sq] at hlt
    have hx_norm_sq : ‖x - x₀‖ ^ 2 < R ^ 2 := by nlinarith [sq_nonneg (f x - (f x₀ + s * R))]
    have hx_lt : ‖x - x₀‖ < R := by
      nlinarith [sq_nonneg ‖x - x₀‖, norm_nonneg (x - x₀)]
    have hy_sq : |f x - (f x₀ + s * R)| ^ 2 < R ^ 2 := by
      rw [sq_abs]; nlinarith [sq_nonneg ‖x - x₀‖]
    have hy_lt : |f x - (f x₀ + s * R)| < R := by
      nlinarith [abs_nonneg (f x - (f x₀ + s * R))]
    have hy_lb : (s - 1) * R < f x - f x₀ := by linarith [(abs_lt.mp hy_lt).1]
    have hx_ball : x ∈ Metric.ball x₀ R := by rwa [Metric.mem_ball, dist_eq_norm]
    have hfx_P : |f x - P x| ≤ M₀ * R := hP x hx_ball
    have hfx₀_P : |f x₀ - P x₀| ≤ M₀ * R := hP x₀ (Metric.mem_ball_self hR_pos)
    have hP_diff : |P x - P x₀| ≤ ‖affineGradient P‖ * R :=
      (abs_affineMap_sub_le P x x₀).trans
        (mul_le_mul_of_nonneg_left hx_lt.le hG_nonneg)
    have htri : f x - f x₀ ≤ |f x - P x| + |P x - P x₀| + |f x₀ - P x₀| := by
      have h1 := le_abs_self (f x - f x₀)
      have h2 : f x - f x₀ = (f x - P x) + (P x - P x₀) - (f x₀ - P x₀) := by ring
      rw [h2] at h1
      linarith [abs_sub ((f x - P x) + (P x - P x₀)) (f x₀ - P x₀),
        abs_add_le (f x - P x) (P x - P x₀)]
    have hub : f x - f x₀ ≤ (2 * M₀ + ‖affineGradient P‖) * R := by nlinarith
    have hle : (2 * M₀ + ‖affineGradient P‖) * R ≤ (s - 1) * R :=
      mul_le_mul_of_nonneg_right (by linarith) hR_pos.le
    linarith

private lemma horizontal_offset_ball_spec {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {P : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ}
    {M₀ R δ r₀ : ℝ} (hM₀ : 0 ≤ M₀) (hR_pos : 0 < R) (hR_r₀ : R < r₀) (hR_δ : R < δ)
    (hP : ∀ x ∈ Metric.ball x₀ R, |f x - P x| ≤ M₀ * R)
    (hG_gt : 4 * M₀ + 4 < ‖affineGradient P‖) :
    ∃ (z : EuclideanSpace ℝ (Fin (d + 1))) (r : ℝ),
      0 < r ∧ r < r₀ ∧
      Metric.ball (EuclideanSpace.snocHomeomorph d (x₀, f x₀)) r ⊆
        Metric.thickening δ (euclideanGraph f) ∧
      Metric.ball z r ⊆
        Metric.thickening δ (euclideanGraph f) \ euclideanGraph f ∧
      ‖z - EuclideanSpace.snocHomeomorph d (x₀, f x₀)‖ = 3 * r := by
  let g : EuclideanSpace ℝ (Fin d) := affineGradient P
  let G : ℝ := ‖g‖
  have hG_pos : 0 < G := by dsimp only [G]; linarith
  let u : EuclideanSpace ℝ (Fin d) := G⁻¹ • g
  let r : ℝ := (M₀ + 1) * R / G
  let t : ℝ := 3 * r
  let z₀ : EuclideanSpace ℝ (Fin (d + 1)) := EuclideanSpace.snocHomeomorph d (x₀, f x₀)
  let z : EuclideanSpace ℝ (Fin (d + 1)) := EuclideanSpace.snocHomeomorph d (x₀ - t • u, f x₀)
  have hr_pos : 0 < r := by dsimp only [r]; positivity
  have ht_pos : 0 < t := by dsimp only [t]; positivity
  have h4r_lt_R : 4 * r < R := by
    dsimp only [r]
    rw [show 4 * ((M₀ + 1) * R / G) = (4 * M₀ + 4) * R / G by ring, div_lt_iff₀ hG_pos]
    nlinarith
  have hr_lt_R : r < R := by linarith
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u, G]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hG_pos.le), inv_mul_cancel₀ hG_pos.ne']
  have hinner_gu : inner ℝ g u = G := by
    dsimp only [u]
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    change G⁻¹ * G ^ 2 = G
    field_simp [hG_pos.ne']
  have hnorm_z : ‖z - z₀‖ = 3 * r := by
    have hsq : ‖z - z₀‖ ^ 2 = t ^ 2 := by
      dsimp only [z, z₀]
      rw [norm_snocHomeomorph_sub_sq, sub_sub_cancel_left, sub_self, norm_neg,
        norm_smul, Real.norm_of_nonneg ht_pos.le, hu_norm, mul_one]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) ht_pos.le).mp hsq
  have hz₀_mem : z₀ ∈ euclideanGraph f :=
    snocHomeomorph_mem_euclideanGraph f x₀
  have hball_z₀_δ : Metric.ball z₀ δ ⊆ Metric.thickening δ (euclideanGraph f) :=
    Metric.ball_subset_thickening hz₀_mem δ
  have hsub_z₀ : Metric.ball z₀ r ⊆ Metric.thickening δ (euclideanGraph f) :=
    (Metric.ball_subset_ball (hr_lt_R.trans hR_δ).le).trans hball_z₀_δ
  refine ⟨z, r, hr_pos, hr_lt_R.trans hR_r₀, hsub_z₀, fun w hw ↦ ⟨?_, ?_⟩, hnorm_z⟩
  · apply hball_z₀_δ
    rw [Metric.mem_ball] at hw ⊢
    have hdist_z : dist z z₀ = 3 * r := by rw [dist_eq_norm, hnorm_z]
    calc dist w z₀
      _ ≤ dist w z + dist z z₀ := dist_triangle w z z₀
      _ < r + 3 * r := add_lt_add_of_lt_of_le hw hdist_z.le
      _ = 4 * r := by ring
      _ < δ := h4r_lt_R.trans hR_δ
  · rintro ⟨x, rfl⟩
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have hw_sq : ‖x - (x₀ - t • u)‖ ^ 2 + (f x - f x₀) ^ 2 < r ^ 2 := by
      have hlt : ‖EuclideanSpace.snocHomeomorph d (x, f x) - z‖ ^ 2 < r ^ 2 :=
        pow_lt_pow_left₀ hw (norm_nonneg _) (by decide)
      rwa [norm_snocHomeomorph_sub_sq] at hlt
    have hx_shift_sq : ‖x - (x₀ - t • u)‖ ^ 2 < r ^ 2 := by nlinarith [sq_nonneg (f x - f x₀)]
    have hx_shift_lt : ‖x - (x₀ - t • u)‖ < r := by
      nlinarith [norm_nonneg (x - (x₀ - t • u))]
    have hfy_sq : |f x - f x₀| ^ 2 < r ^ 2 := by
      rw [sq_abs]; nlinarith [sq_nonneg ‖x - (x₀ - t • u)‖]
    have hfy_lt : |f x - f x₀| < r := by nlinarith [abs_nonneg (f x - f x₀)]
    have hx_lt_R : ‖x - x₀‖ < R := by
      have hdecomp : x - x₀ = (x - (x₀ - t • u)) - t • u := by abel
      rw [hdecomp]
      calc ‖(x - (x₀ - t • u)) - t • u‖
        _ ≤ ‖x - (x₀ - t • u)‖ + ‖t • u‖ := norm_sub_le _ _
        _ = ‖x - (x₀ - t • u)‖ + 3 * r := by
          rw [norm_smul, Real.norm_of_nonneg ht_pos.le, hu_norm, mul_one]
        _ < r + 3 * r := by linarith
        _ = 4 * r := by ring
        _ < R := h4r_lt_R
    have hx_ball : x ∈ Metric.ball x₀ R := by rwa [Metric.mem_ball, dist_eq_norm]
    have hfx_P : |f x - P x| ≤ M₀ * R := hP x hx_ball
    have hfx₀_P : |f x₀ - P x₀| ≤ M₀ * R := hP x₀ (Metric.mem_ball_self hR_pos)
    have hP_drop : P x₀ - P x = t * inner ℝ g u - inner ℝ g (x - (x₀ - t • u)) := by
      rw [affineMap_sub_eq_inner_affineGradient P x₀ x]
      change inner ℝ g (x₀ - x) = t * inner ℝ g u - inner ℝ g (x - (x₀ - t • u))
      rw [show x₀ - x = t • u - (x - (x₀ - t • u)) by abel, inner_sub_right,
        real_inner_smul_right]
    have ht_gu : t * inner ℝ g u = (3 * M₀ + 3) * R := by
      rw [hinner_gu]
      dsimp only [t, r]
      field_simp [hG_pos.ne']
    have hrem_bd : inner ℝ g (x - (x₀ - t • u)) < (M₀ + 1) * R := by
      have hcs : inner ℝ g (x - (x₀ - t • u)) ≤ G * ‖x - (x₀ - t • u)‖ :=
        (le_abs_self _).trans (abs_real_inner_le_norm g _)
      have hGr : G * r = (M₀ + 1) * R := by
        dsimp only [r]
        field_simp [hG_pos.ne']
      calc inner ℝ g (x - (x₀ - t • u))
        _ ≤ G * ‖x - (x₀ - t • u)‖ := hcs
        _ < G * r := mul_lt_mul_of_pos_left hx_shift_lt hG_pos
        _ = (M₀ + 1) * R := hGr
    have hP_lb : (2 * M₀ + 2) * R < P x₀ - P x := by linarith
    have hP_ub : P x₀ - P x < (2 * M₀ + 1) * R := by
      have hsplit : P x₀ - P x = (P x₀ - f x₀) + (f x₀ - f x) + (f x - P x) := by ring
      have h1 : P x₀ - f x₀ ≤ |f x₀ - P x₀| := by
        rw [abs_sub_comm]; exact le_abs_self _
      have h2 : f x₀ - f x ≤ |f x - f x₀| := by
        rw [abs_sub_comm]; exact le_abs_self _
      have h3 : f x - P x ≤ |f x - P x| := le_abs_self _
      linarith
    linarith

private lemma exists_offset_ball_euclideanGraph_aux {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsHomZygmund f)
    (c : ℝ → ℝ) (hc_lb : ∀ M : ℝ, 1 < M → 2 * M + 1 ≤ c M)
    (hc_ub : ∀ M : ℝ, 1 < M → c M ≤ 5 * M + 1) :
    ∃ M : ℝ, 1 < M ∧
      ∀ (x₀ : EuclideanSpace ℝ (Fin d)) {δ r₀ : ℝ}, 0 < δ → 0 < r₀ →
        ∃ (z : EuclideanSpace ℝ (Fin (d + 1))) (r : ℝ),
          0 < r ∧ r < r₀ ∧
          Metric.ball (EuclideanSpace.snocHomeomorph d (x₀, f x₀)) r ⊆
            Metric.thickening δ (euclideanGraph f) ∧
          Metric.ball z r ⊆
            Metric.thickening δ (euclideanGraph f) \ euclideanGraph f ∧
          (((∀ i : Fin d, z.ofLp i.castSucc = x₀.ofLp i) ∧
              ‖z - EuclideanSpace.snocHomeomorph d (x₀, f x₀)‖ = c M * r) ∨
            ‖z - EuclideanSpace.snocHomeomorph d (x₀, f x₀)‖ ≤ (5 * M + 1) * r) := by
  obtain ⟨M₀, hM₀, happrox⟩ := hf.exists_affineMap_ball
  let M : ℝ := 2 * M₀ + 2
  have hM_gt : 1 < M := by dsimp only [M]; linarith
  have hcM_lb : 2 * M + 1 ≤ c M := hc_lb M hM_gt
  have hcM_ub : c M ≤ 5 * M + 1 := hc_ub M hM_gt
  refine ⟨M, hM_gt, fun x₀ {δ r₀} hδ hr₀ ↦ ?_⟩
  have h5M2_pos : 0 < 2 * (5 * M + 2) := by linarith
  let R : ℝ := min (r₀ / 2) (δ / (2 * (5 * M + 2)))
  have hR_pos : 0 < R := lt_min (half_pos hr₀) (div_pos hδ h5M2_pos)
  have hR_lt_r₀ : R < r₀ := (min_le_left _ _).trans_lt (half_lt_self hr₀)
  have hR_scale_δ : (5 * M + 2) * R < δ := by
    have hle : R ≤ δ / (2 * (5 * M + 2)) := min_le_right _ _
    have hmul : 2 * (5 * M + 2) * R ≤ δ := (le_div_iff₀' h5M2_pos).mp hle
    nlinarith
  obtain ⟨P, hP⟩ := happrox x₀ hR_pos
  let G : ℝ := ‖affineGradient P‖
  by_cases hG1 : G ≤ 1
  · have hs_lb : 2 * M₀ + G + 1 ≤ c M := by
      dsimp only [G] at hG1
      dsimp only [M] at hcM_lb
      linarith
    have hs_δ : (c M + 1) * R < δ := by nlinarith
    obtain ⟨hcoord, hnorm_z, hsub_z₀, hsub_z⟩ :=
      vertical_offset_ball_spec hM₀ hR_pos hP hs_lb hs_δ
    exact ⟨_, R, hR_pos, hR_lt_r₀, hsub_z₀, hsub_z, Or.inl ⟨hcoord, hnorm_z⟩⟩
  · push Not at hG1
    by_cases hG2 : G ≤ 4 * M₀ + 4
    · have hs_lb : 2 * M₀ + G + 1 ≤ 6 * M₀ + 5 := by linarith
      have hs_δ : ((6 * M₀ + 5) + 1) * R < δ := by
        dsimp only [M] at hR_scale_δ
        nlinarith
      obtain ⟨_, hnorm_z, hsub_z₀, hsub_z⟩ :=
        vertical_offset_ball_spec hM₀ hR_pos hP hs_lb hs_δ
      refine ⟨_, R, hR_pos, hR_lt_r₀, hsub_z₀, hsub_z, Or.inr ?_⟩
      rw [hnorm_z]
      dsimp only [M]
      nlinarith
    · push Not at hG2
      have hR_lt_δ : R < δ := by nlinarith
      obtain ⟨z, r, hr_pos, hr_lt, hsub_z₀, hsub_z, hnorm_z⟩ :=
        horizontal_offset_ball_spec hM₀ hR_pos hR_lt_r₀ hR_lt_δ hP hG2
      refine ⟨z, r, hr_pos, hr_lt, hsub_z₀, hsub_z, Or.inr ?_⟩
      rw [hnorm_z]
      nlinarith

/-- For every homogeneous Zygmund function $f : \mathbb{R}^d \to \mathbb{R}$ in
`TauCeti.IsHomZygmund`, there exists $M > 1$ such that for every point
$z_0 = (x_0, f(x_0))$ on the Euclidean graph $E$ of $f$, every $\delta > 0$, and every radius
bound $r_0 > 0$, there exist $r \in (0, r_0)$ and a center $z \in \mathbb{R}^{d+1}$ with
$B(z_0, r) \subseteq E_\delta$, $B(z, r) \subseteq E_\delta \setminus E$, and either $z$ lies
directly above $z_0$ at distance $(2 M + 1) r$ or $\|z - z_0\| \le (5 M + 1) r$. -/
theorem exists_offset_ball_euclideanGraph_of_isHomZygmund {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsHomZygmund f) :
    ∃ M : ℝ, 1 < M ∧
      ∀ (x₀ : EuclideanSpace ℝ (Fin d)) {δ r₀ : ℝ}, 0 < δ → 0 < r₀ →
        ∃ (z : EuclideanSpace ℝ (Fin (d + 1))) (r : ℝ),
          0 < r ∧ r < r₀ ∧
          Metric.ball (EuclideanSpace.snocHomeomorph d (x₀, f x₀)) r ⊆
            Metric.thickening δ (euclideanGraph f) ∧
          Metric.ball z r ⊆
            Metric.thickening δ (euclideanGraph f) \ euclideanGraph f ∧
          (((∀ i : Fin d, z.ofLp i.castSucc = x₀.ofLp i) ∧
              ‖z - EuclideanSpace.snocHomeomorph d (x₀, f x₀)‖ = (2 * M + 1) * r) ∨
            ‖z - EuclideanSpace.snocHomeomorph d (x₀, f x₀)‖ ≤ (5 * M + 1) * r) :=
  exists_offset_ball_euclideanGraph_aux hf (fun M ↦ 2 * M + 1)
    (fun _ _ ↦ le_rfl) (fun _ hM ↦ by linarith)

/-- For every Zygmund function $f : \mathbb{R}^d \to \mathbb{R}$ in `TauCeti.MemZygmundClass`,
there exists $M > 1$ such that for every point $z_0 = (x_0, f(x_0))$ on the Euclidean graph $E$
of $f$, every $\delta > 0$, and every radius bound $r_0 > 0$, there exist $r \in (0, r_0)$ and a
center $z \in \mathbb{R}^{d+1}$ with $B(z_0, r) \subseteq E_\delta$,
$B(z, r) \subseteq E_\delta \setminus E$, and either $z$ lies directly above $z_0$ at distance
$(2 M + 1) r$ or $\|z - z_0\| \le (5 M + 1) r$. -/
theorem exists_offset_ball_euclideanGraph {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemZygmundClass f) :
    ∃ M : ℝ, 1 < M ∧
      ∀ (x₀ : EuclideanSpace ℝ (Fin d)) {δ r₀ : ℝ}, 0 < δ → 0 < r₀ →
        ∃ (z : EuclideanSpace ℝ (Fin (d + 1))) (r : ℝ),
          0 < r ∧ r < r₀ ∧
          Metric.ball (EuclideanSpace.snocHomeomorph d (x₀, f x₀)) r ⊆
            Metric.thickening δ (euclideanGraph f) ∧
          Metric.ball z r ⊆
            Metric.thickening δ (euclideanGraph f) \ euclideanGraph f ∧
          (((∀ i : Fin d, z.ofLp i.castSucc = x₀.ofLp i) ∧
              ‖z - EuclideanSpace.snocHomeomorph d (x₀, f x₀)‖ = (2 * M + 1) * r) ∨
            ‖z - EuclideanSpace.snocHomeomorph d (x₀, f x₀)‖ ≤ (5 * M + 1) * r) :=
  exists_offset_ball_euclideanGraph_of_isHomZygmund hf.isHomZygmund

/-- Unified `(5 * M + 1)`-scale form of the offset-ball existence theorem for homogeneous Zygmund
functions: in the vertical-offset regime the separation factor `2 * M + 1` may be replaced by
`5 * M + 1`. -/
theorem exists_offset_ball_euclideanGraph_five_mul_of_isHomZygmund {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsHomZygmund f) :
    ∃ M : ℝ, 1 < M ∧
      ∀ (x₀ : EuclideanSpace ℝ (Fin d)) {δ r₀ : ℝ}, 0 < δ → 0 < r₀ →
        ∃ (z : EuclideanSpace ℝ (Fin (d + 1))) (r : ℝ),
          0 < r ∧ r < r₀ ∧
          Metric.ball (EuclideanSpace.snocHomeomorph d (x₀, f x₀)) r ⊆
            Metric.thickening δ (euclideanGraph f) ∧
          Metric.ball z r ⊆
            Metric.thickening δ (euclideanGraph f) \ euclideanGraph f ∧
          (((∀ i : Fin d, z.ofLp i.castSucc = x₀.ofLp i) ∧
              ‖z - EuclideanSpace.snocHomeomorph d (x₀, f x₀)‖ = (5 * M + 1) * r) ∨
            ‖z - EuclideanSpace.snocHomeomorph d (x₀, f x₀)‖ ≤ (5 * M + 1) * r) :=
  exists_offset_ball_euclideanGraph_aux hf (fun M ↦ 5 * M + 1)
    (fun _ hM ↦ by linarith) (fun _ _ ↦ le_rfl)

/-- Unified `(5 * M + 1)`-scale form of the offset-ball existence theorem for functions in
`TauCeti.MemZygmundClass`: in the vertical-offset regime the separation factor `2 * M + 1` may be
replaced by `5 * M + 1`. -/
theorem exists_offset_ball_euclideanGraph_five_mul {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemZygmundClass f) :
    ∃ M : ℝ, 1 < M ∧
      ∀ (x₀ : EuclideanSpace ℝ (Fin d)) {δ r₀ : ℝ}, 0 < δ → 0 < r₀ →
        ∃ (z : EuclideanSpace ℝ (Fin (d + 1))) (r : ℝ),
          0 < r ∧ r < r₀ ∧
          Metric.ball (EuclideanSpace.snocHomeomorph d (x₀, f x₀)) r ⊆
            Metric.thickening δ (euclideanGraph f) ∧
          Metric.ball z r ⊆
            Metric.thickening δ (euclideanGraph f) \ euclideanGraph f ∧
          (((∀ i : Fin d, z.ofLp i.castSucc = x₀.ofLp i) ∧
              ‖z - EuclideanSpace.snocHomeomorph d (x₀, f x₀)‖ = (5 * M + 1) * r) ∨
            ‖z - EuclideanSpace.snocHomeomorph d (x₀, f x₀)‖ ≤ (5 * M + 1) * r) :=
  exists_offset_ball_euclideanGraph_five_mul_of_isHomZygmund hf.isHomZygmund

/-- Set-membership form of the thickening offset-ball bound for `TauCeti.IsHomZygmund`: there
exists $M > 1$ such that every graph point $z_0 \in \mathrm{euclideanGraph}(f)$ admits arbitrarily
small open balls in the deleted $\delta$-thickening of the graph at distance at most
$(5 M + 1) r$ from $z_0$. -/
theorem exists_offset_ball_euclideanGraph_le_of_isHomZygmund {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsHomZygmund f) :
    ∃ M : ℝ, 1 < M ∧
      ∀ z₀ ∈ euclideanGraph f, ∀ δ > 0, ∀ r₀ > 0,
        ∃ z : EuclideanSpace ℝ (Fin (d + 1)), ∃ r : ℝ,
          0 < r ∧ r < r₀ ∧
          Metric.ball z r ⊆
            Metric.thickening δ (euclideanGraph f) \ euclideanGraph f ∧
          dist z z₀ ≤ (5 * M + 1) * r := by
  obtain ⟨M, hM, hoff⟩ := exists_offset_ball_euclideanGraph_five_mul_of_isHomZygmund hf
  refine ⟨M, hM, ?_⟩
  rintro z₀ ⟨x₀, rfl⟩ δ hδ r₀ hr₀
  obtain ⟨z, r, hr_pos, hr_lt, _, hball, hdist⟩ := hoff x₀ hδ hr₀
  refine ⟨z, r, hr_pos, hr_lt, hball, ?_⟩
  rw [dist_eq_norm]
  rcases hdist with ⟨_, heq⟩ | hle
  · exact heq.le
  · exact hle

/-- Set-membership form of the thickening offset-ball bound for `TauCeti.MemZygmundClass`: there
exists $M > 1$ such that every graph point $z_0 \in \mathrm{euclideanGraph}(f)$ admits arbitrarily
small open balls in the deleted $\delta$-thickening of the graph at distance at most
$(5 M + 1) r$ from $z_0$. -/
theorem exists_offset_ball_euclideanGraph_le {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemZygmundClass f) :
    ∃ M : ℝ, 1 < M ∧
      ∀ z₀ ∈ euclideanGraph f, ∀ δ > 0, ∀ r₀ > 0,
        ∃ z : EuclideanSpace ℝ (Fin (d + 1)), ∃ r : ℝ,
          0 < r ∧ r < r₀ ∧
          Metric.ball z r ⊆
            Metric.thickening δ (euclideanGraph f) \ euclideanGraph f ∧
          dist z z₀ ≤ (5 * M + 1) * r :=
  exists_offset_ball_euclideanGraph_le_of_isHomZygmund hf.isHomZygmund

end OffsetBalls

end Papers.arxiv_2306_12852

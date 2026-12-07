module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Daniel McGinnis,
"A complex analogue of the Goodman-Pollack-Wenger theorem",
arXiv:2303.16467 (arXiv:2303.16467v2), https://arxiv.org/abs/2303.16467.
Original paper copyright (c) 2023 Daniel McGinnis, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Geometry.Convex.HyperplaneTransversal
public import Mathlib.Analysis.Normed.Group.BallSphere
public import Papers.arxiv_2303_16467.DependencyConsistency

import PaperLib.Topology.BorsukUlam.OctahedralTucker
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.InnerProductSpace.Euclidean.Complex

/-!
# The Complex Goodman-Pollack-Wenger Theorem

This module formalizes the complex analogue of the Goodman-Pollack-Wenger hyperplane transversal
theorem from Section 3 of Daniel McGinnis, *A complex analogue of the Goodman-Pollack-Wenger
theorem* (`arXiv:2303.16467v2`), proved completely under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Borsuk-Ulam theorem and complex unit-sphere bridge**: `borsuk_ulam` states the odd-map
   Borsuk-Ulam theorem on Euclidean spheres `S^n → ℝ^m` (`m ≤ n`), and
   `borsuk_ulam_complex_sphere` transports it via `TauCeti.complexEuclideanRealLinearIsometryEquiv`
   to continuous odd maps from the unit sphere in `ℂ^(d + 1)` (`S^(2d + 1)`) to `ℂ × ℂ^(d - 1)`
   (`ℝ^(2d)`).
2. **Acute-angle line-projection inequality**: `re_conj_lineProjScalar_mul_inner_pos`,
   `starProjection_span_singleton_eq_inner_smul`, `re_conj_lineProjScalar_mul_of_starProjection_eq`,
   and `real_inner_lineProjScalar_smul_starProjection_pos` formalize the strict acute-angle
   inequality between the closest point `p • x` of the orthogonal projection of a compact convex
   set `K` onto `ℂ ∙ x` and any projected point `proj_x(y)`.
3. **Complex Goodman-Pollack-Wenger theorem and bounded-cardinality form**:
   `hasTransversal_imp_exists_isDependencyConsistent`,
   `exists_isDependencyConsistent_imp_hasTransversal`, `complex_goodman_pollack_wenger`, and
   `complex_goodman_pollack_wenger_bounded` characterize the existence of a complex
   `(d - 1)`-transversal to a finite family of nonempty compact `ℝ`-convex subsets of `ℂ^d` by
   dependency-consistency (and `(2 * d + 1)`-bounded dependency-consistency) with some subset
   `P ⊆ ℂ^(d - 1)`. Concrete positive and negative closed-ball witnesses in `ℂ^2` are constructed
   in `Papers.arxiv_2303_16467.ComplexBallWitnesses`.

## Main declarations

- `Papers.arxiv_2303_16467.borsuk_ulam`: the Euclidean Borsuk-Ulam theorem for continuous odd
  maps `S^n → ℝ^m` (`m ≤ n`).
- `Papers.arxiv_2303_16467.borsuk_ulam_complex_sphere`: existence of a zero for continuous odd
  maps from the unit sphere in `ℂ^(d + 1)` to `ℂ × ℂ^(d - 1)` (`1 ≤ d`), derived directly from
  `borsuk_ulam`.
- `Papers.arxiv_2303_16467.re_conj_lineProjScalar_mul_inner_pos`,
  `Papers.arxiv_2303_16467.starProjection_span_singleton_eq_inner_smul`,
  `Papers.arxiv_2303_16467.re_conj_lineProjScalar_mul_of_starProjection_eq`,
  `Papers.arxiv_2303_16467.real_inner_lineProjScalar_smul_starProjection_pos`: acute-angle
  orthogonal-projection inequalities on `ℂ ∙ x`.
- `Papers.arxiv_2303_16467.hasTransversal_imp_exists_isDependencyConsistent`: forward direction
  of the complex hyperplane transversal theorem.
- `Papers.arxiv_2303_16467.exists_isDependencyConsistent_imp_hasTransversal`: backward direction
  of the complex hyperplane transversal theorem.
- `Papers.arxiv_2303_16467.complex_goodman_pollack_wenger`: the complex Goodman-Pollack-Wenger
  theorem.
- `Papers.arxiv_2303_16467.complex_goodman_pollack_wenger_bounded`: bounded-cardinality
  characterization via `IsBoundedDependencyConsistent (2 * d + 1)`.

## Source correspondence

- Theorem 3.3 (`main.tex`, lines 190–192,
  `arXiv:2303.16467v2`): `Papers.arxiv_2303_16467.borsuk_ulam`, together with the complex
  sphere bridge (`lines 208–217`) `Papers.arxiv_2303_16467.borsuk_ulam_complex_sphere`.
- Figure 1 (`main.tex`, lines 233–234 and 237–252,
  `arXiv:2303.16467v2`): `Papers.arxiv_2303_16467.re_conj_lineProjScalar_mul_inner_pos`,
  `Papers.arxiv_2303_16467.starProjection_span_singleton_eq_inner_smul`,
  `Papers.arxiv_2303_16467.re_conj_lineProjScalar_mul_of_starProjection_eq`,
  `Papers.arxiv_2303_16467.real_inner_lineProjScalar_smul_starProjection_pos`.
- Theorem 3.4 (`main.tex`, lines 194–235,
  `arXiv:2303.16467v2`):
  `Papers.arxiv_2303_16467.hasTransversal_imp_exists_isDependencyConsistent`,
  `Papers.arxiv_2303_16467.exists_isDependencyConsistent_imp_hasTransversal`,
  `Papers.arxiv_2303_16467.complex_goodman_pollack_wenger`.
- Remark 3.2 (`main.tex`, lines 180–187 and 229,
  `arXiv:2303.16467v2`): `Papers.arxiv_2303_16467.complex_goodman_pollack_wenger_bounded`.

## Formalization notes

In Theorem 3.4 (`main.tex`, lines 196–199, `arXiv:2303.16467v2`), the backward direction and
equivalences (`exists_isDependencyConsistent_imp_hasTransversal`, `complex_goodman_pollack_wenger`,
and `complex_goodman_pollack_wenger_bounded`) assume `1 ≤ d`, `∀ F ∈ 𝓕, F.Nonempty`, and
`∀ F ∈ 𝓕, IsCompact F` in addition to `∀ F ∈ 𝓕, Convex ℝ F`:
- `1 ≤ d` guards against `ℕ`-subtraction underflow in `d - 1` (since `(-1)`-transversals in
  `ℂ^0` are undefined, matching `goodman_pollack_wenger`);
- `∀ F ∈ 𝓕, F.Nonempty` excludes empty member sets (a singleton `{∅}` is compact, `ℝ`-convex,
  and vacuously dependency-consistent with `{0} ⊆ ℂ^(d - 1)` yet admits no transversal, and the
  `(2 * k + 3)`-reduction requires nonemptiness);
- `∀ F ∈ 𝓕, IsCompact F` is required for existence and continuity of minimal-norm projections
  onto complex lines; without compactness the equivalence fails even for nonempty, bounded,
  `ℝ`-convex subsets of `ℂ^1` and `ℂ^2`. See `README.md#formalization-notes`,
  `Papers.arxiv_2303_16467.counterexample_thm_main_without_compactness` in
  `Papers/arxiv_2303_16467/Errata.lean`, and
  `Papers.arxiv_2303_16467.counterexample_thm_main_without_compactness_dim_two` in
  `Papers/arxiv_2303_16467/ErrataDimTwo.lean`.
-/

public section

namespace Papers.arxiv_2303_16467

/-! ### 1. Borsuk-Ulam Theorem and Complex Sphere Bridge -/

/-- **Borsuk-Ulam Theorem**: for `m ≤ n`, every continuous odd map from the unit Euclidean sphere
`S^n ⊆ ℝ^(n + 1)` to `ℝ^m` attains `0` in its range. -/
theorem borsuk_ulam {n m : ℕ} (hnm : m ≤ n)
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
      EuclideanSpace ℝ (Fin m)}
    (hf_cont : Continuous f) (hf_odd : ∀ x, f (-x) = -f x) :
    (0 : EuclideanSpace ℝ (Fin m)) ∈ Set.range f :=
  exists_zero_of_continuous_odd_sphere_euclidean hnm hf_cont hf_odd

/-- **Complex-Sphere Borsuk-Ulam Bridge**: for `1 ≤ d`, every continuous odd map from the unit
sphere in `ℂ^(d + 1)` (isometric to `S^(2d + 1)`) to `ℂ × ℂ^(d - 1)` (of real dimension `2 * d`)
has a zero, proved directly from `borsuk_ulam` via
`TauCeti.complexEuclideanRealLinearIsometryEquiv`. -/
theorem borsuk_ulam_complex_sphere {d : ℕ} (hd : 1 ≤ d)
    {f : Metric.sphere (0 : EuclideanSpace ℂ (Fin (d + 1))) 1 →
      ℂ × EuclideanSpace ℂ (Fin (d - 1))}
    (hf_cont : Continuous f) (hf_odd : ∀ x, f (-x) = -f x) :
    ∃ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin (d + 1))) 1, f x = 0 := by
  let eCast : EuclideanSpace ℝ (Fin ((2 * d + 1) + 1)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (2 * (d + 1))) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr (by omega))
  let eDom : EuclideanSpace ℝ (Fin ((2 * d + 1) + 1)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℂ (Fin (d + 1)) :=
    eCast.trans (TauCeti.complexEuclideanRealLinearIsometryEquiv (d + 1)).symm
  let sDom : Metric.sphere (0 : EuclideanSpace ℝ (Fin ((2 * d + 1) + 1))) 1 →
      Metric.sphere (0 : EuclideanSpace ℂ (Fin (d + 1))) 1 :=
    fun x ↦ ⟨eDom x.1, by
      rw [mem_sphere_zero_iff_norm, eDom.norm_map]
      exact mem_sphere_zero_iff_norm.mp x.2⟩
  have hsDom_cont : Continuous sDom :=
    Continuous.subtype_mk (eDom.continuous.comp continuous_subtype_val) _
  have hsDom_odd : ∀ x, sDom (-x) = -sDom x := fun x ↦
    Subtype.ext (eDom.map_neg x.1)
  have hfinrank : Module.finrank ℝ (ℂ × EuclideanSpace ℂ (Fin (d - 1))) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * d))) := by
    rw [Module.finrank_prod, Complex.finrank_real_complex, finrank_real_of_complex,
      finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
    omega
  let eCod : (ℂ × EuclideanSpace ℂ (Fin (d - 1))) ≃L[ℝ] EuclideanSpace ℝ (Fin (2 * d)) :=
    (LinearEquiv.ofFinrankEq (ℂ × EuclideanSpace ℂ (Fin (d - 1)))
      (EuclideanSpace ℝ (Fin (2 * d))) hfinrank).toContinuousLinearEquiv
  let g : Metric.sphere (0 : EuclideanSpace ℝ (Fin ((2 * d + 1) + 1))) 1 →
      EuclideanSpace ℝ (Fin (2 * d)) :=
    fun x ↦ eCod (f (sDom x))
  have hg_cont : Continuous g := eCod.continuous.comp (hf_cont.comp hsDom_cont)
  have hg_odd : ∀ x, g (-x) = -g x := fun x ↦ by
    simp only [g, hsDom_odd, hf_odd, map_neg]
  obtain ⟨y, hy⟩ := borsuk_ulam (Nat.le_succ (2 * d)) hg_cont hg_odd
  exact ⟨sDom y, eCod.map_eq_zero_iff.mp hy⟩

/-! ### 2. Acute-Angle Line-Projection Inequality -/

/-- **Acute-Angle Line-Projection Inequality**: for a nonempty, compact, `ℝ`-convex set `K` in a
complex inner product space `H`, if the minimal-norm scalar
`p = Convex.lineProjScalar K hK_ne hK_comp hK_conv x` is nonzero, then every `y ∈ K` satisfies
`0 < (star p * inner ℂ x y).re`. -/
theorem re_conj_lineProjScalar_mul_inner_pos {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {K : Set H} (hK_ne : K.Nonempty) (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    {x y : H} (hy : y ∈ K)
    (hp : Convex.lineProjScalar (𝕜 := ℂ) K hK_ne hK_comp hK_conv x ≠ 0) :
    0 < (star (Convex.lineProjScalar (𝕜 := ℂ) K hK_ne hK_comp hK_conv x) *
      inner ℂ x y).re := by
  have hpos : 0 < ‖Convex.lineProjScalar (𝕜 := ℂ) K hK_ne hK_comp hK_conv x‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr hp)
  have hle := Convex.norm_sq_lineProjScalar_le_re (𝕜 := ℂ) hK_ne hK_comp hK_conv (x := x) hy
  exact hpos.trans_le hle

/-- For a unit vector `x` (`‖x‖ = 1`) in a complex inner product space `H`, orthogonal projection
onto the complex line `ℂ ∙ x` is given by `Submodule.starProjection (ℂ ∙ x) y =
inner ℂ x y • x`. -/
theorem starProjection_span_singleton_eq_inner_smul {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {x : H} (hx : ‖x‖ = 1) (y : H) :
    Submodule.starProjection (ℂ ∙ x) y = inner ℂ x y • x :=
  Submodule.starProjection_unit_singleton ℂ hx y

/-- If `‖x‖ = 1`, `y ∈ K`, `Submodule.starProjection (ℂ ∙ x) y = c • x`, and
`p = Convex.lineProjScalar K hK_ne hK_comp hK_conv x ≠ 0`, then `0 < (star p * c).re`. -/
theorem re_conj_lineProjScalar_mul_of_starProjection_eq {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {K : Set H} (hK_ne : K.Nonempty) (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    {x y : H} (hx : ‖x‖ = 1) (hy : y ∈ K) {c : ℂ}
    (hc : Submodule.starProjection (ℂ ∙ x) y = c • x)
    (hp : Convex.lineProjScalar (𝕜 := ℂ) K hK_ne hK_comp hK_conv x ≠ 0) :
    0 < (star (Convex.lineProjScalar (𝕜 := ℂ) K hK_ne hK_comp hK_conv x) * c).re := by
  have hx_ne : x ≠ 0 := by
    intro h0
    simp [h0] at hx
  have hc_eq : c = inner ℂ x y := by
    have hsmul : inner ℂ x y • x = c • x :=
      (starProjection_span_singleton_eq_inner_smul hx y).symm.trans hc
    have hsub : (c - inner ℂ x y) • x = 0 := by
      rw [sub_smul, sub_eq_zero]
      exact hsmul.symm
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hx_ne)
  rw [hc_eq]
  exact re_conj_lineProjScalar_mul_inner_pos hK_ne hK_comp hK_conv hy hp

/-- Geometric acute-angle form on the complex line `ℂ ∙ x`: for `‖x‖ = 1`, `y ∈ K`, and
`p = Convex.lineProjScalar K hK_ne hK_comp hK_conv x ≠ 0`, the real inner product
`(inner ℂ (p • x) (Submodule.starProjection (ℂ ∙ x) y)).re` between the closest projected point
`p • x` and the orthogonal projection of `y` onto `ℂ ∙ x` is strictly positive. -/
theorem real_inner_lineProjScalar_smul_starProjection_pos {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {K : Set H} (hK_ne : K.Nonempty) (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    {x y : H} (hx : ‖x‖ = 1) (hy : y ∈ K)
    (hp : Convex.lineProjScalar (𝕜 := ℂ) K hK_ne hK_comp hK_conv x ≠ 0) :
    0 < (inner ℂ (Convex.lineProjScalar (𝕜 := ℂ) K hK_ne hK_comp hK_conv x • x)
      (Submodule.starProjection (ℂ ∙ x) y)).re := by
  set p : ℂ := Convex.lineProjScalar (𝕜 := ℂ) K hK_ne hK_comp hK_conv x
  rw [starProjection_span_singleton_eq_inner_smul hx y,
    inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, hx]
  simp only [RCLike.ofReal_one, one_pow, mul_one, starRingEnd_apply]
  exact re_conj_lineProjScalar_mul_inner_pos hK_ne hK_comp hK_conv hy hp

/-! ### 3. The Complex Goodman-Pollack-Wenger Theorem -/

/-- Forward ("only if") direction of the complex Goodman-Pollack-Wenger theorem: any finite family
`𝓕` of subsets of `ℂ^d` admitting a complex `(d - 1)`-transversal is dependency-consistent with
some subset `P ⊆ ℂ^(d - 1)`. -/
theorem hasTransversal_imp_exists_isDependencyConsistent {d : ℕ}
    {𝓕 : Finset (Set (EuclideanSpace ℂ (Fin d)))}
    (hT : AffineSubspace.HasTransversal ℂ (d - 1)
      (𝓕 : Set (Set (EuclideanSpace ℂ (Fin d))))) :
    ∃ P : Set (EuclideanSpace ℂ (Fin (d - 1))), IsDependencyConsistent 𝓕 P := by
  rw [AffineSubspace.hasTransversal_iff] at hT
  obtain ⟨T, hT_trans⟩ := hT
  rw [AffineSubspace.isTransversal_iff] at hT_trans
  obtain ⟨⟨p₀, hp₀⟩, -, hT_dim, hT_inter⟩ := hT_trans
  have hfinrank : Module.finrank ℂ T.direction =
      Module.finrank ℂ (EuclideanSpace ℂ (Fin (d - 1))) := by
    rw [hT_dim, finrank_euclideanSpace_fin]
  let e : T.direction ≃ₗ[ℂ] EuclideanSpace ℂ (Fin (d - 1)) :=
    LinearEquiv.ofFinrankEq T.direction (EuclideanSpace ℂ (Fin (d - 1))) hfinrank
  choose q hq using fun F : ↥𝓕 ↦ hT_inter F.1 F.2
  let v : ↥𝓕 → T.direction :=
    fun F ↦ ⟨q F -ᵥ p₀, AffineSubspace.vsub_mem_direction (hq F).1 hp₀⟩
  let φ : ↥𝓕 → EuclideanSpace ℂ (Fin (d - 1)) := fun F ↦ e (v F)
  refine ⟨Set.range φ, isDependencyConsistent_iff.mpr ⟨φ, Set.mem_range_self, ?_⟩⟩
  intro 𝓕' a ha_ne ha_sum ha_comb
  refine ⟨fun _ ↦ 1, q, fun _ _ ↦ zero_le_one, fun F _ ↦ (hq F).2, ?_, ?_, ?_⟩
  · simpa using ha_ne
  · simpa using ha_sum
  · have hv_sum : ∑ F ∈ 𝓕', a F • v F = 0 := by
      apply e.injective
      rw [map_sum, map_zero]
      simpa [φ] using ha_comb
    have hcoe_sum : ∑ F ∈ 𝓕', a F • (q F - p₀) = 0 := by
      have h := congrArg Subtype.val hv_sum
      simpa [Submodule.coe_sum, v, vsub_eq_sub] using h
    have hsplit : ∑ F ∈ 𝓕', a F • (q F - p₀) =
        (∑ F ∈ 𝓕', a F • q F) - (∑ F ∈ 𝓕', a F) • p₀ := by
      simp [smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]
    rw [hsplit, ha_sum, zero_smul, sub_zero] at hcoe_sum
    simpa using hcoe_sum

/-- Linear embedding `ℂ^d →ₗ[ℂ] ℂ^(d + 1)` appending `0` in the last coordinate. -/
private noncomputable def linearLift (d : ℕ) :
    EuclideanSpace ℂ (Fin d) →ₗ[ℂ] EuclideanSpace ℂ (Fin (d + 1)) where
  toFun y := (WithLp.equiv 2 (Fin (d + 1) → ℂ)).symm (Fin.snoc (WithLp.equiv 2 _ y) 0)
  map_add' y₁ y₂ := by
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
  map_smul' c y := by
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp

/-- Affine lift `ℂ^d → ℂ^(d + 1)` sending `y` to `(y_0, …, y_{d - 1}, 1)` in the hyperplane
`H = {z ∈ ℂ^(d + 1) | z_{d + 1} = 1}`. -/
private noncomputable def affineLift {d : ℕ} (y : EuclideanSpace ℂ (Fin d)) :
    EuclideanSpace ℂ (Fin (d + 1)) :=
  linearLift d y + EuclideanSpace.single (Fin.last d) 1

private lemma affineLift_castSucc {d : ℕ} (y : EuclideanSpace ℂ (Fin d)) (j : Fin d) :
    affineLift y (Fin.castSucc j) = y j := by
  simp [affineLift, linearLift, Fin.castSucc_ne_last]

private lemma affineLift_last {d : ℕ} (y : EuclideanSpace ℂ (Fin d)) :
    affineLift y (Fin.last d) = 1 := by
  simp [affineLift, linearLift]

private lemma continuous_affineLift {d : ℕ} :
    Continuous (@affineLift d) :=
  (linearLift d).continuous_of_finiteDimensional.add continuous_const

private lemma convex_image_affineLift {d : ℕ} {F : Set (EuclideanSpace ℂ (Fin d))}
    (hF : Convex ℝ F) : Convex ℝ (affineLift '' F) := by
  have hlin : Convex ℝ (linearLift d '' F) :=
    hF.linear_image ((linearLift d).restrictScalars ℝ)
  have heq : affineLift '' F =
      ((fun z ↦ z + EuclideanSpace.single (Fin.last d) 1) ∘ linearLift d) '' F := rfl
  rw [heq, Set.image_comp]
  simpa [add_comm] using hlin.translate (EuclideanSpace.single (Fin.last d) (1 : ℂ))

/-- Projection of `x : ℂ^(d + 1)` onto its first `d` coordinates in `ℂ^d`. -/
private noncomputable def initCoords {d : ℕ}
    (x : EuclideanSpace ℂ (Fin (d + 1))) : EuclideanSpace ℂ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℂ)).symm fun j ↦ x (Fin.castSucc j)

private lemma inner_affineLift {d : ℕ} (x : EuclideanSpace ℂ (Fin (d + 1)))
    (y : EuclideanSpace ℂ (Fin d)) :
    inner ℂ x (affineLift y) = inner ℂ (initCoords x) y + star (x (Fin.last d)) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply]
  rw [Fin.sum_univ_castSucc]
  simp only [affineLift_castSucc, affineLift_last, initCoords, WithLp.equiv_symm_apply, one_mul]

private lemma last_ne_zero_of_norm_eq_one_of_initCoords_eq_zero {d : ℕ}
    {x : EuclideanSpace ℂ (Fin (d + 1))} (hx : ‖x‖ = 1) (hu : initCoords x = 0) :
    x (Fin.last d) ≠ 0 := by
  intro hlast
  have hx0 : x = 0 := by
    ext i
    refine Fin.lastCases hlast (fun j ↦ ?_) i
    have hj := congrFun (congrArg (WithLp.equiv 2 (Fin d → ℂ)) hu) j
    simpa [initCoords] using hj
  simp [hx0] at hx

private lemma sum_smul_affineLift_eq_zero {α : Type*} {d : ℕ} {s : Finset α}
    {c : α → ℂ} {q : α → EuclideanSpace ℂ (Fin d)}
    (hc_sum : ∑ i ∈ s, c i = 0) (hq_sum : ∑ i ∈ s, c i • q i = 0) :
    ∑ i ∈ s, c i • affineLift (q i) = 0 := by
  have hsplit : ∑ i ∈ s, c i • affineLift (q i) =
      linearLift d (∑ i ∈ s, c i • q i) +
        (∑ i ∈ s, c i) • EuclideanSpace.single (Fin.last d) (1 : ℂ) := by
    simp [affineLift, smul_add, Finset.sum_add_distrib, map_sum, map_smul, Finset.sum_smul]
  rw [hsplit, hq_sum, hc_sum, map_zero, zero_smul, add_zero]

/-- Backward ("if") direction of the complex Goodman-Pollack-Wenger theorem: for `1 ≤ d`, any
finite family `𝓕` of nonempty, compact, `ℝ`-convex subsets of `ℂ^d` that is dependency-consistent
with some subset `P ⊆ ℂ^(d - 1)` admits a complex `(d - 1)`-transversal. -/
theorem exists_isDependencyConsistent_imp_hasTransversal {d : ℕ} (hd : 1 ≤ d)
    {𝓕 : Finset (Set (EuclideanSpace ℂ (Fin d)))}
    (h𝓕_ne : ∀ F ∈ 𝓕, F.Nonempty)
    (h𝓕_conv : ∀ F ∈ 𝓕, Convex ℝ F)
    (h𝓕_comp : ∀ F ∈ 𝓕, IsCompact F)
    (hdep : ∃ P : Set (EuclideanSpace ℂ (Fin (d - 1))), IsDependencyConsistent 𝓕 P) :
    AffineSubspace.HasTransversal ℂ (d - 1)
      (𝓕 : Set (Set (EuclideanSpace ℂ (Fin d)))) := by
  classical
  rcases 𝓕.eq_empty_or_nonempty with rfl | h𝓕_nonempty
  · simpa using AffineSubspace.hasTransversal_empty_hyperplane (𝕜 := ℂ) hd
  obtain ⟨P, hP⟩ := hdep
  rw [isDependencyConsistent_iff] at hP
  obtain ⟨φ, -, hφ⟩ := hP
  have hK_ne : ∀ F : ↥𝓕, (affineLift '' F.1).Nonempty :=
    fun F ↦ (h𝓕_ne F.1 F.2).image affineLift
  have hK_comp : ∀ F : ↥𝓕, IsCompact (affineLift '' F.1) :=
    fun F ↦ (h𝓕_comp F.1 F.2).image continuous_affineLift
  have hK_conv : ∀ F : ↥𝓕, Convex ℝ (affineLift '' F.1) :=
    fun F ↦ convex_image_affineLift (h𝓕_conv F.1 F.2)
  let p : ↥𝓕 → Metric.sphere (0 : EuclideanSpace ℂ (Fin (d + 1))) 1 → ℂ :=
    fun F x ↦ Convex.lineProjScalar (𝕜 := ℂ) (affineLift '' F.1)
      (hK_ne F) (hK_comp F) (hK_conv F) x.1
  have hp_cont : ∀ F : ↥𝓕, Continuous (p F) := fun F ↦
    (Convex.continuous_lineProjScalar (𝕜 := ℂ) (hK_ne F) (hK_comp F) (hK_conv F)).comp
      continuous_subtype_val
  have hp_odd : ∀ (F : ↥𝓕) (x : Metric.sphere (0 : EuclideanSpace ℂ (Fin (d + 1))) 1),
      p F (-x) = -p F x := fun F x ↦
    Convex.lineProjScalar_neg (𝕜 := ℂ) (hK_ne F) (hK_comp F) (hK_conv F) x.1
  let f : Metric.sphere (0 : EuclideanSpace ℂ (Fin (d + 1))) 1 →
      ℂ × EuclideanSpace ℂ (Fin (d - 1)) :=
    fun x ↦ (∑ F : ↥𝓕, p F x, ∑ F : ↥𝓕, star (p F x) • φ F)
  have hf_cont : Continuous f :=
    (continuous_finsetSum Finset.univ fun F _ ↦ hp_cont F).prodMk
      (continuous_finsetSum Finset.univ fun F _ ↦
        (continuous_star.comp (hp_cont F)).smul continuous_const)
  have hf_odd : ∀ x, f (-x) = -f x := fun x ↦ by
    ext <;> simp [f, hp_odd, Finset.sum_neg_distrib, neg_smul]
  obtain ⟨x₀, hx₀_zero⟩ := borsuk_ulam_complex_sphere hd hf_cont hf_odd
  have hx₀_norm : ‖x₀.1‖ = 1 := mem_sphere_zero_iff_norm.mp x₀.2
  have hsum_p : ∑ F : ↥𝓕, p F x₀ = 0 := congrArg Prod.fst hx₀_zero
  have hsum_φ : ∑ F : ↥𝓕, star (p F x₀) • φ F = 0 := congrArg Prod.snd hx₀_zero
  let u : EuclideanSpace ℂ (Fin d) := initCoords x₀.1
  have hu_ne : u ≠ 0 := by
    intro hu0
    have hlast_ne : x₀.1 (Fin.last d) ≠ 0 :=
      last_ne_zero_of_norm_eq_one_of_initCoords_eq_zero hx₀_norm hu0
    have hp_const : ∀ F : ↥𝓕, p F x₀ = star (x₀.1 (Fin.last d)) := by
      intro F
      refine Convex.lineProjScalar_eq_of_forall_inner_eq fun z hz ↦ ?_
      rcases hz with ⟨y, -, rfl⟩
      rw [inner_affineLift, show initCoords x₀.1 = 0 from hu0, inner_zero_left, zero_add]
    have hcard_pos : 0 < Fintype.card ↥𝓕 :=
      Fintype.card_pos_iff.mpr ⟨⟨h𝓕_nonempty.choose, h𝓕_nonempty.choose_spec⟩⟩
    have hsum_ne : ∑ F : ↥𝓕, p F x₀ ≠ 0 := by
      simp only [hp_const, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr hcard_pos.ne') (star_ne_zero.mpr hlast_ne)
    exact hsum_ne hsum_p
  have hp_all_zero : ∀ F : ↥𝓕, p F x₀ = 0 := by
    by_contra hnot
    push Not at hnot
    obtain ⟨F₀, hF₀_ne⟩ := hnot
    let 𝓕' : Finset ↥𝓕 := Finset.univ.filter fun F : ↥𝓕 ↦ p F x₀ ≠ 0
    let a : ↥𝓕 → ℂ := fun F ↦ star (p F x₀)
    have ha_ne : ∃ F ∈ 𝓕', a F ≠ 0 :=
      ⟨F₀, Finset.mem_filter.mpr ⟨Finset.mem_univ F₀, hF₀_ne⟩, star_ne_zero.mpr hF₀_ne⟩
    have ha_sum : ∑ F ∈ 𝓕', a F = 0 := by
      have hfilter : ∑ F ∈ 𝓕', p F x₀ = ∑ F : ↥𝓕, p F x₀ :=
        Finset.sum_filter_ne_zero (s := Finset.univ) (f := fun F : ↥𝓕 ↦ p F x₀)
      calc
        ∑ F ∈ 𝓕', a F = star (∑ F ∈ 𝓕', p F x₀) := (star_sum 𝓕' fun F ↦ p F x₀).symm
        _ = star (∑ F : ↥𝓕, p F x₀) := by rw [hfilter]
        _ = 0 := by rw [hsum_p, star_zero]
    have ha_comb : ∑ F ∈ 𝓕', a F • φ F = 0 := by
      rw [← hsum_φ]
      refine Finset.sum_filter_of_ne fun F _ hsmul h0 ↦ hsmul ?_
      simp [a, h0]
    obtain ⟨r, q, hr_nonneg, hq_mem, hr_ne, hr_sum, hr_comb⟩ :=
      hφ 𝓕' a ha_ne ha_sum ha_comb
    have hlift_zero : ∑ F ∈ 𝓕', ((r F : ℂ) * a F) • affineLift (q F) = 0 :=
      sum_smul_affineLift_eq_zero hr_sum hr_comb
    have hproj_zero :
        Submodule.starProjection (ℂ ∙ x₀.1)
          (∑ F ∈ 𝓕', ((r F : ℂ) * a F) • affineLift (q F)) = 0 := by
      rw [hlift_zero, map_zero]
    have hproj_expand :
        Submodule.starProjection (ℂ ∙ x₀.1)
          (∑ F ∈ 𝓕', ((r F : ℂ) * a F) • affineLift (q F)) =
          (∑ F ∈ 𝓕', (r F : ℂ) * (a F * inner ℂ x₀.1 (affineLift (q F)))) • x₀.1 := by
      rw [map_sum]
      simp_rw [map_smul,
        starProjection_span_singleton_eq_inner_smul hx₀_norm, smul_smul, mul_assoc]
      rw [← Finset.sum_smul]
    rw [hproj_expand] at hproj_zero
    have hx₀_ne : x₀.1 ≠ 0 := by
      intro h0
      simp [h0] at hx₀_norm
    have hscalar_zero :
        ∑ F ∈ 𝓕', (r F : ℂ) * (a F * inner ℂ x₀.1 (affineLift (q F))) = 0 :=
      (smul_eq_zero.mp hproj_zero).resolve_right hx₀_ne
    have hre_zero :
        ∑ F ∈ 𝓕', r F * (a F * inner ℂ x₀.1 (affineLift (q F))).re = 0 := by
      have hre := congrArg Complex.re hscalar_zero
      simpa [Complex.re_sum, Complex.mul_re] using hre
    have hterm_pos : ∀ F ∈ 𝓕', 0 < (a F * inner ℂ x₀.1 (affineLift (q F))).re := by
      intro F hF
      have hpF_ne : p F x₀ ≠ 0 := (Finset.mem_filter.mp hF).2
      have hqF_lift : affineLift (q F) ∈ affineLift '' F.1 :=
        Set.mem_image_of_mem affineLift (hq_mem F hF)
      exact re_conj_lineProjScalar_mul_inner_pos (hK_ne F) (hK_comp F) (hK_conv F)
        hqF_lift hpF_ne
    obtain ⟨F₁, hF₁_mem, hF₁_ne⟩ := hr_ne
    have hrF₁_ne : r F₁ ≠ 0 := by
      intro hr0
      exact hF₁_ne (by simp [hr0])
    have hrF₁_pos : 0 < r F₁ := (hr_nonneg F₁ hF₁_mem).lt_of_ne' hrF₁_ne
    have hsum_pos :
        0 < ∑ F ∈ 𝓕', r F * (a F * inner ℂ x₀.1 (affineLift (q F))).re :=
      Finset.sum_pos'
        (fun F hF ↦ mul_nonneg (hr_nonneg F hF) (hterm_pos F hF).le)
        ⟨F₁, hF₁_mem, mul_pos hrF₁_pos (hterm_pos F₁ hF₁_mem)⟩
    exact hsum_pos.ne' hre_zero
  let T := AffineSubspace.hyperplaneOfInner u (-star (x₀.1 (Fin.last d)))
  rw [AffineSubspace.hasTransversal_iff]
  refine ⟨T, AffineSubspace.isTransversal_iff_of_finite.mpr
    ⟨AffineSubspace.hyperplaneOfInner_nonempty u _,
     AffineSubspace.finrank_direction_hyperplaneOfInner hu_ne _, ?_⟩⟩
  intro A hA
  let F : ↥𝓕 := ⟨A, hA⟩
  have hp0 : p F x₀ = 0 := hp_all_zero F
  rw [Convex.lineProjScalar_eq_zero_iff] at hp0
  obtain ⟨z, ⟨y, hyA, rfl⟩, hinner0⟩ := hp0
  rw [inner_affineLift] at hinner0
  have hyT : y ∈ T := by
    rw [AffineSubspace.mem_hyperplaneOfInner_iff hu_ne]
    exact eq_neg_of_add_eq_zero_left hinner0
  exact ⟨y, hyT, hyA⟩

/-- **The Complex Goodman-Pollack-Wenger Theorem**: for `1 ≤ d`, a finite family `𝓕` of nonempty,
compact, `ℝ`-convex subsets of `ℂ^d` admits a complex `(d - 1)`-transversal if and only if `𝓕` is
dependency-consistent with some subset `P ⊆ ℂ^(d - 1)`. -/
theorem complex_goodman_pollack_wenger {d : ℕ} (hd : 1 ≤ d)
    {𝓕 : Finset (Set (EuclideanSpace ℂ (Fin d)))}
    (h𝓕_ne : ∀ F ∈ 𝓕, F.Nonempty)
    (h𝓕_conv : ∀ F ∈ 𝓕, Convex ℝ F)
    (h𝓕_comp : ∀ F ∈ 𝓕, IsCompact F) :
    AffineSubspace.HasTransversal ℂ (d - 1)
      (𝓕 : Set (Set (EuclideanSpace ℂ (Fin d)))) ↔
      ∃ P : Set (EuclideanSpace ℂ (Fin (d - 1))), IsDependencyConsistent 𝓕 P :=
  ⟨hasTransversal_imp_exists_isDependencyConsistent,
   exists_isDependencyConsistent_imp_hasTransversal hd h𝓕_ne h𝓕_conv h𝓕_comp⟩

/-- **Bounded-Cardinality Complex Goodman-Pollack-Wenger Theorem**: for `1 ≤ d`, a finite family
`𝓕` of nonempty, compact, `ℝ`-convex subsets of `ℂ^d` admits a complex `(d - 1)`-transversal if
and only if `𝓕` is `(2 * d + 1)`-bounded dependency-consistent with some subset
`P ⊆ ℂ^(d - 1)`. -/
theorem complex_goodman_pollack_wenger_bounded {d : ℕ} (hd : 1 ≤ d)
    {𝓕 : Finset (Set (EuclideanSpace ℂ (Fin d)))}
    (h𝓕_ne : ∀ F ∈ 𝓕, F.Nonempty)
    (h𝓕_conv : ∀ F ∈ 𝓕, Convex ℝ F)
    (h𝓕_comp : ∀ F ∈ 𝓕, IsCompact F) :
    AffineSubspace.HasTransversal ℂ (d - 1)
      (𝓕 : Set (Set (EuclideanSpace ℂ (Fin d)))) ↔
      ∃ P : Set (EuclideanSpace ℂ (Fin (d - 1))),
        IsBoundedDependencyConsistent (2 * d + 1) 𝓕 P := by
  have hbound : 2 * (d - 1) + 3 = 2 * d + 1 := by omega
  rw [complex_goodman_pollack_wenger hd h𝓕_ne h𝓕_conv h𝓕_comp]
  refine exists_congr fun P ↦ ?_
  rw [isDependencyConsistent_iff_card_le_two_mul_add_three h𝓕_ne, hbound]

end Papers.arxiv_2303_16467

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasis Kratsios, Ruiyang Hong, Haitz
   Sáez de Ocáriz Borde, "Capacity Bounds for Hyperbolic Neural Network Representations of
   Latent Tree Structures", arXiv:2308.09250 (v1), https://arxiv.org/abs/2308.09250. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_09250.HyperbolicSpace
public import Papers.arxiv_2308_09250.LatentTree
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Constructive Asymptotically Isometric Tree Embeddings into Hyperbolic Spaces

This module formalizes the constructive proof of Lemma 5.2 (`lem:ConstructionEmbeddingAtInfinity`)
from Kratsios, Hong, and Sáez de Ocáriz Borde (`arXiv:2308.09250v1`) in Lean with standard
axioms: any finite weighted latent tree `(V, d_T)` of maximum degree at least `2` admits a family
of embeddings `fStar : ℝ → ℝ^n → ℍ^d` (`d ≥ 2`) and negative curvatures `κ(λ) → -∞` as `λ → 1⁺`
achieving `(1 / λ) * d_T(u, v) < d_{κ(λ)}(fStar λ u, fStar λ v) < λ * d_T(u, v)` for all
distinct vertices `u ≠ v`.

## Main declarations

- `Papers.arxiv_2308_09250.embed2ToEuclid`,
  `Papers.arxiv_2308_09250.embed2ToHyperboloid`,
  `Papers.arxiv_2308_09250.isometry_embed2ToHyperboloid`:
  canonical isometric embedding of `Hyperboloid 2` into `Hyperboloid d` for `2 ≤ d`.
- `Papers.arxiv_2308_09250.polar2`, `Papers.arxiv_2308_09250.rot2`,
  `Papers.arxiv_2308_09250.boost2`, `Papers.arxiv_2308_09250.isometry_rot2`,
  `Papers.arxiv_2308_09250.isometry_boost2`, `Papers.arxiv_2308_09250.rot2_polar2`,
  `Papers.arxiv_2308_09250.polar2_zero`, `Papers.arxiv_2308_09250.dist_originPoint_polar2`:
  polar coordinates, spatial rotations, and Lorentz boosts on `Hyperboloid 2`.
- `Papers.arxiv_2308_09250.cosh_dist_polar2`, `Papers.arxiv_2308_09250.dist_polar2_le`,
  `Papers.arxiv_2308_09250.le_dist_polar2`:
  hyperbolic law of cosines and upper/lower distance bounds on `Hyperboloid 2`.
- `Papers.arxiv_2308_09250.children`, `Papers.arxiv_2308_09250.childAngle`,
  `Papers.arxiv_2308_09250.walkFrame`, `Papers.arxiv_2308_09250.treeEmbed2`:
  rooted tree frame transport and constructive embedding into `Hyperboloid 2`.
- `Papers.arxiv_2308_09250.walkFrame_polar2_bounds`,
  `Papers.arxiv_2308_09250.walkFrame_cons_polar2_bounds`,
  `Papers.arxiv_2308_09250.treeEmbedErrorConst`,
  `Papers.arxiv_2308_09250.treeEmbed2_dist_error_le`:
  subtree angular contraction (`≤ 1 / (12 * N)`) and `τ`-independent additive distance error
  bound for sufficiently large `τ`.
- `Papers.arxiv_2308_09250.construction_embedding_at_infinity_family`,
  `Papers.arxiv_2308_09250.construction_embedding_at_infinity`:
  curvature-rescaled `(1 / λ, λ)`-bi-Lipschitz embeddings with `κ(λ) → -∞` as `λ → 1⁺`.

## Source correspondence

Read against `main.tex` (`arXiv:2308.09250v1`):
- Section 5.2, Step 2 (`\label{lem:ConstructionEmbeddingAtInfinity}`, Display `(12)`):
  `construction_embedding_at_infinity_family`, `construction_embedding_at_infinity`.
- Section 5.3: constructive proof via
  `Hyperboloid 2 → Hyperboloid d` isometry, hyperbolic polar coordinates, Lorentz
  boosts/rotations, angular sector separation, and curvature rescaling `κ(λ) = -τ(λ)^2`.

## Formalization Notes

- In Equation `(17)`, `main.tex` writes the
  strict chain `(1 / λ) d_T(u, v) < d_κ(f*(u), f*(v)) < λ d_T(u, v)` "for each u, v ∈ V". On the
  diagonal `u = v`, both `d_T(u, u)` and `d_κ(f*(u), f*(u))` vanish so strict inequality `0 < 0`
  cannot hold; `construction_embedding_at_infinity_family` and
  `construction_embedding_at_infinity` state strict inequality for all `u ≠ v` and non-strict
  inequality for all `u, v ∈ V`.
-/

@[expose] public section

open scoped InnerProductSpace

namespace Papers.arxiv_2308_09250

/-! ### Isometric embedding `Hyperboloid 2 → Hyperboloid d` for `2 ≤ d` -/

section IsometricEmbedding2ToD

/-- Canonical isometric linear inclusion `ℝ^2 → ℝ^d` for `2 ≤ d` padding extra coordinates with `0`.
-/
def embed2ToEuclid {d : ℕ} (v : EuclideanVec 2) : EuclideanVec d :=
  WithLp.toLp 2 fun i : Fin d => if h : i.val < 2 then v ⟨i.val, h⟩ else 0

/-- Definitional unfolding of `embed2ToEuclid`. -/
lemma embed2ToEuclid_def {d : ℕ} (v : EuclideanVec 2) :
    embed2ToEuclid v =
      WithLp.toLp 2 fun i : Fin d => if h : i.val < 2 then v ⟨i.val, h⟩ else 0 :=
  rfl

@[simp, grind =]
theorem embed2ToEuclid_apply {d : ℕ} (v : EuclideanVec 2) (i : Fin d) :
    embed2ToEuclid v i = if h : i.val < 2 then v ⟨i.val, h⟩ else 0 :=
  rfl

@[simp, grind =]
theorem embed2ToEuclid_zero (d : ℕ) :
    (embed2ToEuclid 0 : EuclideanVec d) = 0 := by
  ext i
  simp [embed2ToEuclid_apply]

/-- `embed2ToEuclid` preserves the Euclidean inner product when `2 ≤ d`. -/
theorem inner_embed2ToEuclid {d : ℕ} (hd : 2 ≤ d) (u v : EuclideanVec 2) :
    ⟪(embed2ToEuclid u : EuclideanVec d), embed2ToEuclid v⟫_ℝ = ⟪u, v⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  let ι : Fin 2 ↪ Fin d :=
    ⟨fun j => ⟨j.val, by omega⟩, fun a b h => Fin.ext (Fin.mk.inj h)⟩
  have hsub : (Finset.univ.map ι : Finset (Fin d)) ⊆ Finset.univ := Finset.subset_univ _
  have hzero : ∀ i ∈ (Finset.univ : Finset (Fin d)), i ∉ Finset.univ.map ι →
      ⟪(embed2ToEuclid u : EuclideanVec d) i, (embed2ToEuclid v : EuclideanVec d) i⟫_ℝ = 0 := by
    intro i _ hi
    have hge : ¬ (i.val < 2) := fun hlt =>
      hi (Finset.mem_map.mpr ⟨⟨i.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simp [embed2ToEuclid_apply, hge]
  rw [← Finset.sum_subset hsub hzero, Finset.sum_map]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : (ι j).val < 2 := j.isLt
  have heta : (⟨(ι j).val, hj⟩ : Fin 2) = j := Fin.ext rfl
  simp [ι, embed2ToEuclid_apply, hj, heta]

@[simp, grind =]
theorem norm_embed2ToEuclid {d : ℕ} (hd : 2 ≤ d) (v : EuclideanVec 2) :
    ‖(embed2ToEuclid v : EuclideanVec d)‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, inner_embed2ToEuclid hd]

/-- Canonical isometric embedding `Hyperboloid 2 → Hyperboloid d` for `2 ≤ d`. -/
noncomputable def embed2ToHyperboloid {d : ℕ} (hd : 2 ≤ d) (x : Hyperboloid 2) :
    Hyperboloid d :=
  PaperLib.Geometry.Hyperbolic.HyperboloidSpace.ofHyperboloid
    ⟨((x.toHyperboloid : ℝ × EuclideanVec 2).1,
        embed2ToEuclid (x.toHyperboloid : ℝ × EuclideanVec 2).2), by
      rw [TauCeti.mem_hyperboloid, TauCeti.minkowskiNormSq_def, norm_embed2ToEuclid hd]
      have hx := TauCeti.mem_hyperboloid.mp x.toHyperboloid.2
      rw [TauCeti.minkowskiNormSq_def] at hx
      exact hx⟩

@[simp, grind =]
theorem val_embed2ToHyperboloid {d : ℕ} (hd : 2 ≤ d) (x : Hyperboloid 2) :
    ((embed2ToHyperboloid hd x).toHyperboloid : ℝ × EuclideanVec d) =
      ((x.toHyperboloid : ℝ × EuclideanVec 2).1,
        embed2ToEuclid (x.toHyperboloid : ℝ × EuclideanVec 2).2) :=
  rfl

@[simp, grind =]
theorem embed2ToHyperboloid_originPoint {d : ℕ} (hd : 2 ≤ d) :
    embed2ToHyperboloid hd (originPoint 2) = originPoint d := by
  apply PaperLib.Geometry.Hyperbolic.HyperboloidSpace.ext
  simp [val_originPoint]

/-- `embed2ToHyperboloid hd` preserves the ambient Lorentz pairing. -/
theorem lorentzForm_embed2ToHyperboloid {d : ℕ} (hd : 2 ≤ d) (x y : Hyperboloid 2) :
    TauCeti.lorentzForm ((embed2ToHyperboloid hd x).toHyperboloid : ℝ × EuclideanVec d)
        (embed2ToHyperboloid hd y).toHyperboloid =
      TauCeti.lorentzForm (x.toHyperboloid : ℝ × EuclideanVec 2) y.toHyperboloid := by
  simp only [TauCeti.lorentzForm_apply, val_embed2ToHyperboloid, inner_embed2ToEuclid hd]

@[simp, grind =]
theorem dist_embed2ToHyperboloid {d : ℕ} (hd : 2 ≤ d) (x y : Hyperboloid 2) :
    dist (embed2ToHyperboloid hd x) (embed2ToHyperboloid hd y) = dist x y := by
  have hcosh :
      Real.cosh (dist (embed2ToHyperboloid hd x) (embed2ToHyperboloid hd y)) =
        Real.cosh (dist x y) := by
    rw [PaperLib.Geometry.Hyperbolic.HyperboloidSpace.cosh_dist,
      PaperLib.Geometry.Hyperbolic.HyperboloidSpace.cosh_dist,
      lorentzForm_embed2ToHyperboloid]
  have habs := Real.cosh_le_cosh.mp hcosh.le
  have habs' := Real.cosh_le_cosh.mp hcosh.symm.le
  rw [abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg] at habs habs'
  exact le_antisymm habs habs'

/-- `embed2ToHyperboloid hd` is an isometric embedding from `Hyperboloid 2` into `Hyperboloid d`.
-/
theorem isometry_embed2ToHyperboloid {d : ℕ} (hd : 2 ≤ d) :
    Isometry (embed2ToHyperboloid hd) :=
  Isometry.of_dist_eq (dist_embed2ToHyperboloid hd)

@[simp, grind =]
theorem hyperbolicDist_embed2ToHyperboloid (κ : ℝ) {d : ℕ} (hd : 2 ≤ d) (x y : Hyperboloid 2) :
    hyperbolicDist κ (embed2ToHyperboloid hd x) (embed2ToHyperboloid hd y) =
      hyperbolicDist κ x y := by
  rw [hyperbolicDist_def, hyperbolicDist_def, dist_embed2ToHyperboloid]

end IsometricEmbedding2ToD

/-! ### Polar coordinates, spatial rotations, and Lorentz boosts on `Hyperboloid 2` -/

section Hyperboloid2Motions

private lemma norm_sq_euclid2 (v : EuclideanVec 2) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private lemma inner_euclid2 (u v : EuclideanVec 2) : ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

/-- Hyperbolic polar coordinates `(cosh r, (sinh r cos θ, sinh r sin θ))` on `Hyperboloid 2`. -/
noncomputable def polar2 (r θ : ℝ) : Hyperboloid 2 :=
  PaperLib.Geometry.Hyperbolic.HyperboloidSpace.ofHyperboloid
    ⟨(Real.cosh r, WithLp.toLp 2 ![Real.sinh r * Real.cos θ, Real.sinh r * Real.sin θ]), by
      rw [TauCeti.mem_hyperboloid, TauCeti.minkowskiNormSq_def,
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      refine ⟨Real.cosh_pos r, ?_⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have htrig := Real.cos_sq_add_sin_sq θ
      have hhyp := Real.cosh_sq_sub_sinh_sq r
      calc
        Real.cosh r ^ 2 - ((Real.sinh r * Real.cos θ) ^ 2 + (Real.sinh r * Real.sin θ) ^ 2)
          = Real.cosh r ^ 2 - Real.sinh r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
        _ = 1 := by rw [htrig]; linarith⟩

@[simp, grind =]
theorem val_polar2 (r θ : ℝ) :
    ((polar2 r θ).toHyperboloid : ℝ × EuclideanVec 2) =
      (Real.cosh r, WithLp.toLp 2 ![Real.sinh r * Real.cos θ, Real.sinh r * Real.sin θ]) :=
  rfl

@[simp, grind =]
theorem fst_polar2 (r θ : ℝ) :
    ((polar2 r θ).toHyperboloid : ℝ × EuclideanVec 2).1 = Real.cosh r :=
  rfl

@[simp, grind =]
theorem snd_polar2 (r θ : ℝ) :
    ((polar2 r θ).toHyperboloid : ℝ × EuclideanVec 2).2 =
      WithLp.toLp 2 ![Real.sinh r * Real.cos θ, Real.sinh r * Real.sin θ] :=
  rfl

@[simp, grind =]
theorem polar2_zero (θ : ℝ) : polar2 0 θ = originPoint 2 := by
  apply PaperLib.Geometry.Hyperbolic.HyperboloidSpace.ext
  rw [val_polar2, val_originPoint, Real.cosh_zero, Real.sinh_zero]
  apply Prod.ext
  · rfl
  · ext i
    fin_cases i <;> simp

@[simp, grind =]
theorem dist_originPoint_polar2 (r θ : ℝ) :
    dist (originPoint 2) (polar2 r θ) = |r| := by
  rw [originPoint_def, PaperLib.Geometry.Hyperbolic.HyperboloidSpace.dist_origin_left, fst_polar2,
    ← Real.cosh_abs, Real.arcosh_cosh (abs_nonneg r)]

/-- Hyperbolic distance from `originPoint 2` to `polar2 r θ` when `0 ≤ r`. -/
theorem dist_originPoint_polar2_of_nonneg {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    dist (originPoint 2) (polar2 r θ) = r := by
  rw [dist_originPoint_polar2, abs_of_nonneg hr]

/-- Ambient continuous linear map inducing spatial rotation `rot2 θ` on `Hyperboloid 2`. -/
noncomputable def rot2CLM (θ : ℝ) : (ℝ × EuclideanVec 2) →L[ℝ] ℝ × EuclideanVec 2 :=
  let M : (ℝ × EuclideanVec 2) →ₗ[ℝ] ℝ × EuclideanVec 2 :=
    { toFun := fun u =>
        (u.1, WithLp.toLp 2 ![Real.cos θ * u.2 0 - Real.sin θ * u.2 1,
          Real.sin θ * u.2 0 + Real.cos θ * u.2 1])
      map_add' := fun u v => by
        apply Prod.ext
        · rfl
        · ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c u => by
        apply Prod.ext
        · rfl
        · ext i; fin_cases i <;> simp <;> ring }
  { toLinearMap := M
    cont := LinearMap.continuous_of_finiteDimensional M }

@[simp, grind =]
theorem rot2CLM_apply (θ : ℝ) (u : ℝ × EuclideanVec 2) :
    rot2CLM θ u =
      (u.1, WithLp.toLp 2 ![Real.cos θ * u.2 0 - Real.sin θ * u.2 1,
        Real.sin θ * u.2 0 + Real.cos θ * u.2 1]) :=
  rfl

/-- `rot2CLM θ` preserves the Minkowski quadratic form. -/
lemma rot2CLM_minkowskiNormSq (θ : ℝ) (u : ℝ × EuclideanVec 2) :
    TauCeti.minkowskiNormSq (rot2CLM θ u) = TauCeti.minkowskiNormSq u := by
  rw [TauCeti.minkowskiNormSq_def, TauCeti.minkowskiNormSq_def, norm_sq_euclid2, norm_sq_euclid2]
  simp only [rot2CLM_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have htrig := Real.cos_sq_add_sin_sq θ
  calc
    u.1 ^ 2 -
        ((Real.cos θ * u.2 0 - Real.sin θ * u.2 1) ^ 2 +
          (Real.sin θ * u.2 0 + Real.cos θ * u.2 1) ^ 2)
      = u.1 ^ 2 - (Real.cos θ ^ 2 + Real.sin θ ^ 2) * (u.2 0 ^ 2 + u.2 1 ^ 2) := by ring
    _ = u.1 ^ 2 - (u.2 0 ^ 2 + u.2 1 ^ 2) := by rw [htrig]; ring

/-- `rot2CLM θ` maps the open future cone into itself. -/
lemma rot2CLM_futureCone (θ : ℝ) :
    Set.MapsTo (rot2CLM θ)
      (TauCeti.futureCone (EuclideanVec 2)) (TauCeti.futureCone (EuclideanVec 2)) := by
  intro u hu
  rw [TauCeti.mem_futureCone] at hu ⊢
  have hmink := rot2CLM_minkowskiNormSq θ u
  rw [TauCeti.minkowskiNormSq_def, TauCeti.minkowskiNormSq_def] at hmink
  have h1 : (rot2CLM θ u).1 ^ 2 = u.1 ^ 2 := rfl
  have hsq : ‖(rot2CLM θ u).2‖ ^ 2 = ‖u.2‖ ^ 2 := by linarith
  have hnorm : ‖(rot2CLM θ u).2‖ = ‖u.2‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  rwa [hnorm]

/-- Spatial rotation `rot2 θ` by angle `θ` around `originPoint 2` on `Hyperboloid 2`. -/
noncomputable def rot2 (θ : ℝ) : Hyperboloid 2 → Hyperboloid 2 :=
  PaperLib.Geometry.Hyperbolic.HyperboloidSpace.lorentzIsometry
    (rot2CLM_minkowskiNormSq θ) (rot2CLM_futureCone θ)

/-- Definitional unfolding of `rot2`. -/
lemma rot2_def (θ : ℝ) :
    rot2 θ =
      PaperLib.Geometry.Hyperbolic.HyperboloidSpace.lorentzIsometry
        (rot2CLM_minkowskiNormSq θ) (rot2CLM_futureCone θ) :=
  rfl

@[simp, grind =]
theorem val_rot2 (θ : ℝ) (x : Hyperboloid 2) :
    ((rot2 θ x).toHyperboloid : ℝ × EuclideanVec 2) =
      ((x.toHyperboloid : ℝ × EuclideanVec 2).1,
        WithLp.toLp 2 ![
          Real.cos θ * (x.toHyperboloid : ℝ × EuclideanVec 2).2 0 -
            Real.sin θ * (x.toHyperboloid : ℝ × EuclideanVec 2).2 1,
          Real.sin θ * (x.toHyperboloid : ℝ × EuclideanVec 2).2 0 +
            Real.cos θ * (x.toHyperboloid : ℝ × EuclideanVec 2).2 1]) := by
  rw [rot2_def, PaperLib.Geometry.Hyperbolic.HyperboloidSpace.val_lorentzIsometry]
  rfl

/-- Spatial rotation `rot2 θ` is an isometry of `Hyperboloid 2`. -/
theorem isometry_rot2 (θ : ℝ) : Isometry (rot2 θ) := by
  rw [rot2_def]
  exact PaperLib.Geometry.Hyperbolic.HyperboloidSpace.isometry_lorentzIsometry _ _

@[simp, grind =]
theorem dist_rot2 (θ : ℝ) (x y : Hyperboloid 2) :
    dist (rot2 θ x) (rot2 θ y) = dist x y :=
  (isometry_rot2 θ).dist_eq x y

@[simp, grind =]
theorem rot2_originPoint (θ : ℝ) : rot2 θ (originPoint 2) = originPoint 2 := by
  apply PaperLib.Geometry.Hyperbolic.HyperboloidSpace.ext
  rw [val_rot2, val_originPoint]
  apply Prod.ext
  · rfl
  · ext i; fin_cases i <;> simp

@[simp, grind =]
theorem rot2_polar2 (θ r φ : ℝ) : rot2 θ (polar2 r φ) = polar2 r (θ + φ) := by
  apply PaperLib.Geometry.Hyperbolic.HyperboloidSpace.ext
  rw [val_rot2, val_polar2, val_polar2]
  apply Prod.ext
  · rfl
  · ext i
    fin_cases i
    · simp [Real.cos_add]; ring
    · simp [Real.sin_add]; ring

/-- Ambient continuous linear map inducing the Lorentz boost `boost2 s`. -/
noncomputable def boost2CLM (s : ℝ) : (ℝ × EuclideanVec 2) →L[ℝ] ℝ × EuclideanVec 2 :=
  let M : (ℝ × EuclideanVec 2) →ₗ[ℝ] ℝ × EuclideanVec 2 :=
    { toFun := fun u =>
        (Real.cosh s * u.1 + Real.sinh s * u.2 0,
          WithLp.toLp 2 ![Real.sinh s * u.1 + Real.cosh s * u.2 0, u.2 1])
      map_add' := fun u v => by
        apply Prod.ext
        · simp; ring
        · ext i
          fin_cases i
          · simp; ring
          · simp
      map_smul' := fun c u => by
        apply Prod.ext
        · simp; ring
        · ext i
          fin_cases i
          · simp; ring
          · simp }
  { toLinearMap := M
    cont := LinearMap.continuous_of_finiteDimensional M }

@[simp, grind =]
theorem boost2CLM_apply (s : ℝ) (u : ℝ × EuclideanVec 2) :
    boost2CLM s u =
      (Real.cosh s * u.1 + Real.sinh s * u.2 0,
        WithLp.toLp 2 ![Real.sinh s * u.1 + Real.cosh s * u.2 0, u.2 1]) :=
  rfl

/-- `boost2CLM s` preserves the Minkowski quadratic form. -/
lemma boost2CLM_minkowskiNormSq (s : ℝ) (u : ℝ × EuclideanVec 2) :
    TauCeti.minkowskiNormSq (boost2CLM s u) = TauCeti.minkowskiNormSq u := by
  rw [TauCeti.minkowskiNormSq_def, TauCeti.minkowskiNormSq_def, norm_sq_euclid2, norm_sq_euclid2]
  simp only [boost2CLM_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hhyp := Real.cosh_sq_sub_sinh_sq s
  calc
    (Real.cosh s * u.1 + Real.sinh s * u.2 0) ^ 2 -
        ((Real.sinh s * u.1 + Real.cosh s * u.2 0) ^ 2 + u.2 1 ^ 2)
      = (Real.cosh s ^ 2 - Real.sinh s ^ 2) * (u.1 ^ 2 - u.2 0 ^ 2) - u.2 1 ^ 2 := by ring
    _ = u.1 ^ 2 - (u.2 0 ^ 2 + u.2 1 ^ 2) := by rw [hhyp]; ring

/-- `boost2CLM s` maps the open future cone into itself. -/
lemma boost2CLM_futureCone (s : ℝ) :
    Set.MapsTo (boost2CLM s)
      (TauCeti.futureCone (EuclideanVec 2)) (TauCeti.futureCone (EuclideanVec 2)) := by
  intro u hu
  rw [TauCeti.mem_futureCone] at hu ⊢
  have hu_sq : u.2 0 ^ 2 + u.2 1 ^ 2 < u.1 ^ 2 := by
    rw [← norm_sq_euclid2]
    exact pow_lt_pow_left₀ hu (norm_nonneg _) two_ne_zero
  have hu1_pos : 0 < u.1 := (norm_nonneg _).trans_lt hu
  have hu0_abs : |u.2 0| < u.1 := by
    rw [← abs_of_pos hu1_pos]
    exact sq_lt_sq.mp (by linarith [sq_nonneg (u.2 1)])
  have hsinh_abs : |Real.sinh s| < Real.cosh s := by
    rw [← abs_of_pos (Real.cosh_pos s)]
    exact sq_lt_sq.mp (by linarith [Real.cosh_sq_sub_sinh_sq s])
  have htime : 0 < (boost2CLM s u).1 := by
    change 0 < Real.cosh s * u.1 + Real.sinh s * u.2 0
    have h1 : |Real.sinh s * u.2 0| ≤ Real.cosh s * |u.2 0| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right hsinh_abs.le (abs_nonneg _)
    have h2 : Real.cosh s * |u.2 0| < Real.cosh s * u.1 :=
      mul_lt_mul_of_pos_left hu0_abs (Real.cosh_pos s)
    linarith [neg_abs_le (Real.sinh s * u.2 0)]
  have hmink := boost2CLM_minkowskiNormSq s u
  rw [TauCeti.minkowskiNormSq_def, TauCeti.minkowskiNormSq_def] at hmink
  have hpos : 0 < u.1 ^ 2 - ‖u.2‖ ^ 2 := by rw [norm_sq_euclid2]; linarith
  have hsq_lt : ‖(boost2CLM s u).2‖ ^ 2 < (boost2CLM s u).1 ^ 2 := by linarith
  have hlt_abs : |‖(boost2CLM s u).2‖| < |(boost2CLM s u).1| := sq_lt_sq.mp hsq_lt
  rwa [abs_of_nonneg (norm_nonneg _), abs_of_pos htime] at hlt_abs

/-- Lorentz boost `boost2 s` along the first spatial axis by rapidity `s` on `Hyperboloid 2`. -/
noncomputable def boost2 (s : ℝ) : Hyperboloid 2 → Hyperboloid 2 :=
  PaperLib.Geometry.Hyperbolic.HyperboloidSpace.lorentzIsometry
    (boost2CLM_minkowskiNormSq s) (boost2CLM_futureCone s)

/-- Definitional unfolding of `boost2`. -/
lemma boost2_def (s : ℝ) :
    boost2 s =
      PaperLib.Geometry.Hyperbolic.HyperboloidSpace.lorentzIsometry
        (boost2CLM_minkowskiNormSq s) (boost2CLM_futureCone s) :=
  rfl

@[simp, grind =]
theorem val_boost2 (s : ℝ) (x : Hyperboloid 2) :
    ((boost2 s x).toHyperboloid : ℝ × EuclideanVec 2) =
      (Real.cosh s * (x.toHyperboloid : ℝ × EuclideanVec 2).1 +
          Real.sinh s * (x.toHyperboloid : ℝ × EuclideanVec 2).2 0,
        WithLp.toLp 2 ![
          Real.sinh s * (x.toHyperboloid : ℝ × EuclideanVec 2).1 +
            Real.cosh s * (x.toHyperboloid : ℝ × EuclideanVec 2).2 0,
          (x.toHyperboloid : ℝ × EuclideanVec 2).2 1]) := by
  rw [boost2_def, PaperLib.Geometry.Hyperbolic.HyperboloidSpace.val_lorentzIsometry]
  rfl

/-- Lorentz boost `boost2 s` is an isometry of `Hyperboloid 2`. -/
theorem isometry_boost2 (s : ℝ) : Isometry (boost2 s) := by
  rw [boost2_def]
  exact PaperLib.Geometry.Hyperbolic.HyperboloidSpace.isometry_lorentzIsometry _ _

@[simp, grind =]
theorem dist_boost2 (s : ℝ) (x y : Hyperboloid 2) :
    dist (boost2 s x) (boost2 s y) = dist x y :=
  (isometry_boost2 s).dist_eq x y

@[simp, grind =]
theorem boost2_originPoint (s : ℝ) : boost2 s (originPoint 2) = polar2 s 0 := by
  apply PaperLib.Geometry.Hyperbolic.HyperboloidSpace.ext
  rw [val_boost2, val_originPoint, val_polar2, Real.cos_zero, Real.sin_zero]
  apply Prod.ext
  · simp
  · ext i; fin_cases i <;> simp

end Hyperboloid2Motions

/-! ### Hyperbolic law of cosines and distance bounds on `Hyperboloid 2` -/

section HyperbolicLawOfCosines

/-- Hyperbolic law of cosines on `Hyperboloid 2`:
`cosh(dist(polar2 r₁ θ₁, polar2 r₂ θ₂)) = cosh r₁ cosh r₂ - sinh r₁ sinh r₂ cos(θ₁ - θ₂)`. -/
theorem cosh_dist_polar2 (r₁ θ₁ r₂ θ₂ : ℝ) :
    Real.cosh (dist (polar2 r₁ θ₁) (polar2 r₂ θ₂)) =
      Real.cosh r₁ * Real.cosh r₂ - Real.sinh r₁ * Real.sinh r₂ * Real.cos (θ₁ - θ₂) := by
  rw [PaperLib.Geometry.Hyperbolic.HyperboloidSpace.cosh_dist, TauCeti.lorentzForm_apply,
    val_polar2, val_polar2, inner_euclid2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [Real.cos_sub]
  ring

/-- Triangle-inequality upper bound `dist (polar2 r₁ θ₁) (polar2 r₂ θ₂) ≤ |r₁| + |r₂|`. -/
theorem dist_polar2_le_abs (r₁ r₂ θ₁ θ₂ : ℝ) :
    dist (polar2 r₁ θ₁) (polar2 r₂ θ₂) ≤ |r₁| + |r₂| := by
  calc
    dist (polar2 r₁ θ₁) (polar2 r₂ θ₂)
      ≤ dist (polar2 r₁ θ₁) (originPoint 2) + dist (originPoint 2) (polar2 r₂ θ₂) :=
        dist_triangle _ _ _
    _ = |r₁| + |r₂| := by
        rw [dist_comm (polar2 r₁ θ₁) (originPoint 2), dist_originPoint_polar2,
          dist_originPoint_polar2]

/-- Hyperbolic law-of-cosines upper bound `dist (polar2 r₁ θ₁) (polar2 r₂ θ₂) ≤ r₁ + r₂` for
nonnegative radii `0 ≤ r₁` and `0 ≤ r₂`. -/
theorem dist_polar2_le {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (θ₁ θ₂ : ℝ) :
    dist (polar2 r₁ θ₁) (polar2 r₂ θ₂) ≤ r₁ + r₂ := by
  simpa [abs_of_nonneg hr₁, abs_of_nonneg hr₂] using dist_polar2_le_abs r₁ r₂ θ₁ θ₂

private lemma cosh_sub_add_two_mul_sinh_eq (r₁ r₂ α : ℝ) :
    Real.cosh (r₁ - r₂) + 2 * α * Real.sinh r₁ * Real.sinh r₂ =
      (α * Real.exp (r₁ + r₂) + (1 - α) * (Real.exp (r₁ - r₂) + Real.exp (-(r₁ - r₂))) +
        α * Real.exp (-(r₁ + r₂))) / 2 := by
  rw [Real.cosh_eq, Real.sinh_eq, Real.sinh_eq]
  simp only [sub_eq_add_neg, neg_add, neg_neg, Real.exp_add]
  ring

private lemma le_dist_polar2_of_nonneg {r₁ r₂ θ₁ θ₂ α : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hα : 0 < α) (hcos : α ≤ (1 - Real.cos (θ₁ - θ₂)) / 2) :
    r₁ + r₂ - Real.log (2 / α) ≤ dist (polar2 r₁ θ₁) (polar2 r₂ θ₂) := by
  by_cases hB : r₁ + r₂ - Real.log (2 / α) ≤ 0
  · exact hB.trans dist_nonneg
  · push Not at hB
    set B : ℝ := r₁ + r₂ - Real.log (2 / α)
    have hα_le_one : α ≤ 1 := by linarith [Real.neg_one_le_cos (θ₁ - θ₂)]
    have hsinh_prod : 0 ≤ Real.sinh r₁ * Real.sinh r₂ :=
      mul_nonneg (Real.sinh_nonneg_iff.mpr hr₁) (Real.sinh_nonneg_iff.mpr hr₂)
    have hcos_le : Real.cos (θ₁ - θ₂) ≤ 1 - 2 * α := by linarith
    have hcosh_d :
        Real.cosh (r₁ - r₂) + 2 * α * Real.sinh r₁ * Real.sinh r₂ ≤
          Real.cosh (dist (polar2 r₁ θ₁) (polar2 r₂ θ₂)) := by
      rw [cosh_dist_polar2, Real.cosh_sub]
      nlinarith
    have hexp_B : Real.exp B = (α / 2) * Real.exp (r₁ + r₂) := by
      rw [Real.exp_sub, Real.exp_log (div_pos two_pos hα), div_div_eq_mul_div]
      ring
    have hcosh_B : Real.cosh B ≤ Real.exp B := by
      rw [Real.cosh_eq]
      linarith [Real.exp_le_exp.mpr (by linarith : -B ≤ B)]
    have hterm1 : 0 ≤ (1 - α) * (Real.exp (r₁ - r₂) + Real.exp (-(r₁ - r₂))) :=
      mul_nonneg (sub_nonneg.mpr hα_le_one) (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    have hterm2 : 0 ≤ α * Real.exp (-(r₁ + r₂)) := mul_nonneg hα.le (Real.exp_pos _).le
    have hexp_le : Real.exp B ≤ Real.cosh (r₁ - r₂) + 2 * α * Real.sinh r₁ * Real.sinh r₂ := by
      rw [cosh_sub_add_two_mul_sinh_eq, hexp_B]
      linarith
    have habs := Real.cosh_le_cosh.mp (hcosh_B.trans (hexp_le.trans hcosh_d))
    rwa [abs_of_pos hB, abs_of_nonneg dist_nonneg] at habs

/-- Hyperbolic law-of-cosines lower bound: if `0 < α` and `α ≤ (1 - cos(θ₁ - θ₂)) / 2`, then
`r₁ + r₂ - log (2 / α) ≤ dist (polar2 r₁ θ₁) (polar2 r₂ θ₂)`. -/
theorem le_dist_polar2 {r₁ r₂ θ₁ θ₂ α : ℝ} (hα : 0 < α)
    (hcos : α ≤ (1 - Real.cos (θ₁ - θ₂)) / 2) :
    r₁ + r₂ - Real.log (2 / α) ≤ dist (polar2 r₁ θ₁) (polar2 r₂ θ₂) := by
  have hα_le_one : α ≤ 1 := by linarith [Real.neg_one_le_cos (θ₁ - θ₂)]
  have hlog_pos : 0 < Real.log (2 / α) := Real.log_pos ((one_lt_div hα).mpr (by linarith))
  rcases le_total 0 r₁ with hr₁ | hr₁ <;> rcases le_total 0 r₂ with hr₂ | hr₂
  · exact le_dist_polar2_of_nonneg hr₁ hr₂ hα hcos
  · have hrev := abs_dist_sub_le (polar2 r₁ θ₁) (polar2 r₂ θ₂) (originPoint 2)
    rw [dist_comm (polar2 r₁ θ₁) (originPoint 2), dist_comm (polar2 r₂ θ₂) (originPoint 2),
      dist_originPoint_polar2, dist_originPoint_polar2, abs_of_nonneg hr₁,
      abs_of_nonpos hr₂] at hrev
    rw [show r₁ - -r₂ = r₁ + r₂ by ring] at hrev
    linarith [le_abs_self (r₁ + r₂)]
  · have hrev := abs_dist_sub_le (polar2 r₁ θ₁) (polar2 r₂ θ₂) (originPoint 2)
    rw [dist_comm (polar2 r₁ θ₁) (originPoint 2), dist_comm (polar2 r₂ θ₂) (originPoint 2),
      dist_originPoint_polar2, dist_originPoint_polar2, abs_of_nonpos hr₁,
      abs_of_nonneg hr₂] at hrev
    rw [show -r₁ - r₂ = -(r₁ + r₂) by ring, abs_neg] at hrev
    linarith [le_abs_self (r₁ + r₂)]
  · linarith [dist_nonneg (x := polar2 r₁ θ₁) (y := polar2 r₂ θ₂)]

end HyperbolicLawOfCosines

/-! ### Boost-rotation step geometry and angular contraction -/

section BoostRotationStep

private lemma cos_pi_div_three_le_of_abs_le {φ : ℝ} (hφ : |φ| ≤ Real.pi / 3) :
    (1 / 2 : ℝ) ≤ Real.cos φ := by
  rw [← Real.cos_abs, ← Real.cos_pi_div_three]
  exact Real.strictAntiOn_cos.antitoneOn
    ⟨abs_nonneg φ, hφ.trans (by linarith [Real.pi_pos])⟩
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hφ

private lemma sinh_lt_cosh (r : ℝ) : Real.sinh r < Real.cosh r := by
  rw [Real.sinh_eq, Real.cosh_eq]
  linarith [Real.exp_pos (-r)]

private lemma boost2_polar2_coords {s r' φ' : ℝ} (hs : 0 < s) (hr' : 0 ≤ r')
    (hφ' : |φ'| ≤ Real.pi / 3) :
    let t := Real.cosh s * Real.cosh r' + Real.sinh s * Real.sinh r' * Real.cos φ'
    let x₀ := Real.sinh s * Real.cosh r' + Real.cosh s * Real.sinh r' * Real.cos φ'
    let x₁ := Real.sinh r' * Real.sin φ'
    0 < x₀ ∧ Real.cosh s ≤ t ∧
      boost2 s (polar2 r' φ') = polar2 (Real.arcosh t) (Real.arctan (x₁ / x₀)) := by
  intro t x₀ x₁
  have hcos_ge := cos_pi_div_three_le_of_abs_le hφ'
  have hsinh_s : 0 < Real.sinh s := Real.sinh_pos_iff.mpr hs
  have hcosh_s : 0 < Real.cosh s := Real.cosh_pos s
  have hsinh_r' : 0 ≤ Real.sinh r' := Real.sinh_nonneg_iff.mpr hr'
  have hcosh_r' : 1 ≤ Real.cosh r' := Real.one_le_cosh r'
  have hx₀_pos : 0 < x₀ := by
    have h1 : Real.sinh s ≤ Real.sinh s * Real.cosh r' :=
      le_mul_of_one_le_right hsinh_s.le hcosh_r'
    have h2 : 0 ≤ Real.cosh s * Real.sinh r' * Real.cos φ' :=
      mul_nonneg (mul_nonneg hcosh_s.le hsinh_r') (by linarith)
    linarith
  have ht_ge : Real.cosh s ≤ t := by
    have h1 : Real.cosh s ≤ Real.cosh s * Real.cosh r' :=
      le_mul_of_one_le_right hcosh_s.le hcosh_r'
    have h2 : 0 ≤ Real.sinh s * Real.sinh r' * Real.cos φ' :=
      mul_nonneg (mul_nonneg hsinh_s.le hsinh_r') (by linarith)
    linarith
  have ht_one : 1 ≤ t := (Real.one_le_cosh s).trans ht_ge
  set r : ℝ := Real.arcosh t
  set ψ : ℝ := Real.arctan (x₁ / x₀)
  have hr_nonneg : 0 ≤ r := Real.arcosh_nonneg ht_one
  have hsinh_r_nonneg : 0 ≤ Real.sinh r := Real.sinh_nonneg_iff.mpr hr_nonneg
  have hcosh_r : Real.cosh r = t := Real.cosh_arcosh ht_one
  have hmink : t ^ 2 - (x₀ ^ 2 + x₁ ^ 2) = 1 := by
    have hmem := (boost2 s (polar2 r' φ')).minkowskiNormSq_eq_one
    rw [TauCeti.minkowskiNormSq_def, norm_sq_euclid2, val_boost2, val_polar2] at hmem
    simpa [t, x₀, x₁, mul_assoc] using hmem
  have hnorm_sq : x₀ ^ 2 + x₁ ^ 2 = Real.sinh r ^ 2 := by
    have hhyp := Real.cosh_sq_sub_sinh_sq r
    rw [hcosh_r] at hhyp
    linarith
  have hsr : Real.sinh r ≠ 0 := fun h0 => by
    rw [h0, zero_pow two_ne_zero] at hnorm_sq
    nlinarith [sq_pos_of_pos hx₀_pos, sq_nonneg x₁]
  have hsqrt_eq : √(1 + (x₁ / x₀) ^ 2) = Real.sinh r / x₀ := by
    have h1 : 1 + (x₁ / x₀) ^ 2 = (Real.sinh r / x₀) ^ 2 := by
      field_simp [hx₀_pos.ne']
      linarith
    rw [h1, Real.sqrt_sq (div_nonneg hsinh_r_nonneg hx₀_pos.le)]
  have hcos_ψ : Real.sinh r * Real.cos ψ = x₀ := by
    rw [Real.cos_arctan, hsqrt_eq]
    field_simp [hx₀_pos.ne', hsr]
  have hsin_ψ : Real.sinh r * Real.sin ψ = x₁ := by
    rw [Real.sin_arctan, hsqrt_eq]
    field_simp [hx₀_pos.ne', hsr]
  refine ⟨hx₀_pos, ht_ge, ?_⟩
  apply PaperLib.Geometry.Hyperbolic.HyperboloidSpace.ext
  rw [val_boost2, val_polar2, val_polar2, hcosh_r, hcos_ψ, hsin_ψ]
  apply Prod.ext
  · simp [t, mul_assoc]
  · ext i; fin_cases i <;> simp [x₀, x₁, mul_assoc]

/-- Single boost-rotation step on `Hyperboloid 2`: if `0 ≤ r'`, `|φ'| ≤ π / 3`, `|θ| ≤ π / 6`,
`0 < s`, and `12 * N ≤ sinh s` (`0 < N`), then `rot2 θ (boost2 s (polar2 r' φ')) = polar2 r φ`
with `s ≤ r ≤ s + r'`, `s + r' - log 4 ≤ r`, `|φ - θ| ≤ 1 / (12 * N)`, and `|φ| ≤ π / 3`. -/
theorem rot2_boost2_polar2_step {N : ℕ} (hN : 0 < N) {s θ r' φ' : ℝ}
    (hs : 0 < s) (hsinh : 12 * (N : ℝ) ≤ Real.sinh s) (hθ : |θ| ≤ Real.pi / 6)
    (hr' : 0 ≤ r') (hφ' : |φ'| ≤ Real.pi / 3) :
    ∃ r φ : ℝ,
      0 ≤ r ∧
      rot2 θ (boost2 s (polar2 r' φ')) = polar2 r φ ∧
      s ≤ r ∧
      r ≤ s + r' ∧
      s + r' - Real.log 4 ≤ r ∧
      |φ - θ| ≤ 1 / (12 * (N : ℝ)) ∧
      |φ| ≤ Real.pi / 3 := by
  set t : ℝ := Real.cosh s * Real.cosh r' + Real.sinh s * Real.sinh r' * Real.cos φ'
  set x₀ : ℝ := Real.sinh s * Real.cosh r' + Real.cosh s * Real.sinh r' * Real.cos φ'
  set x₁ : ℝ := Real.sinh r' * Real.sin φ'
  obtain ⟨hx₀_pos, ht_ge, hboost⟩ := boost2_polar2_coords hs hr' hφ'
  set r : ℝ := Real.arcosh t
  set ψ : ℝ := Real.arctan (x₁ / x₀)
  set φ : ℝ := θ + ψ
  have hr_nonneg : 0 ≤ r := Real.arcosh_nonneg ((Real.one_le_cosh s).trans ht_ge)
  have hs_le_r : s ≤ r := by
    have habs := Real.cosh_le_cosh.mp (ht_ge.trans_eq (Real.cosh_arcosh
      ((Real.one_le_cosh s).trans ht_ge)).symm)
    rwa [abs_of_pos hs, abs_of_nonneg hr_nonneg] at habs
  have hrot : rot2 θ (boost2 s (polar2 r' φ')) = polar2 r φ := by rw [hboost, rot2_polar2]
  have hr_le_sum : r ≤ s + r' := by
    have h1 := dist_originPoint_polar2_of_nonneg hr_nonneg φ
    have h2 : dist (originPoint 2) (rot2 θ (boost2 s (polar2 r' φ'))) =
        dist (originPoint 2) (boost2 s (polar2 r' φ')) := by
      conv_lhs => rw [← rot2_originPoint θ]
      exact dist_rot2 θ (originPoint 2) (boost2 s (polar2 r' φ'))
    have h3 := dist_triangle (originPoint 2) (boost2 s (originPoint 2))
      (boost2 s (polar2 r' φ'))
    rw [dist_boost2, boost2_originPoint, dist_originPoint_polar2_of_nonneg hs.le,
      dist_originPoint_polar2_of_nonneg hr'] at h3
    linarith [hrot ▸ h1]
  have hsum_sub_le_r : s + r' - Real.log 4 ≤ r := by
    by_cases hB : s + r' - Real.log 4 ≤ 0
    · exact hB.trans hr_nonneg
    · push Not at hB
      set B : ℝ := s + r' - Real.log 4
      have hcos_ge := cos_pi_div_three_le_of_abs_le hφ'
      have hsinh_s : 0 ≤ Real.sinh s := hs.le.trans (Real.self_le_sinh_iff.mpr hs.le)
      have hsinh_r' : 0 ≤ Real.sinh r' := Real.sinh_nonneg_iff.mpr hr'
      have hcosh_r : Real.cosh r = t := Real.cosh_arcosh ((Real.one_le_cosh s).trans ht_ge)
      have ht_lower :
          Real.cosh s * Real.cosh r' + (1 / 2 : ℝ) * Real.sinh s * Real.sinh r' ≤ t := by
        linarith [mul_le_mul_of_nonneg_right hcos_ge (mul_nonneg hsinh_s hsinh_r')]
      have hexp_B : Real.exp B = (1 / 4 : ℝ) * Real.exp (s + r') := by
        rw [Real.exp_sub, Real.exp_log (by norm_num)]
        ring
      have hcosh_B : Real.cosh B ≤ Real.exp B := by
        rw [Real.cosh_eq]
        linarith [Real.exp_le_exp.mpr (by linarith : -B ≤ B)]
      have hexp_identity :
          Real.cosh s * Real.cosh r' + (1 / 2 : ℝ) * Real.sinh s * Real.sinh r' =
            (3 / 8 : ℝ) * Real.exp (s + r') +
              (1 / 8 : ℝ) * (Real.exp (s - r') + Real.exp (-(s - r'))) +
              (3 / 8 : ℝ) * Real.exp (-(s + r')) := by
        rw [Real.cosh_eq, Real.cosh_eq, Real.sinh_eq, Real.sinh_eq]
        simp only [sub_eq_add_neg, neg_add, neg_neg, Real.exp_add]
        ring
      have hexp_le : Real.exp B ≤
          Real.cosh s * Real.cosh r' + (1 / 2 : ℝ) * Real.sinh s * Real.sinh r' := by
        rw [hexp_identity, hexp_B]
        have hpos₁ : 0 ≤ (1 / 8 : ℝ) * (Real.exp (s - r') + Real.exp (-(s - r'))) :=
          mul_nonneg (by norm_num) (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
        have hpos₂ : 0 ≤ (3 / 8 : ℝ) * Real.exp (-(s + r')) :=
          mul_nonneg (by norm_num) (Real.exp_pos _).le
        linarith [(Real.exp_pos (s + r')).le]
      have habs :=
        Real.cosh_le_cosh.mp (hcosh_B.trans (hexp_le.trans (ht_lower.trans_eq hcosh_r.symm)))
      rwa [abs_of_pos hB, abs_of_nonneg hr_nonneg] at habs
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsinh_pos : 0 < Real.sinh s := by linarith
  have hx₀_ge : Real.sinh s * Real.cosh r' ≤ x₀ := by
    have hcos_ge := cos_pi_div_three_le_of_abs_le hφ'
    have h2 : 0 ≤ Real.cosh s * Real.sinh r' * Real.cos φ' :=
      mul_nonneg (mul_nonneg (Real.cosh_pos s).le (Real.sinh_nonneg_iff.mpr hr')) (by linarith)
    linarith
  have hx₁_le : |x₁| ≤ Real.cosh r' := by
    rw [abs_mul, abs_of_nonneg (Real.sinh_nonneg_iff.mpr hr')]
    have h1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one φ')
      (Real.sinh_nonneg_iff.mpr hr')
    linarith [sinh_lt_cosh r']
  have hratio_le : |x₁ / x₀| ≤ 1 / (12 * (N : ℝ)) := by
    rw [abs_div, abs_of_pos hx₀_pos]
    have h1 : |x₁| / x₀ ≤ Real.cosh r' / (Real.sinh s * Real.cosh r') :=
      div_le_div₀ (Real.cosh_pos r').le hx₁_le (mul_pos hsinh_pos (Real.cosh_pos r')) hx₀_ge
    have h2 : Real.cosh r' / (Real.sinh s * Real.cosh r') = 1 / Real.sinh s := by
      field_simp [(Real.cosh_pos r').ne', hsinh_pos.ne']
    have h3 : 1 / Real.sinh s ≤ 1 / (12 * (N : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) hsinh
    linarith
  have hψ_le : |ψ| ≤ 1 / (12 * (N : ℝ)) :=
    (Real.abs_arctan_le_abs (x := x₁ / x₀)).trans hratio_le
  have hφ_sub : |φ - θ| ≤ 1 / (12 * (N : ℝ)) := by
    simpa [φ, add_sub_cancel_left] using hψ_le
  have hN_ge_one : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hpi_ge : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hsmall_le : 1 / (12 * (N : ℝ)) ≤ Real.pi / 6 := by
    have h1 : 1 / (12 * (N : ℝ)) ≤ 1 / 12 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hφ_le : |φ| ≤ Real.pi / 3 := by linarith [abs_add_le θ ψ]
  exact ⟨r, φ, hr_nonneg, hrot, hs_le_r, hr_le_sum, hsum_sub_le_r, hφ_sub, hφ_le⟩

end BoostRotationStep

/-! ### Rooted tree children, angular sector assignment, and walk frame -/

section RootedTreeEmbedding

/-- Children of vertex `a` in `T` rooted at `v₀`: neighbors `c` of `a` whose unique path from
`v₀` passes through `a`. -/
noncomputable def children {n : ℕ} {V : Finset (EuclideanVec n)}
    (T : LatentTree V) (v₀ a : V) : Finset V :=
  @Finset.filter V (fun c => T.adj.Adj a c ∧ a ∈ (T.uniquePath v₀ c).support)
    (Classical.decPred _) Finset.univ

/-- Membership characterization for `children T v₀ a`. -/
@[simp]
theorem mem_children {n : ℕ} {V : Finset (EuclideanVec n)}
    (T : LatentTree V) (v₀ a c : V) :
    c ∈ children T v₀ a ↔ T.adj.Adj a c ∧ a ∈ (T.uniquePath v₀ c).support := by
  rw [children, @Finset.mem_filter V _ (Classical.decPred _)]
  exact and_iff_right (Finset.mem_univ c)

/-- Every vertex has at most `V.card` children. -/
theorem card_children_le {n : ℕ} {V : Finset (EuclideanVec n)}
    (T : LatentTree V) (v₀ a : V) :
    (children T v₀ a).card ≤ V.card := by
  classical
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_coe V)

/-- Local angular offset in `[-π / 6, π / 6]` assigned to a child `c` of `a` in `T` rooted at
`v₀` (defaulting to `0` if `c ∉ children T v₀ a`). -/
noncomputable def childAngle {n : ℕ} {V : Finset (EuclideanVec n)}
    (T : LatentTree V) (v₀ a c : V) : ℝ :=
  if h : c ∈ children T v₀ a then
    -Real.pi / 6 +
      (((Fintype.equivFinOfCardEq (Fintype.card_coe (children T v₀ a))) ⟨c, h⟩).val : ℝ) *
        (Real.pi / (3 * (V.card : ℝ)))
  else 0

/-- Every assigned child angle lies in `[-π / 6, π / 6]`. -/
theorem abs_childAngle_le {n : ℕ} {V : Finset (EuclideanVec n)}
    (T : LatentTree V) (v₀ a c : V) :
    |childAngle T v₀ a c| ≤ Real.pi / 6 := by
  rw [childAngle]
  split_ifs with h
  · set e := Fintype.equivFinOfCardEq (Fintype.card_coe (children T v₀ a))
    set j : ℕ := (e ⟨c, h⟩).val
    have hj_lt : j < V.card := lt_of_lt_of_le (e ⟨c, h⟩).isLt (card_children_le T v₀ a)
    have hV_real : (0 : ℝ) < (V.card : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hj_lt)
    have hj_le : (j : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast hj_lt.le
    have hstep_nonneg : 0 ≤ Real.pi / (3 * (V.card : ℝ)) := by positivity
    have hlow : -Real.pi / 6 ≤ -Real.pi / 6 + (j : ℝ) * (Real.pi / (3 * (V.card : ℝ))) :=
      le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg j) hstep_nonneg)
    have hhigh : -Real.pi / 6 + (j : ℝ) * (Real.pi / (3 * (V.card : ℝ))) ≤ Real.pi / 6 := by
      have hmul := mul_le_mul_of_nonneg_right hj_le hstep_nonneg
      have hcancel : (V.card : ℝ) * (Real.pi / (3 * (V.card : ℝ))) = Real.pi / 3 := by
        field_simp [hV_real.ne']
      linarith
    exact abs_le.mpr ⟨by linarith, hhigh⟩
  · rw [abs_zero]
    positivity

/-- Distinct children `c₁ ≠ c₂` of `a` receive angles separated by at least `π / (3 * V.card)`. -/
theorem childAngle_spacing {n : ℕ} {V : Finset (EuclideanVec n)}
    (T : LatentTree V) (v₀ a : V) {c₁ c₂ : V}
    (hc₁ : c₁ ∈ children T v₀ a) (hc₂ : c₂ ∈ children T v₀ a) (hne : c₁ ≠ c₂) :
    Real.pi / (3 * (V.card : ℝ)) ≤ |childAngle T v₀ a c₁ - childAngle T v₀ a c₂| := by
  rw [childAngle, dite_eq_left hc₁, childAngle, dite_eq_left hc₂]
  set e := Fintype.equivFinOfCardEq (Fintype.card_coe (children T v₀ a))
  set j₁ : ℕ := (e ⟨c₁, hc₁⟩).val
  set j₂ : ℕ := (e ⟨c₂, hc₂⟩).val
  have hj_ne : j₁ ≠ j₂ := fun h => hne (congrArg Subtype.val (e.injective (Fin.ext h)))
  have hj_sep : (1 : ℝ) ≤ |(j₁ : ℝ) - (j₂ : ℝ)| := by
    rcases lt_or_gt_of_ne hj_ne with hlt | hgt
    · have h1 : (j₁ : ℝ) + 1 ≤ (j₂ : ℝ) := by exact_mod_cast hlt
      rw [abs_of_neg (by linarith)]
      linarith
    · have h1 : (j₂ : ℝ) + 1 ≤ (j₁ : ℝ) := by exact_mod_cast hgt
      rw [abs_of_pos (by linarith)]
      linarith
  have hstep_nonneg : 0 ≤ Real.pi / (3 * (V.card : ℝ)) := by positivity
  have hdiff :
      (-Real.pi / 6 + (j₁ : ℝ) * (Real.pi / (3 * (V.card : ℝ)))) -
          (-Real.pi / 6 + (j₂ : ℝ) * (Real.pi / (3 * (V.card : ℝ)))) =
        ((j₁ : ℝ) - (j₂ : ℝ)) * (Real.pi / (3 * (V.card : ℝ))) := by
    ring
  rw [hdiff, abs_mul, abs_of_nonneg hstep_nonneg]
  simpa using mul_le_mul_of_nonneg_right hj_sep hstep_nonneg

/-- Hyperbolic isometry frame associated with a walk `p` in `T`, composing `rot2 (childAngle ...)`
and `boost2 (τ * T.weight ...)` along each edge. -/
noncomputable def walkFrame {n : ℕ} {V : Finset (EuclideanVec n)}
    (T : LatentTree V) (v₀ : V) (τ : ℝ) :
    {u v : V} → T.adj.Walk u v → (Hyperboloid 2 → Hyperboloid 2)
  | _, _, .nil => id
  | u, _, .cons (v := w) _ q =>
      (rot2 (childAngle T v₀ u w)).comp
        ((boost2 (τ * T.weight u w)).comp (walkFrame T v₀ τ q))

@[simp]
theorem walkFrame_nil {n : ℕ} {V : Finset (EuclideanVec n)}
    (T : LatentTree V) (v₀ : V) (τ : ℝ) (u : V) :
    walkFrame T v₀ τ (.nil : T.adj.Walk u u) = id :=
  rfl

@[simp]
theorem walkFrame_cons {n : ℕ} {V : Finset (EuclideanVec n)}
    (T : LatentTree V) (v₀ : V) (τ : ℝ) {u w v : V}
    (h : T.adj.Adj u w) (q : T.adj.Walk w v) :
    walkFrame T v₀ τ (.cons h q) =
      (rot2 (childAngle T v₀ u w)).comp
        ((boost2 (τ * T.weight u w)).comp (walkFrame T v₀ τ q)) :=
  rfl

@[simp]
theorem walkFrame_append {n : ℕ} {V : Finset (EuclideanVec n)}
    (T : LatentTree V) (v₀ : V) (τ : ℝ) {u m v : V}
    (p : T.adj.Walk u m) (q : T.adj.Walk m v) :
    walkFrame T v₀ τ (p.append q) =
      (walkFrame T v₀ τ p).comp (walkFrame T v₀ τ q) := by
  induction p with
  | nil => rfl
  | cons h p' ih =>
    rw [SimpleGraph.Walk.cons_append, walkFrame_cons, walkFrame_cons, ih]
    rfl

/-- For every walk `p` in `T`, `walkFrame T v₀ τ p` is an isometry of `Hyperboloid 2`. -/
theorem isometry_walkFrame {n : ℕ} {V : Finset (EuclideanVec n)}
    (T : LatentTree V) (v₀ : V) (τ : ℝ) {u v : V} (p : T.adj.Walk u v) :
    Isometry (walkFrame T v₀ τ p) := by
  induction p with
  | nil => exact isometry_id
  | @cons u w v _ q ih => exact (isometry_rot2 _).comp ((isometry_boost2 _).comp ih)

@[simp]
theorem dist_walkFrame {n : ℕ} {V : Finset (EuclideanVec n)}
    (T : LatentTree V) (v₀ : V) (τ : ℝ) {u v : V} (p : T.adj.Walk u v)
    (x y : Hyperboloid 2) :
    dist (walkFrame T v₀ τ p x) (walkFrame T v₀ τ p y) = dist x y :=
  (isometry_walkFrame T v₀ τ p).dist_eq x y

/-- Rooted tree embedding `treeEmbed2 T v₀ τ : V → Hyperboloid 2` defined via `walkFrame` along
`T.uniquePath v₀ v`. -/
noncomputable def treeEmbed2 {n : ℕ} {V : Finset (EuclideanVec n)}
    (T : LatentTree V) (v₀ : V) (τ : ℝ) : V → Hyperboloid 2 :=
  fun v => walkFrame T v₀ τ (T.uniquePath v₀ v) (originPoint 2)

/-- Definitional unfolding of `treeEmbed2`. -/
lemma treeEmbed2_def {n : ℕ} {V : Finset (EuclideanVec n)}
    (T : LatentTree V) (v₀ : V) (τ : ℝ) (v : V) :
    treeEmbed2 T v₀ τ v = walkFrame T v₀ τ (T.uniquePath v₀ v) (originPoint 2) :=
  rfl

@[simp]
theorem treeEmbed2_root {n : ℕ} {V : Finset (EuclideanVec n)}
    (T : LatentTree V) (v₀ : V) (τ : ℝ) :
    treeEmbed2 T v₀ τ v₀ = originPoint 2 := by
  rw [treeEmbed2_def, T.uniquePath_self, walkFrame_nil, id_eq]

end RootedTreeEmbedding

/-! ### Subtree angular contraction and additive distance error bound -/

section TreeEmbeddingBounds

private lemma minEdgeWeight_le_weight {n : ℕ} {V : Finset (EuclideanVec n)}
    (hV : 2 ≤ V.card) (T : LatentTree V) {a c : V} (hadj : T.adj.Adj a c) :
    T.minEdgeWeight hV ≤ T.weight a c := by
  have hle := T.minEdgeWeight_le_treeDist hV hadj.ne
  rwa [T.treeDist_adj hadj] at hle

/-- Along any walk `q : T.adj.Walk a b`, when `0 < τ` and `12 * V.card ≤ sinh (τ * minEdgeWeight)`,
`walkFrame T v₀ τ q (originPoint 2)` lies at polar radius `r ∈ [τ * walkWeight q - q.length * log 4,
τ * walkWeight q]` and local angle `|φ| ≤ π / 3`. -/
theorem walkFrame_polar2_bounds {n : ℕ} {V : Finset (EuclideanVec n)}
    (hV : 2 ≤ V.card) (T : LatentTree V) (v₀ : V) {τ : ℝ}
    (hτ : 0 < τ) (hsinh : 12 * (V.card : ℝ) ≤ Real.sinh (τ * T.minEdgeWeight hV))
    {a b : V} (q : T.adj.Walk a b) :
    ∃ r φ : ℝ,
      0 ≤ r ∧
      walkFrame T v₀ τ q (originPoint 2) = polar2 r φ ∧
      τ * T.walkWeight q - (q.length : ℝ) * Real.log 4 ≤ r ∧
      r ≤ τ * T.walkWeight q ∧
      |φ| ≤ Real.pi / 3 := by
  induction q with
  | nil =>
    refine ⟨0, 0, le_rfl, ?_, ?_, ?_, ?_⟩
    · rw [walkFrame_nil, id_eq, polar2_zero]
    · simp
    · simp
    · rw [abs_zero]; positivity
  | @cons u w v hadj q' ih =>
    obtain ⟨r', φ', hr', hframe', hlow', hhigh', hφ'⟩ := ih
    have hN_pos : 0 < V.card := by omega
    have hs_pos : 0 < τ * T.weight u w := mul_pos hτ (T.weight_pos hadj)
    have hmin_le := mul_le_mul_of_nonneg_left (minEdgeWeight_le_weight hV T hadj) hτ.le
    have hsinh_step := hsinh.trans (Real.sinh_le_sinh.mpr hmin_le)
    obtain ⟨r, φ, hr, hstep, _, hr_le_sum, hsum_sub_le_r, _, hφ⟩ :=
      rot2_boost2_polar2_step hN_pos hs_pos hsinh_step (abs_childAngle_le T v₀ u w) hr' hφ'
    refine ⟨r, φ, hr, ?_, ?_, ?_, hφ⟩
    · rw [walkFrame_cons, Function.comp_apply, Function.comp_apply, hframe', hstep]
    · rw [T.walkWeight_cons, SimpleGraph.Walk.length_cons, Nat.cast_succ]; linarith
    · rw [T.walkWeight_cons]; linarith

/-- Along any non-empty walk `.cons (u := a) (v := c) hadj q'`, when `0 < τ` and
`12 * V.card ≤ sinh (τ * minEdgeWeight)`, `walkFrame T v₀ τ (.cons hadj q') (originPoint 2)` stays
within angle `1 / (12 * V.card)` of `childAngle T v₀ a c` and within `[-π / 3, π / 3]`. -/
theorem walkFrame_cons_polar2_bounds {n : ℕ} {V : Finset (EuclideanVec n)}
    (hV : 2 ≤ V.card) (T : LatentTree V) (v₀ : V) {τ : ℝ}
    (hτ : 0 < τ) (hsinh : 12 * (V.card : ℝ) ≤ Real.sinh (τ * T.minEdgeWeight hV))
    {a c b : V} (hadj : T.adj.Adj a c) (q' : T.adj.Walk c b) :
    ∃ r φ : ℝ,
      0 ≤ r ∧
      walkFrame T v₀ τ (.cons hadj q') (originPoint 2) = polar2 r φ ∧
      τ * T.weight a c ≤ r ∧
      τ * T.walkWeight (.cons hadj q') -
          ((.cons hadj q' : T.adj.Walk a b).length : ℝ) * Real.log 4 ≤ r ∧
      r ≤ τ * T.walkWeight (.cons hadj q') ∧
      |φ - childAngle T v₀ a c| ≤ 1 / (12 * (V.card : ℝ)) ∧
      |φ| ≤ Real.pi / 3 := by
  obtain ⟨r', φ', hr', hframe', hlow', hhigh', hφ'⟩ :=
    walkFrame_polar2_bounds hV T v₀ hτ hsinh q'
  have hN_pos : 0 < V.card := by omega
  have hs_pos : 0 < τ * T.weight a c := mul_pos hτ (T.weight_pos hadj)
  have hmin_le := mul_le_mul_of_nonneg_left (minEdgeWeight_le_weight hV T hadj) hτ.le
  have hsinh_step := hsinh.trans (Real.sinh_le_sinh.mpr hmin_le)
  obtain ⟨r, φ, hr, hstep, hs_le_r, hr_le_sum, hsum_sub_le_r, hφ_sub, hφ⟩ :=
    rot2_boost2_polar2_step hN_pos hs_pos hsinh_step (abs_childAngle_le T v₀ a c) hr' hφ'
  refine ⟨r, φ, hr, ?_, hs_le_r, ?_, ?_, hφ_sub, hφ⟩
  · rw [walkFrame_cons, Function.comp_apply, Function.comp_apply, hframe', hstep]
  · rw [T.walkWeight_cons, SimpleGraph.Walk.length_cons, Nat.cast_succ]; linarith
  · rw [T.walkWeight_cons]; linarith

private lemma walk_take_append_drop_local {α : Type*} {G : SimpleGraph α} :
    ∀ (k : ℕ) {u v : α} (p : G.Walk u v), (p.take k).append (p.drop k) = p
  | 0, _, _, p => by cases p <;> rfl
  | _ + 1, _, _, .nil => rfl
  | k + 1, _, _, .cons h q => congrArg (SimpleGraph.Walk.cons h) (walk_take_append_drop_local k q)

private lemma support_eq_cons_tail_local {α : Type*} {G : SimpleGraph α} {x y : α}
    (w : G.Walk x y) : w.support = x :: w.support.tail := by
  cases w <;> rfl

private lemma isPath_tail_local {α : Type*} {G : SimpleGraph α} {x y : α} {w : G.Walk x y}
    (hw : w.IsPath) : w.tail.IsPath := by
  cases w with
  | nil => exact hw
  | cons _ _ =>
    rw [SimpleGraph.Walk.isPath_def,
      SimpleGraph.Walk.support_tail_of_not_nil _ SimpleGraph.Walk.not_nil_cons]
    exact hw.support_nodup.tail

private lemma mem_support_of_mem_dropUntil_local {α : Type*} [DecidableEq α]
    {G : SimpleGraph α} {x y m z : α}
    (w : G.Walk x y) (hm : m ∈ w.support) (hz : z ∈ (w.dropUntil m hm).support) :
    z ∈ w.support := by
  rw [support_eq_cons_tail_local (w.dropUntil m hm)] at hz
  rcases List.mem_cons.mp hz with rfl | hz'
  · exact hm
  · have hspec := SimpleGraph.Walk.support_append (w.takeUntil m hm) (w.dropUntil m hm)
    rw [SimpleGraph.Walk.take_spec w hm] at hspec
    rw [hspec]
    exact List.mem_append_right _ hz'

private lemma exists_cons_of_ne_local {α : Type*} {G : SimpleGraph α} {x y : α}
    (w : G.Walk x y) (hxy : x ≠ y) :
    ∃ (z : α) (h : G.Adj x z) (q : G.Walk z y), w = .cons h q := by
  cases w with
  | nil => exact False.elim (hxy rfl)
  | @cons _ z _ h q => exact ⟨z, h, q, rfl⟩

private lemma isPath_append_singleton_of_isPath_append_cons {α : Type*} {G : SimpleGraph α}
    {a b c d : α} {p₁ : G.Walk a b} {h : G.Adj b c} {p₂ : G.Walk c d}
    (hp : (p₁.append (.cons h p₂)).IsPath) :
    (p₁.append (.cons h .nil)).IsPath := by
  rw [SimpleGraph.Walk.isPath_append] at hp ⊢
  rcases hp with ⟨hp₁, _, hdisj⟩
  refine ⟨hp₁, ?_, fun z hz1 hz2 => hdisj hz1 ?_⟩
  · rw [SimpleGraph.Walk.isPath_def]
    simp
  · rw [SimpleGraph.Walk.support_cons, List.tail_cons] at hz2 ⊢
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz2
    subst hz2
    exact SimpleGraph.Walk.start_mem_support p₂

private lemma uniquePath_length_le_card {n : ℕ} {V : Finset (EuclideanVec n)}
    (T : LatentTree V) (a b : V) :
    (T.uniquePath a b).length ≤ V.card := by
  classical
  have hlen := SimpleGraph.Walk.length_support (T.uniquePath a b)
  have hcard := (T.uniquePath_isPath a b).support_nodup.length_le_card
  rw [Fintype.card_coe] at hcard
  omega

private lemma mem_children_of_uniquePath_prefix {n : ℕ} {V : Finset (EuclideanVec n)}
    (T : LatentTree V) (v₀ m c : V) (q₁ : T.adj.Walk v₀ m) (hadj : T.adj.Adj m c)
    (hp : (q₁.append (.cons hadj .nil)).IsPath) :
    c ∈ children T v₀ m := by
  rw [mem_children]
  refine ⟨hadj, ?_⟩
  rw [T.uniquePath_eq_of_isPath hp, SimpleGraph.Walk.support_append]
  exact List.mem_append_left _ (SimpleGraph.Walk.end_mem_support q₁)

private lemma lca_structure {n : ℕ} {V : Finset (EuclideanVec n)}
    (T : LatentTree V) (v₀ u w : V) :
    ∃ m : V,
      T.uniquePath v₀ u = (T.uniquePath v₀ m).append (T.uniquePath m u) ∧
      T.uniquePath v₀ w = (T.uniquePath v₀ m).append (T.uniquePath m w) ∧
      T.treeDist u w = T.treeDist m u + T.treeDist m w ∧
      (m ≠ u → m ≠ w →
        ∃ (c₁ c₂ : V) (h₁ : T.adj.Adj m c₁) (h₂ : T.adj.Adj m c₂)
          (q₁ : T.adj.Walk c₁ u) (q₂ : T.adj.Walk c₂ w),
          T.uniquePath m u = .cons h₁ q₁ ∧
          T.uniquePath m w = .cons h₂ q₂ ∧
          c₁ ∈ children T v₀ m ∧
          c₂ ∈ children T v₀ m ∧
          c₁ ≠ c₂) := by
  classical
  set p := T.uniquePath v₀ u
  set q := T.uniquePath v₀ w
  have hp : p.IsPath := T.uniquePath_isPath v₀ u
  have hq : q.IsPath := T.uniquePath_isPath v₀ w
  set k : ℕ := Nat.findGreatest (fun j => p.getVert j ∈ q.support) p.length
  set m : V := p.getVert k
  have hk_le : k ≤ p.length := Nat.findGreatest_le p.length
  have hm_q : m ∈ q.support :=
    Nat.findGreatest_spec (P := fun j => p.getVert j ∈ q.support) (Nat.zero_le _) (by simp)
  have hp_take : p.take k = T.uniquePath v₀ m := (T.uniquePath_eq_of_isPath (hp.take k)).symm
  have hp_drop : p.drop k = T.uniquePath m u := (T.uniquePath_eq_of_isPath (hp.drop k)).symm
  have hq_take : q.takeUntil m hm_q = T.uniquePath v₀ m :=
    (T.uniquePath_eq_of_isPath (hq.takeUntil hm_q)).symm
  have hq_drop : q.dropUntil m hm_q = T.uniquePath m w :=
    (T.uniquePath_eq_of_isPath (hq.dropUntil hm_q)).symm
  have hp_decomp : p = (T.uniquePath v₀ m).append (T.uniquePath m u) := by
    rw [← hp_take, ← hp_drop, walk_take_append_drop_local k p]
  have hq_decomp : q = (T.uniquePath v₀ m).append (T.uniquePath m w) := by
    rw [← hq_take, ← hq_drop, SimpleGraph.Walk.take_spec q hm_q]
  have hdisj : (p.drop k).support.Disjoint (q.dropUntil m hm_q).support.tail := by
    intro z hzp hzq
    have hz_in_q : z ∈ q.support :=
      mem_support_of_mem_dropUntil_local q hm_q (List.mem_of_mem_tail hzq)
    have hz_ne_m : z ≠ m := by
      have hnd := (hq.dropUntil hm_q).support_nodup
      rw [support_eq_cons_tail_local (q.dropUntil m hm_q), List.nodup_cons] at hnd
      exact fun h => hnd.1 (h ▸ hzq)
    obtain ⟨j, hj_eq, hj_len⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hzp
    rw [SimpleGraph.Walk.drop_getVert] at hj_eq
    have hkj_le : k + j ≤ p.length := by rw [SimpleGraph.Walk.drop_length] at hj_len; omega
    have hkj_le_k := Nat.le_findGreatest (P := fun idx => p.getVert idx ∈ q.support) hkj_le
      (hj_eq ▸ hz_in_q)
    have hj0 : j = 0 := by omega
    rw [hj0, add_zero] at hj_eq
    exact hz_ne_m hj_eq.symm
  have huw_path : ((T.uniquePath m u).reverse.append (T.uniquePath m w)).IsPath := by
    rw [← hp_drop, ← hq_drop]
    refine (SimpleGraph.Walk.isPath_append (p.drop k).reverse (q.dropUntil m hm_q)).mpr
      ⟨(hp.drop k).reverse, isPath_tail_local (hq.dropUntil hm_q), fun z hz1 hz2 => ?_⟩
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz1
    exact hdisj hz1 hz2
  have huw_dist : T.treeDist u w = T.treeDist m u + T.treeDist m w := by
    rw [LatentTree.treeDist_def, LatentTree.treeDist_def, LatentTree.treeDist_def,
      T.uniquePath_eq_of_isPath huw_path, T.walkWeight_append, T.walkWeight_reverse]
  refine ⟨m, hp_decomp, hq_decomp, huw_dist, ?_⟩
  intro hmu hmw
  obtain ⟨c₁, h₁, q₁, hp_u⟩ := exists_cons_of_ne_local (T.uniquePath m u) hmu
  obtain ⟨c₂, h₂, q₂, hq_w⟩ := exists_cons_of_ne_local (T.uniquePath m w) hmw
  have hp_sub : ((p.take k).append (.cons h₁ q₁)).IsPath := by
    rw [hp_take, ← hp_u, ← hp_decomp]
    exact hp
  have hc₁_child : c₁ ∈ children T v₀ m :=
    mem_children_of_uniquePath_prefix T v₀ m c₁ (p.take k) h₁
      (isPath_append_singleton_of_isPath_append_cons hp_sub)
  have hq_sub : ((q.takeUntil m hm_q).append (.cons h₂ q₂)).IsPath := by
    rw [hq_take, ← hq_w, ← hq_decomp]
    exact hq
  have hc₂_child : c₂ ∈ children T v₀ m :=
    mem_children_of_uniquePath_prefix T v₀ m c₂ (q.takeUntil m hm_q) h₂
      (isPath_append_singleton_of_isPath_append_cons hq_sub)
  have hc₁_not_mem_q : c₁ ∉ q.support := by
    have hdrop_eq : p.drop k = .cons h₁ q₁ := hp_drop.trans hp_u
    have hk_lt : k < p.length := by
      have hlen1 := SimpleGraph.Walk.drop_length p k
      have hlen2 : (p.drop k).length = q₁.length + 1 := by
        simpa using congrArg SimpleGraph.Walk.length hdrop_eq
      omega
    have hc₁_eq : c₁ = p.getVert (k + 1) := by
      have hv1 := SimpleGraph.Walk.drop_getVert p k 1
      have hv2 : (p.drop k).getVert 1 = c₁ := by
        simpa using congrArg (fun x => x.getVert 1) hdrop_eq
      exact hv2.symm.trans hv1
    rw [hc₁_eq]
    intro hmem
    have hle := Nat.le_findGreatest (P := fun j => p.getVert j ∈ q.support) hk_lt hmem
    omega
  have hc₂_mem_q : c₂ ∈ q.support := by
    have hmem_tail : c₂ ∈ (T.uniquePath m w).support.tail := by
      rw [hq_w, SimpleGraph.Walk.support_cons, List.tail_cons]
      exact SimpleGraph.Walk.start_mem_support q₂
    rw [hq_decomp, SimpleGraph.Walk.support_append]
    exact List.mem_append_right _ hmem_tail
  exact ⟨c₁, c₂, h₁, h₂, q₁, q₂, hp_u, hq_w, hc₁_child, hc₂_child,
    fun h => hc₁_not_mem_q (h ▸ hc₂_mem_q)⟩

/-- Explicit `τ`-independent additive error constant `C_T = 2 N log 4 + log (8 π² N²)` for
`treeEmbed2`. -/
noncomputable def treeEmbedErrorConst (N : ℕ) : ℝ :=
  2 * (N : ℝ) * Real.log 4 + Real.log (8 * Real.pi ^ 2 * (N : ℝ) ^ 2)

private lemma one_lt_eight_pi_sq_mul_sq {N : ℕ} (hN : 0 < N) :
    (1 : ℝ) < 8 * Real.pi ^ 2 * (N : ℝ) ^ 2 := by
  have hN_ge : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hpi_ge : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hpi2 : (4 : ℝ) ≤ Real.pi ^ 2 := by nlinarith
  have hN2 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  nlinarith

/-- Positivity of `treeEmbedErrorConst N` whenever `0 < N`. -/
theorem treeEmbedErrorConst_pos {N : ℕ} (hN : 0 < N) : 0 < treeEmbedErrorConst N := by
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hlog2 := Real.log_pos (one_lt_eight_pi_sq_mul_sq hN)
  rw [treeEmbedErrorConst]
  positivity

private lemma length_mul_log4_le_treeEmbedErrorConst {N : ℕ} (hN : 0 < N) {k : ℕ}
    (hk : k ≤ N) :
    (k : ℝ) * Real.log 4 ≤ treeEmbedErrorConst N := by
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hk_real : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk
  have h1 := mul_le_mul_of_nonneg_right hk_real hlog4.le
  have hlog2 := Real.log_pos (one_lt_eight_pi_sq_mul_sq hN)
  rw [treeEmbedErrorConst]
  linarith [mul_nonneg (Nat.cast_nonneg N) hlog4.le]

private lemma one_sub_cos_div_two_ge_of_angles {N : ℕ} (hN : 0 < N) {θ₁ θ₂ φ₁ φ₂ : ℝ}
    (hθ : Real.pi / (3 * (N : ℝ)) ≤ |θ₁ - θ₂|)
    (h1 : |φ₁ - θ₁| ≤ 1 / (12 * (N : ℝ))) (h2 : |φ₂ - θ₂| ≤ 1 / (12 * (N : ℝ)))
    (hφ₁ : |φ₁| ≤ Real.pi / 3) (hφ₂ : |φ₂| ≤ Real.pi / 3) :
    1 / (4 * Real.pi ^ 2 * (N : ℝ) ^ 2) ≤ (1 - Real.cos (φ₁ - φ₂)) / 2 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hpi_ge : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have htri : |θ₁ - θ₂| ≤ |φ₁ - φ₂| + |φ₁ - θ₁| + |φ₂ - θ₂| := by
    have heq : θ₁ - θ₂ = (θ₁ - φ₁) + (φ₁ - φ₂) + (φ₂ - θ₂) := by ring
    rw [heq]
    have h12 := abs_add_le (θ₁ - φ₁) (φ₁ - φ₂)
    have h123 := abs_add_le ((θ₁ - φ₁) + (φ₁ - φ₂)) (φ₂ - θ₂)
    rw [abs_sub_comm θ₁ φ₁] at h12
    linarith
  have hdiff_low : 1 / (2 * (N : ℝ)) ≤ |φ₁ - φ₂| := by
    have hdiv : 3 / (6 * (N : ℝ)) ≤ (2 * Real.pi - 1) / (6 * (N : ℝ)) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hsimp1 : 3 / (6 * (N : ℝ)) = 1 / (2 * (N : ℝ)) := by field_simp [hN_pos.ne']; ring
    have hsimp2 : (2 * Real.pi - 1) / (6 * (N : ℝ)) =
        Real.pi / (3 * (N : ℝ)) - 1 / (12 * (N : ℝ)) - 1 / (12 * (N : ℝ)) := by
      field_simp [hN_pos.ne']; ring
    linarith
  have hdiff_high : |φ₁ - φ₂| ≤ 2 * Real.pi / 3 := by linarith [abs_sub φ₁ φ₂]
  set t : ℝ := |φ₁ - φ₂| / 2
  have ht_low : 1 / (4 * (N : ℝ)) ≤ t := by
    have hdiv := div_le_div_of_nonneg_right hdiff_low (by norm_num : (0 : ℝ) ≤ 2)
    have hsimp : (1 / (2 * (N : ℝ))) / 2 = 1 / (4 * (N : ℝ)) := by ring
    change 1 / (4 * (N : ℝ)) ≤ |φ₁ - φ₂| / 2
    linarith
  have ht_nonneg : 0 ≤ t := le_trans (by positivity) ht_low
  have ht_high : t ≤ Real.pi / 2 := by change |φ₁ - φ₂| / 2 ≤ Real.pi / 2; linarith
  have hjordan : 1 / (2 * Real.pi * (N : ℝ)) ≤ Real.sin t := by
    have hj := Real.mul_le_sin ht_nonneg ht_high
    have hmul := mul_le_mul_of_nonneg_left ht_low (by positivity : (0 : ℝ) ≤ 2 / Real.pi)
    have hsimp : (2 / Real.pi) * (1 / (4 * (N : ℝ))) = 1 / (2 * Real.pi * (N : ℝ)) := by
      field_simp [hpi_pos.ne', hN_pos.ne']; ring
    linarith
  have hcos_eq : (1 - Real.cos (φ₁ - φ₂)) / 2 = Real.sin t ^ 2 := by
    rw [← Real.cos_abs (φ₁ - φ₂), show |φ₁ - φ₂| = 2 * t by ring, Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq t]
  rw [hcos_eq]
  have hpow := pow_le_pow_left₀ (by positivity) hjordan 2
  have hsq_eq : (1 / (2 * Real.pi * (N : ℝ))) ^ 2 = 1 / (4 * Real.pi ^ 2 * (N : ℝ) ^ 2) := by ring
  linarith

/-- Non-expanding upper bound `dist (treeEmbed2 T v₀ τ u) (treeEmbed2 T v₀ τ w) ≤ τ * d_T(u, w)`
for all `u, w : V` when `0 < τ` and `12 * V.card ≤ sinh (τ * minEdgeWeight)`. -/
theorem dist_treeEmbed2_le {n : ℕ} {V : Finset (EuclideanVec n)}
    (hV : 2 ≤ V.card) (T : LatentTree V) (v₀ : V) {τ : ℝ}
    (hτ : 0 < τ) (hsinh : 12 * (V.card : ℝ) ≤ Real.sinh (τ * T.minEdgeWeight hV))
    (u w : V) :
    dist (treeEmbed2 T v₀ τ u) (treeEmbed2 T v₀ τ w) ≤ τ * T.treeDist u w := by
  obtain ⟨m, hp_decomp, hq_decomp, huw_dist, _⟩ := lca_structure T v₀ u w
  obtain ⟨r₁, φ₁, hr₁, hframe₁, _, hhigh₁, _⟩ :=
    walkFrame_polar2_bounds hV T v₀ hτ hsinh (T.uniquePath m u)
  obtain ⟨r₂, φ₂, hr₂, hframe₂, _, hhigh₂, _⟩ :=
    walkFrame_polar2_bounds hV T v₀ hτ hsinh (T.uniquePath m w)
  have hdist_eq :
      dist (treeEmbed2 T v₀ τ u) (treeEmbed2 T v₀ τ w) = dist (polar2 r₁ φ₁) (polar2 r₂ φ₂) := by
    rw [treeEmbed2_def, treeEmbed2_def, hp_decomp, hq_decomp, walkFrame_append, walkFrame_append,
      Function.comp_apply, Function.comp_apply, dist_walkFrame, hframe₁, hframe₂]
  rw [hdist_eq, huw_dist, mul_add]
  calc
    dist (polar2 r₁ φ₁) (polar2 r₂ φ₂) ≤ r₁ + r₂ := dist_polar2_le hr₁ hr₂ φ₁ φ₂
    _ ≤ τ * T.walkWeight (T.uniquePath m u) + τ * T.walkWeight (T.uniquePath m w) :=
        add_le_add hhigh₁ hhigh₂
    _ = τ * T.treeDist m u + τ * T.treeDist m w := rfl

/-- Explicit `τ`-independent lower bound
`τ * T.treeDist u w - treeEmbedErrorConst V.card ≤ dist (treeEmbed2 T v₀ τ u) (treeEmbed2 T v₀ τ w)`
for all `u, w : V` when `0 < τ` and `12 * V.card ≤ sinh (τ * minEdgeWeight)`. -/
theorem le_dist_treeEmbed2 {n : ℕ} {V : Finset (EuclideanVec n)}
    (hV : 2 ≤ V.card) (T : LatentTree V) (v₀ : V) {τ : ℝ}
    (hτ : 0 < τ) (hsinh : 12 * (V.card : ℝ) ≤ Real.sinh (τ * T.minEdgeWeight hV))
    (u w : V) :
    τ * T.treeDist u w - treeEmbedErrorConst V.card ≤
      dist (treeEmbed2 T v₀ τ u) (treeEmbed2 T v₀ τ w) := by
  have hN_pos : 0 < V.card := by omega
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  obtain ⟨m, hp_decomp, hq_decomp, huw_dist, hbranch⟩ := lca_structure T v₀ u w
  have hdist_eq :
      dist (treeEmbed2 T v₀ τ u) (treeEmbed2 T v₀ τ w) =
        dist (walkFrame T v₀ τ (T.uniquePath m u) (originPoint 2))
          (walkFrame T v₀ τ (T.uniquePath m w) (originPoint 2)) := by
    rw [treeEmbed2_def, treeEmbed2_def, hp_decomp, hq_decomp, walkFrame_append, walkFrame_append,
      Function.comp_apply, Function.comp_apply, dist_walkFrame]
  rw [hdist_eq]
  by_cases hmu : m = u
  · subst hmu
    rw [T.uniquePath_self, walkFrame_nil, id_eq]
    obtain ⟨r₂, φ₂, hr₂, hframe₂, hlow₂, _, _⟩ :=
      walkFrame_polar2_bounds hV T v₀ hτ hsinh (T.uniquePath m w)
    rw [hframe₂, dist_originPoint_polar2_of_nonneg hr₂]
    have hC_ge := length_mul_log4_le_treeEmbedErrorConst hN_pos (uniquePath_length_le_card T m w)
    rw [LatentTree.treeDist_def]
    linarith
  · by_cases hmw : m = w
    · subst hmw
      rw [T.uniquePath_self, walkFrame_nil, id_eq, dist_comm]
      obtain ⟨r₁, φ₁, hr₁, hframe₁, hlow₁, _, _⟩ :=
        walkFrame_polar2_bounds hV T v₀ hτ hsinh (T.uniquePath m u)
      rw [hframe₁, dist_originPoint_polar2_of_nonneg hr₁]
      have hC_ge :=
        length_mul_log4_le_treeEmbedErrorConst hN_pos (uniquePath_length_le_card T m u)
      rw [T.treeDist_comm u m, LatentTree.treeDist_def]
      linarith
    · obtain ⟨c₁, c₂, h₁, h₂, q₁, q₂, hp_u, hq_w, hc₁, hc₂, hc_ne⟩ := hbranch hmu hmw
      obtain ⟨r₁, φ₁, hr₁, hframe₁, _, hlow₁, _, hφ₁_sub, hφ₁⟩ :=
        walkFrame_cons_polar2_bounds hV T v₀ hτ hsinh h₁ q₁
      obtain ⟨r₂, φ₂, hr₂, hframe₂, _, hlow₂, _, hφ₂_sub, hφ₂⟩ :=
        walkFrame_cons_polar2_bounds hV T v₀ hτ hsinh h₂ q₂
      rw [hp_u, hq_w, hframe₁, hframe₂]
      set α : ℝ := 1 / (4 * Real.pi ^ 2 * (V.card : ℝ) ^ 2)
      have hα_pos : 0 < α := by positivity
      have hcos := one_sub_cos_div_two_ge_of_angles hN_pos
        (childAngle_spacing T v₀ m hc₁ hc₂ hc_ne) hφ₁_sub hφ₂_sub hφ₁ hφ₂
      have hdist_low := le_dist_polar2 (r₁ := r₁) (r₂ := r₂) hα_pos hcos
      have hlog_eq : Real.log (2 / α) = Real.log (8 * Real.pi ^ 2 * (V.card : ℝ) ^ 2) := by
        rw [show 2 / α = 8 * Real.pi ^ 2 * (V.card : ℝ) ^ 2 by
          dsimp only [α]; rw [one_div, div_inv_eq_mul]; ring]
      have hlen₁ : ((.cons h₁ q₁ : T.adj.Walk m u).length : ℝ) ≤ (V.card : ℝ) := by
        rw [← hp_u]; exact_mod_cast uniquePath_length_le_card T m u
      have hlen₂ : ((.cons h₂ q₂ : T.adj.Walk m w).length : ℝ) ≤ (V.card : ℝ) := by
        rw [← hq_w]; exact_mod_cast uniquePath_length_le_card T m w
      have hw₁ : T.walkWeight (.cons h₁ q₁) = T.treeDist m u := by
        rw [← hp_u, LatentTree.treeDist_def]
      have hw₂ : T.walkWeight (.cons h₂ q₂) = T.treeDist m w := by
        rw [← hq_w, LatentTree.treeDist_def]
      have hmul₁ := mul_le_mul_of_nonneg_right hlen₁ hlog4_pos.le
      have hmul₂ := mul_le_mul_of_nonneg_right hlen₂ hlog4_pos.le
      rw [hlog_eq] at hdist_low
      rw [← hw₁, ← hw₂] at huw_dist
      rw [treeEmbedErrorConst, huw_dist, mul_add]
      linarith

/-- Explicit `τ`-independent additive error bound for `treeEmbed2`:
`|dist (treeEmbed2 T v₀ τ u) (treeEmbed2 T v₀ τ w) - τ * d_T(u, w)| ≤ C_T` when `0 < τ` and
`12 * V.card ≤ sinh (τ * minEdgeWeight)`. -/
theorem treeEmbed2_dist_error_le {n : ℕ} {V : Finset (EuclideanVec n)}
    (hV : 2 ≤ V.card) (T : LatentTree V) (v₀ : V) {τ : ℝ}
    (hτ : 0 < τ) (hsinh : 12 * (V.card : ℝ) ≤ Real.sinh (τ * T.minEdgeWeight hV))
    (u w : V) :
    |dist (treeEmbed2 T v₀ τ u) (treeEmbed2 T v₀ τ w) - τ * T.treeDist u w| ≤
      treeEmbedErrorConst V.card := by
  have hup := dist_treeEmbed2_le hV T v₀ hτ hsinh u w
  have hlow := le_dist_treeEmbed2 hV T v₀ hτ hsinh u w
  have hC : 0 ≤ treeEmbedErrorConst V.card := (treeEmbedErrorConst_pos (by omega)).le
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end TreeEmbeddingBounds

/-! ### Curvature rescaling and Lemma 4.2 (`lem:ConstructionEmbeddingAtInfinity`) -/

section Lemma42

private lemma hyperbolicDist_neg_sq {d : ℕ} {τ : ℝ} (hτ : 0 < τ) (x y : Hyperboloid d) :
    hyperbolicDist (-(τ ^ 2)) x y = dist x y / τ := by
  rw [hyperbolicDist_def, neg_neg, Real.sqrt_sq hτ.le, inv_mul_eq_div]

/-- Constructive family of hyperbolic tree embeddings and negative curvatures: for any
`N`-point subset `V ⊂ ℝ^n` with a latent tree `T` of maximum degree `≥ 2`, there exist a curvature
schedule `κ : ℝ → ℝ` and embeddings `fStar : ℝ → ℝ^n → ℍ^d` (`d ≥ 2`) achieving strict
`(1 / λ, λ)` bi-Lipschitz distortion on distinct pairs for every `λ > 1`, with `κ(λ) → -∞` as
`λ → 1⁺`. -/
theorem construction_embedding_at_infinity_family
    {n d N : ℕ} (hd : 2 ≤ d) (hN : 0 < N)
    (V : Finset (EuclideanVec n)) (hV : V.card = N)
    (T : LatentTree V) (hdeg : 2 ≤ T.maxDegree) :
    ∃ (κ : ℝ → ℝ) (fStar : ℝ → EuclideanVec n → Hyperboloid d),
      (∀ lam : ℝ, 1 < lam →
        κ lam < 0 ∧
        (∀ u v : V, u ≠ v →
          (1 / lam) * T.treeDist u v < hyperbolicDist (κ lam) (fStar lam u.1) (fStar lam v.1) ∧
          hyperbolicDist (κ lam) (fStar lam u.1) (fStar lam v.1) < lam * T.treeDist u v) ∧
        (∀ u v : V,
          (1 / lam) * T.treeDist u v ≤ hyperbolicDist (κ lam) (fStar lam u.1) (fStar lam v.1) ∧
          hyperbolicDist (κ lam) (fStar lam u.1) (fStar lam v.1) ≤ lam * T.treeDist u v)) ∧
      Filter.Tendsto κ (nhdsWithin 1 (Set.Ioi 1)) Filter.atBot := by
  classical
  have hV3 : 3 ≤ V.card := T.three_le_card_of_two_le_maxDegree hdeg
  have hV2 : 2 ≤ V.card := by omega
  obtain ⟨v₀_raw, hv₀_mem⟩ := Finset.card_pos.mp (by omega : 0 < V.card)
  let v₀ : V := ⟨v₀_raw, hv₀_mem⟩
  let δ : ℝ := T.minEdgeWeight hV2
  have hδ : 0 < δ := T.minEdgeWeight_pos hV2
  let C : ℝ := treeEmbedErrorConst N
  have hC : 0 < C := treeEmbedErrorConst_pos hN
  let M : ℝ := (12 * (N : ℝ) + C + 1) / δ
  have hM : 0 < M := by positivity
  let τ : ℝ → ℝ := fun lam => M * (lam / (lam - 1))
  let κ : ℝ → ℝ := fun lam => -(τ lam ^ 2)
  let fStar : ℝ → EuclideanVec n → Hyperboloid d := fun lam x =>
    if hx : x ∈ V then embed2ToHyperboloid hd (treeEmbed2 T v₀ (τ lam) ⟨x, hx⟩)
    else originPoint d
  have hMδ : M * δ = 12 * (N : ℝ) + C + 1 := by dsimp only [M]; field_simp [hδ.ne']
  refine ⟨κ, fStar, ?_, ?_⟩
  · intro lam hlam
    have hlam_sub : 0 < lam - 1 := sub_pos.mpr hlam
    have hratio_gt : 1 < lam / (lam - 1) := (one_lt_div hlam_sub).mpr (by linarith)
    have hτ_gt_M : M < τ lam := lt_mul_of_one_lt_right hM hratio_gt
    have hτ_pos : 0 < τ lam := hM.trans hτ_gt_M
    have hκ_neg : κ lam < 0 := neg_neg_of_pos (sq_pos_of_pos hτ_pos)
    have hτδ_ge : 12 * (V.card : ℝ) ≤ τ lam * δ := by
      have h1 := mul_lt_mul_of_pos_right hτ_gt_M hδ
      rw [hV]
      linarith
    have hsinh : 12 * (V.card : ℝ) ≤ Real.sinh (τ lam * T.minEdgeWeight hV2) :=
      hτδ_ge.trans (Real.self_le_sinh_iff.mpr (mul_nonneg hτ_pos.le hδ.le))
    have hstrict : ∀ u v : V, u ≠ v →
        (1 / lam) * T.treeDist u v < hyperbolicDist (κ lam) (fStar lam u.1) (fStar lam v.1) ∧
        hyperbolicDist (κ lam) (fStar lam u.1) (fStar lam v.1) < lam * T.treeDist u v := by
      intro u v huv
      have hu_eq : fStar lam u.1 = embed2ToHyperboloid hd (treeEmbed2 T v₀ (τ lam) u) :=
        dite_eq_left u.2
      have hv_eq : fStar lam v.1 = embed2ToHyperboloid hd (treeEmbed2 T v₀ (τ lam) v) :=
        dite_eq_left v.2
      have hdist_eq :
          hyperbolicDist (κ lam) (fStar lam u.1) (fStar lam v.1) =
            dist (treeEmbed2 T v₀ (τ lam) u) (treeEmbed2 T v₀ (τ lam) v) / τ lam := by
        rw [hu_eq, hv_eq, hyperbolicDist_embed2ToHyperboloid]
        exact hyperbolicDist_neg_sq hτ_pos _ _
      have hd_pos : 0 < T.treeDist u v := T.treeDist_pos_of_ne huv
      have hδ_le : δ ≤ T.treeDist u v := T.minEdgeWeight_le_treeDist hV2 huv
      rw [hdist_eq]
      refine ⟨?_, ?_⟩
      · have hlow := le_dist_treeEmbed2 hV2 T v₀ hτ_pos hsinh u v
        rw [hV] at hlow
        have hCM_lt_δ : C / M < δ :=
          (div_lt_iff₀ hM).mpr (by linarith [(by positivity : (0 : ℝ) ≤ 12 * (N : ℝ))])
        have hmul_lt := mul_lt_mul_of_pos_right (hCM_lt_δ.trans_le hδ_le)
          (by positivity : 0 < (lam - 1) / lam)
        have hC_div_τ : C / τ lam = (C / M) * ((lam - 1) / lam) := by
          dsimp only [τ]; field_simp [hM.ne', hlam_sub.ne', (zero_lt_one.trans hlam).ne']
        have hrhs : T.treeDist u v * ((lam - 1) / lam) =
            T.treeDist u v - (1 / lam) * T.treeDist u v := by
          field_simp [(zero_lt_one.trans hlam).ne']
        have h1 := div_le_div_of_nonneg_right hlow hτ_pos.le
        have h2 : (τ lam * T.treeDist u v - C) / τ lam = T.treeDist u v - C / τ lam := by
          field_simp [hτ_pos.ne']
        linarith
      · have hup := dist_treeEmbed2_le hV2 T v₀ hτ_pos hsinh u v
        have h1 := div_le_div_of_nonneg_right hup hτ_pos.le
        have h2 : (τ lam * T.treeDist u v) / τ lam = T.treeDist u v := by
          field_simp [hτ_pos.ne']
        linarith [lt_mul_of_one_lt_left hd_pos hlam]
    refine ⟨hκ_neg, hstrict, fun u v => ?_⟩
    by_cases huv : u = v
    · subst huv; simp
    · exact ⟨(hstrict u v huv).1.le, (hstrict u v huv).2.le⟩
  · rw [Filter.tendsto_atBot]
    intro B
    rw [nhdsWithin, Filter.eventually_inf_principal, Metric.eventually_nhds_iff]
    refine ⟨min 1 (M ^ 2 / (|B| + 1)), lt_min zero_lt_one (by positivity), ?_⟩
    intro lam hdist hmem
    have hlam : 1 < lam := hmem
    have hlam_sub : 0 < lam - 1 := sub_pos.mpr hlam
    have habs : lam - 1 < min 1 (M ^ 2 / (|B| + 1)) := by
      rwa [Real.dist_eq, abs_of_pos hlam_sub] at hdist
    have hlt_one : lam - 1 < 1 := habs.trans_le (min_le_left _ _)
    have hlt_bound : lam - 1 < M ^ 2 / (|B| + 1) := habs.trans_le (min_le_right _ _)
    have hsq_lt : (lam - 1) ^ 2 < M ^ 2 / (|B| + 1) :=
      (by nlinarith : (lam - 1) ^ 2 ≤ lam - 1).trans_lt hlt_bound
    have hτ_gt : M / (lam - 1) < τ lam := by
      dsimp only [τ]
      rw [show M / (lam - 1) = M * (1 / (lam - 1)) by ring]
      exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hlam hlam_sub) hM
    have hτ_sq : |B| + 1 < τ lam ^ 2 := by
      have h1 := pow_lt_pow_left₀ hτ_gt (by positivity) two_ne_zero
      have h1' : (lam - 1) ^ 2 * (|B| + 1) < M ^ 2 :=
        (lt_div_iff₀ (by positivity : (0 : ℝ) < |B| + 1)).mp hsq_lt
      have h2 : |B| + 1 < M ^ 2 / (lam - 1) ^ 2 :=
        (lt_div_iff₀ (sq_pos_of_pos hlam_sub)).mpr (by linarith)
      rw [div_pow] at h1
      linarith
    have hnegB := neg_le_abs B
    dsimp only [κ]
    linarith

/-- Pointwise existence of arbitrarily low-distortion hyperbolic tree embeddings: for any `λ > 1`,
`N`-point subset `V ⊂ ℝ^n`, and latent tree `T` of maximum degree `≥ 2`, there exist
`fStar : ℝ^n → ℍ^d` (`d ≥ 2`) and `κ < 0` achieving strict `(1 / λ, λ)` bi-Lipschitz distortion
on all distinct vertices `u ≠ v`. -/
theorem construction_embedding_at_infinity
    {n d N : ℕ} (hd : 2 ≤ d) (hN : 0 < N)
    {lam : ℝ} (hlam : 1 < lam)
    (V : Finset (EuclideanVec n)) (hV : V.card = N)
    (T : LatentTree V) (hdeg : 2 ≤ T.maxDegree) :
    ∃ (fStar : EuclideanVec n → Hyperboloid d) (κ : ℝ),
      κ < 0 ∧
      (∀ u v : V, u ≠ v →
        (1 / lam) * T.treeDist u v < hyperbolicDist κ (fStar u.1) (fStar v.1) ∧
        hyperbolicDist κ (fStar u.1) (fStar v.1) < lam * T.treeDist u v) ∧
      (∀ u v : V,
        (1 / lam) * T.treeDist u v ≤ hyperbolicDist κ (fStar u.1) (fStar v.1) ∧
        hyperbolicDist κ (fStar u.1) (fStar v.1) ≤ lam * T.treeDist u v) := by
  obtain ⟨κ, fStar, hfam, _⟩ :=
    construction_embedding_at_infinity_family hd hN V hV T hdeg
  obtain ⟨hκ, hstrict, hnonstrict⟩ := hfam lam hlam
  exact ⟨fStar lam, κ lam, hκ, hstrict, hnonstrict⟩

end Lemma42

end Papers.arxiv_2308_09250

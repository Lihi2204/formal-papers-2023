module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zengle Zhang, Jiazu Zhou, "An affine
   isoperimetric inequality for log-concave functions", arXiv:2310.12413,
   https://arxiv.org/abs/2310.12413, DOI: https://doi.org/10.1016/j.aam.2025.102956. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.LpProjectionBody.Bodies
public import Papers.arxiv_2310_12413.PropertyGauge

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Convex.Gauge.Basic

/-!
# Origin-Centered Simplices, $\mathrm{GL}(n)$ Transitivity, and Exact LYZ Volume Products

This module establishes the geometry and exact Lutwak--Yang--Zhang invariants of origin-centered
simplices in `EuclideanSpace ℝ (Fin n)` required for the equality characterizations of the Main
Theorem and the classical LYZ polar inequality:

- **Canonical centered simplex**: `canonicalCenteredSimplex n` in `EuclideanSpace ℝ (Fin n)`,
  transported from `ConvexBody.centeredSimplex n` via an explicit linear isometry equivalence
  `zeroSumIso n`, with origin-interior membership, `IsCenteredSimplex` proof, exact volume
  $\sqrt{n + 1} / n!$, and polar-body identity $\Delta_c^\circ = -(n + 1) \Delta_c$.
- **$\mathrm{GL}(n)$ transitivity and polar invariance**: any two origin-centered simplices in
  $\mathbb{R}^n$ are related by a linear equivalence $T \in \mathrm{GL}(n)$
  (`exists_linearEquiv_of_isCenteredSimplex`), every origin-centered simplex contains $0$ in its
  interior (`zero_mem_interior_of_isCenteredSimplex`), and $K^\circ$ is an origin-centered simplex
  iff $K$ is (`isCenteredSimplex_polarBody_iff`).
- **Exact LYZ volume products**: for every origin-centered simplex $K \subset \mathbb{R}^n$
  ($n \ge 1$), both the functional product $|K_{e^{-1}}(f^\circ)| \, J(\Gamma_{-2} f)$ for
  $f(x) = e^{-\|x\|_K + 1}$ (`volume_polar_mul_totalMass_lyz_of_isCenteredSimplex`) and the
  classical LYZ polar product $|K^\circ| \, |\Gamma_{-2} K|$
  (`lyz_polar_volume_product_of_isCenteredSimplex`) attain the exact sharp lower bounds.
- **Regular centered simplex from an orthonormal frame on $S^n$**: given an orthonormal family
  $u_0, \dots, u_n \in S^n$ with $(u_j)_{n+1} = (n + 1)^{-1/2}$, the scaled horizontal projections
  $w_j = \frac{2}{n}\sqrt{n + 1} \, \pi_{\mathbb{R}^n}(u_j)$ span an origin-centered simplex
  `orthonormalSimplexBody` of volume $(2/n)^n (n + 1)^{(n+1)/2} / n!$
  (`isCenteredSimplex_orthonormalSimplexBody`, `volume_real_orthonormalSimplexBody`).

## Main declarations

- `Papers.arxiv_2310_12413.canonicalCenteredSimplex`,
  `Papers.arxiv_2310_12413.isCenteredSimplex_canonicalCenteredSimplex`
- `Papers.arxiv_2310_12413.exists_linearEquiv_of_isCenteredSimplex`,
  `Papers.arxiv_2310_12413.zero_mem_interior_of_isCenteredSimplex`,
  `Papers.arxiv_2310_12413.isCenteredSimplex_polarBody_iff`
- `Papers.arxiv_2310_12413.volume_polar_mul_totalMass_lyz_of_isCenteredSimplex`,
  `Papers.arxiv_2310_12413.lyz_polar_volume_product_of_isCenteredSimplex`
- `Papers.arxiv_2310_12413.orthonormalSimplexBody`,
  `Papers.arxiv_2310_12413.isCenteredSimplex_orthonormalSimplexBody`,
  `Papers.arxiv_2310_12413.volume_real_orthonormalSimplexBody`

## Source correspondence

Corresponds to `Functional-LYZ-Inequality.tex` (`arXiv:2310.12413`), Section 1 (`L111--117`,
`L140--156`) and Section 5 (`L863--931`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_12413

open Bornology Filter MeasureTheory Metric Module PaperLib Set TopologicalSpace
open scoped BigOperators ENNReal Gradient InnerProductSpace Matrix Pointwise RealInnerProductSpace
  Topology

/-! ### 1. Canonical centered simplex in `EuclideanSpace ℝ (Fin n)` -/

/-- Linear isometry equivalence identifying `ConvexBody.zeroSumSubspace (n + 1)` with
`EuclideanSpace ℝ (Fin n)`. -/
def zeroSumIso (n : ℕ) :
    ConvexBody.zeroSumSubspace (n + 1) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  ((stdOrthonormalBasis ℝ (ConvexBody.zeroSumSubspace (n + 1))).reindex
    (finCongr (ConvexBody.finrank_zeroSumSubspace n))).repr

/-- The $j$-th vertex $v_j = e_j - \frac{1}{n + 1} \mathbf{1}$ of `ConvexBody.centeredSimplex n`
in `ConvexBody.zeroSumSubspace (n + 1)`. -/
def zeroSumVertex (n : ℕ) (j : Fin (n + 1)) : ConvexBody.zeroSumSubspace (n + 1) :=
  ⟨EuclideanSpace.single j (1 : ℝ) -
      (1 / ((n : ℝ) + 1)) • WithLp.toLp 2 (fun _ : Fin (n + 1) ↦ (1 : ℝ)), by
    rw [ConvexBody.mem_zeroSumSubspace]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hsingle : ∑ k : Fin (n + 1), (EuclideanSpace.single j (1 : ℝ)) k = 1 := by
      rw [Finset.sum_eq_single j] <;> simp +contextual
    rw [hsingle]
    change (1 : ℝ) - ((n + 1 : ℕ) : ℝ) * (1 / ((n : ℝ) + 1)) = 0
    rw [Nat.cast_add, Nat.cast_one]
    field_simp
    ring⟩

private lemma coe_sum_zeroSumSubspace {ι : Type*} {m : ℕ} (s : Finset ι)
    (f : ι → ConvexBody.zeroSumSubspace m) (k : Fin m) :
    ((∑ j ∈ s, f j : ConvexBody.zeroSumSubspace m) : EuclideanSpace ℝ (Fin m)) k =
      ∑ j ∈ s, (f j : EuclideanSpace ℝ (Fin m)) k := by
  change ((ConvexBody.zeroSumSubspace m).subtype (∑ j ∈ s, f j)).ofLp k = _
  rw [map_sum, WithLp.ofLp_sum, Finset.sum_apply]
  rfl

private lemma coe_zeroSumVertex_apply (n : ℕ) (j k : Fin (n + 1)) :
    (zeroSumVertex n j : EuclideanSpace ℝ (Fin (n + 1))) k =
      (if k = j then (1 : ℝ) else 0) - 1 / ((n : ℝ) + 1) := by
  by_cases hkj : k = j <;> simp [zeroSumVertex, hkj]

private lemma inner_zeroSumVertex_left (n : ℕ) (j : Fin (n + 1))
    (a : ConvexBody.zeroSumSubspace (n + 1)) :
    ⟪zeroSumVertex n j, a⟫ = (a : EuclideanSpace ℝ (Fin (n + 1))) j := by
  change ⟪(zeroSumVertex n j : EuclideanSpace ℝ (Fin (n + 1))),
    (a : EuclideanSpace ℝ (Fin (n + 1)))⟫ = _
  simp only [zeroSumVertex, inner_sub_left, real_inner_smul_left,
    EuclideanSpace.inner_single_left, conj_trivial, one_mul]
  have hone : ⟪WithLp.toLp 2 (fun _ : Fin (n + 1) ↦ (1 : ℝ)),
      (a : EuclideanSpace ℝ (Fin (n + 1)))⟫ = 0 := by
    rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simpa using ConvexBody.mem_zeroSumSubspace.mp a.2
  rw [hone, mul_zero, sub_zero]

private lemma inner_zeroSumVertex_self (n : ℕ) (j k : Fin (n + 1)) :
    ⟪zeroSumVertex n j, zeroSumVertex n k⟫ =
      (if j = k then (1 : ℝ) else 0) - 1 / ((n : ℝ) + 1) := by
  rw [inner_zeroSumVertex_left, coe_zeroSumVertex_apply]

private lemma sum_zeroSumVertex (n : ℕ) :
    ∑ j : Fin (n + 1), zeroSumVertex n j = 0 := by
  apply Subtype.ext; ext k
  change ((∑ j : Fin (n + 1), zeroSumVertex n j : ConvexBody.zeroSumSubspace (n + 1)) :
    EuclideanSpace ℝ (Fin (n + 1))) k = 0
  rw [coe_sum_zeroSumSubspace]; simp_rw [coe_zeroSumVertex_apply]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq Finset.univ k (fun _ ↦ (1 : ℝ))]
  simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  field_simp; ring

private lemma centeredSimplex_eq_convexHull_range (n : ℕ) :
    (ConvexBody.centeredSimplex n : Set (ConvexBody.zeroSumSubspace (n + 1))) =
      convexHull ℝ (Set.range (zeroSumVertex n)) := by
  refine Subset.antisymm ?_ (convexHull_min ?_ (ConvexBody.centeredSimplex n).convex)
  · intro a ha
    have hw_nn : ∀ j : Fin (n + 1),
        0 ≤ (a : EuclideanSpace ℝ (Fin (n + 1))) j + 1 / ((n : ℝ) + 1) := fun j ↦ by
      linarith [ConvexBody.mem_centeredSimplex.mp ha j]
    have hw_sum : ∑ j : Fin (n + 1),
        ((a : EuclideanSpace ℝ (Fin (n + 1))) j + 1 / ((n : ℝ) + 1)) = 1 := by
      rw [Finset.sum_add_distrib, ConvexBody.mem_zeroSumSubspace.mp a.2, zero_add,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
        Nat.cast_one]
      field_simp
    have ha_comb : ∑ j : Fin (n + 1),
        ((a : EuclideanSpace ℝ (Fin (n + 1))) j + 1 / ((n : ℝ) + 1)) • zeroSumVertex n j = a := by
      apply Subtype.ext
      ext k
      change ((∑ j : Fin (n + 1),
          ((a : EuclideanSpace ℝ (Fin (n + 1))) j + 1 / ((n : ℝ) + 1)) • zeroSumVertex n j :
          ConvexBody.zeroSumSubspace (n + 1)) : EuclideanSpace ℝ (Fin (n + 1))) k =
        (a : EuclideanSpace ℝ (Fin (n + 1))) k
      rw [coe_sum_zeroSumSubspace]
      simp only [SetLike.val_smul, PiLp.smul_apply, smul_eq_mul, coe_zeroSumVertex_apply]
      simp_rw [mul_sub, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hw_sum, one_mul,
        Finset.sum_ite_eq Finset.univ k]
      simp only [Finset.mem_univ, ↓reduceIte]
      ring
    rw [← ha_comb]
    have hcm : Finset.univ.centerMass
        (fun j : Fin (n + 1) ↦ (a : EuclideanSpace ℝ (Fin (n + 1))) j + 1 / ((n : ℝ) + 1))
        (zeroSumVertex n) ∈ convexHull ℝ (Set.range (zeroSumVertex n)) :=
      Finset.centerMass_mem_convexHull Finset.univ (fun j _ ↦ hw_nn j)
        (by rw [hw_sum]; exact zero_lt_one) (fun j _ ↦ mem_range_self j)
    rw [Finset.centerMass, hw_sum, inv_one, one_smul] at hcm
    exact hcm
  · rintro _ ⟨j, rfl⟩
    change zeroSumVertex n j ∈ ConvexBody.centeredSimplex n
    rw [ConvexBody.mem_centeredSimplex]
    intro k
    rw [coe_zeroSumVertex_apply]
    by_cases hkj : k = j <;> simp [hkj]

/-- **Canonical origin-centered simplex** in `EuclideanSpace ℝ (Fin n)`, defined as the isometric
image of `ConvexBody.centeredSimplex n`. -/
def canonicalCenteredSimplex (n : ℕ) : ConvexBody (EuclideanSpace ℝ (Fin n)) :=
  (ConvexBody.centeredSimplex n).map
    (zeroSumIso n).toLinearEquiv.toLinearMap.toContinuousLinearMap

@[simp]
theorem coe_canonicalCenteredSimplex (n : ℕ) :
    (canonicalCenteredSimplex n : Set (EuclideanSpace ℝ (Fin n))) =
      zeroSumIso n '' (ConvexBody.centeredSimplex n : Set _) := by
  rw [canonicalCenteredSimplex, ConvexBody.coe_map]
  rfl

/-- The $j$-th vertex of `canonicalCenteredSimplex n` in `EuclideanSpace ℝ (Fin n)`. -/
def canonicalSimplexVertex (n : ℕ) (j : Fin (n + 1)) : EuclideanSpace ℝ (Fin n) :=
  zeroSumIso n (zeroSumVertex n j)

/-- Convex-hull representation of `canonicalCenteredSimplex n`. -/
theorem canonicalCenteredSimplex_eq_convexHull (n : ℕ) :
    (canonicalCenteredSimplex n : Set (EuclideanSpace ℝ (Fin n))) =
      convexHull ℝ (Set.range (canonicalSimplexVertex n)) := by
  rw [coe_canonicalCenteredSimplex, centeredSimplex_eq_convexHull_range]
  have himg := (zeroSumIso n).toLinearMap.image_convexHull (Set.range (zeroSumVertex n))
  change (zeroSumIso n).toLinearMap '' convexHull ℝ (Set.range (zeroSumVertex n)) = _
  rw [himg, ← Set.range_comp]
  rfl

/-- The origin lies in the interior of `canonicalCenteredSimplex n`. -/
theorem zero_mem_interior_canonicalCenteredSimplex (n : ℕ) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈
      interior (canonicalCenteredSimplex n : Set (EuclideanSpace ℝ (Fin n))) := by
  rw [coe_canonicalCenteredSimplex]
  have h0 : (0 : EuclideanSpace ℝ (Fin n)) = (zeroSumIso n).toHomeomorph 0 := by simp
  rw [h0]
  change (zeroSumIso n).toHomeomorph 0 ∈
    interior ((zeroSumIso n).toHomeomorph '' (ConvexBody.centeredSimplex n : Set _))
  rw [← (zeroSumIso n).toHomeomorph.image_interior]
  exact mem_image_of_mem _ (ConvexBody.zero_mem_interior_centeredSimplex n)

/-- Exact volume of `canonicalCenteredSimplex n`: $\sqrt{n + 1} / n!$. -/
theorem volume_real_canonicalCenteredSimplex (n : ℕ) :
    volume.real (canonicalCenteredSimplex n : Set (EuclideanSpace ℝ (Fin n))) =
      Real.sqrt ((n : ℝ) + 1) / (n.factorial : ℝ) := by
  rw [coe_canonicalCenteredSimplex, measureReal_def]
  have hpre : (zeroSumIso n).symm ⁻¹' (ConvexBody.centeredSimplex n : Set _) =
      zeroSumIso n '' (ConvexBody.centeredSimplex n : Set _) := by
    ext x
    simp only [mem_preimage, mem_image]
    exact ⟨fun hx ↦ ⟨(zeroSumIso n).symm x, hx, (zeroSumIso n).apply_symm_apply x⟩,
      by rintro ⟨a, ha, rfl⟩; simpa using ha⟩
  rw [← hpre, (zeroSumIso n).symm.measurePreserving.measure_preimage
    (ConvexBody.centeredSimplex n).isClosed.measurableSet.nullMeasurableSet,
    ← measureReal_def, ConvexBody.volume_real_centeredSimplex n]

/-- `canonicalCenteredSimplex n` is an origin-centered simplex (`IsCenteredSimplex`). -/
theorem isCenteredSimplex_canonicalCenteredSimplex (n : ℕ) :
    IsCenteredSimplex (canonicalCenteredSimplex n) := by
  have hp_aff : AffineIndependent ℝ (canonicalSimplexVertex n) := by
    intro s w hw hsum i hi
    rw [s.weightedVSub_eq_linear_combination hw] at hsum
    have h0 : ∑ j ∈ s, w j • zeroSumVertex n j = 0 := by
      apply (zeroSumIso n).injective
      rw [map_zero, map_sum]
      simpa [canonicalSimplexVertex] using hsum
    have hval := congrArg (fun z : ConvexBody.zeroSumSubspace (n + 1) ↦
      (z : EuclideanSpace ℝ (Fin (n + 1))) i) h0
    rw [coe_sum_zeroSumSubspace, ZeroMemClass.coe_zero, PiLp.zero_apply] at hval
    simp only [SetLike.val_smul, PiLp.smul_apply, smul_eq_mul, coe_zeroSumVertex_apply,
      mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw, zero_mul, sub_zero] at hval
    rw [Finset.sum_eq_single i] at hval
    · simpa using hval
    · intro j _ hji; simp [Ne.symm hji]
    · intro hni; exact absurd hi hni
  have hrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) + 1 = n + 1 :=
    congrArg (· + 1) finrank_euclideanSpace_fin
  let s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n))
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨fun i ↦ canonicalSimplexVertex n (Fin.cast hrank i),
      hp_aff.comp_embedding (finCongr hrank).toEmbedding⟩
  have hclosed : (canonicalCenteredSimplex n : Set _) = s.closedSimplex := by
    rw [canonicalCenteredSimplex_eq_convexHull, Affine.Simplex.closedSimplex_def]
    congr 1
    ext x
    simp only [mem_range, s]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨Fin.cast hrank.symm j, by simpa using hj⟩,
      fun ⟨i, hi⟩ ↦ ⟨Fin.cast hrank i, hi⟩⟩
  rw [isCenteredSimplex_iff]
  refine ⟨⟨inferInstance, s, hclosed⟩, ?_⟩
  rw [hclosed, Convex.barycenter_closedSimplex s]
  have hsum_pts : ∑ i, s.points i = 0 := by
    have hbij : ∑ i, canonicalSimplexVertex n (Fin.cast hrank i) =
        ∑ j : Fin (n + 1), canonicalSimplexVertex n j :=
      (finCongr hrank).sum_comp (canonicalSimplexVertex n)
    change ∑ i, canonicalSimplexVertex n (Fin.cast hrank i) = 0
    rw [hbij]
    simp only [canonicalSimplexVertex, ← map_sum, sum_zeroSumVertex, map_zero]
  rw [hsum_pts, smul_zero]

/-! ### 2. $\mathrm{GL}(n)$ transitivity and polar duality for `IsCenteredSimplex` -/

/-- `IsCenteredSimplex` is invariant under every $T \in \mathrm{GL}(n)$. -/
theorem isCenteredSimplex_mapLinearEquiv_iff {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    IsCenteredSimplex (mapLinearEquiv T K) ↔ IsCenteredSimplex K := by
  rw [isCenteredSimplex_iff, isCenteredSimplex_iff, coe_mapLinearEquiv,
    Convex.isSimplex_image_linearEquiv, Convex.barycenter_image_linearEquiv]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, T.injective (h2.trans (map_zero T).symm)⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, by rw [h2, map_zero]⟩⟩

private lemma basis_of_centeredSimplex_points {n : ℕ}
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n))
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))))
    (hsum : ∑ i, s.points i = 0) :
    LinearIndependent ℝ
      (fun j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) ↦ s.points j.succ) := by
  let d := Module.finrank ℝ (EuclideanSpace ℝ (Fin n))
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  let C : ℝ := ∑ k : Fin d, c k
  let μ : ℝ := C / ((d : ℝ) + 1)
  let w : Fin (d + 1) → ℝ := Fin.cases (-μ) (fun k ↦ c k - μ)
  have hw0 : ∑ i : Fin (d + 1), w i = 0 := by
    rw [Fin.sum_univ_succ]
    simp only [w, Fin.cases_zero, Fin.cases_succ, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp [C, μ]
    field_simp [show (d : ℝ) + 1 ≠ 0 by positivity]
    ring
  have hw_comb : Finset.univ.weightedVSub s.points w = 0 := by
    rw [Finset.univ.weightedVSub_eq_linear_combination hw0]
    have hsplit : ∑ i : Fin (d + 1), w i • s.points i =
        (∑ k : Fin d, c k • s.points k.succ) - μ • ∑ i : Fin (d + 1), s.points i := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ (fun i ↦ s.points i), smul_add]
      simp only [w, Fin.cases_zero, Fin.cases_succ, sub_smul, Finset.sum_sub_distrib,
        ← Finset.smul_sum, neg_smul]
      abel
    rw [hsplit, hc, hsum, smul_zero, sub_zero]
  have hall := s.independent Finset.univ w hw0 hw_comb
  have hw_zero := hall 0 (Finset.mem_univ 0)
  have hμ0 : μ = 0 := by simpa [w] using hw_zero
  have hw_j := hall j.succ (Finset.mem_univ j.succ)
  simpa [w, hμ0] using hw_j

/-- **$\mathrm{GL}(n)$ transitivity on origin-centered simplices**: for any two origin-centered
simplices $K_1, K_2 \subseteq \mathbb{R}^n$, there exists $T \in \mathrm{GL}(n)$ such that
$K_2 = T(K_1)$. -/
theorem exists_linearEquiv_of_isCenteredSimplex {n : ℕ}
    {K₁ K₂ : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hK₁ : IsCenteredSimplex K₁) (hK₂ : IsCenteredSimplex K₂) :
    ∃ T : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n),
      K₂ = mapLinearEquiv T K₁ := by
  cases n with
  | zero =>
    refine ⟨LinearEquiv.refl ℝ _, ?_⟩
    apply ConvexBody.ext
    obtain ⟨x₁, hx₁⟩ := K₁.nonempty
    obtain ⟨x₂, hx₂⟩ := K₂.nonempty
    ext x
    rw [coe_mapLinearEquiv, Subsingleton.elim x x₂]
    exact ⟨fun _ ↦ ⟨x₁, hx₁, Subsingleton.elim _ _⟩, fun _ ↦ hx₂⟩
  | succ m =>
    let E := EuclideanSpace ℝ (Fin (m + 1))
    let d := Module.finrank ℝ E
    have : Nonempty (Fin d) := by
      dsimp [d, E]; rw [finrank_euclideanSpace_fin]; exact ⟨⟨0, Nat.succ_pos m⟩⟩
    rw [isCenteredSimplex_iff] at hK₁ hK₂
    obtain ⟨⟨_, s₁, hK₁_eq⟩, hbar₁⟩ := hK₁
    obtain ⟨⟨_, s₂, hK₂_eq⟩, hbar₂⟩ := hK₂
    rw [hK₁_eq, Convex.barycenter_closedSimplex s₁] at hbar₁
    rw [hK₂_eq, Convex.barycenter_closedSimplex s₂] at hbar₂
    have hd1_ne : ((d : ℝ) + 1)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
    have hsum₁ : ∑ i : Fin (d + 1), s₁.points i = 0 :=
      (smul_eq_zero.mp hbar₁).resolve_left hd1_ne
    have hsum₂ : ∑ i : Fin (d + 1), s₂.points i = 0 :=
      (smul_eq_zero.mp hbar₂).resolve_left hd1_ne
    let B₁ : Module.Basis (Fin d) ℝ E :=
      basisOfLinearIndependentOfCardEqFinrank (basis_of_centeredSimplex_points s₁ hsum₁)
        (Fintype.card_fin d)
    let B₂ : Module.Basis (Fin d) ℝ E :=
      basisOfLinearIndependentOfCardEqFinrank (basis_of_centeredSimplex_points s₂ hsum₂)
        (Fintype.card_fin d)
    let T : E ≃ₗ[ℝ] E := B₁.equiv B₂ (Equiv.refl (Fin d))
    have hT_succ : ∀ j : Fin d, T (s₁.points j.succ) = s₂.points j.succ := fun j ↦ by
      have hb₁ : B₁ j = s₁.points j.succ := by simp [B₁]
      have hb₂ : B₂ j = s₂.points j.succ := by simp [B₂]
      rw [← hb₁, ← hb₂]
      simp [T]
    have hT_pts : ∀ i : Fin (d + 1), T (s₁.points i) = s₂.points i := by
      refine Fin.cases ?_ hT_succ
      have h0₁ : s₁.points 0 = -∑ j : Fin d, s₁.points j.succ :=
        eq_neg_of_add_eq_zero_left (Fin.sum_univ_succ s₁.points ▸ hsum₁)
      have h0₂ : s₂.points 0 = -∑ j : Fin d, s₂.points j.succ :=
        eq_neg_of_add_eq_zero_left (Fin.sum_univ_succ s₂.points ▸ hsum₂)
      rw [h0₁, h0₂, map_neg, map_sum]
      simp_rw [hT_succ]
    refine ⟨T, ?_⟩
    apply ConvexBody.ext; ext x
    change x ∈ (K₂ : Set E) ↔ x ∈ (mapLinearEquiv T K₁ : Set E)
    rw [coe_mapLinearEquiv, hK₁_eq, hK₂_eq, Affine.Simplex.closedSimplex_def,
      Affine.Simplex.closedSimplex_def]
    have himg := T.toLinearMap.image_convexHull (Set.range s₁.points)
    have hrange : (T : E → E) '' Set.range s₁.points = Set.range s₂.points := by
      rw [← Set.range_comp]
      congr 1
      funext i
      exact hT_pts i
    change x ∈ convexHull ℝ (Set.range s₂.points) ↔
      x ∈ (T.toLinearMap : E → E) '' convexHull ℝ (Set.range s₁.points)
    rw [himg]
    change x ∈ convexHull ℝ (Set.range s₂.points) ↔
      x ∈ convexHull ℝ ((T : E → E) '' Set.range s₁.points)
    rw [hrange]

/-- Every origin-centered simplex $K \subseteq \mathbb{R}^n$ contains $0$ in its interior. -/
theorem zero_mem_interior_of_isCenteredSimplex {n : ℕ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin n))} (hK : IsCenteredSimplex K) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))) := by
  obtain ⟨T, rfl⟩ :=
    exists_linearEquiv_of_isCenteredSimplex (isCenteredSimplex_canonicalCenteredSimplex n) hK
  exact zero_mem_interior_mapLinearEquiv T (zero_mem_interior_canonicalCenteredSimplex n)

/-- Polar body of `canonicalCenteredSimplex n`:
$(\Delta_c^n)^\circ = -(n + 1) \Delta_c^n$. -/
theorem polarBody_canonicalCenteredSimplex (n : ℕ) :
    (canonicalCenteredSimplex n).polarBody (zero_mem_interior_canonicalCenteredSimplex n) =
      mapLinearEquiv
        (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin n)) (-((n : ℝ) + 1))
          (neg_ne_zero.mpr (by positivity)))
        (canonicalCenteredSimplex n) := by
  set N : ℝ := (n : ℝ) + 1
  have hN_pos : 0 < N := by positivity
  apply ConvexBody.ext; ext z
  change z ∈ ((canonicalCenteredSimplex n).polarBody _) ↔
    z ∈ (mapLinearEquiv _ (canonicalCenteredSimplex n) : Set _)
  rw [ConvexBody.mem_polarBody, coe_mapLinearEquiv]
  constructor
  · intro hz
    let a : ConvexBody.zeroSumSubspace (n + 1) := (-N⁻¹) • (zeroSumIso n).symm z
    have ha_mem : a ∈ ConvexBody.centeredSimplex n := by
      rw [ConvexBody.mem_centeredSimplex]
      intro j
      have hv_mem : canonicalSimplexVertex n j ∈ canonicalCenteredSimplex n := by
        change canonicalSimplexVertex n j ∈ (canonicalCenteredSimplex n : Set _)
        rw [canonicalCenteredSimplex_eq_convexHull]
        exact subset_convexHull ℝ _ (mem_range_self j)
      have hj_le := hz _ hv_mem
      have hinner : ⟪canonicalSimplexVertex n j, z⟫ =
          ((zeroSumIso n).symm z : EuclideanSpace ℝ (Fin (n + 1))) j := by
        rw [canonicalSimplexVertex, (zeroSumIso n).inner_map_eq_flip, inner_zeroSumVertex_left]
      rw [hinner] at hj_le
      have ha_j : (a : EuclideanSpace ℝ (Fin (n + 1))) j =
          -N⁻¹ * ((zeroSumIso n).symm z : EuclideanSpace ℝ (Fin (n + 1))) j := by
        simp [a]
      rw [ha_j, one_div]
      nlinarith [inv_pos.mpr hN_pos]
    refine ⟨zeroSumIso n a, ?_, ?_⟩
    · rw [coe_canonicalCenteredSimplex]
      exact mem_image_of_mem _ ha_mem
    · dsimp [a]
      rw [map_smul, LinearEquiv.smulOfNeZero_apply, (zeroSumIso n).apply_symm_apply, smul_smul,
        neg_mul_neg, mul_inv_cancel₀ hN_pos.ne', one_smul]
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨a, ha_mem, rfl⟩ : ∃ a ∈ ConvexBody.centeredSimplex n, zeroSumIso n a = w := by
      rwa [coe_canonicalCenteredSimplex] at hw
    intro x hx
    change x ∈ (canonicalCenteredSimplex n : Set _) at hx
    rw [canonicalCenteredSimplex_eq_convexHull] at hx
    have hclosed_half : Convex ℝ
        {u : EuclideanSpace ℝ (Fin n) |
          ⟪u, (LinearEquiv.smulOfNeZero ℝ _ (-N) (neg_ne_zero.mpr hN_pos.ne'))
            (zeroSumIso n a)⟫ ≤ 1} := by
      intro u₁ hu₁ u₂ hu₂ c₁ c₂ hc₁ hc₂ hc₁₂
      change ⟪c₁ • u₁ + c₂ • u₂, _⟫ ≤ 1
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      calc c₁ * ⟪u₁, _⟫ + c₂ * ⟪u₂, _⟫ ≤ c₁ * 1 + c₂ * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left hu₁ hc₁) (mul_le_mul_of_nonneg_left hu₂ hc₂)
        _ = 1 := by linarith
    refine convexHull_min (fun u hu ↦ ?_) hclosed_half hx
    obtain ⟨j, rfl⟩ := hu
    change ⟪zeroSumIso n (zeroSumVertex n j), (-N) • zeroSumIso n a⟫ ≤ 1
    rw [real_inner_smul_right, (zeroSumIso n).inner_map_map, inner_zeroSumVertex_left]
    have haj := ConvexBody.mem_centeredSimplex.mp ha_mem j
    dsimp [N] at haj ⊢
    have hmul := mul_le_mul_of_nonneg_left (neg_le_neg haj) hN_pos.le
    have h1 : N * -(-(1 / N)) = 1 := by rw [neg_neg]; field_simp [hN_pos.ne']
    linarith

/-- Volume of $(\Delta_c^n)^\circ$: $(n + 1)^{n + 1/2} / n!$ (`= (n + 1)^n * \sqrt{n + 1} / n!`). -/
theorem volume_real_polarBody_canonicalCenteredSimplex (n : ℕ) :
    volume.real ((canonicalCenteredSimplex n).polarBody
      (zero_mem_interior_canonicalCenteredSimplex n) : Set (EuclideanSpace ℝ (Fin n))) =
      ((n : ℝ) + 1) ^ n * (Real.sqrt ((n : ℝ) + 1) / (n.factorial : ℝ)) := by
  set N : ℝ := (n : ℝ) + 1
  have hN_pos : 0 < N := by positivity
  rw [polarBody_canonicalCenteredSimplex, coe_mapLinearEquiv]
  have himg : ((LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin n)) (-N)
      (neg_ne_zero.mpr hN_pos.ne') : _ → _) '' (canonicalCenteredSimplex n : Set _)) =
      (-N) • (canonicalCenteredSimplex n : Set _) := by
    ext z
    simp only [mem_image, LinearEquiv.smulOfNeZero_apply, mem_smul_set]
  rw [himg, measureReal_def, Measure.addHaar_smul volume (-N), finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ← measureReal_def, volume_real_canonicalCenteredSimplex,
    abs_pow, abs_neg, abs_of_pos hN_pos, ENNReal.toReal_ofReal (pow_nonneg hN_pos.le n)]

/-- For any origin-interior convex body $K \in \mathcal{K}_o^n$, its polar body $K^\circ$ is an
origin-centered simplex if and only if $K$ is an origin-centered simplex. -/
theorem isCenteredSimplex_polarBody_iff {n : ℕ}
    (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (hK : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n)))) :
    IsCenteredSimplex (K.polarBody hK) ↔ IsCenteredSimplex K := by
  have forward : ∀ (L : ConvexBody (EuclideanSpace ℝ (Fin n)))
      (hL : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (L : Set (EuclideanSpace ℝ (Fin n)))),
      IsCenteredSimplex L → IsCenteredSimplex (L.polarBody hL) := by
    intro L hL hLs
    obtain ⟨T, hTL⟩ :=
      exists_linearEquiv_of_isCenteredSimplex (isCenteredSimplex_canonicalCenteredSimplex n) hLs
    have hpol_eq : L.polarBody hL =
        mapLinearEquiv (invAdjointEquiv T)
          ((canonicalCenteredSimplex n).polarBody
            (zero_mem_interior_canonicalCenteredSimplex n)) := by
      apply ConvexBody.ext; ext z
      have h1 := polarBody_mapLinearEquiv T (canonicalCenteredSimplex n)
        (zero_mem_interior_canonicalCenteredSimplex n)
      have hL_coe : (L : Set (EuclideanSpace ℝ (Fin n))) =
          (mapLinearEquiv T (canonicalCenteredSimplex n) : Set (EuclideanSpace ℝ (Fin n))) :=
        congrArg SetLike.coe hTL
      change z ∈ L.polarBody hL ↔ z ∈ mapLinearEquiv _ _
      rw [← h1, ConvexBody.mem_polarBody, ConvexBody.mem_polarBody]
      exact ⟨fun hz x hx ↦ hz x (by change x ∈ (L : Set _); rwa [hL_coe]),
        fun hz x hx ↦ hz x (by change x ∈ (mapLinearEquiv T _ : Set _); rwa [← hL_coe])⟩
    rw [hpol_eq, isCenteredSimplex_mapLinearEquiv_iff, polarBody_canonicalCenteredSimplex,
      isCenteredSimplex_mapLinearEquiv_iff]
    exact isCenteredSimplex_canonicalCenteredSimplex n
  refine ⟨fun hpol ↦ ?_, forward K hK⟩
  have hbipolar := K.polarBody_polarBody hK
  rw [← hbipolar]
  exact forward (K.polarBody hK) (K.zero_mem_interior_polarBody hK) hpol

/-! ### 3. Exact LYZ invariants of origin-centered simplices -/

/-- Dual vertex $q_j = -(n + 1) p_j$ of $(\Delta_c^n)^\circ$. -/
private def canonicalPolarVertex (n : ℕ) (j : Fin (n + 1)) : EuclideanSpace ℝ (Fin n) :=
  (-((n : ℝ) + 1)) • canonicalSimplexVertex n j

private lemma norm_sq_canonicalPolarVertex {n : ℕ} (j : Fin (n + 1)) :
    ‖canonicalPolarVertex n j‖ ^ 2 = (n : ℝ) * ((n : ℝ) + 1) := by
  set N : ℝ := (n : ℝ) + 1
  have hN_pos : 0 < N := by positivity
  rw [canonicalPolarVertex, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hN_pos, mul_pow,
    canonicalSimplexVertex, LinearIsometryEquiv.norm_map, ← real_inner_self_eq_norm_sq,
    inner_zeroSumVertex_self]
  simp only [↓reduceIte]
  dsimp [N]
  field_simp [hN_pos.ne']
  ring

private lemma gauge_canonicalCenteredSimplex_eq_sup {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    gauge (canonicalCenteredSimplex n : Set _) x =
      Finset.univ.sup' Finset.univ_nonempty (fun j : Fin (n + 1) ↦
        ⟪canonicalPolarVertex n j, x⟫) := by
  let h0 := zero_mem_interior_canonicalCenteredSimplex n
  rw [(canonicalCenteredSimplex n).gauge_eq_innerSupportFun_polarBody h0]
  have hpol_hull : ((canonicalCenteredSimplex n).polarBody h0 : Set _) =
      convexHull ℝ (Set.range (canonicalPolarVertex n)) := by
    rw [polarBody_canonicalCenteredSimplex, coe_mapLinearEquiv,
      canonicalCenteredSimplex_eq_convexHull]
    set S := LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin n)) (-((n : ℝ) + 1))
      (neg_ne_zero.mpr (by positivity))
    have himg := S.toAffineEquiv.toAffineMap.image_convexHull
      (Set.range (canonicalSimplexVertex n))
    change (S.toAffineEquiv.toAffineMap : _ → _) ''
      convexHull ℝ (Set.range (canonicalSimplexVertex n)) = _
    rw [himg, ← Set.range_comp]
    rfl
  refine le_antisymm ?_ ?_
  · refine ((canonicalCenteredSimplex n).polarBody h0).innerSupportFun_le_iff.mpr fun z hz ↦ ?_
    change z ∈ ((canonicalCenteredSimplex n).polarBody h0 : Set _) at hz
    rw [hpol_hull] at hz
    set M := Finset.univ.sup' Finset.univ_nonempty
      (fun j : Fin (n + 1) ↦ ⟪canonicalPolarVertex n j, x⟫)
    have hconv_M : Convex ℝ {u : EuclideanSpace ℝ (Fin n) | ⟪u, x⟫ ≤ M} := by
      intro u₁ hu₁ u₂ hu₂ a b ha hb hab
      change ⟪a • u₁ + b • u₂, x⟫ ≤ M
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      calc a * ⟪u₁, x⟫ + b * ⟪u₂, x⟫ ≤ a * M + b * M :=
            add_le_add (mul_le_mul_of_nonneg_left hu₁ ha) (mul_le_mul_of_nonneg_left hu₂ hb)
        _ = M := by rw [← add_mul, hab, one_mul]
    refine convexHull_min (fun u hu ↦ ?_) hconv_M hz
    obtain ⟨j, rfl⟩ := hu
    exact Finset.le_sup' (fun k : Fin (n + 1) ↦ ⟪canonicalPolarVertex n k, x⟫)
      (Finset.mem_univ j)
  · obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun j : Fin (n + 1) ↦ ⟪canonicalPolarVertex n j, x⟫)
    rw [hj₀]
    have hmem : canonicalPolarVertex n j₀ ∈ (canonicalCenteredSimplex n).polarBody h0 := by
      change canonicalPolarVertex n j₀ ∈ ((canonicalCenteredSimplex n).polarBody h0 : Set _)
      rw [hpol_hull]
      exact subset_convexHull ℝ _ (mem_range_self j₀)
    exact ((canonicalCenteredSimplex n).polarBody h0).inner_le_innerSupportFun x hmem

private def permSimplexEquiv (n : ℕ) (σ : Equiv.Perm (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
  let P_zero : ConvexBody.zeroSumSubspace (n + 1) ≃ₗ[ℝ] ConvexBody.zeroSumSubspace (n + 1) :=
    { toFun := fun a ↦
        ⟨WithLp.toLp 2 (fun k ↦ (a : EuclideanSpace ℝ (Fin (n + 1))) (σ.symm k)), by
          rw [ConvexBody.mem_zeroSumSubspace]
          change ∑ k : Fin (n + 1), (a : EuclideanSpace ℝ (Fin (n + 1))) (σ.symm k) = 0
          rw [Equiv.sum_comp σ.symm (fun k ↦ (a : EuclideanSpace ℝ (Fin (n + 1))) k)]
          exact ConvexBody.mem_zeroSumSubspace.mp a.2⟩
      map_add' := fun a b ↦ by apply Subtype.ext; ext k; rfl
      map_smul' := fun c a ↦ by apply Subtype.ext; ext k; rfl
      invFun := fun a ↦
        ⟨WithLp.toLp 2 (fun k ↦ (a : EuclideanSpace ℝ (Fin (n + 1))) (σ k)), by
          rw [ConvexBody.mem_zeroSumSubspace]
          change ∑ k : Fin (n + 1), (a : EuclideanSpace ℝ (Fin (n + 1))) (σ k) = 0
          rw [Equiv.sum_comp σ (fun k ↦ (a : EuclideanSpace ℝ (Fin (n + 1))) k)]
          exact ConvexBody.mem_zeroSumSubspace.mp a.2⟩
      left_inv := fun a ↦ by apply Subtype.ext; ext k; simp
      right_inv := fun a ↦ by apply Subtype.ext; ext k; simp }
  (zeroSumIso n).symm.toLinearEquiv.trans (P_zero.trans (zeroSumIso n).toLinearEquiv)

private lemma permSimplexEquiv_vertex (n : ℕ) (σ : Equiv.Perm (Fin (n + 1))) (j : Fin (n + 1)) :
    permSimplexEquiv n σ (canonicalSimplexVertex n j) = canonicalSimplexVertex n (σ j) := by
  have h1 : (zeroSumIso n).symm (canonicalSimplexVertex n j) = zeroSumVertex n j :=
    (zeroSumIso n).symm_apply_apply (zeroSumVertex n j)
  simp only [permSimplexEquiv, LinearEquiv.trans_apply, LinearIsometryEquiv.coe_toLinearEquiv]
  rw [h1, canonicalSimplexVertex]; congr 1; apply Subtype.ext; ext k
  change (zeroSumVertex n j : EuclideanSpace ℝ (Fin (n + 1))) (σ.symm k) =
    (zeroSumVertex n (σ j) : EuclideanSpace ℝ (Fin (n + 1))) k
  rw [coe_zeroSumVertex_apply, coe_zeroSumVertex_apply]
  by_cases hk : k = σ j
  · simp [hk]
  · have hne : σ.symm k ≠ j := fun h ↦ hk (σ.symm_apply_eq.mp h)
    simp only [hk, hne, ↓reduceIte]

private lemma gauge_canonicalCenteredSimplex_perm (n : ℕ) (σ : Equiv.Perm (Fin (n + 1)))
    (y : EuclideanSpace ℝ (Fin n)) :
    gauge (canonicalCenteredSimplex n : Set _) (permSimplexEquiv n σ y) =
      gauge (canonicalCenteredSimplex n : Set _) y := by
  have himg : (permSimplexEquiv n σ : _ → _) '' (canonicalCenteredSimplex n : Set _) =
      (canonicalCenteredSimplex n : Set _) := by
    rw [canonicalCenteredSimplex_eq_convexHull]
    have h1 := (permSimplexEquiv n σ).toLinearMap.image_convexHull
      (Set.range (canonicalSimplexVertex n))
    change ((permSimplexEquiv n σ).toLinearMap : _ → _) ''
      convexHull ℝ (Set.range (canonicalSimplexVertex n)) = _
    rw [h1, ← Set.range_comp]
    congr 1
    ext x
    simp only [mem_range, Function.comp_apply, LinearEquiv.coe_coe, permSimplexEquiv_vertex]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨σ j, hj⟩, fun ⟨k, hk⟩ ↦ ⟨σ.symm k, by simpa using hk⟩⟩
  have hpre : (permSimplexEquiv n σ).toLinearMap ⁻¹' (canonicalCenteredSimplex n : Set _) =
      (canonicalCenteredSimplex n : Set _) := by
    ext z
    simp only [mem_preimage, LinearEquiv.coe_coe]
    constructor
    · intro hz
      have hw : permSimplexEquiv n σ z ∈
          (permSimplexEquiv n σ : _ → _) '' (canonicalCenteredSimplex n : Set _) := by
        rwa [himg]
      obtain ⟨u, hu, hu_eq⟩ := hw
      exact (permSimplexEquiv n σ).injective hu_eq ▸ hu
    · intro hz
      rw [← himg]
      exact mem_image_of_mem _ hz
  have hg := LinearMap.gauge_preimage (permSimplexEquiv n σ).toLinearMap
    (canonicalCenteredSimplex n : Set _) y
  rw [hpre] at hg
  exact hg.symm

/-- Exact LYZ gauge squared for `canonicalCenteredSimplex n` ($n \ge 1$):
$\|x\|_{\Gamma_{-2} \Delta_c^n}^2 = n (n + 1) \|x\|^2$. -/
theorem gauge_lyzEllipsoidBody_canonicalCenteredSimplex_sq {n : ℕ} (hn : 1 ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) :
    gauge (lyzEllipsoidBody (canonicalCenteredSimplex n)
      (zero_mem_interior_canonicalCenteredSimplex n) : Set (EuclideanSpace ℝ (Fin n))) x ^ 2 =
      (n : ℝ) * ((n : ℝ) + 1) * ‖x‖ ^ 2 := by
  let E := EuclideanSpace ℝ (Fin n)
  let Δ := canonicalCenteredSimplex n
  let hΔ := zero_mem_interior_canonicalCenteredSimplex n
  let φ : E → ℝ := fun y ↦ gauge (Δ : Set E) y - 1
  have hφ : IsLogConcavePotential φ := (isLogConcavePotential_half_gauge_sq_and_sub Δ hΔ 1).2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hN_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set p := canonicalSimplexVertex n
  -- Step 1: a.e. gradient norm and Legendre transform of `φ`, yielding `hpos_φ` and `hint_φ`
  have hae_grad_norm : ∀ᵐ y : E ∂volume,
      ‖gradient φ y‖ ^ 2 = (n : ℝ) * ((n : ℝ) + 1) ∧
        (legendreTransform φ (gradient φ y)).toReal = 1 := by
    let H : (Fin (n + 1) × Fin (n + 1)) → Set E := fun jk ↦
      if jk.1 = jk.2 then ∅ else
        LinearMap.ker
          (innerSL ℝ (canonicalPolarVertex n jk.1 - canonicalPolarVertex n jk.2)).toLinearMap
    have hH_null : ∀ jk : Fin (n + 1) × Fin (n + 1), volume (H jk) = 0 := by
      rintro ⟨j, k⟩
      dsimp [H]
      split_ifs with hjk
      · exact measure_empty
      · refine Measure.addHaar_submodule volume _ ?_
        intro htop
        have hdiff_ne : canonicalPolarVertex n j - canonicalPolarVertex n k ≠ 0 := by
          intro h0
          have hp_eq : p j = p k := by
            have hsm : (-((n : ℝ) + 1)) • (p j - p k) = 0 := by
              simpa [canonicalPolarVertex, smul_sub] using h0
            exact sub_eq_zero.mp ((smul_eq_zero.mp hsm).resolve_left
              (neg_ne_zero.mpr hN_pos.ne'))
          have hv_eq := (zeroSumIso n).injective hp_eq
          have hcoord := congrArg
            (fun z : ConvexBody.zeroSumSubspace (n + 1) ↦
              (z : EuclideanSpace ℝ (Fin (n + 1))) j) hv_eq
          rw [coe_zeroSumVertex_apply, coe_zeroSumVertex_apply] at hcoord
          simp only [↓reduceIte, hjk] at hcoord
          linarith
        have hmem_ker : canonicalPolarVertex n j - canonicalPolarVertex n k ∈
            LinearMap.ker
              (innerSL ℝ (canonicalPolarVertex n j - canonicalPolarVertex n k)).toLinearMap :=
          htop ▸ Submodule.mem_top
        rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
          real_inner_self_eq_norm_sq] at hmem_ker
        exact hdiff_ne (norm_eq_zero.mp (sq_eq_zero_iff.mp hmem_ker))
    have hunion_null : volume (⋃ jk : Fin (n + 1) × Fin (n + 1), H jk) = 0 :=
      measure_iUnion_null hH_null
    have : Nontrivial E :=
      Module.nontrivial_of_finrank_pos (by dsimp [E]; rw [finrank_euclideanSpace_fin]; omega)
    have hne0_ae : ∀ᵐ y : E ∂volume, y ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hunion_null, hne0_ae] with y hy_not _
    obtain ⟨j₀, _, hj₀_max⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun j : Fin (n + 1) ↦ ⟪canonicalPolarVertex n j, y⟫)
    have hj₀_strict : ∀ k : Fin (n + 1), k ≠ j₀ →
        ⟪canonicalPolarVertex n k, y⟫ < ⟪canonicalPolarVertex n j₀, y⟫ := by
      intro k hk
      have hle : ⟪canonicalPolarVertex n k, y⟫ ≤ ⟪canonicalPolarVertex n j₀, y⟫ := by
        rw [← hj₀_max]
        exact Finset.le_sup' (fun j : Fin (n + 1) ↦ ⟪canonicalPolarVertex n j, y⟫)
          (Finset.mem_univ k)
      refine lt_of_le_of_ne hle fun heq ↦ hy_not ?_
      rw [mem_iUnion]
      refine ⟨(k, j₀), ?_⟩
      dsimp only [H]
      simp only [hk, ↓reduceIte]
      rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
        innerSL_apply_apply, inner_sub_left, heq, sub_self]
    let U_open : Set E := ⋂ k ∈ Finset.univ.erase j₀,
      {z : E | ⟪canonicalPolarVertex n k, z⟫ < ⟪canonicalPolarVertex n j₀, z⟫}
    have hU_open : IsOpen U_open :=
      isOpen_biInter_finset fun k _ ↦
        isOpen_lt (continuous_const.inner (𝕜 := ℝ) continuous_id)
          (continuous_const.inner (𝕜 := ℝ) continuous_id)
    have hyU : y ∈ U_open := by
      rw [mem_iInter₂]
      intro k hk
      exact hj₀_strict k (Finset.ne_of_mem_erase hk)
    have hφ_eq_on : φ =ᶠ[𝓝 y] fun z : E ↦ ⟪canonicalPolarVertex n j₀, z⟫ - 1 := by
      refine eventuallyEq_of_mem (hU_open.mem_nhds hyU) fun z hz ↦ ?_
      dsimp [φ]
      rw [gauge_canonicalCenteredSimplex_eq_sup]
      congr 1
      refine le_antisymm (Finset.sup'_le _ _ fun k _ ↦ ?_)
        (Finset.le_sup' (fun k : Fin (n + 1) ↦ ⟪canonicalPolarVertex n k, z⟫)
          (Finset.mem_univ j₀))
      by_cases hkj : k = j₀
      · subst hkj; exact le_rfl
      · exact le_of_lt (mem_iInter₂.mp hz k (Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩))
    have hfd_φ : HasFDerivAt φ (innerSL ℝ (canonicalPolarVertex n j₀)) y :=
      (((innerSL ℝ (canonicalPolarVertex n j₀)).hasFDerivAt.sub_const 1).congr_of_eventuallyEq
        hφ_eq_on)
    have hgrad_eq : gradient φ y = canonicalPolarVertex n j₀ := by
      apply ext_inner_right ℝ; intro v
      rw [inner_gradient_left, hfd_φ.fderiv, innerSL_apply_apply]
    have hlt_eq : (legendreTransform φ (gradient φ y)).toReal = 1 := by
      rw [legendreTransform_gradient_eq hφ.convexOn hfd_φ.differentiableAt, EReal.toReal_coe,
        hgrad_eq, real_inner_comm]
      have hφy := hφ_eq_on.eq_of_nhds
      dsimp [φ] at hφy ⊢
      linarith
    refine ⟨?_, hlt_eq⟩
    rw [hgrad_eq, norm_sq_canonicalPolarVertex]
  have hpos_φ : ∀ y : E, y ≠ 0 → 0 < legendreTransform φ y := fun y _ ↦ by
    classical
    dsimp [φ]
    rw [legendreTransform_gauge_sub Δ hΔ 1 y]
    split_ifs
    · exact_mod_cast zero_lt_one
    · exact EReal.zero_lt_top
  have hint_φ : Integrable (fun y ↦ ‖y‖ ^ 2 * ((legendreTransform φ y).toReal)⁻¹)
      (surfaceAreaMeasure φ) := by
    have hfn_m : Measurable (fun y : E ↦ ‖y‖ ^ 2 * ((legendreTransform φ y).toReal)⁻¹) :=
      (continuous_norm.pow 2).measurable.mul
        ((lowerSemicontinuous_legendreTransform φ).measurable.ereal_toReal.inv)
    have hw_m : Measurable (fun y : E ↦ ENNReal.ofReal (Real.exp (-φ y))) :=
      (Real.continuous_exp.comp
        (continuous_of_convexOn_univ hφ.convexOn).neg).measurable.ennreal_ofReal
    rw [surfaceAreaMeasure_def, integrable_map_measure hfn_m.aestronglyMeasurable
      (measurable_gradient φ).aemeasurable,
      integrable_withDensity_iff hw_m (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine (((integral_exp_neg_gauge Δ hΔ).1).const_mul
      ((n : ℝ) * ((n : ℝ) + 1) * Real.exp 1)).mono'
      ((hfn_m.comp (measurable_gradient φ)).mul hw_m.ennreal_toReal).aestronglyMeasurable ?_
    filter_upwards [hae_grad_norm] with y ⟨hgn, hlt⟩
    dsimp only [Function.comp_apply]
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, hlt, inv_one, mul_one, hgn]
    have hexp : Real.exp (-φ y) = Real.exp 1 * Real.exp (-gauge (Δ : Set E) y) := by
      dsimp [φ]; rw [← Real.exp_add]; congr 1; ring
    rw [hexp, Real.norm_of_nonneg (by positivity)]
    exact le_of_eq (by ring)
  -- Step 2: Permutation invariance of `B(u, v) = u^T (lyzMatrix φ) v`
  let M := lyzMatrix φ
  have hM_symm : M.IsSymm := isSymm_lyzMatrix φ
  let B : E → E → ℝ := fun u v ↦ dotProduct u.ofLp (M *ᵥ v.ofLp)
  have hB_self : ∀ u : E, B u u = lyzExponent φ u :=
    fun u ↦ dotProduct_mulVec_lyzMatrix hpos_φ hint_φ u
  have hB_symm : ∀ u v : E, B u v = B v u := fun u v ↦ by
    dsimp [B]
    rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.vecMul_transpose, hM_symm.eq]
  have hB_add_left : ∀ u₁ u₂ v : E, B (u₁ + u₂) v = B u₁ v + B u₂ v :=
    fun u₁ u₂ v ↦ by dsimp [B]; rw [WithLp.ofLp_add, add_dotProduct]
  have hB_smul_left : ∀ (c : ℝ) (u v : E), B (c • u) v = c * B u v :=
    fun c u v ↦ by dsimp [B]; rw [WithLp.ofLp_smul, smul_dotProduct, smul_eq_mul]
  have hB_add_right : ∀ u v₁ v₂ : E, B u (v₁ + v₂) = B u v₁ + B u v₂ := fun u v₁ v₂ ↦ by
    rw [hB_symm, hB_add_left, hB_symm v₁ u, hB_symm v₂ u]
  have hB_smul_right : ∀ (c : ℝ) (u v : E), B u (c • v) = c * B u v := fun c u v ↦ by
    rw [hB_symm, hB_smul_left, hB_symm v u]
  have hQ_perm : ∀ (σ : Equiv.Perm (Fin (n + 1))) (u : E),
      lyzExponent φ (permSimplexEquiv n σ u) = lyzExponent φ u := fun σ u ↦ by
    have hcomp : φ ∘ permSimplexEquiv n σ = φ := by
      ext y; dsimp [φ]; rw [gauge_canonicalCenteredSimplex_perm]
    rw [← lyzExponent_comp_linearEquiv hφ (permSimplexEquiv n σ) u, hcomp]
  have hpolar : ∀ u v : E,
      4 * B u v = lyzExponent φ (u + v) - lyzExponent φ (u - v) := fun u v ↦ by
    have hsub : u - v = u + (-1 : ℝ) • v := by rw [neg_one_smul, sub_eq_add_neg]
    rw [← hB_self (u + v), ← hB_self (u - v), hsub]
    simp only [hB_add_left, hB_add_right, hB_smul_left, hB_smul_right, hB_symm v u]
    ring
  have hB_perm : ∀ (σ : Equiv.Perm (Fin (n + 1))) (u v : E),
      B (permSimplexEquiv n σ u) (permSimplexEquiv n σ v) = B u v := fun σ u v ↦ by
    have h1 := hpolar (permSimplexEquiv n σ u) (permSimplexEquiv n σ v)
    rw [← map_add, ← map_sub, hQ_perm, hQ_perm, ← hpolar u v] at h1
    linarith
  set d₀ : ℝ := B (p 0) (p 0)
  have hB_diag : ∀ i : Fin (n + 1), B (p i) (p i) = d₀ := fun i ↦ by
    have h := hB_perm (Equiv.swap 0 i) (p 0) (p 0)
    dsimp only [p] at h
    rw [permSimplexEquiv_vertex, Equiv.swap_apply_left] at h
    exact h
  have hsum_p : ∑ k : Fin (n + 1), p k = 0 := by
    simp only [p, canonicalSimplexVertex, ← map_sum, sum_zeroSumVertex, map_zero]
  have hB_off : ∀ i j : Fin (n + 1), i ≠ j → B (p i) (p j) = -d₀ / (n : ℝ) := by
    intro i j hij
    have hsame : ∀ k ∈ Finset.univ.erase i, B (p i) (p k) = B (p i) (p j) := by
      intro k hk
      have hki : k ≠ i := Finset.ne_of_mem_erase hk
      have h := hB_perm (Equiv.swap j k) (p i) (p j)
      dsimp only [p] at h
      rw [permSimplexEquiv_vertex, permSimplexEquiv_vertex,
        Equiv.swap_apply_of_ne_of_ne hij hki.symm, Equiv.swap_apply_left] at h
      exact h
    have hB_sum : ∑ k : Fin (n + 1), B (p i) (p k) = 0 := by
      have hlin : ∀ s : Finset (Fin (n + 1)),
          B (p i) (∑ k ∈ s, p k) = ∑ k ∈ s, B (p i) (p k) := by
        intro s
        induction s using Finset.cons_induction with
        | empty =>
          have : B (p i) ((0 : ℝ) • p i) = 0 := by rw [hB_smul_right, zero_mul]
          simpa using this
        | cons a s has ih =>
          rw [Finset.sum_cons, Finset.sum_cons, hB_add_right, ih]
      rw [← hlin Finset.univ, hsum_p]
      have : B (p i) ((0 : ℝ) • p i) = 0 := by rw [hB_smul_right, zero_mul]
      simpa using this
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), hB_diag i,
      Finset.sum_congr rfl hsame, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul] at hB_sum
    exact eq_div_of_mul_eq hn_pos.ne' (by linarith)
  set lam₀ : ℝ := d₀ * ((n : ℝ) + 1) / (n : ℝ)
  have hB_p : ∀ i j : Fin (n + 1), B (p i) (p j) = lam₀ * ⟪p i, p j⟫ := by
    intro i j
    have hp_in : ⟪p i, p j⟫ = (if i = j then (1 : ℝ) else 0) - 1 / ((n : ℝ) + 1) := by
      dsimp only [p]
      rw [canonicalSimplexVertex, canonicalSimplexVertex,
        (zeroSumIso n).inner_map_map, inner_zeroSumVertex_self]
    rw [hp_in]
    by_cases hij : i = j
    · subst hij
      rw [hB_diag i]
      simp only [↓reduceIte]
      dsimp [lam₀]
      field_simp [hn_pos.ne', hN_pos.ne']
      ring
    · rw [hB_off i j hij]
      simp only [hij, ↓reduceIte]
      dsimp [lam₀]
      field_simp [hn_pos.ne', hN_pos.ne']
      ring
  -- Extend `B u v = lam₀ * ⟪u, v⟫` from `Set.range p` to all of `E`
  have hspan_p : Submodule.span ℝ (Set.range p) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    let a : ConvexBody.zeroSumSubspace (n + 1) := (zeroSumIso n).symm v
    have ha_eq : v = ∑ j : Fin (n + 1),
        (a : EuclideanSpace ℝ (Fin (n + 1))) j • p j := by
      have h0 : ∑ j : Fin (n + 1),
          (a : EuclideanSpace ℝ (Fin (n + 1))) j • zeroSumVertex n j = a := by
        apply Subtype.ext; ext k
        change ((∑ j : Fin (n + 1),
            (a : EuclideanSpace ℝ (Fin (n + 1))) j • zeroSumVertex n j :
            ConvexBody.zeroSumSubspace (n + 1)) : EuclideanSpace ℝ (Fin (n + 1))) k =
          (a : EuclideanSpace ℝ (Fin (n + 1))) k
        rw [coe_sum_zeroSumSubspace]
        simp only [SetLike.val_smul, PiLp.smul_apply, smul_eq_mul, coe_zeroSumVertex_apply]
        simp_rw [mul_sub, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ConvexBody.mem_zeroSumSubspace.mp a.2,
          zero_mul, sub_zero, Finset.sum_ite_eq Finset.univ k]
        simp only [Finset.mem_univ, ↓reduceIte]
      have hmap := congrArg (zeroSumIso n) h0
      rw [map_sum] at hmap
      simpa [a, p, canonicalSimplexVertex, map_smul] using hmap.symm
    rw [ha_eq]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self j))
  have hQ_eq_lam : ∀ u : E, lyzExponent φ u = lam₀ * ‖u‖ ^ 2 := by
    have hlin_right : ∀ i : Fin (n + 1), ∀ v : E, B (p i) v = lam₀ * ⟪p i, v⟫ := by
      intro i v
      have hmem : v ∈ Submodule.span ℝ (Set.range p) := hspan_p ▸ Submodule.mem_top
      refine Submodule.span_induction (fun w hw ↦ ?_) ?_ (fun w₁ w₂ _ _ h₁ h₂ ↦ ?_)
        (fun c w _ hw ↦ ?_) hmem
      · obtain ⟨j, rfl⟩ := hw; exact hB_p i j
      · have : B (p i) ((0 : ℝ) • p i) = 0 := by rw [hB_smul_right, zero_mul]
        simpa using this
      · rw [hB_add_right, h₁, h₂, inner_add_right, mul_add]
      · rw [hB_smul_right, hw, real_inner_smul_right, mul_left_comm]
    have hall : ∀ u v : E, B u v = lam₀ * ⟪u, v⟫ := by
      intro u v
      have hmem : u ∈ Submodule.span ℝ (Set.range p) := hspan_p ▸ Submodule.mem_top
      refine Submodule.span_induction (fun w hw ↦ ?_) ?_ (fun w₁ w₂ _ _ h₁ h₂ ↦ ?_)
        (fun c w _ hw ↦ ?_) hmem
      · obtain ⟨i, rfl⟩ := hw; exact hlin_right i v
      · have : B ((0 : ℝ) • p 0) v = 0 := by rw [hB_smul_left, zero_mul]
        simpa using this
      · rw [hB_add_left, h₁, h₂, inner_add_left, mul_add]
      · rw [hB_smul_left, hw, real_inner_smul_left, mul_left_comm]
    intro u
    rw [← hB_self u, hall u u, real_inner_self_eq_norm_sq]
  -- Step 3: Compute `lam₀ = n^2 (n + 1) / 8` by taking the trace over `e_k = single k 1`
  have hfv : firstVariation φ φ =
      Real.exp 1 * (n.factorial : ℝ) * volume.real (Δ : Set E) := by
    have hlsc : Measurable (fun z ↦ (legendreTransform φ z).toReal) :=
      (lowerSemicontinuous_legendreTransform φ).measurable.ereal_toReal
    rw [firstVariation_def, integral_surfaceAreaMeasure_eq hφ hlsc.aestronglyMeasurable]
    have hae_fv : (fun y : E ↦ Real.exp (-φ y) • (legendreTransform φ (gradient φ y)).toReal) =ᵐ[
        volume] fun y ↦ Real.exp 1 * Real.exp (-gauge (Δ : Set E) y) := by
      filter_upwards [hae_grad_norm] with y ⟨_, hlt⟩
      rw [smul_eq_mul, hlt, mul_one]
      dsimp [φ]
      rw [show -(gauge (Δ : Set E) y - 1) = 1 + -gauge (Δ : Set E) y by ring, Real.exp_add]
    rw [integral_congr_ae hae_fv, integral_const_mul, (integral_exp_neg_gauge Δ hΔ).2]
    ring
  have htrace1 : ∑ k : Fin n, lyzExponent φ (EuclideanSpace.single k 1) = (n : ℝ) * lam₀ := by
    have hnorm1 : ∀ k : Fin n, ‖EuclideanSpace.single k (1 : ℝ)‖ = 1 :=
      fun k ↦ by rw [PiLp.norm_single, norm_one]
    simp_rw [hQ_eq_lam, hnorm1, one_pow, mul_one,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have htrace2 : ∑ k : Fin n, lyzExponent φ (EuclideanSpace.single k 1) =
      (n : ℝ) ^ 3 * ((n : ℝ) + 1) / 8 := by
    simp_rw [lyzExponent_eq_integral_gradient hφ]
    rw [← Finset.mul_sum]
    have hint_each : ∀ k : Fin n, Integrable (fun y : E ↦
        |⟪EuclideanSpace.single k (1 : ℝ), gradient φ y⟫| ^ 2 *
          ((legendreTransform φ (gradient φ y)).toReal)⁻¹ * Real.exp (-φ y)) volume := by
      intro k
      have hmeas : Measurable (fun y : E ↦
          |⟪EuclideanSpace.single k (1 : ℝ), gradient φ y⟫| ^ 2 *
            ((legendreTransform φ (gradient φ y)).toReal)⁻¹ * Real.exp (-φ y)) := by
        have hg_m := measurable_gradient φ
        have hl_m := (lowerSemicontinuous_legendreTransform φ).measurable.ereal_toReal.inv
        exact ((((continuous_abs.comp
          (continuous_const.inner (𝕜 := ℝ) continuous_id)).measurable.comp hg_m).pow_const 2).mul
            (hl_m.comp hg_m)).mul
            (Real.continuous_exp.comp (continuous_of_convexOn_univ hφ.convexOn).neg).measurable
      refine (((integral_exp_neg_gauge Δ hΔ).1).const_mul
        ((n : ℝ) * ((n : ℝ) + 1) * Real.exp 1)).mono' hmeas.aestronglyMeasurable ?_
      filter_upwards [hae_grad_norm] with y ⟨hgn, hlt⟩
      have hle_norm : |⟪EuclideanSpace.single k (1 : ℝ), gradient φ y⟫| ^ 2 ≤
          ‖gradient φ y‖ ^ 2 := by
        rw [EuclideanSpace.inner_single_left, conj_trivial, one_mul]
        have h1 := PiLp.norm_apply_le (gradient φ y) k
        rw [Real.norm_eq_abs] at h1
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [hlt, inv_one, mul_one, Real.norm_of_nonneg (by positivity)]
      have hexp : Real.exp (-φ y) = Real.exp 1 * Real.exp (-gauge (Δ : Set E) y) := by
        dsimp [φ]; rw [← Real.exp_add]; congr 1; ring
      rw [hexp, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      exact mul_le_mul_of_nonneg_right (hle_norm.trans_eq hgn) (Real.exp_pos 1).le
    rw [← integral_finsetSum Finset.univ fun k _ ↦ hint_each k]
    have hae_sum : (fun y : E ↦ ∑ k : Fin n,
        |⟪EuclideanSpace.single k (1 : ℝ), gradient φ y⟫| ^ 2 *
          ((legendreTransform φ (gradient φ y)).toReal)⁻¹ * Real.exp (-φ y)) =ᵐ[volume]
        fun y ↦ ((n : ℝ) * ((n : ℝ) + 1) * Real.exp 1) * Real.exp (-gauge (Δ : Set E) y) := by
      filter_upwards [hae_grad_norm] with y ⟨hgn, hlt⟩
      simp_rw [hlt, inv_one, mul_one, ← Finset.sum_mul, EuclideanSpace.inner_single_left,
        conj_trivial, one_mul, sq_abs]
      have hsum_sq : ∑ k : Fin n, (gradient φ y k) ^ 2 = ‖gradient φ y‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun k _ ↦ (Real.norm_eq_abs _ ▸ sq_abs _).symm
      rw [hsum_sq, hgn]
      dsimp [φ]
      rw [show -(gauge (Δ : Set E) y - 1) = 1 + -gauge (Δ : Set E) y by ring, Real.exp_add]
      ring
    rw [integral_congr_ae hae_sum, integral_const_mul, (integral_exp_neg_gauge Δ hΔ).2, hfv]
    have hvol_pos := volume_real_pos_of_zero_mem_interior Δ hΔ
    have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hexp_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
    field_simp [hexp_ne, hfac_ne, hvol_pos.ne']
  have hlam_eq : lam₀ = (n : ℝ) ^ 2 * ((n : ℝ) + 1) / 8 := by
    have h := htrace1.symm.trans htrace2
    field_simp [hn_pos.ne'] at h ⊢
    linarith
  have hgauge_lyz := lyzExponent_gauge_sub hn Δ hΔ zero_lt_one x
  dsimp [φ] at hQ_eq_lam
  rw [hQ_eq_lam x, hlam_eq, one_pow, mul_one] at hgauge_lyz
  field_simp [hn_pos.ne'] at hgauge_lyz
  linarith

/-- Volume of $\Gamma_{-2} \Delta_c^n$ ($n \ge 1$):
$|\Gamma_{-2} \Delta_c^n| = (n (n + 1))^{-n/2} \omega_n$. -/
theorem volume_real_lyzEllipsoidBody_canonicalCenteredSimplex {n : ℕ} (hn : 1 ≤ n) :
    volume.real (lyzEllipsoidBody (canonicalCenteredSimplex n)
      (zero_mem_interior_canonicalCenteredSimplex n) : Set (EuclideanSpace ℝ (Fin n))) =
      ((n : ℝ) * ((n : ℝ) + 1)) ^ (-(n : ℝ) / 2) * unitBallVolume n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set c : ℝ := Real.sqrt ((n : ℝ) * ((n : ℝ) + 1))
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
  let hΔ := zero_mem_interior_canonicalCenteredSimplex n
  have hset_eq : (lyzEllipsoidBody (canonicalCenteredSimplex n) hΔ :
      Set (EuclideanSpace ℝ (Fin n))) =
      c⁻¹ • (ConvexBody.unitBall n : Set (EuclideanSpace ℝ (Fin n))) := by
    ext x
    have h0L := zero_mem_interior_lyzEllipsoidBody (canonicalCenteredSimplex n) hΔ
    have hmemL : x ∈ (lyzEllipsoidBody (canonicalCenteredSimplex n) hΔ :
          Set (EuclideanSpace ℝ (Fin n))) ↔
        gauge (lyzEllipsoidBody (canonicalCenteredSimplex n) hΔ :
          Set (EuclideanSpace ℝ (Fin n))) x ≤ 1 := by
      have hm := ConvexBody.gauge_le_iff_mem_smul h0L zero_lt_one (x := x)
      rw [one_smul] at hm
      exact hm.symm
    rw [hmemL, mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hc_pos.ne'), inv_inv]
    change _ ↔ c • x ∈ ConvexBody.unitBall n
    rw [ConvexBody.mem_unitBall, norm_smul, Real.norm_of_nonneg hc_pos.le]
    have hsq := gauge_lyzEllipsoidBody_canonicalCenteredSimplex_sq hn x
    have hc_sq : (c * ‖x‖) ^ 2 = (n : ℝ) * ((n : ℝ) + 1) * ‖x‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    constructor
    · intro hle
      have h1 : (c * ‖x‖) ^ 2 ≤ 1 ^ 2 := by
        rw [hc_sq, ← hsq, one_pow]
        exact pow_le_one₀ (gauge_nonneg _) hle
      exact le_of_pow_le_pow_left₀ two_ne_zero zero_le_one h1
    · intro hle
      have h1 : gauge (lyzEllipsoidBody (canonicalCenteredSimplex n) hΔ :
          Set (EuclideanSpace ℝ (Fin n))) x ^ 2 ≤ 1 ^ 2 := by
        rw [hsq, ← hc_sq, one_pow]
        exact pow_le_one₀ (by positivity) hle
      exact le_of_pow_le_pow_left₀ two_ne_zero zero_le_one h1
  have hball_vol : volume.real (ConvexBody.unitBall n : Set (EuclideanSpace ℝ (Fin n))) =
      unitBallVolume n := by
    rw [ConvexBody.volume_real_unitBall_eq n, ConvexBody.unitBallVol_def, volume_real_unitBall_eq n]
  rw [hset_eq, measureReal_def, Measure.addHaar_smul volume c⁻¹, finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ← measureReal_def, hball_vol, abs_pow, abs_of_pos (inv_pos.mpr hc_pos),
    ENNReal.toReal_ofReal (pow_nonneg (inv_nonneg.mpr hc_pos.le) n)]
  congr 1
  dsimp [c]
  rw [Real.sqrt_eq_rpow, ← Real.inv_rpow (by positivity), ← Real.rpow_natCast _ n,
    ← Real.rpow_mul (inv_nonneg.mpr (by positivity)), Real.inv_rpow (by positivity),
    ← Real.rpow_neg (by positivity)]
  congr 1
  ring

/-- Upper level set $K_{e^{-1}}(f^\circ) = K^\circ$ for $f(x) = e^{-\|x\|_K + 1}$. -/
theorem upperLevelSet_polarLogConcave_gauge_sub_one {n : ℕ}
    (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (hK : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n)))) :
    upperLevelSet (polarLogConcave (fun y ↦ gauge (K : Set _) y - 1)) (Real.exp (-1)) =
      (K.polarBody hK : Set (EuclideanSpace ℝ (Fin n))) := by
  classical
  ext z
  rw [mem_upperLevelSet_polarLogConcave_iff _ (Real.exp_pos (-1)), Real.log_exp, neg_neg,
    legendreTransform_gauge_sub K hK 1 z]
  by_cases hz : z ∈ K.polarBody hK
  · simp only [hz, ↓reduceIte]; exact ⟨fun _ ↦ hz, fun _ ↦ le_rfl⟩
  · simp only [hz, ↓reduceIte]; exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h hz⟩

/-- **Exact functional LYZ product on origin-centered simplices** (`L146`, `L870--918`): for every
$n \ge 1$ and every origin-centered simplex $K \subset \mathbb{R}^n$, setting
$\varphi(y) = \|y\|_K - 1$ (`f(y) = e^{-\|y\|_K + 1}`), we have $K_{e^{-1}}(f^\circ) = K^\circ$ and
$$|K_{e^{-1}}(f^\circ)| \, J(\Gamma_{-2} f)
  = \frac{8^{n/2} (n + 1)^{(n+1)/2} \Gamma(n/2 + 1) \omega_n}{n! \, n^n}.$$ -/
theorem volume_polar_mul_totalMass_lyz_of_isCenteredSimplex {n : ℕ} (hn : 1 ≤ n)
    {K : ConvexBody (EuclideanSpace ℝ (Fin n))} (hK_simp : IsCenteredSimplex K) :
    volume.real
      (upperLevelSet
        (polarLogConcave (fun y : EuclideanSpace ℝ (Fin n) ↦
          gauge (K : Set _) y - 1)) (Real.exp (-1))) *
        totalMass (functionalLyzEllipsoid
          (fun y : EuclideanSpace ℝ (Fin n) ↦ gauge (K : Set _) y - 1)) =
      (8 : ℝ) ^ ((n : ℝ) / 2) * ((n : ℝ) + 1) ^ (((n : ℝ) + 1) / 2) *
        Real.Gamma ((n : ℝ) / 2 + 1) * unitBallVolume n /
          ((n.factorial : ℝ) * (n : ℝ) ^ n) := by
  let Δ := canonicalCenteredSimplex n
  let hΔ := zero_mem_interior_canonicalCenteredSimplex n
  obtain ⟨T, hTK⟩ :=
    exists_linearEquiv_of_isCenteredSimplex (isCenteredSimplex_canonicalCenteredSimplex n) hK_simp
  have hpot_eq : (fun y : EuclideanSpace ℝ (Fin n) ↦ gauge (K : Set _) y - 1) =
      (fun y : EuclideanSpace ℝ (Fin n) ↦ gauge (Δ : Set _) y - 1) ∘ T.symm := by
    ext y
    dsimp only [Function.comp_apply]
    congr 1
    rw [hTK, coe_mapLinearEquiv]
    have hpre : T.symm.toLinearMap ⁻¹' (Δ : Set _) = T '' (Δ : Set _) := by
      ext z; simp only [mem_preimage, LinearEquiv.coe_coe, mem_image]
      exact ⟨fun hz ↦ ⟨T.symm z, hz, T.apply_symm_apply z⟩,
        by rintro ⟨w, hw, rfl⟩; simpa using hw⟩
    rw [← hpre, LinearMap.gauge_preimage]
    rfl
  have hφΔ : IsLogConcavePotential
      (fun y : EuclideanSpace ℝ (Fin n) ↦ gauge (Δ : Set _) y - 1) :=
    (isLogConcavePotential_half_gauge_sq_and_sub Δ hΔ 1).2
  rw [hpot_eq, volume_upperLevelSet_polar_mul_totalMass_lyz_comp_linearEquiv hφΔ T.symm
      (Real.exp (-1)),
    upperLevelSet_polarLogConcave_gauge_sub_one Δ hΔ,
    (totalMass_functionalLyzEllipsoid_gauge_sub_one hn Δ hΔ).2,
    volume_real_polarBody_canonicalCenteredSimplex n,
    volume_real_lyzEllipsoidBody_canonicalCenteredSimplex hn]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set N : ℝ := (n : ℝ) + 1
  have hN_pos : 0 < N := by positivity
  have h8n : ((8 : ℝ) / n) ^ ((n : ℝ) / 2) =
      (8 : ℝ) ^ ((n : ℝ) / 2) * (n : ℝ) ^ (-(n : ℝ) / 2) := by
    rw [Real.div_rpow (by norm_num : (0 : ℝ) ≤ 8) hn_pos.le, div_eq_mul_inv,
      ← Real.rpow_neg hn_pos.le, show -((n : ℝ) / 2) = -(n : ℝ) / 2 by ring]
  have hnN : ((n : ℝ) * N) ^ (-(n : ℝ) / 2) =
      (n : ℝ) ^ (-(n : ℝ) / 2) * N ^ (-(n : ℝ) / 2) :=
    Real.mul_rpow hn_pos.le hN_pos.le
  have hnn_combine : (n : ℝ) ^ (-(n : ℝ) / 2) * (n : ℝ) ^ (-(n : ℝ) / 2) = ((n : ℝ) ^ n)⁻¹ := by
    rw [← Real.rpow_add hn_pos, show -(n : ℝ) / 2 + -(n : ℝ) / 2 = -(n : ℝ) by ring,
      Real.rpow_neg hn_pos.le, Real.rpow_natCast]
  have hNN_combine : N ^ n * Real.sqrt N * N ^ (-(n : ℝ) / 2) = N ^ (((n : ℝ) + 1) / 2) := by
    rw [← Real.rpow_natCast N n, Real.sqrt_eq_rpow, ← Real.rpow_add hN_pos,
      ← Real.rpow_add hN_pos]
    congr 1
    ring
  rw [h8n, hnN]
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hnpow_ne : (n : ℝ) ^ n ≠ 0 := pow_ne_zero n hn_pos.ne'
  calc (N ^ n * (Real.sqrt N / (n.factorial : ℝ))) *
        ((8 : ℝ) ^ ((n : ℝ) / 2) * (n : ℝ) ^ (-(n : ℝ) / 2) *
          Real.Gamma ((n : ℝ) / 2 + 1) *
          ((n : ℝ) ^ (-(n : ℝ) / 2) * N ^ (-(n : ℝ) / 2) * unitBallVolume n))
      = (8 : ℝ) ^ ((n : ℝ) / 2) * (N ^ n * Real.sqrt N * N ^ (-(n : ℝ) / 2)) *
          Real.Gamma ((n : ℝ) / 2 + 1) * unitBallVolume n *
          ((n.factorial : ℝ)⁻¹ * ((n : ℝ) ^ (-(n : ℝ) / 2) * (n : ℝ) ^ (-(n : ℝ) / 2))) := by
        ring
    _ = (8 : ℝ) ^ ((n : ℝ) / 2) * N ^ (((n : ℝ) + 1) / 2) *
          Real.Gamma ((n : ℝ) / 2 + 1) * unitBallVolume n /
          ((n.factorial : ℝ) * (n : ℝ) ^ n) := by
        rw [hNN_combine, hnn_combine, ← mul_inv]
        ring

/-- **Exact classical LYZ polar volume product on origin-centered simplices**
(`\label{In.LYZpolar}` equality sufficiency): for every $n \ge 1$ and every origin-centered simplex
$K \subset \mathbb{R}^n$,
$$|K^\circ| \, |\Gamma_{-2} K| = \frac{(n + 1)^{(n+1)/2} \omega_n}{n! \, n^{n/2}}.$$ -/
theorem lyz_polar_volume_product_of_isCenteredSimplex {n : ℕ} (hn : 1 ≤ n)
    {K : ConvexBody (EuclideanSpace ℝ (Fin n))} (hK_simp : IsCenteredSimplex K) :
    volume.real (K.polarBody (zero_mem_interior_of_isCenteredSimplex hK_simp) :
        Set (EuclideanSpace ℝ (Fin n))) *
      volume.real (lyzEllipsoidBody K
        (zero_mem_interior_of_isCenteredSimplex hK_simp) : Set (EuclideanSpace ℝ (Fin n))) =
      ((n : ℝ) + 1) ^ (((n : ℝ) + 1) / 2) * unitBallVolume n /
        ((n.factorial : ℝ) * (n : ℝ) ^ ((n : ℝ) / 2)) := by
  let hK := zero_mem_interior_of_isCenteredSimplex hK_simp
  have hfunc := volume_polar_mul_totalMass_lyz_of_isCenteredSimplex hn hK_simp
  rw [upperLevelSet_polarLogConcave_gauge_sub_one K hK,
    (totalMass_functionalLyzEllipsoid_gauge_sub_one hn K hK).2] at hfunc
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h8n_pos : 0 < ((8 : ℝ) / n) ^ ((n : ℝ) / 2) :=
    Real.rpow_pos_of_pos (div_pos (by norm_num) hn_pos) _
  have hG_pos : 0 < Real.Gamma ((n : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have h8n_split : ((8 : ℝ) / n) ^ ((n : ℝ) / 2) =
      (8 : ℝ) ^ ((n : ℝ) / 2) / (n : ℝ) ^ ((n : ℝ) / 2) :=
    Real.div_rpow (by norm_num : (0 : ℝ) ≤ 8) hn_pos.le ((n : ℝ) / 2)
  have h8_pos : 0 < (8 : ℝ) ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
  have hnhalf_pos : 0 < (n : ℝ) ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos hn_pos _
  have hnpow : (n : ℝ) ^ n = (n : ℝ) ^ ((n : ℝ) / 2) * (n : ℝ) ^ ((n : ℝ) / 2) := by
    rw [← Real.rpow_add hn_pos, show (n : ℝ) / 2 + (n : ℝ) / 2 = (n : ℝ) by ring,
      Real.rpow_natCast]
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [h8n_split, hnpow] at hfunc
  set P := volume.real (K.polarBody hK : Set (EuclideanSpace ℝ (Fin n))) *
    volume.real (lyzEllipsoidBody K hK : Set (EuclideanSpace ℝ (Fin n)))
  have hrearr : ((8 : ℝ) ^ ((n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2 + 1) /
      (n : ℝ) ^ ((n : ℝ) / 2)) * P =
      ((8 : ℝ) ^ ((n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2 + 1) /
        (n : ℝ) ^ ((n : ℝ) / 2)) *
        (((n : ℝ) + 1) ^ (((n : ℝ) + 1) / 2) * unitBallVolume n /
          ((n.factorial : ℝ) * (n : ℝ) ^ ((n : ℝ) / 2))) := by
    calc ((8 : ℝ) ^ ((n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2 + 1) /
            (n : ℝ) ^ ((n : ℝ) / 2)) * P
        = volume.real (K.polarBody hK : Set (EuclideanSpace ℝ (Fin n))) *
            ((8 : ℝ) ^ ((n : ℝ) / 2) / (n : ℝ) ^ ((n : ℝ) / 2) *
              Real.Gamma ((n : ℝ) / 2 + 1) *
              volume.real (lyzEllipsoidBody K hK : Set (EuclideanSpace ℝ (Fin n)))) := by
          dsimp [P]; ring
      _ = (8 : ℝ) ^ ((n : ℝ) / 2) * ((n : ℝ) + 1) ^ (((n : ℝ) + 1) / 2) *
            Real.Gamma ((n : ℝ) / 2 + 1) * unitBallVolume n /
            ((n.factorial : ℝ) * ((n : ℝ) ^ ((n : ℝ) / 2) * (n : ℝ) ^ ((n : ℝ) / 2))) := hfunc
      _ = ((8 : ℝ) ^ ((n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2 + 1) /
            (n : ℝ) ^ ((n : ℝ) / 2)) *
            (((n : ℝ) + 1) ^ (((n : ℝ) + 1) / 2) * unitBallVolume n /
              ((n.factorial : ℝ) * (n : ℝ) ^ ((n : ℝ) / 2))) := by
          field_simp [hnhalf_pos.ne', hfac_ne]
  exact mul_left_cancel₀ (div_pos (mul_pos h8_pos hG_pos) hnhalf_pos).ne' hrearr

/-! ### 4. Regular centered simplex induced by an orthonormal frame on $S^n$ -/

/-- Orthogonal projection of $\mathbb{R}^{n+1}$ onto its first $n$ coordinates $\mathbb{R}^n$. -/
def projFirstCoords {n : ℕ} (z : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun k : Fin n ↦ z k.castSucc)

/-- Definitional unfolding of `projFirstCoords`. -/
theorem projFirstCoords_def {n : ℕ} (z : EuclideanSpace ℝ (Fin (n + 1))) :
    projFirstCoords z = WithLp.toLp 2 (fun k : Fin n ↦ z k.castSucc) := by
  rfl

/-- Scaled horizontal vertex $w_j = \frac{2}{n}\sqrt{n + 1} \, \pi_{\mathbb{R}^n}(u_j)$ associated
to a point $u_j \in S^n$. -/
def orthonormalSimplexVertex {n : ℕ}
    (u : Fin (n + 1) → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (j : Fin (n + 1)) : EuclideanSpace ℝ (Fin n) :=
  ((2 / (n : ℝ)) * Real.sqrt ((n : ℝ) + 1)) • projFirstCoords (u j).1

/-- Definitional unfolding of `orthonormalSimplexVertex`. -/
theorem orthonormalSimplexVertex_def {n : ℕ}
    (u : Fin (n + 1) → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (j : Fin (n + 1)) :
    orthonormalSimplexVertex u j =
      ((2 / (n : ℝ)) * Real.sqrt ((n : ℝ) + 1)) • projFirstCoords (u j).1 := by
  rfl

private lemma inner_projFirstCoords_of_orthonormal {n : ℕ}
    {u : Fin (n + 1) → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    (hu_orth : Orthonormal ℝ (fun j ↦ (u j).1))
    (hu_last : ∀ j : Fin (n + 1), (u j).1 (Fin.last n) = (Real.sqrt ((n : ℝ) + 1))⁻¹)
    (j k : Fin (n + 1)) :
    ⟪projFirstCoords (u j).1, projFirstCoords (u k).1⟫ =
      (if j = k then (1 : ℝ) else 0) - 1 / ((n : ℝ) + 1) := by
  have horth := orthonormal_iff_ite.mp hu_orth j k
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Fin.sum_univ_castSucc, hu_last j, hu_last k] at horth
  have hlast : (Real.sqrt ((n : ℝ) + 1))⁻¹ * (Real.sqrt ((n : ℝ) + 1))⁻¹ =
      1 / ((n : ℝ) + 1) := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity), one_div]
  rw [hlast] at horth
  have hin : ⟪projFirstCoords (u j).1, projFirstCoords (u k).1⟫ =
      ∑ r : Fin n, (u j).1 r.castSucc * (u k).1 r.castSucc := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
  have horth' : (∑ r : Fin n, (u j).1 r.castSucc * (u k).1 r.castSucc) +
      1 / ((n : ℝ) + 1) = if j = k then 1 else 0 := by
    convert horth using 2
    exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
  linarith

private def orthonormalSimplexIso {n : ℕ} (hn : 1 ≤ n)
    {u : Fin (n + 1) → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    (hu_orth : Orthonormal ℝ (fun j ↦ (u j).1))
    (hu_last : ∀ j : Fin (n + 1), (u j).1 (Fin.last n) = (Real.sqrt ((n : ℝ) + 1))⁻¹) :
    { U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) //
      ∀ j : Fin (n + 1), U (canonicalSimplexVertex n j) = projFirstCoords (u j).1 } := by
  let E := EuclideanSpace ℝ (Fin n)
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let q : Fin (n + 1) → E := fun j ↦ projFirstCoords (u j).1
  have hsum_q : ∑ j : Fin (n + 1), q j = 0 := by
    have hsq : ‖∑ j : Fin (n + 1), q j‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      dsimp only [q]
      simp_rw [inner_sum, inner_projFirstCoords_of_orthonormal hu_orth hu_last]
      have h1 : ∀ j : Fin (n + 1),
          (∑ k : Fin (n + 1), ((if j = k then (1 : ℝ) else 0) - 1 / ((n : ℝ) + 1))) = 0 := by
        intro j
        rw [Finset.sum_sub_distrib, Finset.sum_ite_eq Finset.univ j (fun _ ↦ (1 : ℝ))]
        simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        field_simp
        ring
      simp_rw [h1, Finset.sum_const_zero]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hli_q : LinearIndependent ℝ (fun r : Fin n ↦ q r.succ) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc r
    let C : ℝ := ∑ k : Fin n, c k
    let μ : ℝ := C / ((n : ℝ) + 1)
    let w : Fin (n + 1) → ℝ := Fin.cases (-μ) (fun k ↦ c k - μ)
    have hw0 : ∑ j : Fin (n + 1), w j = 0 := by
      rw [Fin.sum_univ_succ]
      simp only [w, Fin.cases_zero, Fin.cases_succ, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp [C, μ]
      field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]
      ring
    have hw_q : ∑ j : Fin (n + 1), w j • q j = 0 := by
      have hsplit : ∑ j : Fin (n + 1), w j • q j =
          (∑ k : Fin n, c k • q k.succ) - μ • ∑ j : Fin (n + 1), q j := by
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ q, smul_add]
        simp only [w, Fin.cases_zero, Fin.cases_succ, sub_smul, Finset.sum_sub_distrib,
          ← Finset.smul_sum, neg_smul]
        abel
      rw [hsplit, hc, hsum_q, smul_zero, sub_zero]
    have hw_u : ∑ j : Fin (n + 1), w j • (u j).1 = 0 := by
      ext m
      rw [WithLp.ofLp_sum, Finset.sum_apply, PiLp.zero_apply]
      refine Fin.lastCases ?_ (fun k ↦ ?_) m
      · simp only [PiLp.smul_apply, smul_eq_mul, hu_last, ← Finset.sum_mul, hw0, zero_mul]
      · have hqk := congrArg (fun v : E ↦ v.ofLp k) hw_q
        rw [WithLp.ofLp_sum, Finset.sum_apply] at hqk
        simp only [q, projFirstCoords] at hqk
        exact hqk
    have hall := Fintype.linearIndependent_iff.mp hu_orth.linearIndependent w hw_u
    have hμ0 : μ = 0 := by simpa [w] using hall 0
    simpa [w, hμ0] using hall r.succ
  let p := canonicalSimplexVertex n
  have hsum_p : ∑ j : Fin (n + 1), p j = 0 := by
    simp only [p, canonicalSimplexVertex, ← map_sum, sum_zeroSumVertex, map_zero]
  have hli_p : LinearIndependent ℝ (fun r : Fin n ↦ p r.succ) := by
    rw [Fintype.linearIndependent_iff]; intro c hc r
    let C : ℝ := ∑ k : Fin n, c k
    let μ : ℝ := C / ((n : ℝ) + 1)
    let w : Fin (n + 1) → ℝ := Fin.cases (-μ) (fun k ↦ c k - μ)
    have hw0 : ∑ j : Fin (n + 1), w j = 0 := by
      rw [Fin.sum_univ_succ]
      simp only [w, Fin.cases_zero, Fin.cases_succ, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp [C, μ]; field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]; ring
    have hw_p : ∑ j : Fin (n + 1), w j • zeroSumVertex n j = 0 := by
      apply (zeroSumIso n).injective; rw [map_zero, map_sum]
      have hsplit : ∑ j : Fin (n + 1), w j • p j =
          (∑ k : Fin n, c k • p k.succ) - μ • ∑ j : Fin (n + 1), p j := by
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ p, smul_add]
        simp only [w, Fin.cases_zero, Fin.cases_succ, sub_smul, Finset.sum_sub_distrib,
          ← Finset.smul_sum, neg_smul]; abel
      simpa [p, canonicalSimplexVertex, map_smul, hsplit, hc, hsum_p] using
        (by rw [hsplit, hc, hsum_p, smul_zero, sub_zero] : ∑ j : Fin (n + 1), w j • p j = 0)
    have hall : ∀ j : Fin (n + 1), w j = 0 := fun j ↦ by
      have hval := congrArg (fun z : ConvexBody.zeroSumSubspace (n + 1) ↦
        (z : EuclideanSpace ℝ (Fin (n + 1))) j) hw_p
      rw [coe_sum_zeroSumSubspace, ZeroMemClass.coe_zero, PiLp.zero_apply] at hval
      simp only [SetLike.val_smul, PiLp.smul_apply, smul_eq_mul, coe_zeroSumVertex_apply,
        mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw0, zero_mul, sub_zero] at hval
      rw [Finset.sum_eq_single j] at hval
      · simpa using hval
      · intro k _ hkj; simp [Ne.symm hkj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hμ0 : μ = 0 := by simpa [w] using hall 0
    simpa [w, hμ0] using hall r.succ
  let B_p : Module.Basis (Fin n) ℝ E :=
    basisOfLinearIndependentOfCardEqFinrank hli_p
      ((Fintype.card_fin n).trans finrank_euclideanSpace_fin.symm)
  let B_q : Module.Basis (Fin n) ℝ E :=
    basisOfLinearIndependentOfCardEqFinrank hli_q
      ((Fintype.card_fin n).trans finrank_euclideanSpace_fin.symm)
  let T : E ≃ₗ[ℝ] E := B_p.equiv B_q (Equiv.refl (Fin n))
  have hT_succ : ∀ r : Fin n, T (B_p r) = B_q r := fun r ↦ by simp [T]
  have hBp : ∀ r : Fin n, B_p r = p r.succ := fun r ↦ by simp [B_p]
  have hBq : ∀ r : Fin n, B_q r = q r.succ := fun r ↦ by simp [B_q]
  have hT_vert : ∀ j : Fin (n + 1), T (p j) = q j := by
    refine Fin.cases ?_ (fun r ↦ by rw [← hBp r, ← hBq r, hT_succ r])
    have hp0 : p 0 = -∑ r : Fin n, p r.succ :=
      eq_neg_of_add_eq_zero_left (Fin.sum_univ_succ p ▸ hsum_p)
    have hq0 : q 0 = -∑ r : Fin n, q r.succ :=
      eq_neg_of_add_eq_zero_left (Fin.sum_univ_succ q ▸ hsum_q)
    rw [hp0, hq0, map_neg, map_sum]
    refine neg_inj.mpr (Finset.sum_congr rfl fun r _ ↦ ?_)
    rw [← hBp r, ← hBq r, hT_succ r]
  refine ⟨{ T with
    norm_map' := fun x ↦ by
      have hsq : ‖T x‖ ^ 2 = ‖x‖ ^ 2 := by
        conv_lhs => rw [← B_p.sum_repr x, map_sum]
        conv_rhs => rw [← B_p.sum_repr x]
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
          sum_inner, sum_inner]
        refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
        rw [inner_sum, inner_sum]
        refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
        rw [map_smul, map_smul, hT_succ, hT_succ, hBp, hBp, hBq, hBq,
          real_inner_smul_left, real_inner_smul_right,
          real_inner_smul_left, real_inner_smul_right]
        dsimp only [q]
        rw [inner_projFirstCoords_of_orthonormal hu_orth hu_last]
        have hp_in : ⟪p r₁.succ, p r₂.succ⟫ =
            (if r₁.succ = r₂.succ then (1 : ℝ) else 0) - 1 / ((n : ℝ) + 1) := by
          dsimp only [p]
          rw [canonicalSimplexVertex, canonicalSimplexVertex,
            (zeroSumIso n).inner_map_map, inner_zeroSumVertex_self]
        rw [hp_in]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }, hT_vert⟩

/-- **Origin-centered regular simplex body** $\Delta_u \subset \mathbb{R}^n$ ($n \ge 1$) spanned by
$w_j = \frac{2}{n}\sqrt{n + 1} \, \pi_{\mathbb{R}^n}(u_j)$ for an orthonormal frame $u$ on $S^n$
with $(u_j)_{n+1} = (n + 1)^{-1/2}$. -/
def orthonormalSimplexBody {n : ℕ} (hn : 1 ≤ n)
    (u : Fin (n + 1) → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (hu_orth : Orthonormal ℝ (fun j ↦ (u j).1))
    (hu_last : ∀ j : Fin (n + 1), (u j).1 (Fin.last n) = (Real.sqrt ((n : ℝ) + 1))⁻¹) :
    ConvexBody (EuclideanSpace ℝ (Fin n)) :=
  let hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let s : ℝ := (2 / (n : ℝ)) * Real.sqrt ((n : ℝ) + 1)
  let hs_ne : s ≠ 0 := mul_ne_zero (div_ne_zero two_ne_zero hn_pos.ne')
    (Real.sqrt_pos.mpr (by positivity)).ne'
  mapLinearEquiv
    ((orthonormalSimplexIso hn hu_orth hu_last).1.toLinearEquiv.trans
      (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin n)) s hs_ne))
    (canonicalCenteredSimplex n)

/-- Underlying set of `orthonormalSimplexBody`: equals `convexHull ℝ (Set.range
(orthonormalSimplexVertex u))`. -/
theorem coe_orthonormalSimplexBody {n : ℕ} (hn : 1 ≤ n)
    (u : Fin (n + 1) → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (hu_orth : Orthonormal ℝ (fun j ↦ (u j).1))
    (hu_last : ∀ j : Fin (n + 1), (u j).1 (Fin.last n) = (Real.sqrt ((n : ℝ) + 1))⁻¹) :
    (orthonormalSimplexBody hn u hu_orth hu_last : Set (EuclideanSpace ℝ (Fin n))) =
      convexHull ℝ (Set.range (orthonormalSimplexVertex u)) := by
  rw [orthonormalSimplexBody, coe_mapLinearEquiv, canonicalCenteredSimplex_eq_convexHull]
  set L := (orthonormalSimplexIso hn hu_orth hu_last).1.toLinearEquiv.trans
    (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin n))
      ((2 / (n : ℝ)) * Real.sqrt ((n : ℝ) + 1))
      (mul_ne_zero (div_ne_zero two_ne_zero (Nat.cast_pos.mpr hn).ne')
        (Real.sqrt_pos.mpr (by positivity)).ne'))
  have himg := L.toLinearMap.image_convexHull (Set.range (canonicalSimplexVertex n))
  change (L.toLinearMap : _ → _) '' convexHull ℝ (Set.range (canonicalSimplexVertex n)) = _
  rw [himg, ← Set.range_comp]
  congr 1; congr 1; funext j
  dsimp [L, orthonormalSimplexVertex]
  rw [(orthonormalSimplexIso hn hu_orth hu_last).2 j, LinearEquiv.smulOfNeZero_apply]

/-- `orthonormalSimplexBody` is an origin-centered simplex (`IsCenteredSimplex`). -/
theorem isCenteredSimplex_orthonormalSimplexBody {n : ℕ} (hn : 1 ≤ n)
    (u : Fin (n + 1) → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (hu_orth : Orthonormal ℝ (fun j ↦ (u j).1))
    (hu_last : ∀ j : Fin (n + 1), (u j).1 (Fin.last n) = (Real.sqrt ((n : ℝ) + 1))⁻¹) :
    IsCenteredSimplex (orthonormalSimplexBody hn u hu_orth hu_last) := by
  rw [orthonormalSimplexBody, isCenteredSimplex_mapLinearEquiv_iff]
  exact isCenteredSimplex_canonicalCenteredSimplex n

/-- Exact volume of `orthonormalSimplexBody`:
$|\Delta_u| = \left(\frac{2}{n}\right)^n \frac{(n + 1)^{(n+1)/2}}{n!}$. -/
theorem volume_real_orthonormalSimplexBody {n : ℕ} (hn : 1 ≤ n)
    (u : Fin (n + 1) → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (hu_orth : Orthonormal ℝ (fun j ↦ (u j).1))
    (hu_last : ∀ j : Fin (n + 1), (u j).1 (Fin.last n) = (Real.sqrt ((n : ℝ) + 1))⁻¹) :
    volume.real (orthonormalSimplexBody hn u hu_orth hu_last : Set (EuclideanSpace ℝ (Fin n))) =
      (2 / (n : ℝ)) ^ n * ((n : ℝ) + 1) ^ (((n : ℝ) + 1) / 2) / (n.factorial : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set N : ℝ := (n : ℝ) + 1
  have hN_pos : 0 < N := by positivity
  set s : ℝ := (2 / (n : ℝ)) * Real.sqrt N
  have hs_pos : 0 < s := mul_pos (div_pos two_pos hn_pos) (Real.sqrt_pos.mpr hN_pos)
  let U := (orthonormalSimplexIso hn hu_orth hu_last).1
  have hset : (orthonormalSimplexBody hn u hu_orth hu_last : Set (EuclideanSpace ℝ (Fin n))) =
      s • (U '' (canonicalCenteredSimplex n : Set (EuclideanSpace ℝ (Fin n)))) := by
    rw [orthonormalSimplexBody, coe_mapLinearEquiv]
    ext z
    simp only [mem_image, LinearEquiv.trans_apply, LinearIsometryEquiv.coe_toLinearEquiv,
      mem_smul_set]
    exact ⟨by rintro ⟨x, hx, rfl⟩; exact ⟨U x, ⟨x, hx, rfl⟩, rfl⟩,
      by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩⟩
  have hvol_U : volume.real (U '' (canonicalCenteredSimplex n : Set (EuclideanSpace ℝ (Fin n)))) =
      volume.real (canonicalCenteredSimplex n : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [measureReal_def, measureReal_def]
    have hpre : U.symm ⁻¹' (canonicalCenteredSimplex n : Set (EuclideanSpace ℝ (Fin n))) =
        U '' (canonicalCenteredSimplex n : Set (EuclideanSpace ℝ (Fin n))) := by
      ext z; simp only [mem_preimage, mem_image]
      exact ⟨fun hz ↦ ⟨U.symm z, hz, U.apply_symm_apply z⟩,
        by rintro ⟨x, hx, rfl⟩; simpa using hx⟩
    rw [← hpre, U.symm.measurePreserving.measure_preimage
      (canonicalCenteredSimplex n).isClosed.measurableSet.nullMeasurableSet]
  rw [hset, measureReal_def, Measure.addHaar_smul volume s, finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ← measureReal_def, hvol_U, volume_real_canonicalCenteredSimplex,
    abs_pow, abs_of_pos hs_pos, ENNReal.toReal_ofReal (pow_nonneg hs_pos.le n)]
  dsimp [s]
  rw [mul_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast (N ^ ((1 : ℝ) / 2)) n,
    ← Real.rpow_mul hN_pos.le, mul_div_assoc', mul_assoc ((2 / (n : ℝ)) ^ n),
    ← Real.rpow_add hN_pos]
  congr 2; congr 1; dsimp [N]; ring

end Papers.arxiv_2310_12413


module

public import Papers.arxiv_2302_12703.PolymatroidBridge
public import PaperLib.Geometry.Convex.Polytope.NormalCone
public import PaperLib.Geometry.Convex.Polytope.SimplicialDuality

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Data.Finset.Sort

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jürgen Herzog, Takayuki Hibi, "Reflexive
   polytopes and discrete polymatroids", arXiv:2302.12703 (v1), https://arxiv.org/abs/2302.12703v1.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2302_12703/README.md.
-/

/-!
# Independence Polytopes and Reflexivity up to Shift

Develops the polyhedral theory of the independence polytope `independencePolytope P` of a discrete
polymatroid `P` in `EuclideanSpace ℝ (Fin d)` together with lattice-vertex, polar, and
shift-invariant reflexivity characterizations.

## Main declarations

- `Papers.arxiv_2302_12703.independencePolytope` and
  `Papers.arxiv_2302_12703.IsDiscretePolymatroid.mem_independencePolytope_iff`: convex hull of a
  discrete polymatroid in `EuclideanSpace ℝ (Fin d)` and its rank-inequality H-representation.
- `Papers.arxiv_2302_12703.isFullDimensional_independencePolytope`,
  `Papers.arxiv_2302_12703.finrank_vectorSpan_independencePolytope`, and
  `Papers.arxiv_2302_12703.IsDiscretePolymatroid.mem_interior_independencePolytope_iff`:
  dimension `d` under `∀ i, unitVec d i ∈ P` and unconditional interior inequality
  characterization.
- `Papers.arxiv_2302_12703.isLatticePolytope_iff_isPolytope_extremePoints`,
  `Papers.arxiv_2302_12703.isReflexivePolytope_iff_oneSidedPolar`,
  `Papers.arxiv_2302_12703.IsReflexiveUpToShift`, and
  `Papers.arxiv_2302_12703.IsReflexiveUpToShift.exists_int_vadd`: equivalence between convex-hull
  and vertex-integrality lattice polytope definitions, polar characterization of centered reflexive
  polytopes, reflexivity up to parallel shift, and integrality of reflexive shift vectors.

## Source correspondence

- `main.tex` (`arXiv:2302.12703v1`, Section 1, lines 291–293):
  lattice polytopes, dual polytope `P^∨`, centered and shift-invariant reflexive polytopes,
  independence polytope `P_P` of dimension `d`, and J. Herzog and T. Hibi, *Discrete polymatroids*,
  J. Algebraic Combin. 16 (2002), 239–268 (Theorem 3.4).

## Formalization Notes

None.
-/

public section

open Set Finset Function
open scoped Pointwise RealInnerProductSpace

namespace Papers.arxiv_2302_12703

private lemma finset_sum_smul_apply {α : Type*} {d : ℕ} (s : Finset α) (w : α → ℝ)
    (z : α → EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (∑ a ∈ s, w a • z a) i = ∑ a ∈ s, w a * z a i := by
  classical
  induction s using Finset.induction_on <;> simp_all

private lemma extremePoints_vadd {d : ℕ} (v : EuclideanSpace ℝ (Fin d))
    (S : Set (EuclideanSpace ℝ (Fin d))) :
    (v +ᵥ S).extremePoints ℝ = v +ᵥ S.extremePoints ℝ := by
  ext y
  obtain ⟨x, rfl⟩ := (Equiv.addLeft v).surjective y
  change (v + x) ∈ (v +ᵥ S).extremePoints ℝ ↔ (v + x) ∈ v +ᵥ S.extremePoints ℝ
  have heq : (v + x ∈ v +ᵥ S.extremePoints ℝ) ↔ x ∈ S.extremePoints ℝ := by
    simp [Set.mem_vadd_set, vadd_eq_add]
  rw [heq]
  refine ⟨fun ⟨hvx, hex⟩ ↦ ⟨by simpa [Set.mem_vadd_set] using hvx, fun a ha b hb hxseg ↦ ?_⟩,
    fun ⟨hxS, hex⟩ ↦ ⟨⟨x, hxS, rfl⟩, fun a ha b hb hvxseg ↦ ?_⟩⟩
  · obtain ⟨r, s, hr, hs, hrs, hab⟩ := hxseg
    have heq' := hex ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
      ⟨r, s, hr, hs, hrs, by
        simp only [vadd_eq_add] at *
        rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hrs, one_smul, hab]⟩
    simpa [vadd_eq_add] using heq'
  · obtain ⟨a', ha', rfl⟩ := ha
    obtain ⟨b', hb', rfl⟩ := hb
    obtain ⟨r, s, hr, hs, hrs, hab⟩ := hvxseg
    have hxseg' : x ∈ openSegment ℝ a' b' := ⟨r, s, hr, hs, hrs, by
      simp only [vadd_eq_add] at hab ⊢
      have h1 : r • (v + a') + s • (v + b') = v + (r • a' + s • b') := by
        rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hrs, one_smul]
      rw [h1] at hab
      exact add_left_cancel hab⟩
    rw [hex ha' hb' hxseg']
    rfl

/-! ### 1. Independence polytope and V=H representation -/

section IndependencePolytope

/-- The independence polytope of `P ⊆ Fin d → ℕ`, defined as the lattice polytope
`conv(natToEuclidean '' P) ⊆ EuclideanSpace ℝ (Fin d)`. -/
noncomputable def independencePolytope {d : ℕ} (P : Finset (Fin d → ℕ)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  AlgebraicGeometry.latticePolytope (P.image natToInt)

/-- Definitional unfolding of `independencePolytope`. -/
theorem independencePolytope_def {d : ℕ} (P : Finset (Fin d → ℕ)) :
    independencePolytope P = AlgebraicGeometry.latticePolytope (P.image natToInt) := by rfl

/-- Every element `u ∈ P` embeds into `independencePolytope P`. -/
theorem natToEuclidean_mem_independencePolytope {d : ℕ} {P : Finset (Fin d → ℕ)}
    {u : Fin d → ℕ} (hu : u ∈ P) : natToEuclidean u ∈ independencePolytope P := by
  rw [independencePolytope_def, natToEuclidean_def]
  exact AlgebraicGeometry.intToEuclidean_mem_latticePolytope (Finset.mem_image_of_mem natToInt hu)

/-- `independencePolytope P` is a lattice polytope. -/
theorem isLatticePolytope_independencePolytope {d : ℕ} (P : Finset (Fin d → ℕ)) :
    AlgebraicGeometry.IsLatticePolytope (independencePolytope P) := by
  rw [independencePolytope_def]
  exact AlgebraicGeometry.isLatticePolytope_latticePolytope _

/-- `independencePolytope P` is a convex polytope. -/
theorem isPolytope_independencePolytope {d : ℕ} (P : Finset (Fin d → ℕ)) :
    Convex.IsPolytope (independencePolytope P) :=
  ⟨(P.image natToInt).image (AlgebraicGeometry.intToEuclidean d), by
    rw [Finset.coe_image, independencePolytope_def, AlgebraicGeometry.latticePolytope_def]⟩

/-- `independencePolytope P` is compact. -/
theorem isCompact_independencePolytope {d : ℕ} (P : Finset (Fin d → ℕ)) :
    IsCompact (independencePolytope P) := by
  rw [independencePolytope_def]
  exact AlgebraicGeometry.isCompact_latticePolytope _

/-- `independencePolytope P` is convex. -/
theorem convex_independencePolytope {d : ℕ} (P : Finset (Fin d → ℕ)) :
    Convex ℝ (independencePolytope P) := by
  rw [independencePolytope_def]
  exact AlgebraicGeometry.convex_latticePolytope _

/-- H-representation of the independence polytope: for a discrete polymatroid `P`,
`x ∈ independencePolytope P` if and only if `0 ≤ x i` for all `i` and
`∑ i ∈ A, x i ≤ groundRank P A` for all `A : Finset (Fin d)`. -/
theorem IsDiscretePolymatroid.mem_independencePolytope_iff {d : ℕ} {P : Finset (Fin d → ℕ)}
    (hP : IsDiscretePolymatroid P) {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ independencePolytope P ↔
      (∀ i : Fin d, 0 ≤ x i) ∧ ∀ A : Finset (Fin d), ∑ i ∈ A, x i ≤ (groundRank P A : ℝ) := by
  refine ⟨fun hx ↦ ?_, fun ⟨hx_nn, hx_rk⟩ ↦ ?_⟩
  · have hconv : Convex ℝ {y : EuclideanSpace ℝ (Fin d) |
        (∀ i : Fin d, 0 ≤ y i) ∧ ∀ A : Finset (Fin d), ∑ i ∈ A, y i ≤ (groundRank P A : ℝ)} := by
      intro y₁ hy₁ y₂ hy₂ a b ha hb hab
      refine ⟨fun i ↦ by
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          exact add_nonneg (mul_nonneg ha (hy₁.1 i)) (mul_nonneg hb (hy₂.1 i)),
        fun A ↦ by
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum]
          nlinarith [hy₁.2 A, hy₂.2 A]⟩
    rw [independencePolytope_def, AlgebraicGeometry.latticePolytope_def] at hx
    refine convexHull_min (fun z hz ↦ ?_) hconv hx
    rcases hz with ⟨w, hw, rfl⟩
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hw)
    refine ⟨fun i ↦ by simp, fun A ↦ ?_⟩
    simp only [AlgebraicGeometry.intToEuclidean_apply, natToInt_apply]
    exact_mod_cast sum_le_groundRank hu A
  · by_contra hx_not
    obtain ⟨f, t, hft_P, hft_x⟩ := geometric_hahn_banach_closed_point
      (convex_independencePolytope P) (isCompact_independencePolytope P).isClosed hx_not
    let c : EuclideanSpace ℝ (Fin d) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm f
    have hinner : ∀ y : EuclideanSpace ℝ (Fin d), f y = inner ℝ y c := fun y ↦ by
      rw [real_inner_comm]; exact InnerProductSpace.toDual_symm_apply.symm
    have hc_P : ∀ u ∈ P, ∑ i : Fin d, c i * (u i : ℝ) < t := fun u hu ↦ by
      have hlt := hft_P (natToEuclidean u) (natToEuclidean_mem_independencePolytope hu)
      rw [hinner, PiLp.inner_apply] at hlt
      simpa [real_inner_comm] using hlt
    have hc_x : t < ∑ i : Fin d, c i * x i := by
      have hlt := hft_x
      rw [hinner, PiLp.inner_apply] at hlt
      simpa [real_inner_comm] using hlt
    let V : Finset ℝ := (Finset.univ.image fun i : Fin d ↦ c i).filter (0 < ·)
    by_cases hV_empty : V = ∅
    · have hc_le0 : ∀ i : Fin d, c i ≤ 0 := fun i ↦ by
        by_contra! hpos
        have hiV : c i ∈ V :=
          Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), hpos⟩
        rw [hV_empty] at hiV
        exact Finset.notMem_empty _ hiV
      have h0_lt : (0 : ℝ) < t := by
        simpa using hc_P 0 hP.zero_mem
      have hcx_le0 : ∑ i : Fin d, c i * x i ≤ 0 :=
        Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonpos_of_nonneg (hc_le0 i) (hx_nn i)
      linarith
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, V.card = m ∧ 0 < m :=
        ⟨V.card, rfl, (Finset.nonempty_iff_ne_empty.mpr hV_empty).card_pos⟩
      let v : Fin m ↪o ℝ := V.orderEmbOfFin hm.1
      let A : Fin m → Finset (Fin d) := fun j ↦ Finset.univ.filter fun i ↦ v j ≤ c i
      let S : Fin m → Finset (Fin d) := fun r ↦ A (Fin.rev r)
      have hSmono : Monotone S := by
        intro r₁ r₂ hr i hi
        simp only [S, A, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        have hrev : Fin.rev r₂ ≤ Fin.rev r₁ := Fin.rev_le_rev.mpr hr
        exact (v.monotone hrev).trans hi
      obtain ⟨b, hb, hb_tight⟩ := hP.exists_base_forall_sum_eq_chain S hSmono
      let b' : Fin d → ℕ := fun i ↦ if 0 < c i then b i else 0
      have hb'P : b' ∈ P := hP.mem_of_le (discreteBases_subset P hb) fun i ↦ by
        by_cases hci : 0 < c i <;> simp [b', hci]
      let δ : Fin m → ℝ := fun j ↦ if hj : j.1 = 0 then v j else v j - v ⟨j.1 - 1, by omega⟩
      have hδ_pos : ∀ j : Fin m, 0 < δ j := fun j ↦ by
        dsimp only [δ]
        split_ifs with hj0
        · have hvj : v j ∈ V := Finset.orderEmbOfFin_mem V hm.1 j
          exact (Finset.mem_filter.mp hvj).2
        · have hlt : (⟨j.1 - 1, by omega⟩ : Fin m) < j := Fin.mk_lt_mk.mpr (by omega)
          exact sub_pos.mpr (v.strictMono hlt)
      have hlayer : ∀ i : Fin d,
          max (c i) 0 = ∑ j : Fin m, if v j ≤ c i then δ j else 0 := fun i ↦ by
        by_cases hci : 0 < c i
        · have hciV : c i ∈ V :=
            Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), hci⟩
          have hc_range : c i ∈ Set.range v := by
            rw [Finset.range_orderEmbOfFin V hm.1]; exact hciV
          obtain ⟨j₀, hj₀⟩ := hc_range
          have hcond : ∀ j : Fin m, (v j ≤ c i) ↔ j.1 ≤ j₀.1 := fun j ↦ by
            rw [← hj₀, v.le_iff_le]; rfl
          have hsum_le : ∀ (k : ℕ) (hk : k < m),
              (∑ j : Fin m, if j.1 ≤ k then δ j else 0) = v ⟨k, hk⟩ := by
            intro k hk
            induction k with
            | zero =>
              have heq : (Finset.univ : Finset (Fin m)).filter (fun j : Fin m ↦ j.1 ≤ 0) =
                  {⟨0, hk⟩} := by ext j; simp [Fin.ext_iff]
              rw [← Finset.sum_filter, heq, Finset.sum_singleton]
              simp [δ]
            | succ k ihk =>
              have hlt : k < m := by omega
              have hfilt : (Finset.univ : Finset (Fin m)).filter (fun j : Fin m ↦ j.1 ≤ k + 1) =
                  insert ⟨k + 1, hk⟩
                    ((Finset.univ : Finset (Fin m)).filter (fun j : Fin m ↦ j.1 ≤ k)) := by
                ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                  Fin.ext_iff]; omega
              rw [← Finset.sum_filter, hfilt, Finset.sum_insert (by simp), Finset.sum_filter,
                ihk hlt]
              simp [δ]
          rw [max_eq_left hci.le]
          refine Eq.trans hj₀.symm (Eq.trans (hsum_le j₀.1 j₀.2).symm ?_)
          exact Finset.sum_congr rfl fun j _ ↦ by simp [hcond j]
        · rw [max_eq_right (not_lt.mp hci)]
          symm
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have hvj : 0 < v j := (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem V hm.1 j)).2
          have hnot : ¬ v j ≤ c i := by linarith [not_lt.mp hci]
          simp [hnot]
      have hb_sum : ∑ i : Fin d, c i * (b' i : ℝ) =
          ∑ j : Fin m, δ j * (groundRank P (A j) : ℝ) := by
        have hpos_part : ∑ i : Fin d, c i * (b' i : ℝ) =
            ∑ i : Fin d, max (c i) 0 * (b i : ℝ) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hci : 0 < c i
          · simp [b', hci, max_eq_left hci.le]
          · simp [b', hci, max_eq_right (not_lt.mp hci)]
        rw [hpos_part]
        simp_rw [hlayer, Finset.sum_mul, ite_mul, zero_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hsub : ∑ i : Fin d, (if v j ≤ c i then δ j * (b i : ℝ) else 0) =
            δ j * ∑ i ∈ A j, (b i : ℝ) := by
          rw [← Finset.sum_filter, Finset.mul_sum]
        have hAj : ∑ i ∈ A j, b i = groundRank P (A j) := by
          have := hb_tight (Fin.rev j)
          simpa [S] using this
        rw [hsub, show (∑ i ∈ A j, (b i : ℝ)) = (groundRank P (A j) : ℝ) by exact_mod_cast hAj]
      have hx_sum : ∑ i : Fin d, c i * x i ≤ ∑ j : Fin m, δ j * (groundRank P (A j) : ℝ) := by
        have hle1 : ∑ i : Fin d, c i * x i ≤ ∑ i : Fin d, max (c i) 0 * x i :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (le_max_left _ _) (hx_nn i)
        have hpos_part : ∑ i : Fin d, max (c i) 0 * x i =
            ∑ j : Fin m, δ j * ∑ i ∈ A j, x i := by
          simp_rw [hlayer, Finset.sum_mul, ite_mul, zero_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.sum_filter, Finset.mul_sum]
        have hle2 : ∑ j : Fin m, δ j * ∑ i ∈ A j, x i ≤
            ∑ j : Fin m, δ j * (groundRank P (A j) : ℝ) :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hx_rk (A j)) (hδ_pos j).le
        exact hle1.trans (hpos_part ▸ hle2)
      have hb'_lt := hc_P b' hb'P
      linarith

/-- If `unitVec d i ∈ P` for every `i`, then `1 ≤ groundRank P {i}` for every `i`. -/
theorem one_le_groundRank_singleton {d : ℕ} {P : Finset (Fin d → ℕ)}
    (hunit : ∀ i : Fin d, unitVec d i ∈ P) (i : Fin d) : 1 ≤ groundRank P {i} := by
  simpa using sum_le_groundRank (hunit i) {i}

/-- Under `∀ i, unitVec d i ∈ P`, the independence polytope `independencePolytope P` is
full-dimensional (`affineSpan ℝ (independencePolytope P) = ⊤`). -/
theorem isFullDimensional_independencePolytope {d : ℕ} {P : Finset (Fin d → ℕ)}
    (hP : IsDiscretePolymatroid P) (hunit : ∀ i : Fin d, unitVec d i ∈ P) :
    Convex.IsFullDimensional (independencePolytope P) := by
  rw [Convex.isFullDimensional_iff, eq_top_iff]
  intro x _
  have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ affineSpan ℝ (independencePolytope P) :=
    subset_affineSpan ℝ _ (by simpa using natToEuclidean_mem_independencePolytope hP.zero_mem)
  have he : ∀ i : Fin d,
      EuclideanSpace.single i (1 : ℝ) ∈ (affineSpan ℝ (independencePolytope P)).direction := by
    intro i
    have hi : EuclideanSpace.single i (1 : ℝ) ∈ independencePolytope P := by
      simpa using natToEuclidean_mem_independencePolytope (hunit i)
    simpa [vsub_eq_sub, sub_zero] using
      AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ hi) h0
  have hx_dir : x ∈ (affineSpan ℝ (independencePolytope P)).direction := by
    have hsum : ∑ i : Fin d, x i • EuclideanSpace.single i (1 : ℝ) = x := by
      ext j
      rw [finset_sum_smul_apply]
      have hterm : ∀ i : Fin d,
          x i * (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin d)) j =
            if i = j then x j else 0 := fun i ↦ by
        rw [← natToEuclidean_unitVec, natToEuclidean_apply, unitVec_apply]
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij, Ne.symm hij]
      simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [← hsum]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (x i) (he i)
  simpa using AffineSubspace.vadd_mem_of_mem_direction hx_dir h0

/-- Under `∀ i, unitVec d i ∈ P`, the vector span of `independencePolytope P` has dimension `d`. -/
theorem finrank_vectorSpan_independencePolytope {d : ℕ} {P : Finset (Fin d → ℕ)}
    (hP : IsDiscretePolymatroid P) (hunit : ∀ i : Fin d, unitVec d i ∈ P) :
    Module.finrank ℝ (vectorSpan ℝ (independencePolytope P)) = d := by
  rw [← direction_affineSpan,
    Convex.isFullDimensional_iff.mp (isFullDimensional_independencePolytope hP hunit),
    AffineSubspace.direction_top, finrank_top, finrank_euclideanSpace_fin]

/-- Interior characterization of `independencePolytope P`:
`x ∈ interior (independencePolytope P)` iff `0 < x i` for all `i` and
`∑ i ∈ A, x i < groundRank P A` for every nonempty `A : Finset (Fin d)`. -/
theorem IsDiscretePolymatroid.mem_interior_independencePolytope_iff {d : ℕ}
    {P : Finset (Fin d → ℕ)} (hP : IsDiscretePolymatroid P) {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ interior (independencePolytope P) ↔
      (∀ i : Fin d, 0 < x i) ∧
        ∀ A : Finset (Fin d), A.Nonempty → ∑ i ∈ A, x i < (groundRank P A : ℝ) := by
  refine ⟨fun hx ↦ ?_, fun ⟨hx_pos, hx_lt⟩ ↦ ?_⟩
  · obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
    let ε : ℝ := r / 2
    have hε_pos : 0 < ε := half_pos hr_pos
    refine ⟨fun i ↦ ?_, fun A ⟨i, hiA⟩ ↦ ?_⟩
    · have hmem : x - ε • EuclideanSpace.single i (1 : ℝ) ∈ independencePolytope P := by
        refine hr_ball ?_
        rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
          Real.norm_of_nonneg hε_pos.le, PiLp.norm_single, norm_one, mul_one]
        exact half_lt_self hr_pos
      have hnn := (hP.mem_independencePolytope_iff.mp hmem).1 i
      have h1 : (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin d)) i = 1 := by
        rw [← natToEuclidean_unitVec, natToEuclidean_apply, unitVec_apply]; simp
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, h1, mul_one] at hnn
      linarith
    · have hmem : x + ε • EuclideanSpace.single i (1 : ℝ) ∈ independencePolytope P := by
        refine hr_ball ?_
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hε_pos.le, PiLp.norm_single, norm_one, mul_one]
        exact half_lt_self hr_pos
      have hrk := (hP.mem_independencePolytope_iff.mp hmem).2 A
      have hsum : ∑ j ∈ A, (x + ε • EuclideanSpace.single i (1 : ℝ)) j =
          (∑ j ∈ A, x j) + ε := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum]
        have he1 : ∑ j ∈ A, (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin d)) j = 1 := by
          have hpt : ∀ j, (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin d)) j =
              if j = i then 1 else 0 := fun j ↦ by
            rw [← natToEuclidean_unitVec, natToEuclidean_apply, unitVec_apply]
            split_ifs <;> simp
          simp_rw [hpt, Finset.sum_ite_eq']
          simp [hiA]
        rw [he1, mul_one]
      linarith
  · have hcont_sum : ∀ A : Finset (Fin d),
        Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦ ∑ i ∈ A, y i) := fun A ↦ by
      classical
      induction A using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert a s has ih =>
        simp_rw [Finset.sum_insert has]
        exact (PiLp.continuous_apply 2 _ a).add ih
    let U : Set (EuclideanSpace ℝ (Fin d)) :=
      (⋂ i : Fin d, {y | 0 < y i}) ∩
        (⋂ A ∈ (Finset.univ : Finset (Finset (Fin d))).filter Finset.Nonempty,
          {y | ∑ i ∈ A, y i < (groundRank P A : ℝ)})
    have hU_open : IsOpen U := by
      refine IsOpen.inter ?_ ?_
      · exact isOpen_iInter_of_finite fun i ↦
          isOpen_lt continuous_const (PiLp.continuous_apply 2 _ i)
      · exact isOpen_biInter_finset fun A _ ↦ isOpen_lt (hcont_sum A) continuous_const
    have hU_sub : U ⊆ independencePolytope P := fun y hy ↦ by
      rw [hP.mem_independencePolytope_iff]
      refine ⟨fun i ↦ ((Set.mem_iInter.mp hy.1) i).le, fun A ↦ ?_⟩
      rcases A.eq_empty_or_nonempty with rfl | hAne
      · simp
      · have hyA := Set.mem_iInter₂.mp hy.2 A (Finset.mem_filter.mpr ⟨Finset.mem_univ A, hAne⟩)
        exact hyA.le
    have hxU : x ∈ U := ⟨Set.mem_iInter.mpr hx_pos, Set.mem_iInter₂.mpr fun A hA ↦
      hx_lt A (Finset.mem_filter.mp hA).2⟩
    exact interior_maximal hU_sub hU_open hxU

end IndependencePolytope

/-! ### 2. Lattice vertices, polar duality, and shift-invariant reflexivity -/

section ReflexiveUpToShift

/-- Equivalence between `AlgebraicGeometry.IsLatticePolytope` and being a convex polytope whose
vertices (`extremePoints ℝ`) lie in the integer lattice `intToEuclidean d`. -/
theorem isLatticePolytope_iff_isPolytope_extremePoints {d : ℕ}
    (Q : Set (EuclideanSpace ℝ (Fin d))) :
    AlgebraicGeometry.IsLatticePolytope Q ↔
      Convex.IsPolytope Q ∧
        ∀ x ∈ Q.extremePoints ℝ, ∃ z : Fin d → ℤ, AlgebraicGeometry.intToEuclidean d z = x := by
  constructor
  · rintro ⟨S, rfl⟩
    refine ⟨⟨S.image (AlgebraicGeometry.intToEuclidean d), by
        rw [Finset.coe_image, AlgebraicGeometry.latticePolytope_def]⟩, fun x hx ↦ ?_⟩
    obtain ⟨z, -, rfl⟩ := by
      simpa [AlgebraicGeometry.latticePolytope_def] using extremePoints_convexHull_subset hx
    exact ⟨z, rfl⟩
  · rintro ⟨hpoly, hext⟩
    classical
    have hfin := hpoly.extremePoints_finite
    let E : Finset (EuclideanSpace ℝ (Fin d)) := hfin.toFinset
    let S : Finset (Fin d → ℤ) :=
      E.attach.image fun x ↦ (hext x.1 (hfin.mem_toFinset.mp x.2)).choose
    refine ⟨S, ?_⟩
    rw [hpoly.convexHull_extremePoints, AlgebraicGeometry.latticePolytope_def]
    congr 1
    ext x
    simp only [S, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_attach, true_and,
      Subtype.exists]
    constructor
    · intro hx
      refine ⟨(hext x hx).choose, ⟨x, hfin.mem_toFinset.mpr hx, rfl⟩, (hext x hx).choose_spec⟩
    · rintro ⟨z, ⟨y, hyE, rfl⟩, rfl⟩
      have hy : y ∈ Q.extremePoints ℝ := hfin.mem_toFinset.mp hyE
      rwa [(hext y hy).choose_spec]

/-- A polytope `Q ⊆ EuclideanSpace ℝ (Fin d)` is reflexive up to parallel shift if `Q` is a
full-dimensional lattice polytope admitting a translate `v +ᵥ Q` that is a centered reflexive
polytope (`AlgebraicGeometry.IsReflexivePolytope`). -/
def IsReflexiveUpToShift {d : ℕ} (Q : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  AlgebraicGeometry.IsLatticePolytope Q ∧ Convex.IsFullDimensional Q ∧
    ∃ v : EuclideanSpace ℝ (Fin d), AlgebraicGeometry.IsReflexivePolytope (v +ᵥ Q)

/-- Definitional unfolding of `IsReflexiveUpToShift`. -/
theorem isReflexiveUpToShift_def {d : ℕ} (Q : Set (EuclideanSpace ℝ (Fin d))) :
    IsReflexiveUpToShift Q ↔
      AlgebraicGeometry.IsLatticePolytope Q ∧ Convex.IsFullDimensional Q ∧
        ∃ v : EuclideanSpace ℝ (Fin d), AlgebraicGeometry.IsReflexivePolytope (v +ᵥ Q) := by rfl

/-- Characterization of `IsReflexiveUpToShift`. -/
@[simp, grind =] theorem isReflexiveUpToShift_iff {d : ℕ} {Q : Set (EuclideanSpace ℝ (Fin d))} :
    IsReflexiveUpToShift Q ↔
      AlgebraicGeometry.IsLatticePolytope Q ∧ Convex.IsFullDimensional Q ∧
        ∃ v : EuclideanSpace ℝ (Fin d), AlgebraicGeometry.IsReflexivePolytope (v +ᵥ Q) := by rfl

/-- Characterization of `AlgebraicGeometry.IsReflexivePolytope Q` via `oneSidedPolar`: `Q` is a
full-dimensional lattice polytope with `0 ∈ interior Q` whose one-sided polar
`InnerProductSpace.oneSidedPolar Q` is also a full-dimensional lattice polytope. -/
theorem isReflexivePolytope_iff_oneSidedPolar {d : ℕ} (Q : Set (EuclideanSpace ℝ (Fin d))) :
    AlgebraicGeometry.IsReflexivePolytope Q ↔
      AlgebraicGeometry.IsLatticePolytope Q ∧ Convex.IsFullDimensional Q ∧
        (0 : EuclideanSpace ℝ (Fin d)) ∈ interior Q ∧
        AlgebraicGeometry.IsLatticePolytope (InnerProductSpace.oneSidedPolar Q) ∧
        Convex.IsFullDimensional (InnerProductSpace.oneSidedPolar Q) := by
  have isFullDim_of_zero_int : ∀ R : Set (EuclideanSpace ℝ (Fin d)),
      (0 : EuclideanSpace ℝ (Fin d)) ∈ interior R → Convex.IsFullDimensional R := by
    intro R h0
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
    rw [Convex.isFullDimensional_iff, eq_top_iff]
    intro x _
    have h0R : (0 : EuclideanSpace ℝ (Fin d)) ∈ affineSpan ℝ R :=
      subset_affineSpan ℝ R (interior_subset h0)
    by_cases hx0 : x = 0
    · exact hx0 ▸ h0R
    · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      let t : ℝ := r / (2 * ‖x‖)
      have ht_pos : 0 < t := div_pos hr_pos (mul_pos zero_lt_two hxn)
      have htx : t • x ∈ R := hr_ball <| by
        rw [Metric.mem_ball, dist_zero_right, norm_smul t x, Real.norm_of_nonneg ht_pos.le]
        have hcalc : t * ‖x‖ = r / 2 := by dsimp [t]; field_simp [hxn.ne']
        exact hcalc ▸ half_lt_self hr_pos
      have hdir : t • x ∈ (affineSpan ℝ R).direction := by
        simpa [vsub_eq_sub, sub_zero] using
          AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ R htx) h0R
      have hx_dir : x ∈ (affineSpan ℝ R).direction := by
        simpa [inv_smul_smul₀ ht_pos.ne'] using (affineSpan ℝ R).direction.smul_mem t⁻¹ hdir
      simpa using AffineSubspace.vadd_mem_of_mem_direction hx_dir h0R
  have neg_lattice_iff : ∀ R : Set (EuclideanSpace ℝ (Fin d)),
      AlgebraicGeometry.IsLatticePolytope (-R) ↔ AlgebraicGeometry.IsLatticePolytope R := by
    have neg_mp : ∀ R : Set (EuclideanSpace ℝ (Fin d)),
        AlgebraicGeometry.IsLatticePolytope R → AlgebraicGeometry.IsLatticePolytope (-R) := by
      rintro R ⟨S, rfl⟩
      refine ⟨S.image Neg.neg, ?_⟩
      rw [AlgebraicGeometry.latticePolytope_def, AlgebraicGeometry.latticePolytope_def,
        Finset.coe_image]
      have himg : AlgebraicGeometry.intToEuclidean d '' (Neg.neg '' (S : Set (Fin d → ℤ))) =
          -(AlgebraicGeometry.intToEuclidean d '' (S : Set (Fin d → ℤ))) := by
        ext y
        simp only [Set.mem_image, Set.mem_neg]
        refine ⟨?_, ?_⟩
        · rintro ⟨w, ⟨z, hz, hw⟩, hy⟩
          exact ⟨z, hz, by rw [← hy, ← hw, map_neg, neg_neg]⟩
        · rintro ⟨z, hz, hy⟩
          exact ⟨-z, ⟨z, hz, rfl⟩, by rw [map_neg, hy, neg_neg]⟩
      rw [himg]
      have hmap := AffineMap.image_convexHull
        (f := ((-1 : ℝ) • LinearMap.id : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] _).toAffineMap)
        (AlgebraicGeometry.intToEuclidean d '' (S : Set (Fin d → ℤ)))
      simpa [Set.image_neg_eq_neg] using hmap
    exact fun R ↦ ⟨fun h ↦ by simpa using neg_mp (-R) h, neg_mp R⟩
  constructor
  · intro hQ
    refine ⟨hQ.isLatticePolytope, isFullDim_of_zero_int Q hQ.zero_mem_interior,
      hQ.zero_mem_interior, ?_, ?_⟩
    · have hb := hQ.isLatticePolytope_batyrevPolar
      rw [AlgebraicGeometry.batyrevPolar_eq_neg_oneSidedPolar] at hb
      exact (neg_lattice_iff _).mp hb
    · have h0b := hQ.zero_mem_interior_batyrevPolar
      rw [AlgebraicGeometry.batyrevPolar_eq_neg_oneSidedPolar] at h0b
      obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0b)
      have h0o : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (InnerProductSpace.oneSidedPolar Q) := by
        refine mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨r, hr_pos, fun y hy ↦ ?_⟩)
        have hmy : -y ∈ -InnerProductSpace.oneSidedPolar Q :=
          hr_ball (by simpa [Metric.mem_ball, dist_zero_right] using hy)
        simpa using hmy
      exact isFullDim_of_zero_int _ h0o
  · rintro ⟨hlat, _, h0, hpol_lat, _⟩
    refine ⟨hlat, h0, ?_⟩
    rw [AlgebraicGeometry.batyrevPolar_eq_neg_oneSidedPolar]
    exact (neg_lattice_iff _).mpr hpol_lat

/-- Any shift vector `v` turning a nonempty lattice polytope `Q` into a lattice polytope
`v +ᵥ Q` must itself lie in the integer lattice `intToEuclidean d`. -/
theorem exists_int_vadd_of_isLatticePolytope_vadd {d : ℕ}
    {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ : AlgebraicGeometry.IsLatticePolytope Q)
    (hQne : Q.Nonempty) {v : EuclideanSpace ℝ (Fin d)}
    (hvQ : AlgebraicGeometry.IsLatticePolytope (v +ᵥ Q)) :
    ∃ v₀ : Fin d → ℤ, AlgebraicGeometry.intToEuclidean d v₀ = v := by
  obtain ⟨S, rfl⟩ := hQ
  obtain ⟨T, hvT⟩ := hvQ
  have hpolyQ : Convex.IsPolytope (AlgebraicGeometry.latticePolytope S) :=
    ⟨S.image (AlgebraicGeometry.intToEuclidean d), by
      rw [Finset.coe_image, AlgebraicGeometry.latticePolytope_def]⟩
  have hQext_ne : ((AlgebraicGeometry.latticePolytope S).extremePoints ℝ).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hch := hpolyQ.convexHull_extremePoints
    rw [hemp, convexHull_empty] at hch
    rw [hch] at hQne
    simp at hQne
  obtain ⟨x, hx⟩ := hQext_ne
  obtain ⟨s₀, -, rfl⟩ := by
    simpa [AlgebraicGeometry.latticePolytope_def] using extremePoints_convexHull_subset hx
  have hvx_ext : v + AlgebraicGeometry.intToEuclidean d s₀ ∈
      (v +ᵥ AlgebraicGeometry.latticePolytope S).extremePoints ℝ := by
    rw [extremePoints_vadd]
    exact ⟨AlgebraicGeometry.intToEuclidean d s₀, hx, rfl⟩
  rw [hvT, AlgebraicGeometry.latticePolytope_def] at hvx_ext
  obtain ⟨t₀, -, ht₀⟩ := by
    simpa using extremePoints_convexHull_subset hvx_ext
  refine ⟨t₀ - s₀, ?_⟩
  rw [map_sub, ht₀, add_sub_cancel_right]

/-- If `Q` is nonempty and `IsReflexiveUpToShift Q`, then there is an integer lattice vector
`v₀ : Fin d → ℤ` such that `intToEuclidean d v₀ +ᵥ Q` is reflexive. -/
theorem IsReflexiveUpToShift.exists_int_vadd {d : ℕ}
    {Q : Set (EuclideanSpace ℝ (Fin d))} (hQne : Q.Nonempty)
    (hrefl : IsReflexiveUpToShift Q) :
    ∃ v₀ : Fin d → ℤ,
      AlgebraicGeometry.IsReflexivePolytope (AlgebraicGeometry.intToEuclidean d v₀ +ᵥ Q) := by
  rw [isReflexiveUpToShift_def] at hrefl
  obtain ⟨hlat, _, v, hv⟩ := hrefl
  obtain ⟨v₀, rfl⟩ := exists_int_vadd_of_isLatticePolytope_vadd hlat hQne hv.isLatticePolytope
  exact ⟨v₀, hv⟩

end ReflexiveUpToShift

end Papers.arxiv_2302_12703

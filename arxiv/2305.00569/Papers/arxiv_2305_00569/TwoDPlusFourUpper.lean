module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Antal Joós,
"Covering the Crosspolytope with Crosspolytopes", arXiv:2305.00569 (v1),
https://arxiv.org/abs/2305.00569v1. Original paper copyright (c) 2023 Antal Joós,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv_2305_00569/README.md.
-/

public import PaperLib.Geometry.Convex.HomotheticCovering.Basic
public import PaperLib.Geometry.Convex.HomotheticCovering.ChordDistance
public import PaperLib.Geometry.Convex.HomotheticCovering.CrossPolytope
public import PaperLib.Geometry.Convex.HomotheticCovering.CrossPolytopeFacets

/-!
# $(2d + 4)$-Translate Covering Configuration and General Upper Bound

Lean 4 formalization of the explicit $(2d + 4)$-translate covering configuration, facet node
points $n_{\sigma, k}$, and upper bound $\gamma_{2d + 4}^d(K^d) \le (2d - 3) / (2d - 1)$ for all
$d \ge 3$ from Antal Joós, *Covering the Crosspolytope with Crosspolytopes* (`arXiv:2305.00569v1`,
lines 477–493).

## Main declarations

- **Planar shift vectors & $(2d + 4)$-centre configuration**:
  `Papers.arxiv_2305_00569.planarShiftVec`,
  `Papers.arxiv_2305_00569.planarShiftVec_def`,
  `Papers.arxiv_2305_00569.planarShiftVec_apply`,
  `Papers.arxiv_2305_00569.l1Norm_planarShiftVec`,
  `Papers.arxiv_2305_00569.twoMulAddFourCenters`,
  `Papers.arxiv_2305_00569.twoMulAddFourCenters_def`,
  `Papers.arxiv_2305_00569.mem_twoMulAddFourCenters_iff`,
  `Papers.arxiv_2305_00569.card_twoMulAddFourCenters_le`.
- **Facet node points & general upper bound ($3 \le d$)**:
  `Papers.arxiv_2305_00569.crossFacetNodePoint`,
  `Papers.arxiv_2305_00569.crossFacetNodePoint_def`,
  `Papers.arxiv_2305_00569.crossFacetNodePoint_apply`,
  `Papers.arxiv_2305_00569.crossFacetNodePoint_mem_crossFacet`,
  `Papers.arxiv_2305_00569.isHomotheticCover_unitCrossPolytope_two_mul_add_four`,
  `Papers.arxiv_2305_00569.coveringFunctional_unitCrossPolytope_two_mul_add_four_le`.

## Source correspondence (`arXiv:2305.00569v1`, `main.tex`)

- Lines 477–493 (upper bound $\gamma_{2d + 4}^d(K^d) \le (2d - 3)/(2d - 1)$):
  `Papers.arxiv_2305_00569.planarShiftVec`,
  `Papers.arxiv_2305_00569.twoMulAddFourCenters`,
  `Papers.arxiv_2305_00569.crossFacetNodePoint`,
  `Papers.arxiv_2305_00569.crossFacetNodePoint_mem_crossFacet`,
  `Papers.arxiv_2305_00569.isHomotheticCover_unitCrossPolytope_two_mul_add_four`,
  `Papers.arxiv_2305_00569.coveringFunctional_unitCrossPolytope_two_mul_add_four_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_00569

open Convex Set

/-! ### 1. The $(2d + 4)$-covering configuration and general upper bound -/

section UpperBound

/-- Planar diagonal shift vector
`(3 / (2 * (2 * d - 1))) • (crossVertex ⟨0, _⟩ b₀ + crossVertex ⟨1, _⟩ b₁)` with first two
coordinates `±1.5 / (2d - 1)` and all remaining coordinates `0` (`2 ≤ d`). -/
noncomputable def planarShiftVec {d : ℕ} (hd : 2 ≤ d) (b₀ b₁ : Bool) :
    EuclideanSpace ℝ (Fin d) :=
  (3 / (2 * (2 * (d : ℝ) - 1))) • (crossVertex ⟨0, by omega⟩ b₀ + crossVertex ⟨1, by omega⟩ b₁)

theorem planarShiftVec_def {d : ℕ} (hd : 2 ≤ d) (b₀ b₁ : Bool) :
    planarShiftVec hd b₀ b₁ =
      (3 / (2 * (2 * (d : ℝ) - 1))) •
        (crossVertex ⟨0, by omega⟩ b₀ + crossVertex ⟨1, by omega⟩ b₁) := rfl

@[simp, grind =] theorem planarShiftVec_apply {d : ℕ} (hd : 2 ≤ d) (b₀ b₁ : Bool) (j : Fin d) :
    planarShiftVec hd b₀ b₁ j =
      (3 / (2 * (2 * (d : ℝ) - 1))) *
        ((if j = ⟨0, by omega⟩ then signVal b₀ else 0) +
          (if j = ⟨1, by omega⟩ then signVal b₁ else 0)) := by
  simp only [planarShiftVec_def, PiLp.smul_apply, PiLp.add_apply, crossVertex_apply, smul_eq_mul]

/-- The $\ell_1$-norm of `planarShiftVec hd b₀ b₁` is `3 / (2 * d - 1)` (`2 ≤ d`). -/
theorem l1Norm_planarShiftVec {d : ℕ} (hd : 2 ≤ d) (b₀ b₁ : Bool) :
    l1Norm (planarShiftVec hd b₀ b₁) = 3 / (2 * (d : ℝ) - 1) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hden : (0 : ℝ) < 2 * (d : ℝ) - 1 := by linarith
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  rw [l1Norm_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i₁⟩)]
  have hrest :
      ∑ j ∈ (Finset.univ.erase i₀).erase i₁, |planarShiftVec hd b₀ b₁ j| = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      obtain ⟨hj1, hj0'⟩ := Finset.mem_erase.mp hj
      have hj0 : j ≠ i₀ := (Finset.mem_erase.mp hj0').1
      simp [planarShiftVec_apply, i₀, i₁, hj0, hj1]
  rw [hrest, add_zero]
  have hc_pos : (0 : ℝ) < 3 / (2 * (2 * (d : ℝ) - 1)) := by positivity
  simp only [planarShiftVec_apply, i₀, i₁, ↓reduceIte, h01, h01.symm, add_zero, zero_add,
    abs_mul, abs_signVal, mul_one, abs_of_pos hc_pos]
  field_simp [hden.ne']
  ring

/-- The `(2d + 4)`-centre configuration for `unitCrossPolytope d` (`2 ≤ d`): the `2d` vertex
shifts `±(2 / (2d - 1)) e_i` together with the `4` planar diagonal shifts
`planarShiftVec hd b₀ b₁`. -/
noncomputable def twoMulAddFourCenters (d : ℕ) (hd : 2 ≤ d) :
    Finset (EuclideanSpace ℝ (Fin d)) :=
  let _ := Classical.decEq (EuclideanSpace ℝ (Fin d))
  vertexShiftCenters d (2 / (2 * (d : ℝ) - 1)) ∪
    Finset.univ.image (fun p : Bool × Bool ↦ planarShiftVec hd p.1 p.2)

theorem twoMulAddFourCenters_def (d : ℕ) (hd : 2 ≤ d) :
    twoMulAddFourCenters d hd =
      (let _ := Classical.decEq (EuclideanSpace ℝ (Fin d))
      vertexShiftCenters d (2 / (2 * (d : ℝ) - 1)) ∪
        Finset.univ.image (fun p : Bool × Bool ↦ planarShiftVec hd p.1 p.2)) := rfl

@[simp, grind =] theorem mem_twoMulAddFourCenters_iff {d : ℕ} {hd : 2 ≤ d}
    {u : EuclideanSpace ℝ (Fin d)} :
    u ∈ twoMulAddFourCenters d hd ↔
      (∃ i : Fin d, ∃ b : Bool, (2 / (2 * (d : ℝ) - 1)) • crossVertex i b = u) ∨
        (∃ b₀ b₁ : Bool, planarShiftVec hd b₀ b₁ = u) := by
  let _ := Classical.decEq (EuclideanSpace ℝ (Fin d))
  rw [twoMulAddFourCenters_def, Finset.mem_union, mem_vertexShiftCenters_iff, Finset.mem_image]
  simp

/-- Cardinality bound `(twoMulAddFourCenters d hd).card ≤ 2 * d + 4` (`2 ≤ d`). -/
theorem card_twoMulAddFourCenters_le (d : ℕ) (hd : 2 ≤ d) :
    (twoMulAddFourCenters d hd).card ≤ 2 * d + 4 := by
  let _ := Classical.decEq (EuclideanSpace ℝ (Fin d))
  rw [twoMulAddFourCenters_def]
  refine (Finset.card_union_le _ _).trans ?_
  have h2 :
      (Finset.univ.image (fun p : Bool × Bool ↦ planarShiftVec hd p.1 p.2)).card ≤ 4 :=
    Finset.card_image_le.trans (by simp)
  exact Nat.add_le_add (card_vertexShiftCenters_le d _) h2

/-- Facet node point $n_{\sigma, k} \in F_\sigma$ whose $k$-th signed coordinate is $1/(2d - 1)$
and whose remaining signed coordinates are $2/(2d - 1)$. -/
noncomputable def crossFacetNodePoint {d : ℕ} (σ : Fin d → Bool) (k : Fin d) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j ↦ signVal (σ j) * (if j = k then 1 else 2) / (2 * (d : ℝ) - 1))

theorem crossFacetNodePoint_def {d : ℕ} (σ : Fin d → Bool) (k : Fin d) :
    crossFacetNodePoint σ k =
      WithLp.toLp 2 (fun j ↦ signVal (σ j) * (if j = k then 1 else 2) / (2 * (d : ℝ) - 1)) := rfl

@[simp, grind =] theorem crossFacetNodePoint_apply {d : ℕ} (σ : Fin d → Bool) (k j : Fin d) :
    crossFacetNodePoint σ k j =
      signVal (σ j) * (if j = k then 1 else 2) / (2 * (d : ℝ) - 1) := rfl

/-- For `1 ≤ d`, every node point `crossFacetNodePoint σ k` belongs to `crossFacet σ`. -/
theorem crossFacetNodePoint_mem_crossFacet {d : ℕ} (hd : 1 ≤ d) (σ : Fin d → Bool) (k : Fin d) :
    crossFacetNodePoint σ k ∈ crossFacet σ := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hden : (0 : ℝ) < 2 * (d : ℝ) - 1 := by linarith
  have hcoord : ∀ j : Fin d,
      signVal (σ j) * crossFacetNodePoint σ k j =
        (if j = k then (1 : ℝ) else 2) / (2 * (d : ℝ) - 1) := fun j ↦ by
    rw [crossFacetNodePoint_apply, mul_div_assoc', ← mul_assoc, signVal_mul_self, one_mul]
  refine mem_crossFacet_iff.mpr ⟨fun j ↦ ?_, ?_⟩
  · rw [hcoord j]; split_ifs <;> positivity
  · simp_rw [hcoord]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    simp only [↓reduceIte]
    have hrest : ∑ j ∈ Finset.univ.erase k,
        (if j = k then (1 : ℝ) else 2) / (2 * (d : ℝ) - 1) =
        ((d : ℝ) - 1) * (2 / (2 * (d : ℝ) - 1)) := by
      have hcongr : ∀ j ∈ Finset.univ.erase k,
          (if j = k then (1 : ℝ) else 2) / (2 * (d : ℝ) - 1) = 2 / (2 * (d : ℝ) - 1) :=
        fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_sub hd, Nat.cast_one]
    rw [hrest]; field_simp [hden.ne']; ring

private lemma crossFacetNodePoint_mem_homotheticCrossPolytope_planarShiftVec {d : ℕ} (hd : 3 ≤ d)
    (σ : Fin d → Bool) (k : Fin d) :
    crossFacetNodePoint σ k ∈
      homotheticCrossPolytope ((2 * (d : ℝ) - 3) / (2 * (d : ℝ) - 1))
        (planarShiftVec (by omega) (σ ⟨0, by omega⟩) (σ ⟨1, by omega⟩)) := by
  have hd2_nat : 2 ≤ d := by omega
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd2_nat
  have hden : (0 : ℝ) < 2 * (d : ℝ) - 1 := by linarith
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  let u : EuclideanSpace ℝ (Fin d) := planarShiftVec hd2_nat (σ i₀) (σ i₁)
  change crossFacetNodePoint σ k ∈
    homotheticCrossPolytope ((2 * (d : ℝ) - 3) / (2 * (d : ℝ) - 1)) u
  rw [mem_homotheticCrossPolytope_iff, l1Norm_def,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i₁⟩)]
  have hhalf (b : Bool) (c : ℝ) (hc : c = 1 ∨ c = 2) :
      |signVal b * c / (2 * (d : ℝ) - 1) - 3 / (2 * (2 * (d : ℝ) - 1)) * signVal b| =
        1 / (2 * (2 * (d : ℝ) - 1)) := by
    have hden2 : (0 : ℝ) < 2 * (2 * (d : ℝ) - 1) := by positivity
    rw [show signVal b * c / (2 * (d : ℝ) - 1) - 3 / (2 * (2 * (d : ℝ) - 1)) * signVal b =
        signVal b * ((2 * c - 3) / (2 * (2 * (d : ℝ) - 1))) by field_simp [hden.ne'],
      abs_mul, abs_signVal, one_mul, abs_div, abs_of_pos hden2]
    rcases hc with rfl | rfl <;> norm_num
  have ht0 : |(crossFacetNodePoint σ k - u) i₀| = 1 / (2 * (2 * (d : ℝ) - 1)) := by
    simp only [u, PiLp.sub_apply, crossFacetNodePoint_apply, planarShiftVec_apply, i₀, i₁,
      ↓reduceIte, h01, add_zero]
    exact hhalf (σ ⟨0, by omega⟩) (if (⟨0, by omega⟩ : Fin d) = k then 1 else 2)
      (by split_ifs <;> simp)
  have ht1 : |(crossFacetNodePoint σ k - u) i₁| = 1 / (2 * (2 * (d : ℝ) - 1)) := by
    simp only [u, PiLp.sub_apply, crossFacetNodePoint_apply, planarShiftVec_apply, i₀, i₁,
      ↓reduceIte, h01.symm, zero_add]
    exact hhalf (σ ⟨1, by omega⟩) (if (⟨1, by omega⟩ : Fin d) = k then 1 else 2)
      (by split_ifs <;> simp)
  have hrest :
      ∑ j ∈ (Finset.univ.erase i₀).erase i₁, |(crossFacetNodePoint σ k - u) j| ≤
        ((d : ℝ) - 2) * (2 / (2 * (d : ℝ) - 1)) := by
    have hcard : ((Finset.univ.erase i₀).erase i₁).card = d - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i₁⟩),
        Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
      omega
    calc ∑ j ∈ (Finset.univ.erase i₀).erase i₁, |(crossFacetNodePoint σ k - u) j|
        ≤ ∑ _j ∈ (Finset.univ.erase i₀).erase i₁, (2 / (2 * (d : ℝ) - 1)) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          obtain ⟨hj1, hj0'⟩ := Finset.mem_erase.mp hj
          have hj0 : j ≠ i₀ := (Finset.mem_erase.mp hj0').1
          simp only [u, PiLp.sub_apply, crossFacetNodePoint_apply, planarShiftVec_apply, i₀, i₁,
            hj0, hj1, ↓reduceIte, add_zero, mul_zero, sub_zero, abs_div, abs_mul, abs_signVal,
            one_mul, abs_of_pos hden]
          split_ifs
          · rw [abs_of_pos (by norm_num)]; gcongr; norm_num
          · rw [abs_of_pos (by norm_num)]
      _ = ((d : ℝ) - 2) * (2 / (2 * (d : ℝ) - 1)) := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_ofNat]
  rw [ht0, ht1]
  have hsum_eq : 1 / (2 * (2 * (d : ℝ) - 1)) +
      (1 / (2 * (2 * (d : ℝ) - 1)) + ((d : ℝ) - 2) * (2 / (2 * (d : ℝ) - 1))) =
      (2 * (d : ℝ) - 3) / (2 * (d : ℝ) - 1) := by
    field_simp [hden.ne']; ring
  linarith

/-- **$(2d + 4)$-covering construction (`3 ≤ d`)**: `twoMulAddFourCenters d` covers
`unitCrossPolytope d` with homothety ratio `(2 * d - 3) / (2 * d - 1)`. -/
theorem isHomotheticCover_unitCrossPolytope_two_mul_add_four {d : ℕ} (hd : 3 ≤ d) :
    IsHomotheticCover (unitCrossPolytope d) (2 * d + 4)
      ((2 * (d : ℝ) - 3) / (2 * (d : ℝ) - 1)) (twoMulAddFourCenters d (by omega)) := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hden : (0 : ℝ) < 2 * (d : ℝ) - 1 := by linarith
  have hlam : (0 : ℝ) < (2 * (d : ℝ) - 3) / (2 * (d : ℝ) - 1) := div_pos (by linarith) hden
  refine (isHomotheticCover_unitCrossPolytope_iff hlam).mpr
    ⟨card_twoMulAddFourCenters_le d (by omega), ?_⟩
  refine unitCrossPolytope_subset_biUnion_of_zero_mem_of_crossFacet_subset (by omega)
    (fun u hu ↦ ?_) (fun σ x hx ↦ ?_)
  · rw [mem_homotheticCrossPolytope_iff, zero_sub, l1Norm_neg]
    rcases mem_twoMulAddFourCenters_iff.mp hu with ⟨i, b, rfl⟩ | ⟨b₀, b₁, rfl⟩
    · rw [l1Norm_smul, l1Norm_crossVertex, mul_one,
        abs_of_pos (div_pos two_pos hden), div_le_div_iff_of_pos_right hden]
      linarith
    · rw [l1Norm_planarShiftVec (by omega), div_le_div_iff_of_pos_right hden]
      linarith
  · by_cases hex : ∃ k : Fin d, 2 / (2 * (d : ℝ) - 1) ≤ signVal (σ k) * x k
    · obtain ⟨k, hk⟩ := hex
      refine mem_iUnion₂.mpr ⟨(2 / (2 * (d : ℝ) - 1)) • crossVertex k (σ k),
        mem_twoMulAddFourCenters_iff.mpr (Or.inl ⟨k, σ k, rfl⟩), ?_⟩
      rw [mem_homotheticCrossPolytope_iff, l1Norm_sub_smul_crossVertex_of_mem_crossFacet hx k,
        abs_of_nonneg (sub_nonneg.mpr hk)]
      exact (show signVal (σ k) * x k - 2 / (2 * (d : ℝ) - 1) + (1 - signVal (σ k) * x k) =
        (2 * (d : ℝ) - 3) / (2 * (d : ℝ) - 1) by field_simp [hden.ne']; ring).le
    · push Not at hex
      let u := planarShiftVec (by omega : 2 ≤ d) (σ ⟨0, by omega⟩) (σ ⟨1, by omega⟩)
      refine mem_iUnion₂.mpr ⟨u,
        mem_twoMulAddFourCenters_iff.mpr (Or.inr ⟨σ ⟨0, by omega⟩, σ ⟨1, by omega⟩, rfl⟩), ?_⟩
      let w : Fin d → ℝ := fun k ↦ 2 - (2 * (d : ℝ) - 1) * (signVal (σ k) * x k)
      have hw_nonneg : ∀ k ∈ (Finset.univ : Finset (Fin d)), 0 ≤ w k := fun k _ ↦ by
        have hlt := (lt_div_iff₀ hden).mp (hex k)
        dsimp only [w]; linarith
      have hw_sum : ∑ k : Fin d, w k = 1 := by
        simp only [w, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum, (mem_crossFacet_iff.mp hx).2]
        ring
      have hcm : (Finset.univ : Finset (Fin d)).centerMass w (crossFacetNodePoint σ) = x := by
        rw [Finset.centerMass_eq_of_sum_1 _ _ hw_sum]
        ext j
        simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
          crossFacetNodePoint_apply]
        have hfactor : ∑ k : Fin d, w k * (signVal (σ j) * (if j = k then (1 : ℝ) else 2) /
            (2 * (d : ℝ) - 1)) =
            (signVal (σ j) / (2 * (d : ℝ) - 1)) *
              ∑ k : Fin d, w k * (if j = k then (1 : ℝ) else 2) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hfactor]
        have hinner : ∑ k : Fin d, w k * (if j = k then (1 : ℝ) else 2) =
            (2 * (d : ℝ) - 1) * (signVal (σ j) * x j) := by
          have hrew : ∀ k : Fin d,
              w k * (if j = k then (1 : ℝ) else 2) = 2 * w k - if k = j then w k else 0 :=
            fun k ↦ by by_cases hjk : j = k <;> simp [hjk, eq_comm] <;> ring
          simp_rw [hrew]
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hw_sum, Finset.sum_ite_eq',
            ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ j) h]
          dsimp only [w]; ring
        rw [hinner]
        calc signVal (σ j) / (2 * (d : ℝ) - 1) * ((2 * (d : ℝ) - 1) * (signVal (σ j) * x j))
            = (signVal (σ j) * signVal (σ j)) * x j := by field_simp [hden.ne']
          _ = x j := by rw [signVal_mul_self, one_mul]
      rw [← hcm]
      exact (convex_homotheticCrossPolytope _ u).centerMass_mem hw_nonneg
        (by rw [hw_sum]; exact zero_lt_one)
        fun k _ ↦ crossFacetNodePoint_mem_homotheticCrossPolytope_planarShiftVec hd σ k

/-- General upper bound
`coveringFunctional (unitCrossPolytope d) (2 * d + 4) ≤ (2 * d - 3) / (2 * d - 1)`
for all `3 ≤ d`. -/
theorem coveringFunctional_unitCrossPolytope_two_mul_add_four_le {d : ℕ} (hd : 3 ≤ d) :
    coveringFunctional (unitCrossPolytope d) (2 * d + 4) ≤
      (2 * (d : ℝ) - 3) / (2 * (d : ℝ) - 1) :=
  coveringFunctional_le_of_isHomotheticCover
    (isHomotheticCover_unitCrossPolytope_two_mul_add_four hd)

end UpperBound

end Papers.arxiv_2305_00569

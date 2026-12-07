module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin B. Bruce, Malabika Pramanik,
   "Two-point patterns determined by curves", arXiv:2304.02882v1 (2025-08-20),
   https://arxiv.org/abs/2304.02882, DOI: https://doi.org/10.1007/s00208-025-03254-y. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Geometric.DyadicContent
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Topology.MetricSpace.HausdorffDimension

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Int.Interval
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Anisotropic Dyadic Boxes and Anisotropic Hausdorff Content

This module develops the anisotropic dyadic box system `𝒟*[n]` in `EuclideanSpace ℝ (Fin d)` for
exponents `n : Fin d → ℕ`, the rescaling homeomorphism `T_Q` and blow-up measure `ν^Q`, and the
anisotropic Hausdorff contents `anisoContent` and `anisoContentFrom`.

## Main declarations

- **Exponents & boxes**: `anisoMax`, `anisoSum`, `AnisoBox` (`DecidableEq`, `Countable`),
  `closedUnitCube`, `AnisoBox.length`, `AnisoBox.sideLen`, `AnisoBox.origin`, `AnisoBox.center`,
  `AnisoBox.toSet` (measurability, nonemptiness, boundedness, closure, volume),
  `AnisoBox.ofPoint`, `AnisoBox.ancestor`, `AnisoBox.disjoint_or_subset`, `AnisoBox.descendants`.
- **Rescaling & blow-up**: `AnisoBox.rescale`, `AnisoBox.rescale_image_toSet`,
  `AnisoBox.rescale_image_closure_toSet`, `AnisoBox.rescaleBox`, `AnisoBox.unrescaleBox`,
  `exists_anisoBox_rescale_preimage_not_anisoBox`, `anisoBlowUp`,
  `isProbabilityMeasure_anisoBlowUp`, `anisoBlowUp_apply`,
  `support_anisoBlowUp_subset_closedUnitCube`, `support_anisoBlowUp_subset_rescale_image`.
- **Anisotropic Hausdorff content**: `anisoContent`, `anisoContentFrom`,
  `anisoContent_eq_anisoContentFrom_of_subset_box`, `anisoContent_pos_of_lt_dimH`.
- **Witnesses**: `anisoContent_halfOpenUnitCube_two_pos`, `anisoContent_singleton_zero_two`.

## Source correspondence

All anchors refer to `main.tex`:

- Eq. (2.19) and Eq. (2.21) (Section 2.2.3, lines 484–495):
  `AnisoBox`, `AnisoBox.toSet`, `AnisoBox.length`, `AnisoBox.sideLen`, `AnisoBox.descendants`.
- Eq. (2.22) and Eq. (2.24) (Section 2.2.3,
  lines 496–506): `AnisoBox.rescale`, `anisoBlowUp`, `isProbabilityMeasure_anisoBlowUp`,
  `anisoBlowUp_apply`, `support_anisoBlowUp_subset_closedUnitCube`,
  `support_anisoBlowUp_subset_rescale_image`.
- Eq. (8.1) (Section 8.1, lines 1026–1028): `anisoMax`, `anisoSum`.
- Lemma 8.1 (Section 8.1, lines 1031–1033; Appendix 10.3.1, lines 1400–1433):
  `anisoContent_pos_of_lt_dimH`.
- Lemma 8.2 (Section 8.1, lines 1042–1044; Appendix 10.3.2, lines 1435–1444):
  `anisoContent_eq_anisoContentFrom_of_subset_box`.

## Formalization Notes

In Section 8.2.3 (lines 1232–1236), the source asserts that `T_Q⁻¹(Q') ∈ 𝒟*` for all `Q, Q' ∈ 𝒟*`.
This fails when `Q'.level < 0` (`ℓ(Q') > 1`), since `a_i ∈ 2^{-n_i j} ℤ` need not lie in
`2^{-n_i(j + j')} ℤ`; see `exists_anisoBox_rescale_preimage_not_anisoBox` (`d = 1`,
`n = ![1]`, `Q = [1/2, 1)`, `Q' = [0, 2)` giving `T_Q⁻¹(Q') = [1/2, 3/2) ∉ 𝒟*`). The exact identity
`AnisoBox.rescale_preimage_toSet` holds for all `0 ≤ Q'.level` (`ℓ(Q') ≤ 1`), which
suffices for the Frostman bound on probability blow-ups (since `ℓ(Q') > 1` is trivial for `s ≥ 0`).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology MeasureTheory

namespace Papers.arxiv_2304_02882

/-! ### Exponent summaries `anisoMax` and `anisoSum` -/

section Exponents

variable {d : ℕ}

/-- The maximum entry `N[n] = max_i n_i` of an exponent tuple `n : Fin d → ℕ`. -/
@[expose] def anisoMax (n : Fin d → ℕ) : ℕ := Finset.univ.sup n
theorem anisoMax_def (n : Fin d → ℕ) : anisoMax n = Finset.univ.sup n := rfl

/-- The sum `S[n] = ∑ i, n_i` of an exponent tuple `n : Fin d → ℕ`. -/
@[expose] def anisoSum (n : Fin d → ℕ) : ℕ := ∑ i : Fin d, n i
theorem anisoSum_def (n : Fin d → ℕ) : anisoSum n = ∑ i : Fin d, n i := rfl

/-- Every coordinate entry is bounded above by `anisoMax n`. -/
theorem le_anisoMax (n : Fin d → ℕ) (i : Fin d) : n i ≤ anisoMax n :=
  Finset.le_sup (Finset.mem_univ i)

/-- In positive dimension `1 ≤ d`, `1 ≤ anisoMax n` whenever every entry satisfies `1 ≤ n i`. -/
theorem one_le_anisoMax (hd : 1 ≤ d) {n : Fin d → ℕ} (hn : ∀ i, 1 ≤ n i) : 1 ≤ anisoMax n :=
  (hn ⟨0, hd⟩).trans (le_anisoMax n ⟨0, hd⟩)

/-- Whenever every entry satisfies `1 ≤ n i`, the ambient dimension satisfies `d ≤ anisoSum n`. -/
theorem dim_le_anisoSum {n : Fin d → ℕ} (hn : ∀ i, 1 ≤ n i) : d ≤ anisoSum n :=
  (by simp : d = ∑ _i : Fin d, 1).trans_le (Finset.sum_le_sum fun i _ ↦ hn i)

/-- The exponent sum satisfies `anisoSum n ≤ d * anisoMax n`. -/
theorem anisoSum_le_mul_anisoMax (n : Fin d → ℕ) : anisoSum n ≤ d * anisoMax n :=
  (Finset.sum_le_sum fun i _ ↦ le_anisoMax n i).trans_eq (by simp)

end Exponents

/-! ### Anisotropic dyadic boxes `𝒟*[n]` -/

/-- An anisotropic dyadic box index in `ℝ^d`, specified by an integer scale `level : ℤ` and
integer grid coordinates `coord : Fin d → ℤ`. -/
@[ext]
structure AnisoBox (d : ℕ) where
  /-- Dyadic scale `j ∈ ℤ`, corresponding to box length `2^{-j}`. -/
  level : ℤ
  /-- Integer coordinate tuple `k : Fin d → ℤ`, specifying origin `k_i * 2^{-n_i * j}`. -/
  coord : Fin d → ℤ
  deriving DecidableEq

/-- The collection of all anisotropic dyadic boxes in `ℝ^d` is countable. -/
instance instCountableAnisoBox (d : ℕ) : Countable (AnisoBox d) :=
  Function.Injective.countable (f := fun Q : AnisoBox d ↦ (Q.level, Q.coord))
    fun _ _ h ↦ AnisoBox.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- The closed unit cube `[0, 1]^d` in `EuclideanSpace ℝ (Fin d)`. -/
@[expose] def closedUnitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x i ∈ Icc (0 : ℝ) 1}
theorem closedUnitCube_def (d : ℕ) :
    closedUnitCube d = {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x i ∈ Icc (0 : ℝ) 1} := rfl
@[simp, grind =] theorem mem_closedUnitCube_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ closedUnitCube d ↔ ∀ i : Fin d, x i ∈ Icc (0 : ℝ) 1 := Iff.rfl

/-- The closed unit cube `[0, 1]^d` is closed. -/
theorem isClosed_closedUnitCube (d : ℕ) : IsClosed (closedUnitCube d) := by
  rw [show closedUnitCube d = ⋂ i : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) ⁻¹'
    Icc (0 : ℝ) 1 by ext x; simp]
  exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (EuclideanSpace.proj i).continuous

section AnisoBoxBasic

variable {d : ℕ}

/-- The anisotropic length `ℓ(Q) = 2^{-Q.level}` of a box `Q`. -/
@[expose] noncomputable def AnisoBox.length (Q : AnisoBox d) : ℝ := (2 : ℝ) ^ (-Q.level)
theorem AnisoBox.length_def (Q : AnisoBox d) : Q.length = (2 : ℝ) ^ (-Q.level) := rfl
theorem AnisoBox.length_pos (Q : AnisoBox d) : 0 < Q.length := by
  rw [AnisoBox.length_def Q]; positivity

/-- The `i`-th side length `2^{-n_i * Q.level}` of a box `Q` with exponent tuple `n`. -/
@[expose] noncomputable def AnisoBox.sideLen (n : Fin d → ℕ) (Q : AnisoBox d) (i : Fin d) : ℝ :=
  (2 : ℝ) ^ (-(n i : ℤ) * Q.level)
theorem AnisoBox.sideLen_def (n : Fin d → ℕ) (Q : AnisoBox d) (i : Fin d) :
    Q.sideLen n i = (2 : ℝ) ^ (-(n i : ℤ) * Q.level) := rfl
theorem AnisoBox.sideLen_pos (n : Fin d → ℕ) (Q : AnisoBox d) (i : Fin d) :
    0 < Q.sideLen n i := by rw [AnisoBox.sideLen_def n Q i]; positivity
theorem AnisoBox.sideLen_eq_length_pow (n : Fin d → ℕ) (Q : AnisoBox d) (i : Fin d) :
    Q.sideLen n i = Q.length ^ n i := by
  rw [AnisoBox.sideLen_def n Q i, AnisoBox.length_def Q, ← zpow_natCast, ← zpow_mul]
  congr 1; ring

/-- The lower-left corner (origin) `a_i = Q.coord i * 2^{-n_i * Q.level}` of a box `Q`. -/
@[expose]
noncomputable def AnisoBox.origin (n : Fin d → ℕ) (Q : AnisoBox d) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ (Q.coord i : ℝ) * Q.sideLen n i)
theorem AnisoBox.origin_def (n : Fin d → ℕ) (Q : AnisoBox d) :
    Q.origin n = WithLp.toLp 2 (fun i ↦ (Q.coord i : ℝ) * Q.sideLen n i) := rfl
@[simp, grind =] theorem AnisoBox.origin_apply (n : Fin d → ℕ) (Q : AnisoBox d) (i : Fin d) :
    Q.origin n i = (Q.coord i : ℝ) * Q.sideLen n i := rfl

/-- The geometric center `c_Q` of a box `Q`, with `i`-th coordinate
`Q.origin n i + Q.sideLen n i / 2`. -/
@[expose]
noncomputable def AnisoBox.center (n : Fin d → ℕ) (Q : AnisoBox d) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ Q.origin n i + Q.sideLen n i / 2)
theorem AnisoBox.center_def (n : Fin d → ℕ) (Q : AnisoBox d) :
    Q.center n = WithLp.toLp 2 (fun i ↦ Q.origin n i + Q.sideLen n i / 2) := rfl
@[simp, grind =] theorem AnisoBox.center_apply (n : Fin d → ℕ) (Q : AnisoBox d) (i : Fin d) :
    Q.center n i = Q.origin n i + Q.sideLen n i / 2 := rfl

/-- The half-open box set `∏ i, [origin_i, origin_i + sideLen_i)` in `EuclideanSpace ℝ (Fin d)`. -/
@[expose] def AnisoBox.toSet (n : Fin d → ℕ) (Q : AnisoBox d) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x i ∈ Ico (Q.origin n i) (Q.origin n i + Q.sideLen n i)}
theorem AnisoBox.toSet_def (n : Fin d → ℕ) (Q : AnisoBox d) :
    Q.toSet n = {x | ∀ i : Fin d, x i ∈ Ico (Q.origin n i) (Q.origin n i + Q.sideLen n i)} := rfl
@[simp, grind =]
theorem AnisoBox.mem_toSet_iff {n : Fin d → ℕ} {Q : AnisoBox d} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ Q.toSet n ↔ ∀ i : Fin d, x i ∈ Ico (Q.origin n i) (Q.origin n i + Q.sideLen n i) := Iff.rfl

/-- Every anisotropic dyadic box is Borel measurable. -/
theorem AnisoBox.measurableSet_toSet (n : Fin d → ℕ) (Q : AnisoBox d) :
    MeasurableSet (Q.toSet n) := by
  rw [show Q.toSet n = ⋂ i : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) ⁻¹'
    Ico (Q.origin n i) (Q.origin n i + Q.sideLen n i) by ext x; simp]
  exact MeasurableSet.iInter fun i ↦ (EuclideanSpace.proj i).continuous.measurable measurableSet_Ico

/-- The origin of `Q` belongs to `Q.toSet n`. -/
theorem AnisoBox.origin_mem_toSet (n : Fin d → ℕ) (Q : AnisoBox d) :
    Q.origin n ∈ Q.toSet n := fun i ↦ ⟨le_rfl, lt_add_of_pos_right _ (Q.sideLen_pos n i)⟩

/-- The center of `Q` belongs to `Q.toSet n`. -/
theorem AnisoBox.center_mem_toSet (n : Fin d → ℕ) (Q : AnisoBox d) :
    Q.center n ∈ Q.toSet n := fun i ↦ by
  have hs := Q.sideLen_pos n i; simp only [AnisoBox.center_apply, mem_Ico]; constructor <;> linarith

/-- Every anisotropic dyadic box is nonempty. -/
theorem AnisoBox.nonempty_toSet (n : Fin d → ℕ) (Q : AnisoBox d) : (Q.toSet n).Nonempty :=
  ⟨Q.origin n, Q.origin_mem_toSet n⟩

/-- The closure of an anisotropic dyadic box is the corresponding closed box
`∏ i, [origin_i, origin_i + sideLen_i]`. -/
theorem AnisoBox.closure_toSet (n : Fin d → ℕ) (Q : AnisoBox d) :
    closure (Q.toSet n) = {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d,
      x i ∈ Icc (Q.origin n i) (Q.origin n i + Q.sideLen n i)} := by
  let e : EuclideanSpace ℝ (Fin d) ≃ₜ (Fin d → ℝ) := (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph
  have hpre : Q.toSet n = e ⁻¹' Set.univ.pi (fun i ↦ Ico (Q.origin n i)
      (Q.origin n i + Q.sideLen n i)) := by ext x; simp [e]
  have hpre_cl : {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d,
      x i ∈ Icc (Q.origin n i) (Q.origin n i + Q.sideLen n i)} =
      e ⁻¹' Set.univ.pi (fun i ↦ Icc (Q.origin n i) (Q.origin n i + Q.sideLen n i)) := by
    ext x; simp only [Set.mem_ofPred_eq, mem_preimage, mem_univ_pi, mem_Icc]; rfl
  rw [hpre, hpre_cl, ← e.preimage_closure, closure_pi_set]
  congr 1; ext y; simp only [mem_univ_pi]
  exact forall_congr' fun i ↦ by rw [closure_Ico (lt_add_of_pos_right _ (Q.sideLen_pos n i)).ne]

/-- Every anisotropic dyadic box is bounded. -/
theorem AnisoBox.isBounded_toSet (n : Fin d → ℕ) (Q : AnisoBox d) :
    Bornology.IsBounded (Q.toSet n) := by
  let e : (Fin d → ℝ) ≃ₜ EuclideanSpace ℝ (Fin d) :=
    (EuclideanSpace.equiv (Fin d) ℝ).symm.toHomeomorph
  have himg : closure (Q.toSet n) =
      e '' Set.univ.pi (fun i ↦ Icc (Q.origin n i) (Q.origin n i + Q.sideLen n i)) := by
    rw [Q.closure_toSet]; ext x
    exact ⟨fun hx ↦ ⟨fun i ↦ x i, fun i _ ↦ hx i, by ext i; rfl⟩,
      fun ⟨y, hy, hxy⟩ i ↦ hxy ▸ hy i (mem_univ i)⟩
  exact ((isCompact_univ_pi fun _ ↦ isCompact_Icc).image e.continuous).isBounded.subset
    (himg ▸ subset_closure)

/-- The Lebesgue volume of `Q.toSet n` is `ENNReal.ofReal (2 ^ (-(anisoSum n : ℤ) * Q.level))`. -/
theorem AnisoBox.volume_toSet (n : Fin d → ℕ) (Q : AnisoBox d) :
    volume (Q.toSet n) = ENNReal.ofReal ((2 : ℝ) ^ (-(anisoSum n : ℤ) * Q.level)) := by
  have hpre : Q.toSet n = (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹'
      Set.univ.pi (fun i ↦ Ico (Q.origin n i) (Q.origin n i + Q.sideLen n i)) := by ext x; simp
  have hmeas : MeasurableSet (Set.univ.pi fun i : Fin d ↦
      Ico (Q.origin n i) (Q.origin n i + Q.sideLen n i)) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
  rw [hpre, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage hmeas.nullMeasurableSet,
    MeasureTheory.volume_pi_pi]
  simp only [Real.volume_Ico, add_sub_cancel_left]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ (Q.sideLen_pos n i).le)]
  congr 1; simp_rw [Q.sideLen_eq_length_pow n, Finset.prod_pow_eq_pow_sum, ← anisoSum_def,
    AnisoBox.length_def, ← zpow_natCast, ← zpow_mul]; congr 1; ring

/-- The unique level-`j` anisotropic box containing a point `x ∈ EuclideanSpace ℝ (Fin d)`. -/
@[expose] noncomputable def AnisoBox.ofPoint (n : Fin d → ℕ) (j : ℤ)
    (x : EuclideanSpace ℝ (Fin d)) : AnisoBox d :=
  ⟨j, fun i ↦ ⌊x i * (2 : ℝ) ^ ((n i : ℤ) * j)⌋⟩
theorem AnisoBox.ofPoint_def (n : Fin d → ℕ) (j : ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    AnisoBox.ofPoint n j x = ⟨j, fun i ↦ ⌊x i * (2 : ℝ) ^ ((n i : ℤ) * j)⌋⟩ := rfl
@[simp, grind =] theorem AnisoBox.ofPoint_level (n : Fin d → ℕ) (j : ℤ)
    (x : EuclideanSpace ℝ (Fin d)) : (AnisoBox.ofPoint n j x).level = j := rfl
@[simp, grind =] theorem AnisoBox.ofPoint_coord (n : Fin d → ℕ) (j : ℤ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (AnisoBox.ofPoint n j x).coord i = ⌊x i * (2 : ℝ) ^ ((n i : ℤ) * j)⌋ := rfl

/-- Every point `x` belongs to `AnisoBox.ofPoint n j x`. -/
theorem AnisoBox.mem_ofPoint (n : Fin d → ℕ) (j : ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ (AnisoBox.ofPoint n j x).toSet n := fun i ↦ by
  simp only [AnisoBox.origin_apply, AnisoBox.ofPoint_coord, AnisoBox.sideLen_def,
    AnisoBox.ofPoint_level, mem_Ico]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ ((n i : ℤ) * j) := by positivity
  rw [show (2 : ℝ) ^ (-(n i : ℤ) * j) = ((2 : ℝ) ^ ((n i : ℤ) * j))⁻¹ by
    rw [← zpow_neg]; congr 1; ring]
  refine ⟨(mul_inv_le_iff₀ hpos).mpr (Int.floor_le _), ?_⟩
  rw [show (⌊x i * (2 : ℝ) ^ ((n i : ℤ) * j)⌋ : ℝ) * ((2 : ℝ) ^ ((n i : ℤ) * j))⁻¹ +
      ((2 : ℝ) ^ ((n i : ℤ) * j))⁻¹ =
      ((⌊x i * (2 : ℝ) ^ ((n i : ℤ) * j)⌋ : ℝ) + 1) * ((2 : ℝ) ^ ((n i : ℤ) * j))⁻¹ by ring]
  exact (lt_mul_inv_iff₀ hpos).mpr (Int.lt_floor_add_one _)

/-- Two level-`j` boxes that share a point are equal. -/
theorem AnisoBox.eq_of_level_eq_of_mem {n : Fin d → ℕ} {Q R : AnisoBox d}
    (hl : Q.level = R.level) {x : EuclideanSpace ℝ (Fin d)}
    (hxQ : x ∈ Q.toSet n) (hxR : x ∈ R.toSet n) : Q = R := by
  refine AnisoBox.ext hl (funext fun i ↦ ?_)
  have hQ := hxQ i; have hR := hxR i
  simp only [AnisoBox.origin_apply, AnisoBox.sideLen_def, mem_Ico] at hQ hR; rw [← hl] at hR
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(n i : ℤ) * Q.level) := by positivity
  have h1Z : Q.coord i < R.coord i + 1 := by
    exact_mod_cast lt_of_mul_lt_mul_right (by linarith : (Q.coord i : ℝ) *
      (2 : ℝ) ^ (-(n i : ℤ) * Q.level) < ((R.coord i : ℝ) + 1) *
      (2 : ℝ) ^ (-(n i : ℤ) * Q.level)) hpos.le
  have h2Z : R.coord i < Q.coord i + 1 := by
    exact_mod_cast lt_of_mul_lt_mul_right (by linarith : (R.coord i : ℝ) *
      (2 : ℝ) ^ (-(n i : ℤ) * Q.level) < ((Q.coord i : ℝ) + 1) *
      (2 : ℝ) ^ (-(n i : ℤ) * Q.level)) hpos.le
  omega

/-- Uniqueness of `ofPoint`: if `x ∈ Q.toSet n`, then `Q = AnisoBox.ofPoint n Q.level x`. -/
theorem AnisoBox.eq_ofPoint_of_mem {n : Fin d → ℕ} {Q : AnisoBox d} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ Q.toSet n) : Q = AnisoBox.ofPoint n Q.level x :=
  AnisoBox.eq_of_level_eq_of_mem rfl hx (AnisoBox.mem_ofPoint n Q.level x)

/-- The unique ancestor of `Q` at coarser level `k ≤ Q.level` (defined for all `k : ℤ` via
Euclidean floor division by `2 ^ (n i * (Q.level - k).toNat)`). -/
@[expose] def AnisoBox.ancestor (n : Fin d → ℕ) (Q : AnisoBox d) (k : ℤ) : AnisoBox d :=
  ⟨k, fun i ↦ Q.coord i / ((2 : ℤ) ^ (n i * (Q.level - k).toNat))⟩
theorem AnisoBox.ancestor_def (n : Fin d → ℕ) (Q : AnisoBox d) (k : ℤ) :
    Q.ancestor n k = ⟨k, fun i ↦ Q.coord i / ((2 : ℤ) ^ (n i * (Q.level - k).toNat))⟩ := rfl
@[simp, grind =] theorem AnisoBox.ancestor_level (n : Fin d → ℕ) (Q : AnisoBox d) (k : ℤ) :
    (Q.ancestor n k).level = k := rfl
@[simp, grind =] theorem AnisoBox.ancestor_self (n : Fin d → ℕ) (Q : AnisoBox d) :
    Q.ancestor n Q.level = Q := AnisoBox.ext rfl (funext fun _ ↦ by simp [AnisoBox.ancestor])

/-- For `k ≤ Q.level`, `Q.toSet n` is contained in `(Q.ancestor n k).toSet n`. -/
theorem AnisoBox.toSet_subset_ancestor (n : Fin d → ℕ) (Q : AnisoBox d) {k : ℤ}
    (hk : k ≤ Q.level) : Q.toSet n ⊆ (Q.ancestor n k).toSet n := fun x hx i ↦ by
  have hQi := hx i
  simp only [AnisoBox.origin_apply, AnisoBox.sideLen_def, AnisoBox.ancestor, mem_Ico] at hQi ⊢
  set m : ℕ := n i * (Q.level - k).toNat
  have h2m_pos : (0 : ℤ) < (2 : ℤ) ^ m := by positivity
  have hrem := Int.emod_add_mul_ediv (Q.coord i) ((2 : ℤ) ^ m)
  have hdiv_leR : ((Q.coord i / (2 : ℤ) ^ m : ℤ) : ℝ) * (2 : ℝ) ^ m ≤ (Q.coord i : ℝ) := by
    exact_mod_cast (by nlinarith [Int.emod_nonneg (Q.coord i) h2m_pos.ne'] :
      (Q.coord i / (2 : ℤ) ^ m) * (2 : ℤ) ^ m ≤ Q.coord i)
  have hlt_succR : ((Q.coord i : ℝ) + 1) ≤
      (((Q.coord i / (2 : ℤ) ^ m : ℤ) : ℝ) + 1) * (2 : ℝ) ^ m := by
    exact_mod_cast (by nlinarith [Int.emod_lt_of_pos (Q.coord i) h2m_pos] :
      Q.coord i + 1 ≤ (Q.coord i / (2 : ℤ) ^ m + 1) * (2 : ℤ) ^ m)
  have hpow : (2 : ℝ) ^ (-(n i : ℤ) * Q.level) * ((2 : ℝ) ^ m) = (2 : ℝ) ^ (-(n i : ℤ) * k) := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
    congr 1; simp only [m, Nat.cast_mul, Int.toNat_of_nonneg (by omega : 0 ≤ Q.level - k)]; ring
  have hsideQ_pos : (0 : ℝ) < (2 : ℝ) ^ (-(n i : ℤ) * Q.level) := by positivity
  constructor
  · calc ((Q.coord i / (2 : ℤ) ^ m : ℤ) : ℝ) * (2 : ℝ) ^ (-(n i : ℤ) * k)
        = (((Q.coord i / (2 : ℤ) ^ m : ℤ) : ℝ) * (2 : ℝ) ^ m) *
            (2 : ℝ) ^ (-(n i : ℤ) * Q.level) := by rw [← hpow]; ring
      _ ≤ (Q.coord i : ℝ) * (2 : ℝ) ^ (-(n i : ℤ) * Q.level) :=
          mul_le_mul_of_nonneg_right hdiv_leR hsideQ_pos.le
      _ ≤ x i := hQi.1
  · calc x i < ((Q.coord i : ℝ) + 1) * (2 : ℝ) ^ (-(n i : ℤ) * Q.level) := by linarith [hQi.2]
      _ ≤ ((((Q.coord i / (2 : ℤ) ^ m : ℤ) : ℝ) + 1) * (2 : ℝ) ^ m) *
            (2 : ℝ) ^ (-(n i : ℤ) * Q.level) :=
          mul_le_mul_of_nonneg_right hlt_succR hsideQ_pos.le
      _ = ((Q.coord i / (2 : ℤ) ^ m : ℤ) : ℝ) * (2 : ℝ) ^ (-(n i : ℤ) * k) +
            (2 : ℝ) ^ (-(n i : ℤ) * k) := by rw [← hpow]; ring

/-- Nesting dichotomy for anisotropic dyadic boxes: if `Q₁.level ≤ Q₂.level`, then `Q₁.toSet n`
and `Q₂.toSet n` are either disjoint or satisfy `Q₂.toSet n ⊆ Q₁.toSet n`. -/
theorem AnisoBox.disjoint_or_subset (n : Fin d → ℕ) {Q₁ Q₂ : AnisoBox d}
    (hl : Q₁.level ≤ Q₂.level) :
    Disjoint (Q₁.toSet n) (Q₂.toSet n) ∨ Q₂.toSet n ⊆ Q₁.toSet n := by
  by_cases hne : (Q₁.toSet n ∩ Q₂.toSet n).Nonempty
  · right; obtain ⟨x, hx₁, hx₂⟩ := hne; have hsub := Q₂.toSet_subset_ancestor n hl
    rw [AnisoBox.eq_of_level_eq_of_mem (Q₂.ancestor_level n Q₁.level).symm hx₁ (hsub hx₂)]
    exact hsub
  · left; exact Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hne)

/-- Symmetric dyadic dichotomy: any two anisotropic dyadic boxes are either disjoint or nested. -/
theorem AnisoBox.dichotomy (n : Fin d → ℕ) (Q₁ Q₂ : AnisoBox d) :
    Disjoint (Q₁.toSet n) (Q₂.toSet n) ∨ Q₁.toSet n ⊆ Q₂.toSet n ∨ Q₂.toSet n ⊆ Q₁.toSet n := by
  rcases le_total Q₁.level Q₂.level with hle | hle
  · rcases AnisoBox.disjoint_or_subset n hle with h | h <;> tauto
  · rcases AnisoBox.disjoint_or_subset n hle with h | h
    · exact Or.inl h.symm
    · exact Or.inr (Or.inl h)

/-- The `Finset` of `T`-th generation descendants `ch_T(Q)` of a box `Q`, with level
`Q.level + T` and coordinate offsets `0 ≤ r_i < 2 ^ (n_i * T)`. -/
@[expose] def AnisoBox.descendants (n : Fin d → ℕ) (Q : AnisoBox d) (T : ℕ) : Finset (AnisoBox d) :=
  (Fintype.piFinset fun i : Fin d ↦
      Finset.Ico (Q.coord i * (2 : ℤ) ^ (n i * T))
        ((Q.coord i + 1) * (2 : ℤ) ^ (n i * T))).image (fun c ↦ ⟨Q.level + (T : ℤ), c⟩)

theorem AnisoBox.descendants_def (n : Fin d → ℕ) (Q : AnisoBox d) (T : ℕ) :
    Q.descendants n T =
      (Fintype.piFinset fun i : Fin d ↦
          Finset.Ico (Q.coord i * (2 : ℤ) ^ (n i * T))
            ((Q.coord i + 1) * (2 : ℤ) ^ (n i * T))).image (fun c ↦ ⟨Q.level + (T : ℤ), c⟩) := rfl

/-- Membership characterization for `AnisoBox.descendants`. -/
theorem AnisoBox.mem_descendants_iff {n : Fin d → ℕ} {Q q : AnisoBox d} {T : ℕ} :
    q ∈ Q.descendants n T ↔ q.level = Q.level + (T : ℤ) ∧ ∀ i : Fin d,
      Q.coord i * (2 : ℤ) ^ (n i * T) ≤ q.coord i ∧
        q.coord i < (Q.coord i + 1) * (2 : ℤ) ^ (n i * T) := by
  simp only [AnisoBox.descendants_def, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_Ico]
  exact ⟨fun ⟨_, hc, hq⟩ ↦ hq ▸ ⟨rfl, hc⟩, fun ⟨hl, hc⟩ ↦ ⟨q.coord, hc, AnisoBox.ext hl.symm rfl⟩⟩

/-- Every `T`-th generation descendant has `Q` as its level-`Q.level` ancestor. -/
theorem AnisoBox.ancestor_of_mem_descendants {n : Fin d → ℕ} {Q q : AnisoBox d} {T : ℕ}
    (hq : q ∈ Q.descendants n T) : q.ancestor n Q.level = Q := by
  rw [AnisoBox.mem_descendants_iff] at hq
  refine AnisoBox.ext rfl (funext fun i ↦ ?_)
  simp only [AnisoBox.ancestor, hq.1, add_sub_cancel_left, Int.toNat_natCast]
  have h2pos : (0 : ℤ) < (2 : ℤ) ^ (n i * T) := by positivity
  have hrem := Int.emod_add_mul_ediv (q.coord i) ((2 : ℤ) ^ (n i * T))
  have hmod_ge := Int.emod_nonneg (q.coord i) h2pos.ne'
  have hmod_lt := Int.emod_lt_of_pos (q.coord i) h2pos
  have hle1 : Q.coord i ≤ q.coord i / (2 : ℤ) ^ (n i * T) := by
    by_contra hlt; push Not at hlt
    have := mul_le_mul_of_nonneg_right
      (by omega : q.coord i / (2 : ℤ) ^ (n i * T) + 1 ≤ Q.coord i) h2pos.le
    nlinarith [(hq.2 i).1]
  have hle2 : q.coord i / (2 : ℤ) ^ (n i * T) ≤ Q.coord i := by
    by_contra hlt; push Not at hlt
    have := mul_le_mul_of_nonneg_right
      (by omega : Q.coord i + 1 ≤ q.coord i / (2 : ℤ) ^ (n i * T)) h2pos.le
    nlinarith [(hq.2 i).2]
  omega

/-- Every `T`-th generation descendant is contained in `Q.toSet n`. -/
theorem AnisoBox.toSet_subset_of_mem_descendants {n : Fin d → ℕ} {Q q : AnisoBox d} {T : ℕ}
    (hq : q ∈ Q.descendants n T) : q.toSet n ⊆ Q.toSet n := by
  have hle : Q.level ≤ q.level := by rw [(AnisoBox.mem_descendants_iff.mp hq).1]; omega
  rw [← AnisoBox.ancestor_of_mem_descendants hq]; exact q.toSet_subset_ancestor n hle

/-- Distinct `T`-th generation descendants of `Q` are disjoint. -/
theorem AnisoBox.pairwiseDisjoint_descendants (n : Fin d → ℕ) (Q : AnisoBox d) (T : ℕ) :
    (Q.descendants n T : Set (AnisoBox d)).Pairwise fun q₁ q₂ ↦
      Disjoint (q₁.toSet n) (q₂.toSet n) := fun q₁ hq₁ q₂ hq₂ hne ↦ by
  have hl : q₁.level = q₂.level := by
    rw [(AnisoBox.mem_descendants_iff.mp hq₁).1, (AnisoBox.mem_descendants_iff.mp hq₂).1]
  exact Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hne (AnisoBox.eq_of_level_eq_of_mem hl hx₁ hx₂)

/-- The `T`-th generation descendants of `Q` partition `Q.toSet n`. -/
theorem AnisoBox.biUnion_descendants (n : Fin d → ℕ) (Q : AnisoBox d) (T : ℕ) :
    (⋃ q ∈ Q.descendants n T, q.toSet n) = Q.toSet n := by
  ext x; simp only [mem_iUnion, exists_prop]
  refine ⟨fun ⟨_, hq, hxq⟩ ↦ AnisoBox.toSet_subset_of_mem_descendants hq hxq, fun hxQ ↦ ?_⟩
  let q := AnisoBox.ofPoint n (Q.level + (T : ℤ)) x
  have hxq : x ∈ q.toSet n := AnisoBox.mem_ofPoint n (Q.level + (T : ℤ)) x
  have hanc : q.ancestor n Q.level = Q :=
    AnisoBox.eq_of_level_eq_of_mem rfl (q.toSet_subset_ancestor n (by simp [q]) hxq) hxQ
  refine ⟨q, AnisoBox.mem_descendants_iff.mpr ⟨rfl, fun i ↦ ?_⟩, hxq⟩
  have hi := congrArg (fun B : AnisoBox d ↦ B.coord i) hanc
  simp only [AnisoBox.ancestor, q, AnisoBox.ofPoint_level, add_sub_cancel_left,
    Int.toNat_natCast] at hi
  have h2pos : (0 : ℤ) < (2 : ℤ) ^ (n i * T) := by positivity
  have hrem := Int.emod_add_mul_ediv (q.coord i) ((2 : ℤ) ^ (n i * T))
  rw [hi] at hrem
  exact ⟨by nlinarith [Int.emod_nonneg (q.coord i) h2pos.ne'],
    by nlinarith [Int.emod_lt_of_pos (q.coord i) h2pos]⟩

/-- The cardinality of `Q.descendants n T` is `2 ^ (T * anisoSum n)`. -/
theorem AnisoBox.card_descendants (n : Fin d → ℕ) (Q : AnisoBox d) (T : ℕ) :
    (Q.descendants n T).card = 2 ^ (T * anisoSum n) := by
  rw [AnisoBox.descendants_def]
  have hinj : Function.Injective (fun c : Fin d → ℤ ↦ AnisoBox.mk (Q.level + (T : ℤ)) c) :=
    fun _ _ h ↦ congrArg AnisoBox.coord h
  rw [Finset.card_image_of_injective _ hinj, Fintype.card_piFinset]
  have hcard : ∀ i : Fin d, (Finset.Ico (Q.coord i * (2 : ℤ) ^ (n i * T))
      ((Q.coord i + 1) * (2 : ℤ) ^ (n i * T))).card = 2 ^ (n i * T) := fun i ↦ by
    rw [Int.card_Ico, show (Q.coord i + 1) * (2 : ℤ) ^ (n i * T) -
        Q.coord i * (2 : ℤ) ^ (n i * T) = ((2 ^ (n i * T) : ℕ) : ℤ) by push_cast; ring,
      Int.toNat_natCast]
  simp_rw [hcard]; rw [Finset.prod_pow_eq_pow_sum, anisoSum_def, Finset.mul_sum]
  exact congrArg (2 ^ ·) (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)

end AnisoBoxBasic

/-! ### Rescaling map `T_Q` and blow-up measure `ν^Q` -/

section RescaleAndBlowUp

variable {d : ℕ}

/-- The affine rescaling homeomorphism `T_Q` mapping `Q.toSet n` onto `[0, 1)^d`, with
`(Q.rescale n x) i = 2^{n_i * Q.level} * (x i - Q.origin n i)`. -/
@[expose] noncomputable def AnisoBox.rescale (n : Fin d → ℕ) (Q : AnisoBox d) :
    EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d) where
  toFun x := WithLp.toLp 2 fun i ↦ (2 : ℝ) ^ ((n i : ℤ) * Q.level) * (x i - Q.origin n i)
  invFun y := WithLp.toLp 2 fun i ↦ Q.origin n i + (2 : ℝ) ^ (-(n i : ℤ) * Q.level) * y i
  left_inv x := by
    ext i
    have hmul : (2 : ℝ) ^ (-(n i : ℤ) * Q.level) * (2 : ℝ) ^ ((n i : ℤ) * Q.level) = 1 := by
      rw [← zpow_add₀ (by norm_num), show -(n i : ℤ) * Q.level + (n i : ℤ) * Q.level = 0 by ring,
        zpow_zero]
    change Q.origin n i + (2 : ℝ) ^ (-(n i : ℤ) * Q.level) *
      ((2 : ℝ) ^ ((n i : ℤ) * Q.level) * (x i - Q.origin n i)) = x i
    rw [← mul_assoc, hmul, one_mul, add_sub_cancel]
  right_inv y := by
    ext i
    have hmul : (2 : ℝ) ^ ((n i : ℤ) * Q.level) * (2 : ℝ) ^ (-(n i : ℤ) * Q.level) = 1 := by
      rw [← zpow_add₀ (by norm_num), show (n i : ℤ) * Q.level + -(n i : ℤ) * Q.level = 0 by ring,
        zpow_zero]
    change (2 : ℝ) ^ ((n i : ℤ) * Q.level) *
      (Q.origin n i + (2 : ℝ) ^ (-(n i : ℤ) * Q.level) * y i - Q.origin n i) = y i
    rw [add_sub_cancel_left, ← mul_assoc, hmul, one_mul]
  continuous_toFun := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
    continuous_const.mul ((EuclideanSpace.proj i).continuous.sub continuous_const))
  continuous_invFun := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
    continuous_const.add (continuous_const.mul (EuclideanSpace.proj i).continuous))

@[simp, grind =] theorem AnisoBox.rescale_apply (n : Fin d → ℕ) (Q : AnisoBox d)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (Q.rescale n x) i = (2 : ℝ) ^ ((n i : ℤ) * Q.level) * (x i - Q.origin n i) := rfl
@[simp, grind =] theorem AnisoBox.rescale_symm_apply (n : Fin d → ℕ) (Q : AnisoBox d)
    (y : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    ((Q.rescale n).symm y) i = Q.origin n i + (2 : ℝ) ^ (-(n i : ℤ) * Q.level) * y i := rfl

private lemma mem_rescale_image_iff {d : ℕ} (n : Fin d → ℕ) (Q : AnisoBox d)
    (s : Set (EuclideanSpace ℝ (Fin d))) (y : EuclideanSpace ℝ (Fin d)) :
    y ∈ Q.rescale n '' s ↔ (Q.rescale n).symm y ∈ s :=
  ⟨by rintro ⟨x, hx, rfl⟩; simpa using hx,
    fun hy ↦ ⟨(Q.rescale n).symm y, hy, (Q.rescale n).apply_symm_apply y⟩⟩

/-- The rescaling map `T_Q` maps `Q.toSet n` onto `halfOpenUnitCube d`. -/
theorem AnisoBox.rescale_image_toSet (n : Fin d → ℕ) (Q : AnisoBox d) :
    Q.rescale n '' Q.toSet n = halfOpenUnitCube d := by
  ext y; rw [mem_rescale_image_iff]
  simp only [AnisoBox.mem_toSet_iff, mem_halfOpenUnitCube_iff, AnisoBox.rescale_symm_apply,
    AnisoBox.sideLen_def, mem_Ico]
  refine forall_congr' fun i ↦ ?_
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(n i : ℤ) * Q.level) := by positivity
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨nonneg_of_mul_nonneg_right (by linarith) hpos,
      lt_of_mul_lt_mul_left (by linarith : (2 : ℝ) ^ (-(n i : ℤ) * Q.level) * y i <
        (2 : ℝ) ^ (-(n i : ℤ) * Q.level) * 1) hpos.le⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by linarith [mul_nonneg hpos.le h1],
      by linarith [mul_lt_mul_of_pos_left h2 hpos]⟩⟩

/-- The rescaling map `T_Q` maps `closure (Q.toSet n)` onto `closedUnitCube d`. -/
theorem AnisoBox.rescale_image_closure_toSet (n : Fin d → ℕ) (Q : AnisoBox d) :
    Q.rescale n '' closure (Q.toSet n) = closedUnitCube d := by
  ext y; rw [mem_rescale_image_iff, Q.closure_toSet]
  simp only [Set.mem_ofPred_eq, mem_closedUnitCube_iff, AnisoBox.rescale_symm_apply,
    AnisoBox.sideLen_def, mem_Icc]
  refine forall_congr' fun i ↦ ?_
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(n i : ℤ) * Q.level) := by positivity
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨nonneg_of_mul_nonneg_right (by linarith) hpos,
      le_of_mul_le_mul_left (by linarith) hpos⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by linarith [mul_nonneg hpos.le h1],
      by linarith [mul_le_mul_of_nonneg_left h2 hpos.le]⟩⟩

/-- The image box `T_Q(Q')` for `Q.level ≤ Q'.level`, with level `Q'.level - Q.level`. -/
@[expose] def AnisoBox.rescaleBox (n : Fin d → ℕ) (Q Q' : AnisoBox d) : AnisoBox d :=
  ⟨Q'.level - Q.level,
    fun i ↦ Q'.coord i - Q.coord i * (2 : ℤ) ^ (n i * (Q'.level - Q.level).toNat)⟩
theorem AnisoBox.rescaleBox_def (n : Fin d → ℕ) (Q Q' : AnisoBox d) :
    Q.rescaleBox n Q' = ⟨Q'.level - Q.level,
      fun i ↦ Q'.coord i - Q.coord i * (2 : ℤ) ^ (n i * (Q'.level - Q.level).toNat)⟩ := rfl
@[simp, grind =] theorem AnisoBox.rescaleBox_level (n : Fin d → ℕ) (Q Q' : AnisoBox d) :
    (Q.rescaleBox n Q').level = Q'.level - Q.level := rfl
theorem AnisoBox.rescaleBox_length (n : Fin d → ℕ) (Q Q' : AnisoBox d) :
    (Q.rescaleBox n Q').length = Q'.length / Q.length := by
  simp only [AnisoBox.length_def, AnisoBox.rescaleBox_level]
  rw [← zpow_sub₀ (by norm_num)]; ring_nf

/-- When `Q.level ≤ Q'.level`, `T_Q` maps `Q'.toSet n` onto `(Q.rescaleBox n Q').toSet n`. -/
theorem AnisoBox.rescale_image_toSet_box (n : Fin d → ℕ) {Q Q' : AnisoBox d}
    (hl : Q.level ≤ Q'.level) : Q.rescale n '' Q'.toSet n = (Q.rescaleBox n Q').toSet n := by
  ext y; rw [mem_rescale_image_iff]
  simp only [AnisoBox.mem_toSet_iff, AnisoBox.rescale_symm_apply, AnisoBox.origin_apply,
    AnisoBox.sideLen_def, AnisoBox.rescaleBox, mem_Ico]
  refine forall_congr' fun i ↦ ?_
  have htoNat : ((Q'.level - Q.level).toNat : ℤ) = Q'.level - Q.level :=
    Int.toNat_of_nonneg (by omega)
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(n i : ℤ) * Q.level) := by positivity
  have hpow1 : (2 : ℝ) ^ (-(n i : ℤ) * Q.level) *
      (2 : ℝ) ^ (-(n i : ℤ) * (Q'.level - Q.level)) = (2 : ℝ) ^ (-(n i : ℤ) * Q'.level) := by
    rw [← zpow_add₀ (by norm_num)]; congr 1; ring
  have hpow2 : ((2 : ℝ) ^ (n i * (Q'.level - Q.level).toNat)) *
      (2 : ℝ) ^ (-(n i : ℤ) * Q'.level) = (2 : ℝ) ^ (-(n i : ℤ) * Q.level) := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; simp only [Nat.cast_mul, htoNat]; ring
  have hshift : (Q.coord i : ℝ) * (2 : ℝ) ^ (-(n i : ℤ) * Q.level) +
      (2 : ℝ) ^ (-(n i : ℤ) * Q.level) *
        (((Q'.coord i - Q.coord i * (2 : ℤ) ^ (n i * (Q'.level - Q.level).toNat) : ℤ) : ℝ) *
          (2 : ℝ) ^ (-(n i : ℤ) * (Q'.level - Q.level))) =
      (Q'.coord i : ℝ) * (2 : ℝ) ^ (-(n i : ℤ) * Q'.level) := by
    push_cast; linear_combination
      ((Q'.coord i : ℝ) - (Q.coord i : ℝ) * (2 : ℝ) ^ (n i * (Q'.level - Q.level).toNat)) * hpow1 -
        (Q.coord i : ℝ) * hpow2
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨le_of_mul_le_mul_left (by linarith) hpos,
      lt_of_mul_lt_mul_left (by rw [mul_add, hpow1]; linarith) hpos.le⟩,
    fun ⟨h1, h2⟩ ↦ ?_⟩
  have h1' := mul_le_mul_of_nonneg_left h1 hpos.le; have h2' := mul_lt_mul_of_pos_left h2 hpos
  rw [mul_add, hpow1] at h2'; exact ⟨by linarith, by linarith⟩

/-- The preimage box `T_Q⁻¹(Q')` for `0 ≤ Q'.level`, with level `Q.level + Q'.level`. -/
@[expose] def AnisoBox.unrescaleBox (n : Fin d → ℕ) (Q Q' : AnisoBox d) : AnisoBox d :=
  ⟨Q.level + Q'.level, fun i ↦ Q.coord i * (2 : ℤ) ^ (n i * Q'.level.toNat) + Q'.coord i⟩
theorem AnisoBox.unrescaleBox_def (n : Fin d → ℕ) (Q Q' : AnisoBox d) :
    Q.unrescaleBox n Q' = ⟨Q.level + Q'.level,
      fun i ↦ Q.coord i * (2 : ℤ) ^ (n i * Q'.level.toNat) + Q'.coord i⟩ := rfl
@[simp, grind =] theorem AnisoBox.unrescaleBox_level (n : Fin d → ℕ) (Q Q' : AnisoBox d) :
    (Q.unrescaleBox n Q').level = Q.level + Q'.level := rfl
theorem AnisoBox.unrescaleBox_length (n : Fin d → ℕ) (Q Q' : AnisoBox d) :
    (Q.unrescaleBox n Q').length = Q.length * Q'.length := by
  simp only [AnisoBox.length_def, AnisoBox.unrescaleBox_level]
  rw [← zpow_add₀ (by norm_num)]; congr 1; ring

/-- When `0 ≤ Q'.level`, `T_Q ⁻¹' (Q'.toSet n)` equals `(Q.unrescaleBox n Q').toSet n`. -/
theorem AnisoBox.rescale_preimage_toSet (n : Fin d → ℕ) (Q : AnisoBox d) {Q' : AnisoBox d}
    (hl : 0 ≤ Q'.level) : Q.rescale n ⁻¹' Q'.toSet n = (Q.unrescaleBox n Q').toSet n := by
  have hsub : Q.level ≤ (Q.unrescaleBox n Q').level := by
    simp only [AnisoBox.unrescaleBox_level]; omega
  have hrb : Q.rescaleBox n (Q.unrescaleBox n Q') = Q' :=
    AnisoBox.ext (by simp) (funext fun _ ↦ by simp [AnisoBox.rescaleBox, AnisoBox.unrescaleBox])
  have himg := Q.rescale_image_toSet_box n hsub
  rw [hrb] at himg; ext x; rw [mem_preimage, ← himg, (Q.rescale n).injective.mem_set_image]

/-- Counterexample showing that the preimage `T_Q⁻¹(Q')` of an anisotropic dyadic box need not be
an anisotropic dyadic box when `Q'.level < 0`: for `d = 1`, `n = ![1]`, `Q = [1/2, 1)`, and
`Q' = [0, 2)`, the preimage `T_Q⁻¹(Q') = [1/2, 3/2)` is not equal to `R.toSet ![1]` for any
`R : AnisoBox 1`. -/
theorem exists_anisoBox_rescale_preimage_not_anisoBox :
    ∃ (Q Q' : AnisoBox 1),
      ∀ R : AnisoBox 1, Q.rescale ![1] ⁻¹' Q'.toSet ![1] ≠ R.toSet ![1] := by
  let Q : AnisoBox 1 := ⟨1, fun _ ↦ 1⟩; let Q' : AnisoBox 1 := ⟨-1, fun _ ↦ 0⟩
  refine ⟨Q, Q', fun R hEq ↦ ?_⟩
  have hmem : ∀ x : EuclideanSpace ℝ (Fin 1),
      x ∈ Q.rescale ![1] ⁻¹' Q'.toSet ![1] ↔ x 0 ∈ Ico (1 / 2 : ℝ) (3 / 2) := fun x ↦ by
    simp only [mem_preimage, AnisoBox.mem_toSet_iff, AnisoBox.rescale_apply, AnisoBox.origin_apply,
      AnisoBox.sideLen_def, Q, Q', Fin.forall_fin_one, Matrix.cons_val_zero, Nat.cast_one,
      Int.cast_one, Int.cast_zero, one_mul, neg_mul, zpow_one, zpow_neg, zero_mul, zero_add,
      mem_Ico]
    constructor <;> (intro ⟨h1, h2⟩; constructor <;> linarith)
  have hR_iff : ∀ x : EuclideanSpace ℝ (Fin 1), x ∈ R.toSet ![1] ↔
      x 0 ∈ Ico ((R.coord 0 : ℝ) * (2 : ℝ) ^ (-R.level))
        ((R.coord 0 : ℝ) * (2 : ℝ) ^ (-R.level) + (2 : ℝ) ^ (-R.level)) := fun x ↦ by
    simp only [AnisoBox.mem_toSet_iff, AnisoBox.origin_apply, AnisoBox.sideLen_def,
      Fin.forall_fin_one, Matrix.cons_val_zero, Nat.cast_one, neg_mul, one_mul]
  let a : ℝ := (R.coord 0 : ℝ) * (2 : ℝ) ^ (-R.level); let b : ℝ := (2 : ℝ) ^ (-R.level)
  have hIco : Ico (1 / 2 : ℝ) (3 / 2) = Ico a (a + b) := by
    ext t; have ht := Set.ext_iff.mp hEq (WithLp.toLp 2 fun _ ↦ t)
    rw [hmem, hR_iff] at ht; simpa [a, b] using ht
  obtain ⟨ha, hab'⟩ := (Set.Ico_eq_Ico_iff (Or.inl (by norm_num : (1 / 2 : ℝ) < 3 / 2))).mp hIco
  have hb1 : b = 1 := by linarith
  have hl0 : -R.level = 0 := by
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (2 : ℝ) ^ (-R.level) < (2 : ℝ) ^ (0 : ℤ) := zpow_lt_zpow_right₀ (by norm_num) hlt
      simp only [zpow_zero] at this; linarith [show b = (2 : ℝ) ^ (-R.level) from rfl]
    · have : (2 : ℝ) ^ (0 : ℤ) < (2 : ℝ) ^ (-R.level) := zpow_lt_zpow_right₀ (by norm_num) hgt
      simp only [zpow_zero] at this; linarith [show b = (2 : ℝ) ^ (-R.level) from rfl]
  have ha_eq : a = (R.coord 0 : ℝ) := by simp [a, hl0]
  have h2eq : (2 * R.coord 0 : ℤ) = 1 := by
    exact_mod_cast (by push_cast; linarith : ((2 * R.coord 0 : ℤ) : ℝ) = (1 : ℝ))
  omega

/-- The blow-up measure `ν^Q = (ν(Q))⁻¹ • (ν|_Q).map T_Q` of a measure `ν` with respect to an
anisotropic dyadic box `Q`. -/
@[expose] noncomputable def anisoBlowUp (n : Fin d → ℕ) (Q : AnisoBox d)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (ν (Q.toSet n))⁻¹ • (ν.restrict (Q.toSet n)).map (Q.rescale n)
theorem anisoBlowUp_def (n : Fin d → ℕ) (Q : AnisoBox d)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) :
    anisoBlowUp n Q ν = (ν (Q.toSet n))⁻¹ • (ν.restrict (Q.toSet n)).map (Q.rescale n) := rfl

/-- Evaluation formula `ν^Q(E) = ν(T_Q⁻¹(E) ∩ Q) / ν(Q)` for measurable sets `E`. -/
theorem anisoBlowUp_apply (n : Fin d → ℕ) (Q : AnisoBox d)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : MeasurableSet E) :
    anisoBlowUp n Q ν E = ν (Q.rescale n ⁻¹' E ∩ Q.toSet n) / ν (Q.toSet n) := by
  rw [anisoBlowUp_def, smul_apply, smul_eq_mul,
    Measure.map_apply (Q.rescale n).continuous.measurable hE,
    Measure.restrict_apply ((Q.rescale n).continuous.measurable hE), div_eq_mul_inv, mul_comm]

/-- Whenever `0 < ν (Q.toSet n)` and `ν (Q.toSet n) ≠ ⊤`, `anisoBlowUp n Q ν` is a probability
measure. -/
theorem isProbabilityMeasure_anisoBlowUp (n : Fin d → ℕ) (Q : AnisoBox d)
    {ν : Measure (EuclideanSpace ℝ (Fin d))} (hpos : 0 < ν (Q.toSet n))
    (hfin : ν (Q.toSet n) ≠ ⊤) : IsProbabilityMeasure (anisoBlowUp n Q ν) :=
  ⟨by rw [anisoBlowUp_apply n Q ν MeasurableSet.univ, preimage_univ, univ_inter,
        ENNReal.div_self hpos.ne' hfin]⟩

/-- The support of `anisoBlowUp n Q ν` is contained in `closedUnitCube d`. -/
theorem support_anisoBlowUp_subset_closedUnitCube (n : Fin d → ℕ) (Q : AnisoBox d)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) : (anisoBlowUp n Q ν).support ⊆ closedUnitCube d := by
  refine Measure.support_subset_of_isClosed (isClosed_closedUnitCube d) ?_
  rw [mem_ae_iff, anisoBlowUp_apply n Q ν (isClosed_closedUnitCube d).measurableSet.compl]
  have hempty : Q.rescale n ⁻¹' (closedUnitCube d)ᶜ ∩ Q.toSet n = ∅ := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false, not_and]
    intro hnot hxQ
    have hmem : Q.rescale n x ∈ halfOpenUnitCube d :=
      Q.rescale_image_toSet n ▸ mem_image_of_mem _ hxQ
    exact hnot fun i ↦ ⟨(hmem i).1, (hmem i).2.le⟩
  rw [hempty, measure_empty, ENNReal.zero_div]

/-- `support (anisoBlowUp n Q ν) ⊆ closure (T_Q '' (ν.support ∩ Q.toSet n))`. -/
theorem support_anisoBlowUp_subset_rescale_image (n : Fin d → ℕ) (Q : AnisoBox d)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) :
    (anisoBlowUp n Q ν).support ⊆ closure (Q.rescale n '' (ν.support ∩ Q.toSet n)) := by
  refine Measure.support_subset_of_isClosed isClosed_closure ?_
  rw [mem_ae_iff, anisoBlowUp_apply n Q ν isClosed_closure.measurableSet.compl]
  have hsub : Q.rescale n ⁻¹' (closure (Q.rescale n '' (ν.support ∩ Q.toSet n)))ᶜ ∩ Q.toSet n ⊆
      ν.supportᶜ := fun _ ⟨hxpre, hxQ⟩ hxsupp ↦
    hxpre (subset_closure (mem_image_of_mem _ ⟨hxsupp, hxQ⟩))
  rw [measure_mono_null hsub Measure.measure_compl_support, ENNReal.zero_div]

end RescaleAndBlowUp

/-! ### Anisotropic Hausdorff content `anisoContent` and `anisoContentFrom` -/

section AnisoContent

variable {d : ℕ}

/-- The `s`-dimensional anisotropic dyadic Hausdorff content `ℋ^s_{𝒟*}(E)`. -/
@[expose] noncomputable def anisoContent (n : Fin d → ℕ) (s : ℝ)
    (E : Set (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  ⨅ (C : Set (AnisoBox d)) (_ : E ⊆ ⋃ Q ∈ C, Q.toSet n),
    ∑' Q : C, ENNReal.ofReal (Q.1.length ^ s)
theorem anisoContent_def (n : Fin d → ℕ) (s : ℝ) (E : Set (EuclideanSpace ℝ (Fin d))) :
    anisoContent n s E = ⨅ (C : Set (AnisoBox d)) (_ : E ⊆ ⋃ Q ∈ C, Q.toSet n),
      ∑' Q : C, ENNReal.ofReal (Q.1.length ^ s) := rfl

/-- The level-restricted `s`-dimensional anisotropic dyadic Hausdorff content `ℋ^s_{𝒟_J*}(E)`
using only boxes of level `≥ J`. -/
@[expose] noncomputable def anisoContentFrom (n : Fin d → ℕ) (J : ℤ) (s : ℝ)
    (E : Set (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  ⨅ (C : Set (AnisoBox d)) (_ : ∀ Q ∈ C, J ≤ Q.level) (_ : E ⊆ ⋃ Q ∈ C, Q.toSet n),
    ∑' Q : C, ENNReal.ofReal (Q.1.length ^ s)
theorem anisoContentFrom_def (n : Fin d → ℕ) (J : ℤ) (s : ℝ)
    (E : Set (EuclideanSpace ℝ (Fin d))) :
    anisoContentFrom n J s E = ⨅ (C : Set (AnisoBox d)) (_ : ∀ Q ∈ C, J ≤ Q.level)
      (_ : E ⊆ ⋃ Q ∈ C, Q.toSet n), ∑' Q : C, ENNReal.ofReal (Q.1.length ^ s) := rfl

@[simp] theorem anisoContent_empty (n : Fin d → ℕ) (s : ℝ) : anisoContent n s ∅ = 0 := by
  refine le_antisymm ?_ zero_le
  have hcov : (∅ : Set (EuclideanSpace ℝ (Fin d))) ⊆ ⋃ Q ∈ (∅ : Set (AnisoBox d)), Q.toSet n :=
    empty_subset _
  exact (iInf₂_le (∅ : Set (AnisoBox d)) hcov).trans (by rw [tsum_empty])

@[simp] theorem anisoContentFrom_empty (n : Fin d → ℕ) (J : ℤ) (s : ℝ) :
    anisoContentFrom n J s ∅ = 0 := by
  refine le_antisymm ?_ zero_le
  have hlev : ∀ Q ∈ (∅ : Set (AnisoBox d)), J ≤ Q.level := fun _ h ↦ h.elim
  have hcov : (∅ : Set (EuclideanSpace ℝ (Fin d))) ⊆ ⋃ Q ∈ (∅ : Set (AnisoBox d)), Q.toSet n :=
    empty_subset _
  exact (iInf_le_of_le (∅ : Set (AnisoBox d)) (iInf_le_of_le hlev (iInf_le _ hcov))).trans
    (by rw [tsum_empty])

/-- Monotonicity of `anisoContent` in the set. -/
theorem anisoContent_mono {n : Fin d → ℕ} {s : ℝ} {E F : Set (EuclideanSpace ℝ (Fin d))}
    (hEF : E ⊆ F) : anisoContent n s E ≤ anisoContent n s F :=
  le_iInf₂ fun C hC ↦ iInf₂_le C (hEF.trans hC)

/-- Monotonicity of `anisoContentFrom` in the set. -/
theorem anisoContentFrom_mono {n : Fin d → ℕ} {J : ℤ} {s : ℝ}
    {E F : Set (EuclideanSpace ℝ (Fin d))} (hEF : E ⊆ F) :
    anisoContentFrom n J s E ≤ anisoContentFrom n J s F :=
  le_iInf fun C ↦ le_iInf fun hJ ↦ le_iInf fun hC ↦
    iInf_le_of_le C (iInf_le_of_le hJ (iInf_le _ (hEF.trans hC)))

/-- Unrestricted content is always at most level-restricted content:
`ℋ^s_{𝒟*}(E) ≤ ℋ^s_{𝒟_J*}(E)`. -/
theorem anisoContent_le_anisoContentFrom (n : Fin d → ℕ) (J : ℤ) (s : ℝ)
    (E : Set (EuclideanSpace ℝ (Fin d))) : anisoContent n s E ≤ anisoContentFrom n J s E :=
  le_iInf fun C ↦ le_iInf fun _ ↦ le_iInf fun hcov ↦ iInf₂_le C hcov

/-- Single-box upper bound: if `E ⊆ Q.toSet n`, then `ℋ^s_{𝒟*}(E) ≤ ℓ(Q)^s`. -/
theorem anisoContent_le_of_subset_toSet {n : Fin d → ℕ} {s : ℝ} {Q : AnisoBox d}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : E ⊆ Q.toSet n) :
    anisoContent n s E ≤ ENNReal.ofReal (Q.length ^ s) := by
  refine (iInf₂_le ({Q} : Set (AnisoBox d)) (by simpa using hE)).trans ?_; rw [tsum_fintype]; simp

/-- Single-box upper bound for `anisoContentFrom`: if `J ≤ Q.level` and `E ⊆ Q.toSet n`, then
`ℋ^s_{𝒟_J*}(E) ≤ ℓ(Q)^s`. -/
theorem anisoContentFrom_le_of_subset_toSet {n : Fin d → ℕ} {J : ℤ} {s : ℝ} {Q : AnisoBox d}
    (hJ : J ≤ Q.level) {E : Set (EuclideanSpace ℝ (Fin d))} (hE : E ⊆ Q.toSet n) :
    anisoContentFrom n J s E ≤ ENNReal.ofReal (Q.length ^ s) := by
  have hlev : ∀ R ∈ ({Q} : Set (AnisoBox d)), J ≤ R.level := fun _ hR ↦
    (mem_singleton_iff.mp hR) ▸ hJ
  refine (iInf_le_of_le ({Q} : Set (AnisoBox d))
    (iInf_le_of_le hlev (iInf_le _ (by simpa using hE)))).trans ?_
  rw [tsum_fintype]; simp

private lemma tsum_iUnion_le_tsum_tsum {α : Type*} (f : α → ℝ≥0∞) (C : ℕ → Set α) :
    (∑' a : (⋃ k, C k : Set α), f a.1) ≤ ∑' k : ℕ, ∑' a : C k, f a.1 := by
  classical
  have hsub : ∀ S : Set α, (∑' a : S, f a.1) = ∑' a : α, if a ∈ S then f a else 0 := fun S ↦ by
    rw [tsum_subtype (s := S) (f := f)]; exact tsum_congr fun a ↦ by by_cases h : a ∈ S <;> simp [h]
  simp_rw [hsub]; rw [tsum_comm]; refine tsum_le_tsum fun a ↦ ?_
  by_cases ha : a ∈ ⋃ k, C k
  · obtain ⟨k₀, hk₀⟩ := mem_iUnion.mp ha; simp only [ha, ↓reduceIte]
    exact (by simp [hk₀] : f a = if a ∈ C k₀ then f a else 0).trans_le
      (le_tsum (fun k ↦ if a ∈ C k then f a else 0) k₀)
  · simp [ha]

private lemma tsum_inv_two_pow_succ : (∑' k : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ (k + 1)) = 1 := by
  simp_rw [pow_succ']; rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  have hadd : (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ = 1 := by
    simpa [one_div] using ENNReal.add_halves (1 : ℝ≥0∞)
  rw [show (1 : ℝ≥0∞) - (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ by
    rw [← hadd, ENNReal.add_sub_cancel_left (ENNReal.inv_ne_top.mpr two_ne_zero)],
    inv_inv, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

private lemma anisoContentAux_iUnion_le (n : Fin d → ℕ) (P : AnisoBox d → Prop) (s : ℝ)
    (E : ℕ → Set (EuclideanSpace ℝ (Fin d))) :
    (⨅ (C : Set (AnisoBox d)) (_ : ∀ Q ∈ C, P Q) (_ : (⋃ k, E k) ⊆ ⋃ Q ∈ C, Q.toSet n),
      ∑' Q : C, ENNReal.ofReal (Q.1.length ^ s)) ≤
    ∑' k, ⨅ (C : Set (AnisoBox d)) (_ : ∀ Q ∈ C, P Q) (_ : E k ⊆ ⋃ Q ∈ C, Q.toSet n),
      ∑' Q : C, ENNReal.ofReal (Q.1.length ^ s) := by
  classical
  set f : ℕ → ℝ≥0∞ := fun k ↦
    ⨅ (C : Set (AnisoBox d)) (_ : ∀ Q ∈ C, P Q) (_ : E k ⊆ ⋃ Q ∈ C, Q.toSet n),
      ∑' Q : C, ENNReal.ofReal (Q.1.length ^ s)
  by_cases htop : ∑' k, f k = ⊤
  · rw [htop]; exact le_top
  have hfin : ∀ k, f k < ⊤ := fun k ↦
    lt_of_le_of_lt (le_tsum f k) (lt_top_iff_ne_top.mpr htop)
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hpick : ∀ k : ℕ, ∃ C : Set (AnisoBox d), (∀ Q ∈ C, P Q) ∧ E k ⊆ ⋃ Q ∈ C, Q.toSet n ∧
      (∑' Q : C, ENNReal.ofReal (Q.1.length ^ s)) ≤
        f k + (ε : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ (k + 1) := fun k ↦ by
    have hη_pos : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ (k + 1) :=
      ENNReal.mul_pos (ENNReal.coe_pos.mpr hε).ne'
        (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top))
    have hlt := ENNReal.lt_add_right (hfin k).ne hη_pos.ne'
    dsimp only [f] at hlt
    rw [iInf_lt_iff] at hlt; obtain ⟨C, hlt⟩ := hlt
    rw [iInf_lt_iff] at hlt; obtain ⟨hP, hlt⟩ := hlt; rw [iInf_lt_iff] at hlt
    exact ⟨C, hP, hlt.1, hlt.2.le⟩
  choose C hCP hCcov hCsum using hpick
  have hP : ∀ Q ∈ (⋃ k, C k), P Q := fun Q hQ ↦ let ⟨k, hk⟩ := mem_iUnion.mp hQ; hCP k Q hk
  have hcov : (⋃ k, E k) ⊆ ⋃ Q ∈ (⋃ k, C k), Q.toSet n :=
    iUnion_subset fun k ↦ (hCcov k).trans (biUnion_subset_biUnion_left (subset_iUnion C k))
  refine (iInf_le_of_le (⋃ k, C k) (iInf_le_of_le hP (iInf_le _ hcov))).trans ?_
  calc (∑' Q : (⋃ k, C k : Set (AnisoBox d)), ENNReal.ofReal (Q.1.length ^ s))
      ≤ ∑' k, ∑' Q : C k, ENNReal.ofReal (Q.1.length ^ s) :=
        tsum_iUnion_le_tsum_tsum (fun Q ↦ ENNReal.ofReal (Q.length ^ s)) C
    _ ≤ ∑' k, (f k + (ε : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ (k + 1)) := tsum_le_tsum hCsum
    _ = (∑' k, f k) + (ε : ℝ≥0∞) := by
        rw [tsum_add, ENNReal.tsum_mul_left, tsum_inv_two_pow_succ, mul_one]

/-- Countable subadditivity of `anisoContent`. -/
theorem anisoContent_iUnion_le (n : Fin d → ℕ) (s : ℝ)
    (E : ℕ → Set (EuclideanSpace ℝ (Fin d))) :
    anisoContent n s (⋃ k, E k) ≤ ∑' k, anisoContent n s (E k) := by
  simpa [anisoContent_def] using anisoContentAux_iUnion_le n (fun _ ↦ True) s E

/-- Countable subadditivity of `anisoContentFrom`. -/
theorem anisoContentFrom_iUnion_le (n : Fin d → ℕ) (J : ℤ) (s : ℝ)
    (E : ℕ → Set (EuclideanSpace ℝ (Fin d))) :
    anisoContentFrom n J s (⋃ k, E k) ≤ ∑' k, anisoContentFrom n J s (E k) :=
  anisoContentAux_iUnion_le n (fun Q ↦ J ≤ Q.level) s E

/-- Any singleton `{x}` has zero `s`-dimensional anisotropic Hausdorff content for `0 < s`. -/
theorem anisoContent_singleton_eq_zero (n : Fin d → ℕ) {s : ℝ} (hs : 0 < s)
    (x : EuclideanSpace ℝ (Fin d)) : anisoContent n s {x} = 0 := by
  refine le_antisymm ?_ zero_le
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_; rw [zero_add]
  have h2 : Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ (-(m : ℤ))) atTop (𝓝 0) := by
    rw [show (fun m : ℕ ↦ (2 : ℝ) ^ (-(m : ℤ))) = fun m : ℕ ↦ ((2 : ℝ)⁻¹) ^ m from
      funext fun m ↦ by rw [zpow_neg, zpow_natCast, inv_pow]]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have htend : Tendsto (fun m : ℕ ↦ ((2 : ℝ) ^ (-(m : ℤ))) ^ s) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.zero_rpow hs.ne'] using
      (Real.continuous_rpow_const hs.le).continuousAt.tendsto.comp h2
  obtain ⟨m, hm⟩ := (htend.eventually (gt_mem_nhds (NNReal.coe_pos.mpr hε))).exists
  exact (anisoContent_le_of_subset_toSet (Q := AnisoBox.ofPoint n (m : ℤ) x)
    (singleton_subset_iff.mpr (AnisoBox.mem_ofPoint n (m : ℤ) x))).trans
    ((ENNReal.ofReal_le_ofReal hm.le).trans_eq ENNReal.ofReal_coe_nnreal)

/-- Every bounded subset of `EuclideanSpace ℝ (Fin d)` has finite `anisoContentFrom n J s`. -/
theorem anisoContentFrom_lt_top_of_isBounded (n : Fin d → ℕ) (J : ℤ) (s : ℝ)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : Bornology.IsBounded E) :
    anisoContentFrom n J s E < ⊤ := by
  classical
  obtain ⟨R, hR⟩ := hE.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  let lo : Fin d → ℤ := fun i ↦ ⌊(-R) * (2 : ℝ) ^ ((n i : ℤ) * J)⌋ - 1
  let hi : Fin d → ℤ := fun i ↦ ⌈R * (2 : ℝ) ^ ((n i : ℤ) * J)⌉ + 1
  let F : Finset (AnisoBox d) :=
    (Fintype.piFinset fun i : Fin d ↦ Finset.Icc (lo i) (hi i)).image (fun c ↦ ⟨J, c⟩)
  have hlev : ∀ Q ∈ (F : Set (AnisoBox d)), J ≤ Q.level := fun Q hQ ↦ by
    rw [Finset.mem_coe, Finset.mem_image] at hQ; obtain ⟨_, _, rfl⟩ := hQ; exact le_rfl
  have hcov : E ⊆ ⋃ Q ∈ (F : Set (AnisoBox d)), Q.toSet n := fun x hx ↦ by
    have hxnorm : ‖x‖ ≤ R := by have := hR hx; rwa [Metric.mem_closedBall, dist_zero_right] at this
    let Q := AnisoBox.ofPoint n J x
    refine mem_iUnion₂.mpr ⟨Q, ?_, AnisoBox.mem_ofPoint n J x⟩
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨Q.coord, Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr ?_, rfl⟩
    have hxi : |x i| ≤ R :=
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i : |x i| ≤ ‖x‖).trans hxnorm
    have hpos : (0 : ℝ) < (2 : ℝ) ^ ((n i : ℤ) * J) := by positivity
    have h1 := mul_le_mul_of_nonneg_right (abs_le.mp hxi).1 hpos.le
    have h2 := mul_le_mul_of_nonneg_right (abs_le.mp hxi).2 hpos.le
    have hlo : lo i ≤ ⌊x i * (2 : ℝ) ^ ((n i : ℤ) * J)⌋ := by
      have := Int.floor_mono h1; dsimp only [lo]; omega
    have hhi : ⌊x i * (2 : ℝ) ^ ((n i : ℤ) * J)⌋ ≤ hi i := by
      have hleZ : ⌊x i * (2 : ℝ) ^ ((n i : ℤ) * J)⌋ ≤ ⌈R * (2 : ℝ) ^ ((n i : ℤ) * J)⌉ := by
        exact_mod_cast ((Int.floor_le _).trans h2).trans (Int.le_ceil _)
      dsimp only [hi]; omega
    exact ⟨hlo, hhi⟩
  refine lt_of_le_of_lt (iInf_le_of_le (F : Set (AnisoBox d))
    (iInf_le_of_le hlev (iInf_le _ hcov))) ?_
  rw [tsum_fintype]; exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top

/-- **Reversed inequality**: if `0 ≤ s` and `E` is contained in some box `Q₀` of level
`J ≤ Q₀.level`, then `anisoContent n s E = anisoContentFrom n J s E`. -/
theorem anisoContent_eq_anisoContentFrom_of_subset_box {n : Fin d → ℕ} {J : ℤ} {s : ℝ}
    (hs : 0 ≤ s) {Q₀ : AnisoBox d} (hJ : J ≤ Q₀.level)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : E ⊆ Q₀.toSet n) :
    anisoContent n s E = anisoContentFrom n J s E := by
  refine le_antisymm (anisoContent_le_anisoContentFrom n J s E) (le_iInf₂ fun C hcov ↦ ?_)
  by_cases hall : ∀ Q ∈ C, J ≤ Q.level
  · exact iInf_le_of_le C (iInf_le_of_le hall (iInf_le _ hcov))
  · push Not at hall; obtain ⟨Q₁, hQ₁C, hQ₁lt⟩ := hall
    have hlen_le : Q₀.length ≤ Q₁.length := by
      simp only [AnisoBox.length_def]; exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    calc anisoContentFrom n J s E ≤ ENNReal.ofReal (Q₀.length ^ s) :=
          anisoContentFrom_le_of_subset_toSet hJ hE
      _ ≤ ENNReal.ofReal (Q₁.length ^ s) :=
          ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow Q₀.length_pos.le hlen_le hs)
      _ ≤ ∑' Q : C, ENNReal.ofReal (Q.1.length ^ s) :=
          le_tsum (fun Q : C ↦ ENNReal.ofReal (Q.1.length ^ s)) ⟨Q₁, hQ₁C⟩

private lemma exists_cube_cover_of_anisoBox {n : Fin d → ℕ} (Q : AnisoBox d) (hQ : 0 ≤ Q.level) :
    let side : ℝ := (2 : ℝ) ^ (-(anisoMax n : ℤ) * Q.level)
    let M : ℕ := 2 ^ (Q.level.toNat * (d * anisoMax n - anisoSum n))
    ∃ (ι : Type) (_ : Fintype ι) (f : ι → Set (EuclideanSpace ℝ (Fin d))),
      Fintype.card ι = M ∧ Q.toSet n ⊆ ⋃ a : ι, f a ∧
      ∀ a : ι, Metric.ediam (f a) ≤ ENNReal.ofReal (Real.sqrt d * side) := by
  intro side M
  let gap : Fin d → ℕ := fun i ↦ (anisoMax n - n i) * Q.level.toNat
  let ι := ∀ i : Fin d, Fin (2 ^ gap i)
  let f : ι → Set (EuclideanSpace ℝ (Fin d)) := fun a ↦ {x | ∀ i : Fin d,
    x i ∈ Ico (Q.origin n i + (a i : ℝ) * side) (Q.origin n i + ((a i : ℕ) + 1 : ℝ) * side)}
  refine ⟨ι, inferInstance, f, ?_, ?_, ?_⟩
  · have hsum_gap : ∑ i : Fin d, gap i = Q.level.toNat * (d * anisoMax n - anisoSum n) := by
      simp only [gap]; rw [← Finset.sum_mul, mul_comm]; congr 1
      have hadd : (∑ i : Fin d, (anisoMax n - n i)) + anisoSum n = d * anisoMax n := by
        rw [anisoSum_def, ← Finset.sum_add_distrib]
        calc ∑ i : Fin d, (anisoMax n - n i + n i) = ∑ _i : Fin d, anisoMax n :=
              Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (le_anisoMax n i)
          _ = d * anisoMax n := by simp
      omega
    rw [show Fintype.card ι = ∏ i : Fin d, 2 ^ gap i by simp [ι],
      Finset.prod_pow_eq_pow_sum, hsum_gap]
  · intro x hx; have hside_pos : 0 < side := by positivity
    have hratio : ∀ i : Fin d, Q.sideLen n i = (2 : ℝ) ^ gap i * side := fun i ↦ by
      simp only [AnisoBox.sideLen_def, side, gap]; rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
      congr 1; rw [Nat.cast_mul, Nat.cast_sub (le_anisoMax n i), Int.toNat_of_nonneg hQ]; ring
    let a : ι := fun i ↦ ⟨Nat.floor ((x i - Q.origin n i) / side), by
      have hge := div_nonneg (sub_nonneg.mpr (hx i).1) hside_pos.le
      have hlt : (x i - Q.origin n i) / side < (2 : ℝ) ^ gap i := by
        rw [div_lt_iff₀ hside_pos, ← hratio i]; linarith [(hx i).2]
      exact (Nat.floor_lt hge).mpr (by exact_mod_cast hlt)⟩
    refine mem_iUnion.mpr ⟨a, fun i ↦ ?_⟩
    have hge := div_nonneg (sub_nonneg.mpr (hx i).1) hside_pos.le
    have hfl1 := (le_div_iff₀ hside_pos).mp (Nat.floor_le hge)
    have hfl2 := (div_lt_iff₀ hside_pos).mp (Nat.lt_floor_add_one ((x i - Q.origin n i) / side))
    exact ⟨by simp only [a]; linarith, by simp only [a]; linarith⟩
  · intro a; have hside_pos : 0 < side := by positivity
    refine Metric.ediam_le_of_forall_dist_le fun x hx y hy ↦ ?_; rw [EuclideanSpace.dist_eq]
    have hsum : ∑ i : Fin d, dist (x i) (y i) ^ 2 ≤ (d : ℝ) * side ^ 2 := by
      calc ∑ i : Fin d, dist (x i) (y i) ^ 2 ≤ ∑ _i : Fin d, side ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ by
              rw [Real.dist_eq]
              have habs : |x i - y i| ≤ side :=
                abs_le.mpr ⟨by linarith [(hx i).1, (hy i).2], by linarith [(hx i).2, (hy i).1]⟩
              exact sq_le_sq' (by linarith [abs_nonneg (x i - y i)]) habs
        _ = (d : ℝ) * side ^ 2 := by simp
    calc Real.sqrt (∑ i : Fin d, dist (x i) (y i) ^ 2)
        ≤ Real.sqrt ((d : ℝ) * side ^ 2) := Real.sqrt_le_sqrt hsum
      _ = Real.sqrt d * side := by rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hside_pos.le]

/-- **Positivity of anisotropic Hausdorff content**: in positive dimension `1 ≤ d` with
`∀ i, 1 ≤ n i`, if `0 ≤ s` and `s < S[n] - (d - (dimH E).toReal) * N[n]`, then
`0 < anisoContent n s E`. -/
theorem anisoContent_pos_of_lt_dimH (hd : 1 ≤ d) {n : Fin d → ℕ} (hn : ∀ i, 1 ≤ n i)
    {s : ℝ} (hs : 0 ≤ s) {E : Set (EuclideanSpace ℝ (Fin d))}
    (hlt : s < (anisoSum n : ℝ) - ((d : ℝ) - (dimH E).toReal) * (anisoMax n : ℝ)) :
    0 < anisoContent n s E := by
  classical
  have hN1 : 1 ≤ anisoMax n := one_le_anisoMax hd hn
  have hNpos : (0 : ℝ) < (anisoMax n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hS_le : (anisoSum n : ℝ) ≤ (d : ℝ) * (anisoMax n : ℝ) := by
    exact_mod_cast anisoSum_le_mul_anisoMax n
  let α : ℝ := (d : ℝ) - ((anisoSum n : ℝ) - s) / (anisoMax n : ℝ)
  have hα_nonneg : 0 ≤ α := by dsimp only [α]; rw [sub_nonneg, div_le_iff₀ hNpos]; linarith
  have hα_lt_dim : α < (dimH E).toReal := by
    dsimp only [α]
    have := (lt_div_iff₀ hNpos).mpr (by linarith :
      ((d : ℝ) - (dimH E).toReal) * (anisoMax n : ℝ) < (anisoSum n : ℝ) - s); linarith
  have hs_eq : s = (anisoSum n : ℝ) - ((d : ℝ) - α) * (anisoMax n : ℝ) := by
    dsimp only [α]; field_simp [hNpos.ne']; ring
  let αNN : ℝ≥0 := ⟨α, hα_nonneg⟩
  have hα_lt_dimE : (αNN : ℝ≥0∞) < dimH E := by
    have h := (ENNReal.ofReal_lt_iff_lt_toReal hα_nonneg (Real.dimH_ne_top E)).mpr hα_lt_dim
    rwa [ENNReal.ofReal_eq_coe_nnreal hα_nonneg] at h
  have hpos_iSup : (0 : ℝ≥0∞) < ⨆ (r : ℝ≥0∞) (_ : 0 < r),
      ⨅ (t : ℕ → Set (EuclideanSpace ℝ (Fin d))) (_ : E ⊆ ⋃ k, t k)
        (_ : ∀ k, Metric.ediam (t k) ≤ r), ∑' k, ⨆ _ : (t k).Nonempty, Metric.ediam (t k) ^ α := by
    have hpos_H : (0 : ℝ≥0∞) < μH[(αNN : ℝ)] E := by
      rw [hausdorffMeasure_of_lt_dimH hα_lt_dimE]; exact ENNReal.zero_lt_top
    rwa [Measure.hausdorffMeasure_apply] at hpos_H
  rw [lt_iSup_iff] at hpos_iSup; obtain ⟨r₀, hpos_r₀⟩ := hpos_iSup
  rw [lt_iSup_iff] at hpos_r₀; obtain ⟨hr₀_pos, hHδ_pos⟩ := hpos_r₀
  let δ : ℝ := min 1 (min r₀ 1).toReal
  have hδ_pos : 0 < δ := lt_min zero_lt_one (ENNReal.toReal_pos (lt_min hr₀_pos zero_lt_one).ne'
    (lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top).ne)
  have hδ_le_r₀ : ENNReal.ofReal δ ≤ r₀ := (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans
    ((ENNReal.ofReal_toReal (lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top).ne).trans_le
      (min_le_left _ _))
  have hsqrt_pos : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hsqrt_ge_one : (1 : ℝ) ≤ Real.sqrt d := by
    rw [Real.le_sqrt zero_le_one (Nat.cast_nonneg d)]; exact_mod_cast hd
  let c₁ : ℝ≥0∞ := ENNReal.ofReal ((δ / Real.sqrt d) ^ (s / (anisoMax n : ℝ)))
  let c₂ : ℝ≥0∞ := (⨅ (t : ℕ → Set (EuclideanSpace ℝ (Fin d))) (_ : E ⊆ ⋃ k, t k)
    (_ : ∀ k, Metric.ediam (t k) ≤ r₀),
    ∑' k, ⨆ _ : (t k).Nonempty, Metric.ediam (t k) ^ α) / ENNReal.ofReal (Real.sqrt d ^ α)
  have hc₁ : 0 < c₁ := ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (div_pos hδ_pos hsqrt_pos) _)
  have hc₂ : 0 < c₂ := ENNReal.div_pos hHδ_pos.ne' ENNReal.ofReal_ne_top
  refine lt_of_lt_of_le (lt_min hc₁ hc₂) (le_iInf₂ fun C hcov ↦ ?_)
  by_cases hbig : ∃ Q₀ ∈ C, δ / Real.sqrt d ≤ Q₀.length ^ anisoMax n
  · obtain ⟨Q₀, hQ₀C, hQ₀big⟩ := hbig; refine (min_le_left _ _).trans ?_
    have hpow : (δ / Real.sqrt d) ^ (s / (anisoMax n : ℝ)) ≤ Q₀.length ^ s := by
      refine (Real.rpow_le_rpow (div_nonneg hδ_pos.le hsqrt_pos.le) hQ₀big
        (div_nonneg hs hNpos.le)).trans_eq ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul Q₀.length_pos.le, mul_div_cancel₀ _ hNpos.ne']
    exact (ENNReal.ofReal_le_ofReal hpow).trans
      (le_tsum (fun Q : C ↦ ENNReal.ofReal (Q.1.length ^ s)) ⟨Q₀, hQ₀C⟩)
  · push Not at hbig; refine (min_le_right _ _).trans ?_
    have hQ_nonneg : ∀ Q : C, 0 ≤ Q.1.level := fun Q ↦ by
      have hlt1 : Q.1.length ^ anisoMax n < 1 :=
        (hbig Q.1 Q.2).trans_le ((div_le_one hsqrt_pos).mpr ((min_le_left _ _).trans hsqrt_ge_one))
      by_contra hneg; push Not at hneg
      have hge1 : (1 : ℝ) ≤ Q.1.length := by
        rw [AnisoBox.length_def]; exact one_le_zpow₀ (by norm_num) (by omega)
      exact not_lt_of_ge (one_le_pow₀ hge1) hlt1
    choose ι hι f hcard hsub hdiam using fun Q : C ↦ exists_cube_cover_of_anisoBox Q.1 (hQ_nonneg Q)
    obtain ⟨emb, hemb⟩ := Countable.exists_injective_nat (Σ Q : C, ι Q)
    let t : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun k ↦
      if h : ∃ p : (Σ Q : C, ι Q), emb p = k then
        f (Classical.choose h).1 (Classical.choose h).2 else ∅
    have ht_cov : E ⊆ ⋃ k : ℕ, t k := fun x hx ↦ by
      obtain ⟨Q, hQC, hxQ⟩ := mem_iUnion₂.mp (hcov hx)
      obtain ⟨a, hxa⟩ := mem_iUnion.mp (hsub ⟨Q, hQC⟩ hxQ)
      let p : (Σ Q : C, ι Q) := ⟨⟨Q, hQC⟩, a⟩; refine mem_iUnion.mpr ⟨emb p, ?_⟩
      have hex : ∃ q : (Σ Q : C, ι Q), emb q = emb p := ⟨p, rfl⟩
      simp only [t, dite_eq_left hex]; rw [hemb (Classical.choose_spec hex)]; exact hxa
    have ht_diam : ∀ k : ℕ, Metric.ediam (t k) ≤ r₀ := fun k ↦ by
      dsimp only [t]; split_ifs with h
      · let p := Classical.choose h
        have hle_δ : Real.sqrt d * (2 : ℝ) ^ (-(anisoMax n : ℤ) * p.1.1.level) ≤ δ := by
          rw [show (2 : ℝ) ^ (-(anisoMax n : ℤ) * p.1.1.level) = p.1.1.length ^ anisoMax n by
            rw [AnisoBox.length_def, ← zpow_natCast, ← zpow_mul]; congr 1; ring]
          exact ((lt_div_iff₀' hsqrt_pos).mp (hbig p.1.1 p.1.2)).le
        exact (hdiam p.1 p.2).trans ((ENNReal.ofReal_le_ofReal hle_δ).trans hδ_le_r₀)
      · simp
    let g : ℕ → ℝ≥0∞ := fun k ↦
      if h : ∃ p : (Σ Q : C, ι Q), emb p = k then ENNReal.ofReal (Real.sqrt d ^ α *
        ((2 : ℝ) ^ (-(anisoMax n : ℤ) * (Classical.choose h).1.1.level)) ^ α) else 0
    have hterm_le : ∀ k : ℕ, (⨆ _ : (t k).Nonempty, Metric.ediam (t k) ^ α) ≤ g k := fun k ↦ by
      dsimp only [t, g]; split_ifs with h
      · refine iSup_le fun _ ↦ ?_; let p := Classical.choose h
        have hpos_s : (0 : ℝ) < (2 : ℝ) ^ (-(anisoMax n : ℤ) * p.1.1.level) := by positivity
        refine (ENNReal.rpow_le_rpow (hdiam p.1 p.2) hα_nonneg).trans_eq ?_
        rw [ENNReal.ofReal_rpow_of_pos (mul_pos hsqrt_pos hpos_s),
          Real.mul_rpow hsqrt_pos.le hpos_s.le]
      · simp
    have htsum_g : ∑' k : ℕ, g k = ∑' p : (Σ Q : C, ι Q), ENNReal.ofReal (Real.sqrt d ^ α *
        ((2 : ℝ) ^ (-(anisoMax n : ℤ) * p.1.1.level)) ^ α) := by
      have hsupp : Function.support g ⊆ range emb := fun k hk ↦ by
        rw [Function.mem_support] at hk; by_contra hnot
        exact hk (by dsimp only [g]; exact dite_eq_right fun h ↦ hnot h)
      rw [← Function.Injective.tsum_eq hemb hsupp]; refine tsum_congr fun p ↦ ?_
      have hex : ∃ q : (Σ Q : C, ι Q), emb q = emb p := ⟨p, rfl⟩
      dsimp only [g]; rw [dite_eq_left hex, hemb (Classical.choose_spec hex)]
    have hsum_sigma : (∑' p : (Σ Q : C, ι Q), ENNReal.ofReal (Real.sqrt d ^ α *
          ((2 : ℝ) ^ (-(anisoMax n : ℤ) * p.1.1.level)) ^ α)) =
        ENNReal.ofReal (Real.sqrt d ^ α) * ∑' Q : C, ENNReal.ofReal (Q.1.length ^ s) := by
      rw [tsum_sigma (f := fun (Q : C) (_ : ι Q) ↦ ENNReal.ofReal (Real.sqrt d ^ α *
        ((2 : ℝ) ^ (-(anisoMax n : ℤ) * Q.1.level)) ^ α)), ← ENNReal.tsum_mul_left]
      refine tsum_congr fun Q ↦ ?_
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, hcard Q, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]; congr 1
      have hM : ((2 ^ (Q.1.level.toNat * (d * anisoMax n - anisoSum n)) : ℕ) : ℝ) =
          (2 : ℝ) ^ ((Q.1.level * ((d : ℤ) * (anisoMax n : ℤ) - (anisoSum n : ℤ)) : ℤ) : ℝ) := by
        rw [Real.rpow_intCast]; push_cast
        rw [← zpow_natCast, Nat.cast_mul, Int.toNat_of_nonneg (hQ_nonneg Q),
          Nat.cast_sub (anisoSum_le_mul_anisoMax n), Nat.cast_mul]
      rw [hM, show ((2 : ℝ) ^ (-(anisoMax n : ℤ) * Q.1.level)) ^ α =
          (2 : ℝ) ^ ((-(anisoMax n : ℤ) * Q.1.level : ℤ) * α) by
          rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num)],
        show Q.1.length ^ s = (2 : ℝ) ^ ((-Q.1.level : ℤ) * s) by
          rw [AnisoBox.length_def, ← Real.rpow_intCast, ← Real.rpow_mul (by norm_num)]]
      have hexp : ((Q.1.level * ((d : ℤ) * (anisoMax n : ℤ) - (anisoSum n : ℤ)) : ℤ) : ℝ) +
          ((-(anisoMax n : ℤ) * Q.1.level : ℤ) : ℝ) * α = ((-Q.1.level : ℤ) : ℝ) * s := by
        rw [hs_eq]; push_cast; ring
      rw [mul_left_comm, ← Real.rpow_add (by norm_num), hexp]
    rw [ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.mpr (by positivity)).ne')
      (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact (iInf₂_le t ht_cov).trans ((iInf_le _ ht_diam).trans
      ((tsum_le_tsum hterm_le).trans_eq (by rw [htsum_g, hsum_sigma])))

end AnisoContent

/-! ### Concrete `[Nontrivial]` witnesses -/

section Witnesses

/-- Positive witness in `EuclideanSpace ℝ (Fin 2)` with anisotropic exponents `n = ![1, 2]`:
`0 < anisoContent ![1, 2] 2 (halfOpenUnitCube 2)`. -/
theorem anisoContent_halfOpenUnitCube_two_pos :
    0 < anisoContent (![1, 2] : Fin 2 → ℕ) 2 (halfOpenUnitCube 2) := by
  have hn : ∀ i : Fin 2, 1 ≤ (![1, 2] : Fin 2 → ℕ) i := fun i ↦ by fin_cases i <;> decide
  have hS : anisoSum (![1, 2] : Fin 2 → ℕ) = 3 := by rw [anisoSum_def, Fin.sum_univ_two]; rfl
  have hN : anisoMax (![1, 2] : Fin 2 → ℕ) = 2 := by rw [anisoMax_def]; decide
  have hint : (interior (halfOpenUnitCube 2)).Nonempty := by
    let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℝ))
    refine ⟨p, mem_interior.mpr ⟨Metric.ball p (1 / 4), fun x hx i ↦ ?_, Metric.isOpen_ball,
      Metric.mem_ball_self (by norm_num)⟩⟩
    have hxi : |x i - p i| < 1 / 4 := (by
      rw [dist_eq_norm]; simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - p) i :
      |x i - p i| ≤ dist x p).trans_lt (Metric.mem_ball.mp hx)
    have hpi : p i = 1 / 2 := rfl; rw [hpi, abs_lt] at hxi; exact ⟨by linarith, by linarith⟩
  have hdim : (dimH (halfOpenUnitCube 2)).toReal = 2 := by
    rw [Real.dimH_of_nonempty_interior hint, finrank_euclideanSpace_fin, ENNReal.toReal_natCast]
    norm_num
  refine anisoContent_pos_of_lt_dimH (by omega) hn (by norm_num) ?_; rw [hS, hN, hdim]; norm_num

/-- Negative witness in `EuclideanSpace ℝ (Fin 2)` with anisotropic exponents `n = ![1, 2]`:
the singleton `{0}` has zero `1`-dimensional anisotropic Hausdorff content. -/
theorem anisoContent_singleton_zero_two :
    anisoContent (![1, 2] : Fin 2 → ℕ) 1 ({(0 : EuclideanSpace ℝ (Fin 2))} : Set _) = 0 :=
  anisoContent_singleton_eq_zero (![1, 2] : Fin 2 → ℕ) zero_lt_one 0

end Witnesses

end Papers.arxiv_2304_02882

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Bilal Moustaid, Mohamed Laghdir,
   Issam Dali, Ahmed Rikouane, "Sequential Henig proper optimality conditions for multiobjective
   fractional programming problems via sequential proper subdifferential calculus",
   arXiv:2302.10297, https://arxiv.org/abs/2302.10297. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.FenchelRockafellar
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2302_10297.ConeScalarization

import Mathlib.Analysis.PSeries
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Multiobjective Fractional Programming, Dilating Cones, and Classical KKT Conditions

This module formalizes the multiobjective fractional programming setup `(P)`, the Dinkelbach-type
parametric problem `(P_{xBar})`, the Henig dilating cones `K_ε` and their positive polar cones
`K_ε^*`, Proposition 1 (`\label{l60}`), Lemma 2 (`\label{l61}`), and Theorem 9
(`\label{optimalite classic}`) from Section 4 of Moustaid, Laghdir, Dali, and Rikouane
(`arXiv:2302.10297v1`).

## Main declarations & source correspondence (`arXiv:2302.10297v1`)

* Cones on `EuclideanSpace ℝ (Fin m)` (lines 394–401): `orthantPointedCone`,
  `isPointedCone_orthantPointedCone`, `isNontrivialCone_orthantPointedCone`, `onesVec`,
  `henigCone`, `mem_henigCone_iff_exists_nonneg_sum`, `henigPolarCone`,
  `mem_henigPolarCone_iff_forall_coord`, `henigCone_sub_zero_subset_interior_orthant`,
  `orthant_sub_zero_subset_interior_henigPolarCone`, `mem_strictDualCone_orthant_iff`.
* Fractional/parametric setup (lines 390–394, 406–408): `fracFeasibleSet`, `fracRatio`,
  `fracObj`, `paramObj`.
* Proposition 1 (`\label{l60}`, lines 402–405): `isHenigProperlyEfficient_fracObj_iff`
  (punctured `-K_ε^* \ {0}`) and `not_unpunctured_l60_of_mem` (disproof of unpunctured `-K_ε^*`
  at `x = xBar`).
* Lemma 2 (`\label{l61}`, lines 409–441):
  `isHenigProperlyEfficient_fracObj_iff_paramObj_of_bddRatio` (under a uniform denominator-ratio
  bound), `isHenigProperlyEfficient_fracObj_iff_paramObj_of_pos_bounds`, and
  `exists_counterexample_unbounded_l61` (counterexample on `ℓ²(ℕ, ℝ)` without ratio bound).
* Theorem 9 (`\label{optimalite classic}`, lines 745–784): `HasMoreauRockafellarCQ`,
  `subdifferential_add_erealIndicator_comp_eq`, `isHenigProperlyEfficient_paramObj_iff_kkt_of_cq`,
  and `isHenigProperlyEfficient_fracObj_iff_kkt_of_cq`.
-/

namespace Papers.arxiv_2302_10297

open Set Topology Filter
open scoped ENNReal RealInnerProductSpace Pointwise

public section
noncomputable section

universe u v

/-! ### Private coordinate helpers on `EuclideanSpace ℝ (Fin m)` -/

private lemma euclid_add_apply {m : ℕ} (x y : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    (x + y) i = x i + y i := rfl
private lemma euclid_sub_apply {m : ℕ} (x y : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    (x - y) i = x i - y i := rfl
private lemma euclid_neg_apply {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    (-x) i = -x i := rfl
private lemma euclid_smul_apply {m : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    (c • x) i = c * x i := rfl
private lemma euclid_sum_apply {m : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin m)) (k : Fin m) :
    (∑ i ∈ s, f i) k = ∑ i ∈ s, f i k := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, euclid_add_apply, ih]
private lemma euclid_single_apply {m : ℕ} (i j : Fin m) (a : ℝ) :
    EuclideanSpace.single i a j = if j = i then a else 0 := Pi.single_apply i a j

/-! ### Orthant cone, Henig dilating cones `K_ε`, and polar cones `K_ε^*` -/

/-- The nonnegative orthant `ℝ^m_+` as a `PointedCone` in `EuclideanSpace ℝ (Fin m)`. -/
def orthantPointedCone (m : ℕ) : PointedCone ℝ (EuclideanSpace ℝ (Fin m)) where
  carrier := {z | ∀ i, 0 ≤ z i}
  zero_mem' _ := le_rfl
  add_mem' ha hb i := add_nonneg (ha i) (hb i)
  smul_mem' c _ hz i := mul_nonneg c.2 (hz i)

/-- Defining set-comprehension formula for `orthantPointedCone`. -/
theorem orthantPointedCone_def (m : ℕ) :
    (orthantPointedCone m : Set (EuclideanSpace ℝ (Fin m))) = {z | ∀ i, 0 ≤ z i} := by
  unfold orthantPointedCone; rfl

/-- Membership characterization for `orthantPointedCone`. -/
@[simp]
theorem mem_orthantPointedCone_iff {m : ℕ} {z : EuclideanSpace ℝ (Fin m)} :
    z ∈ orthantPointedCone m ↔ ∀ i, 0 ≤ z i := by unfold orthantPointedCone; exact Iff.rfl

/-- The nonnegative orthant `orthantPointedCone m` is pointed (`K ∩ (-K) = {0}`). -/
theorem isPointedCone_orthantPointedCone (m : ℕ) : IsPointedCone (orthantPointedCone m) := by
  rw [isPointedCone_iff]
  intro z hz hneg
  rw [mem_orthantPointedCone_iff] at hz hneg
  ext i
  have h1 : 0 ≤ z i := hz i; have h2 : 0 ≤ -z i := hneg i
  have h0 : (0 : EuclideanSpace ℝ (Fin m)) i = 0 := rfl
  rw [h0]; linarith

/-- For `1 ≤ m`, `orthantPointedCone m` is nontrivial. -/
theorem isNontrivialCone_orthantPointedCone {m : ℕ} (hm : 1 ≤ m) :
    IsNontrivialCone (orthantPointedCone m) := by
  rw [isNontrivialCone_iff]
  let i₀ : Fin m := ⟨0, hm⟩
  refine ⟨EuclideanSpace.single i₀ 1, ?_, fun h0 ↦ ?_⟩
  · rw [mem_orthantPointedCone_iff]
    intro i; rw [euclid_single_apply]; split_ifs <;> norm_num
  · have h1 : EuclideanSpace.single i₀ (1 : ℝ) i₀ = (0 : EuclideanSpace ℝ (Fin m)) i₀ :=
      congrFun (congrArg WithLp.ofLp h0) i₀
    rw [euclid_single_apply, ite_eq_left rfl] at h1; exact one_ne_zero h1

/-- The all-ones vector `e = (1, ..., 1)` in `EuclideanSpace ℝ (Fin m)`. -/
def onesVec (m : ℕ) : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))

/-- Coordinate evaluation of `onesVec m`. -/
@[simp]
theorem onesVec_apply (m : ℕ) (i : Fin m) : onesVec m i = 1 := by unfold onesVec; rfl

/-- Expansion of `onesVec m` as the sum of standard basis vectors. -/
theorem onesVec_eq_sum_single (m : ℕ) :
    onesVec m = ∑ i : Fin m, EuclideanSpace.single i 1 := by
  ext j; rw [onesVec_apply, euclid_sum_apply]; simp_rw [euclid_single_apply]; simp

/-- The Henig dilating cone `K_ε` on `EuclideanSpace ℝ (Fin m)` (paper lines 394–395). -/
def henigCone (m : ℕ) (ε : ℝ) : PointedCone ℝ (EuclideanSpace ℝ (Fin m)) where
  carrier := {z | ∀ i, (ε / (1 + (m : ℝ) * ε)) * ∑ j, z j ≤ z i}
  zero_mem' _ := by simp
  add_mem' {z₁ z₂} hz₁ hz₂ i := by
    change (ε / (1 + (m : ℝ) * ε)) * ∑ j, (z₁ + z₂) j ≤ (z₁ + z₂) i
    simp_rw [euclid_add_apply]; rw [Finset.sum_add_distrib, mul_add]
    exact add_le_add (hz₁ i) (hz₂ i)
  smul_mem' c {z} hz i := by
    change (ε / (1 + (m : ℝ) * ε)) * ∑ j, ((c : ℝ) • z) j ≤ ((c : ℝ) • z) i
    simp_rw [euclid_smul_apply]; rw [← Finset.mul_sum]
    have hmul : (ε / (1 + (m : ℝ) * ε)) * ((c : ℝ) * ∑ j, z j) =
        (c : ℝ) * ((ε / (1 + (m : ℝ) * ε)) * ∑ j, z j) := by ring
    rw [hmul]; exact mul_le_mul_of_nonneg_left (hz i) c.2

/-- Defining set-comprehension formula for `henigCone`. -/
theorem henigCone_def (m : ℕ) (ε : ℝ) :
    (henigCone m ε : Set (EuclideanSpace ℝ (Fin m))) =
      {z | ∀ i, (ε / (1 + (m : ℝ) * ε)) * ∑ j, z j ≤ z i} := by unfold henigCone; rfl

/-- Membership characterization for `henigCone`. -/
@[simp]
theorem mem_henigCone_iff {m : ℕ} {ε : ℝ} {z : EuclideanSpace ℝ (Fin m)} :
    z ∈ henigCone m ε ↔ ∀ i, (ε / (1 + (m : ℝ) * ε)) * ∑ j, z j ≤ z i := by
  unfold henigCone; exact Iff.rfl

private lemma one_add_nat_mul_pos {m : ℕ} {ε : ℝ} (hε : 0 ≤ ε) : 0 < 1 + (m : ℝ) * ε := by
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; nlinarith

private lemma sum_genVec_apply {m : ℕ} (ε : ℝ) (α : Fin m → ℝ) (k : Fin m) :
    (∑ i : Fin m, α i • (EuclideanSpace.single i 1 + ε • onesVec m) :
      EuclideanSpace ℝ (Fin m)) k = α k + ε * ∑ i : Fin m, α i := by
  rw [euclid_sum_apply]
  simp only [euclid_smul_apply, euclid_add_apply, euclid_single_apply, onesVec_apply, mul_add,
    Finset.sum_add_distrib]
  have hdelta : (∑ i : Fin m, α i * if k = i then (1 : ℝ) else 0) = α k := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hik; simp [Ne.symm hik]
    · intro hk; exact False.elim (hk (Finset.mem_univ k))
  rw [hdelta]; congr 1
  calc ∑ i : Fin m, α i * (ε * 1) = ∑ i : Fin m, ε * α i :=
        Finset.sum_congr rfl fun i _ ↦ by ring
    _ = ε * ∑ i : Fin m, α i := by rw [← Finset.mul_sum]

/-- For `0 ≤ ε`, `henigCone m ε` equals the conic hull of `{e_i + ε e : i : Fin m}`
(paper line 395). -/
theorem mem_henigCone_iff_exists_nonneg_sum {m : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (z : EuclideanSpace ℝ (Fin m)) :
    z ∈ henigCone m ε ↔
      ∃ α : Fin m → ℝ, (∀ i, 0 ≤ α i) ∧
        z = ∑ i : Fin m, α i • (EuclideanSpace.single i 1 + ε • onesVec m) := by
  have hden : 0 < 1 + (m : ℝ) * ε := one_add_nat_mul_pos hε
  have hden_ne : 1 + (m : ℝ) * ε ≠ 0 := hden.ne'
  rw [mem_henigCone_iff]
  constructor
  · intro hz
    let c : ℝ := (ε / (1 + (m : ℝ) * ε)) * ∑ j, z j
    refine ⟨fun i ↦ z i - c, fun i ↦ sub_nonneg.mpr (hz i), ?_⟩
    ext k
    change z k =
      (∑ i : Fin m, (z i - c) • (EuclideanSpace.single i 1 + ε • onesVec m) :
        EuclideanSpace ℝ (Fin m)) k
    rw [sum_genVec_apply]
    have hsum_α : ∑ i : Fin m, (z i - c) = (∑ j, z j) / (1 + (m : ℝ) * ε) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      dsimp [c]; field_simp [hden_ne]; ring
    rw [hsum_α]; dsimp [c]; field_simp [hden_ne]; ring
  · rintro ⟨α, hα, rfl⟩ k
    have hsum_z :
        ∑ j : Fin m, (∑ i : Fin m, α i • (EuclideanSpace.single i 1 + ε • onesVec m) :
          EuclideanSpace ℝ (Fin m)) j = (1 + (m : ℝ) * ε) * ∑ i : Fin m, α i := by
      simp_rw [sum_genVec_apply]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      ring
    rw [sum_genVec_apply, hsum_z]
    have hsimp : (ε / (1 + (m : ℝ) * ε)) * ((1 + (m : ℝ) * ε) * ∑ i : Fin m, α i) =
        ε * ∑ i : Fin m, α i := by field_simp [hden_ne]
    rw [hsimp]; linarith [hα k]

/-- Set equality between `henigCone m ε` and its conic hull representation for `0 ≤ ε`. -/
theorem henigCone_eq_hull {m : ℕ} {ε : ℝ} (hε : 0 ≤ ε) :
    (henigCone m ε : Set (EuclideanSpace ℝ (Fin m))) =
      {z | ∃ α : Fin m → ℝ, (∀ i, 0 ≤ α i) ∧
        z = ∑ i : Fin m, α i • (EuclideanSpace.single i 1 + ε • onesVec m)} := by
  ext z; exact mem_henigCone_iff_exists_nonneg_sum hε z

/-- The positive polar cone `K_ε^*` of `henigCone m ε` (paper line 397). -/
def henigPolarCone (m : ℕ) (ε : ℝ) : PointedCone ℝ (EuclideanSpace ℝ (Fin m)) where
  carrier := {v | ∀ y ∈ henigCone m ε, 0 ≤ inner ℝ v y}
  zero_mem' y _ := by simp
  add_mem' {v₁ v₂} hv₁ hv₂ y hy := by
    change 0 ≤ inner ℝ (v₁ + v₂) y; rw [inner_add_left]; exact add_nonneg (hv₁ y hy) (hv₂ y hy)
  smul_mem' c {v} hv y hy := by
    change 0 ≤ inner ℝ ((c : ℝ) • v) y; rw [real_inner_smul_left]; exact mul_nonneg c.2 (hv y hy)

/-- Defining set-comprehension formula for `henigPolarCone`. -/
theorem henigPolarCone_def (m : ℕ) (ε : ℝ) :
    (henigPolarCone m ε : Set (EuclideanSpace ℝ (Fin m))) =
      {v | ∀ y ∈ henigCone m ε, 0 ≤ inner ℝ v y} := by unfold henigPolarCone; rfl

/-- Membership characterization for `henigPolarCone`. -/
@[simp]
theorem mem_henigPolarCone_iff {m : ℕ} {ε : ℝ} {v : EuclideanSpace ℝ (Fin m)} :
    v ∈ henigPolarCone m ε ↔ ∀ y ∈ henigCone m ε, 0 ≤ inner ℝ v y := by
  unfold henigPolarCone; exact Iff.rfl

private lemma inner_genVec {m : ℕ} (ε : ℝ) (v : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    inner ℝ v (EuclideanSpace.single i 1 + ε • onesVec m) = v i + ε * ∑ j, v j := by
  rw [inner_add_right, real_inner_smul_right, EuclideanSpace.inner_single_right]
  simp only [RCLike.conj_to_real, one_mul, PiLp.inner_apply, onesVec_apply, RCLike.inner_apply]

/-- Coordinatewise characterization of `henigPolarCone m ε` for `0 ≤ ε`. -/
theorem mem_henigPolarCone_iff_forall_coord {m : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (v : EuclideanSpace ℝ (Fin m)) :
    v ∈ henigPolarCone m ε ↔ ∀ i, 0 ≤ v i + ε * ∑ j, v j := by
  rw [mem_henigPolarCone_iff]
  constructor
  · intro hv i
    have hgen : EuclideanSpace.single i 1 + ε • onesVec m ∈ henigCone m ε := by
      rw [mem_henigCone_iff_exists_nonneg_sum hε]
      refine ⟨fun k ↦ if k = i then 1 else 0, fun k ↦ by dsimp only; split_ifs <;> norm_num, ?_⟩
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [hki]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    have hinner := hv _ hgen; rwa [inner_genVec] at hinner
  · intro hcoord y hy
    rw [mem_henigCone_iff_exists_nonneg_sum hε] at hy
    rcases hy with ⟨α, hα, rfl⟩
    rw [inner_sum]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    rw [real_inner_smul_right, inner_genVec]; exact mul_nonneg (hα i) (hcoord i)

private lemma mem_interior_orthant_of_forall_pos {m : ℕ} {z : EuclideanSpace ℝ (Fin m)}
    (hz : ∀ i, 0 < z i) :
    z ∈ interior (orthantPointedCone m : Set (EuclideanSpace ℝ (Fin m))) := by
  let U : Set (EuclideanSpace ℝ (Fin m)) := ⋂ i : Fin m, {w | 0 < w i}
  have hU_open : IsOpen U := isOpen_iInter_of_finite fun i ↦
    isOpen_lt continuous_const (EuclideanSpace.proj i).continuous
  have hU_sub : U ⊆ (orthantPointedCone m : Set (EuclideanSpace ℝ (Fin m))) := by
    intro w hw; rw [SetLike.mem_coe, mem_orthantPointedCone_iff]; intro i
    rw [mem_iInter] at hw; exact le_of_lt (hw i)
  exact interior_maximal hU_sub hU_open (mem_iInter.mpr hz)

/-- First cone inclusion (paper line 399): `K_ε \ {0} ⊆ interior (ℝ^m_+)` for `2 ≤ m`
and `0 < ε`. -/
theorem henigCone_sub_zero_subset_interior_orthant {m : ℕ} (_hm : 2 ≤ m) {ε : ℝ} (hε : 0 < ε) :
    (henigCone m ε : Set (EuclideanSpace ℝ (Fin m))) \ {0} ⊆
      interior (orthantPointedCone m : Set (EuclideanSpace ℝ (Fin m))) := by
  rintro z ⟨hzK, hz0⟩
  have hz_coord := mem_henigCone_iff.mp hzK
  have hden : 0 < 1 + (m : ℝ) * ε := one_add_nat_mul_pos hε.le
  have hden_ne : 1 + (m : ℝ) * ε ≠ 0 := hden.ne'
  have hsum_nonneg : 0 ≤ ∑ j, z j := by
    have hsum_le : ∑ i : Fin m, (ε / (1 + (m : ℝ) * ε)) * ∑ j, z j ≤ ∑ i, z i :=
      Finset.sum_le_sum fun i _ ↦ hz_coord i
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_le
    have hdiff : 0 ≤ (1 / (1 + (m : ℝ) * ε)) * ∑ j, z j := by
      have hid : (1 / (1 + (m : ℝ) * ε)) * ∑ j, z j =
          ∑ j, z j - (m : ℝ) * ((ε / (1 + (m : ℝ) * ε)) * ∑ j, z j) := by
        field_simp [hden_ne]; ring
      linarith
    exact nonneg_of_mul_nonneg_right hdiff (one_div_pos.mpr hden)
  have hnonneg_coord : ∀ i, 0 ≤ z i := fun i ↦
    le_trans (mul_nonneg (div_nonneg hε.le hden.le) hsum_nonneg) (hz_coord i)
  have hsum_pos : 0 < ∑ j, z j := by
    refine lt_of_le_of_ne hsum_nonneg fun heq ↦ hz0 ?_
    have hall0 : ∀ i ∈ (Finset.univ : Finset (Fin m)), z i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hnonneg_coord i).mp heq.symm
    ext i; exact hall0 i (Finset.mem_univ i)
  exact mem_interior_orthant_of_forall_pos fun i ↦
    lt_of_lt_of_le (mul_pos (div_pos hε hden) hsum_pos) (hz_coord i)

private lemma orthant_sub_zero_subset_interior_henigPolarCone_any {m : ℕ} {ε : ℝ} (hε : 0 < ε) :
    (orthantPointedCone m : Set (EuclideanSpace ℝ (Fin m))) \ {0} ⊆
      interior (henigPolarCone m ε : Set (EuclideanSpace ℝ (Fin m))) := by
  rintro v ⟨hvK, hv0⟩
  let U : Set (EuclideanSpace ℝ (Fin m)) := ⋂ i : Fin m, {w | 0 < w i + ε * ∑ j, w j}
  have hU_open : IsOpen U := by
    refine isOpen_iInter_of_finite fun i ↦ ?_
    have hsum_cont : Continuous fun w : EuclideanSpace ℝ (Fin m) ↦ ∑ j : Fin m, w j := by
      induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]; exact (EuclideanSpace.proj a).continuous.add ih
    exact isOpen_lt continuous_const
      ((EuclideanSpace.proj i).continuous.add (continuous_const.mul hsum_cont))
  have hU_sub : U ⊆ (henigPolarCone m ε : Set (EuclideanSpace ℝ (Fin m))) := by
    intro w hw; rw [SetLike.mem_coe, mem_henigPolarCone_iff_forall_coord hε.le]; intro i
    rw [mem_iInter] at hw; exact le_of_lt (hw i)
  have hv_nonneg : ∀ i, 0 ≤ v i := mem_orthantPointedCone_iff.mp hvK
  obtain ⟨k, hvk⟩ : ∃ k : Fin m, 0 < v k := by
    by_contra hall; push Not at hall; apply hv0; ext i
    exact le_antisymm (hall i) (hv_nonneg i)
  have hsum_pos : 0 < ∑ j : Fin m, v j :=
    lt_of_lt_of_le hvk (Finset.single_le_sum (fun j _ ↦ hv_nonneg j) (Finset.mem_univ k))
  refine interior_maximal hU_sub hU_open (mem_iInter.mpr fun i ↦ ?_)
  have hterm : 0 < ε * ∑ j : Fin m, v j := mul_pos hε hsum_pos
  have hvi : 0 ≤ v i := hv_nonneg i
  change 0 < v.ofLp i + ε * ∑ j, v.ofLp j; linarith

/-- Second cone inclusion (paper line 399): `ℝ^m_+ \ {0} ⊆ interior (K_ε^*)` for `2 ≤ m`
and `0 < ε`. -/
theorem orthant_sub_zero_subset_interior_henigPolarCone {m : ℕ} (_hm : 2 ≤ m) {ε : ℝ} (hε : 0 < ε) :
    (orthantPointedCone m : Set (EuclideanSpace ℝ (Fin m))) \ {0} ⊆
      interior (henigPolarCone m ε : Set (EuclideanSpace ℝ (Fin m))) :=
  orthant_sub_zero_subset_interior_henigPolarCone_any hε

/-- Characterization of the strict dual cone `(ℝ^m_+)^∘` in terms of standard basis vectors. -/
theorem mem_strictDualCone_orthant_iff {m : ℕ}
    (zStar : StrongDual ℝ (EuclideanSpace ℝ (Fin m))) :
    zStar ∈ strictDualCone (orthantPointedCone m) ↔
      ∀ i : Fin m, 0 < zStar (EuclideanSpace.single i 1) := by
  rw [mem_strictDualCone_iff]
  constructor
  · intro hzStar i
    refine hzStar (EuclideanSpace.single i 1) ?_ (fun h0 ↦ ?_)
    · rw [mem_orthantPointedCone_iff]; intro j; rw [euclid_single_apply]; split_ifs <;> norm_num
    · have h1 : EuclideanSpace.single i (1 : ℝ) i = (0 : EuclideanSpace ℝ (Fin m)) i :=
        congrFun (congrArg WithLp.ofLp h0) i
      rw [euclid_single_apply, ite_eq_left rfl] at h1; exact one_ne_zero h1
  · intro hpos z hz hz0
    have hz_decomp : z = ∑ i : Fin m, z i • EuclideanSpace.single i 1 := by
      ext j; rw [euclid_sum_apply]; simp_rw [euclid_smul_apply, euclid_single_apply]; simp
    rw [hz_decomp, map_sum]; simp only [map_smul, smul_eq_mul]
    have hz_nonneg : ∀ i, 0 ≤ z i := mem_orthantPointedCone_iff.mp hz
    obtain ⟨k, hzk⟩ : ∃ k : Fin m, 0 < z k := by
      by_contra hall; push Not at hall; apply hz0; ext i
      exact le_antisymm (hall i) (hz_nonneg i)
    exact lt_of_lt_of_le (mul_pos hzk (hpos k))
      (Finset.single_le_sum (fun i _ ↦ mul_nonneg (hz_nonneg i) (le_of_lt (hpos i)))
        (Finset.mem_univ k))

/-! ### Fractional problem `(P)` and parametric problem `(P_{xBar})` -/

variable {X : Type u} {Y : Type v}

/-- The feasible set `C ∩ h⁻¹(-Y_+)` of the constrained fractional problem `(P)`. -/
def fracFeasibleSet [AddCommGroup Y] [Module ℝ Y]
    (C : Set X) (KY : PointedCone ℝ Y) (h : X → WithTop Y) : Set X :=
  C ∩ {x | ∃ y : Y, h x = (y : WithTop Y) ∧ -y ∈ KY}

/-- Defining set-comprehension formula for `fracFeasibleSet`. -/
theorem fracFeasibleSet_def [AddCommGroup Y] [Module ℝ Y]
    (C : Set X) (KY : PointedCone ℝ Y) (h : X → WithTop Y) :
    fracFeasibleSet C KY h = C ∩ {x | ∃ y : Y, h x = (y : WithTop Y) ∧ -y ∈ KY} := by
  unfold fracFeasibleSet; rfl

/-- Membership characterization for `fracFeasibleSet`. -/
@[simp]
theorem mem_fracFeasibleSet_iff [AddCommGroup Y] [Module ℝ Y]
    {C : Set X} {KY : PointedCone ℝ Y} {h : X → WithTop Y} {x : X} :
    x ∈ fracFeasibleSet C KY h ↔ x ∈ C ∧ ∃ y : Y, h x = (y : WithTop Y) ∧ -y ∈ KY := by
  unfold fracFeasibleSet; exact Iff.rfl

/-- Every point of `fracFeasibleSet C KY h` belongs to `C ∩ vecDom h`. -/
theorem fracFeasibleSet_subset_inter_vecDom [AddCommGroup Y] [Module ℝ Y]
    (C : Set X) (KY : PointedCone ℝ Y) (h : X → WithTop Y) :
    fracFeasibleSet C KY h ⊆ C ∩ vecDom h := fun _ ⟨hxC, _, hxy, _⟩ ↦ ⟨hxC, by simp [hxy]⟩

/-- The vector of ratios `(f₁(x)/g₁(x), ..., f_m(x)/g_m(x))` in `EuclideanSpace ℝ (Fin m)`. -/
def fracRatio {m : ℕ} (f g : Fin m → X → ℝ) (x : X) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i ↦ f i x / g i x)

/-- Coordinate evaluation of `fracRatio`. -/
@[simp]
theorem fracRatio_apply {m : ℕ} (f g : Fin m → X → ℝ) (x : X) (i : Fin m) :
    fracRatio f g x i = f i x / g i x := by unfold fracRatio; rfl

/-- The extended-codomain objective `x ↦ (f₁(x)/g₁(x), ..., f_m(x)/g_m(x))` of `(P)`. -/
def fracObj {m : ℕ} (f g : Fin m → X → ℝ) (x : X) : WithTop (EuclideanSpace ℝ (Fin m)) :=
  (fracRatio f g x : WithTop _)

/-- Unfolding lemma for `fracObj`. -/
theorem fracObj_def {m : ℕ} (f g : Fin m → X → ℝ) (x : X) :
    fracObj f g x = (fracRatio f g x : WithTop _) := by unfold fracObj; rfl

/-- Simp lemma for `fracObj`. -/
@[simp]
theorem fracObj_apply {m : ℕ} (f g : Fin m → X → ℝ) (x : X) :
    fracObj f g x = (fracRatio f g x : WithTop _) := by unfold fracObj; rfl

/-- The parametric objective `x ↦ (f₁(x) - ν₁ g₁(x), ..., f_m(x) - ν_m g_m(x))` of `(P_{xBar})`
with `ν_i = f_i(xBar) / g_i(xBar)` (paper lines 406–408). -/
def paramObj {m : ℕ} (f g : Fin m → X → ℝ) (xBar x : X) : WithTop (EuclideanSpace ℝ (Fin m)) :=
  (WithLp.toLp 2 (fun i ↦ f i x - (f i xBar / g i xBar) * g i x) : WithTop _)

/-- Unfolding lemma for `paramObj`. -/
theorem paramObj_def {m : ℕ} (f g : Fin m → X → ℝ) (xBar x : X) :
    paramObj f g xBar x =
      (WithLp.toLp 2 (fun i ↦ f i x - (f i xBar / g i xBar) * g i x) : WithTop _) := by
  unfold paramObj; rfl

/-- Simp lemma for `paramObj`. -/
@[simp]
theorem paramObj_apply {m : ℕ} (f g : Fin m → X → ℝ) (xBar x : X) :
    paramObj f g xBar x =
      (WithLp.toLp 2 (fun i ↦ f i x - (f i xBar / g i xBar) * g i x) : WithTop _) := by
  unfold paramObj; rfl

/-! ### Proposition 1 (`\label{l60}`) and counterexample to unpunctured `-K_ε^*` -/

private lemma henigPolarCone_ne_univ {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε : 0 < ε) :
    (henigPolarCone m ε : Set (EuclideanSpace ℝ (Fin m))) ≠ Set.univ := by
  intro huniv
  have hmem : -onesVec m ∈ henigPolarCone m ε := by rw [← SetLike.mem_coe, huniv]; exact mem_univ _
  let i₀ : Fin m := ⟨0, hm⟩
  have hgen : EuclideanSpace.single i₀ 1 + ε • onesVec m ∈ henigCone m ε := by
    rw [mem_henigCone_iff_exists_nonneg_sum hε.le]
    refine ⟨fun k ↦ if k = i₀ then 1 else 0, fun k ↦ by dsimp only; split_ifs <;> norm_num, ?_⟩
    rw [Finset.sum_eq_single i₀]
    · simp
    · intro k _ hki; simp [hki]
    · intro hi; exact False.elim (hi (Finset.mem_univ i₀))
  have hinner := mem_henigPolarCone_iff.mp hmem _ hgen
  rw [inner_neg_left, inner_genVec] at hinner
  have hsum : ∑ j : Fin m, (onesVec m) j = (m : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hi0 : onesVec m i₀ = 1 := onesVec_apply m i₀
  rw [hi0, hsum] at hinner; nlinarith

private lemma exists_henigPolarCone_subset_of_orthant_sub_interior {m : ℕ}
    {KHat : PointedCone ℝ (EuclideanSpace ℝ (Fin m))}
    (hInt : ∀ z ∈ orthantPointedCone m, z ≠ 0 → z ∈ interior (KHat : Set _)) :
    ∃ ε > 0, (henigPolarCone m ε : Set (EuclideanSpace ℝ (Fin m))) ⊆ (KHat : Set _) := by
  by_contra hno; push Not at hno
  have hex : ∀ n : ℕ, ∃ v : EuclideanSpace ℝ (Fin m),
      v ∈ henigPolarCone m (1 / ((n : ℝ) + 1)) ∧ v ∉ KHat := fun n ↦
    not_subset.mp (hno (1 / ((n : ℝ) + 1)) (by positivity))
  choose v hvP hvK using hex
  have hv_ne : ∀ n : ℕ, v n ≠ 0 := fun n h0 ↦ hvK n (h0 ▸ KHat.zero_mem)
  let u : ℕ → EuclideanSpace ℝ (Fin m) := fun n ↦ ‖v n‖⁻¹ • v n
  have hu_sphere : ∀ n : ℕ, u n ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 := fun n ↦ by
    rw [mem_sphere_zero_iff_norm]; dsimp [u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr (hv_ne n))),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hv_ne n))]
  have hu_polar : ∀ n : ℕ, u n ∈ henigPolarCone m (1 / ((n : ℝ) + 1)) := fun n ↦
    (henigPolarCone m (1 / ((n : ℝ) + 1))).smul_mem
      (inv_nonneg.mpr (norm_nonneg (v n))) (hvP n)
  have hu_not_KHat : ∀ n : ℕ, u n ∉ KHat := fun n hu_mem ↦ by
    apply hvK n
    have hback : ‖v n‖ • u n = v n := by
      dsimp [u]; rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hv_ne n)), one_smul]
    rw [← hback]; exact KHat.smul_mem (norm_nonneg (v n)) hu_mem
  obtain ⟨uLim, huLim_sphere, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin m)) 1).tendsto_subseq hu_sphere
  have huLim_ne : uLim ≠ 0 := by
    rw [mem_sphere_zero_iff_norm] at huLim_sphere
    intro h0; rw [h0, norm_zero] at huLim_sphere; norm_num at huLim_sphere
  have huLim_orth : uLim ∈ orthantPointedCone m := by
    rw [mem_orthantPointedCone_iff]; intro i
    have hcoord_lim : Tendsto (fun n ↦ u (φ n) i) atTop (𝓝 (uLim i)) :=
      (EuclideanSpace.proj i).continuous.tendsto uLim |>.comp hφ_lim
    have hsum_lim : Tendsto (fun n ↦ ∑ j : Fin m, u (φ n) j) atTop (𝓝 (∑ j : Fin m, uLim j)) := by
      induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact ((EuclideanSpace.proj a).continuous.tendsto uLim |>.comp hφ_lim).add ih
    have heps_lim : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right atTop 1
          (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop))
    have hcomb_lim :
        Tendsto (fun n ↦ u (φ n) i + (1 / ((φ n : ℝ) + 1)) * ∑ j, u (φ n) j)
          atTop (𝓝 (uLim i)) := by simpa using hcoord_lim.add (heps_lim.mul hsum_lim)
    refine ge_of_tendsto' hcomb_lim fun n ↦ ?_
    exact (mem_henigPolarCone_iff_forall_coord (by positivity) (u (φ n))).mp (hu_polar (φ n)) i
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hφ_lim (isOpen_interior.mem_nhds (hInt uLim huLim_orth huLim_ne)))
  exact hu_not_KHat (φ N) (interior_subset (hN N le_rfl))

private lemma isHenigProperlyEfficient_coe_iff_forall_henigPolarCone {X : Type u}
    {m : ℕ} (hm : 1 ≤ m) (F : X → EuclideanSpace ℝ (Fin m)) (S : Set X) (xBar : X) :
    IsHenigProperlyEfficient (orthantPointedCone m) (fun x ↦ (F x : WithTop _)) S xBar ↔
      xBar ∈ S ∧ ∃ ε > 0, ∀ x ∈ S,
        ¬ (F x - F xBar ∈ -(henigPolarCone m ε : Set _) ∧ F x - F xBar ≠ 0) := by
  rw [isHenigProperlyEfficient_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨KHat, _, hInt, hMin⟩
    obtain ⟨ε, hε, hsub⟩ := exists_henigPolarCone_subset_of_orthant_sub_interior hInt
    refine ⟨ε, hε, fun x hx ⟨hneg, hne⟩ ↦ hMin x hx ?_⟩
    rw [coe_extConeStrictLt_coe_iff, coneStrictLt_iff]
    have hmem : F xBar - F x ∈ henigPolarCone m ε := by
      have h1 : -(F x - F xBar) ∈ henigPolarCone m ε := hneg; simpa [neg_sub] using h1
    exact ⟨hsub hmem, fun h0 ↦ hne (neg_eq_zero.mp (by simpa [neg_sub] using h0))⟩
  · rintro ⟨ε, hε, hNo⟩
    refine ⟨henigPolarCone m ε, henigPolarCone_ne_univ hm hε,
      fun z hz hz0 ↦ orthant_sub_zero_subset_interior_henigPolarCone_any hε ⟨hz, hz0⟩,
      fun x hx hlt ↦ ?_⟩
    rw [coe_extConeStrictLt_coe_iff, coneStrictLt_iff] at hlt
    refine hNo x hx ⟨?_, fun h0 ↦ hlt.2 (neg_eq_zero.mp (by simpa [neg_sub] using h0))⟩
    change -(F x - F xBar) ∈ henigPolarCone m ε; simpa [neg_sub] using hlt.1

/-- **Proposition 1 (`\label{l60}`, paper lines 402–405, repaired with punctured cone)**:
for `1 ≤ m`, `xBar` is a Henig properly efficient solution of `(P)` if and only if
`xBar ∈ fracFeasibleSet C KY h` and there exists `ε > 0` such that no `x ∈ fracFeasibleSet C KY h`
has `fracRatio f g x - fracRatio f g xBar ∈ -K_ε^* \ {0}`. -/
theorem isHenigProperlyEfficient_fracObj_iff {X : Type u} {Y : Type v}
    [AddCommGroup Y] [Module ℝ Y] {m : ℕ} (hm : 1 ≤ m)
    {C : Set X} {KY : PointedCone ℝ Y} {h : X → WithTop Y}
    (f g : Fin m → X → ℝ) (xBar : X) :
    IsHenigProperlyEfficient (orthantPointedCone m) (fracObj f g) (fracFeasibleSet C KY h) xBar ↔
      xBar ∈ fracFeasibleSet C KY h ∧ ∃ ε > 0, ∀ x ∈ fracFeasibleSet C KY h,
        ¬ (fracRatio f g x - fracRatio f g xBar ∈ -(henigPolarCone m ε : Set _) ∧
           fracRatio f g x - fracRatio f g xBar ≠ 0) :=
  isHenigProperlyEfficient_coe_iff_forall_henigPolarCone hm (fracRatio f g)
    (fracFeasibleSet C KY h) xBar

/-- **Erratum disproof for Proposition 1 (`\label{l60}`, line 404)**: without puncturing `-K_ε^*`
by `{0}`, the witness `x = xBar` satisfies `fracRatio f g xBar - fracRatio f g xBar = 0 ∈ -K_ε^*`
for every feasible point `xBar` and every `ε : ℝ`. -/
theorem not_unpunctured_l60_of_mem {X : Type u} {Y : Type v} [AddCommGroup Y] [Module ℝ Y]
    {m : ℕ} {C : Set X} {KY : PointedCone ℝ Y} {h : X → WithTop Y}
    (f g : Fin m → X → ℝ) {xBar : X} (hxBar : xBar ∈ fracFeasibleSet C KY h) (ε : ℝ) :
    ∃ x ∈ fracFeasibleSet C KY h,
      fracRatio f g x - fracRatio f g xBar ∈ -(henigPolarCone m ε : Set _) :=
  ⟨xBar, hxBar, by simp⟩

/-! ### Lemma 2 (`\label{l61}`) and infinite-dimensional counterexample -/

private lemma rescale_neg_henigPolarCone {m : ℕ} (hm : 1 ≤ m) {M : ℝ} (hM : 0 < M)
    {w r : Fin m → ℝ} (hw_pos : ∀ i, 0 < w i) (hw_ratio : ∀ i j, w i ≤ M * w j)
    {ε₁ : ℝ} (hε₁_pos : 0 < ε₁) (hε₁_small : (m : ℝ) * ε₁ * M ^ 2 ≤ 1 / 2)
    (hwr : ∀ i, w i * r i + ε₁ * ∑ j, w j * r j ≤ 0) :
    ∀ i, r i + (2 * M * ε₁) * ∑ j, r j ≤ 0 := by
  set Sw : ℝ := -∑ j : Fin m, w j * r j
  have hSw_nonneg : 0 ≤ Sw := by
    have hsum_le : ∑ i : Fin m, (w i * r i + ε₁ * ∑ j, w j * r j) ≤ 0 :=
      Finset.sum_nonpos fun i _ ↦ hwr i
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hsum_le
    have hprod : (1 + (m : ℝ) * ε₁) * (-Sw) ≤ 0 := by dsimp [Sw]; linarith
    have hneg_le : -Sw ≤ 0 := nonpos_of_mul_nonpos_right hprod (by nlinarith); linarith
  have hr_ub : ∀ k : Fin m, r k ≤ ε₁ * Sw / w k := fun k ↦
    (le_div_iff₀' (hw_pos k)).mpr (by dsimp [Sw]; linarith [hwr k])
  intro i
  have hwi_pos : 0 < w i := hw_pos i; have hMwi_pos : 0 < M * w i := mul_pos hM hwi_pos
  have hr_ub_i : ∀ k : Fin m, r k ≤ ε₁ * M * Sw / w i := fun k ↦ by
    refine (hr_ub k).trans ?_; rw [div_le_div_iff₀ (hw_pos k) hwi_pos]
    calc ε₁ * Sw * w i ≤ ε₁ * Sw * (M * w k) :=
          mul_le_mul_of_nonneg_left (hw_ratio i k) (mul_nonneg hε₁_pos.le hSw_nonneg)
      _ = ε₁ * M * Sw * w k := by ring
  let p : Fin m → ℝ := fun k ↦ max (r k) 0
  let q : Fin m → ℝ := fun k ↦ max (-r k) 0
  have hp_nonneg : ∀ k, 0 ≤ p k := fun k ↦ le_max_right _ _
  have hq_nonneg : ∀ k, 0 ≤ q k := fun k ↦ le_max_right _ _
  have hr_decomp : ∀ k, r k = p k - q k := fun k ↦ by
    dsimp [p, q]; rcases le_total 0 (r k) with hk | hk
    · rw [max_eq_left hk, max_eq_right (neg_nonpos.mpr hk), sub_zero]
    · rw [max_eq_right hk, max_eq_left (neg_nonneg.mpr hk), zero_sub, neg_neg]
  have hp_le : ∀ k : Fin m, p k ≤ ε₁ * M * Sw / w i := fun k ↦
    max_le (hr_ub_i k) (div_nonneg (by positivity) hwi_pos.le)
  have hSw_le_q : Sw ≤ (M * w i) * ∑ k : Fin m, q k := by
    have hSw_eq : Sw = ∑ k : Fin m, w k * q k - ∑ k : Fin m, w k * p k := by
      rw [← Finset.sum_sub_distrib]
      calc Sw = -∑ k : Fin m, w k * (p k - q k) := by dsimp [Sw]; simp_rw [hr_decomp]
        _ = ∑ k : Fin m, (w k * q k - w k * p k) := by
              rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hp_sum_nonneg : 0 ≤ ∑ k : Fin m, w k * p k :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (hw_pos k).le (hp_nonneg k)
    calc Sw ≤ ∑ k : Fin m, w k * q k := by linarith
      _ ≤ ∑ k : Fin m, (M * w i) * q k :=
            Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hw_ratio k i) (hq_nonneg k)
      _ = (M * w i) * ∑ k : Fin m, q k := by rw [← Finset.mul_sum]
  have hsum_q_lb : Sw / (M * w i) ≤ ∑ k : Fin m, q k := (div_le_iff₀' hMwi_pos).mpr hSw_le_q
  have hsum_p_ub : ∑ k : Fin m, p k ≤ (1 / 2) * ∑ k : Fin m, q k := by
    have h1 : ∑ k : Fin m, p k ≤ (m : ℝ) * (ε₁ * M * Sw / w i) := by
      calc ∑ k : Fin m, p k
          ≤ ∑ _ : Fin m, (ε₁ * M * Sw / w i) := Finset.sum_le_sum fun k _ ↦ hp_le k
        _ = (m : ℝ) * (ε₁ * M * Sw / w i) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h2 : (m : ℝ) * (ε₁ * M * Sw / w i) =
        ((m : ℝ) * ε₁ * M ^ 2) * (Sw / (M * w i)) := by field_simp [hM.ne', hwi_pos.ne']
    have h3 : ((m : ℝ) * ε₁ * M ^ 2) * (Sw / (M * w i)) ≤ (1 / 2) * (Sw / (M * w i)) :=
      mul_le_mul_of_nonneg_right hε₁_small (div_nonneg hSw_nonneg hMwi_pos.le)
    linarith
  have hsum_r_ub : ∑ k : Fin m, r k ≤ -(Sw / (2 * M * w i)) := by
    have hsum_pq : ∑ k : Fin m, r k = ∑ k : Fin m, p k - ∑ k : Fin m, q k := by
      simp_rw [hr_decomp]; rw [Finset.sum_sub_distrib]
    have hhalf : -(Sw / (2 * M * w i)) = -((1 / 2) * (Sw / (M * w i))) := by ring
    linarith
  have hprod_ub : (2 * M * ε₁) * ∑ k : Fin m, r k ≤ -(ε₁ * Sw / w i) := by
    have hmul := mul_le_mul_of_nonneg_left hsum_r_ub (by positivity : 0 ≤ 2 * M * ε₁)
    have hsimp : (2 * M * ε₁) * -(Sw / (2 * M * w i)) = -(ε₁ * Sw / w i) := by
      field_simp [hM.ne', hwi_pos.ne']
    linarith
  linarith [hr_ub i]

private lemma exists_eps_neg_henigPolarCone_of_mul {m : ℕ} (hm : 1 ≤ m) {M ε : ℝ}
    (hM : 0 < M) (hε : 0 < ε) :
    ∃ ε₁ > 0, ∀ (w u v : Fin m → ℝ),
      (∀ i, 0 < w i) → (∀ i j, w i ≤ M * w j) → (∀ i, u i = w i * v i) →
      WithLp.toLp 2 u ∈ -(henigPolarCone m ε₁ : Set _) →
      WithLp.toLp 2 v ∈ -(henigPolarCone m ε : Set _) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hm)
  let ε₁ : ℝ := min (ε / (2 * M)) (1 / (2 * (m : ℝ) * M ^ 2))
  have hε₁_pos : 0 < ε₁ := lt_min (by positivity) (by positivity)
  have hε₁_small : (m : ℝ) * ε₁ * M ^ 2 ≤ 1 / 2 := by
    calc (m : ℝ) * ε₁ * M ^ 2 ≤ (m : ℝ) * (1 / (2 * (m : ℝ) * M ^ 2)) * M ^ 2 := by
          gcongr; exact min_le_right _ _
      _ = 1 / 2 := by field_simp [hm_pos.ne', hM.ne']
  have h2M_le : 2 * M * ε₁ ≤ ε := by
    calc 2 * M * ε₁ ≤ 2 * M * (ε / (2 * M)) := by gcongr; exact min_le_left _ _
      _ = ε := by field_simp [hM.ne']
  refine ⟨ε₁, hε₁_pos, fun w u v hw_pos hw_ratio huv hu_cone ↦ ?_⟩
  rw [Set.mem_neg, SetLike.mem_coe, mem_henigPolarCone_iff_forall_coord hε.le]
  rw [Set.mem_neg, SetLike.mem_coe, mem_henigPolarCone_iff_forall_coord hε₁_pos.le] at hu_cone
  have hscaled := rescale_neg_henigPolarCone (r := v) hm hM hw_pos hw_ratio hε₁_pos hε₁_small
    fun i ↦ by
      have hi := hu_cone i; change 0 ≤ -u i + ε₁ * ∑ j, -u j at hi
      rw [Finset.sum_neg_distrib] at hi; simp only [huv] at hi; linarith
  intro i; change 0 ≤ -v i + ε * ∑ j, -v j; rw [Finset.sum_neg_distrib]
  have hsum_le : ∑ j : Fin m, v j ≤ 0 := by
    have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hscaled k
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.sum_const_zero] at hsum
    have hmul : (1 + (m : ℝ) * (2 * M * ε₁)) * ∑ j : Fin m, v j =
        (∑ j : Fin m, v j) + (m : ℝ) * ((2 * M * ε₁) * ∑ j : Fin m, v j) := by ring
    have hprod : (1 + (m : ℝ) * (2 * M * ε₁)) * ∑ j : Fin m, v j ≤ 0 := by linarith
    exact nonpos_of_mul_nonpos_right hprod (by positivity)
  nlinarith [hscaled i]

private def paramVec {X : Type u} {m : ℕ} (f g : Fin m → X → ℝ) (xBar x : X) :
    EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i ↦ f i x - (f i xBar / g i xBar) * g i x)

/-- **Lemma 2 (`\label{l61}`, paper lines 409–441, repaired under uniform denominator-ratio
bound)**: under `1 ≤ m`, `g_i(x) > 0` on `fracFeasibleSet C KY h`, and a uniform denominator-ratio
bound `∃ M > 0, ∀ x ∈ fracFeasibleSet C KY h, ∀ i j, g i x ≤ M * g j x`, `xBar` is Henig
properly efficient for `(P)` if and only if `xBar` is Henig properly efficient for `(P_{xBar})`. -/
theorem isHenigProperlyEfficient_fracObj_iff_paramObj_of_bddRatio
    {X : Type u} {Y : Type v} [AddCommGroup Y] [Module ℝ Y]
    {m : ℕ} (hm : 1 ≤ m) {C : Set X} {KY : PointedCone ℝ Y} {h : X → WithTop Y}
    {f g : Fin m → X → ℝ} (hg_pos : ∀ x ∈ fracFeasibleSet C KY h, ∀ i, 0 < g i x)
    (hg_ratio : ∃ M > 0, ∀ x ∈ fracFeasibleSet C KY h, ∀ i j : Fin m, g i x ≤ M * g j x)
    (xBar : X) :
    IsHenigProperlyEfficient (orthantPointedCone m) (fracObj f g) (fracFeasibleSet C KY h) xBar ↔
      IsHenigProperlyEfficient (orthantPointedCone m) (paramObj f g xBar)
        (fracFeasibleSet C KY h) xBar := by
  have hparam_eq : paramObj f g xBar = fun x ↦ (paramVec f g xBar x : WithTop _) := by ext x; rfl
  rw [isHenigProperlyEfficient_fracObj_iff hm f g xBar, hparam_eq,
    isHenigProperlyEfficient_coe_iff_forall_henigPolarCone hm (paramVec f g xBar)
      (fracFeasibleSet C KY h) xBar]
  obtain ⟨M, hM_pos, hM_bound⟩ := hg_ratio
  refine and_congr_right fun hxBar ↦ ?_
  have hrel (x : X) (hx : x ∈ fracFeasibleSet C KY h) (i : Fin m) :
      (paramVec f g xBar x - paramVec f g xBar xBar) i =
        g i x * (fracRatio f g x - fracRatio f g xBar) i := by
    have hg0 : g i xBar ≠ 0 := (hg_pos xBar hxBar i).ne'
    have hgx : g i x ≠ 0 := (hg_pos x hx i).ne'
    change (f i x - (f i xBar / g i xBar) * g i x) -
        (f i xBar - (f i xBar / g i xBar) * g i xBar) =
      g i x * (f i x / g i x - f i xBar / g i xBar)
    field_simp [hg0, hgx]; ring
  have hrel_inv (x : X) (hx : x ∈ fracFeasibleSet C KY h) (i : Fin m) :
      (fracRatio f g x - fracRatio f g xBar) i =
        (g i x)⁻¹ * (paramVec f g xBar x - paramVec f g xBar xBar) i := by
    rw [hrel x hx i, inv_mul_cancel_left₀ (hg_pos x hx i).ne']
  constructor
  · rintro ⟨ε, hε, hNoFrac⟩
    obtain ⟨ε₁, hε₁_pos, hscale⟩ := exists_eps_neg_henigPolarCone_of_mul hm hM_pos hε
    refine ⟨ε₁, hε₁_pos, fun x hx ⟨hu_cone, hu_ne⟩ ↦ hNoFrac x hx ⟨?_, fun hr0 ↦ hu_ne ?_⟩⟩
    · exact hscale (fun i ↦ g i x) (fun i ↦ (paramVec f g xBar x - paramVec f g xBar xBar) i)
        (fun i ↦ (fracRatio f g x - fracRatio f g xBar) i) (hg_pos x hx) (hM_bound x hx)
        (hrel x hx) hu_cone
    · ext i
      have hri : (fracRatio f g x - fracRatio f g xBar) i = 0 :=
        congrFun (congrArg WithLp.ofLp hr0) i
      rw [hrel x hx i, hri, mul_zero]; rfl
  · rintro ⟨ε, hε, hNoParam⟩
    obtain ⟨ε₁, hε₁_pos, hscale⟩ := exists_eps_neg_henigPolarCone_of_mul hm hM_pos hε
    refine ⟨ε₁, hε₁_pos, fun x hx ⟨hr_cone, hr_ne⟩ ↦ hNoParam x hx ⟨?_, fun hu0 ↦ hr_ne ?_⟩⟩
    · refine hscale (fun i ↦ (g i x)⁻¹) (fun i ↦ (fracRatio f g x - fracRatio f g xBar) i)
        (fun i ↦ (paramVec f g xBar x - paramVec f g xBar xBar) i)
        (fun i ↦ inv_pos.mpr (hg_pos x hx i)) (fun i j ↦ ?_) (hrel_inv x hx) hr_cone
      rw [inv_le_comm₀ (hg_pos x hx i) (mul_pos hM_pos (inv_pos.mpr (hg_pos x hx j)))]
      have h1 : g j x ≤ M * g i x := hM_bound x hx j i
      calc (M * (g j x)⁻¹)⁻¹ = g j x / M := by field_simp [hM_pos.ne', (hg_pos x hx j).ne']
        _ ≤ g i x := (div_le_iff₀' hM_pos).mpr h1
    · ext i
      have hui : (paramVec f g xBar x - paramVec f g xBar xBar) i = 0 :=
        congrFun (congrArg WithLp.ofLp hu0) i
      rw [hrel_inv x hx i, hui, mul_zero]; rfl

/-- Corollary of Lemma 2: when `0 < c ≤ g_i(x) ≤ C_hi` uniformly on `fracFeasibleSet C KY h`,
Henig proper efficiency for `(P)` and `(P_{xBar})` are equivalent. -/
theorem isHenigProperlyEfficient_fracObj_iff_paramObj_of_pos_bounds
    {X : Type u} {Y : Type v} [AddCommGroup Y] [Module ℝ Y]
    {m : ℕ} (hm : 1 ≤ m) {C : Set X} {KY : PointedCone ℝ Y} {h : X → WithTop Y}
    {f g : Fin m → X → ℝ} {c C_hi : ℝ} (hc : 0 < c)
    (hg_bounds : ∀ x ∈ fracFeasibleSet C KY h, ∀ i, c ≤ g i x ∧ g i x ≤ C_hi) (xBar : X) :
    IsHenigProperlyEfficient (orthantPointedCone m) (fracObj f g) (fracFeasibleSet C KY h) xBar ↔
      IsHenigProperlyEfficient (orthantPointedCone m) (paramObj f g xBar)
        (fracFeasibleSet C KY h) xBar := by
  by_cases hxBar : xBar ∈ fracFeasibleSet C KY h
  · have hg_pos : ∀ x ∈ fracFeasibleSet C KY h, ∀ i, 0 < g i x := fun x hx i ↦
      lt_of_lt_of_le hc (hg_bounds x hx i).1
    have hChi_pos : 0 < C_hi :=
      lt_of_lt_of_le (hg_pos xBar hxBar ⟨0, hm⟩) (hg_bounds xBar hxBar ⟨0, hm⟩).2
    refine isHenigProperlyEfficient_fracObj_iff_paramObj_of_bddRatio hm hg_pos
      ⟨C_hi / c, div_pos hChi_pos hc, fun x hx i j ↦ ?_⟩ xBar
    calc g i x ≤ C_hi := (hg_bounds x hx i).2
      _ = (C_hi / c) * c := by field_simp [hc.ne']
      _ ≤ (C_hi / c) * g j x :=
            mul_le_mul_of_nonneg_left (hg_bounds x hx j).1 (div_nonneg hChi_pos.le hc.le)
  · simp [isHenigProperlyEfficient_iff, hxBar]

private lemma memℓp_inv_rpow {p : ℝ} (hp : 1 < 2 * p) :
    Memℓp (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ p) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  refine ((summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr hp)).congr fun k ↦ ?_
  rw [ENNReal.toReal_ofNat, Real.norm_eq_abs, abs_of_pos (by positivity)]; push_cast
  have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hpow : ((k : ℝ) + 1) ^ (2 * p) = (((k : ℝ) + 1) ^ p) ^ (2 : ℝ) := by
    rw [← Real.rpow_mul hpos.le]; congr 1; ring
  rw [one_div, hpow, Real.inv_rpow (Real.rpow_nonneg hpos.le _), Real.rpow_two]

private lemma memℓp_inv_cube : Memℓp (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 3) 2 := by
  have heq : (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 3) = (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ (3 : ℝ)) := by
    ext k; norm_cast
  rw [heq]; exact memℓp_inv_rpow (by norm_num)

private lemma memℓp_inv_one : Memℓp (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) 2 := by
  simpa only [Real.rpow_one] using memℓp_inv_rpow (p := (1 : ℝ)) (by norm_num)

/-- **Infinite-dimensional counterexample to unguarded Lemma 2 (`\label{l61}`) on `ℓ²(ℕ, ℝ)`**:
with `m = 2`, `C = {x ∈ ℓ²(ℕ, ℝ) | ∀ k, 0 ≤ x k}`, `f₁(x) = 1`,
`g₁(x) = 1 + ∑' k, x_k / (k + 1)^3`, `f₂(x) = ∑' k, x_k / (k + 1)^3`, and
`g₂(x) = 1 + ∑' k, x_k / (k + 1)`, all convexity/concavity and `f_i ≥ 0, g_i > 0` hypotheses hold,
`0` is Henig properly efficient for `(P₀)`, yet `0` is not Henig properly efficient for `(P)`. -/
theorem exists_counterexample_unbounded_l61 :
    ∃ (C : Set (lp (fun _ : ℕ ↦ ℝ) 2)) (f g : Fin 2 → lp (fun _ : ℕ ↦ ℝ) 2 → ℝ),
      IsClosed C ∧ Convex ℝ C ∧ (0 : lp (fun _ : ℕ ↦ ℝ) 2) ∈ C ∧
      (∀ i, Continuous (f i)) ∧ (∀ i, ConvexOn ℝ Set.univ (f i)) ∧
      (∀ i, Continuous (g i)) ∧ (∀ i, ConcaveOn ℝ Set.univ (g i)) ∧
      (∀ x ∈ C, ∀ i, 0 ≤ f i x) ∧ (∀ x ∈ C, ∀ i, 0 < g i x) ∧
      IsHenigProperlyEfficient (orthantPointedCone 2) (paramObj f g 0) C 0 ∧
      ¬ IsHenigProperlyEfficient (orthantPointedCone 2) (fracObj f g) C 0 := by
  let H := lp (fun _ : ℕ ↦ ℝ) 2
  let w₁ : H := ⟨fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 3, memℓp_inv_cube⟩
  let w₂ : H := ⟨fun k : ℕ ↦ 1 / ((k : ℝ) + 1), memℓp_inv_one⟩
  let ℓ₁ : StrongDual ℝ H := innerSL ℝ w₁
  let ℓ₂ : StrongDual ℝ H := innerSL ℝ w₂
  let C : Set H := {x : H | ∀ k : ℕ, 0 ≤ x k}
  let f : Fin 2 → H → ℝ := ![fun _ ↦ (1 : ℝ), fun x ↦ ℓ₁ x]
  let g : Fin 2 → H → ℝ := ![fun x ↦ 1 + ℓ₁ x, fun x ↦ 1 + ℓ₂ x]
  have hℓ_nonneg : ∀ (w : H), (∀ k, 0 ≤ w k) → ∀ x ∈ C, 0 ≤ inner ℝ w x := fun w hw x hx ↦ by
    rw [lp.inner_eq_tsum]; exact tsum_nonneg fun k ↦ mul_nonneg (hx k) (hw k)
  have hℓ₁_nonneg : ∀ x ∈ C, 0 ≤ ℓ₁ x := fun x hx ↦
    hℓ_nonneg w₁ (fun k ↦ by dsimp [w₁]; positivity) x hx
  have hℓ₂_nonneg : ∀ x ∈ C, 0 ≤ ℓ₂ x := fun x hx ↦
    hℓ_nonneg w₂ (fun k ↦ by dsimp [w₂]; positivity) x hx
  refine ⟨C, f, g, ?_, ?_, fun _ ↦ le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show C = ⋂ k : ℕ, {x : H | 0 ≤ x k} by ext x; simp [C]]
    exact isClosed_iInter fun k ↦
      isClosed_le continuous_const (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 k).continuous
  · exact fun x hx y hy a b ha hb hab k ↦ add_nonneg (mul_nonneg ha (hx k)) (mul_nonneg hb (hy k))
  · intro i; fin_cases i <;> [exact continuous_const; exact ℓ₁.continuous]
  · intro i; fin_cases i <;>
      [exact convexOn_const 1 convex_univ; exact ℓ₁.toLinearMap.convexOn convex_univ]
  · intro i; fin_cases i <;>
      [exact continuous_const.add ℓ₁.continuous; exact continuous_const.add ℓ₂.continuous]
  · intro i; fin_cases i <;>
      [exact (concaveOn_const 1 convex_univ).add (ℓ₁.toLinearMap.concaveOn convex_univ);
       exact (concaveOn_const 1 convex_univ).add (ℓ₂.toLinearMap.concaveOn convex_univ)]
  · intro x hx i; fin_cases i <;> [exact zero_le_one; exact hℓ₁_nonneg x hx]
  · intro x hx i; fin_cases i <;>
      [(dsimp [g]; linarith [hℓ₁_nonneg x hx]); (dsimp [g]; linarith [hℓ₂_nonneg x hx])]
  · have hparam_eq : paramObj f g 0 = fun x ↦ (paramVec f g 0 x : WithTop _) := by ext x; rfl
    rw [hparam_eq, isHenigProperlyEfficient_coe_iff_forall_henigPolarCone (by norm_num)
      (paramVec f g 0) C 0]
    refine ⟨fun _ ↦ le_rfl, 1 / 2, by norm_num, fun x _ ⟨hcone, hne⟩ ↦ hne ?_⟩
    rw [Set.mem_neg, SetLike.mem_coe, mem_henigPolarCone_iff_forall_coord (by norm_num)] at hcone
    have h0_eval : ∀ i : Fin 2, paramVec f g 0 0 i = 0 := fun i ↦ by
      fin_cases i <;> simp [paramVec, f, g, ℓ₁]
    have hx_eval0 : paramVec f g 0 x 0 = -ℓ₁ x := by simp [paramVec, f, g, ℓ₁]
    have hx_eval1 : paramVec f g 0 x 1 = ℓ₁ x := by simp [paramVec, f, g, ℓ₁]
    have hc0 := hcone 0; have hc1 := hcone 1
    simp_rw [euclid_neg_apply, euclid_sub_apply] at hc0 hc1
    rw [Fin.sum_univ_two, h0_eval 0, h0_eval 1, sub_zero, sub_zero, hx_eval0, hx_eval1]
      at hc0 hc1
    have hℓ0 : ℓ₁ x = 0 := by linarith
    ext i; fin_cases i <;> simp [h0_eval, hx_eval0, hx_eval1, hℓ0]
  · have hfrac_eq : fracObj f g = fun x ↦ (fracRatio f g x : WithTop _) := by ext x; rfl
    rw [hfrac_eq, isHenigProperlyEfficient_coe_iff_forall_henigPolarCone (by norm_num)
      (fracRatio f g) C 0]
    rintro ⟨-, ε, hε, hNo⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
    let x : H := ((n : ℝ) + 1) ^ (2 : ℕ) • lp.single 2 n (1 : ℝ)
    have hxC : x ∈ C := fun k ↦ by
      dsimp [x]; rw [lp.coeFn_smul, Pi.smul_apply, lp.coeFn_single, Pi.single_apply, smul_eq_mul]
      split_ifs <;> positivity
    have hℓ_single (w : H) : inner ℝ w x = ((n : ℝ) + 1) ^ 2 * w n := by
      dsimp [x]; rw [inner_smul_right, lp.inner_eq_tsum, tsum_eq_single n]
      · simp [RCLike.inner_apply, conj_trivial]
      · intro k hkn; simp [hkn]
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hn1 : (n : ℝ) + 1 ≠ 0 := hpos.ne'; have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
    have hℓ₁_x : ℓ₁ x = 1 / ((n : ℝ) + 1) := by
      change inner ℝ w₁ x = _; rw [hℓ_single]; dsimp [w₁]; field_simp [hn1]
    have hℓ₂_x : ℓ₂ x = (n : ℝ) + 1 := by
      change inner ℝ w₂ x = _; rw [hℓ_single]; dsimp [w₂]; field_simp [hn1]
    have hr0_val : fracRatio f g x 0 - fracRatio f g 0 0 = -(1 / ((n : ℝ) + 2)) := by
      simp only [fracRatio_apply, f, g, Matrix.cons_val_zero, map_zero, add_zero, div_one, hℓ₁_x]
      field_simp [hn1, hn2]; ring
    have hr1_val :
        fracRatio f g x 1 - fracRatio f g 0 1 = 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
      simp only [fracRatio_apply, f, g, Matrix.cons_val_one, Matrix.cons_val_zero, map_zero,
        add_zero, zero_div, sub_zero, hℓ₁_x, hℓ₂_x]
      field_simp [hn1, hn2]; ring
    refine hNo x hxC ⟨?_, fun hzero ↦ ?_⟩
    · rw [Set.mem_neg, SetLike.mem_coe, mem_henigPolarCone_iff_forall_coord hε.le]
      intro i; simp_rw [euclid_neg_apply, euclid_sub_apply]
      rw [Fin.sum_univ_two, hr0_val, hr1_val]
      have hprod : (0 : ℝ) < ((n : ℝ) + 1) * ((n : ℝ) + 2) := mul_pos hpos (by positivity)
      have hsum_eq : -(-(1 / ((n : ℝ) + 2))) + -(1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) =
          (n : ℝ) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by field_simp [hn1, hn2]; ring
      rw [hsum_eq]; fin_cases i
      · simp only [Fin.zero_eta, hr0_val, neg_neg]; positivity
      · simp only [Fin.mk_one, hr1_val]
        have hεn : 1 ≤ ε * (n : ℝ) := ((div_lt_iff₀' hε).mp hn).le
        have hnum : 0 ≤ (ε * (n : ℝ) - 1) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) :=
          div_nonneg (by linarith) hprod.le
        have hid : -(1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) +
            ε * ((n : ℝ) / (((n : ℝ) + 1) * ((n : ℝ) + 2))) =
              (ε * (n : ℝ) - 1) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by ring
        linarith
    · have h0 := congrFun (congrArg WithLp.ofLp hzero) 0
      rw [PiLp.zero_apply, euclid_sub_apply, hr0_val] at h0; simp [hn2] at h0

/-! ### Theorem 9 (`\label{optimalite classic}`): Classical KKT optimality under CQ -/

/-- Slater-type Moreau–Rockafellar constraint qualification `(C.Q.M₀.R₀)` (paper lines 748–753):
there exists `a ∈ C ∩ dom h` with `h(a) ∈ -int(Y_+)`. -/
def HasMoreauRockafellarCQ {X : Type u} {Y : Type v}
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    (C : Set X) (KY : PointedCone ℝ Y) (h : X → WithTop Y) : Prop :=
  ∃ a ∈ C ∩ vecDom h, ∃ y : Y, h a = (y : WithTop Y) ∧ -y ∈ interior (KY : Set Y)

/-- Unfolding lemma for `HasMoreauRockafellarCQ`. -/
theorem hasMoreauRockafellarCQ_def {X : Type u} {Y : Type v}
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    (C : Set X) (KY : PointedCone ℝ Y) (h : X → WithTop Y) :
    HasMoreauRockafellarCQ C KY h ↔
      ∃ a ∈ C ∩ vecDom h, ∃ y : Y, h a = (y : WithTop Y) ∧ -y ∈ interior (KY : Set Y) := by
  unfold HasMoreauRockafellarCQ; exact Iff.rfl

/-- Characterization of `HasMoreauRockafellarCQ`. -/
@[simp]
theorem hasMoreauRockafellarCQ_iff {X : Type u} {Y : Type v}
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    (C : Set X) (KY : PointedCone ℝ Y) (h : X → WithTop Y) :
    HasMoreauRockafellarCQ C KY h ↔
      ∃ a ∈ C ∩ vecDom h, ∃ y : Y, h a = (y : WithTop Y) ∧ -y ∈ interior (KY : Set Y) := by
  unfold HasMoreauRockafellarCQ; exact Iff.rfl

private lemma convex_vecEpigraph {X : Type u} {Y : Type v}
    [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    {KY : PointedCone ℝ Y} {h : X → WithTop Y} (hh : IsConeConvex KY h) :
    Convex ℝ (vecEpigraph KY h) := by
  rintro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ a b ha hb hab
  rw [mem_vecEpigraph_iff] at hp₁ hp₂ ⊢
  rcases hp₁ with ⟨w₁, hw₁, hle₁⟩; rcases hp₂ with ⟨w₂, hw₂, hle₂⟩
  dsimp only at hw₁ hle₁ hw₂ hle₂ ⊢
  have hcomb := (isConeConvex_iff KY h).mp hh (x₁ := x₁) (x₂ := x₂) ha hb hab
  rw [hw₁, hw₂, extConeSmul_coe, extConeSmul_coe, ← WithTop.coe_add] at hcomb
  cases hy : h (a • x₁ + b • x₂) with
  | top => simp [hy] at hcomb
  | coe w =>
    rw [hy, coe_extConeLe_coe_iff, coneLe_iff] at hcomb; rw [coneLe_iff] at hle₁ hle₂
    refine ⟨w, rfl, ?_⟩; rw [coneLe_iff]; simp only [Prod.snd_add, Prod.smul_snd]
    have hid : (a • y₁ + b • y₂) - w =
        a • (y₁ - w₁) + b • (y₂ - w₂) + ((a • w₁ + b • w₂) - w) := by simp only [smul_sub]; abel
    rw [hid]; exact KY.add_mem (KY.add_mem (KY.smul_mem ha hle₁) (KY.smul_mem hb hle₂)) hcomb

private lemma convex_epigraph_erealIndicator_of_convex {E : Type*} [AddCommMonoid E] [SMul ℝ E]
    {S : Set E} (hS : Convex ℝ S) :
    Convex ℝ {p : E × ℝ | TauCeti.erealIndicator S p.1 ≤ (p.2 : EReal)} := by
  classical
  rintro ⟨x₁, r₁⟩ hx₁ ⟨x₂, r₂⟩ hx₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd]
    at hx₁ hx₂ ⊢
  have hx₁S : x₁ ∈ S := by
    by_contra hnot; rw [TauCeti.erealIndicator_of_notMem hnot] at hx₁
    exact EReal.coe_ne_top r₁ (top_le_iff.mp hx₁)
  have hx₂S : x₂ ∈ S := by
    by_contra hnot; rw [TauCeti.erealIndicator_of_notMem hnot] at hx₂
    exact EReal.coe_ne_top r₂ (top_le_iff.mp hx₂)
  rw [TauCeti.erealIndicator_of_mem hx₁S, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hx₁
  rw [TauCeti.erealIndicator_of_mem hx₂S, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hx₂
  rw [TauCeti.erealIndicator_of_mem (hS hx₁S hx₂S ha hb hab), ← EReal.coe_zero,
    EReal.coe_le_coe_iff, smul_eq_mul, smul_eq_mul]; nlinarith

private lemma convex_epigraph_add_pair {E : Type*} [AddCommMonoid E] [SMul ℝ E]
    {f g : E → EReal} (hf_bot : ∀ x, f x ≠ ⊥) (hg_bot : ∀ x, g x ≠ ⊥)
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hg : Convex ℝ {p : E × ℝ | g p.1 ≤ (p.2 : EReal)}) :
    Convex ℝ {p : E × ℝ | (f + g) p.1 ≤ (p.2 : EReal)} := by
  rintro ⟨x₁, r₁⟩ hx₁ ⟨x₂, r₂⟩ hx₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Pi.add_apply, Prod.fst_add, Prod.smul_fst, Prod.snd_add,
    Prod.smul_snd] at hx₁ hx₂ ⊢
  have hfx₁ : f x₁ ≠ ⊤ := fun ht ↦
    EReal.coe_ne_top r₁ (top_le_iff.mp (by rwa [ht, EReal.top_add_of_ne_bot (hg_bot x₁)] at hx₁))
  have hgx₁ : g x₁ ≠ ⊤ := fun ht ↦
    EReal.coe_ne_top r₁ (top_le_iff.mp (by rwa [ht, EReal.add_top_of_ne_bot (hf_bot x₁)] at hx₁))
  have hfx₂ : f x₂ ≠ ⊤ := fun ht ↦
    EReal.coe_ne_top r₂ (top_le_iff.mp (by rwa [ht, EReal.top_add_of_ne_bot (hg_bot x₂)] at hx₂))
  have hgx₂ : g x₂ ≠ ⊤ := fun ht ↦
    EReal.coe_ne_top r₂ (top_le_iff.mp (by rwa [ht, EReal.add_top_of_ne_bot (hf_bot x₂)] at hx₂))
  set s₁ := (f x₁).toReal; set t₁ := (g x₁).toReal
  set s₂ := (f x₂).toReal; set t₂ := (g x₂).toReal
  have hs₁ : f x₁ = (s₁ : EReal) := (EReal.coe_toReal hfx₁ (hf_bot x₁)).symm
  have ht₁ : g x₁ = (t₁ : EReal) := (EReal.coe_toReal hgx₁ (hg_bot x₁)).symm
  have hs₂ : f x₂ = (s₂ : EReal) := (EReal.coe_toReal hfx₂ (hf_bot x₂)).symm
  have ht₂ : g x₂ = (t₂ : EReal) := (EReal.coe_toReal hgx₂ (hg_bot x₂)).symm
  rw [hs₁, ht₁, ← EReal.coe_add, EReal.coe_le_coe_iff] at hx₁
  rw [hs₂, ht₂, ← EReal.coe_add, EReal.coe_le_coe_iff] at hx₂
  have h1 := hf (x := (x₁, s₁)) (by simp [hs₁]) (y := (x₂, s₂)) (by simp [hs₂]) ha hb hab
  have h2 := hg (x := (x₁, t₁)) (by simp [ht₁]) (y := (x₂, t₂)) (by simp [ht₂]) ha hb hab
  calc f (a • x₁ + b • x₂) + g (a • x₁ + b • x₂)
      ≤ ((a * s₁ + b * s₂ : ℝ) : EReal) + ((a * t₁ + b * t₂ : ℝ) : EReal) := add_le_add h1 h2
    _ = ((a * (s₁ + t₁) + b * (s₂ + t₂) : ℝ) : EReal) := by rw [← EReal.coe_add]; congr 1; ring
    _ ≤ ((a * r₁ + b * r₂ : ℝ) : EReal) := by rw [EReal.coe_le_coe_iff]; nlinarith

private lemma convex_epigraph_preimage_linear {E₁ E₂ : Type*}
    [AddCommMonoid E₁] [Module ℝ E₁] [AddCommMonoid E₂] [Module ℝ E₂]
    (L : E₁ →ₗ[ℝ] E₂) {f : E₂ → EReal}
    (hf : Convex ℝ {p : E₂ × ℝ | f p.1 ≤ (p.2 : EReal)}) :
    Convex ℝ {p : E₁ × ℝ | f (L p.1) ≤ (p.2 : EReal)} := by
  rintro ⟨x₁, r₁⟩ hx₁ ⟨x₂, r₂⟩ hx₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    map_add, map_smul] at hx₁ hx₂ ⊢
  exact hf (x := (L x₁, r₁)) hx₁ (y := (L x₂, r₂)) hx₂ ha hb hab

/-- **Combari–Laghdir–Thibault composition multiplier rule** (paper lines 779–784):
under `HasMoreauRockafellarCQ C KY h` on normed spaces `X, Y`, `0 ∈ ∂(φ + δ_C + δ_{-KY} ∘ h)(xBar)`
holds if and only if there exists `yStar ∈ dualCone KY` with `yStar yBar = 0` and
`0 ∈ ∂(φ + δ_C + yStar ∘ h)(xBar)`. -/
theorem subdifferential_add_erealIndicator_comp_eq
    {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {C : Set X} (hC : Convex ℝ C) {KY : PointedCone ℝ Y}
    {φ : X → EReal} (hφ_bot : ∀ x, φ x ≠ ⊥) (hφ_top : ∀ x, φ x ≠ ⊤)
    (hφ_conv : Convex ℝ {p : X × ℝ | φ p.1 ≤ (p.2 : EReal)})
    {h : X → WithTop Y} (hh : IsConeConvex KY h) (hcq : HasMoreauRockafellarCQ C KY h)
    {xBar : X} (hxBarC : xBar ∈ C) {yBar : Y} (hxBar_h : h xBar = (yBar : WithTop Y))
    (hyBar_KY : -yBar ∈ KY) (zStar₀ : StrongDual ℝ Y) :
    (0 : StrongDual ℝ X) ∈
      TauCeti.subdifferential (topDualPairing ℝ X).flip
        (fun x ↦ φ x + TauCeti.erealIndicator C x +
          vecScalarize zStar₀ (vecComp (vecIndicator (-(KY : Set Y))) h) x) xBar ↔
      ∃ yStar ∈ dualCone KY, yStar yBar = 0 ∧
        (0 : StrongDual ℝ X) ∈
          TauCeti.subdifferential (topDualPairing ℝ X).flip
            (fun x ↦ φ x + TauCeti.erealIndicator C x + vecScalarize yStar h x) xBar := by
  let F : WithLp 2 (X × Y) → EReal := fun p ↦
    φ (WithLp.fst p) + TauCeti.erealIndicator C (WithLp.fst p) +
      TauCeti.erealIndicator (vecEpigraph KY h) (WithLp.ofLp p)
  let G : WithLp 2 (X × Y) → EReal := fun p ↦ TauCeti.erealIndicator (-(KY : Set Y)) (WithLp.snd p)
  let pBar : WithLp 2 (X × Y) := WithLp.toLp 2 (xBar, yBar)
  have hxBar_epi : (xBar, yBar) ∈ vecEpigraph KY h :=
    (mem_vecEpigraph_iff).mpr ⟨yBar, hxBar_h, by simp⟩
  have hyBar_negKY : yBar ∈ -(KY : Set Y) := hyBar_KY
  have hF_pBar : F pBar = φ xBar := by simp [F, pBar, hxBarC, hxBar_epi]
  have hG_pBar : G pBar = 0 := by simp [G, pBar, hyBar_negKY]
  have hcomp_eval (x : X) :
      vecScalarize zStar₀ (vecComp (vecIndicator (-(KY : Set Y))) h) x =
        TauCeti.erealIndicator {z : X | ∃ w : Y, h z = (w : WithTop Y) ∧ -w ∈ KY} x := by
    cases hx : h x with
    | top =>
      have hnot : x ∉ {z : X | ∃ w : Y, h z = (w : WithTop Y) ∧ -w ∈ KY} := by
        rintro ⟨w, hw, -⟩; rw [hx] at hw; cases hw
      simp [hx, hnot]
    | coe w =>
      by_cases hw : -w ∈ KY
      · have hw_neg : w ∈ -(KY : Set Y) := hw
        have hmem : x ∈ {z : X | ∃ w' : Y, h z = (w' : WithTop Y) ∧ -w' ∈ KY} := ⟨w, hx, hw⟩
        simp [hx, hw_neg, hmem]
      · have hw_neg : w ∉ -(KY : Set Y) := hw
        have hnot : x ∉ {z : X | ∃ w' : Y, h z = (w' : WithTop Y) ∧ -w' ∈ KY} := by
          rintro ⟨w', hw', hmem'⟩; rw [hx] at hw'; cases hw'; exact hw hmem'
        simp [hx, hw_neg, hnot]
  constructor
  · intro h0
    have hF_bot : ∀ p : WithLp 2 (X × Y), F p ≠ ⊥ := fun p ↦ by
      change φ (WithLp.fst p) + TauCeti.erealIndicator C (WithLp.fst p) +
        TauCeti.erealIndicator (vecEpigraph KY h) (WithLp.ofLp p) ≠ ⊥
      rw [EReal.add_ne_bot_iff]
      exact ⟨EReal.add_ne_bot_iff.mpr
        ⟨hφ_bot (WithLp.fst p), TauCeti.erealIndicator_ne_bot C (WithLp.fst p)⟩,
        TauCeti.erealIndicator_ne_bot _ _⟩
    have hG_bot : ∀ p : WithLp 2 (X × Y), G p ≠ ⊥ := fun p ↦
      TauCeti.erealIndicator_ne_bot _ (WithLp.snd p)
    have hF_conv : Convex ℝ {q : WithLp 2 (X × Y) × ℝ | F q.1 ≤ (q.2 : EReal)} :=
      convex_epigraph_add_pair
        (fun p ↦ EReal.add_ne_bot_iff.mpr
          ⟨hφ_bot (WithLp.fst p), TauCeti.erealIndicator_ne_bot C (WithLp.fst p)⟩)
        (fun p ↦ TauCeti.erealIndicator_ne_bot _ (WithLp.ofLp p))
        (convex_epigraph_add_pair (fun p ↦ hφ_bot (WithLp.fst p))
          (fun p ↦ TauCeti.erealIndicator_ne_bot C (WithLp.fst p))
          (convex_epigraph_preimage_linear (WithLp.fstₗ 2 ℝ X Y) hφ_conv)
          (convex_epigraph_preimage_linear (WithLp.fstₗ 2 ℝ X Y)
            (convex_epigraph_erealIndicator_of_convex hC)))
        (convex_epigraph_preimage_linear (WithLp.linearEquiv 2 ℝ (X × Y)).toLinearMap
          (convex_epigraph_erealIndicator_of_convex (convex_vecEpigraph hh)))
    have hG_conv : Convex ℝ {q : WithLp 2 (X × Y) × ℝ | G q.1 ≤ (q.2 : EReal)} :=
      convex_epigraph_preimage_linear (WithLp.sndₗ 2 ℝ X Y)
        (convex_epigraph_erealIndicator_of_convex KY.convex.neg)
    obtain ⟨a, ⟨haC, -⟩, y₀, hay₀, hy₀_int⟩ := (hasMoreauRockafellarCQ_iff C KY h).mp hcq
    let p₀ : WithLp 2 (X × Y) := WithLp.toLp 2 (a, y₀)
    have hp₀_epi : (a, y₀) ∈ vecEpigraph KY h := (mem_vecEpigraph_iff).mpr ⟨y₀, hay₀, by simp⟩
    have hF_p₀ : F p₀ ≠ ⊤ := by simp [F, p₀, haC, hp₀_epi, hφ_top a]
    have hG_p₀ : G p₀ ≠ ⊤ := by
      have hy₀_mem : y₀ ∈ -(KY : Set Y) := interior_subset (s := (KY : Set Y)) hy₀_int
      simp [G, p₀, hy₀_mem]
    have hG_nhds : ∀ᶠ p : WithLp 2 (X × Y) in 𝓝 p₀, G p ≤ (0 : ℝ) := by
      have hy₀_neg_int : y₀ ∈ interior (-(KY : Set Y)) :=
        interior_maximal (fun z hz ↦ interior_subset (s := (KY : Set Y)) (a := -z) hz)
          (isOpen_interior.preimage continuous_neg) (by simpa using hy₀_int)
      have hU_open : IsOpen {p : WithLp 2 (X × Y) | WithLp.snd p ∈ interior (-(KY : Set Y))} :=
        isOpen_interior.preimage
          (continuous_snd.comp (WithLp.prod_lipschitzWith_ofLp 2 X Y).continuous)
      filter_upwards [hU_open.mem_nhds hy₀_neg_int] with p hpU
      have hp_mem : WithLp.snd p ∈ -(KY : Set Y) := interior_subset hpU; simp [G, hp_mem]
    have h0_FG : (0 : StrongDual ℝ (WithLp 2 (X × Y))) ∈
        TauCeti.subdifferential (topDualPairing ℝ (WithLp 2 (X × Y))).flip (F + G) pBar := by
      rw [TauCeti.mem_subdifferential_iff]
      refine ⟨EReal.add_ne_bot_iff.mpr ⟨hF_bot pBar, hG_bot pBar⟩, ?_, fun p ↦ ?_⟩
      · simp [hF_pBar, hG_pBar, hφ_top xBar]
      · simp only [Pi.add_apply, LinearMap.flip_apply, topDualPairing_apply, zero_apply,
          EReal.coe_zero, add_zero, hF_pBar, hG_pBar]
        by_cases hpC : WithLp.fst p ∈ C
        · by_cases hp_epi : WithLp.ofLp p ∈ vecEpigraph KY h
          · by_cases hp_neg : WithLp.snd p ∈ -(KY : Set Y)
            · obtain ⟨w, hw, hle⟩ := (mem_vecEpigraph_iff).mp hp_epi
              rw [coneLe_iff] at hle
              have hw_negKY : -w ∈ KY := by
                have hid : -w = (-WithLp.snd p) + (WithLp.snd p - w) := by abel
                rw [hid]; exact KY.add_mem hp_neg hle
              have hineq := TauCeti.add_le_of_mem_subdifferential
                (B := (topDualPairing ℝ X).flip) h0 (WithLp.fst p)
              simp only [LinearMap.flip_apply, topDualPairing_apply, zero_apply,
                EReal.coe_zero, add_zero, hxBarC, TauCeti.erealIndicator_of_mem, hcomp_eval,
                hpC] at hineq
              have hxBar_feas : xBar ∈ {z : X | ∃ w' : Y, h z = (w' : WithTop Y) ∧ -w' ∈ KY} :=
                ⟨yBar, hxBar_h, hyBar_KY⟩
              have hpfst_feas :
                  WithLp.fst p ∈ {z : X | ∃ w' : Y, h z = (w' : WithTop Y) ∧ -w' ∈ KY} :=
                ⟨w, hw, hw_negKY⟩
              simp only [TauCeti.erealIndicator_of_mem hxBar_feas,
                TauCeti.erealIndicator_of_mem hpfst_feas, add_zero] at hineq
              simpa [F, G, hpC, hp_epi, hp_neg] using hineq
            · dsimp [F, G]; rw [TauCeti.erealIndicator_of_notMem hp_neg,
                EReal.add_top_of_ne_bot (hF_bot p)]; exact le_top
          · dsimp [F, G]; rw [TauCeti.erealIndicator_of_notMem hp_epi,
              EReal.add_top_of_ne_bot (EReal.add_ne_bot_iff.mpr
                ⟨hφ_bot (WithLp.fst p), TauCeti.erealIndicator_ne_bot C (WithLp.fst p)⟩),
              EReal.top_add_of_ne_bot (hG_bot p)]; exact le_top
        · dsimp [F, G]; rw [TauCeti.erealIndicator_of_notMem hpC,
            EReal.add_top_of_ne_bot (hφ_bot (WithLp.fst p)),
            EReal.top_add_of_ne_bot (TauCeti.erealIndicator_ne_bot _ _),
            EReal.top_add_of_ne_bot (hG_bot p)]; exact le_top
    rw [TauCeti.subdifferential_add_eq hF_conv hG_conv hF_bot hG_bot
      ⟨p₀, hF_p₀, hG_p₀, 0, hG_nhds⟩ pBar] at h0_FG
    rcases h0_FG with ⟨Φ, hΦ, Ψ, hΨ, hsum0⟩
    have hΦ_eq : Φ = -Ψ := eq_neg_of_add_eq_zero_left hsum0
    let inr : Y →L[ℝ] WithLp 2 (X × Y) :=
      { toFun := fun y ↦ WithLp.toLp 2 ((0 : X), y)
        map_add' := fun _ _ ↦ by apply WithLp.ofLp_injective; ext <;> simp
        map_smul' := fun _ _ ↦ by apply WithLp.ofLp_injective; ext <;> simp
        cont := (WithLp.prod_lipschitzWith_toLp 2 X Y).continuous.comp
          (continuous_const.prodMk continuous_id) }
    have hΨ_fst : ∀ x : X, Ψ (WithLp.toLp 2 (x, (0 : Y))) = 0 := fun x ↦ by
      have hstep (x' : X) : Ψ (WithLp.toLp 2 (x', (0 : Y))) ≤ 0 := by
        have hineq := TauCeti.add_le_of_mem_subdifferential
          (B := (topDualPairing ℝ (WithLp 2 (X × Y))).flip) hΨ (WithLp.toLp 2 (xBar + x', yBar))
        have hGp : G (WithLp.toLp 2 (xBar + x', yBar)) = 0 := by simp [G, hyBar_negKY]
        simp only [LinearMap.flip_apply, topDualPairing_apply, hG_pBar, hGp] at hineq
        rw [zero_add, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hineq
        have hdiff : WithLp.toLp 2 (xBar + x', yBar) - pBar = WithLp.toLp 2 (x', (0 : Y)) := by
          apply WithLp.ofLp_injective; ext <;> simp [pBar]
        rwa [hdiff] at hineq
      have h1 := hstep x; have h2 := hstep (-x)
      have hneg : WithLp.toLp 2 (-x, (0 : Y)) = -WithLp.toLp 2 (x, (0 : Y)) := by
        apply WithLp.ofLp_injective; ext <;> simp
      rw [hneg, map_neg] at h2; linarith
    let yStar : StrongDual ℝ Y := Ψ.comp inr
    have hΨ_decomp (p : WithLp 2 (X × Y)) : Ψ p = yStar (WithLp.snd p) := by
      have hp_split :
          p = WithLp.toLp 2 (WithLp.fst p, (0 : Y)) + WithLp.toLp 2 ((0 : X), WithLp.snd p) := by
        apply WithLp.ofLp_injective; ext <;> simp
      calc Ψ p = Ψ (WithLp.toLp 2 (WithLp.fst p, (0 : Y))) +
              Ψ (WithLp.toLp 2 ((0 : X), WithLp.snd p)) := by
            conv_lhs => rw [hp_split]; rw [map_add]
        _ = 0 + Ψ (inr (WithLp.snd p)) := by rw [hΨ_fst (WithLp.fst p)]; rfl
        _ = yStar (WithLp.snd p) := by simp [yStar]
    have hyStar_le_yBar : ∀ y ∈ -(KY : Set Y), yStar y ≤ yStar yBar := fun y hy ↦ by
      have hineq := TauCeti.add_le_of_mem_subdifferential
        (B := (topDualPairing ℝ (WithLp 2 (X × Y))).flip) hΨ (WithLp.toLp 2 (xBar, y))
      have hGp : G (WithLp.toLp 2 (xBar, y)) = 0 := by simp [G, hy]
      simp only [LinearMap.flip_apply, topDualPairing_apply, hG_pBar, hGp] at hineq
      rw [zero_add, ← EReal.coe_zero, EReal.coe_le_coe_iff, hΨ_decomp] at hineq
      simp only [WithLp.sub_snd, WithLp.toLp_snd, pBar, map_sub] at hineq; linarith
    have hyStar_yBar : yStar yBar = 0 := by
      have h2_mem : (2 : ℝ) • yBar ∈ -(KY : Set Y) := by
        change -((2 : ℝ) • yBar) ∈ KY; rw [← smul_neg]; exact KY.smul_mem (by norm_num) hyBar_KY
      have h1 := hyStar_le_yBar 0 (by simp); have h2 := hyStar_le_yBar ((2 : ℝ) • yBar) h2_mem
      simp only [map_zero, map_smul, smul_eq_mul] at h1 h2; linarith
    refine ⟨yStar, (mem_dualCone_iff).mpr fun k hk ↦ ?_, hyStar_yBar, ?_⟩
    · have hle := hyStar_le_yBar (-k) (by simpa using hk)
      rw [map_neg, hyStar_yBar] at hle; linarith
    · rw [TauCeti.mem_subdifferential_iff]; refine ⟨?_, ?_, fun x ↦ ?_⟩
      · simp [hxBarC, hxBar_h, hyStar_yBar, hφ_bot xBar]
      · simp [hxBarC, hxBar_h, hyStar_yBar, hφ_top xBar]
      · simp only [LinearMap.flip_apply, topDualPairing_apply, zero_apply, EReal.coe_zero,
          add_zero, hxBarC, TauCeti.erealIndicator_of_mem, vecScalarize_apply_coe yStar h hxBar_h,
          hyStar_yBar]
        by_cases hxC : x ∈ C
        · cases hx : h x with
          | top =>
            rw [vecScalarize_apply_top yStar h hx,
              EReal.add_top_of_ne_bot (EReal.add_ne_bot_iff.mpr
                ⟨hφ_bot x, TauCeti.erealIndicator_ne_bot C x⟩)]; exact le_top
          | coe w =>
            let p : WithLp 2 (X × Y) := WithLp.toLp 2 (x, w)
            have hp_epi : (x, w) ∈ vecEpigraph KY h := (mem_vecEpigraph_iff).mpr ⟨w, hx, by simp⟩
            have hFp : F p = φ x := by simp [F, p, hxC, hp_epi]
            have hineq := TauCeti.add_le_of_mem_subdifferential
              (B := (topDualPairing ℝ (WithLp 2 (X × Y))).flip) hΦ p
            rw [LinearMap.flip_apply, topDualPairing_apply, hF_pBar, hFp, hΦ_eq, neg_apply,
              hΨ_decomp, WithLp.sub_snd, WithLp.toLp_snd, WithLp.toLp_snd, map_sub, hyStar_yBar,
              sub_zero] at hineq
            rw [TauCeti.erealIndicator_of_mem hxC, add_zero, vecScalarize_apply_coe yStar h hx]
            have hineq2 := add_le_add_left hineq ((yStar w : ℝ) : EReal)
            rwa [add_assoc, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, add_zero] at hineq2
        · rw [TauCeti.erealIndicator_of_notMem hxC, EReal.add_top_of_ne_bot (hφ_bot x),
            EReal.top_add_of_ne_bot (vecScalarize_ne_bot yStar h x)]; exact le_top
  · rintro ⟨yStar, hyStar_dual, hyStar_yBar, h0⟩
    rw [TauCeti.mem_subdifferential_iff] at h0 ⊢; refine ⟨?_, ?_, fun x ↦ ?_⟩
    · simp [hxBarC, hxBar_h, hyBar_KY, hφ_bot xBar]
    · simp [hxBarC, hxBar_h, hyBar_KY, hφ_top xBar]
    · have hxBar_feas : xBar ∈ {z : X | ∃ w : Y, h z = (w : WithTop Y) ∧ -w ∈ KY} :=
        ⟨yBar, hxBar_h, hyBar_KY⟩
      simp only [LinearMap.flip_apply, topDualPairing_apply, zero_apply, EReal.coe_zero, add_zero,
        hxBarC, TauCeti.erealIndicator_of_mem, hcomp_eval, hxBar_feas]
      by_cases hxC : x ∈ C
      · by_cases hx_feas : x ∈ {z : X | ∃ w : Y, h z = (w : WithTop Y) ∧ -w ∈ KY}
        · obtain ⟨w, hxw, hw_negKY⟩ := hx_feas
          have hineq := h0.2.2 x
          simp only [LinearMap.flip_apply, topDualPairing_apply, zero_apply, EReal.coe_zero,
            add_zero, hxBarC, TauCeti.erealIndicator_of_mem, hxC,
            vecScalarize_apply_coe yStar h hxBar_h, hyStar_yBar,
            vecScalarize_apply_coe yStar h hxw] at hineq
          have hyStar_w_nonpos : yStar w ≤ 0 := by
            have hnonneg : 0 ≤ yStar (-w) := (mem_dualCone_iff.mp hyStar_dual) (-w) hw_negKY
            rw [map_neg] at hnonneg; linarith
          have hw_le : φ x + (yStar w : EReal) ≤ φ x := by
            rw [← EReal.coe_toReal (hφ_top x) (hφ_bot x), ← EReal.coe_add, EReal.coe_le_coe_iff]
            linarith
          have hmem : x ∈ {z : X | ∃ w' : Y, h z = (w' : WithTop Y) ∧ -w' ∈ KY} :=
            ⟨w, hxw, hw_negKY⟩
          rw [TauCeti.erealIndicator_of_mem hxC, add_zero, TauCeti.erealIndicator_of_mem hmem,
            add_zero]; exact hineq.trans hw_le
        · simp [hxC, hx_feas, EReal.add_top_of_ne_bot (hφ_bot x)]
      · rw [TauCeti.erealIndicator_of_notMem hxC, EReal.add_top_of_ne_bot (hφ_bot x),
          EReal.top_add_of_ne_bot (TauCeti.erealIndicator_ne_bot _ x)]; exact le_top

private lemma isConeConvex_add {X : Type u} {Z : Type*}
    [AddCommGroup X] [Module ℝ X] [AddCommGroup Z] [Module ℝ Z]
    {K : PointedCone ℝ Z} {f₁ f₂ : X → WithTop Z}
    (hf₁ : IsConeConvex K f₁) (hf₂ : IsConeConvex K f₂) :
    IsConeConvex K (fun x ↦ f₁ x + f₂ x) := by
  rw [isConeConvex_iff] at hf₁ hf₂ ⊢; intro x₁ x₂ a b ha hb hab
  have hsum := extConeLe_add (hf₁ (x₁ := x₁) (x₂ := x₂) ha hb hab)
    (hf₂ (x₁ := x₁) (x₂ := x₂) ha hb hab)
  rwa [add_add_add_comm, ← extConeSmul_add, ← extConeSmul_add] at hsum

private lemma isConeConvex_paramObj {X : Type u} [AddCommGroup X] [Module ℝ X]
    {m : ℕ} {f g : Fin m → X → ℝ}
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i)) (hg_conc : ∀ i, ConcaveOn ℝ Set.univ (g i))
    {xBar : X} (hf_nonneg : ∀ i, 0 ≤ f i xBar) (hg_pos : ∀ i, 0 < g i xBar) :
    IsConeConvex (orthantPointedCone m) (paramObj f g xBar) := by
  rw [isConeConvex_iff]; intro x₁ x₂ a b ha hb hab
  simp only [paramObj_apply, extConeSmul_coe, ← WithTop.coe_add, coe_extConeLe_coe_iff,
    coneLe_iff, mem_orthantPointedCone_iff, euclid_sub_apply, euclid_add_apply,
    euclid_smul_apply]
  intro i
  have hν : 0 ≤ f i xBar / g i xBar := div_nonneg (hf_nonneg i) (hg_pos i).le
  have hfi := (hf_conv i).2 (mem_univ x₁) (mem_univ x₂) ha hb hab
  have hgi := (hg_conc i).2 (mem_univ x₁) (mem_univ x₂) ha hb hab
  simp only [smul_eq_mul] at hfi hgi; nlinarith

private lemma isConeMonotone_vecIndicator_negCone {Y : Type v} {Z : Type*}
    [AddCommGroup Y] [Module ℝ Y] [AddCommGroup Z] [Module ℝ Z]
    (KY : PointedCone ℝ Y) (KZ : PointedCone ℝ Z) :
    IsConeMonotone KY KZ (vecIndicator (-(KY : Set Y)) : Y → WithTop Z) := by
  rw [isConeMonotone_iff]; intro y₁ y₂ hle; rw [coneLe_iff] at hle
  classical
  by_cases hy₂ : y₂ ∈ -(KY : Set Y)
  · have hy₁ : y₁ ∈ -(KY : Set Y) := by
      change -y₁ ∈ KY; have hid : -y₁ = (-y₂) + (y₂ - y₁) := by abel
      rw [hid]; exact KY.add_mem hy₂ hle
    simp [hy₁, hy₂]
  · simp [hy₂]

private lemma convex_epigraph_weighted_paramObj {X : Type u} [AddCommGroup X] [Module ℝ X]
    {m : ℕ} {f g : Fin m → X → ℝ}
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i)) (hg_conc : ∀ i, ConcaveOn ℝ Set.univ (g i))
    {xBar : X} (hf_nonneg : ∀ i, 0 ≤ f i xBar) (hg_pos : ∀ i, 0 < g i xBar)
    {lam : Fin m → ℝ} (hlam_pos : ∀ i, 0 < lam i) :
    Convex ℝ {p : X × ℝ |
      ((∑ i : Fin m, lam i * (f i p.1 - (f i xBar / g i xBar) * g i p.1) : ℝ) : EReal) ≤
        (p.2 : EReal)} := by
  have hconv_real : ConvexOn ℝ Set.univ
      (fun x ↦ ∑ i : Fin m, lam i * (f i x - (f i xBar / g i xBar) * g i x)) := by
    refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul, Finset.mul_sum]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hν : 0 ≤ f i xBar / g i xBar := div_nonneg (hf_nonneg i) (hg_pos i).le
    have hfi := (hf_conv i).2 (mem_univ x₁) (mem_univ x₂) ha hb hab
    have hgi := (hg_conc i).2 (mem_univ x₁) (mem_univ x₂) ha hb hab
    simp only [smul_eq_mul] at hfi hgi
    have h1 := mul_le_mul_of_nonneg_left hfi (hlam_pos i).le
    have h2 := mul_le_mul_of_nonneg_left hgi (mul_nonneg (hlam_pos i).le hν)
    linarith
  rintro ⟨x₁, r₁⟩ hx₁ ⟨x₂, r₂⟩ hx₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, EReal.coe_le_coe_iff, Prod.fst_add, Prod.smul_fst,
    Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hx₁ hx₂ ⊢
  have h := hconv_real.2 (mem_univ x₁) (mem_univ x₂) ha hb hab
  simp only [smul_eq_mul] at h; nlinarith

private lemma vecScalarize_paramObj_add_ind {X : Type u} {Y : Type v}
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] {m : ℕ}
    (C : Set X) (KY : PointedCone ℝ Y) (h : X → WithTop Y) (f g : Fin m → X → ℝ) (xBar : X)
    (zStar : StrongDual ℝ (EuclideanSpace ℝ (Fin m)))
    (hzStar_eval : ∀ x : X,
      zStar (WithLp.toLp 2 (fun i ↦ f i x - (f i xBar / g i xBar) * g i x)) =
        ∑ i : Fin m, zStar (EuclideanSpace.single i 1) *
          (f i x - (f i xBar / g i xBar) * g i x)) :
    vecScalarize zStar (fun x ↦ paramObj f g xBar x +
        vecComp (vecIndicator (-(KY : Set Y))) h x + vecIndicator C x) =
      fun x ↦ ((∑ i : Fin m, zStar (EuclideanSpace.single i 1) *
          (f i x - (f i xBar / g i xBar) * g i x) : ℝ) : EReal) +
        TauCeti.erealIndicator C x +
        vecScalarize (0 : StrongDual ℝ Y) (vecComp (vecIndicator (-(KY : Set Y))) h) x := by
  ext x
  classical
  by_cases hxC : x ∈ C
  · cases hxh : h x with
    | top => simp [hxC, hxh, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
    | coe w =>
      by_cases hw : w ∈ -(KY : Set Y)
      · have hobj : paramObj f g xBar x + vecComp (vecIndicator (-(KY : Set Y))) h x +
            vecIndicator C x = (WithLp.toLp 2 (fun i ↦ f i x - (f i xBar / g i xBar) * g i x) :
              WithTop (EuclideanSpace ℝ (Fin m))) := by
          rw [paramObj_apply, vecComp_apply_coe _ h hxh, vecIndicator_of_mem hw,
            vecIndicator_of_mem hxC, ← WithTop.coe_add, ← WithTop.coe_add, add_zero, add_zero]
        rw [vecScalarize_apply_coe zStar
            (fun x ↦ paramObj f g xBar x +
              vecComp (vecIndicator (-(KY : Set Y))) h x + vecIndicator C x) hobj,
          hzStar_eval x, TauCeti.erealIndicator_of_mem hxC, add_zero,
          vecScalarize_apply_coe (0 : StrongDual ℝ Y) _
            (by rw [vecComp_apply_coe _ h hxh, vecIndicator_of_mem hw])]; simp
      · simp [hxC, hxh, hw, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
  · simp [hxC, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]

/-- **Theorem 9 (`\label{optimalite classic}`, paper lines 745–784, parametric form)**:
under `(C.Q.M₀.R₀)`, `xBar ∈ fracFeasibleSet C KY h` is a Henig properly efficient solution of
`(P_{xBar})` if and only if there exist `lam : Fin m → ℝ` with `∀ i, 0 < lam i` and
`yStar ∈ dualCone KY` with `yStar yBar = 0` such that
`0 ∈ ∂(∑ i, lam i * (f i - (f i xBar / g i xBar) * g i) + δ_C + yStar ∘ h)(xBar)`. -/
theorem isHenigProperlyEfficient_paramObj_iff_kkt_of_cq
    {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {m : ℕ} (hm : 1 ≤ m) {C : Set X} (hC : Convex ℝ C) {KY : PointedCone ℝ Y}
    {f g : Fin m → X → ℝ} {h : X → WithTop Y}
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i)) (hg_conc : ∀ i, ConcaveOn ℝ Set.univ (g i))
    (hf_nonneg : ∀ x ∈ fracFeasibleSet C KY h, ∀ i, 0 ≤ f i x)
    (hg_pos : ∀ x ∈ fracFeasibleSet C KY h, ∀ i, 0 < g i x)
    (hh : IsConeConvex KY h) (hcq : HasMoreauRockafellarCQ C KY h)
    {xBar : X} (hxBar : xBar ∈ fracFeasibleSet C KY h)
    {yBar : Y} (hxBar_h : h xBar = (yBar : WithTop Y)) :
    IsHenigProperlyEfficient (orthantPointedCone m) (paramObj f g xBar)
        (fracFeasibleSet C KY h) xBar ↔
      ∃ (lam : Fin m → ℝ), (∀ i, 0 < lam i) ∧
        ∃ yStar ∈ dualCone KY, yStar yBar = 0 ∧
          (0 : StrongDual ℝ X) ∈
            TauCeti.subdifferential (topDualPairing ℝ X).flip
              (fun x ↦
                ((∑ i : Fin m, lam i * (f i x - (f i xBar / g i xBar) * g i x) : ℝ) : EReal) +
                  TauCeti.erealIndicator C x + vecScalarize yStar h x) xBar := by
  obtain ⟨hxBarC, yBar', hxBar_h', hyBar'_KY⟩ := (mem_fracFeasibleSet_iff).mp hxBar
  rw [hxBar_h] at hxBar_h'; cases hxBar_h'
  let indH : X → WithTop (EuclideanSpace ℝ (Fin m)) := vecComp (vecIndicator (-(KY : Set Y))) h
  have hS_eq : fracFeasibleSet C KY h = C ∩ vecDom indH := by
    ext x; simp only [mem_fracFeasibleSet_iff, mem_inter_iff, mem_vecDom_iff]
    refine and_congr_right fun _ ↦ ?_
    cases hx : h x with
    | top => simp [indH, hx]
    | coe w =>
      by_cases hw : -w ∈ KY
      · have hw' : w ∈ -(KY : Set Y) := hw; simp [indH, hx, hw, hw']
      · have hw' : w ∉ -(KY : Set Y) := hw; simp [indH, hx, hw, hw']
  have hxBar_indH : xBar ∈ vecDom indH := (hS_eq ▸ hxBar).2
  have hdom_eq : vecDom (fun x ↦ paramObj f g xBar x + indH x) = vecDom indH := by
    ext x; simp only [mem_vecDom_iff, paramObj_apply]
    cases hx : indH x with | top => simp | coe v => simp [← WithTop.coe_add]
  have hxBar_dom2 : xBar ∈ C ∩ vecDom (fun x ↦ paramObj f g xBar x + indH x) := by
    rw [hdom_eq]; exact ⟨hxBarC, hxBar_indH⟩
  have hcongr_obj :
      IsHenigProperlyEfficient (orthantPointedCone m) (paramObj f g xBar)
        (fracFeasibleSet C KY h) xBar ↔
      IsHenigProperlyEfficient (orthantPointedCone m) (fun x ↦ paramObj f g xBar x + indH x)
        C xBar := by
    rw [isHenigProperlyEfficient_iff, isHenigProperlyEfficient_iff]; refine ⟨?_, ?_⟩
    · rintro ⟨_, KHat, hUniv, hInt, hMin⟩
      refine ⟨hxBarC, KHat, hUniv, hInt, fun x hxC hlt ↦ ?_⟩
      cases hx_ind : indH x with
      | top =>
        have htop : paramObj f g xBar x + indH x = ⊤ := by simp [hx_ind]
        rw [htop] at hlt; exact not_top_extConeStrictLt KHat _ hlt
      | coe v =>
        have hxS : x ∈ fracFeasibleSet C KY h :=
          hS_eq ▸ ⟨hxC, mem_vecDom_iff.mpr (by simp [hx_ind])⟩
        have hv0 : v = 0 := by
          cases hxh : h x with
          | top => simp [indH, hxh] at hx_ind
          | coe w =>
            by_cases hw : w ∈ -(KY : Set Y)
            · simp only [indH, vecComp_apply_coe _ h hxh, vecIndicator_of_mem hw,
                WithTop.coe_eq_coe] at hx_ind; exact hx_ind.symm
            · simp [indH, hxh, hw] at hx_ind
        subst hv0
        have hxBar_ind0 : indH xBar = ((0 : EuclideanSpace ℝ (Fin m)) : WithTop _) := by
          have hw : yBar ∈ -(KY : Set Y) := hyBar'_KY; simp [indH, hxBar_h, hw]
        simp only [hx_ind, hxBar_ind0, paramObj_apply, ← WithTop.coe_add, add_zero] at hlt
        exact hMin x hxS hlt
    · rintro ⟨_, KHat, hUniv, hInt, hMin⟩
      refine ⟨hxBar, KHat, hUniv, hInt, fun x hxS hlt ↦ ?_⟩
      have hxC_dom : x ∈ C ∩ vecDom indH := hS_eq ▸ hxS
      have hx_ind0 : indH x = ((0 : EuclideanSpace ℝ (Fin m)) : WithTop _) := by
        obtain ⟨_, w, hxw, hw_neg⟩ := (mem_fracFeasibleSet_iff).mp hxS
        have hw' : w ∈ -(KY : Set Y) := hw_neg; simp [indH, hxw, hw']
      have hxBar_ind0 : indH xBar = ((0 : EuclideanSpace ℝ (Fin m)) : WithTop _) := by
        have hw' : yBar ∈ -(KY : Set Y) := hyBar'_KY; simp [indH, hxBar_h, hw']
      refine hMin x hxC_dom.1 ?_
      simp only [hx_ind0, hxBar_ind0, paramObj_apply, ← WithTop.coe_add, add_zero]; exact hlt
  rw [hcongr_obj,
    isHenigProperlyEfficient_iff_zero_mem_henigSubdifferential_add_vecIndicator hxBar_dom2]
  have hconv_tot : IsConeConvex (orthantPointedCone m)
      (fun x ↦ paramObj f g xBar x + indH x + vecIndicator C x) :=
    isConeConvex_add (isConeConvex_add
        (isConeConvex_paramObj hf_conv hg_conc (hf_nonneg xBar hxBar) (hg_pos xBar hxBar))
        (isConeConvex_vecComp (isConeConvex_vecIndicator _ KY.convex.neg)
          (isConeMonotone_vecIndicator_negCone KY _) hh))
      (isConeConvex_vecIndicator _ hC)
  have hxBar_tot : xBar ∈ vecDom (fun x ↦ paramObj f g xBar x + indH x + vecIndicator C x) := by
    simp [hxBarC, hxBar_h, indH, show yBar ∈ -(KY : Set Y) from hyBar'_KY]
  rw [henigSubdifferential_eq_biUnion_strictDualCone (isNontrivialCone_orthantPointedCone hm)
    hconv_tot hxBar_tot]
  simp only [mem_iUnion, Set.mem_ofPred_eq, ContinuousLinearMap.comp_zero]; constructor
  · rintro ⟨zStar, hzStar, hsub⟩
    let lam : Fin m → ℝ := fun i ↦ zStar (EuclideanSpace.single i 1)
    have hlam_pos : ∀ i, 0 < lam i := (mem_strictDualCone_orthant_iff zStar).mp hzStar
    have hφ_conv := convex_epigraph_weighted_paramObj hf_conv hg_conc
      (hf_nonneg xBar hxBar) (hg_pos xBar hxBar) hlam_pos
    have hzStar_eval (x : X) :
        zStar (WithLp.toLp 2 (fun i ↦ f i x - (f i xBar / g i xBar) * g i x)) =
          ∑ i : Fin m, zStar (EuclideanSpace.single i 1) *
            (f i x - (f i xBar / g i xBar) * g i x) := by
      have hv_decomp : WithLp.toLp 2 (fun i ↦ f i x - (f i xBar / g i xBar) * g i x) =
          ∑ i : Fin m, (f i x - (f i xBar / g i xBar) * g i x) • EuclideanSpace.single i 1 := by
        ext j; rw [euclid_sum_apply]; simp_rw [euclid_smul_apply, euclid_single_apply]; simp
      rw [hv_decomp, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
    rw [vecScalarize_paramObj_add_ind C KY h f g xBar zStar hzStar_eval] at hsub
    obtain ⟨yStar, hyStar_dual, hyStar_yBar, hsub_kkt⟩ :=
      (subdifferential_add_erealIndicator_comp_eq hC (fun _ ↦ EReal.coe_ne_bot _)
        (fun _ ↦ EReal.coe_ne_top _) hφ_conv hh hcq hxBarC hxBar_h hyBar'_KY 0).mp hsub
    exact ⟨lam, hlam_pos, yStar, hyStar_dual, hyStar_yBar, hsub_kkt⟩
  · rintro ⟨lam, hlam_pos, yStar, hyStar_dual, hyStar_yBar, hsub_kkt⟩
    have hφ_conv := convex_epigraph_weighted_paramObj hf_conv hg_conc
      (hf_nonneg xBar hxBar) (hg_pos xBar hxBar) hlam_pos
    have hsub_ind := (subdifferential_add_erealIndicator_comp_eq hC (fun _ ↦ EReal.coe_ne_bot _)
      (fun _ ↦ EReal.coe_ne_top _) hφ_conv hh hcq hxBarC hxBar_h hyBar'_KY 0).mpr
      ⟨yStar, hyStar_dual, hyStar_yBar, hsub_kkt⟩
    let zStar : StrongDual ℝ (EuclideanSpace ℝ (Fin m)) :=
      ∑ i : Fin m, lam i • EuclideanSpace.proj i
    have hzStar_single (j : Fin m) : zStar (EuclideanSpace.single j 1) = lam j := by
      dsimp [zStar]; rw [sum_apply, Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [smul_apply, Ne.symm hij]
      · intro hj; exact False.elim (hj (Finset.mem_univ j))
    have hzStar_strict : zStar ∈ strictDualCone (orthantPointedCone m) :=
      (mem_strictDualCone_orthant_iff zStar).mpr fun j ↦ by rw [hzStar_single j]; exact hlam_pos j
    have hzStar_eval (x : X) :
        zStar (WithLp.toLp 2 (fun i ↦ f i x - (f i xBar / g i xBar) * g i x)) =
          ∑ i : Fin m, zStar (EuclideanSpace.single i 1) *
            (f i x - (f i xBar / g i xBar) * g i x) := by
      simp_rw [hzStar_single]; dsimp [zStar]; rw [sum_apply]; simp
    refine ⟨zStar, hzStar_strict, ?_⟩
    rw [vecScalarize_paramObj_add_ind C KY h f g xBar zStar hzStar_eval]
    simpa only [hzStar_single] using hsub_ind

/-- **Theorem 9 (`\label{optimalite classic}`, paper lines 745–784, fractional form)**:
under `(C.Q.M₀.R₀)` and a uniform denominator-ratio bound on `fracFeasibleSet C KY h`,
`xBar ∈ fracFeasibleSet C KY h` is a Henig properly efficient solution of `(P)` if and only if
there exist `lam : Fin m → ℝ` with `∀ i, 0 < lam i` and `yStar ∈ dualCone KY` with
`yStar yBar = 0` such that
`0 ∈ ∂(∑ i, lam i * (f i - (f i xBar / g i xBar) * g i) + δ_C + yStar ∘ h)(xBar)`. -/
theorem isHenigProperlyEfficient_fracObj_iff_kkt_of_cq
    {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {m : ℕ} (hm : 1 ≤ m) {C : Set X} (hC : Convex ℝ C) {KY : PointedCone ℝ Y}
    {f g : Fin m → X → ℝ} {h : X → WithTop Y}
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i)) (hg_conc : ∀ i, ConcaveOn ℝ Set.univ (g i))
    (hf_nonneg : ∀ x ∈ fracFeasibleSet C KY h, ∀ i, 0 ≤ f i x)
    (hg_pos : ∀ x ∈ fracFeasibleSet C KY h, ∀ i, 0 < g i x)
    (hg_ratio : ∃ M > 0, ∀ x ∈ fracFeasibleSet C KY h, ∀ i j : Fin m, g i x ≤ M * g j x)
    (hh : IsConeConvex KY h) (hcq : HasMoreauRockafellarCQ C KY h)
    {xBar : X} (hxBar : xBar ∈ fracFeasibleSet C KY h)
    {yBar : Y} (hxBar_h : h xBar = (yBar : WithTop Y)) :
    IsHenigProperlyEfficient (orthantPointedCone m) (fracObj f g)
        (fracFeasibleSet C KY h) xBar ↔
      ∃ (lam : Fin m → ℝ), (∀ i, 0 < lam i) ∧
        ∃ yStar ∈ dualCone KY, yStar yBar = 0 ∧
          (0 : StrongDual ℝ X) ∈
            TauCeti.subdifferential (topDualPairing ℝ X).flip
              (fun x ↦
                ((∑ i : Fin m, lam i * (f i x - (f i xBar / g i xBar) * g i x) : ℝ) : EReal) +
                  TauCeti.erealIndicator C x + vecScalarize yStar h x) xBar :=
  (isHenigProperlyEfficient_fracObj_iff_paramObj_of_bddRatio hm hg_pos hg_ratio xBar).trans
    (isHenigProperlyEfficient_paramObj_iff_kkt_of_cq hm hC hf_conv hg_conc hf_nonneg hg_pos
      hh hcq hxBar hxBar_h)

end
end

end Papers.arxiv_2302_10297

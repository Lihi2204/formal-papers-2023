module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kalle Koskinen, "Infinite volume Gibbs
   states of the generalized mean-field orthoplicial model", arXiv:2310.02899 (v2),
   https://arxiv.org/abs/2310.02899v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_02899.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Simplex Measures, Coarea Identity, and Microcanonical Partition Function

Flag-coordinate bijection, simplex volumes, support, scaling homogeneity, continuity, coarea
identities, approximate-delta convergence, permutation invariance, microcanonical partition
function formulas, and the boundary-sign counterexample at `M = -N` for `arXiv:2310.02899v2`.

## Source correspondence

Read against `main.tex` (`arXiv:2310.02899v2`),
`sec:Microcanonical probability measures` (`main.tex:670-781`).
-/

public section

open Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal Pointwise

namespace Papers.arxiv_2310_02899

/-! ### Flag-Coordinate Bijection and Simplex Volume -/

section FlagCoordinates

private lemma measurableSet_nonnegOrthant (I : Type*) [Finite I] :
    MeasurableSet {x : I → ℝ | ∀ i, 0 ≤ x i} := by
  rw [show {x : I → ℝ | ∀ i, 0 ≤ x i} = ⋂ i : I, {x | 0 ≤ x i} by ext x; simp]
  exact MeasurableSet.iInter fun i ↦ measurableSet_Ici.preimage (measurable_pi_apply i)

private lemma piCongrLeft_const_apply {I J : Type*} (e : I ≃ J) (x : I → ℝ) (j : J) :
    MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e x j = x (e.symm j) := by
  conv_lhs => rw [← e.apply_symm_apply j]
  exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ ↦ ℝ) e x (e.symm j)

private lemma sum_flagSimplexMap_le (m : ℕ) (r : ℝ) (y : Fin m → ℝ) (k : Fin (m + 1)) :
    (∑ j : Fin (m + 1) with j.1 ≤ k.1, flagSimplexMap m r y j) =
      if h : k.1 < m then y ⟨k.1, h⟩ else r := by
  let u : ℕ → ℝ := fun t ↦ if t = 0 then 0 else if h : t - 1 < m then y ⟨t - 1, h⟩ else r
  have hterm : ∀ t (ht : t < m + 1), flagSimplexMap m r y ⟨t, ht⟩ = u (t + 1) - u t := by
    intro t ht; rw [flagSimplexMap_def]
    simp only [u, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    by_cases ht0 : t = 0
    · subst ht0; simp
    · simp [ht0, Nat.pos_of_ne_zero ht0, show t - 1 < m by omega]
  have hsum : (∑ j : Fin (m + 1) with j.1 ≤ k.1, flagSimplexMap m r y j) =
      ∑ t ∈ Finset.range (k.1 + 1), (u (t + 1) - u t) :=
    Finset.sum_bij (fun j _ ↦ j.1)
      (fun j hj ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2))
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun t ht ↦ ⟨⟨t, by have := Finset.mem_range.mp ht; omega⟩,
        Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)⟩, rfl⟩)
      (fun j _ ↦ hterm j.1 j.2)
  rw [hsum, Finset.sum_range_sub u (k.1 + 1)]; simp [u]

/-- The sum of all coordinates of `flagSimplexMap m r y` equals `r`. -/
theorem sum_flagSimplexMap (m : ℕ) (r : ℝ) (y : Fin m → ℝ) :
    ∑ j : Fin (m + 1), flagSimplexMap m r y j = r := by
  rw [show (Finset.univ : Finset (Fin (m + 1))) =
      Finset.univ.filter (fun j : Fin (m + 1) ↦ j.1 ≤ m) by
    ext j; simp [Nat.lt_succ_iff.mp j.2]]
  simpa using sum_flagSimplexMap_le m r y (Fin.last m)

/-- Flag-coordinate linear equivalence `((Fin m → ℝ) × ℝ) ≃ₗ[ℝ] (Fin (m + 1) → ℝ)` sending
`(y, r)` to `flagSimplexMap m r y`. -/
def flagLinearEquiv (m : ℕ) : ((Fin m → ℝ) × ℝ) ≃ₗ[ℝ] (Fin (m + 1) → ℝ) where
  toFun p := flagSimplexMap m p.2 p.1
  invFun x :=
    (fun i : Fin m ↦ ∑ j : Fin (m + 1) with j.1 ≤ i.1, x j, ∑ j : Fin (m + 1), x j)
  map_add' p q := by
    ext j; simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, flagSimplexMap_def]
    split_ifs <;> ring
  map_smul' c p := by
    ext j; simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply,
      flagSimplexMap_def]
    split_ifs <;> ring
  left_inv p := by
    ext i
    · simpa [i.2] using sum_flagSimplexMap_le m p.2 p.1 i.castSucc
    · exact sum_flagSimplexMap m p.2 p.1
  right_inv x := by
    ext j; dsimp only; rw [flagSimplexMap_def]
    let S : ℕ → ℝ := fun k ↦ ∑ i : Fin (m + 1) with i.1 < k, x i
    have h1 : (if h : j.1 < m then ∑ i : Fin (m + 1) with i.1 ≤ j.1, x i
        else ∑ i : Fin (m + 1), x i) = S (j.1 + 1) := by
      split_ifs with hlt
      · exact Finset.sum_congr (by ext i; simp) fun _ _ ↦ rfl
      · exact Finset.sum_congr (by
          ext i; simp only [Finset.mem_univ, Finset.mem_filter, true_and, true_iff]
          have := i.2; have := j.2; omega) fun _ _ ↦ rfl
    have h0 : (if h : 0 < j.1 then ∑ i : Fin (m + 1) with i.1 ≤ j.1 - 1, x i else 0) = S j.1 := by
      split_ifs with hpos
      · exact Finset.sum_congr
          (by ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
          fun _ _ ↦ rfl
      · exact (Finset.sum_eq_zero fun i hi ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; omega).symm
    rw [h1, h0]
    have hsub : Finset.univ.filter (fun i : Fin (m + 1) ↦ i.1 < j.1) ⊆
        Finset.univ.filter (fun i : Fin (m + 1) ↦ i.1 < j.1 + 1) := fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega
    have hsdiff : (Finset.univ.filter (fun i : Fin (m + 1) ↦ i.1 < j.1 + 1)) \
        (Finset.univ.filter (fun i : Fin (m + 1) ↦ i.1 < j.1)) = {j} := by
      ext i; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, Fin.ext_iff]; omega
    change (∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ i.1 < j.1 + 1), x i) -
        (∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ i.1 < j.1), x i) = x j
    rw [← Finset.sum_sdiff hsub, add_sub_cancel_right, hsdiff, Finset.sum_singleton]

@[simp]
theorem flagLinearEquiv_apply (m : ℕ) (p : (Fin m → ℝ) × ℝ) :
    flagLinearEquiv m p = flagSimplexMap m p.2 p.1 := by rfl

theorem flagLinearEquiv_symm_fst (m : ℕ) (x : Fin (m + 1) → ℝ) (i : Fin m) :
    ((flagLinearEquiv m).symm x).1 i = ∑ j : Fin (m + 1) with j.1 ≤ i.1, x j := by rfl

theorem flagLinearEquiv_symm_snd (m : ℕ) (x : Fin (m + 1) → ℝ) :
    ((flagLinearEquiv m).symm x).2 = ∑ j : Fin (m + 1), x j := by rfl

/-- Flag-coordinate linear automorphism on `Fin (m + 1) → ℝ`. -/
def flagEndoEquiv (m : ℕ) : (Fin (m + 1) → ℝ) ≃ₗ[ℝ] (Fin (m + 1) → ℝ) :=
  LinearEquiv.trans
    { toFun := fun z ↦ (fun i : Fin m ↦ z i.castSucc, z (Fin.last m))
      invFun := fun p j ↦ if h : j.1 < m then p.1 ⟨j.1, h⟩ else p.2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun z ↦ by
        ext j; by_cases h : j.1 < m
        · simp [h]
        · have hj : j = Fin.last m := Fin.ext (by have := j.2; simp only [Fin.val_last]; omega)
          simp [hj]
      right_inv := fun p ↦ by
        ext i
        · simp [i.2]
        · simp }
    (flagLinearEquiv m)

/-- The flag-coordinate linear automorphism has determinant `1`. -/
theorem det_flagEndoEquiv (m : ℕ) :
    LinearMap.det (flagEndoEquiv m : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ)) = 1 := by
  let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := fun i j ↦ if j ≤ i then 1 else 0
  have hdetM : M.det = 1 := by
    rw [Matrix.det_apply, Finset.sum_eq_single 1 _ (by simp)]
    · simp [M]
    · intro σ _ hσ
      have hex : ∃ i : Fin (m + 1), ¬ i ≤ σ i := by
        by_contra hall; push Not at hall
        have hsum_eq : ∑ i : Fin (m + 1), (σ i).1 = ∑ i : Fin (m + 1), i.1 :=
          Equiv.sum_comp σ (fun i : Fin (m + 1) ↦ i.1)
        apply hσ; ext i
        exact ((Finset.sum_eq_sum_iff_of_le (fun j _ ↦ Fin.le_def.mp (hall j))).mp hsum_eq.symm i
          (Finset.mem_univ i)).symm
      rcases hex with ⟨i, hi⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [M, hi]), smul_zero]
  have hsymm : ((flagEndoEquiv m).symm : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ)) =
      Matrix.toLin' M := by
    refine LinearMap.ext fun x ↦ funext fun i ↦ ?_
    change (if h : i.1 < m then ((flagLinearEquiv m).symm x).1 ⟨i.1, h⟩
        else ((flagLinearEquiv m).symm x).2) = ∑ j : Fin (m + 1), M i j * x j
    by_cases h : i.1 < m
    · simp only [h, ↓reduceDIte, flagLinearEquiv_symm_fst, M, ite_mul, one_mul, zero_mul,
        ← Finset.sum_filter, Fin.le_def]
    · simp only [h, ↓reduceDIte, flagLinearEquiv_symm_snd]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : j ≤ i := Fin.le_def.mpr (by have := j.2; have := i.2; omega)
      simp [M, hj]
  have hinv : LinearMap.det
      ((flagEndoEquiv m).symm : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ)) = 1 := by
    rw [hsymm, LinearMap.det_toLin', hdetM]
  have hmul : LinearMap.det (flagEndoEquiv m : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ)) *
      LinearMap.det ((flagEndoEquiv m).symm : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ)) = 1 := by
    rw [← LinearMap.det_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
      LinearEquiv.refl_toLinearMap, LinearMap.det_id]
  rw [hinv, mul_one] at hmul; exact hmul

/-- The flag-coordinate linear equivalence `flagLinearEquiv m` preserves Lebesgue measure. -/
theorem measurePreserving_flagLinearEquiv (m : ℕ) :
    MeasurePreserving (flagLinearEquiv m) volume volume := by
  have hmp_endo : MeasurePreserving (flagEndoEquiv m) volume volume := by
    refine ⟨(flagEndoEquiv m).toContinuousLinearMap.continuous.measurable, ?_⟩
    have hdet := det_flagEndoEquiv m
    have hmap := Real.map_linearMap_volume_pi_eq_smul_volume_pi
      (f := (flagEndoEquiv m : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ)))
      (by rw [hdet]; exact one_ne_zero)
    rw [hdet] at hmap; simpa using hmap
  have hcomp : ⇑(flagLinearEquiv m) = ⇑(flagEndoEquiv m) ∘
      (⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m)).symm ∘
        Prod.swap) := by
    funext p
    simp only [Function.comp_apply, flagLinearEquiv_apply, flagEndoEquiv, LinearEquiv.trans_apply,
      LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    congr 1
    · simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
    · ext i; simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
  rw [hcomp]
  exact hmp_endo.comp
    ((volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m)).symm.comp
      Measure.measurePreserving_swap)

/-- Characterization of when `flagLinearEquiv m (y, r)` lies in the positive-sum nonnegative
orthant. -/
theorem flagLinearEquiv_mem_posOrthant_iff (m : ℕ) (p : (Fin m → ℝ) × ℝ) :
    ((∀ j, 0 ≤ flagLinearEquiv m p j) ∧ 0 < ∑ j, flagLinearEquiv m p j) ↔
      0 < p.2 ∧ p.1 ∈ flagSimplexSet m p.2 := by
  rcases p with ⟨y, r⟩
  simp only [flagLinearEquiv_apply, sum_flagSimplexMap, mem_flagSimplexSet_iff]
  constructor
  · rintro ⟨hnn, hr⟩
    refine ⟨hr, fun i ↦ ⟨?_, ?_⟩, fun i j hij ↦ ?_⟩
    · have hi := sum_flagSimplexMap_le m r y i.castSucc
      simp only [Fin.val_castSucc, i.2, ↓reduceDIte] at hi
      rw [← hi]; exact Finset.sum_nonneg fun k _ ↦ hnn k
    · have hi := sum_flagSimplexMap_le m r y i.castSucc
      simp only [Fin.val_castSucc, i.2, ↓reduceDIte] at hi
      calc y i = ∑ k : Fin (m + 1) with k.1 ≤ i.1, flagSimplexMap m r y k := hi.symm
        _ ≤ ∑ k : Fin (m + 1), flagSimplexMap m r y k := Finset.sum_le_univ_sum_of_nonneg hnn
        _ = r := sum_flagSimplexMap m r y
    · have hi := sum_flagSimplexMap_le m r y i.castSucc
      have hj := sum_flagSimplexMap_le m r y j.castSucc
      simp only [Fin.val_castSucc, i.2, j.2, ↓reduceDIte] at hi hj
      rw [← hi, ← hj]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_) (fun k _ _ ↦ hnn k)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans (Finset.mem_filter.mp hk).2 hij⟩
  · rintro ⟨hr, hbd, hmono⟩
    refine ⟨fun j ↦ ?_, hr⟩
    rw [flagSimplexMap_def]
    split_ifs with h1 h0 h0
    · exact sub_nonneg.mpr (hmono (show (⟨j.1 - 1, _⟩ : Fin m) ≤ ⟨j.1, h1⟩ from by
        change j.1 - 1 ≤ j.1; omega))
    · simp [(hbd ⟨j.1, h1⟩).1]
    · exact sub_nonneg.mpr (hbd ⟨j.1 - 1, by omega⟩).2
    · linarith

/-- `flagLinearEquiv m` restricts bijectively from `{(y, r) | 0 < r ∧ y ∈ flagSimplexSet m r}` to
`{x | (∀ j, 0 ≤ x j) ∧ 0 < ∑ j, x j}`. -/
theorem bijOn_flagLinearEquiv (m : ℕ) :
    Set.BijOn (flagLinearEquiv m)
      {p : (Fin m → ℝ) × ℝ | 0 < p.2 ∧ p.1 ∈ flagSimplexSet m p.2}
      {x : Fin (m + 1) → ℝ | (∀ j, 0 ≤ x j) ∧ 0 < ∑ j, x j} := by
  refine ⟨fun p hp ↦ (flagLinearEquiv_mem_posOrthant_iff m p).mpr hp,
    (flagLinearEquiv m).injective.injOn, fun x hx ↦
    ⟨(flagLinearEquiv m).symm x, ?_, (flagLinearEquiv m).apply_symm_apply x⟩⟩
  change 0 < ((flagLinearEquiv m).symm x).2 ∧
    ((flagLinearEquiv m).symm x).1 ∈ flagSimplexSet m ((flagLinearEquiv m).symm x).2
  rw [← flagLinearEquiv_mem_posOrthant_iff, (flagLinearEquiv m).apply_symm_apply]
  exact hx

/-- Exact Lebesgue volume of the `m`-dimensional `r`-scaled flag simplex `flagSimplexSet m r`. -/
theorem volume_flagSimplexSet (m : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    volume (flagSimplexSet m r) = ENNReal.ofReal (r ^ m / (m.factorial : ℝ)) := by
  induction m generalizing r with
  | zero =>
    have huniv : flagSimplexSet 0 r = Set.univ := by
      ext y; simp only [mem_flagSimplexSet_iff, mem_univ, iff_true]
      exact ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
    rw [huniv, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, ENNReal.ofReal_one]
    simp [MeasureTheory.volume_pi]
  | succ m ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m)
    have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m)
    let T : Set (ℝ × (Fin m → ℝ)) := {p | p.1 ∈ Icc (0 : ℝ) r ∧ p.2 ∈ flagSimplexSet m p.1}
    have he1 : ∀ y, (e y).1 = y (Fin.last m) := fun _ ↦ rfl
    have he2 : ∀ y i, (e y).2 i = y i.castSucc := fun y i ↦ by
      change y ((Fin.last m).succAbove i) = y i.castSucc; rw [Fin.succAbove_last]
    have hpre : flagSimplexSet (m + 1) r = ⇑e ⁻¹' T := by
      ext y; simp only [mem_flagSimplexSet_iff, mem_preimage, mem_ofPred_eq, T, he1]
      constructor
      · rintro ⟨hbd, hmono⟩
        refine ⟨hbd (Fin.last m), fun i ↦ ?_, fun i j hij ↦ ?_⟩
        · rw [he2]; exact ⟨(hbd i.castSucc).1, hmono (Fin.le_last i.castSucc)⟩
        · rw [he2, he2]; exact hmono (Fin.castSucc_le_castSucc_iff.mpr hij)
      · rintro ⟨hlast, hbd, hmono⟩
        have hbd' : ∀ k : Fin m, 0 ≤ y k.castSucc ∧ y k.castSucc ≤ y (Fin.last m) :=
          fun k ↦ by simpa [he2] using hbd k
        refine ⟨fun i ↦ Fin.lastCases hlast
          (fun k ↦ ⟨(hbd' k).1, (hbd' k).2.trans hlast.2⟩) i, fun i j hij ↦ ?_⟩
        refine Fin.lastCases (motive := fun j ↦ i ≤ j → y i ≤ y j)
          (fun _ ↦ Fin.lastCases le_rfl (fun l ↦ (hbd' l).2) i) (fun k hik ↦ ?_) j hij
        have hi_lt : i.1 < m := lt_of_le_of_lt hik k.2
        have hi_eq : i = (⟨i.1, hi_lt⟩ : Fin m).castSucc := Fin.ext rfl
        rw [hi_eq]; simpa [he2] using hmono (show (⟨i.1, hi_lt⟩ : Fin m) ≤ k from hik)
    have hT_meas : MeasurableSet T :=
      e.image_preimage T ▸ hpre ▸
        e.measurableSet_image.mpr (measurableSet_flagSimplexSet (m + 1) r)
    rw [hpre, hmp.measure_preimage hT_meas.nullMeasurableSet, Measure.volume_eq_prod,
      Measure.prod_apply hT_meas]
    have hslice : ∀ t : ℝ, volume (Prod.mk t ⁻¹' T) =
        (Icc (0 : ℝ) r).indicator
          (fun t ↦ ENNReal.ofReal (t ^ m / (m.factorial : ℝ))) t := fun t ↦ by
      by_cases ht : t ∈ Icc (0 : ℝ) r
      · rw [show Prod.mk t ⁻¹' T = flagSimplexSet m t by ext y; simp [T, ht.1, ht.2],
          Set.indicator_of_mem ht, ih ht.1]
      · rw [show Prod.mk t ⁻¹' T = ∅ by
            ext y; simp only [mem_preimage, mem_empty_iff_false, iff_false]
            rintro ⟨h1, _⟩; exact ht h1,
          Set.indicator_of_notMem ht, measure_empty]
    simp_rw [hslice]
    rw [lintegral_indicator measurableSet_Icc, ← ofReal_integral_eq_lintegral_ofReal
      ((continuous_pow m).div_const _).continuousOn.integrableOn_Icc
      ((ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall fun t ht ↦
        div_nonneg (pow_nonneg ht.1 m) (Nat.cast_nonneg _))),
      MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hr,
      intervalIntegral.integral_div, integral_pow, zero_pow (Nat.succ_ne_zero m), sub_zero]
    congr 1; rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hfac, hm1]

/-- Total mass of `simplexMeasureFin (m + 1) r` for `r > 0`. -/
theorem simplexMeasureFin_univ (m : ℕ) {r : ℝ} (hr : 0 < r) :
    simplexMeasureFin (m + 1) r Set.univ = ENNReal.ofReal (r ^ m / (m.factorial : ℝ)) := by
  rw [simplexMeasureFin_succ, ite_eq_left_iff.mpr (fun h ↦ absurd hr h),
    Measure.map_apply (measurable_flagSimplexMap m r) MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply MeasurableSet.univ, univ_inter]
  exact volume_flagSimplexSet m hr.le

/-- `simplexMeasureFin k r` vanishes when `r ≤ 0`. -/
theorem simplexMeasureFin_eq_zero_of_nonpos (k : ℕ) {r : ℝ} (hr : r ≤ 0) :
    simplexMeasureFin k r = 0 := by
  cases k with
  | zero => exact simplexMeasureFin_zero r
  | succ m => rw [simplexMeasureFin_succ, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hr))]

private lemma simplexMeasure_eq_map_fin {I : Type*} [Fintype I] {m : ℕ}
    (hm : Fintype.card I = m + 1) (r : ℝ) :
    simplexMeasure I r = (simplexMeasureFin (m + 1) r).map
      (fun x i ↦ x (finCongr hm (Fintype.equivFin I i))) := by
  rw [simplexMeasure_def]
  have hcast : ∀ (k₁ k₂ : ℕ) (h : k₁ = k₂) (e : I ≃ Fin k₁),
      (simplexMeasureFin k₁ r).map (fun x i ↦ x (e i)) =
        (simplexMeasureFin k₂ r).map (fun x i ↦ x (finCongr h (e i))) := by
    rintro k₁ _ rfl e; rfl
  exact hcast (Fintype.card I) (m + 1) hm (Fintype.equivFin I)

/-- Total mass of `simplexMeasure I r` for `Nonempty I` and `r > 0`. -/
theorem simplexMeasure_univ (I : Type*) [Fintype I] [Nonempty I] {r : ℝ} (hr : 0 < r) :
    simplexMeasure I r Set.univ =
      ENNReal.ofReal (r ^ (Fintype.card I - 1) / ((Fintype.card I - 1).factorial : ℝ)) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α := I)).ne'
  rw [simplexMeasure_eq_map_fin hm r, show Fintype.card I - 1 = m by omega,
    Measure.map_apply (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _) MeasurableSet.univ,
    preimage_univ]
  exact simplexMeasureFin_univ m hr

theorem simplexMeasure_eq_zero_of_nonpos (I : Type*) [Fintype I] {r : ℝ} (hr : r ≤ 0) :
    simplexMeasure I r = 0 := by
  rw [simplexMeasure_def, simplexMeasureFin_eq_zero_of_nonpos _ hr, Measure.map_zero]

theorem simplexMeasure_empty (I : Type*) [Fintype I] [IsEmpty I] (r : ℝ) :
    simplexMeasure I r = 0 := by
  rw [simplexMeasure_def]
  have hcast : ∀ (k : ℕ) (h : k = 0) (e : I ≃ Fin k),
      (simplexMeasureFin k r).map (fun x i ↦ x (e i)) = 0 := by
    rintro _ rfl e; simp [simplexMeasureFin_zero]
  exact hcast (Fintype.card I) Fintype.card_eq_zero (Fintype.equivFin I)

/-- Support property of `simplexMeasureFin k r`: a.e. `x ≥ 0` and `∑ j, x j = r`. -/
theorem ae_simplexMeasureFin_mem (k : ℕ) (r : ℝ) :
    ∀ᵐ x ∂(simplexMeasureFin k r), (∀ j, 0 ≤ x j) ∧ ∑ j, x j = r := by
  cases k with
  | zero => simp [simplexMeasureFin_zero]
  | succ m =>
    rw [simplexMeasureFin_succ]; split_ifs with hr
    · have hmeas : MeasurableSet {x : Fin (m + 1) → ℝ | (∀ j, 0 ≤ x j) ∧ ∑ j, x j = r} :=
        (measurableSet_nonnegOrthant (Fin (m + 1))).inter ((measurableSet_singleton r).preimage
          (Finset.measurable_sum Finset.univ fun j _ ↦ measurable_pi_apply j))
      rw [ae_map_iff (measurable_flagSimplexMap m r).aemeasurable hmeas]
      filter_upwards [ae_restrict_mem (measurableSet_flagSimplexSet m r)] with y hy
      exact ⟨((flagLinearEquiv_mem_posOrthant_iff m (y, r)).mpr ⟨hr, hy⟩).1,
        sum_flagSimplexMap m r y⟩
    · simp

/-- Support property of `simplexMeasure I r`: a.e. `x ≥ 0` and `∑ i, x i = r`. -/
theorem ae_simplexMeasure_mem (I : Type*) [Fintype I] (r : ℝ) :
    ∀ᵐ x ∂(simplexMeasure I r), (∀ i, 0 ≤ x i) ∧ ∑ i, x i = r := by
  rw [simplexMeasure_def]
  have hφ : Measurable (fun x : Fin (Fintype.card I) → ℝ ↦
      fun i : I ↦ x (Fintype.equivFin I i)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _
  have hmeas : MeasurableSet {x : I → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = r} :=
    (measurableSet_nonnegOrthant I).inter ((measurableSet_singleton r).preimage
      (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i))
  rw [ae_map_iff hφ.aemeasurable hmeas]
  filter_upwards [ae_simplexMeasureFin_mem (Fintype.card I) r] with x hx
  exact ⟨fun i ↦ hx.1 (Fintype.equivFin I i), (Equiv.sum_comp (Fintype.equivFin I) x).trans hx.2⟩

/-- Coordinate bounds `0 ≤ x i ≤ r` hold a.e. under `simplexMeasure I r`. -/
theorem ae_simplexMeasure_bounds (I : Type*) [Fintype I] (r : ℝ) :
    ∀ᵐ x ∂(simplexMeasure I r), ∀ i, 0 ≤ x i ∧ x i ≤ r := by
  filter_upwards [ae_simplexMeasure_mem I r] with x hx i
  exact ⟨hx.1 i, hx.2 ▸ Finset.single_le_sum (fun j _ ↦ hx.1 j) (Finset.mem_univ i)⟩

/-- Scaling homogeneity of `simplexMeasureFin (m + 1)`. -/
theorem simplexMeasureFin_scale (m : ℕ) {c : ℝ} (hc : 0 < c) (r : ℝ) :
    simplexMeasureFin (m + 1) (c * r) =
      ENNReal.ofReal (c ^ m) • (simplexMeasureFin (m + 1) r).map (c • ·) := by
  by_cases hr : 0 < r
  · have hcr : 0 < c * r := mul_pos hc hr
    rw [simplexMeasureFin_succ, simplexMeasureFin_succ,
      ite_eq_left_iff.mpr (fun h ↦ absurd hcr h), ite_eq_left_iff.mpr (fun h ↦ absurd hr h),
      Measure.map_map (measurable_const_smul c) (measurable_flagSimplexMap m r)]
    have hcomm : (c • ·) ∘ flagSimplexMap m r = flagSimplexMap m (c * r) ∘ (c • ·) := by
      funext y j; simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, flagSimplexMap_def]
      split_ifs <;> ring
    rw [hcomm, ← Measure.map_map (measurable_flagSimplexMap m (c * r)) (measurable_const_smul c),
      ← Measure.map_smul (hf := (measurable_flagSimplexMap m (c * r)).aemeasurable)]
    congr 1; ext s hs
    rw [Measure.restrict_apply hs, smul_apply, smul_eq_mul,
      Measure.map_apply (measurable_const_smul c) hs,
      Measure.restrict_apply ((measurable_const_smul c) hs)]
    have hsmul_set : c • ((c • ·) ⁻¹' s ∩ flagSimplexSet m r) = s ∩ flagSimplexSet m (c * r) := by
      rw [← Set.image_smul]; ext y; constructor
      · rintro ⟨z, ⟨hzs, hzf⟩, rfl⟩
        rw [mem_flagSimplexSet_iff] at hzf
        exact ⟨hzs, mem_flagSimplexSet_iff.mpr ⟨fun i ↦ ⟨mul_nonneg hc.le (hzf.1 i).1,
          mul_le_mul_of_nonneg_left (hzf.1 i).2 hc.le⟩,
          fun i j hij ↦ mul_le_mul_of_nonneg_left (hzf.2 hij) hc.le⟩⟩
      · rintro ⟨hys, hyf⟩
        rw [mem_flagSimplexSet_iff] at hyf
        have hci : 0 ≤ c⁻¹ := inv_nonneg.mpr hc.le
        refine ⟨c⁻¹ • y, ⟨by simpa [smul_inv_smul₀ hc.ne'] using hys, mem_flagSimplexSet_iff.mpr
          ⟨fun i ↦ ⟨mul_nonneg hci (hyf.1 i).1, by
            simpa [inv_mul_cancel_left₀ hc.ne'] using mul_le_mul_of_nonneg_left (hyf.1 i).2 hci⟩,
          fun i j hij ↦ mul_le_mul_of_nonneg_left (hyf.2 hij) hci⟩⟩, smul_inv_smul₀ hc.ne' y⟩
    have hhaar := Measure.addHaar_smul_of_nonneg (μ := (volume : Measure (Fin m → ℝ)))
      hc.le ((c • ·) ⁻¹' s ∩ flagSimplexSet m r)
    rw [Module.finrank_fin_fun, hsmul_set] at hhaar; exact hhaar
  · have hcr : ¬ 0 < c * r := not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hc.le (not_lt.mp hr))
    rw [simplexMeasureFin_succ, simplexMeasureFin_succ,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hcr), ite_eq_right_iff.mpr (fun h ↦ absurd h hr),
      Measure.map_zero, smul_zero]

/-- Scaling homogeneity of `simplexMeasure I`. -/
theorem simplexMeasure_scale (I : Type*) [Fintype I] {c : ℝ} (hc : 0 < c) (r : ℝ) :
    simplexMeasure I (c * r) =
      ENNReal.ofReal (c ^ (Fintype.card I - 1)) • (simplexMeasure I r).map (c • ·) := by
  by_cases hI : Nonempty I
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α := I)).ne'
    let φ : (Fin (m + 1) → ℝ) → (I → ℝ) := fun x i ↦ x (finCongr hm (Fintype.equivFin I i))
    have hφ : Measurable φ := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _
    rw [simplexMeasure_eq_map_fin hm (c * r), simplexMeasure_eq_map_fin hm r,
      show Fintype.card I - 1 = m by omega, simplexMeasureFin_scale m hc r,
      Measure.map_smul (hf := hφ.aemeasurable)]
    congr 1
    change (Measure.map (c • ·) (simplexMeasureFin (m + 1) r)).map φ =
      ((simplexMeasureFin (m + 1) r).map φ).map (c • ·)
    rw [Measure.map_map hφ (measurable_const_smul c),
      Measure.map_map (measurable_const_smul c) hφ]
    rfl
  · have : IsEmpty I := not_nonempty_iff.mp hI
    simp [simplexMeasure_empty]

/-- Scaling formula for integrals against `simplexMeasure I`. -/
theorem integral_simplexMeasure_scale (I : Type*) [Fintype I] {c : ℝ} (hc : 0 < c) (r : ℝ)
    (f : (I → ℝ) →ᵇ ℝ) :
    ∫ x, f x ∂(simplexMeasure I (c * r)) =
      c ^ (Fintype.card I - 1) * ∫ x, f (c • x) ∂(simplexMeasure I r) := by
  rw [simplexMeasure_scale I hc r, integral_smul_measure,
    ENNReal.toReal_ofReal (pow_nonneg hc.le _), smul_eq_mul,
    integral_map (measurable_const_smul c).aemeasurable f.continuous.aestronglyMeasurable]

private lemma continuous_integral_simplexMeasure_smul (I : Type*) [Fintype I] (f : (I → ℝ) →ᵇ ℝ) :
    Continuous (fun r : ℝ ↦ ∫ x, f (r • x) ∂(simplexMeasure I 1)) :=
  continuous_of_dominated (bound := fun _ ↦ ‖f‖)
    (fun r ↦ (f.continuous.comp (continuous_const_smul r)).aestronglyMeasurable)
    (fun r ↦ Filter.Eventually.of_forall fun x ↦ f.norm_coe_le_norm (r • x))
    (integrable_const ‖f‖)
    (Filter.Eventually.of_forall fun _ ↦ f.continuous.comp (continuous_id.smul continuous_const))

/-- For any `f : (I → ℝ) →ᵇ ℝ`, `r ↦ ∫ x, f x ∂(simplexMeasure I r)` is continuous on `(0, ∞)`. -/
theorem continuousOn_integral_simplexMeasure (I : Type*) [Fintype I] (f : (I → ℝ) →ᵇ ℝ) :
    ContinuousOn (fun r : ℝ ↦ ∫ x, f x ∂(simplexMeasure I r)) (Ioi 0) :=
  ContinuousOn.congr
    (f := fun r : ℝ ↦ r ^ (Fintype.card I - 1) * ∫ x, f (r • x) ∂(simplexMeasure I 1))
    ((continuous_pow _).mul (continuous_integral_simplexMeasure_smul I f)).continuousOn
    fun r hr ↦ by simpa using integral_simplexMeasure_scale I hr 1 f

/-- For `|I| ≥ 2` and `f : (I → ℝ) →ᵇ ℝ`, `∫ x, f x ∂(simplexMeasure I r) → 0` as `r → 0⁺`. -/
theorem tendsto_integral_simplexMeasure_zero (I : Type*) [Fintype I] (hI : 2 ≤ Fintype.card I)
    (f : (I → ℝ) →ᵇ ℝ) :
    Tendsto (fun r : ℝ ↦ ∫ x, f x ∂(simplexMeasure I r)) (𝓝[>] 0) (𝓝 0) := by
  have hpow : Tendsto (fun r : ℝ ↦ r ^ (Fintype.card I - 1)) (𝓝[>] 0) (𝓝 0) := by
    simpa [zero_pow (show Fintype.card I - 1 ≠ 0 by omega)] using
      ((continuous_pow (Fintype.card I - 1)).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun r : ℝ ↦
      r ^ (Fintype.card I - 1) * ∫ x, f (r • x) ∂(simplexMeasure I 1)) (𝓝[>] 0) (𝓝 0) := by
    simpa using hpow.mul
      ((continuous_integral_simplexMeasure_smul I f).tendsto 0 |>.mono_left nhdsWithin_le_nhds)
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  simpa using (integral_simplexMeasure_scale I hr 1 f).symm

end FlagCoordinates

/-! ### Coarea Identity, Approximate Delta, and Permutation Invariance -/

section CoareaAndSymmetry

/-- Normalized box approximation to the Dirac delta `g_ε(r) = 1_{(|r| < ε)} / (2ε)`. -/
noncomputable def approxDelta (ε r : ℝ) : ℝ :=
  if |r| < ε then (2 * ε)⁻¹ else 0

theorem approxDelta_def : approxDelta = fun ε r ↦ if |r| < ε then (2 * ε)⁻¹ else 0 := by rfl

@[simp]
theorem approxDelta_apply (ε r : ℝ) :
    approxDelta ε r = if |r| < ε then (2 * ε)⁻¹ else 0 := by rfl

theorem approxDelta_nonneg {ε : ℝ} (hε : 0 ≤ ε) (r : ℝ) : 0 ≤ approxDelta ε r := by
  rw [approxDelta_apply]; split_ifs
  · exact inv_nonneg.mpr (by linarith)
  · exact le_rfl

theorem measurable_approxDelta (ε : ℝ) : Measurable (approxDelta ε) := by
  rw [show approxDelta ε = Set.indicator {r : ℝ | |r| < ε} (fun _ ↦ (2 * ε)⁻¹) by
    funext r; simp [approxDelta_apply, Set.indicator]]
  exact measurable_const.indicator (isOpen_lt continuous_abs continuous_const).measurableSet

/-- Normalization `∫ r, approxDelta ε r = 1` for `ε > 0`. -/
theorem integral_approxDelta {ε : ℝ} (hε : 0 < ε) : ∫ r : ℝ, approxDelta ε r = 1 := by
  rw [show approxDelta ε = Set.indicator (Ioo (-ε) ε) (fun _ ↦ (2 * ε)⁻¹) by
    funext r; simp only [approxDelta_apply, Set.indicator, mem_Ioo, abs_lt],
    integral_indicator measurableSet_Ioo, setIntegral_const, Measure.real_def,
    Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
  field_simp [hε.ne']; ring

/-- `ENNReal` coarea identity over the nonnegative orthant for `simplexMeasureFin`. -/
theorem lintegral_nonnegOrthant_eq_lintegral_simplexFin (m : ℕ)
    {F : (Fin (m + 1) → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x in {x : Fin (m + 1) → ℝ | ∀ j, 0 ≤ x j}, F x =
      ∫⁻ r in Ioi (0 : ℝ), ∫⁻ x, F x ∂(simplexMeasureFin (m + 1) r) := by
  have hdiff : {x : Fin (m + 1) → ℝ | ∀ j, 0 ≤ x j} =ᵐ[volume]
      {x : Fin (m + 1) → ℝ | (∀ j, 0 ≤ x j) ∧ 0 < ∑ j, x j} := by
    rw [ae_eq_set]
    have hempty : {x : Fin (m + 1) → ℝ | (∀ j, 0 ≤ x j) ∧ 0 < ∑ j, x j} \
        {x : Fin (m + 1) → ℝ | ∀ j, 0 ≤ x j} = ∅ := by
      ext x; simp only [Set.mem_sdiff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and,
        not_not]; exact fun h ↦ h.1
    refine ⟨measure_mono_null (fun x hx ↦ ?_) (by simp : volume {(0 : Fin (m + 1) → ℝ)} = 0),
      by rw [hempty, measure_empty]⟩
    simp only [Set.mem_sdiff, mem_ofPred_eq, not_and, not_lt, mem_singleton_iff] at hx ⊢
    have hsum0 : ∑ j, x j = 0 := le_antisymm (hx.2 hx.1) (Finset.sum_nonneg fun j _ ↦ hx.1 j)
    ext j
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ hx.1 k)).mp hsum0 j (Finset.mem_univ j)
  rw [setLIntegral_congr hdiff]
  let S : Set (Fin (m + 1) → ℝ) := {x | (∀ j, 0 ≤ x j) ∧ 0 < ∑ j, x j}
  let T : Set ((Fin m → ℝ) × ℝ) := {p | 0 < p.2 ∧ p.1 ∈ flagSimplexSet m p.2}
  have hS_meas : MeasurableSet S :=
    (measurableSet_nonnegOrthant (Fin (m + 1))).inter (measurableSet_Ioi.preimage
      (Finset.measurable_sum Finset.univ fun j _ ↦ measurable_pi_apply j))
  have hpre : ⇑(flagLinearEquiv m) ⁻¹' S = T := by
    ext p; exact flagLinearEquiv_mem_posOrthant_iff m p
  have hT_meas : MeasurableSet T :=
    hpre ▸ hS_meas.preimage (flagLinearEquiv m).toContinuousLinearMap.continuous.measurable
  have hFm : Measurable (fun p : (Fin m → ℝ) × ℝ ↦ F (flagLinearEquiv m p)) :=
    hF.comp (flagLinearEquiv m).toContinuousLinearMap.continuous.measurable
  rw [← (measurePreserving_flagLinearEquiv m).setLIntegral_comp_preimage_emb
    (flagLinearEquiv m).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    F S, hpre, ← lintegral_indicator hT_meas, Measure.volume_eq_prod,
    lintegral_prod_symm (f := T.indicator fun p ↦ F (flagLinearEquiv m p))
      (hFm.indicator hT_meas).aemeasurable,
    ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr fun r ↦ ?_
  by_cases hr : 0 < r
  · simp only [Set.indicator_of_mem (show r ∈ Ioi (0 : ℝ) from hr), simplexMeasureFin_succ, hr,
      ↓reduceIte]
    rw [lintegral_map hF (measurable_flagSimplexMap m r),
      ← lintegral_indicator (measurableSet_flagSimplexSet m r)]
    exact lintegral_congr fun y ↦ by by_cases hy : y ∈ flagSimplexSet m r <;> simp [T, hr, hy]
  · simp only [Set.indicator_of_notMem (show r ∉ Ioi (0 : ℝ) from hr)]
    have h0 : ∀ y : Fin m → ℝ, T.indicator (fun p ↦ F (flagSimplexMap m p.2 p.1)) (y, r) = 0 :=
      fun _ ↦ Set.indicator_of_notMem (fun (h : 0 < r ∧ _) ↦ hr h.1) _
    simp [h0]

/-- `ENNReal` coarea identity over the nonnegative orthant for `simplexMeasure I`. -/
theorem lintegral_nonnegOrthant_eq_lintegral_simplex (I : Type*) [Fintype I] [Nonempty I]
    {F : (I → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x in {x : I → ℝ | ∀ i, 0 ≤ x i}, F x =
      ∫⁻ r in Ioi (0 : ℝ), ∫⁻ x, F x ∂(simplexMeasure I r) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α := I)).ne'
  let e : Fin (m + 1) ≃ I := ((Fintype.equivFin I).trans (finCongr hm)).symm
  let φ : (Fin (m + 1) → ℝ) ≃ᵐ (I → ℝ) := MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e
  have hφ_apply : ∀ x i, φ x i = x (finCongr hm (Fintype.equivFin I i)) := fun x i ↦
    piCongrLeft_const_apply e x i
  have hpre : ⇑φ ⁻¹' {y : I → ℝ | ∀ i, 0 ≤ y i} = {x | ∀ j, 0 ≤ x j} := by
    ext x; simp only [mem_preimage, mem_ofPred_eq, hφ_apply]
    exact ⟨fun h j ↦ by simpa [e] using h (e j), fun h i ↦ h _⟩
  rw [← (volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) e).setLIntegral_comp_preimage_emb
    φ.measurableEmbedding F {y | ∀ i, 0 ≤ y i}, hpre,
    lintegral_nonnegOrthant_eq_lintegral_simplexFin m (F := fun x ↦ F (φ x))
      (hF.comp φ.measurable)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
  rw [simplexMeasure_eq_map_fin hm r,
    show (fun x : Fin (m + 1) → ℝ ↦ fun i : I ↦ x (finCongr hm (Fintype.equivFin I i))) = φ from
      funext fun x ↦ funext fun i ↦ (hφ_apply x i).symm,
    lintegral_map hF φ.measurable]

/-- Bochner coarea identity: integrating `g (∑ i, x i) * f x` over `[0, ∞)^I` reduces to
integrating `g r * ∫ x, f x ∂(simplexMeasure I r)` over `r ∈ (0, ∞)`. -/
theorem integral_nonnegOrthant_coarea (I : Type*) [Fintype I] [Nonempty I]
    {g : ℝ → ℝ} (hg : Measurable g)
    (hint : IntegrableOn (fun r : ℝ ↦ |g r| * r ^ (Fintype.card I - 1)) (Ioi 0) volume)
    (f : (I → ℝ) →ᵇ ℝ) :
    ∫ x in {x : I → ℝ | ∀ i, 0 ≤ x i}, g (∑ i, x i) * f x =
      ∫ r in Ioi (0 : ℝ), g r * ∫ x, f x ∂(simplexMeasure I r) := by
  let C : ℝ := ‖f‖ / ((Fintype.card I - 1).factorial : ℝ)
  have hmeas : Measurable (fun x : I → ℝ ↦ g (∑ i, x i) * f x) :=
    (hg.comp (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i)).mul
      f.continuous.measurable
  have hbound_r : ∀ {r : ℝ}, 0 < r →
      ∫⁻ x, ENNReal.ofReal |g (∑ i, x i) * f x| ∂(simplexMeasure I r) ≤
        ENNReal.ofReal (C * (|g r| * r ^ (Fintype.card I - 1))) := fun {r} hr ↦ by
    calc ∫⁻ x, ENNReal.ofReal |g (∑ i, x i) * f x| ∂(simplexMeasure I r)
        ≤ ∫⁻ _, ENNReal.ofReal (|g r| * ‖f‖) ∂(simplexMeasure I r) :=
          lintegral_mono_ae ((ae_simplexMeasure_mem I r).mono fun x hx ↦ by
            rw [hx.2, abs_mul]
            exact ENNReal.ofReal_le_ofReal
              (mul_le_mul_of_nonneg_left (f.norm_coe_le_norm x) (abs_nonneg _)))
      _ = ENNReal.ofReal (|g r| * ‖f‖) *
            ENNReal.ofReal (r ^ (Fintype.card I - 1) / ((Fintype.card I - 1).factorial : ℝ)) := by
          rw [lintegral_const, simplexMeasure_univ I hr]
      _ = ENNReal.ofReal (C * (|g r| * r ^ (Fintype.card I - 1))) := by
          rw [← ENNReal.ofReal_mul (mul_nonneg (abs_nonneg _) (norm_nonneg f))]
          congr 1; simp only [C]; ring
  have hC_meas : Measurable (fun r : ℝ ↦
      ENNReal.ofReal (C * (|g r| * r ^ (Fintype.card I - 1)))) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul
      ((continuous_abs.measurable.comp hg).mul (measurable_id.pow_const _)))
  have hintC_lt : ∫⁻ r in Ioi (0 : ℝ),
      ENNReal.ofReal (C * (|g r| * r ^ (Fintype.card I - 1))) < ⊤ := by
    have hfin := (hint.const_mul C).2
    rw [HasFiniteIntegral] at hfin
    refine lt_of_le_of_lt (lintegral_mono fun r ↦ ?_) hfin
    rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  have hInt : IntegrableOn (fun x : I → ℝ ↦ g (∑ i, x i) * f x) {x | ∀ i, 0 ≤ x i} volume := by
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    simp_rw [Real.eNorm_eq_ofReal_abs]
    rw [lintegral_nonnegOrthant_eq_lintegral_simplex I
      (F := fun x ↦ ENNReal.ofReal |g (∑ i, x i) * f x|)
      (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hmeas))]
    exact lt_of_le_of_lt (setLIntegral_mono_ae hC_meas.aemeasurable
      (Filter.Eventually.of_forall fun _ hr ↦ hbound_r hr)) hintC_lt
  have hpart : ∀ (s : ℝ), |s| = 1 →
      IntegrableOn (fun r ↦ (∫⁻ x, ENNReal.ofReal (s * (g r * f x)) ∂(simplexMeasure I r)).toReal)
        (Ioi 0) volume ∧
      (∫⁻ x in {x : I → ℝ | ∀ i, 0 ≤ x i}, ENNReal.ofReal (s * (g (∑ i, x i) * f x))).toReal =
        ∫ r in Ioi (0 : ℝ),
          (∫⁻ x, ENNReal.ofReal (s * (g r * f x)) ∂(simplexMeasure I r)).toReal := fun s hs ↦ by
    let φ : ℝ → ℝ≥0∞ := fun r ↦ ∫⁻ x, ENNReal.ofReal (s * (g r * f x)) ∂(simplexMeasure I r)
    have hφ_eq : ∀ {r : ℝ}, 0 < r → φ r = ENNReal.ofReal (r ^ (Fintype.card I - 1)) *
        ∫⁻ x, ENNReal.ofReal (s * (g r * f (r • x))) ∂(simplexMeasure I 1) := fun {r} hr ↦ by
      have hsc := simplexMeasure_scale I hr 1; rw [mul_one] at hsc
      change ∫⁻ x, ENNReal.ofReal (s * (g r * f x)) ∂(simplexMeasure I r) = _
      rw [hsc, lintegral_smul_measure,
        lintegral_map (f := fun x ↦ ENNReal.ofReal (s * (g r * f x)))
          (ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_const.mul
            f.continuous.measurable))) (measurable_const_smul r), smul_eq_mul]
    have hφ_meas : AEMeasurable φ (volume.restrict (Ioi (0 : ℝ))) :=
      ((ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).mul
        (Measurable.lintegral_prod_right' (ENNReal.measurable_ofReal.comp (measurable_const.mul
          ((hg.comp measurable_fst).mul
            (f.continuous.measurable.comp continuous_smul.measurable)))))
      ).aemeasurable.congr ((ae_restrict_iff' measurableSet_Ioi).mpr
        (Filter.Eventually.of_forall fun _ hr ↦ (hφ_eq hr).symm))
    have hφ_le : ∀ {r : ℝ}, 0 < r →
        φ r ≤ ENNReal.ofReal (C * (|g r| * r ^ (Fintype.card I - 1))) :=
      fun {r} hr ↦ le_trans (lintegral_mono_ae ((ae_simplexMeasure_mem I r).mono fun x hx ↦ by
        rw [hx.2]; exact ENNReal.ofReal_le_ofReal (by
          calc s * (g r * f x) ≤ |s * (g r * f x)| := le_abs_self _
            _ = |g r * f x| := by rw [abs_mul, hs, one_mul]))) (hbound_r hr)
    have hφ_int : IntegrableOn (fun r ↦ (φ r).toReal) (Ioi 0) volume := by
      refine ⟨hφ_meas.ennreal_toReal.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      exact lt_of_le_of_lt (setLIntegral_mono_ae hC_meas.aemeasurable
        (Filter.Eventually.of_forall fun r hr ↦ by
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hφ_le hr))]
          exact hφ_le hr)) hintC_lt
    refine ⟨hφ_int, ?_⟩
    rw [lintegral_nonnegOrthant_eq_lintegral_simplex I
      (F := fun x ↦ ENNReal.ofReal (s * (g (∑ i, x i) * f x)))
      (ENNReal.measurable_ofReal.comp (measurable_const.mul hmeas))]
    have hcongr : ∫⁻ r in Ioi (0 : ℝ),
        ∫⁻ x, ENNReal.ofReal (s * (g (∑ i, x i) * f x)) ∂(simplexMeasure I r) =
        ∫⁻ r in Ioi (0 : ℝ), φ r :=
      setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦
        lintegral_congr_ae ((ae_simplexMeasure_mem I r).mono fun x hx ↦ by simp only [hx.2])
    rw [hcongr, integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) hφ_int.1]
    congr 1
    exact setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦
      (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hφ_le hr))).symm
  obtain ⟨hpos_int, hpos_eq⟩ := hpart 1 (by simp)
  obtain ⟨hneg_int, hneg_eq⟩ := hpart (-1) (by simp)
  simp_rw [one_mul] at hpos_int hpos_eq
  simp_rw [neg_one_mul] at hneg_int hneg_eq
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hInt, hpos_eq, hneg_eq,
    ← integral_sub hpos_int hneg_int]
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
  rw [← integral_eq_lintegral_pos_part_sub_lintegral_neg_part
    ((f.integrable (simplexMeasure I r)).const_mul (g r)), integral_const_mul]

/-- Approximate-delta limit: smeared orthant integrals with `approxDelta ε (∑ i, x i - r)`
converge to `∫ x, f x ∂(simplexMeasure I r)` as `ε → 0⁺`. -/
theorem tendsto_approxDelta_simplexMeasure (I : Type*) [Fintype I] [Nonempty I]
    {r : ℝ} (hr : 0 < r) (f : (I → ℝ) →ᵇ ℝ) :
    Tendsto
      (fun ε : ℝ ↦ ∫ x in {x : I → ℝ | ∀ i, 0 ≤ x i}, approxDelta ε (∑ i, x i - r) * f x)
      (𝓝[>] 0) (𝓝 (∫ x, f x ∂(simplexMeasure I r))) := by
  let F : ℝ → ℝ := fun t ↦ ∫ x, f x ∂(simplexMeasure I t)
  rw [Metric.tendsto_nhds]; intro δ hδ
  rcases Metric.continuousAt_iff.mp
    ((continuousOn_integral_simplexMeasure I f).continuousAt (Ioi_mem_nhds hr))
    (δ / 2) (half_pos hδ) with ⟨η, hη, hη_bound⟩
  filter_upwards [Ioo_mem_nhdsGT (lt_min hr hη)] with ε hε
  have hε_pos : 0 < ε := hε.1
  have hε_lt_r : ε < r := lt_of_lt_of_le hε.2 (min_le_left r η)
  have hε_lt_η : ε < η := lt_of_lt_of_le hε.2 (min_le_right r η)
  have hsub_Ioi : Icc (r - ε) (r + ε) ⊆ Ioi (0 : ℝ) := fun t ht ↦ show 0 < t by linarith [ht.1]
  have hg_meas : Measurable (fun t : ℝ ↦ approxDelta ε (t - r)) :=
    (measurable_approxDelta ε).comp (measurable_id.sub_const r)
  have hg_int : IntegrableOn (fun t : ℝ ↦ |approxDelta ε (t - r)| * t ^ (Fintype.card I - 1))
      (Ioi 0) volume := by
    refine (((integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator
      measurableSet_Icc).integrableOn (s := Ioi (0 : ℝ))
      (f := (Icc (r - ε) (r + ε)).indicator
        (fun _ ↦ (2 * ε)⁻¹ * (r + ε) ^ (Fintype.card I - 1)))).mono'
      (((continuous_abs.measurable.comp hg_meas).mul
        (measurable_id.pow_const _)).aestronglyMeasurable)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun t ht ↦ ?_))
    by_cases hmem : t ∈ Icc (r - ε) (r + ε)
    · rw [Set.indicator_of_mem hmem, Real.norm_of_nonneg
        (mul_nonneg (abs_nonneg _) (pow_nonneg (le_of_lt ht) _))]
      refine mul_le_mul ?_ (pow_le_pow_left₀ (le_of_lt ht) hmem.2 _)
        (pow_nonneg (le_of_lt ht) _) (inv_nonneg.mpr (by linarith))
      rw [abs_of_nonneg (approxDelta_nonneg hε_pos.le _), approxDelta_apply]
      split_ifs <;> [exact le_rfl; exact inv_nonneg.mpr (by linarith)]
    · have hnot : ¬ |t - r| < ε := fun h ↦
        hmem ⟨by linarith [(abs_lt.mp h).1], by linarith [(abs_lt.mp h).2]⟩
      simp [Set.indicator_of_notMem hmem, approxDelta_apply, hnot]
  rw [integral_nonnegOrthant_coarea I hg_meas hg_int f]
  have hEq : ∫ t in Ioi (0 : ℝ), approxDelta ε (t - r) * F t =
      (2 * ε)⁻¹ * ∫ t in Ioo (r - ε) (r + ε), F t := by
    have h1 : ∀ t, approxDelta ε (t - r) * F t =
        (Ioo (r - ε) (r + ε)).indicator (fun t ↦ (2 * ε)⁻¹ * F t) t := fun t ↦ by
      by_cases ht : t ∈ Ioo (r - ε) (r + ε)
      · have habs : |t - r| < ε := abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
        simp [Set.indicator_of_mem ht, approxDelta_apply, habs]
      · have hnot : ¬ |t - r| < ε := fun h ↦
          ht ⟨by linarith [(abs_lt.mp h).1], by linarith [(abs_lt.mp h).2]⟩
        simp [Set.indicator_of_notMem ht, approxDelta_apply, hnot]
    simp_rw [h1]
    rw [setIntegral_indicator measurableSet_Ioo,
      inter_eq_right.mpr (Ioo_subset_Icc_self.trans hsub_Ioi), integral_const_mul]
  rw [hEq, Real.dist_eq]
  have hF_int : IntegrableOn F (Ioo (r - ε) (r + ε)) volume :=
    ((continuousOn_integral_simplexMeasure I f).mono hsub_Ioi).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  have hvol : volume.real (Ioo (r - ε) (r + ε)) = 2 * ε := by
    rw [Measure.real_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]; ring
  have hne : (2 * ε : ℝ) ≠ 0 := by linarith
  have hsub_eq : ((2 * ε)⁻¹ * ∫ t in Ioo (r - ε) (r + ε), F t) - F r =
      (2 * ε)⁻¹ * ∫ t in Ioo (r - ε) (r + ε), (F t - F r) := by
    rw [integral_sub hF_int (integrableOn_const (hs := measure_Ioo_lt_top.ne)), setIntegral_const,
      hvol, smul_eq_mul, mul_sub]; field_simp [hne]
  change |((2 * ε)⁻¹ * ∫ t in Ioo (r - ε) (r + ε), F t) - F r| < δ
  rw [hsub_eq, abs_mul, abs_of_nonneg (inv_nonneg.mpr (by linarith : (0 : ℝ) ≤ 2 * ε))]
  have hnorm_le : |∫ t in Ioo (r - ε) (r + ε), (F t - F r)| ≤ (δ / 2) * (2 * ε) := by
    have hle := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioo (r - ε) (r + ε))
      (hs := measure_Ioo_lt_top) (f := fun t ↦ F t - F r) (C := δ / 2) fun t ht ↦
        (hη_bound (show dist t r < η by
          rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)).le
    rw [Real.norm_eq_abs, hvol] at hle
    exact hle
  calc (2 * ε)⁻¹ * |∫ t in Ioo (r - ε) (r + ε), (F t - F r)|
      ≤ (2 * ε)⁻¹ * ((δ / 2) * (2 * ε)) :=
        mul_le_mul_of_nonneg_left hnorm_le (inv_nonneg.mpr (by linarith))
    _ = δ / 2 := by field_simp [hne]
    _ < δ := half_lt_self hδ

/-- Equivalence invariance of `simplexMeasure` under bijections `e : I ≃ J`. -/
theorem simplexMeasure_map_equiv {I J : Type*} [Fintype I] [Fintype J] (e : I ≃ J) (r : ℝ) :
    (simplexMeasure I r).map (fun x j ↦ x (e.symm j)) = simplexMeasure J r := by
  by_cases hI : Nonempty I
  · have : Nonempty J := ⟨e (Classical.arbitrary I)⟩
    by_cases hr : 0 < r
    · refine MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
      let ψ : (I → ℝ) ≃ᵐ (J → ℝ) := MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e
      have hψ_apply : ∀ x j, ψ x j = x (e.symm j) := fun x j ↦ piCongrLeft_const_apply e x j
      have hψ_cont : Continuous ψ :=
        continuous_pi fun j ↦ by simpa only [hψ_apply] using continuous_apply (e.symm j)
      rw [show (fun x : I → ℝ ↦ fun j : J ↦ x (e.symm j)) = ψ from
            funext fun x ↦ funext fun j ↦ (hψ_apply x j).symm,
        integral_map ψ.measurable.aemeasurable f.continuous.aestronglyMeasurable]
      let f' : (I → ℝ) →ᵇ ℝ := f.compContinuous ⟨ψ, hψ_cont⟩
      have hlimI := tendsto_approxDelta_simplexMeasure I hr f'
      have hlimJ := tendsto_approxDelta_simplexMeasure J hr f
      have hpre : ⇑ψ ⁻¹' {y : J → ℝ | ∀ j, 0 ≤ y j} = {x : I → ℝ | ∀ i, 0 ≤ x i} := by
        ext x; simp only [mem_preimage, mem_ofPred_eq, hψ_apply]
        exact ⟨fun h i ↦ by simpa using h (e i), fun h j ↦ h (e.symm j)⟩
      have heq_approx : ∀ ε : ℝ,
          ∫ x in {x : I → ℝ | ∀ i, 0 ≤ x i}, approxDelta ε (∑ i, x i - r) * f' x =
          ∫ y in {y : J → ℝ | ∀ j, 0 ≤ y j}, approxDelta ε (∑ j, y j - r) * f y := fun ε ↦ by
        rw [← (volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) e).setIntegral_preimage_emb
          ψ.measurableEmbedding (fun y ↦ approxDelta ε (∑ j, y j - r) * f y) {y | ∀ j, 0 ≤ y j},
          hpre]
        refine setIntegral_congr_fun (measurableSet_nonnegOrthant I) fun x _ ↦ ?_
        have hsum : ∑ j : J, ψ x j = ∑ i : I, x i := by
          simp_rw [hψ_apply]; exact Equiv.sum_comp e.symm x
        rw [hsum]; rfl
      simp_rw [heq_approx] at hlimI
      have : NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
      exact tendsto_nhds_unique hlimI hlimJ
    · rw [simplexMeasure_eq_zero_of_nonpos I (not_lt.mp hr),
        simplexMeasure_eq_zero_of_nonpos J (not_lt.mp hr), Measure.map_zero]
  · have : IsEmpty I := not_nonempty_iff.mp hI
    have : IsEmpty J := e.symm.isEmpty
    rw [simplexMeasure_empty I, simplexMeasure_empty J, Measure.map_zero]

/-- Permutation invariance of `simplexMeasure I r` under `Equiv.Perm I`. -/
theorem simplexMeasure_map_perm {I : Type*} [Fintype I] (σ : Equiv.Perm I) (r : ℝ) :
    (simplexMeasure I r).map (fun x i ↦ x (σ.symm i)) = simplexMeasure I r :=
  simplexMeasure_map_equiv σ r

end CoareaAndSymmetry

/-! ### Microcanonical Partition Function and Probability Measure -/

section PartitionFunction

private lemma measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) (A : Set α) : (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

private lemma microSignTerm_univ (n : ℕ) (σ : Fin n → Bool) {M N : ℝ} (h : (M, N) ∈ domainA) :
    microSignTerm n σ M N Set.univ =
      if (∃ i, σ i = true) ∧ (∃ i, σ i = false) then
        ENNReal.ofReal
          ((((N + M) / 2) ^ (Fintype.card (posSignIdx σ) - 1) /
              ((Fintype.card (posSignIdx σ) - 1).factorial : ℝ)) *
            (((N - M) / 2) ^ (Fintype.card (negSignIdx σ) - 1) /
              ((Fintype.card (negSignIdx σ) - 1).factorial : ℝ)))
      else 0 := by
  rw [microSignTerm_def]; split_ifs with hmix
  · have : Nonempty (posSignIdx σ) := let ⟨i, hi⟩ := hmix.1; ⟨⟨i, hi⟩⟩
    have : Nonempty (negSignIdx σ) := let ⟨i, hi⟩ := hmix.2; ⟨⟨i, hi⟩⟩
    rw [Measure.map_apply (measurable_combineSign σ) MeasurableSet.univ, preimage_univ,
      ← univ_prod_univ, Measure.prod_prod,
      simplexMeasure_univ _ (pos_add_div_two_of_mem_domainA h),
      simplexMeasure_univ _ (pos_sub_div_two_of_mem_domainA h),
      ← ENNReal.ofReal_mul (div_nonneg (pow_nonneg (pos_add_div_two_of_mem_domainA h).le _)
        (Nat.cast_nonneg _))]
  · simp

private lemma card_posSignIdx_add_negSignIdx (n : ℕ) (σ : Fin n → Bool) :
    Fintype.card (posSignIdx σ) + Fintype.card (negSignIdx σ) = n := by
  classical
  rw [Fintype.card_subtype, Fintype.card_subtype,
    show Finset.univ.filter (fun i : Fin n ↦ σ i = false) =
      Finset.univ.filter (fun i : Fin n ↦ ¬ σ i = true) by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true],
    Finset.card_filter_add_card_filter_not, Finset.card_fin]

private lemma card_sign_vectors_eq_choose (n k : ℕ) :
    (Finset.univ.filter fun σ : Fin n → Bool ↦ Fintype.card (posSignIdx σ) = k).card =
      Nat.choose n k := by
  classical
  let e : (Fin n → Bool) ≃ Finset (Fin n) :=
    { toFun := fun σ ↦ Finset.univ.filter fun i ↦ σ i = true
      invFun := fun s i ↦ decide (i ∈ s)
      left_inv := fun σ ↦ by ext i; simp
      right_inv := fun s ↦ by ext i; simp }
  calc (Finset.univ.filter fun σ : Fin n → Bool ↦ Fintype.card (posSignIdx σ) = k).card
      = (Finset.powersetCard k (Finset.univ : Finset (Fin n))).card := by
        refine Finset.card_bij (fun σ _ ↦ e σ) (fun σ hσ ↦ Finset.mem_powersetCard.mpr
            ⟨Finset.subset_univ _, by
              simpa [e, Fintype.card_subtype] using (Finset.mem_filter.mp hσ).2⟩)
          (fun _ _ _ _ h ↦ e.injective h) (fun s hs ↦ ?_)
        rw [Finset.mem_powersetCard] at hs
        refine ⟨e.symm s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply s⟩
        rw [Fintype.card_subtype]; simpa [e] using hs.2
    _ = Nat.choose n k := by rw [Finset.card_powersetCard, Finset.card_fin]

/-- Exact formula for `microPartitionFn n M N` for `2 ≤ n` and `(M, N) ∈ domainA`. -/
theorem microPartitionFn_eq_sum_of_mem_domainA_raw {n : ℕ} (hn : 2 ≤ n) {M N : ℝ}
    (h : (M, N) ∈ domainA) :
    microPartitionFn n M N =
      (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 (n - 1),
        (Nat.choose n k : ℝ) *
          (((N + M) / 2) ^ (k - 1) / ((k - 1).factorial : ℝ)) *
          (((N - M) / 2) ^ (n - k - 1) / ((n - k - 1).factorial : ℝ)) := by
  classical
  have hpos1 := pos_add_div_two_of_mem_domainA h
  have hpos2 := pos_sub_div_two_of_mem_domainA h
  rw [microPartitionFn_def, microMeasureRaw_of_mem_domainA h, smul_apply, smul_eq_mul,
    measure_finset_sum_apply, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_one,
    ENNReal.toReal_ofNat, ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
  congr 1
  let term : ℕ → ℝ := fun k ↦
    (((N + M) / 2) ^ (k - 1) / ((k - 1).factorial : ℝ)) *
      (((N - M) / 2) ^ (n - k - 1) / ((n - k - 1).factorial : ℝ))
  have hval : ∀ σ : Fin n → Bool, (microSignTerm n σ M N Set.univ).toReal =
      if Fintype.card (posSignIdx σ) ∈ Finset.Icc 1 (n - 1) then
        term (Fintype.card (posSignIdx σ))
      else 0 := fun σ ↦ by
    rw [microSignTerm_univ n σ h]
    have hsum_card := card_posSignIdx_add_negSignIdx n σ
    have hneg_eq : Fintype.card (negSignIdx σ) = n - Fintype.card (posSignIdx σ) := by omega
    have hiff : ((∃ i, σ i = true) ∧ (∃ i, σ i = false)) ↔
        Fintype.card (posSignIdx σ) ∈ Finset.Icc 1 (n - 1) := by
      rw [Finset.mem_Icc]
      constructor
      · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
        have hp : 0 < Fintype.card (posSignIdx σ) := Fintype.card_pos_iff.mpr ⟨⟨i, hi⟩⟩
        have hq : 0 < Fintype.card (negSignIdx σ) := Fintype.card_pos_iff.mpr ⟨⟨j, hj⟩⟩
        omega
      · rintro ⟨h1, h2⟩
        obtain ⟨⟨i, hi⟩⟩ :=
          Fintype.card_pos_iff.mp (show 0 < Fintype.card (posSignIdx σ) by omega)
        obtain ⟨⟨j, hj⟩⟩ :=
          Fintype.card_pos_iff.mp (show 0 < Fintype.card (negSignIdx σ) by omega)
        exact ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    by_cases hmix : (∃ i, σ i = true) ∧ (∃ i, σ i = false)
    · have hmem : Fintype.card (posSignIdx σ) ∈ Finset.Icc 1 (n - 1) := hiff.mp hmix
      simp only [hmix, hmem, ↓reduceIte, hneg_eq]
      exact ENNReal.toReal_ofReal (mul_nonneg
        (div_nonneg (pow_nonneg hpos1.le _) (Nat.cast_nonneg _))
        (div_nonneg (pow_nonneg hpos2.le _) (Nat.cast_nonneg _)))
    · have hmem : Fintype.card (posSignIdx σ) ∉ Finset.Icc 1 (n - 1) :=
        fun hm ↦ hmix (hiff.mpr hm)
      simp [hmix, hmem]
  simp_rw [hval, ← Finset.sum_filter]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : Fin n → Bool ↦ Fintype.card (posSignIdx σ))
    (t := Finset.Icc 1 (n - 1)) (fun _ hσ ↦ (Finset.mem_filter.mp hσ).2)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hfilt : (Finset.univ.filter
      (fun σ : Fin n → Bool ↦ Fintype.card (posSignIdx σ) ∈ Finset.Icc 1 (n - 1))).filter
      (fun σ ↦ Fintype.card (posSignIdx σ) = k) =
      Finset.univ.filter (fun σ : Fin n → Bool ↦ Fintype.card (posSignIdx σ) = k) := by
    ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    rintro rfl; exact hk
  rw [hfilt, Finset.sum_congr rfl (fun σ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2]),
    Finset.sum_const, card_sign_vectors_eq_choose n k, nsmul_eq_mul]
  simp only [term]; ring

private lemma mul_mem_domainA {m ρ c : ℝ} (h : (m, ρ) ∈ domainA) (hc : 0 < c) :
    (m * c, ρ * c) ∈ domainA := by
  rw [mem_domainA_iff] at h ⊢
  exact ⟨mul_pos h.1 hc, by rw [abs_mul, abs_of_pos hc]; exact mul_lt_mul_of_pos_right h.2 hc⟩

/-- Exact microcanonical partition function `Z_n(mn, ρn)` on `domainA`. -/
theorem microPartitionFn_eq_sum_of_mem_domainA {n : ℕ} (hn : 2 ≤ n) {m ρ : ℝ}
    (h : (m, ρ) ∈ domainA) :
    microPartitionFn n (m * n) (ρ * n) =
      (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 (n - 1),
        (Nat.choose n k : ℝ) *
          (((ρ * n + m * n) / 2) ^ (k - 1) / ((k - 1).factorial : ℝ)) *
          (((ρ * n - m * n) / 2) ^ (n - k - 1) / ((n - k - 1).factorial : ℝ)) :=
  microPartitionFn_eq_sum_of_mem_domainA_raw hn
    (mul_mem_domainA h (Nat.cast_pos.mpr (by omega)))

/-- Strict positivity of `microPartitionFn n (m * n) (ρ * n)` on `domainA` for `2 ≤ n`. -/
theorem microPartitionFn_pos_of_mem_domainA {n : ℕ} (hn : 2 ≤ n) {m ρ : ℝ}
    (h : (m, ρ) ∈ domainA) :
    0 < microPartitionFn n (m * n) (ρ * n) := by
  rw [microPartitionFn_eq_sum_of_mem_domainA hn h]
  have hscaled := mul_mem_domainA h (Nat.cast_pos.mpr (by omega : 0 < n))
  have h1 := pos_add_div_two_of_mem_domainA hscaled
  have h2 := pos_sub_div_two_of_mem_domainA hscaled
  refine mul_pos (by norm_num) (Finset.sum_pos' (fun k _ ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (div_nonneg (pow_nonneg h1.le _) (Nat.cast_nonneg _)))
      (div_nonneg (pow_nonneg h2.le _) (Nat.cast_nonneg _)))
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩,
      mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
        (div_pos (pow_pos h1 _) (Nat.cast_pos.mpr (Nat.factorial_pos _))))
        (div_pos (pow_pos h2 _) (Nat.cast_pos.mpr (Nat.factorial_pos _)))⟩)

/-- Boundary partition function formula `Z_n(mn, ρn) = (ρn)^{n-1} / (n-1)!`. -/
theorem microPartitionFn_boundary {n : ℕ} (hn : 1 ≤ n) {m ρ : ℝ} (hρ : 0 < ρ)
    (hm : |m| = ρ) :
    microPartitionFn n (m * n) (ρ * n) = (ρ * n) ^ (n - 1) / ((n - 1).factorial : ℝ) := by
  have hn_pos : 0 < n := by omega
  have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
  have hρn : 0 < ρ * n := mul_pos hρ (Nat.cast_pos.mpr hn_pos)
  have hneg : Measurable (fun x : Fin n → ℝ ↦ fun i ↦ -x i) :=
    measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i).neg
  rw [microPartitionFn_def]
  rcases eq_or_eq_neg_of_abs_eq hm with rfl | rfl
  · rw [microMeasureRaw_of_eq hn_pos hρn, simplexMeasure_univ (Fin n) hρn, Fintype.card_fin,
      ENNReal.toReal_ofReal (div_nonneg (pow_nonneg hρn.le _) (Nat.cast_nonneg _))]
  · rw [neg_mul, microMeasureRaw_of_neg hn_pos hρn, Measure.map_apply hneg MeasurableSet.univ,
      preimage_univ, simplexMeasure_univ (Fin n) hρn, Fintype.card_fin,
      ENNReal.toReal_ofReal (div_nonneg (pow_nonneg hρn.le _) (Nat.cast_nonneg _))]

/-- Homogeneity `Z_n(cM, cN) = c^{n-2} Z_n(M, N)` for `c > 0`, `2 ≤ n`, `(M, N) ∈ domainA`. -/
theorem microPartitionFn_smul {n : ℕ} (hn : 2 ≤ n) {c M N : ℝ} (hc : 0 < c)
    (h : (M, N) ∈ domainA) :
    microPartitionFn n (c * M) (c * N) = c ^ (n - 2) * microPartitionFn n M N := by
  have hcMN : (c * M, c * N) ∈ domainA := by simpa [mul_comm] using mul_mem_domainA h hc
  rw [microPartitionFn_eq_sum_of_mem_domainA_raw hn hcMN,
    microPartitionFn_eq_sum_of_mem_domainA_raw hn h, mul_left_comm (c ^ (n - 2)) (1 / 2 : ℝ)]
  congr 1; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  have hexp : (k - 1) + (n - k - 1) = n - 2 := by omega
  have h1 : (c * N + c * M) / 2 = c * ((N + M) / 2) := by ring
  have h2 : (c * N - c * M) / 2 = c * ((N - M) / 2) := by ring
  rw [h1, h2, mul_pow, mul_pow]
  calc (Nat.choose n k : ℝ) *
        (c ^ (k - 1) * ((N + M) / 2) ^ (k - 1) / ((k - 1).factorial : ℝ)) *
        (c ^ (n - k - 1) * ((N - M) / 2) ^ (n - k - 1) / ((n - k - 1).factorial : ℝ))
      = (c ^ (k - 1) * c ^ (n - k - 1)) *
          ((Nat.choose n k : ℝ) * (((N + M) / 2) ^ (k - 1) / ((k - 1).factorial : ℝ)) *
            (((N - M) / 2) ^ (n - k - 1) / ((n - k - 1).factorial : ℝ))) := by ring
    _ = c ^ (n - 2) * ((Nat.choose n k : ℝ) *
          (((N + M) / 2) ^ (k - 1) / ((k - 1).factorial : ℝ)) *
          (((N - M) / 2) ^ (n - k - 1) / ((n - k - 1).factorial : ℝ))) := by
        rw [← pow_add, hexp]

/-- `microProb n m ρ` is a probability measure whenever `(m, ρ) ∈ 𝒜̄ \ {0}` and `2 ≤ n` (or
`1 ≤ n` on the boundary `|m| = ρ`). -/
theorem isProbabilityMeasure_microProb {n : ℕ} {m ρ : ℝ} (hρ : 0 < ρ) (hm : |m| ≤ ρ)
    (hn : 2 ≤ n ∨ (1 ≤ n ∧ |m| = ρ)) :
    IsProbabilityMeasure (microProb n m ρ) := by
  have hZpos : 0 < microPartitionFn n (m * n) (ρ * n) := by
    rcases eq_or_lt_of_le hm with heq | hlt
    · have hn1 : 1 ≤ n := by rcases hn with h2 | ⟨h1, _⟩ <;> omega
      rw [microPartitionFn_boundary hn1 hρ heq]
      exact div_pos (pow_pos (mul_pos hρ (Nat.cast_pos.mpr (by omega))) _)
        (Nat.cast_pos.mpr (Nat.factorial_pos _))
    · have hn2 : 2 ≤ n := by
        rcases hn with h2 | ⟨_, heq⟩
        · exact h2
        · linarith
      exact microPartitionFn_pos_of_mem_domainA hn2 (mem_domainA_iff.mpr ⟨hρ, hlt⟩)
  have hne0 : microMeasureRaw n (m * n) (ρ * n) Set.univ ≠ 0 := fun h0 ↦ by
    rw [microPartitionFn_def, h0, ENNReal.toReal_zero] at hZpos; exact lt_irrefl 0 hZpos
  refine ⟨?_⟩
  rw [microProb_def, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hρ, hm, hn⟩ h), smul_apply,
    smul_eq_mul, ENNReal.inv_mul_cancel hne0 (measure_ne_top _ _)]

private lemma sum_split_sign {n : ℕ} (σ : Fin n → Bool) (f : Fin n → ℝ) :
    (∑ i : Fin n, f i) = (∑ i : posSignIdx σ, f i.1) + ∑ i : negSignIdx σ, f i.1 := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ σ i = true) f]
  congr 1
  · exact Finset.sum_bij (fun i hi ↦ ⟨i, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun i _ ↦ ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩) (fun _ _ ↦ rfl)
  · exact Finset.sum_bij (fun i hi ↦ ⟨i, Bool.eq_false_iff.mpr (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun i _ ↦ ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_false_iff.mp i.2⟩, rfl⟩)
      (fun _ _ ↦ rfl)

/-- Under `microMeasureRaw n M N`, a.e. configuration has magnetization `M` and particle number
`N`. -/
theorem ae_microMeasureRaw_macrostates {n : ℕ} {M N : ℝ}
    (h : (M, N) ∈ domainA ∨ (1 ≤ n ∧ 0 < N ∧ |M| = N)) :
    ∀ᵐ x ∂(microMeasureRaw n M N), magnetization n x = M ∧ particleNumber n x = N := by
  have hmeas : MeasurableSet {x : Fin n → ℝ | magnetization n x = M ∧ particleNumber n x = N} :=
    ((measurableSet_singleton M).preimage (measurable_magnetization n)).inter
      ((measurableSet_singleton N).preimage (measurable_particleNumber n))
  rcases h with hA | ⟨hn1, hN, hMN⟩
  · rw [microMeasureRaw_of_mem_domainA hA, ae_iff, smul_apply, smul_eq_mul,
      measure_finset_sum_apply]
    have hterm : ∀ σ : Fin n → Bool,
        microSignTerm n σ M N {x | ¬ (magnetization n x = M ∧ particleNumber n x = N)} = 0 := by
      intro σ; rw [← ae_iff, microSignTerm_def]; split_ifs with hmix
      · rw [ae_map_iff (measurable_combineSign σ).aemeasurable hmeas]
        have h1ae := (Measure.quasiMeasurePreserving_fst
          (μ := simplexMeasure (posSignIdx σ) ((N + M) / 2))
          (ν := simplexMeasure (negSignIdx σ) ((N - M) / 2))).ae
          (ae_simplexMeasure_mem (posSignIdx σ) ((N + M) / 2))
        have h2ae := (Measure.quasiMeasurePreserving_snd
          (μ := simplexMeasure (posSignIdx σ) ((N + M) / 2))
          (ν := simplexMeasure (negSignIdx σ) ((N - M) / 2))).ae
          (ae_simplexMeasure_mem (negSignIdx σ) ((N - M) / 2))
        filter_upwards [h1ae, h2ae] with xy h1 h2
        refine ⟨?_, ?_⟩
        · rw [magnetization_def, sum_split_sign σ]
          have hs1 : ∑ i : posSignIdx σ, combineSign σ xy i.1 = ∑ i, xy.1 i :=
            Finset.sum_congr rfl fun i _ ↦ by simp [combineSign_apply, i.2]
          have hs2 : ∑ i : negSignIdx σ, combineSign σ xy i.1 = -(∑ i, xy.2 i) := by
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ by
              simp [combineSign_apply, Bool.eq_false_iff.mp i.2]
          rw [hs1, hs2, h1.2, h2.2]; ring
        · rw [particleNumber_def, sum_split_sign σ]
          have hs1 : ∑ i : posSignIdx σ, |combineSign σ xy i.1| = ∑ i, xy.1 i :=
            Finset.sum_congr rfl fun i _ ↦ by
              simp [combineSign_apply, i.2, abs_of_nonneg (h1.1 i)]
          have hs2 : ∑ i : negSignIdx σ, |combineSign σ xy i.1| = ∑ i, xy.2 i :=
            Finset.sum_congr rfl fun i _ ↦ by
              simp [combineSign_apply, Bool.eq_false_iff.mp i.2, abs_of_nonneg (h2.1 i)]
          rw [hs1, hs2, h1.2, h2.2]; ring
      · simp
    rw [Finset.sum_eq_zero (fun σ _ ↦ hterm σ), mul_zero]
  · have hn_pos : 0 < n := by omega
    have hneg : Measurable (fun x : Fin n → ℝ ↦ fun i ↦ -x i) :=
      measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i).neg
    rcases eq_or_eq_neg_of_abs_eq hMN with rfl | rfl
    · rw [microMeasureRaw_of_eq hn_pos hN]
      filter_upwards [ae_simplexMeasure_mem (Fin n) M] with x hx
      refine ⟨by rw [magnetization_def]; exact hx.2, ?_⟩
      rw [particleNumber_def]
      exact (Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (hx.1 i)).trans hx.2
    · rw [microMeasureRaw_of_neg hn_pos hN, ae_map_iff hneg.aemeasurable hmeas]
      filter_upwards [ae_simplexMeasure_mem (Fin n) N] with x hx
      refine ⟨by rw [magnetization_def, Finset.sum_neg_distrib, hx.2], ?_⟩
      rw [particleNumber_def]
      exact (Finset.sum_congr rfl fun i _ ↦ by rw [abs_neg, abs_of_nonneg (hx.1 i)]).trans hx.2

/-- Under `microProb n m ρ`, a.e. configuration has magnetization `m * n` and particle number
`ρ * n`. -/
theorem ae_microProb_macrostates {n : ℕ} {m ρ : ℝ} (hρ : 0 < ρ) (hm : |m| ≤ ρ)
    (hn : 2 ≤ n ∨ (1 ≤ n ∧ |m| = ρ)) :
    ∀ᵐ x ∂(microProb n m ρ),
      magnetization n x = m * n ∧ particleNumber n x = ρ * n := by
  rw [microProb_def, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hρ, hm, hn⟩ h)]
  have hn1 : 1 ≤ n := by rcases hn with h2 | ⟨h1, _⟩ <;> omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hcond : (m * n, ρ * n) ∈ domainA ∨ (1 ≤ n ∧ 0 < ρ * n ∧ |m * n| = ρ * n) := by
    rcases eq_or_lt_of_le hm with heq | hlt
    · exact Or.inr ⟨hn1, mul_pos hρ hn_pos, by rw [abs_mul, abs_of_pos hn_pos, heq]⟩
    · exact Or.inl (mul_mem_domainA (mem_domainA_iff.mpr ⟨hρ, hlt⟩) hn_pos)
  exact Measure.ae_smul_measure (ae_microMeasureRaw_macrostates hcond) _

end PartitionFunction

/-! ### Boundary Sign Counterexample at `M = -N` -/

section BoundaryCounterexample

/-- Boundary sign counterexample: at the negative boundary `M = -N` (`N > 0`, `n ≥ 1`), the
unnegated simplex measure `S_n(N)` has a.e. magnetization `+N ≠ -N` and integral
`N * (N^{n-1} / (n-1)!) ≠ -N * (N^{n-1} / (n-1)!)`, whereas `microMeasureRaw n (-N) N` has a.e.
magnetization `-N`, particle number `N`, and integral `-N * (N^{n-1} / (n-1)!)`. -/
theorem literal_boundary_measure_wrong_magnetization {n : ℕ} (hn : 1 ≤ n) {N : ℝ} (hN : 0 < N) :
    (∫ x, magnetization n x ∂(simplexMeasure (Fin n) N) =
        N * (N ^ (n - 1) / ((n - 1).factorial : ℝ))) ∧
      (∫ x, magnetization n x ∂(simplexMeasure (Fin n) N) ≠
        -N * (N ^ (n - 1) / ((n - 1).factorial : ℝ))) ∧
      (∀ᵐ x ∂(simplexMeasure (Fin n) N), magnetization n x = N ∧ magnetization n x ≠ -N) ∧
      (∀ᵐ x ∂(microMeasureRaw n (-N) N), magnetization n x = -N ∧ particleNumber n x = N) ∧
      (∫ x, magnetization n x ∂(microMeasureRaw n (-N) N) =
        -N * (N ^ (n - 1) / ((n - 1).factorial : ℝ))) := by
  have hn_pos : 0 < n := by omega
  have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
  have hneg : Measurable (fun x : Fin n → ℝ ↦ fun i ↦ -x i) :=
    measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i).neg
  have hmass : (simplexMeasure (Fin n) N Set.univ).toReal =
      N ^ (n - 1) / ((n - 1).factorial : ℝ) := by
    rw [simplexMeasure_univ (Fin n) hN, Fintype.card_fin,
      ENNReal.toReal_ofReal (div_nonneg (pow_nonneg hN.le _) (Nat.cast_nonneg _))]
  have hae_pos : ∀ᵐ x ∂(simplexMeasure (Fin n) N),
      magnetization n x = N ∧ magnetization n x ≠ -N := by
    filter_upwards [ae_simplexMeasure_mem (Fin n) N] with x hx
    rw [magnetization_def]; exact ⟨hx.2, by rw [hx.2]; linarith⟩
  have hint_pos : ∫ x, magnetization n x ∂(simplexMeasure (Fin n) N) =
      N * (N ^ (n - 1) / ((n - 1).factorial : ℝ)) := by
    rw [integral_congr_ae (hae_pos.mono fun _ h ↦ h.1), integral_const, smul_eq_mul,
      Measure.real_def, hmass, mul_comm]
  have hne : ∫ x, magnetization n x ∂(simplexMeasure (Fin n) N) ≠
      -N * (N ^ (n - 1) / ((n - 1).factorial : ℝ)) := by
    rw [hint_pos]
    have hprod_pos : 0 < N * (N ^ (n - 1) / ((n - 1).factorial : ℝ)) :=
      mul_pos hN (div_pos (pow_pos hN _) (Nat.cast_pos.mpr (Nat.factorial_pos _)))
    linarith
  have hae_neg : ∀ᵐ x ∂(microMeasureRaw n (-N) N),
      magnetization n x = -N ∧ particleNumber n x = N :=
    ae_microMeasureRaw_macrostates (Or.inr ⟨hn, hN, by rw [abs_neg, abs_of_pos hN]⟩)
  have hint_neg : ∫ x, magnetization n x ∂(microMeasureRaw n (-N) N) =
      -N * (N ^ (n - 1) / ((n - 1).factorial : ℝ)) := by
    rw [integral_congr_ae (hae_neg.mono fun _ h ↦ h.1), integral_const, smul_eq_mul,
      Measure.real_def, microMeasureRaw_of_neg hn_pos hN,
      Measure.map_apply hneg MeasurableSet.univ, preimage_univ, hmass, mul_comm]
  exact ⟨hint_pos, hne, hae_pos, hae_neg, hint_neg⟩

end BoundaryCounterexample

end Papers.arxiv_2310_02899

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Y. Wang, "Prime Hasse principles via
   Diophantine second moments", arXiv:2304.08674, https://arxiv.org/abs/2304.08674, DOI:
   https://doi.org/10.56994/JAMR.003.001.001. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_08674.ArchimedeanMoments
public import Papers.arxiv_2304_08674.NonArchimedeanTruncation
public import Papers.arxiv_2304_08674.NonnegCubesUpperBound

import Mathlib.Data.Fintype.Perm
import TauCeti.NumberTheory.ArithmeticFunction.DivisorBounds

/-!
# Variance Estimates over Integers and Primes (§2.3 and §4.2)

Formalization of Subsection 2.3 ("Final calculations") and the qualitative $d = 1$ variance bound
from Section 4 of Victor Y. Wang, *Prime Hasse principles via Diophantine second moments*
(`arXiv:2304.08674v1`, `main.tex`, lines 1032--1196 and 2013--2023),
under standard Lean axioms.

## Main declarations and source correspondence

* `Papers.arxiv_2304_08674.exists_pos_abs_approxVariance_sub_le` — Theorem 2.13
  (`\label{THM:unconditional-variance-evalulation-over-integers}`, `main.tex:1037--1096`).
* `Papers.arxiv_2304_08674.exists_pos_abs_sixCubesSpecialCount_tensorSquareWeight_sub_le` —
  special-point calculation (`main.tex:1141--1146`).
* `Papers.arxiv_2304_08674.exists_pos_sum_coprime_sq_le` — Theorem 2.14
  (`\label{THM:conditional-variance-evalulation-over-primes}`, `main.tex:1111--1196`).
* `Papers.arxiv_2304_08674.exists_inv_cube_mul_approxVariance_one_le_of_soft` — qualitative
  $d = 1$ variance bound under soft HLH (`main.tex:2013--2023`).

## Formalization Notes

None.
-/

public section

open Diophantine Filter Finset Function
open scoped BigOperators ContDiff Topology

namespace Papers.arxiv_2304_08674

/-! ### 1. Support, Box, and Congruence-Class Decomposition Helpers -/

private lemma isAnnularSupportBound_tensorSquareWeight {ν : (Fin 3 → ℝ) → ℝ} {B : ℕ}
    (hB : IsAnnularSupportBound ν B) :
    IsAnnularSupportBound (tensorSquareWeight ν) B := by
  have hB' := isAnnularSupportBound_iff.mp hB
  refine isAnnularSupportBound_iff.mpr ⟨hB'.1, fun x hx ↦ ?_⟩
  obtain ⟨hx1, hx2⟩ := tsupport_tensorSquareWeight_subset ν hx
  refine ⟨(hB'.2 _ hx1).1.trans ((pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun i ↦ by
    simpa only [firstThree_apply] using norm_le_pi_norm x (Fin.castAdd 3 i)),
    (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).mpr fun r ↦
      Fin.addCases (m := 3) (n := 3) (motive := fun r ↦ ‖x r‖ ≤ (B : ℝ))
        (fun i ↦ (show ‖x (Fin.castAdd 3 i)‖ ≤ ‖firstThree x‖ by
          simpa only [firstThree_apply] using norm_le_pi_norm (firstThree x) i).trans
            (hB'.2 _ hx1).2)
        (fun k ↦ by
          simp only [Fin.natAdd_eq_addNat]
          exact (show ‖x (k.addNat 3)‖ ≤ ‖lastThree x‖ by
            simpa only [lastThree_apply] using norm_le_pi_norm (lastThree x) k).trans
              (hB'.2 _ hx2).2) r⟩

private lemma weight_div_eq_zero_of_notMem_box {ν : (Fin 3 → ℝ) → ℝ} {B X : ℕ}
    (hB : IsAnnularSupportBound ν B) (hX : 1 ≤ X) {y : Fin 3 → ℤ}
    (hy : y ∉ Fintype.piFinset fun _ : Fin 3 ↦ Finset.Icc (-((B * X : ℕ) : ℤ)) (B * X : ℕ)) :
    ν (fun i ↦ (y i : ℝ) / (X : ℝ)) = 0 := by
  by_contra hne
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  have hnorm := ((isAnnularSupportBound_iff.mp hB).2 _
    (subset_tsupport ν (Function.mem_support.mpr hne))).2
  apply hy; rw [Fintype.mem_piFinset]; intro i
  have hi : |(y i : ℝ)| / (X : ℝ) ≤ (B : ℝ) := by
    have := (norm_le_pi_norm (fun j ↦ (y j : ℝ) / (X : ℝ)) i).trans hnorm
    rwa [Real.norm_eq_abs, abs_div, abs_of_pos hXpos] at this
  have hle := abs_le.mp (show |(y i : ℝ)| ≤ ((B * X : ℕ) : ℝ) by
    push_cast; exact (div_le_iff₀ hXpos).mp hi)
  exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hle.1, by exact_mod_cast hle.2⟩

private lemma sumThreeCubes_mem_Icc_ceil {B X : ℕ} {y : Fin 3 → ℤ}
    (hy : y ∈ Fintype.piFinset fun _ : Fin 3 ↦ Finset.Icc (-((B * X : ℕ) : ℤ)) (B * X : ℕ)) :
    sumThreeCubes y ∈
      Finset.Icc (-(Nat.ceil (3 * ((B : ℝ) * (X : ℝ)) ^ 3) : ℤ))
        (Nat.ceil (3 * ((B : ℝ) * (X : ℝ)) ^ 3) : ℤ) := by
  rw [Fintype.mem_piFinset] at hy
  have hcube : ∀ i : Fin 3, |(y i : ℝ) ^ 3| ≤ ((B : ℝ) * (X : ℝ)) ^ 3 := fun i ↦ by
    rw [abs_pow]; refine pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ?_) 3
    have hi := Finset.mem_Icc.mp (hy i)
    have h1 : (-((B * X : ℕ) : ℤ) : ℝ) ≤ (y i : ℝ) := by exact_mod_cast hi.1
    have h2 : (y i : ℝ) ≤ (((B * X : ℕ) : ℤ) : ℝ) := by exact_mod_cast hi.2
    push_cast at h1 h2; exact ⟨by linarith, by linarith⟩
  have habs : |((sumThreeCubes y : ℤ) : ℝ)| ≤ 3 * ((B : ℝ) * (X : ℝ)) ^ 3 := by
    rw [show ((sumThreeCubes y : ℤ) : ℝ) = (y 0 : ℝ) ^ 3 + (y 1 : ℝ) ^ 3 + (y 2 : ℝ) ^ 3 by
      simp [sumThreeCubes_def]]
    have htri := (abs_add_le ((y 0 : ℝ) ^ 3 + (y 1 : ℝ) ^ 3) ((y 2 : ℝ) ^ 3)).trans
      (add_le_add (abs_add_le _ _) le_rfl)
    linarith [hcube 0, hcube 1, hcube 2]
  have hle := abs_le.mp (habs.trans (Nat.le_ceil _))
  exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hle.1, by exact_mod_cast hle.2⟩

private lemma repCount_and_density_zero_of_notMem_Icc {ν : (Fin 3 → ℝ) → ℝ} {B X : ℕ}
    (hB : IsAnnularSupportBound ν B) (hX : 1 ≤ X) {a : ℤ}
    (ha : a ∉ Finset.Icc (-(Nat.ceil (3 * ((B : ℝ) * (X : ℝ)) ^ 3) : ℤ))
      (Nat.ceil (3 * ((B : ℝ) * (X : ℝ)) ^ 3) : ℤ)) :
    repCountWeighted a ν (X : ℝ) = 0 ∧ fiberRealDensity (a : ℝ) ν (X : ℝ) = 0 := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  set M : ℕ := Nat.ceil (3 * ((B : ℝ) * (X : ℝ)) ^ 3)
  have hgt_int : (M : ℤ) < |a| := by
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at ha
    rcases ha with hlt | hgt
    · rw [abs_of_neg (by omega)]; omega
    · rw [abs_of_nonneg (by omega)]; omega
  have hgt_real : (M : ℝ) < |(a : ℝ)| := by exact_mod_cast hgt_int
  have hgt : 3 * ((B : ℝ) * (X : ℝ)) ^ 3 < |(a : ℝ)| := (Nat.le_ceil _).trans_lt hgt_real
  refine ⟨repCountWeighted_eq_zero_of_abs_gt hB hXpos hgt,
    fiberRealDensity_eq_zero_of_abs_gt hB hXpos ?_⟩
  rw [abs_div, abs_of_pos (pow_pos hXpos 3), lt_div_iff₀ (pow_pos hXpos 3)]
  linarith [show 3 * (B : ℝ) ^ 3 * (X : ℝ) ^ 3 = 3 * ((B : ℝ) * (X : ℝ)) ^ 3 by ring]

private lemma sum_boxSix_eq_prod_boxThree {M : ℤ} (f : (Fin 6 → ℤ) → ℝ) :
    ∑ x ∈ Fintype.piFinset (fun _ : Fin 6 ↦ Finset.Icc (-M) M), f x =
      ∑ y ∈ Fintype.piFinset (fun _ : Fin 3 ↦ Finset.Icc (-M) M),
        ∑ z ∈ Fintype.piFinset (fun _ : Fin 3 ↦ Finset.Icc (-M) M), f (appendThree y z) := by
  rw [← Finset.sum_product']
  refine (Finset.sum_bij (fun p _ ↦ appendThree p.1 p.2) ?_ ?_ ?_ fun _ _ ↦ rfl).symm
  · rintro ⟨y, z⟩ hp; rcases Finset.mem_product.mp hp with ⟨hy, hz⟩
    rw [Fintype.mem_piFinset] at hy hz ⊢; intro r
    exact Fin.addCases (m := 3) (n := 3) (motive := fun r ↦ appendThree y z r ∈ Finset.Icc (-M) M)
      (fun i ↦ by simpa only [appendThree_castAdd] using hy i)
      (fun k ↦ by simpa only [Fin.natAdd_eq_addNat, appendThree_addNat] using hz k) r
  · rintro ⟨y₁, z₁⟩ _ ⟨y₂, z₂⟩ _ heq
    exact Prod.ext (by simpa only [firstThree_appendThree] using congrArg firstThree heq)
      (by simpa only [lastThree_appendThree] using congrArg lastThree heq)
  · intro x hx; rw [Fintype.mem_piFinset] at hx
    exact ⟨(firstThree x, lastThree x), Finset.mem_product.mpr
      ⟨Fintype.mem_piFinset.mpr fun i ↦ by simpa only [firstThree_apply] using hx (Fin.castAdd 3 i),
       Fintype.mem_piFinset.mpr fun k ↦ by simpa only [lastThree_apply] using hx (k.addNat 3)⟩,
      appendThree_firstThree_lastThree x⟩

private lemma sum_Icc_dvd_eq_sum_range_modEq {M : ℤ} {N d : ℕ} (hN : 1 ≤ N) (hdN : d ∣ N)
    (g : ℤ → ℝ) :
    ∑ a ∈ (Finset.Icc (-M) M).filter ((d : ℤ) ∣ ·), g a =
      ∑ b ∈ (Finset.range N).filter (d ∣ ·),
        ∑ a ∈ (Finset.Icc (-M) M).filter (fun a ↦ a ≡ (b : ℤ) [ZMOD (N : ℤ)]), g a := by
  have hNpos : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN
  let proj : ℤ → ℕ := fun a ↦ (a % (N : ℤ)).toNat
  have hproj : ∀ a : ℤ, (proj a : ℤ) = a % (N : ℤ) := fun a ↦
    Int.toNat_of_nonneg (Int.emod_nonneg a hNpos.ne')
  have hd_N : (d : ℤ) ∣ (N : ℤ) := Int.natCast_dvd_natCast.mpr hdN
  rw [← Finset.sum_fiberwise_of_maps_to (g := proj) (t := (Finset.range N).filter (d ∣ ·))
    fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (by exact_mod_cast (hproj a ▸ Int.emod_lt_of_pos a hNpos)), Int.natCast_dvd_natCast.mp (by
        rw [hproj, show a % (N : ℤ) = a - (N : ℤ) * (a / (N : ℤ)) by
          linarith [Int.mul_ediv_add_emod a (N : ℤ)]]
        exact dvd_sub (Finset.mem_filter.mp ha).2 (dvd_mul_of_dvd_left hd_N _))⟩]
  refine Finset.sum_congr rfl fun b hb ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
  rcases Finset.mem_filter.mp hb with ⟨hb_lt, hd_b⟩
  have hb_mod : (b : ℤ) % (N : ℤ) = (b : ℤ) :=
    Int.emod_eq_of_lt (Nat.cast_nonneg b) (by exact_mod_cast Finset.mem_range.mp hb_lt)
  ext a; simp only [Finset.mem_filter]
  refine ⟨fun ⟨⟨ha_icc, _⟩, hpb⟩ ↦ ⟨ha_icc, by rw [Int.ModEq, hb_mod, ← hpb, hproj]⟩,
    fun ⟨ha_icc, hmod⟩ ↦ ?_⟩
  have ha_rem : a % (N : ℤ) = (b : ℤ) := by rw [Int.ModEq, hb_mod] at hmod; exact hmod
  exact ⟨⟨ha_icc, by
      rw [← Int.mul_ediv_add_emod a (N : ℤ), ha_rem]
      exact dvd_add (dvd_mul_of_dvd_left hd_N _) (Int.natCast_dvd_natCast.mpr hd_b)⟩,
    by simp only [proj, ha_rem, Int.toNat_natCast]⟩

private lemma sum_box_dvd_eq_sum_range_modEq {M : ℤ} {N d : ℕ} (hN : 1 ≤ N) (hdN : d ∣ N)
    (g : (Fin 3 → ℤ) → ℝ) :
    ∑ z ∈ (Fintype.piFinset fun _ : Fin 3 ↦ Finset.Icc (-M) M).filter
        (fun z ↦ (d : ℤ) ∣ sumThreeCubes z), g z =
      ∑ e ∈ (Fintype.piFinset fun _ : Fin 3 ↦ Finset.range N).filter
          (fun e ↦ (d : ℤ) ∣ sumThreeCubes (fun i ↦ (e i : ℤ))),
        ∑ z ∈ (Fintype.piFinset fun _ : Fin 3 ↦ Finset.Icc (-M) M).filter
            (fun z ↦ ∀ i, z i ≡ (e i : ℤ) [ZMOD (N : ℤ)]), g z := by
  have hNpos : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN
  let proj : (Fin 3 → ℤ) → (Fin 3 → ℕ) := fun z i ↦ (z i % (N : ℤ)).toNat
  have hproj : ∀ (z : Fin 3 → ℤ) (i : Fin 3), (proj z i : ℤ) = z i % (N : ℤ) := fun z i ↦
    Int.toNat_of_nonneg (Int.emod_nonneg (z i) hNpos.ne')
  have hmod_sum : ∀ (z : Fin 3 → ℤ) (e : Fin 3 → ℕ),
      (∀ i, z i ≡ (e i : ℤ) [ZMOD (N : ℤ)]) →
        sumThreeCubes z ≡ sumThreeCubes (fun i ↦ (e i : ℤ)) [ZMOD (N : ℤ)] := fun z e h ↦ by
    simp only [sumThreeCubes_def]; exact (((h 0).pow 3).add ((h 1).pow 3)).add ((h 2).pow 3)
  have hd_N : (d : ℤ) ∣ (N : ℤ) := Int.natCast_dvd_natCast.mpr hdN
  rw [← Finset.sum_fiberwise_of_maps_to (g := proj)
    (t := (Fintype.piFinset fun _ : Fin 3 ↦ Finset.range N).filter
      (fun e ↦ (d : ℤ) ∣ sumThreeCubes (fun i ↦ (e i : ℤ)))) fun z hz ↦
    Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr
      (by exact_mod_cast (hproj z i ▸ Int.emod_lt_of_pos (z i) hNpos)),
      ((hmod_sum z (proj z) fun i ↦ by rw [Int.ModEq, hproj z i, Int.emod_emod]).of_dvd hd_N
        ).dvd_iff.mp (Finset.mem_filter.mp hz).2⟩]
  refine Finset.sum_congr rfl fun e he ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
  rcases Finset.mem_filter.mp he with ⟨he_pi, hd_e⟩
  have he_mod : ∀ i, (e i : ℤ) % (N : ℤ) = (e i : ℤ) := fun i ↦
    Int.emod_eq_of_lt (Nat.cast_nonneg _)
      (by exact_mod_cast Finset.mem_range.mp (Fintype.mem_piFinset.mp he_pi i))
  ext z; simp only [Finset.mem_filter]
  refine ⟨fun ⟨⟨hz_box, _⟩, hpz⟩ ↦
      ⟨hz_box, fun i ↦ by rw [Int.ModEq, he_mod i, ← congrFun hpz i, hproj z i]⟩,
    fun ⟨hz_box, hmod⟩ ↦ ⟨⟨hz_box, ((hmod_sum z e hmod).of_dvd hd_N).dvd_iff.mpr hd_e⟩,
      funext fun i ↦ by
        have hi : z i % (N : ℤ) = (e i : ℤ) := by
          have := hmod i; rw [Int.ModEq, he_mod i] at this; exact this
        simp only [proj, hi, Int.toNat_natCast]⟩⟩

/-! ### 2. Unconditional Integer Variance Evaluation (Theorem 2.13) -/

private lemma sigma1_eq_sixCubesPointCount {ν : (Fin 3 → ℝ) → ℝ} {B X d : ℕ}
    (hB : IsAnnularSupportBound ν B) (hX : 1 ≤ X) :
    (∑ a ∈ (Finset.Icc (-(Nat.ceil (3 * ((B : ℝ) * (X : ℝ)) ^ 3) : ℤ))
          (Nat.ceil (3 * ((B : ℝ) * (X : ℝ)) ^ 3) : ℤ)).filter ((d : ℤ) ∣ ·),
        (repCountWeighted a ν (X : ℝ)) ^ 2) =
      sixCubesPointCount (tensorSquareWeight ν) X d := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  set M_a : ℤ := (Nat.ceil (3 * ((B : ℝ) * (X : ℝ)) ^ 3) : ℤ)
  set M_b : ℤ := ((B * X : ℕ) : ℤ)
  set Box3 := Fintype.piFinset fun _ : Fin 3 ↦ Finset.Icc (-M_b) M_b
  have hsq : ∀ a : ℤ, (repCountWeighted a ν (X : ℝ)) ^ 2 =
      ∑ y ∈ Box3, ∑ z ∈ Box3,
        if sumThreeCubes y = a ∧ sumThreeCubes z = a then
          ν (fun i ↦ (y i : ℝ) / (X : ℝ)) * ν (fun i ↦ (z i : ℝ) / (X : ℝ)) else 0 := fun a ↦ by
    rw [sq, repCountWeighted_eq_sum_Icc_of_isAnnularSupportBound (M := B * X) a hB hXpos
      (by push_cast; rfl), Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ ↦ by split_ifs <;> simp_all
  simp_rw [hsq]; rw [Finset.sum_comm]
  have hswap : ∀ y ∈ Box3,
      (∑ a ∈ (Finset.Icc (-M_a) M_a).filter ((d : ℤ) ∣ ·),
          ∑ z ∈ Box3, if sumThreeCubes y = a ∧ sumThreeCubes z = a then
            ν (fun i ↦ (y i : ℝ) / (X : ℝ)) * ν (fun i ↦ (z i : ℝ) / (X : ℝ)) else 0) =
        ∑ z ∈ Box3,
          if sixCubesForm (appendThree y z) = 0 ∧ (d : ℤ) ∣ sumThreeCubes y ∧
              (d : ℤ) ∣ sumThreeCubes z then
            tensorSquareWeight ν (fun i ↦ ((appendThree y z i : ℤ) : ℝ) / (X : ℝ)) else 0 := by
    intro y hy; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z _ ↦ ?_
    by_cases hdy : (d : ℤ) ∣ sumThreeCubes y
    · rw [Finset.sum_eq_single (sumThreeCubes y)]
      · have hw : tensorSquareWeight ν (fun i ↦ ((appendThree y z i : ℤ) : ℝ) / (X : ℝ)) =
            ν (fun i ↦ (y i : ℝ) / (X : ℝ)) * ν (fun i ↦ (z i : ℝ) / (X : ℝ)) := by
          rw [tensorSquareWeight_apply]
          congr 1 <;> [congr 1; congr 1] <;> ext i <;>
            simp [firstThree_apply, lastThree_apply, appendThree_castAdd, appendThree_addNat]
        rw [hw, sixCubesForm_appendThree]
        split_ifs with h1 h2 h2
        · rfl
        · exact absurd ⟨sub_eq_zero.mpr h1.2.symm, hdy, h1.2 ▸ hdy⟩ h2
        · exact absurd ⟨rfl, (sub_eq_zero.mp h2.1).symm⟩ h1
        · rfl
      · intro a _ hne; exact ite_eq_right_iff.mpr fun h ↦ absurd h.1.symm hne
      · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨sumThreeCubes_mem_Icc_ceil hy, hdy⟩) hnot
    · rw [Finset.sum_eq_zero fun a ha ↦ by
        simp [show ¬(sumThreeCubes y = a ∧ sumThreeCubes z = a) from
          fun h ↦ hdy (h.1 ▸ (Finset.mem_filter.mp ha).2)]]
      split_ifs with h
      · exact absurd h.2.1 hdy
      · rfl
  rw [Finset.sum_congr rfl hswap,
    sixCubesPointCount_eq_sum_Icc_of_isAnnularSupportBound
      (isAnnularSupportBound_tensorSquareWeight hB) hX d,
    show (-(B * X : ℤ)) = -M_b by simp [M_b], show (B * X : ℤ) = M_b by simp [M_b],
    sum_boxSix_eq_prod_boxThree]
  exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun z _ ↦ by
    simp only [firstThree_appendThree, lastThree_appendThree]

private lemma sigma3_eq_sum_tsum {ν : (Fin 3 → ℝ) → ℝ} {B X K d : ℕ}
    (hB : IsAnnularSupportBound ν B) (hX : 1 ≤ X) (hd : 1 ≤ d) :
    (∑ a ∈ (Finset.Icc (-(Nat.ceil (3 * ((B : ℝ) * (X : ℝ)) ^ 3) : ℤ))
          (Nat.ceil (3 * ((B : ℝ) * (X : ℝ)) ^ 3) : ℤ)).filter ((d : ℤ) ∣ ·),
        (truncatedSingularSeries a K * fiberRealDensity (a : ℝ) ν (X : ℝ)) ^ 2) =
      ∑ n₁ ∈ Finset.Icc 1 K, ∑ n₂ ∈ Finset.Icc 1 K,
        (((n₁ * n₂ : ℕ) : ℝ) ^ 3)⁻¹ *
          ∑ b ∈ (Finset.range (n₁ * n₂ * d)).filter (d ∣ ·),
            localExpSum (b : ℤ) n₁ * localExpSum (b : ℤ) n₂ *
              ∑' a : ℤ, if a ≡ (b : ℤ) [ZMOD ((n₁ * n₂ * d : ℕ) : ℤ)] then
                (fiberRealDensity (a : ℝ) ν (X : ℝ)) ^ 2 else 0 := by
  have hexp : ∀ a : ℤ,
      (truncatedSingularSeries a K * fiberRealDensity (a : ℝ) ν (X : ℝ)) ^ 2 =
        ∑ n₁ ∈ Finset.Icc 1 K, ∑ n₂ ∈ Finset.Icc 1 K,
          (((n₁ * n₂ : ℕ) : ℝ) ^ 3)⁻¹ *
            (localExpSum a n₁ * localExpSum a n₂ * (fiberRealDensity (a : ℝ) ν (X : ℝ)) ^ 2) := by
    intro a; rw [mul_pow, sq (truncatedSingularSeries a K), truncatedSingularSeries_def,
      Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n₁ _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun n₂ _ ↦ by push_cast; ring
  simp_rw [hexp]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n₁ hn₁ ↦ ?_; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n₂ hn₂ ↦ ?_
  have hN1 : 1 ≤ n₁ * n₂ * d :=
    Nat.mul_pos (Nat.mul_pos (Finset.mem_Icc.mp hn₁).1 (Finset.mem_Icc.mp hn₂).1) hd
  rw [← Finset.mul_sum, sum_Icc_dvd_eq_sum_range_modEq hN1 (dvd_mul_left d (n₁ * n₂))]
  congr 1; refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_congr rfl fun a ha ↦ by
      have hmod := (Finset.mem_filter.mp ha).2
      rw [localExpSum_congr (hmod.of_dvd (Int.natCast_dvd_natCast.mpr
            (dvd_mul_of_dvd_left (dvd_mul_right n₁ n₂) d))),
        localExpSum_congr (hmod.of_dvd (Int.natCast_dvd_natCast.mpr
            (dvd_mul_of_dvd_left (dvd_mul_left n₂ n₁) d)))],
    ← Finset.mul_sum]; congr 1
  rw [Finset.sum_filter]
  exact (tsum_eq_sum fun a ha ↦ by
    split_ifs
    · rw [(repCount_and_density_zero_of_notMem_Icc hB hX ha).2, sq, mul_zero]
    · rfl).symm

private lemma sigma2_eq_sum_tsum {ν : (Fin 3 → ℝ) → ℝ} {B X K d : ℕ}
    (hB : IsAnnularSupportBound ν B) (hX : 1 ≤ X) (hd : 1 ≤ d) :
    (∑ a ∈ (Finset.Icc (-(Nat.ceil (3 * ((B : ℝ) * (X : ℝ)) ^ 3) : ℤ))
          (Nat.ceil (3 * ((B : ℝ) * (X : ℝ)) ^ 3) : ℤ)).filter ((d : ℤ) ∣ ·),
        repCountWeighted a ν (X : ℝ) *
          (truncatedSingularSeries a K * fiberRealDensity (a : ℝ) ν (X : ℝ))) =
      ∑ n ∈ Finset.Icc 1 K, ((n : ℝ) ^ 3)⁻¹ *
        ∑ e ∈ (Fintype.piFinset fun _ : Fin 3 ↦ Finset.range (n * d)).filter
            (fun e ↦ (d : ℤ) ∣ sumThreeCubes (fun i ↦ (e i : ℤ))),
          localExpSum (sumThreeCubes (fun i ↦ (e i : ℤ))) n *
            ∑' z : Fin 3 → ℤ, if (∀ i, z i ≡ (e i : ℤ) [ZMOD ((n * d : ℕ) : ℤ)]) then
              ν (fun i ↦ (z i : ℝ) / (X : ℝ)) *
                fiberRealDensity (sumThreeCubes (fun i ↦ (z i : ℝ))) ν (X : ℝ) else 0 := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  set M_a : ℤ := (Nat.ceil (3 * ((B : ℝ) * (X : ℝ)) ^ 3) : ℤ)
  set Box3 := Fintype.piFinset fun _ : Fin 3 ↦ Finset.Icc (-((B * X : ℕ) : ℤ)) (B * X : ℕ)
  have hstep1 :
      (∑ a ∈ (Finset.Icc (-M_a) M_a).filter ((d : ℤ) ∣ ·),
          repCountWeighted a ν (X : ℝ) *
            (truncatedSingularSeries a K * fiberRealDensity (a : ℝ) ν (X : ℝ))) =
        ∑ z ∈ Box3.filter (fun z ↦ (d : ℤ) ∣ sumThreeCubes z),
          ν (fun i ↦ (z i : ℝ) / (X : ℝ)) *
            (truncatedSingularSeries (sumThreeCubes z) K *
              fiberRealDensity (sumThreeCubes (fun i ↦ (z i : ℝ))) ν (X : ℝ)) := by
    have hrep : ∀ a : ℤ, repCountWeighted a ν (X : ℝ) *
        (truncatedSingularSeries a K * fiberRealDensity (a : ℝ) ν (X : ℝ)) =
        ∑ z ∈ Box3, if sumThreeCubes z = a then
          ν (fun i ↦ (z i : ℝ) / (X : ℝ)) *
            (truncatedSingularSeries a K * fiberRealDensity (a : ℝ) ν (X : ℝ)) else 0 := fun a ↦ by
      rw [repCountWeighted_eq_sum_Icc_of_isAnnularSupportBound (M := B * X) a hB hXpos
        (by push_cast; rfl), Finset.sum_mul]
      exact Finset.sum_congr rfl fun z _ ↦ by split_ifs <;> simp
    simp_rw [hrep]; rw [Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    have hcast : ((sumThreeCubes z : ℤ) : ℝ) = sumThreeCubes (fun i ↦ (z i : ℝ)) := by
      simpa using map_sumThreeCubes (Int.castRingHom ℝ) z
    by_cases hdz : (d : ℤ) ∣ sumThreeCubes z
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hdz h, Finset.sum_eq_single (sumThreeCubes z)]
      · simp [hcast]
      · intro a _ hne; exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne
      · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨sumThreeCubes_mem_Icc_ceil hz, hdz⟩) hnot
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdz]
      exact Finset.sum_eq_zero fun a ha ↦
        ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ (Finset.mem_filter.mp ha).2) hdz
  rw [hstep1]
  have hexp : ∀ z : Fin 3 → ℤ,
      ν (fun i ↦ (z i : ℝ) / (X : ℝ)) *
          (truncatedSingularSeries (sumThreeCubes z) K *
            fiberRealDensity (sumThreeCubes (fun i ↦ (z i : ℝ))) ν (X : ℝ)) =
        ∑ n ∈ Finset.Icc 1 K, ((n : ℝ) ^ 3)⁻¹ *
          (localExpSum (sumThreeCubes z) n *
            (ν (fun i ↦ (z i : ℝ) / (X : ℝ)) *
              fiberRealDensity (sumThreeCubes (fun i ↦ (z i : ℝ))) ν (X : ℝ))) := fun z ↦ by
    rw [truncatedSingularSeries_def, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by ring
  simp_rw [hexp]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hN1 : 1 ≤ n * d := Nat.mul_pos (Finset.mem_Icc.mp hn).1 hd
  rw [← Finset.mul_sum, sum_box_dvd_eq_sum_range_modEq hN1 (dvd_mul_left d n)]
  congr 1; refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Finset.sum_congr rfl fun z hz ↦ by
      have hmod := (Finset.mem_filter.mp hz).2
      have hsc : sumThreeCubes z ≡ sumThreeCubes (fun i ↦ (e i : ℤ)) [ZMOD ((n * d : ℕ) : ℤ)] := by
        simp only [sumThreeCubes_def]
        exact (((hmod 0).pow 3).add ((hmod 1).pow 3)).add ((hmod 2).pow 3)
      rw [localExpSum_congr (hsc.of_dvd (Int.natCast_dvd_natCast.mpr (dvd_mul_right n d)))],
    ← Finset.mul_sum]; congr 1
  rw [Finset.sum_filter]
  exact (tsum_eq_sum fun z hz ↦ by
    split_ifs
    · rw [weight_div_eq_zero_of_notMem_box hB hX hz, zero_mul]
    · rfl).symm

private lemma card_range_mul_filter_dvd_le (m d : ℕ) :
    ((Finset.range (m * d)).filter (d ∣ ·)).card ≤ m := by
  have hsub : (Finset.range (m * d)).filter (d ∣ ·) ⊆ (Finset.range m).image (fun q ↦ d * q) := by
    intro b hb
    rcases Finset.mem_filter.mp hb with ⟨hb_lt, ⟨q, rfl⟩⟩
    exact Finset.mem_image.mpr ⟨q, Finset.mem_range.mpr
      (Nat.lt_of_mul_lt_mul_left (a := d)
        (by simpa [mul_comm] using Finset.mem_range.mp hb_lt)), rfl⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

/-- Unconditional evaluation of the approximate variance $\mathrm{Var}(X, K; d)$ over integers
divisible by $d$ in terms of $N_{\nu^{\otimes 2}}(X; d) - \mathfrak{S}(d)
\sigma_{\infty, \nu^{\otimes 2}} X^3$, for $X, K, d \ge 1$ with $K d \le X^{9/10}$. -/
theorem exists_pos_abs_approxVariance_sub_le :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ {ε : ℝ}, 0 < ε → ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ ν : (Fin 3 → ℝ) → ℝ, ContDiff ℝ ∞ ν → HasCompactSupport ν →
        (0 : Fin 3 → ℝ) ∉ tsupport ν →
        ∀ {X K d : ℕ}, 1 ≤ X → 1 ≤ K → 1 ≤ d →
          (K : ℝ) * (d : ℝ) ≤ (X : ℝ) ^ ((9 : ℝ) / 10) →
          |approxVariance ν X K d -
              (sixCubesPointCount (tensorSquareWeight ν) X d -
                sixCubesSingularSeries d * sixCubesRealDensity (tensorSquareWeight ν) *
                  (X : ℝ) ^ 3)| ≤
            C₁ * (d : ℝ) ^ ((5 : ℝ) / 3) * (K : ℝ) ^ (-(2 : ℝ) / 3 + ε) *
              sixCubesRealDensity (tensorSquareWeight ν) * (X : ℝ) ^ 3 +
            C₂ * sobolevSupNorm 100 ν ^ 2 * (annularSupportBound ν : ℝ) ^ 5000 := by
  obtain ⟨A₂, A₃, A₄, A₅, hA₂, hA₃, hA₄, hA₅, hPoi⟩ := exists_poisson_quadrature_fiberRealDensity
  obtain ⟨C_P, hC_P, hPoi100⟩ := hPoi (j := 100) (by decide)
  refine ⟨3 * C_P, by positivity, fun {ε} hε ↦ ?_⟩
  obtain ⟨C_p, hC_p, hPure⟩ := exists_pos_abs_sum_pure_moment_sub_sixCubesSingularSeries_le hε
  obtain ⟨C_m, hC_m, hMixed⟩ := exists_pos_abs_sum_mixed_moment_sub_sixCubesSingularSeries_le hε
  refine ⟨C_p + 2 * C_m, by positivity, fun ν hν hsupp h0 {X K d} hX hK hd hKd ↦ ?_⟩
  set B := annularSupportBound ν
  have hB : IsAnnularSupportBound ν B := isAnnularSupportBound_annularSupportBound hsupp h0
  have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast one_le_annularSupportBound ν
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hXpos : (0 : ℝ) < (X : ℝ) := by linarith
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hK_le_Kd : (K : ℝ) ≤ (K : ℝ) * (d : ℝ) := le_mul_of_one_le_right (by positivity) hd1
  have hK_le_X : (K : ℝ) ≤ (X : ℝ) :=
    (hK_le_Kd.trans hKd).trans
      ((Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (9 : ℝ) / 10 ≤ 1)).trans_eq
        (Real.rpow_one _))
  set M_a : ℤ := (Nat.ceil (3 * ((B : ℝ) * (X : ℝ)) ^ 3) : ℤ)
  set S_a := (Finset.Icc (-M_a) M_a).filter ((d : ℤ) ∣ ·)
  set S₁ : ℝ := ∑ a ∈ S_a, (repCountWeighted a ν (X : ℝ)) ^ 2
  set S₂ : ℝ := ∑ a ∈ S_a, repCountWeighted a ν (X : ℝ) *
    (truncatedSingularSeries a K * fiberRealDensity (a : ℝ) ν (X : ℝ))
  set S₃ : ℝ := ∑ a ∈ S_a,
    (truncatedSingularSeries a K * fiberRealDensity (a : ℝ) ν (X : ℝ)) ^ 2
  have hvar_split : approxVariance ν X K d = S₁ - 2 * S₂ + S₃ := by
    rw [approxVariance_def, tsum_eq_sum (s := Finset.Icc (-M_a) M_a) fun a ha ↦ by
        split_ifs
        · obtain ⟨h1, h2⟩ := repCount_and_density_zero_of_notMem_Icc hB hX ha
          rw [h1, h2, mul_zero, sub_self, sq, mul_zero]
        · rfl,
      ← Finset.sum_filter, Finset.sum_congr rfl (fun a _ ↦ by ring :
        ∀ a ∈ S_a, (repCountWeighted a ν (X : ℝ) -
          truncatedSingularSeries a K * fiberRealDensity (a : ℝ) ν (X : ℝ)) ^ 2 =
        (repCountWeighted a ν (X : ℝ)) ^ 2 -
          2 * (repCountWeighted a ν (X : ℝ) *
            (truncatedSingularSeries a K * fiberRealDensity (a : ℝ) ν (X : ℝ))) +
          (truncatedSingularSeries a K * fiberRealDensity (a : ℝ) ν (X : ℝ)) ^ 2),
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  set σ : ℝ := sixCubesRealDensity (tensorSquareWeight ν)
  have hσ_nn : 0 ≤ σ := sixCubesRealDensity_tensorSquareWeight_nonneg hν hsupp h0
  set E_P : ℝ := C_P * sobolevSupNorm 100 ν ^ 2 * (B : ℝ) ^ 5000
  have hB_exp1 : (B : ℝ) ^ (A₂ + A₃ * 100) ≤ (B : ℝ) ^ 5000 :=
    pow_le_pow_right₀ hB1 (by have := hA₂.2; have := hA₃.2; omega)
  have hB_exp2 : (B : ℝ) ^ (A₄ + A₅ * 100) ≤ (B : ℝ) ^ 5000 :=
    pow_le_pow_right₀ hB1 (by have := hA₄.2; have := hA₅.2; omega)
  set P_pure : ℝ := ∑ n₁ ∈ Finset.Icc 1 K, ∑ n₂ ∈ Finset.Icc 1 K,
    ((n₁ * n₂ * d : ℕ) : ℝ)⁻¹ *
      ∑ b ∈ (Finset.range (n₁ * n₂ * d)).filter (d ∣ ·),
        localExpSum (b : ℤ) n₁ * localExpSum (b : ℤ) n₂ / (((n₁ * n₂ : ℕ) : ℝ) ^ 3)
  set P_mixed : ℝ := ∑ n ∈ Finset.Icc 1 K, (((n * d : ℕ) : ℝ) ^ 3)⁻¹ *
    ∑ e ∈ (Fintype.piFinset fun _ : Fin 3 ↦ Finset.range (n * d)).filter
        (fun e ↦ (d : ℤ) ∣ sumThreeCubes (fun i ↦ (e i : ℤ))),
      localExpSum (sumThreeCubes (fun i ↦ (e i : ℤ))) n / (n : ℝ) ^ 3
  have hS₃_err : |S₃ - P_pure * (σ * (X : ℝ) ^ 3)| ≤ E_P := by
    let F₃ : ℕ → ℕ → ℕ → ℝ := fun n₁ n₂ b ↦
      ∑' a : ℤ, if a ≡ (b : ℤ) [ZMOD ((n₁ * n₂ * d : ℕ) : ℤ)] then
        (fiberRealDensity (a : ℝ) ν (X : ℝ)) ^ 2 else 0
    have hM₃ : P_pure * (σ * (X : ℝ) ^ 3) =
        ∑ n₁ ∈ Finset.Icc 1 K, ∑ n₂ ∈ Finset.Icc 1 K, (((n₁ * n₂ : ℕ) : ℝ) ^ 3)⁻¹ *
          ∑ b ∈ (Finset.range (n₁ * n₂ * d)).filter (d ∣ ·),
            localExpSum (b : ℤ) n₁ * localExpSum (b : ℤ) n₂ *
              ((X : ℝ) ^ 3 * σ / ((n₁ * n₂ * d : ℕ) : ℝ)) := by
      simp only [P_pure, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n₁ _ ↦ Finset.sum_congr rfl fun n₂ _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun b _ ↦ by ring
    rw [show S₃ - P_pure * (σ * (X : ℝ) ^ 3) =
        ∑ n₁ ∈ Finset.Icc 1 K, ∑ n₂ ∈ Finset.Icc 1 K, (((n₁ * n₂ : ℕ) : ℝ) ^ 3)⁻¹ *
          ∑ b ∈ (Finset.range (n₁ * n₂ * d)).filter (d ∣ ·),
            localExpSum (b : ℤ) n₁ * localExpSum (b : ℤ) n₂ *
              (F₃ n₁ n₂ b - (X : ℝ) ^ 3 * σ / ((n₁ * n₂ * d : ℕ) : ℝ)) by
      dsimp only [S₃, S_a, M_a]; rw [sigma3_eq_sum_tsum hB hX hd, hM₃, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n₁ _ ↦ by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun n₂ _ ↦ by
          rw [← mul_sub, ← Finset.sum_sub_distrib]
          exact congrArg _ (Finset.sum_congr rfl fun b _ ↦ by dsimp [F₃]; ring)]
    have hpair : ∀ n₁ ∈ Finset.Icc 1 K, ∀ n₂ ∈ Finset.Icc 1 K,
        |(((n₁ * n₂ : ℕ) : ℝ) ^ 3)⁻¹ *
            ∑ b ∈ (Finset.range (n₁ * n₂ * d)).filter (d ∣ ·),
              localExpSum (b : ℤ) n₁ * localExpSum (b : ℤ) n₂ *
                (F₃ n₁ n₂ b - (X : ℝ) ^ 3 * σ / ((n₁ * n₂ * d : ℕ) : ℝ))| ≤
          (K : ℝ) ^ 4 * (E_P / (X : ℝ) ^ (6 : ℕ)) := fun n₁ hn₁ n₂ hn₂ ↦ by
      obtain ⟨hn₁1, hn₁K⟩ := Finset.mem_Icc.mp hn₁
      obtain ⟨hn₂1, hn₂K⟩ := Finset.mem_Icc.mp hn₂
      have hN1 : 1 ≤ n₁ * n₂ * d := Nat.mul_pos (Nat.mul_pos hn₁1 hn₂1) hd
      have hN_pos : (0 : ℝ) < ((n₁ * n₂ * d : ℕ) : ℝ) := by exact_mod_cast hN1
      have hN_le : ((n₁ * n₂ * d : ℕ) : ℝ) ≤ (X : ℝ) ^ ((9 : ℝ) / 5) := by
        have h1 : ((n₁ * n₂ * d : ℕ) : ℝ) ≤ (K : ℝ) * (K : ℝ) * (d : ℝ) := by push_cast; gcongr
        have h2 : (K : ℝ) * (K : ℝ) * (d : ℝ) ≤ ((K : ℝ) * (d : ℝ)) ^ 2 := by
          nlinarith [mul_le_mul_of_nonneg_left hd1 (by positivity : (0 : ℝ) ≤ (K : ℝ) ^ 2)]
        have h3 := pow_le_pow_left₀ (by positivity : 0 ≤ (K : ℝ) * (d : ℝ)) hKd 2
        rw [← Real.rpow_natCast ((X : ℝ) ^ ((9 : ℝ) / 10)) 2, ← Real.rpow_mul hXpos.le] at h3
        norm_num at h3; linarith
      have hratio : (X : ℝ) ^ ((6 : ℝ) / 5) ≤ (X : ℝ) ^ 3 / ((n₁ * n₂ * d : ℕ) : ℝ) :=
        (le_div_iff₀ hN_pos).mpr ((mul_le_mul_of_nonneg_left hN_le (by positivity)).trans_eq
          (by rw [← Real.rpow_add hXpos, ← Real.rpow_natCast]; norm_num))
      have hpow : (X : ℝ) ^ (6 : ℕ) ≤ ((X : ℝ) ^ 3 / ((n₁ * n₂ * d : ℕ) : ℝ)) ^ (100 - 1) := by
        calc (X : ℝ) ^ (6 : ℕ) = (X : ℝ) ^ (6 : ℝ) := (Real.rpow_natCast _ 6).symm
          _ ≤ (X : ℝ) ^ ((6 : ℝ) / 5 * (99 : ℕ)) :=
              Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
          _ = ((X : ℝ) ^ ((6 : ℝ) / 5)) ^ (99 : ℕ) := by
              rw [Real.rpow_mul hXpos.le, Real.rpow_natCast]
          _ ≤ _ := pow_le_pow_left₀ (by positivity) hratio 99
      rw [abs_mul, abs_of_nonneg (by positivity)]
      have hsum_b : |∑ b ∈ (Finset.range (n₁ * n₂ * d)).filter (d ∣ ·),
            localExpSum (b : ℤ) n₁ * localExpSum (b : ℤ) n₂ *
              (F₃ n₁ n₂ b - (X : ℝ) ^ 3 * σ / ((n₁ * n₂ * d : ℕ) : ℝ))| ≤
          ((n₁ * n₂ : ℕ) : ℝ) *
            (((n₁ : ℝ) ^ 4 * (n₂ : ℝ) ^ 4) * (E_P / (X : ℝ) ^ (6 : ℕ))) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_sum (g := fun _ ↦
              ((n₁ : ℝ) ^ 4 * (n₂ : ℝ) ^ 4) * (E_P / (X : ℝ) ^ (6 : ℕ))) fun b _ ↦ by
            rw [abs_mul, abs_mul]
            have hP := ((hPoi100 ν hν hsupp h0 hX hN1).1 (b : ℤ)).trans
              (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hB_exp1 (by positivity))
                (by positivity) hpow)
            exact mul_le_mul (mul_le_mul (abs_localExpSum_le _ n₁) (abs_localExpSum_le _ n₂)
              (abs_nonneg _) (by positivity)) hP (abs_nonneg _) (by positivity)).trans ?_)
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right
          (by exact_mod_cast card_range_mul_filter_dvd_le (n₁ * n₂) d) (by positivity)
      have hn₁0 : (n₁ : ℝ) ≠ 0 := by positivity
      have hn₂0 : (n₂ : ℝ) ≠ 0 := by positivity
      have hsimp : (((n₁ * n₂ : ℕ) : ℝ) ^ 3)⁻¹ *
          (((n₁ * n₂ : ℕ) : ℝ) * (((n₁ : ℝ) ^ 4 * (n₂ : ℝ) ^ 4) * (E_P / (X : ℝ) ^ (6 : ℕ)))) =
          ((n₁ : ℝ) ^ 2 * (n₂ : ℝ) ^ 2) * (E_P / (X : ℝ) ^ (6 : ℕ)) := by push_cast; field_simp
      refine (mul_le_mul_of_nonneg_left hsum_b (by positivity)).trans (hsimp ▸
        mul_le_mul_of_nonneg_right ?_ (by positivity))
      have : (n₁ : ℝ) ^ 2 ≤ (K : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hn₁K) 2
      have : (n₂ : ℝ) ^ 2 ≤ (K : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hn₂K) 2
      nlinarith
    calc |∑ n₁ ∈ Finset.Icc 1 K, ∑ n₂ ∈ Finset.Icc 1 K, _|
        ≤ ∑ n₁ ∈ Finset.Icc 1 K, ∑ n₂ ∈ Finset.Icc 1 K,
            |(((n₁ * n₂ : ℕ) : ℝ) ^ 3)⁻¹ * _| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ((K : ℝ) ^ 6 / (X : ℝ) ^ 6) * E_P :=
          (Finset.sum_le_sum fun n₁ hn₁ ↦
            Finset.sum_le_sum fun n₂ hn₂ ↦ hpair n₁ hn₁ n₂ hn₂).trans_eq
            (by simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring)
      _ ≤ E_P := (mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr
          (pow_le_pow_left₀ (Nat.cast_nonneg _) hK_le_X 6)) (by positivity)).trans_eq (one_mul _)
  have hS₂_err : |S₂ - P_mixed * (σ * (X : ℝ) ^ 3)| ≤ E_P := by
    let F₂ : ℕ → (Fin 3 → ℕ) → ℝ := fun n e ↦
      ∑' z : Fin 3 → ℤ, if (∀ i, z i ≡ (e i : ℤ) [ZMOD ((n * d : ℕ) : ℤ)]) then
        ν (fun i ↦ (z i : ℝ) / (X : ℝ)) *
          fiberRealDensity (sumThreeCubes (fun i ↦ (z i : ℝ))) ν (X : ℝ) else 0
    have hM₂ : P_mixed * (σ * (X : ℝ) ^ 3) =
        ∑ n ∈ Finset.Icc 1 K, ((n : ℝ) ^ 3)⁻¹ *
          ∑ e ∈ (Fintype.piFinset fun _ : Fin 3 ↦ Finset.range (n * d)).filter
              (fun e ↦ (d : ℤ) ∣ sumThreeCubes (fun i ↦ (e i : ℤ))),
            localExpSum (sumThreeCubes (fun i ↦ (e i : ℤ))) n *
              ((X : ℝ) ^ 3 * σ / ((n * d : ℕ) : ℝ) ^ 3) := by
      simp only [P_mixed, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun e _ ↦ by ring
    rw [show S₂ - P_mixed * (σ * (X : ℝ) ^ 3) =
        ∑ n ∈ Finset.Icc 1 K, ((n : ℝ) ^ 3)⁻¹ *
          ∑ e ∈ (Fintype.piFinset fun _ : Fin 3 ↦ Finset.range (n * d)).filter
              (fun e ↦ (d : ℤ) ∣ sumThreeCubes (fun i ↦ (e i : ℤ))),
            localExpSum (sumThreeCubes (fun i ↦ (e i : ℤ))) n *
              (F₂ n e - (X : ℝ) ^ 3 * σ / ((n * d : ℕ) : ℝ) ^ 3) by
      dsimp only [S₂, S_a, M_a]; rw [sigma2_eq_sum_tsum hB hX hd, hM₂, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ by
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        exact congrArg _ (Finset.sum_congr rfl fun e _ ↦ by dsimp [F₂]; ring)]
    have hterm : ∀ n ∈ Finset.Icc 1 K,
        |((n : ℝ) ^ 3)⁻¹ *
            ∑ e ∈ (Fintype.piFinset fun _ : Fin 3 ↦ Finset.range (n * d)).filter
                (fun e ↦ (d : ℤ) ∣ sumThreeCubes (fun i ↦ (e i : ℤ))),
              localExpSum (sumThreeCubes (fun i ↦ (e i : ℤ))) n *
                (F₂ n e - (X : ℝ) ^ 3 * σ / ((n * d : ℕ) : ℝ) ^ 3)| ≤
          (K : ℝ) * ((K : ℝ) * (d : ℝ)) ^ 3 * (E_P / (X : ℝ) ^ (5 : ℕ)) := fun n hn ↦ by
      obtain ⟨hn1, hnK⟩ := Finset.mem_Icc.mp hn
      have hN1 : 1 ≤ n * d := Nat.mul_pos hn1 hd
      have hN_pos : (0 : ℝ) < ((n * d : ℕ) : ℝ) := by exact_mod_cast hN1
      have hN_le : ((n * d : ℕ) : ℝ) ≤ (X : ℝ) ^ ((9 : ℝ) / 10) := by
        rw [Nat.cast_mul]
        exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hnK) (by positivity)).trans hKd
      have hratio : (X : ℝ) ^ ((1 : ℝ) / 10) ≤ (X : ℝ) / ((n * d : ℕ) : ℝ) :=
        (le_div_iff₀ hN_pos).mpr ((mul_le_mul_of_nonneg_left hN_le (by positivity)).trans_eq
          (by rw [← Real.rpow_add hXpos]; norm_num))
      have hpow : (X : ℝ) ^ (5 : ℕ) ≤ ((X : ℝ) / ((n * d : ℕ) : ℝ)) ^ (100 - 3) := by
        calc (X : ℝ) ^ (5 : ℕ) = (X : ℝ) ^ (5 : ℝ) := (Real.rpow_natCast _ 5).symm
          _ ≤ (X : ℝ) ^ ((1 : ℝ) / 10 * (97 : ℕ)) :=
              Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
          _ = ((X : ℝ) ^ ((1 : ℝ) / 10)) ^ (97 : ℕ) := by
              rw [Real.rpow_mul hXpos.le, Real.rpow_natCast]
          _ ≤ _ := pow_le_pow_left₀ (by positivity) hratio 97
      rw [abs_mul, abs_of_nonneg (by positivity)]
      have hcard_e : (((Fintype.piFinset fun _ : Fin 3 ↦ Finset.range (n * d)).filter
          (fun e ↦ (d : ℤ) ∣ sumThreeCubes (fun i ↦ (e i : ℤ)))).card : ℝ) ≤
          ((K : ℝ) * (d : ℝ)) ^ 3 := by
        refine (show (_ : ℝ) ≤ ((n * d : ℕ) : ℝ) ^ 3 by
          exact_mod_cast (Finset.card_filter_le _ _).trans (by simp [Fintype.card_piFinset])).trans
          ?_
        push_cast
        exact pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hnK) (by positivity)) 3
      have hsum_e : |∑ e ∈ (Fintype.piFinset fun _ : Fin 3 ↦ Finset.range (n * d)).filter
            (fun e ↦ (d : ℤ) ∣ sumThreeCubes (fun i ↦ (e i : ℤ))),
              localExpSum (sumThreeCubes (fun i ↦ (e i : ℤ))) n *
                (F₂ n e - (X : ℝ) ^ 3 * σ / ((n * d : ℕ) : ℝ) ^ 3)| ≤
          ((K : ℝ) * (d : ℝ)) ^ 3 * ((n : ℝ) ^ 4 * (E_P / (X : ℝ) ^ (5 : ℕ))) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_sum (g := fun _ ↦ (n : ℝ) ^ 4 * (E_P / (X : ℝ) ^ (5 : ℕ))) fun e _ ↦ by
            rw [abs_mul]
            have hP := ((hPoi100 ν hν hsupp h0 hX hN1).2 (fun i ↦ (e i : ℤ))).trans
              (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hB_exp2 (by positivity))
                (by positivity) hpow)
            exact mul_le_mul (abs_localExpSum_le _ n) hP (abs_nonneg _) (by positivity)).trans ?_)
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcard_e (by positivity)
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      have hsimp : ((n : ℝ) ^ 3)⁻¹ *
          (((K : ℝ) * (d : ℝ)) ^ 3 * ((n : ℝ) ^ 4 * (E_P / (X : ℝ) ^ (5 : ℕ)))) =
          (n : ℝ) * ((K : ℝ) * (d : ℝ)) ^ 3 * (E_P / (X : ℝ) ^ (5 : ℕ)) := by field_simp
      refine (mul_le_mul_of_nonneg_left hsum_e (by positivity)).trans (hsimp ▸ ?_)
      gcongr
    have hK5 : (K : ℝ) ^ 2 * ((K : ℝ) * (d : ℝ)) ^ 3 ≤ (X : ℝ) ^ (5 : ℕ) := by
      calc (K : ℝ) ^ 2 * ((K : ℝ) * (d : ℝ)) ^ 3
          ≤ ((K : ℝ) * (d : ℝ)) ^ (5 : ℕ) :=
            (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hK_le_Kd 2)
              (by positivity)).trans_eq (by ring)
        _ ≤ ((X : ℝ) ^ ((9 : ℝ) / 10)) ^ (5 : ℕ) := pow_le_pow_left₀ (by positivity) hKd 5
        _ = (X : ℝ) ^ ((9 : ℝ) / 2) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; norm_num
        _ ≤ (X : ℝ) ^ (5 : ℕ) :=
            (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)).trans_eq (Real.rpow_natCast _ 5)
    calc |∑ n ∈ Finset.Icc 1 K, _|
        ≤ ∑ n ∈ Finset.Icc 1 K, |((n : ℝ) ^ 3)⁻¹ * _| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ((K : ℝ) ^ 2 * ((K : ℝ) * (d : ℝ)) ^ 3 / (X : ℝ) ^ 5) * E_P :=
          (Finset.sum_le_sum hterm).trans_eq
            (by rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring)
      _ ≤ E_P := (mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr hK5)
          (by positivity)).trans_eq (one_mul _)
  rw [show approxVariance ν X K d - (sixCubesPointCount (tensorSquareWeight ν) X d -
        sixCubesSingularSeries d * σ * (X : ℝ) ^ 3) =
      ((P_pure - sixCubesSingularSeries d) * (σ * (X : ℝ) ^ 3) -
        2 * ((P_mixed - sixCubesSingularSeries d) * (σ * (X : ℝ) ^ 3))) +
      ((S₃ - P_pure * (σ * (X : ℝ) ^ 3)) - 2 * (S₂ - P_mixed * (σ * (X : ℝ) ^ 3))) by
    rw [hvar_split]; dsimp only [S₁, S_a, M_a]; rw [sigma1_eq_sixCubesPointCount hB hX]; ring]
  have htri1 : |(P_pure - sixCubesSingularSeries d) * (σ * (X : ℝ) ^ 3) -
      2 * ((P_mixed - sixCubesSingularSeries d) * (σ * (X : ℝ) ^ 3))| ≤
      (C_p + 2 * C_m) * (d : ℝ) ^ ((5 : ℝ) / 3) * (K : ℝ) ^ (-(2 : ℝ) / 3 + ε) *
        σ * (X : ℝ) ^ 3 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul (P_pure - _), abs_mul (2 : ℝ), abs_mul (P_mixed - _),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2),
      abs_of_nonneg (by positivity : 0 ≤ σ * (X : ℝ) ^ 3)]
    have h1 := mul_le_mul_of_nonneg_right (hPure hd hK) (by positivity : 0 ≤ σ * (X : ℝ) ^ 3)
    have h2 := mul_le_mul_of_nonneg_right (hMixed hd hK) (by positivity : 0 ≤ σ * (X : ℝ) ^ 3)
    linarith
  have htri2 : |(S₃ - P_pure * (σ * (X : ℝ) ^ 3)) -
      2 * (S₂ - P_mixed * (σ * (X : ℝ) ^ 3))| ≤ 3 * E_P := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith
  exact (abs_add_le _ _).trans (add_le_add htri1 (by simpa only [E_P, mul_assoc] using htri2))

/-! ### 3. Special-Point Calculation (`main.tex:1141--1146`) -/

private lemma card_box3_eq_pair_le {M : ℕ} (hM : 1 ≤ M) {i j : Fin 3} (hij : i ≠ j) :
    ((Fintype.piFinset fun _ : Fin 3 ↦ Finset.Icc (-(M : ℤ)) (M : ℤ)).filter
      (fun y : Fin 3 → ℤ ↦ y i = y j)).card ≤ 9 * M ^ 2 := by
  classical
  set I := Finset.Icc (-(M : ℤ)) (M : ℤ)
  obtain ⟨k, hcover⟩ := (by decide :
    ∀ a b : Fin 3, a ≠ b → ∃ c : Fin 3, ∀ r : Fin 3, r = a ∨ r = b ∨ r = c) i j hij
  have hcard_eq : ((Fintype.piFinset fun _ : Fin 3 ↦ I).filter
      (fun y : Fin 3 → ℤ ↦ y i = y j)).card ≤ (I ×ˢ I).card := by
    refine Finset.card_le_card_of_injOn (fun y ↦ (y i, y k))
      (fun y hy ↦ by
        rw [Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset] at hy
        exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hy.1 i, hy.1 k⟩))
      (fun y₁ hy₁ y₂ hy₂ heq ↦ funext fun r ↦ ?_)
    rw [Finset.mem_coe, Finset.mem_filter] at hy₁ hy₂
    rcases hcover r with rfl | rfl | rfl
    · exact congrArg Prod.fst heq
    · rw [← hy₁.2, ← hy₂.2]; exact congrArg Prod.fst heq
    · exact congrArg Prod.snd heq
  have hcard_I : I.card = 2 * M + 1 := by rw [Int.card_Icc]; omega
  calc _ ≤ (I ×ˢ I).card := hcard_eq
    _ = (2 * M + 1) ^ 2 := by rw [Finset.card_product, hcard_I, sq]
    _ ≤ (3 * M) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ = 9 * M ^ 2 := by ring

private lemma card_box3_not_injective_le {M : ℕ} (hM : 1 ≤ M) :
    ((Fintype.piFinset fun _ : Fin 3 ↦ Finset.Icc (-(M : ℤ)) (M : ℤ)).filter
      (fun y : Fin 3 → ℤ ↦ ¬ Function.Injective y)).card ≤ 27 * M ^ 2 := by
  classical
  set Box3 := Fintype.piFinset fun _ : Fin 3 ↦ Finset.Icc (-(M : ℤ)) (M : ℤ)
  have h3 : ∀ a b : Fin 3, a ≠ b → (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 2) ∨
      (a = 2 ∧ b = 0) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) := by decide
  have hsub : Box3.filter (fun y ↦ ¬ Function.Injective y) ⊆
      (Box3.filter (fun y ↦ y 0 = y 1) ∪ Box3.filter (fun y ↦ y 0 = y 2)) ∪
        Box3.filter (fun y ↦ y 1 = y 2) := by
    intro y hy; rcases Finset.mem_filter.mp hy with ⟨hy_box, hninj⟩
    simp only [Function.Injective, not_forall] at hninj; obtain ⟨a, b, hab, hne⟩ := hninj
    simp only [Finset.mem_union, Finset.mem_filter, hy_box, true_and]
    rcases h3 a b hne with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
  have hle := (Finset.card_le_card hsub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have h01 := card_box3_eq_pair_le hM (i := 0) (j := 1) (by decide)
  have h02 := card_box3_eq_pair_le hM (i := 0) (j := 2) (by decide)
  have h12 := card_box3_eq_pair_le hM (i := 1) (j := 2) (by decide)
  dsimp only [Box3] at hle ⊢; omega

private lemma sum_special_inner_eq [DecidablePred IsSixCubesSpecial]
    {ν : (Fin 3 → ℝ) → ℝ} (hvc : IsVeryCleanWeight ν)
    (hsym : IsPermSymmetricWeight ν) {M X d : ℕ} {y : Fin 3 → ℤ}
    (hy : y ∈ Fintype.piFinset fun _ : Fin 3 ↦ Finset.Icc (-(M : ℤ)) (M : ℤ))
    (hν0 : ν (fun i ↦ (y i : ℝ) / (X : ℝ)) ≠ 0) :
    (∑ z ∈ Fintype.piFinset fun _ : Fin 3 ↦ Finset.Icc (-(M : ℤ)) (M : ℤ),
        if IsSixCubesSpecial (appendThree y z) ∧ (d : ℤ) ∣ sumThreeCubes y ∧
            (d : ℤ) ∣ sumThreeCubes z then
          ν (fun i ↦ (y i : ℝ) / (X : ℝ)) * ν (fun i ↦ (z i : ℝ) / (X : ℝ)) else 0) =
      ((Finset.univ.image (fun σ : Equiv.Perm (Fin 3) ↦ y ∘ σ)).card : ℝ) *
        (if (d : ℤ) ∣ sumThreeCubes y then (ν (fun i ↦ (y i : ℝ) / (X : ℝ))) ^ 2 else 0) := by
  classical
  set Box3 := Fintype.piFinset fun _ : Fin 3 ↦ Finset.Icc (-(M : ℤ)) (M : ℤ)
  have hpair : ∀ i j : Fin 3, i ≠ j → y i + y j ≠ 0 := fun i j hij hsum ↦
    hvc.pair_sum_ne_zero (subset_tsupport ν (Function.mem_support.mpr hν0)) hij (by
      rw [← add_div, ← Int.cast_add, hsum, Int.cast_zero, zero_div])
  have hfilt : Box3.filter (fun z ↦ IsSixCubesSpecial (appendThree y z)) =
      Finset.univ.image (fun σ : Equiv.Perm (Fin 3) ↦ y ∘ σ) := by
    ext z; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, hsp⟩
      rw [isSixCubesSpecial_iff_isSignedPermPaired,
        isSignedPermPaired_iff_exists_perm_of_pair_sum_ne_zero
          (by simpa only [firstThree_appendThree] using hpair)] at hsp
      obtain ⟨σ, hσ⟩ := hsp
      exact ⟨σ.symm, funext fun i ↦ by
        simpa [Function.comp, firstThree_appendThree, lastThree_appendThree] using hσ (σ.symm i)⟩
    · rintro ⟨σ, rfl⟩
      refine ⟨Fintype.mem_piFinset.mpr fun i ↦ Fintype.mem_piFinset.mp hy (σ i), ?_⟩
      rw [isSixCubesSpecial_iff_isSignedPermPaired,
        isSignedPermPaired_iff_exists_perm_of_pair_sum_ne_zero
          (by simpa only [firstThree_appendThree] using hpair)]
      exact ⟨σ.symm, fun i ↦ by simp⟩
  rw [show (∑ z ∈ Box3, if IsSixCubesSpecial (appendThree y z) ∧ (d : ℤ) ∣ sumThreeCubes y ∧
          (d : ℤ) ∣ sumThreeCubes z then
        ν (fun i ↦ (y i : ℝ) / (X : ℝ)) * ν (fun i ↦ (z i : ℝ) / (X : ℝ)) else 0) =
      ∑ z ∈ Box3.filter (fun z ↦ IsSixCubesSpecial (appendThree y z)),
        if (d : ℤ) ∣ sumThreeCubes y ∧ (d : ℤ) ∣ sumThreeCubes z then
          ν (fun i ↦ (y i : ℝ) / (X : ℝ)) * ν (fun i ↦ (z i : ℝ) / (X : ℝ)) else 0 by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun z _ ↦ by
        by_cases h : IsSixCubesSpecial (appendThree y z) <;>
          simp only [h, true_and, false_and, ↓reduceIte],
    hfilt]
  have hconst : ∀ z ∈ Finset.univ.image (fun σ : Equiv.Perm (Fin 3) ↦ y ∘ σ),
      (if (d : ℤ) ∣ sumThreeCubes y ∧ (d : ℤ) ∣ sumThreeCubes z then
        ν (fun i ↦ (y i : ℝ) / (X : ℝ)) * ν (fun i ↦ (z i : ℝ) / (X : ℝ)) else 0) =
        if (d : ℤ) ∣ sumThreeCubes y then (ν (fun i ↦ (y i : ℝ) / (X : ℝ))) ^ 2 else 0 := by
    intro z hz; obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hz
    have hνσ : ν (fun i ↦ ((y ∘ σ) i : ℝ) / (X : ℝ)) = ν (fun i ↦ (y i : ℝ) / (X : ℝ)) :=
      isPermSymmetricWeight_iff.mp hsym σ (fun i ↦ (y i : ℝ) / (X : ℝ))
    simp only [sumThreeCubes_comp_perm σ y, and_self, hνσ, sq]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]

/-- Special-point evaluation for very clean, $S_3$-symmetric weights: the special-subspace sum
equals $6 \sum_{d \mid F_0(y)} \nu(y / X)^2 + O(\|\nu\|_{0, \infty}^2 (B(\nu) X)^2)$. -/
theorem exists_pos_abs_sixCubesSpecialCount_tensorSquareWeight_sub_le :
    ∃ C : ℝ, 0 < C ∧
      ∀ ν : (Fin 3 → ℝ) → ℝ, ContDiff ℝ ∞ ν → HasCompactSupport ν →
        IsVeryCleanWeight ν → IsPermSymmetricWeight ν →
        ∀ {X d : ℕ}, 1 ≤ X → 1 ≤ d →
          |sixCubesSpecialCount (tensorSquareWeight ν) X d -
              6 * ∑' y : Fin 3 → ℤ,
                if (d : ℤ) ∣ sumThreeCubes y then (ν (fun i ↦ (y i : ℝ) / (X : ℝ))) ^ 2
                else 0| ≤
            C * sobolevSupNorm 0 ν ^ 2 * ((annularSupportBound ν : ℝ) * (X : ℝ)) ^ 2 := by
  classical
  refine ⟨162, by norm_num, fun ν hν hsupp hvc hsym {X d} hX hd ↦ ?_⟩
  set B := annularSupportBound ν
  have hB : IsAnnularSupportBound ν B :=
    isAnnularSupportBound_annularSupportBound hsupp hvc.zero_notMem_tsupport
  set M : ℕ := B * X
  set Box3 := Fintype.piFinset fun _ : Fin 3 ↦ Finset.Icc (-(M : ℤ)) (M : ℤ)
  have hsp_eq : sixCubesSpecialCount (tensorSquareWeight ν) X d =
      ∑ y ∈ Box3, ∑ z ∈ Box3,
        if IsSixCubesSpecial (appendThree y z) ∧ (d : ℤ) ∣ sumThreeCubes y ∧
            (d : ℤ) ∣ sumThreeCubes z then
          ν (fun i ↦ (y i : ℝ) / (X : ℝ)) * ν (fun i ↦ (z i : ℝ) / (X : ℝ)) else 0 := by
    rw [sixCubesSpecialCount_eq_sum_Icc_of_isAnnularSupportBound
      (isAnnularSupportBound_tensorSquareWeight hB) hX d,
      show (-(B * X : ℤ)) = -(M : ℤ) by simp [M], show (B * X : ℤ) = (M : ℤ) by simp [M],
      sum_boxSix_eq_prod_boxThree]
    refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
    simp only [firstThree_appendThree, lastThree_appendThree]
    split_ifs with h
    · rw [tensorSquareWeight_apply]
      congr 1 <;> [congr 1; congr 1] <;> ext i <;>
        simp [firstThree_apply, lastThree_apply, appendThree_castAdd, appendThree_addNat]
    · rfl
  rw [hsp_eq, tsum_eq_sum (s := Box3) fun y hy ↦ by
        split_ifs
        · rw [weight_div_eq_zero_of_notMem_box hB hX hy, sq, mul_zero]
        · rfl,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  let D_y : (Fin 3 → ℤ) → ℝ := fun y ↦
    (∑ z ∈ Box3, if IsSixCubesSpecial (appendThree y z) ∧ (d : ℤ) ∣ sumThreeCubes y ∧
          (d : ℤ) ∣ sumThreeCubes z then
        ν (fun i ↦ (y i : ℝ) / (X : ℝ)) * ν (fun i ↦ (z i : ℝ) / (X : ℝ)) else 0) -
      6 * (if (d : ℤ) ∣ sumThreeCubes y then (ν (fun i ↦ (y i : ℝ) / (X : ℝ))) ^ 2 else 0)
  have hzero_inj : ∀ y ∈ Box3, Function.Injective y → D_y y = 0 := fun y hy hinj ↦ by
    dsimp only [D_y]
    by_cases hν0 : ν (fun i ↦ (y i : ℝ) / (X : ℝ)) = 0
    · simp [hν0]
    · rw [sum_special_inner_eq hvc hsym hy hν0]
      have hcard6 : (Finset.univ.image (fun σ : Equiv.Perm (Fin 3) ↦ y ∘ σ)).card = 6 := by
        rw [Finset.card_image_of_injective (f := fun σ : Equiv.Perm (Fin 3) ↦ y ∘ σ) _
            (fun σ₁ σ₂ h ↦ Equiv.ext fun i ↦ hinj (congrFun h i)),
          Finset.card_univ, Fintype.card_perm, Fintype.card_fin]; decide
      rw [hcard6]; norm_num
  change |∑ y ∈ Box3, D_y y| ≤ _
  rw [show ∑ y ∈ Box3, D_y y = ∑ y ∈ Box3.filter (fun y ↦ ¬ Function.Injective y), D_y y by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    split_ifs with h
    · exact hzero_inj y hy h
    · rfl]
  have hterm_bd : ∀ y ∈ Box3.filter (fun y ↦ ¬ Function.Injective y),
      |D_y y| ≤ 6 * sobolevSupNorm 0 ν ^ 2 := fun y hy ↦ by
    by_cases hν0 : ν (fun i ↦ (y i : ℝ) / (X : ℝ)) = 0
    · rw [show D_y y = 0 by dsimp only [D_y]; simp [hν0], abs_zero]; positivity
    · dsimp only [D_y]
      rw [sum_special_inner_eq hvc hsym (Finset.mem_filter.mp hy).1 hν0, ← sub_mul, abs_mul]
      set orb := Finset.univ.image (fun σ : Equiv.Perm (Fin 3) ↦ y ∘ σ)
      have hcard_le6 : (orb.card : ℝ) ≤ 6 := by
        exact_mod_cast (Finset.card_image_le.trans (by
          rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]; decide) : orb.card ≤ 6)
      have habs_c : |(orb.card : ℝ) - 6| ≤ 6 :=
        abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) orb.card], by linarith⟩
      have hν_bd : |if (d : ℤ) ∣ sumThreeCubes y then
          (ν (fun i ↦ (y i : ℝ) / (X : ℝ))) ^ 2 else 0| ≤ sobolevSupNorm 0 ν ^ 2 := by
        split_ifs
        · rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _)
            (abs_apply_le_sobolevSupNorm_zero hν.continuous hsupp _) 2
        · rw [abs_zero]; positivity
      exact mul_le_mul habs_c hν_bd (abs_nonneg _) (by norm_num)
  calc |∑ y ∈ Box3.filter (fun y ↦ ¬ Function.Injective y), D_y y|
      ≤ ∑ y ∈ Box3.filter (fun y ↦ ¬ Function.Injective y), |D_y y| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ((Box3.filter (fun y ↦ ¬ Function.Injective y)).card : ℝ) *
          (6 * sobolevSupNorm 0 ν ^ 2) :=
        (Finset.sum_le_sum hterm_bd).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    _ ≤ (27 * (M : ℝ) ^ 2) * (6 * sobolevSupNorm 0 ν ^ 2) :=
        mul_le_mul_of_nonneg_right
          (by exact_mod_cast card_box3_not_injective_le (Nat.mul_pos (one_le_annularSupportBound ν)
            hX)) (by positivity)
    _ = 162 * sobolevSupNorm 0 ν ^ 2 * ((B : ℝ) * (X : ℝ)) ^ 2 := by
        simp only [M, Nat.cast_mul]; ring

/-! ### 4. Conditional Variance Bound over Primes (Theorem 2.14) -/

private lemma exists_pos_abs_approxVariance_sub_l2_le {ξ : ℕ} (hξ : ξ = 0 ∨ ξ = 1) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ9 : δ < 9 / 10) {k : ℕ} (hk : 5000 ≤ k)
    (hHLH : SixCubesQuantitativeHLHConjecture ξ δ k) :
    ∃ C : ℝ, 0 < C ∧
      ∀ ν : (Fin 3 → ℝ) → ℝ, ContDiff ℝ ∞ ν → HasCompactSupport ν →
        IsVeryCleanWeight ν → IsPermSymmetricWeight ν →
        ∀ {X K d : ℕ}, 1 ≤ X → 1 ≤ K → 1 ≤ d →
          (K : ℝ) ≤ (X : ℝ) ^ ((9 : ℝ) / 10 - δ) →
          (d : ℝ) ≤ (X : ℝ) ^ ((ξ : ℝ) * δ) →
          |approxVariance ν X K d - 6 * rhoCubicZero d * (X : ℝ) ^ 3 * l2NormSq ν| ≤
            C * ((X : ℝ) ^ (3 - δ) + (X : ℝ) ^ (3 + 2 * δ) * (K : ℝ) ^ (-(2 : ℝ) / 3)) *
              sobolevSupNorm k ν ^ 2 * (annularSupportBound ν : ℝ) ^ k := by
  obtain ⟨C₂, hC₂, hThm213⟩ := exists_pos_abs_approxVariance_sub_le
  obtain ⟨C₁, hC₁, hVar⟩ := hThm213 (ε := δ / 3) (by linarith)
  obtain ⟨C_σ, hC_σ, hσ_bd⟩ := exists_sixCubesRealDensity_tensorSquareWeight_le
  obtain ⟨C_hlh, hC_hlh, hHLH_bd⟩ := sixCubesQuantitativeHLHConjecture_iff.mp hHLH
  obtain ⟨C_sp, hC_sp, hSp_bd⟩ := exists_pos_abs_sixCubesSpecialCount_tensorSquareWeight_sub_le
  obtain ⟨C_l2, hC_l2, hL2_bd⟩ := exists_abs_tsum_sq_modEq_sub_l2NormSq_le (k := k) (by omega)
  refine ⟨C₁ * C_σ + C₂ + C_hlh + C_sp + 6 * C_l2, by positivity,
    fun ν hν hsupp hvc hsym {X K d} hX hK hd hKX hdX ↦ ?_⟩
  set B := annularSupportBound ν
  have h0 : (0 : Fin 3 → ℝ) ∉ tsupport ν := hvc.zero_notMem_tsupport
  have hB : IsAnnularSupportBound ν B := isAnnularSupportBound_annularSupportBound hsupp h0
  have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast one_le_annularSupportBound ν
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hXpos : (0 : ℝ) < (X : ℝ) := by linarith
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hd_le_Xδ : (d : ℝ) ≤ (X : ℝ) ^ δ :=
    hdX.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by rcases hξ with rfl | rfl <;> simp [hδ0.le]))
  have hKd : (K : ℝ) * (d : ℝ) ≤ (X : ℝ) ^ ((9 : ℝ) / 10) :=
    (mul_le_mul hKX hd_le_Xδ (by positivity) (by positivity)).trans_eq
      (by rw [← Real.rpow_add hXpos]; ring_nf)
  have hK_le_X : (K : ℝ) ≤ (X : ℝ) :=
    hKX.trans ((Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)).trans_eq (Real.rpow_one _))
  have hsob0 : sobolevSupNorm 0 ν ^ 2 ≤ sobolevSupNorm k ν ^ 2 :=
    pow_le_pow_left₀ (sobolevSupNorm_nonneg 0 ν) (sobolevSupNorm_mono (Nat.zero_le k) ν) 2
  have hsob100 : sobolevSupNorm 100 ν ^ 2 ≤ sobolevSupNorm k ν ^ 2 :=
    pow_le_pow_left₀ (sobolevSupNorm_nonneg 100 ν) (sobolevSupNorm_mono (by omega) ν) 2
  set W : ℝ := sobolevSupNorm k ν ^ 2 * (B : ℝ) ^ k
  have h1' : |approxVariance ν X K d -
      (sixCubesPointCount (tensorSquareWeight ν) X d -
        sixCubesSingularSeries d * sixCubesRealDensity (tensorSquareWeight ν) * (X : ℝ) ^ 3)| ≤
      (C₁ * C_σ * ((X : ℝ) ^ (3 + 2 * δ) * (K : ℝ) ^ (-(2 : ℝ) / 3)) +
        C₂ * (X : ℝ) ^ (3 - δ)) * W := by
    refine (hVar ν hν hsupp h0 hX hK hd hKd).trans ?_
    have hterm1 : C₁ * (d : ℝ) ^ ((5 : ℝ) / 3) * (K : ℝ) ^ (-(2 : ℝ) / 3 + δ / 3) *
        sixCubesRealDensity (tensorSquareWeight ν) * (X : ℝ) ^ 3 ≤
        C₁ * C_σ * ((X : ℝ) ^ (3 + 2 * δ) * (K : ℝ) ^ (-(2 : ℝ) / 3)) * W := by
      have hd53 : (d : ℝ) ^ ((5 : ℝ) / 3) ≤ (X : ℝ) ^ (5 * δ / 3) :=
        (Real.rpow_le_rpow (by positivity) hd_le_Xδ (by norm_num)).trans_eq
          (by rw [← Real.rpow_mul hXpos.le]; ring_nf)
      have hprod_dK : (d : ℝ) ^ ((5 : ℝ) / 3) * (K : ℝ) ^ (δ / 3) * (X : ℝ) ^ (3 : ℕ) ≤
          (X : ℝ) ^ (3 + 2 * δ) :=
        (mul_le_mul_of_nonneg_right (mul_le_mul hd53
          (Real.rpow_le_rpow (by positivity) hK_le_X (by linarith)) (by positivity) (by positivity))
          (by positivity)).trans_eq
            (by rw [← Real.rpow_natCast, ← Real.rpow_add hXpos, ← Real.rpow_add hXpos]; ring_nf)
      have hσ_k : sixCubesRealDensity (tensorSquareWeight ν) ≤ C_σ * W := by
        refine (hσ_bd ν hν hsupp h0).trans ?_
        have hB11 : (B : ℝ) ^ 11 ≤ (B : ℝ) ^ k := pow_le_pow_right₀ hB1 (by omega)
        dsimp only [W]; rw [← mul_assoc]; gcongr
      have hσ_nn := sixCubesRealDensity_tensorSquareWeight_nonneg hν hsupp h0
      calc C₁ * (d : ℝ) ^ ((5 : ℝ) / 3) * (K : ℝ) ^ (-(2 : ℝ) / 3 + δ / 3) *
            sixCubesRealDensity (tensorSquareWeight ν) * (X : ℝ) ^ 3
          = C₁ * ((d : ℝ) ^ ((5 : ℝ) / 3) * (K : ℝ) ^ (δ / 3) * (X : ℝ) ^ 3) *
              (K : ℝ) ^ (-(2 : ℝ) / 3) * sixCubesRealDensity (tensorSquareWeight ν) := by
            rw [Real.rpow_add hKpos]; ring
        _ ≤ C₁ * (X : ℝ) ^ (3 + 2 * δ) * (K : ℝ) ^ (-(2 : ℝ) / 3) * (C_σ * W) :=
            mul_le_mul (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hprod_dK hC₁.le) (by positivity))
              hσ_k hσ_nn (by positivity)
        _ = C₁ * C_σ * ((X : ℝ) ^ (3 + 2 * δ) * (K : ℝ) ^ (-(2 : ℝ) / 3)) * W := by ring
    have hterm2 : C₂ * sobolevSupNorm 100 ν ^ 2 * (B : ℝ) ^ 5000 ≤
        C₂ * (X : ℝ) ^ (3 - δ) * W := by
      have h1X : (1 : ℝ) ≤ (X : ℝ) ^ (3 - δ) := Real.one_le_rpow hX1 (by linarith)
      have hB5 : (B : ℝ) ^ 5000 ≤ (B : ℝ) ^ k := pow_le_pow_right₀ hB1 hk
      dsimp only [W]
      calc C₂ * sobolevSupNorm 100 ν ^ 2 * (B : ℝ) ^ 5000
          = C₂ * 1 * (sobolevSupNorm 100 ν ^ 2 * (B : ℝ) ^ 5000) := by ring
        _ ≤ C₂ * (X : ℝ) ^ (3 - δ) * (sobolevSupNorm k ν ^ 2 * (B : ℝ) ^ k) := by gcongr
    linarith
  have h2 : |sixCubesHLHError (tensorSquareWeight ν) X d| ≤ C_hlh * (X : ℝ) ^ (3 - δ) * W := by
    refine (hHLH_bd (tensorSquareWeight ν) (contDiff_tensorSquareWeight hν)
      (hasCompactSupport_tensorSquareWeight hsupp)
      (IsCleanWeight.tensorSquareWeight hvc.isCleanWeight) X d hX hd hdX).trans ?_
    have hsw := sobolevSupNorm_tensorSquareWeight_le k hν hsupp
    have hBw : (annularSupportBound (tensorSquareWeight ν) : ℝ) ^ k ≤ (B : ℝ) ^ k :=
      pow_le_pow_left₀ (Nat.cast_nonneg _)
        (by exact_mod_cast annularSupportBound_tensorSquareWeight_le hsupp h0) k
    have hmul : C_hlh * sobolevSupNorm k (tensorSquareWeight ν) *
        (annularSupportBound (tensorSquareWeight ν) : ℝ) ^ k * (X : ℝ) ^ (3 - δ) ≤
        C_hlh * sobolevSupNorm k ν ^ 2 * (B : ℝ) ^ k * (X : ℝ) ^ (3 - δ) := by gcongr
    dsimp only [W]; linarith
  have h3 : |sixCubesSpecialCount (tensorSquareWeight ν) X d -
      6 * ∑' y : Fin 3 → ℤ,
        if (d : ℤ) ∣ sumThreeCubes y then (ν (fun i ↦ (y i : ℝ) / (X : ℝ))) ^ 2 else 0| ≤
      C_sp * (X : ℝ) ^ (3 - δ) * W := by
    refine (hSp_bd ν hν hsupp hvc hsym hX hd).trans ?_
    have hX2 : (X : ℝ) ^ (2 : ℕ) ≤ (X : ℝ) ^ (3 - δ) := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num; linarith)
    have hB2 : (B : ℝ) ^ 2 ≤ (B : ℝ) ^ k := pow_le_pow_right₀ hB1 (by omega)
    dsimp only [W]
    calc C_sp * sobolevSupNorm 0 ν ^ 2 * ((B : ℝ) * (X : ℝ)) ^ 2
        = C_sp * (X : ℝ) ^ (2 : ℕ) * (sobolevSupNorm 0 ν ^ 2 * (B : ℝ) ^ 2) := by ring
      _ ≤ C_sp * (X : ℝ) ^ (3 - δ) * (sobolevSupNorm k ν ^ 2 * (B : ℝ) ^ k) := by gcongr
  have h4 : |6 * (∑' y : Fin 3 → ℤ,
        if (d : ℤ) ∣ sumThreeCubes y then (ν (fun i ↦ (y i : ℝ) / (X : ℝ))) ^ 2 else 0) -
      6 * rhoCubicZero d * (X : ℝ) ^ 3 * l2NormSq ν| ≤ 6 * C_l2 * (X : ℝ) ^ (3 - δ) * W := by
    set E_d := (Fintype.piFinset fun _ : Fin 3 ↦ Finset.range d).filter
      (fun e ↦ (d : ℤ) ∣ sumThreeCubes (fun i ↦ (e i : ℤ)))
    set Box3 := Fintype.piFinset fun _ : Fin 3 ↦ Finset.Icc (-((B * X : ℕ) : ℤ)) (B * X : ℕ)
    have htsum_split :
        (∑' y : Fin 3 → ℤ,
            if (d : ℤ) ∣ sumThreeCubes y then (ν (fun i ↦ (y i : ℝ) / (X : ℝ))) ^ 2 else 0) =
          ∑ e ∈ E_d, ∑' y : Fin 3 → ℤ,
            if (∀ i, y i ≡ (e i : ℤ) [ZMOD (d : ℤ)]) then
              (ν (fun i ↦ (y i : ℝ) / (X : ℝ))) ^ 2 else 0 := by
      rw [tsum_eq_sum (s := Box3) fun y hy ↦ by
            split_ifs
            · rw [weight_div_eq_zero_of_notMem_box hB hX hy, sq, mul_zero]
            · rfl,
        ← Finset.sum_filter, sum_box_dvd_eq_sum_range_modEq hd (dvd_refl d)]
      refine Finset.sum_congr rfl fun e _ ↦ by
        rw [Finset.sum_filter]
        exact (tsum_eq_sum fun y hy ↦ by
          split_ifs
          · rw [weight_div_eq_zero_of_notMem_box hB hX hy, sq, mul_zero]
          · rfl).symm
    have hmain_eq : rhoCubicZero d * (X : ℝ) ^ 3 * l2NormSq ν =
        ∑ _e ∈ E_d, (X : ℝ) ^ 3 * l2NormSq ν / (d : ℝ) ^ 3 := by
      rw [Finset.sum_const, nsmul_eq_mul, card_modThreeBox_zero_eq d hd]
      have hd0 : (d : ℝ) ≠ 0 := by positivity
      field_simp
    rw [show 6 * (∑' y : Fin 3 → ℤ,
          if (d : ℤ) ∣ sumThreeCubes y then (ν (fun i ↦ (y i : ℝ) / (X : ℝ))) ^ 2 else 0) -
        6 * rhoCubicZero d * (X : ℝ) ^ 3 * l2NormSq ν =
      6 * ∑ e ∈ E_d, ((∑' y : Fin 3 → ℤ, if (∀ i, y i ≡ (e i : ℤ) [ZMOD (d : ℤ)]) then
            (ν (fun i ↦ (y i : ℝ) / (X : ℝ))) ^ 2 else 0) -
          (X : ℝ) ^ 3 * l2NormSq ν / (d : ℝ) ^ 3) by
        rw [htsum_split, Finset.sum_sub_distrib, ← hmain_eq]; ring,
      abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)]
    have hsum_e : ∑ e ∈ E_d,
        |(∑' y : Fin 3 → ℤ, if (∀ i, y i ≡ (e i : ℤ) [ZMOD (d : ℤ)]) then
              (ν (fun i ↦ (y i : ℝ) / (X : ℝ))) ^ 2 else 0) -
            (X : ℝ) ^ 3 * l2NormSq ν / (d : ℝ) ^ 3| ≤
        (d : ℝ) ^ 3 * (C_l2 * sobolevSupNorm k ν ^ 2 * (B : ℝ) ^ 3 /
          ((X : ℝ) / (d : ℝ)) ^ (k - 3)) := by
      refine (Finset.sum_le_sum fun e _ ↦ hL2_bd ν hν hsupp h0 hX hd (fun i ↦ (e i : ℤ))).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, card_modThreeBox_zero_eq d hd]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (by positivity) (rhoCubicZero_le_one d)) (by positivity)
    have hratio : (d : ℝ) ^ 3 / ((X : ℝ) / (d : ℝ)) ^ (k - 3) ≤ (X : ℝ) ^ (3 - δ) := by
      have hd_le_9 : (d : ℝ) ≤ (X : ℝ) ^ ((9 : ℝ) / 10) :=
        hd_le_Xδ.trans (Real.rpow_le_rpow_of_exponent_le hX1 hδ9.le)
      rw [show (d : ℝ) ^ 3 / ((X : ℝ) / (d : ℝ)) ^ (k - 3) = (d : ℝ) ^ k / (X : ℝ) ^ (k - 3) by
          rw [div_pow, div_div_eq_mul_div, ← pow_add, show 3 + (k - 3) = k by omega],
        div_le_iff₀ (by positivity)]
      calc (d : ℝ) ^ k ≤ ((X : ℝ) ^ ((9 : ℝ) / 10)) ^ k :=
            pow_le_pow_left₀ (by positivity) hd_le_9 k
        _ = (X : ℝ) ^ ((9 : ℝ) / 10 * (k : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]
        _ ≤ (X : ℝ) ^ ((3 - δ) + ((k - 3 : ℕ) : ℝ)) := by
            refine Real.rpow_le_rpow_of_exponent_le hX1 ?_
            have : ((k - 3 : ℕ) : ℝ) = (k : ℝ) - 3 := by rw [Nat.cast_sub (by omega)]; norm_num
            have : (5000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
            linarith
        _ = (X : ℝ) ^ (3 - δ) * (X : ℝ) ^ (k - 3) := by
            rw [Real.rpow_add hXpos, Real.rpow_natCast]
    have hB3 : (B : ℝ) ^ 3 ≤ (B : ℝ) ^ k := pow_le_pow_right₀ hB1 (by omega)
    refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans hsum_e)
      (by norm_num)).trans ?_
    dsimp only [W]
    calc 6 * ((d : ℝ) ^ 3 * (C_l2 * sobolevSupNorm k ν ^ 2 * (B : ℝ) ^ 3 /
            ((X : ℝ) / (d : ℝ)) ^ (k - 3)))
        = 6 * C_l2 * ((d : ℝ) ^ 3 / ((X : ℝ) / (d : ℝ)) ^ (k - 3)) *
            (sobolevSupNorm k ν ^ 2 * (B : ℝ) ^ 3) := by ring
      _ ≤ 6 * C_l2 * (X : ℝ) ^ (3 - δ) * (sobolevSupNorm k ν ^ 2 * (B : ℝ) ^ k) := by gcongr
  set T1 : ℝ := approxVariance ν X K d - (sixCubesPointCount (tensorSquareWeight ν) X d -
    sixCubesSingularSeries d * sixCubesRealDensity (tensorSquareWeight ν) * (X : ℝ) ^ 3)
  set T2 : ℝ := sixCubesHLHError (tensorSquareWeight ν) X d
  set T3 : ℝ := sixCubesSpecialCount (tensorSquareWeight ν) X d -
    6 * ∑' y : Fin 3 → ℤ, if (d : ℤ) ∣ sumThreeCubes y then
      (ν (fun i ↦ (y i : ℝ) / (X : ℝ))) ^ 2 else 0
  set T4 : ℝ := 6 * (∑' y : Fin 3 → ℤ, if (d : ℤ) ∣ sumThreeCubes y then
      (ν (fun i ↦ (y i : ℝ) / (X : ℝ))) ^ 2 else 0) -
    6 * rhoCubicZero d * (X : ℝ) ^ 3 * l2NormSq ν
  rw [show approxVariance ν X K d - 6 * rhoCubicZero d * (X : ℝ) ^ 3 * l2NormSq ν =
      T1 + T2 + T3 + T4 by dsimp only [T1, T2, T3, T4]; rw [sixCubesHLHError_def]; ring]
  have htri : |T1 + T2 + T3 + T4| ≤ |T1| + |T2| + |T3| + |T4| :=
    (abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
  set A1 : ℝ := (X : ℝ) ^ (3 - δ)
  set A2 : ℝ := (X : ℝ) ^ (3 + 2 * δ) * (K : ℝ) ^ (-(2 : ℝ) / 3)
  have hbound_A : (C₂ + C_hlh + C_sp + 6 * C_l2) * A1 + (C₁ * C_σ) * A2 ≤
      (C₁ * C_σ + C₂ + C_hlh + C_sp + 6 * C_l2) * (A1 + A2) := by
    nlinarith [mul_nonneg (show 0 ≤ C₁ * C_σ by positivity) (by positivity : 0 ≤ A1),
      mul_nonneg (show 0 ≤ C₂ + C_hlh + C_sp + 6 * C_l2 by positivity) (by positivity : 0 ≤ A2)]
  have hmul := mul_le_mul_of_nonneg_right hbound_A (by positivity : 0 ≤ W)
  dsimp only [W] at hmul; linarith

private lemma tsum_int_natAbs_eq_sum_Icc {M : ℕ} {f : ℤ → ℝ}
    (hf : ∀ a : ℤ, M < a.natAbs → f a = 0) (Q : ℕ → Prop) [DecidablePred Q] :
    (∑' a : ℤ, if Q a.natAbs then f a else 0) =
      ∑ n ∈ Finset.Icc 0 M,
        if Q n then (if n = 0 then f 0 else f (n : ℤ) + f (-(n : ℤ))) else 0 := by
  rw [tsum_eq_sum (s := Finset.Icc (-(M : ℤ)) (M : ℤ)) fun a ha ↦ by
    split_ifs
    · exact hf a (by rw [Finset.mem_Icc, not_and_or, not_le, not_le] at ha; omega)
    · rfl]
  set posS := (Finset.Icc 1 M).image (fun n : ℕ ↦ (n : ℤ))
  set negS := (Finset.Icc 1 M).image (fun n : ℕ ↦ -(n : ℤ))
  have hU : Finset.Icc (-(M : ℤ)) (M : ℤ) = ({0} ∪ posS) ∪ negS := by
    ext a
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton, Finset.mem_image, posS, negS]
    refine ⟨fun ha ↦ ?_, by rintro ((rfl | ⟨n, ⟨_, _⟩, rfl⟩) | ⟨n, ⟨_, _⟩, rfl⟩) <;> omega⟩
    rcases lt_trichotomy a 0 with hlt | rfl | hgt
    · exact Or.inr ⟨a.natAbs, ⟨by omega, by omega⟩, by omega⟩
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr ⟨a.natAbs, ⟨by omega, by omega⟩, by omega⟩)
  have hd1 : Disjoint ({0} : Finset ℤ) posS := by rw [Finset.disjoint_singleton_left]; simp [posS]
  have hd2 : Disjoint ({0} ∪ posS) negS := by
    rw [Finset.disjoint_left]; intro a ha1 ha2
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_Icc, posS,
      negS] at ha1 ha2
    rcases ha2 with ⟨n, ⟨_, _⟩, rfl⟩
    rcases ha1 with h0 | ⟨m, ⟨_, _⟩, _⟩ <;> omega
  rw [hU, Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton,
    Finset.sum_image (fun _ _ _ _ h ↦ by exact_mod_cast h),
    Finset.sum_image (fun _ _ _ _ h ↦ by omega),
    show Finset.Icc 0 M = insert 0 (Finset.Icc 1 M) by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.sum_insert (by simp), add_assoc, ← Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) (by simp) (Finset.sum_congr rfl fun n hn ↦ ?_)
  have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
  simp only [Int.natAbs_natCast, Int.natAbs_neg, ite_eq_right_iff.mpr fun h ↦ absurd h hn0]
  split_ifs <;> ring

private lemma tauThree_le_card_divisors_sq (d : ℕ) : Nat.tauThree d ≤ d.divisors.card ^ 2 := by
  rw [Nat.tauThree_eq_sum_divisors_card]
  exact (Finset.sum_le_sum fun a ha ↦ Finset.card_le_card
    (Nat.divisors_subset_of_dvd (Nat.ne_zero_of_mem_divisors ha)
      (Nat.dvd_of_mem_divisors ha))).trans_eq (by rw [Finset.sum_const, smul_eq_mul, sq])

private lemma rpow_err_le_two_div_min {X K : ℕ} (hX : 1 ≤ X) (hK : 1 ≤ K) {δ α : ℝ}
    (hδ0 : 0 < δ) (hα : α ≤ 10 / 11) :
    (X : ℝ) ^ (α * δ) * ((X : ℝ) ^ (3 - δ) + (X : ℝ) ^ (3 + 2 * δ) * (K : ℝ) ^ (-(2 : ℝ) / 3)) ≤
      2 * (X : ℝ) ^ 3 /
        min ((X : ℝ) ^ (δ / 11)) ((K : ℝ) ^ ((2 : ℝ) / 3) * (X : ℝ) ^ (-3 * δ)) := by
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hXpos : (0 : ℝ) < (X : ℝ) := by linarith
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have h1a : (X : ℝ) ^ (α * δ) * (X : ℝ) ^ (3 - δ) ≤ (X : ℝ) ^ 3 * ((X : ℝ) ^ (δ / 11))⁻¹ := by
    rw [← Real.rpow_add hXpos, ← Real.rpow_neg hXpos.le, ← Real.rpow_natCast, ← Real.rpow_add hXpos]
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by nlinarith)
  have h1b : (X : ℝ) ^ (α * δ) * ((X : ℝ) ^ (3 + 2 * δ) * (K : ℝ) ^ (-(2 : ℝ) / 3)) ≤
      (X : ℝ) ^ 3 * ((K : ℝ) ^ ((2 : ℝ) / 3) * (X : ℝ) ^ (-3 * δ))⁻¹ := by
    rw [mul_inv, ← Real.rpow_neg hKpos.le, ← Real.rpow_neg hXpos.le, show -(-3 * δ) = 3 * δ by ring,
      ← mul_assoc, ← Real.rpow_add hXpos,
      show (X : ℝ) ^ (3 : ℕ) * ((K : ℝ) ^ (-((2 : ℝ) / 3)) * (X : ℝ) ^ (3 * δ)) =
        (X : ℝ) ^ (3 + 3 * δ) * (K : ℝ) ^ (-(2 : ℝ) / 3) by
        rw [← Real.rpow_natCast (X : ℝ) 3, neg_div, mul_comm ((K : ℝ) ^ _), ← mul_assoc,
          ← Real.rpow_add hXpos, Nat.cast_ofNat]]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hX1 (by nlinarith)) (by positivity)
  rw [mul_add]; refine (add_le_add h1a h1b).trans ?_; rw [← mul_add]
  set m : ℝ := min ((X : ℝ) ^ (δ / 11)) ((K : ℝ) ^ ((2 : ℝ) / 3) * (X : ℝ) ^ (-3 * δ))
  have hm : 0 < m := lt_min (by positivity) (by positivity)
  have hinv : ((X : ℝ) ^ (δ / 11))⁻¹ + ((K : ℝ) ^ ((2 : ℝ) / 3) * (X : ℝ) ^ (-3 * δ))⁻¹ ≤
      2 / m := by
    rw [div_eq_mul_inv 2 m]
    linarith [inv_anti₀ hm (min_le_left ((X : ℝ) ^ (δ / 11))
        ((K : ℝ) ^ ((2 : ℝ) / 3) * (X : ℝ) ^ (-3 * δ))),
      inv_anti₀ hm (min_le_right ((X : ℝ) ^ (δ / 11))
        ((K : ℝ) ^ ((2 : ℝ) / 3) * (X : ℝ) ^ (-3 * δ)))]
  exact (mul_le_mul_of_nonneg_left hinv (by positivity)).trans_eq (by ring)

/-- Conditional upper bound on the variance over integers coprime to
$P = \prod_{p < X^{\xi \hbar}} p$ under the quantitative Hardy--Littlewood--Hooley conjecture. -/
theorem exists_pos_sum_coprime_sq_le {ξ : ℕ} (hξ : ξ = 0 ∨ ξ = 1) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ9 : δ < 9 / 10) {k : ℕ} (hk : 5000 ≤ k) (hHLH : SixCubesQuantitativeHLHConjecture ξ δ k)
    {hbar : ℝ} (hhbar0 : 0 < hbar) (hhbar : hbar ≤ 9 * δ / 20) :
    ∃ C : ℝ, 0 < C ∧
      ∀ ν : (Fin 3 → ℝ) → ℝ, ContDiff ℝ ∞ ν → HasCompactSupport ν →
        IsVeryCleanWeight ν → IsPermSymmetricWeight ν →
        ∀ {X K : ℕ}, 2 ≤ X → 2 ≤ K → (K : ℝ) ≤ (X : ℝ) ^ ((9 : ℝ) / 10 - δ) →
          let P : ℕ :=
            ∏ p ∈ (Finset.range (Nat.ceil ((X : ℝ) ^ ((ξ : ℝ) * hbar)))).filter Nat.Prime, p
          (∑' a : ℤ,
            if Nat.Coprime a.natAbs P then
              (repCountWeighted a ν (X : ℝ) -
                truncatedSingularSeries a K * fiberRealDensity (a : ℝ) ν (X : ℝ)) ^ 2
            else 0) ≤
            C * ((X : ℝ) ^ 3 * l2NormSq ν / (Real.log (X : ℝ)) ^ ξ +
              (X : ℝ) ^ 3 * sobolevSupNorm k ν ^ 2 * (annularSupportBound ν : ℝ) ^ k /
                min ((X : ℝ) ^ (δ / 11)) ((K : ℝ) ^ ((2 : ℝ) / 3) * (X : ℝ) ^ (-3 * δ))) := by
  obtain ⟨C_r, hC_r, hEst⟩ := exists_pos_abs_approxVariance_sub_l2_le hξ hδ0 hδ9 hk hHLH
  rcases hξ with rfl | rfl
  · refine ⟨max 6 (2 * C_r), by positivity, fun ν hν hsupp hvc hsym {X K} hX hK hKX ↦ ?_⟩
    dsimp only
    have hP1 : (∏ p ∈ (Finset.range (Nat.ceil ((X : ℝ) ^ (((0 : ℕ) : ℝ) * hbar)))).filter
        Nat.Prime, p) = 1 := by
      rw [show Nat.ceil ((X : ℝ) ^ (((0 : ℕ) : ℝ) * hbar)) = 1 by simp,
        show (Finset.range 1).filter Nat.Prime = ∅ by decide, Finset.prod_empty]
    rw [hP1, show (∑' a : ℤ, if Nat.Coprime a.natAbs 1 then
        (repCountWeighted a ν (X : ℝ) -
          truncatedSingularSeries a K * fiberRealDensity (a : ℝ) ν (X : ℝ)) ^ 2 else 0) =
      approxVariance ν X K 1 by rw [approxVariance_one]; simp]
    have h1 := hEst ν hν hsupp hvc hsym (by omega) (by omega) le_rfl hKX (by simp)
    rw [rhoCubicZero_one, mul_one] at h1
    have hmin := rpow_err_le_two_div_min (X := X) (K := K) (by omega) (by omega) hδ0
      (show (0 : ℝ) ≤ 10 / 11 by norm_num)
    simp only [zero_mul, Real.rpow_zero, one_mul] at hmin
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmin hC_r.le)
      (show 0 ≤ sobolevSupNorm k ν ^ 2 * (annularSupportBound ν : ℝ) ^ k by positivity)
    have hrew : C_r * (2 * (X : ℝ) ^ 3 /
          min ((X : ℝ) ^ (δ / 11)) ((K : ℝ) ^ ((2 : ℝ) / 3) * (X : ℝ) ^ (-3 * δ))) *
          (sobolevSupNorm k ν ^ 2 * (annularSupportBound ν : ℝ) ^ k) =
        (2 * C_r) * ((X : ℝ) ^ 3 * sobolevSupNorm k ν ^ 2 * (annularSupportBound ν : ℝ) ^ k /
          min ((X : ℝ) ^ (δ / 11)) ((K : ℝ) ^ ((2 : ℝ) / 3) * (X : ℝ) ^ (-3 * δ))) := by ring
    simp only [pow_zero, div_one]
    have h3 := add_le_add
      (mul_le_mul_of_nonneg_right (le_max_left 6 (2 * C_r))
        (mul_nonneg (by positivity : (0 : ℝ) ≤ (X : ℝ) ^ 3) (l2NormSq_nonneg ν)))
      (mul_le_mul_of_nonneg_right (le_max_right 6 (2 * C_r))
        (show 0 ≤ (X : ℝ) ^ 3 * sobolevSupNorm k ν ^ 2 * (annularSupportBound ν : ℝ) ^ k /
          min ((X : ℝ) ^ (δ / 11)) ((K : ℝ) ^ ((2 : ℝ) / 3) * (X : ℝ) ^ (-3 * δ)) from
          div_nonneg (by positivity) (le_min (by positivity) (by positivity))))
    linarith [(abs_le.mp h1).2]
  · obtain ⟨c_s, hc_s, hSel⟩ := exists_pos_mul_log_le_sum_rhoCubicSelbergTerm
    obtain ⟨C_d, hC_d, hDiv⟩ := TauCeti.exists_pos_card_divisors_le_rpow
      (ε := (1 : ℝ) / 200) (by norm_num)
    refine ⟨max (6 / (c_s * hbar)) (2 * C_d ^ 2 * C_r), by positivity,
      fun ν hν hsupp hvc hsym {X K} hX hK hKX ↦ ?_⟩
    dsimp only
    have hX1 : 1 ≤ X := by omega
    have hX1R : (1 : ℝ) < (X : ℝ) := by exact_mod_cast (show 1 < X by omega)
    have hXpos : (0 : ℝ) < (X : ℝ) := by linarith
    have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos hX1R
    set B := annularSupportBound ν
    have hB : IsAnnularSupportBound ν B :=
      isAnnularSupportBound_annularSupportBound hsupp hvc.zero_notMem_tsupport
    set z : ℝ := (X : ℝ) ^ hbar
    have hz1 : 1 < z := Real.one_lt_rpow hX1R hhbar0
    set D : ℝ := z ^ 2
    have hD1 : 1 < D := by nlinarith
    have hD_le_Xδ : D ≤ (X : ℝ) ^ ((9 : ℝ) / 10 * δ) := by
      rw [show D = (X : ℝ) ^ (2 * hbar) by
        dsimp only [D, z]; rw [sq, ← Real.rpow_add hXpos]; ring_nf]
      exact Real.rpow_le_rpow_of_exponent_le hX1R.le (by linarith)
    set P : ℕ := ∏ p ∈ (Finset.range (Nat.ceil ((X : ℝ) ^ (((1 : ℕ) : ℝ) * hbar)))).filter
      Nat.Prime, p
    have hP_eq : P = ∏ p ∈ (Finset.range ⌈z⌉₊).filter Nat.Prime, p := by simp [P, z]
    have hP_sq : Squarefree P := by
      rw [hP_eq]
      exact Finset.squarefree_prod_of_pairwise_isCoprime
        (fun p hp q hq hpq ↦ Nat.coprime_iff_isRelPrime.mp
          ((Nat.coprime_primes (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2).mpr hpq))
        fun p hp ↦ (Finset.mem_filter.mp hp).2.squarefree
    have hPz : ∀ p : ℕ, p.Prime → (p : ℝ) < z → p ∣ P := fun p hp hpz ↦ by
      rw [hP_eq]; exact Finset.dvd_prod_of_mem _
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_ceil.mpr hpz), hp⟩)
    set M : ℕ := Nat.ceil (3 * ((B : ℝ) * (X : ℝ)) ^ 3)
    set f : ℤ → ℝ := fun m ↦ (repCountWeighted m ν (X : ℝ) -
      truncatedSingularSeries m K * fiberRealDensity (m : ℝ) ν (X : ℝ)) ^ 2
    have hf_zero : ∀ m : ℤ, M < m.natAbs → f m = 0 := fun m hm ↦ by
      obtain ⟨h1, h2⟩ := repCount_and_density_zero_of_notMem_Icc (a := m) hB hX1
        (by rw [Finset.mem_Icc, not_and_or, not_le, not_le]; omega)
      simp [f, h1, h2]
    set a : ℕ → ℝ := fun n ↦ if n = 0 then f 0 else f (n : ℤ) + f (-(n : ℤ))
    set Aset := Finset.Icc 0 M
    have hlhs_eq : (∑' m : ℤ, if Nat.Coprime m.natAbs P then f m else 0) =
        ∑ n ∈ Aset, if P.Coprime n then a n else 0 := by
      rw [show (fun m : ℤ ↦ if Nat.Coprime m.natAbs P then f m else 0) =
          fun m : ℤ ↦ if P.Coprime m.natAbs then f m else 0 from
          funext fun m ↦ by simp only [Nat.coprime_comm]]
      exact tsum_int_natAbs_eq_sum_Icc hf_zero (fun n ↦ P.Coprime n)
    have hdvd_eq : ∀ d : ℕ, (∑ n ∈ Aset, if d ∣ n then a n else 0) = approxVariance ν X K d :=
      fun d ↦ by
        rw [approxVariance_def, ← tsum_int_natAbs_eq_sum_Icc hf_zero (fun n ↦ d ∣ n)]
        exact tsum_congr fun m ↦ by dsimp only [f]; simp only [Int.natCast_dvd]
    set Xmass : ℝ := 6 * (X : ℝ) ^ 3 * l2NormSq ν
    set r : ℕ → ℝ := fun d ↦ approxVariance ν X K d - rhoCubicZero d * Xmass
    have hsieve := Finset.siftedSum_le_div_sum_selberg_add Aset (a := a)
      (fun n ↦ by dsimp only [a]; split_ifs <;> positivity)
      hP_sq (S := ∅) (by simp) (by simp)
      Xmass (g := rhoCubicZero) (h := rhoCubicSelbergTerm) (r := r) rhoCubicZero_one
      (fun d₁ d₂ _ _ _ _ hcop ↦ rhoCubicZero_mul_of_coprime hcop)
      (fun p hp _ ↦ rhoCubicZero_pos hp.one_le) (fun p hp _ ↦ rhoCubicZero_lt_one hp.two_le)
      (fun d _ ↦ rhoCubicSelbergTerm_def d)
      (fun d _ ↦ by rw [hdvd_eq d]; dsimp only [r]; ring) hD1
    rw [Real.sqrt_sq (by linarith : 0 ≤ z), ← hlhs_eq] at hsieve
    have hmain_bd : Xmass *
        (∑ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) < z), rhoCubicSelbergTerm d)⁻¹ ≤
        (6 / (c_s * hbar)) * ((X : ℝ) ^ 3 * l2NormSq ν / Real.log (X : ℝ)) := by
      have hS_ge : c_s * (hbar * Real.log (X : ℝ)) ≤
          ∑ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) < z), rhoCubicSelbergTerm d := by
        rw [← Real.log_rpow hXpos hbar]; exact hSel hP_sq hz1.le hPz
      have hmul := mul_le_mul_of_nonneg_left
        (inv_anti₀ (by positivity : 0 < c_s * (hbar * Real.log (X : ℝ))) hS_ge)
        (mul_nonneg (by positivity : 0 ≤ 6 * (X : ℝ) ^ 3) (l2NormSq_nonneg ν))
      have hrew : Xmass * (c_s * (hbar * Real.log (X : ℝ)))⁻¹ =
          (6 / (c_s * hbar)) * ((X : ℝ) ^ 3 * l2NormSq ν / Real.log (X : ℝ)) := by
        dsimp only [Xmass]; field_simp
      linarith
    have hrem_bd :
        (∑ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) < D), (Nat.tauThree d : ℝ) * |r d|) ≤
          (2 * C_d ^ 2 * C_r) *
            ((X : ℝ) ^ 3 * sobolevSupNorm k ν ^ 2 * (B : ℝ) ^ k /
              min ((X : ℝ) ^ (δ / 11)) ((K : ℝ) ^ ((2 : ℝ) / 3) * (X : ℝ) ^ (-3 * δ))) := by
      set E_d : ℝ := C_r * ((X : ℝ) ^ (3 - δ) + (X : ℝ) ^ (3 + 2 * δ) * (K : ℝ) ^ (-(2 : ℝ) / 3)) *
        sobolevSupNorm k ν ^ 2 * (B : ℝ) ^ k
      have hr_bd : ∀ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) < D), |r d| ≤ E_d := fun d hd ↦ by
        rcases Finset.mem_filter.mp hd with ⟨hdP, hdD⟩
        have hdX : (d : ℝ) ≤ (X : ℝ) ^ (((1 : ℕ) : ℝ) * δ) := by
          simp only [Nat.cast_one, one_mul]
          exact hdD.le.trans (hD_le_Xδ.trans
            (Real.rpow_le_rpow_of_exponent_le hX1R.le (by linarith)))
        have he := hEst ν hν hsupp hvc hsym hX1 (by omega)
          (Nat.pos_of_mem_divisors hdP) hKX hdX
        rwa [show r d = approxVariance ν X K d - 6 * rhoCubicZero d * (X : ℝ) ^ 3 * l2NormSq ν by
          dsimp only [r, Xmass]; ring]
      have htau_sum :
          (∑ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) < D), (Nat.tauThree d : ℝ)) ≤
            C_d ^ 2 * (X : ℝ) ^ ((909 : ℝ) / 1000 * δ) := by
        have hterm : ∀ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) < D),
            (Nat.tauThree d : ℝ) ≤ C_d ^ 2 * D ^ ((1 : ℝ) / 100) := fun d hd ↦ by
          calc (Nat.tauThree d : ℝ) ≤ (d.divisors.card : ℝ) ^ 2 := by
                exact_mod_cast tauThree_le_card_divisors_sq d
            _ ≤ (C_d * (d : ℝ) ^ ((1 : ℝ) / 200)) ^ 2 :=
                pow_le_pow_left₀ (Nat.cast_nonneg _) (hDiv d) 2
            _ = C_d ^ 2 * (d : ℝ) ^ ((1 : ℝ) / 100) := by
                rw [mul_pow, ← Real.rpow_natCast ((d : ℝ) ^ ((1 : ℝ) / 200)) 2,
                  ← Real.rpow_mul (Nat.cast_nonneg d)]; norm_num
            _ ≤ C_d ^ 2 * D ^ ((1 : ℝ) / 100) := mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (Nat.cast_nonneg d) (Finset.mem_filter.mp hd).2.le (by norm_num))
                (by positivity)
        have hcard_le : ((P.divisors.filter (fun d : ℕ ↦ (d : ℝ) < D)).card : ℝ) ≤ D := by
          have hc1 : (P.divisors.filter (fun d : ℕ ↦ (d : ℝ) < D)).card ≤ ⌈D⌉₊ - 1 := by
            simpa using Finset.card_le_card (show P.divisors.filter (fun d : ℕ ↦ (d : ℝ) < D) ⊆
              Finset.Ico 1 ⌈D⌉₊ from fun d hd ↦ by
                rcases Finset.mem_filter.mp hd with ⟨hdP, hdD⟩
                exact Finset.mem_Ico.mpr ⟨Nat.pos_of_mem_divisors hdP, Nat.lt_ceil.mpr hdD⟩)
          have h1ceil : 1 ≤ ⌈D⌉₊ := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
            have := Nat.le_ceil D; rw [h0] at this; norm_num at this; linarith
          exact (by exact_mod_cast hc1 : (_ : ℝ) ≤ ((⌈D⌉₊ - 1 : ℕ) : ℝ)).trans (by
            rw [Nat.cast_sub h1ceil]; norm_num
            linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ D)])
        have hD_pow : D ^ ((101 : ℝ) / 100) ≤ (X : ℝ) ^ ((909 : ℝ) / 1000 * δ) :=
          (Real.rpow_le_rpow (by linarith) hD_le_Xδ (by norm_num)).trans_eq
            (by rw [← Real.rpow_mul hXpos.le]; ring_nf)
        calc ∑ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) < D), (Nat.tauThree d : ℝ)
            ≤ ((P.divisors.filter (fun d : ℕ ↦ (d : ℝ) < D)).card : ℝ) *
                (C_d ^ 2 * D ^ ((1 : ℝ) / 100)) :=
              (Finset.sum_le_sum hterm).trans (by rw [Finset.sum_const, nsmul_eq_mul])
          _ ≤ D * (C_d ^ 2 * D ^ ((1 : ℝ) / 100)) :=
              mul_le_mul_of_nonneg_right hcard_le (by positivity)
          _ = C_d ^ 2 * D ^ ((101 : ℝ) / 100) := by
              rw [show D * (C_d ^ 2 * D ^ ((1 : ℝ) / 100)) =
                  C_d ^ 2 * (D ^ (1 : ℝ) * D ^ ((1 : ℝ) / 100)) by rw [Real.rpow_one]; ring,
                ← Real.rpow_add (by linarith : (0 : ℝ) < D)]; norm_num
          _ ≤ C_d ^ 2 * (X : ℝ) ^ ((909 : ℝ) / 1000 * δ) :=
              mul_le_mul_of_nonneg_left hD_pow (by positivity)
      have hmin := rpow_err_le_two_div_min (X := X) (K := K) hX1 (by omega) hδ0
        (show (909 : ℝ) / 1000 ≤ 10 / 11 by norm_num)
      have hstep1 : (∑ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) < D),
            (Nat.tauThree d : ℝ) * |r d|) ≤
          (C_d ^ 2 * (X : ℝ) ^ ((909 : ℝ) / 1000 * δ)) * E_d :=
        (Finset.sum_le_sum fun d hd ↦ mul_le_mul_of_nonneg_left (hr_bd d hd)
          (Nat.cast_nonneg _)).trans (by
            rw [← Finset.sum_mul]
            exact mul_le_mul_of_nonneg_right htau_sum (by dsimp [E_d]; positivity))
      have hstep2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hmin (by positivity : 0 ≤ C_d ^ 2 * C_r))
        (by positivity : 0 ≤ sobolevSupNorm k ν ^ 2 * (B : ℝ) ^ k)
      have hrewL : (C_d ^ 2 * (X : ℝ) ^ ((909 : ℝ) / 1000 * δ)) * E_d =
          C_d ^ 2 * C_r * ((X : ℝ) ^ ((909 : ℝ) / 1000 * δ) *
            ((X : ℝ) ^ (3 - δ) + (X : ℝ) ^ (3 + 2 * δ) * (K : ℝ) ^ (-(2 : ℝ) / 3))) *
            (sobolevSupNorm k ν ^ 2 * (B : ℝ) ^ k) := by dsimp only [E_d]; ring
      have hrewR : C_d ^ 2 * C_r * (2 * (X : ℝ) ^ 3 /
            min ((X : ℝ) ^ (δ / 11)) ((K : ℝ) ^ ((2 : ℝ) / 3) * (X : ℝ) ^ (-3 * δ))) *
            (sobolevSupNorm k ν ^ 2 * (B : ℝ) ^ k) =
          (2 * C_d ^ 2 * C_r) *
            ((X : ℝ) ^ 3 * sobolevSupNorm k ν ^ 2 * (B : ℝ) ^ k /
              min ((X : ℝ) ^ (δ / 11)) ((K : ℝ) ^ ((2 : ℝ) / 3) * (X : ℝ) ^ (-3 * δ))) := by ring
      linarith
    simp only [pow_one]
    have hcomb := hsieve.trans (add_le_add hmain_bd hrem_bd)
    have hmax := add_le_add
      (mul_le_mul_of_nonneg_right (le_max_left (6 / (c_s * hbar)) (2 * C_d ^ 2 * C_r))
        (show 0 ≤ (X : ℝ) ^ 3 * l2NormSq ν / Real.log (X : ℝ) from
          div_nonneg (mul_nonneg (by positivity) (l2NormSq_nonneg ν)) hlogX_pos.le))
      (mul_le_mul_of_nonneg_right (le_max_right (6 / (c_s * hbar)) (2 * C_d ^ 2 * C_r))
        (show 0 ≤ (X : ℝ) ^ 3 * sobolevSupNorm k ν ^ 2 * (B : ℝ) ^ k /
          min ((X : ℝ) ^ (δ / 11)) ((K : ℝ) ^ ((2 : ℝ) / 3) * (X : ℝ) ^ (-3 * δ)) from
          div_nonneg (by positivity) (le_min (by positivity) (by positivity))))
    dsimp only [f] at hcomb; linarith

/-! ### 5. Qualitative $d = 1$ Variance Bound under Soft HLH (`main.tex:2013--2023`) -/

/-- Qualitative $d = 1$ variance bound under `SixCubesSoftHLHConjecture 1`: there is a universal
$C > 0$ such that for every very clean $S_3$-symmetric $\nu \in C^\infty_c(\mathbb{R}^3)$, there
exists $f(X) \to 0$ with $X^{-3} \mathrm{Var}(X, K; 1) \le C (\|\nu\|_{L^2}^2 + f(X) +
K^{-1/2} \|\nu\|_{100, \infty}^2 B(\nu)^{5000})$. -/
theorem exists_inv_cube_mul_approxVariance_one_le_of_soft
    (hHLH : SixCubesSoftHLHConjecture 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ ν : (Fin 3 → ℝ) → ℝ, ContDiff ℝ ∞ ν → HasCompactSupport ν →
        IsVeryCleanWeight ν → IsPermSymmetricWeight ν →
        ∃ f : ℕ → ℝ, Filter.Tendsto f Filter.atTop (nhds 0) ∧
          ∀ {X K : ℕ}, 1 ≤ X → 1 ≤ K → (K : ℝ) ≤ (X : ℝ) ^ ((9 : ℝ) / 10) →
            ((X : ℝ) ^ 3)⁻¹ * approxVariance ν X K 1 ≤
              C * (l2NormSq ν + f X +
                (K : ℝ) ^ (-(1 : ℝ) / 2) * sobolevSupNorm 100 ν ^ 2 *
                  (annularSupportBound ν : ℝ) ^ 5000) := by
  obtain ⟨C₂, hC₂, hThm213⟩ := exists_pos_abs_approxVariance_sub_le
  obtain ⟨C₁, hC₁, hVar⟩ := hThm213 (ε := (1 : ℝ) / 6) (by norm_num)
  obtain ⟨C_σ, hC_σ, hσ_bd⟩ := exists_sixCubesRealDensity_tensorSquareWeight_le
  obtain ⟨C_sp, hC_sp, hSp_bd⟩ := exists_pos_abs_sixCubesSpecialCount_tensorSquareWeight_sub_le
  obtain ⟨C_l2, hC_l2, hL2_bd⟩ := exists_abs_tsum_sq_modEq_sub_l2NormSq_le (k := 4) (by decide)
  refine ⟨max 6 (C₁ * C_σ), by positivity, fun ν hν hsupp hvc hsym ↦ ?_⟩
  set B := annularSupportBound ν
  have h0 : (0 : Fin 3 → ℝ) ∉ tsupport ν := hvc.zero_notMem_tsupport
  have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast one_le_annularSupportBound ν
  set A_ν : ℝ := 6 * C_l2 * sobolevSupNorm 4 ν ^ 2 * (B : ℝ) ^ 3 +
    C_sp * sobolevSupNorm 0 ν ^ 2 * (B : ℝ) ^ 2 +
    C₂ * sobolevSupNorm 100 ν ^ 2 * (B : ℝ) ^ 5000
  let f : ℕ → ℝ := fun X ↦
    |((X : ℝ) ^ 3)⁻¹ * sixCubesHLHError (tensorSquareWeight ν) X 1| + A_ν / (X : ℝ)
  refine ⟨f, ?_, fun {X K} hX hK hKX ↦ ?_⟩
  · have hhlh_t := (sixCubesSoftHLHConjecture_iff.mp hHLH) (tensorSquareWeight ν)
      (contDiff_tensorSquareWeight hν) (hasCompactSupport_tensorSquareWeight hsupp)
      (IsCleanWeight.tensorSquareWeight hvc.isCleanWeight)
    simpa only [add_zero] using
      (by simpa only [abs_zero] using hhlh_t.abs :
        Tendsto (fun X : ℕ ↦
          |((X : ℝ) ^ 3)⁻¹ * sixCubesHLHError (tensorSquareWeight ν) X 1|) atTop (𝓝 0)).add
      (tendsto_const_div_atTop_nhds_zero_nat A_ν)
  · have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    have hXpos : (0 : ℝ) < (X : ℝ) := by linarith
    have hv := (abs_le.mp (hVar ν hν hsupp h0 hX hK le_rfl (by simpa using hKX))).2
    simp only [Nat.cast_one, Real.one_rpow, mul_one,
      show -(2 : ℝ) / 3 + (1 : ℝ) / 6 = -(1 : ℝ) / 2 by norm_num] at hv
    have hsp := (abs_le.mp (hSp_bd ν hν hsupp hvc hsym hX le_rfl)).2
    simp only [Nat.cast_one] at hsp
    have hl2 := (abs_le.mp (hL2_bd ν hν hsupp h0 hX le_rfl fun _ ↦ (0 : ℤ))).2
    simp only [Nat.cast_one, one_pow, div_one, show (4 : ℕ) - 3 = 1 by decide, pow_one] at hl2
    rw [show (∑' y : Fin 3 → ℤ, if (∀ i, y i ≡ (0 : ℤ) [ZMOD 1]) then
          (ν (fun i ↦ (y i : ℝ) / (X : ℝ))) ^ 2 else 0) =
        ∑' y : Fin 3 → ℤ, if (1 : ℤ) ∣ sumThreeCubes y then
          (ν (fun i ↦ (y i : ℝ) / (X : ℝ))) ^ 2 else 0 from
      tsum_congr fun y ↦ by simp [Int.modEq_one]] at hl2
    have happrox_le : approxVariance ν X K 1 ≤
        sixCubesHLHError (tensorSquareWeight ν) X 1 + 6 * (X : ℝ) ^ 3 * l2NormSq ν +
          6 * (C_l2 * sobolevSupNorm 4 ν ^ 2 * (B : ℝ) ^ 3 / (X : ℝ)) +
          C_sp * sobolevSupNorm 0 ν ^ 2 * ((B : ℝ) * (X : ℝ)) ^ 2 +
          C₁ * (K : ℝ) ^ (-(1 : ℝ) / 2) * sixCubesRealDensity (tensorSquareWeight ν) * (X : ℝ) ^ 3 +
          C₂ * sobolevSupNorm 100 ν ^ 2 * (B : ℝ) ^ 5000 := by
      have hhlh_eq : sixCubesPointCount (tensorSquareWeight ν) X 1 -
          sixCubesSingularSeries 1 * sixCubesRealDensity (tensorSquareWeight ν) * (X : ℝ) ^ 3 =
          sixCubesHLHError (tensorSquareWeight ν) X 1 +
            sixCubesSpecialCount (tensorSquareWeight ν) X 1 := by
        rw [sixCubesHLHError_def]; ring
      dsimp only [B]; linarith
    have hdiv := mul_le_mul_of_nonneg_left happrox_le (by positivity : 0 ≤ ((X : ℝ) ^ 3)⁻¹)
    have hX0 : (X : ℝ) ≠ 0 := hXpos.ne'
    have hσ_term : C₁ * (K : ℝ) ^ (-(1 : ℝ) / 2) * sixCubesRealDensity (tensorSquareWeight ν) ≤
        (C₁ * C_σ) * ((K : ℝ) ^ (-(1 : ℝ) / 2) * sobolevSupNorm 100 ν ^ 2 * (B : ℝ) ^ 5000) := by
      have hsob : sobolevSupNorm 0 ν ^ 2 ≤ sobolevSupNorm 100 ν ^ 2 :=
        pow_le_pow_left₀ (sobolevSupNorm_nonneg 0 ν) (sobolevSupNorm_mono (Nat.zero_le 100) ν) 2
      have hB11 : (B : ℝ) ^ 11 ≤ (B : ℝ) ^ 5000 := pow_le_pow_right₀ hB1 (by decide)
      calc _ ≤ C₁ * (K : ℝ) ^ (-(1 : ℝ) / 2) * (C_σ * sobolevSupNorm 0 ν ^ 2 * (B : ℝ) ^ 11) :=
            mul_le_mul_of_nonneg_left (hσ_bd ν hν hsupp h0) (by positivity)
        _ ≤ C₁ * (K : ℝ) ^ (-(1 : ℝ) / 2) * (C_σ * sobolevSupNorm 100 ν ^ 2 * (B : ℝ) ^ 5000) := by
            gcongr
        _ = _ := by ring
    have hX_inv4 : ((X : ℝ) ^ 3)⁻¹ *
        (6 * (C_l2 * sobolevSupNorm 4 ν ^ 2 * (B : ℝ) ^ 3 / (X : ℝ))) ≤
        (6 * C_l2 * sobolevSupNorm 4 ν ^ 2 * (B : ℝ) ^ 3) / (X : ℝ) :=
      (mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ (one_le_pow₀ (n := 3) hX1))
        (by positivity : 0 ≤ 6 * (C_l2 * sobolevSupNorm 4 ν ^ 2 * (B : ℝ) ^ 3 / (X : ℝ)))).trans_eq
        (by ring)
    have hX_inv3 : ((X : ℝ) ^ 3)⁻¹ * (C₂ * sobolevSupNorm 100 ν ^ 2 * (B : ℝ) ^ 5000) ≤
        (C₂ * sobolevSupNorm 100 ν ^ 2 * (B : ℝ) ^ 5000) / (X : ℝ) := by
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hXpos
        ((pow_one (X : ℝ)).symm.trans_le (pow_le_pow_right₀ hX1 (by decide)))) (by positivity)
    have hbound : ((X : ℝ) ^ 3)⁻¹ * approxVariance ν X K 1 ≤ 6 * l2NormSq ν + f X +
        (C₁ * C_σ) * ((K : ℝ) ^ (-(1 : ℝ) / 2) * sobolevSupNorm 100 ν ^ 2 * (B : ℝ) ^ 5000) := by
      have hc1 : ((X : ℝ) ^ 3)⁻¹ * (6 * (X : ℝ) ^ 3 * l2NormSq ν) = 6 * l2NormSq ν := by field_simp
      have hc2 : ((X : ℝ) ^ 3)⁻¹ * (C₁ * (K : ℝ) ^ (-(1 : ℝ) / 2) *
          sixCubesRealDensity (tensorSquareWeight ν) * (X : ℝ) ^ 3) =
          C₁ * (K : ℝ) ^ (-(1 : ℝ) / 2) * sixCubesRealDensity (tensorSquareWeight ν) := by
        field_simp
      have hc3 : ((X : ℝ) ^ 3)⁻¹ * (C_sp * sobolevSupNorm 0 ν ^ 2 * ((B : ℝ) * (X : ℝ)) ^ 2) =
          (C_sp * sobolevSupNorm 0 ν ^ 2 * (B : ℝ) ^ 2) / (X : ℝ) := by field_simp
      have hA_div : A_ν / (X : ℝ) =
          (6 * C_l2 * sobolevSupNorm 4 ν ^ 2 * (B : ℝ) ^ 3) / (X : ℝ) +
          (C_sp * sobolevSupNorm 0 ν ^ 2 * (B : ℝ) ^ 2) / (X : ℝ) +
          (C₂ * sobolevSupNorm 100 ν ^ 2 * (B : ℝ) ^ 5000) / (X : ℝ) := by dsimp only [A_ν]; ring
      dsimp only [f]; rw [hA_div]
      linarith [le_abs_self (((X : ℝ) ^ 3)⁻¹ * sixCubesHLHError (tensorSquareWeight ν) X 1)]
    have hf_nn : 0 ≤ f X := add_nonneg (abs_nonneg _) (div_nonneg (by positivity) hXpos.le)
    have hmax := add_le_add (add_le_add
      (mul_le_mul_of_nonneg_right (le_max_left 6 (C₁ * C_σ)) (l2NormSq_nonneg ν))
      (mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ max 6 (C₁ * C_σ) by
        linarith [le_max_left 6 (C₁ * C_σ)]) hf_nn))
      (mul_le_mul_of_nonneg_right (le_max_right 6 (C₁ * C_σ))
        (by positivity : 0 ≤ (K : ℝ) ^ (-(1 : ℝ) / 2) * sobolevSupNorm 100 ν ^ 2 * (B : ℝ) ^ 5000))
    linarith

end Papers.arxiv_2304_08674

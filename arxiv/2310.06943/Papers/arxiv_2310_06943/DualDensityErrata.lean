module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ofek Eliyahu, "On non-parallel cylinder
   packings", arXiv:2310.06943, https://arxiv.org/abs/2310.06943. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_06943.Defs
public import Papers.arxiv_2310_06943.DualDensity

import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Data.Nat.Log

/-!
# Refutations of Literal Lemma 2.3 and Corollary 2.6 (`arXiv:2310.06943`)

This module proves counterexamples to two statements in Section 2 of `paper.tex`:

1. **Refutation of Corollary 2.6** (`paper.tex:417-426`):
   `cor_integer_norm_upper_density_refuted` constructs a vertical cylinder packing of radius `1/2`
   whose axes meet the `(x, y)`-plane perpendicularly to `OA_i` at points of integer norm with
   pairwise distances `≥ 1`, yet `δ⁺(P) = 3/4 > 3π/16`.
2. **Refutation of literal Lemma 2.3** (`paper.tex:331-336`):
   `dual_circle_packing_density_refuted` constructs a vertical cylinder packing `P` with
   `δ⁻(P̃) < δ⁻(P)` and `δ⁺(P) < δ⁺(P̃)`.

## Main declarations

* `Papers.arxiv_2310_06943.cor_integer_norm_upper_density_refuted`
* `Papers.arxiv_2310_06943.dual_circle_packing_density_refuted`
-/

public section

namespace Papers.arxiv_2310_06943

open MeasureTheory Metric Filter Real
open scoped Topology

/-! ### Section 4: Concentric Integer-Radius Circle Shells (Shared Construction) -/

private noncomputable def shellPoint (n j : ℕ) : R2 :=
  mkR2 ((n : ℝ) * Real.cos (2 * Real.pi * (j : ℝ) / (6 * (n : ℝ))))
    ((n : ℝ) * Real.sin (2 * Real.pi * (j : ℝ) / (6 * (n : ℝ))))

private lemma norm_shellPoint (n j : ℕ) : ‖shellPoint n j‖ = (n : ℝ) := by
  have hsq : ‖shellPoint n j‖ ^ 2 = (n : ℝ) ^ 2 := by
    rw [shellPoint, norm_sq_mkR2]
    set θ := 2 * Real.pi * (j : ℝ) / (6 * (n : ℝ))
    calc ((n : ℝ) * Real.cos θ) ^ 2 + ((n : ℝ) * Real.sin θ) ^ 2
        = (n : ℝ) ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = (n : ℝ) ^ 2 := by rw [Real.cos_sq_add_sin_sq θ, mul_one]
  nlinarith [norm_nonneg (shellPoint n j), Nat.cast_nonneg (α := ℝ) n]

private lemma sin_pi_div_six_n_ge {n : ℕ} (hn : 1 ≤ n) :
    (1 : ℝ) / (2 * (n : ℝ)) ≤ Real.sin (Real.pi / (6 * (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (Nat.succ_le_iff.mp hn)
  have h := strictConcaveOn_sin_Icc.concaveOn.2
    (⟨le_rfl, Real.pi_pos.le⟩ : (0 : ℝ) ∈ Set.Icc 0 Real.pi)
    (⟨by positivity, by linarith [Real.pi_pos]⟩ : Real.pi / 6 ∈ Set.Icc 0 Real.pi)
    (by rw [sub_nonneg, div_le_one hn_pos]; exact_mod_cast hn : 0 ≤ 1 - 1 / (n : ℝ))
    (by positivity : 0 ≤ (1 : ℝ) / (n : ℝ)) (by ring)
  simp only [smul_eq_mul, mul_zero, Real.sin_zero, zero_add, Real.sin_pi_div_six] at h
  rwa [show (1 : ℝ) / (n : ℝ) * (Real.pi / 6) = Real.pi / (6 * (n : ℝ)) by ring,
    show (1 : ℝ) / (n : ℝ) * (1 / 2 : ℝ) = 1 / (2 * (n : ℝ)) by ring] at h

private lemma dist_shellPoint_same_ge_one {n j₁ j₂ : ℕ} (hn : 1 ≤ n)
    (hj₁ : j₁ < 6 * n) (hj₂ : j₂ < 6 * n) (hne : j₁ ≠ j₂) :
    1 ≤ dist (shellPoint n j₁) (shellPoint n j₂) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (Nat.succ_le_iff.mp hn)
  set θ₁ := 2 * Real.pi * (j₁ : ℝ) / (6 * (n : ℝ))
  set θ₂ := 2 * Real.pi * (j₂ : ℝ) / (6 * (n : ℝ))
  have hdist_sq : dist (shellPoint n j₁) (shellPoint n j₂) ^ 2 =
      4 * (n : ℝ) ^ 2 * Real.sin ((θ₁ - θ₂) / 2) ^ 2 := by
    rw [shellPoint, shellPoint, dist_sq_R2]; simp only [mkR2_apply_zero, mkR2_apply_one]
    have hcos_sub := Real.cos_sub θ₁ θ₂
    have h1 := Real.cos_sq_add_sin_sq θ₁; have h2 := Real.cos_sq_add_sin_sq θ₂
    have hdouble : Real.cos (θ₁ - θ₂) = 1 - 2 * Real.sin ((θ₁ - θ₂) / 2) ^ 2 := by
      have h := Real.cos_two_mul ((θ₁ - θ₂) / 2)
      rw [show 2 * ((θ₁ - θ₂) / 2) = θ₁ - θ₂ by ring, Real.cos_sq'] at h; linarith
    nlinarith only [hcos_sub, h1, h2, hdouble]
  set d : ℕ := if j₁ ≤ j₂ then j₂ - j₁ else j₁ - j₂
  have hd_pos : 1 ≤ d := by simp only [d]; split_ifs <;> omega
  have hd_lt : d < 6 * n := by simp only [d]; split_ifs <;> omega
  set α : ℝ := Real.pi * (d : ℝ) / (6 * (n : ℝ))
  have habs_diff : |(θ₁ - θ₂) / 2| = α := by
    simp only [θ₁, θ₂, α, d]; split_ifs with hle
    · rw [show (2 * Real.pi * (j₁ : ℝ) / (6 * (n : ℝ)) -
            2 * Real.pi * (j₂ : ℝ) / (6 * (n : ℝ))) / 2 =
            -(Real.pi * ((j₂ - j₁ : ℕ) : ℝ) / (6 * (n : ℝ))) by rw [Nat.cast_sub hle]; ring,
        abs_neg, abs_of_nonneg (by positivity)]
    · rw [show (2 * Real.pi * (j₁ : ℝ) / (6 * (n : ℝ)) -
            2 * Real.pi * (j₂ : ℝ) / (6 * (n : ℝ))) / 2 =
            Real.pi * ((j₁ - j₂ : ℕ) : ℝ) / (6 * (n : ℝ)) by
          rw [Nat.cast_sub (le_of_not_ge hle)]; ring,
        abs_of_nonneg (by positivity)]
  have hsin_abs : |Real.sin ((θ₁ - θ₂) / 2)| = Real.sin α := by
    have hα_le : α ≤ Real.pi := by
      simp only [α]; rw [div_le_iff₀ (by positivity)]
      have : (d : ℝ) ≤ 6 * (n : ℝ) := by exact_mod_cast hd_lt.le
      nlinarith [Real.pi_pos]
    have hnn := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) hα_le
    rcases le_or_gt 0 ((θ₁ - θ₂) / 2) with h0 | h0
    · rw [show (θ₁ - θ₂) / 2 = α by rw [← abs_of_nonneg h0]; exact habs_diff, abs_of_nonneg hnn]
    · rw [show (θ₁ - θ₂) / 2 = -α by linarith [abs_of_neg h0, habs_diff], Real.sin_neg, abs_neg,
        abs_of_nonneg hnn]
  have hsin_ge : Real.sin (Real.pi / (6 * (n : ℝ))) ≤ Real.sin α := by
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd_pos
    have hd_sub : (1 : ℝ) ≤ 6 * (n : ℝ) - (d : ℝ) := by
      have h1 : (d : ℝ) + 1 ≤ 6 * (n : ℝ) := by exact_mod_cast hd_lt
      linarith
    have hlb : -(Real.pi / 2) ≤ Real.pi / (6 * (n : ℝ)) := by
      linarith [show (0 : ℝ) < Real.pi / (6 * (n : ℝ)) by positivity, Real.pi_pos]
    rcases le_or_gt α (Real.pi / 2) with hle | hgt
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two hlb hle
        (div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) (by positivity))
    · rw [← Real.sin_pi_sub α]
      refine Real.sin_le_sin_of_le_of_le_pi_div_two hlb (by linarith) ?_
      rw [show Real.pi - α = Real.pi * (6 * (n : ℝ) - (d : ℝ)) / (6 * (n : ℝ)) by
        simp only [α]; field_simp [hn_pos.ne']]
      exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) (by positivity)
  have hsin_bound := (sin_pi_div_six_n_ge hn).trans (hsin_ge.trans_eq hsin_abs.symm)
  have hsq_ge : 1 ≤ dist (shellPoint n j₁) (shellPoint n j₂) ^ 2 := by
    rw [hdist_sq]
    have hsq1 : (1 / (2 * (n : ℝ))) ^ 2 ≤ Real.sin ((θ₁ - θ₂) / 2) ^ 2 := by
      rw [← sq_abs (Real.sin ((θ₁ - θ₂) / 2))]
      nlinarith [hsin_bound, show (0 : ℝ) < 1 / (2 * (n : ℝ)) by positivity]
    have hmul : 4 * (n : ℝ) ^ 2 * (1 / (2 * (n : ℝ))) ^ 2 = 1 := by field_simp [hn_pos.ne']; ring
    nlinarith [sq_nonneg (n : ℝ)]
  nlinarith [dist_nonneg (x := shellPoint n j₁) (y := shellPoint n j₂)]

private lemma dist_shellPoint_ge_one {n₁ n₂ j₁ j₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    (hj₁ : j₁ < 6 * n₁) (hj₂ : j₂ < 6 * n₂) (hne : (n₁, j₁) ≠ (n₂, j₂)) :
    1 ≤ dist (shellPoint n₁ j₁) (shellPoint n₂ j₂) := by
  by_cases hn : n₁ = n₂
  · subst hn; exact dist_shellPoint_same_ge_one hn₁ hj₁ hj₂ (fun h => hne (by simp [h]))
  · have htri : |‖shellPoint n₁ j₁‖ - ‖shellPoint n₂ j₂‖| ≤
        dist (shellPoint n₁ j₁) (shellPoint n₂ j₂) := by
      rw [dist_eq_norm]; exact abs_norm_sub_norm_le _ _
    rw [norm_shellPoint, norm_shellPoint] at htri
    refine le_trans ?_ htri
    rcases lt_or_gt_of_ne hn with hlt | hgt
    · have : (n₁ : ℝ) + 1 ≤ (n₂ : ℝ) := by exact_mod_cast hlt
      rw [abs_of_neg (by linarith)]; linarith
    · have : (n₂ : ℝ) + 1 ≤ (n₁ : ℝ) := by exact_mod_cast hgt
      rw [abs_of_nonneg (by linarith)]; linarith

private def shellCumSum (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => shellCumSum f m + f m

private lemma shellCumSum_strictMono {f : ℕ → ℕ} (hf : ∀ m, 0 < f m) :
    StrictMono (shellCumSum f) :=
  strictMono_nat_of_lt_succ fun m => Nat.lt_add_of_pos_right (hf m)

private noncomputable def sigmaFinEquivNat {f : ℕ → ℕ} (hf : ∀ m, 0 < f m) :
    (Σ m : ℕ, Fin (f m)) ≃ ℕ := by
  refine Equiv.ofBijective (fun p => shellCumSum f p.1 + p.2.1) ⟨?_, ?_⟩
  · rintro ⟨m₁, j₁⟩ ⟨m₂, j₂⟩ heq; dsimp only at heq
    have hm : m₁ = m₂ := by
      rcases lt_trichotomy m₁ m₂ with hlt | h | hgt
      · have h1 : shellCumSum f m₁ + j₁.1 < shellCumSum f (m₁ + 1) := by simp [shellCumSum]
        have h2 : shellCumSum f (m₁ + 1) ≤ shellCumSum f m₂ :=
          (shellCumSum_strictMono hf).monotone (Nat.add_one_le_iff.mpr hlt)
        omega
      · exact h
      · have h1 : shellCumSum f m₂ + j₂.1 < shellCumSum f (m₂ + 1) := by simp [shellCumSum]
        have h2 : shellCumSum f (m₂ + 1) ≤ shellCumSum f m₁ :=
          (shellCumSum_strictMono hf).monotone (Nat.add_one_le_iff.mpr hgt)
        omega
    subst hm; exact Sigma.ext rfl (heq_of_eq (Fin.ext (Nat.add_left_cancel heq)))
  · intro k
    have hex : ∃ m : ℕ, k < shellCumSum f (m + 1) :=
      ⟨k, lt_of_le_of_lt ((shellCumSum_strictMono hf).id_le k)
        (shellCumSum_strictMono hf (Nat.lt_succ_self k))⟩
    classical
    let m := Nat.find hex
    have hlt : k < shellCumSum f (m + 1) := Nat.find_spec hex
    have hge : shellCumSum f m ≤ k := by
      cases hm : m with
      | zero => simp [shellCumSum]
      | succ m' => have := Nat.find_min hex (show m' < m by omega); omega
    refine ⟨⟨m, ⟨k - shellCumSum f m, ?_⟩⟩, ?_⟩
    · show k - shellCumSum f m < f m; simp only [shellCumSum] at hlt; omega
    · change shellCumSum f m + (k - shellCumSum f m) = k; omega

private noncomputable def shellCenter (seq : ℕ → ℕ) (hseq_pos : ∀ m, 1 ≤ seq m) : ℕ → R2 :=
  let e := sigmaFinEquivNat (f := fun m => 6 * seq m) (fun m => by have := hseq_pos m; omega)
  fun i => shellPoint (seq (e.symm i).1) (e.symm i).2.1

private lemma shellCenter_norm (seq : ℕ → ℕ) (hseq_pos : ∀ m, 1 ≤ seq m) (i : ℕ) :
    ‖shellCenter seq hseq_pos i‖ =
      (seq ((sigmaFinEquivNat (f := fun m => 6 * seq m)
        (fun m => by have := hseq_pos m; omega)).symm i).1 : ℝ) := by
  simp only [shellCenter, norm_shellPoint]

private lemma shellCenter_dist_ge_one (seq : ℕ → ℕ) (hseq_pos : ∀ m, 1 ≤ seq m)
    (hseq_inj : Function.Injective seq) {i j : ℕ} (hij : i ≠ j) :
    1 ≤ dist (shellCenter seq hseq_pos i) (shellCenter seq hseq_pos j) := by
  set e := sigmaFinEquivNat (f := fun m => 6 * seq m) (fun m => by have := hseq_pos m; omega)
  have hne_pair : (seq (e.symm i).1, (e.symm i).2.1) ≠ (seq (e.symm j).1, (e.symm j).2.1) := by
    intro h; have hm := hseq_inj (congrArg Prod.fst h); have hj := congrArg Prod.snd h
    apply hij; apply e.symm.injective
    rcases hi : e.symm i with ⟨m₁, j₁⟩; rcases hjj : e.symm j with ⟨m₂, j₂⟩
    rw [hi, hjj] at hm hj; dsimp only at hm hj
    subst hm; exact Sigma.ext rfl (heq_of_eq (Fin.ext hj))
  exact dist_shellPoint_ge_one (hseq_pos _) (hseq_pos _) (e.symm i).2.2 (e.symm j).2.2 hne_pair

private noncomputable def verticalHalfPacking (A : ℕ → R2)
    (hsep : ∀ i j, i ≠ j → 1 ≤ dist (A i) (A j)) : CylinderPacking where
  cyl i := ⟨verticalLine (A i), 1 / 2, by norm_num⟩
  radius := 1 / 2
  radius_pos := by norm_num
  radius_eq _ := rfl
  pairwise_disjoint := by
    intro i j hij
    refine (disjoint_cylinder_iff_lineDist (C₁ := ⟨verticalLine (A i), 1 / 2, by norm_num⟩)
      (C₂ := ⟨verticalLine (A j), 1 / 2, by norm_num⟩) rfl).mpr ?_
    change 2 * (1 / 2 : ℝ) ≤ lineDist (verticalLine (A i)) (verticalLine (A j))
    rw [le_lineDist_iff]; intro p hp q hq
    rw [Line3.mem_carrier_iff, verticalLine_base, verticalLine_dir] at hp hq
    rcases hp with ⟨s, rfl⟩; rcases hq with ⟨t, rfl⟩
    have hsq : dist (A i) (A j) ^ 2 ≤
        dist (embedXY (A i) + s • mkR3 0 0 1) (embedXY (A j) + t • mkR3 0 0 1) ^ 2 := by
      rw [dist_sq_R2, dist_sq_R3]
      simp only [PiLp.add_apply, PiLp.smul_apply, embedXY_apply_zero, embedXY_apply_one,
        embedXY_apply_two, mkR3_apply_zero, mkR3_apply_one, mkR3_apply_two, smul_eq_mul,
        mul_zero, add_zero, zero_add, mul_one]
      nlinarith [sq_nonneg (s - t)]
    have hge : dist (A i) (A j) ≤
        dist (embedXY (A i) + s • mkR3 0 0 1) (embedXY (A j) + t • mkR3 0 0 1) := by
      nlinarith [dist_nonneg (x := A i) (y := A j),
        dist_nonneg (x := embedXY (A i) + s • mkR3 0 0 1) (y := embedXY (A j) + t • mkR3 0 0 1)]
    linarith [hsep i j hij]

private lemma verticalHalfPacking_axisPerpOA (A : ℕ → R2)
    (hsep : ∀ i j, i ≠ j → 1 ≤ dist (A i) (A j)) (i : ℕ) :
    AxisPerpOA ((verticalHalfPacking A hsep).cyl i).axis (A i) :=
  verticalLine_axisPerpOA (A i)

private lemma shellPacking_ballRatio2_bounds (seq : ℕ → ℕ) (hseq_pos : ∀ m, 1 ≤ seq m)
    (hseq_strict : StrictMono seq) {r : ℝ} (hr : 1 ≤ r) (M₁ M₂ : ℕ)
    (hM₁ : ∀ m < M₁, (seq m : ℝ) + 1 / 2 ≤ r)
    (hM₂ : ∀ m, M₂ ≤ m → r + 1 / 2 ≤ (seq m : ℝ)) :
    (∑ m ∈ Finset.range M₁, (6 * seq m : ℝ)) / (4 * r ^ 2) ≤
      ballRatio2 (dualCirclePacking (verticalHalfPacking (shellCenter seq hseq_pos)
          (fun _ _ h => shellCenter_dist_ge_one seq hseq_pos hseq_strict.injective h))
        (shellCenter seq hseq_pos)
        (fun i => (verticalHalfPacking_axisPerpOA _ _ i).intersects)).union r ∧
    ballRatio2 (dualCirclePacking (verticalHalfPacking (shellCenter seq hseq_pos)
          (fun _ _ h => shellCenter_dist_ge_one seq hseq_pos hseq_strict.injective h))
        (shellCenter seq hseq_pos)
        (fun i => (verticalHalfPacking_axisPerpOA _ _ i).intersects)).union r ≤
      (∑ m ∈ Finset.range M₂, (6 * seq m : ℝ)) / (4 * r ^ 2) := by
  set A := shellCenter seq hseq_pos
  have hsep : ∀ i j, i ≠ j → 1 ≤ dist (A i) (A j) :=
    fun _ _ h => shellCenter_dist_ge_one seq hseq_pos hseq_strict.injective h
  set P := verticalHalfPacking A hsep
  set P2 := dualCirclePacking P A (fun i => (verticalHalfPacking_axisPerpOA A hsep i).intersects)
  set f : ℕ → ℕ := fun m => 6 * seq m
  have hf : ∀ m, 0 < f m := fun m => by have := hseq_pos m; simp only [f]; omega
  set e := sigmaFinEquivNat hf
  have hcum_eq : ∀ M : ℕ, (shellCumSum f M : ℝ) = ∑ m ∈ Finset.range M, (6 * seq m : ℝ) := by
    intro M; induction M with
    | zero => simp [shellCumSum]
    | succ M ih => rw [shellCumSum, Nat.cast_add, Finset.sum_range_succ, ih]; simp [f]
  have hr_pos : 0 < r := by linarith
  have hP2_rad : P2.radius = 1 / 2 := by rw [dualCirclePacking_radius]; rfl
  have hP2_ctr : P2.center = A := dualCirclePacking_center P A _
  have hsub_inner : (⋃ i ∈ Finset.range (shellCumSum f M₁), Metric.ball (P2.center i) P2.radius) ⊆
      Metric.ball (0 : R2) r ∩ P2.union := by
    intro x hx; simp only [Set.mem_iUnion, Finset.mem_range] at hx; rcases hx with ⟨i, hi, hxi⟩
    refine ⟨?_, by rw [CirclePacking.union_def]; exact Set.mem_iUnion.mpr ⟨i, hxi⟩⟩
    rw [Metric.mem_ball, dist_zero_right]; rw [Metric.mem_ball, hP2_rad, hP2_ctr] at hxi
    have hm_lt : (e.symm i).1 < M₁ := by
      by_contra hge; push Not at hge
      have h1 := (shellCumSum_strictMono hf).monotone hge
      have h2 : shellCumSum f (e.symm i).1 + (e.symm i).2.1 = i := e.apply_symm_apply i; omega
    have htri : ‖x‖ ≤ dist x (A i) + ‖A i‖ := by
      simpa only [dist_zero_right] using dist_triangle x (A i) 0
    rw [shellCenter_norm seq hseq_pos i] at htri; linarith [hM₁ (e.symm i).1 hm_lt]
  have hsub_outer : Metric.ball (0 : R2) r ∩ P2.union ⊆
      ⋃ i ∈ Finset.range (shellCumSum f M₂), Metric.ball (P2.center i) P2.radius := by
    intro x ⟨hx_ball, hx_u⟩
    rw [CirclePacking.union_def, Set.mem_iUnion] at hx_u; rcases hx_u with ⟨i, hxi⟩
    simp only [Set.mem_iUnion, Finset.mem_range]; refine ⟨i, ?_, hxi⟩
    rw [Metric.mem_ball, dist_zero_right] at hx_ball
    rw [Metric.mem_ball, hP2_rad, hP2_ctr] at hxi
    have hm_lt : (e.symm i).1 < M₂ := by
      by_contra hge; push Not at hge
      have htri : ‖A i‖ ≤ dist x (A i) + ‖x‖ := by
        rw [dist_comm]; simpa only [dist_zero_right] using dist_triangle (A i) x 0
      rw [shellCenter_norm seq hseq_pos i] at htri; linarith [hM₂ (e.symm i).1 hge]
    have hi_eq : shellCumSum f (e.symm i).1 + (e.symm i).2.1 = i := e.apply_symm_apply i
    have h1 : shellCumSum f (e.symm i).1 + (e.symm i).2.1 < shellCumSum f ((e.symm i).1 + 1) := by
      simp only [shellCumSum]; exact Nat.add_lt_add_left (e.symm i).2.2 _
    have h2 : shellCumSum f ((e.symm i).1 + 1) ≤ shellCumSum f M₂ :=
      (shellCumSum_strictMono hf).monotone (Nat.add_one_le_iff.mpr hm_lt)
    omega
  have hmeas_sum : ∀ N : ℕ,
      volume.real (⋃ i ∈ Finset.range N, Metric.ball (P2.center i) P2.radius) =
        (N : ℝ) * (Real.pi / 4) := fun N => by
    rw [measureReal_biUnion_finset (fun i _ j _ hij => P2.pairwise_disjoint hij)
      (fun _ _ => measurableSet_ball) (fun _ _ => Metric.isBounded_ball.measure_lt_top.ne)]
    simp [fun i : ℕ => show volume.real (Metric.ball (P2.center i) P2.radius) = Real.pi / 4 by
      rw [hP2_rad, volume_real_ball_R2 _ (by norm_num)]; ring]
  have hvol_ge : (shellCumSum f M₁ : ℝ) * (Real.pi / 4) ≤
      volume.real (Metric.ball (0 : R2) r ∩ P2.union) := by
    rw [← hmeas_sum (shellCumSum f M₁)]
    exact measureReal_mono hsub_inner
      ((measure_mono Set.inter_subset_left).trans_lt Metric.isBounded_ball.measure_lt_top).ne
  have hvol_le : volume.real (Metric.ball (0 : R2) r ∩ P2.union) ≤
      (shellCumSum f M₂ : ℝ) * (Real.pi / 4) := by
    rw [← hmeas_sum (shellCumSum f M₂)]
    refine measureReal_mono hsub_outer ?_
    rw [measure_biUnion_finset (fun i _ j _ hij => P2.pairwise_disjoint hij)
      (fun _ _ => measurableSet_ball)]
    exact (ENNReal.sum_lt_top.mpr fun _ _ => Metric.isBounded_ball.measure_lt_top).ne
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'; have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr_pos.ne'
  rw [ballRatio2_def, volume_real_ball_R2 0 hr_pos.le]
  exact ⟨(div_le_div_of_nonneg_right hvol_ge (by positivity)).trans_eq'
      (by rw [hcum_eq M₁]; field_simp [hpi, hr2]),
    (div_le_div_of_nonneg_right hvol_le (by positivity)).trans_eq
      (by rw [hcum_eq M₂]; field_simp [hpi, hr2])⟩

/-! ### Section 5: Refutation of Corollary 2.6 (`paper.tex:417-426`) -/

private lemma sum_range_six_mul_succ (N : ℕ) :
    (∑ m ∈ Finset.range N, (6 * (m + 1 : ℕ) : ℝ)) = 3 * (N : ℝ) * ((N : ℝ) + 1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- Refutation of Corollary 2.6 (`paper.tex:417-426`): there exists a vertical cylinder packing
of radius `1/2` whose axes meet the `(x, y)`-plane perpendicularly to `OA_i` at points `A_i` of
integer norm with pairwise distances `≥ 1`, yet `δ⁺(P) = 3/4 > 3π/16`. -/
theorem cor_integer_norm_upper_density_refuted :
    ∃ (P : CylinderPacking) (A : ℕ → R2),
      (∀ i, AxisPerpOA (P.cyl i).axis (A i)) ∧
      P.radius = 1 / 2 ∧
      (∀ i, ∃ n : ℕ, ‖A i‖ = n) ∧
      (∀ i j, i ≠ j → 1 ≤ dist (A i) (A j)) ∧
      3 * Real.pi / 16 < upperDensity3 P := by
  let seq : ℕ → ℕ := fun m => m + 1
  have hseq_pos : ∀ m, 1 ≤ seq m := fun m => Nat.succ_le_succ (Nat.zero_le m)
  have hseq_strict : StrictMono seq := fun _ _ h => Nat.succ_lt_succ h
  let A : ℕ → R2 := shellCenter seq hseq_pos
  have hsep : ∀ i j, i ≠ j → 1 ≤ dist (A i) (A j) :=
    fun _ _ h => shellCenter_dist_ge_one seq hseq_pos hseq_strict.injective h
  let P : CylinderPacking := verticalHalfPacking A hsep
  have hA : ∀ i, AxisPerpOA (P.cyl i).axis (A i) := verticalHalfPacking_axisPerpOA A hsep
  refine ⟨P, A, hA, rfl, fun i => ⟨_, shellCenter_norm seq hseq_pos i⟩, hsep, ?_⟩
  set P2 := dualCirclePacking P A (fun i => (hA i).intersects)
  have hd2 : HasDensity2 P2 (3 / 4 : ℝ) := by
    rw [hasDensity2_iff, Metric.tendsto_atTop]; intro ε hε
    refine ⟨max 2 (6 / ε), fun r hr => ?_⟩
    have hr2 : 2 ≤ r := le_trans (le_max_left _ _) hr
    have hr_eps : 6 / ε ≤ r := le_trans (le_max_right _ _) hr
    set M₁ : ℕ := Nat.floor (r - 1 / 2); set M₂ : ℕ := Nat.ceil (r + 1 / 2)
    obtain ⟨hlo, hhi⟩ := shellPacking_ballRatio2_bounds seq hseq_pos hseq_strict (r := r)
      (by linarith) M₁ M₂
      (fun m hm => by
        have h1 : ((m + 1 : ℕ) : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hm
        have h2 := Nat.floor_le (show (0 : ℝ) ≤ r - 1 / 2 by linarith); simp only [seq]; linarith)
      (fun m hm => by
        have h1 : (M₂ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        have h2 := Nat.le_ceil (r + 1 / 2); simp only [seq]; push_cast; linarith)
    rw [sum_range_six_mul_succ] at hlo hhi
    have hM₁_gt : r - 3 / 2 < (M₁ : ℝ) := by linarith [Nat.lt_floor_add_one (r - 1 / 2)]
    have hM₂_lt : (M₂ : ℝ) < r + 3 / 2 := by
      linarith [Nat.ceil_lt_add_one (show (0 : ℝ) ≤ r + 1 / 2 by linarith)]
    have hlow_err : 3 / 4 - 3 / r < 3 * (M₁ : ℝ) * ((M₁ : ℝ) + 1) / (4 * r ^ 2) := by
      rw [show 3 / 4 - 3 / r = (3 * r ^ 2 - 12 * r) / (4 * r ^ 2) by
        field_simp [show r ≠ 0 by linarith]; ring]
      exact div_lt_div_of_pos_right (by nlinarith only [hr2, hM₁_gt]) (by positivity)
    have hhi_err : 3 * (M₂ : ℝ) * ((M₂ : ℝ) + 1) / (4 * r ^ 2) < 3 / 4 + 6 / r := by
      rw [show 3 / 4 + 6 / r = (3 * r ^ 2 + 24 * r) / (4 * r ^ 2) by
        field_simp [show r ≠ 0 by linarith]; ring]
      exact div_lt_div_of_pos_right
        (by nlinarith only [hr2, hM₂_lt, Nat.cast_nonneg (α := ℝ) M₂]) (by positivity)
    have h6r : 6 / r ≤ ε := by rw [div_le_iff₀ (by linarith)]; linarith [(div_le_iff₀ hε).mp hr_eps]
    have h3r : 3 / r < 6 / r := div_lt_div_of_pos_right (by norm_num) (by linarith)
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  rw [(hasDensity3_of_hasDensity2 P A hA hd2).upperDensity3_eq]
  linarith [Real.pi_lt_four]

/-! ### Section 6: Refutation of Literal Lemma 2.3 (`paper.tex:331-336`) -/

private def lacRadius (m : ℕ) : ℕ :=
  let k := Nat.log 4 (3 * m + 1); 4 ^ k + (m - (4 ^ k - 1) / 3)

private lemma lacBlockStart_mul_three (k : ℕ) : 3 * ((4 ^ k - 1) / 3) = 4 ^ k - 1 := by
  refine Nat.mul_div_cancel' ?_
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨q, hq⟩ := ih; have h1 := Nat.one_le_pow k 4 (by norm_num)
    exact ⟨4 * q + 1, by rw [pow_succ']; omega⟩

private lemma lacRadius_block_bounds (m : ℕ) :
    (4 ^ Nat.log 4 (3 * m + 1) - 1) / 3 ≤ m ∧
      m < (4 ^ (Nat.log 4 (3 * m + 1) + 1) - 1) / 3 := by
  set k := Nat.log 4 (3 * m + 1)
  have h1 : 4 ^ k ≤ 3 * m + 1 := Nat.pow_log_le_self 4 (show 3 * m + 1 ≠ 0 by omega)
  have h2 : 3 * m + 1 < 4 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 4) (3 * m + 1)
  have hm1 := lacBlockStart_mul_three k; have hm2 := lacBlockStart_mul_three (k + 1)
  have hp1 := Nat.one_le_pow k 4 (by norm_num); have hp2 := Nat.one_le_pow (k + 1) 4 (by norm_num)
  omega

private lemma lacRadius_eq_of_block {k m : ℕ}
    (hlo : (4 ^ k - 1) / 3 ≤ m) (hhi : m < (4 ^ (k + 1) - 1) / 3) :
    lacRadius m = 4 ^ k + (m - (4 ^ k - 1) / 3) := by
  have hm1 := lacBlockStart_mul_three k; have hm2 := lacBlockStart_mul_three (k + 1)
  have hp1 := Nat.one_le_pow k 4 (by norm_num); have hp2 := Nat.one_le_pow (k + 1) 4 (by norm_num)
  have hlog : Nat.log 4 (3 * m + 1) = k := le_antisymm
    (Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mpr (by omega)))
    ((Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr (by omega))
  simp only [lacRadius, hlog]

private lemma lacRadius_pos (m : ℕ) : 1 ≤ lacRadius m := by
  simp only [lacRadius]; have hp := Nat.one_le_pow (Nat.log 4 (3 * m + 1)) 4 (by norm_num); omega

private lemma lacRadius_strictMono : StrictMono lacRadius := by
  refine strictMono_nat_of_lt_succ fun m => ?_
  set k := Nat.log 4 (3 * m + 1); have ⟨hlo, hhi⟩ := lacRadius_block_bounds m
  change (4 ^ k - 1) / 3 ≤ m at hlo; change m < (4 ^ (k + 1) - 1) / 3 at hhi
  have hm1 := lacBlockStart_mul_three k; have hm2 := lacBlockStart_mul_three (k + 1)
  have hp1 := Nat.one_le_pow k 4 (by norm_num); have hp2 := Nat.one_le_pow (k + 1) 4 (by norm_num)
  rw [lacRadius_eq_of_block hlo hhi]
  by_cases hlast : m + 1 < (4 ^ (k + 1) - 1) / 3
  · rw [lacRadius_eq_of_block (k := k) (by omega) hlast]; omega
  · have hhi2 : m + 1 < (4 ^ (k + 2) - 1) / 3 := by
      have hm3 := lacBlockStart_mul_three (k + 2)
      have hpow : 4 ^ (k + 1) < 4 ^ (k + 2) := Nat.pow_lt_pow_right (by norm_num) (by omega)
      omega
    rw [lacRadius_eq_of_block (k := k + 1) (by omega) hhi2]
    have hpow : 4 ^ (k + 1) = 4 * 4 ^ k := by rw [pow_succ']
    omega

private lemma lacSum_block_part (k t : ℕ) (ht : t ≤ 4 ^ k) :
    (∑ j ∈ Finset.range t, (6 * lacRadius ((4 ^ k - 1) / 3 + j) : ℝ)) =
      6 * (4 : ℝ) ^ k * (t : ℝ) + 3 * (t : ℝ) * ((t : ℝ) - 1) := by
  have hm0 := lacBlockStart_mul_three k; have hm1 := lacBlockStart_mul_three (k + 1)
  have hpow : 4 ^ (k + 1) = 4 * 4 ^ k := by rw [pow_succ']
  have hp0 := Nat.one_le_pow k 4 (by norm_num)
  have hcongr : ∑ j ∈ Finset.range t, (6 * lacRadius ((4 ^ k - 1) / 3 + j) : ℝ) =
      ∑ j ∈ Finset.range t, (6 * ((4 : ℝ) ^ k + (j : ℝ))) := by
    apply Finset.sum_congr rfl; intro j hj; rw [Finset.mem_range] at hj
    rw [lacRadius_eq_of_block (k := k) (by omega) (by omega), Nat.add_sub_cancel_left]
    push_cast; ring
  have hsum_j : ∑ j ∈ Finset.range t, (j : ℝ) = (t : ℝ) * ((t : ℝ) - 1) / 2 := by
    cases t with
    | zero => simp
    | succ t' =>
      have hreal : ((∑ j ∈ Finset.range (t' + 1), j : ℕ) : ℝ) * 2 =
          ((t' + 1 : ℕ) : ℝ) * ((t' : ℕ) : ℝ) := by
        exact_mod_cast Finset.sum_range_id_mul_two (t' + 1)
      rw [Nat.cast_sum] at hreal; push_cast at hreal ⊢; linarith
  rw [hcongr, show ∑ j ∈ Finset.range t, (6 * ((4 : ℝ) ^ k + (j : ℝ))) =
      ∑ _ ∈ Finset.range t, (6 * (4 : ℝ) ^ k) + 6 * ∑ j ∈ Finset.range t, (j : ℝ) by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hsum_j]; ring

private lemma lacSum_block_end (k : ℕ) :
    (∑ m ∈ Finset.range ((4 ^ k - 1) / 3), (6 * lacRadius m : ℝ)) =
      (3 / 5 : ℝ) * (4 : ℝ) ^ (2 * k) - (3 / 5 : ℝ) - (4 : ℝ) ^ k + 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hm0 := lacBlockStart_mul_three k; have hm1 := lacBlockStart_mul_three (k + 1)
    have hpow : 4 ^ (k + 1) = 4 * 4 ^ k := by rw [pow_succ']
    have hp0 := Nat.one_le_pow k 4 (by norm_num)
    rw [show (4 ^ (k + 1) - 1) / 3 = (4 ^ k - 1) / 3 + 4 ^ k by omega,
      Finset.sum_range_add, ih, lacSum_block_part k (4 ^ k) le_rfl]
    push_cast
    rw [show (4 : ℝ) ^ (2 * (k + 1)) = 16 * ((4 : ℝ) ^ k) ^ 2 by
        rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add,
          show (4 : ℝ) ^ (2 * k) = ((4 : ℝ) ^ k) ^ 2 by rw [mul_comm, pow_mul]]; norm_num; ring,
      show (4 : ℝ) ^ (2 * k) = ((4 : ℝ) ^ k) ^ 2 by rw [mul_comm, pow_mul],
      show (4 : ℝ) ^ (k + 1) = 4 * (4 : ℝ) ^ k by rw [pow_succ']]; ring

private lemma lacRadius_at_block_ge (k t : ℕ) (ht : t ≤ 4 ^ k) :
    ∀ m, (4 ^ k - 1) / 3 + t ≤ m → 4 ^ k + t ≤ lacRadius m := by
  intro m hm
  have hm0 := lacBlockStart_mul_three k; have hm1 := lacBlockStart_mul_three (k + 1)
  have hpow : 4 ^ (k + 1) = 4 * 4 ^ k := by rw [pow_succ']
  have hp0 := Nat.one_le_pow k 4 (by norm_num)
  by_cases hlt : m < (4 ^ (k + 1) - 1) / 3
  · rw [lacRadius_eq_of_block (k := k) (by omega) hlt]; omega
  · have hlog : k + 1 ≤ Nat.log 4 (3 * m + 1) :=
      (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr (by omega)
    have hpow_le := Nat.pow_le_pow_right (show 1 ≤ 4 by norm_num) hlog
    simp only [lacRadius]; omega

private lemma lacRadius_at_block_lt (k t : ℕ) (ht : t ≤ 4 ^ k) :
    ∀ m < (4 ^ k - 1) / 3 + t, lacRadius m + 1 ≤ 4 ^ k + t := by
  intro m hm
  have hm0 := lacBlockStart_mul_three k; have hm1 := lacBlockStart_mul_three (k + 1)
  have hpow : 4 ^ (k + 1) = 4 * 4 ^ k := by rw [pow_succ']
  have hp0 := Nat.one_le_pow k 4 (by norm_num)
  by_cases hlt : m < (4 ^ k - 1) / 3
  · set j := Nat.log 4 (3 * m + 1)
    have hlog_lt : j < k := (Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mpr (by omega)
    have ⟨_, hhi_j⟩ := lacRadius_block_bounds m; change m < (4 ^ (j + 1) - 1) / 3 at hhi_j
    have hmj0 := lacBlockStart_mul_three j; have hmj1 := lacBlockStart_mul_three (j + 1)
    have hpj := Nat.one_le_pow j 4 (by norm_num)
    have hpowj : 4 ^ (j + 1) = 4 * 4 ^ j := by rw [pow_succ']
    have hpow_le := Nat.pow_le_pow_right (show 1 ≤ 4 by norm_num) hlog_lt
    simp only [lacRadius]; omega
  · rw [lacRadius_eq_of_block (k := k) (by omega) (by omega)]; omega

private noncomputable def lacP : CylinderPacking :=
  verticalHalfPacking (shellCenter lacRadius lacRadius_pos)
    (fun _ _ h => shellCenter_dist_ge_one lacRadius lacRadius_pos lacRadius_strictMono.injective h)

private lemma lacP_axisPerpOA (i : ℕ) :
    AxisPerpOA (lacP.cyl i).axis (shellCenter lacRadius lacRadius_pos i) :=
  verticalHalfPacking_axisPerpOA _ _ i

private noncomputable def lacP2 : CirclePacking :=
  dualCirclePacking lacP (shellCenter lacRadius lacRadius_pos)
    (fun i => (lacP_axisPerpOA i).intersects)

private lemma lacP2_ballRatio2_bounds {r : ℝ} (hr : 1 ≤ r) (M₁ M₂ : ℕ)
    (hM₁ : ∀ m < M₁, (lacRadius m : ℝ) + 1 / 2 ≤ r)
    (hM₂ : ∀ m, M₂ ≤ m → r + 1 / 2 ≤ (lacRadius m : ℝ)) :
    (∑ m ∈ Finset.range M₁, (6 * lacRadius m : ℝ)) / (4 * r ^ 2) ≤
      ballRatio2 lacP2.union r ∧
    ballRatio2 lacP2.union r ≤
      (∑ m ∈ Finset.range M₂, (6 * lacRadius m : ℝ)) / (4 * r ^ 2) :=
  shellPacking_ballRatio2_bounds lacRadius lacRadius_pos lacRadius_strictMono hr M₁ M₂ hM₁ hM₂

private lemma quad_step_diff {Q x t : ℝ} (hQ : 0 ≤ Q) (hx0 : 0 ≤ x) (hxQ : x ≤ Q)
    (ht0 : 0 ≤ t) (htQ : t ≤ Q) (hxt : x - t ≤ 3 / 2) :
    (6 * Q * x + 3 * x ^ 2) - (6 * Q * t + 3 * t ^ 2) ≤ 18 * Q := by
  rw [show (6 * Q * x + 3 * x ^ 2) - (6 * Q * t + 3 * t ^ 2) =
      (x - t) * (6 * Q + 3 * (x + t)) by ring]
  nlinarith only [hQ, hx0, hxQ, ht0, htQ, hxt]

private lemma lacP2_block_approx {k : ℕ} (hk : 2 ≤ k) {r : ℝ}
    (hlo : (4 : ℝ) ^ k ≤ r) (hhi : r < (4 : ℝ) ^ (k + 1)) :
    let Q : ℝ := (4 : ℝ) ^ k
    let S : ℝ := if r ≤ 2 * Q then 3 * r ^ 2 - (12 / 5 : ℝ) * Q ^ 2 else (48 / 5 : ℝ) * Q ^ 2
    (S - 24 * r) / (4 * r ^ 2) ≤ ballRatio2 lacP2.union r ∧
      ballRatio2 lacP2.union r ≤ (S + 24 * r) / (4 * r ^ 2) := by
  have h4k_ge16 : (16 : ℝ) ≤ (4 : ℝ) ^ k := by
    exact_mod_cast Nat.pow_le_pow_right (show 1 ≤ 4 by norm_num) hk
  have h4k_pos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
  have hr_pos : 0 < r := by linarith
  set B0 := (4 ^ k - 1) / 3; set B1 := (4 ^ (k + 1) - 1) / 3
  have hm0 := lacBlockStart_mul_three k; have hm1 := lacBlockStart_mul_three (k + 1)
  have hp0 := Nat.one_le_pow k 4 (by norm_num)
  have hpow : 4 ^ (k + 1) = 4 * 4 ^ k := by rw [pow_succ']
  have hB1 : B1 = B0 + 4 ^ k := by omega
  set Q : ℝ := (4 : ℝ) ^ k
  have hQ2 : (4 : ℝ) ^ (2 * k) = Q ^ 2 := by rw [mul_comm, pow_mul]
  have hQ2_succ : (4 : ℝ) ^ (2 * (k + 1)) = 16 * Q ^ 2 := by
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add, hQ2]; norm_num; ring
  have h4k1 : (4 : ℝ) ^ (k + 1) = 4 * Q := by rw [pow_succ']
  have hsum_t : ∀ t : ℕ, t ≤ 4 ^ k →
      (∑ m ∈ Finset.range (B0 + t), (6 * lacRadius m : ℝ)) =
        (3 / 5 : ℝ) * Q ^ 2 - 3 / 5 - Q + 1 + 6 * Q * (t : ℝ) +
          3 * (t : ℝ) * ((t : ℝ) - 1) := fun t ht => by
    rw [Finset.sum_range_add, lacSum_block_end k, lacSum_block_part k t ht, hQ2]; ring
  set t₁ : ℕ := min (4 ^ k) (Nat.floor (r - 1 / 2) - 4 ^ k)
  set t₂ : ℕ := min (4 ^ k) (Nat.ceil (r + 1 / 2) - 4 ^ k)
  set M₂ : ℕ := if r + 1 / 2 ≤ 4 * Q then B0 + t₂ else B1 + 1
  have hM₁ : ∀ m < B0 + t₁, (lacRadius m : ℝ) + 1 / 2 ≤ r := fun m hm => by
    have hrad := lacRadius_at_block_lt k t₁ (min_le_left _ _) m hm
    have ht1_le := min_le_right (4 ^ k) (Nat.floor (r - 1 / 2) - 4 ^ k)
    by_cases hfl2 : 4 ^ k ≤ Nat.floor (r - 1 / 2)
    · have h1 : (lacRadius m : ℝ) + 1 ≤ (Nat.floor (r - 1 / 2) : ℝ) := by
        exact_mod_cast (show lacRadius m + 1 ≤ Nat.floor (r - 1 / 2) by omega)
      linarith [Nat.floor_le (show (0 : ℝ) ≤ r - 1 / 2 by linarith)]
    · have h1 : (lacRadius m : ℝ) + 1 ≤ (4 : ℝ) ^ k := by
        exact_mod_cast (show lacRadius m + 1 ≤ 4 ^ k by omega)
      linarith
  have hM₂ : ∀ m, M₂ ≤ m → r + 1 / 2 ≤ (lacRadius m : ℝ) := fun m hm => by
    simp only [M₂] at hm; split_ifs at hm with hnear
    · by_cases hcase : Nat.ceil (r + 1 / 2) - 4 ^ k ≤ 4 ^ k
      · have ht2_eq : t₂ = Nat.ceil (r + 1 / 2) - 4 ^ k := min_eq_right hcase
        have hrad := lacRadius_at_block_ge k t₂ (min_le_left _ _) m hm
        have hceil_ge : 4 ^ k ≤ Nat.ceil (r + 1 / 2) := by
          have h1 : ((4 ^ k : ℕ) : ℝ) ≤ (Nat.ceil (r + 1 / 2) : ℝ) :=
            (show ((4 ^ k : ℕ) : ℝ) ≤ r + 1 / 2 by push_cast; linarith).trans (Nat.le_ceil _)
          exact_mod_cast h1
        exact (Nat.le_ceil (r + 1 / 2)).trans (by exact_mod_cast (show Nat.ceil (r + 1 / 2) ≤
          lacRadius m by omega))
      · have ht2_eq : t₂ = 4 ^ k := min_eq_left (le_of_not_ge hcase)
        have hlog : k + 1 ≤ Nat.log 4 (3 * m + 1) :=
          (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr (by omega)
        have hrad_ge : (4 : ℝ) ^ (k + 1) ≤ (lacRadius m : ℝ) := by
          exact_mod_cast (show 4 ^ (k + 1) ≤ lacRadius m by
            simp only [lacRadius]
            have := Nat.pow_le_pow_right (show 1 ≤ 4 by norm_num) hlog; omega)
        linarith
    · have hrad := lacRadius_at_block_ge (k + 1) 1 (Nat.one_le_pow (k + 1) 4 (by norm_num)) m hm
      have hcast : (4 : ℝ) ^ (k + 1) + 1 ≤ (lacRadius m : ℝ) := by exact_mod_cast hrad
      linarith
  obtain ⟨hlo_br, hhi_br⟩ := lacP2_ballRatio2_bounds (by linarith) (B0 + t₁) M₂ hM₁ hM₂
  set x : ℝ := min (r - Q) Q
  have hx0 : 0 ≤ x := le_min (by linarith) h4k_pos.le; have hxQ : x ≤ Q := min_le_right _ _
  have ht1_le : (t₁ : ℝ) ≤ Q := by
    have h : (t₁ : ℝ) ≤ (4 : ℝ) ^ k := by exact_mod_cast min_le_left (4 ^ k) _
    exact h
  have ht2_le4 : (t₂ : ℝ) ≤ Q := by
    have h : (t₂ : ℝ) ≤ (4 : ℝ) ^ k := by exact_mod_cast min_le_left (4 ^ k) _
    exact h
  have ht1_ge : x - 3 / 2 ≤ (t₁ : ℝ) := by
    have hfl_gt : r - 3 / 2 < (Nat.floor (r - 1 / 2) : ℝ) := by
      linarith [Nat.lt_floor_add_one (r - 1 / 2)]
    by_cases hmin : 4 ^ k ≤ Nat.floor (r - 1 / 2) - 4 ^ k
    · rw [show t₁ = 4 ^ k from min_eq_left hmin, Nat.cast_pow, Nat.cast_ofNat]; linarith
    · rw [show t₁ = Nat.floor (r - 1 / 2) - 4 ^ k from min_eq_right (le_of_not_ge hmin)]
      have hx_le : x ≤ r - Q := min_le_left _ _
      by_cases hfl2 : 4 ^ k ≤ Nat.floor (r - 1 / 2)
      · rw [Nat.cast_sub hfl2, Nat.cast_pow, Nat.cast_ofNat]; linarith
      · have hfl_lt : (Nat.floor (r - 1 / 2) : ℝ) < (4 : ℝ) ^ k := by
          exact_mod_cast lt_of_not_ge hfl2
        rw [show Nat.floor (r - 1 / 2) - 4 ^ k = 0 by omega, Nat.cast_zero]; linarith
  have ht2_le : (t₂ : ℝ) ≤ x + 3 / 2 := by
    have hceil_lt : (Nat.ceil (r + 1 / 2) : ℝ) < r + 3 / 2 := by
      linarith [Nat.ceil_lt_add_one (show (0 : ℝ) ≤ r + 1 / 2 by linarith)]
    have hceil_ge : 4 ^ k ≤ Nat.ceil (r + 1 / 2) := by
      have h1 : ((4 ^ k : ℕ) : ℝ) ≤ (Nat.ceil (r + 1 / 2) : ℝ) :=
        (show ((4 ^ k : ℕ) : ℝ) ≤ r + 1 / 2 by push_cast; linarith).trans (Nat.le_ceil _)
      exact_mod_cast h1
    by_cases hr2 : r ≤ 2 * Q
    · have hle : (t₂ : ℝ) ≤ ((Nat.ceil (r + 1 / 2) - 4 ^ k : ℕ) : ℝ) := by
        exact_mod_cast min_le_right (4 ^ k) (Nat.ceil (r + 1 / 2) - 4 ^ k)
      rw [Nat.cast_sub hceil_ge, Nat.cast_pow, Nat.cast_ofNat] at hle
      rw [show x = r - Q from min_eq_left (by linarith)]; linarith
    · push Not at hr2; rw [show x = Q from min_eq_right (by linarith)]; linarith
  set Sideal : ℝ := (3 / 5 : ℝ) * Q ^ 2 + 6 * Q * x + 3 * x ^ 2
  have hS_eq : Sideal =
      if r ≤ 2 * Q then 3 * r ^ 2 - (12 / 5 : ℝ) * Q ^ 2 else (48 / 5 : ℝ) * Q ^ 2 := by
    simp only [Sideal]; split_ifs with hr2
    · rw [show x = r - Q from min_eq_left (by linarith)]; ring
    · push Not at hr2; rw [show x = Q from min_eq_right (by linarith)]; ring
  have hS_lo : Sideal - 24 * r ≤ ∑ m ∈ Finset.range (B0 + t₁), (6 * lacRadius m : ℝ) := by
    rw [hsum_t t₁ (min_le_left _ _)]
    have hq := quad_step_diff h4k_pos.le hx0 hxQ (Nat.cast_nonneg t₁) ht1_le (by linarith)
    have ht1_sq : 3 * (t₁ : ℝ) * ((t₁ : ℝ) - 1) = 3 * (t₁ : ℝ) ^ 2 - 3 * (t₁ : ℝ) := by ring
    simp only [Sideal]; linarith
  have hS_hi : ∑ m ∈ Finset.range M₂, (6 * lacRadius m : ℝ) ≤ Sideal + 24 * r := by
    simp only [M₂]; split_ifs with hnear
    · rw [hsum_t t₂ (min_le_left _ _)]
      have hq := quad_step_diff h4k_pos.le (Nat.cast_nonneg t₂) ht2_le4 hx0 hxQ (by linarith)
      have ht2_sq : 3 * (t₂ : ℝ) * ((t₂ : ℝ) - 1) = 3 * (t₂ : ℝ) ^ 2 - 3 * (t₂ : ℝ) := by ring
      have ht2_nn : 0 ≤ (t₂ : ℝ) := Nat.cast_nonneg t₂
      simp only [Sideal]; linarith
    · push Not at hnear; rw [Finset.sum_range_succ, lacSum_block_end (k + 1), hQ2_succ]
      have hlast : lacRadius B1 = 4 ^ (k + 1) := by
        have hhi2 : B1 < (4 ^ (k + 2) - 1) / 3 := by
          have hm2 := lacBlockStart_mul_three (k + 2)
          have hpow2 : 4 ^ (k + 1) < 4 ^ (k + 2) := Nat.pow_lt_pow_right (by norm_num) (by omega)
          omega
        rw [lacRadius_eq_of_block (k := k + 1) le_rfl hhi2]; simp
      have hlast_r : (6 * (lacRadius B1 : ℝ)) = 24 * Q := by rw [hlast]; push_cast; rw [h4k1]; ring
      have hx_eq : x = Q := min_eq_right (by linarith)
      simp only [Sideal, hx_eq]; rw [hlast_r, h4k1]; linarith
  dsimp only; rw [← hS_eq]
  exact ⟨(div_le_div_of_nonneg_right hS_lo (by positivity)).trans hlo_br,
    hhi_br.trans (div_le_div_of_nonneg_right hS_hi (by positivity))⟩

private lemma lacP2_block_bounds {k : ℕ} (hk : 2 ≤ k) {r : ℝ}
    (hlo : (4 : ℝ) ^ k ≤ r) (hhi : r < (4 : ℝ) ^ (k + 1)) :
    ballRatio2 lacP2.union r ≤ 3 / 5 + 6 / r ∧ 3 / 20 - 6 / r ≤ ballRatio2 lacP2.union r ∧
    (r ≤ (4 : ℝ) ^ k * (17 / 10) ∨ (4 : ℝ) ^ k * (21 / 10) ≤ r →
      ballRatio2 lacP2.union r ≤ 11 / 20 + 6 / r) ∧
    ((4 : ℝ) ^ k * (11 / 10) ≤ r ∧ r ≤ (4 : ℝ) ^ k * (16 / 5) →
      23 / 100 - 6 / r ≤ ballRatio2 lacP2.union r) := by
  set Q : ℝ := (4 : ℝ) ^ k; have hQ_pos : 0 < Q := by positivity
  have hr_pos : 0 < r := lt_of_lt_of_le hQ_pos hlo
  have h4Q : r < 4 * Q := by rw [pow_succ'] at hhi; linarith
  obtain ⟨hbr_lo, hbr_hi⟩ := lacP2_block_approx hk hlo hhi
  set S : ℝ := if r ≤ 2 * Q then 3 * r ^ 2 - (12 / 5 : ℝ) * Q ^ 2 else (48 / 5 : ℝ) * Q ^ 2
  have hS_le : ∀ c : ℝ, S ≤ 4 * c * r ^ 2 → ballRatio2 lacP2.union r ≤ c + 6 / r := fun c hc => by
    have h1 := div_le_div_of_nonneg_right (show S + 24 * r ≤ 4 * c * r ^ 2 + 24 * r by linarith)
      (by positivity : 0 ≤ 4 * r ^ 2)
    have h2 : (4 * c * r ^ 2 + 24 * r) / (4 * r ^ 2) = c + 6 / r := by field_simp [hr_pos.ne']; ring
    linarith
  have hS_ge : ∀ c : ℝ, 4 * c * r ^ 2 ≤ S → c - 6 / r ≤ ballRatio2 lacP2.union r := fun c hc => by
    have h1 := div_le_div_of_nonneg_right (show 4 * c * r ^ 2 - 24 * r ≤ S - 24 * r by linarith)
      (by positivity : 0 ≤ 4 * r ^ 2)
    have h2 : (4 * c * r ^ 2 - 24 * r) / (4 * r ^ 2) = c - 6 / r := by field_simp [hr_pos.ne']; ring
    linarith
  refine ⟨hS_le (3 / 5) ?_, hS_ge (3 / 20) ?_, fun hc => hS_le (11 / 20) ?_,
      fun ⟨h1, h2⟩ => hS_ge (23 / 100) ?_⟩
  · simp only [S]; split_ifs with hr2 <;> nlinarith only [hQ_pos, hlo, hr2]
  · simp only [S]; split_ifs with hr2 <;> nlinarith only [hQ_pos, hlo, h4Q, hr2]
  · simp only [S]; rcases hc with hle | hge
    · have hle' : r ≤ Q * (17 / 10) := hle
      split_ifs with hr2
      · nlinarith only [hQ_pos, hlo, hle']
      · exfalso; linarith
    · have hge' : Q * (21 / 10) ≤ r := hge
      split_ifs with hr2
      · exfalso; linarith
      · nlinarith only [hQ_pos, hge']
  · have h1' : Q * (11 / 10) ≤ r := h1; have h2' : r ≤ Q * (16 / 5) := h2
    simp only [S]; split_ifs with hr2
    · nlinarith only [hQ_pos, h1', hr2]
    · nlinarith only [hQ_pos, hlo, h2']

private lemma exists_pow4_block {r : ℝ} (hr : 16 ≤ r) :
    ∃ j : ℕ, 2 ≤ j ∧ (4 : ℝ) ^ j ≤ r ∧ r < (4 : ℝ) ^ (j + 1) := by
  set j := Nat.log 4 (Nat.floor r)
  have hfl : 16 ≤ Nat.floor r := Nat.le_floor (by exact_mod_cast hr)
  refine ⟨j, (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr (by omega), ?_, ?_⟩
  · exact (by exact_mod_cast Nat.pow_log_le_self 4 (by omega) :
      (4 : ℝ) ^ j ≤ (Nat.floor r : ℝ)).trans (Nat.floor_le (by linarith))
  · have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 4) (Nat.floor r)
    have hcast : (Nat.floor r : ℝ) + 1 ≤ (4 : ℝ) ^ (j + 1) := by exact_mod_cast Nat.succ_le_of_lt h
    linarith [Nat.lt_floor_add_one r]

private lemma lacP2_general_bounds {r' : ℝ} (hr' : 16 ≤ r') :
    ballRatio2 lacP2.union r' ≤ 3 / 5 + 6 / r' ∧ 3 / 20 - 6 / r' ≤ ballRatio2 lacP2.union r' := by
  obtain ⟨j, hj, hlo, hhi⟩ := exists_pow4_block hr'
  exact ⟨(lacP2_block_bounds hj hlo hhi).1, (lacP2_block_bounds hj hlo hhi).2.1⟩

private lemma sqrt_one_sub_sq_bounds {u a b c d : ℝ} (ha : 0 ≤ a) (hu : u ∈ Set.Icc a b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hlo : c ^ 2 ≤ 1 - b ^ 2) (hhi : 1 - a ^ 2 ≤ d ^ 2) :
    c ≤ Real.sqrt (1 - u ^ 2) ∧ Real.sqrt (1 - u ^ 2) ≤ d :=
  ⟨by rw [← Real.sqrt_sq hc]; exact Real.sqrt_le_sqrt (by nlinarith only [ha, hu.1, hu.2, hlo]),
   by rw [← Real.sqrt_sq hd]; exact Real.sqrt_le_sqrt (by nlinarith only [ha, hu.1, hu.2, hhi])⟩

private lemma exists_pow4_block_large {r : ℝ} (hr : 4000000 ≤ r) :
    ∃ k : ℕ, 3 ≤ k ∧ (4 : ℝ) ^ k ≤ r ∧ r < (4 : ℝ) ^ (k + 1) := by
  obtain ⟨k, _, hlo, hhi⟩ := exists_pow4_block (by linarith : 16 ≤ r)
  refine ⟨k, ?_, hlo, hhi⟩
  by_contra hlt; push Not at hlt
  have hpow : (4 : ℝ) ^ (k + 1) ≤ 64 := by
    exact_mod_cast Nat.pow_le_pow_right (show 1 ≤ 4 by norm_num) (show k + 1 ≤ 3 by omega)
  linarith

private lemma lacP2_drop_subinterval {r : ℝ} (hr : 4000000 ≤ r) :
    ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ 4 / 5 ∧ (1 / 20 : ℝ) ≤ b - a ∧
      ∀ u ∈ Set.Icc a b,
        ballRatio2 lacP2.union (r * Real.sqrt (1 - u ^ 2)) ≤ 11 / 20 + 3 / 25000 := by
  obtain ⟨k, hk3, h4k_le, hr_lt⟩ := exists_pow4_block_large hr
  have h4km1_pos : (0 : ℝ) < (4 : ℝ) ^ (k - 1) := by positivity
  have h4k_pos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
  have h4k_eq : (4 : ℝ) ^ k = 4 * (4 : ℝ) ^ (k - 1) := by
    have hk1 : (k - 1) + 1 = k := by omega
    conv_lhs => rw [← hk1, pow_succ']
  have hstep : ∀ {r' : ℝ}, 50000 ≤ r' → (4 : ℝ) ^ (k - 1) * (17 / 5) ≤ r' →
      r' ≤ (4 : ℝ) ^ k * (17 / 10) → ballRatio2 lacP2.union r' ≤ 11 / 20 + 3 / 25000 := by
    intro r' hr' h1 h2
    have h6 : 6 / r' ≤ 3 / 25000 := by rw [div_le_iff₀ (by linarith)]; linarith
    by_cases hrk : (4 : ℝ) ^ k ≤ r'
    · have hlt : r' < (4 : ℝ) ^ (k + 1) := by rw [pow_succ']; linarith
      linarith [(lacP2_block_bounds (by omega) hrk hlt).2.2.1 (Or.inl h2)]
    · push Not at hrk
      have hlt : r' < (4 : ℝ) ^ ((k - 1) + 1) := by rwa [Nat.sub_add_cancel (by omega)]
      linarith [(lacP2_block_bounds (by omega) (by linarith) hlt).2.2.1 (Or.inr (by linarith))]
  by_cases hsA : r ≤ (4 : ℝ) ^ k * (3 / 2)
  · refine ⟨0, 1 / 2, le_rfl, by norm_num, by norm_num, by norm_num, fun u hu => ?_⟩
    obtain ⟨hlo, hhi⟩ := sqrt_one_sub_sq_bounds le_rfl hu (by norm_num : (0 : ℝ) ≤ 17 / 20)
      zero_le_one (by norm_num) (by norm_num)
    exact hstep (by nlinarith only [hr, hlo]) (by nlinarith only [h4k_le, h4k_eq, h4km1_pos, hlo])
      (by nlinarith only [hsA, hr, h4k_pos, hhi])
  · push Not at hsA; by_cases hsB : r ≤ (4 : ℝ) ^ k * (11 / 5)
    · refine ⟨3 / 4, 4 / 5, by norm_num, by norm_num, le_rfl, by norm_num, fun u hu => ?_⟩
      obtain ⟨hlo, hhi⟩ := sqrt_one_sub_sq_bounds (by norm_num) hu (by norm_num : (0 : ℝ) ≤ 3 / 5)
        (by norm_num : (0 : ℝ) ≤ 7 / 10) (by norm_num) (by norm_num)
      exact hstep (by nlinarith only [hr, hlo]) (by nlinarith only [hsA, h4k_eq, h4km1_pos, hlo])
        (by nlinarith only [hsB, hr, h4k_pos, hhi])
    · push Not at hsB
      refine ⟨0, 1 / 4, le_rfl, by norm_num, by norm_num, by norm_num, fun u hu => ?_⟩
      obtain ⟨hlo, hhi⟩ := sqrt_one_sub_sq_bounds le_rfl hu (by norm_num : (0 : ℝ) ≤ 24 / 25)
        zero_le_one (by norm_num) (by norm_num)
      have hr' : 50000 ≤ r * Real.sqrt (1 - u ^ 2) := by nlinarith only [hr, hlo]
      have h6 : 6 / (r * Real.sqrt (1 - u ^ 2)) ≤ 3 / 25000 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      have hge21 : (4 : ℝ) ^ k * (21 / 10) ≤ r * Real.sqrt (1 - u ^ 2) := by
        nlinarith only [hsB, h4k_pos, hlo]
      have hlt : r * Real.sqrt (1 - u ^ 2) < (4 : ℝ) ^ (k + 1) := by
        nlinarith only [hr_lt, hr, hhi]
      linarith [(lacP2_block_bounds (by omega) (by linarith) hlt).2.2.1 (Or.inr hge21)]

private lemma lacP2_boost_subinterval {r : ℝ} (hr : 4000000 ≤ r) :
    ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ 4 / 5 ∧ (1 / 20 : ℝ) ≤ b - a ∧
      ∀ u ∈ Set.Icc a b,
        23 / 100 - 3 / 25000 ≤ ballRatio2 lacP2.union (r * Real.sqrt (1 - u ^ 2)) := by
  obtain ⟨k, hk3, h4k_le, hr_lt⟩ := exists_pow4_block_large hr
  have h4km1_pos : (0 : ℝ) < (4 : ℝ) ^ (k - 1) := by positivity
  have h4k_pos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
  have h4k_eq : (4 : ℝ) ^ k = 4 * (4 : ℝ) ^ (k - 1) := by
    have hk1 : (k - 1) + 1 = k := by omega
    conv_lhs => rw [← hk1, pow_succ']
  have hstep : ∀ {j : ℕ} {r' : ℝ}, 2 ≤ j → 50000 ≤ r' → (4 : ℝ) ^ j * (11 / 10) ≤ r' →
      r' ≤ (4 : ℝ) ^ j * (16 / 5) → 23 / 100 - 3 / 25000 ≤ ballRatio2 lacP2.union r' := by
    intro j r' hj hr' h1 h2
    have h4j : (0 : ℝ) < (4 : ℝ) ^ j := by positivity
    have hlt : r' < (4 : ℝ) ^ (j + 1) := by rw [pow_succ']; linarith
    have h6 : 6 / r' ≤ 3 / 25000 := by rw [div_le_iff₀ (by linarith)]; linarith
    linarith [(lacP2_block_bounds hj (by linarith) hlt).2.2.2 ⟨h1, h2⟩]
  by_cases hsA : r ≤ (4 : ℝ) ^ k * (6 / 5)
  · refine ⟨3 / 4, 4 / 5, by norm_num, by norm_num, le_rfl, by norm_num, fun u hu => ?_⟩
    obtain ⟨hlo, hhi⟩ := sqrt_one_sub_sq_bounds (by norm_num) hu (by norm_num : (0 : ℝ) ≤ 3 / 5)
      (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num) (by norm_num)
    exact hstep (j := k - 1) (by omega) (by nlinarith only [hr, hlo])
      (by nlinarith only [h4k_le, h4k_eq, h4km1_pos, hlo])
      (by nlinarith only [hsA, hr, h4k_eq, h4km1_pos, hhi])
  · push Not at hsA; by_cases hsB : r ≤ (4 : ℝ) ^ k * (16 / 5)
    · refine ⟨0, 1 / 5, le_rfl, by norm_num, by norm_num, by norm_num, fun u hu => ?_⟩
      obtain ⟨hlo, hhi⟩ := sqrt_one_sub_sq_bounds le_rfl hu (by norm_num : (0 : ℝ) ≤ 24 / 25)
        zero_le_one (by norm_num) (by norm_num)
      exact hstep (j := k) (by omega) (by nlinarith only [hr, hlo])
        (by nlinarith only [hsA, h4k_pos, hlo]) (by nlinarith only [hsB, hr, h4k_pos, hhi])
    · push Not at hsB
      refine ⟨3 / 5, 7 / 10, by norm_num, by norm_num, by norm_num, by norm_num, fun u hu => ?_⟩
      obtain ⟨hlo, hhi⟩ := sqrt_one_sub_sq_bounds (by norm_num) hu (by norm_num : (0 : ℝ) ≤ 7 / 10)
        (by norm_num : (0 : ℝ) ≤ 4 / 5) (by norm_num) (by norm_num)
      rw [pow_succ'] at hr_lt
      exact hstep (j := k) (by omega) (by nlinarith only [hr, hlo])
        (by nlinarith only [hsB, h4k_pos, hlo]) (by nlinarith only [hr_lt, hr, h4k_pos, hhi])

private lemma lacP2_tail_arg_ge {r u : ℝ} (hr : 4000000 ≤ r)
    (hu : u ∈ Set.Icc (0 : ℝ) (1 - 1 / 5000)) : 50000 ≤ r * Real.sqrt (1 - u ^ 2) :=
  by nlinarith only [hr, (sqrt_one_sub_sq_bounds le_rfl hu (by norm_num : (0 : ℝ) ≤ 1 / 80)
    zero_le_one (by norm_num) (by norm_num)).1]

/-- Refutation of literal Lemma 2.3 (`paper.tex:331-336`): there exists a vertical cylinder packing
`P` (whose axes are trivially perpendicular to `OA_i`) whose 3D upper density is strictly smaller
than the 2D upper density of its dual circle packing `P̃`, and whose 3D lower density is strictly
larger than the 2D lower density of `P̃`. -/
theorem dual_circle_packing_density_refuted :
    ∃ (P : CylinderPacking) (A : ℕ → R2) (hA : ∀ i, AxisPerpOA (P.cyl i).axis (A i)),
      upperDensity3 P < upperDensity2 (dualCirclePacking P A (fun i => (hA i).intersects)) ∧
      lowerDensity2 (dualCirclePacking P A (fun i => (hA i).intersects)) < lowerDensity3 P := by
  refine ⟨lacP, shellCenter lacRadius lacRadius_pos, lacP_axisPerpOA, ?_, ?_⟩
  · change upperDensity3 lacP < upperDensity2 lacP2
    have hU2 : (3 / 5 : ℝ) ≤ upperDensity2 lacP2 := by
      apply le_of_forall_pos_le_add; intro ε hε
      have hfreq : ∃ᶠ r : ℝ in Filter.atTop, 3 / 5 - ε ≤ ballRatio2 lacP2.union r := by
        rw [Filter.frequently_atTop]; intro M
        obtain ⟨k, hk⟩ := exists_nat_gt (max (max M 16) (6 / ε))
        have h4k_ge : (k : ℝ) ≤ (4 : ℝ) ^ k := by
          exact_mod_cast le_trans Nat.lt_two_pow_self.le (Nat.pow_le_pow_left (by norm_num) k)
        set r : ℝ := 2 * (4 : ℝ) ^ k with hr_def
        have h4k_gt16 : (16 : ℝ) < (4 : ℝ) ^ k :=
          lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) (lt_of_lt_of_le hk h4k_ge)
        have h4k_pos : (0 : ℝ) < (4 : ℝ) ^ k := by linarith
        have hr_ge_M : M ≤ r := by
          have := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk.le; linarith
        have hr_ge_eps : 6 / ε ≤ r := by have := le_trans (le_max_right _ _) hk.le; linarith
        have hM₁ : ∀ m < (4 ^ (k + 1) - 1) / 3, (lacRadius m : ℝ) + 1 / 2 ≤ r := fun m hm => by
          have hm0 := lacBlockStart_mul_three k; have hm1 := lacBlockStart_mul_three (k + 1)
          have hp0 := Nat.one_le_pow k 4 (by norm_num)
          have hpow : 4 ^ (k + 1) = 4 * 4 ^ k := by rw [pow_succ']
          have hrad := lacRadius_at_block_lt k (4 ^ k) le_rfl m (by omega)
          have hcast : (lacRadius m : ℝ) + 1 ≤ 2 * (4 : ℝ) ^ k := by
            exact_mod_cast (show lacRadius m + 1 ≤ 2 * 4 ^ k by omega)
          linarith
        have hM₂ : ∀ m, (4 ^ (k + 1) - 1) / 3 ≤ m → r + 1 / 2 ≤ (lacRadius m : ℝ) := fun m hm => by
          have hm1 := lacBlockStart_mul_three (k + 1)
          have hp1 := Nat.one_le_pow (k + 1) 4 (by norm_num)
          have hlog : k + 1 ≤ Nat.log 4 (3 * m + 1) :=
            (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr (by omega)
          have hrad : (4 : ℝ) ^ (k + 1) ≤ (lacRadius m : ℝ) := by
            exact_mod_cast (show 4 ^ (k + 1) ≤ lacRadius m by
              simp only [lacRadius]
              have := Nat.pow_le_pow_right (show 1 ≤ 4 by norm_num) hlog; omega)
          rw [pow_succ'] at hrad; linarith [hr_def]
        have hlo := (lacP2_ballRatio2_bounds (by linarith [hr_def])
          ((4 ^ (k + 1) - 1) / 3) ((4 ^ (k + 1) - 1) / 3) hM₁ hM₂).1
        rw [lacSum_block_end (k + 1)] at hlo
        have hpow2 : (4 : ℝ) ^ (2 * (k + 1)) = 16 * ((4 : ℝ) ^ k) ^ 2 := by
          rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add, show (4 : ℝ) ^ (2 * k) =
            ((4 : ℝ) ^ k) ^ 2 by rw [mul_comm, pow_mul]]; norm_num; ring
        have hpow1 : (4 : ℝ) ^ (k + 1) = 4 * (4 : ℝ) ^ k := by rw [pow_succ']
        have h6r : 6 / r ≤ ε := by
          rw [div_le_iff₀ (by linarith [hr_def])]; linarith [(div_le_iff₀ hε).mp hr_ge_eps]
        have hbound : 3 / 5 - 6 / r ≤ ((3 / 5 : ℝ) * (4 : ℝ) ^ (2 * (k + 1)) - 3 / 5 -
            (4 : ℝ) ^ (k + 1) + 1) / (4 * r ^ 2) := by
          rw [hpow2, hpow1, show 3 / 5 - 6 / r = ((3 / 5 : ℝ) * (4 * r ^ 2) - 24 * r) /
            (4 * r ^ 2) by field_simp [show r ≠ 0 by linarith [hr_def]]; ring]
          exact div_le_div_of_nonneg_right
            (by rw [hr_def]; nlinarith only [h4k_pos]) (by positivity)
        exact ⟨r, hr_ge_M, by linarith⟩
      have hle : 3 / 5 - ε ≤ upperDensity2 lacP2 := by
        rw [upperDensity2_def]
        exact Filter.le_limsup_of_frequently_le hfreq (isBoundedUnder_le_ballRatio2 lacP2)
      linarith
    have hU3 : upperDensity3 lacP ≤ 1199 / 2000 := by
      rw [upperDensity3_def]
      apply Filter.limsup_le_of_le (isCoboundedUnder_le_of_le Filter.atTop
        (fun r => ballRatio3_nonneg lacP.union r))
      rw [Filter.eventually_atTop]; refine ⟨4000000, fun r hr => ?_⟩
      rw [ballRatio3_eq_integral_dual lacP _ lacP_axisPerpOA (by linarith)]
      change (3 / 2 : ℝ) * ∫ u in (0 : ℝ)..1,
        (1 - u ^ 2) * ballRatio2 lacP2.union (r * Real.sqrt (1 - u ^ 2)) ≤ 1199 / 2000
      obtain ⟨a, b, ha0, hab, hb45, hba, hdrop⟩ := lacP2_drop_subinterval hr
      have hbound := integral_drop_on_subinterval ha0 hab (by linarith)
        (by norm_num : (0 : ℝ) < 1 / 5000) (by norm_num : (1 / 5000 : ℝ) < 1)
        (by norm_num : (0 : ℝ) ≤ 3 / 5 + 3 / 25000) (by norm_num : (0 : ℝ) ≤ 1 / 20)
        (ballRatio2_integrand_intervalIntegrable lacP2.union r 0 1 (by norm_num) le_rfl zero_le_one)
        (fun u hu => (mul_le_mul_of_nonneg_left (ballRatio2_le_one lacP2.union _)
          (by nlinarith only [hu.1, hu.2])).trans (by linarith))
        (fun u hu => by
          have hr' := lacP2_tail_arg_ge hr hu
          have hle := (lacP2_general_bounds (by linarith : 16 ≤ r * Real.sqrt (1 - u ^ 2))).1
          have h6 : 6 / (r * Real.sqrt (1 - u ^ 2)) ≤ 3 / 25000 := by
            rw [div_le_iff₀ (by linarith)]; linarith
          exact mul_le_mul_of_nonneg_left (by linarith) (by nlinarith only [hu.1, hu.2]))
        (fun u hu => mul_le_mul_of_nonneg_left (by linarith [hdrop u hu])
          (by nlinarith only [ha0, hu.1, hu.2, hb45]))
      have h1b : (9 / 25 : ℝ) ≤ 1 - b ^ 2 := by nlinarith only [ha0, hab, hb45]
      have hwt : (1 / 20 : ℝ) * (9 / 25) ≤ (b - a) * (1 - b ^ 2) := by nlinarith only [hba, h1b]
      linarith
    linarith [show (1199 / 2000 : ℝ) < 3 / 5 by norm_num]
  · change lowerDensity2 lacP2 < lowerDensity3 lacP
    have hL2 : lowerDensity2 lacP2 ≤ 3 / 20 := by
      apply le_of_forall_pos_le_add; intro ε hε
      have hfreq : ∃ᶠ r : ℝ in Filter.atTop, ballRatio2 lacP2.union r ≤ 3 / 20 + ε := by
        rw [Filter.frequently_atTop]; intro M
        obtain ⟨k, hk⟩ := exists_nat_gt (max (max (M + 1) 16) (6 / ε + 1))
        have h4k_ge : (k : ℝ) ≤ (4 : ℝ) ^ k := by
          exact_mod_cast le_trans Nat.lt_two_pow_self.le (Nat.pow_le_pow_left (by norm_num) k)
        set r : ℝ := (4 : ℝ) ^ k - 1 / 2 with hr_def
        have h4k_gt16 : (16 : ℝ) < (4 : ℝ) ^ k :=
          lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) (lt_of_lt_of_le hk h4k_ge)
        have hr_ge_M : M ≤ r := by
          have := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk.le; linarith [hr_def]
        have hr_ge_eps : 6 / ε ≤ r := by
          have := le_trans (le_max_right _ _) hk.le; linarith [hr_def]
        have hM₁ : ∀ m < (4 ^ k - 1) / 3, (lacRadius m : ℝ) + 1 / 2 ≤ r := fun m hm => by
          have hcast : (lacRadius m : ℝ) + 1 ≤ (4 : ℝ) ^ k := by
            exact_mod_cast lacRadius_at_block_lt k 0 (Nat.zero_le _) m (by simpa using hm)
          linarith [hr_def]
        have hM₂ : ∀ m, (4 ^ k - 1) / 3 ≤ m → r + 1 / 2 ≤ (lacRadius m : ℝ) := fun m hm => by
          have hcast : (4 : ℝ) ^ k ≤ (lacRadius m : ℝ) := by
            exact_mod_cast lacRadius_at_block_ge k 0 (Nat.zero_le _) m (by simpa using hm)
          linarith [hr_def]
        have hhi := (lacP2_ballRatio2_bounds (by linarith [hr_def])
          ((4 ^ k - 1) / 3) ((4 ^ k - 1) / 3) hM₁ hM₂).2
        rw [lacSum_block_end k] at hhi
        have hpow2 : (4 : ℝ) ^ (2 * k) = ((4 : ℝ) ^ k) ^ 2 := by rw [mul_comm, pow_mul]
        have h6r : 6 / r ≤ ε := by
          rw [div_le_iff₀ (by linarith [hr_def])]; linarith [(div_le_iff₀ hε).mp hr_ge_eps]
        have hbound : ((3 / 5 : ℝ) * (4 : ℝ) ^ (2 * k) - 3 / 5 - (4 : ℝ) ^ k + 1) / (4 * r ^ 2) ≤
            3 / 20 + 6 / r := by
          rw [hpow2, show 3 / 20 + 6 / r = ((3 / 5 : ℝ) * r ^ 2 + 24 * r) / (4 * r ^ 2) by
            field_simp [show r ≠ 0 by linarith [hr_def]]; ring]
          exact div_le_div_of_nonneg_right
            (by rw [hr_def]; nlinarith only [h4k_gt16]) (by positivity)
        exact ⟨r, hr_ge_M, by linarith⟩
      rw [lowerDensity2_def]
      exact Filter.liminf_le_of_frequently_le hfreq (isBoundedUnder_ge_ballRatio2 lacP2)
    have hL3 : (301 / 2000 : ℝ) ≤ lowerDensity3 lacP := by
      rw [lowerDensity3_def]
      apply Filter.le_liminf_of_le (isCoboundedUnder_ge_of_le Filter.atTop
        (fun r => ballRatio3_le_one lacP.union r))
      rw [Filter.eventually_atTop]; refine ⟨4000000, fun r hr => ?_⟩
      rw [ballRatio3_eq_integral_dual lacP _ lacP_axisPerpOA (by linarith)]
      change (301 / 2000 : ℝ) ≤ (3 / 2 : ℝ) * ∫ u in (0 : ℝ)..1,
        (1 - u ^ 2) * ballRatio2 lacP2.union (r * Real.sqrt (1 - u ^ 2))
      obtain ⟨a, b, ha0, hab, hb45, hba, hboost⟩ := lacP2_boost_subinterval hr
      have hbound := integral_boost_on_subinterval ha0 hab (by linarith)
        (by norm_num : (0 : ℝ) < 1 / 5000) (by norm_num : (1 / 5000 : ℝ) < 1)
        (by norm_num : (3 / 20 - 3 / 25000 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 2 / 25)
        (ballRatio2_integrand_intervalIntegrable lacP2.union r 0 1 (by norm_num) le_rfl zero_le_one)
        (fun u hu => mul_nonneg (by nlinarith only [hu.1, hu.2]) (ballRatio2_nonneg lacP2.union _))
        (fun u hu => by
          have hr' := lacP2_tail_arg_ge hr hu
          have hge := (lacP2_general_bounds (by linarith : 16 ≤ r * Real.sqrt (1 - u ^ 2))).2
          have h6 : 6 / (r * Real.sqrt (1 - u ^ 2)) ≤ 3 / 25000 := by
            rw [div_le_iff₀ (by linarith)]; linarith
          exact mul_le_mul_of_nonneg_left (by linarith) (by nlinarith only [hu.1, hu.2]))
        (fun u hu => mul_le_mul_of_nonneg_left (by linarith [hboost u hu])
          (by nlinarith only [ha0, hu.1, hu.2, hb45]))
      have h1b : (9 / 25 : ℝ) ≤ 1 - b ^ 2 := by nlinarith only [ha0, hab, hb45]
      have hwt : (1 / 20 : ℝ) * (9 / 25) ≤ (b - a) * (1 - b ^ 2) := by nlinarith only [hba, h1b]
      linarith
    linarith [show (3 / 20 : ℝ) < 301 / 2000 by norm_num]

end Papers.arxiv_2310_06943

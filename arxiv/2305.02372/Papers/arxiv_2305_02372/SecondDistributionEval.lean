module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Gomez, Haily Martinez, Mrinal K.
   Roychowdhury, Alexis Salazar, Daniel J. Vallez, "Quantization for a set of discrete
   distributions on the set of natural numbers", arXiv:2305.02372,
   https://arxiv.org/abs/2305.02372. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_02372.SecondDistribution

/-!
# Conditional Mean and Squared-Error Evaluations for `distTwoPMF` (`arXiv:2305.02372`)

Computes exact interval means `natIntervalAv distTwoPMF a b`, interval squared errors
`natIntervalEr distTwoPMF a b`, tail means `natTailAv distTwoPMF a`, and tail squared errors
`natTailEr distTwoPMF a` used in Section 4.2 of `arXiv:2305.02372`.

## Source correspondence

- `main.tex`, Subsection 4.2 (lines 572–665).
-/

public section

namespace Papers.arxiv_2305_02372

open MeasureTheory ProbabilityTheory Filter Topology

private lemma eval_distTwo_four : distTwoPMF 4 = 1 / 16 := by
  rw [distTwoPMF_ge_four le_rfl]; norm_num

private lemma eval_distTwo_five : distTwoPMF 5 = 1 / 32 := by
  rw [distTwoPMF_ge_four (by omega)]; norm_num

private lemma eval_distTwo_six : distTwoPMF 6 = 1 / 64 := by
  rw [distTwoPMF_ge_four (by omega)]; norm_num

private lemma eval_sum_Icc_two (f : ℕ → ℝ) (a : ℕ) :
    ∑ j ∈ Finset.Icc a (a + 1), f j = f a + f (a + 1) := by
  rw [Finset.sum_Icc_succ_top (Nat.le_succ a), Finset.Icc_self, Finset.sum_singleton]

private lemma eval_sum_Icc_three (f : ℕ → ℝ) (a : ℕ) :
    ∑ j ∈ Finset.Icc a (a + 2), f j = f a + f (a + 1) + f (a + 2) := by
  rw [Finset.sum_Icc_succ_top (by omega), eval_sum_Icc_two]

private lemma eval_sum_Icc_four (f : ℕ → ℝ) (a : ℕ) :
    ∑ j ∈ Finset.Icc a (a + 3), f j = f a + f (a + 1) + f (a + 2) + f (a + 3) := by
  rw [Finset.sum_Icc_succ_top (by omega), eval_sum_Icc_three]

private lemma eval_sum_Icc_five (f : ℕ → ℝ) (a : ℕ) :
    ∑ j ∈ Finset.Icc a (a + 4), f j = f a + f (a + 1) + f (a + 2) + f (a + 3) + f (a + 4) := by
  rw [Finset.sum_Icc_succ_top (by omega), eval_sum_Icc_four]

theorem distTwo_av_1_2 : natIntervalAv distTwoPMF 1 2 = 5 / 3 := by
  rw [natIntervalAv_def, eval_sum_Icc_two, eval_sum_Icc_two]
  norm_num [distTwoPMF_one, distTwoPMF_two]

theorem distTwo_er_1_2_val : natIntervalEr distTwoPMF 1 2 = 1 / 12 := by
  rw [natIntervalEr_def, eval_sum_Icc_two, distTwo_av_1_2]
  norm_num [distTwoPMF_one, distTwoPMF_two]

theorem distTwo_av_1_3 : natIntervalAv distTwoPMF 1 3 = 17 / 7 := by
  rw [natIntervalAv_def, eval_sum_Icc_three, eval_sum_Icc_three]
  norm_num [distTwoPMF_one, distTwoPMF_two, distTwoPMF_three]

theorem distTwo_er_1_3_val : natIntervalEr distTwoPMF 1 3 = 13 / 28 := by
  rw [natIntervalEr_def, eval_sum_Icc_three, distTwo_av_1_3]
  norm_num [distTwoPMF_one, distTwoPMF_two, distTwoPMF_three]

theorem distTwo_av_1_4 : natIntervalAv distTwoPMF 1 4 = 38 / 15 := by
  rw [natIntervalAv_def, eval_sum_Icc_four, eval_sum_Icc_four]
  norm_num [distTwoPMF_one, distTwoPMF_two, distTwoPMF_three, eval_distTwo_four]

theorem distTwo_er_1_4_val : natIntervalEr distTwoPMF 1 4 = 73 / 120 := by
  rw [natIntervalEr_def, eval_sum_Icc_four, distTwo_av_1_4]
  norm_num [distTwoPMF_one, distTwoPMF_two, distTwoPMF_three, eval_distTwo_four]

theorem distTwo_av_1_5 : natIntervalAv distTwoPMF 1 5 = 81 / 31 := by
  rw [natIntervalAv_def, eval_sum_Icc_five, eval_sum_Icc_five]
  norm_num [distTwoPMF_one, distTwoPMF_two, distTwoPMF_three, eval_distTwo_four, eval_distTwo_five]

theorem distTwo_er_1_5_val : natIntervalEr distTwoPMF 1 5 = 393 / 496 := by
  rw [natIntervalEr_def, eval_sum_Icc_five, distTwo_av_1_5]
  norm_num [distTwoPMF_one, distTwoPMF_two, distTwoPMF_three, eval_distTwo_four, eval_distTwo_five]

theorem distTwo_av_2_3 : natIntervalAv distTwoPMF 2 3 = 8 / 3 := by
  rw [natIntervalAv_def, eval_sum_Icc_two, eval_sum_Icc_two]
  norm_num [distTwoPMF_two, distTwoPMF_three]

theorem distTwo_er_2_3_val : natIntervalEr distTwoPMF 2 3 = 1 / 6 := by
  rw [natIntervalEr_def, eval_sum_Icc_two, distTwo_av_2_3]
  norm_num [distTwoPMF_two, distTwoPMF_three]

theorem distTwo_av_2_4 : natIntervalAv distTwoPMF 2 4 = 36 / 13 := by
  rw [natIntervalAv_def, eval_sum_Icc_three, eval_sum_Icc_three]
  norm_num [distTwoPMF_two, distTwoPMF_three, eval_distTwo_four]

theorem distTwo_er_2_4_val : natIntervalEr distTwoPMF 2 4 = 7 / 26 := by
  rw [natIntervalEr_def, eval_sum_Icc_three, distTwo_av_2_4]
  norm_num [distTwoPMF_two, distTwoPMF_three, eval_distTwo_four]

theorem distTwo_av_3_4 : natIntervalAv distTwoPMF 3 4 = 28 / 9 := by
  rw [natIntervalAv_def, eval_sum_Icc_two, eval_sum_Icc_two]
  norm_num [distTwoPMF_three, eval_distTwo_four]

theorem distTwo_er_3_4_val : natIntervalEr distTwoPMF 3 4 = 1 / 18 := by
  rw [natIntervalEr_def, eval_sum_Icc_two, distTwo_av_3_4]
  norm_num [distTwoPMF_three, eval_distTwo_four]

theorem distTwo_av_3_5 : natIntervalAv distTwoPMF 3 5 = 61 / 19 := by
  rw [natIntervalAv_def, eval_sum_Icc_three, eval_sum_Icc_three]
  norm_num [distTwoPMF_three, eval_distTwo_four, eval_distTwo_five]

theorem distTwo_er_3_5_val : natIntervalEr distTwoPMF 3 5 = 49 / 304 := by
  rw [natIntervalEr_def, eval_sum_Icc_three, distTwo_av_3_5]
  norm_num [distTwoPMF_three, eval_distTwo_four, eval_distTwo_five]

theorem distTwo_av_3_6 : natIntervalAv distTwoPMF 3 6 = 128 / 39 := by
  rw [natIntervalAv_def, eval_sum_Icc_four, eval_sum_Icc_four]
  norm_num [distTwoPMF_three, eval_distTwo_four, eval_distTwo_five, eval_distTwo_six]

theorem distTwo_er_3_6_val : natIntervalEr distTwoPMF 3 6 = 349 / 1248 := by
  rw [natIntervalEr_def, eval_sum_Icc_four, distTwo_av_3_6]
  norm_num [distTwoPMF_three, eval_distTwo_four, eval_distTwo_five, eval_distTwo_six]

theorem distTwo_av_4_5 : natIntervalAv distTwoPMF 4 5 = 13 / 3 := by
  rw [show (5 : ℕ) = 4 + 1 by rfl,
    natIntervalAv_pair_dyadic (fun _ hj ↦ distTwoPMF_ge_four hj) le_rfl]
  norm_num

theorem distTwo_er_4_5_val : natIntervalEr distTwoPMF 4 5 = 1 / 48 := by
  rw [show (5 : ℕ) = 4 + 1 by rfl,
    natIntervalEr_pair_dyadic (fun _ hj ↦ distTwoPMF_ge_four hj) le_rfl]
  norm_num

theorem distTwo_er_4_6_val : natIntervalEr distTwoPMF 4 6 = 13 / 224 := by
  rw [show (6 : ℕ) = 4 + 2 by rfl,
    natIntervalEr_triple_dyadic (fun _ hj ↦ distTwoPMF_ge_four hj) le_rfl]
  norm_num

theorem distTwo_er_4_7_val : natIntervalEr distTwoPMF 4 7 = 97 / 960 := by
  rw [show (7 : ℕ) = 4 + 3 by rfl,
    natIntervalEr_quad_dyadic (fun _ hj ↦ distTwoPMF_ge_four hj) le_rfl]
  norm_num

theorem distTwo_er_5_6_val : natIntervalEr distTwoPMF 5 6 = 1 / 96 := by
  rw [show (6 : ℕ) = 5 + 1 by rfl,
    natIntervalEr_pair_dyadic (fun _ hj ↦ distTwoPMF_ge_four hj) (by omega)]
  norm_num

theorem distTwo_er_5_7_val : natIntervalEr distTwoPMF 5 7 = 13 / 448 := by
  rw [show (7 : ℕ) = 5 + 2 by rfl,
    natIntervalEr_triple_dyadic (fun _ hj ↦ distTwoPMF_ge_four hj) (by omega)]
  norm_num

theorem distTwo_tail_av_ge_four_val {a : ℕ} (ha : 4 ≤ a) :
    natTailAv distTwoPMF a = (a : ℝ) + 1 :=
  natTailAv_dyadic (fun _ hj ↦ distTwoPMF_ge_four hj) ha

theorem distTwo_tail_er_ge_four_val {a : ℕ} (ha : 4 ≤ a) :
    natTailEr distTwoPMF a = 4 * (2 : ℝ)⁻¹ ^ a :=
  natTailEr_dyadic (fun _ hj ↦ distTwoPMF_ge_four hj) ha

private lemma eval_tsum_Ici_succ_step {g : ℕ → ℝ} (hg : Summable g) (a : ℕ) :
    ∑' j : {j : ℕ // a ≤ j}, g j.1 = g a + ∑' j : {j : ℕ // a + 1 ≤ j}, g j.1 := by
  have h1 := hg.tsum_subtype_add_tsum_subtype_compl {j : ℕ | a ≤ j}
  have h2 := hg.tsum_subtype_add_tsum_subtype_compl {j : ℕ | a + 1 ≤ j}
  have hc1 : ∑' j : {j : ℕ // j ∈ ({j : ℕ | a ≤ j}ᶜ : Set ℕ)}, g j.1 =
      ∑ j ∈ Finset.range a, g j :=
    (Equiv.tsum_eq (Equiv.subtypeEquivRight fun _ ↦ by simp)
      (fun j : {j : ℕ // j ∈ (Finset.range a : Set ℕ)} ↦ g j.1)).trans
      (Finset.tsum_subtype' (Finset.range a) g)
  have hc2 : ∑' j : {j : ℕ // j ∈ ({j : ℕ | a + 1 ≤ j}ᶜ : Set ℕ)}, g j.1 =
      ∑ j ∈ Finset.range (a + 1), g j :=
    (Equiv.tsum_eq (Equiv.subtypeEquivRight fun _ ↦ by simp)
      (fun j : {j : ℕ // j ∈ (Finset.range (a + 1) : Set ℕ)} ↦ g j.1)).trans
      (Finset.tsum_subtype' (Finset.range (a + 1)) g)
  rw [hc1] at h1
  rw [hc2, Finset.sum_range_succ] at h2
  change (∑' j : {j : ℕ // a ≤ j}, g j.1) + ∑ j ∈ Finset.range a, g j = ∑' x : ℕ, g x at h1
  change (∑' j : {j : ℕ // a + 1 ≤ j}, g j.1) + (∑ j ∈ Finset.range a, g j + g a) =
    ∑' x : ℕ, g x at h2
  linarith

private lemma eval_tail_step_rec {p : ℕ → ℝ} (hp : IsPosNatPMF p)
    (hsq : Summable fun j : ℕ ↦ p j * (j : ℝ) ^ 2) (a : ℕ) :
    let S : ℝ := ∑' j : {j : ℕ // a + 1 ≤ j}, p j.1
    (∑' j : {j : ℕ // a ≤ j}, p j.1) = p a + S ∧
      natTailAv p a = (p a * (a : ℝ) + S * natTailAv p (a + 1)) / (p a + S) ∧
      natTailEr p a = p a * ((a : ℝ) - natTailAv p a) ^ 2 +
        natTailEr p (a + 1) + S * (natTailAv p (a + 1) - natTailAv p a) ^ 2 := by
  intro S
  have hlin := hp.summable_mul_natCast_of_sq hsq
  have hS_pos : 0 < S := hp.tsum_Ici_pos (a + 1)
  have hden : (∑' j : {j : ℕ // a ≤ j}, p j.1) = p a + S :=
    eval_tsum_Ici_succ_step hp.summable a
  have hnum_succ : (∑' j : {j : ℕ // a + 1 ≤ j}, p j.1 * (j.1 : ℝ)) =
      S * natTailAv p (a + 1) := by
    rw [natTailAv_def, mul_div_cancel₀ _ hS_pos.ne']
  have hnum : (∑' j : {j : ℕ // a ≤ j}, p j.1 * (j.1 : ℝ)) =
      p a * (a : ℝ) + S * natTailAv p (a + 1) := by
    rw [eval_tsum_Ici_succ_step hlin a, hnum_succ]
  have hav : natTailAv p a = (p a * (a : ℝ) + S * natTailAv p (a + 1)) / (p a + S) := by
    rw [natTailAv_def, hnum, hden]
  have hquad : Summable fun j : ℕ ↦ p j * ((j : ℝ) - natTailAv p a) ^ 2 := by
    refine ((hsq.mul_left 2).add (hp.summable.mul_left (2 * natTailAv p a ^ 2))).of_nonneg_of_le
      (fun j ↦ mul_nonneg (hp.nonneg j) (sq_nonneg _)) fun j ↦ ?_
    have hle : ((j : ℝ) - natTailAv p a) ^ 2 ≤ 2 * (j : ℝ) ^ 2 + 2 * natTailAv p a ^ 2 := by
      nlinarith [sq_nonneg ((j : ℝ) + natTailAv p a)]
    nlinarith [hp.nonneg j]
  have her : natTailEr p a = p a * ((a : ℝ) - natTailAv p a) ^ 2 +
      natTailEr p (a + 1) + S * (natTailAv p (a + 1) - natTailAv p a) ^ 2 := by
    rw [natTailEr_def, eval_tsum_Ici_succ_step hquad a,
      tsum_sq_eq_natTailEr_add hp hsq (a + 1) (natTailAv p a)]
    ring
  exact ⟨hden, hav, her⟩

private lemma eval_distTwo_tsum_Ici_four :
    (∑' j : {j : ℕ // 4 ≤ j}, distTwoPMF j.1) = 1 / 8 := by
  have hshift : (∑' j : {j : ℕ // 4 ≤ j}, distTwoPMF j.1) =
      ∑' m : ℕ, (2 : ℝ)⁻¹ ^ (4 + m) := by
    rw [tsum_congr fun j : {j : ℕ // 4 ≤ j} ↦ distTwoPMF_ge_four j.2]
    refine (Equiv.tsum_eq ⟨fun m ↦ ⟨4 + m, Nat.le_add_right 4 m⟩, fun j ↦ j.1 - 4,
      fun _ ↦ by simp, fun j ↦ Subtype.ext (Nat.add_sub_cancel' j.2)⟩
      (fun j : {j : ℕ // 4 ≤ j} ↦ (2 : ℝ)⁻¹ ^ j.1)).symm
  rw [hshift]
  simp_rw [pow_add]
  rw [tsum_mul_left, tsum_geometric_inv_two]
  norm_num

theorem distTwo_tail_three_val :
    (∑' j : {j : ℕ // 3 ≤ j}, distTwoPMF j.1) = 5 / 8 ∧
      natTailAv distTwoPMF 3 = 17 / 5 ∧
      natTailEr distTwoPMF 3 = 13 / 20 := by
  obtain ⟨hden, hav, her⟩ := eval_tail_step_rec isDyadicPrefixPermPMF_distTwoPMF.isPosNatPMF
    isDyadicPrefixPermPMF_distTwoPMF.summable_mul_sq 3
  rw [show (3 : ℕ) + 1 = 4 by rfl] at hden hav her
  rw [eval_distTwo_tsum_Ici_four, distTwoPMF_three] at hden hav her
  rw [distTwo_tail_av_ge_four_val le_rfl] at hav her
  rw [distTwo_tail_er_ge_four_val le_rfl] at her
  norm_num at hden hav
  rw [hav] at her
  norm_num at her
  exact ⟨hden, hav, her⟩

theorem distTwo_tail_two_val :
    natTailAv distTwoPMF 2 = 3 ∧ natTailEr distTwoPMF 2 = 1 := by
  obtain ⟨_, hav, her⟩ := eval_tail_step_rec isDyadicPrefixPermPMF_distTwoPMF.isPosNatPMF
    isDyadicPrefixPermPMF_distTwoPMF.summable_mul_sq 2
  obtain ⟨hden3, hav3, her3⟩ := distTwo_tail_three_val
  rw [show (2 : ℕ) + 1 = 3 by rfl] at hav her
  rw [hden3, hav3, distTwoPMF_two] at hav her
  rw [her3] at her
  norm_num at hav
  rw [hav] at her
  norm_num at her
  exact ⟨hav, her⟩

end Papers.arxiv_2305_02372

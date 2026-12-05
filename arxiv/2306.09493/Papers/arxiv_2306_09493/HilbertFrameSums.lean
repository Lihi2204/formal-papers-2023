module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Divya Jindal, Jyoti, and Lalit Kumar Vashisht, "Sums of Frames from the Weyl--Heisenberg Group
and Applications to Frame Algorithm", arXiv:2306.09493 (v1), https://arxiv.org/abs/2306.09493
(also published in Advances in Pure and Applied Mathematics, 2026, DOI:
10.21494/ISTE.OP.2026.1441). Original paper copyright (c) 2023 the authors, licensed under CC BY
4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2306_09493/README.md. -/

public import PaperLib.Analysis.InnerProductSpace.FrameAlgorithm
public import Papers.arxiv_2306_09493.WeylHeisenberg

/-!
# General Hilbert-Space Frame Sum and Perturbation Bounds

General inner-product-space proofs of the four Section 3 sum-of-frames theorems from
Divya Jindal, Jyoti, and Lalit Kumar Vashisht, *Sums of Frames from the Weyl--Heisenberg Group and
Applications to Frame Algorithm*, `arXiv:2306.09493v1`, together with finite-dimensional sharpness
and counterexample witnesses on `EuclideanSpace ℂ (Fin 2)`.

## Main declarations

- **Finite linear combinations (`WeylHeisenberg`)**: `isHilbertFrame_sum_smul`,
  `isHilbertFrame_sum_smul_of_le_two`, `isHilbertFrame_sum_smul_dominant`,
  `isHilbertFrame_sum_smul_of_cross_nonneg`.
- **Dual-frame sums (`WeylHeisenberg`)**: `isHilbertFrame_add_of_hasSum_dual`,
  `isHilbertFrame_add_of_hasSum_dual_or`, `isHilbertFrame_add_of_isDualFrame`.
- **Operator-weighted and scalar-perturbed sums (`WeylHeisenberg`)**:
  `isHilbertFrame_map_add_map`, `isHilbertFrame_smul_add_smul`.
- **Finite-dimensional witnesses and counterexamples (`WeylHeisenberg`)**:
  `isHilbertFrame_anisoComplexFinTwo_add_dual`, `exists_neg_lower_bound_witness_map_add_map`,
  `exists_counterexample_sum_smul_finThree`.

## Source correspondence

From `LKVashisht.tex` (`\label{sec3}`):
- `\label{sfn}` (Hilbert-space core): `isHilbertFrame_sum_smul`,
  `isHilbertFrame_sum_smul_of_le_two`, `isHilbertFrame_sum_smul_dominant`,
  `isHilbertFrame_sum_smul_of_cross_nonneg`, `exists_counterexample_sum_smul_finThree`.
- `\label{dual}` (Hilbert-space core): `isHilbertFrame_add_of_hasSum_dual`,
  `isHilbertFrame_add_of_hasSum_dual_or`, `isHilbertFrame_add_of_isDualFrame`,
  `isHilbertFrame_anisoComplexFinTwo_add_dual`.
- `\label{operator}` (Hilbert-space core): `isHilbertFrame_map_add_map`,
  `exists_neg_lower_bound_witness_map_add_map`.
- `\label{bddseq}` (Hilbert-space core): `isHilbertFrame_smul_add_smul`.

## Implementation notes

- In `\label{sfn}`, the single-index bound `\eqref{sfc}` holds for `k ≤ 2`
  (`isHilbertFrame_sum_smul_of_le_two`), when the `j`-th term dominates alone
  (`isHilbertFrame_sum_smul_dominant`), or under cross-term nonnegativity on `Finset.univ.erase j`
  (`isHilbertFrame_sum_smul_of_cross_nonneg`), but fails for `k ≥ 3` in general
  (`exists_counterexample_sum_smul_finThree`); the general `k`-frame theorem requires subtracting
  all off-diagonal pairs (`isHilbertFrame_sum_smul`).
- In `\label{operator}`, squaring `m_i * ‖x‖ ≤ ‖T_i.adjoint x‖` requires `0 ≤ m_1` and `0 ≤ m_2`
  (`exists_neg_lower_bound_witness_map_add_map`).
-/

public section
noncomputable section

open Filter Set Topology ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate

namespace Papers.arxiv_2306_09493

namespace WeylHeisenberg

section FrameSumBounds

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

private lemma summable_norm_mul_and_tsum_le {a b : ι → 𝕜}
    (ha : Summable (fun i ↦ ‖a i‖ ^ 2)) (hb : Summable (fun i ↦ ‖b i‖ ^ 2)) :
    Summable (fun i ↦ ‖a i‖ * ‖b i‖) ∧
      (∑' i, ‖a i‖ * ‖b i‖) ≤ √(∑' i, ‖a i‖ ^ 2) * √(∑' i, ‖b i‖ ^ 2) := by
  have hsum : Summable (fun i ↦ ‖a i‖ * ‖b i‖) :=
    ((ha.add hb).div_const 2).of_nonneg_of_le (fun _ ↦ by positivity) fun i ↦ by
      linarith [sq_nonneg (‖a i‖ - ‖b i‖)]
  refine ⟨hsum, ?_⟩
  have hsq : (∑' i, ‖a i‖ * ‖b i‖) ^ 2 ≤ (∑' i, ‖a i‖ ^ 2) * (∑' i, ‖b i‖ ^ 2) := by
    have hfin : ∀ F : Finset ι,
        (∑ i ∈ F, ‖a i‖ * ‖b i‖) ^ 2 ≤ (∑' i, ‖a i‖ ^ 2) * (∑' i, ‖b i‖ ^ 2) := fun F ↦
      (Finset.sum_mul_sq_le_sq_mul_sq F (fun i ↦ ‖a i‖) (fun i ↦ ‖b i‖)).trans
        (mul_le_mul (ha.sum_le_tsum F fun _ _ ↦ sq_nonneg _)
          (hb.sum_le_tsum F fun _ _ ↦ sq_nonneg _)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (tsum_nonneg fun _ ↦ sq_nonneg _))
    exact le_of_tendsto ((continuous_pow 2).continuousAt.tendsto.comp hsum.hasSum)
      (Eventually.of_forall hfin)
  rw [← Real.sqrt_sq (tsum_nonneg fun _ ↦ by positivity),
    ← Real.sqrt_mul (tsum_nonneg fun _ ↦ sq_nonneg _)]
  exact Real.sqrt_le_sqrt hsq

private lemma tsum_norm_add_sq_bounds {a b : ι → 𝕜}
    (ha : Summable (fun i ↦ ‖a i‖ ^ 2)) (hb : Summable (fun i ↦ ‖b i‖ ^ 2)) :
    Summable (fun i ↦ ‖a i + b i‖ ^ 2) ∧
      (∑' i, ‖a i‖ ^ 2) + (∑' i, ‖b i‖ ^ 2) - 2 * √(∑' i, ‖a i‖ ^ 2) * √(∑' i, ‖b i‖ ^ 2) ≤
        (∑' i, ‖a i + b i‖ ^ 2) ∧
      (∑' i, ‖a i + b i‖ ^ 2) ≤ (√(∑' i, ‖a i‖ ^ 2) + √(∑' i, ‖b i‖ ^ 2)) ^ 2 := by
  obtain ⟨hprod, hcs⟩ := summable_norm_mul_and_tsum_le ha hb
  have hsum : Summable (fun i ↦ ‖a i + b i‖ ^ 2) :=
    ((ha.add hb).mul_left 2).of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun i ↦ by
      have h1 : ‖a i + b i‖ ^ 2 ≤ (‖a i‖ + ‖b i‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
      linarith [sq_nonneg (‖a i‖ - ‖b i‖)]
  refine ⟨hsum, ?_, ?_⟩
  · have hlow_sum := (ha.add hb).sub (hprod.mul_left 2)
    have hlow_pt : ∀ i, ‖a i‖ ^ 2 + ‖b i‖ ^ 2 - 2 * (‖a i‖ * ‖b i‖) ≤ ‖a i + b i‖ ^ 2 := fun i ↦ by
      have hrev : (‖a i‖ - ‖b i‖) ^ 2 ≤ ‖a i + b i‖ ^ 2 :=
        (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _)
          (by simpa [norm_neg, sub_neg_eq_add] using abs_norm_sub_norm_le (a i) (-b i)) 2)
      linarith
    have hle := hlow_sum.tsum_le_tsum hlow_pt hsum
    rw [(ha.add hb).tsum_sub (hprod.mul_left 2), ha.tsum_add hb, tsum_mul_left] at hle
    nlinarith
  · have hhi_sum := (ha.add hb).add (hprod.mul_left 2)
    have hhi_pt : ∀ i, ‖a i + b i‖ ^ 2 ≤ ‖a i‖ ^ 2 + ‖b i‖ ^ 2 + 2 * (‖a i‖ * ‖b i‖) := fun i ↦
      (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans_eq (by ring)
    have hle := hsum.tsum_le_tsum hhi_pt hhi_sum
    rw [(ha.add hb).tsum_add (hprod.mul_left 2), ha.tsum_add hb, tsum_mul_left] at hle
    have hsqrtA : √(∑' i, ‖a i‖ ^ 2) ^ 2 = ∑' i, ‖a i‖ ^ 2 :=
      Real.sq_sqrt (tsum_nonneg fun i ↦ sq_nonneg ‖a i‖)
    have hsqrtB : √(∑' i, ‖b i‖ ^ 2) ^ 2 = ∑' i, ‖b i‖ ^ 2 :=
      Real.sq_sqrt (tsum_nonneg fun i ↦ sq_nonneg ‖b i‖)
    nlinarith

private lemma summable_conj_smul_inner_sq {v : ι → H} {A B : ℝ}
    (hv : InnerProductSpace.IsHilbertFrame 𝕜 v A B) (c : 𝕜) (y : H) :
    Summable (fun x : ι ↦ ‖conj c * ⟪v x, y⟫_𝕜‖ ^ 2) :=
  (((InnerProductSpace.isHilbertFrame_iff.mp hv).2.2 y).1.mul_left (‖c‖ ^ 2)).congr fun x ↦ by
    simp [norm_mul, mul_pow]

private lemma mul_sq_norm_le_tsum_conj_smul_inner {v : ι → H} {A B : ℝ}
    (hv : InnerProductSpace.IsHilbertFrame 𝕜 v A B) (c : 𝕜) (y : H) :
    ‖c‖ ^ 2 * A * ‖y‖ ^ 2 ≤ ∑' x : ι, ‖conj c * ⟪v x, y⟫_𝕜‖ ^ 2 := by
  have hteq : (∑' x : ι, ‖conj c * ⟪v x, y⟫_𝕜‖ ^ 2) =
      ‖c‖ ^ 2 * ∑' x : ι, ‖⟪v x, y⟫_𝕜‖ ^ 2 := by
    rw [← tsum_mul_left]; exact tsum_congr fun x ↦ by simp [norm_mul, mul_pow]
  rw [hteq]; nlinarith [sq_nonneg ‖c‖, ((InnerProductSpace.isHilbertFrame_iff.mp hv).2.2 y).2.1]

private lemma inner_smul_norm_mul_tsum_le {v₁ v₂ : ι → H} {c₁ c₂ : 𝕜} {A₁ B₁ A₂ B₂ : ℝ}
    (hv₁ : InnerProductSpace.IsHilbertFrame 𝕜 v₁ A₁ B₁)
    (hv₂ : InnerProductSpace.IsHilbertFrame 𝕜 v₂ A₂ B₂) (y : H) :
    Summable (fun x : ι ↦ ‖conj c₁ * ⟪v₁ x, y⟫_𝕜‖ * ‖conj c₂ * ⟪v₂ x, y⟫_𝕜‖) ∧
      (∑' x : ι, ‖conj c₁ * ⟪v₁ x, y⟫_𝕜‖ * ‖conj c₂ * ⟪v₂ x, y⟫_𝕜‖) ≤
        ‖c₁‖ * ‖c₂‖ * Real.sqrt (B₁ * B₂) * ‖y‖ ^ 2 := by
  have hB₁ : 0 ≤ B₁ :=
    ((InnerProductSpace.isHilbertFrame_iff.mp hv₁).1.trans_le
      (InnerProductSpace.isHilbertFrame_iff.mp hv₁).2.1).le
  have hB₂ : 0 ≤ B₂ :=
    ((InnerProductSpace.isHilbertFrame_iff.mp hv₂).1.trans_le
      (InnerProductSpace.isHilbertFrame_iff.mp hv₂).2.1).le
  obtain ⟨hps, hcs⟩ := summable_norm_mul_and_tsum_le
    (summable_conj_smul_inner_sq hv₁ c₁ y) (summable_conj_smul_inner_sq hv₂ c₂ y)
  refine ⟨hps, hcs.trans ?_⟩
  have hrt : ∀ {w : ι → H} {A B : ℝ} (hw : InnerProductSpace.IsHilbertFrame 𝕜 w A B)
      (hB : 0 ≤ B) (d : 𝕜),
      Real.sqrt (∑' x : ι, ‖conj d * ⟪w x, y⟫_𝕜‖ ^ 2) ≤ ‖d‖ * Real.sqrt B * ‖y‖ := by
    intro w A B hw hB d
    have hteq : (∑' x : ι, ‖conj d * ⟪w x, y⟫_𝕜‖ ^ 2) =
        ‖d‖ ^ 2 * ∑' x : ι, ‖⟪w x, y⟫_𝕜‖ ^ 2 := by
      rw [← tsum_mul_left]; exact tsum_congr fun x ↦ by simp [norm_mul, mul_pow]
    have hup : ∑' x : ι, ‖conj d * ⟪w x, y⟫_𝕜‖ ^ 2 ≤ (‖d‖ * Real.sqrt B * ‖y‖) ^ 2 := by
      rw [hteq, mul_pow, mul_pow, Real.sq_sqrt hB]
      nlinarith [sq_nonneg ‖d‖, ((InnerProductSpace.isHilbertFrame_iff.mp hw).2.2 y).2.2]
    exact (Real.sqrt_le_sqrt hup).trans_eq (Real.sqrt_sq (by positivity))
  calc Real.sqrt (∑' x : ι, ‖conj c₁ * ⟪v₁ x, y⟫_𝕜‖ ^ 2) *
        Real.sqrt (∑' x : ι, ‖conj c₂ * ⟪v₂ x, y⟫_𝕜‖ ^ 2)
      ≤ (‖c₁‖ * Real.sqrt B₁ * ‖y‖) * (‖c₂‖ * Real.sqrt B₂ * ‖y‖) :=
        mul_le_mul (hrt hv₁ hB₁ c₁) (hrt hv₂ hB₂ c₂) (Real.sqrt_nonneg _) (by positivity)
    _ = ‖c₁‖ * ‖c₂‖ * Real.sqrt (B₁ * B₂) * ‖y‖ ^ 2 := by rw [Real.sqrt_mul hB₁]; ring

private lemma norm_sum_sq_eq_sum_add_cross {α : Type*} [DecidableEq α]
    (s : Finset α) (g : α → 𝕜) :
    ‖∑ i ∈ s, g i‖ ^ 2 =
      ∑ i ∈ s, ‖g i‖ ^ 2 + ∑ i ∈ s, ∑ m ∈ s.erase i, RCLike.re ⟪g i, g m⟫_𝕜 := by
  rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), sum_inner]
  simp_rw [inner_sum]
  have hsplit : ∀ i ∈ s,
      RCLike.re (∑ m ∈ s, ⟪g i, g m⟫_𝕜) =
        ‖g i‖ ^ 2 + ∑ m ∈ s.erase i, RCLike.re ⟪g i, g m⟫_𝕜 := fun i hi ↦ by
    rw [map_sum, ← Finset.add_sum_erase s (fun m ↦ RCLike.re ⟪g i, g m⟫_𝕜) hi,
      inner_self_eq_norm_sq]
  rw [map_sum, Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]

private lemma sum_smul_summable_and_upper {k : ℕ} {v : Fin k → ι → H} {c : Fin k → 𝕜}
    {A B : Fin k → ℝ} (hv : ∀ i, InnerProductSpace.IsHilbertFrame 𝕜 (v i) (A i) (B i)) (y : H) :
    Summable (fun x : ι ↦ ‖⟪∑ i : Fin k, c i • v i x, y⟫_𝕜‖ ^ 2) ∧
      (∑' x : ι, ‖⟪∑ i : Fin k, c i • v i x, y⟫_𝕜‖ ^ 2) ≤
        ((k : ℝ) * ∑ i : Fin k, ‖c i‖ ^ 2 * B i) * ‖y‖ ^ 2 := by
  have hterm : ∀ i : Fin k, Summable (fun x : ι ↦ ‖c i‖ ^ 2 * ‖⟪v i x, y⟫_𝕜‖ ^ 2) := fun i ↦
    ((InnerProductSpace.isHilbertFrame_iff.mp (hv i)).2.2 y).1.mul_left _
  have hdom : Summable (fun x : ι ↦ (k : ℝ) * ∑ i : Fin k, ‖c i‖ ^ 2 * ‖⟪v i x, y⟫_𝕜‖ ^ 2) :=
    (summable_sum fun i _ ↦ hterm i).mul_left (k : ℝ)
  have hpt : ∀ x : ι, ‖⟪∑ i : Fin k, c i • v i x, y⟫_𝕜‖ ^ 2 ≤
      (k : ℝ) * ∑ i : Fin k, ‖c i‖ ^ 2 * ‖⟪v i x, y⟫_𝕜‖ ^ 2 := fun x ↦ by
    have hnorm : ‖⟪∑ i : Fin k, c i • v i x, y⟫_𝕜‖ ≤ ∑ i : Fin k, ‖c i‖ * ‖⟪v i x, y⟫_𝕜‖ := by
      rw [sum_inner]
      exact (norm_sum_le Finset.univ _).trans_eq
        (Finset.sum_congr rfl fun i _ ↦ by rw [inner_smul_left, norm_mul, RCLike.norm_conj])
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k))
      (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖c i‖ * ‖⟪v i x, y⟫_𝕜‖)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, mul_pow] at hcs
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans hcs
  have hsum := hdom.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hpt
  refine ⟨hsum, (hsum.tsum_le_tsum hpt hdom).trans ?_⟩
  rw [tsum_mul_left, Summable.tsum_finsetSum fun i _ ↦ hterm i]
  have hle : ∑ i : Fin k, ∑' x : ι, ‖c i‖ ^ 2 * ‖⟪v i x, y⟫_𝕜‖ ^ 2 ≤
      ∑ i : Fin k, ‖c i‖ ^ 2 * (B i * ‖y‖ ^ 2) :=
    Finset.sum_le_sum fun i _ ↦ by
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left
        ((InnerProductSpace.isHilbertFrame_iff.mp (hv i)).2.2 y).2.2 (sq_nonneg _)
  have hmul : (k : ℝ) * ∑ i : Fin k, ‖c i‖ ^ 2 * (B i * ‖y‖ ^ 2) =
      ((k : ℝ) * ∑ i : Fin k, ‖c i‖ ^ 2 * B i) * ‖y‖ ^ 2 := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  exact (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg k)).trans_eq hmul

private lemma mul_sum_sqrt_mul_eq {k : ℕ} (j : Fin k) (c : Fin k → 𝕜) {B : Fin k → ℝ}
    (hBj : 0 ≤ B j) :
    ‖c j‖ * (2 * Real.sqrt (B j) * ∑ i ∈ Finset.univ.erase j, ‖c i‖ * Real.sqrt (B i)) =
      2 * ∑ i ∈ Finset.univ.erase j, ‖c j‖ * ‖c i‖ * Real.sqrt (B j * B i) := by
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.sqrt_mul hBj]; ring

private lemma single_index_mul_cond {k : ℕ} {c : Fin k → 𝕜} (j : Fin k) (hcj : c j ≠ 0)
    {A B : Fin k → ℝ} (hB : ∀ i, 0 ≤ B i)
    (hcond : 2 * Real.sqrt (B j) * (∑ i ∈ Finset.univ.erase j, ‖c i‖ * Real.sqrt (B i)) <
      ‖c j‖ * A j + ∑ i ∈ Finset.univ.erase j, (‖c i‖ ^ 2 / ‖c j‖) * A i) :
    2 * ∑ i ∈ Finset.univ.erase j, ‖c j‖ * ‖c i‖ * Real.sqrt (B j * B i) <
      ∑ i : Fin k, ‖c i‖ ^ 2 * A i := by
  have hcj_pos : 0 < ‖c j‖ := norm_pos_iff.mpr hcj
  have hlt := mul_lt_mul_of_pos_left hcond hcj_pos
  have hrhs : ‖c j‖ *
      (‖c j‖ * A j + ∑ i ∈ Finset.univ.erase j, (‖c i‖ ^ 2 / ‖c j‖) * A i) =
      ∑ i : Fin k, ‖c i‖ ^ 2 * A i := by
    rw [mul_add, Finset.mul_sum, ← Finset.add_sum_erase Finset.univ
      (fun i : Fin k ↦ ‖c i‖ ^ 2 * A i) (Finset.mem_univ j)]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun i _ ↦ by rw [← mul_assoc, mul_div_cancel₀ _ hcj_pos.ne']
  linarith [mul_sum_sqrt_mul_eq j c (hB j), hrhs]

private lemma sum_smul_diag_ge {k : ℕ} {v : Fin k → ι → H} {c : Fin k → 𝕜}
    {A B : Fin k → ℝ} (hv : ∀ i, InnerProductSpace.IsHilbertFrame 𝕜 (v i) (A i) (B i)) (y : H) :
    (∑ i : Fin k, ‖c i‖ ^ 2 * A i) * ‖y‖ ^ 2 ≤
      ∑ i : Fin k, ∑' x : ι, ‖conj (c i) * ⟪v i x, y⟫_𝕜‖ ^ 2 := by
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ ↦ mul_sq_norm_le_tsum_conj_smul_inner (hv i) (c i) y

private lemma sum_smul_row_cross_le {k : ℕ} {v : Fin k → ι → H} (c : Fin k → 𝕜)
    {A B : Fin k → ℝ} (hv : ∀ i, InnerProductSpace.IsHilbertFrame 𝕜 (v i) (A i) (B i)) (j : Fin k)
    (s : Finset (Fin k)) (y : H) :
    ∑ i ∈ s, ∑' x : ι, ‖conj (c j) * ⟪v j x, y⟫_𝕜‖ * ‖conj (c i) * ⟪v i x, y⟫_𝕜‖ ≤
      (∑ i ∈ s, ‖c j‖ * ‖c i‖ * Real.sqrt (B j * B i)) * ‖y‖ ^ 2 := by
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ ↦ (inner_smul_norm_mul_tsum_le (c₁ := c j) (c₂ := c i)
    (hv j) (hv i) y).2

private lemma sum_smul_sum_le_upper {k : ℕ} (hk : 0 < k) {v : Fin k → ι → H} (c : Fin k → 𝕜)
    {A B : Fin k → ℝ} (hv : ∀ i, InnerProductSpace.IsHilbertFrame 𝕜 (v i) (A i) (B i)) :
    ∑ i : Fin k, ‖c i‖ ^ 2 * A i ≤ (k : ℝ) * ∑ i : Fin k, ‖c i‖ ^ 2 * B i := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hB_nn : 0 ≤ ∑ i : Fin k, ‖c i‖ ^ 2 * B i := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (sq_nonneg _) ((InnerProductSpace.isHilbertFrame_iff.mp (hv i)).1.trans_le
      (InnerProductSpace.isHilbertFrame_iff.mp (hv i)).2.1).le
  have hle : ∑ i : Fin k, ‖c i‖ ^ 2 * A i ≤ ∑ i : Fin k, ‖c i‖ ^ 2 * B i :=
    Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (InnerProductSpace.isHilbertFrame_iff.mp (hv i)).2.1 (sq_nonneg _)
  exact hle.trans (le_mul_of_one_le_left hB_nn hk1)

/-- **General `k`-frame weighted sum lower and upper frame bounds** (all-pairs off-diagonal
criterion): for any `k` Hilbert frames `v 0, ..., v (k - 1)` with bounds `(A i, B i)` and scalar
weights `c : Fin k → 𝕜` satisfying
`∑ i, ∑ m ∈ Finset.univ.erase i, ‖c i‖ * ‖c m‖ * √(B i * B m) < ∑ i, ‖c i‖ ^ 2 * A i`,
the weighted sum `x ↦ ∑ i, c i • v i x` is a Hilbert frame with lower bound
`∑ i, ‖c i‖ ^ 2 * A i - ∑ i, ∑ m ∈ Finset.univ.erase i, ‖c i‖ * ‖c m‖ * √(B i * B m)` and
upper bound `k * ∑ i, ‖c i‖ ^ 2 * B i`. -/
theorem isHilbertFrame_sum_smul {k : ℕ} {v : Fin k → ι → H} {c : Fin k → 𝕜} {A B : Fin k → ℝ}
    (hv : ∀ i, InnerProductSpace.IsHilbertFrame 𝕜 (v i) (A i) (B i))
    (hcond : ∑ i : Fin k, ∑ m ∈ Finset.univ.erase i, ‖c i‖ * ‖c m‖ * Real.sqrt (B i * B m) <
      ∑ i : Fin k, ‖c i‖ ^ 2 * A i) :
    InnerProductSpace.IsHilbertFrame 𝕜 (fun x ↦ ∑ i : Fin k, c i • v i x)
      (∑ i : Fin k, ‖c i‖ ^ 2 * A i -
        ∑ i : Fin k, ∑ m ∈ Finset.univ.erase i, ‖c i‖ * ‖c m‖ * Real.sqrt (B i * B m))
      (k * ∑ i : Fin k, ‖c i‖ ^ 2 * B i) := by
  have hk_pos : 0 < k := by
    by_contra hk0; have hk' : k = 0 := Nat.eq_zero_of_not_pos hk0; subst hk'; simp at hcond
  have hoff_nn : 0 ≤ ∑ i : Fin k, ∑ m ∈ Finset.univ.erase i,
      ‖c i‖ * ‖c m‖ * Real.sqrt (B i * B m) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  refine InnerProductSpace.isHilbertFrame_iff.mpr ⟨sub_pos.mpr hcond,
    (sub_le_self _ hoff_nn).trans (sum_smul_sum_le_upper hk_pos c hv), fun y ↦ ?_⟩
  obtain ⟨hsum, hupper⟩ := sum_smul_summable_and_upper hv y
  refine ⟨hsum, ?_, hupper⟩
  let f : Fin k → ι → 𝕜 := fun i x ↦ conj (c i) * ⟪v i x, y⟫_𝕜
  have hf_sum : ∀ i, Summable (fun x : ι ↦ ‖f i x‖ ^ 2) := fun i ↦
    summable_conj_smul_inner_sq (hv i) (c i) y
  have hprod := fun i m ↦ inner_smul_norm_mul_tsum_le (c₁ := c i) (c₂ := c m) (hv i) (hv m) y
  have hcross_sum : Summable (fun x : ι ↦ ∑ i : Fin k, ‖f i x‖ ^ 2 -
      ∑ i : Fin k, ∑ m ∈ Finset.univ.erase i, ‖f i x‖ * ‖f m x‖) :=
    (summable_sum fun i _ ↦ hf_sum i).sub
      (summable_sum fun i _ ↦ summable_sum fun m _ ↦ (hprod i m).1)
  have hpt_low : ∀ x : ι, (∑ i : Fin k, ‖f i x‖ ^ 2 -
        ∑ i : Fin k, ∑ m ∈ Finset.univ.erase i, ‖f i x‖ * ‖f m x‖) ≤
      ‖⟪∑ i : Fin k, c i • v i x, y⟫_𝕜‖ ^ 2 := fun x ↦ by
    have heq : ‖⟪∑ i : Fin k, c i • v i x, y⟫_𝕜‖ ^ 2 = ‖∑ i : Fin k, f i x‖ ^ 2 := by
      congr 1; simp [f, sum_inner, inner_smul_left]
    rw [heq, norm_sum_sq_eq_sum_add_cross Finset.univ (fun i ↦ f i x)]
    have hbound : -(∑ i : Fin k, ∑ m ∈ Finset.univ.erase i, ‖f i x‖ * ‖f m x‖) ≤
        ∑ i : Fin k, ∑ m ∈ Finset.univ.erase i, RCLike.re ⟪f i x, f m x⟫_𝕜 := by
      simp_rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun m _ ↦
        (abs_le.mp ((RCLike.abs_re_le_norm _).trans (norm_inner_le_norm _ _))).1
    linarith
  have htsum_low := hcross_sum.tsum_le_tsum hpt_low hsum
  rw [(summable_sum fun i _ ↦ hf_sum i).tsum_sub
    (summable_sum fun i _ ↦ summable_sum fun m _ ↦ (hprod i m).1),
    Summable.tsum_finsetSum fun i _ ↦ hf_sum i,
    Summable.tsum_finsetSum fun i _ ↦ summable_sum fun m _ ↦ (hprod i m).1,
    Finset.sum_congr rfl fun i _ ↦ Summable.tsum_finsetSum fun m _ ↦ (hprod i m).1] at htsum_low
  have h2 : ∑ i : Fin k, ∑ m ∈ Finset.univ.erase i, ∑' x : ι, ‖f i x‖ * ‖f m x‖ ≤
      (∑ i : Fin k, ∑ m ∈ Finset.univ.erase i, ‖c i‖ * ‖c m‖ * Real.sqrt (B i * B m)) *
        ‖y‖ ^ 2 := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ ↦ sum_smul_row_cross_le c hv i (Finset.univ.erase i) y
  linarith [sum_smul_diag_ge (c := c) hv y]

/-- For `k ≤ 2`, the single-index weighted frame sum criterion holds with exact lower bound
`∑ i, ‖c i‖ ^ 2 * A i - 2 * ∑ i ∈ Finset.univ.erase j, ‖c j‖ * ‖c i‖ * √(B j * B i)`. -/
theorem isHilbertFrame_sum_smul_of_le_two {k : ℕ} (hk : k ≤ 2) {v : Fin k → ι → H}
    {c : Fin k → 𝕜} {A B : Fin k → ℝ}
    (hv : ∀ i, InnerProductSpace.IsHilbertFrame 𝕜 (v i) (A i) (B i))
    (j : Fin k) (hcj : c j ≠ 0)
    (hcond : 2 * Real.sqrt (B j) * (∑ i ∈ Finset.univ.erase j, ‖c i‖ * Real.sqrt (B i)) <
      ‖c j‖ * A j + ∑ i ∈ Finset.univ.erase j, (‖c i‖ ^ 2 / ‖c j‖) * A i) :
    InnerProductSpace.IsHilbertFrame 𝕜 (fun x ↦ ∑ i : Fin k, c i • v i x)
      (∑ i : Fin k, ‖c i‖ ^ 2 * A i -
        2 * ∑ i ∈ Finset.univ.erase j, ‖c j‖ * ‖c i‖ * Real.sqrt (B j * B i))
      (k * ∑ i : Fin k, ‖c i‖ ^ 2 * B i) := by
  have hBi : ∀ i : Fin k, 0 ≤ B i := fun i ↦
    ((InnerProductSpace.isHilbertFrame_iff.mp (hv i)).1.trans_le
      (InnerProductSpace.isHilbertFrame_iff.mp (hv i)).2.1).le
  have hmul_cond := single_index_mul_cond j hcj hBi hcond
  have hpair_eq :
      (∑ i : Fin k, ∑ m ∈ Finset.univ.erase i, ‖c i‖ * ‖c m‖ * Real.sqrt (B i * B m)) =
        2 * ∑ i ∈ Finset.univ.erase j, ‖c j‖ * ‖c i‖ * Real.sqrt (B j * B i) := by
    rcases Nat.lt_trichotomy k 1 with _ | hk1 | _
    · exact absurd j.isLt (by omega)
    · subst hk1; have hj0 : j = 0 := Subsingleton.elim j 0; subst hj0
      rw [Fin.sum_univ_one]; simp
    · have hk2 : k = 2 := by omega
      subst hk2; fin_cases j <;> simp [Fin.sum_univ_two, mul_comm, two_mul] <;> ring
  have hframe := isHilbertFrame_sum_smul hv (by rwa [hpair_eq])
  rwa [hpair_eq] at hframe

/-- **Dominant-index `k`-frame sum bound**: when the `j`-th term dominates the cross terms of all
other `i ≠ j` alone (`2 * √(B j) * ∑_{i ≠ j} ‖c i‖ * √(B i) < ‖c j‖ * A j`), `∑ i, c i • v i`
is a Hilbert frame for arbitrary `k : ℕ` without any cross-term assumption among `i ≠ j`. -/
theorem isHilbertFrame_sum_smul_dominant {k : ℕ} {v : Fin k → ι → H} {c : Fin k → 𝕜}
    {A B : Fin k → ℝ} (hv : ∀ i, InnerProductSpace.IsHilbertFrame 𝕜 (v i) (A i) (B i))
    (j : Fin k) (hcj : c j ≠ 0)
    (hcond : 2 * Real.sqrt (B j) * (∑ i ∈ Finset.univ.erase j, ‖c i‖ * Real.sqrt (B i)) <
      ‖c j‖ * A j) :
    InnerProductSpace.IsHilbertFrame 𝕜 (fun x ↦ ∑ i : Fin k, c i • v i x)
      (‖c j‖ ^ 2 * A j -
        2 * ∑ i ∈ Finset.univ.erase j, ‖c j‖ * ‖c i‖ * Real.sqrt (B j * B i))
      (k * ∑ i : Fin k, ‖c i‖ ^ 2 * B i) := by
  have hBi : ∀ i : Fin k, 0 ≤ B i := fun i ↦
    ((InnerProductSpace.isHilbertFrame_iff.mp (hv i)).1.trans_le
      (InnerProductSpace.isHilbertFrame_iff.mp (hv i)).2.1).le
  have hmul_cond :
      2 * ∑ i ∈ Finset.univ.erase j, ‖c j‖ * ‖c i‖ * Real.sqrt (B j * B i) < ‖c j‖ ^ 2 * A j := by
    have hlt := mul_lt_mul_of_pos_left hcond (norm_pos_iff.mpr hcj)
    linarith [mul_sum_sqrt_mul_eq j c (hBi j),
      show ‖c j‖ * (‖c j‖ * A j) = ‖c j‖ ^ 2 * A j by ring]
  have hsingle : ‖c j‖ ^ 2 * A j ≤ ∑ i : Fin k, ‖c i‖ ^ 2 * A i :=
    Finset.single_le_sum (f := fun i : Fin k ↦ ‖c i‖ ^ 2 * A i)
      (fun i _ ↦ mul_nonneg (sq_nonneg _) (InnerProductSpace.isHilbertFrame_iff.mp (hv i)).1.le)
      (Finset.mem_univ j)
  have hoff_nn : 0 ≤ 2 * ∑ i ∈ Finset.univ.erase j, ‖c j‖ * ‖c i‖ * Real.sqrt (B j * B i) :=
    mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦ by positivity)
  refine InnerProductSpace.isHilbertFrame_iff.mpr ⟨sub_pos.mpr hmul_cond,
    (sub_le_self _ hoff_nn).trans (hsingle.trans (sum_smul_sum_le_upper j.pos c hv)), fun y ↦ ?_⟩
  obtain ⟨hsum, hupper⟩ := sum_smul_summable_and_upper hv y
  refine ⟨hsum, ?_, hupper⟩
  let f : Fin k → ι → 𝕜 := fun i x ↦ conj (c i) * ⟪v i x, y⟫_𝕜
  have hf_j := summable_conj_smul_inner_sq (hv j) (c j) y
  have hprod := fun i ↦ inner_smul_norm_mul_tsum_le (c₁ := c j) (c₂ := c i) (hv j) (hv i) y
  have hlow_sum : Summable (fun x : ι ↦
      ‖f j x‖ ^ 2 - 2 * ∑ i ∈ Finset.univ.erase j, ‖f j x‖ * ‖f i x‖) :=
    hf_j.sub ((summable_sum fun i _ ↦ (hprod i).1).mul_left 2)
  have hpt_low : ∀ x : ι,
      (‖f j x‖ ^ 2 - 2 * ∑ i ∈ Finset.univ.erase j, ‖f j x‖ * ‖f i x‖) ≤
        ‖⟪∑ i : Fin k, c i • v i x, y⟫_𝕜‖ ^ 2 := fun x ↦ by
    have heq : ‖⟪∑ i : Fin k, c i • v i x, y⟫_𝕜‖ ^ 2 =
        ‖f j x + ∑ i ∈ Finset.univ.erase j, f i x‖ ^ 2 := by
      congr 1; rw [sum_inner, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
      simp [f, inner_smul_left]
    rw [heq]
    set z : 𝕜 := ∑ i ∈ Finset.univ.erase j, f i x
    have htri : ‖f j x‖ - ‖z‖ ≤ ‖f j x + z‖ := by
      have habs := abs_norm_sub_norm_le (f j x) (-z)
      rw [norm_neg, sub_neg_eq_add] at habs; exact (le_abs_self _).trans habs
    have hsq : ‖f j x‖ ^ 2 - 2 * ‖f j x‖ * ‖z‖ ≤ ‖f j x + z‖ ^ 2 := by
      by_cases huz : ‖f j x‖ - ‖z‖ ≤ 0
      · exact (by nlinarith [norm_nonneg (f j x), norm_nonneg z] :
          ‖f j x‖ ^ 2 - 2 * ‖f j x‖ * ‖z‖ ≤ ‖f j x‖ * (‖f j x‖ - ‖z‖)).trans
          ((mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) huz).trans (sq_nonneg _))
      · exact (by nlinarith [norm_nonneg (f j x), norm_nonneg z] :
          ‖f j x‖ ^ 2 - 2 * ‖f j x‖ * ‖z‖ ≤ (‖f j x‖ - ‖z‖) ^ 2).trans
          (pow_le_pow_left₀ (le_of_not_ge huz) htri 2)
    have h2u : 2 * ‖f j x‖ * ‖z‖ ≤ 2 * ∑ i ∈ Finset.univ.erase j, ‖f j x‖ * ‖f i x‖ :=
      (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans_eq
        (by rw [mul_assoc, Finset.mul_sum])
    linarith
  have htsum_low := hlow_sum.tsum_le_tsum hpt_low hsum
  rw [hf_j.tsum_sub ((summable_sum fun i _ ↦ (hprod i).1).mul_left 2), tsum_mul_left,
    Summable.tsum_finsetSum fun i _ ↦ (hprod i).1] at htsum_low
  linarith [mul_sq_norm_le_tsum_conj_smul_inner (hv j) (c j) y,
    sum_smul_row_cross_le c hv j (Finset.univ.erase j) y]

/-- Single-index `k`-frame sum bound under nonnegative cumulative off-diagonal cross form on
`Finset.univ.erase j` (vacuously satisfied when `k ≤ 2` or when the remaining frames have
pairwise orthogonal analysis ranges). -/
theorem isHilbertFrame_sum_smul_of_cross_nonneg {k : ℕ} {v : Fin k → ι → H} {c : Fin k → 𝕜}
    {A B : Fin k → ℝ} (hv : ∀ i, InnerProductSpace.IsHilbertFrame 𝕜 (v i) (A i) (B i))
    (j : Fin k) (hcj : c j ≠ 0)
    (hcond : 2 * Real.sqrt (B j) * (∑ i ∈ Finset.univ.erase j, ‖c i‖ * Real.sqrt (B i)) <
      ‖c j‖ * A j + ∑ i ∈ Finset.univ.erase j, (‖c i‖ ^ 2 / ‖c j‖) * A i)
    (hcross : ∀ y : H, 0 ≤ ∑' x : ι, ∑ i ∈ Finset.univ.erase j,
      ∑ m ∈ (Finset.univ.erase j).erase i,
        RCLike.re ⟪conj (c i) * ⟪v i x, y⟫_𝕜, conj (c m) * ⟪v m x, y⟫_𝕜⟫_𝕜) :
    InnerProductSpace.IsHilbertFrame 𝕜 (fun x ↦ ∑ i : Fin k, c i • v i x)
      (∑ i : Fin k, ‖c i‖ ^ 2 * A i -
        2 * ∑ i ∈ Finset.univ.erase j, ‖c j‖ * ‖c i‖ * Real.sqrt (B j * B i))
      (k * ∑ i : Fin k, ‖c i‖ ^ 2 * B i) := by
  have hBi : ∀ i : Fin k, 0 ≤ B i := fun i ↦
    ((InnerProductSpace.isHilbertFrame_iff.mp (hv i)).1.trans_le
      (InnerProductSpace.isHilbertFrame_iff.mp (hv i)).2.1).le
  have hmul_cond := single_index_mul_cond j hcj hBi hcond
  have hoff_nn : 0 ≤ 2 * ∑ i ∈ Finset.univ.erase j, ‖c j‖ * ‖c i‖ * Real.sqrt (B j * B i) :=
    mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦ by positivity)
  refine InnerProductSpace.isHilbertFrame_iff.mpr ⟨sub_pos.mpr hmul_cond,
    (sub_le_self _ hoff_nn).trans (sum_smul_sum_le_upper j.pos c hv), fun y ↦ ?_⟩
  obtain ⟨hsum, hupper⟩ := sum_smul_summable_and_upper hv y
  refine ⟨hsum, ?_, hupper⟩
  let f : Fin k → ι → 𝕜 := fun i x ↦ conj (c i) * ⟪v i x, y⟫_𝕜
  have hf_sum : ∀ i, Summable (fun x : ι ↦ ‖f i x‖ ^ 2) := fun i ↦
    summable_conj_smul_inner_sq (hv i) (c i) y
  have hprod := fun i m ↦ inner_smul_norm_mul_tsum_le (c₁ := c i) (c₂ := c m) (hv i) (hv m) y
  have hre_sum : ∀ i m : Fin k, Summable (fun x : ι ↦ RCLike.re ⟪f i x, f m x⟫_𝕜) := fun i m ↦
    Summable.of_norm_bounded (hprod i m).1 fun x ↦ by
      simpa only [Real.norm_eq_abs] using (RCLike.abs_re_le_norm ⟪f i x, f m x⟫_𝕜).trans
        (norm_inner_le_norm _ _)
  have hcross_sum : Summable (fun x : ι ↦ ∑ i ∈ Finset.univ.erase j,
      ∑ m ∈ (Finset.univ.erase j).erase i, RCLike.re ⟪f i x, f m x⟫_𝕜) :=
    summable_sum fun i _ ↦ summable_sum fun m _ ↦ hre_sum i m
  have hmain_sum : Summable (fun x : ι ↦
      ∑ i : Fin k, ‖f i x‖ ^ 2 - 2 * ∑ i ∈ Finset.univ.erase j, ‖f j x‖ * ‖f i x‖) :=
    (summable_sum fun i _ ↦ hf_sum i).sub ((summable_sum fun i _ ↦ (hprod j i).1).mul_left 2)
  have hpt_low : ∀ x : ι,
      (∑ i : Fin k, ‖f i x‖ ^ 2 - 2 * ∑ i ∈ Finset.univ.erase j, ‖f j x‖ * ‖f i x‖) +
        (∑ i ∈ Finset.univ.erase j, ∑ m ∈ (Finset.univ.erase j).erase i,
          RCLike.re ⟪f i x, f m x⟫_𝕜) ≤
      ‖⟪∑ i : Fin k, c i • v i x, y⟫_𝕜‖ ^ 2 := fun x ↦ by
    have heq : ‖⟪∑ i : Fin k, c i • v i x, y⟫_𝕜‖ ^ 2 =
        ‖f j x + ∑ i ∈ Finset.univ.erase j, f i x‖ ^ 2 := by
      congr 1; rw [sum_inner, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
      simp [f, inner_smul_left]
    rw [heq, norm_add_sq (𝕜 := 𝕜), inner_sum, map_sum,
      norm_sum_sq_eq_sum_add_cross (Finset.univ.erase j) (fun i ↦ f i x),
      ← Finset.add_sum_erase Finset.univ (fun i ↦ ‖f i x‖ ^ 2) (Finset.mem_univ j)]
    have hre_ge : -(∑ i ∈ Finset.univ.erase j, ‖f j x‖ * ‖f i x‖) ≤
        ∑ i ∈ Finset.univ.erase j, RCLike.re ⟪f j x, f i x⟫_𝕜 := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun i _ ↦
        (abs_le.mp ((RCLike.abs_re_le_norm _).trans (norm_inner_le_norm _ _))).1
    linarith
  have htsum_low := (hmain_sum.add hcross_sum).tsum_le_tsum hpt_low hsum
  rw [hmain_sum.tsum_add hcross_sum,
    (summable_sum fun i _ ↦ hf_sum i).tsum_sub ((summable_sum fun i _ ↦ (hprod j i).1).mul_left 2),
    Summable.tsum_finsetSum fun i _ ↦ hf_sum i, tsum_mul_left,
    Summable.tsum_finsetSum fun i _ ↦ (hprod j i).1] at htsum_low
  linarith [sum_smul_diag_ge (c := c) hv y,
    sum_smul_row_cross_le c hv j (Finset.univ.erase j) y, hcross y]

/-- Adding two Hilbert frames `v` and `w` satisfying the unconditional dual reconstruction
`HasSum (fun i ↦ ⟪v i, x⟫_𝕜 • w i) x` yields an `(A₁ + A₂ + 2, B₁ + B₂ + 2)`-Hilbert frame. -/
theorem isHilbertFrame_add_of_hasSum_dual {v w : ι → H} {A₁ B₁ A₂ B₂ : ℝ}
    (hv : InnerProductSpace.IsHilbertFrame 𝕜 v A₁ B₁)
    (hw : InnerProductSpace.IsHilbertFrame 𝕜 w A₂ B₂)
    (hsum : ∀ x : H, HasSum (fun i ↦ ⟪v i, x⟫_𝕜 • w i) x) :
    InnerProductSpace.IsHilbertFrame 𝕜 (fun i ↦ v i + w i) (A₁ + A₂ + 2) (B₁ + B₂ + 2) := by
  have hA₁ : 0 < A₁ := (InnerProductSpace.isHilbertFrame_iff.mp hv).1
  have hAB₁ : A₁ ≤ B₁ := (InnerProductSpace.isHilbertFrame_iff.mp hv).2.1
  have hA₂ : 0 < A₂ := (InnerProductSpace.isHilbertFrame_iff.mp hw).1
  have hAB₂ : A₂ ≤ B₂ := (InnerProductSpace.isHilbertFrame_iff.mp hw).2.1
  refine InnerProductSpace.isHilbertFrame_iff.mpr ⟨by linarith, by linarith, fun x ↦ ?_⟩
  have hxv := (InnerProductSpace.isHilbertFrame_iff.mp hv).2.2 x
  have hxw := (InnerProductSpace.isHilbertFrame_iff.mp hw).2.2 x
  have hcross_k : HasSum (fun i ↦ ⟪v i, x⟫_𝕜 * ⟪x, w i⟫_𝕜) ⟪x, x⟫_𝕜 := by
    simpa [inner_smul_right] using (innerSL 𝕜 x).hasSum (hsum x)
  have hcross_re : HasSum (fun i ↦ RCLike.re (⟪v i, x⟫_𝕜 * ⟪x, w i⟫_𝕜)) (‖x‖ ^ 2) := by
    simpa only [RCLike.reCLM_apply, inner_self_eq_norm_sq] using RCLike.reCLM.hasSum hcross_k
  have hpt : ∀ i, ‖⟪v i + w i, x⟫_𝕜‖ ^ 2 =
      ‖⟪v i, x⟫_𝕜‖ ^ 2 + ‖⟪w i, x⟫_𝕜‖ ^ 2 + 2 * RCLike.re (⟪v i, x⟫_𝕜 * ⟪x, w i⟫_𝕜) :=
    fun i ↦ by
      rw [inner_add_left, norm_add_sq (𝕜 := 𝕜), inner_re_symm ⟪v i, x⟫_𝕜, RCLike.inner_apply,
        inner_conj_symm]
      ring
  have hadd : HasSum (fun i ↦ ‖⟪v i + w i, x⟫_𝕜‖ ^ 2)
      ((∑' i, ‖⟪v i, x⟫_𝕜‖ ^ 2) + (∑' i, ‖⟪w i, x⟫_𝕜‖ ^ 2) + 2 * ‖x‖ ^ 2) := by
    simpa only [← hpt] using ((hxv.1.hasSum.add hxw.1.hasSum).add (hcross_re.mul_left 2))
  refine ⟨hadd.summable, ?_, ?_⟩ <;>
    · rw [hadd.tsum_eq]; linarith [hxv.2.1, hxv.2.2, hxw.2.1, hxw.2.2]

/-- Adding two Hilbert frames `v` and `w` in a complete Hilbert space satisfying either
unconditional dual reconstruction identity (`∑' i, ⟪v i, x⟫_𝕜 • w i = x` or
`∑' i, ⟪w i, x⟫_𝕜 • v i = x`) yields an `(A₁ + A₂ + 2, B₁ + B₂ + 2)`-Hilbert frame. -/
theorem isHilbertFrame_add_of_hasSum_dual_or [CompleteSpace H] {v w : ι → H} {A₁ B₁ A₂ B₂ : ℝ}
    (hv : InnerProductSpace.IsHilbertFrame 𝕜 v A₁ B₁)
    (hw : InnerProductSpace.IsHilbertFrame 𝕜 w A₂ B₂)
    (hsum : (∀ x : H, HasSum (fun i ↦ ⟪v i, x⟫_𝕜 • w i) x) ∨
      (∀ x : H, HasSum (fun i ↦ ⟪w i, x⟫_𝕜 • v i) x)) :
    InnerProductSpace.IsHilbertFrame 𝕜 (fun i ↦ v i + w i) (A₁ + A₂ + 2) (B₁ + B₂ + 2) :=
  isHilbertFrame_add_of_hasSum_dual hv hw
    (hsum.elim id
      (InnerProductSpace.hasSum_inner_smul_eq_iff_adjoint hv.isBesselFamily
        hw.isBesselFamily).mpr)

/-- Adding two Hilbert frames forming a dual frame pair `IsDualFrame 𝕜 v w` yields an
`(A₁ + A₂ + 2, B₁ + B₂ + 2)`-Hilbert frame. -/
theorem isHilbertFrame_add_of_isDualFrame {v w : ι → H} {A₁ B₁ A₂ B₂ : ℝ}
    (hv : InnerProductSpace.IsHilbertFrame 𝕜 v A₁ B₁)
    (hw : InnerProductSpace.IsHilbertFrame 𝕜 w A₂ B₂) (hd : IsDualFrame 𝕜 v w) :
    InnerProductSpace.IsHilbertFrame 𝕜 (fun i ↦ v i + w i) (A₁ + A₂ + 2) (B₁ + B₂ + 2) :=
  isHilbertFrame_add_of_hasSum_dual hv hw hd.hasSum_right

private lemma lower_le_sq_upper {A₁ B₁ A₂ B₂ a₁ b₁ a₂ b₂ : ℝ} (hA₁ : 0 < A₁) (hAB₁ : A₁ ≤ B₁)
    (hA₂ : 0 < A₂) (hAB₂ : A₂ ≤ B₂) (ha₁ : 0 ≤ a₁) (hab₁ : a₁ ≤ b₁) (ha₂ : 0 ≤ a₂)
    (hab₂ : a₂ ≤ b₂) :
    A₁ * a₁ ^ 2 + A₂ * a₂ ^ 2 - 2 * Real.sqrt (B₁ * B₂) * b₁ * b₂ ≤
      (b₁ * Real.sqrt B₁ + b₂ * Real.sqrt B₂) ^ 2 := by
  have hB₁ : 0 ≤ B₁ := (hA₁.trans_le hAB₁).le
  have hB₂ : 0 ≤ B₂ := (hA₂.trans_le hAB₂).le
  have hb₁ : 0 ≤ b₁ := ha₁.trans hab₁
  have hb₂ : 0 ≤ b₂ := ha₂.trans hab₂
  have h1 : A₁ * a₁ ^ 2 ≤ B₁ * b₁ ^ 2 := by nlinarith [(sq_le_sq₀ ha₁ hb₁).mpr hab₁]
  have h2 : A₂ * a₂ ^ 2 ≤ B₂ * b₂ ^ 2 := by nlinarith [(sq_le_sq₀ ha₂ hb₂).mpr hab₂]
  have hsq : (b₁ * Real.sqrt B₁ + b₂ * Real.sqrt B₂) ^ 2 =
      B₁ * b₁ ^ 2 + B₂ * b₂ ^ 2 + 2 * Real.sqrt (B₁ * B₂) * b₁ * b₂ := by
    rw [add_pow_two, mul_pow, mul_pow, Real.sq_sqrt hB₁, Real.sq_sqrt hB₂, Real.sqrt_mul hB₁]
    ring
  have hcross_nn : 0 ≤ 2 * Real.sqrt (B₁ * B₂) * b₁ * b₂ := by positivity
  linarith

private lemma sqrt_tsum_inner_adjoint_le [CompleteSpace H] {v : ι → H} {A B : ℝ}
    (hv : InnerProductSpace.IsHilbertFrame 𝕜 v A B) (T : H →L[𝕜] H) (x : H) :
    Real.sqrt (∑' i, ‖⟪v i, T.adjoint x⟫_𝕜‖ ^ 2) ≤ Real.sqrt B * ‖T‖ * ‖x‖ := by
  have hB : 0 ≤ B :=
    ((InnerProductSpace.isHilbertFrame_iff.mp hv).1.trans_le
      (InnerProductSpace.isHilbertFrame_iff.mp hv).2.1).le
  have hadj : ‖T.adjoint x‖ ≤ ‖T‖ * ‖x‖ := by
    simpa [LinearIsometryEquiv.norm_map] using T.adjoint.le_opNorm x
  have hup : ∑' i, ‖⟪v i, T.adjoint x⟫_𝕜‖ ^ 2 ≤ (Real.sqrt B * ‖T‖ * ‖x‖) ^ 2 := by
    calc ∑' i, ‖⟪v i, T.adjoint x⟫_𝕜‖ ^ 2
        ≤ B * ‖T.adjoint x‖ ^ 2 :=
          ((InnerProductSpace.isHilbertFrame_iff.mp hv).2.2 (T.adjoint x)).2.2
      _ ≤ B * (‖T‖ * ‖x‖) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hadj 2) hB
      _ = Real.sqrt B ^ 2 * (‖T‖ * ‖x‖) ^ 2 := by rw [Real.sq_sqrt hB]
      _ = (Real.sqrt B * ‖T‖ * ‖x‖) ^ 2 := by ring
  exact (Real.sqrt_le_sqrt hup).trans_eq (Real.sqrt_sq (by positivity))

private lemma mul_sq_le_tsum_inner_adjoint [CompleteSpace H] {v : ι → H} {A B m : ℝ}
    (hv : InnerProductSpace.IsHilbertFrame 𝕜 v A B) (hm0 : 0 ≤ m) {T : H →L[𝕜] H}
    (hm : ∀ x : H, m * ‖x‖ ≤ ‖T.adjoint x‖) (x : H) :
    A * m ^ 2 * ‖x‖ ^ 2 ≤ ∑' i, ‖⟪v i, T.adjoint x⟫_𝕜‖ ^ 2 := by
  have hA := (InnerProductSpace.isHilbertFrame_iff.mp hv).1
  calc A * m ^ 2 * ‖x‖ ^ 2 = A * (m * ‖x‖) ^ 2 := by ring
    _ ≤ A * ‖T.adjoint x‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hm x) 2) hA.le
    _ ≤ ∑' i, ‖⟪v i, T.adjoint x⟫_𝕜‖ ^ 2 :=
        ((InnerProductSpace.isHilbertFrame_iff.mp hv).2.2 (T.adjoint x)).2.1

/-- **Operator-weighted frame sum**: if `v` and `w` are `(A₁, B₁)`- and `(A₂, B₂)`-Hilbert frames
in a complete nontrivial Hilbert space `H` and `T₁, T₂ : H →L[𝕜] H` satisfy
`m₁ * ‖x‖ ≤ ‖T₁.adjoint x‖`, `m₂ * ‖x‖ ≤ ‖T₂.adjoint x‖` with `0 ≤ m₁`, `0 ≤ m₂`, and
`2 * √(B₁ * B₂) * ‖T₁‖ * ‖T₂‖ < A₁ * m₁ ^ 2 + A₂ * m₂ ^ 2`, then `i ↦ T₁ (v i) + T₂ (w i)` is a
Hilbert frame with bounds `(A₁ * m₁ ^ 2 + A₂ * m₂ ^ 2 - 2 * √(B₁ * B₂) * ‖T₁‖ * ‖T₂‖,
(√B₁ * ‖T₁‖ + √B₂ * ‖T₂‖) ^ 2)`. -/
theorem isHilbertFrame_map_add_map [CompleteSpace H] [Nontrivial H] {v w : ι → H}
    {A₁ B₁ A₂ B₂ m₁ m₂ : ℝ} (hv : InnerProductSpace.IsHilbertFrame 𝕜 v A₁ B₁)
    (hw : InnerProductSpace.IsHilbertFrame 𝕜 w A₂ B₂)
    (T₁ T₂ : H →L[𝕜] H) (hm₁₀ : 0 ≤ m₁) (hm₂₀ : 0 ≤ m₂)
    (hm₁ : ∀ x : H, m₁ * ‖x‖ ≤ ‖T₁.adjoint x‖) (hm₂ : ∀ x : H, m₂ * ‖x‖ ≤ ‖T₂.adjoint x‖)
    (hcond : 2 * Real.sqrt (B₁ * B₂) * ‖T₁‖ * ‖T₂‖ < A₁ * m₁ ^ 2 + A₂ * m₂ ^ 2) :
    InnerProductSpace.IsHilbertFrame 𝕜 (fun i ↦ T₁ (v i) + T₂ (w i))
      (A₁ * m₁ ^ 2 + A₂ * m₂ ^ 2 - 2 * Real.sqrt (B₁ * B₂) * ‖T₁‖ * ‖T₂‖)
      ((Real.sqrt B₁ * ‖T₁‖ + Real.sqrt B₂ * ‖T₂‖) ^ 2) := by
  have hB₁ : 0 ≤ B₁ :=
    ((InnerProductSpace.isHilbertFrame_iff.mp hv).1.trans_le
      (InnerProductSpace.isHilbertFrame_iff.mp hv).2.1).le
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H)
  have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
  have hm₁_le : m₁ ≤ ‖T₁‖ := le_of_mul_le_mul_right
    ((hm₁ x₀).trans ((T₁.adjoint.le_opNorm x₀).trans_eq (by rw [LinearIsometryEquiv.norm_map])))
    hx₀_pos
  have hm₂_le : m₂ ≤ ‖T₂‖ := le_of_mul_le_mul_right
    ((hm₂ x₀).trans ((T₂.adjoint.le_opNorm x₀).trans_eq (by rw [LinearIsometryEquiv.norm_map])))
    hx₀_pos
  have hlow_le_hi :
      A₁ * m₁ ^ 2 + A₂ * m₂ ^ 2 - 2 * Real.sqrt (B₁ * B₂) * ‖T₁‖ * ‖T₂‖ ≤
        (Real.sqrt B₁ * ‖T₁‖ + Real.sqrt B₂ * ‖T₂‖) ^ 2 := by
    simpa only [mul_comm ‖T₁‖, mul_comm ‖T₂‖] using lower_le_sq_upper
      (InnerProductSpace.isHilbertFrame_iff.mp hv).1
      (InnerProductSpace.isHilbertFrame_iff.mp hv).2.1
      (InnerProductSpace.isHilbertFrame_iff.mp hw).1
      (InnerProductSpace.isHilbertFrame_iff.mp hw).2.1 hm₁₀ hm₁_le hm₂₀ hm₂_le
  refine InnerProductSpace.isHilbertFrame_iff.mpr ⟨sub_pos.mpr hcond, hlow_le_hi, fun x ↦ ?_⟩
  obtain ⟨hsum, hlow_tsum, hhi_tsum⟩ := tsum_norm_add_sq_bounds
    ((InnerProductSpace.isHilbertFrame_iff.mp hv).2.2 (T₁.adjoint x)).1
    ((InnerProductSpace.isHilbertFrame_iff.mp hw).2.2 (T₂.adjoint x)).1
  have hinner_eq : ∀ i : ι, ⟪T₁ (v i) + T₂ (w i), x⟫_𝕜 =
      ⟪v i, T₁.adjoint x⟫_𝕜 + ⟪w i, T₂.adjoint x⟫_𝕜 := fun i ↦ by
    rw [inner_add_left, ← T₁.adjoint_inner_right, ← T₂.adjoint_inner_right]
  simp_rw [hinner_eq]
  have hSA_rt := sqrt_tsum_inner_adjoint_le hv T₁ x
  have hSB_rt := sqrt_tsum_inner_adjoint_le hw T₂ x
  refine ⟨hsum, ?_, ?_⟩
  · have hprod_le : Real.sqrt (∑' i, ‖⟪v i, T₁.adjoint x⟫_𝕜‖ ^ 2) *
        Real.sqrt (∑' i, ‖⟪w i, T₂.adjoint x⟫_𝕜‖ ^ 2) ≤
        Real.sqrt (B₁ * B₂) * ‖T₁‖ * ‖T₂‖ * ‖x‖ ^ 2 :=
      (mul_le_mul hSA_rt hSB_rt (Real.sqrt_nonneg _) (by positivity)).trans_eq
        (by rw [Real.sqrt_mul hB₁]; ring)
    nlinarith [mul_sq_le_tsum_inner_adjoint hv hm₁₀ hm₁ x,
      mul_sq_le_tsum_inner_adjoint hw hm₂₀ hm₂ x]
  · calc ∑' i, ‖⟪v i, T₁.adjoint x⟫_𝕜 + ⟪w i, T₂.adjoint x⟫_𝕜‖ ^ 2
        ≤ (Real.sqrt (∑' i, ‖⟪v i, T₁.adjoint x⟫_𝕜‖ ^ 2) +
            Real.sqrt (∑' i, ‖⟪w i, T₂.adjoint x⟫_𝕜‖ ^ 2)) ^ 2 := hhi_tsum
      _ ≤ (Real.sqrt B₁ * ‖T₁‖ * ‖x‖ + Real.sqrt B₂ * ‖T₂‖ * ‖x‖) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (add_le_add hSA_rt hSB_rt) 2
      _ = (Real.sqrt B₁ * ‖T₁‖ + Real.sqrt B₂ * ‖T₂‖) ^ 2 * ‖x‖ ^ 2 := by ring

private lemma smul_frame_tsum_bounds [Nonempty ι] {v : ι → H} {A B : ℝ}
    (hv : InnerProductSpace.IsHilbertFrame 𝕜 v A B) (α : ι → 𝕜)
    (hα : BddAbove (Set.range fun i ↦ ‖α i‖)) (x : H) :
    Summable (fun i ↦ ‖conj (α i) * ⟪v i, x⟫_𝕜‖ ^ 2) ∧
      sInf (Set.range fun i ↦ ‖α i‖) ^ 2 * A * ‖x‖ ^ 2 ≤
        ∑' i, ‖conj (α i) * ⟪v i, x⟫_𝕜‖ ^ 2 ∧
      ∑' i, ‖conj (α i) * ⟪v i, x⟫_𝕜‖ ^ 2 ≤
        sSup (Set.range fun i ↦ ‖α i‖) ^ 2 * B * ‖x‖ ^ 2 ∧
      Real.sqrt (∑' i, ‖conj (α i) * ⟪v i, x⟫_𝕜‖ ^ 2) ≤
        sSup (Set.range fun i ↦ ‖α i‖) * Real.sqrt B * ‖x‖ := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  set c_inf := sInf (Set.range fun i ↦ ‖α i‖)
  set c_sup := sSup (Set.range fun i ↦ ‖α i‖)
  have hB : 0 ≤ B :=
    ((InnerProductSpace.isHilbertFrame_iff.mp hv).1.trans_le
      (InnerProductSpace.isHilbertFrame_iff.mp hv).2.1).le
  have hbb : BddBelow (Set.range fun i ↦ ‖α i‖) := ⟨0, by rintro _ ⟨i, rfl⟩; exact norm_nonneg _⟩
  have hinf_nn : 0 ≤ c_inf := le_csInf ⟨‖α i₀‖, i₀, rfl⟩ fun _ ⟨i, hi⟩ ↦ hi ▸ norm_nonneg _
  have hpt : ∀ i : ι, c_inf ≤ ‖α i‖ ∧ ‖α i‖ ≤ c_sup := fun i ↦
    ⟨csInf_le hbb ⟨i, rfl⟩, le_csSup hα ⟨i, rfl⟩⟩
  have hsup_nn : 0 ≤ c_sup := hinf_nn.trans ((hpt i₀).1.trans (hpt i₀).2)
  have hx := (InnerProductSpace.isHilbertFrame_iff.mp hv).2.2 x
  have hsum : Summable (fun i ↦ ‖conj (α i) * ⟪v i, x⟫_𝕜‖ ^ 2) :=
    (hx.1.mul_left (c_sup ^ 2)).of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun i ↦ by
      simp only [norm_mul, RCLike.norm_conj, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hpt i).2 2) (sq_nonneg _)
  have hlo : c_inf ^ 2 * A * ‖x‖ ^ 2 ≤ ∑' i, ‖conj (α i) * ⟪v i, x⟫_𝕜‖ ^ 2 := by
    have hts := (hx.1.mul_left (c_inf ^ 2)).tsum_le_tsum (fun i ↦ by
      simp only [norm_mul, RCLike.norm_conj, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hinf_nn (hpt i).1 2) (sq_nonneg _)) hsum
    rw [tsum_mul_left] at hts; nlinarith [sq_nonneg c_inf, hx.2.1]
  have hhi : ∑' i, ‖conj (α i) * ⟪v i, x⟫_𝕜‖ ^ 2 ≤ c_sup ^ 2 * B * ‖x‖ ^ 2 := by
    have hts := hsum.tsum_le_tsum (fun i ↦ by
      simp only [norm_mul, RCLike.norm_conj, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hpt i).2 2) (sq_nonneg _)) (hx.1.mul_left (c_sup ^ 2))
    rw [tsum_mul_left] at hts; nlinarith [sq_nonneg c_sup, hx.2.2]
  have hrt : Real.sqrt (∑' i, ‖conj (α i) * ⟪v i, x⟫_𝕜‖ ^ 2) ≤ c_sup * Real.sqrt B * ‖x‖ := by
    have hup : ∑' i, ‖conj (α i) * ⟪v i, x⟫_𝕜‖ ^ 2 ≤ (c_sup * Real.sqrt B * ‖x‖) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hB]; exact hhi
    exact (Real.sqrt_le_sqrt hup).trans_eq (Real.sqrt_sq (by positivity))
  exact ⟨hsum, hlo, hhi, hrt⟩

/-- **Index-dependent scalar-weighted frame sum**: for two Hilbert frames `v` and `w` on a
nonempty index type `ι` and bounded scalar weights `α, β : ι → 𝕜`, setting `α_inf := sInf ...`,
`α_sup := sSup ...`, `β_inf := sInf ...`, `β_sup := sSup ...`, if
`2 * α_sup * β_sup * √(B₁ * B₂) < α_inf ^ 2 * A₁ + β_inf ^ 2 * A₂`, then `i ↦ α i • v i + β i • w i`
is a Hilbert frame with lower bound
`α_inf ^ 2 * A₁ + β_inf ^ 2 * A₂ - 2 * α_sup * β_sup * √(B₁ * B₂)` and upper bound
`(α_sup * √B₁ + β_sup * √B₂) ^ 2`. -/
theorem isHilbertFrame_smul_add_smul [Nonempty ι] {v w : ι → H} {A₁ B₁ A₂ B₂ : ℝ}
    (hv : InnerProductSpace.IsHilbertFrame 𝕜 v A₁ B₁)
    (hw : InnerProductSpace.IsHilbertFrame 𝕜 w A₂ B₂) (α β : ι → 𝕜)
    (hα : BddAbove (Set.range fun i ↦ ‖α i‖)) (hβ : BddAbove (Set.range fun i ↦ ‖β i‖))
    (hcond : 2 * sSup (Set.range fun i ↦ ‖α i‖) * sSup (Set.range fun i ↦ ‖β i‖) *
        Real.sqrt (B₁ * B₂) <
      sInf (Set.range fun i ↦ ‖α i‖) ^ 2 * A₁ + sInf (Set.range fun i ↦ ‖β i‖) ^ 2 * A₂) :
    InnerProductSpace.IsHilbertFrame 𝕜 (fun i ↦ α i • v i + β i • w i)
      (sInf (Set.range fun i ↦ ‖α i‖) ^ 2 * A₁ + sInf (Set.range fun i ↦ ‖β i‖) ^ 2 * A₂ -
        2 * sSup (Set.range fun i ↦ ‖α i‖) * sSup (Set.range fun i ↦ ‖β i‖) *
          Real.sqrt (B₁ * B₂))
      ((sSup (Set.range fun i ↦ ‖α i‖) * Real.sqrt B₁ +
        sSup (Set.range fun i ↦ ‖β i‖) * Real.sqrt B₂) ^ 2) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  set α_inf := sInf (Set.range fun i ↦ ‖α i‖)
  set α_sup := sSup (Set.range fun i ↦ ‖α i‖)
  set β_inf := sInf (Set.range fun i ↦ ‖β i‖)
  set β_sup := sSup (Set.range fun i ↦ ‖β i‖)
  have hB₁ : 0 ≤ B₁ :=
    ((InnerProductSpace.isHilbertFrame_iff.mp hv).1.trans_le
      (InnerProductSpace.isHilbertFrame_iff.mp hv).2.1).le
  have hα_inf_nn : 0 ≤ α_inf := le_csInf ⟨‖α i₀‖, i₀, rfl⟩ fun _ ⟨i, hi⟩ ↦ hi ▸ norm_nonneg _
  have hβ_inf_nn : 0 ≤ β_inf := le_csInf ⟨‖β i₀‖, i₀, rfl⟩ fun _ ⟨i, hi⟩ ↦ hi ▸ norm_nonneg _
  have hα_bb : BddBelow (Set.range fun i ↦ ‖α i‖) := ⟨0, by rintro _ ⟨i, rfl⟩; exact norm_nonneg _⟩
  have hβ_bb : BddBelow (Set.range fun i ↦ ‖β i‖) := ⟨0, by rintro _ ⟨i, rfl⟩; exact norm_nonneg _⟩
  have hα_le : α_inf ≤ α_sup := (csInf_le hα_bb ⟨i₀, rfl⟩).trans (le_csSup hα ⟨i₀, rfl⟩)
  have hβ_le : β_inf ≤ β_sup := (csInf_le hβ_bb ⟨i₀, rfl⟩).trans (le_csSup hβ ⟨i₀, rfl⟩)
  have hlow_le_hi :
      α_inf ^ 2 * A₁ + β_inf ^ 2 * A₂ - 2 * α_sup * β_sup * Real.sqrt (B₁ * B₂) ≤
        (α_sup * Real.sqrt B₁ + β_sup * Real.sqrt B₂) ^ 2 := by
    convert lower_le_sq_upper (InnerProductSpace.isHilbertFrame_iff.mp hv).1
      (InnerProductSpace.isHilbertFrame_iff.mp hv).2.1
      (InnerProductSpace.isHilbertFrame_iff.mp hw).1
      (InnerProductSpace.isHilbertFrame_iff.mp hw).2.1 hα_inf_nn hα_le hβ_inf_nn
      hβ_le using 1; ring
  refine InnerProductSpace.isHilbertFrame_iff.mpr ⟨sub_pos.mpr hcond, hlow_le_hi, fun x ↦ ?_⟩
  obtain ⟨ha_sum, ha_lo, _, ha_rt⟩ := smul_frame_tsum_bounds hv α hα x
  obtain ⟨hb_sum, hb_lo, _, hb_rt⟩ := smul_frame_tsum_bounds hw β hβ x
  obtain ⟨hsum, hlow_tsum, hhi_tsum⟩ := tsum_norm_add_sq_bounds ha_sum hb_sum
  have hinner_eq : ∀ i : ι, ⟪α i • v i + β i • w i, x⟫_𝕜 =
      conj (α i) * ⟪v i, x⟫_𝕜 + conj (β i) * ⟪w i, x⟫_𝕜 := fun i ↦ by
    simp only [inner_add_left, inner_smul_left]
  simp_rw [hinner_eq]
  have hα_sup_nn : 0 ≤ α_sup := hα_inf_nn.trans hα_le
  refine ⟨hsum, ?_, ?_⟩
  · have hprod_le : Real.sqrt (∑' i, ‖conj (α i) * ⟪v i, x⟫_𝕜‖ ^ 2) *
        Real.sqrt (∑' i, ‖conj (β i) * ⟪w i, x⟫_𝕜‖ ^ 2) ≤
        α_sup * β_sup * Real.sqrt (B₁ * B₂) * ‖x‖ ^ 2 :=
      (mul_le_mul ha_rt hb_rt (Real.sqrt_nonneg _) (by positivity)).trans_eq
        (by rw [Real.sqrt_mul hB₁]; ring)
    nlinarith [ha_lo, hb_lo]
  · calc ∑' i, ‖conj (α i) * ⟪v i, x⟫_𝕜 + conj (β i) * ⟪w i, x⟫_𝕜‖ ^ 2
        ≤ (Real.sqrt (∑' i, ‖conj (α i) * ⟪v i, x⟫_𝕜‖ ^ 2) +
            Real.sqrt (∑' i, ‖conj (β i) * ⟪w i, x⟫_𝕜‖ ^ 2)) ^ 2 := hhi_tsum
      _ ≤ (α_sup * Real.sqrt B₁ * ‖x‖ + β_sup * Real.sqrt B₂ * ‖x‖) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (add_le_add ha_rt hb_rt) 2
      _ = (α_sup * Real.sqrt B₁ + β_sup * Real.sqrt B₂) ^ 2 * ‖x‖ ^ 2 := by ring

end FrameSumBounds

section FiniteDimWitnesses

/-- Sum of `anisoComplexFinTwo` and `anisoDualComplexFinTwo` is a `(13 / 4, 7)`-Hilbert frame. -/
theorem isHilbertFrame_anisoComplexFinTwo_add_dual :
    InnerProductSpace.IsHilbertFrame ℂ
      (fun i ↦ InnerProductSpace.anisoComplexFinTwo i + InnerProductSpace.anisoDualComplexFinTwo i)
      (1 + (1 / 4) + 2) (4 + 1 + 2) :=
  isHilbertFrame_add_of_hasSum_dual InnerProductSpace.isHilbertFrame_anisoComplexFinTwo
    InnerProductSpace.isHilbertFrame_anisoDualComplexFinTwo
    InnerProductSpace.hasSum_anisoComplexFinTwo_dual

/-- **Sharpness witness for `0 ≤ m₁` in `isHilbertFrame_map_add_map`**: on
`EuclideanSpace ℂ (Fin 2)` with `T₁ = 0`, `T₂ = 1`, `v = w = EuclideanSpace.basisFun (Fin 2) ℂ`,
`m₁ = -2 < 0`, and `m₂ = 1`, every hypothesis of `isHilbertFrame_map_add_map` except `0 ≤ m₁`
holds, yet the target `(5, 1)`-frame conclusion fails. -/
theorem exists_neg_lower_bound_witness_map_add_map :
    let v : Fin 2 → EuclideanSpace ℂ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℂ
    let T₁ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := 0
    let T₂ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := 1
    let m₁ : ℝ := -2
    let m₂ : ℝ := 1
    (InnerProductSpace.IsHilbertFrame ℂ v 1 1 ∧ m₁ < 0 ∧
      (∀ x, m₁ * ‖x‖ ≤ ‖T₁.adjoint x‖) ∧ (∀ x, m₂ * ‖x‖ ≤ ‖T₂.adjoint x‖) ∧
      2 * Real.sqrt (1 * 1) * ‖T₁‖ * ‖T₂‖ < 1 * m₁ ^ 2 + 1 * m₂ ^ 2) ∧
      ¬ InnerProductSpace.IsHilbertFrame ℂ (fun i ↦ T₁ (v i) + T₂ (v i))
        (1 * m₁ ^ 2 + 1 * m₂ ^ 2 - 2 * Real.sqrt (1 * 1) * ‖T₁‖ * ‖T₂‖)
        ((Real.sqrt 1 * ‖T₁‖ + Real.sqrt 1 * ‖T₂‖) ^ 2) := by
  intro v T₁ T₂ m₁ m₂
  have hv : InnerProductSpace.IsHilbertFrame ℂ v 1 1 :=
    FiniteFrame.hasBounds_iff_isHilbertFrame.mp
      (FiniteFrame.isParseval_orthonormalBasis (EuclideanSpace.basisFun (Fin 2) ℂ)).hasBounds
  refine ⟨⟨hv, by norm_num [m₁], fun x ↦ ?_, fun x ↦ ?_, ?_⟩, fun hf ↦ ?_⟩
  · simp only [T₁, map_zero, zero_apply, norm_zero, m₁]; nlinarith [norm_nonneg x]
  · simp only [T₂, ContinuousLinearMap.adjoint_one, one_apply_eq_self, m₂, one_mul, le_rfl]
  · simp [T₁, T₂, m₁, m₂]; norm_num
  · have hle := (InnerProductSpace.isHilbertFrame_iff.mp hf).2.1
    simp [T₁, T₂, m₁, m₂] at hle

/-- **Sharpness witness at `k = 3` for `isHilbertFrame_sum_smul`**: on `EuclideanSpace ℂ (Fin 2)`
with `v i = EuclideanSpace.basisFun (Fin 2) ℂ`, `A = B = 1`, `c = ![1, 2, -3]`, and `j = 0`, the
single-index bound holds (`10 < 14`), yet `∑ i : Fin 3, c i • v i x = 0` fails to be a frame. -/
theorem exists_counterexample_sum_smul_finThree :
    let v : Fin 3 → Fin 2 → EuclideanSpace ℂ (Fin 2) :=
      fun _ ↦ EuclideanSpace.basisFun (Fin 2) ℂ
    let c : Fin 3 → ℂ := ![1, 2, -3]
    let A : Fin 3 → ℝ := fun _ ↦ 1
    let B : Fin 3 → ℝ := fun _ ↦ 1
    (∀ i, InnerProductSpace.IsHilbertFrame ℂ (v i) (A i) (B i)) ∧ (∀ i, c i ≠ 0) ∧
      2 * Real.sqrt (B 0) * (∑ i ∈ Finset.univ.erase 0, ‖c i‖ * Real.sqrt (B i)) <
        ‖c 0‖ * A 0 + ∑ i ∈ Finset.univ.erase 0, (‖c i‖ ^ 2 / ‖c 0‖) * A i ∧
      ∀ A' B' : ℝ, ¬ InnerProductSpace.IsHilbertFrame ℂ (fun x ↦ ∑ i : Fin 3, c i • v i x) A' B' :=
  by
  intro v c A B
  have hv : ∀ i, InnerProductSpace.IsHilbertFrame ℂ (v i) (A i) (B i) := fun _ ↦
    FiniteFrame.hasBounds_iff_isHilbertFrame.mp
      (FiniteFrame.isParseval_orthonormalBasis (EuclideanSpace.basisFun (Fin 2) ℂ)).hasBounds
  refine ⟨hv, fun i ↦ by fin_cases i <;> norm_num [c], ?_, fun A' B' hf ↦ ?_⟩
  · have her : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
    have hsum1 : ∑ i ∈ Finset.univ.erase (0 : Fin 3), ‖c i‖ * Real.sqrt (B i) = 5 := by
      rw [her, Finset.sum_pair (by decide)]; simp [c, B]; norm_num
    have hsum2 : ∑ i ∈ Finset.univ.erase (0 : Fin 3), (‖c i‖ ^ 2 / ‖c 0‖) * A i = 13 := by
      rw [her, Finset.sum_pair (by decide)]; simp [c, A]; norm_num
    rw [hsum1, hsum2]; simp [A, B, c]; norm_num
  · have hzero : ∀ x : Fin 2, ∑ i : Fin 3, c i • v i x = 0 := fun x ↦ by
      rw [Fin.sum_univ_three, ← add_smul, ← add_smul]
      rw [show c 0 + c 1 + c 2 = 0 by simp [c]; norm_num, zero_smul]
    let e₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
    have he₀_eq : e₀ = 0 := hf.eq_zero_of_forall_inner_eq_zero fun x ↦ by
      rw [hzero x, inner_zero_left]
    exact one_ne_zero (congrArg (fun z : EuclideanSpace ℂ (Fin 2) ↦ z 0) he₀_eq)

end FiniteDimWitnesses

end WeylHeisenberg

end Papers.arxiv_2306_09493

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taehyeong Kim, "On a Kurzweil type theorem
   via ubiquity", arXiv:2306.00847v2 (v1: 2023-06-01), https://arxiv.org/abs/2306.00847, DOI:
   https://doi.org/10.4064/aa230609-27-1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Papers.arxiv_2306_00847.Basic
public import Papers.arxiv_2306_00847.Counterparts
public import Papers.arxiv_2306_00847.ExactMain
public import Papers.arxiv_2306_00847.HausdorffCantelli
public import Papers.arxiv_2306_00847.LocalUbiquityDivergence
public import Papers.arxiv_2306_00847.ReturnUbiquity
public import Papers.arxiv_2306_00847.ScaleShiftCounterexamples
public import Papers.arxiv_2306_00847.TransferenceAndWeyl
public import Papers.arxiv_2306_00847.TransferencePrinciple
public import Papers.arxiv_2306_00847.UbiquityAndMain

/-!
# Main Theorems and Corollaries for `arXiv:2306.00847v2`

Formalizes the main theorems and corollaries of Section 1 and Section 4 of Taehyeong Kim,
*On a Kurzweil type theorem via ubiquity* (`arXiv:2306.00847v2`), and re-exports Section 4
return-sequence local ubiquity (`ReturnUbiquity.lean`) and sparse-scale shift counterexamples
(`ScaleShiftCounterexamples.lean`):

- `localUbiquity_of_returnSet_infinite` (`\label{LUb}`, via `ReturnUbiquity.lean`): local ubiquity
  of `{A q mod 1}` on `(ℝ ⧸ ℤ)ᵐ` along the `ε`-return sequence `L(ε) = {ℓ_i}`.
- `kurzweil_nonSingular_hausdorffMeasure_eq_of_not_summable_upperScale`,
  `kurzweil_nonSingular_hausdorffMeasure_eq_of_not_summable_realUpperScale`,
  `kurzweil_nonSingular_hausdorffMeasure_eq_of_doubling`,
  `kurzweil_nonSingular_hausdorffMeasure_eq_of_dense_returnSet`:
  `μH[s] (psiApproximableSet A ψ) = μH[s] ([0, 1]^m)` under divergence along `L(ε)`.
- `volume_badApproxSetDelta_eq_zero_of_isNonSingularMatrix`,
  `volume_badApproxSet_eq_zero_of_isNonSingularMatrix`: `volume (Bad_A(δ)) = 0`
  and `volume (Bad_A) = 0` for non-singular `A`.
- `kurzweil_badlyApproximable_hausdorff_zero_one_law` and
  `kurzweil_lebesgue_zero_one_law`: Hausdorff and Lebesgue zero–one laws.
- `counterpart_badApproxSetDelta_full_volume`, `counterpart_badApproxSet_full_volume`: full
  Lebesgue measure of `Bad_A(δ)` and `Bad_A` when `∑ γ_k < ∞`.
- `sparse_scale_shift_counterexample` and `actual_matrix_scale_shift_counterexample` (via
  `ScaleShiftCounterexamples.lean`): counterexamples to the unguarded `2^{ℓ_i} ↦ u_i` scale shift
  in `main.tex:738–740` (while Theorem 1.3 holds unconditionally via `ExactMain.lean`).

## Source correspondence

- `main.tex`: `\label{thm_Kur}` (lines 434–443), `\label{thm_main}`
  (lines 472–477, 731–741), `\label{cor_bad}` (lines 481–483), `\label{cor_zero-one}`
  (lines 493–508), `\label{thm_counter}` (lines 526–532, 787–789), and `\label{LUb}`
  (lines 698–729).

## Formalization notes

The `2^{ℓ_i} ↦ u_i` scale-shift proof step for `0 < ε < 1` on sparse return sequences in
`main.tex:738–740` is analyzed in `ScaleShiftCounterexamples.lean`
(`sparse_scale_shift_counterexample` and `actual_matrix_scale_shift_counterexample`), while
Theorem 1.3 itself holds unconditionally via `ExactMain.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2306_00847

open scoped ENNReal Matrix NNReal Topology
open Filter Function MeasureTheory Set

noncomputable section

section MainTheoremHelpers

private lemma norm_le_nat_mem_piFinset {n : ℕ} {q : Fin n → ℤ} {N : ℕ}
    (hq : ‖q‖ ≤ (N : ℝ)) :
    q ∈ Fintype.piFinset (fun _ : Fin n ↦ Finset.Icc (-(N : ℤ)) N) := by
  simp only [Fintype.mem_piFinset, Finset.mem_Icc]
  intro j
  rw [← abs_le]
  have hj : ‖q j‖ ≤ (N : ℝ) := (norm_le_pi_norm q j).trans hq
  rw [Int.norm_eq_abs, ← Int.cast_abs, ← Int.cast_natCast] at hj
  exact_mod_cast hj

private lemma returnUbiquityConst_pos {m n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    0 < returnUbiquityConst m n ε := by
  rw [returnUbiquityConst_apply]
  positivity

private lemma returnUbiquityFn_pos {m n : ℕ} {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) :
    0 < returnUbiquityFn m n ε r := by
  rw [returnUbiquityFn_apply]
  exact mul_pos (returnUbiquityConst_pos hε) (Real.rpow_pos_of_pos hr _)

private lemma returnUbiquityFn_antitoneOn {m n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    AntitoneOn (returnUbiquityFn m n ε) (Set.Ioi 0) := by
  intro a ha b hb hab
  rw [returnUbiquityFn_apply, returnUbiquityFn_apply]
  refine mul_le_mul_of_nonneg_left ?_ (returnUbiquityConst_pos hε).le
  refine Real.rpow_le_rpow_of_nonpos ha hab ?_
  rw [neg_div, neg_nonpos]
  positivity

private lemma returnUbiquityFn_eval_realScale {m n : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε : 0 < ε)
    (ℓ : ℕ) :
    returnUbiquityFn m n ε ((1 / 2) * (ε ^ (-(m : ℝ)) + 1) * (2 : ℝ) ^ ℓ) =
      (1 / 2) * (ε ^ (-(m : ℝ)) + 1) * ε *
        (2 : ℝ) ^ (-(n : ℝ) / (m : ℝ) * (ℓ : ℝ)) := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let α : ℝ := (1 / 2) * (ε ^ (-(m : ℝ)) + 1)
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  rw [returnUbiquityFn_apply, returnUbiquityConst_apply]
  change (ε * α ^ (1 + (n : ℝ) / (m : ℝ))) * (α * (2 : ℝ) ^ ℓ) ^ (-(n : ℝ) / (m : ℝ)) =
    α * ε * (2 : ℝ) ^ (-(n : ℝ) / (m : ℝ) * (ℓ : ℝ))
  rw [Real.mul_rpow hα_pos.le (by positivity), ← Real.rpow_natCast (2 : ℝ) ℓ,
    ← Real.rpow_mul zero_le_two, mul_comm (ℓ : ℝ),
    ← mul_assoc (ε * α ^ (1 + (n : ℝ) / (m : ℝ))),
    mul_assoc ε, ← Real.rpow_add hα_pos]
  have hexp : 1 + (n : ℝ) / (m : ℝ) + -(n : ℝ) / (m : ℝ) = 1 := by
    field_simp [hmR.ne']; ring
  rw [hexp, Real.rpow_one, mul_comm ε α]

private lemma realUpperScale_gt_two {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {ε : ℝ} (hε : 0 < ε) (hinf : (returnSet A ε).Infinite) {i : ℕ} (hi : 1 ≤ i) :
    2 < (1 / 2) * (ε ^ (-(m : ℝ)) + 1) * (2 : ℝ) ^ (returnSeq A ε i) := by
  have hret_ge : 2 ≤ returnSeq A ε i := by
    have := returnSeq_ge_succ hinf i; omega
  have hpow_ge : (4 : ℝ) ≤ (2 : ℝ) ^ (returnSeq A ε i) := by
    have h1 : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ (returnSeq A ε i) := pow_le_pow_right₀ one_le_two hret_ge
    linarith
  have hhalf : (1 / 2 : ℝ) < (1 / 2) * (ε ^ (-(m : ℝ)) + 1) := by
    have : 0 < ε ^ (-(m : ℝ)) := Real.rpow_pos_of_pos hε _
    linarith
  nlinarith

private lemma one_le_returnUpperSeq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {ε : ℝ} (hε : 0 < ε) (hinf : (returnSet A ε).Infinite) (i : ℕ) :
    1 ≤ returnUpperSeq A ε i := by
  rw [returnUpperSeq_apply, Nat.one_le_floor_iff]
  have hret1 : 1 ≤ returnSeq A ε i := one_le_returnSeq hinf i
  have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ (returnSeq A ε i) := by
    have h1 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (returnSeq A ε i) := pow_le_pow_right₀ one_le_two hret1
    linarith
  have hhalf : (1 / 2 : ℝ) < (1 / 2) * (ε ^ (-(m : ℝ)) + 1) := by
    have : 0 < ε ^ (-(m : ℝ)) := Real.rpow_pos_of_pos hε _
    linarith
  nlinarith

private lemma returnUpperSeq_ge_half_realScale {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {ε : ℝ} (hε : 0 < ε) (hinf : (returnSet A ε).Infinite) {i : ℕ} (hi : 1 ≤ i) :
    (1 / 2) * ((1 / 2) * (ε ^ (-(m : ℝ)) + 1) * (2 : ℝ) ^ (returnSeq A ε i)) ≤
      (returnUpperSeq A ε i : ℝ) := by
  let U : ℝ := (1 / 2) * (ε ^ (-(m : ℝ)) + 1) * (2 : ℝ) ^ (returnSeq A ε i)
  have hU_gt : 2 < U := realUpperScale_gt_two A hε hinf hi
  have hfl : U - 1 < (⌊U⌋₊ : ℝ) := Nat.sub_one_lt_floor U
  change U - 1 < (returnUpperSeq A ε i : ℝ) at hfl
  dsimp only [U] at hU_gt hfl
  linarith

private lemma returnUpperSeq_le_realScale {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {ε : ℝ} (hε : 0 < ε) (i : ℕ) :
    (returnUpperSeq A ε i : ℝ) ≤
      (1 / 2) * (ε ^ (-(m : ℝ)) + 1) * (2 : ℝ) ^ (returnSeq A ε i) :=
  Nat.floor_le (by positivity)

private lemma returnUbiquityFn_upper_bound {m n : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε : 0 < ε)
    {A : Matrix (Fin m) (Fin n) ℝ} (hinf : (returnSet A ε).Infinite) {i : ℕ} (hi : 1 ≤ i) :
    returnUbiquityFn m n ε (returnUpperSeq A ε i) ≤
      ((2 : ℝ) ^ ((n : ℝ) / (m : ℝ)) *
        ((1 / 2) * (ε ^ (-(m : ℝ)) + 1) * ε)) *
        (2 : ℝ) ^ (-(n : ℝ) / (m : ℝ) * (returnSeq A ε i : ℝ)) := by
  let α : ℝ := (1 / 2) * (ε ^ (-(m : ℝ)) + 1)
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have hu_pos : 0 < (returnUpperSeq A ε i : ℝ) :=
    Nat.cast_pos.mpr (one_le_returnUpperSeq A hε hinf i)
  have hu_ge : (1 / 2) * (α * (2 : ℝ) ^ (returnSeq A ε i)) ≤ (returnUpperSeq A ε i : ℝ) :=
    returnUpperSeq_ge_half_realScale A hε hinf hi
  have hanti := returnUbiquityFn_antitoneOn (m := m) (n := n) hε
    (mul_pos (by norm_num) (mul_pos hα_pos (by positivity))) hu_pos hu_ge
  refine hanti.trans_eq ?_
  have h1 : returnUbiquityFn m n ε ((1 / 2) * (α * (2 : ℝ) ^ (returnSeq A ε i))) =
      ((1 / 2 : ℝ)) ^ (-(n : ℝ) / (m : ℝ)) *
        returnUbiquityFn m n ε (α * (2 : ℝ) ^ (returnSeq A ε i)) := by
    rw [returnUbiquityFn_apply, returnUbiquityFn_apply,
      Real.mul_rpow (by norm_num) (mul_pos hα_pos (by positivity)).le]
    ring
  rw [h1, returnUbiquityFn_eval_realScale hm hε (returnSeq A ε i)]
  have h2 : ((1 / 2 : ℝ)) ^ (-(n : ℝ) / (m : ℝ)) = (2 : ℝ) ^ ((n : ℝ) / (m : ℝ)) := by
    rw [neg_div, Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num), inv_div, div_one]
  rw [h2]; ring

end MainTheoremHelpers

/-! ### Section 1 & Section 4: Main Theorem and Corollaries -/

/-- **Main theorem (`\label{thm_main}`, upper-scale divergence form)**:
for any `A ∈ M_{m,n}(ℝ)` (`m, n ≥ 1`) with infinite `ε`-return set `L(ε) = {ℓ_i}` (`ε > 0`), any
decreasing positive weight `ψ`, and `0 ≤ s ≤ m`, if
`∑_{i=0}^∞ 2^(ℓ_i n) ψ(u_i)^s = ∞` where `u_i = ⌊(1/2)(ε^(-m) + 1) 2^(ℓ_i)⌋₊`, then
`μH[s] (psiApproximableSet A ψ) = μH[s] ([0, 1]^m)`. -/
theorem kurzweil_nonSingular_hausdorffMeasure_eq_of_not_summable_upperScale
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (A : Matrix (Fin m) (Fin n) ℝ)
    {ε : ℝ} (hε : 0 < ε) (hinf : (returnSet A ε).Infinite)
    {ψ : ℝ → ℝ} (hψ : IsDecreasingWeight ψ) {s : ℝ} (hs₀ : 0 ≤ s) (hsm : s ≤ (m : ℝ))
    (hnot_sum : ¬Summable (fun i : ℕ ↦
      (2 : ℝ) ^ ((returnSeq A ε i : ℝ) * (n : ℝ)) * (ψ (returnUpperSeq A ε i)) ^ s)) :
    μH[s] (psiApproximableSet A ψ) =
      μH[s] (Set.pi Set.univ fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1) := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  obtain ⟨c₁, _, _, hub, hreg⟩ := localUbiquity_of_returnSet_infinite hm hn A hε hinf
  let α : ℝ := (1 / 2) * (ε ^ (-(m : ℝ)) + 1)
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  let c₂' : ℝ := (2 : ℝ) ^ ((n : ℝ) / (m : ℝ)) * (α * ε)
  have hc₂'_pos : 0 < c₂' := by dsimp only [c₂']; positivity
  have hnot_sum_ub : ¬Summable (fun i : ℕ ↦
      (ψ (returnUpperSeq A ε i)) ^ s /
        (returnUbiquityFn m n ε (returnUpperSeq A ε i)) ^ m) := by
    intro hsum
    have hcomp : ∀ i ≥ 1,
        ((c₂') ^ m)⁻¹ *
            ((2 : ℝ) ^ ((returnSeq A ε i : ℝ) * (n : ℝ)) * (ψ (returnUpperSeq A ε i)) ^ s) ≤
          (ψ (returnUpperSeq A ε i)) ^ s /
            (returnUbiquityFn m n ε (returnUpperSeq A ε i)) ^ m := by
      intro i hi
      have hρ_pos : 0 < returnUbiquityFn m n ε (returnUpperSeq A ε i) :=
        returnUbiquityFn_pos hε (Nat.cast_pos.mpr (one_le_returnUpperSeq A hε hinf i))
      have hρ_le := returnUbiquityFn_upper_bound hm hε hinf hi
      have hρ_pow : (returnUbiquityFn m n ε (returnUpperSeq A ε i)) ^ m ≤
          (c₂') ^ m * (2 : ℝ) ^ (-((returnSeq A ε i : ℝ) * (n : ℝ))) := by
        calc (returnUbiquityFn m n ε (returnUpperSeq A ε i)) ^ m
            ≤ (c₂' * (2 : ℝ) ^ (-(n : ℝ) / (m : ℝ) * (returnSeq A ε i : ℝ))) ^ m :=
              pow_le_pow_left₀ hρ_pos.le hρ_le m
          _ = (c₂') ^ m * ((2 : ℝ) ^ (-(n : ℝ) / (m : ℝ) * (returnSeq A ε i : ℝ))) ^ m :=
              mul_pow _ _ m
          _ = (c₂') ^ m * (2 : ℝ) ^ (-((returnSeq A ε i : ℝ) * (n : ℝ))) := by
              rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(n : ℝ) / (m : ℝ) * (returnSeq A ε i : ℝ))) m,
                ← Real.rpow_mul zero_le_two]
              congr 2
              field_simp [hmR.ne']
      have hinv_le : ((c₂') ^ m)⁻¹ * (2 : ℝ) ^ ((returnSeq A ε i : ℝ) * (n : ℝ)) ≤
          ((returnUbiquityFn m n ε (returnUpperSeq A ε i)) ^ m)⁻¹ := by
        rw [inv_mul_le_iff₀ (pow_pos hc₂'_pos m), ← div_eq_mul_inv,
          le_div_iff₀ (pow_pos hρ_pos m)]
        calc (2 : ℝ) ^ ((returnSeq A ε i : ℝ) * (n : ℝ)) *
                (returnUbiquityFn m n ε (returnUpperSeq A ε i)) ^ m
            ≤ (2 : ℝ) ^ ((returnSeq A ε i : ℝ) * (n : ℝ)) *
                ((c₂') ^ m * (2 : ℝ) ^ (-((returnSeq A ε i : ℝ) * (n : ℝ)))) :=
              mul_le_mul_of_nonneg_left hρ_pow (by positivity)
          _ = (c₂') ^ m * ((2 : ℝ) ^ ((returnSeq A ε i : ℝ) * (n : ℝ)) *
                (2 : ℝ) ^ (-((returnSeq A ε i : ℝ) * (n : ℝ)))) := by ring
          _ = (c₂') ^ m := by
              rw [← Real.rpow_add zero_lt_two, add_neg_cancel, Real.rpow_zero, mul_one]
      have hψ_nn : 0 ≤ (ψ (returnUpperSeq A ε i)) ^ s :=
        Real.rpow_nonneg (hψ.2 _ (Nat.cast_pos.mpr (one_le_returnUpperSeq A hε hinf i))).le s
      calc ((c₂') ^ m)⁻¹ *
              ((2 : ℝ) ^ ((returnSeq A ε i : ℝ) * (n : ℝ)) * (ψ (returnUpperSeq A ε i)) ^ s)
          = (((c₂') ^ m)⁻¹ * (2 : ℝ) ^ ((returnSeq A ε i : ℝ) * (n : ℝ))) *
              (ψ (returnUpperSeq A ε i)) ^ s := by ring
        _ ≤ ((returnUbiquityFn m n ε (returnUpperSeq A ε i)) ^ m)⁻¹ *
              (ψ (returnUpperSeq A ε i)) ^ s := mul_le_mul_of_nonneg_right hinv_le hψ_nn
        _ = (ψ (returnUpperSeq A ε i)) ^ s /
              (returnUbiquityFn m n ε (returnUpperSeq A ε i)) ^ m := by
            rw [div_eq_mul_inv, mul_comm]
    have hsum_shift : Summable (fun k : ℕ ↦
        (ψ (returnUpperSeq A ε (k + 1))) ^ s /
          (returnUbiquityFn m n ε (returnUpperSeq A ε (k + 1))) ^ m) :=
      (summable_nat_add_iff 1).mpr hsum
    have hsum_scaled : Summable (fun k : ℕ ↦
        ((c₂') ^ m)⁻¹ *
          ((2 : ℝ) ^ ((returnSeq A ε (k + 1) : ℝ) * (n : ℝ)) *
            (ψ (returnUpperSeq A ε (k + 1))) ^ s)) :=
      Summable.of_nonneg_of_le (fun k ↦ by
        have := hψ.2 _ (Nat.cast_pos.mpr (one_le_returnUpperSeq A hε hinf (k + 1))); positivity)
        (fun k ↦ hcomp (k + 1) (Nat.le_add_left 1 k)) hsum_shift
    have hsum_drop := hsum_scaled.mul_left ((c₂') ^ m)
    have hsum_eq : Summable (fun k : ℕ ↦
        (2 : ℝ) ^ ((returnSeq A ε (k + 1) : ℝ) * (n : ℝ)) *
          (ψ (returnUpperSeq A ε (k + 1))) ^ s) := by
      refine hsum_drop.congr fun k ↦ ?_
      have hne : (c₂') ^ m ≠ 0 := (pow_pos hc₂'_pos m).ne'
      field_simp [hne]
    exact hnot_sum ((summable_nat_add_iff 1).mp hsum_eq)
  have hpi_eq : (Set.pi Set.univ fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1) =
      Set.Icc (0 : Fin m → ℝ) 1 := by
    ext x; simp [Pi.le_def]
  rw [hpi_eq]
  exact bdv_local_ubiquity_full_measure_of_not_summable hm A hψ hub hreg hs₀ hsm hnot_sum_ub

/-- **Main theorem (`\label{thm_main}`, real upper-scale form)**: divergence of
`∑_{i=0}^∞ 2^(ℓ_i n) ψ((1/2)(ε^(-m) + 1) 2^(ℓ_i))^s` implies
`μH[s] (psiApproximableSet A ψ) = μH[s] ([0, 1]^m)`. -/
theorem kurzweil_nonSingular_hausdorffMeasure_eq_of_not_summable_realUpperScale
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (A : Matrix (Fin m) (Fin n) ℝ)
    {ε : ℝ} (hε : 0 < ε) (hinf : (returnSet A ε).Infinite)
    {ψ : ℝ → ℝ} (hψ : IsDecreasingWeight ψ) {s : ℝ} (hs₀ : 0 ≤ s) (hsm : s ≤ (m : ℝ))
    (hnot_sum : ¬Summable (fun i : ℕ ↦
      (2 : ℝ) ^ ((returnSeq A ε i : ℝ) * (n : ℝ)) *
        (ψ ((1 / 2) * (ε ^ (-(m : ℝ)) + 1) * (2 : ℝ) ^ (returnSeq A ε i))) ^ s)) :
    μH[s] (psiApproximableSet A ψ) =
      μH[s] (Set.pi Set.univ fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1) := by
  have hα_pos : 0 < (1 / 2) * (ε ^ (-(m : ℝ)) + 1) := by positivity
  refine kurzweil_nonSingular_hausdorffMeasure_eq_of_not_summable_upperScale
    hm hn A hε hinf hψ hs₀ hsm fun hsum ↦ hnot_sum ?_
  refine Summable.of_nonneg_of_le (fun i ↦ by
    have := hψ.2 ((1 / 2) * (ε ^ (-(m : ℝ)) + 1) * (2 : ℝ) ^ (returnSeq A ε i))
      (mul_pos hα_pos (by positivity))
    positivity) (fun i ↦ ?_) hsum
  have hu_pos : 0 < (returnUpperSeq A ε i : ℝ) :=
    Nat.cast_pos.mpr (one_le_returnUpperSeq A hε hinf i)
  have hu_le : (returnUpperSeq A ε i : ℝ) ≤
      (1 / 2) * (ε ^ (-(m : ℝ)) + 1) * (2 : ℝ) ^ (returnSeq A ε i) :=
    returnUpperSeq_le_realScale A hε i
  have hψ_le : ψ ((1 / 2) * (ε ^ (-(m : ℝ)) + 1) * (2 : ℝ) ^ (returnSeq A ε i)) ≤
      ψ (returnUpperSeq A ε i) :=
    hψ.1 hu_pos (mul_pos hα_pos (by positivity)) hu_le
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact Real.rpow_le_rpow
    (hψ.2 ((1 / 2) * (ε ^ (-(m : ℝ)) + 1) * (2 : ℝ) ^ (returnSeq A ε i))
      (mul_pos hα_pos (by positivity))).le
    hψ_le hs₀

/-- **Main theorem (`\label{thm_main}`, scale-doubling weights)**:
for any decreasing positive weight `ψ` satisfying `c_ψ ψ(r) ≤ ψ(((1/2)(ε^(-m)+1)) r)` for all
`r > 0` (in particular every power law `ψ_δ(r) = δ r^(-n/m)`), divergence of
`∑_{i=0}^∞ 2^(ℓ_i n) ψ(2^(ℓ_i))^s` implies `μH[s] (psiApproximableSet A ψ) = μH[s] ([0, 1]^m)`. -/
theorem kurzweil_nonSingular_hausdorffMeasure_eq_of_doubling
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (A : Matrix (Fin m) (Fin n) ℝ)
    {ε : ℝ} (hε : 0 < ε) (hinf : (returnSet A ε).Infinite)
    {ψ : ℝ → ℝ} (hψ : IsDecreasingWeight ψ)
    {c_ψ : ℝ} (hc_ψ : 0 < c_ψ)
    (hdoub : ∀ r > 0, c_ψ * ψ r ≤ ψ ((1 / 2) * (ε ^ (-(m : ℝ)) + 1) * r))
    {s : ℝ} (hs₀ : 0 ≤ s) (hsm : s ≤ (m : ℝ))
    (hnot_sum : ¬Summable (fun i : ℕ ↦
      (2 : ℝ) ^ ((returnSeq A ε i : ℝ) * (n : ℝ)) *
        (ψ ((2 : ℝ) ^ (returnSeq A ε i))) ^ s)) :
    μH[s] (psiApproximableSet A ψ) =
      μH[s] (Set.pi Set.univ fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1) := by
  refine kurzweil_nonSingular_hausdorffMeasure_eq_of_not_summable_realUpperScale
    hm hn A hε hinf hψ hs₀ hsm fun hsum ↦ hnot_sum ?_
  have hcomp : ∀ i : ℕ,
      c_ψ ^ s * ((2 : ℝ) ^ ((returnSeq A ε i : ℝ) * (n : ℝ)) *
          (ψ ((2 : ℝ) ^ (returnSeq A ε i))) ^ s) ≤
        (2 : ℝ) ^ ((returnSeq A ε i : ℝ) * (n : ℝ)) *
          (ψ ((1 / 2) * (ε ^ (-(m : ℝ)) + 1) * (2 : ℝ) ^ (returnSeq A ε i))) ^ s := by
    intro i
    have hψ_pos := hψ.2 ((2 : ℝ) ^ (returnSeq A ε i)) (by positivity)
    have hpow := Real.rpow_le_rpow (by positivity)
      (hdoub ((2 : ℝ) ^ (returnSeq A ε i)) (by positivity)) hs₀
    rw [Real.mul_rpow hc_ψ.le hψ_pos.le] at hpow
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hpow (by positivity)
  have hsum_scaled := Summable.of_nonneg_of_le (fun i ↦ by
    have := hψ.2 ((2 : ℝ) ^ (returnSeq A ε i)) (by positivity); positivity) hcomp hsum
  have hne : c_ψ ^ s ≠ 0 := (Real.rpow_pos_of_pos hc_ψ s).ne'
  refine (hsum_scaled.mul_left ((c_ψ ^ s)⁻¹)).congr fun i ↦ ?_
  field_simp [hne]

/-- **Main theorem (`\label{thm_main}`, dense return set `L(ε) = ℤ_{≥ 1}`)**:
when `returnSet A ε = Set.Ici 1` (so `ℓ_i = i + 1` for all `i`), divergence of
`∑_{i=0}^∞ 2^((i + 1) n) ψ(2^(i + 1))^s` unconditionally implies
`μH[s] (psiApproximableSet A ψ) = μH[s] ([0, 1]^m)` for every decreasing positive weight `ψ`. -/
theorem kurzweil_nonSingular_hausdorffMeasure_eq_of_dense_returnSet
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (A : Matrix (Fin m) (Fin n) ℝ)
    {ε : ℝ} (hε : 0 < ε) (hdense : returnSet A ε = Set.Ici 1)
    {ψ : ℝ → ℝ} (hψ : IsDecreasingWeight ψ) {s : ℝ} (hs₀ : 0 ≤ s) (hsm : s ≤ (m : ℝ))
    (hnot_sum : ¬Summable (fun i : ℕ ↦
      (2 : ℝ) ^ (((i + 1 : ℕ) : ℝ) * (n : ℝ)) * (ψ ((2 : ℝ) ^ (i + 1))) ^ s)) :
    μH[s] (psiApproximableSet A ψ) =
      μH[s] (Set.pi Set.univ fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1) := by
  have hinf : (returnSet A ε).Infinite := hdense ▸ Set.Ici_infinite 1
  have hret_eq : ∀ i : ℕ, returnSeq A ε i = i + 1 := by
    intro i; induction i with
    | zero =>
      have hge1 := one_le_returnSeq hinf 0
      have hle1 : returnSeq A ε 0 ≤ 1 := by
        rw [returnSeq_def, Nat.nth_zero]
        exact Nat.sInf_le (hdense ▸ Set.mem_Ici.mpr le_rfl)
      omega
    | succ k ih =>
      have hgt : k + 1 < returnSeq A ε (k + 1) := by
        have hlt : returnSeq A ε k < returnSeq A ε (k + 1) :=
          returnSeq_strictMono hinf (Nat.lt_succ_self k)
        omega
      have hle2 : returnSeq A ε (k + 1) ≤ k + 2 := by
        by_contra! hgt2
        have hk2_not : k + 2 ∉ Set.range (returnSeq A ε) := by
          rintro ⟨j, hj⟩
          rcases lt_trichotomy j (k + 1) with hlt | rfl | hgt'
          · have := (returnSeq_strictMono hinf).monotone (Nat.lt_succ_iff.mp hlt); omega
          · omega
          · have := returnSeq_strictMono hinf hgt'; omega
        have hk2_mem : k + 2 ∈ returnSet A ε := hdense ▸ Set.mem_Ici.mpr (by omega)
        exact hk2_not ((returnSeq_def A ε ▸ Nat.range_nth_of_infinite hinf).symm ▸ hk2_mem)
      omega
  have hpi : (Set.pi Set.univ fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1) = Set.Icc (0 : Fin m → ℝ) 1 := by
    ext x; simp [Pi.le_def]
  rw [hpi]
  exact kurzweil_nonSingular_hausdorffMeasure_eq hm hn A hε hinf hψ hs₀ hsm
    (by simpa only [hret_eq] using hnot_sum)

/-- **Zero Lebesgue measure of `Bad_A(δ)` (`\label{cor_bad}`, fixed `δ > 0`)**:
if `A ∈ M_{m,n}(ℝ)` (`m, n ≥ 1`) is non-singular, then for every `δ > 0`, `Bad_A(δ)` has
Lebesgue measure zero. -/
theorem volume_badApproxSetDelta_eq_zero_of_isNonSingularMatrix
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (A : Matrix (Fin m) (Fin n) ℝ)
    (hns : IsNonSingularMatrix A) {δ : ℝ} (hδ : 0 < δ) :
    volume (badApproxSetDelta A δ) = 0 := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  obtain ⟨ε, hε, hinf⟩ := (isNonSingularMatrix_iff_exists_infinite_returnSet A).mp hns
  let ψ : ℝ → ℝ := badApproxWeight m n δ
  have hnot_sum : ¬Summable (fun i : ℕ ↦
      (2 : ℝ) ^ ((returnSeq A ε i : ℝ) * (n : ℝ)) *
        (ψ ((2 : ℝ) ^ (returnSeq A ε i))) ^ (m : ℝ)) := by
    have hconst : (fun i : ℕ ↦ (2 : ℝ) ^ ((returnSeq A ε i : ℝ) * (n : ℝ)) *
        (ψ ((2 : ℝ) ^ (returnSeq A ε i))) ^ (m : ℝ)) = fun _ ↦ δ ^ m := by
      ext i; dsimp only [ψ]
      rw [badApproxWeight_apply, Real.mul_rpow hδ.le (by positivity),
        ← Real.rpow_natCast (2 : ℝ) (returnSeq A ε i), ← Real.rpow_mul zero_le_two,
        ← Real.rpow_mul zero_le_two, Real.rpow_natCast δ m, mul_comm (δ ^ m), ← mul_assoc,
        ← Real.rpow_add zero_lt_two, show (returnSeq A ε i : ℝ) * (n : ℝ) +
          (returnSeq A ε i : ℝ) * (-(n : ℝ) / (m : ℝ)) * (m : ℝ) = 0 by field_simp [hmR.ne']; ring,
        Real.rpow_zero, one_mul]
    rw [hconst, summable_const_iff]; exact (pow_pos hδ m).ne'
  have hH_eq := kurzweil_nonSingular_hausdorffMeasure_eq hm hn A hε hinf
    (isDecreasingWeight_badApproxWeight m n hδ) (Nat.cast_nonneg m) le_rfl hnot_sum
  rw [hausdorffMeasure_Icc_eq_one m] at hH_eq
  have hvol_W : volume (psiApproximableSet A ψ) = 1 := by
    have hcard : ((Fintype.card (Fin m) : ℕ) : ℝ) = (m : ℝ) := by simp
    rw [show (volume : Measure (Fin m → ℝ)) = μH[(m : ℝ)] by
      rw [← hcard, MeasureTheory.hausdorffMeasure_pi_real]]
    exact hH_eq
  have hW_meas : MeasurableSet (psiApproximableSet A ψ) := by
    have heq : psiApproximableSet A ψ = Set.Icc (0 : Fin m → ℝ) 1 ∩
        ⋂ N : ℕ, ⋃ (q : Fin n → ℤ) (_ : (N : ℝ) ≤ ‖q‖),
          {b : Fin m → ℝ | distIntVec (A *ᵥ (fun j ↦ (q j : ℝ)) - b) < ψ ‖q‖} := by
      rw [psiApproximableSet_eq_Icc_inter_preimage]; ext b
      simp only [torusPsiApproximableSet_def, mem_inter_iff, mem_preimage, mem_ofPred_eq,
        dist_torusProj_eq, mem_iInter, mem_iUnion, exists_prop]
      refine and_congr_right fun _ ↦ ⟨fun hinf N ↦ ?_, fun hall hfin ↦ ?_⟩
      · let box := Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-(N : ℤ)) N
        obtain ⟨q, hq_lt, hq_not⟩ := (hinf.sdiff (Finset.finite_toSet box)).nonempty
        exact ⟨q, by by_contra! hlt; exact hq_not (Finset.mem_coe.mpr (norm_le_nat_mem_piFinset
          hlt.le)), hq_lt⟩
      · obtain ⟨N, hN⟩ := (hfin.image (fun q : Fin n → ℤ ↦ ‖q‖)).bddAbove
        obtain ⟨q, hq_ge, hq_lt⟩ := hall (⌊N⌋₊ + 1)
        have h1 : ‖q‖ ≤ N := hN ⟨q, hq_lt, rfl⟩
        have h2 : N < ((⌊N⌋₊ + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one N
        linarith
    rw [heq]
    refine isClosed_Icc.measurableSet.inter (MeasurableSet.iInter fun _ ↦
      MeasurableSet.iUnion fun q ↦ MeasurableSet.iUnion fun _ ↦ ?_)
    have hcont : Continuous (fun b : Fin m → ℝ ↦ distIntVec (A *ᵥ (fun j ↦ (q j : ℝ)) - b)) :=
      continuous_norm.comp (continuous_pi fun _ ↦ (AddCircle.continuous_mk' 1).comp (by fun_prop))
    exact (isOpen_lt hcont continuous_const).measurableSet
  have hsub : psiApproximableSet A ψ ⊆ Set.Icc (0 : Fin m → ℝ) 1 := fun _ hx ↦ hx.1
  rw [badApproxSetDelta_def, measure_sdiff hsub hW_meas.nullMeasurableSet
    (by rw [hvol_W]; exact ENNReal.one_ne_top), show volume (Set.Icc (0 : Fin m → ℝ) 1) = 1 by
    rw [Real.volume_Icc_pi]; simp, hvol_W, tsub_self]

/-- **Zero Lebesgue measure of `Bad_A` (`\label{cor_bad}`, full `Bad_A`)**:
if `A ∈ M_{m,n}(ℝ)` (`m, n ≥ 1`) is non-singular, then `Bad_A = ⋃_{δ > 0} Bad_A(δ)` has
Lebesgue measure zero. -/
theorem volume_badApproxSet_eq_zero_of_isNonSingularMatrix
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (A : Matrix (Fin m) (Fin n) ℝ)
    (hns : IsNonSingularMatrix A) :
    volume (badApproxSet A) = 0 := by
  rw [badApproxSet_eq_iUnion_nat]
  exact measure_iUnion_null fun _ ↦
    volume_badApproxSetDelta_eq_zero_of_isNonSingularMatrix hm hn A hns (by positivity)

/-! ### Cauchy Condensation & Kurzweil Zero–One Laws -/

/-- **Cauchy condensation**: for any decreasing positive function `ψ`, `0 ≤ s`, and `1 ≤ n`,
convergence of `∑_{q ≥ 1} q^(n - 1) ψ(q)^s` coincides with convergence of
`∑_{ℓ ≥ 1} 2^(ℓ n) ψ(2^ℓ)^s`. -/
theorem summable_dyadic_iff_summable_nat {n : ℕ} (hn : 1 ≤ n) {ψ : ℝ → ℝ}
    (hψ : IsDecreasingWeight ψ) {s : ℝ} (hs₀ : 0 ≤ s) :
    Summable (fun ℓ : ℕ ↦
        (2 : ℝ) ^ (((ℓ + 1 : ℕ) : ℝ) * (n : ℝ)) * (ψ ((2 : ℝ) ^ (ℓ + 1))) ^ s) ↔
      Summable (fun q : ℕ ↦
        ((q + 1 : ℕ) : ℝ) ^ ((n : ℝ) - 1) * (ψ ((q + 1 : ℕ) : ℝ)) ^ s) := by
  let f : ℕ → ℝ := fun q ↦ ((q + 1 : ℕ) : ℝ) ^ ((n : ℝ) - 1) * (ψ ((q + 1 : ℕ) : ℝ)) ^ s
  let g : ℕ → ℝ := fun ℓ ↦
    (2 : ℝ) ^ (((ℓ + 1 : ℕ) : ℝ) * (n : ℝ)) * (ψ ((2 : ℝ) ^ (ℓ + 1))) ^ s
  have hf_nn : ∀ q : ℕ, 0 ≤ f q := fun q ↦ by
    dsimp only [f]; have := hψ.2 ((q + 1 : ℕ) : ℝ) (by positivity); positivity
  have hg_nn : ∀ ℓ : ℕ, 0 ≤ g ℓ := fun ℓ ↦ by
    dsimp only [g]; have := hψ.2 ((2 : ℝ) ^ (ℓ + 1)) (by positivity); positivity
  let blk : ℕ → Finset ℕ := fun ℓ ↦ Finset.Ico (2 ^ ℓ - 1) (2 ^ (ℓ + 1) - 1)
  have hblk_card : ∀ ℓ : ℕ, (blk ℓ).card = 2 ^ ℓ := fun ℓ ↦ by
    dsimp only [blk]; rw [Nat.card_Ico]; have : 1 ≤ 2 ^ ℓ := Nat.one_le_two_pow; omega
  have hblk_disj : Pairwise (Disjoint on blk) :=
    fun a b hab ↦ Finset.disjoint_left.mpr fun q ha hb ↦ by
    simp only [blk, Finset.mem_Ico] at ha hb
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (Nat.succ_le_of_lt hlt); omega
    · have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (Nat.succ_le_of_lt hgt); omega
  have hblk_biUnion : ∀ L : ℕ, (Finset.range L).biUnion blk = Finset.range (2 ^ L - 1) := by
    intro L; induction L with
    | zero => simp [blk]
    | succ k ih =>
      rw [Finset.range_add_one, Finset.biUnion_insert, ih]; ext q
      simp only [blk, Finset.mem_union, Finset.mem_Ico, Finset.mem_range]
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have h2 := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (Nat.le_succ k); omega
  have hn1_nn : 0 ≤ (n : ℝ) - 1 := sub_nonneg.mpr (Nat.one_le_cast.mpr hn)
  have hblk_sum_lb : ∀ ℓ : ℕ, (2 : ℝ) ^ (-(n : ℝ)) * g ℓ ≤ ∑ q ∈ blk ℓ, f q := fun ℓ ↦ by
    have hsum1 : ∑ _ ∈ blk ℓ, ((2 : ℝ) ^ ℓ) ^ ((n : ℝ) - 1) * (ψ ((2 : ℝ) ^ (ℓ + 1))) ^ s ≤
        ∑ q ∈ blk ℓ, f q := Finset.sum_le_sum fun q hq ↦ by
      simp only [blk, Finset.mem_Ico] at hq
      have h1 : 1 ≤ 2 ^ ℓ := Nat.one_le_two_pow
      have hq_lo : (2 : ℝ) ^ ℓ ≤ ((q + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ^ ℓ ≤ q + 1)
      have hq_hi : ((q + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (ℓ + 1) := by
        exact_mod_cast (by omega : q + 1 ≤ 2 ^ (ℓ + 1))
      exact mul_le_mul (Real.rpow_le_rpow (by positivity) hq_lo hn1_nn)
        (Real.rpow_le_rpow (hψ.2 _ (by positivity)).le
          (hψ.1 (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity)) hq_hi) hs₀)
        (Real.rpow_nonneg (hψ.2 _ (by positivity)).le s) (by positivity)
    rw [Finset.sum_const, hblk_card ℓ, nsmul_eq_mul] at hsum1
    refine le_trans (le_of_eq ?_) hsum1
    dsimp only [g]
    rw [show (((2 ^ ℓ : ℕ) : ℝ)) = (2 : ℝ) ^ (ℓ : ℝ) by
        rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast],
      ← mul_assoc, ← Real.rpow_natCast (2 : ℝ) ℓ, ← Real.rpow_mul zero_le_two,
      ← Real.rpow_add zero_lt_two, ← mul_assoc ((2 : ℝ) ^ (ℓ : ℝ)), ← Real.rpow_add zero_lt_two]
    congr 2; push_cast; ring
  have hblk_sum_ub : ∀ k : ℕ, ∑ q ∈ blk (k + 1), f q ≤ (2 : ℝ) ^ ((n : ℝ) - 1) * g k := fun k ↦ by
    have hsum1 : ∑ q ∈ blk (k + 1), f q ≤
        ∑ _ ∈ blk (k + 1), ((2 : ℝ) ^ (k + 2)) ^ ((n : ℝ) - 1) * (ψ ((2 : ℝ) ^ (k + 1))) ^ s :=
      Finset.sum_le_sum fun q hq ↦ by
        simp only [blk, Finset.mem_Ico] at hq
        have h1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
        have hq_lo : (2 : ℝ) ^ (k + 1) ≤ ((q + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 2 ^ (k + 1) ≤ q + 1)
        have hq_hi : ((q + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (k + 2) := by
          have hpow : 2 ^ (k + 2) = 2 ^ (k + 1) * 2 := pow_succ 2 (k + 1)
          exact_mod_cast (by omega : q + 1 ≤ 2 ^ (k + 2))
        exact mul_le_mul (Real.rpow_le_rpow (by positivity) hq_hi hn1_nn)
          (Real.rpow_le_rpow (hψ.2 _ (by positivity)).le
            (hψ.1 (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity)) hq_lo) hs₀)
          (Real.rpow_nonneg (hψ.2 _ (by positivity)).le s) (by positivity)
    rw [Finset.sum_const, hblk_card (k + 1), nsmul_eq_mul] at hsum1
    refine hsum1.trans_eq ?_; dsimp only [g]
    rw [show (((2 ^ (k + 1) : ℕ) : ℝ)) = (2 : ℝ) ^ ((k + 1 : ℕ) : ℝ) by
        rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast],
      ← mul_assoc, ← Real.rpow_natCast (2 : ℝ) (k + 2), ← Real.rpow_mul zero_le_two,
      ← Real.rpow_add zero_lt_two, ← mul_assoc ((2 : ℝ) ^ ((n : ℝ) - 1)),
      ← Real.rpow_add zero_lt_two]
    congr 2; push_cast; ring
  constructor
  · intro hg_sum
    have hsum_blk : Summable (fun ℓ : ℕ ↦ ∑ q ∈ blk ℓ, f q) := (summable_nat_add_iff 1).mp
      (Summable.of_nonneg_of_le (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ hf_nn _) hblk_sum_ub
        (hg_sum.mul_left _))
    refine summable_of_sum_range_le (c := ∑' ℓ : ℕ, ∑ q ∈ blk ℓ, f q) hf_nn fun N ↦ ?_
    have hN_le : N ≤ 2 ^ N - 1 := by have := @Nat.lt_two_pow_self N; omega
    calc ∑ q ∈ Finset.range N, f q
        ≤ ∑ q ∈ Finset.range (2 ^ N - 1), f q :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN_le) fun _ _ _ ↦ hf_nn _
      _ = ∑ ℓ ∈ Finset.range N, ∑ q ∈ blk ℓ, f q := by
          rw [← hblk_biUnion N, Finset.sum_biUnion fun _ _ _ _ h ↦ hblk_disj h]
      _ ≤ ∑' ℓ : ℕ, ∑ q ∈ blk ℓ, f q :=
          hsum_blk.sum_le_tsum _ fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hf_nn _
  · intro hf_sum
    have hsum_blk : Summable (fun ℓ : ℕ ↦ ∑ q ∈ blk ℓ, f q) :=
      summable_of_sum_range_le (c := ∑' q : ℕ, f q)
        (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ hf_nn _) fun L ↦ by
        rw [← Finset.sum_biUnion fun _ _ _ _ h ↦ hblk_disj h, hblk_biUnion L]
        exact hf_sum.sum_le_tsum _ fun _ _ ↦ hf_nn _
    have hsum_scaled := Summable.of_nonneg_of_le
      (fun ℓ ↦ by have := hg_nn ℓ; positivity) hblk_sum_lb hsum_blk
    refine (hsum_scaled.mul_left ((2 : ℝ) ^ (n : ℝ))).congr fun ℓ ↦ ?_
    rw [← mul_assoc, ← Real.rpow_add zero_lt_two, add_neg_cancel, Real.rpow_zero, one_mul]

/-- **Hausdorff zero–one law for badly approximable matrices**:
for any badly approximable matrix `A ∈ M_{m,n}(ℝ)` (`m, n ≥ 1`), any decreasing positive weight
`ψ`, and `0 ≤ s ≤ m`:
- if `∑_{q ≥ 1} q^(n - 1) ψ(q)^s < ∞`, then `μH[s] (psiApproximableSet A ψ) = 0`;
- if `∑_{q ≥ 1} q^(n - 1) ψ(q)^s = ∞`, then `μH[s] (psiApproximableSet A ψ) = μH[s] ([0, 1]^m)`. -/
theorem kurzweil_badlyApproximable_hausdorff_zero_one_law
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (A : Matrix (Fin m) (Fin n) ℝ)
    (hbad : IsBadlyApproximableMatrix A)
    {ψ : ℝ → ℝ} (hψ : IsDecreasingWeight ψ) {s : ℝ} (hs₀ : 0 ≤ s) (hsm : s ≤ (m : ℝ)) :
    (Summable (fun q : ℕ ↦
        ((q + 1 : ℕ) : ℝ) ^ ((n : ℝ) - 1) * (ψ ((q + 1 : ℕ) : ℝ)) ^ s) →
      μH[s] (psiApproximableSet A ψ) = 0) ∧
    (¬Summable (fun q : ℕ ↦
        ((q + 1 : ℕ) : ℝ) ^ ((n : ℝ) - 1) * (ψ ((q + 1 : ℕ) : ℝ)) ^ s) →
      μH[s] (psiApproximableSet A ψ) =
        μH[s] (Set.pi Set.univ fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1)) := by
  refine ⟨fun hsum ↦ ?_, fun hnot_sum ↦ ?_⟩
  · exact hausdorffMeasure_psiApproximableSet_eq_zero
      hn A hψ.toIsNonnegDecreasingWeight hs₀ hsum
  · obtain ⟨ε, hε, hdense⟩ := (isBadlyApproximableMatrix_iff_exists_returnSet_eq_Ici A).mp hbad
    have hnot_dyad : ¬Summable (fun ℓ : ℕ ↦
        (2 : ℝ) ^ (((ℓ + 1 : ℕ) : ℝ) * (n : ℝ)) * (ψ ((2 : ℝ) ^ (ℓ + 1))) ^ s) :=
      fun hd ↦ hnot_sum ((summable_dyadic_iff_summable_nat hn hψ hs₀).mp hd)
    exact kurzweil_nonSingular_hausdorffMeasure_eq_of_dense_returnSet
      hm hn A hε hdense hψ hs₀ hsm hnot_dyad

/-- Convergent part of the Hausdorff zero–one law: for every matrix
`A ∈ M_{m,n}(ℝ)` (`n ≥ 1`), any decreasing positive weight `ψ`, and `0 ≤ s`, if
`∑_{q ≥ 1} q^(n - 1) ψ(q)^s < ∞`, then `μH[s] (psiApproximableSet A ψ) = 0`. -/
theorem kurzweil_convergent_hausdorffMeasure_eq_zero
    {m n : ℕ} (hn : 1 ≤ n) (A : Matrix (Fin m) (Fin n) ℝ)
    {ψ : ℝ → ℝ} (hψ : IsDecreasingWeight ψ) {s : ℝ} (hs₀ : 0 ≤ s)
    (hsum : Summable (fun q : ℕ ↦
      ((q + 1 : ℕ) : ℝ) ^ ((n : ℝ) - 1) * (ψ ((q + 1 : ℕ) : ℝ)) ^ s)) :
    μH[s] (psiApproximableSet A ψ) = 0 :=
  hausdorffMeasure_psiApproximableSet_eq_zero hn A hψ.toIsNonnegDecreasingWeight hs₀ hsum

/-- **Kurzweil's Lebesgue zero–one law**:
for any badly approximable matrix `A ∈ M_{m,n}(ℝ)` (`m, n ≥ 1`) and any decreasing positive weight
`ψ`:
- if `∑_{q ≥ 1} q^(n - 1) ψ(q)^m < ∞`, then `volume (psiApproximableSet A ψ) = 0`;
- if `∑_{q ≥ 1} q^(n - 1) ψ(q)^m = ∞`, then `volume (psiApproximableSet A ψ) = 1`. -/
theorem kurzweil_lebesgue_zero_one_law
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (A : Matrix (Fin m) (Fin n) ℝ)
    (hbad : IsBadlyApproximableMatrix A)
    {ψ : ℝ → ℝ} (hψ : IsDecreasingWeight ψ) :
    (Summable (fun q : ℕ ↦
        ((q + 1 : ℕ) : ℝ) ^ ((n : ℝ) - 1) * (ψ ((q + 1 : ℕ) : ℝ)) ^ m) →
      volume (psiApproximableSet A ψ) = 0) ∧
    (¬Summable (fun q : ℕ ↦
        ((q + 1 : ℕ) : ℝ) ^ ((n : ℝ) - 1) * (ψ ((q + 1 : ℕ) : ℝ)) ^ m) →
      volume (psiApproximableSet A ψ) = 1) := by
  have hcard : ((Fintype.card (Fin m) : ℕ) : ℝ) = (m : ℝ) := by simp
  have hvol_m : (volume : Measure (Fin m → ℝ)) = μH[(m : ℝ)] := by
    rw [← hcard, MeasureTheory.hausdorffMeasure_pi_real]
  have h01 := kurzweil_badlyApproximable_hausdorff_zero_one_law
    hm hn A hbad hψ (Nat.cast_nonneg m) le_rfl
  refine ⟨fun hsum ↦ ?_, fun hnot_sum ↦ ?_⟩
  · rw [hvol_m]; exact h01.1 (by simpa only [Real.rpow_natCast] using hsum)
  · have hH := h01.2 (by simpa only [Real.rpow_natCast] using hnot_sum)
    have hpi_eq : (Set.pi Set.univ fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1) =
        Set.Icc (0 : Fin m → ℝ) 1 := by ext x; simp [Pi.le_def]
    rw [hpi_eq, hausdorffMeasure_Icc_eq_one m] at hH
    rw [hvol_m]; exact hH

/-! ### Theorem 1.6: Counterpart Full-Measure Theorem -/

/-- **Counterpart full-measure theorem (`\label{thm_counter}`, fixed `δ > 0`)**:
for `m, n ≥ 1` and `A ∈ M_{m,n}(ℝ)`, if `{y_k}` is a sequence of best approximations for `{}^t A`
with `∑_{k ≥ 1} γ_k < ∞`, then for every `δ > 0`, `Bad_A(δ)` has full Lebesgue measure `1` in
`[0, 1]^m`. -/
theorem counterpart_badApproxSetDelta_full_volume
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (A : Matrix (Fin m) (Fin n) ℝ)
    {y : ℕ → Fin m → ℤ} (hy : IsBestApproxSeq A.transpose y)
    (hsum : Summable (counterGamma A.transpose y)) {δ : ℝ} (hδ : 0 < δ) :
    volume (badApproxSetDelta A δ) = 1 ∧
      volume (Set.Icc (0 : Fin m → ℝ) 1 \ badApproxSetDelta A δ) = 0 :=
  ⟨volume_badApproxSetDelta_eq_one_of_summable_counterGamma hm hn A hy hsum hδ,
    volume_Icc_sdiff_badApproxSetDelta_eq_zero_of_summable_counterGamma hm hn A hy hsum hδ⟩

/-- **Counterpart full-measure theorem (`\label{thm_counter}`, full `Bad_A`)**:
under the hypotheses of `counterpart_badApproxSetDelta_full_volume`, `Bad_A = ⋃_{δ > 0} Bad_A(δ)`
has full Lebesgue measure `1` in `[0, 1]^m`. -/
theorem counterpart_badApproxSet_full_volume
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (A : Matrix (Fin m) (Fin n) ℝ)
    {y : ℕ → Fin m → ℤ} (hy : IsBestApproxSeq A.transpose y)
    (hsum : Summable (counterGamma A.transpose y)) :
    volume (badApproxSet A) = 1 := by
  refine le_antisymm ?_ ?_
  · calc volume (badApproxSet A)
        ≤ volume (Set.Icc (0 : Fin m → ℝ) 1) := measure_mono (iUnion₂_subset fun _ _ _ hx ↦ hx.1)
      _ = 1 := by rw [Real.volume_Icc_pi]; simp
  · calc (1 : ℝ≥0∞)
        = volume (badApproxSetDelta A 1) :=
          (volume_badApproxSetDelta_eq_one_of_summable_counterGamma
            hm hn A hy hsum zero_lt_one).symm
      _ ≤ volume (badApproxSet A) := measure_mono
          (subset_iUnion₂ (s := fun δ (_ : (0 : ℝ) < δ) ↦ badApproxSetDelta A δ) 1 zero_lt_one)

/-- Existential form of the counterpart full-measure theorem under maximal transpose rank:
every `A ∈ M_{m,n}(ℝ)` (`m, n ≥ 1`) with `HasMaximalTransposeRank A` admits a best approximation
sequence `{y_k}` for `{}^t A`, and whenever `∑_k γ_k < ∞`, every `Bad_A(δ)` (`δ > 0`) and `Bad_A`
have full Lebesgue measure `1` in `[0, 1]^m`. -/
theorem exists_bestApproxSeq_counterpart_full_volume
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (A : Matrix (Fin m) (Fin n) ℝ)
    (hrank : HasMaximalTransposeRank A) :
    ∃ y : ℕ → Fin m → ℤ,
      IsBestApproxSeq A.transpose y ∧
        (Summable (counterGamma A.transpose y) →
          (∀ δ > 0, volume (badApproxSetDelta A δ) = 1 ∧
            volume (Set.Icc (0 : Fin m → ℝ) 1 \ badApproxSetDelta A δ) = 0) ∧
          volume (badApproxSet A) = 1) := by
  obtain ⟨y, hy⟩ := exists_isBestApproxSeq hm hn hrank
  exact ⟨y, hy, fun hsum ↦ ⟨fun _ hδ ↦ counterpart_badApproxSetDelta_full_volume hm hn A hy hsum hδ,
    counterpart_badApproxSet_full_volume hm hn A hy hsum⟩⟩

end

end Papers.arxiv_2306_00847

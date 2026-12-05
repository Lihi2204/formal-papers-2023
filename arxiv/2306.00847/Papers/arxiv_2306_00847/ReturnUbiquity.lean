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
public import Papers.arxiv_2306_00847.TransferenceAndWeyl
public import Papers.arxiv_2306_00847.TransferencePrinciple
public import Papers.arxiv_2306_00847.UbiquityAndMain

/-!
# Return-Sequence Local Ubiquity for `arXiv:2306.00847v2`

Formalizes the Section 4 local ubiquity setup along the `ε`-return sequence `L(ε) = {ℓ_i}`
(`returnUbiquityConst`, `returnUbiquityFn`, `returnUpperSeq`, `returnLowerSeq`) and proves
`localUbiquity_of_returnSet_infinite` from Taehyeong Kim, *On a Kurzweil type
theorem via ubiquity* (`arXiv:2306.00847v2`), using only standard Lean axioms.

## Main declarations

* `returnUbiquityConst`, `returnUbiquityFn`: the constant
  `c_2 = ε ((1 / 2)(ε^(-m) + 1))^(1 + n / m)` and ubiquitous radius function
  `ρ(r) = c_2 r^(-n / m)`.
* `returnUpperSeq`, `returnLowerSeq`: integer upper and lower annulus scales
  `u_i = ⌊(1 / 2)(ε^(-m) + 1) 2^(ℓ_i)⌋₊` and `l_i = ⌊c_1 (1 / 2)(ε^(-m) + 1) 2^(ℓ_i)⌋₊`.
* `localUbiquity_of_returnSet_infinite`: local ubiquity and `u`-regularity along `L(ε)` whenever
  `returnSet A ε` is infinite.

## Source correspondence

* `main.tex` (`\label{LUb}`, lines 693–736):
  `returnUbiquityConst`, `returnUbiquityFn`, `returnUpperSeq`, `returnLowerSeq`, and
  `localUbiquity_of_returnSet_infinite`.

## Formalization notes

The integer floors `u_i = ⌊(1 / 2)(ε^(-m) + 1) 2^(ℓ_i)⌋₊` and
`l_i = ⌊c_1 (1 / 2)(ε^(-m) + 1) 2^(ℓ_i)⌋₊` preserve `l_i < u_i`, local ubiquity, and
`u`-regularity (with ratio `(2 / 3)^(n / m) < 1`); the covering argument handles closed-ball
boundaries from `return_scale_transference` via Haar-null spheres on `(ℝ ⧸ ℤ)ᵐ`. See
`ScaleShiftCounterexamples.lean` and `ExactMain.lean` regarding the subsequent `2^(ℓ_i) ↦ u_i`
scale shift at `main.tex:738–740`.
-/

@[expose] public section

namespace Papers.arxiv_2306_00847

open scoped ENNReal Matrix NNReal Topology
open Filter Function MeasureTheory Set

noncomputable section

/-! ### Section 4: Local Ubiquity Setup along the `ε`-Return Sequence -/

/-- The ubiquitous constant `c_2 = ε ((1 / 2)(ε^(-m) + 1))^(1 + n / m)`. -/
def returnUbiquityConst (m n : ℕ) (ε : ℝ) : ℝ :=
  ε * ((1 / 2) * (ε ^ (-(m : ℝ)) + 1)) ^ (1 + (n : ℝ) / (m : ℝ))

@[simp] theorem returnUbiquityConst_apply (m n : ℕ) (ε : ℝ) :
    returnUbiquityConst m n ε =
      ε * ((1 / 2) * (ε ^ (-(m : ℝ)) + 1)) ^ (1 + (n : ℝ) / (m : ℝ)) := rfl

/-- The ubiquitous radius function `ρ(r) = c_2 r^(-n / m)`. -/
def returnUbiquityFn (m n : ℕ) (ε r : ℝ) : ℝ :=
  returnUbiquityConst m n ε * r ^ (-(n : ℝ) / (m : ℝ))

@[simp] theorem returnUbiquityFn_apply (m n : ℕ) (ε r : ℝ) :
    returnUbiquityFn m n ε r =
      returnUbiquityConst m n ε * r ^ (-(n : ℝ) / (m : ℝ)) := rfl

/-- The integer upper scale `u_i = ⌊(1 / 2)(ε^(-m) + 1) 2^(ℓ_i)⌋₊` along the `ε`-return
sequence `ℓ_i = returnSeq A ε i`. -/
def returnUpperSeq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ε : ℝ) (i : ℕ) : ℕ :=
  ⌊(1 / 2) * (ε ^ (-(m : ℝ)) + 1) * (2 : ℝ) ^ (returnSeq A ε i)⌋₊

@[simp] theorem returnUpperSeq_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (ε : ℝ) (i : ℕ) :
    returnUpperSeq A ε i =
      ⌊(1 / 2) * (ε ^ (-(m : ℝ)) + 1) * (2 : ℝ) ^ (returnSeq A ε i)⌋₊ := rfl

/-- The integer lower scale `l_i = ⌊c_1 (1 / 2)(ε^(-m) + 1) 2^(ℓ_i)⌋₊` along the `ε`-return
sequence `ℓ_i = returnSeq A ε i`. -/
def returnLowerSeq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ε c₁ : ℝ) (i : ℕ) : ℕ :=
  ⌊c₁ * ((1 / 2) * (ε ^ (-(m : ℝ)) + 1) * (2 : ℝ) ^ (returnSeq A ε i))⌋₊

theorem returnLowerSeq_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ε c₁ : ℝ) :
    returnLowerSeq A ε c₁ =
      fun i ↦ ⌊c₁ * ((1 / 2) * (ε ^ (-(m : ℝ)) + 1) * (2 : ℝ) ^ (returnSeq A ε i))⌋₊ := rfl

@[simp] theorem returnLowerSeq_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (ε c₁ : ℝ) (i : ℕ) :
    returnLowerSeq A ε c₁ i =
      ⌊c₁ * ((1 / 2) * (ε ^ (-(m : ℝ)) + 1) * (2 : ℝ) ^ (returnSeq A ε i))⌋₊ := rfl

section MainHelpers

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
  dsimp only [returnUbiquityConst]
  positivity

private lemma returnUbiquityFn_pos {m n : ℕ} {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) :
    0 < returnUbiquityFn m n ε r := by
  dsimp only [returnUbiquityFn]
  exact mul_pos (returnUbiquityConst_pos hε) (Real.rpow_pos_of_pos hr _)

private lemma returnUbiquityFn_antitoneOn {m n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    AntitoneOn (returnUbiquityFn m n ε) (Set.Ioi 0) := by
  intro a ha b hb hab
  dsimp only [returnUbiquityFn]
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
  dsimp only [returnUbiquityFn, returnUbiquityConst]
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
  rw [returnUpperSeq, Nat.one_le_floor_iff]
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

private lemma returnLowerSeq_le_realScale {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {ε c₁ : ℝ} (hε : 0 < ε) (hc₁ : 0 ≤ c₁) (i : ℕ) :
    (returnLowerSeq A ε c₁ i : ℝ) ≤
      c₁ * ((1 / 2) * (ε ^ (-(m : ℝ)) + 1) * (2 : ℝ) ^ (returnSeq A ε i)) :=
  Nat.floor_le (by positivity)

private lemma isURegular_returnUbiquityFn {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) {ε : ℝ} (hε : 0 < ε) (hinf : (returnSet A ε).Infinite) :
    IsURegular (returnUbiquityFn m n ε) (returnUpperSeq A ε) := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let lam : ℝ := (2 / 3 : ℝ) ^ ((n : ℝ) / (m : ℝ))
  have hlam_pos : 0 < lam := Real.rpow_pos_of_pos (by norm_num) _
  have hlam_lt : lam < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (div_pos hnR hmR)
  refine ⟨lam, hlam_pos, hlam_lt, 1, fun i hi ↦ ?_⟩
  have hu_pos : 0 < (returnUpperSeq A ε i : ℝ) :=
    Nat.cast_pos.mpr (one_le_returnUpperSeq A hε hinf i)
  refine ⟨returnUbiquityFn_pos hε hu_pos, ?_⟩
  let U : ℕ → ℝ := fun k ↦ (1 / 2) * (ε ^ (-(m : ℝ)) + 1) * (2 : ℝ) ^ (returnSeq A ε k)
  have hU_gt : 2 < U i := realUpperScale_gt_two A hε hinf hi
  have hU_succ : 2 * U i ≤ U (i + 1) := by
    dsimp only [U]
    have hlt_ret : returnSeq A ε i + 1 ≤ returnSeq A ε (i + 1) :=
      Nat.succ_le_of_lt (returnSeq_strictMono hinf (Nat.lt_succ_self i))
    have hpow : (2 : ℝ) ^ (returnSeq A ε i + 1) ≤ (2 : ℝ) ^ (returnSeq A ε (i + 1)) :=
      pow_le_pow_right₀ one_le_two hlt_ret
    have hpow' : (2 : ℝ) ^ (returnSeq A ε i + 1) = 2 * (2 : ℝ) ^ (returnSeq A ε i) := by
      rw [pow_succ']
    have hα_pos : 0 < (1 / 2) * (ε ^ (-(m : ℝ)) + 1) := by positivity
    nlinarith
  have hfl_succ : U (i + 1) - 1 < (returnUpperSeq A ε (i + 1) : ℝ) :=
    Nat.sub_one_lt_floor (U (i + 1))
  have hu_le_U : (returnUpperSeq A ε i : ℝ) ≤ U i := returnUpperSeq_le_realScale A hε i
  have hratio : (3 / 2 : ℝ) * (returnUpperSeq A ε i : ℝ) ≤ (returnUpperSeq A ε (i + 1) : ℝ) := by
    linarith
  dsimp only [returnUbiquityFn, lam]
  calc returnUbiquityConst m n ε * (returnUpperSeq A ε (i + 1) : ℝ) ^ (-(n : ℝ) / (m : ℝ))
      ≤ returnUbiquityConst m n ε *
          ((3 / 2 : ℝ) * (returnUpperSeq A ε i : ℝ)) ^ (-(n : ℝ) / (m : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (returnUbiquityConst_pos hε).le
        refine Real.rpow_le_rpow_of_nonpos (by positivity) hratio ?_
        rw [neg_div, neg_nonpos]; positivity
    _ = (2 / 3 : ℝ) ^ ((n : ℝ) / (m : ℝ)) *
          (returnUbiquityConst m n ε *
            (returnUpperSeq A ε i : ℝ) ^ (-(n : ℝ) / (m : ℝ))) := by
        rw [Real.mul_rpow (by norm_num) hu_pos.le]
        have h23 : (3 / 2 : ℝ) ^ (-(n : ℝ) / (m : ℝ)) = (2 / 3 : ℝ) ^ ((n : ℝ) / (m : ℝ)) := by
          rw [neg_div, Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num), inv_div]
        rw [h23]; ring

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
    dsimp only [returnUbiquityFn]
    rw [Real.mul_rpow (by norm_num) (mul_pos hα_pos (by positivity)).le]
    ring
  rw [h1, returnUbiquityFn_eval_realScale hm hε (returnSeq A ε i)]
  have h2 : ((1 / 2 : ℝ)) ^ (-(n : ℝ) / (m : ℝ)) = (2 : ℝ) ^ ((n : ℝ) / (m : ℝ)) := by
    rw [neg_div, Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num), inv_div, div_one]
  rw [h2]; ring

private lemma weyl_ball_double_count_bound {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : HasMaximalTransposeRank A)
    (x₀ : UnitAddTorus (Fin m)) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∀ᶠ N : ℕ in atTop,
      (({q : Fin n → ℤ | ‖q‖ ≤ (N : ℝ) ∧
        torusProj (A *ᵥ (fun j ↦ (q j : ℝ))) ∈ Metric.ball x₀ (2 * r₀)}).ncard : ℝ) ≤
        ((6 : ℝ) ^ m * (3 : ℝ) ^ n) * (N : ℝ) ^ n *
          (torusMeasure m).real (Metric.ball x₀ r₀) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let xq : (Fin n → ℤ) → UnitAddTorus (Fin m) := fun q ↦
    torusProj (A *ᵥ (fun j ↦ (q j : ℝ)))
  have hbox_sub : ∀ N : ℕ,
      {q : Fin n → ℤ | ‖q‖ ≤ (N : ℝ) ∧ xq q ∈ Metric.ball x₀ (2 * r₀)} ⊆
        {q ∈ (Fintype.piFinset (fun _ : Fin n ↦ Finset.Icc (-(N : ℤ)) N) : Set (Fin n → ℤ)) |
          (fun i ↦ ((A *ᵥ (fun j ↦ (q j : ℝ))) i : UnitAddCircle) : UnitAddTorus (Fin m)) ∈
            Metric.ball x₀ (2 * r₀)} :=
    fun N _ ⟨hqN, hqb⟩ ↦ ⟨Finset.mem_coe.mpr (norm_le_nat_mem_piFinset hqN), hqb⟩
  have hpow3 : ∀ N : ℕ, 1 ≤ N → ((2 * N + 1 : ℕ) : ℝ) ^ n ≤ (3 : ℝ) ^ n * (N : ℝ) ^ n := by
    intro N hN
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ n
    have h1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
    push_cast; linarith
  by_cases hr₀4 : r₀ < 1 / 4
  · have hvol_r₀ : (torusMeasure m).real (Metric.ball x₀ r₀) = (2 * r₀) ^ m := by
      rw [measureReal_def, torusMeasure_ball x₀ hr₀ (by linarith),
        ENNReal.toReal_ofReal (by positivity)]
    have hvol_2r₀ : (torusMeasure m).real (Metric.ball x₀ (2 * r₀)) =
        (2 : ℝ) ^ m * (torusMeasure m).real (Metric.ball x₀ r₀) := by
      rw [measureReal_def, torusMeasure_ball x₀ (by positivity) (by linarith),
        ENNReal.toReal_ofReal (by positivity), hvol_r₀, ← mul_pow]
    have hvol_pos : 0 < (torusMeasure m).real (Metric.ball x₀ (2 * r₀)) := by
      rw [hvol_2r₀, hvol_r₀]; positivity
    have hweyl := weyl_uniform_distribution_ball hm hn hA x₀ (by positivity : 0 < 2 * r₀)
    have hev := (Metric.tendsto_nhds.mp hweyl _ hvol_pos).and (eventually_ge_atTop 1)
    refine hev.mono fun N ⟨hN_dist, hN1⟩ ↦ ?_
    have hdenom_pos : (0 : ℝ) < ((2 * N + 1 : ℕ) : ℝ) ^ n := by positivity
    have hratio_lt :
        (({q ∈ (Fintype.piFinset (fun _ : Fin n ↦ Finset.Icc (-(N : ℤ)) N) : Set (Fin n → ℤ)) |
          (fun i ↦ ((A *ᵥ (fun j ↦ (q j : ℝ))) i : UnitAddCircle) : UnitAddTorus (Fin m)) ∈
            Metric.ball x₀ (2 * r₀)}).ncard : ℝ) / ((2 * N + 1 : ℕ) : ℝ) ^ n <
          2 * (torusMeasure m).real (Metric.ball x₀ (2 * r₀)) := by
      rw [Real.dist_eq, abs_lt] at hN_dist
      rw [torusMeasure_def] at hN_dist ⊢
      linarith [hN_dist.2]
    have hfin_big :
        ({q ∈ (Fintype.piFinset (fun _ : Fin n ↦ Finset.Icc (-(N : ℤ)) N) : Set (Fin n → ℤ)) |
          (fun i ↦ ((A *ᵥ (fun j ↦ (q j : ℝ))) i : UnitAddCircle) : UnitAddTorus (Fin m)) ∈
            Metric.ball x₀ (2 * r₀)}).Finite :=
      (Finset.finite_toSet _).subset fun _ h ↦ h.1
    have hncard_le :
        (({q : Fin n → ℤ | ‖q‖ ≤ (N : ℝ) ∧ xq q ∈ Metric.ball x₀ (2 * r₀)}).ncard : ℝ) ≤
          (({q ∈ (Fintype.piFinset (fun _ : Fin n ↦ Finset.Icc (-(N : ℤ)) N) : Set (Fin n → ℤ)) |
            (fun i ↦ ((A *ᵥ (fun j ↦ (q j : ℝ))) i : UnitAddCircle) : UnitAddTorus (Fin m)) ∈
              Metric.ball x₀ (2 * r₀)}).ncard : ℝ) :=
      Nat.cast_le.mpr (Set.ncard_le_ncard (hbox_sub N) hfin_big)
    have h2m : (2 : ℝ) * (2 : ℝ) ^ m ≤ (6 : ℝ) ^ m := by
      have hm1 : 1 ≤ m := hm
      calc (2 : ℝ) * (2 : ℝ) ^ m ≤ (3 : ℝ) ^ m * (2 : ℝ) ^ m := by
            gcongr
            calc (2 : ℝ) ≤ (3 : ℝ) ^ 1 := by norm_num
              _ ≤ (3 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm1
        _ = (6 : ℝ) ^ m := by rw [← mul_pow]; norm_num
    calc (({q : Fin n → ℤ | ‖q‖ ≤ (N : ℝ) ∧ xq q ∈ Metric.ball x₀ (2 * r₀)}).ncard : ℝ)
        ≤ (({q ∈ (Fintype.piFinset (fun _ : Fin n ↦ Finset.Icc (-(N : ℤ)) N) : Set (Fin n → ℤ)) |
            (fun i ↦ ((A *ᵥ (fun j ↦ (q j : ℝ))) i : UnitAddCircle) : UnitAddTorus (Fin m)) ∈
              Metric.ball x₀ (2 * r₀)}).ncard : ℝ) := hncard_le
      _ ≤ 2 * (torusMeasure m).real (Metric.ball x₀ (2 * r₀)) * ((2 * N + 1 : ℕ) : ℝ) ^ n :=
          (div_lt_iff₀ hdenom_pos).mp hratio_lt |>.le
      _ ≤ 2 * ((2 : ℝ) ^ m * (torusMeasure m).real (Metric.ball x₀ r₀)) *
            ((3 : ℝ) ^ n * (N : ℝ) ^ n) := by
          rw [hvol_2r₀]
          exact mul_le_mul_of_nonneg_left (hpow3 N hN1) (by positivity)
      _ = ((2 : ℝ) * (2 : ℝ) ^ m) * (3 : ℝ) ^ n * (N : ℝ) ^ n *
            (torusMeasure m).real (Metric.ball x₀ r₀) := by ring
      _ ≤ ((6 : ℝ) ^ m * (3 : ℝ) ^ n) * (N : ℝ) ^ n *
            (torusMeasure m).real (Metric.ball x₀ r₀) := by gcongr
  · push Not at hr₀4
    refine eventually_atTop.mpr ⟨1, fun N hN1 ↦ ?_⟩
    have hball_sub : Metric.ball x₀ (1 / 8) ⊆ Metric.ball x₀ r₀ :=
      Metric.ball_subset_ball (by linarith)
    have hvol_lb : (1 / 4 : ℝ) ^ m ≤ (torusMeasure m).real (Metric.ball x₀ r₀) := by
      have h1 : (torusMeasure m).real (Metric.ball x₀ (1 / 8)) = (1 / 4 : ℝ) ^ m := by
        rw [measureReal_def, torusMeasure_ball x₀ (by norm_num) (by norm_num),
          ENNReal.toReal_ofReal (by positivity)]
        congr 1; ring
      exact h1 ▸ measureReal_mono hball_sub
    let box : Finset (Fin n → ℤ) :=
      Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-(N : ℤ)) N
    have hsub_box : {q : Fin n → ℤ | ‖q‖ ≤ (N : ℝ) ∧ xq q ∈ Metric.ball x₀ (2 * r₀)} ⊆
        (box : Set (Fin n → ℤ)) := fun q hq ↦ (hbox_sub N hq).1
    have hbox_card : ((box : Set (Fin n → ℤ)).ncard : ℝ) = ((2 * N + 1 : ℕ) : ℝ) ^ n := by
      rw [Set.ncard_coe_finset]
      simp only [box, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      have hc : (((N : ℤ) + 1 - -(N : ℤ)).toNat : ℝ) = ((2 * N + 1 : ℕ) : ℝ) := by
        have h1 : (N : ℤ) + 1 - -(N : ℤ) = ((2 * N + 1 : ℕ) : ℤ) := by omega
        rw [h1, Int.toNat_natCast]
      rw [Nat.cast_pow, hc]
    have h46 : (4 : ℝ) ^ m * (1 / 4 : ℝ) ^ m = 1 := by rw [← mul_pow]; norm_num
    have h4le6 : (4 : ℝ) ^ m ≤ (6 : ℝ) ^ m := pow_le_pow_left₀ (by norm_num) (by norm_num) m
    calc (({q : Fin n → ℤ | ‖q‖ ≤ (N : ℝ) ∧ xq q ∈ Metric.ball x₀ (2 * r₀)}).ncard : ℝ)
        ≤ ((box : Set (Fin n → ℤ)).ncard : ℝ) :=
          Nat.cast_le.mpr (Set.ncard_le_ncard hsub_box (Finset.finite_toSet box))
      _ = ((2 * N + 1 : ℕ) : ℝ) ^ n := hbox_card
      _ ≤ (3 : ℝ) ^ n * (N : ℝ) ^ n := hpow3 N hN1
      _ = ((4 : ℝ) ^ m * (3 : ℝ) ^ n) * (N : ℝ) ^ n * (1 / 4 : ℝ) ^ m := by
          calc (3 : ℝ) ^ n * (N : ℝ) ^ n
              = (3 : ℝ) ^ n * (N : ℝ) ^ n * ((4 : ℝ) ^ m * (1 / 4 : ℝ) ^ m) := by rw [h46, mul_one]
            _ = ((4 : ℝ) ^ m * (3 : ℝ) ^ n) * (N : ℝ) ^ n * (1 / 4 : ℝ) ^ m := by ring
      _ ≤ ((6 : ℝ) ^ m * (3 : ℝ) ^ n) * (N : ℝ) ^ n *
            (torusMeasure m).real (Metric.ball x₀ r₀) := by gcongr

end MainHelpers

/-- **Local ubiquity for non-singular matrices**:
if `A ∈ M_{m,n}(ℝ)` (`m, n ≥ 1`) has an infinite `ε`-return set `L(ε)` (`ε > 0`), then there
exists `0 < c₁ < 1` such that `A` is locally ubiquitous on `(ℝ ⧸ ℤ)ᵐ` relative to
`(returnUbiquityFn m n ε, returnLowerSeq A ε c₁, returnUpperSeq A ε)` and `returnUbiquityFn m n ε`
is `returnUpperSeq A ε`-regular. -/
theorem localUbiquity_of_returnSet_infinite {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) {ε : ℝ} (hε : 0 < ε)
    (hinf : (returnSet A ε).Infinite) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ c₁ < 1 ∧
      IsLocallyUbiquitous A (returnUbiquityFn m n ε) (returnLowerSeq A ε c₁)
        (returnUpperSeq A ε) ∧
      IsURegular (returnUbiquityFn m n ε) (returnUpperSeq A ε) := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hns : IsNonSingularMatrix A :=
    (isNonSingularMatrix_iff_exists_infinite_returnSet A).mpr ⟨ε, hε, hinf⟩
  have hrank : HasMaximalTransposeRank A :=
    hasMaximalTransposeRank_of_isNonSingularMatrix hm hn hns
  let α : ℝ := (1 / 2) * (ε ^ (-(m : ℝ)) + 1)
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  let c₂' : ℝ := (2 : ℝ) ^ ((n : ℝ) / (m : ℝ)) * (α * ε)
  have hc₂'_pos : 0 < c₂' := by dsimp only [c₂']; positivity
  let C_weyl : ℝ := (6 : ℝ) ^ m * (3 : ℝ) ^ n
  let C_const : ℝ := α ^ n * (2 * c₂') ^ m
  have hC_pos : 0 < C_weyl * C_const := by dsimp only [C_weyl, C_const]; positivity
  let c₁ : ℝ := min (1 / 8 : ℝ) ((1 / (4 * (C_weyl * C_const))) ^ ((n : ℝ)⁻¹))
  have hc₁_pos : 0 < c₁ := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  have hc₁_lt1 : c₁ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hc₁_bound : C_weyl * C_const * c₁ ^ n ≤ 1 / 4 := by
    have h1 : c₁ ≤ (1 / (4 * (C_weyl * C_const))) ^ ((n : ℝ)⁻¹) := min_le_right _ _
    have hpow : c₁ ^ n ≤ 1 / (4 * (C_weyl * C_const)) := by
      calc c₁ ^ n ≤ ((1 / (4 * (C_weyl * C_const))) ^ ((n : ℝ)⁻¹)) ^ n :=
            pow_le_pow_left₀ hc₁_pos.le h1 n
        _ = ((1 / (4 * (C_weyl * C_const))) ^ ((n : ℝ)⁻¹)) ^ (n : ℝ) :=
            (Real.rpow_natCast _ n).symm
        _ = 1 / (4 * (C_weyl * C_const)) :=
            Real.rpow_inv_rpow (by positivity) hnR.ne'
    calc C_weyl * C_const * c₁ ^ n
        ≤ (C_weyl * C_const) * (1 / (4 * (C_weyl * C_const))) :=
          mul_le_mul_of_nonneg_left hpow hC_pos.le
      _ = 1 / 4 := by
          dsimp only [C_weyl, C_const] at hC_pos ⊢
          field_simp [hC_pos.ne']
  have hret_tend : Tendsto (returnSeq A ε) atTop atTop := tendsto_returnSeq_atTop hinf
  have hu_tend : Tendsto (returnUpperSeq A ε) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun B ↦ ?_
    obtain ⟨L₀, hL₀⟩ := pow_unbounded_of_one_lt (((B : ℝ) + 1) / α) one_lt_two
    obtain ⟨I₀, hI₀⟩ := eventually_atTop.mp (hret_tend.eventually (eventually_ge_atTop L₀))
    refine ⟨I₀, fun i hi ↦ ?_⟩
    have hpow_ge : (2 : ℝ) ^ L₀ ≤ (2 : ℝ) ^ (returnSeq A ε i) :=
      pow_le_pow_right₀ one_le_two (hI₀ i hi)
    have hU_gt : (B : ℝ) + 1 < α * (2 : ℝ) ^ (returnSeq A ε i) := by
      have h1 : (B : ℝ) + 1 < α * (2 : ℝ) ^ L₀ :=
        ((div_lt_iff₀ hα_pos).mp hL₀).trans_eq (mul_comm _ _)
      nlinarith
    have hfl : α * (2 : ℝ) ^ (returnSeq A ε i) - 1 < (returnUpperSeq A ε i : ℝ) :=
      Nat.sub_one_lt_floor _
    have hlt_cast : (B : ℝ) < (returnUpperSeq A ε i : ℝ) := by linarith
    exact (Nat.cast_lt.mp hlt_cast).le
  have hl_tend : Tendsto (returnLowerSeq A ε c₁) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun B ↦ ?_
    obtain ⟨L₀, hL₀⟩ := pow_unbounded_of_one_lt (((B : ℝ) + 1) / (c₁ * α)) one_lt_two
    obtain ⟨I₀, hI₀⟩ := eventually_atTop.mp (hret_tend.eventually (eventually_ge_atTop L₀))
    refine ⟨I₀, fun i hi ↦ ?_⟩
    have hpow_ge : (2 : ℝ) ^ L₀ ≤ (2 : ℝ) ^ (returnSeq A ε i) :=
      pow_le_pow_right₀ one_le_two (hI₀ i hi)
    have hL_gt : (B : ℝ) + 1 < c₁ * (α * (2 : ℝ) ^ (returnSeq A ε i)) :=
      calc (B : ℝ) + 1 < c₁ * α * (2 : ℝ) ^ L₀ :=
            ((div_lt_iff₀ (mul_pos hc₁_pos hα_pos)).mp hL₀).trans_eq (mul_comm _ _)
        _ ≤ c₁ * α * (2 : ℝ) ^ (returnSeq A ε i) :=
            mul_le_mul_of_nonneg_left hpow_ge (mul_nonneg hc₁_pos.le hα_pos.le)
        _ = c₁ * (α * (2 : ℝ) ^ (returnSeq A ε i)) := mul_assoc _ _ _
    have hfl : c₁ * (α * (2 : ℝ) ^ (returnSeq A ε i)) - 1 < (returnLowerSeq A ε c₁ i : ℝ) :=
      Nat.sub_one_lt_floor _
    have hlt_cast : (B : ℝ) < (returnLowerSeq A ε c₁ i : ℝ) := by linarith
    exact (Nat.cast_lt.mp hlt_cast).le
  have hlu : ∀ i, returnLowerSeq A ε c₁ i < returnUpperSeq A ε i := by
    intro i
    have h1 : (returnLowerSeq A ε c₁ i : ℝ) ≤ c₁ * (α * (2 : ℝ) ^ (returnSeq A ε i)) :=
      returnLowerSeq_le_realScale A hε hc₁_pos.le i
    have h2 : α * (2 : ℝ) ^ (returnSeq A ε i) - 1 < (returnUpperSeq A ε i : ℝ) :=
      Nat.sub_one_lt_floor _
    have hret1 : 1 ≤ returnSeq A ε i := one_le_returnSeq hinf i
    have hpow2 : (2 : ℝ) ≤ (2 : ℝ) ^ (returnSeq A ε i) := by
      have h' : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (returnSeq A ε i) := pow_le_pow_right₀ one_le_two hret1
      linarith
    have hα_half : (1 / 2 : ℝ) < α := by
      dsimp only [α]; have : 0 < ε ^ (-(m : ℝ)) := Real.rpow_pos_of_pos hε _; linarith
    have hU_gt1 : 1 < α * (2 : ℝ) ^ (returnSeq A ε i) := by nlinarith
    have h1' : (returnLowerSeq A ε c₁ i : ℝ) ≤ (1 / 8) * (α * (2 : ℝ) ^ (returnSeq A ε i)) :=
      h1.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (mul_nonneg hα_pos.le (by positivity)))
    have hlt_cast : (returnLowerSeq A ε c₁ i : ℝ) < (returnUpperSeq A ε i : ℝ) := by
      by_cases hU2 : α * (2 : ℝ) ^ (returnSeq A ε i) ≤ 2
      · have hu1 : (1 : ℝ) ≤ (returnUpperSeq A ε i : ℝ) :=
          Nat.one_le_cast.mpr (one_le_returnUpperSeq A hε hinf i)
        linarith
      · push Not at hU2
        linarith
    exact Nat.cast_lt.mp hlt_cast
  have hρ_tend : Tendsto (returnUbiquityFn m n ε) atTop (𝓝 0) := by
    have hneg_pos : 0 < (n : ℝ) / (m : ℝ) := div_pos hnR hmR
    have h1 : Tendsto (fun r : ℝ ↦ returnUbiquityConst m n ε *
        r ^ (-((n : ℝ) / (m : ℝ)))) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (tendsto_rpow_neg_atTop hneg_pos)
    refine h1.congr fun r ↦ ?_
    simp only [returnUbiquityFn, neg_div]
  have hρu_tend : Tendsto (fun i ↦ returnUbiquityFn m n ε (returnUpperSeq A ε i)) atTop (𝓝 0) :=
    hρ_tend.comp (tendsto_natCast_atTop_atTop.comp hu_tend)
  have hρ_lb : ∀ i : ℕ,
      α * ε * (2 : ℝ) ^ (-(n : ℝ) / (m : ℝ) * (returnSeq A ε i : ℝ)) ≤
        returnUbiquityFn m n ε (returnUpperSeq A ε i) := by
    intro i
    have hu_pos : 0 < (returnUpperSeq A ε i : ℝ) :=
      Nat.cast_pos.mpr (one_le_returnUpperSeq A hε hinf i)
    have hu_le : (returnUpperSeq A ε i : ℝ) ≤ α * (2 : ℝ) ^ (returnSeq A ε i) :=
      returnUpperSeq_le_realScale A hε i
    calc α * ε * (2 : ℝ) ^ (-(n : ℝ) / (m : ℝ) * (returnSeq A ε i : ℝ))
        = returnUbiquityFn m n ε (α * (2 : ℝ) ^ (returnSeq A ε i)) :=
          (returnUbiquityFn_eval_realScale hm hε (returnSeq A ε i)).symm
      _ ≤ returnUbiquityFn m n ε (returnUpperSeq A ε i) :=
          returnUbiquityFn_antitoneOn hε hu_pos (mul_pos hα_pos (by positivity)) hu_le
  have hprod_bound : ∀ {i : ℕ}, 1 ≤ i →
      (returnLowerSeq A ε c₁ i : ℝ) ^ n *
        (2 * returnUbiquityFn m n ε (returnUpperSeq A ε i)) ^ m ≤ C_const * c₁ ^ n := by
    intro i hi
    have hl_le : (returnLowerSeq A ε c₁ i : ℝ) ≤ c₁ * (α * (2 : ℝ) ^ (returnSeq A ε i)) :=
      returnLowerSeq_le_realScale A hε hc₁_pos.le i
    have hρ_le : returnUbiquityFn m n ε (returnUpperSeq A ε i) ≤
        c₂' * (2 : ℝ) ^ (-(n : ℝ) / (m : ℝ) * (returnSeq A ε i : ℝ)) :=
      returnUbiquityFn_upper_bound hm hε hinf hi
    have hρ_nn : 0 ≤ returnUbiquityFn m n ε (returnUpperSeq A ε i) :=
      (returnUbiquityFn_pos hε (Nat.cast_pos.mpr (one_le_returnUpperSeq A hε hinf i))).le
    have hpow_l : (returnLowerSeq A ε c₁ i : ℝ) ^ n ≤
        c₁ ^ n * α ^ n * ((2 : ℝ) ^ (returnSeq A ε i)) ^ n := by
      calc (returnLowerSeq A ε c₁ i : ℝ) ^ n
          ≤ (c₁ * (α * (2 : ℝ) ^ (returnSeq A ε i))) ^ n :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hl_le n
        _ = c₁ ^ n * α ^ n * ((2 : ℝ) ^ (returnSeq A ε i)) ^ n := by
            rw [mul_pow, mul_pow, mul_assoc]
    have hpow_ρ : (2 * returnUbiquityFn m n ε (returnUpperSeq A ε i)) ^ m ≤
        (2 * c₂') ^ m * ((2 : ℝ) ^ (-(n : ℝ) / (m : ℝ) * (returnSeq A ε i : ℝ))) ^ m := by
      calc (2 * returnUbiquityFn m n ε (returnUpperSeq A ε i)) ^ m
          ≤ (2 * (c₂' * (2 : ℝ) ^ (-(n : ℝ) / (m : ℝ) * (returnSeq A ε i : ℝ)))) ^ m :=
            pow_le_pow_left₀ (by positivity) (by linarith) m
        _ = (2 * c₂') ^ m * ((2 : ℝ) ^ (-(n : ℝ) / (m : ℝ) * (returnSeq A ε i : ℝ))) ^ m := by
            rw [← mul_assoc, mul_pow]
    have hcancel : ((2 : ℝ) ^ (returnSeq A ε i)) ^ n *
        ((2 : ℝ) ^ (-(n : ℝ) / (m : ℝ) * (returnSeq A ε i : ℝ))) ^ m = 1 := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (returnSeq A ε i)) n,
        ← Real.rpow_natCast (2 : ℝ) (returnSeq A ε i),
        ← Real.rpow_mul zero_le_two,
        ← Real.rpow_natCast ((2 : ℝ) ^ (-(n : ℝ) / (m : ℝ) * (returnSeq A ε i : ℝ))) m,
        ← Real.rpow_mul zero_le_two, ← Real.rpow_add zero_lt_two]
      have hexp : (returnSeq A ε i : ℝ) * (n : ℝ) +
          -(n : ℝ) / (m : ℝ) * (returnSeq A ε i : ℝ) * (m : ℝ) = 0 := by
        field_simp [hmR.ne']; ring
      rw [hexp, Real.rpow_zero]
    calc (returnLowerSeq A ε c₁ i : ℝ) ^ n *
          (2 * returnUbiquityFn m n ε (returnUpperSeq A ε i)) ^ m
        ≤ (c₁ ^ n * α ^ n * ((2 : ℝ) ^ (returnSeq A ε i)) ^ n) *
            ((2 * c₂') ^ m * ((2 : ℝ) ^ (-(n : ℝ) / (m : ℝ) * (returnSeq A ε i : ℝ))) ^ m) :=
          mul_le_mul hpow_l hpow_ρ (by positivity) (by positivity)
      _ = (α ^ n * (2 * c₂') ^ m) * c₁ ^ n *
            (((2 : ℝ) ^ (returnSeq A ε i)) ^ n *
              ((2 : ℝ) ^ (-(n : ℝ) / (m : ℝ) * (returnSeq A ε i : ℝ))) ^ m) := by ring
      _ = C_const * c₁ ^ n := by rw [hcancel, mul_one]
  refine ⟨c₁, hc₁_pos, hc₁_lt1, ⟨hρ_tend, hlu, hl_tend, (1 / 2) * (4 : ℝ)⁻¹ ^ m, by positivity, ?_⟩,
    isURegular_returnUbiquityFn hm hn A hε hinf⟩
  have hsmall_ball : ∀ (x₀ : UnitAddTorus (Fin m)) {r₀ : ℝ}, 0 < r₀ → r₀ < 1 / 4 →
      ∃ i₀ : ℕ, ∀ i ≥ i₀,
        (1 / 2) * (torusMeasure m).real (Metric.ball x₀ r₀) ≤
          (torusMeasure m).real
            (Metric.ball x₀ r₀ ∩
              dyadicAnnulusUbiquityUnion A (returnUbiquityFn m n ε)
                (returnLowerSeq A ε c₁) (returnUpperSeq A ε) i) := by
    intro x₀ r₀ hr₀ hr₀4
    obtain ⟨N_weyl, hN_weyl⟩ :=
      eventually_atTop.mp (weyl_ball_double_count_bound hm hn hrank x₀ hr₀)
    obtain ⟨i_l, hi_l⟩ :=
      eventually_atTop.mp (hl_tend.eventually (eventually_ge_atTop (max N_weyl 1)))
    obtain ⟨i_rho, hi_rho⟩ := eventually_atTop.mp
      (hρu_tend.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < min (r₀ / 2) (1 / 4))))
    refine ⟨max 1 (max i_l i_rho), fun i hi ↦ ?_⟩
    have hi1 : 1 ≤ i := (le_max_left 1 (max i_l i_rho)).trans hi
    have hil : max N_weyl 1 ≤ returnLowerSeq A ε c₁ i :=
      hi_l i (le_trans (le_max_left _ _) ((le_max_right _ _).trans hi))
    have hirho : returnUbiquityFn m n ε (returnUpperSeq A ε i) < min (r₀ / 2) (1 / 4) :=
      hi_rho i (le_trans (le_max_right _ _) ((le_max_right _ _).trans hi))
    let ρ_i : ℝ := returnUbiquityFn m n ε (returnUpperSeq A ε i)
    have hρ_pos : 0 < ρ_i :=
      returnUbiquityFn_pos hε (Nat.cast_pos.mpr (one_le_returnUpperSeq A hε hinf i))
    have hρ_half : ρ_i < 1 / 2 := by
      have : ρ_i < 1 / 4 := hirho.trans_le (min_le_right _ _)
      linarith
    let xq : (Fin n → ℤ) → UnitAddTorus (Fin m) := fun q ↦
      torusProj (A *ᵥ (fun j ↦ (q j : ℝ)))
    let U_all : Set (UnitAddTorus (Fin m)) :=
      ⋃ (q : Fin n → ℤ) (_ : ‖q‖ ≤ (returnUpperSeq A ε i : ℝ)), Metric.ball (xq q) ρ_i
    let U_all_closed : Set (UnitAddTorus (Fin m)) :=
      ⋃ (q : Fin n → ℤ) (_ : ‖q‖ ≤ (returnUpperSeq A ε i : ℝ)), Metric.closedBall (xq q) ρ_i
    let U_lo : Set (UnitAddTorus (Fin m)) :=
      ⋃ (q : Fin n → ℤ) (_ : ‖q‖ ≤ (returnLowerSeq A ε c₁ i : ℝ)), Metric.ball (xq q) ρ_i
    have hball_sub_all_closed : Metric.ball x₀ r₀ ⊆ U_all_closed := by
      intro y _
      let e := UnitAddTorus.measurableEquivPiIoc (fun _ : Fin m ↦ (0 : ℝ))
      obtain ⟨q, hq_dist, hq_norm⟩ :=
        return_scale_transference hm hn A hε (returnSeq_mem hinf i) (e y).1
      have hqy : dist (xq q) y ≤
          α * ε * (2 : ℝ) ^ (-(n : ℝ) / (m : ℝ) * (returnSeq A ε i : ℝ)) := by
        have hproj : torusProj (e y).1 = y := by
          ext j; exact congr_fun (e.symm_apply_apply y) j
        rw [← hproj, dist_torusProj_eq]
        exact hq_dist
      have hq_norm_u : ‖q‖ ≤ (returnUpperSeq A ε i : ℝ) := by
        refine (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).mpr fun j ↦ ?_
        have h1 : ((q j).natAbs : ℝ) = ‖q j‖ := by
          rw [Int.norm_eq_abs, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
        have hj : ((q j).natAbs : ℝ) ≤
            (1 / 2) * (ε ^ (-(m : ℝ)) + 1) * (2 : ℝ) ^ (returnSeq A ε i) :=
          h1 ▸ (norm_le_pi_norm q j).trans hq_norm
        exact h1 ▸ Nat.cast_le.mpr (Nat.le_floor hj)
      refine mem_iUnion₂.mpr ⟨q, hq_norm_u, ?_⟩
      rw [Metric.mem_closedBall, dist_comm]
      exact hqy.trans (hρ_lb i)
    have hnull_sdiff : torusMeasure m (U_all_closed \ U_all) = 0 := by
      let box_u : Finset (Fin n → ℤ) :=
        Fintype.piFinset fun _ : Fin n ↦
          Finset.Icc (-((returnUpperSeq A ε i : ℕ) : ℤ)) (returnUpperSeq A ε i)
      have hsdiff_sub : U_all_closed \ U_all ⊆
          ⋃ q ∈ box_u, (Metric.closedBall (xq q) ρ_i \ Metric.ball (xq q) ρ_i) := by
        intro y ⟨hy_cb, hy_not_b⟩
        obtain ⟨q, hq_u, hyq⟩ := mem_iUnion₂.mp hy_cb
        refine mem_iUnion₂.mpr ⟨q, norm_le_nat_mem_piFinset hq_u, hyq, fun hyb ↦ ?_⟩
        exact hy_not_b (mem_iUnion₂.mpr ⟨q, hq_u, hyb⟩)
      refine measure_mono_null hsdiff_sub
        ((measure_biUnion_null_iff (Finset.countable_toSet box_u)).mpr fun q _ ↦ ?_)
      rw [measure_sdiff Metric.ball_subset_closedBall measurableSet_ball.nullMeasurableSet
        (measure_ne_top _ _), torusMeasure_closedBall (xq q) hρ_pos hρ_half,
        torusMeasure_ball (xq q) hρ_pos hρ_half, tsub_self]
    have hball_le_inter_all :
        (torusMeasure m).real (Metric.ball x₀ r₀) ≤
          (torusMeasure m).real (Metric.ball x₀ r₀ ∩ U_all) := by
      have hsub : Metric.ball x₀ r₀ ⊆ (Metric.ball x₀ r₀ ∩ U_all) ∪ (U_all_closed \ U_all) :=
        fun y hy ↦ by_cases (fun hyU : y ∈ U_all ↦ Or.inl ⟨hy, hyU⟩)
          fun hyU ↦ Or.inr ⟨hball_sub_all_closed hy, hyU⟩
      have hnull_real : (torusMeasure m).real (U_all_closed \ U_all) = 0 := by
        rw [measureReal_def, hnull_sdiff, ENNReal.toReal_zero]
      linarith [(measureReal_mono hsub).trans (measureReal_union_le (μ := torusMeasure m) _ _)]
    have hdiff_sub : (Metric.ball x₀ r₀ ∩ U_all) \ U_lo ⊆
        Metric.ball x₀ r₀ ∩
          dyadicAnnulusUbiquityUnion A (returnUbiquityFn m n ε)
            (returnLowerSeq A ε c₁) (returnUpperSeq A ε) i := by
      intro y ⟨⟨hy_b, hy_all⟩, hy_not_lo⟩
      refine ⟨hy_b, ?_⟩
      obtain ⟨q, hq_u, hyq⟩ := mem_iUnion₂.mp hy_all
      have hq_gt_l : (returnLowerSeq A ε c₁ i : ℝ) < ‖q‖ := by
        by_contra! hle
        exact hy_not_lo (mem_iUnion₂.mpr ⟨q, hle, hyq⟩)
      simp only [dyadicAnnulusUbiquityUnion_def, mem_iUnion, exists_prop, Metric.mem_ball]
      refine ⟨q, ⟨hq_gt_l, hq_u⟩, ?_⟩
      rw [Metric.mem_ball, dist_comm] at hyq
      rw [dist_comm]
      exact hyq
    let Q_lo : Set (Fin n → ℤ) :=
      {q : Fin n → ℤ | ‖q‖ ≤ (returnLowerSeq A ε c₁ i : ℝ) ∧ xq q ∈ Metric.ball x₀ (2 * r₀)}
    have hQ_fin : Q_lo.Finite :=
      (Finset.finite_toSet
        (Fintype.piFinset fun _ : Fin n ↦
          Finset.Icc (-((returnLowerSeq A ε c₁ i : ℕ) : ℤ))
            (returnLowerSeq A ε c₁ i))).subset
        fun _ hq ↦ Finset.mem_coe.mpr (norm_le_nat_mem_piFinset hq.1)
    have hinter_lo_sub : Metric.ball x₀ r₀ ∩ U_lo ⊆ ⋃ q ∈ hQ_fin.toFinset,
      Metric.ball (xq q) ρ_i := by
      intro y ⟨hy_b, hy_lo⟩
      obtain ⟨q, hq_l, hyq⟩ := mem_iUnion₂.mp hy_lo
      have hxq_b : xq q ∈ Metric.ball x₀ (2 * r₀) := by
        rw [Metric.mem_ball] at hy_b hyq ⊢
        have hρ_r2 : ρ_i < r₀ / 2 := hirho.trans_le (min_le_left _ _)
        linarith [dist_triangle (xq q) y x₀, dist_comm y (xq q)]
      refine mem_iUnion₂.mpr ⟨q, hQ_fin.mem_toFinset.mpr ⟨hq_l, hxq_b⟩, hyq⟩
    have hinter_lo_le :
        (torusMeasure m).real (Metric.ball x₀ r₀ ∩ U_lo) ≤
          (1 / 4) * (torusMeasure m).real (Metric.ball x₀ r₀) := by
      have hm1 : (torusMeasure m) (Metric.ball x₀ r₀ ∩ U_lo) ≤
          ∑ q ∈ hQ_fin.toFinset, (torusMeasure m) (Metric.ball (xq q) ρ_i) :=
        (measure_mono hinter_lo_sub).trans (measure_biUnion_finset_le hQ_fin.toFinset _)
      have hm1_real : (torusMeasure m).real (Metric.ball x₀ r₀ ∩ U_lo) ≤
          ∑ q ∈ hQ_fin.toFinset, (torusMeasure m).real (Metric.ball (xq q) ρ_i) := by
        simp_rw [measureReal_def]
        rw [← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
        exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top _ _) hm1
      have hterm : ∀ q ∈ hQ_fin.toFinset,
          (torusMeasure m).real (Metric.ball (xq q) ρ_i) = (2 * ρ_i) ^ m := fun q _ ↦ by
        rw [measureReal_def, torusMeasure_ball (xq q) hρ_pos hρ_half,
          ENNReal.toReal_ofReal (by positivity)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
        ← Set.ncard_coe_finset, hQ_fin.coe_toFinset] at hm1_real
      have hweyl_l : (Q_lo.ncard : ℝ) ≤
          C_weyl * (returnLowerSeq A ε c₁ i : ℝ) ^ n *
            (torusMeasure m).real (Metric.ball x₀ r₀) :=
        hN_weyl (returnLowerSeq A ε c₁ i) ((le_max_left _ _).trans hil)
      calc (torusMeasure m).real (Metric.ball x₀ r₀ ∩ U_lo)
          ≤ (Q_lo.ncard : ℝ) * (2 * ρ_i) ^ m := hm1_real
        _ ≤ (C_weyl * (returnLowerSeq A ε c₁ i : ℝ) ^ n *
              (torusMeasure m).real (Metric.ball x₀ r₀)) * (2 * ρ_i) ^ m :=
            mul_le_mul_of_nonneg_right hweyl_l (by positivity)
        _ = C_weyl * ((returnLowerSeq A ε c₁ i : ℝ) ^ n * (2 * ρ_i) ^ m) *
              (torusMeasure m).real (Metric.ball x₀ r₀) := by ring
        _ ≤ C_weyl * (C_const * c₁ ^ n) * (torusMeasure m).real (Metric.ball x₀ r₀) := by
            refine mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
            exact mul_le_mul_of_nonneg_left (hprod_bound hi1) (by positivity)
        _ = (C_weyl * C_const * c₁ ^ n) * (torusMeasure m).real (Metric.ball x₀ r₀) := by ring
        _ ≤ (1 / 4) * (torusMeasure m).real (Metric.ball x₀ r₀) :=
            mul_le_mul_of_nonneg_right hc₁_bound measureReal_nonneg
    have hsplit_ball : Metric.ball x₀ r₀ ∩ U_all ⊆
        ((Metric.ball x₀ r₀ ∩ U_all) \ U_lo) ∪ (Metric.ball x₀ r₀ ∩ U_lo) := fun y ⟨hyb, hyall⟩ ↦ by
      by_cases hyU : y ∈ U_lo
      · exact Or.inr ⟨hyb, hyU⟩
      · exact Or.inl ⟨⟨hyb, hyall⟩, hyU⟩
    have hunion_le : (torusMeasure m).real (Metric.ball x₀ r₀) ≤
        (torusMeasure m).real
          (Metric.ball x₀ r₀ ∩
            dyadicAnnulusUbiquityUnion A (returnUbiquityFn m n ε)
              (returnLowerSeq A ε c₁) (returnUpperSeq A ε) i) +
        (torusMeasure m).real (Metric.ball x₀ r₀ ∩ U_lo) :=
      hball_le_inter_all.trans ((measureReal_mono hsplit_ball).trans
        ((measureReal_union_le (μ := torusMeasure m)
            ((Metric.ball x₀ r₀ ∩ U_all) \ U_lo) (Metric.ball x₀ r₀ ∩ U_lo)).trans
          (add_le_add (measureReal_mono (μ := torusMeasure m) hdiff_sub) le_rfl)))
    have hball_nn : 0 ≤ (torusMeasure m).real (Metric.ball x₀ r₀) := measureReal_nonneg
    linarith
  intro x₀ r₀ hr₀
  by_cases hr₀4 : r₀ < 1 / 4
  · obtain ⟨i₀, hi₀⟩ := hsmall_ball x₀ hr₀ hr₀4
    refine ⟨i₀, fun i hi ↦ ?_⟩
    have h4le1 : (1 / 2) * (4 : ℝ)⁻¹ ^ m ≤ 1 / 2 := by
      have : (4 : ℝ)⁻¹ ^ m ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
      linarith
    calc ((1 / 2) * (4 : ℝ)⁻¹ ^ m) * (torusMeasure m).real (Metric.ball x₀ r₀)
        ≤ (1 / 2) * (torusMeasure m).real (Metric.ball x₀ r₀) :=
          mul_le_mul_of_nonneg_right h4le1 measureReal_nonneg
      _ ≤ (torusMeasure m).real
            (Metric.ball x₀ r₀ ∩
              dyadicAnnulusUbiquityUnion A (returnUbiquityFn m n ε)
                (returnLowerSeq A ε c₁) (returnUpperSeq A ε) i) := hi₀ i hi
  · push Not at hr₀4
    obtain ⟨i₀, hi₀⟩ := hsmall_ball x₀ (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num)
    refine ⟨i₀, fun i hi ↦ ?_⟩
    have hball_sub : Metric.ball x₀ (1 / 8) ⊆ Metric.ball x₀ r₀ :=
      Metric.ball_subset_ball (by linarith)
    have hvol_18 : (torusMeasure m).real (Metric.ball x₀ (1 / 8)) = (4 : ℝ)⁻¹ ^ m := by
      rw [measureReal_def, torusMeasure_ball x₀ (by norm_num) (by norm_num),
        ENNReal.toReal_ofReal (by positivity)]
      congr 1; norm_num
    have hvol_r₀_le1 : (torusMeasure m).real (Metric.ball x₀ r₀) ≤ 1 := by
      refine (measureReal_mono (subset_univ _)).trans_eq ?_
      rw [measureReal_def, measure_univ, ENNReal.toReal_one]
    calc ((1 / 2) * (4 : ℝ)⁻¹ ^ m) * (torusMeasure m).real (Metric.ball x₀ r₀)
        ≤ ((1 / 2) * (4 : ℝ)⁻¹ ^ m) * 1 :=
          mul_le_mul_of_nonneg_left hvol_r₀_le1 (by positivity)
      _ = (1 / 2) * (torusMeasure m).real (Metric.ball x₀ (1 / 8)) := by rw [mul_one, hvol_18]
      _ ≤ (torusMeasure m).real
            (Metric.ball x₀ (1 / 8) ∩
              dyadicAnnulusUbiquityUnion A (returnUbiquityFn m n ε)
                (returnLowerSeq A ε c₁) (returnUpperSeq A ε) i) := hi₀ i hi
      _ ≤ (torusMeasure m).real
            (Metric.ball x₀ r₀ ∩
              dyadicAnnulusUbiquityUnion A (returnUbiquityFn m n ε)
                (returnLowerSeq A ε c₁) (returnUpperSeq A ε) i) :=
          measureReal_mono (inter_subset_inter_left _ hball_sub)

end

end Papers.arxiv_2306_00847

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alon Agin, "Constructing Displacement
   Vectors", arXiv:2308.03049, https://arxiv.org/abs/2308.03049, DOI:
   https://doi.org/10.2140/cnt.2024.13.239. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import Papers.arxiv_2308_03049.StepCylinder
/-!
# Finite-Stage Sequence Extractors and Inductive Prefix Extension
Extracts finite-stage approximation sequences `(stepSeqQ w, stepSeqP w)` from `ℕ → Fin 3 → ℤ`,
packages the finite-prefix invariant `StepProps`, constructs the base triple
(`exists_base_stepProps`), and proves the unbounded inductive step extension
(`exists_two_ext_stepProps`) producing two distinct extensions for the binary-tree construction.

## Main declarations

- **Sequence extractors**: `stepSeqQ`, `stepSeqP`, `prevStepDisp`, together with `_def` / `_apply` /
  `update` invariance lemmas.
- **Prefix invariant & base**: `StepProps`, `exists_base_stepProps`.
- **Two-branch inductive extension**: `exists_two_ext_stepProps`.

## Source correspondence

- `main.tex`, lines 498–546, 1277–1542: base triple, prefix
  invariant, and inductive step construction for `(2.1)`–`(2.7)` and $\mathbb{Z}^3$-bases.

-/

@[expose] public section

open Filter Matrix Metric Set Topology

namespace Papers.arxiv_2308_03049

/-! ### Section 1: Sequence Extractors, Prefix Invariant, and Base Case -/

section PrefixInvariant

/-- Extracts the `k`-th approximation denominator from an extended triple sequence `w` (offset by
`2` to accommodate base indices `w 0, w 1, w 2`). -/
def stepSeqQ (w : ℕ → Fin 3 → ℤ) (k : ℕ) : ℕ :=
  (w (k + 2) 0).toNat

/-- Definitional unfolding of `stepSeqQ`. -/
theorem stepSeqQ_def (w : ℕ → Fin 3 → ℤ) (k : ℕ) :
    stepSeqQ w k = (w (k + 2) 0).toNat := rfl

/-- Evaluation formula for `stepSeqQ`. -/
@[simp, grind =]
theorem stepSeqQ_apply (w : ℕ → Fin 3 → ℤ) (k : ℕ) :
    stepSeqQ w k = (w (k + 2) 0).toNat := rfl

/-- Extracts the `k`-th integer numerator pair from an extended triple sequence `w` (offset by `2`).
-/
def stepSeqP (w : ℕ → Fin 3 → ℤ) (k : ℕ) : Fin 2 → ℤ :=
  ![w (k + 2) 1, w (k + 2) 2]

/-- Definitional unfolding of `stepSeqP`. -/
theorem stepSeqP_def (w : ℕ → Fin 3 → ℤ) (k : ℕ) :
    stepSeqP w k = ![w (k + 2) 1, w (k + 2) 2] := rfl

/-- Evaluation formula for `stepSeqP`. -/
@[simp, grind =]
theorem stepSeqP_apply (w : ℕ → Fin 3 → ℤ) (k : ℕ) :
    stepSeqP w k = ![w (k + 2) 1, w (k + 2) 2] := rfl

/-- Displacement vector from stage `m + 1` relative to `approxVec (stepSeqQ w) (stepSeqP w) m`. -/
noncomputable def prevStepDisp (w : ℕ → Fin 3 → ℤ) (m : ℕ) : Fin 2 → ℝ :=
  (w (m + 1) 0 : ℝ) • approxVec (stepSeqQ w) (stepSeqP w) m -
    fun i : Fin 2 ↦ (w (m + 1) i.succ : ℝ)

/-- Definitional unfolding of `prevStepDisp`. -/
theorem prevStepDisp_def (w : ℕ → Fin 3 → ℤ) (m : ℕ) :
    prevStepDisp w m = (w (m + 1) 0 : ℝ) • approxVec (stepSeqQ w) (stepSeqP w) m -
      fun i : Fin 2 ↦ (w (m + 1) i.succ : ℝ) := rfl

/-- Recovering `w (k + 2)` from `approxLatVec (stepSeqQ w k) (stepSeqP w k)` when
`0 ≤ w (k + 2) 0`. -/
theorem approxLatVec_stepSeq {w : ℕ → Fin 3 → ℤ} {k : ℕ} (hk : 0 ≤ w (k + 2) 0) :
    approxLatVec (stepSeqQ w k) (stepSeqP w k) = w (k + 2) := by
  ext j
  fin_cases j
  · simp [stepSeqQ_apply, Int.toNat_of_nonneg hk]
  · rfl
  · rfl

/-- Casting `(stepSeqQ w k : ℤ)` equals `w (k + 2) 0` when `0 ≤ w (k + 2) 0`. -/
theorem stepSeqQ_cast {w : ℕ → Fin 3 → ℤ} {k : ℕ} (hk : 0 ≤ w (k + 2) 0) :
    (stepSeqQ w k : ℤ) = w (k + 2) 0 := by
  simp [stepSeqQ_apply, Int.toNat_of_nonneg hk]

/-- Updating `w` at index `n + 3` leaves `stepSeqQ w k` unchanged for `k ≤ n`. -/
theorem stepSeqQ_update_of_le {w : ℕ → Fin 3 → ℤ} {n : ℕ} (v : Fin 3 → ℤ) {k : ℕ}
    (hk : k ≤ n) : stepSeqQ (Function.update w (n + 3) v) k = stepSeqQ w k := by
  simp only [stepSeqQ_apply, Function.update_of_ne (show k + 2 ≠ n + 3 by omega)]

/-- Updating `w` at index `n + 3` leaves `stepSeqP w k` unchanged for `k ≤ n`. -/
theorem stepSeqP_update_of_le {w : ℕ → Fin 3 → ℤ} {n : ℕ} (v : Fin 3 → ℤ) {k : ℕ}
    (hk : k ≤ n) : stepSeqP (Function.update w (n + 3) v) k = stepSeqP w k := by
  simp only [stepSeqP_apply, Function.update_of_ne (show k + 2 ≠ n + 3 by omega)]

/-- Updating `w` at index `n + 3` leaves `approxVec` unchanged for `k ≤ n`. -/
theorem approxVec_update_of_le {w : ℕ → Fin 3 → ℤ} {n : ℕ} (v : Fin 3 → ℤ) {k : ℕ}
    (hk : k ≤ n) :
    approxVec (stepSeqQ (Function.update w (n + 3) v)) (stepSeqP (Function.update w (n + 3) v)) k =
      approxVec (stepSeqQ w) (stepSeqP w) k := by
  rw [approxVec_def, stepSeqQ_update_of_le v hk, stepSeqP_update_of_le v hk, ← approxVec_def]

/-- Updating `w` at index `n + 3` leaves `stepDisp` unchanged for `k ≤ n` and `j ≤ k + 1`. -/
theorem stepDisp_update_of_le {w : ℕ → Fin 3 → ℤ} {n : ℕ} (v : Fin 3 → ℤ) {k j : ℕ}
    (hk : k ≤ n) (hj : j ≤ k + 1) :
    stepDisp (stepSeqQ (Function.update w (n + 3) v)) (stepSeqP (Function.update w (n + 3) v)) k j =
      stepDisp (stepSeqQ w) (stepSeqP w) k j := by
  rw [stepDisp_def, approxVec_update_of_le v hk, stepSeqQ_update_of_le v (by omega : j - 1 ≤ n),
    stepSeqP_update_of_le v (by omega : j - 1 ≤ n), ← stepDisp_def]

/-- Updating `w` at index `n + 3` leaves `stepRadius` unchanged for `k ≤ n` and `j ≤ k + 1`. -/
theorem stepRadius_update_of_le {N : Seminorm ℝ (Fin 2 → ℝ)} {w : ℕ → Fin 3 → ℤ} {n : ℕ}
    (v : Fin 3 → ℤ) {k j : ℕ} (hk : k ≤ n) (hj : j ≤ k + 1) :
    stepRadius N (stepSeqQ (Function.update w (n + 3) v))
        (stepSeqP (Function.update w (n + 3) v)) k j =
      stepRadius N (stepSeqQ w) (stepSeqP w) k j := by
  simp [stepRadius_def, stepDisp_update_of_le v hk hj]

/-- Updating `w` at index `n + 3` leaves `stepCylinder` unchanged for `k ≤ n` and `j ≤ k`. -/
theorem stepCylinder_update_of_le {N : Seminorm ℝ (Fin 2 → ℝ)} {w : ℕ → Fin 3 → ℤ} {n : ℕ}
    (v : Fin 3 → ℤ) {k j : ℕ} (hk : k ≤ n) (hj : j ≤ k) :
    stepCylinder N (stepSeqQ (Function.update w (n + 3) v))
        (stepSeqP (Function.update w (n + 3) v)) k j =
      stepCylinder N (stepSeqQ w) (stepSeqP w) k j := by
  simp only [stepCylinder_def, TauCeti.bestApproxCylinder_def, approxVec_update_of_le v hk,
    stepSeqQ_update_of_le v (hj.trans hk),
    show stepSeqQ (Function.update w (n + 3) v) (j - 1) = stepSeqQ w (j - 1) from
      stepSeqQ_update_of_le v (by omega),
    show stepSeqP (Function.update w (n + 3) v) (j - 1) = stepSeqP w (j - 1) from
      stepSeqP_update_of_le v (by omega)]

/-- Evaluation of `prevStepDisp w 0` when `w 1 0 = 0`. -/
theorem prevStepDisp_zero {w : ℕ → Fin 3 → ℤ} (hw : w 1 0 = 0) :
    prevStepDisp w 0 = -fun i : Fin 2 ↦ (w 1 i.succ : ℝ) := by
  ext i; simp [prevStepDisp_def, hw]

/-- Identification of `prevStepDisp w m` with `stepDisp (stepSeqQ w) (stepSeqP w) m m` for
`1 ≤ m`. -/
theorem prevStepDisp_eq_stepDisp {w : ℕ → Fin 3 → ℤ} {m : ℕ} (hm : 1 ≤ m)
    (hpos : 0 ≤ w (m + 1) 0) :
    prevStepDisp w m = stepDisp (stepSeqQ w) (stepSeqP w) m m := by
  have hm1 : m - 1 + 2 = m + 1 := by omega
  have hqeq : ((w (m + 1) 0).toNat : ℝ) = (w (m + 1) 0 : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hpos
  ext i
  simp only [prevStepDisp_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, stepDisp_apply,
    stepSeqQ_apply, stepSeqP_apply, hm1, hqeq]
  fin_cases i <;> rfl

/-- Finite-stage induction invariant on an extended sequence `w : ℕ → Fin 3 → ℤ` up to stage `n`.
-/
structure StepProps (N : Seminorm ℝ (Fin 2 → ℝ)) (θ δ : ℝ) (I : ℕ → Set ℝ)
    (m : ℕ) (z : ℕ → ℕ) (n : ℕ) (w : ℕ → Fin 3 → ℤ) : Prop where
  /-- First coordinate of `w 0` vanishes. -/
  w0_fst : w 0 0 = 0
  /-- First coordinate of `w 1` vanishes. -/
  w1_fst : w 1 0 = 0
  /-- Base anchor `w 2 = ![1, 0, 0]`. -/
  w2_eq : w 2 = ![1, 0, 0]
  /-- Positivity of `w (k + 2) 0` for `k ≤ n`. -/
  fst_pos : ∀ k : ℕ, k ≤ n → 0 < w (k + 2) 0
  /-- Superlinear denominator growth for `1 ≤ k ≤ n`. -/
  growth : ∀ k : ℕ, 1 ≤ k → k ≤ n → k * stepSeqQ w (k - 1) < stepSeqQ w k
  /-- Consecutive triples form `ℤ³`-bases for `k ≤ n`. -/
  basis : ∀ k : ℕ, k ≤ n → IsIntLatticeBasis3 (w (k + 2)) (w (k + 1)) (w k)
  /-- Congruence target condition modulo `m` for `k ≤ n`. -/
  congr : ∀ k : ℕ, k ≤ n → (w (k + 2) 0 : ℤ) ≡ congrTargetExt z k [ZMOD m]
  /-- Base displacement direction lies in `interior (coneRegion θ δ)`. -/
  baseDisp_cone : -prevStepDisp w 0 ∈ interior (coneRegion θ δ)
  /-- First coordinate of `prevStepDisp w 0` is nonzero. -/
  baseDisp_ne0 : (prevStepDisp w 0) 0 ≠ 0
  /-- Second coordinate of `prevStepDisp w 0` is nonzero. -/
  baseDisp_ne1 : (prevStepDisp w 0) 1 ≠ 0
  /-- Exact integer-point set on diagonal step cylinders. -/
  cyl_self : ∀ k : ℕ, 1 ≤ k → k ≤ n →
    stepCylinder N (stepSeqQ w) (stepSeqP w) k k ∩ Set.range intVecToCyl =
      intVecToCyl '' {w (k + 2), w (k + 1), w (k + 2) - w (k + 1), 0}
  /-- Exact integer-point set on off-diagonal step cylinders. -/
  cyl_prev : ∀ k j : ℕ, 1 ≤ j → j < k → k ≤ n →
    stepCylinder N (stepSeqQ w) (stepSeqP w) k j ∩ Set.range intVecToCyl =
      intVecToCyl '' {w (j + 2), w (j + 1), 0}
  /-- Interior disjointness of all step cylinders from integer lattice points. -/
  cyl_disj : ∀ k j : ℕ, 1 ≤ j → j ≤ k → k ≤ n →
    Disjoint (interior (stepCylinder N (stepSeqQ w) (stepSeqP w) k j)) (Set.range intVecToCyl)
  /-- Strict halving of step radii. -/
  rad_dec : ∀ k j : ℕ, 1 ≤ j → j ≤ k → k ≤ n →
    2 * stepRadius N (stepSeqQ w) (stepSeqP w) k j <
      N (if j = 1 then -prevStepDisp w 0 else stepDisp (stepSeqQ w) (stepSeqP w) k (j - 1))
  /-- Normalized step radii lie in `interior (I (j - 1))`. -/
  len_mem : ∀ k j : ℕ, 1 ≤ j → j ≤ k → k ≤ n →
    Real.sqrt (stepSeqQ w j : ℝ) * stepRadius N (stepSeqQ w) (stepSeqP w) k j ∈ interior (I (j - 1))
  /-- Dyadic Cauchy step bound `2 ^ (-k)`. -/
  cauchy : ∀ k : ℕ, 1 ≤ k → k ≤ n →
    N (approxVec (stepSeqQ w) (stepSeqP w) k - approxVec (stepSeqQ w) (stepSeqP w) (k - 1)) <
      (2 : ℝ) ^ (-(k : ℤ))
  /-- Step displacements stay in `interior (coneRegion θ δ)` with nonzero coordinates. -/
  disp_cone : ∀ k j : ℕ, 1 ≤ j → j ≤ k → k ≤ n →
    stepDisp (stepSeqQ w) (stepSeqP w) k j ∈ interior (coneRegion θ δ) ∧
      stepDisp (stepSeqQ w) (stepSeqP w) k j 0 ≠ 0 ∧
      stepDisp (stepSeqQ w) (stepSeqP w) k j 1 ≠ 0
  /-- Consecutive step displacements lie in opposite quadrants. -/
  disp_opp : ∀ k j : ℕ, 1 ≤ j → j + 1 ≤ k → k ≤ n →
    InOppositeQuadrants (stepDisp (stepSeqQ w) (stepSeqP w) k j)
      (stepDisp (stepSeqQ w) (stepSeqP w) k (j + 1))
  /-- Dyadic margin stability bound across stages `k > j`. -/
  disp_margin : ∀ k j : ℕ, 1 ≤ j → j < k → k ≤ n → ∀ i : Fin 2,
    |stepDisp (stepSeqQ w) (stepSeqP w) k j i - stepDisp (stepSeqQ w) (stepSeqP w) (k - 1) j i| ≤
      (1 / (2 : ℝ) ^ (k - j + 1)) * |stepDisp (stepSeqQ w) (stepSeqP w) j j i|

/-- Constructs a base sequence satisfying `StepProps` at stage `0` for any cone `(θ, δ)` with
`0 < δ`. -/
theorem exists_base_stepProps (N : Seminorm ℝ (Fin 2 → ℝ)) (θ : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (I : ℕ → Set ℝ) (m : ℕ) (z : ℕ → ℕ) :
    ∃ w : ℕ → Fin 3 → ℤ, StepProps N θ δ I m z 0 w := by
  obtain ⟨p₁, p₂, _, hp1_0, hp1_1, hp1_mem, hbas⟩ := exists_intLatticeBasis3_base θ hδ
  let w : ℕ → Fin 3 → ℤ := fun k ↦
    match k with
    | 0 => ![0, p₂ 0, p₂ 1]
    | 1 => ![0, p₁ 0, p₁ 1]
    | _ => ![1, 0, 0]
  have hprev : -prevStepDisp w 0 = fun i : Fin 2 ↦ (p₁ i : ℝ) := by
    rw [prevStepDisp_zero (w := w) rfl, neg_neg]
    ext i; fin_cases i <;> rfl
  refine ⟨w, rfl, rfl, rfl, fun k hk ↦ ?_, fun k hk1 hk ↦ by omega, fun k hk ↦ ?_,
    fun k hk ↦ ?_, hprev ▸ hp1_mem, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain rfl : k = 0 := by omega
    norm_num [w]
  · obtain rfl : k = 0 := by omega
    simpa [w] using hbas
  · obtain rfl : k = 0 := by omega
    simp [w]
  · rw [show (prevStepDisp w 0) 0 = -(p₁ 0 : ℝ) by
      simpa using congr_fun (congrArg Neg.neg hprev) 0]
    exact neg_ne_zero.mpr (Int.cast_ne_zero.mpr hp1_0)
  · rw [show (prevStepDisp w 0) 1 = -(p₁ 1 : ℝ) by
      simpa using congr_fun (congrArg Neg.neg hprev) 1]
    exact neg_ne_zero.mpr (Int.cast_ne_zero.mpr hp1_1)
  all_goals intro k; intros; omega

end PrefixInvariant

/-! ### Section 2: Inductive Step Extension Helpers and Two-Branch Selection -/

section InductiveStep

private lemma Ioo_subset_Icc_bounds {a b M : ℝ} (hab : a < b) (hsub : Set.Ioo a b ⊆ Set.Icc 0 M) :
    0 ≤ a ∧ b ≤ M := by
  have h1 : ∀ ε : ℝ, 0 < ε → ε < (b - a) / 2 → 0 ≤ a + ε ∧ a + ε ≤ M := fun ε hε hlt ↦
    hsub ⟨by linarith, by linarith⟩
  have ha : 0 ≤ a := by
    by_contra hlt
    push Not at hlt
    have hε : 0 < min (-a / 2) ((b - a) / 4) := lt_min (by linarith) (by linarith)
    have hlt2 : min (-a / 2) ((b - a) / 4) < (b - a) / 2 :=
      (min_le_right _ _).trans_lt (by linarith)
    linarith [(h1 _ hε hlt2).1, min_le_left (-a / 2) ((b - a) / 4)]
  have hb : b ≤ M := by
    by_contra hgt
    push Not at hgt
    have hε : 0 < min ((b - M) / 2) ((b - a) / 4) := lt_min (by linarith) (by linarith)
    have hlt2 : min ((b - M) / 2) ((b - a) / 4) < (b - a) / 2 :=
      (min_le_right _ _).trans_lt (by linarith)
    have hmem : b - min ((b - M) / 2) ((b - a) / 4) ∈ Set.Ioo a b :=
      ⟨by linarith [min_le_right ((b - M) / 2) ((b - a) / 4)], by linarith⟩
    linarith [(hsub hmem).2, min_le_left ((b - M) / 2) ((b - a) / 4)]
  exact ⟨ha, hb⟩

private lemma seminorm_continuous_local {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ)) : Continuous N := by
  let C : ℝ := ∑ i : Fin d, N (Pi.single i (1 : ℝ))
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ apply_nonneg N _
  refine (LipschitzWith.of_dist_le_mul (K := C.toNNReal) fun x y ↦ ?_).continuous
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal C hC]
  have htri (a b : Fin d → ℝ) : N a - N b ≤ N (a - b) := by
    have h := map_add_le_add N (a - b) b; rw [sub_add_cancel] at h; linarith
  have habs : |N x - N y| ≤ N (x - y) :=
    abs_sub_le_iff.mpr ⟨htri x y, by rw [map_sub_rev N x y]; exact htri y x⟩
  refine habs.trans ?_
  have hx : x - y = ∑ i : Fin d, (x - y) i • Pi.single i (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  calc N (x - y) = N (∑ i : Fin d, (x - y) i • Pi.single i (1 : ℝ)) := by conv_lhs => rw [hx]
    _ ≤ ∑ i : Fin d, N ((x - y) i • Pi.single i (1 : ℝ)) :=
        Finset.le_sum_of_subadditive N (map_zero N).le (map_add_le_add N) _ _
    _ = ∑ i : Fin d, |(x - y) i| * N (Pi.single i (1 : ℝ)) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [map_smul_eq_mul, Real.norm_eq_abs]
    _ ≤ ∑ i : Fin d, ‖x - y‖ * N (Pi.single i (1 : ℝ)) := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (norm_le_pi_norm (x - y) i) (apply_nonneg N _)
    _ = C * ‖x - y‖ := by rw [← Finset.mul_sum, mul_comm]

private lemma stepDisp_cand_eq_ray (w₁ w₂ w₃ : Fin 3 → ℤ) (hq1 : (w₁ 0 : ℝ) ≠ 0)
    (sTot iTot σ : ℤ) (hqC : ((sTot • w₁ + iTot • w₂ + σ • w₃) 0 : ℝ) ≠ 0) :
    let wC := sTot • w₁ + iTot • w₂ + σ • w₃
    let vC : Fin 2 → ℝ := ((wC 0 : ℝ)⁻¹) • fun i : Fin 2 ↦ (wC i.succ : ℝ)
    let uP : Fin 2 → ℝ := (w₂ 0 : ℝ) • (((w₁ 0 : ℝ)⁻¹) • fun i : Fin 2 ↦ (w₁ i.succ : ℝ)) -
      fun i : Fin 2 ↦ (w₂ i.succ : ℝ)
    (w₁ 0 : ℝ) • vC - (fun i : Fin 2 ↦ (w₁ i.succ : ℝ)) =
      (wC 0 : ℝ)⁻¹ • ((iTot : ℝ) • (-(w₁ 0 : ℝ) • uP) +
        (σ : ℝ) • ((w₁ 0 : ℝ) • (fun i : Fin 2 ↦ (w₃ i.succ : ℝ)) -
          (w₃ 0 : ℝ) • (fun i : Fin 2 ↦ (w₁ i.succ : ℝ)))) := by
  intro wC vC uP
  have hqC_eq : (wC 0 : ℝ) =
      (sTot : ℝ) * (w₁ 0 : ℝ) + (iTot : ℝ) * (w₂ 0 : ℝ) + (σ : ℝ) * (w₃ 0 : ℝ) := by
    simp [wC]
  ext i
  apply mul_left_cancel₀ hqC
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply, vC, uP]
  have hwC_i : (wC i.succ : ℝ) =
      (sTot : ℝ) * (w₁ i.succ : ℝ) + (iTot : ℝ) * (w₂ i.succ : ℝ) +
        (σ : ℝ) * (w₃ i.succ : ℝ) := by
    simp [wC]
  have hqC_def : ((sTot • w₁ + iTot • w₂ + σ • w₃) 0 : ℝ) = (wC 0 : ℝ) := rfl
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul] at hqC_def ⊢
  rw [show (sTot : ℝ) * (w₁ 0 : ℝ) + (iTot : ℝ) * (w₂ 0 : ℝ) + (σ : ℝ) * (w₃ 0 : ℝ) = (wC 0 : ℝ)
    from hqC_def]
  rw [mul_sub, mul_left_comm (wC 0 : ℝ) (w₁ 0 : ℝ), mul_inv_cancel_left₀ hqC,
    mul_inv_cancel_left₀ hqC]
  have hneg : -(w₁ 0 : ℝ) * ((w₂ 0 : ℝ) * ((w₁ 0 : ℝ)⁻¹ * (w₁ i.succ : ℝ)) - (w₂ i.succ : ℝ)) =
      -(w₂ 0 : ℝ) * (w₁ i.succ : ℝ) + (w₁ 0 : ℝ) * (w₂ i.succ : ℝ) := by
    rw [mul_sub, neg_mul, neg_mul, mul_left_comm (w₁ 0 : ℝ) (w₂ 0 : ℝ),
      mul_inv_cancel_left₀ hq1]
    ring
  rw [hneg, hwC_i, hqC_eq]
  ring

private lemma congrTargetExt_step_prev {N : Seminorm ℝ (Fin 2 → ℝ)} {θ δ : ℝ} {I : ℕ → Set ℝ}
    {m : ℕ} {z : ℕ → ℕ} {n : ℕ} (hn : 1 ≤ n) {w : ℕ → Fin 3 → ℤ}
    (hw : StepProps N θ δ I m z (n - 1) w) :
    (w (n + 1) 0 : ℤ) ≡ congrTargetExt z ((n : ℤ) - 1) [ZMOD m] ∧
      (w n 0 : ℤ) ≡ congrTargetExt z ((n : ℤ) - 2) [ZMOD m] ∧
      (w (n - 1) 0 : ℤ) ≡ congrTargetExt z ((n : ℤ) - 3) [ZMOD m] := by
  rcases (by omega : n = 1 ∨ n = 2 ∨ 3 ≤ n) with rfl | rfl | hn3
  · simp [hw.w2_eq, hw.w1_fst, hw.w0_fst]
  · refine ⟨?_, ?_, ?_⟩
    · simpa [show ((2 : ℕ) : ℤ) - 1 = (1 : ℤ) by norm_num] using hw.congr 1 (by omega)
    · simp [hw.w2_eq]
    · simp [hw.w1_fst]
  · refine ⟨?_, ?_, ?_⟩
    · rw [show n + 1 = n - 1 + 2 by omega]
      simpa [show (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) by omega] using hw.congr (n - 1) (by omega)
    · rw [show n = n - 2 + 2 by omega]
      simpa [show (n : ℤ) - 2 = ((n - 2 : ℕ) : ℤ) by omega] using hw.congr (n - 2) (by omega)
    · rw [show n - 1 = n - 3 + 2 by omega]
      simpa [show (n : ℤ) - 3 = ((n - 3 : ℕ) : ℤ) by omega] using hw.congr (n - 3) (by omega)

private lemma ext_cand_self_ray_ev {N : Seminorm ℝ (Fin 2 → ℝ)} (hN : N.IsDefinite)
    {c : ℝ} (D : ℝ) {θ δ H : ℝ} (hc : 0 < c) (hH : 0 < H) {I : ℕ → Set ℝ} {m : ℕ} {z : ℕ → ℕ}
    {w₁ w₂ w₃ : Fin 3 → ℤ} (hq₁R_pos : 0 < (w₁ 0 : ℝ))
    {sTot iTot : ℕ → ℤ} {σ : ℤ} {wCand : ℕ → Fin 3 → ℤ}
    (hwCand_def : ∀ k, wCand k = sTot k • w₁ + iTot k • w₂ + σ • w₃)
    {uPrev vPrev : Fin 2 → ℝ} (hvPrev_eq : vPrev = ((w₁ 0 : ℝ)⁻¹) • fun i : Fin 2 ↦ (w₁ i.succ : ℝ))
    (huPrev_eq : uPrev = (w₂ 0 : ℝ) • (((w₁ 0 : ℝ)⁻¹) • fun i : Fin 2 ↦ (w₁ i.succ : ℝ)) -
      fun i : Fin 2 ↦ (w₂ i.succ : ℝ))
    (huPrev_props : -uPrev ∈ interior (coneRegion θ δ) ∧ uPrev 0 ≠ 0 ∧ uPrev 1 ≠ 0)
    {vCand : ℕ → Fin 2 → ℝ}
    (hvCand_def : ∀ k, vCand k = ((wCand k 0 : ℝ)⁻¹) • fun i : Fin 2 ↦ (wCand k i.succ : ℝ))
    (hv_tend : Tendsto vCand atTop (𝓝 vPrev))
    (hiTot_tend : Tendsto (fun k : ℕ ↦ (iTot k : ℝ)) atTop atTop)
    {Qthr : ℤ} (hq_ev : ∀ᶠ k : ℕ in atTop, Qthr < wCand k 0) (hq_thr_pos : 0 ≤ Qthr)
    {n : ℕ} {w : ℕ → Fin 3 → ℤ} (hw : StepProps N θ δ I m z (n - 1) w)
    (hw₂_eq : w₂ = w n) :
    let dispCand : ℕ → Fin 2 → ℝ := fun k ↦ (w₁ 0 : ℝ) • vCand k - fun i : Fin 2 ↦ (w₁ i.succ : ℝ)
    (∀ᶠ k : ℕ in atTop, dispCand k ≠ 0) ∧
      Tendsto (fun k ↦ unitDir N (dispCand k)) atTop (𝓝 (unitDir N (-uPrev))) ∧
      (∀ᶠ k : ℕ in atTop, dispCand k ∈ interior (coneRegion θ δ) ∧
        dispCand k 0 ≠ 0 ∧ dispCand k 1 ≠ 0) ∧
      (∀ᶠ k : ℕ in atTop, D * diagQuadEllipsoid c hc.le (dispCand k) / Real.sqrt c < H) ∧
      (∀ᶠ k : ℕ in atTop, 2 * N (dispCand k) <
        N (if n = 1 then -prevStepDisp w 0
           else (w n 0 : ℝ) • vCand k - fun i : Fin 2 ↦ (w n i.succ : ℝ))) ∧
      (∀ᶠ k : ℕ in atTop, N (vCand k - vPrev) < (2 : ℝ) ^ (-(n : ℤ))) := by
  intro dispCand
  have huPrev_ne : uPrev ≠ 0 := fun h0 ↦ huPrev_props.2.1 (by simp [h0])
  have hdisp_eq (k : ℕ) : dispCand k = (w₁ 0 : ℝ) • (vCand k - vPrev) := by
    ext i; simp only [dispCand, hvPrev_eq, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_sub, mul_inv_cancel_left₀ hq₁R_pos.ne']
  have hdisp_tend0 : Tendsto dispCand atTop (𝓝 (0 : Fin 2 → ℝ)) := by
    have hsub : Tendsto (fun k ↦ vCand k - vPrev) atTop (𝓝 (0 : Fin 2 → ℝ)) := by
      simpa [sub_self] using hv_tend.sub (tendsto_const_nhds (x := vPrev))
    have hsmul : Tendsto (fun k ↦ (w₁ 0 : ℝ) • (vCand k - vPrev)) atTop (𝓝 (0 : Fin 2 → ℝ)) := by
      simpa [smul_zero] using (tendsto_const_nhds (x := (w₁ 0 : ℝ))).smul hsub
    exact hsmul.congr fun k ↦ (hdisp_eq k).symm
  let mainDir : Fin 2 → ℝ := -(w₁ 0 : ℝ) • uPrev
  let restVec : Fin 2 → ℝ := (σ : ℝ) •
    ((w₁ 0 : ℝ) • (fun i : Fin 2 ↦ (w₃ i.succ : ℝ)) -
      (w₃ 0 : ℝ) • (fun i : Fin 2 ↦ (w₁ i.succ : ℝ)))
  let rayB : ℕ → Fin 2 → ℝ := fun k ↦ (iTot k : ℝ) • mainDir + restVec
  have hmainDir_ne : mainDir ≠ 0 := smul_ne_zero (neg_ne_zero.mpr hq₁R_pos.ne') huPrev_ne
  have hray_ne : ∀ᶠ k : ℕ in atTop, rayB k ≠ 0 :=
    eventually_ne_zero_of_ray hmainDir_ne (Eventually.of_forall fun _ ↦ rfl) hiTot_tend
      isBoundedUnder_const
  have hray_dir : Tendsto (fun k ↦ unitDir N (rayB k)) atTop (𝓝 (unitDir N mainDir)) :=
    tendsto_unitDir_of_ray hN hmainDir_ne (Eventually.of_forall fun _ ↦ rfl) hiTot_tend
      isBoundedUnder_const
  have hunitDir_main : unitDir N mainDir = unitDir N (-uPrev) := by
    simpa [mainDir, neg_smul] using unitDir_smul_of_pos N hq₁R_pos (-uPrev)
  have hdisp_dir_ev : ∀ᶠ k : ℕ in atTop,
      dispCand k ≠ 0 ∧ unitDir N (dispCand k) = unitDir N (rayB k) := by
    filter_upwards [hq_ev, hray_ne] with k hqk hrb
    have hqC_pos : 0 < wCand k 0 := lt_of_le_of_lt hq_thr_pos hqk
    have hqCR_pos : (0 : ℝ) < (wCand k 0 : ℝ) := Int.cast_pos.mpr hqC_pos
    have hd_eq : dispCand k = (wCand k 0 : ℝ)⁻¹ • rayB k := by
      have hp := stepDisp_cand_eq_ray w₁ w₂ w₃ hq₁R_pos.ne' (sTot k) (iTot k) σ
        (by rw [← hwCand_def k]; exact hqCR_pos.ne')
      have hdC : dispCand k = (w₁ 0 : ℝ) • (((wCand k 0 : ℝ)⁻¹) •
          fun i : Fin 2 ↦ (wCand k i.succ : ℝ)) - fun i : Fin 2 ↦ (w₁ i.succ : ℝ) := by
        ext i; simp [dispCand, hvCand_def]
      dsimp only at hp
      rw [← hwCand_def k, ← hdC] at hp
      rw [hp]; simp only [rayB, mainDir, restVec, huPrev_eq]
    refine ⟨hd_eq ▸ smul_ne_zero (inv_ne_zero hqCR_pos.ne') hrb, ?_⟩
    rw [hd_eq, unitDir_smul_of_pos N (inv_pos.mpr hqCR_pos)]
  have hdisp_ne_ev : ∀ᶠ k : ℕ in atTop, dispCand k ≠ 0 := hdisp_dir_ev.mono fun _ h ↦ h.1
  have hdisp_dir : Tendsto (fun k ↦ unitDir N (dispCand k)) atTop (𝓝 (unitDir N (-uPrev))) :=
    (hunitDir_main ▸ hray_dir).congr' (hdisp_dir_ev.mono fun _ h ↦ h.2.symm)
  have hcone_self_ev : ∀ᶠ k : ℕ in atTop,
      dispCand k ∈ interior (coneRegion θ δ) ∧ dispCand k 0 ≠ 0 ∧ dispCand k 1 ≠ 0 := by
    have hmem := eventually_mem_interior_coneRegion_of_tendsto_unitDir hN huPrev_props.1
      (neg_ne_zero.mpr huPrev_ne) hdisp_ne_ev hdisp_dir
    have hNu_pos : 0 < N (-uPrev) := hN.pos_of_ne_zero (neg_ne_zero.mpr huPrev_ne)
    have hc_ne (i : Fin 2) (hi : (-uPrev) i ≠ 0) :
        ∀ᶠ k : ℕ in atTop, unitDir N (dispCand k) i ≠ 0 :=
      ((continuous_apply i).continuousAt.tendsto.comp hdisp_dir).eventually_ne
        (mul_ne_zero (inv_ne_zero hNu_pos.ne') hi)
    filter_upwards [hmem, hdisp_ne_ev, hc_ne 0 (neg_ne_zero.mpr huPrev_props.2.1),
      hc_ne 1 (neg_ne_zero.mpr huPrev_props.2.2)] with k hm _ h0 h1
    refine ⟨hm, fun hz0 ↦ h0 (by simp [unitDir_apply, hz0]),
      fun hz1 ↦ h1 (by simp [unitDir_apply, hz1])⟩
  have hsmall_ev : ∀ᶠ k : ℕ in atTop,
      D * diagQuadEllipsoid c hc.le (dispCand k) / Real.sqrt c < H := by
    have hc0 := (seminorm_continuous_local (diagQuadEllipsoid c hc.le)).continuousAt.tendsto.comp
      hdisp_tend0
    rw [map_zero] at hc0
    exact (by simpa using (hc0.const_mul D).div_const (Real.sqrt c) :
      Tendsto (fun k ↦ D * diagQuadEllipsoid c hc.le (dispCand k) / Real.sqrt c)
        atTop (𝓝 0)).eventually (gt_mem_nhds hH)
  have hrad_self_ev : ∀ᶠ k : ℕ in atTop, 2 * N (dispCand k) <
      N (if n = 1 then -prevStepDisp w 0
         else (w n 0 : ℝ) • vCand k - fun i : Fin 2 ↦ (w n i.succ : ℝ)) := by
    have hLHS : Tendsto (fun k ↦ 2 * N (dispCand k)) atTop (𝓝 0) := by
      have hc0 := (seminorm_continuous_local N).continuousAt.tendsto.comp hdisp_tend0
      rw [map_zero] at hc0; simpa using hc0.const_mul 2
    by_cases hn1 : n = 1
    · subst hn1
      have hpos : 0 < N (-prevStepDisp w 0) :=
        hN.pos_of_ne_zero (neg_ne_zero.mpr fun h0 ↦ hw.baseDisp_ne0 (by simp [h0]))
      simpa using hLHS.eventually (gt_mem_nhds hpos)
    · have hRHS : Tendsto (fun k ↦
          N ((w n 0 : ℝ) • vCand k - fun i : Fin 2 ↦ (w n i.succ : ℝ))) atTop (𝓝 (N uPrev)) := by
        have h1 : Tendsto (fun k ↦ (w n 0 : ℝ) • vCand k - fun i : Fin 2 ↦ (w n i.succ : ℝ))
            atTop (𝓝 uPrev) := by
          have hu_lim : (w n 0 : ℝ) • vPrev - (fun i : Fin 2 ↦ (w n i.succ : ℝ)) = uPrev := by
            rw [huPrev_eq, hvPrev_eq, hw₂_eq]
          rw [← hu_lim]
          exact (tendsto_const_nhds.smul hv_tend).sub tendsto_const_nhds
        exact (seminorm_continuous_local N).continuousAt.tendsto.comp h1
      have hsub := hRHS.sub hLHS; rw [sub_zero] at hsub
      exact (hsub.eventually (lt_mem_nhds (hN.pos_of_ne_zero huPrev_ne))).mono fun k hk ↦ by
        simp [hn1]; linarith
  have hcauchy_ev : ∀ᶠ k : ℕ in atTop, N (vCand k - vPrev) < (2 : ℝ) ^ (-(n : ℤ)) := by
    have hcomp := (seminorm_continuous_local N).continuousAt.tendsto.comp
      (hv_tend.sub (tendsto_const_nhds (x := vPrev)))
    rw [sub_self, map_zero] at hcomp
    exact hcomp.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℤ))))
  exact ⟨hdisp_ne_ev, hdisp_dir, hcone_self_ev, hsmall_ev, hrad_self_ev, hcauchy_ev⟩

private lemma ext_cand_self_len_ev {N : Seminorm ℝ (Fin 2 → ℝ)} (hN : N.IsDefinite)
    {G : GL (Fin 3) ℝ} {c D q₁ q₂ L H t₀ ε Dtilde a b : ℝ} (hc : 0 < c) (hD : 1 ≤ D)
    (hq₁_pos : 0 < q₁) (hq₂_nn : 0 ≤ q₂) (hL : 0 < L) (hH : 0 < H) (ht₀ : t₀ ∈ Set.Ioo 0 1)
    (hε : 0 < ε) (hqLH : q₁ * L * H = 1)
    (hG2 : ∀ u, diagQuadEllipsoid c hc.le ((lowerRightBlock G.1).mulVec u) =
      diagQuadEllipsoid c hc.le u)
    {w₁ : Fin 3 → ℤ} (hq1 : 0 < w₁ 0) (hq1_cast : (w₁ 0 : ℝ) = q₁)
    (hG_w₁ : G.1.mulVec (fun j ↦ (w₁ j : ℝ)) = ![(w₁ 0 : ℝ), 0, 0])
    {uPrev : Fin 2 → ℝ} (huPrev_ne : uPrev ≠ 0)
    (hDtilde_eq : Dtilde = N uPrev / diagQuadEllipsoid c hc.le uPrev) (ha : 0 ≤ a) (hab : a < b)
    (hYL_mem : Dtilde ^ 2 * (rectY c D L t₀ / L) ∈ Set.Ioo (a ^ 2) (b ^ 2))
    {I_n1 : Set ℝ} (hIeq : I_n1 = Set.Ioo a b)
    {κ : ℕ → ℕ} (hκ_mono : StrictMono κ) {xy : ℕ → ℝ × ℝ}
    (hxy_mem : ∀ k : ℕ, xy k ∈ rectK c D q₁ q₂ L t₀ ε (κ k))
    {wCand : ℕ → Fin 3 → ℤ} {yPrime : ℕ → ℝ}
    (hxy_f2 : ∀ k : ℕ, f2Map c q₁ H hc.le (xy k) = ((wCand k 0 : ℝ), ![yPrime k, H]))
    (hG_wCand : ∀ k : ℕ, G.1.mulVec (fun j ↦ (wCand k j : ℝ)) = ![(wCand k 0 : ℝ), yPrime k, H])
    {Qthr : ℤ} (hq_ev : ∀ᶠ k : ℕ in atTop, Qthr < wCand k 0) (hq_thr_pos : 0 ≤ Qthr)
    (dispCand : ℕ → Fin 2 → ℝ) (vCand : ℕ → Fin 2 → ℝ)
    (hvCand_def : ∀ k, vCand k = ((wCand k 0 : ℝ)⁻¹) • fun i : Fin 2 ↦ (wCand k i.succ : ℝ))
    (hdisp_def : ∀ k, dispCand k = (w₁ 0 : ℝ) • vCand k - fun i : Fin 2 ↦ (w₁ i.succ : ℝ))
    (hdisp_ne_ev : ∀ᶠ k : ℕ in atTop, dispCand k ≠ 0)
    (hdisp_dir : Tendsto (fun k ↦ unitDir N (dispCand k)) atTop (𝓝 (unitDir N (-uPrev)))) :
    ∀ᶠ k : ℕ in atTop, Real.sqrt (wCand k 0 : ℝ) * N (dispCand k) ∈ interior I_n1 := by
  have hdiag_uP_pos : 0 < diagQuadEllipsoid c hc.le uPrev :=
    (isDefinite_diagQuadEllipsoid hc).pos_of_ne_zero huPrev_ne
  have hDtilde_pos : 0 < Dtilde := by
    rw [hDtilde_eq]; exact div_pos (hN.pos_of_ne_zero huPrev_ne) hdiag_uP_pos
  have hy_tend : Tendsto (fun k ↦ (xy k).2) atTop (𝓝 (rectY c D L t₀)) := by
    have hlo (k : ℕ) : rectY c D L t₀ - rectDelta c D q₁ q₂ L t₀ ε (κ k) ≤ (xy k).2 :=
      ((mem_rectK_iff _ _ _ _ _ _ _ _ _).mp (hxy_mem k)).2.2.1
    have hhi (k : ℕ) : (xy k).2 ≤ rectY c D L t₀ :=
      ((mem_rectK_iff _ _ _ _ _ _ _ _ _).mp (hxy_mem k)).2.2.2
    have hd0 := (tendsto_rectDelta_zero (q₂ := q₂) hc hD hq₁_pos hL ht₀.1 ε).comp
      hκ_mono.tendsto_atTop
    have hlt := (tendsto_const_nhds (x := rectY c D L t₀)).sub hd0
    rw [sub_zero] at hlt
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlt tendsto_const_nhds hlo hhi
  have hlam_tend : Tendsto (fun k ↦ diagQuadEllipsoid c hc.le (unitDir N (dispCand k)))
      atTop (𝓝 Dtilde⁻¹) := by
    have hc0 := (seminorm_continuous_local (diagQuadEllipsoid c hc.le)).continuousAt.tendsto.comp
      hdisp_dir
    have heq : diagQuadEllipsoid c hc.le (unitDir N (-uPrev)) = Dtilde⁻¹ := by
      rw [hDtilde_eq, unitDir_neg, map_neg_eq_map, unitDir_def, map_smul_eq_mul,
        Real.norm_of_nonneg (inv_nonneg.mpr (apply_nonneg N _)), inv_eq_one_div]
      have hNu : 0 < N uPrev := hN.pos_of_ne_zero huPrev_ne
      field_simp [hNu.ne', hdiag_uP_pos.ne']
    rwa [heq] at hc0
  have hprod_tend : Tendsto (fun k ↦ (wCand k 0 : ℝ) * N (dispCand k) ^ 2) atTop
      (𝓝 (Dtilde ^ 2 * (rectY c D L t₀ / L))) := by
    have hnum : Tendsto (fun k ↦ (xy k).2 / L) atTop (𝓝 (rectY c D L t₀ / L)) :=
      hy_tend.div_const L
    have hden : Tendsto (fun k ↦ diagQuadEllipsoid c hc.le (unitDir N (dispCand k)) ^ 2)
        atTop (𝓝 ((Dtilde⁻¹) ^ 2)) := hlam_tend.pow 2
    have hdiv := hnum.div hden (pow_ne_zero 2 (inv_ne_zero hDtilde_pos.ne'))
    have heq_lim : (rectY c D L t₀ / L) / (Dtilde⁻¹) ^ 2 = Dtilde ^ 2 * (rectY c D L t₀ / L) := by
      field_simp
    rw [heq_lim] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [hq_ev, hdisp_ne_ev] with k hqk hd
    have hqC_pos : 0 < wCand k 0 := lt_of_le_of_lt hq_thr_pos hqk
    have hy_pos : 0 < (xy k).2 :=
      (rectY_sub_rectDelta_pos hc hD hq₁_pos hq₂_nn hL ht₀.1 hε (κ k)).trans_le
        ((mem_rectK_iff _ _ _ _ _ _ _ _ _).mp (hxy_mem k)).2.2.1
    have hf2' : f2Map c (w₁ 0 : ℝ) H hc.le ((xy k).1, (xy k).2) =
        ((wCand k 0 : ℝ), ![yPrime k, H]) := by
      rw [hq1_cast]; simpa [Prod.eta] using hxy_f2 k
    have hqdq := qCand_mul_diagQuad_sq_eq hc hH hy_pos.ne' hG2 hq1 hqC_pos (by rwa [hq1_cast])
      hG_w₁ hf2' (hG_wCand k)
    have hdisp_raw : (w₁ 0 : ℝ) • (((wCand k 0 : ℝ)⁻¹) • fun i : Fin 2 ↦ (wCand k i.succ : ℝ)) -
        (fun i : Fin 2 ↦ (w₁ i.succ : ℝ)) = dispCand k := by
      rw [hdisp_def k, hvCand_def k]
    dsimp only at hqdq
    rw [hdisp_raw] at hqdq
    have hNk_pos : 0 < N (dispCand k) := hN.pos_of_ne_zero hd
    have hdiag_eq : diagQuadEllipsoid c hc.le (dispCand k) =
        N (dispCand k) * diagQuadEllipsoid c hc.le (unitDir N (dispCand k)) := by
      conv_lhs => rw [← norm_smul_unitDir_of_pos hNk_pos]
      rw [map_smul_eq_mul, Real.norm_of_nonneg hNk_pos.le]
    have hdiag_pos : 0 < diagQuadEllipsoid c hc.le (unitDir N (dispCand k)) :=
      (isDefinite_diagQuadEllipsoid hc).pos_of_ne_zero fun h0 ↦ by
        have := norm_smul_unitDir_of_pos hNk_pos
        rw [h0, smul_zero] at this
        exact hd this.symm
    dsimp only [Pi.div_apply]
    rw [← hqdq, hdiag_eq, mul_pow]
    field_simp [hdiag_pos.ne']
  filter_upwards [hq_ev, hprod_tend.eventually (isOpen_Ioo.mem_nhds hYL_mem)] with k hqk hmem
  have hqCR_nn : (0 : ℝ) ≤ (wCand k 0 : ℝ) := by
    exact_mod_cast (lt_of_le_of_lt hq_thr_pos hqk).le
  rw [hIeq, interior_Ioo, Set.mem_Ioo]
  have hsq_eq : (Real.sqrt (wCand k 0 : ℝ) * N (dispCand k)) ^ 2 =
      (wCand k 0 : ℝ) * N (dispCand k) ^ 2 := by rw [mul_pow, Real.sq_sqrt hqCR_nn]
  have hnn : 0 ≤ Real.sqrt (wCand k 0 : ℝ) * N (dispCand k) :=
    mul_nonneg (Real.sqrt_nonneg _) (apply_nonneg N _)
  exact ⟨(pow_lt_pow_iff_left₀ ha hnn (by norm_num : 2 ≠ 0)).mp (hsq_eq ▸ hmem.1),
    (pow_lt_pow_iff_left₀ hnn (ha.trans_lt hab).le (by norm_num : 2 ≠ 0)).mp (hsq_eq ▸ hmem.2)⟩

private lemma ext_cand_prev_j_rad_margin {N : Seminorm ℝ (Fin 2 → ℝ)} {θ δ : ℝ} {I : ℕ → Set ℝ}
    {m : ℕ} {z : ℕ → ℕ} {n : ℕ} {w : ℕ → Fin 3 → ℤ}
    (hw : StepProps N θ δ I m z (n - 1) w) (vPrev : Fin 2 → ℝ) (vCand : ℕ → Fin 2 → ℝ)
    (hv_tend : Tendsto vCand atTop (𝓝 vPrev))
    (hvPrev_eq : vPrev = approxVec (stepSeqQ w) (stepSeqP w) (n - 1))
    {j : ℕ} (hj1 : 1 ≤ j) (hj_lt : j < n) :
    let vMap : ℕ → ℕ → Fin 2 → ℝ := fun k idx ↦
      (w (idx + 1) 0 : ℝ) • vCand k - fun i : Fin 2 ↦ (w (idx + 1) i.succ : ℝ)
    ∀ᶠ k : ℕ in atTop,
      (2 * N (vMap k j) < N (if j = 1 then -prevStepDisp w 0 else vMap k (j - 1))) ∧
      (Real.sqrt (stepSeqQ w j : ℝ) * N (vMap k j) ∈ interior (I (j - 1))) ∧
      (vMap k j ∈ interior (coneRegion θ δ) ∧ vMap k j 0 ≠ 0 ∧ vMap k j 1 ≠ 0) ∧
      (j + 1 < n → InOppositeQuadrants (vMap k j) (vMap k (j + 1))) ∧
      (∀ i : Fin 2, |vMap k j i - stepDisp (stepSeqQ w) (stepSeqP w) (n - 1) j i| ≤
        (1 / (2 : ℝ) ^ (n - j + 1)) * |stepDisp (stepSeqQ w) (stepSeqP w) j j i|) ∧
      (j + 1 ≤ n - 1 → N (vMap k (j + 1)) < N (vMap k j)) := by
  intro vMap
  have hj_le : j ≤ n - 1 := by omega
  have hvMap_tend (idx : ℕ) (hm1 : 1 ≤ idx) (hm_le : idx ≤ n - 1) :
      Tendsto (fun k ↦ vMap k idx) atTop (𝓝 (stepDisp (stepSeqQ w) (stepSeqP w) (n - 1) idx)) := by
    have h1 : (w (idx + 1) 0 : ℝ) = (stepSeqQ w (idx - 1) : ℝ) := by
      rw [show idx + 1 = idx - 1 + 2 by omega]
      exact_mod_cast (stepSeqQ_cast (hw.fst_pos (idx - 1) (by omega)).le).symm
    have h2 : (fun i : Fin 2 ↦ (w (idx + 1) i.succ : ℝ)) =
        fun i : Fin 2 ↦ (stepSeqP w (idx - 1) i : ℝ) := by
      ext i; simp only [stepSeqP_apply, show idx + 1 = idx - 1 + 2 by omega]; fin_cases i <;> rfl
    rw [stepDisp_def, ← h1, ← h2, ← hvPrev_eq]
    exact (tendsto_const_nhds.smul hv_tend).sub tendsto_const_nhds
  have hvt := hvMap_tend j hj1 hj_le
  have hrad_ev : ∀ᶠ k : ℕ in atTop,
      2 * N (vMap k j) < N (if j = 1 then -prevStepDisp w 0 else vMap k (j - 1)) := by
    have hLHS : Tendsto (fun k ↦ 2 * N (vMap k j)) atTop
        (𝓝 (2 * stepRadius N (stepSeqQ w) (stepSeqP w) (n - 1) j)) :=
      ((seminorm_continuous_local N).continuousAt.tendsto.comp hvt).const_mul 2
    have hprev := hw.rad_dec (n - 1) j hj1 hj_le le_rfl
    by_cases hj_one : j = 1
    · subst hj_one; simp only [↓reduceIte]; exact hLHS.eventually (gt_mem_nhds hprev)
    · have hRHS : Tendsto (fun k ↦ N (vMap k (j - 1))) atTop
          (𝓝 (N (stepDisp (stepSeqQ w) (stepSeqP w) (n - 1) (j - 1)))) :=
        (seminorm_continuous_local N).continuousAt.tendsto.comp
          (hvMap_tend (j - 1) (by omega) (by omega))
      simp only [hj_one, ↓reduceIte] at hprev ⊢
      exact ((hRHS.sub hLHS).eventually (lt_mem_nhds (sub_pos.mpr hprev))).mono fun k hk ↦ by
        linarith
  have hlen_ev : ∀ᶠ k : ℕ in atTop,
      Real.sqrt (stepSeqQ w j : ℝ) * N (vMap k j) ∈ interior (I (j - 1)) :=
    (((seminorm_continuous_local N).continuousAt.tendsto.comp hvt).const_mul _).eventually
      (isOpen_interior.mem_nhds (hw.len_mem (n - 1) j hj1 hj_le le_rfl))
  have hcone_ev : ∀ᶠ k : ℕ in atTop,
      vMap k j ∈ interior (coneRegion θ δ) ∧ vMap k j 0 ≠ 0 ∧ vMap k j 1 ≠ 0 := by
    have hc0 := hw.disp_cone (n - 1) j hj1 hj_le le_rfl
    exact (hvt.eventually (isOpen_interior.mem_nhds hc0.1)).and
      (((continuous_apply 0).continuousAt.tendsto.comp hvt).eventually_ne hc0.2.1 |>.and
        (((continuous_apply 1).continuousAt.tendsto.comp hvt).eventually_ne hc0.2.2))
  have hopp_ev : ∀ᶠ k : ℕ in atTop,
      j + 1 < n → InOppositeQuadrants (vMap k j) (vMap k (j + 1)) := by
    by_cases hj_next : j + 1 < n
    · have hvt1 := hvMap_tend (j + 1) (by omega) (by omega)
      have ho := hw.disp_opp (n - 1) j hj1 (by omega) le_rfl
      have h0 := (((continuous_apply 0).continuousAt.tendsto.comp hvt).mul
        ((continuous_apply 0).continuousAt.tendsto.comp hvt1)).eventually (gt_mem_nhds ho.1)
      have h1 := (((continuous_apply 1).continuousAt.tendsto.comp hvt).mul
        ((continuous_apply 1).continuousAt.tendsto.comp hvt1)).eventually (gt_mem_nhds ho.2)
      exact (h0.and h1).mono fun k hk _ ↦ hk
    · exact Eventually.of_forall fun _ h ↦ absurd h hj_next
  have hmarg_ev : ∀ᶠ k : ℕ in atTop, ∀ i : Fin 2,
      |vMap k j i - stepDisp (stepSeqQ w) (stepSeqP w) (n - 1) j i| ≤
        (1 / (2 : ℝ) ^ (n - j + 1)) * |stepDisp (stepSeqQ w) (stepSeqP w) j j i| := by
    have hcoord (i : Fin 2) : ∀ᶠ k : ℕ in atTop,
        |vMap k j i - stepDisp (stepSeqQ w) (stepSeqP w) (n - 1) j i| ≤
          (1 / (2 : ℝ) ^ (n - j + 1)) * |stepDisp (stepSeqQ w) (stepSeqP w) j j i| := by
      have hdc := hw.disp_cone j j hj1 le_rfl (by omega)
      have hne : stepDisp (stepSeqQ w) (stepSeqP w) j j i ≠ 0 := by
        fin_cases i <;> [exact hdc.2.1; exact hdc.2.2]
      have hrhs : 0 < (1 / (2 : ℝ) ^ (n - j + 1)) * |stepDisp (stepSeqQ w) (stepSeqP w) j j i| :=
        mul_pos (by positivity) (abs_pos.mpr hne)
      have ht0 : Tendsto (fun k ↦ |vMap k j i - stepDisp (stepSeqQ w) (stepSeqP w) (n - 1) j i|)
          atTop (𝓝 0) := by
        simpa [sub_self, abs_zero] using
          (((continuous_apply i).continuousAt.tendsto.comp hvt).sub
            (tendsto_const_nhds (x := stepDisp (stepSeqQ w) (stepSeqP w) (n - 1) j i))).abs
      exact ht0.eventually (ge_mem_nhds hrhs)
    filter_upwards [hcoord 0, hcoord 1] with k hk0 hk1 i; fin_cases i <;> assumption
  have hdec_ev : ∀ᶠ k : ℕ in atTop, j + 1 ≤ n - 1 → N (vMap k (j + 1)) < N (vMap k j) := by
    by_cases hjn1 : j + 1 ≤ n - 1
    · have hvt1 := hvMap_tend (j + 1) (by omega) hjn1
      have h2 := hw.rad_dec (n - 1) (j + 1) (by omega) hjn1 le_rfl
      simp only [show j + 1 ≠ 1 by omega, ↓reduceIte, Nat.add_sub_cancel] at h2
      have hr1 : stepRadius N (stepSeqQ w) (stepSeqP w) (n - 1) (j + 1) <
          stepRadius N (stepSeqQ w) (stepSeqP w) (n - 1) j := by
        have hnn : 0 ≤ stepRadius N (stepSeqQ w) (stepSeqP w) (n - 1) (j + 1) := apply_nonneg N _
        simp only [stepRadius_def] at h2 hnn ⊢; linarith
      have hLHS := (seminorm_continuous_local N).continuousAt.tendsto.comp hvt1
      have hRHS := (seminorm_continuous_local N).continuousAt.tendsto.comp hvt
      exact ((hRHS.sub hLHS).eventually (lt_mem_nhds (sub_pos.mpr hr1))).mono fun k hk _ ↦ by
        change 0 < N (vMap k j) - N (vMap k (j + 1)) at hk; linarith
    · exact Eventually.of_forall fun _ h ↦ absurd h hjn1
  filter_upwards [hrad_ev, hlen_ev, hcone_ev, hopp_ev, hmarg_ev, hdec_ev] with k h1 h2 h3 h4 h5 h6
  exact ⟨h1, h2, h3, h4, h5, h6⟩

private lemma ext_cand_prev_j_cyl {N : Seminorm ℝ (Fin 2 → ℝ)} (hN : N.IsDefinite)
    {θ δ : ℝ} {I : ℕ → Set ℝ} {m : ℕ} {z : ℕ → ℕ} {n : ℕ} {w : ℕ → Fin 3 → ℤ}
    (hw : StepProps N θ δ I m z (n - 1) w) (vPrev : Fin 2 → ℝ) (vCand : ℕ → Fin 2 → ℝ)
    (hv_tend : Tendsto vCand atTop (𝓝 vPrev))
    (hvPrev_eq : vPrev = approxVec (stepSeqQ w) (stepSeqP w) (n - 1))
    (uPrev : Fin 2 → ℝ) (huPrev_ne : uPrev ≠ 0) (huPrev_eq : uPrev = prevStepDisp w (n - 1))
    (dispCand : ℕ → Fin 2 → ℝ)
    (hdisp_def : ∀ k, dispCand k =
      (w (n + 1) 0 : ℝ) • vCand k - fun i : Fin 2 ↦ (w (n + 1) i.succ : ℝ))
    (hdisp_tend0 : Tendsto dispCand atTop (𝓝 (0 : Fin 2 → ℝ)))
    (hdisp_ne_ev : ∀ᶠ k : ℕ in atTop, dispCand k ≠ 0)
    (hdisp_dir : Tendsto (fun k ↦ unitDir N (dispCand k)) atTop (𝓝 (unitDir N (-uPrev))))
    {j : ℕ} (hj1 : 1 ≤ j) (hj_lt : j < n)
    (hdec_ev : ∀ᶠ k : ℕ in atTop, j + 1 ≤ n - 1 →
      N ((w (j + 2) 0 : ℝ) • vCand k - fun i : Fin 2 ↦ (w (j + 2) i.succ : ℝ)) <
        N ((w (j + 1) 0 : ℝ) • vCand k - fun i : Fin 2 ↦ (w (j + 1) i.succ : ℝ))) :
    let vMap : ℕ → ℕ → Fin 2 → ℝ := fun k idx ↦
      (w (idx + 1) 0 : ℝ) • vCand k - fun i : Fin 2 ↦ (w (idx + 1) i.succ : ℝ)
    ∀ᶠ k : ℕ in atTop,
      (TauCeti.approxCylinder N (vCand k) (stepSeqQ w j : ℝ) (N (vMap k j)) ∩
          Set.range intVecToCyl = intVecToCyl '' {w (j + 2), w (j + 1), 0}) ∧
      Disjoint (interior (TauCeti.approxCylinder N (vCand k) (stepSeqQ w j : ℝ) (N (vMap k j))))
        (Set.range intVecToCyl) := by
  intro vMap
  have hj_le : j ≤ n - 1 := by omega
  have hqJ_pos : 0 < w (j + 2) 0 := hw.fst_pos j hj_le
  have hqJ_eq : (stepSeqQ w j : ℤ) = w (j + 2) 0 := stepSeqQ_cast hqJ_pos.le
  have hqPrev_nn : 0 ≤ w (j + 1) 0 := by
    rcases (by omega : j = 1 ∨ 2 ≤ j) with rfl | hj2
    · simp [hw.w2_eq]
    · have hp := hw.fst_pos (j - 1) (by omega)
      rw [show j - 1 + 2 = j + 1 by omega] at hp; exact hp.le
  have hqPrev_le : w (j + 1) 0 ≤ w (j + 2) 0 := by
    have hg := hw.growth j hj1 hj_le
    have h1 : (stepSeqQ w (j - 1) : ℤ) ≤ stepSeqQ w j := by exact_mod_cast (by
      calc stepSeqQ w (j - 1) ≤ j * stepSeqQ w (j - 1) := Nat.le_mul_of_pos_left _ hj1
        _ ≤ stepSeqQ w j := hg.le)
    rw [stepSeqQ_cast hqJ_pos.le, show stepSeqQ w (j - 1) = (w (j + 1) 0).toNat from by
      simp [stepSeqQ_apply, show j - 1 + 2 = j + 1 by omega], Int.toNat_of_nonneg hqPrev_nn] at h1
    exact h1
  have hvMap_tend (idx : ℕ) (hm1 : 1 ≤ idx) (hm_le : idx ≤ n - 1) :
      Tendsto (fun k ↦ vMap k idx) atTop (𝓝 (stepDisp (stepSeqQ w) (stepSeqP w) (n - 1) idx)) := by
    have h1 : (w (idx + 1) 0 : ℝ) = (stepSeqQ w (idx - 1) : ℝ) := by
      rw [show idx + 1 = idx - 1 + 2 by omega]
      exact_mod_cast (stepSeqQ_cast (hw.fst_pos (idx - 1) (by omega)).le).symm
    have h2 : (fun i : Fin 2 ↦ (w (idx + 1) i.succ : ℝ)) =
        fun i : Fin 2 ↦ (stepSeqP w (idx - 1) i : ℝ) := by
      ext i; simp only [stepSeqP_apply, show idx + 1 = idx - 1 + 2 by omega]; fin_cases i <;> rfl
    rw [stepDisp_def, ← h1, ← h2, ← hvPrev_eq]
    exact (tendsto_const_nhds.smul hv_tend).sub tendsto_const_nhds
  have hdec_strict_ev : ∀ᶠ k : ℕ in atTop,
      N ((w (j + 2) 0 : ℝ) • vCand k - fun i : Fin 2 ↦ (w (j + 2) i.succ : ℝ)) < N (vMap k j) := by
    by_cases hjn1 : j + 1 ≤ n - 1
    · exact hdec_ev.mono fun k hk ↦ hk hjn1
    · have hj_eq : j = n - 1 := by omega
      subst hj_eq
      have hLHS : Tendsto (fun k ↦
          N ((w (n - 1 + 2) 0 : ℝ) • vCand k - fun i : Fin 2 ↦ (w (n - 1 + 2) i.succ : ℝ)))
          atTop (𝓝 0) := by
        have hfn : (fun k ↦
            N ((w (n - 1 + 2) 0 : ℝ) • vCand k - fun i : Fin 2 ↦ (w (n - 1 + 2) i.succ : ℝ))) =
            fun k ↦ N (dispCand k) := by
          funext k; simp [hdisp_def k, show n - 1 + 2 = n + 1 by omega]
        rw [hfn]; simpa [Function.comp_def, map_zero] using
          (seminorm_continuous_local N).continuousAt.tendsto.comp hdisp_tend0
      have hRHS : Tendsto (fun k ↦ N (vMap k (n - 1))) atTop (𝓝 (N uPrev)) := by
        have hvt' := hvMap_tend (n - 1) (by omega) le_rfl
        rw [← prevStepDisp_eq_stepDisp (by omega) hqPrev_nn, ← huPrev_eq] at hvt'
        exact (seminorm_continuous_local N).continuousAt.tendsto.comp hvt'
      have hsub := hRHS.sub hLHS
      rw [sub_zero] at hsub
      exact (hsub.eventually (lt_mem_nhds (hN.pos_of_ne_zero huPrev_ne))).mono
        fun k hk ↦ by linarith
  let T : Finset (Fin 3 → ℤ) :=
    if j = n - 1 then {w (j + 2), w (j + 1), w (j + 2) - w (j + 1), 0}
    else {w (j + 2), w (j + 1), 0}
  have hprev_sub : TauCeti.approxCylinder N vPrev (stepSeqQ w j : ℝ)
        (N ((w (j + 1) 0 : ℝ) • vPrev - fun i : Fin 2 ↦ (w (j + 1) i.succ : ℝ))) ∩
        Set.range intVecToCyl ⊆ intVecToCyl '' (T : Set (Fin 3 → ℤ)) := by
    have heq_cyl : TauCeti.approxCylinder N vPrev (stepSeqQ w j : ℝ)
        (N ((w (j + 1) 0 : ℝ) • vPrev - fun i : Fin 2 ↦ (w (j + 1) i.succ : ℝ))) =
        stepCylinder N (stepSeqQ w) (stepSeqP w) (n - 1) j := by
      have hq_eq : (w (j + 1) 0 : ℝ) = (stepSeqQ w (j - 1) : ℝ) := by
        rw [show j + 1 = j - 1 + 2 by omega]
        have hpos := hqPrev_nn
        exact_mod_cast (stepSeqQ_cast (by rw [show j - 1 + 2 = j + 1 by omega]; exact hpos)).symm
      have hp_eq : (fun i : Fin 2 ↦ (w (j + 1) i.succ : ℝ)) =
          fun i : Fin 2 ↦ (stepSeqP w (j - 1) i : ℝ) := by
        ext i; simp only [stepSeqP_apply, show j + 1 = j - 1 + 2 by omega]; fin_cases i <;> rfl
      rw [stepCylinder_def, TauCeti.bestApproxCylinder_def, hvPrev_eq, hq_eq, hp_eq]
    rw [heq_cyl]
    by_cases hj_eq : j = n - 1
    · subst hj_eq; simpa [T] using (hw.cyl_self (n - 1) hj1 le_rfl).subset
    · simpa [T, hj_eq] using (hw.cyl_prev (n - 1) j hj1 (by omega) le_rfl).subset
  have hout := eventually_cyl_outside_finite_target hN (stepSeqQ w j) (w (j + 1)) vPrev vCand
    hv_tend T hprev_sub
  have hexpel : ∀ᶠ k : ℕ in atTop, j = n - 1 →
      intVecToCyl (w (j + 2) - w (j + 1)) ∉
        TauCeti.approxCylinder N (vCand k) (stepSeqQ w j : ℝ) (N (vMap k j)) := by
    by_cases hj_eq : j = n - 1
    · have ha_tend : Tendsto (fun k ↦ vMap k j) atTop (𝓝 uPrev) := by
        have hvt0 := hvMap_tend j hj1 hj_le
        have hu_eq : uPrev = stepDisp (stepSeqQ w) (stepSeqP w) (n - 1) j := by
          rw [hj_eq, huPrev_eq]
          exact prevStepDisp_eq_stepDisp (by omega) (by rw [← hj_eq]; exact hqPrev_nn)
        rwa [← hu_eq] at hvt0
      have hb_ne : ∀ᶠ k : ℕ in atTop, -dispCand k ≠ 0 :=
        hdisp_ne_ev.mono fun _ h ↦ neg_ne_zero.mpr h
      have hb_dir : Tendsto (fun k ↦ unitDir N (-dispCand k)) atTop (𝓝 (unitDir N uPrev)) := by
        simpa [unitDir_neg] using hdisp_dir.neg
      obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp hb_ne
      have hlt_shift := tendsto_unitDir_norm_lt_norm_add hN
        (a := fun k ↦ vMap (k + K₁) j) (b := fun k ↦ -dispCand (k + K₁))
        (ha_tend.comp (tendsto_add_atTop_nat K₁)) huPrev_ne
        (fun k ↦ hK₁ (k + K₁) (Nat.le_add_left K₁ k)) (hb_dir.comp (tendsto_add_atTop_nat K₁))
      obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp hlt_shift
      refine eventually_atTop.mpr ⟨K₁ + K₂, fun k hk _ ↦ ?_⟩
      have hk_lt := hK₂ (k - K₁) (by omega)
      rw [show k - K₁ + K₁ = k by omega] at hk_lt
      simp only [intVecToCyl_def, TauCeti.mem_approxCylinder_iff, Pi.sub_apply, Int.cast_sub,
        not_and_or, not_le]
      right; right
      have hdiff_eq : ((w (j + 2) 0 : ℝ) - (w (j + 1) 0 : ℝ)) • vCand k -
          (fun i : Fin 2 ↦ (w (j + 2) i.succ : ℝ) - (w (j + 1) i.succ : ℝ)) =
          -(vMap k j + -dispCand k) := by
        ext i; simp only [vMap, hdisp_def k, show j + 2 = n + 1 by omega,
          show j + 1 = n by omega, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          Pi.neg_apply, Pi.add_apply]; ring
      rwa [hdiff_eq, map_neg_eq_map]
    · exact Eventually.of_forall fun _ h ↦ absurd h hj_eq
  filter_upwards [hout, hexpel, hdec_strict_ev] with k hk_out hk_exp hk_dec
  have h3 := three_mem_cyl_prev_of_le hN (w (j + 2)) (w (j + 1)) (vCand k) hqPrev_nn
    hqPrev_le hk_dec
  have hqJ_coe : (stepSeqQ w j : ℝ) = (w (j + 2) 0 : ℝ) := by exact_mod_cast hqJ_eq
  have h3' : (∀ z ∈ ({w (j + 2), w (j + 1), 0} : Set (Fin 3 → ℤ)),
      intVecToCyl z ∈ TauCeti.approxCylinder N (vCand k) (stepSeqQ w j : ℝ) (N (vMap k j))) ∧
      (∀ z ∈ ({w (j + 2), w (j + 1), 0} : Set (Fin 3 → ℤ)),
      intVecToCyl z ∉ interior (TauCeti.approxCylinder N (vCand k) (stepSeqQ w j : ℝ)
        (N (vMap k j)))) := by rw [hqJ_coe]; exact h3
  have hsub_three (z : Fin 3 → ℤ)
      (hz : intVecToCyl z ∈ TauCeti.approxCylinder N (vCand k) (stepSeqQ w j : ℝ)
        (N (vMap k j))) : z ∈ ({w (j + 2), w (j + 1), 0} : Set (Fin 3 → ℤ)) := by
    by_contra hz3
    by_cases hzT : z ∈ T
    · by_cases hj_eq : j = n - 1
      · rw [hj_eq] at hz3 hz
        simp only [T, hj_eq, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hzT
        rcases hzT with rfl | rfl | rfl | rfl <;>
          [exact hz3 (by simp); exact hz3 (by simp); exact hk_exp hj_eq (by simpa [hj_eq] using hz);
            exact hz3 (by simp)]
      · simp only [T, hj_eq, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hzT
        rcases hzT with rfl | rfl | rfl <;> exact hz3 (by simp)
    · exact hk_out z hzT hz
  refine ⟨Set.Subset.antisymm ?_ ?_, ?_⟩
  · rintro _ ⟨hcyl, z, rfl⟩; exact ⟨z, hsub_three z hcyl, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩; exact ⟨h3'.1 z hz, z, rfl⟩
  · rw [Set.disjoint_left]; rintro p hp ⟨z, rfl⟩
    exact h3'.2 z (hsub_three z (interior_subset hp)) hp

private lemma ext_cand_assemble_cyl {N : Seminorm ℝ (Fin 2 → ℝ)} {θ δ : ℝ} {I : ℕ → Set ℝ}
    {m : ℕ} {z : ℕ → ℕ} {n : ℕ} (hn : 1 ≤ n) {w : ℕ → Fin 3 → ℤ}
    (hw : StepProps N θ δ I m z (n - 1) w) (wCk : Fin 3 → ℤ) (hqC_pos : 0 < wCk 0)
    (vCk dispCk : Fin 2 → ℝ) (vMap_k : ℕ → Fin 2 → ℝ)
    (hvCk_eq : vCk = ((wCk 0 : ℝ)⁻¹) • fun i : Fin 2 ↦ (wCk i.succ : ℝ))
    (hdispC_eq : dispCk = (w (n + 1) 0 : ℝ) • vCk - fun i : Fin 2 ↦ (w (n + 1) i.succ : ℝ))
    (hcyl_self : TauCeti.approxCylinder N vCk (wCk 0 : ℝ) (N dispCk) ∩ Set.range intVecToCyl =
        intVecToCyl '' {wCk, w (n + 1), wCk - w (n + 1), 0} ∧
      Disjoint (interior (TauCeti.approxCylinder N vCk (wCk 0 : ℝ) (N dispCk)))
        (Set.range intVecToCyl))
    (hdisp_n : ∀ j, 1 ≤ j → j ≤ n → stepDisp (stepSeqQ (Function.update w (n + 2) wCk))
      (stepSeqP (Function.update w (n + 2) wCk)) n j = if j = n then dispCk else vMap_k j)
    (hprev_cyl : ∀ j ∈ Finset.Ico 1 n,
      (TauCeti.approxCylinder N vCk (stepSeqQ w j : ℝ) (N (vMap_k j)) ∩
          Set.range intVecToCyl = intVecToCyl '' {w (j + 2), w (j + 1), 0}) ∧
      Disjoint (interior (TauCeti.approxCylinder N vCk (stepSeqQ w j : ℝ) (N (vMap_k j))))
        (Set.range intVecToCyl)) :
    let w' := Function.update w (n + 2) wCk
    (∀ k : ℕ, 1 ≤ k → k ≤ n →
      stepCylinder N (stepSeqQ w') (stepSeqP w') k k ∩ Set.range intVecToCyl =
        intVecToCyl '' {w' (k + 2), w' (k + 1), w' (k + 2) - w' (k + 1), 0}) ∧
    (∀ k j : ℕ, 1 ≤ j → j < k → k ≤ n →
      stepCylinder N (stepSeqQ w') (stepSeqP w') k j ∩ Set.range intVecToCyl =
        intVecToCyl '' {w' (j + 2), w' (j + 1), 0}) ∧
    (∀ k j : ℕ, 1 ≤ j → j ≤ k → k ≤ n →
      Disjoint (interior (stepCylinder N (stepSeqQ w') (stepSeqP w') k j))
        (Set.range intVecToCyl)) := by
  intro w'
  have hupd_eq : n + 2 = (n - 1) + 3 := by omega
  have hw'_eq : w' = Function.update w ((n - 1) + 3) wCk := by simp [w', hupd_eq]
  have hw'_Q {j : ℕ} (hj : j ≤ n - 1) : stepSeqQ w' j = stepSeqQ w j := by
    rw [hw'_eq]; exact stepSeqQ_update_of_le _ hj
  have hw'_P {j : ℕ} (hj : j ≤ n - 1) : stepSeqP w' j = stepSeqP w j := by
    rw [hw'_eq]; exact stepSeqP_update_of_le _ hj
  have hseqQ_n : stepSeqQ w' n = (wCk 0).toNat := by simp [w', stepSeqQ_apply]
  have hseqQ_nR : (stepSeqQ w' n : ℝ) = (wCk 0 : ℝ) := by
    rw [hseqQ_n]; exact_mod_cast Int.toNat_of_nonneg hqC_pos.le
  have hseqP_n : stepSeqP w' n = ![wCk 1, wCk 2] := by simp [w', stepSeqP_apply]
  have hav_n : approxVec (stepSeqQ w') (stepSeqP w') n = vCk := by
    ext i; simp only [approxVec_apply, hseqQ_nR, hseqP_n, hvCk_eq, Pi.smul_apply, smul_eq_mul]
    fin_cases i <;> rfl
  have hq1_pos : 0 ≤ w (n - 1 + 2) 0 := by
    simpa [show n - 1 + 2 = n + 1 by omega] using (hw.fst_pos (n - 1) le_rfl).le
  have hstepQ_prev : (stepSeqQ w' (n - 1) : ℝ) = (w (n + 1) 0 : ℝ) := by
    rw [hw'_Q le_rfl]
    exact_mod_cast (stepSeqQ_cast hq1_pos).trans (by simp [show n - 1 + 2 = n + 1 by omega])
  have hstepP_prev : (fun i : Fin 2 ↦ (stepSeqP w' (n - 1) i : ℝ)) =
      fun i : Fin 2 ↦ (w (n + 1) i.succ : ℝ) := by
    rw [hw'_P le_rfl]; ext i
    simp only [stepSeqP_apply, show n - 1 + 2 = n + 1 by omega]; fin_cases i <;> rfl
  refine ⟨?_, ?_, ?_⟩
  · intro m hm1 hm_le
    rcases eq_or_lt_of_le hm_le with hm_eq | hm_lt
    · subst m
      rw [stepCylinder_def, TauCeti.bestApproxCylinder_def, hav_n, hseqQ_nR, hstepQ_prev,
        hstepP_prev, ← hdispC_eq]
      dsimp only [w']
      rw [Function.update_self, Function.update_of_ne (by omega)]
      exact hcyl_self.1
    · rw [hw'_eq, stepCylinder_update_of_le _ (by omega) le_rfl,
        Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact hw.cyl_self m hm1 (by omega)
  · intro m j hj1 hjm hm_le
    rcases eq_or_lt_of_le hm_le with hm_eq | hm_lt
    · subst m
      have hj_mem : j ∈ Finset.Ico 1 n := Finset.mem_Ico.mpr ⟨hj1, hjm⟩
      have hrad_eq : N ((stepSeqQ w' (j - 1) : ℝ) • vCk -
          fun i ↦ (stepSeqP w' (j - 1) i : ℝ)) = N (vMap_k j) := by
        have hd := hdisp_n j hj1 hjm.le; simp only [hjm.ne, ↓reduceIte] at hd
        rw [← hd, stepDisp_def, hav_n]
      rw [stepCylinder_def, TauCeti.bestApproxCylinder_def, hav_n, hw'_Q (by omega), hrad_eq]
      dsimp only [w']
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact (hprev_cyl j hj_mem).1
    · rw [hw'_eq, stepCylinder_update_of_le _ (by omega) hjm.le,
        Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact hw.cyl_prev m j hj1 hjm (by omega)
  · intro m j hj1 hjm hm_le
    rcases eq_or_lt_of_le hm_le with hm_eq | hm_lt
    · subst m
      by_cases hjn : j = n
      · subst j
        rw [stepCylinder_def, TauCeti.bestApproxCylinder_def, hav_n, hseqQ_nR, hstepQ_prev,
          hstepP_prev, ← hdispC_eq]
        exact hcyl_self.2
      · have hj_mem : j ∈ Finset.Ico 1 n := Finset.mem_Ico.mpr ⟨hj1, lt_of_le_of_ne hjm hjn⟩
        have hrad_eq : N ((stepSeqQ w' (j - 1) : ℝ) • vCk -
            fun i ↦ (stepSeqP w' (j - 1) i : ℝ)) = N (vMap_k j) := by
          have hd := hdisp_n j hj1 hjm; simp only [hjn, ↓reduceIte] at hd
          rw [← hd, stepDisp_def, hav_n]
        rw [stepCylinder_def, TauCeti.bestApproxCylinder_def, hav_n, hw'_Q (by omega), hrad_eq]
        exact (hprev_cyl j hj_mem).2
    · rw [hw'_eq, stepCylinder_update_of_le _ (by omega) hjm]
      exact hw.cyl_disj m j hj1 hjm (by omega)

private lemma ext_cand_assemble_disp {N : Seminorm ℝ (Fin 2 → ℝ)} {θ δ : ℝ} {I : ℕ → Set ℝ}
    {m : ℕ} {z : ℕ → ℕ} {n : ℕ} (hn : 1 ≤ n) {w : ℕ → Fin 3 → ℤ}
    (hw : StepProps N θ δ I m z (n - 1) w) (wCk : Fin 3 → ℤ) (hqC_pos : 0 < wCk 0)
    (vPrev vCk dispCk : Fin 2 → ℝ) (vMap_k : ℕ → Fin 2 → ℝ)
    (hvPrev_eq : vPrev = approxVec (stepSeqQ w) (stepSeqP w) (n - 1))
    (hvCk_eq : vCk = ((wCk 0 : ℝ)⁻¹) • fun i : Fin 2 ↦ (wCk i.succ : ℝ))
    (hdisp_n : ∀ j, 1 ≤ j → j ≤ n → stepDisp (stepSeqQ (Function.update w (n + 2) wCk))
      (stepSeqP (Function.update w (n + 2) wCk)) n j = if j = n then dispCk else vMap_k j)
    (hp0 : prevStepDisp (Function.update w (n + 2) wCk) 0 = prevStepDisp w 0)
    (hrad_self : 2 * N dispCk < N (if n = 1 then -prevStepDisp w 0 else vMap_k (n - 1)))
    (hlen_self : Real.sqrt (wCk 0 : ℝ) * N dispCk ∈ interior (I (n - 1)))
    (hcauchy : N (vCk - vPrev) < (2 : ℝ) ^ (-(n : ℤ)))
    (hcone : dispCk ∈ interior (coneRegion θ δ) ∧ dispCk 0 ≠ 0 ∧ dispCk 1 ≠ 0)
    (hopp_self : 2 ≤ n → InOppositeQuadrants (vMap_k (n - 1)) dispCk)
    (hprev_k : ∀ j ∈ Finset.Ico 1 n,
      (2 * N (vMap_k j) < N (if j = 1 then -prevStepDisp w 0 else vMap_k (j - 1))) ∧
      (Real.sqrt (stepSeqQ w j : ℝ) * N (vMap_k j) ∈ interior (I (j - 1))) ∧
      (vMap_k j ∈ interior (coneRegion θ δ) ∧ vMap_k j 0 ≠ 0 ∧ vMap_k j 1 ≠ 0) ∧
      (j + 1 < n → InOppositeQuadrants (vMap_k j) (vMap_k (j + 1))) ∧
      (∀ i : Fin 2, |vMap_k j i - stepDisp (stepSeqQ w) (stepSeqP w) (n - 1) j i| ≤
        (1 / (2 : ℝ) ^ (n - j + 1)) * |stepDisp (stepSeqQ w) (stepSeqP w) j j i|)) :
    let w' := Function.update w (n + 2) wCk
    (∀ k j : ℕ, 1 ≤ j → j ≤ k → k ≤ n → 2 * stepRadius N (stepSeqQ w') (stepSeqP w') k j <
      N (if j = 1 then -prevStepDisp w' 0 else stepDisp (stepSeqQ w') (stepSeqP w') k (j - 1))) ∧
    (∀ k j : ℕ, 1 ≤ j → j ≤ k → k ≤ n →
      Real.sqrt (stepSeqQ w' j : ℝ) * stepRadius N (stepSeqQ w') (stepSeqP w') k j ∈
        interior (I (j - 1))) ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ n →
      N (approxVec (stepSeqQ w') (stepSeqP w') k -
        approxVec (stepSeqQ w') (stepSeqP w') (k - 1)) < (2 : ℝ) ^ (-(k : ℤ))) ∧
    (∀ k j : ℕ, 1 ≤ j → j ≤ k → k ≤ n →
      stepDisp (stepSeqQ w') (stepSeqP w') k j ∈ interior (coneRegion θ δ) ∧
        stepDisp (stepSeqQ w') (stepSeqP w') k j 0 ≠ 0 ∧
        stepDisp (stepSeqQ w') (stepSeqP w') k j 1 ≠ 0) ∧
    (∀ k j : ℕ, 1 ≤ j → j + 1 ≤ k → k ≤ n →
      InOppositeQuadrants (stepDisp (stepSeqQ w') (stepSeqP w') k j)
        (stepDisp (stepSeqQ w') (stepSeqP w') k (j + 1))) ∧
    (∀ k j : ℕ, 1 ≤ j → j < k → k ≤ n → ∀ i : Fin 2,
      |stepDisp (stepSeqQ w') (stepSeqP w') k j i -
        stepDisp (stepSeqQ w') (stepSeqP w') (k - 1) j i| ≤
        (1 / (2 : ℝ) ^ (k - j + 1)) * |stepDisp (stepSeqQ w') (stepSeqP w') j j i|) := by
  intro w'
  have hupd_eq : n + 2 = (n - 1) + 3 := by omega
  have hw'_eq : w' = Function.update w ((n - 1) + 3) wCk := by simp [w', hupd_eq]
  have hw'_Q {j : ℕ} (hj : j ≤ n - 1) : stepSeqQ w' j = stepSeqQ w j := by
    rw [hw'_eq]; exact stepSeqQ_update_of_le _ hj
  have hseqQ_n : stepSeqQ w' n = (wCk 0).toNat := by simp [w', stepSeqQ_apply]
  have hseqQ_nR : (stepSeqQ w' n : ℝ) = (wCk 0 : ℝ) := by
    rw [hseqQ_n]; exact_mod_cast Int.toNat_of_nonneg hqC_pos.le
  have hseqP_n : stepSeqP w' n = ![wCk 1, wCk 2] := by simp [w', stepSeqP_apply]
  have hav_n : approxVec (stepSeqQ w') (stepSeqP w') n = vCk := by
    ext i; simp only [approxVec_apply, hseqQ_nR, hseqP_n, hvCk_eq, Pi.smul_apply, smul_eq_mul]
    fin_cases i <;> rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m j hj1 hjm hm_le
    rcases eq_or_lt_of_le hm_le with hm_eq | hm_lt
    · subst m
      by_cases hjn : j = n
      · subst j; rw [stepRadius_def, hdisp_n n hj1 le_rfl]; simp only [↓reduceIte]; rw [hp0]
        by_cases hn1 : n = 1
        · simpa [hn1] using hrad_self
        · have hprev_disp : stepDisp (stepSeqQ w') (stepSeqP w') n (n - 1) = vMap_k (n - 1) := by
            simpa [show n - 1 ≠ n by omega] using hdisp_n (n - 1) (by omega) (by omega)
          simp only [hn1, ↓reduceIte] at hrad_self ⊢; rwa [hprev_disp]
      · have hj_mem : j ∈ Finset.Ico 1 n := Finset.mem_Ico.mpr ⟨hj1, lt_of_le_of_ne hjm hjn⟩
        have hj_r := (hprev_k j hj_mem).1
        rw [stepRadius_def, hdisp_n j hj1 hjm]; simp only [hjn, ↓reduceIte]; rw [hp0]
        by_cases hj_one : j = 1
        · simpa [hj_one] using hj_r
        · have hprev_disp : stepDisp (stepSeqQ w') (stepSeqP w') n (j - 1) = vMap_k (j - 1) := by
            simpa [show j - 1 ≠ n by omega] using hdisp_n (j - 1) (by omega) (by omega)
          simp only [hj_one, ↓reduceIte] at hj_r ⊢; rwa [hprev_disp]
    · rw [hp0, hw'_eq, stepRadius_update_of_le _ (by omega) (by omega)]
      split_ifs with hj1'
      · simpa [hj1'] using hw.rad_dec m j hj1 hjm (by omega)
      · rw [stepDisp_update_of_le _ (by omega) (by omega)]
        simpa [hj1'] using hw.rad_dec m j hj1 hjm (by omega)
  · intro m j hj1 hjm hm_le
    rcases eq_or_lt_of_le hm_le with hm_eq | hm_lt
    · subst m
      by_cases hjn : j = n
      · subst j; rw [stepRadius_def, hdisp_n n hj1 le_rfl, hseqQ_n]; simp only [↓reduceIte]
        rw [show ((wCk 0).toNat : ℝ) = (wCk 0 : ℝ) from by
          exact_mod_cast Int.toNat_of_nonneg hqC_pos.le]
        exact hlen_self
      · have hj_mem : j ∈ Finset.Ico 1 n := Finset.mem_Ico.mpr ⟨hj1, lt_of_le_of_ne hjm hjn⟩
        rw [stepRadius_def, hdisp_n j hj1 hjm]; simp only [hjn, ↓reduceIte]; rw [hw'_Q (by omega)]
        exact (hprev_k j hj_mem).2.1
    · rw [hw'_eq, stepSeqQ_update_of_le _ (by omega),
        stepRadius_update_of_le _ (by omega) (by omega)]
      exact hw.len_mem m j hj1 hjm (by omega)
  · intro m hm1 hm_le
    rcases eq_or_lt_of_le hm_le with hm_eq | hm_lt
    · subst m; rwa [hav_n, hw'_eq, approxVec_update_of_le _ le_rfl, ← hvPrev_eq]
    · rw [hw'_eq, approxVec_update_of_le _ (by omega), approxVec_update_of_le _ (by omega)]
      exact hw.cauchy m hm1 (by omega)
  · intro m j hj1 hjm hm_le
    rcases eq_or_lt_of_le hm_le with hm_eq | hm_lt
    · subst m
      by_cases hjn : j = n
      · subst j; rw [hdisp_n n hj1 le_rfl]; simp only [↓reduceIte]; exact hcone
      · have hj_mem : j ∈ Finset.Ico 1 n := Finset.mem_Ico.mpr ⟨hj1, lt_of_le_of_ne hjm hjn⟩
        rw [hdisp_n j hj1 hjm]; simp only [hjn, ↓reduceIte]; exact (hprev_k j hj_mem).2.2.1
    · rw [hw'_eq, stepDisp_update_of_le _ (by omega) (by omega)]
      exact hw.disp_cone m j hj1 hjm (by omega)
  · intro m j hj1 hjm hm_le
    rcases eq_or_lt_of_le hm_le with hm_eq | hm_lt
    · subst m
      by_cases hjn : j + 1 = n
      · have hj_lt : j < n := by omega
        have hj_eq : j = n - 1 := by omega
        subst hj_eq
        rw [hdisp_n (n - 1) hj1 hj_lt.le, show n - 1 + 1 = n by omega, hdisp_n n hn le_rfl]
        simp only [hj_lt.ne, ↓reduceIte]; exact hopp_self (by omega)
      · have hj_mem : j ∈ Finset.Ico 1 n := Finset.mem_Ico.mpr ⟨hj1, by omega⟩
        rw [hdisp_n j hj1 (by omega), hdisp_n (j + 1) (by omega) hjm]
        simp only [show j ≠ n by omega, hjn, ↓reduceIte]
        exact (hprev_k j hj_mem).2.2.2.1 (by omega)
    · rw [hw'_eq, stepDisp_update_of_le _ (by omega) (by omega),
        stepDisp_update_of_le _ (by omega) (by omega)]
      exact hw.disp_opp m j hj1 hjm (by omega)
  · intro m j hj1 hjm hm_le i
    rcases eq_or_lt_of_le hm_le with hm_eq | hm_lt
    · subst m
      have hj_mem : j ∈ Finset.Ico 1 n := Finset.mem_Ico.mpr ⟨hj1, hjm⟩
      rw [hdisp_n j hj1 hjm.le]; simp only [hjm.ne, ↓reduceIte]
      rw [hw'_eq, stepDisp_update_of_le _ le_rfl (by omega),
        stepDisp_update_of_le _ (by omega) (by omega)]
      exact (hprev_k j hj_mem).2.2.2.2 i
    · rw [hw'_eq, stepDisp_update_of_le _ (by omega) (by omega),
        stepDisp_update_of_le _ (by omega) (by omega),
        stepDisp_update_of_le _ (by omega) (by omega)]
      exact hw.disp_margin m j hj1 hjm (by omega) i

private lemma ext_cand_kronecker_seq {G : GL (Fin 3) ℝ} {c D L H t₀ ε : ℝ} (hc : 0 < c)
    (hD : 1 ≤ D) (hL : 0 < L) (hH : 0 < H) (ht₀ : 0 < t₀) (hε : 0 < ε)
    {w₁ w₂ w₃ : Fin 3 → ℤ} (hq₁R_pos : 0 < (w₁ 0 : ℝ)) (hq₂R_nn : 0 ≤ (w₂ 0 : ℝ))
    (hqLH : (w₁ 0 : ℝ) * L * H = 1) (hεX : ε < rectX c D (w₁ 0 : ℝ) (w₂ 0 : ℝ) L t₀ 0)
    (hirr : Irrational (H ^ 2 * (w₁ 0 : ℝ) * rectY c D L t₀ / L)) {m : ℕ} (hm : 0 < m)
    (s₀ i₀ σ : ℤ) (hG1 : G.1 0 = ![1, 0, 0])
    (hG5 : G.1.mulVec '' ((fun v ↦ v + (σ : ℝ) • fun j ↦ (w₃ j : ℝ)) ''
        (Submodule.span ℝ ({fun j ↦ (w₁ j : ℝ), fun j ↦ (w₂ j : ℝ)} : Set (Fin 3 → ℝ)) :
          Set (Fin 3 → ℝ))) = {u : Fin 3 → ℝ | u 2 = H})
    (hG_w₁ : G.1.mulVec (fun j ↦ (w₁ j : ℝ)) = ![(w₁ 0 : ℝ), 0, 0])
    (hG_w₂ : G.1.mulVec (fun j ↦ (w₂ j : ℝ)) = ![(w₂ 0 : ℝ), L, 0]) :
    ∃ (κ : ℕ → ℕ) (sTot iTot : ℕ → ℤ) (wCand : ℕ → Fin 3 → ℤ) (yPrime : ℕ → ℝ),
      StrictMono κ ∧
      (∀ k, wCand k = sTot k • w₁ + iTot k • w₂ + σ • w₃) ∧
      (∀ k, sTot k ≡ s₀ [ZMOD m]) ∧
      (∀ k, iTot k ≡ i₀ [ZMOD m]) ∧
      (∀ k, ((wCand k 0 : ℝ), ![yPrime k, H]) ∈
        f2Map c (w₁ 0 : ℝ) H hc.le '' rectK c D (w₁ 0 : ℝ) (w₂ 0 : ℝ) L t₀ ε (κ k)) ∧
      (∀ k, G.1.mulVec (fun j ↦ (wCand k j : ℝ)) = ![(wCand k 0 : ℝ), yPrime k, H]) ∧
      Tendsto (fun k : ℕ ↦ (wCand k 0 : ℝ)) atTop atTop ∧
      Tendsto (fun k : ℕ ↦ (iTot k : ℝ)) atTop atTop := by
  let gw3 : Fin 3 → ℝ := G.1.mulVec (fun j ↦ (σ : ℝ) * (w₃ j : ℝ))
  let u₀ : ℝ := gw3 1
  have hgw3_0 : gw3 0 = ((σ * w₃ 0 : ℤ) : ℝ) := by
    have h0 := congr_fun hG1 0; have h1 := congr_fun hG1 1; have h2 := congr_fun hG1 2
    simp only [gw3, Matrix.mulVec, dotProduct, Fin.sum_univ_three, h0, h1, h2]; push_cast; ring
  have hgw3_2 : gw3 2 = H := by
    have hmem : gw3 ∈ G.1.mulVec '' ((fun v ↦ v + (σ : ℝ) • fun j ↦ (w₃ j : ℝ)) ''
        (Submodule.span ℝ ({fun j ↦ (w₁ j : ℝ), fun j ↦ (w₂ j : ℝ)} : Set (Fin 3 → ℝ)) :
          Set (Fin 3 → ℝ))) :=
      ⟨(σ : ℝ) • fun j ↦ (w₃ j : ℝ), ⟨0, Submodule.zero_mem _, zero_add _⟩, rfl⟩
    rw [hG5] at hmem; exact hmem
  have hgw3_eq : gw3 = ![((σ * w₃ 0 : ℤ) : ℝ), u₀, H] := by
    ext j; fin_cases j <;> simp [hgw3_0, hgw3_2, u₀]
  obtain ⟨κ, sSeq, iSeq, hκ_mono, _, hi_tend, hq_raw_tend, hkronecker⟩ :=
    exists_kronecker_rectK_points hc hD hq₁R_pos hq₂R_nn hL ht₀ hH hqLH hε hεX hirr hm i₀ u₀
      (w₃ 0) σ
  let rSeq : ℕ → ℕ := fun k ↦ ((s₀ - sSeq k) % (m : ℤ)).toNat
  let sTot : ℕ → ℤ := fun k ↦ sSeq k + (rSeq k : ℤ)
  let iTot : ℕ → ℤ := fun k ↦ i₀ + (m : ℤ) * iSeq k
  let wCand : ℕ → Fin 3 → ℤ := fun k ↦ sTot k • w₁ + iTot k • w₂ + σ • w₃
  let yPrime : ℕ → ℝ := fun k ↦ (iTot k : ℝ) * L + u₀
  have hr_lt (k : ℕ) : rSeq k < m := by
    have hm_pos : (0 : ℤ) < (m : ℤ) := Int.natCast_pos.mpr hm
    exact Int.ofNat_lt.mp (by
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hm_pos.ne')]
      exact Int.emod_lt_of_pos _ hm_pos)
  have hsTot_mod (k : ℕ) : sTot k ≡ s₀ [ZMOD m] := by
    have hr_eq : (rSeq k : ℤ) = (s₀ - sSeq k) % (m : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_pos.mpr hm).ne')
    dsimp [sTot, Int.ModEq]; rw [hr_eq, add_comm]
    have h1 : (s₀ - sSeq k) % (m : ℤ) + sSeq k =
        s₀ - (m : ℤ) * ((s₀ - sSeq k) / (m : ℤ)) := by
      linarith [Int.emod_add_mul_ediv (s₀ - sSeq k) (m : ℤ)]
    rw [h1, Int.sub_emod, Int.mul_emod_right, sub_zero, Int.emod_emod]
  have hiTot_mod (k : ℕ) : iTot k ≡ i₀ [ZMOD m] := by dsimp [iTot, Int.ModEq]; simp
  have hrect (k : ℕ) : ((wCand k 0 : ℝ), ![yPrime k, H]) ∈
      f2Map c (w₁ 0 : ℝ) H hc.le '' rectK c D (w₁ 0 : ℝ) (w₂ 0 : ℝ) L t₀ ε (κ k) := by
    convert hkronecker k (rSeq k) (hr_lt k) using 3
    simp only [wCand, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sTot, iTot]; push_cast; ring
  have hG_wCand (k : ℕ) : G.1.mulVec (fun j ↦ (wCand k j : ℝ)) =
      ![(wCand k 0 : ℝ), yPrime k, H] := by
    have hsum : (fun j : Fin 3 ↦ (wCand k j : ℝ)) =
        (sTot k : ℝ) • (fun j ↦ (w₁ j : ℝ)) + (iTot k : ℝ) • (fun j ↦ (w₂ j : ℝ)) +
          (fun j ↦ (σ : ℝ) * (w₃ j : ℝ)) := by ext j; simp [wCand, add_assoc]
    rw [hsum, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      hG_w₁, hG_w₂, show G.1.mulVec (fun j ↦ (σ : ℝ) * (w₃ j : ℝ)) = gw3 from rfl, hgw3_eq]
    ext j; fin_cases j <;> simp [wCand, yPrime, add_assoc]
  have hq_tend : Tendsto (fun k : ℕ ↦ (wCand k 0 : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (fun k ↦ ?_) hq_raw_tend
    have hr_nn : (0 : ℝ) ≤ (rSeq k : ℝ) * (w₁ 0 : ℝ) := mul_nonneg (Nat.cast_nonneg _) hq₁R_pos.le
    simp only [wCand, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sTot, iTot]; push_cast; linarith
  have hiTot_tend : Tendsto (fun k : ℕ ↦ (iTot k : ℝ)) atTop atTop := by
    have hfun : (fun k : ℕ ↦ (iTot k : ℝ)) = fun k ↦ (i₀ : ℝ) + (m : ℝ) * (iSeq k : ℝ) := by
      ext k; simp [iTot]
    rw [hfun]; exact tendsto_const_nhds.add_atTop (hi_tend.const_mul_atTop (Nat.cast_pos.mpr hm))
  exact ⟨κ, sTot, iTot, wCand, yPrime, hκ_mono, fun _ ↦ rfl, hsTot_mod, hiTot_mod,
    hrect, hG_wCand, hq_tend, hiTot_tend⟩

private lemma ext_cand_opp_self_ev {N : Seminorm ℝ (Fin 2 → ℝ)} (hN : N.IsDefinite)
    {θ δ : ℝ} {n : ℕ} {w : ℕ → Fin 3 → ℤ}
    (vPrev : Fin 2 → ℝ) (vCand : ℕ → Fin 2 → ℝ)
    (hv_tend : Tendsto vCand atTop (𝓝 vPrev))
    (hvPrev_eq : vPrev = approxVec (stepSeqQ w) (stepSeqP w) (n - 1))
    {uPrev : Fin 2 → ℝ}
    (huPrev_props : -uPrev ∈ interior (coneRegion θ δ) ∧ uPrev 0 ≠ 0 ∧ uPrev 1 ≠ 0)
    (huPrev_eq : uPrev = prevStepDisp w (n - 1))
    (dispCand : ℕ → Fin 2 → ℝ) (hdisp_ne_ev : ∀ᶠ k : ℕ in atTop, dispCand k ≠ 0)
    (hdisp_dir : Tendsto (fun k ↦ unitDir N (dispCand k)) atTop (𝓝 (unitDir N (-uPrev)))) :
    let vMap : ℕ → ℕ → Fin 2 → ℝ := fun k idx ↦
      (w (idx + 1) 0 : ℝ) • vCand k - fun i : Fin 2 ↦ (w (idx + 1) i.succ : ℝ)
    ∀ᶠ k : ℕ in atTop, 2 ≤ n → InOppositeQuadrants (vMap k (n - 1)) (dispCand k) := by
  intro vMap
  by_cases hn2 : 2 ≤ n
  · have hvt : Tendsto (fun k ↦ vMap k (n - 1)) atTop (𝓝 uPrev) := by
      have hu_lim : uPrev = (w n 0 : ℝ) • vPrev - fun i : Fin 2 ↦ (w n i.succ : ℝ) := by
        rw [huPrev_eq, prevStepDisp_def, hvPrev_eq, show n - 1 + 1 = n by omega]
      rw [hu_lim]; simp only [vMap, show n - 1 + 1 = n by omega]
      exact (tendsto_const_nhds.smul hv_tend).sub tendsto_const_nhds
    exact (eventually_inOppositeQuadrants_of_tendsto_unitDir hN huPrev_props.2.1
      huPrev_props.2.2 hvt hdisp_ne_ev hdisp_dir).mono fun _ hk _ ↦ hk
  · exact Eventually.of_forall fun _ h ↦ absurd h hn2

private lemma ext_cand_assemble_stepProps {N : Seminorm ℝ (Fin 2 → ℝ)} {c D θ δ : ℝ}
    (hN : N.IsDefinite) (hc : 0 < c) {I : ℕ → Set ℝ} {m : ℕ} {z : ℕ → ℕ} {n : ℕ} (hn : 1 ≤ n)
    {w : ℕ → Fin 3 → ℤ} (hw : StepProps N θ δ I m z (n - 1) w) {Qmin : ℤ}
    (h_lower : ∀ u, diagQuadEllipsoid c hc.le u ≤ N u)
    (h_upper : ∀ u, N u ≤ D * diagQuadEllipsoid c hc.le u)
    {G : GL (Fin 3) ℝ} {H L t₀ ε : ℝ} (hH : 0 < H) (hL : 0 < L) (ht₀ : t₀ ∈ Set.Ioo 0 1)
    (hε : 0 < ε) (hD : 1 ≤ D)
    (hG1 : G.1 0 = ![1, 0, 0])
    (hG2 : ∀ u, diagQuadEllipsoid c hc.le ((lowerRightBlock G.1).mulVec u) =
      diagQuadEllipsoid c hc.le u)
    (hq1 : 0 < w (n + 1) 0) (hq₁R_pos : 0 < (w (n + 1) 0 : ℝ)) (hq₂R_nn : 0 ≤ (w n 0 : ℝ))
    (hbas : IsIntLatticeBasis3 (w (n + 1)) (w n) (w (n - 1)))
    (hG_w₁ : G.1.mulVec (fun j ↦ (w (n + 1) j : ℝ)) = ![(w (n + 1) 0 : ℝ), 0, 0])
    (hG4 : G.1.mulVec '' (Submodule.span ℝ
      ({fun j ↦ (w (n + 1) j : ℝ), fun j ↦ (w n j : ℝ)} : Set (Fin 3 → ℝ)) : Set (Fin 3 → ℝ)) =
      {u : Fin 3 → ℝ | u 2 = 0})
    (hG7a : ∀ z : Fin 3 → ℤ, ∃ k : ℤ, G.1.mulVec (fun j ↦ (z j : ℝ)) 2 = (k : ℝ) * H)
    (hGamma : G.1.mulVec '' ((Submodule.span ℝ
      ({fun j ↦ (w (n + 1) j : ℝ), fun j ↦ (w n j : ℝ)} : Set (Fin 3 → ℝ)) : Set (Fin 3 → ℝ)) ∩
        Set.range (fun z : Fin 3 → ℤ ↦ fun j ↦ (z j : ℝ))) =
      {u : Fin 3 → ℝ | ∃ s i : ℤ,
        u = ![(s : ℝ) * (w (n + 1) 0 : ℝ) + (i : ℝ) * (w n 0 : ℝ), (i : ℝ) * L, 0]})
    (hrectK : ∀ k : ℕ, rectK c D (w (n + 1) 0 : ℝ) (w n 0 : ℝ) L t₀ ε k ⊆
      b2Set c D (w (n + 1) 0 : ℝ) (w n 0 : ℝ) L hc.le)
    {s₀ i₀ σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hz_mod : (z n : ℤ) ≡ s₀ * congrTargetExt z ((n : ℤ) - 1) +
      i₀ * congrTargetExt z ((n : ℤ) - 2) + σ * congrTargetExt z ((n : ℤ) - 3) [ZMOD m])
    (sTotk iTotk : ℤ) (wCk : Fin 3 → ℤ)
    (hwCk_comb : wCk = sTotk • w (n + 1) + iTotk • w n + σ • w (n - 1))
    (hsTotk_mod : sTotk ≡ s₀ [ZMOD m]) (hiTotk_mod : iTotk ≡ i₀ [ZMOD m])
    {κk : ℕ} {xyk : ℝ × ℝ} {yPrimek : ℝ}
    (hxy_mem : xyk ∈ rectK c D (w (n + 1) 0 : ℝ) (w n 0 : ℝ) L t₀ ε κk)
    (hxy_f2 : f2Map c (w (n + 1) 0 : ℝ) H hc.le xyk = ((wCk 0 : ℝ), ![yPrimek, H]))
    (hG_wCand : G.1.mulVec (fun j ↦ (wCk j : ℝ)) = ![(wCk 0 : ℝ), yPrimek, H])
    {Qthr : ℤ} (hQmin_le : Qmin ≤ Qthr) (hnw_le : (n : ℤ) * (w (n + 1) 0) + 1 ≤ Qthr)
    (hq1_le : w (n + 1) 0 ≤ Qthr) (hq_thr_pos : 0 ≤ Qthr) (hqk : Qthr < wCk 0)
    (vPrev vCk dispCk : Fin 2 → ℝ) (vMap_k : ℕ → Fin 2 → ℝ)
    (hvPrev_eq : vPrev = approxVec (stepSeqQ w) (stepSeqP w) (n - 1))
    (hvCk_def : vCk = ((wCk 0 : ℝ)⁻¹) • fun i : Fin 2 ↦ (wCk i.succ : ℝ))
    (hdisp_def : dispCk = (w (n + 1) 0 : ℝ) • vCk - fun i : Fin 2 ↦ (w (n + 1) i.succ : ℝ))
    (hvMap_def : ∀ j, vMap_k j = (w (j + 1) 0 : ℝ) • vCk - fun i : Fin 2 ↦ (w (j + 1) i.succ : ℝ))
    (hd : dispCk ≠ 0)
    (hcone : dispCk ∈ interior (coneRegion θ δ) ∧ dispCk 0 ≠ 0 ∧ dispCk 1 ≠ 0)
    (hsmall : D * diagQuadEllipsoid c hc.le dispCk / Real.sqrt c < H)
    (hrad_self : 2 * N dispCk < N (if n = 1 then -prevStepDisp w 0
      else (w n 0 : ℝ) • vCk - fun i : Fin 2 ↦ (w n i.succ : ℝ)))
    (hcauchy : N (vCk - vPrev) < (2 : ℝ) ^ (-(n : ℤ)))
    (hlen_self : Real.sqrt (wCk 0 : ℝ) * N dispCk ∈ interior (I (n - 1)))
    (hprev_k : ∀ j ∈ Finset.Ico 1 n,
      ((2 * N (vMap_k j) < N (if j = 1 then -prevStepDisp w 0 else vMap_k (j - 1))) ∧
        (Real.sqrt (stepSeqQ w j : ℝ) * N (vMap_k j) ∈ interior (I (j - 1))) ∧
        (vMap_k j ∈ interior (coneRegion θ δ) ∧ vMap_k j 0 ≠ 0 ∧ vMap_k j 1 ≠ 0) ∧
        (j + 1 < n → InOppositeQuadrants (vMap_k j) (vMap_k (j + 1))) ∧
        (∀ i : Fin 2, |vMap_k j i - stepDisp (stepSeqQ w) (stepSeqP w) (n - 1) j i| ≤
          (1 / (2 : ℝ) ^ (n - j + 1)) * |stepDisp (stepSeqQ w) (stepSeqP w) j j i|) ∧
        (j + 1 ≤ n - 1 → N (vMap_k (j + 1)) < N (vMap_k j))) ∧
      ((TauCeti.approxCylinder N vCk (stepSeqQ w j : ℝ) (N (vMap_k j)) ∩
          Set.range intVecToCyl = intVecToCyl '' {w (j + 2), w (j + 1), 0}) ∧
        Disjoint (interior (TauCeti.approxCylinder N vCk (stepSeqQ w j : ℝ) (N (vMap_k j))))
          (Set.range intVecToCyl)))
    (hopp_self : 2 ≤ n → InOppositeQuadrants (vMap_k (n - 1)) dispCk) :
    Qmin < wCk 0 ∧ StepProps N θ δ I m z n (Function.update w (n + 2) wCk) := by
  have hqC_pos : 0 < wCk 0 := lt_of_le_of_lt hq_thr_pos hqk
  have hqC_gt_qmin : Qmin < wCk 0 := lt_of_le_of_lt hQmin_le hqk
  have hq1_le_qC : w (n + 1) 0 ≤ wCk 0 := hq1_le.trans hqk.le
  have hq1' : 0 ≤ w (n - 1 + 2) 0 := by rw [show n - 1 + 2 = n + 1 by omega]; exact hq1.le
  have hgrowth_n : n * stepSeqQ w (n - 1) < (wCk 0).toNat := by
    have hlt : (n : ℤ) * (w (n + 1) 0) < wCk 0 := by omega
    have hq_eq : (stepSeqQ w (n - 1) : ℤ) = w (n + 1) 0 := by
      simpa [show n - 1 + 2 = n + 1 by omega] using stepSeqQ_cast hq1'
    exact Int.ofNat_lt.mp (by rw [Nat.cast_mul, hq_eq, Int.toNat_of_nonneg hqC_pos.le]; exact hlt)
  let w' : ℕ → Fin 3 → ℤ := Function.update w (n + 2) wCk
  have hupd_eq : n + 2 = (n - 1) + 3 := by omega
  have hw'_eq : w' = Function.update w ((n - 1) + 3) wCk := by simp [w', hupd_eq]
  have hw'_Q {j : ℕ} (hj : j ≤ n - 1) : stepSeqQ w' j = stepSeqQ w j := by
    rw [hw'_eq]; exact stepSeqQ_update_of_le _ hj
  have hw'_P {j : ℕ} (hj : j ≤ n - 1) : stepSeqP w' j = stepSeqP w j := by
    rw [hw'_eq]; exact stepSeqP_update_of_le _ hj
  have hdispC_eq : dispCk = (w (n + 1) 0 : ℝ) • (((wCk 0 : ℝ)⁻¹) •
      fun i : Fin 2 ↦ (wCk i.succ : ℝ)) - fun i : Fin 2 ↦ (w (n + 1) i.succ : ℝ) := by
    rw [hdisp_def, hvCk_def]
  have hcyl_self : TauCeti.approxCylinder N vCk (wCk 0 : ℝ) (N dispCk) ∩ Set.range intVecToCyl =
        intVecToCyl '' {wCk, w (n + 1), wCk - w (n + 1), 0} ∧
      Disjoint (interior (TauCeti.approxCylinder N vCk (wCk 0 : ℝ) (N dispCk)))
        (Set.range intVecToCyl) := by
    have hraw := cyl_self_eq_of_b2Set hN hc h_lower h_upper hH hG1 hG2 hq1 rfl hG_w₁ hG4 hG7a
      hGamma hq1_le_qC (hrectK κk hxy_mem)
      ((rectY_sub_rectDelta_pos hc hD hq₁R_pos hq₂R_nn hL ht₀.1 hε κk).trans_le
        ((mem_rectK_iff _ _ _ _ _ _ _ _ _).mp hxy_mem).2.2.1)
      (by simpa [Prod.eta] using hxy_f2) hG_wCand (hdispC_eq ▸ hsmall) (hdispC_eq ▸ hd)
    dsimp only at hraw
    rwa [← hvCk_def, ← hdisp_def] at hraw
  have hdisp_n (j : ℕ) (hj1 : 1 ≤ j) (hjn : j ≤ n) :
      stepDisp (stepSeqQ w') (stepSeqP w') n j = if j = n then dispCk else vMap_k j := by
    have hav_n : approxVec (stepSeqQ w') (stepSeqP w') n = vCk := by
      have hseqQ_nR : (stepSeqQ w' n : ℝ) = (wCk 0 : ℝ) := by
        simp only [w', stepSeqQ_apply, Function.update_self]
        exact_mod_cast Int.toNat_of_nonneg hqC_pos.le
      ext i; simp only [approxVec_apply, hseqQ_nR, hvCk_def, Pi.smul_apply, smul_eq_mul]
      fin_cases i <;> simp [w', stepSeqP_apply]
    by_cases hjeq : j = n
    · subst j; simp only [↓reduceIte, hdisp_def, stepDisp_def, hav_n]
      have h1 : (stepSeqQ w' (n - 1) : ℝ) = (w (n + 1) 0 : ℝ) := by
        rw [hw'_Q le_rfl]; exact_mod_cast (stepSeqQ_cast hq1').trans
          (by simp [show n - 1 + 2 = n + 1 by omega])
      have h2 : (fun i : Fin 2 ↦ (stepSeqP w' (n - 1) i : ℝ)) =
          fun i : Fin 2 ↦ (w (n + 1) i.succ : ℝ) := by
        rw [hw'_P le_rfl]; ext i; simp only [stepSeqP_apply, show n - 1 + 2 = n + 1 by omega]
        fin_cases i <;> rfl
      rw [h1, h2]
    · simp only [hjeq, ↓reduceIte, hvMap_def, stepDisp_def, hav_n]
      have hj_le : j - 1 ≤ n - 1 := by omega
      rw [hw'_Q hj_le, hw'_P hj_le]
      have h1 : (stepSeqQ w (j - 1) : ℝ) = (w (j + 1) 0 : ℝ) := by
        exact_mod_cast (stepSeqQ_cast (hw.fst_pos (j - 1) hj_le).le).trans
          (by simp [show j - 1 + 2 = j + 1 by omega])
      have h2 : (fun i : Fin 2 ↦ (stepSeqP w (j - 1) i : ℝ)) =
          fun i : Fin 2 ↦ (w (j + 1) i.succ : ℝ) := by
        ext i; simp only [stepSeqP_apply, show j + 1 = j - 1 + 2 by omega]; fin_cases i <;> rfl
      rw [h1, h2]
  have hp0 : prevStepDisp w' 0 = prevStepDisp w 0 := by
    rw [prevStepDisp_zero (by simpa [w', Function.update_of_ne (show (1 : ℕ) ≠ n + 2 by omega)]
      using hw.w1_fst), prevStepDisp_zero hw.w1_fst]
    simp [w']
  have hrad_self' : 2 * N dispCk < N (if n = 1 then -prevStepDisp w 0 else vMap_k (n - 1)) := by
    by_cases hn1 : n = 1
    · simpa [hn1] using hrad_self
    · simp only [hn1, ↓reduceIte] at hrad_self ⊢
      rwa [hvMap_def (n - 1), show n - 1 + 1 = n by omega]
  obtain ⟨hc1, hc2, hc3⟩ := ext_cand_assemble_cyl hn hw wCk hqC_pos vCk dispCk vMap_k hvCk_def
    hdisp_def hcyl_self hdisp_n fun j hj ↦ (hprev_k j hj).2
  obtain ⟨hd1, hd2, hd3, hd4, hd5, hd6⟩ := ext_cand_assemble_disp hn hw wCk hqC_pos vPrev vCk
    dispCk vMap_k hvPrev_eq hvCk_def hdisp_n hp0 hrad_self' hlen_self hcauchy hcone hopp_self
    fun j hj ↦ ⟨(hprev_k j hj).1.1, (hprev_k j hj).1.2.1, (hprev_k j hj).1.2.2.1,
      (hprev_k j hj).1.2.2.2.1, (hprev_k j hj).1.2.2.2.2.1⟩
  have hs : StepProps N θ δ I m z n w' := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      hc1, hc2, hc3, hd1, hd2, hd3, hd4, hd5, hd6⟩
    · simpa [w', Function.update_of_ne (show (0 : ℕ) ≠ n + 2 by omega)] using hw.w0_fst
    · simpa [w', Function.update_of_ne (show (1 : ℕ) ≠ n + 2 by omega)] using hw.w1_fst
    · simpa [w', Function.update_of_ne (show (2 : ℕ) ≠ n + 2 by omega)] using hw.w2_eq
    · intro m hm_le
      rcases eq_or_lt_of_le hm_le with hm_eq | _
      · subst m; simpa [w', Function.update_self] using hqC_pos
      · simpa [w', Function.update_of_ne (show m + 2 ≠ n + 2 by omega)] using
          hw.fst_pos m (by omega)
    · intro m hm1 hm_le
      rcases eq_or_lt_of_le hm_le with hm_eq | _
      · subst m
        rwa [show stepSeqQ w' n = (wCk 0).toNat by simp [w', stepSeqQ_apply], hw'_Q le_rfl]
      · rw [hw'_Q (by omega), hw'_Q (by omega)]; exact hw.growth m hm1 (by omega)
    · intro m hm_le
      rcases eq_or_lt_of_le hm_le with hm_eq | _
      · subst m
        simp only [w', Function.update_self, Function.update_of_ne (show n + 1 ≠ n + 2 by omega),
          Function.update_of_ne (show n ≠ n + 2 by omega)]
        have hbas' : IsIntLatticeBasis3 (w (n - 1)) (w n) (w (n + 1)) :=
          hbas.swap_12.swap_01.swap_12
        rcases hσ with rfl | rfl
        · simpa [hwCk_comb] using hbas'.linearUpdate sTotk iTotk
        · have hneg : wCk = sTotk • w (n + 1) + iTotk • w n - w (n - 1) := by
            simp only [hwCk_comb, neg_one_smul]; abel
          rw [hneg]; exact hbas'.linearUpdate_sub sTotk iTotk
      · simp only [w', Function.update_of_ne (show m + 2 ≠ n + 2 by omega),
          Function.update_of_ne (show m + 1 ≠ n + 2 by omega),
          Function.update_of_ne (show m ≠ n + 2 by omega)]
        exact hw.basis m (by omega)
    · intro m hm_le
      rcases eq_or_lt_of_le hm_le with hm_eq | _
      · subst m; simp only [w', Function.update_self]
        obtain ⟨hz1, hz2, hz3⟩ := congrTargetExt_step_prev hn hw
        have hsum : wCk 0 = sTotk * w (n + 1) 0 + iTotk * w n 0 + σ * w (n - 1) 0 := by
          simp [hwCk_comb]
        rw [hsum, congrTargetExt_of_one_le z hn]
        exact ((hsTotk_mod.mul hz1).add (hiTotk_mod.mul hz2)).add
          (Int.ModEq.refl σ |>.mul hz3) |>.trans hz_mod.symm
      · simpa [w', Function.update_of_ne (show m + 2 ≠ n + 2 by omega)] using hw.congr m (by omega)
    · rw [hp0]; exact hw.baseDisp_cone
    · rw [hp0]; exact hw.baseDisp_ne0
    · rw [hp0]; exact hw.baseDisp_ne1
  exact ⟨hqC_gt_qmin, hs⟩

private lemma exists_ext_stepProps_gt {N : Seminorm ℝ (Fin 2 → ℝ)} {c D : ℝ}
    (hBest : IsBestEllipsoid N 1 c D) (θ : ℝ) {δ : ℝ} (I : ℕ → Set ℝ)
    (hI_open : ∀ n : ℕ, ∃ a b : ℝ, a < b ∧ I n = Set.Ioo a b)
    (hI_sub : ∀ n : ℕ, I n ⊆ Set.Icc 0 (bestEllipsoidVal N))
    {m : ℕ} (hm : 0 < m) {z : ℕ → ℕ} (hz_rec : IsCongrRecurrence m z)
    {n : ℕ} (hn : 1 ≤ n) {w : ℕ → Fin 3 → ℤ} (hw : StepProps N θ δ I m z (n - 1) w)
    (Qmin : ℤ) :
    ∃ wCand : Fin 3 → ℤ, Qmin < wCand 0 ∧
      StepProps N θ δ I m z n (Function.update w (n + 2) wCand) := by
  have hN : N.IsDefinite := hBest.isDefinite
  have hc : 0 < c := hBest.1.c_pos
  have hD : 1 ≤ D := hBest.1.one_le_D
  have h_lower : ∀ u, diagQuadEllipsoid c hc.le u ≤ N u := fun u ↦ by
    simpa [diagQuadEllipsoid_apply] using hBest.1.lower_le u
  have h_upper : ∀ u, N u ≤ D * diagQuadEllipsoid c hc.le u := fun u ↦ by
    simpa [diagQuadEllipsoid_apply] using hBest.1.le_upper u
  let w₁ : Fin 3 → ℤ := w (n + 1)
  let w₂ : Fin 3 → ℤ := w n
  let w₃ : Fin 3 → ℤ := w (n - 1)
  have hq1 : 0 < w₁ 0 := by
    simpa [w₁, show n - 1 + 2 = n + 1 by omega] using hw.fst_pos (n - 1) le_rfl
  have hq2_nn : 0 ≤ w₂ 0 := by
    rcases (by omega : n = 1 ∨ 2 ≤ n) with rfl | hn2
    · simp [w₂, hw.w1_fst]
    · have hp := hw.fst_pos (n - 2) (by omega); rw [show n - 2 + 2 = n by omega] at hp; exact hp.le
  have hbas : IsIntLatticeBasis3 w₁ w₂ w₃ := by
    simpa [w₁, w₂, w₃, show n - 1 + 2 = n + 1 by omega, show n - 1 + 1 = n by omega] using
      hw.basis (n - 1) le_rfl
  obtain ⟨s₀, i₀, σ, hσ, hz_mod⟩ := hz_rec n hn
  obtain ⟨G, H, L, hH, hL, hG1, hG2, hG_w₁, hG4, hG5, hG_w₂, hG7a, _, hqLH, _, hGamma, _⟩ :=
    exists_shearGL_of_isIntLatticeBasis3 w₁ w₂ w₃ hbas hq1 hc σ hσ
  let uPrev : Fin 2 → ℝ := prevStepDisp w (n - 1)
  have huPrev_props : -uPrev ∈ interior (coneRegion θ δ) ∧ uPrev 0 ≠ 0 ∧ uPrev 1 ≠ 0 := by
    rcases (by omega : n = 1 ∨ 2 ≤ n) with rfl | hn2
    · exact ⟨hw.baseDisp_cone, hw.baseDisp_ne0, hw.baseDisp_ne1⟩
    · have hu_eq : uPrev = stepDisp (stepSeqQ w) (stepSeqP w) (n - 1) (n - 1) :=
        prevStepDisp_eq_stepDisp (by omega) (by rwa [show n - 1 + 1 = n by omega])
      have hdc := hw.disp_cone (n - 1) (n - 1) (by omega) le_rfl le_rfl
      rw [← hu_eq] at hdc
      exact ⟨(neg_mem_interior_coneRegion_iff θ δ uPrev).mpr hdc.1, hdc.2.1, hdc.2.2⟩
  have huPrev_ne : uPrev ≠ 0 := fun h0 ↦ huPrev_props.2.1 (by simp [h0])
  let Dtilde : ℝ := N uPrev / diagQuadEllipsoid c hc.le uPrev
  have hdiag_uP_pos : 0 < diagQuadEllipsoid c hc.le uPrev :=
    (isDefinite_diagQuadEllipsoid hc).pos_of_ne_zero huPrev_ne
  have hDtilde : 1 ≤ Dtilde := (one_le_div hdiag_uP_pos).mpr (h_lower uPrev)
  obtain ⟨a, b, hab, hIeq⟩ := hI_open (n - 1)
  obtain ⟨ha, hb⟩ := Ioo_subset_Icc_bounds hab (hIeq ▸ hI_sub (n - 1))
  have hb' : b ≤ ellipsoidBoundConstant 1 c D := hBest.bestEllipsoidVal_eq ▸ hb
  have hq₁R_pos : (0 : ℝ) < (w₁ 0 : ℝ) := Int.cast_pos.mpr hq1
  have hq₂R_nn : (0 : ℝ) ≤ (w₂ 0 : ℝ) := by exact_mod_cast hq2_nn
  obtain ⟨t₀, ε, ht₀, hε, hεX, hrectK, hirr, hYL_mem⟩ :=
    exists_t0_irrational_rectK (q := (w₁ 0 : ℝ)) (q₂ := (w₂ 0 : ℝ)) hc hD hq₁R_pos hq₂R_nn
      hL hH hDtilde ha hab hb'
  obtain ⟨κ, sTot, iTot, wCand, yPrime, hκ_mono, hwCand_comb, hsTot_mod, hiTot_mod,
      hrect, hG_wCand, hq_tend, hiTot_tend⟩ :=
    ext_cand_kronecker_seq hc hD hL hH ht₀.1 hε hq₁R_pos hq₂R_nn hqLH hεX hirr hm s₀ i₀ σ
      hG1 hG5 hG_w₁ hG_w₂
  let pCand : ℕ → Fin 2 → ℤ := fun k ↦ ![wCand k 1, wCand k 2]
  let vCand : ℕ → Fin 2 → ℝ := fun k ↦ ((wCand k 0 : ℝ)⁻¹) • fun i : Fin 2 ↦ (pCand k i : ℝ)
  let vPrev : Fin 2 → ℝ := approxVec (stepSeqQ w) (stepSeqP w) (n - 1)
  have hq1' : 0 ≤ w (n - 1 + 2) 0 := by rw [show n - 1 + 2 = n + 1 by omega]; exact hq1.le
  have hvPrev_eq : vPrev = ((w₁ 0 : ℝ)⁻¹) • fun i : Fin 2 ↦ (w₁ i.succ : ℝ) := by
    have hqeq : (stepSeqQ w (n - 1) : ℝ) = (w₁ 0 : ℝ) := by
      exact_mod_cast (stepSeqQ_cast hq1').trans (by simp [w₁, show n - 1 + 2 = n + 1 by omega])
    ext i; simp only [vPrev, approxVec_apply, hqeq, Pi.smul_apply, smul_eq_mul]
    fin_cases i <;> simp [stepSeqP_apply, w₁, show n - 1 + 2 = n + 1 by omega]
  have hwCand_lat (k : ℕ) (hk : 0 < wCand k 0) :
      approxLatVec (wCand k 0).toNat (pCand k) = wCand k := by
    ext j; fin_cases j <;> simp [pCand, Int.toNat_of_nonneg hk.le]
  have hv_tend : Tendsto vCand atTop (𝓝 vPrev) := by
    have ht := (tendsto_vCand_of_rectK hc hD hG2 hq1 hG_w₁ hq₂R_nn hL
      ht₀.1 hH hε hεX hκ_mono.tendsto_atTop hq_tend hrect fun k hqk ↦ by
        rw [hwCand_lat k hqk]; exact hG_wCand k).1
    rwa [hvPrev_eq.symm] at ht
  have hvCand_def (k : ℕ) :
      vCand k = ((wCand k 0 : ℝ)⁻¹) • fun i : Fin 2 ↦ (wCand k i.succ : ℝ) := by
    ext i; fin_cases i <;> rfl
  let dispCand : ℕ → Fin 2 → ℝ := fun k ↦ (w₁ 0 : ℝ) • vCand k - fun i : Fin 2 ↦ (w₁ i.succ : ℝ)
  have huPrev_eq : uPrev = (w₂ 0 : ℝ) • (((w₁ 0 : ℝ)⁻¹) • fun i : Fin 2 ↦ (w₁ i.succ : ℝ)) -
      fun i : Fin 2 ↦ (w₂ i.succ : ℝ) := by
    ext i; simp only [uPrev, prevStepDisp_def, w₂, show n - 1 + 1 = n by omega,
      show (approxVec (stepSeqQ w) (stepSeqP w) (n - 1) : Fin 2 → ℝ) = vPrev from rfl, hvPrev_eq]
  have hdisp_eq (k : ℕ) : dispCand k = (w₁ 0 : ℝ) • (vCand k - vPrev) := by
    ext i; simp only [dispCand, hvPrev_eq, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_sub, mul_inv_cancel_left₀ hq₁R_pos.ne']
  have hdisp_tend0 : Tendsto dispCand atTop (𝓝 (0 : Fin 2 → ℝ)) := by
    have hsmul : Tendsto (fun k ↦ (w₁ 0 : ℝ) • (vCand k - vPrev)) atTop (𝓝 (0 : Fin 2 → ℝ)) := by
      simpa [sub_self, smul_zero] using
        (tendsto_const_nhds (x := (w₁ 0 : ℝ))).smul (hv_tend.sub (tendsto_const_nhds (x := vPrev)))
    exact hsmul.congr fun k ↦ (hdisp_eq k).symm
  let Qthr : ℤ := max Qmin (max ((n : ℤ) * (w (n + 1) 0) + 1) (w₁ 0))
  have hq_thr_pos : 0 ≤ Qthr :=
    (le_trans (le_trans hq1.le (le_max_right _ _)) (le_max_right _ _))
  have hq_ev : ∀ᶠ k : ℕ in atTop, Qthr < wCand k 0 :=
    (hq_tend.eventually (eventually_gt_atTop (Qthr : ℝ))).mono fun _ hk ↦ by exact_mod_cast hk
  let xy : ℕ → ℝ × ℝ := fun k ↦ Classical.choose (hrect k)
  have hxy_mem (k : ℕ) : xy k ∈ rectK c D (w₁ 0 : ℝ) (w₂ 0 : ℝ) L t₀ ε (κ k) :=
    (Classical.choose_spec (hrect k)).1
  have hxy_f2 (k : ℕ) : f2Map c (w₁ 0 : ℝ) H hc.le (xy k) = ((wCand k 0 : ℝ), ![yPrime k, H]) :=
    (Classical.choose_spec (hrect k)).2
  obtain ⟨hdisp_ne_ev, hdisp_dir, hcone_self_ev, hsmall_ev, hrad_self_ev, hcauchy_ev⟩ :=
    ext_cand_self_ray_ev hN D hc hH hq₁R_pos hwCand_comb hvPrev_eq huPrev_eq huPrev_props
      hvCand_def hv_tend hiTot_tend hq_ev hq_thr_pos hw rfl
  have hlen_self_ev := ext_cand_self_len_ev hN hc hD hq₁R_pos hq₂R_nn hL hH ht₀ hε hqLH hG2 hq1
    rfl hG_w₁ huPrev_ne rfl ha hab hYL_mem hIeq hκ_mono hxy_mem hxy_f2 hG_wCand hq_ev hq_thr_pos
    dispCand vCand hvCand_def (fun _ ↦ rfl) hdisp_ne_ev hdisp_dir
  let vMap : ℕ → ℕ → Fin 2 → ℝ := fun k idx ↦
    (w (idx + 1) 0 : ℝ) • vCand k - fun i : Fin 2 ↦ (w (idx + 1) i.succ : ℝ)
  have hprev_rm (j : ℕ) (hj : j ∈ Finset.Ico 1 n) :=
    ext_cand_prev_j_rad_margin hw vPrev vCand hv_tend rfl (Finset.mem_Ico.mp hj).1
      (Finset.mem_Ico.mp hj).2
  have hprev_cy (j : ℕ) (hj : j ∈ Finset.Ico 1 n) :=
    ext_cand_prev_j_cyl hN hw vPrev vCand hv_tend rfl uPrev huPrev_ne rfl dispCand (fun _ ↦ rfl)
      hdisp_tend0 hdisp_ne_ev hdisp_dir (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2
      ((hprev_rm j hj).mono fun _ h ↦ h.2.2.2.2.2)
  have hprev_all := (Finset.eventually_all (Finset.Ico 1 n)).mpr fun j hj ↦
    (hprev_rm j hj).and (hprev_cy j hj)
  have hopp_self_ev := ext_cand_opp_self_ev hN vPrev vCand hv_tend rfl huPrev_props rfl
    dispCand hdisp_ne_ev hdisp_dir
  have hall := hq_ev.and (hdisp_ne_ev.and (hcone_self_ev.and (hsmall_ev.and (hrad_self_ev.and
    (hcauchy_ev.and (hlen_self_ev.and (hprev_all.and hopp_self_ev)))))))
  obtain ⟨k, hqk, hd, hcone, hsmall, hrad_self, hcauchy, hlen_self, hprev_k, hopp_self⟩ :=
    hall.exists
  exact ⟨wCand k, ext_cand_assemble_stepProps hN hc hn hw h_lower h_upper hH hL ht₀ hε hD hG1 hG2
    hq1 hq₁R_pos hq₂R_nn hbas hG_w₁ hG4 hG7a hGamma hrectK hσ hz_mod (sTot k) (iTot k) (wCand k)
    (hwCand_comb k) (hsTot_mod k) (hiTot_mod k) (hxy_mem k) (hxy_f2 k) (hG_wCand k)
    (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _)) hq_thr_pos hqk vPrev (vCand k) (dispCand k)
    (vMap k) rfl (hvCand_def k) rfl (fun _ ↦ rfl) hd hcone hsmall hrad_self hcauchy hlen_self
    hprev_k hopp_self⟩

/-- Given a prefix `w` satisfying `StepProps` up to `n - 1` (`1 ≤ n`), constructs two distinct
one-step extensions `w₀, w₁` with `w₀ 0 < w₁ 0` both preserving `StepProps` up to `n`. -/
theorem exists_two_ext_stepProps {N : Seminorm ℝ (Fin 2 → ℝ)} {c D : ℝ}
    (hBest : IsBestEllipsoid N 1 c D) (θ : ℝ) {δ : ℝ} (I : ℕ → Set ℝ)
    (hI_open : ∀ n : ℕ, ∃ a b : ℝ, a < b ∧ I n = Set.Ioo a b)
    (hI_sub : ∀ n : ℕ, I n ⊆ Set.Icc 0 (bestEllipsoidVal N))
    {m : ℕ} (hm : 0 < m) {z : ℕ → ℕ} (hz_rec : IsCongrRecurrence m z)
    {n : ℕ} (hn : 1 ≤ n) {w : ℕ → Fin 3 → ℤ} (hw : StepProps N θ δ I m z (n - 1) w) :
    ∃ w₀ w₁ : Fin 3 → ℤ, w₀ 0 < w₁ 0 ∧
      StepProps N θ δ I m z n (Function.update w (n + 2) w₀) ∧
      StepProps N θ δ I m z n (Function.update w (n + 2) w₁) := by
  obtain ⟨w₀, _, hw₀⟩ := exists_ext_stepProps_gt hBest θ I hI_open hI_sub hm hz_rec hn hw 0
  obtain ⟨w₁, hlt, hw₁⟩ :=
    exists_ext_stepProps_gt hBest θ I hI_open hI_sub hm hz_rec hn hw (w₀ 0)
  exact ⟨w₀, w₁, hlt, hw₀, hw₁⟩

end InductiveStep

end Papers.arxiv_2308_03049

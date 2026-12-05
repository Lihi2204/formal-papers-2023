module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominic Gold, Koray Karabina, Francis C.
   Motta, "An Algorithm for Persistent Homology Computation Using Homomorphic Encryption",
   arXiv:2307.01923 (v1), https://arxiv.org/abs/2307.01923v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_01923.CheonComparison
public import Papers.arxiv_2307_01923.SimplicialBoundary
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Approximate Low-Index Extraction (`Low`) and Comparison (`LowComp`)

This module formalizes the approximate binary-vector lowest-index extraction algorithm `Low` and
equality comparison algorithm `LowComp` for homomorphic persistent homology:

- index-offset scaling `transS`, `[1 / 2, 3 / 2)` normalization `transTL`, and `lowApprox`,
  with exact and approximate `maxidx` recovery (`low_maxidx_exact`, `low_maxidx_approx`), the
  boundary sharpness construction `low_maxidx_approx_sharp`, and pointwise error bounds
  (`low_error_exact`, `low_error_approx`, `low_error`);
- gap-ratio lower bound `c_bound_for_approx`, `alpha_to_delta`, and the repaired parameter
  selection theorem `low_parms`;
- threshold characterization `approx_low_iff` / `approx_low_disjoint_intervals`, exact indicator
  `lowcomp`, quadratic comparison scaling `transTC`, and `lowCompApprox` with pointwise error
  bounds (`lowcomp_error`, `lowcomp_error_of_lowApprox`);
- geometric-mean optimization `geometric_mean_opt`, optimal threshold `optimalPhi`, ratio bound
  `lowcomp_c_bound`, `alpha_to_eta`, the repaired parameter selection theorem `lowcomp_parms`,
  and the joint non-vacuity witness `low_and_lowcomp_error_nonvacuous`.
-/

namespace Papers.arxiv_2307_01923

public section

noncomputable section

/-! ### Transformations `S`, `T_L`, and Approximate `Low` -/

/-- Index-offset scaling `v i ↦ v i + i / n` separating binary entries by coordinate index. -/
def transS {n : ℕ} (v : Fin n → ℝ) : Fin n → ℝ := fun i ↦ v i + (i : ℝ) / n

theorem transS_def {n : ℕ} :
    @transS n = fun (v : Fin n → ℝ) (i : Fin n) ↦ v i + (i : ℝ) / n := by rfl

@[simp] theorem transS_apply {n : ℕ} (v : Fin n → ℝ) (i : Fin n) :
    transS v i = v i + (i : ℝ) / n := by rfl

/-- Affine normalization `v i ↦ (v i + 1) / 2` mapping `[0, 2)` into `[1 / 2, 3 / 2)`. -/
def transTL {n : ℕ} (v : Fin n → ℝ) : Fin n → ℝ := fun i ↦ (v i + 1) / 2

theorem transTL_def {n : ℕ} :
    @transTL n = fun (v : Fin n → ℝ) (i : Fin n) ↦ (v i + 1) / 2 := by rfl

@[simp] theorem transTL_apply {n : ℕ} (v : Fin n → ℝ) (i : Fin n) :
    transTL v i = (v i + 1) / 2 := by rfl

/-- Approximate `low` function `Low(v'; d, d', m, t)` formed by taking the dot product of the
index vector `[0, ..., n - 1]` with `maxIdxApprox (transTL (transS v')) d d' m t`. -/
def lowApprox {n : ℕ} (v' : Fin n → ℝ) (d d' m t : ℕ) : ℝ :=
  ∑ i : Fin n, (i : ℝ) * maxIdxApprox (transTL (transS v')) d d' m t i

theorem lowApprox_def {n : ℕ} :
    @lowApprox n = fun (v' : Fin n → ℝ) d d' m t ↦
      ∑ i : Fin n, (i : ℝ) * maxIdxApprox (transTL (transS v')) d d' m t i := by rfl

theorem lowApprox_eq {n : ℕ} (v' : Fin n → ℝ) (d d' m t : ℕ) :
    lowApprox v' d d' m t =
      ∑ i : Fin n, (i : ℝ) * maxIdxApprox (transTL (transS v')) d d' m t i := by rfl

@[simp] theorem lowApprox_apply {n : ℕ} (v' : Fin n → ℝ) (d d' m t : ℕ) :
    lowApprox v' d d' m t =
      ∑ i : Fin n, (i : ℝ) *
        Nat.iterate (maxIdxStep d m) t (maxIdxInit (transTL (transS v')) d') i := by
  rw [lowApprox_eq]; simp only [maxIdxApprox_apply]

private lemma transS_lt_of_lt_of_le {n : ℕ} [NeZero n] {v v' : Fin n → ℝ}
    (hnorm : ‖v' - v‖ < 1 / (2 * (n : ℝ))) {i j : Fin n} (hij : i < j) (hvij : v i ≤ v j) :
    transS v' i < transS v' j := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have hpi : ∀ k : Fin n, |v' k - v k| < 1 / (2 * (n : ℝ)) := fun k ↦ by
    simpa [Pi.sub_apply, Real.norm_eq_abs] using
      (pi_norm_lt_iff (div_pos one_pos (by positivity))).mp hnorm k
  have hi := (abs_sub_lt_iff.1 (hpi i)).1
  have hj := (abs_sub_lt_iff.1 (hpi j)).2
  have hij_real : (i : ℝ) + 1 ≤ (j : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Fin.lt_def.1 hij)
  have hdiv : ((i : ℝ) + 1) / n ≤ (j : ℝ) / n := div_le_div_of_nonneg_right hij_real hn.le
  have hhalf : 1 / (2 * (n : ℝ)) + 1 / (2 * (n : ℝ)) = 1 / (n : ℝ) := by
    field_simp [hn.ne']; ring
  rw [transS_apply, transS_apply]
  linarith [show ((i : ℝ) + 1) / n = (i : ℝ) / n + 1 / n by ring]

private lemma transS_gt_of_lt_of_gt {n : ℕ} [NeZero n] {v v' : Fin n → ℝ}
    (hv : IsBinaryVec v) (hnorm : ‖v' - v‖ < 1 / (2 * (n : ℝ)))
    {i j : Fin n} (hvji : v j < v i) :
    transS v' j < transS v' i := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have hvi : v i = 1 := ((isBinaryVec_iff v).1 hv i).resolve_left fun h0 ↦ by
    rcases (isBinaryVec_iff v).1 hv j with hj0 | hj1 <;> linarith
  have hvj : v j = 0 := ((isBinaryVec_iff v).1 hv j).resolve_right fun h1 ↦ by linarith
  have hpi : ∀ k : Fin n, |v' k - v k| < 1 / (2 * (n : ℝ)) := fun k ↦ by
    simpa [Pi.sub_apply, Real.norm_eq_abs] using
      (pi_norm_lt_iff (div_pos one_pos (by positivity))).mp hnorm k
  have hi := (abs_sub_lt_iff.1 (hpi i)).2
  have hj := (abs_sub_lt_iff.1 (hpi j)).1
  rw [hvi] at hi
  rw [hvj, sub_zero] at hj
  have hjn : (j : ℝ) ≤ (n : ℝ) - 1 := by
    have : ((j : ℕ) + 1 : ℝ) ≤ n := by exact_mod_cast j.isLt
    linarith
  have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
  have hji_div : (j : ℝ) / n - (i : ℝ) / n ≤ 1 - 1 / (n : ℝ) := by
    have h2 := div_le_div_of_nonneg_right (by linarith : (j : ℝ) - (i : ℝ) ≤ (n : ℝ) - 1) hn.le
    have h3 : ((n : ℝ) - 1) / n = 1 - 1 / (n : ℝ) := by field_simp [hn.ne']
    linarith [show (j : ℝ) / n - (i : ℝ) / n = ((j : ℝ) - (i : ℝ)) / n by ring]
  have hhalf : 1 / (2 * (n : ℝ)) + 1 / (2 * (n : ℝ)) = 1 / (n : ℝ) := by
    field_simp [hn.ne']; ring
  rw [transS_apply, transS_apply]
  linarith

private lemma lowReal_eq_last_of_forall_ne_one {n : ℕ} [NeZero n] {v : Fin n → ℝ}
    (hv : ∀ i : Fin n, v i ≠ 1) :
    lowReal v = ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.zero_lt_one⟩ := by
  classical
  rw [lowReal_def]
  exact dite_eq_right_iff.mpr fun ⟨i, hi⟩ ↦ absurd (Finset.mem_filter.1 hi).2 (hv i)

/-- If `v` is binary and `‖v' - v‖ < 1 / (2 * n)`, then `transS v'` has pairwise distinct
coordinates. -/
theorem transS_distinctCoords_of_norm_lt {n : ℕ} [NeZero n] {v v' : Fin n → ℝ}
    (hv : IsBinaryVec v) (hnorm : ‖v' - v‖ < 1 / (2 * (n : ℝ))) :
    DistinctCoords (transS v') := by
  rw [distinctCoords_iff]
  intro i j heq
  rcases lt_trichotomy i j with hij | rfl | hji
  · rcases le_or_gt (v i) (v j) with hle | hgt
    · exact absurd heq (ne_of_lt (transS_lt_of_lt_of_le hnorm hij hle))
    · exact absurd heq (ne_of_gt (transS_gt_of_lt_of_gt hv hnorm hgt))
  · rfl
  · rcases le_or_gt (v j) (v i) with hle | hgt
    · exact absurd heq (ne_of_gt (transS_lt_of_lt_of_le hnorm hji hle))
    · exact absurd heq (ne_of_lt (transS_gt_of_lt_of_gt hv hnorm hgt))

/-- For any binary vector `v` within supremum distance `< 1 / (2 * n)` of `v'`, `transS v'` has
distinct coordinates and `lowReal v = maxidx (transS v')`. -/
theorem low_maxidx_approx {n : ℕ} [NeZero n] {v v' : Fin n → ℝ}
    (hv : IsBinaryVec v) (hnorm : ‖v' - v‖ < 1 / (2 * (n : ℝ))) :
    DistinctCoords (transS v') ∧ lowReal v = maxidx (transS v') := by
  refine ⟨transS_distinctCoords_of_norm_lt hv hnorm, ?_⟩
  refine (eq_maxidx_of_forall_lt fun j hj ↦ ?_).symm
  by_cases hex : ∃ i : Fin n, v i = 1
  · have hvk : v (lowReal v) = 1 := lowReal_apply_eq_one hex
    rcases lt_or_gt_of_ne hj with hjk | hkj
    · have hvj_le : v j ≤ v (lowReal v) := by
        rcases (isBinaryVec_iff v).1 hv j with h0 | h1 <;> linarith
      exact transS_lt_of_lt_of_le hnorm hjk hvj_le
    · have hvj0 : v j = 0 :=
        ((isBinaryVec_iff v).1 hv j).resolve_right (ne_one_of_lowReal_lt hkj)
      exact transS_gt_of_lt_of_gt hv hnorm (by linarith)
  · have hv0 : ∀ i : Fin n, v i = 0 := fun i ↦
      ((isBinaryVec_iff v).1 hv i).resolve_right fun h1 ↦ hex ⟨i, h1⟩
    have hk_eq : (lowReal v : ℕ) = n - 1 :=
      congrArg Fin.val (lowReal_eq_last_of_forall_ne_one fun i h1 ↦ hex ⟨i, h1⟩)
    have hjk : j < lowReal v := by
      rw [Fin.lt_def, hk_eq]
      exact lt_of_le_of_ne (Nat.le_sub_one_of_lt j.isLt) fun heq ↦
        hj (Fin.ext (heq.trans hk_eq.symm))
    exact transS_lt_of_lt_of_le hnorm hjk (by rw [hv0 j, hv0 (lowReal v)])

/-- Exact correspondence between `lowReal v` and `maxidx (transS v)` for binary vectors `v`. -/
theorem low_maxidx_exact {n : ℕ} [NeZero n] {v : Fin n → ℝ} (hv : IsBinaryVec v) :
    DistinctCoords (transS v) ∧ lowReal v = maxidx (transS v) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  exact low_maxidx_approx hv (by simpa using div_pos one_pos (by positivity : 0 < 2 * (n : ℝ)))

/-- Sharpness of the `< 1 / (2 * n)` threshold in `low_maxidx_approx`: for every `n ≥ 2` and
`c > 0`, there exist a binary vector `v` and perturbation `v'` at supremum distance
`1 / (2 * n) + c` such that `transS v'` has distinct coordinates yet
`lowReal v ≠ maxidx (transS v')`. -/
theorem low_maxidx_approx_sharp {n : ℕ} [NeZero n] (hn : 2 ≤ n) {c : ℝ} (hc : 0 < c) :
    ∃ v v' : Fin n → ℝ, IsBinaryVec v ∧ ‖v' - v‖ = 1 / (2 * (n : ℝ)) + c ∧
      DistinctCoords (transS v') ∧ lowReal v ≠ maxidx (transS v') := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  let i0 : Fin n := ⟨0, by omega⟩
  let ilast : Fin n := ⟨n - 1, by omega⟩
  let r : ℝ := 1 / (2 * (n : ℝ)) + c
  have hr_pos : 0 < r := by dsimp [r]; positivity
  let v : Fin n → ℝ := fun i ↦ if i.val = 0 then 1 else 0
  let v' : Fin n → ℝ := fun i ↦
    if i.val = 0 then 1 - r else if i.val = n - 1 then r else -r
  have hv_bin : IsBinaryVec v := by
    rw [isBinaryVec_iff]
    intro i; dsimp [v]; split_ifs <;> simp
  have hdiff_abs : ∀ i : Fin n, |v' i - v i| = r := fun i ↦ by
    dsimp [v, v']
    by_cases hi0 : i.val = 0
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi0 h), ite_eq_left_iff.mpr (fun h ↦ absurd hi0 h)]
      norm_num [abs_neg, abs_of_pos hr_pos]
    · by_cases hil : i.val = n - 1
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi0),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hi0),
          ite_eq_left_iff.mpr (fun h ↦ absurd hil h)]
        rw [sub_zero, abs_of_pos hr_pos]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi0),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hi0),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hil)]
        rw [sub_zero, abs_neg, abs_of_pos hr_pos]
  have hnorm : ‖v' - v‖ = r := by
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg hr_pos.le]
      intro i
      rw [Pi.sub_apply, Real.norm_eq_abs]
      exact (hdiff_abs i).le
    · have h0_eq : ‖(v' - v) i0‖ = r := by
        rw [Pi.sub_apply, Real.norm_eq_abs]
        exact hdiff_abs i0
      exact h0_eq ▸ norm_le_pi_norm (v' - v) i0
  have hS0 : transS v' i0 = 1 - 1 / (2 * (n : ℝ)) - c := by
    rw [transS_apply]; dsimp [v', i0]
    norm_num [r]; ring
  have hSl : transS v' ilast = 1 - 1 / (2 * (n : ℝ)) + c := by
    rw [transS_apply]; dsimp [v', ilast]
    rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      Nat.cast_sub (by omega), Nat.cast_one]
    dsimp [r]; field_simp [hn_pos.ne']; ring
  have hSm : ∀ i : Fin n, i ≠ i0 → i ≠ ilast → transS v' i = (i : ℝ) / n - r := by
    intro i hi0 hil
    have hi0' : i.val ≠ 0 := fun h ↦ hi0 (Fin.ext h)
    have hil' : i.val ≠ n - 1 := fun h ↦ hil (Fin.ext h)
    rw [transS_apply]; dsimp [v']
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi0'),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hil')]
    ring
  have hlt_i0 : ∀ i : Fin n, i ≠ i0 → i ≠ ilast → transS v' i < transS v' i0 := by
    intro i hi0 hil
    rw [hSm i hi0 hil, hS0]
    have hlt1 : (i : ℝ) / n < 1 := (div_lt_one hn_pos).2 (by exact_mod_cast i.isLt)
    dsimp [r]; linarith
  have hlt_last : ∀ j : Fin n, j ≠ ilast → transS v' j < transS v' ilast := by
    intro j hj
    by_cases hj0 : j = i0
    · subst hj0; rw [hS0, hSl]; linarith
    · exact (hlt_i0 j hj0 hj).trans (by rw [hS0, hSl]; linarith)
  have hdist : DistinctCoords (transS v') := by
    rw [distinctCoords_iff]
    intro i j heq
    by_cases hil : i = ilast
    · subst hil
      by_contra hne
      exact (hlt_last j (fun h ↦ hne h.symm)).ne' heq
    · by_cases hjl : j = ilast
      · subst hjl
        exact absurd heq (hlt_last i hil).ne
      · by_cases hi0 : i = i0
        · subst hi0
          by_contra hne
          exact (hlt_i0 j (fun h ↦ hne h.symm) hjl).ne' heq
        · by_cases hj0 : j = i0
          · subst hj0
            exact absurd heq (hlt_i0 i hi0 hil).ne
          · rw [hSm i hi0 hil, hSm j hj0 hjl] at heq
            have hdiv : (i : ℝ) / n = (j : ℝ) / n := by linarith
            exact Fin.ext (Nat.cast_injective ((div_left_inj₀ hn_pos.ne').mp hdiv))
  have hmax : maxidx (transS v') = ilast := eq_maxidx_of_forall_lt hlt_last
  have hlow : lowReal v = i0 := by
    apply lowReal_eq_of_eq_one
    · dsimp [v, i0]
    · intro j hj
      have hj0 : j.val ≠ 0 := by
        have : i0.val < j.val := hj
        dsimp [i0] at this; omega
      dsimp [v]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj0)]; norm_num
  refine ⟨v, v', hv_bin, hnorm, hdist, ?_⟩
  rw [hlow, hmax]
  intro heq
  have := congrArg Fin.val heq
  dsimp [i0, ilast] at this
  omega

/-- For any vector `v'` with entries in `[0, 1]`, `transTL (transS v')` maps into
`[1 / 2, 3 / 2)^n`. -/
theorem transTL_transS_mem_Ico {n : ℕ} [NeZero n] {v' : Fin n → ℝ}
    (hv' : ∀ i, v' i ∈ Set.Icc (0 : ℝ) 1) (i : Fin n) :
    transTL (transS v') i ∈ Set.Ico (1 / 2 : ℝ) (3 / 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have hi0 : 0 ≤ (i : ℝ) / n := div_nonneg (Nat.cast_nonneg _) hn_pos.le
  have hi1 : (i : ℝ) / n < 1 := (div_lt_one hn_pos).2 (by exact_mod_cast i.isLt)
  rw [transTL_apply, transS_apply]
  exact ⟨by linarith [(hv' i).1], by linarith [(hv' i).2]⟩

/-- `transTL` preserves the `DistinctCoords` property. -/
theorem transTL_distinctCoords {n : ℕ} {u : Fin n → ℝ} (hu : DistinctCoords u) :
    DistinctCoords (transTL u) := by
  rw [distinctCoords_iff] at hu ⊢
  intro i j h
  rw [transTL_apply, transTL_apply] at h
  exact hu (by linarith)

/-- `transTL` preserves `maxidx` on vectors with distinct coordinates. -/
theorem maxidx_transTL {n : ℕ} [NeZero n] {u : Fin n → ℝ} (hu : DistinctCoords u) :
    maxidx (transTL u) = maxidx u := by
  apply eq_maxidx_of_forall_lt
  intro j hj
  rw [transTL_apply, transTL_apply]
  linarith [maxidx_spec hu hj]

private lemma sum_fin_cast_eq (n : ℕ) :
    ∑ i : Fin n, (i : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    push_cast
    ring

private lemma lowApprox_sub_lowReal_lt {n : ℕ} (hn : 2 ≤ n) {v' : Fin n → ℝ} {k : Fin n}
    {d d' m t : ℕ} {α : ℝ}
    (hbound : ‖maxIdxApprox (transTL (transS v')) d d' m t - stdBasis k‖ < (2 : ℝ) ^ (-α)) :
    |lowApprox v' d d' m t - (k : ℝ)| < ((n : ℝ) * ((n : ℝ) - 1) / 2) * (2 : ℝ) ^ (-α) := by
  have hpi : ∀ i : Fin n,
      |maxIdxApprox (transTL (transS v')) d d' m t i - stdBasis k i| < (2 : ℝ) ^ (-α) := by
    intro i
    simpa [Pi.sub_apply, Real.norm_eq_abs] using
      (pi_norm_lt_iff (Real.rpow_pos_of_pos (by norm_num) (-α))).mp hbound i
  have hsum_std : ∑ i : Fin n, (i : ℝ) * stdBasis k i = (k : ℝ) := by
    simp only [stdBasis_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  rw [lowApprox_eq, ← hsum_std, ← Finset.sum_sub_distrib]
  have habs_le : |∑ i : Fin n, ((i : ℝ) * maxIdxApprox (transTL (transS v')) d d' m t i -
      (i : ℝ) * stdBasis k i)| ≤
      ∑ i : Fin n, (i : ℝ) * |maxIdxApprox (transTL (transS v')) d d' m t i - stdBasis k i| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  have hlt : ∑ i : Fin n, (i : ℝ) * |maxIdxApprox (transTL (transS v')) d d' m t i -
      stdBasis k i| < ∑ i : Fin n, (i : ℝ) * (2 : ℝ) ^ (-α) := by
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨⟨1, by omega⟩, Finset.mem_univ _, ?_⟩
    · exact mul_le_mul_of_nonneg_left (hpi i).le (Nat.cast_nonneg _)
    · have h1pos : (0 : ℝ) < ((⟨1, by omega⟩ : Fin n) : ℝ) := by norm_num
      exact mul_lt_mul_of_pos_left (hpi ⟨1, by omega⟩) h1pos
  rw [← Finset.sum_mul, sum_fin_cast_eq n] at hlt
  exact habs_le.trans_lt hlt

/-- Error bound for `lowApprox` applied to an exact binary vector `v` when `2 ≤ n`. -/
theorem low_error_exact {n : ℕ} [NeZero n] (hn : 2 ≤ n) {v : Fin n → ℝ} (hv : IsBinaryVec v)
    {d d' m t : ℕ} {α : ℝ}
    (hMaxIdx : ‖maxIdxApprox (transTL (transS v)) d d' m t -
      stdBasis (maxidx (transTL (transS v)))‖ < (2 : ℝ) ^ (-α)) :
    |lowApprox v d d' m t - (lowReal v : ℝ)| <
      ((n : ℝ) * ((n : ℝ) - 1) / 2) * (2 : ℝ) ^ (-α) := by
  obtain ⟨hdist, hmax⟩ := low_maxidx_exact hv
  have hmaxTL : maxidx (transTL (transS v)) = lowReal v := (maxidx_transTL hdist).trans hmax.symm
  rw [hmaxTL] at hMaxIdx
  exact lowApprox_sub_lowReal_lt hn hMaxIdx

/-- Perturbation bound comparing `lowApprox v'` against `lowApprox v` when
`‖v' - v‖ < 1 / (2 * n)` and `2 ≤ n`. -/
theorem low_error_approx {n : ℕ} [NeZero n] (hn : 2 ≤ n) {v v' : Fin n → ℝ}
    (hv : IsBinaryVec v) (hv' : ∀ i, v' i ∈ Set.Icc (0 : ℝ) 1)
    (hnorm : ‖v' - v‖ < 1 / (2 * (n : ℝ))) {d d' m t : ℕ} {α : ℝ}
    (hMaxIdx : ∀ x : Fin n → ℝ, x = transTL (transS v) ∨ x = transTL (transS v') →
      (∀ i, x i ∈ Set.Ico (1 / 2 : ℝ) (3 / 2)) →
      DistinctCoords x → ‖maxIdxApprox x d d' m t - stdBasis (maxidx x)‖ < (2 : ℝ) ^ (-α)) :
    |lowApprox v' d d' m t - lowApprox v d d' m t| <
      (n : ℝ) * ((n : ℝ) - 1) * (2 : ℝ) ^ (-α) := by
  have hv_mem : ∀ i, v i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
    rcases (isBinaryVec_iff v).1 hv i with h0 | h1 <;> [rw [h0]; rw [h1]] <;> norm_num
  obtain ⟨hdist, hmax⟩ := low_maxidx_exact hv
  obtain ⟨hdist', hmax'⟩ := low_maxidx_approx hv hnorm
  have hbound := hMaxIdx (transTL (transS v)) (Or.inl rfl) (transTL_transS_mem_Ico hv_mem)
    (transTL_distinctCoords hdist)
  have hbound' := hMaxIdx (transTL (transS v')) (Or.inr rfl) (transTL_transS_mem_Ico hv')
    (transTL_distinctCoords hdist')
  rw [(maxidx_transTL hdist).trans hmax.symm] at hbound
  rw [(maxidx_transTL hdist').trans hmax'.symm] at hbound'
  have hpi : ∀ i : Fin n,
      |maxIdxApprox (transTL (transS v')) d d' m t i -
        maxIdxApprox (transTL (transS v)) d d' m t i| < 2 * (2 : ℝ) ^ (-α) := by
    intro i
    have h1 : |maxIdxApprox (transTL (transS v)) d d' m t i - stdBasis (lowReal v) i| <
        (2 : ℝ) ^ (-α) := by
      simpa [Pi.sub_apply, Real.norm_eq_abs] using
        (pi_norm_lt_iff (Real.rpow_pos_of_pos (by norm_num) (-α))).mp hbound i
    have h2 : |maxIdxApprox (transTL (transS v')) d d' m t i - stdBasis (lowReal v) i| <
        (2 : ℝ) ^ (-α) := by
      simpa [Pi.sub_apply, Real.norm_eq_abs] using
        (pi_norm_lt_iff (Real.rpow_pos_of_pos (by norm_num) (-α))).mp hbound' i
    have htri : |maxIdxApprox (transTL (transS v')) d d' m t i -
        maxIdxApprox (transTL (transS v)) d d' m t i| ≤
        |maxIdxApprox (transTL (transS v')) d d' m t i - stdBasis (lowReal v) i| +
          |maxIdxApprox (transTL (transS v)) d d' m t i - stdBasis (lowReal v) i| := by
      rw [abs_sub_comm (maxIdxApprox (transTL (transS v)) d d' m t i)]
      exact abs_sub_le _ _ _
    linarith
  rw [lowApprox_eq, lowApprox_eq, ← Finset.sum_sub_distrib]
  have habs_le : |∑ i : Fin n, ((i : ℝ) * maxIdxApprox (transTL (transS v')) d d' m t i -
      (i : ℝ) * maxIdxApprox (transTL (transS v)) d d' m t i)| ≤
      ∑ i : Fin n, (i : ℝ) * |maxIdxApprox (transTL (transS v')) d d' m t i -
        maxIdxApprox (transTL (transS v)) d d' m t i| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  have hlt : ∑ i : Fin n, (i : ℝ) * |maxIdxApprox (transTL (transS v')) d d' m t i -
      maxIdxApprox (transTL (transS v)) d d' m t i| <
      ∑ i : Fin n, (i : ℝ) * (2 * (2 : ℝ) ^ (-α)) := by
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨⟨1, by omega⟩, Finset.mem_univ _, ?_⟩
    · exact mul_le_mul_of_nonneg_left (hpi i).le (Nat.cast_nonneg _)
    · have h1pos : (0 : ℝ) < ((⟨1, by omega⟩ : Fin n) : ℝ) := by norm_num
      exact mul_lt_mul_of_pos_left (hpi ⟨1, by omega⟩) h1pos
  rw [← Finset.sum_mul, sum_fin_cast_eq n] at hlt
  have hcalc : (n : ℝ) * ((n : ℝ) - 1) / 2 * (2 * (2 : ℝ) ^ (-α)) =
      (n : ℝ) * ((n : ℝ) - 1) * (2 : ℝ) ^ (-α) := by ring
  exact (habs_le.trans_lt hlt).trans_eq hcalc

/-- Total error bound for `lowApprox` on an approximately binary vector `v'` when `2 ≤ n`. -/
theorem low_error {n : ℕ} [NeZero n] (hn : 2 ≤ n) {α : ℝ} {v v' : Fin n → ℝ}
    (hv : IsBinaryVec v) (hv' : ∀ i, v' i ∈ Set.Icc (0 : ℝ) 1)
    (hnorm : ‖v' - v‖ < 1 / (2 * (n : ℝ))) {d d' m t : ℕ}
    (hMaxIdx : ∀ x : Fin n → ℝ, x = transTL (transS v) ∨ x = transTL (transS v') →
      (∀ i, x i ∈ Set.Ico (1 / 2 : ℝ) (3 / 2)) →
      DistinctCoords x → ‖maxIdxApprox x d d' m t - stdBasis (maxidx x)‖ < (2 : ℝ) ^ (-α)) :
    |lowApprox v' d d' m t - (lowReal v : ℝ)| <
      (3 / 2 : ℝ) * n * ((n : ℝ) - 1) * (2 : ℝ) ^ (-α) := by
  have hv_mem : ∀ i, v i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
    rcases (isBinaryVec_iff v).1 hv i with h0 | h1 <;> [rw [h0]; rw [h1]] <;> norm_num
  have hdist := (low_maxidx_exact hv).1
  have h1 := low_error_approx hn hv hv' hnorm hMaxIdx
  have h2 := low_error_exact hn hv
    (hMaxIdx (transTL (transS v)) (Or.inl rfl) (transTL_transS_mem_Ico hv_mem)
      (transTL_distinctCoords hdist))
  have htri : |lowApprox v' d d' m t - (lowReal v : ℝ)| ≤
      |lowApprox v' d d' m t - lowApprox v d d' m t| +
        |lowApprox v d d' m t - (lowReal v : ℝ)| := abs_sub_le _ _ _
  linarith

/-! ### Parameter Selection for `Low` -/

/-- Lower bound on the ratio of the largest to every other coordinate of `transTL (transS v')`
when `v'` is within supremum distance `ε / (2 * n)` of a binary vector `v` (`0 ≤ ε < 1`,
`2 ≤ n`). -/
theorem c_bound_for_approx {n : ℕ} [NeZero n] (hn : 2 ≤ n) {v v' : Fin n → ℝ}
    (hv : IsBinaryVec v) (hv' : ∀ i, v' i ∈ Set.Icc (0 : ℝ) 1)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hnorm : ‖v - v'‖ ≤ ε / (2 * (n : ℝ))) :
    let x' := transTL (transS v')
    let k := maxidx x'
    DistinctCoords x' ∧ k = lowReal v ∧
      (1 + (2 - 2 * ε) / (6 * (n : ℝ) - 4 + ε)) ∈ Set.Ioo (1 : ℝ) 3 ∧
      ∀ j ≠ k, (1 + (2 - 2 * ε) / (6 * (n : ℝ) - 4 + ε)) * x' j ≤ x' k := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnorm_lt : ‖v' - v‖ < 1 / (2 * (n : ℝ)) := by
    rw [norm_sub_rev]
    exact hnorm.trans_lt (div_lt_div_of_pos_right hε1 (by positivity))
  obtain ⟨hdistS, hmaxS⟩ := low_maxidx_approx hv hnorm_lt
  have hdist : DistinctCoords (transTL (transS v')) := transTL_distinctCoords hdistS
  have hk_eq : maxidx (transTL (transS v')) = lowReal v :=
    (maxidx_transTL hdistS).trans hmaxS.symm
  have hden_pos : 0 < 6 * (n : ℝ) - 4 + ε := by linarith
  have hnum_pos : 0 < 2 - 2 * ε := by linarith
  have hc_mem : (1 + (2 - 2 * ε) / (6 * (n : ℝ) - 4 + ε)) ∈ Set.Ioo (1 : ℝ) 3 := by
    refine ⟨by linarith [div_pos hnum_pos hden_pos], ?_⟩
    have hlt2 : (2 - 2 * ε) / (6 * (n : ℝ) - 4 + ε) < 2 := by
      rw [div_lt_iff₀ hden_pos]; linarith
    linarith
  refine ⟨hdist, hk_eq, hc_mem, ?_⟩
  intro j hj
  rw [hk_eq] at hj ⊢
  set k := lowReal v
  have hpi : ∀ i : Fin n, |v i - v' i| ≤ ε / (2 * (n : ℝ)) := fun i ↦ by
    simpa [Pi.sub_apply, Real.norm_eq_abs] using (norm_le_pi_norm (v - v') i).trans hnorm
  have h4n_pos : 0 < 4 * (n : ℝ) := by positivity
  have h4nx : ∀ i : Fin n,
      4 * (n : ℝ) * transTL (transS v') i = 2 * (n : ℝ) * v' i + 2 * (i : ℝ) + 2 * (n : ℝ) := by
    intro i; rw [transTL_apply, transS_apply]; field_simp [hn_pos.ne']; ring
  have hv'_low : ∀ i : Fin n, v i = 1 → 2 * (n : ℝ) - ε ≤ 2 * (n : ℝ) * v' i := by
    intro i hvi
    have h1 := (abs_sub_le_iff.1 (hpi i)).1
    rw [hvi] at h1
    have hmul := mul_le_mul_of_nonneg_left (by linarith : 1 - ε / (2 * (n : ℝ)) ≤ v' i)
      (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ))
    have heq : 2 * (n : ℝ) * (1 - ε / (2 * (n : ℝ))) = 2 * (n : ℝ) - ε := by
      field_simp [hn_pos.ne']
    linarith
  have hv'_high : ∀ i : Fin n, v i = 0 → 2 * (n : ℝ) * v' i ≤ ε := by
    intro i hvi
    have h2 := (abs_sub_le_iff.1 (hpi i)).2
    rw [hvi, sub_zero] at h2
    have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ))
    have heq : 2 * (n : ℝ) * (ε / (2 * (n : ℝ))) = ε := by field_simp [hn_pos.ne']
    linarith
  have hbounds : 2 - 2 * ε ≤ 4 * (n : ℝ) * (transTL (transS v') k - transTL (transS v') j) ∧
      4 * (n : ℝ) * transTL (transS v') j ≤ 6 * (n : ℝ) - 4 + ε := by
    have h4diff : 4 * (n : ℝ) * (transTL (transS v') k - transTL (transS v') j) =
        4 * (n : ℝ) * transTL (transS v') k - 4 * (n : ℝ) * transTL (transS v') j := by ring
    rcases (isBinaryVec_iff v).1 hv j with hvj0 | hvj1
    · rcases (isBinaryVec_iff v).1 hv k with hvk0 | hvk1
      · have hno1 : ∀ i : Fin n, v i ≠ 1 := fun i hi ↦ by
          have := lowReal_apply_eq_one ⟨i, hi⟩
          change v k = 1 at this
          linarith
        have hk_last : (k : ℕ) = n - 1 :=
          congrArg Fin.val (lowReal_eq_last_of_forall_ne_one hno1)
        have hj_lt : j.val < n - 1 := by
          have hne : j.val ≠ n - 1 := fun heq ↦ hj (Fin.ext (heq.trans hk_last.symm))
          have := j.isLt
          omega
        have hj_le : (j : ℝ) ≤ (n : ℝ) - 2 := by
          have : (j.val : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : j.val ≤ n - 2)
          rwa [Nat.cast_sub (by omega), Nat.cast_ofNat] at this
        have hk_real : (k : ℝ) = (n : ℝ) - 1 := by
          rw [hk_last, Nat.cast_sub (by omega), Nat.cast_one]
        have hxj : 4 * (n : ℝ) * transTL (transS v') j ≤ 4 * (n : ℝ) - 4 + ε := by
          rw [h4nx j]; linarith [hv'_high j hvj0]
        have hxk : 4 * (n : ℝ) - 2 ≤ 4 * (n : ℝ) * transTL (transS v') k := by
          rw [h4nx k]
          have h0 : 0 ≤ 2 * (n : ℝ) * v' k := by have := (hv' k).1; positivity
          linarith
        exact ⟨by linarith, by linarith⟩
      · have hj_le : (j : ℝ) ≤ (n : ℝ) - 1 := by
          have : (j.val : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
            exact_mod_cast (Nat.le_sub_one_of_lt j.isLt)
          rwa [Nat.cast_sub (by omega), Nat.cast_one] at this
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
        have hxj : 4 * (n : ℝ) * transTL (transS v') j ≤ 4 * (n : ℝ) - 2 + ε := by
          rw [h4nx j]; linarith [hv'_high j hvj0]
        have hxk : 4 * (n : ℝ) - ε ≤ 4 * (n : ℝ) * transTL (transS v') k := by
          rw [h4nx k]; linarith [hv'_low k hvk1]
        exact ⟨by linarith, by linarith⟩
    · have hvk1 : v k = 1 := lowReal_apply_eq_one ⟨j, hvj1⟩
      have hjk : j < k := lt_of_le_of_ne (not_lt.mp fun hkj ↦ ne_one_of_lowReal_lt hkj hvj1) hj
      have hjk_real : (j : ℝ) + 1 ≤ (k : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Fin.lt_def.1 hjk)
      have hj_le : (j : ℝ) ≤ (n : ℝ) - 2 := by
        have hk_le : k.val ≤ n - 1 := Nat.le_sub_one_of_lt k.isLt
        have : (j.val : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := by
          exact_mod_cast (by have := Fin.lt_def.1 hjk; omega : j.val ≤ n - 2)
        rwa [Nat.cast_sub (by omega), Nat.cast_ofNat] at this
      have hxj : 4 * (n : ℝ) * transTL (transS v') j ≤ 4 * (n : ℝ) + 2 * (j : ℝ) := by
        rw [h4nx j]
        have h1 : 2 * (n : ℝ) * v' j ≤ 2 * (n : ℝ) :=
          mul_le_of_le_one_right (by positivity) (hv' j).2
        linarith
      have hxk : 4 * (n : ℝ) + 2 * (j : ℝ) + 2 - ε ≤
          4 * (n : ℝ) * transTL (transS v') k := by
        rw [h4nx k]; linarith [hv'_low k hvk1]
      exact ⟨by linarith, by linarith⟩
  have hxj_nn : 0 ≤ 4 * (n : ℝ) * transTL (transS v') j := by
    rw [h4nx j]
    have := (hv' j).1
    have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
    positivity
  have hmain : (2 - 2 * ε) * (4 * (n : ℝ) * transTL (transS v') j) ≤
      (6 * (n : ℝ) - 4 + ε) *
        (4 * (n : ℝ) * (transTL (transS v') k - transTL (transS v') j)) := by
    nlinarith [hbounds.1, hbounds.2]
  have hdiv1 : (2 - 2 * ε) * transTL (transS v') j ≤
      (6 * (n : ℝ) - 4 + ε) * (transTL (transS v') k - transTL (transS v') j) := by
    have hmul : 4 * (n : ℝ) * ((2 - 2 * ε) * transTL (transS v') j) ≤
        4 * (n : ℝ) *
          ((6 * (n : ℝ) - 4 + ε) * (transTL (transS v') k - transTL (transS v') j)) := by
      linarith
    exact le_of_mul_le_mul_left hmul h4n_pos
  have hdiv2 : (2 - 2 * ε) / (6 * (n : ℝ) - 4 + ε) * transTL (transS v') j ≤
      transTL (transS v') k - transTL (transS v') j := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
    linarith
  linarith

/-- Translates the target `Low` accuracy `δ` into the exponent `α` required for `MaxIdx`. -/
theorem alpha_to_delta {n : ℕ} (hn : 2 ≤ n) {δ α : ℝ} (hδ : 0 < δ)
    (hα_delta : α > Real.logb 2 3 + 2 * Real.logb 2 n - Real.logb 2 δ - 1) :
    (3 / 2 : ℝ) * n * ((n : ℝ) - 1) * (2 : ℝ) ^ (-α) < δ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have harg_pos : 0 < 3 * (n : ℝ) ^ 2 / δ := by positivity
  have hlog_eq : Real.logb 2 (3 * (n : ℝ) ^ 2 / δ) =
      Real.logb 2 3 + 2 * Real.logb 2 n - Real.logb 2 δ := by
    rw [Real.logb_div (by positivity) hδ.ne', Real.logb_mul (by norm_num) (by positivity),
      Real.logb_pow]
    ring
  have hlt_pow : 3 * (n : ℝ) ^ 2 / δ < (2 : ℝ) ^ (α + 1) := by
    rw [← Real.logb_lt_iff_lt_rpow (by norm_num) harg_pos, hlog_eq]
    linarith
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (α + 1) := Real.rpow_pos_of_pos (by norm_num) _
  have hmul : 3 * (n : ℝ) ^ 2 < δ * (2 : ℝ) ^ (α + 1) := by
    linarith [(div_lt_iff₀ hδ).1 hlt_pow]
  have h2neg : (2 : ℝ) ^ (-(α + 1)) = (2 : ℝ) ^ (-α) / 2 := by
    rw [show -(α + 1) = -α + (-1 : ℝ) by ring, Real.rpow_add (by norm_num),
      Real.rpow_neg_one, div_eq_mul_inv]
  have hmul2 : 3 * (n : ℝ) ^ 2 * (2 : ℝ) ^ (-(α + 1)) < δ := by
    have hinv : (2 : ℝ) ^ (-(α + 1)) = ((2 : ℝ) ^ (α + 1))⁻¹ := Real.rpow_neg (by norm_num) _
    rw [hinv, ← div_eq_mul_inv, div_lt_iff₀ hpow_pos]
    exact hmul
  have hsub_lt : (n : ℝ) * ((n : ℝ) - 1) < (n : ℝ) ^ 2 := by nlinarith
  have hstep : (3 / 2 : ℝ) * n * ((n : ℝ) - 1) * (2 : ℝ) ^ (-α) =
      3 * ((n : ℝ) * ((n : ℝ) - 1)) * (2 : ℝ) ^ (-(α + 1)) := by
    rw [h2neg]; ring
  rw [hstep]
  have h3lt : 3 * ((n : ℝ) * ((n : ℝ) - 1)) * (2 : ℝ) ^ (-(α + 1)) <
      3 * (n : ℝ) ^ 2 * (2 : ℝ) ^ (-(α + 1)) := by
    gcongr
  exact h3lt.trans hmul2

/-- Repaired parameter selection theorem for `Low` using `maxIdxApprox_error_bound`: for `2 ≤ n`,
a binary vector `v` and `[0, 1]^n` approximation `v'` with `‖v - v'‖ ≤ ε / (2 * n)` (`0 ≤ ε < 1`),
and target accuracy `δ > 0`, choosing `α, t, d, d'` per the repaired bounds guarantees
`|lowApprox v' d d' m t - lowReal v| < δ`. -/
theorem low_parms {n : ℕ} [NeZero n] (hn : 2 ≤ n) {v v' : Fin n → ℝ}
    (hv : IsBinaryVec v) (hv' : ∀ i, v' i ∈ Set.Icc (0 : ℝ) 1)
    {ε δ α : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hnorm : ‖v - v'‖ ≤ ε / (2 * (n : ℝ)))
    (hδ : 0 < δ) (hα : 0 < α)
    (hα_delta : α > Real.logb 2 3 + 2 * Real.logb 2 n - Real.logb 2 δ - 1)
    {d d' m t : ℕ} (hm : 2 ≤ m)
    (ht : let c : ℝ := 1 + (2 - 2 * ε) / (6 * (n : ℝ) - 4 + ε)
      (t : ℝ) ≥ (Real.logb 2 (α + Real.logb 2 n + 2) - Real.logb 2 (Real.logb 2 c)) /
        Real.logb 2 m)
    (hd_min : let c : ℝ := 1 + (2 - 2 * ε) / (6 * (n : ℝ) - 4 + ε)
      min (d : ℝ) (d' : ℝ) ≥
        Real.logb 2 (2 * α + 10 + 3 * Real.logb 2 n + max 0 (-Real.logb 2 (Real.logb 2 c))) +
          ((m : ℝ) - 1) * Real.logb 2 n - 1) :
    |lowApprox v' d d' m t - (lowReal v : ℝ)| < δ := by
  obtain ⟨hdist, hmax_eq, hc_mem, hratio⟩ := c_bound_for_approx hn hv hv' hε0 hε1 hnorm
  have hmem : ∀ i, transTL (transS v') i ∈ Set.Ico (1 / 2 : ℝ) (3 / 2) :=
    transTL_transS_mem_Ico hv'
  have hmax_bound := maxIdxApprox_error_bound hn hmem hdist rfl hc_mem hratio hα hm ht hd_min
  rw [hmax_eq] at hmax_bound
  have hlow_lt := lowApprox_sub_lowReal_lt hn hmax_bound
  have hle_three_halves : ((n : ℝ) * ((n : ℝ) - 1) / 2) * (2 : ℝ) ^ (-α) ≤
      (3 / 2 : ℝ) * n * ((n : ℝ) - 1) * (2 : ℝ) ^ (-α) := by
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hsub_nn : 0 ≤ (n : ℝ) - 1 := by linarith
    have hnn : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) * (2 : ℝ) ^ (-α) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hsub_nn) (Real.rpow_nonneg (by norm_num) _)
    linarith
  exact hlow_lt.trans (hle_three_halves.trans_lt (alpha_to_delta hn hδ hα_delta))

/-! ### `LowComp`: Homomorphic Equality Test on `low` Values -/

/-- Disjoint interval separation for `|Lx - Ly|` vs `ϕ ∈ (2 * δ, 1 - 2 * δ)` when `Lx, Ly`
approximate `lowReal x, lowReal y` within `δ`. -/
theorem approx_low_disjoint_intervals {n : ℕ} [NeZero n] {x y : Fin n → ℝ} {Lx Ly δ ϕ : ℝ}
    (hLx : |Lx - (lowReal x : ℝ)| < δ) (hLy : |Ly - (lowReal y : ℝ)| < δ)
    (hϕ : ϕ ∈ Set.Ioo (2 * δ) (1 - 2 * δ)) :
    (lowReal x = lowReal y → |Lx - Ly| < 2 * δ) ∧
      (lowReal x ≠ lowReal y → 1 - 2 * δ < |Lx - Ly|) ∧
      |Lx - Ly| ≠ ϕ := by
  have hsame : lowReal x = lowReal y → |Lx - Ly| < 2 * δ := fun heq ↦ by
    have htri : |Lx - Ly| ≤ |Lx - (lowReal x : ℝ)| + |Ly - (lowReal y : ℝ)| := by
      rw [heq, abs_sub_comm Ly _]
      exact abs_sub_le _ _ _
    linarith
  have hdiff : lowReal x ≠ lowReal y → 1 - 2 * δ < |Lx - Ly| := fun hne ↦ by
    have hval_ne : (lowReal x).val ≠ (lowReal y).val := Fin.val_injective.ne hne
    have hge1 : (1 : ℝ) ≤ |(lowReal x : ℝ) - (lowReal y : ℝ)| := by
      rcases lt_or_gt_of_ne hval_ne with hlt | hgt
      · have hcast : ((lowReal x : ℕ) : ℝ) + 1 ≤ ((lowReal y : ℕ) : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt hlt
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        linarith
      · have hcast : ((lowReal y : ℕ) : ℝ) + 1 ≤ ((lowReal x : ℕ) : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt hgt
        rw [abs_of_nonneg (by linarith)]
        linarith
    have htri1 : |(lowReal x : ℝ) - (lowReal y : ℝ)| ≤
        |Lx - (lowReal x : ℝ)| + |Lx - (lowReal y : ℝ)| := by
      have hsub := abs_sub_le (lowReal x : ℝ) Lx (lowReal y : ℝ)
      rwa [abs_sub_comm (lowReal x : ℝ) Lx] at hsub
    have htri2 : |Lx - (lowReal y : ℝ)| ≤ |Lx - Ly| + |Ly - (lowReal y : ℝ)| :=
      abs_sub_le _ _ _
    linarith
  refine ⟨hsame, hdiff, fun heq ↦ ?_⟩
  by_cases hlow : lowReal x = lowReal y
  · linarith [hsame hlow, hϕ.1]
  · linarith [hdiff hlow, hϕ.2]

/-- Equality of underlying `lowReal` values is equivalent to `|Lx - Ly| ≤ ϕ` whenever `Lx, Ly`
are within `δ ∈ (0, 1 / 4)` of `lowReal x, lowReal y` and `ϕ ∈ (2 * δ, 1 - 2 * δ)`. -/
theorem approx_low_iff {n : ℕ} [NeZero n] {x y : Fin n → ℝ} {Lx Ly δ ϕ : ℝ}
    (hLx : |Lx - (lowReal x : ℝ)| < δ) (hLy : |Ly - (lowReal y : ℝ)| < δ)
    (hϕ : ϕ ∈ Set.Ioo (2 * δ) (1 - 2 * δ)) :
    |Lx - Ly| ≤ ϕ ↔ lowReal x = lowReal y := by
  obtain ⟨hsame, hdiff, _⟩ := approx_low_disjoint_intervals hLx hLy hϕ
  refine ⟨fun hle ↦ ?_, fun heq ↦ (hsame heq).le.trans hϕ.1.le⟩
  by_contra hne
  linarith [hdiff hne, hϕ.2]

/-- Exact equality indicator `lowcomp(lx, ly)` returning `1` if `lx = ly` and `0` otherwise. -/
def lowcomp (lx ly : ℕ) : ℝ := if lx = ly then 1 else 0

theorem lowcomp_def :
    lowcomp = fun lx ly ↦ if lx = ly then (1 : ℝ) else 0 := by rfl

@[simp] theorem lowcomp_apply (lx ly : ℕ) :
    lowcomp lx ly = if lx = ly then 1 else 0 := by rfl

theorem lowcomp_self (lx : ℕ) : lowcomp lx lx = 1 := by simp

theorem lowcomp_ne {lx ly : ℕ} (h : lx ≠ ly) : lowcomp lx ly = 0 := by simp [h]

/-- Affine normalization `T_C(x) = 1 / 2 + x / n ^ 2` mapping `[0, n ^ 2)` into
`[1 / 2, 3 / 2)`. -/
def transTC (n : ℕ) (x : ℝ) : ℝ := 1 / 2 + x / ((n : ℝ) ^ 2)

theorem transTC_def :
    transTC = fun (n : ℕ) (x : ℝ) ↦ 1 / 2 + x / ((n : ℝ) ^ 2) := by rfl

theorem transTC_eq (n : ℕ) (x : ℝ) :
    transTC n x = 1 / 2 + x / ((n : ℝ) ^ 2) := by rfl

@[simp] theorem transTC_apply (n : ℕ) (x : ℝ) :
    transTC n x = 2⁻¹ + x / ((n : ℝ) ^ 2) := by rw [transTC_eq, one_div]

/-- `transTC n` maps `[0, n ^ 2)` into `[1 / 2, 3 / 2)` for `n ≠ 0`. -/
theorem transTC_mem_Ico {n : ℕ} [NeZero n] {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < (n : ℝ) ^ 2) :
    transTC n x ∈ Set.Ico (1 / 2 : ℝ) (3 / 2) := by
  have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by
    have : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
    positivity
  rw [transTC_eq]
  refine ⟨by linarith [div_nonneg hx0 hn2.le], ?_⟩
  have hdiv : x / (n : ℝ) ^ 2 < 1 := (div_lt_one hn2).2 hx1
  linarith

/-- `transTC n` is strictly order-preserving for `n ≠ 0`. -/
theorem transTC_lt_iff {n : ℕ} [NeZero n] {x y : ℝ} :
    transTC n x < transTC n y ↔ x < y := by
  have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by
    have : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
    positivity
  rw [transTC_eq, transTC_eq, add_lt_add_iff_left, div_lt_div_iff_of_pos_right hn2]

/-- Approximate `low`-equality indicator `LowComp(Lx, Ly, ϕ; d, d', m, t)` evaluating
`compApprox` on `transTC n (ϕ ^ 2)` and `transTC n ((Lx - Ly) ^ 2)`. -/
def lowCompApprox (n : ℕ) (Lx Ly ϕ : ℝ) (d d' m t : ℕ) : ℝ :=
  compApprox (transTC n (ϕ ^ 2)) (transTC n ((Lx - Ly) ^ 2)) d d' m t

theorem lowCompApprox_def :
    lowCompApprox = fun n Lx Ly ϕ d d' m t ↦
      compApprox (transTC n (ϕ ^ 2)) (transTC n ((Lx - Ly) ^ 2)) d d' m t := by rfl

theorem lowCompApprox_eq (n : ℕ) (Lx Ly ϕ : ℝ) (d d' m t : ℕ) :
    lowCompApprox n Lx Ly ϕ d d' m t =
      compApprox (transTC n (ϕ ^ 2)) (transTC n ((Lx - Ly) ^ 2)) d d' m t := by rfl

@[simp] theorem lowCompApprox_apply (n : ℕ) (Lx Ly ϕ : ℝ) (d d' m t : ℕ) :
    lowCompApprox n Lx Ly ϕ d d' m t =
      Nat.iterate (compStep d m) t
        ((2⁻¹ + ϕ ^ 2 / (n : ℝ) ^ 2) / 2 *
          goldschmidtInv
            ((2⁻¹ + ϕ ^ 2 / (n : ℝ) ^ 2 + (2⁻¹ + (Lx - Ly) ^ 2 / (n : ℝ) ^ 2)) / 2) d') := by
  rw [lowCompApprox_eq, compApprox_apply, transTC_apply, transTC_apply]

private lemma transTC_inputs_spec {n : ℕ} [NeZero n] {x y : Fin n → ℝ} {Lx Ly δ ϕ : ℝ}
    (hδ1 : δ < 1 / 4)
    (hLx : |Lx - (lowReal x : ℝ)| < δ) (hLy : |Ly - (lowReal y : ℝ)| < δ)
    (hϕ : ϕ ∈ Set.Ioo (2 * δ) (1 - 2 * δ)) :
    transTC n (ϕ ^ 2) ∈ Set.Ico (1 / 2 : ℝ) (3 / 2) ∧
      transTC n ((Lx - Ly) ^ 2) ∈ Set.Ico (1 / 2 : ℝ) (3 / 2) ∧
      transTC n (ϕ ^ 2) ≠ transTC n ((Lx - Ly) ^ 2) ∧
      (lowReal x = lowReal y → transTC n ((Lx - Ly) ^ 2) < transTC n (ϕ ^ 2)) ∧
      (lowReal x ≠ lowReal y → transTC n (ϕ ^ 2) < transTC n ((Lx - Ly) ^ 2)) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast NeZero.pos n
  have hϕ_pos : 0 < ϕ := by linarith [hϕ.1, abs_nonneg (Lx - (lowReal x : ℝ)), hLx]
  have hϕ_lt1 : ϕ < 1 := by linarith [hϕ.2, abs_nonneg (Lx - (lowReal x : ℝ)), hLx]
  have hϕ_lt_n2 : ϕ ^ 2 < (n : ℝ) ^ 2 := by
    have h1 : ϕ ^ 2 < 1 := by nlinarith
    have h2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    linarith
  have hTC_phi : transTC n (ϕ ^ 2) ∈ Set.Ico (1 / 2 : ℝ) (3 / 2) :=
    transTC_mem_Ico (sq_nonneg ϕ) hϕ_lt_n2
  have hlow_diff : |(lowReal x : ℝ) - (lowReal y : ℝ)| ≤ (n : ℝ) - 1 := by
    have hx0 : (0 : ℝ) ≤ (lowReal x : ℝ) := Nat.cast_nonneg _
    have hy0 : (0 : ℝ) ≤ (lowReal y : ℝ) := Nat.cast_nonneg _
    have hxn : (lowReal x : ℝ) ≤ (n : ℝ) - 1 := by
      have : ((lowReal x : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) :=
        by exact_mod_cast Nat.le_sub_one_of_lt (lowReal x).isLt
      rwa [Nat.cast_sub (NeZero.pos n), Nat.cast_one] at this
    have hyn : (lowReal y : ℝ) ≤ (n : ℝ) - 1 := by
      have : ((lowReal y : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) :=
        by exact_mod_cast Nat.le_sub_one_of_lt (lowReal y).isLt
      rwa [Nat.cast_sub (NeZero.pos n), Nat.cast_one] at this
    exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  have hLxLy_lt_n : |Lx - Ly| < (n : ℝ) := by
    have htri1 := abs_sub_le Lx (lowReal x : ℝ) Ly
    have htri2 := abs_sub_le (lowReal x : ℝ) (lowReal y : ℝ) Ly
    have hLy' : |(lowReal y : ℝ) - Ly| < δ := by rw [abs_sub_comm]; exact hLy
    linarith
  have hsq_lt : (Lx - Ly) ^ 2 < (n : ℝ) ^ 2 := by
    rw [← sq_abs (Lx - Ly)]
    exact sq_lt_sq' (by linarith [abs_nonneg (Lx - Ly)]) hLxLy_lt_n
  have hTC_L : transTC n ((Lx - Ly) ^ 2) ∈ Set.Ico (1 / 2 : ℝ) (3 / 2) :=
    transTC_mem_Ico (sq_nonneg _) hsq_lt
  obtain ⟨hsame, hdiff, _⟩ := approx_low_disjoint_intervals hLx hLy hϕ
  have hlt_same : lowReal x = lowReal y → transTC n ((Lx - Ly) ^ 2) < transTC n (ϕ ^ 2) := by
    intro hlow
    rw [transTC_lt_iff, ← sq_abs (Lx - Ly)]
    have hlt := (hsame hlow).trans hϕ.1
    exact sq_lt_sq' (by linarith [abs_nonneg (Lx - Ly)]) hlt
  have hgt_diff : lowReal x ≠ lowReal y → transTC n (ϕ ^ 2) < transTC n ((Lx - Ly) ^ 2) := by
    intro hlow
    rw [transTC_lt_iff, ← sq_abs (Lx - Ly)]
    have hlt := hϕ.2.trans (hdiff hlow)
    exact sq_lt_sq' (by linarith) hlt
  have hne : transTC n (ϕ ^ 2) ≠ transTC n ((Lx - Ly) ^ 2) := by
    by_cases hlow : lowReal x = lowReal y
    · exact ne_of_gt (hlt_same hlow)
    · exact ne_of_lt (hgt_diff hlow)
  exact ⟨hTC_phi, hTC_L, hne, hlt_same, hgt_diff⟩

/-- Error propagation for `lowCompApprox`: if `compApprox` approximates `compExact` within `η`
at `(transTC n (ϕ ^ 2), transTC n ((Lx - Ly) ^ 2))`, then `lowCompApprox` approximates
`lowcomp (lowReal x).val (lowReal y).val` within `η`. -/
theorem lowcomp_error {n : ℕ} [NeZero n] {x y : Fin n → ℝ} {Lx Ly δ ϕ η : ℝ}
    (hδ1 : δ < 1 / 4)
    (hLx : |Lx - (lowReal x : ℝ)| < δ) (hLy : |Ly - (lowReal y : ℝ)| < δ)
    (hϕ : ϕ ∈ Set.Ioo (2 * δ) (1 - 2 * δ)) {d d' m t : ℕ}
    (hComp : |compApprox (transTC n (ϕ ^ 2)) (transTC n ((Lx - Ly) ^ 2)) d d' m t -
      compExact (transTC n (ϕ ^ 2)) (transTC n ((Lx - Ly) ^ 2))| < η) :
    |lowCompApprox n Lx Ly ϕ d d' m t - lowcomp (lowReal x).val (lowReal y).val| < η := by
  obtain ⟨_, _, _, hlt_same, hgt_diff⟩ := transTC_inputs_spec hδ1 hLx hLy hϕ
  rw [lowCompApprox_eq]
  by_cases hlow : lowReal x = lowReal y
  · have hval : (lowReal x).val = (lowReal y).val := congrArg Fin.val hlow
    rw [hval, lowcomp_self, ← compExact_of_lt (hlt_same hlow)]
    exact hComp
  · have hval : (lowReal x).val ≠ (lowReal y).val := Fin.val_injective.ne hlow
    rw [lowcomp_ne hval, ← compExact_of_gt (hgt_diff hlow)]
    exact hComp

/-- Specialization of `lowcomp_error` when `Lx` and `Ly` are produced by `lowApprox` under
`low_error`. -/
theorem lowcomp_error_of_lowApprox {n : ℕ} [NeZero n] (hn : 2 ≤ n) {αL : ℝ}
    {x x' y y' : Fin n → ℝ} (hx : IsBinaryVec x) (hy : IsBinaryVec y)
    (hx' : ∀ i, x' i ∈ Set.Icc (0 : ℝ) 1) (hy' : ∀ i, y' i ∈ Set.Icc (0 : ℝ) 1)
    (hnormx : ‖x' - x‖ < 1 / (2 * (n : ℝ))) (hnormy : ‖y' - y‖ < 1 / (2 * (n : ℝ)))
    {dL dL' mL tL : ℕ}
    (hMaxIdx : ∀ z : Fin n → ℝ, z = transTL (transS x) ∨ z = transTL (transS x') ∨
        z = transTL (transS y) ∨ z = transTL (transS y') →
      (∀ i, z i ∈ Set.Ico (1 / 2 : ℝ) (3 / 2)) → DistinctCoords z →
      ‖maxIdxApprox z dL dL' mL tL - stdBasis (maxidx z)‖ < (2 : ℝ) ^ (-αL))
    {δ ϕ η : ℝ} (hδ1 : δ < 1 / 4)
    (hδ_err : (3 / 2 : ℝ) * n * ((n : ℝ) - 1) * (2 : ℝ) ^ (-αL) ≤ δ)
    (hϕ : ϕ ∈ Set.Ioo (2 * δ) (1 - 2 * δ)) {d d' m t : ℕ}
    (hComp : |compApprox (transTC n (ϕ ^ 2))
        (transTC n ((lowApprox x' dL dL' mL tL - lowApprox y' dL dL' mL tL) ^ 2)) d d' m t -
      compExact (transTC n (ϕ ^ 2))
        (transTC n ((lowApprox x' dL dL' mL tL - lowApprox y' dL dL' mL tL) ^ 2))| < η) :
    |lowCompApprox n (lowApprox x' dL dL' mL tL) (lowApprox y' dL dL' mL tL) ϕ d d' m t -
      lowcomp (lowReal x).val (lowReal y).val| < η := by
  have hMaxIdx_x : ∀ z : Fin n → ℝ, z = transTL (transS x) ∨ z = transTL (transS x') →
      (∀ i, z i ∈ Set.Ico (1 / 2 : ℝ) (3 / 2)) → DistinctCoords z →
      ‖maxIdxApprox z dL dL' mL tL - stdBasis (maxidx z)‖ < (2 : ℝ) ^ (-αL) :=
    fun z hz ↦ hMaxIdx z (hz.elim Or.inl (fun h ↦ Or.inr (Or.inl h)))
  have hMaxIdx_y : ∀ z : Fin n → ℝ, z = transTL (transS y) ∨ z = transTL (transS y') →
      (∀ i, z i ∈ Set.Ico (1 / 2 : ℝ) (3 / 2)) → DistinctCoords z →
      ‖maxIdxApprox z dL dL' mL tL - stdBasis (maxidx z)‖ < (2 : ℝ) ^ (-αL) :=
    fun z hz ↦ hMaxIdx z (hz.elim (fun h ↦ Or.inr (Or.inr (Or.inl h)))
      (fun h ↦ Or.inr (Or.inr (Or.inr h))))
  exact lowcomp_error hδ1
    ((low_error hn hx hx' hnormx hMaxIdx_x).trans_le hδ_err)
    ((low_error hn hy hy' hnormy hMaxIdx_y).trans_le hδ_err)
    hϕ hComp

/-! ### Parameter Selection for `LowComp` -/

/-- Geometric-mean optimality: for `0 < a < b < c`, `min (b / a) (c / b) ≤ √(c / a)`. -/
theorem geometric_mean_opt {a b c : ℝ} (ha : 0 < a) (hab : a < b) (hbc : b < c) :
    min (b / a) (c / b) ≤ Real.sqrt (c / a) := by
  have hb : 0 < b := ha.trans hab
  have hc : 0 < c := hb.trans hbc
  have hm_nn : 0 ≤ min (b / a) (c / b) := le_min (div_pos hb ha).le (div_pos hc hb).le
  refine Real.le_sqrt_of_sq_le ?_
  calc
    (min (b / a) (c / b)) ^ 2 = min (b / a) (c / b) * min (b / a) (c / b) := sq _
    _ ≤ (b / a) * (c / b) := mul_le_mul (min_le_left _ _) (min_le_right _ _) hm_nn
      (div_pos hb ha).le
    _ = c / a := by field_simp [ha.ne', hb.ne']

/-- The geometric mean `b = √(a * c)` lies strictly in `(a, c)` and attains equality
`min (b / a) (c / b) = √(c / a)`. -/
theorem geometric_mean_opt_eq {a c : ℝ} (ha : 0 < a) (hac : a < c) :
    a < Real.sqrt (a * c) ∧ Real.sqrt (a * c) < c ∧
      min (Real.sqrt (a * c) / a) (c / Real.sqrt (a * c)) = Real.sqrt (c / a) := by
  have hc : 0 < c := ha.trans hac
  have h1 : a < Real.sqrt (a * c) := by
    calc a = Real.sqrt (a ^ 2) := (Real.sqrt_sq ha.le).symm
    _ < Real.sqrt (a * c) := Real.sqrt_lt_sqrt (sq_nonneg a) (by nlinarith)
  have h2 : Real.sqrt (a * c) < c := by
    calc Real.sqrt (a * c) < Real.sqrt (c ^ 2) :=
        Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
    _ = c := Real.sqrt_sq hc.le
  have hleft : Real.sqrt (a * c) / a = Real.sqrt (c / a) := by
    rw [← Real.sqrt_sq ha.le, ← Real.sqrt_div (by positivity), Real.sqrt_sq ha.le]
    congr 1; field_simp [ha.ne']
  have hright : c / Real.sqrt (a * c) = Real.sqrt (c / a) := by
    rw [← Real.sqrt_sq hc.le, ← Real.sqrt_div (by positivity), Real.sqrt_sq hc.le]
    congr 1; field_simp [ha.ne', hc.ne']
  exact ⟨h1, h2, by rw [hleft, hright, min_self]⟩

/-- Optimal comparison threshold `ϕ` maximizing the worst-case `T_C` separation ratio over
`(2 * δ, 1 - 2 * δ)`. -/
def optimalPhi (n : ℕ) (δ : ℝ) : ℝ :=
  (n : ℝ) * Real.sqrt
    (Real.sqrt ((1 / 2 + (2 * δ / (n : ℝ)) ^ 2) * (1 / 2 + ((1 - 2 * δ) / (n : ℝ)) ^ 2)) - 1 / 2)

theorem optimalPhi_def :
    optimalPhi = fun (n : ℕ) (δ : ℝ) ↦
      (n : ℝ) * Real.sqrt
        (Real.sqrt ((1 / 2 + (2 * δ / (n : ℝ)) ^ 2) * (1 / 2 + ((1 - 2 * δ) / (n : ℝ)) ^ 2)) -
          1 / 2) := by rfl

theorem optimalPhi_eq (n : ℕ) (δ : ℝ) :
    optimalPhi n δ =
      (n : ℝ) * Real.sqrt
        (Real.sqrt ((1 / 2 + (2 * δ / (n : ℝ)) ^ 2) * (1 / 2 + ((1 - 2 * δ) / (n : ℝ)) ^ 2)) -
          1 / 2) := by rfl

@[simp] theorem optimalPhi_apply (n : ℕ) (δ : ℝ) :
    optimalPhi n δ =
      (n : ℝ) * Real.sqrt
        (Real.sqrt ((2⁻¹ + (2 * δ / (n : ℝ)) ^ 2) * (2⁻¹ + ((1 - 2 * δ) / (n : ℝ)) ^ 2)) -
          2⁻¹) := by rw [optimalPhi_eq]; simp only [one_div]

/-- Optimal threshold and ratio lower bound for `LowComp`: for `n ≠ 0` and `0 < δ < 1 / 4`,
`optimalPhi n δ ∈ (2 * δ, 1 - 2 * δ)`, `transTC n ((optimalPhi n δ) ^ 2)` equals the
geometric mean of `transTC n ((2 * δ) ^ 2)` and `transTC n ((1 - 2 * δ) ^ 2)`, and the induced
separation ratio `c = √((n ^ 2 + 2 * (1 - 2 * δ) ^ 2) / (n ^ 2 + 2 * (2 * δ) ^ 2))` lies in
`(1, 3)` and strictly below `max / min` for any `Lx, Ly` within `δ` of `lowReal x, lowReal y`. -/
theorem lowcomp_c_bound {n : ℕ} [NeZero n] {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) :
    optimalPhi n δ ∈ Set.Ioo (2 * δ) (1 - 2 * δ) ∧
      transTC n ((optimalPhi n δ) ^ 2) =
        Real.sqrt
          ((1 / 2 + (2 * δ / (n : ℝ)) ^ 2) * (1 / 2 + ((1 - 2 * δ) / (n : ℝ)) ^ 2)) ∧
      Real.sqrt (((n : ℝ) ^ 2 + 2 * (1 - 2 * δ) ^ 2) / ((n : ℝ) ^ 2 + 2 * (2 * δ) ^ 2)) ∈
        Set.Ioo (1 : ℝ) 3 ∧
      ∀ {x y : Fin n → ℝ} {Lx Ly : ℝ},
        |Lx - (lowReal x : ℝ)| < δ → |Ly - (lowReal y : ℝ)| < δ →
        Real.sqrt (((n : ℝ) ^ 2 + 2 * (1 - 2 * δ) ^ 2) / ((n : ℝ) ^ 2 + 2 * (2 * δ) ^ 2)) <
          max (transTC n ((optimalPhi n δ) ^ 2)) (transTC n ((Lx - Ly) ^ 2)) /
            min (transTC n ((optimalPhi n δ) ^ 2)) (transTC n ((Lx - Ly) ^ 2)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast NeZero.pos n
  set a : ℝ := 1 / 2 + (2 * δ / (n : ℝ)) ^ 2
  set b : ℝ := 1 / 2 + ((1 - 2 * δ) / (n : ℝ)) ^ 2
  have ha_eq : a = transTC n ((2 * δ) ^ 2) := by
    rw [transTC_eq]; dsimp [a]; rw [div_pow]
  have hb_eq : b = transTC n ((1 - 2 * δ) ^ 2) := by
    rw [transTC_eq]; dsimp [b]; rw [div_pow]
  have ha_gt_half : 1 / 2 < a := by
    dsimp [a]
    have : 0 < (2 * δ / (n : ℝ)) ^ 2 := sq_pos_of_pos (div_pos (by linarith) hn_pos)
    linarith
  have ha_pos : 0 < a := by linarith
  have hab : a < b := by
    rw [ha_eq, hb_eq, transTC_lt_iff]
    exact sq_lt_sq' (by linarith) (by linarith)
  obtain ⟨hga, hgb, _⟩ := geometric_mean_opt_eq ha_pos hab
  have hsqrt_gt_half : 1 / 2 < Real.sqrt (a * b) := ha_gt_half.trans hga
  have hphi_nn : 0 ≤ optimalPhi n δ := by
    rw [optimalPhi_eq]
    exact mul_nonneg hn_pos.le (Real.sqrt_nonneg _)
  have hphi_sq : (optimalPhi n δ) ^ 2 = (n : ℝ) ^ 2 * (Real.sqrt (a * b) - 1 / 2) := by
    rw [optimalPhi_eq, mul_pow, Real.sq_sqrt (sub_nonneg.2 hsqrt_gt_half.le)]
  have hTC_phi : transTC n ((optimalPhi n δ) ^ 2) = Real.sqrt (a * b) := by
    rw [transTC_eq, hphi_sq]
    field_simp [hn_pos.ne']; ring
  have hphi_mem : optimalPhi n δ ∈ Set.Ioo (2 * δ) (1 - 2 * δ) := by
    have hlo_sq : (2 * δ) ^ 2 < (optimalPhi n δ) ^ 2 := by
      rw [← transTC_lt_iff (n := n), ← ha_eq, hTC_phi]
      exact hga
    have hhi_sq : (optimalPhi n δ) ^ 2 < (1 - 2 * δ) ^ 2 := by
      rw [← transTC_lt_iff (n := n), ← hb_eq, hTC_phi]
      exact hgb
    exact ⟨(le_abs_self _).trans_lt ((sq_lt_sq.1 hlo_sq).trans_eq (abs_of_nonneg hphi_nn)),
      (le_abs_self _).trans_lt ((sq_lt_sq.1 hhi_sq).trans_eq (abs_of_nonneg (by linarith)))⟩
  set c : ℝ :=
    Real.sqrt (((n : ℝ) ^ 2 + 2 * (1 - 2 * δ) ^ 2) / ((n : ℝ) ^ 2 + 2 * (2 * δ) ^ 2))
  have hc_eq_ba : c = Real.sqrt (b / a) := by
    dsimp [c, a, b]
    congr 1
    field_simp [hn_pos.ne']
  have hc_mem : c ∈ Set.Ioo (1 : ℝ) 3 := by
    have hba_gt1 : 1 < b / a := (one_lt_div ha_pos).2 hab
    have hba_lt9 : b / a < 9 := by
      rw [div_lt_iff₀ ha_pos]
      dsimp [a, b]
      have h1 : ((1 - 2 * δ) / (n : ℝ)) ^ 2 < 1 := by
        rw [sq_lt_one_iff₀ (div_nonneg (by linarith) hn_pos.le)]
        exact (div_le_self (by linarith) hn1).trans_lt (by linarith)
      have h2 : 0 ≤ (2 * δ / (n : ℝ)) ^ 2 := sq_nonneg _
      linarith
    refine ⟨?_, ?_⟩
    · rw [hc_eq_ba, ← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) hba_gt1
    · rw [hc_eq_ba, show (3 : ℝ) = Real.sqrt (3 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (div_pos (ha_pos.trans hab) ha_pos).le (by norm_num; exact hba_lt9)
  refine ⟨hphi_mem, hTC_phi, hc_mem, ?_⟩
  intro x y Lx Ly hLx hLy
  obtain ⟨hsame, hdiff, _⟩ := approx_low_disjoint_intervals hLx hLy hphi_mem
  have hTC_phi_pos : 0 < transTC n ((optimalPhi n δ) ^ 2) := by
    rw [hTC_phi]; linarith
  by_cases hlow : lowReal x = lowReal y
  · have hLxLy_lt : |Lx - Ly| < 2 * δ := hsame hlow
    have hq_lt_a : transTC n ((Lx - Ly) ^ 2) < a := by
      rw [ha_eq, transTC_lt_iff, ← sq_abs (Lx - Ly)]
      exact sq_lt_sq' (by linarith [abs_nonneg (Lx - Ly)]) hLxLy_lt
    have hq_pos : 0 < transTC n ((Lx - Ly) ^ 2) := by
      rw [transTC_eq]
      have : 0 ≤ (Lx - Ly) ^ 2 / (n : ℝ) ^ 2 := div_nonneg (sq_nonneg _) (sq_nonneg _)
      linarith
    have hqp : transTC n ((Lx - Ly) ^ 2) < transTC n ((optimalPhi n δ) ^ 2) := by
      rw [hTC_phi]; exact hq_lt_a.trans hga
    rw [max_eq_left hqp.le, min_eq_right hqp.le, hTC_phi]
    have hleft : Real.sqrt (a * b) / a = c := by
      rw [hc_eq_ba, ← Real.sqrt_sq ha_pos.le, ← Real.sqrt_div (by positivity),
        Real.sqrt_sq ha_pos.le]
      congr 1; field_simp [ha_pos.ne']
    rw [← hleft]
    exact div_lt_div_of_pos_left (by positivity) hq_pos hq_lt_a
  · have hLxLy_gt : 1 - 2 * δ < |Lx - Ly| := hdiff hlow
    have hb_lt_q : b < transTC n ((Lx - Ly) ^ 2) := by
      rw [hb_eq, transTC_lt_iff, ← sq_abs (Lx - Ly)]
      exact sq_lt_sq' (by linarith) hLxLy_gt
    have hpq : transTC n ((optimalPhi n δ) ^ 2) < transTC n ((Lx - Ly) ^ 2) := by
      rw [hTC_phi]; exact hgb.trans hb_lt_q
    rw [max_eq_right hpq.le, min_eq_left hpq.le, hTC_phi]
    have hright : b / Real.sqrt (a * b) = c := by
      rw [hc_eq_ba, ← Real.sqrt_sq (ha_pos.trans hab).le, ← Real.sqrt_div (by positivity),
        Real.sqrt_sq (ha_pos.trans hab).le]
      congr 1; field_simp [ha_pos.ne', (ha_pos.trans hab).ne']
    rw [← hright]
    exact div_lt_div_of_pos_right hb_lt_q (by positivity)

/-- Translates the target `LowComp` accuracy `η` into the exponent `α > -log₂ η`. -/
theorem alpha_to_eta {η α : ℝ} (hη : 0 < η) (hα_eta : α > -Real.logb 2 η) :
    (2 : ℝ) ^ (-α) < η := by
  calc
    (2 : ℝ) ^ (-α) < (2 : ℝ) ^ (Real.logb 2 η) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    _ = η := Real.rpow_logb (by norm_num) (by norm_num) hη

/-- Repaired parameter selection theorem for `LowComp` using `compApprox_error_bound`: for
`n ≠ 0`, `0 < δ < 1 / 4`, `0 < η`, `0 < α`, `α > -log₂ η`, approximate `low` values `Lx, Ly`
within `δ` of `lowReal x, lowReal y`, and `m ≥ 2`, choosing `t, d', d` per the repaired bounds
and `ϕ = optimalPhi n δ` guarantees `|lowCompApprox n Lx Ly ϕ d d' m t - lowcomp ...| < η` and
`lowCompApprox n Lx Ly ϕ d d' m t ∈ (0, 1)`. -/
theorem lowcomp_parms {n : ℕ} [NeZero n] {x y : Fin n → ℝ} {Lx Ly δ η α : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) (hη : 0 < η) (hα : 0 < α)
    (hα_eta : α > -Real.logb 2 η)
    (hLx : |Lx - (lowReal x : ℝ)| < δ) (hLy : |Ly - (lowReal y : ℝ)| < δ)
    {d d' m t : ℕ} (hm : 2 ≤ m)
    (ht : let c : ℝ :=
        Real.sqrt (((n : ℝ) ^ 2 + 2 * (1 - 2 * δ) ^ 2) / ((n : ℝ) ^ 2 + 2 * (2 * δ) ^ 2))
      (t : ℝ) ≥ (Real.logb 2 (α + 2) - Real.logb 2 (Real.logb 2 c)) / Real.logb 2 m)
    (hd' : let c : ℝ :=
        Real.sqrt (((n : ℝ) ^ 2 + 2 * (1 - 2 * δ) ^ 2) / ((n : ℝ) ^ 2 + 2 * (2 * δ) ^ 2))
      (d' : ℝ) ≥ Real.logb 2 (α + 6 + max 0 (-Real.logb 2 (Real.logb 2 c))) - 1)
    (hd : let c : ℝ :=
        Real.sqrt (((n : ℝ) ^ 2 + 2 * (1 - 2 * δ) ^ 2) / ((n : ℝ) ^ 2 + 2 * (2 * δ) ^ 2))
      (d : ℝ) ≥ Real.logb 2 (2 * α + 10 + max 0 (-Real.logb 2 (Real.logb 2 c))) + m - 2) :
    |lowCompApprox n Lx Ly (optimalPhi n δ) d d' m t -
        lowcomp (lowReal x).val (lowReal y).val| < η ∧
      lowCompApprox n Lx Ly (optimalPhi n δ) d d' m t ∈ Set.Ioo (0 : ℝ) 1 := by
  obtain ⟨hphi_mem, _, hc_mem, hc_lt⟩ := lowcomp_c_bound (n := n) hδ0 hδ1
  obtain ⟨hTC_phi, hTC_L, hne, _⟩ := transTC_inputs_spec hδ1 hLx hLy hphi_mem
  have hcomp_err := compApprox_error_bound hTC_phi hTC_L hne hc_mem (hc_lt hLx hLy).le
    hα hm ht hd' hd
  refine ⟨lowcomp_error hδ1 hLx hLy hphi_mem
    (hcomp_err.trans (alpha_to_eta hη hα_eta)), ?_⟩
  rw [lowCompApprox_eq]
  exact compApprox_mem_Ioo hTC_phi hTC_L d d' (by omega) t

private lemma maxIdxApprox_bound_of_fin2 (u : Fin 2 → ℝ) (d d' m t : ℕ) (α : ℝ)
    (h0 : u 0 ∈ Set.Ico (1 / 2 : ℝ) (3 / 2)) (h1 : u 1 ∈ Set.Ico (1 / 2 : ℝ) (3 / 2))
    (hratio : (u 0 < u 1 ∧ (9 / 8 : ℝ) * u 0 ≤ u 1) ∨
      (u 1 < u 0 ∧ (9 / 8 : ℝ) * u 1 ≤ u 0))
    (hα : 0 < α) (hm : 2 ≤ m)
    (ht : (t : ℝ) ≥ (Real.logb 2 (α + Real.logb 2 ((2 : ℕ) : ℝ) + 2) -
      Real.logb 2 (Real.logb 2 (9 / 8))) / Real.logb 2 m)
    (hd_min : min (d : ℝ) (d' : ℝ) ≥
      Real.logb 2 (2 * α + 10 + 3 * Real.logb 2 ((2 : ℕ) : ℝ) +
        max 0 (-Real.logb 2 (Real.logb 2 (9 / 8)))) +
        ((m : ℝ) - 1) * Real.logb 2 ((2 : ℕ) : ℝ) - 1) :
    ‖maxIdxApprox u d d' m t - stdBasis (maxidx u)‖ < (2 : ℝ) ^ (-α) := by
  have hu_mem : ∀ i : Fin 2, u i ∈ Set.Ico (1 / 2 : ℝ) (3 / 2) := fun i ↦ by
    fin_cases i
    · exact h0
    · exact h1
  have hc : (9 / 8 : ℝ) ∈ Set.Ioo (1 : ℝ) 3 := ⟨by norm_num, by norm_num⟩
  rcases hratio with ⟨hlt, hle⟩ | ⟨hgt, hle⟩
  · have hdist : DistinctCoords u := by
      rw [distinctCoords_iff]
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        first | rfl | exact absurd hij hlt.ne | exact absurd hij.symm hlt.ne
    have hmax : maxidx u = 1 := eq_maxidx_of_forall_lt fun k hk ↦ by
      fin_cases k
      · exact hlt
      · exact absurd rfl hk
    have hcr : ∀ j ≠ maxidx u, (9 / 8 : ℝ) * u j ≤ u (maxidx u) := fun j hj ↦ by
      rw [hmax] at hj ⊢
      fin_cases j
      · exact hle
      · exact absurd rfl hj
    exact maxIdxApprox_error_bound (n := 2) (by decide) hu_mem hdist rfl hc hcr hα hm ht hd_min
  · have hdist : DistinctCoords u := by
      rw [distinctCoords_iff]
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        first | rfl | exact absurd hij hgt.ne' | exact absurd hij.symm hgt.ne'
    have hmax : maxidx u = 0 := eq_maxidx_of_forall_lt fun k hk ↦ by
      fin_cases k
      · exact absurd rfl hk
      · exact hgt
    have hcr : ∀ j ≠ maxidx u, (9 / 8 : ℝ) * u j ≤ u (maxidx u) := fun j hj ↦ by
      rw [hmax] at hj ⊢
      fin_cases j
      · exact absurd rfl hj
      · exact hle
    exact maxIdxApprox_error_bound (n := 2) (by decide) hu_mem hdist rfl hc hcr hα hm ht hd_min

/-- Joint non-vacuity witness for `low_error_exact`, `low_error_approx`, `low_error`,
`lowcomp_error`, and `lowcomp_error_of_lowApprox`: for `n = 2`, binary vectors `x = ![1, 0]` and
`y = ![0, 1]`, perturbed vectors `x' = ![7 / 8, 1 / 8]` and `y' = ![1 / 8, 7 / 8]`, and parameters
`δ = 1 / 8`, `αL = 5`, `ϕ = 1 / 2`, `η = 1 / 8`, there exist `(dL, dL', mL, tL, d, d', m, t)`
with `2 ≤ mL` and `2 ≤ m` simultaneously satisfying all hypotheses and error conclusions of all
five theorems. -/
theorem low_and_lowcomp_error_nonvacuous :
    let n : ℕ := 2
    let x : Fin 2 → ℝ := ![1, 0]
    let x' : Fin 2 → ℝ := ![7 / 8, 1 / 8]
    let y : Fin 2 → ℝ := ![0, 1]
    let y' : Fin 2 → ℝ := ![1 / 8, 7 / 8]
    let δ : ℝ := 1 / 8
    let αL : ℝ := 5
    let ϕ : ℝ := 1 / 2
    let η : ℝ := 1 / 8
    ∃ dL dL' mL tL d d' m t : ℕ, 2 ≤ mL ∧ 2 ≤ m ∧
      IsBinaryVec x ∧ IsBinaryVec y ∧
      (∀ i, x' i ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ i, y' i ∈ Set.Icc (0 : ℝ) 1) ∧
      ‖x' - x‖ < 1 / (2 * (n : ℝ)) ∧ ‖y' - y‖ < 1 / (2 * (n : ℝ)) ∧
      (∀ z : Fin 2 → ℝ, z = transTL (transS x) ∨ z = transTL (transS x') ∨
          z = transTL (transS y) ∨ z = transTL (transS y') →
        (∀ i, z i ∈ Set.Ico (1 / 2 : ℝ) (3 / 2)) → DistinctCoords z →
        ‖maxIdxApprox z dL dL' mL tL - stdBasis (maxidx z)‖ < (2 : ℝ) ^ (-αL)) ∧
      δ < 1 / 4 ∧ (3 / 2 : ℝ) * n * ((n : ℝ) - 1) * (2 : ℝ) ^ (-αL) ≤ δ ∧
      ϕ ∈ Set.Ioo (2 * δ) (1 - 2 * δ) ∧
      |lowApprox x' dL dL' mL tL - (lowReal x : ℝ)| < δ ∧
      |lowApprox y' dL dL' mL tL - (lowReal y : ℝ)| < δ ∧
      |compApprox (transTC n (ϕ ^ 2))
          (transTC n ((lowApprox x' dL dL' mL tL - lowApprox y' dL dL' mL tL) ^ 2)) d d' m t -
        compExact (transTC n (ϕ ^ 2))
          (transTC n ((lowApprox x' dL dL' mL tL - lowApprox y' dL dL' mL tL) ^ 2))| < η ∧
      |lowApprox x dL dL' mL tL - (lowReal x : ℝ)| <
        ((n : ℝ) * ((n : ℝ) - 1) / 2) * (2 : ℝ) ^ (-αL) ∧
      |lowApprox y dL dL' mL tL - (lowReal y : ℝ)| <
        ((n : ℝ) * ((n : ℝ) - 1) / 2) * (2 : ℝ) ^ (-αL) ∧
      |lowApprox x' dL dL' mL tL - lowApprox x dL dL' mL tL| <
        (n : ℝ) * ((n : ℝ) - 1) * (2 : ℝ) ^ (-αL) ∧
      |lowApprox y' dL dL' mL tL - lowApprox y dL dL' mL tL| <
        (n : ℝ) * ((n : ℝ) - 1) * (2 : ℝ) ^ (-αL) ∧
      |lowApprox x' dL dL' mL tL - (lowReal x : ℝ)| <
        (3 / 2 : ℝ) * n * ((n : ℝ) - 1) * (2 : ℝ) ^ (-αL) ∧
      |lowApprox y' dL dL' mL tL - (lowReal y : ℝ)| <
        (3 / 2 : ℝ) * n * ((n : ℝ) - 1) * (2 : ℝ) ^ (-αL) ∧
      |lowCompApprox n (lowApprox x' dL dL' mL tL) (lowApprox y' dL dL' mL tL) ϕ d d' m t -
        lowcomp (lowReal x).val (lowReal y).val| < η := by
  dsimp only
  let x : Fin 2 → ℝ := ![1, 0]
  let x' : Fin 2 → ℝ := ![7 / 8, 1 / 8]
  let y : Fin 2 → ℝ := ![0, 1]
  let y' : Fin 2 → ℝ := ![1 / 8, 7 / 8]
  let δ : ℝ := 1 / 8
  let αL : ℝ := 5
  let ϕ : ℝ := 1 / 2
  let η : ℝ := 1 / 8
  let c : ℝ := 9 / 8
  obtain ⟨tL, htL⟩ := exists_nat_gt
    ((Real.logb 2 (αL + Real.logb 2 ((2 : ℕ) : ℝ) + 2) -
      Real.logb 2 (Real.logb 2 c)) / Real.logb 2 ((2 : ℕ) : ℝ))
  obtain ⟨dL, hdL⟩ := exists_nat_gt
    (Real.logb 2 (2 * αL + 10 + 3 * Real.logb 2 ((2 : ℕ) : ℝ) +
      max 0 (-Real.logb 2 (Real.logb 2 c))) +
      (((2 : ℕ) : ℝ) - 1) * Real.logb 2 ((2 : ℕ) : ℝ) - 1)
  let αC : ℝ := 4
  obtain ⟨tC, htC⟩ := exists_nat_gt
    ((Real.logb 2 (αC + 2) - Real.logb 2 (Real.logb 2 c)) / Real.logb 2 ((2 : ℕ) : ℝ))
  obtain ⟨dC', hdC'⟩ := exists_nat_gt
    (Real.logb 2 (αC + 6 + max 0 (-Real.logb 2 (Real.logb 2 c))) - 1)
  obtain ⟨dC, hdC⟩ := exists_nat_gt
    (Real.logb 2 (2 * αC + 10 + max 0 (-Real.logb 2 (Real.logb 2 c))) + ((2 : ℕ) : ℝ) - 2)
  have hm2 : (2 : ℕ) ≤ 2 := by decide
  have hαL : (0 : ℝ) < αL := by dsimp [αL]; norm_num
  have hαC : (0 : ℝ) < αC := by dsimp [αC]; norm_num
  have hδ1 : δ < 1 / 4 := by dsimp [δ]; norm_num
  have hx_bin : IsBinaryVec x := by
    rw [isBinaryVec_iff]
    intro i
    fin_cases i <;> simp [x]
  have hy_bin : IsBinaryVec y := by
    rw [isBinaryVec_iff]
    intro i
    fin_cases i <;> simp [y]
  have hx'_mem : ∀ i : Fin 2, x' i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
    fin_cases i <;> dsimp [x'] <;> constructor <;> norm_num
  have hy'_mem : ∀ i : Fin 2, y' i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
    fin_cases i <;> dsimp [y'] <;> constructor <;> norm_num
  have hnormx : ‖x' - x‖ < 1 / (2 * ((2 : ℕ) : ℝ)) := by
    rw [pi_norm_lt_iff (by norm_num)]
    intro i
    rw [Pi.sub_apply, Real.norm_eq_abs]
    fin_cases i <;> dsimp [x, x'] <;> norm_num
  have hnormy : ‖y' - y‖ < 1 / (2 * ((2 : ℕ) : ℝ)) := by
    rw [pi_norm_lt_iff (by norm_num)]
    intro i
    rw [Pi.sub_apply, Real.norm_eq_abs]
    fin_cases i <;> dsimp [y, y'] <;> norm_num
  have hzx0 : transTL (transS x) 0 = 1 := by
    dsimp [x]; rw [transTL_apply, transS_apply]; norm_num
  have hzx1 : transTL (transS x) 1 = 3 / 4 := by
    dsimp [x]; rw [transTL_apply, transS_apply]; norm_num
  have hzx'0 : transTL (transS x') 0 = 15 / 16 := by
    dsimp [x']; rw [transTL_apply, transS_apply]; norm_num
  have hzx'1 : transTL (transS x') 1 = 13 / 16 := by
    dsimp [x']; rw [transTL_apply, transS_apply]; norm_num
  have hzy0 : transTL (transS y) 0 = 1 / 2 := by
    dsimp [y]; rw [transTL_apply, transS_apply]; norm_num
  have hzy1 : transTL (transS y) 1 = 5 / 4 := by
    dsimp [y]; rw [transTL_apply, transS_apply]; norm_num
  have hzy'0 : transTL (transS y') 0 = 9 / 16 := by
    dsimp [y']; rw [transTL_apply, transS_apply]; norm_num
  have hzy'1 : transTL (transS y') 1 = 19 / 16 := by
    dsimp [y']; rw [transTL_apply, transS_apply]; norm_num
  have hx_max := maxIdxApprox_bound_of_fin2 (transTL (transS x)) dL dL 2 tL αL
    (by rw [hzx0]; constructor <;> norm_num)
    (by rw [hzx1]; constructor <;> norm_num)
    (Or.inr ⟨by rw [hzx0, hzx1]; norm_num, by rw [hzx0, hzx1]; norm_num⟩)
    hαL hm2 htL.le (by rw [min_self]; exact hdL.le)
  have hx'_max := maxIdxApprox_bound_of_fin2 (transTL (transS x')) dL dL 2 tL αL
    (by rw [hzx'0]; constructor <;> norm_num)
    (by rw [hzx'1]; constructor <;> norm_num)
    (Or.inr ⟨by rw [hzx'0, hzx'1]; norm_num, by rw [hzx'0, hzx'1]; norm_num⟩)
    hαL hm2 htL.le (by rw [min_self]; exact hdL.le)
  have hy_max := maxIdxApprox_bound_of_fin2 (transTL (transS y)) dL dL 2 tL αL
    (by rw [hzy0]; constructor <;> norm_num)
    (by rw [hzy1]; constructor <;> norm_num)
    (Or.inl ⟨by rw [hzy0, hzy1]; norm_num, by rw [hzy0, hzy1]; norm_num⟩)
    hαL hm2 htL.le (by rw [min_self]; exact hdL.le)
  have hy'_max := maxIdxApprox_bound_of_fin2 (transTL (transS y')) dL dL 2 tL αL
    (by rw [hzy'0]; constructor <;> norm_num)
    (by rw [hzy'1]; constructor <;> norm_num)
    (Or.inl ⟨by rw [hzy'0, hzy'1]; norm_num, by rw [hzy'0, hzy'1]; norm_num⟩)
    hαL hm2 htL.le (by rw [min_self]; exact hdL.le)
  have hMaxIdx_all : ∀ z : Fin 2 → ℝ, z = transTL (transS x) ∨ z = transTL (transS x') ∨
      z = transTL (transS y) ∨ z = transTL (transS y') →
      (∀ i, z i ∈ Set.Ico (1 / 2 : ℝ) (3 / 2)) → DistinctCoords z →
      ‖maxIdxApprox z dL dL 2 tL - stdBasis (maxidx z)‖ < (2 : ℝ) ^ (-αL) := by
    intro z hz _ _
    rcases hz with rfl | rfl | rfl | rfl
    · exact hx_max
    · exact hx'_max
    · exact hy_max
    · exact hy'_max
  have hx_mem : ∀ i : Fin 2, x i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
    fin_cases i <;> dsimp [x] <;> constructor <;> norm_num
  have hy_mem : ∀ i : Fin 2, y i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
    fin_cases i <;> dsimp [y] <;> constructor <;> norm_num
  have hMaxIdx_x : ∀ z : Fin 2 → ℝ, z = transTL (transS x) ∨ z = transTL (transS x') →
      (∀ i, z i ∈ Set.Ico (1 / 2 : ℝ) (3 / 2)) → DistinctCoords z →
      ‖maxIdxApprox z dL dL 2 tL - stdBasis (maxidx z)‖ < (2 : ℝ) ^ (-αL) :=
    fun z hz ↦ hMaxIdx_all z (hz.elim Or.inl (fun h ↦ Or.inr (Or.inl h)))
  have hMaxIdx_y : ∀ z : Fin 2 → ℝ, z = transTL (transS y) ∨ z = transTL (transS y') →
      (∀ i, z i ∈ Set.Ico (1 / 2 : ℝ) (3 / 2)) → DistinctCoords z →
      ‖maxIdxApprox z dL dL 2 tL - stdBasis (maxidx z)‖ < (2 : ℝ) ^ (-αL) :=
    fun z hz ↦ hMaxIdx_all z (hz.elim (fun h ↦ Or.inr (Or.inr (Or.inl h)))
      (fun h ↦ Or.inr (Or.inr (Or.inr h))))
  have h_exact_x := low_error_exact (n := 2) hm2 hx_bin
    (hMaxIdx_all (transTL (transS x)) (Or.inl rfl)
      (transTL_transS_mem_Ico hx_mem)
      (transTL_distinctCoords (low_maxidx_exact hx_bin).1))
  have h_exact_y := low_error_exact (n := 2) hm2 hy_bin
    (hMaxIdx_all (transTL (transS y)) (Or.inr (Or.inr (Or.inl rfl)))
      (transTL_transS_mem_Ico hy_mem)
      (transTL_distinctCoords (low_maxidx_exact hy_bin).1))
  have h_approx_x := low_error_approx (n := 2) hm2 hx_bin hx'_mem hnormx hMaxIdx_x
  have h_approx_y := low_error_approx (n := 2) hm2 hy_bin hy'_mem hnormy hMaxIdx_y
  have h_err_x := low_error (n := 2) hm2 hx_bin hx'_mem hnormx hMaxIdx_x
  have h_err_y := low_error (n := 2) hm2 hy_bin hy'_mem hnormy hMaxIdx_y
  have hδ_err : (3 / 2 : ℝ) * ((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) - 1) * (2 : ℝ) ^ (-αL) ≤ δ := by
    dsimp [αL, δ]; norm_num
  let Lx : ℝ := lowApprox x' dL dL 2 tL
  let Ly : ℝ := lowApprox y' dL dL 2 tL
  have hLx : |Lx - (lowReal x : ℝ)| < δ := h_err_x.trans_le hδ_err
  have hLy : |Ly - (lowReal y : ℝ)| < δ := h_err_y.trans_le hδ_err
  have hϕ_mem : ϕ ∈ Set.Ioo (2 * δ) (1 - 2 * δ) := by
    dsimp [ϕ, δ]; constructor <;> norm_num
  have hlow_x : lowReal x = 0 := lowReal_eq_of_eq_one (by simp [x]) fun j hj ↦ by
    fin_cases j
    · exact absurd hj (lt_irrefl 0)
    · simp [x]
  have hlow_y : lowReal y = 1 := lowReal_eq_of_eq_one (by simp [y]) fun j hj ↦ by
    fin_cases j
    · exact absurd hj (by decide)
    · exact absurd hj (lt_irrefl 1)
  have hlow_ne : lowReal x ≠ lowReal y := by rw [hlow_x, hlow_y]; decide
  obtain ⟨hTC_phi, hTC_L, hne, _, hgt_diff⟩ := transTC_inputs_spec hδ1 hLx hLy hϕ_mem
  have hlt_TC : transTC 2 (ϕ ^ 2) < transTC 2 ((Lx - Ly) ^ 2) := hgt_diff hlow_ne
  have hdiff := (approx_low_disjoint_intervals hLx hLy hϕ_mem).2.1 hlow_ne
  have h34 : (3 / 4 : ℝ) < |Lx - Ly| := by dsimp [δ] at hdiff; linarith
  have hsq_gt : (9 / 16 : ℝ) < (Lx - Ly) ^ 2 := by
    rw [← sq_abs (Lx - Ly)]
    nlinarith [abs_nonneg (Lx - Ly)]
  have hTC_phi_eq : transTC 2 (ϕ ^ 2) = 9 / 16 := by
    rw [transTC_eq]; dsimp [ϕ]; norm_num
  have hTC_L_gt : (41 / 64 : ℝ) < transTC 2 ((Lx - Ly) ^ 2) := by
    rw [transTC_eq, Nat.cast_ofNat, show (2 : ℝ) ^ 2 = 4 by norm_num]
    linarith
  have hc_mem : c ∈ Set.Ioo (1 : ℝ) 3 := by dsimp [c]; constructor <;> norm_num
  have hc_ratio : c ≤ max (transTC 2 (ϕ ^ 2)) (transTC 2 ((Lx - Ly) ^ 2)) /
      min (transTC 2 (ϕ ^ 2)) (transTC 2 ((Lx - Ly) ^ 2)) := by
    rw [max_eq_right hlt_TC.le, min_eq_left hlt_TC.le, hTC_phi_eq, le_div_iff₀ (by norm_num)]
    dsimp [c]
    linarith
  have hcomp_err :
      |compApprox (transTC 2 (ϕ ^ 2)) (transTC 2 ((Lx - Ly) ^ 2)) dC dC' 2 tC -
        compExact (transTC 2 (ϕ ^ 2)) (transTC 2 ((Lx - Ly) ^ 2))| < η := by
    have hbound := compApprox_error_bound hTC_phi hTC_L hne hc_mem hc_ratio
      hαC hm2 htC.le hdC'.le hdC.le
    have hpow : (2 : ℝ) ^ (-αC) ≤ η := by dsimp [αC, η]; norm_num
    exact hbound.trans_le hpow
  have hlowcomp_err := lowcomp_error_of_lowApprox (n := 2) hm2 hx_bin hy_bin
    hx'_mem hy'_mem hnormx hnormy hMaxIdx_all hδ1 hδ_err hϕ_mem hcomp_err
  exact ⟨dL, dL, 2, tL, dC, dC', 2, tC, hm2, hm2, hx_bin, hy_bin, hx'_mem, hy'_mem,
    hnormx, hnormy, hMaxIdx_all, hδ1, hδ_err, hϕ_mem, hLx, hLy, hcomp_err,
    h_exact_x, h_exact_y, h_approx_x, h_approx_y, h_err_x, h_err_y, hlowcomp_err⟩

end

end

end Papers.arxiv_2307_01923


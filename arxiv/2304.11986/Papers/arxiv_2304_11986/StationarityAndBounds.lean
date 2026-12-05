module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Deb, A. K. Das, "On sparse solution of
   tensor complementarity problem", arXiv:2304.11986, https://arxiv.org/abs/2304.11986. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_11986.GradientAndLowerBound
public import Papers.arxiv_2304_11986.Regularization

/-!
# Regularization Parameter Thresholds for Sparsity and Zero Global Minimizers

Formalization of Theorem 3.9 (`main.tex:522-544`) of `arXiv:2304.11986v1` (*On sparse solution of
tensor complementarity problem*, R. Deb and A. K. Das, 2023), built on the stationarity and
entry lower bound results in `Papers.arxiv_2304_11986.GradientAndLowerBound` and the coercivity
and global minimizer existence theorems in `Papers.arxiv_2304_11986.Regularization`.

## Main declarations

* `regThreshold`, `regThreshold_def`, `regThreshold_pos`: the regularization parameter threshold
  `γ(k) = k^{p - 1} (2 √2 (1 + (m - 1) ‖𝒜‖_F μ^{m - 2}) / p)^p (√f₀)^{2 - p}` (`main.tex:524`).
* `l0Norm_lt_of_ge_regThreshold`, `l0Norm_lt_of_ge_regThreshold_of_isSymmetric`: Theorem 3.9(a)
  (`main.tex:526, 535-542`) — for a semi-symmetric (or symmetric) tensor `𝒜` of order `r' + 2 ≥ 2`
  and `1 ≤ k`, if `t ≥ γ(k)` and `u*` is a local minimizer of `regObj p t A q` with
  `regObj p t A q u* ≤ regObj p t A q u0`, then `‖u*‖_0 < k`.
* `eq_zero_of_isLocalMinimizer_of_ge_regThreshold_one`,
  `zero_existsUnique_isGlobalMinimizer_of_ge_regThreshold_one`: Theorem 3.9(b)
  (`main.tex:527, 543`) — when `t ≥ γ(1)`, every local minimizer `u*` with
  `regObj p t A q u* ≤ regObj p t A q u0` satisfies `u* = 0`, and `0` is the unique global
  minimizer of `regObj p t A q`.

## Source correspondence

* `main.tex` (`arXiv:2304.11986v1`):
  - Section 3, Theorem 3.9 (`main.tex:522-544`): `regThreshold`, `regThreshold_def`,
    `regThreshold_pos`, `l0Norm_lt_of_ge_regThreshold`,
    `l0Norm_lt_of_ge_regThreshold_of_isSymmetric`,
    `eq_zero_of_isLocalMinimizer_of_ge_regThreshold_one`,
    `zero_existsUnique_isGlobalMinimizer_of_ge_regThreshold_one`.
-/

namespace Papers.arxiv_2304_11986

/-! ### Private Helpers for Zero-Objective and Real-Exponent Bounds -/

section PrivateThresholdHelpers

/-- When `0 < p`, `0 < t`, and `regObj p t A q uStar ≤ regObj p t A q u0 ≤ 0`, `uStar = 0`. -/
private lemma eq_zero_of_regObj_nonpos {m : ℕ} {V : Type*} [Fintype V] {p t : ℝ}
    (hp0 : 0 < p) (ht : 0 < t) {A : Hypermatrix m V ℝ} {q u0 uStar : V → ℝ}
    (hobj_le : regObj p t A q uStar ≤ regObj p t A q u0)
    (hf0 : regObj p t A q u0 ≤ 0) : uStar = 0 := by
  have htlp : t * lpPowNorm p uStar ≤ 0 := by
    have := psiFB_nonneg A q uStar
    rw [regObj_def] at hobj_le
    linarith
  exact (lpPowNorm_eq_zero_iff hp0).mp
    (le_antisymm (nonpos_of_mul_nonpos_right htlp ht) (lpPowNorm_nonneg p uStar))

/-- Pure real-exponent identity used in Theorem 3.9(a): when `t ≥ K^{p-1} (C/p)^p S^{2-p}`,
`K * (t * ((t * p / (C * S))^{1 / (1 - p)})^p) ≥ S^2`. -/
private lemma rpow_threshold_lower {p t C S K : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hC : 0 < C) (hS : 0 < S) (hK : 0 < K)
    (ht_ge : K ^ (p - 1) * (C / p) ^ p * S ^ (2 - p) ≤ t) :
    S ^ 2 ≤ K * (t * ((t * p / (C * S)) ^ ((1 : ℝ) / (1 - p))) ^ p) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hγ_pos : 0 < K ^ (p - 1) * (C / p) ^ p * S ^ (2 - p) :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos hK _) (Real.rpow_pos_of_pos (by positivity) _))
      (Real.rpow_pos_of_pos hS _)
  have ht : 0 < t := lt_of_lt_of_le hγ_pos ht_ge
  have hL_pow :
      t * ((t * p / (C * S)) ^ ((1 : ℝ) / (1 - p))) ^ p =
        t ^ ((1 : ℝ) / (1 - p)) * (p / (C * S)) ^ (p / (1 - p)) := by
    have h1 :
        ((t * p / (C * S)) ^ ((1 : ℝ) / (1 - p))) ^ p =
          (t * (p / (C * S))) ^ (p / (1 - p)) := by
      rw [← Real.rpow_mul (by positivity), one_div_mul_eq_div, mul_div_assoc]
    rw [h1, Real.mul_rpow ht.le (by positivity), ← mul_assoc]
    congr 1
    have h1_add : (1 : ℝ) + p / (1 - p) = 1 / (1 - p) := by
      field_simp [h1p.ne']
      ring
    calc
      t * t ^ (p / (1 - p)) = t ^ (1 : ℝ) * t ^ (p / (1 - p)) := by rw [Real.rpow_one]
      _ = t ^ ((1 : ℝ) + p / (1 - p)) := (Real.rpow_add ht _ _).symm
      _ = t ^ ((1 : ℝ) / (1 - p)) := by rw [h1_add]
  have ht_rpow_ge :
      (K ^ (p - 1) * (C / p) ^ p * S ^ (2 - p)) ^ ((1 : ℝ) / (1 - p)) ≤
        t ^ ((1 : ℝ) / (1 - p)) :=
    Real.rpow_le_rpow hγ_pos.le ht_ge (by positivity)
  have hγ_eval :
      K * ((K ^ (p - 1) * (C / p) ^ p * S ^ (2 - p)) ^ ((1 : ℝ) / (1 - p)) *
        (p / (C * S)) ^ (p / (1 - p))) = S ^ 2 := by
    rw [mul_assoc (K ^ (p - 1)),
      Real.mul_rpow (Real.rpow_nonneg hK.le _) (by positivity),
      Real.mul_rpow (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hS.le _),
      ← Real.rpow_mul hK.le, ← Real.rpow_mul (by positivity), ← Real.rpow_mul hS.le]
    have hk_exp : (p - 1) * ((1 : ℝ) / (1 - p)) = -1 := by
      field_simp [h1p.ne']
      ring
    have hCp_eq : p / (C * S) = (C / p)⁻¹ * S⁻¹ := by
      field_simp [hC.ne', hS.ne', hp0.ne']
    rw [hk_exp, hCp_eq, Real.mul_rpow (by positivity) (by positivity),
      Real.inv_rpow (by positivity), Real.inv_rpow hS.le, Real.rpow_neg hK.le,
      Real.rpow_one, mul_one_div, ← Real.rpow_neg hS.le]
    have hCp_pos : 0 < (C / p) ^ (p / (1 - p)) := Real.rpow_pos_of_pos (by positivity) _
    calc
      K * (K⁻¹ * ((C / p) ^ (p / (1 - p)) * S ^ ((2 - p) * ((1 : ℝ) / (1 - p)))) *
          (((C / p) ^ (p / (1 - p)))⁻¹ * S ^ (-(p / (1 - p)))))
        = (K * K⁻¹) * ((C / p) ^ (p / (1 - p)) * ((C / p) ^ (p / (1 - p)))⁻¹) *
            (S ^ ((2 - p) * ((1 : ℝ) / (1 - p))) * S ^ (-(p / (1 - p)))) := by ring
      _ = 1 * 1 * S ^ ((2 - p) * ((1 : ℝ) / (1 - p)) + -(p / (1 - p))) := by
          rw [mul_inv_cancel₀ hK.ne', mul_inv_cancel₀ hCp_pos.ne', ← Real.rpow_add hS]
      _ = S ^ (2 : ℝ) := by
          have hS_exp : (2 - p) * ((1 : ℝ) / (1 - p)) + -(p / (1 - p)) = 2 := by
            field_simp [h1p.ne']
            ring
          rw [hS_exp, one_mul, one_mul]
      _ = S ^ 2 := Real.rpow_two S
  rw [← hγ_eval, hL_pow]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right ht_rpow_ge (by positivity)) hK.le

end PrivateThresholdHelpers

/-! ### Theorem 3.9: Regularization Threshold for Sparsity and Zero Global Minimizer -/

public section

section RegularizationThreshold

variable {V : Type*} [Fintype V]

/-- The regularization parameter threshold `γ(k)` from Theorem 3.9 (`main.tex:524`):
`γ(k) = k^{p - 1} (2 √2 (1 + (m - 1) ‖𝒜‖_F μ^{m - 2}) / p)^p (√f₀)^{2 - p}`. -/
noncomputable def regThreshold (p : ℝ) (m : ℕ) (normA mu f0 : ℝ) (k : ℕ) : ℝ :=
  (k : ℝ) ^ (p - 1) *
    (2 * Real.sqrt 2 * (1 + ((m : ℝ) - 1) * normA * mu ^ (m - 2)) / p) ^ p *
    Real.sqrt f0 ^ (2 - p)

/-- Definitional expansion of `regThreshold`. -/
theorem regThreshold_def (p : ℝ) (m : ℕ) (normA mu f0 : ℝ) (k : ℕ) :
    regThreshold p m normA mu f0 k =
      (k : ℝ) ^ (p - 1) *
        (2 * Real.sqrt 2 * (1 + ((m : ℝ) - 1) * normA * mu ^ (m - 2)) / p) ^ p *
        Real.sqrt f0 ^ (2 - p) := by
  unfold regThreshold
  rfl

/-- Positivity of `regThreshold` for `2 ≤ m`, `p > 0`, `normA ≥ 0`, `mu ≥ 0`, `f0 > 0`, and
`1 ≤ k`. -/
theorem regThreshold_pos {m : ℕ} (hm : 2 ≤ m) {p normA mu f0 : ℝ} {k : ℕ}
    (hp : 0 < p) (hnorm : 0 ≤ normA) (hmu : 0 ≤ mu) (hf0 : 0 < f0) (hk : 1 ≤ k) :
    0 < regThreshold p m normA mu f0 k := by
  rw [regThreshold_def]
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ (m : ℝ) - 1 := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  have h1 : 0 < 1 + ((m : ℝ) - 1) * normA * mu ^ (m - 2) := by positivity
  have hbase : 0 < 2 * Real.sqrt 2 * (1 + ((m : ℝ) - 1) * normA * mu ^ (m - 2)) / p := by
    positivity
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos hk_pos _) (Real.rpow_pos_of_pos hbase _))
    (Real.rpow_pos_of_pos (Real.sqrt_pos.mpr hf0) _)

/-- **Theorem 3.9(a) (`main.tex:526, 535-542`)**:
Let `A` be a semi-symmetric tensor of order `r' + 2 ≥ 2`, `0 < p < 1`, `0 < t`, and `1 ≤ k`. If
`u*` is a local minimizer of `regObj p t A q` satisfying `regObj p t A q u* ≤ regObj p t A q u0`
and `t ≥ γ(k)` (with `f₀ = regObj p t A q u0`), then `‖u*‖_0 < k`. -/
theorem l0Norm_lt_of_ge_regThreshold {r' : ℕ} {p t mu : ℝ} {k : ℕ}
    (hp0 : 0 < p) (hp1 : p < 1) (ht0 : 0 < t) (hk : 1 ≤ k)
    {A : Hypermatrix (r' + 2) V ℝ} (hA : IsSemiSymmetric A) {q u0 uStar : V → ℝ}
    (hmu : ∀ u : V → ℝ, IsLocalMinimizer (regObj p t A q) u → ‖WithLp.toLp 2 u‖ ≤ mu)
    (hloc : IsLocalMinimizer (regObj p t A q) uStar)
    (hobj_le : regObj p t A q uStar ≤ regObj p t A q u0)
    (ht_ge : regThreshold p (r' + 2) (tensorFrobNorm A) mu (regObj p t A q u0) k ≤ t) :
    l0Norm uStar < k := by
  by_cases hf0 : regObj p t A q u0 ≤ 0
  · rw [eq_zero_of_regObj_nonpos hp0 ht0 hobj_le hf0, l0Norm_zero]
    exact Nat.lt_of_lt_of_le Nat.zero_lt_one hk
  · push Not at hf0
    by_cases hu0 : uStar = 0
    · rw [hu0, l0Norm_zero]
      exact Nat.lt_of_lt_of_le Nat.zero_lt_one hk
    · by_contra hnot_lt
      push Not at hnot_lt
      have hex : ∃ i : V, uStar i ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hu0 (funext hall)
      obtain ⟨i, hi_ne⟩ := hex
      have hstat := norm_gradPsiFB_eq_of_isLocalMinimizer_of_ne_zero hp0 ht0 hA hloc hi_ne
      have hgrad_ne : gradPsiFB 0 0 A q uStar i ≠ 0 := by
        intro h0
        rw [h0, abs_zero] at hstat
        have hpos : 0 < t * p * |uStar i| ^ (p - 1) :=
          mul_pos (mul_pos ht0 hp0) (Real.rpow_pos_of_pos (abs_pos.mpr hi_ne) _)
        linarith
      have hpsi_pos : 0 < psiFB A q uStar := by
        refine lt_of_le_of_ne (psiFB_nonneg A q uStar) ?_
        intro h0
        have hsum0 :
            ∑ j : V, Complementarity.fischerBurmeister (uStar j) (tcpMap A q uStar j) ^ 2 = 0 := by
          rw [psiFB_def] at h0
          linarith
        have hfb0 :
            ∀ j : V, Complementarity.fischerBurmeisterVec uStar (tcpMap A q uStar) j = 0 := by
          intro j
          have hsq0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
            hsum0 j (Finset.mem_univ j)
          rw [Complementarity.fischerBurmeisterVec_apply]
          exact sq_eq_zero_iff.mp hsq0
        apply hgrad_ne
        rw [gradPsiFB_def]
        simp_rw [hfb0]
        simp
      have hm : 2 ≤ r' + 2 := Nat.le_add_left 2 r'
      have hmu0 : 0 ≤ mu := (norm_nonneg _).trans (hmu uStar hloc)
      have hL_pos :
          0 < entryLowerBound p t (r' + 2) (tensorFrobNorm A) mu (regObj p t A q u0) :=
        entryLowerBound_pos hm hp0 ht0 (tensorFrobNorm_nonneg A) hmu0 hf0
      have hlp_ge :=
        l0Norm_mul_entryLowerBound_rpow_le hp0 hp1 ht0 hA hmu hloc hobj_le
      have hden_pos :
          0 < t * entryLowerBound p t (r' + 2) (tensorFrobNorm A) mu (regObj p t A q u0) ^ p :=
        mul_pos ht0 (Real.rpow_pos_of_pos hL_pos p)
      have htlp_ge_l0 :
          (l0Norm uStar : ℝ) *
            (t * entryLowerBound p t (r' + 2) (tensorFrobNorm A) mu (regObj p t A q u0) ^ p) ≤
            t * lpPowNorm p uStar := by
        calc
          (l0Norm uStar : ℝ) *
              (t * entryLowerBound p t (r' + 2) (tensorFrobNorm A) mu (regObj p t A q u0) ^ p)
            = t * ((l0Norm uStar : ℝ) *
                entryLowerBound p t (r' + 2) (tensorFrobNorm A) mu (regObj p t A q u0) ^ p) := by
              ring
          _ ≤ t * lpPowNorm p uStar := mul_le_mul_of_nonneg_left hlp_ge ht0.le
      have hk_le_real : (k : ℝ) ≤ (l0Norm uStar : ℝ) := Nat.cast_le.mpr hnot_lt
      have hk_prod_lt :
          (k : ℝ) *
            (t * entryLowerBound p t (r' + 2) (tensorFrobNorm A) mu (regObj p t A q u0) ^ p) <
            regObj p t A q u0 := by
        have hmul := mul_le_mul_of_nonneg_right hk_le_real hden_pos.le
        rw [regObj_def] at hobj_le
        linarith
      have hmR : (2 : ℝ) ≤ ((r' + 2 : ℕ) : ℝ) := by exact_mod_cast hm
      have hm1 : (1 : ℝ) ≤ ((r' + 2 : ℕ) : ℝ) - 1 := by linarith
      have hC_pos :
          0 < 2 * Real.sqrt 2 *
            (1 + (((r' + 2 : ℕ) : ℝ) - 1) * tensorFrobNorm A * mu ^ (r' + 2 - 2)) := by
        have := tensorFrobNorm_nonneg A
        have h1 : 0 < 1 + (((r' + 2 : ℕ) : ℝ) - 1) * tensorFrobNorm A * mu ^ (r' + 2 - 2) := by
          positivity
        positivity
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
      rw [regThreshold_def] at ht_ge
      have halg := rpow_threshold_lower hp0 hp1 hC_pos (Real.sqrt_pos.mpr hf0) hk_pos ht_ge
      rw [Real.sq_sqrt hf0.le] at halg
      rw [entryLowerBound_def] at hk_prod_lt
      exact not_lt_of_ge halg hk_prod_lt

/-- **Theorem 3.9(a) (Sparsity threshold for symmetric tensors, `main.tex:526`)**:
Specialization of `l0Norm_lt_of_ge_regThreshold` to `A.IsSymmetric`. -/
theorem l0Norm_lt_of_ge_regThreshold_of_isSymmetric {r' : ℕ} {p t mu : ℝ} {k : ℕ}
    (hp0 : 0 < p) (hp1 : p < 1) (ht0 : 0 < t) (hk : 1 ≤ k)
    {A : Hypermatrix (r' + 2) V ℝ} (hA : A.IsSymmetric) {q u0 uStar : V → ℝ}
    (hmu : ∀ u : V → ℝ, IsLocalMinimizer (regObj p t A q) u → ‖WithLp.toLp 2 u‖ ≤ mu)
    (hloc : IsLocalMinimizer (regObj p t A q) uStar)
    (hobj_le : regObj p t A q uStar ≤ regObj p t A q u0)
    (ht_ge : regThreshold p (r' + 2) (tensorFrobNorm A) mu (regObj p t A q u0) k ≤ t) :
    l0Norm uStar < k :=
  l0Norm_lt_of_ge_regThreshold hp0 hp1 ht0 hk (isSemiSymmetric_of_isSymmetric hA)
    hmu hloc hobj_le ht_ge

/-- **Theorem 3.9(b) (Local minimizer characterization for `k = 1`, `main.tex:527, 543`)**:
When `t ≥ γ(1)`, every local minimizer `u*` satisfying `regObj p t A q u* ≤ regObj p t A q u0`
equals `0`. -/
theorem eq_zero_of_isLocalMinimizer_of_ge_regThreshold_one {r' : ℕ} {p t mu : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (ht0 : 0 < t)
    {A : Hypermatrix (r' + 2) V ℝ} (hA : IsSemiSymmetric A) {q u0 uStar : V → ℝ}
    (hmu : ∀ u : V → ℝ, IsLocalMinimizer (regObj p t A q) u → ‖WithLp.toLp 2 u‖ ≤ mu)
    (hloc : IsLocalMinimizer (regObj p t A q) uStar)
    (hobj_le : regObj p t A q uStar ≤ regObj p t A q u0)
    (ht_ge : regThreshold p (r' + 2) (tensorFrobNorm A) mu (regObj p t A q u0) 1 ≤ t) :
    uStar = 0 := by
  have hlt := l0Norm_lt_of_ge_regThreshold hp0 hp1 ht0 le_rfl hA hmu hloc hobj_le ht_ge
  exact l0Norm_eq_zero_iff.mp (Nat.lt_one_iff.mp hlt)

/-- **Theorem 3.9(b) (Uniqueness of zero global minimizer for `k = 1`, `main.tex:527, 543`)**:
When `t ≥ γ(1)` (evaluated at `f₀ = regObj p t A q u0`), `0` is the unique global minimizer of
`regObj p t A q`. -/
theorem zero_existsUnique_isGlobalMinimizer_of_ge_regThreshold_one {r' : ℕ} {p t mu : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (ht0 : 0 < t)
    {A : Hypermatrix (r' + 2) V ℝ} (hA : IsSemiSymmetric A) {q u0 : V → ℝ}
    (hmu : ∀ u : V → ℝ, IsLocalMinimizer (regObj p t A q) u → ‖WithLp.toLp 2 u‖ ≤ mu)
    (ht_ge : regThreshold p (r' + 2) (tensorFrobNorm A) mu (regObj p t A q u0) 1 ≤ t) :
    IsGlobalMinimizer (regObj p t A q) 0 ∧
      ∀ uStar : V → ℝ, IsGlobalMinimizer (regObj p t A q) uStar → uStar = 0 := by
  obtain ⟨y, hy_glob⟩ := (regGlobalMinimizerSet_nonempty_and_bounded hp0 ht0 A q).1
  have hy_zero : y = 0 :=
    eq_zero_of_isLocalMinimizer_of_ge_regThreshold_one hp0 hp1 ht0 hA hmu
      (hy_glob.isLocalMin Filter.univ_mem) (hy_glob (Set.mem_univ u0)) ht_ge
  have h0_glob : IsGlobalMinimizer (regObj p t A q) 0 := hy_zero ▸ hy_glob
  refine ⟨h0_glob, fun w hw_glob ↦ ?_⟩
  exact eq_zero_of_isLocalMinimizer_of_ge_regThreshold_one hp0 hp1 ht0 hA hmu
    (hw_glob.isLocalMin Filter.univ_mem) (hw_glob (Set.mem_univ u0)) ht_ge

end RegularizationThreshold

end

end Papers.arxiv_2304_11986

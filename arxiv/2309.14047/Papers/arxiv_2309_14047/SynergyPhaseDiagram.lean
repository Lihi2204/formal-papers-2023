module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vudtiwat Ngampruetikorn, David J. Schwab,
   "Random-Energy Secret Sharing via Extreme Synergy", arXiv:2309.14047 (v1),
   https://arxiv.org/abs/2309.14047v1, DOI: https://doi.org/10.1103/PhysRevLett.133.257401.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_14047.ThermodynamicLimit

/-!
# Thermodynamic Mutual Information and Ternary Phase Diagram of the REM

Thermodynamic-limit conditional bit-entropy $S(\sigma^m \mid \sigma^v)$, extensive mutual
information $I(\sigma^m; \sigma^v)$ between a secret subsystem of fraction $m$ and visible shares
of fraction $v$, temperature regimes (frozen phase, complete encoding, capacity plateau, and
high-temperature vanishing), equal-halves specialization ($m = v = 1/2$, $h = 0$), and the
five-region ternary composition phase diagram (Regions A–E) of the Random-Energy Model (REM).

## Main declarations

* `Papers.arxiv_2309_14047.remThermoSubCondEntropy`,
  `Papers.arxiv_2309_14047.remThermoSubCondEntropy_def`,
  `Papers.arxiv_2309_14047.remThermoSubCondEntropy_nonneg`: thermodynamic-limit conditional
  bit-entropy $S(\sigma^m \mid \sigma^v) = S(\sigma^m, \sigma^v) - S(\sigma^v)$.
* `Papers.arxiv_2309_14047.remThermoMutualInfo`,
  `Papers.arxiv_2309_14047.remThermoMutualInfo_def`,
  `Papers.arxiv_2309_14047.remThermoMutualInfo_of_ge_one`,
  `Papers.arxiv_2309_14047.remThermoMutualInfo_of_lt_one`,
  `Papers.arxiv_2309_14047.remThermoMutualInfo_comm`,
  `Papers.arxiv_2309_14047.remThermoMutualInfo_eq_sub_cond`,
  `Papers.arxiv_2309_14047.remThermoMutualInfo_eq_add_sub`,
  `Papers.arxiv_2309_14047.remThermoMutualInfo_nonneg`,
  `Papers.arxiv_2309_14047.remThermoMutualInfo_le_min`,
  `Papers.arxiv_2309_14047.remThermoMutualInfo_mono_right`: thermodynamic-limit mutual
  information $I(\sigma^m; \sigma^v)$ between extensive subsystems of fractions $m$ and $v$.
* `Papers.arxiv_2309_14047.remThermoMutualInfo_half_half_of_lt_one`,
  `Papers.arxiv_2309_14047.remThermoMutualInfo_half_half_of_le_sqrt_two`,
  `Papers.arxiv_2309_14047.remThermoMutualInfo_half_half_of_sqrt_two_le`,
  `Papers.arxiv_2309_14047.remThermoMutualInfo_half_half`,
  `Papers.arxiv_2309_14047.remThermoMutualInfo_eq_marginal_of_le_threshold`,
  `Papers.arxiv_2309_14047.remThermoMutualInfo_eq_capacity_plateau`,
  `Papers.arxiv_2309_14047.remThermoMutualInfo_eq_zero_of_ge_inv_sqrt_hidden`: equal-halves
  specialization, complete-encoding regime $t \le 1/\sqrt{1 - v}$, capacity plateau for $m \le v$,
  and high-temperature vanishing for $t \ge 1/\sqrt{h}$.
* `Papers.arxiv_2309_14047.TernaryRegion`,
  `Papers.arxiv_2309_14047.inTernaryRegion`,
  `Papers.arxiv_2309_14047.inTernaryRegion_def`,
  `Papers.arxiv_2309_14047.inTernaryRegion_A_iff`,
  `Papers.arxiv_2309_14047.inTernaryRegion_B_iff`,
  `Papers.arxiv_2309_14047.inTernaryRegion_C_iff`,
  `Papers.arxiv_2309_14047.inTernaryRegion_D_iff`,
  `Papers.arxiv_2309_14047.inTernaryRegion_E_iff`,
  `Papers.arxiv_2309_14047.exists_inTernaryRegion`,
  `Papers.arxiv_2309_14047.inTernaryRegion_unique`,
  `Papers.arxiv_2309_14047.remThermoMutualInfo_regionA`,
  `Papers.arxiv_2309_14047.remThermoMutualInfo_regionB`,
  `Papers.arxiv_2309_14047.remThermoMutualInfo_regionC`,
  `Papers.arxiv_2309_14047.remThermoMutualInfo_regionD`,
  `Papers.arxiv_2309_14047.remThermoMutualInfo_regionE`,
  `Papers.arxiv_2309_14047.not_inTernaryRegion_E_of_sqrt_two_le`,
  `Papers.arxiv_2309_14047.exists_inTernaryRegion_E_of_lt_sqrt_two`,
  `Papers.arxiv_2309_14047.remThermoMarginalEntropy_eq_capacity_of_regionABC`,
  `Papers.arxiv_2309_14047.remThermoSubCondEntropy_regionA`,
  `Papers.arxiv_2309_14047.remThermoSubCondEntropy_regionB`,
  `Papers.arxiv_2309_14047.remThermoSubCondEntropy_regionC`: five-region ternary composition
  phase diagram (Regions A–E), disappearance of Region E at $t \ge \sqrt{2}$, and full secret
  capacity and decoding regimes across Regions A, B, and C.

## Source correspondence

In `main.tex` (`arXiv:2309.14047v1`):
* Equation (7) (lines 169–173): `remThermoSubCondEntropy`, `remThermoSubCondEntropy_nonneg`,
  `remThermoMutualInfo_eq_sub_cond`, `remThermoMutualInfo_eq_add_sub`.
* Equation (8) (`\label{eq:info}`, lines 175–185): `remThermoMutualInfo`,
  `remThermoMutualInfo_of_ge_one`, `remThermoMutualInfo_of_lt_one`, `remThermoMutualInfo_comm`,
  `remThermoMutualInfo_nonneg`, `remThermoMutualInfo_mono_right`.
* Footnote 3 (`\label{Note3}`, lines 173, 584–589): `remThermoMutualInfo_half_half_of_lt_one`,
  `remThermoMutualInfo_half_half_of_le_sqrt_two`, `remThermoMutualInfo_half_half_of_sqrt_two_le`,
  `remThermoMutualInfo_half_half`.
* Lines 189–191 and Figure 2(a)–(b) (`\label{fig:ternary}`, lines 114–124):
  `remThermoMutualInfo_le_min`, `remThermoMutualInfo_eq_marginal_of_le_threshold`,
  `remThermoMutualInfo_eq_capacity_plateau`, `remThermoMutualInfo_eq_zero_of_ge_inv_sqrt_hidden`.
* Lines 193–196 and Figure 2(c) (`\label{fig:ternary}`, lines 122–123): `TernaryRegion`,
  `inTernaryRegion`, `exists_inTernaryRegion`, `inTernaryRegion_unique`,
  `remThermoMutualInfo_regionA` through `remThermoMutualInfo_regionE`,
  `not_inTernaryRegion_E_of_sqrt_two_le`, `exists_inTernaryRegion_E_of_lt_sqrt_two`,
  `remThermoMarginalEntropy_eq_capacity_of_regionABC`, `remThermoSubCondEntropy_regionA`,
  `remThermoSubCondEntropy_regionB`, `remThermoSubCondEntropy_regionC`.

## Formalization Notes

None.
-/

public section

open Real Set

namespace Papers.arxiv_2309_14047

/-! ### 1. Thermodynamic-Limit Mutual Information and Conditional Entropy -/

/-- Thermodynamic-limit conditional bit-entropy $S(\sigma^m \mid \sigma^v) =
S(\sigma^m, \sigma^v) - S(\sigma^v)$ of a secret subsystem of fraction $m$ given visible shares
of fraction $v$ at reduced temperature $t$. -/
@[expose] noncomputable def remThermoSubCondEntropy (N m v t : ℝ) : ℝ :=
  remThermoMarginalEntropy N (m + v) t - remThermoMarginalEntropy N v t

/-- Definitional unfolding of `remThermoSubCondEntropy`. -/
theorem remThermoSubCondEntropy_def (N m v t : ℝ) :
    remThermoSubCondEntropy N m v t =
      remThermoMarginalEntropy N (m + v) t - remThermoMarginalEntropy N v t := rfl

/-- The thermodynamic-limit conditional bit-entropy $S(\sigma^m \mid \sigma^v)$ is nonnegative
for $N \ge 0$, $m \ge 0$, and $v \ge 0$. -/
theorem remThermoSubCondEntropy_nonneg {N m v : ℝ}
    (hN : 0 ≤ N) (hm : 0 ≤ m) (hv : 0 ≤ v) (t : ℝ) :
    0 ≤ remThermoSubCondEntropy N m v t := by
  rw [remThermoSubCondEntropy_def, remThermoMarginalEntropy_eq_min hN (add_nonneg hm hv),
    remThermoMarginalEntropy_eq_min hN hv]
  have hle : v * N ≤ (m + v) * N := mul_le_mul_of_nonneg_right (by linarith) hN
  exact sub_nonneg.mpr (min_le_min_left _ hle)

/-- Thermodynamic-limit mutual information $I(\sigma^m; \sigma^v)$ in bits between a secret
subsystem of fraction $m$ and visible shares of fraction $v$ at reduced temperature $t$:
$N [\min(m, 1 - t^{-2}) + \min(v, 1 - t^{-2}) - \min(m + v, 1 - t^{-2})]$ for $t \ge 1$ and $0$
for $t < 1$. -/
@[expose] noncomputable def remThermoMutualInfo (N m v t : ℝ) : ℝ :=
  if 1 ≤ t then
    N * (min m (1 - t⁻¹ ^ 2) + min v (1 - t⁻¹ ^ 2) - min (m + v) (1 - t⁻¹ ^ 2))
  else 0

/-- Definitional unfolding of `remThermoMutualInfo`. -/
theorem remThermoMutualInfo_def (N m v t : ℝ) :
    remThermoMutualInfo N m v t =
      if 1 ≤ t then
        N * (min m (1 - t⁻¹ ^ 2) + min v (1 - t⁻¹ ^ 2) - min (m + v) (1 - t⁻¹ ^ 2))
      else 0 := rfl

/-- In the paramagnetic phase `1 ≤ t`, `remThermoMutualInfo` evaluates to the piecewise-linear
combination of $\min(\cdot, 1 - t^{-2})$ scaled by $N$. -/
@[simp, grind =]
theorem remThermoMutualInfo_of_ge_one {N m v t : ℝ} (ht : 1 ≤ t) :
    remThermoMutualInfo N m v t =
      N * (min m (1 - t⁻¹ ^ 2) + min v (1 - t⁻¹ ^ 2) - min (m + v) (1 - t⁻¹ ^ 2)) := by
  rw [remThermoMutualInfo_def, ite_eq_left_iff.mpr (fun h ↦ absurd ht h)]

/-- In the frozen phase `t < 1`, the thermodynamic-limit mutual information vanishes. -/
@[simp, grind =]
theorem remThermoMutualInfo_of_lt_one {N m v t : ℝ} (ht : t < 1) :
    remThermoMutualInfo N m v t = 0 := by
  rw [remThermoMutualInfo_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr ht))]

/-- Symmetry of thermodynamic-limit mutual information: $I(\sigma^m; \sigma^v) =
I(\sigma^v; \sigma^m)$. -/
theorem remThermoMutualInfo_comm (N m v t : ℝ) :
    remThermoMutualInfo N m v t = remThermoMutualInfo N v m t := by
  rw [remThermoMutualInfo_def, remThermoMutualInfo_def]
  by_cases ht : 1 ≤ t
  · simp only [ht, ↓reduceIte, add_comm m v, add_comm (min m _)]
  · simp only [ht, ↓reduceIte]

/-- **Chain-rule identity for thermodynamic mutual information**:
$I(\sigma^m; \sigma^v) = S(\sigma^m) - S(\sigma^m \mid \sigma^v)$. -/
theorem remThermoMutualInfo_eq_sub_cond (N m v t : ℝ) :
    remThermoMutualInfo N m v t =
      remThermoMarginalEntropy N m t - remThermoSubCondEntropy N m v t := by
  rw [remThermoMutualInfo_def, remThermoSubCondEntropy_def,
    remThermoMarginalEntropy_def, remThermoMarginalEntropy_def, remThermoMarginalEntropy_def]
  by_cases ht : 1 ≤ t
  · simp only [ht, ↓reduceIte]
    ring
  · simp only [ht, ↓reduceIte, sub_self]

/-- **Inclusion-exclusion identity for thermodynamic mutual information**:
$I(\sigma^m; \sigma^v) = S(\sigma^m) + S(\sigma^v) - S(\sigma^m, \sigma^v)$. -/
theorem remThermoMutualInfo_eq_add_sub (N m v t : ℝ) :
    remThermoMutualInfo N m v t =
      remThermoMarginalEntropy N m t + remThermoMarginalEntropy N v t -
        remThermoMarginalEntropy N (m + v) t := by
  rw [remThermoMutualInfo_eq_sub_cond, remThermoSubCondEntropy_def]
  ring

private lemma min_add_le_min_add_min {m v s : ℝ} (hm : 0 ≤ m) (hv : 0 ≤ v) (hs : 0 ≤ s) :
    min (m + v) s ≤ min m s + min v s := by
  rcases le_total m s with hms | hsm
  · rcases le_total v s with hvs | hsv
    · rw [min_eq_left hms, min_eq_left hvs]
      exact min_le_left (m + v) s
    · rw [min_eq_right hsv]
      have hmin_m : 0 ≤ min m s := le_min hm hs
      linarith [min_le_right (m + v) s]
  · rw [min_eq_right hsm]
    have hmin_v : 0 ≤ min v s := le_min hv hs
    linarith [min_le_right (m + v) s]

/-- Nonnegativity of thermodynamic-limit mutual information: $I(\sigma^m; \sigma^v) \ge 0$ for
$N \ge 0$, $m \ge 0$, and $v \ge 0$. -/
theorem remThermoMutualInfo_nonneg {N m v : ℝ}
    (hN : 0 ≤ N) (hm : 0 ≤ m) (hv : 0 ≤ v) (t : ℝ) :
    0 ≤ remThermoMutualInfo N m v t := by
  by_cases ht : 1 ≤ t
  · rw [remThermoMutualInfo_of_ge_one ht]
    have hinv_nonneg : 0 ≤ t⁻¹ := inv_nonneg.mpr (zero_le_one.trans ht)
    have hinv_le : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht
    have hs : 0 ≤ 1 - t⁻¹ ^ 2 := by nlinarith
    exact mul_nonneg hN (sub_nonneg.mpr (min_add_le_min_add_min hm hv hs))
  · push Not at ht
    rw [remThermoMutualInfo_of_lt_one ht]

/-- **Entropy capacity upper bound on mutual information**: for $N \ge 0$, $m \ge 0$, and
$v \ge 0$, $I(\sigma^m; \sigma^v) \le \min(S(\sigma^m), S(\sigma^v))$. -/
theorem remThermoMutualInfo_le_min {N m v : ℝ}
    (hN : 0 ≤ N) (hm : 0 ≤ m) (hv : 0 ≤ v) (t : ℝ) :
    remThermoMutualInfo N m v t ≤
      min (remThermoMarginalEntropy N m t) (remThermoMarginalEntropy N v t) := by
  refine le_min ?_ ?_
  · rw [remThermoMutualInfo_eq_sub_cond]
    linarith [remThermoSubCondEntropy_nonneg hN hm hv t]
  · rw [remThermoMutualInfo_comm, remThermoMutualInfo_eq_sub_cond]
    linarith [remThermoSubCondEntropy_nonneg hN hv hm t]

private lemma min_sub_min_add_mono {m v₁ v₂ s : ℝ} (hm : 0 ≤ m) (hv : v₁ ≤ v₂) :
    min v₁ s - min (m + v₁) s ≤ min v₂ s - min (m + v₂) s := by
  rcases le_total v₁ s with h1 | h1 <;>
    rcases le_total v₂ s with h2 | h2 <;>
    rcases le_total (m + v₁) s with h3 | h3 <;>
    rcases le_total (m + v₂) s with h4 | h4 <;>
    simp only [min_eq_left, min_eq_right, h1, h2, h3, h4] <;>
    linarith [hm, hv]

/-- **Data-processing monotonicity in the visible fraction**: for $N \ge 0$, $m \ge 0$, and
$v_1 \le v_2$, $I(\sigma^m; \sigma^{v_1}) \le I(\sigma^m; \sigma^{v_2})$. -/
theorem remThermoMutualInfo_mono_right {N m v₁ v₂ : ℝ}
    (hN : 0 ≤ N) (hm : 0 ≤ m) (hv : v₁ ≤ v₂) (t : ℝ) :
    remThermoMutualInfo N m v₁ t ≤ remThermoMutualInfo N m v₂ t := by
  by_cases ht : 1 ≤ t
  · rw [remThermoMutualInfo_of_ge_one ht, remThermoMutualInfo_of_ge_one ht]
    refine mul_le_mul_of_nonneg_left ?_ hN
    linarith [min_sub_min_add_mono (s := 1 - t⁻¹ ^ 2) hm hv]
  · push Not at ht
    rw [remThermoMutualInfo_of_lt_one ht, remThermoMutualInfo_of_lt_one ht]

/-! ### 2. Temperature Regimes, Complete Encoding, and Equal-Halves Specialization -/

private lemma inv_sq_ge_half_of_le_sqrt_two {t : ℝ} (ht1 : 1 ≤ t) (ht2 : t ≤ Real.sqrt 2) :
    1 / 2 ≤ t⁻¹ ^ 2 := by
  have ht_pos : 0 < t := zero_lt_one.trans_le ht1
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hinv_ge : (Real.sqrt 2)⁻¹ ≤ t⁻¹ :=
    (inv_le_inv₀ hsqrt_pos ht_pos).mpr ht2
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hinv_sq : ((Real.sqrt 2)⁻¹) ^ 2 = 1 / 2 := by
    rw [inv_pow, hsq2]
    norm_num
  calc
    1 / 2 = ((Real.sqrt 2)⁻¹) ^ 2 := hinv_sq.symm
    _ ≤ t⁻¹ ^ 2 := by nlinarith [inv_nonneg.mpr hsqrt_pos.le, inv_nonneg.mpr ht_pos.le]

private lemma inv_sq_le_half_of_sqrt_two_le {t : ℝ} (ht : Real.sqrt 2 ≤ t) :
    t⁻¹ ^ 2 ≤ 1 / 2 := by
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have ht_pos : 0 < t := hsqrt_pos.trans_le ht
  have hinv_le : t⁻¹ ≤ (Real.sqrt 2)⁻¹ :=
    (inv_le_inv₀ ht_pos hsqrt_pos).mpr ht
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hinv_sq : ((Real.sqrt 2)⁻¹) ^ 2 = 1 / 2 := by
    rw [inv_pow, hsq2]
    norm_num
  calc
    t⁻¹ ^ 2 ≤ ((Real.sqrt 2)⁻¹) ^ 2 := by
      nlinarith [inv_nonneg.mpr hsqrt_pos.le, inv_nonneg.mpr ht_pos.le]
    _ = 1 / 2 := hinv_sq

/-- **Equal-halves frozen regime (`t < 1`)**: for $m = v = 1/2$ and $h = 0$, the mutual
information vanishes below the critical temperature. -/
theorem remThermoMutualInfo_half_half_of_lt_one {N t : ℝ} (ht : t < 1) :
    remThermoMutualInfo N (1 / 2) (1 / 2) t = 0 :=
  remThermoMutualInfo_of_lt_one ht

/-- **Equal-halves intermediate paramagnetic regime (`1 ≤ t ≤ √2`)**: for $m = v = 1/2$ and
$h = 0$, $I(\sigma^{1/2}; \sigma^{1/2}) = N (1 - t^{-2})$. -/
theorem remThermoMutualInfo_half_half_of_le_sqrt_two {N t : ℝ}
    (ht1 : 1 ≤ t) (ht2 : t ≤ Real.sqrt 2) :
    remThermoMutualInfo N (1 / 2) (1 / 2) t = N * (1 - t⁻¹ ^ 2) := by
  have hinv_ge : 1 / 2 ≤ t⁻¹ ^ 2 := inv_sq_ge_half_of_le_sqrt_two ht1 ht2
  have hinv_nonneg : 0 ≤ t⁻¹ := inv_nonneg.mpr (zero_le_one.trans ht1)
  have hinv_le : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht1
  have hs_nonneg : 0 ≤ 1 - t⁻¹ ^ 2 := by nlinarith
  have hs_le_half : 1 - t⁻¹ ^ 2 ≤ 1 / 2 := by linarith
  have hs_le_one : 1 - t⁻¹ ^ 2 ≤ 1 / 2 + 1 / 2 := by linarith
  rw [remThermoMutualInfo_of_ge_one ht1, min_eq_right hs_le_half, min_eq_right hs_le_one]
  ring

/-- **Equal-halves high-temperature regime (`√2 ≤ t`)**: for $m = v = 1/2$ and $h = 0$,
$I(\sigma^{1/2}; \sigma^{1/2}) = N t^{-2}$. -/
theorem remThermoMutualInfo_half_half_of_sqrt_two_le {N t : ℝ} (ht : Real.sqrt 2 ≤ t) :
    remThermoMutualInfo N (1 / 2) (1 / 2) t = N * t⁻¹ ^ 2 := by
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have h_one_le_sqrt2 : 1 ≤ Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt zero_le_two]
  have ht1 : 1 ≤ t := h_one_le_sqrt2.trans ht
  have ht_pos : 0 < t := zero_lt_one.trans_le ht1
  have hinv_pos : 0 < t⁻¹ := inv_pos.mpr ht_pos
  have hinv_le : t⁻¹ ^ 2 ≤ 1 / 2 := inv_sq_le_half_of_sqrt_two_le ht
  have hhalf_le_s : 1 / 2 ≤ 1 - t⁻¹ ^ 2 := by linarith
  have hs_le_one : 1 - t⁻¹ ^ 2 ≤ 1 / 2 + 1 / 2 := by nlinarith [sq_pos_of_pos hinv_pos]
  rw [remThermoMutualInfo_of_ge_one ht1, min_eq_left hhalf_le_s, min_eq_right hs_le_one]
  ring

/-- **Equal-halves specialization (`m = v = 1/2`, `h = 0`)**: complete piecewise temperature
profile of the mutual information between two equal halves of the REM. -/
theorem remThermoMutualInfo_half_half (N t : ℝ) :
    (t < 1 → remThermoMutualInfo N (1 / 2) (1 / 2) t = 0) ∧
    (1 ≤ t → t ≤ Real.sqrt 2 → remThermoMutualInfo N (1 / 2) (1 / 2) t = N * (1 - t⁻¹ ^ 2)) ∧
    (Real.sqrt 2 ≤ t → remThermoMutualInfo N (1 / 2) (1 / 2) t = N * t⁻¹ ^ 2) :=
  ⟨remThermoMutualInfo_half_half_of_lt_one,
   remThermoMutualInfo_half_half_of_le_sqrt_two,
   remThermoMutualInfo_half_half_of_sqrt_two_le⟩

private lemma one_sub_inv_sq_le_of_le_inv_sqrt {v t : ℝ}
    (hv1 : v < 1) (ht1 : 1 ≤ t) (ht2 : t ≤ 1 / Real.sqrt (1 - v)) :
    1 - t⁻¹ ^ 2 ≤ v := by
  have h1v : 0 < 1 - v := sub_pos.mpr hv1
  have hsqrt_pos : 0 < Real.sqrt (1 - v) := Real.sqrt_pos.mpr h1v
  have hsq : (Real.sqrt (1 - v)) ^ 2 = 1 - v := Real.sq_sqrt h1v.le
  have ht_pos : 0 < t := zero_lt_one.trans_le ht1
  have hinv_pos : 0 < t⁻¹ := inv_pos.mpr ht_pos
  rw [le_div_iff₀ hsqrt_pos] at ht2
  have hinv : Real.sqrt (1 - v) ≤ t⁻¹ := by
    have hmul : (t * Real.sqrt (1 - v)) * t⁻¹ ≤ 1 * t⁻¹ :=
      mul_le_mul_of_nonneg_right ht2 hinv_pos.le
    rw [mul_comm t _, mul_assoc, mul_inv_cancel₀ ht_pos.ne', mul_one, one_mul] at hmul
    exact hmul
  have hsq_le : 1 - v ≤ t⁻¹ ^ 2 := by
    calc
      1 - v = (Real.sqrt (1 - v)) ^ 2 := hsq.symm
      _ ≤ t⁻¹ ^ 2 := by nlinarith [hsqrt_pos.le, hinv_pos.le]
  linarith

/-- **Complete secret encoding (`1 ≤ t ≤ 1 / √(1 - v)`)**: for $m \ge 0$ and $v < 1$, the
visible shares encode all information carried by the secret, $I(\sigma^m; \sigma^v) =
S(\sigma^m)$. -/
theorem remThermoMutualInfo_eq_marginal_of_le_threshold {N m v t : ℝ}
    (hm : 0 ≤ m) (hv1 : v < 1) (ht1 : 1 ≤ t) (ht2 : t ≤ 1 / Real.sqrt (1 - v)) :
    remThermoMutualInfo N m v t = remThermoMarginalEntropy N m t := by
  have hs_le_v : 1 - t⁻¹ ^ 2 ≤ v := one_sub_inv_sq_le_of_le_inv_sqrt hv1 ht1 ht2
  have hs_le_mv : 1 - t⁻¹ ^ 2 ≤ m + v := by linarith
  rw [remThermoMutualInfo_of_ge_one ht1, remThermoMarginalEntropy_def,
    ite_eq_left_iff.mpr (fun h ↦ absurd ht1 h), min_eq_right hs_le_v, min_eq_right hs_le_mv]
  ring

/-- **Full-capacity information plateau (`1 / √(1 - m) ≤ t ≤ 1 / √(1 - v)`)**: when
$0 \le m \le v < 1$, both the secret entropy and the mutual information saturate at the full
secret capacity $M = m N$. -/
theorem remThermoMutualInfo_eq_capacity_plateau {N m v t : ℝ}
    (hm0 : 0 ≤ m) (hmv : m ≤ v) (hv1 : v < 1)
    (ht1 : 1 / Real.sqrt (1 - m) ≤ t) (ht2 : t ≤ 1 / Real.sqrt (1 - v)) :
    remThermoMutualInfo N m v t = m * N ∧ remThermoMarginalEntropy N m t = m * N := by
  have hm1 : m < 1 := hmv.trans_lt hv1
  have h1m : 0 < 1 - m := sub_pos.mpr hm1
  have hsqrt_pos : 0 < Real.sqrt (1 - m) := Real.sqrt_pos.mpr h1m
  have h_one_le_thresh : 1 ≤ 1 / Real.sqrt (1 - m) := by
    rw [le_div_iff₀ hsqrt_pos, one_mul]
    exact Real.sqrt_le_one.mpr (by linarith)
  have h1t : 1 ≤ t := h_one_le_thresh.trans ht1
  have hS : remThermoMarginalEntropy N m t = m * N :=
    remThermoMarginalEntropy_eq_capacity hm0 hm1 ht1
  have hI : remThermoMutualInfo N m v t = m * N := by
    rw [remThermoMutualInfo_eq_marginal_of_le_threshold hm0 hv1 h1t ht2, hS]
  exact ⟨hI, hS⟩

/-- **High-temperature information vanishing (`1 / √h ≤ t`)**: when $m \ge 0$, $v \ge 0$, $h > 0$,
and $m + v + h = 1$, thermal noise destroys all correlation at $t \ge 1 / \sqrt{h}$, giving
$I(\sigma^m; \sigma^v) = 0$. -/
theorem remThermoMutualInfo_eq_zero_of_ge_inv_sqrt_hidden {N m v h t : ℝ}
    (hm : 0 ≤ m) (hv : 0 ≤ v) (hh : 0 < h) (hmvh : m + v + h = 1) (ht : 1 / Real.sqrt h ≤ t) :
    remThermoMutualInfo N m v t = 0 := by
  have hh_le_one : h ≤ 1 := by linarith
  have hsqrt_pos : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  have hsq : (Real.sqrt h) ^ 2 = h := Real.sq_sqrt hh.le
  have h_one_le_thresh : 1 ≤ 1 / Real.sqrt h := by
    rw [le_div_iff₀ hsqrt_pos, one_mul]
    exact Real.sqrt_le_one.mpr hh_le_one
  have ht1 : 1 ≤ t := h_one_le_thresh.trans ht
  have ht_pos : 0 < t := zero_lt_one.trans_le ht1
  have hinv_pos : 0 < t⁻¹ := inv_pos.mpr ht_pos
  rw [div_le_iff₀ hsqrt_pos] at ht
  have hinv : t⁻¹ ≤ Real.sqrt h := by
    have hmul : t⁻¹ * 1 ≤ t⁻¹ * (t * Real.sqrt h) :=
      mul_le_mul_of_nonneg_left ht hinv_pos.le
    rw [mul_one, ← mul_assoc, inv_mul_cancel₀ ht_pos.ne', one_mul] at hmul
    exact hmul
  have hinv_sq : t⁻¹ ^ 2 ≤ h := by
    calc
      t⁻¹ ^ 2 ≤ (Real.sqrt h) ^ 2 := by nlinarith [hsqrt_pos.le, hinv_pos.le]
      _ = h := hsq
  have hmv_le : m + v ≤ 1 - t⁻¹ ^ 2 := by linarith
  have hm_le : m ≤ 1 - t⁻¹ ^ 2 := by linarith
  have hv_le : v ≤ 1 - t⁻¹ ^ 2 := by linarith
  rw [remThermoMutualInfo_of_ge_one ht1, min_eq_left hm_le, min_eq_left hv_le, min_eq_left hmv_le]
  ring

/-! ### 3. Five-Region Ternary Phase Diagram (Regions A–E) -/

/-- The five phase regions `A`, `B`, `C`, `D`, and `E` of the ternary composition diagram
$(m, v, h)$ ($m + v + h = 1$) in the paramagnetic phase $t > 1$ of the Random-Energy Model. -/
inductive TernaryRegion : Type
  | A
  | B
  | C
  | D
  | E
  deriving DecidableEq, Repr

/-- Exhaustive case decomposition of `TernaryRegion` into the five regions `A`, `B`, `C`, `D`,
and `E`. -/
theorem TernaryRegion.eq_or_eq (r : TernaryRegion) :
    r = .A ∨ r = .B ∨ r = .C ∨ r = .D ∨ r = .E := by
  cases r <;> simp

/-- Membership of a composition $(m, v, h)$ and reduced temperature $t$ in one of the five
ternary phase regions `A`–`E` in the paramagnetic phase $t > 1$. -/
@[expose] def inTernaryRegion (r : TernaryRegion) (m v h t : ℝ) : Prop :=
  1 < t ∧ m + v + h = 1 ∧
    match r with
    | .A => t⁻¹ ^ 2 < h
    | .B => h ≤ t⁻¹ ^ 2 ∧ m ≤ 1 - t⁻¹ ^ 2 ∧ v ≤ 1 - t⁻¹ ^ 2
    | .C => 1 - t⁻¹ ^ 2 < v ∧ m ≤ 1 - t⁻¹ ^ 2
    | .D => 1 - t⁻¹ ^ 2 < m ∧ v ≤ 1 - t⁻¹ ^ 2
    | .E => 1 - t⁻¹ ^ 2 < m ∧ 1 - t⁻¹ ^ 2 < v

/-- Definitional unfolding of `inTernaryRegion`. -/
theorem inTernaryRegion_def (r : TernaryRegion) (m v h t : ℝ) :
    inTernaryRegion r m v h t =
      (1 < t ∧ m + v + h = 1 ∧
        match r with
        | .A => t⁻¹ ^ 2 < h
        | .B => h ≤ t⁻¹ ^ 2 ∧ m ≤ 1 - t⁻¹ ^ 2 ∧ v ≤ 1 - t⁻¹ ^ 2
        | .C => 1 - t⁻¹ ^ 2 < v ∧ m ≤ 1 - t⁻¹ ^ 2
        | .D => 1 - t⁻¹ ^ 2 < m ∧ v ≤ 1 - t⁻¹ ^ 2
        | .E => 1 - t⁻¹ ^ 2 < m ∧ 1 - t⁻¹ ^ 2 < v) := rfl

/-- Characterization of Region A (`t⁻¹ ^ 2 < h`). -/
@[simp, grind =]
theorem inTernaryRegion_A_iff (m v h t : ℝ) :
    inTernaryRegion .A m v h t ↔ 1 < t ∧ m + v + h = 1 ∧ t⁻¹ ^ 2 < h := Iff.rfl

/-- Characterization of Region B (`h ≤ t⁻¹ ^ 2`, `m ≤ 1 - t⁻¹ ^ 2`, `v ≤ 1 - t⁻¹ ^ 2`). -/
@[simp, grind =]
theorem inTernaryRegion_B_iff (m v h t : ℝ) :
    inTernaryRegion .B m v h t ↔
      1 < t ∧ m + v + h = 1 ∧ h ≤ t⁻¹ ^ 2 ∧ m ≤ 1 - t⁻¹ ^ 2 ∧ v ≤ 1 - t⁻¹ ^ 2 := Iff.rfl

/-- Characterization of Region C (`1 - t⁻¹ ^ 2 < v`, `m ≤ 1 - t⁻¹ ^ 2`). -/
@[simp, grind =]
theorem inTernaryRegion_C_iff (m v h t : ℝ) :
    inTernaryRegion .C m v h t ↔
      1 < t ∧ m + v + h = 1 ∧ 1 - t⁻¹ ^ 2 < v ∧ m ≤ 1 - t⁻¹ ^ 2 := Iff.rfl

/-- Characterization of Region D (`1 - t⁻¹ ^ 2 < m`, `v ≤ 1 - t⁻¹ ^ 2`). -/
@[simp, grind =]
theorem inTernaryRegion_D_iff (m v h t : ℝ) :
    inTernaryRegion .D m v h t ↔
      1 < t ∧ m + v + h = 1 ∧ 1 - t⁻¹ ^ 2 < m ∧ v ≤ 1 - t⁻¹ ^ 2 := Iff.rfl

/-- Characterization of Region E (`1 - t⁻¹ ^ 2 < m`, `1 - t⁻¹ ^ 2 < v`). -/
@[simp, grind =]
theorem inTernaryRegion_E_iff (m v h t : ℝ) :
    inTernaryRegion .E m v h t ↔
      1 < t ∧ m + v + h = 1 ∧ 1 - t⁻¹ ^ 2 < m ∧ 1 - t⁻¹ ^ 2 < v := Iff.rfl

/-- **Exhaustiveness of the five-region ternary partition**: every composition $(m, v, h)$ on
the hyperplane $m + v + h = 1$ at $t > 1$ lies in at least one of Regions A–E. -/
theorem exists_inTernaryRegion {m v h t : ℝ} (hmvh : m + v + h = 1) (ht : 1 < t) :
    ∃ r, inTernaryRegion r m v h t := by
  by_cases hh : t⁻¹ ^ 2 < h
  · exact ⟨.A, ht, hmvh, hh⟩
  · push Not at hh
    by_cases hm : 1 - t⁻¹ ^ 2 < m
    · by_cases hv : 1 - t⁻¹ ^ 2 < v
      · exact ⟨.E, ht, hmvh, hm, hv⟩
      · push Not at hv
        exact ⟨.D, ht, hmvh, hm, hv⟩
    · push Not at hm
      by_cases hv : 1 - t⁻¹ ^ 2 < v
      · exact ⟨.C, ht, hmvh, hv, hm⟩
      · push Not at hv
        exact ⟨.B, ht, hmvh, hh, hm, hv⟩

/-- **Mutual exclusivity of the five ternary regions**: on the non-negative simplex $m \ge 0$,
$v \ge 0$, a composition $(m, v, h)$ belongs to at most one region among A–E. -/
theorem inTernaryRegion_unique {r₁ r₂ : TernaryRegion} {m v h t : ℝ}
    (hm : 0 ≤ m) (hv : 0 ≤ v)
    (hr₁ : inTernaryRegion r₁ m v h t) (hr₂ : inTernaryRegion r₂ m v h t) :
    r₁ = r₂ := by
  cases r₁ <;> cases r₂ <;> simp only [inTernaryRegion_A_iff, inTernaryRegion_B_iff,
    inTernaryRegion_C_iff, inTernaryRegion_D_iff, inTernaryRegion_E_iff] at hr₁ hr₂ <;>
    first | rfl | linarith

/-- **Region A mutual information**: in Region A ($h > t^{-2}$), $I(\sigma^m; \sigma^v) = 0$. -/
theorem remThermoMutualInfo_regionA {N m v h t : ℝ}
    (hm : 0 ≤ m) (hv : 0 ≤ v) (hreg : inTernaryRegion .A m v h t) :
    remThermoMutualInfo N m v t = 0 := by
  obtain ⟨ht, hmvh, hh⟩ := (inTernaryRegion_A_iff m v h t).mp hreg
  have hmv : m + v ≤ 1 - t⁻¹ ^ 2 := by linarith
  have hm_le : m ≤ 1 - t⁻¹ ^ 2 := by linarith
  have hv_le : v ≤ 1 - t⁻¹ ^ 2 := by linarith
  rw [remThermoMutualInfo_of_ge_one ht.le, min_eq_left hm_le, min_eq_left hv_le, min_eq_left hmv]
  ring

/-- **Region B mutual information**: in Region B ($h \le t^{-2}$, $m, v \le 1 - t^{-2}$),
$I(\sigma^m; \sigma^v) = N (t^{-2} - h)$. -/
theorem remThermoMutualInfo_regionB {N m v h t : ℝ} (hreg : inTernaryRegion .B m v h t) :
    remThermoMutualInfo N m v t = N * (t⁻¹ ^ 2 - h) := by
  obtain ⟨ht, hmvh, hh, hm_le, hv_le⟩ := (inTernaryRegion_B_iff m v h t).mp hreg
  have hs_le_mv : 1 - t⁻¹ ^ 2 ≤ m + v := by linarith
  rw [remThermoMutualInfo_of_ge_one ht.le, min_eq_left hm_le, min_eq_left hv_le,
    min_eq_right hs_le_mv]
  have hmv : m + v = 1 - h := by linarith
  rw [hmv]
  ring

/-- **Region C mutual information**: in Region C ($v > 1 - t^{-2}$, $m \le 1 - t^{-2}$),
$I(\sigma^m; \sigma^v) = N m$. -/
theorem remThermoMutualInfo_regionC {N m v h t : ℝ}
    (hm : 0 ≤ m) (hreg : inTernaryRegion .C m v h t) :
    remThermoMutualInfo N m v t = N * m := by
  obtain ⟨ht, _, hv_gt, hm_le⟩ := (inTernaryRegion_C_iff m v h t).mp hreg
  have hs_le_mv : 1 - t⁻¹ ^ 2 ≤ m + v := by linarith
  rw [remThermoMutualInfo_of_ge_one ht.le, min_eq_left hm_le, min_eq_right hv_gt.le,
    min_eq_right hs_le_mv]
  ring

/-- **Region D mutual information**: in Region D ($m > 1 - t^{-2}$, $v \le 1 - t^{-2}$),
$I(\sigma^m; \sigma^v) = N v$. -/
theorem remThermoMutualInfo_regionD {N m v h t : ℝ}
    (hv : 0 ≤ v) (hreg : inTernaryRegion .D m v h t) :
    remThermoMutualInfo N m v t = N * v := by
  obtain ⟨ht, _, hm_gt, hv_le⟩ := (inTernaryRegion_D_iff m v h t).mp hreg
  have hs_le_mv : 1 - t⁻¹ ^ 2 ≤ m + v := by linarith
  rw [remThermoMutualInfo_of_ge_one ht.le, min_eq_right hm_gt.le, min_eq_left hv_le,
    min_eq_right hs_le_mv]
  ring

/-- **Region E mutual information**: in Region E ($m > 1 - t^{-2}$, $v > 1 - t^{-2}$),
$I(\sigma^m; \sigma^v) = N (1 - t^{-2})$. -/
theorem remThermoMutualInfo_regionE {N m v h t : ℝ} (hreg : inTernaryRegion .E m v h t) :
    remThermoMutualInfo N m v t = N * (1 - t⁻¹ ^ 2) := by
  obtain ⟨ht, _, hm_gt, hv_gt⟩ := (inTernaryRegion_E_iff m v h t).mp hreg
  have ht_pos : 0 < t := zero_lt_one.trans ht
  have hinv_pos : 0 < t⁻¹ := inv_pos.mpr ht_pos
  have hinv_lt : t⁻¹ < 1 := inv_lt_one_of_one_lt₀ ht
  have hs_pos : 0 < 1 - t⁻¹ ^ 2 := by nlinarith
  have hs_le_mv : 1 - t⁻¹ ^ 2 ≤ m + v := by linarith
  rw [remThermoMutualInfo_of_ge_one ht.le, min_eq_right hm_gt.le, min_eq_right hv_gt.le,
    min_eq_right hs_le_mv]
  ring

/-- **Disappearance of Region E for `t ≥ √2`**: when $h \ge 0$ and $t \ge \sqrt{2}$, no ternary
composition $(m, v, h)$ lies in Region E. -/
theorem not_inTernaryRegion_E_of_sqrt_two_le {m v h t : ℝ}
    (hh : 0 ≤ h) (ht : Real.sqrt 2 ≤ t) :
    ¬ inTernaryRegion .E m v h t := by
  intro hreg
  obtain ⟨_, hmvh, hm_gt, hv_gt⟩ := (inTernaryRegion_E_iff m v h t).mp hreg
  have hinv_le : t⁻¹ ^ 2 ≤ 1 / 2 := inv_sq_le_half_of_sqrt_two_le ht
  linarith

/-- **Non-emptiness of Region E for `1 < t < √2`**: strictly below $t = \sqrt{2}$ in the
paramagnetic phase, there exist strictly positive fractions $(m, v, h)$ in Region E. -/
theorem exists_inTernaryRegion_E_of_lt_sqrt_two {t : ℝ}
    (ht1 : 1 < t) (ht2 : t < Real.sqrt 2) :
    ∃ m v h, 0 < m ∧ 0 < v ∧ 0 < h ∧ inTernaryRegion .E m v h t := by
  have ht_pos : 0 < t := zero_lt_one.trans ht1
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hinv_pos : 0 < t⁻¹ := inv_pos.mpr ht_pos
  have hinv_lt_one : t⁻¹ < 1 := inv_lt_one_of_one_lt₀ ht1
  have hinv_gt_sqrt : (Real.sqrt 2)⁻¹ < t⁻¹ := inv_strictAnti₀ ht_pos ht2
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hinv_sq_gt : 1 / 2 < t⁻¹ ^ 2 := by
    calc
      1 / 2 = ((Real.sqrt 2)⁻¹) ^ 2 := by
        rw [inv_pow, hsq2]
        norm_num
      _ < t⁻¹ ^ 2 := by nlinarith [inv_nonneg.mpr hsqrt_pos.le]
  set s : ℝ := 1 - t⁻¹ ^ 2
  have hs_pos : 0 < s := by
    dsimp [s]
    nlinarith
  have hs_lt_half : s < 1 / 2 := by
    dsimp [s]
    linarith
  refine ⟨(s + 1 / 2) / 2, (s + 1 / 2) / 2, 1 / 2 - s, ?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith
  · rw [inTernaryRegion_E_iff]
    refine ⟨ht1, by ring, ?_, ?_⟩ <;> linarith

/-- **Full secret capacity across Regions A, B, and C**: in Regions A, B, and C, the secret
subsystem utilizes its full capacity $S(\sigma^m) = m N$. -/
theorem remThermoMarginalEntropy_eq_capacity_of_regionABC
    {r : TernaryRegion} {N m v h t : ℝ}
    (hr : r ∈ ([.A, .B, .C] : List TernaryRegion))
    (hv : 0 ≤ v)
    (hreg : inTernaryRegion r m v h t) :
    remThermoMarginalEntropy N m t = m * N := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · obtain ⟨ht, hmvh, hh⟩ := (inTernaryRegion_A_iff m v h t).mp hreg
    have hm_le : m ≤ 1 - t⁻¹ ^ 2 := by linarith [hv]
    rw [remThermoMarginalEntropy_def, ite_eq_left_iff.mpr (fun h' ↦ absurd ht.le h'),
      min_eq_left hm_le, mul_comm]
  · obtain ⟨ht, _, _, hm_le, _⟩ := (inTernaryRegion_B_iff m v h t).mp hreg
    rw [remThermoMarginalEntropy_def, ite_eq_left_iff.mpr (fun h' ↦ absurd ht.le h'),
      min_eq_left hm_le, mul_comm]
  · obtain ⟨ht, _, _, hm_le⟩ := (inTernaryRegion_C_iff m v h t).mp hreg
    rw [remThermoMarginalEntropy_def, ite_eq_left_iff.mpr (fun h' ↦ absurd ht.le h'),
      min_eq_left hm_le, mul_comm]

/-- **Absolute secrecy in Region A**: in Region A, the conditional entropy of the secret given
the visible shares equals its full entropy capacity $S(\sigma^m \mid \sigma^v) = m N$. -/
theorem remThermoSubCondEntropy_regionA {N m v h t : ℝ}
    (hm : 0 ≤ m) (hv : 0 ≤ v) (hreg : inTernaryRegion .A m v h t) :
    remThermoSubCondEntropy N m v t = m * N := by
  have hI : remThermoMutualInfo N m v t = 0 := remThermoMutualInfo_regionA hm hv hreg
  have hS : remThermoMarginalEntropy N m t = m * N :=
    remThermoMarginalEntropy_eq_capacity_of_regionABC (by simp) hv hreg
  rw [remThermoMutualInfo_eq_sub_cond] at hI
  linarith

/-- **Partial decoding in Region B**: in Region B, the conditional entropy of the secret given
the visible shares equals $S(\sigma^m \mid \sigma^v) = N (m + h - t^{-2})$. -/
theorem remThermoSubCondEntropy_regionB {N m v h t : ℝ} (hreg : inTernaryRegion .B m v h t) :
    remThermoSubCondEntropy N m v t = N * (m + h - t⁻¹ ^ 2) := by
  obtain ⟨ht, _, _, hm_le, _⟩ := (inTernaryRegion_B_iff m v h t).mp hreg
  have hI : remThermoMutualInfo N m v t = N * (t⁻¹ ^ 2 - h) := remThermoMutualInfo_regionB hreg
  have hS : remThermoMarginalEntropy N m t = m * N := by
    rw [remThermoMarginalEntropy_def, ite_eq_left_iff.mpr (fun h' ↦ absurd ht.le h'),
      min_eq_left hm_le, mul_comm]
  rw [remThermoMutualInfo_eq_sub_cond] at hI
  linarith

/-- **Perfect decoding in Region C**: in Region C, the conditional entropy of the secret given
the visible shares vanishes identically, $S(\sigma^m \mid \sigma^v) = 0$. -/
theorem remThermoSubCondEntropy_regionC {N m v h t : ℝ}
    (hm : 0 ≤ m) (hreg : inTernaryRegion .C m v h t) :
    remThermoSubCondEntropy N m v t = 0 := by
  obtain ⟨ht, _, _, hm_le⟩ := (inTernaryRegion_C_iff m v h t).mp hreg
  have hI : remThermoMutualInfo N m v t = N * m := remThermoMutualInfo_regionC hm hreg
  have hS : remThermoMarginalEntropy N m t = m * N := by
    rw [remThermoMarginalEntropy_def, ite_eq_left_iff.mpr (fun h' ↦ absurd ht.le h'),
      min_eq_left hm_le, mul_comm]
  rw [remThermoMutualInfo_eq_sub_cond] at hI
  linarith

end Papers.arxiv_2309_14047

end

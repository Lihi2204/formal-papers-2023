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
# Thermodynamic Threshold Secret Sharing in the Random-Energy Model

Thermodynamic-limit analysis of $(k, n)$ threshold secret sharing implemented by an $N$-spin
Random-Energy Model (REM) at reduced temperature $t = \beta_c / \beta$, where $M = m N$ spins
encode the secret $\sigma^m$ and the remaining $N - M = (1 - m) N$ spins are partitioned equally
into $n$ shares $(\tau_1, \dots, \tau_n)$, each of fractional size $(1 - m) / n$.

## Main declarations

* `Papers.arxiv_2309_14047.shareVisibleFraction`,
  `Papers.arxiv_2309_14047.shareHiddenFraction`,
  `Papers.arxiv_2309_14047.shareVisibleFraction_add_shareHiddenFraction`:
  visible and hidden system fractions $v(r) = r(1 - m)/n$ and $h(r) = (n - r)(1 - m)/n$
  associated with accessing $r$ of the $n$ shares.
* `Papers.arxiv_2309_14047.remShareMutualInfo`,
  `Papers.arxiv_2309_14047.remShareMutualInfo_mono`,
  `Papers.arxiv_2309_14047.remShareMutualInfo_eq_zero_of_le`,
  `Papers.arxiv_2309_14047.remShareMutualInfo_eq_marginal_of_ge`:
  thermodynamic-limit mutual information $I(\sigma^m; \tau^r)$ between the secret and $r$ shares,
  its monotonicity in the share count $r$, and sufficiency of $r = k - 1$ for secrecy and $r = k$
  for correctness.
* `Papers.arxiv_2309_14047.SatisfiesThermoSecrecy`,
  `Papers.arxiv_2309_14047.SatisfiesThermoCorrectness`,
  `Papers.arxiv_2309_14047.IsSecureThermoThresholdScheme`,
  `Papers.arxiv_2309_14047.thresholdTempLower`,
  `Papers.arxiv_2309_14047.thresholdTempUpper`,
  `Papers.arxiv_2309_14047.one_lt_thresholdTempLower`,
  `Papers.arxiv_2309_14047.one_lt_thresholdTempUpper`,
  `Papers.arxiv_2309_14047.satisfiesThermoSecrecy_iff_of_one_lt`,
  `Papers.arxiv_2309_14047.satisfiesThermoCorrectness_iff_of_one_lt`,
  `Papers.arxiv_2309_14047.isSecureThermoThresholdScheme_iff`:
  thermodynamic $(k, n)$ threshold secrecy and correctness predicates and their characterization
  by the reduced-temperature window $t^-(m) \le t \le t^+(m)$.
* `Papers.arxiv_2309_14047.thresholdTempLower_le_thresholdTempUpper_iff`,
  `Papers.arxiv_2309_14047.exists_secure_temp_of_lt_inv_succ`,
  `Papers.arxiv_2309_14047.not_isSecureThermoThresholdScheme_of_gt_inv_succ`,
  `Papers.arxiv_2309_14047.remThermoMarginalEntropy_eq_secret_capacity_of_secure`,
  `Papers.arxiv_2309_14047.remThermoMarginalEntropy_eq_share_capacity_of_secure`,
  `Papers.arxiv_2309_14047.secret_entropy_le_share_entropy_of_secure`,
  `Papers.arxiv_2309_14047.secret_entropy_eq_share_entropy_iff_of_secure`:
  phase-diagram existence criterion $m \le 1 / (n + 1)$, impossibility above $1 / (n + 1)$,
  and physical-limit entropy saturation $S(\sigma^m) = M$ and $S(\tau_i) = (N - M) / n$ in the
  secure regime.
* `Papers.arxiv_2309_14047.optimalSecretFraction`,
  `Papers.arxiv_2309_14047.optimalReducedTemp`,
  `Papers.arxiv_2309_14047.thresholdTempLower_optimalSecretFraction`,
  `Papers.arxiv_2309_14047.thresholdTempUpper_optimalSecretFraction`,
  `Papers.arxiv_2309_14047.isSecureThermoThresholdScheme_optimal`,
  `Papers.arxiv_2309_14047.optimal_entropies_eq_physical_limit`,
  `Papers.arxiv_2309_14047.optimal_point_unique`,
  `Papers.arxiv_2309_14047.pareto_frontier_collapse`:
  existence and uniqueness of the optimal encoding point $(m^*, t^*) = (1 / (n + 1),
  1 / \sqrt{1 - k / (n + 1)})$ and collapse of the thermodynamic secrecy-recoverability
  tradeoff frontier to the ideal point $(0, M)$.

## Source correspondence

In `main.tex` (`arXiv:2309.14047v1`):
* Lines 216–218 & Figure `\ref{fig:kn}`(a): `shareVisibleFraction`, `shareHiddenFraction`,
  `shareVisibleFraction_add_shareHiddenFraction`.
* Equation (9) (`\label{eq:secrecy}`, lines 221–223), Equation (10) (`\label{eq:t-}`,
  lines 227–229), and Footnote 5 (`Note5`, lines 225, 659–666):
  `remShareMutualInfo`, `SatisfiesThermoSecrecy`, `thresholdTempLower`,
  `remShareMutualInfo_eq_zero_of_le`, `one_lt_thresholdTempLower`,
  `satisfiesThermoSecrecy_iff_of_one_lt`.
* Equation (11) (`\label{eq:correctness}`, lines 233–235), Equation (12) (`\label{eq:t+}`,
  lines 239–241), and Footnote 6 (`Note6`, lines 237, 667–674):
  `SatisfiesThermoCorrectness`, `IsSecureThermoThresholdScheme`, `thresholdTempUpper`,
  `remShareMutualInfo_eq_marginal_of_ge`, `one_lt_thresholdTempUpper`,
  `satisfiesThermoCorrectness_iff_of_one_lt`, `isSecureThermoThresholdScheme_iff`.
* Lines 243–247 & Figure `\ref{fig:kn}`(b)–(c):
  `thresholdTempLower_le_thresholdTempUpper_iff`, `exists_secure_temp_of_lt_inv_succ`,
  `not_isSecureThermoThresholdScheme_of_gt_inv_succ`,
  `remThermoMarginalEntropy_eq_secret_capacity_of_secure`,
  `remThermoMarginalEntropy_eq_share_capacity_of_secure`,
  `secret_entropy_le_share_entropy_of_secure`,
  `secret_entropy_eq_share_entropy_iff_of_secure`.
* Equation (13) (lines 248–252) & line 284:
  `optimalSecretFraction`, `optimalReducedTemp`, `thresholdTempLower_optimalSecretFraction`,
  `thresholdTempUpper_optimalSecretFraction`, `isSecureThermoThresholdScheme_optimal`,
  `optimal_entropies_eq_physical_limit`, `optimal_point_unique`, `pareto_frontier_collapse`.

## Formalization Notes

None.
-/

public section

open Real

namespace Papers.arxiv_2309_14047

/-! ### 1. Share Partition Fractions and Thermodynamic Threshold Requirements -/

/-- Fraction $v(r) = r (1 - m) / n$ of the total $N$-spin system occupied by $r$ out of $n$
equal shares when the secret occupies fraction $m$. -/
@[expose] noncomputable def shareVisibleFraction (m : ℝ) (n r : ℕ) : ℝ :=
  (r : ℝ) * (1 - m) / (n : ℝ)

/-- Definitional unfolding of `shareVisibleFraction`. -/
theorem shareVisibleFraction_def (m : ℝ) (n r : ℕ) :
    shareVisibleFraction m n r = (r : ℝ) * (1 - m) / (n : ℝ) := rfl

@[simp, grind =]
theorem shareVisibleFraction_zero (m : ℝ) (n : ℕ) :
    shareVisibleFraction m n 0 = 0 := by
  simp [shareVisibleFraction_def]

@[simp, grind =]
theorem shareVisibleFraction_one (m : ℝ) (n : ℕ) :
    shareVisibleFraction m n 1 = (1 - m) / (n : ℝ) := by
  simp [shareVisibleFraction_def]

/-- Fraction $h(r) = (n - r)(1 - m) / n$ of the total $N$-spin system occupied by the remaining
$n - r$ hidden shares when $r$ out of $n$ shares are visible and the secret has fraction $m$. -/
@[expose] noncomputable def shareHiddenFraction (m : ℝ) (n r : ℕ) : ℝ :=
  ((n - r : ℕ) : ℝ) * (1 - m) / (n : ℝ)

/-- Definitional unfolding of `shareHiddenFraction`. -/
theorem shareHiddenFraction_def (m : ℝ) (n r : ℕ) :
    shareHiddenFraction m n r = ((n - r : ℕ) : ℝ) * (1 - m) / (n : ℝ) := rfl

@[simp, grind =]
theorem shareHiddenFraction_self (m : ℝ) (n : ℕ) :
    shareHiddenFraction m n n = 0 := by
  simp [shareHiddenFraction_def]

/-- **Ternary fraction conservation**: for $r \le n$ and $n > 0$, the secret fraction $m$,
visible share fraction $v(r)$, and hidden share fraction $h(r)$ sum to $1$. -/
theorem shareVisibleFraction_add_shareHiddenFraction
    {n r : ℕ} (hr : r ≤ n) (hn : 0 < n) (m : ℝ) :
    m + shareVisibleFraction m n r + shareHiddenFraction m n r = 1 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [shareVisibleFraction_def, shareHiddenFraction_def, Nat.cast_sub hr]
  field_simp [hn_ne]
  ring

private lemma shareVisibleFraction_nonneg {m : ℝ} (hm : m ≤ 1) (n r : ℕ) :
    0 ≤ shareVisibleFraction m n r := by
  rw [shareVisibleFraction_def]
  have h1m : 0 ≤ 1 - m := sub_nonneg.mpr hm
  positivity

private lemma shareVisibleFraction_pos {m : ℝ} (hm : m < 1) {n r : ℕ} (hn : 0 < n) (hr : 0 < r) :
    0 < shareVisibleFraction m n r := by
  rw [shareVisibleFraction_def]
  have h1m : 0 < 1 - m := sub_pos.mpr hm
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  positivity

private lemma shareVisibleFraction_mono {m : ℝ} (hm : m ≤ 1) (n : ℕ) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    shareVisibleFraction m n r₁ ≤ shareVisibleFraction m n r₂ := by
  rw [shareVisibleFraction_def, shareVisibleFraction_def]
  have h1m : 0 ≤ 1 - m := sub_nonneg.mpr hm
  have hr' : (r₁ : ℝ) ≤ (r₂ : ℝ) := Nat.cast_le.mpr hr
  gcongr

/-- Thermodynamic-limit mutual information $I(\sigma^m; \tau^r)$ between an $M$-spin secret of
fraction $m$ and $r$ visible shares out of $n$ in an $N$-spin Random-Energy Model at reduced
temperature $t$: $N [\min(m, 1 - t^{-2}) + \min(v(r), 1 - t^{-2}) - \min(m + v(r), 1 - t^{-2})]$
for $t \ge 1$ and $0$ for $t < 1$. -/
@[expose] noncomputable def remShareMutualInfo (N m t : ℝ) (n r : ℕ) : ℝ :=
  if 1 ≤ t then
    N * (min m (1 - t⁻¹ ^ 2) + min (shareVisibleFraction m n r) (1 - t⁻¹ ^ 2) -
      min (m + shareVisibleFraction m n r) (1 - t⁻¹ ^ 2))
  else 0

/-- Definitional unfolding of `remShareMutualInfo`. -/
theorem remShareMutualInfo_def (N m t : ℝ) (n r : ℕ) :
    remShareMutualInfo N m t n r =
      if 1 ≤ t then
        N * (min m (1 - t⁻¹ ^ 2) + min (shareVisibleFraction m n r) (1 - t⁻¹ ^ 2) -
          min (m + shareVisibleFraction m n r) (1 - t⁻¹ ^ 2))
      else 0 := rfl

@[grind =]
theorem remShareMutualInfo_of_ge_one {N m t : ℝ} (ht : 1 ≤ t) (n r : ℕ) :
    remShareMutualInfo N m t n r =
      N * (min m (1 - t⁻¹ ^ 2) + min (shareVisibleFraction m n r) (1 - t⁻¹ ^ 2) -
        min (m + shareVisibleFraction m n r) (1 - t⁻¹ ^ 2)) := by
  rw [remShareMutualInfo_def, ite_eq_left_iff]
  intro h
  exact absurd ht h

@[grind =]
theorem remShareMutualInfo_of_lt_one {N m t : ℝ} (ht : t < 1) (n r : ℕ) :
    remShareMutualInfo N m t n r = 0 := by
  rw [remShareMutualInfo_def, ite_eq_right_iff]
  intro h
  exact absurd h (not_le.mpr ht)

@[simp, grind =]
theorem remShareMutualInfo_zero_shares (N m t : ℝ) (n : ℕ) :
    remShareMutualInfo N m t n 0 = 0 := by
  by_cases ht : 1 ≤ t
  · rw [remShareMutualInfo_of_ge_one ht, shareVisibleFraction_zero]
    have hs : 0 ≤ 1 - t⁻¹ ^ 2 := by
      have hinv : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht
      nlinarith [inv_nonneg.mpr (zero_le_one.trans ht)]
    rw [min_eq_left hs, add_zero, add_zero, sub_self, mul_zero]
  · push Not at ht
    rw [remShareMutualInfo_of_lt_one ht]

/-- **Secrecy condition for a $(k, n)$ threshold scheme**: fewer than $k$ shares leak zero
thermodynamic-limit mutual information about the secret, $I(\sigma^m; \tau^{k-1}) = 0$. -/
def SatisfiesThermoSecrecy (N m t : ℝ) (k n : ℕ) : Prop :=
  remShareMutualInfo N m t n (k - 1) = 0

/-- Definitional unfolding of `SatisfiesThermoSecrecy`. -/
theorem satisfiesThermoSecrecy_def (N m t : ℝ) (k n : ℕ) :
    SatisfiesThermoSecrecy N m t k n ↔ remShareMutualInfo N m t n (k - 1) = 0 := Iff.rfl

/-- **Correctness condition for a $(k, n)$ threshold scheme**: $k$ shares recover the full
thermodynamic-limit entropy of the secret, $I(\sigma^m; \tau^k) = S(\sigma^m)$. -/
def SatisfiesThermoCorrectness (N m t : ℝ) (k n : ℕ) : Prop :=
  remShareMutualInfo N m t n k = remThermoMarginalEntropy N m t

/-- Definitional unfolding of `SatisfiesThermoCorrectness`. -/
theorem satisfiesThermoCorrectness_def (N m t : ℝ) (k n : ℕ) :
    SatisfiesThermoCorrectness N m t k n ↔
      remShareMutualInfo N m t n k = remThermoMarginalEntropy N m t := Iff.rfl

/-- **Secure $(k, n)$ thermodynamic threshold secret-sharing scheme**: in the paramagnetic phase
$t > 1$, the REM satisfies both secrecy $I(\sigma^m; \tau^{k-1}) = 0$ and correctness
$I(\sigma^m; \tau^k) = S(\sigma^m)$. -/
def IsSecureThermoThresholdScheme (N m t : ℝ) (k n : ℕ) : Prop :=
  1 < t ∧ SatisfiesThermoSecrecy N m t k n ∧ SatisfiesThermoCorrectness N m t k n

/-- Definitional unfolding of `IsSecureThermoThresholdScheme`. -/
theorem isSecureThermoThresholdScheme_def (N m t : ℝ) (k n : ℕ) :
    IsSecureThermoThresholdScheme N m t k n ↔
      1 < t ∧ SatisfiesThermoSecrecy N m t k n ∧ SatisfiesThermoCorrectness N m t k n := Iff.rfl

private lemma min_submodular_nonneg {m v s : ℝ} (hm : 0 ≤ m) (hv : 0 ≤ v) (hs : 0 ≤ s) :
    0 ≤ min m s + min v s - min (m + v) s := by
  by_cases hmv : m + v ≤ s
  · have hm' : m ≤ s := by linarith
    have hv' : v ≤ s := by linarith
    rw [min_eq_left hm', min_eq_left hv', min_eq_left hmv]
    linarith
  · push Not at hmv
    rw [min_eq_right hmv.le]
    by_cases hm' : m ≤ s
    · rw [min_eq_left hm']
      by_cases hv' : v ≤ s
      · rw [min_eq_left hv']
        linarith
      · push Not at hv'
        rw [min_eq_right hv'.le]
        linarith
    · push Not at hm'
      rw [min_eq_right hm'.le]
      have hv_min : 0 ≤ min v s := le_min hv hs
      linarith

private lemma min_submodular_mono {m s v₁ v₂ : ℝ} (hm : 0 ≤ m) (hv : v₁ ≤ v₂) :
    min m s + min v₁ s - min (m + v₁) s ≤ min m s + min v₂ s - min (m + v₂) s := by
  suffices h : min v₁ s + min (m + v₂) s ≤ min v₂ s + min (m + v₁) s by linarith
  by_cases hv₂ : v₂ ≤ s
  · have hv₁ : v₁ ≤ s := hv.trans hv₂
    rw [min_eq_left hv₁, min_eq_left hv₂]
    by_cases hmv₂ : m + v₂ ≤ s
    · have hmv₁ : m + v₁ ≤ s := by linarith
      rw [min_eq_left hmv₂, min_eq_left hmv₁]
      linarith
    · push Not at hmv₂
      rw [min_eq_right hmv₂.le]
      by_cases hmv₁ : m + v₁ ≤ s
      · rw [min_eq_left hmv₁]
        linarith
      · push Not at hmv₁
        rw [min_eq_right hmv₁.le]
        linarith
  · push Not at hv₂
    have hmv₂ : s ≤ m + v₂ := by linarith
    rw [min_eq_right hv₂.le, min_eq_right hmv₂]
    by_cases hv₁ : v₁ ≤ s
    · rw [min_eq_left hv₁]
      by_cases hmv₁ : m + v₁ ≤ s
      · rw [min_eq_left hmv₁]
        linarith
      · push Not at hmv₁
        rw [min_eq_right hmv₁.le]
        linarith
    · push Not at hv₁
      have hmv₁ : s ≤ m + v₁ := by linarith
      rw [min_eq_right hv₁.le, min_eq_right hmv₁]

private lemma remShareMutualInfo_nonneg {N m t : ℝ} (hN : 0 ≤ N) (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (n r : ℕ) : 0 ≤ remShareMutualInfo N m t n r := by
  by_cases ht : 1 ≤ t
  · rw [remShareMutualInfo_of_ge_one ht]
    have hs : 0 ≤ 1 - t⁻¹ ^ 2 := by
      have hinv : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht
      nlinarith [inv_nonneg.mpr (zero_le_one.trans ht)]
    exact mul_nonneg hN (min_submodular_nonneg hm0 (shareVisibleFraction_nonneg hm1 n r) hs)
  · push Not at ht
    rw [remShareMutualInfo_of_lt_one ht]

private lemma remShareMutualInfo_le_marginal {N m t : ℝ} (hN : 0 ≤ N) (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (n r : ℕ) : remShareMutualInfo N m t n r ≤ remThermoMarginalEntropy N m t := by
  by_cases ht : 1 ≤ t
  · rw [remShareMutualInfo_of_ge_one ht, remThermoMarginalEntropy_def,
      ite_eq_left_iff.mpr (fun h ↦ absurd ht h)]
    refine mul_le_mul_of_nonneg_left ?_ hN
    have hv : 0 ≤ shareVisibleFraction m n r := shareVisibleFraction_nonneg hm1 n r
    have hmin : min (shareVisibleFraction m n r) (1 - t⁻¹ ^ 2) ≤
        min (m + shareVisibleFraction m n r) (1 - t⁻¹ ^ 2) :=
      min_le_min_right _ (le_add_of_nonneg_left hm0)
    linarith
  · push Not at ht
    rw [remShareMutualInfo_of_lt_one ht, remThermoMarginalEntropy_of_lt_one ht]

/-- **Data-processing monotonicity in share count**: for $N \ge 0$, $0 \le m \le 1$, and
$r_1 \le r_2$, accessing more shares cannot decrease the thermodynamic-limit mutual information
with the secret: $I(\sigma^m; \tau^{r_1}) \le I(\sigma^m; \tau^{r_2})$. -/
theorem remShareMutualInfo_mono {N m t : ℝ} (hN : 0 ≤ N) (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (n : ℕ) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    remShareMutualInfo N m t n r₁ ≤ remShareMutualInfo N m t n r₂ := by
  by_cases ht : 1 ≤ t
  · rw [remShareMutualInfo_of_ge_one ht, remShareMutualInfo_of_ge_one ht]
    refine mul_le_mul_of_nonneg_left ?_ hN
    exact min_submodular_mono hm0 (shareVisibleFraction_mono hm1 n hr)
  · push Not at ht
    rw [remShareMutualInfo_of_lt_one ht, remShareMutualInfo_of_lt_one ht]

/-- **Subthreshold secrecy sufficiency**: if $k - 1$ shares leak zero information about the
secret, then any $r \le k - 1$ shares also leak zero information: $I(\sigma^m; \tau^r) = 0$. -/
theorem remShareMutualInfo_eq_zero_of_le {N m t : ℝ} {k n r : ℕ}
    (hN : 0 ≤ N) (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (hsec : SatisfiesThermoSecrecy N m t k n) (hr : r ≤ k - 1) :
    remShareMutualInfo N m t n r = 0 := by
  apply le_antisymm _ (remShareMutualInfo_nonneg hN hm0 hm1 n r)
  calc
    remShareMutualInfo N m t n r ≤ remShareMutualInfo N m t n (k - 1) :=
      remShareMutualInfo_mono hN hm0 hm1 n hr
    _ = 0 := hsec

/-- **Superthreshold correctness sufficiency**: if $k$ shares recover the full entropy of the
secret, then any $r \ge k$ shares also recover $S(\sigma^m)$. -/
theorem remShareMutualInfo_eq_marginal_of_ge {N m t : ℝ} {k n r : ℕ}
    (hN : 0 ≤ N) (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (hcorr : SatisfiesThermoCorrectness N m t k n) (hk : k ≤ r) :
    remShareMutualInfo N m t n r = remThermoMarginalEntropy N m t := by
  apply le_antisymm (remShareMutualInfo_le_marginal hN hm0 hm1 n r)
  calc
    remThermoMarginalEntropy N m t = remShareMutualInfo N m t n k := hcorr.symm
    _ ≤ remShareMutualInfo N m t n r := remShareMutualInfo_mono hN hm0 hm1 n hk

/-! ### 2. Lower and Upper Temperature Thresholds $t^-(m)$ and $t^+(m)$ -/

/-- Secrecy reduced-temperature lower bound
$t^-(m) = 1 / \sqrt{(1 - m)(1 - (k - 1)/n)}$ for a $(k, n)$ threshold scheme with secret
fraction $m$. -/
@[expose] noncomputable def thresholdTempLower (m : ℝ) (k n : ℕ) : ℝ :=
  1 / Real.sqrt ((1 - m) * (1 - ((k - 1 : ℕ) : ℝ) / (n : ℝ)))

/-- Definitional unfolding of `thresholdTempLower`. -/
theorem thresholdTempLower_def (m : ℝ) (k n : ℕ) :
    thresholdTempLower m k n = 1 / Real.sqrt ((1 - m) * (1 - ((k - 1 : ℕ) : ℝ) / (n : ℝ))) := rfl

/-- Correctness reduced-temperature upper bound
$t^+(m) = 1 / \sqrt{1 - k(1 - m)/n}$ for a $(k, n)$ threshold scheme with secret
fraction $m$. -/
@[expose] noncomputable def thresholdTempUpper (m : ℝ) (k n : ℕ) : ℝ :=
  1 / Real.sqrt (1 - (k : ℝ) * (1 - m) / (n : ℝ))

/-- Definitional unfolding of `thresholdTempUpper`. -/
theorem thresholdTempUpper_def (m : ℝ) (k n : ℕ) :
    thresholdTempUpper m k n = 1 / Real.sqrt (1 - (k : ℝ) * (1 - m) / (n : ℝ)) := rfl

private lemma thresholdTempLower_radicand_eq (m : ℝ) {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (1 - m) * (1 - ((k - 1 : ℕ) : ℝ) / (n : ℝ)) = 1 - m - shareVisibleFraction m n (k - 1) := by
  have hn : 0 < n := by omega
  have hkr : k - 1 ≤ n := by omega
  have hsum := shareVisibleFraction_add_shareHiddenFraction hkr hn m
  rw [shareHiddenFraction_def, Nat.cast_sub hkr] at hsum
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h1 : ((n : ℝ) - ((k - 1 : ℕ) : ℝ)) * (1 - m) / (n : ℝ) =
      (1 - m) * (1 - ((k - 1 : ℕ) : ℝ) / (n : ℝ)) := by
    field_simp [hn_ne]
  linarith

private lemma thresholdTempLower_radicand_bounds {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    0 < (1 - m) * (1 - ((k - 1 : ℕ) : ℝ) / (n : ℝ)) ∧
      (1 - m) * (1 - ((k - 1 : ℕ) : ℝ) / (n : ℝ)) < 1 := by
  have hn : 0 < n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1m_pos : 0 < 1 - m := sub_pos.mpr hm1
  have h1m_lt : 1 - m < 1 := by linarith
  have hk_lt : ((k - 1 : ℕ) : ℝ) < (n : ℝ) := Nat.cast_lt.mpr (by omega)
  have hdiv_nonneg : 0 ≤ ((k - 1 : ℕ) : ℝ) / (n : ℝ) := by positivity
  have hdiv_lt : ((k - 1 : ℕ) : ℝ) / (n : ℝ) < 1 := (div_lt_one hn_pos).mpr hk_lt
  have hfac_pos : 0 < 1 - ((k - 1 : ℕ) : ℝ) / (n : ℝ) := sub_pos.mpr hdiv_lt
  have hfac_le : 1 - ((k - 1 : ℕ) : ℝ) / (n : ℝ) ≤ 1 := by linarith
  refine ⟨mul_pos h1m_pos hfac_pos, ?_⟩
  nlinarith

private lemma thresholdTempUpper_radicand_bounds {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    0 < 1 - (k : ℝ) * (1 - m) / (n : ℝ) ∧ 1 - (k : ℝ) * (1 - m) / (n : ℝ) < 1 := by
  have hn : 0 < n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_le : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hkn
  have h1m_pos : 0 < 1 - m := sub_pos.mpr hm1
  have hdiv_pos : 0 < (k : ℝ) * (1 - m) / (n : ℝ) := by positivity
  have hdiv_le : (k : ℝ) * (1 - m) / (n : ℝ) ≤ 1 - m := by
    rw [div_le_iff₀ hn_pos]
    nlinarith
  have hdiv_lt_one : (k : ℝ) * (1 - m) / (n : ℝ) < 1 := by
    calc (k : ℝ) * (1 - m) / (n : ℝ) ≤ 1 - m := hdiv_le
      _ < 1 := sub_lt_self 1 hm0
  exact ⟨sub_pos.mpr hdiv_lt_one, sub_lt_self _ hdiv_pos⟩

/-- For $0 < m < 1$ and $1 \le k \le n$, the secrecy lower temperature bound strictly exceeds
the critical temperature: $1 < t^-(m)$. -/
theorem one_lt_thresholdTempLower {m : ℝ} {k n : ℕ}
    (hm0 : 0 < m) (hm1 : m < 1) (hk : 1 ≤ k) (hkn : k ≤ n) :
    1 < thresholdTempLower m k n := by
  obtain ⟨hpos, hlt⟩ := thresholdTempLower_radicand_bounds hm0 hm1 hk hkn
  rw [thresholdTempLower_def, one_lt_div (Real.sqrt_pos.mpr hpos), Real.sqrt_lt' zero_lt_one]
  simpa using hlt

/-- For $0 < m < 1$ and $1 \le k \le n$, the correctness upper temperature bound strictly exceeds
the critical temperature: $1 < t^+(m)$. -/
theorem one_lt_thresholdTempUpper {m : ℝ} {k n : ℕ}
    (hm0 : 0 < m) (hm1 : m < 1) (hk : 1 ≤ k) (hkn : k ≤ n) :
    1 < thresholdTempUpper m k n := by
  obtain ⟨hpos, hlt⟩ := thresholdTempUpper_radicand_bounds hm0 hm1 hk hkn
  rw [thresholdTempUpper_def, one_lt_div (Real.sqrt_pos.mpr hpos), Real.sqrt_lt' zero_lt_one]
  simpa using hlt

private lemma inv_sq_le_iff_le_inv_sqrt {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    a ≤ t⁻¹ ^ 2 ↔ t ≤ 1 / Real.sqrt a := by
  have hsqrt_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hinv_pos : 0 < t⁻¹ := inv_pos.mpr ht
  have hsq : (Real.sqrt a) ^ 2 = a := Real.sq_sqrt ha.le
  rw [le_div_iff₀ hsqrt_pos]
  constructor
  · intro h
    have h1 : Real.sqrt a ≤ t⁻¹ := by nlinarith
    have hmul : t * Real.sqrt a ≤ t * t⁻¹ := mul_le_mul_of_nonneg_left h1 ht.le
    rwa [mul_inv_cancel₀ ht.ne'] at hmul
  · intro h
    have h1 : Real.sqrt a ≤ t⁻¹ := by
      have hmul : (t * Real.sqrt a) * t⁻¹ ≤ 1 * t⁻¹ :=
        mul_le_mul_of_nonneg_right h hinv_pos.le
      rwa [mul_comm t _, mul_assoc, mul_inv_cancel₀ ht.ne', mul_one, one_mul] at hmul
    nlinarith

private lemma le_inv_sq_iff_inv_sqrt_le {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    t⁻¹ ^ 2 ≤ a ↔ 1 / Real.sqrt a ≤ t := by
  have hsqrt_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hinv_pos : 0 < t⁻¹ := inv_pos.mpr ht
  have hsq : (Real.sqrt a) ^ 2 = a := Real.sq_sqrt ha.le
  rw [div_le_iff₀ hsqrt_pos]
  constructor
  · intro h
    have h1 : t⁻¹ ≤ Real.sqrt a := by nlinarith
    have hmul : t * t⁻¹ ≤ t * Real.sqrt a := mul_le_mul_of_nonneg_left h1 ht.le
    rwa [mul_inv_cancel₀ ht.ne'] at hmul
  · intro h
    have h1 : t⁻¹ ≤ Real.sqrt a := by
      have hmul : t⁻¹ * 1 ≤ t⁻¹ * (t * Real.sqrt a) :=
        mul_le_mul_of_nonneg_left h hinv_pos.le
      rwa [mul_one, ← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul] at hmul
    nlinarith

/-- **Thermodynamic secrecy threshold**: for $N > 0$, $0 < m < 1$, $2 \le k \le n$, and $t > 1$,
secrecy $I(\sigma^m; \tau^{k-1}) = 0$ holds if and only if $t^-(m) \le t$. -/
theorem satisfiesThermoSecrecy_iff_of_one_lt {N m t : ℝ} {k n : ℕ}
    (hN : 0 < N) (hm0 : 0 < m) (hm1 : m < 1) (hk : 2 ≤ k) (hkn : k ≤ n) (ht : 1 < t) :
    SatisfiesThermoSecrecy N m t k n ↔ thresholdTempLower m k n ≤ t := by
  have hn : 0 < n := by omega
  have hv_pos : 0 < shareVisibleFraction m n (k - 1) :=
    shareVisibleFraction_pos hm1 hn (by omega)
  have hs_pos : 0 < 1 - t⁻¹ ^ 2 := by
    have hinv_pos : 0 < t⁻¹ := inv_pos.mpr (zero_lt_one.trans ht)
    have hinv_lt : t⁻¹ < 1 := inv_lt_one_of_one_lt₀ ht
    nlinarith
  set v := shareVisibleFraction m n (k - 1)
  set s := 1 - t⁻¹ ^ 2
  have hmin_iff : min m s + min v s - min (m + v) s = 0 ↔ m + v ≤ s := by
    constructor
    · intro heq
      by_contra hlt
      push Not at hlt
      rw [min_eq_right hlt.le] at heq
      by_cases hm_le : m ≤ s
      · rw [min_eq_left hm_le] at heq
        by_cases hv_le : v ≤ s
        · rw [min_eq_left hv_le] at heq
          linarith
        · push Not at hv_le
          rw [min_eq_right hv_le.le] at heq
          linarith
      · push Not at hm_le
        rw [min_eq_right hm_le.le] at heq
        have hv_min : 0 < min v s := lt_min hv_pos hs_pos
        linarith
    · intro hle
      have hm_le : m ≤ s := by linarith
      have hv_le : v ≤ s := by linarith
      rw [min_eq_left hm_le, min_eq_left hv_le, min_eq_left hle]
      linarith
  have hrad := thresholdTempLower_radicand_eq m (by omega : 1 ≤ k) hkn
  obtain ⟨hrad_pos, _⟩ := thresholdTempLower_radicand_bounds hm0 hm1 (by omega : 1 ≤ k) hkn
  rw [satisfiesThermoSecrecy_def, remShareMutualInfo_of_ge_one ht.le, mul_eq_zero,
    or_iff_right hN.ne', hmin_iff]
  have hle_iff : m + v ≤ s ↔ t⁻¹ ^ 2 ≤ (1 - m) * (1 - ((k - 1 : ℕ) : ℝ) / (n : ℝ)) := by
    rw [hrad]
    dsimp only [s, v]
    constructor <;> intro h <;> linarith
  rw [hle_iff, le_inv_sq_iff_inv_sqrt_le hrad_pos (zero_lt_one.trans ht), thresholdTempLower_def]

/-- **Thermodynamic correctness threshold**: for $N > 0$, $0 < m < 1$, $1 \le k \le n$, and
$t > 1$, correctness $I(\sigma^m; \tau^k) = S(\sigma^m)$ holds if and only if $t \le t^+(m)$. -/
theorem satisfiesThermoCorrectness_iff_of_one_lt {N m t : ℝ} {k n : ℕ}
    (hN : 0 < N) (hm0 : 0 < m) (hm1 : m < 1) (hk : 1 ≤ k) (hkn : k ≤ n) (ht : 1 < t) :
    SatisfiesThermoCorrectness N m t k n ↔ t ≤ thresholdTempUpper m k n := by
  have hn : 0 < n := by omega
  have hv_pos : 0 < shareVisibleFraction m n k :=
    shareVisibleFraction_pos hm1 hn (by omega)
  set v := shareVisibleFraction m n k
  set s := 1 - t⁻¹ ^ 2
  have hmin_iff : min m s + min v s - min (m + v) s = min m s ↔ s ≤ v := by
    constructor
    · intro heq
      by_contra hlt
      push Not at hlt
      rw [min_eq_left hlt.le] at heq
      have hv_lt_mv : v < m + v := by linarith
      have hv_lt_min : v < min (m + v) s := lt_min hv_lt_mv hlt
      linarith
    · intro hle
      have hle' : s ≤ m + v := by linarith
      rw [min_eq_right hle, min_eq_right hle']
      ring
  obtain ⟨hrad_pos, _⟩ := thresholdTempUpper_radicand_bounds hm0 hm1 hk hkn
  rw [satisfiesThermoCorrectness_def, remShareMutualInfo_of_ge_one ht.le,
    remThermoMarginalEntropy_def, ite_eq_left_iff.mpr (fun h ↦ absurd ht.le h),
    mul_eq_mul_left_iff, or_iff_left hN.ne', hmin_iff]
  have hle_iff : s ≤ v ↔ 1 - (k : ℝ) * (1 - m) / (n : ℝ) ≤ t⁻¹ ^ 2 := by
    dsimp only [s, v]
    rw [shareVisibleFraction_def]
    constructor <;> intro h <;> linarith
  rw [hle_iff, inv_sq_le_iff_le_inv_sqrt hrad_pos (zero_lt_one.trans ht), thresholdTempUpper_def]

/-- **Secure $(k, n)$ threshold regime characterization**: for $N > 0$, $0 < m < 1$, and
$2 \le k \le n$, the REM implements a secure $(k, n)$ threshold secret-sharing scheme at
reduced temperature $t$ if and only if $t^-(m) \le t \le t^+(m)$. -/
theorem isSecureThermoThresholdScheme_iff {N m t : ℝ} {k n : ℕ}
    (hN : 0 < N) (hm0 : 0 < m) (hm1 : m < 1) (hk : 2 ≤ k) (hkn : k ≤ n) :
    IsSecureThermoThresholdScheme N m t k n ↔
      thresholdTempLower m k n ≤ t ∧ t ≤ thresholdTempUpper m k n := by
  rw [isSecureThermoThresholdScheme_def]
  constructor
  · rintro ⟨ht1, hsec, hcorr⟩
    exact ⟨(satisfiesThermoSecrecy_iff_of_one_lt hN hm0 hm1 hk hkn ht1).mp hsec,
      (satisfiesThermoCorrectness_iff_of_one_lt hN hm0 hm1 (by omega) hkn ht1).mp hcorr⟩
  · rintro ⟨hlo, hhi⟩
    have ht1 : 1 < t := (one_lt_thresholdTempLower hm0 hm1 (by omega) hkn).trans_le hlo
    exact ⟨ht1, (satisfiesThermoSecrecy_iff_of_one_lt hN hm0 hm1 hk hkn ht1).mpr hlo,
      (satisfiesThermoCorrectness_iff_of_one_lt hN hm0 hm1 (by omega) hkn ht1).mpr hhi⟩

/-! ### 3. Phase Diagram, Maximum Secret Length, and Physical-Limit Saturation -/

private lemma thresholdTempRadicand_diff (m : ℝ) {k n : ℕ} (hk : 1 ≤ k) (hn : 0 < n) :
    (n : ℝ) * ((1 - m) * (1 - ((k - 1 : ℕ) : ℝ) / (n : ℝ)) -
      (1 - (k : ℝ) * (1 - m) / (n : ℝ))) = 1 - m * ((n : ℝ) + 1) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [Nat.cast_sub hk, Nat.cast_one]
  field_simp [hn_ne]
  ring

/-- **Maximum secret-fraction criterion**: for $0 < m < 1$ and $1 \le k \le n$, the secure
temperature window $[t^-(m), t^+(m)]$ is nonempty ($t^-(m) \le t^+(m)$) if and only if
$m \le 1 / (n + 1)$. -/
theorem thresholdTempLower_le_thresholdTempUpper_iff {m : ℝ} {k n : ℕ}
    (hm0 : 0 < m) (hm1 : m < 1) (hk : 1 ≤ k) (hkn : k ≤ n) :
    thresholdTempLower m k n ≤ thresholdTempUpper m k n ↔ m ≤ 1 / ((n : ℝ) + 1) := by
  have hn : 0 < n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have h1m_pos : 0 < 1 - m := sub_pos.mpr hm1
  have hk_lt : ((k - 1 : ℕ) : ℝ) < (n : ℝ) := Nat.cast_lt.mpr (by omega)
  have hA_pos : 0 < (1 - m) * (1 - ((k - 1 : ℕ) : ℝ) / (n : ℝ)) :=
    mul_pos h1m_pos (sub_pos.mpr ((div_lt_one hn_pos).mpr hk_lt))
  obtain ⟨hB_pos, _⟩ := thresholdTempUpper_radicand_bounds hm0 hm1 hk hkn
  have hdiff := thresholdTempRadicand_diff m hk hn
  rw [thresholdTempLower_def, thresholdTempUpper_def,
    one_div_le_one_div (Real.sqrt_pos.mpr hA_pos) (Real.sqrt_pos.mpr hB_pos),
    Real.sqrt_le_sqrt_iff hA_pos.le, le_div_iff₀ hn1_pos]
  constructor <;> intro h <;> nlinarith

/-- **Existence of a finite secure temperature window**: for $2 \le k \le n$ and
$0 < m < 1 / (n + 1)$, the temperature thresholds satisfy $1 < t^-(m) < t^+(m)$, defining a
nondegenerate interval of secure operating temperatures. -/
theorem exists_secure_temp_of_lt_inv_succ {m : ℝ} {k n : ℕ}
    (hk : 2 ≤ k) (hkn : k ≤ n) (hm0 : 0 < m) (hm : m < 1 / ((n : ℝ) + 1)) :
    1 < thresholdTempLower m k n ∧ thresholdTempLower m k n < thresholdTempUpper m k n := by
  have hn : 0 < n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hm1 : m < 1 := by
    rw [lt_div_iff₀ hn1_pos] at hm
    nlinarith
  refine ⟨one_lt_thresholdTempLower hm0 hm1 (by omega : 1 ≤ k) hkn, ?_⟩
  have hk_lt : ((k - 1 : ℕ) : ℝ) < (n : ℝ) := Nat.cast_lt.mpr (by omega)
  have hA_pos : 0 < (1 - m) * (1 - ((k - 1 : ℕ) : ℝ) / (n : ℝ)) :=
    mul_pos (sub_pos.mpr hm1) (sub_pos.mpr ((div_lt_one hn_pos).mpr hk_lt))
  obtain ⟨hB_pos, _⟩ := thresholdTempUpper_radicand_bounds hm0 hm1 (by omega : 1 ≤ k) hkn
  have hdiff := thresholdTempRadicand_diff m (by omega : 1 ≤ k) hn
  rw [lt_div_iff₀ hn1_pos] at hm
  rw [thresholdTempLower_def, thresholdTempUpper_def,
    one_div_lt_one_div (Real.sqrt_pos.mpr hA_pos) (Real.sqrt_pos.mpr hB_pos),
    Real.sqrt_lt_sqrt_iff hB_pos.le]
  nlinarith

/-- **Impossibility of secret fraction exceeding $1 / (n + 1)$**: for $N > 0$, $2 \le k \le n$,
and $1 / (n + 1) < m < 1$, no reduced temperature $t$ yields a secure $(k, n)$ threshold
secret-sharing scheme. -/
theorem not_isSecureThermoThresholdScheme_of_gt_inv_succ {N m t : ℝ} {k n : ℕ}
    (hN : 0 < N) (hk : 2 ≤ k) (hkn : k ≤ n) (hm : 1 / ((n : ℝ) + 1) < m) (hm1 : m < 1) :
    ¬ IsSecureThermoThresholdScheme N m t k n := by
  intro hsec
  have hn : 0 < n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hm0 : 0 < m := lt_trans (by positivity) hm
  obtain ⟨hlo, hhi⟩ := (isSecureThermoThresholdScheme_iff hN hm0 hm1 hk hkn).mp hsec
  have hle : m ≤ 1 / ((n : ℝ) + 1) :=
    (thresholdTempLower_le_thresholdTempUpper_iff hm0 hm1 (by omega : 1 ≤ k) hkn).mp
      (hlo.trans hhi)
  linarith

/-- **Physical-limit saturation of secret entropy**: throughout the secure $(k, n)$ threshold
regime ($2 \le k \le n$), the secret subsystem achieves its full physical bit-capacity
$S(\sigma^m) = m N$. -/
theorem remThermoMarginalEntropy_eq_secret_capacity_of_secure {N m t : ℝ} {k n : ℕ}
    (hN : 0 < N) (hm0 : 0 < m) (hm1 : m < 1) (hk : 2 ≤ k) (hkn : k ≤ n)
    (hsec : IsSecureThermoThresholdScheme N m t k n) :
    remThermoMarginalEntropy N m t = m * N := by
  obtain ⟨hlo, _⟩ := (isSecureThermoThresholdScheme_iff hN hm0 hm1 hk hkn).mp hsec
  have hn : 0 < n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1m_pos : 0 < 1 - m := sub_pos.mpr hm1
  have hk_lt : ((k - 1 : ℕ) : ℝ) < (n : ℝ) := Nat.cast_lt.mpr (by omega)
  have hfac_pos : 0 < 1 - ((k - 1 : ℕ) : ℝ) / (n : ℝ) :=
    sub_pos.mpr ((div_lt_one hn_pos).mpr hk_lt)
  have hfac_le : 1 - ((k - 1 : ℕ) : ℝ) / (n : ℝ) ≤ 1 := by
    have : 0 ≤ ((k - 1 : ℕ) : ℝ) / (n : ℝ) := by positivity
    linarith
  have hrad_le : (1 - m) * (1 - ((k - 1 : ℕ) : ℝ) / (n : ℝ)) ≤ 1 - m := by nlinarith
  have hthresh_le : 1 / Real.sqrt (1 - m) ≤ thresholdTempLower m k n := by
    rw [thresholdTempLower_def,
      one_div_le_one_div (Real.sqrt_pos.mpr h1m_pos) (Real.sqrt_pos.mpr (mul_pos h1m_pos hfac_pos)),
      Real.sqrt_le_sqrt_iff h1m_pos.le]
    exact hrad_le
  exact remThermoMarginalEntropy_eq_capacity hm0.le hm1 (hthresh_le.trans hlo)

/-- **Physical-limit saturation of individual share entropy**: throughout the secure $(k, n)$
threshold regime ($2 \le k \le n$), each share of fractional size $(1 - m) / n$ achieves its full
physical bit-capacity $S(\tau_i) = \frac{1 - m}{n} N$. -/
theorem remThermoMarginalEntropy_eq_share_capacity_of_secure {N m t : ℝ} {k n : ℕ}
    (hN : 0 < N) (hm0 : 0 < m) (hm1 : m < 1) (hk : 2 ≤ k) (hkn : k ≤ n)
    (hsec : IsSecureThermoThresholdScheme N m t k n) :
    remThermoMarginalEntropy N ((1 - m) / (n : ℝ)) t = (1 - m) / (n : ℝ) * N := by
  obtain ⟨hlo, _⟩ := (isSecureThermoThresholdScheme_iff hN hm0 hm1 hk hkn).mp hsec
  have hn : 0 < n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have h1m_pos : 0 < 1 - m := sub_pos.mpr hm1
  have hm_share_pos : 0 < (1 - m) / (n : ℝ) := by positivity
  have hm_share_lt : (1 - m) / (n : ℝ) < 1 := by
    rw [div_lt_one hn_pos]
    have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    linarith
  have h1ms_pos : 0 < 1 - (1 - m) / (n : ℝ) := sub_pos.mpr hm_share_lt
  have hk_lt : ((k - 1 : ℕ) : ℝ) < (n : ℝ) := Nat.cast_lt.mpr (by omega)
  have hrad_pos : 0 < (1 - m) * (1 - ((k - 1 : ℕ) : ℝ) / (n : ℝ)) :=
    mul_pos h1m_pos (sub_pos.mpr ((div_lt_one hn_pos).mpr hk_lt))
  have hk2_nonneg : (0 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) - 1 := by
    have : (1 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega)
    linarith
  have hrad_le : (1 - m) * (1 - ((k - 1 : ℕ) : ℝ) / (n : ℝ)) ≤ 1 - (1 - m) / (n : ℝ) := by
    have hdiff : (n : ℝ) * ((1 - (1 - m) / (n : ℝ)) -
        (1 - m) * (1 - ((k - 1 : ℕ) : ℝ) / (n : ℝ))) =
        (n : ℝ) * m + (((k - 1 : ℕ) : ℝ) - 1) * (1 - m) := by
      field_simp [hn_ne]
      ring
    have hpos_diff : 0 ≤ (n : ℝ) * m + (((k - 1 : ℕ) : ℝ) - 1) * (1 - m) := by nlinarith
    nlinarith
  have hthresh_le : 1 / Real.sqrt (1 - (1 - m) / (n : ℝ)) ≤ thresholdTempLower m k n := by
    rw [thresholdTempLower_def,
      one_div_le_one_div (Real.sqrt_pos.mpr h1ms_pos) (Real.sqrt_pos.mpr hrad_pos),
      Real.sqrt_le_sqrt_iff h1ms_pos.le]
    exact hrad_le
  exact remThermoMarginalEntropy_eq_capacity hm_share_pos.le hm_share_lt (hthresh_le.trans hlo)

/-- **Share-vs-secret entropy inequality in the secure regime**: throughout the secure $(k, n)$
threshold regime, the entropy of each share is at least that of the secret:
$S(\sigma^m) \le S(\tau_i)$. -/
theorem secret_entropy_le_share_entropy_of_secure {N m t : ℝ} {k n : ℕ}
    (hN : 0 < N) (hm0 : 0 < m) (hm1 : m < 1) (hk : 2 ≤ k) (hkn : k ≤ n)
    (hsec : IsSecureThermoThresholdScheme N m t k n) :
    remThermoMarginalEntropy N m t ≤ remThermoMarginalEntropy N ((1 - m) / (n : ℝ)) t := by
  rw [remThermoMarginalEntropy_eq_secret_capacity_of_secure hN hm0 hm1 hk hkn hsec,
    remThermoMarginalEntropy_eq_share_capacity_of_secure hN hm0 hm1 hk hkn hsec]
  obtain ⟨hlo, hhi⟩ := (isSecureThermoThresholdScheme_iff hN hm0 hm1 hk hkn).mp hsec
  have hm_le : m ≤ 1 / ((n : ℝ) + 1) :=
    (thresholdTempLower_le_thresholdTempUpper_iff hm0 hm1 (by omega : 1 ≤ k) hkn).mp
      (hlo.trans hhi)
  have hn : 0 < n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  rw [le_div_iff₀ hn1_pos] at hm_le
  refine mul_le_mul_of_nonneg_right ?_ hN.le
  rw [le_div_iff₀ hn_pos]
  nlinarith

/-- **Full share-capacity utilization criterion**: in the secure $(k, n)$ threshold regime, the
secret entropy equals each share's entropy ($S(\sigma^m) = S(\tau_i)$) if and only if the secret
fraction attains the maximum value $m = 1 / (n + 1)$. -/
theorem secret_entropy_eq_share_entropy_iff_of_secure {N m t : ℝ} {k n : ℕ}
    (hN : 0 < N) (hm0 : 0 < m) (hm1 : m < 1) (hk : 2 ≤ k) (hkn : k ≤ n)
    (hsec : IsSecureThermoThresholdScheme N m t k n) :
    remThermoMarginalEntropy N m t = remThermoMarginalEntropy N ((1 - m) / (n : ℝ)) t ↔
      m = 1 / ((n : ℝ) + 1) := by
  rw [remThermoMarginalEntropy_eq_secret_capacity_of_secure hN hm0 hm1 hk hkn hsec,
    remThermoMarginalEntropy_eq_share_capacity_of_secure hN hm0 hm1 hk hkn hsec,
    mul_eq_mul_right_iff, or_iff_left hN.ne']
  have hn : 0 < n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  rw [eq_div_iff hn_pos.ne', eq_div_iff hn1_pos.ne']
  constructor <;> intro h <;> linarith

/-! ### 4. Unique Optimal Encoding Point $(m^*, t^*)$ and Pareto-Frontier Collapse -/

/-- Optimal secret fraction $m^* = 1 / (n + 1)$ for an $n$-share REM threshold scheme, at which
the secret and every share have equal length and equal bit-entropy $N / (n + 1)$. -/
@[expose] noncomputable def optimalSecretFraction (n : ℕ) : ℝ :=
  1 / ((n : ℝ) + 1)

/-- Definitional unfolding of `optimalSecretFraction`. -/
theorem optimalSecretFraction_def (n : ℕ) :
    optimalSecretFraction n = 1 / ((n : ℝ) + 1) := rfl

/-- Optimal reduced temperature $t^* = 1 / \sqrt{1 - k / (n + 1)}$ at which the REM implements a
secure and capacity-optimal $(k, n)$ threshold secret-sharing scheme at $m^* = 1 / (n + 1)$. -/
@[expose] noncomputable def optimalReducedTemp (k n : ℕ) : ℝ :=
  1 / Real.sqrt (1 - (k : ℝ) / ((n : ℝ) + 1))

/-- Definitional unfolding of `optimalReducedTemp`. -/
theorem optimalReducedTemp_def (k n : ℕ) :
    optimalReducedTemp k n = 1 / Real.sqrt (1 - (k : ℝ) / ((n : ℝ) + 1)) := rfl

private lemma optimalSecretFraction_pos (n : ℕ) : 0 < optimalSecretFraction n := by
  rw [optimalSecretFraction_def]
  positivity

private lemma optimalSecretFraction_lt_one {n : ℕ} (hn : 1 ≤ n) : optimalSecretFraction n < 1 := by
  rw [optimalSecretFraction_def]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  rw [div_lt_one (by linarith)]
  linarith

private lemma one_lt_optimalReducedTemp {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    1 < optimalReducedTemp k n := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_le : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hkn
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hdiv_pos : 0 < (k : ℝ) / ((n : ℝ) + 1) := div_pos hk_pos hn1_pos
  have hdiv_lt : (k : ℝ) / ((n : ℝ) + 1) < 1 := (div_lt_one hn1_pos).mpr (by linarith)
  rw [optimalReducedTemp_def, one_lt_div (Real.sqrt_pos.mpr (sub_pos.mpr hdiv_lt)),
    Real.sqrt_lt' zero_lt_one]
  simpa using (by linarith : 1 - (k : ℝ) / ((n : ℝ) + 1) < 1)

/-- At the optimal secret fraction $m^* = 1 / (n + 1)$, the lower temperature bound equals $t^*$:
$t^-(m^*) = t^*$. -/
@[simp, grind =]
theorem thresholdTempLower_optimalSecretFraction {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    thresholdTempLower (optimalSecretFraction n) k n = optimalReducedTemp k n := by
  have hn : 0 < n := by omega
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := by
    have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    linarith
  rw [thresholdTempLower_def, optimalSecretFraction_def, optimalReducedTemp_def]
  congr 2
  rw [Nat.cast_sub hk, Nat.cast_one]
  field_simp [hn_ne, hn1_ne]
  ring

/-- At the optimal secret fraction $m^* = 1 / (n + 1)$, the upper temperature bound equals $t^*$:
$t^+(m^*) = t^*$. -/
@[simp, grind =]
theorem thresholdTempUpper_optimalSecretFraction {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    thresholdTempUpper (optimalSecretFraction n) k n = optimalReducedTemp k n := by
  have hn : 0 < n := by omega
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := by
    have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    linarith
  rw [thresholdTempUpper_def, optimalSecretFraction_def, optimalReducedTemp_def]
  congr 2
  field_simp [hn_ne, hn1_ne]
  ring

/-- **Existence of an optimal secure $(k, n)$ threshold scheme**: for any $N > 0$ and
$1 \le k \le n$, the REM at $(m^*, t^*)$ implements a secure $(k, n)$ threshold secret-sharing
scheme. -/
theorem isSecureThermoThresholdScheme_optimal {N : ℝ} {k n : ℕ}
    (hN : 0 < N) (hk : 1 ≤ k) (hkn : k ≤ n) :
    IsSecureThermoThresholdScheme N (optimalSecretFraction n) (optimalReducedTemp k n) k n := by
  have hn : 1 ≤ n := by omega
  have hm0 : 0 < optimalSecretFraction n := optimalSecretFraction_pos n
  have hm1 : optimalSecretFraction n < 1 := optimalSecretFraction_lt_one hn
  have ht1 : 1 < optimalReducedTemp k n := one_lt_optimalReducedTemp hk hkn
  refine ⟨ht1, ?_, ?_⟩
  · rcases eq_or_lt_of_le hk with rfl | hk2
    · rw [satisfiesThermoSecrecy_def, Nat.sub_self, remShareMutualInfo_zero_shares]
    · exact (satisfiesThermoSecrecy_iff_of_one_lt hN hm0 hm1 hk2 hkn ht1).mpr
        (thresholdTempLower_optimalSecretFraction hk hkn).le
  · exact (satisfiesThermoCorrectness_iff_of_one_lt hN hm0 hm1 hk hkn ht1).mpr
      (thresholdTempUpper_optimalSecretFraction hk hkn).ge

/-- **Optimal physical-limit bit-entropies**: at $(m^*, t^*)$ for $1 \le k \le n$, both the
secret and each individual share achieve the identical physical-limit bit-entropy
$S(\sigma^{m^*}) = S(\tau_i) = N / (n + 1)$. -/
theorem optimal_entropies_eq_physical_limit (N : ℝ) {k n : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) :
    remThermoMarginalEntropy N (optimalSecretFraction n) (optimalReducedTemp k n) =
        N / ((n : ℝ) + 1) ∧
      remThermoMarginalEntropy N ((1 - optimalSecretFraction n) / (n : ℝ))
          (optimalReducedTemp k n) = N / ((n : ℝ) + 1) := by
  have hn : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hm0 : 0 < optimalSecretFraction n := optimalSecretFraction_pos n
  have hm1 : optimalSecretFraction n < 1 := optimalSecretFraction_lt_one hn
  have hk_le : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hkn
  have h1m_pos : 0 < 1 - optimalSecretFraction n := sub_pos.mpr hm1
  have hopt_rad_pos : 0 < 1 - (k : ℝ) / ((n : ℝ) + 1) := by
    rw [sub_pos, div_lt_one hn1_pos]
    linarith
  have hopt_rad_le : 1 - (k : ℝ) / ((n : ℝ) + 1) ≤ 1 - optimalSecretFraction n := by
    rw [optimalSecretFraction_def]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    have hdiv : 1 / ((n : ℝ) + 1) ≤ (k : ℝ) / ((n : ℝ) + 1) :=
      div_le_div_of_nonneg_right hk1 hn1_pos.le
    linarith
  have hthresh_le : 1 / Real.sqrt (1 - optimalSecretFraction n) ≤ optimalReducedTemp k n := by
    rw [optimalReducedTemp_def,
      one_div_le_one_div (Real.sqrt_pos.mpr h1m_pos) (Real.sqrt_pos.mpr hopt_rad_pos),
      Real.sqrt_le_sqrt_iff h1m_pos.le]
    exact hopt_rad_le
  have hcap : remThermoMarginalEntropy N (optimalSecretFraction n) (optimalReducedTemp k n) =
      N / ((n : ℝ) + 1) := by
    rw [remThermoMarginalEntropy_eq_capacity hm0.le hm1 hthresh_le, optimalSecretFraction_def,
      one_div_mul_eq_div]
  have hshare_eq : (1 - optimalSecretFraction n) / (n : ℝ) = optimalSecretFraction n := by
    rw [optimalSecretFraction_def]
    field_simp [hn_pos.ne', hn1_pos.ne']
    ring
  exact ⟨hcap, by rw [hshare_eq, hcap]⟩

/-- **Uniqueness of the optimal encoding point**: in the secure $(k, n)$ threshold regime
($2 \le k \le n$, $N > 0$, $0 < m < 1$), equality of the secret and share entropies
$S(\sigma^m) = S(\tau_i)$ uniquely selects $(m, t) = (m^*, t^*)$. -/
theorem optimal_point_unique {N m t : ℝ} {k n : ℕ}
    (hN : 0 < N) (hm0 : 0 < m) (hm1 : m < 1) (hk : 2 ≤ k) (hkn : k ≤ n)
    (hsec : IsSecureThermoThresholdScheme N m t k n)
    (heq : remThermoMarginalEntropy N m t =
      remThermoMarginalEntropy N ((1 - m) / (n : ℝ)) t) :
    m = optimalSecretFraction n ∧ t = optimalReducedTemp k n := by
  have hm_eq : m = optimalSecretFraction n :=
    (secret_entropy_eq_share_entropy_iff_of_secure hN hm0 hm1 hk hkn hsec).mp heq
  obtain ⟨hlo, hhi⟩ := (isSecureThermoThresholdScheme_iff hN hm0 hm1 hk hkn).mp hsec
  rw [hm_eq, thresholdTempLower_optimalSecretFraction (by omega : 1 ≤ k) hkn] at hlo
  rw [hm_eq, thresholdTempUpper_optimalSecretFraction (by omega : 1 ≤ k) hkn] at hhi
  exact ⟨hm_eq, le_antisymm hhi hlo⟩

/-- **Thermodynamic Pareto-frontier collapse**: for any $N > 0$, $0 < m \le 1 / (n + 1)$,
$2 \le k \le n$, and any reduced temperature $t \in [t^-(m), t^+(m)]$ in the secure window, the
subthreshold and threshold mutual-information pair $(I(\sigma^m; \tau^{k-1}), I(\sigma^m; \tau^k))$
collapses to the single ideal point $(0, M) = (0, m N)$. -/
theorem pareto_frontier_collapse {N m t : ℝ} {k n : ℕ}
    (hN : 0 < N) (hm0 : 0 < m) (hm : m ≤ 1 / ((n : ℝ) + 1)) (hk : 2 ≤ k) (hkn : k ≤ n)
    (ht_lo : thresholdTempLower m k n ≤ t) (ht_hi : t ≤ thresholdTempUpper m k n) :
    (remShareMutualInfo N m t n (k - 1), remShareMutualInfo N m t n k) = (0, m * N) := by
  have hn : 0 < n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hm1 : m < 1 := by
    rw [le_div_iff₀ hn1_pos] at hm
    nlinarith
  have hsec : IsSecureThermoThresholdScheme N m t k n :=
    (isSecureThermoThresholdScheme_iff hN hm0 hm1 hk hkn).mpr ⟨ht_lo, ht_hi⟩
  have h0 : remShareMutualInfo N m t n (k - 1) = 0 := hsec.2.1
  have hk_eq : remShareMutualInfo N m t n k = m * N := by
    rw [hsec.2.2, remThermoMarginalEntropy_eq_secret_capacity_of_secure hN hm0 hm1 hk hkn hsec]
  exact Prod.ext h0 hk_eq

end Papers.arxiv_2309_14047

end

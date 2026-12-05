module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitrios Los, Thomas Sauerwald, "An
   Improved Drift Theorem for Balanced Allocations", arXiv:2308.11083,
   https://arxiv.org/abs/2308.11083, DOI: https://doi.org/10.1145/3673900. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_11083.ProbConditions

/-!
# Linear Potential Drift and the Deterministic Key Lemma

This module formalizes the linearized potential drift functionals (`linearOverloadDrift`,
`linearUnderloadDrift`, `linearCoshDrift`), majorization reduction to `worstCaseProbVec`,
non-dominant bin bounds (`change_of_dominant_overload`, `change_of_dominant_underload`),
load-negation duality (`sortedNormLoad_neg`, `coshPot_neg`,
`linearCoshDrift_worstCaseProbVec_eq_neg`), and the deterministic key drift inequality on grid and
real quantiles (`linearCoshDrift_le_of_isGridQuantile`, `linearCoshDrift_le_of_isCondC1`) for
`arXiv:2308.11083`.

## Main declarations

* `Papers.arxiv_2308_11083.linearOverloadDrift`, `Papers.arxiv_2308_11083.linearUnderloadDrift`,
  `Papers.arxiv_2308_11083.linearCoshDrift`,
  `Papers.arxiv_2308_11083.linearCoshDrift_le_worstCaseProbVec`
* `Papers.arxiv_2308_11083.change_of_dominant_overload`,
  `Papers.arxiv_2308_11083.change_of_dominant_underload`
* `Papers.arxiv_2308_11083.sortedNormLoad_neg`, `Papers.arxiv_2308_11083.coshPot_neg`,
  `Papers.arxiv_2308_11083.linearCoshDrift_worstCaseProbVec_eq_neg`
* `Papers.arxiv_2308_11083.driftKeyConst`, `Papers.arxiv_2308_11083.driftKeyRealConst`,
  `Papers.arxiv_2308_11083.linearCoshDrift_le_of_isGridQuantile`,
  `Papers.arxiv_2308_11083.linearCoshDrift_le_of_isCondC1`

## Source correspondence

* `arXiv:2308.11083`, `\label{thm:main_ptw}`: `linearOverloadDrift`, `linearUnderloadDrift`,
  `linearCoshDrift`, `driftKeyConst`, `linearCoshDrift_le_of_isGridQuantile`,
  `linearCoshDrift_le_of_isCondC1`.
* `arXiv:2308.11083`, `\label{clm:change_of_dominant}`: `change_of_dominant_overload`,
  `change_of_dominant_underload`.
* `arXiv:2308.11083`, `\label{fig:symmetric_case}`: `sortedNormLoad_neg`,
  `linearCoshDrift_worstCaseProbVec_eq_neg`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_11083

open Finset TauCeti

/-! ### 1. Linear Drift Functionals and Majorization Reduction -/

/-- Linearized overload potential drift $\sum_{i=1}^n \Phi_i (p_i - 1/n) \gamma$. -/
noncomputable def linearOverloadDrift {n : ℕ} (γ : ℝ) (p x : Fin n → ℝ) : ℝ :=
  ∑ i, overloadPotBin γ x i * (p i - 1 / (n : ℝ)) * γ

/-- Linearized underload potential drift $\sum_{i=1}^n \Psi_i (1/n - p_i) \gamma$. -/
noncomputable def linearUnderloadDrift {n : ℕ} (γ : ℝ) (p x : Fin n → ℝ) : ℝ :=
  ∑ i, underloadPotBin γ x i * (1 / (n : ℝ) - p i) * γ

/-- Linearized hyperbolic cosine potential drift $\Delta\overline{\Phi} + \Delta\overline{\Psi}$. -/
noncomputable def linearCoshDrift {n : ℕ} (γ : ℝ) (p x : Fin n → ℝ) : ℝ :=
  linearOverloadDrift γ p x + linearUnderloadDrift γ p x

lemma linearOverloadDrift_def {n : ℕ} (γ : ℝ) (p x : Fin n → ℝ) :
    linearOverloadDrift γ p x = ∑ i, overloadPotBin γ x i * (p i - 1 / (n : ℝ)) * γ := by rfl
lemma linearUnderloadDrift_def {n : ℕ} (γ : ℝ) (p x : Fin n → ℝ) :
    linearUnderloadDrift γ p x = ∑ i, underloadPotBin γ x i * (1 / (n : ℝ) - p i) * γ := by rfl
lemma linearCoshDrift_def {n : ℕ} (γ : ℝ) (p x : Fin n → ℝ) :
    linearCoshDrift γ p x = linearOverloadDrift γ p x + linearUnderloadDrift γ p x := by rfl

/-- If $q \succeq p$ are probability vectors and $\gamma \ge 0$, then $q$ has at least as large a
linearized overload drift as $p$. -/
theorem linearOverloadDrift_le_of_prefixMajorizes {n : ℕ} {γ : ℝ} (hγ : 0 ≤ γ)
    {p q : Fin n → ℝ} (hp : IsProbVec p) (hq : IsProbVec q) (hqp : PrefixMajorizes q p)
    (x : Fin n → ℝ) : linearOverloadDrift γ p x ≤ linearOverloadDrift γ q x := by
  have hsum := sum_mul_ge_of_prefixMajorizes hq hp hqp (antitone_overloadPotBin hγ x)
  have hdiff : linearOverloadDrift γ q x - linearOverloadDrift γ p x =
      γ * ((∑ i, q i * overloadPotBin γ x i) - ∑ i, p i * overloadPotBin γ x i) := by
    rw [linearOverloadDrift_def, linearOverloadDrift_def, ← sum_sub_distrib, ← sum_sub_distrib,
      mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
  linarith [mul_nonneg hγ (sub_nonneg.mpr hsum)]

/-- If $q \succeq p$ are probability vectors and $\gamma \ge 0$, then $q$ has at least as large a
linearized underload drift as $p$. -/
theorem linearUnderloadDrift_le_of_prefixMajorizes {n : ℕ} {γ : ℝ} (hγ : 0 ≤ γ)
    {p q : Fin n → ℝ} (hp : IsProbVec p) (hq : IsProbVec q) (hqp : PrefixMajorizes q p)
    (x : Fin n → ℝ) : linearUnderloadDrift γ p x ≤ linearUnderloadDrift γ q x := by
  have hsum := sum_mul_le_of_prefixMajorizes_monotone hq hp hqp (monotone_underloadPotBin hγ x)
  have hdiff : linearUnderloadDrift γ q x - linearUnderloadDrift γ p x =
      γ * ((∑ i, p i * underloadPotBin γ x i) - ∑ i, q i * underloadPotBin γ x i) := by
    rw [linearUnderloadDrift_def, linearUnderloadDrift_def, ← sum_sub_distrib, ← sum_sub_distrib,
      mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
  linarith [mul_nonneg hγ (sub_nonneg.mpr hsum)]

theorem linearOverloadDrift_le_worstCaseProbVec {n : ℕ} {δ ε γ : ℝ} (hgrid : IsGridQuantile n δ)
    (hγ : 0 ≤ γ) {p : Fin n → ℝ} (hp : IsProbVec p) (hc1 : IsCondC1 δ ε p) (x : Fin n → ℝ) :
    linearOverloadDrift γ p x ≤ linearOverloadDrift γ (worstCaseProbVec δ ε) x :=
  linearOverloadDrift_le_of_prefixMajorizes hγ hp (isProbVec_worstCaseProbVec hgrid hc1.ε_mem_Ioo)
    (prefixMajorizes_worstCaseProbVec_of_isCondC1 hgrid hp hc1) x

theorem linearUnderloadDrift_le_worstCaseProbVec {n : ℕ} {δ ε γ : ℝ} (hgrid : IsGridQuantile n δ)
    (hγ : 0 ≤ γ) {p : Fin n → ℝ} (hp : IsProbVec p) (hc1 : IsCondC1 δ ε p) (x : Fin n → ℝ) :
    linearUnderloadDrift γ p x ≤ linearUnderloadDrift γ (worstCaseProbVec δ ε) x :=
  linearUnderloadDrift_le_of_prefixMajorizes hγ hp (isProbVec_worstCaseProbVec hgrid hc1.ε_mem_Ioo)
    (prefixMajorizes_worstCaseProbVec_of_isCondC1 hgrid hp hc1) x

/-- On any grid quantile $\delta$, `worstCaseProbVec δ ε` maximizes `linearCoshDrift` over all
probability vectors satisfying $\mathcal{C}_1(\delta, \varepsilon)$. -/
theorem linearCoshDrift_le_worstCaseProbVec {n : ℕ} {δ ε γ : ℝ} (hgrid : IsGridQuantile n δ)
    (hγ : 0 ≤ γ) {p : Fin n → ℝ} (hp : IsProbVec p) (hc1 : IsCondC1 δ ε p) (x : Fin n → ℝ) :
    linearCoshDrift γ p x ≤ linearCoshDrift γ (worstCaseProbVec δ ε) x :=
  add_le_add (linearOverloadDrift_le_worstCaseProbVec hgrid hγ hp hc1 x)
    (linearUnderloadDrift_le_worstCaseProbVec hgrid hγ hp hc1 x)

/-! ### 2. Non-Dominant Contribution Bounds -/

/-- For any overloaded bin ($y_i \ge 0$), the linearized underload contribution under
`worstCaseProbVec δ ε` is at most $-\Psi_i \gamma \varepsilon \delta / (4 n) + 2 \gamma \varepsilon
/ n$. -/
theorem change_of_dominant_overload {n : ℕ} {δ ε γ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) (hε : 0 ≤ ε)
    (hγ : 0 ≤ γ) {x : Fin n → ℝ} {i : Fin n} (hy : 0 ≤ sortedNormLoad x i) :
    underloadPotBin γ x i * (1 / (n : ℝ) - worstCaseProbVec δ ε i) * γ ≤
      -underloadPotBin γ x i * (γ * ε * δ / (4 * (n : ℝ))) + 2 * γ * ε / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Fin.pos i)
  have hΨ_pos : 0 < underloadPotBin γ x i := underloadPotBin_pos γ x i
  have hΨ_le1 : underloadPotBin γ x i ≤ 1 := by
    rw [underloadPotBin_apply]; exact Real.exp_le_one_iff.mpr (by nlinarith)
  rw [worstCaseProbVec_apply]; split_ifs with hi
  · have h1 : underloadPotBin γ x i * (1 / (n : ℝ) - (1 - ε) / (n : ℝ)) * γ +
        underloadPotBin γ x i * (γ * ε * δ / (4 * (n : ℝ))) =
        underloadPotBin γ x i * ((1 + δ / 4) * γ * ε / (n : ℝ)) := by field_simp [hn_pos.ne']; ring
    linarith [mul_le_mul_of_nonneg_right hΨ_le1 (div_nonneg (mul_nonneg (mul_nonneg
      (show 0 ≤ 1 + δ / 4 by linarith [hδ.1]) hγ) hε) hn_pos.le),
      div_le_div_of_nonneg_right (show (1 + δ / 4) * γ * ε ≤ 2 * γ * ε by
        nlinarith [hδ.2, mul_nonneg hγ hε]) hn_pos.le]
  · have hε_ge : ε * δ ≤ ε * δ / (1 - δ) := (le_div_iff₀ (sub_pos.mpr hδ.2)).mpr
      (mul_le_of_le_one_right (mul_nonneg hε hδ.1.le) (by linarith [hδ.1]))
    have hdiff_le : 1 / (n : ℝ) - (1 + ε * δ / (1 - δ)) / (n : ℝ) ≤ -(ε * δ / (4 * (n : ℝ))) := by
      rw [show 1 / (n : ℝ) - (1 + ε * δ / (1 - δ)) / (n : ℝ) = -(ε * δ / (1 - δ)) / (n : ℝ) by ring,
        show -(ε * δ / (4 * (n : ℝ))) = -(ε * δ / 4) / (n : ℝ) by ring]
      exact div_le_div_of_nonneg_right (by linarith [mul_nonneg hε hδ.1.le]) hn_pos.le
    linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiff_le hΨ_pos.le) hγ,
      show underloadPotBin γ x i * (-(ε * δ / (4 * (n : ℝ)))) * γ =
        -underloadPotBin γ x i * (γ * ε * δ / (4 * (n : ℝ))) by ring,
      show 0 ≤ 2 * γ * ε / (n : ℝ) by positivity]

/-- For any bin with $y_i \le 0$, the linearized overload contribution under `worstCaseProbVec δ ε`
is at most
$-\Phi_i \gamma \varepsilon \delta / (4 n) + 2 \gamma (\varepsilon \delta / (1 - \delta)) / n$. -/
theorem change_of_dominant_underload {n : ℕ} {δ ε γ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) (hε : 0 ≤ ε)
    (hγ : 0 ≤ γ) {x : Fin n → ℝ} {i : Fin n} (hy : sortedNormLoad x i ≤ 0) :
    overloadPotBin γ x i * (worstCaseProbVec δ ε i - 1 / (n : ℝ)) * γ ≤
      -overloadPotBin γ x i * (γ * ε * δ / (4 * (n : ℝ))) +
        2 * γ * (ε * δ / (1 - δ)) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Fin.pos i)
  have h1sub_pos : 0 < 1 - δ := sub_pos.mpr hδ.2
  have hΦ_pos : 0 < overloadPotBin γ x i := overloadPotBin_pos γ x i
  have hΦ_le1 : overloadPotBin γ x i ≤ 1 := by
    rw [overloadPotBin_apply]; exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hγ hy)
  let εt : ℝ := ε * δ / (1 - δ)
  have hεt_nn : 0 ≤ εt := div_nonneg (mul_nonneg hε hδ.1.le) h1sub_pos.le
  have hεδ_le : ε * δ ≤ εt := (le_div_iff₀ h1sub_pos).mpr
    (mul_le_of_le_one_right (mul_nonneg hε hδ.1.le) (by linarith [hδ.1]))
  rw [worstCaseProbVec_apply]; split_ifs with hi
  · have hdiff_le : (1 - ε) / (n : ℝ) - 1 / (n : ℝ) ≤ -(ε * δ / (4 * (n : ℝ))) := by
      rw [show (1 - ε) / (n : ℝ) - 1 / (n : ℝ) = -ε / (n : ℝ) by ring,
        show -(ε * δ / (4 * (n : ℝ))) = -(ε * δ / 4) / (n : ℝ) by ring]
      exact div_le_div_of_nonneg_right (by nlinarith [hδ.2, hε]) hn_pos.le
    linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiff_le hΦ_pos.le) hγ,
      show overloadPotBin γ x i * (-(ε * δ / (4 * (n : ℝ)))) * γ =
        -overloadPotBin γ x i * (γ * ε * δ / (4 * (n : ℝ))) by ring,
      show 0 ≤ 2 * γ * εt / (n : ℝ) by positivity]
  · change overloadPotBin γ x i * ((1 + εt) / (n : ℝ) - 1 / (n : ℝ)) * γ ≤
      -overloadPotBin γ x i * (γ * ε * δ / (4 * (n : ℝ))) + 2 * γ * εt / (n : ℝ)
    have h1 : overloadPotBin γ x i * ((1 + εt) / (n : ℝ) - 1 / (n : ℝ)) * γ +
        overloadPotBin γ x i * (γ * ε * δ / (4 * (n : ℝ))) =
        overloadPotBin γ x i * (γ * (εt + ε * δ / 4) / (n : ℝ)) := by field_simp [hn_pos.ne']; ring
    linarith [mul_le_mul_of_nonneg_right hΦ_le1 (div_nonneg (mul_nonneg hγ
      (show 0 ≤ εt + ε * δ / 4 by linarith [mul_nonneg hε hδ.1.le])) hn_pos.le),
      div_le_div_of_nonneg_right (show γ * (εt + ε * δ / 4) ≤ 2 * γ * εt by nlinarith) hn_pos.le]

/-! ### 3. Load-Negation Symmetry -/

lemma totalWeight_neg {n : ℕ} (x : Fin n → ℝ) : totalWeight (-x) = -totalWeight x := by
  simp [totalWeight_def, sum_neg_distrib]
lemma normLoad_neg {n : ℕ} (x : Fin n → ℝ) : normLoad (-x) = -normLoad x := by
  ext i; rw [normLoad_apply, Pi.neg_apply, Pi.neg_apply, normLoad_apply, totalWeight_neg]; ring

/-- Negating the load vector reverses and negates the non-increasingly sorted normalized load
vector: `sortedNormLoad (-x) i = -sortedNormLoad x (Fin.rev i)`. -/
theorem sortedNormLoad_neg {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    sortedNormLoad (-x) i = -sortedNormLoad x (Fin.rev i) := by
  rw [sortedNormLoad_def, normLoad_neg, decSort_neg, incSort_eq_decSort_rev, Pi.neg_apply,
    Function.comp_apply, ← sortedNormLoad_def]

lemma overloadPotBin_neg {n : ℕ} (γ : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    overloadPotBin γ (-x) i = underloadPotBin γ x (Fin.rev i) := by
  rw [overloadPotBin_apply, sortedNormLoad_neg, underloadPotBin_apply]; congr 1; ring
lemma underloadPotBin_neg {n : ℕ} (γ : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    underloadPotBin γ (-x) i = overloadPotBin γ x (Fin.rev i) := by
  rw [underloadPotBin_apply, sortedNormLoad_neg, overloadPotBin_apply]; congr 1; ring
theorem overloadPot_neg {n : ℕ} (γ : ℝ) (x : Fin n → ℝ) :
    overloadPot γ (-x) = underloadPot γ x := by
  rw [overloadPot_def, underloadPot_def]; simp_rw [overloadPotBin_neg]
  exact Equiv.sum_comp Fin.revPerm (underloadPotBin γ x)
theorem underloadPot_neg {n : ℕ} (γ : ℝ) (x : Fin n → ℝ) :
    underloadPot γ (-x) = overloadPot γ x := by simpa using (overloadPot_neg γ (-x)).symm
/-- `coshPot` is invariant under load negation $x \mapsto -x$. -/
theorem coshPot_neg {n : ℕ} (γ : ℝ) (x : Fin n → ℝ) : coshPot γ (-x) = coshPot γ x := by
  rw [coshPot_def, overloadPot_neg, underloadPot_neg, add_comm, ← coshPot_def]

private lemma worstCaseProbVec_rev_diff {n : ℕ} {δ : ℝ} (hgrid : IsGridQuantile n δ) (ε : ℝ)
    (j : Fin n) : 1 / (n : ℝ) - worstCaseProbVec δ ε (Fin.rev j) =
      worstCaseProbVec (1 - δ) (ε * δ / (1 - δ)) j - 1 / (n : ℝ) := by
  obtain ⟨k₀, hk1, hkn, rfl⟩ := isGridQuantile_iff.mp hgrid
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hδ_pos : 0 < (k₀ : ℝ) / (n : ℝ) := div_pos (Nat.cast_pos.mpr (by omega)) hn_pos
  have h1sub_pos : 0 < 1 - (k₀ : ℝ) / (n : ℝ) :=
    sub_pos.mpr ((div_lt_one hn_pos).mpr (Nat.cast_lt.mpr hkn))
  rw [worstCaseProbVec_apply, worstCaseProbVec_apply, mul_div_cancel₀ _ hn_pos.ne',
    show (n : ℝ) * (1 - (k₀ : ℝ) / (n : ℝ)) = ((n - k₀ : ℕ) : ℝ) by
      rw [Nat.cast_sub hkn.le]; field_simp [hn_pos.ne']]
  have hrev_iff : ((Fin.rev j).1 + 1 : ℝ) ≤ (k₀ : ℝ) ↔
      ¬ ((j.1 + 1 : ℝ) ≤ ((n - k₀ : ℕ) : ℝ)) := by
    rw [Fin.val_rev]; have hj_lt : j.1 < n := j.2; refine ⟨fun hle ↦ ?_, fun hnot ↦ ?_⟩
    · have hnat : n - (j.1 + 1) + 1 ≤ k₀ := by exact_mod_cast hle
      exact not_le.mpr (by exact_mod_cast (show n - k₀ < j.1 + 1 by omega))
    · push Not at hnot; have hnat : n - k₀ < j.1 + 1 := by exact_mod_cast hnot
      exact_mod_cast (show n - (j.1 + 1) + 1 ≤ k₀ by omega)
  by_cases hj : (j.1 + 1 : ℝ) ≤ ((n - k₀ : ℕ) : ℝ)
  · rw [ite_eq_right (by rw [hrev_iff]; exact not_not.mpr hj), ite_eq_left hj]; ring
  · rw [ite_eq_left (hrev_iff.mpr hj), ite_eq_right hj, div_mul_cancel₀ _ h1sub_pos.ne',
      show 1 - (1 - (k₀ : ℝ) / (n : ℝ)) = (k₀ : ℝ) / (n : ℝ) by ring,
      mul_div_cancel_right₀ _ hδ_pos.ne']; ring

/-- Duality identity for `linearCoshDrift` on `worstCaseProbVec`: negating the load vector $x$
turns parameters $(\delta, \varepsilon)$ into $(1 - \delta, \varepsilon \delta / (1 - \delta))$ for
every real $\varepsilon$ and $\gamma$. -/
theorem linearCoshDrift_worstCaseProbVec_eq_neg {n : ℕ} {δ : ℝ} (hgrid : IsGridQuantile n δ)
    (ε γ : ℝ) (x : Fin n → ℝ) :
    linearCoshDrift γ (worstCaseProbVec δ ε) x =
      linearCoshDrift γ (worstCaseProbVec (1 - δ) (ε * δ / (1 - δ))) (-x) := by
  let δ' := 1 - δ; let ε' := ε * δ / (1 - δ)
  have hover : linearOverloadDrift γ (worstCaseProbVec δ ε) x =
      linearUnderloadDrift γ (worstCaseProbVec δ' ε') (-x) := by
    rw [linearOverloadDrift_def, linearUnderloadDrift_def, ← Equiv.sum_comp Fin.revPerm
      (fun i ↦ overloadPotBin γ x i * (worstCaseProbVec δ ε i - 1 / (n : ℝ)) * γ)]
    refine sum_congr rfl fun j _ ↦ ?_
    change overloadPotBin γ x (Fin.rev j) * (worstCaseProbVec δ ε (Fin.rev j) - 1 / (n : ℝ)) * γ =
      underloadPotBin γ (-x) j * (1 / (n : ℝ) - worstCaseProbVec δ' ε' j) * γ
    rw [underloadPotBin_neg, show worstCaseProbVec δ ε (Fin.rev j) - 1 / (n : ℝ) =
      1 / (n : ℝ) - worstCaseProbVec δ' ε' j by
      dsimp only [δ', ε']; linarith [worstCaseProbVec_rev_diff hgrid ε j]]
  have hunder : linearUnderloadDrift γ (worstCaseProbVec δ ε) x =
      linearOverloadDrift γ (worstCaseProbVec δ' ε') (-x) := by
    rw [linearUnderloadDrift_def, linearOverloadDrift_def, ← Equiv.sum_comp Fin.revPerm
      (fun i ↦ underloadPotBin γ x i * (1 / (n : ℝ) - worstCaseProbVec δ ε i) * γ)]
    refine sum_congr rfl fun j _ ↦ ?_
    change underloadPotBin γ x (Fin.rev j) * (1 / (n : ℝ) - worstCaseProbVec δ ε (Fin.rev j)) * γ =
      overloadPotBin γ (-x) j * (worstCaseProbVec δ' ε' j - 1 / (n : ℝ)) * γ
    rw [overloadPotBin_neg]; dsimp only [δ', ε']; rw [worstCaseProbVec_rev_diff hgrid ε j]
  rw [linearCoshDrift_def, linearCoshDrift_def, hover, hunder, add_comm]
/-! ### 4. Proof of the Deterministic Key Drift Inequality -/

/-- Explicit positive additive constant $c(\delta)$ in the deterministic key drift inequality. -/
noncomputable def driftKeyConst (δ : ℝ) : ℝ := 4 * Real.exp (1 / (2 * δ * (1 - δ))) / (1 - δ)

lemma driftKeyConst_def (δ : ℝ) :
    driftKeyConst δ = 4 * Real.exp (1 / (2 * δ * (1 - δ))) / (1 - δ) := by rfl
theorem four_le_driftKeyConst {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) : 4 ≤ driftKeyConst δ := by
  have h1sub : 0 < 1 - δ := sub_pos.mpr hδ.2
  have hexp := Real.one_le_exp (by have := hδ.1; positivity : 0 ≤ 1 / (2 * δ * (1 - δ)))
  rw [driftKeyConst_def, le_div_iff₀ h1sub]; nlinarith [hδ.1]
theorem driftKeyConst_pos {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) : 0 < driftKeyConst δ :=
  lt_of_lt_of_le (by norm_num) (four_le_driftKeyConst hδ)

private noncomputable abbrev overBins {n : ℕ} (x : Fin n → ℝ) : Finset (Fin n) :=
  univ.filter fun i ↦ 0 ≤ sortedNormLoad x i
private noncomputable abbrev underBins {n : ℕ} (x : Fin n → ℝ) : Finset (Fin n) :=
  univ.filter fun i ↦ ¬ 0 ≤ sortedNormLoad x i
private lemma eight_thirds_le_exp_one : (8 / 3 : ℝ) ≤ Real.exp 1 := by
  have h := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 4
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero] at h; norm_num [Nat.factorial] at h; exact h
private lemma card_filter_Ico_le (n a b : ℕ) :
    (univ.filter fun i : Fin n ↦ a ≤ i.1 ∧ i.1 < b).card ≤ b - a := by
  simpa using Finset.card_le_card_of_injOn
    (s := univ.filter fun i : Fin n ↦ a ≤ i.1 ∧ i.1 < b) (t := Ico a b) (f := Fin.val)
    (fun i hi ↦ mem_Ico.mpr (mem_filter.mp hi).2) (fun _ _ _ _ heq ↦ Fin.ext heq)
private lemma sum_le_neg_sum_add_card_mul {α : Type*} (S : Finset α) (f g : α → ℝ) (c : ℝ)
    (hpt : ∀ i ∈ S, f i ≤ -(g i) + c) :
    ∑ i ∈ S, f i ≤ -(∑ i ∈ S, g i) + (S.card : ℝ) * c := by
  refine (sum_le_sum hpt).trans_eq ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_neg_distrib]

private lemma sum_univ_four_parts {n : ℕ} (P Q R : Fin n → Prop) [DecidablePred P]
    [DecidablePred Q] [DecidablePred R] (f : Fin n → ℝ) :
    ∑ i, f i = (∑ i ∈ ((univ.filter P).filter Q).filter R, f i) +
      (∑ i ∈ ((univ.filter P).filter Q).filter (fun i ↦ ¬ R i), f i) +
      (∑ i ∈ (univ.filter P).filter (fun i ↦ ¬ Q i), f i) +
      ∑ i ∈ univ.filter (fun i ↦ ¬ P i), f i := by
  rw [← sum_filter_add_sum_filter_not univ P, ← sum_filter_add_sum_filter_not _ Q,
    ← sum_filter_add_sum_filter_not _ R]

private lemma card_mul_exp_avg_le_sum_exp {α : Type*} (S : Finset α) (hS : S.Nonempty)
    (u : α → ℝ) :
    (S.card : ℝ) * Real.exp ((∑ i ∈ S, u i) / (S.card : ℝ)) ≤ ∑ i ∈ S, Real.exp (u i) := by
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  let avg := (∑ i ∈ S, u i) / (S.card : ℝ)
  have hsum_le : ∑ i ∈ S, Real.exp avg * (1 + (u i - avg)) ≤ ∑ i ∈ S, Real.exp (u i) :=
    sum_le_sum fun i _ ↦ by
      have hmul := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (u i - avg)) (Real.exp_nonneg avg)
      linarith [show Real.exp avg * Real.exp (u i - avg) = Real.exp (u i) by
        rw [← Real.exp_add]; congr 1; ring]
  have hinner : ∑ i ∈ S, (1 + (u i - avg)) = (S.card : ℝ) := by
    rw [show (∑ i ∈ S, (1 + (u i - avg))) =
      (∑ _i ∈ S, (1 : ℝ)) + ((∑ i ∈ S, u i) - ∑ _i ∈ S, avg) by
      rw [← sum_sub_distrib, ← sum_add_distrib]]
    simp only [sum_const, nsmul_eq_mul, mul_one]
    linarith [mul_div_cancel₀ (∑ i ∈ S, u i) hcard_pos.ne']
  rw [← mul_sum, hinner, mul_comm] at hsum_le; exact hsum_le

private lemma tail_overload_pt_le {n k₀ : ℕ} (hk1 : 1 ≤ k₀) (hkn : k₀ < n) (z : ℝ)
    {ε γ : ℝ} (hε : 0 < ε) (hγ : 0 < γ) {x : Fin n → ℝ} {i : Fin n}
    (hik : k₀ ≤ i.1) (hyz : sortedNormLoad x i ≤ z) :
    overloadPotBin γ x i * (worstCaseProbVec ((k₀ : ℝ) / (n : ℝ)) ε i - 1 / (n : ℝ)) * γ ≤
      -overloadPotBin γ x i * (γ * ε * ((k₀ : ℝ) / (n : ℝ)) / (4 * (n : ℝ))) +
        Real.exp (γ * z) *
          (3 * γ * (ε * ((k₀ : ℝ) / (n : ℝ)) / (1 - (k₀ : ℝ) / (n : ℝ))) / (2 * (n : ℝ))) := by
  let δ : ℝ := (k₀ : ℝ) / (n : ℝ); let εt : ℝ := ε * δ / (1 - δ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hgrid : IsGridQuantile n δ := isGridQuantile_iff.mpr ⟨k₀, hk1, hkn, rfl⟩
  have h1sub_pos : 0 < 1 - δ := sub_pos.mpr hgrid.lt_one
  have hεt_pos : 0 < εt := div_pos (mul_pos hε hgrid.pos) h1sub_pos
  have hεδ_le : ε * δ ≤ εt := (le_div_iff₀ h1sub_pos).mpr
    (mul_le_of_le_one_right (mul_nonneg hε.le hgrid.pos.le) (by linarith [hgrid.pos]))
  have hnot : ¬ ((i.1 + 1 : ℝ) ≤ (n : ℝ) * δ) := by
    rw [show (n : ℝ) * δ = (k₀ : ℝ) from mul_div_cancel₀ _ hn_pos.ne']
    have : (k₀ : ℝ) < (i.1 + 1 : ℝ) := by exact_mod_cast (Nat.lt_succ_of_le hik)
    linarith
  change overloadPotBin γ x i * (worstCaseProbVec δ ε i - 1 / (n : ℝ)) * γ ≤
    -overloadPotBin γ x i * (γ * ε * δ / (4 * (n : ℝ))) +
      Real.exp (γ * z) * (3 * γ * εt / (2 * (n : ℝ)))
  rw [worstCaseProbVec_apply, ite_eq_right hnot]
  change overloadPotBin γ x i * ((1 + εt) / (n : ℝ) - 1 / (n : ℝ)) * γ ≤ _
  have hΦ_le : overloadPotBin γ x i ≤ Real.exp (γ * z) := by
    rw [overloadPotBin_apply]; exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hyz hγ.le)
  have h1 : overloadPotBin γ x i * ((1 + εt) / (n : ℝ) - 1 / (n : ℝ)) * γ +
      overloadPotBin γ x i * (γ * ε * δ / (4 * (n : ℝ))) =
      overloadPotBin γ x i * (γ * (εt + ε * δ / 4) / (n : ℝ)) := by field_simp [hn_pos.ne']; ring
  have h2 : overloadPotBin γ x i * (γ * (εt + ε * δ / 4) / (n : ℝ)) ≤
      overloadPotBin γ x i * (3 * γ * εt / (2 * (n : ℝ))) := by
    refine mul_le_mul_of_nonneg_left ?_ (overloadPotBin_pos γ x i).le
    linarith [div_le_div_of_nonneg_right (show γ * (εt + ε * δ / 4) ≤ 3 * γ * εt / 2 by nlinarith)
      hn_pos.le, show (3 * γ * εt / 2) / (n : ℝ) = 3 * γ * εt / (2 * (n : ℝ)) by ring]
  linarith [mul_le_mul_of_nonneg_right hΦ_le (show 0 ≤ 3 * γ * εt / (2 * (n : ℝ)) by positivity)]

private lemma caseA_large_z2_jensen {n k₀ : ℕ} (hk1 : 1 ≤ k₀) (hkn : k₀ < n)
    {γ : ℝ} (hγ : 0 < γ) {x : Fin n → ℝ} (hidx_lt : k₀ + (n - k₀) / 2 < n)
    (hz₂_large : (1 - (k₀ : ℝ) / (n : ℝ)) / (2 * ((k₀ : ℝ) / (n : ℝ))) <
      γ * sortedNormLoad x ⟨k₀ + (n - k₀) / 2, hidx_lt⟩) :
    (((overBins x).filter fun i ↦ ¬ i.1 < k₀ + (n - k₀) / 2).card : ℝ) ≤
        (1 - (k₀ : ℝ) / (n : ℝ)) * (n : ℝ) / 2 ∧
      ((1 - (k₀ : ℝ) / (n : ℝ)) * (n : ℝ) / 2) *
          (Real.exp (γ * sortedNormLoad x ⟨k₀ + (n - k₀) / 2, hidx_lt⟩) * (8 / 3)) ≤
        ∑ i ∈ underBins x, underloadPotBin γ x i := by
  let δ : ℝ := (k₀ : ℝ) / (n : ℝ); let m₁ : ℕ := (n - k₀) / 2
  let z₂ : ℝ := sortedNormLoad x ⟨k₀ + m₁, hidx_lt⟩
  let B₂ := (overBins x).filter fun i ↦ ¬ i.1 < k₀ + m₁; let Gneg := underBins x
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hgrid : IsGridQuantile n δ := isGridQuantile_iff.mpr ⟨k₀, hk1, hkn, rfl⟩
  have hδ_pos : 0 < δ := hgrid.pos; have h1sub_pos : 0 < 1 - δ := sub_pos.mpr hgrid.lt_one
  have hnk_eq : ((n - k₀ : ℕ) : ℝ) = (1 - δ) * (n : ℝ) := by
    dsimp only [δ]; rw [Nat.cast_sub hkn.le]; field_simp [hn_pos.ne']
  have hz₂_pos : 0 < z₂ := pos_of_mul_pos_right (lt_trans (by positivity) hz₂_large) hγ.le
  let last : Fin n := ⟨n - 1, by omega⟩
  have hlast_neg : sortedNormLoad x last < 0 := by
    by_contra hge; push Not at hge
    have hall : ∀ i : Fin n, 0 ≤ sortedNormLoad x i := fun i ↦
      hge.trans (antitone_sortedNormLoad x (Fin.le_def.mpr (by dsimp only [last]; omega)))
    linarith [sum_pos' (fun i _ ↦ hall i) ⟨⟨k₀ + m₁, hidx_lt⟩, mem_univ _, hz₂_pos⟩,
      sum_sortedNormLoad (by omega) x]
  have hGneg_ne : Gneg.Nonempty := ⟨last, mem_filter.mpr ⟨mem_univ _, not_le.mpr hlast_neg⟩⟩
  have hB2_half : (B₂.card : ℝ) ≤ (1 - δ) * (n : ℝ) / 2 := by
    have hsub : B₂ ⊆ univ.filter (fun i : Fin n ↦ k₀ + m₁ ≤ i.1 ∧ i.1 < n - 1) := fun i hi ↦ by
      have hi1 := mem_filter.mp hi
      have hne : i.1 ≠ n - 1 := fun heq ↦ not_le.mpr hlast_neg
        ((Fin.ext heq : i = last) ▸ (mem_filter.mp hi1.1).2)
      exact mem_filter.mpr ⟨mem_univ i, not_lt.mp hi1.2, Nat.lt_of_le_of_ne (by omega) hne⟩
    have hcard_b := (card_le_card hsub).trans (card_filter_Ico_le n (k₀ + m₁) (n - 1))
    have hr : 2 * (B₂.card : ℝ) ≤ ((n - k₀ : ℕ) : ℝ) := by
      exact_mod_cast (show 2 * B₂.card ≤ n - k₀ by dsimp only [m₁] at hcard_b; omega)
    linarith [hnk_eq]
  have hGneg_half : (Gneg.card : ℝ) ≤ (1 - δ) * (n : ℝ) / 2 := by
    have hsub : Gneg ⊆ univ.filter (fun i : Fin n ↦ k₀ + m₁ + 1 ≤ i.1) := fun i hi ↦ by
      refine mem_filter.mpr ⟨mem_univ i, ?_⟩; by_contra hlt; push Not at hlt
      linarith [not_le.mp (mem_filter.mp hi).2,
        antitone_sortedNormLoad x (Fin.le_def.mpr (by dsimp only; omega) : i ≤ ⟨k₀ + m₁, hidx_lt⟩)]
    have hcard_g := (card_le_card hsub).trans (card_filter_val_ge n (k₀ + m₁ + 1)).le
    have hr : 2 * (Gneg.card : ℝ) ≤ ((n - k₀ : ℕ) : ℝ) := by
      exact_mod_cast (show 2 * Gneg.card ≤ n - k₀ by dsimp only [m₁] at hcard_g; omega)
    linarith [hnk_eq]
  refine ⟨hB2_half, ?_⟩
  let P_heavy := univ.filter fun i : Fin n ↦ i.1 < k₀ + m₁ + 1
  have hheavy_pos : ∀ i ∈ P_heavy, z₂ ≤ sortedNormLoad x i := fun i hi ↦ by
    have := (mem_filter.mp hi).2
    exact antitone_sortedNormLoad x (Fin.le_def.mpr (by dsimp only; omega))
  have hholes : (1 + δ) * (n : ℝ) / 2 * z₂ ≤ ∑ i ∈ Gneg, -sortedNormLoad x i := by
    have hsum0 := sum_filter_add_sum_filter_not univ (fun i : Fin n ↦ 0 ≤ sortedNormLoad x i)
      (sortedNormLoad x); rw [sum_sortedNormLoad (by omega)] at hsum0
    have hheavy_sub : P_heavy ⊆ overBins x := fun i hi ↦
      mem_filter.mpr ⟨mem_univ i, hz₂_pos.le.trans (hheavy_pos i hi)⟩
    have hcard_r : (1 + δ) * (n : ℝ) / 2 ≤ (P_heavy.card : ℝ) := by
      rw [card_filter_val_lt (by omega)]
      have hr : (n : ℝ) + (k₀ : ℝ) ≤ 2 * ((k₀ + m₁ + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show n + k₀ ≤ 2 * (k₀ + m₁ + 1) by dsimp only [m₁]; omega)
      linarith [show (1 + δ) * (n : ℝ) = (n : ℝ) + (k₀ : ℝ) by
        dsimp only [δ]; field_simp [hn_pos.ne']]
    rw [sum_neg_distrib, show -(∑ i ∈ Gneg, sortedNormLoad x i) =
      ∑ i ∈ overBins x, sortedNormLoad x i by dsimp only [overBins, Gneg, underBins]; linarith]
    exact (mul_le_mul_of_nonneg_right hcard_r hz₂_pos.le).trans
      ((by simp : (P_heavy.card : ℝ) * z₂ = ∑ _i ∈ P_heavy, z₂).le.trans
        ((sum_le_sum hheavy_pos).trans
          (sum_le_sum_of_subset_of_nonneg hheavy_sub fun i hi _ ↦ (mem_filter.mp hi).2)))
  let M : ℝ := γ * z₂ * ((1 + δ) * (n : ℝ) / 2)
  have hM_pos : 0 < M := by positivity
  have hhalf_le_M : (1 - δ) * (n : ℝ) / 2 ≤ M := by
    have h1 : (1 - δ) / (1 + δ) < (1 - δ) / (2 * δ) :=
      div_lt_div_of_pos_left h1sub_pos (by positivity) (by linarith [hgrid.lt_one])
    have h3 := (div_lt_iff₀ (by linarith : 0 < 1 + δ)).mp (lt_trans h1 hz₂_large)
    dsimp only [M]; nlinarith [show 0 < (n : ℝ) / 2 by positivity]
  have hj1 := card_mul_exp_avg_le_sum_exp Gneg hGneg_ne (fun i ↦ -γ * sortedNormLoad x i)
  have hcard_pos : (0 : ℝ) < (Gneg.card : ℝ) := Nat.cast_pos.mpr hGneg_ne.card_pos
  have havg_ge : M / (Gneg.card : ℝ) ≤
      (∑ i ∈ Gneg, -γ * sortedNormLoad x i) / (Gneg.card : ℝ) := by
    refine div_le_div_of_nonneg_right ?_ hcard_pos.le
    rw [show (∑ i ∈ Gneg, -γ * sortedNormLoad x i) = γ * ∑ i ∈ Gneg, -sortedNormLoad x i by
      rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring]
    dsimp only [M]; linarith [mul_le_mul_of_nonneg_left hholes hγ.le]
  have hj2 : (Gneg.card : ℝ) * Real.exp (M / (Gneg.card : ℝ)) ≤
      ∑ i ∈ Gneg, underloadPotBin γ x i := by
    simp_rw [underloadPotBin_apply]
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr havg_ge) hcard_pos.le).trans hj1
  have hant := antitoneOn_mul_exp_div hM_pos ⟨hcard_pos, hGneg_half.trans hhalf_le_M⟩
    ⟨by positivity, hhalf_le_M⟩ hGneg_half
  have hexp_ratio : γ * z₂ + 1 ≤ M / ((1 - δ) * (n : ℝ) / 2) := by
    rw [show M / ((1 - δ) * (n : ℝ) / 2) = γ * z₂ + (γ * z₂ * (2 * δ)) / (1 - δ) by
      dsimp only [M]; field_simp [hn_pos.ne', h1sub_pos.ne']; ring]
    linarith [(lt_div_iff₀ h1sub_pos).mpr (show 1 * (1 - δ) < γ * z₂ * (2 * δ) by
      linarith [(div_lt_iff₀ (by positivity : 0 < 2 * δ)).mp hz₂_large])]
  have hexp_bound : Real.exp (γ * z₂) * (8 / 3) ≤ Real.exp (M / ((1 - δ) * (n : ℝ) / 2)) :=
    (mul_le_mul_of_nonneg_left eight_thirds_le_exp_one (Real.exp_nonneg _)).trans
      ((Real.exp_add (γ * z₂) 1).symm ▸ Real.exp_le_exp.mpr hexp_ratio)
  exact (mul_le_mul_of_nonneg_left hexp_bound (by positivity)).trans (hant.trans hj2)

private lemma caseA_B2_Gneg_le {n k₀ : ℕ} (hk1 : 1 ≤ k₀) (hkn : k₀ < n)
    {ε γ : ℝ} (hε : 0 < ε) (hγ : 0 < γ) {x : Fin n → ℝ}
    (hy0 : 0 ≤ sortedNormLoad x ⟨k₀ - 1, by omega⟩) :
    let δ : ℝ := (k₀ : ℝ) / (n : ℝ); let m₁ : ℕ := (n - k₀) / 2
    (∑ i ∈ (overBins x).filter (fun i ↦ ¬ i.1 < k₀ + m₁),
        overloadPotBin γ x i * (worstCaseProbVec δ ε i - 1 / (n : ℝ)) * γ) +
      (∑ i ∈ underBins x, underloadPotBin γ x i * (1 / (n : ℝ) - worstCaseProbVec δ ε i) * γ) ≤
      -(∑ i ∈ (overBins x).filter (fun i ↦ ¬ i.1 < k₀ + m₁),
          overloadPotBin γ x i * (γ * ε * δ / (4 * (n : ℝ)))) -
        (∑ i ∈ underBins x, underloadPotBin γ x i * (γ * ε * δ / (4 * (n : ℝ)))) +
        (driftKeyConst δ / 2) * γ * ε := by
  intro δ m₁
  let B₂ := (overBins x).filter fun i ↦ ¬ i.1 < k₀ + m₁; let Gneg := underBins x
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hgrid : IsGridQuantile n δ := isGridQuantile_iff.mpr ⟨k₀, hk1, hkn, rfl⟩
  have hδ_pos : 0 < δ := hgrid.pos; have hδ_lt1 : δ < 1 := hgrid.lt_one
  have h1sub_pos : 0 < 1 - δ := sub_pos.mpr hδ_lt1
  have hmul : (n : ℝ) * δ = (k₀ : ℝ) := mul_div_cancel₀ _ hn_pos.ne'
  have hnk_eq : ((n - k₀ : ℕ) : ℝ) = (1 - δ) * (n : ℝ) := by
    dsimp only [δ]; rw [Nat.cast_sub hkn.le]; field_simp [hn_pos.ne']
  let εt : ℝ := ε * δ / (1 - δ)
  have hεt_pos : 0 < εt := div_pos (mul_pos hε hδ_pos) h1sub_pos
  have hεδ_le : ε * δ ≤ εt := (le_div_iff₀ h1sub_pos).mpr
    (mul_le_of_le_one_right (mul_nonneg hε.le hδ_pos.le) (by linarith))
  have hc_pos : 0 < driftKeyConst δ := driftKeyConst_pos hgrid.mem_Ioo
  have hexp_le_c : 2 * (δ * Real.exp ((1 - δ) / (2 * δ))) ≤ driftKeyConst δ / 2 := by
    have harg : (1 - δ) / (2 * δ) ≤ 1 / (2 * δ * (1 - δ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [sq_nonneg δ]
    have h1 := mul_le_mul hδ_lt1.le (Real.exp_le_exp.mpr harg) (Real.exp_nonneg _) zero_le_one
    rw [driftKeyConst_def, show 4 * Real.exp (1 / (2 * δ * (1 - δ))) / (1 - δ) / 2 =
      2 * (Real.exp (1 / (2 * δ * (1 - δ))) / (1 - δ)) by ring]
    have h2 : Real.exp (1 / (2 * δ * (1 - δ))) ≤ Real.exp (1 / (2 * δ * (1 - δ))) / (1 - δ) := by
      rw [le_div_iff₀ h1sub_pos]; exact mul_le_of_le_one_right (Real.exp_nonneg _) (by linarith)
    linarith
  have hG_bound : ∑ i ∈ Gneg, underloadPotBin γ x i * (1 / (n : ℝ) - worstCaseProbVec δ ε i) * γ ≤
      -(∑ i ∈ Gneg, underloadPotBin γ x i * (γ * ε * δ / (4 * (n : ℝ)))) -
        (∑ i ∈ Gneg, underloadPotBin γ x i) * (3 * γ * εt / (4 * (n : ℝ))) := by
    have hpt : ∀ i ∈ Gneg,
        underloadPotBin γ x i * (1 / (n : ℝ) - worstCaseProbVec δ ε i) * γ ≤
          -(underloadPotBin γ x i * (γ * ε * δ / (4 * (n : ℝ)))) -
            underloadPotBin γ x i * (3 * γ * εt / (4 * (n : ℝ))) := fun i hi ↦ by
      have hk0_le : k₀ ≤ i.1 := by
        by_contra hlt_k; push Not at hlt_k
        exact (mem_filter.mp hi).2 (hy0.trans (antitone_sortedNormLoad x
          (Fin.le_def.mpr (by dsimp only; omega : i.1 ≤ (⟨k₀ - 1, by omega⟩ : Fin n).1))))
      have hnot : ¬ ((i.1 + 1 : ℝ) ≤ (n : ℝ) * δ) := by
        rw [hmul]; have : (k₀ : ℝ) < (i.1 + 1 : ℝ) := by exact_mod_cast (Nat.lt_succ_of_le hk0_le)
        linarith
      rw [worstCaseProbVec_apply, ite_eq_right hnot]
      change underloadPotBin γ x i * (1 / (n : ℝ) - (1 + εt) / (n : ℝ)) * γ ≤ _
      have hq := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (by linarith [mul_le_mul_of_nonneg_left hεδ_le hγ.le] : γ * ε * δ ≤ γ * εt)
        (by positivity : (0 : ℝ) ≤ 4 * (n : ℝ))) (underloadPotBin_pos γ x i).le
      linarith [show underloadPotBin γ x i * (1 / (n : ℝ) - (1 + εt) / (n : ℝ)) * γ =
        -(underloadPotBin γ x i * (γ * εt / (4 * (n : ℝ)))) -
          underloadPotBin γ x i * (3 * γ * εt / (4 * (n : ℝ))) by ring]
    refine (sum_le_sum hpt).trans_eq ?_
    rw [sum_sub_distrib, sum_neg_distrib, sum_mul]
  have hΨG_nn : 0 ≤ (∑ i ∈ Gneg, underloadPotBin γ x i) * (3 * γ * εt / (4 * (n : ℝ))) :=
    mul_nonneg (sum_nonneg fun i _ ↦ (underloadPotBin_pos γ x i).le) (by positivity)
  rcases B₂.eq_empty_or_nonempty with hB2_empty | ⟨i₀, hi₀⟩
  · change (∑ i ∈ B₂, _) + (∑ i ∈ Gneg, _) ≤ -(∑ i ∈ B₂, _) - (∑ i ∈ Gneg, _) + _
    rw [hB2_empty, sum_empty, sum_empty]
    linarith [hG_bound, show 0 ≤ (driftKeyConst δ / 2) * γ * ε by positivity]
  · have hidx_lt : k₀ + m₁ < n := lt_of_le_of_lt (not_lt.mp (mem_filter.mp hi₀).2) i₀.2
    let z₂ : ℝ := sortedNormLoad x ⟨k₀ + m₁, hidx_lt⟩
    have hB2_sum_raw := sum_le_neg_sum_add_card_mul B₂
      (fun i ↦ overloadPotBin γ x i * (worstCaseProbVec δ ε i - 1 / (n : ℝ)) * γ)
      (fun i ↦ overloadPotBin γ x i * (γ * ε * δ / (4 * (n : ℝ))))
      (Real.exp (γ * z₂) * (2 * γ * εt / (n : ℝ))) fun i hi ↦ by
        have hk_le : k₀ + m₁ ≤ i.1 := not_lt.mp (mem_filter.mp hi).2
        have h := tail_overload_pt_le hk1 hkn z₂ hε hγ (i := i) (by omega)
          (antitone_sortedNormLoad x (Fin.le_def.mpr (by dsimp only; exact hk_le)))
        have h32 : 3 * γ * εt / (2 * (n : ℝ)) ≤ 2 * γ * εt / (n : ℝ) := by
          rw [show 3 * γ * εt / (2 * (n : ℝ)) = (3 / 4 : ℝ) * (2 * γ * εt / (n : ℝ)) by ring]
          linarith [show 0 < 2 * γ * εt / (n : ℝ) by positivity]
        linarith [mul_le_mul_of_nonneg_left h32 (Real.exp_nonneg (γ * z₂))]
    by_cases hz₂_small : γ * z₂ ≤ (1 - δ) / (2 * δ)
    · have hB2_card_le : (B₂.card : ℝ) ≤ (1 - δ) * (n : ℝ) := by
        have hsub : B₂ ⊆ univ.filter (fun i : Fin n ↦ k₀ ≤ i.1) := fun i hi ↦ by
          have := not_lt.mp (mem_filter.mp hi).2; exact mem_filter.mpr ⟨mem_univ i, by omega⟩
        exact (Nat.cast_le.mpr ((card_le_card hsub).trans
          (card_filter_val_ge n k₀).le)).trans hnk_eq.le
      have hB2_term : (B₂.card : ℝ) * (Real.exp (γ * z₂) * (2 * γ * εt / (n : ℝ))) ≤
          (driftKeyConst δ / 2) * γ * ε := by
        refine (mul_le_mul hB2_card_le
          (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hz₂_small) (by positivity))
          (by positivity) (by positivity)).trans ?_
        rw [show ((1 - δ) * (n : ℝ)) * (Real.exp ((1 - δ) / (2 * δ)) * (2 * γ * εt / (n : ℝ))) =
          (2 * (δ * Real.exp ((1 - δ) / (2 * δ)))) * (γ * ε) by
          dsimp only [εt]; field_simp [hn_pos.ne', h1sub_pos.ne']]
        linarith [mul_le_mul_of_nonneg_right hexp_le_c (mul_nonneg hγ.le hε.le)]
      linarith [hG_bound]
    · push Not at hz₂_small
      obtain ⟨hB2_half, hΨ_jensen⟩ := caseA_large_z2_jensen hk1 hkn hγ hidx_lt hz₂_small
      change (B₂.card : ℝ) ≤ (1 - δ) * (n : ℝ) / 2 at hB2_half
      change ((1 - δ) * (n : ℝ) / 2) * (Real.exp (γ * z₂) * (8 / 3)) ≤
        ∑ i ∈ Gneg, underloadPotBin γ x i at hΨ_jensen
      have hB2_term : (B₂.card : ℝ) * (Real.exp (γ * z₂) * (2 * γ * εt / (n : ℝ))) ≤
          Real.exp (γ * z₂) * (γ * ε * δ) := by
        refine (mul_le_mul_of_nonneg_right hB2_half (by positivity)).trans_eq ?_
        dsimp only [εt]; field_simp [hn_pos.ne', h1sub_pos.ne']
      have h34 : Real.exp (γ * z₂) * (γ * ε * δ) ≤
          (∑ i ∈ Gneg, underloadPotBin γ x i) * (3 * γ * εt / (4 * (n : ℝ))) := by
        rw [show Real.exp (γ * z₂) * (γ * ε * δ) =
          (((1 - δ) * (n : ℝ) / 2) * (Real.exp (γ * z₂) * (8 / 3))) *
            (3 * γ * εt / (4 * (n : ℝ))) by
          dsimp only [εt]; field_simp [hn_pos.ne', h1sub_pos.ne']; ring]
        exact mul_le_mul_of_nonneg_right hΨ_jensen (by positivity)
      linarith [hG_bound, show 0 ≤ (driftKeyConst δ / 2) * γ * ε by positivity]

private lemma linearCoshDrift_worstCaseProbVec_le_caseA {n k₀ : ℕ} (hk1 : 1 ≤ k₀) (hkn : k₀ < n)
    {ε γ : ℝ} (hε : 0 < ε) (hγ : 0 < γ) {x : Fin n → ℝ}
    (hy0 : 0 ≤ sortedNormLoad x ⟨k₀ - 1, by omega⟩) :
    let δ : ℝ := (k₀ : ℝ) / (n : ℝ)
    linearCoshDrift γ (worstCaseProbVec δ ε) x ≤
      -coshPot γ x * (γ * ε * δ / (4 * (n : ℝ))) + driftKeyConst δ * γ * ε := by
  intro δ
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hgrid : IsGridQuantile n δ := isGridQuantile_iff.mpr ⟨k₀, hk1, hkn, rfl⟩
  have hδ_pos : 0 < δ := hgrid.pos; have hδ_lt1 : δ < 1 := hgrid.lt_one
  have h1sub_pos : 0 < 1 - δ := sub_pos.mpr hδ_lt1
  have hmul : (n : ℝ) * δ = (k₀ : ℝ) := mul_div_cancel₀ _ hn_pos.ne'
  have hnk_eq : ((n - k₀ : ℕ) : ℝ) = (1 - δ) * (n : ℝ) := by
    dsimp only [δ]; rw [Nat.cast_sub hkn.le]; field_simp [hn_pos.ne']
  let εt : ℝ := ε * δ / (1 - δ)
  have hεt_pos : 0 < εt := div_pos (mul_pos hε hδ_pos) h1sub_pos
  let m₁ : ℕ := (n - k₀) / 2
  let Over₁ := (overBins x).filter fun i ↦ i.1 < k₀ + m₁
  let Gpos := Over₁.filter fun i ↦ i.1 < k₀; let B₁ := Over₁.filter fun i ↦ ¬ i.1 < k₀
  have hGpos_eq : Gpos = univ.filter fun i : Fin n ↦ i.1 < k₀ := by
    ext i; simp only [Gpos, Over₁, overBins, mem_filter, mem_univ, true_and]
    refine ⟨fun h ↦ h.2, fun hik ↦ ⟨⟨?_, by omega⟩, hik⟩⟩
    exact hy0.trans (antitone_sortedNormLoad x (Fin.le_def.mpr (by dsimp only; omega)))
  have h4_le_c : 4 ≤ driftKeyConst δ := four_le_driftKeyConst hgrid.mem_Ioo
  have hfrac_le_c : 2 * (δ / (1 - δ)) ≤ driftKeyConst δ / 2 := by
    rw [driftKeyConst_def, show 4 * Real.exp (1 / (2 * δ * (1 - δ))) / (1 - δ) / 2 =
      2 * (Real.exp (1 / (2 * δ * (1 - δ))) / (1 - δ)) by ring]
    linarith [div_le_div_of_nonneg_right
      (hδ_lt1.le.trans (Real.one_le_exp (by positivity : 0 ≤ 1 / (2 * δ * (1 - δ))))) h1sub_pos.le]
  have hnondom_Over := sum_le_neg_sum_add_card_mul (overBins x)
    (fun i ↦ underloadPotBin γ x i * (1 / (n : ℝ) - worstCaseProbVec δ ε i) * γ)
    (fun i ↦ underloadPotBin γ x i * (γ * ε * δ / (4 * (n : ℝ))))
    ((driftKeyConst δ / 2) * γ * ε / (n : ℝ)) fun i hi ↦ by
      have h := change_of_dominant_overload hgrid.mem_Ioo hε.le hγ.le (mem_filter.mp hi).2
      linarith [div_le_div_of_nonneg_right
        (show 2 * γ * ε ≤ (driftKeyConst δ / 2) * γ * ε by nlinarith [mul_pos hγ hε]) hn_pos.le]
  have hnondom_Gneg := sum_le_neg_sum_add_card_mul (underBins x)
    (fun i ↦ overloadPotBin γ x i * (worstCaseProbVec δ ε i - 1 / (n : ℝ)) * γ)
    (fun i ↦ overloadPotBin γ x i * (γ * ε * δ / (4 * (n : ℝ))))
    ((driftKeyConst δ / 2) * γ * ε / (n : ℝ)) fun i hi ↦ by
      have h := change_of_dominant_underload hgrid.mem_Ioo hε.le hγ.le
        (not_le.mp (mem_filter.mp hi).2).le
      linarith [div_le_div_of_nonneg_right (show 2 * γ * εt ≤ (driftKeyConst δ / 2) * γ * ε by
        rw [show 2 * γ * εt = 2 * (δ / (1 - δ)) * (γ * ε) by dsimp only [εt]; ring]
        linarith [mul_le_mul_of_nonneg_right hfrac_le_c (mul_nonneg hγ.le hε.le)]) hn_pos.le]
  let idx₁ : Fin n := ⟨k₀ - 1, by omega⟩; let z₁ : ℝ := sortedNormLoad x idx₁
  have hG_sum := sum_le_neg_sum_add_card_mul Gpos
    (fun i ↦ overloadPotBin γ x i * (worstCaseProbVec δ ε i - 1 / (n : ℝ)) * γ)
    (fun i ↦ overloadPotBin γ x i * (γ * ε * δ / (4 * (n : ℝ))))
    (-Real.exp (γ * z₁) * (3 * γ * ε / (4 * (n : ℝ)))) fun i hi ↦ by
      have hi_lt : i.1 < k₀ := (mem_filter.mp hi).2
      rw [worstCaseProbVec_apply,
        ite_eq_left (by rw [hmul]; exact_mod_cast (Nat.succ_le_of_lt hi_lt))]
      have hΦ_ge : Real.exp (γ * z₁) ≤ overloadPotBin γ x i := by
        rw [overloadPotBin_apply]; exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (antitone_sortedNormLoad x (Fin.le_def.mpr (by dsimp only [idx₁]; omega))) hγ.le)
      have h2 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (mul_le_of_le_one_right (mul_nonneg hγ.le hε.le) hδ_lt1.le) (by positivity :
        (0 : ℝ) ≤ 4 * (n : ℝ))) (overloadPotBin_pos γ x i).le
      linarith [mul_le_mul_of_nonneg_right hΦ_ge (show 0 ≤ 3 * γ * ε / (4 * (n : ℝ)) by positivity),
        show overloadPotBin γ x i * ((1 - ε) / (n : ℝ) - 1 / (n : ℝ)) * γ =
          -overloadPotBin γ x i * (γ * ε / (4 * (n : ℝ))) -
            overloadPotBin γ x i * (3 * γ * ε / (4 * (n : ℝ))) by ring]
  rw [show Gpos.card = k₀ by rw [hGpos_eq, card_filter_val_lt hkn.le],
    show (k₀ : ℝ) * (-Real.exp (γ * z₁) * (3 * γ * ε / (4 * (n : ℝ)))) =
      -Real.exp (γ * z₁) * (3 * γ * ε * δ / 4) by dsimp only [δ]; field_simp [hn_pos.ne']] at hG_sum
  have hB1_sum := sum_le_neg_sum_add_card_mul B₁
    (fun i ↦ overloadPotBin γ x i * (worstCaseProbVec δ ε i - 1 / (n : ℝ)) * γ)
    (fun i ↦ overloadPotBin γ x i * (γ * ε * δ / (4 * (n : ℝ))))
    (Real.exp (γ * z₁) * (3 * γ * εt / (2 * (n : ℝ)))) fun i hi ↦ by
      have hik : k₀ ≤ i.1 := not_lt.mp (mem_filter.mp hi).2
      linarith [tail_overload_pt_le hk1 hkn z₁ hε hγ (i := i) hik
        (antitone_sortedNormLoad x (Fin.le_def.mpr (by dsimp only [idx₁]; omega)))]
  have hB1_term : (B₁.card : ℝ) * (Real.exp (γ * z₁) * (3 * γ * εt / (2 * (n : ℝ)))) ≤
      Real.exp (γ * z₁) * (3 * γ * ε * δ / 4) := by
    have hsub : B₁ ⊆ univ.filter (fun i : Fin n ↦ k₀ ≤ i.1 ∧ i.1 < k₀ + m₁) := fun i hi ↦
      mem_filter.mpr ⟨mem_univ i, not_lt.mp (mem_filter.mp hi).2,
        (mem_filter.mp (mem_filter.mp hi).1).2⟩
    have hcard_nat : B₁.card ≤ m₁ := by
      have := (card_le_card hsub).trans (card_filter_Ico_le n k₀ (k₀ + m₁)); omega
    have hcard_r : (B₁.card : ℝ) ≤ (1 - δ) * (n : ℝ) / 2 := by
      have : 2 * (m₁ : ℝ) ≤ ((n - k₀ : ℕ) : ℝ) := by exact_mod_cast Nat.mul_div_le (n - k₀) 2
      have : (B₁.card : ℝ) ≤ (m₁ : ℝ) := Nat.cast_le.mpr hcard_nat
      linarith [hnk_eq]
    refine (mul_le_mul_of_nonneg_right hcard_r (by positivity)).trans_eq ?_
    dsimp only [εt]; field_simp [hn_pos.ne', h1sub_pos.ne']; ring
  have hB2_Gneg := caseA_B2_Gneg_le hk1 hkn hε hγ hy0; dsimp only at hB2_Gneg
  have hover_4 := sum_univ_four_parts (fun i : Fin n ↦ 0 ≤ sortedNormLoad x i)
    (fun i ↦ i.1 < k₀ + m₁) (fun i ↦ i.1 < k₀)
    (fun i ↦ overloadPotBin γ x i * (worstCaseProbVec δ ε i - 1 / (n : ℝ)) * γ)
  have hpot_4 := sum_univ_four_parts (fun i : Fin n ↦ 0 ≤ sortedNormLoad x i)
    (fun i ↦ i.1 < k₀ + m₁) (fun i ↦ i.1 < k₀)
    (fun i ↦ overloadPotBin γ x i * (γ * ε * δ / (4 * (n : ℝ))))
  have hunder_2 := (sum_filter_add_sum_filter_not univ (fun i : Fin n ↦ 0 ≤ sortedNormLoad x i)
    (fun i ↦ underloadPotBin γ x i * (1 / (n : ℝ) - worstCaseProbVec δ ε i) * γ)).symm
  have hpot_2 := (sum_filter_add_sum_filter_not univ (fun i : Fin n ↦ 0 ≤ sortedNormLoad x i)
    (fun i ↦ underloadPotBin γ x i * (γ * ε * δ / (4 * (n : ℝ))))).symm
  have hcosh_pot : coshPot γ x * (γ * ε * δ / (4 * (n : ℝ))) =
      (∑ i, overloadPotBin γ x i * (γ * ε * δ / (4 * (n : ℝ)))) +
        ∑ i, underloadPotBin γ x i * (γ * ε * δ / (4 * (n : ℝ))) := by
    rw [coshPot_def, add_mul, overloadPot_def, sum_mul, underloadPot_def, sum_mul]
  have hcards : (((overBins x).card : ℝ) + ((underBins x).card : ℝ)) *
      ((driftKeyConst δ / 2) * γ * ε / (n : ℝ)) = (driftKeyConst δ / 2) * γ * ε := by
    have h1 := sum_filter_add_sum_filter_not univ (fun i : Fin n ↦ 0 ≤ sortedNormLoad x i)
      (fun _ ↦ (1 : ℝ))
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h1
    change (((overBins x).card : ℝ) + ((underBins x).card : ℝ)) = (n : ℝ) at h1
    rw [h1]; field_simp [hn_pos.ne']
  rw [linearCoshDrift_def, linearOverloadDrift_def, linearUnderloadDrift_def]
  dsimp only [overBins, underBins, Over₁, Gpos, B₁] at *; linarith

/-- Worst-case linear hyperbolic cosine drift bound on any discrete grid quantile $\delta$ for
all $\varepsilon > 0$ and $\gamma > 0$. -/
theorem linearCoshDrift_worstCaseProbVec_le {n : ℕ} {δ ε γ : ℝ} (hgrid : IsGridQuantile n δ)
    (hε : 0 < ε) (hγ : 0 < γ) (x : Fin n → ℝ) :
    linearCoshDrift γ (worstCaseProbVec δ ε) x ≤
      -coshPot γ x * (γ * ε * δ / (4 * (n : ℝ))) + driftKeyConst δ * γ * ε := by
  obtain ⟨k₀, hk1, hkn, rfl⟩ := isGridQuantile_iff.mp hgrid
  let δ₀ : ℝ := (k₀ : ℝ) / (n : ℝ); have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hgrid0 : IsGridQuantile n δ₀ := isGridQuantile_iff.mpr ⟨k₀, hk1, hkn, rfl⟩
  have hδ0_pos : 0 < δ₀ := hgrid0.pos; have h1sub_pos : 0 < 1 - δ₀ := sub_pos.mpr hgrid0.lt_one
  by_cases hyA : 0 ≤ sortedNormLoad x ⟨k₀ - 1, by omega⟩
  · exact linearCoshDrift_worstCaseProbVec_le_caseA hk1 hkn hε hγ hyA
  · push Not at hyA; let k₀' : ℕ := n - k₀; let ε' : ℝ := ε * δ₀ / (1 - δ₀)
    have hδ'_eq : 1 - δ₀ = (k₀' : ℝ) / (n : ℝ) := by
      dsimp only [δ₀, k₀']; rw [Nat.cast_sub hkn.le]; field_simp [hn_pos.ne']
    have hyB : 0 ≤ sortedNormLoad (-x) ⟨k₀' - 1, by omega⟩ := by
      rw [sortedNormLoad_neg, show Fin.rev (⟨k₀' - 1, by omega⟩ : Fin n) = ⟨k₀, hkn⟩ by
        ext; rw [Fin.val_rev]; dsimp only [k₀']; omega]
      linarith [antitone_sortedNormLoad x
        (Fin.le_def.mpr (by dsimp only; omega) : (⟨k₀ - 1, by omega⟩ : Fin n) ≤ ⟨k₀, hkn⟩)]
    have hB0 := linearCoshDrift_worstCaseProbVec_le_caseA (by omega : 1 ≤ k₀') (by omega : k₀' < n)
      (div_pos (mul_pos hε hδ0_pos) h1sub_pos) hγ hyB
    dsimp only at hB0; rw [← hδ'_eq, coshPot_neg] at hB0
    have hfirst_eq : γ * ε' * (1 - δ₀) / (4 * (n : ℝ)) = γ * ε * δ₀ / (4 * (n : ℝ)) := by
      rw [show γ * ε' * (1 - δ₀) = γ * (ε' * (1 - δ₀)) by ring,
        show ε' * (1 - δ₀) = ε * δ₀ from div_mul_cancel₀ _ h1sub_pos.ne']; ring
    have hconst_eq : driftKeyConst (1 - δ₀) * γ * ε' = driftKeyConst δ₀ * γ * ε := by
      rw [driftKeyConst_def, driftKeyConst_def, show 1 - (1 - δ₀) = δ₀ by ring,
        show 2 * (1 - δ₀) * δ₀ = 2 * δ₀ * (1 - δ₀) by ring]
      dsimp only [ε']; field_simp [hδ0_pos.ne', h1sub_pos.ne']
    rw [hfirst_eq, hconst_eq] at hB0
    change linearCoshDrift γ (worstCaseProbVec δ₀ ε) x ≤
      -coshPot γ x * (γ * ε * δ₀ / (4 * (n : ℝ))) + driftKeyConst δ₀ * γ * ε
    rw [linearCoshDrift_worstCaseProbVec_eq_neg hgrid0 ε γ x]; exact hB0

/-- Deterministic key drift inequality on any discrete grid quantile $\delta \in \{1/n, \dots,
(n-1)/n\}$ for every probability vector satisfying $\mathcal{C}_1(\delta, \varepsilon)$. -/
theorem linearCoshDrift_le_of_isGridQuantile {n : ℕ} {δ ε γ : ℝ} (hgrid : IsGridQuantile n δ)
    (hγ : 0 < γ) {p : Fin n → ℝ} (hp : IsProbVec p) (hc1 : IsCondC1 δ ε p) (x : Fin n → ℝ) :
    linearCoshDrift γ p x ≤
      -coshPot γ x * (γ * ε * δ / (4 * (n : ℝ))) + driftKeyConst δ * γ * ε :=
  (linearCoshDrift_le_worstCaseProbVec hgrid hγ.le hp hc1 x).trans
    (linearCoshDrift_worstCaseProbVec_le hgrid hc1.ε_mem_Ioo.1 hγ x)

/-- Explicit positive additive constant for the real-quantile key drift inequality when rounding
$\delta \in (0, 1)$ with $n \delta \ge 1$ to $\delta_n = \lfloor n \delta \rfloor / n$. -/
noncomputable def driftKeyRealConst (δ : ℝ) : ℝ := 4 * Real.exp (1 / (δ * (1 - δ))) / (1 - δ)

lemma driftKeyRealConst_def (δ : ℝ) :
    driftKeyRealConst δ = 4 * Real.exp (1 / (δ * (1 - δ))) / (1 - δ) := by rfl
theorem driftKeyRealConst_pos {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) : 0 < driftKeyRealConst δ := by
  have h1sub : 0 < 1 - δ := sub_pos.mpr hδ.2; rw [driftKeyRealConst_def]; positivity

theorem driftKeyConst_gridQuantileOf_le {n : ℕ} {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1)
    (hnδ : 1 ≤ (n : ℝ) * δ) : driftKeyConst (gridQuantileOf n δ) ≤ driftKeyRealConst δ := by
  obtain ⟨hgrid, hgt, hle⟩ := isGridQuantile_gridQuantileOf hδ.2 hnδ
  let d := gridQuantileOf n δ
  have h1sub_d : 0 < 1 - d := sub_pos.mpr hgrid.lt_one
  have h1sub_δ : 0 < 1 - δ := sub_pos.mpr hδ.2
  have hden : δ * (1 - δ) ≤ 2 * d * (1 - d) :=
    (mul_le_mul_of_nonneg_right (by linarith) h1sub_δ.le).trans
      (mul_le_mul_of_nonneg_left (by linarith) (by have := hgrid.pos; positivity))
  have hexp := Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_left zero_le_one (mul_pos hδ.1 h1sub_δ) hden)
  rw [driftKeyConst_def, driftKeyRealConst_def]
  exact (div_le_div_of_nonneg_right (by linarith) h1sub_d.le).trans
    (div_le_div_of_nonneg_left (by positivity) h1sub_δ (by linarith))

/-- Real-quantile version of the deterministic key drift inequality for $\delta \in (0, 1)$ with
$n \delta \ge 1$ and $p$ satisfying $\mathcal{C}_1(\delta, \varepsilon)$. -/
theorem linearCoshDrift_le_of_isCondC1 {n : ℕ} {δ ε γ : ℝ} (hγ : 0 < γ) {p : Fin n → ℝ}
    (hp : IsProbVec p) (hc1 : IsCondC1 δ ε p) (hnδ : 1 ≤ (n : ℝ) * δ) (x : Fin n → ℝ) :
    linearCoshDrift γ p x ≤
      -coshPot γ x * (γ * ε * δ / (8 * (n : ℝ))) + driftKeyRealConst δ * γ * ε := by
  obtain ⟨hgrid, ⟨hgt, _⟩, hc1_grid⟩ := hc1.to_gridQuantile hp hnδ
  have hmain := linearCoshDrift_le_of_isGridQuantile hgrid hγ hp hc1_grid x
  have hε_pos : 0 < ε := hc1.ε_mem_Ioo.1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hp.pos_len
  have hdrop : coshPot γ x * (γ * ε * δ / (8 * (n : ℝ))) ≤
      coshPot γ x * (γ * ε * gridQuantileOf n δ / (4 * (n : ℝ))) := by
    refine mul_le_mul_of_nonneg_left ?_ (coshPot_nonneg γ x)
    rw [show γ * ε * δ / (8 * (n : ℝ)) = γ * ε * (δ / 2) / (4 * (n : ℝ)) by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hgt.le (by positivity))
      (by positivity)
  linarith [hmain, hdrop, mul_le_mul_of_nonneg_right (driftKeyConst_gridQuantileOf_le hc1.δ_mem_Ioo
    hnδ) (mul_nonneg hγ.le hε_pos.le)]

end Papers.arxiv_2308_11083

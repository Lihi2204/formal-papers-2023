module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Khartov, I. A. Limar, "Asymptotic
   analysis in multivariate worst case approximation with Gaussian kernels", arXiv:2306.14239
   (v1), https://arxiv.org/abs/2306.14239. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_14239.MGFCalculus

/-!
# Poisson Limit Theorem for Optimally Tilted Geometric Sums

This module establishes Proposition 1 (`\label{prop-poisson}`) of Khartov and Limar: for any
fixed `γ > 0`, `ε ∈ (0, 1)`, and `m : ℕ`, the point probability
`ℙ(∑_{j < d} U_j^{(ν_{d, ε})} = m |ln ω|)` converges to the Poisson mass
`exp (-c_ω |ln ε²|) * (c_ω |ln ε²|) ^ m / m!` at the quantitative rate `O(1 / d)` as `d → ∞`.

## Main declarations

- `Papers.«arxiv-2306.14239».choose_add_sub_one_eq_prod`: representation of
  `Nat.choose (m + d - 1) m` as `(∏ j ∈ Finset.range m, (1 + j / d)) / m! * d ^ m` for `0 < d`.
- `Papers.«arxiv-2306.14239».prod_one_add_div_sub_isBigO`: quantitative `O(1 / d)` convergence of
  `∏ j ∈ Finset.range m, (1 + j / d)` to `1`.
- `Papers.«arxiv-2306.14239».one_add_div_zpow_sub_isBigO`: quantitative `O(1 / d)` convergence of
  `(1 + c / d) ^ (-m)` to `1`.
- `Papers.«arxiv-2306.14239».one_add_div_pow_sub_exp_isBigO`: quantitative `O(1 / d)` convergence
  of `(1 + c / d) ^ d` to `Real.exp c`.
- `Papers.«arxiv-2306.14239».one_add_div_zpow_neg_self_sub_exp_isBigO`: quantitative `O(1 / d)`
  convergence of `(1 + c / d) ^ (-d)` to `Real.exp (-c)`.
- `Papers.«arxiv-2306.14239».tiltedSum_prob_isBigO`: Proposition 1 for general `d`-indexed
  independent families `U d : Fin d → Ω d → ℝ`.
- `Papers.«arxiv-2306.14239».proposition_poisson`: faithful Proposition 1 for `ν`-indexed
  sequences `U ν : ℕ → Ω ν → ℝ` specialized at `ν = nuOpt d γ ε`.
- `Papers.«arxiv-2306.14239».proposition_poisson_canonical`: specialization of
  `proposition_poisson` to the canonical product probability space `geomInfSpace` and coordinate
  variables `canonicalGeomRV`.

## Source correspondence

- `main.tex` (`arXiv:2306.14239v1`):
  - Section 3 (`\label{prop-poisson}`, lines 452–509): `choose_add_sub_one_eq_prod`,
    `prod_one_add_div_sub_isBigO`, `one_add_div_zpow_sub_isBigO`,
    `one_add_div_zpow_neg_self_sub_exp_isBigO`, `tiltedSum_prob_isBigO`, `proposition_poisson`,
    `proposition_poisson_canonical`.
  - Section 4 (line 662): `one_add_div_pow_sub_exp_isBigO`.
-/

public section

namespace Papers.arxiv_2306_14239

open Filter MeasureTheory ProbabilityTheory Real Set

/-! ### Combinatorial Identity and Product Rate -/

/-- Exact product representation of the multichoose binomial coefficient
`(m + d - 1).choose m = (∏ j ∈ Finset.range m, (1 + j / d)) / m! * d ^ m` for `0 < d`. -/
theorem choose_add_sub_one_eq_prod {d : ℕ} (hd : 0 < d) (m : ℕ) :
    (Nat.choose (m + d - 1) m : ℝ) =
      (∏ j ∈ Finset.range m, ((1 : ℝ) + (j : ℝ) / (d : ℝ))) / (m.factorial : ℝ) * (d : ℝ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have hsub : m + 1 + d - 1 = (m + d - 1) + 1 := by omega
    have hchooseN : Nat.choose (m + 1 + d - 1) (m + 1) * (m + 1) =
        (m + d) * Nat.choose (m + d - 1) m := by
      rw [hsub, ← Nat.add_one_mul_choose_eq (m + d - 1) m]
      congr 1
      omega
    have hchooseR : (Nat.choose (m + 1 + d - 1) (m + 1) : ℝ) =
        ((m : ℝ) + (d : ℝ)) * (Nat.choose (m + d - 1) m : ℝ) / ((m : ℝ) + 1) := by
      rw [eq_div_iff hm1]
      exact_mod_cast hchooseN
    rw [hchooseR, ih, Finset.prod_range_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one, pow_succ]
    field_simp
    ring

private lemma inv_natCast_isBigO_one :
    (fun d : ℕ ↦ (d : ℝ)⁻¹) =O[atTop] fun _ : ℕ ↦ (1 : ℝ) := by
  refine Asymptotics.isBigO_of_le atTop fun d ↦ ?_
  rw [Real.norm_eq_abs, norm_one, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg d))]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · norm_num
  · exact inv_le_one_of_one_le₀ (by exact_mod_cast hd)

private lemma isBigO_mul_sub_of_sub_isBigO {α : Type*} {l : Filter α} {f₁ f₂ g : α → ℝ}
    {L₁ L₂ : ℝ} (hg : g =O[l] fun _ ↦ (1 : ℝ))
    (hf₁ : (fun x ↦ f₁ x - L₁) =O[l] g) (hf₂ : (fun x ↦ f₂ x - L₂) =O[l] g) :
    (fun x ↦ f₁ x * f₂ x - L₁ * L₂) =O[l] g := by
  have hf₂_bd : f₂ =O[l] fun _ ↦ (1 : ℝ) := by
    have hadd : (fun x ↦ (f₂ x - L₂) + L₂) =O[l] fun _ ↦ (1 : ℝ) :=
      (hf₂.trans hg).add (Asymptotics.isBigO_const_one ℝ L₂ l)
    exact hadd.congr_left fun x ↦ sub_add_cancel (f₂ x) L₂
  have h1 : (fun x ↦ (f₁ x - L₁) * f₂ x) =O[l] g :=
    (hf₁.mul hf₂_bd).congr_right fun x ↦ mul_one (g x)
  have h2 : (fun x ↦ L₁ * (f₂ x - L₂)) =O[l] g := hf₂.const_mul_left L₁
  exact (h1.add h2).congr_left fun x ↦ by ring

/-- For any fixed `m : ℕ`, `∏ j ∈ Finset.range m, (1 + j / d) = 1 + O(1 / d)` as `d → ∞`. -/
theorem prod_one_add_div_sub_isBigO (m : ℕ) :
    (fun d : ℕ ↦ ∏ j ∈ Finset.range m, ((1 : ℝ) + (j : ℝ) / (d : ℝ)) - 1) =O[atTop]
      fun d : ℕ ↦ (d : ℝ)⁻¹ := by
  induction m with
  | zero =>
    simpa only [Finset.range_zero, Finset.prod_empty, sub_self] using
      Asymptotics.isBigO_zero (fun d : ℕ ↦ (d : ℝ)⁻¹) atTop
  | succ m ih =>
    have hstep : (fun d : ℕ ↦ ((1 : ℝ) + (m : ℝ) / (d : ℝ)) - 1) =O[atTop]
        fun d : ℕ ↦ (d : ℝ)⁻¹ := by
      refine ((Asymptotics.isBigO_refl (fun d : ℕ ↦ (d : ℝ)⁻¹) atTop).const_mul_left
        (m : ℝ)).congr_left fun d ↦ ?_
      ring
    have hmul := isBigO_mul_sub_of_sub_isBigO inv_natCast_isBigO_one ih hstep
    simpa only [Finset.prod_range_succ, mul_one] using hmul

/-! ### Quantitative `O(1 / d)` Exponential and Power Rates -/

private lemma abs_log_one_add_sub_self_le {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.log (1 + x) - x| ≤ x ^ 2 := by
  have hx' := abs_le.mp hx
  have h1x : 0 < 1 + x := by linarith
  have hz : ‖(x : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    linarith
  have hbound := Complex.norm_log_one_add_sub_self_le hz
  have hcast : Complex.log (1 + (x : ℂ)) - (x : ℂ) = ((Real.log (1 + x) - x : ℝ) : ℂ) := by
    rw [show (1 : ℂ) + (x : ℂ) = ((1 + x : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_log h1x.le]
    push_cast
    ring
  rw [hcast, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs] at hbound
  have hinv : (1 - |x|)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  calc
    |Real.log (1 + x) - x| ≤ |x| ^ 2 * (1 - |x|)⁻¹ / 2 := hbound
    _ ≤ |x| ^ 2 * 2 / 2 := by gcongr
    _ = x ^ 2 := by rw [sq_abs]; ring

private lemma abs_exp_sub_exp_le_of_abs_sub_le_one {a b : ℝ} (h : |a - b| ≤ 1) :
    |Real.exp a - Real.exp b| ≤ 2 * Real.exp b * |a - b| := by
  have heq : Real.exp a - Real.exp b = Real.exp b * (Real.exp (a - b) - 1) := by
    rw [mul_sub, mul_one, ← Real.exp_add, add_sub_cancel]
  rw [heq, abs_mul, abs_of_pos (Real.exp_pos b)]
  have h1 := Real.abs_exp_sub_one_le h
  nlinarith [Real.exp_pos b]

private lemma eventually_one_add_div_bounds (c : ℝ) :
    ∀ᶠ d : ℕ in atTop,
      0 < (d : ℝ) ∧ |c / (d : ℝ)| ≤ 1 / 2 ∧ 1 / 2 ≤ 1 + c / (d : ℝ) := by
  filter_upwards [eventually_ge_atTop (Nat.ceil (2 * |c|) + 1)] with d hd
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have h2c : 2 * |c| ≤ (d : ℝ) :=
    (Nat.le_ceil (2 * |c|)).trans (by exact_mod_cast Nat.le_of_succ_le hd)
  have hcd : |c / (d : ℝ)| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hd_pos, div_le_iff₀ hd_pos]
    linarith
  exact ⟨hd_pos, hcd, by linarith [(abs_le.mp hcd).1]⟩

private lemma one_add_div_inv_sub_isBigO (c : ℝ) :
    (fun d : ℕ ↦ (1 + c / (d : ℝ))⁻¹ - 1) =O[atTop] fun d : ℕ ↦ (d : ℝ)⁻¹ := by
  refine Asymptotics.IsBigO.of_bound (2 * |c|) ?_
  filter_upwards [eventually_one_add_div_bounds c] with d ⟨hd_pos, _, hden⟩
  have hne : 1 + c / (d : ℝ) ≠ 0 := by linarith
  have heq : (1 + c / (d : ℝ))⁻¹ - 1 = -(c / (d : ℝ)) / (1 + c / (d : ℝ)) :=
    (eq_div_iff hne).mpr (by rw [sub_mul, inv_mul_cancel₀ hne, one_mul]; ring)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, heq, abs_div, abs_neg, abs_div, abs_of_pos hd_pos,
    abs_of_pos (by linarith : 0 < 1 + c / (d : ℝ)), abs_of_pos (inv_pos.mpr hd_pos)]
  calc
    |c| / (d : ℝ) / (1 + c / (d : ℝ)) ≤ |c| / (d : ℝ) / (1 / 2) := by gcongr
    _ = 2 * |c| * (d : ℝ)⁻¹ := by ring

/-- For any `m : ℕ` and `c : ℝ`, `(1 + c / d) ^ (-m) = 1 + O(1 / d)` as `d → ∞`. -/
theorem one_add_div_zpow_sub_isBigO (m : ℕ) (c : ℝ) :
    (fun d : ℕ ↦ (1 + c / (d : ℝ)) ^ (-(m : ℤ)) - 1) =O[atTop] fun d : ℕ ↦ (d : ℝ)⁻¹ := by
  induction m with
  | zero =>
    simpa only [Nat.cast_zero, neg_zero, zpow_zero, sub_self] using
      Asymptotics.isBigO_zero (fun d : ℕ ↦ (d : ℝ)⁻¹) atTop
  | succ m ih =>
    have hmul := isBigO_mul_sub_of_sub_isBigO inv_natCast_isBigO_one ih
      (one_add_div_inv_sub_isBigO c)
    refine hmul.congr_left fun d ↦ ?_
    congr 1
    · rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, pow_succ, mul_inv]
    · exact mul_one 1

private lemma exp_mul_log_one_add_div_sub_exp_isBigO (c s : ℝ) :
    (fun d : ℕ ↦ Real.exp (s * (d : ℝ) * Real.log (1 + c / (d : ℝ))) - Real.exp (s * c)) =O[atTop]
      fun d : ℕ ↦ (d : ℝ)⁻¹ := by
  refine Asymptotics.IsBigO.of_bound (2 * Real.exp (s * c) * |s| * c ^ 2) ?_
  filter_upwards [eventually_one_add_div_bounds c,
    eventually_ge_atTop (Nat.ceil (|s| * c ^ 2) + 1)] with d ⟨hd_pos, hcd, _⟩ hd_sc
  have hsc : |s| * c ^ 2 ≤ (d : ℝ) :=
    (Nat.le_ceil (|s| * c ^ 2)).trans (by exact_mod_cast Nat.le_of_succ_le hd_sc)
  have hlog : |Real.log (1 + c / (d : ℝ)) - c / (d : ℝ)| ≤ (c / (d : ℝ)) ^ 2 :=
    abs_log_one_add_sub_self_le hcd
  have hdiff_eq : s * (d : ℝ) * Real.log (1 + c / (d : ℝ)) - s * c =
      s * (d : ℝ) * (Real.log (1 + c / (d : ℝ)) - c / (d : ℝ)) := by
    field_simp
  have hdiff_bound : |s * (d : ℝ) * Real.log (1 + c / (d : ℝ)) - s * c| ≤
      |s| * c ^ 2 * (d : ℝ)⁻¹ := by
    rw [hdiff_eq, abs_mul, abs_mul, abs_of_pos hd_pos]
    calc
      |s| * (d : ℝ) * |Real.log (1 + c / (d : ℝ)) - c / (d : ℝ)|
          ≤ |s| * (d : ℝ) * (c / (d : ℝ)) ^ 2 := by gcongr
      _ = |s| * c ^ 2 * (d : ℝ)⁻¹ := by
          rw [div_pow]
          field_simp
  have hle1 : |s * (d : ℝ) * Real.log (1 + c / (d : ℝ)) - s * c| ≤ 1 := by
    refine hdiff_bound.trans ?_
    rw [← div_eq_mul_inv, div_le_one hd_pos]
    exact hsc
  have hexp := abs_exp_sub_exp_le_of_abs_sub_le_one hle1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd_pos)]
  calc
    |Real.exp (s * (d : ℝ) * Real.log (1 + c / (d : ℝ))) - Real.exp (s * c)|
        ≤ 2 * Real.exp (s * c) * |s * (d : ℝ) * Real.log (1 + c / (d : ℝ)) - s * c| := hexp
    _ ≤ 2 * Real.exp (s * c) * (|s| * c ^ 2 * (d : ℝ)⁻¹) := by gcongr
    _ = 2 * Real.exp (s * c) * |s| * c ^ 2 * (d : ℝ)⁻¹ := by ring

/-- For any `c : ℝ`, `(1 + c / d) ^ d = exp c + O(1 / d)` as `d → ∞`. -/
theorem one_add_div_pow_sub_exp_isBigO (c : ℝ) :
    (fun d : ℕ ↦ (1 + c / (d : ℝ)) ^ d - Real.exp c) =O[atTop] fun d : ℕ ↦ (d : ℝ)⁻¹ := by
  refine (exp_mul_log_one_add_div_sub_exp_isBigO c 1).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_one_add_div_bounds c] with d ⟨_, _, hden⟩
  have h1pos : 0 < 1 + c / (d : ℝ) := by linarith
  rw [one_mul, one_mul, ← Real.rpow_natCast (1 + c / (d : ℝ)) d, Real.rpow_def_of_pos h1pos,
    mul_comm]

/-- For any `c : ℝ`, `(1 + c / d) ^ (-d) = exp (-c) + O(1 / d)` as `d → ∞`. -/
theorem one_add_div_zpow_neg_self_sub_exp_isBigO (c : ℝ) :
    (fun d : ℕ ↦ (1 + c / (d : ℝ)) ^ (-(d : ℤ)) - Real.exp (-c)) =O[atTop]
      fun d : ℕ ↦ (d : ℝ)⁻¹ := by
  refine (exp_mul_log_one_add_div_sub_exp_isBigO c (-1)).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_one_add_div_bounds c] with d ⟨_, _, hden⟩
  have h1pos : 0 < 1 + c / (d : ℝ) := by linarith
  rw [zpow_neg, zpow_natCast, ← Real.rpow_natCast (1 + c / (d : ℝ)) d,
    Real.rpow_def_of_pos h1pos, ← Real.exp_neg, neg_one_mul, neg_one_mul, neg_mul,
    mul_comm (d : ℝ)]

/-! ### Quantitative Poisson Limit for Tilted Sums -/

/-- Quantitative Poisson limit for general `d`-indexed independent families of exponentially tilted
random variables at `ν_{d, ε}`: for fixed `γ > 0`, `ε ∈ (0, 1)`, and `m : ℕ`, the point mass
`ℙ(∑ j, U d j = m |ln ω|)` approaches `exp (-c_ω |ln ε²|) * (c_ω |ln ε²|) ^ m / m!` at rate
`O(1 / d)`. -/
theorem tiltedSum_prob_isBigO {Ω : ℕ → Type*} [∀ d, MeasurableSpace (Ω d)]
    {P : ∀ d, Measure (Ω d)} {U : ∀ d, Fin d → Ω d → ℝ}
    (hU_indep : ∀ d, 0 < d → iIndepFun (U d) (P d))
    (hU_meas : ∀ d j, Measurable (U d j)) {γ ε : ℝ} (hγ : 0 < γ) (hε : ε ∈ Ioo 0 1)
    (hU_pmf : ∀ d, 0 < d → ∀ (j : Fin d) (k : ℕ),
      (P d).real {x | U d j x = (k : ℝ) * |Real.log (omega γ)|} =
        tiltedAtomPMF γ (nuOpt d γ ε) k)
    (m : ℕ) :
    (fun d : ℕ ↦
      (P d).real {x | ∑ j : Fin d, U d j x = (m : ℝ) * |Real.log (omega γ)|} -
        Real.exp (-(cOmega γ * |Real.log (ε ^ 2)|)) *
          (cOmega γ * |Real.log (ε ^ 2)|) ^ m / (m.factorial : ℝ)) =O[atTop]
      fun d : ℕ ↦ (d : ℝ)⁻¹ := by
  let c : ℝ := cOmega γ * |Real.log (ε ^ 2)|
  have h12 : (fun d : ℕ ↦
      (∏ j ∈ Finset.range m, ((1 : ℝ) + (j : ℝ) / (d : ℝ))) *
        (1 + c / (d : ℝ)) ^ (-(m : ℤ)) - 1) =O[atTop] fun d : ℕ ↦ (d : ℝ)⁻¹ := by
    simpa only [mul_one] using isBigO_mul_sub_of_sub_isBigO inv_natCast_isBigO_one
      (prod_one_add_div_sub_isBigO m) (one_add_div_zpow_sub_isBigO m c)
  have h123 : (fun d : ℕ ↦
      (∏ j ∈ Finset.range m, ((1 : ℝ) + (j : ℝ) / (d : ℝ))) *
        (1 + c / (d : ℝ)) ^ (-(m : ℤ)) *
        (1 + c / (d : ℝ)) ^ (-(d : ℤ)) - Real.exp (-c)) =O[atTop] fun d : ℕ ↦ (d : ℝ)⁻¹ := by
    simpa only [one_mul] using isBigO_mul_sub_of_sub_isBigO inv_natCast_isBigO_one h12
      (one_add_div_zpow_neg_self_sub_exp_isBigO c)
  have hscaled := h123.const_mul_left (c ^ m / (m.factorial : ℝ))
  refine hscaled.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 1] with d hd1
  have hd : 0 < d := hd1
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [prob_tiltedSum_nuOpt_eq hd (hU_indep d hd) (hU_meas d) hγ hε (hU_pmf d hd) m,
    choose_add_sub_one_eq_prod hd m, div_pow]
  dsimp only [c]
  field_simp

/-- Quantitative Poisson limit for a `ν`-indexed family of sequences of independent identically
tilted random variables `(U ν j)_{j : ℕ}` (`ν < 1`) evaluated at the optimal tilting parameter
`ν_{d, ε} = nuOpt d γ ε`. -/
theorem proposition_poisson {Ω : ℝ → Type*} [∀ ν, MeasurableSpace (Ω ν)]
    {P : ∀ ν, Measure (Ω ν)} {U : ∀ ν, ℕ → Ω ν → ℝ}
    (hU_indep : ∀ ν < 1, iIndepFun (U ν) (P ν))
    (hU_meas : ∀ ν < 1, ∀ j, Measurable (U ν j)) {γ ε : ℝ} (hγ : 0 < γ) (hε : ε ∈ Ioo 0 1)
    (hU_pmf : ∀ ν < 1, ∀ (j k : ℕ),
      (P ν).real {x | U ν j x = (k : ℝ) * |Real.log (omega γ)|} = tiltedAtomPMF γ ν k)
    (m : ℕ) :
    (fun d : ℕ ↦
      (P (nuOpt d γ ε)).real
          {x | ∑ j ∈ Finset.range d, U (nuOpt d γ ε) j x = (m : ℝ) * |Real.log (omega γ)|} -
        Real.exp (-(cOmega γ * |Real.log (ε ^ 2)|)) *
          (cOmega γ * |Real.log (ε ^ 2)|) ^ m / (m.factorial : ℝ)) =O[atTop]
      fun d : ℕ ↦ (d : ℝ)⁻¹ := by
  have hfin := tiltedSum_prob_isBigO
    (Ω := fun d : ℕ ↦ Ω (nuOpt d γ ε))
    (P := fun d : ℕ ↦ P (nuOpt d γ ε))
    (U := fun d : ℕ ↦ fun j : Fin d ↦ U (nuOpt d γ ε) j.val)
    (fun d hd ↦ (hU_indep _ (nuOpt_lt_one hd hγ hε)).precomp Fin.val_injective)
    (fun d j ↦ by
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · exact j.elim0
      · exact hU_meas _ (nuOpt_lt_one hd hγ hε) j.val)
    hγ hε
    (fun d hd j k ↦ hU_pmf _ (nuOpt_lt_one hd hγ hε) j.val k)
    m
  refine hfin.congr_left fun d ↦ ?_
  have hsum (x : Ω (nuOpt d γ ε)) :
      ∑ j : Fin d, U (nuOpt d γ ε) j.val x = ∑ j ∈ Finset.range d, U (nuOpt d γ ε) j x :=
    Fin.sum_univ_eq_sum_range (fun j ↦ U (nuOpt d γ ε) j x) d
  simp_rw [hsum]

/-- Specialization of `proposition_poisson` to the canonical infinite product probability space
`geomInfSpace` and coordinate variables `canonicalGeomRV`. -/
theorem proposition_poisson_canonical {γ ε : ℝ} (hγ : 0 < γ) (hε : ε ∈ Ioo 0 1) (m : ℕ) :
    (fun d : ℕ ↦
      (geomInfSpace (tiltedSuccessProb γ (nuOpt d γ ε))).real
          {ω | ∑ j ∈ Finset.range d,
              canonicalGeomRV (tiltedSuccessProb γ (nuOpt d γ ε)) γ j ω =
            (m : ℝ) * |Real.log (omega γ)|} -
        Real.exp (-(cOmega γ * |Real.log (ε ^ 2)|)) *
          (cOmega γ * |Real.log (ε ^ 2)|) ^ m / (m.factorial : ℝ)) =O[atTop]
      fun d : ℕ ↦ (d : ℝ)⁻¹ :=
  proposition_poisson
    (Ω := fun _ ↦ ℕ → ℕ)
    (P := fun ν ↦ geomInfSpace (tiltedSuccessProb γ ν))
    (U := fun ν ↦ canonicalGeomRV (tiltedSuccessProb γ ν) γ)
    (fun _ _ ↦ iIndepFun_canonicalGeomRV (tiltedSuccessProb γ _) γ)
    (fun _ _ j ↦ measurable_canonicalGeomRV (tiltedSuccessProb γ _) γ j)
    hγ hε
    (fun _ hν j k ↦ geomInfSpace_real_canonicalGeomRV_tiltedPMF hγ hν j k)
    m

end Papers.arxiv_2306_14239

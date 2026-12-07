module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ethungshan Shitiri, Ho-Shin Cho, "An
   $M$-ary Concentration Shift Keying with Common Detection Thresholds For Multitransmitter
   Molecular Communication", arXiv:2310.13991 (v2), https://arxiv.org/abs/2310.13991v2, DOI:
   https://doi.org/10.1109/JIOT.2024.3359999. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_13991.CommonThresholds
public import Papers.arxiv_2310_13991.ErrorProbability

/-!
# End-to-End Decoding Equivalences, Boundary Tail Monotonicity, and Steady-State Limits

This module formalizes end-to-end Gaussian decoding-error equivalences, strict boundary tail-error
decrease across threshold indices $\tau_0, \ldots, \tau_{M-2}$, and long-symbol-period
($t_{\mathrm{sym}} \to \infty$) steady-state convergence for CSK-CT from Shitiri and Cho
(`arXiv:2310.13991v2`, Sections IV-B2, V-B, and VI) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2310_13991.cskct_gaussianReal_decodeSymbol_ne_eq_symbolErrorProb`,
  `Papers.arxiv_2310_13991.cskct_totalErrorProb_eq_avg_gaussianReal`: End-to-end Gaussian
  decoding-error probability equivalences connecting `receivedSignalGaussianLaw`,
  `decodeSymbol`, `symbolErrorProb`, and `totalErrorProb`.
* `Papers.arxiv_2310_13991.strictAnti_boundaryLowerTailError_index`,
  `Papers.arxiv_2310_13991.strictAnti_boundaryUpperTailError_index`: Strict decrease of the
  worst-case lower- and upper-limit Gaussian tail errors around $\tau_j$ in the threshold index
  $j$ (holding for all $k \ge 0$, both with and without ISI).
* `Papers.arxiv_2310_13991.tendsto_scaledReleaseConc_tSym_atTop`,
  `Papers.arxiv_2310_13991.tendsto_isiFree_limitsSpacing_tSym_atTop`,
  `Papers.arxiv_2310_13991.tendsto_isiFree_cskctThreshold_tSym_atTop`,
  `Papers.arxiv_2310_13991.tendsto_isiFree_symbolErrorProb_tSym_atTop`,
  `Papers.arxiv_2310_13991.tendsto_isiFree_totalErrorProb_tSym_atTop`: Steady-state convergence
  as $t_{\mathrm{sym}} \to \infty$.

## Source correspondence

* Sections V-B and VI, end-to-end CSK-CT decoding error equivalence:
  `cskct_gaussianReal_decodeSymbol_ne_eq_symbolErrorProb`,
  `cskct_totalErrorProb_eq_avg_gaussianReal`.
* Section IV-B2 (`main.tex:454`), boundary error decrease across $\tau_0, \ldots, \tau_{M-2}$:
  `strictAnti_boundaryLowerTailError_index`, `strictAnti_boundaryUpperTailError_index`.
* Section VI (`\label{sec_Results}`, `main.tex:671`), steady-state $t_{\mathrm{sym}} \to \infty$
  convergence: `tendsto_scaledReleaseConc_tSym_atTop`, `tendsto_isiFree_limitsSpacing_tSym_atTop`,
  `tendsto_isiFree_cskctThreshold_tSym_atTop`, `tendsto_isiFree_symbolErrorProb_tSym_atTop`,
  `tendsto_isiFree_totalErrorProb_tSym_atTop`.
-/

public section

noncomputable section

open Filter Set Real
open scoped Topology

namespace Papers.arxiv_2310_13991

/-! ### End-to-end Gaussian decoding error equivalence for CSK-CT -/

/-- End-to-end decoding error equivalence for CSK-CT: for $0 < y_{\min} < y_{\max}$, $y_m > 0$,
$Q_0 > 0$, $\rho > 0$, $M \ge 2$, and $j < M$, the Gaussian measure under
$\mathcal{N}(\mathcal{E}_{\mathrm{tot}|Q_j, y_m}, \sigma^2_{\mathrm{tot}|Q_j, y_m})$ of the
decoding error event $\{e_{\mathrm{tot}} \mid \mathrm{decodeSymbol}\,e_{\mathrm{tot}} \ne j\}$
equals `symbolErrorProb`. -/
theorem cskct_gaussianReal_decodeSymbol_ne_eq_symbolErrorProb
    {r D tSym yMin yMax Q0 rho ym : ℝ} {M k j : ℕ} (hr : 0 < r) (hD : 0 < D) (ht : 0 < tSym)
    (hyMin : 0 < yMin) (hylim : yMin < yMax) (hym : 0 < ym) (hQ0 : 0 < Q0) (hrho : 0 < rho)
    (hM : 2 ≤ M) (hj : j < M) :
    let Q := scaledReleaseConc Q0 (concentrationRatio r D tSym yMin yMax) rho
    let tau := cskctThreshold r D tSym yMin yMax M Q rho k
    let mean := conditionalTotalSignal r D tSym yMin yMax ym M Q k j
    let var := conditionalTotalVariance r D tSym yMin yMax ym M Q k j
    (ProbabilityTheory.gaussianReal mean (Real.toNNReal var)).real
        {eTot : ℝ | decodeSymbol M tau eTot ≠ j} =
      symbolErrorProb M tau mean (Real.sqrt var) j := by
  intro Q tau mean var
  have hΓ := concentrationRatio_pos hr hD ht hyMin (hyMin.trans hylim)
  have hM_pos : 0 < M := Nat.zero_lt_of_lt hM
  have htau : ∀ i, i + 2 < M → tau i ≤ tau (i + 1) := fun i _ ↦
    (strictMono_cskctThreshold hr hD ht hyMin hylim hQ0 hM_pos hrho (Nat.lt_succ_self i)).le
  have hvar : 0 < var := conditionalTotalVariance_pos hr hD ht hyMin hylim hym hM_pos
    (fun m _ ↦ scaledReleaseConc_pos hQ0 hΓ m) hj
  exact gaussianReal_decodeSymbol_ne_eq_symbolErrorProb hM hj tau htau mean hvar

/-- Network-wide average Gaussian decoding error equivalence for CSK-CT: `totalErrorProb` equals
the uniform average over transmitters $m \in \{1, \ldots, K\}$ and symbols
$j \in \{0, \ldots, M - 1\}$ of the Gaussian decoding error probability
$\mathcal{N}(\mathcal{E}_{\mathrm{tot}|Q_j, y_m}, \sigma^2_{\mathrm{tot}|Q_j, y_m})
(\{\mathrm{decodeSymbol} \ne j\})$. -/
theorem cskct_totalErrorProb_eq_avg_gaussianReal {r D tSym yMin yMax Q0 rho : ℝ}
    {K M k : ℕ} {y : ℕ → ℝ} (hr : 0 < r) (hD : 0 < D) (ht : 0 < tSym) (hyMin : 0 < yMin)
    (hylim : yMin < yMax) (hQ0 : 0 < Q0) (hrho : 0 < rho) (hM : 2 ≤ M)
    (hy : ∀ m ∈ Finset.Icc 1 K, 0 < y m) :
    let Q := scaledReleaseConc Q0 (concentrationRatio r D tSym yMin yMax) rho
    let tau := cskctThreshold r D tSym yMin yMax M Q rho k
    totalErrorProb K M tau
        (fun m j ↦ conditionalTotalSignal r D tSym yMin yMax (y m) M Q k j)
        (fun m j ↦ Real.sqrt (conditionalTotalVariance r D tSym yMin yMax (y m) M Q k j)) =
      (1 / (K : ℝ)) * ∑ m ∈ Finset.Icc 1 K, (1 / (M : ℝ)) * ∑ j ∈ Finset.range M,
        (ProbabilityTheory.gaussianReal
            (conditionalTotalSignal r D tSym yMin yMax (y m) M Q k j)
            (Real.toNNReal
              (conditionalTotalVariance r D tSym yMin yMax (y m) M Q k j))).real
          {eTot : ℝ | decodeSymbol M tau eTot ≠ j} := by
  intro Q tau
  rw [totalErrorProb_def]
  refine congrArg ((1 / (K : ℝ)) * ·) (Finset.sum_congr rfl fun m hm ↦ ?_)
  rw [transmitterErrorProb_def]
  refine congrArg ((1 / (M : ℝ)) * ·) (Finset.sum_congr rfl fun j hj ↦ ?_)
  exact (cskct_gaussianReal_decodeSymbol_ne_eq_symbolErrorProb hr hD ht hyMin hylim (hy m hm)
    hQ0 hrho hM (Finset.mem_range.1 hj)).symm

/-! ### Boundary tail error monotonicity across threshold indices -/

private theorem sqrt_div_sum_sqrt_le {α E x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hlt : x₁ < x₂)
    (hE : 0 ≤ E) :
    Real.sqrt x₁ / (Real.sqrt (α * x₁ + E) + Real.sqrt (x₁ + E)) ≤
      Real.sqrt x₂ / (Real.sqrt (α * x₂ + E) + Real.sqrt (x₂ + E)) := by
  have hx₂ : 0 < x₂ := hx₁.trans hlt
  have hd₁ : 0 < Real.sqrt (α * x₁ + E) + Real.sqrt (x₁ + E) :=
    add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (Real.sqrt_pos.2 (by linarith))
  have hd₂ : 0 < Real.sqrt (α * x₂ + E) + Real.sqrt (x₂ + E) :=
    add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (Real.sqrt_pos.2 (by linarith))
  rw [div_le_div_iff₀ hd₁ hd₂, mul_add, mul_add,
    ← Real.sqrt_mul hx₁.le, ← Real.sqrt_mul hx₁.le,
    ← Real.sqrt_mul hx₂.le, ← Real.sqrt_mul hx₂.le]
  exact add_le_add (Real.sqrt_le_sqrt (by nlinarith)) (Real.sqrt_le_sqrt (by nlinarith))

private theorem mul_add_div_linear_lt {A E V u₁ u₂ : ℝ} (hA : 0 < A) (hE : 0 ≤ E) (hV : 0 ≤ V)
    (hu₁ : 0 < u₁) (hlt : u₁ < u₂) :
    u₁ * (u₁ + E) / (A * u₁ + V) < u₂ * (u₂ + E) / (A * u₂ + V) := by
  have hu₂ : 0 < u₂ := hu₁.trans hlt
  have hd₁ : 0 < A * u₁ + V := by positivity
  have hd₂ : 0 < A * u₂ + V := by positivity
  rw [div_lt_div_iff₀ hd₁ hd₂]
  have hdiff : u₂ * (u₂ + E) * (A * u₁ + V) - u₁ * (u₁ + E) * (A * u₂ + V) =
      (u₂ - u₁) * (A * u₁ * u₂ + V * (u₁ + u₂ + E)) := by ring
  have hpos : 0 < (u₂ - u₁) * (A * u₁ * u₂ + V * (u₁ + u₂ + E)) := by
    have h1 : 0 < u₂ - u₁ := sub_pos.2 hlt
    have h2 : 0 < A * u₁ * u₂ + V * (u₁ + u₂ + E) := by positivity
    exact mul_pos h1 h2
  linarith

private theorem boundary_low_margin_sub_mul_eq {α E x : ℝ} (hx : 0 ≤ x) (hα : 1 < α)
    (hE : 0 ≤ E) :
    Real.sqrt ((x + E) * (α * x + E)) - (x + E) =
      (α - 1) * x * Real.sqrt (x + E) / (Real.sqrt (α * x + E) + Real.sqrt (x + E)) := by
  have hxE : 0 ≤ x + E := add_nonneg hx hE
  have hαxE : 0 < α * x + E ∨ x = 0 ∧ E = 0 := by
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · rcases eq_or_lt_of_le hE with rfl | hE_pos
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl (by linarith)
    · exact Or.inl (by nlinarith)
  rcases hαxE with hpos | ⟨rfl, rfl⟩
  · have hd : 0 < Real.sqrt (α * x + E) + Real.sqrt (x + E) := by positivity
    refine eq_div_of_mul_eq hd.ne' ?_
    rw [Real.sqrt_mul hxE]
    have h1 : Real.sqrt (x + E) * Real.sqrt (x + E) = x + E := Real.mul_self_sqrt hxE
    have h2 : Real.sqrt (α * x + E) * Real.sqrt (α * x + E) = α * x + E :=
      Real.mul_self_sqrt hpos.le
    calc
      (Real.sqrt (x + E) * Real.sqrt (α * x + E) - (x + E)) *
          (Real.sqrt (α * x + E) + Real.sqrt (x + E))
        = Real.sqrt (x + E) * (Real.sqrt (α * x + E) * Real.sqrt (α * x + E)) -
            (x + E) * Real.sqrt (x + E) +
            (Real.sqrt (x + E) * Real.sqrt (x + E) * Real.sqrt (α * x + E) -
              (x + E) * Real.sqrt (α * x + E)) := by ring
      _ = Real.sqrt (x + E) * (α * x + E) - (x + E) * Real.sqrt (x + E) +
            ((x + E) * Real.sqrt (α * x + E) - (x + E) * Real.sqrt (α * x + E)) := by rw [h1, h2]
      _ = (α - 1) * x * Real.sqrt (x + E) := by ring
  · simp

private theorem boundary_up_margin_sub_mul_eq {α E x : ℝ} (hx : 0 ≤ x) (hα : 1 < α)
    (hE : 0 ≤ E) :
    (α * x + E) - Real.sqrt ((x + E) * (α * x + E)) =
      (α - 1) * x * Real.sqrt (α * x + E) / (Real.sqrt (α * x + E) + Real.sqrt (x + E)) := by
  have hxE : 0 ≤ x + E := add_nonneg hx hE
  have hαxE : 0 ≤ α * x + E := by nlinarith
  rcases eq_or_lt_of_le hαxE with hzero | hpos
  · have hx0 : x = 0 := by nlinarith
    have hE0 : E = 0 := by nlinarith
    subst hx0; subst hE0; simp
  · have hd : 0 < Real.sqrt (α * x + E) + Real.sqrt (x + E) := by positivity
    refine eq_div_of_mul_eq hd.ne' ?_
    rw [Real.sqrt_mul hxE]
    have h1 : Real.sqrt (x + E) * Real.sqrt (x + E) = x + E := Real.mul_self_sqrt hxE
    have h2 : Real.sqrt (α * x + E) * Real.sqrt (α * x + E) = α * x + E :=
      Real.mul_self_sqrt hpos.le
    calc
      ((α * x + E) - Real.sqrt (x + E) * Real.sqrt (α * x + E)) *
          (Real.sqrt (α * x + E) + Real.sqrt (x + E))
        = (α * x + E) * Real.sqrt (α * x + E) -
            Real.sqrt (x + E) * (Real.sqrt (α * x + E) * Real.sqrt (α * x + E)) +
            ((α * x + E) * Real.sqrt (x + E) -
              (Real.sqrt (x + E) * Real.sqrt (x + E)) * Real.sqrt (α * x + E)) := by ring
      _ = (α * x + E) * Real.sqrt (α * x + E) - Real.sqrt (x + E) * (α * x + E) +
            ((α * x + E) * Real.sqrt (x + E) - (x + E) * Real.sqrt (α * x + E)) := by rw [h1, h2]
      _ = (α - 1) * x * Real.sqrt (α * x + E) := by ring

private theorem boundary_lowStdMargin_lt {α A E V x₁ x₂ : ℝ} (hα : 1 < α) (hA : 0 < A)
    (hE : 0 ≤ E) (hV : 0 ≤ V) (hx₁ : 0 < x₁) (hlt : x₁ < x₂) :
    (Real.sqrt ((x₁ + E) * (α * x₁ + E)) - (x₁ + E)) / Real.sqrt (A * x₁ + V) <
      (Real.sqrt ((x₂ + E) * (α * x₂ + E)) - (x₂ + E)) / Real.sqrt (A * x₂ + V) := by
  have hx₂ : 0 < x₂ := hx₁.trans hlt
  have hpos : ∀ x, 0 < x →
      0 < (Real.sqrt ((x + E) * (α * x + E)) - (x + E)) / Real.sqrt (A * x + V) := by
    intro x hx
    refine div_pos ?_ (Real.sqrt_pos.2 (by positivity))
    rw [boundary_low_margin_sub_mul_eq hx.le hα hE]
    have h1 : 0 < α - 1 := sub_pos.2 hα
    have hxE : 0 < x + E := by linarith
    positivity
  have hsq : ∀ x, 0 < x →
      ((Real.sqrt ((x + E) * (α * x + E)) - (x + E)) / Real.sqrt (A * x + V)) ^ 2 =
        (α - 1) ^ 2 * (Real.sqrt x / (Real.sqrt (α * x + E) + Real.sqrt (x + E))) ^ 2 *
          (x * (x + E) / (A * x + V)) := by
    intro x hx
    rw [boundary_low_margin_sub_mul_eq hx.le hα hE]
    have hxE : 0 < x + E := by linarith
    have hαxE : 0 < α * x + E := by nlinarith
    have hd1 : Real.sqrt (α * x + E) + Real.sqrt (x + E) ≠ 0 := by positivity
    have hd2 : Real.sqrt (A * x + V) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    have hd3 : A * x + V ≠ 0 := by positivity
    field_simp
    rw [Real.sq_sqrt hx.le, Real.sq_sqrt hxE.le, Real.sq_sqrt (by positivity)]
    ring
  have hsq_lt :
      ((Real.sqrt ((x₁ + E) * (α * x₁ + E)) - (x₁ + E)) / Real.sqrt (A * x₁ + V)) ^ 2 <
        ((Real.sqrt ((x₂ + E) * (α * x₂ + E)) - (x₂ + E)) / Real.sqrt (A * x₂ + V)) ^ 2 := by
    rw [hsq _ hx₁, hsq _ hx₂]
    have hf1_pos :
        0 < Real.sqrt x₁ / (Real.sqrt (α * x₁ + E) + Real.sqrt (x₁ + E)) := by positivity
    have hf1_le := sqrt_div_sum_sqrt_le (α := α) hx₁ hlt hE
    have hsq1_le :
        (Real.sqrt x₁ / (Real.sqrt (α * x₁ + E) + Real.sqrt (x₁ + E))) ^ 2 ≤
          (Real.sqrt x₂ / (Real.sqrt (α * x₂ + E) + Real.sqrt (x₂ + E))) ^ 2 := by gcongr
    have hf2_pos : 0 < x₁ * (x₁ + E) / (A * x₁ + V) := by positivity
    have hf2_lt := mul_add_div_linear_lt hA hE hV hx₁ hlt
    have hα_sq : 0 < (α - 1) ^ 2 := sq_pos_of_pos (sub_pos.2 hα)
    exact mul_lt_mul_of_pos_of_nonneg (mul_le_mul_of_nonneg_left hsq1_le hα_sq.le) hf2_lt
      (mul_pos hα_sq (sq_pos_of_pos hf1_pos)) (hf2_pos.le.trans hf2_lt.le)
  rw [← Real.sqrt_sq (hpos _ hx₁).le, ← Real.sqrt_sq (hpos _ hx₂).le]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt

private theorem boundary_upStdMargin_lt {α A E V x₁ x₂ : ℝ} (hα : 1 < α) (hA : 0 < A)
    (hE : 0 ≤ E) (hV : 0 ≤ V) (hx₁ : 0 < x₁) (hlt : x₁ < x₂) :
    ((α * x₁ + E) - Real.sqrt ((x₁ + E) * (α * x₁ + E))) / Real.sqrt (A * (α * x₁) + V) <
      ((α * x₂ + E) - Real.sqrt ((x₂ + E) * (α * x₂ + E))) / Real.sqrt (A * (α * x₂) + V) := by
  have hx₂ : 0 < x₂ := hx₁.trans hlt
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have hpos : ∀ x, 0 < x →
      0 < ((α * x + E) - Real.sqrt ((x + E) * (α * x + E))) /
        Real.sqrt (A * (α * x) + V) := by
    intro x hx
    refine div_pos ?_ (Real.sqrt_pos.2 (by positivity))
    rw [boundary_up_margin_sub_mul_eq hx.le hα hE]
    have h1 : 0 < α - 1 := sub_pos.2 hα
    have hαxE : 0 < α * x + E := by nlinarith
    positivity
  have hsq : ∀ x, 0 < x →
      (((α * x + E) - Real.sqrt ((x + E) * (α * x + E))) / Real.sqrt (A * (α * x) + V)) ^ 2 =
        (α - 1) ^ 2 * (Real.sqrt x / (Real.sqrt (α * x + E) + Real.sqrt (x + E))) ^ 2 *
          (α⁻¹ * ((α * x) * (α * x + E) / (A * (α * x) + V))) := by
    intro x hx
    rw [boundary_up_margin_sub_mul_eq hx.le hα hE]
    have hxE : 0 < x + E := by linarith
    have hαxE : 0 < α * x + E := by nlinarith
    have hd1 : Real.sqrt (α * x + E) + Real.sqrt (x + E) ≠ 0 := by positivity
    have hd2 : Real.sqrt (A * (α * x) + V) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    have hd3 : A * (α * x) + V ≠ 0 := by positivity
    have hαne : α ≠ 0 := hα_pos.ne'
    field_simp
    rw [Real.sq_sqrt hx.le, Real.sq_sqrt hαxE.le, Real.sq_sqrt (by positivity)]
    ring
  have hsq_lt :
      (((α * x₁ + E) - Real.sqrt ((x₁ + E) * (α * x₁ + E))) /
          Real.sqrt (A * (α * x₁) + V)) ^ 2 <
        (((α * x₂ + E) - Real.sqrt ((x₂ + E) * (α * x₂ + E))) /
          Real.sqrt (A * (α * x₂) + V)) ^ 2 := by
    rw [hsq _ hx₁, hsq _ hx₂]
    have hf1_pos :
        0 < Real.sqrt x₁ / (Real.sqrt (α * x₁ + E) + Real.sqrt (x₁ + E)) := by positivity
    have hf1_le := sqrt_div_sum_sqrt_le (α := α) hx₁ hlt hE
    have hsq1_le :
        (Real.sqrt x₁ / (Real.sqrt (α * x₁ + E) + Real.sqrt (x₁ + E))) ^ 2 ≤
          (Real.sqrt x₂ / (Real.sqrt (α * x₂ + E) + Real.sqrt (x₂ + E))) ^ 2 := by gcongr
    have hf2_pos : 0 < α⁻¹ * ((α * x₁) * (α * x₁ + E) / (A * (α * x₁) + V)) := by positivity
    have hf2_lt := mul_lt_mul_of_pos_left
      (mul_add_div_linear_lt hA hE hV (mul_pos hα_pos hx₁) (mul_lt_mul_of_pos_left hlt hα_pos))
      (inv_pos.2 hα_pos)
    have hα_sq : 0 < (α - 1) ^ 2 := sq_pos_of_pos (sub_pos.2 hα)
    exact mul_lt_mul_of_pos_of_nonneg (mul_le_mul_of_nonneg_left hsq1_le hα_sq.le) hf2_lt
      (mul_pos hα_sq (sq_pos_of_pos hf1_pos)) (hf2_pos.le.trans hf2_lt.le)
  rw [← Real.sqrt_sq (hpos _ hx₁).le, ← Real.sqrt_sq (hpos _ hx₂).le]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt

private theorem cskct_scaled_succ_hMax_eq {r D tSym yMin yMax Q0 rho : ℝ} (hr : 0 < r)
    (hD : 0 < D) (ht : 0 < tSym) (hyMin : 0 < yMin) (hyMax : 0 < yMax) (j : ℕ) :
    scaledReleaseConc Q0 (concentrationRatio r D tSym yMin yMax) rho (j + 1) *
        channelImpulseResponse r D tSym yMax 1 =
      concentrationRatio r D tSym yMin yMax ^ (rho - 1) *
        (scaledReleaseConc Q0 (concentrationRatio r D tSym yMin yMax) rho j *
          channelImpulseResponse r D tSym yMin 1) := by
  set Γ := concentrationRatio r D tSym yMin yMax
  have hΓ_pos := concentrationRatio_pos hr hD ht hyMin hyMax
  have hMaxMin : Γ * channelImpulseResponse r D tSym yMax 1 =
      channelImpulseResponse r D tSym yMin 1 := by
    rw [mul_comm]; exact channelImpulseResponse_yMax_mul_concentrationRatio hr hD ht hyMax
  have hpow : Γ ^ rho = Γ ^ (rho - 1) * Γ := by
    conv_lhs => rw [show rho = (rho - 1) + 1 by ring, Real.rpow_add_one hΓ_pos.ne']
  rw [scaledReleaseConc_succ hΓ_pos.le, hpow]
  calc
    scaledReleaseConc Q0 Γ rho j * (Γ ^ (rho - 1) * Γ) *
        channelImpulseResponse r D tSym yMax 1
      = Γ ^ (rho - 1) * (scaledReleaseConc Q0 Γ rho j *
          (Γ * channelImpulseResponse r D tSym yMax 1)) := by ring
    _ = Γ ^ (rho - 1) * (scaledReleaseConc Q0 Γ rho j *
          channelImpulseResponse r D tSym yMin 1) := by rw [hMaxMin]

/-- For $\rho > 1$ (with or without ISI, $k \ge 0$), the worst-case lower-limit Gaussian tail
error around $\tau_j$ at distance $y_{\min}$ for symbol $S_j$ is strictly decreasing in the
threshold index $j$. -/
theorem strictAnti_boundaryLowerTailError_index {r D tSym yMin yMax Q0 rho : ℝ} {M k : ℕ}
    (hr : 0 < r) (hD : 0 < D) (ht : 0 < tSym) (hyMin : 0 < yMin) (hylim : yMin < yMax)
    (hQ0 : 0 < Q0) (hrho : 1 < rho) (hM : 0 < M) :
    StrictAnti
      (fun j ↦
        let Q := scaledReleaseConc Q0 (concentrationRatio r D tSym yMin yMax) rho
        gaussianTailError
          (cskctThreshold r D tSym yMin yMax M Q rho k j -
            conditionalTotalSignal r D tSym yMin yMax yMin M Q k j)
          (Real.sqrt (conditionalTotalVariance r D tSym yMin yMax yMin M Q k j))) := by
  intro j₁ j₂ hlt
  dsimp only
  set Γ := concentrationRatio r D tSym yMin yMax
  set Q := scaledReleaseConc Q0 Γ rho
  set hMin := channelImpulseResponse r D tSym yMin 1
  set α := Γ ^ (rho - 1)
  set E := expectedISI r D tSym yMin yMax M Q k
  set V := isiVariance r D tSym yMin yMax M Q k
  have hyMax : 0 < yMax := hyMin.trans hylim
  have hΓ_gt := one_lt_concentrationRatio hr hD ht hyMin hylim
  have hΓ_pos := zero_lt_one.trans hΓ_gt
  have hhMin_pos := channelImpulseResponse_pos hr hD ht hyMin le_rfl
  have hhMin_lt := channelImpulseResponse_lt_one hr hD ht hyMin le_rfl
  have hQ_pos : ∀ m, 0 < Q m := fun m ↦ scaledReleaseConc_pos hQ0 hΓ_pos m
  have hstd_eq : ∀ j,
      (cskctThreshold r D tSym yMin yMax M Q rho k j -
          conditionalTotalSignal r D tSym yMin yMax yMin M Q k j) /
        Real.sqrt (conditionalTotalVariance r D tSym yMin yMax yMin M Q k j) =
      (Real.sqrt ((Q j * hMin + E) * (α * (Q j * hMin) + E)) - (Q j * hMin + E)) /
        Real.sqrt ((1 - hMin) * (Q j * hMin) + V) := by
    intro j
    rw [cskctThreshold_of_one_lt_rho hrho, conditionalTotalSignal_def, conditionalTotalSignal_def,
      cskct_scaled_succ_hMax_eq hr hD ht hyMin hyMax j, conditionalTotalVariance_def,
      conditionalSignalVariance_def]
    congr 2; ring
  have hmargin_lt := boundary_lowStdMargin_lt
    (Real.one_lt_rpow hΓ_gt (sub_pos.2 hrho)) (sub_pos.2 hhMin_lt)
    (expectedISI_nonneg hr hD ht hyMin hylim hM (fun m _ ↦ hQ_pos m) k)
    (isiVariance_nonneg hr hD ht hyMin hylim hM (fun m _ ↦ hQ_pos m) k)
    (mul_pos (hQ_pos j₁) hhMin_pos)
    (mul_lt_mul_of_pos_right
      (strictMono_scaledReleaseConc_index hQ0 hΓ_gt (zero_lt_one.trans hrho) hlt) hhMin_pos)
  rw [gaussianTailError_def, gaussianTailError_def]
  have harg_lt :
      (cskctThreshold r D tSym yMin yMax M Q rho k j₁ -
          conditionalTotalSignal r D tSym yMin yMax yMin M Q k j₁) /
          (Real.sqrt 2 * Real.sqrt (conditionalTotalVariance r D tSym yMin yMax yMin M Q k j₁)) <
        (cskctThreshold r D tSym yMin yMax M Q rho k j₂ -
          conditionalTotalSignal r D tSym yMin yMax yMin M Q k j₂) /
          (Real.sqrt 2 *
            Real.sqrt (conditionalTotalVariance r D tSym yMin yMax yMin M Q k j₂)) := by
    rw [mul_comm (Real.sqrt 2), mul_comm (Real.sqrt 2), ← div_div, ← div_div, hstd_eq j₁,
      hstd_eq j₂]
    exact div_lt_div_of_pos_right hmargin_lt (Real.sqrt_pos.2 zero_lt_two)
  exact mul_lt_mul_of_pos_left (TauCeti.Real.strictAnti_erfc harg_lt) (by norm_num)

/-- For $\rho > 1$ (with or without ISI, $k \ge 0$), the worst-case upper-limit Gaussian tail
error around $\tau_j$ at distance $y_{\max}$ for symbol $S_{j+1}$ is strictly decreasing in the
threshold index $j$. -/
theorem strictAnti_boundaryUpperTailError_index {r D tSym yMin yMax Q0 rho : ℝ} {M k : ℕ}
    (hr : 0 < r) (hD : 0 < D) (ht : 0 < tSym) (hyMin : 0 < yMin) (hylim : yMin < yMax)
    (hQ0 : 0 < Q0) (hrho : 1 < rho) (hM : 0 < M) :
    StrictAnti
      (fun j ↦
        let Q := scaledReleaseConc Q0 (concentrationRatio r D tSym yMin yMax) rho
        gaussianTailError
          (conditionalTotalSignal r D tSym yMin yMax yMax M Q k (j + 1) -
            cskctThreshold r D tSym yMin yMax M Q rho k j)
          (Real.sqrt (conditionalTotalVariance r D tSym yMin yMax yMax M Q k (j + 1)))) := by
  intro j₁ j₂ hlt
  dsimp only
  set Γ := concentrationRatio r D tSym yMin yMax
  set Q := scaledReleaseConc Q0 Γ rho
  set hMin := channelImpulseResponse r D tSym yMin 1
  set hMax := channelImpulseResponse r D tSym yMax 1
  set α := Γ ^ (rho - 1)
  set E := expectedISI r D tSym yMin yMax M Q k
  set V := isiVariance r D tSym yMin yMax M Q k
  have hyMax : 0 < yMax := hyMin.trans hylim
  have hΓ_gt := one_lt_concentrationRatio hr hD ht hyMin hylim
  have hΓ_pos := zero_lt_one.trans hΓ_gt
  have hhMin_pos := channelImpulseResponse_pos hr hD ht hyMin le_rfl
  have hhMax_lt := channelImpulseResponse_lt_one hr hD ht hyMax le_rfl
  have hQ_pos : ∀ m, 0 < Q m := fun m ↦ scaledReleaseConc_pos hQ0 hΓ_pos m
  have hstd_eq : ∀ j,
      (conditionalTotalSignal r D tSym yMin yMax yMax M Q k (j + 1) -
          cskctThreshold r D tSym yMin yMax M Q rho k j) /
        Real.sqrt (conditionalTotalVariance r D tSym yMin yMax yMax M Q k (j + 1)) =
      ((α * (Q j * hMin) + E) - Real.sqrt ((Q j * hMin + E) * (α * (Q j * hMin) + E))) /
        Real.sqrt ((1 - hMax) * (α * (Q j * hMin)) + V) := by
    intro j
    rw [cskctThreshold_of_one_lt_rho hrho, conditionalTotalSignal_def, conditionalTotalSignal_def,
      cskct_scaled_succ_hMax_eq hr hD ht hyMin hyMax j, conditionalTotalVariance_def,
      conditionalSignalVariance_def, cskct_scaled_succ_hMax_eq hr hD ht hyMin hyMax j]
    congr 2; ring
  have hmargin_lt := boundary_upStdMargin_lt
    (Real.one_lt_rpow hΓ_gt (sub_pos.2 hrho)) (sub_pos.2 hhMax_lt)
    (expectedISI_nonneg hr hD ht hyMin hylim hM (fun m _ ↦ hQ_pos m) k)
    (isiVariance_nonneg hr hD ht hyMin hylim hM (fun m _ ↦ hQ_pos m) k)
    (mul_pos (hQ_pos j₁) hhMin_pos)
    (mul_lt_mul_of_pos_right
      (strictMono_scaledReleaseConc_index hQ0 hΓ_gt (zero_lt_one.trans hrho) hlt) hhMin_pos)
  rw [gaussianTailError_def, gaussianTailError_def]
  have harg_lt :
      (conditionalTotalSignal r D tSym yMin yMax yMax M Q k (j₁ + 1) -
          cskctThreshold r D tSym yMin yMax M Q rho k j₁) /
          (Real.sqrt 2 *
            Real.sqrt (conditionalTotalVariance r D tSym yMin yMax yMax M Q k (j₁ + 1))) <
        (conditionalTotalSignal r D tSym yMin yMax yMax M Q k (j₂ + 1) -
          cskctThreshold r D tSym yMin yMax M Q rho k j₂) /
          (Real.sqrt 2 *
            Real.sqrt (conditionalTotalVariance r D tSym yMin yMax yMax M Q k (j₂ + 1))) := by
    rw [mul_comm (Real.sqrt 2), mul_comm (Real.sqrt 2), ← div_div, ← div_div, hstd_eq j₁,
      hstd_eq j₂]
    exact div_lt_div_of_pos_right hmargin_lt (Real.sqrt_pos.2 zero_lt_two)
  exact mul_lt_mul_of_pos_left (TauCeti.Real.strictAnti_erfc harg_lt) (by norm_num)

/-! ### Steady-state convergence as $t_{\mathrm{sym}} \to \infty$ -/

private theorem tendsto_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {l : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) atTop (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- As the symbol period duration $t_{\mathrm{sym}} \to \infty$, the scaled CSK-CT release
concentration $Q_j(t_{\mathrm{sym}})$ converges to its steady-state value
$Q_0\,\left(\left(\frac{y_{\max} + r}{y_{\min} + r}\right)^j\right)^\rho$. -/
theorem tendsto_scaledReleaseConc_tSym_atTop {r D yMin yMax Q0 rho : ℝ} (hr : 0 < r)
    (hD : 0 < D) (hyMin : 0 < yMin) (hyMax : 0 < yMax) (j : ℕ) :
    Tendsto
      (fun tSym ↦ scaledReleaseConc Q0 (concentrationRatio r D tSym yMin yMax) rho j)
      atTop
      (𝓝 (scaledReleaseConc Q0 ((yMax + r) / (yMin + r)) rho j)) := by
  simp_rw [scaledReleaseConc_def]
  have hΓ_lim := tendsto_concentrationRatio_tSym_atTop hr hD hyMin hyMax
  have hpow_ne : ((yMax + r) / (yMin + r)) ^ j ≠ 0 :=
    (pow_pos (div_pos (by linarith) (by linarith)) j).ne'
  exact tendsto_const_nhds.mul ((hΓ_lim.pow j).rpow tendsto_const_nhds (Or.inl hpow_ne))

/-- As $t_{\mathrm{sym}} \to \infty$, the limits spacing $\Delta_j(t_{\mathrm{sym}})$ under
`scaledReleaseConc` converges to its steady-state limit
$Q_{j+1}^{\infty}\,\frac{r}{y_{\max} + r} - Q_j^{\infty}\,\frac{r}{y_{\min} + r}$ where
$Q_m^{\infty} = Q_0\,\left(\left(\frac{y_{\max} + r}{y_{\min} + r}\right)^m\right)^\rho$. -/
theorem tendsto_isiFree_limitsSpacing_tSym_atTop {r D yMin yMax Q0 rho : ℝ} {M k j : ℕ}
    (hr : 0 < r) (hD : 0 < D) (hyMin : 0 < yMin) (hyMax : 0 < yMax) :
    let ΓInf := (yMax + r) / (yMin + r)
    Tendsto
      (fun tSym ↦
        limitsSpacing r D tSym yMin yMax M
          (scaledReleaseConc Q0 (concentrationRatio r D tSym yMin yMax) rho) k j)
      atTop
      (𝓝 (scaledReleaseConc Q0 ΓInf rho (j + 1) * (r / (yMax + r)) -
        scaledReleaseConc Q0 ΓInf rho j * (r / (yMin + r)))) := by
  intro ΓInf
  simp_rw [limitsSpacing_eq_sub_mul]
  exact ((tendsto_scaledReleaseConc_tSym_atTop hr hD hyMin hyMax (j + 1)).mul
      (tendsto_channelImpulseResponse_one_atTop hD)).sub
    ((tendsto_scaledReleaseConc_tSym_atTop hr hD hyMin hyMax j).mul
      (tendsto_channelImpulseResponse_one_atTop hD))

/-- As $t_{\mathrm{sym}} \to \infty$, the ISI-free ($k = 0$) CSK-CT common threshold
$\tau_j(t_{\mathrm{sym}})$ converges to its steady-state limit
$Q_0\,\frac{r}{y_{\min} + r}\,\left(\frac{y_{\max} + r}{y_{\min} + r}\right)^{j \rho +
(\rho - 1) / 2}$. -/
theorem tendsto_isiFree_cskctThreshold_tSym_atTop {r D yMin yMax Q0 rho : ℝ} {M j : ℕ}
    (hr : 0 < r) (hD : 0 < D) (hyMin : 0 < yMin) (hylim : yMin < yMax) (hQ0 : 0 < Q0)
    (hM : 0 < M) :
    let ΓInf := (yMax + r) / (yMin + r)
    Tendsto
      (fun tSym ↦
        cskctThreshold r D tSym yMin yMax M
          (scaledReleaseConc Q0 (concentrationRatio r D tSym yMin yMax) rho) rho 0 j)
      atTop
      (𝓝 (Q0 * (r / (yMin + r)) * ΓInf ^ ((j : ℝ) * rho + (rho - 1) / 2))) := by
  intro ΓInf
  have hyMax : 0 < yMax := hyMin.trans hylim
  have hΓ_lim := tendsto_concentrationRatio_tSym_atTop hr hD hyMin hyMax
  have hΓInf_ne : ΓInf ≠ 0 := (div_pos (by linarith) (by linarith)).ne'
  have hpow : Tendsto
      (fun tSym ↦ Q0 * channelImpulseResponse r D tSym yMin 1 *
        concentrationRatio r D tSym yMin yMax ^ ((j : ℝ) * rho + (rho - 1) / 2))
      atTop
      (𝓝 (Q0 * (r / (yMin + r)) * ΓInf ^ ((j : ℝ) * rho + (rho - 1) / 2))) :=
    (tendsto_const_nhds.mul (tendsto_channelImpulseResponse_one_atTop hD)).mul
      (hΓ_lim.rpow tendsto_const_nhds (Or.inl hΓInf_ne))
  refine hpow.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with tSym ht
  exact (cskctThreshold_isiFree_eq_rpow hr hD ht hyMin hylim hQ0 hM).symm

/-- As $t_{\mathrm{sym}} \to \infty$, the ISI-free ($k = 0$) CSK-CT symbol error probability
$P_{e, m}(S_j)(t_{\mathrm{sym}})$ converges to the corresponding steady-state Gaussian symbol error
probability evaluated at the steady-state threshold, mean, and standard deviation. -/
theorem tendsto_isiFree_symbolErrorProb_tSym_atTop {r D yMin yMax ym Q0 rho : ℝ} {M j : ℕ}
    (hr : 0 < r) (hD : 0 < D) (hyMin : 0 < yMin) (hylim : yMin < yMax) (hym : 0 < ym)
    (hQ0 : 0 < Q0) (hM : 2 ≤ M) :
    let ΓInf := (yMax + r) / (yMin + r)
    let QInf := scaledReleaseConc Q0 ΓInf rho
    let tauInf : ℕ → ℝ := fun i ↦ Q0 * (r / (yMin + r)) * ΓInf ^ ((i : ℝ) * rho + (rho - 1) / 2)
    let hmInf := r / (ym + r)
    let meanInf := QInf j * hmInf
    let stdDevInf := Real.sqrt (QInf j * hmInf * (1 - hmInf))
    Tendsto
      (fun tSym ↦
        let Q := scaledReleaseConc Q0 (concentrationRatio r D tSym yMin yMax) rho
        symbolErrorProb M (cskctThreshold r D tSym yMin yMax M Q rho 0)
          (conditionalTotalSignal r D tSym yMin yMax ym M Q 0 j)
          (Real.sqrt (conditionalTotalVariance r D tSym yMin yMax ym M Q 0 j)) j)
      atTop
      (𝓝 (symbolErrorProb M tauInf meanInf stdDevInf j)) := by
  intro ΓInf QInf tauInf hmInf meanInf stdDevInf
  have hyMax : 0 < yMax := hyMin.trans hylim
  have hM_pos : 0 < M := Nat.zero_lt_of_lt hM
  have hmean :
      Tendsto
        (fun tSym ↦
          conditionalTotalSignal r D tSym yMin yMax ym M
            (scaledReleaseConc Q0 (concentrationRatio r D tSym yMin yMax) rho) 0 j)
        atTop (𝓝 meanInf) := by
    simp_rw [conditionalTotalSignal_def, expectedISI_zero, add_zero]
    exact (tendsto_scaledReleaseConc_tSym_atTop hr hD hyMin hyMax j).mul
      (tendsto_channelImpulseResponse_one_atTop hD)
  have hstd :
      Tendsto
        (fun tSym ↦
          Real.sqrt (conditionalTotalVariance r D tSym yMin yMax ym M
            (scaledReleaseConc Q0 (concentrationRatio r D tSym yMin yMax) rho) 0 j))
        atTop (𝓝 stdDevInf) := by
    simp_rw [conditionalTotalVariance_def, isiVariance_zero, add_zero,
      conditionalSignalVariance_def]
    exact (((tendsto_scaledReleaseConc_tSym_atTop hr hD hyMin hyMax j).mul
      (tendsto_channelImpulseResponse_one_atTop hD)).mul
        (tendsto_const_nhds.sub (tendsto_channelImpulseResponse_one_atTop hD))).sqrt
  have hstdInf_pos : 0 < stdDevInf := by
    have hΓInf_pos : 0 < ΓInf := div_pos (by linarith) (by linarith)
    have hhmInf_pos : 0 < hmInf := by positivity
    have hhmInf_lt : hmInf < 1 := (div_lt_one (by linarith)).2 (by linarith)
    have hQInf_pos : 0 < QInf j := scaledReleaseConc_pos hQ0 hΓInf_pos j
    have : 0 < QInf j * hmInf * (1 - hmInf) := mul_pos (mul_pos hQInf_pos hhmInf_pos)
      (sub_pos.2 hhmInf_lt)
    exact Real.sqrt_pos.2 this
  have hden_ne : Real.sqrt 2 * stdDevInf ≠ 0 :=
    mul_ne_zero (Real.sqrt_pos.2 zero_lt_two).ne' hstdInf_pos.ne'
  have htau : ∀ i,
      Tendsto
        (fun tSym ↦
          cskctThreshold r D tSym yMin yMax M
            (scaledReleaseConc Q0 (concentrationRatio r D tSym yMin yMax) rho) rho 0 i)
        atTop (𝓝 (tauInf i)) :=
    fun i ↦ tendsto_isiFree_cskctThreshold_tSym_atTop hr hD hyMin hylim hQ0 hM_pos
  have herfc_up : ∀ i,
      Tendsto
        (fun tSym ↦
          0.5 * TauCeti.Real.erfc
            ((cskctThreshold r D tSym yMin yMax M
                (scaledReleaseConc Q0 (concentrationRatio r D tSym yMin yMax) rho) rho 0 i -
              conditionalTotalSignal r D tSym yMin yMax ym M
                (scaledReleaseConc Q0 (concentrationRatio r D tSym yMin yMax) rho) 0 j) /
            (Real.sqrt 2 *
              Real.sqrt (conditionalTotalVariance r D tSym yMin yMax ym M
                (scaledReleaseConc Q0 (concentrationRatio r D tSym yMin yMax) rho) 0 j))))
        atTop
        (𝓝 (0.5 * TauCeti.Real.erfc ((tauInf i - meanInf) / (Real.sqrt 2 * stdDevInf)))) := by
    intro i
    have hq := ((htau i).sub hmean).div (tendsto_const_nhds.mul hstd) hden_ne
    exact tendsto_const_nhds.mul (TauCeti.Real.continuous_erfc.continuousAt.tendsto.comp hq)
  have herfc_lo : ∀ i,
      Tendsto
        (fun tSym ↦
          0.5 * TauCeti.Real.erfc
            ((conditionalTotalSignal r D tSym yMin yMax ym M
                (scaledReleaseConc Q0 (concentrationRatio r D tSym yMin yMax) rho) 0 j -
              cskctThreshold r D tSym yMin yMax M
                (scaledReleaseConc Q0 (concentrationRatio r D tSym yMin yMax) rho) rho 0 i) /
            (Real.sqrt 2 *
              Real.sqrt (conditionalTotalVariance r D tSym yMin yMax ym M
                (scaledReleaseConc Q0 (concentrationRatio r D tSym yMin yMax) rho) 0 j))))
        atTop
        (𝓝 (0.5 * TauCeti.Real.erfc ((meanInf - tauInf i) / (Real.sqrt 2 * stdDevInf)))) := by
    intro i
    have hq := (hmean.sub (htau i)).div (tendsto_const_nhds.mul hstd) hden_ne
    exact tendsto_const_nhds.mul (TauCeti.Real.continuous_erfc.continuousAt.tendsto.comp hq)
  simp_rw [symbolErrorProb_def]
  split_ifs
  · exact herfc_up 0
  · exact (herfc_lo (j - 1)).add (herfc_up j)
  · exact herfc_lo (M - 2)
  · exact tendsto_const_nhds

/-- As $t_{\mathrm{sym}} \to \infty$, the ISI-free ($k = 0$) CSK-CT network-wide total error
probability $P_e(t_{\mathrm{sym}})$ converges to the steady-state total error probability. -/
theorem tendsto_isiFree_totalErrorProb_tSym_atTop {r D yMin yMax Q0 rho : ℝ} {K M : ℕ}
    {y : ℕ → ℝ} (hr : 0 < r) (hD : 0 < D) (hyMin : 0 < yMin) (hylim : yMin < yMax)
    (hQ0 : 0 < Q0) (hM : 2 ≤ M) (hy : ∀ m ∈ Finset.Icc 1 K, 0 < y m) :
    let ΓInf := (yMax + r) / (yMin + r)
    let QInf := scaledReleaseConc Q0 ΓInf rho
    let tauInf : ℕ → ℝ := fun i ↦ Q0 * (r / (yMin + r)) * ΓInf ^ ((i : ℝ) * rho + (rho - 1) / 2)
    let meanInf := fun m j ↦ QInf j * (r / (y m + r))
    let stdDevInf :=
      fun m j ↦ Real.sqrt (QInf j * (r / (y m + r)) * (1 - r / (y m + r)))
    Tendsto
      (fun tSym ↦
        let Q := scaledReleaseConc Q0 (concentrationRatio r D tSym yMin yMax) rho
        totalErrorProb K M (cskctThreshold r D tSym yMin yMax M Q rho 0)
          (fun m j ↦ conditionalTotalSignal r D tSym yMin yMax (y m) M Q 0 j)
          (fun m j ↦ Real.sqrt (conditionalTotalVariance r D tSym yMin yMax (y m) M Q 0 j)))
      atTop
      (𝓝 (totalErrorProb K M tauInf meanInf stdDevInf)) := by
  intro ΓInf QInf tauInf meanInf stdDevInf
  simp_rw [totalErrorProb_def, transmitterErrorProb_def]
  refine tendsto_const_nhds.mul (tendsto_sum_finset _ fun m hm ↦ ?_)
  refine tendsto_const_nhds.mul (tendsto_sum_finset _ fun j _ ↦ ?_)
  exact tendsto_isiFree_symbolErrorProb_tSym_atTop hr hD hyMin hylim (hy m hm) hQ0 hM

end Papers.arxiv_2310_13991

end

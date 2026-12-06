module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Łukasz Stępień, "Adaptive step-size control
   for global approximation of SDEs driven by countably dimensional Wiener process",
   arXiv:2303.13171 (v1), https://arxiv.org/abs/2303.13171. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_13171.AdaptiveStepSize

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Asymptotically (Almost) Optimal Algorithms in $\chi_{noneq}$ and $\chi_{eq}$ (Section 4.3)

This module formalizes Section 4.3 (Theorem 3, equations `(49)`–`(52)`, and Remarks 7–8) of Łukasz
Stępień, *Adaptive step-size control for global approximation of SDEs driven by countably
dimensional Wiener process* (`arXiv:2303.13171v1`, submitted 2023-03-23) under standard Lean axioms:

1. **General lower bounds (Eq. `(49)`)**: proves monotonicity
   and divergence of $\delta^{-1}(n^{-1/2})$, strict domination
   $\delta^{-1}(n^{-1/2}) < M_n$ eventually for every $M \in \mathcal{G}_\delta$
   (`eventually_decayInv_lt_of_mem_admissibleTruncations`), non-attainability of
   $M_n \approx \delta^{-1}(n^{-1/2})$ under moderate lower-scaling decay
   (`not_asympEq_decayInv_of_mem_admissibleTruncations`), and the general lower bounds
   `th_final_AC_noneq_lower` and `th_final_AC_eq_lower` across all $\overline{X} \in \chi_{noneq}$
   and $\overline{X} \in \chi_{eq}$ when $\sigma \not\equiv 0$ on $[0, T]$.
2. **Logarithmic-decay counterexample (`main.tex:700-701`) and exact necessary-and-sufficient
   characterization**: proves `not_exists_littleO_admissibleTruncations_logDecay` on genuine
   countably-infinite-dimensional SDE data with $\delta(k) = 1 / \log(k + 2)$ and
   $M_n = (n + 1)(\lceil e^{\sqrt{n}} \rceil + 1)$ showing $\delta^{-1}(n^{-1/2}) = o(M_n)$ while
   no $M^* \in \mathcal{G}_\delta$ satisfies $M_n^* = o(M_n)$, and proves the sharp unconstrained
   characterization `exists_admissibleTruncation_littleO_iff` (`(∃ M^* ∈ G_δ, M^* = o(M)) ↔
   ∀ c > 0, √n δ(⌊c M_n⌋) → 0`) yielding `th_AC_final_almost_optimal_of_tendsto`.
3. **Scaling-decay almost-optimal construction (`th_AC_final_almost_optimal`, eqs. `(50)`–`(51)`)
   and Remark 7 (`remark_asymptotic_benefit`)**: introduces `IsScalingDecaySeq` (proved for all
   power decays $(k + 1)^{-q}$, $q > 0$, in `isScalingDecaySeq_rpow`), constructs for every
   sequence $M$ with $\delta^{-1}(n^{-1/2}) = o(M_n)$ an admissible sequence
   $M^* \in \mathcal{G}_\delta$ with $M_n^* = o(M_n)$ (and unbounded gain
   $(M_n / M_n^*)^{1/2} \to +\infty$, Remark 7) such that `adaptiveEulerMethod` and
   `equidistantEulerMethod` satisfy `(50)` and `(51)`, together with the logarithmic divisor
   construction Eq. (52) (`logDivTruncation_mem_admissibleTruncations`).

## Main declarations

* `Papers.arxiv_2303_13171.monotone_decayInv_sqrt`,
  `Papers.arxiv_2303_13171.tendsto_decayInv_sqrt_atTop`,
  `Papers.arxiv_2303_13171.eventually_decayInv_lt_of_mem_admissibleTruncations`,
  `Papers.arxiv_2303_13171.not_asympEq_decayInv_of_mem_admissibleTruncations`
* `Papers.arxiv_2303_13171.th_final_AC_noneq_lower`,
  `Papers.arxiv_2303_13171.th_final_AC_eq_lower`
* `Papers.arxiv_2303_13171.IsScalingDecaySeq`,
  `Papers.arxiv_2303_13171.isScalingDecaySeq_rpow`
* `Papers.arxiv_2303_13171.not_exists_littleO_admissibleTruncations_logDecay`
* `Papers.arxiv_2303_13171.exists_admissibleTruncation_littleO`,
  `Papers.arxiv_2303_13171.th_AC_final_almost_optimal`,
  `Papers.arxiv_2303_13171.exists_admissibleTruncation_littleO_iff`,
  `Papers.arxiv_2303_13171.th_AC_final_almost_optimal_of_tendsto`,
  `Papers.arxiv_2303_13171.remark_asymptotic_benefit`,
  `Papers.arxiv_2303_13171.logDivTruncation_mem_admissibleTruncations`

## Source correspondence

* `main.tex` (`arXiv:2303.13171v1`, lines 687–746):
  * Theorem 3 (eq. `(49)`):
    `th_final_AC_noneq_lower`, `th_final_AC_eq_lower`.
  * Theorem 3 (eqs. `(50)`–`(51)`):
    `exists_admissibleTruncation_littleO`, `th_AC_final_almost_optimal`,
    `exists_admissibleTruncation_littleO_iff`, `th_AC_final_almost_optimal_of_tendsto`,
    `not_exists_littleO_admissibleTruncations_logDecay`.
  * Eq. `(52)` and Remark 7 (`main.tex:721-741`):
    `logDivTruncation_mem_admissibleTruncations`, `remark_asymptotic_benefit`.

## Formalization Notes

See `README.md#formalization-notes` for Theorem 3 (`main.tex:696, 700-713`):
(1) when $\sigma \equiv 0$, both sides of `(49)`–`(51)` vanish (`methodCost = 0`,
$\mathcal{C}_\diamond = 0$), so asymptotic ratio relations hold under $\sigma \not\equiv 0$;
(2) for slowly decaying $\delta(k) = 1 / \log(k + 2)$, $\delta^{-1}(n^{-1/2}) = o(M_n)$ alone does
not guarantee the existence of $M^* \in \mathcal{G}_\delta$ with $M_n^* = o(M_n)$
(`not_exists_littleO_admissibleTruncations_logDecay`); `IsScalingDecaySeq δ` suffices for every $M$
with $\delta^{-1}(n^{-1/2}) = o(M_n)$ (`th_AC_final_almost_optimal`), while for arbitrary
`IsDecaySeq δ` without scaling assumptions the exact necessary-and-sufficient condition is
`∀ c > 0, √n * δ(⌊c * M n⌋₊) → 0` (`exists_admissibleTruncation_littleO_iff`,
`th_AC_final_almost_optimal_of_tendsto`).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2303_13171

/-! ### Section 1: Generalized inverse asymptotics and Theorem 3 general lower bounds (`(49)`) -/

section GeneralLowerBounds

private lemma bddAbove_gt_decaySeq {δ : ℕ → ℝ} (hδ : IsDecaySeq δ) {ε : ℝ} (hε : 0 < ε) :
    BddAbove {m : ℕ | ε < δ m} := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hδ.tendsto.eventually (Iio_mem_nhds hε))
  refine ⟨N, fun m hm ↦ ?_⟩
  by_contra hmn
  push Not at hmn
  linarith [hN m hmn.le, show ε < δ m from hm]

/-- Monotonicity of `n ↦ decayInv δ ((n : ℝ)^(-1/2))` on `ℕ`. -/
theorem monotone_decayInv_sqrt {δ : ℕ → ℝ} (hδ : IsDecaySeq δ) :
    Monotone (fun n : ℕ ↦ decayInv δ ((n : ℝ) ^ (-(1 / 2 : ℝ)))) := by
  intro i j hij
  dsimp only
  rcases Nat.eq_zero_or_pos i with rfl | hi_pos
  · rw [Nat.cast_zero, Real.zero_rpow (by norm_num)]
    have huniv : {m : ℕ | (0 : ℝ) < δ m} = Set.univ :=
      Set.eq_univ_of_forall fun m ↦ hδ.pos m
    rw [decayInv_def, huniv, csSup_of_not_bddAbove not_bddAbove_univ]
    simp
  · have hj_pos : 0 < j := lt_of_lt_of_le hi_pos hij
    have hi_r : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr hi_pos
    have hj_r : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj_pos
    have hij_r : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
    have hpow_le : (j : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (i : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg hj_r.le, Real.rpow_neg hi_r.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hi_r (1 / 2 : ℝ))
        (Real.rpow_le_rpow hi_r.le hij_r (by norm_num))
    have hbdd := bddAbove_gt_decaySeq hδ (Real.rpow_pos_of_pos hj_r (-(1 / 2 : ℝ)))
    rcases Set.eq_empty_or_nonempty {m : ℕ | (i : ℝ) ^ (-(1 / 2 : ℝ)) < δ m} with hemp | hne
    · rw [decayInv_def, hemp]; simp
    · rw [decayInv_def, decayInv_def]
      exact csSup_le_csSup hbdd hne fun m hm ↦ hpow_le.trans_lt hm

/-- For every decay sequence `δ`, `decayInv δ ((n : ℝ)^(-1/2)) → +∞` as `n → +∞`. -/
theorem tendsto_decayInv_sqrt_atTop {δ : ℕ → ℝ} (hδ : IsDecaySeq δ) :
    Tendsto (fun n : ℕ ↦ decayInv δ ((n : ℝ) ^ (-(1 / 2 : ℝ)))) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro K
  have hrpow_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hrpow_lim.eventually (Iio_mem_nhds (hδ.pos K)))
  refine ⟨max 1 N, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_left 1 N).trans hn
  have hnN : N ≤ n := (le_max_right 1 N).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hbdd := bddAbove_gt_decaySeq hδ (Real.rpow_pos_of_pos hn_pos (-(1 / 2 : ℝ)))
  rw [decayInv_def]
  exact le_csSup hbdd (hN n hnN)

/-- Strict eventual domination `decayInv δ ((n : ℝ)^(-1/2)) < G n` for every
`G ∈ admissibleTruncations δ` (`main.tex:718`). -/
theorem eventually_decayInv_lt_of_mem_admissibleTruncations {δ : ℕ → ℝ} (hδ : IsDecaySeq δ)
    {G : ℕ → ℕ} (hG : G ∈ admissibleTruncations δ) :
    ∀ᶠ n : ℕ in atTop, decayInv δ ((n : ℝ) ^ (-(1 / 2 : ℝ))) < G n := by
  have hrpow_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hrpow_lim.eventually (Iio_mem_nhds (hδ.pos 0)),
    (mem_admissibleTruncations_iff.mp hG).2.2.eventually (Iio_mem_nhds zero_lt_one),
    eventually_ge_atTop 1]
    with n h0_mem hprod_lt hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hne : {m : ℕ | (n : ℝ) ^ (-(1 / 2 : ℝ)) < δ m}.Nonempty := ⟨0, h0_mem⟩
  have hbdd := bddAbove_gt_decaySeq hδ (Real.rpow_pos_of_pos hn_pos (-(1 / 2 : ℝ)))
  have hsSup_mem : (n : ℝ) ^ (-(1 / 2 : ℝ)) < δ (decayInv δ ((n : ℝ) ^ (-(1 / 2 : ℝ)))) := by
    rw [decayInv_def]; exact Nat.sSup_mem hne hbdd
  have hG_lt : δ (G n) < (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have hinv : (Real.sqrt (n : ℝ))⁻¹ = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hn_pos.le]
    rw [← hinv]
    calc δ (G n) = (Real.sqrt (n : ℝ) * δ (G n)) * (Real.sqrt (n : ℝ))⁻¹ := by
          field_simp [hsq_pos.ne']
      _ < 1 * (Real.sqrt (n : ℝ))⁻¹ := mul_lt_mul_of_pos_right hprod_lt (inv_pos.mpr hsq_pos)
      _ = (Real.sqrt (n : ℝ))⁻¹ := one_mul _
  by_contra hnot_lt
  push Not at hnot_lt
  have hanti := hδ.strictAnti.antitone hnot_lt
  linarith

/-- Non-attainability of `G n ≈ decayInv δ (n^(-1/2))` (`main.tex:720`): under moderate lower
scaling `∃ c > 0, ∀ᶠ k, c * δ k ≤ δ (2 * k)`, no `G ∈ admissibleTruncations δ` can satisfy
`AsympEq (fun n ↦ (G n : ℝ)) (fun n ↦ (decayInv δ ((n : ℝ)^(-1/2)) : ℝ))`. -/
theorem not_asympEq_decayInv_of_mem_admissibleTruncations {δ : ℕ → ℝ} (hδ : IsDecaySeq δ)
    (hmod : ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop, c * δ k ≤ δ (2 * k))
    {G : ℕ → ℕ} (hG : G ∈ admissibleTruncations δ) :
    ¬ AsympEq (fun n ↦ (G n : ℝ)) (fun n ↦ (decayInv δ ((n : ℝ) ^ (-(1 / 2 : ℝ))) : ℝ)) := by
  intro hasymp
  obtain ⟨c, hc_pos, hck⟩ := hmod
  have hd_top := tendsto_decayInv_sqrt_atTop hδ
  have hrpow_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
  have hquot_lt : ∀ᶠ n : ℕ in atTop,
      (G n : ℝ) / (decayInv δ ((n : ℝ) ^ (-(1 / 2 : ℝ))) : ℝ) < 2 :=
    (asympEq_iff.mp hasymp).2.eventually (Iio_mem_nhds (by norm_num))
  have hprod_lt : ∀ᶠ n : ℕ in atTop, Real.sqrt (n : ℝ) * δ (G n) < c :=
    (mem_admissibleTruncations_iff.mp hG).2.2.eventually (Iio_mem_nhds hc_pos)
  have hev := (hd_top.eventually hck).and
    ((hd_top.eventually_ge_atTop 1).and
      ((hrpow_lim.eventually (Iio_mem_nhds (hδ.pos 0))).and
        (hquot_lt.and (hprod_lt.and (eventually_ge_atTop 1)))))
  obtain ⟨n, hn_all⟩ := eventually_atTop.mp hev
  obtain ⟨hmod_n, hd1, h0_mem, hq_n, hprod_n, hn1⟩ := hn_all n le_rfl
  set d := decayInv δ ((n : ℝ) ^ (-(1 / 2 : ℝ)))
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
  have hG_le : G n ≤ 2 * d := by
    have hlt : (G n : ℝ) < 2 * (d : ℝ) := by
      have hm := (div_lt_iff₀ hd_pos).mp hq_n
      linarith
    exact_mod_cast hlt.le
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsSup_mem : (n : ℝ) ^ (-(1 / 2 : ℝ)) < δ d := by
    rw [show d = sSup {m : ℕ | (n : ℝ) ^ (-(1 / 2 : ℝ)) < δ m} from decayInv_def _ _]
    exact Nat.sSup_mem ⟨0, h0_mem⟩ (bddAbove_gt_decaySeq hδ (Real.rpow_pos_of_pos hn_pos _))
  have hδG_ge : c * (n : ℝ) ^ (-(1 / 2 : ℝ)) < δ (G n) := by
    calc c * (n : ℝ) ^ (-(1 / 2 : ℝ)) < c * δ d := mul_lt_mul_of_pos_left hsSup_mem hc_pos
      _ ≤ δ (2 * d) := hmod_n
      _ ≤ δ (G n) := hδ.strictAnti.antitone hG_le
  have hmul_c : c < Real.sqrt (n : ℝ) * δ (G n) := by
    have hm := mul_lt_mul_of_pos_left hδG_ge hsq_pos
    have hid : Real.sqrt (n : ℝ) * (c * (n : ℝ) ^ (-(1 / 2 : ℝ))) = c := by
      rw [Real.sqrt_eq_rpow, mul_left_comm, ← Real.rpow_add hn_pos]
      norm_num
    rwa [hid] at hm
  linarith

private lemma asympLe_of_eventually_le_left {a₁ a₂ b : ℕ → ℝ}
    (hle : ∀ᶠ n in atTop, a₁ n ≤ a₂ n) (h : AsympLe a₂ b) :
    AsympLe a₁ b := by
  rw [asympLe_iff_eventually_lt] at h ⊢
  refine ⟨h.1, fun c hc ↦ ?_⟩
  filter_upwards [h.1, hle, h.2 c hc] with n hb ha12 h2c
  exact (div_le_div_of_nonneg_right ha12 hb.le).trans_lt h2c

/-- **Theorem 3 (Eq. `(49)` for $\chi_{noneq}$, `main.tex:696`)**:
for every admissible method `alg ∈ \chi_{noneq}` and non-degenerate `σ ≢ 0` on `[0, T]`,
`(decayInv δ (n^(-1/2)))^(1/2) * constNoneq T σ ⪅
  (methodCost T σ alg n)^(1/2) * ‖X - alg.eval n‖₂`. -/
theorem th_final_AC_noneq_lower {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T C₁ C₂ : ℝ} {δ : ℕ → ℝ}
    {a : ℝ → ℝ → ℝ} {σ : ℝ → SeqL2} (ha : DriftHypotheses T C₁ a)
    (hσ : DiffusionHypotheses T C₂ δ σ) (x₀ : ℝ)
    (hσ_ne : ∃ t ∈ Icc 0 T, σ t ≠ 0) (alg : AdmissibleMethod W P T δ) :
    AsympLe
      (fun n ↦ Real.sqrt (decayInv δ ((n : ℝ) ^ (-(1 / 2 : ℝ))) : ℝ) * constNoneq T σ)
      (fun n ↦ Real.sqrt (methodCost T σ alg n) *
        l2ProcessNorm P T (fun t ω ↦ sol ℱ W P T a σ x₀ t ω - alg.eval n t ω)) := by
  refine asympLe_of_eventually_le_left ?_ (proof_lower_bound_noneq hW ha hσ x₀ hσ_ne alg)
  filter_upwards [decayInv_le_of_mem_admissibleTruncations hσ.decay alg.mem_trunc] with n hle
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (Nat.cast_le.mpr hle))
    (constNoneq_nonneg hσ.pos_T.le σ)

/-- **Theorem 3 (Eq. `(49)` for $\chi_{eq}$, `main.tex:696`)**:
for every equidistant admissible method `alg ∈ \chi_{eq}` and non-degenerate `σ ≢ 0` on `[0, T]`,
`(decayInv δ (n^(-1/2)))^(1/2) * constEq T σ ⪅ (methodCost T σ alg n)^(1/2) * ‖X - alg.eval n‖₂`. -/
theorem th_final_AC_eq_lower {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T C₁ C₂ : ℝ} {δ : ℕ → ℝ}
    {a : ℝ → ℝ → ℝ} {σ : ℝ → SeqL2} (ha : DriftHypotheses T C₁ a)
    (hσ : DiffusionHypotheses T C₂ δ σ) (x₀ : ℝ)
    (hσ_ne : ∃ t ∈ Icc 0 T, σ t ≠ 0) (alg : AdmissibleMethod W P T δ)
    (heq : alg.IsEquidistant hσ.pos_T) :
    AsympLe
      (fun n ↦ Real.sqrt (decayInv δ ((n : ℝ) ^ (-(1 / 2 : ℝ))) : ℝ) * constEq T σ)
      (fun n ↦ Real.sqrt (methodCost T σ alg n) *
        l2ProcessNorm P T (fun t ω ↦ sol ℱ W P T a σ x₀ t ω - alg.eval n t ω)) := by
  refine asympLe_of_eventually_le_left ?_ (proof_lower_bound_eq hW ha hσ x₀ hσ_ne alg heq)
  filter_upwards [decayInv_le_of_mem_admissibleTruncations hσ.decay alg.mem_trunc] with n hle
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (Nat.cast_le.mpr hle))
    (constEq_nonneg T σ)

end GeneralLowerBounds

/-! ### Section 2: Logarithmic-decay counterexample (`main.tex:700`) -/

section LogDecayCounterexample

private noncomputable def logDecaySeq (k : ℕ) : ℝ :=
  1 / Real.log ((k : ℝ) + 2)

private lemma isDecaySeq_logDecaySeq : IsDecaySeq logDecaySeq := by
  have hlog_pos (k : ℕ) : 0 < Real.log ((k : ℝ) + 2) :=
    Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])
  rw [isDecaySeq_iff]
  refine ⟨fun k ↦ div_pos zero_lt_one (hlog_pos k), fun i j hij ↦ ?_, ?_⟩
  · have hij' : (i : ℝ) + 2 < (j : ℝ) + 2 := by exact_mod_cast Nat.add_lt_add_right hij 2
    exact one_div_lt_one_div_of_lt (hlog_pos i) (Real.log_lt_log (by positivity) hij')
  · have htop : Tendsto (fun k : ℕ ↦ Real.log ((k : ℝ) + 2)) atTop atTop :=
      Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact (tendsto_inv_atTop_zero.comp htop).congr fun _ ↦ (one_div _).symm

private noncomputable def logDecayVec : SeqL2 :=
  ⟨fun k : ℕ ↦ Real.sqrt ((logDecaySeq k) ^ 2 - (logDecaySeq (k + 1)) ^ 2), by
    change Memℓp _ 2
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat]
    have hterm_eq (k : ℕ) :
        ‖Real.sqrt ((logDecaySeq k) ^ 2 - (logDecaySeq (k + 1)) ^ 2)‖ ^ (2 : ℝ) =
          (logDecaySeq k) ^ 2 - (logDecaySeq (k + 1)) ^ 2 := by
      have hdec := isDecaySeq_logDecaySeq
      have hle : (logDecaySeq (k + 1)) ^ 2 ≤ (logDecaySeq k) ^ 2 :=
        pow_le_pow_left₀ (hdec.pos _).le (hdec.strictAnti (Nat.lt_succ_self k)).le 2
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.rpow_two,
        Real.sq_sqrt (sub_nonneg.mpr hle)]
    simp_rw [hterm_eq]
    refine summable_of_sum_range_le (c := (logDecaySeq 0) ^ 2) (fun k ↦ ?_) (fun N ↦ ?_)
    · have hdec := isDecaySeq_logDecaySeq
      exact sub_nonneg.mpr
        (pow_le_pow_left₀ (hdec.pos _).le (hdec.strictAnti (Nat.lt_succ_self k)).le 2)
    · have htel (m : ℕ) : ∑ k ∈ range m, ((logDecaySeq k) ^ 2 - (logDecaySeq (k + 1)) ^ 2) =
          (logDecaySeq 0) ^ 2 - (logDecaySeq m) ^ 2 := by
        induction m with
        | zero => simp
        | succ m ih => rw [Finset.sum_range_succ, ih]; ring
      rw [htel N]
      linarith [sq_nonneg (logDecaySeq N)]⟩

private lemma norm_logDecayVec_sub_projL2 (M : ℕ) :
    ‖logDecayVec - projL2 M logDecayVec‖ = logDecaySeq M := by
  have hdec := isDecaySeq_logDecaySeq
  have hsq_item (i : ℕ) :
      ((logDecayVec - projL2 M logDecayVec : SeqL2) i) ^ 2 =
        if M ≤ i then (logDecaySeq i) ^ 2 - (logDecaySeq (i + 1)) ^ 2 else 0 := by
    change (logDecayVec i - projL2 M logDecayVec i) ^ 2 = _
    rw [projL2_apply]
    by_cases hlt : i < M
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h, sub_self, zero_pow two_ne_zero,
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hlt)]
    · have hge : M ≤ i := not_lt.mp hlt
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt, sub_zero,
        ite_eq_left_iff.mpr fun h ↦ absurd hge h]
      change (Real.sqrt ((logDecaySeq i) ^ 2 - (logDecaySeq (i + 1)) ^ 2)) ^ 2 = _
      exact Real.sq_sqrt (sub_nonneg.mpr
        (pow_le_pow_left₀ (hdec.pos _).le (hdec.strictAnti (Nat.lt_succ_self i)).le 2))
  have hhasSum : HasSum (fun k : ℕ ↦ (logDecaySeq (k + M)) ^ 2 - (logDecaySeq (k + M + 1)) ^ 2)
      ((logDecaySeq M) ^ 2) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    · have htel (N : ℕ) :
          ∑ k ∈ range N, ((logDecaySeq (k + M)) ^ 2 - (logDecaySeq (k + M + 1)) ^ 2) =
            (logDecaySeq M) ^ 2 - (logDecaySeq (N + M)) ^ 2 := by
        induction N with
        | zero => simp
        | succ N ih => rw [Finset.sum_range_succ, ih]; ring_nf
      simp_rw [htel]
      have hlim : Tendsto (fun N : ℕ ↦ (logDecaySeq (N + M)) ^ 2) atTop (𝓝 0) := by
        simpa using (hdec.tendsto.comp
          (tendsto_atTop_mono (fun N ↦ Nat.le_add_right N M) tendsto_id)).pow 2
      simpa using tendsto_const_nhds.sub hlim
    · intro k
      exact sub_nonneg.mpr
        (pow_le_pow_left₀ (hdec.pos _).le (hdec.strictAnti (Nat.lt_succ_self _)).le 2)
  have hpre0 : ∑ i ∈ range M, ((logDecayVec - projL2 M logDecayVec : SeqL2) i) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [hsq_item, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt (Finset.mem_range.mp hi))]
  have htail : HasSum (fun k : ℕ ↦ ((logDecayVec - projL2 M logDecayVec : SeqL2) (k + M)) ^ 2)
      ((logDecaySeq M) ^ 2 -
        ∑ i ∈ range M, ((logDecayVec - projL2 M logDecayVec : SeqL2) i) ^ 2) := by
    rw [hpre0, sub_zero]
    exact hhasSum.congr_fun fun k ↦ by
      rw [hsq_item (k + M), ite_eq_left_iff.mpr fun h ↦ absurd (Nat.le_add_left M k) h]
  have hshift := (hasSum_nat_add_iff' M).mp htail
  have hnorm_sq : ‖logDecayVec - projL2 M logDecayVec‖ ^ 2 = (logDecaySeq M) ^ 2 := by
    rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat]
    have h1 : (∑' i : ℕ, ‖(logDecayVec - projL2 M logDecayVec : SeqL2) i‖ ^ (2 : ℝ)) =
        (logDecaySeq M) ^ 2 := by
      have hfn : (fun i : ℕ ↦ ‖(logDecayVec - projL2 M logDecayVec : SeqL2) i‖ ^ (2 : ℝ)) =
          fun i : ℕ ↦ ((logDecayVec - projL2 M logDecayVec : SeqL2) i) ^ 2 := by
        ext i
        rw [Real.norm_eq_abs, Real.rpow_two, sq_abs]
      rw [hfn, hshift.tsum_eq]
    rw [h1, ← Real.rpow_natCast ((logDecaySeq M ^ 2) ^ _),
      ← Real.rpow_mul (sq_nonneg _),
      show (1 / (2 : ℝ)) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
  nlinarith [norm_nonneg (logDecayVec - projL2 M logDecayVec), hdec.pos M]

/-- **Counterexample to the unrestricted second clause of Theorem 3 (`main.tex:700-701`)**: under
standard Lean axioms, there exist genuine SDE coefficients `(a, σ)` on `[0, 1]` satisfying `(A1)`–
`(A4)` and `(S1)`–`(S3)` with `σ ≢ 0` (and genuinely infinite-dimensional `σ(t)` of exact tail
order `δ(k) = 1 / log(k + 2)`), together with a monotone diverging truncation sequence `M`
satisfying `decayInv δ (n^(-1/2)) = o(M_n)`, such that **no** `M^* ∈ admissibleTruncations δ` can
satisfy `M^*_n = o(M_n)`. -/
theorem not_exists_littleO_admissibleTruncations_logDecay :
    ∃ (T C₁ C₂ : ℝ) (δ : ℕ → ℝ) (a : ℝ → ℝ → ℝ) (σ : ℝ → SeqL2) (M : ℕ → ℕ),
      DriftHypotheses T C₁ a ∧
      DiffusionHypotheses T C₂ δ σ ∧
      (∃ t ∈ Icc 0 T, σ t ≠ 0) ∧
      Monotone M ∧
      Tendsto M atTop atTop ∧
      LittleO (fun n ↦ (decayInv δ ((n : ℝ) ^ (-(1 / 2 : ℝ))) : ℝ)) (fun n ↦ (M n : ℝ)) ∧
      ¬ ∃ M_star ∈ admissibleTruncations δ,
          LittleO (fun n ↦ (M_star n : ℝ)) (fun n ↦ (M n : ℝ)) := by
  let a : ℝ → ℝ → ℝ := fun _ x ↦ -x
  have ha : DriftHypotheses 1 1 a :=
    { pos_T := zero_lt_one
      pos_C₁ := zero_lt_one
      cont_uncurry := continuous_snd.neg.continuousOn
      contDiff_x _ _ := contDiff_id.neg
      cont_deriv_x := by
        have heq : (fun p : ℝ × ℝ ↦ deriv (fun x : ℝ ↦ -x) p.2) = fun _ ↦ -1 := by
          ext p; simp
        rw [heq]; exact continuousOn_const
      cont_deriv2_x := by
        have heq : (fun p : ℝ × ℝ ↦ deriv (deriv (fun x : ℝ ↦ -x)) p.2) = fun _ ↦ 0 := by
          ext p; simp [show deriv (fun x : ℝ ↦ -x) = fun _ ↦ -1 by ext y; simp]
        rw [heq]; exact continuousOn_const
      a1 _ _ _ _ x := by dsimp [a]; rw [sub_self, abs_zero]; positivity
      a2 _ _ := by simp [a]
      a3 _ _ x y := by dsimp [a]; rw [show -x - -y = -(x - y) by ring, abs_neg, one_mul]
      a4 _ _ _ _ := by simp [a] }
  let σ : ℝ → SeqL2 := fun t ↦ (1 + max 0 (min t 1)) • logDecayVec
  have hnorm_v : ‖logDecayVec‖ = logDecaySeq 0 := by
    have hp0 : projL2 0 logDecayVec = 0 := by ext i; simp
    simpa [hp0] using norm_logDecayVec_sub_projL2 0
  have hC₂_pos : 0 < max 2 (2 * logDecaySeq 0) :=
    lt_of_lt_of_le zero_lt_two (le_max_left _ _)
  have hσ : DiffusionHypotheses 1 (max 2 (2 * logDecaySeq 0)) logDecaySeq σ :=
    { pos_T := zero_lt_one
      pos_C₂ := hC₂_pos
      decay := isDecaySeq_logDecaySeq
      s1 := by
        dsimp only [σ]
        rw [min_eq_left zero_le_one, max_eq_left le_rfl, add_zero, one_smul, hnorm_v]
        exact (by linarith [isDecaySeq_logDecaySeq.pos 0] : logDecaySeq 0 ≤ 2 * logDecaySeq 0
          ).trans (le_max_right _ _)
      s2 := fun t ht s hs ↦ by
        dsimp only [σ]
        rw [← sub_smul, norm_smul, hnorm_v, min_eq_left ht.2, max_eq_right ht.1,
          min_eq_left hs.2, max_eq_right hs.1, add_sub_add_left_eq_sub, Real.norm_eq_abs]
        calc |t - s| * logDecaySeq 0
            ≤ |t - s| * (2 * logDecaySeq 0) :=
              mul_le_mul_of_nonneg_left (by linarith [isDecaySeq_logDecaySeq.pos 0]) (abs_nonneg _)
          _ ≤ |t - s| * max 2 (2 * logDecaySeq 0) :=
              mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _)
          _ = max 2 (2 * logDecaySeq 0) * |t - s| := mul_comm _ _
      s3 := fun k t ht ↦ by
        dsimp only [σ]
        have hlin : projL2 k ((1 + max 0 (min t 1)) • logDecayVec) =
            (1 + max 0 (min t 1)) • projL2 k logDecayVec := by
          ext i; simp [projL2_apply]
        rw [hlin, ← smul_sub, norm_smul, norm_logDecayVec_sub_projL2,
          min_eq_left ht.2, max_eq_right ht.1, Real.norm_of_nonneg (by linarith [ht.1])]
        have h1t : 1 + t ≤ 2 := by linarith [ht.2]
        exact mul_le_mul_of_nonneg_right (h1t.trans (le_max_left _ _))
          (isDecaySeq_logDecaySeq.pos k).le }
  have hσ_ne : ∃ t ∈ Icc (0 : ℝ) 1, σ t ≠ 0 := by
    refine ⟨0, ⟨le_rfl, zero_le_one⟩, fun h0 ↦ ?_⟩
    have hn0 : ‖σ 0‖ = 0 := by rw [h0, norm_zero]
    dsimp only [σ] at hn0
    rw [min_eq_left zero_le_one, max_eq_left le_rfl, add_zero, one_smul, hnorm_v] at hn0
    exact (isDecaySeq_logDecaySeq.pos 0).ne' hn0
  let M (n : ℕ) : ℕ := (n + 1) * (⌈Real.exp (Real.sqrt (n : ℝ))⌉₊ + 1)
  have hM_mono : Monotone M := fun i j hij ↦
    Nat.mul_le_mul (Nat.add_le_add_right hij 1)
      (Nat.add_le_add_right
        (Nat.ceil_mono (Real.exp_le_exp.mpr (Real.sqrt_le_sqrt (Nat.cast_le.mpr hij)))) 1)
  have hM_top : Tendsto M atTop atTop :=
    tendsto_atTop_mono (fun n ↦ (Nat.le_succ n).trans
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))) tendsto_id
  have hdec_le (n : ℕ) (hn : 1 ≤ n) :
      (decayInv logDecaySeq ((n : ℝ) ^ (-(1 / 2 : ℝ))) : ℝ) ≤ Real.exp (Real.sqrt (n : ℝ)) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    rcases Set.eq_empty_or_nonempty
      {m : ℕ | (n : ℝ) ^ (-(1 / 2 : ℝ)) < logDecaySeq m} with hemp | hne
    · rw [decayInv_def, hemp]; simp [(Real.exp_pos _).le]
    · set d := decayInv logDecaySeq ((n : ℝ) ^ (-(1 / 2 : ℝ)))
      have hm_mem : (n : ℝ) ^ (-(1 / 2 : ℝ)) < logDecaySeq d := by
        rw [show d = sSup {m : ℕ | (n : ℝ) ^ (-(1 / 2 : ℝ)) < logDecaySeq m}
          from decayInv_def _ _]
        exact Nat.sSup_mem hne
          (bddAbove_gt_decaySeq isDecaySeq_logDecaySeq
            (Real.rpow_pos_of_pos hn_pos (-(1 / 2 : ℝ))))
      have hlog_pos : 0 < Real.log ((d : ℝ) + 2) :=
        Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) d])
      have hrpow_eq : (n : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt (n : ℝ) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_neg hn_pos.le, ← one_div]
      rw [hrpow_eq] at hm_mem
      have hlog_lt : Real.log ((d : ℝ) + 2) < Real.sqrt (n : ℝ) :=
        (one_div_lt_one_div hsq_pos hlog_pos).mp hm_mem
      have hexp_lt : (d : ℝ) + 2 < Real.exp (Real.sqrt (n : ℝ)) := by
        rw [← Real.exp_log (by positivity : (0 : ℝ) < (d : ℝ) + 2)]
        exact Real.exp_lt_exp.mpr hlog_lt
      linarith
  have hlittleO_d : LittleO
      (fun n ↦ (decayInv logDecaySeq ((n : ℝ) ^ (-(1 / 2 : ℝ))) : ℝ))
      (fun n ↦ (M n : ℝ)) := by
    rw [littleO_iff]
    refine ⟨Eventually.of_forall fun n ↦ Nat.cast_pos.mpr (by dsimp [M]; positivity), ?_⟩
    have hinv_lim : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      simp only [one_div]
      exact (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).congr fun _ ↦ rfl
    refine squeeze_zero'
      (Eventually.of_forall fun n ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_ hinv_lim
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hceil_ge : Real.exp (Real.sqrt (n : ℝ)) ≤
        ((⌈Real.exp (Real.sqrt (n : ℝ))⌉₊ + 1 : ℕ) : ℝ) := by
      push_cast; linarith [Nat.le_ceil (Real.exp (Real.sqrt (n : ℝ)))]
    have hd_le : (decayInv logDecaySeq ((n : ℝ) ^ (-(1 / 2 : ℝ))) : ℝ) ≤
        ((⌈Real.exp (Real.sqrt (n : ℝ))⌉₊ + 1 : ℕ) : ℝ) := (hdec_le n hn).trans hceil_ge
    have hden_pos : (0 : ℝ) < ((⌈Real.exp (Real.sqrt (n : ℝ))⌉₊ + 1 : ℕ) : ℝ) := by positivity
    calc (decayInv logDecaySeq ((n : ℝ) ^ (-(1 / 2 : ℝ))) : ℝ) / (M n : ℝ)
        ≤ ((⌈Real.exp (Real.sqrt (n : ℝ))⌉₊ + 1 : ℕ) : ℝ) /
            (((n : ℝ) + 1) * ((⌈Real.exp (Real.sqrt (n : ℝ))⌉₊ + 1 : ℕ) : ℝ)) := by
          dsimp only [M]
          rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
          exact div_le_div_of_nonneg_right hd_le (by positivity)
      _ = 1 / ((n : ℝ) + 1) := by field_simp [hden_pos.ne']
  refine ⟨1, 1, max 2 (2 * logDecaySeq 0), logDecaySeq, a, σ, M, ha, hσ, hσ_ne,
    hM_mono, hM_top, hlittleO_d, ?_⟩
  rintro ⟨M_star, hMs_adm, hMs_o⟩
  rw [littleO_iff] at hMs_o
  have hMs_lt_M : ∀ᶠ n : ℕ in atTop, M_star n ≤ M n := by
    filter_upwards [hMs_o.1, hMs_o.2.eventually (Iio_mem_nhds zero_lt_one)] with n hMp hq
    have hlt : (M_star n : ℝ) < (M n : ℝ) := by
      have hm := (div_lt_one hMp).mp hq
      exact hm
    exact_mod_cast hlt.le
  have hprod_lt : ∀ᶠ n : ℕ in atTop, Real.sqrt (n : ℝ) * logDecaySeq (M_star n) < 1 / 4 :=
    (mem_admissibleTruncations_iff.mp hMs_adm).2.2.eventually (Iio_mem_nhds (by norm_num))
  obtain ⟨n, hn_all⟩ :=
    eventually_atTop.mp (hMs_lt_M.and (hprod_lt.and (eventually_ge_atTop 169)))
  obtain ⟨hle_n, hlt_quarter, hn_big⟩ := hn_all n le_rfl
  have hn_real : (169 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_big
  have hsqn_ge13 : (13 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    calc (13 : ℝ) = Real.sqrt (13 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt (by linarith)
  -- Bound n ≤ 4 * exp(√n) via exp(√n / 2)^2:
  have hn_le_exp : (n : ℝ) ≤ 4 * Real.exp (Real.sqrt (n : ℝ)) := by
    have hhalf := Real.add_one_le_exp (Real.sqrt (n : ℝ) / 2)
    have hsq_half : (Real.sqrt (n : ℝ) / 2 + 1) ^ 2 ≤
        (Real.exp (Real.sqrt (n : ℝ) / 2)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hhalf 2
    have hexp2 : (Real.exp (Real.sqrt (n : ℝ) / 2)) ^ 2 = Real.exp (Real.sqrt (n : ℝ)) := by
      rw [sq, ← Real.exp_add]; ring_nf
    rw [hexp2] at hsq_half
    have hn_eq : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt (by positivity)
    nlinarith [Real.sqrt_nonneg (n : ℝ)]
  have hexp_ge1 : (1 : ℝ) ≤ Real.exp (Real.sqrt (n : ℝ)) :=
    Real.one_le_exp (Real.sqrt_nonneg _)
  have hceil_le : ((⌈Real.exp (Real.sqrt (n : ℝ))⌉₊ + 1 : ℕ) : ℝ) ≤
      3 * Real.exp (Real.sqrt (n : ℝ)) := by
    push_cast
    have hlt := (Nat.ceil_lt_add_one (Real.exp_pos (Real.sqrt (n : ℝ))).le).le
    linarith
  have hn1_le : (n : ℝ) + 1 ≤ 8 * Real.exp (Real.sqrt (n : ℝ)) := by linarith
  have hMn_le : (M n : ℝ) + 2 ≤ Real.exp (2 * Real.sqrt (n : ℝ) + 26) := by
    have hprod_le : (M n : ℝ) ≤ 24 * (Real.exp (Real.sqrt (n : ℝ))) ^ 2 := by
      dsimp only [M]
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      refine (mul_le_mul hn1_le hceil_le (by positivity) (by positivity)).trans_eq ?_
      ring
    have hexp_sq : (Real.exp (Real.sqrt (n : ℝ))) ^ 2 = Real.exp (2 * Real.sqrt (n : ℝ)) := by
      rw [sq, ← Real.exp_add]; ring_nf
    have h26 : (26 : ℝ) ≤ Real.exp 26 := by linarith [Real.add_one_le_exp 26]
    have hexp2_ge1 : (1 : ℝ) ≤ Real.exp (2 * Real.sqrt (n : ℝ)) :=
      Real.one_le_exp (by positivity)
    calc (M n : ℝ) + 2
        ≤ 26 * Real.exp (2 * Real.sqrt (n : ℝ)) := by linarith [hprod_le, hexp_sq]
      _ ≤ Real.exp 26 * Real.exp (2 * Real.sqrt (n : ℝ)) :=
          mul_le_mul_of_nonneg_right h26 (Real.exp_pos _).le
      _ = Real.exp (2 * Real.sqrt (n : ℝ) + 26) := by rw [← Real.exp_add]; ring_nf
  have hlog_le : Real.log ((M_star n : ℝ) + 2) ≤ 4 * Real.sqrt (n : ℝ) := by
    have hle_cast : (M_star n : ℝ) + 2 ≤ (M n : ℝ) + 2 := by
      exact_mod_cast Nat.add_le_add_right hle_n 2
    have hlog1 := Real.log_le_log (by positivity) (hle_cast.trans hMn_le)
    rw [Real.log_exp] at hlog1
    linarith
  have hlog_pos : 0 < Real.log ((M_star n : ℝ) + 2) :=
    Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) (M_star n)])
  have hge_quarter : (1 / 4 : ℝ) ≤ Real.sqrt (n : ℝ) * logDecaySeq (M_star n) := by
    dsimp only [logDecaySeq]
    calc (1 / 4 : ℝ) = Real.sqrt (n : ℝ) * (1 / (4 * Real.sqrt (n : ℝ))) := by
          field_simp [(show Real.sqrt (n : ℝ) ≠ 0 by linarith)]
      _ ≤ Real.sqrt (n : ℝ) * (1 / Real.log ((M_star n : ℝ) + 2)) :=
          mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hlog_pos hlog_le)
            (Real.sqrt_nonneg _)
  linarith

end LogDecayCounterexample

/-! ### Section 3: Scaling decay sequences, sharp Theorem 3 `(50)`–`(51)`, and Remark 7 -/

section AlmostOptimalAlgorithms

/-- Moderate/polynomial upper-scaling condition on a decay sequence `δ`: for every `η > 0`, some
integer multiplier `C ≥ 1` eventually contracts `δ (C * k) ≤ η * δ k`. Holds for all power-law and
polynomial-logarithmic decays `(k + 1)^(-q)` (`q > 0`, including Section 5.2), while excluding
purely logarithmic decay `1 / log(k + 2)`. -/
def IsScalingDecaySeq (δ : ℕ → ℝ) : Prop :=
  IsDecaySeq δ ∧ ∀ η : ℝ, 0 < η → ∃ C : ℕ, 1 ≤ C ∧ ∀ᶠ k : ℕ in atTop, δ (C * k) ≤ η * δ k

/-- Characterization of `IsScalingDecaySeq`. -/
@[grind =]
theorem isScalingDecaySeq_iff {δ : ℕ → ℝ} :
    IsScalingDecaySeq δ ↔
      IsDecaySeq δ ∧ ∀ η : ℝ, 0 < η → ∃ C : ℕ, 1 ≤ C ∧ ∀ᶠ k : ℕ in atTop, δ (C * k) ≤ η * δ k :=
  Iff.rfl

/-- Every positive-exponent power decay `δ k = ((k : ℝ) + 1)^(-q)` (`q > 0`) satisfies
`IsScalingDecaySeq`. -/
theorem isScalingDecaySeq_rpow {q : ℝ} (hq : 0 < q) :
    IsScalingDecaySeq (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-q)) := by
  have hdec : IsDecaySeq (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-q)) := by
    rw [isDecaySeq_iff]
    refine ⟨fun k ↦ Real.rpow_pos_of_pos (by positivity) _, fun i j hij ↦ ?_, ?_⟩
    · dsimp only
      have hi_pos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
      have hij' : (i : ℝ) + 1 < (j : ℝ) + 1 := by exact_mod_cast Nat.add_lt_add_right hij 1
      rw [Real.rpow_neg hi_pos.le, Real.rpow_neg (by positivity)]
      exact inv_strictAnti₀ (Real.rpow_pos_of_pos hi_pos q) (Real.rpow_lt_rpow hi_pos.le hij' hq)
    · exact (tendsto_rpow_neg_atTop hq).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  refine ⟨hdec, fun η hη ↦ ?_⟩
  have hlim : Tendsto (fun C : ℕ ↦ (((C : ℝ) + 2) / 2) ^ (-q)) atTop (𝓝 0) := by
    have htop : Tendsto (fun C : ℕ ↦ ((C : ℝ) + 2) / 2) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_div_const zero_lt_two
    exact (tendsto_rpow_neg_atTop hq).comp htop
  obtain ⟨C₀, hC₀⟩ := eventually_atTop.mp (hlim.eventually (Iio_mem_nhds hη))
  let C : ℕ := C₀ + 2
  refine ⟨C, by omega, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hC_half_pos : (0 : ℝ) < (C : ℝ) / 2 := by dsimp [C]; positivity
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hC_eta : ((C : ℝ) / 2) ^ (-q) ≤ η := by
    have hlt := hC₀ C₀ le_rfl
    dsimp only [C]
    push_cast
    exact hlt.le
  have hlin : ((C : ℝ) / 2) * ((k : ℝ) + 1) ≤ ((C * k : ℕ) : ℝ) + 1 := by
    have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hC_r : (2 : ℝ) ≤ (C : ℝ) := by dsimp [C]; push_cast; linarith
    push_cast
    nlinarith
  have hrpow_anti : (((C * k : ℕ) : ℝ) + 1) ^ (-q) ≤
      (((C : ℝ) / 2) * ((k : ℝ) + 1)) ^ (-q) := by
    rw [Real.rpow_neg (by positivity), Real.rpow_neg (mul_pos hC_half_pos hk1_pos).le]
    exact inv_anti₀ (Real.rpow_pos_of_pos (mul_pos hC_half_pos hk1_pos) q)
      (Real.rpow_le_rpow (mul_pos hC_half_pos hk1_pos).le hlin hq.le)
  calc (((C * k : ℕ) : ℝ) + 1) ^ (-q)
      ≤ (((C : ℝ) / 2) * ((k : ℝ) + 1)) ^ (-q) := hrpow_anti
    _ = ((C : ℝ) / 2) ^ (-q) * ((k : ℝ) + 1) ^ (-q) :=
        Real.mul_rpow hC_half_pos.le hk1_pos.le
    _ ≤ η * ((k : ℝ) + 1) ^ (-q) :=
        mul_le_mul_of_nonneg_right hC_eta (Real.rpow_nonneg hk1_pos.le _)

/-- Core truncation-refinement theorem (`main.tex:700-701`): under `IsScalingDecaySeq δ`, for
**every** sequence `M : ℕ → ℕ` with `decayInv δ (n^(-1/2)) = o(M_n)`, there exists
`M^* ∈ admissibleTruncations δ` satisfying `M^*_n = o(M_n)` and `M^*_n ≥ 1` for all `n`. -/
theorem exists_admissibleTruncation_littleO {δ : ℕ → ℝ} (hδ : IsScalingDecaySeq δ)
    {M : ℕ → ℕ}
    (ho : LittleO (fun n ↦ (decayInv δ ((n : ℝ) ^ (-(1 / 2 : ℝ))) : ℝ)) (fun n ↦ (M n : ℝ))) :
    ∃ M_star : ℕ → ℕ, M_star ∈ admissibleTruncations δ ∧
      (∀ n : ℕ, 1 ≤ M_star n) ∧
      LittleO (fun n ↦ (M_star n : ℝ)) (fun n ↦ (M n : ℝ)) := by
  rw [littleO_iff] at ho
  let d (n : ℕ) : ℕ := decayInv δ ((n : ℝ) ^ (-(1 / 2 : ℝ))) + 1
  have hd_mono : Monotone d := fun i j hij ↦
    Nat.add_le_add_right (monotone_decayInv_sqrt hδ.1 hij) 1
  have hd_pos (n : ℕ) : 1 ≤ d n := Nat.succ_pos _
  have hd_top : Tendsto d atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_succ _) (tendsto_decayInv_sqrt_atTop hδ.1)
  -- Ratio (M n) / (d n) → +∞:
  have hMd_top : Tendsto (fun n : ℕ ↦ (M n : ℝ) / (d n : ℝ)) atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro B
    let B' : ℝ := max 1 B
    have hB'_pos : 0 < B' := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hev_small := ho.2.eventually (Iio_mem_nhds (inv_pos.mpr (mul_pos two_pos hB'_pos)))
    filter_upwards [ho.1, hev_small, (tendsto_decayInv_sqrt_atTop hδ.1).eventually_ge_atTop 1]
      with n hM_pos hq hd1
    set m0 := decayInv δ ((n : ℝ) ^ (-(1 / 2 : ℝ)))
    have hm0_pos : (0 : ℝ) < (m0 : ℝ) := Nat.cast_pos.mpr hd1
    have hd_le_2m0 : (d n : ℝ) ≤ 2 * (m0 : ℝ) := by
      change ((m0 + 1 : ℕ) : ℝ) ≤ 2 * (m0 : ℝ)
      have hm0_ge1 : (1 : ℝ) ≤ (m0 : ℝ) := by exact_mod_cast hd1
      push_cast; linarith
    have hm0_lt : (m0 : ℝ) < (2 * B')⁻¹ * (M n : ℝ) := (div_lt_iff₀ hM_pos).mp hq
    have h1 : B' * (d n : ℝ) ≤ (M n : ℝ) := by
      have hm := mul_lt_mul_of_pos_left hm0_lt (mul_pos two_pos hB'_pos)
      rw [← mul_assoc, mul_inv_cancel₀ (mul_pos two_pos hB'_pos).ne', one_mul] at hm
      nlinarith
    have hd_r_pos : (0 : ℝ) < (d n : ℝ) := Nat.cast_pos.mpr (hd_pos n)
    exact (le_max_right 1 B).trans ((le_div_iff₀ hd_r_pos).mpr h1)
  -- Choose scaling multipliers C_raw r ≥ 1 and thresholds K_raw r:
  have hscale_ex : ∀ r : ℕ, ∃ C K : ℕ, 1 ≤ C ∧ ∀ k ≥ K,
      δ (C * k) ≤ (1 / ((r : ℝ) + 1)) * δ k := by
    intro r
    obtain ⟨C, hC1, hev⟩ := hδ.2 (1 / ((r : ℝ) + 1)) (by positivity)
    obtain ⟨K, hK⟩ := eventually_atTop.mp hev
    exact ⟨C, K, hC1, hK⟩
  choose C_raw K_raw hC_raw_ge1 hCK_raw using hscale_ex
  -- Monotonize multipliers C_seq r := max_{i ≤ r} C_raw i so M_star is monotone:
  let C_seq : ℕ → ℕ := Nat.rec (C_raw 0) fun r prev ↦ max prev (C_raw (r + 1))
  have hC_mono : Monotone C_seq := monotone_nat_of_le_succ fun _ ↦ le_max_left _ _
  have hC_ge_raw (r : ℕ) : C_raw r ≤ C_seq r := by
    cases r with
    | zero => exact le_rfl
    | succ r => exact le_max_right _ _
  have hC_ge1 (r : ℕ) : 1 ≤ C_seq r := (hC_raw_ge1 r).trans (hC_ge_raw r)
  have hCK (r : ℕ) : ∀ k ≥ K_raw r, δ (C_seq r * k) ≤ (1 / ((r : ℝ) + 1)) * δ k := by
    intro k hk
    calc δ (C_seq r * k) ≤ δ (C_raw r * k) :=
          hδ.1.strictAnti.antitone (Nat.mul_le_mul_right k (hC_ge_raw r))
      _ ≤ (1 / ((r : ℝ) + 1)) * δ k := hCK_raw r k hk
  -- Construct strictly increasing stage thresholds N_seq r:
  have hN_ex : ∀ r : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      K_raw r ≤ d n ∧ (((r + 1) * C_seq r : ℕ) : ℝ) ≤ (M n : ℝ) / (d n : ℝ) := by
    intro r
    exact eventually_atTop.mp
      ((hd_top.eventually_ge_atTop (K_raw r)).and
        (hMd_top.eventually_ge_atTop (((r + 1) * C_seq r : ℕ) : ℝ)))
  choose N_raw hN_raw using hN_ex
  let N_seq : ℕ → ℕ := Nat.rec 0 fun r prev ↦ max (prev + 1) (N_raw (r + 1))
  have hN_strict : StrictMono N_seq :=
    strictMono_nat_of_lt_succ fun _ ↦ Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hN_ge_raw (r : ℕ) (hr : 1 ≤ r) : N_raw r ≤ N_seq r := by
    cases r with
    | zero => omega
    | succ m => exact le_max_right _ _
  -- Stage index r_of n := sup_{r ≤ n} (cond (Nat.ble (N_seq r) n) r 0):
  let stepFn (m r : ℕ) : ℕ := cond (Nat.ble (N_seq r) m) r 0
  let r_of (n : ℕ) : ℕ := (Finset.range (n + 1)).sup (stepFn n)
  have hr_mono : Monotone r_of := by
    intro i j hij
    refine Finset.sup_le fun r hr ↦ ?_
    refine le_trans ?_
      (Finset.le_sup (f := stepFn j)
        (Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hr)
          (Nat.add_le_add_right hij 1))))
    dsimp only [stepFn]
    rcases le_or_gt (N_seq r) i with hri | hri
    · rw [Nat.ble_eq_true_of_le hri, Nat.ble_eq_true_of_le (hri.trans hij)]
    · rw [Bool.eq_false_iff.mpr (mt Nat.le_of_ble_eq_true hri.not_ge)]
      exact Nat.zero_le _
  have hr_spec (n : ℕ) : N_seq (r_of n) ≤ n := by
    obtain ⟨r, _, hr_eq⟩ := Finset.exists_mem_eq_sup (Finset.range (n + 1))
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩ (stepFn n)
    change N_seq ((Finset.range (n + 1)).sup (stepFn n)) ≤ n
    rw [hr_eq]
    dsimp only [stepFn]
    rcases le_or_gt (N_seq r) n with hrn | hrn
    · rwa [Nat.ble_eq_true_of_le hrn]
    · rw [Bool.eq_false_iff.mpr (mt Nat.le_of_ble_eq_true hrn.not_ge)]
      exact Nat.zero_le n
  have hr_top : Tendsto r_of atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro R
    refine ⟨max R (N_seq R), fun n hn ↦ ?_⟩
    have hR_n : R ≤ n := (le_max_left _ _).trans hn
    have hNR_n : N_seq R ≤ n := (le_max_right _ _).trans hn
    have hle := Finset.le_sup (f := stepFn n)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hR_n))
    dsimp only [stepFn] at hle
    rwa [Nat.ble_eq_true_of_le hNR_n] at hle
  let M_star (n : ℕ) : ℕ := C_seq (r_of n) * d n
  have hMs_mono : Monotone M_star := fun i j hij ↦
    Nat.mul_le_mul (hC_mono (hr_mono hij)) (hd_mono hij)
  have hMs_pos (n : ℕ) : 1 ≤ M_star n := Nat.mul_pos (hC_ge1 _) (hd_pos n)
  have hMs_top : Tendsto M_star atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_mul_of_pos_left (d n) (hC_ge1 _)) hd_top
  have hinv_r_lim : Tendsto (fun n : ℕ ↦ 1 / ((r_of n : ℝ) + 1)) atTop (𝓝 0) := by
    simp only [one_div]
    exact (tendsto_inv_atTop_zero.comp
      ((tendsto_natCast_atTop_atTop.comp hr_top).atTop_add tendsto_const_nhds)).congr fun _ ↦ rfl
  have hMs_prod_lim : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ) * δ (M_star n)) atTop (𝓝 0) := by
    refine squeeze_zero'
      (Eventually.of_forall fun n ↦ mul_nonneg (Real.sqrt_nonneg _) (hδ.1.pos _).le) ?_ hinv_r_lim
    filter_upwards [hr_top.eventually_ge_atTop 1, eventually_ge_atTop 1] with n hr1 hn1
    have hn_raw : N_raw (r_of n) ≤ n := (hN_ge_raw (r_of n) hr1).trans (hr_spec n)
    have hKd : K_raw (r_of n) ≤ d n := (hN_raw (r_of n) n hn_raw).1
    have hδ_Ms : δ (M_star n) ≤ (1 / ((r_of n : ℝ) + 1)) * δ (d n) := hCK (r_of n) (d n) hKd
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hδ_dn : δ (d n) ≤ (Real.sqrt (n : ℝ))⁻¹ := by
      have hlt : decayInv δ ((n : ℝ) ^ (-(1 / 2 : ℝ))) < d n := Nat.lt_succ_self _
      have hle := le_of_decayInv_lt hδ.1 (Real.rpow_pos_of_pos hn_pos (-(1 / 2 : ℝ))) hlt
      rwa [Real.rpow_neg hn_pos.le, ← Real.sqrt_eq_rpow] at hle
    calc Real.sqrt (n : ℝ) * δ (M_star n)
        ≤ Real.sqrt (n : ℝ) * ((1 / ((r_of n : ℝ) + 1)) * (Real.sqrt (n : ℝ))⁻¹) :=
          mul_le_mul_of_nonneg_left
            (hδ_Ms.trans (mul_le_mul_of_nonneg_left hδ_dn (by positivity))) hsq_pos.le
      _ = 1 / ((r_of n : ℝ) + 1) := by field_simp [hsq_pos.ne']
  have hMs_o : LittleO (fun n ↦ (M_star n : ℝ)) (fun n ↦ (M n : ℝ)) := by
    rw [littleO_iff]
    refine ⟨ho.1, squeeze_zero' ?_ ?_ hinv_r_lim⟩
    · filter_upwards [ho.1] with n hMp
      exact div_nonneg (Nat.cast_nonneg _) hMp.le
    · filter_upwards [ho.1, hr_top.eventually_ge_atTop 1] with n hMp hr1
      have hn_raw : N_raw (r_of n) ≤ n := (hN_ge_raw (r_of n) hr1).trans (hr_spec n)
      have hMd := (hN_raw (r_of n) n hn_raw).2
      have hd_r_pos : (0 : ℝ) < (d n : ℝ) := Nat.cast_pos.mpr (hd_pos n)
      have hmul_le : ((r_of n : ℝ) + 1) * (M_star n : ℝ) ≤ (M n : ℝ) := by
        have hm := (le_div_iff₀ hd_r_pos).mp hMd
        dsimp only [M_star]
        push_cast at hm ⊢
        linarith
      refine (div_le_iff₀ hMp).mpr ?_
      calc (M_star n : ℝ)
          = (1 / ((r_of n : ℝ) + 1)) * (((r_of n : ℝ) + 1) * (M_star n : ℝ)) := by
            field_simp [(show (r_of n : ℝ) + 1 ≠ 0 by positivity)]
        _ ≤ (1 / ((r_of n : ℝ) + 1)) * (M n : ℝ) :=
            mul_le_mul_of_nonneg_left hmul_le (by positivity)
  exact ⟨M_star, mem_admissibleTruncations_iff.mpr ⟨hMs_mono, hMs_top, hMs_prod_lim⟩,
    hMs_pos, hMs_o⟩

/-- **Theorem 3 (`main.tex:700-713`, repaired second clause under `IsScalingDecaySeq`)**:
under `IsScalingDecaySeq δ` and non-degenerate `σ ≢ 0` on `[0, T]`, for every sequence `M : ℕ → ℕ`
with `decayInv δ (n^(-1/2)) = o(M_n)`, there exists `M^* ∈ admissibleTruncations δ` with
`M^*_n = o(M_n)` such that:
(a) `adaptiveEulerMethod ... M^*` lies in $\chi_{noneq}$ and attains `(50)` (`AsympEq`, hence
    `AsympLe`);
(b) `equidistantEulerMethod ... M^*` lies in $\chi_{eq}$ and attains `(51)` (`AsympEq`, hence
    `AsympLe`). -/
theorem th_AC_final_almost_optimal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T C₁ C₂ : ℝ} {δ : ℕ → ℝ}
    {a : ℝ → ℝ → ℝ} {σ : ℝ → SeqL2} (ha : DriftHypotheses T C₁ a)
    (hσ : DiffusionHypotheses T C₂ δ σ) (hscale : IsScalingDecaySeq δ) (x₀ : ℝ)
    (hσ_ne : ∃ t ∈ Icc 0 T, σ t ≠ 0)
    {ε : ℕ → ℝ} (hε : IsStepControlSeq ε)
    {M : ℕ → ℕ}
    (ho : LittleO (fun n ↦ (decayInv δ ((n : ℝ) ^ (-(1 / 2 : ℝ))) : ℝ)) (fun n ↦ (M n : ℝ))) :
    ∃ (M_star : ℕ → ℕ) (hM_star : M_star ∈ admissibleTruncations δ),
      LittleO (fun n ↦ (M_star n : ℝ)) (fun n ↦ (M n : ℝ)) ∧
      (let alg_noneq := adaptiveEulerMethod hW ha hσ x₀ hε M_star hM_star
       AsympEq (fun n ↦ Real.sqrt (methodCost T σ alg_noneq n) *
           l2ProcessNorm P T (fun t ω ↦ sol ℱ W P T a σ x₀ t ω - alg_noneq.eval n t ω))
         (fun n ↦ Real.sqrt (M_star n : ℝ) * constNoneq T σ) ∧
       AsympLe (fun n ↦ Real.sqrt (methodCost T σ alg_noneq n) *
           l2ProcessNorm P T (fun t ω ↦ sol ℱ W P T a σ x₀ t ω - alg_noneq.eval n t ω))
         (fun n ↦ Real.sqrt (M_star n : ℝ) * constNoneq T σ)) ∧
      (let alg_eq := equidistantEulerMethod hW ha hσ x₀ M_star hM_star
       alg_eq.IsEquidistant hσ.pos_T ∧
       AsympEq (fun n ↦ Real.sqrt (methodCost T σ alg_eq n) *
           l2ProcessNorm P T (fun t ω ↦ sol ℱ W P T a σ x₀ t ω - alg_eq.eval n t ω))
         (fun n ↦ Real.sqrt (M_star n : ℝ) * constEq T σ) ∧
       AsympLe (fun n ↦ Real.sqrt (methodCost T σ alg_eq n) *
           l2ProcessNorm P T (fun t ω ↦ sol ℱ W P T a σ x₀ t ω - alg_eq.eval n t ω))
         (fun n ↦ Real.sqrt (M_star n : ℝ) * constEq T σ)) := by
  obtain ⟨M_star, hM_star, _, hMs_o⟩ := exists_admissibleTruncation_littleO hscale ho
  have hnoneq := adaptiveEulerMethod_asympEq hW ha hσ x₀ hσ_ne hε M_star hM_star
  have heq := equidistantEulerMethod_asympEq hW ha hσ x₀ hσ_ne M_star hM_star
  exact ⟨M_star, hM_star, hMs_o, ⟨hnoneq, hnoneq.asympLe⟩,
    ⟨isEquidistant_equidistantEulerMethod hW ha hσ x₀ M_star hM_star, heq, heq.asympLe⟩⟩

/-- Exact necessary-and-sufficient characterization of when a sequence `M : ℕ → ℕ` admits an
admissible truncation sequence `M_star ∈ admissibleTruncations δ` with `M_star = o(M)`, valid for
**every** decay sequence `δ` (`IsDecaySeq δ`, including slow logarithmic decays) and every
sequence `M`:
`(∃ M_star ∈ admissibleTruncations δ, LittleO M_star M) ↔
  ∀ c > 0, Tendsto (fun n ↦ Real.sqrt (n : ℝ) * δ ⌊c * (M n : ℝ)⌋₊) atTop (𝓝 0)`. -/
theorem exists_admissibleTruncation_littleO_iff {δ : ℕ → ℝ} (hδ : IsDecaySeq δ)
    {M : ℕ → ℕ} :
    (∃ M_star ∈ admissibleTruncations δ,
      LittleO (fun n ↦ (M_star n : ℝ)) (fun n ↦ (M n : ℝ))) ↔
      ∀ c : ℝ, 0 < c →
        Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ) * δ ⌊c * (M n : ℝ)⌋₊) atTop (𝓝 0) := by
  constructor
  · rintro ⟨M_star, hMs_adm, hMs_o⟩ c hc
    rw [littleO_iff] at hMs_o
    have hMs_le : ∀ᶠ n : ℕ in atTop, M_star n ≤ ⌊c * (M n : ℝ)⌋₊ := by
      filter_upwards [hMs_o.1, hMs_o.2.eventually (Iio_mem_nhds hc)] with n hMp hq
      exact Nat.le_floor ((div_lt_iff₀ hMp).mp hq).le
    refine squeeze_zero'
      (Eventually.of_forall fun n ↦ mul_nonneg (Real.sqrt_nonneg _) (hδ.pos _).le) ?_
      (mem_admissibleTruncations_iff.mp hMs_adm).2.2
    filter_upwards [hMs_le] with n hn
    exact mul_le_mul_of_nonneg_left (hδ.strictAnti.antitone hn) (Real.sqrt_nonneg _)
  · intro hcond
    let M_inf (n : ℕ) : ℕ := sInf (Set.range fun j : ℕ ↦ M (n + j))
    have hM_inf_mem (n : ℕ) : ∃ j ≥ n, M_inf n = M j := by
      obtain ⟨k, hk⟩ := Nat.sInf_mem (Set.range_nonempty fun j : ℕ ↦ M (n + j))
      exact ⟨n + k, Nat.le_add_right n k, hk.symm⟩
    have hM_inf_le (n : ℕ) : M_inf n ≤ M n :=
      Nat.sInf_le ⟨0, by simp⟩
    have hM_inf_mono : Monotone M_inf := by
      intro a b hab
      obtain ⟨k, hk⟩ := Nat.sInf_mem (Set.range_nonempty fun j : ℕ ↦ M (b + j))
      refine Nat.sInf_le ⟨(b - a) + k, ?_⟩
      have hMb : M_inf b = M (b + k) := hk.symm
      dsimp only; rw [hMb, ← Nat.add_assoc, Nat.add_sub_cancel' hab]
    have hcond_inf (c : ℝ) (hc : 0 < c) :
        Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ) * δ ⌊c * (M_inf n : ℝ)⌋₊) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hcond c hc) ε hε
      refine ⟨N, fun n hn ↦ ?_⟩
      obtain ⟨j, hj, hMj⟩ := hM_inf_mem n
      have hjN : N ≤ j := hn.trans hj
      have hdist := hN j hjN
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hδ.pos _).le)]
        at hdist
      have hle : Real.sqrt (n : ℝ) * δ ⌊c * (M_inf n : ℝ)⌋₊ ≤
          Real.sqrt (j : ℝ) * δ ⌊c * (M j : ℝ)⌋₊ := by
        rw [hMj]
        exact mul_le_mul_of_nonneg_right
          (Real.sqrt_le_sqrt (Nat.cast_le.mpr hj)) (hδ.pos _).le
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hδ.pos _).le)]
      exact hle.trans_lt hdist
    have hM_inf_top : Tendsto M_inf atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro K
      have h1 := hcond_inf 1 zero_lt_one
      simp only [one_mul, Nat.floor_natCast] at h1
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        ((h1.eventually (Iio_mem_nhds (hδ.pos K))).and (eventually_ge_atTop 1))
      refine ⟨N, fun n hn ↦ ?_⟩
      obtain ⟨hlt, hn1⟩ := hN n hn
      have hsq1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
        simpa using Real.sqrt_le_sqrt (by exact_mod_cast hn1 : (1 : ℝ) ≤ (n : ℝ))
      have hδ_lt : δ (M_inf n) < δ K :=
        (le_mul_of_one_le_left (hδ.pos _).le hsq1).trans_lt hlt
      exact le_of_not_gt fun hlt ↦ hδ_lt.not_ge (hδ.strictAnti.antitone hlt.le)
    have hN_ex : ∀ r : ℕ, ∃ N : ℕ, ∀ n ≥ N,
        Real.sqrt (n : ℝ) * δ ⌊(1 / ((r : ℝ) + 1)) * (M_inf n : ℝ)⌋₊ ≤ 1 / ((r : ℝ) + 1) ∧
          1 ≤ M_inf n := by
      intro r
      exact eventually_atTop.mp
        (((hcond_inf (1 / ((r : ℝ) + 1)) (by positivity)).eventually
          (Iic_mem_nhds (by positivity : (0 : ℝ) < 1 / ((r : ℝ) + 1)))).and
          (hM_inf_top.eventually_ge_atTop 1))
    choose N_raw hN_raw using hN_ex
    let N_seq : ℕ → ℕ := Nat.rec 0 fun r prev ↦ max (prev + 1) (N_raw (r + 1))
    have hN_ge_raw (r : ℕ) (hr : 1 ≤ r) : N_raw r ≤ N_seq r := by
      cases r with
      | zero => omega
      | succ m => exact le_max_right _ _
    let stepFn (m r : ℕ) : ℕ := cond (Nat.ble (N_seq r) m) r 0
    let r_of (n : ℕ) : ℕ := (Finset.range (n + 1)).sup (stepFn n)
    have hr_spec (n : ℕ) : N_seq (r_of n) ≤ n := by
      obtain ⟨r, _, hr_eq⟩ := Finset.exists_mem_eq_sup (Finset.range (n + 1))
        ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩ (stepFn n)
      change N_seq ((Finset.range (n + 1)).sup (stepFn n)) ≤ n
      rw [hr_eq]
      dsimp only [stepFn]
      rcases le_or_gt (N_seq r) n with hrn | hrn
      · rwa [Nat.ble_eq_true_of_le hrn]
      · rw [Bool.eq_false_iff.mpr (mt Nat.le_of_ble_eq_true hrn.not_ge)]
        exact Nat.zero_le n
    have hr_top : Tendsto r_of atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro R
      refine ⟨max R (N_seq R), fun n hn ↦ ?_⟩
      have hR_n : R ≤ n := (le_max_left _ _).trans hn
      have hNR_n : N_seq R ≤ n := (le_max_right _ _).trans hn
      have hle := Finset.le_sup (f := stepFn n)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hR_n))
      dsimp only [stepFn] at hle
      rwa [Nat.ble_eq_true_of_le hNR_n] at hle
    let term (j : ℕ) : ℕ := max 1 ⌊(1 / ((r_of j : ℝ) + 1)) * (M_inf j : ℝ)⌋₊
    let M_star (n : ℕ) : ℕ := (Finset.range (n + 1)).sup term
    have hMs_mono : Monotone M_star := fun i j hij ↦
      Finset.sup_mono (Finset.range_mono (Nat.add_le_add_right hij 1))
    have hinv_r_lim : Tendsto (fun n : ℕ ↦ 1 / ((r_of n : ℝ) + 1)) atTop (𝓝 0) := by
      simp only [one_div]
      exact (tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop.comp hr_top).atTop_add tendsto_const_nhds)).congr
          fun _ ↦ rfl
    have hMs_prod_lim : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ) * δ (M_star n)) atTop (𝓝 0) := by
      refine squeeze_zero'
        (Eventually.of_forall fun n ↦ mul_nonneg (Real.sqrt_nonneg _) (hδ.pos _).le)
        ?_ hinv_r_lim
      filter_upwards [hr_top.eventually_ge_atTop 1] with n hr1
      have hn_raw : N_raw (r_of n) ≤ n := (hN_ge_raw (r_of n) hr1).trans (hr_spec n)
      have hbd := (hN_raw (r_of n) n hn_raw).1
      have hle_Ms : ⌊(1 / ((r_of n : ℝ) + 1)) * (M_inf n : ℝ)⌋₊ ≤ M_star n :=
        (le_max_right _ _).trans (Finset.le_sup (f := term)
          (Finset.mem_range.mpr (Nat.lt_succ_self n)))
      exact (mul_le_mul_of_nonneg_left (hδ.strictAnti.antitone hle_Ms)
        (Real.sqrt_nonneg _)).trans hbd
    have hMs_top : Tendsto M_star atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro K
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        ((hMs_prod_lim.eventually (Iio_mem_nhds (hδ.pos K))).and (eventually_ge_atTop 1))
      refine ⟨N, fun n hn ↦ ?_⟩
      obtain ⟨hlt, hn1⟩ := hN n hn
      have hsq1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
        simpa using Real.sqrt_le_sqrt (by exact_mod_cast hn1 : (1 : ℝ) ≤ (n : ℝ))
      have hδ_lt : δ (M_star n) < δ K :=
        (le_mul_of_one_le_left (hδ.pos _).le hsq1).trans_lt hlt
      exact le_of_not_gt fun hlt ↦ hδ_lt.not_ge (hδ.strictAnti.antitone hlt.le)
    have hMs_o : LittleO (fun n ↦ (M_star n : ℝ)) (fun n ↦ (M n : ℝ)) := by
      rw [littleO_iff]
      have hM_pos : ∀ᶠ n : ℕ in atTop, (0 : ℝ) < (M n : ℝ) := by
        filter_upwards [hM_inf_top.eventually_ge_atTop 1] with n hn
        exact Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (hn.trans (hM_inf_le n)))
      refine ⟨hM_pos, Metric.tendsto_atTop.mpr fun η hη ↦ ?_⟩
      obtain ⟨R, hR⟩ := exists_nat_gt (3 / η)
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hr_top.eventually_ge_atTop R)
      let C₁ : ℝ := (M_star N₁ : ℝ) + 1
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        ((hM_inf_top.eventually_ge_atTop ⌈3 * C₁ / η⌉₊).and (eventually_ge_atTop (N₁ + 1)))
      refine ⟨N, fun n hn ↦ ?_⟩
      obtain ⟨hMn_ceil, hNn⟩ := hN n hn
      have hMn_pos : (0 : ℝ) < (M n : ℝ) :=
        Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (by
          have h1 : 1 ≤ ⌈3 * C₁ / η⌉₊ := Nat.ceil_pos.mpr (by dsimp [C₁]; positivity)
          exact (h1.trans hMn_ceil).trans (hM_inf_le n)))
      have hC₁_le : C₁ ≤ (η / 3) * (M n : ℝ) := by
        have h1 : 3 * C₁ / η ≤ (M_inf n : ℝ) := (Nat.ceil_le.mp hMn_ceil)
        have h2 : 3 * C₁ / η ≤ (M n : ℝ) := h1.trans (Nat.cast_le.mpr (hM_inf_le n))
        have h3 := (div_le_iff₀ hη).mp h2
        linarith
      have hterm_le : ∀ j ≤ n, (term j : ℝ) ≤ (η / 3) * (M n : ℝ) := by
        intro j hj
        by_cases hjN : j ≤ N₁
        · have hle_N₁ : term j ≤ M_star N₁ :=
            Finset.le_sup (f := term) (Finset.mem_range.mpr (Nat.lt_succ_of_le hjN))
          have h1 : (term j : ℝ) ≤ C₁ := by
            dsimp only [C₁]
            linarith [show (term j : ℝ) ≤ (M_star N₁ : ℝ) by exact_mod_cast hle_N₁]
          exact h1.trans hC₁_le
        · push Not at hjN
          have hr_ge : R ≤ r_of j := hN₁ j hjN.le
          have hr_gt : 3 / η < (r_of j : ℝ) + 1 := by
            linarith [show (R : ℝ) ≤ (r_of j : ℝ) by exact_mod_cast hr_ge]
          have hinv_le : 1 / ((r_of j : ℝ) + 1) ≤ η / 3 := by
            rw [one_div]
            simpa [one_div] using inv_anti₀ (div_pos (by norm_num) hη) hr_gt.le
          have hMj_le : (M_inf j : ℝ) ≤ (M n : ℝ) :=
            Nat.cast_le.mpr ((hM_inf_mono hj).trans (hM_inf_le n))
          have hfloor_le :
              (⌊(1 / ((r_of j : ℝ) + 1)) * (M_inf j : ℝ)⌋₊ : ℝ) ≤ (η / 3) * (M n : ℝ) := by
            refine (Nat.floor_le (by positivity)).trans ?_
            exact mul_le_mul hinv_le hMj_le (Nat.cast_nonneg _) (by positivity)
          have h1_le : (1 : ℝ) ≤ (η / 3) * (M n : ℝ) := by
            have : (1 : ℝ) ≤ C₁ := by
              dsimp only [C₁]; linarith [Nat.cast_nonneg (α := ℝ) (M_star N₁)]
            exact this.trans hC₁_le
          dsimp only [term]
          push_cast [max_def]
          split_ifs <;> linarith
      obtain ⟨j₀, hj₀_mem, hj₀_eq⟩ := Finset.exists_mem_eq_sup (Finset.range (n + 1))
        ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩ term
      have hMs_le_rhs : (M_star n : ℝ) ≤ (η / 3) * (M n : ℝ) := by
        change (((Finset.range (n + 1)).sup term : ℕ) : ℝ) ≤ _
        rw [hj₀_eq]
        exact hterm_le j₀ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₀_mem))
      have hdiv_le : (M_star n : ℝ) / (M n : ℝ) ≤ η / 3 := (div_le_iff₀ hMn_pos).mpr hMs_le_rhs
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hMn_pos.le)]
      linarith
    exact ⟨M_star, mem_admissibleTruncations_iff.mpr ⟨hMs_mono, hMs_top, hMs_prod_lim⟩, hMs_o⟩

/-- **Theorem 3 (`main.tex:700-713` — exact unconstrained characterization)**: without any extra
scaling restriction on `δ`, whenever `M` satisfies the sharp
necessary-and-sufficient condition `∀ c > 0, Tendsto (fun n ↦ √n * δ ⌊c * M n⌋₊) atTop (𝓝 0)`,
there exists `M^* ∈ admissibleTruncations δ` with `M^*_n = o(M_n)` attaining `(50)` and `(51)`. -/
theorem th_AC_final_almost_optimal_of_tendsto {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T C₁ C₂ : ℝ} {δ : ℕ → ℝ}
    {a : ℝ → ℝ → ℝ} {σ : ℝ → SeqL2} (ha : DriftHypotheses T C₁ a)
    (hσ : DiffusionHypotheses T C₂ δ σ) (x₀ : ℝ) (hσ_ne : ∃ t ∈ Icc 0 T, σ t ≠ 0)
    {ε : ℕ → ℝ} (hε : IsStepControlSeq ε) {M : ℕ → ℕ}
    (hcond : ∀ c : ℝ, 0 < c →
      Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ) * δ ⌊c * (M n : ℝ)⌋₊) atTop (𝓝 0)) :
    ∃ (M_star : ℕ → ℕ) (hM_star : M_star ∈ admissibleTruncations δ),
      LittleO (fun n ↦ (M_star n : ℝ)) (fun n ↦ (M n : ℝ)) ∧
      (let alg_noneq := adaptiveEulerMethod hW ha hσ x₀ hε M_star hM_star
       AsympEq (fun n ↦ Real.sqrt (methodCost T σ alg_noneq n) *
           l2ProcessNorm P T (fun t ω ↦ sol ℱ W P T a σ x₀ t ω - alg_noneq.eval n t ω))
         (fun n ↦ Real.sqrt (M_star n : ℝ) * constNoneq T σ) ∧
       AsympLe (fun n ↦ Real.sqrt (methodCost T σ alg_noneq n) *
           l2ProcessNorm P T (fun t ω ↦ sol ℱ W P T a σ x₀ t ω - alg_noneq.eval n t ω))
         (fun n ↦ Real.sqrt (M_star n : ℝ) * constNoneq T σ)) ∧
      (let alg_eq := equidistantEulerMethod hW ha hσ x₀ M_star hM_star
       alg_eq.IsEquidistant hσ.pos_T ∧
       AsympEq (fun n ↦ Real.sqrt (methodCost T σ alg_eq n) *
           l2ProcessNorm P T (fun t ω ↦ sol ℱ W P T a σ x₀ t ω - alg_eq.eval n t ω))
         (fun n ↦ Real.sqrt (M_star n : ℝ) * constEq T σ) ∧
       AsympLe (fun n ↦ Real.sqrt (methodCost T σ alg_eq n) *
           l2ProcessNorm P T (fun t ω ↦ sol ℱ W P T a σ x₀ t ω - alg_eq.eval n t ω))
         (fun n ↦ Real.sqrt (M_star n : ℝ) * constEq T σ)) := by
  obtain ⟨M_star, hM_star, hMs_o⟩ :=
    (exists_admissibleTruncation_littleO_iff hσ.decay).mpr hcond
  have hnoneq := adaptiveEulerMethod_asympEq hW ha hσ x₀ hσ_ne hε M_star hM_star
  have heq := equidistantEulerMethod_asympEq hW ha hσ x₀ hσ_ne M_star hM_star
  exact ⟨M_star, hM_star, hMs_o, ⟨hnoneq, hnoneq.asympLe⟩,
    ⟨isEquidistant_equidistantEulerMethod hW ha hσ x₀ M_star hM_star, heq, heq.asympLe⟩⟩

/-- **Remark 7 (`main.tex:739-741`)**: for any `M_star` satisfying `M_star n ≥ 1` eventually and
`LittleO M_star M`, the asymptotic cost-error improvement factor `(M_n / M_star_n)^(1/2)` diverges
to `+∞` as `n → +∞`. -/
theorem remark_asymptotic_benefit {M M_star : ℕ → ℕ}
    (hMs_pos : ∀ᶠ n : ℕ in atTop, 1 ≤ M_star n)
    (ho : LittleO (fun n ↦ (M_star n : ℝ)) (fun n ↦ (M n : ℝ))) :
    Tendsto (fun n : ℕ ↦ Real.sqrt ((M n : ℝ) / (M_star n : ℝ))) atTop atTop := by
  rw [littleO_iff] at ho
  rw [Filter.tendsto_atTop]
  intro B
  let B' : ℝ := max 1 B
  have hB'_pos : 0 < B' := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hev := ho.2.eventually (Iio_mem_nhds (inv_pos.mpr (pow_pos hB'_pos 2)))
  filter_upwards [ho.1, hMs_pos, hev] with n hMp hMsp hlt
  have hMs_r : (0 : ℝ) < (M_star n : ℝ) := Nat.cast_pos.mpr hMsp
  have h1 : B' ^ 2 ≤ (M n : ℝ) / (M_star n : ℝ) := by
    have hm := (div_lt_iff₀ hMp).mp hlt
    have hm2 := mul_lt_mul_of_pos_left hm (pow_pos hB'_pos 2)
    rw [← mul_assoc, mul_inv_cancel₀ (pow_pos hB'_pos 2).ne', one_mul] at hm2
    exact (le_div_iff₀ hMs_r).mpr hm2.le
  calc B ≤ B' := le_max_right 1 B
    _ = Real.sqrt (B' ^ 2) := (Real.sqrt_sq hB'_pos.le).symm
    _ ≤ Real.sqrt ((M n : ℝ) / (M_star n : ℝ)) := Real.sqrt_le_sqrt h1

/-- Explicit logarithmic divisor construction Eq. `(52)` (`main.tex:721-725`) for
truncation sequences `M` dominating `log(n + 2) * decayInv δ (n^(-1/2))` (such as every polynomial
over-truncation `M_n = Θ(n^r)` in Section 5.2): under `IsScalingDecaySeq δ`, if `M` is monotone and
`n ↦ ⌈M n / log(n + 3)⌉₊` is monotone (or replaced by its running maximum), let us construct
`logDivTruncation M n := sup_{j ≤ n} ⌈(M j : ℝ) / Real.log ((j : ℝ) + 3)⌉₊`, proving both
`logDivTruncation M ∈ admissibleTruncations δ` and `LittleO (logDivTruncation M) M`. -/
noncomputable def logDivTruncation (M : ℕ → ℕ) (n : ℕ) : ℕ :=
  (Finset.range (n + 1)).sup (fun j ↦ ⌈(M j : ℝ) / Real.log ((j : ℝ) + 3)⌉₊)

/-- Definition unfolding lemma for `logDivTruncation`. -/
theorem logDivTruncation_eq (M : ℕ → ℕ) (n : ℕ) :
    logDivTruncation M n =
      (Finset.range (n + 1)).sup (fun j ↦ ⌈(M j : ℝ) / Real.log ((j : ℝ) + 3)⌉₊) := by
  rw [logDivTruncation]

/-- When `M` is monotone and `Real.log (n + 3) * (decayInv δ (n^(-1/2)) + 1) = o(M_n)` under
`IsScalingDecaySeq δ`, `logDivTruncation M` belongs to `admissibleTruncations δ` and satisfies
`LittleO (logDivTruncation M) M`. -/
theorem logDivTruncation_mem_admissibleTruncations {δ : ℕ → ℝ} (hδ : IsScalingDecaySeq δ)
    {M : ℕ → ℕ} (hM_mono : Monotone M)
    (ho_log : LittleO
      (fun n ↦ Real.log ((n : ℝ) + 3) * ((decayInv δ ((n : ℝ) ^ (-(1 / 2 : ℝ))) : ℝ) + 1))
      (fun n ↦ (M n : ℝ))) :
    logDivTruncation M ∈ admissibleTruncations δ ∧
      LittleO (fun n ↦ (logDivTruncation M n : ℝ)) (fun n ↦ (M n : ℝ)) := by
  rw [littleO_iff] at ho_log
  have hlog_ge1 (j : ℕ) : 1 ≤ Real.log ((j : ℝ) + 3) := by
    have he3 : Real.exp 1 ≤ (j : ℝ) + 3 := by
      have he_le3 : Real.exp 1 ≤ 3 := by
        have h1 : (5 / 6 : ℝ) ≤ Real.exp (-(1 / 6 : ℝ)) := by
          linarith [Real.add_one_le_exp (-(1 / 6 : ℝ))]
        have h6 : (5 / 6 : ℝ) ^ 6 ≤ Real.exp (-1) := by
          calc (5 / 6 : ℝ) ^ 6 ≤ (Real.exp (-(1 / 6 : ℝ))) ^ 6 :=
                pow_le_pow_left₀ (by norm_num) h1 6
            _ = Real.exp ((6 : ℕ) * (-(1 / 6 : ℝ))) := (Real.exp_nat_mul _ 6).symm
            _ = Real.exp (-1) := by congr 1; norm_num
        rw [Real.exp_neg] at h6
        have hgt : (1 / 3 : ℝ) < (Real.exp 1)⁻¹ := lt_of_lt_of_le (by norm_num) h6
        have hm := mul_lt_mul_of_pos_right
          (mul_lt_mul_of_pos_left hgt (by norm_num : (0 : ℝ) < 3)) (Real.exp_pos 1)
        field_simp [(Real.exp_pos 1).ne'] at hm
        linarith
      linarith [Nat.cast_nonneg (α := ℝ) j]
    simpa using Real.log_le_log (Real.exp_pos 1) he3
  have hmono : Monotone (logDivTruncation M) := fun i j hij ↦
    Finset.sup_mono (Finset.range_mono (Nat.add_le_add_right hij 1))
  have hge_term (n : ℕ) : ⌈(M n : ℝ) / Real.log ((n : ℝ) + 3)⌉₊ ≤ logDivTruncation M n :=
    Finset.le_sup (f := fun j ↦ ⌈(M j : ℝ) / Real.log ((j : ℝ) + 3)⌉₊)
      (Finset.mem_range.mpr (Nat.lt_succ_self n))
  -- Ratio (logDivTruncation M n) / (decayInv + 1) → +∞:
  have hdiv_top : Tendsto (fun n : ℕ ↦
      (logDivTruncation M n : ℝ) /
        ((decayInv δ ((n : ℝ) ^ (-(1 / 2 : ℝ))) : ℝ) + 1)) atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro B
    let B' : ℝ := max 1 B
    have hB'_pos : 0 < B' := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    filter_upwards [ho_log.1, ho_log.2.eventually (Iio_mem_nhds (inv_pos.mpr hB'_pos))]
      with n hMp hq
    set d1 : ℝ := (decayInv δ ((n : ℝ) ^ (-(1 / 2 : ℝ))) : ℝ) + 1
    have hd1_pos : 0 < d1 := by dsimp [d1]; positivity
    have hlog_pos : 0 < Real.log ((n : ℝ) + 3) := zero_lt_one.trans_le (hlog_ge1 n)
    have h1 : B' * (Real.log ((n : ℝ) + 3) * d1) ≤ (M n : ℝ) := by
      have hm := (div_lt_iff₀ hMp).mp hq
      have hm2 := mul_lt_mul_of_pos_left hm hB'_pos
      rw [← mul_assoc B' B'⁻¹, mul_inv_cancel₀ hB'_pos.ne', one_mul] at hm2
      exact hm2.le
    have h2 : B' * d1 ≤ (logDivTruncation M n : ℝ) := by
      calc B' * d1 ≤ (M n : ℝ) / Real.log ((n : ℝ) + 3) :=
            (le_div_iff₀ hlog_pos).mpr (by linarith)
        _ ≤ (⌈(M n : ℝ) / Real.log ((n : ℝ) + 3)⌉₊ : ℝ) := Nat.le_ceil _
        _ ≤ (logDivTruncation M n : ℝ) := Nat.cast_le.mpr (hge_term n)
    exact (le_max_right 1 B).trans ((le_div_iff₀ hd1_pos).mpr h2)
  have htop : Tendsto (logDivTruncation M) atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro K
    filter_upwards [hdiv_top.eventually_ge_atTop (K : ℝ)] with n hge
    have hd1_ge1 : (1 : ℝ) ≤ (decayInv δ ((n : ℝ) ^ (-(1 / 2 : ℝ))) : ℝ) + 1 := by
      linarith [Nat.cast_nonneg (α := ℝ) (decayInv δ ((n : ℝ) ^ (-(1 / 2 : ℝ))))]
    have h1 : (K : ℝ) ≤ (logDivTruncation M n : ℝ) := by
      have hm := (le_div_iff₀ (by positivity)).mp hge
      nlinarith [Nat.cast_nonneg (α := ℝ) K]
    exact_mod_cast h1
  have hprod_lim : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ) * δ (logDivTruncation M n))
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨C, _, hev_C⟩ := hδ.2 (η / 2) (half_pos hη)
    obtain ⟨K_C, hK_C⟩ := eventually_atTop.mp hev_C
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (((tendsto_decayInv_sqrt_atTop hδ.1).eventually_ge_atTop K_C).and
        ((hdiv_top.eventually_ge_atTop (C : ℝ)).and (eventually_ge_atTop 1)))
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨hdK, hdivC, hn1⟩ := hN n hn
    set d := decayInv δ ((n : ℝ) ^ (-(1 / 2 : ℝ)))
    have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    have hC_le : C * (d + 1) ≤ logDivTruncation M n := by
      have hm := (le_div_iff₀ hd1_pos).mp hdivC
      have hcast : ((C * (d + 1) : ℕ) : ℝ) ≤ (logDivTruncation M n : ℝ) := by
        push_cast; linarith
      exact_mod_cast hcast
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hδ_dn : δ (d + 1) ≤ (Real.sqrt (n : ℝ))⁻¹ := by
      have hle := le_of_decayInv_lt hδ.1
        (Real.rpow_pos_of_pos hn_pos (-(1 / 2 : ℝ))) (Nat.lt_succ_self d)
      rwa [Real.rpow_neg hn_pos.le, ← Real.sqrt_eq_rpow] at hle
    have hbd : Real.sqrt (n : ℝ) * δ (logDivTruncation M n) ≤ η / 2 := by
      calc Real.sqrt (n : ℝ) * δ (logDivTruncation M n)
          ≤ Real.sqrt (n : ℝ) * δ (C * (d + 1)) :=
            mul_le_mul_of_nonneg_left (hδ.1.strictAnti.antitone hC_le) hsq_pos.le
        _ ≤ Real.sqrt (n : ℝ) * ((η / 2) * (Real.sqrt (n : ℝ))⁻¹) :=
            mul_le_mul_of_nonneg_left
              ((hK_C (d + 1) (hdK.trans (Nat.le_succ d))).trans
                (mul_le_mul_of_nonneg_left hδ_dn (by positivity))) hsq_pos.le
        _ = η / 2 := by field_simp [hsq_pos.ne']
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg hsq_pos.le (hδ.1.pos _).le)]
    linarith
  have ho_res : LittleO (fun n ↦ (logDivTruncation M n : ℝ)) (fun n ↦ (M n : ℝ)) := by
    rw [littleO_iff]
    refine ⟨ho_log.1, ?_⟩
    rw [Metric.tendsto_atTop]
    intro η hη
    have hinv_M_lim : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (M n : ℝ)) atTop (𝓝 0) := by
      have hM_top : Tendsto (fun n : ℕ ↦ (M n : ℝ)) atTop atTop := by
        rw [Filter.tendsto_atTop]
        intro B
        let B1 : ℝ := max 1 B
        have hB1 : 0 < B1 := lt_of_lt_of_le zero_lt_one (le_max_left 1 B)
        filter_upwards [ho_log.1, ho_log.2.eventually (Iio_mem_nhds (inv_pos.mpr hB1))]
          with n hMp hq
        have hd_ge1 : (1 : ℝ) ≤ (decayInv δ ((n : ℝ) ^ (-(1 / 2 : ℝ))) : ℝ) + 1 := by
          linarith [Nat.cast_nonneg (α := ℝ) (decayInv δ ((n : ℝ) ^ (-(1 / 2 : ℝ))))]
        have hgt1 : 1 ≤ Real.log ((n : ℝ) + 3) *
            ((decayInv δ ((n : ℝ) ^ (-(1 / 2 : ℝ))) : ℝ) + 1) := by
          simpa using mul_le_mul (hlog_ge1 n) hd_ge1 zero_le_one (zero_le_one.trans (hlog_ge1 n))
        have hm := (div_lt_iff₀ hMp).mp hq
        have hm2 := mul_lt_mul_of_pos_left hm hB1
        rw [← mul_assoc B1 B1⁻¹, mul_inv_cancel₀ hB1.ne', one_mul] at hm2
        exact (le_max_right 1 B).trans (by nlinarith)
      simp only [one_div]
      exact (tendsto_inv_atTop_zero.comp hM_top).congr fun _ ↦ rfl
    obtain ⟨J, hJ⟩ := eventually_atTop.mp
      ((Real.tendsto_log_atTop.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).eventually_gt_atTop (3 / η))
    let C_J : ℝ := ((logDivTruncation M J : ℕ) : ℝ) + 1
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (ho_log.1.and
        (((hinv_M_lim.const_mul C_J).eventually
          (Iio_mem_nhds (by rw [mul_zero]; positivity : C_J * 0 < η / 2))).and
          (eventually_ge_atTop (J + 1))))
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨hMp, hCJ_small, _⟩ := hN n hn
    have hterm_le' : ∀ j ≤ n,
        (⌈(M j : ℝ) / Real.log ((j : ℝ) + 3)⌉₊ : ℝ) ≤ (5 / 6 : ℝ) * η * (M n : ℝ) := by
      intro j hj
      by_cases hjJ : j ≤ J
      · have hle_J : ⌈(M j : ℝ) / Real.log ((j : ℝ) + 3)⌉₊ ≤ logDivTruncation M J :=
          Finset.le_sup (f := fun j ↦ ⌈(M j : ℝ) / Real.log ((j : ℝ) + 3)⌉₊)
            (Finset.mem_range.mpr (Nat.lt_succ_of_le hjJ))
        have h1 : (⌈(M j : ℝ) / Real.log ((j : ℝ) + 3)⌉₊ : ℝ) ≤ C_J := by
          dsimp [C_J]; exact_mod_cast (Nat.le_succ_of_le hle_J)
        have h2 : C_J ≤ (η / 2) * (M n : ℝ) :=
          ((div_lt_iff₀ hMp).mp (by rwa [mul_one_div] at hCJ_small)).le
        nlinarith
      · push Not at hjJ
        have hlog_gt : 3 / η < Real.log ((j : ℝ) + 3) := hJ j hjJ.le
        have hlog_pos : 0 < Real.log ((j : ℝ) + 3) := zero_lt_one.trans_le (hlog_ge1 j)
        have hMj_le : (M j : ℝ) ≤ (M n : ℝ) := Nat.cast_le.mpr (hM_mono hj)
        have hinv_le : (Real.log ((j : ℝ) + 3))⁻¹ ≤ η / 3 := by
          simpa [one_div] using inv_anti₀ (div_pos (by norm_num) hη) hlog_gt.le
        have hdiv_le : (M j : ℝ) / Real.log ((j : ℝ) + 3) ≤ (η / 3) * (M n : ℝ) := by
          calc (M j : ℝ) / Real.log ((j : ℝ) + 3)
              = (Real.log ((j : ℝ) + 3))⁻¹ * (M j : ℝ) := by ring
            _ ≤ (η / 3) * (M n : ℝ) :=
                mul_le_mul hinv_le hMj_le (Nat.cast_nonneg _) (by positivity)
        have h1_le : (1 : ℝ) ≤ (η / 2) * (M n : ℝ) := by
          have : (1 : ℝ) ≤ C_J := by
            dsimp [C_J]; linarith [Nat.cast_nonneg (α := ℝ) (logDivTruncation M J)]
          linarith [((div_lt_iff₀ hMp).mp (by rwa [mul_one_div] at hCJ_small)).le]
        have hceil_lt := (Nat.ceil_lt_add_one (div_nonneg (Nat.cast_nonneg (M j)) hlog_pos.le)).le
        nlinarith
    have hmax_le : (logDivTruncation M n : ℝ) ≤ (5 / 6 : ℝ) * η * (M n : ℝ) := by
      obtain ⟨j, hj_r, hj_eq⟩ := Finset.exists_mem_eq_sup (Finset.range (n + 1))
        ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩
        (fun j ↦ ⌈(M j : ℝ) / Real.log ((j : ℝ) + 3)⌉₊)
      rw [logDivTruncation, hj_eq]
      exact hterm_le' j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_r))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hMp.le)]
    have hquot_le : (logDivTruncation M n : ℝ) / (M n : ℝ) ≤ (5 / 6 : ℝ) * η :=
      (div_le_iff₀ hMp).mpr hmax_le
    linarith
  exact ⟨mem_admissibleTruncations_iff.mpr ⟨hmono, htop, hprod_lim⟩, ho_res⟩

end AlmostOptimalAlgorithms

end Papers.arxiv_2303_13171

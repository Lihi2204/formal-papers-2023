module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaxin Geng, Heping Wang, "On the power of
   standard information for tractability for $L_\infty$ approximation of periodic functions in
   the worst case setting", arXiv:2304.14748, https://arxiv.org/abs/2304.14748. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_14748.Defs
public import Papers.arxiv_2304_14748.TractabilityDefs
public import Papers.arxiv_2304_14748.PeriodicApprox
public import Papers.arxiv_2304_14748.ExpKorobovSpaces

/-!
# Exponential-Weight Korobov Upper and Lower Complexity Bounds

Proves the trace-power complexity upper bound (`infoComplexity_le_of_rpow_trace`), the
normalized-versus-absolute comparison (`expKorobovWorstAll_nor_le_abs`), the level-set cardinality
lower bound (`expKorobov_nWorstAll_gt_half_card_of_finset`), and the anisotropic box upper bound
(`expKorobov_box_upper_bound`) for `ExpKorobovSpace d ω₀ a b`.

## Main declarations

* `Papers.arxiv_2304_14748.infoComplexity_le_of_rpow_trace`: polynomial-trace upper bound on
  $n^\star(\varepsilon, \mathrm{APP}_{\infty, d}; \Lambda^{\mathrm{all}})$ for `0 < τ < 1`.
* `Papers.arxiv_2304_14748.expKorobovWorstAll_nor_le_abs`: monotonicity $n^{\mathrm{NOR}} \le
  n^{\mathrm{ABS}}$ from $e_0 \ge 1$.
* `Papers.arxiv_2304_14748.expKorobov_nWorstAll_gt_half_card_of_finset`: lower bound from large
  eigenvalue level sets.
* `Papers.arxiv_2304_14748.expKorobov_box_upper_bound`: anisotropic rectangular box bound via
  univariate geometric tails.

## Source correspondence

From `main.tex` (`arXiv:2304.14748v1`, Subsection 5.2, auxiliary
estimates for Theorems 5.4–5.8):
* `infoComplexity_le_of_rpow_trace`, `expKorobovWorstAll_nor_le_abs`,
  `expKorobov_nWorstAll_gt_half_card_of_finset`, `expKorobov_box_upper_bound`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2304_14748

section ExpKorobovBounds

private lemma criVal_expKorobov_pos {ω₀ : ℝ} {a b : ℕ → ℝ} (hp : IsExpKorobovParams ω₀ a b)
    (d : ℕ) (hd : 1 ≤ d) (star : ErrorCriterion) :
    let _ := factExpKorobovPos hp d
    let _ := factExpKorobovSum hp d
    0 < criVal star (initialErr ℂ (periodicEmbeddingInfty d (expKorobovWeight d ω₀ a b))) := by
  intro _ _
  have he₀ := initialErr_periodicEmbeddingInfty_pos d hd (expKorobovWeight d ω₀ a b)
  cases star with
  | abs => simp
  | nor => simp [he₀]

/-- Trace-power upper bound on information complexity
$n^\star(\varepsilon, d; \Lambda^{\mathrm{all}})$ for `ExpKorobovSpace d ω₀ a b` (`0 < τ < 1`). -/
lemma infoComplexity_le_of_rpow_trace {ω₀ : ℝ} {a b : ℕ → ℝ}
    (hp : IsExpKorobovParams ω₀ a b) (d : ℕ) (hd : 1 ≤ d) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (star : ErrorCriterion) {ε : ℝ} (hε0 : 0 < ε) :
    let _ := factExpKorobovPos hp d
    let _ := factExpKorobovSum hp d
    let Sτ : ℝ := ∑' h : Fin d → ℤ, (expKorobovWeight d ω₀ (fun j ↦ τ * a j) b h ^ 2)⁻¹
    let e₀ : ℝ := initialErr ℂ (periodicEmbeddingInfty d (expKorobovWeight d ω₀ a b))
    (expKorobovWorstAll ω₀ a b star d ε : ℝ) ≤
      ε ^ (-(2 * τ) / (1 - τ)) * criVal star e₀ ^ (-(2 * τ) / (1 - τ)) *
        Sτ ^ (1 / (1 - τ)) := by
  classical
  intro _ _ Sτ e₀
  let ω := expKorobovWeight d ω₀ a b
  have h1τ : 0 < 1 - τ := by linarith
  have hSτ_sum : Summable fun h : Fin d → ℤ ↦ ((ω h ^ 2)⁻¹) ^ τ := by
    refine (summable_expKorobovWeight_inv_sq (hp.scale_a hτ0) d).congr fun h ↦ ?_
    dsimp [ω]
    rw [expKorobovWeight_inv_sq hp.ω₀_pos, expKorobovWeight_inv_sq hp.ω₀_pos,
      ← Real.rpow_mul hp.ω₀_pos.le]
    congr 1
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hSτ_eq : Sτ = ∑' h : Fin d → ℤ, ((ω h ^ 2)⁻¹) ^ τ := by
    dsimp [Sτ, ω]
    refine tsum_congr fun h ↦ ?_
    rw [expKorobovWeight_inv_sq hp.ω₀_pos, expKorobovWeight_inv_sq hp.ω₀_pos,
      ← Real.rpow_mul hp.ω₀_pos.le]
    congr 1
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hSτ_pos : 0 < Sτ := by
    rw [hSτ_eq]
    have h0 : ((ω 0 ^ 2)⁻¹) ^ τ = 1 := by
      dsimp [ω]
      rw [expKorobovWeight_inv_sq hp.ω₀_pos]
      have hsum0 : (∑ k : Fin d, a k.1 * |((0 : Fin d → ℤ) k : ℝ)| ^ (b k.1)) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by simp [Real.zero_rpow (hp.b_pos k.1).ne']
      rw [hsum0, Real.rpow_zero, Real.one_rpow]
    exact lt_of_lt_of_le zero_lt_one
      (h0 ▸ hSτ_sum.le_tsum 0 fun h _ ↦ Real.rpow_nonneg (inv_nonneg.mpr (sq_nonneg (ω h))) τ)
  have hcri_pos : 0 < criVal star e₀ := criVal_expKorobov_pos hp d hd star
  let Bbound : ℝ := ε ^ (-(2 * τ) / (1 - τ)) * criVal star e₀ ^ (-(2 * τ) / (1 - τ)) *
    Sτ ^ (1 / (1 - τ))
  have hB_pos : 0 < Bbound := by positivity
  let t : ℝ := (Sτ / Bbound) ^ (1 / τ)
  have ht_pos : 0 < t := Real.rpow_pos_of_pos (div_pos hSτ_pos hB_pos) _
  have hfin : {h : Fin d → ℤ | t < (ω h ^ 2)⁻¹}.Finite := by
    have hev : ∀ᶠ h : Fin d → ℤ in cofinite, (ω h ^ 2)⁻¹ < t :=
      (summable_expKorobovWeight_inv_sq hp d).tendsto_cofinite_zero (Iio_mem_nhds ht_pos)
    refine Set.Finite.subset (s := {h : Fin d → ℤ | ¬ (ω h ^ 2)⁻¹ < t}) ?_ fun h hh ↦
      not_lt.mpr (le_of_lt hh)
    simpa [Filter.Eventually, Filter.mem_cofinite, Set.compl_ofPred] using hev
  let B : Finset (Fin d → ℤ) := hfin.toFinset
  have hB_card : (B.card : ℝ) ≤ Bbound := by
    have ht_pow : t ^ τ = Sτ / Bbound := by
      dsimp [t]
      rw [← Real.rpow_mul (div_nonneg hSτ_pos.le hB_pos.le),
        one_div_mul_cancel hτ0.ne', Real.rpow_one]
    have hsum_B : (B.card : ℝ) * (Sτ / Bbound) ≤ Sτ := by
      rw [← ht_pow, ← nsmul_eq_mul, ← Finset.sum_const]
      calc ∑ _h ∈ B, t ^ τ
          ≤ ∑ h ∈ B, ((ω h ^ 2)⁻¹) ^ τ := by
            refine Finset.sum_le_sum fun h hh ↦ ?_
            have hmem : t < (ω h ^ 2)⁻¹ := (Finite.mem_toFinset hfin).mp hh
            exact Real.rpow_le_rpow ht_pos.le hmem.le hτ0.le
        _ ≤ ∑' h : Fin d → ℤ, ((ω h ^ 2)⁻¹) ^ τ :=
            hSτ_sum.sum_le_tsum B fun h _ ↦ Real.rpow_nonneg (inv_nonneg.mpr (sq_nonneg (ω h))) τ
        _ = Sτ := hSτ_eq.symm
    rw [mul_div_assoc', div_le_iff₀ hB_pos, mul_comm] at hsum_B
    exact (le_div_iff₀' hSτ_pos).mpr hsum_B |>.trans_eq (mul_div_cancel_left₀ _ hSτ_pos.ne')
  have herr_le : minWorstCaseErr ℂ (ExpKorobovSpace d ω₀ a b) (UnitAddTorus (Fin d))
      (periodicEmbeddingInfty d ω) B.card InfoClass.all ≤ ε * criVal star e₀ := by
    refine (minWorstCaseErr_all_le_of_finset ω B).trans ?_
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have htail_sum : Summable fun h : Fin d → ℤ ↦ if h ∉ B then (ω h ^ 2)⁻¹ else 0 :=
      (summable_expKorobovWeight_inv_sq hp d).of_nonneg_of_le
        (fun h ↦ by dsimp only [ω]; by_cases hh : h ∈ B <;> simp [hh, sq_nonneg])
        (fun h ↦ by dsimp only [ω]; by_cases hh : h ∈ B <;> simp [hh, sq_nonneg])
    have hdom_sum : Summable fun h : Fin d → ℤ ↦ t ^ (1 - τ) * ((ω h ^ 2)⁻¹) ^ τ :=
      hSτ_sum.mul_left _
    have hterm_le : ∀ h : Fin d → ℤ,
        (if h ∉ B then (ω h ^ 2)⁻¹ else 0) ≤ t ^ (1 - τ) * ((ω h ^ 2)⁻¹) ^ τ := by
      intro h
      by_cases hh : h ∈ B
      · simp only [hh, not_true_eq_false, ↓reduceIte]
        exact mul_nonneg (Real.rpow_nonneg ht_pos.le _)
          (Real.rpow_nonneg (inv_nonneg.mpr (sq_nonneg (ω h))) _)
      · simp only [hh, not_false_eq_true, ↓reduceIte]
        have hle_t : (ω h ^ 2)⁻¹ ≤ t := by
          have : h ∉ {x : Fin d → ℤ | t < (ω x ^ 2)⁻¹} := fun hm ↦
            hh ((Finite.mem_toFinset hfin).mpr hm)
          exact not_lt.mp this
        have hw_pos : 0 < (ω h ^ 2)⁻¹ := inv_pos.mpr (expKorobovWeight_sq_pos hp.ω₀_pos d a b h)
        calc (ω h ^ 2)⁻¹
            = ((ω h ^ 2)⁻¹) ^ (1 - τ) * ((ω h ^ 2)⁻¹) ^ τ := by
              rw [← Real.rpow_add hw_pos, sub_add_cancel, Real.rpow_one]
          _ ≤ t ^ (1 - τ) * ((ω h ^ 2)⁻¹) ^ τ :=
              mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow hw_pos.le hle_t h1τ.le)
                (Real.rpow_nonneg hw_pos.le τ)
    calc (∑' h : Fin d → ℤ, if h ∉ B then (ω h ^ 2)⁻¹ else 0)
        ≤ ∑' h : Fin d → ℤ, t ^ (1 - τ) * ((ω h ^ 2)⁻¹) ^ τ :=
          htail_sum.tsum_le_tsum hterm_le hdom_sum
      _ = t ^ (1 - τ) * Sτ := by rw [tsum_mul_left, hSτ_eq]
      _ = (ε * criVal star e₀) ^ 2 := by
          dsimp [t, Bbound]
          rw [← Real.rpow_mul (by positivity),
            Real.div_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_mul hε0.le, ← Real.rpow_mul hcri_pos.le, ← Real.rpow_mul hSτ_pos.le,
            show -(2 * τ) / (1 - τ) * (1 / τ * (1 - τ)) = -2 by field_simp [h1τ.ne', hτ0.ne'],
            show 1 / (1 - τ) * (1 / τ * (1 - τ)) = 1 / τ by field_simp [h1τ.ne', hτ0.ne'],
            div_eq_mul_inv, mul_inv, mul_inv, Real.rpow_neg hε0.le, Real.rpow_neg hcri_pos.le,
            inv_inv, inv_inv]
          have hSτ_cancel : (Sτ ^ (1 / τ))⁻¹ * Sτ ^ (1 / τ) = 1 :=
            inv_mul_cancel₀ (Real.rpow_pos_of_pos hSτ_pos _).ne'
          have hSτ_pow : Sτ ^ (1 / τ * (1 - τ)) * Sτ = Sτ ^ (1 / τ) := by
            rw [← Real.rpow_add_one hSτ_pos.ne']
            congr 1
            field_simp [hτ0.ne']
            ring
          calc Sτ ^ (1 / τ * (1 - τ)) *
                  (ε ^ (2 : ℝ) * criVal star e₀ ^ (2 : ℝ) * (Sτ ^ (1 / τ))⁻¹) * Sτ
              = (ε ^ (2 : ℝ) * criVal star e₀ ^ (2 : ℝ)) *
                  ((Sτ ^ (1 / τ))⁻¹ * (Sτ ^ (1 / τ * (1 - τ)) * Sτ)) := by ring
            _ = (ε * criVal star e₀) ^ 2 := by
                rw [hSτ_pow, hSτ_cancel, mul_one, ← Real.mul_rpow hε0.le hcri_pos.le, Real.rpow_two]
  have hcomp_le : expKorobovWorstAll ω₀ a b star d ε ≤ B.card :=
    infoComplexity_le_of_err_le herr_le
  exact (Nat.cast_le.mpr hcomp_le).trans hB_card

private lemma exists_expKorobov_err_le {ω₀ : ℝ} {a b : ℕ → ℝ}
    (hp : IsExpKorobovParams ω₀ a b) (d : ℕ) (hd : 1 ≤ d)
    (star : ErrorCriterion) {ε : ℝ} (hε : 0 < ε) :
    let _ := factExpKorobovPos hp d
    let _ := factExpKorobovSum hp d
    ∃ n : ℕ, minWorstCaseErr ℂ (ExpKorobovSpace d ω₀ a b) (UnitAddTorus (Fin d))
      (periodicEmbeddingInfty d (expKorobovWeight d ω₀ a b)) n InfoClass.all ≤
      ε * criVal star (initialErr ℂ (periodicEmbeddingInfty d (expKorobovWeight d ω₀ a b))) := by
  intro _ _
  let ω := expKorobovWeight d ω₀ a b
  let e₀ := initialErr ℂ (periodicEmbeddingInfty d ω)
  have hcri_pos : 0 < criVal star e₀ := criVal_expKorobov_pos hp d hd star
  have hδ_pos : 0 < ε * criVal star e₀ := mul_pos hε hcri_pos
  have hlim : Tendsto (fun m : ℕ ↦ ∑' k : ℕ, if m ≤ k then periodicEigenvalue d hd ω k else 0)
      atTop (𝓝 0) := by
    have hsplit : ∀ m : ℕ,
        (∑ k ∈ Finset.range m, periodicEigenvalue d hd ω k) +
          (∑' k : ℕ, if m ≤ k then periodicEigenvalue d hd ω k else 0) =
          ∑' k : ℕ, periodicEigenvalue d hd ω k := by
      intro m
      have hite : (∑' k : ℕ, if m ≤ k then periodicEigenvalue d hd ω k else 0) =
          ∑' k : ℕ, periodicEigenvalue d hd ω (k + m) := by
        have hinj : ∑' k : ℕ, (if m ≤ k + m then periodicEigenvalue d hd ω (k + m) else 0) =
            ∑' k : ℕ, if m ≤ k then periodicEigenvalue d hd ω k else 0 :=
          (add_left_injective m).tsum_eq
            (f := fun k ↦ if m ≤ k then periodicEigenvalue d hd ω k else 0) fun k hk ↦ by
              rw [Function.mem_support] at hk
              have hmk : m ≤ k := by by_contra h; exact hk (ite_eq_right h)
              exact ⟨k - m, Nat.sub_add_cancel hmk⟩
        rw [← hinj]
        exact tsum_congr fun k ↦ ite_eq_left (Nat.le_add_left m k)
      rw [hite]
      exact (summable_periodicEigenvalue d hd ω).sum_add_tsum_nat_add m
    have hconv := (summable_periodicEigenvalue d hd ω).hasSum.tendsto_sum_nat
    have hsub : Tendsto (fun m : ℕ ↦
        (∑' k : ℕ, periodicEigenvalue d hd ω k) -
          ∑ k ∈ Finset.range m, periodicEigenvalue d hd ω k)
        atTop (𝓝 ((∑' k : ℕ, periodicEigenvalue d hd ω k) -
          ∑' k : ℕ, periodicEigenvalue d hd ω k)) :=
      tendsto_const_nhds.sub hconv
    rw [sub_self] at hsub
    exact hsub.congr fun m ↦ by linarith [hsplit m]
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp (hlim (Iio_mem_nhds (sq_pos_of_pos hδ_pos)))
  refine ⟨m₀, ?_⟩
  rw [minWorstCaseErr_all_periodicEmbeddingInfty d hd ω m₀, Real.sqrt_le_iff]
  exact ⟨hδ_pos.le, (hm₀ m₀ le_rfl).le⟩

/-- Normalized information complexity is at most absolute information complexity because
$e(0, \mathrm{APP}_{\infty, d}) \ge 1$. -/
lemma expKorobovWorstAll_nor_le_abs {ω₀ : ℝ} {a b : ℕ → ℝ}
    (hp : IsExpKorobovParams ω₀ a b) (d : ℕ) (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    let _ := factExpKorobovPos hp d
    let _ := factExpKorobovSum hp d
    expKorobovWorstAll ω₀ a b ErrorCriterion.nor d ε ≤
      expKorobovWorstAll ω₀ a b ErrorCriterion.abs d ε := by
  intro _ _
  let err : ℕ → ℝ := fun n ↦ minWorstCaseErr ℂ (ExpKorobovSpace d ω₀ a b) (UnitAddTorus (Fin d))
    (periodicEmbeddingInfty d (expKorobovWeight d ω₀ a b)) n InfoClass.all
  let e₀ : ℝ := initialErr ℂ (periodicEmbeddingInfty d (expKorobovWeight d ω₀ a b))
  have hatt := exists_expKorobov_err_le hp d hd ErrorCriterion.abs hε
  have hmem : err (expKorobovWorstAll ω₀ a b ErrorCriterion.abs d ε) ≤
      ε * criVal ErrorCriterion.abs e₀ :=
    err_infoComplexity_le (eErr := err) (star := ErrorCriterion.abs) (e₀ := e₀) (ε := ε) hatt
  have he₀ : 1 ≤ e₀ := initialErr_expKorobov_ge_one hp d hd
  have hnor : err (expKorobovWorstAll ω₀ a b ErrorCriterion.abs d ε) ≤
      ε * criVal ErrorCriterion.nor e₀ := by
    rw [criVal_abs, mul_one] at hmem
    rw [criVal_nor]
    exact hmem.trans (le_mul_of_one_le_right hε.le he₀)
  exact infoComplexity_le_of_err_le (eErr := err) (star := ErrorCriterion.nor) hnor

/-- Level-set cardinality lower bound: if a nonempty finite frequency set `F` has
`(2 ε CRI_d)^2 < ω(h)^{-2}` for every `h ∈ F`, then `F.card < 2 * n^\star(ε, d; Λ^all)`. -/
lemma expKorobov_nWorstAll_gt_half_card_of_finset {ω₀ : ℝ} {a b : ℕ → ℝ}
    (hp : IsExpKorobovParams ω₀ a b) (d : ℕ) (hd : 1 ≤ d)
    (star : ErrorCriterion) {ε : ℝ} (hε : 0 < ε)
    (F : Finset (Fin d → ℤ)) (hF_ne : F.Nonempty)
    (hF_low : ∀ h ∈ F,
      let _ := factExpKorobovPos hp d
      let _ := factExpKorobovSum hp d
      let e₀ := initialErr ℂ (periodicEmbeddingInfty d (expKorobovWeight d ω₀ a b))
      (2 * ε * criVal star e₀) ^ 2 < (expKorobovWeight d ω₀ a b h ^ 2)⁻¹) :
    let _ := factExpKorobovPos hp d
    let _ := factExpKorobovSum hp d
    F.card < 2 * expKorobovWorstAll ω₀ a b star d ε := by
  classical
  intro _ _
  let ω := expKorobovWeight d ω₀ a b
  let e₀ := initialErr ℂ (periodicEmbeddingInfty d ω)
  have hcri_pos : 0 < criVal star e₀ := criVal_expKorobov_pos hp d hd star
  let err : ℕ → ℝ := fun k ↦ minWorstCaseErr ℂ (ExpKorobovSpace d ω₀ a b) (UnitAddTorus (Fin d))
    (periodicEmbeddingInfty d ω) k InfoClass.all
  let n : ℕ := expKorobovWorstAll ω₀ a b star d ε
  have herr_le : err n ≤ ε * criVal star e₀ :=
    err_infoComplexity_le (eErr := err) (star := star) (e₀ := e₀) (ε := ε)
      (exists_expKorobov_err_le hp d hd star hε)
  by_contra hle
  push Not at hle
  have hF_pos : 0 < F.card := Finset.card_pos.mpr hF_ne
  have hn_lt : n < F.card := by omega
  let e := periodicModeEquiv d hd ω
  let B : Finset (Fin d → ℤ) := (Finset.range n).image e
  have hB_card : B.card ≤ n := (Finset.card_image_le).trans (Finset.card_range n).le
  obtain ⟨hstar, hhstar_F, hhstar_notB⟩ :=
    Finset.exists_mem_notMem_of_card_lt_card (hB_card.trans_lt hn_lt)
  let kstar : ℕ := e.symm hstar
  have hkstar_ge : n ≤ kstar := by
    by_contra hlt
    push Not at hlt
    exact hhstar_notB (Finset.mem_image.mpr ⟨kstar, Finset.mem_range.mpr hlt, e.apply_symm_apply _⟩)
  have htail_ge : (ω hstar ^ 2)⁻¹ ≤ ∑' k : ℕ, if n ≤ k then periodicEigenvalue d hd ω k else 0 := by
    have hsum_tail : Summable fun k : ℕ ↦ if n ≤ k then periodicEigenvalue d hd ω k else 0 :=
      (summable_periodicEigenvalue d hd ω).of_nonneg_of_le
        (fun k ↦ by split_ifs <;> simp [(periodicEigenvalue_pos d hd ω k).le])
        (fun k ↦ by split_ifs <;> simp [(periodicEigenvalue_pos d hd ω k).le])
    have heq : (ω hstar ^ 2)⁻¹ = if n ≤ kstar then periodicEigenvalue d hd ω kstar else 0 := by
      rw [ite_eq_left hkstar_ge, periodicEigenvalue_def]
      dsimp [kstar]
      rw [e.apply_symm_apply]
    rw [heq]
    exact hsum_tail.le_tsum kstar fun k _ ↦ by
      split_ifs <;> simp [(periodicEigenvalue_pos d hd ω k).le]
  have herr_sq : ∑' k : ℕ, (if n ≤ k then periodicEigenvalue d hd ω k else 0) ≤
      (ε * criVal star e₀) ^ 2 := by
    dsimp [err] at herr_le
    rw [minWorstCaseErr_all_periodicEmbeddingInfty d hd ω n, Real.sqrt_le_iff] at herr_le
    exact herr_le.2
  have hlow := hF_low hstar hhstar_F
  nlinarith [mul_pos hε hcri_pos]

private lemma tsum_int_eq_zero_add {M : Type*} [NormedAddCommGroup M] [CompleteSpace M]
    {f : ℤ → M} (hf : Summable f) :
    ∑' h : ℤ, f h = f 0 + ∑' j : ℕ, (f ((j + 1 : ℕ) : ℤ) + f (-((j + 1 : ℕ) : ℤ))) := by
  have hf1 : Summable fun n : ℕ ↦ f n := hf.comp_injective Nat.cast_injective
  have hf2 : Summable fun n : ℕ ↦ f (-((n + 1 : ℕ) : ℤ)) :=
    hf.comp_injective fun a b h ↦ by omega
  have hf1' : Summable fun n : ℕ ↦ f ((n + 1 : ℕ) : ℤ) :=
    (summable_nat_add_iff 1).mpr hf1
  have hneg_cast : ∀ n : ℕ, f (-((n : ℤ) + 1)) = f (-((n + 1 : ℕ) : ℤ)) := fun n ↦ by
    push_cast; rfl
  rw [tsum_of_nat_of_neg_add_one hf1 (by simpa [hneg_cast] using hf2), hf1.tsum_eq_zero_add,
    add_assoc]
  simp_rw [hneg_cast]
  rw [← hf1'.tsum_add hf2]
  rfl

private lemma univ_tail_le {ω₀ α₀ b_star α β : ℝ} (hω₀ : 0 < ω₀) (hω₁ : ω₀ < 1)
    (hα₀ : 0 < α₀) (hb_star : 0 < b_star) (hα : α₀ ≤ α) (hβ : b_star ≤ β) (M : ℕ) :
    ∑' m : ℤ, (if m ∉ Finset.Icc (-(M : ℤ)) (M : ℤ) then ω₀ ^ (α * |(m : ℝ)| ^ β) else 0) ≤
      2 * (1 + tailGeomConst ω₀ (α₀ / 2) b_star) * ω₀ ^ ((α / 2) * (M + 1 : ℝ) ^ β) := by
  have hαpos : 0 < α := lt_of_lt_of_le hα₀ hα
  have hβpos : 0 < β := lt_of_lt_of_le hb_star hβ
  let I : Finset ℤ := Finset.Icc (-(M : ℤ)) (M : ℤ)
  let f : ℤ → ℝ := fun m ↦ if m ∉ I then ω₀ ^ (α * |(m : ℝ)| ^ β) else 0
  have hsum_int : Summable fun m : ℤ ↦ ω₀ ^ (α * |(m : ℝ)| ^ β) := by
    simpa only [expKorobovUnivariateWeight_inv_sq hω₀] using
      summable_expKorobovUnivariateWeight_inv_sq hω₀ hω₁ hαpos hβpos
  have hf_sum : Summable f :=
    hsum_int.of_nonneg_of_le
      (fun m ↦ by dsimp [f]; split_ifs <;> simp [(Real.rpow_pos_of_pos hω₀ _).le])
      (fun m ↦ by dsimp [f]; split_ifs <;> simp [(Real.rpow_pos_of_pos hω₀ _).le])
  have hf0 : f 0 = 0 := by
    have h0I : ¬ (0 : ℤ) ∉ I := not_not.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    exact ite_eq_right h0I
  have hf_pair : ∀ j : ℕ,
      f ((j + 1 : ℕ) : ℤ) + f (-((j + 1 : ℕ) : ℤ)) =
        2 * (if M ≤ j then ω₀ ^ (α * (j + 1 : ℝ) ^ β) else 0) := fun j ↦ by
    dsimp [f, I]
    by_cases hMj : M ≤ j
    · have hnot1 : (j : ℤ) + 1 ∉ Finset.Icc (-(M : ℤ)) (M : ℤ) := by
        rw [Finset.mem_Icc]; omega
      have hnot2 : -((j : ℤ) + 1) ∉ Finset.Icc (-(M : ℤ)) (M : ℤ) := by
        rw [Finset.mem_Icc]; omega
      rw [ite_eq_left hnot1, ite_eq_left hnot2, ite_eq_left hMj]
      have hpos : (0 : ℝ) ≤ (j : ℝ) + 1 := by positivity
      simp only [Int.cast_add, Int.cast_neg, Int.cast_one, Int.cast_natCast]
      rw [abs_neg, abs_of_nonneg hpos]
      ring
    · have hin1 : ¬ (j : ℤ) + 1 ∉ Finset.Icc (-(M : ℤ)) (M : ℤ) :=
        not_not.mpr (by rw [Finset.mem_Icc]; omega)
      have hin2 : ¬ -((j : ℤ) + 1) ∉ Finset.Icc (-(M : ℤ)) (M : ℤ) :=
        not_not.mpr (by rw [Finset.mem_Icc]; omega)
      rw [ite_eq_right hin1, ite_eq_right hin2, ite_eq_right hMj]
      ring
  have hshift_tail :
      (∑' j : ℕ, if M ≤ j then ω₀ ^ (α * (j + 1 : ℝ) ^ β) else 0) =
        ∑' n : ℕ, ω₀ ^ (α * (M + 1 + n : ℝ) ^ β) := by
    have hinj :
        (∑' n : ℕ, if M ≤ n + M then ω₀ ^ (α * ((n + M : ℕ) + 1 : ℝ) ^ β) else 0) =
          ∑' j : ℕ, if M ≤ j then ω₀ ^ (α * (j + 1 : ℝ) ^ β) else 0 :=
      (add_left_injective M).tsum_eq
        (f := fun j ↦ if M ≤ j then ω₀ ^ (α * (j + 1 : ℝ) ^ β) else 0) fun j hj ↦ by
          rw [Function.mem_support] at hj
          have hle : M ≤ j := by by_contra h; exact hj (ite_eq_right h)
          exact ⟨j - M, Nat.sub_add_cancel hle⟩
    rw [← hinj]
    exact tsum_congr fun n ↦ by
      rw [ite_eq_left (Nat.le_add_left M n)]
      congr 2; push_cast; ring
  have hsum_eq :
      (∑' m : ℤ, f m) = 2 * ∑' n : ℕ, ω₀ ^ (α * (M + 1 + n : ℝ) ^ β) := by
    rw [tsum_int_eq_zero_add hf_sum, hf0, zero_add, tsum_congr hf_pair, tsum_mul_left, hshift_tail]
  change (∑' m : ℤ, f m) ≤ _
  rw [hsum_eq]
  have hgeom := tsum_univariate_le_one_add_const hω₀ hω₁ (half_pos hα₀) hb_star le_rfl le_rfl
  have hsum_base : Summable fun n : ℕ ↦ ω₀ ^ ((α₀ / 2) * (n + 1 : ℝ) ^ b_star) :=
    summable_rpow_nat_add_rpow hω₀ hω₁ (half_pos hα₀) hb_star
  have hexp_le : ∀ n : ℕ,
      (α / 2) * (M + 1 : ℝ) ^ β + (α₀ / 2) * (n + 1 : ℝ) ^ b_star ≤
        α * (M + 1 + n : ℝ) ^ β := fun n ↦ by
    have hMn : 1 ≤ (M + 1 + n : ℝ) := by
      linarith [Nat.cast_nonneg (α := ℝ) M, Nat.cast_nonneg (α := ℝ) n]
    have hle1 : (M + 1 : ℝ) ^ β ≤ (M + 1 + n : ℝ) ^ β :=
      Real.rpow_le_rpow (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n]) hβpos.le
    have hle2 : (n + 1 : ℝ) ^ b_star ≤ (M + 1 + n : ℝ) ^ β :=
      (Real.rpow_le_rpow (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) M])
        hb_star.le).trans (Real.rpow_le_rpow_of_exponent_le hMn hβ)
    have h1 : (α / 2) * (M + 1 : ℝ) ^ β ≤ (α / 2) * (M + 1 + n : ℝ) ^ β :=
      mul_le_mul_of_nonneg_left hle1 (half_pos hαpos).le
    have h2 : (α₀ / 2) * (n + 1 : ℝ) ^ b_star ≤ (α / 2) * (n + 1 : ℝ) ^ b_star :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hα zero_le_two) (by positivity)
    have h3 : (α / 2) * (n + 1 : ℝ) ^ b_star ≤ (α / 2) * (M + 1 + n : ℝ) ^ β :=
      mul_le_mul_of_nonneg_left hle2 (half_pos hαpos).le
    linarith
  have hsum_lhs : Summable fun n : ℕ ↦ ω₀ ^ (α * (M + 1 + n : ℝ) ^ β) :=
    (hsum_base.mul_left (ω₀ ^ ((α / 2) * (M + 1 : ℝ) ^ β))).of_nonneg_of_le
      (fun _ ↦ (Real.rpow_pos_of_pos hω₀ _).le) fun n ↦ by
        rw [← Real.rpow_add hω₀]
        exact rpow_le_rpow_of_le_one_of_le hω₀ hω₁.le (hexp_le n)
  have htsum_bound : ∑' n : ℕ, ω₀ ^ (α * (M + 1 + n : ℝ) ^ β) ≤
      ω₀ ^ ((α / 2) * (M + 1 : ℝ) ^ β) * (1 + tailGeomConst ω₀ (α₀ / 2) b_star) := by
    have hts_sum : ∑' n : ℕ, ω₀ ^ (α * (M + 1 + n : ℝ) ^ β) ≤
        ω₀ ^ ((α / 2) * (M + 1 : ℝ) ^ β) *
          ∑' n : ℕ, ω₀ ^ ((α₀ / 2) * (n + 1 : ℝ) ^ b_star) := by
      rw [← tsum_mul_left]
      refine hsum_lhs.tsum_le_tsum (fun n ↦ ?_) (hsum_base.mul_left _)
      rw [← Real.rpow_add hω₀]
      exact rpow_le_rpow_of_le_one_of_le hω₀ hω₁.le (hexp_le n)
    have hgeom_half : ∑' n : ℕ, ω₀ ^ ((α₀ / 2) * (n + 1 : ℝ) ^ b_star) ≤
        1 + tailGeomConst ω₀ (α₀ / 2) b_star := by
      have h2 := hgeom
      have hsplit : ∑' m : ℤ, ω₀ ^ ((α₀ / 2) * |(m : ℝ)| ^ b_star) =
          1 + 2 * ∑' n : ℕ, ω₀ ^ ((α₀ / 2) * (n + 1 : ℝ) ^ b_star) := by
        have hs_int : Summable fun m : ℤ ↦ ω₀ ^ ((α₀ / 2) * |(m : ℝ)| ^ b_star) := by
          simpa only [expKorobovUnivariateWeight_inv_sq hω₀] using
            summable_expKorobovUnivariateWeight_inv_sq hω₀ hω₁ (half_pos hα₀) hb_star
        rw [tsum_int_eq_zero_add hs_int]
        have h0' : ω₀ ^ ((α₀ / 2) * |((0 : ℤ) : ℝ)| ^ b_star) = 1 := by
          simp [Real.zero_rpow hb_star.ne']
        have heq_term : ∀ n : ℕ,
            ω₀ ^ ((α₀ / 2) * |(((n + 1 : ℕ) : ℤ) : ℝ)| ^ b_star) +
              ω₀ ^ ((α₀ / 2) * |((-((n + 1 : ℕ) : ℤ) : ℤ) : ℝ)| ^ b_star) =
              2 * ω₀ ^ ((α₀ / 2) * (n + 1 : ℝ) ^ b_star) := fun n ↦ by
          have hpos : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
          have habs1 : |(((n + 1 : ℕ) : ℤ) : ℝ)| = (n : ℝ) + 1 := by
            push_cast; exact abs_of_nonneg hpos
          have habs2 : |((-((n + 1 : ℕ) : ℤ) : ℤ) : ℝ)| = (n : ℝ) + 1 := by
            push_cast; rw [abs_neg, abs_of_nonneg hpos]
          rw [habs1, habs2]
          ring
        rw [h0', tsum_congr heq_term, tsum_mul_left]
      rw [hsplit] at h2
      have hω_le1 : ω₀ ^ (α₀ / 2) ≤ 1 := Real.rpow_le_one hω₀.le hω₁.le (by positivity)
      have htc_nn := tailGeomConst_nonneg hω₀ (α₀ / 2) b_star
      nlinarith
    exact hts_sum.trans (mul_le_mul_of_nonneg_left hgeom_half (Real.rpow_pos_of_pos hω₀ _).le)
  calc 2 * ∑' n : ℕ, ω₀ ^ (α * (M + 1 + n : ℝ) ^ β)
      ≤ 2 * (ω₀ ^ ((α / 2) * (M + 1 : ℝ) ^ β) * (1 + tailGeomConst ω₀ (α₀ / 2) b_star)) :=
        mul_le_mul_of_nonneg_left htsum_bound zero_le_two
    _ = 2 * (1 + tailGeomConst ω₀ (α₀ / 2) b_star) * ω₀ ^ ((α / 2) * (M + 1 : ℝ) ^ β) := by
        ring

/-- Anisotropic box upper bound: if a box `∏_k [-M_k, M_k]` has tail sum bounded by
`(ε CRI_d)^2` via univariate geometric tails, then `n^\star(ε, d; Λ^all) ≤ ∏_k (2 M_k + 1)`. -/
lemma expKorobov_box_upper_bound {ω₀ : ℝ} {a b : ℕ → ℝ}
    (hp : IsExpKorobovParams ω₀ a b) {b_star : ℝ} (hb_star : 0 < b_star)
    (hbi : ∀ i : ℕ, b_star ≤ b i)
    (d : ℕ) (hd : 1 ≤ d) (star : ErrorCriterion) {ε : ℝ} (hε : 0 < ε) (M : Fin d → ℕ)
    (htail :
      let _ := factExpKorobovPos hp d
      let _ := factExpKorobovSum hp d
      let e₀ := initialErr ℂ (periodicEmbeddingInfty d (expKorobovWeight d ω₀ a b))
      (∏ k : Fin d, ∑' m : ℤ, ω₀ ^ (a k.1 * |(m : ℝ)| ^ (b k.1))) *
        (∑ j : Fin d, 2 * (1 + tailGeomConst ω₀ (a 0 / 2) b_star) *
          ω₀ ^ ((a j.1 / 2) * (M j + 1 : ℝ) ^ (b j.1))) ≤
        (ε * criVal star e₀) ^ 2) :
    let _ := factExpKorobovPos hp d
    let _ := factExpKorobovSum hp d
    expKorobovWorstAll ω₀ a b star d ε ≤ ∏ k : Fin d, (2 * M k + 1) := by
  classical
  intro _ _
  let ω := expKorobovWeight d ω₀ a b
  let e₀ := initialErr ℂ (periodicEmbeddingInfty d ω)
  have hcri_pos : 0 < criVal star e₀ := criVal_expKorobov_pos hp d hd star
  let I : Fin d → Finset ℤ := fun k ↦ Finset.Icc (-(M k : ℤ)) (M k : ℤ)
  let B : Finset (Fin d → ℤ) := Fintype.piFinset I
  have hB_card : B.card = ∏ k : Fin d, (2 * M k + 1) := by
    rw [Fintype.card_piFinset]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    dsimp [I]
    rw [Int.card_Icc]
    omega
  have huniv_tail : ∀ j : Fin d,
      (∑' m : ℤ, if m ∉ I j then ω₀ ^ (a j.1 * |(m : ℝ)| ^ (b j.1)) else 0) ≤
        2 * (1 + tailGeomConst ω₀ (a 0 / 2) b_star) *
          ω₀ ^ ((a j.1 / 2) * (M j + 1 : ℝ) ^ (b j.1)) := fun j ↦
    univ_tail_le hp.ω₀_pos hp.ω₀_lt_one hp.a_zero_pos hb_star
      (hp.a_mono (Nat.zero_le j.1)) (hbi j.1) (M j)
  have herr_B : minWorstCaseErr ℂ (ExpKorobovSpace d ω₀ a b) (UnitAddTorus (Fin d))
      (periodicEmbeddingInfty d ω) B.card InfoClass.all ≤ ε * criVal star e₀ := by
    refine (minWorstCaseErr_all_le_of_finset ω B).trans ?_
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have htail_sum : Summable fun h : Fin d → ℤ ↦ if h ∉ B then (ω h ^ 2)⁻¹ else 0 :=
      (summable_expKorobovWeight_inv_sq hp d).of_nonneg_of_le
        (fun h ↦ by dsimp only [ω]; by_cases hh : h ∈ B <;> simp [hh, sq_nonneg])
        (fun h ↦ by dsimp only [ω]; by_cases hh : h ∈ B <;> simp [hh, sq_nonneg])
    let term : Fin d → (Fin d → ℤ) → ℝ := fun j h ↦
      (if h j ∉ I j then (1 : ℝ) else 0) * (ω h ^ 2)⁻¹
    have hterm_sum : ∀ j : Fin d, Summable (term j) := fun j ↦
      (summable_expKorobovWeight_inv_sq hp d).of_nonneg_of_le
        (fun h ↦ by dsimp [term, ω]; split_ifs <;> simp [sq_nonneg])
        (fun h ↦ by dsimp [term, ω]; split_ifs <;> simp [sq_nonneg])
    have hpt : ∀ h : Fin d → ℤ,
        (if h ∉ B then (ω h ^ 2)⁻¹ else 0) ≤ ∑ j : Fin d, term j h := by
      intro h
      by_cases hh : h ∈ B
      · simp only [hh, not_true_eq_false, ↓reduceIte]
        exact Finset.sum_nonneg fun j _ ↦ by dsimp [term]; split_ifs <;> simp [sq_nonneg]
      · simp only [hh, not_false_eq_true, ↓reduceIte]
        have hex : ∃ j : Fin d, h j ∉ I j := by
          by_contra hall
          push Not at hall
          exact hh (Fintype.mem_piFinset.mpr hall)
        obtain ⟨j₀, hj₀⟩ := hex
        calc (ω h ^ 2)⁻¹
            = term j₀ h := by dsimp [term]; rw [ite_eq_left hj₀, one_mul]
          _ ≤ ∑ j : Fin d, term j h :=
              Finset.single_le_sum (f := fun j ↦ term j h)
                (fun j _ ↦ mul_nonneg (by split_ifs <;> norm_num) (inv_nonneg.mpr (sq_nonneg _)))
                (Finset.mem_univ j₀)
    have hcoord_bound : ∀ j : Fin d,
        (∑' h : Fin d → ℤ, term j h) ≤
          (∏ k : Fin d, ∑' m : ℤ, ω₀ ^ (a k.1 * |(m : ℝ)| ^ (b k.1))) *
            (2 * (1 + tailGeomConst ω₀ (a 0 / 2) b_star) *
              ω₀ ^ ((a j.1 / 2) * (M j + 1 : ℝ) ^ (b j.1))) := by
      intro j
      let e := (Equiv.piSplitAt j (fun _ : Fin d ↦ ℤ)).symm
      have he_self : ∀ m h', e (m, h') j = m := fun m h' ↦ by
        dsimp [e]; rw [Equiv.piSplitAt_symm_apply, dite_eq_left (rfl : j = j)]
      have he_ne : ∀ m h' {k : Fin d} (hk : k ≠ j), e (m, h') k = h' ⟨k, hk⟩ :=
        fun m h' k hk ↦ by dsimp [e]; rw [Equiv.piSplitAt_symm_apply, dite_eq_right hk]
      have hfac : ∀ p : ℤ × (∀ i : {i : Fin d // i ≠ j}, ℤ),
          term j (e p) =
            (if p.1 ∉ I j then ω₀ ^ (a j.1 * |(p.1 : ℝ)| ^ (b j.1)) else 0) *
              ∏ i : {i : Fin d // i ≠ j}, ω₀ ^ (a i.1.1 * |(p.2 i : ℝ)| ^ (b i.1.1)) := by
        intro ⟨m, h'⟩
        dsimp [term, ω]
        rw [expKorobovWeight_inv_sq_eq_prod hp.ω₀_pos, ← Finset.mul_prod_erase Finset.univ _
          (Finset.mem_univ j), he_self m h']
        have hprod_eq : (∏ k ∈ Finset.univ.erase j,
              ω₀ ^ (a k.1 * |(e (m, h') k : ℝ)| ^ (b k.1))) =
            ∏ i : {i : Fin d // i ≠ j}, ω₀ ^ (a i.1.1 * |(h' i : ℝ)| ^ (b i.1.1)) := by
          refine Finset.prod_bij (fun (k : Fin d) (hk : k ∈ Finset.univ.erase j) ↦
            (⟨k, (Finset.mem_erase.mp hk).1⟩ : {i : Fin d // i ≠ j}))
            (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ h ↦ Subtype.ext_iff.mp h)
            (fun i _ ↦ ⟨i.1, Finset.mem_erase.mpr ⟨i.2, Finset.mem_univ _⟩, rfl⟩)
            fun k hk ↦ ?_
          have hne : k ≠ j := (Finset.mem_erase.mp hk).1
          rw [he_ne m h' hne]
        rw [hprod_eq]
        split_ifs <;> ring
      have hsum1 : Summable fun m : ℤ ↦
          if m ∉ I j then ω₀ ^ (a j.1 * |(m : ℝ)| ^ (b j.1)) else 0 := by
        have hs : Summable fun m : ℤ ↦ ω₀ ^ (a j.1 * |(m : ℝ)| ^ (b j.1)) := by
          simpa only [expKorobovUnivariateWeight_inv_sq hp.ω₀_pos] using
            summable_expKorobovUnivariateWeight_inv_sq hp.ω₀_pos hp.ω₀_lt_one (hp.a_pos j.1)
              (hp.b_pos j.1)
        exact hs.of_nonneg_of_le
          (fun _ ↦ by split_ifs <;> simp [(Real.rpow_pos_of_pos hp.ω₀_pos _).le])
          (fun _ ↦ by split_ifs <;> simp [(Real.rpow_pos_of_pos hp.ω₀_pos _).le])
      have hsum_full := summable_expKorobovWeight_inv_sq hp d
      have hsum_split : Summable fun h' : (∀ i : {i : Fin d // i ≠ j}, ℤ) ↦
          ∏ i : {i : Fin d // i ≠ j}, ω₀ ^ (a i.1.1 * |(h' i : ℝ)| ^ (b i.1.1)) := by
        have hcomp := (e.summable_iff.mpr hsum_full).comp_injective
          (fun _ _ h ↦ (Prod.mk.inj h).2 :
            Function.Injective fun h' : (∀ i : {i : Fin d // i ≠ j}, ℤ) ↦ ((0 : ℤ), h'))
        refine hcomp.congr fun h' ↦ ?_
        dsimp [Function.comp]
        rw [expKorobovWeight_inv_sq_eq_prod hp.ω₀_pos, ← Finset.mul_prod_erase Finset.univ _
          (Finset.mem_univ j), he_self 0 h']
        have h0' : ω₀ ^ (a j.1 * |((0 : ℤ) : ℝ)| ^ (b j.1)) = 1 := by
          simp [Real.zero_rpow (hp.b_pos j.1).ne']
        rw [h0', one_mul]
        refine Finset.prod_bij (fun (k : Fin d) (hk : k ∈ Finset.univ.erase j) ↦
          (⟨k, (Finset.mem_erase.mp hk).1⟩ : {i : Fin d // i ≠ j}))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Subtype.ext_iff.mp h)
          (fun i _ ↦ ⟨i.1, Finset.mem_erase.mpr ⟨i.2, Finset.mem_univ _⟩, rfl⟩)
          fun k hk ↦ ?_
        rw [he_ne 0 h' (Finset.mem_erase.mp hk).1]
      have hprod_tsum : (∑' h' : (∀ i : {i : Fin d // i ≠ j}, ℤ),
            ∏ i : {i : Fin d // i ≠ j}, ω₀ ^ (a i.1.1 * |(h' i : ℝ)| ^ (b i.1.1))) ≤
          ∏ k : Fin d, ∑' m : ℤ, ω₀ ^ (a k.1 * |(m : ℝ)| ^ (b k.1)) := by
        have hfull_eq : (∑' h' : (∀ i : {i : Fin d // i ≠ j}, ℤ),
              ∏ i : {i : Fin d // i ≠ j}, ω₀ ^ (a i.1.1 * |(h' i : ℝ)| ^ (b i.1.1))) =
            ∏ k ∈ Finset.univ.erase j, ∑' m : ℤ, ω₀ ^ (a k.1 * |(m : ℝ)| ^ (b k.1)) := by
          have he_tsum := e.tsum_eq fun h ↦ (expKorobovWeight d ω₀ a b h ^ 2)⁻¹
          rw [tsum_expKorobovWeight_inv_sq hp d, ← Finset.mul_prod_erase Finset.univ _
            (Finset.mem_univ j)] at he_tsum
          have h0_sum : Summable fun m : ℤ ↦ ω₀ ^ (a j.1 * |(m : ℝ)| ^ (b j.1)) := by
            simpa only [expKorobovUnivariateWeight_inv_sq hp.ω₀_pos] using
              summable_expKorobovUnivariateWeight_inv_sq hp.ω₀_pos hp.ω₀_lt_one (hp.a_pos j.1)
                (hp.b_pos j.1)
          have h0_pos : 0 < ∑' m : ℤ, ω₀ ^ (a j.1 * |(m : ℝ)| ^ (b j.1)) := by
            have h1 := one_add_two_rpow_le_tsum hp.ω₀_pos hp.ω₀_lt_one (hp.a_pos j.1) (hp.b_pos j.1)
            have h2 := Real.rpow_pos_of_pos hp.ω₀_pos (a j.1)
            linarith
          have hmul_eq : (∑' p : ℤ × (∀ i : {i : Fin d // i ≠ j}, ℤ),
                (expKorobovWeight d ω₀ a b (e p) ^ 2)⁻¹) =
              (∑' m : ℤ, ω₀ ^ (a j.1 * |(m : ℝ)| ^ (b j.1))) *
                (∑' h' : (∀ i : {i : Fin d // i ≠ j}, ℤ),
                  ∏ i : {i : Fin d // i ≠ j}, ω₀ ^ (a i.1.1 * |(h' i : ℝ)| ^ (b i.1.1))) := by
            have hfac_full : ∀ p : ℤ × (∀ i : {i : Fin d // i ≠ j}, ℤ),
                (expKorobovWeight d ω₀ a b (e p) ^ 2)⁻¹ =
                  (ω₀ ^ (a j.1 * |(p.1 : ℝ)| ^ (b j.1))) *
                    ∏ i : {i : Fin d // i ≠ j}, ω₀ ^ (a i.1.1 * |(p.2 i : ℝ)| ^ (b i.1.1)) := by
              intro ⟨m, h'⟩
              rw [expKorobovWeight_inv_sq_eq_prod hp.ω₀_pos, ← Finset.mul_prod_erase Finset.univ _
                (Finset.mem_univ j), he_self m h']
              congr 1
              refine Finset.prod_bij (fun (k : Fin d) (hk : k ∈ Finset.univ.erase j) ↦
                (⟨k, (Finset.mem_erase.mp hk).1⟩ : {i : Fin d // i ≠ j}))
                (fun _ _ ↦ Finset.mem_univ _)
                (fun _ _ _ _ h ↦ Subtype.ext_iff.mp h)
                (fun i _ ↦ ⟨i.1, Finset.mem_erase.mpr ⟨i.2, Finset.mem_univ _⟩, rfl⟩)
                fun k hk ↦ ?_
              rw [he_ne m h' (Finset.mem_erase.mp hk).1]
            rw [tsum_congr hfac_full]
            exact (h0_sum.tsum_mul_tsum hsum_split
              ((e.summable_iff.mpr hsum_full).congr hfac_full)).symm
          rw [hmul_eq] at he_tsum
          exact mul_left_cancel₀ h0_pos.ne' he_tsum
        rw [hfull_eq, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        have hj_ge1 : 1 ≤ ∑' m : ℤ, ω₀ ^ (a j.1 * |(m : ℝ)| ^ (b j.1)) := by
          have h1 := one_add_two_rpow_le_tsum hp.ω₀_pos hp.ω₀_lt_one (hp.a_pos j.1) (hp.b_pos j.1)
          have h2 := Real.rpow_pos_of_pos hp.ω₀_pos (a j.1)
          linarith
        exact le_mul_of_one_le_left
          (Finset.prod_nonneg fun k _ ↦ tsum_nonneg fun _ ↦ (Real.rpow_pos_of_pos hp.ω₀_pos _).le)
          hj_ge1
      rw [← e.tsum_eq, tsum_congr hfac,
        (hsum1.tsum_mul_tsum hsum_split ((e.summable_iff.mpr (hterm_sum j)).congr hfac)).symm,
        mul_comm]
      exact mul_le_mul hprod_tsum (huniv_tail j)
        (tsum_nonneg fun _ ↦ by split_ifs <;> simp [(Real.rpow_pos_of_pos hp.ω₀_pos _).le])
        (Finset.prod_nonneg fun k _ ↦ tsum_nonneg fun _ ↦ (Real.rpow_pos_of_pos hp.ω₀_pos _).le)
    calc (∑' h : Fin d → ℤ, if h ∉ B then (ω h ^ 2)⁻¹ else 0)
        ≤ ∑' h : Fin d → ℤ, ∑ j : Fin d, term j h :=
          htail_sum.tsum_le_tsum hpt (summable_sum fun j _ ↦ hterm_sum j)
      _ = ∑ j : Fin d, ∑' h : Fin d → ℤ, term j h :=
          Summable.tsum_finsetSum fun j _ ↦ hterm_sum j
      _ ≤ ∑ j : Fin d, (∏ k : Fin d, ∑' m : ℤ, ω₀ ^ (a k.1 * |(m : ℝ)| ^ (b k.1))) *
            (2 * (1 + tailGeomConst ω₀ (a 0 / 2) b_star) *
              ω₀ ^ ((a j.1 / 2) * (M j + 1 : ℝ) ^ (b j.1))) :=
          Finset.sum_le_sum fun j _ ↦ hcoord_bound j
      _ = (∏ k : Fin d, ∑' m : ℤ, ω₀ ^ (a k.1 * |(m : ℝ)| ^ (b k.1))) *
            (∑ j : Fin d, 2 * (1 + tailGeomConst ω₀ (a 0 / 2) b_star) *
              ω₀ ^ ((a j.1 / 2) * (M j + 1 : ℝ) ^ (b j.1))) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (ε * criVal star e₀) ^ 2 := htail
  have hcomp_le : expKorobovWorstAll ω₀ a b star d ε ≤ B.card :=
    infoComplexity_le_of_err_le herr_B
  rw [hB_card] at hcomp_le
  exact hcomp_le

end ExpKorobovBounds

end Papers.arxiv_2304_14748

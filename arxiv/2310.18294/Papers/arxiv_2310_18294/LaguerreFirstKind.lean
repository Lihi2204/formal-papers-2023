module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amílcar Branquinho, Juan EF Díaz, Ana
   Foulquié Moreno, Manuel Mañas, "Hypergeometric Expressions for Type I Jacobi-Pi\~neiro
   Orthogonal Polynomials with Arbitrary Number of Weights", arXiv:2310.18294,
   https://arxiv.org/abs/2310.18294, DOI: https://doi.org/10.1090/bproc/225. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_18294.Asymptotics
public import Papers.arxiv_2310_18294.JacobiPineiro

/-!
# Type I Laguerre of the First Kind Multiple Orthogonal Polynomials

Rescaled Jacobi--Piñeiro orthogonality sum identity on `[0, β)` and `[0, ∞)`, Lebesgue Dominated
Convergence limit proof of continuous type I multiple orthogonality for the explicit `_pF_p`
hypergeometric Laguerre of the first kind polynomial family (`laguerreITypeIPoly`), combined
Theorem 3 bundling orthogonality, explicit evaluation, and the Jacobi--Piñeiro scaling limit,
two-weight (`p = 2`) specialization, and concrete `p = 3` non-vacuity witness, proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2310_18294.sum_div_pow_mul_integral_jacobiPineiro_eq`,
  `Papers.arxiv_2310_18294.sum_div_pow_mul_intervalIntegral_jacobiPineiro_eq`:
  rescaled Jacobi--Piñeiro orthogonality sum identities on `[0, ∞)` and `(0 : ℝ)..β` for
  `1 ≤ β` and `j < multiIndexNorm n`.
* `Papers.arxiv_2310_18294.isTypeIOrthogonal_laguerreITypeIPoly_general`,
  `Papers.arxiv_2310_18294.isTypeIOrthogonal_laguerreITypeIPoly`:
  continuous type I multiple orthogonality of `laguerreITypeIPoly` with respect to
  `laguerreIWeight` on `[0, ∞)` for general `n : Fin p → ℕ` and for `p ≥ 2` with positive
  multi-indices.
* `Papers.arxiv_2310_18294.laguerreI_typeI_theorem`:
  Theorem 3 bundling type I orthogonality, explicit `_pF_p`
  hypergeometric evaluation, and the `β → ∞` limit derivation from
  Jacobi--Piñeiro.
* `Papers.arxiv_2310_18294.tendsto_jacobiPineiro_to_laguerreI_fin_two`,
  `Papers.arxiv_2310_18294.laguerreITypeIPoly_fin_two_eval`,
  `Papers.arxiv_2310_18294.isTypeIOrthogonal_laguerreI_witness_fin_three`:
  classical two-weight (`p = 2`) limit and `₂F₂` hypergeometric expression, together with a
  concrete `p = 3` intended-domain non-vacuity witness.

## Source correspondence

Source file: `main.tex` (`arXiv:2310.18294`):

* Two-weight (`p = 2`) limit and `₂F₂` expression (Section 3, lines 690–702):
  `Papers.arxiv_2310_18294.tendsto_jacobiPineiro_to_laguerreI_fin_two`,
  `Papers.arxiv_2310_18294.laguerreITypeIPoly_fin_two_eval`.
* `\label{LaguerreITypeITheorem}`, and
  `\label{LaguerreITypeIasLimitJPTypeI}` (Section 3, lines 705–722):
  `Papers.arxiv_2310_18294.isTypeIOrthogonal_laguerreITypeIPoly_general`,
  `Papers.arxiv_2310_18294.isTypeIOrthogonal_laguerreITypeIPoly`,
  `Papers.arxiv_2310_18294.laguerreI_typeI_theorem`.
* Rescaled Jacobi--Piñeiro sum identity and Dominated Convergence proof (Section 3, lines
  725–773):
  `Papers.arxiv_2310_18294.sum_div_pow_mul_integral_jacobiPineiro_eq`,
  `Papers.arxiv_2310_18294.sum_div_pow_mul_intervalIntegral_jacobiPineiro_eq`,
  `Papers.arxiv_2310_18294.isTypeIOrthogonal_laguerreITypeIPoly_general`,
  `Papers.arxiv_2310_18294.isTypeIOrthogonal_laguerreITypeIPoly`.

## Formalization Notes

* Proof of Theorem 3 (`\label{LaguerreITypeITheorem}`, Section 3, lines 745–758): the claimed
  `β > 0`-uniform coefficient domination by `laguerreITypeIPoly` fails for all `β > 0` and
  diverges as `β → 0⁺` (`rescaledJacobiPineiroPoly_errata_counterexample_small_beta`); the
  formalization restricts to `β ≥ 1` via `exists_poly_majorant_rescaledJacobiPineiroPoly` in
  `Papers.arxiv_2310_18294.Asymptotics`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2310_18294

open Filter Finset MeasureTheory Polynomial
open scoped Nat

/-! ### 1. Rescaled Jacobi--Piñeiro Orthogonality Sum Identity -/

private lemma sum_div_pow_mul_integral_jacobiPineiro_of_orth {p : ℕ}
    {α : Fin p → ℝ} (hα : IsATParams α) {β : ℝ} (hβ : 0 < β)
    {n : Fin p → ℕ} {j : ℕ} (hj : j < multiIndexNorm n)
    (hJP : IsTypeIOrthogonal (jacobiPineiroWeight α) (jacobiPineiroMeasure β)
      (Set.Icc (0 : ℝ) 1) n (jacobiPineiroTypeIPoly α β n)) :
    ∑ i : Fin p,
        jacobiPineiroIntegralPrefactor α n i j β *
          ∫ x in Set.Ici (0 : ℝ),
            x ^ j * (rescaledJacobiPineiroPoly α β n i).eval x * x ^ (α i) *
              Set.indicator (Set.Ico (0 : ℝ) β) (fun y ↦ (1 - y / β) ^ β) x =
      if j + 1 = multiIndexNorm n then 1 else 0 := by
  have hconv :
      (∑ i : Fin p,
          jacobiPineiroIntegralPrefactor α n i j β *
            ∫ x in Set.Ici (0 : ℝ),
              x ^ j * (rescaledJacobiPineiroPoly α β n i).eval x * x ^ (α i) *
                Set.indicator (Set.Ico (0 : ℝ) β) (fun y ↦ (1 - y / β) ^ β) x) =
        (1 / β ^ (multiIndexNorm n - 1 - j)) *
          ∑ i : Fin p,
            ∫ y in Set.Icc (0 : ℝ) 1,
              y ^ j * (jacobiPineiroTypeIPoly α β n i).eval y * jacobiPineiroWeight α i y
                ∂(jacobiPineiroMeasure β) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (div_pow_mul_integral_jacobiPineiro_eq hα.neg_one_lt hβ n i j).symm
  have hJP_eq := (isTypeIOrthogonal_iff.mp hJP).2.2 j hj
  rw [hconv, hJP_eq]
  split_ifs with htop
  · have hexp : multiIndexNorm n - 1 - j = 0 := by omega
    rw [hexp, pow_zero, div_one, mul_one]
  · rw [mul_zero]

/-- Rescaled Jacobi--Piñeiro orthogonality sum identity on `[0, ∞)` with truncated exponential
kernel `Set.indicator (Set.Ico 0 β) (fun y ↦ (1 - y / β) ^ β)` for `1 ≤ β` and
`j < multiIndexNorm n`. -/
theorem sum_div_pow_mul_integral_jacobiPineiro_eq {p : ℕ}
    {α : Fin p → ℝ} (hα : IsATParams α) {β : ℝ} (hβ : 1 ≤ β)
    (n : Fin p → ℕ) {j : ℕ} (hj : j < multiIndexNorm n) :
    ∑ i : Fin p,
        jacobiPineiroIntegralPrefactor α n i j β *
          ∫ x in Set.Ici (0 : ℝ),
            x ^ j * (rescaledJacobiPineiroPoly α β n i).eval x * x ^ (α i) *
              Set.indicator (Set.Ico (0 : ℝ) β) (fun y ↦ (1 - y / β) ^ β) x =
      if j + 1 = multiIndexNorm n then 1 else 0 := by
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  have hβ_gt : -1 < β := by linarith
  have hJP := isTypeIOrthogonal_jacobiPineiroTypeIPoly_of_pos_shift hα hβ_gt fun i hni ↦ by
    have hnorm : (1 : ℝ) ≤ (multiIndexNorm n : ℝ) :=
      Nat.one_le_cast.mpr (le_trans hni (le_multiIndexNorm n i))
    linarith [hα.neg_one_lt i]
  exact sum_div_pow_mul_integral_jacobiPineiro_of_orth hα hβ_pos hj hJP

/-- Rescaled Jacobi--Piñeiro orthogonality sum identity written directly as an interval integral
over `(0 : ℝ)..β` for `1 ≤ β` and `j < multiIndexNorm n`. -/
theorem sum_div_pow_mul_intervalIntegral_jacobiPineiro_eq {p : ℕ}
    {α : Fin p → ℝ} (hα : IsATParams α) {β : ℝ} (hβ : 1 ≤ β)
    (n : Fin p → ℕ) {j : ℕ} (hj : j < multiIndexNorm n) :
    ∑ i : Fin p,
        jacobiPineiroIntegralPrefactor α n i j β *
          ∫ x in (0 : ℝ)..β,
            x ^ j * (rescaledJacobiPineiroPoly α β n i).eval x * x ^ (α i) *
              (1 - x / β) ^ β =
      if j + 1 = multiIndexNorm n then 1 else 0 := by
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  rw [← sum_div_pow_mul_integral_jacobiPineiro_eq hα hβ n hj]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  have hmul_ind :
      (fun x : ℝ ↦
          x ^ j * (rescaledJacobiPineiroPoly α β n i).eval x * x ^ (α i) *
            Set.indicator (Set.Ico (0 : ℝ) β) (fun y ↦ (1 - y / β) ^ β) x) =
        Set.indicator (Set.Ico (0 : ℝ) β) fun x ↦
          x ^ j * (rescaledJacobiPineiroPoly α β n i).eval x * x ^ (α i) * (1 - x / β) ^ β := by
    ext x
    by_cases hx : x ∈ Set.Ico (0 : ℝ) β
    · simp [hx]
    · simp [hx]
  rw [hmul_ind, MeasureTheory.setIntegral_indicator measurableSet_Ico,
    Set.inter_eq_right.mpr Set.Ico_subset_Ici_self,
    setIntegral_congr_set Ico_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le hβ_pos.le]

/-! ### 2. Continuous Type I Multiple Orthogonality -/

private lemma tendsto_finset_sum_apply {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) (g : ι → ℝ)
    (hf : ∀ k ∈ s, Filter.Tendsto (f k) Filter.atTop (nhds (g k))) :
    Filter.Tendsto (fun β : ℝ ↦ ∑ k ∈ s, f k β) Filter.atTop (nhds (∑ k ∈ s, g k)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

private lemma isTypeIOrthogonal_laguerreITypeIPoly_of_rescaled_sum {p : ℕ}
    {α : Fin p → ℝ} (hα : IsATParams α) (n : Fin p → ℕ)
    (hsum : ∀ j < multiIndexNorm n, ∀ β : ℝ, 1 ≤ β →
      ∑ i : Fin p,
          jacobiPineiroIntegralPrefactor α n i j β *
            ∫ x in Set.Ici (0 : ℝ),
              x ^ j * (rescaledJacobiPineiroPoly α β n i).eval x * x ^ (α i) *
                Set.indicator (Set.Ico (0 : ℝ) β) (fun y ↦ (1 - y / β) ^ β) x =
        if j + 1 = multiIndexNorm n then 1 else 0) :
    IsTypeIOrthogonal (laguerreIWeight α) volume (Set.Ici (0 : ℝ)) n
      (laguerreITypeIPoly α n) := by
  rw [isTypeIOrthogonal_iff]
  refine ⟨fun i ↦ laguerreITypeIPoly_degree_lt α n i,
    fun i j _ ↦ by
      simp_rw [laguerreIWeight_apply]
      exact integrableOn_laguerreI_poly (hα.neg_one_lt i) j (laguerreITypeIPoly α n i),
    fun j hj ↦ ?_⟩
  have hlim :
      Filter.Tendsto
        (fun β : ℝ ↦
          ∑ i : Fin p,
            (1 / β ^ (multiIndexNorm n - 1 - j)) *
              ∫ y in Set.Icc (0 : ℝ) 1,
                y ^ j * (jacobiPineiroTypeIPoly α β n i).eval y * jacobiPineiroWeight α i y
                  ∂(jacobiPineiroMeasure β))
        Filter.atTop
        (nhds
          (∑ i : Fin p,
            ∫ x in Set.Ici (0 : ℝ),
              x ^ j * (laguerreITypeIPoly α n i).eval x * laguerreIWeight α i x)) :=
    tendsto_finset_sum_apply Finset.univ _ _ fun i _ ↦
      tendsto_div_pow_mul_integral_jacobiPineiro_atTop hα.neg_one_lt i hj
  have hconst :
      Filter.Tendsto
        (fun β : ℝ ↦
          ∑ i : Fin p,
            (1 / β ^ (multiIndexNorm n - 1 - j)) *
              ∫ y in Set.Icc (0 : ℝ) 1,
                y ^ j * (jacobiPineiroTypeIPoly α β n i).eval y * jacobiPineiroWeight α i y
                  ∂(jacobiPineiroMeasure β))
        Filter.atTop
        (nhds (if j + 1 = multiIndexNorm n then (1 : ℝ) else 0)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with β hβ
    have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
    rw [← hsum j hj β hβ]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (div_pow_mul_integral_jacobiPineiro_eq hα.neg_one_lt hβ_pos n i j).symm
  exact tendsto_nhds_unique hlim hconst

/-- General continuous type I multiple orthogonality of `laguerreITypeIPoly` over all
`n : Fin p → ℕ` and arbitrary `p : ℕ` under AT-system parameters `α`. -/
theorem isTypeIOrthogonal_laguerreITypeIPoly_general {p : ℕ}
    {α : Fin p → ℝ} (hα : IsATParams α) (n : Fin p → ℕ) :
    IsTypeIOrthogonal (laguerreIWeight α) volume (Set.Ici (0 : ℝ)) n
      (laguerreITypeIPoly α n) :=
  isTypeIOrthogonal_laguerreITypeIPoly_of_rescaled_sum hα n fun _ hj _ hβ ↦
    sum_div_pow_mul_integral_jacobiPineiro_eq hα hβ n hj

/-- Continuous type I multiple orthogonality of `laguerreITypeIPoly` on `[0, ∞)` for `p ≥ 2`,
AT-system parameters `α`, and positive multi-indices `n`. -/
theorem isTypeIOrthogonal_laguerreITypeIPoly {p : ℕ} (hp : 2 ≤ p)
    {α : Fin p → ℝ} (hα : IsATParams α)
    {n : Fin p → ℕ} (hn : ∀ i : Fin p, 0 < n i) :
    IsTypeIOrthogonal (laguerreIWeight α) volume (Set.Ici (0 : ℝ)) n
      (laguerreITypeIPoly α n) :=
  isTypeIOrthogonal_laguerreITypeIPoly_of_rescaled_sum hα n fun _ hj β hβ ↦
    sum_div_pow_mul_integral_jacobiPineiro_of_orth hα (lt_of_lt_of_le zero_lt_one hβ) hj
      (isTypeIOrthogonal_jacobiPineiroTypeIPoly hp hα (by linarith) hn)

/-- Combined main theorem for type I Laguerre of the first kind multiple orthogonal polynomials,
bundling continuous type I multiple orthogonality on `[0, ∞)`,
the explicit `_pF_p` hypergeometric evaluation, and the `β → ∞` limit
derivation from type I Jacobi--Piñeiro polynomials. -/
theorem laguerreI_typeI_theorem {p : ℕ} (hp : 2 ≤ p)
    {α : Fin p → ℝ} (hα : IsATParams α)
    {n : Fin p → ℕ} (hn : ∀ i : Fin p, 0 < n i) :
    IsTypeIOrthogonal (laguerreIWeight α) volume (Set.Ici (0 : ℝ)) n
        (laguerreITypeIPoly α n) ∧
      (∀ i : Fin p, ∀ x : ℝ,
        (laguerreITypeIPoly α n i).eval x =
          ((-1 : ℝ) ^ (multiIndexNorm n - 1) /
            (((n i - 1)! : ℝ) *
              (∏ k ∈ Finset.univ.erase i, (ascPochhammer ℝ (n k)).eval (α k - α i)) *
              Real.Gamma (α i + 1))) *
            Hypergeometric.generalized (laguerreIUpper α n i) (laguerreILower α i) x) ∧
      (∀ i : Fin p, ∀ x : ℝ,
        Filter.Tendsto (fun β : ℝ ↦
          (Real.Gamma (β + (multiIndexNorm n : ℝ)) /
            ((∏ k : Fin p,
                (ascPochhammer ℝ (n k)).eval (α k + β + (multiIndexNorm n : ℝ))) *
              Real.Gamma (α i + β + (multiIndexNorm n : ℝ)))) *
            (jacobiPineiroTypeIPoly α β n i).eval (x / β))
          Filter.atTop (nhds ((laguerreITypeIPoly α n i).eval x))) :=
  ⟨isTypeIOrthogonal_laguerreITypeIPoly hp hα hn,
    fun i x ↦ laguerreITypeIPoly_eval α (hn i) x,
    fun i x ↦ tendsto_rescaledJacobiPineiro_eval_atTop hα.neg_one_lt n i x⟩

/-! ### 3. Two-Weight (`p = 2`) Specialization and Non-Vacuity Witness -/

/-- Two-weight (`p = 2`) asymptotic scaling limit deriving type I Laguerre of the first kind
polynomials from type I Jacobi--Piñeiro polynomials as `β → ∞`. -/
theorem tendsto_jacobiPineiro_to_laguerreI_fin_two {α : Fin 2 → ℝ}
    (hα : ∀ k : Fin 2, -1 < α k) (n : Fin 2 → ℕ) (i : Fin 2) (x : ℝ) :
    Filter.Tendsto (fun β : ℝ ↦
      (Real.Gamma (β + ((n 0 + n 1 : ℕ) : ℝ)) /
        (((ascPochhammer ℝ (n 0)).eval (α 0 + β + ((n 0 + n 1 : ℕ) : ℝ)) *
            (ascPochhammer ℝ (n 1)).eval (α 1 + β + ((n 0 + n 1 : ℕ) : ℝ))) *
          Real.Gamma (α i + β + ((n 0 + n 1 : ℕ) : ℝ)))) *
        (jacobiPineiroTypeIPoly α β n i).eval (x / β))
      Filter.atTop (nhds ((laguerreITypeIPoly α n i).eval x)) := by
  have h := tendsto_rescaledJacobiPineiro_eval_atTop hα n i x
  simp_rw [multiIndexNorm_def, Fin.sum_univ_two, Fin.prod_univ_two] at h
  exact h

/-- Classical `₂F₂` hypergeometric expression for two-weight (`p = 2`) type I Laguerre of the
first kind multiple orthogonal polynomials. -/
theorem laguerreITypeIPoly_fin_two_eval (α : Fin 2 → ℝ) {n : Fin 2 → ℕ} {i : Fin 2}
    (hni : 1 ≤ n i) (x : ℝ) :
    (laguerreITypeIPoly α n i).eval x =
      ((-1 : ℝ) ^ (n 0 + n 1 - 1) /
        (((n i - 1)! : ℝ) *
          (ascPochhammer ℝ (jacobiPineiroPartnerIndex n i)).eval
            (jacobiPineiroPartnerParam α i - α i) *
          Real.Gamma (α i + 1))) *
        Hypergeometric.generalized
          ![-(n i : ℝ) + 1,
            α i - jacobiPineiroPartnerParam α i - (jacobiPineiroPartnerIndex n i : ℝ) + 1]
          ![α i + 1, α i - jacobiPineiroPartnerParam α i + 1] x := by
  rw [laguerreITypeIPoly_eval α hni x, multiIndexNorm_def, Fin.sum_univ_two]
  let partner : Fin 2 := if i = 0 then 1 else 0
  have hrem : removeIndex i (0 : Fin 1) = partner := by
    fin_cases i <;> { apply Fin.ext; rw [removeIndex_val]; decide }
  have her : (Finset.univ : Finset (Fin 2)).erase i = {partner} := by
    fin_cases i <;> decide
  have hp_α : jacobiPineiroPartnerParam α i = α partner := by
    rw [jacobiPineiroPartnerParam_def]
    dsimp only [partner]
    split_ifs <;> rfl
  have hp_n : jacobiPineiroPartnerIndex n i = n partner := by
    rw [jacobiPineiroPartnerIndex_def]
    dsimp only [partner]
    split_ifs <;> rfl
  have hup : laguerreIUpper α n i =
      ![-(n i : ℝ) + 1, α i - α partner - (n partner : ℝ) + 1] := by
    funext k
    fin_cases k <;> dsimp only [Fin.zero_eta, Fin.mk_one]
    · simp
    · change laguerreIUpper α n i (0 : Fin 1).succ = _
      rw [laguerreIUpper_succ, hrem]
      dsimp
      ring
  have hlow : laguerreILower α i = ![α i + 1, α i - α partner + 1] := by
    funext k
    fin_cases k <;> dsimp only [Fin.zero_eta, Fin.mk_one]
    · simp
    · change laguerreILower α i (0 : Fin 1).succ = _
      rw [laguerreILower_succ, hrem]
      dsimp
      ring
  rw [her, Finset.prod_singleton, hp_α, hp_n, hup, hlow]

/-- Concrete intended-domain non-vacuity witness for `p = 3` weights:
`α = (0, 1/3, 2/3)` and multi-index `n = (2, 1, 2)`. -/
theorem isTypeIOrthogonal_laguerreI_witness_fin_three :
    IsTypeIOrthogonal (laguerreIWeight ![0, (1 : ℝ) / 3, 2 / 3]) volume (Set.Ici (0 : ℝ))
      ![2, 1, 2] (laguerreITypeIPoly ![0, (1 : ℝ) / 3, 2 / 3] ![2, 1, 2]) := by
  refine isTypeIOrthogonal_laguerreITypeIPoly (by decide) isATParams_witness_fin_three
    fun i ↦ ?_
  fin_cases i <;> decide

end Papers.arxiv_2310_18294

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Casini, Rouven Frassek, Cristian
   Giardinà, "Duality for the multispecies stirring process with open boundaries",
   arXiv:2312.15532 (v1), https://arxiv.org/abs/2312.15532. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Mathlib.Data.Nat.Choose.Multinomial
public import Papers.arxiv_2312_15532.DualStateSpace
public import Papers.arxiv_2312_15532.MarkovErgodicity
import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Instantaneous Thermalization Limit and Absorbing Duality

Formalizes the thermalization measure $\mu_{TH}(r \mid \epsilon)$, the boundary-driven thermalized
multispecies stirring process generator $\mathcal{L}^{TH}$, the absorbing dual thermalized
generator $\widetilde{\mathcal{L}}^{TH}$, and absorbing duality (Section 5.2, Proposition 1, and
Appendix C) of Francesco Casini, Rouven Frassek, and Cristian Giardinà, *Duality for the
multispecies stirring process with open boundaries* (`arXiv:2312.15532v1`), under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2312_15532.bondSumOccupation`, `Papers.arxiv_2312_15532.bondSubOccupation`,
  `Papers.arxiv_2312_15532.thermalizationPMF`,
  `Papers.arxiv_2312_15532.sum_multinomial_mul_sub_eq_multinomial`,
  `Papers.arxiv_2312_15532.isProbDist_thermalizationPMF`,
  `Papers.arxiv_2312_15532.thermalizationPMF_eq_cond_siteMultinomialPMF`.
- `Papers.arxiv_2312_15532.replaceBondSites`,
  `Papers.arxiv_2312_15532.thermalizedGeneratorLinear`,
  `Papers.arxiv_2312_15532.thermalizedGeneratorMatrix`,
  `Papers.arxiv_2312_15532.isMarkovGenerator_thermalizedGeneratorMatrix`.
- `Papers.arxiv_2312_15532.dualThermalizedAbsorbLeft`,
  `Papers.arxiv_2312_15532.dualThermalizedAbsorbRight`,
  `Papers.arxiv_2312_15532.dualThermalizedGeneratorLinear`,
  `Papers.arxiv_2312_15532.prop_thermalized_duality_generator`.
- `Papers.arxiv_2312_15532.dualThermalizedSectorMatrix`,
  `Papers.arxiv_2312_15532.isMarkovGenerator_dualThermalizedSectorMatrix`,
  `Papers.arxiv_2312_15532.isDualOperator_thermalizedGeneratorMatrix`,
  `Papers.arxiv_2312_15532.isExpectationDual_exp_thermalizedGeneratorMatrix`.

## Source correspondence

- Section 5.2: `\eqref{thermalizedGenerator}`,
  `\eqref{bulkThermalized}`, `\eqref{boundaryThermalized}`, Proposition 1.
- Appendix C: `\eqref{bulkDualityTH}`,
  `\eqref{boundaryDualityTH}`, `\eqref{ProvaBordoTH}`, `\eqref{pezzo1}`, `\eqref{pezzo2}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_15532

open Finset BigOperators Matrix ProbabilityTheory

private lemma ite_true {α : Type*} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := ite_eq_left_of_eq_true _ _ (eq_true h)

private lemma ite_false {α : Type*} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := ite_eq_right_of_eq_false _ _ (eq_false h)

private lemma dite_true {α : Type*} {c : Prop} [Decidable c] {t : c → α} {e : ¬ c → α} (h : c) :
    dite c t e = t h := dite_eq_left_of_eq_true (eq_true h)

private lemma dite_false {α : Type*} {c : Prop} [Decidable c] {t : c → α} {e : ¬ c → α} (h : ¬ c) :
    dite c t e = e h := dite_eq_right_of_eq_false (eq_false h)

/-! ### 1. Thermalization measure and multinomial Vandermonde convolution -/

/-- Total occupation vector $\epsilon = n^x + n^y \in \Omega_{2\nu}$ across a pair of sites. -/
def bondSumOccupation {N ν : ℕ} (nx ny : SiteOccupation N ν) : SiteOccupation N (2 * ν) where
  count A := nx A + ny A
  sum_count := by simp [sum_add_distrib, two_mul]

@[simp, grind =] theorem bondSumOccupation_apply {N ν : ℕ} (nx ny : SiteOccupation N ν)
    (A : Fin N) : bondSumOccupation nx ny A = nx A + ny A := by rfl

theorem le_bondSumOccupation {N ν : ℕ} {nx ny r : SiteOccupation N ν}
    (h : ∀ A : Fin N, r A ≤ nx A + ny A) (A : Fin N) : r A ≤ bondSumOccupation nx ny A :=
  (bondSumOccupation_apply nx ny A).symm ▸ h A

/-- Complementary occupation vector $\epsilon - r \in \Omega_\nu$ when $r_A \le \epsilon_A$. -/
def bondSubOccupation {N ν : ℕ} (ε : SiteOccupation N (2 * ν)) (r : SiteOccupation N ν)
    (h : ∀ A : Fin N, r A ≤ ε A) : SiteOccupation N ν where
  count A := ε A - r A
  sum_count := by
    have hadd : ∑ A : Fin N, (ε A - r A + r A) = ∑ A : Fin N, ε A :=
      sum_congr rfl fun A _ ↦ Nat.sub_add_cancel (h A)
    rw [sum_add_distrib, siteOccupation_sum, siteOccupation_sum] at hadd; omega

@[simp, grind =] theorem bondSubOccupation_apply {N ν : ℕ} (ε : SiteOccupation N (2 * ν))
    (r : SiteOccupation N ν) (h : ∀ A : Fin N, r A ≤ ε A) (A : Fin N) :
    bondSubOccupation ε r h A = ε A - r A := by rfl

/-- Multivariate hypergeometric thermalization kernel $\mu_{TH}(r \mid \epsilon)$. -/
noncomputable def thermalizationPMF {N ν : ℕ} (ε : SiteOccupation N (2 * ν))
    (r : SiteOccupation N ν) : ℝ :=
  if ∀ A : Fin N, r A ≤ ε A then ((Nat.multinomial univ r.count : ℝ) *
    (Nat.multinomial univ (fun A ↦ ε A - r A) : ℝ)) / (Nat.multinomial univ ε.count : ℝ) else 0

theorem thermalizationPMF_def {N ν : ℕ} (ε : SiteOccupation N (2 * ν)) :
    thermalizationPMF ε = fun r ↦ if ∀ A : Fin N, r A ≤ ε A then
      ((Nat.multinomial univ r.count : ℝ) *
        (Nat.multinomial univ (fun A ↦ ε A - r A) : ℝ)) / (Nat.multinomial univ ε.count : ℝ)
      else 0 := by rfl

@[grind =] theorem thermalizationPMF_apply {N ν : ℕ} (ε : SiteOccupation N (2 * ν))
    (r : SiteOccupation N ν) : thermalizationPMF ε r = if ∀ A : Fin N, r A ≤ ε A then
      ((Nat.multinomial univ r.count : ℝ) *
        (Nat.multinomial univ (fun A ↦ ε A - r A) : ℝ)) / (Nat.multinomial univ ε.count : ℝ)
      else 0 := by rfl

theorem thermalizationPMF_nonneg {N ν : ℕ} (ε : SiteOccupation N (2 * ν))
    (r : SiteOccupation N ν) : 0 ≤ thermalizationPMF ε r := by
  rw [thermalizationPMF_apply]; split_ifs <;> positivity

private lemma multinomial_univ_succ {N : ℕ} (f : Fin (N + 1) → ℕ) :
    Nat.multinomial univ f = (f 0 + ∑ i : Fin N, f i.succ).choose (f 0) *
      Nat.multinomial univ (fun i : Fin N ↦ f i.succ) := by
  set S : ℕ := ∑ i : Fin N, f i.succ
  apply Nat.eq_of_mul_eq_mul_left (prod_pos fun A (_ : A ∈ univ) ↦ Nat.factorial_pos (f A))
  have lhs_eq : (∏ A : Fin (N + 1), (f A).factorial) * Nat.multinomial univ f =
      (f 0 + S).factorial := by simpa [Fin.sum_univ_succ, S] using Nat.multinomial_spec univ f
  have htail := Nat.multinomial_spec univ (fun i : Fin N ↦ f i.succ)
  have hch := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (f 0) S)
  rw [Nat.add_sub_cancel_left] at hch
  rw [lhs_eq, Fin.prod_univ_succ, ← hch, ← htail]; ring

private def siteOccupationSuccEquiv (N m : ℕ) :
    SiteOccupation (N + 1) m ≃ Σ k : Fin (m + 1), SiteOccupation N (m - k.1) where
  toFun r := ⟨⟨r 0, Nat.lt_succ_of_le (siteOccupation_le r 0)⟩, ⟨fun i ↦ r i.succ, by
    have h := r.sum_count; have h0 := siteOccupation_le r 0
    rw [Fin.sum_univ_succ] at h; dsimp only; omega⟩⟩
  invFun p := ⟨Fin.cons p.1.1 p.2.count, by
    rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ, siteOccupation_sum]; omega⟩
  left_inv r := by ext A; rcases Fin.eq_zero_or_eq_succ A with rfl | ⟨i, rfl⟩ <;> simp
  right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ Sigma.ext rfl (heq_of_eq (by ext; rfl))

/-- Multinomial Vandermonde convolution identity: summing $\binom{m_1}{r} \binom{m_2}{\epsilon - r}$
over $r \in \Omega_{m_1}$ with $r \le \epsilon$ recovers $\binom{m_1 + m_2}{\epsilon}$. -/
theorem sum_multinomial_mul_sub_eq_multinomial {N m₁ m₂ : ℕ} (ε : SiteOccupation N (m₁ + m₂)) :
    (∑ r : SiteOccupation N m₁,
      if ∀ A : Fin N, r A ≤ ε A then
        Nat.multinomial univ r.count * Nat.multinomial univ (fun A ↦ ε A - r A)
      else 0) = Nat.multinomial univ ε.count := by
  induction N generalizing m₁ m₂ with
  | zero =>
    have hε := ε.sum_count; simp only [univ_eq_empty, sum_empty] at hε
    obtain rfl : m₁ = 0 := by omega
    let r₀ : SiteOccupation 0 0 := ⟨Fin.elim0, by simp⟩
    rw [sum_eq_single r₀ (fun r _ hr ↦ absurd (by ext A; exact Fin.elim0 A) hr)
      (fun h ↦ absurd (mem_univ r₀) h)]; simp
  | succ N ih =>
    let e := (siteOccupationSuccEquiv N m₁).symm
    rw [← Equiv.sum_comp e, Fintype.sum_sigma]
    have hε0 : ε 0 + ∑ i : Fin N, ε i.succ = m₁ + m₂ := by
      simpa [Fin.sum_univ_succ] using ε.sum_count
    have hstep : ∀ k : Fin (m₁ + 1),
        (∑ r' : SiteOccupation N (m₁ - k.1),
          if ∀ A : Fin (N + 1), e ⟨k, r'⟩ A ≤ ε A then
            Nat.multinomial univ (e ⟨k, r'⟩).count *
              Nat.multinomial univ (fun A ↦ ε A - e ⟨k, r'⟩ A)
          else 0) =
        if k.1 ≤ ε 0 then
          m₁.choose k.1 * m₂.choose (ε 0 - k.1) * Nat.multinomial univ (fun i : Fin N ↦ ε i.succ)
        else 0 := by
      rintro ⟨k, hk⟩
      by_cases hk0 : k ≤ ε 0
      · rw [ite_true hk0]
        by_cases hk₂ : ε 0 - k ≤ m₂
        · let ε' : SiteOccupation N ((m₁ - k) + (m₂ - (ε 0 - k))) := ⟨fun i ↦ ε i.succ, by omega⟩
          have hterm : ∀ r' : SiteOccupation N (m₁ - k),
              (if ∀ A : Fin (N + 1), e ⟨⟨k, hk⟩, r'⟩ A ≤ ε A then
                Nat.multinomial univ (e ⟨⟨k, hk⟩, r'⟩).count *
                  Nat.multinomial univ (fun A ↦ ε A - e ⟨⟨k, hk⟩, r'⟩ A)
              else 0) = (m₁.choose k * m₂.choose (ε 0 - k)) *
                if ∀ i : Fin N, r' i ≤ ε' i then
                  Nat.multinomial univ r'.count * Nat.multinomial univ (fun i ↦ ε' i - r' i)
                else 0 := fun r' ↦ by
            have hcond : (∀ A : Fin (N + 1), e ⟨⟨k, hk⟩, r'⟩ A ≤ ε A) ↔
                ∀ i : Fin N, r' i ≤ ε' i := by
              rw [Fin.forall_fin_succ]; simp [e, siteOccupationSuccEquiv, hk0, ε']
            by_cases hr' : ∀ i : Fin N, r' i ≤ ε' i
            · rw [ite_true (hcond.mpr hr'), ite_true hr', multinomial_univ_succ,
                multinomial_univ_succ]
              simp only [e, siteOccupationSuccEquiv, Equiv.coe_fn_symm_mk, Fin.cons_zero,
                Fin.cons_succ]
              have hs₁ : k + ∑ i : Fin N, r' i = m₁ := by rw [siteOccupation_sum]; omega
              have hsub : ∑ i : Fin N, (ε i.succ - r' i + r' i) = ∑ i : Fin N, ε i.succ :=
                sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hr' i)
              rw [sum_add_distrib, siteOccupation_sum] at hsub
              rw [hs₁, show (ε 0 - k) + ∑ i : Fin N, (ε i.succ - r' i) = m₂ by omega]; ring
            · rw [ite_false (hr' ∘ hcond.mp), ite_false hr', mul_zero]
          simp_rw [hterm, ← mul_sum, ih ε']; rfl
        · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hk₂), mul_zero, zero_mul]
          refine sum_eq_zero fun r' _ ↦ ite_false fun hall ↦ ?_
          have hle_sum : ∑ i : Fin N, r' i ≤ ∑ i : Fin N, ε i.succ :=
            sum_le_sum fun i _ ↦ by simpa [e, siteOccupationSuccEquiv] using hall i.succ
          rw [siteOccupation_sum] at hle_sum; dsimp only at hle_sum; omega
      · rw [ite_false hk0]
        exact sum_eq_zero fun _ _ ↦ ite_false fun hall ↦
          hk0 (by simpa [e, siteOccupationSuccEquiv] using hall 0)
    simp_rw [hstep]; rw [multinomial_univ_succ ε.count, hε0]
    have hvand : (∑ k : Fin (m₁ + 1),
        if k.1 ≤ ε 0 then m₁.choose k.1 * m₂.choose (ε 0 - k.1) else 0) =
        (m₁ + m₂).choose (ε 0) := by
      rw [Fin.sum_univ_eq_sum_range
          (fun j : ℕ ↦ if j ≤ ε 0 then m₁.choose j * m₂.choose (ε 0 - j) else 0) (m₁ + 1),
        Nat.add_choose_eq, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      by_cases hle : m₁ ≤ ε 0
      · rw [← sum_subset (range_mono (Nat.succ_le_succ hle))]
        · exact sum_congr rfl fun j hj ↦
            by simp [Nat.lt_succ_iff.mp (mem_range.mp (range_mono (Nat.succ_le_succ hle) hj))]
        · intro j _ hj₂; rw [mem_range, not_lt, Nat.succ_le_iff] at hj₂
          rw [Nat.choose_eq_zero_of_lt hj₂, zero_mul]
      · rw [← sum_subset (range_mono (Nat.succ_le_succ (not_le.mp hle).le))]
        · exact sum_congr rfl fun j hj ↦ by simp [Nat.lt_succ_iff.mp (mem_range.mp hj)]
        · intro j _ hj₂; rw [mem_range, not_lt, Nat.succ_le_iff] at hj₂
          exact ite_false (not_le_of_gt hj₂)
    rw [← hvand, sum_mul]; exact sum_congr rfl fun _ _ ↦ by split_ifs <;> ring

/-- The thermalization kernel `thermalizationPMF ε` sums to $1$ over `SiteOccupation N ν`. -/
theorem sum_thermalizationPMF_eq_one {N ν : ℕ} (ε : SiteOccupation N (2 * ν)) :
    ∑ r : SiteOccupation N ν, thermalizationPMF ε r = 1 := by
  let ε' : SiteOccupation N (ν + ν) := ⟨ε.count, by simp [two_mul]⟩
  have hconv := congrArg (Nat.cast (R := ℝ)) (sum_multinomial_mul_sub_eq_multinomial ε')
  push_cast at hconv
  have hpos : (Nat.multinomial univ ε.count : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.multinomial_pos univ ε.count).ne'
  have hrew : (∑ r : SiteOccupation N ν, thermalizationPMF ε r) =
      (∑ r : SiteOccupation N ν,
        if ∀ A : Fin N, r A ≤ ε' A then
          (Nat.multinomial univ r.count : ℝ) * (Nat.multinomial univ (fun A ↦ ε' A - r A) : ℝ)
        else 0) / (Nat.multinomial univ ε.count : ℝ) := by
    rw [sum_div]; refine sum_congr rfl fun r _ ↦ ?_
    rw [thermalizationPMF_apply]; split_ifs <;> simp [ε']
  rw [hrew, hconv]; exact div_self hpos

/-- `thermalizationPMF ε` is a probability distribution on `SiteOccupation N ν`. -/
theorem isProbDist_thermalizationPMF {N ν : ℕ} (ε : SiteOccupation N (2 * ν)) :
    IsProbDist (thermalizationPMF ε) :=
  isProbDist_iff.mpr ⟨thermalizationPMF_nonneg ε, sum_thermalizationPMF_eq_one ε⟩

private lemma siteMultinomialPMF_mul_bondSub {N ν : ℕ} (ρ : Fin N → ℝ)
    (ε : SiteOccupation N (2 * ν)) (r : SiteOccupation N ν) (hle : ∀ A : Fin N, r A ≤ ε A) :
    siteMultinomialPMF ν ρ r * siteMultinomialPMF ν ρ (bondSubOccupation ε r hle) =
      ((Nat.multinomial univ r.count : ℝ) * (Nat.multinomial univ (fun A ↦ ε A - r A) : ℝ)) *
        ∏ A : Fin N, ρ A ^ ε A := by
  calc siteMultinomialPMF ν ρ r * siteMultinomialPMF ν ρ (bondSubOccupation ε r hle)
    _ = ((Nat.multinomial univ r.count : ℝ) *
          (Nat.multinomial univ (bondSubOccupation ε r hle).count : ℝ)) *
          ((∏ A : Fin N, ρ A ^ r A) * ∏ A : Fin N, ρ A ^ bondSubOccupation ε r hle A) := by
        rw [siteMultinomialPMF_def, siteMultinomialPMF_def]; ring
    _ = _ := by
        congr 1; rw [← prod_mul_distrib]
        exact prod_congr rfl fun A _ ↦ by
          rw [bondSubOccupation_apply, ← pow_add, Nat.add_sub_of_le (hle A)]

private lemma sum_snd_bondSum_siteMultinomialPMF {N ν : ℕ} (ρ : Fin N → ℝ)
    (ε : SiteOccupation N (2 * ν)) (r : SiteOccupation N ν) :
    (∑ ny : SiteOccupation N ν,
      if bondSumOccupation r ny = ε then
        siteMultinomialPMF ν ρ r * siteMultinomialPMF ν ρ ny
      else 0) =
    if ∀ A : Fin N, r A ≤ ε A then
      ((Nat.multinomial univ r.count : ℝ) * (Nat.multinomial univ (fun A ↦ ε A - r A) : ℝ)) *
        ∏ A : Fin N, ρ A ^ ε A
    else 0 := by
  by_cases hle : ∀ A : Fin N, r A ≤ ε A
  · rw [ite_true hle, sum_eq_single (bondSubOccupation ε r hle)]
    · rw [ite_true (by ext A; simp [Nat.add_sub_of_le (hle A)]), siteMultinomialPMF_mul_bondSub]
    · intro ny _ hne; refine ite_false fun hEq ↦ hne ?_
      ext A; have hA := congrArg (· A) hEq
      simp only [bondSumOccupation_apply, bondSubOccupation_apply] at hA ⊢; omega
    · exact fun hm ↦ (hm (mem_univ _)).elim
  · rw [ite_false hle]; refine sum_eq_zero fun ny _ ↦ ite_false fun hEq ↦ hle fun A ↦ ?_
    have hA := congrArg (· A) hEq; simp only [bondSumOccupation_apply] at hA; omega

/-- Convolution of two single-site multinomial weights over pairs summing to `ε` equals
`siteMultinomialPMF (2 * ν) ρ ε`. -/
theorem sum_bondSumOccupation_siteMultinomialPMF {N ν : ℕ} (ρ : Fin N → ℝ)
    (ε : SiteOccupation N (2 * ν)) :
    (∑ p : SiteOccupation N ν × SiteOccupation N ν,
      if bondSumOccupation p.1 p.2 = ε then
        siteMultinomialPMF ν ρ p.1 * siteMultinomialPMF ν ρ p.2
      else 0) = siteMultinomialPMF (2 * ν) ρ ε := by
  rw [Fintype.sum_prod_type]; simp_rw [sum_snd_bondSum_siteMultinomialPMF]
  let ε' : SiteOccupation N (ν + ν) := ⟨ε.count, by simp [two_mul]⟩
  have hconv := congrArg (Nat.cast (R := ℝ)) (sum_multinomial_mul_sub_eq_multinomial ε')
  push_cast at hconv
  have hpull : (∑ x : SiteOccupation N ν,
      if ∀ A : Fin N, x A ≤ ε A then
        ((Nat.multinomial univ x.count : ℝ) * (Nat.multinomial univ (fun A ↦ ε A - x A) : ℝ)) *
          ∏ A : Fin N, ρ A ^ ε A
      else 0) =
      (∑ x : SiteOccupation N ν,
        if ∀ A : Fin N, x A ≤ ε' A then
          (Nat.multinomial univ x.count : ℝ) * (Nat.multinomial univ (fun A ↦ ε' A - x A) : ℝ)
        else 0) * ∏ A : Fin N, ρ A ^ ε A := by
    rw [sum_mul]; exact sum_congr rfl fun x _ ↦ by split_ifs <;> simp [ε']
  rw [hpull, hconv, siteMultinomialPMF_def]

/-- Conditioning `(nx, ny) ~ siteMultinomialPMF ν ρ × siteMultinomialPMF ν ρ` on
`bondSumOccupation nx ny = ε` yields `thermalizationPMF ε r`, independent of `ρ > 0`. -/
theorem thermalizationPMF_eq_cond_siteMultinomialPMF {N ν : ℕ} {ρ : Fin N → ℝ}
    (hρ : ∀ A : Fin N, 0 < ρ A) (ε : SiteOccupation N (2 * ν)) (r : SiteOccupation N ν) :
    (∑ p : SiteOccupation N ν × SiteOccupation N ν,
      if p.1 = r ∧ bondSumOccupation p.1 p.2 = ε then
        siteMultinomialPMF ν ρ p.1 * siteMultinomialPMF ν ρ p.2
      else 0) /
    (∑ p : SiteOccupation N ν × SiteOccupation N ν,
      if bondSumOccupation p.1 p.2 = ε then
        siteMultinomialPMF ν ρ p.1 * siteMultinomialPMF ν ρ p.2
      else 0) = thermalizationPMF ε r := by
  rw [sum_bondSumOccupation_siteMultinomialPMF, Fintype.sum_prod_type]
  have hnum : (∑ nx : SiteOccupation N ν, ∑ ny : SiteOccupation N ν,
      if nx = r ∧ bondSumOccupation nx ny = ε then
        siteMultinomialPMF ν ρ nx * siteMultinomialPMF ν ρ ny
      else 0) = ∑ ny : SiteOccupation N ν,
        if bondSumOccupation r ny = ε then
          siteMultinomialPMF ν ρ r * siteMultinomialPMF ν ρ ny
        else 0 := by
    rw [sum_eq_single r]
    · simp
    · intro nx _ hne; exact sum_eq_zero fun _ _ ↦ ite_false fun ⟨h1, _⟩ ↦ hne h1
    · exact fun hm ↦ (hm (mem_univ r)).elim
  rw [hnum, sum_snd_bondSum_siteMultinomialPMF, siteMultinomialPMF_def, thermalizationPMF_apply]
  have hprod : (∏ A : Fin N, ρ A ^ ε A) ≠ 0 := (prod_pos fun A _ ↦ pow_pos (hρ A) _).ne'
  split_ifs with hle
  · exact mul_div_mul_right _ _ hprod
  · exact zero_div _

/-! ### 2. Thermalized multispecies stirring process generator $\mathcal{L}^{TH}$ -/

/-- Configuration redistributing bond `(x, y)` into `r` at `x` and `(n x + n y) - r` at `y`. -/
def replaceBondSites {L N ν : ℕ} (n : StirringConfig (Fin L) N ν) (x y : Fin L)
    (r : SiteOccupation N ν) (h : ∀ A : Fin N, r A ≤ n x A + n y A) : StirringConfig (Fin L) N ν :=
  if x = y then n else Function.update (Function.update n x r) y
    (bondSubOccupation (bondSumOccupation (n x) (n y)) r (le_bondSumOccupation h))

@[simp] theorem replaceBondSites_self_vertex {L N ν : ℕ} (n : StirringConfig (Fin L) N ν)
    (x : Fin L) (r : SiteOccupation N ν) (h : ∀ A : Fin N, r A ≤ n x A + n x A) :
    replaceBondSites n x x r h = n := by simp [replaceBondSites]

theorem replaceBondSites_left {L N ν : ℕ} (n : StirringConfig (Fin L) N ν) {x y : Fin L}
    (hxy : x ≠ y) (r : SiteOccupation N ν) (h : ∀ A : Fin N, r A ≤ n x A + n y A) :
    replaceBondSites n x y r h x = r := by simp [replaceBondSites, hxy]

theorem replaceBondSites_right {L N ν : ℕ} (n : StirringConfig (Fin L) N ν) {x y : Fin L}
    (hxy : x ≠ y) (r : SiteOccupation N ν) (h : ∀ A : Fin N, r A ≤ n x A + n y A)
    (h' : ∀ A : Fin N, r A ≤ bondSumOccupation (n x) (n y) A) :
    replaceBondSites n x y r h y = bondSubOccupation (bondSumOccupation (n x) (n y)) r h' := by
  simp [replaceBondSites, hxy]

theorem replaceBondSites_other {L N ν : ℕ} (n : StirringConfig (Fin L) N ν) {x y z : Fin L}
    (hzx : z ≠ x) (hzy : z ≠ y) (r : SiteOccupation N ν)
    (h : ∀ A : Fin N, r A ≤ n x A + n y A) : replaceBondSites n x y r h z = n z := by
  by_cases hxy : x = y <;> simp [replaceBondSites, hxy, hzx, hzy]

theorem sum_replaceBondSites_eq {L N ν : ℕ} (n : StirringConfig (Fin L) N ν) (x y : Fin L)
    (r : SiteOccupation N ν) (h : ∀ A : Fin N, r A ≤ n x A + n y A) (C : Fin N) :
    (∑ z : Fin L, replaceBondSites n x y r h z C) = ∑ z : Fin L, n z C := by
  by_cases hxy : x = y
  · subst hxy; simp
  · set rest : Finset (Fin L) := (univ.erase x).erase y
    have hsplit : ∀ m : StirringConfig (Fin L) N ν,
        (∑ z : Fin L, m z C) = m x C + m y C + ∑ z ∈ rest, m z C := fun m ↦ by
      rw [← add_sum_erase univ (fun z ↦ m z C) (mem_univ x),
        ← add_sum_erase (univ.erase x) (fun z ↦ m z C)
          (mem_erase.mpr ⟨Ne.symm hxy, mem_univ y⟩), add_assoc]
    rw [hsplit (replaceBondSites n x y r h), hsplit n, replaceBondSites_left n hxy r h,
      replaceBondSites_right n hxy r h (le_bondSumOccupation h),
      show (∑ z ∈ rest, replaceBondSites n x y r h z C) = ∑ z ∈ rest, n z C from
        sum_congr rfl fun z hz ↦ by rw [replaceBondSites_other n
          (mem_erase.mp (mem_of_mem_erase hz)).1 (mem_erase.mp hz).1 r h],
      bondSubOccupation_apply, bondSumOccupation_apply]; have hC := h C; omega

/-- Thermalized bulk bond generator $\mathcal{L}_{x,y}^{TH}$. -/
noncomputable def thermalizedBondGeneratorLinear {L N ν : ℕ} (x y : Fin L) :
    Module.End ℝ (StirringConfig (Fin L) N ν → ℝ) where
  toFun f n := ∑ r : SiteOccupation N ν, if h : ∀ A : Fin N, r A ≤ n x A + n y A then
    (f (replaceBondSites n x y r h) - f n) * thermalizationPMF (bondSumOccupation (n x) (n y)) r
    else 0
  map_add' _ _ := by
    ext; simp only [Pi.add_apply, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  map_smul' _ _ := by
    ext; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun _ _ ↦ by split_ifs <;> ring

@[simp, grind =] theorem thermalizedBondGeneratorLinear_apply {L N ν : ℕ} (x y : Fin L)
    (f : StirringConfig (Fin L) N ν → ℝ) (n : StirringConfig (Fin L) N ν) :
    thermalizedBondGeneratorLinear x y f n = ∑ r : SiteOccupation N ν,
      if h : ∀ A : Fin N, r A ≤ n x A + n y A then
        (f (replaceBondSites n x y r h) - f n) *
          thermalizationPMF (bondSumOccupation (n x) (n y)) r else 0 := by rfl

private noncomputable def thermalizedSiteGenLinear {L N ν : ℕ} (x : Fin L) (γ : Fin N → ℝ) :
    Module.End ℝ (StirringConfig (Fin L) N ν → ℝ) where
  toFun f n := ∑ r : SiteOccupation N ν,
    (f (Function.update n x r) - f n) * siteMultinomialPMF ν (reservoirDensity γ) r
  map_add' _ _ := by
    ext; simp only [Pi.add_apply, ← sum_add_distrib]; exact sum_congr rfl fun _ _ ↦ by ring
  map_smul' _ _ := by
    ext; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun _ _ ↦ by ring

/-- Left boundary thermalized generator $\mathcal{L}_{\mathrm{left}}^{TH}$ at site `0`. -/
noncomputable def thermalizedLeftGeneratorLinear {L N ν : ℕ} [NeZero L] (α : Fin N → ℝ) :
    Module.End ℝ (StirringConfig (Fin L) N ν → ℝ) := thermalizedSiteGenLinear 0 α

@[simp, grind =] theorem thermalizedLeftGeneratorLinear_apply {L N ν : ℕ} [NeZero L]
    (α : Fin N → ℝ) (f : StirringConfig (Fin L) N ν → ℝ) (n : StirringConfig (Fin L) N ν) :
    thermalizedLeftGeneratorLinear α f n = ∑ r : SiteOccupation N ν,
      (f (Function.update n 0 r) - f n) * siteMultinomialPMF ν (reservoirDensity α) r := by rfl

/-- Right boundary thermalized generator $\mathcal{L}_{\mathrm{right}}^{TH}$ at site `L - 1`. -/
noncomputable def thermalizedRightGeneratorLinear {L N ν : ℕ} [NeZero L] (β : Fin N → ℝ) :
    Module.End ℝ (StirringConfig (Fin L) N ν → ℝ) :=
  thermalizedSiteGenLinear ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ β

@[simp, grind =] theorem thermalizedRightGeneratorLinear_apply {L N ν : ℕ} [NeZero L]
    (β : Fin N → ℝ) (f : StirringConfig (Fin L) N ν → ℝ) (n : StirringConfig (Fin L) N ν) :
    thermalizedRightGeneratorLinear β f n = ∑ r : SiteOccupation N ν,
      (f (Function.update n ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ r) - f n) *
        siteMultinomialPMF ν (reservoirDensity β) r := by rfl

private lemma prod_fin_eq_prod_speciesIdx_mul_holeIdx {N : ℕ} [NeZero N]
    {M : Type*} [CommMonoid M] (f : Fin N → M) :
    ∏ A : Fin N, f A = (∏ a : Fin (N - 1), f (speciesIdx a)) * f (holeIdx N) := by
  rcases N with _ | n; exacts [(NeZero.ne 0 rfl).elim, Fin.prod_univ_castSucc f]

theorem siteMultinomialPMF_eq_boundaryThermalized_formula {N ν : ℕ} [NeZero N]
    {α : Fin N → ℝ} (hαN : α (holeIdx N) ≠ 0) (r : SiteOccupation N ν) :
    siteMultinomialPMF ν (reservoirDensity α) r =
      (Nat.multinomial univ r.count : ℝ) *
        (∏ a : Fin (N - 1), (α (speciesIdx a) / α (holeIdx N)) ^ r (speciesIdx a)) *
        (α (holeIdx N) / totalReservoirRate α) ^ ν := by
  rw [siteMultinomialPMF_def, prod_fin_eq_prod_speciesIdx_mul_holeIdx]
  have hsplit : ∀ a : Fin (N - 1), reservoirDensity α (speciesIdx a) ^ r (speciesIdx a) =
      (α (speciesIdx a) / α (holeIdx N)) ^ r (speciesIdx a) *
        (α (holeIdx N) / totalReservoirRate α) ^ r (speciesIdx a) := fun a ↦ by
    rw [reservoirDensity_apply, ← mul_pow, div_mul_div_cancel₀ hαN]
  simp_rw [hsplit]
  rw [prod_mul_distrib, prod_pow_eq_pow_sum, reservoirDensity_apply, mul_assoc, mul_assoc,
    ← pow_add, ← sum_fin_eq_sum_speciesIdx_add_holeIdx, siteOccupation_sum]

/-- Full generator $\mathcal{L}^{TH}$ of the boundary-driven thermalized stirring process. -/
noncomputable def thermalizedGeneratorLinear {L N ν : ℕ} [NeZero L]
    (α β : Fin N → ℝ) : Module.End ℝ (StirringConfig (Fin L) N ν → ℝ) :=
  thermalizedLeftGeneratorLinear α +
    (∑ i : Fin (L - 1), thermalizedBondGeneratorLinear ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩) +
    thermalizedRightGeneratorLinear β

@[simp, grind =] theorem thermalizedGeneratorLinear_apply {L N ν : ℕ} [NeZero L] (α β : Fin N → ℝ)
    (f : StirringConfig (Fin L) N ν → ℝ) (n : StirringConfig (Fin L) N ν) :
    thermalizedGeneratorLinear α β f n =
      thermalizedLeftGeneratorLinear α f n +
        (∑ i : Fin (L - 1),
          thermalizedBondGeneratorLinear ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ f n) +
        thermalizedRightGeneratorLinear β f n := by
  simp [thermalizedGeneratorLinear, LinearMap.add_apply, LinearMap.sum_apply]

/-- Off-diagonal jump rate kernel for thermalized redistribution on bond `(x, y)`. -/
noncomputable def thermalizedBondRateKernel {L N ν : ℕ} (x y : Fin L)
    (n m : StirringConfig (Fin L) N ν) : ℝ :=
  ∑ r : SiteOccupation N ν, if h : ∀ A : Fin N, r A ≤ n x A + n y A then
    if m = replaceBondSites n x y r h then thermalizationPMF (bondSumOccupation (n x) (n y)) r
    else 0 else 0

/-- Matrix representation of the thermalized bond generator $\mathcal{L}_{x,y}^{TH}$. -/
noncomputable def thermalizedBondGeneratorMatrix {L N ν : ℕ} (x y : Fin L) :
    Matrix (StirringConfig (Fin L) N ν) (StirringConfig (Fin L) N ν) ℝ :=
  jumpRateMatrix (thermalizedBondRateKernel x y)

theorem thermalizedBondGeneratorMatrix_mulVec {L N ν : ℕ} (x y : Fin L)
    (f : StirringConfig (Fin L) N ν → ℝ) :
    thermalizedBondGeneratorMatrix x y *ᵥ f = thermalizedBondGeneratorLinear x y f := by
  rw [thermalizedBondGeneratorMatrix, jumpRateMatrix_mulVec]; ext n
  rw [jumpGenerator_apply, thermalizedBondGeneratorLinear_apply]
  simp only [thermalizedBondRateKernel, sum_mul]; rw [sum_comm]
  refine sum_congr rfl fun r _ ↦ ?_
  by_cases h : ∀ A : Fin N, r A ≤ n x A + n y A
  · simp_rw [dite_true h]; simp [sum_ite_eq', mem_univ, mul_comm]
  · simp_rw [dite_false h]; simp

theorem isMarkovGenerator_thermalizedBondGeneratorMatrix {L N ν : ℕ} (x y : Fin L) :
    (thermalizedBondGeneratorMatrix (N := N) (ν := ν) x y).IsMarkovGenerator := by
  rw [thermalizedBondGeneratorMatrix, isMarkovGenerator_jumpRateMatrix_iff]
  refine hasNonnegOffDiag_of_nonneg fun n m ↦ sum_nonneg fun r _ ↦ ?_
  by_cases h : ∀ A : Fin N, r A ≤ n x A + n y A
  · rw [dite_true h]; split_ifs; exacts [thermalizationPMF_nonneg _ _, le_rfl]
  · rw [dite_false h]

/-- Off-diagonal jump rate kernel for thermalized boundary resampling at site `x`. -/
noncomputable def thermalizedSiteRateKernel {L N ν : ℕ} (γ : Fin N → ℝ) (x : Fin L)
    (n m : StirringConfig (Fin L) N ν) : ℝ :=
  ∑ r : SiteOccupation N ν,
    if m = Function.update n x r then siteMultinomialPMF ν (reservoirDensity γ) r else 0

/-- Matrix representation of the thermalized boundary generator at site `x`. -/
noncomputable def thermalizedSiteGeneratorMatrix {L N ν : ℕ} (γ : Fin N → ℝ) (x : Fin L) :
    Matrix (StirringConfig (Fin L) N ν) (StirringConfig (Fin L) N ν) ℝ :=
  jumpRateMatrix (thermalizedSiteRateKernel γ x)

private lemma thermalizedSiteGeneratorMatrix_mulVec {L N ν : ℕ} (γ : Fin N → ℝ) (x : Fin L)
    (f : StirringConfig (Fin L) N ν → ℝ) (n : StirringConfig (Fin L) N ν) :
    (thermalizedSiteGeneratorMatrix γ x *ᵥ f) n = ∑ r : SiteOccupation N ν,
      (f (Function.update n x r) - f n) * siteMultinomialPMF ν (reservoirDensity γ) r := by
  rw [thermalizedSiteGeneratorMatrix, jumpRateMatrix_mulVec_apply, jumpGenerator_apply]
  simp only [thermalizedSiteRateKernel, sum_mul]; rw [sum_comm]
  exact sum_congr rfl fun r _ ↦ by simp [sum_ite_eq', mem_univ, mul_comm]

private lemma isMarkovGenerator_thermalizedSiteGeneratorMatrix {L N ν : ℕ} {γ : Fin N → ℝ}
    (hγ : ∀ A : Fin N, 0 ≤ γ A) (x : Fin L) :
    (thermalizedSiteGeneratorMatrix (ν := ν) γ x).IsMarkovGenerator := by
  rw [thermalizedSiteGeneratorMatrix, isMarkovGenerator_jumpRateMatrix_iff]
  refine hasNonnegOffDiag_of_nonneg fun n m ↦ sum_nonneg fun r _ ↦ ?_
  split_ifs
  · rw [siteMultinomialPMF_def]; exact mul_nonneg (Nat.cast_nonneg _)
      (prod_nonneg fun A _ ↦ pow_nonneg (reservoirDensity_nonneg hγ A) _)
  · exact le_rfl

/-- Matrix representation of the full thermalized chain generator $\mathcal{L}^{TH}$. -/
noncomputable def thermalizedGeneratorMatrix {L N ν : ℕ} [NeZero L] (α β : Fin N → ℝ) :
    Matrix (StirringConfig (Fin L) N ν) (StirringConfig (Fin L) N ν) ℝ :=
  thermalizedSiteGeneratorMatrix α 0 +
    (∑ i : Fin (L - 1), thermalizedBondGeneratorMatrix ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩) +
    thermalizedSiteGeneratorMatrix β ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩

theorem thermalizedGeneratorMatrix_def {L N ν : ℕ} [NeZero L] (α β : Fin N → ℝ) :
    thermalizedGeneratorMatrix (L := L) (ν := ν) α β =
      thermalizedSiteGeneratorMatrix α 0 +
        (∑ i : Fin (L - 1), thermalizedBondGeneratorMatrix ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩) +
        thermalizedSiteGeneratorMatrix β ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ := by rfl

theorem thermalizedGeneratorMatrix_mulVec {L N ν : ℕ} [NeZero L] (α β : Fin N → ℝ)
    (f : StirringConfig (Fin L) N ν → ℝ) :
    thermalizedGeneratorMatrix α β *ᵥ f = thermalizedGeneratorLinear α β f := by
  ext n; simp [thermalizedGeneratorMatrix, thermalizedGeneratorLinear_apply, add_mulVec, sum_mulVec,
    thermalizedSiteGeneratorMatrix_mulVec, thermalizedBondGeneratorMatrix_mulVec]

@[simp, grind =] theorem thermalizedGeneratorMatrix_mulVec_apply {L N ν : ℕ} [NeZero L]
    (α β : Fin N → ℝ) (f : StirringConfig (Fin L) N ν → ℝ) (n : StirringConfig (Fin L) N ν) :
    (thermalizedGeneratorMatrix α β *ᵥ f) n = thermalizedGeneratorLinear α β f n :=
  congrFun (thermalizedGeneratorMatrix_mulVec α β f) n

theorem isMarkovGenerator_thermalizedGeneratorMatrix {L N ν : ℕ} [NeZero L]
    {α β : Fin N → ℝ} (hα : ∀ A : Fin N, 0 ≤ α A) (hβ : ∀ A : Fin N, 0 ≤ β A) :
    (thermalizedGeneratorMatrix (L := L) (ν := ν) α β).IsMarkovGenerator := by
  have hbulk : Matrix.IsMarkovGenerator (∑ i : Fin (L - 1), thermalizedBondGeneratorMatrix
      (N := N) (ν := ν) (⟨i.1, by omega⟩ : Fin L) (⟨i.1 + 1, by omega⟩ : Fin L)) :=
    Finset.sum_induction _ Matrix.IsMarkovGenerator (fun _ _ h₁ h₂ ↦ h₁.add h₂)
      isMarkovGenerator_zero fun _ _ ↦ isMarkovGenerator_thermalizedBondGeneratorMatrix _ _
  exact ((isMarkovGenerator_thermalizedSiteGeneratorMatrix hα 0).add hbulk).add
    (isMarkovGenerator_thermalizedSiteGeneratorMatrix hβ _)

/-! ### 3. Dual thermalized process $\widetilde{\mathcal{L}}^{TH}$ -/

/-- Instantaneous left boundary absorption emptying bulk site `0` into extra-site `0`. -/
def dualThermalizedAbsorbLeft {L N ν : ℕ} [NeZero L] [NeZero N]
    (ξ : ChainDualConfig L N ν) : ChainDualConfig L N ν :=
  ⟨fun a ↦ ξ.left a + ξ.bulk 0 (speciesIdx a),
    Function.update ξ.bulk 0 (allHolesOccupation N ν), ξ.right⟩

@[simp, grind =] theorem dualThermalizedAbsorbLeft_left {L N ν : ℕ} [NeZero L] [NeZero N]
    (ξ : ChainDualConfig L N ν) (a : Fin (N - 1)) :
    (dualThermalizedAbsorbLeft ξ).left a = ξ.left a + ξ.bulk 0 (speciesIdx a) := by rfl

@[simp, grind =] theorem dualThermalizedAbsorbLeft_bulk {L N ν : ℕ} [NeZero L] [NeZero N]
    (ξ : ChainDualConfig L N ν) :
    (dualThermalizedAbsorbLeft ξ).bulk = Function.update ξ.bulk 0 (allHolesOccupation N ν) := by
  rfl

@[simp, grind =] theorem dualThermalizedAbsorbLeft_right {L N ν : ℕ} [NeZero L] [NeZero N]
    (ξ : ChainDualConfig L N ν) : (dualThermalizedAbsorbLeft ξ).right = ξ.right := by rfl

/-- Instantaneous right boundary absorption emptying bulk site `L - 1` into extra-site `L + 1`. -/
def dualThermalizedAbsorbRight {L N ν : ℕ} [NeZero L] [NeZero N]
    (ξ : ChainDualConfig L N ν) : ChainDualConfig L N ν :=
  let xL : Fin L := ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩
  ⟨ξ.left, Function.update ξ.bulk xL (allHolesOccupation N ν),
    fun a ↦ ξ.right a + ξ.bulk xL (speciesIdx a)⟩

@[simp, grind =] theorem dualThermalizedAbsorbRight_left {L N ν : ℕ} [NeZero L] [NeZero N]
    (ξ : ChainDualConfig L N ν) : (dualThermalizedAbsorbRight ξ).left = ξ.left := by rfl

@[simp, grind =] theorem dualThermalizedAbsorbRight_bulk {L N ν : ℕ} [NeZero L] [NeZero N]
    (ξ : ChainDualConfig L N ν) : (dualThermalizedAbsorbRight ξ).bulk =
      Function.update ξ.bulk ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩
        (allHolesOccupation N ν) := by rfl

@[simp, grind =] theorem dualThermalizedAbsorbRight_right {L N ν : ℕ} [NeZero L] [NeZero N]
    (ξ : ChainDualConfig L N ν) (a : Fin (N - 1)) : (dualThermalizedAbsorbRight ξ).right a =
      ξ.right a + ξ.bulk ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ (speciesIdx a) := by rfl

/-- Bulk bond redistribution on `ChainDualConfig` acting on `ξ.bulk`. -/
def dualReplaceBondSites {L N ν : ℕ} (ξ : ChainDualConfig L N ν) (x y : Fin L)
    (s : SiteOccupation N ν) (h : ∀ A : Fin N, s A ≤ ξ.bulk x A + ξ.bulk y A) :
    ChainDualConfig L N ν := ⟨ξ.left, replaceBondSites ξ.bulk x y s h, ξ.right⟩

@[simp, grind =] theorem dualReplaceBondSites_left {L N ν : ℕ} (ξ : ChainDualConfig L N ν)
    (x y : Fin L) (s : SiteOccupation N ν) (h : ∀ A : Fin N, s A ≤ ξ.bulk x A + ξ.bulk y A) :
    (dualReplaceBondSites ξ x y s h).left = ξ.left := by rfl

@[simp, grind =] theorem dualReplaceBondSites_bulk {L N ν : ℕ} (ξ : ChainDualConfig L N ν)
    (x y : Fin L) (s : SiteOccupation N ν) (h : ∀ A : Fin N, s A ≤ ξ.bulk x A + ξ.bulk y A) :
    (dualReplaceBondSites ξ x y s h).bulk = replaceBondSites ξ.bulk x y s h := by rfl

@[simp, grind =] theorem dualReplaceBondSites_right {L N ν : ℕ} (ξ : ChainDualConfig L N ν)
    (x y : Fin L) (s : SiteOccupation N ν) (h : ∀ A : Fin N, s A ≤ ξ.bulk x A + ξ.bulk y A) :
    (dualReplaceBondSites ξ x y s h).right = ξ.right := by rfl

/-- Dual thermalized bulk bond generator $\widetilde{\mathcal{L}}_{x,y}^{TH}$. -/
noncomputable def dualThermalizedBondGeneratorLinear {L N ν : ℕ} (x y : Fin L) :
    Module.End ℝ (ChainDualConfig L N ν → ℝ) where
  toFun f ξ := ∑ s : SiteOccupation N ν, if h : ∀ A : Fin N, s A ≤ ξ.bulk x A + ξ.bulk y A then
    (f (dualReplaceBondSites ξ x y s h) - f ξ) *
      thermalizationPMF (bondSumOccupation (ξ.bulk x) (ξ.bulk y)) s else 0
  map_add' _ _ := by
    ext; simp only [Pi.add_apply, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  map_smul' _ _ := by
    ext; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun _ _ ↦ by split_ifs <;> ring

@[simp, grind =] theorem dualThermalizedBondGeneratorLinear_apply {L N ν : ℕ} (x y : Fin L)
    (f : ChainDualConfig L N ν → ℝ) (ξ : ChainDualConfig L N ν) :
    dualThermalizedBondGeneratorLinear x y f ξ = ∑ s : SiteOccupation N ν,
      if h : ∀ A : Fin N, s A ≤ ξ.bulk x A + ξ.bulk y A then
        (f (dualReplaceBondSites ξ x y s h) - f ξ) *
          thermalizationPMF (bondSumOccupation (ξ.bulk x) (ξ.bulk y)) s else 0 := by rfl

/-- Dual left boundary absorbing generator $\widetilde{\mathcal{L}}_{\mathrm{left}}^{TH}$. -/
noncomputable def dualThermalizedLeftGeneratorLinear {L N ν : ℕ} [NeZero L] [NeZero N] :
    Module.End ℝ (ChainDualConfig L N ν → ℝ) where
  toFun f ξ := f (dualThermalizedAbsorbLeft ξ) - f ξ
  map_add' _ _ := by ext; simp; ring
  map_smul' _ _ := by ext; simp; ring

@[simp, grind =] theorem dualThermalizedLeftGeneratorLinear_apply {L N ν : ℕ} [NeZero L] [NeZero N]
    (f : ChainDualConfig L N ν → ℝ) (ξ : ChainDualConfig L N ν) :
    dualThermalizedLeftGeneratorLinear f ξ = f (dualThermalizedAbsorbLeft ξ) - f ξ := by rfl

/-- Dual right boundary absorbing generator $\widetilde{\mathcal{L}}_{\mathrm{right}}^{TH}$. -/
noncomputable def dualThermalizedRightGeneratorLinear {L N ν : ℕ} [NeZero L] [NeZero N] :
    Module.End ℝ (ChainDualConfig L N ν → ℝ) where
  toFun f ξ := f (dualThermalizedAbsorbRight ξ) - f ξ
  map_add' _ _ := by ext; simp; ring
  map_smul' _ _ := by ext; simp; ring

@[simp, grind =] theorem dualThermalizedRightGeneratorLinear_apply {L N ν : ℕ} [NeZero L]
    [NeZero N] (f : ChainDualConfig L N ν → ℝ) (ξ : ChainDualConfig L N ν) :
    dualThermalizedRightGeneratorLinear f ξ = f (dualThermalizedAbsorbRight ξ) - f ξ := by rfl

/-- Full dual thermalized generator $\widetilde{\mathcal{L}}^{TH}$ on `ChainDualConfig L N ν`. -/
noncomputable def dualThermalizedGeneratorLinear {L N ν : ℕ} [NeZero L] [NeZero N] :
    Module.End ℝ (ChainDualConfig L N ν → ℝ) :=
  dualThermalizedLeftGeneratorLinear +
    (∑ i : Fin (L - 1), dualThermalizedBondGeneratorLinear ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩) +
    dualThermalizedRightGeneratorLinear

@[simp, grind =] theorem dualThermalizedGeneratorLinear_apply {L N ν : ℕ} [NeZero L] [NeZero N]
    (f : ChainDualConfig L N ν → ℝ) (ξ : ChainDualConfig L N ν) :
    dualThermalizedGeneratorLinear f ξ =
      dualThermalizedLeftGeneratorLinear f ξ +
        (∑ i : Fin (L - 1),
          dualThermalizedBondGeneratorLinear ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ f ξ) +
        dualThermalizedRightGeneratorLinear f ξ := by
  simp [dualThermalizedGeneratorLinear, LinearMap.add_apply, LinearMap.sum_apply]

/-! ### 4. Bulk and boundary duality identities (Appendix C and Proposition 1) -/

private def speciesPart {N ν : ℕ} [NeZero N] (ξx : SiteOccupation N ν) (A : Fin N) : ℕ :=
  if A = holeIdx N then 0 else ξx A

private lemma speciesPart_speciesIdx {N ν : ℕ} [NeZero N] (ξx : SiteOccupation N ν)
    (a : Fin (N - 1)) : speciesPart ξx (speciesIdx a) = ξx (speciesIdx a) := by
  simp [speciesPart, speciesIdx_ne_holeIdx]

private lemma speciesPart_holeIdx {N ν : ℕ} [NeZero N] (ξx : SiteOccupation N ν) :
    speciesPart ξx (holeIdx N) = 0 := by simp [speciesPart]

private lemma sum_speciesPart {N ν : ℕ} [NeZero N] (ξx : SiteOccupation N ν) :
    ∑ A : Fin N, speciesPart ξx A = ∑ a : Fin (N - 1), ξx (speciesIdx a) := by
  rw [sum_fin_eq_sum_speciesIdx_add_holeIdx, speciesPart_holeIdx, add_zero]
  exact sum_congr rfl fun a _ ↦ speciesPart_speciesIdx ξx a

private lemma forall_speciesPart_le_iff {N ν : ℕ} [NeZero N] (ξx r : SiteOccupation N ν) :
    (∀ A : Fin N, speciesPart ξx A ≤ r A) ↔
      ∀ a : Fin (N - 1), ξx (speciesIdx a) ≤ r (speciesIdx a) := by
  refine ⟨fun h a ↦ by simpa [speciesPart_speciesIdx] using h (speciesIdx a), fun h A ↦ ?_⟩
  rcases eq_speciesIdx_or_eq_holeIdx A with ⟨a, rfl⟩ | rfl
  · simpa [speciesPart_speciesIdx] using h a
  · simp [speciesPart_holeIdx]

private def subSpeciesPart {N ν : ℕ} [NeZero N] (r ξx : SiteOccupation N ν)
    (hle : ∀ A : Fin N, speciesPart ξx A ≤ r A) :
    SiteOccupation N (ν - ∑ a : Fin (N - 1), ξx (speciesIdx a)) where
  count A := r A - speciesPart ξx A
  sum_count := by
    have hadd : ∑ A : Fin N, (r A - speciesPart ξx A + speciesPart ξx A) = ∑ A : Fin N, r A :=
      sum_congr rfl fun A _ ↦ Nat.sub_add_cancel (hle A)
    rw [sum_add_distrib, sum_speciesPart, siteOccupation_sum] at hadd; omega

private def addSpeciesPart {N ν : ℕ} [NeZero N] (ξx : SiteOccupation N ν)
    (r' : SiteOccupation N (ν - ∑ a : Fin (N - 1), ξx (speciesIdx a))) : SiteOccupation N ν where
  count A := r' A + speciesPart ξx A
  sum_count := by
    have hle := siteOccupation_sum_species_le ξx
    rw [sum_add_distrib, siteOccupation_sum, sum_speciesPart]; omega

private lemma sum_shift_speciesPart {N ν : ℕ} [NeZero N] (ξx : SiteOccupation N ν)
    (g : SiteOccupation N (ν - ∑ a : Fin (N - 1), ξx (speciesIdx a)) → ℝ) :
    (∑ r : SiteOccupation N ν,
      if h : ∀ A : Fin N, speciesPart ξx A ≤ r A then g (subSpeciesPart r ξx h) else 0) =
      ∑ r' : SiteOccupation N (ν - ∑ a : Fin (N - 1), ξx (speciesIdx a)), g r' := by
  symm
  calc ∑ r', g r'
    _ = ∑ r', ∑ r : SiteOccupation N ν, if r = addSpeciesPart ξx r' then g r' else 0 :=
        sum_congr rfl fun r' _ ↦ by simp [sum_ite_eq']
    _ = ∑ r : SiteOccupation N ν, ∑ r', if r = addSpeciesPart ξx r' then g r' else 0 := sum_comm
    _ = _ := sum_congr rfl fun r _ ↦ by
        by_cases h : ∀ A : Fin N, speciesPart ξx A ≤ r A
        · rw [dite_true h, sum_eq_single (subSpeciesPart r ξx h)]
          · exact ite_true
              (by ext A; simp [addSpeciesPart, subSpeciesPart, Nat.sub_add_cancel (h A)])
          · intro r' _ hne; refine ite_false fun hEq ↦ hne ?_
            ext A; have hA := congrArg (· A) hEq
            simp only [addSpeciesPart, subSpeciesPart] at hA ⊢; omega
          · exact fun hm ↦ (hm (mem_univ _)).elim
        · rw [dite_false h]
          exact sum_eq_zero fun r' _ ↦ ite_false fun hEq ↦ h fun A ↦ hEq ▸ Nat.le_add_left _ _

private lemma multinomial_mul_singleSiteDualityFactor_eq_sub {N ν : ℕ} [NeZero N]
    (r ξx : SiteOccupation N ν) :
    (Nat.multinomial univ r.count : ℝ) * singleSiteDualityFactor r ξx =
      if h : ∀ A : Fin N, speciesPart ξx A ≤ r A then
        (Nat.multinomial univ (subSpeciesPart r ξx h).count : ℝ) else 0 := by
  by_cases hle : ∀ A : Fin N, speciesPart ξx A ≤ r A
  · rw [dite_true hle, singleSiteDualityFactor_apply]
    have hle_sp := (forall_speciesPart_le_iff ξx r).mp hle
    set r' := subSpeciesPart r ξx hle
    set pr : ℝ := ∏ A : Fin N, ((r A).factorial : ℝ)
    set pr' : ℝ := ∏ A : Fin N, ((r' A).factorial : ℝ)
    set mr : ℝ := (Nat.multinomial univ r.count : ℝ)
    set mr' : ℝ := (Nat.multinomial univ r'.count : ℝ)
    set kfac : ℝ := ((ν - ∑ a : Fin (N - 1), ξx (speciesIdx a)).factorial : ℝ)
    have hr_spec : pr * mr = (ν.factorial : ℝ) := by
      have h := congrArg (Nat.cast (R := ℝ)) (Nat.multinomial_spec univ r.count)
      rw [siteOccupation_sum] at h; push_cast at h; exact h
    have hr'_spec : pr' * mr' = kfac := by
      have h := congrArg (Nat.cast (R := ℝ)) (Nat.multinomial_spec univ r'.count)
      rw [siteOccupation_sum] at h; push_cast at h; exact h
    have hpr : pr ≠ 0 := (prod_pos fun A _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
    have hpr' : pr' ≠ 0 := (prod_pos fun A _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
    have hν : (ν.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hdesc : (∏ a : Fin (N - 1),
          (Nat.descFactorial (r (speciesIdx a)) (ξx (speciesIdx a)) : ℝ)) *
        (∏ a : Fin (N - 1), ((r (speciesIdx a) - ξx (speciesIdx a)).factorial : ℝ)) =
        ∏ a : Fin (N - 1), ((r (speciesIdx a)).factorial : ℝ) := by
      rw [← prod_mul_distrib]; refine prod_congr rfl fun a _ ↦ ?_
      have h := congrArg (Nat.cast (R := ℝ)) (Nat.factorial_mul_descFactorial (hle_sp a))
      push_cast at h; linarith
    have hsplit_r : pr = (∏ a : Fin (N - 1), ((r (speciesIdx a)).factorial : ℝ)) *
        ((r (holeIdx N)).factorial : ℝ) :=
      prod_fin_eq_prod_speciesIdx_mul_holeIdx (fun A : Fin N ↦ ((r A).factorial : ℝ))
    have hsplit_r' : pr' = (∏ a : Fin (N - 1), ((r (speciesIdx a) - ξx (speciesIdx a)).factorial :
        ℝ)) * ((r (holeIdx N)).factorial : ℝ) := by
      dsimp only [pr']; rw [prod_fin_eq_prod_speciesIdx_mul_holeIdx]
      simp [r', subSpeciesPart, speciesPart_speciesIdx, speciesPart_holeIdx]
    apply mul_left_cancel₀ hpr'; apply mul_left_cancel₀ hpr; apply mul_left_cancel₀ hν
    calc (ν.factorial : ℝ) * (pr * (pr' * (mr * ((kfac / (ν.factorial : ℝ)) *
            ∏ a : Fin (N - 1), (Nat.descFactorial (r (speciesIdx a)) (ξx (speciesIdx a)) : ℝ)))))
      _ = (pr * mr) * kfac * ((∏ a : Fin (N - 1),
            (Nat.descFactorial (r (speciesIdx a)) (ξx (speciesIdx a)) : ℝ)) *
          (∏ a : Fin (N - 1), ((r (speciesIdx a) - ξx (speciesIdx a)).factorial : ℝ))) *
          ((r (holeIdx N)).factorial : ℝ) := by rw [hsplit_r']; field_simp [hν]
      _ = (ν.factorial : ℝ) * kfac * pr := by rw [hr_spec, hdesc, hsplit_r]; ring
      _ = (ν.factorial : ℝ) * (pr * (pr' * mr')) := by rw [← hr'_spec]; ring
  · rw [dite_false hle]
    have hnot : ¬ ∀ a : Fin (N - 1), ξx (speciesIdx a) ≤ r (speciesIdx a) :=
      fun h ↦ hle ((forall_speciesPart_le_iff ξx r).mpr h)
    push Not at hnot; obtain ⟨a, ha⟩ := hnot
    rw [singleSiteDualityFactor_eq_zero_of_lt ha, mul_zero]

private lemma descFactorial_eq_factorial_mul_choose (n k : ℕ) :
    n.descFactorial k = k.factorial * n.choose k := by
  by_cases h : k ≤ n
  · apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos (n - k))
    calc (n - k).factorial * n.descFactorial k = n.factorial := Nat.factorial_mul_descFactorial h
      _ = n.choose k * k.factorial * (n - k).factorial :=
          (Nat.choose_mul_factorial_mul_factorial h).symm
      _ = (n - k).factorial * (k.factorial * n.choose k) := by ring
  · rw [Nat.descFactorial_of_lt (not_le.mp h), Nat.choose_eq_zero_of_lt (not_le.mp h), mul_zero]

private lemma multinomial_mul_singleSiteDualityFactor_eq_prod_choose {N ν : ℕ} [NeZero N]
    (nx s : SiteOccupation N ν) :
    (Nat.multinomial univ s.count : ℝ) * singleSiteDualityFactor nx s =
      ∏ a : Fin (N - 1), ((nx (speciesIdx a)).choose (s (speciesIdx a)) : ℝ) := by
  rw [singleSiteDualityFactor_eq_hole_factorial]
  set ps : ℝ := ∏ A : Fin N, ((s A).factorial : ℝ)
  set pc : ℝ := ∏ a : Fin (N - 1), ((nx (speciesIdx a)).choose (s (speciesIdx a)) : ℝ)
  have hs_spec : ps * (Nat.multinomial univ s.count : ℝ) = (ν.factorial : ℝ) := by
    have h := congrArg (Nat.cast (R := ℝ)) (Nat.multinomial_spec univ s.count)
    rw [siteOccupation_sum] at h; push_cast at h; exact h
  have hdesc : (∏ a : Fin (N - 1), (Nat.descFactorial (nx (speciesIdx a)) (s (speciesIdx a)) :
      ℝ)) = (∏ a : Fin (N - 1), ((s (speciesIdx a)).factorial : ℝ)) * pc := by
    rw [← prod_mul_distrib]; refine prod_congr rfl fun a _ ↦ ?_
    exact_mod_cast descFactorial_eq_factorial_mul_choose (nx (speciesIdx a)) (s (speciesIdx a))
  have hsplit : ps = (∏ a : Fin (N - 1), ((s (speciesIdx a)).factorial : ℝ)) *
      ((s (holeIdx N)).factorial : ℝ) :=
    prod_fin_eq_prod_speciesIdx_mul_holeIdx (fun A : Fin N ↦ ((s A).factorial : ℝ))
  have hps : ps ≠ 0 := (prod_pos fun A _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
  have hν : (ν.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hdesc]; apply mul_left_cancel₀ hps; apply mul_left_cancel₀ hν
  calc (ν.factorial : ℝ) * (ps * ((Nat.multinomial univ s.count : ℝ) *
          ((((s (holeIdx N)).factorial : ℝ) / (ν.factorial : ℝ)) *
            ((∏ a : Fin (N - 1), ((s (speciesIdx a)).factorial : ℝ)) * pc))))
    _ = (ps * (Nat.multinomial univ s.count : ℝ)) *
          ((∏ a : Fin (N - 1), ((s (speciesIdx a)).factorial : ℝ)) *
            ((s (holeIdx N)).factorial : ℝ)) * pc := by field_simp [hν]
    _ = (ν.factorial : ℝ) * (ps * pc) := by rw [hs_spec, ← hsplit]; ring

theorem sum_thermalizationPMF_singleSiteDualityFactor_left {N ν : ℕ} [NeZero N]
    (nx ny ξx ξy : SiteOccupation N ν) :
    (∑ r : SiteOccupation N ν, if h : ∀ A : Fin N, r A ≤ nx A + ny A then
      thermalizationPMF (bondSumOccupation nx ny) r * singleSiteDualityFactor r ξx *
        singleSiteDualityFactor
          (bondSubOccupation (bondSumOccupation nx ny) r (le_bondSumOccupation h)) ξy else 0) =
      (((2 * ν - ∑ a : Fin (N - 1), (ξx (speciesIdx a) + ξy (speciesIdx a))).factorial : ℝ) /
        ((2 * ν).factorial : ℝ)) * ∏ a : Fin (N - 1),
        (Nat.descFactorial (nx (speciesIdx a) + ny (speciesIdx a))
          (ξx (speciesIdx a) + ξy (speciesIdx a)) : ℝ) := by
  set ε := bondSumOccupation nx ny; set ζ := bondSumOccupation ξx ξy
  rw [show (((2 * ν - ∑ a : Fin (N - 1), (ξx (speciesIdx a) + ξy (speciesIdx a))).factorial : ℝ) /
      ((2 * ν).factorial : ℝ)) * ∏ a : Fin (N - 1),
      (Nat.descFactorial (nx (speciesIdx a) + ny (speciesIdx a))
        (ξx (speciesIdx a) + ξy (speciesIdx a)) : ℝ) = singleSiteDualityFactor ε ζ by
    simp [singleSiteDualityFactor_apply, ε, ζ]]
  by_cases hle : ∀ a : Fin (N - 1), ζ (speciesIdx a) ≤ ε (speciesIdx a)
  · set kx : ℕ := ∑ a : Fin (N - 1), ξx (speciesIdx a)
    set ky : ℕ := ∑ a : Fin (N - 1), ξy (speciesIdx a)
    have hsp_ζ : ∀ A : Fin N, speciesPart ξx A + speciesPart ξy A = speciesPart ζ A := fun A ↦ by
      rcases eq_speciesIdx_or_eq_holeIdx A with ⟨a, rfl⟩ | rfl <;>
        simp [speciesPart_speciesIdx, speciesPart_holeIdx, ζ]
    have hle_ζ : ∀ A : Fin N, speciesPart ζ A ≤ ε A := (forall_speciesPart_le_iff ζ ε).mpr hle
    let ε' : SiteOccupation N ((ν - kx) + (ν - ky)) := ⟨(subSpeciesPart ε ζ hle_ζ).count, by
      have hs := (subSpeciesPart ε ζ hle_ζ).sum_count
      have hkxy : ∑ a : Fin (N - 1), ζ (speciesIdx a) = kx + ky := by
        simp [ζ, sum_add_distrib, kx, ky]
      have hkx := siteOccupation_sum_species_le ξx
      have hky := siteOccupation_sum_species_le ξy; omega⟩
    have hmult_ε : (Nat.multinomial univ ε.count : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.multinomial_pos univ ε.count).ne'
    have hterm : ∀ r : SiteOccupation N ν,
        (if h : ∀ A : Fin N, r A ≤ nx A + ny A then
          thermalizationPMF ε r * singleSiteDualityFactor r ξx *
            singleSiteDualityFactor (bondSubOccupation ε r (le_bondSumOccupation h)) ξy else 0) =
        (if hx : ∀ A : Fin N, speciesPart ξx A ≤ r A then
          if ∀ A : Fin N, subSpeciesPart r ξx hx A ≤ ε' A then
            (Nat.multinomial univ (subSpeciesPart r ξx hx).count : ℝ) *
              (Nat.multinomial univ (fun A ↦ ε' A - subSpeciesPart r ξx hx A) : ℝ)
          else 0 else 0) / (Nat.multinomial univ ε.count : ℝ) := fun r ↦ by
      by_cases h : ∀ A : Fin N, r A ≤ nx A + ny A
      · have h' := le_bondSumOccupation h
        rw [dite_true h, thermalizationPMF_apply, ite_true h']
        have hcount : (bondSubOccupation ε r h').count = fun A ↦ ε A - r A := rfl
        have hrew : (((Nat.multinomial univ r.count : ℝ) *
              (Nat.multinomial univ (fun A ↦ ε A - r A) : ℝ)) /
              (Nat.multinomial univ ε.count : ℝ)) *
            singleSiteDualityFactor r ξx * singleSiteDualityFactor (bondSubOccupation ε r h') ξy =
            (((Nat.multinomial univ r.count : ℝ) * singleSiteDualityFactor r ξx) *
              ((Nat.multinomial univ (bondSubOccupation ε r h').count : ℝ) *
                singleSiteDualityFactor (bondSubOccupation ε r h') ξy)) /
              (Nat.multinomial univ ε.count : ℝ) := by rw [hcount]; ring
        rw [hrew, multinomial_mul_singleSiteDualityFactor_eq_sub r ξx,
          multinomial_mul_singleSiteDualityFactor_eq_sub (bondSubOccupation ε r h') ξy]; congr 1
        by_cases hx : ∀ A : Fin N, speciesPart ξx A ≤ r A
        · rw [dite_true hx, dite_true hx]
          have hiff : (∀ A : Fin N, speciesPart ξy A ≤ bondSubOccupation ε r h' A) ↔
              ∀ A : Fin N, subSpeciesPart r ξx hx A ≤ ε' A := forall_congr' fun A ↦ by
            have h1 := hx A; have h2 : r A ≤ ε A := h A; have h3 := hsp_ζ A; have h4 := hle_ζ A
            simp only [bondSubOccupation_apply, subSpeciesPart, ε']; omega
          by_cases hy : ∀ A : Fin N, speciesPart ξy A ≤ bondSubOccupation ε r h' A
          · have hfn : (subSpeciesPart (bondSubOccupation ε r h') ξy hy).count =
                fun A ↦ ε' A - subSpeciesPart r ξx hx A := funext fun A ↦ by
              have h1 := hx A; have h2 : r A ≤ ε A := h A; have h3 := hsp_ζ A; have h4 := hle_ζ A
              simp only [subSpeciesPart, bondSubOccupation_apply, ε']; omega
            rw [dite_true hy, ite_true (hiff.mp hy), hfn]
          · rw [dite_false hy, ite_false (hy ∘ hiff.mpr), mul_zero]
        · rw [dite_false hx, dite_false hx, zero_mul]
      · rw [dite_false h]
        by_cases hx : ∀ A : Fin N, speciesPart ξx A ≤ r A
        · rw [dite_true hx]
          have hnr' : ¬ ∀ A : Fin N, subSpeciesPart r ξx hx A ≤ ε' A := fun hr' ↦ h fun A ↦ by
            have h1 := hx A; have h2 := hr' A; have h3 := hle_ζ A; have h4 := hsp_ζ A
            have hεA : ε A = nx A + ny A := bondSumOccupation_apply nx ny A
            simp only [subSpeciesPart, ε'] at h2 h3; omega
          rw [ite_false hnr', zero_div]
        · rw [dite_false hx, zero_div]
    rw [sum_congr rfl fun r _ ↦ hterm r, ← sum_div, sum_shift_speciesPart ξx fun r' ↦
      if ∀ A : Fin N, r' A ≤ ε' A then
        (Nat.multinomial univ r'.count : ℝ) * (Nat.multinomial univ (fun A ↦ ε' A - r' A) : ℝ)
      else 0]
    have hconv := congrArg (Nat.cast (R := ℝ)) (sum_multinomial_mul_sub_eq_multinomial ε')
    push_cast at hconv
    have hε'_eq : (Nat.multinomial univ ε'.count : ℝ) =
        (Nat.multinomial univ ε.count : ℝ) * singleSiteDualityFactor ε ζ := by
      have hsub_ε := multinomial_mul_singleSiteDualityFactor_eq_sub ε ζ
      rw [dite_true hle_ζ] at hsub_ε; exact hsub_ε.symm
    rw [hconv, hε'_eq, mul_div_cancel_left₀ _ hmult_ε]
  · push Not at hle; obtain ⟨a, ha⟩ := hle
    rw [singleSiteDualityFactor_eq_zero_of_lt ha]; refine sum_eq_zero fun r _ ↦ ?_
    by_cases h : ∀ A : Fin N, r A ≤ nx A + ny A
    · rw [dite_true h]
      by_cases hrx : ξx (speciesIdx a) ≤ r (speciesIdx a)
      · have hry : bondSubOccupation ε r (le_bondSumOccupation h) (speciesIdx a) <
            ξy (speciesIdx a) := by
          have ha' : nx (speciesIdx a) + ny (speciesIdx a) <
              ξx (speciesIdx a) + ξy (speciesIdx a) := by simpa [ε, ζ] using ha
          have hrA := h (speciesIdx a); rw [bondSubOccupation_apply, bondSumOccupation_apply]; omega
        rw [singleSiteDualityFactor_eq_zero_of_lt hry, mul_zero]
      · rw [singleSiteDualityFactor_eq_zero_of_lt (not_le.mp hrx), mul_zero, zero_mul]
    · rw [dite_false h]

theorem sum_thermalizationPMF_singleSiteDualityFactor_right {N ν : ℕ} [NeZero N]
    (nx ny ξx ξy : SiteOccupation N ν) :
    (∑ s : SiteOccupation N ν, if h : ∀ A : Fin N, s A ≤ ξx A + ξy A then
      thermalizationPMF (bondSumOccupation ξx ξy) s * singleSiteDualityFactor nx s *
        singleSiteDualityFactor ny
          (bondSubOccupation (bondSumOccupation ξx ξy) s (le_bondSumOccupation h)) else 0) =
      (((2 * ν - ∑ a : Fin (N - 1), (ξx (speciesIdx a) + ξy (speciesIdx a))).factorial : ℝ) /
        ((2 * ν).factorial : ℝ)) * ∏ a : Fin (N - 1),
        (Nat.descFactorial (nx (speciesIdx a) + ny (speciesIdx a))
          (ξx (speciesIdx a) + ξy (speciesIdx a)) : ℝ) := by
  set ε := bondSumOccupation nx ny; set ζ := bondSumOccupation ξx ξy
  rw [show (((2 * ν - ∑ a : Fin (N - 1), (ξx (speciesIdx a) + ξy (speciesIdx a))).factorial : ℝ) /
      ((2 * ν).factorial : ℝ)) * ∏ a : Fin (N - 1),
      (Nat.descFactorial (nx (speciesIdx a) + ny (speciesIdx a))
        (ξx (speciesIdx a) + ξy (speciesIdx a)) : ℝ) = singleSiteDualityFactor ε ζ by
    simp [singleSiteDualityFactor_apply, ε, ζ]]
  have hmult_ζ : (Nat.multinomial univ ζ.count : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.multinomial_pos univ ζ.count).ne'
  let F : (Fin (N - 1) → ℕ) → ℝ := fun k ↦ ∏ a : Fin (N - 1),
    (((nx (speciesIdx a)).choose (k a) : ℝ) *
      ((ny (speciesIdx a)).choose (ζ (speciesIdx a) - k a) : ℝ))
  have hterm : ∀ s : SiteOccupation N ν,
      (if h : ∀ A : Fin N, s A ≤ ξx A + ξy A then
        thermalizationPMF ζ s * singleSiteDualityFactor nx s *
          singleSiteDualityFactor ny (bondSubOccupation ζ s (le_bondSumOccupation h)) else 0) =
      (if ∀ A : Fin N, s A ≤ ζ A then F (fun a ↦ s (speciesIdx a)) else 0) /
        (Nat.multinomial univ ζ.count : ℝ) := fun s ↦ by
    by_cases h : ∀ A : Fin N, s A ≤ ξx A + ξy A
    · have h' := le_bondSumOccupation h
      rw [dite_true h, ite_true h', thermalizationPMF_apply, ite_true h']
      have hcount : (bondSubOccupation ζ s h').count = fun A ↦ ζ A - s A := rfl
      have hrew : (((Nat.multinomial univ s.count : ℝ) *
            (Nat.multinomial univ (fun A ↦ ζ A - s A) : ℝ)) /
            (Nat.multinomial univ ζ.count : ℝ)) *
          singleSiteDualityFactor nx s * singleSiteDualityFactor ny (bondSubOccupation ζ s h') =
          (((Nat.multinomial univ s.count : ℝ) * singleSiteDualityFactor nx s) *
            ((Nat.multinomial univ (bondSubOccupation ζ s h').count : ℝ) *
              singleSiteDualityFactor ny (bondSubOccupation ζ s h'))) /
            (Nat.multinomial univ ζ.count : ℝ) := by rw [hcount]; ring
      rw [hrew, multinomial_mul_singleSiteDualityFactor_eq_prod_choose nx s,
        multinomial_mul_singleSiteDualityFactor_eq_prod_choose ny (bondSubOccupation ζ s h'),
        ← prod_mul_distrib]; rfl
    · have h' : ¬ ∀ A : Fin N, s A ≤ ζ A := fun hc ↦ h fun A ↦ by simpa [ζ] using hc A
      rw [dite_false h, ite_false h', zero_div]
  rw [sum_congr rfl fun s _ ↦ hterm s, ← sum_div]
  have hbox_eq : (∑ s : SiteOccupation N ν,
      if ∀ A : Fin N, s A ≤ ζ A then F (fun a ↦ s (speciesIdx a)) else 0) =
      ∑ b : ∀ a : Fin (N - 1), Fin (ζ (speciesIdx a) + 1), F (fun a ↦ (b a).1) := by
    have hsingle : ∀ s : SiteOccupation N ν,
        (if ∀ A : Fin N, s A ≤ ζ A then F (fun a ↦ s (speciesIdx a)) else 0) =
        ∑ b : ∀ a : Fin (N - 1), Fin (ζ (speciesIdx a) + 1),
          if (∀ A : Fin N, s A ≤ ζ A) ∧ (∀ a : Fin (N - 1), s (speciesIdx a) = (b a).1) then
            F (fun a ↦ (b a).1) else 0 := fun s ↦ by
      by_cases hs : ∀ A : Fin N, s A ≤ ζ A
      · rw [ite_true hs]
        let b₀ : ∀ a : Fin (N - 1), Fin (ζ (speciesIdx a) + 1) :=
          fun a ↦ ⟨s (speciesIdx a), Nat.lt_succ_of_le (hs (speciesIdx a))⟩
        rw [sum_eq_single b₀, ite_true ⟨hs, fun _ ↦ rfl⟩]
        · intro b _ hne; refine ite_false fun ⟨_, hall⟩ ↦ hne (funext fun a ↦ Fin.ext (hall a).symm)
        · exact fun hm ↦ (hm (mem_univ b₀)).elim
      · rw [ite_false hs]; exact (sum_eq_zero fun _ _ ↦ ite_false fun ⟨h1, _⟩ ↦ hs h1).symm
    simp_rw [hsingle]; rw [sum_comm]; refine sum_congr rfl fun b _ ↦ ?_
    by_cases hvalid : (∑ a : Fin (N - 1), (b a).1 ≤ ν) ∧
        (∑ a : Fin (N - 1), (ζ (speciesIdx a) - (b a).1) ≤ ν)
    · rcases hvalid with ⟨hb₁, hb₂⟩
      let s₀ : SiteOccupation N ν :=
        { count := fun A ↦
            if hA : A.1 < N - 1 then (b ⟨A.1, hA⟩).1 else ν - ∑ a : Fin (N - 1), (b a).1
          sum_count := by
            rw [sum_fin_eq_sum_speciesIdx_add_holeIdx]
            have hsp : (∑ a : Fin (N - 1), if hA : (speciesIdx a).1 < N - 1 then
                (b ⟨(speciesIdx a).1, hA⟩).1 else ν - ∑ c : Fin (N - 1), (b c).1) =
                ∑ a : Fin (N - 1), (b a).1 := sum_congr rfl fun a _ ↦ by simp [a.2]
            rw [hsp, dite_false (by simp : ¬ (holeIdx N).1 < N - 1)]; omega }
      have hs₀_sp : ∀ a : Fin (N - 1), s₀ (speciesIdx a) = (b a).1 := fun a ↦ by simp [s₀, a.2]
      have hs₀_le : ∀ A : Fin N, s₀ A ≤ ζ A := fun A ↦ by
        rcases eq_speciesIdx_or_eq_holeIdx A with ⟨a, rfl⟩ | rfl
        · rw [hs₀_sp a]; exact Nat.lt_succ_iff.mp (b a).2
        · rw [siteOccupation_hole_eq s₀, siteOccupation_hole_eq ζ]; simp only [hs₀_sp]
          have hadd : ∑ a : Fin (N - 1), (ζ (speciesIdx a) - (b a).1 + (b a).1) =
              ∑ a : Fin (N - 1), ζ (speciesIdx a) :=
            sum_congr rfl fun a _ ↦ Nat.sub_add_cancel (Nat.lt_succ_iff.mp (b a).2)
          rw [sum_add_distrib] at hadd; have hζ_le := siteOccupation_sum_species_le ζ; omega
      rw [sum_eq_single s₀, ite_true ⟨hs₀_le, hs₀_sp⟩]
      · intro s _ hne; refine ite_false fun ⟨_, hsp⟩ ↦ hne ?_
        ext A; rcases eq_speciesIdx_or_eq_holeIdx A with ⟨a, rfl⟩ | rfl
        · rw [hsp a, hs₀_sp a]
        · rw [siteOccupation_hole_eq s, siteOccupation_hole_eq s₀]; simp [hsp, hs₀_sp]
      · exact fun hm ↦ (hm (mem_univ s₀)).elim
    · have hF0 : F (fun a ↦ (b a).1) = 0 := by
        rcases not_and_or.mp hvalid with hgt₁ | hgt₂
        · obtain ⟨a, ha⟩ : ∃ a : Fin (N - 1), nx (speciesIdx a) < (b a).1 := by
            by_contra! hall
            exact hgt₁ ((sum_le_sum fun a _ ↦ hall a).trans (siteOccupation_sum_species_le nx))
          exact prod_eq_zero (mem_univ a) (by simp [Nat.choose_eq_zero_of_lt ha])
        · obtain ⟨a, ha⟩ : ∃ a : Fin (N - 1), ny (speciesIdx a) < ζ (speciesIdx a) - (b a).1 := by
            by_contra! hall
            exact hgt₂ ((sum_le_sum fun a _ ↦ hall a).trans (siteOccupation_sum_species_le ny))
          exact prod_eq_zero (mem_univ a) (by simp [Nat.choose_eq_zero_of_lt ha])
      rw [hF0]; exact sum_eq_zero fun _ _ ↦ by split_ifs <;> rfl
  rw [hbox_eq]
  have hprod_sum : (∑ b : ∀ a : Fin (N - 1), Fin (ζ (speciesIdx a) + 1), F (fun a ↦ (b a).1)) =
      ∏ a : Fin (N - 1), ((ε (speciesIdx a)).choose (ζ (speciesIdx a)) : ℝ) := by
    rw [← Fintype.prod_sum (fun (a : Fin (N - 1)) (j : Fin (ζ (speciesIdx a) + 1)) ↦
      ((nx (speciesIdx a)).choose j.1 : ℝ) *
        ((ny (speciesIdx a)).choose (ζ (speciesIdx a) - j.1) : ℝ))]
    refine prod_congr rfl fun a _ ↦ ?_
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ ((nx (speciesIdx a)).choose j : ℝ) *
      ((ny (speciesIdx a)).choose (ζ (speciesIdx a) - j) : ℝ)) (ζ (speciesIdx a) + 1)]
    have hv := congrArg (Nat.cast (R := ℝ))
      (Nat.add_choose_eq (nx (speciesIdx a)) (ny (speciesIdx a)) (ζ (speciesIdx a)))
    rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hv; push_cast at hv; simpa [ε] using hv.symm
  rw [hprod_sum, ← multinomial_mul_singleSiteDualityFactor_eq_prod_choose ε ζ,
    mul_div_cancel_left₀ _ hmult_ζ]

private lemma sum_dite_sub_mul_thermalizationPMF {N ν : ℕ} (nx ny : SiteOccupation N ν) (C D : ℝ)
    (F₁ F₂ : (r : SiteOccupation N ν) → (∀ A : Fin N, r A ≤ nx A + ny A) → ℝ) :
    (∑ r : SiteOccupation N ν, if h : ∀ A : Fin N, r A ≤ nx A + ny A then
      (C * (F₁ r h * F₂ r h) - D) * thermalizationPMF (bondSumOccupation nx ny) r else 0) =
      C * (∑ r : SiteOccupation N ν, if h : ∀ A : Fin N, r A ≤ nx A + ny A then
        thermalizationPMF (bondSumOccupation nx ny) r * F₁ r h * F₂ r h else 0) - D := by
  have hterm : ∀ r : SiteOccupation N ν,
      (if h : ∀ A : Fin N, r A ≤ nx A + ny A then
        (C * (F₁ r h * F₂ r h) - D) * thermalizationPMF (bondSumOccupation nx ny) r else 0) =
      C * (if h : ∀ A : Fin N, r A ≤ nx A + ny A then
        thermalizationPMF (bondSumOccupation nx ny) r * F₁ r h * F₂ r h else 0) -
        D * thermalizationPMF (bondSumOccupation nx ny) r := fun r ↦ by
    by_cases h : ∀ A : Fin N, r A ≤ nx A + ny A
    · rw [dite_true h, dite_true h]; ring
    · have h0 : thermalizationPMF (bondSumOccupation nx ny) r = 0 := by
        rw [thermalizationPMF_apply]; exact ite_false fun hc ↦ h fun A ↦ by simpa using hc A
      rw [dite_false h, dite_false h, h0]; ring
  simp_rw [hterm]
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, sum_thermalizationPMF_eq_one, mul_one]

theorem thermalizedBondGeneratorLinear_duality {L N ν : ℕ} [NeZero N]
    (ρLeft ρRight : Fin (N - 1) → ℝ) (x y : Fin L)
    (n : StirringConfig (Fin L) N ν) (ξ : ChainDualConfig L N ν) :
    thermalizedBondGeneratorLinear x y (fun m ↦ chainDualityFunc ρLeft ρRight m ξ) n =
      dualThermalizedBondGeneratorLinear x y (fun η ↦ chainDualityFunc ρLeft ρRight n η) ξ := by
  by_cases hxy : x = y
  · subst hxy
    simp [thermalizedBondGeneratorLinear_apply, dualThermalizedBondGeneratorLinear_apply,
      dualReplaceBondSites]
  · set rest : Finset (Fin L) := (univ.erase x).erase y
    set C : ℝ := (∏ a : Fin (N - 1), ρLeft a ^ ξ.left a) *
      (∏ z ∈ rest, singleSiteDualityFactor (n z) (ξ.bulk z)) *
      (∏ a : Fin (N - 1), ρRight a ^ ξ.right a)
    have hfac : ∀ (m : StirringConfig (Fin L) N ν) (η : ChainDualConfig L N ν),
        η.left = ξ.left → η.right = ξ.right →
        (∀ z ∈ rest, m z = n z) → (∀ z ∈ rest, η.bulk z = ξ.bulk z) →
        chainDualityFunc ρLeft ρRight m η =
          C * (singleSiteDualityFactor (m x) (η.bulk x) *
            singleSiteDualityFactor (m y) (η.bulk y)) := fun m η hL hR hm hη ↦ by
      rw [chainDualityFunc_apply, hL, hR,
        ← mul_prod_erase univ (fun z ↦ singleSiteDualityFactor (m z) (η.bulk z)) (mem_univ x),
        ← mul_prod_erase (univ.erase x) (fun z ↦ singleSiteDualityFactor (m z) (η.bulk z))
          (mem_erase.mpr ⟨Ne.symm hxy, mem_univ y⟩),
        show (∏ z ∈ rest, singleSiteDualityFactor (m z) (η.bulk z)) =
          ∏ z ∈ rest, singleSiteDualityFactor (n z) (ξ.bulk z) from
          prod_congr rfl fun z hz ↦ by rw [hm z hz, hη z hz]]
      dsimp only [C]; ring
    have hlhs : thermalizedBondGeneratorLinear x y
        (fun m ↦ chainDualityFunc ρLeft ρRight m ξ) n =
        C * (∑ r : SiteOccupation N ν, if h : ∀ A : Fin N, r A ≤ n x A + n y A then
          thermalizationPMF (bondSumOccupation (n x) (n y)) r *
            singleSiteDualityFactor r (ξ.bulk x) *
            singleSiteDualityFactor
              (bondSubOccupation (bondSumOccupation (n x) (n y)) r (le_bondSumOccupation h))
              (ξ.bulk y) else 0) - chainDualityFunc ρLeft ρRight n ξ := by
      rw [thermalizedBondGeneratorLinear_apply, ← sum_dite_sub_mul_thermalizationPMF]
      refine sum_congr rfl fun r _ ↦ dite_congr rfl (fun h ↦ ?_) fun _ ↦ rfl
      rw [hfac (replaceBondSites n x y r h) ξ rfl rfl
        (fun z hz ↦ replaceBondSites_other n
          (mem_erase.mp (mem_of_mem_erase hz)).1 (mem_erase.mp hz).1 r h) (fun _ _ ↦ rfl),
        replaceBondSites_left n hxy r h,
        replaceBondSites_right n hxy r h (le_bondSumOccupation h)]
    have hrhs : dualThermalizedBondGeneratorLinear x y
        (fun η ↦ chainDualityFunc ρLeft ρRight n η) ξ =
        C * (∑ s : SiteOccupation N ν, if h : ∀ A : Fin N, s A ≤ ξ.bulk x A + ξ.bulk y A then
          thermalizationPMF (bondSumOccupation (ξ.bulk x) (ξ.bulk y)) s *
            singleSiteDualityFactor (n x) s *
            singleSiteDualityFactor (n y)
              (bondSubOccupation (bondSumOccupation (ξ.bulk x) (ξ.bulk y)) s
                (le_bondSumOccupation h)) else 0) - chainDualityFunc ρLeft ρRight n ξ := by
      rw [dualThermalizedBondGeneratorLinear_apply, ← sum_dite_sub_mul_thermalizationPMF]
      refine sum_congr rfl fun s _ ↦ dite_congr rfl (fun h ↦ ?_) fun _ ↦ rfl
      rw [hfac n (dualReplaceBondSites ξ x y s h) rfl rfl (fun _ _ ↦ rfl)
        (fun z hz ↦ replaceBondSites_other ξ.bulk
          (mem_erase.mp (mem_of_mem_erase hz)).1 (mem_erase.mp hz).1 s h),
        dualReplaceBondSites_bulk, replaceBondSites_left ξ.bulk hxy s h,
        replaceBondSites_right ξ.bulk hxy s h (le_bondSumOccupation h)]
    rw [hlhs, hrhs, sum_thermalizationPMF_singleSiteDualityFactor_left,
      sum_thermalizationPMF_singleSiteDualityFactor_right]

private lemma sum_singleSiteDualityFactor_mul_siteMultinomialPMF {N ν : ℕ} [NeZero N]
    {γ : Fin N → ℝ} (hγ : totalReservoirRate γ ≠ 0) (ξx : SiteOccupation N ν) :
    (∑ r : SiteOccupation N ν,
      singleSiteDualityFactor r ξx * siteMultinomialPMF ν (reservoirDensity γ) r) =
      ∏ a : Fin (N - 1), reservoirDensity γ (speciesIdx a) ^ ξx (speciesIdx a) := by
  set ρ := reservoirDensity γ
  have hterm : ∀ r : SiteOccupation N ν,
      singleSiteDualityFactor r ξx * siteMultinomialPMF ν ρ r =
        if h : ∀ A : Fin N, speciesPart ξx A ≤ r A then
          (∏ a : Fin (N - 1), ρ (speciesIdx a) ^ ξx (speciesIdx a)) *
            siteMultinomialPMF (ν - ∑ a : Fin (N - 1), ξx (speciesIdx a)) ρ
              (subSpeciesPart r ξx h)
        else 0 := fun r ↦ by
    rw [siteMultinomialPMF_def, ← mul_assoc, mul_comm (singleSiteDualityFactor r ξx),
      multinomial_mul_singleSiteDualityFactor_eq_sub r ξx]
    by_cases h : ∀ A : Fin N, speciesPart ξx A ≤ r A
    · rw [dite_true h, dite_true h, siteMultinomialPMF_def]
      have hpow : (∏ A : Fin N, ρ A ^ r A) =
          (∏ a : Fin (N - 1), ρ (speciesIdx a) ^ ξx (speciesIdx a)) *
            ∏ A : Fin N, ρ A ^ subSpeciesPart r ξx h A := by
        have h1 : ∀ A : Fin N, ρ A ^ r A =
            ρ A ^ speciesPart ξx A * ρ A ^ subSpeciesPart r ξx h A := fun A ↦ by
          rw [← pow_add]; congr 1; exact (Nat.add_sub_of_le (h A)).symm
        simp_rw [h1]; rw [prod_mul_distrib]; congr 1
        rw [prod_fin_eq_prod_speciesIdx_mul_holeIdx, speciesPart_holeIdx, pow_zero, mul_one]
        exact prod_congr rfl fun a _ ↦ by rw [speciesPart_speciesIdx]
      rw [hpow]; ring
    · rw [dite_false h, dite_false h, zero_mul]
  simp_rw [hterm]
  rw [sum_shift_speciesPart ξx fun r' ↦
      (∏ a : Fin (N - 1), ρ (speciesIdx a) ^ ξx (speciesIdx a)) *
        siteMultinomialPMF (ν - ∑ a : Fin (N - 1), ξx (speciesIdx a)) ρ r',
    ← mul_sum, sum_siteMultinomialPMF, sum_reservoirDensity hγ, one_pow, mul_one]

private lemma boundary_duality_sum_update {L N ν : ℕ} [NeZero N]
    (ρLeft ρRight : Fin (N - 1) → ℝ) {γ : Fin N → ℝ} (hγ : totalReservoirRate γ ≠ 0) (x₀ : Fin L)
    (n : StirringConfig (Fin L) N ν) (ξ : ChainDualConfig L N ν) :
    (∑ r : SiteOccupation N ν, (chainDualityFunc ρLeft ρRight (Function.update n x₀ r) ξ -
        chainDualityFunc ρLeft ρRight n ξ) * siteMultinomialPMF ν (reservoirDensity γ) r) =
      ((∏ a : Fin (N - 1), ρLeft a ^ ξ.left a) *
        (∏ x ∈ univ.erase x₀, singleSiteDualityFactor (n x) (ξ.bulk x)) *
        (∏ a : Fin (N - 1), ρRight a ^ ξ.right a)) *
        (∏ a : Fin (N - 1), reservoirDensity γ (speciesIdx a) ^ ξ.bulk x₀ (speciesIdx a)) -
        chainDualityFunc ρLeft ρRight n ξ := by
  simp_rw [sub_mul]
  rw [sum_sub_distrib, ← mul_sum, sum_siteMultinomialPMF, sum_reservoirDensity hγ, one_pow, mul_one]
  congr 1
  set C₀ : ℝ := (∏ a : Fin (N - 1), ρLeft a ^ ξ.left a) *
    (∏ x ∈ univ.erase x₀, singleSiteDualityFactor (n x) (ξ.bulk x)) *
    (∏ a : Fin (N - 1), ρRight a ^ ξ.right a)
  have hfac : ∀ r : SiteOccupation N ν,
      chainDualityFunc ρLeft ρRight (Function.update n x₀ r) ξ *
        siteMultinomialPMF ν (reservoirDensity γ) r =
        C₀ * (singleSiteDualityFactor r (ξ.bulk x₀) *
          siteMultinomialPMF ν (reservoirDensity γ) r) := fun r ↦ by
    rw [chainDualityFunc_apply, ← mul_prod_erase univ
      (fun x ↦ singleSiteDualityFactor (Function.update n x₀ r x) (ξ.bulk x)) (mem_univ x₀),
      Function.update_self, show (∏ x ∈ univ.erase x₀, singleSiteDualityFactor
        (Function.update n x₀ r x) (ξ.bulk x)) = ∏ x ∈ univ.erase x₀,
        singleSiteDualityFactor (n x) (ξ.bulk x) from prod_congr rfl fun x hx ↦ by
        rw [Function.update_of_ne (ne_of_mem_erase hx)]]
    dsimp only [C₀]; ring
  simp_rw [hfac]
  rw [← mul_sum, sum_singleSiteDualityFactor_mul_siteMultinomialPMF hγ (ξ.bulk x₀)]

private lemma prod_update_allHoles_dualityFactor {L N ν : ℕ} [NeZero N]
    (n b : StirringConfig (Fin L) N ν) (x₀ : Fin L) :
    (∏ x : Fin L, singleSiteDualityFactor (n x) (Function.update b x₀ (allHolesOccupation N ν) x)) =
      ∏ x ∈ univ.erase x₀, singleSiteDualityFactor (n x) (b x) := by
  rw [← mul_prod_erase univ
      (fun x ↦ singleSiteDualityFactor (n x) (Function.update b x₀ (allHolesOccupation N ν) x))
      (mem_univ x₀), Function.update_self, singleSiteDualityFactor_allHolesOccupation, one_mul]
  exact prod_congr rfl fun x hx ↦ by rw [Function.update_of_ne (ne_of_mem_erase hx)]

/-- Left boundary duality for the thermalized multispecies stirring process. -/
theorem thermalizedLeftGeneratorLinear_duality {L N ν : ℕ} [NeZero L] [NeZero N]
    {α : Fin N → ℝ} (hα : totalReservoirRate α ≠ 0) (ρRight : Fin (N - 1) → ℝ)
    (n : StirringConfig (Fin L) N ν) (ξ : ChainDualConfig L N ν) :
    let ρLeft : Fin (N - 1) → ℝ := fun a ↦ reservoirDensity α (speciesIdx a)
    thermalizedLeftGeneratorLinear α (fun m ↦ chainDualityFunc ρLeft ρRight m ξ) n =
      dualThermalizedLeftGeneratorLinear (fun η ↦ chainDualityFunc ρLeft ρRight n η) ξ := by
  intro ρLeft
  rw [thermalizedLeftGeneratorLinear_apply, dualThermalizedLeftGeneratorLinear_apply,
    boundary_duality_sum_update ρLeft ρRight hα 0 n ξ]; congr 1
  rw [chainDualityFunc_apply, dualThermalizedAbsorbLeft_bulk, dualThermalizedAbsorbLeft_right,
    prod_update_allHoles_dualityFactor, ← show (∏ a : Fin (N - 1), ρLeft a ^ ξ.left a) *
      (∏ a : Fin (N - 1), ρLeft a ^ ξ.bulk 0 (speciesIdx a)) =
      ∏ a : Fin (N - 1), ρLeft a ^ (dualThermalizedAbsorbLeft ξ).left a by
      rw [← prod_mul_distrib]; exact prod_congr rfl fun a _ ↦ by
        rw [dualThermalizedAbsorbLeft_left, pow_add]]
  dsimp only [ρLeft]; ring

/-- Right boundary duality for the thermalized multispecies stirring process. -/
theorem thermalizedRightGeneratorLinear_duality {L N ν : ℕ} [NeZero L] [NeZero N]
    (ρLeft : Fin (N - 1) → ℝ) {β : Fin N → ℝ} (hβ : totalReservoirRate β ≠ 0)
    (n : StirringConfig (Fin L) N ν) (ξ : ChainDualConfig L N ν) :
    let ρRight : Fin (N - 1) → ℝ := fun a ↦ reservoirDensity β (speciesIdx a)
    thermalizedRightGeneratorLinear β (fun m ↦ chainDualityFunc ρLeft ρRight m ξ) n =
      dualThermalizedRightGeneratorLinear (fun η ↦ chainDualityFunc ρLeft ρRight n η) ξ := by
  intro ρRight
  let xL : Fin L := ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩
  rw [thermalizedRightGeneratorLinear_apply, dualThermalizedRightGeneratorLinear_apply,
    boundary_duality_sum_update ρLeft ρRight hβ xL n ξ]; congr 1
  rw [chainDualityFunc_apply, dualThermalizedAbsorbRight_left, dualThermalizedAbsorbRight_bulk]
  change _ = (∏ a : Fin (N - 1), ρLeft a ^ ξ.left a) *
    (∏ x : Fin L, singleSiteDualityFactor (n x)
      (Function.update ξ.bulk xL (allHolesOccupation N ν) x)) *
    (∏ a : Fin (N - 1), ρRight a ^ (dualThermalizedAbsorbRight ξ).right a)
  rw [prod_update_allHoles_dualityFactor, ← show (∏ a : Fin (N - 1), ρRight a ^ ξ.right a) *
      (∏ a : Fin (N - 1), ρRight a ^ ξ.bulk xL (speciesIdx a)) =
      ∏ a : Fin (N - 1), ρRight a ^ (dualThermalizedAbsorbRight ξ).right a by
      rw [← prod_mul_distrib]; exact prod_congr rfl fun a _ ↦ by
        rw [dualThermalizedAbsorbRight_right]; exact (pow_add _ _ _).symm]
  dsimp only [ρRight]; ring

/-- Absorbing generator duality for the boundary-driven thermalized multispecies stirring process
whenever $|\alpha| \neq 0$ and $|\beta| \neq 0$. -/
theorem prop_thermalized_duality_generator {L N ν : ℕ} [NeZero L] [NeZero N]
    {α β : Fin N → ℝ} (hα : totalReservoirRate α ≠ 0) (hβ : totalReservoirRate β ≠ 0)
    (n : StirringConfig (Fin L) N ν) (ξ : ChainDualConfig L N ν) :
    let ρLeft : Fin (N - 1) → ℝ := fun a ↦ reservoirDensity α (speciesIdx a)
    let ρRight : Fin (N - 1) → ℝ := fun a ↦ reservoirDensity β (speciesIdx a)
    thermalizedGeneratorLinear α β (fun m ↦ chainDualityFunc ρLeft ρRight m ξ) n =
      dualThermalizedGeneratorLinear (fun η ↦ chainDualityFunc ρLeft ρRight n η) ξ := by
  intro ρLeft ρRight
  rw [thermalizedGeneratorLinear_apply, dualThermalizedGeneratorLinear_apply,
    thermalizedLeftGeneratorLinear_duality hα ρRight n ξ,
    thermalizedRightGeneratorLinear_duality ρLeft hβ n ξ]; congr 2
  exact sum_congr rfl fun i _ ↦
    thermalizedBondGeneratorLinear_duality ρLeft ρRight ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ n ξ

/-! ### 5. Finite-sector dual Markov generator and continuous-time semigroup duality -/

private lemma sum_update_allHoles_species {L N ν : ℕ} [NeZero N] (b : StirringConfig (Fin L) N ν)
    (x₀ : Fin L) (a : Fin (N - 1)) :
    (∑ x : Fin L, Function.update b x₀ (allHolesOccupation N ν) x (speciesIdx a)) +
      b x₀ (speciesIdx a) = ∑ x : Fin L, b x (speciesIdx a) := by
  rw [← add_sum_erase univ
      (fun x ↦ Function.update b x₀ (allHolesOccupation N ν) x (speciesIdx a)) (mem_univ x₀),
    ← add_sum_erase univ (fun x ↦ b x (speciesIdx a)) (mem_univ x₀),
    Function.update_self, allHolesOccupation_apply, show ∑ x ∈ univ.erase x₀,
      Function.update b x₀ (allHolesOccupation N ν) x (speciesIdx a) =
      ∑ x ∈ univ.erase x₀, b x (speciesIdx a) from
      sum_congr rfl fun x hx ↦ by rw [Function.update_of_ne (ne_of_mem_erase hx)]]
  simp only [speciesIdx_ne_holeIdx, ↓reduceIte, zero_add]; omega

theorem chainDualTotalSpeciesCount_dualThermalizedAbsorbLeft {L N ν : ℕ} [NeZero L] [NeZero N]
    (ξ : ChainDualConfig L N ν) (a : Fin (N - 1)) :
    chainDualTotalSpeciesCount (dualThermalizedAbsorbLeft ξ) a =
      chainDualTotalSpeciesCount ξ a := by
  have h := sum_update_allHoles_species ξ.bulk 0 a
  rw [chainDualTotalSpeciesCount_apply, chainDualTotalSpeciesCount_apply,
    dualThermalizedAbsorbLeft_left, dualThermalizedAbsorbLeft_bulk,
    dualThermalizedAbsorbLeft_right]; omega

theorem chainDualTotalSpeciesCount_dualThermalizedAbsorbRight {L N ν : ℕ} [NeZero L] [NeZero N]
    (ξ : ChainDualConfig L N ν) (a : Fin (N - 1)) :
    chainDualTotalSpeciesCount (dualThermalizedAbsorbRight ξ) a =
      chainDualTotalSpeciesCount ξ a := by
  let xL : Fin L := ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩
  have h := sum_update_allHoles_species ξ.bulk xL a
  rw [chainDualTotalSpeciesCount_apply, chainDualTotalSpeciesCount_apply,
    dualThermalizedAbsorbRight_left, dualThermalizedAbsorbRight_bulk,
    dualThermalizedAbsorbRight_right]
  change ξ.left a + (∑ x : Fin L, Function.update ξ.bulk xL (allHolesOccupation N ν) x
      (speciesIdx a)) + (ξ.right a + ξ.bulk xL (speciesIdx a)) = _; omega

theorem chainDualTotalSpeciesCount_dualReplaceBondSites {L N ν : ℕ}
    (ξ : ChainDualConfig L N ν) (x y : Fin L) (s : SiteOccupation N ν)
    (h : ∀ A : Fin N, s A ≤ ξ.bulk x A + ξ.bulk y A) (a : Fin (N - 1)) :
    chainDualTotalSpeciesCount (dualReplaceBondSites ξ x y s h) a =
      chainDualTotalSpeciesCount ξ a := by
  simp [chainDualTotalSpeciesCount_apply, sum_replaceBondSites_eq]

private abbrev DualThermalizedJumpIdx (L N ν : ℕ) : Type :=
  Unit ⊕ (Fin (L - 1) × SiteOccupation N ν) ⊕ Unit

private noncomputable def dualThermalizedJumpRate {L N ν : ℕ}
    (ξ : ChainDualConfig L N ν) : DualThermalizedJumpIdx L N ν → ℝ
  | Sum.inl () => 1
  | Sum.inr (Sum.inl (i, s)) =>
      let x : Fin L := ⟨i.1, by omega⟩; let y : Fin L := ⟨i.1 + 1, by omega⟩
      if ∀ A : Fin N, s A ≤ ξ.bulk x A + ξ.bulk y A then
        thermalizationPMF (bondSumOccupation (ξ.bulk x) (ξ.bulk y)) s else 0
  | Sum.inr (Sum.inr ()) => 1

private def dualThermalizedJumpStep {L N ν : ℕ} [NeZero L] [NeZero N]
    (ξ : ChainDualConfig L N ν) : DualThermalizedJumpIdx L N ν → ChainDualConfig L N ν
  | Sum.inl () => dualThermalizedAbsorbLeft ξ
  | Sum.inr (Sum.inl (i, s)) =>
      let x : Fin L := ⟨i.1, by omega⟩; let y : Fin L := ⟨i.1 + 1, by omega⟩
      if h : ∀ A : Fin N, s A ≤ ξ.bulk x A + ξ.bulk y A then dualReplaceBondSites ξ x y s h else ξ
  | Sum.inr (Sum.inr ()) => dualThermalizedAbsorbRight ξ

/-- Off-diagonal jump rate kernel for the dual thermalized process on `ChainDualConfig L N ν`. -/
noncomputable def dualThermalizedRateKernel {L N ν : ℕ} [NeZero L] [NeZero N]
    (ξ η : ChainDualConfig L N ν) : ℝ :=
  ∑ idx : DualThermalizedJumpIdx L N ν,
    if η = dualThermalizedJumpStep ξ idx then dualThermalizedJumpRate ξ idx else 0

/-- Finite-sector Markov generator matrix of the dual thermalized process. -/
noncomputable def dualThermalizedSectorMatrix {L N ν : ℕ} [NeZero L] [NeZero N]
    (c : Fin (N - 1) → ℕ) : Matrix (ChainDualSector L N ν c) (ChainDualSector L N ν c) ℝ :=
  sectorJumpGenerator dualThermalizedRateKernel

theorem dualThermalizedSectorMatrix_def {L N ν : ℕ} [NeZero L] [NeZero N] (c : Fin (N - 1) → ℕ) :
    dualThermalizedSectorMatrix (L := L) (N := N) (ν := ν) c =
      sectorJumpGenerator dualThermalizedRateKernel := by rfl

theorem isMarkovGenerator_dualThermalizedSectorMatrix {L N ν : ℕ} [NeZero L] [NeZero N]
    (c : Fin (N - 1) → ℕ) :
    (dualThermalizedSectorMatrix (L := L) (N := N) (ν := ν) c).IsMarkovGenerator := by
  refine isMarkovGenerator_sectorJumpGenerator fun u v _ ↦ sum_nonneg fun idx _ ↦ ?_
  split_ifs
  · rcases idx with ⟨⟩ | ⟨i, s⟩ | ⟨⟩
    · exact zero_le_one
    · dsimp only [dualThermalizedJumpRate]; split_ifs; exacts [thermalizationPMF_nonneg _ _, le_rfl]
    · exact zero_le_one
  · exact le_rfl

@[simp, grind =] theorem dualThermalizedSectorMatrix_mulVec_apply {L N ν : ℕ} [NeZero L] [NeZero N]
    (c : Fin (N - 1) → ℕ) (f : ChainDualConfig L N ν → ℝ) (u : ChainDualSector L N ν c) :
    (dualThermalizedSectorMatrix c *ᵥ (f ∘ Subtype.val)) u =
      dualThermalizedGeneratorLinear f u.1 := by
  rw [dualThermalizedSectorMatrix_def]
  have hmul := sectorJumpGenerator_mulVec_apply
    (P := fun ξ : ChainDualConfig L N ν ↦ ∀ a : Fin (N - 1), chainDualTotalSpeciesCount ξ a = c a)
    dualThermalizedJumpRate dualThermalizedJumpStep (fun ξ idx hP _ _ a ↦ by
      rcases idx with ⟨⟩ | ⟨i, s⟩ | ⟨⟩
      · dsimp only [dualThermalizedJumpStep]
        rw [chainDualTotalSpeciesCount_dualThermalizedAbsorbLeft, hP a]
      · dsimp only [dualThermalizedJumpStep]; split_ifs with h
        · rw [chainDualTotalSpeciesCount_dualReplaceBondSites, hP a]
        · exact hP a
      · dsimp only [dualThermalizedJumpStep]
        rw [chainDualTotalSpeciesCount_dualThermalizedAbsorbRight, hP a]) f u
  change (sectorJumpGenerator dualThermalizedRateKernel *ᵥ (f ∘ Subtype.val)) u = _
  rw [show dualThermalizedRateKernel = fun ξ η : ChainDualConfig L N ν ↦
      ∑ idx : DualThermalizedJumpIdx L N ν,
        if η = dualThermalizedJumpStep ξ idx then dualThermalizedJumpRate ξ idx else 0 from rfl,
    hmul]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_prod_type,
    dualThermalizedGeneratorLinear_apply, dualThermalizedLeftGeneratorLinear_apply,
    dualThermalizedRightGeneratorLinear_apply, add_assoc]
  congr 1; · simp [dualThermalizedJumpRate, dualThermalizedJumpStep]
  congr 1
  · refine sum_congr rfl fun i _ ↦ ?_
    rw [dualThermalizedBondGeneratorLinear_apply]; refine sum_congr rfl fun s _ ↦ ?_
    dsimp only [dualThermalizedJumpRate, dualThermalizedJumpStep]; split_ifs with h <;> ring
  · simp [dualThermalizedJumpRate, dualThermalizedJumpStep]

theorem dualThermalizedSectorMatrix_of_isChainDualAbsorbed {L N ν : ℕ} [NeZero L] [NeZero N]
    {c : Fin (N - 1) → ℕ} {u : ChainDualSector L N ν c} (hAbs : IsChainDualAbsorbed u.1)
    (v : ChainDualSector L N ν c) : dualThermalizedSectorMatrix c u v = 0 := by
  have hsp := (isChainDualAbsorbed_iff u.1).mp hAbs
  have hhole : ∀ x : Fin L, u.1.bulk x = allHolesOccupation N ν := fun x ↦
    (siteOccupation_eq_allHolesOccupation_iff (u.1.bulk x)).mpr (hsp x)
  have hvec := dualThermalizedSectorMatrix_mulVec_apply c
    (fun η ↦ if η = v.1 then (1 : ℝ) else 0) u
  have hlhs : (dualThermalizedSectorMatrix c *ᵥ
      ((fun η : ChainDualConfig L N ν ↦ if η = v.1 then (1 : ℝ) else 0) ∘ Subtype.val)) u =
      dualThermalizedSectorMatrix c u v := by
    simp only [mulVec, dotProduct, Function.comp_apply]; rw [sum_eq_single v]
    · simp
    · intro w _ hw; simp [show w.1 ≠ v.1 from fun hEq ↦ hw (Subtype.ext hEq)]
    · exact fun hv ↦ (hv (mem_univ v)).elim
  rw [← hlhs, hvec, dualThermalizedGeneratorLinear_apply,
    dualThermalizedLeftGeneratorLinear_apply, dualThermalizedRightGeneratorLinear_apply]
  have hL : dualThermalizedAbsorbLeft u.1 = u.1 := by
    refine ChainDualConfig.ext (funext fun a ↦ by simp [hsp 0 a]) ?_ rfl
    ext x A; by_cases hx : x = 0; · subst hx; simp [hhole 0]
    · rw [dualThermalizedAbsorbLeft_bulk, Function.update_of_ne hx]
  have hR : dualThermalizedAbsorbRight u.1 = u.1 := by
    let xL : Fin L := ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩
    refine ChainDualConfig.ext rfl ?_ (funext fun a ↦ by
      rw [dualThermalizedAbsorbRight_right]
      change u.1.right a + u.1.bulk xL (speciesIdx a) = u.1.right a; rw [hsp xL a, add_zero])
    ext x A; rw [dualThermalizedAbsorbRight_bulk]
    change Function.update u.1.bulk xL (allHolesOccupation N ν) x A = u.1.bulk x A
    by_cases hx : x = xL; · subst hx; rw [Function.update_self, hhole xL]
    · rw [Function.update_of_ne hx]
  have hB : ∀ i : Fin (L - 1),
      dualThermalizedBondGeneratorLinear ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩
        (fun η ↦ if η = v.1 then (1 : ℝ) else 0) u.1 = 0 := fun i ↦ by
    let x : Fin L := ⟨i.1, by omega⟩; let y : Fin L := ⟨i.1 + 1, by omega⟩
    have hxy : x ≠ y := fun h ↦ by have hv := congrArg Fin.val h; dsimp [x, y] at hv; omega
    rw [dualThermalizedBondGeneratorLinear_apply]; refine sum_eq_zero fun s _ ↦ ?_
    by_cases h : ∀ A : Fin N, s A ≤ u.1.bulk x A + u.1.bulk y A
    · have hs : s = allHolesOccupation N ν := (siteOccupation_eq_allHolesOccupation_iff s).mpr
        fun a ↦ by have ha := h (speciesIdx a); rw [hsp x a, hsp y a] at ha; omega
      have hsub : bondSubOccupation (bondSumOccupation (u.1.bulk x) (u.1.bulk y)) s
          (le_bondSumOccupation h) = allHolesOccupation N ν :=
        (siteOccupation_eq_allHolesOccupation_iff _).mpr fun a ↦ by
          rw [bondSubOccupation_apply, bondSumOccupation_apply, hsp x a, hsp y a]; omega
      have hstep : dualReplaceBondSites u.1 x y s h = u.1 := by
        refine ChainDualConfig.ext rfl ?_ rfl; ext z A; rw [dualReplaceBondSites_bulk]
        by_cases hzx : z = x; · subst hzx; rw [replaceBondSites_left _ hxy, hs, hhole x]
        by_cases hzy : z = y
        · subst hzy; rw [replaceBondSites_right _ hxy _ _ (le_bondSumOccupation h), hsub, hhole y]
        · rw [replaceBondSites_other _ hzx hzy]
      rw [dite_true h, hstep, sub_self, zero_mul]
    · rw [dite_false h]
  simp [hL, hR, hB]

/-- Finite-sector duality matrix restricting `chainDualityFunc` to `ChainDualSector L N ν c`. -/
noncomputable def thermalizedSectorDualityMatrix {L N ν : ℕ}
    (α β : Fin N → ℝ) (c : Fin (N - 1) → ℕ) :
    Matrix (StirringConfig (Fin L) N ν) (ChainDualSector L N ν c) ℝ :=
  Matrix.of fun n u ↦ chainDualityFunc (fun a ↦ reservoirDensity α (speciesIdx a))
    (fun a ↦ reservoirDensity β (speciesIdx a)) n u.1

@[simp, grind =] theorem thermalizedSectorDualityMatrix_apply {L N ν : ℕ}
    (α β : Fin N → ℝ) (c : Fin (N - 1) → ℕ)
    (n : StirringConfig (Fin L) N ν) (u : ChainDualSector L N ν c) :
    thermalizedSectorDualityMatrix α β c n u =
      chainDualityFunc (fun a ↦ reservoirDensity α (speciesIdx a))
        (fun a ↦ reservoirDensity β (speciesIdx a)) n u.1 := by rfl

theorem isDualOperator_thermalizedGeneratorMatrix {L N ν : ℕ} [NeZero L] [NeZero N]
    {α β : Fin N → ℝ} (hα : totalReservoirRate α ≠ 0) (hβ : totalReservoirRate β ≠ 0)
    (c : Fin (N - 1) → ℕ) :
    IsDualOperator (thermalizedGeneratorMatrix (L := L) (ν := ν) α β)
      (dualThermalizedSectorMatrix c) (thermalizedSectorDualityMatrix α β c) := by
  rw [isDualOperator_iff_mulVec_eq]; intro n u
  change (thermalizedGeneratorMatrix α β *ᵥ
      fun m ↦ thermalizedSectorDualityMatrix α β c m u) n =
    (dualThermalizedSectorMatrix c *ᵥ
      ((fun η ↦ chainDualityFunc (fun a ↦ reservoirDensity α (speciesIdx a))
        (fun a ↦ reservoirDensity β (speciesIdx a)) n η) ∘ Subtype.val)) u
  rw [thermalizedGeneratorMatrix_mulVec_apply, dualThermalizedSectorMatrix_mulVec_apply]
  exact prop_thermalized_duality_generator hα hβ n u.1

theorem isDualOperator_exp_thermalizedGeneratorMatrix {L N ν : ℕ} [NeZero L] [NeZero N]
    {α β : Fin N → ℝ} (hα : totalReservoirRate α ≠ 0) (hβ : totalReservoirRate β ≠ 0)
    (c : Fin (N - 1) → ℕ) (t : ℝ) :
    IsDualOperator (NormedSpace.exp (t • thermalizedGeneratorMatrix (L := L) (ν := ν) α β))
      (NormedSpace.exp (t • dualThermalizedSectorMatrix c))
      (thermalizedSectorDualityMatrix α β c) :=
  IsDualOperator_exp_smul (isDualOperator_thermalizedGeneratorMatrix hα hβ c) t

theorem isExpectationDual_exp_thermalizedGeneratorMatrix {L N ν : ℕ} [NeZero L] [NeZero N]
    {α β : Fin N → ℝ} (hα : totalReservoirRate α ≠ 0) (hβ : totalReservoirRate β ≠ 0)
    (c : Fin (N - 1) → ℕ) :
    IsExpectationDual
      (fun t : ℝ ↦ NormedSpace.exp (t • thermalizedGeneratorMatrix (L := L) (ν := ν) α β))
      (fun t : ℝ ↦ NormedSpace.exp (t • dualThermalizedSectorMatrix c))
      (thermalizedSectorDualityMatrix α β c) :=
  isExpectationDual_exp_smul (isDualOperator_thermalizedGeneratorMatrix hα hβ c)

end Papers.arxiv_2312_15532

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Galanis, Alkis Kalavasis, Anthimos
   Vardis Kandiros, "Learning Hard-Constrained Models with One Sample", arXiv:2311.03332 (v1),
   https://arxiv.org/abs/2311.03332. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2311_03332.Defs

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Hard-SAT Non-Identifiability, NPL Derivatives, and Second-Moment Bound (`arXiv:2311.03332v1`)

This module formalizes the combinatorial non-identifiability construction and the analytical
properties of the Hard-SAT negative log-pseudo-likelihood (NPL) from Andreas Galanis, Alkis
Kalavasis, and Anthimos Vardis Kandiros, *"Learning Hard-Constrained Models with One Sample"*
(`arXiv:2311.03332v1`), under standard Lean axioms:

## Main declarations

- `Papers.«arxiv-2311.03332».nonIdFormula`, `Papers.«arxiv-2311.03332».hardSat_non_identifiable`,
  `Papers.«arxiv-2311.03332».hardSat_non_identifiable_of_logb`: explicit cyclic $k$-SAT formula
  with unique satisfying assignment, vanishing KL divergence across temperatures, and degree
  bound $d \ge k \cdot 2^{k-1}$.
- `Papers.«arxiv-2311.03332».hasDerivAt_hardSatNPL`,
  `Papers.«arxiv-2311.03332».hardSatNPLDeriv1_eq_sum_flippable`,
  `Papers.«arxiv-2311.03332».hasDerivAt_hardSatNPLDeriv1`,
  `Papers.«arxiv-2311.03332».hardSatNPLDeriv2_eq_sum_flippable`,
  `Papers.«arxiv-2311.03332».hardSatNPLDeriv1_eq_sum_condExp_sub`,
  `Papers.«arxiv-2311.03332».hardSatNPLDeriv2_eq_sum_variance`: closed-form and conditional
  expectation/variance expressions for the first and second derivatives of the Hard-SAT NPL.
- `Papers.«arxiv-2311.03332».hardSatNPLDeriv1_sq_exchangeable_identity`,
  `Papers.«arxiv-2311.03332».integral_hardSatNPLDeriv1_sq_le_of_isBoundedClauseSAT`,
  `Papers.«arxiv-2311.03332».integral_hardSatNPLDeriv1_sq_le`: Chatterjee's exchangeable-pairs
  identity and second-moment upper bound $\mathbf{E}[(\phi_1(\beta; \sigma))^2] \le k d n$.

## Source correspondence

- `output.tex` (`arXiv:2311.03332v1`):
  - Lemma 13 (`theorem: hard-sat non-identifiable`, lines 904–919): `nonIdFormula`,
    `hardSat_non_identifiable`, `hardSat_non_identifiable_of_logb`.
  - Lemma 14 (`lemma:derivatives hard-sat`) & Eq. `750` (lines 746–751, 928–973):
    `hardSatNPLDeriv1_eq_sum_condExp_sub`, `hardSatNPLDeriv2_eq_sum_variance`,
    `hardSatNPLDeriv1_eq_sum_flippable`, `hardSatNPLDeriv2_eq_sum_flippable`.
  - Lemma 7 (`lemma:upper_bound`) & Eq. `728` (`eq:main12321`, lines 708–741, 980–1036):
    `hardSatNPLDeriv1_sq_exchangeable_identity`,
    `integral_hardSatNPLDeriv1_sq_le_of_isBoundedClauseSAT`, `integral_hardSatNPLDeriv1_sq_le`.
-/

public section

open Finset Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2311_03332

/-! ### 1. Non-Identifiable Hard-SAT (`theorem: hard-sat non-identifiable`) -/

section NonIdentifiable

private def nonIdLit {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (i : Fin n)
    (p : Fin (k - 1) → Bool) : Option (Fin (k - 1)) → Fin n × Bool
  | none => (i, true)
  | some j => (i + ⟨j.1 + 1, by omega⟩, p j)

private lemma nonIdLit_fst_injective {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (i : Fin n)
    (p : Fin (k - 1) → Bool) : Function.Injective (fun x ↦ (nonIdLit hk1 hkn i p x).1) := by
  have : NeZero n := ⟨by omega⟩
  intro x₁ x₂ h
  cases x₁ with
  | none =>
    cases x₂ with
    | none => rfl
    | some j₂ =>
      simp only [nonIdLit, Fin.ext_iff, Fin.val_add] at h
      have hpos : 1 ≤ j₂.1 + 1 := Nat.succ_pos _
      have hlt : j₂.1 + 1 < n := by omega
      by_cases hsum : i.1 + (j₂.1 + 1) < n
      · rw [Nat.mod_eq_of_lt hsum] at h; omega
      · have hsub : i.1 + (j₂.1 + 1) - n < n := by omega
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsub] at h
        omega
  | some j₁ =>
    cases x₂ with
    | none =>
      simp only [nonIdLit, Fin.ext_iff, Fin.val_add] at h
      have hlt : j₁.1 + 1 < n := by omega
      by_cases hsum : i.1 + (j₁.1 + 1) < n
      · rw [Nat.mod_eq_of_lt hsum] at h; omega
      · have hsub : i.1 + (j₁.1 + 1) - n < n := by omega
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsub] at h
        omega
    | some j₂ =>
      simp only [nonIdLit] at h
      have hfin : (⟨j₁.1 + 1, by omega⟩ : Fin n) = ⟨j₂.1 + 1, by omega⟩ :=
        add_left_cancel h
      have hval : j₁.1 + 1 = j₂.1 + 1 := congrArg Fin.val hfin
      congr 1
      ext
      omega

/-- Explicit cyclic $k$-SAT clause on `Fin n` containing positive literal `(i, true)` and the
next `k - 1` cyclic variables with polarities `p`. -/
def nonIdClause {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (i : Fin n)
    (p : Fin (k - 1) → Bool) : CNFClause (Fin n) where
  lits := Finset.univ.image (nonIdLit hk1 hkn i p)
  nodupVars := by
    intro v b₁ b₂ h₁ h₂
    rcases Finset.mem_image.mp h₁ with ⟨x₁, _, hx₁⟩
    rcases Finset.mem_image.mp h₂ with ⟨x₂, _, hx₂⟩
    have hfst : (nonIdLit hk1 hkn i p x₁).1 = (nonIdLit hk1 hkn i p x₂).1 := by
      rw [hx₁, hx₂]
    have hx : x₁ = x₂ := nonIdLit_fst_injective hk1 hkn i p hfst
    subst hx
    have hsnd : (nonIdLit hk1 hkn i p x₁).2 = b₁ := by rw [hx₁]
    have hsnd' : (nonIdLit hk1 hkn i p x₁).2 = b₂ := by rw [hx₂]
    exact hsnd.symm.trans hsnd'

theorem nonIdClause_card {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (i : Fin n)
    (p : Fin (k - 1) → Bool) : (nonIdClause hk1 hkn i p).lits.card = k := by
  have hinj : Function.Injective (nonIdLit hk1 hkn i p) := fun x₁ x₂ h ↦
    nonIdLit_fst_injective hk1 hkn i p (congrArg Prod.fst h)
  rw [nonIdClause, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_option,
    Fintype.card_fin]
  omega

/-- Explicit cyclic $k$-SAT formula on `Fin n` whose unique satisfying assignment is
`fun _ ↦ true`. -/
noncomputable def nonIdFormula (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) : CNFFormula (Fin n) :=
  let _ : DecidableEq (CNFClause (Fin n)) := Classical.decEq _
  ⟨(Finset.univ : Finset (Fin n × (Fin (k - 1) → Bool))).image
    fun ip ↦ nonIdClause hk1 hkn ip.1 ip.2⟩

theorem nonIdFormula_clauses_def (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (nonIdFormula n k hk1 hkn).clauses =
      let _ : DecidableEq (CNFClause (Fin n)) := Classical.decEq _
      (Finset.univ : Finset (Fin n × (Fin (k - 1) → Bool))).image
        fun ip ↦ nonIdClause hk1 hkn ip.1 ip.2 := by
  rfl

theorem nonIdFormula_satisfies_iff (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) (σ : Fin n → Bool) :
    (nonIdFormula n k hk1 hkn).Satisfies σ ↔ σ = fun _ ↦ true := by
  classical
  rw [CNFFormula.satisfies_iff, nonIdFormula_clauses_def]
  constructor
  · intro hσ
    ext i
    by_contra hfalse
    have hσi : σ i = false := Bool.eq_false_iff.mpr hfalse
    let p : Fin (k - 1) → Bool := fun j ↦ !(σ (i + ⟨j.1 + 1, by omega⟩))
    have hc : nonIdClause hk1 hkn i p ∈
        (Finset.univ : Finset (Fin n × (Fin (k - 1) → Bool))).image
          fun ip ↦ nonIdClause hk1 hkn ip.1 ip.2 :=
      Finset.mem_image.mpr ⟨(i, p), Finset.mem_univ _, rfl⟩
    rcases (CNFClause.satisfiedBy_iff).mp (hσ _ hc) with ⟨q, hq, hsat⟩
    simp only [nonIdClause, Finset.mem_image, Finset.mem_univ, true_and] at hq
    rcases hq with ⟨x, rfl⟩
    cases x with
    | none =>
      simp [nonIdLit, hσi] at hsat
    | some j =>
      simp [nonIdLit, p] at hsat
  · rintro rfl c hc
    rcases Finset.mem_image.mp hc with ⟨⟨i, p⟩, _, rfl⟩
    refine (CNFClause.satisfiedBy_iff).mpr ⟨(i, true), ?_, rfl⟩
    simp only [nonIdClause, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨none, rfl⟩

theorem nonIdFormula_exists_satisfies (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ∃ σ, (nonIdFormula n k hk1 hkn).Satisfies σ :=
  ⟨fun _ ↦ true, (nonIdFormula_satisfies_iff n k hk1 hkn _).mpr rfl⟩

theorem nonIdFormula_isKSAT {n k d : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hd : k * 2 ^ (k - 1) ≤ d) : (nonIdFormula n k hk1 hkn).IsKSAT k d := by
  classical
  have : NeZero n := ⟨by omega⟩
  rw [CNFFormula.isKSAT_iff]
  refine ⟨fun c hc ↦ ?_, fun v ↦ ?_⟩
  · rw [nonIdFormula_clauses_def] at hc
    rcases Finset.mem_image.mp hc with ⟨⟨i, p⟩, _, rfl⟩
    exact nonIdClause_card hk1 hkn i p
  · rw [CNFFormula.varDegree_def, nonIdFormula_clauses_def]
    let shiftPred : Fin (k - 1) → Fin n := fun j ↦
      ⟨(v.1 + n - (j.1 + 1)) % n, Nat.mod_lt _ (by omega)⟩
    let starts : Finset (Fin n) :=
      insert v ((Finset.univ : Finset (Fin (k - 1))).image shiftPred)
    have hstarts_card : starts.card ≤ k := by
      refine (Finset.card_insert_le _ _).trans ?_
      have himg : ((Finset.univ : Finset (Fin (k - 1))).image shiftPred).card ≤ k - 1 :=
        Finset.card_image_le.trans (by simp)
      omega
    let cover : Finset (CNFClause (Fin n)) :=
      (starts ×ˢ (Finset.univ : Finset (Fin (k - 1) → Bool))).image
        fun ip ↦ nonIdClause hk1 hkn ip.1 ip.2
    have hsub : (@Finset.filter _ (fun c : CNFClause (Fin n) ↦ c.Appears v)
        (Classical.decPred _)
        ((Finset.univ : Finset (Fin n × (Fin (k - 1) → Bool))).image
          fun ip ↦ nonIdClause hk1 hkn ip.1 ip.2)) ⊆ cover := by
      intro c hc
      rw [Finset.mem_filter, Finset.mem_image] at hc
      rcases hc with ⟨⟨⟨i, p⟩, _, rfl⟩, hvc⟩
      rcases (CNFClause.appears_iff).mp hvc with ⟨b, hb⟩
      simp only [nonIdClause, Finset.mem_image, Finset.mem_univ, true_and] at hb
      rcases hb with ⟨x, hx⟩
      have hi_mem : i ∈ starts := by
        cases x with
        | none =>
          simp only [nonIdLit, Prod.mk.injEq] at hx
          rw [hx.1]
          exact Finset.mem_insert_self _ _
        | some j =>
          simp only [nonIdLit, Prod.mk.injEq, Fin.ext_iff, Fin.val_add] at hx
          have hi_eq : i = shiftPred j := by
            ext
            dsimp only [shiftPred]
            by_cases hsum : i.1 + (j.1 + 1) < n
            · rw [Nat.mod_eq_of_lt hsum] at hx
              have hmod : v.1 + n - (j.1 + 1) = i.1 + n := by omega
              rw [hmod, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
            · have hsub : i.1 + (j.1 + 1) - n < n := by omega
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsub] at hx
              have hmod : v.1 + n - (j.1 + 1) = i.1 := by omega
              rw [hmod, Nat.mod_eq_of_lt i.2]
          rw [hi_eq]
          exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
      exact Finset.mem_image.mpr ⟨(i, p), Finset.mem_product.mpr ⟨hi_mem, Finset.mem_univ p⟩, rfl⟩
    have hcard : cover.card ≤ k * 2 ^ (k - 1) := by
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin]
      exact Nat.mul_le_mul_right _ hstarts_card
    exact (Finset.card_le_card hsub).trans (hcard.trans hd)

theorem nonIdFormula_isKSAT_of_eq {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (nonIdFormula n k hk1 hkn).IsKSAT k ((k + 1) * 2 ^ (k - 1)) :=
  nonIdFormula_isKSAT hk1 hkn (Nat.mul_le_mul_right _ (Nat.le_succ k))

private lemma mul_two_pow_le_of_logb_bound {k d : ℕ} (hk1 : 1 ≤ k) (hd1 : 1 ≤ d)
    (hlog : (k : ℝ) ≤ Real.logb 2 d - Real.logb 2 (k + 1) + 1) :
    k * 2 ^ (k - 1) ≤ d := by
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (k - 1) := by positivity
  have hlog_sub : Real.logb 2 ((k : ℝ) + 1) + ((k : ℝ) - 1) ≤ Real.logb 2 (d : ℝ) := by linarith
  have hlog_pow : ((k : ℝ) - 1) = Real.logb 2 ((2 : ℝ) ^ (k - 1)) := by
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hk1, Real.logb_pow]
    simp
  rw [hlog_pow, ← Real.logb_mul hk1_pos.ne' hpow_pos.ne'] at hlog_sub
  have hle_real : ((k : ℝ) + 1) * (2 : ℝ) ^ (k - 1) ≤ (d : ℝ) := by
    by_contra! hgt
    have hlog_lt : Real.logb 2 (d : ℝ) < Real.logb 2 (((k : ℝ) + 1) * (2 : ℝ) ^ (k - 1)) := by
      rw [Real.logb, Real.logb]
      exact div_lt_div_of_pos_right (Real.log_lt_log hd_pos hgt) hlog2_pos
    linarith
  have hnat : (k + 1) * 2 ^ (k - 1) ≤ d := by
    exact_mod_cast hle_real
  exact (Nat.mul_le_mul_right _ (Nat.le_succ k)).trans hnat

theorem nonIdFormula_isKSAT_of_logb {n k d : ℕ} (hk1 : 1 ≤ k) (hd1 : 1 ≤ d) (hkn : k ≤ n)
    (hlog : (k : ℝ) ≤ Real.logb 2 d - Real.logb 2 (k + 1) + 1) :
    (nonIdFormula n k hk1 hkn).IsKSAT k d :=
  nonIdFormula_isKSAT hk1 hkn (mul_two_pow_le_of_logb_bound hk1 hd1 hlog)

theorem hardSatMeasure_eq_dirac_of_unique {V : Type*} [Fintype V] {Φ : CNFFormula V}
    {σ₀ : V → Bool} (huniq : ∀ σ, Φ.Satisfies σ ↔ σ = σ₀)
    (hΩ : ∃ σ, Φ.Satisfies σ) (β : ℝ) :
    hardSatMeasure Φ hΩ β = Measure.dirac σ₀ := by
  classical
  have hsat : Φ.satFinset = {σ₀} := by
    ext σ
    rw [CNFFormula.mem_satFinset, Finset.mem_singleton, huniq]
  have hZ : hardSatZ Φ β = Real.exp (β * (trueCount σ₀ : ℝ)) := by
    rw [hardSatZ_def, hsat, Finset.sum_singleton]
  have hpmf : hardSatPMF Φ hΩ β = PMF.pure σ₀ := by
    ext σ
    by_cases hσ : σ = σ₀
    · subst hσ
      rw [hardSatPMF_apply_of_satisfies Φ hΩ β ((huniq _).mpr rfl), hZ,
        div_self (Real.exp_pos _).ne', ENNReal.ofReal_one, PMF.pure_apply_self]
    · rw [hardSatPMF_apply_of_not_satisfies Φ hΩ β (fun hs ↦ hσ ((huniq _).mp hs)),
        PMF.pure_apply_of_ne σ₀ σ hσ]
  rw [hardSatMeasure_def, hpmf, PMF.toMeasure_pure]

theorem hardSatMeasure_nonIdFormula_eq_dirac (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hΩ : ∃ σ, (nonIdFormula n k hk1 hkn).Satisfies σ) (β : ℝ) :
    hardSatMeasure (nonIdFormula n k hk1 hkn) hΩ β = Measure.dirac (fun _ ↦ true) :=
  hardSatMeasure_eq_dirac_of_unique (nonIdFormula_satisfies_iff n k hk1 hkn) hΩ β

/-- Non-identifiability of the Hard-SAT model (`\label{theorem: hard-sat non-identifiable}`):
for `1 ≤ k`, `k ≤ n`, and `k * 2 ^ (k - 1) ≤ d` (in particular `d = (k + 1) * 2 ^ (k - 1)`),
there exists a `k`-SAT formula of degree at most `d` on `Fin n` with a unique satisfying
assignment and zero KL divergence between `hardSatMeasure` at any two parameters `β₁, β₂`. -/
theorem hardSat_non_identifiable {n k d : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hd : k * 2 ^ (k - 1) ≤ d) :
    ∃ Φ : CNFFormula (Fin n),
      Φ.IsKSAT k d ∧
      (∃! σ, Φ.Satisfies σ) ∧
      ∀ (hΩ : ∃ σ, Φ.Satisfies σ) (β₁ β₂ : ℝ),
        hardSatMeasure Φ hΩ β₁ = hardSatMeasure Φ hΩ β₂ ∧
        InformationTheory.klDiv (hardSatMeasure Φ hΩ β₁) (hardSatMeasure Φ hΩ β₂) = 0 := by
  refine ⟨nonIdFormula n k hk1 hkn, nonIdFormula_isKSAT hk1 hkn hd, ?_, ?_⟩
  · refine ⟨fun _ ↦ true, (nonIdFormula_satisfies_iff n k hk1 hkn _).mpr rfl, ?_⟩
    intro σ hσ
    exact (nonIdFormula_satisfies_iff n k hk1 hkn σ).mp hσ
  · intro hΩ β₁ β₂
    have heq : hardSatMeasure (nonIdFormula n k hk1 hkn) hΩ β₁ =
        hardSatMeasure (nonIdFormula n k hk1 hkn) hΩ β₂ := by
      rw [hardSatMeasure_nonIdFormula_eq_dirac, hardSatMeasure_nonIdFormula_eq_dirac]
    refine ⟨heq, ?_⟩
    rw [heq, InformationTheory.klDiv_self]

/-- Logarithmic-threshold version of non-identifiability (`\label{t:hard_sat}` Part 1). -/
theorem hardSat_non_identifiable_of_logb {n k d : ℕ} (hk1 : 1 ≤ k) (hd1 : 1 ≤ d) (hkn : k ≤ n)
    (hlog : (k : ℝ) ≤ Real.logb 2 d - Real.logb 2 (k + 1) + 1) :
    ∃ Φ : CNFFormula (Fin n),
      Φ.IsKSAT k d ∧
      (∃! σ, Φ.Satisfies σ) ∧
      ∀ (hΩ : ∃ σ, Φ.Satisfies σ) (β₁ β₂ : ℝ),
        hardSatMeasure Φ hΩ β₁ = hardSatMeasure Φ hΩ β₂ ∧
        InformationTheory.klDiv (hardSatMeasure Φ hΩ β₁) (hardSatMeasure Φ hΩ β₂) = 0 :=
  hardSat_non_identifiable hk1 hkn (mul_two_pow_le_of_logb_bound hk1 hd1 hlog)

end NonIdentifiable

/-! ### 2. Derivatives of Hard-SAT NPL (`lemma:derivatives hard-sat` & Eq. `750`) -/

section NPLDerivatives

private lemma hasDerivAt_hardSatNPL_term {V : Type*} [Fintype V] (Φ : CNFFormula V)
    (σ : V → Bool) (i : V) (β : ℝ) :
    HasDerivAt
      (fun b : ℝ ↦ @ite ℝ (Φ.IsFlippable σ i) (Classical.propDecidable _)
        (Real.log (Real.exp (b * (trueCount (updateCoord σ i true) : ℝ)) +
          Real.exp (b * (trueCount (updateCoord σ i false) : ℝ))) - b * (trueCount σ : ℝ)) 0)
      (flippableInd Φ σ i * (Real.exp β / (Real.exp β + 1) - ((σ i).toNat : ℝ))) β := by
  classical
  by_cases hf : Φ.IsFlippable σ i
  · have hsucc : (trueCount (updateCoord σ i true) : ℝ) =
        (trueCount (updateCoord σ i false) : ℝ) + 1 := by
      exact_mod_cast trueCount_updateCoord_true_eq_succ σ i
    let c₀ : ℝ := (trueCount (updateCoord σ i false) : ℝ)
    have hlog_eq : ∀ b : ℝ,
        Real.log (Real.exp (b * (trueCount (updateCoord σ i true) : ℝ)) +
          Real.exp (b * (trueCount (updateCoord σ i false) : ℝ))) - b * (trueCount σ : ℝ) =
          Real.log (Real.exp b + 1) + b * (c₀ - (trueCount σ : ℝ)) := fun b ↦ by
      have hfactor : Real.exp (b * (trueCount (updateCoord σ i true) : ℝ)) +
          Real.exp (b * (trueCount (updateCoord σ i false) : ℝ)) =
          Real.exp (b * c₀) * (Real.exp b + 1) := by
        rw [hsucc, show b * (c₀ + 1) = b * c₀ + b by ring, Real.exp_add]
        ring
      rw [hfactor, Real.log_mul (Real.exp_pos _).ne' (add_pos (Real.exp_pos _) one_pos).ne',
        Real.log_exp]
      ring
    have hconst_sub : c₀ - (trueCount σ : ℝ) = -((σ i).toNat : ℝ) := by
      cases hσi : σ i
      · have hσ_eq : updateCoord σ i false = σ := by rw [← hσi, updateCoord_self]
        simp [c₀, hσ_eq]
      · have hσ_eq : updateCoord σ i true = σ := by rw [← hσi, updateCoord_self]
        rw [← hσ_eq]
        simp only [c₀, hsucc, Bool.toNat_true, Nat.cast_one]
        ring
    have hd1 : HasDerivAt (fun b : ℝ ↦ Real.log (Real.exp b + 1))
        (Real.exp β / (Real.exp β + 1)) β :=
      ((Real.hasDerivAt_exp β).add_const 1).log (add_pos (Real.exp_pos β) one_pos).ne'
    have hd2 : HasDerivAt (fun b : ℝ ↦ b * (c₀ - (trueCount σ : ℝ)))
        (-((σ i).toNat : ℝ)) β := by
      simpa [hconst_sub] using (hasDerivAt_id β).mul_const (c₀ - (trueCount σ : ℝ))
    have hsum := hd1.add hd2
    rw [← sub_eq_add_neg] at hsum
    have hfun : (fun b : ℝ ↦ @ite ℝ (Φ.IsFlippable σ i) (Classical.propDecidable _)
        (Real.log (Real.exp (b * (trueCount (updateCoord σ i true) : ℝ)) +
          Real.exp (b * (trueCount (updateCoord σ i false) : ℝ))) - b * (trueCount σ : ℝ)) 0) =
        fun b : ℝ ↦ Real.log (Real.exp b + 1) + b * (c₀ - (trueCount σ : ℝ)) := by
      ext b
      rw [ite_eq_left_iff.mpr fun h' ↦ absurd hf h', hlog_eq b]
    rw [hfun, flippableInd_of_isFlippable hf, one_mul]
    exact hsum
  · have hfun : (fun b : ℝ ↦ @ite ℝ (Φ.IsFlippable σ i) (Classical.propDecidable _)
        (Real.log (Real.exp (b * (trueCount (updateCoord σ i true) : ℝ)) +
          Real.exp (b * (trueCount (updateCoord σ i false) : ℝ))) - b * (trueCount σ : ℝ)) 0) =
        fun _ : ℝ ↦ (0 : ℝ) := by
      ext b
      exact ite_eq_right_iff.mpr fun h' ↦ absurd h' hf
    rw [hfun, flippableInd_of_not_isFlippable hf, zero_mul]
    exact hasDerivAt_const β (0 : ℝ)

theorem hasDerivAt_hardSatNPL {V : Type*} [Fintype V] (Φ : CNFFormula V) (β : ℝ)
    (σ : V → Bool) :
    HasDerivAt (fun b : ℝ ↦ hardSatNPL Φ b σ)
      (∑ i : V, flippableInd Φ σ i * (Real.exp β / (Real.exp β + 1) - ((σ i).toNat : ℝ))) β := by
  have hsum := HasDerivAt.sum (u := Finset.univ)
    (fun i _ ↦ hasDerivAt_hardSatNPL_term Φ σ i β)
  refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun b ↦ ?_)
  simp [hardSatNPL_def]

theorem hardSatNPLDeriv1_eq_sum_flippable {V : Type*} [Fintype V] (Φ : CNFFormula V) (β : ℝ)
    (σ : V → Bool) :
    hardSatNPLDeriv1 Φ β σ =
      ∑ i : V, flippableInd Φ σ i * (Real.exp β / (Real.exp β + 1) - ((σ i).toNat : ℝ)) := by
  rw [hardSatNPLDeriv1_def, (hasDerivAt_hardSatNPL Φ β σ).deriv]

theorem hasDerivAt_hardSatNPLDeriv1 {V : Type*} [Fintype V] (Φ : CNFFormula V) (β : ℝ)
    (σ : V → Bool) :
    HasDerivAt (fun b : ℝ ↦ hardSatNPLDeriv1 Φ b σ)
      ((Real.exp β / (Real.exp β + 1) ^ 2) * ∑ i : V, flippableInd Φ σ i) β := by
  have hq : HasDerivAt (fun b : ℝ ↦ Real.exp b / (Real.exp b + 1))
      (Real.exp β / (Real.exp β + 1) ^ 2) β := by
    have h := (Real.hasDerivAt_exp β).div ((Real.hasDerivAt_exp β).add_const 1)
      (add_pos (Real.exp_pos β) one_pos).ne'
    have hval : (Real.exp β * (Real.exp β + 1) - Real.exp β * Real.exp β) /
        (Real.exp β + 1) ^ 2 = Real.exp β / (Real.exp β + 1) ^ 2 := by ring
    rwa [hval] at h
  have hterm : ∀ i : V, HasDerivAt
      (fun b : ℝ ↦ flippableInd Φ σ i * (Real.exp b / (Real.exp b + 1) - ((σ i).toNat : ℝ)))
      (flippableInd Φ σ i * (Real.exp β / (Real.exp β + 1) ^ 2)) β := fun i ↦ by
    simpa using (hq.sub_const ((σ i).toNat : ℝ)).const_mul (flippableInd Φ σ i)
  have hsum := HasDerivAt.sum (u := Finset.univ) (fun i _ ↦ hterm i)
  rw [← Finset.sum_mul, mul_comm] at hsum
  refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun b ↦ ?_)
  simp [hardSatNPLDeriv1_eq_sum_flippable]

/-- Eq. `(750)` (`equation:hard-sat 2nd derivativeb`): combinatorial formula for the second
derivative of the Hard-SAT negative log-pseudo-likelihood. -/
theorem hardSatNPLDeriv2_eq_sum_flippable {V : Type*} [Fintype V] (Φ : CNFFormula V) (β : ℝ)
    (σ : V → Bool) :
    hardSatNPLDeriv2 Φ β σ =
      (Real.exp β / (Real.exp β + 1) ^ 2) * ∑ i : V, flippableInd Φ σ i := by
  rw [hardSatNPLDeriv2_def, (hasDerivAt_hardSatNPLDeriv1 Φ β σ).deriv]

theorem hardSatNPLDeriv2_nonneg {V : Type*} [Fintype V] (Φ : CNFFormula V) (β : ℝ)
    (σ : V → Bool) : 0 ≤ hardSatNPLDeriv2 Φ β σ := by
  rw [hardSatNPLDeriv2_eq_sum_flippable]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_)
  by_cases hf : Φ.IsFlippable σ i
  · rw [flippableInd_of_isFlippable hf]; norm_num
  · rw [flippableInd_of_not_isFlippable hf]

theorem continuous_hardSatNPLDeriv1 {V : Type*} [Fintype V] (Φ : CNFFormula V) (σ : V → Bool) :
    Continuous fun β : ℝ ↦ hardSatNPLDeriv1 Φ β σ :=
  continuous_iff_continuousAt.mpr fun β ↦ (hasDerivAt_hardSatNPLDeriv1 Φ β σ).continuousAt

private lemma hardSatMeasure_real_eq_sum {V : Type*} [Fintype V] [DecidableEq V]
    {Φ : CNFFormula V} (hΩ : ∃ σ, Φ.Satisfies σ) (β : ℝ) (s : Set (V → Bool)) :
    (hardSatMeasure Φ hΩ β).real s =
      ∑ η : V → Bool, @ite ℝ (η ∈ s) (Classical.propDecidable _)
        (hardSatPMF Φ hΩ β η).toReal 0 := by
  classical
  rw [measureReal_def, hardSatMeasure_def,
    PMF.toMeasure_apply_eq_toOuterMeasure_apply _ MeasurableSet.of_discrete,
    PMF.toOuterMeasure_apply_fintype, ENNReal.toReal_sum fun η _ ↦
      ((Set.indicator_le_self _ _ η).trans_lt ((hardSatPMF Φ hΩ β).apply_lt_top η)).ne]
  refine Finset.sum_congr rfl fun η _ ↦ ?_
  by_cases hη : η ∈ s
  · rw [Set.indicator_of_mem hη]
    split_ifs
    rfl
  · rw [Set.indicator_of_notMem hη, ENNReal.toReal_zero]
    split_ifs
    rfl

private lemma site_cond_singleton_eq_of_eq_outside {V : Type*} [Fintype V] {Φ : CNFFormula V}
    (hΩ : ∃ σ, Φ.Satisfies σ) (β : ℝ) {σ τ : V → Bool} {i : V}
    (hτ : ∀ j, j ≠ i → τ j = σ j) :
    ((hardSatMeasure Φ hΩ β)[|{τ' : V → Bool | ∀ j, j ≠ i → τ' j = σ j}]).real {τ} =
      siteCondProb (hardSatPMF Φ hΩ β) i τ := by
  classical
  let μ : Measure (V → Bool) := hardSatMeasure Φ hΩ β
  let F : Set (V → Bool) := {τ' : V → Bool | ∀ j, j ≠ i → τ' j = σ j}
  have hF_meas : MeasurableSet F := MeasurableSet.of_discrete
  have hF_img : Finset.univ.filter (fun η : V → Bool ↦ ∀ j, j ≠ i → η j = σ j) =
      Finset.univ.image (updateCoord σ i) := by
    ext η
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    refine ⟨fun h ↦ ⟨η i, (eq_updateCoord_of_eq_outside h).symm⟩, ?_⟩
    rintro ⟨x, rfl⟩ j hji
    exact updateCoord_of_ne hji
  have hinj : Function.Injective (updateCoord σ i) := fun x y hxy ↦ by
    simpa [updateCoord_same] using congrFun hxy i
  have hμF : μ.real F = ∑ x : Bool, (hardSatPMF Φ hΩ β (updateCoord σ i x)).toReal := by
    rw [hardSatMeasure_real_eq_sum hΩ β F]
    have hfilt : (∑ η : V → Bool, @ite ℝ (η ∈ F) (Classical.propDecidable _)
          (hardSatPMF Φ hΩ β η).toReal 0) =
        ∑ η ∈ Finset.univ.filter (fun η : V → Bool ↦ ∀ j, j ≠ i → η j = σ j),
          (hardSatPMF Φ hΩ β η).toReal := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun η _ ↦ ?_
      by_cases hη : ∀ j, j ≠ i → η j = σ j
      · have hηF : η ∈ F := hη
        split_ifs
        rfl
      · have hηF : η ∉ F := hη
        split_ifs
        rfl
    rw [hfilt, hF_img, Finset.sum_image fun x _ y _ h ↦ hinj h]
  have hinter : F ∩ {τ} = {τ} := Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hτ)
  have hμτ : μ.real {τ} = (hardSatPMF Φ hΩ β τ).toReal := by
    rw [hardSatMeasure_real_eq_sum hΩ β {τ}]
    refine (Finset.sum_eq_single τ (fun η _ hne ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)).trans
      ?_
    · split_ifs with hmem
      · exact absurd hmem hne
      · rfl
    · split_ifs with hmem
      · rfl
      · exact absurd rfl hmem
  have hden_eq : (∑ x : Bool, (hardSatPMF Φ hΩ β (updateCoord τ i x)).toReal) =
      ∑ x : Bool, (hardSatPMF Φ hΩ β (updateCoord σ i x)).toReal := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hupd : updateCoord τ i x = updateCoord σ i x := by
      ext j
      by_cases hji : j = i
      · subst hji; simp [updateCoord_same]
      · rw [updateCoord_of_ne hji, updateCoord_of_ne hji, hτ j hji]
    rw [hupd]
  rw [measureReal_def, cond_apply hF_meas, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ← measureReal_def, ← measureReal_def, hinter, hμτ, hμF, inv_mul_eq_div,
    siteCondProb_def, hden_eq]

private lemma site_cond_singleton_eq_of_not_eq_outside {V : Type*} [Fintype V]
    {Φ : CNFFormula V} (hΩ : ∃ σ, Φ.Satisfies σ) (β : ℝ) {σ τ : V → Bool} {i : V}
    (hτ : ¬ ∀ j, j ≠ i → τ j = σ j) :
    ((hardSatMeasure Φ hΩ β)[|{τ' : V → Bool | ∀ j, j ≠ i → τ' j = σ j}]).real {τ} = 0 := by
  let F : Set (V → Bool) := {τ' : V → Bool | ∀ j, j ≠ i → τ' j = σ j}
  have hinter : F ∩ {τ} = ∅ := by
    ext η
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false,
      not_and]
    rintro hη rfl
    exact hτ hη
  rw [measureReal_def, cond_apply MeasurableSet.of_discrete, hinter, measure_empty, mul_zero,
    ENNReal.toReal_zero]

private lemma siteCondProb_updateCoord_of_isFlippable {V : Type*} [Fintype V]
    {Φ : CNFFormula V} (hΩ : ∃ σ, Φ.Satisfies σ) (β : ℝ) {σ : V → Bool} {i : V}
    (hf : Φ.IsFlippable σ i) (x : Bool) :
    siteCondProb (hardSatPMF Φ hΩ β) i (updateCoord σ i x) =
      if x then Real.exp β / (Real.exp β + 1) else 1 / (Real.exp β + 1) := by
  have hfl := (CNFFormula.isFlippable_iff).mp hf
  have hZ : 0 < hardSatZ Φ β := hardSatZ_pos hΩ β
  have hsucc : (trueCount (updateCoord σ i true) : ℝ) =
      (trueCount (updateCoord σ i false) : ℝ) + 1 := by
    exact_mod_cast trueCount_updateCoord_true_eq_succ σ i
  let c₀ : ℝ := (trueCount (updateCoord σ i false) : ℝ)
  have hmass_t : (hardSatPMF Φ hΩ β (updateCoord σ i true)).toReal =
      Real.exp (β * c₀) * Real.exp β / hardSatZ Φ β := by
    rw [hardSatPMF_apply_of_satisfies Φ hΩ β hfl.1,
      ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hZ.le), hsucc]
    simp [c₀, mul_add, Real.exp_add]
  have hmass_f : (hardSatPMF Φ hΩ β (updateCoord σ i false)).toReal =
      Real.exp (β * c₀) / hardSatZ Φ β := by
    rw [hardSatPMF_apply_of_satisfies Φ hΩ β hfl.2,
      ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hZ.le)]
  have hden : (∑ y : Bool, (hardSatPMF Φ hΩ β (updateCoord (updateCoord σ i x) i y)).toReal) =
      Real.exp (β * c₀) * (Real.exp β + 1) / hardSatZ Φ β := by
    simp only [updateCoord_idem, Fintype.sum_bool, hmass_t, hmass_f]
    ring
  rw [siteCondProb_def, hden]
  cases x
  · rw [hmass_f]
    simp only [Bool.false_eq_true, ↓reduceIte]
    field_simp [(Real.exp_pos (β * c₀)).ne', hZ.ne', (add_pos (Real.exp_pos β) one_pos).ne']
  · rw [hmass_t]
    simp only [↓reduceIte]
    field_simp [(Real.exp_pos (β * c₀)).ne', hZ.ne', (add_pos (Real.exp_pos β) one_pos).ne']

private lemma siteCondProb_self_of_not_isFlippable {V : Type*} [Fintype V]
    {Φ : CNFFormula V} (hΩ : ∃ σ, Φ.Satisfies σ) (β : ℝ) {σ : V → Bool}
    (hσ : Φ.Satisfies σ) {i : V} (hf : ¬ Φ.IsFlippable σ i) :
    siteCondProb (hardSatPMF Φ hΩ β) i σ = 1 ∧
      siteCondProb (hardSatPMF Φ hΩ β) i (updateCoord σ i (! σ i)) = 0 := by
  have hZ : 0 < hardSatZ Φ β := hardSatZ_pos hΩ β
  have hnot : ¬ Φ.Satisfies (updateCoord σ i (! σ i)) := by
    intro hflip
    rw [CNFFormula.isFlippable_iff] at hf
    cases hσi : σ i
    · have h_f : Φ.Satisfies (updateCoord σ i false) := by rwa [← hσi, updateCoord_self]
      have h_t : Φ.Satisfies (updateCoord σ i true) := by simpa [hσi] using hflip
      exact hf ⟨h_t, h_f⟩
    · have h_t : Φ.Satisfies (updateCoord σ i true) := by rwa [← hσi, updateCoord_self]
      have h_f : Φ.Satisfies (updateCoord σ i false) := by simpa [hσi] using hflip
      exact hf ⟨h_t, h_f⟩
  have hmass_s : (hardSatPMF Φ hΩ β σ).toReal =
      Real.exp (β * (trueCount σ : ℝ)) / hardSatZ Φ β := by
    rw [hardSatPMF_apply_of_satisfies Φ hΩ β hσ, ENNReal.toReal_ofReal (by positivity)]
  have hmass_n : (hardSatPMF Φ hΩ β (updateCoord σ i (! σ i))).toReal = 0 := by
    rw [hardSatPMF_apply_of_not_satisfies Φ hΩ β hnot, ENNReal.toReal_zero]
  have hden : ∀ τ : V → Bool, (∀ j, j ≠ i → τ j = σ j) →
      (∑ x : Bool, (hardSatPMF Φ hΩ β (updateCoord τ i x)).toReal) =
        (hardSatPMF Φ hΩ β σ).toReal := fun τ hτ ↦ by
    have heq : ∀ x, updateCoord τ i x = updateCoord σ i x := fun x ↦ by
      ext j
      by_cases hji : j = i
      · subst hji; simp [updateCoord_same]
      · rw [updateCoord_of_ne hji, updateCoord_of_ne hji, hτ j hji]
    simp_rw [heq, Fintype.sum_bool]
    cases hσi : σ i
    · have h_f : updateCoord σ i false = σ := by rw [← hσi, updateCoord_self]
      have h_t : updateCoord σ i true = updateCoord σ i (! σ i) := by simp [hσi]
      rw [h_f, h_t, hmass_n, zero_add]
    · have h_t : updateCoord σ i true = σ := by rw [← hσi, updateCoord_self]
      have h_f : updateCoord σ i false = updateCoord σ i (! σ i) := by simp [hσi]
      rw [h_t, h_f, hmass_n, add_zero]
  refine ⟨?_, ?_⟩
  · rw [siteCondProb_def, hden σ (fun _ _ ↦ rfl), div_self]
    rw [hmass_s]
    exact (div_pos (Real.exp_pos _) hZ).ne'
  · rw [siteCondProb_def, hmass_n, zero_div]

private lemma cond_hardSatMeasure_eq_ite_dirac {V : Type*} [Fintype V] {Φ : CNFFormula V}
    (hΩ : ∃ σ, Φ.Satisfies σ) (β : ℝ) {σ : V → Bool} (hσ : Φ.Satisfies σ) {i : V}
    (hf : ¬ Φ.IsFlippable σ i) :
    (hardSatMeasure Φ hΩ β)[|{τ : V → Bool | ∀ j, j ≠ i → τ j = σ j}] = Measure.dirac σ := by
  classical
  refine Measure.ext_iff_singleton.mpr fun τ ↦ ?_
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ {τ}),
    ← ENNReal.ofReal_toReal (measure_ne_top (Measure.dirac σ) {τ}),
    ← measureReal_def, ← measureReal_def]
  by_cases hτ_eq : τ = σ
  · subst hτ_eq
    rw [site_cond_singleton_eq_of_eq_outside hΩ β (fun _ _ ↦ rfl),
      (siteCondProb_self_of_not_isFlippable hΩ β hσ hf).1,
      measureReal_def, Measure.dirac_apply_of_mem (Set.mem_singleton τ), ENNReal.toReal_one]
  · have hdir : (Measure.dirac σ).real {τ} = 0 := by
      rw [measureReal_def, Measure.dirac_apply' _ MeasurableSet.of_discrete,
        Set.indicator_of_notMem (by simp [Ne.symm hτ_eq]), ENNReal.toReal_zero]
    rw [hdir]
    by_cases hτ : ∀ j, j ≠ i → τ j = σ j
    · have hτ_upd : τ = updateCoord σ i (! σ i) := by
        ext j
        by_cases hji : j = i
        · subst hji
          cases h1 : σ j <;> cases h2 : τ j
          · exfalso; apply hτ_eq; ext k
            by_cases hk : k = j <;> [subst hk; exact hτ k hk]
            rw [h1, h2]
          · simp [updateCoord_same]
          · simp [updateCoord_same]
          · exfalso; apply hτ_eq; ext k
            by_cases hk : k = j <;> [subst hk; exact hτ k hk]
            rw [h1, h2]
        · rw [updateCoord_of_ne hji, hτ j hji]
      rw [site_cond_singleton_eq_of_eq_outside hΩ β hτ, hτ_upd,
        (siteCondProb_self_of_not_isFlippable hΩ β hσ hf).2]
    · rw [site_cond_singleton_eq_of_not_eq_outside hΩ β hτ]

private lemma cond_hardSatMeasure_eq_sum_updateCoord {V : Type*} [Fintype V]
    {Φ : CNFFormula V} (hΩ : ∃ σ, Φ.Satisfies σ) (β : ℝ) (σ : V → Bool)
    (i : V) (g : (V → Bool) → ℝ) :
    ∫ τ, g τ ∂((hardSatMeasure Φ hΩ β)[|{τ : V → Bool | ∀ j, j ≠ i → τ j = σ j}]) =
      ∑ x : Bool, siteCondProb (hardSatPMF Φ hΩ β) i (updateCoord σ i x) *
        g (updateCoord σ i x) := by
  classical
  have hinj : Function.Injective (updateCoord σ i) := fun x y hxy ↦ by
    simpa [updateCoord_same] using congrFun hxy i
  have himg : Finset.univ.filter (fun τ : V → Bool ↦ ∀ j, j ≠ i → τ j = σ j) =
      Finset.univ.image (updateCoord σ i) := by
    ext τ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    refine ⟨fun h ↦ ⟨τ i, (eq_updateCoord_of_eq_outside h).symm⟩, ?_⟩
    rintro ⟨x, rfl⟩ j hji
    exact updateCoord_of_ne hji
  rw [MeasureTheory.integral_fintype Integrable.of_finite]
  have hterm : ∀ τ : V → Bool,
      ((hardSatMeasure Φ hΩ β)[|{τ' : V → Bool | ∀ j, j ≠ i → τ' j = σ j}]).real {τ} • g τ =
        if ∀ j, j ≠ i → τ j = σ j then
          siteCondProb (hardSatPMF Φ hΩ β) i τ * g τ
        else 0 := fun τ ↦ by
    rw [smul_eq_mul]
    by_cases hτ : ∀ j, j ≠ i → τ j = σ j
    · rw [site_cond_singleton_eq_of_eq_outside hΩ β hτ,
        ite_eq_left_iff.mpr fun h' ↦ absurd hτ h']
    · rw [site_cond_singleton_eq_of_not_eq_outside hΩ β hτ, zero_mul,
        ite_eq_right_iff.mpr fun h' ↦ absurd h' hτ]
  simp_rw [hterm]
  rw [← Finset.sum_filter, himg, Finset.sum_image fun x _ y _ h ↦ hinj h]

theorem hardSatNPLDeriv1_eq_sum_condExp_sub {V : Type*} [Fintype V] {Φ : CNFFormula V}
    (hΩ : ∃ σ, Φ.Satisfies σ) (β : ℝ) {σ : V → Bool} (hσ : Φ.Satisfies σ) :
    hardSatNPLDeriv1 Φ β σ =
      ∑ i : V,
        ((∫ τ, (trueCount τ : ℝ)
          ∂((hardSatMeasure Φ hΩ β)[|{τ : V → Bool | ∀ j, j ≠ i → τ j = σ j}])) -
          (trueCount σ : ℝ)) := by
  rw [hardSatNPLDeriv1_eq_sum_flippable]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hf : Φ.IsFlippable σ i
  · rw [flippableInd_of_isFlippable hf, one_mul,
      cond_hardSatMeasure_eq_sum_updateCoord hΩ β σ i (fun τ ↦ (trueCount τ : ℝ)),
      Fintype.sum_bool,
      siteCondProb_updateCoord_of_isFlippable hΩ β hf true,
      siteCondProb_updateCoord_of_isFlippable hΩ β hf false]
    simp only [↓reduceIte, Bool.false_eq_true]
    have hsucc : (trueCount (updateCoord σ i true) : ℝ) =
        (trueCount (updateCoord σ i false) : ℝ) + 1 := by
      exact_mod_cast trueCount_updateCoord_true_eq_succ σ i
    have hσ_diff : (trueCount (updateCoord σ i false) : ℝ) - (trueCount σ : ℝ) =
        -((σ i).toNat : ℝ) := by
      cases hσi : σ i
      · have heq : updateCoord σ i false = σ := by rw [← hσi, updateCoord_self]
        simp [heq]
      · have heq : updateCoord σ i true = σ := by rw [← hσi, updateCoord_self]
        rw [← heq, hsucc]
        simp
    have hexp : Real.exp β + 1 ≠ 0 := (add_pos (Real.exp_pos β) one_pos).ne'
    calc
      Real.exp β / (Real.exp β + 1) - ((σ i).toNat : ℝ) =
          Real.exp β / (Real.exp β + 1) +
            ((trueCount (updateCoord σ i false) : ℝ) - (trueCount σ : ℝ)) := by
        rw [hσ_diff]; ring
      _ = (Real.exp β / (Real.exp β + 1)) * ((trueCount (updateCoord σ i false) : ℝ) + 1) +
            (1 / (Real.exp β + 1)) * (trueCount (updateCoord σ i false) : ℝ) -
            (trueCount σ : ℝ) := by
        field_simp [hexp]; ring
      _ = _ := by rw [← hsucc]
  · rw [flippableInd_of_not_isFlippable hf, zero_mul,
      cond_hardSatMeasure_eq_ite_dirac hΩ β hσ hf, integral_dirac, sub_self]

theorem hardSatNPLDeriv2_eq_sum_variance {V : Type*} [Fintype V] {Φ : CNFFormula V}
    (hΩ : ∃ σ, Φ.Satisfies σ) (β : ℝ) {σ : V → Bool} (hσ : Φ.Satisfies σ) :
    hardSatNPLDeriv2 Φ β σ =
      ∑ i : V, ProbabilityTheory.variance (fun τ : V → Bool ↦ (trueCount τ : ℝ))
        ((hardSatMeasure Φ hΩ β)[|{τ : V → Bool | ∀ j, j ≠ i → τ j = σ j}]) := by
  rw [hardSatNPLDeriv2_eq_sum_flippable, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hf : Φ.IsFlippable σ i
  · let ν := (hardSatMeasure Φ hΩ β)[|{τ : V → Bool | ∀ j, j ≠ i → τ j = σ j}]
    have hF_pos : (hardSatMeasure Φ hΩ β) {τ : V → Bool | ∀ j, j ≠ i → τ j = σ j} ≠ 0 := by
      have hmem : σ ∈ {τ : V → Bool | ∀ j, j ≠ i → τ j = σ j} := fun _ _ ↦ rfl
      intro h0
      have hs : hardSatMeasure Φ hΩ β {σ} = 0 :=
        le_antisymm (h0 ▸ measure_mono (Set.singleton_subset_iff.mpr hmem)) bot_le
      have hpos : 0 < hardSatPMF Φ hΩ β σ := by
        rw [hardSatPMF_apply_of_satisfies Φ hΩ β hσ]
        exact ENNReal.ofReal_pos.mpr (div_pos (Real.exp_pos _) (hardSatZ_pos hΩ β))
      rw [hardSatMeasure_def,
        PMF.toMeasure_apply_eq_toOuterMeasure_apply _ MeasurableSet.of_discrete,
        PMF.toOuterMeasure_apply_singleton] at hs
      exact hpos.ne' hs
    have _ : IsProbabilityMeasure ν := cond_isProbabilityMeasure hF_pos
    rw [flippableInd_of_isFlippable hf, mul_one,
      ProbabilityTheory.variance_eq_integral Measurable.of_discrete.aemeasurable]
    have hint : ∫ τ, (trueCount τ : ℝ) ∂ν =
        (trueCount (updateCoord σ i false) : ℝ) + Real.exp β / (Real.exp β + 1) := by
      rw [cond_hardSatMeasure_eq_sum_updateCoord hΩ β σ i (fun τ ↦ (trueCount τ : ℝ)),
        Fintype.sum_bool,
        siteCondProb_updateCoord_of_isFlippable hΩ β hf true,
        siteCondProb_updateCoord_of_isFlippable hΩ β hf false]
      simp only [↓reduceIte, Bool.false_eq_true]
      have hsucc : (trueCount (updateCoord σ i true) : ℝ) =
          (trueCount (updateCoord σ i false) : ℝ) + 1 := by
        exact_mod_cast trueCount_updateCoord_true_eq_succ σ i
      rw [hsucc]
      have hexp : Real.exp β + 1 ≠ 0 := (add_pos (Real.exp_pos β) one_pos).ne'
      field_simp [hexp]
      ring
    rw [hint, cond_hardSatMeasure_eq_sum_updateCoord hΩ β σ i _, Fintype.sum_bool,
      siteCondProb_updateCoord_of_isFlippable hΩ β hf true,
      siteCondProb_updateCoord_of_isFlippable hΩ β hf false]
    simp only [↓reduceIte, Bool.false_eq_true]
    have hsucc : (trueCount (updateCoord σ i true) : ℝ) =
        (trueCount (updateCoord σ i false) : ℝ) + 1 := by
      exact_mod_cast trueCount_updateCoord_true_eq_succ σ i
    rw [hsucc]
    have hexp : Real.exp β + 1 ≠ 0 := (add_pos (Real.exp_pos β) one_pos).ne'
    field_simp [hexp]
    ring
  · rw [flippableInd_of_not_isFlippable hf, mul_zero,
      cond_hardSatMeasure_eq_ite_dirac hΩ β hσ hf, ProbabilityTheory.variance_dirac]

end NPLDerivatives

/-! ### 3. Second Moment of 1st Derivative (`lemma:upper_bound`, `eq:main12321`) -/

section SecondMomentBound

/-- Single-site Glauber flip probability at site `i` from `σ` to `updateCoord σ i (! σ i)`. -/
noncomputable def glauberFlipProb {V : Type*} [Fintype V] (Φ : CNFFormula V)
    (hΩ : ∃ σ, Φ.Satisfies σ) (β : ℝ) (i : V) (σ : V → Bool) : ℝ :=
  siteCondProb (hardSatPMF Φ hΩ β) i (updateCoord σ i (! σ i))

theorem glauberFlipProb_def {V : Type*} [Fintype V] (Φ : CNFFormula V)
    (hΩ : ∃ σ, Φ.Satisfies σ) (β : ℝ) (i : V) (σ : V → Bool) :
    glauberFlipProb Φ hΩ β i σ =
      siteCondProb (hardSatPMF Φ hΩ β) i (updateCoord σ i (! σ i)) := by rfl

private lemma updateCoord_flip_involutive {V : Type*} (i : V) :
    Function.Involutive (fun σ : V → Bool ↦ updateCoord σ i (! σ i)) := by
  intro σ
  ext j
  by_cases hji : j = i
  · subst hji; simp [updateCoord_same]
  · simp [updateCoord_of_ne hji]

private lemma pmf_mul_glauberFlipProb_symm {V : Type*} [Fintype V] {Φ : CNFFormula V}
    (hΩ : ∃ σ, Φ.Satisfies σ) (β : ℝ) (i : V) (σ : V → Bool) :
    (hardSatPMF Φ hΩ β σ).toReal * glauberFlipProb Φ hΩ β i σ =
      (hardSatPMF Φ hΩ β (updateCoord σ i (! σ i))).toReal *
        glauberFlipProb Φ hΩ β i (updateCoord σ i (! σ i)) := by
  let τ : V → Bool := updateCoord σ i (! σ i)
  have hτ_inv : updateCoord τ i (! τ i) = σ := updateCoord_flip_involutive i σ
  have hden : (∑ x : Bool, (hardSatPMF Φ hΩ β (updateCoord τ i x)).toReal) =
      ∑ x : Bool, (hardSatPMF Φ hΩ β (updateCoord σ i x)).toReal := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [show updateCoord τ i x = updateCoord σ i x by simp [τ, updateCoord_idem]]
  rw [glauberFlipProb_def, glauberFlipProb_def, siteCondProb_def, siteCondProb_def,
    hτ_inv, hden]
  ring

private lemma glauberFlipProb_eq_zero_of_not_isFlippable {V : Type*} [Fintype V]
    {Φ : CNFFormula V} (hΩ : ∃ σ, Φ.Satisfies σ) (β : ℝ) {σ : V → Bool}
    (hσ : Φ.Satisfies σ) {i : V} (hf : ¬ Φ.IsFlippable σ i) :
    glauberFlipProb Φ hΩ β i σ = 0 := by
  rw [glauberFlipProb_def]
  exact (siteCondProb_self_of_not_isFlippable hΩ β hσ hf).2

private lemma glauberFlipProb_mul_count_diff {V : Type*} [Fintype V] {Φ : CNFFormula V}
    (hΩ : ∃ σ, Φ.Satisfies σ) (β : ℝ) {σ : V → Bool} (hσ : Φ.Satisfies σ) (i : V) :
    glauberFlipProb Φ hΩ β i σ *
        ((trueCount σ : ℝ) - (trueCount (updateCoord σ i (! σ i)) : ℝ)) =
      -(flippableInd Φ σ i * (Real.exp β / (Real.exp β + 1) - ((σ i).toNat : ℝ))) := by
  by_cases hf : Φ.IsFlippable σ i
  · rw [glauberFlipProb_def, siteCondProb_updateCoord_of_isFlippable hΩ β hf (! σ i),
      flippableInd_of_isFlippable hf, one_mul]
    have hsucc : (trueCount (updateCoord σ i true) : ℝ) =
        (trueCount (updateCoord σ i false) : ℝ) + 1 := by
      exact_mod_cast trueCount_updateCoord_true_eq_succ σ i
    have hexp : Real.exp β + 1 ≠ 0 := (add_pos (Real.exp_pos β) one_pos).ne'
    cases hσi : σ i
    · have hσ_eq : trueCount σ = trueCount (updateCoord σ i false) := by
        rw [← hσi, updateCoord_self]
      simp only [Bool.not_false, ↓reduceIte, Bool.toNat_false, Nat.cast_zero, sub_zero]
      rw [hσ_eq, hsucc]
      ring
    · have hσ_eq : trueCount σ = trueCount (updateCoord σ i true) := by
        rw [← hσi, updateCoord_self]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.toNat_true, Nat.cast_one]
      rw [hσ_eq, hsucc]
      field_simp [hexp]
      ring
  · rw [glauberFlipProb_eq_zero_of_not_isFlippable hΩ β hσ hf, zero_mul,
      flippableInd_of_not_isFlippable hf, zero_mul, neg_zero]

private lemma hardSatMeasure_real_singleton {V : Type*} [Fintype V] {Φ : CNFFormula V}
    (hΩ : ∃ σ, Φ.Satisfies σ) (β : ℝ) (σ : V → Bool) :
    (hardSatMeasure Φ hΩ β).real {σ} = (hardSatPMF Φ hΩ β σ).toReal := by
  rw [measureReal_def, hardSatMeasure_def,
    PMF.toMeasure_apply_eq_toOuterMeasure_apply _ MeasurableSet.of_discrete,
    PMF.toOuterMeasure_apply_singleton]

/-- Chatterjee's exchangeable-pairs identity (`eq:main12321`) for the second moment of
`hardSatNPLDeriv1`. -/
theorem hardSatNPLDeriv1_sq_exchangeable_identity {V : Type*} [Fintype V] {Φ : CNFFormula V}
    (hΩ : ∃ σ, Φ.Satisfies σ) (β : ℝ) :
    ∫ σ, (hardSatNPLDeriv1 Φ β σ) ^ 2 ∂(hardSatMeasure Φ hΩ β) =
      (1 / 2 : ℝ) * ∑ i : V, ∫ σ, glauberFlipProb Φ hΩ β i σ *
        ((-hardSatNPLDeriv1 Φ β σ) - (-hardSatNPLDeriv1 Φ β (updateCoord σ i (! σ i)))) *
        ((trueCount σ : ℝ) - (trueCount (updateCoord σ i (! σ i)) : ℝ))
          ∂(hardSatMeasure Φ hΩ β) := by
  classical
  let μ := hardSatMeasure Φ hΩ β
  let g : (V → Bool) → ℝ := fun σ ↦ -hardSatNPLDeriv1 Φ β σ
  have hg_sum : ∀ σ, Φ.Satisfies σ →
      g σ = ∑ i : V, glauberFlipProb Φ hΩ β i σ *
        ((trueCount σ : ℝ) - (trueCount (updateCoord σ i (! σ i)) : ℝ)) := fun σ hσ ↦ by
    dsimp only [g]
    rw [hardSatNPLDeriv1_eq_sum_flippable, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (glauberFlipProb_mul_count_diff hΩ β hσ i).symm
  have hLHS : ∫ σ, (hardSatNPLDeriv1 Φ β σ) ^ 2 ∂μ =
      ∑ i : V, ∑ σ : V → Bool, (hardSatPMF Φ hΩ β σ).toReal * glauberFlipProb Φ hΩ β i σ *
        g σ * ((trueCount σ : ℝ) - (trueCount (updateCoord σ i (! σ i)) : ℝ)) := by
    rw [MeasureTheory.integral_fintype Integrable.of_finite]
    dsimp only [μ]
    simp_rw [smul_eq_mul, hardSatMeasure_real_singleton]
    have hterm : ∀ σ : V → Bool,
        (hardSatPMF Φ hΩ β σ).toReal * (hardSatNPLDeriv1 Φ β σ) ^ 2 =
          ∑ i : V, (hardSatPMF Φ hΩ β σ).toReal * glauberFlipProb Φ hΩ β i σ * g σ *
            ((trueCount σ : ℝ) - (trueCount (updateCoord σ i (! σ i)) : ℝ)) := fun σ ↦ by
      by_cases hσ : Φ.Satisfies σ
      · calc
          (hardSatPMF Φ hΩ β σ).toReal * (hardSatNPLDeriv1 Φ β σ) ^ 2 =
              (hardSatPMF Φ hΩ β σ).toReal * g σ * g σ := by dsimp only [g]; ring
          _ = (hardSatPMF Φ hΩ β σ).toReal * g σ *
              ∑ i : V, glauberFlipProb Φ hΩ β i σ *
                ((trueCount σ : ℝ) - (trueCount (updateCoord σ i (! σ i)) : ℝ)) := by
            rw [hg_sum σ hσ]
          _ = ∑ i : V, (hardSatPMF Φ hΩ β σ).toReal * glauberFlipProb Φ hΩ β i σ * g σ *
              ((trueCount σ : ℝ) - (trueCount (updateCoord σ i (! σ i)) : ℝ)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
      · simp only [hardSatPMF_apply_of_not_satisfies Φ hΩ β hσ, ENNReal.toReal_zero, zero_mul,
          Finset.sum_const_zero]
    simp_rw [hterm]
    exact Finset.sum_comm
  have hswap : ∀ i : V,
      (∑ σ : V → Bool, (hardSatPMF Φ hΩ β σ).toReal * glauberFlipProb Φ hΩ β i σ *
        g σ * ((trueCount σ : ℝ) - (trueCount (updateCoord σ i (! σ i)) : ℝ))) =
      ∑ σ : V → Bool, (hardSatPMF Φ hΩ β σ).toReal * glauberFlipProb Φ hΩ β i σ *
        (-g (updateCoord σ i (! σ i))) *
        ((trueCount σ : ℝ) - (trueCount (updateCoord σ i (! σ i)) : ℝ)) := fun i ↦ by
    let e := (updateCoord_flip_involutive (V := V) i).toPerm
    calc
      (∑ σ : V → Bool, (hardSatPMF Φ hΩ β σ).toReal * glauberFlipProb Φ hΩ β i σ *
          g σ * ((trueCount σ : ℝ) - (trueCount (updateCoord σ i (! σ i)) : ℝ))) =
          ∑ σ : V → Bool, (hardSatPMF Φ hΩ β (e σ)).toReal * glauberFlipProb Φ hΩ β i (e σ) *
            g (e σ) *
            ((trueCount (e σ) : ℝ) - (trueCount (updateCoord (e σ) i (! (e σ) i)) : ℝ)) := by
        exact (Equiv.sum_comp e _).symm
      _ = ∑ σ : V → Bool, (hardSatPMF Φ hΩ β σ).toReal * glauberFlipProb Φ hΩ β i σ *
          (-g (updateCoord σ i (! σ i))) *
          ((trueCount σ : ℝ) - (trueCount (updateCoord σ i (! σ i)) : ℝ)) := by
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        have heσ : e σ = updateCoord σ i (! σ i) := rfl
        have hee : updateCoord (e σ) i (! (e σ) i) = σ := updateCoord_flip_involutive i σ
        rw [hee, heσ, ← pmf_mul_glauberFlipProb_symm hΩ β i σ]
        ring
  have hRHS : (1 / 2 : ℝ) * ∑ i : V, ∫ σ, glauberFlipProb Φ hΩ β i σ *
      (g σ - g (updateCoord σ i (! σ i))) *
      ((trueCount σ : ℝ) - (trueCount (updateCoord σ i (! σ i)) : ℝ)) ∂μ =
      (1 / 2 : ℝ) * ∑ i : V,
        ((∑ σ : V → Bool, (hardSatPMF Φ hΩ β σ).toReal * glauberFlipProb Φ hΩ β i σ *
          g σ * ((trueCount σ : ℝ) - (trueCount (updateCoord σ i (! σ i)) : ℝ))) +
        (∑ σ : V → Bool, (hardSatPMF Φ hΩ β σ).toReal * glauberFlipProb Φ hΩ β i σ *
          (-g (updateCoord σ i (! σ i))) *
          ((trueCount σ : ℝ) - (trueCount (updateCoord σ i (! σ i)) : ℝ)))) := by
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [MeasureTheory.integral_fintype Integrable.of_finite, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [smul_eq_mul, hardSatMeasure_real_singleton]
    ring
  rw [hRHS]
  have havg : (∑ i : V,
      ((∑ σ : V → Bool, (hardSatPMF Φ hΩ β σ).toReal * glauberFlipProb Φ hΩ β i σ *
        g σ * ((trueCount σ : ℝ) - (trueCount (updateCoord σ i (! σ i)) : ℝ))) +
      (∑ σ : V → Bool, (hardSatPMF Φ hΩ β σ).toReal * glauberFlipProb Φ hΩ β i σ *
        (-g (updateCoord σ i (! σ i))) *
        ((trueCount σ : ℝ) - (trueCount (updateCoord σ i (! σ i)) : ℝ))))) =
      2 * ∫ σ, (hardSatNPLDeriv1 Φ β σ) ^ 2 ∂μ := by
    have hterm : ∀ i : V,
        (∑ σ : V → Bool, (hardSatPMF Φ hΩ β σ).toReal * glauberFlipProb Φ hΩ β i σ *
          g σ * ((trueCount σ : ℝ) - (trueCount (updateCoord σ i (! σ i)) : ℝ))) +
        (∑ σ : V → Bool, (hardSatPMF Φ hΩ β σ).toReal * glauberFlipProb Φ hΩ β i σ *
          (-g (updateCoord σ i (! σ i))) *
          ((trueCount σ : ℝ) - (trueCount (updateCoord σ i (! σ i)) : ℝ))) =
        2 * ∑ σ : V → Bool, (hardSatPMF Φ hΩ β σ).toReal * glauberFlipProb Φ hΩ β i σ *
          g σ * ((trueCount σ : ℝ) - (trueCount (updateCoord σ i (! σ i)) : ℝ)) := fun i ↦ by
      rw [← hswap i, two_mul]
    simp_rw [hterm, ← Finset.mul_sum, ← hLHS]
  rw [havg]
  ring

private lemma isFlippable_updateCoord_flip_iff_of_disjoint {V : Type*} {Φ : CNFFormula V}
    {σ : V → Bool} {i j : V} (hf : Φ.IsFlippable σ i) (hne : j ≠ i)
    (hdisj : ∀ c ∈ Φ.clauses, ¬ (c.Appears i ∧ c.Appears j)) :
    Φ.IsFlippable (updateCoord σ i (! σ i)) j ↔ Φ.IsFlippable σ j := by
  let τ : V → Bool := updateCoord σ i (! σ i)
  have hfl := (CNFFormula.isFlippable_iff).mp hf
  have hσ_sat : Φ.Satisfies σ := by
    cases hσi : σ i
    · have h := hfl.2; rwa [← hσi, updateCoord_self] at h
    · have h := hfl.1; rwa [← hσi, updateCoord_self] at h
  have hτ_sat : Φ.Satisfies τ := by
    cases hσi : σ i
    · simpa [τ, hσi] using hfl.1
    · simpa [τ, hσi] using hfl.2
  have hstep : ∀ (η₁ η₂ : V → Bool), Φ.Satisfies η₁ → Φ.Satisfies η₂ →
      (∀ v, v ≠ i → η₂ v = η₁ v) →
      Φ.IsFlippable η₁ j → Φ.IsFlippable η₂ j := by
    intro η₁ η₂ _ hη₂ heq hj
    rw [CNFFormula.isFlippable_iff] at hj ⊢
    have hsat_b : ∀ b : Bool, Φ.Satisfies (updateCoord η₂ j b) := fun b ↦ by
      rw [CNFFormula.satisfies_iff]
      intro c hc
      by_cases hci : c.Appears i
      · have hcj : ¬ c.Appears j := fun hjc ↦ hdisj c hc ⟨hci, hjc⟩
        rcases (CNFClause.satisfiedBy_iff).mp ((CNFFormula.satisfies_iff).mp hη₂ c hc) with
          ⟨p, hp, hsat⟩
        have hpj : p.1 ≠ j := fun h ↦ hcj ((CNFClause.appears_iff).mpr ⟨p.2, h ▸ hp⟩)
        exact (CNFClause.satisfiedBy_iff).mpr ⟨p, hp, by rw [updateCoord_of_ne hpj, hsat]⟩
      · have hc_orig : c.SatisfiedBy (updateCoord η₁ j b) := by
          cases b
          · exact (CNFFormula.satisfies_iff).mp hj.2 c hc
          · exact (CNFFormula.satisfies_iff).mp hj.1 c hc
        rcases (CNFClause.satisfiedBy_iff).mp hc_orig with ⟨p, hp, hsat⟩
        have hpi : p.1 ≠ i := fun h ↦ hci ((CNFClause.appears_iff).mpr ⟨p.2, h ▸ hp⟩)
        refine (CNFClause.satisfiedBy_iff).mpr ⟨p, hp, ?_⟩
        by_cases hpj : p.1 = j
        · subst hpj; simpa [updateCoord_same] using hsat
        · rw [updateCoord_of_ne hpj, heq p.1 hpi, ← updateCoord_of_ne (ξ := η₁) hpj (x := b),
            hsat]
    exact ⟨hsat_b true, hsat_b false⟩
  exact ⟨fun hτj ↦ hstep τ σ hτ_sat hσ_sat (fun v hv ↦ by simp [τ, updateCoord_of_ne hv]) hτj,
    fun hσj ↦ hstep σ τ hσ_sat hτ_sat (fun v hv ↦ by simp [τ, updateCoord_of_ne hv]) hσj⟩

private lemma abs_deriv1_sub_le_of_isBoundedClauseSAT {V : Type*} [Fintype V]
    {Φ : CNFFormula V} {m : ℝ} {k d : ℕ} (hΦ : Φ.IsBoundedClauseSAT m k d)
    (β : ℝ) {σ : V → Bool} {i : V} (hf : Φ.IsFlippable σ i) :
    |(-hardSatNPLDeriv1 Φ β σ) - (-hardSatNPLDeriv1 Φ β (updateCoord σ i (! σ i)))| ≤
      1 + (d : ℝ) * ((k - 1 : ℕ) : ℝ) := by
  classical
  have hΦ' := (CNFFormula.isBoundedClauseSAT_iff).mp hΦ
  have hfl := (CNFFormula.isFlippable_iff).mp hf
  let τ : V → Bool := updateCoord σ i (! σ i)
  let q : ℝ := Real.exp β / (Real.exp β + 1)
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := by
    rw [div_le_one (add_pos (Real.exp_pos β) one_pos)]
    linarith
  let term : (V → Bool) → V → ℝ := fun η j ↦ flippableInd Φ η j * (q - ((η j).toNat : ℝ))
  have hdiff_eq : (-hardSatNPLDeriv1 Φ β σ) - (-hardSatNPLDeriv1 Φ β τ) =
      ∑ j : V, (term τ j - term σ j) := by
    dsimp only [term, q]
    simp_rw [hardSatNPLDeriv1_eq_sum_flippable, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  let nhds : Finset V := (Φ.clauses.filter fun c ↦ c.Appears i).biUnion fun c ↦ c.vars.erase i
  have hnhds_card : nhds.card ≤ d * (k - 1) := by
    refine Finset.card_biUnion_le.trans ?_
    have hterm_le : ∀ c ∈ Φ.clauses.filter fun c ↦ c.Appears i, (c.vars.erase i).card ≤ k - 1 := by
      intro c hc
      rw [Finset.mem_filter] at hc
      have hci : i ∈ c.vars := (CNFClause.mem_vars).mpr hc.2
      rw [Finset.card_erase_of_mem hci, CNFClause.card_vars]
      exact Nat.sub_le_sub_right ((hΦ'.1 c hc.1).2) 1
    refine (Finset.sum_le_sum hterm_le).trans ?_
    rw [Finset.sum_const, smul_eq_mul]
    have hdeg : (Φ.clauses.filter fun c ↦ c.Appears i).card ≤ d := by
      simpa [CNFFormula.varDegree_def] using hΦ'.2 i
    exact Nat.mul_le_mul_right _ hdeg
  have hi_not_nhds : i ∉ nhds := by
    simp only [nhds, Finset.mem_biUnion, not_exists, not_and]
    intro c _ hmem
    exact (Finset.mem_erase.mp hmem).1 rfl
  have hout : ∀ j : V, j ≠ i → j ∉ nhds → term τ j - term σ j = 0 := fun j hj hjn ↦ by
    have hdisj : ∀ c ∈ Φ.clauses, ¬ (c.Appears i ∧ c.Appears j) := by
      rintro c hc ⟨hci, hcj⟩
      apply hjn
      refine Finset.mem_biUnion.mpr ⟨c, Finset.mem_filter.mpr ⟨hc, hci⟩, ?_⟩
      exact Finset.mem_erase.mpr ⟨hj, (CNFClause.mem_vars).mpr hcj⟩
    have hflip_eq : flippableInd Φ τ j = flippableInd Φ σ j := by
      have heqv := isFlippable_updateCoord_flip_iff_of_disjoint hf hj hdisj
      by_cases hσj : Φ.IsFlippable σ j
      · rw [flippableInd_of_isFlippable (heqv.mpr hσj), flippableInd_of_isFlippable hσj]
      · rw [flippableInd_of_not_isFlippable (fun h ↦ hσj (heqv.mp h)),
          flippableInd_of_not_isFlippable hσj]
    have hval : τ j = σ j := updateCoord_of_ne hj
    simp [term, hflip_eq, hval]
  have hsum_split : (∑ j : V, (term τ j - term σ j)) =
      (term τ i - term σ i) + ∑ j ∈ nhds, (term τ j - term σ j) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    congr 1
    refine (Finset.sum_subset (fun j hj ↦ Finset.mem_erase.mpr
      ⟨fun (h : j = i) ↦ hi_not_nhds (h ▸ hj), Finset.mem_univ j⟩) fun j hj hjn ↦ ?_).symm
    exact hout j (Finset.mem_erase.mp hj).1 hjn
  have hi_bound : |term τ i - term σ i| ≤ 1 := by
    have hτi : Φ.IsFlippable τ i := by
      rw [CNFFormula.isFlippable_iff]
      by_cases hσi : σ i
      · simp only [τ, hσi, Bool.not_true, updateCoord_idem]
        exact ⟨hfl.1, hfl.2⟩
      · have hσf : σ i = false := Bool.eq_false_iff.mpr hσi
        simp only [τ, hσf, Bool.not_false, updateCoord_idem]
        exact ⟨hfl.1, hfl.2⟩
    have hdiff_bool : |((τ i).toNat : ℝ) - ((σ i).toNat : ℝ)| = 1 := by
      cases hσi : σ i <;> simp [τ, hσi, updateCoord_same]
    simp only [term, flippableInd_of_isFlippable hτi, flippableInd_of_isFlippable hf, one_mul]
    rw [show q - ((τ i).toNat : ℝ) - (q - ((σ i).toNat : ℝ)) =
      -(((τ i).toNat : ℝ) - ((σ i).toNat : ℝ)) by ring, abs_neg, hdiff_bool]
  have hj_bound : ∀ j ∈ nhds, |term τ j - term σ j| ≤ 1 := fun j hj ↦ by
    have hne : j ≠ i := fun h ↦ hi_not_nhds (h ▸ hj)
    have hval : τ j = σ j := updateCoord_of_ne hne
    have h_ab : |q - ((σ j).toNat : ℝ)| ≤ 1 := by
      cases σ j <;> rw [abs_le] <;> constructor <;> simp <;> linarith
    have hdiff_fl : |flippableInd Φ τ j - flippableInd Φ σ j| ≤ 1 := by
      by_cases h1 : Φ.IsFlippable τ j <;> by_cases h2 : Φ.IsFlippable σ j <;>
        simp [flippableInd_of_isFlippable, flippableInd_of_not_isFlippable, h1, h2]
    calc
      |term τ j - term σ j| =
          |(flippableInd Φ τ j - flippableInd Φ σ j) * (q - ((σ j).toNat : ℝ))| := by
        simp only [term, hval]; ring_nf
      _ = |flippableInd Φ τ j - flippableInd Φ σ j| * |q - ((σ j).toNat : ℝ)| := abs_mul _ _
      _ ≤ 1 * 1 := mul_le_mul hdiff_fl h_ab (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  rw [hdiff_eq, hsum_split]
  refine (abs_add_le _ _).trans ?_
  have hsum_abs : |∑ j ∈ nhds, (term τ j - term σ j)| ≤ (nhds.card : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun j hj ↦ hj_bound j hj).trans_eq ?_
    simp
  have hnhds_real : (nhds.card : ℝ) ≤ (d : ℝ) * ((k - 1 : ℕ) : ℝ) := by
    exact_mod_cast hnhds_card
  linarith

/-- General second-moment upper bound on `hardSatNPLDeriv1` for any width- and degree-bounded
CNF formula `Φ.IsBoundedClauseSAT m k d`. -/
theorem integral_hardSatNPLDeriv1_sq_le_of_isBoundedClauseSAT {V : Type*} [Fintype V]
    {Φ : CNFFormula V} {m : ℝ} {k d : ℕ} (hΦ : Φ.IsBoundedClauseSAT m k d)
    (hΩ : ∃ σ, Φ.Satisfies σ) (β : ℝ) :
    ∫ σ, (hardSatNPLDeriv1 Φ β σ) ^ 2 ∂(hardSatMeasure Φ hΩ β) ≤
      ((1 + (d : ℝ) * ((k - 1 : ℕ) : ℝ)) / 2) * (Fintype.card V : ℝ) := by
  classical
  rw [hardSatNPLDeriv1_sq_exchangeable_identity hΩ β]
  have hsite : ∀ i : V, ∫ σ, glauberFlipProb Φ hΩ β i σ *
      ((-hardSatNPLDeriv1 Φ β σ) - (-hardSatNPLDeriv1 Φ β (updateCoord σ i (! σ i)))) *
      ((trueCount σ : ℝ) - (trueCount (updateCoord σ i (! σ i)) : ℝ))
        ∂(hardSatMeasure Φ hΩ β) ≤ 1 + (d : ℝ) * ((k - 1 : ℕ) : ℝ) := fun i ↦ by
    rw [MeasureTheory.integral_fintype Integrable.of_finite]
    have hterm_le : ∀ σ : V → Bool,
        (hardSatMeasure Φ hΩ β).real {σ} • (glauberFlipProb Φ hΩ β i σ *
          ((-hardSatNPLDeriv1 Φ β σ) - (-hardSatNPLDeriv1 Φ β (updateCoord σ i (! σ i)))) *
          ((trueCount σ : ℝ) - (trueCount (updateCoord σ i (! σ i)) : ℝ))) ≤
          (hardSatPMF Φ hΩ β σ).toReal * (1 + (d : ℝ) * ((k - 1 : ℕ) : ℝ)) := fun σ ↦ by
      rw [smul_eq_mul, hardSatMeasure_real_singleton]
      by_cases hσ : Φ.Satisfies σ
      · by_cases hf : Φ.IsFlippable σ i
        · have hprob : 0 ≤ glauberFlipProb Φ hΩ β i σ ∧ glauberFlipProb Φ hΩ β i σ ≤ 1 := by
            rw [glauberFlipProb_def]
            exact ⟨siteCondProb_nonneg _ _ _, siteCondProb_le_one _ _ _⟩
          have hcdiff : |(trueCount σ : ℝ) - (trueCount (updateCoord σ i (! σ i)) : ℝ)| = 1 := by
            have hsucc : (trueCount (updateCoord σ i true) : ℝ) =
                (trueCount (updateCoord σ i false) : ℝ) + 1 := by
              exact_mod_cast trueCount_updateCoord_true_eq_succ σ i
            cases hσi : σ i
            · have hσ_eq : trueCount σ = trueCount (updateCoord σ i false) := by
                rw [← hσi, updateCoord_self]
              rw [Bool.not_false, hσ_eq, hsucc]
              simp
            · have hσ_eq : trueCount σ = trueCount (updateCoord σ i true) := by
                rw [← hσi, updateCoord_self]
              rw [Bool.not_true, hσ_eq, hsucc]
              simp
          have hprod_le : glauberFlipProb Φ hΩ β i σ *
              ((-hardSatNPLDeriv1 Φ β σ) - (-hardSatNPLDeriv1 Φ β (updateCoord σ i (! σ i)))) *
              ((trueCount σ : ℝ) - (trueCount (updateCoord σ i (! σ i)) : ℝ)) ≤
              1 + (d : ℝ) * ((k - 1 : ℕ) : ℝ) := by
            refine (le_abs_self _).trans ?_
            rw [abs_mul, abs_mul, abs_of_nonneg hprob.1, hcdiff, mul_one]
            calc
              glauberFlipProb Φ hΩ β i σ *
                  |(-hardSatNPLDeriv1 Φ β σ) - (-hardSatNPLDeriv1 Φ β (updateCoord σ i (! σ i)))| ≤
                  1 * |(-hardSatNPLDeriv1 Φ β σ) -
                    (-hardSatNPLDeriv1 Φ β (updateCoord σ i (! σ i)))| :=
                mul_le_mul_of_nonneg_right hprob.2 (abs_nonneg _)
              _ = |(-hardSatNPLDeriv1 Φ β σ) -
                    (-hardSatNPLDeriv1 Φ β (updateCoord σ i (! σ i)))| := one_mul _
              _ ≤ 1 + (d : ℝ) * ((k - 1 : ℕ) : ℝ) :=
                abs_deriv1_sub_le_of_isBoundedClauseSAT hΦ β hf
          exact mul_le_mul_of_nonneg_left hprod_le ENNReal.toReal_nonneg
        · rw [glauberFlipProb_eq_zero_of_not_isFlippable hΩ β hσ hf, zero_mul, zero_mul, mul_zero]
          exact mul_nonneg ENNReal.toReal_nonneg (by positivity)
      · rw [hardSatPMF_apply_of_not_satisfies Φ hΩ β hσ, ENNReal.toReal_zero, zero_mul, zero_mul]
    refine (Finset.sum_le_sum fun σ _ ↦ hterm_le σ).trans ?_
    rw [← Finset.sum_mul]
    have hsum_pmf : (∑ σ : V → Bool, (hardSatPMF Φ hΩ β σ).toReal) = 1 := by
      have htot : (∑ σ : V → Bool, hardSatPMF Φ hΩ β σ) = 1 := by
        simpa [tsum_fintype] using (hardSatPMF Φ hΩ β).tsum_coe
      rw [← ENNReal.toReal_sum fun σ _ ↦ ((hardSatPMF Φ hΩ β).apply_lt_top σ).ne, htot,
        ENNReal.toReal_one]
    rw [hsum_pmf, one_mul]
  calc
    (1 / 2 : ℝ) * ∑ i : V, ∫ σ, glauberFlipProb Φ hΩ β i σ *
        ((-hardSatNPLDeriv1 Φ β σ) - (-hardSatNPLDeriv1 Φ β (updateCoord σ i (! σ i)))) *
        ((trueCount σ : ℝ) - (trueCount (updateCoord σ i (! σ i)) : ℝ))
          ∂(hardSatMeasure Φ hΩ β)
      ≤ (1 / 2 : ℝ) * ∑ _i : V, (1 + (d : ℝ) * ((k - 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hsite i) (by positivity)
    _ = ((1 + (d : ℝ) * ((k - 1 : ℕ) : ℝ)) / 2) * (Fintype.card V : ℝ) := by
      simp [Finset.sum_const, nsmul_eq_mul]; ring

/-- Second-moment upper bound on the first derivative of Hard-SAT NPL
(`\label{lemma:upper_bound}`): for `1 ≤ k`, `1 ≤ d`, `Φ.IsKSAT k d`, and `hΩ : ∃ σ, Φ.Satisfies σ`,
$\mathbf{E}_{\sigma \sim \Pr_{\Phi, \beta}}[(\phi_1(\beta; \sigma))^2] \le k d |V|$. -/
theorem integral_hardSatNPLDeriv1_sq_le {V : Type*} [Fintype V] {Φ : CNFFormula V} {k d : ℕ}
    (hk : 1 ≤ k) (hd : 1 ≤ d) (hΦ : Φ.IsKSAT k d) (hΩ : ∃ σ, Φ.Satisfies σ) (β : ℝ) :
    ∫ σ, (hardSatNPLDeriv1 Φ β σ) ^ 2 ∂(hardSatMeasure Φ hΩ β) ≤
      (k : ℝ) * (d : ℝ) * (Fintype.card V : ℝ) := by
  have hΦ' := (CNFFormula.isKSAT_iff).mp hΦ
  have hbd : Φ.IsBoundedClauseSAT 0 k d :=
    (CNFFormula.isBoundedClauseSAT_iff).mpr
      ⟨fun c hc ↦ ⟨Nat.cast_nonneg _, (hΦ'.1 c hc).le⟩, hΦ'.2⟩
  refine (integral_hardSatNPLDeriv1_sq_le_of_isBoundedClauseSAT hbd hΩ β).trans ?_
  have h1 : (1 + (d : ℝ) * ((k - 1 : ℕ) : ℝ)) / 2 ≤ (k : ℝ) * (d : ℝ) := by
    have hk_sub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub hk, Nat.cast_one]
    have hkd : (1 : ℝ) ≤ (k : ℝ) * (d : ℝ) := by
      exact_mod_cast Nat.mul_pos hk hd
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    rw [hk_sub]
    nlinarith
  exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)

end SecondMomentBound

end Papers.arxiv_2311_03332

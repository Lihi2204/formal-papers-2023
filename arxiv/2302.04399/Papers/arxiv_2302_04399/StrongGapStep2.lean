module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dimitrios Los and Thomas Sauerwald, "Balanced Allocations in Batches: The Tower of Two Choices",
arXiv:2302.04399 (v2), https://arxiv.org/abs/2302.04399 (SPAA 2023,
https://doi.org/10.1145/3558481.3591088). Original paper copyright (c) 2023 Dimitrios Los and
Thomas Sauerwald, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2302_04399.StrongGapStep1B

/-!
# Section 4.2: Overloaded-Bin Potential, Lemma 4.9, Theorem 4.1, and Instantiations

This module formalizes Step 2 of Section 4 (`main.tex` lines 605–649 and 1040–1145) of Dimitrios
Los and Thomas Sauerwald, *Balanced Allocations in Batches: The Tower of Two Choices*
(`arXiv:2302.04399v2`), under standard Lean axioms.

## Main declarations

* Overloaded-bin potential `Λ` (`lambdaParam`, `zThreshold`, `lambdaBin`, `lambdaPotential`) with
  nonnegativity, sorting invariance, measurability, and gap extraction.
* Pointwise top-`δn` probability bounds (`le_one_sub_eps_div_of_satisfiesC1_satisfiesC3`,
  `onePlusBetaVec_le_of_le_quarter`, `mixedQuantileHalfVec_le_of_le_half`,
  `tieBrokenProbVec_le_of_antitone_of_forall_le`).
* Lemma 4.9 (`lem_lambda_drops_scaled`, `lem_lambda_drops`): one-batch conditional expectation drop
  of `Λ` on the event `{Γ₂ ≤ c̃ * n}` for all `n ≥ 2` and `2 * n * log n ≤ b`.
* Theorem 4.1 (`thm_batching_strong_gap_bound_scaled`, `thm_batching_strong_gap_bound`):
  `O(√((b / n) * log n))` high-probability gap bound for all `n ≥ 1`, `2 * n * log n ≤ b ≤ n ^ 3`,
  `IsFiniteMgfDist μ ζ S`, and `b ∣ m`.
* Section 4 concrete instantiations (`onePlusBeta_strong_gap_bound`,
  `onePlusBeta_strong_gap_bound_tieBroken`, `mixedQuantileHalf_strong_gap_bound`,
  `mixedQuantileHalf_strong_gap_bound_tieBroken`).

## Source correspondence

* `main.tex`, Section 4 (`thm:batching_strong_gap_bound`, lines
  605–649 and 1087–1145): `thm_batching_strong_gap_bound`, `onePlusBeta_strong_gap_bound`,
  `mixedQuantileHalf_strong_gap_bound`.
* `main.tex`, Section 4.2 (`lem:lambda_drops`, lines 1044–1084):
  `lem_lambda_drops`.

## Formalization notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2302_04399

open Finset MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators

/-! ### 1. Overloaded-Bin Potential `Λ` (`main.tex` lines 645–649) -/

/-- Smoothing parameter `λ := ε / (4 * C * S)` for the overloaded-bin potential `Λ`. -/
@[expose] def lambdaParam (ε C S : ℝ) : ℝ := ε / (4 * C * S)

theorem lambdaParam_def : lambdaParam = fun ε C S ↦ ε / (4 * C * S) := rfl

@[simp, grind =]
theorem lambdaParam_apply (ε C S : ℝ) : lambdaParam ε C S = ε / (4 * C * S) := rfl

/-- Overload threshold `z := log (c̃ / δ) / γ₂` above which at most `δ * n` bins lie when
`Γ₂ ≤ c̃ * n`. -/
@[expose] def zThreshold (γ₂ δ : ℝ) : ℝ := Real.log (strongGapDriftConst δ / δ) / γ₂

theorem zThreshold_def :
    zThreshold = fun γ₂ δ ↦ Real.log (strongGapDriftConst δ / δ) / γ₂ := rfl

@[simp, grind =]
theorem zThreshold_apply (γ₂ δ : ℝ) :
    zThreshold γ₂ δ = Real.log (strongGapDriftConst δ / δ) / γ₂ := rfl

/-- Single-bin contribution `Λ_i(λ, z, y) := exp (λ * (y i - z))` if `z ≤ y i`, and `0`
otherwise. -/
@[expose] def lambdaBin {n : ℕ} (lam z : ℝ) (y : Fin n → ℝ) (i : Fin n) : ℝ :=
  if z ≤ y i then Real.exp (lam * (y i - z)) else 0

theorem lambdaBin_def {n : ℕ} (lam z : ℝ) (y : Fin n → ℝ) :
    lambdaBin lam z y = fun i ↦ if z ≤ y i then Real.exp (lam * (y i - z)) else 0 := rfl

@[simp, grind =]
theorem lambdaBin_apply {n : ℕ} (lam z : ℝ) (y : Fin n → ℝ) (i : Fin n) :
    lambdaBin lam z y i = if z ≤ y i then Real.exp (lam * (y i - z)) else 0 := rfl

/-- Overloaded-bin potential `Λ(λ, z, y) := ∑ i, Λ_i(λ, z, y)`. -/
@[expose] def lambdaPotential {n : ℕ} (lam z : ℝ) (y : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, lambdaBin lam z y i

theorem lambdaPotential_def {n : ℕ} :
    lambdaPotential (n := n) = fun lam z y ↦
      ∑ i : Fin n, if z ≤ y i then Real.exp (lam * (y i - z)) else 0 := rfl

@[simp, grind =]
theorem lambdaPotential_apply {n : ℕ} (lam z : ℝ) (y : Fin n → ℝ) :
    lambdaPotential lam z y =
      ∑ i : Fin n, if z ≤ y i then Real.exp (lam * (y i - z)) else 0 := rfl

theorem lambdaPotential_eq_sum_lambdaBin {n : ℕ} (lam z : ℝ) (y : Fin n → ℝ) :
    lambdaPotential lam z y = ∑ i : Fin n, lambdaBin lam z y i := rfl

theorem lambdaBin_nonneg {n : ℕ} (lam z : ℝ) (y : Fin n → ℝ) (i : Fin n) :
    0 ≤ lambdaBin lam z y i := by
  rw [lambdaBin_apply]; split_ifs <;> positivity

theorem lambdaPotential_nonneg {n : ℕ} (lam z : ℝ) (y : Fin n → ℝ) :
    0 ≤ lambdaPotential lam z y :=
  sum_nonneg fun i _ ↦ lambdaBin_nonneg lam z y i

theorem lambdaBin_le_exp_sub {n : ℕ} (lam z : ℝ) (y : Fin n → ℝ) (i : Fin n) :
    lambdaBin lam z y i ≤ Real.exp (lam * (y i - z)) := by
  rw [lambdaBin_apply]; split_ifs
  · exact le_rfl
  · positivity

theorem lambdaBin_le_lambdaPotential {n : ℕ} (lam z : ℝ) (y : Fin n → ℝ) (i : Fin n) :
    lambdaBin lam z y i ≤ lambdaPotential lam z y :=
  single_le_sum (fun j _ ↦ lambdaBin_nonneg lam z y j) (mem_univ i)

theorem lambdaPotential_le_exp_mul_phiPotential {n : ℕ} (lam z : ℝ) (y : Fin n → ℝ) :
    lambdaPotential lam z y ≤ Real.exp (-(lam * z)) * phiPotential lam y := by
  rw [lambdaPotential_eq_sum_lambdaBin, phiPotential_eq_sum_phiBin, mul_sum]
  refine sum_le_sum fun i _ ↦ (lambdaBin_le_exp_sub lam z y i).trans_eq ?_
  rw [phiBin_apply, ← Real.exp_add]; congr 1; ring

theorem lambdaPotential_sortDesc {n : ℕ} (lam z : ℝ) (y : Fin n → ℝ) :
    lambdaPotential lam z (sortDesc y) = lambdaPotential lam z y := by
  simp only [lambdaPotential_apply]
  exact sum_comp_sortDesc (fun v ↦ if z ≤ v then Real.exp (lam * (v - z)) else 0) y

theorem lambdaPotential_batchSortedUpdate {n b : ℕ} (lam z : ℝ) (y : Fin n → ℝ)
    (bins : Fin b → Fin n) (weights : Fin b → ℝ) (r : ℕ) :
    lambdaPotential lam z (batchSortedUpdate y bins weights r) =
      lambdaPotential lam z (batchRawUpdate y bins weights r) := by
  rw [batchSortedUpdate_def, lambdaPotential_sortDesc]

theorem lambdaPotential_zero {n : ℕ} {lam z : ℝ} (hz : 0 < z) :
    lambdaPotential lam z (0 : Fin n → ℝ) = 0 := by
  simp only [lambdaPotential_apply, Pi.zero_apply, not_le.mpr hz, ↓reduceIte, sum_const_zero]

theorem measurable_lambdaBin {n : ℕ} (lam z : ℝ) (i : Fin n) :
    Measurable (fun y : Fin n → ℝ ↦ lambdaBin lam z y i) := by
  have hpi : Measurable (fun y : Fin n → ℝ ↦ y i) := measurable_pi_apply i
  simp only [lambdaBin_apply]
  exact Measurable.ite (hpi measurableSet_Ici)
    (Real.measurable_exp.comp (measurable_const.mul (hpi.sub measurable_const))) measurable_const

theorem measurable_lambdaPotential {n : ℕ} (lam z : ℝ) :
    Measurable (fun y : Fin n → ℝ ↦ lambdaPotential lam z y) :=
  Finset.measurable_sum _ fun i _ ↦ measurable_lambdaBin lam z i

theorem gap_le_of_lambdaPotential_le {n : ℕ} {lam z M : ℝ} (hlam : 0 < lam) (hM : 1 ≤ M)
    {y : Fin n → ℝ} (hy : lambdaPotential lam z y ≤ M) (i : Fin n) :
    y i ≤ z + Real.log M / lam := by
  by_cases hzi : z ≤ y i
  · have hexp : Real.exp (lam * (y i - z)) ≤ M := by
      have h1 := (lambdaBin_le_lambdaPotential lam z y i).trans hy
      simpa only [lambdaBin_apply, hzi, ↓reduceIte] using h1
    have hlog : lam * (y i - z) ≤ Real.log M :=
      (Real.le_log_iff_exp_le (lt_of_lt_of_le zero_lt_one hM)).mpr hexp
    have hdiv : y i - z ≤ Real.log M / lam := (le_div_iff₀' hlam).mpr hlog
    linarith
  · have hlog : 0 ≤ Real.log M := Real.log_nonneg hM
    have hdiv : 0 ≤ Real.log M / lam := div_nonneg hlog hlam.le
    linarith [not_le.mp hzi]

theorem zThreshold_pos {γ₂ δ : ℝ} (hγ₂ : 0 < γ₂) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 < zThreshold γ₂ δ := by
  rw [zThreshold_apply]
  have h1 : 1 < strongGapDriftConst δ / δ := by
    rw [one_lt_div hδ0]; linarith [strongGapDriftConst_ge_256 hδ0 hδ1]
  exact div_pos (Real.log_pos h1) hγ₂

theorem card_ge_zThreshold_le {n : ℕ} {γ₂ δ : ℝ} (hγ₂ : 0 < γ₂) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {y : Fin n → ℝ} (hΓ : gammaPotential γ₂ y ≤ strongGapDriftConst δ * (n : ℝ)) :
    ((Finset.univ.filter (fun i : Fin n ↦ zThreshold γ₂ δ ≤ y i)).card : ℝ) ≤ δ * (n : ℝ) := by
  have hc_pos : 0 < strongGapDriftConst δ := strongGapDriftConst_pos hδ0 hδ1
  have h1 := (card_ge_le_gammaPotential_mul_exp_neg hγ₂.le y (zThreshold γ₂ δ)).trans
    (mul_le_mul_of_nonneg_right hΓ (Real.exp_nonneg _))
  have hexp : Real.exp (-γ₂ * zThreshold γ₂ δ) = δ / strongGapDriftConst δ := by
    rw [zThreshold_apply, show -γ₂ * (Real.log (strongGapDriftConst δ / δ) / γ₂) =
      -Real.log (strongGapDriftConst δ / δ) by field_simp [hγ₂.ne'], Real.exp_neg,
      Real.exp_log (div_pos hc_pos hδ0), inv_div]
  rw [hexp] at h1
  exact h1.trans_eq (by field_simp [hc_pos.ne'])

/-! ### 2. Pointwise Top-`δn` Probability Bounds -/

private lemma card_filter_add_one_le {n : ℕ} (i : Fin n) :
    (Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) + 1 ≤ (i : ℕ) + 1)).card = (i : ℕ) + 1 := by
  have hsub : Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) + 1 ≤ (i : ℕ) + 1) = Finset.Iic i := by
    ext j; rw [Finset.mem_filter, Finset.mem_Iic, Fin.le_def]
    exact (and_iff_right (Finset.mem_univ j)).trans Nat.add_le_add_iff_right
  rw [hsub, Fin.card_Iic]

private lemma add_one_le_card_filter_of_antitone {n : ℕ} {y : Fin n → ℝ} {z : ℝ}
    (hy : Antitone y) {i : Fin n} (hi : z ≤ y i) :
    ((i : ℕ) + 1 : ℝ) ≤ ((Finset.univ.filter (fun j : Fin n ↦ z ≤ y j)).card : ℝ) := by
  have hsub : Finset.Iic i ⊆ Finset.univ.filter (fun j : Fin n ↦ z ≤ y j) := fun j hj ↦
    mem_filter.mpr ⟨mem_univ j, hi.trans (hy (Finset.mem_Iic.mp hj))⟩
  have hcard : (i : ℕ) + 1 ≤ (Finset.univ.filter (fun j : Fin n ↦ z ≤ y j)).card := by
    simpa only [Fin.card_Iic] using Finset.card_le_card hsub
  exact_mod_cast hcard

/-- Under Conditions `C₁(δ, ε)` and `C₃(1 + ε)`, every top-`δn` bin has allocation probability at
most `(1 - ε) / n` (in fact equal to `(1 - ε) / n`). -/
theorem le_one_sub_eps_div_of_satisfiesC1_satisfiesC3 {n : ℕ} (hn : 1 ≤ n)
    {p : Fin n → ℝ} {δ ε : ℝ} (hC1 : SatisfiesC1 p δ ε) (hC3 : SatisfiesC3 p (1 + ε))
    {i : Fin n} (hi : ((i : ℕ) + 1 : ℝ) ≤ δ * (n : ℝ)) :
    p i ≤ (1 - ε) / (n : ℝ) := by
  let S : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) + 1 ≤ (i : ℕ) + 1)
  have hlo : ∀ j : Fin n, (1 - ε) / (n : ℝ) ≤ p j := fun j ↦ by
    have hj := (abs_le.mp (hC3.2 j)).1
    simp only [add_sub_cancel_left] at hj
    linarith [show 1 / (n : ℝ) - ε / (n : ℝ) = (1 - ε) / (n : ℝ) by ring]
  have hsum_le : (∑ j ∈ S, p j) ≤ (1 - ε) * ((((i : ℕ) + 1 : ℕ) : ℝ) / (n : ℝ)) :=
    hC1.2.2.2.2.1 ((i : ℕ) + 1) (by omega) (by exact_mod_cast hi)
  have hsum_const : (∑ _ ∈ S, ((1 - ε) / (n : ℝ))) =
      (1 - ε) * ((((i : ℕ) + 1 : ℕ) : ℝ) / (n : ℝ)) := by
    rw [sum_const, card_filter_add_one_le i, nsmul_eq_mul]; push_cast; ring
  have hdiff_le : (∑ j ∈ S, (p j - (1 - ε) / (n : ℝ))) ≤ 0 := by
    rw [sum_sub_distrib, hsum_const]; linarith
  have hi_mem : i ∈ S := mem_filter.mpr ⟨mem_univ i, le_rfl⟩
  have hsingle : p i - (1 - ε) / (n : ℝ) ≤ ∑ j ∈ S, (p j - (1 - ε) / (n : ℝ)) :=
    single_le_sum (fun j _ ↦ sub_nonneg.mpr (hlo j)) hi_mem
  have _ := hn
  linarith

/-- Pointwise top-`n/4` probability upper bound for the `(1 + β)`-process. -/
theorem onePlusBetaVec_le_of_le_quarter {n : ℕ} {β : ℝ} (hβ : 0 < β) {i : Fin n}
    (hi : ((i : ℕ) + 1 : ℝ) ≤ (1 / 4 : ℝ) * (n : ℝ)) :
    onePlusBetaVec n β i ≤ (1 - β / 2) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr i.pos
  rw [onePlusBetaVec_apply]
  have hnum : (2 * ((i : ℕ) + 1 : ℝ) - 1) / (n : ℝ) ^ 2 ≤ 1 / (2 * (n : ℝ)) := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hn_pos) (by positivity)]
    nlinarith
  have h1 := mul_le_mul_of_nonneg_left hnum hβ.le
  have hid : (1 - β) * (1 / (n : ℝ)) + β * (1 / (2 * (n : ℝ))) = (1 - β / 2) / (n : ℝ) := by
    field_simp [hn_pos.ne']; ring
  linarith

/-- Pointwise top-`n/2` probability upper bound for `Quantile(1/2)` mixed with `One-Choice`. -/
theorem mixedQuantileHalfVec_le_of_le_half {n : ℕ} {η : ℝ} (hη : 0 < η) {i : Fin n}
    (hi : ((i : ℕ) + 1 : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ)) :
    mixedQuantileHalfVec n η i ≤ (1 - η / 2) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr i.pos
  have hi' : ((i : ℕ) + 1 : ℝ) ≤ (n : ℝ) / 2 := by linarith
  rw [mixedQuantileHalfVec_apply]
  simp only [hi', ↓reduceIte]
  have _ := hη
  exact le_of_eq (by field_simp [hn_pos.ne']; ring)

/-- Random tie-breaking preserves an upper bound `B` on the allocation probabilities of bins with
load at least `z` whenever `y` is non-increasing and at most `δ * n` bins have load at least
`z`. -/
theorem tieBrokenProbVec_le_of_antitone_of_forall_le {n : ℕ} {p y : Fin n → ℝ} {z δ B : ℝ}
    (hy : Antitone y)
    (hcard : ((Finset.univ.filter (fun j : Fin n ↦ z ≤ y j)).card : ℝ) ≤ δ * (n : ℝ))
    (hp : ∀ j : Fin n, ((j : ℕ) + 1 : ℝ) ≤ δ * (n : ℝ) → p j ≤ B)
    {i : Fin n} (hi : z ≤ y i) :
    tieBrokenProbVec p y i ≤ B := by
  let S : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ y j = y i)
  have hS_pos_nat : 0 < S.card :=
    Finset.card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, rfl⟩⟩
  have hS_pos : 0 < (S.card : ℝ) := Nat.cast_pos.mpr hS_pos_nat
  rw [tieBrokenProbVec_apply, div_le_iff₀ hS_pos]
  calc
    (∑ j ∈ S, p j) ≤ ∑ _ ∈ S, B :=
      sum_le_sum fun j hj ↦ hp j <|
        (add_one_le_card_filter_of_antitone hy ((mem_filter.mp hj).2 ▸ hi)).trans hcard
    _ = B * (S.card : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_comm]

/-! ### 3. Lemma 4.9 (`lem_lambda_drops_scaled`, `lem_lambda_drops`) -/

private lemma measurable_batchSortedUpdate_prod' {n b : ℕ} (hn : 0 < n)
    {policy : ℕ → AllocTraj → Fin n → ℝ}
    (hpol_meas : ∀ j : ℕ, Measurable[allocFiltration (j * b)] (policy j)) (k r : ℕ)
    {f : (Fin n → ℝ) → ℝ} (hf : Measurable f) :
    Measurable[(allocFiltration (k * b)).prod inferInstance]
      (Function.uncurry fun ω (w : Fin b → BatchStepSpace) ↦
        f (batchSortedUpdate (batchSortedLoad hn b policy k ω)
          (fun l : Fin b ↦ sampleBin hn (policy k ω) (w l).1) (fun l : Fin b ↦ (w l).2) r)) := by
  let mF :=
    (allocFiltration (k * b)).prod (inferInstance : MeasurableSpace (Fin b → BatchStepSpace))
  have hfst : Measurable[mF, allocFiltration (k * b)] Prod.fst :=
    @measurable_fst _ _ (allocFiltration (k * b)) _
  have hsnd : Measurable[mF, inferInstance]
      (Prod.snd : AllocTraj × (Fin b → BatchStepSpace) → Fin b → BatchStepSpace) :=
    @measurable_snd _ _ (allocFiltration (k * b)) _
  refine (hf.comp (measurable_sortDesc n)).comp (measurable_pi_iff.mpr fun i ↦ ?_)
  rw [show (fun q : AllocTraj × (Fin b → BatchStepSpace) ↦ batchRawUpdate
      (batchSortedLoad hn b policy k q.1)
      (fun l : Fin b ↦ sampleBin hn (policy k q.1) (q.2 l).1) (fun l : Fin b ↦ (q.2 l).2) r i) =
      fun q ↦ batchSortedLoad hn b policy k q.1 i + ∑ l ∈ Finset.univ.filter
        (fun l : Fin b ↦ (l : ℕ) < r), ((if sampleBin hn (policy k q.1) (q.2 l).1 = i
          then (q.2 l).2 else 0) - (q.2 l).2 / (n : ℝ)) from
        funext fun q ↦ batchRawUpdate_apply _ _ _ _ _]
  refine ((measurable_pi_apply i).comp ((measurable_batchSortedLoad hn b hpol_meas k).comp
    hfst)).add (Finset.measurable_sum _ fun l _ ↦ ?_)
  have hpl : Measurable[mF] (fun q ↦ q.2 l) := (measurable_pi_apply l).comp hsnd
  have hbin : Measurable[mF] (fun q ↦ sampleBin hn (policy k q.1) (q.2 l).1) :=
    (measurable_uncurry_sampleBin hn).comp
      (((hpol_meas k).comp hfst).prodMk (measurable_fst.comp hpl))
  have hw : Measurable[mF] (fun q ↦ (q.2 l).2) := measurable_snd.comp hpl
  exact (Measurable.ite (hbin (measurableSet_singleton i)) hw measurable_const).sub (hw.div_const _)

private lemma eps0_bounds {n b : ℕ} (hn : 2 ≤ n)
    (hb : 2 * (n : ℝ) * Real.log (n : ℝ) ≤ (b : ℝ)) :
    let ε₀ : ℝ := Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ))
    0 < (b : ℝ) ∧ 0 < ε₀ ∧ ε₀ ≤ 1 / Real.sqrt 2 ∧ ε₀ < 1 ∧
      ε₀ ^ 2 = ((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ) := by
  intro ε₀
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < n) : (1 : ℝ) < n)
  have hb_pos : (0 : ℝ) < b := lt_of_lt_of_le (by positivity) hb
  have hε0_pos : 0 < ε₀ := Real.sqrt_pos.mpr (by positivity)
  have hsq : ((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ) ≤ 1 / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hb_pos (by norm_num)]; linarith
  have hle_sqrt2 : ε₀ ≤ 1 / Real.sqrt 2 :=
    (Real.sqrt_le_sqrt hsq).trans_eq (by rw [Real.sqrt_div (by norm_num), Real.sqrt_one])
  have hlt1 : ε₀ < 1 := hle_sqrt2.trans_lt <| by
    rw [div_lt_one (Real.sqrt_pos.mpr (by norm_num))]
    exact Real.sqrt_one ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact ⟨hb_pos, hε0_pos, hle_sqrt2, hlt1, Real.sq_sqrt (by positivity)⟩

private lemma lam_lt_min_half_zeta_one {μ : Measure ℝ} {ζ S ε_eff C : ℝ}
    (hμ : IsFiniteMgfDist μ ζ S) (hε_lt : ε_eff < 1) (hC1 : 1 < C) :
    lambdaParam ε_eff C S < min (ζ / 2) 1 := by
  have hζ0 : 0 < ζ := hμ.1.2.1
  have hS1 : 1 ≤ S := (le_max_left 1 (1 / ζ)).trans hμ.2.1
  have hS_inv : 1 / ζ ≤ S := (le_max_right 1 (1 / ζ)).trans hμ.2.1
  have hS0 : 0 < S := zero_lt_one.trans_le hS1
  have h1S : 1 / S ≤ ζ := (div_le_iff₀ hS0).mpr (by rwa [div_le_iff₀ hζ0, mul_comm] at hS_inv)
  have hlam_le : lambdaParam ε_eff C S ≤ 1 / (4 * S) := by
    rw [lambdaParam_apply, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h1 : 1 / (4 * S) ≤ ζ / 4 := by
    rw [show 1 / (4 * S) = (1 / S) / 4 by ring]
    exact div_le_div_of_nonneg_right h1S (by norm_num)
  have h2 : 1 / (4 * S) ≤ 1 / 4 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  exact lt_min (by linarith) (by linarith)

private lemma integrable_lambdaPotential_batchSortedLoad {n b : ℕ} (hn : 0 < n)
    {μ : Measure ℝ} {ζ S lam z : ℝ} (hμ : IsFiniteMgfDist μ ζ S)
    {policy : ℕ → AllocTraj → Fin n → ℝ} (hpol : IsAdaptiveBatchPolicy b policy)
    (hlam0 : 0 < lam) (hlam_lt : lam < min (ζ / 2) 1) (k : ℕ) :
    Integrable (fun ω ↦ lambdaPotential lam z (batchSortedLoad hn b policy k ω))
      (allocMeasure μ) := by
  have hInt := (integrable_gammaPotential_batchSortedLoad_of_isFiniteMgfDist hn hμ hpol hlam0
    hlam_lt k).const_mul (Real.exp (-(lam * z)))
  refine hInt.mono' (((measurable_lambdaPotential lam z).comp
    ((measurable_batchSortedLoad hn b hpol.1 k).mono (allocFiltration.le _)
      le_rfl)).aestronglyMeasurable) (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (lambdaPotential_nonneg _ _ _)]
  exact (lambdaPotential_le_exp_mul_phiPotential lam z _).trans
    (mul_le_mul_of_nonneg_left (phiPotential_le_gammaPotential lam _) (Real.exp_nonneg _))

private lemma lambdaParam_bounds {μ : Measure ℝ} {ζ S ε₀ rε rC : ℝ}
    (hμ : IsFiniteMgfDist μ ζ S) (hε0_pos : 0 < ε₀) (hε0_lt1 : ε₀ < 1)
    (hrε0 : 0 < rε) (hrε_le_rC : rε ≤ rC) (hrC1 : rC ≤ 1) :
    let ε_eff : ℝ := rε * ε₀
    let C : ℝ := 1 + rC * ε₀
    let lam : ℝ := lambdaParam ε_eff C S
    0 < ε_eff ∧ ε_eff < 1 ∧ 1 < C ∧ C ≤ 2 ∧ 0 < lam ∧ lam < min (ζ / 2) 1 := by
  intro ε_eff C lam
  have hS0 : 0 < S := zero_lt_one.trans_le ((le_max_left 1 (1 / ζ)).trans hμ.2.1)
  have hrε1 : rε ≤ 1 := hrε_le_rC.trans hrC1
  have hrC0 : 0 < rC := hrε0.trans_le hrε_le_rC
  have hε_eff_pos : 0 < ε_eff := mul_pos hrε0 hε0_pos
  have hε_eff_lt1 : ε_eff < 1 := (mul_le_of_le_one_left hε0_pos.le hrε1).trans_lt hε0_lt1
  have hC1 : 1 < C := by dsimp only [C]; nlinarith
  have hC_le2 : C ≤ 2 := by dsimp only [C]; nlinarith
  have hlam0 : 0 < lam := div_pos hε_eff_pos (by positivity)
  have hlam_lt : lam < min (ζ / 2) 1 := lam_lt_min_half_zeta_one hμ hε_eff_lt1 hC1
  exact ⟨hε_eff_pos, hε_eff_lt1, hC1, hC_le2, hlam0, hlam_lt⟩

private lemma batchMeasure_integral_lambdaPotential_le {n b : ℕ} (hn : 2 ≤ n)
    (hb : 2 * (n : ℝ) * Real.log (n : ℝ) ≤ (b : ℝ)) {μ : Measure ℝ} {ζ S rε rC z : ℝ}
    (hμ : IsFiniteMgfDist μ ζ S) (hrε0 : 0 < rε) (hrε_le_rC : rε ≤ rC) (hrC1 : rC ≤ 1)
    {y p : Fin n → ℝ} (hp : IsProbVec p)
    (hC3 : SatisfiesC3 p (1 + rC * Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ))))
    (hp_top : ∀ i : Fin n, z ≤ y i →
      p i ≤ (1 - rε * Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ))) / (n : ℝ)) :
    let ε₀ : ℝ := Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ))
    let ε_eff : ℝ := rε * ε₀
    let C : ℝ := 1 + rC * ε₀
    let lam : ℝ := lambdaParam ε_eff C S
    (∫ w : Fin b → BatchStepSpace,
      lambdaPotential lam z (batchSortedUpdate y
        (fun l ↦ sampleBin (by omega) p (w l).1) (fun l ↦ (w l).2) b) ∂batchMeasure b μ) ≤
      lambdaPotential lam z y * Real.exp (-(lam * ε_eff / (2 * (n : ℝ))) * (b : ℝ)) +
        (n : ℝ) ^ 2 := by
  intro ε₀ ε_eff C lam
  have : IsProbabilityMeasure μ := hμ.1.1
  have hS1 : 1 ≤ S := (le_max_left 1 (1 / ζ)).trans hμ.2.1
  have hS0 : 0 < S := zero_lt_one.trans_le hS1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < n) : (1 : ℝ) < n)
  rcases eps0_bounds hn hb with ⟨hb_pos, hε0_pos, _, hε0_lt1, hε0_sq⟩
  rcases lambdaParam_bounds hμ hε0_pos hε0_lt1 hrε0 hrε_le_rC hrC1 with
    ⟨hε_eff_pos, hε_eff_lt1, hC1, _, hlam0, hlam_lt⟩
  have hlam_lt1 : lam < 1 := hlam_lt.trans_le (min_le_right _ _)
  have hC0 : 0 < C := zero_lt_one.trans hC1
  have h2CS_lam : 2 * C * S * lam = ε_eff / 2 := by
    dsimp only [lam]; rw [lambdaParam_apply]; field_simp [hC0.ne', hS0.ne']; ring
  simp_rw [lambdaPotential_batchSortedUpdate, lambdaPotential_eq_sum_lambdaBin]
  have hint_exp : ∀ i : Fin n, Integrable (fun w : Fin b → BatchStepSpace ↦
      Real.exp (lam * batchRawUpdate y (fun l ↦ sampleBin (by omega) p (w l).1)
        (fun l ↦ (w l).2) b i)) (batchMeasure b μ) := fun i ↦ by
    have h1n : (1 : ℝ) / (n : ℝ) ≤ 1 := by
      rw [div_le_one hn_pos]; exact_mod_cast (by omega : 1 ≤ n)
    have hpos := (hμ.2.2 lam ⟨hlam0, hlam_lt⟩ (1 - 1 / (n : ℝ))
      ⟨by linarith [h1n], by linarith [show (0 : ℝ) < 1 / (n : ℝ) by positivity]⟩).1
    have hneg := (hμ.2.2 lam ⟨hlam0, hlam_lt⟩ (-(1 / (n : ℝ)))
      ⟨by linarith [h1n], by linarith [show (0 : ℝ) < 1 / (n : ℝ) by positivity]⟩).1
    have hneg' : Integrable (fun w : ℝ ↦ Real.exp (-lam / (n : ℝ) * w)) μ := by
      simpa only [show ∀ w : ℝ, lam * -(1 / (n : ℝ)) * w = -lam / (n : ℝ) * w by
        intro w; ring] using hneg
    exact (integral_batch_exp_bin_update (by omega) y hp le_rfl lam i hpos hneg').1
  have hint_bin : ∀ i : Fin n, Integrable (fun w : Fin b → BatchStepSpace ↦
      lambdaBin lam z (batchRawUpdate y (fun l ↦ sampleBin (by omega) p (w l).1)
        (fun l ↦ (w l).2) b) i) (batchMeasure b μ) := fun i ↦ by
    refine ((hint_exp i).const_mul (Real.exp (-(lam * z)))).mono' ?_
      (Filter.Eventually.of_forall fun w ↦ ?_)
    · refine ((measurable_lambdaBin lam z i).comp
        (measurable_pi_iff.mpr fun j ↦ ?_)).aestronglyMeasurable
      rw [show (fun w : Fin b → BatchStepSpace ↦ batchRawUpdate y
          (fun l ↦ sampleBin (by omega) p (w l).1) (fun l ↦ (w l).2) b j) =
          fun w ↦ y j + ∑ l ∈ Finset.univ.filter (fun l : Fin b ↦ (l : ℕ) < b),
            ((if sampleBin (by omega) p (w l).1 = j then (w l).2 else 0) - (w l).2 / (n : ℝ)) from
            funext fun w ↦ batchRawUpdate_apply _ _ _ _ _]
      refine measurable_const.add (Finset.measurable_sum _ fun l _ ↦ ?_)
      have hpl : Measurable (fun w : Fin b → BatchStepSpace ↦ w l) := measurable_pi_apply l
      have hbin : Measurable (fun w : Fin b → BatchStepSpace ↦ sampleBin (by omega) p (w l).1) :=
        (measurable_sampleBin (by omega) p).comp (measurable_fst.comp hpl)
      have hw : Measurable (fun w : Fin b → BatchStepSpace ↦ (w l).2) := measurable_snd.comp hpl
      exact (Measurable.ite (hbin (measurableSet_singleton j)) hw measurable_const).sub
        (hw.div_const _)
    · rw [Real.norm_of_nonneg (lambdaBin_nonneg _ _ _ _)]
      exact (lambdaBin_le_exp_sub lam z _ i).trans_eq (by rw [← Real.exp_add]; congr 1; ring)
  rw [integral_finsetSum _ fun i _ ↦ hint_bin i]
  have hbin_le : ∀ i : Fin n,
      (∫ w : Fin b → BatchStepSpace, lambdaBin lam z (batchRawUpdate y
        (fun l ↦ sampleBin (by omega) p (w l).1) (fun l ↦ (w l).2) b) i ∂batchMeasure b μ) ≤
        lambdaBin lam z y i * Real.exp (-(lam * ε_eff / (2 * (n : ℝ))) * (b : ℝ)) + (n : ℝ) := by
    intro i
    have hstep0 :
        (∫ w : Fin b → BatchStepSpace, lambdaBin lam z (batchRawUpdate y
          (fun l ↦ sampleBin (by omega) p (w l).1) (fun l ↦ (w l).2) b) i ∂batchMeasure b μ) ≤
        Real.exp (lam * (y i - z)) *
          (1 + (p i - 1 / (n : ℝ)) * lam + (2 * C / (n : ℝ)) * S * lam ^ 2) ^ b := by
      have hmono := integral_mono (hint_bin i) ((hint_exp i).const_mul (Real.exp (-(lam * z))))
        fun w ↦ (lambdaBin_le_exp_sub lam z _ i).trans_eq (by rw [← Real.exp_add]; congr 1; ring)
      rw [integral_const_mul] at hmono
      have hphi := batchMeasure_exp_phiBin_le (b := b) (by omega) hμ hp hC3.satisfiesC2
        (r := b) le_rfl hlam0 hlam_lt y i
      exact (hmono.trans (mul_le_mul_of_nonneg_left hphi (Real.exp_nonneg _))).trans_eq <| by
        rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    have hbase_nn : 0 ≤ 1 + (p i - 1 / (n : ℝ)) * lam + (2 * C / (n : ℝ)) * S * lam ^ 2 := by
      have hp_nn : 0 ≤ p i := hp.nonneg i
      have h1 : 1 / (n : ℝ) * lam ≤ 1 := by
        have h1n : 1 / (n : ℝ) ≤ 1 :=
          div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ n)) hn_pos.le
        nlinarith
      have hquad : 0 ≤ (2 * C / (n : ℝ)) * S * lam ^ 2 := by positivity
      nlinarith
    by_cases hzi : z ≤ y i
    · have hpi : p i - 1 / (n : ℝ) ≤ -ε_eff / (n : ℝ) := by
        linarith [hp_top i hzi, show (1 - ε_eff) / (n : ℝ) - 1 / (n : ℝ) = -ε_eff / (n : ℝ) by ring]
      have hbase_le : 1 + (p i - 1 / (n : ℝ)) * lam + (2 * C / (n : ℝ)) * S * lam ^ 2 ≤
          Real.exp (-(lam * ε_eff / (2 * (n : ℝ)))) := by
        have h1 : (p i - 1 / (n : ℝ)) * lam ≤ (-ε_eff / (n : ℝ)) * lam :=
          mul_le_mul_of_nonneg_right hpi hlam0.le
        have h2 : (2 * C / (n : ℝ)) * S * lam ^ 2 = (ε_eff / (2 * (n : ℝ))) * lam := by
          calc (2 * C / (n : ℝ)) * S * lam ^ 2 = (2 * C * S * lam) * lam / (n : ℝ) := by ring
            _ = (ε_eff / 2) * lam / (n : ℝ) := by rw [h2CS_lam]
            _ = (ε_eff / (2 * (n : ℝ))) * lam := by ring
        have hsum_lam : (-ε_eff / (n : ℝ)) * lam + (ε_eff / (2 * (n : ℝ))) * lam =
            -(lam * ε_eff / (2 * (n : ℝ))) := by ring
        have h3 : 1 + (p i - 1 / (n : ℝ)) * lam + (2 * C / (n : ℝ)) * S * lam ^ 2 ≤
            1 - lam * ε_eff / (2 * (n : ℝ)) := by linarith
        exact h3.trans (by linarith [Real.add_one_le_exp (-(lam * ε_eff / (2 * (n : ℝ))))])
      have hpow : (1 + (p i - 1 / (n : ℝ)) * lam + (2 * C / (n : ℝ)) * S * lam ^ 2) ^ b ≤
          Real.exp (-(lam * ε_eff / (2 * (n : ℝ))) * (b : ℝ)) :=
        (pow_le_pow_left₀ hbase_nn hbase_le b).trans_eq <| by
          rw [← Real.exp_nat_mul]; congr 1; ring
      have hmain := hstep0.trans (mul_le_mul_of_nonneg_left hpow (Real.exp_nonneg _))
      rw [lambdaBin_apply]; simp only [hzi, ↓reduceIte]; linarith
    · have hexp_le1 : Real.exp (lam * (y i - z)) ≤ 1 :=
        Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonneg_of_nonpos hlam0.le (by linarith [not_le.mp hzi]))
      have hpi : p i - 1 / (n : ℝ) ≤ (C - 1) / (n : ℝ) := by
        linarith [hC3.satisfiesC2.2 i, show C / (n : ℝ) - 1 / (n : ℝ) = (C - 1) / (n : ℝ) by ring]
      have hε_le_C : ε_eff ≤ C - 1 := by dsimp only [ε_eff, C]; nlinarith
      have hbase_le : 1 + (p i - 1 / (n : ℝ)) * lam + (2 * C / (n : ℝ)) * S * lam ^ 2 ≤
          Real.exp (2 * ((C - 1) / (n : ℝ)) * lam) := by
        have h1 : (p i - 1 / (n : ℝ)) * lam ≤ ((C - 1) / (n : ℝ)) * lam :=
          mul_le_mul_of_nonneg_right hpi hlam0.le
        have h2 : (2 * C / (n : ℝ)) * S * lam ^ 2 ≤ ((C - 1) / (n : ℝ)) * lam := by
          calc (2 * C / (n : ℝ)) * S * lam ^ 2 = (2 * C * S * lam) * lam / (n : ℝ) := by ring
            _ = (ε_eff / 2) * lam / (n : ℝ) := by rw [h2CS_lam]
            _ ≤ (C - 1) * lam / (n : ℝ) := by
                have : ε_eff / 2 ≤ C - 1 := by linarith
                gcongr
            _ = ((C - 1) / (n : ℝ)) * lam := by ring
        exact (by linarith : _ ≤ 1 + 2 * ((C - 1) / (n : ℝ)) * lam).trans
          (by linarith [Real.add_one_le_exp (2 * ((C - 1) / (n : ℝ)) * lam)])
      have hexp_arg : (b : ℝ) * (2 * ((C - 1) / (n : ℝ)) * lam) ≤ Real.log (n : ℝ) := by
        have h_eq : (b : ℝ) * (2 * ((C - 1) / (n : ℝ)) * lam) =
            (rC * rε / (2 * C * S)) * Real.log (n : ℝ) := by
          dsimp only [lam, ε_eff, C]
          rw [lambdaParam_apply, show (1 + rC * ε₀ - 1) = rC * ε₀ by ring]
          have hmul : ε₀ * ε₀ = ((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ) := by
            rw [← sq, hε0_sq]
          have hCS_ne : 1 + rC * ε₀ ≠ 0 := (by positivity : 0 < 1 + rC * ε₀).ne'
          calc (b : ℝ) * (2 * (rC * ε₀ / (n : ℝ)) * (rε * ε₀ / (4 * (1 + rC * ε₀) * S)))
              = (rC * rε / (2 * (1 + rC * ε₀) * S)) * ((b : ℝ) / (n : ℝ) * (ε₀ * ε₀)) := by
                  field_simp [hCS_ne, hS0.ne', hn_pos.ne']; ring
            _ = (rC * rε / (2 * (1 + rC * ε₀) * S)) *
                  ((b : ℝ) / (n : ℝ) * (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ))) := by rw [hmul]
            _ = (rC * rε / (2 * (1 + rC * ε₀) * S)) * Real.log (n : ℝ) := by
                  field_simp [hb_pos.ne', hn_pos.ne']
        rw [h_eq]
        have hcoeff : rC * rε / (2 * C * S) ≤ 1 := by
          rw [div_le_one (by positivity)]
          have h1 : rC * rε ≤ 1 := by nlinarith
          have h2 : 1 ≤ C * S := by nlinarith
          linarith
        exact mul_le_of_le_one_left hlog_pos.le hcoeff
      have hpow : (1 + (p i - 1 / (n : ℝ)) * lam + (2 * C / (n : ℝ)) * S * lam ^ 2) ^ b ≤
          (n : ℝ) :=
        (pow_le_pow_left₀ hbase_nn hbase_le b).trans <| by
          rw [← Real.exp_nat_mul]
          exact (Real.exp_le_exp.mpr hexp_arg).trans_eq (Real.exp_log hn_pos)
      have hmain : (∫ w : Fin b → BatchStepSpace, lambdaBin lam z (batchRawUpdate y
          (fun l ↦ sampleBin (by omega) p (w l).1) (fun l ↦ (w l).2) b) i ∂batchMeasure b μ) ≤
          (n : ℝ) :=
        hstep0.trans <| (mul_le_mul hexp_le1 hpow (pow_nonneg hbase_nn b) zero_le_one).trans_eq
          (one_mul _)
      rw [lambdaBin_apply]
      simp only [hzi, ↓reduceIte, zero_mul, zero_add]
      exact hmain
  refine (sum_le_sum fun i _ ↦ hbin_le i).trans_eq ?_
  rw [sum_add_distrib, ← sum_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sq]

/-- **Lemma 4.9 (`\label{lem:lambda_drops}`, scaled/tie-breaking form, lines 1044–1084)**:
for all `n ≥ 2`, `2 * n * log n ≤ b`, `0 < δ < 1`, `0 < rε ≤ rC ≤ 1`, and any adaptive policy
satisfying `C₃(1 + rC * ε₀)` and the pointwise top-`δn` bound `p_i ≤ (1 - rε * ε₀) / n` on bins
with `y_i ≥ z` when `Γ₂ ≤ c̃ * n`, the conditional expectation of `Λ^{k+1}` on `{Γ₂^k ≤ c̃ * n}`
satisfies `E[1_A Λ^{k+1} | F^{k*b}] ≤ 1_A (Λ^k * exp (-(λ * ε_eff / (2n)) * b) + n^2)`. -/
theorem lem_lambda_drops_scaled {n b : ℕ} (hn : 2 ≤ n)
    (hb : 2 * (n : ℝ) * Real.log (n : ℝ) ≤ (b : ℝ)) {μ : Measure ℝ} {ζ S δ rε rC : ℝ}
    (hμ : IsFiniteMgfDist μ ζ S)
    (hrε0 : 0 < rε) (hrε_le_rC : rε ≤ rC) (hrC1 : rC ≤ 1)
    {policy : ℕ → AllocTraj → Fin n → ℝ} (hpol : IsAdaptiveBatchPolicy b policy)
    (hC3 : ∀ k ω, SatisfiesC3 (policy k ω)
      (1 + rC * Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ))))
    (hp_top : ∀ k ω i,
      gammaPotential (rε * gamma2Param δ S n b) (batchSortedLoad (by omega) b policy k ω) ≤
        strongGapDriftConst δ * (n : ℝ) →
      zThreshold (rε * gamma2Param δ S n b) δ ≤ batchSortedLoad (by omega) b policy k ω i →
      policy k ω i ≤ (1 - rε * Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ))) / (n : ℝ))
    (k : ℕ) :
    let ε₀ : ℝ := Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ))
    let ε_eff : ℝ := rε * ε₀
    let C : ℝ := 1 + rC * ε₀
    let lam : ℝ := lambdaParam ε_eff C S
    let γ₂ : ℝ := rε * gamma2Param δ S n b
    let z : ℝ := zThreshold γ₂ δ
    let A : Set AllocTraj := {ω | gammaPotential γ₂ (batchSortedLoad (by omega) b policy k ω) ≤
      strongGapDriftConst δ * (n : ℝ)}
    (allocMeasure μ)[A.indicator (fun ω ↦ lambdaPotential lam z
        (batchSortedLoad (by omega) b policy (k + 1) ω)) | allocFiltration (k * b)]
      ≤ᵐ[allocMeasure μ]
      A.indicator (fun ω ↦ lambdaPotential lam z (batchSortedLoad (by omega) b policy k ω) *
        Real.exp (-(lam * ε_eff / (2 * (n : ℝ))) * (b : ℝ)) + (n : ℝ) ^ 2) := by
  intro ε₀ ε_eff C lam γ₂ z A
  have : IsProbabilityMeasure μ := hμ.1.1
  have hS0 : 0 < S := zero_lt_one.trans_le ((le_max_left 1 (1 / ζ)).trans hμ.2.1)
  rcases eps0_bounds hn hb with ⟨_, hε0_pos, _, hε0_lt1, _⟩
  rcases lambdaParam_bounds hμ hε0_pos hε0_lt1 hrε0 hrε_le_rC hrC1 with
    ⟨hε_eff_pos, _, hC1, _, hlam0, hlam_lt⟩
  have hInt : Integrable (fun ω ↦ lambdaPotential lam z
      (batchSortedLoad (by omega) b policy (k + 1) ω)) (allocMeasure μ) :=
    integrable_lambdaPotential_batchSortedLoad (by omega) hμ hpol hlam0 hlam_lt (k + 1)
  have hA : MeasurableSet[allocFiltration (k * b)] A :=
    ((measurable_gammaPotential γ₂).comp (measurable_batchSortedLoad (by omega) b hpol.1 k))
      measurableSet_Iic
  let F : AllocTraj → (Fin b → BatchStepSpace) → ℝ := fun ω w ↦
    lambdaPotential lam z (batchSortedUpdate (batchSortedLoad (by omega) b policy k ω)
      (fun l ↦ sampleBin (by omega) (policy k ω) (w l).1) (fun l ↦ (w l).2) b)
  have hF_eq : (fun ω ↦ lambdaPotential lam z
      (batchSortedLoad (by omega) b policy (k + 1) ω)) = fun ω ↦ F ω (batchDraw b k ω) :=
    funext fun ω ↦ by rw [batchSortedLoad_succ]
  have hF_meas : Measurable[(allocFiltration (k * b)).prod inferInstance] (Function.uncurry F) :=
    measurable_batchSortedUpdate_prod' (by omega) hpol.1 k b (measurable_lambdaPotential lam z)
  have hce_ind := condExp_indicator hInt hA
  have hce_int : (allocMeasure μ)[fun ω ↦ lambdaPotential lam z
      (batchSortedLoad (by omega) b policy (k + 1) ω) | allocFiltration (k * b)] =ᵐ[allocMeasure μ]
      fun ω ↦ ∫ w, F ω w ∂batchMeasure b μ := by
    rw [hF_eq]; exact condExp_batch_eq_integral hF_meas (hF_eq ▸ hInt)
  filter_upwards [hce_ind, hce_int] with ω h1 h2
  rw [h1]
  by_cases hmem : ω ∈ A
  · simp only [Set.indicator_of_mem hmem, h2]
    exact batchMeasure_integral_lambdaPotential_le hn hb hμ hrε0 hrε_le_rC hrC1 (hpol.2 k ω)
      (hC3 k ω) (fun i hi ↦ hp_top k ω i hmem hi)
  · simp only [Set.indicator_of_notMem hmem, le_rfl]

/-- **Lemma 4.9 (`\label{lem:lambda_drops}`, exact paper statement, lines 1044–1084)**:
under `SatisfiesC1 (policy k ω) δ ε` and `SatisfiesC3 (policy k ω) (1 + ε)` with
`ε = √((n / b) * log n)`, for all `n ≥ 2` and `2 * n * log n ≤ b`, the conditional expectation of
`Λ^{k+1}` on `A = {Γ₂^k ≤ c̃ * n}` satisfies
`E[1_A Λ^{k+1} | F^{k*b}] ≤ 1_A (Λ^k * exp (-(λ * ε / (2n)) * b) + n^2)`. -/
theorem lem_lambda_drops {n b : ℕ} (hn : 2 ≤ n)
    (hb : 2 * (n : ℝ) * Real.log (n : ℝ) ≤ (b : ℝ)) {μ : Measure ℝ} {ζ S δ : ℝ}
    (hμ : IsFiniteMgfDist μ ζ S) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {policy : ℕ → AllocTraj → Fin n → ℝ} (hpol : IsAdaptiveBatchPolicy b policy)
    (hC1 : ∀ k ω, SatisfiesC1 (policy k ω) δ
      (Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ))))
    (hC3 : ∀ k ω, SatisfiesC3 (policy k ω)
      (1 + Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ))))
    (k : ℕ) :
    let ε : ℝ := Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ))
    let lam : ℝ := lambdaParam ε (1 + ε) S
    let γ₂ : ℝ := gamma2Param δ S n b
    let z : ℝ := zThreshold γ₂ δ
    let A : Set AllocTraj := {ω | gammaPotential γ₂ (batchSortedLoad (by omega) b policy k ω) ≤
      strongGapDriftConst δ * (n : ℝ)}
    (allocMeasure μ)[A.indicator (fun ω ↦ lambdaPotential lam z
        (batchSortedLoad (by omega) b policy (k + 1) ω)) | allocFiltration (k * b)]
      ≤ᵐ[allocMeasure μ]
      A.indicator (fun ω ↦ lambdaPotential lam z (batchSortedLoad (by omega) b policy k ω) *
        Real.exp (-(lam * ε / (2 * (n : ℝ))) * (b : ℝ)) + (n : ℝ) ^ 2) := by
  have hS0 : 0 < S := zero_lt_one.trans_le ((le_max_left 1 (1 / ζ)).trans hμ.2.1)
  have hb_pos : 0 < b := Nat.cast_pos.mp (eps0_bounds hn hb).1
  have hγ₂_pos : 0 < gamma2Param δ S n b := gamma2Param_pos hδ0 hS0 hn hb_pos
  have htop : ∀ k ω i,
      gammaPotential (1 * gamma2Param δ S n b) (batchSortedLoad (by omega) b policy k ω) ≤
        strongGapDriftConst δ * (n : ℝ) →
      zThreshold (1 * gamma2Param δ S n b) δ ≤ batchSortedLoad (by omega) b policy k ω i →
      policy k ω i ≤ (1 - 1 * Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ))) / (n : ℝ) := by
    intro k ω i hΓ hz
    simp only [one_mul] at hΓ hz ⊢
    have hcard := card_ge_zThreshold_le hγ₂_pos hδ0 hδ1 hΓ
    have hi := (add_one_le_card_filter_of_antitone
      (isSortedNormalized_batchSortedLoad (by omega) b policy k ω).1 hz).trans hcard
    exact le_one_sub_eps_div_of_satisfiesC1_satisfiesC3 (by omega) (hC1 k ω) (hC3 k ω) hi
  simpa only [one_mul] using lem_lambda_drops_scaled hn hb hμ zero_lt_one le_rfl le_rfl
    hpol (fun k ω ↦ by simpa only [one_mul] using hC3 k ω) htop k

/-! ### 4. Theorem 4.1 (`thm_batching_strong_gap_bound_scaled`, `thm_batching_strong_gap_bound`) -/

private lemma rpow_neg_nat {x : ℝ} (hx : 0 ≤ x) (y : ℝ) (k : ℕ)
    (hy : y = (k : ℝ) := by norm_num) : x ^ (-y) = (x ^ k)⁻¹ := by
  rw [hy, Real.rpow_neg hx, Real.rpow_natCast]

private lemma inv_gamma1Param_eq (δ S : ℝ) (n b : ℕ) :
    (gamma1Param δ S n b)⁻¹ =
      (40 * S / δ) * Real.sqrt (((b : ℝ) / (n : ℝ)) * Real.log (n : ℝ)) := by
  rw [gamma1Param_apply, mul_inv, inv_div, ← Real.sqrt_inv, inv_div,
    show (b : ℝ) * Real.log (n : ℝ) / (n : ℝ) = ((b : ℝ) / (n : ℝ)) * Real.log (n : ℝ) by ring]

private lemma inv_gamma2Param_eq (δ S : ℝ) (n b : ℕ) :
    (gamma2Param δ S n b)⁻¹ =
      (9600 * S / δ) * Real.sqrt (((b : ℝ) / (n : ℝ)) * Real.log (n : ℝ)) := by
  rw [gamma2Param_apply, inv_div, div_eq_mul_inv, inv_gamma1Param_eq δ S n b]; ring

private lemma log_div_eps0_eq {n b : ℕ} (hn : 2 ≤ n) (hb : 0 < (b : ℝ)) :
    Real.log (n : ℝ) / Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ)) =
      Real.sqrt (((b : ℝ) / (n : ℝ)) * Real.log (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < n) : (1 : ℝ) < n)
  refine (pow_left_inj₀ (by positivity) (by positivity) (by norm_num : 2 ≠ 0)).mp ?_
  rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  field_simp [hb.ne', hn_pos.ne', hlog_pos.ne']

private lemma strongGap2_threshold {δ S rε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hS : 1 ≤ S) (hrε0 : 0 < rε) :
    let cT := strongGapDriftConst δ
    let c_dec := rε ^ 2 / (16 * S)
    ∃ N₂ : ℕ, 3 ≤ N₂ ∧ ∀ n : ℕ, N₂ + 1 ≤ n →
      cT ≤ (n : ℝ) ∧
      2 ≤ Real.log (n : ℝ) ∧
      Real.log 3 ≤ c_dec * Real.log (n : ℝ) ∧
      Real.log (n : ℝ) + (4800 / δ) * (Real.log (n : ℝ)) ^ 2 ≤
        c_dec * (⌊(Real.log (n : ℝ)) ^ 3⌋₊ : ℝ) * Real.log (n : ℝ) := by
  intro cT c_dec
  have hS0 : 0 < S := zero_lt_one.trans_le hS
  have hcT : 0 < cT := strongGapDriftConst_pos hδ0 hδ1
  have hc_dec : 0 < c_dec := by positivity
  let M : ℝ := max 2 (max (Real.log 3 / c_dec) (2 * (1 + 4800 / δ) / c_dec))
  let N₂ : ℕ := max 3 (max ⌈cT⌉₊ ⌈Real.exp M⌉₊)
  refine ⟨N₂, le_max_left _ _, fun n hn ↦ ?_⟩
  have hN : N₂ ≤ n := by omega
  simp only [N₂, max_le_iff] at hN
  rcases hN with ⟨_, hNcT, hNM⟩
  have hlog_ge_M : M ≤ Real.log (n : ℝ) := Real.log_exp M ▸
    Real.log_le_log (Real.exp_pos M) ((Nat.le_ceil _).trans (by exact_mod_cast hNM))
  have h2_le : 2 ≤ Real.log (n : ℝ) := (le_max_left _ _).trans hlog_ge_M
  have hlog3 : Real.log 3 ≤ c_dec * Real.log (n : ℝ) :=
    (div_le_iff₀' hc_dec).mp (((le_max_left _ _).trans (le_max_right _ _)).trans hlog_ge_M)
  have hdec_ge : 2 * (1 + 4800 / δ) / c_dec ≤ Real.log (n : ℝ) :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hlog_ge_M
  set lg : ℝ := Real.log (n : ℝ)
  have hL_ge : (1 / 2 : ℝ) * lg ^ 3 ≤ (⌊lg ^ 3⌋₊ : ℝ) := by
    have hfl : lg ^ 3 - 1 ≤ (⌊lg ^ 3⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (lg ^ 3)]
    have h8 : 8 ≤ lg ^ 3 := by
      have hpow : (2 : ℝ) ^ 3 ≤ lg ^ 3 := pow_le_pow_left₀ (by norm_num) h2_le 3
      linarith
    linarith
  have hlg_le_sq : lg ≤ lg ^ 2 := by nlinarith
  have h1 : lg + (4800 / δ) * lg ^ 2 ≤ (1 + 4800 / δ) * lg ^ 2 := by nlinarith
  have h2 : (1 + 4800 / δ) ≤ (c_dec / 2) * lg ^ 2 := by
    have hmul : 2 * (1 + 4800 / δ) ≤ c_dec * lg := (div_le_iff₀' hc_dec).mp hdec_ge
    nlinarith
  have h3 : (1 + 4800 / δ) * lg ^ 2 ≤ (c_dec / 2) * lg ^ 4 := by nlinarith
  have h4 : (c_dec / 2) * lg ^ 4 ≤ c_dec * (⌊lg ^ 3⌋₊ : ℝ) * lg := by
    have : 0 ≤ c_dec * lg := by positivity
    nlinarith
  exact ⟨(Nat.le_ceil cT).trans (by exact_mod_cast hNcT), h2_le, hlog3, by linarith⟩

private lemma step2_small_n_bound {n b m N₀ : ℕ} (hn2 : 2 ≤ n) (hn_le : n ≤ N₀)
    (hb : 2 * (n : ℝ) * Real.log (n : ℝ) ≤ (b : ℝ)) (hm : b ∣ m)
    {μ : Measure ℝ} {ζ S δ rε rC : ℝ} (hμ : IsFiniteMgfDist μ ζ S)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hrε0 : 0 < rε) (hrε_le_rC : rε ≤ rC) (hrC1 : rC ≤ 1)
    {policy p_base : ℕ → AllocTraj → Fin n → ℝ} (hpol : IsAdaptiveBatchPolicy b policy)
    (hp_base : ∀ k ω, IsProbVec (p_base k ω))
    (hC1 : ∀ k ω, SatisfiesC1 (p_base k ω) δ
      (rε * Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ))))
    (hC3 : ∀ k ω, SatisfiesC3 (policy k ω)
      (1 + rC * Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ))))
    (hlin : ∀ (k : ℕ) (ω : AllocTraj) (f : Fin n → ℝ),
      (∀ i j : Fin n, batchSortedLoad (by omega) b policy k ω i =
        batchSortedLoad (by omega) b policy k ω j → f i = f j) →
      (∑ i : Fin n, f i * policy k ω i) = ∑ i : Fin n, f i * p_base k ω i) :
    let κ_small : ℝ := (40 * S * Real.log ((strongGapDriftConst δ / 2) *
      ((max 2 N₀ : ℕ) : ℝ) ^ 3)) / (rε * δ)
    1 - (n : ℝ) ^ (-2 : ℝ) ≤
      (allocMeasure μ).real {ω : AllocTraj |
        stepGap (by omega) b policy m ω ≤
          κ_small * Real.sqrt (((b : ℝ) / (n : ℝ)) * Real.log (n : ℝ))} := by
  intro κ_small
  have : IsProbabilityMeasure μ := hμ.1.1
  have hS1 : 1 ≤ S := (le_max_left 1 (1 / ζ)).trans hμ.2.1
  have hS0 : 0 < S := zero_lt_one.trans_le hS1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hb_pos_r : (0 : ℝ) < b := (eps0_bounds hn2 hb).1
  have hb_pos : 0 < b := Nat.cast_pos.mp hb_pos_r
  have hrε1 : rε ≤ 1 := hrε_le_rC.trans hrC1
  have hrC0 : 0 < rC := hrε0.trans_le hrε_le_rC
  set cT : ℝ := strongGapDriftConst δ
  have hcT_pos : 0 < cT := strongGapDriftConst_pos hδ0 hδ1
  set γ₁ : ℝ := rε * gamma1Param δ S n b
  have hγ₁_pos : 0 < γ₁ := mul_pos hrε0 (gamma1Param_pos hδ0 hS0 hn2 hb_pos)
  have hγ₁_lt : γ₁ < min (ζ / 2) 1 :=
    (mul_le_of_le_one_left (gamma1Param_pos hδ0 hS0 hn2 hb_pos).le hrε1).trans_lt
      (gamma1Param_lt_min_half_zeta_one hμ hδ0 hδ1 hn2 hb)
  have hInt := integrable_gammaPotential_batchSortedLoad_of_isFiniteMgfDist (by omega) hμ hpol
    hγ₁_pos hγ₁_lt (m / b)
  have hexp := gamma1_expectation_le_scaled hn2 hb hμ hδ0 hδ1 hrε0 hrε1 hrC0 hrC1 hpol hp_base
    hC1 hC3 hlin (m / b)
  let B : ℝ := (cT / 2) * (n : ℝ) ^ 3
  have hB_pos : 0 < B := by positivity
  let good : Set AllocTraj := {ω | gammaPotential γ₁ (batchSortedLoad (by omega) b policy (m / b) ω)
    ≤ B}
  have hgood_m : MeasurableSet good :=
    ((measurable_gammaPotential γ₁).comp ((measurable_batchSortedLoad (by omega) b hpol.1
      (m / b)).mono (allocFiltration.le _) le_rfl)) measurableSet_Iic
  have hbad_le : (allocMeasure μ).real goodᶜ ≤ (n : ℝ) ^ (-2 : ℝ) := by
    have hcompl : goodᶜ = {ω | B < gammaPotential γ₁
        (batchSortedLoad (by omega) b policy (m / b) ω)} := by
      ext ω; simp [good, not_le]
    rw [hcompl]
    have hmk := mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall fun _ ↦ gammaPotential_nonneg _ _) hInt B
    have h1 : B * (allocMeasure μ).real {ω | B < gammaPotential γ₁
        (batchSortedLoad (by omega) b policy (m / b) ω)} ≤ (cT / 2) * (n : ℝ) :=
      (mul_le_mul_of_nonneg_left (measureReal_mono (Set.ofPred_subset_ofPred.mpr fun _ h ↦ h.le)
        (measure_ne_top _ _)) hB_pos.le).trans (hmk.trans hexp)
    have hid : B * (n : ℝ) ^ (-2 : ℝ) = (cT / 2) * (n : ℝ) := by
      dsimp only [B]; rw [rpow_neg_nat hn_pos.le 2 2]; field_simp [hn_pos.ne']
    exact le_of_mul_le_mul_left (h1.trans_eq hid.symm) hB_pos
  have hgood_ge : 1 - (n : ℝ) ^ (-2 : ℝ) ≤ (allocMeasure μ).real good := by
    linarith [probReal_compl_eq_one_sub (μ := allocMeasure μ) hgood_m]
  refine hgood_ge.trans (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _))
  rw [Set.mem_ofPred_eq]
  have hm_eq : m = (m / b) * b := (Nat.div_mul_cancel hm).symm
  rw [hm_eq, stepGap_mul_right (by omega) hb_pos]
  set y := batchSortedLoad (by omega) b policy (m / b) ω
  have hexp_y : Real.exp (γ₁ * y ⟨0, by omega⟩) ≤ B :=
    ((phiBin_le_phiPotential γ₁ y ⟨0, by omega⟩).trans (phiPotential_le_gammaPotential γ₁ y)).trans
      hω
  have hy_le : y ⟨0, by omega⟩ ≤ Real.log B / γ₁ :=
    (le_div_iff₀' hγ₁_pos).mpr ((Real.le_log_iff_exp_le hB_pos).mpr hexp_y)
  have hlogB_le : Real.log B ≤ Real.log ((cT / 2) * ((max 2 N₀ : ℕ) : ℝ) ^ 3) := by
    refine Real.log_le_log hB_pos ?_
    have hnN : (n : ℝ) ≤ ((max 2 N₀ : ℕ) : ℝ) := by exact_mod_cast hn_le.trans (le_max_right 2 N₀)
    dsimp only [B]
    gcongr
  have hinv_γ₁ : γ₁⁻¹ = (40 * S / (rε * δ)) *
      Real.sqrt (((b : ℝ) / (n : ℝ)) * Real.log (n : ℝ)) := by
    dsimp only [γ₁]; rw [mul_inv, inv_gamma1Param_eq δ S n b]; ring
  calc y ⟨0, by omega⟩ ≤ Real.log B * γ₁⁻¹ := by rwa [div_eq_mul_inv] at hy_le
    _ ≤ Real.log ((cT / 2) * ((max 2 N₀ : ℕ) : ℝ) ^ 3) * γ₁⁻¹ :=
        mul_le_mul_of_nonneg_right hlogB_le (inv_nonneg.mpr hγ₁_pos.le)
    _ = κ_small * Real.sqrt (((b : ℝ) / (n : ℝ)) * Real.log (n : ℝ)) := by
        rw [hinv_γ₁]; dsimp only [κ_small, cT]; ring

private lemma step2_large_n_killed_exp_le {n b : ℕ} (hn2 : 2 ≤ n)
    (hb : 2 * (n : ℝ) * Real.log (n : ℝ) ≤ (b : ℝ))
    {μ : Measure ℝ} {ζ S δ rε rC : ℝ} (hμ : IsFiniteMgfDist μ ζ S)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hrε0 : 0 < rε) (hrε_le_rC : rε ≤ rC) (hrC1 : rC ≤ 1)
    {policy : ℕ → AllocTraj → Fin n → ℝ} (hpol : IsAdaptiveBatchPolicy b policy)
    (hC3 : ∀ k ω, SatisfiesC3 (policy k ω)
      (1 + rC * Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ))))
    (hp_top : ∀ k ω i,
      gammaPotential (rε * gamma2Param δ S n b) (batchSortedLoad (by omega) b policy k ω) ≤
        strongGapDriftConst δ * (n : ℝ) →
      zThreshold (rε * gamma2Param δ S n b) δ ≤ batchSortedLoad (by omega) b policy k ω i →
      policy k ω i ≤ (1 - rε * Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ))) / (n : ℝ))
    (hcT_le : strongGapDriftConst δ ≤ (n : ℝ))
    (hlog3 : Real.log 3 ≤ (rε ^ 2 / (16 * S)) * Real.log (n : ℝ))
    (hdecay : Real.log (n : ℝ) + (4800 / δ) * (Real.log (n : ℝ)) ^ 2 ≤
      (rε ^ 2 / (16 * S)) * (⌊(Real.log (n : ℝ)) ^ 3⌋₊ : ℝ) * Real.log (n : ℝ)) (q : ℕ) :
    let ε₀ : ℝ := Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ))
    let ε_eff : ℝ := rε * ε₀
    let C : ℝ := 1 + rC * ε₀
    let lam : ℝ := lambdaParam ε_eff C S
    let γ₂ : ℝ := rε * gamma2Param δ S n b
    let z : ℝ := zThreshold γ₂ δ
    let L : ℕ := ⌊(Real.log (n : ℝ)) ^ 3⌋₊
    let k₀ : ℕ := q - L
    let K : ℕ := q - k₀
    let G : Set AllocTraj := ⋂ s ∈ Finset.Icc 0 K,
      {ω | gammaPotential γ₂ (batchSortedLoad (by omega) b policy (k₀ + s) ω) ≤
        strongGapDriftConst δ * (n : ℝ)}
    Integrable (G.indicator (fun ω ↦ lambdaPotential lam z
        (batchSortedLoad (by omega) b policy (k₀ + K) ω))) (allocMeasure μ) ∧
      (∫ ω, G.indicator (fun ω ↦ lambdaPotential lam z
        (batchSortedLoad (by omega) b policy (k₀ + K) ω)) ω ∂allocMeasure μ) ≤
        2 * (n : ℝ) ^ 2 := by
  intro ε₀ ε_eff C lam γ₂ z L k₀ K G
  have : IsProbabilityMeasure μ := hμ.1.1
  have hS1 : 1 ≤ S := (le_max_left 1 (1 / ζ)).trans hμ.2.1
  have hS0 : 0 < S := zero_lt_one.trans_le hS1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < n) : (1 : ℝ) < n)
  rcases eps0_bounds hn2 hb with ⟨hb_pos_r, hε0_pos, _, hε0_lt1, hε0_sq⟩
  have hb_pos : 0 < b := Nat.cast_pos.mp hb_pos_r
  rcases lambdaParam_bounds hμ hε0_pos hε0_lt1 hrε0 hrε_le_rC hrC1 with
    ⟨hε_eff_pos, _, hC1, hC_le2, hlam0, hlam_lt⟩
  have hγ₂_pos : 0 < γ₂ := mul_pos hrε0 (gamma2Param_pos hδ0 hS0 hn2 hb_pos)
  have hz_pos : 0 < z := zThreshold_pos hγ₂_pos hδ0 hδ1
  set cT : ℝ := strongGapDriftConst δ
  have hcT_pos : 0 < cT := strongGapDriftConst_pos hδ0 hδ1
  let E : ℕ → Set AllocTraj := fun s ↦
    {ω | gammaPotential γ₂ (batchSortedLoad (by omega) b policy (k₀ + s) ω) ≤ cT * (n : ℝ)}
  let Gseq : ℕ → Set AllocTraj := fun j ↦ ⋂ s ∈ Finset.Icc 0 j, E s
  let Lkill : ℕ → AllocTraj → ℝ := fun j ↦
    (Gseq j).indicator (fun ω ↦ lambdaPotential lam z
      (batchSortedLoad (by omega) b policy (k₀ + j) ω))
  have hE_m : ∀ s : ℕ, MeasurableSet[allocFiltration ((k₀ + s) * b)] (E s) := fun s ↦
    ((measurable_gammaPotential γ₂).comp (measurable_batchSortedLoad (by omega) b hpol.1
      (k₀ + s))) measurableSet_Iic
  have hG_m : ∀ j : ℕ, MeasurableSet[allocFiltration ((k₀ + j) * b)] (Gseq j) := fun j ↦
    Finset.measurableSet_biInter _ fun s hs ↦
      allocFiltration.mono (Nat.mul_le_mul_right b (Nat.add_le_add_left (mem_Icc.mp hs).2 k₀))
        _ (hE_m s)
  have hInt_lam : ∀ j : ℕ, Integrable (fun ω ↦ lambdaPotential lam z
      (batchSortedLoad (by omega) b policy (k₀ + j) ω)) (allocMeasure μ) := fun j ↦
    integrable_lambdaPotential_batchSortedLoad (by omega) hμ hpol hlam0 hlam_lt (k₀ + j)
  have hInt_Lkill : ∀ j : ℕ, Integrable (Lkill j) (allocMeasure μ) := fun j ↦
    (hInt_lam j).indicator (allocFiltration.le _ _ (hG_m j))
  set a : ℝ := Real.exp (-(lam * ε_eff / (2 * (n : ℝ))) * (b : ℝ))
  have ha0 : 0 ≤ a := Real.exp_nonneg _
  have hstep_exp : ∀ j : ℕ, (∫ ω, Lkill (j + 1) ω ∂allocMeasure μ) ≤
      (∫ ω, Lkill j ω ∂allocMeasure μ) * a + (n : ℝ) ^ 2 := by
    intro j
    have hGj_sub_Ej : Gseq j ⊆ E j := fun ω hω ↦
      Set.mem_iInter₂.mp hω j (mem_Icc.mpr ⟨Nat.zero_le j, le_rfl⟩)
    have hGsucc_sub : Gseq (j + 1) ⊆ Gseq j := fun ω hω ↦ Set.mem_iInter₂.mpr fun s hs ↦
      Set.mem_iInter₂.mp hω s
        (mem_Icc.mpr ⟨(mem_Icc.mp hs).1, (mem_Icc.mp hs).2.trans (Nat.le_succ j)⟩)
    have hG_meas : MeasurableSet (Gseq j) := allocFiltration.le _ _ (hG_m j)
    have hE_meas : MeasurableSet (E j) := allocFiltration.le _ _ (hE_m j)
    have h1 : (∫ ω, Lkill (j + 1) ω ∂allocMeasure μ) ≤
        ∫ ω in Gseq j, (E j).indicator (fun ω ↦ lambdaPotential lam z
          (batchSortedLoad (by omega) b policy (k₀ + j + 1) ω)) ω ∂allocMeasure μ := by
      rw [← integral_indicator hG_meas]
      refine integral_mono (hInt_Lkill (j + 1))
        (((hInt_lam (j + 1)).indicator hE_meas).indicator hG_meas) fun ω ↦ ?_
      dsimp only [Lkill]
      by_cases h1m : ω ∈ Gseq (j + 1)
      · have h2m : ω ∈ Gseq j := hGsucc_sub h1m
        rw [Set.indicator_of_mem h1m, Set.indicator_of_mem h2m,
          Set.indicator_of_mem (hGj_sub_Ej h2m)]
        exact le_rfl
      · rw [Set.indicator_of_notMem h1m]
        by_cases h2m : ω ∈ Gseq j
        · rw [Set.indicator_of_mem h2m, Set.indicator_of_mem (hGj_sub_Ej h2m)]
          exact lambdaPotential_nonneg _ _ _
        · rw [Set.indicator_of_notMem h2m]
    have h2 : (∫ ω in Gseq j, (E j).indicator (fun ω ↦ lambdaPotential lam z
          (batchSortedLoad (by omega) b policy (k₀ + j + 1) ω)) ω ∂allocMeasure μ) =
        ∫ ω in Gseq j, (allocMeasure μ)[(E j).indicator (fun ω ↦ lambdaPotential lam z
          (batchSortedLoad (by omega) b policy (k₀ + j + 1) ω)) |
            allocFiltration ((k₀ + j) * b)] ω ∂allocMeasure μ :=
      (setIntegral_condExp (allocFiltration.le _) ((hInt_lam (j + 1)).indicator hE_meas)
        (hG_m j)).symm
    have hdrop := lem_lambda_drops_scaled hn2 hb hμ hrε0 hrε_le_rC hrC1 hpol hC3 hp_top (k₀ + j)
    have hInt_rhs : Integrable (fun ω ↦ (E j).indicator (fun ω ↦ lambdaPotential lam z
        (batchSortedLoad (by omega) b policy (k₀ + j) ω) * a + (n : ℝ) ^ 2) ω)
        (allocMeasure μ) :=
      (((hInt_lam j).mul_const a).add (integrable_const _)).indicator hE_meas
    have h3 : (∫ ω in Gseq j, (allocMeasure μ)[(E j).indicator (fun ω ↦ lambdaPotential lam z
          (batchSortedLoad (by omega) b policy (k₀ + j + 1) ω)) |
            allocFiltration ((k₀ + j) * b)] ω ∂allocMeasure μ) ≤
        ∫ ω in Gseq j, (E j).indicator (fun ω ↦ lambdaPotential lam z
          (batchSortedLoad (by omega) b policy (k₀ + j) ω) * a + (n : ℝ) ^ 2) ω
          ∂allocMeasure μ :=
      setIntegral_mono_ae_restrict integrable_condExp.integrableOn hInt_rhs.integrableOn
        (ae_restrict_of_ae hdrop)
    have h4 : (∫ ω in Gseq j, (E j).indicator (fun ω ↦ lambdaPotential lam z
          (batchSortedLoad (by omega) b policy (k₀ + j) ω) * a + (n : ℝ) ^ 2) ω
          ∂allocMeasure μ) =
        (∫ ω, Lkill j ω ∂allocMeasure μ) * a + (allocMeasure μ).real (Gseq j) * (n : ℝ) ^ 2 := by
      rw [setIntegral_congr_fun hG_meas (fun ω hω ↦ Set.indicator_of_mem (hGj_sub_Ej hω) _),
        integral_add ((hInt_lam j).mul_const a).integrableOn (integrable_const _).integrableOn,
        integral_mul_const, setIntegral_const, smul_eq_mul, ← integral_indicator hG_meas]
    have h5 : (allocMeasure μ).real (Gseq j) * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 :=
      mul_le_of_le_one_left (sq_nonneg _) measureReal_le_one
    linarith only [h1, h2, h3, h4, h5]
  have hexp_decay : (rε ^ 2 / (16 * S)) * Real.log (n : ℝ) ≤
      (lam * ε_eff / (2 * (n : ℝ))) * (b : ℝ) := by
    have heq : (lam * ε_eff / (2 * (n : ℝ))) * (b : ℝ) =
        (rε ^ 2 / (8 * C * S)) * Real.log (n : ℝ) := by
      dsimp only [lam, ε_eff]
      rw [lambdaParam_apply]
      have hmul : ε₀ * ε₀ = ((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ) := by rw [← sq, hε0_sq]
      have hC_ne : C ≠ 0 := by dsimp only [C]; linarith only [hC1]
      calc (rε * ε₀ / (4 * C * S) * (rε * ε₀) / (2 * (n : ℝ))) * (b : ℝ)
          = (rε ^ 2 * (b : ℝ) / (8 * C * S * (n : ℝ))) * (ε₀ * ε₀) := by field_simp [hC_ne]; ring
        _ = (rε ^ 2 / (8 * C * S)) * Real.log (n : ℝ) := by
            rw [hmul]; field_simp [hC_ne, hb_pos_r.ne', hn_pos.ne']
    rw [heq]
    have hcoeff : rε ^ 2 / (16 * S) ≤ rε ^ 2 / (8 * C * S) := by
      have hC2 : C ≤ 2 := hC_le2
      exact div_le_div_of_nonneg_left (sq_nonneg rε) (by positivity) (by nlinarith only [hS0, hC2])
    exact mul_le_mul_of_nonneg_right hcoeff hlog_pos.le
  have ha_le_exp : a ≤ Real.exp (-((rε ^ 2 / (16 * S)) * Real.log (n : ℝ))) :=
    Real.exp_le_exp.mpr (by linarith only [hexp_decay])
  have ha_le_third : a ≤ 1 / 3 := ha_le_exp.trans <|
    (Real.exp_le_exp.mpr (neg_le_neg hlog3)).trans_eq <| by
      rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
  have ha1 : a < 1 := lt_of_le_of_lt ha_le_third (by norm_num)
  have hga := geometric_arithmetic (X := fun j ↦ ∫ ω, Lkill j ω ∂allocMeasure μ) ha0 ha1
    (sq_nonneg _) hstep_exp K
  have hgeom_term : (n : ℝ) ^ 2 / (1 - a) ≤ (3 / 2 : ℝ) * (n : ℝ) ^ 2 := by
    rw [div_le_iff₀ (by linarith only [ha1])]
    nlinarith only [ha_le_third, sq_nonneg (n : ℝ)]
  have hinit_mul : (∫ ω, Lkill 0 ω ∂allocMeasure μ) * a ^ K ≤ 1 := by
    by_cases hq : q < L
    · have hk0 : k₀ = 0 := Nat.sub_eq_zero_of_le hq.le
      have hzero : ∀ ω, Lkill 0 ω = 0 := fun ω ↦ by
        dsimp only [Lkill]
        by_cases hmem : ω ∈ Gseq 0
        · rw [Set.indicator_of_mem hmem, hk0, Nat.add_zero, batchSortedLoad_zero,
            lambdaPotential_zero hz_pos]
        · rw [Set.indicator_of_notMem hmem]
      simp [hzero]
    · have hKL : K = L := by dsimp only [K, k₀]; exact Nat.sub_sub_self (le_of_not_gt hq)
      have hratio : lam / γ₂ ≤ (2400 / δ) * Real.log (n : ℝ) := by
        have h1 := (gamma1_mul_log_eq (δ := δ) hS0 hn2 hb_pos_r).2.2.2
        have hγ₂_div : γ₂ / ε_eff = δ / (9600 * S * Real.log (n : ℝ)) := by
          dsimp only [γ₂, ε_eff]
          rw [gamma2Param_apply, show rε * (gamma1Param δ S n b / (8 * 30)) / (rε * ε₀) =
            (gamma1Param δ S n b / ε₀) / 240 by field_simp [hrε0.ne', hε0_pos.ne']; ring, h1]
          ring
        have heq : lam / γ₂ = (2400 / (C * δ)) * Real.log (n : ℝ) := by
          have hε_ne : ε_eff ≠ 0 := hε_eff_pos.ne'
          have hC_ne : C ≠ 0 := by dsimp only [C]; linarith only [hC1]
          have hγ₂_eq : γ₂ = ε_eff * (δ / (9600 * S * Real.log (n : ℝ))) := by
            rw [← hγ₂_div]; field_simp [hε_ne]
          rw [hγ₂_eq]; dsimp only [lam]; rw [lambdaParam_apply]; field_simp [hε_ne, hC_ne]; ring
        rw [heq]
        have hcoeff : 2400 / (C * δ) ≤ 2400 / δ := by
          have hC1' : 1 ≤ C := hC1.le
          exact div_le_div_of_nonneg_left (by norm_num) hδ0 (by nlinarith only [hδ0, hC1'])
        exact mul_le_mul_of_nonneg_right hcoeff hlog_pos.le
      have hLkill0_le : ∀ ω, Lkill 0 ω ≤
          Real.exp (Real.log (n : ℝ) + (4800 / δ) * (Real.log (n : ℝ)) ^ 2) := fun ω ↦ by
        dsimp only [Lkill]
        by_cases hmem : ω ∈ Gseq 0
        · rw [Set.indicator_of_mem hmem]
          have hE0 : ω ∈ E 0 := Set.mem_iInter₂.mp hmem 0 (mem_Icc.mpr ⟨le_rfl, le_rfl⟩)
          set y := batchSortedLoad (by omega) b policy (k₀ + 0) ω
          have hbin : ∀ i : Fin n,
              lambdaBin lam z y i ≤ Real.exp ((4800 / δ) * (Real.log (n : ℝ)) ^ 2) := fun i ↦ by
            refine (lambdaBin_le_exp_sub lam z y i).trans (Real.exp_le_exp.mpr ?_)
            have hy_exp : Real.exp (γ₂ * y i) ≤ cT * (n : ℝ) :=
              ((phiBin_le_phiPotential γ₂ y i).trans (phiPotential_le_gammaPotential γ₂ y)).trans
                hE0
            have hy_le : γ₂ * y i ≤ 2 * Real.log (n : ℝ) := by
              have h1 := (Real.le_log_iff_exp_le (by positivity)).mpr hy_exp
              rw [Real.log_mul hcT_pos.ne' hn_pos.ne'] at h1
              have h2 : Real.log cT ≤ Real.log (n : ℝ) := Real.log_le_log hcT_pos hcT_le
              linarith only [h1, h2]
            have h3 : lam * (y i - z) ≤ lam * y i := by nlinarith only [hlam0, hz_pos]
            have h4 : lam * y i = (lam / γ₂) * (γ₂ * y i) := by field_simp [hγ₂_pos.ne']
            have h5 : (lam / γ₂) * (γ₂ * y i) ≤
                ((2400 / δ) * Real.log (n : ℝ)) * (2 * Real.log (n : ℝ)) := by
              by_cases hgy : 0 ≤ γ₂ * y i
              · exact mul_le_mul hratio hy_le hgy (by positivity)
              · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_le.mp hgy).le).trans
                  (by positivity)
            linarith only [h3, h4, h5,
              show ((2400 / δ) * Real.log (n : ℝ)) * (2 * Real.log (n : ℝ)) =
                (4800 / δ) * (Real.log (n : ℝ)) ^ 2 by ring]
          rw [lambdaPotential_eq_sum_lambdaBin]
          refine (sum_le_sum fun i _ ↦ hbin i).trans_eq ?_
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Real.exp_add,
            Real.exp_log hn_pos]
        · rw [Set.indicator_of_notMem hmem]; exact (Real.exp_pos _).le
      have hint0 : (∫ ω, Lkill 0 ω ∂allocMeasure μ) ≤
          Real.exp (Real.log (n : ℝ) + (4800 / δ) * (Real.log (n : ℝ)) ^ 2) :=
        (integral_mono (hInt_Lkill 0) (integrable_const _) hLkill0_le).trans_eq (by simp)
      have haK : a ^ K ≤ Real.exp (-((rε ^ 2 / (16 * S)) * (L : ℝ) * Real.log (n : ℝ))) := by
        rw [hKL]
        refine (pow_le_pow_left₀ ha0 ha_le_exp L).trans_eq ?_
        rw [← Real.exp_nat_mul]; congr 1; ring
      refine (mul_le_mul hint0 haK (pow_nonneg ha0 K) (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add]
      exact Real.exp_le_one_iff.mpr (by linarith only [hdecay])
  have h1_le_half_n2 : (1 : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ 2 := by
    have hn2_r : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    nlinarith only [hn2_r]
  exact ⟨hInt_Lkill K, by linarith only [hga, hgeom_term, hinit_mul, h1_le_half_n2]⟩

/-- **Theorem 4.1 (`\label{thm:batching_strong_gap_bound}`, scaled/tie-breaking form)**:
for all `0 < δ < 1`, `1 ≤ S`, and `0 < rε ≤ rC ≤ 1`, there exists `κ > 0` (depending only on
`δ, S, rε, rC`) such that for ALL `n ≥ 1`, ALL `b` with `2 * n * log n ≤ b ≤ n ^ 3`, ANY
`IsFiniteMgfDist μ ζ S`, ANY adaptive policy satisfying the scaled `C₁`, `C₃`, tie-breaking
linearity, and top-`δn` conditions, and ANY `m` with `b ∣ m`,
`P[Gap(m) ≤ κ * √((b / n) * log n)] ≥ 1 - n^{-2}`. -/
theorem thm_batching_strong_gap_bound_scaled
    {δ S rε rC : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hS : 1 ≤ S)
    (hrε0 : 0 < rε) (hrε_le_rC : rε ≤ rC) (hrC1 : rC ≤ 1) :
    ∃ κ : ℝ, 0 < κ ∧
      ∀ {n b : ℕ} (hn : 1 ≤ n) {μ : Measure ℝ} {ζ : ℝ},
        2 * (n : ℝ) * Real.log (n : ℝ) ≤ (b : ℝ) → b ≤ n ^ 3 →
        IsFiniteMgfDist μ ζ S →
        ∀ {policy p_base : ℕ → AllocTraj → Fin n → ℝ},
          IsAdaptiveBatchPolicy b policy →
          (∀ k ω, IsProbVec (p_base k ω)) →
          (∀ k ω, SatisfiesC1 (p_base k ω) δ
            (rε * Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ)))) →
          (∀ k ω, SatisfiesC3 (policy k ω)
            (1 + rC * Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ)))) →
          (∀ (k : ℕ) (ω : AllocTraj) (f : Fin n → ℝ),
            (∀ i j : Fin n, batchSortedLoad (by omega) b policy k ω i =
              batchSortedLoad (by omega) b policy k ω j → f i = f j) →
            (∑ i : Fin n, f i * policy k ω i) = ∑ i : Fin n, f i * p_base k ω i) →
          (∀ k ω i,
            gammaPotential (rε * gamma2Param δ S n b) (batchSortedLoad (by omega) b policy k ω) ≤
              strongGapDriftConst δ * (n : ℝ) →
            zThreshold (rε * gamma2Param δ S n b) δ ≤ batchSortedLoad (by omega) b policy k ω i →
            policy k ω i ≤
              (1 - rε * Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ))) / (n : ℝ)) →
          ∀ {m : ℕ}, b ∣ m →
          1 - (n : ℝ) ^ (-2 : ℝ) ≤
            (allocMeasure μ).real {ω : AllocTraj |
              stepGap (by omega) b policy m ω ≤
                κ * Real.sqrt (((b : ℝ) / (n : ℝ)) * Real.log (n : ℝ))} := by
  have hrε1 : rε ≤ 1 := hrε_le_rC.trans hrC1
  have hrC0 : 0 < rC := hrε0.trans_le hrε_le_rC
  have hS0 : 0 < S := zero_lt_one.trans_le hS
  rcases lem_batching_gamma_linear_whp_scaled (S := S) hδ0 hδ1 hrε0 hrε1 hrC0 hrC1 with ⟨N₁, hWhp⟩
  rcases strongGap2_threshold hδ0 hδ1 hS hrε0 with ⟨N₂, hN₂3, hThr⟩
  let N₀ : ℕ := max N₁ N₂
  let cT : ℝ := strongGapDriftConst δ
  let κ_small : ℝ := (40 * S * Real.log ((cT / 2) * ((max 2 N₀ : ℕ) : ℝ) ^ 3)) / (rε * δ)
  let κ_large : ℝ := (9600 * S * Real.log (cT / δ)) / (rε * δ) + 48 * S / rε
  let κ : ℝ := max κ_small κ_large
  have hκ_pos : 0 < κ := by
    have hlog_pos : 0 < Real.log (cT / δ) := Real.log_pos <| by
      rw [one_lt_div hδ0]; linarith [strongGapDriftConst_ge_256 hδ0 hδ1]
    have hkl : 0 < κ_large := by positivity
    exact hkl.trans_le (le_max_right _ _)
  refine ⟨κ, hκ_pos, fun {n b} hn {μ ζ} hb_lo hb_hi hμ {policy p_base} hpol hp_base hC1 hC3 hlin
      hp_top {m} hm ↦ ?_⟩
  have : IsProbabilityMeasure μ := hμ.1.1
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [Nat.cast_one, show (1 : ℝ) - (1 : ℝ) ^ (-2 : ℝ) = 0 by norm_num]
    exact measureReal_nonneg
  by_cases hn_le : n ≤ N₀
  · refine (step2_small_n_bound hn2 hn_le hb_lo hm hμ hδ0 hδ1 hrε0 hrε_le_rC hrC1 hpol hp_base
      hC1 hC3 hlin).trans (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _))
    exact hω.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
  · have hn_big : N₀ + 1 ≤ n := by omega
    rcases hThr n (by omega) with ⟨hcT_le, _, hlog3, hdecay⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (n : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < n) : (1 : ℝ) < n)
    rcases eps0_bounds hn2 hb_lo with ⟨hb_pos_r, hε0_pos, _, hε0_lt1, _⟩
    have hb_pos : 0 < b := Nat.cast_pos.mp hb_pos_r
    set ε₀ : ℝ := Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ))
    set ε_eff : ℝ := rε * ε₀
    set C : ℝ := 1 + rC * ε₀
    set lam : ℝ := lambdaParam ε_eff C S
    set γ₂ : ℝ := rε * gamma2Param δ S n b
    set z : ℝ := zThreshold γ₂ δ
    set L : ℕ := ⌊(Real.log (n : ℝ)) ^ 3⌋₊
    set q : ℕ := m / b
    let k₀ : ℕ := q - L
    let K : ℕ := q - k₀
    have hk0K : k₀ + K = q := Nat.add_sub_of_le (Nat.sub_le q L)
    have hK_le_L : K ≤ L := by
      have h1 : q ≤ k₀ + L := Nat.sub_le_iff_le_add.mp (le_rfl : q - L ≤ k₀)
      exact Nat.le_of_add_le_add_left (hk0K.symm ▸ h1)
    let G_all : Set AllocTraj := ⋂ j ∈ Finset.Icc 0 L,
      {ω | gammaPotential γ₂ (batchSortedLoad (by omega) b policy (k₀ + j) ω) ≤ cT * (n : ℝ)}
    let G_K : Set AllocTraj := ⋂ s ∈ Finset.Icc 0 K,
      {ω | gammaPotential γ₂ (batchSortedLoad (by omega) b policy (k₀ + s) ω) ≤ cT * (n : ℝ)}
    let LkillK : AllocTraj → ℝ := G_K.indicator (fun ω ↦ lambdaPotential lam z
      (batchSortedLoad (by omega) b policy (k₀ + K) ω))
    have hG_all_m : MeasurableSet G_all := Finset.measurableSet_biInter _ fun j _ ↦
      ((measurable_gammaPotential γ₂).comp ((measurable_batchSortedLoad (by omega) b hpol.1
        (k₀ + j)).mono (allocFiltration.le _) le_rfl)) measurableSet_Iic
    have hG_all_bad : (allocMeasure μ).real G_allᶜ ≤ (n : ℝ) ^ (-3 : ℝ) := by
      have hwhp := hWhp (by omega) hb_lo hb_hi hμ hpol hp_base hC1 hC3 hlin k₀
      linarith [probReal_compl_eq_one_sub (μ := allocMeasure μ) hG_all_m]
    rcases step2_large_n_killed_exp_le hn2 hb_lo hμ hδ0 hδ1 hrε0 hrε_le_rC hrC1 hpol hC3 hp_top
      hcT_le hlog3 hdecay q with ⟨hInt_LkillK, hExp_LkillK⟩
    let B : ℝ := 2 * (n : ℝ) ^ 5
    have hB_pos : 0 < B := by positivity
    have hB_ge1 : 1 ≤ B := by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      dsimp only [B]; linarith [one_le_pow₀ (n := 5) hn1]
    have hLkillK_bad : (allocMeasure μ).real {ω | B < LkillK ω} ≤ (n : ℝ) ^ (-3 : ℝ) := by
      have hnn : ∀ ω, 0 ≤ LkillK ω := fun ω ↦
        Set.indicator_nonneg (fun _ _ ↦ lambdaPotential_nonneg _ _ _) ω
      have hmk := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall hnn) hInt_LkillK B
      have h1 : B * (allocMeasure μ).real {ω | B < LkillK ω} ≤ 2 * (n : ℝ) ^ 2 :=
        (mul_le_mul_of_nonneg_left (measureReal_mono (Set.ofPred_subset_ofPred.mpr fun _ h ↦ h.le)
          (measure_ne_top _ _)) hB_pos.le).trans (hmk.trans hExp_LkillK)
      have hid : B * (n : ℝ) ^ (-3 : ℝ) = 2 * (n : ℝ) ^ 2 := by
        dsimp only [B]; rw [rpow_neg_nat hn_pos.le 3 3]; field_simp [hn_pos.ne']
      exact le_of_mul_le_mul_left (h1.trans_eq hid.symm) hB_pos
    let target : Set AllocTraj := {ω | stepGap (by omega) b policy m ω ≤
      κ * Real.sqrt (((b : ℝ) / (n : ℝ)) * Real.log (n : ℝ))}
    have htarget_m : MeasurableSet target :=
      ((measurable_stepGap (by omega) b hpol.1 m).mono (allocFiltration.le _) le_rfl)
        measurableSet_Iic
    have hsub : targetᶜ ⊆ G_allᶜ ∪ {ω | B < LkillK ω} := by
      intro ω hω
      by_contra hnot
      simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not, Set.mem_ofPred_eq, not_lt]
        at hnot
      rcases hnot with ⟨hGall, hLkill_le⟩
      have hGK : ω ∈ G_K := Set.mem_iInter₂.mpr fun s hs ↦ Set.mem_iInter₂.mp hGall s
        (mem_Icc.mpr ⟨(mem_Icc.mp hs).1, (mem_Icc.mp hs).2.trans hK_le_L⟩)
      have hLam_le : lambdaPotential lam z (batchSortedLoad (by omega) b policy q ω) ≤ B := by
        have h1 : LkillK ω = lambdaPotential lam z
            (batchSortedLoad (by omega) b policy (k₀ + K) ω) := Set.indicator_of_mem hGK _
        rwa [h1, hk0K] at hLkill_le
      have hC1 : 1 < C := by dsimp only [C]; nlinarith
      have hC_le2 : C ≤ 2 := by dsimp only [C]; nlinarith
      have hlam0 : 0 < lam := div_pos (mul_pos hrε0 hε0_pos) (by positivity)
      have hm_eq : m = q * b := (Nat.div_mul_cancel hm).symm
      have hgap_le : stepGap (by omega) b policy m ω ≤ z + Real.log B / lam := by
        rw [hm_eq, stepGap_mul_right (by omega) hb_pos]
        exact gap_le_of_lambdaPotential_le hlam0 hB_ge1 hLam_le ⟨0, by omega⟩
      have hz_eq : z = ((9600 * S * Real.log (cT / δ)) / (rε * δ)) *
          Real.sqrt (((b : ℝ) / (n : ℝ)) * Real.log (n : ℝ)) := by
        dsimp only [z, γ₂]; rw [zThreshold_apply, div_eq_mul_inv, mul_inv,
          inv_gamma2Param_eq δ S n b]; dsimp only [cT]; ring
      have hlogB_le : Real.log B ≤ 6 * Real.log (n : ℝ) := by
        have hB_le : B ≤ (n : ℝ) ^ 6 := by
          have hn2_r : (2 : ℝ) ≤ n := by exact_mod_cast hn2
          dsimp only [B]; calc 2 * (n : ℝ) ^ 5 ≤ (n : ℝ) * (n : ℝ) ^ 5 := by gcongr
            _ = (n : ℝ) ^ 6 := by ring
        exact (Real.log_le_log hB_pos hB_le).trans_eq (by rw [Real.log_pow]; norm_num)
      have hlog_lam_le : Real.log B / lam ≤ (48 * S / rε) *
          Real.sqrt (((b : ℝ) / (n : ℝ)) * Real.log (n : ℝ)) := by
        have h1 : Real.log B / lam ≤ (6 * Real.log (n : ℝ)) / lam :=
          div_le_div_of_nonneg_right hlogB_le hlam0.le
        have h2 : (6 * Real.log (n : ℝ)) / lam = (24 * C * S / rε) *
            Real.sqrt (((b : ℝ) / (n : ℝ)) * Real.log (n : ℝ)) := by
          dsimp only [lam, ε_eff]; rw [lambdaParam_apply]
          calc 6 * Real.log (n : ℝ) / (rε * ε₀ / (4 * C * S))
              = (24 * C * S / rε) * (Real.log (n : ℝ) / ε₀) := by field_simp; ring
            _ = (24 * C * S / rε) * Real.sqrt (((b : ℝ) / (n : ℝ)) * Real.log (n : ℝ)) := by
                rw [log_div_eps0_eq hn2 hb_pos_r]
        have h3 : 24 * C * S / rε ≤ 48 * S / rε :=
          div_le_div_of_nonneg_right (by nlinarith) hrε0.le
        exact h1.trans (h2.le.trans (mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg _)))
      have hmem_t : ω ∈ target := by
        rw [Set.mem_ofPred_eq]
        have hkl_le : κ_large ≤ κ := le_max_right _ _
        calc stepGap (by omega) b policy m ω ≤ z + Real.log B / lam := hgap_le
          _ ≤ κ_large * Real.sqrt (((b : ℝ) / (n : ℝ)) * Real.log (n : ℝ)) := by
              rw [hz_eq]; dsimp only [κ_large]; linarith
          _ ≤ κ * Real.sqrt (((b : ℝ) / (n : ℝ)) * Real.log (n : ℝ)) :=
              mul_le_mul_of_nonneg_right hkl_le (Real.sqrt_nonneg _)
      exact hω hmem_t
    have hfail : (allocMeasure μ).real targetᶜ ≤ (n : ℝ) ^ (-2 : ℝ) := by
      have h1 := (measureReal_mono hsub (measure_ne_top _ _)).trans
        ((measureReal_union_le _ _).trans (add_le_add hG_all_bad hLkillK_bad))
      have h2 : (n : ℝ) ^ (-3 : ℝ) + (n : ℝ) ^ (-3 : ℝ) ≤ (n : ℝ) ^ (-2 : ℝ) := by
        rw [rpow_neg_nat hn_pos.le 3 3, rpow_neg_nat hn_pos.le 2 2, ← two_mul,
          ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have hn2_r : (2 : ℝ) ≤ n := by exact_mod_cast hn2
        nlinarith [sq_nonneg (n : ℝ)]
      exact h1.trans h2
    change 1 - (n : ℝ) ^ (-2 : ℝ) ≤ (allocMeasure μ).real target
    linarith [probReal_compl_eq_one_sub (μ := allocMeasure μ) htarget_m]

/-- **Theorem 4.1 (`\label{thm:batching_strong_gap_bound}`, exact paper statement, lines 609–620
and 1089–1145)**:
for any `δ ∈ (0, 1)` and `S ≥ 1`, there exists `κ := κ(δ, S) > 0` such that for ALL `n ≥ 1`, ALL
`b` with `2 * n * log n ≤ b ≤ n ^ 3`, ANY `IsFiniteMgfDist μ ζ S`, ANY adaptive batch policy
satisfying `C₁(δ, ε)` and `C₃(1 + ε)` with `ε = √((n / b) * log n)`, and ANY `m` with `b ∣ m`,
`P[Gap(m) ≤ κ * √((b / n) * log n)] ≥ 1 - n^{-2}`. -/
theorem thm_batching_strong_gap_bound
    {δ S : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hS : 1 ≤ S) :
    ∃ κ : ℝ, 0 < κ ∧
      ∀ {n b : ℕ} (hn : 1 ≤ n) {μ : Measure ℝ} {ζ : ℝ},
        2 * (n : ℝ) * Real.log (n : ℝ) ≤ (b : ℝ) → b ≤ n ^ 3 →
        IsFiniteMgfDist μ ζ S →
        ∀ {policy : ℕ → AllocTraj → Fin n → ℝ},
          IsAdaptiveBatchPolicy b policy →
          (∀ k ω, SatisfiesC1 (policy k ω) δ
            (Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ)))) →
          (∀ k ω, SatisfiesC3 (policy k ω)
            (1 + Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ)))) →
          ∀ {m : ℕ}, b ∣ m →
          1 - (n : ℝ) ^ (-2 : ℝ) ≤
            (allocMeasure μ).real {ω : AllocTraj |
              stepGap (by omega) b policy m ω ≤
                κ * Real.sqrt (((b : ℝ) / (n : ℝ)) * Real.log (n : ℝ))} := by
  rcases thm_batching_strong_gap_bound_scaled hδ0 hδ1 hS zero_lt_one le_rfl le_rfl with ⟨κ, hκ, h⟩
  refine ⟨κ, hκ, fun {n b} hn {μ ζ} hb_lo hb_hi hμ {policy} hpol hC1 hC3 {m} hm ↦ ?_⟩
  have : IsProbabilityMeasure μ := hμ.1.1
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [Nat.cast_one, show (1 : ℝ) - (1 : ℝ) ^ (-2 : ℝ) = 0 by norm_num]
    exact measureReal_nonneg
  have hS0 : 0 < S := zero_lt_one.trans_le hS
  have hb_pos : 0 < b := Nat.cast_pos.mp (eps0_bounds hn2 hb_lo).1
  have hγ₂_pos : 0 < gamma2Param δ S n b := gamma2Param_pos hδ0 hS0 hn2 hb_pos
  exact h hn hb_lo hb_hi hμ hpol hpol.2
    (fun k ω ↦ by simpa only [one_mul] using hC1 k ω)
    (fun k ω ↦ by simpa only [one_mul] using hC3 k ω)
    (fun _ _ _ _ ↦ rfl)
    (fun k ω i hΓ hz ↦ by
      simp only [one_mul] at hΓ hz ⊢
      have hi := (add_one_le_card_filter_of_antitone
        (isSortedNormalized_batchSortedLoad (by omega) b policy k ω).1 hz).trans
        (card_ge_zThreshold_le hγ₂_pos hδ0 hδ1 hΓ)
      exact le_one_sub_eps_div_of_satisfiesC1_satisfiesC3 (by omega) (hC1 k ω) (hC3 k ω) hi)
    hm

/-- Non-vacuity check for `thm_batching_strong_gap_bound`: at `δ = 1 / 2`, `S = 2`, `n = 4`,
`b = 32`, and `μ = Measure.dirac 1`, the mixed `Quantile(1/2)` policy with
`η = 2 * √((4 / 32) * log 4)` jointly satisfies every hypothesis of
`thm_batching_strong_gap_bound`. -/
theorem thm_batching_strong_gap_bound_nonvacuous :
    let n : ℕ := 4
    let b : ℕ := 32
    let ε : ℝ := Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ))
    let pol : ℕ → AllocTraj → Fin n → ℝ := constBatchPolicy (mixedQuantileHalfVec n (2 * ε))
    (1 : ℕ) ≤ n ∧ 2 * (n : ℝ) * Real.log (n : ℝ) ≤ (b : ℝ) ∧ b ≤ n ^ 3 ∧
      IsFiniteMgfDist (Measure.dirac (1 : ℝ)) 1 2 ∧ IsAdaptiveBatchPolicy b pol ∧
      (∀ k ω, SatisfiesC1 (pol k ω) (1 / 2) ε) ∧ (∀ k ω, SatisfiesC3 (pol k ω) (1 + ε)) := by
  intro n b ε pol
  have hlog4_pos : 0 < Real.log (4 : ℝ) := Real.log_pos (by norm_num)
  have hlog4_lt2 : Real.log (4 : ℝ) < 2 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have hexp2 : (4 : ℝ) < (Real.exp 1) ^ 2 := by nlinarith [Real.add_one_lt_exp one_ne_zero]
    simpa only [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] using hexp2
  have hε0 : 0 < ε := by dsimp only [ε, n, b]; exact Real.sqrt_pos.mpr (by positivity)
  have h2ε1 : 2 * ε ≤ 1 := by
    have hε_lt : ε < 1 / 2 := by dsimp only [ε, n, b]; rw [Real.sqrt_lt' (by norm_num)]; nlinarith
    linarith
  have hp : IsProbVec (mixedQuantileHalfVec n (2 * ε)) :=
    isProbVec_mixedQuantileHalfVec (by decide) ⟨2, rfl⟩ (by linarith) h2ε1
  have hb_le : 2 * (n : ℝ) * Real.log (n : ℝ) ≤ (b : ℝ) := by dsimp only [n, b]; norm_num; linarith
  refine ⟨by decide, hb_le, by decide, isFiniteMgfDist_dirac_one,
    isAdaptiveBatchPolicy_constBatchPolicy b hp, ?_, ?_⟩
  · intro _ _; simpa only [pol, constBatchPolicy_apply, mul_div_cancel_left₀ _
      (by norm_num : (2 : ℝ) ≠ 0)] using
      satisfiesC1_mixedQuantileHalfVec (n := 4) (by decide) (mul_pos zero_lt_two hε0) h2ε1
  · intro _ _; simpa only [pol, constBatchPolicy_apply, mul_div_cancel_left₀ _
      (by norm_num : (2 : ℝ) ≠ 0)] using
      satisfiesC3_mixedQuantileHalfVec (n := 4) (by decide) (mul_pos zero_lt_two hε0)

/-! ### 5. Section 4 Concrete Instantiations (`main.tex` line 607 & Table 1) -/

/-- Section 4 instantiation for the `(1 + β)`-process with `β = √((n / b) * log n)`:
for any `S ≥ 1`, there exists `κ := κ(S) > 0` such that for ALL `n ≥ 1`,
`2 * n * log n ≤ b ≤ n ^ 3`, any `IsFiniteMgfDist μ ζ S`, and any `m` with `b ∣ m`,
`P[Gap(m) ≤ κ * √((b / n) * log n)] ≥ 1 - n^{-2}`. -/
theorem onePlusBeta_strong_gap_bound {S : ℝ} (hS : 1 ≤ S) :
    ∃ κ : ℝ, 0 < κ ∧
      ∀ {n b : ℕ} (hn : 1 ≤ n) {μ : Measure ℝ} {ζ : ℝ},
        2 * (n : ℝ) * Real.log (n : ℝ) ≤ (b : ℝ) → b ≤ n ^ 3 →
        IsFiniteMgfDist μ ζ S →
        ∀ {m : ℕ}, b ∣ m →
        let β : ℝ := Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ))
        1 - (n : ℝ) ^ (-2 : ℝ) ≤
          (allocMeasure μ).real {ω : AllocTraj |
            stepGap (by omega) b (constBatchPolicy (onePlusBetaVec n β)) m ω ≤
              κ * Real.sqrt (((b : ℝ) / (n : ℝ)) * Real.log (n : ℝ))} := by
  rcases thm_batching_strong_gap_bound_scaled (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num) hS
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) le_rfl with ⟨κ, hκ, h⟩
  refine ⟨κ, hκ, ?_⟩; intro n b hn μ ζ hb_lo hb_hi hμ m hm β
  have : IsProbabilityMeasure μ := hμ.1.1
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [Nat.cast_one, show (1 : ℝ) - (1 : ℝ) ^ (-2 : ℝ) = 0 by norm_num]
    exact measureReal_nonneg
  have hS0 : 0 < S := zero_lt_one.trans_le hS
  rcases eps0_bounds hn2 hb_lo with ⟨hb_pos_r, hβ0, _, hβ_lt1, _⟩
  change 0 < β at hβ0; change β < 1 at hβ_lt1
  have hhalf : (1 / 2 : ℝ) * Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ)) = β / 2 := by
    dsimp only [β]; ring
  have hC_eq : 1 + 1 * Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ)) = 1 + β := by
    dsimp only [β]; ring
  have hb_pos : 0 < b := Nat.cast_pos.mp hb_pos_r
  have hp : IsProbVec (onePlusBetaVec n β) := isProbVec_onePlusBetaVec (by omega) hβ0.le hβ_lt1.le
  have hpol : IsAdaptiveBatchPolicy b (constBatchPolicy (onePlusBetaVec n β)) :=
    isAdaptiveBatchPolicy_constBatchPolicy b hp
  have hγ₂_pos : 0 < (1 / 2 : ℝ) * gamma2Param (1 / 4) S n b :=
    mul_pos (by norm_num) (gamma2Param_pos (by norm_num) hS0 hn2 hb_pos)
  exact h hn hb_lo hb_hi hμ hpol (fun _ _ ↦ hp)
    (fun _ _ ↦ hhalf ▸ satisfiesC1_onePlusBetaVec (n := n) (by omega) hβ0 hβ_lt1.le)
    (fun _ _ ↦ by
      rw [constBatchPolicy_apply, hC_eq]; exact satisfiesC3_onePlusBetaVec (n := n) (by omega) hβ0)
    (fun _ _ _ _ ↦ rfl)
    (fun k ω i hΓ hz ↦ by
      have hi := (add_one_le_card_filter_of_antitone
        (isSortedNormalized_batchSortedLoad (by omega) b _ k ω).1 hz).trans
        (card_ge_zThreshold_le hγ₂_pos (by norm_num) (by norm_num) hΓ)
      rw [constBatchPolicy_apply, hhalf]; exact onePlusBetaVec_le_of_le_quarter hβ0 hi)
    hm

/-- Section 4 instantiation for the `(1 + β)`-process with `β = √((n / b) * log n)` and random
tie-breaking. -/
theorem onePlusBeta_strong_gap_bound_tieBroken {S : ℝ} (hS : 1 ≤ S) :
    ∃ κ : ℝ, 0 < κ ∧
      ∀ {n b : ℕ} (hn : 1 ≤ n) {μ : Measure ℝ} {ζ : ℝ},
        2 * (n : ℝ) * Real.log (n : ℝ) ≤ (b : ℝ) → b ≤ n ^ 3 →
        IsFiniteMgfDist μ ζ S →
        ∀ {m : ℕ}, b ∣ m →
        let β : ℝ := Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ))
        1 - (n : ℝ) ^ (-2 : ℝ) ≤
          (allocMeasure μ).real {ω : AllocTraj |
            stepGap (by omega) b (tieBrokenPolicy (by omega) b (onePlusBetaVec n β)) m ω ≤
              κ * Real.sqrt (((b : ℝ) / (n : ℝ)) * Real.log (n : ℝ))} := by
  rcases thm_batching_strong_gap_bound_scaled (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num) hS
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) le_rfl with ⟨κ, hκ, h⟩
  refine ⟨κ, hκ, ?_⟩; intro n b hn μ ζ hb_lo hb_hi hμ m hm β
  have : IsProbabilityMeasure μ := hμ.1.1
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [Nat.cast_one, show (1 : ℝ) - (1 : ℝ) ^ (-2 : ℝ) = 0 by norm_num]
    exact measureReal_nonneg
  have hS0 : 0 < S := zero_lt_one.trans_le hS
  rcases eps0_bounds hn2 hb_lo with ⟨hb_pos_r, hβ0, _, hβ_lt1, _⟩
  change 0 < β at hβ0; change β < 1 at hβ_lt1
  have hhalf : (1 / 2 : ℝ) * Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ)) = β / 2 := by
    dsimp only [β]; ring
  have hC_eq : 1 + 1 * Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ)) = 1 + β := by
    dsimp only [β]; ring
  have hb_pos : 0 < b := Nat.cast_pos.mp hb_pos_r
  have hp : IsProbVec (onePlusBetaVec n β) := isProbVec_onePlusBetaVec (by omega) hβ0.le hβ_lt1.le
  have hpol : IsAdaptiveBatchPolicy b (tieBrokenPolicy (by omega) b (onePlusBetaVec n β)) :=
    isAdaptiveBatchPolicy_tieBrokenPolicy (by omega) b hp
  have hγ₂_pos : 0 < (1 / 2 : ℝ) * gamma2Param (1 / 4) S n b :=
    mul_pos (by norm_num) (gamma2Param_pos (by norm_num) hS0 hn2 hb_pos)
  exact h hn hb_lo hb_hi hμ hpol (fun _ _ ↦ hp)
    (fun _ _ ↦ hhalf ▸ satisfiesC1_onePlusBetaVec (n := n) (by omega) hβ0 hβ_lt1.le)
    (fun k ω ↦ hC_eq ▸ satisfiesC3_tieBrokenPolicy (n := n) (by omega) b
      (satisfiesC3_onePlusBetaVec (n := n) (by omega) hβ0) k ω)
    (fun k ω f hf ↦ sum_mul_tieBrokenPolicy_eq (by omega) b (onePlusBetaVec n β) k ω f hf)
    (fun k ω i hΓ hz ↦ by
      rw [tieBrokenPolicy_eq, hhalf]
      exact tieBrokenProbVec_le_of_antitone_of_forall_le
        (isSortedNormalized_batchSortedLoad (by omega) b _ k ω).1
        (card_ge_zThreshold_le hγ₂_pos (by norm_num) (by norm_num) hΓ)
        (fun j hj ↦ onePlusBetaVec_le_of_le_quarter hβ0 hj) hz)
    hm

/-- Section 4 instantiation for `Quantile(1/2)` mixed with `One-Choice` with mixing parameter
`η = √((n / b) * log n)`: for any `S ≥ 1`, there exists `κ := κ(S) > 0` such that for ALL even
`n ≥ 2`, `2 * n * log n ≤ b ≤ n ^ 3`, any `IsFiniteMgfDist μ ζ S`, and any `m` with `b ∣ m`,
`P[Gap(m) ≤ κ * √((b / n) * log n)] ≥ 1 - n^{-2}`. -/
theorem mixedQuantileHalf_strong_gap_bound {S : ℝ} (hS : 1 ≤ S) :
    ∃ κ : ℝ, 0 < κ ∧
      ∀ {n b : ℕ} (hn : 2 ≤ n) (heven : Even n) {μ : Measure ℝ} {ζ : ℝ},
        2 * (n : ℝ) * Real.log (n : ℝ) ≤ (b : ℝ) → b ≤ n ^ 3 →
        IsFiniteMgfDist μ ζ S →
        ∀ {m : ℕ}, b ∣ m →
        let η : ℝ := Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ))
        1 - (n : ℝ) ^ (-2 : ℝ) ≤
          (allocMeasure μ).real {ω : AllocTraj |
            stepGap (by omega) b (constBatchPolicy (mixedQuantileHalfVec n η)) m ω ≤
              κ * Real.sqrt (((b : ℝ) / (n : ℝ)) * Real.log (n : ℝ))} := by
  rcases thm_batching_strong_gap_bound_scaled (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hS
    (by norm_num : (0 : ℝ) < 1 / 2) le_rfl (by norm_num : (1 / 2 : ℝ) ≤ 1) with ⟨κ, hκ, h⟩
  refine ⟨κ, hκ, ?_⟩; intro n b hn heven μ ζ hb_lo hb_hi hμ m hm η
  have hS0 : 0 < S := zero_lt_one.trans_le hS
  rcases eps0_bounds hn hb_lo with ⟨hb_pos_r, hη0, _, hη_lt1, _⟩
  change 0 < η at hη0; change η < 1 at hη_lt1
  have hhalf : (1 / 2 : ℝ) * Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ)) = η / 2 := by
    dsimp only [η]; ring
  have hb_pos : 0 < b := Nat.cast_pos.mp hb_pos_r
  have hp : IsProbVec (mixedQuantileHalfVec n η) :=
    isProbVec_mixedQuantileHalfVec (by omega) heven hη0.le hη_lt1.le
  have hpol : IsAdaptiveBatchPolicy b (constBatchPolicy (mixedQuantileHalfVec n η)) :=
    isAdaptiveBatchPolicy_constBatchPolicy b hp
  have hγ₂_pos : 0 < (1 / 2 : ℝ) * gamma2Param (1 / 2) S n b :=
    mul_pos (by norm_num) (gamma2Param_pos (by norm_num) hS0 hn hb_pos)
  exact h (by omega) hb_lo hb_hi hμ hpol (fun _ _ ↦ hp)
    (fun _ _ ↦ hhalf ▸ satisfiesC1_mixedQuantileHalfVec (n := n) (by omega) hη0 hη_lt1.le)
    (fun _ _ ↦ by
      rw [constBatchPolicy_apply, show (1 : ℝ) + _ = 1 + η / 2 by rw [hhalf]]
      exact satisfiesC3_mixedQuantileHalfVec (n := n) (by omega) hη0)
    (fun _ _ _ _ ↦ rfl)
    (fun k ω i hΓ hz ↦ by
      have hi := (add_one_le_card_filter_of_antitone
        (isSortedNormalized_batchSortedLoad (by omega) b _ k ω).1 hz).trans
        (card_ge_zThreshold_le hγ₂_pos (by norm_num) (by norm_num) hΓ)
      rw [constBatchPolicy_apply, hhalf]; exact mixedQuantileHalfVec_le_of_le_half hη0 hi)
    hm

/-- Section 4 instantiation for `Quantile(1/2)` mixed with `One-Choice` with mixing parameter
`η = √((n / b) * log n)` and random tie-breaking. -/
theorem mixedQuantileHalf_strong_gap_bound_tieBroken {S : ℝ} (hS : 1 ≤ S) :
    ∃ κ : ℝ, 0 < κ ∧
      ∀ {n b : ℕ} (hn : 2 ≤ n) (heven : Even n) {μ : Measure ℝ} {ζ : ℝ},
        2 * (n : ℝ) * Real.log (n : ℝ) ≤ (b : ℝ) → b ≤ n ^ 3 →
        IsFiniteMgfDist μ ζ S →
        ∀ {m : ℕ}, b ∣ m →
        let η : ℝ := Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ))
        1 - (n : ℝ) ^ (-2 : ℝ) ≤
          (allocMeasure μ).real {ω : AllocTraj |
            stepGap (by omega) b (tieBrokenPolicy (by omega) b (mixedQuantileHalfVec n η)) m ω ≤
              κ * Real.sqrt (((b : ℝ) / (n : ℝ)) * Real.log (n : ℝ))} := by
  rcases thm_batching_strong_gap_bound_scaled (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hS
    (by norm_num : (0 : ℝ) < 1 / 2) le_rfl (by norm_num : (1 / 2 : ℝ) ≤ 1) with ⟨κ, hκ, h⟩
  refine ⟨κ, hκ, ?_⟩; intro n b hn heven μ ζ hb_lo hb_hi hμ m hm η
  have hS0 : 0 < S := zero_lt_one.trans_le hS
  rcases eps0_bounds hn hb_lo with ⟨hb_pos_r, hη0, _, hη_lt1, _⟩
  change 0 < η at hη0; change η < 1 at hη_lt1
  have hhalf : (1 / 2 : ℝ) * Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ)) = η / 2 := by
    dsimp only [η]; ring
  have hC_eq : 1 + (1 / 2 : ℝ) * Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ)) =
      1 + η / 2 := by rw [hhalf]
  have hb_pos : 0 < b := Nat.cast_pos.mp hb_pos_r
  have hp : IsProbVec (mixedQuantileHalfVec n η) :=
    isProbVec_mixedQuantileHalfVec (by omega) heven hη0.le hη_lt1.le
  have hpol : IsAdaptiveBatchPolicy b (tieBrokenPolicy (by omega) b (mixedQuantileHalfVec n η)) :=
    isAdaptiveBatchPolicy_tieBrokenPolicy (by omega) b hp
  have hγ₂_pos : 0 < (1 / 2 : ℝ) * gamma2Param (1 / 2) S n b :=
    mul_pos (by norm_num) (gamma2Param_pos (by norm_num) hS0 hn hb_pos)
  exact h (by omega) hb_lo hb_hi hμ hpol (fun _ _ ↦ hp)
    (fun _ _ ↦ hhalf ▸ satisfiesC1_mixedQuantileHalfVec (n := n) (by omega) hη0 hη_lt1.le)
    (fun k ω ↦ hC_eq ▸ satisfiesC3_tieBrokenPolicy (n := n) (by omega) b
      (satisfiesC3_mixedQuantileHalfVec (n := n) (by omega) hη0) k ω)
    (fun k ω f hf ↦ sum_mul_tieBrokenPolicy_eq (by omega) b (mixedQuantileHalfVec n η) k ω f hf)
    (fun k ω i hΓ hz ↦ by
      rw [tieBrokenPolicy_eq, hhalf]
      exact tieBrokenProbVec_le_of_antitone_of_forall_le
        (isSortedNormalized_batchSortedLoad (by omega) b _ k ω).1
        (card_ge_zThreshold_le hγ₂_pos (by norm_num) (by norm_num) hΓ)
        (fun j hj ↦ mixedQuantileHalfVec_le_of_le_half hη0 hj) hz)
    hm

end Papers.arxiv_2302_04399

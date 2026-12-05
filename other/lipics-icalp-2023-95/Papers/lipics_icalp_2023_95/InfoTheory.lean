module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rotem Oshman and Tal Roth, "The Communication
   Complexity of Set Intersection Under Product Distributions", lipics-icalp-2023-95, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2023.95. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_icalp_2023_95.Defs
public import CslibFrontier.Probability.BinaryKL
public import CslibFrontier.Probability.Divergence.Pi
public import CslibFrontier.Probability.MutualInformation
public import CslibFrontier.Probability.PMF.Coin
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Probability.Conditioning
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Section 3 Information-Theoretic Preliminaries and Protocol Entropy Bounds

Formalizes the information-theoretic definitions and results from Section 3 of Oshman and Roth
(ICALP 2023, DOI `10.4230/LIPIcs.ICALP.2023.95`), together with auxiliary KL-divergence and
protocol-tree lemmas used in Sections 4 and 5:

* **Fact 4** (`min_le_binaryEntropyBits`): `min p (1 - p) ≤ H(p)` for `p ∈ [0, 1]`.
* **Lemma 5** (`lemma5_condMutualInfo_of_indep`): for independent `A, B`,
  `I(A; Π | B) = I(A; Π) + I(A; B | Π)`.
* **Definition 6** (`klDivBits`, `binaryKLBits`): base-2 KL divergence `D(μ || μ')` and
  Bernoulli divergence `D(q || p)`.
* **Lemma 7** (`lemma7_binaryKLBits_antitone_shift`): `D(p + a || p) ≥ D(q + a || q)` for
  `0 < p < q ≤ a < 1 / 100`.
* **Pinsker's inequality** (`pinsker_binaryKLBits`):
  `|p - p'| ≤ √(D(p || p') * ln 2 / 2)`.
* **Fact 8** (`fact8_mutualInfo_eq_expect_klDivBits`):
  `I(A; B) = E_{b ~ B}[D(A|_{B=b} || A)]`.
* **Lemma 9** (`lemma9_literal_counterexample`, `lemma9_repaired`): compiling counterexample to
  the literal conclusion `q / p ∈ ((1 - α) p, (1 + α) p)` and proof of the sharp repaired bound
  `q ∈ ((1 - α) p, (1 + α) p)` (equivalently `q / p ∈ (1 - α, 1 + α)`).
* Protocol source-coding (`entropy_leaf_le_expectedCost`), combinatorial rectangle preservation
  on product distributions, convex-mixture KL bound, and finite-prefix KL chain rule.
-/

public section

namespace Papers.lipics_icalp_2023_95

open Cslib.Probability Cslib.Probability.PMF
open scoped unitInterval

/-! ### Fact 4: Binary entropy lower bound `min p (1 - p) ≤ H(p)` -/

/-- Binary Shannon entropy `H(p) = (-p ln p - (1 - p) ln (1 - p)) / ln 2` in bits. -/
noncomputable def binaryEntropyBits (p : ℝ) : ℝ :=
  (Real.negMulLog p + Real.negMulLog (1 - p)) / Real.log 2

theorem entropy_coin_eq_binaryEntropyBits (p : I) :
    entropy (coin p) = binaryEntropyBits (p : ℝ) := by
  rw [entropy_eq_sum, Fintype.sum_bool, binaryEntropyBits]
  simp only [coin_apply_toReal, ↓reduceIte, Bool.false_eq_true]

theorem entropy_bool_eq_binaryEntropyBits (p : PMF Bool) :
    entropy p = binaryEntropyBits (p true).toReal := by
  rw [entropy_eq_sum, Fintype.sum_bool, binaryEntropyBits, toReal_false_eq_one_sub]

theorem binaryEntropyBits_zero : binaryEntropyBits 0 = 0 := by
  simp [binaryEntropyBits]

theorem binaryEntropyBits_one : binaryEntropyBits 1 = 0 := by
  simp [binaryEntropyBits]

theorem binaryEntropyBits_half : binaryEntropyBits (1 / 2) = 1 := by
  unfold binaryEntropyBits
  have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h1, Real.negMulLog, Real.log_div one_ne_zero two_ne_zero, Real.log_one, zero_sub]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  field_simp [hlog2]
  ring

theorem binaryEntropyBits_nonneg {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ binaryEntropyBits p := by
  unfold binaryEntropyBits
  exact div_nonneg
    (add_nonneg (Real.negMulLog_nonneg hp.1 hp.2)
      (Real.negMulLog_nonneg (sub_nonneg.mpr hp.2) (by linarith [hp.1])))
    (Real.log_pos one_lt_two).le

theorem binaryEntropyBits_le_one {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    binaryEntropyBits p ≤ 1 := by
  have h := entropy_le_log_card (coin ⟨p, hp⟩)
  rw [entropy_coin_eq_binaryEntropyBits, Fintype.card_bool] at h
  simpa using h

/-- Concavity of `binaryEntropyBits` on `[0, 1]`. -/
theorem concaveOn_binaryEntropyBits : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) binaryEntropyBits := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro x hx y hy a b ha hb hab
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1 := Real.concaveOn_negMulLog.2 (show x ∈ Set.Ici (0 : ℝ) from hx.1)
    (show y ∈ Set.Ici (0 : ℝ) from hy.1) ha hb hab
  have h2 := Real.concaveOn_negMulLog.2 (show 1 - x ∈ Set.Ici (0 : ℝ) from sub_nonneg.mpr hx.2)
    (show 1 - y ∈ Set.Ici (0 : ℝ) from sub_nonneg.mpr hy.2) ha hb hab
  have hcomb : a * (1 - x) + b * (1 - y) = 1 - (a * x + b * y) := by
    calc
      a * (1 - x) + b * (1 - y) = (a + b) - (a * x + b * y) := by ring
      _ = 1 - (a * x + b * y) := by rw [hab]
  simp only [smul_eq_mul] at h1 h2 ⊢
  rw [hcomb] at h2
  unfold binaryEntropyBits
  have hadd : a * Real.negMulLog x + b * Real.negMulLog y +
      (a * Real.negMulLog (1 - x) + b * Real.negMulLog (1 - y)) ≤
      Real.negMulLog (a * x + b * y) + Real.negMulLog (1 - (a * x + b * y)) :=
    add_le_add h1 h2
  have hdiv := div_le_div_of_nonneg_right hadd hlog2.le
  calc
    a * ((Real.negMulLog x + Real.negMulLog (1 - x)) / Real.log 2) +
        b * ((Real.negMulLog y + Real.negMulLog (1 - y)) / Real.log 2)
        = (a * Real.negMulLog x + b * Real.negMulLog y +
            (a * Real.negMulLog (1 - x) + b * Real.negMulLog (1 - y))) / Real.log 2 := by ring
    _ ≤ (Real.negMulLog (a * x + b * y) + Real.negMulLog (1 - (a * x + b * y))) / Real.log 2 :=
        hdiv

/-- **Fact 4** (`paper.md:124`): For every `p ∈ [0, 1]`, `min p (1 - p) ≤ H(p)`. -/
theorem min_le_binaryEntropyBits {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    min p (1 - p) ≤ binaryEntropyBits p := by
  by_cases hhalf : p ≤ 1 / 2
  · have hconc := concaveOn_binaryEntropyBits.2
      (show (0 : ℝ) ∈ Set.Icc 0 1 by norm_num)
      (show (1 / 2 : ℝ) ∈ Set.Icc 0 1 by norm_num)
      (show 0 ≤ 1 - 2 * p by linarith)
      (show 0 ≤ 2 * p by linarith [hp.1])
      (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, binaryEntropyBits_zero, binaryEntropyBits_half,
      mul_one] at hconc
    have hEq : 2 * p * (1 / 2 : ℝ) = p := by ring
    rw [hEq] at hconc
    exact (min_le_left p (1 - p)).trans (by linarith [hp.1])
  · have hgt : 1 / 2 < p := lt_of_not_ge hhalf
    have hconc := concaveOn_binaryEntropyBits.2
      (show (1 / 2 : ℝ) ∈ Set.Icc 0 1 by norm_num)
      (show (1 : ℝ) ∈ Set.Icc 0 1 by norm_num)
      (show 0 ≤ 2 * (1 - p) by linarith [hp.2])
      (show 0 ≤ 2 * p - 1 by linarith)
      (by ring)
    simp only [smul_eq_mul, mul_one, binaryEntropyBits_half, binaryEntropyBits_one,
      mul_zero, add_zero] at hconc
    have hEq : 2 * (1 - p) * (1 / 2 : ℝ) + (2 * p - 1) = p := by ring
    rw [hEq] at hconc
    exact (min_le_right p (1 - p)).trans (by linarith [hp.2])

/-- Fact 4 applied to any `Bool`-valued PMF `p`. -/
theorem min_le_entropy_bool (p : PMF Bool) :
    min (p true).toReal (1 - (p true).toReal) ≤ entropy p := by
  rw [entropy_bool_eq_binaryEntropyBits]
  exact min_le_binaryEntropyBits
    ⟨ENNReal.toReal_nonneg,
      ENNReal.toReal_le_of_le_ofReal zero_le_one
        (by simpa only [ENNReal.ofReal_one] using PMF.coe_le_one p true)⟩

/-! ### Lemma 5: Chain rule identity for independent random variables -/

/-- **Lemma 5** (`paper.md:130`): If `A` and `B` are independent (`I(A; B) = 0`), then
`I(A; Π | B) = I(A; Π) + I(A; B | Π)`. -/
theorem lemma5_condMutualInfo_of_indep {Ω α β γ : Type*} [Finite α] [Finite β] [Finite γ]
    (ν : PMF Ω) (A : Ω → α) (B : Ω → β) (T : Ω → γ)
    (hindep : mutualInfo (ν.map fun ω ↦ (A ω, B ω)) = 0) :
    condMutualInfo (ν.map fun ω ↦ (B ω, A ω, T ω)) =
      mutualInfo (ν.map fun ω ↦ (A ω, T ω)) +
        condMutualInfo (ν.map fun ω ↦ (T ω, A ω, B ω)) := by
  rw [mutualInfo_map] at hindep
  rw [condMutualInfo_map, mutualInfo_map, condMutualInfo_map]
  have hBA : entropy (ν.map fun ω ↦ (B ω, A ω)) = entropy (ν.map fun ω ↦ (A ω, B ω)) :=
    entropy_map_eq_of_comp ν (e := Prod.swap) Prod.swap_injective fun _ _ ↦ rfl
  have hTB : entropy (ν.map fun ω ↦ (T ω, B ω)) = entropy (ν.map fun ω ↦ (B ω, T ω)) :=
    entropy_map_eq_of_comp ν (e := Prod.swap) Prod.swap_injective fun _ _ ↦ rfl
  have hTA : entropy (ν.map fun ω ↦ (T ω, A ω)) = entropy (ν.map fun ω ↦ (A ω, T ω)) :=
    entropy_map_eq_of_comp ν (e := Prod.swap) Prod.swap_injective fun _ _ ↦ rfl
  have hTAB : entropy (ν.map fun ω ↦ (T ω, A ω, B ω)) =
      entropy (ν.map fun ω ↦ (B ω, A ω, T ω)) :=
    entropy_map_eq_of_comp ν (F := fun ω ↦ (B ω, A ω, T ω)) (G := fun ω ↦ (T ω, A ω, B ω))
      (e := fun x : β × α × γ ↦ (x.2.2, x.2.1, x.1))
      (fun x y h ↦ by
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.2.2 (Prod.ext h.2.1 h.1))
      fun _ _ ↦ rfl
  linarith

/-! ### Definition 6: Base-2 KL divergence, Pinsker's inequality, and Fact 8 -/

/-- **Definition 6** (`paper.md:135`): KL divergence `D(μ || μ') = ∑ x, μ(x) log₂ (μ(x) / μ'(x))`
in bits between finite distributions `μ` and `μ'`. -/
noncomputable def klDivBits {α : Type*} [Fintype α] (μ ν : PMF α) : ℝ :=
  ∑ a : α, (μ a).toReal * Real.logb 2 ((μ a).toReal / (ν a).toReal)

/-- KL divergence in nats `∑ x, μ(x) ln (μ(x) / μ'(x))` between finite distributions. -/
noncomputable def klDivNats {α : Type*} [Fintype α] (μ ν : PMF α) : ℝ :=
  ∑ a : α, (μ a).toReal * Real.log ((μ a).toReal / (ν a).toReal)

theorem klDivNats_eq {α : Type*} [Fintype α] (μ ν : PMF α) :
    klDivNats μ ν = ∑ a : α, (μ a).toReal * Real.log ((μ a).toReal / (ν a).toReal) := by rfl

theorem klDivBits_eq_div_log_two {α : Type*} [Fintype α] (μ ν : PMF α) :
    klDivBits μ ν = klDivNats μ ν / Real.log 2 := by
  unfold klDivBits klDivNats
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Real.logb, mul_div_assoc]

theorem klDivNats_nonneg {α : Type*} [Fintype α] {μ ν : PMF α} (h : μ.support ⊆ ν.support) :
    0 ≤ klDivNats μ ν :=
  sum_mul_log_div_nonneg h

theorem klDivBits_nonneg {α : Type*} [Fintype α] {μ ν : PMF α} (h : μ.support ⊆ ν.support) :
    0 ≤ klDivBits μ ν := by
  rw [klDivBits_eq_div_log_two]
  exact div_nonneg (klDivNats_nonneg h) (Real.log_pos one_lt_two).le

/-- Bernoulli KL divergence `D(q || p)` in bits (`binaryKL q p / ln 2`). -/
noncomputable def binaryKLBits (q p : ℝ) : ℝ :=
  binaryKL q p / Real.log 2

theorem binaryKLBits_nonneg {q p : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ binaryKLBits q p :=
  div_nonneg (binaryKL_nonneg hq hp) (Real.log_pos one_lt_two).le

theorem binaryKLBits_self (p : ℝ) : binaryKLBits p p = 0 := by
  simp [binaryKLBits]

theorem klDivNats_bool_eq_binaryKL (μ : PMF Bool) {p : I} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    klDivNats μ (coin p) = binaryKL (μ true).toReal (p : ℝ) := by
  rw [klDivNats, Fintype.sum_bool, binaryKL_eq_mul_log hp0 hp1, toReal_false_eq_one_sub]
  simp only [coin_apply_toReal, ↓reduceIte, Bool.false_eq_true]

theorem klDivBits_bool_eq_binaryKLBits (μ : PMF Bool) {p : I}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    klDivBits μ (coin p) = binaryKLBits (μ true).toReal (p : ℝ) := by
  rw [klDivBits_eq_div_log_two, klDivNats_bool_eq_binaryKL μ hp0 hp1, binaryKLBits]

/-- **Pinsker's inequality** (`paper.md:148`): for `p, p' ∈ (0, 1)` (in fact `p ∈ [0, 1]`),
`|p - p'| ≤ √(D(p || p') * ln 2 / 2)`. -/
theorem pinsker_binaryKLBits {q p : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) (hp0 : 0 < p) (hp1 : p < 1) :
    |q - p| ≤ Real.sqrt (binaryKLBits q p * Real.log 2 / 2) := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hEq : binaryKLBits q p * Real.log 2 = binaryKL q p := by
    unfold binaryKLBits
    exact div_mul_cancel₀ _ hlog2
  rw [hEq, abs_sub_comm]
  exact abs_sub_le_sqrt_of_binaryKL_le hq hp0 hp1 le_rfl

/-- **Fact 8** (`paper.md:152`): `I(A; B) = E_{b ~ B}[D(A|_{B=b} || A)]` (in bits). -/
theorem fact8_mutualInfo_eq_expect_klDivBits {Ω α β : Type*} [Fintype α] [Fintype β]
    (ν : PMF Ω) (A : Ω → α) (B : Ω → β) :
    mutualInfo (ν.map fun ω ↦ (A ω, B ω)) =
      ∑ b : β, ((ν.map B) b).toReal *
        klDivBits (conditionalSnd (ν.map fun ω ↦ (B ω, A ω)) b) (ν.map A) := by
  let _ : MeasurableSpace α := ⊤
  have _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  set jointBA := ν.map fun ω ↦ (B ω, A ω)
  have hfst : jointBA.map Prod.fst = ν.map B := by
    simp [jointBA, PMF.map_comp, Function.comp_def]
  have hsnd : jointBA.map Prod.snd = ν.map A := by
    simp [jointBA, PMF.map_comp, Function.comp_def]
  have hsupp : ∀ b ∈ (ν.map B).support, (conditionalSnd jointBA b).support ⊆ (ν.map A).support := by
    intro b hb a ha
    have hb' : b ∈ (jointBA.map Prod.fst).support := by rwa [hfst]
    have hba : (b, a) ∈ jointBA.support := (mem_support_conditionalSnd_iff jointBA b hb' a).mp ha
    have hmap : Prod.snd (b, a) ∈ (jointBA.map Prod.snd).support := by
      rw [PMF.support_map]
      exact ⟨(b, a), hba, rfl⟩
    rwa [hsnd] at hmap
  have hbind : (ν.map B).bind (fun b ↦ (conditionalSnd jointBA b).map (·, b)) =
      ν.map fun ω ↦ (A ω, B ω) := by
    have h1 := congrArg (PMF.map Prod.swap) (bind_conditionalSnd jointBA)
    rw [hfst, PMF.map_bind] at h1
    simpa [jointBA, PMF.map_comp, Function.comp_def] using h1
  have hbindA : (ν.map B).bind (fun b ↦ conditionalSnd jointBA b) = ν.map A := by
    have h1 := congrArg (PMF.map Prod.snd) (bind_conditionalSnd jointBA)
    rw [hfst, hsnd, PMF.map_bind] at h1
    have hid : ∀ p : PMF α, p.map (fun x ↦ x) = p := fun p ↦ PMF.map_id p
    simpa [PMF.map_comp, Function.comp_def, hid] using h1
  have hmain := mutualInfo_bind_mul_log_two_eq_sum_klDiv_sub (ν.map B)
    (fun b ↦ conditionalSnd jointBA b) (Q := ν.map A) hsupp
  rw [hbind, hbindA, InformationTheory.klDiv_self, ENNReal.toReal_zero, sub_zero] at hmain
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hsum :
      (∑ b : β, ((ν.map B) b).toReal * klDivBits (conditionalSnd jointBA b) (ν.map A)) *
          Real.log 2 =
        ∑ b : β, ((ν.map B) b).toReal *
          (InformationTheory.klDiv (conditionalSnd jointBA b).toMeasure
            (ν.map A).toMeasure).toReal := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hb : b ∈ (ν.map B).support
    · rw [klDivBits_eq_div_log_two, mul_assoc, div_mul_cancel₀ _ hlog2.ne',
        toReal_klDiv_toMeasure (hsupp b hb)]
      rfl
    · have hz : (ν.map B) b = 0 := (PMF.apply_eq_zero_iff _ _).mpr hb
      simp [hz]
  exact mul_right_cancel₀ hlog2.ne' (hmain.trans hsum.symm)

/-! ### Lemma 7: Monotonicity of shifted Bernoulli KL divergence -/

/-- **Lemma 7** (`paper.md:145`, natural-log form): for `0 < p < q ≤ a < 1 / 100`,
`binaryKL (q + a) q ≤ binaryKL (p + a) p`. -/
theorem binaryKL_antitone_shift {p q a : ℝ} (hp0 : 0 < p) (hpq : p < q) (hqa : q ≤ a)
    (ha : a < 1 / 100) :
    binaryKL (q + a) q ≤ binaryKL (p + a) p := by
  let f : ℝ → ℝ := fun t ↦ binaryKL (t + a) t
  have hf_eq : ∀ t ∈ Set.Icc p q,
      f t = (t + a) * Real.log ((t + a) / t) + (1 - t - a) * Real.log ((1 - t - a) / (1 - t)) := by
    intro t ht
    have ht0 : 0 < t := hp0.trans_le ht.1
    have ht1 : t < 1 := by linarith [ht.2, hqa, ha]
    have hsub : 1 - (t + a) = 1 - t - a := by ring
    simp only [f, binaryKL_eq_mul_log ht0 ht1, hsub]
  have hderiv : ∀ t ∈ Set.Icc p q,
      HasDerivAt f
        (Real.log ((t + a) / t) - a / t - Real.log ((1 - t - a) / (1 - t)) - a / (1 - t)) t := by
    intro t ht
    have ht0 : 0 < t := hp0.trans_le ht.1
    have hta0 : 0 < t + a := by linarith
    have h1t0 : 0 < 1 - t := by linarith [ht.2, hqa, ha]
    have h1ta0 : 0 < 1 - t - a := by linarith [ht.2, hqa, ha]
    have h_eq_nhds : f =ᶠ[nhds t]
        fun s ↦ (s + a) * Real.log ((s + a) / s) +
          (1 - s - a) * Real.log ((1 - s - a) / (1 - s)) := by
      filter_upwards [Ioo_mem_nhds ht0 (show t < 1 by linarith [ht.2, hqa, ha])] with s hs
      have hsub : 1 - (s + a) = 1 - s - a := by ring
      simp only [f, binaryKL_eq_mul_log hs.1 hs.2, hsub]
    have hd1 : HasDerivAt (fun s ↦ s + a) 1 t := (hasDerivAt_id t).add_const a
    have hd_q1 : HasDerivAt (fun s ↦ (s + a) / s) (-a / t ^ 2) t := by
      refine (hd1.div (hasDerivAt_id t) ht0.ne').congr_deriv ?_
      simp only [id_eq]
      field_simp [ht0.ne']
      ring
    have hd_l1 : HasDerivAt (fun s ↦ Real.log ((s + a) / s))
        ((-a / t ^ 2) / ((t + a) / t)) t :=
      hd_q1.log (div_pos hta0 ht0).ne'
    have hd_term1 : HasDerivAt (fun s ↦ (s + a) * Real.log ((s + a) / s))
        (1 * Real.log ((t + a) / t) + (t + a) * ((-a / t ^ 2) / ((t + a) / t))) t :=
      hd1.mul hd_l1
    have hd_1s : HasDerivAt (fun s ↦ 1 - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
    have hd2 : HasDerivAt (fun s ↦ 1 - s - a) (-1) t :=
      hd_1s.sub_const a
    have hd_q2 : HasDerivAt (fun s ↦ (1 - s - a) / (1 - s)) (-a / (1 - t) ^ 2) t := by
      refine (hd2.div hd_1s h1t0.ne').congr_deriv ?_
      field_simp [h1t0.ne']
      ring
    have hd_l2 : HasDerivAt (fun s ↦ Real.log ((1 - s - a) / (1 - s)))
        ((-a / (1 - t) ^ 2) / ((1 - t - a) / (1 - t))) t :=
      hd_q2.log (div_pos h1ta0 h1t0).ne'
    have hd_term2 : HasDerivAt (fun s ↦ (1 - s - a) * Real.log ((1 - s - a) / (1 - s)))
        ((-1) * Real.log ((1 - t - a) / (1 - t)) +
          (1 - t - a) * ((-a / (1 - t) ^ 2) / ((1 - t - a) / (1 - t)))) t :=
      hd2.mul hd_l2
    refine ((hd_term1.add hd_term2).congr_of_eventuallyEq h_eq_nhds).congr_deriv ?_
    field_simp [ht0.ne', hta0.ne', h1t0.ne', h1ta0.ne']
    ring
  have hanti : AntitoneOn f (Set.Icc p q) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc p q)
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hderiv t (interior_subset ht)).hasDerivWithinAt) ?_
    intro t ht
    have htm : t ∈ Set.Icc p q := interior_subset ht
    have ht0 : 0 < t := hp0.trans_le htm.1
    have hta : t ≤ a := htm.2.trans hqa
    have h1t : (99 : ℝ) / 100 < 1 - t := by linarith
    have h1ta : (98 : ℝ) / 100 < 1 - t - a := by linarith
    -- Bound `log ((t + a) / t) - a / t ≤ log 2 - 1`.
    set u : ℝ := a / t
    have hu1 : 1 ≤ u := (one_le_div ht0).mpr hta
    have hratio1 : (t + a) / t = 1 + u := by
      simp only [u]
      field_simp [ht0.ne']
    have hlog_u : Real.log (1 + u) - u ≤ Real.log 2 - 1 := by
      have hpos2 : (0 : ℝ) < (1 + u) / 2 := by linarith
      have h1 := Real.log_le_sub_one_of_pos hpos2
      have hsplit : Real.log (1 + u) = Real.log 2 + Real.log ((1 + u) / 2) := by
        rw [← Real.log_mul two_ne_zero hpos2.ne']
        congr 1
        ring
      linarith
    -- Bound `-log ((1 - t - a) / (1 - t)) - a / (1 - t) ≤ a^2 / ((1 - t - a) * (1 - t))`.
    have hneglog : -Real.log ((1 - t - a) / (1 - t)) = Real.log ((1 - t) / (1 - t - a)) := by
      rw [← Real.log_inv, inv_div]
    have hlog_v : Real.log ((1 - t) / (1 - t - a)) ≤ a / (1 - t - a) := by
      have hpos : 0 < (1 - t) / (1 - t - a) := div_pos (by linarith) (by linarith)
      have h1 := Real.log_le_sub_one_of_pos hpos
      have hsub : (1 - t) / (1 - t - a) - 1 = a / (1 - t - a) := by
        have hne : 1 - t - a ≠ 0 := by linarith
        field_simp [hne]
        ring
      linarith
    have hdiff_v : a / (1 - t - a) - a / (1 - t) < 1 / 1000 := by
      have hne1 : 1 - t - a ≠ 0 := by linarith
      have hne2 : 1 - t ≠ 0 := by linarith
      have hEq : a / (1 - t - a) - a / (1 - t) = a ^ 2 / ((1 - t - a) * (1 - t)) := by
        field_simp [hne1, hne2]
        ring
      rw [hEq, div_lt_iff₀ (by positivity)]
      nlinarith
    have hlog2_lt : Real.log 2 < 7 / 10 := lt_trans Real.log_two_lt_d9 (by norm_num)
    rw [hratio1]
    linarith [hneglog, hlog_u, hlog_v, hdiff_v, hlog2_lt]
  exact hanti ⟨le_rfl, hpq.le⟩ ⟨hpq.le, le_rfl⟩ hpq.le

/-- **Lemma 7** (`paper.md:145`): for `0 < p < q ≤ a < 1 / 100`, `D(p + a || p) ≥ D(q + a || q)`. -/
theorem lemma7_binaryKLBits_antitone_shift {p q a : ℝ} (hp0 : 0 < p) (hpq : p < q) (hqa : q ≤ a)
    (ha : a < 1 / 100) :
    binaryKLBits (q + a) q ≤ binaryKLBits (p + a) p := by
  unfold binaryKLBits
  exact div_le_div_of_nonneg_right (binaryKL_antitone_shift hp0 hpq hqa ha)
    (Real.log_pos one_lt_two).le

/-! ### Lemma 9: Counterexample to literal conclusion and proof of sharp repair -/

/-- Counterexample to the literal conclusion of **Lemma 9** (`paper.md:156`):
taking `p = 1/2`, `q = 1/2`, `α = 1/4` satisfies all hypotheses (`D(q || p) = 0`), yet
`q / p = 1 ∉ ((1 - α) * p, (1 + α) * p) = (3/8, 5/8)`. -/
theorem lemma9_literal_counterexample :
    ∃ p q α : ℝ,
      p ∈ Set.Ioo (0 : ℝ) 1 ∧
      q ∈ Set.Ioo (0 : ℝ) 1 ∧
      α ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
      binaryKLBits q p < p * α ^ 2 / (4 * Real.log 2) ∧
      q / p ∉ Set.Ioo ((1 - α) * p) ((1 + α) * p) := by
  refine ⟨1 / 2, 1 / 2, 1 / 4, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · rw [binaryKLBits_self]
    exact div_pos (by norm_num) (mul_pos (by norm_num) (Real.log_pos one_lt_two))
  · norm_num

/-- Natural-log form of repaired **Lemma 9**: for `p ∈ (0, 1)`, `q ∈ [0, 1]`, and `α ∈ (0, 1/2)`,
if `binaryKL q p < p * α ^ 2 / 4`, then `q ∈ ((1 - α) * p, (1 + α) * p)`. -/
theorem mem_Ioo_of_binaryKL_lt {p q α : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hα0 : 0 < α) (hα1 : α < 1 / 2)
    (hkl : binaryKL q p < p * α ^ 2 / 4) :
    q ∈ Set.Ioo ((1 - α) * p) ((1 + α) * p) := by
  constructor
  · by_contra hle
    push Not at hle
    have hqp : q ≤ p := hle.trans (by nlinarith)
    have hbern := sub_sq_div_two_mul_le_binaryKL hq.1 hqp hp0 hp1
    have hdiff : α * p ≤ p - q := by nlinarith
    have hsq : (α * p) ^ 2 ≤ (p - q) ^ 2 :=
      sq_le_sq' (by nlinarith) hdiff
    have hlow : p * α ^ 2 / 2 ≤ (p - q) ^ 2 / (2 * p) := by
      rw [div_le_div_iff₀ two_pos (by positivity)]
      nlinarith
    have hpos : 0 < p * α ^ 2 := mul_pos hp0 (sq_pos_of_pos hα0)
    linarith
  · by_contra hge
    push Not at hge
    have hu_ge : 1 + α ≤ q / p := (le_div_iff₀ hp0).mpr hge
    have hkl_ge_first : p * InformationTheory.klFun (q / p) ≤ binaryKL q p := by
      rw [binaryKL_def]
      have h2 : 0 ≤ (1 - p) * InformationTheory.klFun ((1 - q) / (1 - p)) :=
        mul_nonneg (sub_nonneg.mpr hp1.le)
          (InformationTheory.klFun_nonneg
            (div_nonneg (sub_nonneg.mpr hq.2) (sub_nonneg.mpr hp1.le)))
      linarith
    have hkl_mono : InformationTheory.klFun (1 + α) ≤ InformationTheory.klFun (q / p) := by
      have hm : MonotoneOn InformationTheory.klFun (Set.Ici (1 : ℝ)) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := Real.log) (convex_Ici 1)
          (InformationTheory.continuous_klFun.continuousOn)
          (fun t ht ↦ ?_) (fun t ht ↦ ?_)
        · have ht1 : 1 < t := by simpa [interior_Ici] using ht
          exact (InformationTheory.hasDerivAt_klFun (by linarith)).hasDerivWithinAt
        · have ht1 : 1 < t := by simpa [interior_Ici] using ht
          exact Real.log_nonneg ht1.le
      have h1a : (1 : ℝ) ≤ 1 + α := by linarith
      have hqp1 : (1 : ℝ) ≤ q / p := h1a.trans hu_ge
      exact hm h1a hqp1 hu_ge
    have hkl_alpha : α ^ 2 / 4 < InformationTheory.klFun (1 + α) := by
      rw [InformationTheory.klFun_apply]
      have hlog := Real.le_log_one_add_of_nonneg hα0.le
      have h1 : (1 + α) * (2 * α / (α + 2)) + 1 - (1 + α) = α ^ 2 / (α + 2) := by
        have hne : α + 2 ≠ 0 := by linarith
        field_simp [hne]
        ring
      have h2 : α ^ 2 / 4 < α ^ 2 / (α + 2) :=
        div_lt_div_of_pos_left (sq_pos_of_pos hα0) (by linarith) (by linarith)
      have h3 : (1 + α) * (2 * α / (α + 2)) ≤ (1 + α) * Real.log (1 + α) :=
        mul_le_mul_of_nonneg_left hlog (by linarith)
      linarith
    have hlow : p * α ^ 2 / 4 < binaryKL q p := by
      have hstep : p * (α ^ 2 / 4) < p * InformationTheory.klFun (1 + α) :=
        mul_lt_mul_of_pos_left hkl_alpha hp0
      have hstep2 : p * InformationTheory.klFun (1 + α) ≤ p * InformationTheory.klFun (q / p) :=
        mul_le_mul_of_nonneg_left hkl_mono hp0.le
      linarith
    linarith

/-- **Repaired Lemma 9** (`paper.md:156`): for `p, q ∈ (0, 1)` and `α ∈ (0, 1/2)`, if
`D(q || p) < p * α ^ 2 / (4 * ln 2)`, then `q ∈ ((1 - α) * p, (1 + α) * p)`. -/
theorem lemma9_repaired {p q α : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hkl : binaryKLBits q p < p * α ^ 2 / (4 * Real.log 2)) :
    q ∈ Set.Ioo ((1 - α) * p) ((1 + α) * p) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hnats : binaryKL q p < p * α ^ 2 / 4 := by
    unfold binaryKLBits at hkl
    rw [div_lt_iff₀ hlog2] at hkl
    have hEq : p * α ^ 2 / (4 * Real.log 2) * Real.log 2 = p * α ^ 2 / 4 := by
      field_simp [hlog2.ne']
    linarith
  exact mem_Ioo_of_binaryKL_lt hp.1 hp.2 ⟨hq.1.le, hq.2.le⟩ hα.1 hα.2 hnats

/-- Ratio form of repaired **Lemma 9**: `q / p ∈ (1 - α, 1 + α)`. -/
theorem lemma9_repaired_ratio {p q α : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hkl : binaryKLBits q p < p * α ^ 2 / (4 * Real.log 2)) :
    q / p ∈ Set.Ioo (1 - α) (1 + α) := by
  have h := lemma9_repaired hp hq hα hkl
  exact ⟨(lt_div_iff₀ hp.1).mpr h.1, (div_lt_iff₀ hp.1).mpr h.2⟩

/-! ### Protocol entropy bound (Kraft's equality and Shannon source coding) -/

/-- Kraft's equality for the leaves of any binary shared-blackboard protocol tree. -/
theorem BlackboardProtocol.sum_two_pow_neg_leafDepth {k : ℕ} {X : Fin k → Type*} {Z : Type*}
    (P : BlackboardProtocol X Z) :
    ∑ τ : Fin P.leafCount, (2 : ℝ) ^ (-(P.leafDepth τ : ℝ)) = 1 := by
  induction P with
  | output z =>
    have hcard :
        Fintype.card (Fin (BlackboardProtocol.output z : BlackboardProtocol X Z).leafCount) = 1 :=
      Fintype.card_fin 1
    simp only [BlackboardProtocol.leafDepth_output, Nat.cast_zero, neg_zero, Real.rpow_zero,
      Finset.sum_const, Finset.card_univ, hcard, one_smul]
  | speak p send l r ihl ihr =>
    change ∑ τ : Fin (l.leafCount + r.leafCount), _ = 1
    rw [Fin.sum_univ_add]
    have hL :
        ∑ τ : Fin l.leafCount,
            (2 : ℝ) ^ (-((BlackboardProtocol.speak p send l r).leafDepth
              (Fin.castAdd r.leafCount τ) : ℝ)) =
          (1 / 2 : ℝ) * ∑ τ : Fin l.leafCount, (2 : ℝ) ^ (-(l.leafDepth τ : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [BlackboardProtocol.leafDepth_speak_castAdd]
      simp only [Nat.cast_add, Nat.cast_one, neg_add]
      rw [Real.rpow_add two_pos, Real.rpow_neg_one]
      ring
    have hR :
        ∑ τ : Fin r.leafCount,
            (2 : ℝ) ^ (-((BlackboardProtocol.speak p send l r).leafDepth
              (Fin.natAdd l.leafCount τ) : ℝ)) =
          (1 / 2 : ℝ) * ∑ τ : Fin r.leafCount, (2 : ℝ) ^ (-(r.leafDepth τ : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [BlackboardProtocol.leafDepth_speak_natAdd]
      simp only [Nat.cast_add, Nat.cast_one, neg_add]
      rw [Real.rpow_add two_pos, Real.rpow_neg_one]
      ring
    rw [hL, hR, ihl, ihr]
    ring

/-- **Shannon source-coding bound for protocol trees**: the entropy of the leaf transcript is at
most the expected communication cost `E_μ[commCost P X]`. -/
theorem BlackboardProtocol.entropy_leaf_le_expectedCost {k : ℕ} {X : Fin k → Type*}
    [∀ ℓ, Fintype (X ℓ)] {Z : Type*} (P : BlackboardProtocol X Z) (μ : PMF (∀ ℓ, X ℓ)) :
    entropy (μ.map P.leaf) ≤ P.expectedCost μ := by
  let q : PMF (Fin P.leafCount) := PMF.ofFintype
    (fun τ ↦ ENNReal.ofReal ((2 : ℝ) ^ (-(P.leafDepth τ : ℝ))))
    (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun τ _ ↦ by positivity),
        P.sum_two_pow_neg_leafDepth, ENNReal.ofReal_one])
  have hsupp : (μ.map P.leaf).support ⊆ q.support := by
    intro τ _
    rw [PMF.mem_support_iff]
    change ENNReal.ofReal ((2 : ℝ) ^ (-(P.leafDepth τ : ℝ))) ≠ 0
    exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hgibbs := entropy_le_sum_mul_surprisal hsupp
  have hsurp : ∀ τ : Fin P.leafCount, surprisal q τ = (P.leafDepth τ : ℝ) := by
    intro τ
    unfold surprisal
    have hq : (q τ).toReal = (2 : ℝ) ^ (-(P.leafDepth τ : ℝ)) :=
      ENNReal.toReal_ofReal (by positivity)
    rw [hq, Real.logb_rpow two_pos (by norm_num), neg_neg]
  calc
    entropy (μ.map P.leaf)
        ≤ ∑ τ : Fin P.leafCount, ((μ.map P.leaf) τ).toReal * surprisal q τ := hgibbs
    _ = ∑ τ : Fin P.leafCount, ((μ.map P.leaf) τ).toReal * (P.leafDepth τ : ℝ) := by
          refine Finset.sum_congr rfl fun τ _ ↦ by rw [hsurp]
    _ = ∑ x : ∀ ℓ, X ℓ, (μ x).toReal * (P.leafDepth (P.leaf x) : ℝ) :=
          sum_map_mul μ P.leaf (fun τ ↦ (P.leafDepth τ : ℝ))
    _ = P.expectedCost μ := by
          rw [BlackboardProtocol.expectedCost_eq]
          refine Finset.sum_congr rfl fun x _ ↦ by rw [P.leafDepth_leaf x]

/-! ### Combinatorial rectangle property for multiparty blackboard protocols -/

/-- Per-player slice of the combinatorial rectangle associated to leaf `τ` of a multiparty
shared-blackboard protocol. -/
@[expose] def BlackboardProtocol.rectSlice {k : ℕ} {X : Fin k → Type*} {Z : Type*} :
    (P : BlackboardProtocol X Z) → Fin P.leafCount → ∀ ℓ : Fin k, Set (X ℓ)
  | .output _, _, _ => Set.univ
  | .speak p send l r, τ, ℓ =>
      if h : τ.val < l.leafCount then
        l.rectSlice ⟨τ.val, h⟩ ℓ ∩ {x | ∀ hp : ℓ = p, send (hp ▸ x) = false}
      else
        r.rectSlice ⟨τ.val - l.leafCount, by
          have hlt := Nat.lt_of_lt_of_eq τ.isLt (BlackboardProtocol.leafCount_speak p send l r)
          omega⟩ ℓ ∩ {x | ∀ hp : ℓ = p, send (hp ▸ x) = true}

/-- Every leaf fiber `{x | P.leaf x = τ}` of a deterministic multiparty blackboard protocol is a
combinatorial rectangle `∀ ℓ, x ℓ ∈ P.rectSlice τ ℓ`. -/
theorem BlackboardProtocol.leaf_eq_iff_mem_rectSlice {k : ℕ} {X : Fin k → Type*} {Z : Type*}
    (P : BlackboardProtocol X Z) (τ : Fin P.leafCount) (x : ∀ ℓ, X ℓ) :
    P.leaf x = τ ↔ ∀ ℓ : Fin k, x ℓ ∈ P.rectSlice τ ℓ := by
  induction P with
  | output _ =>
    have hτ : τ = ⟨0, Nat.zero_lt_one⟩ :=
      Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ τ.isLt))
    simp [BlackboardProtocol.leaf_output, BlackboardProtocol.rectSlice, hτ]
  | speak p send l r ihl ihr =>
    by_cases hlt : τ.val < l.leafCount
    · simp only [BlackboardProtocol.rectSlice, hlt, dite_true, Set.mem_inter_iff,
        Set.mem_ofPred_eq]
      constructor
      · intro hleaf
        have hfalse : send (x p) = false := by
          by_contra hne
          have htrue : send (x p) = true := Bool.eq_true_of_not_eq_false hne
          have hv := congrArg Fin.val hleaf
          rw [BlackboardProtocol.leaf_speak_true _ _ _ _ _ htrue] at hv
          dsimp only at hv
          omega
        have hl : l.leaf x = ⟨τ.val, hlt⟩ := by
          apply Fin.ext
          have hv := congrArg Fin.val hleaf
          rw [BlackboardProtocol.leaf_speak_false _ _ _ _ _ hfalse] at hv
          exact hv
        intro ℓ
        refine ⟨(ihl ⟨τ.val, hlt⟩).mp hl ℓ, ?_⟩
        intro hp
        subst hp
        exact hfalse
      · intro hmem
        have hfalse : send (x p) = false := (hmem p).2 rfl
        have hl : l.leaf x = ⟨τ.val, hlt⟩ := (ihl ⟨τ.val, hlt⟩).mpr (fun ℓ ↦ (hmem ℓ).1)
        apply Fin.ext
        rw [BlackboardProtocol.leaf_speak_false _ _ _ _ _ hfalse]
        dsimp only
        exact congrArg Fin.val hl
    · have hltR : τ.val - l.leafCount < r.leafCount := by
        have hlt' := Nat.lt_of_lt_of_eq τ.isLt (BlackboardProtocol.leafCount_speak p send l r)
        omega
      simp only [BlackboardProtocol.rectSlice, hlt, dite_false, Set.mem_inter_iff,
        Set.mem_ofPred_eq]
      constructor
      · intro hleaf
        have htrue : send (x p) = true := by
          by_contra hne
          have hfalse : send (x p) = false := Bool.eq_false_iff.mpr hne
          have hv := congrArg Fin.val hleaf
          rw [BlackboardProtocol.leaf_speak_false _ _ _ _ _ hfalse] at hv
          exact hlt (hv ▸ (l.leaf x).isLt)
        have hr : r.leaf x = ⟨τ.val - l.leafCount, hltR⟩ := by
          apply Fin.ext
          have hv := congrArg Fin.val hleaf
          rw [BlackboardProtocol.leaf_speak_true _ _ _ _ _ htrue] at hv
          dsimp only at hv ⊢
          omega
        intro ℓ
        refine ⟨(ihr ⟨τ.val - l.leafCount, hltR⟩).mp hr ℓ, ?_⟩
        intro hp
        subst hp
        exact htrue
      · intro hmem
        have htrue : send (x p) = true := (hmem p).2 rfl
        have hr : r.leaf x = ⟨τ.val - l.leafCount, hltR⟩ :=
          (ihr ⟨τ.val - l.leafCount, hltR⟩).mpr (fun ℓ ↦ (hmem ℓ).1)
        apply Fin.ext
        rw [BlackboardProtocol.leaf_speak_true _ _ _ _ _ htrue]
        have hv := congrArg Fin.val hr
        dsimp only at hv ⊢
        omega

/-- Conditioning a product distribution `pi μ` on a combinatorial rectangle `∀ ℓ, x ℓ ∈ A ℓ`
yields the product of the conditioned factor distributions `pi (fun ℓ ↦ (μ ℓ).filter (A ℓ) _)`. -/
theorem filter_pi_rectangle {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Finite (α i)]
    (μ : ∀ i, PMF (α i)) (A : ∀ i, Set (α i))
    (hA : ∃ x ∈ {x : ∀ i, α i | ∀ i, x i ∈ A i}, x ∈ (pi μ).support) :
    (pi μ).filter {x | ∀ i, x i ∈ A i} hA =
      pi (fun i ↦ (μ i).filter (A i) (by
        obtain ⟨x, hxA, hxS⟩ := hA
        exact ⟨x i, hxA i, (mem_support_pi_iff μ x).mp hxS i⟩)) := by
  classical
  let _ (i : ι) : Fintype (α i) := Fintype.ofFinite (α i)
  have hAi : ∀ i, ∃ a ∈ A i, a ∈ (μ i).support := by
    obtain ⟨x, hxA, hxS⟩ := hA
    exact fun i ↦ ⟨x i, hxA i, (mem_support_pi_iff μ x).mp hxS i⟩
  have hmeas_prod :
      ((pi μ).toOuterMeasure {x | ∀ i, x i ∈ A i}).toReal =
        ∏ i : ι, ((μ i).toOuterMeasure (A i)).toReal := by
    rw [toOuterMeasure_apply_toReal]
    simp_rw [toOuterMeasure_apply_toReal]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : ∀ i, x i ∈ A i
    · have hmem : x ∈ {x | ∀ i, x i ∈ A i} := hx
      rw [ite_eq_left hmem, pi_apply, ENNReal.toReal_prod]
      symm
      exact Finset.prod_congr rfl fun i _ ↦ ite_eq_left (hx i)
    · have hmem : x ∉ {x | ∀ i, x i ∈ A i} := hx
      rw [ite_eq_right hmem]
      push Not at hx
      obtain ⟨i₀, hi₀⟩ := hx
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right hi₀)
  ext x
  rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  rw [filter_apply_toReal, pi_apply, ENNReal.toReal_prod]
  by_cases hx : ∀ i, x i ∈ A i
  · have hmem : x ∈ {x | ∀ i, x i ∈ A i} := hx
    rw [ite_eq_left hmem, pi_apply, ENNReal.toReal_prod, hmeas_prod, ← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [filter_apply_toReal, ite_eq_left (hx i)]
  · have hmem : x ∉ {x | ∀ i, x i ∈ A i} := hx
    rw [ite_eq_right hmem]
    push Not at hx
    obtain ⟨i₀, hi₀⟩ := hx
    have hz : (((μ i₀).filter (A i₀) (hAi i₀)) (x i₀)).toReal = 0 := by
      rw [filter_apply_toReal, ite_eq_right hi₀]
    symm
    rw [pi_apply, ENNReal.toReal_prod]
    exact Finset.prod_eq_zero
      (f := fun i ↦ (((μ i).filter (A i) (hAi i)) (x i)).toReal) (Finset.mem_univ i₀) hz

/-- Conditioning a product distribution `pi μ` on a leaf `P.leaf x = τ` of a deterministic
blackboard protocol yields a product distribution over the players. -/
theorem conditionalSnd_leaf_pi_eq_pi {k : ℕ} {X : Fin k → Type*} [∀ ℓ, Finite (X ℓ)] {Z : Type*}
    (P : BlackboardProtocol X Z) (μ : ∀ ℓ, PMF (X ℓ)) (τ : Fin P.leafCount)
    (hτ : τ ∈ ((pi μ).map P.leaf).support) :
    ∃ ν : ∀ ℓ, PMF (X ℓ),
      conditionalSnd ((pi μ).map fun x ↦ (P.leaf x, x)) τ = pi ν := by
  classical
  have hrect : ∃ x ∈ {x : ∀ ℓ, X ℓ | ∀ ℓ, x ℓ ∈ P.rectSlice τ ℓ}, x ∈ (pi μ).support := by
    rw [PMF.support_map] at hτ
    obtain ⟨x, hx, rfl⟩ := hτ
    exact ⟨x, (P.leaf_eq_iff_mem_rectSlice (P.leaf x) x).mp rfl, hx⟩
  refine ⟨fun ℓ ↦ (μ ℓ).filter (P.rectSlice τ ℓ) (by
    obtain ⟨x, hxA, hxS⟩ := hrect
    exact ⟨x ℓ, hxA ℓ, (mem_support_pi_iff μ x).mp hxS ℓ⟩), ?_⟩
  rw [← filter_pi_rectangle μ (P.rectSlice τ) hrect]
  have hτ_ne : (pi μ).map P.leaf τ ≠ 0 := (PMF.mem_support_iff _ _).mp hτ
  have hmeas_eq : (pi μ).toOuterMeasure {x | ∀ ℓ, x ℓ ∈ P.rectSlice τ ℓ} =
      (pi μ).map P.leaf τ := by
    rw [toOuterMeasure_eq_tsum_mul_indicator, PMF.map_apply]
    refine tsum_congr fun x ↦ ?_
    by_cases hx : P.leaf x = τ
    · have hmem : x ∈ {x | ∀ ℓ, x ℓ ∈ P.rectSlice τ ℓ} :=
        (P.leaf_eq_iff_mem_rectSlice τ x).mp hx
      simp [hx, hmem]
    · have hmem : x ∉ {x | ∀ ℓ, x ℓ ∈ P.rectSlice τ ℓ} := by
        intro h
        exact hx ((P.leaf_eq_iff_mem_rectSlice τ x).mpr h)
      simp [Ne.symm hx, hmem]
  ext x
  rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  rw [conditionalSnd_map_prodMk_apply (pi μ) P.leaf hτ_ne x, filter_apply_toReal,
    ENNReal.toReal_div, hmeas_eq]
  by_cases hx : P.leaf x = τ
  · have hmem : x ∈ {x | ∀ ℓ, x ℓ ∈ P.rectSlice τ ℓ} :=
      (P.leaf_eq_iff_mem_rectSlice τ x).mp hx
    simp [hx, hmem]
  · have hmem : x ∉ {x | ∀ ℓ, x ℓ ∈ P.rectSlice τ ℓ} := by
      intro h
      exact hx ((P.leaf_eq_iff_mem_rectSlice τ x).mpr h)
    simp [hx, hmem]

/-! ### Convex-mixture KL bound and finite-prefix KL chain rule -/

/-- **Convex-mixture KL divergence bound**: if `Q = lam * P₁ + (1 - lam) * P₂` with
`lam ∈ (0, 1]` and `Q.support ⊆ μ.support`, then
`lam * D_nats(P₁ || μ) ≤ D_nats(Q || μ) + ln 2`. -/
theorem mul_klDivNats_le_of_convex {α : Type*} [Fintype α] {Q P₁ P₂ μ : PMF α}
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hQ : Q.support ⊆ μ.support)
    (hconv : ∀ a : α, (Q a).toReal = lam * (P₁ a).toReal + (1 - lam) * (P₂ a).toReal) :
    lam * klDivNats P₁ μ ≤ klDivNats Q μ + Real.log 2 := by
  have h1lam : 0 ≤ 1 - lam := sub_nonneg.mpr hlam1
  have hsupp₁ : P₁.support ⊆ μ.support := by
    intro a ha
    have hP1 : 0 < (P₁ a).toReal :=
      ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp ha) (PMF.apply_ne_top _ _)
    have hQa : 0 < (Q a).toReal := by
      rw [hconv a]
      have hP2 : 0 ≤ (1 - lam) * (P₂ a).toReal := mul_nonneg h1lam ENNReal.toReal_nonneg
      nlinarith
    exact hQ ((PMF.mem_support_iff _ _).mpr (fun hz ↦ by simp [hz] at hQa))
  have hpt : ∀ a : α,
      lam * (P₁ a).toReal * Real.log (lam * (P₁ a).toReal / (μ a).toReal) +
        (1 - lam) * (P₂ a).toReal * Real.log ((1 - lam) * (P₂ a).toReal / (μ a).toReal) ≤
        (Q a).toReal * Real.log ((Q a).toReal / (μ a).toReal) := by
    intro a
    set x := lam * (P₁ a).toReal
    set y := (1 - lam) * (P₂ a).toReal
    have hx : 0 ≤ x := mul_nonneg hlam0.le ENNReal.toReal_nonneg
    have hy : 0 ≤ y := mul_nonneg h1lam ENNReal.toReal_nonneg
    have hxy : (Q a).toReal = x + y := hconv a
    rw [hxy]
    by_cases hμ : (μ a).toReal = 0
    · have hQa0 : (Q a).toReal = 0 := by
        by_contra hne
        have hmem : a ∈ Q.support :=
          (PMF.mem_support_iff _ _).mpr fun hz ↦ hne (by simp [hz])
        have hμne := (PMF.mem_support_iff _ _).mp (hQ hmem)
        exact ENNReal.toReal_ne_zero.mpr ⟨hμne, PMF.apply_ne_top _ _⟩ hμ
      have hx0 : x = 0 := by linarith
      have hy0 : y = 0 := by linarith
      simp [hx0, hy0]
    · have hμpos : 0 < (μ a).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hμ)
      have hterm : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
          u * Real.log (u / (μ a).toReal) ≤ u * Real.log ((u + v) / (μ a).toReal) := by
        intro u v hu hv
        rcases eq_or_lt_of_le hu with rfl | hupos
        · simp
        · exact mul_le_mul_of_nonneg_left
            (Real.log_le_log (div_pos hupos hμpos)
              (div_le_div_of_nonneg_right (by linarith) hμpos.le))
            hupos.le
      have h1 := hterm x y hx hy
      have h2 := hterm y x hy hx
      rw [add_comm y x] at h2
      linarith
  have hsum_le := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) ↦ hpt a
  rw [Finset.sum_add_distrib] at hsum_le
  have hL1 :
      ∑ a : α, lam * (P₁ a).toReal * Real.log (lam * (P₁ a).toReal / (μ a).toReal) =
        lam * klDivNats P₁ μ + lam * Real.log lam := by
    unfold klDivNats
    have hsum1 : ∑ a : α, (P₁ a).toReal = 1 := sum_toReal P₁
    calc
      ∑ a : α, lam * (P₁ a).toReal * Real.log (lam * (P₁ a).toReal / (μ a).toReal)
          = ∑ a : α, (lam * ((P₁ a).toReal * Real.log ((P₁ a).toReal / (μ a).toReal)) +
              (P₁ a).toReal * (lam * Real.log lam)) := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            by_cases hpa : (P₁ a).toReal = 0
            · simp [hpa]
            · have hmem : a ∈ P₁.support :=
                (PMF.mem_support_iff _ _).mpr fun hz ↦ hpa (by simp [hz])
              have hμne : (μ a).toReal ≠ 0 :=
                ENNReal.toReal_ne_zero.mpr
                  ⟨(PMF.mem_support_iff _ _).mp (hsupp₁ hmem), PMF.apply_ne_top _ _⟩
              rw [mul_div_assoc, Real.log_mul hlam0.ne' (div_ne_zero hpa hμne)]
              ring
      _ = lam * ∑ a : α, (P₁ a).toReal * Real.log ((P₁ a).toReal / (μ a).toReal) +
            (∑ a : α, (P₁ a).toReal) * (lam * Real.log lam) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      _ = _ := by rw [hsum1, one_mul]
  have hL2 :
      (1 - lam) * Real.log (1 - lam) ≤
        ∑ a : α, (1 - lam) * (P₂ a).toReal *
          Real.log ((1 - lam) * (P₂ a).toReal / (μ a).toReal) := by
    rcases eq_or_lt_of_le h1lam with h0 | h1pos
    · have hlam_eq : lam = 1 := by linarith
      simp [hlam_eq]
    · have hsupp₂ : P₂.support ⊆ μ.support := by
        intro a ha
        have hP2 : 0 < (P₂ a).toReal :=
          ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp ha) (PMF.apply_ne_top _ _)
        have hQa : 0 < (Q a).toReal := by
          rw [hconv a]
          have hP1 : 0 ≤ lam * (P₁ a).toReal := mul_nonneg hlam0.le ENNReal.toReal_nonneg
          nlinarith
        exact hQ ((PMF.mem_support_iff _ _).mpr (fun hz ↦ by simp [hz] at hQa))
      have hsum2 : ∑ a : α, (P₂ a).toReal = 1 := sum_toReal P₂
      have hL2_sum :
          ∑ a : α, (1 - lam) * (P₂ a).toReal *
              Real.log ((1 - lam) * (P₂ a).toReal / (μ a).toReal) =
            (1 - lam) * klDivNats P₂ μ + (1 - lam) * Real.log (1 - lam) := by
        unfold klDivNats
        calc
          _ = ∑ a : α,
                ((1 - lam) * ((P₂ a).toReal * Real.log ((P₂ a).toReal / (μ a).toReal)) +
                  (P₂ a).toReal * ((1 - lam) * Real.log (1 - lam))) := by
                refine Finset.sum_congr rfl fun a _ ↦ ?_
                by_cases hpa : (P₂ a).toReal = 0
                · simp [hpa]
                · have hmem : a ∈ P₂.support :=
                    (PMF.mem_support_iff _ _).mpr fun hz ↦ hpa (by simp [hz])
                  have hμne : (μ a).toReal ≠ 0 :=
                    ENNReal.toReal_ne_zero.mpr
                      ⟨(PMF.mem_support_iff _ _).mp (hsupp₂ hmem), PMF.apply_ne_top _ _⟩
                  rw [mul_div_assoc, Real.log_mul h1pos.ne' (div_ne_zero hpa hμne)]
                  ring
          _ = (1 - lam) * ∑ a : α, (P₂ a).toReal * Real.log ((P₂ a).toReal / (μ a).toReal) +
                (∑ a : α, (P₂ a).toReal) * ((1 - lam) * Real.log (1 - lam)) := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
          _ = _ := by rw [hsum2, one_mul]
      rw [hL2_sum]
      have hnn := mul_nonneg h1lam (klDivNats_nonneg hsupp₂)
      linarith
  have hent : -(lam * Real.log lam + (1 - lam) * Real.log (1 - lam)) ≤ Real.log 2 := by
    have h1 := binaryEntropyBits_le_one ⟨hlam0.le, hlam1⟩
    unfold binaryEntropyBits at h1
    rw [div_le_one (Real.log_pos one_lt_two)] at h1
    simp only [Real.negMulLog] at h1
    linarith
  change _ ≤ klDivNats Q μ at hsum_le
  linarith

/-- Prefix projection `Fin m → Bool` onto `Fin i → Bool` for `i ≤ m`. -/
@[expose] def prefixVec {m : ℕ} (i : Fin (m + 1)) (x : Fin m → Bool) : Fin i.val → Bool :=
  fun r ↦ x ⟨r.val, lt_of_lt_of_le r.isLt (Nat.lt_succ_iff.mp i.isLt)⟩

theorem prefixVec_apply {m : ℕ} (i : Fin (m + 1)) (x : Fin m → Bool) (r : Fin i.val) :
    prefixVec i x r = x ⟨r.val, lt_of_lt_of_le r.isLt (Nat.lt_succ_iff.mp i.isLt)⟩ := by rfl

/-- **Finite-prefix KL chain rule** relative to a product distribution `pi ν` on `Fin m → Bool`:
`D_nats(P || pi ν) = ∑ i : Fin m, E_{y_{<i}}[D_nats(P(X_i | X_{<i} = y_{<i}) || ν i)]`. -/
theorem klDivNats_pi_chain_rule {m : ℕ} (P : PMF (Fin m → Bool)) (ν : Fin m → PMF Bool)
    (hsupp : P.support ⊆ (pi ν).support) :
    klDivNats P (pi ν) =
      ∑ i : Fin m,
        ∑ y : Fin i.val → Bool,
          ((P.map (prefixVec i.castSucc)) y).toReal *
            klDivNats (conditionalSnd (P.map fun x ↦ (prefixVec i.castSucc x, x i)) y) (ν i) := by
  induction m with
  | zero =>
    have hP : P = pi ν := by
      ext x
      have h1 : P x = 1 := by
        have hs := P.tsum_coe
        rw [tsum_fintype, Fintype.sum_subsingleton _ x] at hs
        exact hs
      have h2 : pi ν x = 1 := by
        have hs := (pi ν).tsum_coe
        rw [tsum_fintype, Fintype.sum_subsingleton _ x] at hs
        exact hs
      rw [h1, h2]
    rw [hP]
    simp [klDivNats]
  | succ m ih =>
    let init : (Fin (m + 1) → Bool) → (Fin m → Bool) := fun x i ↦ x i.castSucc
    let last : (Fin (m + 1) → Bool) → Bool := fun x ↦ x (Fin.last m)
    let P_init : PMF (Fin m → Bool) := P.map init
    let ν_init : Fin m → PMF Bool := fun i ↦ ν i.castSucc
    have hsupp_init : P_init.support ⊆ (pi ν_init).support := by
      intro y hy
      rw [PMF.support_map] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      rw [mem_support_pi_iff]
      intro i
      exact (mem_support_pi_iff ν x).mp (hsupp hx) i.castSucc
    -- Split `klDivNats P (pi ν)` into the first `m` coordinates plus the last coordinate.
    let joint : PMF ((Fin m → Bool) × Bool) := P.map fun x ↦ (init x, last x)
    have hfst : joint.map Prod.fst = P_init := by
      simp [joint, P_init, PMF.map_comp, Function.comp_def]
    have hsplit :
        klDivNats P (pi ν) =
          klDivNats P_init (pi ν_init) +
            ∑ y : Fin m → Bool, (P_init y).toReal *
              klDivNats (conditionalSnd joint y) (ν (Fin.last m)) := by
      let e : (Fin (m + 1) → Bool) ≃ (Fin m → Bool) × Bool :=
        { toFun := fun x ↦ (init x, last x)
          invFun := fun p ↦ Fin.snoc p.1 p.2
          left_inv := fun x ↦ by
            funext j
            refine Fin.lastCases ?_ (fun i ↦ ?_) j
            · simp [last]
            · simp [init]
          right_inv := fun ⟨y, b⟩ ↦ by
            ext i
            · simp [init]
            · simp [last] }
      have hjoint_eq : ∀ x : Fin (m + 1) → Bool, joint (init x, last x) = P x := by
        intro x
        change (P.map e) (e x) = P x
        rw [PMF.map_apply, tsum_eq_single x]
        · simp
        · intro y hy
          simp [e.injective.ne hy.symm]
      have hpi_eq : ∀ x : Fin (m + 1) → Bool,
          (pi ν x).toReal = (pi ν_init (init x)).toReal * (ν (Fin.last m) (last x)).toReal := by
        intro x
        rw [pi_apply, pi_apply, Fin.prod_univ_castSucc, ENNReal.toReal_mul]
      have hRHS_init :
          klDivNats P_init (pi ν_init) =
            ∑ x : Fin (m + 1) → Bool,
              (P x).toReal * Real.log ((P_init (init x)).toReal / (pi ν_init (init x)).toReal) := by
        unfold klDivNats
        exact sum_map_mul P init
          (fun y ↦ Real.log ((P_init y).toReal / (pi ν_init y).toReal))
      have hRHS_last :
          ∑ y : Fin m → Bool, (P_init y).toReal *
              klDivNats (conditionalSnd joint y) (ν (Fin.last m)) =
            ∑ x : Fin (m + 1) → Bool,
              (P x).toReal *
                Real.log ((conditionalSnd joint (init x) (last x)).toReal /
                  (ν (Fin.last m) (last x)).toReal) := by
        unfold klDivNats
        simp_rw [Finset.mul_sum, ← mul_assoc, ← ENNReal.toReal_mul]
        rw [← Fintype.sum_prod_type']
        have hstep :
            ∑ p : (Fin m → Bool) × Bool,
                (P_init p.1 * conditionalSnd joint p.1 p.2).toReal *
                  Real.log ((conditionalSnd joint p.1 p.2).toReal /
                    (ν (Fin.last m) p.2).toReal) =
              ∑ p : (Fin m → Bool) × Bool,
                (joint p).toReal *
                  Real.log ((conditionalSnd joint p.1 p.2).toReal /
                    (ν (Fin.last m) p.2).toReal) := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [← hfst, marginal_mul_conditionalSnd]
        rw [hstep]
        exact (Fintype.sum_equiv e _ _ fun x ↦ by
          simp only [e, Equiv.coe_fn_mk, hjoint_eq]).symm
      rw [hRHS_init, hRHS_last, ← Finset.sum_add_distrib]
      unfold klDivNats
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hPx : P x = 0
      · simp [hPx]
      · have hx_supp : x ∈ P.support := (PMF.mem_support_iff _ _).mpr hPx
        have hPx_ne : (P x).toReal ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hPx, PMF.apply_ne_top _ _⟩
        have hinit_supp : init x ∈ P_init.support := by
          rw [PMF.support_map]; exact ⟨x, hx_supp, rfl⟩
        have hPinit_ne : (P_init (init x)).toReal ≠ 0 :=
          ENNReal.toReal_ne_zero.mpr
            ⟨(PMF.mem_support_iff _ _).mp hinit_supp, PMF.apply_ne_top _ _⟩
        have hcond_eq :
            (P x).toReal =
              (P_init (init x)).toReal * (conditionalSnd joint (init x) (last x)).toReal := by
          rw [← ENNReal.toReal_mul, ← hfst, marginal_mul_conditionalSnd, hjoint_eq]
        have hcond_ne : (conditionalSnd joint (init x) (last x)).toReal ≠ 0 := by
          intro hz
          rw [hz, mul_zero] at hcond_eq
          exact hPx_ne hcond_eq
        have hν_init_ne : (pi ν_init (init x)).toReal ≠ 0 :=
          ENNReal.toReal_ne_zero.mpr
            ⟨(PMF.mem_support_iff _ _).mp (hsupp_init hinit_supp), PMF.apply_ne_top _ _⟩
        have hν_last_ne : (ν (Fin.last m) (last x)).toReal ≠ 0 :=
          ENNReal.toReal_ne_zero.mpr
            ⟨(PMF.mem_support_iff _ _).mp
              ((mem_support_pi_iff ν x).mp (hsupp hx_supp) (Fin.last m)),
              PMF.apply_ne_top _ _⟩
        rw [← mul_add]
        congr 1
        rw [hpi_eq, hcond_eq, mul_div_mul_comm,
          Real.log_mul (div_ne_zero hPinit_ne hν_init_ne) (div_ne_zero hcond_ne hν_last_ne)]
    rw [hsplit, ih P_init ν_init hsupp_init, Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hmap1 : P_init.map (prefixVec i.castSucc) = P.map (prefixVec i.castSucc.castSucc) := by
        simp only [P_init, PMF.map_comp]
        rfl
      have hmap2 : (P_init.map fun x ↦ (prefixVec i.castSucc x, x i)) =
          P.map fun x ↦ (prefixVec i.castSucc.castSucc x, x i.castSucc) := by
        simp only [P_init, PMF.map_comp]
        rfl
      rw [hmap1, hmap2]
      rfl

end Papers.lipics_icalp_2023_95

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ole Christensen, Marzieh Hasannasab,
   Friedrich Philipp, Diana Stoeva, "The mystery of Carleson frames", arXiv:2312.11978,
   https://arxiv.org/abs/2312.11978, DOI: https://doi.org/10.1016/j.acha.2024.101659. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2312_11978/README.md.
-/

public import Papers.arxiv_2312_11978.Defs

import PaperLib.Analysis.CoronaCauchyBeltrami.BlaschkeFactor

/-!
# Carleson Condition Properties and Square Counterexample

Formalization of Proposition `1406a` (`main.tex:718-730`) and
Example 2 (`main.tex:848-853`, second `\begin{ex}` in Section 2) from Christensen, Hasannasab,
Philipp, and Stoeva, *The mystery of Carleson frames* (`arXiv:2312.11978`).

## Main declarations

* `prop_1406a_i_of_ball`, `prop_1406a_i`: Hayman–Newman sufficiency of exponential radial
  separation `(1 - ‖Λ (k + 1)‖) / (1 - ‖Λ k‖) ≤ c < 1` for `carlesonCondition Λ`.
* `prop_1406a_ii`, `prop_1406a_ii_iff`, `prop_1406a_ii_pos`, `prop_1406a_ii_pos_iff`:
  necessity and equivalence of exponential radial separation for increasing nonnegative and positive
  sequences in `[0, 1)`.
* `prop_1406a_iii`: boundary accumulation `Filter.Tendsto (fun k : ℕ+ ↦ ‖Λ k‖) Filter.atTop (𝓝 1)`
  for sequences satisfying `carlesonCondition Λ`.
* `prop_1406a_iv`, `prop_1406a_iv_add`: tail stability of `carlesonCondition` for injective
  sequences in `Metric.ball (0 : ℂ) 1`.
* `prop_1406a`: bundled form of Proposition `1406a` parts (i)–(iv).
* `alternatingPrependSeq`, `example_two_carleson_not_sq`, `example_two_witness`: Example 2
  showing that `carlesonCondition Λ` does not imply `carlesonCondition (fun k ↦ Λ k ^ 2)`,
  together with a concrete non-vacuity witness.

All declarations live in `Papers.arxiv_2312_11978` and use only standard Lean axioms.
-/

public noncomputable section

namespace Papers.arxiv_2312_11978

open Filter Metric Set Topology

/-! ### 1. Proposition 1406a: Basic Properties of the Carleson Condition -/

section Proposition1406a

private lemma succPNat_add_one (k : ℕ) : (k + 1).succPNat = k.succPNat + 1 :=
  PNat.eq rfl

private lemma pnat_add_natPred_eq_succPNat (j : ℕ) (n : ℕ+) :
    (⟨(j.succPNat : ℕ) + ((n : ℕ) - 1), Nat.add_pos_left j.succPNat.pos _⟩ : ℕ+) =
      (j + ((n : ℕ) - 1)).succPNat :=
  PNat.eq (by simp only [PNat.mk_coe, Nat.succPNat_coe]; omega)

private lemma pnat_add_eq_add_sub_one (k m : ℕ+) :
    k + m = (⟨(k : ℕ) + (((m + 1 : ℕ+) : ℕ) - 1), Nat.add_pos_left k.pos _⟩ : ℕ+) :=
  PNat.eq (by rw [PNat.mk_coe, PNat.add_coe, PNat.add_coe, PNat.one_coe]; omega)

private lemma tendsto_natPred_atTop :
    Tendsto PNat.natPred atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦ ⟨b.succPNat, fun a ha ↦ by
    have hle : b + 1 ≤ (a : ℕ) := ha
    change b ≤ (a : ℕ) - 1
    omega⟩

/-- **Proposition 1406a (i) without injectivity hypothesis** (`main.tex:723-725`): if `Λ : ℕ+ →
ℂ` lies in `Metric.ball (0 : ℂ) 1` and satisfies
`(1 - ‖Λ (k + 1)‖) / (1 - ‖Λ k‖) ≤ c` for some `c ∈ Set.Ioo (0 : ℝ) 1`, then
`carlesonCondition Λ` holds. -/
theorem prop_1406a_i_of_ball {Λ : ℕ+ → ℂ}
    (hball : ∀ k : ℕ+, Λ k ∈ Metric.ball (0 : ℂ) 1) {c : ℝ}
    (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    (hsep : ∀ k : ℕ+, (1 - ‖Λ (k + 1)‖) / (1 - ‖Λ k‖) ≤ c) :
    carlesonCondition Λ := by
  rw [carlesonCondition_iff_nat]
  refine Complex.isUniformlySeparatedSeq_of_one_sub_norm_succ_div_le
    (fun k ↦ hball k.succPNat) hc fun k ↦ ?_
  rw [succPNat_add_one]
  exact hsep k.succPNat

/-- **Proposition 1406a (iv), shifted tail form** (`main.tex:728`): if `Λ : ℕ+ → ℂ` is an
injective sequence in `Metric.ball (0 : ℂ) 1` and some shifted tail `k ↦ Λ ⟨k + (n - 1), ...⟩`
satisfies `carlesonCondition`, then `Λ` itself satisfies `carlesonCondition`. -/
theorem prop_1406a_iv {Λ : ℕ+ → ℂ} (hball : ∀ k : ℕ+, Λ k ∈ Metric.ball (0 : ℂ) 1)
    (hinj : Function.Injective Λ)
    (htail : ∃ n : ℕ+, carlesonCondition
      (fun k : ℕ+ ↦ Λ ⟨(k : ℕ) + ((n : ℕ) - 1), Nat.add_pos_left k.pos _⟩)) :
    carlesonCondition Λ := by
  obtain ⟨n, htail_n⟩ := htail
  rw [carlesonCondition_iff_nat] at htail_n ⊢
  have heq_tail :
      (fun j : ℕ ↦ Λ ⟨(j.succPNat : ℕ) + ((n : ℕ) - 1), Nat.add_pos_left j.succPNat.pos _⟩) =
        fun j : ℕ ↦ Λ (j + ((n : ℕ) - 1)).succPNat :=
    funext fun j ↦ congrArg Λ (pnat_add_natPred_eq_succPNat j n)
  rw [heq_tail] at htail_n
  have hball_nat : ∀ j : ℕ, Λ j.succPNat ∈ Metric.ball (0 : ℂ) 1 := fun j ↦ hball j.succPNat
  have hinj_nat : Function.Injective (fun j : ℕ ↦ Λ j.succPNat) :=
    hinj.comp Equiv.pnatEquivNat.symm.injective
  exact Complex.IsUniformlySeparatedSeq.of_nat_add hball_nat hinj_nat htail_n

/-- **Proposition 1406a (iv), additive tail form** (`main.tex:728`): if `Λ : ℕ+ → ℂ` is an
injective sequence in `Metric.ball (0 : ℂ) 1` and `k ↦ Λ (k + m)` satisfies `carlesonCondition`
for some `m : ℕ+`, then `carlesonCondition Λ` holds. -/
theorem prop_1406a_iv_add {Λ : ℕ+ → ℂ} (hball : ∀ k : ℕ+, Λ k ∈ Metric.ball (0 : ℂ) 1)
    (hinj : Function.Injective Λ) {m : ℕ+}
    (htail : carlesonCondition (fun k : ℕ+ ↦ Λ (k + m))) :
    carlesonCondition Λ := by
  refine prop_1406a_iv hball hinj ⟨m + 1, ?_⟩
  simpa only [← pnat_add_eq_add_sub_one] using htail

/-- **Proposition 1406a (i)** (`main.tex:718-725`): if `Λ : ℕ+ → ℂ` is an
injective sequence in `Metric.ball (0 : ℂ) 1` satisfying `(1 - ‖Λ (k + 1)‖) / (1 - ‖Λ k‖) ≤ c`
for some `c ∈ Set.Ioo (0 : ℝ) 1`, then `carlesonCondition Λ` holds. -/
theorem prop_1406a_i {Λ : ℕ+ → ℂ} (hball : ∀ k : ℕ+, Λ k ∈ Metric.ball (0 : ℂ) 1)
    (hinj : Function.Injective Λ) {c : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    (hsep : ∀ k : ℕ+, (1 - ‖Λ (k + 1)‖) / (1 - ‖Λ k‖) ≤ c) :
    carlesonCondition Λ :=
  prop_1406a_iv_add hball hinj (m := 1)
    (prop_1406a_i_of_ball (fun k ↦ hball (k + 1)) hc (fun k ↦ hsep (k + 1)))

/-- **Proposition 1406a (ii), necessity for nonnegative strictly increasing sequences**
(`main.tex:726`): if `r : ℕ+ → ℝ` is strictly increasing with `0 ≤ r k < 1` and
`k ↦ (r k : ℂ)` satisfies `carlesonCondition`, then there exists `c ∈ Set.Ioo (0 : ℝ) 1` with
`(1 - r (k + 1)) / (1 - r k) ≤ c` for all `k : ℕ+`. -/
theorem prop_1406a_ii {r : ℕ+ → ℝ} (hr_nn : ∀ k : ℕ+, 0 ≤ r k)
    (hr_lt : ∀ k : ℕ+, r k < 1) (hmono : StrictMono r)
    (hsep : carlesonCondition (fun k : ℕ+ ↦ (r k : ℂ))) :
    ∃ c ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ+, (1 - r (k + 1)) / (1 - r k) ≤ c := by
  let r0 : ℕ → ℝ := fun k ↦ r k.succPNat
  have hr0 : ∀ k : ℕ, r0 k ∈ Set.Ico (0 : ℝ) 1 := fun k ↦ ⟨hr_nn _, hr_lt _⟩
  have hmono0 : StrictMono r0 := fun i j hij ↦
    hmono (Subtype.coe_lt_coe.mp (Nat.succ_lt_succ hij))
  have hsep0 : Complex.IsUniformlySeparatedSeq (fun k : ℕ ↦ (r0 k : ℂ)) :=
    carlesonCondition_iff_nat.mp hsep
  obtain ⟨c, hc, hratio⟩ :=
    Complex.exists_one_sub_succ_div_le_of_strictMono_of_isUniformlySeparatedSeq hr0 hmono0 hsep0
  refine ⟨c, hc, fun k ↦ ?_⟩
  have hk := hratio k.natPred
  dsimp only [r0] at hk
  rwa [succPNat_add_one, PNat.succPNat_natPred] at hk

/-- **Proposition 1406a (ii), full equivalence for nonnegative strictly increasing sequences**
(`main.tex:726`): for `r : ℕ+ → ℝ` strictly increasing with `0 ≤ r k < 1`,
`carlesonCondition (fun k ↦ (r k : ℂ))` holds if and only if
`∃ c ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ+, (1 - r (k + 1)) / (1 - r k) ≤ c`. -/
theorem prop_1406a_ii_iff {r : ℕ+ → ℝ} (hr_nn : ∀ k : ℕ+, 0 ≤ r k)
    (hr_lt : ∀ k : ℕ+, r k < 1) (hmono : StrictMono r) :
    carlesonCondition (fun k : ℕ+ ↦ (r k : ℂ)) ↔
      ∃ c ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ+, (1 - r (k + 1)) / (1 - r k) ≤ c := by
  refine ⟨prop_1406a_ii hr_nn hr_lt hmono, ?_⟩
  rintro ⟨c, hc, hratio⟩
  have hball : ∀ k : ℕ+, (r k : ℂ) ∈ Metric.ball (0 : ℂ) 1 := fun k ↦ by
    rw [mem_ball_zero_iff, Complex.norm_of_nonneg (hr_nn k)]
    exact hr_lt k
  refine prop_1406a_i_of_ball hball hc fun k ↦ ?_
  simpa only [Complex.norm_of_nonneg (hr_nn k), Complex.norm_of_nonneg (hr_nn (k + 1))] using
    hratio k

/-- **Proposition 1406a (ii), positive strictly increasing specialization** (`main.tex:726`):
if `r : ℕ+ → ℝ` is strictly increasing with `0 < r k < 1` and `k ↦ (r k : ℂ)` satisfies
`carlesonCondition`, then `∃ c ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ+, (1 - r (k + 1)) / (1 - r k) ≤ c`. -/
theorem prop_1406a_ii_pos {r : ℕ+ → ℝ} (hr_pos : ∀ k : ℕ+, 0 < r k)
    (hr_lt : ∀ k : ℕ+, r k < 1) (hmono : StrictMono r)
    (hsep : carlesonCondition (fun k : ℕ+ ↦ (r k : ℂ))) :
    ∃ c ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ+, (1 - r (k + 1)) / (1 - r k) ≤ c :=
  prop_1406a_ii (fun k ↦ (hr_pos k).le) hr_lt hmono hsep

/-- **Proposition 1406a (ii), full equivalence for positive strictly increasing sequences**
(`main.tex:726`). -/
theorem prop_1406a_ii_pos_iff {r : ℕ+ → ℝ} (hr_pos : ∀ k : ℕ+, 0 < r k)
    (hr_lt : ∀ k : ℕ+, r k < 1) (hmono : StrictMono r) :
    carlesonCondition (fun k : ℕ+ ↦ (r k : ℂ)) ↔
      ∃ c ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ+, (1 - r (k + 1)) / (1 - r k) ≤ c :=
  prop_1406a_ii_iff (fun k ↦ (hr_pos k).le) hr_lt hmono

/-- **Proposition 1406a (iii)** (`main.tex:727`): if `Λ : ℕ+ → ℂ` satisfies
`carlesonCondition Λ`, then `‖Λ k‖ → 1` as `k → ∞`. -/
theorem prop_1406a_iii {Λ : ℕ+ → ℂ} (hΛ : carlesonCondition Λ) :
    Filter.Tendsto (fun k : ℕ+ ↦ ‖Λ k‖) Filter.atTop (𝓝 1) := by
  have hnat : Tendsto (fun j : ℕ ↦ ‖Λ j.succPNat‖) atTop (𝓝 1) :=
    Complex.tendsto_norm_one_of_isUniformlySeparatedSeq (carlesonCondition_iff_nat.mp hΛ)
  exact (hnat.comp tendsto_natPred_atTop).congr fun k ↦ by
    simp only [Function.comp_apply, PNat.succPNat_natPred]

/-- **Proposition 1406a** (`main.tex:718-730`): bundled
statement collecting parts (i)–(iv) for a sequence `Λ : ℕ+ → ℂ` of distinct points in the open
unit disc `Metric.ball (0 : ℂ) 1`. -/
theorem prop_1406a {Λ : ℕ+ → ℂ} (hball : ∀ k : ℕ+, Λ k ∈ Metric.ball (0 : ℂ) 1)
    (hinj : Function.Injective Λ) :
    ((∃ c ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ+, (1 - ‖Λ (k + 1)‖) / (1 - ‖Λ k‖) ≤ c) →
        carlesonCondition Λ) ∧
      ((∃ r : ℕ+ → ℝ, (∀ k : ℕ+, 0 < r k) ∧ Monotone r ∧ ∀ k : ℕ+, Λ k = (r k : ℂ)) →
        carlesonCondition Λ →
          ∃ c ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ+, (1 - ‖Λ (k + 1)‖) / (1 - ‖Λ k‖) ≤ c) ∧
      (carlesonCondition Λ →
        Filter.Tendsto (fun k : ℕ+ ↦ ‖Λ k‖) Filter.atTop (𝓝 1)) ∧
      ((∃ n : ℕ+, carlesonCondition
          (fun k : ℕ+ ↦ Λ ⟨(k : ℕ) + ((n : ℕ) - 1), Nat.add_pos_left k.pos _⟩)) →
        carlesonCondition Λ) := by
  refine ⟨?_, ?_, prop_1406a_iii, prop_1406a_iv hball hinj⟩
  · rintro ⟨c, hc, hsep⟩
    exact prop_1406a_i hball hinj hc hsep
  · rintro ⟨r, hr_pos, hr_mono, hr_eq⟩ hΛ
    have hr_nn : ∀ k : ℕ+, 0 ≤ r k := fun k ↦ (hr_pos k).le
    have hr_lt : ∀ k : ℕ+, r k < 1 := fun k ↦ by
      have hk := mem_ball_zero_iff.mp (hball k)
      rwa [hr_eq k, Complex.norm_of_nonneg (hr_nn k)] at hk
    have hr_strict : StrictMono r := fun i j hij ↦
      lt_of_le_of_ne (hr_mono hij.le) fun heq ↦ hij.ne <| hinj <| by
        rw [hr_eq i, hr_eq j, heq]
    have hΛ_eq : (fun k : ℕ+ ↦ (r k : ℂ)) = Λ := funext fun k ↦ (hr_eq k).symm
    have hr_car : carlesonCondition (fun k : ℕ+ ↦ (r k : ℂ)) := by
      rwa [hΛ_eq]
    obtain ⟨c, hc, hratio⟩ := prop_1406a_ii hr_nn hr_lt hr_strict hr_car
    refine ⟨c, hc, fun k ↦ ?_⟩
    simpa only [hr_eq k, hr_eq (k + 1), Complex.norm_of_nonneg (hr_nn k),
      Complex.norm_of_nonneg (hr_nn (k + 1))] using hratio k

end Proposition1406a

/-! ### 2. Example 2: Carleson Condition Need Not Pass to Squares -/

section ExampleTwo

/-- The sequence `{q, -q, μ 1, μ 2, ...}` formed by prepending `q` and `-q` to `μ : ℕ+ → ℂ`
(Section 2, Example 2 of `main.tex:848-853`). -/
def alternatingPrependSeq (q : ℂ) (μ : ℕ+ → ℂ) (k : ℕ+) : ℂ :=
  if _ : (k : ℕ) = 1 then q
  else if _ : (k : ℕ) = 2 then -q
  else μ ⟨(k : ℕ) - 2, by have hk := k.pos; omega⟩

/-- Definitional equation for `alternatingPrependSeq`. -/
theorem alternatingPrependSeq_def (q : ℂ) (μ : ℕ+ → ℂ) :
    alternatingPrependSeq q μ = fun k : ℕ+ ↦
      if _ : (k : ℕ) = 1 then q
      else if _ : (k : ℕ) = 2 then -q
      else μ ⟨(k : ℕ) - 2, by have hk := k.pos; omega⟩ := by
  rfl

/-- First element of `alternatingPrependSeq q μ` is `q`. -/
@[simp]
theorem alternatingPrependSeq_one (q : ℂ) (μ : ℕ+ → ℂ) :
    alternatingPrependSeq q μ 1 = q := by
  rw [alternatingPrependSeq_def]
  simp

/-- Second element of `alternatingPrependSeq q μ` is `-q`. -/
@[simp]
theorem alternatingPrependSeq_two (q : ℂ) (μ : ℕ+ → ℂ) :
    alternatingPrependSeq q μ 2 = -q := by
  rw [alternatingPrependSeq_def]
  simp

private lemma coe_pnat_two : ((2 : ℕ+) : ℕ) = 2 := rfl

/-- Tail elements of `alternatingPrependSeq q μ` shift `μ` by `2`. -/
@[simp]
theorem alternatingPrependSeq_add_two (q : ℂ) (μ : ℕ+ → ℂ) (k : ℕ+) :
    alternatingPrependSeq q μ (k + 2) = μ k := by
  rw [alternatingPrependSeq_def]
  have hk1 : ((k + 2 : ℕ+) : ℕ) ≠ 1 := by
    rw [PNat.add_coe, coe_pnat_two]; have := k.pos; omega
  have hk2 : ((k + 2 : ℕ+) : ℕ) ≠ 2 := by
    rw [PNat.add_coe, coe_pnat_two]; have := k.pos; omega
  dsimp only
  split_ifs with h1
  · exact False.elim (hk1 h1)
  · exact congrArg μ (PNat.eq (by rw [PNat.mk_coe, PNat.add_coe, coe_pnat_two]; omega))

private lemma alternatingPrependSeq_injective {q : ℝ} (hq_pos : 0 < q) {μ : ℕ+ → ℂ}
    (hμ_inj : Function.Injective μ) (hne : ∀ k : ℕ+, μ k ≠ (q : ℂ) ∧ μ k ≠ -(q : ℂ)) :
    Function.Injective (alternatingPrependSeq (q : ℂ) μ) := by
  have hq_ne_neg : (q : ℂ) ≠ -(q : ℂ) := by
    intro h
    have hre := congrArg Complex.re h
    simp only [Complex.ofReal_re, Complex.neg_re] at hre
    linarith
  have hcases : ∀ k : ℕ+,
      k = 1 ∨ k = 2 ∨ ∃ j : ℕ+, k = j + 2 := fun k ↦ by
    have hk := k.pos
    rcases eq_or_ne (k : ℕ) 1 with h1 | h1
    · exact Or.inl (PNat.eq h1)
    · rcases eq_or_ne (k : ℕ) 2 with h2 | h2
      · exact Or.inr (Or.inl (PNat.eq h2))
      · let j : ℕ+ := ⟨(k : ℕ) - 2, by omega⟩
        refine Or.inr (Or.inr ⟨j, PNat.eq ?_⟩)
        rw [PNat.add_coe, coe_pnat_two]
        change (k : ℕ) = (k : ℕ) - 2 + 2
        omega
  intro a b hab
  rcases hcases a with rfl | rfl | ⟨ja, rfl⟩ <;> rcases hcases b with rfl | rfl | ⟨jb, rfl⟩
  · rfl
  · simp only [alternatingPrependSeq_one, alternatingPrependSeq_two] at hab
    exact False.elim (hq_ne_neg hab)
  · simp only [alternatingPrependSeq_one, alternatingPrependSeq_add_two] at hab
    exact False.elim ((hne jb).1 hab.symm)
  · simp only [alternatingPrependSeq_two, alternatingPrependSeq_one] at hab
    exact False.elim (hq_ne_neg hab.symm)
  · rfl
  · simp only [alternatingPrependSeq_two, alternatingPrependSeq_add_two] at hab
    exact False.elim ((hne jb).2 hab.symm)
  · simp only [alternatingPrependSeq_add_two, alternatingPrependSeq_one] at hab
    exact False.elim ((hne ja).1 hab)
  · simp only [alternatingPrependSeq_add_two, alternatingPrependSeq_two] at hab
    exact False.elim ((hne ja).2 hab)
  · simp only [alternatingPrependSeq_add_two] at hab
    exact congrArg (· + 2) (hμ_inj hab)

/-- **Section 2, Example 2** (`main.tex:848-853`): if `μ : ℕ+ → ℂ` satisfies
`carlesonCondition μ` and `q ∈ Set.Ioo (0 : ℝ) 1` avoids `μ` and `-μ` (`μ k ≠ q` and
`μ k ≠ -q` for all `k`), then `Λ := alternatingPrependSeq (q : ℂ) μ` satisfies
`carlesonCondition Λ`, whereas `k ↦ Λ k ^ 2` does not. -/
theorem example_two_carleson_not_sq {μ : ℕ+ → ℂ} (hμ : carlesonCondition μ) {q : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hne : ∀ k : ℕ+, μ k ≠ (q : ℂ) ∧ μ k ≠ -(q : ℂ)) :
    carlesonCondition (alternatingPrependSeq (q : ℂ) μ) ∧
      ¬ carlesonCondition (fun k : ℕ+ ↦ alternatingPrependSeq (q : ℂ) μ k ^ 2) := by
  have hμ_sep : Complex.IsUniformlySeparatedSeq μ :=
    carlesonCondition_iff_isUniformlySeparatedSeq.mp hμ
  have hμ_ball : ∀ k : ℕ+, μ k ∈ Metric.ball (0 : ℂ) 1 :=
    (carlesonCondition_def μ).mp hμ |>.1
  have hμ_inj : Function.Injective μ := hμ_sep.injective
  have hq_norm : ‖(q : ℂ)‖ < 1 := by
    rw [Complex.norm_of_nonneg hq.1.le]
    exact hq.2
  have hΛ_ball : ∀ k : ℕ+, alternatingPrependSeq (q : ℂ) μ k ∈ Metric.ball (0 : ℂ) 1 := by
    intro k
    rw [alternatingPrependSeq_def]
    dsimp only
    split_ifs with h1 h2
    · exact mem_ball_zero_iff.mpr hq_norm
    · rw [mem_ball_zero_iff, norm_neg]
      exact hq_norm
    · exact hμ_ball _
  have hΛ_inj : Function.Injective (alternatingPrependSeq (q : ℂ) μ) :=
    alternatingPrependSeq_injective hq.1 hμ_inj hne
  have htail : carlesonCondition (fun k : ℕ+ ↦ alternatingPrependSeq (q : ℂ) μ (k + 2)) := by
    have heq : (fun k : ℕ+ ↦ alternatingPrependSeq (q : ℂ) μ (k + 2)) = μ :=
      funext (alternatingPrependSeq_add_two (q : ℂ) μ)
    rwa [heq]
  refine ⟨prop_1406a_iv_add hΛ_ball hΛ_inj (m := 2) htail, ?_⟩
  intro hsq
  have hsq_sep :
      Complex.IsUniformlySeparatedSeq (fun k : ℕ+ ↦ alternatingPrependSeq (q : ℂ) μ k ^ 2) :=
    carlesonCondition_iff_isUniformlySeparatedSeq.mp hsq
  have heq12 :
      alternatingPrependSeq (q : ℂ) μ 1 ^ 2 = alternatingPrependSeq (q : ℂ) μ 2 ^ 2 := by
    simp only [alternatingPrependSeq_one, alternatingPrependSeq_two, neg_sq]
  have h12 : (1 : ℕ+) = 2 := hsq_sep.injective heq12
  exact absurd h12 (by decide)

/-- Non-vacuity witness for Example 2 (`main.tex:848-853`): taking `μ k = 1 - 2 ^ (-k)` and
`q = 1 / 3` satisfies all hypotheses of `example_two_carleson_not_sq`, yielding a concrete
sequence `Λ` with `carlesonCondition Λ` and `¬ carlesonCondition (fun k ↦ Λ k ^ 2)`. -/
theorem example_two_witness :
    let μ : ℕ+ → ℂ := fun k ↦ ((1 - (2 : ℝ) ^ (-(k : ℤ)) : ℝ) : ℂ)
    let q : ℝ := 1 / 3
    carlesonCondition μ ∧ q ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ k : ℕ+, μ k ≠ (q : ℂ) ∧ μ k ≠ -(q : ℂ)) ∧
      carlesonCondition (alternatingPrependSeq (q : ℂ) μ) ∧
      ¬ carlesonCondition (fun k : ℕ+ ↦ alternatingPrependSeq (q : ℂ) μ k ^ 2) := by
  intro μ q
  have hpow_pos : ∀ k : ℕ+, (0 : ℝ) < (2 : ℝ) ^ (-(k : ℤ)) := fun k ↦ by positivity
  have hpow_le_half : ∀ k : ℕ+, (2 : ℝ) ^ (-(k : ℤ)) ≤ 1 / 2 := fun k ↦ by
    rw [zpow_neg, zpow_natCast, inv_eq_one_div]
    refine one_div_le_one_div_of_le (by norm_num) ?_
    have hk1 : (1 : ℕ) ≤ (k : ℕ) := k.pos
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ (k : ℕ) := pow_le_pow_right₀ (by norm_num) hk1
  have hμ_ge_half : ∀ k : ℕ+, 1 / 2 ≤ 1 - (2 : ℝ) ^ (-(k : ℤ)) := fun k ↦ by
    linarith [hpow_le_half k]
  have hμ_lt_one : ∀ k : ℕ+, 1 - (2 : ℝ) ^ (-(k : ℤ)) < 1 := fun k ↦ by
    linarith [hpow_pos k]
  have hμ_nn : ∀ k : ℕ+, 0 ≤ 1 - (2 : ℝ) ^ (-(k : ℤ)) := fun k ↦ by
    linarith [hμ_ge_half k]
  have hμ_norm : ∀ k : ℕ+, ‖μ k‖ = 1 - (2 : ℝ) ^ (-(k : ℤ)) := fun k ↦
    Complex.norm_of_nonneg (hμ_nn k)
  have hμ_ball : ∀ k : ℕ+, μ k ∈ Metric.ball (0 : ℂ) 1 := fun k ↦ by
    rw [mem_ball_zero_iff, hμ_norm k]
    exact hμ_lt_one k
  have hratio : ∀ k : ℕ+, (1 - ‖μ (k + 1)‖) / (1 - ‖μ k‖) ≤ (1 / 2 : ℝ) := fun k ↦ by
    rw [hμ_norm (k + 1), hμ_norm k]
    simp only [sub_sub_cancel]
    have hcast : (((k + 1 : ℕ+) : ℕ) : ℤ) = (k : ℤ) + 1 := by
      rw [PNat.add_coe, PNat.one_coe, Nat.cast_add, Nat.cast_one]
    have hpow_step : (2 : ℝ) ^ (-(((k + 1 : ℕ+) : ℕ) : ℤ)) =
        (1 / 2 : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) := by
      rw [hcast, neg_add, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), mul_comm]
      norm_num
    rw [hpow_step, mul_div_cancel_right₀ _ (hpow_pos k).ne']
  have hμ_car : carlesonCondition μ :=
    prop_1406a_i_of_ball hμ_ball ⟨by norm_num, by norm_num⟩ hratio
  have hq : q ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hne : ∀ k : ℕ+, μ k ≠ (q : ℂ) ∧ μ k ≠ -(q : ℂ) := fun k ↦ by
    have hre : (μ k).re ≥ 1 / 2 := by
      dsimp only [μ]
      rw [Complex.ofReal_re]
      exact hμ_ge_half k
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h1 := congrArg Complex.re h
      simp only [Complex.ofReal_re] at h1
      dsimp only [q] at h1
      linarith
    · have h1 := congrArg Complex.re h
      simp only [Complex.neg_re, Complex.ofReal_re] at h1
      dsimp only [q] at h1
      linarith
  obtain ⟨hΛ_car, hΛ_not_sq⟩ := example_two_carleson_not_sq hμ_car hq hne
  exact ⟨hμ_car, hq, hne, hΛ_car, hΛ_not_sq⟩

end ExampleTwo

end Papers.arxiv_2312_11978

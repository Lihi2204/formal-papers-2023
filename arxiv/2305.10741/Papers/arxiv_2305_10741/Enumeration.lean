module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishna Gopal Benerjee, Adrish Banerjee,
   "Bounds on Size of Homopolymer Free Codes", arXiv:2305.10741 (v1),
   https://arxiv.org/abs/2305.10741. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2305_10741/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2305_10741.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases

/-!
# Enumeration of HF Sequences, Asymptotic Code Rate, and Sphere Recurrences

This module formalizes Section 3.1, the first half of Section 3.2, and Definition `Chr Sq def`
from `arXiv:2305.10741v1`:
1. **HF sequence enumeration**: Lemma 3.1 (`size C lemma`, `card_hfWords`) showing
   `|(hfWords n α)| = q * (q - 1) ^ (n - 1)` for `1 ≤ n`, plus `hfWords_nonempty`.
2. **Asymptotic code rate**: Remark 3.1 (`code rate remark`), proving the asymptotic rate limit
   `log_q (q - 1)`, the upper bound on the asymptotic code rate of any family of HF codes, and the
   large-alphabet limit `1`.
3. **Ending-symbol sphere recurrences**: Proposition 3.1 (`Initial Conditions 1 1`), Lemma 3.2
   (`S1 lemma`, `hfSphereEndCard_one_step`), and Lemma 3.3 (`Sr lemma`, `hfSphereEndCard_step`).
4. **Characteristic sequences of type `ℓ`**: Definition `Chr Sq def` (`tau`, `charSeq`) and the
   length-7 worked example (`example_charSeq_seven`).

## Main declarations
* `card_hfWords_succ`, `card_hfWords`, `hfWords_nonempty`.
* `tendsto_rate_hfWords`, `hfCode_rate_le`, `hfCode_asymp_rate_le`,
  `tendsto_logb_sub_one_atTop`, `tendsto_rate_hfWords_joint`.
* `prefixWord`, `hfSphereEndCard_one`, `hfSphereEndCard_one_step`, `hfSphereEndCard_step`.
* `tau`, `tau_eq_ite`, `tau_eq_zero_of_lt`, `tau_le_one`, `charSeq`, `example_charSeq_seven`.

## Source correspondence
* `Arxiv.tex` (`arXiv:2305.10741v1`):
  * Lemma `\label{size C lemma}` (lines 199–207): `card_hfWords_succ`, `card_hfWords`.
  * Remark `\label{code rate remark}` (lines 208–214): `tendsto_rate_hfWords`,
    `hfCode_rate_le`, `hfCode_asymp_rate_le`, `tendsto_logb_sub_one_atTop`,
    `tendsto_rate_hfWords_joint`.
  * Proposition `\label{Initial Conditions 1 1}` (lines 227–236): `hfSphereEndCard_one`.
  * Lemma `\label{S1 lemma}` (lines 237–274): `hfSphereEndCard_one_step`.
  * Lemma `\label{Sr lemma}` (lines 275–296): `hfSphereEndCard_step`.
  * Definition `\label{Chr Sq def}` & example (lines 301–312): `tau`, `charSeq`,
    `example_charSeq_seven`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2305_10741

open Finset Filter Function
open scoped Topology

/-! ### Prefix and snoc lemmas for Hamming distance -/

section WordHelpers

/-- Hamming distance behaves additively under `Fin.snoc`. -/
theorem hammingDist_snoc {n : ℕ} {α : Type*} [DecidableEq α]
    (x y : Fin n → α) (a b : α) :
    hammingDist (Fin.snoc (α := fun _ ↦ α) x a) (Fin.snoc (α := fun _ ↦ α) y b) =
      hammingDist x y + if a = b then 0 else 1 := by
  simp only [hammingDist, Finset.card_filter]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  by_cases hab : a = b <;> simp [hab]

/-- Splitting `hammingDist x y` on `Fin (n + 1) → α` into `Fin.init` and `Fin.last n`. -/
theorem hammingDist_eq_init_add {n : ℕ} {α : Type*} [DecidableEq α]
    (x y : Fin (n + 1) → α) :
    hammingDist x y =
      hammingDist (Fin.init x) (Fin.init y) +
        if x (Fin.last n) = y (Fin.last n) then 0 else 1 := by
  conv_lhs => rw [← Fin.snoc_init_self x, ← Fin.snoc_init_self y]
  exact hammingDist_snoc (Fin.init x) (Fin.init y) (x (Fin.last n)) (y (Fin.last n))

/-- The length-`t` prefix `\mathbf{a}(t) = a_1 \dots a_t` of a sequence `a : Fin m → α`. -/
def prefixWord {m : ℕ} {α : Type*} (a : Fin m → α) (t : ℕ) (ht : t ≤ m) : Fin t → α :=
  fun i ↦ a ⟨i.1, Nat.lt_of_lt_of_le i.2 ht⟩

@[simp]
theorem prefixWord_apply {m : ℕ} {α : Type*} (a : Fin m → α) (t : ℕ) (ht : t ≤ m) (i : Fin t) :
    prefixWord a t ht i = a ⟨i.1, Nat.lt_of_lt_of_le i.2 ht⟩ := by rfl

/-- Any prefix of an HF sequence is again an HF sequence. -/
theorem IsHFSeq.prefixWord {m : ℕ} {α : Type*} {a : Fin m → α} (ha : IsHFSeq a)
    (t : ℕ) (ht : t ≤ m) : IsHFSeq (Papers.arxiv_2305_10741.prefixWord a t ht) := by
  rw [isHFSeq_iff]
  intro i hi
  simp only [prefixWord_apply]
  exact ha.ne_succ (Nat.lt_of_lt_of_le hi ht)

/-- For `m = n + 1`, `prefixWord a n (Nat.le_succ n)` coincides definitionally with `Fin.init a`. -/
theorem prefixWord_eq_init {n : ℕ} {α : Type*} (a : Fin (n + 1) → α) :
    prefixWord a n (Nat.le_succ n) = Fin.init a := by
  rfl

end WordHelpers

/-! ### Lemma 3.1: Enumeration of HF sequences -/

section Enumeration

private theorem snoc_inj_left {n : ℕ} {α : Type*} (z : Fin (n + 1) → α) :
    Function.Injective (Fin.snoc (α := fun _ ↦ α) z) := by
  intro b₁ b₂ h
  have hlast := congrFun h (Fin.last (n + 1))
  simpa only [Fin.snoc_last] using hlast

/-- For any `n : ℕ`, the set `hfWords (n + 1) α` of HF sequences of length `n + 1` has cardinality
`q * (q - 1) ^ n` where `q = Fintype.card α`. -/
theorem card_hfWords_succ (n : ℕ) (α : Type*) [Fintype α] [DecidableEq α] :
    (hfWords (n + 1) α).card = Fintype.card α * (Fintype.card α - 1) ^ n := by
  induction n with
  | zero =>
    rw [card_hfWords_one, pow_zero, mul_one]
  | succ n ih =>
    have hdecomp : hfWords (n + 2) α =
        (hfWords (n + 1) α).biUnion fun z ↦
          (Finset.univ.erase (z (Fin.last n))).image (Fin.snoc (α := fun _ ↦ α) z) := by
      ext w
      rw [mem_hfWords, Finset.mem_biUnion]
      constructor
      · intro hw
        refine ⟨Fin.init w, mem_hfWords.mpr hw.init, Finset.mem_image.mpr ?_⟩
        refine ⟨w (Fin.last (n + 1)), Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩,
          Fin.snoc_init_self w⟩
        have hsnoc : IsHFSeq (Fin.snoc (Fin.init w) (w (Fin.last (n + 1)))) := by
          simpa only [Fin.snoc_init_self] using hw
        exact ((isHFSeq_snoc_iff (Fin.init w) (w (Fin.last (n + 1)))).mp hsnoc).2.symm
      · rintro ⟨z, hz, hw⟩
        rcases Finset.mem_image.mp hw with ⟨b, hb, rfl⟩
        rw [isHFSeq_snoc_iff]
        exact ⟨mem_hfWords.mp hz, (Finset.mem_erase.mp hb).1.symm⟩
    have hdisj : (hfWords (n + 1) α : Set (Fin (n + 1) → α)).PairwiseDisjoint
        (fun z ↦ (Finset.univ.erase (z (Fin.last n))).image (Fin.snoc (α := fun _ ↦ α) z)) := by
      intro z₁ _ z₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      rintro w hw₁ hw₂
      rcases Finset.mem_image.mp hw₁ with ⟨b₁, _, rfl⟩
      rcases Finset.mem_image.mp hw₂ with ⟨b₂, _, heq⟩
      have hinit : Fin.init (Fin.snoc z₁ b₁ : Fin (n + 2) → α) =
          Fin.init (Fin.snoc z₂ b₂ : Fin (n + 2) → α) := congrArg Fin.init heq.symm
      simp only [Fin.init_snoc] at hinit
      exact hne hinit
    rw [hdecomp, Finset.card_biUnion hdisj]
    have hterm : ∀ z ∈ hfWords (n + 1) α,
        ((Finset.univ.erase (z (Fin.last n))).image (Fin.snoc (α := fun _ ↦ α) z)).card =
          Fintype.card α - 1 := by
      intro z _
      rw [Finset.card_image_of_injective _ (snoc_inj_left z),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, ih, pow_succ, mul_assoc]

/-- For any `1 ≤ n`, the number of HF sequences of length `n` over an alphabet `α` of size
`q = Fintype.card α` is `q * (q - 1) ^ (n - 1)`. -/
theorem card_hfWords {n : ℕ} (hn : 1 ≤ n) (α : Type*) [Fintype α] [DecidableEq α] :
    (hfWords n α).card = Fintype.card α * (Fintype.card α - 1) ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa using card_hfWords_succ m α

/-- Whenever `2 ≤ Fintype.card α`, `hfWords n α` is nonempty for every length `n`. -/
theorem hfWords_nonempty {n : ℕ} (α : Type*) [Fintype α] [DecidableEq α]
    (hq : 2 ≤ Fintype.card α) : (hfWords n α).Nonempty := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Finset.card_pos.mp (by rw [card_hfWords_zero]; omega)
  · rw [Finset.card_pos.symm, card_hfWords hn α]
    exact Nat.mul_pos (by omega) (pow_pos (by omega) _)

/-- For `n ≤ 1` and any nonempty alphabet `α`, `hfWords n α` is nonempty. -/
theorem hfWords_nonempty_of_le_one {n : ℕ} (hn : n ≤ 1) (α : Type*) [Fintype α] [DecidableEq α]
    [Nonempty α] : (hfWords n α).Nonempty := by
  interval_cases n
  · exact Finset.card_pos.mp (by rw [card_hfWords_zero]; omega)
  · exact Finset.card_pos.mp (by rw [card_hfWords_one]; exact Fintype.card_pos)

end Enumeration

/-! ### Remark 3.1: Asymptotic code rate -/

section CodeRate

/-- Exact algebraic identity for `log_q (q * (q - 1)^(n - 1)) / n` when `1 ≤ n` and `2 ≤ q`. -/
theorem rate_formula_eq {n q : ℕ} (hn : 1 ≤ n) (hq : 2 ≤ q) :
    (1 / (n : ℝ)) * Real.logb (q : ℝ) ((q : ℝ) * ((q : ℝ) - 1) ^ (n - 1)) =
      (1 : ℝ) / n + ((n : ℝ) - 1) / n * Real.logb (q : ℝ) ((q : ℝ) - 1) := by
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hq0 : (q : ℝ) ≠ 0 := by linarith
  have hqm1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hpow_ne : ((q : ℝ) - 1) ^ (n - 1) ≠ 0 := pow_ne_zero _ hqm1_pos.ne'
  rw [Real.logb_mul hq0 hpow_ne, Real.logb_self_eq_one hq1, Real.logb_pow]
  have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
  rw [hn1]
  ring

/-- Exact algebraic formula for the finite-length HF space rate `(1 / n) * log_q |hfWords n α|`. -/
theorem rate_hfWords_eq {n : ℕ} (hn : 1 ≤ n) (α : Type*) [Fintype α] [DecidableEq α]
    (hq : 2 ≤ Fintype.card α) :
    (1 / (n : ℝ)) * Real.logb (Fintype.card α) ((hfWords n α).card : ℝ) =
      (1 : ℝ) / n + ((n : ℝ) - 1) / n *
        Real.logb (Fintype.card α) ((Fintype.card α : ℝ) - 1) := by
  rw [card_hfWords hn α]
  push_cast [show 1 ≤ Fintype.card α by omega]
  exact rate_formula_eq hn hq

/-- For `2 ≤ Fintype.card α`, the asymptotic rate of the HF sequence space `hfWords n α` as
`n → ∞` is `log_q (q - 1)` where `q = Fintype.card α`. -/
theorem tendsto_rate_hfWords (α : Type*) [Fintype α] [DecidableEq α]
    (hq : 2 ≤ Fintype.card α) :
    Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * Real.logb (Fintype.card α) ((hfWords n α).card : ℝ))
      atTop (𝓝 (Real.logb (Fintype.card α) ((Fintype.card α : ℝ) - 1))) := by
  have hev : (fun n : ℕ ↦ (1 : ℝ) / n + (1 - (1 : ℝ) / n) *
      Real.logb (Fintype.card α) ((Fintype.card α : ℝ) - 1)) =ᶠ[atTop]
      (fun n : ℕ ↦ (1 / (n : ℝ)) * Real.logb (Fintype.card α) ((hfWords n α).card : ℝ)) := by
    refine eventually_atTop.mpr ⟨1, fun n hn ↦ Eq.symm ?_⟩
    dsimp only
    rw [rate_hfWords_eq hn α hq]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  refine Tendsto.congr' hev ?_
  have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / n) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hlim : Tendsto (fun n : ℕ ↦
      (1 : ℝ) / n + (1 - (1 : ℝ) / n) * Real.logb (Fintype.card α) ((Fintype.card α : ℝ) - 1))
      atTop (𝓝 (0 + (1 - 0) * Real.logb (Fintype.card α) ((Fintype.card α : ℝ) - 1))) :=
    hinv.add ((tendsto_const_nhds.sub hinv).mul tendsto_const_nhds)
  simpa using hlim

/-- Finite-length code rate of any nonempty HF code is bounded by that of `hfWords n α`. -/
theorem hfCode_rate_le {n d : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (hq : 2 ≤ Fintype.card α) {C : Finset (Fin n → α)} (hC : IsHFCode d C) (hne : C.Nonempty) :
    (1 / (n : ℝ)) * Real.logb (Fintype.card α) (C.card : ℝ) ≤
      (1 / (n : ℝ)) * Real.logb (Fintype.card α) ((hfWords n α).card : ℝ) := by
  have hsub : C ⊆ hfWords n α := fun c hc ↦ mem_hfWords.mpr ((isHFCode_iff.mp hC).1 c hc)
  have hcard : (C.card : ℝ) ≤ ((hfWords n α).card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card hsub)
  have hpos : (0 : ℝ) < (C.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
  have hq1 : (1 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast (by omega : 1 < Fintype.card α)
  gcongr

/-- For `2 ≤ Fintype.card α`, any eventually nonempty family of HF codes whose rate converges to `R`
satisfies `R ≤ log_q (q - 1)` where `q = Fintype.card α`. -/
theorem hfCode_asymp_rate_le {α : Type*} [Fintype α] [DecidableEq α] (hq : 2 ≤ Fintype.card α)
    {d : ℕ → ℕ} {C : ∀ n, Finset (Fin n → α)}
    (hC : ∀ᶠ n in atTop, IsHFCode (d n) (C n) ∧ (C n).Nonempty) {R : ℝ}
    (hR : Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * Real.logb (Fintype.card α) ((C n).card : ℝ))
      atTop (𝓝 R)) :
    R ≤ Real.logb (Fintype.card α) ((Fintype.card α : ℝ) - 1) :=
  le_of_tendsto_of_tendsto hR (tendsto_rate_hfWords α hq)
    (hC.mono fun _ ⟨hnC, hne⟩ ↦ hfCode_rate_le hq hnC hne)

/-- As the alphabet size `q → ∞`, `log_q (q - 1)` converges to `1`. -/
theorem tendsto_logb_sub_one_atTop :
    Tendsto (fun q : ℕ ↦ Real.logb (q : ℝ) ((q : ℝ) - 1)) atTop (𝓝 1) := by
  have hev : (fun q : ℕ ↦ 1 + Real.log (1 - (1 : ℝ) / q) * (Real.log (q : ℝ))⁻¹) =ᶠ[atTop]
      (fun q : ℕ ↦ Real.logb (q : ℝ) ((q : ℝ) - 1)) := by
    refine eventually_atTop.mpr ⟨2, fun q hq ↦ Eq.symm ?_⟩
    dsimp only
    have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
    have hq0 : (q : ℝ) ≠ 0 := by linarith
    have hfrac_ne : (1 : ℝ) - 1 / (q : ℝ) ≠ 0 := by
      have : (1 : ℝ) / (q : ℝ) < 1 := (div_lt_one (by linarith)).mpr hq1
      linarith
    have hmul : (q : ℝ) - 1 = (q : ℝ) * (1 - 1 / (q : ℝ)) := by field_simp
    rw [hmul, Real.logb_mul hq0 hfrac_ne, Real.logb_self_eq_one hq1, Real.logb, div_eq_mul_inv]
  refine Tendsto.congr' hev ?_
  have hsub : Tendsto (fun q : ℕ ↦ 1 - (1 : ℝ) / q) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub tendsto_one_div_atTop_nhds_zero_nat
  have hlog1 : Tendsto (fun q : ℕ ↦ Real.log (1 - (1 : ℝ) / q)) atTop (𝓝 (Real.log 1)) := by
    refine (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp ?_
    simpa using hsub
  have hlogq : Tendsto (fun q : ℕ ↦ Real.log (q : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hinvlog : Tendsto (fun q : ℕ ↦ (Real.log (q : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hlogq
  have hlim : Tendsto (fun q : ℕ ↦ 1 + Real.log (1 - (1 : ℝ) / q) * (Real.log (q : ℝ))⁻¹)
      atTop (𝓝 (1 + Real.log 1 * 0)) :=
    tendsto_const_nhds.add (hlog1.mul hinvlog)
  simpa using hlim

/-- Joint limit `(1 / n) * log_q (q * (q - 1) ^ (n - 1)) → 1` as `(n, q) → ∞`. -/
theorem tendsto_rate_hfWords_joint :
    Tendsto (fun p : ℕ × ℕ ↦
        (1 / (p.1 : ℝ)) * Real.logb (p.2 : ℝ) ((p.2 : ℝ) * ((p.2 : ℝ) - 1) ^ (p.1 - 1)))
      (atTop ×ˢ atTop) (𝓝 1) := by
  have h1 : ∀ᶠ p : ℕ × ℕ in atTop ×ˢ atTop, 1 ≤ p.1 :=
    tendsto_fst.eventually (eventually_ge_atTop 1)
  have h2 : ∀ᶠ p : ℕ × ℕ in atTop ×ˢ atTop, 2 ≤ p.2 :=
    tendsto_snd.eventually (eventually_ge_atTop 2)
  have hev : (fun p : ℕ × ℕ ↦
      (1 : ℝ) / p.1 + (1 - (1 : ℝ) / p.1) * Real.logb (p.2 : ℝ) ((p.2 : ℝ) - 1)) =ᶠ[atTop ×ˢ atTop]
      (fun p : ℕ × ℕ ↦
        (1 / (p.1 : ℝ)) * Real.logb (p.2 : ℝ) ((p.2 : ℝ) * ((p.2 : ℝ) - 1) ^ (p.1 - 1))) := by
    refine (h1.and h2).mono fun p ⟨hp1, hp2⟩ ↦ Eq.symm ?_
    dsimp only
    rw [rate_formula_eq hp1 hp2]
    have hp0 : (p.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  refine Tendsto.congr' hev ?_
  have hinv : Tendsto (fun p : ℕ × ℕ ↦ (1 : ℝ) / p.1) (atTop ×ˢ atTop) (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp tendsto_fst
  have hlog : Tendsto (fun p : ℕ × ℕ ↦ Real.logb (p.2 : ℝ) ((p.2 : ℝ) - 1))
      (atTop ×ˢ atTop) (𝓝 1) :=
    tendsto_logb_sub_one_atTop.comp tendsto_snd
  have hlim : Tendsto (fun p : ℕ × ℕ ↦
      (1 : ℝ) / p.1 + (1 - (1 : ℝ) / p.1) * Real.logb (p.2 : ℝ) ((p.2 : ℝ) - 1))
      (atTop ×ˢ atTop) (𝓝 (0 + (1 - 0) * 1)) :=
    hinv.add ((tendsto_const_nhds.sub hinv).mul hlog)
  simpa using hlim

end CodeRate

/-! ### Ending-symbol sphere recurrences -/

section SphereRecurrence

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- For length `n = 1` and radius `r = 1`, `hfSphereEndCard` equals `0` if `a 0 = b` and `1`
otherwise. -/
theorem hfSphereEndCard_one (a : Fin 1 → α) (b : α) :
    hfSphereEndCard (by omega : 0 < 1) a 1 b = if a 0 = b then 0 else 1 := by
  classical
  rw [hfSphereEndCard_eq_card_filter]
  have hsub : (hfWords 1 α).filter
      (fun w ↦ hammingDist a w = 1 ∧ w ⟨1 - 1, by omega⟩ = b) =
      if a 0 = b then ∅ else {fun _ ↦ b} := by
    ext w
    rw [Finset.mem_filter, mem_hfWords]
    have hw_eq : w = fun _ ↦ w 0 := by ext i; fin_cases i; rfl
    have hd : hammingDist a w = if a 0 = w 0 then 0 else 1 := by
      simp only [hammingDist, Finset.card_filter, Fin.sum_univ_one]
      by_cases h0 : a 0 = w 0 <;> simp [h0]
    split_ifs with hab
    · simp only [Finset.notMem_empty, iff_false]
      rintro ⟨_, hdist, hlast⟩
      have hw0 : w 0 = b := hlast
      rw [hd, hw0, hab] at hdist
      simp only [ite_true] at hdist
      omega
    · simp only [Finset.mem_singleton]
      constructor
      · rintro ⟨_, _, hlast⟩
        rw [hw_eq]
        funext _
        exact hlast
      · rintro rfl
        refine ⟨isHFSeq_one _, ?_, rfl⟩
        simp [hd, hab]
  rw [hsub]
  split_ifs <;> simp

private theorem hfSphereEndCard_succ_eq {n r : ℕ} (hr : 1 ≤ r)
    (a : Fin (n + 2) → α) (b : α) :
    hfSphereEndCard (Nat.succ_pos (n + 1)) a r b =
      ∑ c ∈ Finset.univ.erase b,
        hfSphereEndCard (Nat.succ_pos n) (Fin.init a)
          (if a (Fin.last (n + 1)) = b then r else r - 1) c := by
  classical
  let r' := if a (Fin.last (n + 1)) = b then r else r - 1
  have hfib : ∑ c ∈ Finset.univ.erase b, hfSphereEndCard (Nat.succ_pos n) (Fin.init a) r' c =
      ((hfSphere (Fin.init a) r').filter fun u ↦ u (Fin.last n) ≠ b).card := by
    have hcard := Finset.card_eq_sum_card_fiberwise
      (s := (hfSphere (Fin.init a) r').filter fun u ↦ u (Fin.last n) ≠ b)
      (t := Finset.univ.erase b)
      (f := fun u : Fin (n + 1) → α ↦ u (Fin.last n))
      (fun u hu ↦ Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hu).2, Finset.mem_univ _⟩)
    rw [hcard]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    rw [hfSphereEndCard_def]
    congr 1
    ext u
    have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
    have hidx : (⟨n + 1 - 1, Nat.sub_lt (Nat.succ_pos n) zero_lt_one⟩ : Fin (n + 1)) =
        Fin.last n := rfl
    simp only [Finset.mem_filter, hidx]
    constructor
    · rintro ⟨hu, huc⟩
      exact ⟨⟨hu, fun heq ↦ hcb (huc.symm.trans heq)⟩, huc⟩
    · rintro ⟨⟨hu, _⟩, huc⟩
      exact ⟨hu, huc⟩
  rw [hfib, hfSphereEndCard_def]
  refine Finset.card_bij (fun w _ ↦ Fin.init w) ?_ ?_ ?_
  · intro w hw
    simp only [Finset.mem_filter, mem_hfSphere] at hw ⊢
    rcases hw with ⟨⟨hw_hf, hw_dist⟩, hw_last⟩
    have hlast_eq : w (Fin.last (n + 1)) = b := hw_last
    rw [hammingDist_eq_init_add a w, hlast_eq] at hw_dist
    have hsnoc : IsHFSeq (Fin.snoc (Fin.init w) (w (Fin.last (n + 1)))) := by
      simpa only [Fin.snoc_init_self] using hw_hf
    have hinit_ne : Fin.init w (Fin.last n) ≠ b := by
      rw [← hlast_eq]
      exact ((isHFSeq_snoc_iff (Fin.init w) (w (Fin.last (n + 1)))).mp hsnoc).2
    refine ⟨⟨hw_hf.init, ?_⟩, hinit_ne⟩
    dsimp only [r']
    split_ifs at hw_dist ⊢ <;> omega
  · intro w₁ hw₁ w₂ hw₂ hinit
    have h1 := (Finset.mem_filter.mp hw₁).2
    have h2 := (Finset.mem_filter.mp hw₂).2
    rw [← Fin.snoc_init_self w₁, ← Fin.snoc_init_self w₂, hinit]
    have hl1 : w₁ (Fin.last (n + 1)) = b := h1
    have hl2 : w₂ (Fin.last (n + 1)) = b := h2
    rw [hl1, hl2]
  · intro u hu
    simp only [Finset.mem_filter, mem_hfSphere] at hu
    rcases hu with ⟨⟨hu_hf, hu_dist⟩, hu_ne⟩
    refine ⟨Fin.snoc (α := fun _ ↦ α) u b, Finset.mem_filter.mpr ⟨mem_hfSphere.mpr ⟨?_, ?_⟩, ?_⟩,
      by simp⟩
    · exact (isHFSeq_snoc_iff u b).mpr ⟨hu_hf, hu_ne⟩
    · conv_lhs => rw [← Fin.snoc_init_self a]
      rw [hammingDist_snoc]
      dsimp only [r'] at hu_dist
      split_ifs at hu_dist ⊢ <;> omega
    · exact Fin.snoc_last (α := fun _ ↦ α) b u

/-- For `2 ≤ n` and any HF sequence `a : Fin n → α`, gives the ending-symbol recurrence for
`hfSphereEndCard _ a 1 b` in terms of `prefixWord a (n - 1) _`. -/
theorem hfSphereEndCard_one_step {n : ℕ} (hn : 2 ≤ n) {a : Fin n → α} (ha : IsHFSeq a) (b : α) :
    hfSphereEndCard (by omega : 0 < n) a 1 b =
      if a ⟨n - 1, by omega⟩ = b then
        ∑ c ∈ Finset.univ.erase b,
          hfSphereEndCard (by omega : 0 < n - 1) (prefixWord a (n - 1) (by omega)) 1 c
      else if a ⟨n - 2, by omega⟩ = b then 0 else 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have heq := hfSphereEndCard_succ_eq (n := m) (r := 1) le_rfl a b
  have hlast : (⟨m + 2 - 1, by omega⟩ : Fin (m + 2)) = Fin.last (m + 1) :=
    Fin.ext (by dsimp only; simp [Fin.last])
  have hidx2 : (⟨m + 2 - 2, by omega⟩ : Fin (m + 2)) = ⟨m, by omega⟩ :=
    Fin.ext (by dsimp only; omega)
  have hinit_last : Fin.init a (Fin.last m) = a ⟨m, by omega⟩ := rfl
  rw [hlast, hidx2, heq]
  by_cases hab : a (Fin.last (m + 1)) = b
  · simp only [hab, ↓reduceIte]
    rfl
  · simp only [hab, ↓reduceIte]
    have hzero : ∀ c ∈ Finset.univ.erase b,
        hfSphereEndCard (Nat.succ_pos m) (Fin.init a) (1 - 1) c =
          if Fin.init a (Fin.last m) = c then 1 else 0 := by
      intro c _
      rw [Nat.sub_self, hfSphereEndCard_def, hfSphere_zero_of_isHFSeq ha.init]
      have hidx : (⟨m + 1 - 1, Nat.sub_lt (Nat.succ_pos m) zero_lt_one⟩ : Fin (m + 1)) =
          Fin.last m := rfl
      rw [hidx, Finset.filter_singleton]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hzero, Finset.sum_ite_eq]
    rw [hinit_last]
    by_cases hprev : a ⟨m, by omega⟩ = b <;> simp [hprev]

/-- For `2 ≤ n`, `1 ≤ r`, and any sequence `a : Fin n → α`, gives the ending-symbol recurrence for
`hfSphereEndCard _ a r b` in terms of `prefixWord a (n - 1) _`. -/
theorem hfSphereEndCard_step {n r : ℕ} (hn : 2 ≤ n) (hr : 1 ≤ r)
    (a : Fin n → α) (b : α) :
    hfSphereEndCard (by omega : 0 < n) a r b =
      if a ⟨n - 1, by omega⟩ = b then
        ∑ c ∈ Finset.univ.erase b,
          hfSphereEndCard (by omega : 0 < n - 1) (prefixWord a (n - 1) (by omega)) r c
      else
        ∑ c ∈ Finset.univ.erase b,
          hfSphereEndCard (by omega : 0 < n - 1) (prefixWord a (n - 1) (by omega)) (r - 1) c := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have heq := hfSphereEndCard_succ_eq (n := m) (r := r) hr a b
  have hlast : (⟨m + 2 - 1, by omega⟩ : Fin (m + 2)) = Fin.last (m + 1) :=
    Fin.ext (by dsimp only; simp [Fin.last])
  rw [hlast, heq]
  split_ifs <;> rfl

end SphereRecurrence

/-! ### Characteristic sequences of type `ℓ` -/

section CharacteristicSequence

/-- One-based entry $\tau^{(\ell)}_k(\mathbf{a})$ (`1 ≤ k ≤ n`) of the type-`ℓ` characteristic
sequence of `a`: equals `1` if `k = i + 1` with `1 ≤ i ≤ n - ℓ` and `a_i = a_{i+ℓ}`, and `0`
otherwise. -/
def tau {n : ℕ} {α : Type*} [DecidableEq α] (a : Fin n → α) (ℓ k : ℕ) : ℕ :=
  match k with
  | 0 => 0
  | i + 1 =>
      if h : 1 ≤ i ∧ i + ℓ ≤ n then
        if a ⟨i - 1, by omega⟩ = a ⟨i + ℓ - 1, by omega⟩ then 1 else 0
      else 0

/-- Definitional expansion of `tau`. -/
theorem tau_def {n : ℕ} {α : Type*} [DecidableEq α] (a : Fin n → α) (ℓ k : ℕ) :
    tau a ℓ k = match k with
      | 0 => 0
      | i + 1 =>
          if h : 1 ≤ i ∧ i + ℓ ≤ n then
            if a ⟨i - 1, by omega⟩ = a ⟨i + ℓ - 1, by omega⟩ then 1 else 0
          else 0 := by rfl

@[simp]
theorem tau_zero {n : ℕ} {α : Type*} [DecidableEq α] (a : Fin n → α) (ℓ : ℕ) :
    tau a ℓ 0 = 0 := by rfl

@[simp]
theorem tau_one {n : ℕ} {α : Type*} [DecidableEq α] (a : Fin n → α) (ℓ : ℕ) :
    tau a ℓ 1 = 0 := by
  rw [tau_def]
  simp

/-- Exact characterization of `tau a ℓ k` for `2 ≤ k` and `k - 1 + ℓ ≤ n`. -/
theorem tau_eq_ite {n : ℕ} {α : Type*} [DecidableEq α] (a : Fin n → α) {ℓ k : ℕ}
    (hk : 2 ≤ k) (hkn : k - 1 + ℓ ≤ n) :
    tau a ℓ k = if a ⟨k - 2, by omega⟩ = a ⟨k - 2 + ℓ, by omega⟩ then 1 else 0 := by
  rcases k with _ | i
  · omega
  · rw [tau_def]
    dsimp only
    have hi : 1 ≤ i ∧ i + ℓ ≤ n := by omega
    simp only [hi.1, hi.2, and_self, ↓reduceDIte]
    have h1 : (⟨i - 1, by omega⟩ : Fin n) = ⟨(i + 1) - 2, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    have h2 : (⟨i + ℓ - 1, by omega⟩ : Fin n) = ⟨(i + 1) - 2 + ℓ, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [h1, h2]

/-- Out-of-range `tau a ℓ k` vanishes when `n < k - 1 + ℓ`. -/
theorem tau_eq_zero_of_lt {n : ℕ} {α : Type*} [DecidableEq α] (a : Fin n → α) {ℓ k : ℕ}
    (h : n < k - 1 + ℓ) : tau a ℓ k = 0 := by
  rcases k with _ | i
  · exact tau_zero a ℓ
  · rw [tau_def]
    dsimp only
    split_ifs <;> first | rfl | omega

/-- Every `tau a ℓ k` takes value at most `1`. -/
theorem tau_le_one {n : ℕ} {α : Type*} [DecidableEq α] (a : Fin n → α) (ℓ k : ℕ) :
    tau a ℓ k ≤ 1 := by
  rcases k with _ | i
  · simp
  · rw [tau_def]
    dsimp only
    split_ifs <;> omega

/-- The type-`ℓ` characteristic sequence $\bar{\tau}^{(\ell)}(\mathbf{a}) : \mathrm{Fin}\,n \to
\mathbb{N}$ of `a` (with 0-based index `j` representing 1-based position `j + 1`). -/
def charSeq {n : ℕ} {α : Type*} [DecidableEq α] (a : Fin n → α) (ℓ : ℕ) : Fin n → ℕ :=
  fun j ↦ tau a ℓ (j.1 + 1)

/-- Evaluation of `charSeq`. -/
@[simp, grind =]
theorem charSeq_apply {n : ℕ} {α : Type*} [DecidableEq α] (a : Fin n → α) (ℓ : ℕ) (j : Fin n) :
    charSeq a ℓ j = tau a ℓ (j.1 + 1) := by rfl

/-- Over `Fin 5` at length `7`, `a = ![1, 2, 1, 3, 2, 3, 4]` satisfies
`charSeq a 2 = ![0, 1, 0, 0, 1, 0, 0]` and `charSeq a 3 = ![0, 0, 1, 0, 0, 0, 0]`. -/
theorem example_charSeq_seven :
    let a : Fin 7 → Fin 5 := ![1, 2, 1, 3, 2, 3, 4]
    charSeq a 2 = ![0, 1, 0, 0, 1, 0, 0] ∧
      charSeq a 3 = ![0, 0, 1, 0, 0, 0, 0] := by
  refine ⟨by ext i; rw [charSeq_apply, tau_def]; fin_cases i <;> decide,
    by ext i; rw [charSeq_apply, tau_def]; fin_cases i <;> decide⟩

end CharacteristicSequence

end Papers.arxiv_2305_10741

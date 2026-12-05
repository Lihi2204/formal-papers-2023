/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masao Okazaki, Kaoru Sano, "Northcott
   numbers for generalized weighted Weil heights", arXiv:2308.03981,
   https://arxiv.org/abs/2308.03981, DOI: https://doi.org/10.4064/aa230919-9-7. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2308.03981/README.md.
-/

public import PaperLib.NumberTheory.Height.NorthcottNumber
public import PaperLib.NumberTheory.Height.RelativeSilverman
public import Papers.arxiv_2308_03981.Defs
public import Papers.arxiv_2308_03981.KummerCyclotomic
public import Papers.arxiv_2308_03981.KummerTower

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Papers.arxiv_2308_03981.Weights

/-!
# Explicit Kummer Construction of Prescribed Northcott Numbers (`arxiv-2308.03981`)

This module formalizes Section 4.3 (`\label{finite extensions}`) and the main existence theorems of
Section 1 of Masao Okazaki and Kaoru Sano, *Northcott numbers for generalized weighted Weil heights*
(`arXiv:2308.03981`, DOI `10.4064/aa230919-9-7`), completely under standard Lean axioms.

All sequence-indexed definitions and theorems use **0-indexed** indices `i : ℕ`, so `d 0`, `p 0`,
`q 0`, `α 0` correspond to `d_1`, `p_1`, `q_1`, `α_1` in the paper.

## Main declarations & source correspondence (`main.tex`)

* Section 4.3, Lemmas `\label{Disc}`, `\label{Siliq}`, `\label{Nnumber}` (lines 1084–1134):
  `relDiscr_tower`, `natAbs_discr_tower`, `silverman_height_lower_bound`,
  `northcottNumber_iUnion_weightedHeight`.
* Section 4.3, Theorem `\label{explicit}` (lines 1017–1266) & Section 1, Theorem `\label{implicit}`,
  Remark 1.6 (lines 248–271): `northcottNumber_kummerLimit_boundedDegree_eq`,
  `northcottNumber_kummerLimit_boundedDegree_eq_of_eq_one`,
  `northcottNumber_kummerLimit_boundedDegree_eq_of_tendsto_pos`,
  `exists_field_northcottNumber_boundedDegree_eq`,
  `exists_field_northcottNumber_eq_of_no_cond2_one`,
  `exists_field_northcottNumber_eq_of_no_cond2_tendsto_pos`.
* Section 4.3, Theorem `\label{stronger}` (lines 1273–1329):
  `northcottNumber_kummerLimit_boundedDegree_eq_mul_limit`,
  `exists_field_northcottNumber_boundedDegree_eq_mul_limit`.
* Section 1, Theorem `\label{SugoiTeiri}` & Remark 1.3 (lines 205–217):
  `exists_field_northcottNumber_gammaWeightedHeight_eq`,
  `exists_field_northcottNumber_absLogHeight₁_eq`.
* Section 4.3, Examples 4.11 and 4.12 (lines 1333–1345): `gammaDivLogWeight`, `gammaMulLogWeight`,
  `superExpDecayWeight`, `example_gammaDivLogWeight`, `example_gammaWeight`,
  `example_gammaMulLogWeight`, `example_superExpDecayWeight`.
-/

public section

open Filter Height IntermediateField Module NumberField Polynomial
open scoped NumberField Topology

namespace Papers.arxiv_2308_03981

/-! ### Relative discriminant tower, Silverman bound, and ascending-chain Northcott formula -/

/-- Tower multiplicativity for relative discriminants of number fields `K'/M'/K`:
`D_{K'/K} = N_{M'/K}(D_{K'/M'}) * D_{M'/K}^{[K':M']}`. -/
theorem relDiscr_tower (K M' K' : Type*) [Field K] [NumberField K] [Field M'] [NumberField M']
    [Field K'] [NumberField K'] [Algebra K M'] [Algebra M' K'] [Algebra K K']
    [IsScalarTower K M' K'] :
    TauCeti.relDiscr (𝓞 K) (𝓞 K') =
      Ideal.relNorm (𝓞 K) (TauCeti.relDiscr (𝓞 M') (𝓞 K')) *
        TauCeti.relDiscr (𝓞 K) (𝓞 M') ^ Module.finrank M' K' := by
  rw [TauCeti.NumberField.relDiscr_tower K (L := M') (M := K'), mul_comm]

/-- Norm tower multiplicativity for relative discriminants of number fields `K'/M'/K`:
`N(D_{K'/K}) = N(D_{K'/M'}) * N(D_{M'/K}) ^ [K' : M']`. -/
theorem natAbs_discr_tower (K M' K' : Type*) [Field K] [NumberField K] [Field M'] [NumberField M']
    [Field K'] [NumberField K'] [Algebra K M'] [Algebra M' K'] [Algebra K K']
    [IsScalarTower K M' K'] :
    Ideal.absNorm (TauCeti.relDiscr (𝓞 K) (𝓞 K')) =
      Ideal.absNorm (TauCeti.relDiscr (𝓞 M') (𝓞 K')) *
        Ideal.absNorm (TauCeti.relDiscr (𝓞 K) (𝓞 M')) ^ Module.finrank M' K' :=
  NumberField.absNorm_relDiscr_tower K M' K'

/-- Silverman's height lower bound: if `K ⊆ AlgebraicClosure ℚ` is a number field and
`a ∈ AlgebraicClosure ℚ` has `m = [K(a) : K] > 1`, then
`h(a) ≥ (1 / (2(m - 1))) * (log(N_{K/ℚ}(D_{K(a)/K})) / (m [K : ℚ]) - log m)`. -/
theorem silverman_height_lower_bound {K : Type*} [Field K] [NumberField K]
    [Algebra K (AlgebraicClosure ℚ)] {a : AlgebraicClosure ℚ}
    (hm : 1 < Module.finrank K (IntermediateField.adjoin K ({a} : Set (AlgebraicClosure ℚ)))) :
    let M := IntermediateField.adjoin K ({a} : Set (AlgebraicClosure ℚ))
    let m := Module.finrank K M
    let _ : NumberField M := NumberField.numberField_of_finrank_pos (zero_lt_one.trans hm)
    1 / (2 * ((m : ℝ) - 1)) *
      (Real.log (Ideal.absNorm (TauCeti.relDiscr (𝓞 K) (𝓞 M))) /
        ((m : ℝ) * Module.finrank ℚ K) - Real.log m) ≤
      NumberField.absLogHeight₁ a :=
  NumberField.silverman_lower_bound_absLogHeight₁_adjoin hm

/-- For a strictly ascending chain `S_0 ⊂neq S_1 ⊂neq …` of `h^w`-Northcott subsets of
`AlgebraicClosure ℚ`, `Nor(⋃_i S_i, h^w) = liminf_{i → ∞} inf (h^w '' (S_{i+1} \ S_i))`. -/
theorem northcottNumber_iUnion_weightedHeight {w : ℕ → ℝ} (hw : IsWeight w)
    {S : ℕ → Set (AlgebraicClosure ℚ)} (hstrict : StrictMono S)
    (hN : ∀ i, HasNorthcottSetProperty (S i) (weightedHeight w)) :
    Height.northcottNumber (⋃ i, S i) (weightedHeight w) =
      liminf (fun i : ℕ ↦ ENNReal.ofReal (sInf (weightedHeight w '' (S (i + 1) \ S i)))) atTop :=
  Height.northcottNumber_iUnion_eq_liminf_ofReal_sInf hstrict hN fun x _ ↦
    weightedHeight_nonneg (fun _ hd ↦ hw.pos hd) x

/-! ### Weight trichotomy and shared root-sequence helpers -/

private lemma exists_weight_mono_threshold {w : ℕ → ℝ} (hw : IsWeight w) :
    ∃ d₀, 1 ≤ d₀ ∧ ((∀ m₁ m₂, d₀ ≤ m₁ → m₁ ≤ m₂ → w m₁ ≤ w m₂) ∨
      (∀ m₁ m₂, d₀ ≤ m₁ → m₁ ≤ m₂ → w m₂ ≤ w m₁)) := by
  rw [isWeight_def, isEventuallyNonDecreasing_def, isEventuallyNonIncreasing_def] at hw
  rcases hw.2 with ⟨d₀, hd₀, hinc⟩ | ⟨d₀, hd₀, hdec⟩
  · exact ⟨d₀, hd₀, .inl hinc⟩
  · exact ⟨d₀, hd₀, .inr hdec⟩

private lemma exists_weight_mono_anti_threshold {w : ℕ → ℝ} (hw : IsWeight w)
    (hw2 : IsEventuallyNonIncreasing (fun m ↦ w m / m)) :
    ∃ d₀, 1 ≤ d₀ ∧
      ((∀ m₁ m₂, d₀ ≤ m₁ → m₁ ≤ m₂ → w m₁ ≤ w m₂) ∨
        (∀ m₁ m₂, d₀ ≤ m₁ → m₁ ≤ m₂ → w m₂ ≤ w m₁)) ∧
      (∀ m₁ m₂, d₀ ≤ m₁ → m₁ ≤ m₂ → w m₂ / m₂ ≤ w m₁ / m₁) := by
  rw [isEventuallyNonIncreasing_def] at hw2
  obtain ⟨d₁, hd₁, hanti⟩ := hw2
  obtain ⟨d₂, _, hmono₂⟩ := exists_weight_mono_threshold hw
  refine ⟨max d₁ d₂, hd₁.trans (le_max_left _ _), ?_,
    fun m₁ m₂ hm₁ hle ↦ hanti m₁ m₂ ((le_max_left _ _).trans hm₁) hle⟩
  rcases hmono₂ with hinc | hdec
  · exact .inl fun m₁ m₂ hm₁ hle ↦ hinc m₁ m₂ ((le_max_right _ _).trans hm₁) hle
  · exact .inr fun m₁ m₂ hm₁ hle ↦ hdec m₁ m₂ ((le_max_right _ _).trans hm₁) hle

private lemma not_inc_of_tendsto_zero {w : ℕ → ℝ} (hw : IsWeight w) {d₀ : ℕ} (hd₀ : 1 ≤ d₀)
    (ht0 : Tendsto w atTop (𝓝 0))
    (hinc : ∀ m₁ m₂, d₀ ≤ m₁ → m₁ ≤ m₂ → w m₁ ≤ w m₂) : False := by
  have hev : ∀ᶠ m : ℕ in atTop, w m < w d₀ := (tendsto_order.mp ht0).2 (w d₀) (hw.pos hd₀)
  obtain ⟨m, hm1, hm2⟩ := (hev.and (Filter.eventually_ge_atTop d₀)).exists
  exact not_lt_of_ge (hinc d₀ m le_rfl hm2) hm1

private lemma isWeight_tendsto_trichotomy {w : ℕ → ℝ} (hw : IsWeight w) {d₀ : ℕ} (hd₀ : 1 ≤ d₀)
    (hw_mono : (∀ m₁ m₂, d₀ ≤ m₁ → m₁ ≤ m₂ → w m₁ ≤ w m₂) ∨
      (∀ m₁ m₂, d₀ ≤ m₁ → m₁ ≤ m₂ → w m₂ ≤ w m₁)) :
    (Tendsto w atTop (𝓝 0) ∧ ∀ m₁ m₂, d₀ ≤ m₁ → m₁ ≤ m₂ → w m₂ ≤ w m₁) ∨
    (∃ L_w > 0, Tendsto w atTop (𝓝 L_w)) ∨
    (Tendsto w atTop atTop ∧ ∀ m₁ m₂, d₀ ≤ m₁ → m₁ ≤ m₂ → w m₁ ≤ w m₂) := by
  let g : ℕ → ℝ := fun k ↦ w (k + d₀)
  rcases hw_mono with hinc | hdec
  · have hg_mono : Monotone g := fun a b hab ↦ hinc (a + d₀) (b + d₀) (by omega) (by omega)
    by_cases hbdd : BddAbove (Set.range g)
    · right; left
      refine ⟨⨆ k, g k, lt_of_lt_of_le (hw.pos hd₀) (by simpa [g] using le_ciSup hbdd 0),
        (tendsto_add_atTop_iff_nat d₀ (f := w)).mp (tendsto_atTop_ciSup hg_mono hbdd)⟩
    · right; right
      have htop_g : Tendsto g atTop atTop := by
        rw [Filter.tendsto_atTop_atTop]
        intro b
        rw [bddAbove_def] at hbdd; push Not at hbdd
        obtain ⟨_, ⟨k, rfl⟩, hbk⟩ := hbdd b
        exact ⟨k, fun n hn ↦ le_trans hbk.le (hg_mono hn)⟩
      exact ⟨(tendsto_add_atTop_iff_nat d₀ (f := w)).mp htop_g, hinc⟩
  · have hg_anti : Antitone g := fun a b hab ↦ hdec (a + d₀) (b + d₀) (by omega) (by omega)
    have hbdd : BddBelow (Set.range g) := ⟨0, by rintro _ ⟨k, rfl⟩; exact (hw.pos (by omega)).le⟩
    have hlim_w : Tendsto w atTop (𝓝 (⨅ k, g k)) :=
      (tendsto_add_atTop_iff_nat d₀ (f := w)).mp (tendsto_atTop_ciInf hg_anti hbdd)
    have hnonneg : 0 ≤ ⨅ k, g k := le_ciInf fun k ↦ (hw.pos (by omega)).le
    rcases eq_or_lt_of_le hnonneg with h0 | hpos
    · exact .inl ⟨h0 ▸ hlim_w, hdec⟩
    · exact .inr (.inl ⟨⨅ k, g k, hpos, hlim_w⟩)

private lemma northcottNumber_le_ofReal_of_eventually_lt_of_injective
    {S : Set (AlgebraicClosure ℚ)} {𝔥 : AlgebraicClosure ℚ → ℝ}
    {x : ℕ → AlgebraicClosure ℚ} {c : ℝ} (hc : 0 ≤ c)
    (hinj : Function.Injective x) (hxS : ∀ i, x i ∈ S)
    (hev : ∀ C : ℝ, c < C → ∀ᶠ i : ℕ in atTop, 𝔥 (x i) < C) :
    Height.northcottNumber S 𝔥 ≤ ENNReal.ofReal c := by
  rw [Height.northcottNumber_le_ofReal_iff hc]
  intro C hC
  obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp (hev C hC)
  have hsub : Set.range (fun n : ℕ ↦ x (k + n)) ⊆ Height.heightBall S 𝔥 C := by
    rintro _ ⟨n, rfl⟩
    exact Height.mem_heightBall.mpr ⟨hxS (k + n), hk (k + n) (Nat.le_add_right k n)⟩
  exact (Set.infinite_range_of_injective fun _ _ hab ↦ Nat.add_left_cancel (hinj hab)).mono hsub

private lemma mem_boundedDegreeSet_of_pow_mem {L : IntermediateField ℚ (AlgebraicClosure ℚ)}
    {M : ℕ} (hM : 1 ≤ M) {x : AlgebraicClosure ℚ} (hpow : x ^ M ∈ L) :
    x ∈ Height.boundedDegreeSet L M := by
  rw [Height.mem_boundedDegreeSet, IntermediateField.adjoin.finrank (isIntegral_qbar x).tower_top]
  let P : L[X] := Polynomial.X ^ M - Polynomial.C (⟨x ^ M, hpow⟩ : L)
  have haeval : Polynomial.aeval x P = 0 := by
    rw [Polynomial.aeval_sub, Polynomial.aeval_X_pow, Polynomial.aeval_C]; exact sub_self _
  have hne : P ≠ 0 := (Polynomial.monic_X_pow_sub_C _ (by omega)).ne_zero
  exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd L x haeval) hne).trans_eq
    (Polynomial.natDegree_X_pow_sub_C _)

private lemma absLogHeight₁_kummer_root {d p q : ℕ} (hd : 0 < d) (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) {a : AlgebraicClosure ℚ}
    (ha : a ^ d = (p : AlgebraicClosure ℚ) / (q : AlgebraicClosure ℚ)) :
    NumberField.absLogHeight₁ a = Real.log q / d := by
  have hcop : IsCoprime (p : ℤ) (q : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes hp hq).mpr hpq.ne)
  rw [absLogHeight₁_root_eq_div hd ha]
  have hcast : ((p : AlgebraicClosure ℚ) / (q : AlgebraicClosure ℚ)) =
      (((p : ℤ) : AlgebraicClosure ℚ) / ((q : ℤ) : AlgebraicClosure ℚ)) := by simp
  rw [hcast, absLogHeight₁_intCast_div_of_isCoprime hcop]
  simp only [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _),
    max_eq_right (Nat.cast_le.mpr hpq.le)]

private lemma absLogHeight₁_finset_prod_le {ι : Type*} (s : Finset ι)
    (f : ι → AlgebraicClosure ℚ) :
    NumberField.absLogHeight₁ (∏ j ∈ s, f j) ≤ ∑ j ∈ s, NumberField.absLogHeight₁ (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [NumberField.absLogHeight₁_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (absLogHeight₁_mul_le_qbar (f a) _).trans (add_le_add le_rfl ih)

private lemma log_q_lt_of_n2_n3 {X : ℝ} (hX : 0 < X) {p q : ℕ} (hq : 0 < q)
    (hp2X : (p : ℝ) ≤ 2 * X) (hq2p : q < 2 * p) :
    Real.log q < Real.log X + Real.log 4 := by
  have hq_lt : (q : ℝ) < X * 4 := by
    have hq2p' : (q : ℝ) < 2 * (p : ℝ) := by exact_mod_cast hq2p
    linarith
  calc Real.log q < Real.log (X * 4) := Real.log_lt_log (Nat.cast_pos.mpr hq) hq_lt
    _ = Real.log X + Real.log 4 := Real.log_mul hX.ne' (by norm_num)

private lemma exists_kummer_roots {d p q : ℕ → ℕ} (hd_prime : ∀ i, (d i).Prime) :
    ∃ α : ℕ → AlgebraicClosure ℚ,
      ∀ i, (α i) ^ (d i) = (p i : AlgebraicClosure ℚ) / (q i : AlgebraicClosure ℚ) := by
  have hex : ∀ i : ℕ, ∃ a : AlgebraicClosure ℚ,
      a ^ (d i) = (p i : AlgebraicClosure ℚ) / (q i : AlgebraicClosure ℚ) := fun i ↦
    IsAlgClosed.exists_pow_nat_eq _ (hd_prime i).pos
  exact ⟨fun i ↦ Classical.choose (hex i), fun i ↦ Classical.choose_spec (hex i)⟩

private lemma mul_sub_one_bounds {s d : ℕ} (hs : 1 ≤ s) (hd : 2 ≤ d) :
    (0 : ℝ) < (s : ℝ) * (d : ℝ) - 1 ∧
      (s : ℝ) * (d : ℝ) ≤ 2 * ((s : ℝ) * (d : ℝ) - 1) ∧
      0 ≤ Real.log ((s : ℝ) * (d : ℝ)) := by
  have h1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have h2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  exact ⟨by nlinarith, by nlinarith, Real.log_nonneg (by nlinarith)⟩

private lemma tendsto_sub_one_div_mul_sub_one {d : ℕ → ℕ}
    (hd_pos : ∀ i, 0 < d i) (hd_top : Tendsto d atTop atTop) {s : ℕ} (hs : 1 ≤ s) :
    Tendsto (fun i : ℕ ↦ ((d i : ℝ) - 1) / ((s * d i : ℝ) - 1)) atTop (𝓝 (1 / (s : ℝ))) := by
  have hdiv : Tendsto (fun i : ℕ ↦ (1 : ℝ) / (d i : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_natCast_atTop_atTop.comp hd_top)
  have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnum : Tendsto (fun i : ℕ ↦ (1 : ℝ) - 1 / (d i : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds (x := (1 : ℝ)).sub hdiv
  have hden : Tendsto (fun i : ℕ ↦ (s : ℝ) - 1 / (d i : ℝ)) atTop (𝓝 (s : ℝ)) := by
    simpa using tendsto_const_nhds (x := (s : ℝ)).sub hdiv
  refine (hnum.div hden hs_ne).congr' (Filter.Eventually.of_forall fun i ↦ ?_)
  have hd_ne : (d i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hd_pos i).ne'
  simp only [Pi.div_apply]; field_simp [hd_ne]

/-! ### Unified Kummer lower- and upper-bound engines -/

private lemma kummerLimit_northcottNumber_ge_pos_lim
    {c target L_w : ℝ} (hc : 0 < c) (hLw_pos : 0 < L_w)
    {N₀ M : ℕ} (hN₀ : 1 ≤ N₀) (hM : 1 ≤ M)
    {w : ℕ → ℝ} (hw : IsWeight w) (hLw_lim : Tendsto w atTop (𝓝 L_w))
    {d p q : ℕ → ℕ} {α : ℕ → AlgebraicClosure ℚ}
    (hd_prime : ∀ i, (d i).Prime) (hd_strict : StrictMono d)
    (hp_prime : ∀ i, (p i).Prime) (hq_prime : ∀ i, (q i).Prime)
    (hα : ∀ i, (α i) ^ (d i) = (p i : AlgebraicClosure ℚ) / (q i : AlgebraicClosure ℚ))
    (hpq_distinct : ∀ i j, p i ≠ q j)
    (hn2_lo : ∀ i, Real.exp ((N₀ * d i : ℝ) / w (N₀ * explicitDegBound w d i) * c) ≤ p i)
    (hn3_lo : ∀ i, p i < q i)
    (hev_ndvd : ∀ᶠ i : ℕ in atTop,
      ¬ p i ∣ (NumberField.discr (kummerField α i)).natAbs ∧
      ¬ q i ∣ (NumberField.discr (kummerField α i)).natAbs)
    (htarget_le : target ≤ (N₀ : ℝ) / (M : ℝ) * c) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i : ℕ in atTop, ∀ a ∈ Height.boundedDegreeSet (kummerField α (i + 1)) M \
      Height.boundedDegreeSet (kummerField α i) M, target - ε ≤ weightedHeight w a := by
  let D := explicitDegBound w d
  have hd_top : Tendsto d atTop atTop := hd_strict.tendsto_atTop
  have hnot0 : ¬ Tendsto w atTop (𝓝 0) := fun ht0 ↦ hLw_pos.ne' (tendsto_nhds_unique hLw_lim ht0)
  let B : ℝ := (N₀ : ℝ) / (M : ℝ) * c
  have hB_pos : 0 < B := by positivity
  let δ : ℝ := min (1 / 2) (ε / (8 * B))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.mp
    (((tendsto_order.mp hLw_lim).1 ((1 - δ) * L_w) (by nlinarith)).and
      ((tendsto_order.mp hLw_lim).2 ((1 + δ) * L_w) (by nlinarith)))
  have hlog_div : Tendsto (fun m : ℕ ↦ Real.log m / m) atTop (𝓝 0) :=
    (((isLittleO_log_rpow_atTop (r := 1) zero_lt_one).tendsto_div_nhds_zero).comp
      tendsto_natCast_atTop_atTop).congr fun m ↦ by simp [Real.rpow_one]
  obtain ⟨M₂, hM₂⟩ := Filter.eventually_atTop.mp
    ((tendsto_order.mp hlog_div).2 (ε / (2 * ((1 + δ) * L_w))) (by positivity))
  have hev_Md : ∀ᶠ i : ℕ in atTop, M < d i := (tendsto_atTop.mp hd_top (M + 1)).mono fun _ h ↦ h
  have hev_d1 : ∀ᶠ i : ℕ in atTop, (1 / (d i : ℝ)) * B ≤ ε / 4 := by
    have hlim : Tendsto (fun i : ℕ ↦ (1 / (d i : ℝ)) * B) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.comp hd_top)).mul_const B
    exact ((tendsto_order.mp hlim).2 (ε / 4) (by positivity)).mono fun _ h ↦ h.le
  filter_upwards [hev_ndvd, hev_Md, tendsto_atTop.mp hd_top M₁,
    tendsto_atTop.mp hd_top M₂, hev_d1] with
    i ⟨hp_nd, hq_nd⟩ hMd hdM₁ hdM₂ hd1 a ⟨ha_in, ha_out⟩
  obtain ⟨s, hs1, hsM, hsd_deg, _, hsil⟩ := kummer_shell_absLogHeight₁_gt
    hd_prime hd_strict hp_prime hq_prime hα hpq_distinct hn2_lo hn3_lo
    hMd hp_nd hq_nd ha_in ha_out
  have hDi_eq : D i = d i := explicitDegBound_of_not_tendsto_zero hnot0 d i
  have ⟨hw_deg_lo, hw_deg_hi⟩ :=
    hM₁ (deg a) (hdM₁.trans ((Nat.le_mul_of_pos_left _ hs1).trans hsd_deg))
  have hw_ND_hi : w (N₀ * D i) < (1 + δ) * L_w :=
    (hM₁ (N₀ * D i) (hdM₁.trans (hDi_eq ▸ Nat.le_mul_of_pos_left _ hN₀))).2
  have hw_ND_pos : 0 < w (N₀ * D i) :=
    hw.pos (Nat.mul_pos (by omega : 0 < N₀) (explicitDegBound_pos w (fun j ↦ (hd_prime j).pos) i))
  have hw_deg_nn : 0 ≤ w (deg a) := (hw.pos (one_le_deg a)).le
  have hratio : (1 - δ) / (1 + δ) ≤ w (deg a) / w (N₀ * D i) := by
    rw [div_le_div_iff₀ (by positivity) hw_ND_pos]
    have h1 := mul_lt_mul_of_pos_left hw_ND_hi (show (0 : ℝ) < 1 - δ by linarith)
    have h2 := mul_lt_mul_of_pos_left hw_deg_lo (show (0 : ℝ) < 1 + δ by positivity)
    linarith
  obtain ⟨hsd1_pos, h2sd, hlog_nn⟩ := mul_sub_one_bounds hs1 (hd_prime i).two_le
  obtain ⟨hMd1_pos, _, _⟩ := mul_sub_one_bounds hM (hd_prime i).two_le
  have hfac_ge : (1 - 1 / (d i : ℝ)) * ((N₀ : ℝ) / (M : ℝ)) ≤
      (N₀ : ℝ) * ((d i : ℝ) - 1) / ((s * d i : ℝ) - 1) := by
    have hd_rpos : (0 : ℝ) < d i := Nat.cast_pos.mpr (hd_prime i).pos
    have hM_rpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
    have hdi1_nn : 0 ≤ (d i : ℝ) - 1 := by
      have : (1 : ℝ) ≤ d i := by exact_mod_cast (hd_prime i).one_le
      linarith
    have hsM' : (s : ℝ) ≤ M := by exact_mod_cast hsM
    calc (1 - 1 / (d i : ℝ)) * ((N₀ : ℝ) / (M : ℝ))
        = (N₀ : ℝ) * ((d i : ℝ) - 1) / ((M : ℝ) * (d i : ℝ)) := by
            field_simp [hd_rpos.ne', hM_rpos.ne']
      _ ≤ (N₀ : ℝ) * ((d i : ℝ) - 1) / ((M : ℝ) * (d i : ℝ) - 1) :=
            div_le_div_of_nonneg_left (by positivity) hMd1_pos (by linarith)
      _ ≤ (N₀ : ℝ) * ((d i : ℝ) - 1) / ((s * d i : ℝ) - 1) :=
            div_le_div_of_nonneg_left (by positivity) hsd1_pos (by nlinarith)
  have hterm1 : B - ε / 2 ≤
      w (deg a) / w (N₀ * D i) * ((N₀ : ℝ) * ((d i : ℝ) - 1) / ((s * d i : ℝ) - 1)) * c := by
    have h1d_nn : 0 ≤ 1 - 1 / (d i : ℝ) := by
      have h1 : (1 : ℝ) ≤ d i := by exact_mod_cast (hd_prime i).one_le
      linarith [div_le_one_of_le₀ h1 (by linarith : (0 : ℝ) ≤ d i)]
    have h1_ratio : 1 - 2 * δ ≤ (1 - δ) / (1 + δ) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    have h2δB : 2 * δ * B ≤ ε / 4 := by
      have := mul_le_mul_of_nonneg_right (min_le_right (1 / 2) (ε / (8 * B))) hB_pos.le
      have : ε / (8 * B) * B = ε / 8 := by field_simp [hB_pos.ne']
      linarith
    have hstep : (1 - 2 * δ) * (1 - 1 / (d i : ℝ)) * B ≤
        w (deg a) / w (N₀ * D i) * ((N₀ : ℝ) * ((d i : ℝ) - 1) / ((s * d i : ℝ) - 1)) * c := by
      calc (1 - 2 * δ) * (1 - 1 / (d i : ℝ)) * B
          = (1 - 2 * δ) * ((1 - 1 / (d i : ℝ)) * ((N₀ : ℝ) / (M : ℝ))) * c := by dsimp [B]; ring
        _ ≤ (1 - δ) / (1 + δ) * ((1 - 1 / (d i : ℝ)) * ((N₀ : ℝ) / (M : ℝ))) * c := by gcongr
        _ ≤ w (deg a) / w (N₀ * D i) * ((N₀ : ℝ) * ((d i : ℝ) - 1) / ((s * d i : ℝ) - 1)) * c := by
              gcongr
    have : (0 : ℝ) ≤ 2 * δ * (1 / (d i : ℝ)) * B := by positivity
    nlinarith
  have hterm2 : w (deg a) * Real.log (s * d i : ℝ) / (2 * ((s * d i : ℝ) - 1)) ≤ ε / 2 := by
    have hlog_bd : Real.log (s * d i : ℝ) / (s * d i : ℝ) < ε / (2 * ((1 + δ) * L_w)) := by
      simpa [Nat.cast_mul] using hM₂ (s * d i) (hdM₂.trans (Nat.le_mul_of_pos_left _ hs1))
    have hs_rpos : (0 : ℝ) < s := Nat.cast_pos.mpr hs1
    have hd_rpos : (0 : ℝ) < d i := Nat.cast_pos.mpr (hd_prime i).pos
    have hw_le : w (deg a) ≤ (1 + δ) * L_w := hw_deg_hi.le
    calc w (deg a) * Real.log (s * d i : ℝ) / (2 * ((s * d i : ℝ) - 1))
        = w (deg a) * (Real.log (s * d i : ℝ) / (2 * ((s * d i : ℝ) - 1))) := by ring
      _ ≤ ((1 + δ) * L_w) * (Real.log (s * d i : ℝ) / (s * d i : ℝ)) := by gcongr
      _ ≤ ((1 + δ) * L_w) * (ε / (2 * ((1 + δ) * L_w))) := by gcongr
      _ = ε / 2 := by field_simp [hLw_pos.ne', (show (0 : ℝ) < 1 + δ by positivity).ne']
  have hhw_gt : w (deg a) * (1 / (2 * ((s * d i : ℝ) - 1)) *
      (2 * (N₀ : ℝ) * ((d i : ℝ) - 1) / w (N₀ * D i) * c - Real.log (s * d i : ℝ))) <
      weightedHeight w a := by
    rw [weightedHeight_def]; exact mul_lt_mul_of_pos_left hsil (hw.pos (one_le_deg a))
  have halg : w (deg a) * (1 / (2 * ((s * d i : ℝ) - 1)) *
      (2 * (N₀ : ℝ) * ((d i : ℝ) - 1) / w (N₀ * D i) * c - Real.log (s * d i : ℝ))) =
      w (deg a) / w (N₀ * D i) * ((N₀ : ℝ) * ((d i : ℝ) - 1) / ((s * d i : ℝ) - 1)) * c -
        w (deg a) * Real.log (s * d i : ℝ) / (2 * ((s * d i : ℝ) - 1)) := by
    field_simp [hsd1_pos.ne']
  linarith

private lemma kummerLimit_northcottNumber_ge
    {c target : ℝ} (hc : 0 < c) {N₀ M : ℕ} (hN₀ : 1 ≤ N₀) (hM : 1 ≤ M)
    {w : ℕ → ℝ} (hw : IsWeight w)
    (hw1 : Tendsto (fun m : ℕ ↦ w m * Real.log m / m) atTop (𝓝 0))
    {d₀ : ℕ} (hd₀ : 1 ≤ d₀)
    (hw_mono : (∀ m₁ m₂, d₀ ≤ m₁ → m₁ ≤ m₂ → w m₁ ≤ w m₂) ∨
      (∀ m₁ m₂, d₀ ≤ m₁ → m₁ ≤ m₂ → w m₂ ≤ w m₁))
    {d p q : ℕ → ℕ} {α : ℕ → AlgebraicClosure ℚ}
    (hd_prime : ∀ i, (d i).Prime) (hd_strict : StrictMono d)
    (hp_prime : ∀ i, (p i).Prime) (hq_prime : ∀ i, (q i).Prime)
    (hα : ∀ i, (α i) ^ (d i) = (p i : AlgebraicClosure ℚ) / (q i : AlgebraicClosure ℚ))
    (hn_neg1 : d₀ ≤ d 0)
    (hn1 : ∀ i, 4 * Real.exp ((N₀ * d i : ℝ) / w (N₀ * explicitDegBound w d i) * c) ≤
      Real.exp ((N₀ * d (i + 1) : ℝ) / w (N₀ * explicitDegBound w d (i + 1)) * c))
    (hn2 : ∀ i, Real.exp ((N₀ * d i : ℝ) / w (N₀ * explicitDegBound w d i) * c) ≤ p i ∧
      (p i : ℝ) ≤ 2 * Real.exp ((N₀ * d i : ℝ) / w (N₀ * explicitDegBound w d i) * c))
    (hn3 : ∀ i, p i < q i ∧ q i < 2 * p i)
    (hmain_ext : (Tendsto w atTop (𝓝 0) ∨ Tendsto w atTop atTop) →
      ∀ s ∈ Finset.Icc 1 M, ∀ ε > 0, ∀ᶠ i : ℕ in atTop,
        target - ε ≤ w (s * explicitDegBound w d i) / w (N₀ * explicitDegBound w d i) *
          ((N₀ : ℝ) * ((d i : ℝ) - 1) / ((s * d i : ℝ) - 1)) * c)
    (hmain_pos : (∃ L_w > 0, Tendsto w atTop (𝓝 L_w)) → target ≤ (N₀ : ℝ) / (M : ℝ) * c) :
    ENNReal.ofReal target ≤
      Height.northcottNumber (Height.boundedDegreeSet (kummerLimit α) M) (weightedHeight w) := by
  let D := explicitDegBound w d
  obtain ⟨_, _, hpq_distinct⟩ := prime_seq_strict_and_distinct hn1 hn2 hn3
  have hd_top : Tendsto d atTop atTop := hd_strict.tendsto_atTop
  rw [boundedDegreeSet_kummerLimit_eq_iUnion α M]
  refine Height.ofReal_le_northcottNumber_iUnion_of_eventually
    (fun _ _ hij ↦ Height.boundedDegreeSet_mono_field (kummerField_mono α hij) M)
    (fun i ↦ hasNorthcottSetProperty_weightedHeight_boundedDegree_of_finiteDimensional
      (kummerField α i) M (fun _ hd ↦ hw.pos hd))
    fun ε hε ↦ ?_
  have hev_ndvd := eventually_not_dvd_discr_kummerField hc hN₀ hw hw1 hd₀ hw_mono
    hd_prime hd_strict hn_neg1 hp_prime hq_prime hα hn1 hn2 hn3
  have hev_Md : ∀ᶠ i : ℕ in atTop, M < d i := (tendsto_atTop.mp hd_top (M + 1)).mono fun _ h ↦ h
  have hlogMd_lim := tendsto_weight_mul_log_div_zero hw hw1 hd₀ hw_mono hN₀ hd_prime hd_strict
    hn_neg1 M hM
  have hev_nonneg : ∀ᶠ i : ℕ in atTop,
      Real.log (M * d i : ℝ) ≤ 2 * (N₀ : ℝ) * ((d i : ℝ) - 1) / w (N₀ * D i) * c := by
    filter_upwards [(tendsto_order.mp hlogMd_lim).2 c hc] with i hi
    have hwD_pos : 0 < w (N₀ * D i) :=
      hw.pos (Nat.mul_pos (by omega : 0 < N₀) (explicitDegBound_pos w (fun j ↦ (hd_prime j).pos) i))
    have hd_rpos : (0 : ℝ) < d i := Nat.cast_pos.mpr (hd_prime i).pos
    have hN₀_rpos : (0 : ℝ) < N₀ := Nat.cast_pos.mpr (by omega)
    have h2d : (d i : ℝ) ≤ 2 * ((d i : ℝ) - 1) := by
      have : (2 : ℝ) ≤ d i := by exact_mod_cast (hd_prime i).two_le
      linarith
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (N₀ : ℝ) * (d i : ℝ))] at hi
    rw [div_mul_eq_mul_div, le_div_iff₀ hwD_pos]
    have := mul_le_mul_of_nonneg_left h2d (mul_nonneg hN₀_rpos.le hc.le)
    linarith
  have hextreme :
      (Tendsto w atTop (𝓝 0) ∨ Tendsto w atTop atTop) →
      (∀ i s a, 1 ≤ s → s * d i ≤ deg a → deg a ≤ s * ∏ j : Fin (i + 1), d j →
        w (s * D i) ≤ w (deg a) ∧ w (s * D i) ≤ w (s * d i)) →
      ∀ᶠ i : ℕ in atTop, ∀ a ∈ Height.boundedDegreeSet (kummerField α (i + 1)) M \
        Height.boundedDegreeSet (kummerField α i) M, target - ε ≤ weightedHeight w a := by
    intro hext hw_cmp
    have hev_main : ∀ᶠ i : ℕ in atTop, ∀ s ∈ Finset.Icc 1 M,
        target - ε / 2 ≤ w (s * D i) / w (N₀ * D i) *
          ((N₀ : ℝ) * ((d i : ℝ) - 1) / ((s * d i : ℝ) - 1)) * c :=
      (Filter.eventually_all_finset (Finset.Icc 1 M)).mpr
        fun s hs ↦ hmain_ext hext s hs (ε / 2) (half_pos hε)
    obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hw1).2 (ε / 2) (half_pos hε))
    filter_upwards [hev_ndvd, hev_Md, hev_nonneg, hev_main, tendsto_atTop.mp hd_top M₁] with
      i ⟨hp_nd, hq_nd⟩ hMd hnn hmain hdM₁ a ⟨ha_in, ha_out⟩
    obtain ⟨s, hs1, hsM, hsd_deg, hdeg_prod, hsil⟩ := kummer_shell_absLogHeight₁_gt
      hd_prime hd_strict hp_prime hq_prime hα hpq_distinct (fun j ↦ (hn2 j).1)
      (fun j ↦ (hn3 j).1) hMd hp_nd hq_nd ha_in ha_out
    obtain ⟨hw_deg_ge, hw_sd_ge⟩ := hw_cmp i s a hs1 hsd_deg hdeg_prod
    have hs_rpos : (0 : ℝ) < s := Nat.cast_pos.mpr hs1
    have hd_rpos : (0 : ℝ) < d i := Nat.cast_pos.mpr (hd_prime i).pos
    obtain ⟨hsd1_pos, h2sd, hlog_nn⟩ := mul_sub_one_bounds hs1 (hd_prime i).two_le
    have hdiff_nn : 0 ≤ 2 * (N₀ : ℝ) * ((d i : ℝ) - 1) / w (N₀ * D i) * c -
        Real.log (s * d i : ℝ) := by
      have : Real.log (s * d i : ℝ) ≤ Real.log (M * d i : ℝ) :=
        Real.log_le_log (by positivity) (by gcongr)
      linarith
    have hhw_gt : w (s * D i) * (1 / (2 * ((s * d i : ℝ) - 1)) *
        (2 * (N₀ : ℝ) * ((d i : ℝ) - 1) / w (N₀ * D i) * c - Real.log (s * d i : ℝ))) <
        weightedHeight w a := by
      rw [weightedHeight_def]
      calc _ ≤ w (deg a) * (1 / (2 * ((s * d i : ℝ) - 1)) *
              (2 * (N₀ : ℝ) * ((d i : ℝ) - 1) / w (N₀ * D i) * c - Real.log (s * d i : ℝ))) :=
            mul_le_mul_of_nonneg_right hw_deg_ge (mul_nonneg (by positivity) hdiff_nn)
        _ < w (deg a) * NumberField.absLogHeight₁ a :=
            mul_lt_mul_of_pos_left hsil (hw.pos (one_le_deg a))
    have hterm1 := hmain s (Finset.mem_Icc.mpr ⟨hs1, hsM⟩)
    have hterm2 : w (s * D i) * Real.log (s * d i : ℝ) / (2 * ((s * d i : ℝ) - 1)) ≤ ε / 2 := by
      have hwsd_nn : 0 ≤ w (s * d i) := (hw.pos (Nat.mul_pos hs1 (hd_prime i).pos)).le
      have h1 : w (s * d i) * Real.log (s * d i : ℝ) / (s * d i : ℝ) < ε / 2 := by
        simpa [Nat.cast_mul] using hM₁ (s * d i) (hdM₁.trans (Nat.le_mul_of_pos_left _ hs1))
      calc w (s * D i) * Real.log (s * d i : ℝ) / (2 * ((s * d i : ℝ) - 1))
          ≤ w (s * d i) * Real.log (s * d i : ℝ) / (s * d i : ℝ) := by gcongr
        _ ≤ ε / 2 := h1.le
    have halg : w (s * D i) * (1 / (2 * ((s * d i : ℝ) - 1)) *
        (2 * (N₀ : ℝ) * ((d i : ℝ) - 1) / w (N₀ * D i) * c - Real.log (s * d i : ℝ))) =
        w (s * D i) / w (N₀ * D i) * ((N₀ : ℝ) * ((d i : ℝ) - 1) / ((s * d i : ℝ) - 1)) * c -
          w (s * D i) * Real.log (s * d i : ℝ) / (2 * ((s * d i : ℝ) - 1)) := by
      field_simp [hsd1_pos.ne']
    linarith
  rcases isWeight_tendsto_trichotomy hw hd₀ hw_mono with
    ⟨ht0, hdec⟩ | ⟨L_w, hLw_pos, hLw_lim⟩ | ⟨htop, hinc⟩
  · refine hextreme (.inl ht0) fun i s a hs1 hsd_deg hdeg_prod ↦ ?_
    have hDi : D i = ∏ j : Fin (i + 1), d j := explicitDegBound_of_tendsto_zero ht0 d i
    have hd₀_sd : d₀ ≤ s * d i :=
      hn_neg1.trans ((hd_strict.monotone (Nat.zero_le i)).trans (Nat.le_mul_of_pos_left _ hs1))
    have hle_D := Nat.mul_le_mul_left s (le_explicitDegBound w (fun j ↦ (hd_prime j).one_le) i)
    exact ⟨hdec _ _ (hd₀_sd.trans hsd_deg) (hDi ▸ hdeg_prod), hdec _ _ hd₀_sd hle_D⟩
  · exact kummerLimit_northcottNumber_ge_pos_lim hc hLw_pos hN₀ hM hw hLw_lim hd_prime hd_strict
      hp_prime hq_prime hα hpq_distinct (fun j ↦ (hn2 j).1) (fun j ↦ (hn3 j).1) hev_ndvd
      (hmain_pos ⟨L_w, hLw_pos, hLw_lim⟩) hε
  · have hnot0 : ¬ Tendsto w atTop (𝓝 0) := fun ht0 ↦ not_tendsto_nhds_of_tendsto_atTop htop 0 ht0
    refine hextreme (.inr htop) fun i s a hs1 hsd_deg _ ↦ ?_
    have hd₀_sd : d₀ ≤ s * d i :=
      hn_neg1.trans ((hd_strict.monotone (Nat.zero_le i)).trans (Nat.le_mul_of_pos_left _ hs1))
    rw [show D i = d i from explicitDegBound_of_not_tendsto_zero hnot0 d i]
    exact ⟨hinc _ _ hd₀_sd hsd_deg, le_rfl⟩

private lemma kummerLimit_northcottNumber_le
    {c ρ : ℝ} (hc : 0 < c) (hρ : 0 < ρ)
    {N₀ M : ℕ} (hN₀ : 1 ≤ N₀) (hM : 1 ≤ M)
    {w : ℕ → ℝ} (hw : IsWeight w)
    (hw1 : Tendsto (fun m : ℕ ↦ w m * Real.log m / m) atTop (𝓝 0))
    {d₀ : ℕ} (hd₀ : 1 ≤ d₀)
    (hw_mono : (∀ m₁ m₂, d₀ ≤ m₁ → m₁ ≤ m₂ → w m₁ ≤ w m₂) ∨
      (∀ m₁ m₂, d₀ ≤ m₁ → m₁ ≤ m₂ → w m₂ ≤ w m₁))
    {d p q : ℕ → ℕ} {α : ℕ → AlgebraicClosure ℚ}
    (hd_prime : ∀ i, (d i).Prime) (hd_strict : StrictMono d)
    (hp_prime : ∀ i, (p i).Prime) (hq_prime : ∀ i, (q i).Prime)
    (hα : ∀ i, (α i) ^ (d i) = (p i : AlgebraicClosure ℚ) / (q i : AlgebraicClosure ℚ))
    (hn_neg1 : d₀ ≤ d 0)
    (hn1 : ∀ i, 4 * Real.exp ((N₀ * d i : ℝ) / w (N₀ * explicitDegBound w d i) * c) ≤
      Real.exp ((N₀ * d (i + 1) : ℝ) / w (N₀ * explicitDegBound w d (i + 1)) * c))
    (hn2 : ∀ i, Real.exp ((N₀ * d i : ℝ) / w (N₀ * explicitDegBound w d i) * c) ≤ p i ∧
      (p i : ℝ) ≤ 2 * Real.exp ((N₀ * d i : ℝ) / w (N₀ * explicitDegBound w d i) * c))
    (hn3 : ∀ i, p i < q i ∧ q i < 2 * p i)
    (hn4 : Tendsto w atTop (𝓝 0) →
      Tendsto (fun i ↦ ((i + 1 : ℕ) : ℝ) * w (N₀ * explicitDegBound w d (i + 1)) /
        w (N₀ * explicitDegBound w d i)) atTop (𝓝 0))
    (hρ_lim : Tendsto (fun i ↦ w (M * explicitDegBound w d i) / w (N₀ * explicitDegBound w d i))
      atTop (𝓝 ρ)) :
    Height.northcottNumber (Height.boundedDegreeSet (kummerLimit α) M) (weightedHeight w) ≤
      ENNReal.ofReal ((N₀ : ℝ) / (M : ℝ) * ρ * c) := by
  let D := explicitDegBound w d
  obtain ⟨_, hp_strict, hpq_distinct⟩ := prime_seq_strict_and_distinct hn1 hn2 hn3
  have hpq_ne : ∀ i, p i ≠ q i := fun i ↦ hpq_distinct i i
  have hd_top : Tendsto d atTop atTop := hd_strict.tendsto_atTop
  have htarget_nn : 0 ≤ (N₀ : ℝ) / (M : ℝ) * ρ * c := by positivity
  by_cases ht0 : Tendsto w atTop (𝓝 0)
  · have hdec : ∀ m₁ m₂, d₀ ≤ m₁ → m₁ ≤ m₂ → w m₂ ≤ w m₁ := by
      rcases hw_mono with hinc | hdec
      · exact absurd hinc (fun h ↦ not_inc_of_tendsto_zero hw hd₀ ht0 h)
      · exact hdec
    have hD_eq : ∀ i, D i = ∏ j : Fin (i + 1), d j := fun i ↦
      explicitDegBound_of_tendsto_zero ht0 d i
    have hex_γ : ∀ i : ℕ, ∃ g : AlgebraicClosure ℚ, g ^ M = ∏ j : Fin (i + 1), α j :=
      fun i ↦ IsAlgClosed.exists_pow_nat_eq _ (by omega)
    let γ : ℕ → AlgebraicClosure ℚ := fun i ↦ Classical.choose (hex_γ i)
    have hγ_pow : ∀ i, (γ i) ^ M = ∏ j : Fin (i + 1), α j := fun i ↦ Classical.choose_spec (hex_γ i)
    have hγ_mem : ∀ i, γ i ∈ Height.boundedDegreeSet (kummerLimit α) M := fun i ↦
      mem_boundedDegreeSet_of_pow_mem hM (hγ_pow i ▸ prod_mem fun j _ ↦
        kummerField_le_kummerLimit α (i + 1) (mem_kummerField_of_lt α j.isLt))
    have hγ_deg : ∀ i, deg (γ i) = M * D i := fun i ↦ by
      rw [hD_eq i]
      exact deg_root_prod_kummer hd_prime hd_strict hp_prime hq_prime hα hpq_distinct
        hp_strict.injective hM i (hγ_pow i)
    have hD_strict : StrictMono D := strictMono_nat_of_lt_succ fun i ↦ by
      rw [hD_eq i, hD_eq (i + 1), show (∏ j : Fin (i + 1 + 1), d j) =
        (∏ j : Fin (i + 1), d j) * d (i + 1) from Fin.prod_univ_castSucc _]
      exact lt_mul_of_one_lt_right (Finset.prod_pos fun j _ ↦ (hd_prime j).pos)
        (hd_prime (i + 1)).one_lt
    have hγ_inj : Function.Injective γ := fun a b hab ↦
      hD_strict.injective (Nat.eq_of_mul_eq_mul_left (by omega : 0 < M)
        (by rw [← hγ_deg a, ← hγ_deg b, hab]))
    refine northcottNumber_le_ofReal_of_eventually_lt_of_injective htarget_nn hγ_inj hγ_mem
      fun C hC ↦ ?_
    have hρ_succ : Tendsto (fun k ↦ w (M * D (k + 1)) / w (N₀ * D (k + 1))) atTop (𝓝 ρ) :=
      hρ_lim.comp (tendsto_add_atTop_nat 1)
    have hwND_pos : ∀ k, 0 < w (N₀ * D k) := fun k ↦
      hw.pos (Nat.mul_pos (by omega : 0 < N₀) (explicitDegBound_pos w (fun j ↦ (hd_prime j).pos) k))
    have hlim_k2 : Tendsto (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * w (N₀ * D (k + 1))) atTop (𝓝 0) := by
      have hhi : Tendsto (fun k : ℕ ↦
          ((k + 1 : ℕ) : ℝ) * w (N₀ * D (k + 1)) / w (N₀ * D k) * (2 * w (N₀ * D 0)))
          atTop (𝓝 0) := by simpa [D] using (hn4 ht0).mul_const (2 * w (N₀ * D 0))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi
        (Filter.Eventually.of_forall fun k ↦ mul_nonneg (Nat.cast_nonneg _) (hwND_pos (k + 1)).le)
        (Filter.Eventually.of_forall fun k ↦ ?_)
      have hwDk_le : w (N₀ * D k) ≤ w (N₀ * D 0) := hdec _ _
        (hn_neg1.trans (explicitDegBound_zero w d ▸ Nat.le_mul_of_pos_left _ hN₀))
        (Nat.mul_le_mul_left N₀ (hD_strict.monotone (Nat.zero_le k)))
      have hk2_le : ((k + 2 : ℕ) : ℝ) ≤ 2 * ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hw1_nn : 0 ≤ w (N₀ * D (k + 1)) := (hwND_pos (k + 1)).le
      have hwDk_pos := hwND_pos k
      calc ((k + 2 : ℕ) : ℝ) * w (N₀ * D (k + 1))
          ≤ (2 * ((k + 1 : ℕ) : ℝ)) * w (N₀ * D (k + 1)) := by gcongr
        _ = (((k + 1 : ℕ) : ℝ) * w (N₀ * D (k + 1)) / w (N₀ * D k)) * (2 * w (N₀ * D k)) := by
            field_simp [hwDk_pos.ne']
        _ ≤ (((k + 1 : ℕ) : ℝ) * w (N₀ * D (k + 1)) / w (N₀ * D k)) * (2 * w (N₀ * D 0)) := by
            gcongr
    have hlim_tot : Tendsto (fun k : ℕ ↦
        (N₀ : ℝ) / (M : ℝ) * (w (M * D (k + 1)) / w (N₀ * D (k + 1))) * c +
        (((k + 1 : ℕ) : ℝ) * w (N₀ * D (k + 1)) / w (N₀ * D k)) *
          (w (M * D (k + 1)) / w (N₀ * D (k + 1))) * ((N₀ : ℝ) / (M : ℝ) * c) +
        (((k + 2 : ℕ) : ℝ) * w (N₀ * D (k + 1))) *
          (w (M * D (k + 1)) / w (N₀ * D (k + 1))) * (Real.log 4 / M))
        atTop (𝓝 ((N₀ : ℝ) / (M : ℝ) * ρ * c)) := by
      have h1 := (hρ_succ.const_mul ((N₀ : ℝ) / (M : ℝ))).mul_const c
      have h2 := ((hn4 ht0).mul hρ_succ).mul_const ((N₀ : ℝ) / (M : ℝ) * c)
      have h3 := (hlim_k2.mul hρ_succ).mul_const (Real.log 4 / M)
      simpa [D] using (h1.add h2).add h3
    obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hlim_tot).2 C hC)
    filter_upwards [Filter.eventually_ge_atTop (K₀ + 1)] with i hi
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    have hterm_j : ∀ j : ℕ, NumberField.absLogHeight₁ (α j) <
        (N₀ : ℝ) * c / w (N₀ * D j) + Real.log 4 := fun j ↦ by
      rw [absLogHeight₁_kummer_root (hd_prime j).pos (hp_prime j) (hq_prime j) (hn3 j).1 (hα j)]
      have hq_lt := log_q_lt_of_n2_n3 (Real.exp_pos _) (hq_prime j).pos (hn2 j).2 (hn3 j).2
      rw [Real.log_exp] at hq_lt
      have hd_rpos : (0 : ℝ) < d j := Nat.cast_pos.mpr (hd_prime j).pos
      have hlog4_le : Real.log 4 / (d j : ℝ) ≤ Real.log 4 :=
        div_le_self (Real.log_nonneg (by norm_num)) (by exact_mod_cast (hd_prime j).one_le)
      calc Real.log (q j) / (d j : ℝ)
          < ((N₀ * d j : ℝ) / w (N₀ * D j) * c + Real.log 4) / (d j : ℝ) := by gcongr
        _ = (N₀ : ℝ) * c / w (N₀ * D j) + Real.log 4 / (d j : ℝ) := by field_simp [hd_rpos.ne']
        _ ≤ (N₀ : ℝ) * c / w (N₀ * D j) + Real.log 4 := by linarith
    have hsum_lt : ∑ j : Fin (k + 2), NumberField.absLogHeight₁ (α j) <
        (N₀ : ℝ) * c / w (N₀ * D (k + 1)) +
        ((k + 1 : ℕ) : ℝ) * ((N₀ : ℝ) * c / w (N₀ * D k)) +
        ((k + 2 : ℕ) : ℝ) * Real.log 4 := by
      have h1 := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset (Fin (k + 2))))
        Finset.univ_nonempty fun j _ ↦ hterm_j j
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Fin.sum_univ_castSucc (f := fun j : Fin (k + 2) ↦
          (N₀ : ℝ) * c / w (N₀ * D j))] at h1
      simp only [Fin.val_castSucc, Fin.val_last] at h1
      have hprev : ∑ j : Fin (k + 1), (N₀ : ℝ) * c / w (N₀ * D j) ≤
          ((k + 1 : ℕ) : ℝ) * ((N₀ : ℝ) * c / w (N₀ * D k)) := by
        calc ∑ j : Fin (k + 1), (N₀ : ℝ) * c / w (N₀ * D j)
            ≤ ∑ _j : Fin (k + 1), (N₀ : ℝ) * c / w (N₀ * D k) := Finset.sum_le_sum fun j _ ↦ by
              have hw_le : w (N₀ * D k) ≤ w (N₀ * D j) := hdec _ _
                (hn_neg1.trans ((hd_strict.monotone (Nat.zero_le _)).trans
                  ((le_explicitDegBound w (fun r ↦ (hd_prime r).one_le) j).trans
                    (Nat.le_mul_of_pos_left _ hN₀))))
                (Nat.mul_le_mul_left N₀ (hD_strict.monotone (Nat.le_of_lt_succ j.isLt)))
              have := hwND_pos k; gcongr
          _ = ((k + 1 : ℕ) : ℝ) * ((N₀ : ℝ) * c / w (N₀ * D k)) := by simp
      linarith
    have hhw_lt : weightedHeight w (γ (k + 1)) <
        (N₀ : ℝ) / (M : ℝ) * (w (M * D (k + 1)) / w (N₀ * D (k + 1))) * c +
        (((k + 1 : ℕ) : ℝ) * w (N₀ * D (k + 1)) / w (N₀ * D k)) *
          (w (M * D (k + 1)) / w (N₀ * D (k + 1))) * ((N₀ : ℝ) / (M : ℝ) * c) +
        (((k + 2 : ℕ) : ℝ) * w (N₀ * D (k + 1))) *
          (w (M * D (k + 1)) / w (N₀ * D (k + 1))) * (Real.log 4 / M) := by
      rw [weightedHeight_def, hγ_deg (k + 1),
        absLogHeight₁_root_eq_div (by omega : 0 < M) (hγ_pow (k + 1))]
      have hle_sum := absLogHeight₁_finset_prod_le Finset.univ (fun j : Fin (k + 2) ↦ α j)
      have hM_rpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
      have hwM1_pos : 0 < w (M * D (k + 1)) :=
        hw.pos (Nat.mul_pos (by omega : 0 < M)
          (explicitDegBound_pos w (fun r ↦ (hd_prime r).pos) (k + 1)))
      refine lt_of_lt_of_eq (mul_lt_mul_of_pos_left
        (div_lt_div_of_pos_right (lt_of_le_of_lt hle_sum hsum_lt) hM_rpos) hwM1_pos) ?_
      field_simp [hM_rpos.ne', (hwND_pos (k + 1)).ne']
    exact hhw_lt.trans (hK₀ k (by omega))
  · have hex_β : ∀ i : ℕ, ∃ b : AlgebraicClosure ℚ, b ^ M = α i :=
      fun i ↦ IsAlgClosed.exists_pow_nat_eq (α i) (by omega)
    let β : ℕ → AlgebraicClosure ℚ := fun i ↦ Classical.choose (hex_β i)
    have hβ_pow : ∀ i, (β i) ^ M = α i := fun i ↦ Classical.choose_spec (hex_β i)
    have hβ_mem : ∀ i, β i ∈ Height.boundedDegreeSet (kummerLimit α) M := fun i ↦
      mem_boundedDegreeSet_of_pow_mem hM (hβ_pow i ▸
        kummerField_le_kummerLimit α (i + 1) (mem_kummerField_succ_self α i))
    have hβ_deg : ∀ i, deg (β i) = M * d i := fun i ↦
      deg_kummer_root (hp_prime i) (hq_prime i) (hpq_ne i)
        (Nat.mul_pos (by omega : 0 < M) (hd_prime i).pos) (by rw [pow_mul, hβ_pow i, hα i])
    have hβ_inj : Function.Injective β := fun a b hab ↦
      hd_strict.injective (Nat.eq_of_mul_eq_mul_left (by omega : 0 < M)
        (by rw [← hβ_deg a, ← hβ_deg b, hab]))
    refine northcottNumber_le_ofReal_of_eventually_lt_of_injective htarget_nn hβ_inj hβ_mem
      fun C hC ↦ ?_
    have hMd_top : Tendsto (fun i ↦ M * d i) atTop atTop :=
      tendsto_atTop_mono (fun i ↦ Nat.le_mul_of_pos_left (d i) hM) hd_top
    have hlim_tot : Tendsto (fun i ↦
        (N₀ : ℝ) / (M : ℝ) * (w (M * D i) / w (N₀ * D i)) * c +
        w (M * d i) / (M * d i : ℝ) * Real.log 4) atTop (𝓝 ((N₀ : ℝ) / (M : ℝ) * ρ * c)) := by
      have h1 := (hρ_lim.const_mul ((N₀ : ℝ) / (M : ℝ))).mul_const c
      have h2 : Tendsto (fun i ↦ w (M * d i) / (M * d i : ℝ) * Real.log 4) atTop (𝓝 0) := by
        simpa [Function.comp_def, Nat.cast_mul] using
          ((tendsto_weight_div_id_zero hw hw1).comp hMd_top).mul_const (Real.log 4)
      simpa using h1.add h2
    filter_upwards [(tendsto_order.mp hlim_tot).2 C hC] with i hi
    have hDi_eq : D i = d i := explicitDegBound_of_not_tendsto_zero ht0 d i
    have hM_rpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
    have hd_rpos : (0 : ℝ) < d i := Nat.cast_pos.mpr (hd_prime i).pos
    have hw_pos : 0 < w (M * d i) := hw.pos (Nat.mul_pos (by omega : 0 < M) (hd_prime i).pos)
    have hq_lt := log_q_lt_of_n2_n3 (Real.exp_pos _) (hq_prime i).pos (hn2 i).2 (hn3 i).2
    rw [Real.log_exp] at hq_lt
    have hβ_h : NumberField.absLogHeight₁ (β i) = Real.log (q i) / (M * d i : ℝ) := by
      rw [absLogHeight₁_root_eq_div (by omega : 0 < M) (hβ_pow i),
        absLogHeight₁_kummer_root (hd_prime i).pos (hp_prime i) (hq_prime i) (hn3 i).1 (hα i),
        div_div, mul_comm (d i : ℝ)]
    have hhw_lt : weightedHeight w (β i) <
        (N₀ : ℝ) / (M : ℝ) * (w (M * D i) / w (N₀ * D i)) * c +
        w (M * d i) / (M * d i : ℝ) * Real.log 4 := by
      rw [weightedHeight_def, hβ_deg i, hβ_h]
      calc w (M * d i) * (Real.log (q i) / (M * d i : ℝ))
          < w (M * d i) * (((N₀ * d i : ℝ) / w (N₀ * D i) * c + Real.log 4) / (M * d i : ℝ)) := by
            gcongr
        _ = (N₀ : ℝ) / (M : ℝ) * (w (M * D i) / w (N₀ * D i)) * c +
              w (M * d i) / (M * d i : ℝ) * Real.log 4 := by
            rw [hDi_eq]; field_simp [hM_rpos.ne', hd_rpos.ne']
    exact hhw_lt.trans hi

/-! ### Explicit and existential Kummer Northcott-number theorems -/

private lemma northcottNumber_kummerLimit_boundedDegree_eq_of_no_cond2
    {c : ℝ} (hc : 0 < c) {N : ℕ} (hN : 1 ≤ N)
    {w : ℕ → ℝ} (hw : IsWeight w)
    (hw1 : Tendsto (fun m : ℕ ↦ w m * Real.log m / m) atTop (𝓝 0))
    {d₀ : ℕ} (hd₀ : 1 ≤ d₀)
    (hw_mono : (∀ m₁ m₂, d₀ ≤ m₁ → m₁ ≤ m₂ → w m₁ ≤ w m₂) ∨
      (∀ m₁ m₂, d₀ ≤ m₁ → m₁ ≤ m₂ → w m₂ ≤ w m₁))
    (hcond2 : N = 1 ∨ (∃ L_w > 0, Tendsto w atTop (𝓝 L_w)) ∨
      ∀ m₁ m₂, d₀ ≤ m₁ → m₁ ≤ m₂ → w m₂ / m₂ ≤ w m₁ / m₁)
    {d p q : ℕ → ℕ} {α : ℕ → AlgebraicClosure ℚ}
    (hd_prime : ∀ i, (d i).Prime) (hd_strict : StrictMono d)
    (hp_prime : ∀ i, (p i).Prime) (hq_prime : ∀ i, (q i).Prime)
    (hα : ∀ i, (α i) ^ (d i) = (p i : AlgebraicClosure ℚ) / (q i : AlgebraicClosure ℚ))
    (hn_neg1 : d₀ ≤ d 0)
    (hn1 : ∀ i, 4 * Real.exp ((N * d i : ℝ) / w (N * explicitDegBound w d i) * c) ≤
      Real.exp ((N * d (i + 1) : ℝ) / w (N * explicitDegBound w d (i + 1)) * c))
    (hn2 : ∀ i, Real.exp ((N * d i : ℝ) / w (N * explicitDegBound w d i) * c) ≤ p i ∧
      (p i : ℝ) ≤ 2 * Real.exp ((N * d i : ℝ) / w (N * explicitDegBound w d i) * c))
    (hn3 : ∀ i, p i < q i ∧ q i < 2 * p i)
    (hn4 : Tendsto w atTop (𝓝 0) →
      Tendsto (fun i ↦ ((i + 1 : ℕ) : ℝ) * w (N * explicitDegBound w d (i + 1)) /
        w (N * explicitDegBound w d i)) atTop (𝓝 0)) :
    Height.northcottNumber (Height.boundedDegreeSet (kummerLimit α) N) (weightedHeight w) =
      ENNReal.ofReal c := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlower : ENNReal.ofReal c ≤
      Height.northcottNumber (Height.boundedDegreeSet (kummerLimit α) N) (weightedHeight w) := by
    refine kummerLimit_northcottNumber_ge hc hN hN hw hw1 hd₀ hw_mono
      hd_prime hd_strict hp_prime hq_prime hα hn_neg1 hn1 hn2 hn3 ?_
      (fun _ ↦ by rw [div_self hN_ne, one_mul])
    intro hext s hs ε hε
    obtain ⟨hs1, hsN⟩ := Finset.mem_Icc.mp hs
    have hcond2' : N = 1 ∨ ∀ m₁ m₂, d₀ ≤ m₁ → m₁ ≤ m₂ → w m₂ / m₂ ≤ w m₁ / m₁ := by
      rcases hcond2 with h | ⟨L, hL, hlim⟩ | h
      · exact .inl h
      · rcases hext with ht0 | htop
        · exact absurd (tendsto_nhds_unique hlim ht0) hL.ne'
        · exact absurd hlim (not_tendsto_nhds_of_tendsto_atTop htop L)
      · exact .inr h
    have hlim_sd : Tendsto (fun i : ℕ ↦
        (s : ℝ) * ((d i : ℝ) - 1) / ((s * d i : ℝ) - 1) * c) atTop (𝓝 c) := by
      have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h := ((tendsto_sub_one_div_mul_sub_one (fun j ↦ (hd_prime j).pos)
        hd_strict.tendsto_atTop hs1).const_mul (s : ℝ)).mul_const c
      simpa [mul_div_assoc, mul_inv_cancel₀ hs_ne] using h
    filter_upwards [(tendsto_order.mp hlim_sd).1 (c - ε) (by linarith)] with i hi
    have hwND_pos : 0 < w (N * explicitDegBound w d i) :=
      hw.pos (Nat.mul_pos (by omega : 0 < N) (explicitDegBound_pos w (fun j ↦ (hd_prime j).pos) i))
    have hN_rpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hw_ratio : (s : ℝ) / (N : ℝ) ≤
        w (s * explicitDegBound w d i) / w (N * explicitDegBound w d i) := by
      rcases hcond2' with rfl | hanti
      · have hs_eq : s = 1 := by omega
        subst hs_eq; rw [Nat.cast_one, div_self one_ne_zero, div_self hwND_pos.ne']
      · have hd₀_sD : d₀ ≤ s * explicitDegBound w d i :=
          hn_neg1.trans ((hd_strict.monotone (Nat.zero_le i)).trans
            ((le_explicitDegBound w (fun j ↦ (hd_prime j).one_le) i).trans
              (Nat.le_mul_of_pos_left _ hs1)))
        have hanti' := hanti (s * explicitDegBound w d i) (N * explicitDegBound w d i)
          hd₀_sD (Nat.mul_le_mul_right _ hsN)
        have hDi_pos : (0 : ℝ) < explicitDegBound w d i :=
          Nat.cast_pos.mpr (explicitDegBound_pos w (fun j ↦ (hd_prime j).pos) i)
        have hs_rpos : (0 : ℝ) < s := Nat.cast_pos.mpr hs1
        rw [Nat.cast_mul, Nat.cast_mul, div_le_div_iff₀ (by positivity) (by positivity)] at hanti'
        rw [div_le_div_iff₀ hN_rpos hwND_pos]; nlinarith
    have hdi1_nn : 0 ≤ (d i : ℝ) - 1 := by
      have : (1 : ℝ) ≤ d i := by exact_mod_cast (hd_prime i).one_le
      linarith
    obtain ⟨hsd1_pos, _, _⟩ := mul_sub_one_bounds hs1 (hd_prime i).two_le
    have hstep : (s : ℝ) * ((d i : ℝ) - 1) / ((s * d i : ℝ) - 1) * c ≤
        w (s * explicitDegBound w d i) / w (N * explicitDegBound w d i) *
          ((N : ℝ) * ((d i : ℝ) - 1) / ((s * d i : ℝ) - 1)) * c := by
      have heq : (s : ℝ) / (N : ℝ) * ((N : ℝ) * ((d i : ℝ) - 1) / ((s * d i : ℝ) - 1)) * c =
          (s : ℝ) * ((d i : ℝ) - 1) / ((s * d i : ℝ) - 1) * c := by field_simp [hN_ne]
      rw [← heq]; gcongr
    linarith
  have hupper :
      Height.northcottNumber (Height.boundedDegreeSet (kummerLimit α) N) (weightedHeight w) ≤
        ENNReal.ofReal c := by
    have h1 := kummerLimit_northcottNumber_le hc zero_lt_one hN hN hw hw1 hd₀ hw_mono
      hd_prime hd_strict hp_prime hq_prime hα hn_neg1 hn1 hn2 hn3 hn4
      (tendsto_const_nhds.congr fun i ↦ (div_self (hw.pos (Nat.mul_pos (by omega : 0 < N)
        (explicitDegBound_pos w (fun j ↦ (hd_prime j).pos) i))).ne').symm)
    simpa [div_self hN_ne] using h1
  exact le_antisymm hupper hlower

/-- Explicit Kummer construction of prescribed Northcott numbers: for `c > 0`, `N ≥ 1`, a weight
`w` satisfying `w(m) log(m) / m → 0` and eventual non-increasingness of `w(m) / m` from threshold
`d₀`, and strictly increasing prime sequences `(d_i)`, `(p_i)`, `(q_i)` (`0`-indexed) satisfying
the exponential growth, Bertrand-interval, and decay-ratio conditions, the Kummer limit field
`L = ℚ((p_i/q_i)^{1/d_i} | i ∈ ℕ)` satisfies `Nor(L^(N), h^w) = c`. -/
theorem northcottNumber_kummerLimit_boundedDegree_eq
    {c : ℝ} (hc : 0 < c) {N : ℕ} (hN : 1 ≤ N)
    {w : ℕ → ℝ} (hw : IsWeight w)
    (hw1 : Tendsto (fun m : ℕ ↦ w m * Real.log m / m) atTop (𝓝 0))
    {d₀ : ℕ} (hd₀ : 1 ≤ d₀)
    (hw_mono : (∀ m₁ m₂, d₀ ≤ m₁ → m₁ ≤ m₂ → w m₁ ≤ w m₂) ∨
      (∀ m₁ m₂, d₀ ≤ m₁ → m₁ ≤ m₂ → w m₂ ≤ w m₁))
    (hw_div_anti : ∀ m₁ m₂, d₀ ≤ m₁ → m₁ ≤ m₂ → w m₂ / m₂ ≤ w m₁ / m₁)
    {d p q : ℕ → ℕ} {α : ℕ → AlgebraicClosure ℚ}
    (hd_prime : ∀ i, (d i).Prime) (hd_strict : StrictMono d)
    (hp_prime : ∀ i, (p i).Prime) (hq_prime : ∀ i, (q i).Prime)
    (hα : ∀ i, (α i) ^ (d i) = (p i : AlgebraicClosure ℚ) / (q i : AlgebraicClosure ℚ))
    (hn_neg1 : d₀ ≤ d 0)
    (hn1 : ∀ i, 4 * Real.exp ((N * d i : ℝ) / w (N * explicitDegBound w d i) * c) ≤
      Real.exp ((N * d (i + 1) : ℝ) / w (N * explicitDegBound w d (i + 1)) * c))
    (hn2 : ∀ i, Real.exp ((N * d i : ℝ) / w (N * explicitDegBound w d i) * c) ≤ p i ∧
      (p i : ℝ) ≤ 2 * Real.exp ((N * d i : ℝ) / w (N * explicitDegBound w d i) * c))
    (hn3 : ∀ i, p i < q i ∧ q i < 2 * p i)
    (hn4 : Tendsto w atTop (𝓝 0) →
      Tendsto (fun i ↦ ((i + 1 : ℕ) : ℝ) * w (N * explicitDegBound w d (i + 1)) /
        w (N * explicitDegBound w d i)) atTop (𝓝 0)) :
    Height.northcottNumber (Height.boundedDegreeSet (kummerLimit α) N) (weightedHeight w) =
      ENNReal.ofReal c :=
  northcottNumber_kummerLimit_boundedDegree_eq_of_no_cond2 hc hN hw hw1 hd₀ hw_mono
    (.inr (.inr hw_div_anti)) hd_prime hd_strict hp_prime hq_prime hα hn_neg1 hn1 hn2 hn3 hn4

/-- Explicit Kummer construction in degree `1` without assuming eventual non-increasingness of
`w(m) / m`. -/
theorem northcottNumber_kummerLimit_boundedDegree_eq_of_eq_one
    {c : ℝ} (hc : 0 < c) {w : ℕ → ℝ} (hw : IsWeight w)
    (hw1 : Tendsto (fun m : ℕ ↦ w m * Real.log m / m) atTop (𝓝 0))
    {d₀ : ℕ} (hd₀ : 1 ≤ d₀)
    (hw_mono : (∀ m₁ m₂, d₀ ≤ m₁ → m₁ ≤ m₂ → w m₁ ≤ w m₂) ∨
      (∀ m₁ m₂, d₀ ≤ m₁ → m₁ ≤ m₂ → w m₂ ≤ w m₁))
    {d p q : ℕ → ℕ} {α : ℕ → AlgebraicClosure ℚ}
    (hd_prime : ∀ i, (d i).Prime) (hd_strict : StrictMono d)
    (hp_prime : ∀ i, (p i).Prime) (hq_prime : ∀ i, (q i).Prime)
    (hα : ∀ i, (α i) ^ (d i) = (p i : AlgebraicClosure ℚ) / (q i : AlgebraicClosure ℚ))
    (hn_neg1 : d₀ ≤ d 0)
    (hn1 : ∀ i, 4 * Real.exp ((d i : ℝ) / w (explicitDegBound w d i) * c) ≤
      Real.exp ((d (i + 1) : ℝ) / w (explicitDegBound w d (i + 1)) * c))
    (hn2 : ∀ i, Real.exp ((d i : ℝ) / w (explicitDegBound w d i) * c) ≤ p i ∧
      (p i : ℝ) ≤ 2 * Real.exp ((d i : ℝ) / w (explicitDegBound w d i) * c))
    (hn3 : ∀ i, p i < q i ∧ q i < 2 * p i)
    (hn4 : Tendsto w atTop (𝓝 0) →
      Tendsto (fun i ↦ ((i + 1 : ℕ) : ℝ) * w (explicitDegBound w d (i + 1)) /
        w (explicitDegBound w d i)) atTop (𝓝 0)) :
    Height.northcottNumber (kummerLimit α : Set (AlgebraicClosure ℚ)) (weightedHeight w) =
      ENNReal.ofReal c := by
  rw [← Height.boundedDegreeSet_one]
  refine northcottNumber_kummerLimit_boundedDegree_eq_of_no_cond2 hc le_rfl hw hw1 hd₀ hw_mono
    (.inl rfl) hd_prime hd_strict hp_prime hq_prime hα hn_neg1 ?_ ?_ hn3 ?_
  · simpa using hn1
  · simpa using hn2
  · simpa using hn4

/-- Explicit Kummer construction for weights converging to a positive finite limit `L_w > 0`,
holding for every `N ≥ 1` without assuming eventual non-increasingness of `w(m) / m`. -/
theorem northcottNumber_kummerLimit_boundedDegree_eq_of_tendsto_pos
    {c : ℝ} (hc : 0 < c) {N : ℕ} (hN : 1 ≤ N)
    {w : ℕ → ℝ} (hw : IsWeight w)
    (hw1 : Tendsto (fun m : ℕ ↦ w m * Real.log m / m) atTop (𝓝 0))
    {L_w : ℝ} (hLw_pos : 0 < L_w) (hLw_lim : Tendsto w atTop (𝓝 L_w))
    {d₀ : ℕ} (hd₀ : 1 ≤ d₀)
    (hw_mono : (∀ m₁ m₂, d₀ ≤ m₁ → m₁ ≤ m₂ → w m₁ ≤ w m₂) ∨
      (∀ m₁ m₂, d₀ ≤ m₁ → m₁ ≤ m₂ → w m₂ ≤ w m₁))
    {d p q : ℕ → ℕ} {α : ℕ → AlgebraicClosure ℚ}
    (hd_prime : ∀ i, (d i).Prime) (hd_strict : StrictMono d)
    (hp_prime : ∀ i, (p i).Prime) (hq_prime : ∀ i, (q i).Prime)
    (hα : ∀ i, (α i) ^ (d i) = (p i : AlgebraicClosure ℚ) / (q i : AlgebraicClosure ℚ))
    (hn_neg1 : d₀ ≤ d 0)
    (hn1 : ∀ i, 4 * Real.exp ((N * d i : ℝ) / w (N * d i) * c) ≤
      Real.exp ((N * d (i + 1) : ℝ) / w (N * d (i + 1)) * c))
    (hn2 : ∀ i, Real.exp ((N * d i : ℝ) / w (N * d i) * c) ≤ p i ∧
      (p i : ℝ) ≤ 2 * Real.exp ((N * d i : ℝ) / w (N * d i) * c))
    (hn3 : ∀ i, p i < q i ∧ q i < 2 * p i) :
    Height.northcottNumber (Height.boundedDegreeSet (kummerLimit α) N) (weightedHeight w) =
      ENNReal.ofReal c := by
  have hnot0 : ¬ Tendsto w atTop (𝓝 0) := fun ht0 ↦
    hLw_pos.ne' (tendsto_nhds_unique hLw_lim ht0)
  refine northcottNumber_kummerLimit_boundedDegree_eq_of_no_cond2 hc hN hw hw1 hd₀ hw_mono
    (.inr (.inl ⟨L_w, hLw_pos, hLw_lim⟩)) hd_prime hd_strict hp_prime hq_prime hα hn_neg1 ?_ ?_
    hn3 (fun ht0 ↦ absurd ht0 hnot0)
  · simpa [explicitDegBound_of_not_tendsto_zero hnot0] using hn1
  · simpa [explicitDegBound_of_not_tendsto_zero hnot0] using hn2

/-- Existence of subfields with prescribed bounded-degree `h^w`-Northcott number: for every
`c > 0`, `N ≥ 1`, and weight `w` with `w(m) log(m) / m → 0` and `w(m) / m` eventually
non-increasing, there exists `L ⊆ AlgebraicClosure ℚ` with `Nor(L^(N), h^w) = c`. -/
theorem exists_field_northcottNumber_boundedDegree_eq
    {c : ℝ} (hc : 0 < c) {N : ℕ} (hN : 1 ≤ N)
    {w : ℕ → ℝ} (hw : IsWeight w)
    (hw1 : Tendsto (fun m : ℕ ↦ w m * Real.log m / m) atTop (𝓝 0))
    (hw2 : IsEventuallyNonIncreasing (fun m ↦ w m / m)) :
    ∃ L : IntermediateField ℚ (AlgebraicClosure ℚ),
      Height.northcottNumber (Height.boundedDegreeSet L N) (weightedHeight w) =
        ENNReal.ofReal c := by
  obtain ⟨d₀, hd₀, hw_mono, hw_anti⟩ := exists_weight_mono_anti_threshold hw hw2
  obtain ⟨d, p, q, hd_prime, hd_strict, hp_prime, _, hq_prime, _, _, hd_ge, _,
      hn1, hn2, hn3, hn4⟩ :=
    exists_explicit_prime_sequences hc hN hw hw1 hd₀ hw_mono hw_anti
  obtain ⟨α, hα⟩ := exists_kummer_roots (p := p) (q := q) hd_prime
  exact ⟨kummerLimit α, northcottNumber_kummerLimit_boundedDegree_eq hc hN hw hw1 hd₀ hw_mono
    hw_anti hd_prime hd_strict hp_prime hq_prime hα hd_ge hn1 hn2 hn3 hn4⟩

/-- In degree `1`, eventual non-increasingness of `w(m) / m` is unnecessary for constructing a
subfield `L ⊆ AlgebraicClosure ℚ` with `Nor(L, h^w) = c`. -/
theorem exists_field_northcottNumber_eq_of_no_cond2_one
    {c : ℝ} (hc : 0 < c) {w : ℕ → ℝ} (hw : IsWeight w)
    (hw1 : Tendsto (fun m : ℕ ↦ w m * Real.log m / m) atTop (𝓝 0)) :
    ∃ L : IntermediateField ℚ (AlgebraicClosure ℚ),
      Height.northcottNumber (L : Set (AlgebraicClosure ℚ)) (weightedHeight w) =
        ENNReal.ofReal c := by
  obtain ⟨d₀, hd₀, hw_mono⟩ := exists_weight_mono_threshold hw
  obtain ⟨d, p, q, hd_prime, hd_strict, hp_prime, _, hq_prime, _, _, hd_ge, _,
      hn1, hn2, hn3, hn4⟩ :=
    exists_explicit_prime_sequences_of_no_cond2 hc le_rfl hw hw1 hd₀ hw_mono (.inl rfl)
  obtain ⟨α, hα⟩ := exists_kummer_roots (p := p) (q := q) hd_prime
  exact ⟨kummerLimit α, by
    rw [← Height.boundedDegreeSet_one]
    exact northcottNumber_kummerLimit_boundedDegree_eq_of_no_cond2 hc le_rfl hw hw1 hd₀ hw_mono
      (.inl rfl) hd_prime hd_strict hp_prime hq_prime hα hd_ge hn1 hn2 hn3 hn4⟩

/-- When `w(m) → L_w > 0`, eventual non-increasingness of `w(m) / m` is unnecessary for
constructing a subfield `L ⊆ AlgebraicClosure ℚ` with `Nor(L^(N), h^w) = c`. -/
theorem exists_field_northcottNumber_eq_of_no_cond2_tendsto_pos
    {c : ℝ} (hc : 0 < c) {N : ℕ} (hN : 1 ≤ N)
    {w : ℕ → ℝ} (hw : IsWeight w)
    (hw1 : Tendsto (fun m : ℕ ↦ w m * Real.log m / m) atTop (𝓝 0))
    {L_w : ℝ} (hLw_pos : 0 < L_w) (hLw_lim : Tendsto w atTop (𝓝 L_w)) :
    ∃ L : IntermediateField ℚ (AlgebraicClosure ℚ),
      Height.northcottNumber (Height.boundedDegreeSet L N) (weightedHeight w) =
        ENNReal.ofReal c := by
  obtain ⟨d₀, hd₀, hw_mono⟩ := exists_weight_mono_threshold hw
  obtain ⟨d, p, q, hd_prime, hd_strict, hp_prime, _, hq_prime, _, _, hd_ge, _,
      hn1, hn2, hn3, hn4⟩ :=
    exists_explicit_prime_sequences_of_no_cond2 hc hN hw hw1 hd₀ hw_mono
      (.inr (.inl ⟨L_w, hLw_pos, hLw_lim⟩))
  obtain ⟨α, hα⟩ := exists_kummer_roots (p := p) (q := q) hd_prime
  exact ⟨kummerLimit α, northcottNumber_kummerLimit_boundedDegree_eq_of_no_cond2 hc hN hw hw1 hd₀
    hw_mono (.inr (.inl ⟨L_w, hLw_pos, hLw_lim⟩)) hd_prime hd_strict hp_prime hq_prime hα hd_ge
    hn1 hn2 hn3 hn4⟩

/-! ### Simultaneous bounded-degree Northcott numbers under multiplicative-limit weights -/

/-- Under the hypotheses of the explicit degree-`1` Kummer construction together with positive
multiplicative limits `l_w(M) = lim_{m → ∞} w(M m) / w(m)` for all `M ≥ 1`, the single Kummer
limit field `L = kummerLimit α` satisfies `Nor(L^(M), h^w) = (l_w(M) / M) * c` for all `M ≥ 1`. -/
theorem northcottNumber_kummerLimit_boundedDegree_eq_mul_limit
    {c : ℝ} (hc : 0 < c) {w : ℕ → ℝ} (hw : IsWeight w)
    (hw1 : Tendsto (fun m : ℕ ↦ w m * Real.log m / m) atTop (𝓝 0))
    {d₀ : ℕ} (hd₀ : 1 ≤ d₀)
    (hw_mono : (∀ m₁ m₂, d₀ ≤ m₁ → m₁ ≤ m₂ → w m₁ ≤ w m₂) ∨
      (∀ m₁ m₂, d₀ ≤ m₁ → m₁ ≤ m₂ → w m₂ ≤ w m₁))
    (hw_div_anti : ∀ m₁ m₂, d₀ ≤ m₁ → m₁ ≤ m₂ → w m₂ / m₂ ≤ w m₁ / m₁)
    {d p q : ℕ → ℕ} {α : ℕ → AlgebraicClosure ℚ}
    (hd_prime : ∀ i, (d i).Prime) (hd_strict : StrictMono d)
    (hp_prime : ∀ i, (p i).Prime) (hq_prime : ∀ i, (q i).Prime)
    (hα : ∀ i, (α i) ^ (d i) = (p i : AlgebraicClosure ℚ) / (q i : AlgebraicClosure ℚ))
    (hn_neg1 : d₀ ≤ d 0)
    (hn1 : ∀ i, 4 * Real.exp ((d i : ℝ) / w (explicitDegBound w d i) * c) ≤
      Real.exp ((d (i + 1) : ℝ) / w (explicitDegBound w d (i + 1)) * c))
    (hn2 : ∀ i, Real.exp ((d i : ℝ) / w (explicitDegBound w d i) * c) ≤ p i ∧
      (p i : ℝ) ≤ 2 * Real.exp ((d i : ℝ) / w (explicitDegBound w d i) * c))
    (hn3 : ∀ i, p i < q i ∧ q i < 2 * p i)
    (hn4 : Tendsto w atTop (𝓝 0) →
      Tendsto (fun i ↦ ((i + 1 : ℕ) : ℝ) * w (explicitDegBound w d (i + 1)) /
        w (explicitDegBound w d i)) atTop (𝓝 0))
    {l_w : ℕ → ℝ} (hl_pos : ∀ M, 1 ≤ M → 0 < l_w M)
    (hl_lim : ∀ M, 1 ≤ M → Tendsto (fun m : ℕ ↦ w (M * m) / w m) atTop (𝓝 (l_w M)))
    {M : ℕ} (hM : 1 ≤ M) :
    Height.northcottNumber (Height.boundedDegreeSet (kummerLimit α) M) (weightedHeight w) =
      ENNReal.ofReal (l_w M / M * c) := by
  have hD_top : Tendsto (explicitDegBound w d) atTop atTop :=
    tendsto_atTop_mono (fun i ↦ le_explicitDegBound w (fun j ↦ (hd_prime j).one_le) i)
      hd_strict.tendsto_atTop
  have hn1' : ∀ i, 4 * Real.exp (((1 : ℕ) * d i : ℝ) / w (1 * explicitDegBound w d i) * c) ≤
      Real.exp (((1 : ℕ) * d (i + 1) : ℝ) / w (1 * explicitDegBound w d (i + 1)) * c) := by
    simpa using hn1
  have hn2' : ∀ i, Real.exp (((1 : ℕ) * d i : ℝ) / w (1 * explicitDegBound w d i) * c) ≤ p i ∧
      (p i : ℝ) ≤ 2 * Real.exp (((1 : ℕ) * d i : ℝ) / w (1 * explicitDegBound w d i) * c) := by
    simpa using hn2
  have hn4' : Tendsto w atTop (𝓝 0) →
      Tendsto (fun i ↦ ((i + 1 : ℕ) : ℝ) * w (1 * explicitDegBound w d (i + 1)) /
        w (1 * explicitDegBound w d i)) atTop (𝓝 0) := by
    simpa using hn4
  have hl_anti : ∀ s, 1 ≤ s → s ≤ M → l_w M / M ≤ l_w s / s := fun s hs1 hsM ↦ by
    refine le_of_tendsto_of_tendsto ((hl_lim M hM).div_const (M : ℝ))
      ((hl_lim s hs1).div_const (s : ℝ)) ?_
    filter_upwards [Filter.eventually_ge_atTop d₀] with m hm
    have hsm_ge : d₀ ≤ s * m := hm.trans (Nat.le_mul_of_pos_left m hs1)
    have hanti := hw_div_anti (s * m) (M * m) hsm_ge (Nat.mul_le_mul_right m hsM)
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs1
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
    have hwm_pos : 0 < w m := hw.pos (by omega)
    rw [Nat.cast_mul, Nat.cast_mul, div_le_div_iff₀ (by positivity) (by positivity)] at hanti
    rw [div_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hle0 : w (M * m) * (s : ℝ) ≤ w (s * m) * (M : ℝ) := by
      have : (w (M * m) * (s : ℝ) - w (s * m) * (M : ℝ)) * (m : ℝ) ≤ 0 := by linarith
      nlinarith
    nlinarith
  have hlower : ENNReal.ofReal (l_w M / M * c) ≤
      Height.northcottNumber (Height.boundedDegreeSet (kummerLimit α) M) (weightedHeight w) := by
    refine kummerLimit_northcottNumber_ge hc le_rfl hM hw hw1 hd₀ hw_mono
      hd_prime hd_strict hp_prime hq_prime hα hn_neg1 hn1' hn2' hn3 ?_ ?_
    · intro _ s hs ε hε
      obtain ⟨hs1, hsM⟩ := Finset.mem_Icc.mp hs
      have hratio_lim : Tendsto (fun i ↦ w (s * explicitDegBound w d i) /
          w (1 * explicitDegBound w d i)) atTop (𝓝 (l_w s)) := by
        simpa [Function.comp_def] using (hl_lim s hs1).comp hD_top
      have hdeg_lim : Tendsto (fun i ↦
          ((1 : ℕ) : ℝ) * ((d i : ℝ) - 1) / ((s * d i : ℝ) - 1)) atTop (𝓝 (1 / (s : ℝ))) := by
        simpa using tendsto_sub_one_div_mul_sub_one (fun j ↦ (hd_prime j).pos)
          hd_strict.tendsto_atTop hs1
      have hprod_lim : Tendsto (fun i ↦
          w (s * explicitDegBound w d i) / w (1 * explicitDegBound w d i) *
            (((1 : ℕ) : ℝ) * ((d i : ℝ) - 1) / ((s * d i : ℝ) - 1)) * c)
          atTop (𝓝 (l_w s / s * c)) := by
        have h := (hratio_lim.mul hdeg_lim).mul_const c
        rwa [mul_one_div] at h
      have hge : l_w M / M * c - ε < l_w s / s * c := by
        have := mul_le_mul_of_nonneg_right (hl_anti s hs1 hsM) hc.le; linarith
      exact ((tendsto_order.mp hprod_lim).1 _ hge).mono fun _ h ↦ h.le
    · rintro ⟨L_w, hLw_pos, hLw_lim⟩
      have hMd_top : Tendsto (fun m : ℕ ↦ M * m) atTop atTop :=
        tendsto_atTop_mono (fun m ↦ Nat.le_mul_of_pos_left m hM) tendsto_id
      have hratio_one : Tendsto (fun m : ℕ ↦ w (M * m) / w m) atTop (𝓝 1) := by
        have h : Tendsto (fun m : ℕ ↦ w (M * m) / w m) atTop (𝓝 (L_w / L_w)) :=
          (hLw_lim.comp hMd_top).div hLw_lim hLw_pos.ne'
        rwa [div_self hLw_pos.ne'] at h
      have hl_one : l_w M = 1 := tendsto_nhds_unique (hl_lim M hM) hratio_one
      rw [hl_one, Nat.cast_one]
  have hupper :
      Height.northcottNumber (Height.boundedDegreeSet (kummerLimit α) M) (weightedHeight w) ≤
        ENNReal.ofReal (l_w M / M * c) := by
    have h1 := kummerLimit_northcottNumber_le hc (hl_pos M hM) le_rfl hM hw hw1 hd₀ hw_mono
      hd_prime hd_strict hp_prime hq_prime hα hn_neg1 hn1' hn2' hn3 hn4'
      (by simpa [Function.comp_def] using (hl_lim M hM).comp hD_top)
    convert h1 using 2; push_cast; ring
  exact le_antisymm hupper hlower

/-- Existential form of simultaneous bounded-degree Northcott numbers: given `c > 0` and a weight
`w` with `w(m) log(m) / m → 0`, `w(m) / m` eventually non-increasing, and positive multiplicative
limits `l_w(M) = lim_{m → ∞} w(M m) / w(m)` for all `M ≥ 1`, there exists a single subfield
`L ⊆ AlgebraicClosure ℚ` such that `Nor(L^(M), h^w) = (l_w(M) / M) * c` for all `M ≥ 1`. -/
theorem exists_field_northcottNumber_boundedDegree_eq_mul_limit
    {c : ℝ} (hc : 0 < c) {w : ℕ → ℝ} (hw : IsWeight w)
    (hw1 : Tendsto (fun m : ℕ ↦ w m * Real.log m / m) atTop (𝓝 0))
    (hw2 : IsEventuallyNonIncreasing (fun m ↦ w m / m))
    {l_w : ℕ → ℝ} (hl_pos : ∀ M, 1 ≤ M → 0 < l_w M)
    (hl_lim : ∀ M, 1 ≤ M → Tendsto (fun m : ℕ ↦ w (M * m) / w m) atTop (𝓝 (l_w M))) :
    ∃ L : IntermediateField ℚ (AlgebraicClosure ℚ), ∀ M, 1 ≤ M →
      Height.northcottNumber (Height.boundedDegreeSet L M) (weightedHeight w) =
        ENNReal.ofReal (l_w M / M * c) := by
  obtain ⟨d₀, hd₀, hw_mono, hw_anti⟩ := exists_weight_mono_anti_threshold hw hw2
  obtain ⟨d, p, q, hd_prime, hd_strict, hp_prime, _, hq_prime, _, _, hd_ge, _,
      hn1, hn2, hn3, hn4⟩ :=
    exists_explicit_prime_sequences hc le_rfl hw hw1 hd₀ hw_mono hw_anti
  obtain ⟨α, hα⟩ := exists_kummer_roots (p := p) (q := q) hd_prime
  refine ⟨kummerLimit α, fun M hM ↦ ?_⟩
  exact northcottNumber_kummerLimit_boundedDegree_eq_mul_limit hc hw hw1 hd₀ hw_mono hw_anti
    hd_prime hd_strict hp_prime hq_prime hα hd_ge
    (by simpa using hn1) (by simpa using hn2) hn3 (by simpa using hn4) hl_pos hl_lim hM

/-! ### Power-logarithmic weights, `γ`-weighted heights, and super-exponentially decaying weights -/

/-- Weight agreeing with `d ↦ d ^ γ / log d` for `d ≥ 2` (and taking value `1` for `d ≤ 1`). -/
noncomputable def gammaDivLogWeight (γ : ℝ) (d : ℕ) : ℝ :=
  if d ≤ 1 then 1 else (d : ℝ) ^ γ / Real.log d

theorem gammaDivLogWeight_def (γ : ℝ) (d : ℕ) :
    gammaDivLogWeight γ d = if d ≤ 1 then 1 else (d : ℝ) ^ γ / Real.log d := by
  rfl

/-- Weight agreeing with `d ↦ d ^ γ * log d` for `d ≥ 2` (and taking value `1` for `d ≤ 1`). -/
noncomputable def gammaMulLogWeight (γ : ℝ) (d : ℕ) : ℝ :=
  if d ≤ 1 then 1 else (d : ℝ) ^ γ * Real.log d

theorem gammaMulLogWeight_def (γ : ℝ) (d : ℕ) :
    gammaMulLogWeight γ d = if d ≤ 1 then 1 else (d : ℝ) ^ γ * Real.log d := by
  rfl

/-- Super-exponentially decaying weight `d ↦ d ^ (-d ^ 2)`. -/
noncomputable def superExpDecayWeight (d : ℕ) : ℝ :=
  (d : ℝ) ^ (-((d ^ 2 : ℕ) : ℤ))

theorem superExpDecayWeight_def (d : ℕ) :
    superExpDecayWeight d = (d : ℝ) ^ (-((d ^ 2 : ℕ) : ℤ)) := by
  rfl

private lemma tendsto_log_div_rpow_zero {r : ℝ} (hr : 0 < r) :
    Tendsto (fun m : ℕ ↦ Real.log m / (m : ℝ) ^ r) atTop (𝓝 0) :=
  (isLittleO_log_rpow_atTop hr).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop

private lemma tendsto_log_div_log_mul_one {M : ℕ} (hM : 1 ≤ M) :
    Tendsto (fun m : ℕ ↦ Real.log ((M * m : ℕ) : ℝ) / Real.log m) atTop (𝓝 1) := by
  have hlog_top : Tendsto (fun m : ℕ ↦ Real.log m) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h0 : Tendsto (fun m : ℕ ↦ Real.log M / Real.log m + 1) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.div_atTop hlog_top).add (tendsto_const_nhds (x := (1 : ℝ)))
  refine h0.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with m hm
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlogm_ne : Real.log m ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < m))).ne'
  rw [Nat.cast_mul, Real.log_mul hM_ne hm_ne, add_div, div_self hlogm_ne]

private lemma rpow_gamma_div_mul_eq (c γ : ℝ) {M : ℕ} (hM : 1 ≤ M) :
    (M : ℝ) ^ γ / (M : ℝ) * c = c / (M : ℝ) ^ (1 - γ) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  rw [Real.rpow_sub hM_pos, Real.rpow_one]
  field_simp [hM_pos.ne', (Real.rpow_pos_of_pos hM_pos γ).ne']

private lemma gammaDivLogWeight_of_two_le (γ : ℝ) {d : ℕ} (hd : 2 ≤ d) :
    gammaDivLogWeight γ d = (d : ℝ) ^ γ / Real.log d := by
  rw [gammaDivLogWeight_def, ite_eq_right_iff.mpr (by omega)]

private lemma gammaMulLogWeight_of_two_le (γ : ℝ) {d : ℕ} (hd : 2 ≤ d) :
    gammaMulLogWeight γ d = (d : ℝ) ^ γ * Real.log d := by
  rw [gammaMulLogWeight_def, ite_eq_right_iff.mpr (by omega)]

private lemma gammaDivLogWeight_pos (γ : ℝ) (d : ℕ) : 0 < gammaDivLogWeight γ d := by
  rw [gammaDivLogWeight_def]; split_ifs with h
  · exact zero_lt_one
  · exact div_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) γ)
      (Real.log_pos (by exact_mod_cast (by omega : 1 < d)))

private lemma gammaMulLogWeight_pos (γ : ℝ) (d : ℕ) : 0 < gammaMulLogWeight γ d := by
  rw [gammaMulLogWeight_def]; split_ifs with h
  · exact zero_lt_one
  · exact mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) γ)
      (Real.log_pos (by exact_mod_cast (by omega : 1 < d)))

private lemma isEventuallyNonIncreasing_gammaMulLogWeight_of_neg {γ : ℝ} (hγ : γ < 0) :
    IsEventuallyNonIncreasing (gammaMulLogWeight γ) := by
  rw [isEventuallyNonIncreasing_def]
  let x₀ : ℝ := max 2 (Real.exp (-1 / γ))
  let g : ℝ → ℝ := fun x ↦ x ^ γ * Real.log x
  have hg_deriv : ∀ x ∈ Set.Ici x₀,
      HasDerivAt g (x ^ (γ - 1) * (γ * Real.log x + 1)) x := fun x hx ↦ by
    have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hx)
    refine ((Real.hasDerivAt_rpow_const (p := γ) (x := x) (.inl hx_pos.ne')).mul
      (Real.hasDerivAt_log hx_pos.ne')).congr_deriv ?_
    rw [Real.rpow_sub_one hx_pos.ne' γ]; ring
  have hg_anti : AntitoneOn g (Set.Ici x₀) :=
    antitoneOn_of_deriv_nonpos (convex_Ici x₀)
      (fun x hx ↦ (hg_deriv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hg_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      fun x hx ↦ by
        have hx_mem : x ∈ Set.Ici x₀ := interior_subset hx
        have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hx_mem)
        have hlog_ge : -1 / γ ≤ Real.log x := by
          simpa [Real.log_exp] using
            Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hx_mem)
        have hmul_le : γ * Real.log x ≤ -1 := by
          have := mul_le_mul_of_nonpos_left hlog_ge hγ.le
          have : γ * (-1 / γ) = -1 := by field_simp [hγ.ne]
          linarith
        rw [(hg_deriv x hx_mem).deriv]
        exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_pos_of_pos hx_pos _).le (by linarith)
  refine ⟨max 2 (Nat.ceil x₀), by omega, fun d₁ d₂ hd₁ hle ↦ ?_⟩
  rw [gammaMulLogWeight_of_two_le γ (by omega), gammaMulLogWeight_of_two_le γ (by omega)]
  have hx1 : (d₁ : ℝ) ∈ Set.Ici x₀ :=
    (Nat.le_ceil x₀).trans (by exact_mod_cast (le_max_right 2 (Nat.ceil x₀)).trans hd₁)
  exact hg_anti hx1 (hx1.trans (by exact_mod_cast hle)) (by exact_mod_cast hle)

/-- `gammaDivLogWeight γ` is a weight for every `γ : ℝ`. -/
theorem isWeight_gammaDivLogWeight (γ : ℝ) : IsWeight (gammaDivLogWeight γ) := by
  rw [isWeight_def, isEventuallyNonDecreasing_def, isEventuallyNonIncreasing_def]
  refine ⟨fun d _ ↦ gammaDivLogWeight_pos γ d, ?_⟩
  rcases le_or_gt γ 0 with hγ | hγ
  · refine .inr ⟨2, by omega, fun d₁ d₂ hd₁ hle ↦ ?_⟩
    rw [gammaDivLogWeight_of_two_le γ (by omega), gammaDivLogWeight_of_two_le γ (by omega)]
    exact div_le_div₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) γ).le
      (Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hle) hγ)
      (Real.log_pos (by exact_mod_cast (by omega : 1 < d₁)))
      (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hle))
  · left
    let x₀ : ℝ := max 2 (Real.exp (1 / γ))
    let f : ℝ → ℝ := fun x ↦ x ^ γ / Real.log x
    have hf_deriv : ∀ x ∈ Set.Ici x₀,
        HasDerivAt f (x ^ (γ - 1) * (γ * Real.log x - 1) / (Real.log x) ^ 2) x := fun x hx ↦ by
      have hx2 : (2 : ℝ) ≤ x := (le_max_left _ _).trans hx
      have hx_pos : 0 < x := by linarith
      refine ((Real.hasDerivAt_rpow_const (p := γ) (x := x) (.inl hx_pos.ne')).div
        (Real.hasDerivAt_log hx_pos.ne') (Real.log_pos (by linarith)).ne').congr_deriv ?_
      rw [Real.rpow_sub_one hx_pos.ne' γ]; ring
    have hf_mono : MonotoneOn f (Set.Ici x₀) :=
      monotoneOn_of_deriv_nonneg (convex_Ici x₀)
        (fun x hx ↦ (hf_deriv x hx).continuousAt.continuousWithinAt)
        (fun x hx ↦ (hf_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
        fun x hx ↦ by
          have hx_mem : x ∈ Set.Ici x₀ := interior_subset hx
          have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hx_mem)
          have hlog_ge : 1 / γ ≤ Real.log x := by
            simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _)
              ((le_max_right _ _).trans hx_mem)
          have hmul_ge : 1 ≤ γ * Real.log x := by
            have := mul_le_mul_of_nonneg_left hlog_ge hγ.le
            have : γ * (1 / γ) = 1 := by field_simp [hγ.ne']
            linarith
          rw [(hf_deriv x hx_mem).deriv]
          exact div_nonneg (mul_nonneg (Real.rpow_pos_of_pos hx_pos _).le (by linarith))
            (sq_nonneg _)
    refine ⟨max 2 (Nat.ceil x₀), by omega, fun d₁ d₂ hd₁ hle ↦ ?_⟩
    rw [gammaDivLogWeight_of_two_le γ (by omega), gammaDivLogWeight_of_two_le γ (by omega)]
    have hx1 : (d₁ : ℝ) ∈ Set.Ici x₀ :=
      (Nat.le_ceil x₀).trans (by exact_mod_cast (le_max_right 2 (Nat.ceil x₀)).trans hd₁)
    exact hf_mono hx1 (hx1.trans (by exact_mod_cast hle)) (by exact_mod_cast hle)

/-- `gammaMulLogWeight γ` is a weight for every `γ : ℝ`. -/
theorem isWeight_gammaMulLogWeight (γ : ℝ) : IsWeight (gammaMulLogWeight γ) := by
  rw [isWeight_def]
  refine ⟨fun d _ ↦ gammaMulLogWeight_pos γ d, ?_⟩
  rcases lt_or_ge γ 0 with hγ | hγ
  · exact .inr (isEventuallyNonIncreasing_gammaMulLogWeight_of_neg hγ)
  · left
    rw [isEventuallyNonDecreasing_def]
    refine ⟨2, by omega, fun d₁ d₂ hd₁ hle ↦ ?_⟩
    rw [gammaMulLogWeight_of_two_le γ (by omega), gammaMulLogWeight_of_two_le γ (by omega)]
    exact mul_le_mul (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hle) hγ)
      (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hle))
      (Real.log_pos (by exact_mod_cast (by omega : 1 < d₁))).le
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) γ).le

/-- Simultaneous bounded-degree Northcott numbers for the power weight `w(d) = d ^ γ` (`γ < 1`):
`l_w(M) = M ^ γ` and there exists `L ⊆ AlgebraicClosure ℚ` with
`Nor(L^(M), h^{w_γ}) = c / M ^ (1 - γ)` for all `M ≥ 1`. -/
theorem example_gammaWeight {c γ : ℝ} (hc : 0 < c) (hγ : γ < 1) :
    (∀ M, 1 ≤ M → Tendsto (fun m : ℕ ↦ gammaWeight γ (M * m) / gammaWeight γ m)
      atTop (𝓝 ((M : ℝ) ^ γ))) ∧
    ∃ L : IntermediateField ℚ (AlgebraicClosure ℚ), ∀ M, 1 ≤ M →
      Height.northcottNumber (Height.boundedDegreeSet L M) (weightedHeight (gammaWeight γ)) =
        ENNReal.ofReal (c / (M : ℝ) ^ (1 - γ)) := by
  have hl_lim : ∀ M, 1 ≤ M → Tendsto (fun m : ℕ ↦ gammaWeight γ (M * m) / gammaWeight γ m)
      atTop (𝓝 ((M : ℝ) ^ γ)) := fun M _ ↦ by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    rw [gammaWeight_def, gammaWeight_def, Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg M) (Nat.cast_nonneg m),
      mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hm) γ).ne']
  have hw1 : Tendsto (fun m : ℕ ↦ gammaWeight γ m * Real.log m / m) atTop (𝓝 0) := by
    refine (tendsto_log_div_rpow_zero (sub_pos.mpr hγ)).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    rw [gammaWeight_def, Real.rpow_sub hm_pos, Real.rpow_one]
    field_simp [hm_pos.ne', (Real.rpow_pos_of_pos hm_pos γ).ne']
  have hw2 : IsEventuallyNonIncreasing (fun m ↦ gammaWeight γ m / m) := by
    rw [isEventuallyNonIncreasing_def]
    refine ⟨1, le_rfl, fun d₁ d₂ hd₁ hle ↦ ?_⟩
    have h1 : (0 : ℝ) < d₁ := Nat.cast_pos.mpr hd₁
    have h2 : (0 : ℝ) < d₂ := Nat.cast_pos.mpr (hd₁.trans hle)
    rw [gammaWeight_def, gammaWeight_def, ← Real.rpow_sub_one h1.ne', ← Real.rpow_sub_one h2.ne']
    exact Real.rpow_le_rpow_of_nonpos h1 (by exact_mod_cast hle) (by linarith)
  obtain ⟨L, hL⟩ := exists_field_northcottNumber_boundedDegree_eq_mul_limit hc
    (isWeight_gammaWeight γ) hw1 hw2
    (fun M hM ↦ Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) γ) hl_lim
  exact ⟨hl_lim, L, fun M hM ↦ by rw [hL M hM, rpow_gamma_div_mul_eq c γ hM]⟩

/-- Simultaneous bounded-degree Northcott numbers for `w(d) = d ^ γ / log d` (`d ≥ 2`, `γ < 1`):
`l_w(M) = M ^ γ` and there exists `L ⊆ AlgebraicClosure ℚ` with
`Nor(L^(M), h^w) = c / M ^ (1 - γ)` for all `M ≥ 1`. -/
theorem example_gammaDivLogWeight {c γ : ℝ} (hc : 0 < c) (hγ : γ < 1) :
    (∀ M, 1 ≤ M → Tendsto (fun m : ℕ ↦ gammaDivLogWeight γ (M * m) / gammaDivLogWeight γ m)
      atTop (𝓝 ((M : ℝ) ^ γ))) ∧
    ∃ L : IntermediateField ℚ (AlgebraicClosure ℚ), ∀ M, 1 ≤ M →
      Height.northcottNumber (Height.boundedDegreeSet L M) (weightedHeight (gammaDivLogWeight γ)) =
        ENNReal.ofReal (c / (M : ℝ) ^ (1 - γ)) := by
  have hl_lim : ∀ M, 1 ≤ M →
      Tendsto (fun m : ℕ ↦ gammaDivLogWeight γ (M * m) / gammaDivLogWeight γ m)
        atTop (𝓝 ((M : ℝ) ^ γ)) := fun M hM ↦ by
    have h0 : Tendsto (fun m : ℕ ↦ (M : ℝ) ^ γ * (Real.log m / Real.log ((M * m : ℕ) : ℝ)))
        atTop (𝓝 ((M : ℝ) ^ γ)) := by
      simpa using ((tendsto_log_div_log_mul_one hM).inv₀ one_ne_zero).const_mul ((M : ℝ) ^ γ)
    refine h0.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with m hm
    have hMm : 2 ≤ M * m := hm.trans (Nat.le_mul_of_pos_left m hM)
    rw [gammaDivLogWeight_of_two_le γ hMm, gammaDivLogWeight_of_two_le γ hm,
      Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg M) (Nat.cast_nonneg m)]
    have hm_rpow_ne : (m : ℝ) ^ γ ≠ 0 := (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) γ).ne'
    have hlogm_ne : Real.log m ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < m))).ne'
    have hlogMm_ne : Real.log ((M : ℝ) * m) ≠ 0 := by
      rw [← Nat.cast_mul]; exact (Real.log_pos (by exact_mod_cast (by omega : 1 < M * m))).ne'
    field_simp [hm_rpow_ne, hlogm_ne, hlogMm_ne]
  have hw1 : Tendsto (fun m : ℕ ↦ gammaDivLogWeight γ m * Real.log m / m) atTop (𝓝 0) := by
    have hrpow : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (γ - 1)) atTop (𝓝 0) := by
      simpa [Function.comp_def, show -(1 - γ) = γ - 1 by ring] using
        (tendsto_rpow_neg_atTop (sub_pos.mpr hγ)).comp tendsto_natCast_atTop_atTop
    refine hrpow.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with m hm
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hlog_ne : Real.log m ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < m))).ne'
    rw [gammaDivLogWeight_of_two_le γ hm, div_mul_cancel₀ _ hlog_ne, ← Real.rpow_sub_one hm_pos.ne']
  have hw2 : IsEventuallyNonIncreasing (fun m ↦ gammaDivLogWeight γ m / m) := by
    rw [isEventuallyNonIncreasing_def]
    refine ⟨2, by omega, fun d₁ d₂ hd₁ hle ↦ ?_⟩
    rw [gammaDivLogWeight_of_two_le γ (by omega), gammaDivLogWeight_of_two_le γ (by omega),
      div_right_comm ((d₂ : ℝ) ^ γ), div_right_comm ((d₁ : ℝ) ^ γ),
      ← Real.rpow_sub_one (Nat.cast_pos.mpr (by omega : 0 < d₁)).ne',
      ← Real.rpow_sub_one (Nat.cast_pos.mpr (by omega : 0 < d₂)).ne']
    exact div_le_div₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _).le
      (Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hle)
        (by linarith))
      (Real.log_pos (by exact_mod_cast (by omega : 1 < d₁)))
      (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hle))
  obtain ⟨L, hL⟩ := exists_field_northcottNumber_boundedDegree_eq_mul_limit hc
    (isWeight_gammaDivLogWeight γ) hw1 hw2
    (fun M hM ↦ Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) γ) hl_lim
  exact ⟨hl_lim, L, fun M hM ↦ by rw [hL M hM, rpow_gamma_div_mul_eq c γ hM]⟩

/-- Simultaneous bounded-degree Northcott numbers for `w(d) = d ^ γ * log d` (`d ≥ 2`, `γ < 1`):
`l_w(M) = M ^ γ` and there exists `L ⊆ AlgebraicClosure ℚ` with
`Nor(L^(M), h^w) = c / M ^ (1 - γ)` for all `M ≥ 1`. -/
theorem example_gammaMulLogWeight {c γ : ℝ} (hc : 0 < c) (hγ : γ < 1) :
    (∀ M, 1 ≤ M → Tendsto (fun m : ℕ ↦ gammaMulLogWeight γ (M * m) / gammaMulLogWeight γ m)
      atTop (𝓝 ((M : ℝ) ^ γ))) ∧
    ∃ L : IntermediateField ℚ (AlgebraicClosure ℚ), ∀ M, 1 ≤ M →
      Height.northcottNumber (Height.boundedDegreeSet L M) (weightedHeight (gammaMulLogWeight γ)) =
        ENNReal.ofReal (c / (M : ℝ) ^ (1 - γ)) := by
  have hl_lim : ∀ M, 1 ≤ M →
      Tendsto (fun m : ℕ ↦ gammaMulLogWeight γ (M * m) / gammaMulLogWeight γ m)
        atTop (𝓝 ((M : ℝ) ^ γ)) := fun M hM ↦ by
    have h0 : Tendsto (fun m : ℕ ↦ (M : ℝ) ^ γ * (Real.log ((M * m : ℕ) : ℝ) / Real.log m))
        atTop (𝓝 ((M : ℝ) ^ γ)) := by
      simpa using (tendsto_log_div_log_mul_one hM).const_mul ((M : ℝ) ^ γ)
    refine h0.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with m hm
    have hMm : 2 ≤ M * m := hm.trans (Nat.le_mul_of_pos_left m hM)
    rw [gammaMulLogWeight_of_two_le γ hMm, gammaMulLogWeight_of_two_le γ hm,
      Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg M) (Nat.cast_nonneg m)]
    have hm_rpow_ne : (m : ℝ) ^ γ ≠ 0 := (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) γ).ne'
    have hlogm_ne : Real.log m ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < m))).ne'
    field_simp [hm_rpow_ne, hlogm_ne]
  have hw1 : Tendsto (fun m : ℕ ↦ gammaMulLogWeight γ m * Real.log m / m) atTop (𝓝 0) := by
    have hsq : Tendsto (fun m : ℕ ↦ (Real.log m / (m : ℝ) ^ ((1 - γ) / 2)) ^ 2) atTop (𝓝 0) := by
      simpa using (tendsto_log_div_rpow_zero (half_pos (sub_pos.mpr hγ))).pow 2
    refine hsq.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with m hm
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    rw [gammaMulLogWeight_of_two_le γ hm, div_pow, ← Real.rpow_natCast ((m : ℝ) ^ _),
      ← Real.rpow_mul hm_pos.le, show (1 - γ) / 2 * (2 : ℕ) = 1 - γ by push_cast; ring,
      Real.rpow_sub hm_pos, Real.rpow_one]
    field_simp [hm_pos.ne', (Real.rpow_pos_of_pos hm_pos γ).ne']
  have hw2 : IsEventuallyNonIncreasing (fun m ↦ gammaMulLogWeight γ m / m) := by
    have hneg := isEventuallyNonIncreasing_gammaMulLogWeight_of_neg (sub_neg.mpr hγ)
    rw [isEventuallyNonIncreasing_def] at hneg ⊢
    obtain ⟨d₀, hd₀, hanti⟩ := hneg
    refine ⟨max 2 d₀, by omega, fun d₁ d₂ hd₁ hle ↦ ?_⟩
    have heq : ∀ m, 2 ≤ m → gammaMulLogWeight γ m / m = gammaMulLogWeight (γ - 1) m := fun m hm ↦ by
      rw [gammaMulLogWeight_of_two_le γ hm, gammaMulLogWeight_of_two_le (γ - 1) hm,
        mul_div_right_comm, ← Real.rpow_sub_one (Nat.cast_pos.mpr (by omega : 0 < m)).ne']
    rw [heq d₁ (by omega), heq d₂ (by omega)]
    exact hanti d₁ d₂ ((le_max_right 2 d₀).trans hd₁) hle
  obtain ⟨L, hL⟩ := exists_field_northcottNumber_boundedDegree_eq_mul_limit hc
    (isWeight_gammaMulLogWeight γ) hw1 hw2
    (fun M hM ↦ Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) γ) hl_lim
  exact ⟨hl_lim, L, fun M hM ↦ by rw [hL M hM, rpow_gamma_div_mul_eq c γ hM]⟩

/-- For every `c > 0` and `γ < 1`, there exists a subfield `L ⊆ AlgebraicClosure ℚ` whose
`γ`-weighted Weil-height Northcott number equals `c`. -/
theorem exists_field_northcottNumber_gammaWeightedHeight_eq {c γ : ℝ} (hc : 0 < c) (hγ : γ < 1) :
    ∃ L : IntermediateField ℚ (AlgebraicClosure ℚ),
      Height.northcottNumber (L : Set (AlgebraicClosure ℚ)) (gammaWeightedHeight γ) =
        ENNReal.ofReal c := by
  obtain ⟨L, hL⟩ := (example_gammaWeight hc hγ).2
  refine ⟨L, ?_⟩
  have hfn : gammaWeightedHeight γ = weightedHeight (gammaWeight γ) := by
    funext a; rw [gammaWeightedHeight_def, weightedHeight_def, gammaWeight_def]
  rw [hfn, ← Height.boundedDegreeSet_one]
  simpa using hL 1 le_rfl

/-- For every `c > 0`, there exists a subfield `L ⊆ AlgebraicClosure ℚ` whose absolute logarithmic
Weil-height Northcott number equals `c` (the `γ = 0` specialization). -/
theorem exists_field_northcottNumber_absLogHeight₁_eq {c : ℝ} (hc : 0 < c) :
    ∃ L : IntermediateField ℚ (AlgebraicClosure ℚ),
      Height.northcottNumber (L : Set (AlgebraicClosure ℚ)) NumberField.absLogHeight₁ =
        ENNReal.ofReal c := by
  obtain ⟨L, hL⟩ := exists_field_northcottNumber_gammaWeightedHeight_eq hc zero_lt_one
  refine ⟨L, ?_⟩
  have hfn : gammaWeightedHeight 0 = NumberField.absLogHeight₁ := by
    funext a; simp [gammaWeightedHeight_def]
  rwa [hfn] at hL

/-- `superExpDecayWeight` (`d ↦ d ^ (-d ^ 2)`) is a non-increasing weight. -/
theorem isWeight_superExpDecayWeight : IsWeight superExpDecayWeight := by
  refine IsWeight.of_nonIncreasing
    (fun d hd ↦ by rw [superExpDecayWeight_def]; exact zpow_pos (Nat.cast_pos.mpr hd) _) ?_
  rw [isNonIncreasingOnPos_def]
  intro d₁ d₂ hd₁ hle
  rw [superExpDecayWeight_def, superExpDecayWeight_def, zpow_neg, zpow_neg, zpow_natCast,
    zpow_natCast]
  have h1_ge : (1 : ℝ) ≤ d₁ := by exact_mod_cast hd₁
  have h2_ge : (1 : ℝ) ≤ d₂ := by exact_mod_cast (hd₁.trans hle)
  have hpow : (d₁ : ℝ) ^ (d₁ ^ 2) ≤ (d₂ : ℝ) ^ (d₂ ^ 2) :=
    (pow_le_pow_left₀ (by linarith) (by exact_mod_cast hle) _).trans
      (pow_le_pow_right₀ h2_ge (Nat.pow_le_pow_left hle 2))
  exact inv_anti₀ (pow_pos (by linarith) _) hpow

/-- For `w(d) = d ^ (-d ^ 2)`, every `c > 0` is realized as `Nor(L, h^w)` for a subfield
`L ⊆ AlgebraicClosure ℚ`, while the multiplicative ratio `w(M d) / w(d)` vanishes as `d → ∞` for
all `M ≥ 2`. -/
theorem example_superExpDecayWeight {c : ℝ} (hc : 0 < c) :
    (∃ L : IntermediateField ℚ (AlgebraicClosure ℚ),
      Height.northcottNumber (L : Set (AlgebraicClosure ℚ)) (weightedHeight superExpDecayWeight) =
        ENNReal.ofReal c) ∧
    ∀ M, 2 ≤ M →
      Tendsto (fun m : ℕ ↦ superExpDecayWeight (M * m) / superExpDecayWeight m) atTop (𝓝 0) := by
  have hw1 : Tendsto (fun m : ℕ ↦ superExpDecayWeight m * Real.log m / m) atTop (𝓝 0) := by
    have hlog : Tendsto (fun m : ℕ ↦ Real.log m / m) atTop (𝓝 0) := by
      simpa [Real.rpow_one] using tendsto_log_div_rpow_zero zero_lt_one
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlog ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      exact div_nonneg (mul_nonneg (isWeight_superExpDecayWeight.pos hm).le
        (Real.log_nonneg (by exact_mod_cast hm))) (Nat.cast_nonneg m)
    · filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      have hw_le1 : superExpDecayWeight m ≤ 1 := by
        rw [superExpDecayWeight_def, zpow_neg, zpow_natCast]
        exact inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast hm))
      have hlog_nn : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast hm)
      calc superExpDecayWeight m * Real.log m / m
          ≤ 1 * Real.log m / m := by gcongr
        _ = Real.log m / m := by rw [one_mul]
  refine ⟨exists_field_northcottNumber_eq_of_no_cond2_one hc isWeight_superExpDecayWeight hw1,
    fun M hM ↦ ?_⟩
  have hgeom : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hgeom ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    exact div_nonneg (isWeight_superExpDecayWeight.pos (Nat.mul_pos (by omega) hm)).le
      (isWeight_superExpDecayWeight.pos hm).le
  · filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    rw [superExpDecayWeight_def, superExpDecayWeight_def, zpow_neg, zpow_neg, zpow_natCast,
      zpow_natCast, inv_div_inv, Nat.cast_mul, mul_pow]
    have hm_ge : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hM_ge : (2 : ℝ) ≤ M := by exact_mod_cast hM
    have hexp_ge : m ^ 2 ≤ (M * m) ^ 2 :=
      Nat.pow_le_pow_left (Nat.le_mul_of_pos_left m (by omega)) 2
    have hexp_ge_m : m ≤ (M * m) ^ 2 := (Nat.le_self_pow two_ne_zero m).trans hexp_ge
    have h1 : (m : ℝ) ^ (m ^ 2) ≤ (m : ℝ) ^ ((M * m) ^ 2) := pow_le_pow_right₀ hm_ge hexp_ge
    have h2 : (2 : ℝ) ^ m ≤ (M : ℝ) ^ ((M * m) ^ 2) :=
      (pow_le_pow_left₀ (by norm_num) hM_ge m).trans (pow_le_pow_right₀ (by linarith) hexp_ge_m)
    have hden_pos : (0 : ℝ) < (M : ℝ) ^ ((M * m) ^ 2) * (m : ℝ) ^ ((M * m) ^ 2) := by positivity
    rw [one_div, inv_pow, div_le_iff₀ hden_pos]
    have hmul := mul_le_mul h2 h1 (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)
    calc (m : ℝ) ^ (m ^ 2) = ((2 : ℝ) ^ m)⁻¹ * ((2 : ℝ) ^ m * (m : ℝ) ^ (m ^ 2)) := by
          field_simp
      _ ≤ ((2 : ℝ) ^ m)⁻¹ * ((M : ℝ) ^ ((M * m) ^ 2) * (m : ℝ) ^ ((M * m) ^ 2)) := by gcongr

end Papers.arxiv_2308_03981

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Iyer and Michael Whitmeyer,
   "Searching for Regularity in Bounded Functions", lipics-icalp-2023-83, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2023.83. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_icalp_2023_83.Defs
public import Papers.lipics_icalp_2023_83.SubspaceFourier
public import Papers.lipics_icalp_2023_83.Theorem1
public import CslibFrontier.Foundations.Combinatorics.AffineDisperser.Basic
import CslibFrontier.Foundations.BooleanAnalysis.Degree
import CslibFrontier.Foundations.BooleanAnalysis.LowDegreeGranularity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Applications to Parity Kill Number and Affine Dispersers

This module formalizes Section 4 of Iyer and Whitmeyer (*Searching for Regularity in Bounded
Functions*, LIPIcs ICALP 2023):

- **Claim 22** (`claim22_granular_fourier`): every `G`-granular function of Fourier degree at most
  `d` has Fourier coefficients that are integer multiples of `G / 2 ^ d`.
- **Lemma 23** (`lemma23_granular_parityKillNumber`): every `G`-granular function
  `f : 𝔽₂ⁿ → [-1, 1]` of degree at most `d ≥ 1` has parity kill number
  `C_min^⊕[f] ≤ n - ⌊theorem1LowerBound d n (G / 2 ^ (d + 1))⌋`.
- **Corollary 2** (`cor2_parityKillNumber`, `cor2_constant_subspace`,
  `cor2_bool_not_isAffineDisperser`): low-degree bounded integer-valued functions `f : 𝔽₂ⁿ → {0..C}`
  are constant on a large affine subspace, and in particular Boolean low-degree functions cannot be
  affine dispersers of dimension `≥ Ω(n^{1 / d!} / (d + log n)^2)`.
  Also formalized is `cor2_even_granularity_counterexample` witnessing that `1 - 2 f(x) / C` is
  `(1 / C)`-granular rather than `(2 / C)`-granular for odd `C`.

## Remark 24 (Connection to Affine Extractors)

Remark 24 notes that affine extractors (see `Cslib.AffineDisperser.Li.IsAffineExtractor`) are
functions whose restrictions to all affine subspaces of sufficiently large dimension are
`δ`-regular. For Boolean/bit-valued functions, small Fourier bias on every large affine subspace
matches the pseudorandomness condition underlying Theorem 1 and Lemma 23.
-/

public section

namespace Papers.lipics_icalp_2023_83

open Cslib Cslib.BitString Finset Module
open scoped BigOperators

section Applications

private theorem vecChi_eq_int {ι : Type*} [Fintype ι] (u v : ι → Bool) :
    ∃ s : ℤ, vecChi u v = (s : ℝ) := by
  rw [vecChi_eq_signVal]
  cases u ⬝ᵥ v
  · exact ⟨1, by simp⟩
  · exact ⟨-1, by simp⟩

/-- **Claim 22**: If `f : 𝔽₂ⁿ → ℝ` is `G`-granular and has Fourier degree at most `d`, then every
Fourier coefficient `vecFourierCoeff f γ` is an integer multiple of `G / 2 ^ d`. -/
theorem claim22_granular_fourier {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → Bool) → ℝ} {d : ℕ} {G : ℝ}
    (hgran : IsGranular f G) (hdeg : totalDegree f ≤ d) (γ : ι → Bool) :
    ∃ z : ℤ, vecFourierCoeff f γ = (z : ℝ) * (G / 2 ^ d) := by
  by_cases hG0 : G = 0
  · subst hG0
    have hf0 : f = 0 := funext fun x => by
      obtain ⟨k, hk⟩ := hgran x
      simpa using hk
    refine ⟨0, ?_⟩
    rw [hf0, vecFourierCoeff_eq_expect]
    simp
  · have hchoose : ∃ g : (ι → Bool) → ℤ, ∀ x, f x = (g x : ℝ) * G :=
      ⟨fun x => (hgran x).choose, fun x => (hgran x).choose_spec⟩
    obtain ⟨g, hg⟩ := hchoose
    have hg_eq : (fun x => (g x : ℝ)) = fun x => (1 / G) * f x := funext fun x => by
      rw [hg x]
      field_simp
    have hdeg_g : totalDegree (fun x => (g x : ℝ)) ≤ d := by
      rw [hg_eq, totalDegree_le_iff_fourierCoeff_eq_zero]
      intro S hS
      rw [fourierCoeff_const_mul, (totalDegree_le_iff_fourierCoeff_eq_zero.mp hdeg) S hS, mul_zero]
    have hg_low : (fun x => (g x : ℝ)) ∈ lowDegree ℝ ι d :=
      totalDegree_le_iff_mem_lowDegree.mp hdeg_g
    obtain ⟨z, hz⟩ := exists_fourierCoeff_eq_intCast_div_two_pow_of_mem_lowDegree g hg_low
      (vecSupport γ)
    refine ⟨z, ?_⟩
    have hf_eq : f = fun x => G * (g x : ℝ) := funext fun x => by
      rw [hg x]
      ring
    rw [vecFourierCoeff_eq_fourierCoeff, hf_eq, fourierCoeff_const_mul, hz]
    ring

/-- **Lemma 23**: Every `G`-granular function `f : 𝔽₂ⁿ → [-1, 1]` (`n ≥ 2`, `0 < G ≤ 1`) of
Fourier degree at most `d ≥ 1` has parity kill number at most
`n - ⌊theorem1LowerBound d n (G / 2 ^ (d + 1))⌋`. -/
theorem lemma23_granular_parityKillNumber {d n : ℕ} (hd : 1 ≤ d) (hn : 2 ≤ n)
    {f : BitString n → ℝ} (hdeg : totalDegree f ≤ d) (hf : ∀ x, |f x| ≤ 1)
    {G : ℝ} (hG0 : 0 < G) (hG_le : G ≤ 1) (hgran : IsGranular f G) :
    Nat.floor (theorem1LowerBound d n (G / 2 ^ (d + 1))) ≤ n - parityKillNumber f := by
  let δ : ℝ := G / 2 ^ (d + 1)
  have hpow_ge4 : (4 : ℝ) ≤ (2 : ℝ) ^ (d + 1) := by
    have : 2 ^ 2 ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast this
  have hδ0 : 0 < δ := by dsimp only [δ]; positivity
  have hδ1 : δ < 1 := by
    dsimp only [δ]
    rw [div_lt_one (by positivity)]
    linarith
  have hthm := theorem1_regularityCodim hd hn f hdeg hf hδ0 hδ1
  obtain ⟨U, hUne, hcodim, hUreg⟩ := exists_affineSubspace_regularityCodim f δ
  have hUreg0 : IsSubspaceRegular f U 0 := by
    obtain ⟨α, hα⟩ := hUne
    have hUeq : AffineSubspace.mk' α U.direction = U := AffineSubspace.mk'_eq hα
    obtain ⟨W, hW⟩ := exists_isCompl_bool (orthogonal U.direction)
    rw [← hUeq, isSubspaceRegular_iff_forall_mem_compl hW.symm] at hUreg ⊢
    intro γ hγ hγ0
    have hsub := hUreg γ hγ hγ0
    rw [subspaceFourierCoeff_eq_sum_coset] at hsub ⊢
    have hterm : ∀ β ∈ submoduleFinset (orthogonal U.direction),
        ∃ m : ℤ, vecFourierCoeff f (γ + β) * vecChi (γ + β) α = (m : ℝ) * (G / 2 ^ d) := by
      intro β _
      obtain ⟨z, hz⟩ := claim22_granular_fourier hgran hdeg (γ + β)
      obtain ⟨s, hs⟩ := vecChi_eq_int (γ + β) α
      refine ⟨z * s, ?_⟩
      rw [hz, hs]
      push_cast
      ring
    have hsum_int : ∃ Z : ℤ,
        ∑ β ∈ submoduleFinset (orthogonal U.direction),
          vecFourierCoeff f (γ + β) * vecChi (γ + β) α = (Z : ℝ) * (G / 2 ^ d) := by
      classical
      let pick : BitString n → ℤ := fun β =>
        if h : β ∈ submoduleFinset (orthogonal U.direction) then (hterm β h).choose else 0
      refine ⟨∑ β ∈ submoduleFinset (orthogonal U.direction), pick β, ?_⟩
      rw [Int.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun β hβ => ?_
      dsimp only [pick]
      simp only [hβ, ↓reduceDIte]
      exact (hterm β hβ).choose_spec
    obtain ⟨Z, hZ⟩ := hsum_int
    rw [hZ] at hsub ⊢
    have hG2d_pos : (0 : ℝ) < G / 2 ^ d := by positivity
    have hZ_lt : |(Z : ℝ)| < 1 := by
      rw [abs_mul, abs_of_pos hG2d_pos] at hsub
      have hδ_half : δ = (1 / 2 : ℝ) * (G / 2 ^ d) := by
        dsimp only [δ]
        rw [pow_succ]
        ring
      rw [hδ_half] at hsub
      have hhalf : |(Z : ℝ)| ≤ 1 / 2 := le_of_mul_le_mul_right hsub hG2d_pos
      linarith
    have hZ0 : Z = 0 := by
      by_contra hne
      have h1 : (1 : ℝ) ≤ |(Z : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      linarith
    simp [hZ0]
  have hpk_le : parityKillNumber f ≤ regularityCodim f δ := by
    rw [parityKillNumber_eq_regularityCodim, ← hcodim]
    exact regularityCodim_le_of_isSubspaceRegular hUne hUreg0
  dsimp only [δ] at hthm
  exact hthm.trans (Nat.sub_le_sub_left hpk_le n)

/-- Literal counterexample to the granularity claim in the proof of Corollary 2: when `C` is odd
(here `C = 1` and `f ≡ 0`), `h(x) = 1 - 2 f(x) / C` takes value `1`, which is not an integer
multiple of `2 / C = 2`; the sharp granularity of `h` is `1 / C`. -/
theorem cor2_even_granularity_counterexample :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ f : BitString 1 → ℕ, (∀ x, f x ≤ C) → f 0 = 0 →
      ¬ IsGranular (fun x => (1 : ℝ) - 2 * (f x : ℝ) / (C : ℝ)) (2 / (C : ℝ)) := by
  refine ⟨1, le_rfl, fun f _ hf0 hgran => ?_⟩
  obtain ⟨k, hk⟩ := hgran 0
  simp only [hf0, Nat.cast_zero, mul_zero, Nat.cast_one, sub_zero, div_one] at hk
  have hk_int : (1 : ℤ) = k * 2 := by exact_mod_cast hk
  omega

private theorem parityKillNumber_affine_scale {n : ℕ} {f h : BitString n → ℝ} {a b : ℝ}
    (hb : b ≠ 0) (hh : ∀ x, h x = a + b * f x) :
    parityKillNumber h = parityKillNumber f := by
  have hiff : ∀ U : AffineSubspace Bool (BitString n), (U : Set (BitString n)).Nonempty →
      (IsSubspaceRegular h U 0 ↔ IsSubspaceRegular f U 0) := fun U hU => by
    rw [isSubspaceRegular_zero_iff_const _ hU, isSubspaceRegular_zero_iff_const _ hU]
    constructor
    · intro hconst x hx y hy
      have hxy := hconst x hx y hy
      rw [hh x, hh y] at hxy
      exact mul_left_cancel₀ hb (by linarith)
    · intro hconst x hx y hy
      rw [hh x, hh y, hconst x hx y hy]
  simp only [parityKillNumber_eq_regularityCodim, regularityCodim_eq_sInf]
  congr 1
  ext c
  constructor
  · rintro ⟨U, hU, hcodim, hreg⟩
    exact ⟨U, hU, hcodim, (hiff U hU).mp hreg⟩
  · rintro ⟨U, hU, hcodim, hreg⟩
    exact ⟨U, hU, hcodim, (hiff U hU).mpr hreg⟩

/-- **Corollary 2 (parity kill number form)**: For `f : 𝔽₂ⁿ → {0, ..., C}` (`1 ≤ C`, `n ≥ 2`) of
Fourier degree at most `d ≥ 1`,
`C_min^⊕[f] ≤ n - ⌊theorem1LowerBound d n ((1 / C) / 2 ^ (d + 1))⌋`. -/
theorem cor2_parityKillNumber {d n C : ℕ} (hd : 1 ≤ d) (hn : 2 ≤ n) (hC : 1 ≤ C)
    (f : BitString n → ℕ) (hfC : ∀ x, f x ≤ C)
    (hdeg : totalDegree (fun x => (f x : ℝ)) ≤ d) :
    Nat.floor (theorem1LowerBound d n ((1 / (C : ℝ)) / 2 ^ (d + 1))) ≤
      n - parityKillNumber (fun x => (f x : ℝ)) := by
  let h : BitString n → ℝ := fun x => 1 - 2 * (f x : ℝ) / (C : ℝ)
  have hC_pos : (0 : ℝ) < C := by exact_mod_cast (by omega : 0 < C)
  have hC_ge1 : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have hh_def : ∀ x, h x = 1 + (-2 / (C : ℝ)) * (f x : ℝ) := fun x => by
    dsimp only [h]; ring
  have hdeg_h : totalDegree h ≤ d := by
    have heq : h = (fun _ => (1 : ℝ)) + (-2 / (C : ℝ)) • (fun x => (f x : ℝ)) :=
      funext fun x => by dsimp only [h, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [heq, totalDegree_le_iff_vecFourierCoeff_eq_zero]
    intro γ hγ
    rw [vecFourierCoeff_add, vecFourierCoeff_smul]
    have hγ0 : γ ≠ 0 := fun h0 => by
      have hwt : weight γ = 0 := by
        subst h0
        rw [← card_vecSupport, vecSupport_zero, Finset.card_empty]
      omega
    have hc0 : vecFourierCoeff (fun _ : BitString n => (1 : ℝ)) γ = 0 := by
      rw [vecFourierCoeff_eq_fourierCoeff, fourierCoeff_const]
      have hne : vecSupport γ ≠ ∅ := fun hemp =>
        hγ0 (by rw [← ofFinset_vecSupport γ, hemp, ofFinset_empty])
      simp [hne]
    rw [hc0, zero_add, (totalDegree_le_iff_vecFourierCoeff_eq_zero.mp hdeg) γ hγ, mul_zero]
  have hh_abs : ∀ x, |h x| ≤ 1 := fun x => by
    have hx0 : (0 : ℝ) ≤ f x := Nat.cast_nonneg _
    have hxC : (f x : ℝ) ≤ C := by exact_mod_cast hfC x
    dsimp only [h]
    rw [abs_le]
    constructor
    · have : 2 * (f x : ℝ) / (C : ℝ) ≤ 2 := by
        rw [div_le_iff₀ hC_pos]
        linarith
      linarith
    · have : 0 ≤ 2 * (f x : ℝ) / (C : ℝ) := div_nonneg (by positivity) hC_pos.le
      linarith
  have hh_gran : IsGranular h (1 / (C : ℝ)) := fun x => by
    refine ⟨(C : ℤ) - 2 * (f x : ℤ), ?_⟩
    dsimp only [h]
    push_cast
    field_simp
  have hpk := lemma23_granular_parityKillNumber hd hn hdeg_h hh_abs
    (div_pos one_pos hC_pos) (div_le_one_of_le₀ hC_ge1 hC_pos.le) hh_gran
  have hscale := parityKillNumber_affine_scale (f := fun x => (f x : ℝ)) (h := h)
    (div_ne_zero (by norm_num) hC_pos.ne') hh_def
  rwa [← hscale]

/-- **Corollary 2 (affine subspace form)**: Every `f : 𝔽₂ⁿ → {0, ..., C}` (`1 ≤ C`, `n ≥ 2`) of
Fourier degree at most `d ≥ 1` is constant on a nonempty affine subspace of dimension at least
`⌊theorem1LowerBound d n ((1 / C) / 2 ^ (d + 1))⌋`. -/
theorem cor2_constant_subspace {d n C : ℕ} (hd : 1 ≤ d) (hn : 2 ≤ n) (hC : 1 ≤ C)
    (f : BitString n → ℕ) (hfC : ∀ x, f x ≤ C)
    (hdeg : totalDegree (fun x => (f x : ℝ)) ≤ d) :
    ∃ U : AffineSubspace Bool (BitString n), (U : Set (BitString n)).Nonempty ∧
      Nat.floor (theorem1LowerBound d n ((1 / (C : ℝ)) / 2 ^ (d + 1))) ≤
        finrank Bool U.direction ∧ ∀ x ∈ U, ∀ y ∈ U, f x = f y := by
  have hpk := cor2_parityKillNumber hd hn hC f hfC hdeg
  obtain ⟨U, hUne, hcodim, hreg⟩ :=
    exists_affineSubspace_regularityCodim (fun x => (f x : ℝ)) 0
  have hdim_le : finrank Bool U.direction ≤ n := by
    simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le U.direction
  refine ⟨U, hUne, ?_, fun x hx y hy => ?_⟩
  · rw [parityKillNumber_eq_regularityCodim, ← hcodim, Fintype.card_fin] at hpk
    omega
  · have hconst := (isSubspaceRegular_zero_iff_const (fun x => (f x : ℝ)) hUne).mp hreg x hx y hy
    exact_mod_cast hconst

/-- **Corollary 2 (Boolean affine disperser impossibility)**: A Boolean function `f : 𝔽₂ⁿ → Bool`
(`n ≥ 2`) of Fourier degree at most `d ≥ 1` cannot be an affine disperser of any dimension
`k ≤ ⌊theorem1LowerBound d n ((1 : ℝ) / 2 ^ (d + 1))⌋` (so no disperser of degree `d` can beat
dimension threshold `⌊theorem1LowerBound d n (2 ^ (-(d + 1)))⌋`). -/
theorem cor2_bool_not_isAffineDisperser {d n k : ℕ} (hd : 1 ≤ d) (hn : 2 ≤ n)
    (f : BitString n → Bool) (hdeg : totalDegree (fun x => bitVal ℝ (f x)) ≤ d)
    (hk : k ≤ Nat.floor (theorem1LowerBound d n ((1 : ℝ) / 2 ^ (d + 1)))) :
    ¬ IsAffineDisperser f k := by
  let g : BitString n → ℕ := fun x => if f x then 1 else 0
  have hg_le : ∀ x, g x ≤ 1 := fun x => by dsimp only [g]; split_ifs <;> omega
  have hg_eq : (fun x => (g x : ℝ)) = fun x => bitVal ℝ (f x) := funext fun x => by
    cases hfx : f x <;> simp [g, hfx, bitVal]
  have hdeg_g : totalDegree (fun x => (g x : ℝ)) ≤ d := by rwa [hg_eq]
  have hpk := cor2_parityKillNumber hd hn le_rfl g hg_le hdeg_g
  rw [hg_eq, Nat.cast_one, one_div_one] at hpk
  exact not_isAffineDisperser_of_parityKillNumber_le f (hk.trans hpk)

end Applications

end Papers.lipics_icalp_2023_83

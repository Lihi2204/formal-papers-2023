module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Óscar Ciaurri, Luis M. Navas, Francisco J.
   Ruiz, Juan L. Varona, "The computation of $\zeta(2k)$, $\beta(2k+1)$ and beyond by using
   telescoping series", arXiv:2307.08063, https://arxiv.org/abs/2307.08063, DOI:
   https://doi.org/10.1007/978-3-031-69646-6_3. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.NumberTheory.ZetaValues

/-!
# Herglotz-Trick Partial Fraction Expansion and Cotangent Symmetric Sums

This module formalizes the partial fraction expansions and symmetric-limit identities from
Ciaurri, Navas, Ruiz, and Varona, *The computation of $\zeta(2k)$, $\beta(2k+1)$ and beyond
by using telescoping series* (`arXiv:2307.08063v1`) under standard Lean axioms.

## Main declarations

* `tendsto_symmSum_one_div_add`: the symmetric partial fraction expansion
  $\lim_{N \to \infty} \sum_{n=-N}^N \frac{1}{n + \theta} = \frac{\pi}{\tan(\pi\theta)}$ for
  $\theta \in \mathbb{R} \setminus \mathbb{Z}$, deduced from Mathlib's `cot_series_rep`.
* `eq_summu1`: the shifted symmetric expansion
  $\lim_{M \to \infty} \sum_{m=-M}^M \frac{1}{2m\pi - \mu} = \frac{-1}{2\tan(\mu/2)}$ for
  $\mu \in \mathbb{R} \setminus 2\pi\mathbb{Z}$.
* `tendsto_symmSum_alternating_odd_pi`: the alternating odd-multiple expansion
  $\lim_{M \to \infty} \sum_{m=-M}^M \frac{(-1)^m}{(2m+1)\pi - \mu} = \frac{1}{2\cos(\mu/2)}$
  for $\mu \in \mathbb{R} \setminus (2\mathbb{Z} + 1)\pi$.
* `herglotzF`, `herglotzG`, `herglotzPartialG`, `lem_fg_eqfun`, `lem_fg_lim0`: the functions
  $f(\theta) = \pi^2 / \sin^2(\pi\theta)$ and $g(\theta) = \sum_{n \in \mathbb{Z}} (n+\theta)^{-2}$,
  their periodicity, evenness, functional equation, and common limit $\pi^2 / 3$ at $0$ via
  uniform convergence on $[-1/2, 1/2]$ and $\zeta(2) = \pi^2 / 6$.
* `herglotzH`, `continuous_herglotzH`, `prop_sumtheta2`: the continuous $1$-periodic extension
  of $f - g$ vanishing on $\mathbb{Z}$, the Herglotz maximum-principle proof that $f = g$ on
  $\mathbb{R} \setminus \mathbb{Z}$, and the identity
  $\sum_{n \in \mathbb{Z}} (n+\theta)^{-2} = \pi^2 / \sin^2(\pi\theta)$.
* `eq_summu2`: the shifted reciprocal-square sum
  $\sum_{m \in \mathbb{Z}} (2m\pi - \mu)^{-2} = (4 \sin^2(\mu/2))^{-1}$ for
  $\mu \in \mathbb{R} \setminus 2\pi\mathbb{Z}$.

## Source correspondence

* Section 7 (`sec:parfrac`): `tendsto_symmSum_one_div_add` (`eq:sumtheta1`), `eq_summu1`
  (`eq:summu1`), `herglotzF` and `herglotzG` (`eq:deffg`), `lem_fg_eqfun` (`eq:eqfunfg`),
  `lem_fg_lim0` (`eq:lim0fg`), `prop_sumtheta2` (`prop:sumtheta2`, `eq:sumtheta2`), using
  $1/\theta^2$ in place of the dummy variable typo $1/x^2$ in the unnumbered display for $g_N$
  and applying the maximum argument to both $h$ and $-h$ since $h$ is even.
* Section 6 (`sec:mualt`): `tendsto_symmSum_alternating_odd_pi`.
* Section 8 (`sec:musinalt`): `eq_summu2` (`eq:summu2`).
-/

@[expose] public section

open Filter Real Topology

namespace Papers.arxiv_2307_08063

/-! ### Auxiliary finite-sum and domain lemmas -/

private lemma not_mem_range_intCast_of_add_ne_zero {θ : ℝ} (hθ : ∀ n : ℤ, (n : ℝ) + θ ≠ 0) :
    θ ∉ Set.range (Int.cast : ℤ → ℝ) := by
  rintro ⟨n, rfl⟩
  exact hθ (-n) (by push_cast; ring)

private lemma add_ne_zero_of_not_mem_range_intCast {θ : ℝ}
    (hθ : θ ∉ Set.range (Int.cast : ℤ → ℝ)) (n : ℤ) : (n : ℝ) + θ ≠ 0 := by
  intro h
  refine hθ ⟨-n, ?_⟩
  push_cast
  linarith

private lemma sin_pi_mul_ne_zero_of_not_mem_range_intCast {θ : ℝ}
    (hθ : θ ∉ Set.range (Int.cast : ℤ → ℝ)) : Real.sin (Real.pi * θ) ≠ 0 := by
  intro hsin
  rw [Real.sin_eq_zero_iff] at hsin
  obtain ⟨n, hn⟩ := hsin
  refine hθ ⟨n, ?_⟩
  exact mul_left_cancel₀ Real.pi_ne_zero (by linarith)

private lemma half_not_mem_range_intCast {θ : ℝ} (hθ : θ ∉ Set.range (Int.cast : ℤ → ℝ)) :
    θ / 2 ∉ Set.range (Int.cast : ℤ → ℝ) := by
  rintro ⟨n, hn⟩
  refine hθ ⟨2 * n, ?_⟩
  push_cast
  linarith

private lemma add_one_div_two_not_mem_range_intCast {θ : ℝ}
    (hθ : θ ∉ Set.range (Int.cast : ℤ → ℝ)) :
    (θ + 1) / 2 ∉ Set.range (Int.cast : ℤ → ℝ) := by
  rintro ⟨n, hn⟩
  refine hθ ⟨2 * n - 1, ?_⟩
  push_cast
  linarith

private lemma sum_Icc_neg_nat_add (f : ℤ → ℝ) (N : ℕ) :
    ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f n =
      f 0 + ∑ k ∈ Finset.range N, (f (-((k : ℤ) + 1)) + f ((k : ℤ) + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hIcc : Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
        insert (-((N : ℤ) + 1)) (insert ((N : ℤ) + 1) (Finset.Icc (-(N : ℤ)) N)) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have h1 : -((N : ℤ) + 1) ∉ insert ((N : ℤ) + 1) (Finset.Icc (-(N : ℤ)) N) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have h2 : (N : ℤ) + 1 ∉ Finset.Icc (-(N : ℤ)) N := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc, Finset.sum_insert h1, Finset.sum_insert h2, ih, Finset.sum_range_succ]
    ring

private lemma sum_Icc_split_even_neg_odd (f : ℤ → ℝ) (M : ℕ) :
    ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), f m =
      (∑ k ∈ Finset.Icc (-((M / 2 : ℕ) : ℤ)) (M / 2 : ℕ), f (2 * k)) +
        (∑ k ∈ Finset.Icc (-((M / 2 : ℕ) : ℤ)) (M / 2 : ℕ), f (-2 * k - 1)) +
        if M % 2 = 0 then -f (-2 * ((M / 2 : ℕ) : ℤ) - 1)
        else f (-2 * (-((M / 2 : ℕ) : ℤ) - 1) - 1) := by
  have heven : ∀ K : ℕ,
      ∑ m ∈ Finset.Icc (-((2 * K : ℕ) : ℤ)) (2 * K : ℕ), f m =
        (∑ k ∈ Finset.Icc (-(K : ℤ)) K, f (2 * k)) +
          (∑ k ∈ Finset.Icc (-(K : ℤ)) K, f (-2 * k - 1)) -
          f (-2 * (K : ℤ) - 1) := by
    intro K
    induction K with
    | zero =>
      simp only [mul_zero, Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton,
        zero_sub]
      ring
    | succ K ih =>
      set A := Finset.Icc (-((2 * K : ℕ) : ℤ)) (2 * K : ℕ)
      have hLHS : Finset.Icc (-((2 * (K + 1) : ℕ) : ℤ)) (2 * (K + 1) : ℕ) =
          insert (-((2 * K + 2 : ℕ) : ℤ)) (insert (-((2 * K + 1 : ℕ) : ℤ))
            (insert ((2 * K + 1 : ℕ) : ℤ) (insert ((2 * K + 2 : ℕ) : ℤ) A))) := by
        ext m
        simp only [A, Finset.mem_Icc, Finset.mem_insert]
        omega
      have hE : Finset.Icc (-((K + 1 : ℕ) : ℤ)) (K + 1 : ℕ) =
          insert (-((K + 1 : ℕ) : ℤ)) (insert ((K + 1 : ℕ) : ℤ) (Finset.Icc (-(K : ℤ)) K)) := by
        ext m
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hLHS,
        Finset.sum_insert (by simp only [A, Finset.mem_insert, Finset.mem_Icc]; omega),
        Finset.sum_insert (by simp only [A, Finset.mem_insert, Finset.mem_Icc]; omega),
        Finset.sum_insert (by simp only [A, Finset.mem_insert, Finset.mem_Icc]; omega),
        Finset.sum_insert (by simp only [A, Finset.mem_Icc]; omega),
        ih, hE,
        Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
        Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
        Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
        Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      push_cast
      have h1 : 2 * (-(K : ℤ) - 1) = -(2 * K + 2) := by ring
      have h2 : 2 * ((K : ℤ) + 1) = 2 * K + 2 := by ring
      have h3 : -2 * (-(K : ℤ) - 1) - 1 = 2 * K + 1 := by ring
      have h4 : -2 * ((K : ℤ) + 1) - 1 = -2 * K - 3 := by ring
      have h5 : -((2 * (K : ℤ) + 2)) = -(2 * K + 2) := by ring
      have h6 : -((2 * (K : ℤ) + 1)) = -2 * (K : ℤ) - 1 := by ring
      rw [show -(K + 1 : ℤ) = -(K : ℤ) - 1 by ring, h1, h2, h3, h4, h5, h6]
      ring
  rcases Nat.even_or_odd M with ⟨K, rfl⟩ | ⟨K, rfl⟩
  · have hmod : (K + K) % 2 = 0 := by omega
    have hdiv : (K + K) / 2 = K := by omega
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmod h), hdiv]
    have := heven K
    rw [two_mul] at this
    linarith
  · have hmod : (2 * K + 1) % 2 ≠ 0 := by omega
    have hdiv : (2 * K + 1) / 2 = K := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmod), hdiv]
    have hIcc : Finset.Icc (-((2 * K + 1 : ℕ) : ℤ)) (2 * K + 1 : ℕ) =
        insert (-((2 * K + 1 : ℕ) : ℤ))
          (insert ((2 * K + 1 : ℕ) : ℤ) (Finset.Icc (-((2 * K : ℕ) : ℤ)) (2 * K : ℕ))) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc,
      Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
      heven K]
    push_cast
    have h1 : -((2 * (K : ℤ) + 1)) = -2 * (K : ℤ) - 1 := by ring
    have h2 : -2 * (-(K : ℤ) - 1) - 1 = 2 * (K : ℤ) + 1 := by ring
    rw [h1, h2]
    ring

/-! ### Cotangent symmetric partial fraction expansions -/

/-- Symmetric partial fraction expansion of `π / tan (π θ)` for `θ ∈ ℝ \ ℤ`:
`∑_{n=-N}^N 1 / (n + θ) → π / tan (π θ)` as `N → ∞`. -/
theorem tendsto_symmSum_one_div_add {θ : ℝ} (hθ : θ ∉ Set.range (Int.cast : ℤ → ℝ)) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc (-(N : ℤ)) N, 1 / ((n : ℝ) + θ))
      atTop (𝓝 (Real.pi / Real.tan (Real.pi * θ))) := by
  have hz : (θ : ℂ) ∈ Complex.integerComplement := by
    intro ⟨n, hn⟩
    exact hθ ⟨n, Complex.ofReal_inj.mp hn⟩
  have hs : Summable fun n : ℕ ↦ 1 / ((θ : ℂ) - (n + 1)) + 1 / ((θ : ℂ) + (n + 1)) := by
    simpa [cotTerm] using summable_cotTerm hz
  have htendC : Tendsto
      (fun N : ℕ ↦ 1 / (θ : ℂ) +
        ∑ k ∈ Finset.range N, (1 / ((θ : ℂ) - (k + 1)) + 1 / ((θ : ℂ) + (k + 1))))
      atTop (𝓝 ((Real.pi : ℂ) * Complex.cot (Real.pi * (θ : ℂ)))) := by
    have hlim := hs.hasSum.tendsto_sum_nat.const_add (1 / (θ : ℂ))
    have hcot := cot_series_rep hz
    have hpnat := tsum_pnat_eq_tsum_succ
      (f := fun n : ℕ ↦ 1 / ((θ : ℂ) - n) + 1 / ((θ : ℂ) + n))
    simp only [Nat.cast_add, Nat.cast_one] at hpnat hlim
    rwa [← hpnat, ← hcot] at hlim
  have htendR : Tendsto
      (fun N : ℕ ↦
        ((1 / (θ : ℂ) +
          ∑ k ∈ Finset.range N, (1 / ((θ : ℂ) - (k + 1)) + 1 / ((θ : ℂ) + (k + 1)))).re))
      atTop (𝓝 (((Real.pi : ℂ) * Complex.cot (Real.pi * (θ : ℂ))).re)) :=
    Complex.continuous_re.continuousAt.tendsto.comp htendC
  have hlim_eq : ((Real.pi : ℂ) * Complex.cot (Real.pi * (θ : ℂ))).re =
      Real.pi / Real.tan (Real.pi * θ) := by
    have hcotR : ((Real.pi : ℂ) * Complex.cot (Real.pi * (θ : ℂ))) =
        ((Real.pi * Real.cot (Real.pi * θ) : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, Complex.ofReal_cot, Complex.ofReal_mul]
    rw [hcotR, Complex.ofReal_re, Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos]
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  rw [hlim_eq] at htendR
  refine htendR.congr fun N ↦ ?_
  have hre : (1 / (θ : ℂ) +
      ∑ k ∈ Finset.range N, (1 / ((θ : ℂ) - (k + 1)) + 1 / ((θ : ℂ) + (k + 1)))).re =
      1 / θ + ∑ k ∈ Finset.range N, (1 / (θ - ((k : ℝ) + 1)) + 1 / (θ + ((k : ℝ) + 1))) := by
    have hcast :
        (1 / (θ : ℂ) +
          ∑ k ∈ Finset.range N, (1 / ((θ : ℂ) - (k + 1)) + 1 / ((θ : ℂ) + (k + 1)))) =
          ((1 / θ + ∑ k ∈ Finset.range N,
            (1 / (θ - ((k : ℝ) + 1)) + 1 / (θ + ((k : ℝ) + 1))) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hcast, Complex.ofReal_re]
  rw [hre, sum_Icc_neg_nat_add _ N]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    push_cast
    ring_nf

/-- Shifted cotangent symmetric partial fraction expansion:
for `μ ∉ 2πℤ`, `∑_{m=-M}^M 1 / (2mπ - μ) → -1 / (2 tan (μ / 2))` as `M → ∞`. -/
theorem eq_summu1 {μ : ℝ} (hμ : μ ∉ Set.range (fun m : ℤ ↦ 2 * (m : ℝ) * Real.pi)) :
    Tendsto (fun M : ℕ ↦ ∑ m ∈ Finset.Icc (-(M : ℤ)) M, 1 / (2 * (m : ℝ) * Real.pi - μ))
      atTop (𝓝 (-1 / (2 * Real.tan (μ / 2)))) := by
  let θ : ℝ := -μ / (2 * Real.pi)
  have hθ : θ ∉ Set.range (Int.cast : ℤ → ℝ) := by
    rintro ⟨m, hm⟩
    refine hμ ⟨-m, ?_⟩
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have h1 : (m : ℝ) * (2 * Real.pi) = -μ := by
      dsimp [θ] at hm
      rw [hm]
      exact div_mul_cancel₀ (-μ) h2pi
    push_cast
    linarith
  have htend := (tendsto_symmSum_one_div_add hθ).const_mul (1 / (2 * Real.pi))
  have hlim : (1 / (2 * Real.pi)) * (Real.pi / Real.tan (Real.pi * θ)) =
      -1 / (2 * Real.tan (μ / 2)) := by
    have harg : Real.pi * θ = -(μ / 2) := by
      dsimp [θ]
      field_simp [Real.pi_ne_zero]
    rw [harg, Real.tan_neg]
    rcases eq_or_ne (Real.tan (μ / 2)) 0 with htan | htan
    · simp [htan]
    · field_simp [Real.pi_ne_zero, htan]
  rw [hlim] at htend
  refine htend.congr fun M ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have heq : 2 * (m : ℝ) * Real.pi - μ = 2 * Real.pi * ((m : ℝ) + θ) := by
    dsimp [θ]
    field_simp [Real.pi_ne_zero]
    ring
  rw [heq]
  field_simp [Real.pi_ne_zero]

/-- Alternating odd-multiple partial fraction expansion:
for `μ ∉ (2ℤ + 1)π`, `∑_{m=-M}^M (-1)^m / ((2m + 1)π - μ) → 1 / (2 cos (μ / 2))` as `M → ∞`. -/
theorem tendsto_symmSum_alternating_odd_pi {μ : ℝ}
    (hμ : μ ∉ Set.range (fun m : ℤ ↦ (2 * (m : ℝ) + 1) * Real.pi)) :
    Tendsto
      (fun M : ℕ ↦
        ∑ m ∈ Finset.Icc (-(M : ℤ)) M, (-1 : ℝ) ^ m / ((2 * (m : ℝ) + 1) * Real.pi - μ))
      atTop (𝓝 (1 / (2 * Real.cos (μ / 2)))) := by
  let θ₁ : ℝ := (Real.pi - μ) / (4 * Real.pi)
  let θ₂ : ℝ := (Real.pi + μ) / (4 * Real.pi)
  have hθ₁ : θ₁ ∉ Set.range (Int.cast : ℤ → ℝ) := by
    rintro ⟨k, hk⟩
    refine hμ ⟨-2 * k, ?_⟩
    have h4pi : (4 * Real.pi : ℝ) ≠ 0 := by positivity
    have h1 : (k : ℝ) * (4 * Real.pi) = Real.pi - μ := by
      dsimp [θ₁] at hk
      rw [hk]
      exact div_mul_cancel₀ _ h4pi
    push_cast
    linarith
  have hθ₂ : θ₂ ∉ Set.range (Int.cast : ℤ → ℝ) := by
    rintro ⟨k, hk⟩
    refine hμ ⟨2 * k - 1, ?_⟩
    have h4pi : (4 * Real.pi : ℝ) ≠ 0 := by positivity
    have h1 : (k : ℝ) * (4 * Real.pi) = Real.pi + μ := by
      dsimp [θ₂] at hk
      rw [hk]
      exact div_mul_cancel₀ _ h4pi
    push_cast
    linarith
  have hK : Tendsto (fun M : ℕ ↦ M / 2) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun n hn ↦ by omega⟩
  have ht1 : Tendsto
      (fun M : ℕ ↦ (1 / (4 * Real.pi)) *
        ∑ k ∈ Finset.Icc (-((M / 2 : ℕ) : ℤ)) (M / 2 : ℕ), 1 / ((k : ℝ) + θ₁))
      atTop (𝓝 ((1 / (4 * Real.pi)) * (Real.pi / Real.tan (Real.pi * θ₁)))) :=
    ((tendsto_symmSum_one_div_add hθ₁).comp hK).const_mul (1 / (4 * Real.pi))
  have ht2 : Tendsto
      (fun M : ℕ ↦ (1 / (4 * Real.pi)) *
        ∑ k ∈ Finset.Icc (-((M / 2 : ℕ) : ℤ)) (M / 2 : ℕ), 1 / ((k : ℝ) + θ₂))
      atTop (𝓝 ((1 / (4 * Real.pi)) * (Real.pi / Real.tan (Real.pi * θ₂)))) :=
    ((tendsto_symmSum_one_div_add hθ₂).comp hK).const_mul (1 / (4 * Real.pi))
  let f : ℤ → ℝ := fun m ↦ (-1 : ℝ) ^ m / ((2 * (m : ℝ) + 1) * Real.pi - μ)
  have hterm_even : ∀ k : ℤ, f (2 * k) = (1 / (4 * Real.pi)) * (1 / ((k : ℝ) + θ₁)) := by
    intro k
    dsimp [f, θ₁]
    have hpow : (-1 : ℝ) ^ (2 * k) = 1 := (even_two_mul k).neg_one_zpow
    rw [hpow]
    have hden : (2 * ((2 * k : ℤ) : ℝ) + 1) * Real.pi - μ =
        4 * Real.pi * ((k : ℝ) + (Real.pi - μ) / (4 * Real.pi)) := by
      push_cast
      field_simp [Real.pi_ne_zero]
      ring
    rw [hden]
    field_simp [Real.pi_ne_zero]
  have hterm_odd : ∀ k : ℤ, f (-2 * k - 1) = (1 / (4 * Real.pi)) * (1 / ((k : ℝ) + θ₂)) := by
    intro k
    dsimp [f, θ₂]
    have hodd : Odd (-2 * k - 1) := ⟨-k - 1, by ring⟩
    rw [hodd.neg_one_zpow]
    have hden : (2 * ((-2 * k - 1 : ℤ) : ℝ) + 1) * Real.pi - μ =
        -(4 * Real.pi * ((k : ℝ) + (Real.pi + μ) / (4 * Real.pi))) := by
      push_cast
      field_simp [Real.pi_ne_zero]
      ring
    rw [hden]
    field_simp [Real.pi_ne_zero]
  have herr_tend : Tendsto
      (fun M : ℕ ↦
        if M % 2 = 0 then -f (-2 * ((M / 2 : ℕ) : ℤ) - 1)
        else f (-2 * (-((M / 2 : ℕ) : ℤ) - 1) - 1))
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun k : ℤ ↦ 1 / ((k : ℝ) + θ₂)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_intCast_atTop_iff.mpr tendsto_id).atTop_add tendsto_const_nhds)
    have h0' : Tendsto (fun k : ℤ ↦ 1 / ((k : ℝ) + θ₂)) atBot (𝓝 0) :=
      tendsto_const_nhds.div_atBot
        ((tendsto_intCast_atBot_iff.mpr tendsto_id).atBot_add tendsto_const_nhds)
    have hA : Tendsto (fun M : ℕ ↦ -f (-2 * ((M / 2 : ℕ) : ℤ) - 1)) atTop (𝓝 0) := by
      have hA0 :=
        (h0.comp (tendsto_natCast_atTop_atTop.comp hK)).const_mul (-(1 / (4 * Real.pi)))
      rw [mul_zero] at hA0
      refine hA0.congr fun M ↦ ?_
      simp only [Function.comp_apply, hterm_odd]
      ring
    have hB : Tendsto (fun M : ℕ ↦ f (-2 * (-((M / 2 : ℕ) : ℤ) - 1) - 1)) atTop (𝓝 0) := by
      have hneg : Tendsto (fun M : ℕ ↦ -((M / 2 : ℕ) : ℤ) - 1) atTop atBot :=
        (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.comp hK)).atBot_add
          tendsto_const_nhds
      have hB0 := (h0'.comp hneg).const_mul (1 / (4 * Real.pi))
      rw [mul_zero] at hB0
      refine hB0.congr fun M ↦ ?_
      simp only [Function.comp_apply, hterm_odd]
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hA ε hε
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hB ε hε
    refine ⟨max N₁ N₂, fun M hM ↦ ?_⟩
    split_ifs
    · exact hN₁ M (le_trans (le_max_left N₁ N₂) hM)
    · exact hN₂ M (le_trans (le_max_right N₁ N₂) hM)
  have hcos : Real.cos (μ / 2) ≠ 0 := by
    intro h
    rw [Real.cos_eq_zero_iff] at h
    obtain ⟨m, hm⟩ := h
    refine hμ ⟨m, ?_⟩
    linarith
  have hlim : (1 / (4 * Real.pi)) * (Real.pi / Real.tan (Real.pi * θ₁)) +
      (1 / (4 * Real.pi)) * (Real.pi / Real.tan (Real.pi * θ₂)) + 0 =
      1 / (2 * Real.cos (μ / 2)) := by
    have ha1 : Real.pi * θ₁ = (Real.pi - μ) / 4 := by
      dsimp [θ₁]
      field_simp [Real.pi_ne_zero]
    have ha2 : Real.pi * θ₂ = Real.pi / 2 - (Real.pi - μ) / 4 := by
      dsimp [θ₂]
      field_simp [Real.pi_ne_zero]
      ring
    have ha3 : μ / 2 = Real.pi / 2 - 2 * ((Real.pi - μ) / 4) := by ring
    rw [ha3, Real.cos_pi_div_two_sub, Real.sin_two_mul] at hcos
    rw [ha1, ha2, ha3, Real.cos_pi_div_two_sub, Real.sin_two_mul,
      Real.tan_pi_div_two_sub, Real.tan_eq_sin_div_cos]
    set s := Real.sin ((Real.pi - μ) / 4)
    set c := Real.cos ((Real.pi - μ) / 4)
    have hs : s ≠ 0 := by
      intro hs0
      apply hcos
      simp [hs0]
    have hc : c ≠ 0 := by
      intro hc0
      apply hcos
      simp [hc0]
    have hc2 : c ^ 2 = 1 - s ^ 2 := by linarith [Real.sin_sq_add_cos_sq ((Real.pi - μ) / 4)]
    field_simp [Real.pi_ne_zero, hs, hc]
    ring_nf
    rw [hc2]
    ring
  have hsum := (ht1.add ht2).add herr_tend
  rw [hlim] at hsum
  refine hsum.congr fun M ↦ ?_
  rw [sum_Icc_split_even_neg_odd f M]
  congr 1
  congr 1
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ (hterm_even k).symm
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ (hterm_odd k).symm

/-! ### Herglotz-trick functions `f`, `g`, and their properties -/

/-- The trigonometric function `f(θ) = π² / sin²(π θ)` in the Herglotz-trick proof. -/
noncomputable def herglotzF (θ : ℝ) : ℝ := Real.pi ^ 2 / Real.sin (Real.pi * θ) ^ 2

/-- Unapplied unfolding lemma for `herglotzF`. -/
theorem herglotzF_def : herglotzF = fun θ : ℝ ↦ Real.pi ^ 2 / Real.sin (Real.pi * θ) ^ 2 := rfl

/-- Evaluation formula for `herglotzF`. -/
@[simp]
theorem herglotzF_apply (θ : ℝ) : herglotzF θ = Real.pi ^ 2 / Real.sin (Real.pi * θ) ^ 2 := rfl

/-- The partial-fraction series `g(θ) = ∑_{n ∈ ℤ} 1 / (n + θ)²` in the Herglotz-trick proof. -/
noncomputable def herglotzG (θ : ℝ) : ℝ := ∑' n : ℤ, 1 / ((n : ℝ) + θ) ^ 2

/-- Unapplied unfolding lemma for `herglotzG`. -/
theorem herglotzG_def : herglotzG = fun θ : ℝ ↦ ∑' n : ℤ, 1 / ((n : ℝ) + θ) ^ 2 := rfl

/-- Evaluation formula for `herglotzG`. -/
@[simp]
theorem herglotzG_apply (θ : ℝ) : herglotzG θ = ∑' n : ℤ, 1 / ((n : ℝ) + θ) ^ 2 := rfl

/-- Symmetric partial sums `g_N(θ) = ∑_{n=-N}^N 1 / (n + θ)²` of `herglotzG`. -/
noncomputable def herglotzPartialG (N : ℕ) (θ : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc (-(N : ℤ)) N, 1 / ((n : ℝ) + θ) ^ 2

/-- Unapplied unfolding lemma for `herglotzPartialG`. -/
theorem herglotzPartialG_def :
    herglotzPartialG =
      fun (N : ℕ) (θ : ℝ) ↦ ∑ n ∈ Finset.Icc (-(N : ℤ)) N, 1 / ((n : ℝ) + θ) ^ 2 := rfl

/-- Evaluation formula for `herglotzPartialG`. -/
@[simp]
theorem herglotzPartialG_apply (N : ℕ) (θ : ℝ) :
    herglotzPartialG N θ = ∑ n ∈ Finset.Icc (-(N : ℤ)) N, 1 / ((n : ℝ) + θ) ^ 2 := rfl

/-- The series `∑_{n ∈ ℤ} 1 / (n + θ)²` is summable for every `θ ∈ ℝ \ ℤ`. -/
theorem summable_one_div_int_add_sq {θ : ℝ} (hθ : θ ∉ Set.range (Int.cast : ℤ → ℝ)) :
    Summable (fun n : ℤ ↦ 1 / ((n : ℝ) + θ) ^ 2) := by
  let K : ℕ := ⌈2 * |θ|⌉₊ + 1
  have hK : 2 * |θ| < (K : ℝ) := by
    have hceil : 2 * |θ| ≤ (⌈2 * |θ|⌉₊ : ℝ) := Nat.le_ceil _
    have hlt : (⌈2 * |θ|⌉₊ : ℝ) < (K : ℝ) := by
      dsimp [K]
      push_cast
      linarith
    exact lt_of_le_of_lt hceil hlt
  have hdom : Summable (fun n : ℕ ↦ 4 / (n : ℝ) ^ 2) :=
    ((Real.summable_one_div_nat_pow.mpr one_lt_two).const_smul (4 : ℝ)).congr fun n ↦ by
      simp only [smul_eq_mul]
      ring
  have hpos_nat : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + θ) ^ 2) := by
    rw [← summable_nat_add_iff K]
    refine Summable.of_nonneg_of_le
      (fun n ↦ (div_pos one_pos
        (sq_pos_of_ne_zero (add_ne_zero_of_not_mem_range_intCast hθ (n + K : ℕ)))).le)
      (fun n ↦ ?_) ((summable_nat_add_iff K).mpr hdom)
    have hn : (K : ℝ) ≤ ((n + K : ℕ) : ℝ) := by
      push_cast
      linarith
    have hhalf : ((n + K : ℕ) : ℝ) / 2 ≤ ((n + K : ℕ) : ℝ) + θ := by
      have habs := neg_abs_le θ
      linarith
    have hhalf_pos : 0 < ((n + K : ℕ) : ℝ) / 2 := by
      have h0 : 0 ≤ |θ| := abs_nonneg θ
      linarith
    have hsq : ((n + K : ℕ) : ℝ) ^ 2 / 4 ≤ (((n + K : ℕ) : ℝ) + θ) ^ 2 := by
      have := pow_le_pow_left₀ hhalf_pos.le hhalf 2
      linarith
    have hsq_pos : 0 < ((n + K : ℕ) : ℝ) ^ 2 / 4 := by positivity
    rw [one_div, div_eq_mul_inv]
    calc ((((n + K : ℕ) : ℝ) + θ) ^ 2)⁻¹
        ≤ (((n + K : ℕ) : ℝ) ^ 2 / 4)⁻¹ := inv_anti₀ hsq_pos hsq
      _ = 4 * (((n + K : ℕ) : ℝ) ^ 2)⁻¹ := by ring
  have hneg_nat : Summable (fun n : ℕ ↦ 1 / ((-(n : ℤ) : ℝ) + θ) ^ 2) := by
    rw [← summable_nat_add_iff K]
    refine Summable.of_nonneg_of_le
      (fun n ↦ by
        have hne : -((n + K : ℕ) : ℝ) + θ ≠ 0 := by
          simpa using add_ne_zero_of_not_mem_range_intCast hθ (-((n + K : ℕ) : ℤ))
        exact (div_pos one_pos (sq_pos_of_ne_zero hne)).le)
      (fun n ↦ ?_) ((summable_nat_add_iff K).mpr hdom)
    have hn : (K : ℝ) ≤ ((n + K : ℕ) : ℝ) := by
      push_cast
      linarith
    have hhalf : ((n + K : ℕ) : ℝ) / 2 ≤ ((n + K : ℕ) : ℝ) - θ := by
      have habs := le_abs_self θ
      linarith
    have hhalf_pos : 0 < ((n + K : ℕ) : ℝ) / 2 := by
      have h0 : 0 ≤ |θ| := abs_nonneg θ
      linarith
    have hsq : ((n + K : ℕ) : ℝ) ^ 2 / 4 ≤ ((-((n + K : ℕ) : ℤ) : ℝ) + θ) ^ 2 := by
      have heq : ((-((n + K : ℕ) : ℤ) : ℝ) + θ) ^ 2 = (((n + K : ℕ) : ℝ) - θ) ^ 2 := by
        push_cast
        ring
      rw [heq]
      have := pow_le_pow_left₀ hhalf_pos.le hhalf 2
      linarith
    have hsq_pos : 0 < ((n + K : ℕ) : ℝ) ^ 2 / 4 := by positivity
    rw [one_div, div_eq_mul_inv]
    calc (((-((n + K : ℕ) : ℤ) : ℝ) + θ) ^ 2)⁻¹
        ≤ (((n + K : ℕ) : ℝ) ^ 2 / 4)⁻¹ := inv_anti₀ hsq_pos hsq
      _ = 4 * (((n + K : ℕ) : ℝ) ^ 2)⁻¹ := by ring
  exact Summable.of_nat_of_neg hpos_nat (hneg_nat.congr fun n ↦ by push_cast; rfl)

private lemma summable_one_div_int_add_sq_all (θ : ℝ) :
    Summable (fun n : ℤ ↦ 1 / ((n : ℝ) + θ) ^ 2) := by
  by_cases hθ : θ ∈ Set.range (Int.cast : ℤ → ℝ)
  · rcases hθ with ⟨k, rfl⟩
    refine ((Equiv.addRight k).summable_iff.mpr
      (Real.summable_one_div_int_pow.mpr one_lt_two)).congr fun n ↦ ?_
    change 1 / (((n + k : ℤ) : ℝ) ^ 2) = 1 / ((n : ℝ) + (k : ℝ)) ^ 2
    push_cast
    rfl
  · exact summable_one_div_int_add_sq hθ

/-- `herglotzF` is `1`-periodic on `ℝ \ ℤ`. -/
theorem herglotzF_add_one {θ : ℝ} (hθ : θ ∉ Set.range (Int.cast : ℤ → ℝ)) :
    herglotzF (θ + 1) = herglotzF θ := by
  have hθ1 : θ + 1 ∉ Set.range (Int.cast : ℤ → ℝ) := by
    rintro ⟨k, hk⟩
    exact hθ ⟨k - 1, by push_cast; linarith⟩
  have hs0 := pow_ne_zero 2 (sin_pi_mul_ne_zero_of_not_mem_range_intCast hθ)
  have hs1 := pow_ne_zero 2 (sin_pi_mul_ne_zero_of_not_mem_range_intCast hθ1)
  rw [herglotzF_apply, herglotzF_apply, div_eq_div_iff hs1 hs0, mul_add, mul_one,
    Real.sin_add_pi, neg_sq]

/-- `herglotzF` is even on `ℝ \ ℤ`. -/
theorem herglotzF_neg {θ : ℝ} (hθ : θ ∉ Set.range (Int.cast : ℤ → ℝ)) :
    herglotzF (-θ) = herglotzF θ := by
  have hθn : -θ ∉ Set.range (Int.cast : ℤ → ℝ) := by
    rintro ⟨k, hk⟩
    exact hθ ⟨-k, by push_cast; linarith⟩
  have hs0 := pow_ne_zero 2 (sin_pi_mul_ne_zero_of_not_mem_range_intCast hθ)
  have hsn := pow_ne_zero 2 (sin_pi_mul_ne_zero_of_not_mem_range_intCast hθn)
  rw [herglotzF_apply, herglotzF_apply, div_eq_div_iff hsn hs0, mul_neg, Real.sin_neg, neg_sq]

/-- `herglotzG` is `1`-periodic on `ℝ \ ℤ`. -/
theorem herglotzG_add_one {θ : ℝ} (hθ : θ ∉ Set.range (Int.cast : ℤ → ℝ)) :
    herglotzG (θ + 1) = herglotzG θ := by
  have hs : HasSum (fun n : ℤ ↦ 1 / ((((Equiv.addRight (1 : ℤ)) n : ℤ) : ℝ) + θ) ^ 2)
      (herglotzG θ) :=
    (Equiv.addRight (1 : ℤ)).hasSum_iff.mpr (summable_one_div_int_add_sq hθ).hasSum
  refine (hs.congr_fun fun n ↦ ?_).tsum_eq
  change 1 / ((n : ℝ) + (θ + 1)) ^ 2 = 1 / (((n + 1 : ℤ) : ℝ) + θ) ^ 2
  push_cast
  ring

/-- `herglotzG` is even on `ℝ \ ℤ`. -/
theorem herglotzG_neg {θ : ℝ} (hθ : θ ∉ Set.range (Int.cast : ℤ → ℝ)) :
    herglotzG (-θ) = herglotzG θ := by
  have hs : HasSum (fun n : ℤ ↦ 1 / ((((Equiv.neg ℤ) n : ℤ) : ℝ) + θ) ^ 2) (herglotzG θ) :=
    (Equiv.neg ℤ).hasSum_iff.mpr (summable_one_div_int_add_sq hθ).hasSum
  exact (hs.congr_fun fun n ↦ by simp only [Equiv.neg_apply, Int.cast_neg]; ring).tsum_eq

/-- Functional equation for `herglotzF`: for `θ ∈ ℝ \ ℤ`,
`herglotzF (θ / 2) + herglotzF ((θ + 1) / 2) = 4 * herglotzF θ`. -/
theorem herglotzF_eqfun {θ : ℝ} (hθ : θ ∉ Set.range (Int.cast : ℤ → ℝ)) :
    herglotzF (θ / 2) + herglotzF ((θ + 1) / 2) = 4 * herglotzF θ := by
  have hsin_ne : Real.sin (Real.pi * θ) ≠ 0 := sin_pi_mul_ne_zero_of_not_mem_range_intCast hθ
  have harg1 : Real.pi * ((θ + 1) / 2) = Real.pi * (θ / 2) + Real.pi / 2 := by ring
  have harg2 : Real.pi * θ = 2 * (Real.pi * (θ / 2)) := by ring
  have hsin2 : Real.sin (Real.pi * θ) =
      2 * Real.sin (Real.pi * (θ / 2)) * Real.cos (Real.pi * (θ / 2)) := by
    rw [harg2, Real.sin_two_mul]
  have hs : Real.sin (Real.pi * (θ / 2)) ≠ 0 := by
    intro h
    apply hsin_ne
    rw [hsin2, h, mul_zero, zero_mul]
  have hc : Real.cos (Real.pi * (θ / 2)) ≠ 0 := by
    intro h
    apply hsin_ne
    rw [hsin2, h, mul_zero]
  rw [herglotzF_apply, herglotzF_apply, herglotzF_apply, harg1, Real.sin_add_pi_div_two, hsin2]
  set s := Real.sin (Real.pi * (θ / 2))
  set c := Real.cos (Real.pi * (θ / 2))
  have hc2 : c ^ 2 = 1 - s ^ 2 := by linarith [Real.sin_sq_add_cos_sq (Real.pi * (θ / 2))]
  field_simp [hs, hc]
  ring_nf
  rw [hc2]
  ring

/-- Finite partial-sum functional equation for `herglotzG` on `ℝ \ ℤ`:
`g_N(θ / 2) + g_N((θ + 1) / 2) = 4 g_{2N}(θ) + 4 / (θ + 2N + 1)²`. -/
theorem herglotzPartialG_eqfun (N : ℕ) {θ : ℝ} (hθ : θ ∉ Set.range (Int.cast : ℤ → ℝ)) :
    herglotzPartialG N (θ / 2) + herglotzPartialG N ((θ + 1) / 2) =
      4 * herglotzPartialG (2 * N) θ + 4 / (θ + 2 * (N : ℝ) + 1) ^ 2 := by
  have hθ1 := half_not_mem_range_intCast hθ
  have hθ2 := add_one_div_two_not_mem_range_intCast hθ
  have hterm1 : ∀ n : ℤ, 1 / ((n : ℝ) + θ / 2) ^ 2 = 4 / (2 * (n : ℝ) + θ) ^ 2 := fun n ↦ by
    have hne1 : (n : ℝ) + θ / 2 ≠ 0 := add_ne_zero_of_not_mem_range_intCast hθ1 n
    have hne2 : 2 * (n : ℝ) + θ ≠ 0 := fun h ↦ hne1 (by linarith)
    field_simp [hne1, hne2]
    ring
  have hterm2 : ∀ n : ℤ, 1 / ((n : ℝ) + (θ + 1) / 2) ^ 2 =
      4 / (2 * (n : ℝ) + 1 + θ) ^ 2 := fun n ↦ by
    have hne1 : (n : ℝ) + (θ + 1) / 2 ≠ 0 := add_ne_zero_of_not_mem_range_intCast hθ2 n
    have hne2 : 2 * (n : ℝ) + 1 + θ ≠ 0 := fun h ↦ hne1 (by linarith)
    field_simp [hne1, hne2]
    ring
  induction N with
  | zero =>
    simp only [herglotzPartialG_apply, Nat.cast_zero, neg_zero, Finset.Icc_self,
      Finset.sum_singleton, mul_zero]
    rw [hterm1 0, hterm2 0]
    push_cast
    rw [show 2 * (0 : ℝ) + θ = 0 + θ by ring, show 2 * (0 : ℝ) + 1 + θ = θ + 0 + 1 by ring]
    ring
  | succ N ih =>
    simp only [herglotzPartialG_apply] at ih ⊢
    have hIccN : Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
        insert (-((N : ℤ) + 1)) (insert ((N : ℤ) + 1) (Finset.Icc (-(N : ℤ)) N)) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hIcc2N : Finset.Icc (-((2 * (N + 1) : ℕ) : ℤ)) ((2 * (N + 1) : ℕ) : ℤ) =
        insert (-(2 * (N : ℤ) + 2)) (insert (-(2 * (N : ℤ) + 1))
          (insert (2 * (N : ℤ) + 1) (insert (2 * (N : ℤ) + 2)
            (Finset.Icc (-((2 * N : ℕ) : ℤ)) (2 * N : ℕ))))) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIccN,
      Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
      hIcc2N,
      Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
      hterm1 (-((N : ℤ) + 1)), hterm1 ((N : ℤ) + 1),
      hterm2 (-((N : ℤ) + 1)), hterm2 ((N : ℤ) + 1)]
    have hb1 : 2 * ((-((N : ℤ) + 1) : ℤ) : ℝ) + θ =
        ((-(2 * (N : ℤ) + 2) : ℤ) : ℝ) + θ := by push_cast; ring
    have hb2 : 2 * ((((N : ℤ) + 1) : ℤ) : ℝ) + θ =
        ((2 * (N : ℤ) + 2 : ℤ) : ℝ) + θ := by push_cast; ring
    have hb3 : 2 * ((-((N : ℤ) + 1) : ℤ) : ℝ) + 1 + θ =
        ((-(2 * (N : ℤ) + 1) : ℤ) : ℝ) + θ := by push_cast; ring
    have hb4 : 2 * ((((N : ℤ) + 1) : ℤ) : ℝ) + 1 + θ =
        θ + 2 * ((N + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    have hb5 : ((2 * (N : ℤ) + 1 : ℤ) : ℝ) + θ = θ + 2 * (N : ℝ) + 1 := by push_cast; ring
    rw [hb1, hb2, hb3, hb4, hb5]
    linear_combination ih

private lemma tendsto_finset_Icc_intCast_atTop :
    Tendsto (fun N : ℕ ↦ Finset.Icc (-(N : ℤ)) (N : ℤ)) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro s
  refine ⟨s.sup Int.natAbs, fun N hN z hz ↦ ?_⟩
  have hle : z.natAbs ≤ N := le_trans (Finset.le_sup hz) hN
  simp only [Finset.mem_Icc]
  omega

/-- The symmetric partial sums `herglotzPartialG N θ` converge to `herglotzG θ` for `θ ∈ ℝ \ ℤ`. -/
theorem tendsto_herglotzPartialG {θ : ℝ} (hθ : θ ∉ Set.range (Int.cast : ℤ → ℝ)) :
    Tendsto (fun N : ℕ ↦ herglotzPartialG N θ) atTop (𝓝 (herglotzG θ)) :=
  (summable_one_div_int_add_sq hθ).hasSum.comp tendsto_finset_Icc_intCast_atTop

/-- Functional equation for `herglotzG`: for `θ ∈ ℝ \ ℤ`,
`herglotzG (θ / 2) + herglotzG ((θ + 1) / 2) = 4 * herglotzG θ`. -/
theorem herglotzG_eqfun {θ : ℝ} (hθ : θ ∉ Set.range (Int.cast : ℤ → ℝ)) :
    herglotzG (θ / 2) + herglotzG ((θ + 1) / 2) = 4 * herglotzG θ := by
  have hLHS : Tendsto (fun N : ℕ ↦ herglotzPartialG N (θ / 2) + herglotzPartialG N ((θ + 1) / 2))
      atTop (𝓝 (herglotzG (θ / 2) + herglotzG ((θ + 1) / 2))) :=
    (tendsto_herglotzPartialG (half_not_mem_range_intCast hθ)).add
      (tendsto_herglotzPartialG (add_one_div_two_not_mem_range_intCast hθ))
  have herr : Tendsto (fun N : ℕ ↦ 4 / (θ + 2 * (N : ℝ) + 1) ^ 2) atTop (𝓝 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    have hlin : Tendsto (fun N : ℕ ↦ θ + 2 * (N : ℝ) + 1) atTop atTop :=
      (tendsto_const_nhds.add_atTop
        (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2))).atTop_add
        tendsto_const_nhds
    exact (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hlin
  have hRHS : Tendsto (fun N : ℕ ↦ 4 * herglotzPartialG (2 * N) θ + 4 / (θ + 2 * (N : ℝ) + 1) ^ 2)
      atTop (𝓝 (4 * herglotzG θ + 0)) := by
    have h2N : Tendsto (fun N : ℕ ↦ 2 * N) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
    exact (((tendsto_herglotzPartialG hθ).comp h2N).const_mul 4).add herr
  rw [add_zero] at hRHS
  exact tendsto_nhds_unique hLHS (hRHS.congr fun N ↦ (herglotzPartialG_eqfun N hθ).symm)

/-- Functional equation for both `herglotzF` and `herglotzG` on `ℝ \ ℤ`. -/
theorem lem_fg_eqfun {θ : ℝ} (hθ : θ ∉ Set.range (Int.cast : ℤ → ℝ)) :
    herglotzF (θ / 2) + herglotzF ((θ + 1) / 2) = 4 * herglotzF θ ∧
      herglotzG (θ / 2) + herglotzG ((θ + 1) / 2) = 4 * herglotzG θ :=
  ⟨herglotzF_eqfun hθ, herglotzG_eqfun hθ⟩

/-! ### Limits at `0` for `f(θ) - 1/θ²` and `g(θ) - 1/θ²` -/

private lemma tendsto_inv_sin_sq_sub_inv_sq :
    Tendsto (fun x : ℝ ↦ 1 / Real.sin x ^ 2 - 1 / x ^ 2) (𝓝[≠] 0) (𝓝 (1 / 3)) := by
  have hsin_div : Tendsto (fun x : ℝ ↦ Real.sin x / x) (𝓝[≠] 0) (𝓝 1) :=
    Real.tendsto_sin_div_nhdsNE_zero
  have hplus : Tendsto (fun x : ℝ ↦ (x + Real.sin x) / x) (𝓝[≠] 0) (𝓝 2) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add hsin_div
    rw [show (1 : ℝ) + 1 = 2 by norm_num] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : x ≠ 0 := hx
    field_simp [hx']
  have hinv_sq : Tendsto (fun x : ℝ ↦ (x / Real.sin x) ^ 2) (𝓝[≠] 0) (𝓝 1) := by
    have hinv := hsin_div.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
    have hsq := hinv.pow 2
    rw [inv_one, one_pow] at hsq
    refine hsq.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x _
    rw [inv_div]
  have hrem : Tendsto (fun x : ℝ ↦ (Real.sin x - (x - x ^ 3 / 6)) / x ^ 3) (𝓝[≠] 0) (𝓝 0) := by
    have hbd_lim : Tendsto (fun x : ℝ ↦ |x| ^ 2 / 100) (𝓝[≠] 0) (𝓝 0) := by
      have h0 : ContinuousAt (fun x : ℝ ↦ |x| ^ 2 / 100) 0 := by fun_prop
      have := h0.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
      simpa using this
    refine squeeze_zero_norm' ?_ hbd_lim
    have hmem : Set.Ioo (-1 : ℝ) 1 \ {0} ∈ 𝓝[≠] (0 : ℝ) := by
      rw [Set.sdiff_eq, Set.inter_comm]
      exact inter_mem_nhdsWithin {0}ᶜ
        (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))
    filter_upwards [hmem] with x hx
    have hx_abs : |x| ≤ 1 := abs_le.mpr ⟨hx.1.1.le, hx.1.2.le⟩
    have hx_ne : x ≠ 0 := hx.2
    have hsinb := Real.sin_bound hx_abs
    rw [Real.norm_eq_abs, abs_div, abs_pow]
    calc |Real.sin x - (x - x ^ 3 / 6)| / |x| ^ 3
        ≤ (|x| ^ 5 / 100) / |x| ^ 3 := div_le_div_of_nonneg_right hsinb (by positivity)
      _ = |x| ^ 2 / 100 := by
          have habs_ne : |x| ≠ 0 := abs_ne_zero.mpr hx_ne
          field_simp [habs_ne]
  have hcube : Tendsto (fun x : ℝ ↦ (x - Real.sin x) / x ^ 3) (𝓝[≠] 0) (𝓝 (1 / 6)) := by
    have h := (tendsto_const_nhds (x := (1 / 6 : ℝ))).sub hrem
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : x ≠ 0 := hx
    field_simp [hx']
    ring
  have hprod := (hcube.mul hplus).mul hinv_sq
  rw [show (1 / 6 : ℝ) * 2 * 1 = 1 / 3 by norm_num] at hprod
  refine hprod.congr' ?_
  have hmem : Set.Ioo (-1 : ℝ) 1 \ {0} ∈ 𝓝[≠] (0 : ℝ) := by
    rw [Set.sdiff_eq, Set.inter_comm]
    exact inter_mem_nhdsWithin {0}ᶜ
      (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))
  filter_upwards [hmem] with x hx
  have hx_ne : x ≠ 0 := hx.2
  have hsin_ne : Real.sin x ≠ 0 := by
    rw [ne_eq, Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [hx.1.1, Real.two_le_pi])
      (by linarith [hx.1.2, Real.two_le_pi])]
    exact hx_ne
  field_simp [hx_ne, hsin_ne]
  ring

/-- Limit at `0` for `herglotzF`:
`herglotzF θ - 1 / θ² → π² / 3` as `θ → 0` (`θ ≠ 0`). -/
theorem tendsto_herglotzF_sub_inv_sq :
    Tendsto (fun θ : ℝ ↦ herglotzF θ - 1 / θ ^ 2) (𝓝[≠] 0) (𝓝 (Real.pi ^ 2 / 3)) := by
  have hmul : Tendsto (fun θ : ℝ ↦ Real.pi * θ) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h0 : ContinuousAt (fun θ : ℝ ↦ Real.pi * θ) 0 := by fun_prop
      simpa using h0.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with θ hθ
      exact mul_ne_zero Real.pi_ne_zero hθ
  have hcomp := (tendsto_inv_sin_sq_sub_inv_sq.comp hmul).const_mul (Real.pi ^ 2)
  rw [show Real.pi ^ 2 * (1 / 3) = Real.pi ^ 2 / 3 by ring] at hcomp
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with θ hθ
  have hθ' : θ ≠ 0 := hθ
  simp only [Function.comp_apply, herglotzF_apply, mul_sub, mul_one_div]
  congr 1
  field_simp [Real.pi_ne_zero, hθ']

private noncomputable def herglotzTailG (θ : ℝ) : ℝ :=
  ∑' n : {n : ℤ // n ≠ 0}, 1 / ((n : ℝ) + θ) ^ 2

private lemma herglotzG_sub_inv_sq_eq_tail (θ : ℝ) :
    herglotzG θ - 1 / θ ^ 2 = herglotzTailG θ := by
  have hsum := (summable_one_div_int_add_sq_all θ).sum_add_tsum_compl (s := ({0} : Finset ℤ))
  rw [Finset.sum_singleton, Int.cast_zero, zero_add] at hsum
  have heq : (∑' n : ↥(({0} : Finset ℤ)ᶜ : Set ℤ), 1 / ((n : ℝ) + θ) ^ 2) = herglotzTailG θ := by
    let e : {n : ℤ // n ≠ 0} ≃ ↥(({0} : Finset ℤ)ᶜ : Set ℤ) :=
      Equiv.subtypeEquivRight (fun n ↦ by simp)
    exact (e.tsum_eq (fun n : ↥(({0} : Finset ℤ)ᶜ : Set ℤ) ↦ 1 / ((n : ℝ) + θ) ^ 2)).symm
  rw [herglotzG_apply, ← hsum, heq]
  ring

private lemma herglotzTailG_zero : herglotzTailG 0 = Real.pi ^ 2 / 3 := by
  have h0 := (herglotzG_sub_inv_sq_eq_tail 0).symm
  have h10 : (1 : ℝ) / (0 : ℝ) ^ 2 = 0 := by norm_num
  rw [h10, sub_zero] at h0
  rw [h0, herglotzG_apply]
  let f : ℤ → ℝ := fun z ↦ 1 / ((z : ℝ) + 0) ^ 2
  have hf1 : HasSum (fun n : ℕ ↦ f n) (Real.pi ^ 2 / 6) :=
    hasSum_zeta_two.congr_fun fun n ↦ by simp [f]
  have hf2 : HasSum (fun n : ℕ ↦ f (-(n + 1))) (Real.pi ^ 2 / 6) := by
    have hshift := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
    have hrange : ∑ i ∈ Finset.range 1, (1 : ℝ) / (i : ℝ) ^ 2 = 0 := by simp
    rw [hrange, sub_zero] at hshift
    refine hshift.congr_fun fun n ↦ ?_
    dsimp [f]
    push_cast
    ring
  have htsum : ∑' z : ℤ, f z = Real.pi ^ 2 / 6 + Real.pi ^ 2 / 6 :=
    (HasSum.of_nat_of_neg_add_one hf1 hf2).tsum_eq
  dsimp [f] at htsum
  rw [htsum]
  ring

private lemma continuousOn_herglotzTailG :
    ContinuousOn herglotzTailG (Set.Icc (-1 / 2 : ℝ) (1 / 2)) := by
  let u : {n : ℤ // n ≠ 0} → ℝ := fun n ↦ 4 / ((n : ℝ) ^ 2)
  have hu : Summable u :=
    (((Real.summable_one_div_int_pow.mpr one_lt_two).subtype _).const_smul (4 : ℝ)).congr
      fun n ↦ by simp only [u, smul_eq_mul, Function.comp_apply]; ring
  refine continuousOn_tsum (fun n ↦ ?_) hu (fun n θ hθ ↦ ?_)
  · refine ContinuousOn.div continuousOn_const ?_ (fun θ hθ ↦ ?_)
    · fun_prop
    · have h1 : (1 : ℝ) ≤ |(n.1 : ℝ)| := by exact_mod_cast Int.one_le_abs n.2
      have h2 : |θ| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hθ.1], hθ.2⟩
      have hpos : (1 / 2 : ℝ) ≤ |(n.1 : ℝ) + θ| := by
        have := abs_sub_abs_le_abs_sub (n.1 : ℝ) (-θ)
        rw [abs_neg, sub_neg_eq_add] at this
        linarith
      intro hsq
      have h0 : (n.1 : ℝ) + θ = 0 := sq_eq_zero_iff.mp hsq
      rw [h0, abs_zero] at hpos
      linarith
  · have h1 : (1 : ℝ) ≤ |(n.1 : ℝ)| := by exact_mod_cast Int.one_le_abs n.2
    have h2 : |θ| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hθ.1], hθ.2⟩
    have hge : |(n.1 : ℝ)| / 2 ≤ |(n.1 : ℝ) + θ| := by
      have := abs_sub_abs_le_abs_sub (n.1 : ℝ) (-θ)
      rw [abs_neg, sub_neg_eq_add] at this
      linarith
    have hsq : (n.1 : ℝ) ^ 2 / 4 ≤ ((n.1 : ℝ) + θ) ^ 2 := by
      have hsq' := pow_le_pow_left₀ (by positivity) hge 2
      rw [div_pow, sq_abs, sq_abs] at hsq'
      linarith
    have hsq_pos : 0 < (n.1 : ℝ) ^ 2 / 4 := by
      have hn0 : (n.1 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr n.2
      positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), one_div]
    calc (((n.1 : ℝ) + θ) ^ 2)⁻¹
        ≤ ((n.1 : ℝ) ^ 2 / 4)⁻¹ := inv_anti₀ hsq_pos hsq
      _ = u n := by dsimp [u]; ring

/-- Limit at `0` for `herglotzG`:
`herglotzG θ - 1 / θ² → π² / 3` as `θ → 0` (`θ ≠ 0`). -/
theorem tendsto_herglotzG_sub_inv_sq :
    Tendsto (fun θ : ℝ ↦ herglotzG θ - 1 / θ ^ 2) (𝓝[≠] 0) (𝓝 (Real.pi ^ 2 / 3)) := by
  have hnhds : Set.Icc (-1 / 2 : ℝ) (1 / 2) ∈ 𝓝 (0 : ℝ) :=
    Icc_mem_nhds (by norm_num) (by norm_num)
  have hcontAt : ContinuousAt herglotzTailG 0 := continuousOn_herglotzTailG.continuousAt hnhds
  have htend : Tendsto herglotzTailG (𝓝[≠] 0) (𝓝 (Real.pi ^ 2 / 3)) := by
    rw [← herglotzTailG_zero]
    exact hcontAt.tendsto.mono_left nhdsWithin_le_nhds
  exact htend.congr (fun θ ↦ (herglotzG_sub_inv_sq_eq_tail θ).symm)

/-- Limit at `0` for both `herglotzF - 1/θ²` and `herglotzG - 1/θ²`. -/
theorem lem_fg_lim0 :
    Tendsto (fun θ : ℝ ↦ herglotzF θ - 1 / θ ^ 2) (𝓝[≠] 0) (𝓝 (Real.pi ^ 2 / 3)) ∧
      Tendsto (fun θ : ℝ ↦ herglotzG θ - 1 / θ ^ 2) (𝓝[≠] 0) (𝓝 (Real.pi ^ 2 / 3)) :=
  ⟨tendsto_herglotzF_sub_inv_sq, tendsto_herglotzG_sub_inv_sq⟩

/-! ### Continuous `1`-periodic extension and Herglotz maximum principle -/

/-- The difference `f(θ) - g(θ)` extended by `0` at integers `θ ∈ ℤ`. -/
noncomputable def herglotzH (θ : ℝ) : ℝ :=
  @ite ℝ (θ ∈ Set.range (Int.cast : ℤ → ℝ)) (Classical.propDecidable _) 0
    (herglotzF θ - herglotzG θ)

/-- Unapplied unfolding lemma for `herglotzH`. -/
theorem herglotzH_def :
    herglotzH = fun θ : ℝ ↦
      @ite ℝ (θ ∈ Set.range (Int.cast : ℤ → ℝ)) (Classical.propDecidable _) 0
        (herglotzF θ - herglotzG θ) :=
  rfl

/-- Evaluation formula for `herglotzH`. -/
theorem herglotzH_apply (θ : ℝ) :
    herglotzH θ =
      @ite ℝ (θ ∈ Set.range (Int.cast : ℤ → ℝ)) (Classical.propDecidable _) 0
        (herglotzF θ - herglotzG θ) :=
  rfl

/-- `herglotzH` vanishes on all integers. -/
@[simp]
theorem herglotzH_int (k : ℤ) : herglotzH k = 0 := by
  rw [herglotzH_apply]
  exact (@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ absurd ⟨k, rfl⟩ h

/-- On `ℝ \ ℤ`, `herglotzH θ` equals `herglotzF θ - herglotzG θ`. -/
theorem herglotzH_of_not_mem {θ : ℝ} (hθ : θ ∉ Set.range (Int.cast : ℤ → ℝ)) :
    herglotzH θ = herglotzF θ - herglotzG θ := by
  rw [herglotzH_apply]
  exact (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ absurd h hθ

/-- `herglotzH` is `1`-periodic on `ℝ`. -/
theorem herglotzH_add_one (θ : ℝ) : herglotzH (θ + 1) = herglotzH θ := by
  by_cases h : θ ∈ Set.range (Int.cast : ℤ → ℝ)
  · rcases h with ⟨k, rfl⟩
    have hk1 : ((k + 1 : ℤ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    rw [← hk1, herglotzH_int, herglotzH_int]
  · have h1 : θ + 1 ∉ Set.range (Int.cast : ℤ → ℝ) := by
      rintro ⟨k, hk⟩
      exact h ⟨k - 1, by push_cast; linarith⟩
    rw [herglotzH_of_not_mem h1, herglotzH_of_not_mem h, herglotzF_add_one h, herglotzG_add_one h]

/-- Functional equation for `herglotzH` on `ℝ \ ℤ`. -/
theorem herglotzH_eqfun {θ : ℝ} (hθ : θ ∉ Set.range (Int.cast : ℤ → ℝ)) :
    herglotzH (θ / 2) + herglotzH ((θ + 1) / 2) = 4 * herglotzH θ := by
  have h1 := half_not_mem_range_intCast hθ
  have h2 := add_one_div_two_not_mem_range_intCast hθ
  rw [herglotzH_of_not_mem h1, herglotzH_of_not_mem h2, herglotzH_of_not_mem hθ]
  have hfg := lem_fg_eqfun hθ
  linarith

private lemma continuousOn_herglotzG_Ioo : ContinuousOn herglotzG (Set.Ioo (0 : ℝ) 1) := by
  let S : Finset ℤ := {0, -1}
  let tail : ℝ → ℝ := fun θ ↦ ∑' n : ↥((S : Set ℤ)ᶜ), 1 / ((n : ℝ) + θ) ^ 2
  have hsplit : ∀ θ : ℝ, herglotzG θ = 1 / θ ^ 2 + 1 / (θ - 1) ^ 2 + tail θ := by
    intro θ
    have h := (summable_one_div_int_add_sq_all θ).sum_add_tsum_compl (s := S)
    have hS : ∑ n ∈ S, 1 / ((n : ℝ) + θ) ^ 2 = 1 / θ ^ 2 + 1 / (θ - 1) ^ 2 := by
      rw [Finset.sum_insert (by decide), Finset.sum_singleton]
      push_cast
      ring_nf
    rw [← herglotzG_apply, hS] at h
    exact h.symm
  have htail_cont : ContinuousOn tail (Set.Icc (0 : ℝ) 1) := by
    let u : ↥((S : Set ℤ)ᶜ) → ℝ := fun n ↦ 4 / ((n.1 : ℝ) ^ 2)
    have hu : Summable u :=
      (((Real.summable_one_div_int_pow.mpr one_lt_two).subtype _).const_smul (4 : ℝ)).congr
        fun n ↦ by simp only [u, smul_eq_mul, Function.comp_apply]; ring
    refine continuousOn_tsum (fun n ↦ ?_) hu (fun n θ hθ ↦ ?_)
    · have hn0 : n.1 ≠ 0 := fun h ↦ n.2 (by simp [S, h])
      have hn1 : n.1 ≠ -1 := fun h ↦ n.2 (by simp [S, h])
      refine ContinuousOn.div continuousOn_const ?_ (fun θ hθ ↦ ?_)
      · fun_prop
      · have hne : (n.1 : ℝ) + θ ≠ 0 := by
          rcases le_or_gt 1 n.1 with hpos | hneg
          · have : (1 : ℝ) ≤ (n.1 : ℝ) := by exact_mod_cast hpos
            linarith [hθ.1]
          · have hle : n.1 ≤ -2 := by omega
            have : (n.1 : ℝ) ≤ -2 := by exact_mod_cast hle
            linarith [hθ.2]
        exact pow_ne_zero 2 hne
    · have hn0 : n.1 ≠ 0 := fun h ↦ n.2 (by simp [S, h])
      have hn1 : n.1 ≠ -1 := fun h ↦ n.2 (by simp [S, h])
      have hge : |(n.1 : ℝ)| / 2 ≤ |(n.1 : ℝ) + θ| := by
        rcases le_or_gt 1 n.1 with hpos | hneg
        · have hn_pos : (0 : ℝ) ≤ (n.1 : ℝ) := by exact_mod_cast (by omega : 0 ≤ n.1)
          rw [abs_of_nonneg hn_pos, abs_of_nonneg (by linarith [hθ.1])]
          linarith [hθ.1]
        · have hn_le : (n.1 : ℝ) ≤ -2 := by exact_mod_cast (by omega : n.1 ≤ -2)
          rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith [hθ.2])]
          linarith [hθ.2]
      have hsq : (n.1 : ℝ) ^ 2 / 4 ≤ ((n.1 : ℝ) + θ) ^ 2 := by
        have hsq' := pow_le_pow_left₀ (by positivity) hge 2
        rw [div_pow, sq_abs, sq_abs] at hsq'
        linarith
      have hsq_pos : 0 < (n.1 : ℝ) ^ 2 / 4 := by
        have : (n.1 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn0
        positivity
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), one_div]
      calc (((n.1 : ℝ) + θ) ^ 2)⁻¹
          ≤ ((n.1 : ℝ) ^ 2 / 4)⁻¹ := inv_anti₀ hsq_pos hsq
        _ = u n := by dsimp [u]; ring
  have h1 : ContinuousOn (fun θ : ℝ ↦ 1 / θ ^ 2) (Set.Ioo (0 : ℝ) 1) :=
    ContinuousOn.div continuousOn_const (by fun_prop) fun θ hθ ↦ pow_ne_zero 2 hθ.1.ne'
  have h2 : ContinuousOn (fun θ : ℝ ↦ 1 / (θ - 1) ^ 2) (Set.Ioo (0 : ℝ) 1) :=
    ContinuousOn.div continuousOn_const (by fun_prop) fun θ hθ ↦ pow_ne_zero 2 (by linarith [hθ.2])
  exact ((h1.add h2).add (htail_cont.mono Set.Ioo_subset_Icc_self)).congr fun θ _ ↦ hsplit θ

/-- `herglotzH` is continuous on all of `ℝ`. -/
theorem continuous_herglotzH : Continuous herglotzH := by
  have h0_val : herglotzH 0 = 0 := by simpa using herglotzH_int 0
  have hzero : ContinuousAt herglotzH 0 := by
    have htend_ne : Tendsto herglotzH (𝓝[≠] 0) (𝓝 (herglotzH 0)) := by
      have hlim : Tendsto (fun θ : ℝ ↦ (herglotzF θ - 1 / θ ^ 2) - (herglotzG θ - 1 / θ ^ 2))
          (𝓝[≠] 0) (𝓝 (Real.pi ^ 2 / 3 - Real.pi ^ 2 / 3)) :=
        lem_fg_lim0.1.sub lem_fg_lim0.2
      rw [sub_self] at hlim
      rw [h0_val]
      refine hlim.congr' ?_
      have hmem : Set.Ioo (-1 : ℝ) 1 \ {0} ∈ 𝓝[≠] (0 : ℝ) := by
        rw [Set.sdiff_eq, Set.inter_comm]
        exact inter_mem_nhdsWithin {0}ᶜ
          (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))
      filter_upwards [hmem] with θ hθ
      have hnot : θ ∉ Set.range (Int.cast : ℤ → ℝ) := by
        rintro ⟨k, rfl⟩
        have hk1 : (-1 : ℤ) < k := by exact_mod_cast hθ.1.1
        have hk2 : k < 1 := by exact_mod_cast hθ.1.2
        have hk0 : k ≠ 0 := fun h ↦ hθ.2 (by simp [h])
        omega
      rw [herglotzH_of_not_mem hnot]
      ring
    have hset : insert (0 : ℝ) ({0}ᶜ : Set ℝ) = Set.univ := by
      ext x
      simp [em]
    rw [ContinuousAt, ← nhdsWithin_univ, ← hset, nhdsWithin_insert, tendsto_sup]
    exact ⟨tendsto_pure_nhds herglotzH 0, htend_ne⟩
  have hIoo : ContinuousOn herglotzH (Set.Ioo (0 : ℝ) 1) := by
    have hF : ContinuousOn herglotzF (Set.Ioo (0 : ℝ) 1) := by
      refine ContinuousOn.div continuousOn_const (by fun_prop) fun θ hθ ↦ ?_
      have hnot : θ ∉ Set.range (Int.cast : ℤ → ℝ) := by
        rintro ⟨k, rfl⟩
        have hk1 : (0 : ℤ) < k := by exact_mod_cast hθ.1
        have hk2 : k < 1 := by exact_mod_cast hθ.2
        omega
      exact pow_ne_zero 2 (sin_pi_mul_ne_zero_of_not_mem_range_intCast hnot)
    refine (hF.sub continuousOn_herglotzG_Ioo).congr fun θ hθ ↦ ?_
    have hnot : θ ∉ Set.range (Int.cast : ℤ → ℝ) := by
      rintro ⟨k, rfl⟩
      have hk1 : (0 : ℤ) < k := by exact_mod_cast hθ.1
      have hk2 : k < 1 := by exact_mod_cast hθ.2
      omega
    exact herglotzH_of_not_mem hnot
  rw [continuous_iff_continuousAt]
  intro x
  let k : ℤ := ⌊x⌋
  have hper : Function.Periodic herglotzH 1 := herglotzH_add_one
  have heq : herglotzH = fun y ↦ herglotzH (y - k) := by
    ext y
    simpa [mul_one] using (hper.sub_int_mul_eq (x := y) k).symm
  have hcont_sub : ContinuousAt herglotzH (x - k) := by
    rcases eq_or_ne (x - k) 0 with hx0 | hx0
    · rwa [hx0]
    · have hmem : x - k ∈ Set.Ioo (0 : ℝ) 1 := by
        refine ⟨lt_of_le_of_ne (sub_nonneg.mpr (Int.floor_le x)) (Ne.symm hx0), ?_⟩
        exact sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one x)
      exact hIoo.continuousAt (isOpen_Ioo.mem_nhds hmem)
  rw [heq]
  exact hcont_sub.comp (f := fun y : ℝ ↦ y - (k : ℝ)) (by fun_prop)

private lemma periodic_le_zero_of_eqfun {φ : ℝ → ℝ}
    (hcont : Continuous φ) (hper : Function.Periodic φ 1) (hzero : φ 0 = 0)
    (heq : ∀ θ ∉ Set.range (Int.cast : ℤ → ℝ), φ (θ / 2) + φ ((θ + 1) / 2) = 4 * φ θ) :
    ∀ θ : ℝ, φ θ ≤ 0 := by
  obtain ⟨θ₀, hθ₀_mem, hθ₀_max⟩ := isCompact_Icc.exists_isMaxOn
    (⟨0, by norm_num⟩ : (Set.Icc (0 : ℝ) 1).Nonempty) hcont.continuousOn
  have hmax_all : ∀ y : ℝ, φ y ≤ φ θ₀ := by
    intro y
    have hy : y - ⌊y⌋ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr (Int.floor_le y),
        (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one y)).le⟩
    have hshift : φ y = φ (y - ⌊y⌋) := by
      simpa [mul_one] using (hper.sub_int_mul_eq (x := y) ⌊y⌋).symm
    rw [hshift]
    exact hθ₀_max hy
  have h0_le : 0 ≤ φ θ₀ := by
    rw [← hzero]
    exact hmax_all 0
  have hmax_le : φ θ₀ ≤ 0 := by
    rcases eq_or_lt_of_le hθ₀_mem.1 with h0 | h0
    · rw [← h0, hzero]
    · rcases eq_or_lt_of_le hθ₀_mem.2 with h1 | h1
      · have hper0 : φ 1 = φ 0 := by simpa using hper 0
        rw [h1, hper0, hzero]
      · have hnot : θ₀ ∉ Set.range (Int.cast : ℤ → ℝ) := by
          rintro ⟨k, rfl⟩
          have hk1 : (0 : ℤ) < k := by exact_mod_cast h0
          have hk2 : k < 1 := by exact_mod_cast h1
          omega
        have hfun := heq θ₀ hnot
        have h1' : φ (θ₀ / 2) ≤ φ θ₀ := hmax_all _
        have h2' : φ ((θ₀ + 1) / 2) ≤ φ θ₀ := hmax_all _
        linarith
  have hmax_zero : φ θ₀ = 0 := le_antisymm hmax_le h0_le
  intro θ
  linarith [hmax_all θ]

/-- By the Herglotz maximum principle, `herglotzH` is identically `0` on `ℝ`. -/
theorem herglotzH_eq_zero (θ : ℝ) : herglotzH θ = 0 := by
  have hper : Function.Periodic herglotzH 1 := herglotzH_add_one
  have h0 : herglotzH 0 = 0 := by simpa using herglotzH_int 0
  have hle : herglotzH θ ≤ 0 :=
    periodic_le_zero_of_eqfun continuous_herglotzH hper h0
      (fun x hx ↦ herglotzH_eqfun hx) θ
  have hge : -herglotzH θ ≤ 0 :=
    periodic_le_zero_of_eqfun continuous_herglotzH.neg (fun x ↦ by simp [hper x])
      (by simp [h0])
      (fun x hx ↦ by
        simp only [Pi.neg_apply]
        linarith [herglotzH_eqfun hx]) θ
  linarith

/-- On `ℝ \ ℤ`, `herglotzG θ = herglotzF θ`. -/
theorem herglotzG_eq_herglotzF {θ : ℝ} (hθ : θ ∉ Set.range (Int.cast : ℤ → ℝ)) :
    herglotzG θ = herglotzF θ := by
  have h0 := herglotzH_eq_zero θ
  rw [herglotzH_of_not_mem hθ] at h0
  linarith

/-- Partial fraction expansion of `π² / sin²(π θ)`:
for `θ ∈ ℝ \ ℤ`, `∑_{n ∈ ℤ} 1 / (n + θ)² = π² / sin²(π θ)`. -/
theorem prop_sumtheta2 {θ : ℝ} (hθ : ∀ n : ℤ, (n : ℝ) + θ ≠ 0) :
    HasSum (fun n : ℤ ↦ 1 / ((n : ℝ) + θ) ^ 2) (Real.pi ^ 2 / Real.sin (Real.pi * θ) ^ 2) := by
  have hnot := not_mem_range_intCast_of_add_ne_zero hθ
  have heq : herglotzG θ = Real.pi ^ 2 / Real.sin (Real.pi * θ) ^ 2 :=
    herglotzG_eq_herglotzF hnot
  rw [← heq]
  exact (summable_one_div_int_add_sq hnot).hasSum

/-- Shifted reciprocal-square partial fraction expansion:
for `μ ∉ 2πℤ`, `∑_{m ∈ ℤ} 1 / (2mπ - μ)² = 1 / (4 sin²(μ / 2))`. -/
theorem eq_summu2 {μ : ℝ} (hμ : ∀ m : ℤ, μ ≠ 2 * (m : ℝ) * Real.pi) :
    HasSum (fun m : ℤ ↦ 1 / (2 * (m : ℝ) * Real.pi - μ) ^ 2)
      (1 / (4 * Real.sin (μ / 2) ^ 2)) := by
  let θ : ℝ := -μ / (2 * Real.pi)
  have hθ : ∀ n : ℤ, (n : ℝ) + θ ≠ 0 := by
    intro n hn
    apply hμ n
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have h1 : (n : ℝ) * (2 * Real.pi) = μ := by
      dsimp [θ] at hn
      rw [neg_div] at hn
      have : (n : ℝ) = μ / (2 * Real.pi) := by linarith
      rw [this]
      exact div_mul_cancel₀ μ h2pi
    linear_combination -h1
  have hsum := (prop_sumtheta2 hθ).mul_left (1 / (2 * Real.pi) ^ 2)
  have hval : (1 / (2 * Real.pi) ^ 2) * (Real.pi ^ 2 / Real.sin (Real.pi * θ) ^ 2) =
      1 / (4 * Real.sin (μ / 2) ^ 2) := by
    have harg : Real.pi * θ = -(μ / 2) := by
      dsimp [θ]
      field_simp [Real.pi_ne_zero]
    rw [harg, Real.sin_neg, neg_sq]
    rcases eq_or_ne (Real.sin (μ / 2)) 0 with hsin | hsin
    · simp [hsin]
    · field_simp [Real.pi_ne_zero, hsin]
      ring
  rw [hval] at hsum
  refine hsum.congr_fun fun m ↦ ?_
  have heq : 2 * (m : ℝ) * Real.pi - μ = 2 * Real.pi * ((m : ℝ) + θ) := by
    dsimp [θ]
    field_simp [Real.pi_ne_zero]
    ring
  rw [heq]
  field_simp [Real.pi_ne_zero, hθ m]

end Papers.arxiv_2307_08063

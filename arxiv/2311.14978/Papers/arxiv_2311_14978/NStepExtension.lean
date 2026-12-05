module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fritz Schweiger, "On Moebius maps which are
   characterised by the configuration ot their dual maps", arXiv:2311.14978 (v1),
   https://arxiv.org/abs/2311.14978. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_2311_14978.Basic
public import Papers.arxiv_2311_14978.CaseMPP

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 4: `n`-Step Extensions and Full Jump Transformations

Formalization of Section 4 (`lines 288-309`) of Fritz Schweiger, *On Moebius maps which are
characterised by the configuration of their dual maps* (`arXiv:2311.14978`, 2023).

## Main declarations
- `iterJacobian`, `iterJacobian_add`: iterated Jacobian `ω_β^k(x)` along iterates `V_β^[k](x)`
  and its multiplicative cocycle identity `ω_β^{k + m}(x) = ω_β^k(V_β^[m](x)) * ω_β^m(x)`.
- `nStepDensity`, `nStepDensity_one_eq_alternating`, `nStepDensity_rec`,
  `nStepDensity_isInvariant`: series density `g_n(x)` of the `n`-step extension (`2^n + 1`
  branches), its step-by-step recurrence
  `g_{n-1}(x) = g_n(x) + g_n(V_β^[2^{n-1}] x) * ω_β^{2^{n-1}}(x)`,
  and inductive proof that `g_n` is an invariant density of the `n`-step extension.
- `theorem4_nStepDensity_tendsto`: Theorem 4 proving `lim_{n → ∞} g_n(x) = h(x) - h(V_β x) * ω_β(x)
  = h(V_α x) * ω_α(x)`.
- `remark4_fullJump_invariant`: Remark 4 proving that `g_∞(x) = h(V_α x) * ω_α(x)` is an
  invariant density of the countable-branch full jump transformation `U`.
- `remark5_caseMPP_g2_term`, `remark5_caseMPP_g2_leading_terms`: Remark 5 verifying the
  Fibonacci series expansion of `g_2(x)` in case `(-, +, +)` at `ν = 1`.

## Source correspondence
- Compiled `main.tex` (`arXiv:2311.14978`), Section 4
  (lines 288-309): Theorem 4 and Remarks 4-5.

## Formalization Notes
- In Section 4 (`line 293`), the recurrence relating consecutive `n`-step extension densities is
  printed as `g(x) = g_{n-1}(x) - g_n(V_\beta^n x)\omega_\beta^n(x)`, whereas the explicit series
  for `g_2(x)` (`line 294`) and `g_3(x)` (`line 296`) satisfy the exact additive `2^{n-1}`-shift
  identity `g_{n-1}(x) = g_n(x) + g_n(V_\beta^{2^{n-1}} x)\omega_\beta^{2^{n-1}}(x)`.
-/

@[expose] public section

namespace Papers.arxiv_2311_14978

/-- Iterated Jacobian `ω^[k](x)` of a branch `V` with Jacobian `ω`, defined inductively by
`ω^[0](x) = 1` and `ω^[k + 1](x) = ω(V^[k](x)) * ω^[k](x)`. -/
def iterJacobian (V ω : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | k + 1, x => ω (V^[k] x) * iterJacobian V ω k x

@[simp]
theorem iterJacobian_zero (V ω : ℝ → ℝ) (x : ℝ) :
    iterJacobian V ω 0 x = 1 := rfl

@[simp]
theorem iterJacobian_one (V ω : ℝ → ℝ) (x : ℝ) :
    iterJacobian V ω 1 x = ω x := by
  simp [iterJacobian]

theorem iterJacobian_succ (V ω : ℝ → ℝ) (k : ℕ) (x : ℝ) :
    iterJacobian V ω (k + 1) x = ω (V^[k] x) * iterJacobian V ω k x := rfl

theorem iterJacobian_nonneg {V ω : ℝ → ℝ} (hω : ∀ x, 0 ≤ ω x) (k : ℕ) (x : ℝ) :
    0 ≤ iterJacobian V ω k x := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [iterJacobian_succ]
    exact mul_nonneg (hω _) ih

/-- Cocycle property of iterated Jacobians: `ω^[k + m](x) = ω^[k](V^[m](x)) * ω^[m](x)`. -/
theorem iterJacobian_add (V ω : ℝ → ℝ) (k m : ℕ) (x : ℝ) :
    iterJacobian V ω (k + m) x =
      iterJacobian V ω k (V^[m] x) * iterJacobian V ω m x := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [Nat.succ_add, iterJacobian_succ, iterJacobian_succ, ih, Function.iterate_add_apply]
    ring

/-- Orbit weight `w(k, x) = h(V_β^[k](x)) * ω_β^[k](x)`. -/
def orbitWeight (V_β ω_β h : ℝ → ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  h (V_β^[k] x) * iterJacobian V_β ω_β k x

theorem orbitWeight_zero (V_β ω_β h : ℝ → ℝ) (x : ℝ) :
    orbitWeight V_β ω_β h 0 x = h x := by
  simp [orbitWeight]

theorem orbitWeight_one (V_β ω_β h : ℝ → ℝ) (x : ℝ) :
    orbitWeight V_β ω_β h 1 x = h (V_β x) * ω_β x := by
  simp [orbitWeight]

theorem orbitWeight_add (V_β ω_β h : ℝ → ℝ) (k m : ℕ) (x : ℝ) :
    orbitWeight V_β ω_β h (k + m) x =
      orbitWeight V_β ω_β h k (V_β^[m] x) * iterJacobian V_β ω_β m x := by
  simp only [orbitWeight, Function.iterate_add_apply, iterJacobian_add]
  ring

/-- Density `g_n(x)` of the `n`-step extension (`lines 291-296`):
`g_0(x) = h(x)` and for `n ≥ 1`,
`g_n(x) = ∑' m : ℕ, (h(V_β^[2^n * m] x) * ω_β^[2^n * m](x) -
  h(V_β^[2^n * m + 1] x) * ω_β^[2^n * m + 1](x))`. -/
noncomputable def nStepDensity (V_β ω_β h : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, x => h x
  | n + 1, x =>
    ∑' m : ℕ,
      (orbitWeight V_β ω_β h (2 ^ (n + 1) * m) x -
        orbitWeight V_β ω_β h (2 ^ (n + 1) * m + 1) x)

@[simp]
theorem nStepDensity_zero (V_β ω_β h : ℝ → ℝ) (x : ℝ) :
    nStepDensity V_β ω_β h 0 x = h x := rfl

theorem nStepDensity_succ (V_β ω_β h : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    nStepDensity V_β ω_β h (n + 1) x =
      ∑' m : ℕ,
        (orbitWeight V_β ω_β h (2 ^ (n + 1) * m) x -
          orbitWeight V_β ω_β h (2 ^ (n + 1) * m + 1) x) := rfl

/-- Helper: splitting a `ℕ`-indexed `tsum` into even (`2 * m`) and odd (`2 * m + 1`) indices. -/
private theorem tsum_even_add_odd {f : ℕ → ℝ} (hf : Summable f) :
    (∑' m : ℕ, f (2 * m)) + (∑' m : ℕ, f (2 * m + 1)) = ∑' k : ℕ, f k := by
  have heven : Summable (fun m : ℕ ↦ f (2 * m)) :=
    hf.comp_injective (fun a b h ↦ by omega)
  have hodd : Summable (fun m : ℕ ↦ f (2 * m + 1)) :=
    hf.comp_injective (fun a b h ↦ by omega)
  rw [← heven.tsum_add hodd]
  have hpair : ∀ N : ℕ,
      ∑ m ∈ Finset.range N, (f (2 * m) + f (2 * m + 1)) =
        ∑ k ∈ Finset.range (2 * N), f k := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, show 2 * (N + 1) = (2 * N + 1) + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ]
      ring
  have ht1 : Filter.Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N, (f (2 * m) + f (2 * m + 1)))
      Filter.atTop (nhds (∑' m : ℕ, (f (2 * m) + f (2 * m + 1)))) :=
    (heven.add hodd).hasSum.tendsto_sum_nat
  have ht2 : Filter.Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (2 * N), f k)
      Filter.atTop (nhds (∑' k : ℕ, f k)) :=
    hf.hasSum.tendsto_sum_nat.comp (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩)
  have ht1' : Filter.Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N, (f (2 * m) + f (2 * m + 1)))
      Filter.atTop (nhds (∑' k : ℕ, f k)) := by
    simpa only [hpair] using ht2
  exact tendsto_nhds_unique ht1 ht1'

/-- For `n = 1`, `g_1(x)` coincides with the alternating series
`∑' k : ℕ, (-1)^k * h(V_β^[k] x) * ω_β^[k](x)` (`line 291`, `293`). -/
theorem nStepDensity_one_eq_alternating {V_β ω_β h : ℝ → ℝ} {x : ℝ}
    (hsum : Summable fun k : ℕ ↦ orbitWeight V_β ω_β h k x) :
    nStepDensity V_β ω_β h 1 x =
      ∑' k : ℕ, (-1 : ℝ) ^ k * orbitWeight V_β ω_β h k x := by
  rw [nStepDensity_succ]
  have halt_sum : Summable (fun k : ℕ ↦ (-1 : ℝ) ^ k * orbitWeight V_β ω_β h k x) := by
    refine Summable.of_norm ?_
    simpa [norm_mul] using hsum.norm
  rw [← tsum_even_add_odd halt_sum]
  have heven : Summable (fun m : ℕ ↦ (-1 : ℝ) ^ (2 * m) * orbitWeight V_β ω_β h (2 * m) x) :=
    halt_sum.comp_injective (fun a b h ↦ by omega)
  have hodd : Summable (fun m : ℕ ↦
      (-1 : ℝ) ^ (2 * m + 1) * orbitWeight V_β ω_β h (2 * m + 1) x) :=
    halt_sum.comp_injective (fun a b h ↦ by omega)
  rw [← heven.tsum_add hodd]
  congr 1 with m
  have hp1 : (-1 : ℝ) ^ (2 * m) = 1 := Even.neg_one_pow (even_two_mul m)
  have hp2 : (-1 : ℝ) ^ (2 * m + 1) = -1 := Odd.neg_one_pow ⟨m, rfl⟩
  rw [pow_one, hp1, hp2]
  ring

/-- Exact step-by-step recurrence (`lines 293-296`): for every `n ≥ 1`,
`g_{n-1}(x) = g_n(x) + g_n(V_β^[2^{n-1}] x) * ω_β^[2^{n-1}](x)`. -/
theorem nStepDensity_rec {V_β ω_β h : ℝ → ℝ} {x : ℝ}
    (hsum_all : ∀ y, Summable fun k : ℕ ↦ orbitWeight V_β ω_β h k y)
    (n : ℕ) :
    nStepDensity V_β ω_β h n x =
      nStepDensity V_β ω_β h (n + 1) x +
        nStepDensity V_β ω_β h (n + 1) (V_β^[2 ^ n] x) * iterJacobian V_β ω_β (2 ^ n) x := by
  cases n with
  | zero =>
    rw [nStepDensity_zero, pow_zero, Function.iterate_one, iterJacobian_one]
    have h0 := hsum_all x
    have h1 := hsum_all (V_β x)
    have h_even : Summable (fun m : ℕ ↦ orbitWeight V_β ω_β h (2 ^ 1 * m) x) := by
      rw [pow_one]
      exact h0.comp_injective (fun a b hab ↦ by omega)
    have h_odd : Summable (fun m : ℕ ↦ orbitWeight V_β ω_β h (2 ^ 1 * m + 1) x) := by
      rw [pow_one]
      exact h0.comp_injective (fun a b hab ↦ by omega)
    have h1_even : Summable (fun m : ℕ ↦ orbitWeight V_β ω_β h (2 ^ 1 * m) (V_β x)) := by
      rw [pow_one]
      exact h1.comp_injective (fun a b hab ↦ by omega)
    have h1_odd : Summable (fun m : ℕ ↦ orbitWeight V_β ω_β h (2 ^ 1 * m + 1) (V_β x)) := by
      rw [pow_one]
      exact h1.comp_injective (fun a b hab ↦ by omega)
    have h_shift_even := h1_even.mul_right (ω_β x)
    have h_shift_odd := h1_odd.mul_right (ω_β x)
    rw [nStepDensity_succ, nStepDensity_succ, h_even.tsum_sub h_odd,
      ← (h1_even.sub h1_odd).tsum_mul_right]
    have hshift_eq : (fun m : ℕ ↦
        (orbitWeight V_β ω_β h (2 ^ 1 * m) (V_β x) -
          orbitWeight V_β ω_β h (2 ^ 1 * m + 1) (V_β x)) * ω_β x) =
        (fun m : ℕ ↦
          orbitWeight V_β ω_β h (2 ^ 1 * m + 1) x -
            orbitWeight V_β ω_β h (2 ^ 1 * (m + 1)) x) := by
      ext m
      have h1' : orbitWeight V_β ω_β h (2 ^ 1 * m) (V_β x) * ω_β x =
          orbitWeight V_β ω_β h (2 ^ 1 * m + 1) x := by
        have h := (orbitWeight_add V_β ω_β h (2 ^ 1 * m) 1 x).symm
        rw [Function.iterate_one, iterJacobian_one] at h
        exact h
      have h2' : orbitWeight V_β ω_β h (2 ^ 1 * m + 1) (V_β x) * ω_β x =
          orbitWeight V_β ω_β h (2 ^ 1 * (m + 1)) x := by
        have hidx : (2 ^ 1 * m + 1) + 1 = 2 ^ 1 * (m + 1) := by ring
        have h := (orbitWeight_add V_β ω_β h (2 ^ 1 * m + 1) 1 x).symm
        rw [Function.iterate_one, iterJacobian_one, hidx] at h
        exact h
      calc
        (orbitWeight V_β ω_β h (2 ^ 1 * m) (V_β x) -
            orbitWeight V_β ω_β h (2 ^ 1 * m + 1) (V_β x)) * ω_β x
            = orbitWeight V_β ω_β h (2 ^ 1 * m) (V_β x) * ω_β x -
                orbitWeight V_β ω_β h (2 ^ 1 * m + 1) (V_β x) * ω_β x := by ring
        _ = orbitWeight V_β ω_β h (2 ^ 1 * m + 1) x -
              orbitWeight V_β ω_β h (2 ^ 1 * (m + 1)) x := by rw [h1', h2']
    have h_even_shift : Summable (fun m : ℕ ↦ orbitWeight V_β ω_β h (2 ^ 1 * (m + 1)) x) := by
      rw [pow_one]
      exact h0.comp_injective (fun a b hab ↦ by omega)
    rw [hshift_eq, h_odd.tsum_sub h_even_shift]
    have h0_split := h_even.tsum_eq_zero_add
    have h0_val : orbitWeight V_β ω_β h (2 ^ 1 * 0) x = h x := by
      simp [orbitWeight_zero]
    rw [h0_val] at h0_split
    linarith
  | succ k =>
    let f : ℕ → ℝ := fun m ↦
      orbitWeight V_β ω_β h (2 ^ (k + 1) * m) x -
        orbitWeight V_β ω_β h (2 ^ (k + 1) * m + 1) x
    have h0 := hsum_all x
    have he : Summable (fun m : ℕ ↦ orbitWeight V_β ω_β h (2 ^ (k + 1) * m) x) :=
      h0.comp_injective (fun a b hab ↦ Nat.mul_left_cancel (Nat.two_pow_pos _) hab)
    have ho : Summable (fun m : ℕ ↦ orbitWeight V_β ω_β h (2 ^ (k + 1) * m + 1) x) :=
      h0.comp_injective
        (fun a b hab ↦ Nat.mul_left_cancel (Nat.two_pow_pos _) (Nat.succ_injective hab))
    have hf : Summable f := he.sub ho
    rw [nStepDensity_succ, nStepDensity_succ, nStepDensity_succ, ← tsum_even_add_odd hf]
    congr 1
    · congr 1 with m
      dsimp only [f]
      have hpow : 2 ^ (k + 1) * (2 * m) = 2 ^ (k + 2) * m := by
        rw [pow_succ]; ring
      rw [hpow]
    · have h1 := hsum_all (V_β^[2 ^ (k + 1)] x)
      have he1 : Summable (fun m : ℕ ↦
          orbitWeight V_β ω_β h (2 ^ (k + 2) * m) (V_β^[2 ^ (k + 1)] x)) :=
        h1.comp_injective (fun a b hab ↦ Nat.mul_left_cancel (Nat.two_pow_pos _) hab)
      have ho1 : Summable (fun m : ℕ ↦
          orbitWeight V_β ω_β h (2 ^ (k + 2) * m + 1) (V_β^[2 ^ (k + 1)] x)) :=
        h1.comp_injective
          (fun a b hab ↦ Nat.mul_left_cancel (Nat.two_pow_pos _) (Nat.succ_injective hab))
      rw [← (he1.sub ho1).tsum_mul_right]
      congr 1 with m
      dsimp only [f]
      have hidx1 : 2 ^ (k + 2) * m + 2 ^ (k + 1) = 2 ^ (k + 1) * (2 * m + 1) := by
        rw [pow_succ]; ring
      have hidx2 : (2 ^ (k + 2) * m + 1) + 2 ^ (k + 1) = 2 ^ (k + 1) * (2 * m + 1) + 1 := by
        rw [pow_succ]; ring
      have hw1 : orbitWeight V_β ω_β h (2 ^ (k + 2) * m) (V_β^[2 ^ (k + 1)] x) *
          iterJacobian V_β ω_β (2 ^ (k + 1)) x =
          orbitWeight V_β ω_β h (2 ^ (k + 1) * (2 * m + 1)) x :=
        (orbitWeight_add V_β ω_β h (2 ^ (k + 2) * m) (2 ^ (k + 1)) x).symm.trans (by rw [hidx1])
      have hw2 : orbitWeight V_β ω_β h (2 ^ (k + 2) * m + 1) (V_β^[2 ^ (k + 1)] x) *
          iterJacobian V_β ω_β (2 ^ (k + 1)) x =
          orbitWeight V_β ω_β h (2 ^ (k + 1) * (2 * m + 1) + 1) x :=
        (orbitWeight_add V_β ω_β h (2 ^ (k + 2) * m + 1) (2 ^ (k + 1)) x).symm.trans (by rw [hidx2])
      symm
      calc
        (orbitWeight V_β ω_β h (2 ^ (k + 2) * m) (V_β^[2 ^ (k + 1)] x) -
            orbitWeight V_β ω_β h (2 ^ (k + 2) * m + 1) (V_β^[2 ^ (k + 1)] x)) *
            iterJacobian V_β ω_β (2 ^ (k + 1)) x
            = orbitWeight V_β ω_β h (2 ^ (k + 2) * m) (V_β^[2 ^ (k + 1)] x) *
                iterJacobian V_β ω_β (2 ^ (k + 1)) x -
              orbitWeight V_β ω_β h (2 ^ (k + 2) * m + 1) (V_β^[2 ^ (k + 1)] x) *
                iterJacobian V_β ω_β (2 ^ (k + 1)) x := by ring
        _ = orbitWeight V_β ω_β h (2 ^ (k + 1) * (2 * m + 1)) x -
              orbitWeight V_β ω_β h (2 ^ (k + 1) * (2 * m + 1) + 1) x := by rw [hw1, hw2]

/-- Invariance of `g_n` for the `n`-step extension (`2^n + 1` branches `V_β^[j] ∘ V_α` for
`0 ≤ j < 2^n`, plus `V_β^[2^n]`), proved by induction on `n` via `nStepDensity_rec`
(`lines 289-296`). -/
theorem nStepDensity_isInvariant {V_α V_β ω_α ω_β h : ℝ → ℝ}
    (h_inv : ∀ x, h (V_α x) * ω_α x + h (V_β x) * ω_β x = h x)
    (hsum_all : ∀ y, Summable fun k : ℕ ↦ orbitWeight V_β ω_β h k y)
    (n : ℕ) (x : ℝ) :
    (∑ j ∈ Finset.range (2 ^ n),
        nStepDensity V_β ω_β h n (V_β^[j] (V_α x)) *
          iterJacobian V_β ω_β j (V_α x) * ω_α x) +
      nStepDensity V_β ω_β h n (V_β^[2 ^ n] x) * iterJacobian V_β ω_β (2 ^ n) x =
      nStepDensity V_β ω_β h n x := by
  induction n generalizing x with
  | zero =>
    simpa [nStepDensity_zero] using h_inv x
  | succ n ih =>
    have hsplit : ∀ y : ℝ,
        nStepDensity V_β ω_β h n y =
          nStepDensity V_β ω_β h (n + 1) y +
            nStepDensity V_β ω_β h (n + 1) (V_β^[2 ^ n] y) * iterJacobian V_β ω_β (2 ^ n) y :=
      fun y ↦ nStepDensity_rec hsum_all n
    have ihx := ih x
    have hsum_split :
        ∑ j ∈ Finset.range (2 ^ n),
          nStepDensity V_β ω_β h n (V_β^[j] (V_α x)) *
            iterJacobian V_β ω_β j (V_α x) * ω_α x =
        (∑ j ∈ Finset.range (2 ^ n),
          nStepDensity V_β ω_β h (n + 1) (V_β^[j] (V_α x)) *
            iterJacobian V_β ω_β j (V_α x) * ω_α x) +
        (∑ j ∈ Finset.range (2 ^ n),
          nStepDensity V_β ω_β h (n + 1) (V_β^[2 ^ n + j] (V_α x)) *
            iterJacobian V_β ω_β (2 ^ n + j) (V_α x) * ω_α x) := by
      rw [← Finset.sum_add_distrib]
      congr 1 with j
      rw [hsplit (V_β^[j] (V_α x)), Function.iterate_add_apply, iterJacobian_add]
      ring
    have hrange :
        ∑ j ∈ Finset.range (2 ^ (n + 1)),
          nStepDensity V_β ω_β h (n + 1) (V_β^[j] (V_α x)) *
            iterJacobian V_β ω_β j (V_α x) * ω_α x =
        (∑ j ∈ Finset.range (2 ^ n),
          nStepDensity V_β ω_β h (n + 1) (V_β^[j] (V_α x)) *
            iterJacobian V_β ω_β j (V_α x) * ω_α x) +
        (∑ j ∈ Finset.range (2 ^ n),
          nStepDensity V_β ω_β h (n + 1) (V_β^[2 ^ n + j] (V_α x)) *
            iterJacobian V_β ω_β (2 ^ n + j) (V_α x) * ω_α x) := by
      rw [pow_succ', two_mul, Finset.sum_range_add]
    have htail :
        nStepDensity V_β ω_β h n (V_β^[2 ^ n] x) * iterJacobian V_β ω_β (2 ^ n) x =
        nStepDensity V_β ω_β h (n + 1) (V_β^[2 ^ n] x) * iterJacobian V_β ω_β (2 ^ n) x +
          nStepDensity V_β ω_β h (n + 1) (V_β^[2 ^ (n + 1)] x) *
            iterJacobian V_β ω_β (2 ^ (n + 1)) x := by
      rw [hsplit (V_β^[2 ^ n] x), add_mul, mul_assoc, ← Function.iterate_add_apply,
        ← iterJacobian_add, ← two_mul, ← pow_succ']
    rw [hrange]
    linarith [hsplit x]

/-- **Theorem 4** (`arXiv:2311.14978`, Section 4, lines 298-300):
Whenever `∑' k : ℕ, h(V_β^[k] x) * ω_β^[k](x)` is summable with non-negative terms, the sequence
`(g_n(x))` of `n`-step extension densities converges as `n → ∞` to
`g_∞(x) = h(x) - h(V_β x) * ω_β(x) = h(V_α x) * ω_α(x)`. -/
theorem theorem4_nStepDensity_tendsto {V_α V_β ω_α ω_β h : ℝ → ℝ} {x : ℝ}
    (h_inv : h (V_α x) * ω_α x + h (V_β x) * ω_β x = h x)
    (hw_nonneg : ∀ k : ℕ, 0 ≤ orbitWeight V_β ω_β h k x)
    (hsum : Summable fun k : ℕ ↦ orbitWeight V_β ω_β h k x) :
    Filter.Tendsto (fun n : ℕ ↦ nStepDensity V_β ω_β h n x)
      Filter.atTop (nhds (h (V_α x) * ω_α x)) := by
  have hlim_eq : h x - h (V_β x) * ω_β x = h (V_α x) * ω_α x := by linarith
  rw [← hlim_eq]
  have htail_eq : ∀ N : ℕ,
      (∑' k : ℕ, orbitWeight V_β ω_β h (k + N) x) =
        (∑' k : ℕ, orbitWeight V_β ω_β h k x) -
          ∑ k ∈ Finset.range N, orbitWeight V_β ω_β h k x :=
    fun N ↦ eq_sub_of_add_eq' (hsum.sum_add_tsum_nat_add N)
  have htail_lim : Filter.Tendsto
      (fun N : ℕ ↦ ∑' k : ℕ, orbitWeight V_β ω_β h (k + N) x)
      Filter.atTop (nhds 0) := by
    have hsub0 :
        (∑' k : ℕ, orbitWeight V_β ω_β h k x) - ∑' k : ℕ, orbitWeight V_β ω_β h k x = 0 :=
      sub_self _
    rw [← hsub0]
    simp only [htail_eq]
    exact tendsto_const_nhds.sub hsum.hasSum.tendsto_sum_nat
  have hpow_lim : Filter.Tendsto
      (fun n : ℕ ↦ ∑' k : ℕ, orbitWeight V_β ω_β h (k + 2 ^ (n + 1)) x)
      Filter.atTop (nhds 0) :=
    htail_lim.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two |>.comp
      (Filter.tendsto_add_atTop_nat 1))
  have hbound : ∀ n : ℕ,
      ‖nStepDensity V_β ω_β h (n + 1) x - (h x - h (V_β x) * ω_β x)‖ ≤
        ∑' k : ℕ, orbitWeight V_β ω_β h (k + 2 ^ (n + 1)) x := by
    intro n
    rw [nStepDensity_succ]
    have he : Summable (fun m : ℕ ↦ orbitWeight V_β ω_β h (2 ^ (n + 1) * m) x) :=
      hsum.comp_injective (fun a b hab ↦ Nat.mul_left_cancel (Nat.two_pow_pos _) hab)
    have ho : Summable (fun m : ℕ ↦ orbitWeight V_β ω_β h (2 ^ (n + 1) * m + 1) x) :=
      hsum.comp_injective
        (fun a b hab ↦ Nat.mul_left_cancel (Nat.two_pow_pos _) (Nat.succ_injective hab))
    have hdiff : Summable (fun m : ℕ ↦
        orbitWeight V_β ω_β h (2 ^ (n + 1) * m) x -
          orbitWeight V_β ω_β h (2 ^ (n + 1) * m + 1) x) := he.sub ho
    rw [hdiff.tsum_eq_zero_add]
    have hm0 : orbitWeight V_β ω_β h (2 ^ (n + 1) * 0) x -
        orbitWeight V_β ω_β h (2 ^ (n + 1) * 0 + 1) x =
        h x - h (V_β x) * ω_β x := by
      simp [orbitWeight_zero, orbitWeight_one]
    rw [hm0, add_sub_cancel_left]
    have htail_sum : Summable (fun k : ℕ ↦ orbitWeight V_β ω_β h (k + 2 ^ (n + 1)) x) :=
      hsum.comp_injective (fun a b hab ↦ by omega)
    have hsub_le : ∀ m : ℕ,
        ‖orbitWeight V_β ω_β h (2 ^ (n + 1) * (m + 1)) x -
          orbitWeight V_β ω_β h (2 ^ (n + 1) * (m + 1) + 1) x‖ ≤
        orbitWeight V_β ω_β h ((2 ^ (n + 1) * m) + 2 ^ (n + 1)) x +
          orbitWeight V_β ω_β h ((2 ^ (n + 1) * m + 1) + 2 ^ (n + 1)) x := by
      intro m
      have hi1 : 2 ^ (n + 1) * (m + 1) = (2 ^ (n + 1) * m) + 2 ^ (n + 1) := by ring
      have hi2 : 2 ^ (n + 1) * (m + 1) + 1 = (2 ^ (n + 1) * m + 1) + 2 ^ (n + 1) := by ring
      rw [hi2, hi1, Real.norm_eq_abs]
      have h1 := hw_nonneg ((2 ^ (n + 1) * m) + 2 ^ (n + 1))
      have h2 := hw_nonneg ((2 ^ (n + 1) * m + 1) + 2 ^ (n + 1))
      exact le_trans (abs_sub _ _) (by rw [abs_of_nonneg h1, abs_of_nonneg h2])
    have hshift_diff : Summable (fun m : ℕ ↦
        orbitWeight V_β ω_β h (2 ^ (n + 1) * (m + 1)) x -
          orbitWeight V_β ω_β h (2 ^ (n + 1) * (m + 1) + 1) x) :=
      hdiff.comp_injective (fun a b hab ↦ by omega)
    have hdom_e : Summable (fun m : ℕ ↦
        orbitWeight V_β ω_β h ((2 ^ (n + 1) * m) + 2 ^ (n + 1)) x) :=
      htail_sum.comp_injective (fun a b hab ↦ Nat.mul_left_cancel (Nat.two_pow_pos _) hab)
    have hdom_o : Summable (fun m : ℕ ↦
        orbitWeight V_β ω_β h ((2 ^ (n + 1) * m + 1) + 2 ^ (n + 1)) x) :=
      htail_sum.comp_injective
        (fun a b hab ↦ Nat.mul_left_cancel (Nat.two_pow_pos _) (Nat.succ_injective hab))
    have hle1 : ‖∑' m : ℕ,
        (orbitWeight V_β ω_β h (2 ^ (n + 1) * (m + 1)) x -
          orbitWeight V_β ω_β h (2 ^ (n + 1) * (m + 1) + 1) x)‖ ≤
        ∑' m : ℕ, (orbitWeight V_β ω_β h ((2 ^ (n + 1) * m) + 2 ^ (n + 1)) x +
          orbitWeight V_β ω_β h ((2 ^ (n + 1) * m + 1) + 2 ^ (n + 1)) x) :=
      (norm_tsum_le_tsum_norm hshift_diff.norm).trans
        (Summable.tsum_le_tsum hsub_le hshift_diff.norm (hdom_e.add hdom_o))
    have hle2 : ∑' m : ℕ, (orbitWeight V_β ω_β h ((2 ^ (n + 1) * m) + 2 ^ (n + 1)) x +
          orbitWeight V_β ω_β h ((2 ^ (n + 1) * m + 1) + 2 ^ (n + 1)) x) ≤
        ∑' k : ℕ, orbitWeight V_β ω_β h (k + 2 ^ (n + 1)) x := by
      have h2 : 2 ≤ 2 ^ (n + 1) := by
        have : 1 ≤ n + 1 := Nat.succ_pos n
        exact le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) this)
      refine (hdom_e.add hdom_o).tsum_le_of_sum_range_le (fun N ↦ ?_)
      have hfin : ∑ m ∈ Finset.range N,
          (orbitWeight V_β ω_β h ((2 ^ (n + 1) * m) + 2 ^ (n + 1)) x +
            orbitWeight V_β ω_β h ((2 ^ (n + 1) * m + 1) + 2 ^ (n + 1)) x) ≤
          ∑ k ∈ Finset.range (2 ^ (n + 1) * N),
            orbitWeight V_β ω_β h (k + 2 ^ (n + 1)) x := by
        induction N with
        | zero => simp
        | succ N ih =>
          rw [Finset.sum_range_succ, Nat.mul_succ, Finset.sum_range_add]
          have hblock :
              orbitWeight V_β ω_β h ((2 ^ (n + 1) * N) + 2 ^ (n + 1)) x +
                orbitWeight V_β ω_β h ((2 ^ (n + 1) * N + 1) + 2 ^ (n + 1)) x ≤
              ∑ j ∈ Finset.range (2 ^ (n + 1)),
                orbitWeight V_β ω_β h ((2 ^ (n + 1) * N + j) + 2 ^ (n + 1)) x := by
            have hdecomp : 2 ^ (n + 1) = 2 + (2 ^ (n + 1) - 2) := by omega
            rw [hdecomp, Finset.sum_range_add, Finset.sum_range_succ, Finset.sum_range_one]
            have hnonneg_tail : 0 ≤ ∑ j ∈ Finset.range (2 ^ (n + 1) - 2),
                orbitWeight V_β ω_β h
                  ((2 + (2 ^ (n + 1) - 2)) * N + (2 + j) + (2 + (2 ^ (n + 1) - 2))) x :=
              Finset.sum_nonneg (fun j _ ↦ hw_nonneg _)
            simp only [add_zero]
            linarith
          linarith
      exact hfin.trans (htail_sum.sum_le_tsum _ (fun k _ ↦ hw_nonneg _))
    exact hle1.trans hle2
  have ht_shift : Filter.Tendsto (fun n : ℕ ↦ nStepDensity V_β ω_β h (n + 1) x)
      Filter.atTop (nhds (h x - h (V_β x) * ω_β x)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n ↦ norm_nonneg _) hbound hpow_lim
  exact (Filter.tendsto_add_atTop_iff_nat 1).mp ht_shift

/-- **Remark 4** (`arXiv:2311.14978`, Section 4, lines 301-305):
The limiting function `g_∞(x) = h(V_α x) * ω_α(x) = h(x) - h(V_β x) * ω_β(x)` is an invariant
density for the countable-branch full jump transformation `U` with inverse branches
`V_β^[n] ∘ V_α` (`n ≥ 0`), provided `∑' n : ℕ, h(V_β^[n](V_α x)) * ω_β^[n](V_α x) * ω_α(x)`
converges. -/
theorem remark4_fullJump_invariant {V_α V_β ω_α ω_β h : ℝ → ℝ} {x : ℝ}
    (h_inv : ∀ y, h (V_α y) * ω_α y + h (V_β y) * ω_β y = h y)
    (hsum : Summable fun n : ℕ ↦ orbitWeight V_β ω_β h n (V_α x) * ω_α x) :
    let g_inf : ℝ → ℝ := fun y ↦ h (V_α y) * ω_α y
    HasSum (fun n : ℕ ↦
        g_inf (V_β^[n] (V_α x)) * iterJacobian V_β ω_β n (V_α x) * ω_α x)
      (g_inf x) := by
  dsimp only
  have hg_eq : ∀ y : ℝ, h (V_α y) * ω_α y = h y - h (V_β y) * ω_β y := fun y ↦ by
    linarith [h_inv y]
  have hterm : (fun n : ℕ ↦
      (h (V_α (V_β^[n] (V_α x))) * ω_α (V_β^[n] (V_α x))) *
        iterJacobian V_β ω_β n (V_α x) * ω_α x) =
      (fun n : ℕ ↦
        orbitWeight V_β ω_β h n (V_α x) * ω_α x -
          orbitWeight V_β ω_β h (n + 1) (V_α x) * ω_α x) := by
    ext n
    rw [hg_eq (V_β^[n] (V_α x))]
    simp only [orbitWeight, Function.iterate_succ_apply', iterJacobian_succ]
    ring
  rw [hterm]
  have hsum_succ : Summable (fun n : ℕ ↦ orbitWeight V_β ω_β h (n + 1) (V_α x) * ω_α x) :=
    hsum.comp_injective (fun a b hab ↦ by omega)
  have htend : Filter.Tendsto (fun N : ℕ ↦
      ∑ n ∈ Finset.range N,
        (orbitWeight V_β ω_β h n (V_α x) * ω_α x -
          orbitWeight V_β ω_β h (n + 1) (V_α x) * ω_α x))
      Filter.atTop (nhds (h (V_α x) * ω_α x)) := by
    have htele : ∀ N : ℕ,
        ∑ n ∈ Finset.range N,
          (orbitWeight V_β ω_β h n (V_α x) * ω_α x -
            orbitWeight V_β ω_β h (n + 1) (V_α x) * ω_α x) =
        orbitWeight V_β ω_β h 0 (V_α x) * ω_α x -
          orbitWeight V_β ω_β h N (V_α x) * ω_α x :=
      fun N ↦ Finset.sum_range_sub' _ N
    simp only [htele, orbitWeight_zero]
    have hzero_lim : Filter.Tendsto (fun N : ℕ ↦ orbitWeight V_β ω_β h N (V_α x) * ω_α x)
        Filter.atTop (nhds 0) :=
      hsum.tendsto_atTop_zero
    simpa using tendsto_const_nhds.sub hzero_lim
  exact (hsum.sub hsum_succ).hasSum_iff_tendsto_nat.mpr htend

/-- **Remark 5** (`arXiv:2311.14978`, Section 4, lines 306-309):
In case `(-, +, +)` at `ν = 1`, where `h(x) = 1 / (1 - x)`, `V_α(x) = (1 - x) / (2 - x)`, and
`h(V_α^[k] x) * ω_α^[k](x) = 1 / ((F_k - F_{k-2}*x) * (F_{k+1} - F_{k-1}*x))`, each grouped
difference (`m ≥ 1`) in `g_2(x)` telescopes via the Fibonacci recurrence
`F_{4m+2} - F_{4m} = F_{4m+1}` and Cassini identity `F_{4m}^2 - F_{4m+2}*F_{4m-2} = -1` to
`F_{4m-2} / (F_{4m} - F_{4m-2}*x) - F_{4m} / (F_{4m+2} - F_{4m}*x)`, yielding leading terms
`1/(1 - x) - 1/(2 - x) + 2/(5 - 2x) - 5/(13 - 5x) + 13/(34 - 13x) - 34/(89 - 34x) + ...`. -/
theorem remark5_caseMPP_g2_term (m : ℕ) (hm : 1 ≤ m) {x : ℝ}
    (hden1 : shiftedFib (4 * m : ℕ) - shiftedFib (4 * m - 2 : ℕ) * x ≠ 0)
    (hden2 : shiftedFib (4 * m + 1 : ℕ) - shiftedFib (4 * m - 1 : ℕ) * x ≠ 0)
    (hden3 : shiftedFib (4 * m + 2 : ℕ) - shiftedFib (4 * m : ℕ) * x ≠ 0) :
    1 / ((shiftedFib (4 * m : ℕ) - shiftedFib (4 * m - 2 : ℕ) * x) *
          (shiftedFib (4 * m + 1 : ℕ) - shiftedFib (4 * m - 1 : ℕ) * x)) -
        1 / ((shiftedFib (4 * m + 1 : ℕ) - shiftedFib (4 * m - 1 : ℕ) * x) *
          (shiftedFib (4 * m + 2 : ℕ) - shiftedFib (4 * m : ℕ) * x)) =
      shiftedFib (4 * m - 2 : ℕ) / (shiftedFib (4 * m : ℕ) - shiftedFib (4 * m - 2 : ℕ) * x) -
        shiftedFib (4 * m : ℕ) / (shiftedFib (4 * m + 2 : ℕ) - shiftedFib (4 * m : ℕ) * x) := by
  have hk : 2 ≤ 4 * m := by omega
  have hfib_rec1 : shiftedFib (4 * m + 2 : ℕ) - shiftedFib (4 * m : ℕ) =
      shiftedFib (4 * m + 1 : ℕ) := by
    simp only [shiftedFib_natCast]
    have h1 : (4 * m + 2) + 1 = ((4 * m - 1) + 2) + 2 := by omega
    have h2 : (4 * m) + 1 = ((4 * m - 1) + 2) := by omega
    rw [h1, h2, Nat.fib_add_two]
    push_cast
    ring
  have hfib_rec2 : shiftedFib (4 * m : ℕ) - shiftedFib (4 * m - 2 : ℕ) =
      shiftedFib (4 * m - 1 : ℕ) := by
    simp only [shiftedFib_natCast]
    have h1 : (4 * m) + 1 = ((4 * m - 2) + 1) + 2 := by omega
    have h3 : (4 * m - 1) + 1 = ((4 * m - 2) + 1) + 1 := by
      have hsub : 4 * m - 1 = (4 * m - 2) + 1 := by omega
      rw [hsub]
    rw [h1, h3, Nat.fib_add_two]
    push_cast
    ring
  have hcassini : shiftedFib (4 * m : ℕ) ^ 2 -
      shiftedFib (4 * m + 2 : ℕ) * shiftedFib (4 * m - 2 : ℕ) = -1 := by
    have haux : ∀ k : ℕ,
        (Nat.fib (k + 2) : ℝ) ^ 2 - (Nat.fib (k + 4) : ℝ) * (Nat.fib k : ℝ) =
          (-1 : ℝ) ^ k := by
      intro k
      induction k with
      | zero => simp [Nat.fib_two]
      | succ k ih =>
        have hf4 : (Nat.fib (k + 5) : ℝ) = (Nat.fib (k + 3) : ℝ) + (Nat.fib (k + 4) : ℝ) := by
          exact_mod_cast (by simpa using Nat.fib_add_two (n := k + 3) :
            Nat.fib (k + 5) = Nat.fib (k + 3) + Nat.fib (k + 4))
        have hf3 : (Nat.fib (k + 3) : ℝ) = (Nat.fib (k + 1) : ℝ) + (Nat.fib (k + 2) : ℝ) := by
          exact_mod_cast (by simpa using Nat.fib_add_two (n := k + 1) :
            Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2))
        have hf2 : (Nat.fib (k + 2) : ℝ) = (Nat.fib k : ℝ) + (Nat.fib (k + 1) : ℝ) := by
          exact_mod_cast (by simpa using Nat.fib_add_two (n := k) :
            Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1))
        have hf4' : (Nat.fib (k + 4) : ℝ) = (Nat.fib (k + 2) : ℝ) + (Nat.fib (k + 3) : ℝ) := by
          exact_mod_cast (by simpa using Nat.fib_add_two (n := k + 2) :
            Nat.fib (k + 4) = Nat.fib (k + 2) + Nat.fib (k + 3))
        calc
          (Nat.fib (k + 3) : ℝ) ^ 2 - (Nat.fib (k + 5) : ℝ) * (Nat.fib (k + 1) : ℝ)
              = (Nat.fib (k + 3) : ℝ) ^ 2 -
                  ((Nat.fib (k + 3) : ℝ) + (Nat.fib (k + 4) : ℝ)) * (Nat.fib (k + 1) : ℝ) := by
                rw [hf4]
          _ = (Nat.fib (k + 3) : ℝ) * ((Nat.fib (k + 3) : ℝ) - (Nat.fib (k + 1) : ℝ)) -
                (Nat.fib (k + 4) : ℝ) * (Nat.fib (k + 1) : ℝ) := by ring
          _ = ((Nat.fib (k + 1) : ℝ) + (Nat.fib (k + 2) : ℝ)) * (Nat.fib (k + 2) : ℝ) -
                ((Nat.fib (k + 2) : ℝ) + ((Nat.fib (k + 1) : ℝ) + (Nat.fib (k + 2) : ℝ))) *
                  (Nat.fib (k + 1) : ℝ) := by
              rw [hf4', hf3]
              ring
          _ = -((Nat.fib (k + 2) : ℝ) ^ 2 - (Nat.fib (k + 4) : ℝ) * (Nat.fib k : ℝ)) := by
              rw [hf4', hf3, hf2]
              ring
          _ = (-1 : ℝ) ^ (k + 1) := by rw [ih, pow_succ]; ring
    simp only [shiftedFib_natCast]
    have hidx0 : (4 * m - 2) + 1 = 4 * m - 1 := by omega
    have hidx1 : (4 * m) + 1 = (4 * m - 1) + 2 := by omega
    have hidx2 : (4 * m + 2) + 1 = (4 * m - 1) + 4 := by omega
    rw [hidx0, hidx1, hidx2, haux (4 * m - 1),
      Odd.neg_one_pow (⟨2 * m - 1, by omega⟩ : Odd (4 * m - 1))]
  rw [div_sub_div _ _ (mul_ne_zero hden1 hden2) (mul_ne_zero hden2 hden3),
    div_sub_div _ _ hden1 hden3]
  refine (div_eq_div_iff (mul_ne_zero (mul_ne_zero hden1 hden2) (mul_ne_zero hden2 hden3))
    (mul_ne_zero hden1 hden3)).mpr ?_
  have hnum_lhs :
      1 * ((shiftedFib (4 * m + 1 : ℕ) - shiftedFib (4 * m - 1 : ℕ) * x) *
            (shiftedFib (4 * m + 2 : ℕ) - shiftedFib (4 * m : ℕ) * x)) -
        (shiftedFib (4 * m : ℕ) - shiftedFib (4 * m - 2 : ℕ) * x) *
          (shiftedFib (4 * m + 1 : ℕ) - shiftedFib (4 * m - 1 : ℕ) * x) * 1 =
      (shiftedFib (4 * m + 1 : ℕ) - shiftedFib (4 * m - 1 : ℕ) * x) ^ 2 := by
    calc
      1 * ((shiftedFib (4 * m + 1 : ℕ) - shiftedFib (4 * m - 1 : ℕ) * x) *
            (shiftedFib (4 * m + 2 : ℕ) - shiftedFib (4 * m : ℕ) * x)) -
          (shiftedFib (4 * m : ℕ) - shiftedFib (4 * m - 2 : ℕ) * x) *
            (shiftedFib (4 * m + 1 : ℕ) - shiftedFib (4 * m - 1 : ℕ) * x) * 1
          = (shiftedFib (4 * m + 1 : ℕ) - shiftedFib (4 * m - 1 : ℕ) * x) *
              ((shiftedFib (4 * m + 2 : ℕ) - shiftedFib (4 * m : ℕ)) -
                (shiftedFib (4 * m : ℕ) - shiftedFib (4 * m - 2 : ℕ)) * x) := by ring
      _ = (shiftedFib (4 * m + 1 : ℕ) - shiftedFib (4 * m - 1 : ℕ) * x) ^ 2 := by
          rw [hfib_rec1, hfib_rec2]; ring
  have hnum_rhs :
      shiftedFib (4 * m - 2 : ℕ) *
          (shiftedFib (4 * m + 2 : ℕ) - shiftedFib (4 * m : ℕ) * x) -
        (shiftedFib (4 * m : ℕ) - shiftedFib (4 * m - 2 : ℕ) * x) *
          shiftedFib (4 * m : ℕ) = 1 := by
    calc
      shiftedFib (4 * m - 2 : ℕ) *
            (shiftedFib (4 * m + 2 : ℕ) - shiftedFib (4 * m : ℕ) * x) -
          (shiftedFib (4 * m : ℕ) - shiftedFib (4 * m - 2 : ℕ) * x) *
            shiftedFib (4 * m : ℕ)
          = -(shiftedFib (4 * m : ℕ) ^ 2 -
              shiftedFib (4 * m + 2 : ℕ) * shiftedFib (4 * m - 2 : ℕ)) := by ring
      _ = 1 := by rw [hcassini]; ring
  rw [hnum_lhs, hnum_rhs]
  ring_nf

/-- Leading grouped terms (`m = 1` and `m = 2`) in Remark 5 (`line 308`):
`2 / (5 - 2x) - 5 / (13 - 5x)` and `13 / (34 - 13x) - 34 / (89 - 34x)`. -/
theorem remark5_caseMPP_g2_leading_terms (x : ℝ) :
    (shiftedFib (4 * 1 - 2 : ℕ) / (shiftedFib (4 * 1 : ℕ) - shiftedFib (4 * 1 - 2 : ℕ) * x) -
        shiftedFib (4 * 1 : ℕ) / (shiftedFib (4 * 1 + 2 : ℕ) - shiftedFib (4 * 1 : ℕ) * x) =
      2 / (5 - 2 * x) - 5 / (13 - 5 * x)) ∧
    (shiftedFib (4 * 2 - 2 : ℕ) / (shiftedFib (4 * 2 : ℕ) - shiftedFib (4 * 2 - 2 : ℕ) * x) -
        shiftedFib (4 * 2 : ℕ) / (shiftedFib (4 * 2 + 2 : ℕ) - shiftedFib (4 * 2 : ℕ) * x) =
      13 / (34 - 13 * x) - 34 / (89 - 34 * x)) := by
  simp only [shiftedFib_natCast]
  norm_num [Nat.fib_add_two]

end Papers.arxiv_2311_14978

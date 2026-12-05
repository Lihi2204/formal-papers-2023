/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rich\'ard Gr\"unwald and Zsolt P\'ales, "On
   the invariance of the arithmetic mean with respect to generalized Bajraktarevi\'c means",
   arXiv:2303.10997 (v1), https://arxiv.org/abs/2303.10997v1 (DOI:
   https://doi.org/10.1007/s10474-022-01230-5). Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_10997.FourthOrderDerivative

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Necessary Conditions for Arithmetic-Mean Invariance

Formalization of the first-, second-, third-, and fourth-order necessary conditions along the
diagonal for two $2$-variable generalized Bajraktarević means `bajraktarevicMean2 I f p` and
`bajraktarevicMean2 I g q` satisfying the arithmetic-mean invariance equation on a nonempty open
real interval `Real.IsOpenInterval` (`arXiv:2303.10997v1`, Section 6), proved under standard Lean
axioms in `Papers.arxiv_2303_10997`.

For the fourth-order necessary condition (`lemma4OC`), the first-order weight-balance hypothesis
`(14)` (, namely `p 0 / weightSum p = q 1 / weightSum q` and
`p 1 / weightSum p = q 0 / weightSum q`) is included explicitly; a concrete counterexample showing
that both fourth-order conclusions can fail without `(14)` is formalized separately in
`Papers/arxiv_2303_10997/Lemma4OCCounterexample.lean`.

## Main declarations

- **First- through fourth-order necessary conditions**:
  `lemma1OC`, `lemma2OC`, `lemma3OC`, `lemma4OC`.

## Source correspondence

- `main.tex` (`arXiv:2303.10997v1`):
  - Section 6 (Lemma 6 , , ): `lemma1OC`.
  - Section 6 (Lemma 7 , , ): `lemma2OC`.
  - Section 6 (Lemma 8 , , ): `lemma3OC`.
  - Section 6 (Lemma 9 , , ): `lemma4OC` (with `(14)` /
     explicitly included; see `Lemma4OCCounterexample.lean` for the necessity of
    this hypothesis).

## Formalization notes

- In `main.tex` (`arXiv:2303.10997v1`, Lemma 9, ,
  lines 609–620), the first-order weight-balance condition `(14)` is used in the
  proof via `(20)` and `(19)`, though omitted from the stated
  hypotheses. `lemma4OC` includes `(14)` explicitly, while `Lemma4OCCounterexample.lean` shows
  that both conclusions `(21)` and `(22)` can fail without it.
-/

namespace Papers.arxiv_2303_10997

open Filter PaperLib Set Topology

public section

/-! ### 1. Weight-Balance Algebraic Identities -/

private lemma mul_eq_mul_of_weightRatio_eq {I : Set ℝ} {p q : Fin 2 → ℝ → ℝ}
    (hp : ∀ k, ∀ x ∈ I, 0 < p k x) (hq : ∀ k, ∀ x ∈ I, 0 < q k x)
    (h1oc : ∀ x ∈ I,
      p 0 x / weightSum p x = q 1 x / weightSum q x ∧
        p 1 x / weightSum p x = q 0 x / weightSum q x)
    {x : ℝ} (hx : x ∈ I) : p 0 x * q 0 x = p 1 x * q 1 x := by
  have hp0 : weightSum p x ≠ 0 := weightSum_ne_zero hp hx
  have hq0 : weightSum q x ≠ 0 := weightSum_ne_zero hq hx
  have hfst := (h1oc x hx).1
  simp only [weightSum_apply] at hp0 hq0 hfst
  field_simp at hfst
  linarith

private lemma weightProd_div_sq_eq {I : Set ℝ} {p q : Fin 2 → ℝ → ℝ}
    (h1oc : ∀ x ∈ I,
      p 0 x / weightSum p x = q 1 x / weightSum q x ∧
        p 1 x / weightSum p x = q 0 x / weightSum q x)
    {x : ℝ} (hx : x ∈ I) :
    p 0 x * p 1 x / weightSum p x ^ 2 = q 0 x * q 1 x / weightSum q x ^ 2 := by
  obtain ⟨h1, h2⟩ := h1oc x hx
  calc
    p 0 x * p 1 x / weightSum p x ^ 2 =
        (p 0 x / weightSum p x) * (p 1 x / weightSum p x) := by ring
    _ = (q 1 x / weightSum q x) * (q 0 x / weightSum q x) := by rw [h1, h2]
    _ = q 0 x * q 1 x / weightSum q x ^ 2 := by ring

private lemma weightSub_div_eq {I : Set ℝ} {p q : Fin 2 → ℝ → ℝ}
    (h1oc : ∀ x ∈ I,
      p 0 x / weightSum p x = q 1 x / weightSum q x ∧
        p 1 x / weightSum p x = q 0 x / weightSum q x)
    {x : ℝ} (hx : x ∈ I) :
    (p 0 x - p 1 x) / weightSum p x = -((q 0 x - q 1 x) / weightSum q x) := by
  obtain ⟨h1, h2⟩ := h1oc x hx
  calc
    (p 0 x - p 1 x) / weightSum p x =
        p 0 x / weightSum p x - p 1 x / weightSum p x := by ring
    _ = q 1 x / weightSum q x - q 0 x / weightSum q x := by rw [h1, h2]
    _ = -((q 0 x - q 1 x) / weightSum q x) := by ring

/-! ### 2. First- and Second-Order Necessary Conditions -/

/-- First-order necessary condition on the diagonal: if `p i` and `q i` are continuous on `I` and
`∂ᵢ A_{f,p} + ∂ᵢ A_{g,q} = 1` along `diagMap`, then `p 0 / weightSum p = q 1 / weightSum q`,
`p 1 / weightSum p = q 0 / weightSum q`, and `p 0 * q 0 = p 1 * q 1` on `I`. -/
theorem lemma1OC {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {f g : ℝ → ℝ} (hf : DiffOrderOn 1 f I) (hg : DiffOrderOn 1 g I)
    (hf' : ∀ x ∈ I, deriv f x ≠ 0) (hg' : ∀ x ∈ I, deriv g x ≠ 0)
    {p q : Fin 2 → ℝ → ℝ} (hp : ∀ k, ∀ x ∈ I, 0 < p k x) (hq : ∀ k, ∀ x ∈ I, 0 < q k x)
    (i : Fin 2) (hpi : ContinuousOn (p i) I) (hqi : ContinuousOn (q i) I)
    (hsum : ∀ x ∈ I,
      (if i = 0
        then _root_.partialFst (bajraktarevicMean2 I f p) (diagMap x) +
          _root_.partialFst (bajraktarevicMean2 I g q) (diagMap x)
        else _root_.partialSnd (bajraktarevicMean2 I f p) (diagMap x) +
          _root_.partialSnd (bajraktarevicMean2 I g q) (diagMap x)) = 1) :
    (∀ x ∈ I, p 0 x / weightSum p x = q 1 x / weightSum q x ∧
        p 1 x / weightSum p x = q 0 x / weightSum q x) ∧
      ∀ x ∈ I, p 0 x * q 0 x = p 1 x * q 1 x := by
  have h1oc : ∀ x ∈ I,
      p 0 x / weightSum p x = q 1 x / weightSum q x ∧
        p 1 x / weightSum p x = q 0 x / weightSum q x := by
    intro x hx
    have hp0 : weightSum p x ≠ 0 := weightSum_ne_zero hp hx
    have hq0 : weightSum q x ≠ 0 := weightSum_ne_zero hq hx
    fin_cases i
    · have hpf := (theorem5_part_i_fst hI hf hf' hp hpi x hx).2
      have hqf := (theorem5_part_i_fst hI hg hg' hq hqi x hx).2
      have hs : _root_.partialFst (bajraktarevicMean2 I f p) (diagMap x) +
          _root_.partialFst (bajraktarevicMean2 I g q) (diagMap x) = 1 := by
        simpa using hsum x hx
      rw [hpf, hqf] at hs
      simp only [weightSum_apply] at hp0 hq0 hs ⊢
      constructor
      · field_simp at hs ⊢; linarith
      · field_simp at hs ⊢; linarith
    · have hpf := (theorem5_part_i_snd hI hf hf' hp hpi x hx).2
      have hqf := (theorem5_part_i_snd hI hg hg' hq hqi x hx).2
      have hs : _root_.partialSnd (bajraktarevicMean2 I f p) (diagMap x) +
          _root_.partialSnd (bajraktarevicMean2 I g q) (diagMap x) = 1 := by
        simpa using hsum x hx
      rw [hpf, hqf] at hs
      simp only [weightSum_apply] at hp0 hq0 hs ⊢
      constructor
      · field_simp at hs ⊢; linarith
      · field_simp at hs ⊢; linarith
  exact ⟨h1oc, fun x hx ↦ mul_eq_mul_of_weightRatio_eq hp hq h1oc hx⟩

/-- Second-order necessary condition on the diagonal: if `p 0 / weightSum p = q 1 / weightSum q`,
`p 1 / weightSum p = q 0 / weightSum q`, and `∂₁∂₂ A_{f,p} + ∂₁∂₂ A_{g,q} = 0` along `diagMap`,
then `(p 0 * p 1)' / (p 0 * p 1) + f'' / f' + (q 0 * q 1)' / (q 0 * q 1) + g'' / g' = 0` on `I`
and there exists `δ ≠ 0` such that `p 0 * q 0 = p 1 * q 1 = √(δ / (f' * g'))` on `I`. -/
theorem lemma2OC {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {f g : ℝ → ℝ} (hf : DiffOrderOn 2 f I) (hg : DiffOrderOn 2 g I)
    (hf' : ∀ x ∈ I, deriv f x ≠ 0) (hg' : ∀ x ∈ I, deriv g x ≠ 0)
    {p q : Fin 2 → ℝ → ℝ} (hp : ∀ k, ∀ x ∈ I, 0 < p k x) (hq : ∀ k, ∀ x ∈ I, 0 < q k x)
    (hp0 : DifferentiableOn ℝ (p 0) I) (hp1 : DifferentiableOn ℝ (p 1) I)
    (hq0 : DifferentiableOn ℝ (q 0) I) (hq1 : DifferentiableOn ℝ (q 1) I)
    (h1oc : ∀ x ∈ I,
      p 0 x / weightSum p x = q 1 x / weightSum q x ∧
        p 1 x / weightSum p x = q 0 x / weightSum q x)
    (hsum : ∀ x ∈ I,
      _root_.partialFst (_root_.partialSnd (bajraktarevicMean2 I f p)) (diagMap x) +
        _root_.partialFst (_root_.partialSnd (bajraktarevicMean2 I g q)) (diagMap x) = 0) :
    (∀ x ∈ I,
      (deriv (fun t ↦ p 0 t * p 1 t) x / (p 0 x * p 1 x) + iteratedDeriv 2 f x / deriv f x) +
        (deriv (fun t ↦ q 0 t * q 1 t) x / (q 0 x * q 1 x) +
          iteratedDeriv 2 g x / deriv g x) = 0) ∧
      ∃ δ : ℝ, δ ≠ 0 ∧ ∀ x ∈ I,
        p 0 x * q 0 x = Real.sqrt (δ / (deriv f x * deriv g x)) ∧
          p 1 x * q 1 x = Real.sqrt (δ / (deriv f x * deriv g x)) := by
  have hf_mix := (theorem5_part_ii hI hf hf' hp hp0 hp1).2
  have hg_mix := (theorem5_part_ii hI hg hg' hq hq0 hq1).2
  have h2oc : ∀ x ∈ I,
      (deriv (fun t ↦ p 0 t * p 1 t) x / (p 0 x * p 1 x) + iteratedDeriv 2 f x / deriv f x) +
        (deriv (fun t ↦ q 0 t * q 1 t) x / (q 0 x * q 1 x) +
          iteratedDeriv 2 g x / deriv g x) = 0 := by
    intro x hx
    have hs := hsum x hx
    rw [hf_mix x hx, hg_mix x hx, ← weightProd_div_sq_eq h1oc hx] at hs
    have hw_ne : p 0 x * p 1 x / weightSum p x ^ 2 ≠ 0 :=
      div_ne_zero (mul_ne_zero (hp 0 x hx).ne' (hp 1 x hx).ne')
        (pow_ne_zero 2 (weightSum_ne_zero hp hx))
    have hfac : -(p 0 x * p 1 x / weightSum p x ^ 2) *
        ((deriv (fun t ↦ p 0 t * p 1 t) x / (p 0 x * p 1 x) +
            iteratedDeriv 2 f x / deriv f x) +
          (deriv (fun t ↦ q 0 t * q 1 t) x / (q 0 x * q 1 x) +
            iteratedDeriv 2 g x / deriv g x)) = 0 := by
      linear_combination hs
    exact (mul_eq_zero.mp hfac).resolve_left (neg_ne_zero.mpr hw_ne)
  refine ⟨h2oc, ?_⟩
  let φ : ℝ → ℝ := fun t ↦ (p 0 t * p 1 t * deriv f t) * (q 0 t * q 1 t * deriv g t)
  have hφ_has : ∀ t ∈ I, HasDerivAt φ 0 t := by
    intro t ht
    have hprodP : HasDerivAt (fun s ↦ p 0 s * p 1 s) (deriv (fun s ↦ p 0 s * p 1 s) t) t :=
      ((hp0.differentiableAt (isOpenInterval_mem_nhds hI ht)).mul
        (hp1.differentiableAt (isOpenInterval_mem_nhds hI ht))).hasDerivAt
    have hprodQ : HasDerivAt (fun s ↦ q 0 s * q 1 s) (deriv (fun s ↦ q 0 s * q 1 s) t) t :=
      ((hq0.differentiableAt (isOpenInterval_mem_nhds hI ht)).mul
        (hq1.differentiableAt (isOpenInterval_mem_nhds hI ht))).hasDerivAt
    have hdf : HasDerivAt (deriv f) (iteratedDeriv 2 f t) t := by
      simpa only [iteratedDeriv_one] using hf.iteratedDeriv_succ hI (k := 1) (by omega) ht
    have hdg : HasDerivAt (deriv g) (iteratedDeriv 2 g t) t := by
      simpa only [iteratedDeriv_one] using hg.iteratedDeriv_succ hI (k := 1) (by omega) ht
    have hder := (hprodP.fun_mul hdf).fun_mul (hprodQ.fun_mul hdg)
    refine hder.congr_deriv ?_
    have hp0t : p 0 t ≠ 0 := (hp 0 t ht).ne'
    have hp1t : p 1 t ≠ 0 := (hp 1 t ht).ne'
    have hq0t : q 0 t ≠ 0 := (hq 0 t ht).ne'
    have hq1t : q 1 t ≠ 0 := (hq 1 t ht).ne'
    have hdft : deriv f t ≠ 0 := hf' t ht
    have hdgt : deriv g t ≠ 0 := hg' t ht
    have h2 := h2oc t ht
    field_simp at h2
    linear_combination h2
  have hφ_diff : DifferentiableOn ℝ φ I :=
    fun t ht ↦ (hφ_has t ht).differentiableAt.differentiableWithinAt
  obtain ⟨x₀, hx₀⟩ := hI.nonempty
  refine ⟨φ x₀, ?_, fun x hx ↦ ?_⟩
  · refine mul_ne_zero
      (mul_ne_zero (mul_ne_zero (hp 0 x₀ hx₀).ne' (hp 1 x₀ hx₀).ne') (hf' x₀ hx₀))
      (mul_ne_zero (mul_ne_zero (hq 0 x₀ hx₀).ne' (hq 1 x₀ hx₀).ne') (hg' x₀ hx₀))
  · have hconst : φ x = φ x₀ :=
      eq_const_of_deriv_eq_zero hI hφ_diff (fun t ht ↦ (hφ_has t ht).deriv) hx hx₀
    have hpq : p 0 x * q 0 x = p 1 x * q 1 x := mul_eq_mul_of_weightRatio_eq hp hq h1oc hx
    have hsq : (p 0 x * q 0 x) ^ 2 = φ x₀ / (deriv f x * deriv g x) := by
      have hdf : deriv f x ≠ 0 := hf' x hx
      have hdg : deriv g x ≠ 0 := hg' x hx
      have hφ' : (p 0 x * q 0 x) ^ 2 * (deriv f x * deriv g x) = φ x₀ := by
        calc
          (p 0 x * q 0 x) ^ 2 * (deriv f x * deriv g x) =
              (p 0 x * q 0 x) * (p 1 x * q 1 x) * (deriv f x * deriv g x) := by rw [hpq]; ring
          _ = φ x := by dsimp only [φ]; ring
          _ = φ x₀ := hconst
      field_simp
      linarith
    have hsqrt : p 0 x * q 0 x = Real.sqrt (φ x₀ / (deriv f x * deriv g x)) := by
      rw [← hsq]
      exact (Real.sqrt_sq (mul_pos (hp 0 x hx) (hq 0 x hx)).le).symm
    exact ⟨hsqrt, hpq ▸ hsqrt⟩

/-! ### 3. Third- and Fourth-Order Necessary Conditions -/

/-- Third-order necessary condition on the diagonal: under the first-order weight-balance and
second-order logarithmic-derivative identities, together with `∂₁²∂₂ A_{f,p} + ∂₁²∂₂ A_{g,q} = 0`
along `diagMap`, the weighted Schwarzian sum
`((p 0 - p 1) / weightSum p) * S(f) + ((q 0 - q 1) / weightSum q) * S(g)` and
`(p 0 - p 1) * (S(f) - S(g))` vanish on `I`. -/
theorem lemma3OC {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {f g : ℝ → ℝ} (hf : DiffOrderOn 3 f I) (hg : DiffOrderOn 3 g I)
    (hf' : ∀ x ∈ I, deriv f x ≠ 0) (hg' : ∀ x ∈ I, deriv g x ≠ 0)
    {p q : Fin 2 → ℝ → ℝ} (hp : ∀ k, ∀ x ∈ I, 0 < p k x) (hq : ∀ k, ∀ x ∈ I, 0 < q k x)
    (hp0 : DiffOrderOn 2 (p 0) I) (hp1 : DiffOrderOn 2 (p 1) I)
    (hq0 : DiffOrderOn 2 (q 0) I) (hq1 : DiffOrderOn 2 (q 1) I)
    (h1oc : ∀ x ∈ I,
      p 0 x / weightSum p x = q 1 x / weightSum q x ∧
        p 1 x / weightSum p x = q 0 x / weightSum q x)
    (h2oc : ∀ x ∈ I,
      (deriv (fun t ↦ p 0 t * p 1 t) x / (p 0 x * p 1 x) + iteratedDeriv 2 f x / deriv f x) +
        (deriv (fun t ↦ q 0 t * q 1 t) x / (q 0 x * q 1 x) +
          iteratedDeriv 2 g x / deriv g x) = 0)
    (hsum : ∀ x ∈ I,
      _root_.partialFst^[2] (_root_.partialSnd (bajraktarevicMean2 I f p)) (diagMap x) +
        _root_.partialFst^[2] (_root_.partialSnd (bajraktarevicMean2 I g q)) (diagMap x) = 0) :
    (∀ x ∈ I,
      ((p 0 x - p 1 x) / weightSum p x) * Dynamics.schwarzian f x +
        ((q 0 x - q 1 x) / weightSum q x) * Dynamics.schwarzian g x = 0) ∧
      ∀ x ∈ I, (p 0 x - p 1 x) * (Dynamics.schwarzian f x - Dynamics.schwarzian g x) = 0 := by
  have hf3 := (theorem5_part_iii hI hf hf' hp hp0 hp1).2
  have hg3 := (theorem5_part_iii hI hg hg' hq hq0 hq1).2
  have h3oc : ∀ x ∈ I,
      ((p 0 x - p 1 x) / weightSum p x) * Dynamics.schwarzian f x +
        ((q 0 x - q 1 x) / weightSum q x) * Dynamics.schwarzian g x = 0 := by
    intro x hx
    have hA_ev : (fun t ↦ (p 0 t - p 1 t) / weightSum p t) =ᶠ[𝓝 x]
        fun t ↦ -((q 0 t - q 1 t) / weightSum q t) :=
      Filter.eventually_of_mem (isOpenInterval_mem_nhds hI hx) fun t ht ↦ weightSub_div_eq h1oc ht
    have hA_d1 : deriv (fun t ↦ (p 0 t - p 1 t) / weightSum p t) x =
        -deriv (fun t ↦ (q 0 t - q 1 t) / weightSum q t) x := by
      rw [hA_ev.deriv_eq, ← iteratedDeriv_one, iteratedDeriv_fun_neg, iteratedDeriv_one]
    have hA_d2 : iteratedDeriv 2 (fun t ↦ (p 0 t - p 1 t) / weightSum p t) x =
        -iteratedDeriv 2 (fun t ↦ (q 0 t - q 1 t) / weightSum q t) x := by
      rw [hA_ev.iteratedDeriv_eq 2, iteratedDeriv_fun_neg]
    have hWL_ev : (fun t ↦ (p 0 t * p 1 t / weightSum p t ^ 2) *
          (deriv (fun s ↦ p 0 s * p 1 s) t / (p 0 t * p 1 t) +
            iteratedDeriv 2 f t / deriv f t)) =ᶠ[𝓝 x]
        fun t ↦ -((q 0 t * q 1 t / weightSum q t ^ 2) *
          (deriv (fun s ↦ q 0 s * q 1 s) t / (q 0 t * q 1 t) +
            iteratedDeriv 2 g t / deriv g t)) := by
      refine Filter.eventually_of_mem (isOpenInterval_mem_nhds hI hx) fun t ht ↦ ?_
      dsimp only
      rw [weightProd_div_sq_eq h1oc ht, eq_neg_of_add_eq_zero_left (h2oc t ht)]
      ring
    have hWL_d1 : deriv (fun t ↦ (p 0 t * p 1 t / weightSum p t ^ 2) *
          (deriv (fun s ↦ p 0 s * p 1 s) t / (p 0 t * p 1 t) +
            iteratedDeriv 2 f t / deriv f t)) x =
        -deriv (fun t ↦ (q 0 t * q 1 t / weightSum q t ^ 2) *
          (deriv (fun s ↦ q 0 s * q 1 s) t / (q 0 t * q 1 t) +
            iteratedDeriv 2 g t / deriv g t)) x := by
      rw [hWL_ev.deriv_eq, ← iteratedDeriv_one, iteratedDeriv_fun_neg, iteratedDeriv_one]
    have hw_eq := weightProd_div_sq_eq h1oc hx
    have hA_eq := weightSub_div_eq h1oc hx
    have hL_eq : deriv (fun t ↦ p 0 t * p 1 t) x / (p 0 x * p 1 x) +
        iteratedDeriv 2 f x / deriv f x =
        -(deriv (fun t ↦ q 0 t * q 1 t) x / (q 0 x * q 1 x) +
          iteratedDeriv 2 g x / deriv g x) :=
      eq_neg_of_add_eq_zero_left (h2oc x hx)
    have hs := hsum x hx
    rw [hf3 x hx, hg3 x hx, hA_d1, hA_d2, hWL_d1, hL_eq] at hs
    have hp00 : p 0 x ≠ 0 := (hp 0 x hx).ne'
    have hp10 : p 1 x ≠ 0 := (hp 1 x hx).ne'
    have hq00 : q 0 x ≠ 0 := (hq 0 x hx).ne'
    have hq10 : q 1 x ≠ 0 := (hq 1 x hx).ne'
    have hwp : weightSum p x ≠ 0 := weightSum_ne_zero hp hx
    have hwq : weightSum q x ≠ 0 := weightSum_ne_zero hq hx
    have hS1 : (3 * weightSum p x * (p 0 x - p 1 x) / (16 * (p 0 x * p 1 x))) +
        (3 * weightSum q x * (q 0 x - q 1 x) / (16 * (q 0 x * q 1 x))) = 0 := by
      have hp_id : 3 * weightSum p x * (p 0 x - p 1 x) / (16 * (p 0 x * p 1 x)) =
          (3 / 16 : ℝ) * ((p 0 x - p 1 x) / weightSum p x) /
            (p 0 x * p 1 x / weightSum p x ^ 2) := by
        field_simp
      have hq_id : 3 * weightSum q x * (q 0 x - q 1 x) / (16 * (q 0 x * q 1 x)) =
          (3 / 16 : ℝ) * ((q 0 x - q 1 x) / weightSum q x) /
            (q 0 x * q 1 x / weightSum q x ^ 2) := by
        field_simp
      rw [hp_id, hq_id, hw_eq, hA_eq]
      ring
    have hS2 : (3 * (p 0 x * p 1 x) / (4 * weightSum p x ^ 2)) *
          ((p 0 x - p 1 x) / weightSum p x) +
        (3 * (q 0 x * q 1 x) / (4 * weightSum q x ^ 2)) *
          ((q 0 x - q 1 x) / weightSum q x) = 0 := by
      have hpfac : 3 * (p 0 x * p 1 x) / (4 * weightSum p x ^ 2) =
          (3 / 4 : ℝ) * (p 0 x * p 1 x / weightSum p x ^ 2) := by ring
      have hqfac : 3 * (q 0 x * q 1 x) / (4 * weightSum q x ^ 2) =
          (3 / 4 : ℝ) * (q 0 x * q 1 x / weightSum q x ^ 2) := by ring
      rw [hpfac, hqfac, hw_eq, hA_eq]
      ring
    have hs' : -(p 0 x * p 1 x / (2 * weightSum p x ^ 2)) * ((p 0 x - p 1 x) / weightSum p x) *
          Dynamics.schwarzian f x -
        (q 0 x * q 1 x / (2 * weightSum q x ^ 2)) * ((q 0 x - q 1 x) / weightSum q x) *
          Dynamics.schwarzian g x = 0 := by
      linear_combination hs +
        (deriv (fun t ↦ (q 0 t - q 1 t) / weightSum q t) x) ^ 2 * hS1 -
        (deriv (fun t ↦ q 0 t * q 1 t) x / (q 0 x * q 1 x) +
          iteratedDeriv 2 g x / deriv g x) ^ 2 * hS2
    have hq_half : q 0 x * q 1 x / (2 * weightSum q x ^ 2) =
        p 0 x * p 1 x / (2 * weightSum p x ^ 2) := by
      calc
        q 0 x * q 1 x / (2 * weightSum q x ^ 2) =
            (q 0 x * q 1 x / weightSum q x ^ 2) / 2 := by ring
        _ = (p 0 x * p 1 x / weightSum p x ^ 2) / 2 := by rw [← hw_eq]
        _ = p 0 x * p 1 x / (2 * weightSum p x ^ 2) := by ring
    have hcancel : (p 0 x * p 1 x / (2 * weightSum p x ^ 2)) *
        (((p 0 x - p 1 x) / weightSum p x) * Dynamics.schwarzian f x +
          ((q 0 x - q 1 x) / weightSum q x) * Dynamics.schwarzian g x) = 0 := by
      rw [hq_half] at hs'
      linear_combination -hs'
    have hw_half : p 0 x * p 1 x / (2 * weightSum p x ^ 2) ≠ 0 :=
      div_ne_zero (mul_ne_zero hp00 hp10) (mul_ne_zero two_ne_zero (pow_ne_zero 2 hwp))
    exact (mul_eq_zero.mp hcancel).resolve_left hw_half
  refine ⟨h3oc, fun x hx ↦ ?_⟩
  have hA := weightSub_div_eq h1oc hx
  have hwp : weightSum p x ≠ 0 := weightSum_ne_zero hp hx
  have h3 := h3oc x hx
  rw [show (q 0 x - q 1 x) / weightSum q x = -((p 0 x - p 1 x) / weightSum p x) by
    linarith [hA]] at h3
  field_simp at h3
  linarith

/-- Fourth-order necessary condition on the diagonal (with first-order weight balance explicitly
included): if `p 0 / weightSum p = q 1 / weightSum q` and `p 1 / weightSum p = q 0 / weightSum q`,
the second-order logarithmic-derivative balance and third-order weighted Schwarzian balance hold on
`I`, and `∂₁²∂₂² A_{f,p} + ∂₁²∂₂² A_{g,q} = 0` along `diagMap`, then
`S(f)' - 2 ((p 0 * p 1)' / (p 0 * p 1) + f'' / f') S(f) + S(g)' -`
`2 ((q 0 * q 1)' / (q 0 * q 1) + g'' / g') S(g) = 0`
and `(p 0 - p 1) * (S(f)' + S(g)') = 0` hold on `I`. -/
theorem lemma4OC {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {f g : ℝ → ℝ} (hf : DiffOrderOn 4 f I) (hg : DiffOrderOn 4 g I)
    (hf' : ∀ x ∈ I, deriv f x ≠ 0) (hg' : ∀ x ∈ I, deriv g x ≠ 0)
    {p q : Fin 2 → ℝ → ℝ} (hp : ∀ k, ∀ x ∈ I, 0 < p k x) (hq : ∀ k, ∀ x ∈ I, 0 < q k x)
    (hp0 : DiffOrderOn 2 (p 0) I) (hp1 : DiffOrderOn 2 (p 1) I)
    (hq0 : DiffOrderOn 2 (q 0) I) (hq1 : DiffOrderOn 2 (q 1) I)
    (h1oc : ∀ x ∈ I,
      p 0 x / weightSum p x = q 1 x / weightSum q x ∧
        p 1 x / weightSum p x = q 0 x / weightSum q x)
    (h2oc : ∀ x ∈ I,
      (deriv (fun t ↦ p 0 t * p 1 t) x / (p 0 x * p 1 x) + iteratedDeriv 2 f x / deriv f x) +
        (deriv (fun t ↦ q 0 t * q 1 t) x / (q 0 x * q 1 x) +
          iteratedDeriv 2 g x / deriv g x) = 0)
    (h3oc : ∀ x ∈ I,
      ((p 0 x - p 1 x) / weightSum p x) * Dynamics.schwarzian f x +
        ((q 0 x - q 1 x) / weightSum q x) * Dynamics.schwarzian g x = 0)
    (hsum : ∀ x ∈ I,
      _root_.partialFst^[2] (_root_.partialSnd^[2] (bajraktarevicMean2 I f p)) (diagMap x) +
        _root_.partialFst^[2] (_root_.partialSnd^[2] (bajraktarevicMean2 I g q)) (diagMap x) =
          0) :
    (∀ x ∈ I,
      deriv (Dynamics.schwarzian f) x -
          2 * (deriv (fun t ↦ p 0 t * p 1 t) x / (p 0 x * p 1 x) +
              iteratedDeriv 2 f x / deriv f x) *
            Dynamics.schwarzian f x +
        deriv (Dynamics.schwarzian g) x -
          2 * (deriv (fun t ↦ q 0 t * q 1 t) x / (q 0 x * q 1 x) +
              iteratedDeriv 2 g x / deriv g x) *
            Dynamics.schwarzian g x = 0) ∧
      ∀ x ∈ I,
        (p 0 x - p 1 x) *
          (deriv (Dynamics.schwarzian f) x + deriv (Dynamics.schwarzian g) x) = 0 := by
  have hf4 := (theorem5_part_iv_diffOrderOn hI hf hf' hp hp0 hp1).2
  have hg4 := (theorem5_part_iv_diffOrderOn hI hg hg' hq hq0 hq1).2
  have h4oc : ∀ x ∈ I,
      deriv (Dynamics.schwarzian f) x -
          2 * (deriv (fun t ↦ p 0 t * p 1 t) x / (p 0 x * p 1 x) +
              iteratedDeriv 2 f x / deriv f x) *
            Dynamics.schwarzian f x +
        deriv (Dynamics.schwarzian g) x -
          2 * (deriv (fun t ↦ q 0 t * q 1 t) x / (q 0 x * q 1 x) +
              iteratedDeriv 2 g x / deriv g x) *
            Dynamics.schwarzian g x = 0 := by
    intro x hx
    have hw_ev : (fun t ↦ p 0 t * p 1 t / weightSum p t ^ 2) =ᶠ[𝓝 x]
        fun t ↦ q 0 t * q 1 t / weightSum q t ^ 2 :=
      Filter.eventually_of_mem (isOpenInterval_mem_nhds hI hx) fun t ht ↦
        weightProd_div_sq_eq h1oc ht
    have hw_d1 : deriv (fun t ↦ p 0 t * p 1 t / weightSum p t ^ 2) x =
        deriv (fun t ↦ q 0 t * q 1 t / weightSum q t ^ 2) x := hw_ev.deriv_eq
    have hw_d2 : iteratedDeriv 2 (fun t ↦ p 0 t * p 1 t / weightSum p t ^ 2) x =
        iteratedDeriv 2 (fun t ↦ q 0 t * q 1 t / weightSum q t ^ 2) x := hw_ev.iteratedDeriv_eq 2
    have hA_ev : (fun t ↦ (p 0 t - p 1 t) / weightSum p t) =ᶠ[𝓝 x]
        fun t ↦ -((q 0 t - q 1 t) / weightSum q t) :=
      Filter.eventually_of_mem (isOpenInterval_mem_nhds hI hx) fun t ht ↦ weightSub_div_eq h1oc ht
    have hA_d1 : deriv (fun t ↦ (p 0 t - p 1 t) / weightSum p t) x =
        -deriv (fun t ↦ (q 0 t - q 1 t) / weightSum q t) x := by
      rw [hA_ev.deriv_eq, ← iteratedDeriv_one, iteratedDeriv_fun_neg, iteratedDeriv_one]
    have hL_ev : (fun t ↦ deriv (fun s ↦ p 0 s * p 1 s) t / (p 0 t * p 1 t) +
          iteratedDeriv 2 f t / deriv f t) =ᶠ[𝓝 x]
        fun t ↦ -(deriv (fun s ↦ q 0 s * q 1 s) t / (q 0 t * q 1 t) +
          iteratedDeriv 2 g t / deriv g t) :=
      Filter.eventually_of_mem (isOpenInterval_mem_nhds hI hx) fun t ht ↦
        eq_neg_of_add_eq_zero_left (h2oc t ht)
    have hL_d1 : deriv (fun t ↦ deriv (fun s ↦ p 0 s * p 1 s) t / (p 0 t * p 1 t) +
          iteratedDeriv 2 f t / deriv f t) x =
        -deriv (fun t ↦ deriv (fun s ↦ q 0 s * q 1 s) t / (q 0 t * q 1 t) +
          iteratedDeriv 2 g t / deriv g t) x := by
      rw [hL_ev.deriv_eq, ← iteratedDeriv_one, iteratedDeriv_fun_neg, iteratedDeriv_one]
    have hw_eq := weightProd_div_sq_eq h1oc hx
    have hw_inv : weightSum p x ^ 2 / (p 0 x * p 1 x) =
        weightSum q x ^ 2 / (q 0 x * q 1 x) := by
      simpa only [one_div, inv_div] using congrArg Inv.inv hw_eq
    have hL_eq : deriv (fun t ↦ p 0 t * p 1 t) x / (p 0 x * p 1 x) +
        iteratedDeriv 2 f x / deriv f x =
        -(deriv (fun t ↦ q 0 t * q 1 t) x / (q 0 x * q 1 x) +
          iteratedDeriv 2 g x / deriv g x) :=
      eq_neg_of_add_eq_zero_left (h2oc x hx)
    have hs := hsum x hx
    rw [hf4 x hx, hg4 x hx, hw_d2, hw_d1, hw_inv, hA_d1, hL_d1, hL_eq] at hs
    have h4red : -(q 0 x * q 1 x / weightSum q x ^ 2) ^ 2 *
        (deriv (Dynamics.schwarzian f) x + deriv (Dynamics.schwarzian g) x +
          (6 - weightSum q x ^ 2 / (q 0 x * q 1 x)) *
            (deriv (fun t ↦ q 0 t * q 1 t) x / (q 0 x * q 1 x) +
              iteratedDeriv 2 g x / deriv g x) *
            (Dynamics.schwarzian f x - Dynamics.schwarzian g x)) = 0 := by
      rw [hw_eq] at hs
      linear_combination hs
    have hwq_sq : (q 0 x * q 1 x / weightSum q x ^ 2) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (div_ne_zero (mul_ne_zero (hq 0 x hx).ne' (hq 1 x hx).ne')
        (pow_ne_zero 2 (weightSum_ne_zero hq hx)))
    have hsum_mid : deriv (Dynamics.schwarzian f) x + deriv (Dynamics.schwarzian g) x +
        (6 - weightSum q x ^ 2 / (q 0 x * q 1 x)) *
          (deriv (fun t ↦ q 0 t * q 1 t) x / (q 0 x * q 1 x) +
            iteratedDeriv 2 g x / deriv g x) *
          (Dynamics.schwarzian f x - Dynamics.schwarzian g x) = 0 :=
      (mul_eq_zero.mp h4red).resolve_left (neg_ne_zero.mpr hwq_sq)
    have h3 := h3oc x hx
    have hA := weightSub_div_eq h1oc hx
    have h_quad : ((q 0 x - q 1 x) ^ 2 / (q 0 x * q 1 x)) *
        (Dynamics.schwarzian f x - Dynamics.schwarzian g x) = 0 := by
      have hwq : weightSum q x ≠ 0 := weightSum_ne_zero hq hx
      have hq00 : q 0 x ≠ 0 := (hq 0 x hx).ne'
      have hq10 : q 1 x ≠ 0 := (hq 1 x hx).ne'
      rw [show (p 0 x - p 1 x) / weightSum p x = -((q 0 x - q 1 x) / weightSum q x) from hA] at h3
      have hfac : ((q 0 x - q 1 x) / weightSum q x) *
          (Dynamics.schwarzian f x - Dynamics.schwarzian g x) = 0 := by
        linear_combination -h3
      calc
        ((q 0 x - q 1 x) ^ 2 / (q 0 x * q 1 x)) *
            (Dynamics.schwarzian f x - Dynamics.schwarzian g x) =
            (weightSum q x * (q 0 x - q 1 x) / (q 0 x * q 1 x)) *
              (((q 0 x - q 1 x) / weightSum q x) *
                (Dynamics.schwarzian f x - Dynamics.schwarzian g x)) := by
          field_simp
        _ = 0 := by rw [hfac, mul_zero]
    have hid : 6 - weightSum q x ^ 2 / (q 0 x * q 1 x) =
        2 - (q 0 x - q 1 x) ^ 2 / (q 0 x * q 1 x) := by
      have hq00 : q 0 x ≠ 0 := (hq 0 x hx).ne'
      have hq10 : q 1 x ≠ 0 := (hq 1 x hx).ne'
      rw [weightSum_apply]
      field_simp
      ring
    rw [hid] at hsum_mid
    rw [hL_eq]
    linear_combination hsum_mid +
      (deriv (fun t ↦ q 0 t * q 1 t) x / (q 0 x * q 1 x) +
        iteratedDeriv 2 g x / deriv g x) * h_quad
  refine ⟨h4oc, fun x hx ↦ ?_⟩
  have hwp : weightSum p x ≠ 0 := weightSum_ne_zero hp hx
  have h3 := h3oc x hx
  have hA := weightSub_div_eq h1oc hx
  have hpS : (p 0 x - p 1 x) * (Dynamics.schwarzian f x - Dynamics.schwarzian g x) = 0 := by
    have hp3 : ((p 0 x - p 1 x) / weightSum p x) *
        (Dynamics.schwarzian f x - Dynamics.schwarzian g x) = 0 := by
      linear_combination h3 - Dynamics.schwarzian g x * hA
    calc
      (p 0 x - p 1 x) * (Dynamics.schwarzian f x - Dynamics.schwarzian g x) =
          weightSum p x *
            (((p 0 x - p 1 x) / weightSum p x) *
              (Dynamics.schwarzian f x - Dynamics.schwarzian g x)) := by
        field_simp
      _ = 0 := by rw [hp3, mul_zero]
  have h4 := h4oc x hx
  have hL : deriv (fun t ↦ p 0 t * p 1 t) x / (p 0 x * p 1 x) +
      iteratedDeriv 2 f x / deriv f x =
      -(deriv (fun t ↦ q 0 t * q 1 t) x / (q 0 x * q 1 x) +
        iteratedDeriv 2 g x / deriv g x) :=
    eq_neg_of_add_eq_zero_left (h2oc x hx)
  rw [hL] at h4
  linear_combination (p 0 x - p 1 x) * h4 -
    2 * (deriv (fun t ↦ q 0 t * q 1 t) x / (q 0 x * q 1 x) +
      iteratedDeriv 2 g x / deriv g x) * hpS

end

end Papers.arxiv_2303_10997

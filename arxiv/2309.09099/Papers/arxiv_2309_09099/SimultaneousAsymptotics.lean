module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulrich Abel, "Simultaneous approximation by
   operators of exponential type", arXiv:2309.09099, https://arxiv.org/abs/2309.09099v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_09099.HolhosInduction

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Term-by-Term Differentiation of Asymptotic Expansions for Exponential-Type Operators

Formalization of the main theorems and corollaries of Ulrich Abel,
*"Simultaneous approximation by operators of exponential type"* (`arXiv:2309.09099v1`,
Sections 1–4):

1. **Auxiliary lemmas (`\ref{lemma-sikkema}`, `\ref{lemma-derivative-psi-f}`)**: Sikkema's
   asymptotic expansion theorem (repaired with `o(n^{-q/2})` and `O(n^{-(q/2 + 1)})` rates for
   even `q`) and the shifted-product derivative identity `(ψ_x^m f)^(s)(x) = C(s, m) m! f^(s-m)(x)`.
2. **Complete asymptotic expansion for operators of exponential type (Section 2)**:
   `(S_n f)(x) = ∑_{k=0}^q n^{-k} ∑_{s=k}^{2k} (f^(s)(x) / s!) g_{s, k}(x) + o(n^{-q})`.
3. **Main theorem (`\ref{th-asymptotic-simultan}`)**: term-by-term differentiation of asymptotic
   expansions for Holhoș-type and exponential-type operator sequences,
   `(S_n f)^(r)(x) = ∑_{s=0}^{2q} (μ_{n, s}(x) f^(s)(x) / s!)^(r) + o(n^{-q})`.
4. **Differentiated Voronovskaja corollaries (`\ref{cor-Holhos-Voro-differentiated}`,
   `\ref{cor-exp-type-Voro-differentiated}`) and Floater's formula (`\ref{Floater-Bernstein}`)**:
   repaired `q = 1` specializations for Holhoș operators, exponential-type operators, Bernstein
   polynomials, and Bernstein–Stancu operators.

## Main declarations

* `Papers.arxiv_2309_09099.iteratedDerivWithin_centerShift_pow_mul_paper`,
  `Papers.arxiv_2309_09099.iteratedDerivWithin_centerShift_mul_paper`: Lemma
  `\ref{lemma-derivative-psi-f}`.
* `Papers.arxiv_2309_09099.sikkema_asymptotic_paper`,
  `Papers.arxiv_2309_09099.sikkema_bigO_paper`: repaired Lemma `\ref{lemma-sikkema}`.
* `Papers.arxiv_2309_09099.expTypeSeq_complete_asymptotic_expansion`: Section 2 complete
  reciprocal-power expansion.
* `Papers.arxiv_2309_09099.holhos_simultaneous_asymptotic_within`,
  `Papers.arxiv_2309_09099.holhos_simultaneous_asymptotic`,
  `Papers.arxiv_2309_09099.expTypeSeq_simultaneous_asymptotic_within`,
  `Papers.arxiv_2309_09099.expTypeSeq_simultaneous_asymptotic`: Theorem
  `\ref{th-asymptotic-simultan}`.
* `Papers.arxiv_2309_09099.holhos_voronovskaja_differentiated`,
  `Papers.arxiv_2309_09099.expTypeSeq_voronovskaja_differentiated`: repaired Corollaries
  `\ref{cor-Holhos-Voro-differentiated}` and `\ref{cor-exp-type-Voro-differentiated}`.
* `Papers.arxiv_2309_09099.bernstein_voronovskaja`,
  `Papers.arxiv_2309_09099.bernstein_asymptotic_expansion`,
  `Papers.arxiv_2309_09099.bernstein_simultaneous_asymptotic`,
  `Papers.arxiv_2309_09099.bernstein_floater_voronovskaja_differentiated`,
  `Papers.arxiv_2309_09099.stancu_simultaneous_asymptotic`: classical Bernstein and
  Bernstein–Stancu applications (`\ref{voronovskaja}`, `\ref{Bernstein-asymptotic}`,
  `\ref{Floater-Bernstein}`).

## Source correspondence

* `main.tex` (`arXiv:2309.09099v1`):
  * Eq. (`\ref{voronovskaja}`): `bernstein_voronovskaja`.
  * Eq. (`\ref{Bernstein-asymptotic}`): `bernstein_asymptotic_expansion`.
  * Eq. (`\ref{Floater-Bernstein}`): `bernstein_floater_voronovskaja_differentiated`.
  * Section 2 (complete expansion): `expTypeSeq_complete_asymptotic_expansion`.
  * Theorem `\ref{th-asymptotic-simultan}`: `holhos_simultaneous_asymptotic_within`,
    `holhos_simultaneous_asymptotic`, `expTypeSeq_simultaneous_asymptotic_within`,
    `expTypeSeq_simultaneous_asymptotic`, `stancu_simultaneous_asymptotic`.
  * Corollary `\ref{cor-Holhos-Voro-differentiated}`: `holhos_voronovskaja_differentiated`.
  * Corollary `\ref{cor-exp-type-Voro-differentiated}`: `expTypeSeq_voronovskaja_differentiated`.
  * Lemma `\ref{lemma-sikkema}`: `sikkema_asymptotic_paper`, `sikkema_bigO_paper`.
  * Lemma `\ref{lemma-derivative-psi-f}`: `iteratedDerivWithin_centerShift_pow_mul_paper`,
    `iteratedDerivWithin_centerShift_mul_paper`.

## Formalization Notes

* Theorem `\ref{th-asymptotic-simultan}` includes the first-moment derivative decay hypothesis
  `μ_{n, 1}^{(k)}(x) = O(n⁻¹)` required in the paper's proof; see `README.md#formalization-notes`
  Item 1.
* Corollary `\ref{cor-Holhos-Voro-differentiated}` includes the factor `(2 : ℝ)⁻¹` on
  `μ_{n, 2}(x) f''(x)` and remainder `o(n⁻¹)`; see `README.md#formalization-notes` Item 2.
* Corollary `\ref{cor-exp-type-Voro-differentiated}` differentiates `φ(x) f''(x)` rather than
  `φ(x) f(x)`; see `README.md#formalization-notes` Item 3.
* Lemma `\ref{lemma-sikkema}` uses remainder orders `o(n^{-q/2})` and `O(n^{-(q/2 + 1)})`; see
  `README.md#formalization-notes` Item 4.
-/

@[expose] public section

namespace Papers.arxiv_2309_09099

open Filter Set Asymptotics ContinuousMap PositiveLinearMap
open scoped ContDiff Nat Topology Polynomial

/-! ### 1. Auxiliary Lemmas (`\ref{lemma-derivative-psi-f}` and `\ref{lemma-sikkema}`) -/

/-- Lemma `\ref{lemma-derivative-psi-f}` (general order `m`):
`(ψ_x^m f)^(s)(x) = C(s, m) * m! * f^(s - m)(x)` at `x ∈ I`. -/
theorem iteratedDerivWithin_centerShift_pow_mul_paper {s : ℕ} {f : ℝ → ℝ} {I : Set ℝ} {x : ℝ}
    (hu : UniqueDiffOn ℝ I) (hx : x ∈ I) (m : ℕ) (hf : HasIteratedDerivOrderWithinAt s f I x) :
    iteratedDerivWithin s (fun t ↦ Real.centerShift x t ^ m * f t) I x =
      (s.choose m : ℝ) * (m.factorial : ℝ) * iteratedDerivWithin (s - m) f I x :=
  iteratedDerivWithin_centerShift_pow_mul hu hx m hf

/-- Lemma `\ref{lemma-derivative-psi-f}` (`m = 1` specialization):
`(ψ_x f)^(s)(x) = s * f^(s - 1)(x)` at `x ∈ I`. -/
theorem iteratedDerivWithin_centerShift_mul_paper {s : ℕ} {f : ℝ → ℝ} {I : Set ℝ} {x : ℝ}
    (hu : UniqueDiffOn ℝ I) (hx : x ∈ I) (hf : HasIteratedDerivOrderWithinAt s f I x) :
    iteratedDerivWithin s (fun t ↦ Real.centerShift x t * f t) I x =
      (s : ℝ) * iteratedDerivWithin (s - 1) f I x :=
  iteratedDerivWithin_centerShift_mul hu hx hf

/-- Lemma `\ref{lemma-sikkema}` (repaired little-`o` part): for even `q : ℕ`, if
`(L_n ψ_x^s)(x) = O(n^{-⌊(s + 1) / 2⌋})` for `s ≤ q + 2`, then
`(L_n f)(x) = ∑_{s=0}^q (f^(s)(x) / s!) (L_n ψ_x^s)(x) + o(n^{-q/2})`. -/
theorem sikkema_asymptotic_paper {I : Set ℝ} (hconv : Convex ℝ I) {x : ℝ} (hx : x ∈ I)
    {L : ℕ → polyGrowthSubalgebra (closure I) →ₚ[ℝ] C(I, ℝ)}
    {q : ℕ} (hq : Even q)
    (hmom : ∀ s ≤ q + 2, (fun n : ℕ ↦ (L n).polyCentralMomentFun s x) =O[atTop]
      fun n : ℕ ↦ ((n : ℝ) ^ ((s + 1) / 2))⁻¹)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (closure I))
    (hf_growth : Real.IsPolyGrowthOn (closure I) q f)
    (hf_deriv : HasIteratedDerivOrderWithinAt q f (closure I) x) :
    (fun n : ℕ ↦
      (L n).evalOn (ofPolyGrowthOn hf_cont hf_growth) x -
        ∑ s ∈ Finset.range (q + 1),
          (iteratedDerivWithin s f (closure I) x / (s.factorial : ℝ)) *
            (L n).polyCentralMomentFun s x)
      =o[atTop] fun n : ℕ ↦ ((n : ℝ) ^ (q / 2))⁻¹ :=
  sikkema_asymptotic_even hconv hx hq hmom hf_cont hf_growth hf_deriv

/-- Lemma `\ref{lemma-sikkema}` (repaired big-`O` refinement): when `f^(q + 2)(x)` exists, the
remainder improves to `O(n^{-(q/2 + 1)})`. -/
theorem sikkema_bigO_paper {I : Set ℝ} (hconv : Convex ℝ I) {x : ℝ} (hx : x ∈ I)
    {L : ℕ → polyGrowthSubalgebra (closure I) →ₚ[ℝ] C(I, ℝ)}
    {q : ℕ} (hq : Even q)
    (hmom : ∀ s ≤ q + 2, (fun n : ℕ ↦ (L n).polyCentralMomentFun s x) =O[atTop]
      fun n : ℕ ↦ ((n : ℝ) ^ ((s + 1) / 2))⁻¹)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (closure I))
    (hf_growth : Real.IsPolyGrowthOn (closure I) q f)
    (hf_deriv : HasIteratedDerivOrderWithinAt (q + 2) f (closure I) x) :
    (fun n : ℕ ↦
      (L n).evalOn (ofPolyGrowthOn hf_cont hf_growth) x -
        ∑ s ∈ Finset.range (q + 1),
          (iteratedDerivWithin s f (closure I) x / (s.factorial : ℝ)) *
            (L n).polyCentralMomentFun s x)
      =O[atTop] fun n : ℕ ↦ ((n : ℝ) ^ (q / 2 + 1))⁻¹ :=
  sikkema_bigO_even hconv hx hq hmom hf_cont hf_growth hf_deriv

/-! ### 2. Complete Asymptotic Expansion for Operators of Exponential Type -/

/-- Section 2 complete reciprocal-power expansion for operators of exponential type:
`(S_n f)(x) = ∑_{k=0}^q n^{-k} ∑_{s=k}^{2k} (f^(s)(x) / s!) g_{s, k}(x) + o(n^{-q})`. -/
theorem expTypeSeq_complete_asymptotic_expansion {I : Set ℝ} (hconv : Convex ℝ I)
    (hu : UniqueDiffOn ℝ I) {x : ℝ} (hx : x ∈ I) {phi : ℝ → ℝ}
    {S : ℕ → polyGrowthSubalgebra (closure I) →ₚ[ℝ] C(I, ℝ)}
    (hS : IsExpTypeSeq I phi S) (q : ℕ) {m : ℕ} {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (closure I))
    (hf_growth : Real.IsPolyGrowthOn (closure I) m f)
    (hf_deriv : HasIteratedDerivOrderWithinAt (2 * q) f (closure I) x) :
    (fun n : ℕ ↦
      (S n).evalOn (ofPolyGrowthOn hf_cont hf_growth) x -
        ∑ k ∈ Finset.range (q + 1), ((n : ℝ) ^ k)⁻¹ *
          ∑ s ∈ Finset.Icc k (2 * k),
            (iteratedDerivWithin s f (closure I) x / (s.factorial : ℝ)) *
              expTypeMomentCoeff I phi s k x)
      =o[atTop] fun n : ℕ ↦ ((n : ℝ) ^ q)⁻¹ := by
  have hsikk := sikkema_asymptotic_of_isPolyGrowthOn hconv hx
    (fun s ↦ hS.polyCentralMomentFun_isBigO hu hx s) q hf_cont hf_growth hf_deriv
  have hev : ∀ᶠ n : ℕ in atTop,
      ∑ s ∈ Finset.range (2 * q + 1),
        (iteratedDerivWithin s f (closure I) x / (s.factorial : ℝ)) *
          (S n).polyCentralMomentFun s x =
      (∑ k ∈ Finset.range (q + 1), ((n : ℝ) ^ k)⁻¹ *
        ∑ s ∈ Finset.Icc k (2 * k),
          (iteratedDerivWithin s f (closure I) x / (s.factorial : ℝ)) *
            expTypeMomentCoeff I phi s k x) +
      (∑ k ∈ Finset.Ico (q + 1) (2 * q + 1),
        ∑ s ∈ Finset.range (2 * q + 1), ((n : ℝ) ^ k)⁻¹ *
          ((iteratedDerivWithin s f (closure I) x / (s.factorial : ℝ)) *
            expTypeMomentCoeff I phi s k x)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hcoeff : ∀ s ∈ Finset.range (2 * q + 1),
        (iteratedDerivWithin s f (closure I) x / (s.factorial : ℝ)) *
          (S n).polyCentralMomentFun s x =
        ∑ k ∈ Finset.range (2 * q + 1),
          ((n : ℝ) ^ k)⁻¹ *
            ((iteratedDerivWithin s f (closure I) x / (s.factorial : ℝ)) *
              expTypeMomentCoeff I phi s k x) := by
      intro s hs
      have hs_le : s ≤ 2 * q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      rw [hS.polyCentralMomentFun_eq_sum_coeff hu hn s hx, Finset.mul_sum]
      have hcomm :
          (∑ i ∈ Finset.Icc ((s + 1) / 2) s,
            (iteratedDerivWithin s f (closure I) x / (s.factorial : ℝ)) *
              (expTypeMomentCoeff I phi s i x * ((n : ℝ) ^ i)⁻¹)) =
          ∑ i ∈ Finset.Icc ((s + 1) / 2) s,
            ((n : ℝ) ^ i)⁻¹ *
              ((iteratedDerivWithin s f (closure I) x / (s.factorial : ℝ)) *
                expTypeMomentCoeff I phi s i x) :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hcomm]
      refine Finset.sum_subset (s₁ := Finset.Icc ((s + 1) / 2) s) (s₂ := Finset.range (2 * q + 1))
        (f := fun k ↦ ((n : ℝ) ^ k)⁻¹ *
          ((iteratedDerivWithin s f (closure I) x / (s.factorial : ℝ)) *
            expTypeMomentCoeff I phi s k x))
        (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
        fun k _ hnot ↦ ?_
      have hzero : expTypeMomentCoeff I phi s k x = 0 := by
        by_cases hlt : k < (s + 1) / 2
        · exact expTypeMomentCoeff_eq_zero_of_lt I phi hlt x
        · have hgt : s < k := by
            by_contra hle; exact hnot (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          exact expTypeMomentCoeff_eq_zero_of_gt I phi hgt x
      rw [hzero, mul_zero, mul_zero]
    rw [Finset.sum_congr rfl hcoeff, Finset.sum_comm,
      ← Finset.sum_range_add_sum_Ico _ (by omega : q + 1 ≤ 2 * q + 1)]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Finset.mul_sum]
    symm
    refine Finset.sum_subset (s₁ := Finset.Icc k (2 * k)) (s₂ := Finset.range (2 * q + 1))
      (f := fun s ↦ ((n : ℝ) ^ k)⁻¹ *
        ((iteratedDerivWithin s f (closure I) x / (s.factorial : ℝ)) *
          expTypeMomentCoeff I phi s k x))
      (fun s hs ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hs; omega))
      fun s _ hnot ↦ ?_
    have hzero : expTypeMomentCoeff I phi s k x = 0 := by
      by_cases hlt : k < (s + 1) / 2
      · exact expTypeMomentCoeff_eq_zero_of_lt I phi hlt x
      · have hgt : s < k := by
          by_contra hle; exact hnot (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        exact expTypeMomentCoeff_eq_zero_of_gt I phi hgt x
    rw [hzero, mul_zero, mul_zero]
  have htail :
      (fun n : ℕ ↦
        ∑ k ∈ Finset.Ico (q + 1) (2 * q + 1),
          ∑ s ∈ Finset.range (2 * q + 1), ((n : ℝ) ^ k)⁻¹ *
            ((iteratedDerivWithin s f (closure I) x / (s.factorial : ℝ)) *
              expTypeMomentCoeff I phi s k x))
        =o[atTop] fun n : ℕ ↦ ((n : ℝ) ^ q)⁻¹ := by
    have hsum_fn :
        (fun n : ℕ ↦
          ∑ k ∈ Finset.Ico (q + 1) (2 * q + 1),
            ∑ s ∈ Finset.range (2 * q + 1), ((n : ℝ) ^ k)⁻¹ *
              ((iteratedDerivWithin s f (closure I) x / (s.factorial : ℝ)) *
                expTypeMomentCoeff I phi s k x)) =
        ∑ k ∈ Finset.Ico (q + 1) (2 * q + 1), fun n : ℕ ↦
          ∑ s ∈ Finset.range (2 * q + 1), ((n : ℝ) ^ k)⁻¹ *
            ((iteratedDerivWithin s f (closure I) x / (s.factorial : ℝ)) *
              expTypeMomentCoeff I phi s k x) := by
      ext n; simp
    rw [hsum_fn]
    refine Asymptotics.IsLittleO.sum fun k hk ↦ ?_
    have hk_gt : q < k := (Finset.mem_Ico.mp hk).1
    have hconst :
        (fun _ : ℕ ↦
          ∑ s ∈ Finset.range (2 * q + 1),
            (iteratedDerivWithin s f (closure I) x / (s.factorial : ℝ)) *
              expTypeMomentCoeff I phi s k x)
          =O[atTop] fun _ : ℕ ↦ (1 : ℝ) :=
      Asymptotics.isBigO_const_const _ one_ne_zero _
    have hpow :
        (fun n : ℕ ↦ ((n : ℝ) ^ k)⁻¹) =o[atTop] fun n : ℕ ↦ ((n : ℝ) ^ q)⁻¹ := by
      rw [Asymptotics.isLittleO_iff_tendsto' (by
        filter_upwards [eventually_ge_atTop 1] with n hn h0
        exfalso
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        exact inv_ne_zero (pow_ne_zero q hn0) h0)]
      have ht : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ (k - q))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          (tendsto_pow_atTop (by omega : k - q ≠ 0) |>.comp tendsto_natCast_atTop_atTop)
      refine ht.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hsplit_pow : (n : ℝ) ^ k = (n : ℝ) ^ q * (n : ℝ) ^ (k - q) := by
        rw [← pow_add, Nat.add_sub_of_le (by omega)]
      rw [hsplit_pow, mul_inv, mul_comm (((n : ℝ) ^ q)⁻¹), mul_div_cancel_right₀ _
        (inv_ne_zero (pow_ne_zero q hn0))]
    have hterm :
        (fun n : ℕ ↦
          ∑ s ∈ Finset.range (2 * q + 1), ((n : ℝ) ^ k)⁻¹ *
            ((iteratedDerivWithin s f (closure I) x / (s.factorial : ℝ)) *
              expTypeMomentCoeff I phi s k x)) =
        fun n : ℕ ↦ ((n : ℝ) ^ k)⁻¹ *
          ∑ s ∈ Finset.range (2 * q + 1),
            (iteratedDerivWithin s f (closure I) x / (s.factorial : ℝ)) *
              expTypeMomentCoeff I phi s k x := by
      ext n; rw [← Finset.mul_sum]
    rw [hterm]
    simpa only [mul_one] using hpow.mul_isBigO hconst
  have hmain := hsikk.congr' (by
    filter_upwards [hev] with n hn
    rw [hn]) (Eventually.of_forall fun _ ↦ rfl)
  simpa only [sub_add_eq_sub_sub, sub_add_cancel] using hmain.add htail

/-! ### 3. Main Theorem (`\ref{th-asymptotic-simultan}`): Term-by-Term Differentiation -/

private theorem iteratedDeriv_congr_eventuallyEq {f g : ℝ → ℝ} {x : ℝ}
    (h : f =ᶠ[𝓝 x] g) (r : ℕ) : iteratedDeriv r f x = iteratedDeriv r g x := by
  rw [← iteratedDerivWithin_univ, ← iteratedDerivWithin_univ]
  have h' : f =ᶠ[𝓝[Set.univ] x] g := by rwa [nhdsWithin_univ]
  exact iteratedDerivWithin_congr_eventuallyEq h' (h'.self_of_nhdsWithin (mem_univ x))

/-- **Main Theorem (`\ref{th-asymptotic-simultan}`, general convex interval with within-`I`
derivatives)**: if `(S_n)` satisfies Holhoș's differential equation on `I` with
`α * n ≤ λ_n ≤ β * n` (`0 < α`) eventually and `μ_{n, 1}^{(k)}(x) = O(n⁻¹)` for all
`k : ℕ`, then for every `f ∈ C_{2(q + r), x}(I)` the asymptotic expansion of order `2q` can be
differentiated term-by-term `r` times at `x ∈ I`. -/
theorem holhos_simultaneous_asymptotic_within
    {I : Set ℝ} (hconv : Convex ℝ I) (hu : UniqueDiffOn ℝ I) {x : ℝ} (hx : x ∈ I)
    {phi : ℝ → ℝ} {lam : ℕ → ℝ}
    {S : ℕ → polyGrowthSubalgebra (closure I) →ₚ[ℝ] C(I, ℝ)}
    (hS : IsHolhosExpTypeSeq I phi lam S)
    {α β : ℝ} (hα : 0 < α) (hlam_lo : ∀ᶠ n : ℕ in atTop, α * (n : ℝ) ≤ lam n)
    (hlam_hi : ∀ᶠ n : ℕ in atTop, lam n ≤ β * (n : ℝ))
    (r q : ℕ)
    (hmu1 : ∀ k : ℕ,
      (fun n : ℕ ↦ iteratedDerivWithin k ((S n).polyCentralMomentFun 1) I x)
        =O[atTop] fun n : ℕ ↦ ((n : ℝ) ^ 1)⁻¹)
    {m : ℕ} {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (closure I))
    (hf_growth : Real.IsPolyGrowthOn (closure I) m f)
    (hf_deriv : HasIteratedDerivOrderWithinAt (2 * (q + r)) f (closure I) x) :
    (fun n : ℕ ↦
      iteratedDerivWithin r ((S n).evalOn (ofPolyGrowthOn hf_cont hf_growth)) I x -
        ∑ s ∈ Finset.range (2 * q + 1),
          iteratedDerivWithin r
            (fun y ↦ (S n).polyCentralMomentFun s y *
              (iteratedDerivWithin s f I y / (s.factorial : ℝ))) I x)
      =o[atTop] fun n : ℕ ↦ ((n : ℝ) ^ q)⁻¹ := by
  have h := holhos_simultaneous_induction hconv hu hx hS hα hlam_lo hlam_hi
    (N := q + r) (r := r) (by omega) hmu1 r le_rfl m f hf_cont hf_growth hf_deriv
  simpa only [Nat.add_sub_cancel] using h

/-- **Main Theorem (`\ref{th-asymptotic-simultan}`, open-interval specialization in terms of
whole-line `iteratedDeriv`)**: when `I` is an open convex set and `x ∈ I`, all within-`I`
derivatives coincide with whole-line `iteratedDeriv`. -/
theorem holhos_simultaneous_asymptotic
    {I : Set ℝ} (hconv : Convex ℝ I) (hopen : IsOpen I) {x : ℝ} (hx : x ∈ I)
    {phi : ℝ → ℝ} {lam : ℕ → ℝ}
    {S : ℕ → polyGrowthSubalgebra (closure I) →ₚ[ℝ] C(I, ℝ)}
    (hS : IsHolhosExpTypeSeq I phi lam S)
    {α β : ℝ} (hα : 0 < α) (hlam_lo : ∀ᶠ n : ℕ in atTop, α * (n : ℝ) ≤ lam n)
    (hlam_hi : ∀ᶠ n : ℕ in atTop, lam n ≤ β * (n : ℝ))
    (r q : ℕ)
    (hmu1 : ∀ k : ℕ,
      (fun n : ℕ ↦ iteratedDeriv k ((S n).polyCentralMomentFun 1) x)
        =O[atTop] fun n : ℕ ↦ ((n : ℝ) ^ 1)⁻¹)
    {m : ℕ} {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (closure I))
    (hf_growth : Real.IsPolyGrowthOn (closure I) m f)
    (hf_deriv : HasIteratedDerivOrderAt (2 * (q + r)) f x) :
    (fun n : ℕ ↦
      iteratedDeriv r ((S n).evalOn (ofPolyGrowthOn hf_cont hf_growth)) x -
        ∑ s ∈ Finset.range (2 * q + 1),
          iteratedDeriv r
            (fun y ↦ (S n).polyCentralMomentFun s y *
              (iteratedDeriv s f y / (s.factorial : ℝ))) x)
      =o[atTop] fun n : ℕ ↦ ((n : ℝ) ^ q)⁻¹ := by
  have hwithin := holhos_simultaneous_asymptotic_within hconv hopen.uniqueDiffOn hx hS
    hα hlam_lo hlam_hi r q
    (fun k ↦ by simpa only [iteratedDerivWithin_of_isOpen hopen hx] using hmu1 k)
    hf_cont hf_growth ((hasIteratedDerivOrderWithinAt_closure_iff hopen hx).mpr hf_deriv)
  refine hwithin.congr' (Eventually.of_forall fun n ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  dsimp only
  rw [iteratedDerivWithin_of_isOpen hopen hx]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have heq :
      (fun y ↦ (S n).polyCentralMomentFun s y * (iteratedDerivWithin s f I y / (s.factorial : ℝ)))
      =ᶠ[𝓝[I] x]
      (fun y ↦ (S n).polyCentralMomentFun s y * (iteratedDeriv s f y / (s.factorial : ℝ))) := by
    filter_upwards [eventually_mem_nhdsWithin] with y hy
    rw [iteratedDerivWithin_of_isOpen hopen hy]
  rw [iteratedDerivWithin_congr_eventuallyEq heq (heq.self_of_nhdsWithin hx),
    iteratedDerivWithin_of_isOpen hopen hx]

/-- Specialization of Theorem `\ref{th-asymptotic-simultan}` to operators of exponential type
(`λ_n = n`, `μ_{n, 1} = 0` on `I`) on general convex `I` with `UniqueDiffOn ℝ I`. -/
theorem expTypeSeq_simultaneous_asymptotic_within
    {I : Set ℝ} (hconv : Convex ℝ I) (hu : UniqueDiffOn ℝ I) {x : ℝ} (hx : x ∈ I)
    {phi : ℝ → ℝ} {S : ℕ → polyGrowthSubalgebra (closure I) →ₚ[ℝ] C(I, ℝ)}
    (hS : IsExpTypeSeq I phi S) (r q : ℕ) {m : ℕ} {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (closure I))
    (hf_growth : Real.IsPolyGrowthOn (closure I) m f)
    (hf_deriv : HasIteratedDerivOrderWithinAt (2 * (q + r)) f (closure I) x) :
    (fun n : ℕ ↦
      iteratedDerivWithin r ((S n).evalOn (ofPolyGrowthOn hf_cont hf_growth)) I x -
        ∑ s ∈ Finset.range (2 * q + 1),
          iteratedDerivWithin r
            (fun y ↦ (S n).polyCentralMomentFun s y *
              (iteratedDerivWithin s f I y / (s.factorial : ℝ))) I x)
      =o[atTop] fun n : ℕ ↦ ((n : ℝ) ^ q)⁻¹ := by
  refine holhos_simultaneous_asymptotic_within hconv hu hx
    (IsHolhosExpTypeSeq.of_isExpTypeSeq hS hu)
    (α := 1 / 2) (β := 2) (by norm_num)
    (Eventually.of_forall fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n])
    (Eventually.of_forall fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n])
    r q (fun k ↦ ?_) hf_cont hf_growth hf_deriv
  refine (Asymptotics.isBigO_zero _ _).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have heq : (S n).polyCentralMomentFun 1 =ᶠ[𝓝[I] x] fun _ ↦ (0 : ℝ) := by
    filter_upwards [eventually_mem_nhdsWithin] with y hy
    exact hS.polyCentralMomentFun_one hu hn hy
  rw [heq.iteratedDerivWithin_eq (heq.self_of_nhdsWithin hx)]
  have hzero : ∀ (k : ℕ) (y : ℝ), iteratedDerivWithin k (fun _ : ℝ ↦ (0 : ℝ)) I y = 0 := by
    intro k
    induction k with
    | zero => intro y; simp
    | succ k ihk =>
      intro y
      rw [iteratedDerivWithin_succ]
      have heq0 :
          iteratedDerivWithin k (fun _ : ℝ ↦ (0 : ℝ)) I =ᶠ[𝓝[I] y] fun _ ↦ (0 : ℝ) :=
        Eventually.of_forall ihk
      rw [heq0.derivWithin_eq (ihk y)]
      exact congr_fun (derivWithin_const I (0 : ℝ)) y
  exact (hzero k x).symm

/-- Open-interval specialization of `expTypeSeq_simultaneous_asymptotic_within` in terms of
whole-line `iteratedDeriv`. -/
theorem expTypeSeq_simultaneous_asymptotic
    {I : Set ℝ} (hconv : Convex ℝ I) (hopen : IsOpen I) {x : ℝ} (hx : x ∈ I)
    {phi : ℝ → ℝ} {S : ℕ → polyGrowthSubalgebra (closure I) →ₚ[ℝ] C(I, ℝ)}
    (hS : IsExpTypeSeq I phi S) (r q : ℕ) {m : ℕ} {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (closure I))
    (hf_growth : Real.IsPolyGrowthOn (closure I) m f)
    (hf_deriv : HasIteratedDerivOrderAt (2 * (q + r)) f x) :
    (fun n : ℕ ↦
      iteratedDeriv r ((S n).evalOn (ofPolyGrowthOn hf_cont hf_growth)) x -
        ∑ s ∈ Finset.range (2 * q + 1),
          iteratedDeriv r
            (fun y ↦ (S n).polyCentralMomentFun s y *
              (iteratedDeriv s f y / (s.factorial : ℝ))) x)
      =o[atTop] fun n : ℕ ↦ ((n : ℝ) ^ q)⁻¹ := by
  have hwithin := expTypeSeq_simultaneous_asymptotic_within hconv hopen.uniqueDiffOn hx hS
    r q hf_cont hf_growth ((hasIteratedDerivOrderWithinAt_closure_iff hopen hx).mpr hf_deriv)
  refine hwithin.congr' (Eventually.of_forall fun n ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  dsimp only
  rw [iteratedDerivWithin_of_isOpen hopen hx]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have heq :
      (fun y ↦ (S n).polyCentralMomentFun s y * (iteratedDerivWithin s f I y / (s.factorial : ℝ)))
      =ᶠ[𝓝[I] x]
      (fun y ↦ (S n).polyCentralMomentFun s y * (iteratedDeriv s f y / (s.factorial : ℝ))) := by
    filter_upwards [eventually_mem_nhdsWithin] with y hy
    rw [iteratedDerivWithin_of_isOpen hopen hy]
  rw [iteratedDerivWithin_congr_eventuallyEq heq (heq.self_of_nhdsWithin hx),
    iteratedDerivWithin_of_isOpen hopen hx]

/-! ### 4. Differentiated Voronovskaja Corollaries and Bernstein / Stancu Applications -/

/-- Repaired Corollary `\ref{cor-Holhos-Voro-differentiated}` (`q = 1` case of Theorem
`\ref{th-asymptotic-simultan}`):
`(S_n f)^(r)(x) = (f(x) + μ_{n,1}(x) f'(x) + (1/2) μ_{n,2}(x) f''(x))^(r) + o(n⁻¹)`. -/
theorem holhos_voronovskaja_differentiated
    {I : Set ℝ} (hconv : Convex ℝ I) (hopen : IsOpen I) {x : ℝ} (hx : x ∈ I)
    {phi : ℝ → ℝ} {lam : ℕ → ℝ}
    {S : ℕ → polyGrowthSubalgebra (closure I) →ₚ[ℝ] C(I, ℝ)}
    (hS : IsHolhosExpTypeSeq I phi lam S)
    {α β : ℝ} (hα : 0 < α) (hlam_lo : ∀ᶠ n : ℕ in atTop, α * (n : ℝ) ≤ lam n)
    (hlam_hi : ∀ᶠ n : ℕ in atTop, lam n ≤ β * (n : ℝ))
    (r : ℕ)
    (hmu1 : ∀ k : ℕ,
      (fun n : ℕ ↦ iteratedDeriv k ((S n).polyCentralMomentFun 1) x)
        =O[atTop] fun n : ℕ ↦ ((n : ℝ) ^ 1)⁻¹)
    {m : ℕ} {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (closure I))
    (hf_growth : Real.IsPolyGrowthOn (closure I) m f)
    (hf_deriv : HasIteratedDerivOrderAt (2 * r + 2) f x) :
    (fun n : ℕ ↦
      iteratedDeriv r ((S n).evalOn (ofPolyGrowthOn hf_cont hf_growth)) x -
        iteratedDeriv r
          (fun y ↦ f y + (S n).polyCentralMomentFun 1 y * deriv f y +
            (2 : ℝ)⁻¹ * (S n).polyCentralMomentFun 2 y * iteratedDeriv 2 f y) x)
      =o[atTop] fun n : ℕ ↦ ((n : ℝ) ^ 1)⁻¹ := by
  have hmain := holhos_simultaneous_asymptotic hconv hopen hx hS hα hlam_lo hlam_hi r 1
    hmu1 hf_cont hf_growth (by simpa only [Nat.mul_add, Nat.add_comm 2 (2 * r)] using hf_deriv)
  refine hmain.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hsum3 :
      (∑ s ∈ Finset.range 3,
        iteratedDeriv r
          (fun y ↦ (S n).polyCentralMomentFun s y * (iteratedDeriv s f y / (s.factorial : ℝ))) x) =
      iteratedDeriv r
        (fun y ↦ f y + (S n).polyCentralMomentFun 1 y * deriv f y +
          (2 : ℝ)⁻¹ * (S n).polyCentralMomentFun 2 y * iteratedDeriv 2 f y) x := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have h0 :
        (fun y ↦ (S n).polyCentralMomentFun 0 y *
          (iteratedDeriv 0 f y / ((0 : ℕ).factorial : ℝ)))
        =ᶠ[𝓝 x] f := by
      filter_upwards [hopen.mem_nhds hx] with y hy
      simp [polyCentralMomentFun_zero _ hy (hS.map_one hn)]
    have h1 :
        (fun y ↦ (S n).polyCentralMomentFun 1 y *
          (iteratedDeriv 1 f y / ((1 : ℕ).factorial : ℝ))) =
        fun y ↦ (S n).polyCentralMomentFun 1 y * deriv f y := by
      ext y; simp [iteratedDeriv_one]
    have h2 :
        (fun y ↦ (S n).polyCentralMomentFun 2 y *
          (iteratedDeriv 2 f y / ((2 : ℕ).factorial : ℝ))) =
        fun y ↦ (2 : ℝ)⁻¹ * (S n).polyCentralMomentFun 2 y * iteratedDeriv 2 f y := by
      ext y; norm_num [Nat.factorial]; ring
    rw [iteratedDeriv_congr_eventuallyEq h0 r, h1, h2]
    have hderiv_at : HasIteratedDerivOrderAt (2 * r + 2) f x := hf_deriv
    have hf0 : HasIteratedDerivOrderAt r f x := hderiv_at.mono_order (by omega)
    have hf1 : HasIteratedDerivOrderAt r (deriv f) x := by
      have hsplit : HasIteratedDerivOrderAt (r + 1) f x := hderiv_at.mono_order (by omega)
      have h1' : HasIteratedDerivOrderWithinAt r (iteratedDerivWithin 1 f Set.univ) Set.univ x :=
        hsplit.iteratedDerivWithin
      rw [iteratedDerivWithin_univ, iteratedDeriv_one] at h1'
      exact h1'
    have hf2 : HasIteratedDerivOrderAt r (iteratedDeriv 2 f) x := by
      have hsplit : HasIteratedDerivOrderAt (r + 2) f x := hderiv_at.mono_order (by omega)
      have h2' : HasIteratedDerivOrderWithinAt r (iteratedDerivWithin 2 f Set.univ) Set.univ x :=
        hsplit.iteratedDerivWithin
      rw [iteratedDerivWithin_univ] at h2'
      exact h2'
    have hmu1_pt := HasIteratedDerivOrderAt.of_contDiffAt
      (((hS.contDiffOn_polyCentralMomentFun hopen.uniqueDiffOn hn 1 x hx).contDiffAt
        (hopen.mem_nhds hx)).of_le (by simp : ((r : ℕ∞) : WithTop ℕ∞) ≤ ∞))
    have hmu2_pt := HasIteratedDerivOrderAt.of_contDiffAt
      (((hS.contDiffOn_polyCentralMomentFun hopen.uniqueDiffOn hn 2 x hx).contDiffAt
        (hopen.mem_nhds hx)).of_le (by simp : ((r : ℕ∞) : WithTop ℕ∞) ≤ ∞))
    have ht1 := hmu1_pt.mul uniqueDiffOn_univ (mem_univ x) hf1
    have ht2 := (hmu2_pt.const_mul (2 : ℝ)⁻¹).mul uniqueDiffOn_univ (mem_univ x) hf2
    have ht2' : HasIteratedDerivOrderAt r
        (fun y ↦ (2 : ℝ)⁻¹ * (S n).polyCentralMomentFun 2 y * iteratedDeriv 2 f y) x :=
      (HasIteratedDerivOrderWithinAt.congr_of_eqOn (fun y _ ↦ by ring) (mem_univ x)).mp ht2
    have hsum12 := iteratedDerivWithin_add_of_hasIteratedDerivOrderWithinAt
      uniqueDiffOn_univ (mem_univ x) hf0 ht1
    have hsum123 := iteratedDerivWithin_add_of_hasIteratedDerivOrderWithinAt
      uniqueDiffOn_univ (mem_univ x) (hf0.add uniqueDiffOn_univ (mem_univ x) ht1) ht2'
    simpa only [iteratedDerivWithin_univ] using (congr_arg (· + _) hsum12.symm).trans hsum123.symm
  rw [hsum3]

/-- Repaired Corollary `\ref{cor-exp-type-Voro-differentiated}`: for operators of exponential type
on an open convex interval `I` and `f ∈ C_{2r+2, x}(I)`,
`lim_{n → ∞} n ((S_n f)^(r)(x) - f^(r)(x)) = (1/2) (φ(x) f''(x))^(r)`. -/
theorem expTypeSeq_voronovskaja_differentiated
    {I : Set ℝ} (hconv : Convex ℝ I) (hopen : IsOpen I) {x : ℝ} (hx : x ∈ I)
    {phi : ℝ → ℝ} {S : ℕ → polyGrowthSubalgebra (closure I) →ₚ[ℝ] C(I, ℝ)}
    (hS : IsExpTypeSeq I phi S) (r : ℕ) {m : ℕ} {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (closure I))
    (hf_growth : Real.IsPolyGrowthOn (closure I) m f)
    (hf_deriv : HasIteratedDerivOrderAt (2 * r + 2) f x) :
    Tendsto
      (fun n : ℕ ↦
        (n : ℝ) * (iteratedDeriv r ((S n).evalOn (ofPolyGrowthOn hf_cont hf_growth)) x -
          iteratedDeriv r f x))
      atTop
      (𝓝 ((2 : ℝ)⁻¹ * iteratedDeriv r (fun y ↦ phi y * iteratedDeriv 2 f y) x)) := by
  have hmain := expTypeSeq_simultaneous_asymptotic hconv hopen hx hS r 1
    hf_cont hf_growth (by simpa only [Nat.mul_add, Nat.add_comm 2 (2 * r)] using hf_deriv)
  have hlim0 : Tendsto
      (fun n : ℕ ↦
        (n : ℝ) * (iteratedDeriv r ((S n).evalOn (ofPolyGrowthOn hf_cont hf_growth)) x -
          (iteratedDeriv r f x +
            ((n : ℝ))⁻¹ * ((2 : ℝ)⁻¹ * iteratedDeriv r (fun y ↦ phi y * iteratedDeriv 2 f y) x))))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hmul := (Asymptotics.isBigO_refl (fun n : ℕ ↦ (n : ℝ)) atTop).mul_isLittleO hmain
    have hprod_o :
        (fun n : ℕ ↦
          (n : ℝ) * (iteratedDeriv r ((S n).evalOn (ofPolyGrowthOn hf_cont hf_growth)) x -
            ∑ s ∈ Finset.range 3,
              iteratedDeriv r
                (fun y ↦ (S n).polyCentralMomentFun s y *
                  (iteratedDeriv s f y / (s.factorial : ℝ))) x))
          =o[atTop] fun _ : ℕ ↦ (1 : ℝ) := by
      refine hmul.congr' (Eventually.of_forall fun _ ↦ rfl) ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [pow_one, mul_inv_cancel₀ hn0]
    have hev : ∀ᶠ n : ℕ in atTop,
        ∑ s ∈ Finset.range 3,
          iteratedDeriv r
            (fun y ↦ (S n).polyCentralMomentFun s y * (iteratedDeriv s f y / (s.factorial : ℝ))) x =
        iteratedDeriv r f x +
          ((n : ℝ))⁻¹ * ((2 : ℝ)⁻¹ * iteratedDeriv r (fun y ↦ phi y * iteratedDeriv 2 f y) x) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      have h0 :
          (fun y ↦ (S n).polyCentralMomentFun 0 y *
            (iteratedDeriv 0 f y / ((0 : ℕ).factorial : ℝ)))
          =ᶠ[𝓝 x] f := by
        filter_upwards [hopen.mem_nhds hx] with y hy
        simp [polyCentralMomentFun_zero _ hy (hS.map_one hn)]
      have h1 :
          (fun y ↦ (S n).polyCentralMomentFun 1 y *
            (iteratedDeriv 1 f y / ((1 : ℕ).factorial : ℝ)))
          =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hopen.mem_nhds hx] with y hy
        simp [hS.polyCentralMomentFun_one hopen.uniqueDiffOn hn hy]
      have h2 :
          (fun y ↦ (S n).polyCentralMomentFun 2 y *
            (iteratedDeriv 2 f y / ((2 : ℕ).factorial : ℝ)))
          =ᶠ[𝓝 x] fun y ↦ (((n : ℝ))⁻¹ * (2 : ℝ)⁻¹) * (phi y * iteratedDeriv 2 f y) := by
        filter_upwards [hopen.mem_nhds hx] with y hy
        rw [hS.polyCentralMomentFun_two hopen.uniqueDiffOn hn hy]
        norm_num [Nat.factorial]; ring
      rw [iteratedDeriv_congr_eventuallyEq h0 r, iteratedDeriv_congr_eventuallyEq h1 r,
        iteratedDeriv_const_of_ne_or_zero, iteratedDeriv_congr_eventuallyEq h2 r,
        iteratedDeriv_const_mul_field]
      ring
    have hprod_o' :
        (fun n : ℕ ↦
          (n : ℝ) * (iteratedDeriv r ((S n).evalOn (ofPolyGrowthOn hf_cont hf_growth)) x -
            (iteratedDeriv r f x +
              ((n : ℝ))⁻¹ *
                ((2 : ℝ)⁻¹ * iteratedDeriv r (fun y ↦ phi y * iteratedDeriv 2 f y) x))))
          =o[atTop] fun _ : ℕ ↦ (1 : ℝ) := by
      refine hprod_o.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
      filter_upwards [hev] with n hn
      rw [hn]
    simpa only [norm_zero] using ((Asymptotics.isLittleO_one_iff ℝ).mp hprod_o').norm
  have hlim_c : Tendsto
      (fun n : ℕ ↦
        (n : ℝ) * (((n : ℝ))⁻¹ *
          ((2 : ℝ)⁻¹ * iteratedDeriv r (fun y ↦ phi y * iteratedDeriv 2 f y) x)))
      atTop (𝓝 ((2 : ℝ)⁻¹ * iteratedDeriv r (fun y ↦ phi y * iteratedDeriv 2 f y) x)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [← mul_assoc, mul_inv_cancel₀ hn0, one_mul]
  simpa only [zero_add] using (hlim0.add hlim_c).congr' (by
    filter_upwards [eventually_ge_atTop 1] with n _
    ring)
where
  iteratedDeriv_const_of_ne_or_zero (r : ℕ) (x : ℝ) :
      iteratedDeriv r (fun _ : ℝ ↦ (0 : ℝ)) x = 0 := by
    induction r with
    | zero => simp
    | succ r ihr =>
      rw [iteratedDeriv_succ']
      have heq : deriv (fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 := funext fun _ ↦ deriv_const _ _
      rw [heq, ihr]

/-- Classical Voronovskaja formula (`\ref{voronovskaja}`) for Bernstein polynomials on `(0, 1)`. -/
theorem bernstein_voronovskaja {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (closure (Set.Ioo (0 : ℝ) 1)))
    (hf_bdd : Bornology.IsBounded (f '' closure (Set.Ioo (0 : ℝ) 1)))
    (hf_deriv : HasIteratedDerivOrderAt 2 f x) :
    Tendsto
      (fun n : ℕ ↦
        (n : ℝ) *
          ((bernsteinExpTypeOp n).evalOn
              (ofPolyGrowthOn hf_cont
                ((Real.isPolyGrowthOn_of_isBounded (s := 0)
                  (by rw [closure_Ioo_zero_one]; exact isCompact_Icc.isBounded)).mpr hf_bdd)) x -
            f x))
      atTop
      (𝓝 ((2 : ℝ)⁻¹ * (x * (1 - x) * iteratedDeriv 2 f x))) := by
  have h := expTypeSeq_voronovskaja_differentiated (convex_Ioo 0 1) isOpen_Ioo hx
    isExpTypeSeq_bernsteinExpTypeOp 0 hf_cont
    ((Real.isPolyGrowthOn_of_isBounded (s := 0)
      (by rw [closure_Ioo_zero_one]; exact isCompact_Icc.isBounded)).mpr hf_bdd)
    (by simpa using hf_deriv)
  simpa only [iteratedDeriv_zero] using h

/-- Bernstein's higher-order asymptotic expansion (`\ref{Bernstein-asymptotic}`) on `(0, 1)`. -/
theorem bernstein_asymptotic_expansion {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (q : ℕ) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (closure (Set.Ioo (0 : ℝ) 1)))
    (hf_bdd : Bornology.IsBounded (f '' closure (Set.Ioo (0 : ℝ) 1)))
    (hf_deriv : HasIteratedDerivOrderAt (2 * q) f x) :
    (fun n : ℕ ↦
      (bernsteinExpTypeOp n).evalOn
          (ofPolyGrowthOn hf_cont
            ((Real.isPolyGrowthOn_of_isBounded (s := 0)
              (by rw [closure_Ioo_zero_one]; exact isCompact_Icc.isBounded)).mpr hf_bdd)) x -
        ∑ s ∈ Finset.range (2 * q + 1),
          (bernsteinExpTypeOp n).polyCentralMomentFun s x *
            (iteratedDeriv s f x / (s.factorial : ℝ)))
      =o[atTop] fun n : ℕ ↦ ((n : ℝ) ^ q)⁻¹ := by
  have h := expTypeSeq_simultaneous_asymptotic (convex_Ioo 0 1) isOpen_Ioo hx
    isExpTypeSeq_bernsteinExpTypeOp 0 q hf_cont
    ((Real.isPolyGrowthOn_of_isBounded (s := 0)
      (by rw [closure_Ioo_zero_one]; exact isCompact_Icc.isBounded)).mpr hf_bdd)
    (by simpa using hf_deriv)
  simpa only [iteratedDeriv_zero] using h

/-- Simultaneous asymptotic expansion for the `r`-th derivative of Bernstein polynomials on
`(0, 1)`. -/
theorem bernstein_simultaneous_asymptotic {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (r q : ℕ)
    {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (closure (Set.Ioo (0 : ℝ) 1)))
    (hf_bdd : Bornology.IsBounded (f '' closure (Set.Ioo (0 : ℝ) 1)))
    (hf_deriv : HasIteratedDerivOrderAt (2 * (q + r)) f x) :
    (fun n : ℕ ↦
      iteratedDeriv r
          ((bernsteinExpTypeOp n).evalOn
            (ofPolyGrowthOn hf_cont
              ((Real.isPolyGrowthOn_of_isBounded (s := 0)
                (by rw [closure_Ioo_zero_one]; exact isCompact_Icc.isBounded)).mpr hf_bdd))) x -
        ∑ s ∈ Finset.range (2 * q + 1),
          iteratedDeriv r
            (fun y ↦ (bernsteinExpTypeOp n).polyCentralMomentFun s y *
              (iteratedDeriv s f y / (s.factorial : ℝ))) x)
      =o[atTop] fun n : ℕ ↦ ((n : ℝ) ^ q)⁻¹ :=
  expTypeSeq_simultaneous_asymptotic (convex_Ioo 0 1) isOpen_Ioo hx
    isExpTypeSeq_bernsteinExpTypeOp r q hf_cont
    ((Real.isPolyGrowthOn_of_isBounded (s := 0)
      (by rw [closure_Ioo_zero_one]; exact isCompact_Icc.isBounded)).mpr hf_bdd)
    hf_deriv

/-- Floater's differentiated Voronovskaja formula (`\ref{Floater-Bernstein}`) for Bernstein
polynomials on `(0, 1)`:
`lim_{n → ∞} n ((B_n f)^(r)(x) - f^(r)(x)) = ((x (1 - x) f''(x)) / 2)^(r)`. -/
theorem bernstein_floater_voronovskaja_differentiated {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (r : ℕ)
    {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (closure (Set.Ioo (0 : ℝ) 1)))
    (hf_bdd : Bornology.IsBounded (f '' closure (Set.Ioo (0 : ℝ) 1)))
    (hf_deriv : HasIteratedDerivOrderAt (2 * r + 2) f x) :
    Tendsto
      (fun n : ℕ ↦
        (n : ℝ) *
          (iteratedDeriv r
              ((bernsteinExpTypeOp n).evalOn
                (ofPolyGrowthOn hf_cont
                  ((Real.isPolyGrowthOn_of_isBounded (s := 0)
                    (by rw [closure_Ioo_zero_one]; exact isCompact_Icc.isBounded)).mpr hf_bdd))) x -
            iteratedDeriv r f x))
      atTop
      (𝓝 ((2 : ℝ)⁻¹ * iteratedDeriv r (fun y ↦ y * (1 - y) * iteratedDeriv 2 f y) x)) :=
  expTypeSeq_voronovskaja_differentiated (convex_Ioo 0 1) isOpen_Ioo hx
    isExpTypeSeq_bernsteinExpTypeOp r hf_cont
    ((Real.isPolyGrowthOn_of_isBounded (s := 0)
      (by rw [closure_Ioo_zero_one]; exact isCompact_Icc.isBounded)).mpr hf_bdd)
    hf_deriv

/-- Concrete Holhoș-class application of Theorem `\ref{th-asymptotic-simultan}`: simultaneous
asymptotic expansion for the two-parameter Bernstein–Stancu operators `P_n^{(a, b)}` on
`Set.Ioo (0 : ℝ) 1` (`0 ≤ a ≤ b`). -/
theorem stancu_simultaneous_asymptotic (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (r q : ℕ) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (closure (Set.Ioo (0 : ℝ) 1)))
    (hf_bdd : Bornology.IsBounded (f '' closure (Set.Ioo (0 : ℝ) 1)))
    (hf_deriv : HasIteratedDerivOrderAt (2 * (q + r)) f x) :
    (fun n : ℕ ↦
      iteratedDeriv r
          ((stancuExpTypeOp a b ha hab n).evalOn
            (ofPolyGrowthOn hf_cont
              ((Real.isPolyGrowthOn_of_isBounded (s := 0)
                (by rw [closure_Ioo_zero_one]; exact isCompact_Icc.isBounded)).mpr hf_bdd))) x -
        ∑ s ∈ Finset.range (2 * q + 1),
          iteratedDeriv r
            (fun y ↦ (stancuExpTypeOp a b ha hab n).polyCentralMomentFun s y *
              (iteratedDeriv s f y / (s.factorial : ℝ))) x)
      =o[atTop] fun n : ℕ ↦ ((n : ℝ) ^ q)⁻¹ := by
  refine holhos_simultaneous_asymptotic (convex_Ioo 0 1) isOpen_Ioo hx
    (isHolhosExpTypeSeq_stancuExpTypeOp a b ha hab) (α := 1) (β := 1 + b) zero_lt_one
    (Eventually.of_forall fun n ↦ by linarith)
    (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
      nlinarith [ha.trans hab])
    r q
    (fun k ↦ by
      simpa only [iteratedDerivWithin_of_isOpen isOpen_Ioo hx] using
        stancuExpTypeOp_iteratedDerivWithin_polyCentralMomentFun_one_isBigO a b ha hab hx k)
    hf_cont
    ((Real.isPolyGrowthOn_of_isBounded (s := 0)
      (by rw [closure_Ioo_zero_one]; exact isCompact_Icc.isBounded)).mpr hf_bdd)
    hf_deriv

end Papers.arxiv_2309_09099

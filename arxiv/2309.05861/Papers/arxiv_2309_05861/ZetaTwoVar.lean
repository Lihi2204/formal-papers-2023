module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eun Hye Lee, Ramin Takloo-Bighash, "A two
   variable zeta function associated to the space of binary forms of degree $d$",
   arXiv:2309.05861, https://arxiv.org/abs/2309.05861. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.NumberTheory.Divisors
public import Papers.arxiv_2309_05861.BinaryForms
public import Papers.arxiv_2309_05861.ModularSquares

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.UniformLimit
import TauCeti.NumberTheory.PrimeFactors.Bounds

/-!
# The Two-Variable Zeta Series `Z_{A, B}(s₁, s₂)`

This module formalizes the definition, convergence, holomorphy, congruence series representation,
divisor reduction, and even-degree binary form correspondence for the two-variable zeta series
$Z_{A, B}(s_1, s_2)$ from Eun Hye Lee and Ramin Takloo-Bighash, *"A two variable zeta function
associated to the space of binary forms of degree $d$"* (`main.tex`,
`arXiv:2309.05861v1`), in Lean with standard axioms.

## Main declarations

* `Papers.arxiv_2309_05861.zetaTwoVar`: the two-variable series $Z_{A, B}(s_1, s_2)$ summing
  $\bigl(a^{s_1} (A a c - B b^2)^{s_2}\bigr)^{-1}$ over integer triples $(a, b, c)$ with $a > 0$,
  $0 \le b < A a$, and $A a c - B b^2 > 0$ odd and square-free.
* `Papers.arxiv_2309_05861.zetaTwoVar_norm_summable`,
  `Papers.arxiv_2309_05861.zetaTwoVar_summable`: absolute and ordinary summability of the series
  defining `zetaTwoVar` on $\{\mathrm{Re}(s_1) > 1\} \times \{\mathrm{Re}(s_2) > 1\}$ for coprime
  $A, B$ with $A > 0$.
* `Papers.arxiv_2309_05861.zetaTwoVar_eq_tsum_countQuadCongruence`,
  `Papers.arxiv_2309_05861.zetaTwoVar_eq_tsum_tsum_countQuadCongruence`: representation of
  $Z_{A, B}(s_1, s_2)$ in terms of the congruence counts $C_{A, B}(m, n)$ as both a double and
  iterated series.
* `Papers.arxiv_2309_05861.analyticOnNhd_zetaTwoVar`,
  `Papers.arxiv_2309_05861.differentiableOn_zetaTwoVar`: joint complex analyticity and
  differentiability of $(s_1, s_2) \mapsto Z_{A, B}(s_1, s_2)$ on
  $\{(s_1, s_2) \in \mathbb{C}^2 \mid \mathrm{Re}(s_1) > 1 \land \mathrm{Re}(s_2) > 1\}$.
* `Papers.arxiv_2309_05861.zetaTwoVar_eq_sum_divisors`: corrected divisor decomposition over
  odd square-free $\delta \mid B$ with inner coprimality conditions $\gcd(m, |B / \delta|) = 1$
  and $\gcd(n, \delta) = 1$.
* `Papers.arxiv_2309_05861.zetaBinaryForm_even_eq`,
  `Papers.arxiv_2309_05861.analyticOnNhd_zetaBinaryForm_even`: exact identity
  $Z_{2k}(s_1, s_2) = \frac{1}{2} Z_{4k, 2k-1}(s_1, s_2)$ and holomorphy of $Z_{2k}$ for $k > 0$.

## Source correspondence

Corresponds to Section 1 and Section 2 (lines 104–140) of
`main.tex` (`arXiv:2309.05861v1`):
* Series `\eqref{zetaAB}`: `zetaTwoVar`, `zetaTwoVar_def`.
* Congruence series representation (lines 110–116): `zetaTwoVar_eq_tsum_countQuadCongruence`,
  `zetaTwoVar_eq_tsum_tsum_countQuadCongruence`.
* Absolute convergence and holomorphy on $\mathrm{Re}(s_1) > 1, \mathrm{Re}(s_2) > 1$:
  `zetaTwoVar_norm_summable`, `zetaTwoVar_summable`, `analyticOnNhd_zetaTwoVar`.
* Divisor reduction over $\delta \mid B$ (lines 121–135): `zetaTwoVar_eq_sum_divisors`.
* Link to `zetaBinaryForm` for even degree $d = 2k$: `zetaBinaryForm_even_eq`,
  `analyticOnNhd_zetaBinaryForm_even`.

## Formalization Notes

In `main.tex` (`arXiv:2309.05861v1`, Section 2):
* Line 123 writes `d \mid B` in the outer summation index where `\delta \mid B` is intended.
* Line 134 writes
  $$\sum_{\delta \mid B} \frac{1}{\delta^{s_1 + s_2 - 1}}
    \sum_{\substack{m, n = 1 \\ \gcd(m, B/\delta) = 1 \\ n \text{ odd, square-free}}}^\infty
      \frac{C_{A, B/\delta}(m, n)}{m^{s_1} n^{s_2}},$$
  omitting the odd square-free restriction on $\delta$ and the coprimality condition
  $\gcd(n, \delta) = 1$ in the inner sum. Since $n_{\mathrm{old}} = \delta n_{\mathrm{new}}$ is
  odd and square-free if and only if $\delta$ is odd and square-free, $n_{\mathrm{new}}$ is odd
  and square-free, and $\gcd(n_{\mathrm{new}}, \delta) = 1$, an even or non-square-free divisor
  $\delta \mid B$ (such as $\delta = 2$ for $(A, B) = (1, 2)$) contributes $0$ to $Z_{A, B}$, and
  for odd square-free $\delta$ (such as $\delta = 3$ for $(A, B) = (1, 3)$) terms with
  $\delta \mid n_{\mathrm{new}}$ (such as $(m, n) = (1, 3)$) do not occur in $Z_{A, B}$.
  `zetaTwoVar_eq_sum_divisors` formalizes the corrected identity with `Odd δ ∧ Squarefree δ` and
  `Nat.Coprime n δ`.
-/

@[expose] public section

namespace Papers.arxiv_2309_05861

open Complex Filter Finset

/-! ### Definition of `Z_{A, B}(s₁, s₂)` -/

/-- The two-variable zeta series `Z_{A, B}(s₁, s₂)`, summing
`(a^{s₁} * (A a c - B b²)^{s₂})⁻¹` over integer triples `(a, b, c)` with `0 < a`, `0 ≤ b < A a`,
and `A a c - B b² > 0` odd and square-free. -/
noncomputable def zetaTwoVar (A B : ℤ) (s₁ s₂ : ℂ) : ℂ :=
  ∑' t : { t : ℤ × ℤ × ℤ //
      0 < t.1 ∧ 0 ≤ t.2.1 ∧ t.2.1 < A * t.1 ∧
      0 < A * t.1 * t.2.2 - B * t.2.1 ^ 2 ∧
      Odd (A * t.1 * t.2.2 - B * t.2.1 ^ 2) ∧
      Squarefree (A * t.1 * t.2.2 - B * t.2.1 ^ 2).natAbs },
    ((t.1.1 : ℂ) ^ s₁ * ((A * t.1.1 * t.1.2.2 - B * t.1.2.1 ^ 2 : ℤ) : ℂ) ^ s₂)⁻¹

/-- Definitional unfolding of `zetaTwoVar`. -/
theorem zetaTwoVar_def (A B : ℤ) (s₁ s₂ : ℂ) :
    zetaTwoVar A B s₁ s₂ =
      ∑' t : { t : ℤ × ℤ × ℤ //
          0 < t.1 ∧ 0 ≤ t.2.1 ∧ t.2.1 < A * t.1 ∧
          0 < A * t.1 * t.2.2 - B * t.2.1 ^ 2 ∧
          Odd (A * t.1 * t.2.2 - B * t.2.1 ^ 2) ∧
          Squarefree (A * t.1 * t.2.2 - B * t.2.1 ^ 2).natAbs },
        ((t.1.1 : ℂ) ^ s₁ * ((A * t.1.1 * t.1.2.2 - B * t.1.2.1 ^ 2 : ℤ) : ℂ) ^ s₂)⁻¹ :=
  rfl

/-- When `A ≤ 0`, the condition `0 ≤ b < A * a` with `0 < a` is unsatisfiable, so
`zetaTwoVar A B s₁ s₂ = 0`. -/
theorem zetaTwoVar_eq_zero_of_nonpos {A : ℤ} (hA : A ≤ 0) (B : ℤ) (s₁ s₂ : ℂ) :
    zetaTwoVar A B s₁ s₂ = 0 := by
  let _ : IsEmpty { t : ℤ × ℤ × ℤ //
      0 < t.1 ∧ 0 ≤ t.2.1 ∧ t.2.1 < A * t.1 ∧
      0 < A * t.1 * t.2.2 - B * t.2.1 ^ 2 ∧
      Odd (A * t.1 * t.2.2 - B * t.2.1 ^ 2) ∧
      Squarefree (A * t.1 * t.2.2 - B * t.2.1 ^ 2).natAbs } :=
    ⟨fun ⟨(a, b, _), ha, hb0, hbA, _, _, _⟩ ↦ by nlinarith⟩
  rw [zetaTwoVar_def]
  exact tsum_empty

/-! ### Index projections, fiber counting, and summability -/

private abbrev ZetaIdx (A B : ℤ) :=
  { t : ℤ × ℤ × ℤ //
    0 < t.1 ∧ 0 ≤ t.2.1 ∧ t.2.1 < A * t.1 ∧
    0 < A * t.1 * t.2.2 - B * t.2.1 ^ 2 ∧
    Odd (A * t.1 * t.2.2 - B * t.2.1 ^ 2) ∧
    Squarefree (A * t.1 * t.2.2 - B * t.2.1 ^ 2).natAbs }

private abbrev PosNat := { m : ℕ // 0 < m }

private abbrev OddSqf := { n : ℕ // 0 < n ∧ Odd n ∧ Squarefree n }

private lemma odd_natAbs_of_odd_pos {z : ℤ} (hz_pos : 0 < z) (hz_odd : Odd z) :
    Odd z.natAbs := by
  obtain ⟨k, hk⟩ := hz_odd
  have hk0 : 0 ≤ k := by omega
  lift k to ℕ using hk0
  have hz_eq : z = ((2 * k + 1 : ℕ) : ℤ) := by push_cast; exact hk
  rw [hz_eq, Int.natAbs_natCast]
  exact ⟨k, rfl⟩

private def zetaProj {A B : ℤ} (t : ZetaIdx A B) : PosNat × OddSqf :=
  (⟨t.1.1.natAbs, Int.natAbs_pos.mpr t.2.1.ne'⟩,
   ⟨(A * t.1.1 * t.1.2.2 - B * t.1.2.1 ^ 2).natAbs,
    Int.natAbs_pos.mpr t.2.2.2.2.1.ne',
    odd_natAbs_of_odd_pos t.2.2.2.2.1 t.2.2.2.2.2.1,
    t.2.2.2.2.2.2⟩)

private lemma finite_zetaProj_fiber {A B : ℤ} (hA : 0 < A) (p : PosNat × OddSqf) :
    Finite (zetaProj (A := A) (B := B) ⁻¹' {p}) := by
  have hm_ne : (p.1.1 : ℤ) ≠ 0 := by exact_mod_cast p.1.2.ne'
  have hAm_ne : A * (p.1.1 : ℤ) ≠ 0 := mul_ne_zero hA.ne' hm_ne
  refine Finite.of_injective (f := fun t : zetaProj (A := A) (B := B) ⁻¹' {p} ↦
      (⟨t.1.1.2.1.natAbs, by
        have hlt : t.1.1.2.1 < A * t.1.1.1 := t.1.2.2.2.1
        have ha : t.1.1.1 = (p.1.1 : ℤ) := by
          have := congrArg (fun q : PosNat × OddSqf ↦ (q.1.1 : ℤ)) t.2
          simpa [zetaProj, Int.natAbs_of_nonneg t.1.2.1.le] using this
        have hnonneg : 0 ≤ t.1.1.2.1 := t.1.2.2.1
        have hA_eq : A = (A.natAbs : ℤ) := (Int.natAbs_of_nonneg hA.le).symm
        rw [ha] at hlt
        exact_mod_cast (by
          rw [Int.natAbs_of_nonneg hnonneg, Nat.cast_mul, ← hA_eq]
          exact hlt : (t.1.1.2.1.natAbs : ℤ) < (A.natAbs * p.1.1 : ℕ))⟩ :
        Fin (A.natAbs * p.1.1))) ?_
  intro ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ hfin
  have hb_nat : t₁.1.2.1.natAbs = t₂.1.2.1.natAbs := congrArg Fin.val hfin
  have hb : t₁.1.2.1 = t₂.1.2.1 := by
    rw [← Int.natAbs_of_nonneg t₁.2.2.1, ← Int.natAbs_of_nonneg t₂.2.2.1, hb_nat]
  have ha₁ : t₁.1.1 = (p.1.1 : ℤ) := by
    have := congrArg (fun q : PosNat × OddSqf ↦ (q.1.1 : ℤ)) ht₁
    simpa [zetaProj, Int.natAbs_of_nonneg t₁.2.1.le] using this
  have ha₂ : t₂.1.1 = (p.1.1 : ℤ) := by
    have := congrArg (fun q : PosNat × OddSqf ↦ (q.1.1 : ℤ)) ht₂
    simpa [zetaProj, Int.natAbs_of_nonneg t₂.2.1.le] using this
  have hn₁ : A * t₁.1.1 * t₁.1.2.2 - B * t₁.1.2.1 ^ 2 = (p.2.1 : ℤ) := by
    have := congrArg (fun q : PosNat × OddSqf ↦ (q.2.1 : ℤ)) ht₁
    simpa [zetaProj, Int.natAbs_of_nonneg t₁.2.2.2.2.1.le] using this
  have hn₂ : A * t₂.1.1 * t₂.1.2.2 - B * t₂.1.2.1 ^ 2 = (p.2.1 : ℤ) := by
    have := congrArg (fun q : PosNat × OddSqf ↦ (q.2.1 : ℤ)) ht₂
    simpa [zetaProj, Int.natAbs_of_nonneg t₂.2.2.2.2.1.le] using this
  have hc : t₁.1.2.2 = t₂.1.2.2 := by
    apply mul_left_cancel₀ hAm_ne
    rw [ha₁, hb] at hn₁
    rw [ha₂] at hn₂
    linarith
  apply Subtype.ext
  apply Subtype.ext
  exact Prod.ext (ha₁.trans ha₂.symm) (Prod.ext hb hc)

private lemma natCard_zetaProj_fiber {A B : ℤ} (hA : 0 < A) (p : PosNat × OddSqf) :
    Nat.card (zetaProj (A := A) (B := B) ⁻¹' {p}) = countQuadCongruence A B p.1.1 p.2.1 := by
  rw [← countQuadCongruence_eq_card_fiber hA p.1.2]
  refine Nat.card_congr ?_
  refine
    { toFun := fun t ↦ ⟨(t.1.1.2.1, t.1.1.2.2), ?_⟩
      invFun := fun q ↦ ⟨⟨((p.1.1 : ℤ), q.1.1, q.1.2), ?_⟩, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · have ha : t.1.1.1 = (p.1.1 : ℤ) := by
      have := congrArg (fun x : PosNat × OddSqf ↦ (x.1.1 : ℤ)) t.2
      simpa [zetaProj, Int.natAbs_of_nonneg t.1.2.1.le] using this
    have hn : A * t.1.1.1 * t.1.1.2.2 - B * t.1.1.2.1 ^ 2 = (p.2.1 : ℤ) := by
      have := congrArg (fun x : PosNat × OddSqf ↦ (x.2.1 : ℤ)) t.2
      simpa [zetaProj, Int.natAbs_of_nonneg t.1.2.2.2.2.1.le] using this
    refine ⟨t.1.2.2.1, ?_, ?_⟩
    · simpa [ha] using t.1.2.2.2.1
    · simpa [ha] using hn
  · refine ⟨Int.natCast_pos.mpr p.1.2, q.2.1, q.2.2.1, ?_, ?_, ?_⟩
    · rw [q.2.2.2]
      exact Int.natCast_pos.mpr p.2.2.1
    · rw [q.2.2.2]
      obtain ⟨k, hk⟩ := p.2.2.2.1
      exact ⟨k, by exact_mod_cast hk⟩
    · rw [q.2.2.2, Int.natAbs_natCast]
      exact p.2.2.2.2
  · apply Prod.ext
    · apply Subtype.ext
      dsimp only [zetaProj]
      exact Int.natAbs_natCast p.1.1
    · apply Subtype.ext
      dsimp only [zetaProj]
      rw [q.2.2.2, Int.natAbs_natCast]
  · rintro ⟨⟨⟨a, b, c⟩, ha, hb0, hbA, hn_pos, hn_odd, hn_sq⟩, ht⟩
    have ha_eq : a = (p.1.1 : ℤ) := by
      have := congrArg (fun x : PosNat × OddSqf ↦ (x.1.1 : ℤ)) ht
      simpa [zetaProj, Int.natAbs_of_nonneg ha.le] using this
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext ha_eq.symm rfl
  · rintro ⟨⟨b, c⟩, _, _, _⟩
    rfl

private lemma norm_zetaTwoVar_term {A B : ℤ} (t : ZetaIdx A B) (s₁ s₂ : ℂ) :
    ‖((t.1.1 : ℂ) ^ s₁ * ((A * t.1.1 * t.1.2.2 - B * t.1.2.1 ^ 2 : ℤ) : ℂ) ^ s₂)⁻¹‖ =
      (t.1.1.natAbs : ℝ) ^ (-s₁.re) *
        ((A * t.1.1 * t.1.2.2 - B * t.1.2.1 ^ 2).natAbs : ℝ) ^ (-s₂.re) := by
  have ha_pos : (0 : ℝ) < (t.1.1.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr t.2.1.ne'
  have hn_pos : (0 : ℝ) < ((A * t.1.1 * t.1.2.2 - B * t.1.2.1 ^ 2).natAbs : ℝ) := by
    exact_mod_cast Int.natAbs_pos.mpr t.2.2.2.2.1.ne'
  have ha_int : t.1.1 = (t.1.1.natAbs : ℤ) := (Int.natAbs_of_nonneg t.2.1.le).symm
  have ha_eq : (t.1.1 : ℂ) = ((t.1.1.natAbs : ℝ) : ℂ) :=
    (congrArg (Int.cast : ℤ → ℂ) ha_int).trans
      ((Int.cast_natCast t.1.1.natAbs).trans (Complex.ofReal_natCast t.1.1.natAbs).symm)
  have hn_int : A * t.1.1 * t.1.2.2 - B * t.1.2.1 ^ 2 =
      ((A * t.1.1 * t.1.2.2 - B * t.1.2.1 ^ 2).natAbs : ℤ) :=
    (Int.natAbs_of_nonneg t.2.2.2.2.1.le).symm
  have hn_eq : ((A * t.1.1 * t.1.2.2 - B * t.1.2.1 ^ 2 : ℤ) : ℂ) =
      (((A * t.1.1 * t.1.2.2 - B * t.1.2.1 ^ 2).natAbs : ℝ) : ℂ) :=
    (congrArg (Int.cast : ℤ → ℂ) hn_int).trans
      ((Int.cast_natCast _).trans (Complex.ofReal_natCast _).symm)
  rw [norm_inv, norm_mul, ha_eq, hn_eq,
    Complex.norm_cpow_eq_rpow_re_of_pos ha_pos,
    Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
    mul_inv, Real.rpow_neg ha_pos.le, Real.rpow_neg hn_pos.le]

private lemma norm_zetaTwoVar_term_le {A B : ℤ} (t : ZetaIdx A B) {σ₁ σ₂ : ℝ} {s₁ s₂ : ℂ}
    (hs₁ : σ₁ ≤ s₁.re) (hs₂ : σ₂ ≤ s₂.re) :
    ‖((t.1.1 : ℂ) ^ s₁ * ((A * t.1.1 * t.1.2.2 - B * t.1.2.1 ^ 2 : ℤ) : ℂ) ^ s₂)⁻¹‖ ≤
      (t.1.1.natAbs : ℝ) ^ (-σ₁) *
        ((A * t.1.1 * t.1.2.2 - B * t.1.2.1 ^ 2).natAbs : ℝ) ^ (-σ₂) := by
  rw [norm_zetaTwoVar_term]
  have ha1 : (1 : ℝ) ≤ (t.1.1.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr t.2.1.ne'
  have hn1 : (1 : ℝ) ≤ ((A * t.1.1 * t.1.2.2 - B * t.1.2.1 ^ 2).natAbs : ℝ) := by
    exact_mod_cast Int.natAbs_pos.mpr t.2.2.2.2.1.ne'
  gcongr

private lemma summable_posNat_rpow {p : ℝ} (hp : p < -1) :
    Summable (fun m : PosNat ↦ (m.1 : ℝ) ^ p) :=
  (Real.summable_nat_rpow.mpr hp).comp_injective Subtype.val_injective

private lemma summable_oddSqf_rpow {p : ℝ} (hp : p < -1) :
    Summable (fun n : OddSqf ↦ (n.1 : ℝ) ^ p) :=
  (Real.summable_nat_rpow.mpr hp).comp_injective Subtype.val_injective

private lemma summable_posNat_prod_oddSqf {p q : ℝ} (hp : p < -1) (hq : q < -1) :
    Summable (fun z : PosNat × OddSqf ↦ (z.1.1 : ℝ) ^ p * (z.2.1 : ℝ) ^ q) := by
  rw [summable_prod_of_nonneg (fun z ↦ by positivity)]
  refine ⟨fun m ↦ (summable_oddSqf_rpow hq).mul_left ((m.1 : ℝ) ^ p), ?_⟩
  refine ((summable_posNat_rpow hp).mul_right (∑' n : OddSqf, (n.1 : ℝ) ^ q)).congr
    fun m ↦ ?_
  exact tsum_mul_left.symm

private lemma summable_zetaIdx_majorant_of_two_lt {A : ℤ} (hA : 0 < A) (B : ℤ)
    {σ₁ σ₂ : ℝ} (hσ₁ : 2 < σ₁) (hσ₂ : 1 < σ₂) :
    Summable (fun t : ZetaIdx A B ↦
      (t.1.1.natAbs : ℝ) ^ (-σ₁) *
        ((A * t.1.1 * t.1.2.2 - B * t.1.2.1 ^ 2).natAbs : ℝ) ^ (-σ₂)) := by
  let g : PosNat × OddSqf → ℝ := fun z ↦ (z.1.1 : ℝ) ^ (-σ₁) * (z.2.1 : ℝ) ^ (-σ₂)
  have hsigma : Summable (fun x : Σ z : PosNat × OddSqf, zetaProj (A := A) (B := B) ⁻¹' {z} ↦
      g x.1) := by
    rw [summable_sigma_of_nonneg (fun x ↦ by dsimp [g]; positivity)]
    refine ⟨fun z ↦ by
        have := finite_zetaProj_fiber (A := A) (B := B) hA z
        exact Summable.of_finite, ?_⟩
    have houter : Summable (fun z : PosNat × OddSqf ↦
        (A.natAbs : ℝ) * (z.1.1 : ℝ) ^ (1 - σ₁) * (z.2.1 : ℝ) ^ (-σ₂)) := by
      have h := (summable_posNat_prod_oddSqf (p := 1 - σ₁) (q := -σ₂)
        (by linarith) (by linarith)).mul_left (A.natAbs : ℝ)
      simpa [mul_assoc] using h
    refine Summable.of_nonneg_of_le (fun z ↦ tsum_nonneg (fun _ ↦ by dsimp [g]; positivity))
      (fun z ↦ ?_) houter
    have := finite_zetaProj_fiber (A := A) (B := B) hA z
    let _ : Fintype (zetaProj (A := A) (B := B) ⁻¹' {z}) := Fintype.ofFinite _
    rw [tsum_fintype]
    dsimp only
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Nat.card_eq_fintype_card, natCard_zetaProj_fiber hA z]
    have hle : (countQuadCongruence A B z.1.1 z.2.1 : ℝ) ≤ (z.1.1 : ℝ) * (A.natAbs : ℝ) := by
      exact_mod_cast countQuadCongruence_le_mul hA z.1.2
    have hm_pos : (0 : ℝ) < (z.1.1 : ℝ) := by exact_mod_cast z.1.2
    calc
      (countQuadCongruence A B z.1.1 z.2.1 : ℝ) * g z
          ≤ ((z.1.1 : ℝ) * (A.natAbs : ℝ)) * ((z.1.1 : ℝ) ^ (-σ₁) * (z.2.1 : ℝ) ^ (-σ₂)) :=
            mul_le_mul_of_nonneg_right hle (by dsimp [g]; positivity)
      _ = (A.natAbs : ℝ) * ((z.1.1 : ℝ) ^ (1 : ℝ) * (z.1.1 : ℝ) ^ (-σ₁)) *
            (z.2.1 : ℝ) ^ (-σ₂) := by
            rw [Real.rpow_one]; ring
      _ = (A.natAbs : ℝ) * (z.1.1 : ℝ) ^ (1 - σ₁) * (z.2.1 : ℝ) ^ (-σ₂) := by
            rw [← Real.rpow_add hm_pos, sub_eq_add_neg]
  refine (Equiv.sigmaFiberEquiv (zetaProj (A := A) (B := B))).summable_iff.mp ?_
  refine hsigma.congr fun ⟨z, t, ht⟩ ↦ ?_
  have h1 : t.1.1.natAbs = z.1.1 := congrArg (fun w : PosNat × OddSqf ↦ w.1.1) ht
  have h2 : (A * t.1.1 * t.1.2.2 - B * t.1.2.1 ^ 2).natAbs = z.2.1 :=
    congrArg (fun w : PosNat × OddSqf ↦ w.2.1) ht
  change g z = (t.1.1.natAbs : ℝ) ^ (-σ₁) *
      ((A * t.1.1 * t.1.2.2 - B * t.1.2.1 ^ 2).natAbs : ℝ) ^ (-σ₂)
  dsimp only [g]
  rw [h1, h2]

private lemma countQuadCongruence_le_const_mul_two_pow {A B : ℤ} (hA : 0 < A) (hB : B ≠ 0)
    (hAB : IsCoprime A B) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hn_odd : Odd n)
    (hn_sq : Squarefree n) :
    countQuadCongruence A B m n ≤
      4 * B.natAbs * 2 ^ A.natAbs.primeFactors.card * 2 ^ m.primeFactors.card := by
  set δ := Nat.gcd B.natAbs m
  by_cases hdvd : δ ∣ n
  · rw [countQuadCongruence_eq_mul_of_dvd hA hm hdvd]
    have hδ_pos : 0 < δ := Nat.gcd_pos_of_pos_right B.natAbs hm
    have hδm : δ ∣ m := Nat.gcd_dvd_right B.natAbs m
    have hδB_nat : δ ∣ B.natAbs := Nat.gcd_dvd_left B.natAbs m
    have hδB_int : (δ : ℤ) ∣ B := Int.natCast_dvd.mpr hδB_nat
    have hm'_pos : 0 < m / δ := Nat.div_pos (Nat.le_of_dvd hm hδm) hδ_pos
    have hn'_pos : 0 < n / δ := Nat.div_pos (Nat.le_of_dvd hn hdvd) hδ_pos
    have hn_eq : δ * (n / δ) = n := Nat.mul_div_cancel' hdvd
    have hn'_odd : Odd (n / δ) := by
      have h := hn_odd
      rw [← hn_eq, Nat.odd_mul] at h
      exact h.2
    have hn'_sq : Squarefree (n / δ) := by
      have h := hn_sq
      rw [← hn_eq, Nat.squarefree_mul_iff] at h
      exact h.2.2
    have hB_nat_eq : B.natAbs = δ * (B / (δ : ℤ)).natAbs := by
      have h1 : B = (δ : ℤ) * (B / (δ : ℤ)) := (Int.mul_ediv_cancel' hδB_int).symm
      have h2 := congrArg Int.natAbs h1
      simpa only [Int.natAbs_mul, Int.natAbs_natCast] using h2
    have hB'_nat : (B / (δ : ℤ)).natAbs = B.natAbs / δ := by
      rw [hB_nat_eq, Nat.mul_div_cancel_left _ hδ_pos]
    have hAB_nat : Nat.Coprime A.natAbs B.natAbs := by
      simpa only [Int.isCoprime_iff_gcd_eq_one, Int.gcd] using hAB
    have hAB' : Nat.Coprime A.natAbs (B / (δ : ℤ)).natAbs :=
      hAB_nat.coprime_dvd_right (by rw [hB_nat_eq]; exact dvd_mul_left _ _)
    have hm'B' : Nat.Coprime (m / δ) (B / (δ : ℤ)).natAbs := by
      rw [hB'_nat]
      exact (Nat.coprime_div_gcd_div_gcd hδ_pos).symm
    have hle := countQuadCongruence_le hn'_sq hn'_odd hn'_pos hAB' hm'B' hA hm'_pos
    have hdiv_mA : (m / δ) * A.natAbs ∣ m * A.natAbs :=
      Nat.mul_dvd_mul_right (Nat.div_dvd_of_dvd hδm) A.natAbs
    have hmA_ne : m * A.natAbs ≠ 0 := (Nat.mul_pos hm (Int.natAbs_pos.mpr hA.ne')).ne'
    have hpf_sub : ((m / δ) * A.natAbs).primeFactors ⊆ (m * A.natAbs).primeFactors :=
      Nat.primeFactors_mono hdiv_mA hmA_ne
    have hpf_le : ((m / δ) * A.natAbs).primeFactors.card ≤
        m.primeFactors.card + A.natAbs.primeFactors.card := by
      calc ((m / δ) * A.natAbs).primeFactors.card
          ≤ (m * A.natAbs).primeFactors.card := Finset.card_le_card hpf_sub
        _ = (m.primeFactors ∪ A.natAbs.primeFactors).card := by
              rw [Nat.primeFactors_mul hm.ne' (Int.natAbs_ne_zero.mpr hA.ne')]
        _ ≤ m.primeFactors.card + A.natAbs.primeFactors.card := Finset.card_union_le _ _
    have hpow_le : 2 ^ ((m / δ) * A.natAbs).primeFactors.card ≤
        2 ^ A.natAbs.primeFactors.card * 2 ^ m.primeFactors.card := by
      calc 2 ^ ((m / δ) * A.natAbs).primeFactors.card
          ≤ 2 ^ (m.primeFactors.card + A.natAbs.primeFactors.card) :=
              Nat.pow_le_pow_right (by decide) hpf_le
        _ = 2 ^ A.natAbs.primeFactors.card * 2 ^ m.primeFactors.card := by
              rw [pow_add, mul_comm]
    have hδ_le : δ ≤ B.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hB) hδB_nat
    calc δ * countQuadCongruence A (B / (δ : ℤ)) (m / δ) (n / δ)
        ≤ B.natAbs * (4 * 2 ^ ((m / δ) * A.natAbs).primeFactors.card) :=
            Nat.mul_le_mul hδ_le hle
      _ ≤ B.natAbs * (4 * (2 ^ A.natAbs.primeFactors.card * 2 ^ m.primeFactors.card)) := by
            gcongr
      _ = 4 * B.natAbs * 2 ^ A.natAbs.primeFactors.card * 2 ^ m.primeFactors.card := by ring
  · rw [countQuadCongruence_eq_zero_of_not_dvd hdvd]
    exact Nat.zero_le _

private lemma summable_countQuadCongruence_norm_of_ne_zero {A B : ℤ} (hA : 0 < A) (hB : B ≠ 0)
    (hAB : IsCoprime A B) {σ₁ σ₂ : ℝ} (hσ₁ : 1 < σ₁) (hσ₂ : 1 < σ₂) :
    Summable (fun p : PosNat × OddSqf ↦
      (countQuadCongruence A B p.1.1 p.2.1 : ℝ) * (p.1.1 : ℝ) ^ (-σ₁) * (p.2.1 : ℝ) ^ (-σ₂)) := by
  have hε : 0 < (σ₁ - 1) / 2 := by linarith
  obtain ⟨K, _, hK⟩ := TauCeti.exists_pow_card_primeFactors_le_mul_rpow
    (C := 2) (ε := (σ₁ - 1) / 2) (by norm_num) hε
  let C : ℝ := 4 * (B.natAbs : ℝ) * (2 : ℝ) ^ A.natAbs.primeFactors.card * K
  have hdom : Summable (fun p : PosNat × OddSqf ↦
      C * (p.1.1 : ℝ) ^ (-((1 + σ₁) / 2)) * (p.2.1 : ℝ) ^ (-σ₂)) := by
    have h := (summable_posNat_prod_oddSqf (p := -((1 + σ₁) / 2)) (q := -σ₂)
      (by linarith) (by linarith)).mul_left C
    simpa [mul_assoc] using h
  refine Summable.of_nonneg_of_le (fun p ↦ by positivity) (fun p ↦ ?_) hdom
  have hbound_nat := countQuadCongruence_le_const_mul_two_pow hA hB hAB p.1.2 p.2.2.1
    p.2.2.2.1 p.2.2.2.2
  have hbound : (countQuadCongruence A B p.1.1 p.2.1 : ℝ) ≤
      4 * (B.natAbs : ℝ) * (2 : ℝ) ^ A.natAbs.primeFactors.card *
        (2 : ℝ) ^ p.1.1.primeFactors.card := by
    exact_mod_cast hbound_nat
  have hpow2 : (2 : ℝ) ^ p.1.1.primeFactors.card ≤ K * (p.1.1 : ℝ) ^ ((σ₁ - 1) / 2) :=
    hK p.1.1 p.1.2.ne'
  have hm_pos : (0 : ℝ) < (p.1.1 : ℝ) := by exact_mod_cast p.1.2
  have hC_bound : (countQuadCongruence A B p.1.1 p.2.1 : ℝ) ≤
      C * (p.1.1 : ℝ) ^ ((σ₁ - 1) / 2) := by
    calc (countQuadCongruence A B p.1.1 p.2.1 : ℝ)
        ≤ 4 * (B.natAbs : ℝ) * (2 : ℝ) ^ A.natAbs.primeFactors.card *
            (2 : ℝ) ^ p.1.1.primeFactors.card := hbound
      _ ≤ 4 * (B.natAbs : ℝ) * (2 : ℝ) ^ A.natAbs.primeFactors.card *
            (K * (p.1.1 : ℝ) ^ ((σ₁ - 1) / 2)) := by gcongr
      _ = C * (p.1.1 : ℝ) ^ ((σ₁ - 1) / 2) := by dsimp [C]; ring
  have hexp : (p.1.1 : ℝ) ^ ((σ₁ - 1) / 2) * (p.1.1 : ℝ) ^ (-σ₁) =
      (p.1.1 : ℝ) ^ (-((1 + σ₁) / 2)) := by
    rw [← Real.rpow_add hm_pos]
    congr 1
    ring
  calc (countQuadCongruence A B p.1.1 p.2.1 : ℝ) * (p.1.1 : ℝ) ^ (-σ₁) * (p.2.1 : ℝ) ^ (-σ₂)
      ≤ (C * (p.1.1 : ℝ) ^ ((σ₁ - 1) / 2)) * (p.1.1 : ℝ) ^ (-σ₁) * (p.2.1 : ℝ) ^ (-σ₂) := by
          gcongr
    _ = C * ((p.1.1 : ℝ) ^ ((σ₁ - 1) / 2) * (p.1.1 : ℝ) ^ (-σ₁)) * (p.2.1 : ℝ) ^ (-σ₂) := by ring
    _ = C * (p.1.1 : ℝ) ^ (-((1 + σ₁) / 2)) * (p.2.1 : ℝ) ^ (-σ₂) := by rw [hexp]

private lemma summable_zetaIdx_majorant_zero {A : ℤ} (hA : 0 < A) {σ₁ σ₂ : ℝ}
    (hσ₁ : 1 < σ₁) (hσ₂ : 1 < σ₂) :
    Summable (fun t : ZetaIdx A 0 ↦
      (t.1.1.natAbs : ℝ) ^ (-σ₁) *
        ((A * t.1.1 * t.1.2.2 - 0 * t.1.2.1 ^ 2).natAbs : ℝ) ^ (-σ₂)) := by
  let proj0 : ZetaIdx A 0 → PosNat × PosNat := fun t ↦
    (⟨t.1.1.natAbs, Int.natAbs_pos.mpr t.2.1.ne'⟩,
     ⟨t.1.2.2.natAbs, by
       have hpos : 0 < A * t.1.1 * t.1.2.2 := by simpa using t.2.2.2.2.1
       have hAa : 0 < A * t.1.1 := mul_pos hA t.2.1
       have hc : 0 < t.1.2.2 := (mul_pos_iff_of_pos_left hAa).mp hpos
       exact Int.natAbs_pos.mpr hc.ne'⟩)
  have hfib_inj : ∀ z : PosNat × PosNat, Function.Injective (fun t : proj0 ⁻¹' {z} ↦
      (⟨t.1.1.2.1.natAbs, by
        have ha : t.1.1.1 = (z.1.1 : ℤ) := by
          have := congrArg (fun q : PosNat × PosNat ↦ (q.1.1 : ℤ)) t.2
          simpa [proj0, Int.natAbs_of_nonneg t.1.2.1.le] using this
        have hlt : t.1.1.2.1 < A * t.1.1.1 := t.1.2.2.2.1
        have hnonneg : 0 ≤ t.1.1.2.1 := t.1.2.2.1
        have hA_eq : A = (A.natAbs : ℤ) := (Int.natAbs_of_nonneg hA.le).symm
        rw [ha] at hlt
        exact_mod_cast (by
          rw [Int.natAbs_of_nonneg hnonneg, Nat.cast_mul, ← hA_eq]
          exact hlt : (t.1.1.2.1.natAbs : ℤ) < (A.natAbs * z.1.1 : ℕ))⟩ :
        Fin (A.natAbs * z.1.1))) := by
    intro z ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ hfin
    have hb_nat : t₁.1.2.1.natAbs = t₂.1.2.1.natAbs := congrArg Fin.val hfin
    have hb : t₁.1.2.1 = t₂.1.2.1 := by
      rw [← Int.natAbs_of_nonneg t₁.2.2.1, ← Int.natAbs_of_nonneg t₂.2.2.1, hb_nat]
    have ha₁ : t₁.1.1 = (z.1.1 : ℤ) := by
      have := congrArg (fun q : PosNat × PosNat ↦ (q.1.1 : ℤ)) ht₁
      simpa [proj0, Int.natAbs_of_nonneg t₁.2.1.le] using this
    have ha₂ : t₂.1.1 = (z.1.1 : ℤ) := by
      have := congrArg (fun q : PosNat × PosNat ↦ (q.1.1 : ℤ)) ht₂
      simpa [proj0, Int.natAbs_of_nonneg t₂.2.1.le] using this
    have hc₁_pos : 0 < t₁.1.2.2 := by
      have hpos : 0 < A * t₁.1.1 * t₁.1.2.2 := by simpa using t₁.2.2.2.2.1
      exact (mul_pos_iff_of_pos_left (mul_pos hA t₁.2.1)).mp hpos
    have hc₂_pos : 0 < t₂.1.2.2 := by
      have hpos : 0 < A * t₂.1.1 * t₂.1.2.2 := by simpa using t₂.2.2.2.2.1
      exact (mul_pos_iff_of_pos_left (mul_pos hA t₂.2.1)).mp hpos
    have hc₁ : t₁.1.2.2 = (z.2.1 : ℤ) := by
      have := congrArg (fun q : PosNat × PosNat ↦ (q.2.1 : ℤ)) ht₁
      simpa [proj0, Int.natAbs_of_nonneg hc₁_pos.le] using this
    have hc₂ : t₂.1.2.2 = (z.2.1 : ℤ) := by
      have := congrArg (fun q : PosNat × PosNat ↦ (q.2.1 : ℤ)) ht₂
      simpa [proj0, Int.natAbs_of_nonneg hc₂_pos.le] using this
    apply Subtype.ext; apply Subtype.ext
    exact Prod.ext (ha₁.trans ha₂.symm) (Prod.ext hb (hc₁.trans hc₂.symm))
  have hfib_fin : ∀ z, Finite (proj0 ⁻¹' {z}) := fun z ↦ Finite.of_injective _ (hfib_inj z)
  let g : PosNat × PosNat → ℝ := fun z ↦
    (z.1.1 : ℝ) ^ (-σ₁) * ((A.natAbs * z.1.1 * z.2.1 : ℕ) : ℝ) ^ (-σ₂)
  have hsigma : Summable (fun x : Σ z : PosNat × PosNat, proj0 ⁻¹' {z} ↦ g x.1) := by
    rw [summable_sigma_of_nonneg (fun x ↦ by dsimp [g]; positivity)]
    refine ⟨fun z ↦ by have := hfib_fin z; exact Summable.of_finite, ?_⟩
    have hdom : Summable (fun z : PosNat × PosNat ↦
        (A.natAbs : ℝ) ^ (1 - σ₂) * (z.1.1 : ℝ) ^ (1 - σ₁ - σ₂) * (z.2.1 : ℝ) ^ (-σ₂)) := by
      rw [summable_prod_of_nonneg (fun z ↦ by positivity)]
      refine ⟨fun m ↦ ((summable_posNat_rpow (p := -σ₂) (by linarith)).mul_left
        ((A.natAbs : ℝ) ^ (1 - σ₂) * (m.1 : ℝ) ^ (1 - σ₁ - σ₂))).congr
        (fun n ↦ by ring), ?_⟩
      have hrow (m : PosNat) : (∑' n : PosNat,
          (A.natAbs : ℝ) ^ (1 - σ₂) * (m.1 : ℝ) ^ (1 - σ₁ - σ₂) * (n.1 : ℝ) ^ (-σ₂)) =
          ((A.natAbs : ℝ) ^ (1 - σ₂) * (m.1 : ℝ) ^ (1 - σ₁ - σ₂)) *
            ∑' n : PosNat, (n.1 : ℝ) ^ (-σ₂) := by
        simpa [mul_assoc] using (tsum_mul_left (a :=
          (A.natAbs : ℝ) ^ (1 - σ₂) * (m.1 : ℝ) ^ (1 - σ₁ - σ₂))
          (f := fun n : PosNat ↦ (n.1 : ℝ) ^ (-σ₂)))
      refine (((summable_posNat_rpow (p := 1 - σ₁ - σ₂) (by linarith)).mul_left
        ((A.natAbs : ℝ) ^ (1 - σ₂))).mul_right
        (∑' n : PosNat, (n.1 : ℝ) ^ (-σ₂))).congr fun m ↦ ?_
      exact (hrow m).symm
    refine Summable.of_nonneg_of_le (fun z ↦ tsum_nonneg (fun _ ↦ by dsimp [g]; positivity))
      (fun z ↦ ?_) hdom
    have := hfib_fin z
    let _ : Fintype (proj0 ⁻¹' {z}) := Fintype.ofFinite _
    rw [tsum_fintype]
    dsimp only
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
    have hcard_le : (Nat.card (proj0 ⁻¹' {z}) : ℝ) ≤ (A.natAbs * z.1.1 : ℝ) := by
      have h := Fintype.card_le_of_injective _ (hfib_inj z)
      rw [Fintype.card_fin] at h
      rw [Nat.card_eq_fintype_card]
      exact_mod_cast h
    have hA_pos : (0 : ℝ) < (A.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hA.ne'
    have hm_pos : (0 : ℝ) < (z.1.1 : ℝ) := by exact_mod_cast z.1.2
    have hc_pos : (0 : ℝ) < (z.2.1 : ℝ) := by exact_mod_cast z.2.2
    have hg_eq : g z =
        (A.natAbs : ℝ) ^ (-σ₂) * (z.1.1 : ℝ) ^ (-σ₁ - σ₂) * (z.2.1 : ℝ) ^ (-σ₂) := by
      dsimp [g]
      push_cast
      rw [Real.mul_rpow (by positivity) hc_pos.le, Real.mul_rpow hA_pos.le hm_pos.le]
      calc (z.1.1 : ℝ) ^ (-σ₁) *
            ((A.natAbs : ℝ) ^ (-σ₂) * (z.1.1 : ℝ) ^ (-σ₂) * (z.2.1 : ℝ) ^ (-σ₂))
          = (A.natAbs : ℝ) ^ (-σ₂) * ((z.1.1 : ℝ) ^ (-σ₁) * (z.1.1 : ℝ) ^ (-σ₂)) *
              (z.2.1 : ℝ) ^ (-σ₂) := by ring
        _ = (A.natAbs : ℝ) ^ (-σ₂) * (z.1.1 : ℝ) ^ (-σ₁ - σ₂) * (z.2.1 : ℝ) ^ (-σ₂) := by
              rw [← Real.rpow_add hm_pos, sub_eq_add_neg]
    rw [hg_eq]
    calc (Nat.card (proj0 ⁻¹' {z}) : ℝ) *
          ((A.natAbs : ℝ) ^ (-σ₂) * (z.1.1 : ℝ) ^ (-σ₁ - σ₂) * (z.2.1 : ℝ) ^ (-σ₂))
        ≤ ((A.natAbs : ℝ) * (z.1.1 : ℝ)) *
            ((A.natAbs : ℝ) ^ (-σ₂) * (z.1.1 : ℝ) ^ (-σ₁ - σ₂) * (z.2.1 : ℝ) ^ (-σ₂)) := by
              gcongr
      _ = ((A.natAbs : ℝ) ^ (1 : ℝ) * (A.natAbs : ℝ) ^ (-σ₂)) *
            ((z.1.1 : ℝ) ^ (1 : ℝ) * (z.1.1 : ℝ) ^ (-σ₁ - σ₂)) * (z.2.1 : ℝ) ^ (-σ₂) := by
              rw [Real.rpow_one, Real.rpow_one]; ring
      _ = (A.natAbs : ℝ) ^ (1 - σ₂) * (z.1.1 : ℝ) ^ (1 - σ₁ - σ₂) * (z.2.1 : ℝ) ^ (-σ₂) := by
            rw [← Real.rpow_add hA_pos, ← Real.rpow_add hm_pos,
              show (1 : ℝ) + -σ₂ = 1 - σ₂ by ring,
              show (1 : ℝ) + (-σ₁ - σ₂) = 1 - σ₁ - σ₂ by ring]
  refine (Equiv.sigmaFiberEquiv proj0).summable_iff.mp ?_
  refine hsigma.congr fun ⟨z, t, ht⟩ ↦ ?_
  have ha : t.1.1.natAbs = z.1.1 := congrArg (fun w : PosNat × PosNat ↦ w.1.1) ht
  have hc : t.1.2.2.natAbs = z.2.1 := congrArg (fun w : PosNat × PosNat ↦ w.2.1) ht
  have hmul : (A * t.1.1 * t.1.2.2 - 0 * t.1.2.1 ^ 2).natAbs = A.natAbs * z.1.1 * z.2.1 := by
    rw [zero_mul, sub_zero, Int.natAbs_mul, Int.natAbs_mul, ha, hc]
  change g z = (t.1.1.natAbs : ℝ) ^ (-σ₁) *
      ((A * t.1.1 * t.1.2.2 - 0 * t.1.2.1 ^ 2).natAbs : ℝ) ^ (-σ₂)
  dsimp only [g]
  rw [ha, hmul]

private lemma summable_zetaIdx_majorant {A B : ℤ} (hA : 0 < A) (hAB : IsCoprime A B)
    {σ₁ σ₂ : ℝ} (hσ₁ : 1 < σ₁) (hσ₂ : 1 < σ₂) :
    Summable (fun t : ZetaIdx A B ↦
      (t.1.1.natAbs : ℝ) ^ (-σ₁) *
        ((A * t.1.1 * t.1.2.2 - B * t.1.2.1 ^ 2).natAbs : ℝ) ^ (-σ₂)) := by
  by_cases hB : B = 0
  · subst hB
    exact summable_zetaIdx_majorant_zero hA hσ₁ hσ₂
  · let g : PosNat × OddSqf → ℝ := fun z ↦ (z.1.1 : ℝ) ^ (-σ₁) * (z.2.1 : ℝ) ^ (-σ₂)
    have hsigma : Summable (fun x : Σ z : PosNat × OddSqf, zetaProj (A := A) (B := B) ⁻¹' {z} ↦
        g x.1) := by
      rw [summable_sigma_of_nonneg (fun x ↦ by dsimp [g]; positivity)]
      refine ⟨fun z ↦ by
          have := finite_zetaProj_fiber (A := A) (B := B) hA z
          exact Summable.of_finite, ?_⟩
      have houter : Summable (fun z : PosNat × OddSqf ↦
          (countQuadCongruence A B z.1.1 z.2.1 : ℝ) * g z) := by
        simpa [g, mul_assoc] using summable_countQuadCongruence_norm_of_ne_zero hA hB hAB hσ₁ hσ₂
      refine houter.congr fun z ↦ ?_
      have := finite_zetaProj_fiber (A := A) (B := B) hA z
      let _ : Fintype (zetaProj (A := A) (B := B) ⁻¹' {z}) := Fintype.ofFinite _
      rw [tsum_fintype]
      dsimp only
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Nat.card_eq_fintype_card, natCard_zetaProj_fiber hA z]
    refine (Equiv.sigmaFiberEquiv (zetaProj (A := A) (B := B))).summable_iff.mp ?_
    refine hsigma.congr fun ⟨z, t, ht⟩ ↦ ?_
    have h1 : t.1.1.natAbs = z.1.1 := congrArg (fun w : PosNat × OddSqf ↦ w.1.1) ht
    have h2 : (A * t.1.1 * t.1.2.2 - B * t.1.2.1 ^ 2).natAbs = z.2.1 :=
      congrArg (fun w : PosNat × OddSqf ↦ w.2.1) ht
    change g z = (t.1.1.natAbs : ℝ) ^ (-σ₁) *
        ((A * t.1.1 * t.1.2.2 - B * t.1.2.1 ^ 2).natAbs : ℝ) ^ (-σ₂)
    dsimp only [g]
    rw [h1, h2]

/-- Norm-summability of the defining series of `zetaTwoVar A B s₁ s₂` on
`1 < s₁.re ∧ 1 < s₂.re` for coprime `A, B` with `0 < A`. -/
theorem zetaTwoVar_norm_summable {A B : ℤ} (hA : 0 < A) (hAB : IsCoprime A B)
    {s₁ s₂ : ℂ} (hs₁ : 1 < s₁.re) (hs₂ : 1 < s₂.re) :
    Summable fun t : { t : ℤ × ℤ × ℤ //
        0 < t.1 ∧ 0 ≤ t.2.1 ∧ t.2.1 < A * t.1 ∧
        0 < A * t.1 * t.2.2 - B * t.2.1 ^ 2 ∧
        Odd (A * t.1 * t.2.2 - B * t.2.1 ^ 2) ∧
        Squarefree (A * t.1 * t.2.2 - B * t.2.1 ^ 2).natAbs } ↦
      ‖((t.1.1 : ℂ) ^ s₁ *
        ((A * t.1.1 * t.1.2.2 - B * t.1.2.1 ^ 2 : ℤ) : ℂ) ^ s₂)⁻¹‖ := by
  refine (summable_zetaIdx_majorant hA hAB hs₁ hs₂).congr fun t ↦ ?_
  exact (norm_zetaTwoVar_term t s₁ s₂).symm

/-- Summability of the defining series of `zetaTwoVar A B s₁ s₂` on
`1 < s₁.re ∧ 1 < s₂.re` for coprime `A, B` with `0 < A`. -/
theorem zetaTwoVar_summable {A B : ℤ} (hA : 0 < A) (hAB : IsCoprime A B)
    {s₁ s₂ : ℂ} (hs₁ : 1 < s₁.re) (hs₂ : 1 < s₂.re) :
    Summable fun t : { t : ℤ × ℤ × ℤ //
        0 < t.1 ∧ 0 ≤ t.2.1 ∧ t.2.1 < A * t.1 ∧
        0 < A * t.1 * t.2.2 - B * t.2.1 ^ 2 ∧
        Odd (A * t.1 * t.2.2 - B * t.2.1 ^ 2) ∧
        Squarefree (A * t.1 * t.2.2 - B * t.2.1 ^ 2).natAbs } ↦
      ((t.1.1 : ℂ) ^ s₁ *
        ((A * t.1.1 * t.1.2.2 - B * t.1.2.1 ^ 2 : ℤ) : ℂ) ^ s₂)⁻¹ :=
  (zetaTwoVar_norm_summable hA hAB hs₁ hs₂).of_norm

/-- Norm-summability of the defining series of `zetaTwoVar A B s₁ s₂` on
`2 < s₁.re ∧ 1 < s₂.re` for any `0 < A` and `B : ℤ`, using the trivial bound
`C_{A, B}(m, n) ≤ m * |A|`. -/
theorem zetaTwoVar_norm_summable_of_two_lt {A : ℤ} (hA : 0 < A) (B : ℤ)
    {s₁ s₂ : ℂ} (hs₁ : 2 < s₁.re) (hs₂ : 1 < s₂.re) :
    Summable fun t : { t : ℤ × ℤ × ℤ //
        0 < t.1 ∧ 0 ≤ t.2.1 ∧ t.2.1 < A * t.1 ∧
        0 < A * t.1 * t.2.2 - B * t.2.1 ^ 2 ∧
        Odd (A * t.1 * t.2.2 - B * t.2.1 ^ 2) ∧
        Squarefree (A * t.1 * t.2.2 - B * t.2.1 ^ 2).natAbs } ↦
      ‖((t.1.1 : ℂ) ^ s₁ *
        ((A * t.1.1 * t.1.2.2 - B * t.1.2.1 ^ 2 : ℤ) : ℂ) ^ s₂)⁻¹‖ := by
  refine (summable_zetaIdx_majorant_of_two_lt hA B hs₁ hs₂).congr fun t ↦ ?_
  exact (norm_zetaTwoVar_term t s₁ s₂).symm

/-- Summability of the defining series of `zetaTwoVar A B s₁ s₂` on
`2 < s₁.re ∧ 1 < s₂.re` for any `0 < A` and `B : ℤ`. -/
theorem zetaTwoVar_summable_of_two_lt {A : ℤ} (hA : 0 < A) (B : ℤ)
    {s₁ s₂ : ℂ} (hs₁ : 2 < s₁.re) (hs₂ : 1 < s₂.re) :
    Summable fun t : { t : ℤ × ℤ × ℤ //
        0 < t.1 ∧ 0 ≤ t.2.1 ∧ t.2.1 < A * t.1 ∧
        0 < A * t.1 * t.2.2 - B * t.2.1 ^ 2 ∧
        Odd (A * t.1 * t.2.2 - B * t.2.1 ^ 2) ∧
        Squarefree (A * t.1 * t.2.2 - B * t.2.1 ^ 2).natAbs } ↦
      ((t.1.1 : ℂ) ^ s₁ *
        ((A * t.1.1 * t.1.2.2 - B * t.1.2.1 ^ 2 : ℤ) : ℂ) ^ s₂)⁻¹ :=
  (zetaTwoVar_norm_summable_of_two_lt hA B hs₁ hs₂).of_norm

/-! ### Congruence series representation -/

private lemma norm_countQuadCongruence_div_eq (A B : ℤ) (m : PosNat) (n : OddSqf)
    (s₁ s₂ : ℂ) :
    ‖(countQuadCongruence A B m.1 n.1 : ℂ) / ((m.1 : ℂ) ^ s₁ * (n.1 : ℂ) ^ s₂)‖ =
      (countQuadCongruence A B m.1 n.1 : ℝ) * (m.1 : ℝ) ^ (-s₁.re) * (n.1 : ℝ) ^ (-s₂.re) := by
  have hm_pos : (0 : ℝ) < (m.1 : ℝ) := by exact_mod_cast m.2
  have hn_pos : (0 : ℝ) < (n.1 : ℝ) := by exact_mod_cast n.2.1
  rw [norm_div, norm_mul, Complex.norm_natCast,
    show ((m.1 : ℂ) ^ s₁) = ((m.1 : ℝ) : ℂ) ^ s₁ from rfl,
    show ((n.1 : ℂ) ^ s₂) = ((n.1 : ℝ) : ℂ) ^ s₂ from rfl,
    Complex.norm_cpow_eq_rpow_re_of_pos hm_pos,
    Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
    div_eq_mul_inv, mul_inv, Real.rpow_neg hm_pos.le, Real.rpow_neg hn_pos.le, mul_assoc]

/-- Absolute summability of the congruence Dirichlet series over `(m, n)` on
`1 < s₁.re ∧ 1 < s₂.re` when `0 < A` and `IsCoprime A B`. -/
theorem summable_norm_countQuadCongruence_div {A B : ℤ} (hA : 0 < A) (hAB : IsCoprime A B)
    {s₁ s₂ : ℂ} (hs₁ : 1 < s₁.re) (hs₂ : 1 < s₂.re) :
    Summable fun p : { m : ℕ // 0 < m } × { n : ℕ // 0 < n ∧ Odd n ∧ Squarefree n } ↦
      ‖(countQuadCongruence A B p.1.1 p.2.1 : ℂ) /
        ((p.1.1 : ℂ) ^ s₁ * (p.2.1 : ℂ) ^ s₂)‖ := by
  simp_rw [norm_countQuadCongruence_div_eq]
  by_cases hB : B = 0
  · subst hB
    have hmaj := summable_zetaIdx_majorant_zero hA hs₁ hs₂
    have hmaj' := (Equiv.sigmaFiberEquiv (zetaProj (A := A) (B := 0))).summable_iff.mpr hmaj
    let g : PosNat × OddSqf → ℝ := fun z ↦ (z.1.1 : ℝ) ^ (-s₁.re) * (z.2.1 : ℝ) ^ (-s₂.re)
    have hsigma : Summable (fun x : Σ z : PosNat × OddSqf,
        zetaProj (A := A) (B := 0) ⁻¹' {z} ↦ g x.1) := by
      refine hmaj'.congr fun ⟨z, t, ht⟩ ↦ ?_
      have h1 : t.1.1.natAbs = z.1.1 := congrArg (fun w : PosNat × OddSqf ↦ w.1.1) ht
      have h2 : (A * t.1.1 * t.1.2.2 - 0 * t.1.2.1 ^ 2).natAbs = z.2.1 :=
        congrArg (fun w : PosNat × OddSqf ↦ w.2.1) ht
      change (t.1.1.natAbs : ℝ) ^ (-s₁.re) *
          ((A * t.1.1 * t.1.2.2 - 0 * t.1.2.1 ^ 2).natAbs : ℝ) ^ (-s₂.re) = g z
      dsimp only [g]
      rw [h1, h2]
    rw [summable_sigma_of_nonneg (fun x ↦ by dsimp [g]; positivity)] at hsigma
    refine hsigma.2.congr fun p ↦ ?_
    have := finite_zetaProj_fiber (B := 0) hA p
    let _ : Fintype (zetaProj (A := A) (B := 0) ⁻¹' {p}) := Fintype.ofFinite _
    rw [tsum_fintype]
    dsimp only
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Nat.card_eq_fintype_card, natCard_zetaProj_fiber hA p]
    dsimp [g]
    ring
  · exact summable_countQuadCongruence_norm_of_ne_zero hA hB hAB hs₁ hs₂

/-- Summability of the congruence Dirichlet series over `(m, n)` on `1 < s₁.re ∧ 1 < s₂.re`
when `0 < A` and `IsCoprime A B`. -/
theorem summable_countQuadCongruence_div {A B : ℤ} (hA : 0 < A) (hAB : IsCoprime A B)
    {s₁ s₂ : ℂ} (hs₁ : 1 < s₁.re) (hs₂ : 1 < s₂.re) :
    Summable fun p : { m : ℕ // 0 < m } × { n : ℕ // 0 < n ∧ Odd n ∧ Squarefree n } ↦
      (countQuadCongruence A B p.1.1 p.2.1 : ℂ) /
        ((p.1.1 : ℂ) ^ s₁ * (p.2.1 : ℂ) ^ s₂) :=
  (summable_norm_countQuadCongruence_div hA hAB hs₁ hs₂).of_norm

/-- Congruence series representation of `zetaTwoVar`: for `0 < A`, `IsCoprime A B`,
`1 < s₁.re`, and `1 < s₂.re`,
`Z_{A, B}(s₁, s₂) = ∑' (m, n), C_{A, B}(m, n) / (m^{s₁} n^{s₂})`. -/
theorem zetaTwoVar_eq_tsum_countQuadCongruence {A B : ℤ} (hA : 0 < A) (hAB : IsCoprime A B)
    {s₁ s₂ : ℂ} (hs₁ : 1 < s₁.re) (hs₂ : 1 < s₂.re) :
    zetaTwoVar A B s₁ s₂ =
      ∑' p : { m : ℕ // 0 < m } × { n : ℕ // 0 < n ∧ Odd n ∧ Squarefree n },
        (countQuadCongruence A B p.1.1 p.2.1 : ℂ) /
          ((p.1.1 : ℂ) ^ s₁ * (p.2.1 : ℂ) ^ s₂) := by
  rw [zetaTwoVar_def]
  have hhas : HasSum
      (fun t : ZetaIdx A B ↦
        ((t.1.1 : ℂ) ^ s₁ * ((A * t.1.1 * t.1.2.2 - B * t.1.2.1 ^ 2 : ℤ) : ℂ) ^ s₂)⁻¹)
      (∑' t : ZetaIdx A B,
        ((t.1.1 : ℂ) ^ s₁ * ((A * t.1.1 * t.1.2.2 - B * t.1.2.1 ^ 2 : ℤ) : ℂ) ^ s₂)⁻¹) :=
    (zetaTwoVar_summable hA hAB hs₁ hs₂).hasSum
  have hfib := (hhas.tsum_fiberwise zetaProj).tsum_eq
  rw [← hfib]
  refine tsum_congr fun p ↦ ?_
  have := finite_zetaProj_fiber (B := B) hA p
  let _ : Fintype (zetaProj (A := A) (B := B) ⁻¹' {p}) := Fintype.ofFinite _
  have hconst : (fun t : zetaProj (A := A) (B := B) ⁻¹' {p} ↦
      ((t.1.1.1 : ℂ) ^ s₁ *
        ((A * t.1.1.1 * t.1.1.2.2 - B * t.1.1.2.1 ^ 2 : ℤ) : ℂ) ^ s₂)⁻¹) =
      fun _ ↦ ((p.1.1 : ℂ) ^ s₁ * (p.2.1 : ℂ) ^ s₂)⁻¹ := by
    ext ⟨t, ht⟩
    have ha : t.1.1 = (p.1.1 : ℤ) := by
      have := congrArg (fun q : PosNat × OddSqf ↦ (q.1.1 : ℤ)) ht
      simpa [zetaProj, Int.natAbs_of_nonneg t.2.1.le] using this
    have hn : A * t.1.1 * t.1.2.2 - B * t.1.2.1 ^ 2 = (p.2.1 : ℤ) := by
      have := congrArg (fun q : PosNat × OddSqf ↦ (q.2.1 : ℤ)) ht
      simpa [zetaProj, Int.natAbs_of_nonneg t.2.2.2.2.1.le] using this
    dsimp only
    rw [hn, ha]
    norm_cast
  rw [hconst, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card, natCard_zetaProj_fiber hA p, div_eq_mul_inv]

/-- Iterated congruence series representation of `zetaTwoVar` (summing over `m` first, then `n`). -/
theorem zetaTwoVar_eq_tsum_tsum_countQuadCongruence {A B : ℤ} (hA : 0 < A)
    (hAB : IsCoprime A B) {s₁ s₂ : ℂ} (hs₁ : 1 < s₁.re) (hs₂ : 1 < s₂.re) :
    zetaTwoVar A B s₁ s₂ =
      ∑' m : { m : ℕ // 0 < m }, ∑' n : { n : ℕ // 0 < n ∧ Odd n ∧ Squarefree n },
        (countQuadCongruence A B m.1 n.1 : ℂ) /
          ((m.1 : ℂ) ^ s₁ * (n.1 : ℂ) ^ s₂) := by
  rw [zetaTwoVar_eq_tsum_countQuadCongruence hA hAB hs₁ hs₂]
  exact (summable_countQuadCongruence_div hA hAB hs₁ hs₂).tsum_prod

/-- Swapped iterated congruence series representation of `zetaTwoVar`
(summing over `n` first, then `m`). -/
theorem zetaTwoVar_eq_tsum_tsum_countQuadCongruence_swap {A B : ℤ} (hA : 0 < A)
    (hAB : IsCoprime A B) {s₁ s₂ : ℂ} (hs₁ : 1 < s₁.re) (hs₂ : 1 < s₂.re) :
    zetaTwoVar A B s₁ s₂ =
      ∑' n : { n : ℕ // 0 < n ∧ Odd n ∧ Squarefree n }, ∑' m : { m : ℕ // 0 < m },
        (countQuadCongruence A B m.1 n.1 : ℂ) /
          ((m.1 : ℂ) ^ s₁ * (n.1 : ℂ) ^ s₂) := by
  rw [zetaTwoVar_eq_tsum_tsum_countQuadCongruence hA hAB hs₁ hs₂]
  have hsum : Summable (Function.uncurry fun (m : PosNat) (n : OddSqf) ↦
      (countQuadCongruence A B m.1 n.1 : ℂ) / ((m.1 : ℂ) ^ s₁ * (n.1 : ℂ) ^ s₂)) :=
    summable_countQuadCongruence_div hA hAB hs₁ hs₂
  exact hsum.tsum_comm.symm

/-! ### Holomorphy on `{ 1 < s₁.re ∧ 1 < s₂.re }` -/

private lemma differentiable_zetaTwoVar_term {A B : ℤ} (t : ZetaIdx A B) :
    Differentiable ℂ (fun p : ℂ × ℂ ↦
      ((t.1.1 : ℂ) ^ p.1 * ((A * t.1.1 * t.1.2.2 - B * t.1.2.1 ^ 2 : ℤ) : ℂ) ^ p.2)⁻¹) := by
  have ha_ne : (t.1.1 : ℂ) ≠ 0 := Int.cast_ne_zero.mpr t.2.1.ne'
  have hn_ne : ((A * t.1.1 * t.1.2.2 - B * t.1.2.1 ^ 2 : ℤ) : ℂ) ≠ 0 :=
    Int.cast_ne_zero.mpr t.2.2.2.2.1.ne'
  have h1 : Differentiable ℂ (fun p : ℂ × ℂ ↦ (t.1.1 : ℂ) ^ p.1) :=
    differentiable_fst.const_cpow (Or.inl ha_ne)
  have h2 : Differentiable ℂ (fun p : ℂ × ℂ ↦
      ((A * t.1.1 * t.1.2.2 - B * t.1.2.1 ^ 2 : ℤ) : ℂ) ^ p.2) :=
    differentiable_snd.const_cpow (Or.inl hn_ne)
  refine (h1.mul h2).inv fun p ↦ ?_
  exact mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl ha_ne))
    (Complex.cpow_ne_zero_iff.mpr (Or.inl hn_ne))

/-- Joint analyticity of `(s₁, s₂) ↦ Z_{A, B}(s₁, s₂)` on the product half-plane
`{ p : ℂ × ℂ | 1 < p.1.re ∧ 1 < p.2.re }` when `0 < A` and `IsCoprime A B`. -/
theorem analyticOnNhd_zetaTwoVar {A B : ℤ} (hA : 0 < A) (hAB : IsCoprime A B) :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦ zetaTwoVar A B p.1 p.2)
      { p : ℂ × ℂ | 1 < p.1.re ∧ 1 < p.2.re } := by
  intro p₀ hp₀
  let σ₁ : ℝ := (1 + p₀.1.re) / 2
  let σ₂ : ℝ := (1 + p₀.2.re) / 2
  have hσ₁ : 1 < σ₁ := by dsimp [σ₁]; linarith [hp₀.1]
  have hσ₂ : 1 < σ₂ := by dsimp [σ₂]; linarith [hp₀.2]
  have hp₁ : σ₁ < p₀.1.re := by dsimp [σ₁]; linarith [hp₀.1]
  have hp₂ : σ₂ < p₀.2.re := by dsimp [σ₂]; linarith [hp₀.2]
  let V : Set (ℂ × ℂ) := { p : ℂ × ℂ | σ₁ < p.1.re ∧ σ₂ < p.2.re }
  have hV_open : IsOpen V :=
    (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_fst)).inter
      (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_snd))
  have hp₀V : p₀ ∈ V := ⟨hp₁, hp₂⟩
  let term : ZetaIdx A B → ℂ × ℂ → ℂ := fun t p ↦
    ((t.1.1 : ℂ) ^ p.1 * ((A * t.1.1 * t.1.2.2 - B * t.1.2.1 ^ 2 : ℤ) : ℂ) ^ p.2)⁻¹
  let u : ZetaIdx A B → ℝ := fun t ↦
    (t.1.1.natAbs : ℝ) ^ (-σ₁) *
      ((A * t.1.1 * t.1.2.2 - B * t.1.2.1 ^ 2).natAbs : ℝ) ^ (-σ₂)
  have hu : Summable u := summable_zetaIdx_majorant hA hAB hσ₁ hσ₂
  have hbound : ∀ (t : ZetaIdx A B) (p : ℂ × ℂ), p ∈ V → ‖term t p‖ ≤ u t := fun t p hp ↦
    norm_zetaTwoVar_term_le t hp.1.le hp.2.le
  have hunif : TendstoUniformlyOn
      (fun (s : Finset (ZetaIdx A B)) (p : ℂ × ℂ) ↦ ∑ t ∈ s, term t p)
      (fun p : ℂ × ℂ ↦ ∑' t : ZetaIdx A B, term t p) atTop V :=
    tendstoUniformlyOn_tsum hu hbound
  have hdiff_fin : ∀ s : Finset (ZetaIdx A B),
      DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ ∑ t ∈ s, term t p) V := fun s ↦
    (Differentiable.fun_sum fun t _ ↦ differentiable_zetaTwoVar_term t).differentiableOn
  have hdiff : DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ zetaTwoVar A B p.1 p.2) V := by
    simpa only [zetaTwoVar_def] using
      hunif.differentiableOn (Filter.Eventually.of_forall hdiff_fin) hV_open
  exact (hdiff.analyticOnNhd_of_finiteDimensional hV_open) p₀ hp₀V

/-- Joint complex differentiability of `(s₁, s₂) ↦ Z_{A, B}(s₁, s₂)` on
`{ p : ℂ × ℂ | 1 < p.1.re ∧ 1 < p.2.re }` when `0 < A` and `IsCoprime A B`. -/
theorem differentiableOn_zetaTwoVar {A B : ℤ} (hA : 0 < A) (hAB : IsCoprime A B) :
    DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ zetaTwoVar A B p.1 p.2)
      { p : ℂ × ℂ | 1 < p.1.re ∧ 1 < p.2.re } :=
  (analyticOnNhd_zetaTwoVar hA hAB).differentiableOn

/-! ### Divisor reduction `δ ∣ B` -/

/-- Corrected divisor reduction of `zetaTwoVar`: for `0 < A`, `B ≠ 0`, `IsCoprime A B`,
`1 < s₁.re`, and `1 < s₂.re`,
`Z_{A, B}(s₁, s₂) = ∑ δ ∈ B.natAbs.divisors, if Odd δ ∧ Squarefree δ then δ^{1 - s₁ - s₂} * ...`.
Compared with the raw source formula, this keeps the required odd square-free condition on `δ` and
coprimality `Nat.Coprime n δ`. -/
theorem zetaTwoVar_eq_sum_divisors {A B : ℤ} (hA : 0 < A) (hB : B ≠ 0)
    (hAB : IsCoprime A B) {s₁ s₂ : ℂ} (hs₁ : 1 < s₁.re) (hs₂ : 1 < s₂.re) :
    zetaTwoVar A B s₁ s₂ =
      ∑ δ ∈ B.natAbs.divisors,
        if Odd δ ∧ Squarefree δ then
          (δ : ℂ) ^ (1 - s₁ - s₂) *
            ∑' p : { m : ℕ // 0 < m ∧ Nat.Coprime m (B / (δ : ℤ)).natAbs } ×
                { n : ℕ // 0 < n ∧ Odd n ∧ Squarefree n ∧ Nat.Coprime n δ },
              (countQuadCongruence A (B / (δ : ℤ)) p.1.1 p.2.1 : ℂ) /
                ((p.1.1 : ℂ) ^ s₁ * (p.2.1 : ℂ) ^ s₂)
        else 0 := by
  classical
  rw [zetaTwoVar_eq_tsum_countQuadCongruence hA hAB hs₁ hs₂]
  let term : PosNat × OddSqf → ℂ := fun p ↦
    (countQuadCongruence A B p.1.1 p.2.1 : ℂ) / ((p.1.1 : ℂ) ^ s₁ * (p.2.1 : ℂ) ^ s₂)
  let δMap : PosNat × OddSqf → B.natAbs.divisors := fun p ↦
    ⟨Nat.gcd B.natAbs p.1.1,
      Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left B.natAbs p.1.1, Int.natAbs_ne_zero.mpr hB⟩⟩
  have hhas : HasSum term (∑' p : PosNat × OddSqf, term p) :=
    (summable_countQuadCongruence_div hA hAB hs₁ hs₂).hasSum
  have hfib := (hhas.tsum_fiberwise δMap).tsum_eq
  rw [← hfib, tsum_fintype, ← Finset.sum_coe_sort B.natAbs.divisors]
  refine Finset.sum_congr rfl fun ⟨δ, hδ⟩ _ ↦ ?_
  have hδ_dvd_nat : δ ∣ B.natAbs := (Nat.mem_divisors.mp hδ).1
  have hδ_pos : 0 < δ := Nat.pos_of_mem_divisors hδ
  have hδ_dvd_int : (δ : ℤ) ∣ B := Int.natCast_dvd.mpr hδ_dvd_nat
  have hB_nat_eq : B.natAbs = δ * (B / (δ : ℤ)).natAbs := by
    have h1 : B = (δ : ℤ) * (B / (δ : ℤ)) := (Int.mul_ediv_cancel' hδ_dvd_int).symm
    have h2 := congrArg Int.natAbs h1
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using h2
  have hB'_nat : (B / (δ : ℤ)).natAbs = B.natAbs / δ := by
    rw [hB_nat_eq, Nat.mul_div_cancel_left _ hδ_pos]
  split_ifs with hδ_cond
  · rcases hδ_cond with ⟨hδ_odd, hδ_sq⟩
    let Fiber := δMap ⁻¹' {⟨δ, hδ⟩}
    let SubFiber := { p : Fiber // δ ∣ p.1.2.1 }
    have hsupp : Function.support (fun p : Fiber ↦ term p.1) ⊆ { p : Fiber | δ ∣ p.1.2.1 } := by
      intro ⟨⟨m, n⟩, hmn⟩ hne
      by_contra hndvd
      apply hne
      have hgcd : Nat.gcd B.natAbs m.1 = δ :=
        congrArg Subtype.val (Set.mem_singleton_iff.mp hmn)
      have hndvd' : ¬ Nat.gcd B.natAbs m.1 ∣ n.1 := by rwa [hgcd]
      simp [term, countQuadCongruence_eq_zero_of_not_dvd hndvd']
    have hsub_eq : ∑' p : Fiber, term p.1 = ∑' q : SubFiber, term q.1.1 :=
      (tsum_subtype_eq_of_support_subset hsupp).symm
    change (∑' p : Fiber, term p.1) = _
    rw [hsub_eq]
    let M' := { m : ℕ // 0 < m ∧ Nat.Coprime m (B / (δ : ℤ)).natAbs }
    let N' := { n : ℕ // 0 < n ∧ Odd n ∧ Squarefree n ∧ Nat.Coprime n δ }
    let e : SubFiber ≃ M' × N' :=
      { toFun := fun ⟨⟨⟨m, n⟩, hmn⟩, hdvd_n⟩ ↦
          have hgcd : Nat.gcd B.natAbs m.1 = δ :=
            congrArg Subtype.val (Set.mem_singleton_iff.mp hmn)
          have hdvd_m : δ ∣ m.1 := hgcd ▸ Nat.gcd_dvd_right B.natAbs m.1
          have hm'_pos : 0 < m.1 / δ := Nat.div_pos (Nat.le_of_dvd m.2 hdvd_m) hδ_pos
          have hcop_m : Nat.Coprime (m.1 / δ) (B / (δ : ℤ)).natAbs := by
            rw [hB'_nat, ← hgcd]
            exact (Nat.coprime_div_gcd_div_gcd (hgcd.symm ▸ hδ_pos)).symm
          have hn'_pos : 0 < n.1 / δ := Nat.div_pos (Nat.le_of_dvd n.2.1 hdvd_n) hδ_pos
          have hn_eq : δ * (n.1 / δ) = n.1 := Nat.mul_div_cancel' hdvd_n
          have hn'_odd : Odd (n.1 / δ) := by
            have h := n.2.2.1
            rw [← hn_eq, Nat.odd_mul] at h
            exact h.2
          have hn'_sq : Squarefree (n.1 / δ) := by
            have h := n.2.2.2
            rw [← hn_eq, Nat.squarefree_mul_iff] at h
            exact h.2.2
          have hcop_n : Nat.Coprime (n.1 / δ) δ := by
            have h := n.2.2.2
            rw [← hn_eq, Nat.squarefree_mul_iff] at h
            exact h.1.symm
          (⟨m.1 / δ, hm'_pos, hcop_m⟩, ⟨n.1 / δ, hn'_pos, hn'_odd, hn'_sq, hcop_n⟩)
        invFun := fun ⟨m', n'⟩ ↦
          have hm_pos : 0 < δ * m'.1 := Nat.mul_pos hδ_pos m'.2.1
          have hn_pos : 0 < δ * n'.1 := Nat.mul_pos hδ_pos n'.2.1
          have hn_odd : Odd (δ * n'.1) := hδ_odd.mul n'.2.2.1
          have hn_sq : Squarefree (δ * n'.1) :=
            Nat.squarefree_mul_iff.mpr ⟨n'.2.2.2.2.symm, hδ_sq, n'.2.2.2.1⟩
          have hgcd : Nat.gcd B.natAbs (δ * m'.1) = δ := by
            rw [hB_nat_eq, Nat.gcd_mul_left, m'.2.2.symm.gcd_eq_one, mul_one]
          ⟨⟨(⟨δ * m'.1, hm_pos⟩, ⟨δ * n'.1, hn_pos, hn_odd, hn_sq⟩), Subtype.ext hgcd⟩,
            dvd_mul_right δ n'.1⟩
        left_inv := fun ⟨⟨⟨m, n⟩, hmn⟩, hdvd_n⟩ ↦ by
          have hgcd : Nat.gcd B.natAbs m.1 = δ :=
            congrArg Subtype.val (Set.mem_singleton_iff.mp hmn)
          have hdvd_m : δ ∣ m.1 := hgcd ▸ Nat.gcd_dvd_right B.natAbs m.1
          apply Subtype.ext; apply Subtype.ext
          exact Prod.ext (Subtype.ext (Nat.mul_div_cancel' hdvd_m))
            (Subtype.ext (Nat.mul_div_cancel' hdvd_n))
        right_inv := fun ⟨m', n'⟩ ↦
          Prod.ext (Subtype.ext (Nat.mul_div_cancel_left m'.1 hδ_pos))
            (Subtype.ext (Nat.mul_div_cancel_left n'.1 hδ_pos)) }
    rw [← e.symm.tsum_eq (fun q : SubFiber ↦ term q.1.1)]
    have hterm_eq : ∀ p : M' × N',
        term (e.symm p).1.1 =
          (δ : ℂ) ^ (1 - s₁ - s₂) *
            ((countQuadCongruence A (B / (δ : ℤ)) p.1.1 p.2.1 : ℂ) /
              ((p.1.1 : ℂ) ^ s₁ * (p.2.1 : ℂ) ^ s₂)) := by
      rintro ⟨m', n'⟩
      have he_m : (e.symm (m', n')).1.1.1.1 = δ * m'.1 := rfl
      have he_n : (e.symm (m', n')).1.1.2.1 = δ * n'.1 := rfl
      have hm_pos : 0 < δ * m'.1 := Nat.mul_pos hδ_pos m'.2.1
      have hgcd : Nat.gcd B.natAbs (δ * m'.1) = δ := by
        rw [hB_nat_eq, Nat.gcd_mul_left, m'.2.2.symm.gcd_eq_one, mul_one]
      have hcong := countQuadCongruence_eq_mul_of_dvd (B := B) (m := δ * m'.1) (n := δ * n'.1)
        hA hm_pos (by rw [hgcd]; exact dvd_mul_right δ n'.1)
      rw [hgcd, Nat.mul_div_cancel_left _ hδ_pos, Nat.mul_div_cancel_left _ hδ_pos] at hcong
      dsimp only [term]
      rw [he_m, he_n, hcong]
      have hδ_ne : (δ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hδ_pos.ne'
      have hcpow_m : ((δ * m'.1 : ℕ) : ℂ) ^ s₁ = (δ : ℂ) ^ s₁ * (m'.1 : ℂ) ^ s₁ := by
        push_cast
        exact Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg δ) (Nat.cast_nonneg m'.1) s₁
      have hcpow_n : ((δ * n'.1 : ℕ) : ℂ) ^ s₂ = (δ : ℂ) ^ s₂ * (n'.1 : ℂ) ^ s₂ := by
        push_cast
        exact Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg δ) (Nat.cast_nonneg n'.1) s₂
      have hpow_pref : (δ : ℂ) ^ (1 - s₁ - s₂) =
          (δ : ℂ) / ((δ : ℂ) ^ s₁ * (δ : ℂ) ^ s₂) := by
        rw [sub_sub, Complex.cpow_sub _ _ hδ_ne, Complex.cpow_one,
          Complex.cpow_add _ _ hδ_ne]
      rw [Nat.cast_mul, hcpow_m, hcpow_n, hpow_pref]
      ring
    rw [tsum_congr hterm_eq, tsum_mul_left]
  · have hzero : ∀ p : δMap ⁻¹' {⟨δ, hδ⟩}, term p.1 = 0 := fun ⟨⟨m, n⟩, hmn⟩ ↦ by
      have hgcd : Nat.gcd B.natAbs m.1 = δ :=
        congrArg Subtype.val (Set.mem_singleton_iff.mp hmn)
      have hndvd : ¬ Nat.gcd B.natAbs m.1 ∣ n.1 := by
        rw [hgcd]
        intro hdvd_n
        apply hδ_cond
        refine ⟨?_, n.2.2.2.squarefree_of_dvd hdvd_n⟩
        obtain ⟨k, hk⟩ := hdvd_n
        have h := n.2.2.1
        rw [hk, Nat.odd_mul] at h
        exact h.1
      simp [term, countQuadCongruence_eq_zero_of_not_dvd hndvd]
    simp [hzero]

/-! ### Link to `zetaBinaryForm` for even degree `d = 2k` -/

private abbrev EvenBinaryIdx (k : ℕ) :=
  { t : ℤ × ℤ × ℤ //
    0 < t.1 ∧ 0 ≤ t.2.1 ∧ t.2.1 < ((2 * k : ℕ) : ℤ) * t.1 ∧
    0 < 2 * ((2 * k : ℕ) : ℤ) * t.1 * t.2.2 - (((2 * k : ℕ) : ℤ) - 1) * t.2.1 ^ 2 ∧
    Odd (2 * ((2 * k : ℕ) : ℤ) * t.1 * t.2.2 - (((2 * k : ℕ) : ℤ) - 1) * t.2.1 ^ 2) ∧
    Squarefree
      (2 * ((2 * k : ℕ) : ℤ) * t.1 * t.2.2 - (((2 * k : ℕ) : ℤ) - 1) * t.2.1 ^ 2).natAbs }

private lemma evenBinaryMul_eq (k : ℕ) (a : ℤ) :
    ((2 * k : ℕ) : ℤ) * a = 2 * (k : ℤ) * a := by
  push_cast
  ring

private lemma evenBinaryQuad_eq (k : ℕ) (a b c : ℤ) :
    2 * ((2 * k : ℕ) : ℤ) * a * c - (((2 * k : ℕ) : ℤ) - 1) * b ^ 2 =
      (4 * (k : ℤ)) * a * c - (2 * (k : ℤ) - 1) * b ^ 2 := by
  push_cast
  ring

private lemma odd_b_of_quad_odd (A B : ℤ) (hA : Even A) {a b c : ℤ}
    (hodd : Odd (A * a * c - B * b ^ 2)) : Odd b := by
  by_contra hb_not
  rw [Int.not_odd_iff_even] at hb_not
  obtain ⟨r, hr⟩ := even_iff_exists_two_mul.mp hb_not
  obtain ⟨q, hq⟩ := even_iff_exists_two_mul.mp hA
  have heven : Even (A * a * c - B * b ^ 2) := by
    refine ⟨q * a * c - B * 2 * r ^ 2, ?_⟩
    rw [hq, hr]
    ring
  exact (Int.not_odd_iff_even.mpr heven) hodd

private def evenBinaryToFun (k : ℕ) :
    ZetaIdx (4 * (k : ℤ)) (2 * (k : ℤ) - 1) → EvenBinaryIdx k ⊕ EvenBinaryIdx k :=
  fun ⟨(a, b, c), ha, hb0, _, hpos, hodd, hsq⟩ ↦
    if hb2 : b < 2 * (k : ℤ) * a then
      Sum.inl ⟨(a, b, c), ha, hb0, by rw [evenBinaryMul_eq]; exact hb2,
        by rw [evenBinaryQuad_eq]; exact hpos,
        by rw [evenBinaryQuad_eq]; exact hodd,
        by rw [evenBinaryQuad_eq]; exact hsq⟩
    else
      have hquad : 2 * ((2 * k : ℕ) : ℤ) * a *
            (c - (2 * (k : ℤ) - 1) * (2 * b - 4 * (k : ℤ) * a)) -
          (((2 * k : ℕ) : ℤ) - 1) * (4 * (k : ℤ) * a - b) ^ 2 =
          (4 * (k : ℤ)) * a * c - (2 * (k : ℤ) - 1) * b ^ 2 := by
        rw [evenBinaryQuad_eq]
        ring
      have hb_odd : Odd b := odd_b_of_quad_odd (4 * (k : ℤ)) (2 * (k : ℤ) - 1)
        ⟨2 * (k : ℤ), by ring⟩ hodd
      have hb_ne : b ≠ 2 * (k : ℤ) * a := by
        intro heq
        have hev : Even b := ⟨(k : ℤ) * a, by rw [heq]; ring⟩
        exact (Int.not_odd_iff_even.mpr hev) hb_odd
      have hb_gt : 2 * (k : ℤ) * a < b := lt_of_le_of_ne (le_of_not_gt hb2) hb_ne.symm
      Sum.inr ⟨(a, 4 * (k : ℤ) * a - b, c - (2 * (k : ℤ) - 1) * (2 * b - 4 * (k : ℤ) * a)),
        ha, by linarith,
        by rw [evenBinaryMul_eq]; linarith,
        by rw [hquad]; exact hpos,
        by rw [hquad]; exact hodd,
        by rw [hquad]; exact hsq⟩

private def evenBinaryInvFun (k : ℕ) :
    EvenBinaryIdx k ⊕ EvenBinaryIdx k → ZetaIdx (4 * (k : ℤ)) (2 * (k : ℤ) - 1) :=
  Sum.elim
    (fun ⟨(a, b, c), ha, hb0, hb2, hpos, hodd, hsq⟩ ↦
      have hb2' : b < 2 * (k : ℤ) * a := by rwa [evenBinaryMul_eq] at hb2
      have h2ka_pos : 0 < 2 * (k : ℤ) * a := by linarith
      ⟨(a, b, c), ha, hb0, by linarith,
        by rw [← evenBinaryQuad_eq]; exact hpos,
        by rw [← evenBinaryQuad_eq]; exact hodd,
        by rw [← evenBinaryQuad_eq]; exact hsq⟩)
    (fun ⟨(a, b, c), ha, hb0, hb2, hpos, hodd, hsq⟩ ↦
      have hodd' : Odd ((4 * (k : ℤ)) * a * c - (2 * (k : ℤ) - 1) * b ^ 2) := by
        rw [← evenBinaryQuad_eq]; exact hodd
      have hb_odd : Odd b := odd_b_of_quad_odd (4 * (k : ℤ)) (2 * (k : ℤ) - 1)
        ⟨2 * (k : ℤ), by ring⟩ hodd'
      have hb_ne0 : b ≠ 0 := by
        intro h0
        rw [h0] at hb_odd
        exact (by decide : ¬ Odd (0 : ℤ)) hb_odd
      have hb_pos : 0 < b := lt_of_le_of_ne hb0 hb_ne0.symm
      have hb2' : b < 2 * (k : ℤ) * a := by rwa [evenBinaryMul_eq] at hb2
      have hquad : (4 * (k : ℤ)) * a *
            (c + (2 * (k : ℤ) - 1) * (4 * (k : ℤ) * a - 2 * b)) -
          (2 * (k : ℤ) - 1) * (4 * (k : ℤ) * a - b) ^ 2 =
          2 * ((2 * k : ℕ) : ℤ) * a * c - (((2 * k : ℕ) : ℤ) - 1) * b ^ 2 := by
        rw [evenBinaryQuad_eq]
        ring
      ⟨(a, 4 * (k : ℤ) * a - b, c + (2 * (k : ℤ) - 1) * (4 * (k : ℤ) * a - 2 * b)),
        ha, by linarith, by linarith,
        by rw [hquad]; exact hpos,
        by rw [hquad]; exact hodd,
        by rw [hquad]; exact hsq⟩)

private lemma evenBinaryLeftInv (k : ℕ) :
    Function.LeftInverse (evenBinaryInvFun k) (evenBinaryToFun k) := by
  rintro ⟨⟨a, b, c⟩, ha, hb0, hb4, hpos, hodd, hsq⟩
  dsimp only [evenBinaryToFun]
  split_ifs with hb2
  · rfl
  · dsimp only [evenBinaryInvFun, Sum.elim_inr]
    apply Subtype.ext
    dsimp only
    refine Prod.ext rfl (Prod.ext ?_ ?_) <;> ring

private lemma evenBinaryRightInv (k : ℕ) :
    Function.RightInverse (evenBinaryInvFun k) (evenBinaryToFun k) := by
  rintro (⟨⟨a, b, c⟩, ha, hb0, hb2, hpos, hodd, hsq⟩ |
      ⟨⟨a, b, c⟩, ha, hb0, hb2, hpos, hodd, hsq⟩)
  · have hb2' : b < 2 * (k : ℤ) * a := by rwa [evenBinaryMul_eq] at hb2
    dsimp only [evenBinaryInvFun, Sum.elim_inl, evenBinaryToFun]
    rw [dite_eq_left hb2']
  · have hb2' : b < 2 * (k : ℤ) * a := by rwa [evenBinaryMul_eq] at hb2
    have hnot : ¬ (4 * (k : ℤ) * a - b < 2 * (k : ℤ) * a) := by linarith
    dsimp only [evenBinaryInvFun, Sum.elim_inr, evenBinaryToFun]
    rw [dite_eq_right hnot]
    congr 1
    apply Subtype.ext
    dsimp only
    refine Prod.ext rfl (Prod.ext ?_ ?_) <;> ring

private def evenBinaryIdxEquiv (k : ℕ) :
    ZetaIdx (4 * (k : ℤ)) (2 * (k : ℤ) - 1) ≃ EvenBinaryIdx k ⊕ EvenBinaryIdx k :=
  { toFun := evenBinaryToFun k
    invFun := evenBinaryInvFun k
    left_inv := evenBinaryLeftInv k
    right_inv := evenBinaryRightInv k }

private lemma evenBinaryIdxEquiv_symm_inl_val (k : ℕ) (x : EvenBinaryIdx k) :
    ((evenBinaryIdxEquiv k).symm (Sum.inl x)).1 = x.1 := by
  rcases x with ⟨⟨a, b, c⟩, _⟩
  rfl

private lemma evenBinaryIdxEquiv_symm_inr_val (k : ℕ) (x : EvenBinaryIdx k) :
    ((evenBinaryIdxEquiv k).symm (Sum.inr x)).1 =
      (x.1.1, 4 * (k : ℤ) * x.1.1 - x.1.2.1,
        x.1.2.2 + (2 * (k : ℤ) - 1) * (4 * (k : ℤ) * x.1.1 - 2 * x.1.2.1)) := by
  rcases x with ⟨⟨a, b, c⟩, _⟩
  rfl

private lemma tsum_sum_elim_self {α : Type*} (g : α → ℂ) :
    (∑' y : α ⊕ α, Sum.elim g g y) = 2 * ∑' x : α, g x := by
  by_cases hg : Summable g
  · have h1 : Summable (Sum.elim g g ∘ Sum.inl) := hg
    have h2 : Summable (Sum.elim g g ∘ Sum.inr) := hg
    rw [h1.tsum_sum h2]
    simp only [Sum.elim_inl, Sum.elim_inr]
    ring
  · have hnsum : ¬ Summable (Sum.elim g g) := fun h ↦
      hg (h.comp_injective Sum.inl_injective)
    rw [tsum_eq_zero_of_not_summable hg, tsum_eq_zero_of_not_summable hnsum, mul_zero]

/-- Coprimality of `4 * k` and `2 * k - 1` for every `k : ℕ`. -/
theorem isCoprime_four_mul_two_mul_sub_one (k : ℕ) :
    IsCoprime (4 * (k : ℤ)) (2 * (k : ℤ) - 1) :=
  ⟨(k : ℤ), -(2 * (k : ℤ) + 1), by ring⟩

/-- Exact relation between the even-degree binary form zeta function `Z_{2k}(s₁, s₂)` and
`Z_{4k, 2k - 1}(s₁, s₂)`: `Z_{2k}(s₁, s₂) = (1 / 2) * Z_{4k, 2k - 1}(s₁, s₂)`. -/
theorem zetaBinaryForm_even_eq (k : ℕ) (s₁ s₂ : ℂ) :
    zetaBinaryForm (2 * k) s₁ s₂ =
      (1 / 2 : ℂ) * zetaTwoVar (4 * (k : ℤ)) (2 * (k : ℤ) - 1) s₁ s₂ := by
  rw [zetaBinaryForm_def, zetaTwoVar_def]
  let e := evenBinaryIdxEquiv k
  let f_two : ZetaIdx (4 * (k : ℤ)) (2 * (k : ℤ) - 1) → ℂ := fun t ↦
    ((t.1.1 : ℂ) ^ s₁ *
      (((4 * (k : ℤ)) * t.1.1 * t.1.2.2 - (2 * (k : ℤ) - 1) * t.1.2.1 ^ 2 : ℤ) : ℂ) ^ s₂)⁻¹
  let f_even : EvenBinaryIdx k → ℂ := fun t ↦
    ((t.1.1 : ℂ) ^ s₁ *
      ((2 * ((2 * k : ℕ) : ℤ) * t.1.1 * t.1.2.2 -
        (((2 * k : ℕ) : ℤ) - 1) * t.1.2.1 ^ 2 : ℤ) : ℂ) ^ s₂)⁻¹
  have hcomp : (fun y : EvenBinaryIdx k ⊕ EvenBinaryIdx k ↦ f_two (e.symm y)) =
      Sum.elim f_even f_even := by
    ext y
    rcases y with x | x
    · dsimp only [f_two, f_even, e, Sum.elim_inl]
      rw [evenBinaryIdxEquiv_symm_inl_val, evenBinaryQuad_eq]
    · dsimp only [f_two, f_even, e, Sum.elim_inr]
      rw [evenBinaryIdxEquiv_symm_inr_val]
      have hquad : 4 * (k : ℤ) * x.1.1 *
            (x.1.2.2 + (2 * (k : ℤ) - 1) * (4 * (k : ℤ) * x.1.1 - 2 * x.1.2.1)) -
          (2 * (k : ℤ) - 1) * (4 * (k : ℤ) * x.1.1 - x.1.2.1) ^ 2 =
          2 * ((2 * k : ℕ) : ℤ) * x.1.1 * x.1.2.2 -
            (((2 * k : ℕ) : ℤ) - 1) * x.1.2.1 ^ 2 := by
        rw [evenBinaryQuad_eq]; ring
      rw [hquad]
  change (∑' x : EvenBinaryIdx k, f_even x) = (1 / 2 : ℂ) * ∑' t, f_two t
  rw [← e.symm.tsum_eq, hcomp, tsum_sum_elim_self]
  ring

/-- Summability of `zetaBinaryForm (2 * k) s₁ s₂` on `{ 1 < s₁.re ∧ 1 < s₂.re }` for `0 < k`. -/
theorem zetaBinaryForm_even_summable {k : ℕ} (hk : 0 < k) {s₁ s₂ : ℂ}
    (hs₁ : 1 < s₁.re) (hs₂ : 1 < s₂.re) :
    Summable fun t : { t : ℤ × ℤ × ℤ //
        0 < t.1 ∧ 0 ≤ t.2.1 ∧ t.2.1 < ((2 * k : ℕ) : ℤ) * t.1 ∧
        0 < 2 * ((2 * k : ℕ) : ℤ) * t.1 * t.2.2 - (((2 * k : ℕ) : ℤ) - 1) * t.2.1 ^ 2 ∧
        Odd (2 * ((2 * k : ℕ) : ℤ) * t.1 * t.2.2 - (((2 * k : ℕ) : ℤ) - 1) * t.2.1 ^ 2) ∧
        Squarefree
          (2 * ((2 * k : ℕ) : ℤ) * t.1 * t.2.2 -
            (((2 * k : ℕ) : ℤ) - 1) * t.2.1 ^ 2).natAbs } ↦
      ((t.1.1 : ℂ) ^ s₁ *
        ((2 * ((2 * k : ℕ) : ℤ) * t.1.1 * t.1.2.2 -
          (((2 * k : ℕ) : ℤ) - 1) * t.1.2.1 ^ 2 : ℤ) : ℂ) ^ s₂)⁻¹ := by
  have hA : (0 : ℤ) < 4 * (k : ℤ) := by positivity
  have hsum := zetaTwoVar_summable hA (isCoprime_four_mul_two_mul_sub_one k) hs₁ hs₂
  let e := evenBinaryIdxEquiv k
  have hsum' := (e.symm.summable_iff.mpr hsum).comp_injective Sum.inl_injective
  refine hsum'.congr fun x ↦ ?_
  dsimp only [Function.comp_def, e]
  rw [evenBinaryIdxEquiv_symm_inl_val, evenBinaryQuad_eq]

/-- Joint complex analyticity of `(s₁, s₂) ↦ Z_{2k}(s₁, s₂)` on
`{ p : ℂ × ℂ | 1 < p.1.re ∧ 1 < p.2.re }` for `0 < k`. -/
theorem analyticOnNhd_zetaBinaryForm_even {k : ℕ} (hk : 0 < k) :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦ zetaBinaryForm (2 * k) p.1 p.2)
      { p : ℂ × ℂ | 1 < p.1.re ∧ 1 < p.2.re } := by
  have hA : (0 : ℤ) < 4 * (k : ℤ) := by positivity
  have han : AnalyticOnNhd ℂ
      (fun p : ℂ × ℂ ↦ (1 / 2 : ℂ) * zetaTwoVar (4 * (k : ℤ)) (2 * (k : ℤ) - 1) p.1 p.2)
      { p : ℂ × ℂ | 1 < p.1.re ∧ 1 < p.2.re } := fun p hp ↦
    analyticAt_const.mul (analyticOnNhd_zetaTwoVar hA (isCoprime_four_mul_two_mul_sub_one k) p hp)
  exact fun p hp ↦ (han p hp).congr
    (Filter.Eventually.of_forall fun q ↦ (zetaBinaryForm_even_eq k q.1 q.2).symm)

/-! ### Non-vacuity and Section 2 erratum witnesses -/

/-- Non-vanishing sanity check: `Z_{1, 1}(2, 2)` has strictly positive real part (since every
summand at real `(2, 2)` is positive and `(a, b, c) = (1, 0, 1)` belongs to the index set). -/
theorem zetaTwoVar_one_one_two_two_re_pos :
    0 < (zetaTwoVar 1 1 2 2).re := by
  have hsum := zetaTwoVar_summable (A := 1) (B := 1) one_pos isCoprime_one_left
    (s₁ := 2) (s₂ := 2) (by norm_num) (by norm_num)
  rw [zetaTwoVar_def, Complex.re_tsum hsum]
  have hterm_eq : ∀ t : ZetaIdx 1 1,
      (((t.1.1 : ℂ) ^ (2 : ℂ) *
        ((1 * t.1.1 * t.1.2.2 - 1 * t.1.2.1 ^ 2 : ℤ) : ℂ) ^ (2 : ℂ))⁻¹).re =
        ((t.1.1 : ℝ) ^ 2 * ((1 * t.1.1 * t.1.2.2 - 1 * t.1.2.1 ^ 2 : ℤ) : ℝ) ^ 2)⁻¹ := by
    intro t
    have hval : ((t.1.1 : ℂ) ^ (2 : ℂ) *
        ((1 * t.1.1 * t.1.2.2 - 1 * t.1.2.1 ^ 2 : ℤ) : ℂ) ^ (2 : ℂ))⁻¹ =
        ((((t.1.1 : ℝ) ^ 2 *
          ((1 * t.1.1 * t.1.2.2 - 1 * t.1.2.1 ^ 2 : ℤ) : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) := by
      push_cast
      rw [Complex.cpow_two, Complex.cpow_two]
    rw [hval, Complex.ofReal_re]
  have hsum_re : Summable fun t : ZetaIdx 1 1 ↦
      (((t.1.1 : ℂ) ^ (2 : ℂ) *
        ((1 * t.1.1 * t.1.2.2 - 1 * t.1.2.1 ^ 2 : ℤ) : ℂ) ^ (2 : ℂ))⁻¹).re :=
    Complex.reCLM.summable hsum
  let t₀ : ZetaIdx 1 1 := ⟨(1, 0, 1), one_pos, le_rfl, one_pos, one_pos, odd_one, by norm_num⟩
  refine hsum_re.tsum_pos (fun t ↦ ?_) t₀ ?_
  · rw [hterm_eq t]
    positivity
  · rw [hterm_eq t₀]
    positivity

private lemma countQuadCongruence_one_one_one (n : ℕ) :
    countQuadCongruence 1 1 1 n = 1 := by
  have hle : countQuadCongruence 1 1 1 n ≤ 1 := by
    simpa using countQuadCongruence_le_mul (A := 1) (B := 1) (m := 1) (n := n) one_pos one_pos
  have hpos : 0 < countQuadCongruence 1 1 1 n := by
    rw [countQuadCongruence_def]
    have hzero : ((n : ℕ) : ZMod (1 * (1 : ℤ).natAbs)) = 0 :=
      (ZMod.natCast_eq_zero_iff n (1 * (1 : ℤ).natAbs)).mpr (by norm_num)
    let _ : Nonempty { x : ZMod (1 * (1 : ℤ).natAbs) //
        ((1 : ℤ) : ZMod (1 * (1 : ℤ).natAbs)) * x ^ 2 =
          -((n : ℕ) : ZMod (1 * (1 : ℤ).natAbs)) } :=
      ⟨⟨0, by simp [hzero]⟩⟩
    exact Nat.card_pos
  omega

/-- Witness for the Section 2 (line 134) erratum regarding the omitted `Odd δ ∧ Squarefree δ`
condition: for `(A, B) = (1, 2)` and divisor `δ = 2`, the congruence count `C_{1, 2/2}(1, 1)` is
`1`, whereas `δ = 2` is even, so the `δ = 2` summand in `zetaTwoVar_eq_sum_divisors` vanishes. -/
theorem erratum_line134_even_divisor_witness :
    (2 : ℕ) ∈ (2 : ℤ).natAbs.divisors ∧
      ¬ (Odd (2 : ℕ) ∧ Squarefree (2 : ℕ)) ∧
      countQuadCongruence 1 ((2 : ℤ) / (2 : ℤ)) 1 1 = 1 := by
  refine ⟨by decide, by decide, ?_⟩
  have hdiv : (2 : ℤ) / (2 : ℤ) = 1 := by norm_num
  rw [hdiv]
  exact countQuadCongruence_one_one_one 1

/-- Witness for the Section 2 (line 134) erratum regarding the omitted `Nat.Coprime n δ`
condition: for `(A, B) = (1, 3)` and odd square-free divisor `δ = 3`, `(m, n) = (1, 3)` satisfies
`Odd 3`, `Squarefree 3`, `Nat.Coprime 1 (3 / 3).natAbs`, and `C_{1, 3/3}(1, 3) = 1`, yet fails
`Nat.Coprime 3 3` (since `δ * n = 9` is not square-free). -/
theorem erratum_line134_coprime_witness :
    (3 : ℕ) ∈ (3 : ℤ).natAbs.divisors ∧
      Odd (3 : ℕ) ∧ Squarefree (3 : ℕ) ∧
      Nat.Coprime 1 ((3 : ℤ) / (3 : ℤ)).natAbs ∧
      countQuadCongruence 1 ((3 : ℤ) / (3 : ℤ)) 1 3 = 1 ∧
      ¬ Nat.Coprime 3 3 := by
  refine ⟨by decide, by decide, ?_, ?_, ?_, by decide⟩
  · exact Nat.prime_three.squarefree
  · norm_num
  · have hdiv : (3 : ℤ) / (3 : ℤ) = 1 := by norm_num
    rw [hdiv]
    exact countQuadCongruence_one_one_one 3

end Papers.arxiv_2309_05861

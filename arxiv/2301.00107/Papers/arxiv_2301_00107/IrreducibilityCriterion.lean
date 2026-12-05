module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jitender Singh, Sanjeev Kumar, "Another
   irreducibility criterion", arXiv:2301.00107, https://arxiv.org/abs/2301.00107. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Polynomial.CauchyBound
public import Mathlib.RingTheory.Polynomial.Content

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Basic

/-!
# Irreducibility Criteria via Dominating Leading Terms and Prime-Power Evaluations

This module formalizes the main irreducibility criterion of Jitender Singh and Sanjeev Kumar
(Section 1 and Section 2) together with its cited antecedents due to Jakhar and to Singh and
Kumar, along with the complex root bound and factor evaluation lower bound used in the proof.

## Main declarations

- `Papers.arxiv_2301_00107.aeval_ne_zero_of_norm_ge`: nonvanishing on $\{z : \mathbb{C} \mid
  \alpha \le \|z\|\}$ under a dominating leading term at $\alpha > 0$.
- `Papers.arxiv_2301_00107.norm_lt_of_aeval_eq_zero`: strict root bound $\|\theta\| < \alpha$
  for every complex root of a polynomial with dominating leading term at $\alpha > 0$.
- `Papers.arxiv_2301_00107.natAbs_eval_gt_of_dvd_of_domCoeff`: strict factor evaluation lower
  bound $d < |f_1(n)|$ for nonconstant factors $f_1 \mid f$ when $n \ge \alpha + d$.
- `Papers.arxiv_2301_00107.irreducible_of_domCoeff_primePow_eval`: main irreducibility
  criterion when $|f(n)|/d$ is prime or a prime power coprime to $|f'(n)|$.
- `Papers.arxiv_2301_00107.jakhar_irreducible`: prime-value irreducibility criterion deduced as
  the $k = 1$ specialization (`Remark`).
- `Papers.arxiv_2301_00107.coeffRatioMax`,
  `Papers.arxiv_2301_00107.one_add_coeffRatioMax_eq_cauchyBound`: maximum coefficient ratio
  $H = \max_{0 \le i < m} |a_i / a_m|$ and bridge to `Polynomial.cauchyBound`.
- `Papers.arxiv_2301_00107.singhKumar2022_irreducible`: Cauchy-bound prime-power criterion
  deduced from the main theorem.

## Source correspondence

- `main.tex` (`arXiv:2301.00107`):
  - `th:1` ↔ `Papers.arxiv_2301_00107.irreducible_of_domCoeff_primePow_eval`,
    `Papers.arxiv_2301_00107.irreducible_of_domCoeff_primePow_mul`
  - `th:A` ↔ `Papers.arxiv_2301_00107.jakhar_irreducible` (Remark: $k = 1$ specialization)
  - `th:B` ↔ `Papers.arxiv_2301_00107.coeffRatioMax`,
    `Papers.arxiv_2301_00107.singhKumar2022_irreducible`
  - Section 2 (`Proof of Theorem 1.`) ↔ `Papers.arxiv_2301_00107.aeval_ne_zero_of_norm_ge`,
    `Papers.arxiv_2301_00107.norm_lt_of_aeval_eq_zero`,
    `Papers.arxiv_2301_00107.natAbs_eval_gt_of_dvd_of_domCoeff`

## Formalization Notes

None in the theorem statements of this module. In the informal proof of
(`main.tex:159`), the text asserts that $p \mid |f_1(n)|$ and $p \mid |f_2(n)|$ forces $k \ge 2$;
when $k = 1$ and $p \mid d$, that divisibility alone does not force $k \ge 2$, and the
formalized proof instead rules out $p \mid |f_1(n)|$ and $p \mid |f_2(n)|$ for $k = 1$ via
$p d = |f_1(n)| \cdot |f_2(n)| > d^2$, giving $p > d$.
-/

public section

namespace Papers.arxiv_2301_00107

open Polynomial NNReal

section RootBound

private lemma norm_aeval_intCast_complex_coeff_sum_lt {f : ℤ[X]} {α : ℝ} (hα : 0 < α)
    (hdom : ∑ i ∈ Finset.range f.natDegree, |(f.coeff i : ℝ)| * α ^ i <
      |(f.leadingCoeff : ℝ)| * α ^ f.natDegree)
    {z : ℂ} (hz : α ≤ ‖z‖) :
    ∑ i ∈ Finset.range f.natDegree, |(f.coeff i : ℝ)| * ‖z‖ ^ i <
      |(f.leadingCoeff : ℝ)| * ‖z‖ ^ f.natDegree := by
  have hz_pos : 0 < ‖z‖ := hα.trans_le hz
  have hα_pow_pos : 0 < α ^ f.natDegree := pow_pos hα f.natDegree
  have hterm : ∀ i ∈ Finset.range f.natDegree,
      |(f.coeff i : ℝ)| * ‖z‖ ^ i * α ^ f.natDegree ≤
        |(f.coeff i : ℝ)| * α ^ i * ‖z‖ ^ f.natDegree := by
    intro i hi
    have hi_lt : i < f.natDegree := Finset.mem_range.mp hi
    have hsub : α ^ (f.natDegree - i) ≤ ‖z‖ ^ (f.natDegree - i) :=
      pow_le_pow_left₀ hα.le hz (f.natDegree - i)
    have hpow_mul : ‖z‖ ^ i * α ^ f.natDegree =
        α ^ i * ‖z‖ ^ i * α ^ (f.natDegree - i) := by
      have hsplit : α ^ f.natDegree = α ^ i * α ^ (f.natDegree - i) := by
        rw [← pow_add, Nat.add_sub_of_le hi_lt.le]
      rw [hsplit]
      ring
    have hpow_mul' : α ^ i * ‖z‖ ^ f.natDegree =
        α ^ i * ‖z‖ ^ i * ‖z‖ ^ (f.natDegree - i) := by
      have hsplit : ‖z‖ ^ f.natDegree = ‖z‖ ^ i * ‖z‖ ^ (f.natDegree - i) := by
        rw [← pow_add, Nat.add_sub_of_le hi_lt.le]
      rw [hsplit]
      ring
    calc
      |(f.coeff i : ℝ)| * ‖z‖ ^ i * α ^ f.natDegree
          = |(f.coeff i : ℝ)| * (‖z‖ ^ i * α ^ f.natDegree) := by ring
      _ = |(f.coeff i : ℝ)| * (α ^ i * ‖z‖ ^ i * α ^ (f.natDegree - i)) := by rw [hpow_mul]
      _ ≤ |(f.coeff i : ℝ)| * (α ^ i * ‖z‖ ^ i * ‖z‖ ^ (f.natDegree - i)) := by
            gcongr
      _ = |(f.coeff i : ℝ)| * α ^ i * ‖z‖ ^ f.natDegree := by rw [← hpow_mul']; ring
  have hsum_mul :
      (∑ i ∈ Finset.range f.natDegree, |(f.coeff i : ℝ)| * ‖z‖ ^ i) * α ^ f.natDegree ≤
        (∑ i ∈ Finset.range f.natDegree, |(f.coeff i : ℝ)| * α ^ i) * ‖z‖ ^ f.natDegree := by
    rw [Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_le_sum hterm
  have hstrict :
      (∑ i ∈ Finset.range f.natDegree, |(f.coeff i : ℝ)| * α ^ i) * ‖z‖ ^ f.natDegree <
        |(f.leadingCoeff : ℝ)| * α ^ f.natDegree * ‖z‖ ^ f.natDegree :=
    mul_lt_mul_of_pos_right hdom (pow_pos hz_pos f.natDegree)
  have hcomb :
      (∑ i ∈ Finset.range f.natDegree, |(f.coeff i : ℝ)| * ‖z‖ ^ i) * α ^ f.natDegree <
        |(f.leadingCoeff : ℝ)| * ‖z‖ ^ f.natDegree * α ^ f.natDegree := by
    refine (hsum_mul.trans_lt hstrict).trans_eq ?_
    ring
  exact lt_of_mul_lt_mul_right hcomb hα_pow_pos.le

/-- If $f \in \mathbb{Z}[x]$ has a dominating leading term at $\alpha > 0$, i.e.,
$\sum_{i=0}^{m-1} |a_i| \alpha^i < |a_m| \alpha^m$ where $m = \deg f$, then $f(z) \ne 0$ for every
$z \in \mathbb{C}$ with $\|z\| \ge \alpha$. -/
theorem aeval_ne_zero_of_norm_ge {f : ℤ[X]} {α : ℝ} (hα : 0 < α)
    (hdom : ∑ i ∈ Finset.range f.natDegree, |(f.coeff i : ℝ)| * α ^ i <
      |(f.leadingCoeff : ℝ)| * α ^ f.natDegree)
    {z : ℂ} (hz : α ≤ ‖z‖) :
    f.aeval z ≠ 0 := by
  have hsum_lt := norm_aeval_intCast_complex_coeff_sum_lt hα hdom hz
  have haeval : f.aeval z = (f.leadingCoeff : ℂ) * z ^ f.natDegree +
      ∑ i ∈ Finset.range f.natDegree, (f.coeff i : ℂ) * z ^ i := by
    rw [aeval_def, eval₂_eq_sum_range, Finset.range_add_one,
      Finset.sum_insert Finset.notMem_range_self]
    simp only [eq_intCast]
    rw [Polynomial.leadingCoeff, add_comm]
  have hlower :
      |(f.leadingCoeff : ℝ)| * ‖z‖ ^ f.natDegree -
          ∑ i ∈ Finset.range f.natDegree, |(f.coeff i : ℝ)| * ‖z‖ ^ i ≤
        ‖f.aeval z‖ := by
    rw [haeval]
    have htri : ‖(f.leadingCoeff : ℂ) * z ^ f.natDegree‖ ≤
        ‖(f.leadingCoeff : ℂ) * z ^ f.natDegree +
            ∑ i ∈ Finset.range f.natDegree, (f.coeff i : ℂ) * z ^ i‖ +
          ‖∑ i ∈ Finset.range f.natDegree, (f.coeff i : ℂ) * z ^ i‖ := by
      simpa using norm_add_le
        ((f.leadingCoeff : ℂ) * z ^ f.natDegree +
          ∑ i ∈ Finset.range f.natDegree, (f.coeff i : ℂ) * z ^ i)
        (-(∑ i ∈ Finset.range f.natDegree, (f.coeff i : ℂ) * z ^ i))
    have hlead : ‖(f.leadingCoeff : ℂ) * z ^ f.natDegree‖ =
        |(f.leadingCoeff : ℝ)| * ‖z‖ ^ f.natDegree := by
      rw [norm_mul, norm_pow, ← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
    have htail : ‖∑ i ∈ Finset.range f.natDegree, (f.coeff i : ℂ) * z ^ i‖ ≤
        ∑ i ∈ Finset.range f.natDegree, |(f.coeff i : ℝ)| * ‖z‖ ^ i := by
      refine (norm_sum_le _ _).trans_eq ?_
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [norm_mul, norm_pow, ← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
    linarith
  have hpos : 0 < ‖f.aeval z‖ := by linarith
  exact norm_pos_iff.mp hpos

/-- Every complex zero $\theta \in \mathbb{C}$ of a polynomial $f \in \mathbb{Z}[x]$ satisfying
$\sum_{i=0}^{m-1} |a_i| \alpha^i < |a_m| \alpha^m$ ($\alpha > 0$) satisfies
$\|\theta\| < \alpha$. -/
theorem norm_lt_of_aeval_eq_zero {f : ℤ[X]} {α : ℝ} (hα : 0 < α)
    (hdom : ∑ i ∈ Finset.range f.natDegree, |(f.coeff i : ℝ)| * α ^ i <
      |(f.leadingCoeff : ℝ)| * α ^ f.natDegree)
    {θ : ℂ} (hθ : f.aeval θ = 0) :
    ‖θ‖ < α := by
  by_contra! hle
  exact aeval_ne_zero_of_norm_ge hα hdom hle hθ

private lemma norm_multiset_prod_complex (s : Multiset ℂ) : ‖s.prod‖ = (s.map (‖·‖)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih => simp [ih]

private lemma pow_card_lt_prod_map_of_lt {α : Type*} (d : ℝ) (hd : 0 < d) (g : α → ℝ) :
    ∀ {s : Multiset α}, s ≠ 0 → (∀ x ∈ s, d < g x) →
      d ^ s.card < (s.map g).prod := by
  intro s hs hgt
  induction s using Multiset.induction_on with
  | empty => exact absurd rfl hs
  | cons a t ih =>
    by_cases ht : t = 0
    · subst ht
      simpa using hgt a (Multiset.mem_cons_self a 0)
    · have ha : d < g a := hgt a (Multiset.mem_cons_self a t)
      have hrest : d ^ t.card < (t.map g).prod :=
        ih ht fun x hx ↦ hgt x (Multiset.mem_cons_of_mem hx)
      have hprod_pos : 0 < (t.map g).prod := by
        refine Multiset.prod_pos fun y hy ↦ ?_
        obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
        exact hd.trans (hgt x (Multiset.mem_cons_of_mem hx))
      rw [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons]
      exact mul_lt_mul'' ha hrest hd.le (pow_pos hd t.card).le

/-- Factor evaluation lower bound: if $f_1 \mid f$ is nonconstant, $f$ has a dominating leading
term at $\alpha > 0$, and $n \ge \alpha + d$ for $d > 0$, then $d < |f_1(n)|$. -/
theorem natAbs_eval_gt_of_dvd_of_domCoeff {f f₁ : ℤ[X]} {α : ℝ} (hα : 0 < α)
    (hdom : ∑ i ∈ Finset.range f.natDegree, |(f.coeff i : ℝ)| * α ^ i <
      |(f.leadingCoeff : ℝ)| * α ^ f.natDegree)
    (hdvd : f₁ ∣ f) (hdeg : 0 < f₁.natDegree) {n d : ℕ} (hd : 0 < d)
    (hn : α + (d : ℝ) ≤ (n : ℝ)) :
    d < (f₁.eval (n : ℤ)).natAbs := by
  have hf₁_ne : f₁ ≠ 0 := fun h0 ↦ by simp [h0] at hdeg
  have hf₁_lead_ne : f₁.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf₁_ne
  set f₁C : ℂ[X] := f₁.map (Int.castRingHom ℂ)
  have hf₁C_splits : f₁C.Splits := IsAlgClosed.splits f₁C
  have hf₁C_deg : f₁C.natDegree = f₁.natDegree := by
    rw [natDegree_map_eq_of_injective Int.cast_injective]
  have hf₁C_lead : f₁C.leadingCoeff = (f₁.leadingCoeff : ℂ) := by
    rw [leadingCoeff_map_of_injective Int.cast_injective]
    rfl
  have hcards : f₁C.roots.card = f₁.natDegree := by
    rw [← hf₁C_splits.natDegree_eq_card_roots, hf₁C_deg]
  have hroots_ne : f₁C.roots ≠ 0 := fun h0 ↦ by
    rw [h0, Multiset.card_zero] at hcards
    omega
  have hfactor : ∀ θ ∈ f₁C.roots, (d : ℝ) < ‖(n : ℂ) - θ‖ := by
    intro θ hθ
    have hf₁C_ne : f₁C ≠ 0 := by
      intro h0
      rw [h0, natDegree_zero] at hf₁C_deg
      omega
    have hθ_f₁ : f₁.aeval θ = 0 := by
      rw [aeval_def, eval₂_eq_eval_map]
      exact (mem_roots hf₁C_ne).mp hθ
    have hθ_f : f.aeval θ = 0 := by
      obtain ⟨g, rfl⟩ := hdvd
      simp [hθ_f₁]
    have hθ_lt : ‖θ‖ < α := norm_lt_of_aeval_eq_zero hα hdom hθ_f
    have hnorm_n : ‖(n : ℂ)‖ = (n : ℝ) := by
      rw [← Complex.ofReal_natCast, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg n)]
    have htri : (n : ℝ) - ‖θ‖ ≤ ‖(n : ℂ) - θ‖ := by
      rw [← hnorm_n]
      exact norm_sub_norm_le (n : ℂ) θ
    linarith
  have heval_C : ((f₁.eval (n : ℤ) : ℤ) : ℂ) =
      (f₁.leadingCoeff : ℂ) * (f₁C.roots.map fun θ ↦ (n : ℂ) - θ).prod := by
    have hsp := hf₁C_splits.eval_eq_prod_roots (n : ℂ)
    rw [hf₁C_lead] at hsp
    simpa [f₁C, eval_map_apply] using hsp
  have heval_norm : |((f₁.eval (n : ℤ) : ℤ) : ℝ)| =
      |(f₁.leadingCoeff : ℝ)| * (f₁C.roots.map fun θ ↦ ‖(n : ℂ) - θ‖).prod := by
    have h1 : ‖((f₁.eval (n : ℤ) : ℤ) : ℂ)‖ = |((f₁.eval (n : ℤ) : ℤ) : ℝ)| := by
      rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
    have h2 : ‖(f₁.leadingCoeff : ℂ)‖ = |(f₁.leadingCoeff : ℝ)| := by
      rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
    rw [← h1, heval_C, norm_mul, h2, norm_multiset_prod_complex, Multiset.map_map]
    rfl
  have hd_pos_R : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd_ge_one_R : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hprod_gt : (d : ℝ) ^ f₁.natDegree < (f₁C.roots.map fun θ ↦ ‖(n : ℂ) - θ‖).prod := by
    rw [← hcards]
    exact pow_card_lt_prod_map_of_lt (d : ℝ) hd_pos_R (fun θ ↦ ‖(n : ℂ) - θ‖) hroots_ne hfactor
  have hlead_ge_one : (1 : ℝ) ≤ |(f₁.leadingCoeff : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |f₁.leadingCoeff| := Int.one_le_abs hf₁_lead_ne
    exact_mod_cast h1
  have hpow_ge_d : (d : ℝ) ≤ (d : ℝ) ^ f₁.natDegree := by
    simpa using pow_le_pow_right₀ hd_ge_one_R hdeg
  have hstrict_R : (d : ℝ) < |((f₁.eval (n : ℤ) : ℤ) : ℝ)| := by
    rw [heval_norm]
    calc
      (d : ℝ) ≤ (d : ℝ) ^ f₁.natDegree := hpow_ge_d
      _ ≤ |(f₁.leadingCoeff : ℝ)| * (d : ℝ) ^ f₁.natDegree :=
            le_mul_of_one_le_left (pow_nonneg hd_pos_R.le _) hlead_ge_one
      _ < |(f₁.leadingCoeff : ℝ)| * (f₁C.roots.map fun θ ↦ ‖(n : ℂ) - θ‖).prod :=
            mul_lt_mul_of_pos_left hprod_gt (zero_lt_one.trans_le hlead_ge_one)
  have hstrict_nat_R : (d : ℝ) < ((f₁.eval (n : ℤ)).natAbs : ℝ) := by
    simpa [Nat.cast_natAbs] using hstrict_R
  exact_mod_cast hstrict_nat_R

end RootBound

section MainCriteria

private lemma natDegree_pos_of_isPrimitive_of_not_isUnit {g : ℤ[X]} (hg : g.IsPrimitive)
    (hnu : ¬ IsUnit g) : 0 < g.natDegree := by
  by_contra! h0
  have hdeg0 : g.natDegree = 0 := Nat.eq_zero_of_le_zero h0
  have hgC : g = C (g.coeff 0) := eq_C_of_natDegree_eq_zero hdeg0
  have hdvd : C (g.coeff 0) ∣ g := by rw [← hgC]
  have hunit_c : IsUnit (g.coeff 0) := (isPrimitive_iff_isUnit_of_C_dvd.mp hg) (g.coeff 0) hdvd
  exact hnu (hgC ▸ hunit_c.map C)

private lemma irreducible_of_domCoeff_primePow_core {f : ℤ[X]} (hf : f.IsPrimitive)
    {α : ℝ} (hα : 0 < α)
    (hdom : ∑ i ∈ Finset.range f.natDegree, |(f.coeff i : ℝ)| * α ^ i <
      |(f.leadingCoeff : ℝ)| * α ^ f.natDegree)
    {n d p k : ℕ} (hd : 0 < d) (hn : α + (d : ℝ) ≤ (n : ℝ)) (hp : p.Prime) (hk : 0 < k)
    (hmul : (f.eval (n : ℤ)).natAbs = p ^ k * d)
    (hcase : k = 1 ∨ Nat.Coprime (p ^ k) (f.derivative.eval (n : ℤ)).natAbs) :
    Irreducible f := by
  refine ⟨?_, fun f₁ f₂ hfac ↦ ?_⟩
  · intro huf
    have hf₁_deg : f.natDegree = 0 := natDegree_eq_zero_of_isUnit huf
    have hcoeff : IsUnit (f.coeff 0) := by
      have hC := eq_C_of_natDegree_eq_zero hf₁_deg
      exact (isPrimitive_iff_isUnit_of_C_dvd.mp hf) (f.coeff 0) (by rw [← hC])
    have heval : (f.eval (n : ℤ)).natAbs = 1 := by
      rw [eq_C_of_natDegree_eq_zero hf₁_deg, eval_C]
      rcases Int.isUnit_iff.mp hcoeff with h1 | h1 <;> simp [h1]
    have hpk : 2 ≤ p ^ k := by
      calc
        2 ≤ p := hp.two_le
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk
    nlinarith
  · by_contra! hboth
    rcases hboth with ⟨hnu₁, hnu₂⟩
    have hf₁_prim : f₁.IsPrimitive := isPrimitive_of_dvd hf ⟨f₂, hfac⟩
    have hf₂_prim : f₂.IsPrimitive := isPrimitive_of_dvd hf ⟨f₁, by rw [hfac, mul_comm]⟩
    have hdeg₁ : 0 < f₁.natDegree := natDegree_pos_of_isPrimitive_of_not_isUnit hf₁_prim hnu₁
    have hdeg₂ : 0 < f₂.natDegree := natDegree_pos_of_isPrimitive_of_not_isUnit hf₂_prim hnu₂
    have hgt₁ : d < (f₁.eval (n : ℤ)).natAbs :=
      natAbs_eval_gt_of_dvd_of_domCoeff hα hdom ⟨f₂, hfac⟩ hdeg₁ hd hn
    have hgt₂ : d < (f₂.eval (n : ℤ)).natAbs :=
      natAbs_eval_gt_of_dvd_of_domCoeff hα hdom ⟨f₁, by rw [hfac, mul_comm]⟩ hdeg₂ hd hn
    have hprod_eq : (f₁.eval (n : ℤ)).natAbs * (f₂.eval (n : ℤ)).natAbs = p ^ k * d := by
      rw [← Int.natAbs_mul, ← eval_mul, ← hfac, hmul]
    have not_dvd_both : ∀ g₁ g₂ : ℤ[X], f = g₁ * g₂ →
        d < (g₁.eval (n : ℤ)).natAbs → ¬ p ∣ (g₁.eval (n : ℤ)).natAbs → False := by
      intro g₁ g₂ hfg hgt_g hndvd
      have hcop : Nat.Coprime (g₁.eval (n : ℤ)).natAbs (p ^ k) :=
        (hp.coprime_pow_of_not_dvd hndvd)
      have hdvd_mul : (g₁.eval (n : ℤ)).natAbs ∣ p ^ k * d := by
        refine ⟨(g₂.eval (n : ℤ)).natAbs, ?_⟩
        rw [← Int.natAbs_mul, ← eval_mul, ← hfg, hmul]
      have hdvd_d : (g₁.eval (n : ℤ)).natAbs ∣ d := hcop.dvd_of_dvd_mul_left hdvd_mul
      have hle_d : (g₁.eval (n : ℤ)).natAbs ≤ d := Nat.le_of_dvd hd hdvd_d
      omega
    have hp_dvd₁ : p ∣ (f₁.eval (n : ℤ)).natAbs := by
      by_contra hndvd
      exact not_dvd_both f₁ f₂ hfac hgt₁ hndvd
    have hp_dvd₂ : p ∣ (f₂.eval (n : ℤ)).natAbs := by
      by_contra hndvd
      exact not_dvd_both f₂ f₁ (by rw [hfac, mul_comm]) hgt₂ hndvd
    rcases hcase with rfl | hcop
    · rw [pow_one] at hprod_eq
      have hp_sq_dvd : p * p ∣ p * d := by
        rw [← hprod_eq]
        exact mul_dvd_mul hp_dvd₁ hp_dvd₂
      have hp_dvd_d : p ∣ d := (Nat.mul_dvd_mul_iff_left hp.pos).mp hp_sq_dvd
      have hp_le_d : p ≤ d := Nat.le_of_dvd hd hp_dvd_d
      have hlt_prod : d * d < p * d := by
        rw [← hprod_eq]
        exact mul_lt_mul'' hgt₁ hgt₂ hd.le hd.le
      have hd_lt_p : d < p := (Nat.mul_lt_mul_right hd).mp hlt_prod
      omega
    · have hpZ₁ : (p : ℤ) ∣ f₁.eval (n : ℤ) := Int.natCast_dvd.mpr hp_dvd₁
      have hpZ₂ : (p : ℤ) ∣ f₂.eval (n : ℤ) := Int.natCast_dvd.mpr hp_dvd₂
      have hderiv_eq : f.derivative.eval (n : ℤ) =
          f₁.derivative.eval (n : ℤ) * f₂.eval (n : ℤ) +
            f₁.eval (n : ℤ) * f₂.derivative.eval (n : ℤ) := by
        rw [hfac, derivative_mul, eval_add, eval_mul, eval_mul]
      have hpZ_deriv : (p : ℤ) ∣ f.derivative.eval (n : ℤ) := by
        rw [hderiv_eq]
        exact dvd_add (dvd_mul_of_dvd_right hpZ₂ _) (dvd_mul_of_dvd_left hpZ₁ _)
      have hp_dvd_deriv : p ∣ (f.derivative.eval (n : ℤ)).natAbs := Int.natCast_dvd.mp hpZ_deriv
      have hp_dvd_pk : p ∣ p ^ k := dvd_pow_self p hk.ne'
      have hp_dvd_one : p ∣ 1 := by
        rw [← hcop]
        exact Nat.dvd_gcd hp_dvd_pk hp_dvd_deriv
      exact hp.not_dvd_one hp_dvd_one

/-- Main irreducibility criterion: if $f \in \mathbb{Z}[x]$ is primitive, $\alpha > 0$
satisfies $|a_m|\alpha^m > \sum_{i=0}^{m-1} |a_i|\alpha^i$, and there exist positive integers
$n, d$ with $n \ge \alpha + d$ and $d \mid |f(n)|$ such that $|f(n)|/d$ is prime or a prime power
coprime to $|f'(n)|$, then $f$ is irreducible in $\mathbb{Z}[x]$. -/
theorem irreducible_of_domCoeff_primePow_eval {f : ℤ[X]} (hf : f.IsPrimitive)
    {α : ℝ} (hα : 0 < α)
    (hdom : ∑ i ∈ Finset.range f.natDegree, |(f.coeff i : ℝ)| * α ^ i <
      |(f.leadingCoeff : ℝ)| * α ^ f.natDegree)
    {n d : ℕ} (hd : 0 < d) (hn : α + (d : ℝ) ≤ (n : ℝ)) (hdvd : d ∣ (f.eval (n : ℤ)).natAbs)
    (hpow : ((f.eval (n : ℤ)).natAbs / d).Prime ∨
      (IsPrimePow ((f.eval (n : ℤ)).natAbs / d) ∧
        Nat.Coprime ((f.eval (n : ℤ)).natAbs / d) (f.derivative.eval (n : ℤ)).natAbs)) :
    Irreducible f := by
  have hmul_div : (f.eval (n : ℤ)).natAbs / d * d = (f.eval (n : ℤ)).natAbs :=
    Nat.div_mul_cancel hdvd
  rcases hpow with hprime | ⟨hpp, hcop⟩
  · refine irreducible_of_domCoeff_primePow_core hf hα hdom hd hn hprime one_pos ?_ (Or.inl rfl)
    rw [pow_one, hmul_div]
  · obtain ⟨p, k, hp, hk, hpk⟩ := (isPrimePow_nat_iff _).mp hpp
    refine irreducible_of_domCoeff_primePow_core hf hα hdom hd hn hp hk ?_ (Or.inr ?_)
    · rw [hpk, hmul_div]
    · rwa [hpk]

/-- Multiplicative form of the main irreducibility criterion: if $|f(n)| = p^k d$ with $p$ prime,
$k > 0$, $d > 0$, $n \ge \alpha + d$, and either $k = 1$ or $\gcd(p^k, |f'(n)|) = 1$, then $f$ is
irreducible in $\mathbb{Z}[x]$. -/
theorem irreducible_of_domCoeff_primePow_mul {f : ℤ[X]} (hf : f.IsPrimitive)
    {α : ℝ} (hα : 0 < α)
    (hdom : ∑ i ∈ Finset.range f.natDegree, |(f.coeff i : ℝ)| * α ^ i <
      |(f.leadingCoeff : ℝ)| * α ^ f.natDegree)
    {n d p k : ℕ} (hd : 0 < d) (hn : α + (d : ℝ) ≤ (n : ℝ)) (hp : p.Prime) (hk : 0 < k)
    (heval : f.eval (n : ℤ) = (p : ℤ) ^ k * d ∨ f.eval (n : ℤ) = -((p : ℤ) ^ k * d))
    (hcase : k = 1 ∨ Nat.Coprime (p ^ k) (f.derivative.eval (n : ℤ)).natAbs) :
    Irreducible f := by
  have hnat : (f.eval (n : ℤ)).natAbs = p ^ k * d := by
    rcases heval with h | h <;> rw [h]
    · rw [← Int.natCast_pow, ← Int.natCast_mul, Int.natAbs_natCast]
    · rw [Int.natAbs_neg, ← Int.natCast_pow, ← Int.natCast_mul, Int.natAbs_natCast]
  exact irreducible_of_domCoeff_primePow_core hf hα hdom hd hn hp hk hnat hcase

/-- Prime-value irreducibility criterion of Jakhar, deduced as the $k = 1$ specialization of
the main criterion: if $f \in \mathbb{Z}[x]$ is primitive,
$|a_m|\alpha^m > \sum_{i=0}^{m-1} |a_i|\alpha^i$ for some $\alpha > 0$, and $f(n) = \pm p d$ for
a prime $p$ and natural numbers $n, d$ with $n \ge \alpha + d$, then $f$ is irreducible in
$\mathbb{Z}[x]$. -/
theorem jakhar_irreducible {f : ℤ[X]} (hf : f.IsPrimitive)
    {α : ℝ} (hα : 0 < α)
    (hdom : ∑ i ∈ Finset.range f.natDegree, |(f.coeff i : ℝ)| * α ^ i <
      |(f.leadingCoeff : ℝ)| * α ^ f.natDegree)
    {n d p : ℕ} (hn : α + (d : ℝ) ≤ (n : ℝ)) (hp : p.Prime)
    (heval : f.eval (n : ℤ) = (p : ℤ) * d ∨ f.eval (n : ℤ) = -((p : ℤ) * d)) :
    Irreducible f := by
  have hd : 0 < d := by
    by_contra! hd0
    have hd_eq : d = 0 := Nat.eq_zero_of_le_zero hd0
    have heval0 : f.eval (n : ℤ) = 0 := by
      rcases heval with h | h <;> simpa [hd_eq] using h
    have hf_aeval : f.aeval (n : ℂ) = 0 := by
      simp [aeval_def, eval₂_eq_eval_map, heval0]
    have hnorm_ge : α ≤ ‖(n : ℂ)‖ := by
      rw [← Complex.ofReal_natCast, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg n)]
      linarith
    exact aeval_ne_zero_of_norm_ge hα hdom hnorm_ge hf_aeval
  have heval' : f.eval (n : ℤ) = (p : ℤ) ^ 1 * d ∨ f.eval (n : ℤ) = -((p : ℤ) ^ 1 * d) := by
    simpa using heval
  exact irreducible_of_domCoeff_primePow_mul hf hα hdom hd hn hp one_pos heval' (Or.inl rfl)

/-- Maximum ratio $H = \max_{0 \le i < \deg f} |a_i / a_m|$ of non-leading coefficients to the
leading coefficient for an integer polynomial $f \in \mathbb{Z}[x]$ (taking value $0$ when
$\deg f = 0$). -/
noncomputable def coeffRatioMax (f : ℤ[X]) : ℝ :=
  (((Finset.range f.natDegree).sup fun i ↦ ‖(f.coeff i : ℝ) / (f.leadingCoeff : ℝ)‖₊ : ℝ≥0) : ℝ)

/-- Definitional unfolding of `coeffRatioMax`. -/
theorem coeffRatioMax_def (f : ℤ[X]) :
    coeffRatioMax f =
      (((Finset.range f.natDegree).sup fun i ↦
        ‖(f.coeff i : ℝ) / (f.leadingCoeff : ℝ)‖₊ : ℝ≥0) : ℝ) := by
  delta coeffRatioMax
  rfl

@[simp]
theorem coeffRatioMax_nonneg (f : ℤ[X]) : 0 ≤ coeffRatioMax f := by
  rw [coeffRatioMax_def]
  exact NNReal.coe_nonneg _

/-- Every lower-degree coefficient ratio $|a_i / a_m|$ ($i < \deg f$) is bounded above by
`coeffRatioMax f`. -/
theorem coeff_div_leadingCoeff_abs_le_coeffRatioMax {f : ℤ[X]} {i : ℕ} (hi : i < f.natDegree) :
    |(f.coeff i : ℝ) / (f.leadingCoeff : ℝ)| ≤ coeffRatioMax f := by
  rw [coeffRatioMax_def, ← Real.norm_eq_abs, ← coe_nnNorm]
  have hle : ‖(f.coeff i : ℝ) / (f.leadingCoeff : ℝ)‖₊ ≤
      (Finset.range f.natDegree).sup fun j ↦ ‖(f.coeff j : ℝ) / (f.leadingCoeff : ℝ)‖₊ :=
    Finset.le_sup (f := fun j ↦ ‖(f.coeff j : ℝ) / (f.leadingCoeff : ℝ)‖₊)
      (Finset.mem_range.mpr hi)
  exact NNReal.coe_le_coe.mpr hle

/-- Bridge between `1 + coeffRatioMax f` and Mathlib's `Polynomial.cauchyBound` on the real
cast of $f$. -/
theorem one_add_coeffRatioMax_eq_cauchyBound (f : ℤ[X]) :
    1 + coeffRatioMax f = (Polynomial.cauchyBound (f.map (Int.castRingHom ℝ)) : ℝ) := by
  rw [coeffRatioMax_def, Polynomial.cauchyBound]
  set fR : ℝ[X] := f.map (Int.castRingHom ℝ)
  have hinj : Function.Injective (Int.castRingHom ℝ) := Int.cast_injective
  have hfR_deg : fR.natDegree = f.natDegree := natDegree_map_eq_of_injective hinj f
  have hfR_lead : fR.leadingCoeff = (f.leadingCoeff : ℝ) := by
    rw [leadingCoeff_map_of_injective hinj]
    rfl
  have hsup :
      (Finset.range f.natDegree).sup (fun i ↦ ‖(f.coeff i : ℝ) / (f.leadingCoeff : ℝ)‖₊) =
        (Finset.range fR.natDegree).sup (fun i ↦ ‖fR.coeff i‖₊) / ‖fR.leadingCoeff‖₊ := by
    rw [hfR_deg, hfR_lead, NNReal.finset_sup_div]
    refine Finset.sup_congr rfl fun i _ ↦ ?_
    simp [fR, nnNorm_div]
  rw [hsup, NNReal.coe_add, NNReal.coe_one, add_comm]

/-- Cauchy-bound irreducibility criterion of Singh and Kumar, deduced from the main criterion at
$\alpha = 1 + H$: if $f \in \mathbb{Z}[x]$ is primitive, $H = \max_{0 \le i < \deg f} |a_i/a_m|$,
$n, d, k$ are positive integers and $p \nmid d$ is prime with $n \ge 1 + H + d$, $f(n) = \pm p^k d$,
and $p \nmid f'(n)$ when $k > 1$, then $f$ is irreducible in $\mathbb{Z}[x]$. -/
theorem singhKumar2022_irreducible {f : ℤ[X]} (hf : f.IsPrimitive)
    {n d k p : ℕ} (hk : 0 < k) (hp : p.Prime) (hnd : ¬ p ∣ d)
    (hn : 1 + coeffRatioMax f + (d : ℝ) ≤ (n : ℝ))
    (heval : f.eval (n : ℤ) = (p : ℤ) ^ k * d ∨ f.eval (n : ℤ) = -((p : ℤ) ^ k * d))
    (hderiv : 1 < k → ¬ (p : ℤ) ∣ f.derivative.eval (n : ℤ)) :
    Irreducible f := by
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · exact absurd (dvd_zero p) hnd
    · exact hd_pos
  have hf_ne : f ≠ 0 := hf.ne_zero
  have hlead_pos : (0 : ℝ) < |(f.leadingCoeff : ℝ)| := by
    simpa [abs_pos] using leadingCoeff_ne_zero.mpr hf_ne
  set α : ℝ := 1 + coeffRatioMax f
  have hα : 0 < α := by
    have := coeffRatioMax_nonneg f
    linarith
  have hdom : ∑ i ∈ Finset.range f.natDegree, |(f.coeff i : ℝ)| * α ^ i <
      |(f.leadingCoeff : ℝ)| * α ^ f.natDegree := by
    rcases eq_or_lt_of_le (coeffRatioMax_nonneg f) with hH0 | hHpos
    · have hα_eq : α = 1 := by simp [α, ← hH0]
      have hzero : ∀ i ∈ Finset.range f.natDegree, |(f.coeff i : ℝ)| = 0 := by
        intro i hi
        have hle := coeff_div_leadingCoeff_abs_le_coeffRatioMax (Finset.mem_range.mp hi)
        rw [← hH0, abs_div] at hle
        have h0 : |(f.coeff i : ℝ)| / |(f.leadingCoeff : ℝ)| = 0 :=
          le_antisymm hle (div_nonneg (abs_nonneg _) hlead_pos.le)
        exact (div_eq_zero_iff.mp h0).resolve_right hlead_pos.ne'
      have hsum0 : ∑ i ∈ Finset.range f.natDegree, |(f.coeff i : ℝ)| * α ^ i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by rw [hzero i hi, zero_mul]
      rw [hsum0, hα_eq, one_pow, mul_one]
      exact hlead_pos
    · set H : ℝ := coeffRatioMax f
      have hcoeff_le : ∀ i ∈ Finset.range f.natDegree,
          |(f.coeff i : ℝ)| ≤ H * |(f.leadingCoeff : ℝ)| := by
        intro i hi
        have hle := coeff_div_leadingCoeff_abs_le_coeffRatioMax (Finset.mem_range.mp hi)
        rw [abs_div] at hle
        exact (div_le_iff₀ hlead_pos).mp hle
      have hsum_le : ∑ i ∈ Finset.range f.natDegree, |(f.coeff i : ℝ)| * α ^ i ≤
          H * |(f.leadingCoeff : ℝ)| * ∑ i ∈ Finset.range f.natDegree, α ^ i := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hpow_nonneg : 0 ≤ α ^ i := pow_nonneg hα.le i
        calc
          |(f.coeff i : ℝ)| * α ^ i ≤ (H * |(f.leadingCoeff : ℝ)|) * α ^ i :=
            mul_le_mul_of_nonneg_right (hcoeff_le i hi) hpow_nonneg
          _ = H * |(f.leadingCoeff : ℝ)| * α ^ i := by ring
      have hgeom : H * ∑ i ∈ Finset.range f.natDegree, α ^ i = α ^ f.natDegree - 1 := by
        have hH_eq : H = α - 1 := by simp [α, H]
        rw [hH_eq]
        exact mul_geom_sum α f.natDegree
      calc
        ∑ i ∈ Finset.range f.natDegree, |(f.coeff i : ℝ)| * α ^ i
            ≤ H * |(f.leadingCoeff : ℝ)| * ∑ i ∈ Finset.range f.natDegree, α ^ i := hsum_le
        _ = |(f.leadingCoeff : ℝ)| * (H * ∑ i ∈ Finset.range f.natDegree, α ^ i) := by ring
        _ = |(f.leadingCoeff : ℝ)| * (α ^ f.natDegree - 1) := by rw [hgeom]
        _ < |(f.leadingCoeff : ℝ)| * α ^ f.natDegree := by
              exact mul_lt_mul_of_pos_left (by linarith) hlead_pos
  have hcase : k = 1 ∨ Nat.Coprime (p ^ k) (f.derivative.eval (n : ℤ)).natAbs := by
    by_cases hk1 : k = 1
    · exact Or.inl hk1
    · refine Or.inr ?_
      have hk_gt : 1 < k := lt_of_le_of_ne hk (Ne.symm hk1)
      have hndvdZ := hderiv hk_gt
      have hndvd : ¬ p ∣ (f.derivative.eval (n : ℤ)).natAbs := by
        intro hdvd
        exact hndvdZ (Int.natCast_dvd.mpr hdvd)
      exact (hp.coprime_pow_of_not_dvd hndvd).symm
  exact irreducible_of_domCoeff_primePow_mul hf hα hdom hd hn hp hk heval hcase

end MainCriteria

end Papers.arxiv_2301_00107

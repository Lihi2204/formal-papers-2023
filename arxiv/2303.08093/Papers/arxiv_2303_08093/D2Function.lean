module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Nguyen, "A note on $\theta_2$",
   arXiv:2303.08093v1, https://arxiv.org/abs/2303.08093. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.LSeries.Estermann
public import PaperLib.NumberTheory.Sieve.Kloosterman
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.LSeries.Basic
public import Papers.arxiv_2303_08093.CharacterSums
import PaperLib.NumberTheory.DirichletCharacter.RamanujanSum
import PaperLib.NumberTheory.LSeries.HurwitzDirichlet
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.Linearity
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# The Kloosterman-Twisted Divisor Dirichlet Series $D_2(s; q, A)$

This module defines the Kloosterman-twisted divisor Dirichlet series
$$D_2(s; q, A) = \sum_{n=1}^{\infty} \frac{\tau_2(n)\,S(1, n A; q)}{n^s}$$
globally on $\mathbb{C}$ via Estermann's zeta function `LSeries.estermannZeta`, develops its
analytic continuation, polar structure, residue, vertical-strip polynomial growth, global finite
order after clearing the double pole at $s = 1$, and functional equations for general and prime
moduli, and establishes the prime-modulus Dirichlet $L$-function decomposition together with
explicit counterexamples documenting two verified statement discrepancies in the preprint's
prime-modulus character formula.

## Main declarations

- `D2`, `D2_def`, `D2_modOne`: global definition of $D_2(s; q, A)$ via Estermann's zeta function
  and reduction to $\zeta(s)^2$ at $q = 1$.
- `D2_eq_LSeries`, `D2_eq_tsum_of_one_lt_re`: Dirichlet series expansion on $\mathrm{Re}(s) > 1$.
- `differentiableAt_D2`, `meromorphicAt_D2_one`, `exists_norm_D2_le_on_strip`,
  `isFiniteOrder_update_sub_one_sq_mul_D2`: holomorphy away from $s = 1$, meromorphy at $s = 1$,
  uniform polynomial growth on vertical strips, and global finite order of the pole-cleared
  extension.
- `lemma_six_estermann_fe`, `lemma_six_estermann_polar`: Estermann's functional equation, polar
  part, and residue at $s = 1$.
- `lemma_seven_D2_polar_part`, `lemma_seven_D2_tendsto_sub_one_sq`, `lemma_seven_D2_residue`,
  `lemma_seven_D2_fe`: polar structure, residue, and functional equation for $D_2(s; q, A)$.
- `lemma_eight_D2_fe_prime`: prime-modulus specialization of the functional equation for
  $D_2(s; p, A)$.
- `D2_prime_eq_zeta_add_LFunction_sq_of_one_lt_re`, `D2_prime_eq_zeta_add_LFunction_sq`,
  `lemma_eleven_D2_prime_eq`: repaired prime-modulus character decomposition on
  $\mathrm{Re}(s) > 1$, analytic continuation to $\mathbb{C} \setminus \{1\}$, and
  functional-equation form.
- `lemma_eleven_paper_zeta_coeff_counterexample`, `lemma_eleven_paper_p_pow_counterexample`:
  explicit counterexamples at $(p, A, s) = (2, 1, 2)$ and $(p, A, s) = (3, 1, 3)$ refuting the two
  discrepancies in the preprint's prime-modulus character identity.

## Source correspondence (`arXiv:2303.08093v1`)

- `\label{lem:Estermann}`: `lemma_six_estermann_fe`,
  `lemma_six_estermann_polar`.
- `\label{lem:D2ACFE}`: `D2`,
  `D2_eq_tsum_of_one_lt_re`, `lemma_seven_D2_polar_part`, `lemma_seven_D2_tendsto_sub_one_sq`,
  `lemma_seven_D2_residue`, `lemma_seven_D2_fe`.
- `\label{eq:D2forqprime}`: `lemma_eight_D2_fe_prime`.
- `\label{eq:739b}`: `D2_prime_eq_zeta_add_LFunction_sq_of_one_lt_re`,
  `D2_prime_eq_zeta_add_LFunction_sq`, `lemma_eleven_D2_prime_eq`,
  `lemma_eleven_paper_zeta_coeff_counterexample`, `lemma_eleven_paper_p_pow_counterexample`.

## Formalization Notes (`arXiv:2303.08093v1`)

In the prime-modulus character decomposition, two discrepancies appear:
1. The principal-character contribution drops the Euler factor at $p$, writing $(p - 1)^{-1}
   \zeta(s)^2$ instead of $(1 - 2 p^{1 - s} + p^{1 - 2s})(p - 1)^{-1} \zeta(s)^2$ (refuted at
   $p = 2$, $A = 1$, $s = 2$ by `lemma_eleven_paper_zeta_coeff_counterexample`).
2. The primitive-character functional equation uses $p^{s - 1}$ in place of $p^{-s}$, producing
   overall factor $p^s (p - 1)^{-1}$ instead of $p^{1 - s} (p - 1)^{-1}$ (refuted at $p = 3$,
   $A = 1$, $s = 3$ by `lemma_eleven_paper_p_pow_counterexample`).
-/

public section

namespace Papers.arxiv_2303_08093

open Complex DirichletCharacter Filter Finset Topology

/-! ## Private helper lemmas -/

private lemma norm_stdAddChar {q : ℕ} [NeZero q] (x : ZMod q) :
    ‖ZMod.stdAddChar x‖ = 1 := by
  rw [← ZMod.stdExpChar_eq_stdAddChar]
  exact ZMod.norm_stdExpChar q x

private lemma sum_units_stdAddChar_neg (q : ℕ) [NeZero q] :
    ∑ a : (ZMod q)ˣ, ZMod.stdAddChar (-(a : ZMod q)) = (ArithmeticFunction.moebius q : ℂ) := by
  have h1 : ∑ a : (ZMod q)ˣ, ZMod.stdAddChar (-(a : ZMod q)) = ZMod.ramanujanSum q (-1) := by
    rw [ZMod.ramanujanSum_eq_sum_units]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    congr 1
    ring
  rw [h1, ZMod.ramanujanSum_neg, ZMod.ramanujanSum_one]

private lemma isUnit_neg_inv_mul {q : ℕ} [NeZero q] (a : (ZMod q)ˣ) {A : ZMod q}
    (hA : IsUnit A) : IsUnit ((-(a⁻¹ : (ZMod q)ˣ) : ZMod q) * A) := by
  have h1 : IsUnit ((-(a⁻¹ : (ZMod q)ˣ) : (ZMod q)ˣ) : ZMod q) := Units.isUnit (-a⁻¹)
  simpa [Units.val_neg] using h1.mul hA

private lemma tendsto_sum_finset {ι α : Type*} {l : Filter α} (S : Finset ι)
    {f : ι → α → ℂ} {L : ι → ℂ} (hf : ∀ i ∈ S, Tendsto (f i) l (𝓝 (L i))) :
    Tendsto (fun x ↦ ∑ i ∈ S, f i x) l (𝓝 (∑ i ∈ S, L i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert a S ha ih =>
    have h1 : Tendsto (f a) l (𝓝 (L a)) := hf a (Finset.mem_insert_self a S)
    have h2 : Tendsto (fun x ↦ ∑ i ∈ S, f i x) l (𝓝 (∑ i ∈ S, L i)) :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert ha] using h1.add h2

private lemma LSeriesSummable_divisors_card {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n : ℕ ↦ (n.divisors.card : ℂ)) s := by
  have h1 : LSeriesSummable (1 : ℕ → ℂ) s := LSeriesSummable_one_iff.mpr hs
  have hconv : LSeriesSummable (LSeries.convolution (1 : ℕ → ℂ) 1) s := h1.convolution h1
  have hfun : LSeries.convolution (1 : ℕ → ℂ) 1 = fun n : ℕ ↦ (n.divisors.card : ℂ) := by
    funext n
    simp only [LSeries.convolution_def, Pi.one_apply, mul_one, Finset.sum_const, nsmul_eq_mul]
    have hcard : n.divisorsAntidiagonal.card = n.divisors.card := by
      simpa using Nat.sum_divisorsAntidiagonal (fun _ _ ↦ (1 : ℕ)) (n := n)
    rw [hcard]
  rwa [hfun] at hconv

private lemma LSeriesSummable_divisors_card_mul_of_norm_le {g : ℕ → ℂ} {C : ℝ}
    (hg : ∀ n : ℕ, ‖g n‖ ≤ C) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n : ℕ ↦ (n.divisors.card : ℂ) * g n) s := by
  have hbase := (LSeriesSummable_divisors_card hs).norm
  have hC : 0 ≤ C := (norm_nonneg (g 0)).trans (hg 0)
  refine Summable.of_norm_bounded (hbase.mul_left C) fun n ↦ ?_
  by_cases hn : n = 0
  · subst hn
    simp [LSeries.term]
  · simp only [LSeries.term_of_ne_zero hn, norm_div, norm_mul]
    calc
      ‖(n.divisors.card : ℂ)‖ * ‖g n‖ / ‖(n : ℂ) ^ s‖
          ≤ ‖(n.divisors.card : ℂ)‖ * C / ‖(n : ℂ) ^ s‖ := by gcongr; exact hg n
      _ = C * (‖(n.divisors.card : ℂ)‖ / ‖(n : ℂ) ^ s‖) := by ring

private lemma summable_divisors_card_div {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ ↦ (n.divisors.card : ℂ) / (n : ℂ) ^ s) := by
  have h := LSeriesSummable_divisors_card hs
  refine h.congr fun n ↦ ?_
  by_cases hn : n = 0
  · subst hn
    simp [LSeries.term]
  · simp [LSeries.term_of_ne_zero hn]

private lemma summable_divisors_card_mul_div_of_norm_le {g : ℕ → ℂ} {C : ℝ}
    (hg : ∀ n : ℕ, ‖g n‖ ≤ C) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ ↦ ((n.divisors.card : ℂ) * g n) / (n : ℂ) ^ s) := by
  have h := LSeriesSummable_divisors_card_mul_of_norm_le hg hs
  refine h.congr fun n ↦ ?_
  by_cases hn : n = 0
  · subst hn
    simp [LSeries.term]
  · simp [LSeries.term_of_ne_zero hn]

private lemma tsum_divisors_card_div_eq_riemannZeta_sq {s : ℂ} (hs : 1 < s.re) :
    ∑' n : ℕ, (n.divisors.card : ℂ) / (n : ℂ) ^ s = riemannZeta s ^ 2 := by
  have h1 := LSeries.estermannZeta_modOne (0 : ZMod 1) s
  have h2 := LSeries.estermannZeta_eq_tsum_of_one_lt_re (0 : ZMod 1) hs
  rw [h1] at h2
  symm
  simpa only [mul_zero, AddChar.map_zero_eq_one, mul_one] using h2

private lemma isFiniteOrder_sum {ι : Type*} (S : Finset ι) {f : ι → ℂ → ℂ}
    (hf : ∀ i ∈ S, TauCeti.IsFiniteOrder (f i)) :
    TauCeti.IsFiniteOrder (fun s : ℂ ↦ ∑ i ∈ S, f i s) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have h1 : TauCeti.IsFiniteOrder (f a) := hf a (Finset.mem_insert_self a S)
    have h2 : TauCeti.IsFiniteOrder (fun s ↦ ∑ i ∈ S, f i s) :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert ha] using h1.add h2

private lemma meromorphicAt_finset_sum {ι : Type*} (S : Finset ι) {f : ι → ℂ → ℂ} {z₀ : ℂ}
    (hf : ∀ i ∈ S, MeromorphicAt (f i) z₀) :
    MeromorphicAt (fun s : ℂ ↦ ∑ i ∈ S, f i s) z₀ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have h1 : MeromorphicAt (f a) z₀ := hf a (Finset.mem_insert_self a S)
    have h2 : MeromorphicAt (fun s ↦ ∑ i ∈ S, f i s) z₀ :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hadd : MeromorphicAt (fun s ↦ f a s + ∑ i ∈ S, f i s) z₀ := h1.add h2
    simpa [Finset.sum_insert ha] using hadd

/-! ## 1. Definition and Basic Analytic Properties of $D_2(s; q, A)$ -/

/-- The Kloosterman-twisted divisor Dirichlet series $D_2(s; q, A) = \sum_{n=1}^\infty
\tau_2(n) S(1, nA; q) n^{-s}$, defined globally on $\mathbb{C}$ by its analytic continuation
$\sum_{a \in (\mathbb{Z}/q\mathbb{Z})^\times} e_q(-a) E_2(s; q, -a^{-1} A)$. -/
noncomputable def D2 (q : ℕ) [NeZero q] (A : ZMod q) (s : ℂ) : ℂ :=
  ∑ a : (ZMod q)ˣ, ZMod.stdAddChar (-(a : ZMod q)) *
    LSeries.estermannZeta q (-(a⁻¹ : (ZMod q)ˣ) * A) s

/-- Definitional unfolding of `D2`. -/
theorem D2_def (q : ℕ) [NeZero q] (A : ZMod q) (s : ℂ) :
    D2 q A s =
      ∑ a : (ZMod q)ˣ, ZMod.stdAddChar (-(a : ZMod q)) *
        LSeries.estermannZeta q (-(a⁻¹ : (ZMod q)ˣ) * A) s := by
  unfold D2
  rfl

/-- At modulus $q = 1$, $D_2(s; 1, A)$ reduces to $\zeta(s)^2$. -/
theorem D2_modOne (A : ZMod 1) (s : ℂ) : D2 1 A s = riemannZeta s ^ 2 := by
  rw [D2_def, ← Finset.singleton_eq_univ (1 : (ZMod 1)ˣ), Finset.sum_singleton,
    LSeries.estermannZeta_modOne]
  have h0 : (-((1 : (ZMod 1)ˣ) : ZMod 1)) = 0 := Subsingleton.elim _ _
  rw [h0, AddChar.map_zero_eq_one, one_mul]

/-- On $\mathrm{Re}(s) > 1$, $D_2(s; q, A)$ agrees with the Dirichlet series
$L(n \mapsto \tau_2(n)\,S(1, n A; q), s)$. -/
theorem D2_eq_LSeries {q : ℕ} [NeZero q] (A : ℤ) {s : ℂ} (hs : 1 < s.re) :
    D2 q (A : ZMod q) s =
      LSeries (fun n : ℕ ↦ (n.divisors.card : ℂ) * Int.kloostermanSum 1 (n * A) q) s := by
  rw [D2_def]
  let φ : (ZMod q)ˣ → ℕ → ℂ := fun a n ↦
    ZMod.stdAddChar (-(a : ZMod q)) *
      ((n.divisors.card : ℂ) *
        ZMod.stdAddChar ((n : ZMod q) * (-((a⁻¹ : (ZMod q)ˣ) : ZMod q) * (A : ZMod q))))
  have hsumm (a : (ZMod q)ˣ) : LSeriesSummable (φ a) s := by
    have hbase := LSeriesSummable_divisors_card_mul_of_norm_le
      (g := fun n ↦
        ZMod.stdAddChar ((n : ZMod q) * (-((a⁻¹ : (ZMod q)ˣ) : ZMod q) * (A : ZMod q))))
      (C := 1) (fun n ↦ (norm_stdAddChar _).le) hs
    exact hbase.smul (ZMod.stdAddChar (-(a : ZMod q)))
  have hterm (a : (ZMod q)ˣ) :
      ZMod.stdAddChar (-(a : ZMod q)) *
          LSeries.estermannZeta q (-(a⁻¹ : (ZMod q)ˣ) * (A : ZMod q)) s =
        LSeries (φ a) s := by
    rw [LSeries.estermannZeta_eq_LSeries _ hs, ← LSeries_smul]
    rfl
  simp_rw [hterm]
  rw [← LSeries_sum (f := φ) (S := Finset.univ) (fun a _ ↦ hsumm a)]
  congr 1
  funext n
  simp only [Finset.sum_apply, φ]
  have hfactor :
      ∑ a : (ZMod q)ˣ,
          ZMod.stdAddChar (-(a : ZMod q)) *
            ((n.divisors.card : ℂ) *
              ZMod.stdAddChar ((n : ZMod q) * (-((a⁻¹ : (ZMod q)ˣ) : ZMod q) * (A : ZMod q)))) =
        (n.divisors.card : ℂ) *
          ∑ a : (ZMod q)ˣ,
            ZMod.stdAddChar
              (-(a : ZMod q) + ((n * A : ℤ) : ZMod q) * (-((a⁻¹ : (ZMod q)ˣ) : ZMod q))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [mul_left_comm, ← AddChar.map_add_eq_mul]
    congr 2
    simp only [Int.cast_mul, Int.cast_natCast]
    ring
  rw [hfactor]
  congr 1
  rw [Int.kloostermanSum_eq_sum]
  refine Fintype.sum_equiv (Equiv.neg (ZMod q)ˣ) _ _ fun a ↦ ?_
  rw [ZMod.stdExpChar_eq_stdAddChar]
  simp only [Equiv.neg_apply, Units.val_neg, inv_neg, Int.cast_one, one_mul]

/-- On $\mathrm{Re}(s) > 1$, $D_2(s; q, A)$ equals the absolutely convergent series
$\sum_{n=1}^\infty \tau_2(n) S(1, n A; q) n^{-s}$. -/
theorem D2_eq_tsum_of_one_lt_re {q : ℕ} [NeZero q] (A : ℤ) {s : ℂ} (hs : 1 < s.re) :
    D2 q (A : ZMod q) s =
      ∑' n : ℕ, ((n.divisors.card : ℂ) * Int.kloostermanSum 1 (n * A) q) / (n : ℂ) ^ s := by
  rw [D2_eq_LSeries A hs, LSeries]
  congr 1 with n
  exact LSeries.term_of_ne_zero' (ne_zero_of_one_lt_re hs) _ _

/-- $D_2(\cdot; q, A)$ is complex-differentiable at every $s \ne 1$. -/
theorem differentiableAt_D2 {q : ℕ} [NeZero q] (A : ZMod q) {s : ℂ} (hs : s ≠ 1) :
    DifferentiableAt ℂ (D2 q A) s := by
  have hfn : D2 q A = fun z ↦
      ∑ a : (ZMod q)ˣ, ZMod.stdAddChar (-(a : ZMod q)) *
        LSeries.estermannZeta q (-(a⁻¹ : (ZMod q)ˣ) * A) z :=
    funext (D2_def q A)
  rw [hfn]
  exact DifferentiableAt.fun_sum fun a _ ↦
    (LSeries.differentiableAt_estermannZeta _ hs).const_mul _

/-- For every $q \ge 1$ and unit $A \in (\mathbb{Z}/q\mathbb{Z})^\times$, $D_2(\cdot; q, A)$ is
meromorphic at $s = 1$. -/
theorem meromorphicAt_D2_one {q : ℕ} [NeZero q] {A : ZMod q} (hA : IsUnit A) :
    MeromorphicAt (D2 q A) 1 := by
  have hfn : D2 q A = fun z ↦
      ∑ a : (ZMod q)ˣ, ZMod.stdAddChar (-(a : ZMod q)) *
        LSeries.estermannZeta q (-(a⁻¹ : (ZMod q)ˣ) * A) z :=
    funext (D2_def q A)
  rw [hfn]
  refine meromorphicAt_finset_sum Finset.univ fun a _ ↦ ?_
  have hunit : IsUnit ((-(a⁻¹ : (ZMod q)ˣ) : ZMod q) * A) := isUnit_neg_inv_mul a hA
  exact (analyticAt_const.meromorphicAt).mul (LSeries.meromorphicAt_estermannZeta_one hunit)

/-- Uniform polynomial growth of $D_2(s; q, A)$ on vertical strips
$\{a \le \mathrm{Re}(s) \le b,\; |\mathrm{Im}(s)| \ge 1\}$. -/
theorem exists_norm_D2_le_on_strip (q : ℕ) [NeZero q] (A : ZMod q) (a b : ℝ) :
    ∃ C K : ℝ, 0 < C ∧ 0 ≤ K ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b → 1 ≤ |s.im| →
      ‖D2 q A s‖ ≤ C * (1 + |s.im|) ^ K := by
  classical
  have hterm (u : (ZMod q)ˣ) :
      ∃ C K : ℝ, 0 < C ∧ 0 ≤ K ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b → 1 ≤ |s.im| →
        ‖ZMod.stdAddChar (-(u : ZMod q)) *
          LSeries.estermannZeta q (-(u⁻¹ : (ZMod q)ˣ) * A) s‖ ≤ C * (1 + |s.im|) ^ K := by
    obtain ⟨C, K, hC, hK, hbd⟩ :=
      LSeries.exists_norm_estermannZeta_le_on_strip q (-(u⁻¹ : (ZMod q)ˣ) * A) a b
    refine ⟨C, K, hC, hK, fun s hsa hsb him ↦ ?_⟩
    rw [norm_mul, norm_stdAddChar, one_mul]
    exact hbd s hsa hsb him
  choose Cu Ku hCu hKu hbd using hterm
  have hne : (Finset.univ : Finset (ZMod q)ˣ).Nonempty := ⟨1, Finset.mem_univ 1⟩
  let C_tot : ℝ := ∑ u : (ZMod q)ˣ, Cu u
  let K_tot : ℝ := Finset.univ.sup' hne Ku
  have hC_pos : 0 < C_tot := Finset.sum_pos (fun u _ ↦ hCu u) hne
  have hK_nonneg : 0 ≤ K_tot := (hKu 1).trans (Finset.le_sup' Ku (Finset.mem_univ 1))
  refine ⟨C_tot, K_tot, hC_pos, hK_nonneg, fun s hsa hsb him ↦ ?_⟩
  rw [D2_def]
  calc
    ‖∑ u : (ZMod q)ˣ,
        ZMod.stdAddChar (-(u : ZMod q)) *
          LSeries.estermannZeta q (-(u⁻¹ : (ZMod q)ˣ) * A) s‖
        ≤ ∑ u : (ZMod q)ˣ,
            ‖ZMod.stdAddChar (-(u : ZMod q)) *
              LSeries.estermannZeta q (-(u⁻¹ : (ZMod q)ˣ) * A) s‖ :=
          norm_sum_le _ _
    _ ≤ ∑ u : (ZMod q)ˣ, Cu u * (1 + |s.im|) ^ K_tot := by
          refine Finset.sum_le_sum fun u _ ↦ (hbd u s hsa hsb him).trans ?_
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg s.im])
              (Finset.le_sup' Ku (Finset.mem_univ u)))
            (hCu u).le
    _ = C_tot * (1 + |s.im|) ^ K_tot := by rw [← Finset.sum_mul]

/-- Global finite order of the pole-cleared function $s \mapsto (s - 1)^2 D_2(s; q, A)$ extended
by $\mu(q) / q$ at $s = 1$. -/
theorem isFiniteOrder_update_sub_one_sq_mul_D2 {q : ℕ} [NeZero q] {A : ZMod q} (hA : IsUnit A) :
    TauCeti.IsFiniteOrder
      (Function.update (fun s : ℂ ↦ (s - 1) ^ 2 * D2 q A s) 1
        ((ArithmeticFunction.moebius q : ℂ) / (q : ℂ))) := by
  let F : (ZMod q)ˣ → ℂ → ℂ := fun a ↦
    fun s ↦ ZMod.stdAddChar (-(a : ZMod q)) *
      Function.update (fun z : ℂ ↦ (z - 1) ^ 2 *
        LSeries.estermannZeta q (-(a⁻¹ : (ZMod q)ˣ) * A) z) 1 ((q : ℂ)⁻¹) s
  have hord : TauCeti.IsFiniteOrder (fun s : ℂ ↦ ∑ a : (ZMod q)ˣ, F a s) := by
    refine isFiniteOrder_sum Finset.univ fun a _ ↦ ?_
    exact (TauCeti.isFiniteOrder_const _).mul
      (LSeries.isFiniteOrder_update_sub_one_sq_mul_estermannZeta (isUnit_neg_inv_mul a hA))
  have hfun :
      Function.update (fun s : ℂ ↦ (s - 1) ^ 2 * D2 q A s) 1
        ((ArithmeticFunction.moebius q : ℂ) / (q : ℂ)) =
        fun s : ℂ ↦ ∑ a : (ZMod q)ˣ, F a s := by
    funext s
    rcases eq_or_ne s 1 with rfl | hs
    · simp only [Function.update_self, F, ← Finset.sum_mul, sum_units_stdAddChar_neg,
        div_eq_mul_inv]
    · simp only [Function.update_of_ne hs, F, D2_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      ring
  rwa [hfun]

/-! ## 2. Lemma 6: Estermann's Zeta Function -/

/-- Functional equation of Estermann's zeta function $E_2(1 - s; q, A)$ for $q \ge 1$ and
$A \in (\mathbb{Z}/q\mathbb{Z})^\times$. -/
theorem lemma_six_estermann_fe {q : ℕ} [NeZero q] {A : ZMod q} (hA : IsUnit A) {s : ℂ}
    (hs : ∀ n : ℕ, s ≠ -n) (hs1 : s ≠ 1) :
    LSeries.estermannZeta q A (1 - s) =
      2 * LSeries.estermannG (1 - s) ^ 2 * (q : ℂ) ^ (2 * s - 1) *
        (Complex.cos (Real.pi * (1 - s)) * LSeries.estermannZeta q (-A⁻¹) s -
          LSeries.estermannZeta q A⁻¹ s) :=
  LSeries.estermannZeta_one_sub hA hs hs1

/-- Polar decomposition, double-pole leading coefficient $q^{-1}$, and residue
$2 q^{-1} (\gamma - \log q)$ of Estermann's zeta function $E_2(s; q, A)$ at $s = 1$. -/
theorem lemma_six_estermann_polar {q : ℕ} [NeZero q] {A : ZMod q} (hA : IsUnit A) :
    (∃ L : ℂ,
      Tendsto (fun s : ℂ ↦ LSeries.estermannZeta q A s - (q : ℂ) ^ (1 - 2 * s) * riemannZeta s ^ 2)
        (𝓝[≠] 1) (𝓝 L)) ∧
      Tendsto (fun s : ℂ ↦ (s - 1) ^ 2 * LSeries.estermannZeta q A s) (𝓝[≠] 1) (𝓝 ((q : ℂ)⁻¹)) ∧
      TauCeti.Contour.residue (LSeries.estermannZeta q A) 1 =
        2 * (q : ℂ)⁻¹ * ((Real.eulerMascheroniConstant : ℂ) - Complex.log (q : ℂ)) :=
  ⟨LSeries.tendsto_estermannZeta_sub_polarPart hA,
    LSeries.tendsto_sub_one_sq_mul_estermannZeta hA,
    LSeries.residue_estermannZeta_one hA⟩

/-! ## 3. Lemma 7: Polar Structure, Residue, and Functional Equation of $D_2(s; q, A)$ -/

/-- Polar part of $D_2(s; q, A)$ at $s = 1$: for $q \ge 1$ and
$A \in (\mathbb{Z}/q\mathbb{Z})^\times$, $D_2(s; q, A) - \mu(q) q^{1 - 2s} \zeta(s)^2$ has a
finite limit as $s \to 1$. -/
theorem lemma_seven_D2_polar_part {q : ℕ} [NeZero q] {A : ZMod q} (hA : IsUnit A) :
    ∃ L : ℂ,
      Tendsto
        (fun s : ℂ ↦
          D2 q A s - (ArithmeticFunction.moebius q : ℂ) * (q : ℂ) ^ (1 - 2 * s) * riemannZeta s ^ 2)
        (𝓝[≠] 1) (𝓝 L) := by
  have hterm (a : (ZMod q)ˣ) :
      ∃ L : ℂ,
        Tendsto
          (fun s : ℂ ↦
            LSeries.estermannZeta q (-(a⁻¹ : (ZMod q)ˣ) * A) s -
              (q : ℂ) ^ (1 - 2 * s) * riemannZeta s ^ 2)
          (𝓝[≠] 1) (𝓝 L) :=
    LSeries.tendsto_estermannZeta_sub_polarPart (isUnit_neg_inv_mul a hA)
  choose La hLa using hterm
  refine ⟨∑ a : (ZMod q)ˣ, ZMod.stdAddChar (-(a : ZMod q)) * La a, ?_⟩
  have hsum :
      Tendsto
        (fun s : ℂ ↦
          ∑ a : (ZMod q)ˣ,
            ZMod.stdAddChar (-(a : ZMod q)) *
              (LSeries.estermannZeta q (-(a⁻¹ : (ZMod q)ˣ) * A) s -
                (q : ℂ) ^ (1 - 2 * s) * riemannZeta s ^ 2))
        (𝓝[≠] 1) (𝓝 (∑ a : (ZMod q)ˣ, ZMod.stdAddChar (-(a : ZMod q)) * La a)) :=
    tendsto_sum_finset Finset.univ fun a _ ↦ (hLa a).const_mul _
  refine hsum.congr fun s ↦ ?_
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, D2_def, sum_units_stdAddChar_neg]
  ring

/-- Double-pole leading coefficient of $D_2(s; q, A)$ at $s = 1$:
$(s - 1)^2 D_2(s; q, A) \to \mu(q) / q$ as $s \to 1$. -/
theorem lemma_seven_D2_tendsto_sub_one_sq {q : ℕ} [NeZero q] {A : ZMod q} (hA : IsUnit A) :
    Tendsto (fun s : ℂ ↦ (s - 1) ^ 2 * D2 q A s) (𝓝[≠] 1)
      (𝓝 ((ArithmeticFunction.moebius q : ℂ) / (q : ℂ))) := by
  have hsum :
      Tendsto
        (fun s : ℂ ↦
          ∑ a : (ZMod q)ˣ,
            ZMod.stdAddChar (-(a : ZMod q)) *
              ((s - 1) ^ 2 * LSeries.estermannZeta q (-(a⁻¹ : (ZMod q)ˣ) * A) s))
        (𝓝[≠] 1) (𝓝 (∑ a : (ZMod q)ˣ, ZMod.stdAddChar (-(a : ZMod q)) * (q : ℂ)⁻¹)) :=
    tendsto_sum_finset Finset.univ fun a _ ↦
      (LSeries.tendsto_sub_one_sq_mul_estermannZeta (isUnit_neg_inv_mul a hA)).const_mul _
  have hlim : ∑ a : (ZMod q)ˣ, ZMod.stdAddChar (-(a : ZMod q)) * (q : ℂ)⁻¹ =
      (ArithmeticFunction.moebius q : ℂ) / (q : ℂ) := by
    rw [← Finset.sum_mul, sum_units_stdAddChar_neg, div_eq_mul_inv]
  rw [hlim] at hsum
  refine hsum.congr fun s ↦ ?_
  rw [D2_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  ring

/-- Residue of $D_2(s; q, A)$ at $s = 1$: for $q \ge 1$ and $A \in (\mathbb{Z}/q\mathbb{Z})^\times$,
$\mathrm{Res}_{s=1} D_2(s; q, A) = 2 \mu(q) q^{-1} (\gamma - \log q)$. -/
theorem lemma_seven_D2_residue {q : ℕ} [NeZero q] {A : ZMod q} (hA : IsUnit A) :
    TauCeti.Contour.residue (D2 q A) 1 =
      2 * (ArithmeticFunction.moebius q : ℂ) * (q : ℂ)⁻¹ *
        ((Real.eulerMascheroniConstant : ℂ) - Complex.log (q : ℂ)) := by
  have hfn : D2 q A = ∑ a : (ZMod q)ˣ,
      (fun s : ℂ ↦ ZMod.stdAddChar (-(a : ZMod q)) *
        LSeries.estermannZeta q (-(a⁻¹ : (ZMod q)ˣ) * A) s) := by
    funext s
    simp [D2_def]
  rw [hfn, TauCeti.Contour.residue_sum Finset.univ]
  · simp_rw [TauCeti.Contour.residue_const_mul]
    have hres :
        ∑ a : (ZMod q)ˣ,
            ZMod.stdAddChar (-(a : ZMod q)) *
              TauCeti.Contour.residue (LSeries.estermannZeta q (-(a⁻¹ : (ZMod q)ˣ) * A)) 1 =
          ∑ a : (ZMod q)ˣ,
            ZMod.stdAddChar (-(a : ZMod q)) *
              (2 * (q : ℂ)⁻¹ * ((Real.eulerMascheroniConstant : ℂ) - Complex.log (q : ℂ))) :=
      Finset.sum_congr rfl fun a _ ↦ by
        rw [LSeries.residue_estermannZeta_one (isUnit_neg_inv_mul a hA)]
    rw [hres, ← Finset.sum_mul, sum_units_stdAddChar_neg]
    ring
  · intro a _
    exact (analyticAt_const.meromorphicAt).mul
      (LSeries.meromorphicAt_estermannZeta_one (isUnit_neg_inv_mul a hA))

private lemma ramanujanSum_intCast_eq_sum_divisors (q : ℕ) [NeZero q] (m : ℤ) :
    ZMod.ramanujanSum q (m : ZMod q) =
      ∑ d ∈ q.divisors, if (d : ℤ) ∣ m then (d : ℂ) * (ArithmeticFunction.moebius (q / d) : ℂ)
        else 0 := by
  classical
  rw [ZMod.ramanujanSum_intCast_eq_intRamanujanSum, ZMod.intRamanujanSum_def, Int.cast_sum,
    ← Finset.sum_filter]
  have hfilt : q.divisors.filter (fun d : ℕ ↦ (d : ℤ) ∣ m) = (Int.gcd m q).divisors := by
    have hgcd_ne : m.natAbs.gcd q ≠ 0 := Nat.gcd_ne_zero_right (NeZero.ne q)
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Int.gcd_def, Int.natAbs_natCast,
      Nat.dvd_gcd_iff, Int.ofNat_dvd_left, NeZero.ne q, hgcd_ne, ne_eq, not_false_eq_true, and_true]
    tauto
  rw [hfilt]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  push_cast
  rfl

private lemma sum_units_stdAddChar_neg_mul_estermannZeta {q : ℕ} [NeZero q] (B : ℤ)
    (uB : (ZMod q)ˣ) (huB : (uB : ZMod q) = (B : ZMod q)) {w : ℂ} (hw : 1 < w.re) :
    ∑ a : (ZMod q)ˣ,
        ZMod.stdAddChar (-(a : ZMod q)) *
          LSeries.estermannZeta q ((a : ZMod q) * ((uB⁻¹ : (ZMod q)ˣ) : ZMod q)) w =
      ∑ d ∈ q.divisors,
        (d : ℂ) * (ArithmeticFunction.moebius (q / d) : ℂ) *
          ∑' n : ℕ, if (n : ZMod d) = (B : ZMod d) then
            (n.divisors.card : ℂ) / (n : ℂ) ^ w else 0 := by
  have hsumm_a (a : (ZMod q)ˣ) :
      Summable (fun n : ℕ ↦
        ZMod.stdAddChar (-(a : ZMod q)) *
          (((n.divisors.card : ℂ) *
            ZMod.stdAddChar ((n : ZMod q) * ((a : ZMod q) * ((uB⁻¹ : (ZMod q)ˣ) : ZMod q)))) /
            (n : ℂ) ^ w)) := by
    refine (summable_divisors_card_mul_div_of_norm_le
      (g := fun n ↦
        ZMod.stdAddChar ((n : ZMod q) * ((a : ZMod q) * ((uB⁻¹ : (ZMod q)ˣ) : ZMod q))))
      (C := 1) (fun n ↦ (norm_stdAddChar _).le) hw).mul_left _
  have h1 :
      ∑ a : (ZMod q)ˣ,
          ZMod.stdAddChar (-(a : ZMod q)) *
            LSeries.estermannZeta q ((a : ZMod q) * ((uB⁻¹ : (ZMod q)ˣ) : ZMod q)) w =
        ∑' n : ℕ,
          ∑ a : (ZMod q)ˣ,
            ZMod.stdAddChar (-(a : ZMod q)) *
              (((n.divisors.card : ℂ) *
                ZMod.stdAddChar ((n : ZMod q) * ((a : ZMod q) * ((uB⁻¹ : (ZMod q)ˣ) : ZMod q)))) /
                (n : ℂ) ^ w) := by
    rw [Summable.tsum_finsetSum (fun a _ ↦ hsumm_a a)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [LSeries.estermannZeta_eq_tsum_of_one_lt_re _ hw, tsum_mul_left]
  rw [h1]
  have hinner (n : ℕ) :
      ∑ a : (ZMod q)ˣ,
          ZMod.stdAddChar (-(a : ZMod q)) *
            (((n.divisors.card : ℂ) *
              ZMod.stdAddChar ((n : ZMod q) * ((a : ZMod q) * ((uB⁻¹ : (ZMod q)ˣ) : ZMod q)))) /
              (n : ℂ) ^ w) =
        ∑ d ∈ q.divisors,
          (d : ℂ) * (ArithmeticFunction.moebius (q / d) : ℂ) *
            (if (n : ZMod d) = (B : ZMod d) then (n.divisors.card : ℂ) / (n : ℂ) ^ w else 0) := by
    have hpull :
        ∑ a : (ZMod q)ˣ,
            ZMod.stdAddChar (-(a : ZMod q)) *
              (((n.divisors.card : ℂ) *
                ZMod.stdAddChar ((n : ZMod q) * ((a : ZMod q) * ((uB⁻¹ : (ZMod q)ˣ) : ZMod q)))) /
                (n : ℂ) ^ w) =
          ((n.divisors.card : ℂ) / (n : ℂ) ^ w) *
            ZMod.ramanujanSum q ((n : ZMod q) * ((uB⁻¹ : (ZMod q)ˣ) : ZMod q) - 1) := by
      rw [ZMod.ramanujanSum_eq_sum_units, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hchar :
          ZMod.stdAddChar (-(a : ZMod q)) *
              ZMod.stdAddChar ((n : ZMod q) * ((a : ZMod q) * ((uB⁻¹ : (ZMod q)ˣ) : ZMod q))) =
            ZMod.stdAddChar
              (((n : ZMod q) * ((uB⁻¹ : (ZMod q)ˣ) : ZMod q) - 1) * (a : ZMod q)) := by
        rw [← AddChar.map_add_eq_mul]
        congr 1
        ring
      calc
        ZMod.stdAddChar (-(a : ZMod q)) *
            (((n.divisors.card : ℂ) *
              ZMod.stdAddChar ((n : ZMod q) * ((a : ZMod q) * ((uB⁻¹ : (ZMod q)ˣ) : ZMod q)))) /
              (n : ℂ) ^ w)
            = ((n.divisors.card : ℂ) / (n : ℂ) ^ w) *
                (ZMod.stdAddChar (-(a : ZMod q)) *
                  ZMod.stdAddChar
                    ((n : ZMod q) * ((a : ZMod q) * ((uB⁻¹ : (ZMod q)ˣ) : ZMod q)))) := by ring
        _ = _ := by rw [hchar]
    rw [hpull, ← ZMod.ramanujanSum_unit_mul uB]
    have harg : (uB : ZMod q) * ((n : ZMod q) * ((uB⁻¹ : (ZMod q)ˣ) : ZMod q) - 1) =
        (((n : ℤ) - B : ℤ) : ZMod q) := by
      rw [mul_sub, mul_one, mul_left_comm, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        mul_one, huB, Int.cast_sub, Int.cast_natCast]
    rw [harg, ramanujanSum_intCast_eq_sum_divisors q ((n : ℤ) - B), Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have hdvd_iff : (d : ℤ) ∣ ((n : ℤ) - B) ↔ (n : ZMod d) = (B : ZMod d) := by
      have h := ZMod.intCast_eq_intCast_iff_dvd_sub B (n : ℤ) d
      rw [Int.cast_natCast] at h
      exact h.symm.trans eq_comm
    by_cases hcond : (n : ZMod d) = (B : ZMod d)
    · rw [ite_eq_left (hdvd_iff.mpr hcond), ite_eq_left hcond]; ring
    · rw [ite_eq_right (mt hdvd_iff.mp hcond), ite_eq_right hcond, mul_zero, mul_zero]
  simp_rw [hinner]
  have hsumm_d (d : ℕ) :
      Summable (fun n : ℕ ↦
        (d : ℂ) * (ArithmeticFunction.moebius (q / d) : ℂ) *
          (if (n : ZMod d) = (B : ZMod d) then (n.divisors.card : ℂ) / (n : ℂ) ^ w else 0)) := by
    have h0 :
        Summable (fun n : ℕ ↦
          if (n : ZMod d) = (B : ZMod d) then (n.divisors.card : ℂ) / (n : ℂ) ^ w else 0) := by
      refine Summable.of_norm_bounded (summable_divisors_card_div hw).norm fun n ↦ ?_
      split_ifs
      · exact le_rfl
      · simp only [norm_zero]; exact norm_nonneg _
    exact h0.mul_left _
  rw [Summable.tsum_finsetSum (fun d _ ↦ hsumm_d d)]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [tsum_mul_left]

/-- Functional equation for $D_2(s; q, A)$ on $\mathrm{Re}(s) < 0$, expressing $D_2(s; q, A)$ in
terms of divisor Dirichlet series restricted to residue classes $\pm A \pmod d$ for $d \mid q$. -/
theorem lemma_seven_D2_fe {q : ℕ} [NeZero q] {A : ℤ} (hA : IsUnit (A : ZMod q))
    {s : ℂ} (hs : s.re < 0) :
    D2 q (A : ZMod q) s =
      2 * LSeries.estermannG s ^ 2 * (q : ℂ) ^ (1 - 2 * s) *
        ∑ d ∈ q.divisors,
          (d : ℂ) * (ArithmeticFunction.moebius (q / d) : ℂ) *
            (Complex.cos (Real.pi * s) *
                (∑' n : ℕ, if (n : ZMod d) = (A : ZMod d) then
                  (n.divisors.card : ℂ) / (n : ℂ) ^ (1 - s) else 0) -
              ∑' n : ℕ, if (n : ZMod d) = (-A : ZMod d) then
                (n.divisors.card : ℂ) / (n : ℂ) ^ (1 - s) else 0) := by
  obtain ⟨uA, huA⟩ := hA
  have hs0 : s ≠ 0 := fun h ↦ by rw [h, zero_re] at hs; exact lt_irrefl _ hs
  have h1s : ∀ n : ℕ, 1 - s ≠ -n := fun n h ↦ by
    have hre := congrArg Complex.re h
    simp only [sub_re, one_re, neg_re, natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hw : 1 < (1 - s).re := by simp only [sub_re, one_re]; linarith
  have hfe_step :
      D2 q (A : ZMod q) s =
        2 * LSeries.estermannG s ^ 2 * (q : ℂ) ^ (1 - 2 * s) *
          (Complex.cos (Real.pi * s) *
              (∑ a : (ZMod q)ˣ,
                ZMod.stdAddChar (-(a : ZMod q)) *
                  LSeries.estermannZeta q ((a : ZMod q) * ((uA⁻¹ : (ZMod q)ˣ) : ZMod q)) (1 - s)) -
            ∑ a : (ZMod q)ˣ,
              ZMod.stdAddChar (-(a : ZMod q)) *
                LSeries.estermannZeta q
                  ((a : ZMod q) * (((-uA)⁻¹ : (ZMod q)ˣ) : ZMod q)) (1 - s)) := by
    rw [D2_def]
    have hterm (a : (ZMod q)ˣ) :
        ZMod.stdAddChar (-(a : ZMod q)) *
            LSeries.estermannZeta q (-(a⁻¹ : (ZMod q)ˣ) * (A : ZMod q)) s =
          2 * LSeries.estermannG s ^ 2 * (q : ℂ) ^ (1 - 2 * s) *
            (Complex.cos (Real.pi * s) *
                (ZMod.stdAddChar (-(a : ZMod q)) *
                  LSeries.estermannZeta q
                    ((a : ZMod q) * ((uA⁻¹ : (ZMod q)ˣ) : ZMod q)) (1 - s)) -
              ZMod.stdAddChar (-(a : ZMod q)) *
                LSeries.estermannZeta q
                  ((a : ZMod q) * (((-uA)⁻¹ : (ZMod q)ˣ) : ZMod q)) (1 - s)) := by
      let u : (ZMod q)ˣ := -(a⁻¹ * uA)
      have hu_val : (u : ZMod q) = -((a⁻¹ : (ZMod q)ˣ) : ZMod q) * (A : ZMod q) := by
        simp [u, huA, Units.val_neg]
      have hu_inv : ((u : ZMod q))⁻¹ = (a : ZMod q) * (((-uA)⁻¹ : (ZMod q)ˣ) : ZMod q) := by
        rw [ZMod.inv_coe_unit]
        simp [u, mul_inv_rev, Units.val_neg, mul_comm]
      have hu_neg_inv : -((u : ZMod q))⁻¹ = (a : ZMod q) * ((uA⁻¹ : (ZMod q)ˣ) : ZMod q) := by
        rw [hu_inv]
        simp [Units.val_neg]
      have hfe := LSeries.estermannZeta_eq_one_sub u.isUnit h1s hs0
      rw [hu_neg_inv, hu_inv, hu_val] at hfe
      rw [hfe]
      ring
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hfe_step,
    sum_units_stdAddChar_neg_mul_estermannZeta A uA huA hw,
    sum_units_stdAddChar_neg_mul_estermannZeta (-A) (-uA) (by simp [huA]) hw]
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  simp only [Int.cast_neg]
  ring

/-! ## 4. Lemma 8: Prime-Modulus Specialization of the Functional Equation -/

/-- Prime-modulus specialization of the functional equation for $D_2(s; p, A)$ on
$\mathrm{Re}(s) < 0$. -/
theorem lemma_eight_D2_fe_prime {p : ℕ} [Fact p.Prime] {A : ℤ} (hA : ¬ (p : ℤ) ∣ A)
    {s : ℂ} (hs : s.re < 0) :
    D2 p (A : ZMod p) s =
      2 * LSeries.estermannG s ^ 2 * (p : ℂ) ^ (1 - 2 * s) *
        ((p : ℂ) *
            (Complex.cos (Real.pi * s) *
                (∑' n : ℕ, if (n : ZMod p) = (A : ZMod p) then
                  (n.divisors.card : ℂ) / (n : ℂ) ^ (1 - s) else 0) -
              ∑' n : ℕ, if (n : ZMod p) = (-A : ZMod p) then
                (n.divisors.card : ℂ) / (n : ℂ) ^ (1 - s) else 0) -
          (Complex.cos (Real.pi * s) - 1) * riemannZeta (1 - s) ^ 2) := by
  have hp : p.Prime := Fact.out
  have hA0 : (A : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd A p).mp hA
  have hA_unit : IsUnit (A : ZMod p) := IsUnit.mk0 (A : ZMod p) hA0
  have hw : 1 < (1 - s).re := by simp only [sub_re, one_re]; linarith
  rw [lemma_seven_D2_fe hA_unit hs, hp.divisors, Finset.sum_pair hp.ne_one.symm,
    Nat.div_one, Nat.div_self hp.pos, ArithmeticFunction.moebius_apply_prime hp,
    ArithmeticFunction.moebius_apply_one]
  have hsub1 (x : ZMod 1) :
      (∑' n : ℕ, if (n : ZMod 1) = x then
          (n.divisors.card : ℂ) / (n : ℂ) ^ (1 - s) else 0) =
        riemannZeta (1 - s) ^ 2 := by
    have heq : ∀ n : ℕ, (n : ZMod 1) = x := fun _ ↦ Subsingleton.elim _ _
    simp only [heq, ↓reduceIte]
    exact tsum_divisors_card_div_eq_riemannZeta_sq hw
  rw [hsub1 (A : ZMod 1), hsub1 (-(A : ZMod 1))]
  push_cast
  ring

/-! ## 5. Lemma 11: Prime-Modulus Character Decomposition and Counterexamples -/

private lemma norm_dirichletChar_le_one {p : ℕ} [NeZero p] (χ : DirichletCharacter ℂ p)
    (x : ZMod p) : ‖χ x‖ ≤ 1 := by
  by_cases hu : IsUnit x
  · obtain ⟨u, rfl⟩ := hu
    have hpow : (χ (u : ZMod p)) ^ Fintype.card (ZMod p)ˣ = 1 := by
      rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
    have hnorm : ‖χ (u : ZMod p)‖ ^ Fintype.card (ZMod p)ˣ = 1 := by
      rw [← norm_pow, hpow, norm_one]
    have hcard : 0 < Fintype.card (ZMod p)ˣ := Fintype.card_pos_iff.mpr ⟨1⟩
    by_contra hgt
    push Not at hgt
    have hpow_gt : 1 < ‖χ (u : ZMod p)‖ ^ Fintype.card (ZMod p)ˣ := one_lt_pow₀ hgt hcard.ne'
    linarith
  · rw [MulChar.map_nonunit _ hu, norm_zero]
    exact zero_le_one

private lemma LSeries_divisors_card_mul_char {p : ℕ} [NeZero p] (χ : DirichletCharacter ℂ p)
    {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n : ℕ ↦ (n.divisors.card : ℂ) * χ (n : ZMod p)) s = χ.LFunction s ^ 2 := by
  have hsum : LSeriesSummable (fun n : ℕ ↦ χ (n : ZMod p)) s :=
    ZMod.LSeriesSummable_of_one_lt_re (fun x : ZMod p ↦ χ x) hs
  have hL : χ.LFunction s = LSeries (fun n : ℕ ↦ χ (n : ZMod p)) s :=
    DirichletCharacter.LFunction_eq_LSeries χ hs
  rw [sq, hL, ← LSeries_convolution' hsum hsum]
  congr 1
  funext n
  simp only [LSeries.convolution_def]
  have hterm :
      ∑ d ∈ n.divisorsAntidiagonal, χ (d.1 : ZMod p) * χ (d.2 : ZMod p) =
        ∑ _d ∈ n.divisorsAntidiagonal, χ (n : ZMod p) := by
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [← map_mul, ← Nat.cast_mul, (Nat.mem_divisorsAntidiagonal.mp hd).1]
  have hcard : n.divisorsAntidiagonal.card = n.divisors.card := by
    simpa using Nat.sum_divisorsAntidiagonal (fun _ _ ↦ (1 : ℕ)) (n := n)
  rw [hterm, Finset.sum_const, nsmul_eq_mul, hcard]

private lemma LFunction_one_prime_of_one_lt_re {p : ℕ} [Fact p.Prime] {s : ℂ} (hs : 1 < s.re) :
    (1 : DirichletCharacter ℂ p).LFunction s = (1 - (p : ℂ) ^ (-s)) * riemannZeta s := by
  have hp : p.Prime := Fact.out
  have h1 : LSeriesSummable (1 : ℕ → ℂ) s := LSeriesSummable_one_iff.mpr hs
  have hmul : LSeriesSummable (fun n : ℕ ↦ if p ∣ n then (1 : ℂ) else 0) s := by
    refine Summable.of_norm_bounded h1.norm fun n ↦ ?_
    by_cases hn : n = 0
    · subst hn; simp [LSeries.term]
    · simp only [LSeries.term_of_ne_zero hn, Pi.one_apply, norm_div]
      split_ifs <;> simp
  have hchar : (fun n : ℕ ↦ (1 : DirichletCharacter ℂ p) (n : ZMod p)) =
      (1 : ℕ → ℂ) - (fun n : ℕ ↦ if p ∣ n then (1 : ℂ) else 0) := by
    funext n
    simp only [Pi.sub_apply, Pi.one_apply]
    by_cases hpn : p ∣ n
    · have hn0 : (n : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff n p).mpr hpn
      rw [ite_eq_left hpn, hn0, MulChar.map_nonunit _ not_isUnit_zero, sub_self]
    · have hn0 : (n : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff n p).mp hpn
      rw [ite_eq_right hpn, MulChar.one_apply (IsUnit.mk0 (n : ZMod p) hn0), sub_zero]
  have hdiv_series :
      LSeries (fun n : ℕ ↦ if p ∣ n then (1 : ℂ) else 0) s = (p : ℂ) ^ (-s) * riemannZeta s := by
    rw [← LSeries_one_eq_riemannZeta hs, LSeries, LSeries, ← tsum_mul_left]
    have hinj :
        ∑' m : ℕ, LSeries.term (fun k : ℕ ↦ if p ∣ k then (1 : ℂ) else 0) s (p * m) =
          ∑' n : ℕ, LSeries.term (fun k : ℕ ↦ if p ∣ k then (1 : ℂ) else 0) s n :=
      (mul_right_injective₀ hp.ne_zero).tsum_eq fun n hn ↦ by
        rw [Function.mem_support] at hn
        by_cases hpn : p ∣ n
        · obtain ⟨m, rfl⟩ := hpn
          exact ⟨m, rfl⟩
        · exfalso
          by_cases hn0 : n = 0
          · subst hn0; exact hn (by simp [LSeries.term])
          · exact hn (by simp [LSeries.term_of_ne_zero hn0, hpn])
    rw [← hinj]
    refine tsum_congr fun m ↦ ?_
    by_cases hm : m = 0
    · subst hm; simp [LSeries.term]
    · have hpm : p * m ≠ 0 := mul_ne_zero hp.ne_zero hm
      simp only [LSeries.term_of_ne_zero hpm, LSeries.term_of_ne_zero hm, dvd_mul_right,
        ↓reduceIte, Pi.one_apply]
      have hcpow : ((p * m : ℕ) : ℂ) ^ s = (p : ℂ) ^ s * (m : ℂ) ^ s := by
        rw [Nat.cast_mul]
        exact Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg p) (Nat.cast_nonneg m) s
      rw [hcpow, Complex.cpow_neg]
      ring
  rw [DirichletCharacter.LFunction_eq_LSeries _ hs, hchar, LSeries_sub h1 hmul,
    LSeries_one_eq_riemannZeta hs, hdiv_series]
  ring

private lemma kloostermanSum_prime_char_decomp {p : ℕ} [Fact p.Prime] (A : (ZMod p)ˣ) (n : ℕ) :
    Int.kloostermanSum 1 ((n : ℤ) * (A.val.val : ℤ)) p =
      ((p : ℂ) / ((p : ℂ) - 1)) * (1 : DirichletCharacter ℂ p) (n : ZMod p) - 1 +
        ((p : ℂ) - 1)⁻¹ *
          ∑ χ ∈ primChars p,
            starRingEnd ℂ (χ A) * gaussSum χ ZMod.stdAddChar ^ 2 * χ⁻¹ (n : ZMod p) := by
  classical
  have hp : p.Prime := Fact.out
  have hp1 : (p : ℂ) - 1 ≠ 0 := by
    intro h
    exact hp.ne_one (by simpa using sub_eq_zero.mp h)
  by_cases hpn : p ∣ n
  · have hn0 : (n : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff n p).mpr hpn
    have hK : Int.kloostermanSum 1 ((n : ℤ) * (A.val.val : ℤ)) p = -1 := by
      rw [Int.kloostermanSum_eq_sum]
      have hsum :
          ∑ u : (ZMod p)ˣ,
              ZMod.stdExpChar p
                (((1 : ℤ) : ZMod p) * (u : ZMod p) +
                  (((n : ℤ) * (A.val.val : ℤ) : ℤ) : ZMod p) * ((u⁻¹ : (ZMod p)ˣ) : ZMod p)) =
            ZMod.ramanujanSum p 1 := by
        rw [ZMod.ramanujanSum_eq_sum_units]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [ZMod.stdExpChar_eq_stdAddChar]
        simp only [Int.cast_one, Int.cast_mul, Int.cast_natCast, hn0, zero_mul, add_zero]
      rw [hsum, ZMod.ramanujanSum_one, ArithmeticFunction.moebius_apply_prime hp]
      norm_num
    rw [hK, hn0, MulChar.map_nonunit (1 : DirichletCharacter ℂ p) not_isUnit_zero]
    have hsum0 :
        ∑ χ ∈ primChars p,
            starRingEnd ℂ (χ A) * gaussSum χ ZMod.stdAddChar ^ 2 * χ⁻¹ (0 : ZMod p) = 0 :=
      Finset.sum_eq_zero fun χ _ ↦ by rw [MulChar.map_nonunit χ⁻¹ not_isUnit_zero, mul_zero]
    rw [hsum0]
    ring
  · have hn0 : (n : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff n p).mp hpn
    have hA_cast : ((A.val.val : ℤ) : ZMod p) = (A : ZMod p) := by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    have hprod_ne : ¬ (p : ℤ) ∣ ((n : ℤ) * (A.val.val : ℤ)) := by
      intro hdiv
      have h0 : (((n : ℤ) * (A.val.val : ℤ) : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdiv
      rw [Int.cast_mul, Int.cast_natCast, hA_cast] at h0
      exact hn0 ((Units.mul_left_eq_zero A).mp h0)
    let u : (ZMod p)ˣ :=
      Units.mk0 (((n : ℤ) * (A.val.val : ℤ) : ℤ) : ZMod p)
        (fun h ↦ hprod_ne ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h))
    have hu_val : (u : ZMod p) = (n : ZMod p) * (A : ZMod p) := by
      simp [u]
    have hstd_ne : (ZMod.stdAddChar (N := p)) ≠ 1 := by
      intro h
      have h1 : (ZMod.stdAddChar (N := p)) 1 = (ZMod.stdAddChar (N := p)) 0 := by rw [h]; simp
      exact one_ne_zero (ZMod.injective_stdAddChar h1)
    have hkl := AddChar.card_sub_one_mul_hyperKloostermanSum_eq_neg_one_pow_add
      (F := ZMod p) hstd_ne 2 u
    have hprim : Finset.univ.filter (· ≠ (1 : MulChar (ZMod p) ℂ)) = primChars p := by
      ext χ; simp
    rw [ZMod.card, hprim,
      hyperKloostermanSum_two_eq_kloostermanSum ((n : ℤ) * (A.val.val : ℤ)) hprod_ne] at hkl
    have hsum_eq :
        ∑ χ ∈ primChars p, χ⁻¹ (u : ZMod p) * gaussSum χ ZMod.stdAddChar ^ 2 =
          ∑ χ ∈ primChars p,
            starRingEnd ℂ (χ A) * gaussSum χ ZMod.stdAddChar ^ 2 * χ⁻¹ (n : ZMod p) := by
      refine Finset.sum_congr rfl fun χ _ ↦ ?_
      have hconj : starRingEnd ℂ (χ A) = χ⁻¹ (A : ZMod p) := by
        change star (χ (A : ZMod p)) = χ⁻¹ (A : ZMod p)
        rw [← MulChar.star_apply, MulChar.star_eq_inv]
      rw [hu_val, map_mul, hconj]
      ring
    rw [hsum_eq] at hkl
    have h1n : (1 : DirichletCharacter ℂ p) (n : ZMod p) = 1 :=
      MulChar.one_apply (IsUnit.mk0 (n : ZMod p) hn0)
    rw [h1n]
    have hdiv_eq :
        Int.kloostermanSum 1 ((n : ℤ) * (A.val.val : ℤ)) p =
          ((p : ℂ) - 1)⁻¹ *
            (1 + ∑ χ ∈ primChars p,
              starRingEnd ℂ (χ A) * gaussSum χ ZMod.stdAddChar ^ 2 * χ⁻¹ (n : ZMod p)) := by
      apply mul_left_cancel₀ hp1
      rw [← mul_assoc, mul_inv_cancel₀ hp1, one_mul]
      simpa using hkl
    rw [hdiv_eq]
    field_simp [hp1]
    ring

/-- Repaired prime-modulus character decomposition of $D_2(s; p, A)$ on $\mathrm{Re}(s) > 1$. -/
theorem D2_prime_eq_zeta_add_LFunction_sq_of_one_lt_re {p : ℕ} [Fact p.Prime] (A : (ZMod p)ˣ)
    {s : ℂ} (hs : 1 < s.re) :
    D2 p (A : ZMod p) s =
      ((1 - 2 * (p : ℂ) ^ (1 - s) + (p : ℂ) ^ (1 - 2 * s)) / ((p : ℂ) - 1)) * riemannZeta s ^ 2 +
        ((p : ℂ) - 1)⁻¹ *
          ∑ χ ∈ primChars p,
            starRingEnd ℂ (χ A) * gaussSum χ ZMod.stdAddChar ^ 2 * χ⁻¹.LFunction s ^ 2 := by
  have hp : p.Prime := Fact.out
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hp1 : (p : ℂ) - 1 ≠ 0 := by
    intro h
    exact hp.ne_one (by simpa using sub_eq_zero.mp h)
  have hA_cast : ((A.val.val : ℤ) : ZMod p) = (A : ZMod p) := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  conv_lhs => rw [← hA_cast]
  rw [D2_eq_LSeries (A.val.val : ℤ) hs]
  let f₁ : ℕ → ℂ := fun n ↦
    ((p : ℂ) / ((p : ℂ) - 1)) * ((n.divisors.card : ℂ) * (1 : DirichletCharacter ℂ p) (n : ZMod p))
  let f₂ : ℕ → ℂ := fun n ↦ (n.divisors.card : ℂ)
  let fχ : DirichletCharacter ℂ p → ℕ → ℂ := fun χ n ↦
    (((p : ℂ) - 1)⁻¹ * (starRingEnd ℂ (χ A) * gaussSum χ ZMod.stdAddChar ^ 2)) *
      ((n.divisors.card : ℂ) * χ⁻¹ (n : ZMod p))
  have hs₁ : LSeriesSummable f₁ s :=
    (LSeriesSummable_divisors_card_mul_of_norm_le
      (fun n ↦ norm_dirichletChar_le_one 1 (n : ZMod p)) hs).smul _
  have hs₂ : LSeriesSummable f₂ s := LSeriesSummable_divisors_card hs
  have hsχ (χ : DirichletCharacter ℂ p) : LSeriesSummable (fχ χ) s :=
    (LSeriesSummable_divisors_card_mul_of_norm_le
      (fun n ↦ norm_dirichletChar_le_one χ⁻¹ (n : ZMod p)) hs).smul _
  have hs_sum : LSeriesSummable (∑ χ ∈ primChars p, fχ χ) s :=
    LSeriesSummable.sum fun χ _ ↦ hsχ χ
  have hfun :
      (fun n : ℕ ↦ (n.divisors.card : ℂ) * Int.kloostermanSum 1 ((n : ℤ) * (A.val.val : ℤ)) p) =
        (f₁ - f₂) + ∑ χ ∈ primChars p, fχ χ := by
    funext n
    simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_apply, f₁, f₂, fχ]
    rw [kloostermanSum_prime_char_decomp A n, mul_add, mul_sub, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun χ _ ↦ ?_
      ring
  rw [hfun, LSeries_add (hs₁.sub hs₂) hs_sum, LSeries_sub hs₁ hs₂,
    LSeries_sum (fun χ _ ↦ hsχ χ)]
  have hL1 : LSeries f₁ s =
      ((p : ℂ) / ((p : ℂ) - 1)) * (1 : DirichletCharacter ℂ p).LFunction s ^ 2 := by
    change LSeries (((p : ℂ) / ((p : ℂ) - 1)) •
        fun n : ℕ ↦ (n.divisors.card : ℂ) * (1 : DirichletCharacter ℂ p) (n : ZMod p)) s = _
    rw [LSeries_smul, LSeries_divisors_card_mul_char 1 hs]
  have hL2 : LSeries f₂ s = riemannZeta s ^ 2 := by
    have h := LSeries.estermannZeta_eq_LSeries (0 : ZMod 1) hs
    rw [LSeries.estermannZeta_modOne] at h
    simpa only [f₂, mul_zero, AddChar.map_zero_eq_one, mul_one] using h.symm
  have hLχ :
      ∑ χ ∈ primChars p, LSeries (fχ χ) s =
        ((p : ℂ) - 1)⁻¹ *
          ∑ χ ∈ primChars p,
            starRingEnd ℂ (χ A) * gaussSum χ ZMod.stdAddChar ^ 2 * χ⁻¹.LFunction s ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    change LSeries
        ((((p : ℂ) - 1)⁻¹ * (starRingEnd ℂ (χ A) * gaussSum χ ZMod.stdAddChar ^ 2)) •
          fun n : ℕ ↦ (n.divisors.card : ℂ) * χ⁻¹ (n : ZMod p)) s = _
    rw [LSeries_smul, LSeries_divisors_card_mul_char χ⁻¹ hs]
    ring
  rw [hL1, hL2, hLχ, LFunction_one_prime_of_one_lt_re hs]
  congr 1
  have hp_1s : (p : ℂ) * (p : ℂ) ^ (-s) = (p : ℂ) ^ (1 - s) := by
    calc
      (p : ℂ) * (p : ℂ) ^ (-s) = (p : ℂ) ^ (1 : ℂ) * (p : ℂ) ^ (-s) := by rw [Complex.cpow_one]
      _ = (p : ℂ) ^ ((1 : ℂ) + (-s)) := (Complex.cpow_add _ _ hp0).symm
      _ = (p : ℂ) ^ (1 - s) := by rw [sub_eq_add_neg]
  have hp_12s : (p : ℂ) * ((p : ℂ) ^ (-s)) ^ 2 = (p : ℂ) ^ (1 - 2 * s) := by
    calc
      (p : ℂ) * ((p : ℂ) ^ (-s)) ^ 2
          = (p : ℂ) ^ (1 : ℂ) * (p : ℂ) ^ (-s) * (p : ℂ) ^ (-s) := by
            rw [Complex.cpow_one, sq, mul_assoc]
      _ = (p : ℂ) ^ ((1 : ℂ) + (-s) + (-s)) := by
            rw [← Complex.cpow_add _ _ hp0, ← Complex.cpow_add _ _ hp0]
      _ = (p : ℂ) ^ (1 - 2 * s) := by congr 1; ring
  have halg :
      ((p : ℂ) / ((p : ℂ) - 1)) * (1 - (p : ℂ) ^ (-s)) ^ 2 - 1 =
        (1 - 2 * (p : ℂ) ^ (1 - s) + (p : ℂ) ^ (1 - 2 * s)) / ((p : ℂ) - 1) := by
    rw [div_mul_eq_mul_div, div_sub_one hp1]
    congr 1
    linear_combination -2 * hp_1s + hp_12s
  calc
    (p : ℂ) / ((p : ℂ) - 1) * ((1 - (p : ℂ) ^ (-s)) * riemannZeta s) ^ 2 - riemannZeta s ^ 2
        = ((p : ℂ) / ((p : ℂ) - 1) * (1 - (p : ℂ) ^ (-s)) ^ 2 - 1) * riemannZeta s ^ 2 := by ring
    _ = _ := by rw [halg]

/-- Global analytic continuation of the repaired prime-modulus character decomposition of
$D_2(s; p, A)$ to all $s \in \mathbb{C} \setminus \{1\}$. -/
theorem D2_prime_eq_zeta_add_LFunction_sq {p : ℕ} [Fact p.Prime] (A : (ZMod p)ˣ)
    {s : ℂ} (hs : s ≠ 1) :
    D2 p (A : ZMod p) s =
      ((1 - 2 * (p : ℂ) ^ (1 - s) + (p : ℂ) ^ (1 - 2 * s)) / ((p : ℂ) - 1)) * riemannZeta s ^ 2 +
        ((p : ℂ) - 1)⁻¹ *
          ∑ χ ∈ primChars p,
            starRingEnd ℂ (χ A) * gaussSum χ ZMod.stdAddChar ^ 2 * χ⁻¹.LFunction s ^ 2 := by
  have hp : p.Prime := Fact.out
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hopen : IsOpen ({1}ᶜ : Set ℂ) := isOpen_compl_singleton
  have hconn : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : ℂ)).isPreconnected
  let f : ℂ → ℂ := D2 p (A : ZMod p)
  let g : ℂ → ℂ := fun z ↦
    ((1 - 2 * (p : ℂ) ^ (1 - z) + (p : ℂ) ^ (1 - 2 * z)) / ((p : ℂ) - 1)) * riemannZeta z ^ 2 +
      ((p : ℂ) - 1)⁻¹ *
        ∑ χ ∈ primChars p,
          starRingEnd ℂ (χ A) * gaussSum χ ZMod.stdAddChar ^ 2 * χ⁻¹.LFunction z ^ 2
  have hf : AnalyticOnNhd ℂ f {1}ᶜ :=
    DifferentiableOn.analyticOnNhd
      (fun z hz ↦ (differentiableAt_D2 (A : ZMod p) hz).differentiableWithinAt) hopen
  have hg : AnalyticOnNhd ℂ g {1}ᶜ := by
    refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_) hopen
    have hd1 : DifferentiableAt ℂ (fun w : ℂ ↦ (p : ℂ) ^ (1 - w)) z :=
      ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).const_cpow (Or.inl hp0)
    have hd2 : DifferentiableAt ℂ (fun w : ℂ ↦ (p : ℂ) ^ (1 - 2 * w)) z :=
      ((differentiableAt_const (1 : ℂ)).sub
        ((differentiableAt_const (2 : ℂ)).mul differentiableAt_id)).const_cpow (Or.inl hp0)
    have hcoeff :
        DifferentiableAt ℂ
          (fun w : ℂ ↦ (1 - 2 * (p : ℂ) ^ (1 - w) + (p : ℂ) ^ (1 - 2 * w)) / ((p : ℂ) - 1)) z :=
      (((differentiableAt_const (1 : ℂ)).sub (hd1.const_mul 2)).add hd2).div_const _
    have hzeta : DifferentiableAt ℂ (fun w : ℂ ↦ riemannZeta w ^ 2) z :=
      (differentiableAt_riemannZeta hz).pow 2
    have hsum :
        DifferentiableAt ℂ
          (fun w : ℂ ↦
            ∑ χ ∈ primChars p,
              starRingEnd ℂ (χ A) * gaussSum χ ZMod.stdAddChar ^ 2 * χ⁻¹.LFunction w ^ 2) z :=
      DifferentiableAt.fun_sum fun χ hχ ↦ by
        have hne : χ⁻¹ ≠ 1 := inv_ne_one.mpr (mem_primChars.mp hχ)
        exact ((DirichletCharacter.differentiableAt_LFunction χ⁻¹ z (Or.inr hne)).pow 2).const_mul _
    exact ((hcoeff.mul hzeta).add (hsum.const_mul _)).differentiableWithinAt
  have hV : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  have hEq : f =ᶠ[𝓝 (2 : ℂ)] g := by
    filter_upwards [hV] with z hz
    exact D2_prime_eq_zeta_add_LFunction_sq_of_one_lt_re A hz
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg hconn
    (by norm_num : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ)) hEq hs

private lemma gaussSum_mul_conj_eq_prime {p : ℕ} [Fact p.Prime] {χ : DirichletCharacter ℂ p}
    (hχ : χ ≠ 1) :
    gaussSum χ ZMod.stdAddChar * starRingEnd ℂ (gaussSum χ ZMod.stdAddChar) = (p : ℂ) := by
  have hconj : starRingEnd ℂ (gaussSum χ ZMod.stdAddChar) =
      gaussSum χ⁻¹ (ZMod.stdAddChar (N := p))⁻¹ := by
    change star (gaussSum χ ZMod.stdAddChar) = _
    rw [gaussSum, gaussSum, star_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [star_mul', ← MulChar.star_apply, MulChar.star_eq_inv]
    have hadd : star (ZMod.stdAddChar x) = (ZMod.stdAddChar (N := p))⁻¹ x := by
      rw [← ZMod.stdExpChar_eq_stdAddChar, ZMod.star_stdExpChar, ZMod.stdExpChar_eq_stdAddChar,
        AddChar.inv_apply, AddChar.map_neg_eq_inv]
    rw [hadd, mul_comm]
  rw [hconj, gaussSum_mul_gaussSum_eq_card hχ (ZMod.isPrimitive_stdAddChar p), ZMod.card]

/-- Prime-modulus character decomposition of $D_2(s; p, A)$ after applying the asymmetric
functional equation to one factor of $L(s, \overline{\chi})$ for $s \ne 1$ away from the poles of
$\Gamma((s + \mathfrak{a}(\chi))/2)$ and $\Gamma((1 - s + \mathfrak{a}(\chi))/2)$. -/
theorem lemma_eleven_D2_prime_eq {p : ℕ} [Fact p.Prime] (A : (ZMod p)ˣ) {s : ℂ} (hs1 : s ≠ 1)
    (hΓ : ∀ χ ∈ primChars p,
      Complex.Gamma ((s + (charParity χ : ℂ)) / 2) ≠ 0 ∧
        Complex.Gamma (((1 - s) + (charParity χ : ℂ)) / 2) ≠ 0) :
    D2 p (A : ZMod p) s =
      ((1 - 2 * (p : ℂ) ^ (1 - s) + (p : ℂ) ^ (1 - 2 * s)) / ((p : ℂ) - 1)) * riemannZeta s ^ 2 +
        ((p : ℂ) ^ (1 - s) / ((p : ℂ) - 1)) *
          ∑ χ ∈ primChars p,
            starRingEnd ℂ (χ A) * gaussSum χ ZMod.stdAddChar * Complex.I ^ (charParity χ) *
              (Real.pi : ℂ) ^ (s - 1 / 2) *
              (Complex.Gamma (((1 - s) + (charParity χ : ℂ)) / 2) /
                Complex.Gamma ((s + (charParity χ : ℂ)) / 2)) *
              χ.LFunction (1 - s) * χ⁻¹.LFunction s := by
  have hp : p.Prime := Fact.out
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rw [D2_prime_eq_zeta_add_LFunction_sq A hs1]
  congr 1
  have hp_pow : (p : ℂ) * (p : ℂ) ^ (-s) = (p : ℂ) ^ (1 - s) := by
    calc
      (p : ℂ) * (p : ℂ) ^ (-s) = (p : ℂ) ^ (1 : ℂ) * (p : ℂ) ^ (-s) := by rw [Complex.cpow_one]
      _ = (p : ℂ) ^ ((1 : ℂ) + (-s)) := (Complex.cpow_add _ _ hp0).symm
      _ = (p : ℂ) ^ (1 - s) := by rw [sub_eq_add_neg]
  rw [div_eq_mul_inv, mul_comm ((p : ℂ) ^ (1 - s)), mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun χ hχ ↦ ?_
  have hprim : χ.IsPrimitive := mem_primChars_iff_isPrimitive.mp hχ
  have hfe := fe_LFunction_apply hp.ne_one hprim (hΓ χ hχ).1 (hΓ χ hχ).2
  have hg := gaussSum_mul_conj_eq_prime (mem_primChars.mp hχ)
  calc
    starRingEnd ℂ (χ A) * gaussSum χ ZMod.stdAddChar ^ 2 * χ⁻¹.LFunction s ^ 2
        = starRingEnd ℂ (χ A) * gaussSum χ ZMod.stdAddChar ^ 2 *
            (χ⁻¹.LFunction s * χ⁻¹.LFunction s) := by ring
    _ = starRingEnd ℂ (χ A) *
          (gaussSum χ ZMod.stdAddChar *
            (gaussSum χ ZMod.stdAddChar * starRingEnd ℂ (gaussSum χ ZMod.stdAddChar))) *
          Complex.I ^ (charParity χ) * (Real.pi : ℂ) ^ (s - 1 / 2) * (p : ℂ) ^ (-s) *
          (Complex.Gamma (((1 - s) + (charParity χ : ℂ)) / 2) /
            Complex.Gamma ((s + (charParity χ : ℂ)) / 2)) *
          χ.LFunction (1 - s) * χ⁻¹.LFunction s := by
          nth_rw 1 [hfe]; ring
    _ = (p : ℂ) * (p : ℂ) ^ (-s) *
          (starRingEnd ℂ (χ A) * gaussSum χ ZMod.stdAddChar * Complex.I ^ (charParity χ) *
            (Real.pi : ℂ) ^ (s - 1 / 2) *
            (Complex.Gamma (((1 - s) + (charParity χ : ℂ)) / 2) /
              Complex.Gamma ((s + (charParity χ : ℂ)) / 2)) *
            χ.LFunction (1 - s) * χ⁻¹.LFunction s) := by
          rw [hg]; ring
    _ = _ := by rw [hp_pow]

/-! ### Counterexamples to the Two Preprint Discrepancies -/

private lemma primChars_two_eq_empty : primChars 2 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro χ hχ
  apply mem_primChars.mp hχ
  apply MulChar.ext'
  intro x
  have hx : x = 0 ∨ x = 1 := by revert x; decide
  rcases hx with rfl | rfl
  · rw [MulChar.map_nonunit _ not_isUnit_zero, MulChar.map_nonunit _ not_isUnit_zero]
  · simp

/-- Counterexample at $(p, A, s) = (2, 1, 2)$ refuting the preprint's $\zeta(s)^2$ coefficient
$(p - 1)^{-1}$: since there are no primitive characters modulo $2$,
$D_2(2; 2, 1) = \frac{1}{8} \zeta(2)^2 \ne \zeta(2)^2$. -/
theorem lemma_eleven_paper_zeta_coeff_counterexample :
    D2 2 ((1 : (ZMod 2)ˣ) : ZMod 2) 2 ≠
      ((2 : ℂ) - 1)⁻¹ * riemannZeta 2 ^ 2 +
        ((2 : ℂ) / ((2 : ℂ) - 1)) *
          ∑ χ ∈ primChars 2,
            starRingEnd ℂ (χ (1 : (ZMod 2)ˣ)) * gaussSum χ ZMod.stdAddChar *
              Complex.I ^ (charParity χ) * (Real.pi : ℂ) ^ ((2 : ℂ) - 1 / 2) *
              (2 : ℂ) ^ ((2 : ℂ) - 1) *
              (Complex.Gamma (((1 - (2 : ℂ)) + (charParity χ : ℂ)) / 2) /
                Complex.Gamma (((2 : ℂ) + (charParity χ : ℂ)) / 2)) *
              χ.LFunction (1 - 2) * χ⁻¹.LFunction 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [D2_prime_eq_zeta_add_LFunction_sq (1 : (ZMod 2)ˣ) (by norm_num : (2 : ℂ) ≠ 1)]
  simp only [primChars_two_eq_empty, Finset.sum_empty, mul_zero, add_zero, Nat.cast_ofNat]
  have h2m1 : (2 : ℂ) ^ ((1 : ℂ) - 2) = (1 / 2 : ℂ) := by
    rw [show (1 : ℂ) - 2 = -1 by ring, Complex.cpow_neg_one]; norm_num
  have h2m3 : (2 : ℂ) ^ ((1 : ℂ) - 2 * 2) = (1 / 8 : ℂ) := by
    rw [show (1 : ℂ) - 2 * 2 = (-3 : ℤ) by norm_num, Complex.cpow_intCast]; norm_num
  rw [h2m1, h2m3]
  have hz : riemannZeta 2 ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by norm_num)
  intro h
  have hsq : riemannZeta 2 ^ 2 = 0 := by linear_combination -(8 / 7 : ℂ) * h
  exact hz (eq_zero_of_pow_eq_zero hsq)

private lemma primChars_three_eq_singleton :
    primChars 3 = {DirichletCharacter.oddCharModThree} := by
  ext χ
  simp only [mem_primChars, Finset.mem_singleton]
  constructor
  · intro hne
    rcases χ.even_or_odd with he | ho
    · exfalso
      apply hne
      apply MulChar.ext'
      intro x
      have hx : x = 0 ∨ x = 1 ∨ x = 2 := by revert x; decide
      rcases hx with rfl | rfl | rfl
      · rw [MulChar.map_nonunit _ not_isUnit_zero, MulChar.map_nonunit _ not_isUnit_zero]
      · simp
      · have h2 : (2 : ZMod 3) = -1 := by decide
        rw [h2, he, MulChar.one_apply isUnit_one.neg]
    · exact DirichletCharacter.eq_oddCharModThree_of_odd ho
  · rintro rfl
    exact DirichletCharacter.oddCharModThree_ne_one

private lemma inv_add_two_cube_le_telescope (k : ℕ) :
    ((k + 2 : ℝ) ^ 3)⁻¹ ≤ (1 / 2 : ℝ) * (((k + 1 : ℝ)⁻¹) - ((k + 2 : ℝ)⁻¹)) := by
  have h1 : (0 : ℝ) < (k + 1 : ℝ) := by positivity
  have h2 : (0 : ℝ) < (k + 2 : ℝ) := by positivity
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hdiff : ((k + 1 : ℝ)⁻¹) - ((k + 2 : ℝ)⁻¹) = (((k + 1 : ℝ) * (k + 2 : ℝ))⁻¹) := by
    field_simp [h1.ne', h2.ne']
    ring
  rw [hdiff, show (1 / 2 : ℝ) * (((k + 1 : ℝ) * (k + 2 : ℝ))⁻¹) =
      (2 * (k + 1 : ℝ) * (k + 2 : ℝ))⁻¹ by field_simp]
  refine inv_anti₀ (by positivity) ?_
  have hpoly : (k + 2 : ℝ) ^ 3 - 2 * (k + 1 : ℝ) * (k + 2 : ℝ) =
      (k : ℝ) ^ 3 + 4 * (k : ℝ) ^ 2 + 6 * (k : ℝ) + 4 := by ring
  have hnonneg : (0 : ℝ) ≤ (k : ℝ) ^ 3 + 4 * (k : ℝ) ^ 2 + 6 * (k : ℝ) + 4 := by positivity
  linarith

private lemma hasSum_half_telescope :
    HasSum (fun k : ℕ ↦ (1 / 2 : ℝ) * (((k + 1 : ℝ)⁻¹) - ((k + 2 : ℝ)⁻¹))) (1 / 2 : ℝ) := by
  have h0 : HasSum (fun k : ℕ ↦ ((k + 1 : ℝ)⁻¹) - ((k + 2 : ℝ)⁻¹)) 1 := by
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    · have hpart (N : ℕ) :
          ∑ k ∈ Finset.range N, (((k + 1 : ℝ)⁻¹) - ((k + 2 : ℝ)⁻¹)) =
            1 - ((N + 1 : ℝ)⁻¹) := by
        induction N with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, ih]
          push_cast
          ring
      simp_rw [hpart]
      have hinv : Tendsto (fun N : ℕ ↦ ((N + 1 : ℝ)⁻¹)) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.sub hinv
    · intro k
      exact sub_nonneg.mpr (inv_anti₀ (by positivity) (by linarith))
  simpa using h0.mul_left (1 / 2 : ℝ)

private lemma summable_inv_add_two_cube :
    Summable (fun k : ℕ ↦ ((k + 2 : ℝ) ^ 3)⁻¹) :=
  Summable.of_nonneg_of_le (fun _ ↦ by positivity) inv_add_two_cube_le_telescope
    hasSum_half_telescope.summable

private lemma tsum_inv_add_two_cube_le_half :
    ∑' k : ℕ, ((k + 2 : ℝ) ^ 3)⁻¹ ≤ (1 / 2 : ℝ) := by
  rw [← hasSum_half_telescope.tsum_eq]
  exact summable_inv_add_two_cube.tsum_le_tsum inv_add_two_cube_le_telescope
    hasSum_half_telescope.summable

private lemma riemannZeta_three_re_and_im :
    (riemannZeta 3).im = 0 ∧ 0 ≤ (riemannZeta 3).re ∧ (riemannZeta 3).re ≤ (3 / 2 : ℝ) := by
  have hs : (1 : ℝ) < (3 : ℂ).re := by norm_num
  have hL : riemannZeta 3 = LSeries (1 : ℕ → ℂ) 3 := (LSeries_one_eq_riemannZeta hs).symm
  have hsumm : LSeriesSummable (1 : ℕ → ℂ) 3 := LSeriesSummable_one_iff.mpr hs
  have hterm (n : ℕ) : LSeries.term (1 : ℕ → ℂ) 3 n = ((((n : ℝ) ^ 3)⁻¹ : ℝ) : ℂ) := by
    by_cases hn : n = 0
    · subst hn; simp [LSeries.term]
    · rw [LSeries.term_of_ne_zero hn, Pi.one_apply, show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num,
        Complex.cpow_natCast, one_div]
      push_cast
      rfl
  have hhas : HasSum (fun n : ℕ ↦ ((((n : ℝ) ^ 3)⁻¹ : ℝ) : ℂ)) (riemannZeta 3) := by
    have h := hsumm.hasSum
    rw [show LSeries.term (1 : ℕ → ℂ) 3 = fun n : ℕ ↦ ((((n : ℝ) ^ 3)⁻¹ : ℝ) : ℂ) from
      funext hterm] at h
    rwa [hL, LSeries, show LSeries.term (1 : ℕ → ℂ) 3 =
      fun n : ℕ ↦ ((((n : ℝ) ^ 3)⁻¹ : ℝ) : ℂ) from funext hterm]
  have hre_hasSum : HasSum (fun n : ℕ ↦ ((n : ℝ) ^ 3)⁻¹) (riemannZeta 3).re := by
    have h := Complex.reCLM.hasSum hhas
    have hcomp : (fun n : ℕ ↦ Complex.reCLM ((((n : ℝ) ^ 3)⁻¹ : ℝ) : ℂ)) =
        fun n : ℕ ↦ ((n : ℝ) ^ 3)⁻¹ :=
      funext fun _ ↦ Complex.ofReal_re _
    rwa [hcomp] at h
  have him_hasSum : HasSum (fun _ : ℕ ↦ (0 : ℝ)) (riemannZeta 3).im := by
    have h := Complex.imCLM.hasSum hhas
    have hcomp : (fun n : ℕ ↦ Complex.imCLM ((((n : ℝ) ^ 3)⁻¹ : ℝ) : ℂ)) =
        fun _ : ℕ ↦ (0 : ℝ) :=
      funext fun n ↦ Complex.ofReal_im (((n : ℝ) ^ 3)⁻¹)
    rwa [hcomp] at h
  have him : (riemannZeta 3).im = 0 := him_hasSum.unique hasSum_zero
  have hre_nonneg : 0 ≤ (riemannZeta 3).re := by
    rw [← hre_hasSum.tsum_eq]
    exact tsum_nonneg fun _ ↦ by positivity
  have hre_le : (riemannZeta 3).re ≤ (3 / 2 : ℝ) := by
    rw [← hre_hasSum.tsum_eq]
    have hsplit1 := hre_hasSum.summable.tsum_eq_zero_add
    have hshift1 : Summable (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ 3)⁻¹) :=
      (summable_nat_add_iff 1).mpr hre_hasSum.summable
    have hsplit2 := hshift1.tsum_eq_zero_add
    rw [hsplit1, hsplit2]
    have h0 : (((0 : ℕ) : ℝ) ^ 3)⁻¹ = 0 := by norm_num
    have h1 : (((0 + 1 : ℕ) : ℝ) ^ 3)⁻¹ = 1 := by norm_num
    have htail :
        (∑' k : ℕ, ((((k + 1) + 1 : ℕ) : ℝ) ^ 3)⁻¹) = ∑' k : ℕ, ((k + 2 : ℝ) ^ 3)⁻¹ := by
      refine tsum_congr fun k ↦ ?_
      push_cast
      ring_nf
    rw [h0, h1, htail, zero_add]
    linarith [tsum_inv_add_two_cube_le_half]
  exact ⟨him, hre_nonneg, hre_le⟩

private lemma oddCharModThree_LFunction_three_re_and_im :
    (DirichletCharacter.oddCharModThree.LFunction 3).im = 0 ∧
      (1 / 2 : ℝ) ≤ (DirichletCharacter.oddCharModThree.LFunction 3).re := by
  have hs : (1 : ℝ) < (3 : ℂ).re := by norm_num
  have hL : DirichletCharacter.oddCharModThree.LFunction 3 =
      LSeries (fun n : ℕ ↦ DirichletCharacter.oddCharModThree (n : ZMod 3)) 3 :=
    DirichletCharacter.LFunction_eq_LSeries _ hs
  have hsumm : LSeriesSummable (fun n : ℕ ↦ DirichletCharacter.oddCharModThree (n : ZMod 3)) 3 :=
    ZMod.LSeriesSummable_of_one_lt_re _ hs
  have hreal (n : ℕ) :
      ∃ r : ℝ, |r| ≤ 1 ∧ DirichletCharacter.oddCharModThree (n : ZMod 3) = (r : ℂ) := by
    rcases DirichletCharacter.isQuadratic_oddCharModThree (n : ZMod 3) with h | h | h
    · exact ⟨0, by norm_num, by simpa using h⟩
    · exact ⟨1, by norm_num, by simpa using h⟩
    · exact ⟨-1, by norm_num, by simpa using h⟩
  choose r hr_abs hr_eq using hreal
  have hterm (n : ℕ) :
      LSeries.term (fun k : ℕ ↦ DirichletCharacter.oddCharModThree (k : ZMod 3)) 3 n =
        ((r n * ((n : ℝ) ^ 3)⁻¹ : ℝ) : ℂ) := by
    by_cases hn : n = 0
    · subst hn; simp [LSeries.term]
    · rw [LSeries.term_of_ne_zero hn, hr_eq n, show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num,
        Complex.cpow_natCast, div_eq_mul_inv]
      push_cast
      rfl
  have hhas : HasSum (fun n : ℕ ↦ ((r n * ((n : ℝ) ^ 3)⁻¹ : ℝ) : ℂ))
      (DirichletCharacter.oddCharModThree.LFunction 3) := by
    have h := hsumm.hasSum
    rw [show LSeries.term (fun k : ℕ ↦ DirichletCharacter.oddCharModThree (k : ZMod 3)) 3 =
      fun n : ℕ ↦ ((r n * ((n : ℝ) ^ 3)⁻¹ : ℝ) : ℂ) from funext hterm] at h
    rwa [hL, LSeries,
      show LSeries.term (fun k : ℕ ↦ DirichletCharacter.oddCharModThree (k : ZMod 3)) 3 =
        fun n : ℕ ↦ ((r n * ((n : ℝ) ^ 3)⁻¹ : ℝ) : ℂ) from funext hterm]
  have hre_has : HasSum (fun n : ℕ ↦ r n * ((n : ℝ) ^ 3)⁻¹)
      (DirichletCharacter.oddCharModThree.LFunction 3).re := by
    have h := Complex.reCLM.hasSum hhas
    have hcomp : (fun n : ℕ ↦ Complex.reCLM ((r n * ((n : ℝ) ^ 3)⁻¹ : ℝ) : ℂ)) =
        fun n : ℕ ↦ r n * ((n : ℝ) ^ 3)⁻¹ :=
      funext fun _ ↦ Complex.ofReal_re _
    rwa [hcomp] at h
  have him_has : HasSum (fun _ : ℕ ↦ (0 : ℝ))
      (DirichletCharacter.oddCharModThree.LFunction 3).im := by
    have h := Complex.imCLM.hasSum hhas
    have hcomp : (fun n : ℕ ↦ Complex.imCLM ((r n * ((n : ℝ) ^ 3)⁻¹ : ℝ) : ℂ)) =
        fun _ : ℕ ↦ (0 : ℝ) :=
      funext fun n ↦ Complex.ofReal_im (r n * ((n : ℝ) ^ 3)⁻¹)
    rwa [hcomp] at h
  refine ⟨him_has.unique hasSum_zero, ?_⟩
  rw [← hre_has.tsum_eq, hre_has.summable.tsum_eq_zero_add]
  have hshift : Summable (fun n : ℕ ↦ r (n + 1) * (((n + 1 : ℕ) : ℝ) ^ 3)⁻¹) :=
    (summable_nat_add_iff 1).mpr hre_has.summable
  rw [hshift.tsum_eq_zero_add]
  have hr1 : r 1 = 1 := by
    have h1 : (r 1 : ℂ) = 1 := by simpa using (hr_eq 1).symm
    exact Complex.ofReal_injective h1
  have h0 : r 0 * (((0 : ℕ) : ℝ) ^ 3)⁻¹ = 0 := by norm_num
  have h1 : r (0 + 1) * (((0 + 1 : ℕ) : ℝ) ^ 3)⁻¹ = 1 := by simp [hr1]
  have htail_summ : Summable (fun k : ℕ ↦ r (k + 2) * ((k + 2 : ℝ) ^ 3)⁻¹) := by
    have h := (summable_nat_add_iff 1).mpr hshift
    refine h.congr fun k ↦ ?_
    push_cast; ring_nf
  have hneg_le : -(∑' k : ℕ, ((k + 2 : ℝ) ^ 3)⁻¹) ≤
      ∑' k : ℕ, r (k + 2) * ((k + 2 : ℝ) ^ 3)⁻¹ := by
    rw [← tsum_neg]
    refine summable_inv_add_two_cube.neg.tsum_le_tsum (fun k ↦ ?_) htail_summ
    have hrk : -1 ≤ r (k + 2) := (abs_le.mp (hr_abs (k + 2))).1
    have hpos : (0 : ℝ) ≤ ((k + 2 : ℝ) ^ 3)⁻¹ := by positivity
    nlinarith
  have htail_eq :
      (∑' k : ℕ, r ((k + 1) + 1) * ((((k + 1) + 1 : ℕ) : ℝ) ^ 3)⁻¹) =
        ∑' k : ℕ, r (k + 2) * ((k + 2 : ℝ) ^ 3)⁻¹ := by
    refine tsum_congr fun k ↦ ?_
    push_cast; ring_nf
  rw [h0, h1, zero_add, htail_eq]
  linarith [tsum_inv_add_two_cube_le_half]

/-- Counterexample at $(p, A, s) = (3, 1, 3)$ refuting the preprint's prime-modulus character
identity where the functional-equation factor $p^{s - 1}$ replaces $p^{-s}$. -/
theorem lemma_eleven_paper_p_pow_counterexample :
    D2 3 ((1 : (ZMod 3)ˣ) : ZMod 3) 3 ≠
      ((3 : ℂ) - 1)⁻¹ * riemannZeta 3 ^ 2 +
        ((3 : ℂ) / ((3 : ℂ) - 1)) *
          ∑ χ ∈ primChars 3,
            starRingEnd ℂ (χ (1 : (ZMod 3)ˣ)) * gaussSum χ ZMod.stdAddChar *
              Complex.I ^ (charParity χ) * (Real.pi : ℂ) ^ ((3 : ℂ) - 1 / 2) *
              (3 : ℂ) ^ ((3 : ℂ) - 1) *
              (Complex.Gamma (((1 - (3 : ℂ)) + (charParity χ : ℂ)) / 2) /
                Complex.Gamma (((3 : ℂ) + (charParity χ : ℂ)) / 2)) *
              χ.LFunction (1 - 3) * χ⁻¹.LFunction 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let χ := DirichletCharacter.oddCharModThree
  have hpar : charParity χ = 1 := charParity_odd DirichletCharacter.odd_oddCharModThree
  have hΓ : ∀ ψ ∈ primChars 3,
      Complex.Gamma (((3 : ℂ) + (charParity ψ : ℂ)) / 2) ≠ 0 ∧
        Complex.Gamma (((1 - (3 : ℂ)) + (charParity ψ : ℂ)) / 2) ≠ 0 := by
    intro ψ hψ
    rw [primChars_three_eq_singleton, Finset.mem_singleton] at hψ
    subst hψ
    rw [hpar]
    constructor
    · rw [show ((3 : ℂ) + (1 : ℕ)) / 2 = (2 : ℂ) by norm_num]
      exact Complex.Gamma_ne_zero_of_re_pos (by norm_num)
    · rw [show ((1 - (3 : ℂ)) + (1 : ℕ)) / 2 = -(1 / 2 : ℂ) by norm_num]
      intro h0
      have hpole := Complex.Gamma_ne_zero (s := -(1 / 2 : ℂ)) (by
        intro m hm
        have hre := congrArg Complex.re hm
        simp only [neg_re, div_ofNat_re, one_re, natCast_re] at hre
        have hm' : (m : ℝ) = (1 / 2 : ℝ) := by linarith
        have h1 : (2 * m : ℕ) = 1 := by
          exact_mod_cast (by linarith : (2 * (m : ℝ)) = 1)
        omega)
      exact hpole h0
  have hrep := lemma_eleven_D2_prime_eq (p := 3) (1 : (ZMod 3)ˣ) (s := 3) (by norm_num) hΓ
  have hdir := D2_prime_eq_zeta_add_LFunction_sq (p := 3) (1 : (ZMod 3)ˣ) (s := 3) (by norm_num)
  simp only [primChars_three_eq_singleton, Finset.sum_singleton, Nat.cast_ofNat] at hrep hdir ⊢
  set T : ℂ :=
    starRingEnd ℂ (χ (1 : (ZMod 3)ˣ)) * gaussSum χ ZMod.stdAddChar *
      Complex.I ^ (charParity χ) * (Real.pi : ℂ) ^ ((3 : ℂ) - 1 / 2) *
      (Complex.Gamma (((1 - (3 : ℂ)) + (charParity χ : ℂ)) / 2) /
        Complex.Gamma (((3 : ℂ) + (charParity χ : ℂ)) / 2)) *
      χ.LFunction (1 - 3) * χ⁻¹.LFunction 3
  have h3m2 : (3 : ℂ) ^ ((1 : ℂ) - 3) = (1 / 9 : ℂ) := by
    rw [show (1 : ℂ) - 3 = (-2 : ℤ) by norm_num, Complex.cpow_intCast]; norm_num
  have h3m5 : (3 : ℂ) ^ ((1 : ℂ) - 2 * 3) = (1 / 243 : ℂ) := by
    rw [show (1 : ℂ) - 2 * 3 = (-5 : ℤ) by norm_num, Complex.cpow_intCast]; norm_num
  have h3p2 : (3 : ℂ) ^ ((3 : ℂ) - 1) = (9 : ℂ) := by
    rw [show (3 : ℂ) - 1 = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]; norm_num
  have hT_eq : ((1 / 9 : ℂ) / ((3 : ℂ) - 1)) * T =
      ((3 : ℂ) - 1)⁻¹ * (starRingEnd ℂ (χ (1 : (ZMod 3)ˣ)) * gaussSum χ ZMod.stdAddChar ^ 2 *
        χ⁻¹.LFunction 3 ^ 2) := by
    rw [h3m2] at hrep
    change D2 3 ((1 : (ZMod 3)ˣ) : ZMod 3) 3 =
      ((1 - 2 * (1 / 9 : ℂ) + (3 : ℂ) ^ (1 - 2 * (3 : ℂ))) / ((3 : ℂ) - 1)) * riemannZeta 3 ^ 2 +
        (1 / 9 : ℂ) / ((3 : ℂ) - 1) * T at hrep
    rw [h3m2] at hdir
    linear_combination hdir - hrep
  have hgauss_sq : gaussSum χ ZMod.stdAddChar ^ 2 = -3 := by
    have h1 := gaussSum_mul_conj_eq_prime (p := 3) DirichletCharacter.oddCharModThree_ne_one
    have hconj : starRingEnd ℂ (gaussSum χ ZMod.stdAddChar) = -gaussSum χ ZMod.stdAddChar := by
      have hinv := gaussSum_inv_eq_conj χ (ZMod.stdAddChar (N := 3))
      change gaussSum DirichletCharacter.oddCharModThree⁻¹ ZMod.stdAddChar =
        DirichletCharacter.oddCharModThree (-1) *
          starRingEnd ℂ (gaussSum DirichletCharacter.oddCharModThree ZMod.stdAddChar) at hinv
      rw [DirichletCharacter.oddCharModThree_inv, DirichletCharacter.odd_oddCharModThree] at hinv
      dsimp [χ]
      linear_combination hinv
    dsimp [χ] at hconj ⊢
    rw [hconj] at h1
    push_cast at h1
    linear_combination -h1
  have hT_val : T = -27 * χ.LFunction 3 ^ 2 := by
    have hχ1 : starRingEnd ℂ (χ (1 : (ZMod 3)ˣ)) = 1 := by simp [χ]
    rw [hχ1, hgauss_sq] at hT_eq
    change ((1 / 9 : ℂ) / ((3 : ℂ) - 1)) * T =
      ((3 : ℂ) - 1)⁻¹ * (1 * (-3 : ℂ) * DirichletCharacter.oddCharModThree⁻¹.LFunction 3 ^ 2)
      at hT_eq
    rw [DirichletCharacter.oddCharModThree_inv] at hT_eq
    linear_combination 18 * hT_eq
  have hLHS : D2 3 ((1 : (ZMod 3)ˣ) : ZMod 3) 3 =
      (95 / 243 : ℂ) * riemannZeta 3 ^ 2 - (3 / 2 : ℂ) * χ.LFunction 3 ^ 2 := by
    have hχ1 : starRingEnd ℂ (DirichletCharacter.oddCharModThree (1 : (ZMod 3)ˣ)) = 1 := by simp
    have hgs : gaussSum DirichletCharacter.oddCharModThree ZMod.stdAddChar ^ 2 = -3 := hgauss_sq
    rw [hdir, h3m2, h3m5, hχ1, hgs, DirichletCharacter.oddCharModThree_inv]
    ring
  intro hpaper
  have hRHS_eq :
      ((3 : ℂ) - 1)⁻¹ * riemannZeta 3 ^ 2 +
          ((3 : ℂ) / ((3 : ℂ) - 1)) *
            (starRingEnd ℂ (χ (1 : (ZMod 3)ˣ)) * gaussSum χ ZMod.stdAddChar *
              Complex.I ^ (charParity χ) * (Real.pi : ℂ) ^ ((3 : ℂ) - 1 / 2) *
              (3 : ℂ) ^ ((3 : ℂ) - 1) *
              (Complex.Gamma (((1 - (3 : ℂ)) + (charParity χ : ℂ)) / 2) /
                Complex.Gamma (((3 : ℂ) + (charParity χ : ℂ)) / 2)) *
              χ.LFunction (1 - 3) * χ⁻¹.LFunction 3) =
        (1 / 2 : ℂ) * riemannZeta 3 ^ 2 - (729 / 2 : ℂ) * χ.LFunction 3 ^ 2 := by
    have hT_pull :
        starRingEnd ℂ (χ (1 : (ZMod 3)ˣ)) * gaussSum χ ZMod.stdAddChar *
            Complex.I ^ (charParity χ) * (Real.pi : ℂ) ^ ((3 : ℂ) - 1 / 2) *
            (3 : ℂ) ^ ((3 : ℂ) - 1) *
            (Complex.Gamma (((1 - (3 : ℂ)) + (charParity χ : ℂ)) / 2) /
              Complex.Gamma (((3 : ℂ) + (charParity χ : ℂ)) / 2)) *
            χ.LFunction (1 - 3) * χ⁻¹.LFunction 3 =
          (3 : ℂ) ^ ((3 : ℂ) - 1) * T := by
      dsimp [T]; ring
    rw [hT_pull, h3p2, hT_val]
    ring
  rw [hLHS, hRHS_eq] at hpaper
  have hdiff : (-(53 / 486 : ℂ)) * riemannZeta 3 ^ 2 + (363 : ℂ) * χ.LFunction 3 ^ 2 = 0 := by
    linear_combination hpaper
  have hre0 := congrArg Complex.re hdiff
  obtain ⟨hz_im, hz_re0, hz_re_le⟩ := riemannZeta_three_re_and_im
  obtain ⟨hL_im, hL_re_ge⟩ := oddCharModThree_LFunction_three_re_and_im
  have hz_sq_re : (riemannZeta 3 ^ 2).re = (riemannZeta 3).re ^ 2 := by
    rw [sq, Complex.mul_re, hz_im]; ring
  have hL_sq_re : (χ.LFunction 3 ^ 2).re = (χ.LFunction 3).re ^ 2 := by
    rw [sq, Complex.mul_re, hL_im]; ring
  have hre_calc :
      ((-(53 / 486 : ℂ)) * riemannZeta 3 ^ 2 + (363 : ℂ) * χ.LFunction 3 ^ 2).re =
        -(53 / 486 : ℝ) * (riemannZeta 3).re ^ 2 + 363 * (χ.LFunction 3).re ^ 2 := by
    simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.div_ofNat_re,
      Complex.neg_im, Complex.div_ofNat_im, Complex.re_ofNat, Complex.im_ofNat,
      hz_sq_re, hL_sq_re]
    norm_num
  rw [hre_calc, Complex.zero_re] at hre0
  have hz_sq_le : (riemannZeta 3).re ^ 2 ≤ 9 / 4 := by nlinarith
  have hL_sq_ge : 1 / 4 ≤ (χ.LFunction 3).re ^ 2 := by nlinarith
  linarith

end Papers.arxiv_2303_08093

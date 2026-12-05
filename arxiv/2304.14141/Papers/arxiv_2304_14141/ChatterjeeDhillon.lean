module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantinos Gaitanas, "On subset sums of
   $\mathbb{Z}_n^{\times}$ which are equally distributed modulo $n$", arXiv:2304.14141 (v1),
   https://arxiv.org/abs/2304.14141, DOI: https://doi.org/10.1007/s00013-023-01853-2. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Transcendental.Baker
public import PaperLib.NumberTheory.TwoPowerCyclotomic.DedekindRegulator
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Papers.arxiv_2304_14141.Defs
import Mathlib.Algebra.IsPrimePow
import Mathlib.Analysis.Complex.Exponential
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval

/-!
# Theorem 2.2, Part 1 (Chatterjee–Dhillon Criterion for $L_1 \cup \{\pi\}$)

This module formalizes Theorem 2.2, Part 1 (`\label{ChaDhi}`, `main.tex:98-101`)
of `arXiv:2304.14141v1` and provides the Baker + Dirichlet-character engine used for Part 2 in
`Papers.arxiv_2304_14141.ChatterjeeDhillonPart2`:

1. **Cyclotomic sine-logarithm index sets and families** (`cyclotomicLogIndices1`,
   `cyclotomicLogIndices2`, `cyclotomicLogVal`, `cyclotomicLogFamily1`, `cyclotomicLogFamily2`):
   the index sets $\{1 \le a \le (q-1)/2 : \gcd(a, q) = 1\}$ and
   $\{1 < a \le (q-1)/2 : \gcd(a, q) = 1\}$, the logarithm values $\log(2\sin(a\pi/q))$, and the
   augmented families $L_1 \cup \{\pi\}$ and $L_2 \cup \{\pi\}$ in $\mathbb{C}$.
2. **Baker reduction to $\mathbb{Q}$-linear independence**
   (`linearIndependent_cyclotomicLogFamily1_iff_rat`,
   `linearIndependent_cyclotomicLogFamily2_iff_rat`): using Baker's theorem on linear forms in
   logarithms (`TauCeti.linearIndependent_algebraic_iff_rat_of_algebraicLogs`),
   $\overline{\mathbb{Q}}$-linear independence of $L_i \cup \{\pi\}$ is equivalent to
   $\mathbb{Q}$-linear independence of $L_i$.
3. **Proof of Theorem 2.2, Part 1 (`\label{part 4}`, `main.tex:101`)** (`theorem_2_2_part1`,
   `linearIndependent_rat_cyclotomicLogVal1_iff_isPrimePow`): for any odd integer $q \ge 3$, the
   elements of $L_1$ and $\pi$ are linearly independent over $\overline{\mathbb{Q}}$ if and only if
   $q$ is a prime power.
-/

public section

namespace Papers.arxiv_2304_14141

open scoped BigOperators ComplexConjugate Polynomial

/-! ### 1. Cyclotomic Sine-Logarithm Sets $L_1$ and $L_2$ -/

section CyclotomicLogSets

/-- The index set $\{a \in \mathbb{N} : 1 \le a \le (q - 1) / 2,\ \gcd(a, q) = 1\}$ for the
cyclotomic sine-logarithm set $L_1$ in Theorem 2.2, Part 1 (`main.tex:101`). -/
def cyclotomicLogIndices1 (q : ℕ) : Finset ℕ :=
  (Finset.Icc 1 ((q - 1) / 2)).filter (fun a ↦ a.Coprime q)

lemma cyclotomicLogIndices1_def (q : ℕ) :
    cyclotomicLogIndices1 q = (Finset.Icc 1 ((q - 1) / 2)).filter (fun a ↦ a.Coprime q) := by rfl

@[simp, grind =]
theorem mem_cyclotomicLogIndices1_iff {q a : ℕ} :
    a ∈ cyclotomicLogIndices1 q ↔ (1 ≤ a ∧ a ≤ (q - 1) / 2) ∧ a.Coprime q := by
  rw [cyclotomicLogIndices1_def, Finset.mem_filter, Finset.mem_Icc]

/-- The index set $\{a \in \mathbb{N} : 1 < a \le (q - 1) / 2,\ \gcd(a, q) = 1\}$ for the
cyclotomic sine-logarithm set $L_2$ in Theorem 2.2, Part 2 (`main.tex:102`). -/
def cyclotomicLogIndices2 (q : ℕ) : Finset ℕ :=
  (Finset.Icc 2 ((q - 1) / 2)).filter (fun a ↦ a.Coprime q)

lemma cyclotomicLogIndices2_def (q : ℕ) :
    cyclotomicLogIndices2 q = (Finset.Icc 2 ((q - 1) / 2)).filter (fun a ↦ a.Coprime q) := by rfl

@[simp, grind =]
theorem mem_cyclotomicLogIndices2_iff {q a : ℕ} :
    a ∈ cyclotomicLogIndices2 q ↔ (2 ≤ a ∧ a ≤ (q - 1) / 2) ∧ a.Coprime q := by
  rw [cyclotomicLogIndices2_def, Finset.mem_filter, Finset.mem_Icc]

theorem cyclotomicLogIndices2_subset_cyclotomicLogIndices1 (q : ℕ) :
    cyclotomicLogIndices2 q ⊆ cyclotomicLogIndices1 q := by
  intro a ha
  rw [mem_cyclotomicLogIndices2_iff] at ha
  rw [mem_cyclotomicLogIndices1_iff]
  exact ⟨⟨by omega, ha.1.2⟩, ha.2⟩

/-- The cyclotomic sine-logarithm value $\log(2\sin(a\pi/q))$ (`main.tex:101-102`). -/
noncomputable def cyclotomicLogVal (q a : ℕ) : ℝ :=
  Real.log (2 * Real.sin ((a : ℝ) * Real.pi / (q : ℝ)))

lemma cyclotomicLogVal_def (q a : ℕ) :
    cyclotomicLogVal q a = Real.log (2 * Real.sin ((a : ℝ) * Real.pi / (q : ℝ))) := by rfl

/-- The family $L_1 \cup \{\pi\}$ indexed by `Option (cyclotomicLogIndices1 q)`, sending `none` to
$\pi$ and `some a` to $\log(2\sin(a\pi/q))$ (`main.tex:101`). -/
noncomputable def cyclotomicLogFamily1 (q : ℕ) : Option (cyclotomicLogIndices1 q) → ℂ :=
  fun o ↦ Option.elim o (Real.pi : ℂ) (fun a ↦ (cyclotomicLogVal q a.1 : ℂ))

lemma cyclotomicLogFamily1_def (q : ℕ) :
    cyclotomicLogFamily1 q =
      fun o ↦ Option.elim o (Real.pi : ℂ) (fun a ↦ (cyclotomicLogVal q a.1 : ℂ)) := by rfl

@[simp, grind =]
theorem cyclotomicLogFamily1_none (q : ℕ) :
    cyclotomicLogFamily1 q none = (Real.pi : ℂ) := by rfl

@[simp, grind =]
theorem cyclotomicLogFamily1_some (q : ℕ) (a : cyclotomicLogIndices1 q) :
    cyclotomicLogFamily1 q (some a) = (cyclotomicLogVal q a.1 : ℂ) := by rfl

/-- The family $L_2 \cup \{\pi\}$ indexed by `Option (cyclotomicLogIndices2 q)`, sending `none` to
$\pi$ and `some a` to $\log(2\sin(a\pi/q))$ (`main.tex:102`). -/
noncomputable def cyclotomicLogFamily2 (q : ℕ) : Option (cyclotomicLogIndices2 q) → ℂ :=
  fun o ↦ Option.elim o (Real.pi : ℂ) (fun a ↦ (cyclotomicLogVal q a.1 : ℂ))

lemma cyclotomicLogFamily2_def (q : ℕ) :
    cyclotomicLogFamily2 q =
      fun o ↦ Option.elim o (Real.pi : ℂ) (fun a ↦ (cyclotomicLogVal q a.1 : ℂ)) := by rfl

@[simp, grind =]
theorem cyclotomicLogFamily2_none (q : ℕ) :
    cyclotomicLogFamily2 q none = (Real.pi : ℂ) := by rfl

@[simp, grind =]
theorem cyclotomicLogFamily2_some (q : ℕ) (a : cyclotomicLogIndices2 q) :
    cyclotomicLogFamily2 q (some a) = (cyclotomicLogVal q a.1 : ℂ) := by rfl

theorem one_mem_cyclotomicLogIndices1 {q : ℕ} (hq : 3 ≤ q) :
    1 ∈ cyclotomicLogIndices1 q := by
  rw [mem_cyclotomicLogIndices1_iff]
  exact ⟨⟨le_rfl, by omega⟩, Nat.coprime_one_left q⟩

theorem two_mul_sin_pos_of_mem_cyclotomicLogIndices1 {q a : ℕ} (hq : 3 ≤ q)
    (ha : a ∈ cyclotomicLogIndices1 q) :
    0 < 2 * Real.sin ((a : ℝ) * Real.pi / (q : ℝ)) := by
  rcases mem_cyclotomicLogIndices1_iff.mp ha with ⟨⟨ha1, ha2⟩, _⟩
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have ha_lt_q : (a : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : a < q)
  refine mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi
    (div_pos (mul_pos ha_pos Real.pi_pos) hq_pos) ?_)
  rw [div_lt_iff₀ hq_pos]; nlinarith [Real.pi_pos]

theorem two_mul_sin_eq_norm_one_sub_exp {q a : ℕ} (hq : 1 ≤ q) (ha_le : a ≤ q) :
    2 * Real.sin ((a : ℝ) * Real.pi / (q : ℝ)) =
      ‖1 - Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (q : ℂ))‖ := by
  set θ : ℝ := (a : ℝ) * Real.pi / (q : ℝ)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hθ_nonneg : 0 ≤ θ :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg a) Real.pi_pos.le) hq_pos.le
  have hθ_le : θ ≤ Real.pi := by
    dsimp only [θ]; rw [div_le_iff₀ hq_pos]
    have : (a : ℝ) ≤ (q : ℝ) := by exact_mod_cast ha_le
    nlinarith [Real.pi_pos]
  have hsin_nonneg : 0 ≤ 2 * Real.sin θ :=
    mul_nonneg zero_le_two (Real.sin_nonneg_of_nonneg_of_le_pi hθ_nonneg hθ_le)
  have hexp_eq :
      Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (q : ℂ)) =
        Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) := by
    congr 1; dsimp only [θ]; push_cast; ring
  rw [hexp_eq, Complex.exp_ofReal_mul_I]
  have hnormSq :
      Complex.normSq (1 - (↑(Real.cos (2 * θ)) + ↑(Real.sin (2 * θ)) * Complex.I)) =
        (2 * Real.sin θ) ^ 2 := by
    rw [Complex.normSq_apply]; simp only [Complex.sub_re, Complex.one_re, Complex.add_re,
      Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im,
      mul_one, sub_zero, add_zero, Complex.sub_im, Complex.one_im, Complex.add_im, Complex.mul_im,
      zero_add, zero_sub]
    linear_combination Real.sin_sq_add_cos_sq (2 * θ) - 2 * Real.cos_two_mul θ -
      4 * Real.sin_sq_add_cos_sq θ
  rw [Complex.norm_def, hnormSq, Real.sqrt_sq hsin_nonneg]

theorem foldedResidue_mem_cyclotomicLogIndices1 {q x : ℕ} (hq : 3 ≤ q) (hodd : Odd q)
    (hcop : x.Coprime q) :
    foldedResidue q x ∈ cyclotomicLogIndices1 q := by
  rw [mem_cyclotomicLogIndices1_iff]
  have hndvd : ¬ q ∣ x := fun hdvd ↦ by
    have h1 : q ∣ Nat.gcd x q := Nat.dvd_gcd hdvd dvd_rfl
    rw [hcop.gcd_eq_one] at h1; have := Nat.le_of_dvd one_pos h1; omega
  exact ⟨⟨foldedResidue_pos_of_not_dvd (by omega) hndvd, foldedResidue_le_half hodd x⟩,
    coprime_foldedResidue_of_coprime (by omega) hcop⟩

private lemma isIntegral_rat_of_pow_eq_one {z : ℂ} {n : ℕ} (hn : 0 < n) (hz : z ^ n = 1) :
    IsIntegral ℚ z :=
  ⟨Polynomial.X ^ n - 1, Polynomial.monic_X_pow_sub_C (1 : ℚ) hn.ne', by simp [hz]⟩

private lemma isIntegral_rat_I : IsIntegral ℚ Complex.I :=
  isIntegral_rat_of_pow_eq_one (by decide : 0 < 4)
    (by norm_num [pow_succ, Complex.I_mul_I])

theorem isAlgebraic_two_mul_sin_pi_div (q a : ℕ) :
    IsAlgebraic ℚ (2 * Real.sin ((a : ℝ) * Real.pi / (q : ℝ))) := by
  by_cases hq0 : q = 0
  · subst hq0; simp [isAlgebraic_zero]
  · have h2q_pos : 0 < 2 * q := by omega
    set θ : ℝ := (a : ℝ) * Real.pi / (q : ℝ)
    set z₁ : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    set z₂ : ℂ := Complex.exp (-(θ : ℂ) * Complex.I)
    have hq_c_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq0
    have hz₁_pow : z₁ ^ (2 * q) = 1 := by
      dsimp only [z₁, θ]; rw [← Complex.exp_nat_mul]
      have harg : ((2 * q : ℕ) : ℂ) * ((((a : ℝ) * Real.pi / (q : ℝ) : ℝ) : ℂ) * Complex.I) =
          (a : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; field_simp [hq_c_ne]
      rw [harg, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
    have hz₂_pow : z₂ ^ (2 * q) = 1 := by
      have : z₂ = z₁⁻¹ := by dsimp only [z₁, z₂]; rw [← Complex.exp_neg, neg_mul]
      rw [this, inv_pow, hz₁_pow, inv_one]
    have hval_eq : ((2 * Real.sin θ : ℝ) : ℂ) = (-Complex.I) * (z₁ - z₂) := by
      dsimp only [z₁, z₂]
      have h2 : Complex.exp (-(θ : ℂ) * Complex.I) =
          (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
        have : (-(θ : ℂ) * Complex.I) = (((-θ : ℝ) : ℂ) * Complex.I) := by push_cast; ring
        rw [this, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
        simp only [Complex.ofReal_neg]; ring
      rw [Complex.exp_ofReal_mul_I, h2]
      simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
      calc (2 : ℂ) * (Real.sin θ : ℂ)
          = -(2 * (Real.sin θ : ℂ) * (Complex.I * Complex.I)) := by rw [Complex.I_mul_I]; ring
        _ = -Complex.I * ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I -
              ((Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I)) := by ring
    have hint_c : IsIntegral ℚ ((2 * Real.sin θ : ℝ) : ℂ) := by
      rw [hval_eq]
      exact isIntegral_rat_I.neg.mul
        ((isIntegral_rat_of_pow_eq_one h2q_pos hz₁_pow).sub
          (isIntegral_rat_of_pow_eq_one h2q_pos hz₂_pow))
    exact (isAlgebraic_algebraMap_iff Complex.ofReal_injective).mp hint_c.isAlgebraic

theorem ofReal_cyclotomicLogVal_mem_algebraicLogs (q a : ℕ) :
    (cyclotomicLogVal q a : ℂ) ∈ TauCeti.algebraicLogs := by
  rw [cyclotomicLogVal_def]
  exact TauCeti.ofReal_log_mem_algebraicLogs (isAlgebraic_two_mul_sin_pi_div q a)

end CyclotomicLogSets

/-! ### 2. Reduction from $\overline{\mathbb{Q}}$-Linear Independence with $\pi$ to $\mathbb{Q}$ -/

section BakerReduction

private lemma linearIndependent_option_pi_iff_rat {ι : Type*} [Finite ι] (v : ι → ℝ)
    (hv : ∀ i, (v i : ℂ) ∈ TauCeti.algebraicLogs) :
    LinearIndependent (integralClosure ℚ ℂ)
        (fun o : Option ι ↦ Option.elim o (Real.pi : ℂ) (fun i ↦ (v i : ℂ))) ↔
      LinearIndependent ℚ v := by
  let : Fintype ι := Fintype.ofFinite ι
  let f₁ : Option ι → ℂ := fun o ↦ Option.elim o (Real.pi : ℂ) (fun i ↦ (v i : ℂ))
  let f₂ : Option ι → ℂ := fun o ↦ Option.elim o ((Real.pi : ℂ) * Complex.I) (fun i ↦ (v i : ℂ))
  let Ibar : integralClosure ℚ ℂ := ⟨Complex.I, isIntegral_rat_I⟩
  have hI_mul_neg : Ibar * (-Ibar) = 1 := by
    apply Subtype.ext; change Complex.I * (-Complex.I) = 1; rw [mul_neg, Complex.I_mul_I, neg_neg]
  have hneg_mul_I : (-Ibar) * Ibar = 1 := by rw [mul_comm, hI_mul_neg]
  have h12 : LinearIndependent (integralClosure ℚ ℂ) f₁ ↔
      LinearIndependent (integralClosure ℚ ℂ) f₂ := by
    rw [Fintype.linearIndependent_iff, Fintype.linearIndependent_iff]
    constructor
    · intro h1 g hg o
      let g' : Option ι → integralClosure ℚ ℂ :=
        fun x ↦ Option.elim x (g none * Ibar) (fun i ↦ g (some i))
      have hg' : ∑ x : Option ι, g' x • f₁ x = 0 := by
        rw [Fintype.sum_option] at hg ⊢
        simp only [g', f₁, f₂, Option.elim_none, Option.elim_some, Subalgebra.smul_def,
          smul_eq_mul] at hg ⊢
        change ((g none : ℂ) * Complex.I) * (Real.pi : ℂ) + _ = 0; linear_combination hg
      cases o with
      | none =>
        have h0 := h1 g' hg' none; dsimp only [g', Option.elim_none] at h0
        calc g none = (g none * Ibar) * (-Ibar) := by rw [mul_assoc, hI_mul_neg, mul_one]
          _ = 0 := by rw [h0, zero_mul]
      | some i => exact h1 g' hg' (some i)
    · intro h2 g hg o
      let g' : Option ι → integralClosure ℚ ℂ :=
        fun x ↦ Option.elim x (g none * (-Ibar)) (fun i ↦ g (some i))
      have hg' : ∑ x : Option ι, g' x • f₂ x = 0 := by
        rw [Fintype.sum_option] at hg ⊢
        simp only [g', f₁, f₂, Option.elim_none, Option.elim_some, Subalgebra.smul_def,
          smul_eq_mul] at hg ⊢
        change ((g none : ℂ) * (-Complex.I)) * ((Real.pi : ℂ) * Complex.I) + _ = 0
        have hmul : ((g none : ℂ) * (-Complex.I)) * ((Real.pi : ℂ) * Complex.I) =
            (g none : ℂ) * (Real.pi : ℂ) := by
          calc _ = -(g none : ℂ) * (Real.pi : ℂ) * (Complex.I * Complex.I) := by ring
            _ = (g none : ℂ) * (Real.pi : ℂ) := by rw [Complex.I_mul_I]; ring
        rw [hmul]; exact hg
      cases o with
      | none =>
        have h0 := h2 g' hg' none; dsimp only [g', Option.elim_none] at h0
        calc g none = (g none * (-Ibar)) * Ibar := by rw [mul_assoc, hneg_mul_I, mul_one]
          _ = 0 := by rw [h0, zero_mul]
      | some i => exact h2 g' hg' (some i)
  have hf₂_logs : ∀ o : Option ι, f₂ o ∈ TauCeti.algebraicLogs := fun o ↦
    Option.casesOn o TauCeti.pi_mul_I_mem_algebraicLogs hv
  have h34 : LinearIndependent ℚ f₂ ↔ LinearIndependent ℚ v := by
    rw [Fintype.linearIndependent_iff, Fintype.linearIndependent_iff]
    constructor
    · intro h3 g hg i
      refine h3 (fun o ↦ Option.elim o 0 g) ?_ (some i)
      rw [Fintype.sum_option]
      simp only [f₂, Option.elim_none, Option.elim_some, zero_smul, zero_add]
      have hcast : ∑ x : ι, g x • (v x : ℂ) = ((∑ x : ι, g x • v x : ℝ) : ℂ) := by
        push_cast; exact Finset.sum_congr rfl fun x _ ↦ by simp [Rat.smul_def]
      rw [hcast, hg, Complex.ofReal_zero]
    · intro h4 g hg o
      rw [Fintype.sum_option] at hg
      simp only [f₂, Option.elim_none, Option.elim_some, Rat.smul_def] at hg
      have him : (g none : ℝ) * Real.pi = 0 := by
        simpa [Complex.im_sum] using congrArg Complex.im hg
      have hg_none : g none = 0 :=
        Rat.cast_eq_zero.mp ((mul_eq_zero.mp him).resolve_right Real.pi_ne_zero)
      cases o with
      | none => exact hg_none
      | some i =>
        have hre : ∑ x : ι, g (some x) • v x = 0 := by
          have hre0 : ∑ x : ι, (g (some x) : ℝ) * v x = 0 := by
            simpa [Complex.re_sum] using congrArg Complex.re hg
          simpa [Rat.smul_def] using hre0
        exact h4 (fun x ↦ g (some x)) hre i
  exact h12.trans
    ((TauCeti.linearIndependent_algebraic_iff_rat_of_algebraicLogs hf₂_logs).trans h34)

/-- By Baker's theorem, the augmented family $L_1 \cup \{\pi\}$ (`cyclotomicLogFamily1 q`) is
linearly independent over $\overline{\mathbb{Q}}$ if and only if $L_1$ is linearly independent over
$\mathbb{Q}$. -/
theorem linearIndependent_cyclotomicLogFamily1_iff_rat (q : ℕ) :
    LinearIndependent (integralClosure ℚ ℂ) (cyclotomicLogFamily1 q) ↔
      LinearIndependent ℚ (fun a : cyclotomicLogIndices1 q ↦ cyclotomicLogVal q a.1) :=
  linearIndependent_option_pi_iff_rat
    (fun a : cyclotomicLogIndices1 q ↦ cyclotomicLogVal q a.1)
    (fun a ↦ ofReal_cyclotomicLogVal_mem_algebraicLogs q a.1)

/-- By Baker's theorem, the augmented family $L_2 \cup \{\pi\}$ (`cyclotomicLogFamily2 q`) is
linearly independent over $\overline{\mathbb{Q}}$ if and only if $L_2$ is linearly independent over
$\mathbb{Q}$. -/
theorem linearIndependent_cyclotomicLogFamily2_iff_rat (q : ℕ) :
    LinearIndependent (integralClosure ℚ ℂ) (cyclotomicLogFamily2 q) ↔
      LinearIndependent ℚ (fun a : cyclotomicLogIndices2 q ↦ cyclotomicLogVal q a.1) :=
  linearIndependent_option_pi_iff_rat
    (fun a : cyclotomicLogIndices2 q ↦ cyclotomicLogVal q a.1)
    (fun a ↦ ofReal_cyclotomicLogVal_mem_algebraicLogs q a.1)

end BakerReduction

/-! ### 3. Proof of Theorem 2.2, Part 1 (`\label{part 4}`, `main.tex:101`) -/

section Theorem22Part1

/-- The primitive root of unity $\exp(2\pi i \cdot u / q)$ attached to a unit
$u \in (\mathbb{Z}/q\mathbb{Z})^{\times}$. -/
noncomputable def unitExp (q : ℕ) (u : (ZMod q)ˣ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (((u : ZMod q).val : ℝ) / (q : ℝ)))

lemma unitExp_def (q : ℕ) (u : (ZMod q)ˣ) :
    unitExp q u =
      Complex.exp (2 * Real.pi * Complex.I * (((u : ZMod q).val : ℝ) / (q : ℝ))) := by rfl

theorem unitExp_eq_div (q : ℕ) (u : (ZMod q)ˣ) :
    unitExp q u =
      Complex.exp (2 * Real.pi * Complex.I * (((u : ZMod q).val : ℕ) : ℂ) / (q : ℂ)) := by
  rw [unitExp_def]; congr 1; push_cast; ring

private lemma unitExp_ne_one {q : ℕ} (hq : 1 < q) (u : (ZMod q)ˣ) :
    unitExp q u ≠ 1 := by
  have : NeZero q := ⟨by omega⟩; have : Fact (1 < q) := ⟨hq⟩
  intro h1; rw [unitExp_def, Complex.exp_eq_one_iff] at h1; obtain ⟨k, hk⟩ := h1
  have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hbk_c : ((((u : ZMod q).val : ℝ) / (q : ℝ) : ℝ) : ℂ) = (k : ℂ) := by
    apply mul_left_cancel₀ h2pi
    calc (2 * Real.pi * Complex.I : ℂ) * (((u : ZMod q).val : ℝ) / (q : ℝ) : ℝ)
        = 2 * Real.pi * Complex.I * (((u : ZMod q).val : ℝ) / (q : ℝ)) := by push_cast; ring
      _ = k * (2 * Real.pi * Complex.I) := hk
      _ = (2 * Real.pi * Complex.I) * k := by ring
  have hbk : ((u : ZMod q).val : ℝ) / (q : ℝ) = (k : ℝ) := by exact_mod_cast hbk_c
  have hu_pos : 0 < (u : ZMod q).val :=
    Nat.pos_of_ne_zero fun h0 ↦ u.ne_zero ((ZMod.val_eq_zero (u : ZMod q)).mp h0)
  have hq_r_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hk0 : (0 : ℤ) < k := by
    have : (0 : ℝ) < (k : ℝ) := by rw [← hbk]; exact div_pos (by exact_mod_cast hu_pos) hq_r_pos
    exact_mod_cast this
  have hk1 : k < 1 := by
    have : (k : ℝ) < 1 := by
      rw [← hbk, div_lt_one hq_r_pos]; exact_mod_cast ZMod.val_lt (u : ZMod q)
    exact_mod_cast this
  omega

private lemma norm_one_sub_unitExp_pos {q : ℕ} (hq : 1 < q) (u : (ZMod q)ˣ) :
    0 < ‖1 - unitExp q u‖ :=
  norm_pos_iff.mpr (sub_ne_zero.mpr (unitExp_ne_one hq u).symm)

/-- Fold a unit `u : (ZMod q)ˣ` into its representative in `cyclotomicLogIndices1 q`. -/
def unitToLogIndex1 {q : ℕ} (hq : 3 ≤ q) (hodd : Odd q) (u : (ZMod q)ˣ) :
    cyclotomicLogIndices1 q :=
  ⟨foldedResidue q (u : ZMod q).val,
    foldedResidue_mem_cyclotomicLogIndices1 hq hodd (ZMod.val_coe_unit_coprime u)⟩

lemma unitToLogIndex1_def {q : ℕ} (hq : 3 ≤ q) (hodd : Odd q) (u : (ZMod q)ˣ) :
    unitToLogIndex1 hq hodd u =
      ⟨foldedResidue q (u : ZMod q).val,
        foldedResidue_mem_cyclotomicLogIndices1 hq hodd (ZMod.val_coe_unit_coprime u)⟩ := by rfl

/-- Embed an index `a : cyclotomicLogIndices1 q` into `(ZMod q)ˣ`. -/
def logIndex1ToUnit {q : ℕ} (a : cyclotomicLogIndices1 q) : (ZMod q)ˣ :=
  ZMod.unitOfCoprime a.1 (mem_cyclotomicLogIndices1_iff.mp a.2).2

lemma logIndex1ToUnit_def {q : ℕ} (a : cyclotomicLogIndices1 q) :
    logIndex1ToUnit a = ZMod.unitOfCoprime a.1 (mem_cyclotomicLogIndices1_iff.mp a.2).2 := by rfl

theorem val_logIndex1ToUnit {q : ℕ} (hq : 3 ≤ q) (a : cyclotomicLogIndices1 q) :
    (logIndex1ToUnit a : ZMod q).val = a.1 := by
  have : NeZero q := ⟨by omega⟩
  rcases mem_cyclotomicLogIndices1_iff.mp a.2 with ⟨⟨_, ha_le⟩, _⟩
  rw [logIndex1ToUnit_def, ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt (by omega)]

private lemma val_neg_unit {q : ℕ} (hq : 3 ≤ q) (u : (ZMod q)ˣ) :
    ((-u : (ZMod q)ˣ) : ZMod q).val = q - (u : ZMod q).val := by
  have : NeZero q := ⟨by omega⟩; have : Fact (1 < q) := ⟨by omega⟩
  rw [Units.val_neg, ZMod.neg_val, ite_eq_right_iff.mpr fun h ↦ absurd h u.ne_zero]

theorem unitToLogIndex1_neg {q : ℕ} (hq : 3 ≤ q) (hodd : Odd q) (u : (ZMod q)ˣ) :
    unitToLogIndex1 hq hodd (-u) = unitToLogIndex1 hq hodd u := by
  have : NeZero q := ⟨by omega⟩; have : Fact (1 < q) := ⟨by omega⟩
  apply Subtype.ext; rw [unitToLogIndex1_def, unitToLogIndex1_def]; dsimp only
  rw [val_neg_unit hq u]
  have hu_pos : 0 < (u : ZMod q).val :=
    Nat.pos_of_ne_zero fun h0 ↦ u.ne_zero ((ZMod.val_eq_zero (u : ZMod q)).mp h0)
  exact foldedResidue_sub_self hu_pos (ZMod.val_lt (u : ZMod q))

theorem unitToLogIndex1_logIndex1ToUnit {q : ℕ} (hq : 3 ≤ q) (hodd : Odd q)
    (a : cyclotomicLogIndices1 q) :
    unitToLogIndex1 hq hodd (logIndex1ToUnit a) = a := by
  rcases mem_cyclotomicLogIndices1_iff.mp a.2 with ⟨⟨ha1, ha_le⟩, _⟩
  apply Subtype.ext; rw [unitToLogIndex1_def]; dsimp only
  rw [val_logIndex1ToUnit hq a, foldedResidue_of_lt (by omega)]; exact min_eq_left (by omega)

private def logIndex1BoolEquivUnits {q : ℕ} (hq : 3 ≤ q) (hodd : Odd q) :
    cyclotomicLogIndices1 q × Bool ≃ (ZMod q)ˣ where
  toFun p := if p.2 then -logIndex1ToUnit p.1 else logIndex1ToUnit p.1
  invFun u := (unitToLogIndex1 hq hodd u, decide ((q - 1) / 2 < (u : ZMod q).val))
  left_inv := fun ⟨a, b⟩ ↦ by
    rcases mem_cyclotomicLogIndices1_iff.mp a.2 with ⟨⟨ha1, ha_le⟩, _⟩
    have hq_mod : q % 2 = 1 := Nat.odd_iff.mp hodd
    cases b <;> dsimp only
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [unitToLogIndex1_logIndex1ToUnit, val_logIndex1ToUnit hq a, decide_eq_false (by omega)]
    · simp only [↓reduceIte]
      rw [unitToLogIndex1_neg, unitToLogIndex1_logIndex1ToUnit,
        val_neg_unit hq (logIndex1ToUnit a), val_logIndex1ToUnit hq a, decide_eq_true (by omega)]
  right_inv := fun u ↦ by
    have : NeZero q := ⟨by omega⟩; have : Fact (1 < q) := ⟨by omega⟩
    have hu_pos : 0 < (u : ZMod q).val :=
      Nat.pos_of_ne_zero fun h0 ↦ u.ne_zero ((ZMod.val_eq_zero (u : ZMod q)).mp h0)
    have hu_lt : (u : ZMod q).val < q := ZMod.val_lt (u : ZMod q)
    have hq_mod : q % 2 = 1 := Nat.odd_iff.mp hodd; dsimp only
    by_cases hgt : (q - 1) / 2 < (u : ZMod q).val
    · rw [decide_eq_true hgt]; simp only [↓reduceIte]; apply Units.ext; apply ZMod.val_injective
      rw [val_neg_unit hq, val_logIndex1ToUnit hq, unitToLogIndex1_def]; dsimp only
      rw [foldedResidue_of_lt hu_lt, min_eq_right (by omega)]; omega
    · rw [decide_eq_false hgt]; simp only [Bool.false_eq_true, ↓reduceIte]
      apply Units.ext; apply ZMod.val_injective
      rw [val_logIndex1ToUnit hq, unitToLogIndex1_def]; dsimp only
      rw [foldedResidue_of_lt hu_lt, min_eq_left (by omega)]

theorem log_norm_one_sub_unitExp_eq_cyclotomicLogVal {q : ℕ} (hq : 3 ≤ q) (hodd : Odd q)
    (u : (ZMod q)ˣ) :
    Real.log ‖1 - unitExp q u‖ = cyclotomicLogVal q (unitToLogIndex1 hq hodd u).1 := by
  have : NeZero q := ⟨by omega⟩; have : Fact (1 < q) := ⟨by omega⟩
  have hu_lt : (u : ZMod q).val < q := ZMod.val_lt (u : ZMod q)
  rw [unitExp_eq_div, ← two_mul_sin_eq_norm_one_sub_exp (by omega) hu_lt.le, cyclotomicLogVal_def]
  congr 2; rw [unitToLogIndex1_def]; dsimp only; rw [foldedResidue_of_lt hu_lt]
  rcases min_cases (u : ZMod q).val (q - (u : ZMod q).val) with ⟨hmin, _⟩ | ⟨hmin, _⟩
  · rw [hmin]
  · rw [hmin, Nat.cast_sub hu_lt.le]
    have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsub : ((q : ℝ) - ((u : ZMod q).val : ℝ)) * Real.pi / (q : ℝ) =
        Real.pi - ((u : ZMod q).val : ℝ) * Real.pi / (q : ℝ) := by field_simp [hq_ne]
    rw [hsub, Real.sin_pi_sub]

theorem sum_units_eq_two_mul_sum_cyclotomicLogIndices1 {q : ℕ} [NeZero q] (hq : 3 ≤ q)
    (hodd : Odd q) (g : cyclotomicLogIndices1 q → ℝ) :
    ∑ u : (ZMod q)ˣ, g (unitToLogIndex1 hq hodd u) =
      2 * ∑ a : cyclotomicLogIndices1 q, g a := by
  rw [← (logIndex1BoolEquivUnits hq hodd).sum_comp, Fintype.sum_prod_type]
  have hinner (a : cyclotomicLogIndices1 q) :
      ∑ b : Bool, g (unitToLogIndex1 hq hodd (logIndex1BoolEquivUnits hq hodd (a, b))) =
        2 * g a := by
    have hpair (b : Bool) :
        unitToLogIndex1 hq hodd (logIndex1BoolEquivUnits hq hodd (a, b)) = a :=
      congrArg Prod.fst ((logIndex1BoolEquivUnits hq hodd).symm_apply_apply (a, b))
    simp_rw [hpair]; simp [two_mul]
  simp_rw [hinner, ← Finset.mul_sum]

theorem sum_units_eq_range_filter_coprime {M : Type*} [AddCommMonoid M] {q : ℕ} [NeZero q]
    (f : ℕ → M) :
    ∑ u : (ZMod q)ˣ, f (u : ZMod q).val =
      ∑ x ∈ (Finset.range q).filter (fun x ↦ x.Coprime q), f x := by
  refine Finset.sum_nbij' (fun u : (ZMod q)ˣ ↦ (u : ZMod q).val)
    (fun x : ℕ ↦ if hx : x.Coprime q then ZMod.unitOfCoprime x hx else 1) ?_ ?_ ?_ ?_ ?_
  · intro u _
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt (u : ZMod q)),
      ZMod.val_coe_unit_coprime u⟩
  · intro _ _; exact Finset.mem_univ _
  · intro u _
    apply Units.ext
    rw [dite_eq_left_of_eq_true (eq_true (ZMod.val_coe_unit_coprime u)), ZMod.coe_unitOfCoprime,
      ZMod.natCast_zmod_val]
  · intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxr, hxc⟩
    rw [dite_eq_left_of_eq_true (eq_true hxc), ZMod.coe_unitOfCoprime,
      ZMod.val_natCast_of_lt (Finset.mem_range.mp hxr)]
  · intro _ _; rfl

theorem sum_weighted_log_norm_one_sub_exp_mul_filter_coprime
    {d r : ℕ} [NeZero d] (hd : 1 < d) (hr : 1 ≤ r) (χ : ZMod d → ℂ) :
    ∑ x ∈ (Finset.range (d * r)).filter (fun x ↦ x.Coprime d),
        χ (x : ZMod d) *
          ((Real.log ‖1 - Complex.exp (2 * Real.pi * Complex.I *
            (x : ℂ) / ((d * r : ℕ) : ℂ))‖ : ℝ) : ℂ) =
      ∑ b : (ZMod d)ˣ, χ (b : ZMod d) * ((Real.log ‖1 - unitExp d b‖ : ℝ) : ℂ) := by
  have hd_pos : 0 < d := by omega
  let toNat : (ZMod d)ˣ × Fin r → ℕ := fun p ↦ (p.1 : ZMod d).val + (p.2 : ℕ) * d
  have htoNat_mem (p : (ZMod d)ˣ × Fin r) :
      toNat p ∈ (Finset.range (d * r)).filter (fun x ↦ x.Coprime d) := by
    rcases p with ⟨b, k⟩; rw [Finset.mem_filter, Finset.mem_range]
    have hb_lt : (b : ZMod d).val < d := ZMod.val_lt (b : ZMod d)
    have hlt : (b : ZMod d).val + (k : ℕ) * d < d * r := by
      calc (b : ZMod d).val + (k : ℕ) * d < d + (k : ℕ) * d := by omega
        _ = d * ((k : ℕ) + 1) := by ring
        _ ≤ d * r := Nat.mul_le_mul_left d k.isLt
    exact ⟨hlt, (Nat.coprime_add_mul_right_left _ d (k : ℕ)).mpr (ZMod.val_coe_unit_coprime b)⟩
  have hbij :
      ∑ x ∈ (Finset.range (d * r)).filter (fun x ↦ x.Coprime d),
          χ (x : ZMod d) *
            ((Real.log ‖1 - Complex.exp (2 * Real.pi * Complex.I *
              (x : ℂ) / ((d * r : ℕ) : ℂ))‖ : ℝ) : ℂ) =
        ∑ p : (ZMod d)ˣ × Fin r,
          χ (toNat p : ZMod d) *
            ((Real.log ‖1 - Complex.exp (2 * Real.pi * Complex.I *
              (toNat p : ℂ) / ((d * r : ℕ) : ℂ))‖ : ℝ) : ℂ) := by
    refine (Finset.sum_nbij toNat (fun p _ ↦ htoNat_mem p) ?_ ?_ (fun _ _ ↦ rfl)).symm
    · rintro ⟨b₁, k₁⟩ _ ⟨b₂, k₂⟩ _ h; dsimp only [toNat] at h
      have hdiv : ((b₁ : ZMod d).val + (k₁ : ℕ) * d) / d =
          ((b₂ : ZMod d).val + (k₂ : ℕ) * d) / d := congrArg (· / d) h
      rw [Nat.add_mul_div_right _ _ hd_pos, Nat.add_mul_div_right _ _ hd_pos,
        Nat.div_eq_zero_iff.mpr (Or.inr (ZMod.val_lt (b₁ : ZMod d))),
        Nat.div_eq_zero_iff.mpr (Or.inr (ZMod.val_lt (b₂ : ZMod d))),
        zero_add, zero_add] at hdiv
      have hk : k₁ = k₂ := Fin.ext hdiv; subst hk
      have hb_val : (b₁ : ZMod d).val = (b₂ : ZMod d).val := Nat.add_right_cancel h
      exact Prod.ext (Units.ext (ZMod.val_injective d hb_val)) rfl
    · intro x hx; rcases Finset.mem_filter.mp hx with ⟨hxr, hxc⟩
      have hmod_cop : (x % d).Coprime d := by rw [Nat.Coprime, ← Nat.gcd_rec]; exact hxc.symm
      let b : (ZMod d)ˣ := ZMod.unitOfCoprime (x % d) hmod_cop
      have hb_val : (b : ZMod d).val = x % d := by
        dsimp only [b]; rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt (Nat.mod_lt x hd_pos)]
      refine ⟨(b, ⟨x / d, Nat.div_lt_of_lt_mul (Finset.mem_range.mp hxr)⟩),
        Finset.mem_univ _, ?_⟩
      dsimp only [toNat]; rw [hb_val]; exact Nat.mod_add_div' x d
  rw [hbij, Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hχ_eq (k : Fin r) : χ (toNat (b, k) : ZMod d) = χ (b : ZMod d) := by
    congr 1; dsimp only [toNat]; push_cast
    rw [ZMod.natCast_self, mul_zero, add_zero, ZMod.natCast_zmod_val]
  simp_rw [hχ_eq, ← Finset.mul_sum]; congr 1; rw [← Complex.ofReal_sum]; congr 1
  set z : ℂ := Complex.exp (2 * Real.pi * Complex.I * (((b : ZMod d).val : ℝ) / ((d * r : ℕ) : ℝ)))
  have hd_c_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hr_c_ne : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hzr_eq : z ^ r = unitExp d b := by
    dsimp only [z]; rw [unitExp_def, ← Complex.exp_nat_mul]; congr 1
    push_cast; field_simp [hd_c_ne, hr_c_ne]
  have hterm_eq (k : Fin r) :
      Real.log ‖1 - Complex.exp (2 * Real.pi * Complex.I *
          (toNat (b, k) : ℂ) / ((d * r : ℕ) : ℂ))‖ =
        Real.log ‖1 - Complex.exp (2 * Real.pi * Complex.I * ((k : ℕ) : ℂ) / (r : ℂ)) * z‖ := by
    congr 2; dsimp only [z, toNat]; rw [← Complex.exp_add]; congr 2
    push_cast; field_simp [hd_c_ne, hr_c_ne]; ring
  simp_rw [hterm_eq]
  rw [Real.sum_log_norm_one_sub_exp_shift hr (hzr_eq ▸ unitExp_ne_one hd b), hzr_eq]

theorem sum_weighted_log_norm_mul_prime_pow
    {d p m : ℕ} [NeZero d] [NeZero (d * p ^ m)] (hd : 1 < d) (hp : p.Prime) (hm : 1 ≤ m)
    (hcop : d.Coprime p) (χ : DirichletCharacter ℂ d) :
    ∑ u : (ZMod (d * p ^ m))ˣ,
        χ (u : ZMod (d * p ^ m)).val *
          ((Real.log ‖1 - unitExp (d * p ^ m) u‖ : ℝ) : ℂ) =
      (1 - χ p) *
        ∑ b : (ZMod d)ˣ, χ (b : ZMod d) * ((Real.log ‖1 - unitExp d b‖ : ℝ) : ℂ) := by
  have hpm_pos : 1 ≤ p ^ m := Nat.one_le_pow m p hp.pos
  have hpm1_pos : 1 ≤ p ^ (m - 1) := Nat.one_le_pow (m - 1) p hp.pos
  let term (x : ℕ) : ℂ :=
    χ (x : ZMod d) *
      ((Real.log ‖1 - Complex.exp (2 * Real.pi * Complex.I *
        (x : ℂ) / ((d * p ^ m : ℕ) : ℂ))‖ : ℝ) : ℂ)
  have hlhs :
      ∑ u : (ZMod (d * p ^ m))ˣ,
          χ (u : ZMod (d * p ^ m)).val *
            ((Real.log ‖1 - unitExp (d * p ^ m) u‖ : ℝ) : ℂ) =
        ∑ x ∈ (Finset.range (d * p ^ m)).filter (fun x ↦ x.Coprime (d * p ^ m)), term x := by
    rw [← sum_units_eq_range_filter_coprime term]
    refine Finset.sum_congr rfl fun u _ ↦ by dsimp only [term]; rw [unitExp_eq_div]
  rw [hlhs]
  let S := (Finset.range (d * p ^ m)).filter (fun x ↦ x.Coprime d)
  have hpart := (Finset.sum_filter_add_sum_filter_not S (fun x ↦ ¬ p ∣ x) term).symm
  have hS_not_dvd : S.filter (fun x ↦ ¬ p ∣ x) =
      (Finset.range (d * p ^ m)).filter (fun x ↦ x.Coprime (d * p ^ m)) := by
    ext x; simp only [S, Finset.mem_filter, Finset.mem_range]
    rw [Nat.coprime_mul_iff_right, Nat.coprime_pow_right_iff (by omega : 0 < m),
      hp.coprime_iff_not_dvd.symm, Nat.coprime_comm (m := p) (n := x), and_assoc]
  have hS_dvd : S.filter (fun x ↦ ¬ ¬ p ∣ x) =
      (Finset.range (d * p ^ m)).filter (fun x ↦ x.Coprime d ∧ p ∣ x) := by
    ext x; simp only [S, Finset.mem_filter, not_not, and_assoc]
  rw [hS_not_dvd, hS_dvd] at hpart
  have hsum_S : ∑ x ∈ S, term x =
      ∑ b : (ZMod d)ˣ, χ (b : ZMod d) * ((Real.log ‖1 - unitExp d b‖ : ℝ) : ℂ) :=
    sum_weighted_log_norm_one_sub_exp_mul_filter_coprime hd hpm_pos (fun z ↦ χ z)
  have hsum_dvd :
      ∑ x ∈ (Finset.range (d * p ^ m)).filter (fun x ↦ x.Coprime d ∧ p ∣ x), term x =
        χ p * ∑ b : (ZMod d)ˣ, χ (b : ZMod d) * ((Real.log ‖1 - unitExp d b‖ : ℝ) : ℂ) := by
    rw [← sum_weighted_log_norm_one_sub_exp_mul_filter_coprime hd hpm1_pos (fun z ↦ χ z),
      Finset.mul_sum]
    have hpm_eq : d * p ^ m = p * (d * p ^ (m - 1)) := by
      have : p ^ m = p * p ^ (m - 1) := by rw [← pow_succ', Nat.sub_add_cancel hm]
      rw [this]; ring
    refine (Finset.sum_nbij (fun y : ℕ ↦ p * y) ?_ ?_ ?_ ?_).symm
    · intro y hy; rcases Finset.mem_filter.mp hy with ⟨hyr, hyc⟩
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨hpm_eq ▸ Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hyr) hp.pos,
        Nat.Coprime.mul_left hcop.symm hyc, dvd_mul_right p y⟩
    · intro y₁ _ y₂ _ h; exact Nat.eq_of_mul_eq_mul_left hp.pos h
    · intro x hx; rcases Finset.mem_filter.mp hx with ⟨hxr, hxc, ⟨y, rfl⟩⟩
      exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        (Nat.lt_of_mul_lt_mul_left (hpm_eq ▸ Finset.mem_range.mp hxr)),
        (Nat.coprime_mul_iff_left.mp hxc).2⟩, rfl⟩
    · intro y _; dsimp only [term]
      have hχ_mul : χ ((p * y : ℕ) : ZMod d) = χ p * χ (y : ZMod d) := by
        push_cast; exact map_mul χ (p : ZMod d) (y : ZMod d)
      have hdiv_eq :
          2 * Real.pi * Complex.I * ((p * y : ℕ) : ℂ) / ((d * p ^ m : ℕ) : ℂ) =
            2 * Real.pi * Complex.I * (y : ℂ) / ((d * p ^ (m - 1) : ℕ) : ℂ) := by
        have hp_c_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        have hpm_c : ((d * p ^ m : ℕ) : ℂ) = (p : ℂ) * ((d * p ^ (m - 1) : ℕ) : ℂ) := by
          exact_mod_cast hpm_eq
        rw [hpm_c]; push_cast; field_simp [hp_c_ne]
      rw [hχ_mul, hdiv_eq]; ring
  rw [hsum_S, hsum_dvd] at hpart; linear_combination -hpart

/-- If $q \ge 3$ is an odd integer that is not a prime power, the sum of all elements in $L_1$
vanishes (`main.tex:101`). -/
theorem sum_cyclotomicLogVal_eq_zero_of_not_isPrimePow {q : ℕ} (hq : 3 ≤ q) (hodd : Odd q)
    (hnp : ¬ IsPrimePow q) :
    ∑ a : cyclotomicLogIndices1 q, cyclotomicLogVal q a.1 = 0 := by
  have : NeZero q := ⟨by omega⟩
  let p : ℕ := q.minFac; have hp : p.Prime := Nat.minFac_prime (by omega)
  let m : ℕ := q.factorization p
  have hm : 1 ≤ m := (hp.dvd_iff_one_le_factorization (by omega)).mp (Nat.minFac_dvd q)
  let d : ℕ := q / p ^ m
  have hd_mul : d * p ^ m = q := Nat.div_mul_cancel (Nat.ordProj_dvd q p)
  have hcop : d.Coprime p := (Nat.coprime_ordCompl hp (by omega : q ≠ 0)).symm
  have hd_gt1 : 1 < d := by
    have hd_pos : 0 < d := Nat.pos_of_ne_zero fun hd0 ↦ by rw [hd0, zero_mul] at hd_mul; omega
    have hd_ne1 : d ≠ 1 := fun hd1 ↦ by
      rw [hd1, one_mul] at hd_mul; exact hnp (hd_mul ▸ hp.isPrimePow.pow (by omega))
    omega
  have : NeZero d := ⟨by omega⟩
  have hunit_sum_c : ∑ u : (ZMod q)ˣ, ((Real.log ‖1 - unitExp q u‖ : ℝ) : ℂ) = 0 := by
    have hgen : ∀ (n : ℕ) [NeZero n], n = d * p ^ m →
        ∑ u : (ZMod n)ˣ, ((Real.log ‖1 - unitExp n u‖ : ℝ) : ℂ) = 0 := by
      rintro _ _ rfl
      have h1 := sum_weighted_log_norm_mul_prime_pow hd_gt1 hp hm hcop (1 : DirichletCharacter ℂ d)
      have hχ1 : (1 : DirichletCharacter ℂ d) p = 1 :=
        MulChar.one_apply ((ZMod.isUnit_iff_coprime p d).mpr hcop.symm)
      rw [hχ1, sub_self, zero_mul] at h1; rw [← h1]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hu_unit_d : IsUnit (((u : ZMod (d * p ^ m)).val : ℕ) : ZMod d) :=
        (ZMod.isUnit_iff_coprime _ d).mpr
          ((Nat.coprime_mul_iff_right.mp (ZMod.val_coe_unit_coprime u)).1)
      rw [MulChar.one_apply hu_unit_d, one_mul]
    exact hgen q hd_mul.symm
  have hunit_sum : ∑ u : (ZMod q)ˣ, Real.log ‖1 - unitExp q u‖ = 0 := by exact_mod_cast hunit_sum_c
  have h2 := sum_units_eq_two_mul_sum_cyclotomicLogIndices1 hq hodd
    (fun a ↦ cyclotomicLogVal q a.1)
  simp_rw [← log_norm_one_sub_unitExp_eq_cyclotomicLogVal hq hodd] at h2; linarith

theorem not_linearIndependent_rat_cyclotomicLogVal1_of_not_isPrimePow {q : ℕ} (hq : 3 ≤ q)
    (hodd : Odd q) (hnp : ¬ IsPrimePow q) :
    ¬ LinearIndependent ℚ (fun a : cyclotomicLogIndices1 q ↦ cyclotomicLogVal q a.1) := by
  intro hli
  have hc_sum : ∑ a : cyclotomicLogIndices1 q, (1 : ℚ) • cyclotomicLogVal q a.1 = 0 := by
    simpa using sum_cyclotomicLogVal_eq_zero_of_not_isPrimePow hq hodd hnp
  exact one_ne_zero
    (Fintype.linearIndependent_iff.mp hli (fun _ ↦ 1) hc_sum ⟨1, one_mem_cyclotomicLogIndices1 hq⟩)

private lemma unitExp_pow_val {q : ℕ} (hq : 1 < q) (u v : (ZMod q)ˣ) :
    (unitExp q u) ^ (v : ZMod q).val = unitExp q (u * v) := by
  have : NeZero q := ⟨by omega⟩
  set ζ₁ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (q : ℂ))
  have hζ₁ : IsPrimitiveRoot ζ₁ q := Complex.isPrimitiveRoot_exp q (by omega)
  have hu_eq : unitExp q u = ζ₁ ^ (u : ZMod q).val := by
    dsimp only [ζ₁]; rw [← Complex.exp_nat_mul, unitExp_eq_div]; congr 1; ring
  have huv_eq : unitExp q (u * v) = ζ₁ ^ ((u * v : (ZMod q)ˣ) : ZMod q).val := by
    dsimp only [ζ₁]; rw [← Complex.exp_nat_mul, unitExp_eq_div]; congr 1; ring
  rw [hu_eq, huv_eq, ← pow_mul]
  have hmod : ((u * v : (ZMod q)ˣ) : ZMod q).val = ((u : ZMod q).val * (v : ZMod q).val) % q := by
    rw [Units.val_mul, ZMod.val_mul]
  rw [hmod]
  set N := (u : ZMod q).val * (v : ZMod q).val
  conv_lhs => rw [← Nat.div_add_mod N q]
  rw [pow_add, pow_mul, hζ₁.pow_eq_one, one_pow, one_mul]

private lemma one_sub_unitExp_mul_inv {q : ℕ} (u : (ZMod q)ˣ) :
    (1 - unitExp q u) * (1 - (unitExp q u)⁻¹) = ((‖1 - unitExp q u‖ ^ 2 : ℝ) : ℂ) := by
  have hnorm : ‖unitExp q u‖ = 1 := by
    have h1 : 2 * Real.pi * Complex.I * (((u : ZMod q).val : ℝ) / (q : ℝ)) =
        (((2 * Real.pi * (((u : ZMod q).val : ℝ) / (q : ℝ)) : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [unitExp_def, h1]; exact Complex.norm_exp_ofReal_mul_I _
  have hinv : (unitExp q u)⁻¹ = conj (unitExp q u) := by
    apply inv_eq_of_mul_eq_one_right; rw [Complex.mul_conj', hnorm]; norm_num
  have hsub : 1 - conj (unitExp q u) = conj (1 - unitExp q u) := by simp
  rw [hinv, hsub, Complex.mul_conj']; push_cast; rfl

private lemma galois_conjugation_sum_int_log_norm_eq_zero {q : ℕ} [NeZero q] (hq : 3 ≤ q)
    (m : (ZMod q)ˣ → ℤ)
    (hsum : ∑ v : (ZMod q)ˣ, (m v : ℝ) * Real.log ‖1 - unitExp q v‖ = 0) (u : (ZMod q)ˣ) :
    ∑ v : (ZMod q)ˣ, (m v : ℝ) * Real.log ‖1 - unitExp q (u * v)‖ = 0 := by
  let K := CyclotomicField q ℚ
  have : IsCyclotomicExtension {q} ℚ K := CyclotomicField.isCyclotomicExtension q ℚ
  let ζ_K : K := IsCyclotomicExtension.zeta q ℚ K
  have hζ_K : IsPrimitiveRoot ζ_K q := IsCyclotomicExtension.zeta_spec q ℚ K
  have hirr : Irreducible (Polynomial.cyclotomic q ℚ) :=
    Polynomial.cyclotomic.irreducible_rat (by omega)
  let y : (ZMod q)ˣ → K := fun v ↦ (1 - ζ_K ^ (v : ZMod q).val) * (1 - (ζ_K ^ (v : ZMod q).val)⁻¹)
  let x : K := ∏ v : (ZMod q)ˣ, (y v) ^ (m v)
  have hprim (w : (ZMod q)ˣ) : IsPrimitiveRoot (unitExp q w) q := by
    have hζ₁ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / (q : ℂ))) q :=
      Complex.isPrimitiveRoot_exp q (by omega)
    have hw_eq : unitExp q w =
        (Complex.exp (2 * Real.pi * Complex.I / (q : ℂ))) ^ (w : ZMod q).val := by
      rw [← Complex.exp_nat_mul, unitExp_eq_div]; congr 1; ring
    rw [hw_eq]; exact hζ₁.pow_of_coprime (w : ZMod q).val (ZMod.val_coe_unit_coprime w)
  let σ (w : (ZMod q)ˣ) : K →ₐ[ℚ] ℂ :=
    (hζ_K.embeddingsEquivPrimitiveRoots ℂ hirr).symm
      ⟨unitExp q w, (mem_primitiveRoots (by omega)).mpr (hprim w)⟩
  have hσ_zeta (w : (ZMod q)ˣ) : σ w ζ_K = unitExp q w := by
    have h1 := hζ_K.embeddingsEquivPrimitiveRoots_apply_coe ℂ hirr (σ w)
    dsimp only [σ] at h1; rw [Equiv.apply_symm_apply] at h1; exact h1.symm
  have hσ_x (w : (ZMod q)ˣ) :
      σ w x = ((Real.exp (2 * ∑ v : (ZMod q)ˣ,
        (m v : ℝ) * Real.log ‖1 - unitExp q (w * v)‖) : ℝ) : ℂ) := by
    dsimp only [x]
    rw [map_prod, Finset.mul_sum, Real.exp_sum, Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    dsimp only [y]
    rw [map_zpow₀, map_mul, map_sub, map_sub, map_one, map_inv₀, map_pow, hσ_zeta,
      unitExp_pow_val (by omega), one_sub_unitExp_mul_inv, ← Complex.ofReal_zpow]
    congr 1
    have hpos : 0 < ‖1 - unitExp q (w * v)‖ := norm_one_sub_unitExp_pos (by omega) (w * v)
    have h1 : 2 * ((m v : ℝ) * Real.log ‖1 - unitExp q (w * v)‖) =
        (2 * Real.log ‖1 - unitExp q (w * v)‖) * (m v : ℝ) := by ring
    rw [h1, Real.exp_mul, Real.rpow_intCast, ← Real.log_rpow hpos, Real.rpow_two,
      Real.exp_log (sq_pos_of_pos hpos)]
  have hσ1_x : σ 1 x = 1 := by
    rw [hσ_x 1]; simp_rw [one_mul]; rw [hsum, mul_zero, Real.exp_zero, Complex.ofReal_one]
  have hx1 : x = 1 := (σ 1).injective (hσ1_x.trans (map_one (σ 1)).symm)
  have hσu_x : σ u x = 1 := by rw [hx1, map_one]
  rw [hσ_x u] at hσu_x
  have hexp_eq1 :
      Real.exp (2 * ∑ v : (ZMod q)ˣ, (m v : ℝ) * Real.log ‖1 - unitExp q (u * v)‖) = 1 := by
    exact_mod_cast hσu_x
  have h2_zero : 2 * ∑ v : (ZMod q)ˣ, (m v : ℝ) * Real.log ‖1 - unitExp q (u * v)‖ = 0 :=
    Real.exp_injective (hexp_eq1.trans Real.exp_zero.symm)
  linarith

private lemma galois_conjugation_sum_rat_log_norm_eq_zero {q : ℕ} [NeZero q] (hq : 3 ≤ q)
    (c : (ZMod q)ˣ → ℚ)
    (hsum : ∑ v : (ZMod q)ˣ, (c v : ℝ) * Real.log ‖1 - unitExp q v‖ = 0) (u : (ZMod q)ˣ) :
    ∑ v : (ZMod q)ˣ, (c v : ℝ) * Real.log ‖1 - unitExp q (u * v)‖ = 0 := by
  let D : ℕ := ∏ v : (ZMod q)ˣ, (c v).den
  have hD_pos : 0 < D := Finset.prod_pos fun v _ ↦ (c v).den_pos
  have hD_r_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  let m : (ZMod q)ˣ → ℤ := fun v ↦ (c v).num * ((D / (c v).den : ℕ) : ℤ)
  have hm_eq (v : (ZMod q)ˣ) : (m v : ℝ) = (D : ℝ) * (c v : ℝ) := by
    have hdvd : (c v).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ v)
    have hmul : ((c v).den : ℚ) * ((D / (c v).den : ℕ) : ℚ) = (D : ℚ) := by
      exact_mod_cast Nat.mul_div_cancel' hdvd
    have hden_ne : ((c v).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (c v).den_nz
    have hq_eq : (m v : ℚ) = (D : ℚ) * c v := by
      calc (m v : ℚ) = ((c v).num : ℚ) * ((D / (c v).den : ℕ) : ℚ) := by
            dsimp only [m]; push_cast; rfl
        _ = (((c v).den : ℚ) * ((D / (c v).den : ℕ) : ℚ)) *
              (((c v).num : ℚ) / ((c v).den : ℚ)) := by field_simp [hden_ne]
        _ = (D : ℚ) * c v := by rw [hmul, Rat.num_div_den]
    exact_mod_cast hq_eq
  have hm_sum : ∑ v : (ZMod q)ˣ, (m v : ℝ) * Real.log ‖1 - unitExp q v‖ = 0 := by
    simp_rw [hm_eq, mul_assoc, ← Finset.mul_sum]; rw [hsum, mul_zero]
  have hm_u := galois_conjugation_sum_int_log_norm_eq_zero hq m hm_sum u
  simp_rw [hm_eq, mul_assoc, ← Finset.mul_sum] at hm_u
  exact (mul_eq_zero.mp hm_u).resolve_left hD_r_ne

private lemma char_sum_mul_log_norm_sum_eq_zero {q : ℕ} [NeZero q] (hq : 3 ≤ q) (c : (ZMod q)ˣ → ℚ)
    (hsum : ∑ v : (ZMod q)ˣ, (c v : ℝ) * Real.log ‖1 - unitExp q v‖ = 0)
    (ψ : DirichletCharacter ℂ q) :
    (∑ v : (ZMod q)ˣ, ((c v : ℚ) : ℂ) * ψ (v : ZMod q)) *
      (∑ a : (ZMod q)ˣ, ψ⁻¹ (a : ZMod q) * ((Real.log ‖1 - unitExp q a‖ : ℝ) : ℂ)) = 0 := by
  have hgal (u : (ZMod q)ˣ) :
      ∑ v : (ZMod q)ˣ, ((c v : ℚ) : ℂ) * ((Real.log ‖1 - unitExp q (u * v)‖ : ℝ) : ℂ) = 0 := by
    exact_mod_cast galois_conjugation_sum_rat_log_norm_eq_zero hq c hsum u
  have h0 : ∑ u : (ZMod q)ˣ, ψ⁻¹ (u : ZMod q) *
      (∑ v : (ZMod q)ˣ, ((c v : ℚ) : ℂ) *
        ((Real.log ‖1 - unitExp q (u * v)‖ : ℝ) : ℂ)) = 0 := by
    simp_rw [hgal, mul_zero, Finset.sum_const_zero]
  rw [← h0, Finset.sum_mul]; simp_rw [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  refine (Fintype.sum_equiv (Equiv.mulRight v) _ _ fun u ↦ ?_).symm
  simp only [Equiv.coe_mulRight]
  have hψ_mul : ψ⁻¹ ((u * v : (ZMod q)ˣ) : ZMod q) = ψ⁻¹ (u : ZMod q) * ψ⁻¹ (v : ZMod q) := by
    rw [Units.val_mul, map_mul]
  have hψ_inv : ψ (v : ZMod q) * ψ⁻¹ (v : ZMod q) = 1 := by
    rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply v.isUnit]
  calc ψ⁻¹ (u : ZMod q) * (((c v : ℚ) : ℂ) * ((Real.log ‖1 - unitExp q (u * v)‖ : ℝ) : ℂ))
      = ((c v : ℚ) : ℂ) * (ψ (v : ZMod q) * ψ⁻¹ (v : ZMod q)) *
          ψ⁻¹ (u : ZMod q) * ((Real.log ‖1 - unitExp q (u * v)‖ : ℝ) : ℂ) := by
        rw [hψ_inv]; ring
    _ = (((c v : ℚ) : ℂ) * ψ (v : ZMod q)) *
          (ψ⁻¹ ((u * v : (ZMod q)ˣ) : ZMod q) * ((Real.log ‖1 - unitExp q (u * v)‖ : ℝ) : ℂ)) := by
        rw [hψ_mul]; ring

private lemma char_sum_eq_zero_of_even_fn_of_odd_char {q : ℕ} [NeZero q]
    (c : (ZMod q)ˣ → ℚ) (heven : ∀ v : (ZMod q)ˣ, c (-v) = c v)
    {ψ : DirichletCharacter ℂ q} (hodd : ψ.Odd) :
    ∑ v : (ZMod q)ˣ, ((c v : ℚ) : ℂ) * ψ (v : ZMod q) = 0 := by
  have hneg : ∑ v : (ZMod q)ˣ, ((c v : ℚ) : ℂ) * ψ (v : ZMod q) =
      ∑ v : (ZMod q)ˣ, -(((c v : ℚ) : ℂ) * ψ (v : ZMod q)) := by
    refine Fintype.sum_equiv (Equiv.neg (ZMod q)ˣ) _ _ fun v ↦ ?_
    simp only [Equiv.neg_apply, heven v, Units.val_neg]
    have hψ_neg : ψ (-(v : ZMod q)) = -ψ (v : ZMod q) := by
      rw [← neg_one_mul, map_mul, hodd, neg_one_mul]
    rw [hψ_neg, mul_neg, neg_neg]
  rw [Finset.sum_neg_distrib] at hneg
  exact mul_left_cancel₀ two_ne_zero (by linear_combination hneg)

theorem totient_mul_eq_sum_of_even_char_sum_ne_zero {q : ℕ} [NeZero q] (hq : 3 ≤ q)
    (c : (ZMod q)ˣ → ℚ) (heven : ∀ v : (ZMod q)ˣ, c (-v) = c v)
    (hsum : ∑ v : (ZMod q)ˣ, (c v : ℝ) * Real.log ‖1 - unitExp q v‖ = 0)
    (hchar : ∀ ψ : DirichletCharacter ℂ q, ψ.Even → ψ ≠ 1 →
      ∑ a : (ZMod q)ˣ, ψ⁻¹ (a : ZMod q) * ((Real.log ‖1 - unitExp q a‖ : ℝ) : ℂ) ≠ 0)
    (u : (ZMod q)ˣ) :
    (q.totient : ℚ) * c u = ∑ v : (ZMod q)ˣ, c v := by
  have hne_exp : NeZero (Monoid.exponent (ZMod q)ˣ) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have henough : HasEnoughRootsOfUnity ℂ (Monoid.exponent (ZMod q)ˣ) :=
    ⟨⟨_, Complex.isPrimitiveRoot_exp _ NeZero.out⟩, rootsOfUnity.isCyclic ℂ _⟩
  have hψ_vanish (ψ : DirichletCharacter ℂ q) (hψ1 : ψ ≠ 1) :
      ∑ v : (ZMod q)ˣ, ((c v : ℚ) : ℂ) * ψ (v : ZMod q) = 0 := by
    rcases ψ.even_or_odd with hψ_ev | hψ_od
    · exact (mul_eq_zero.mp (char_sum_mul_log_norm_sum_eq_zero hq c hsum ψ)).resolve_right
        (hchar ψ hψ_ev hψ1)
    · exact char_sum_eq_zero_of_even_fn_of_odd_char c heven hψ_od
  have horth : ∑ ψ : DirichletCharacter ℂ q,
      ψ (u : ZMod q)⁻¹ * (∑ v : (ZMod q)ˣ, ((c v : ℚ) : ℂ) * ψ (v : ZMod q)) =
        ((q.totient : ℚ) * c u : ℚ) := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    have hinner (v : (ZMod q)ˣ) :
        ∑ ψ : DirichletCharacter ℂ q, ψ (u : ZMod q)⁻¹ * (((c v : ℚ) : ℂ) * ψ (v : ZMod q)) =
          if u = v then ((c u : ℚ) : ℂ) * (q.totient : ℂ) else 0 := by
      have hpull : ∑ ψ : DirichletCharacter ℂ q,
          ψ (u : ZMod q)⁻¹ * (((c v : ℚ) : ℂ) * ψ (v : ZMod q)) =
            ((c v : ℚ) : ℂ) * ∑ ψ : DirichletCharacter ℂ q, ψ (u : ZMod q)⁻¹ * ψ (v : ZMod q) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ψ _ ↦ by ring
      rw [hpull, DirichletCharacter.sum_char_inv_mul_char_eq ℂ u.isUnit (v : ZMod q)]
      by_cases huv : u = v
      · subst huv; simp
      · have hval_ne : (u : ZMod q) ≠ (v : ZMod q) := fun h ↦ huv (Units.ext h)
        simp [huv, hval_ne]
    simp_rw [hinner]; simp [mul_comm]
  have hsingle : ∑ ψ : DirichletCharacter ℂ q,
      ψ (u : ZMod q)⁻¹ * (∑ v : (ZMod q)ˣ, ((c v : ℚ) : ℂ) * ψ (v : ZMod q)) =
        ∑ v : (ZMod q)ˣ, ((c v : ℚ) : ℂ) := by
    rw [Finset.sum_eq_single (1 : DirichletCharacter ℂ q)]
    · have hu_inv : IsUnit ((u : ZMod q)⁻¹) := by rw [ZMod.inv_coe_unit]; exact u⁻¹.isUnit
      rw [MulChar.one_apply hu_inv, one_mul]
      refine Finset.sum_congr rfl fun v _ ↦ by rw [MulChar.one_apply v.isUnit, mul_one]
    · intro ψ _ hψ1; rw [hψ_vanish ψ hψ1, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have heq_c : (((q.totient : ℚ) * c u : ℚ) : ℂ) = ((∑ v : (ZMod q)ˣ, c v : ℚ) : ℂ) := by
    rw [← horth, hsingle]; push_cast; rfl
  exact_mod_cast heq_c

theorem sum_log_norm_ne_zero_of_even_isPrimitive {f : ℕ} [NeZero f]
    {ψ₀ : DirichletCharacter ℂ f} (hprim : ψ₀.IsPrimitive) (heven : ψ₀.Even) (hne : ψ₀ ≠ 1) :
    ∑ b : (ZMod f)ˣ, ψ₀⁻¹ (b : ZMod f) * ((Real.log ‖1 - unitExp f b‖ : ℝ) : ℂ) ≠ 0 := by
  have hformula :=
    DirichletCharacter.gaussSum_mul_LFunction_one_of_even_isPrimitive hprim heven hne
  have hinv_prim : ψ₀⁻¹.IsPrimitive := by
    rw [DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_inv]; exact hprim
  have hgauss_ne : gaussSum ψ₀⁻¹ ZMod.stdAddChar ≠ 0 := by
    rw [← norm_ne_zero_iff, DirichletCharacter.norm_gaussSum_eq_sqrt_of_isPrimitive hinv_prim]
    exact (Real.sqrt_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne f))).ne'
  have hL_ne : DirichletCharacter.LFunction ψ₀ 1 ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ₀ (Or.inl hne) (by simp)
  have hprod_ne := mul_ne_zero hgauss_ne hL_ne
  rw [hformula] at hprod_ne; exact neg_ne_zero.mp hprod_ne

private lemma sum_log_norm_primePow_even_ne_zero {p m : ℕ} [NeZero (p ^ m)] (hp : p.Prime)
    (hm : 1 ≤ m) {ψ : DirichletCharacter ℂ (p ^ m)} (hψ_even : ψ.Even) (hψ_ne : ψ ≠ 1) :
    ∑ a : (ZMod (p ^ m))ˣ,
        ψ⁻¹ (a : ZMod (p ^ m)) * ((Real.log ‖1 - unitExp (p ^ m) a‖ : ℝ) : ℂ) ≠ 0 := by
  obtain ⟨k, hkm, hcond⟩ := (Nat.dvd_prime_pow hp).mp ψ.conductor_dvd_level
  have hk1 : 1 ≤ k := by
    by_contra! hk0
    have hk_eq0 : k = 0 := by omega
    rw [hk_eq0, pow_zero] at hcond
    exact hψ_ne (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr hcond)
  set f : ℕ := ψ.conductor
  have : NeZero f := ⟨ψ.conductor_ne_zero⟩
  have hf_gt1 : 1 < f := by rw [hcond]; exact one_lt_pow₀ hp.one_lt (by omega)
  set r : ℕ := p ^ (m - k)
  have hr1 : 1 ≤ r := Nat.one_le_pow (m - k) p hp.pos
  have hfr : f * r = p ^ m := by rw [hcond, ← pow_add, Nat.add_sub_of_le hkm]
  have hψ0_prim : ψ.primitiveCharacter.IsPrimitive := ψ.primitiveCharacter_isPrimitive
  have hψ0_even : ψ.primitiveCharacter.Even := by
    rw [DirichletCharacter.Even]
    have hcop : IsCoprime (-1 : ℤ) (p ^ m : ℕ) := isCoprime_one_left.neg_left
    have heq := ψ.primitiveCharacter_apply_of_isCoprime hcop
    simp only [Int.cast_neg, Int.cast_one] at heq; exact heq.trans hψ_even
  have hψ0_ne : ψ.primitiveCharacter ≠ 1 := fun h0 ↦
    hψ_ne (by rw [← ψ.changeLevel_primitiveCharacter, h0, map_one])
  have hred : ∑ a : (ZMod (p ^ m))ˣ,
      ψ⁻¹ (a : ZMod (p ^ m)) * ((Real.log ‖1 - unitExp (p ^ m) a‖ : ℝ) : ℂ) =
        ∑ b : (ZMod f)ˣ,
          ψ.primitiveCharacter⁻¹ (b : ZMod f) * ((Real.log ‖1 - unitExp f b‖ : ℝ) : ℂ) := by
    rw [← sum_weighted_log_norm_one_sub_exp_mul_filter_coprime hf_gt1 hr1
      (fun z ↦ ψ.primitiveCharacter⁻¹ z)]
    let term (x : ℕ) : ℂ := ψ.primitiveCharacter⁻¹ (x : ZMod f) *
      ((Real.log ‖1 - Complex.exp (2 * Real.pi * Complex.I *
        (x : ℂ) / ((p ^ m : ℕ) : ℂ))‖ : ℝ) : ℂ)
    have hlhs : ∑ a : (ZMod (p ^ m))ˣ,
        ψ⁻¹ (a : ZMod (p ^ m)) * ((Real.log ‖1 - unitExp (p ^ m) a‖ : ℝ) : ℂ) =
          ∑ x ∈ (Finset.range (p ^ m)).filter (fun x ↦ x.Coprime (p ^ m)), term x := by
      rw [← sum_units_eq_range_filter_coprime term]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      dsimp only [term]; rw [unitExp_eq_div]; congr 1
      have hψ_a : ψ (a : ZMod (p ^ m)) =
          ψ.primitiveCharacter ((a : ZMod (p ^ m)).val : ZMod f) := by
        conv_lhs => rw [← ψ.changeLevel_primitiveCharacter]
        rw [DirichletCharacter.changeLevel_eq_cast_of_dvd _ ψ.conductor_dvd_level,
          ZMod.cast_eq_val]
      rw [MulChar.inv_apply_eq_inv', MulChar.inv_apply_eq_inv', hψ_a]
    rw [hlhs]
    have hfilter_eq : (Finset.range (p ^ m)).filter (fun x ↦ x.Coprime (p ^ m)) =
        (Finset.range (f * r)).filter (fun x ↦ x.Coprime f) := by
      ext x; rw [hfr, Finset.mem_filter, Finset.mem_filter]
      refine and_congr_right fun _ ↦ ?_
      rw [hcond, Nat.coprime_pow_right_iff (by omega : 0 < m),
        Nat.coprime_pow_right_iff (by omega : 0 < k)]
    rw [hfilter_eq]; refine Finset.sum_congr rfl fun x _ ↦ by dsimp only [term]; rw [hfr]
  rw [hred]; exact sum_log_norm_ne_zero_of_even_isPrimitive hψ0_prim hψ0_even hψ0_ne

private lemma sum_log_norm_primePow_eq_log {p m : ℕ} [NeZero (p ^ m)]
    (hp : p.Prime) (hm : 1 ≤ m) :
    ∑ a : (ZMod (p ^ m))ˣ, Real.log ‖1 - unitExp (p ^ m) a‖ = Real.log p := by
  have : Fact p.Prime := ⟨hp⟩
  have hpm_gt1 : 1 < p ^ m := one_lt_pow₀ hp.one_lt (by omega)
  have hpm_pos : 0 < p ^ m := by omega
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / ((p ^ m : ℕ) : ℂ))
  have hζ : IsPrimitiveRoot ζ (p ^ m) := Complex.isPrimitiveRoot_exp (p ^ m) hpm_pos.ne'
  have hunit_eq (u : (ZMod (p ^ m))ˣ) : unitExp (p ^ m) u = ζ ^ (u : ZMod (p ^ m)).val := by
    dsimp only [ζ]; rw [← Complex.exp_nat_mul, unitExp_eq_div]; congr 1; ring
  have hcyc_eval : (p : ℂ) = ∏ μ ∈ primitiveRoots (p ^ m) ℂ, (1 - μ) := by
    have h1 := congrArg (Polynomial.eval (1 : ℂ))
      (Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots hζ)
    have h2 : Polynomial.eval (1 : ℂ) (Polynomial.cyclotomic (p ^ m) ℂ) = (p : ℂ) := by
      rw [show m = (m - 1) + 1 by omega]
      exact Polynomial.eval_one_cyclotomic_prime_pow (m - 1)
    rw [h2, Polynomial.eval_prod] at h1
    simpa only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] using h1
  have hunit_prod : ∏ a : (ZMod (p ^ m))ˣ, (1 - unitExp (p ^ m) a) = (p : ℂ) := by
    rw [hcyc_eval]
    refine Finset.prod_nbij (unitExp (p ^ m)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro u _
      rw [mem_primitiveRoots hpm_pos, hunit_eq u]
      exact hζ.pow_of_coprime (u : ZMod (p ^ m)).val (ZMod.val_coe_unit_coprime u)
    · intro u₁ _ u₂ _ h
      rw [hunit_eq u₁, hunit_eq u₂] at h
      exact Units.ext (ZMod.val_injective (p ^ m)
        (hζ.injOn_pow (Finset.mem_coe.mpr (Finset.mem_range.mpr (ZMod.val_lt (u₁ : ZMod (p ^ m)))))
          (Finset.mem_coe.mpr (Finset.mem_range.mpr (ZMod.val_lt (u₂ : ZMod (p ^ m))))) h))
    · intro μ hμ
      have hμ_prim : IsPrimitiveRoot μ (p ^ m) := (mem_primitiveRoots hpm_pos).mp hμ
      obtain ⟨k, hk_lt, hk_eq⟩ := hζ.eq_pow_of_pow_eq_one hμ_prim.pow_eq_one
      have hk_cop : k.Coprime (p ^ m) :=
        (hζ.pow_iff_coprime hpm_pos k).mp (hk_eq.symm ▸ hμ_prim)
      let u : (ZMod (p ^ m))ˣ := ZMod.unitOfCoprime k hk_cop
      refine ⟨u, Finset.mem_univ u, ?_⟩
      rw [hunit_eq u, ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt hk_lt, hk_eq]
  have hnorm_prod := congrArg norm hunit_prod
  rw [norm_prod, Complex.norm_natCast] at hnorm_prod
  have hlog := congrArg Real.log hnorm_prod
  rwa [Real.log_prod (fun a _ ↦ (norm_one_sub_unitExp_pos hpm_gt1 a).ne')] at hlog

theorem linearIndependent_rat_cyclotomicLogVal1_of_isPrimePow {q : ℕ} (hq : 3 ≤ q)
    (hodd : Odd q) (hpp : IsPrimePow q) :
    LinearIndependent ℚ (fun a : cyclotomicLogIndices1 q ↦ cyclotomicLogVal q a.1) := by
  rcases (isPrimePow_nat_iff q).mp hpp with ⟨p, m, hp, hm, rfl⟩
  have : NeZero (p ^ m) := ⟨by omega⟩
  rw [Fintype.linearIndependent_iff]
  intro c₀ hc₀ a
  let c : (ZMod (p ^ m))ˣ → ℚ := fun u ↦ c₀ (unitToLogIndex1 hq hodd u)
  have hc_even (v : (ZMod (p ^ m))ˣ) : c (-v) = c v := by dsimp only [c]; rw [unitToLogIndex1_neg]
  have hc_sum : ∑ v : (ZMod (p ^ m))ˣ, (c v : ℝ) * Real.log ‖1 - unitExp (p ^ m) v‖ = 0 := by
    simp_rw [log_norm_one_sub_unitExp_eq_cyclotomicLogVal hq hodd, c]
    have h2 := sum_units_eq_two_mul_sum_cyclotomicLogIndices1 hq hodd
      (fun b ↦ (c₀ b : ℝ) * cyclotomicLogVal (p ^ m) b.1)
    rw [h2]
    have hc₀_r : ∑ b : cyclotomicLogIndices1 (p ^ m),
        (c₀ b : ℝ) * cyclotomicLogVal (p ^ m) b.1 = 0 := by simpa [Rat.smul_def] using hc₀
    rw [hc₀_r, mul_zero]
  have hconst := totient_mul_eq_sum_of_even_char_sum_ne_zero hq c hc_even hc_sum
    (fun ψ hψ_ev hψ_ne ↦ sum_log_norm_primePow_even_ne_zero hp hm hψ_ev hψ_ne)
  have h1_char := char_sum_mul_log_norm_sum_eq_zero hq c hc_sum (1 : DirichletCharacter ℂ (p ^ m))
  have h1_second : ∑ u : (ZMod (p ^ m))ˣ,
      (1 : DirichletCharacter ℂ (p ^ m))⁻¹ (u : ZMod (p ^ m)) *
        ((Real.log ‖1 - unitExp (p ^ m) u‖ : ℝ) : ℂ) = ((Real.log p : ℝ) : ℂ) := by
    rw [inv_one, ← sum_log_norm_primePow_eq_log hp hm]; push_cast
    exact Finset.sum_congr rfl fun u _ ↦ by rw [MulChar.one_apply u.isUnit, one_mul]
  have h1_first : ∑ v : (ZMod (p ^ m))ˣ, ((c v : ℚ) : ℂ) *
      (1 : DirichletCharacter ℂ (p ^ m)) (v : ZMod (p ^ m)) =
        ((∑ v : (ZMod (p ^ m))ˣ, c v : ℚ) : ℂ) := by
    push_cast; exact Finset.sum_congr rfl fun v _ ↦ by rw [MulChar.one_apply v.isUnit, mul_one]
  rw [h1_first, h1_second] at h1_char
  have hlog_p_ne : ((Real.log p : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
  have hsum_c_zero : ∑ v : (ZMod (p ^ m))ˣ, c v = 0 := by
    exact_mod_cast (mul_eq_zero.mp h1_char).resolve_right hlog_p_ne
  have htot_ne : ((p ^ m).totient : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (by omega)).ne'
  have hcu_zero : c (logIndex1ToUnit a) = 0 := by
    have h := hconst (logIndex1ToUnit a); rw [hsum_c_zero] at h
    exact (mul_eq_zero.mp h).resolve_left htot_ne
  dsimp only [c] at hcu_zero
  rwa [unitToLogIndex1_logIndex1ToUnit hq hodd a] at hcu_zero

/-- $\mathbb{Q}$-version of **Theorem 2.2, Part 1** (`\label{part 4}`, `main.tex:101`): for an odd
integer $q \ge 3$, the elements of $L_1$ are linearly independent over $\mathbb{Q}$ if and only if
$q$ is a prime power. -/
theorem linearIndependent_rat_cyclotomicLogVal1_iff_isPrimePow {q : ℕ} (hq : 3 ≤ q)
    (hodd : Odd q) :
    LinearIndependent ℚ (fun a : cyclotomicLogIndices1 q ↦ cyclotomicLogVal q a.1) ↔
      IsPrimePow q :=
  ⟨fun hli ↦ by_contra fun hnp ↦
      not_linearIndependent_rat_cyclotomicLogVal1_of_not_isPrimePow hq hodd hnp hli,
    linearIndependent_rat_cyclotomicLogVal1_of_isPrimePow hq hodd⟩

/-- **Theorem 2.2, Part 1** (`\label{part 4}`, `main.tex:101`): for an odd integer $q \ge 3$, the
elements of $L_1 = \{\log(2\sin(a\pi/q)) : 1 \le a \le (q-1)/2,\ \gcd(a, q) = 1\}$ and $\pi$ are
linearly independent over $\overline{\mathbb{Q}}$ if and only if $q$ is a prime power. -/
theorem theorem_2_2_part1 {q : ℕ} (hq : 3 ≤ q) (hodd : Odd q) :
    LinearIndependent (integralClosure ℚ ℂ) (cyclotomicLogFamily1 q) ↔ IsPrimePow q :=
  (linearIndependent_cyclotomicLogFamily1_iff_rat q).trans
    (linearIndependent_rat_cyclotomicLogVal1_iff_isPrimePow hq hodd)

end Theorem22Part1

end Papers.arxiv_2304_14141

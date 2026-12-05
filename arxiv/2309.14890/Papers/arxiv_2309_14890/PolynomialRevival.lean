module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Farmakis, Jing Kang, Peter J. Olver,
   Changzheng Qu, Zihan Yin, "New Revival Phenomena for Bidirectional Dispersive Hyperbolic
   Equations", arXiv:2309.14890, https://arxiv.org/abs/2309.14890, DOI:
   https://doi.org/10.1007/s00332-025-10136-9. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_14890.Defs
public import PaperLib.Analysis.Fourier.Summability.PeriodicDirichletJordan
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Integral-Polynomial Dispersive Revival and Multiplier Representations

This module develops the finite-period discrete Fourier multiplier decomposition on
$\mathbb{Z} / 2q\mathbb{Z}$ and establishes Theorem 2.4 for periodic evolution equations with
integral-polynomial dispersion relations, following `arXiv:2309.14890`
(`fkoqy.tex`).

## Main declarations

* `Papers.«arxiv-2309.14890».idftCoeff`, `Papers.«arxiv-2309.14890».sum_idftCoeff_mul_exp`,
  `Papers.«arxiv-2309.14890».expMultiplier`, `Papers.«arxiv-2309.14890».cosMultiplier`,
  `Papers.«arxiv-2309.14890».sinMultiplier`: inverse discrete Fourier transform on
  $\mathbb{Z} / 2q\mathbb{Z}$ and $2q$-periodicity of exponential, cosine, and sine multipliers
  for integral polynomials at rational times $t^* = \pi p / q$.
* `Papers.«arxiv-2309.14890».symmFourierPartialSum_mul_of_periodic`,
  `Papers.«arxiv-2309.14890».hasSymmFourierSum_periodicFourierCoeff`,
  `Papers.«arxiv-2309.14890».hasSymmFourierSum_mul_of_periodic`,
  `Papers.«arxiv-2309.14890».hasSymmFourierSum_mul_of_periodic_of_continuousAt`: general
  $2q$-periodic multiplier revival for periodic functions of bounded variation.
* `Papers.«arxiv-2309.14890».unidirectionalRevivalCoeff`,
  `Papers.«arxiv-2309.14890».fundamentalSolution_eq_dirichletComb`,
  `Papers.«arxiv-2309.14890».tendsto_fundamentalSolution_pairing`,
  `Papers.«arxiv-2309.14890».thm_olv1`, `Papers.«arxiv-2309.14890».thm_olv1_of_continuousAt`:
  Dirichlet-comb localization, distributional pairing, and unidirectional revival.

## Source correspondence

* Theorem 2.4 (`\label{thm-olv1}`, `fkoqy.tex:297-311`):
  `fundamentalSolution_eq_dirichletComb`, `tendsto_fundamentalSolution_pairing`, `thm_olv1`,
  `thm_olv1_of_continuousAt`.

## Source notes

See `Papers/arxiv-2309.14890/RevivalRepresentations.lean` for the $2q$-node counterexample at
$P(k) = k^3$, $p = 1$, $q = 2$ to the printed "$q$" delta count at `fkoqy.tex:306`. All
declarations are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2309_14890

noncomputable section

open Filter Topology MeasureTheory
open scoped Real

local instance instFactTwoPiPosPR : Fact (0 < 2 * Real.pi) :=
  ⟨Real.two_pi_pos⟩

private lemma tendsto_finset_sum' {ι β : Type*} [AddCommMonoid β] [TopologicalSpace β]
    [ContinuousAdd β] (s : Finset ι) {f : ι → ℕ → β} {l : ι → β}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun M : ℕ ↦ ∑ i ∈ s, f i M) atTop (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact tendsto_const_nhds
  | @insert a s ha ih =>
      have hfun : (fun M : ℕ ↦ ∑ i ∈ insert a s, f i M) =
          fun M : ℕ ↦ f a M + ∑ i ∈ s, f i M := by
        ext M
        exact Finset.sum_insert ha
      rw [hfun, Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### 1. Discrete $2q$-Periodic Multiplier Decomposition (IDFT on $\mathbb{Z} / 2q\mathbb{Z}$) -/

/-- Inverse discrete Fourier transform coefficient of a $2q$-periodic multiplier `m : ℤ → ℂ` at
node `j`. -/
def idftCoeff (q : ℕ) (m : ℤ → ℂ) (j : ℕ) : ℂ :=
  (1 / (2 * (q : ℂ))) *
    ∑ r ∈ Finset.range (2 * q),
      m (r : ℤ) * Complex.exp (Complex.I * (Real.pi : ℂ) * (j : ℂ) * (r : ℂ) / (q : ℂ))

theorem idftCoeff_def :
    idftCoeff = fun (q : ℕ) (m : ℤ → ℂ) (j : ℕ) ↦
      (1 / (2 * (q : ℂ))) *
        ∑ r ∈ Finset.range (2 * q),
          m (r : ℤ) * Complex.exp (Complex.I * (Real.pi : ℂ) * (j : ℂ) * (r : ℂ) / (q : ℂ)) := by
  rfl

@[simp]
theorem idftCoeff_apply (q : ℕ) (m : ℤ → ℂ) (j : ℕ) :
    idftCoeff q m j =
      (2 * (q : ℂ))⁻¹ *
        ∑ r ∈ Finset.range (2 * q),
          m (r : ℤ) * Complex.exp (Complex.I * (Real.pi : ℂ) * (j : ℂ) * (r : ℂ) / (q : ℂ)) := by
  rw [idftCoeff, one_div]

private lemma sum_exp_orthogonality {q : ℕ} (hq : 0 < q) (d : ℤ) :
    ∑ j ∈ Finset.range (2 * q),
        Complex.exp (Complex.I * (Real.pi : ℂ) * (j : ℂ) * (d : ℂ) / (q : ℂ)) =
      if (2 * (q : ℤ)) ∣ d then (2 * (q : ℂ)) else 0 := by
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  let ζ : ℂ := Complex.exp (Complex.I * (Real.pi : ℂ) * (d : ℂ) / (q : ℂ))
  have hpow (j : ℕ) :
      Complex.exp (Complex.I * (Real.pi : ℂ) * (j : ℂ) * (d : ℂ) / (q : ℂ)) = ζ ^ j := by
    dsimp only [ζ]
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  simp_rw [hpow]
  by_cases hd : (2 * (q : ℤ)) ∣ d
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hd h]
    rcases hd with ⟨n, rfl⟩
    have hζ : ζ = 1 := by
      dsimp only [ζ]
      have harg : Complex.I * (Real.pi : ℂ) * ((2 * (q : ℤ) * n : ℤ) : ℂ) / (q : ℂ) =
          (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        push_cast
        field_simp [hqC]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    simp [hζ]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hd]
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨n, hn⟩
      apply hd
      refine ⟨n, ?_⟩
      have hpiC : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
      have hmul : Complex.I * (Real.pi : ℂ) * (d : ℂ) =
          (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * (q : ℂ) := by
        calc
          Complex.I * (Real.pi : ℂ) * (d : ℂ)
              = (Complex.I * (Real.pi : ℂ) * (d : ℂ) / (q : ℂ)) * (q : ℂ) :=
                (div_mul_cancel₀ _ hqC).symm
          _ = (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * (q : ℂ) := by rw [hn]
      have hfactor : (Complex.I * (Real.pi : ℂ)) * (d : ℂ) =
          (Complex.I * (Real.pi : ℂ)) * ((2 * (q : ℤ) * n : ℤ) : ℂ) := by
        push_cast
        linear_combination hmul
      have hcast : (d : ℂ) = ((2 * (q : ℤ) * n : ℤ) : ℂ) :=
        mul_left_cancel₀ (mul_ne_zero Complex.I_ne_zero hpiC) hfactor
      exact_mod_cast hcast
    have hpow2q : ζ ^ (2 * q) = 1 := by
      dsimp only [ζ]
      rw [← Complex.exp_nat_mul]
      have harg : ((2 * q : ℕ) : ℂ) * (Complex.I * (Real.pi : ℂ) * (d : ℂ) / (q : ℂ)) =
          (d : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        push_cast
        field_simp [hqC]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    have hgeom := geom_sum_mul ζ (2 * q)
    rw [hpow2q, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne)

/-- Exact finite-Fourier inversion on $\mathbb{Z} / 2q\mathbb{Z}$ for any $2q$-periodic sequence
`m : ℤ → ℂ`. -/
theorem sum_idftCoeff_mul_exp {q : ℕ} (hq : 0 < q) {m : ℤ → ℂ}
    (hper : ∀ k : ℤ, m (k + 2 * (q : ℤ)) = m k) (k : ℤ) :
    ∑ j ∈ Finset.range (2 * q),
        idftCoeff q m j *
          Complex.exp (-Complex.I * (k : ℂ) * (Real.pi : ℂ) * (j : ℂ) / (q : ℂ)) =
      m k := by
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have h2qC : (2 * (q : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero hqC
  have hexpand :
      ∑ j ∈ Finset.range (2 * q),
          idftCoeff q m j *
            Complex.exp (-Complex.I * (k : ℂ) * (Real.pi : ℂ) * (j : ℂ) / (q : ℂ)) =
        (2 * (q : ℂ))⁻¹ *
          ∑ r ∈ Finset.range (2 * q),
            ∑ j ∈ Finset.range (2 * q),
              m (r : ℤ) *
                Complex.exp (Complex.I * (Real.pi : ℂ) * (j : ℂ) * (r : ℂ) / (q : ℂ)) *
                Complex.exp (-Complex.I * (k : ℂ) * (Real.pi : ℂ) * (j : ℂ) / (q : ℂ)) := by
    calc
      ∑ j ∈ Finset.range (2 * q),
          idftCoeff q m j *
            Complex.exp (-Complex.I * (k : ℂ) * (Real.pi : ℂ) * (j : ℂ) / (q : ℂ))
        = ∑ j ∈ Finset.range (2 * q),
            (2 * (q : ℂ))⁻¹ *
              ∑ r ∈ Finset.range (2 * q),
                m (r : ℤ) *
                  Complex.exp (Complex.I * (Real.pi : ℂ) * (j : ℂ) * (r : ℂ) / (q : ℂ)) *
                  Complex.exp (-Complex.I * (k : ℂ) * (Real.pi : ℂ) * (j : ℂ) / (q : ℂ)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [idftCoeff_apply, mul_assoc, Finset.sum_mul]
      _ = (2 * (q : ℂ))⁻¹ *
            ∑ j ∈ Finset.range (2 * q),
              ∑ r ∈ Finset.range (2 * q),
                m (r : ℤ) *
                  Complex.exp (Complex.I * (Real.pi : ℂ) * (j : ℂ) * (r : ℂ) / (q : ℂ)) *
                  Complex.exp (-Complex.I * (k : ℂ) * (Real.pi : ℂ) * (j : ℂ) / (q : ℂ)) := by
          rw [← Finset.mul_sum]
      _ = (2 * (q : ℂ))⁻¹ *
            ∑ r ∈ Finset.range (2 * q),
              ∑ j ∈ Finset.range (2 * q),
                m (r : ℤ) *
                  Complex.exp (Complex.I * (Real.pi : ℂ) * (j : ℂ) * (r : ℂ) / (q : ℂ)) *
                  Complex.exp (-Complex.I * (k : ℂ) * (Real.pi : ℂ) * (j : ℂ) / (q : ℂ)) := by
          rw [Finset.sum_comm]
  rw [hexpand]
  have hinner (r : ℕ) :
      ∑ j ∈ Finset.range (2 * q),
          m (r : ℤ) *
            Complex.exp (Complex.I * (Real.pi : ℂ) * (j : ℂ) * (r : ℂ) / (q : ℂ)) *
              Complex.exp (-Complex.I * (k : ℂ) * (Real.pi : ℂ) * (j : ℂ) / (q : ℂ)) =
        m (r : ℤ) * (if (2 * (q : ℤ)) ∣ ((r : ℤ) - k) then (2 * (q : ℂ)) else 0) := by
    rw [← sum_exp_orthogonality hq ((r : ℤ) - k), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [Finset.sum_congr rfl fun r _ ↦ hinner r]
  have h2q_pos : (0 : ℤ) < 2 * (q : ℤ) := by omega
  let r₀ : ℕ := (k % (2 * (q : ℤ))).toNat
  have hr₀_eq : (r₀ : ℤ) = k % (2 * (q : ℤ)) :=
    Int.toNat_of_nonneg (Int.emod_nonneg k h2q_pos.ne')
  have hr₀_lt : r₀ < 2 * q := by
    have hlt : k % (2 * (q : ℤ)) < 2 * (q : ℤ) := Int.emod_lt_of_pos k h2q_pos
    omega
  have hdvd_iff (r : ℕ) (hr : r < 2 * q) : (2 * (q : ℤ)) ∣ ((r : ℤ) - k) ↔ r = r₀ := by
    constructor
    · rintro ⟨t, ht⟩
      have hmod : (r : ℤ) % (2 * (q : ℤ)) = k % (2 * (q : ℤ)) := by
        have hr_eq : (r : ℤ) = k + (2 * (q : ℤ)) * t := by linarith
        rw [hr_eq, Int.add_mul_emod_self_left]
      rw [Int.emod_eq_of_lt (Int.natCast_nonneg r) (by omega)] at hmod
      omega
    · rintro rfl
      refine ⟨-(k / (2 * (q : ℤ))), ?_⟩
      have hdiv := Int.emod_add_mul_ediv k (2 * (q : ℤ))
      linarith [hr₀_eq]
  rw [Finset.sum_eq_single r₀]
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd ((hdvd_iff r₀ hr₀_lt).mpr rfl) h]
    have hcancel : (2 * (q : ℂ))⁻¹ * (m (r₀ : ℤ) * (2 * (q : ℂ))) = m (r₀ : ℤ) := by
      field_simp [h2qC]
    rw [hcancel]
    have hper' : Function.Periodic m (2 * (q : ℤ)) := hper
    have hk_eq : k = (r₀ : ℤ) + (k / (2 * (q : ℤ))) • (2 * (q : ℤ)) := by
      rw [hr₀_eq, smul_eq_mul, mul_comm (k / (2 * (q : ℤ)))]
      exact (Int.emod_add_mul_ediv k (2 * (q : ℤ))).symm
    conv_rhs => rw [hk_eq]
    exact (hper'.zsmul (k / (2 * (q : ℤ))) (r₀ : ℤ)).symm
  · intro r hr hne
    have hnot : ¬ (2 * (q : ℤ)) ∣ ((r : ℤ) - k) :=
      fun h ↦ hne ((hdvd_iff r (Finset.mem_range.mp hr)).mp h)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, mul_zero]
  · intro hnot
    exact absurd (Finset.mem_range.mpr hr₀_lt) hnot

/-- Exponential dispersive multiplier $e^{i P(k) \pi p / q}$. -/
def expMultiplier (P : Polynomial ℝ) (p : ℤ) (q : ℕ) (k : ℤ) : ℂ :=
  Complex.exp (Complex.I * ((P.eval (k : ℝ) : ℝ) : ℂ) *
    ((Real.pi * (p : ℝ) / (q : ℝ) : ℝ) : ℂ))

theorem expMultiplier_def :
    expMultiplier = fun (P : Polynomial ℝ) (p : ℤ) (q : ℕ) (k : ℤ) ↦
      Complex.exp (Complex.I * ((P.eval (k : ℝ) : ℝ) : ℂ) *
        ((Real.pi * (p : ℝ) / (q : ℝ) : ℝ) : ℂ)) := by
  rfl

@[simp]
theorem expMultiplier_apply (P : Polynomial ℝ) (p : ℤ) (q : ℕ) (k : ℤ) :
    expMultiplier P p q k =
      Complex.exp (Complex.I * ((P.eval (k : ℝ) : ℝ) : ℂ) *
        ((Real.pi * (p : ℝ) / (q : ℝ) : ℝ) : ℂ)) := by
  rfl

/-- Cosine dispersive multiplier $\cos(P(k) \pi p / q)$ coerced to $\mathbb{C}$. -/
def cosMultiplier (P : Polynomial ℝ) (p : ℤ) (q : ℕ) (k : ℤ) : ℂ :=
  (Real.cos (P.eval (k : ℝ) * (Real.pi * (p : ℝ) / (q : ℝ))) : ℂ)

theorem cosMultiplier_def :
    cosMultiplier = fun (P : Polynomial ℝ) (p : ℤ) (q : ℕ) (k : ℤ) ↦
      (Real.cos (P.eval (k : ℝ) * (Real.pi * (p : ℝ) / (q : ℝ))) : ℂ) := by
  rfl

@[simp]
theorem cosMultiplier_apply (P : Polynomial ℝ) (p : ℤ) (q : ℕ) (k : ℤ) :
    cosMultiplier P p q k =
      (Real.cos (P.eval (k : ℝ) * (Real.pi * (p : ℝ) / (q : ℝ))) : ℂ) := by
  rfl

/-- Sine dispersive multiplier $\sin(P(k) \pi p / q)$ coerced to $\mathbb{C}$. -/
def sinMultiplier (P : Polynomial ℝ) (p : ℤ) (q : ℕ) (k : ℤ) : ℂ :=
  (Real.sin (P.eval (k : ℝ) * (Real.pi * (p : ℝ) / (q : ℝ))) : ℂ)

theorem sinMultiplier_def :
    sinMultiplier = fun (P : Polynomial ℝ) (p : ℤ) (q : ℕ) (k : ℤ) ↦
      (Real.sin (P.eval (k : ℝ) * (Real.pi * (p : ℝ) / (q : ℝ))) : ℂ) := by
  rfl

@[simp]
theorem sinMultiplier_apply (P : Polynomial ℝ) (p : ℤ) (q : ℕ) (k : ℤ) :
    sinMultiplier P p q k =
      (Real.sin (P.eval (k : ℝ) * (Real.pi * (p : ℝ) / (q : ℝ))) : ℂ) := by
  rfl

private lemma integralPolynomial_phase_shift {P : Polynomial ℝ} (hP : IsIntegralPolynomial P)
    (p : ℤ) {q : ℕ} (hq : 0 < q) (k : ℤ) :
    ∃ n : ℤ, P.eval (((k + 2 * (q : ℤ) : ℤ) : ℝ)) * (Real.pi * (p : ℝ) / (q : ℝ)) =
      P.eval (k : ℝ) * (Real.pi * (p : ℝ) / (q : ℝ)) + (n : ℝ) * (2 * Real.pi) := by
  obtain ⟨m, hm⟩ := hP.exists_eval_add_two_mul_eq k q
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  refine ⟨m * p, ?_⟩
  have heval : P.eval (((k + 2 * (q : ℤ) : ℤ) : ℝ)) = P.eval (k : ℝ) + 2 * (q : ℝ) * (m : ℝ) := by
    linarith
  rw [heval]
  push_cast
  field_simp [hqR]

/-- For an integral polynomial $P$, `expMultiplier P p q` is $2q$-periodic in $k \in \mathbb{Z}$. -/
theorem expMultiplier_periodic {P : Polynomial ℝ} (hP : IsIntegralPolynomial P) (p : ℤ)
    {q : ℕ} (hq : 0 < q) (k : ℤ) :
    expMultiplier P p q (k + 2 * (q : ℤ)) = expMultiplier P p q k := by
  obtain ⟨n, hn⟩ := integralPolynomial_phase_shift hP p hq k
  rw [expMultiplier_apply, expMultiplier_apply]
  have harg :
      Complex.I * ((P.eval (((k + 2 * (q : ℤ) : ℤ) : ℝ)) : ℝ) : ℂ) *
          ((Real.pi * (p : ℝ) / (q : ℝ) : ℝ) : ℂ) =
        Complex.I * ((P.eval (k : ℝ) : ℝ) : ℂ) * ((Real.pi * (p : ℝ) / (q : ℝ) : ℝ) : ℂ) +
          (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    have hC : ((P.eval (((k + 2 * (q : ℤ) : ℤ) : ℝ)) * (Real.pi * (p : ℝ) / (q : ℝ)) : ℝ) : ℂ) =
        ((P.eval (k : ℝ) * (Real.pi * (p : ℝ) / (q : ℝ)) + (n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
      exact_mod_cast hn
    push_cast at hC ⊢
    linear_combination Complex.I * hC
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- For an integral polynomial $P$, `cosMultiplier P p q` is $2q$-periodic in $k \in \mathbb{Z}$. -/
theorem cosMultiplier_periodic {P : Polynomial ℝ} (hP : IsIntegralPolynomial P) (p : ℤ)
    {q : ℕ} (hq : 0 < q) (k : ℤ) :
    cosMultiplier P p q (k + 2 * (q : ℤ)) = cosMultiplier P p q k := by
  obtain ⟨n, hn⟩ := integralPolynomial_phase_shift hP p hq k
  rw [cosMultiplier_apply, cosMultiplier_apply, hn, Real.cos_add_int_mul_two_pi]

/-- For an integral polynomial $P$, `sinMultiplier P p q` is $2q$-periodic in $k \in \mathbb{Z}$. -/
theorem sinMultiplier_periodic {P : Polynomial ℝ} (hP : IsIntegralPolynomial P) (p : ℤ)
    {q : ℕ} (hq : 0 < q) (k : ℤ) :
    sinMultiplier P p q (k + 2 * (q : ℤ)) = sinMultiplier P p q k := by
  obtain ⟨n, hn⟩ := integralPolynomial_phase_shift hP p hq k
  rw [sinMultiplier_apply, sinMultiplier_apply, hn, Real.sin_add_int_mul_two_pi]

/-- Exact partial-sum factorization for any $2q$-periodic Fourier multiplier `m : ℤ → ℂ`. -/
theorem symmFourierPartialSum_mul_of_periodic {q : ℕ} (hq : 0 < q) {m : ℤ → ℂ}
    (hper : ∀ k : ℤ, m (k + 2 * (q : ℤ)) = m k) (c : ℤ → ℂ) (M : ℕ) (x : ℝ) :
    symmFourierPartialSum (fun k : ℤ ↦ c k * m k) M x =
      ∑ j ∈ Finset.range (2 * q),
        idftCoeff q m j * symmFourierPartialSum c M (x - Real.pi * (j : ℝ) / (q : ℝ)) := by
  simp_rw [symmFourierPartialSum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← sum_idftCoeff_mul_exp hq hper k, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hexp :
      Complex.exp (-Complex.I * (k : ℂ) * (Real.pi : ℂ) * (j : ℂ) / (q : ℂ)) *
          Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) =
        Complex.exp (Complex.I * (k : ℂ) * ((x - Real.pi * (j : ℝ) / (q : ℝ) : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  calc
    c k * (idftCoeff q m j *
        Complex.exp (-Complex.I * (k : ℂ) * (Real.pi : ℂ) * (j : ℂ) / (q : ℂ))) *
        Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))
      = idftCoeff q m j * (c k *
          (Complex.exp (-Complex.I * (k : ℂ) * (Real.pi : ℂ) * (j : ℂ) / (q : ℂ)) *
            Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)))) := by ring
    _ = idftCoeff q m j * (c k *
          Complex.exp (Complex.I * (k : ℂ) * ((x - Real.pi * (j : ℝ) / (q : ℝ) : ℝ) : ℂ))) := by
        rw [hexp]

/-- Dirichlet–Jordan pointwise convergence of symmetric $2\pi$-periodic Fourier partial sums to
`dirichletMidpoint f x`. -/
theorem hasSymmFourierSum_periodicFourierCoeff {f : ℝ → ℂ}
    (hper : Function.Periodic f (2 * Real.pi))
    (hbv : BoundedVariationOn f (Set.Icc 0 (2 * Real.pi))) (x : ℝ) :
    HasSymmFourierSum (periodicFourierCoeff f) x (dirichletMidpoint f x) := by
  rw [hasSymmFourierSum_iff]
  have hdj := AddCircle.tendsto_fourierPartialSum_periodic_of_boundedVariationOn
    Real.two_pi_pos hper hbv x
  have hmid : (2 : ℂ)⁻¹ • (Function.leftLim f x + Function.rightLim f x) =
      dirichletMidpoint f x := by
    rw [dirichletMidpoint_apply, smul_eq_mul, inv_mul_eq_div]
  rw [hmid] at hdj
  exact hdj.congr fun M ↦ (symmFourierPartialSum_periodicFourierCoeff_eq f M x).symm

/-- General $2q$-periodic multiplier revival for any $2\pi$-periodic function of bounded
variation. -/
theorem hasSymmFourierSum_mul_of_periodic {q : ℕ} (hq : 0 < q) {m : ℤ → ℂ}
    (hper_m : ∀ k : ℤ, m (k + 2 * (q : ℤ)) = m k) {f : ℝ → ℂ}
    (hper_f : Function.Periodic f (2 * Real.pi))
    (hbv : BoundedVariationOn f (Set.Icc 0 (2 * Real.pi))) (x : ℝ) :
    HasSymmFourierSum (fun k : ℤ ↦ periodicFourierCoeff f k * m k) x
      (∑ j ∈ Finset.range (2 * q),
        idftCoeff q m j * dirichletMidpoint f (x - Real.pi * (j : ℝ) / (q : ℝ))) := by
  rw [hasSymmFourierSum_iff]
  have htend :
      Tendsto
        (fun M : ℕ ↦
          ∑ j ∈ Finset.range (2 * q),
            idftCoeff q m j *
              symmFourierPartialSum (periodicFourierCoeff f) M
                (x - Real.pi * (j : ℝ) / (q : ℝ)))
        atTop
        (𝓝 (∑ j ∈ Finset.range (2 * q),
          idftCoeff q m j * dirichletMidpoint f (x - Real.pi * (j : ℝ) / (q : ℝ)))) :=
    tendsto_finset_sum' _ fun j _ ↦
      ((hasSymmFourierSum_iff _ _ _).mp
        (hasSymmFourierSum_periodicFourierCoeff hper_f hbv
          (x - Real.pi * (j : ℝ) / (q : ℝ)))).const_mul (idftCoeff q m j)
  exact htend.congr fun M ↦
    (symmFourierPartialSum_mul_of_periodic hq hper_m (periodicFourierCoeff f) M x).symm

/-- Continuity-point specialization of `hasSymmFourierSum_mul_of_periodic`. -/
theorem hasSymmFourierSum_mul_of_periodic_of_continuousAt {q : ℕ} (hq : 0 < q) {m : ℤ → ℂ}
    (hper_m : ∀ k : ℤ, m (k + 2 * (q : ℤ)) = m k) {f : ℝ → ℂ}
    (hper_f : Function.Periodic f (2 * Real.pi))
    (hbv : BoundedVariationOn f (Set.Icc 0 (2 * Real.pi))) {x : ℝ}
    (hcont : ∀ j < 2 * q, ContinuousAt f (x - Real.pi * (j : ℝ) / (q : ℝ))) :
    HasSymmFourierSum (fun k : ℤ ↦ periodicFourierCoeff f k * m k) x
      (∑ j ∈ Finset.range (2 * q),
        idftCoeff q m j * f (x - Real.pi * (j : ℝ) / (q : ℝ))) := by
  have h := hasSymmFourierSum_mul_of_periodic hq hper_m hper_f hbv x
  have hsum :
      ∑ j ∈ Finset.range (2 * q),
          idftCoeff q m j * dirichletMidpoint f (x - Real.pi * (j : ℝ) / (q : ℝ)) =
        ∑ j ∈ Finset.range (2 * q),
          idftCoeff q m j * f (x - Real.pi * (j : ℝ) / (q : ℝ)) :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [dirichletMidpoint_of_continuousAt (hcont j (Finset.mem_range.mp hj))]
  rwa [hsum] at h

/-! ### 2. Theorem 2.4 (`\label{thm-olv1}`) and Remark 2.5 -/

/-- Unidirectional revival weight $a_j(p/q)$ for an integral polynomial dispersion relation $P$. -/
def unidirectionalRevivalCoeff (P : Polynomial ℝ) (p : ℤ) (q : ℕ) (j : ℕ) : ℂ :=
  idftCoeff q (expMultiplier P p q) j

theorem unidirectionalRevivalCoeff_def :
    unidirectionalRevivalCoeff = fun (P : Polynomial ℝ) (p : ℤ) (q : ℕ) (j : ℕ) ↦
      idftCoeff q (expMultiplier P p q) j := by
  rfl

theorem unidirectionalRevivalCoeff_eq_idftCoeff (P : Polynomial ℝ) (p : ℤ) (q : ℕ) (j : ℕ) :
    unidirectionalRevivalCoeff P p q j = idftCoeff q (expMultiplier P p q) j := by
  rfl

@[simp]
theorem unidirectionalRevivalCoeff_apply (P : Polynomial ℝ) (p : ℤ) (q : ℕ) (j : ℕ) :
    unidirectionalRevivalCoeff P p q j =
      (2 * (q : ℂ))⁻¹ *
        ∑ r ∈ Finset.range (2 * q),
          Complex.exp (Complex.I * ((P.eval (r : ℝ) : ℝ) : ℂ) *
              ((Real.pi * (p : ℝ) / (q : ℝ) : ℝ) : ℂ)) *
            Complex.exp (Complex.I * (Real.pi : ℂ) * (j : ℂ) * (r : ℂ) / (q : ℂ)) := by
  simp [unidirectionalRevivalCoeff]

/-- Exact Dirichlet-comb localization of the truncated fundamental solution at rational time
$t^* = \pi p / q$ (`fkoqy.tex:303-305`). -/
theorem fundamentalSolution_eq_dirichletComb {P : Polynomial ℝ} (hP : IsIntegralPolynomial P)
    (p : ℤ) {q : ℕ} (hq : 0 < q) (M : ℕ) (x : ℝ) :
    (1 / (2 * Real.pi : ℂ)) *
        ∑ k ∈ Finset.Icc (-(M : ℤ)) M,
          Complex.exp (Complex.I *
            ((k : ℂ) * (x : ℂ) +
              ((P.eval (k : ℝ) : ℝ) : ℂ) * ((Real.pi * (p : ℝ) / (q : ℝ) : ℝ) : ℂ))) =
      (1 / (2 * Real.pi : ℂ)) *
        ∑ j ∈ Finset.range (2 * q),
          unidirectionalRevivalCoeff P p q j *
            AddCircle.circleDirichletKernel (T := 2 * Real.pi) M
              ((x - Real.pi * (j : ℝ) / (q : ℝ) : ℝ) : AddCircle (2 * Real.pi)) := by
  congr 1
  have hmain := symmFourierPartialSum_mul_of_periodic hq (expMultiplier_periodic hP p hq)
    (fun _ ↦ (1 : ℂ)) M x
  have hlhs :
      symmFourierPartialSum (fun k : ℤ ↦ (1 : ℂ) * expMultiplier P p q k) M x =
        ∑ k ∈ Finset.Icc (-(M : ℤ)) M,
          Complex.exp (Complex.I *
            ((k : ℂ) * (x : ℂ) +
              ((P.eval (k : ℝ) : ℝ) : ℂ) * ((Real.pi * (p : ℝ) / (q : ℝ) : ℝ) : ℂ))) := by
    rw [symmFourierPartialSum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [one_mul, expMultiplier_apply, ← Complex.exp_add]
    congr 1
    ring
  have hrhs :
      ∑ j ∈ Finset.range (2 * q),
          idftCoeff q (expMultiplier P p q) j *
            symmFourierPartialSum (fun _ ↦ (1 : ℂ)) M (x - Real.pi * (j : ℝ) / (q : ℝ)) =
        ∑ j ∈ Finset.range (2 * q),
          unidirectionalRevivalCoeff P p q j *
            AddCircle.circleDirichletKernel (T := 2 * Real.pi) M
              ((x - Real.pi * (j : ℝ) / (q : ℝ) : ℝ) : AddCircle (2 * Real.pi)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [unidirectionalRevivalCoeff_eq_idftCoeff, symmFourierPartialSum_apply,
      AddCircle.circleDirichletKernel_def]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [one_mul, fourier_two_pi_apply]
  rw [← hlhs, hmain, hrhs]

/-- Distributional pairing of the truncated fundamental solution against any $2\pi$-periodic
bounded-variation test function continuous at the rational nodes $\pi j / q$
(`fkoqy.tex:303-306`). -/
theorem tendsto_fundamentalSolution_pairing {P : Polynomial ℝ} (hP : IsIntegralPolynomial P)
    (p : ℤ) {q : ℕ} (hq : 0 < q) {φ : ℝ → ℂ} (hper : Function.Periodic φ (2 * Real.pi))
    (hbv : BoundedVariationOn φ (Set.Icc 0 (2 * Real.pi)))
    (hcont : ∀ j < 2 * q, ContinuousAt φ (Real.pi * (j : ℝ) / (q : ℝ))) :
    Tendsto
      (fun M : ℕ ↦
        ∫ x in (0 : ℝ)..(2 * Real.pi),
          ((1 / (2 * Real.pi : ℂ)) *
            ∑ k ∈ Finset.Icc (-(M : ℤ)) M,
              Complex.exp (Complex.I *
                ((k : ℂ) * (x : ℂ) +
                  ((P.eval (k : ℝ) : ℝ) : ℂ) * ((Real.pi * (p : ℝ) / (q : ℝ) : ℝ) : ℂ)))) *
            φ x)
      atTop
      (𝓝 (∑ j ∈ Finset.range (2 * q),
        unidirectionalRevivalCoeff P p q j * φ (Real.pi * (j : ℝ) / (q : ℝ)))) := by
  have hint_φ : IntervalIntegrable φ volume 0 (2 * Real.pi) :=
    hbv.intervalIntegrable (by rw [Set.uIcc_of_le Real.two_pi_pos.le])
  have hpair (M : ℕ) :
      (∫ x in (0 : ℝ)..(2 * Real.pi),
          ((1 / (2 * Real.pi : ℂ)) *
            ∑ k ∈ Finset.Icc (-(M : ℤ)) M,
              Complex.exp (Complex.I *
                ((k : ℂ) * (x : ℂ) +
                  ((P.eval (k : ℝ) : ℝ) : ℂ) * ((Real.pi * (p : ℝ) / (q : ℝ) : ℝ) : ℂ)))) *
            φ x) =
        ∑ j ∈ Finset.range (2 * q),
          unidirectionalRevivalCoeff P p q j *
            symmFourierPartialSum (periodicFourierCoeff φ) M (Real.pi * (j : ℝ) / (q : ℝ)) := by
    have hrew :
        (fun x : ℝ ↦
            ((1 / (2 * Real.pi : ℂ)) *
              ∑ k ∈ Finset.Icc (-(M : ℤ)) M,
                Complex.exp (Complex.I *
                  ((k : ℂ) * (x : ℂ) +
                    ((P.eval (k : ℝ) : ℝ) : ℂ) * ((Real.pi * (p : ℝ) / (q : ℝ) : ℝ) : ℂ)))) *
              φ x) =
          fun x : ℝ ↦
            ∑ j ∈ Finset.range (2 * q),
              unidirectionalRevivalCoeff P p q j *
                ((1 / (2 * Real.pi : ℂ)) *
                  (AddCircle.circleDirichletKernel (T := 2 * Real.pi) M
                    ((x - Real.pi * (j : ℝ) / (q : ℝ) : ℝ) : AddCircle (2 * Real.pi)) *
                      φ x)) := by
      ext x
      rw [fundamentalSolution_eq_dirichletComb hP p hq M x, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hrew, intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      congr 1
      have hD (x : ℝ) :
          AddCircle.circleDirichletKernel (T := 2 * Real.pi) M
              ((x - Real.pi * (j : ℝ) / (q : ℝ) : ℝ) : AddCircle (2 * Real.pi)) * φ x =
            ∑ k ∈ Finset.Icc (-(M : ℤ)) M,
              Complex.exp (-Complex.I * (k : ℂ) * ((Real.pi * (j : ℝ) / (q : ℝ) : ℝ) : ℂ)) *
                (φ x * Complex.exp (-Complex.I * ((-k : ℤ) : ℂ) * (x : ℂ))) := by
        rw [AddCircle.circleDirichletKernel_def, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [fourier_two_pi_apply]
        have hexp :
            Complex.exp (Complex.I * (k : ℂ) * ((x - Real.pi * (j : ℝ) / (q : ℝ) : ℝ) : ℂ)) =
              Complex.exp (-Complex.I * (k : ℂ) * ((Real.pi * (j : ℝ) / (q : ℝ) : ℝ) : ℂ)) *
                Complex.exp (-Complex.I * ((-k : ℤ) : ℂ) * (x : ℂ)) := by
          rw [← Complex.exp_add]
          congr 1
          push_cast
          ring
        rw [hexp]
        ring
      simp_rw [hD]
      rw [intervalIntegral.integral_finsetSum, Finset.mul_sum]
      · have hsymm :
            ∑ k ∈ Finset.Icc (-(M : ℤ)) M,
                (1 / (2 * Real.pi : ℂ)) *
                  ∫ x in (0 : ℝ)..(2 * Real.pi),
                    Complex.exp
                        (-Complex.I * (k : ℂ) * ((Real.pi * (j : ℝ) / (q : ℝ) : ℝ) : ℂ)) *
                      (φ x * Complex.exp (-Complex.I * ((-k : ℤ) : ℂ) * (x : ℂ))) =
              ∑ k ∈ Finset.Icc (-(M : ℤ)) M,
                periodicFourierCoeff φ (-k) *
                  Complex.exp (Complex.I * ((-k : ℤ) : ℂ) *
                    ((Real.pi * (j : ℝ) / (q : ℝ) : ℝ) : ℂ)) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [intervalIntegral.integral_const_mul, periodicFourierCoeff_eq_integral]
          have hexp :
              Complex.exp (-Complex.I * (k : ℂ) * ((Real.pi * (j : ℝ) / (q : ℝ) : ℝ) : ℂ)) =
                Complex.exp (Complex.I * ((-k : ℤ) : ℂ) *
                  ((Real.pi * (j : ℝ) / (q : ℝ) : ℝ) : ℂ)) := by
            congr 1
            push_cast
            ring
          rw [hexp]
          ring
        rw [hsymm, symmFourierPartialSum_apply]
        refine Finset.sum_bij (fun k _ ↦ -k) ?_ ?_ ?_ ?_
        · intro k hk
          rw [Finset.mem_Icc] at hk ⊢
          omega
        · intro k₁ _ k₂ _ h
          omega
        · intro l hl
          refine ⟨-l, ?_, neg_neg l⟩
          rw [Finset.mem_Icc] at hl ⊢
          omega
        · intro k _
          rfl
      · intro k _
        have hcont_k : Continuous fun x : ℝ ↦
            Complex.exp (-Complex.I * (k : ℂ) * ((Real.pi * (j : ℝ) / (q : ℝ) : ℝ) : ℂ)) *
              Complex.exp (-Complex.I * ((-k : ℤ) : ℂ) * (x : ℂ)) := by fun_prop
        have hrew_k :
            (fun x : ℝ ↦
                Complex.exp (-Complex.I * (k : ℂ) * ((Real.pi * (j : ℝ) / (q : ℝ) : ℝ) : ℂ)) *
                  (φ x * Complex.exp (-Complex.I * ((-k : ℤ) : ℂ) * (x : ℂ)))) =
              fun x : ℝ ↦
                φ x * (Complex.exp
                    (-Complex.I * (k : ℂ) * ((Real.pi * (j : ℝ) / (q : ℝ) : ℝ) : ℂ)) *
                  Complex.exp (-Complex.I * ((-k : ℤ) : ℂ) * (x : ℂ))) := by
          ext x; ring
        rw [hrew_k]
        exact hint_φ.mul_continuousOn hcont_k.continuousOn
    · intro j _
      have hcont_j : Continuous fun x : ℝ ↦
          AddCircle.circleDirichletKernel (T := 2 * Real.pi) M
            ((x - Real.pi * (j : ℝ) / (q : ℝ) : ℝ) : AddCircle (2 * Real.pi)) :=
        (AddCircle.continuous_circleDirichletKernel M).comp
          ((AddCircle.continuous_mk' (2 * Real.pi)).comp (by fun_prop))
      have hrew_j :
          (fun x : ℝ ↦
              unidirectionalRevivalCoeff P p q j *
                ((1 / (2 * Real.pi : ℂ)) *
                  (AddCircle.circleDirichletKernel (T := 2 * Real.pi) M
                    ((x - Real.pi * (j : ℝ) / (q : ℝ) : ℝ) : AddCircle (2 * Real.pi)) * φ x))) =
            fun x : ℝ ↦
              (unidirectionalRevivalCoeff P p q j * (1 / (2 * Real.pi : ℂ))) *
                (φ x * AddCircle.circleDirichletKernel (T := 2 * Real.pi) M
                  ((x - Real.pi * (j : ℝ) / (q : ℝ) : ℝ) : AddCircle (2 * Real.pi))) := by
        ext x; ring
      rw [hrew_j]
      exact (hint_φ.mul_continuousOn hcont_j.continuousOn).const_mul _
  simp_rw [hpair]
  refine tendsto_finset_sum' _ fun j hj ↦ ?_
  have ht := hasSymmFourierSum_periodicFourierCoeff hper hbv (Real.pi * (j : ℝ) / (q : ℝ))
  rw [hasSymmFourierSum_iff,
    dirichletMidpoint_of_continuousAt (hcont j (Finset.mem_range.mp hj))] at ht
  exact ht.const_mul (unidirectionalRevivalCoeff P p q j)

/-- Unidirectional dispersive revival for any integral-polynomial dispersion relation $P$ at
rational time $t^* = \pi p / q$. -/
theorem thm_olv1 {P : Polynomial ℝ} (hP : IsIntegralPolynomial P) (p : ℤ) {q : ℕ} (hq : 0 < q)
    {f : ℝ → ℂ} (hper : Function.Periodic f (2 * Real.pi))
    (hbv : BoundedVariationOn f (Set.Icc 0 (2 * Real.pi))) (x : ℝ) :
    HasSymmFourierSum
      (fun k : ℤ ↦
        periodicFourierCoeff f k *
          Complex.exp (Complex.I * ((P.eval (k : ℝ) : ℝ) : ℂ) *
            ((Real.pi * (p : ℝ) / (q : ℝ) : ℝ) : ℂ)))
      x
      (∑ j ∈ Finset.range (2 * q),
        unidirectionalRevivalCoeff P p q j *
          dirichletMidpoint f (x - Real.pi * (j : ℝ) / (q : ℝ))) := by
  simpa only [expMultiplier_apply, unidirectionalRevivalCoeff_eq_idftCoeff] using
    hasSymmFourierSum_mul_of_periodic hq (expMultiplier_periodic hP p hq) hper hbv x

/-- Continuity-point specialization of `thm_olv1`. -/
theorem thm_olv1_of_continuousAt {P : Polynomial ℝ} (hP : IsIntegralPolynomial P) (p : ℤ)
    {q : ℕ} (hq : 0 < q) {f : ℝ → ℂ} (hper : Function.Periodic f (2 * Real.pi))
    (hbv : BoundedVariationOn f (Set.Icc 0 (2 * Real.pi))) {x : ℝ}
    (hcont : ∀ j < 2 * q, ContinuousAt f (x - Real.pi * (j : ℝ) / (q : ℝ))) :
    HasSymmFourierSum
      (fun k : ℤ ↦
        periodicFourierCoeff f k *
          Complex.exp (Complex.I * ((P.eval (k : ℝ) : ℝ) : ℂ) *
            ((Real.pi * (p : ℝ) / (q : ℝ) : ℝ) : ℂ)))
      x
      (∑ j ∈ Finset.range (2 * q),
        unidirectionalRevivalCoeff P p q j * f (x - Real.pi * (j : ℝ) / (q : ℝ))) := by
  simpa only [expMultiplier_apply, unidirectionalRevivalCoeff_eq_idftCoeff] using
    hasSymmFourierSum_mul_of_periodic_of_continuousAt hq (expMultiplier_periodic hP p hq)
      hper hbv hcont

end

end Papers.arxiv_2309_14890

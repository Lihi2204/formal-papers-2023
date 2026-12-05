module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Ding, Takao Komatsu, "On a
   conjecture of Ram\'{\i}rez Alfons\'{\i}n and Ska{\l}ba III", arXiv:2311.03997v1,
   https://arxiv.org/abs/2311.03997v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Chebyshev
public import Papers.arxiv_2311_03997.MinorArcs

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ClassicalPNT
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.AbelSummation

/-!
# Major-Arc Evaluation for $\psi_{\ell,c,d}$

This module evaluates the shifted Farey major-arc integral in the Hardy--Littlewood circle-method
decomposition of $\psi_{\ell,c,d}$:

- Decomposition of the major-arc integral into the principal arc $q = 1$ around $\theta = 0$ and
  the non-principal remainder $\mathcal{R}$ over $2 \le q \le \lfloor Q \rfloor_+$
  (`integral_shiftedMajorArcUnion_eq_principal_add_remainder`).
- Abel summation for $\sum_{\ell c d < m \le \ell c d + g} (\Lambda(m) - 1)\,e(\theta m)$
  (`sum_Ioc_rho_mul_stdExp_eq`) combined with the classical de la Vall\'ee Poussin Prime Number
  Theorem (`Chebyshev.exists_abs_psi_sub_self_le_exp_sqrt_log`) to approximate $f(\theta)$ by the
  geometric sum $t(\theta) = \sum_{0 < n \le g} e(\theta n)$ (`norm_fSum_sub_tSum_le`).
- Evaluation of the principal major-arc integral $\int_{-Q/g}^{Q/g} f(\theta)\,h(-\theta)\,
  \mathrm{d}\theta = g / 2 + O_\ell\bigl((g / Q)(\log g)^2 + g Q^2 e^{-\kappa_1\sqrt{\log g}}
  \bigr)$ via the principal-arc tail bound (`integral_tSum_mul_hSum_neg_tail_le`) and Sylvester
  duality (`two_mul_card_rep_Ioc_zero_ellFrobenius`) (`integral_principalMajorArc_asymptotic`).
- Bounding the non-principal major-arc remainder $\|\mathcal{R}\| \le C_\ell d Q^3$ for
  $27 \le c < d$ and $1 \le Q < c^{1/3}$ (`norm_majorArcRemainder_le`), yielding the combined
  major-arc asymptotic (`integral_shiftedMajorArcUnion_asymptotic`).

## Main declarations

- `majorArcRemainder`: non-principal major-arc sum $\mathcal{R}$ over $2 \le q \le \lfloor Q
  \rfloor_+$.
- `integral_shiftedMajorArcUnion_eq_principal_add_remainder`: splitting $\int_{\mathfrak{M}(Q)}
  f(\alpha)\,h(-\alpha)\,\mathrm{d}\alpha$ into the principal arc and $\mathcal{R}$.
- `fTilde`, `fSum_eq_stdExp_mul_fTilde`: unshifted exponential sum $\widetilde{f}(\theta) =
  \sum_{\ell c d \le m \le g + \ell c d} \Lambda(m)\,e(\theta m)$.
- `rho`, `sum_Ioc_rho_mul_stdExp_eq`: Abel partial summation identity for $\rho(m) = \Lambda(m)
  - 1$.
- `norm_fSum_sub_tSum_le`: PNT-based approximation of $f(\theta)$ by $t(\theta)$.
- `integral_principalMajorArc_asymptotic`: asymptotic evaluation of the principal arc $q = 1$.
- `norm_majorArcRemainder_le`: upper bound $\|\mathcal{R}\| \le C_\ell d Q^3$.
- `integral_shiftedMajorArcUnion_asymptotic`: combined major-arc asymptotic formula.

## Source correspondence

- `main.tex`: `majorArcRemainder` and
  `integral_shiftedMajorArcUnion_eq_principal_add_remainder`.
- `main.tex`: `fTilde`, `rho`,
  `sum_Ioc_rho_mul_stdExp_eq`, and `norm_fSum_sub_tSum_le`.
- `main.tex`:
  `integral_principalMajorArc_asymptotic`.
- `main.tex`: `norm_majorArcRemainder_le`.
- `main.tex`:
  `integral_shiftedMajorArcUnion_asymptotic`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_03997

/-! ### Splitting the major-arc integral into principal and non-principal parts -/

/-- Non-principal major-arc remainder $\mathcal{R}$ summing over denominators
$2 \le q \le \lfloor Q \rfloor_+$ and reduced numerators $1 \le a \le q$. -/
noncomputable def majorArcRemainder (ℓ c d : ℕ) (Q : ℝ) : ℂ :=
  ∑ q ∈ Finset.Icc 2 ⌊Q⌋₊, ∑ a ∈ (Finset.Icc 1 q).filter (fun a ↦ Nat.Coprime a q),
    ∫ θ in (-Q / ((q : ℝ) * (ellFrobenius 0 c d : ℝ)))..
        (Q / ((q : ℝ) * (ellFrobenius 0 c d : ℝ))),
      fSum ℓ c d ((a : ℝ) / q + θ) * hSum c d (-(a : ℝ) / q - θ)

/-- Definitional equality for `majorArcRemainder`. -/
theorem majorArcRemainder_def (ℓ c d : ℕ) (Q : ℝ) :
    majorArcRemainder ℓ c d Q =
      ∑ q ∈ Finset.Icc 2 ⌊Q⌋₊, ∑ a ∈ (Finset.Icc 1 q).filter (fun a ↦ Nat.Coprime a q),
        ∫ θ in (-Q / ((q : ℝ) * (ellFrobenius 0 c d : ℝ)))..
            (Q / ((q : ℝ) * (ellFrobenius 0 c d : ℝ))),
          fSum ℓ c d ((a : ℝ) / q + θ) * hSum c d (-(a : ℝ) / q - θ) :=
  rfl

/-- Splitting the major-arc integral into the principal arc $q = 1$ around $\theta = 0$ and the
non-principal remainder $\mathcal{R}$. -/
theorem integral_shiftedMajorArcUnion_eq_principal_add_remainder {ℓ c d : ℕ} {Q : ℝ}
    (hc : 8 ≤ c) (hcd : c < d) (hQ : 1 ≤ Q) (hQc : Q < (c : ℝ) ^ (1 / 3 : ℝ)) :
    ∫ α in shiftedMajorArcUnion (ellFrobenius 0 c d) Q, fSum ℓ c d α * hSum c d (-α) =
      (∫ θ in (-Q / (ellFrobenius 0 c d : ℝ))..(Q / (ellFrobenius 0 c d : ℝ)),
        fSum ℓ c d θ * hSum c d (-θ)) + majorArcRemainder ℓ c d Q := by
  rw [integral_shiftedMajorArcUnion_eq_sum hc hcd hQ hQc, majorArcRemainder_def]
  have h1_le : 1 ≤ ⌊Q⌋₊ := Nat.floor_pos.mpr hQ
  have hIcc : Finset.Icc 1 ⌊Q⌋₊ = insert 1 (Finset.Icc 2 ⌊Q⌋₊) := by
    ext q
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot1 : (1 : ℕ) ∉ Finset.Icc 2 ⌊Q⌋₊ := by simp
  rw [hIcc, Finset.sum_insert hnot1]
  congr 1
  have hq1_set : (Finset.Icc 1 1).filter (fun a ↦ Nat.Coprime a 1) = {1} := by decide
  rw [hq1_set, Finset.sum_singleton]
  simp only [Nat.cast_one, one_mul, div_one]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hf : fSum ℓ c d (1 + θ) = fSum ℓ c d θ := by
    rw [add_comm]
    exact fSum_periodic ℓ c d θ
  have hh : hSum c d (-1 - θ) = hSum c d (-θ) := by
    rw [show (-1 - θ : ℝ) = (-θ - 1 : ℝ) by ring]
    exact (hSum_periodic c d (-θ - 1)).symm.trans (by ring_nf)
  rw [hf, hh]

/-! ### Unshifted exponential sum `fTilde`, Abel summation, and PNT approximation -/

/-- Unshifted von Mangoldt exponential sum $\widetilde{f}(\theta) =
\sum_{\ell c d \le m \le \ell c d + g} \Lambda(m)\,e(\theta m)$. -/
noncomputable def fTilde (ℓ c d : ℕ) (θ : ℝ) : ℂ :=
  ∑ m ∈ Finset.Icc (ℓ * c * d) (ℓ * c * d + ellFrobenius 0 c d),
    (ArithmeticFunction.vonMangoldt m : ℂ) * CircleMethod.stdExp (θ * (m : ℝ))

/-- Definitional equality for `fTilde`. -/
theorem fTilde_def (ℓ c d : ℕ) (θ : ℝ) :
    fTilde ℓ c d θ =
      ∑ m ∈ Finset.Icc (ℓ * c * d) (ℓ * c * d + ellFrobenius 0 c d),
        (ArithmeticFunction.vonMangoldt m : ℂ) * CircleMethod.stdExp (θ * (m : ℝ)) :=
  rfl

/-- Phase-shift identity $f(\theta) = e(-\theta \ell c d)\,\widetilde{f}(\theta)$. -/
theorem fSum_eq_stdExp_mul_fTilde (ℓ c d : ℕ) (θ : ℝ) :
    fSum ℓ c d θ = CircleMethod.stdExp (-θ * ((ℓ * c * d : ℕ) : ℝ)) * fTilde ℓ c d θ := by
  set M : ℕ := ℓ * c * d
  set g : ℕ := ellFrobenius 0 c d
  rw [fSum_def, fTilde_def, Finset.mul_sum]
  refine Finset.sum_nbij (fun n ↦ M + n) ?_ ?_ ?_ ?_
  · intro n hn
    rw [Finset.mem_Icc] at hn ⊢
    omega
  · intro n₁ _ n₂ _ h
    dsimp only at h
    omega
  · intro m hm
    rw [Finset.mem_coe, Finset.mem_Icc] at hm
    rw [Set.mem_image]
    exact ⟨m - M, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by omega⟩
  · intro n _
    rw [mul_left_comm, ← CircleMethod.stdExp_add]
    congr 2
    push_cast
    ring

/-- Centered von Mangoldt weight $\rho(m) = \Lambda(m) - 1$ for $m \ge 1$ (and $0$ at $m = 0$). -/
noncomputable def rho (m : ℕ) : ℝ :=
  if m = 0 then 0 else ArithmeticFunction.vonMangoldt m - 1

/-- Definitional equality for `rho`. -/
theorem rho_def (m : ℕ) :
    rho m = if m = 0 then 0 else ArithmeticFunction.vonMangoldt m - 1 :=
  rfl

/-- For every positive integer $m \ge 1$, $\rho(m) = \Lambda(m) - 1$. -/
theorem rho_of_one_le {m : ℕ} (hm : 1 ≤ m) :
    rho m = ArithmeticFunction.vonMangoldt m - 1 :=
  ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (by omega)

/-- Partial sum $\sum_{0 \le m \le t} \rho(m) = \psi(t) - \lfloor t \rfloor_+$. -/
theorem sum_Icc_rho_eq_psi_sub_floor (t : ℝ) :
    ∑ m ∈ Finset.Icc 0 ⌊t⌋₊, rho m = Chebyshev.psi t - (⌊t⌋₊ : ℝ) := by
  have h0_mem : 0 ∈ Finset.Icc 0 ⌊t⌋₊ := Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩
  have herase : (Finset.Icc 0 ⌊t⌋₊).erase 0 = Finset.Ioc 0 ⌊t⌋₊ := by
    ext m
    simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [← Finset.add_sum_erase _ _ h0_mem, herase, rho_def,
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), zero_add]
  have hcongr : ∑ m ∈ Finset.Ioc 0 ⌊t⌋₊, rho m =
      ∑ m ∈ Finset.Ioc 0 ⌊t⌋₊, (ArithmeticFunction.vonMangoldt m - 1) :=
    Finset.sum_congr rfl fun m hm ↦ rho_of_one_le (Finset.mem_Ioc.mp hm).1
  rw [hcongr, Finset.sum_sub_distrib, Chebyshev.psi, Finset.sum_const, Nat.card_Ioc, Nat.sub_zero,
    nsmul_eq_mul, mul_one]

/-- Partial sum at a natural-number endpoint $\sum_{0 \le m \le N} \rho(m) = \psi(N) - N$. -/
theorem sum_Icc_rho_nat_eq (N : ℕ) :
    ∑ m ∈ Finset.Icc 0 N, rho m = Chebyshev.psi (N : ℝ) - (N : ℝ) := by
  simpa [Nat.floor_natCast] using sum_Icc_rho_eq_psi_sub_floor (N : ℝ)

/-- Abel partial summation formula for $\sum_{M < m \le M + g} \rho(m)\,e(\theta m)$. -/
theorem sum_Ioc_rho_mul_stdExp_eq (M g : ℕ) (θ : ℝ) :
    ∑ m ∈ Finset.Ioc M (M + g), (rho m : ℂ) * CircleMethod.stdExp (θ * (m : ℝ)) =
      CircleMethod.stdExp (θ * ((M + g : ℕ) : ℝ)) *
          ((Chebyshev.psi ((M + g : ℕ) : ℝ) - ((M + g : ℕ) : ℝ) : ℝ) : ℂ) -
        CircleMethod.stdExp (θ * (M : ℝ)) *
          ((Chebyshev.psi (M : ℝ) - (M : ℝ) : ℝ) : ℂ) -
        2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
          ∫ t in (M : ℝ)..((M + g : ℕ) : ℝ),
            ((Chebyshev.psi t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * CircleMethod.stdExp (θ * t) := by
  let f : ℝ → ℂ := fun t ↦ CircleMethod.stdExp (θ * t)
  let c : ℕ → ℂ := fun m ↦ (rho m : ℂ)
  have hderiv : ∀ t : ℝ,
      HasDerivAt f ((θ : ℂ) * (2 * Real.pi * Complex.I * CircleMethod.stdExp (θ * t))) t := by
    intro t
    have h1 : HasDerivAt (fun u : ℝ ↦ θ * u) (θ * 1) t := (hasDerivAt_id t).const_mul θ
    have h2 := (CircleMethod.hasDerivAt_stdExp (θ * t)).scomp t h1
    simpa only [Function.comp_def, mul_one, Complex.real_smul] using h2
  have hf_diff : ∀ t ∈ Set.Icc (M : ℝ) ((M + g : ℕ) : ℝ), DifferentiableAt ℝ f t :=
    fun t _ ↦ (hderiv t).differentiableAt
  have hf_deriv_eq : deriv f =
      fun t : ℝ ↦ (θ : ℂ) * (2 * Real.pi * Complex.I * CircleMethod.stdExp (θ * t)) :=
    funext fun t ↦ (hderiv t).deriv
  have hf_int : MeasureTheory.IntegrableOn (deriv f) (Set.Icc (M : ℝ) ((M + g : ℕ) : ℝ)) := by
    rw [hf_deriv_eq]
    have hcont : Continuous
        (fun t : ℝ ↦ (θ : ℂ) * (2 * Real.pi * Complex.I * CircleMethod.stdExp (θ * t))) := by
      fun_prop
    exact hcont.integrableOn_Icc
  have habel := sum_mul_eq_sub_sub_integral_mul' c (Nat.le_add_right M g) hf_diff hf_int
  have hlhs : ∑ k ∈ Finset.Ioc M (M + g), f k * c k =
      ∑ m ∈ Finset.Ioc M (M + g), (rho m : ℂ) * CircleMethod.stdExp (θ * (m : ℝ)) :=
    Finset.sum_congr rfl fun m _ ↦ mul_comm _ _
  have hsum_top : ∑ k ∈ Finset.Icc 0 (M + g), c k =
      ((Chebyshev.psi ((M + g : ℕ) : ℝ) - ((M + g : ℕ) : ℝ) : ℝ) : ℂ) := by
    dsimp [c]
    rw [← Complex.ofReal_sum, sum_Icc_rho_nat_eq (M + g)]
  have hsum_bot : ∑ k ∈ Finset.Icc 0 M, c k =
      ((Chebyshev.psi (M : ℝ) - (M : ℝ) : ℝ) : ℂ) := by
    dsimp [c]
    rw [← Complex.ofReal_sum, sum_Icc_rho_nat_eq M]
  have hle : (M : ℝ) ≤ ((M + g : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right M g
  have hint_eq :
      ∫ t in Set.Ioc (M : ℝ) ((M + g : ℕ) : ℝ), deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k =
        2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
          ∫ t in (M : ℝ)..((M + g : ℕ) : ℝ),
            ((Chebyshev.psi t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * CircleMethod.stdExp (θ * t) := by
    rw [← intervalIntegral.integral_of_le hle, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [hf_deriv_eq]
    have hsum_t : ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k =
        ((Chebyshev.psi t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) := by
      dsimp [c]
      rw [← Complex.ofReal_sum, sum_Icc_rho_eq_psi_sub_floor]
    rw [hsum_t]
    dsimp only
    ring
  rw [hlhs, hsum_top, hsum_bot, hint_eq] at habel
  exact habel

private lemma norm_fSum_sub_tSum_eq_norm_sum_rho {ℓ c d : ℕ} (hc : 1 < c) (hcd : c < d)
    (hcop : Nat.Coprime c d) (θ : ℝ) :
    ‖fSum ℓ c d θ - tSum (ellFrobenius 0 c d) θ‖ =
      ‖∑ m ∈ Finset.Ioc (ℓ * c * d) (ℓ * c * d + ellFrobenius 0 c d),
        (rho m : ℂ) * CircleMethod.stdExp (θ * (m : ℝ))‖ := by
  set M : ℕ := ℓ * c * d
  set g : ℕ := ellFrobenius 0 c d
  have h1 : CircleMethod.stdExp (θ * (M : ℝ)) * fSum ℓ c d θ =
      ∑ m ∈ Finset.Ioc M (M + g),
        (ArithmeticFunction.vonMangoldt m : ℂ) * CircleMethod.stdExp (θ * (m : ℝ)) := by
    rw [fSum_eq_stdExp_mul_fTilde, ← mul_assoc, ← CircleMethod.stdExp_add,
      show θ * (M : ℝ) + -θ * (M : ℝ) = 0 by ring, CircleMethod.stdExp_zero, one_mul, fTilde_def]
    have hins : Finset.Icc M (M + g) = insert M (Finset.Ioc M (M + g)) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]
      omega
    have hnot : M ∉ Finset.Ioc M (M + g) := by simp
    rw [hins, Finset.sum_insert hnot, vonMangoldt_ell_mul_c_mul_d hc hcd hcop,
      Complex.ofReal_zero, zero_mul, zero_add]
  have h2 : CircleMethod.stdExp (θ * (M : ℝ)) * tSum g θ =
      ∑ m ∈ Finset.Ioc M (M + g), CircleMethod.stdExp (θ * (m : ℝ)) := by
    rw [tSum_def, Finset.mul_sum]
    refine Finset.sum_nbij (fun n ↦ M + n) ?_ ?_ ?_ ?_
    · intro n hn
      rw [Finset.mem_Ioc] at hn ⊢
      omega
    · intro n₁ _ n₂ _ h
      dsimp only at h
      omega
    · intro m hm
      rw [Finset.mem_coe, Finset.mem_Ioc] at hm
      rw [Set.mem_image]
      exact ⟨m - M, Finset.mem_coe.mpr (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩), by omega⟩
    · intro n _
      rw [← CircleMethod.stdExp_add]
      congr 1
      push_cast
      ring
  have hsub : CircleMethod.stdExp (θ * (M : ℝ)) * (fSum ℓ c d θ - tSum g θ) =
      ∑ m ∈ Finset.Ioc M (M + g), (rho m : ℂ) * CircleMethod.stdExp (θ * (m : ℝ)) := by
    rw [mul_sub, h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [rho_of_one_le (by have := (Finset.mem_Ioc.mp hm).1; omega), Complex.ofReal_sub,
      Complex.ofReal_one]
    ring
  calc
    ‖fSum ℓ c d θ - tSum g θ‖
        = ‖CircleMethod.stdExp (θ * (M : ℝ)) * (fSum ℓ c d θ - tSum g θ)‖ := by
          rw [norm_mul, CircleMethod.norm_stdExp, one_mul]
    _ = ‖∑ m ∈ Finset.Ioc M (M + g), (rho m : ℂ) * CircleMethod.stdExp (θ * (m : ℝ))‖ := by
          rw [hsub]

private lemma intervalIntegrable_abs_psi_sub_floor (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ |Chebyshev.psi t - (⌊t⌋₊ : ℝ)|) MeasureTheory.volume a b := by
  have hfl_mono : Monotone (fun t : ℝ ↦ (⌊t⌋₊ : ℝ)) :=
    Nat.mono_cast.comp Nat.floor_mono
  exact (Chebyshev.psi_mono.intervalIntegrable.sub hfl_mono.intervalIntegrable).abs

private lemma abs_psi_sub_floor_le_of_two_le {c₁ C₁ c₁' t : ℝ} (hC₁ : 0 < C₁)
    (hc₁' : 0 < c₁') (hc₁'_le : c₁' ≤ c₁) (hc₁'_half : c₁' ≤ 1 / 2)
    (hpsi : ∀ x : ℝ, 2 ≤ x →
      |Chebyshev.psi x - x| ≤ C₁ * x * Real.exp (-c₁ * Real.sqrt (Real.log x)))
    (ht : 2 ≤ t) :
    |Chebyshev.psi t - (⌊t⌋₊ : ℝ)| ≤ (C₁ + 1) * t * Real.exp (-c₁' * Real.sqrt (Real.log t)) := by
  have ht_pos : 0 < t := by linarith
  have hhalf_le_log2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)
    rw [Real.log_inv] at h
    linarith
  have hfl_abs : |t - (⌊t⌋₊ : ℝ)| ≤ 1 := by
    rw [abs_le]
    exact ⟨by linarith [Nat.floor_le ht_pos.le], by linarith [Nat.sub_one_lt_floor t]⟩
  have htri : |Chebyshev.psi t - (⌊t⌋₊ : ℝ)| ≤ |Chebyshev.psi t - t| + |t - (⌊t⌋₊ : ℝ)| := by
    simpa [sub_add_sub_cancel] using abs_add_le (Chebyshev.psi t - t) (t - (⌊t⌋₊ : ℝ))
  have hexp_cmp : Real.exp (-c₁ * Real.sqrt (Real.log t)) ≤
      Real.exp (-c₁' * Real.sqrt (Real.log t)) :=
    Real.exp_le_exp.mpr (by nlinarith [Real.sqrt_nonneg (Real.log t)])
  have h1_le : (1 : ℝ) ≤ t * Real.exp (-c₁' * Real.sqrt (Real.log t)) := by
    have hlogt : (1 / 2 : ℝ) ≤ Real.log t :=
      hhalf_le_log2.trans (Real.log_le_log two_pos ht)
    have hprod_le : c₁' * Real.sqrt (Real.log t) ≤ Real.log t := by
      rcases le_or_gt (Real.log t) 1 with hle1 | hgt1
      · have hsq1 : Real.sqrt (Real.log t) ≤ 1 := Real.sqrt_le_one.mpr hle1
        nlinarith
      · have hsq_le : Real.sqrt (Real.log t) ≤ Real.log t := by
          have : Real.sqrt (Real.log t) ≤ Real.sqrt ((Real.log t) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith)
          rwa [Real.sqrt_sq (by linarith)] at this
        nlinarith [Real.sqrt_nonneg (Real.log t)]
    have hexp_le : Real.exp (c₁' * Real.sqrt (Real.log t)) ≤ t :=
      (Real.exp_le_exp.mpr hprod_le).trans_eq (Real.exp_log ht_pos)
    calc
      (1 : ℝ) = Real.exp (c₁' * Real.sqrt (Real.log t)) *
          Real.exp (-c₁' * Real.sqrt (Real.log t)) := by rw [← Real.exp_add]; simp
      _ ≤ t * Real.exp (-c₁' * Real.sqrt (Real.log t)) :=
          mul_le_mul_of_nonneg_right hexp_le (Real.exp_pos _).le
  have hC₁t_nn : 0 ≤ C₁ * t := mul_nonneg hC₁.le ht_pos.le
  calc
    |Chebyshev.psi t - (⌊t⌋₊ : ℝ)|
        ≤ C₁ * t * Real.exp (-c₁ * Real.sqrt (Real.log t)) + 1 := by linarith [hpsi t ht]
    _ ≤ C₁ * t * Real.exp (-c₁' * Real.sqrt (Real.log t)) +
          t * Real.exp (-c₁' * Real.sqrt (Real.log t)) :=
        add_le_add (mul_le_mul_of_nonneg_left hexp_cmp hC₁t_nn) h1_le
    _ = (C₁ + 1) * t * Real.exp (-c₁' * Real.sqrt (Real.log t)) := by ring

private lemma integral_abs_psi_sub_floor_bound {c₁ C₁ c₁' : ℝ} (hC₁ : 0 < C₁)
    (hc₁' : 0 < c₁') (hc₁'_le : c₁' ≤ c₁) (hc₁'_half : c₁' ≤ 1 / 2)
    (hpsi : ∀ x : ℝ, 2 ≤ x →
      |Chebyshev.psi x - x| ≤ C₁ * x * Real.exp (-c₁ * Real.sqrt (Real.log x)))
    {ℓ c d : ℕ} (hc : 3 ≤ c) (hcd : c < d) :
    let L : ℝ := 3 * ((ℓ : ℝ) + 1)
    let g : ℕ := ellFrobenius 0 c d
    let E : ℝ := Real.exp (-(c₁' / 2) * Real.sqrt (Real.log (g : ℝ)))
    |Chebyshev.psi ((ℓ * c * d + g : ℕ) : ℝ) - ((ℓ * c * d + g : ℕ) : ℝ)| ≤
        (C₁ + 1) * L * (g : ℝ) * E ∧
      |Chebyshev.psi ((ℓ * c * d : ℕ) : ℝ) - ((ℓ * c * d : ℕ) : ℝ)| ≤
        (C₁ + 1) * L * (g : ℝ) * E ∧
      ∫ t in ((ℓ * c * d : ℕ) : ℝ)..((ℓ * c * d + g : ℕ) : ℝ),
        |Chebyshev.psi t - (⌊t⌋₊ : ℝ)| ≤
        (Real.log 4 + 4 + (C₁ + 1) * L) * (g : ℝ) ^ 2 * E := by
  intro L g E
  have hg5 : 5 ≤ g := five_le_ellFrobenius_zero hc hcd
  have hg5R : (5 : ℝ) ≤ g := by exact_mod_cast hg5
  have hg_pos : (0 : ℝ) < g := by positivity
  have hL3 : 3 ≤ L := by dsimp [L]; nlinarith
  have hL_pos : 0 < L := by linarith
  have hlog_g_ge1 : 1 ≤ Real.log (g : ℝ) := by
    have hexp : Real.exp 1 ≤ (g : ℝ) := by linarith [Real.exp_one_lt_three]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hexp
  have hcd_le_3g : (c * d : ℕ) ≤ 3 * g := mul_le_three_mul_ellFrobenius_zero hc hcd
  have hMg_le : ((ℓ * c * d + g : ℕ) : ℝ) ≤ L * (g : ℝ) := by
    have hnat : ℓ * c * d + g ≤ 3 * (ℓ + 1) * g := by
      calc
        ℓ * c * d + g = ℓ * (c * d) + g := by ring
        _ ≤ ℓ * (3 * g) + g := by gcongr
        _ ≤ 3 * (ℓ + 1) * g := by nlinarith
    dsimp [L]
    exact_mod_cast hnat
  have hM_le : ((ℓ * c * d : ℕ) : ℝ) ≤ L * (g : ℝ) := by
    have : ((ℓ * c * d : ℕ) : ℝ) ≤ ((ℓ * c * d + g : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_add_right _ g
    exact this.trans hMg_le
  have hE_pos : 0 < E := Real.exp_pos _
  have hsqrt_g_ge2 : 2 ≤ Real.sqrt (g : ℝ) := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsqrt_g_le_g : Real.sqrt (g : ℝ) ≤ (g : ℝ) := by
    calc
      Real.sqrt (g : ℝ) ≤ Real.sqrt ((g : ℝ) * (g : ℝ)) := Real.sqrt_le_sqrt (by nlinarith)
      _ = (g : ℝ) := Real.sqrt_mul_self hg_pos.le
  have hexp_from_sqrt : ∀ t : ℝ, Real.sqrt (g : ℝ) ≤ t →
      Real.exp (-c₁' * Real.sqrt (Real.log t)) ≤ E := by
    intro t ht
    have hlog_sqrt : (1 / 2 : ℝ) * Real.log (g : ℝ) ≤ Real.log t := by
      have h1 : Real.log (Real.sqrt (g : ℝ)) ≤ Real.log t := Real.log_le_log (by linarith) ht
      rw [Real.sqrt_eq_rpow, Real.log_rpow hg_pos] at h1
      linarith
    have hlog4 : (1 / 4 : ℝ) * Real.log (g : ℝ) ≤ Real.log t := by linarith
    have hsqrt_cmp : (1 / 2 : ℝ) * Real.sqrt (Real.log (g : ℝ)) ≤ Real.sqrt (Real.log t) := by
      calc
        (1 / 2 : ℝ) * Real.sqrt (Real.log (g : ℝ))
            = Real.sqrt (1 / 4) * Real.sqrt (Real.log (g : ℝ)) := by
              rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        _ = Real.sqrt ((1 / 4 : ℝ) * Real.log (g : ℝ)) := (Real.sqrt_mul (by norm_num) _).symm
        _ ≤ Real.sqrt (Real.log t) := Real.sqrt_le_sqrt hlog4
    dsimp [E]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hg_le_sq_E : (g : ℝ) ≤ (g : ℝ) ^ 2 * E := by
    have hsq_le : Real.sqrt (Real.log (g : ℝ)) ≤ Real.log (g : ℝ) := by
      have : Real.sqrt (Real.log (g : ℝ)) ≤ Real.sqrt ((Real.log (g : ℝ)) ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith)
      rwa [Real.sqrt_sq (by linarith)] at this
    have hexp_le : Real.exp ((c₁' / 2) * Real.sqrt (Real.log (g : ℝ))) ≤ (g : ℝ) :=
      (Real.exp_le_exp.mpr (by nlinarith [Real.sqrt_nonneg (Real.log (g : ℝ))])).trans_eq
        (Real.exp_log hg_pos)
    calc
      (g : ℝ) = (g : ℝ) * (Real.exp ((c₁' / 2) * Real.sqrt (Real.log (g : ℝ))) * E) := by
        dsimp [E]
        rw [← Real.exp_add]
        simp
      _ ≤ (g : ℝ) * ((g : ℝ) * E) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexp_le hE_pos.le) hg_pos.le
      _ = (g : ℝ) ^ 2 * E := by ring
  have hbnd_top : |Chebyshev.psi ((ℓ * c * d + g : ℕ) : ℝ) - ((ℓ * c * d + g : ℕ) : ℝ)| ≤
      (C₁ + 1) * L * (g : ℝ) * E := by
    have hge : Real.sqrt (g : ℝ) ≤ ((ℓ * c * d + g : ℕ) : ℝ) :=
      hsqrt_g_le_g.trans (by exact_mod_cast Nat.le_add_left g (ℓ * c * d))
    have h2 : (2 : ℝ) ≤ ((ℓ * c * d + g : ℕ) : ℝ) := hsqrt_g_ge2.trans hge
    calc
      |Chebyshev.psi ((ℓ * c * d + g : ℕ) : ℝ) - ((ℓ * c * d + g : ℕ) : ℝ)|
          = |Chebyshev.psi ((ℓ * c * d + g : ℕ) : ℝ) -
              (⌊((ℓ * c * d + g : ℕ) : ℝ)⌋₊ : ℝ)| := by rw [Nat.floor_natCast]
      _ ≤ (C₁ + 1) * ((ℓ * c * d + g : ℕ) : ℝ) *
            Real.exp (-c₁' * Real.sqrt (Real.log ((ℓ * c * d + g : ℕ) : ℝ))) :=
          abs_psi_sub_floor_le_of_two_le hC₁ hc₁' hc₁'_le hc₁'_half hpsi h2
      _ ≤ (C₁ + 1) * (L * (g : ℝ)) * E :=
          mul_le_mul (mul_le_mul_of_nonneg_left hMg_le (by positivity)) (hexp_from_sqrt _ hge)
            (Real.exp_pos _).le (by positivity)
      _ = (C₁ + 1) * L * (g : ℝ) * E := by ring
  have hcd_ge_g : g ≤ c * d := by
    dsimp [g]
    rw [ellFrobenius_zero_def]
    omega
  have hbnd_bot : |Chebyshev.psi ((ℓ * c * d : ℕ) : ℝ) - ((ℓ * c * d : ℕ) : ℝ)| ≤
      (C₁ + 1) * L * (g : ℝ) * E := by
    rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ_pos
    · simp only [zero_mul, Nat.cast_zero, Chebyshev.psi_zero, sub_self, abs_zero]
      positivity
    · have hM_ge_g : g ≤ ℓ * c * d := by
        calc
          g ≤ 1 * (c * d) := by simpa using hcd_ge_g
          _ ≤ ℓ * (c * d) := Nat.mul_le_mul_right (c * d) hℓ_pos
          _ = ℓ * c * d := by ring
      have hge : Real.sqrt (g : ℝ) ≤ ((ℓ * c * d : ℕ) : ℝ) :=
        hsqrt_g_le_g.trans (by exact_mod_cast hM_ge_g)
      have h2 : (2 : ℝ) ≤ ((ℓ * c * d : ℕ) : ℝ) := hsqrt_g_ge2.trans hge
      calc
        |Chebyshev.psi ((ℓ * c * d : ℕ) : ℝ) - ((ℓ * c * d : ℕ) : ℝ)|
            = |Chebyshev.psi ((ℓ * c * d : ℕ) : ℝ) - (⌊((ℓ * c * d : ℕ) : ℝ)⌋₊ : ℝ)| := by
              rw [Nat.floor_natCast]
        _ ≤ (C₁ + 1) * ((ℓ * c * d : ℕ) : ℝ) *
              Real.exp (-c₁' * Real.sqrt (Real.log ((ℓ * c * d : ℕ) : ℝ))) :=
            abs_psi_sub_floor_le_of_two_le hC₁ hc₁' hc₁'_le hc₁'_half hpsi h2
        _ ≤ (C₁ + 1) * (L * (g : ℝ)) * E :=
            mul_le_mul (mul_le_mul_of_nonneg_left hM_le (by positivity)) (hexp_from_sqrt _ hge)
              (Real.exp_pos _).le (by positivity)
        _ = (C₁ + 1) * L * (g : ℝ) * E := by ring
  refine ⟨hbnd_top, hbnd_bot, ?_⟩
  have hle_Mg : ((ℓ * c * d : ℕ) : ℝ) ≤ ((ℓ * c * d + g : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_add_right _ g
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ_pos
  · simp only [zero_mul, zero_add, Nat.cast_zero]
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_abs_psi_sub_floor 0 (Real.sqrt (g : ℝ)))
      (intervalIntegrable_abs_psi_sub_floor (Real.sqrt (g : ℝ)) (g : ℝ))
    rw [← hadj]
    have hpart1 : ∫ t in (0 : ℝ)..Real.sqrt (g : ℝ), |Chebyshev.psi t - (⌊t⌋₊ : ℝ)| ≤
        (Real.log 4 + 4) * (g : ℝ) ^ 2 * E := by
      have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      calc
        ∫ t in (0 : ℝ)..Real.sqrt (g : ℝ), |Chebyshev.psi t - (⌊t⌋₊ : ℝ)|
            ≤ ∫ _ in (0 : ℝ)..Real.sqrt (g : ℝ), (Real.log 4 + 4) * Real.sqrt (g : ℝ) := by
              refine intervalIntegral.integral_mono_on (Real.sqrt_nonneg _)
                (intervalIntegrable_abs_psi_sub_floor 0 (Real.sqrt (g : ℝ)))
                intervalIntegrable_const fun t ht ↦ ?_
              rw [Set.mem_Icc] at ht
              have hpsi_t : Chebyshev.psi t ≤ (Real.log 4 + 4) * Real.sqrt (g : ℝ) :=
                (Chebyshev.psi_le_const_mul_self ht.1).trans
                  (mul_le_mul_of_nonneg_left ht.2 (by linarith))
              have hfl_t : (⌊t⌋₊ : ℝ) ≤ (Real.log 4 + 4) * Real.sqrt (g : ℝ) := by
                have h1 : (⌊t⌋₊ : ℝ) ≤ Real.sqrt (g : ℝ) := (Nat.floor_le ht.1).trans ht.2
                nlinarith [Real.sqrt_nonneg (g : ℝ)]
              rw [abs_le]
              exact ⟨by linarith [Chebyshev.psi_nonneg t],
                by linarith [Nat.cast_nonneg (α := ℝ) ⌊t⌋₊]⟩
        _ = (Real.log 4 + 4) * (Real.sqrt (g : ℝ) * Real.sqrt (g : ℝ)) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]
            ring
        _ = (Real.log 4 + 4) * (g : ℝ) := by rw [Real.mul_self_sqrt hg_pos.le]
        _ ≤ (Real.log 4 + 4) * ((g : ℝ) ^ 2 * E) :=
            mul_le_mul_of_nonneg_left hg_le_sq_E (by linarith)
        _ = (Real.log 4 + 4) * (g : ℝ) ^ 2 * E := by ring
    have hpart2 : ∫ t in Real.sqrt (g : ℝ)..(g : ℝ), |Chebyshev.psi t - (⌊t⌋₊ : ℝ)| ≤
        (C₁ + 1) * (g : ℝ) ^ 2 * E := by
      calc
        ∫ t in Real.sqrt (g : ℝ)..(g : ℝ), |Chebyshev.psi t - (⌊t⌋₊ : ℝ)|
            ≤ ∫ _ in Real.sqrt (g : ℝ)..(g : ℝ), (C₁ + 1) * (g : ℝ) * E := by
              refine intervalIntegral.integral_mono_on hsqrt_g_le_g
                (intervalIntegrable_abs_psi_sub_floor (Real.sqrt (g : ℝ)) (g : ℝ))
                intervalIntegrable_const fun t ht ↦ ?_
              rw [Set.mem_Icc] at ht
              calc
                |Chebyshev.psi t - (⌊t⌋₊ : ℝ)|
                    ≤ (C₁ + 1) * t * Real.exp (-c₁' * Real.sqrt (Real.log t)) :=
                      abs_psi_sub_floor_le_of_two_le hC₁ hc₁' hc₁'_le hc₁'_half hpsi
                        (hsqrt_g_ge2.trans ht.1)
                _ ≤ (C₁ + 1) * (g : ℝ) * E :=
                    mul_le_mul (mul_le_mul_of_nonneg_left ht.2 (by positivity))
                      (hexp_from_sqrt t ht.1) (Real.exp_pos _).le (by positivity)
        _ = ((g : ℝ) - Real.sqrt (g : ℝ)) * ((C₁ + 1) * (g : ℝ) * E) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]
        _ ≤ (g : ℝ) * ((C₁ + 1) * (g : ℝ) * E) :=
            mul_le_mul_of_nonneg_right (by linarith [Real.sqrt_nonneg (g : ℝ)]) (by positivity)
        _ = (C₁ + 1) * (g : ℝ) ^ 2 * E := by ring
    have hL_ge1 : (C₁ + 1) * (g : ℝ) ^ 2 * E ≤ (C₁ + 1) * L * (g : ℝ) ^ 2 * E := by
      have : (C₁ + 1) * 1 ≤ (C₁ + 1) * L := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      nlinarith [sq_nonneg (g : ℝ)]
    linarith
  · have hM_ge_g : g ≤ ℓ * c * d := by
      calc
        g ≤ 1 * (c * d) := by simpa using hcd_ge_g
        _ ≤ ℓ * (c * d) := Nat.mul_le_mul_right (c * d) hℓ_pos
        _ = ℓ * c * d := by ring
    have hM_ge_sqrt : Real.sqrt (g : ℝ) ≤ ((ℓ * c * d : ℕ) : ℝ) :=
      hsqrt_g_le_g.trans (by exact_mod_cast hM_ge_g)
    have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    calc
      ∫ t in ((ℓ * c * d : ℕ) : ℝ)..((ℓ * c * d + g : ℕ) : ℝ),
          |Chebyshev.psi t - (⌊t⌋₊ : ℝ)|
          ≤ ∫ _ in ((ℓ * c * d : ℕ) : ℝ)..((ℓ * c * d + g : ℕ) : ℝ),
              (C₁ + 1) * (L * (g : ℝ)) * E := by
            refine intervalIntegral.integral_mono_on hle_Mg
              (intervalIntegrable_abs_psi_sub_floor _ _)
              intervalIntegrable_const fun t ht ↦ ?_
            rw [Set.mem_Icc] at ht
            have ht_sqrt : Real.sqrt (g : ℝ) ≤ t := hM_ge_sqrt.trans ht.1
            calc
              |Chebyshev.psi t - (⌊t⌋₊ : ℝ)|
                  ≤ (C₁ + 1) * t * Real.exp (-c₁' * Real.sqrt (Real.log t)) :=
                    abs_psi_sub_floor_le_of_two_le hC₁ hc₁' hc₁'_le hc₁'_half hpsi
                      (hsqrt_g_ge2.trans ht_sqrt)
              _ ≤ (C₁ + 1) * (L * (g : ℝ)) * E :=
                  mul_le_mul (mul_le_mul_of_nonneg_left (ht.2.trans hMg_le) (by positivity))
                    (hexp_from_sqrt t ht_sqrt) (Real.exp_pos _).le (by positivity)
      _ = (g : ℝ) * ((C₁ + 1) * (L * (g : ℝ)) * E) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          push_cast
          ring
      _ = (C₁ + 1) * L * (g : ℝ) ^ 2 * E := by ring
      _ ≤ (Real.log 4 + 4 + (C₁ + 1) * L) * (g : ℝ) ^ 2 * E := by
          nlinarith [sq_nonneg (g : ℝ)]

/-- PNT-based approximation of $f(\theta)$ by the geometric sum $t(\theta) = \sum_{0 < n \le g}
e(\theta n)$: there exist $\kappa_1 > 0$ and $C_\ell > 0$ such that
$\|f(\theta) - t(\theta)\| \le C_\ell g (1 + |\theta| g) e^{-\kappa_1 \sqrt{\log g}}$. -/
theorem norm_fSum_sub_tSum_le (ℓ : ℕ) :
    ∃ (κ₁ C : ℝ), 0 < κ₁ ∧ 0 < C ∧ ∀ {c d : ℕ} (θ : ℝ),
      3 ≤ c → c < d → Nat.Coprime c d →
        ‖fSum ℓ c d θ - tSum (ellFrobenius 0 c d) θ‖ ≤
          C * (ellFrobenius 0 c d : ℝ) * (1 + |θ| * (ellFrobenius 0 c d : ℝ)) *
            Real.exp (-κ₁ * Real.sqrt (Real.log (ellFrobenius 0 c d : ℝ))) := by
  obtain ⟨c₁, C₁, hc₁, hC₁, hpsi⟩ := Chebyshev.exists_abs_psi_sub_self_le_exp_sqrt_log
  let c₁' : ℝ := min c₁ (1 / 2)
  have hc₁'_pos : 0 < c₁' := lt_min hc₁ (by norm_num)
  have hc₁'_le_c₁ : c₁' ≤ c₁ := min_le_left _ _
  have hc₁'_le_half : c₁' ≤ 1 / 2 := min_le_right _ _
  let L : ℝ := 3 * ((ℓ : ℝ) + 1)
  have hL3 : 3 ≤ L := by dsimp [L]; nlinarith
  let K : ℝ := 2 * (C₁ + 1) * L + 2 * Real.pi * (Real.log 4 + 4 + (C₁ + 1) * L)
  have hK_pos : 0 < K := by
    have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    positivity
  refine ⟨c₁' / 2, K, half_pos hc₁'_pos, hK_pos, fun {c d} θ hc hcd hcop ↦ ?_⟩
  obtain ⟨hbnd_top, hbnd_bot, hint_raw⟩ :=
    integral_abs_psi_sub_floor_bound hC₁ hc₁'_pos hc₁'_le_c₁ hc₁'_le_half hpsi (ℓ := ℓ) hc hcd
  set M : ℕ := ℓ * c * d
  set g : ℕ := ellFrobenius 0 c d
  set E : ℝ := Real.exp (-(c₁' / 2) * Real.sqrt (Real.log (g : ℝ)))
  have hle_Mg : (M : ℝ) ≤ ((M + g : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right M g
  have hint_bnd :
      ‖∫ t in (M : ℝ)..((M + g : ℕ) : ℝ),
          ((Chebyshev.psi t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * CircleMethod.stdExp (θ * t)‖ ≤
        (Real.log 4 + 4 + (C₁ + 1) * L) * (g : ℝ) ^ 2 * E := by
    calc
      ‖∫ t in (M : ℝ)..((M + g : ℕ) : ℝ),
          ((Chebyshev.psi t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * CircleMethod.stdExp (θ * t)‖
          ≤ ∫ t in (M : ℝ)..((M + g : ℕ) : ℝ),
              ‖((Chebyshev.psi t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * CircleMethod.stdExp (θ * t)‖ :=
            intervalIntegral.norm_integral_le_integral_norm hle_Mg
      _ = ∫ t in (M : ℝ)..((M + g : ℕ) : ℝ), |Chebyshev.psi t - (⌊t⌋₊ : ℝ)| := by
          refine intervalIntegral.integral_congr fun t _ ↦ ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, CircleMethod.norm_stdExp, mul_one]
      _ ≤ (Real.log 4 + 4 + (C₁ + 1) * L) * (g : ℝ) ^ 2 * E := hint_raw
  rw [norm_fSum_sub_tSum_eq_norm_sum_rho (by omega) hcd hcop θ, sum_Ioc_rho_mul_stdExp_eq]
  set I_int : ℂ := ∫ t in (M : ℝ)..((M + g : ℕ) : ℝ),
    ((Chebyshev.psi t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * CircleMethod.stdExp (θ * t)
  set T1 : ℂ := CircleMethod.stdExp (θ * ((M + g : ℕ) : ℝ)) *
    ((Chebyshev.psi ((M + g : ℕ) : ℝ) - ((M + g : ℕ) : ℝ) : ℝ) : ℂ)
  set T2 : ℂ := CircleMethod.stdExp (θ * (M : ℝ)) *
    ((Chebyshev.psi (M : ℝ) - (M : ℝ) : ℝ) : ℂ)
  set T3 : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) * I_int
  have hT1 : ‖T1‖ ≤ (C₁ + 1) * L * (g : ℝ) * E := by
    dsimp [T1]
    rw [norm_mul, CircleMethod.norm_stdExp, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact hbnd_top
  have hT2 : ‖T2‖ ≤ (C₁ + 1) * L * (g : ℝ) * E := by
    dsimp [T2]
    rw [norm_mul, CircleMethod.norm_stdExp, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact hbnd_bot
  have hT3 : ‖T3‖ ≤ 2 * Real.pi * (Real.log 4 + 4 + (C₁ + 1) * L) *
      (|θ| * (g : ℝ) ^ 2) * E := by
    dsimp [T3]
    have hpref : ‖2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ)‖ = 2 * Real.pi * |θ| := by
      simp [Complex.norm_real, abs_of_pos Real.pi_pos]
    rw [norm_mul, hpref]
    calc
      2 * Real.pi * |θ| * ‖I_int‖
          ≤ 2 * Real.pi * |θ| * ((Real.log 4 + 4 + (C₁ + 1) * L) * (g : ℝ) ^ 2 * E) :=
            mul_le_mul_of_nonneg_left hint_bnd (by positivity)
      _ = 2 * Real.pi * (Real.log 4 + 4 + (C₁ + 1) * L) * (|θ| * (g : ℝ) ^ 2) * E := by ring
  have htri : ‖T1 - T2 - T3‖ ≤ ‖T1‖ + ‖T2‖ + ‖T3‖ :=
    (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
  have hg_nn : (0 : ℝ) ≤ (g : ℝ) := Nat.cast_nonneg g
  have hE_nn : 0 ≤ E := (Real.exp_pos _).le
  have hθg_nn : 0 ≤ |θ| * (g : ℝ) := mul_nonneg (abs_nonneg θ) hg_nn
  have h1_le_1th : (1 : ℝ) ≤ 1 + |θ| * (g : ℝ) := by linarith
  have hth_le_1th : |θ| * (g : ℝ) ≤ 1 + |θ| * (g : ℝ) := by linarith
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have htermA : 2 * (C₁ + 1) * L * (g : ℝ) * E ≤
      2 * (C₁ + 1) * L * (1 + |θ| * (g : ℝ)) * (g : ℝ) * E := by
    have : 0 ≤ 2 * (C₁ + 1) * L * (g : ℝ) * E := by positivity
    nlinarith
  have htermB : 2 * Real.pi * (Real.log 4 + 4 + (C₁ + 1) * L) * (|θ| * (g : ℝ)) * (g : ℝ) * E ≤
      2 * Real.pi * (Real.log 4 + 4 + (C₁ + 1) * L) * (1 + |θ| * (g : ℝ)) * (g : ℝ) * E := by
    have : 0 ≤ 2 * Real.pi * (Real.log 4 + 4 + (C₁ + 1) * L) * (g : ℝ) * E := by positivity
    nlinarith
  calc
    ‖T1 - T2 - T3‖ ≤ ‖T1‖ + ‖T2‖ + ‖T3‖ := htri
    _ ≤ 2 * (C₁ + 1) * L * (g : ℝ) * E +
          2 * Real.pi * (Real.log 4 + 4 + (C₁ + 1) * L) * (|θ| * (g : ℝ)) * (g : ℝ) * E := by
        linarith [show 2 * Real.pi * (Real.log 4 + 4 + (C₁ + 1) * L) * (|θ| * (g : ℝ) ^ 2) * E =
          2 * Real.pi * (Real.log 4 + 4 + (C₁ + 1) * L) * (|θ| * (g : ℝ)) * (g : ℝ) * E by ring]
    _ ≤ 2 * (C₁ + 1) * L * (1 + |θ| * (g : ℝ)) * (g : ℝ) * E +
          2 * Real.pi * (Real.log 4 + 4 + (C₁ + 1) * L) * (1 + |θ| * (g : ℝ)) * (g : ℝ) * E :=
        add_le_add htermA htermB
    _ = K * (g : ℝ) * (1 + |θ| * (g : ℝ)) * E := by
        dsimp [K]
        ring

/-! ### Principal major-arc integral (`q = 1`) -/

private lemma integral_tSum_mul_hSum_neg_eq_card {c d : ℕ} (hc : 1 < c) (hcd : c < d)
    (hcop : Nat.Coprime c d) :
    ∫ θ in (0 : ℝ)..1, tSum (ellFrobenius 0 c d) θ * hSum c d (-θ) =
      (((Finset.Ioc 0 (ellFrobenius 0 c d)).filter
        (fun n ↦ ∃ x₀ ≤ d, ∃ y₀ ≤ c, n = c * x₀ + d * y₀)).card : ℂ) := by
  set g : ℕ := ellFrobenius 0 c d
  have hprod : ∀ θ : ℝ, tSum g θ * hSum c d (-θ) =
      ∑ n ∈ Finset.Ioc 0 g, ∑ x ∈ Finset.Icc 0 d, ∑ y ∈ Finset.Icc 0 c,
        CircleMethod.stdExp (θ * (((n : ℤ) - ((c * x + d * y : ℕ) : ℤ) : ℤ) : ℝ)) := by
    intro θ
    rw [tSum_def, hSum_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← CircleMethod.stdExp_add]
    congr 1
    push_cast
    ring
  have hint_fn : ∀ (n x y : ℕ), IntervalIntegrable (fun θ : ℝ ↦
      CircleMethod.stdExp (θ * (((n : ℤ) - ((c * x + d * y : ℕ) : ℤ) : ℤ) : ℝ)))
      MeasureTheory.volume 0 1 := by
    intro n x y
    have hcont : Continuous (fun θ : ℝ ↦
        CircleMethod.stdExp (θ * (((n : ℤ) - ((c * x + d * y : ℕ) : ℤ) : ℤ) : ℝ))) := by
      fun_prop
    exact hcont.intervalIntegrable 0 1
  have hint_inner : ∀ (n x : ℕ), IntervalIntegrable (fun θ : ℝ ↦
      ∑ y ∈ Finset.Icc 0 c,
        CircleMethod.stdExp (θ * (((n : ℤ) - ((c * x + d * y : ℕ) : ℤ) : ℤ) : ℝ)))
      MeasureTheory.volume 0 1 := by
    intro n x
    have hcont : Continuous (fun θ : ℝ ↦ ∑ y ∈ Finset.Icc 0 c,
        CircleMethod.stdExp (θ * (((n : ℤ) - ((c * x + d * y : ℕ) : ℤ) : ℤ) : ℝ))) := by
      fun_prop
    exact hcont.intervalIntegrable 0 1
  have hint_mid : ∀ n : ℕ, IntervalIntegrable (fun θ : ℝ ↦
      ∑ x ∈ Finset.Icc 0 d, ∑ y ∈ Finset.Icc 0 c,
        CircleMethod.stdExp (θ * (((n : ℤ) - ((c * x + d * y : ℕ) : ℤ) : ℤ) : ℝ)))
      MeasureTheory.volume 0 1 := by
    intro n
    have hcont : Continuous (fun θ : ℝ ↦ ∑ x ∈ Finset.Icc 0 d, ∑ y ∈ Finset.Icc 0 c,
        CircleMethod.stdExp (θ * (((n : ℤ) - ((c * x + d * y : ℕ) : ℤ) : ℤ) : ℝ))) := by
      fun_prop
    exact hcont.intervalIntegrable 0 1
  have horth : ∀ k : ℤ,
      ∫ θ in (0 : ℝ)..1, CircleMethod.stdExp (θ * (k : ℝ)) = if k = 0 then 1 else 0 := by
    intro k
    by_cases hk : k = 0
    · subst hk; simp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]
      set Ck : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)
      have hkC : Ck ≠ 0 := mul_ne_zero
        (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero) (Int.cast_ne_zero.mpr hk)
      let F : ℝ → ℂ := fun θ ↦ CircleMethod.stdExp (θ * (k : ℝ)) / Ck
      have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt F (CircleMethod.stdExp (θ * (k : ℝ))) θ := by
        intro θ _
        have h1 : HasDerivAt (fun u : ℝ ↦ u * (k : ℝ)) (1 * (k : ℝ)) θ :=
          (hasDerivAt_id θ).mul_const (k : ℝ)
        have h3 := ((CircleMethod.hasDerivAt_stdExp (θ * (k : ℝ))).scomp θ h1).div_const Ck
        have hd_eq : ((1 * (k : ℝ)) •
            (2 * (Real.pi : ℂ) * Complex.I * CircleMethod.stdExp (θ * (k : ℝ)))) / Ck =
            CircleMethod.stdExp (θ * (k : ℝ)) := by
          rw [Complex.real_smul]; dsimp [Ck]; push_cast; field_simp [hkC]
        simpa only [Function.comp_def, hd_eq] using h3
      have hcont : Continuous fun θ : ℝ ↦ CircleMethod.stdExp (θ * (k : ℝ)) := by fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
      dsimp [F]
      rw [one_mul, zero_mul, CircleMethod.stdExp_intCast, CircleMethod.stdExp_zero, sub_self]
  simp_rw [hprod]
  rw [intervalIntegral.integral_finsetSum fun n _ ↦ hint_mid n]
  have hswap : ∀ n ∈ Finset.Ioc 0 g,
      ∫ θ in (0 : ℝ)..1,
        ∑ x ∈ Finset.Icc 0 d, ∑ y ∈ Finset.Icc 0 c,
          CircleMethod.stdExp (θ * (((n : ℤ) - ((c * x + d * y : ℕ) : ℤ) : ℤ) : ℝ)) =
      ∑ x ∈ Finset.Icc 0 d, ∑ y ∈ Finset.Icc 0 c,
        if n = c * x + d * y then (1 : ℂ) else 0 := by
    intro n _
    rw [intervalIntegral.integral_finsetSum fun x _ ↦ hint_inner n x]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum fun y _ ↦ hint_fn n x y]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [horth]
    split_ifs with h1 h2
    · rfl
    · exfalso; exact h2 (by omega)
    · exfalso; exact h1 (by omega)
    · rfl
  rw [Finset.sum_congr rfl hswap, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn_le : n ≤ g := (Finset.mem_Ioc.mp hn).2
  by_cases hrep : ∃ x₀ ≤ d, ∃ y₀ ≤ c, n = c * x₀ + d * y₀
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hrep h, Nat.cast_one]
    obtain ⟨⟨x₀, y₀⟩, ⟨hx₀, hy₀, hxy₀⟩, huniq⟩ :=
      exists_unique_pair_of_le_ellFrobenius_zero hc hcd hcop hn_le hrep
    have hx₀_mem : x₀ ∈ Finset.Icc 0 d := Finset.mem_Icc.mpr ⟨Nat.zero_le _, hx₀⟩
    have hy₀_mem : y₀ ∈ Finset.Icc 0 c := Finset.mem_Icc.mpr ⟨Nat.zero_le _, hy₀⟩
    rw [Finset.sum_eq_single x₀, Finset.sum_eq_single y₀]
    · exact ite_eq_left_iff.mpr fun h ↦ absurd hxy₀ h
    · intro y hy hy_ne
      refine ite_eq_right_iff.mpr fun hxy ↦ ?_
      exact absurd (Prod.mk.inj (huniq (x₀, y) ⟨hx₀, (Finset.mem_Icc.mp hy).2, hxy⟩)).2 hy_ne
    · intro hnot; exact absurd hy₀_mem hnot
    · intro x hx hx_ne
      refine Finset.sum_eq_zero fun y hy ↦ ?_
      refine ite_eq_right_iff.mpr fun hxy ↦ ?_
      exact absurd (Prod.mk.inj (huniq (x, y) ⟨(Finset.mem_Icc.mp hx).2,
        (Finset.mem_Icc.mp hy).2, hxy⟩)).1 hx_ne
    · intro hnot; exact absurd hx₀_mem hnot
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hrep, Nat.cast_zero]
    refine Finset.sum_eq_zero fun x hx ↦ Finset.sum_eq_zero fun y hy ↦ ?_
    refine ite_eq_right_iff.mpr fun hxy ↦ ?_
    exact absurd ⟨x, (Finset.mem_Icc.mp hx).2, y, (Finset.mem_Icc.mp hy).2, hxy⟩ hrep

private lemma two_mul_lt_ellFrobenius_zero {c d : ℕ} {Q : ℝ} (hc : 3 ≤ c) (hcd : c < d)
    (hQ : 1 ≤ Q) (hQc : Q < (c : ℝ) ^ (1 / 3 : ℝ)) :
    2 * Q < (ellFrobenius 0 c d : ℝ) := by
  by_cases hc8 : 8 ≤ c
  · have hbounds := shiftedArc_param_bounds hc8 hcd hQ hQc
    have hQ_pos : 0 < Q := by linarith
    have : 2 * Q ≤ 2 * Q ^ 2 + Q := by nlinarith
    linarith [hbounds.2]
  · push Not at hc8
    have hc7 : (c : ℝ) ≤ 7 := by exact_mod_cast (show c ≤ 7 by omega)
    have hQ_pos : 0 < Q := by linarith
    have hc_pos : (0 : ℝ) < c := by positivity
    have hQ3_lt : Q ^ (3 : ℕ) < 8 := by
      have hpow : Q ^ (3 : ℕ) < ((c : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) :=
        pow_lt_pow_left₀ hQc hQ_pos.le (by norm_num)
      have hcr : ((c : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = (c : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hc_pos.le]
        norm_num
      linarith
    have hQ_lt2 : Q < 2 := by
      by_contra! hge2
      have hpow8 : (8 : ℝ) ≤ Q ^ (3 : ℕ) := by
        calc
          (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
          _ ≤ Q ^ (3 : ℕ) := pow_le_pow_left₀ (by norm_num) hge2 3
      linarith
    have hg5 : (5 : ℝ) ≤ (ellFrobenius 0 c d : ℝ) := by
      exact_mod_cast five_le_ellFrobenius_zero hc hcd
    linarith

/-- Evaluation of the principal major-arc integral ($q = 1$, $a = 1$): for coprime $3 \le c < d$
and $1 \le Q < c^{1/3}$,
$\bigl\|\int_{-Q/g}^{Q/g} f(\theta)\,h(-\theta)\,\mathrm{d}\theta - g / 2\bigr\| \le
C_\ell \bigl((g / Q)(\log g)^2 + g Q^2 e^{-\kappa_1\sqrt{\log g}}\bigr)$. -/
theorem integral_principalMajorArc_asymptotic (ℓ : ℕ) :
    ∃ (κ₁ C : ℝ), 0 < κ₁ ∧ 0 < C ∧ ∀ {c d : ℕ} {Q : ℝ},
      3 ≤ c → c < d → Nat.Coprime c d → 1 ≤ Q → Q < (c : ℝ) ^ (1 / 3 : ℝ) →
        ‖(∫ θ in (-Q / (ellFrobenius 0 c d : ℝ))..(Q / (ellFrobenius 0 c d : ℝ)),
            fSum ℓ c d θ * hSum c d (-θ)) -
          ((ellFrobenius 0 c d : ℂ) / 2)‖ ≤
          C * (((ellFrobenius 0 c d : ℝ) / Q) * (Real.log (ellFrobenius 0 c d : ℝ)) ^ 2 +
            (ellFrobenius 0 c d : ℝ) * Q ^ 2 *
              Real.exp (-κ₁ * Real.sqrt (Real.log (ellFrobenius 0 c d : ℝ)))) := by
  obtain ⟨κ₁, C_diff, hκ₁, hC_diff, hdiff_le⟩ := norm_fSum_sub_tSum_le ℓ
  refine ⟨κ₁, max (48 * C_diff) 97, hκ₁, by positivity,
    fun {c d Q} hc hcd hcop hQ hQc ↦ ?_⟩
  set g : ℕ := ellFrobenius 0 c d
  have hg5 : 5 ≤ g := five_le_ellFrobenius_zero hc hcd
  have hg5R : (5 : ℝ) ≤ g := by exact_mod_cast hg5
  have hg_pos : (0 : ℝ) < g := by positivity
  have hQ_pos : 0 < Q := by linarith
  have h2Q_lt_g : 2 * Q < (g : ℝ) := two_mul_lt_ellFrobenius_zero hc hcd hQ hQc
  have hQg_half : Q / (g : ℝ) < 1 / 2 := by
    rw [div_lt_div_iff₀ hg_pos two_pos]
    linarith
  set δ : ℝ := Q / (g : ℝ)
  have hδ_pos : 0 < δ := div_pos hQ_pos hg_pos
  have hnegδ_le_δ : -δ ≤ δ := by linarith
  have hf_cont : Continuous (fSum ℓ c d) := continuous_fSum ℓ c d
  have ht_cont : Continuous (tSum g) := continuous_tSum g
  have hh_cont : Continuous (fun θ : ℝ ↦ hSum c d (-θ)) :=
    (continuous_hSum c d).comp continuous_neg
  have hsplit_int :
      ∫ θ in (-δ)..δ, fSum ℓ c d θ * hSum c d (-θ) =
        (∫ θ in (-δ)..δ, (fSum ℓ c d θ - tSum g θ) * hSum c d (-θ)) +
          ∫ θ in (-δ)..δ, tSum g θ * hSum c d (-θ) := by
    have hadd := intervalIntegral.integral_add
      (f := fun θ : ℝ ↦ (fSum ℓ c d θ - tSum g θ) * hSum c d (-θ))
      (g := fun θ : ℝ ↦ tSum g θ * hSum c d (-θ)) (a := -δ) (b := δ)
      (((hf_cont.sub ht_cont).mul hh_cont).intervalIntegrable (μ := MeasureTheory.volume) (-δ) δ)
      ((ht_cont.mul hh_cont).intervalIntegrable (μ := MeasureTheory.volume) (-δ) δ)
    rw [← hadd]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    ring
  have hdiff_int_bnd :
      ‖∫ θ in (-δ)..δ, (fSum ℓ c d θ - tSum g θ) * hSum c d (-θ)‖ ≤
        (48 * C_diff) * (g : ℝ) * Q ^ 2 * Real.exp (-κ₁ * Real.sqrt (Real.log (g : ℝ))) := by
    have hcd_le_3g : (c * d : ℕ) ≤ 3 * g := mul_le_three_mul_ellFrobenius_zero hc hcd
    have hh_bnd : ∀ θ : ℝ, ‖hSum c d (-θ)‖ ≤ 12 * (g : ℝ) := by
      intro θ
      have hc1 : (c : ℝ) + 1 ≤ 2 * (c : ℝ) := by
        have : (3 : ℝ) ≤ c := by exact_mod_cast hc
        linarith
      have hd1 : (d : ℝ) + 1 ≤ 2 * (d : ℝ) := by
        have : (4 : ℝ) ≤ d := by exact_mod_cast (show 4 ≤ d by omega)
        linarith
      calc
        ‖hSum c d (-θ)‖ ≤ ((d : ℝ) + 1) * ((c : ℝ) + 1) := norm_hSum_le_mul c d (-θ)
        _ ≤ (2 * (d : ℝ)) * (2 * (c : ℝ)) := mul_le_mul hd1 hc1 (by positivity) (by positivity)
        _ = 4 * ((c * d : ℕ) : ℝ) := by push_cast; ring
        _ ≤ 4 * (3 * (g : ℝ)) := by exact_mod_cast (by omega : 4 * (c * d) ≤ 4 * (3 * g))
        _ = 12 * (g : ℝ) := by ring
    set E : ℝ := Real.exp (-κ₁ * Real.sqrt (Real.log (g : ℝ)))
    calc
      ‖∫ θ in (-δ)..δ, (fSum ℓ c d θ - tSum g θ) * hSum c d (-θ)‖
          ≤ ∫ θ in (-δ)..δ, ‖(fSum ℓ c d θ - tSum g θ) * hSum c d (-θ)‖ :=
            intervalIntegral.norm_integral_le_integral_norm hnegδ_le_δ
      _ ≤ ∫ _ in (-δ)..δ, (2 * C_diff * (g : ℝ) * Q * E) * (12 * (g : ℝ)) := by
          refine intervalIntegral.integral_mono_on hnegδ_le_δ
            (((hf_cont.sub ht_cont).mul hh_cont).norm.intervalIntegrable _ _)
            (intervalIntegrable_const (μ := MeasureTheory.volume)) fun θ hθ ↦ ?_
          rw [Set.mem_Icc] at hθ
          have habs_θ : |θ| ≤ δ := abs_le.mpr hθ
          have hθg : |θ| * (g : ℝ) ≤ Q := by
            calc
              |θ| * (g : ℝ) ≤ δ * (g : ℝ) := mul_le_mul_of_nonneg_right habs_θ hg_pos.le
              _ = Q := by dsimp [δ]; field_simp [hg_pos.ne']
          have h1θg : 1 + |θ| * (g : ℝ) ≤ 2 * Q := by linarith
          have hf_sub : ‖fSum ℓ c d θ - tSum g θ‖ ≤ 2 * C_diff * (g : ℝ) * Q * E := by
            calc
              ‖fSum ℓ c d θ - tSum g θ‖
                  ≤ C_diff * (g : ℝ) * (1 + |θ| * (g : ℝ)) * E := hdiff_le θ hc hcd hcop
              _ ≤ C_diff * (g : ℝ) * (2 * Q) * E := by
                  have hE_nn : 0 ≤ E := (Real.exp_pos _).le
                  gcongr
              _ = 2 * C_diff * (g : ℝ) * Q * E := by ring
          rw [norm_mul]
          exact mul_le_mul hf_sub (hh_bnd θ) (norm_nonneg _) (by positivity)
      _ = (2 * δ) * ((2 * C_diff * (g : ℝ) * Q * E) * (12 * (g : ℝ))) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          ring
      _ = (48 * C_diff) * (g : ℝ) * Q ^ 2 * E := by
          dsimp [δ]
          field_simp [hg_pos.ne']
          ring
  have htail_bnd :
      ‖(∫ θ in (-δ)..δ, tSum g θ * hSum c d (-θ)) -
          ∫ θ in (0 : ℝ)..1, tSum g θ * hSum c d (-θ)‖ ≤
        96 * ((g : ℝ) / Q) * (Real.log (g : ℝ)) ^ 2 := by
    let P : ℝ → ℂ := fun θ ↦ tSum g θ * hSum c d (-θ)
    have hP_cont : Continuous P := ht_cont.mul hh_cont
    have hP_per : Function.Periodic P 1 := by
      intro θ
      dsimp [P]
      have ht : tSum g (θ + 1) = tSum g θ := tSum_periodic g θ
      have hh : hSum c d (-(θ + 1)) = hSum c d (-θ) := by
        rw [show -(θ + 1) = (-θ - 1 : ℝ) by ring]
        exact (hSum_periodic c d (-θ - 1)).symm.trans (by ring_nf)
      rw [ht, hh]
    have hper_half : ∫ θ in (0 : ℝ)..1, P θ = ∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), P θ := by
      have h := hP_per.intervalIntegral_add_eq 0 (-1 / 2)
      rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by ring, zero_add] at h
      exact h
    have hadj1 := intervalIntegral.integral_add_adjacent_intervals
      (hP_cont.intervalIntegrable (μ := MeasureTheory.volume) (-1 / 2) (-δ))
      (hP_cont.intervalIntegrable (μ := MeasureTheory.volume) (-δ) δ)
    have hadj2 := intervalIntegral.integral_add_adjacent_intervals
      (hP_cont.intervalIntegrable (μ := MeasureTheory.volume) (-1 / 2) δ)
      (hP_cont.intervalIntegrable (μ := MeasureTheory.volume) δ (1 / 2))
    have hdiff_eq : (∫ θ in (-δ)..δ, P θ) - ∫ θ in (0 : ℝ)..1, P θ =
        -((∫ θ in (-1 / 2 : ℝ)..(-δ), P θ) + ∫ θ in δ..(1 / 2 : ℝ), P θ) := by
      rw [hper_half, ← hadj2, ← hadj1]
      ring
    have hQg_half' : Q / ((c * d - c - d : ℕ) : ℝ) < 1 / 2 := by
      have hg_eq : g = c * d - c - d := ellFrobenius_zero_def c d
      rwa [← hg_eq]
    have htail_raw := integral_tSum_mul_hSum_neg_tail_le hc hcd hcop hQ hQg_half'
    have hg_eq : g = c * d - c - d := ellFrobenius_zero_def c d
    rw [← hg_eq] at htail_raw
    have htail_g :
        ‖∫ θ in (-1 / 2 : ℝ)..(-δ), P θ‖ + ‖∫ θ in δ..(1 / 2 : ℝ), P θ‖ ≤
          96 * ((g : ℝ) / Q) * (Real.log (g : ℝ)) ^ 2 := by
      simpa only [P, δ, neg_div] using htail_raw
    rw [hdiff_eq, norm_neg]
    exact (norm_add_le _ _).trans htail_g
  have horth_diff :
      ‖(∫ θ in (0 : ℝ)..1, tSum g θ * hSum c d (-θ)) - ((g : ℂ) / 2)‖ ≤
        ((g : ℝ) / Q) * (Real.log (g : ℝ)) ^ 2 := by
    rw [integral_tSum_mul_hSum_neg_eq_card (by omega) hcd hcop]
    have hcard := two_mul_card_rep_Ioc_zero_ellFrobenius (by omega) hcd hcop
    set N : ℕ := ((Finset.Ioc 0 g).filter
      (fun n ↦ ∃ x₀ ≤ d, ∃ y₀ ≤ c, n = c * x₀ + d * y₀)).card
    have hN_cast : (2 : ℝ) * (N : ℝ) = (g : ℝ) - 1 := by
      have h1 : 1 ≤ g := by omega
      have hcast : ((2 * N : ℕ) : ℝ) = ((g - 1 : ℕ) : ℝ) := by exact_mod_cast hcard
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub h1, Nat.cast_one] at hcast
      exact hcast
    have hsub_eq : (N : ℂ) - (g : ℂ) / 2 = ((-1 / 2 : ℝ) : ℂ) := by
      have hR : (N : ℝ) - (g : ℝ) / 2 = -1 / 2 := by linarith
      have hC := congrArg Complex.ofReal hR
      simpa using hC
    rw [hsub_eq, Complex.norm_real, Real.norm_eq_abs]
    have habs_half : |(-1 / 2 : ℝ)| = 1 / 2 := by norm_num
    rw [habs_half]
    have hlog_ge1 : 1 ≤ Real.log (g : ℝ) := by
      have hexp : Real.exp 1 ≤ (g : ℝ) := by linarith [Real.exp_one_lt_three]
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hexp
    have h1_le_gQ : 1 ≤ (g : ℝ) / Q := by
      rw [le_div_iff₀ hQ_pos]
      linarith
    have h1_le_log2 : 1 ≤ (Real.log (g : ℝ)) ^ 2 := by nlinarith
    nlinarith
  have htotal_tri :
      ‖(∫ θ in (-δ)..δ, fSum ℓ c d θ * hSum c d (-θ)) - ((g : ℂ) / 2)‖ ≤
        ‖∫ θ in (-δ)..δ, (fSum ℓ c d θ - tSum g θ) * hSum c d (-θ)‖ +
          ‖(∫ θ in (-δ)..δ, tSum g θ * hSum c d (-θ)) -
              ∫ θ in (0 : ℝ)..1, tSum g θ * hSum c d (-θ)‖ +
          ‖(∫ θ in (0 : ℝ)..1, tSum g θ * hSum c d (-θ)) - ((g : ℂ) / 2)‖ := by
    rw [hsplit_int]
    set A : ℂ := ∫ θ in (-δ)..δ, (fSum ℓ c d θ - tSum g θ) * hSum c d (-θ)
    set B : ℂ := ∫ θ in (-δ)..δ, tSum g θ * hSum c d (-θ)
    set C₀ : ℂ := ∫ θ in (0 : ℝ)..1, tSum g θ * hSum c d (-θ)
    have h1 : A + B - (g : ℂ) / 2 = A + ((B - C₀) + (C₀ - (g : ℂ) / 2)) := by ring
    rw [h1]
    have htri1 := norm_add_le A ((B - C₀) + (C₀ - (g : ℂ) / 2))
    have htri2 := norm_add_le (B - C₀) (C₀ - (g : ℂ) / 2)
    linarith
  have hmax1 : 48 * C_diff ≤ max (48 * C_diff) 97 := le_max_left _ _
  have hmax2 : (97 : ℝ) ≤ max (48 * C_diff) 97 := le_max_right _ _
  have hterm1_nn : 0 ≤ ((g : ℝ) / Q) * (Real.log (g : ℝ)) ^ 2 := by positivity
  have hterm2_nn : 0 ≤ (g : ℝ) * Q ^ 2 * Real.exp (-κ₁ * Real.sqrt (Real.log (g : ℝ))) := by
    positivity
  rw [show -Q / (g : ℝ) = -δ by dsimp [δ]; ring]
  calc
    ‖(∫ θ in (-δ)..δ, fSum ℓ c d θ * hSum c d (-θ)) - ((g : ℂ) / 2)‖
        ≤ (48 * C_diff) * (g : ℝ) * Q ^ 2 * Real.exp (-κ₁ * Real.sqrt (Real.log (g : ℝ))) +
            96 * ((g : ℝ) / Q) * (Real.log (g : ℝ)) ^ 2 +
            ((g : ℝ) / Q) * (Real.log (g : ℝ)) ^ 2 := by linarith
    _ = 97 * (((g : ℝ) / Q) * (Real.log (g : ℝ)) ^ 2) +
          (48 * C_diff) * ((g : ℝ) * Q ^ 2 * Real.exp (-κ₁ * Real.sqrt (Real.log (g : ℝ)))) := by
          ring
    _ ≤ max (48 * C_diff) 97 * (((g : ℝ) / Q) * (Real.log (g : ℝ)) ^ 2) +
          max (48 * C_diff) 97 *
            ((g : ℝ) * Q ^ 2 * Real.exp (-κ₁ * Real.sqrt (Real.log (g : ℝ)))) := by
          gcongr
    _ = max (48 * C_diff) 97 * (((g : ℝ) / Q) * (Real.log (g : ℝ)) ^ 2 +
          (g : ℝ) * Q ^ 2 * Real.exp (-κ₁ * Real.sqrt (Real.log (g : ℝ)))) := by ring

/-! ### Non-principal major-arc remainder (`2 ≤ q ≤ Q`) and combined asymptotic -/

private lemma norm_fSum_le_const_mul_ellFrobenius (ℓ : ℕ) :
    ∃ C > 0, ∀ {c d : ℕ} (α : ℝ), 3 ≤ c → c < d → Nat.Coprime c d →
      ‖fSum ℓ c d α‖ ≤ C * (ellFrobenius 0 c d : ℝ) := by
  refine ⟨3 * (Real.log 4 + 4) * ((ℓ : ℝ) + 1), by positivity, fun {c d} α hc hcd hcop ↦ ?_⟩
  set M : ℕ := ℓ * c * d
  set g : ℕ := ellFrobenius 0 c d
  have hcd_le_3g : c * d ≤ 3 * g := mul_le_three_mul_ellFrobenius_zero hc hcd
  have hMg_le : ((M + g : ℕ) : ℝ) ≤ 3 * ((ℓ : ℝ) + 1) * (g : ℝ) := by
    have hnat : M + g ≤ 3 * (ℓ + 1) * g := by
      calc
        M + g = ℓ * (c * d) + g := by dsimp [M]; ring
        _ ≤ ℓ * (3 * g) + g := by gcongr
        _ ≤ 3 * (ℓ + 1) * g := by nlinarith
    exact_mod_cast hnat
  have hsum_le : ∑ n ∈ Finset.Icc 0 g, ArithmeticFunction.vonMangoldt (M + n) ≤
      Chebyshev.psi ((M + g : ℕ) : ℝ) := by
    rw [Chebyshev.psi, Nat.floor_natCast]
    have hins : Finset.Icc 0 g = insert 0 (Finset.Ioc 0 g) := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]
      omega
    have hnot0 : (0 : ℕ) ∉ Finset.Ioc 0 g := by simp
    rw [hins, Finset.sum_insert hnot0, add_zero, vonMangoldt_ell_mul_c_mul_d (by omega) hcd hcop,
      zero_add]
    have hbij : ∑ n ∈ Finset.Ioc 0 g, ArithmeticFunction.vonMangoldt (M + n) =
        ∑ m ∈ Finset.Ioc M (M + g), ArithmeticFunction.vonMangoldt m := by
      refine Finset.sum_nbij (fun n ↦ M + n) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro n hn; rw [Finset.mem_Ioc] at hn ⊢; omega
      · intro n₁ _ n₂ _ h; dsimp only at h; omega
      · intro m hm
        rw [Finset.mem_coe, Finset.mem_Ioc] at hm
        rw [Set.mem_image]
        exact ⟨m - M, Finset.mem_coe.mpr (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩), by omega⟩
    rw [hbij]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm ↦ ?_)
      (fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg)
    rw [Finset.mem_Ioc] at hm ⊢
    exact ⟨by omega, hm.2⟩
  calc
    ‖fSum ℓ c d α‖
        ≤ ∑ n ∈ Finset.Icc 0 g,
            ‖(ArithmeticFunction.vonMangoldt (M + n) : ℂ) * CircleMethod.stdExp (α * (n : ℝ))‖ := by
          rw [fSum_def]
          exact norm_sum_le _ _
    _ = ∑ n ∈ Finset.Icc 0 g, ArithmeticFunction.vonMangoldt (M + n) := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [norm_mul, Complex.norm_real,
            Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
            CircleMethod.norm_stdExp, mul_one]
    _ ≤ Chebyshev.psi ((M + g : ℕ) : ℝ) := hsum_le
    _ ≤ (Real.log 4 + 4) * ((M + g : ℕ) : ℝ) :=
          Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg _)
    _ ≤ (Real.log 4 + 4) * (3 * ((ℓ : ℝ) + 1) * (g : ℝ)) :=
          mul_le_mul_of_nonneg_left hMg_le (by positivity)
    _ = 3 * (Real.log 4 + 4) * ((ℓ : ℝ) + 1) * (g : ℝ) := by ring

/-- Upper bound $\|\mathcal{R}\| \le C_\ell d Q^3$ on the non-principal major-arc remainder for
coprime $27 \le c < d$ and $1 \le Q < c^{1/3}$. -/
theorem norm_majorArcRemainder_le (ℓ : ℕ) :
    ∃ C > 0, ∀ {c d : ℕ} {Q : ℝ},
      27 ≤ c → c < d → Nat.Coprime c d → 1 ≤ Q → Q < (c : ℝ) ^ (1 / 3 : ℝ) →
        ‖majorArcRemainder ℓ c d Q‖ ≤ C * (d : ℝ) * Q ^ 3 := by
  obtain ⟨Cf, hCf_pos, hf_bnd⟩ := norm_fSum_le_const_mul_ellFrobenius ℓ
  refine ⟨8 * Cf, by positivity, fun {c d Q} hc hcd hcop hQ hQc ↦ ?_⟩
  set g : ℕ := ellFrobenius 0 c d
  have hg5 : 5 ≤ g := five_le_ellFrobenius_zero (by omega) hcd
  have hg_pos : (0 : ℝ) < g := Nat.cast_pos.mpr (by omega)
  have hQ_pos : 0 < Q := by linarith
  have hfl_le_Q : (⌊Q⌋₊ : ℝ) ≤ Q := Nat.floor_le hQ_pos.le
  have hterm_le : ∀ q ∈ Finset.Icc 2 ⌊Q⌋₊,
      ∀ a ∈ (Finset.Icc 1 q).filter (fun a ↦ Nat.Coprime a q),
        ‖∫ θ in (-Q / ((q : ℝ) * (g : ℝ)))..(Q / ((q : ℝ) * (g : ℝ))),
            fSum ℓ c d ((a : ℝ) / q + θ) * hSum c d (-(a : ℝ) / q - θ)‖ ≤
          8 * Cf * (d : ℝ) * Q := by
    intro q hq a ha
    rw [Finset.mem_Icc] at hq
    rw [Finset.mem_filter, Finset.mem_Icc] at ha
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
    have hqQ : (q : ℝ) ≤ Q := (Nat.cast_le.mpr hq.2).trans hfl_le_Q
    set R : ℝ := Q / ((q : ℝ) * (g : ℝ))
    have hR_nn : 0 ≤ R := by positivity
    have hnegR_le_R : -R ≤ R := by linarith
    have hF_cont : Continuous (fun θ : ℝ ↦
        fSum ℓ c d ((a : ℝ) / q + θ) * hSum c d (-(a : ℝ) / q - θ)) :=
      ((continuous_fSum ℓ c d).comp (continuous_const.add continuous_id)).mul
        ((continuous_hSum c d).comp (continuous_const.sub continuous_id))
    have hcop_aq : IsCoprime (a : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.mpr ha.2
    rw [show -Q / ((q : ℝ) * (g : ℝ)) = -R by dsimp [R]; ring]
    calc
      ‖∫ θ in (-R)..R, fSum ℓ c d ((a : ℝ) / q + θ) * hSum c d (-(a : ℝ) / q - θ)‖
          ≤ ∫ θ in (-R)..R, ‖fSum ℓ c d ((a : ℝ) / q + θ) * hSum c d (-(a : ℝ) / q - θ)‖ :=
            intervalIntegral.norm_integral_le_integral_norm hnegR_le_R
      _ ≤ ∫ _ in (-R)..R, (Cf * (g : ℝ)) * (4 * (q : ℝ) * (d : ℝ)) := by
          refine intervalIntegral.integral_mono_on hnegR_le_R
            (hF_cont.norm.intervalIntegrable (-R) R) intervalIntegrable_const fun θ hθ ↦ ?_
          rw [Set.mem_Icc] at hθ
          have habs_θ : |θ| ≤ Q / ((q : ℝ) * ((c * d - c - d : ℕ) : ℝ)) := by
            rw [← ellFrobenius_zero_def]
            exact abs_le.mpr hθ
          have hh_raw := norm_hSum_neg_majorArc_le hc hcd hcop hq.1 hqQ hQc hcop_aq habs_θ
          have hh_le : ‖hSum c d (-(a : ℝ) / q - θ)‖ ≤ 4 * (q : ℝ) * (d : ℝ) := by
            simpa using hh_raw
          rw [norm_mul]
          exact mul_le_mul (hf_bnd _ (by omega) hcd hcop) hh_le (norm_nonneg _) (by positivity)
      _ = (2 * R) * ((Cf * (g : ℝ)) * (4 * (q : ℝ) * (d : ℝ))) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          ring
      _ = 8 * Cf * (d : ℝ) * Q := by
          dsimp [R]
          field_simp [hq_pos.ne', hg_pos.ne']
          ring
  have hinner_le : ∀ q ∈ Finset.Icc 2 ⌊Q⌋₊,
      ‖∑ a ∈ (Finset.Icc 1 q).filter (fun a ↦ Nat.Coprime a q),
          ∫ θ in (-Q / ((q : ℝ) * (g : ℝ)))..(Q / ((q : ℝ) * (g : ℝ))),
            fSum ℓ c d ((a : ℝ) / q + θ) * hSum c d (-(a : ℝ) / q - θ)‖ ≤
        8 * Cf * (d : ℝ) * Q ^ 2 := by
    intro q hq
    have hq_le_Q : (q : ℝ) ≤ Q := (Nat.cast_le.mpr (Finset.mem_Icc.mp hq).2).trans hfl_le_Q
    have hcard_le : (((Finset.Icc 1 q).filter (fun a ↦ Nat.Coprime a q)).card : ℝ) ≤ Q := by
      have hc1 : ((Finset.Icc 1 q).filter (fun a ↦ Nat.Coprime a q)).card ≤ (Finset.Icc 1 q).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      have hc2 : (Finset.Icc 1 q).card = q := by simp
      exact (Nat.cast_le.mpr (hc1.trans_eq hc2)).trans hq_le_Q
    calc
      ‖∑ a ∈ (Finset.Icc 1 q).filter (fun a ↦ Nat.Coprime a q),
          ∫ θ in (-Q / ((q : ℝ) * (g : ℝ)))..(Q / ((q : ℝ) * (g : ℝ))),
            fSum ℓ c d ((a : ℝ) / q + θ) * hSum c d (-(a : ℝ) / q - θ)‖
          ≤ ∑ a ∈ (Finset.Icc 1 q).filter (fun a ↦ Nat.Coprime a q),
              ‖∫ θ in (-Q / ((q : ℝ) * (g : ℝ)))..(Q / ((q : ℝ) * (g : ℝ))),
                fSum ℓ c d ((a : ℝ) / q + θ) * hSum c d (-(a : ℝ) / q - θ)‖ :=
            norm_sum_le _ _
      _ ≤ ∑ _a ∈ (Finset.Icc 1 q).filter (fun a ↦ Nat.Coprime a q), 8 * Cf * (d : ℝ) * Q :=
            Finset.sum_le_sum (hterm_le q hq)
      _ = (((Finset.Icc 1 q).filter (fun a ↦ Nat.Coprime a q)).card : ℝ) *
            (8 * Cf * (d : ℝ) * Q) := by simp
      _ ≤ Q * (8 * Cf * (d : ℝ) * Q) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = 8 * Cf * (d : ℝ) * Q ^ 2 := by ring
  have houter_card : ((Finset.Icc 2 ⌊Q⌋₊).card : ℝ) ≤ Q := by
    have hc1 : (Finset.Icc 2 ⌊Q⌋₊).card ≤ ⌊Q⌋₊ := by
      rw [Nat.card_Icc]
      omega
    exact (Nat.cast_le.mpr hc1).trans hfl_le_Q
  rw [majorArcRemainder_def]
  calc
    ‖∑ q ∈ Finset.Icc 2 ⌊Q⌋₊, ∑ a ∈ (Finset.Icc 1 q).filter (fun a ↦ Nat.Coprime a q),
        ∫ θ in (-Q / ((q : ℝ) * (g : ℝ)))..(Q / ((q : ℝ) * (g : ℝ))),
          fSum ℓ c d ((a : ℝ) / q + θ) * hSum c d (-(a : ℝ) / q - θ)‖
        ≤ ∑ q ∈ Finset.Icc 2 ⌊Q⌋₊,
            ‖∑ a ∈ (Finset.Icc 1 q).filter (fun a ↦ Nat.Coprime a q),
              ∫ θ in (-Q / ((q : ℝ) * (g : ℝ)))..(Q / ((q : ℝ) * (g : ℝ))),
                fSum ℓ c d ((a : ℝ) / q + θ) * hSum c d (-(a : ℝ) / q - θ)‖ :=
          norm_sum_le _ _
    _ ≤ ∑ _q ∈ Finset.Icc 2 ⌊Q⌋₊, 8 * Cf * (d : ℝ) * Q ^ 2 := Finset.sum_le_sum hinner_le
    _ = ((Finset.Icc 2 ⌊Q⌋₊).card : ℝ) * (8 * Cf * (d : ℝ) * Q ^ 2) := by simp
    _ ≤ Q * (8 * Cf * (d : ℝ) * Q ^ 2) :=
          mul_le_mul_of_nonneg_right houter_card (by positivity)
    _ = 8 * Cf * (d : ℝ) * Q ^ 3 := by ring

/-- Combined major-arc asymptotic formula: for coprime $27 \le c < d$ and $1 \le Q < c^{1/3}$,
$\bigl\|\int_{\mathfrak{M}(Q)} f(\alpha)\,h(-\alpha)\,\mathrm{d}\alpha - g / 2\bigr\| \le
C_\ell \bigl((g / Q)(\log g)^2 + g Q^2 e^{-\kappa_1 \sqrt{\log g}} + d Q^3\bigr)$. -/
theorem integral_shiftedMajorArcUnion_asymptotic (ℓ : ℕ) :
    ∃ (κ₁ C : ℝ), 0 < κ₁ ∧ 0 < C ∧ ∀ {c d : ℕ} {Q : ℝ},
      27 ≤ c → c < d → Nat.Coprime c d → 1 ≤ Q → Q < (c : ℝ) ^ (1 / 3 : ℝ) →
        ‖(∫ α in shiftedMajorArcUnion (ellFrobenius 0 c d) Q,
            fSum ℓ c d α * hSum c d (-α)) -
          ((ellFrobenius 0 c d : ℂ) / 2)‖ ≤
          C * (((ellFrobenius 0 c d : ℝ) / Q) * (Real.log (ellFrobenius 0 c d : ℝ)) ^ 2 +
            (ellFrobenius 0 c d : ℝ) * Q ^ 2 *
              Real.exp (-κ₁ * Real.sqrt (Real.log (ellFrobenius 0 c d : ℝ))) +
            (d : ℝ) * Q ^ 3) := by
  obtain ⟨κ₁, C₁, hκ₁, hC₁, hprin⟩ := integral_principalMajorArc_asymptotic ℓ
  obtain ⟨C₂, hC₂, hrem⟩ := norm_majorArcRemainder_le ℓ
  refine ⟨κ₁, max C₁ C₂, hκ₁, lt_max_of_lt_left hC₁, fun {c d Q} hc hcd hcop hQ hQc ↦ ?_⟩
  rw [integral_shiftedMajorArcUnion_eq_principal_add_remainder (by omega) hcd hQ hQc]
  set g : ℕ := ellFrobenius 0 c d
  have hg5 : 5 ≤ g := five_le_ellFrobenius_zero (by omega) hcd
  have hg_pos : (0 : ℝ) < g := Nat.cast_pos.mpr (by omega)
  have hQ_pos : 0 < Q := by linarith
  have hlog_nn : 0 ≤ Real.log (g : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ g))
  have h1 : ‖(∫ θ in (-Q / (g : ℝ))..(Q / (g : ℝ)), fSum ℓ c d θ * hSum c d (-θ)) -
      ((g : ℂ) / 2)‖ ≤
      C₁ * (((g : ℝ) / Q) * (Real.log (g : ℝ)) ^ 2 +
        (g : ℝ) * Q ^ 2 * Real.exp (-κ₁ * Real.sqrt (Real.log (g : ℝ)))) :=
    hprin (by omega) hcd hcop hQ hQc
  have h2 : ‖majorArcRemainder ℓ c d Q‖ ≤ C₂ * (d : ℝ) * Q ^ 3 := hrem hc hcd hcop hQ hQc
  have htri :
      ‖((∫ θ in (-Q / (g : ℝ))..(Q / (g : ℝ)), fSum ℓ c d θ * hSum c d (-θ)) +
          majorArcRemainder ℓ c d Q) - ((g : ℂ) / 2)‖ ≤
        ‖(∫ θ in (-Q / (g : ℝ))..(Q / (g : ℝ)), fSum ℓ c d θ * hSum c d (-θ)) -
          ((g : ℂ) / 2)‖ + ‖majorArcRemainder ℓ c d Q‖ := by
    rw [add_sub_right_comm]
    exact norm_add_le _ _
  have hC₁_le : C₁ ≤ max C₁ C₂ := le_max_left _ _
  have hC₂_le : C₂ ≤ max C₁ C₂ := le_max_right _ _
  have hA_nn : 0 ≤ ((g : ℝ) / Q) * (Real.log (g : ℝ)) ^ 2 +
      (g : ℝ) * Q ^ 2 * Real.exp (-κ₁ * Real.sqrt (Real.log (g : ℝ))) := by positivity
  have hB_nn : 0 ≤ (d : ℝ) * Q ^ 3 := by positivity
  calc
    ‖((∫ θ in (-Q / (g : ℝ))..(Q / (g : ℝ)), fSum ℓ c d θ * hSum c d (-θ)) +
        majorArcRemainder ℓ c d Q) - ((g : ℂ) / 2)‖
        ≤ C₁ * (((g : ℝ) / Q) * (Real.log (g : ℝ)) ^ 2 +
            (g : ℝ) * Q ^ 2 * Real.exp (-κ₁ * Real.sqrt (Real.log (g : ℝ)))) +
          C₂ * ((d : ℝ) * Q ^ 3) := by linarith
    _ ≤ max C₁ C₂ * (((g : ℝ) / Q) * (Real.log (g : ℝ)) ^ 2 +
            (g : ℝ) * Q ^ 2 * Real.exp (-κ₁ * Real.sqrt (Real.log (g : ℝ)))) +
          max C₁ C₂ * ((d : ℝ) * Q ^ 3) := by gcongr
    _ = max C₁ C₂ * (((g : ℝ) / Q) * (Real.log (g : ℝ)) ^ 2 +
          (g : ℝ) * Q ^ 2 * Real.exp (-κ₁ * Real.sqrt (Real.log (g : ℝ))) +
          (d : ℝ) * Q ^ 3) := by ring

end Papers.arxiv_2311_03997

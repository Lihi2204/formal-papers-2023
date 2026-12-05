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

public import PaperLib.NumberTheory.Analytic.FareyArcs.Basic
public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import PaperLib.NumberTheory.Analytic.PrimeExpSum
public import Papers.arxiv_2311_03997.ExpSumBounds
public import Papers.arxiv_2311_03997.Frobenius

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Circle-Method Dissection and Minor-Arc Estimates for $\psi_{\ell,c,d}$

This module sets up the Hardy--Littlewood circle-method integral for the weighted sum
$\psi_{\ell,c,d}$, formalizes the shifted Farey major/minor arc dissection on
$[(Q+1)/g, 1 + (Q+1)/g]$, and bounds the minor-arc contribution via Vinogradov's prime exponential
sum estimate (`CircleMethod.norm_primeExpSum_le_of_mem_minorArcs`) and the bilinear $L^1$ bound
(`integral_norm_hSum_neg_le`).

## Main declarations

- `fSum`, `fSum_periodic`, `continuous_fSum`: the shifted von Mangoldt exponential sum
  $f(\alpha) = \sum_{0 \le n \le g} \Lambda(\ell c d + n)\,e(\alpha n)$.
- `ellPsi_eq_integral_fSum_mul_hSum_neg`: orthogonality identity
  $\psi_{\ell,c,d} = \int_0^1 f(\alpha)\,h(-\alpha)\,\mathrm{d}\alpha$.
- `shiftedMajorArc`, `shiftedMajorArcUnion`, `shiftedMinorArcs`: the shifted Farey major and minor
  arcs on $[(Q + 1)/g, 1 + (Q + 1)/g]$, with disjointness (`disjoint_shiftedMajorArc`) and the
  decomposition `integral_fSum_mul_hSum_neg_eq_major_add_minor`.
- `norm_fSum_le_of_mem_shiftedMinorArcs`, `norm_integral_shiftedMinorArcs_le`: minor-arc supremum
  and $L^1$-integral estimates yielding $O_\ell(g (\log g)^6 Q^{-1/2} + g^{4/5} (\log g)^6)$.

## Source correspondence

- `main.tex`: definition of `fSum` and
  `ellPsi_eq_integral_fSum_mul_hSum_neg`.
- `main.tex`: `shiftedMajorArc`,
  `shiftedMajorArcUnion`, `shiftedMinorArcs`, `disjoint_shiftedMajorArc`, and
  `integral_fSum_mul_hSum_neg_eq_major_add_minor`.
- `main.tex`:
  `norm_fSum_le_of_mem_shiftedMinorArcs` and `norm_integral_shiftedMinorArcs_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_03997

/-! ### The shifted von Mangoldt exponential sum `fSum` and orthogonality -/

/-- Shifted von Mangoldt exponential sum $f(\alpha) = \sum_{0 \le n \le g} \Lambda(\ell c d + n)
e(\alpha n)$ where $g = g_0(c, d) = c d - c - d$. -/
noncomputable def fSum (ℓ c d : ℕ) (α : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 0 (ellFrobenius 0 c d),
    (ArithmeticFunction.vonMangoldt (ℓ * c * d + n) : ℂ) * CircleMethod.stdExp (α * (n : ℝ))

/-- Definitional equality for `fSum`. -/
theorem fSum_def (ℓ c d : ℕ) (α : ℝ) :
    fSum ℓ c d α =
      ∑ n ∈ Finset.Icc 0 (ellFrobenius 0 c d),
        (ArithmeticFunction.vonMangoldt (ℓ * c * d + n) : ℂ) *
          CircleMethod.stdExp (α * (n : ℝ)) :=
  rfl

/-- The exponential sum `fSum ℓ c d` is $1$-periodic on $\mathbb{R}$. -/
theorem fSum_periodic (ℓ c d : ℕ) : Function.Periodic (fSum ℓ c d) 1 := by
  intro α
  simp only [fSum_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [show (α + 1) * (n : ℝ) = α * (n : ℝ) + ((n : ℤ) : ℝ) by push_cast; ring,
    CircleMethod.stdExp_add_intCast]

/-- Continuity of `fSum ℓ c d` on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_fSum (ℓ c d : ℕ) : Continuous (fSum ℓ c d) := by
  rw [show fSum ℓ c d = fun α : ℝ ↦ ∑ n ∈ Finset.Icc 0 (ellFrobenius 0 c d),
      (ArithmeticFunction.vonMangoldt (ℓ * c * d + n) : ℂ) * CircleMethod.stdExp (α * (n : ℝ))
    from funext (fSum_def ℓ c d)]
  fun_prop

private lemma integral_stdExp_intCast_mul (k : ℤ) :
    ∫ α in (0 : ℝ)..1, CircleMethod.stdExp (α * (k : ℝ)) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]
    set Ck : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)
    have hkC : Ck ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero) ?_
      · exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      · exact Int.cast_ne_zero.mpr hk
    let F : ℝ → ℂ := fun α ↦ CircleMethod.stdExp (α * (k : ℝ)) / Ck
    have hderiv : ∀ α ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt F (CircleMethod.stdExp (α * (k : ℝ))) α := by
      intro α _
      have h1 : HasDerivAt (fun t : ℝ ↦ t * (k : ℝ)) (1 * (k : ℝ)) α :=
        (hasDerivAt_id α).mul_const (k : ℝ)
      have h3 := ((CircleMethod.hasDerivAt_stdExp (α * (k : ℝ))).scomp α h1).div_const Ck
      have hd_eq :
          ((1 * (k : ℝ)) •
              (2 * (Real.pi : ℂ) * Complex.I * CircleMethod.stdExp (α * (k : ℝ)))) / Ck =
            CircleMethod.stdExp (α * (k : ℝ)) := by
        rw [Complex.real_smul]
        dsimp [Ck]
        push_cast
        field_simp [hkC]
      simpa only [Function.comp_def, hd_eq] using h3
    have hcont : Continuous fun α : ℝ ↦ CircleMethod.stdExp (α * (k : ℝ)) := by
      rw [show (fun α : ℝ ↦ CircleMethod.stdExp (α * (k : ℝ))) =
          CircleMethod.stdExp ∘ (fun α : ℝ ↦ α * (k : ℝ)) from rfl]
      exact CircleMethod.continuous_stdExp.comp (continuous_id.mul continuous_const)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
    dsimp [F]
    rw [one_mul, zero_mul, CircleMethod.stdExp_intCast, CircleMethod.stdExp_zero, sub_self]

/-- Orthogonality identity expressing `ellPsi ℓ c d` as the unit-period integral
$\int_0^1 f(\alpha)\,h(-\alpha)\,\mathrm{d}\alpha$. -/
theorem ellPsi_eq_integral_fSum_mul_hSum_neg {ℓ c d : ℕ} (hc : 1 < c) (hcd : c < d)
    (hcop : Nat.Coprime c d) :
    ((ellPsi ℓ c d : ℝ) : ℂ) = ∫ α in (0 : ℝ)..1, fSum ℓ c d α * hSum c d (-α) := by
  set g : ℕ := ellFrobenius 0 c d
  have hprod : ∀ α : ℝ, fSum ℓ c d α * hSum c d (-α) =
      ∑ n ∈ Finset.Icc 0 g, ∑ x ∈ Finset.Icc 0 d, ∑ y ∈ Finset.Icc 0 c,
        (ArithmeticFunction.vonMangoldt (ℓ * c * d + n) : ℂ) *
          CircleMethod.stdExp (α * (((n : ℤ) - ((c * x + d * y : ℕ) : ℤ) : ℤ) : ℝ)) := by
    intro α
    rw [fSum_def, hSum_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [mul_assoc, ← CircleMethod.stdExp_add]
    congr 2
    push_cast
    ring
  simp_rw [hprod]
  have hint_fn : ∀ (n x y : ℕ), IntervalIntegrable (fun α : ℝ ↦
      (ArithmeticFunction.vonMangoldt (ℓ * c * d + n) : ℂ) *
        CircleMethod.stdExp (α * (((n : ℤ) - ((c * x + d * y : ℕ) : ℤ) : ℤ) : ℝ)))
      MeasureTheory.volume 0 1 := by
    intro n x y
    have hcont : Continuous (fun α : ℝ ↦
        (ArithmeticFunction.vonMangoldt (ℓ * c * d + n) : ℂ) *
          CircleMethod.stdExp (α * (((n : ℤ) - ((c * x + d * y : ℕ) : ℤ) : ℤ) : ℝ))) := by
      fun_prop
    exact hcont.intervalIntegrable 0 1
  have hint_inner : ∀ (n x : ℕ), IntervalIntegrable (fun α : ℝ ↦
      ∑ y ∈ Finset.Icc 0 c,
        (ArithmeticFunction.vonMangoldt (ℓ * c * d + n) : ℂ) *
          CircleMethod.stdExp (α * (((n : ℤ) - ((c * x + d * y : ℕ) : ℤ) : ℤ) : ℝ)))
      MeasureTheory.volume 0 1 := by
    intro n x
    have hcont : Continuous (fun α : ℝ ↦ ∑ y ∈ Finset.Icc 0 c,
        (ArithmeticFunction.vonMangoldt (ℓ * c * d + n) : ℂ) *
          CircleMethod.stdExp (α * (((n : ℤ) - ((c * x + d * y : ℕ) : ℤ) : ℤ) : ℝ))) := by
      fun_prop
    exact hcont.intervalIntegrable 0 1
  have hint_mid : ∀ n : ℕ, IntervalIntegrable (fun α : ℝ ↦
      ∑ x ∈ Finset.Icc 0 d, ∑ y ∈ Finset.Icc 0 c,
        (ArithmeticFunction.vonMangoldt (ℓ * c * d + n) : ℂ) *
          CircleMethod.stdExp (α * (((n : ℤ) - ((c * x + d * y : ℕ) : ℤ) : ℤ) : ℝ)))
      MeasureTheory.volume 0 1 := by
    intro n
    have hcont : Continuous (fun α : ℝ ↦ ∑ x ∈ Finset.Icc 0 d, ∑ y ∈ Finset.Icc 0 c,
        (ArithmeticFunction.vonMangoldt (ℓ * c * d + n) : ℂ) *
          CircleMethod.stdExp (α * (((n : ℤ) - ((c * x + d * y : ℕ) : ℤ) : ℤ) : ℝ))) := by
      fun_prop
    exact hcont.intervalIntegrable 0 1
  rw [intervalIntegral.integral_finsetSum fun n _ ↦ hint_mid n]
  calc
    ((ellPsi ℓ c d : ℝ) : ℂ)
      = ((∑ x ∈ Finset.Icc 0 d, ∑ y ∈ Finset.Icc 0 c,
          if c * x + d * y ≤ g then
            ArithmeticFunction.vonMangoldt (ℓ * c * d + (c * x + d * y))
          else 0 : ℝ) : ℂ) := by
          rw [ellPsi_eq_sum_pair_ite hc hcd hcop]
    _ = ∑ x ∈ Finset.Icc 0 d, ∑ y ∈ Finset.Icc 0 c,
          if c * x + d * y ≤ g then
            (ArithmeticFunction.vonMangoldt (ℓ * c * d + (c * x + d * y)) : ℂ)
          else 0 := by
          push_cast
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
          split_ifs <;> simp
    _ = ∑ n ∈ Finset.Icc 0 g, ∑ x ∈ Finset.Icc 0 d, ∑ y ∈ Finset.Icc 0 c,
          if n = c * x + d * y then
            (ArithmeticFunction.vonMangoldt (ℓ * c * d + n) : ℂ)
          else 0 := by
          symm
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [Finset.sum_ite_eq']
          by_cases hle : c * x + d * y ≤ g
          · have hmem : c * x + d * y ∈ Finset.Icc 0 g := Finset.mem_Icc.mpr ⟨Nat.zero_le _, hle⟩
            simp [hle, hmem]
          · have hnot : c * x + d * y ∉ Finset.Icc 0 g := fun hmem ↦ hle (Finset.mem_Icc.mp hmem).2
            simp [hle, hnot]
    _ = ∑ n ∈ Finset.Icc 0 g, ∑ x ∈ Finset.Icc 0 d, ∑ y ∈ Finset.Icc 0 c,
          ∫ α in (0 : ℝ)..1,
            (ArithmeticFunction.vonMangoldt (ℓ * c * d + n) : ℂ) *
              CircleMethod.stdExp (α * (((n : ℤ) - ((c * x + d * y : ℕ) : ℤ) : ℤ) : ℝ)) := by
          refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun x _ ↦
            Finset.sum_congr rfl fun y _ ↦ ?_
          rw [intervalIntegral.integral_const_mul, integral_stdExp_intCast_mul]
          split_ifs with h1 h2
          · exact (mul_one _).symm
          · exfalso
            exact h2 (by omega)
          · exfalso
            exact h1 (by omega)
          · exact (mul_zero _).symm
    _ = ∑ n ∈ Finset.Icc 0 g, ∫ α in (0 : ℝ)..1,
          ∑ x ∈ Finset.Icc 0 d, ∑ y ∈ Finset.Icc 0 c,
            (ArithmeticFunction.vonMangoldt (ℓ * c * d + n) : ℂ) *
              CircleMethod.stdExp (α * (((n : ℤ) - ((c * x + d * y : ℕ) : ℤ) : ℤ) : ℝ)) := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          have h1 : ∑ x ∈ Finset.Icc 0 d, ∑ y ∈ Finset.Icc 0 c,
                ∫ α in (0 : ℝ)..1,
                  (ArithmeticFunction.vonMangoldt (ℓ * c * d + n) : ℂ) *
                    CircleMethod.stdExp
                      (α * (((n : ℤ) - ((c * x + d * y : ℕ) : ℤ) : ℤ) : ℝ)) =
              ∑ x ∈ Finset.Icc 0 d, ∫ α in (0 : ℝ)..1, ∑ y ∈ Finset.Icc 0 c,
                (ArithmeticFunction.vonMangoldt (ℓ * c * d + n) : ℂ) *
                  CircleMethod.stdExp
                    (α * (((n : ℤ) - ((c * x + d * y : ℕ) : ℤ) : ℤ) : ℝ)) :=
            Finset.sum_congr rfl fun x _ ↦
              (intervalIntegral.integral_finsetSum fun y _ ↦ hint_fn n x y).symm
          rw [h1, ← intervalIntegral.integral_finsetSum fun x _ ↦ hint_inner n x]

/-! ### Shifted Farey major and minor arc dissection -/

/-- Individual shifted Farey major arc $[a/q - Q/(qg), a/q + Q/(qg)]$. -/
noncomputable def shiftedMajorArc (q a g : ℕ) (Q : ℝ) : Set ℝ :=
  Set.Icc ((a : ℝ) / q - Q / ((q : ℝ) * g)) ((a : ℝ) / q + Q / ((q : ℝ) * g))

/-- Definitional equality for `shiftedMajorArc`. -/
theorem shiftedMajorArc_def (q a g : ℕ) (Q : ℝ) :
    shiftedMajorArc q a g Q =
      Set.Icc ((a : ℝ) / q - Q / ((q : ℝ) * g)) ((a : ℝ) / q + Q / ((q : ℝ) * g)) :=
  rfl

/-- Membership characterization for `shiftedMajorArc`. -/
@[simp, grind =]
theorem mem_shiftedMajorArc_iff {q a g : ℕ} {Q α : ℝ} :
    α ∈ shiftedMajorArc q a g Q ↔
      (a : ℝ) / q - Q / ((q : ℝ) * g) ≤ α ∧ α ≤ (a : ℝ) / q + Q / ((q : ℝ) * g) :=
  Iff.rfl

/-- Every shifted major arc is measurable. -/
theorem measurableSet_shiftedMajorArc (q a g : ℕ) (Q : ℝ) :
    MeasurableSet (shiftedMajorArc q a g Q) :=
  measurableSet_Icc

/-- Union of all shifted reduced Farey major arcs up to denominator $\lfloor Q \rfloor_+$. -/
noncomputable def shiftedMajorArcUnion (g : ℕ) (Q : ℝ) : Set ℝ :=
  ⋃ q ∈ Finset.Icc 1 ⌊Q⌋₊, ⋃ a ∈ (Finset.Icc 1 q).filter (fun a ↦ Nat.Coprime a q),
    shiftedMajorArc q a g Q

/-- Definitional equality for `shiftedMajorArcUnion`. -/
theorem shiftedMajorArcUnion_def (g : ℕ) (Q : ℝ) :
    shiftedMajorArcUnion g Q =
      ⋃ q ∈ Finset.Icc 1 ⌊Q⌋₊, ⋃ a ∈ (Finset.Icc 1 q).filter (fun a ↦ Nat.Coprime a q),
        shiftedMajorArc q a g Q :=
  rfl

/-- Membership characterization for `shiftedMajorArcUnion`. -/
theorem mem_shiftedMajorArcUnion_iff {g : ℕ} {Q α : ℝ} :
    α ∈ shiftedMajorArcUnion g Q ↔
      ∃ q ∈ Finset.Icc 1 ⌊Q⌋₊, ∃ a ∈ Finset.Icc 1 q,
        Nat.Coprime a q ∧ α ∈ shiftedMajorArc q a g Q := by
  simp only [shiftedMajorArcUnion_def, Set.mem_iUnion, Finset.mem_filter, exists_prop]
  exact ⟨fun ⟨q, hq, a, ⟨ha, hcop⟩, hα⟩ ↦ ⟨q, hq, a, ha, hcop, hα⟩,
    fun ⟨q, hq, a, ha, hcop, hα⟩ ↦ ⟨q, hq, a, ⟨ha, hcop⟩, hα⟩⟩

/-- Measurability of `shiftedMajorArcUnion`. -/
theorem measurableSet_shiftedMajorArcUnion (g : ℕ) (Q : ℝ) :
    MeasurableSet (shiftedMajorArcUnion g Q) :=
  Finset.measurableSet_biUnion _ fun q _ ↦
    Finset.measurableSet_biUnion _ fun a _ ↦ measurableSet_shiftedMajorArc q a g Q

/-- Shifted Farey minor arcs $\mathfrak{m}(Q) = [(Q+1)/g, 1 + (Q+1)/g] \setminus
\mathfrak{M}(Q)$. -/
noncomputable def shiftedMinorArcs (g : ℕ) (Q : ℝ) : Set ℝ :=
  Set.Icc ((Q + 1) / (g : ℝ)) (1 + (Q + 1) / (g : ℝ)) \ shiftedMajorArcUnion g Q

/-- Definitional equality for `shiftedMinorArcs`. -/
theorem shiftedMinorArcs_def (g : ℕ) (Q : ℝ) :
    shiftedMinorArcs g Q =
      Set.Icc ((Q + 1) / (g : ℝ)) (1 + (Q + 1) / (g : ℝ)) \ shiftedMajorArcUnion g Q :=
  rfl

/-- Membership characterization for `shiftedMinorArcs`. -/
@[simp, grind =]
theorem mem_shiftedMinorArcs_iff {g : ℕ} {Q α : ℝ} :
    α ∈ shiftedMinorArcs g Q ↔
      α ∈ Set.Icc ((Q + 1) / (g : ℝ)) (1 + (Q + 1) / (g : ℝ)) ∧ α ∉ shiftedMajorArcUnion g Q :=
  Iff.rfl

/-- Measurability of `shiftedMinorArcs`. -/
theorem measurableSet_shiftedMinorArcs (g : ℕ) (Q : ℝ) :
    MeasurableSet (shiftedMinorArcs g Q) :=
  measurableSet_Icc.diff (measurableSet_shiftedMajorArcUnion g Q)

/-- Minor arcs lie in the shifted unit interval $[(Q + 1)/g, 1 + (Q + 1)/g]$. -/
theorem shiftedMinorArcs_subset_Icc (g : ℕ) (Q : ℝ) :
    shiftedMinorArcs g Q ⊆ Set.Icc ((Q + 1) / (g : ℝ)) (1 + (Q + 1) / (g : ℝ)) :=
  Set.sdiff_subset

/-- Parameter consequence of $8 \le c < d$ and $1 \le Q < c^{1/3}$: both $Q^2 + 2Q \le g_0(c, d)$
and $2 Q^2 + Q < g_0(c, d)$ hold. -/
theorem shiftedArc_param_bounds {c d : ℕ} {Q : ℝ} (hc : 8 ≤ c) (hcd : c < d)
    (hQ : 1 ≤ Q) (hQc : Q < (c : ℝ) ^ (1 / 3 : ℝ)) :
    Q ^ 2 + 2 * Q ≤ (ellFrobenius 0 c d : ℝ) ∧ 2 * Q ^ 2 + Q < (ellFrobenius 0 c d : ℝ) := by
  have hc_pos : (0 : ℝ) < c := by positivity
  have hQ_pos : 0 < Q := by linarith
  have hQ3_lt_c : Q ^ 3 < (c : ℝ) := by
    have hpow : Q ^ (3 : ℕ) < ((c : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) :=
      pow_lt_pow_left₀ hQc hQ_pos.le (by norm_num)
    have hcr : ((c : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = (c : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hc_pos.le]
      norm_num
    linarith
  have hQ2_lt_c : Q ^ 2 < (c : ℝ) := by
    have : Q ^ 2 ≤ Q ^ 3 := by nlinarith
    linarith
  have hg_lb : ((c - 2 : ℕ) : ℝ) * (d : ℝ) ≤ (ellFrobenius 0 c d : ℝ) := by
    have hnat : (c - 2) * d ≤ ellFrobenius 0 c d := by
      rw [ellFrobenius_zero_def]
      have hmul : (c - 2) * d + 2 * d = c * d := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      omega
    exact_mod_cast hnat
  have hsub : ((c - 2 : ℕ) : ℝ) = (c : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
  have hd_ge : (c : ℝ) + 1 ≤ d := by exact_mod_cast (show c + 1 ≤ d from hcd)
  have hc8 : (8 : ℝ) ≤ c := by exact_mod_cast hc
  have h3c_le_g : 3 * (c : ℝ) ≤ (ellFrobenius 0 c d : ℝ) := by
    rw [hsub] at hg_lb
    nlinarith
  have hQ_lt_c : Q < (c : ℝ) := by
    have : Q ≤ Q ^ 2 := by nlinarith
    linarith
  exact ⟨by linarith, by linarith⟩

/-- Inclusion $\mathfrak{M}(Q) \subseteq [(Q + 1)/g, 1 + (Q + 1)/g]$ whenever $Q \ge 1$ and
$Q^2 + 2 Q \le g$. -/
theorem shiftedMajorArcUnion_subset_Icc {g : ℕ} {Q : ℝ} (hg : 1 ≤ g) (hQ : 1 ≤ Q)
    (hQg : Q ^ 2 + 2 * Q ≤ (g : ℝ)) :
    shiftedMajorArcUnion g Q ⊆ Set.Icc ((Q + 1) / (g : ℝ)) (1 + (Q + 1) / (g : ℝ)) := by
  intro α hα
  rcases mem_shiftedMajorArcUnion_iff.mp hα with ⟨q, hq, a, ha, _, hmem⟩
  rw [Finset.mem_Icc] at hq ha
  rw [mem_shiftedMajorArc_iff] at hmem
  have hg_pos : (0 : ℝ) < g := Nat.cast_pos.mpr hg
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq.1
  have hq_le_Q : (q : ℝ) ≤ Q := (Nat.cast_le.mpr hq.2).trans (Nat.floor_le (by linarith))
  have hq1_le : (1 : ℝ) ≤ q := by exact_mod_cast hq.1
  have ha1_le : (1 : ℝ) ≤ a := by exact_mod_cast ha.1
  have ha_le_q : (a : ℝ) ≤ q := by exact_mod_cast ha.2
  have hlo : (Q + 1) / (g : ℝ) ≤ (a : ℝ) / q - Q / ((q : ℝ) * g) := by
    have hq_bound : (q : ℝ) * (Q + 1) + Q ≤ (g : ℝ) := by
      have : (q : ℝ) * (Q + 1) ≤ Q * (Q + 1) := mul_le_mul_of_nonneg_right hq_le_Q (by linarith)
      linarith
    have hdiff : (a : ℝ) / q - Q / ((q : ℝ) * g) - (Q + 1) / g ≥
        ((1 : ℝ) * g - Q - q * (Q + 1)) / ((q : ℝ) * g) := by
      have h1 : (1 : ℝ) / q ≤ (a : ℝ) / q := div_le_div_of_nonneg_right ha1_le hq_pos.le
      have heq : (1 : ℝ) / q - Q / ((q : ℝ) * g) - (Q + 1) / g =
          ((1 : ℝ) * g - Q - q * (Q + 1)) / ((q : ℝ) * g) := by
        field_simp [hq_pos.ne', hg_pos.ne']
      linarith
    have hnum_nn : 0 ≤ ((1 : ℝ) * g - Q - q * (Q + 1)) / ((q : ℝ) * g) :=
      div_nonneg (by linarith) (by positivity)
    linarith
  have hhi : (a : ℝ) / q + Q / ((q : ℝ) * g) ≤ 1 + (Q + 1) / (g : ℝ) := by
    have haq_le1 : (a : ℝ) / q ≤ 1 := (div_le_one hq_pos).mpr ha_le_q
    have hqg : Q / ((q : ℝ) * g) ≤ (Q + 1) / (g : ℝ) := by
      have hq_ge : (g : ℝ) ≤ (q : ℝ) * g := le_mul_of_one_le_left hg_pos.le hq1_le
      calc
        Q / ((q : ℝ) * g) ≤ Q / g := div_le_div_of_nonneg_left (by linarith) hg_pos hq_ge
        _ ≤ (Q + 1) / g := div_le_div_of_nonneg_right (by linarith) hg_pos.le
    linarith
  exact ⟨hlo.trans hmem.1, hmem.2.trans hhi⟩

/-- Pairwise disjointness of individual shifted reduced major arcs whenever $2 Q^2 < g$. -/
theorem disjoint_shiftedMajorArc {g q q' a a' : ℕ} {Q : ℝ}
    (hq : q ∈ Finset.Icc 1 ⌊Q⌋₊) (hq' : q' ∈ Finset.Icc 1 ⌊Q⌋₊)
    (ha : a ∈ Finset.Icc 1 q) (ha' : a' ∈ Finset.Icc 1 q')
    (hcop : Nat.Coprime a q) (hcop' : Nat.Coprime a' q')
    (hg : 1 ≤ g) (hQ : 1 ≤ Q) (h2Q : 2 * Q ^ 2 < (g : ℝ)) (hne : (q, a) ≠ (q', a')) :
    Disjoint (shiftedMajorArc q a g Q) (shiftedMajorArc q' a' g Q) := by
  rw [Finset.mem_Icc] at hq hq' ha ha'
  rw [Set.disjoint_left]
  intro α hα hα'
  rw [mem_shiftedMajorArc_iff] at hα hα'
  have hg_pos : (0 : ℝ) < g := Nat.cast_pos.mpr hg
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq.1
  have hq'_pos : (0 : ℝ) < q' := Nat.cast_pos.mpr hq'.1
  have hq_le_Q : (q : ℝ) ≤ Q := (Nat.cast_le.mpr hq.2).trans (Nat.floor_le (by linarith))
  have hq'_le_Q : (q' : ℝ) ≤ Q := (Nat.cast_le.mpr hq'.2).trans (Nat.floor_le (by linarith))
  have hspac := CircleMethod.inv_mul_le_distInt_div_sub_div
    hq.1 hq'.1 ha.1 ha.2 ha'.1 ha'.2 hcop hcop' hne
  have hdist_le : Real.distInt ((a : ℝ) / q - (a' : ℝ) / q') ≤ |(a : ℝ) / q - (a' : ℝ) / q'| := by
    simpa using Real.distInt_le_abs_sub_int ((a : ℝ) / q - (a' : ℝ) / q') 0
  have habs_le : |(a : ℝ) / q - (a' : ℝ) / q'| ≤ Q / ((q : ℝ) * g) + Q / ((q' : ℝ) * g) := by
    have h1 : |α - (a : ℝ) / q| ≤ Q / ((q : ℝ) * g) := abs_le.mpr ⟨by linarith, by linarith⟩
    have h2 : |α - (a' : ℝ) / q'| ≤ Q / ((q' : ℝ) * g) := abs_le.mpr ⟨by linarith, by linarith⟩
    calc
      |(a : ℝ) / q - (a' : ℝ) / q'|
          = |-(α - (a : ℝ) / q) + (α - (a' : ℝ) / q')| := by ring_nf
      _ ≤ |-(α - (a : ℝ) / q)| + |α - (a' : ℝ) / q'| := abs_add_le _ _
      _ = |α - (a : ℝ) / q| + |α - (a' : ℝ) / q'| := by rw [abs_neg]
      _ ≤ Q / ((q : ℝ) * g) + Q / ((q' : ℝ) * g) := add_le_add h1 h2
  have hsum_lt : Q / ((q : ℝ) * g) + Q / ((q' : ℝ) * g) < 1 / ((q : ℝ) * q') := by
    have hcomb : Q / ((q : ℝ) * g) + Q / ((q' : ℝ) * g) =
        (Q * ((q : ℝ) + q')) / ((q : ℝ) * q' * g) := by
      field_simp [hq_pos.ne', hq'_pos.ne', hg_pos.ne']
      ring
    have hnum_lt : Q * ((q : ℝ) + q') < g := by
      have h1 : Q * ((q : ℝ) + q') ≤ Q * (Q + Q) :=
        mul_le_mul_of_nonneg_left (add_le_add hq_le_Q hq'_le_Q) (by linarith)
      linarith
    rw [hcomb, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos hq_pos hq'_pos]
  linarith

/-- Decomposition of the circle-method integral `ellPsi ℓ c d` into shifted major and minor arcs. -/
theorem integral_fSum_mul_hSum_neg_eq_major_add_minor {ℓ c d : ℕ} {Q : ℝ}
    (hc : 8 ≤ c) (hcd : c < d) (hcop : Nat.Coprime c d)
    (hQ : 1 ≤ Q) (hQc : Q < (c : ℝ) ^ (1 / 3 : ℝ)) :
    ((ellPsi ℓ c d : ℝ) : ℂ) =
      (∫ α in shiftedMajorArcUnion (ellFrobenius 0 c d) Q,
          fSum ℓ c d α * hSum c d (-α)) +
        (∫ α in shiftedMinorArcs (ellFrobenius 0 c d) Q,
          fSum ℓ c d α * hSum c d (-α)) := by
  set g : ℕ := ellFrobenius 0 c d
  have hg1 : 1 ≤ g := one_le_ellFrobenius_zero (by omega) hcd
  have hbounds := shiftedArc_param_bounds hc hcd hQ hQc
  have hsub : shiftedMajorArcUnion g Q ⊆ Set.Icc ((Q + 1) / (g : ℝ)) (1 + (Q + 1) / (g : ℝ)) :=
    shiftedMajorArcUnion_subset_Icc hg1 hQ hbounds.1
  let F : ℝ → ℂ := fun α ↦ fSum ℓ c d α * hSum c d (-α)
  have hF_per : Function.Periodic F 1 := by
    intro α
    dsimp [F]
    have hf : fSum ℓ c d (α + 1) = fSum ℓ c d α := fSum_periodic ℓ c d α
    have hh : hSum c d (-(α + 1)) = hSum c d (-α) := by
      rw [show -(α + 1) = (-α - 1 : ℝ) by ring]
      exact (hSum_periodic c d (-α - 1)).symm.trans (by ring_nf)
    rw [hf, hh]
  have hF_cont : Continuous F :=
    (continuous_fSum ℓ c d).mul ((continuous_hSum c d).comp continuous_neg)
  have hper_int : ∫ α in (0 : ℝ)..1, F α =
      ∫ α in ((Q + 1) / (g : ℝ))..(1 + (Q + 1) / (g : ℝ)), F α := by
    simpa [add_comm] using hF_per.intervalIntegral_add_eq 0 ((Q + 1) / (g : ℝ))
  have hle_ab : ((Q + 1) / (g : ℝ)) ≤ 1 + (Q + 1) / (g : ℝ) := by linarith
  have hioc_eq : ∫ α in ((Q + 1) / (g : ℝ))..(1 + (Q + 1) / (g : ℝ)), F α =
      ∫ α in Set.Icc ((Q + 1) / (g : ℝ)) (1 + (Q + 1) / (g : ℝ)), F α := by
    rw [intervalIntegral.integral_of_le hle_ab, MeasureTheory.integral_Icc_eq_integral_Ioc]
  have hint_Icc : MeasureTheory.IntegrableOn F
      (Set.Icc ((Q + 1) / (g : ℝ)) (1 + (Q + 1) / (g : ℝ))) MeasureTheory.volume :=
    hF_cont.integrableOn_Icc
  have hint_maj : MeasureTheory.IntegrableOn F (shiftedMajorArcUnion g Q) MeasureTheory.volume :=
    hint_Icc.mono_set hsub
  have hint_min : MeasureTheory.IntegrableOn F (shiftedMinorArcs g Q) MeasureTheory.volume :=
    hint_Icc.mono_set (shiftedMinorArcs_subset_Icc g Q)
  have hunion : shiftedMajorArcUnion g Q ∪ shiftedMinorArcs g Q =
      Set.Icc ((Q + 1) / (g : ℝ)) (1 + (Q + 1) / (g : ℝ)) :=
    Set.union_sdiff_cancel hsub
  have hdisj : Disjoint (shiftedMajorArcUnion g Q) (shiftedMinorArcs g Q) :=
    disjoint_sdiff_self_right
  rw [ellPsi_eq_integral_fSum_mul_hSum_neg (by omega) hcd hcop]
  change ∫ α in (0 : ℝ)..1, F α =
    (∫ α in shiftedMajorArcUnion g Q, F α) + ∫ α in shiftedMinorArcs g Q, F α
  rw [hper_int, hioc_eq, ← hunion]
  exact MeasureTheory.setIntegral_union hdisj (measurableSet_shiftedMinorArcs g Q) hint_maj hint_min

/-- Decomposing the major-arc integral over `shiftedMajorArcUnion g Q` into the centered sum over
$1 \le q \le \lfloor Q \rfloor_+$ and $\gcd(a, q) = 1$ with $|\theta| \le Q/(qg)$. -/
theorem integral_shiftedMajorArcUnion_eq_sum {ℓ c d : ℕ} {Q : ℝ}
    (hc : 8 ≤ c) (hcd : c < d) (hQ : 1 ≤ Q) (hQc : Q < (c : ℝ) ^ (1 / 3 : ℝ)) :
    ∫ α in shiftedMajorArcUnion (ellFrobenius 0 c d) Q, fSum ℓ c d α * hSum c d (-α) =
      ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, ∑ a ∈ (Finset.Icc 1 q).filter (fun a ↦ Nat.Coprime a q),
        ∫ θ in (-Q / ((q : ℝ) * (ellFrobenius 0 c d : ℝ)))..
            (Q / ((q : ℝ) * (ellFrobenius 0 c d : ℝ))),
          fSum ℓ c d ((a : ℝ) / q + θ) * hSum c d (-(a : ℝ) / q - θ) := by
  set g : ℕ := ellFrobenius 0 c d
  have hg1 : 1 ≤ g := one_le_ellFrobenius_zero (by omega) hcd
  have hbounds := shiftedArc_param_bounds hc hcd hQ hQc
  have h2Q : 2 * Q ^ 2 < (g : ℝ) := by linarith [hbounds.2]
  let F : ℝ → ℂ := fun α ↦ fSum ℓ c d α * hSum c d (-α)
  have hF_cont : Continuous F :=
    (continuous_fSum ℓ c d).mul ((continuous_hSum c d).comp continuous_neg)
  have hint_arc : ∀ q a, MeasureTheory.IntegrableOn F (shiftedMajorArc q a g Q)
      MeasureTheory.volume := fun q a ↦ hF_cont.integrableOn_Icc
  have hdisj_inner : ∀ q ∈ Finset.Icc 1 ⌊Q⌋₊,
      ((Finset.Icc 1 q).filter (fun a ↦ Nat.Coprime a q) : Set ℕ).PairwiseDisjoint
        (fun a ↦ shiftedMajorArc q a g Q) := by
    intro q hq a₁ ha₁ a₂ ha₂ hne
    rw [Finset.mem_coe, Finset.mem_filter] at ha₁ ha₂
    exact disjoint_shiftedMajorArc hq hq ha₁.1 ha₂.1 ha₁.2 ha₂.2 hg1 hQ h2Q
      (fun h ↦ hne (Prod.mk.inj h).2)
  have hdisj_outer : (Finset.Icc 1 ⌊Q⌋₊ : Set ℕ).PairwiseDisjoint
      (fun q ↦ ⋃ a ∈ (Finset.Icc 1 q).filter (fun a ↦ Nat.Coprime a q),
        shiftedMajorArc q a g Q) := by
    intro q₁ hq₁ q₂ hq₂ hne
    rw [Finset.mem_coe] at hq₁ hq₂
    refine Set.disjoint_iUnion₂_left.mpr fun a₁ ha₁ ↦ Set.disjoint_iUnion₂_right.mpr fun a₂ ha₂ ↦ ?_
    rw [Finset.mem_filter] at ha₁ ha₂
    exact disjoint_shiftedMajorArc hq₁ hq₂ ha₁.1 ha₂.1 ha₁.2 ha₂.2 hg1 hQ h2Q
      (fun h ↦ hne (Prod.mk.inj h).1)
  have hint_mid : ∀ q ∈ Finset.Icc 1 ⌊Q⌋₊,
      MeasureTheory.IntegrableOn F
        (⋃ a ∈ (Finset.Icc 1 q).filter (fun a ↦ Nat.Coprime a q), shiftedMajorArc q a g Q)
        MeasureTheory.volume := fun q _ ↦
    (MeasureTheory.integrableOn_finset_iUnion).mpr fun a _ ↦ hint_arc q a
  have houter :
      ∫ α in shiftedMajorArcUnion g Q, F α =
        ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊,
          ∫ α in ⋃ a ∈ (Finset.Icc 1 q).filter (fun a ↦ Nat.Coprime a q),
            shiftedMajorArc q a g Q, F α := by
    rw [shiftedMajorArcUnion_def]
    exact MeasureTheory.integral_biUnion_finset (Finset.Icc 1 ⌊Q⌋₊)
      (fun q _ ↦ Finset.measurableSet_biUnion _ fun a _ ↦ measurableSet_shiftedMajorArc q a g Q)
      hdisj_outer hint_mid
  change ∫ α in shiftedMajorArcUnion g Q, F α = _
  rw [houter]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  have hinner :
      ∫ α in ⋃ a ∈ (Finset.Icc 1 q).filter (fun a ↦ Nat.Coprime a q),
          shiftedMajorArc q a g Q, F α =
        ∑ a ∈ (Finset.Icc 1 q).filter (fun a ↦ Nat.Coprime a q),
          ∫ α in shiftedMajorArc q a g Q, F α :=
    MeasureTheory.integral_biUnion_finset ((Finset.Icc 1 q).filter (fun a ↦ Nat.Coprime a q))
      (fun a _ ↦ measurableSet_shiftedMajorArc q a g Q) (hdisj_inner q hq)
      (fun a _ ↦ hint_arc q a)
  rw [hinner]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hshift : ∫ θ in (-Q / ((q : ℝ) * (g : ℝ)))..(Q / ((q : ℝ) * (g : ℝ))),
        F ((a : ℝ) / q + θ) =
      ∫ α in ((a : ℝ) / q - Q / ((q : ℝ) * (g : ℝ)))..
          ((a : ℝ) / q + Q / ((q : ℝ) * (g : ℝ))), F α := by
    simp [sub_eq_add_neg, neg_div]
  have hIcc_eq : ∫ α in ((a : ℝ) / q - Q / ((q : ℝ) * (g : ℝ)))..
        ((a : ℝ) / q + Q / ((q : ℝ) * (g : ℝ))), F α =
      ∫ α in shiftedMajorArc q a g Q, F α := by
    have hq_nn : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    have hg_nn : (0 : ℝ) ≤ g := Nat.cast_nonneg g
    have hQ_nn : 0 ≤ Q := by linarith
    have hnonneg : 0 ≤ Q / ((q : ℝ) * (g : ℝ)) := by positivity
    have hle_arc : (a : ℝ) / q - Q / ((q : ℝ) * (g : ℝ)) ≤
        (a : ℝ) / q + Q / ((q : ℝ) * (g : ℝ)) := by linarith
    rw [intervalIntegral.integral_of_le hle_arc, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
      shiftedMajorArc_def]
  rw [← hIcc_eq, ← hshift]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  dsimp [F]
  rw [show -((a : ℝ) / q + θ) = -(a : ℝ) / q - θ by ring]

/-! ### Minor-arc Vinogradov bridge and integral estimate -/

/-- Relating `‖fSum ℓ c d α‖` to Vinogradov's prime exponential sum `CircleMethod.primeExpSum`. -/
theorem norm_fSum_le_primeExpSum_add {ℓ c d : ℕ} (hc : 1 < c) (hcd : c < d)
    (hcop : Nat.Coprime c d) (α : ℝ) :
    ‖fSum ℓ c d α‖ ≤
      ‖CircleMethod.primeExpSum ((ℓ * c * d + ellFrobenius 0 c d : ℕ) : ℝ) α‖ +
        ‖CircleMethod.primeExpSum ((ℓ * c * d : ℕ) : ℝ) α‖ := by
  set M : ℕ := ℓ * c * d
  set g : ℕ := ellFrobenius 0 c d
  have hshift : CircleMethod.stdExp (α * (M : ℝ)) * fSum ℓ c d α =
      ∑ m ∈ Finset.Ioc M (M + g),
        (ArithmeticFunction.vonMangoldt m : ℂ) * CircleMethod.stdExp ((m : ℝ) * α) := by
    rw [fSum_def, Finset.mul_sum]
    have hbij : ∑ n ∈ Finset.Icc 0 g,
          CircleMethod.stdExp (α * (M : ℝ)) *
            ((ArithmeticFunction.vonMangoldt (M + n) : ℂ) * CircleMethod.stdExp (α * (n : ℝ))) =
        ∑ m ∈ Finset.Icc M (M + g),
          (ArithmeticFunction.vonMangoldt m : ℂ) * CircleMethod.stdExp ((m : ℝ) * α) := by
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
    rw [hbij]
    have hins : Finset.Icc M (M + g) = insert M (Finset.Ioc M (M + g)) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]
      omega
    have hnot : M ∉ Finset.Ioc M (M + g) := by simp
    rw [hins, Finset.sum_insert hnot, vonMangoldt_ell_mul_c_mul_d hc hcd hcop,
      Complex.ofReal_zero, zero_mul, zero_add]
  have hdiff :
      ∑ m ∈ Finset.Ioc M (M + g),
          (ArithmeticFunction.vonMangoldt m : ℂ) * CircleMethod.stdExp ((m : ℝ) * α) =
        CircleMethod.primeExpSum ((M + g : ℕ) : ℝ) α -
          CircleMethod.primeExpSum (M : ℝ) α := by
    rw [CircleMethod.primeExpSum_def, CircleMethod.primeExpSum_def, Nat.floor_natCast,
      Nat.floor_natCast]
    rcases Nat.eq_zero_or_pos M with hM0 | hM_pos
    · rw [hM0, zero_add]
      have hIcc0 : Finset.Icc 1 0 = ∅ := by decide
      have hIoc_eq : Finset.Ioc 0 g = Finset.Icc 1 g := by
        ext m
        simp only [Finset.mem_Ioc, Finset.mem_Icc]
        omega
      rw [hIcc0, Finset.sum_empty, sub_zero, hIoc_eq]
    · have hpart : Finset.Icc 1 (M + g) = Finset.Icc 1 M ∪ Finset.Ioc M (M + g) := by
        ext m
        simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
        omega
      have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Ioc M (M + g)) := by
        rw [Finset.disjoint_left]
        intro m hm1 hm2
        rw [Finset.mem_Icc] at hm1
        rw [Finset.mem_Ioc] at hm2
        omega
      rw [hpart, Finset.sum_union hdisj, add_sub_cancel_left]
  calc
    ‖fSum ℓ c d α‖ = ‖CircleMethod.stdExp (α * (M : ℝ)) * fSum ℓ c d α‖ := by
      rw [norm_mul, CircleMethod.norm_stdExp, one_mul]
    _ = ‖CircleMethod.primeExpSum ((M + g : ℕ) : ℝ) α -
          CircleMethod.primeExpSum (M : ℝ) α‖ := by
        rw [hshift, hdiff]
    _ ≤ ‖CircleMethod.primeExpSum ((M + g : ℕ) : ℝ) α‖ +
          ‖CircleMethod.primeExpSum (M : ℝ) α‖ := norm_sub_le _ _

private noncomputable def wrapUnit (α : ℝ) : ℝ :=
  if α < 1 then α else α - 1

private lemma wrapUnit_mem_minorArcs {c d : ℕ} {Q α : ℝ} (hc : 8 ≤ c) (hcd : c < d)
    (hQ : 1 ≤ Q) (hQc : Q < (c : ℝ) ^ (1 / 3 : ℝ))
    (hα : α ∈ shiftedMinorArcs (ellFrobenius 0 c d) Q) :
    wrapUnit α ∈ CircleMethod.minorArcs ⌊Q⌋₊ ((ellFrobenius 0 c d : ℝ) / Q) := by
  set g : ℕ := ellFrobenius 0 c d
  have hg5 : 5 ≤ g := five_le_ellFrobenius_zero (by omega) hcd
  have hg_pos : (0 : ℝ) < g := Nat.cast_pos.mpr (by omega)
  have hQ_pos : 0 < Q := by linarith
  have hbounds := shiftedArc_param_bounds hc hcd hQ hQc
  have hQp1_lt_g : Q + 1 < (g : ℝ) := by
    have : Q + 1 < Q ^ 2 + 2 * Q := by nlinarith
    linarith [hbounds.1]
  have hQp1_div_lt : (Q + 1) / (g : ℝ) < 1 := (div_lt_one hg_pos).mpr hQp1_lt_g
  have hQ_div_half : Q / (g : ℝ) < 1 / 2 := by
    rw [div_lt_div_iff₀ hg_pos two_pos]
    have : 2 * Q ≤ 2 * Q ^ 2 + Q := by nlinarith
    linarith [hbounds.2]
  have hQp1_div_half : (Q + 1) / (g : ℝ) < 1 / 2 := by
    rw [div_lt_div_iff₀ hg_pos two_pos]
    rcases lt_or_ge Q (3 / 2 : ℝ) with hQ_small | hQ_big
    · calc
        (Q + 1) * 2 < (5 : ℝ) := by linarith
        _ ≤ 1 * (g : ℝ) := by
          rw [one_mul]
          exact_mod_cast hg5
    · nlinarith [hbounds.2]
  rw [mem_shiftedMinorArcs_iff, Set.mem_Icc] at hα
  rcases hα with ⟨⟨hα_lo, hα_hi⟩, hα_not⟩
  rw [CircleMethod.mem_minorArcs_iff]
  refine ⟨?_, ?_⟩
  · dsimp [wrapUnit]
    split_ifs with hlt
    · exact ⟨le_trans (div_nonneg (by linarith) hg_pos.le) hα_lo, hlt⟩
    · push Not at hlt
      exact ⟨by linarith, by linarith⟩
  · rw [CircleMethod.mem_majorArcUnion_iff]
    rintro ⟨q, hq, a, ha, hcop, hmaj⟩
    rw [Finset.mem_Icc] at hq ha
    rw [CircleMethod.mem_majorArc_iff] at hmaj
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq.1
    have hq_le_Q : (q : ℝ) ≤ Q := (Nat.cast_le.mpr hq.2).trans (Nat.floor_le hQ_pos.le)
    have hrad_eq : 1 / ((q : ℝ) * ((g : ℝ) / Q)) = Q / ((q : ℝ) * g) := by
      field_simp [hq_pos.ne', hg_pos.ne', hQ_pos.ne']
    have hdist : Real.distInt (wrapUnit α - (a : ℝ) / q) ≤ Q / ((q : ℝ) * g) := by
      simpa only [hrad_eq] using hmaj.2
    have hrad_lt : Q / ((q : ℝ) * g) < 1 / 2 := by
      have h1 : Q / ((q : ℝ) * g) ≤ Q / g :=
        div_le_div_of_nonneg_left hQ_pos.le hg_pos (le_mul_of_one_le_left hg_pos.le
          (by exact_mod_cast hq.1))
      linarith
    have haq_lo : (1 : ℝ) / Q ≤ (a : ℝ) / q := by
      calc
        (1 : ℝ) / Q ≤ 1 / q := div_le_div_of_nonneg_left zero_le_one hq_pos hq_le_Q
        _ ≤ (a : ℝ) / q := div_le_div_of_nonneg_right (by exact_mod_cast ha.1) hq_pos.le
    have hgap : (Q + 1) / (g : ℝ) < 1 / Q - Q / ((q : ℝ) * g) := by
      have hq1 : (q : ℝ) ≥ 1 := by exact_mod_cast hq.1
      have hqg : Q / ((q : ℝ) * g) ≤ Q / g :=
        div_le_div_of_nonneg_left hQ_pos.le hg_pos (le_mul_of_one_le_left hg_pos.le hq1)
      have h1Q : (2 * Q + 1) / (g : ℝ) < 1 / Q := by
        rw [div_lt_div_iff₀ hg_pos hQ_pos]
        nlinarith [hbounds.2]
      linarith [show (Q + 1) / (g : ℝ) + Q / g = (2 * Q + 1) / g by ring]
    obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq (wrapUnit α - (a : ℝ) / q)
    rw [hm] at hdist
    by_cases hlt1 : α < 1
    · have hwrap : wrapUnit α = α := ite_eq_left_iff.mpr fun h ↦ absurd hlt1 h
      rw [hwrap] at hdist
      have hdiff_lo : -1 < α - (a : ℝ) / q := by
        have : (a : ℝ) / q ≤ 1 := (div_le_one hq_pos).mpr (by exact_mod_cast ha.2)
        have : 0 < α := lt_of_lt_of_le (div_pos (by linarith) hg_pos) hα_lo
        linarith
      have hdiff_hi : α - (a : ℝ) / q < 1 := by
        have : 0 < (a : ℝ) / q := div_pos (by exact_mod_cast ha.1) hq_pos
        linarith
      have hm_cases : m = -1 ∨ m = 0 ∨ m = 1 := by
        have hm_lo : (-1 : ℤ) ≤ m := by
          by_contra! hc_lt
          have hle : (m : ℝ) ≤ -2 := by exact_mod_cast Int.le_sub_one_of_lt hc_lt
          linarith [(abs_lt.mp (hdist.trans_lt hrad_lt)).2]
        have hm_hi : m ≤ 1 := by
          by_contra! hc_gt
          have hge : (2 : ℝ) ≤ m := by exact_mod_cast hc_gt
          linarith [(abs_lt.mp (hdist.trans_lt hrad_lt)).1]
        omega
      rcases hm_cases with rfl | rfl | rfl
      · have hle_rad : α ≤ (a : ℝ) / q - 1 + Q / ((q : ℝ) * g) := by
          linarith [(abs_le.mp hdist).2]
        have haq_le1 : (a : ℝ) / q ≤ 1 := (div_le_one hq_pos).mpr (by exact_mod_cast ha.2)
        have hq_ge1 : (1 : ℝ) ≤ q := by exact_mod_cast hq.1
        have hqg : Q / ((q : ℝ) * g) ≤ Q / g :=
          div_le_div_of_nonneg_left hQ_pos.le hg_pos (le_mul_of_one_le_left hg_pos.le hq_ge1)
        have hlt_div : Q / (g : ℝ) < (Q + 1) / g :=
          div_lt_div_of_pos_right (by linarith) hg_pos
        linarith
      · apply hα_not
        refine mem_shiftedMajorArcUnion_iff.mpr ⟨q, Finset.mem_Icc.mpr hq, a,
          Finset.mem_Icc.mpr ha, hcop, ?_⟩
        rw [mem_shiftedMajorArc_iff]
        have habs := abs_le.mp hdist
        simp only [Int.cast_zero, sub_zero] at habs
        exact ⟨by linarith, by linarith⟩
      · have hge_rad : (a : ℝ) / q + 1 - Q / ((q : ℝ) * g) ≤ α := by
          linarith [(abs_le.mp hdist).1]
        linarith
    · push Not at hlt1
      have hwrap : wrapUnit α = α - 1 := ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hlt1)
      rw [hwrap] at hdist
      rcases eq_or_lt_of_le hq.1 with rfl | hq2
      · obtain rfl : a = 1 := by omega
        have hdist1 : Real.distInt (α - 1) ≤ Q / (g : ℝ) := by
          simpa [hwrap, Real.distInt_sub_one] using hmaj.2
        have hα1_half : |α - 1| ≤ 1 / 2 := by
          rw [abs_of_nonneg (by linarith)]
          linarith
        have hdist_eq : Real.distInt (α - 1) = |α - 1| := by
          obtain ⟨k, hk⟩ := Real.exists_int_distInt_eq (α - 1)
          have hlt_half : |α - 1 - (k : ℝ)| < 1 / 2 := hk ▸ hdist1.trans_lt (by simpa using hrad_lt)
          have hk0 : k = 0 := by
            by_contra hk_ne
            rcases lt_or_gt_of_ne hk_ne with hlt | hgt
            · have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
              linarith [(abs_lt.mp hlt_half).2]
            · have hk_ge : (1 : ℝ) ≤ k := by exact_mod_cast hgt
              have hα1_le : α - 1 ≤ 1 / 2 := (abs_le.mp hα1_half).2
              linarith [(abs_lt.mp hlt_half).1]
          rw [hk, hk0, Int.cast_zero, sub_zero]
        apply hα_not
        refine mem_shiftedMajorArcUnion_iff.mpr ⟨1, Finset.mem_Icc.mpr hq, 1,
          Finset.mem_Icc.mpr ha, hcop, ?_⟩
        rw [mem_shiftedMajorArc_iff]
        have habs := abs_le.mp (hdist_eq ▸ hdist1)
        simp only [Nat.cast_one, div_one, one_mul] at habs ⊢
        exact ⟨by linarith, by linarith⟩
      · have hdiff_lo : -1 ≤ α - 1 - (a : ℝ) / q := by
          have : (a : ℝ) / q ≤ 1 := (div_le_one hq_pos).mpr (by exact_mod_cast ha.2)
          linarith
        have hdiff_hi : α - 1 - (a : ℝ) / q < 1 / 2 := by
          have : 0 < (a : ℝ) / q := div_pos (by exact_mod_cast ha.1) hq_pos
          linarith
        have hm_cases : m = -1 ∨ m = 0 := by
          have hm_lo : (-1 : ℤ) ≤ m := by
            by_contra! hc_lt
            have hle : (m : ℝ) ≤ -2 := by exact_mod_cast Int.le_sub_one_of_lt hc_lt
            linarith [(abs_lt.mp (hdist.trans_lt hrad_lt)).2]
          have hm_hi : m ≤ 0 := by
            by_contra! hc_gt
            have hge : (1 : ℝ) ≤ m := by exact_mod_cast hc_gt
            linarith [(abs_lt.mp (hdist.trans_lt hrad_lt)).1]
          omega
        rcases hm_cases with rfl | rfl
        · have ha_lt_q : a < q := by
            by_contra! hge
            have ha_eq : a = q := le_antisymm ha.2 hge
            rw [ha_eq, Nat.coprime_self] at hcop
            omega
          have ha_ub : (a : ℝ) / q ≤ 1 - 1 / Q := by
            have ha1 : (a : ℝ) + 1 ≤ q := by exact_mod_cast ha_lt_q
            have h1q : (a : ℝ) / q ≤ 1 - 1 / (q : ℝ) := by
              rw [show 1 - 1 / (q : ℝ) = ((q : ℝ) - 1) / q by field_simp [hq_pos.ne']]
              exact div_le_div_of_nonneg_right (by linarith) hq_pos.le
            have h1Q : 1 / Q ≤ 1 / (q : ℝ) :=
              div_le_div_of_nonneg_left zero_le_one hq_pos hq_le_Q
            linarith
          have hle_rad : α - 1 ≤ (a : ℝ) / q - 1 + Q / ((q : ℝ) * g) := by
            linarith [(abs_le.mp hdist).2]
          linarith
        · have hge_rad : (a : ℝ) / q - Q / ((q : ℝ) * g) ≤ α - 1 := by
            linarith [(abs_le.mp hdist).1]
          linarith

/-- Minor-arc pointwise supremum estimate: for $8 \le c < d$, $\gcd(c, d) = 1$, and
$1 \le Q < c^{1/3}$, every $\alpha \in \mathfrak{m}(Q)$ satisfies
$\|f(\alpha)\| \le C_\ell \bigl(g (\log g)^4 Q^{-1/2} + g^{4/5} (\log g)^4\bigr)$. -/
theorem norm_fSum_le_of_mem_shiftedMinorArcs (ℓ : ℕ) :
    ∃ C > 0, ∀ {c d : ℕ} {Q α : ℝ}, 8 ≤ c → c < d → Nat.Coprime c d →
      1 ≤ Q → Q < (c : ℝ) ^ (1 / 3 : ℝ) →
      α ∈ shiftedMinorArcs (ellFrobenius 0 c d) Q →
        ‖fSum ℓ c d α‖ ≤ C *
          ((ellFrobenius 0 c d : ℝ) * (Real.log (ellFrobenius 0 c d : ℝ)) ^ 4 *
              Q ^ (-(1 / 2 : ℝ)) +
            (ellFrobenius 0 c d : ℝ) ^ (4 / 5 : ℝ) *
              (Real.log (ellFrobenius 0 c d : ℝ)) ^ 4) := by
  let L : ℝ := 3 * ((ℓ : ℝ) + 1)
  have hL3 : 3 ≤ L := by dsimp [L]; nlinarith
  have hL_pos : 0 < L := by linarith
  have hlogL_nn : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  let B : ℝ := 2 + Real.log L
  have hB_pos : 0 < B := by dsimp [B]; linarith
  let C : ℝ := 150 * B ^ 4 * (Real.sqrt 2 * L + Real.sqrt L + L ^ (4 / 5 : ℝ))
  refine ⟨C, by positivity, fun {c d Q α} hc hcd hcop hQ hQc hα ↦ ?_⟩
  set g : ℕ := ellFrobenius 0 c d
  have hg5 : 5 ≤ g := five_le_ellFrobenius_zero (by omega) hcd
  have hg5R : (5 : ℝ) ≤ g := by exact_mod_cast hg5
  have hg_pos : (0 : ℝ) < g := by positivity
  have hQ_pos : 0 < Q := by linarith
  have hlog_g_ge1 : 1 ≤ Real.log (g : ℝ) := by
    have hexp : Real.exp 1 ≤ (g : ℝ) := by linarith [Real.exp_one_lt_three]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hexp
  have hcd_le_3g : (c * d : ℕ) ≤ 3 * g :=
    mul_le_three_mul_ellFrobenius_zero (by omega) hcd
  have hN_le : ((ℓ * c * d + g : ℕ) : ℝ) ≤ L * (g : ℝ) := by
    have hnat : ℓ * c * d + g ≤ 3 * (ℓ + 1) * g := by
      calc
        ℓ * c * d + g = ℓ * (c * d) + g := by ring
        _ ≤ ℓ * (3 * g) + g := by gcongr
        _ ≤ 3 * (ℓ + 1) * g := by nlinarith
    dsimp [L]
    exact_mod_cast hnat
  have hwrap_mem := wrapUnit_mem_minorArcs hc hcd hQ hQc hα
  have hbounds := shiftedArc_param_bounds hc hcd hQ hQc
  have hQ_nat_ge1 : 1 ≤ ⌊Q⌋₊ := Nat.floor_pos.mpr hQ
  have hK_gt : 2 * (⌊Q⌋₊ : ℝ) < (g : ℝ) / Q := by
    have hfl_le : (⌊Q⌋₊ : ℝ) ≤ Q := Nat.floor_le hQ_pos.le
    rw [lt_div_iff₀ hQ_pos]
    nlinarith [hbounds.2]
  have hQ_half : Q / 2 ≤ (⌊Q⌋₊ : ℝ) := by
    have hlt := Nat.lt_floor_add_one Q
    have h1 : (1 : ℝ) ≤ (⌊Q⌋₊ : ℝ) := by exact_mod_cast hQ_nat_ge1
    linarith
  have hQ_rpow : (⌊Q⌋₊ : ℝ) ^ (-(1 / 2 : ℝ)) ≤ Real.sqrt 2 * Q ^ (-(1 / 2 : ℝ)) := by
    have hinv : ((⌊Q⌋₊ : ℝ) ^ (1 / 2 : ℝ))⁻¹ ≤ (Real.sqrt (Q / 2))⁻¹ := by
      have h1 : (Q / 2) ^ (1 / 2 : ℝ) ≤ (⌊Q⌋₊ : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hQ_half (by norm_num)
      rw [← Real.sqrt_eq_rpow] at h1
      exact inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) h1
    have hsqrt_div : Real.sqrt (Q / 2) = Q ^ (1 / 2 : ℝ) / Real.sqrt 2 := by
      rw [Real.sqrt_div hQ_pos.le, Real.sqrt_eq_rpow]
    have hneg_fl : (⌊Q⌋₊ : ℝ) ^ (-(1 / 2 : ℝ)) = ((⌊Q⌋₊ : ℝ) ^ (1 / 2 : ℝ))⁻¹ :=
      Real.rpow_neg (Nat.cast_nonneg _) (1 / 2)
    have hneg_Q : Q ^ (-(1 / 2 : ℝ)) = (Q ^ (1 / 2 : ℝ))⁻¹ := Real.rpow_neg hQ_pos.le (1 / 2)
    rw [hneg_fl, hneg_Q]
    rw [hsqrt_div, inv_div, div_eq_mul_inv, mul_comm] at hinv
    simpa [div_eq_mul_inv] using hinv
  have hbound_of : ∀ M : ℕ, (M : ℝ) ≤ L * (g : ℝ) →
      ‖CircleMethod.primeExpSum (M : ℝ) (wrapUnit α)‖ ≤
        (C / 2) * ((g : ℝ) * (Real.log (g : ℝ)) ^ 4 * Q ^ (-(1 / 2 : ℝ)) +
          (g : ℝ) ^ (4 / 5 : ℝ) * (Real.log (g : ℝ)) ^ 4) := by
    intro M hML
    rcases lt_or_ge M 2 with hM2_nat | hM2_nat
    · have hM_lt2 : M = 0 ∨ M = 1 := by omega
      rcases hM_lt2 with rfl | rfl
      · rw [Nat.cast_zero, CircleMethod.primeExpSum_of_lt_one (by norm_num), norm_zero]
        positivity
      · rw [Nat.cast_one, CircleMethod.primeExpSum_def, Nat.floor_one, Finset.Icc_self,
          Finset.sum_singleton, ArithmeticFunction.vonMangoldt_apply_one, Complex.ofReal_zero,
          zero_mul, norm_zero]
        positivity
    · have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM2_nat
      have hvin := CircleMethod.norm_primeExpSum_le_of_mem_minorArcs hM2 hQ_nat_ge1 hK_gt hwrap_mem
      have hlogM : 1 + Real.log (M : ℝ) ≤ B * Real.log (g : ℝ) := by
        have h1 : Real.log (M : ℝ) ≤ Real.log (L * g) :=
          Real.log_le_log (by linarith) hML
        rw [Real.log_mul hL_pos.ne' hg_pos.ne'] at h1
        dsimp [B]
        nlinarith
      have hlogM4 : (1 + Real.log (M : ℝ)) ^ 4 ≤ (B * Real.log (g : ℝ)) ^ 4 :=
        pow_le_pow_left₀ (by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ M)]) hlogM 4
      have ht1 : (M : ℝ) * (⌊Q⌋₊ : ℝ) ^ (-(1 / 2 : ℝ)) ≤
          (Real.sqrt 2 * L) * (g : ℝ) * Q ^ (-(1 / 2 : ℝ)) := by
        calc
          (M : ℝ) * (⌊Q⌋₊ : ℝ) ^ (-(1 / 2 : ℝ))
              ≤ (L * g) * (Real.sqrt 2 * Q ^ (-(1 / 2 : ℝ))) :=
                mul_le_mul hML hQ_rpow (by positivity) (by positivity)
          _ = (Real.sqrt 2 * L) * (g : ℝ) * Q ^ (-(1 / 2 : ℝ)) := by ring
      have ht2 : (M : ℝ) ^ (4 / 5 : ℝ) ≤ L ^ (4 / 5 : ℝ) * (g : ℝ) ^ (4 / 5 : ℝ) := by
        calc
          (M : ℝ) ^ (4 / 5 : ℝ) ≤ (L * g) ^ (4 / 5 : ℝ) :=
              Real.rpow_le_rpow (Nat.cast_nonneg M) hML (by norm_num)
          _ = L ^ (4 / 5 : ℝ) * (g : ℝ) ^ (4 / 5 : ℝ) :=
              Real.mul_rpow hL_pos.le hg_pos.le
      have ht3 : (M : ℝ) ^ (1 / 2 : ℝ) * ((g : ℝ) / Q) ^ (1 / 2 : ℝ) ≤
          Real.sqrt L * (g : ℝ) * Q ^ (-(1 / 2 : ℝ)) := by
        have hM_rpow : (M : ℝ) ^ (1 / 2 : ℝ) ≤ Real.sqrt L * (g : ℝ) ^ (1 / 2 : ℝ) := by
          calc
            (M : ℝ) ^ (1 / 2 : ℝ) ≤ (L * g) ^ (1 / 2 : ℝ) :=
                Real.rpow_le_rpow (Nat.cast_nonneg M) hML (by norm_num)
            _ = L ^ (1 / 2 : ℝ) * (g : ℝ) ^ (1 / 2 : ℝ) := Real.mul_rpow hL_pos.le hg_pos.le
            _ = Real.sqrt L * (g : ℝ) ^ (1 / 2 : ℝ) := by rw [Real.sqrt_eq_rpow]
        have hgQ_rpow : ((g : ℝ) / Q) ^ (1 / 2 : ℝ) =
            (g : ℝ) ^ (1 / 2 : ℝ) * Q ^ (-(1 / 2 : ℝ)) := by
          rw [div_eq_mul_inv, Real.mul_rpow hg_pos.le (inv_nonneg.mpr hQ_pos.le),
            Real.inv_rpow hQ_pos.le, ← Real.rpow_neg hQ_pos.le]
        have hgg : (g : ℝ) ^ (1 / 2 : ℝ) * (g : ℝ) ^ (1 / 2 : ℝ) = (g : ℝ) := by
          rw [← Real.rpow_add hg_pos]
          norm_num
        calc
          (M : ℝ) ^ (1 / 2 : ℝ) * ((g : ℝ) / Q) ^ (1 / 2 : ℝ)
              ≤ (Real.sqrt L * (g : ℝ) ^ (1 / 2 : ℝ)) *
                  ((g : ℝ) ^ (1 / 2 : ℝ) * Q ^ (-(1 / 2 : ℝ))) := by
                rw [hgQ_rpow]
                exact mul_le_mul_of_nonneg_right hM_rpow (by positivity)
          _ = Real.sqrt L * ((g : ℝ) ^ (1 / 2 : ℝ) * (g : ℝ) ^ (1 / 2 : ℝ)) *
                Q ^ (-(1 / 2 : ℝ)) := by ring
          _ = Real.sqrt L * (g : ℝ) * Q ^ (-(1 / 2 : ℝ)) := by rw [hgg]
      have hK : (M : ℝ) * (⌊Q⌋₊ : ℝ) ^ (-(1 / 2 : ℝ)) + (M : ℝ) ^ (4 / 5 : ℝ) +
            (M : ℝ) ^ (1 / 2 : ℝ) * ((g : ℝ) / Q) ^ (1 / 2 : ℝ) ≤
          (Real.sqrt 2 * L + Real.sqrt L + L ^ (4 / 5 : ℝ)) *
            ((g : ℝ) * Q ^ (-(1 / 2 : ℝ)) + (g : ℝ) ^ (4 / 5 : ℝ)) := by
        have h1_nn : 0 ≤ (g : ℝ) * Q ^ (-(1 / 2 : ℝ)) := by positivity
        have h2_nn : 0 ≤ (g : ℝ) ^ (4 / 5 : ℝ) := by positivity
        have ha_nn : 0 ≤ Real.sqrt 2 * L + Real.sqrt L := by positivity
        have hb_nn : 0 ≤ L ^ (4 / 5 : ℝ) := by positivity
        nlinarith
      calc
        ‖CircleMethod.primeExpSum (M : ℝ) (wrapUnit α)‖
            ≤ 75 * (1 + Real.log (M : ℝ)) ^ 4 *
                ((M : ℝ) * (⌊Q⌋₊ : ℝ) ^ (-(1 / 2 : ℝ)) + (M : ℝ) ^ (4 / 5 : ℝ) +
                  (M : ℝ) ^ (1 / 2 : ℝ) * ((g : ℝ) / Q) ^ (1 / 2 : ℝ)) := hvin
        _ ≤ 75 * (B * Real.log (g : ℝ)) ^ 4 *
              ((Real.sqrt 2 * L + Real.sqrt L + L ^ (4 / 5 : ℝ)) *
                ((g : ℝ) * Q ^ (-(1 / 2 : ℝ)) + (g : ℝ) ^ (4 / 5 : ℝ))) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hlogM4 (by positivity)) hK (by positivity)
                (by positivity)
        _ = (C / 2) * ((g : ℝ) * (Real.log (g : ℝ)) ^ 4 * Q ^ (-(1 / 2 : ℝ)) +
              (g : ℝ) ^ (4 / 5 : ℝ) * (Real.log (g : ℝ)) ^ 4) := by
            dsimp [C]
            ring
  have hf_wrap : fSum ℓ c d α = fSum ℓ c d (wrapUnit α) := by
    dsimp [wrapUnit]
    split_ifs with hlt
    · rfl
    · rw [← fSum_periodic ℓ c d (α - 1), sub_add_cancel]
  have hM1 : ((ℓ * c * d + g : ℕ) : ℝ) ≤ L * (g : ℝ) := hN_le
  have hM2 : ((ℓ * c * d : ℕ) : ℝ) ≤ L * (g : ℝ) := by
    have : ((ℓ * c * d : ℕ) : ℝ) ≤ ((ℓ * c * d + g : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_add_right _ g
    exact this.trans hN_le
  rw [hf_wrap]
  calc
    ‖fSum ℓ c d (wrapUnit α)‖
        ≤ ‖CircleMethod.primeExpSum ((ℓ * c * d + g : ℕ) : ℝ) (wrapUnit α)‖ +
            ‖CircleMethod.primeExpSum ((ℓ * c * d : ℕ) : ℝ) (wrapUnit α)‖ :=
          norm_fSum_le_primeExpSum_add (by omega) hcd hcop (wrapUnit α)
    _ ≤ (C / 2) * ((g : ℝ) * (Real.log (g : ℝ)) ^ 4 * Q ^ (-(1 / 2 : ℝ)) +
            (g : ℝ) ^ (4 / 5 : ℝ) * (Real.log (g : ℝ)) ^ 4) +
          (C / 2) * ((g : ℝ) * (Real.log (g : ℝ)) ^ 4 * Q ^ (-(1 / 2 : ℝ)) +
            (g : ℝ) ^ (4 / 5 : ℝ) * (Real.log (g : ℝ)) ^ 4) :=
          add_le_add (hbound_of (ℓ * c * d + g) hM1) (hbound_of (ℓ * c * d) hM2)
    _ = C * ((g : ℝ) * (Real.log (g : ℝ)) ^ 4 * Q ^ (-(1 / 2 : ℝ)) +
          (g : ℝ) ^ (4 / 5 : ℝ) * (Real.log (g : ℝ)) ^ 4) := by ring

/-- Minor-arc integral estimate: for $8 \le c < d$, $\gcd(c, d) = 1$, and $1 \le Q < c^{1/3}$,
$\bigl\|\int_{\mathfrak{m}(Q)} f(\alpha)\,h(-\alpha)\,\mathrm{d}\alpha\bigr\| \le
C_\ell \bigl(g (\log g)^6 Q^{-1/2} + g^{4/5} (\log g)^6\bigr)$. -/
theorem norm_integral_shiftedMinorArcs_le (ℓ : ℕ) :
    ∃ C > 0, ∀ {c d : ℕ} {Q : ℝ}, 8 ≤ c → c < d → Nat.Coprime c d →
      1 ≤ Q → Q < (c : ℝ) ^ (1 / 3 : ℝ) →
      ‖∫ α in shiftedMinorArcs (ellFrobenius 0 c d) Q, fSum ℓ c d α * hSum c d (-α)‖ ≤
        C * ((ellFrobenius 0 c d : ℝ) * (Real.log (ellFrobenius 0 c d : ℝ)) ^ 6 *
            Q ^ (-(1 / 2 : ℝ)) +
          (ellFrobenius 0 c d : ℝ) ^ (4 / 5 : ℝ) *
            (Real.log (ellFrobenius 0 c d : ℝ)) ^ 6) := by
  obtain ⟨C₀, hC₀_pos, hsup⟩ := norm_fSum_le_of_mem_shiftedMinorArcs ℓ
  refine ⟨96 * C₀, by positivity, fun {c d Q} hc hcd hcop hQ hQc ↦ ?_⟩
  set g : ℕ := ellFrobenius 0 c d
  set M : ℝ := C₀ * ((g : ℝ) * (Real.log (g : ℝ)) ^ 4 * Q ^ (-(1 / 2 : ℝ)) +
    (g : ℝ) ^ (4 / 5 : ℝ) * (Real.log (g : ℝ)) ^ 4)
  have hg5 : 5 ≤ g := five_le_ellFrobenius_zero (by omega) hcd
  have hg_pos : (0 : ℝ) < g := by positivity
  have hQ_pos : 0 < Q := by linarith
  have hlog_nn : 0 ≤ Real.log (g : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ g))
  have hM_nn : 0 ≤ M := by dsimp [M]; positivity
  let I : Set ℝ := Set.Icc ((Q + 1) / (g : ℝ)) (1 + (Q + 1) / (g : ℝ))
  have hF_cont : Continuous fun α : ℝ ↦ fSum ℓ c d α * hSum c d (-α) :=
    (continuous_fSum ℓ c d).mul ((continuous_hSum c d).comp continuous_neg)
  have hH_cont : Continuous fun α : ℝ ↦ ‖hSum c d (-α)‖ :=
    ((continuous_hSum c d).comp continuous_neg).norm
  have hF_int : MeasureTheory.IntegrableOn (fun α : ℝ ↦ ‖fSum ℓ c d α * hSum c d (-α)‖)
      (shiftedMinorArcs g Q) MeasureTheory.volume :=
    hF_cont.norm.integrableOn_Icc.mono_set (shiftedMinorArcs_subset_Icc g Q)
  have hH_int_min : MeasureTheory.IntegrableOn (fun α : ℝ ↦ M * ‖hSum c d (-α)‖)
      (shiftedMinorArcs g Q) MeasureTheory.volume :=
    (continuous_const.mul hH_cont).integrableOn_Icc.mono_set (shiftedMinorArcs_subset_Icc g Q)
  have hH_int_I : MeasureTheory.IntegrableOn (fun α : ℝ ↦ ‖hSum c d (-α)‖) I
      MeasureTheory.volume := hH_cont.integrableOn_Icc
  have hH_per : Function.Periodic (fun α : ℝ ↦ ‖hSum c d (-α)‖) 1 := by
    intro α
    dsimp only
    rw [show -(α + 1) = (-α - 1 : ℝ) by ring]
    exact congrArg norm ((hSum_periodic c d (-α - 1)).symm.trans (by ring_nf))
  have hint_shift : ∫ α in I, ‖hSum c d (-α)‖ = ∫ α in (0 : ℝ)..1, ‖hSum c d (-α)‖ := by
    have hle_ab : (Q + 1) / (g : ℝ) ≤ 1 + (Q + 1) / (g : ℝ) := by linarith
    dsimp [I]
    rw [← MeasureTheory.integral_Icc_eq_integral_Ioc.symm, ← intervalIntegral.integral_of_le hle_ab]
    simpa [add_comm] using (hH_per.intervalIntegral_add_eq 0 ((Q + 1) / (g : ℝ))).symm
  have hL1 : ∫ α in (0 : ℝ)..1, ‖hSum c d (-α)‖ ≤ 96 * (Real.log (g : ℝ)) ^ 2 := by
    simpa [g, ellFrobenius_zero_def] using integral_norm_hSum_neg_le (by omega) hcd hcop
  calc
    ‖∫ α in shiftedMinorArcs g Q, fSum ℓ c d α * hSum c d (-α)‖
        ≤ ∫ α in shiftedMinorArcs g Q, ‖fSum ℓ c d α * hSum c d (-α)‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ ∫ α in shiftedMinorArcs g Q, M * ‖hSum c d (-α)‖ := by
          refine MeasureTheory.setIntegral_mono_on hF_int hH_int_min
            (measurableSet_shiftedMinorArcs g Q) fun α hα ↦ ?_
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hsup hc hcd hcop hQ hQc hα) (norm_nonneg _)
    _ = M * ∫ α in shiftedMinorArcs g Q, ‖hSum c d (-α)‖ := MeasureTheory.integral_const_mul M _
    _ ≤ M * ∫ α in I, ‖hSum c d (-α)‖ := by
          refine mul_le_mul_of_nonneg_left (MeasureTheory.setIntegral_mono_set hH_int_I
            (MeasureTheory.ae_of_all _ fun _ ↦ norm_nonneg _)
            (MeasureTheory.ae_of_all _ fun _ h ↦ shiftedMinorArcs_subset_Icc g Q h)) hM_nn
    _ = M * ∫ α in (0 : ℝ)..1, ‖hSum c d (-α)‖ := by rw [hint_shift]
    _ ≤ M * (96 * (Real.log (g : ℝ)) ^ 2) := mul_le_mul_of_nonneg_left hL1 hM_nn
    _ = (96 * C₀) * ((g : ℝ) * (Real.log (g : ℝ)) ^ 6 * Q ^ (-(1 / 2 : ℝ)) +
          (g : ℝ) ^ (4 / 5 : ℝ) * (Real.log (g : ℝ)) ^ 6) := by
        dsimp [M]
        ring

end Papers.arxiv_2311_03997

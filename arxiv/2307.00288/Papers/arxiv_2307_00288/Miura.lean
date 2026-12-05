module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrey Osipov, "Miura-like transformations between Bogoyavlensky lattices and inverse spectral
problems for band operators", arXiv:2307.00288, https://arxiv.org/abs/2307.00288. Original paper
copyright (c) 2023 Andrey Osipov, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2307_00288.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Miura-Like Transformations Between Bogoyavlensky Lattices

Direct and inverse Miura-like transformations between the multiplicative and additive
Bogoyavlensky lattices of equal order $r = q = p \ge 2$ on both $\mathbb{N}$ and $\mathbb{Z}$,
their diagonal-transpose similarity relating the infinite Lax operators $L1$ and $L2$, the
explicit moment-sequence transformations in both directions, and the generalized Hankel
determinant transformation formulas.

## Main declarations

- **Direct Miura Transformations**: `miuraForward`, `miuraForwardInt`, `probRhs_eq_miuraForward`,
  `probRhsInt_eq_miuraForwardInt`, `hasDerivWithinAt_miuraForward`, `isSumbSol_miuraForward`,
  `hasDerivWithinAt_miuraForwardInt`.
- **Semi-Infinite Inverse Miura Transformation**: `miuraInverse`, `miuraInverse_of_lt`,
  `miuraInverse_of_ge`, `miuraInverse_zero_of_lt`, `miuraInverse_ne_zero`,
  `miuraForward_miuraInverse`, `hasDerivWithinAt_miuraInverse`, `miuraInverse_miuraForward`.
- **Bi-Infinite Inverse Miura Transformation and Equivalence**: `miuraInverseInt`,
  `miuraInverseInt_of_mem`, `miuraInverseInt_of_ge`, `miuraInverseInt_of_lt`,
  `miuraInverseInt_ne_zero`, `miuraForwardInt_miuraInverseInt`, `hasDerivWithinAt_miuraInverseInt`,
  `extendZero`, `hasDerivWithinAt_extendZero`, `miuraInverseInt_extendZero_eq_miuraInverse`.
- **Diagonal-Transpose Similarity and Moment Transformations**:
  `cfL1_pow_eq_prod_mul_cfL2_pow`, `momentL1_eq_momentL1_self_mul_momentL2`,
  `momentL1_self_ne_zero`, `theorem3_miura_direct`, `theorem3_miura_direct_sol`,
  `theorem3_miura_converse_zero`, `theorem3_miura_converse`, `theorem3_miura_converse_sol`.
- **Generalized Hankel Determinant Transformations**:
  `hankelDet_momentL1_eq_prod_mul_hankelDet_momentL2`,
  `hankelDet_momentL2_eq_div_hankelDet_momentL1`, `hankelDet_momentL2_eq_div_of_lt`,
  `hankelDet_momentL1_div_prod_eq_one_of_lt`, `hankelDet_momentL2_eq_div_pow_mul`,
  `hankelDet_momentL2_miuraForward_eq_block_prod`.

## Source correspondence

Corresponds to `main.tex` (`lines 645–910`):
- `\eqref{miuab}`: `miuraForward`, `miuraForwardInt`, `probRhs_eq_miuraForward`,
  `probRhsInt_eq_miuraForwardInt`.
- `\eqref{probinf}`: `hasDerivWithinAt_miuraForward`, `isSumbSol_miuraForward`,
  `hasDerivWithinAt_miuraForwardInt`.
- `\eqref{invm1}`, `\eqref{aIp}`, `\eqref{aIp2}`, `\eqref{aIp3}`: `miuraInverseInt`,
  `miuraInverseInt_of_mem`, `miuraInverseInt_of_ge`, `miuraInverseInt_of_lt`,
  `miuraInverseInt_ne_zero`, `miuraForwardInt_miuraInverseInt`, `hasDerivWithinAt_miuraInverseInt`.
- `\eqref{invm211}`, `\eqref{invm212}`: `miuraInverse`, `miuraInverse_of_lt`,
  `miuraInverse_of_ge`, `miuraInverse_ne_zero`, `miuraForward_miuraInverse`,
  `hasDerivWithinAt_miuraInverse`, `miuraInverse_miuraForward`.
- Equivalence remark (`lines 741–752`): `extendZero`, `hasDerivWithinAt_extendZero`,
  `miuraInverseInt_extendZero_eq_miuraInverse`.
- `\label{thmiura}`, `\eqref{miuS12}`, `\eqref{miuS21}`: `cfL1_pow_eq_prod_mul_cfL2_pow`,
  `theorem3_miura_direct`, `theorem3_miura_direct_sol`, `theorem3_miura_converse_zero`,
  `theorem3_miura_converse`, `theorem3_miura_converse_sol`.
- `\eqref{delini}`, `\eqref{dtrans}`, `\eqref{tildlast}`:
  `hankelDet_momentL2_eq_div_hankelDet_momentL1`, `hankelDet_momentL2_eq_div_of_lt`,
  `hankelDet_momentL1_div_prod_eq_one_of_lt`, `hankelDet_momentL2_eq_div_pow_mul`,
  `hankelDet_momentL2_miuraForward_eq_block_prod`.

## Formalization Notes

- On line 745 of `main.tex`, the initial index range is printed as
  `i = I, ..., I - p + 2`; the intended range matching `\eqref{invm1}` is `i = I, ..., I + p - 2`
  (0-based `I ≤ i < I + (p - 1)`), as formalized in `miuraInverseInt`.
- On line 890 of `main.tex`, the ratio for `a_i(t)` prints
  `S_{i+1}^{i+1}(t)` in the denominator where `S_i^{i+1}(t)` is intended.
-/

public section

noncomputable section

open scoped Matrix Topology

namespace Papers.arxiv_2307_00288

/-! ### Direct Miura Transformations -/

section DirectMiura

/-- Direct semi-infinite Miura transformation `b_i = ∏_{s=0}^{p-1} a_{i+s}` of order `p`. -/
def miuraForward (p : ℕ) (a : ℕ → ℂ) (i : ℕ) : ℂ :=
  ∏ s ∈ Finset.range p, a (i + s)

theorem miuraForward_def (p : ℕ) (a : ℕ → ℂ) (i : ℕ) :
    miuraForward p a i = ∏ s ∈ Finset.range p, a (i + s) := by rfl

@[simp, grind =] theorem miuraForward_apply (p : ℕ) (a : ℕ → ℂ) (i : ℕ) :
    miuraForward p a i = ∏ s ∈ Finset.range p, a (i + s) := by rfl

/-- Direct bi-infinite Miura transformation `b_i = ∏_{s=0}^{p-1} a_{i+s}` on `ℤ → ℂ`. -/
def miuraForwardInt (p : ℕ) (a : ℤ → ℂ) (i : ℤ) : ℂ :=
  ∏ s ∈ Finset.range p, a (i + s)

theorem miuraForwardInt_def (p : ℕ) (a : ℤ → ℂ) (i : ℤ) :
    miuraForwardInt p a i = ∏ s ∈ Finset.range p, a (i + s) := by rfl

@[simp, grind =] theorem miuraForwardInt_apply (p : ℕ) (a : ℤ → ℂ) (i : ℤ) :
    miuraForwardInt p a i = ∏ s ∈ Finset.range p, a (i + s) := by rfl

/-- Expressing the semi-infinite multiplicative Bogoyavlensky right-hand side via
`b := miuraForward p a`: `probRhs p a i = a i * (b (i + 1) - if p ≤ i then b (i - p) else 0)`. -/
theorem probRhs_eq_miuraForward (p : ℕ) (a : ℕ → ℂ) (i : ℕ) :
    probRhs p a i = a i * (miuraForward p a (i + 1) -
      if p ≤ i then miuraForward p a (i - p) else 0) := by
  rw [probRhs_apply]
  congr 1
  have h1 : ∏ j ∈ Finset.Icc 1 p, a (i + j) = miuraForward p a (i + 1) := by
    rw [miuraForward_apply]
    refine Finset.prod_nbij' (fun j ↦ j - 1) (fun s ↦ s + 1) ?_ ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
    · intro s hs; rw [Finset.mem_range] at hs; rw [Finset.mem_Icc]; omega
    · intro j hj; rw [Finset.mem_Icc] at hj; omega
    · intro s _; omega
    · intro j hj; rw [Finset.mem_Icc] at hj; congr 1; omega
  rw [h1]
  congr 1
  split_ifs with hpi
  · rw [miuraForward_apply]
    refine Finset.prod_nbij' (fun j ↦ p - j) (fun s ↦ p - s) ?_ ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
    · intro s hs; rw [Finset.mem_range] at hs; rw [Finset.mem_Icc]; omega
    · intro j hj; rw [Finset.mem_Icc] at hj; omega
    · intro s hs; rw [Finset.mem_range] at hs; omega
    · intro j hj; rw [Finset.mem_Icc] at hj; congr 1; omega
  · rfl

/-- Expressing the bi-infinite multiplicative Bogoyavlensky right-hand side via
`b := miuraForwardInt p a`: `probRhsInt p a i = a i * (b (i + 1) - b (i - p))`. -/
theorem probRhsInt_eq_miuraForwardInt (p : ℕ) (a : ℤ → ℂ) (i : ℤ) :
    probRhsInt p a i = a i * (miuraForwardInt p a (i + 1) - miuraForwardInt p a (i - p)) := by
  rw [probRhsInt_apply]
  congr 1
  have h1 : ∏ j ∈ Finset.Icc 1 p, a (i + j) = miuraForwardInt p a (i + 1) := by
    rw [miuraForwardInt_apply]
    refine Finset.prod_nbij' (fun j ↦ j - 1) (fun s ↦ s + 1) ?_ ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
    · intro s hs; rw [Finset.mem_range] at hs; rw [Finset.mem_Icc]; omega
    · intro j hj; rw [Finset.mem_Icc] at hj; omega
    · intro s _; omega
    · intro j hj; rw [Finset.mem_Icc] at hj; congr 1; omega
  have h2 : ∏ j ∈ Finset.Icc 1 p, a (i - j) = miuraForwardInt p a (i - p) := by
    rw [miuraForwardInt_apply]
    refine Finset.prod_nbij' (fun j ↦ p - j) (fun s ↦ p - s) ?_ ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
    · intro s hs; rw [Finset.mem_range] at hs; rw [Finset.mem_Icc]; omega
    · intro j hj; rw [Finset.mem_Icc] at hj; omega
    · intro s hs; rw [Finset.mem_range] at hs; omega
    · intro j hj; rw [Finset.mem_Icc] at hj; congr 1; omega
  rw [h1, h2]

private lemma sum_range_shift_one (f : ℕ → ℂ) (p i : ℕ) :
    ∑ u ∈ Finset.range p, f (i + u + 1) = ∑ j ∈ Finset.Icc 1 p, f (i + j) :=
  Finset.sum_nbij' (fun u ↦ u + 1) (fun j ↦ j - 1)
    (fun u hu ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_range] at hu; omega))
    (fun j hj ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hj; omega))
    (fun _ _ ↦ by omega)
    (fun j hj ↦ by rw [Finset.mem_Icc] at hj; omega)
    (fun _ _ ↦ rfl)

private lemma sum_range_ite_sub (f : ℕ → ℂ) (p i : ℕ) :
    ∑ u ∈ Finset.range p, (if p ≤ i + u then f (i + u - p) else 0) =
      ∑ j ∈ Finset.Icc 1 (min p i), f (i - j) := by
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun u ↦ p - u) (fun j ↦ p - j) ?_ ?_ ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_range] at hu
    rw [Finset.mem_Icc]; omega
  · intro j hj
    rw [Finset.mem_Icc] at hj
    simp only [Finset.mem_filter, Finset.mem_range]; omega
  · intro u hu; simp only [Finset.mem_filter, Finset.mem_range] at hu; omega
  · intro j hj; rw [Finset.mem_Icc] at hj; omega
  · intro u hu; simp only [Finset.mem_filter, Finset.mem_range] at hu; congr 1; omega

/-- Differentiating the direct semi-infinite Miura transformation maps the multiplicative
Bogoyavlensky ODE `probRhs p` to the additive Bogoyavlensky ODE `sumbRhs p`. -/
theorem hasDerivWithinAt_miuraForward {p : ℕ} {a : ℝ → ℕ → ℂ} {s : Set ℝ} {t : ℝ}
    (ha : ∀ j, HasDerivWithinAt (fun τ ↦ a τ j) (probRhs p (a t) j) s t) (i : ℕ) :
    HasDerivWithinAt (fun τ ↦ miuraForward p (a τ) i)
      (sumbRhs p (miuraForward p (a t)) i) s t := by
  have hprod : HasDerivWithinAt (fun τ ↦ ∏ u ∈ Finset.range p, a τ (i + u))
      (∑ u ∈ Finset.range p,
        (∏ v ∈ (Finset.range p).erase u, a t (i + v)) • probRhs p (a t) (i + u)) s t :=
    HasDerivWithinAt.fun_finsetProd fun u _ ↦ ha (i + u)
  have hderiv : (∑ u ∈ Finset.range p,
      (∏ v ∈ (Finset.range p).erase u, a t (i + v)) • probRhs p (a t) (i + u)) =
      sumbRhs p (miuraForward p (a t)) i := by
    have hterm : ∀ u ∈ Finset.range p,
        (∏ v ∈ (Finset.range p).erase u, a t (i + v)) • probRhs p (a t) (i + u) =
          miuraForward p (a t) i * (miuraForward p (a t) (i + u + 1) -
            if p ≤ i + u then miuraForward p (a t) (i + u - p) else 0) := fun u hu ↦ by
      rw [smul_eq_mul, probRhs_eq_miuraForward, ← mul_assoc, mul_comm _ (a t (i + u)),
        Finset.mul_prod_erase (Finset.range p) (fun v ↦ a t (i + v)) hu, ← miuraForward_apply]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_sub_distrib,
      sum_range_shift_one, sum_range_ite_sub, sumbRhs_apply]
  simpa only [miuraForward_apply, hderiv] using hprod

/-- The direct semi-infinite Miura transformation carries any `IsProbSol p` solution to an
`IsSumbSol p` solution on the same time set `s`. -/
theorem isSumbSol_miuraForward {p : ℕ} {a : ℝ → ℕ → ℂ} {s : Set ℝ} (ha : IsProbSol p a s) :
    IsSumbSol p (fun t ↦ miuraForward p (a t)) s := by
  refine isSumbSol_iff.mpr ⟨fun t ht i ↦ ?_, fun t ht ↦ ?_, fun t ht i ↦ ?_⟩
  · rw [miuraForward_apply, Finset.prod_ne_zero_iff]
    exact fun u _ ↦ ha.ne_zero ht (i + u)
  · obtain ⟨C, hC⟩ := ha.bounded ht
    refine ⟨(max C 0) ^ p, fun i ↦ ?_⟩
    rw [miuraForward_apply, norm_prod]
    calc ∏ u ∈ Finset.range p, ‖a t (i + u)‖
        ≤ ∏ _u ∈ Finset.range p, max C 0 := Finset.prod_le_prod₀
          (fun _ _ ↦ norm_nonneg _) fun u _ ↦ (hC (i + u)).trans (le_max_left C 0)
      _ = (max C 0) ^ p := by simp
  · exact hasDerivWithinAt_miuraForward (fun j ↦ ha.hasDerivWithinAt ht j) i

/-- Differentiating the direct bi-infinite Miura transformation maps the multiplicative
Bogoyavlensky ODE `probRhsInt p` on `ℤ` to the additive Bogoyavlensky ODE `sumbRhsInt p`. -/
theorem hasDerivWithinAt_miuraForwardInt {p : ℕ} {a : ℝ → ℤ → ℂ} {s : Set ℝ} {t : ℝ}
    (ha : ∀ j : ℤ, HasDerivWithinAt (fun τ ↦ a τ j) (probRhsInt p (a t) j) s t) (i : ℤ) :
    HasDerivWithinAt (fun τ ↦ miuraForwardInt p (a τ) i)
      (sumbRhsInt p (miuraForwardInt p (a t)) i) s t := by
  have hprod : HasDerivWithinAt (fun τ ↦ ∏ u ∈ Finset.range p, a τ (i + u))
      (∑ u ∈ Finset.range p,
        (∏ v ∈ (Finset.range p).erase u, a t (i + v)) • probRhsInt p (a t) (i + u)) s t :=
    HasDerivWithinAt.fun_finsetProd fun u _ ↦ ha (i + u)
  have hderiv : (∑ u ∈ Finset.range p,
      (∏ v ∈ (Finset.range p).erase u, a t (i + v)) • probRhsInt p (a t) (i + u)) =
      sumbRhsInt p (miuraForwardInt p (a t)) i := by
    have hterm : ∀ u ∈ Finset.range p,
        (∏ v ∈ (Finset.range p).erase u, a t (i + v)) • probRhsInt p (a t) (i + u) =
          miuraForwardInt p (a t) i *
            (miuraForwardInt p (a t) (i + u + 1) - miuraForwardInt p (a t) (i + u - p)) :=
      fun u hu ↦ by
        rw [smul_eq_mul, probRhsInt_eq_miuraForwardInt, ← mul_assoc, mul_comm _ (a t (i + u)),
          Finset.mul_prod_erase (Finset.range p) (fun v : ℕ ↦ a t (i + (v : ℤ))) hu,
          ← miuraForwardInt_apply]
    have hs1 : ∑ u ∈ Finset.range p, miuraForwardInt p (a t) (i + u + 1) =
        ∑ j ∈ Finset.Icc 1 p, miuraForwardInt p (a t) (i + j) :=
      Finset.sum_nbij' (fun u ↦ u + 1) (fun j ↦ j - 1)
        (fun u hu ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_range] at hu; omega))
        (fun j hj ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hj; omega))
        (fun _ _ ↦ by omega)
        (fun j hj ↦ by rw [Finset.mem_Icc] at hj; omega)
        (fun _ _ ↦ by congr 1; omega)
    have hs2 : ∑ u ∈ Finset.range p, miuraForwardInt p (a t) (i + u - p) =
        ∑ j ∈ Finset.Icc 1 p, miuraForwardInt p (a t) (i - j) :=
      Finset.sum_nbij' (fun u ↦ p - u) (fun j ↦ p - j)
        (fun u hu ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_range] at hu; omega))
        (fun j hj ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hj; omega))
        (fun u hu ↦ by rw [Finset.mem_range] at hu; omega)
        (fun j hj ↦ by rw [Finset.mem_Icc] at hj; omega)
        (fun u hu ↦ by rw [Finset.mem_range] at hu; congr 1; omega)
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, hs1, hs2,
      sumbRhsInt_apply]
  simpa only [miuraForwardInt_apply, hderiv] using hprod

end DirectMiura

/-! ### Calculus Helpers on Convex Real Intervals -/

section CalculusHelpers

private lemma hasDerivWithinAt_intervalIntegral {s : Set ℝ} (hs : Convex ℝ s) (h0 : (0 : ℝ) ∈ s)
    {f : ℝ → ℂ} (hf : ContinuousOn f s) {t : ℝ} (ht : t ∈ s) :
    HasDerivWithinAt (fun τ ↦ ∫ u in (0 : ℝ)..τ, f u) (f t) s t := by
  have hint : IntervalIntegrable f MeasureTheory.volume 0 t :=
    (hf.mono (hs.ordConnected.uIcc_subset h0 ht)).intervalIntegrable
  by_cases hlt : ∃ a ∈ s, a < t
  · by_cases hgt : ∃ b ∈ s, t < b
    · obtain ⟨a, ha, hat⟩ := hlt
      obtain ⟨b, hb, htb⟩ := hgt
      have hsub : Set.Ioo a b ⊆ s :=
        Set.Ioo_subset_Icc_self.trans (hs.ordConnected.out ha hb)
      have htoo : t ∈ Set.Ioo a b := ⟨hat, htb⟩
      have hfoo : ContinuousOn f (Set.Ioo a b) := hf.mono hsub
      exact (intervalIntegral.integral_hasDerivAt_right hint
        (hfoo.stronglyMeasurableAtFilter isOpen_Ioo t htoo)
        (hfoo.continuousAt (isOpen_Ioo.mem_nhds htoo))).hasDerivWithinAt
    · obtain ⟨a, ha, hat⟩ := hlt
      have hsub : Set.Icc a t ⊆ s := hs.ordConnected.out ha ht
      have hfc : ContinuousOn f (Set.Icc a t) := hf.mono hsub
      have : Fact (t ∈ Set.Icc a t) := ⟨⟨hat.le, le_rfl⟩⟩
      have hd : HasDerivWithinAt (fun τ ↦ ∫ u in (0 : ℝ)..τ, f u) (f t) (Set.Icc a t) t :=
        intervalIntegral.integral_hasDerivWithinAt_right hint
          (hfc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
          (hfc t ⟨hat.le, le_rfl⟩)
      refine hd.mono_of_mem_nhdsWithin ?_
      refine Filter.mem_of_superset (inter_mem_nhdsWithin s (isOpen_Ioi.mem_nhds hat)) ?_
      intro x hx
      refine ⟨le_of_lt hx.2, ?_⟩
      by_contra hxt
      exact hgt ⟨x, hx.1, not_le.mp hxt⟩
  · by_cases hgt : ∃ b ∈ s, t < b
    · obtain ⟨b, hb, htb⟩ := hgt
      have hsub : Set.Icc t b ⊆ s := hs.ordConnected.out ht hb
      have hfc : ContinuousOn f (Set.Icc t b) := hf.mono hsub
      have : Fact (t ∈ Set.Icc t b) := ⟨⟨le_rfl, htb.le⟩⟩
      have hd : HasDerivWithinAt (fun τ ↦ ∫ u in (0 : ℝ)..τ, f u) (f t) (Set.Icc t b) t :=
        intervalIntegral.integral_hasDerivWithinAt_right hint
          (hfc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
          (hfc t ⟨le_rfl, htb.le⟩)
      refine hd.mono_of_mem_nhdsWithin ?_
      refine Filter.mem_of_superset (inter_mem_nhdsWithin s (isOpen_Iio.mem_nhds htb)) ?_
      intro x hx
      refine ⟨?_, le_of_lt hx.2⟩
      by_contra htx
      exact hlt ⟨x, hx.1, not_le.mp htx⟩
    · have hsing : s = {t} := by
        ext x
        refine ⟨fun hx ↦ ?_, fun hx ↦ by rw [Set.mem_singleton_iff] at hx; rwa [hx]⟩
        rw [Set.mem_singleton_iff]
        exact le_antisymm (not_lt.mp fun h ↦ hgt ⟨x, hx, h⟩) (not_lt.mp fun h ↦ hlt ⟨x, hx, h⟩)
      rw [hsing, hasDerivWithinAt_iff_tendsto, nhdsWithin_singleton]
      have h0_eq : ‖t - t‖⁻¹ *
          ‖(∫ u in (0 : ℝ)..t, f u) - (∫ u in (0 : ℝ)..t, f u) - (t - t) • f t‖ = 0 := by
        simp
      have htp := tendsto_pure_nhds (fun x' : ℝ ↦ ‖x' - t‖⁻¹ *
        ‖(∫ u in (0 : ℝ)..x', f u) - (∫ u in (0 : ℝ)..t, f u) - (x' - t) • f t‖) t
      rw [h0_eq] at htp
      exact htp

private lemma is_const_of_hasDerivWithinAt_zero {s : Set ℝ} (hs : Convex ℝ s) {g : ℝ → ℂ}
    (hg : ∀ t ∈ s, HasDerivWithinAt g 0 s t) {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) :
    g x = g y := by
  have hf : ∀ t ∈ s, HasFDerivWithinAt g (0 : ℝ →L[ℝ] ℂ) s t := fun t ht ↦ by
    simpa using (hg t ht).hasFDerivWithinAt
  have hle := hs.norm_image_sub_le_of_norm_hasFDerivWithin_le hf
    (fun _ _ ↦ by norm_num : ∀ z ∈ s, ‖(0 : ℝ →L[ℝ] ℂ)‖ ≤ (0 : ℝ)) hy hx
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
  exact hle

end CalculusHelpers

/-! ### Semi-Infinite Inverse Miura Transformation -/

section SemiInfiniteInverse

/-- Semi-infinite inverse Miura transformation of order `p`: exponential integral formula on
`i < p - 1` and forward quotient recursion for `p - 1 ≤ i`. -/
def miuraInverse (p : ℕ) (b : ℝ → ℕ → ℂ) (a₀ : ℕ → ℂ) (t : ℝ) (i : ℕ) : ℂ :=
  if i < p - 1 then
    a₀ i * Complex.exp (∫ τ in (0 : ℝ)..t, b τ (i + 1))
  else
    b t (i - (p - 1)) / ∏ s : Fin (p - 1), miuraInverse p b a₀ t (i - (p - 1) + s.1)
termination_by i
decreasing_by
  have := s.isLt
  omega

/-- Value of `miuraInverse` on the initial indices `i < p - 1`. -/
theorem miuraInverse_of_lt {p : ℕ} (b : ℝ → ℕ → ℂ) (a₀ : ℕ → ℂ) (t : ℝ) {i : ℕ}
    (hi : i < p - 1) :
    miuraInverse p b a₀ t i = a₀ i * Complex.exp (∫ τ in (0 : ℝ)..t, b τ (i + 1)) := by
  rw [miuraInverse, ite_eq_left_iff.mpr fun h ↦ absurd hi h]

/-- Forward recurrence of `miuraInverse` for `p - 1 ≤ i`. -/
theorem miuraInverse_of_ge {p : ℕ} (b : ℝ → ℕ → ℂ) (a₀ : ℕ → ℂ) (t : ℝ) {i : ℕ}
    (hi : p - 1 ≤ i) :
    miuraInverse p b a₀ t i =
      b t (i - (p - 1)) / ∏ s ∈ Finset.range (p - 1), miuraInverse p b a₀ t (i - (p - 1) + s) := by
  rw [miuraInverse, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hi),
    Fin.prod_univ_eq_prod_range (fun s ↦ miuraInverse p b a₀ t (i - (p - 1) + s)) (p - 1)]

/-- At `t = 0`, `miuraInverse` recovers `a₀` on the initial indices `i < p - 1`. -/
theorem miuraInverse_zero_of_lt {p : ℕ} (b : ℝ → ℕ → ℂ) (a₀ : ℕ → ℂ) {i : ℕ} (hi : i < p - 1) :
    miuraInverse p b a₀ 0 i = a₀ i := by
  rw [miuraInverse_of_lt b a₀ 0 hi, intervalIntegral.integral_same, Complex.exp_zero, mul_one]

/-- Nowhere-vanishing of `miuraInverse` whenever `a₀` is nonzero on `i < p - 1` and `b t` is
nowhere-vanishing. -/
theorem miuraInverse_ne_zero {p : ℕ} {b : ℝ → ℕ → ℂ} {a₀ : ℕ → ℂ} {t : ℝ}
    (ha₀ : ∀ j < p - 1, a₀ j ≠ 0) (hb : ∀ k, b t k ≠ 0) (i : ℕ) :
    miuraInverse p b a₀ t i ≠ 0 := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    by_cases hi : i < p - 1
    · rw [miuraInverse_of_lt b a₀ t hi]
      exact mul_ne_zero (ha₀ i hi) (Complex.exp_ne_zero _)
    · rw [miuraInverse_of_ge b a₀ t (not_lt.mp hi)]
      refine div_ne_zero (hb _) (Finset.prod_ne_zero_iff.mpr fun s hs ↦ ?_)
      rw [Finset.mem_range] at hs
      exact ih _ (by omega)

/-- Right-inverse property: applying `miuraForward` after `miuraInverse` recovers `b t`. -/
theorem miuraForward_miuraInverse {p : ℕ} (hp : 1 ≤ p) {b : ℝ → ℕ → ℂ} {a₀ : ℕ → ℂ} {t : ℝ}
    (ha₀ : ∀ j < p - 1, a₀ j ≠ 0) (hb : ∀ k, b t k ≠ 0) (i : ℕ) :
    miuraForward p (miuraInverse p b a₀ t) i = b t i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  rw [miuraForward_apply, Finset.prod_range_succ,
    miuraInverse_of_ge b a₀ t (by omega : m + 1 - 1 ≤ i + m),
    Nat.succ_sub_one, show i + m - m = i by omega]
  have hne : ∏ s ∈ Finset.range m, miuraInverse (m + 1) b a₀ t (i + s) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun s _ ↦ miuraInverse_ne_zero ha₀ hb (i + s)
  exact mul_div_cancel₀ (b t i) hne

private lemma sum_Icc_sub_range_pred {p : ℕ} (hp : 2 ≤ p) (f : ℕ → ℂ) (m : ℕ) :
    (∑ j ∈ Finset.Icc 1 p, f (m + j)) - ∑ r ∈ Finset.range (p - 1), f (m + r + 1) =
      f (m + p) := by
  have hr : ∑ r ∈ Finset.range (p - 1), f (m + r + 1) =
      ∑ j ∈ Finset.Icc 1 (p - 1), f (m + j) :=
    sum_range_shift_one f (p - 1) m
  have hIcc : Finset.Icc 1 p = insert p (Finset.Icc 1 (p - 1)) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hr, hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
  ring

private lemma sum_Icc_min_sub_range_pred {p : ℕ} (hp : 2 ≤ p) (f : ℕ → ℂ) (m : ℕ) :
    (∑ j ∈ Finset.Icc 1 (min p m), f (m - j)) -
      (∑ r ∈ Finset.range (p - 1), if p ≤ m + r then f (m + r - p) else 0) =
      if 1 ≤ m then f (m - 1) else 0 := by
  have hr : (∑ r ∈ Finset.range (p - 1), if p ≤ m + r then f (m + r - p) else 0) =
      ∑ j ∈ Finset.Icc 2 (min p m), f (m - j) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij' (fun r ↦ p - r) (fun j ↦ p - j) ?_ ?_ ?_ ?_ ?_
    · intro r hr; simp only [Finset.mem_filter, Finset.mem_range] at hr
      rw [Finset.mem_Icc]; omega
    · intro j hj; rw [Finset.mem_Icc] at hj
      simp only [Finset.mem_filter, Finset.mem_range]; omega
    · intro r hr; simp only [Finset.mem_filter, Finset.mem_range] at hr; omega
    · intro j hj; rw [Finset.mem_Icc] at hj; omega
    · intro r hr; simp only [Finset.mem_filter, Finset.mem_range] at hr; congr 1; omega
  rw [hr]
  by_cases hm : 1 ≤ m
  · have hIcc : Finset.Icc 1 (min p m) = insert 1 (Finset.Icc 2 (min p m)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
      ite_eq_left_iff.mpr fun h ↦ absurd hm h]
    ring
  · have hm0 : m = 0 := by omega
    subst hm0
    simp

/-- For `2 ≤ p`, the semi-infinite inverse Miura transformation maps a nowhere-vanishing solution
of the additive Bogoyavlensky lattice on a convex interval `s` containing `0` to a solution of the
multiplicative Bogoyavlensky lattice on `s`. -/
theorem hasDerivWithinAt_miuraInverse {p : ℕ} (hp : 2 ≤ p) {b : ℝ → ℕ → ℂ} {a₀ : ℕ → ℂ}
    {s : Set ℝ} (hs : Convex ℝ s) (h0 : (0 : ℝ) ∈ s)
    (hb_ne : ∀ t ∈ s, ∀ k, b t k ≠ 0)
    (hb_deriv : ∀ t ∈ s, ∀ k, HasDerivWithinAt (fun τ ↦ b τ k) (sumbRhs p (b t) k) s t)
    (ha₀ : ∀ j < p - 1, a₀ j ≠ 0) (i : ℕ) :
    ∀ t ∈ s, HasDerivWithinAt (fun τ ↦ miuraInverse p b a₀ τ i)
      (probRhs p (miuraInverse p b a₀ t) i) s t := by
  have hb_cont : ∀ k, ContinuousOn (fun τ ↦ b τ k) s := fun k t ht ↦
    (hb_deriv t ht k).continuousWithinAt
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro t ht
    have ha_prob : ∀ j, probRhs p (miuraInverse p b a₀ t) j =
        miuraInverse p b a₀ t j * (b t (j + 1) - if p ≤ j then b t (j - p) else 0) := fun j ↦ by
      rw [probRhs_eq_miuraForward, miuraForward_miuraInverse (by omega) ha₀ (hb_ne t ht)]
      split_ifs with hpj
      · rw [miuraForward_miuraInverse (by omega) ha₀ (hb_ne t ht)]
      · rfl
    by_cases hi : i < p - 1
    · have hfn : (fun τ ↦ miuraInverse p b a₀ τ i) =
          fun τ ↦ a₀ i * Complex.exp (∫ u in (0 : ℝ)..τ, b u (i + 1)) :=
        funext fun τ ↦ miuraInverse_of_lt b a₀ τ hi
      rw [hfn, ha_prob i, ite_eq_right_iff.mpr (by omega), sub_zero,
        miuraInverse_of_lt b a₀ t hi]
      have hd := ((hasDerivWithinAt_intervalIntegral hs h0 (hb_cont (i + 1)) ht).cexp).const_mul
        (a₀ i)
      simpa only [mul_assoc] using hd
    · set m := i - (p - 1)
      have hm_add : m + (p - 1) = i := by omega
      have hfn : (fun τ ↦ miuraInverse p b a₀ τ i) =
          fun τ ↦ b τ m / ∏ r ∈ Finset.range (p - 1), miuraInverse p b a₀ τ (m + r) :=
        funext fun τ ↦ miuraInverse_of_ge b a₀ τ (not_lt.mp hi)
      let P : ℝ → ℂ := fun τ ↦ ∏ r ∈ Finset.range (p - 1), miuraInverse p b a₀ τ (m + r)
      have hP_ne : P t ≠ 0 := Finset.prod_ne_zero_iff.mpr fun r _ ↦
        miuraInverse_ne_zero ha₀ (hb_ne t ht) (m + r)
      have hP_deriv : HasDerivWithinAt P
          (P t * ∑ r ∈ Finset.range (p - 1),
            (b t (m + r + 1) - if p ≤ m + r then b t (m + r - p) else 0)) s t := by
        have hraw : HasDerivWithinAt P
            (∑ r ∈ Finset.range (p - 1),
              (∏ v ∈ (Finset.range (p - 1)).erase r, miuraInverse p b a₀ t (m + v)) •
                probRhs p (miuraInverse p b a₀ t) (m + r)) s t :=
          HasDerivWithinAt.fun_finsetProd fun r hr ↦ by
            rw [Finset.mem_range] at hr
            exact ih (m + r) (by omega) t ht
        have heq : (∑ r ∈ Finset.range (p - 1),
            (∏ v ∈ (Finset.range (p - 1)).erase r, miuraInverse p b a₀ t (m + v)) •
              probRhs p (miuraInverse p b a₀ t) (m + r)) =
            P t * ∑ r ∈ Finset.range (p - 1),
              (b t (m + r + 1) - if p ≤ m + r then b t (m + r - p) else 0) := by
          have hterm : ∀ r ∈ Finset.range (p - 1),
              (∏ v ∈ (Finset.range (p - 1)).erase r, miuraInverse p b a₀ t (m + v)) •
                probRhs p (miuraInverse p b a₀ t) (m + r) =
                P t * (b t (m + r + 1) - if p ≤ m + r then b t (m + r - p) else 0) := fun r hr ↦ by
            rw [smul_eq_mul, ha_prob (m + r), ← mul_assoc,
              mul_comm _ (miuraInverse p b a₀ t (m + r)),
              Finset.mul_prod_erase _ (fun v ↦ miuraInverse p b a₀ t (m + v)) hr]
          rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
        rwa [heq] at hraw
      have hdiv := (hb_deriv t ht m).div hP_deriv hP_ne
      have hval : (sumbRhs p (b t) m * P t -
          b t m * (P t * ∑ r ∈ Finset.range (p - 1),
            (b t (m + r + 1) - if p ≤ m + r then b t (m + r - p) else 0))) / P t ^ 2 =
          probRhs p (miuraInverse p b a₀ t) i := by
        rw [ha_prob i, miuraInverse_of_ge b a₀ t (not_lt.mp hi), sumbRhs_apply,
          Finset.sum_sub_distrib]
        have hpos := sum_Icc_sub_range_pred hp (b t) m
        have hneg := sum_Icc_min_sub_range_pred hp (b t) m
        have hmp : m + p = i + 1 := by omega
        have hite : (if 1 ≤ m then b t (m - 1) else 0) = if p ≤ i then b t (i - p) else 0 := by
          split_ifs with hm1 hpi
          · congr 1; omega
          · omega
          · omega
          · rfl
        change (b t m * ((∑ j ∈ Finset.Icc 1 p, b t (m + j)) -
            ∑ j ∈ Finset.Icc 1 (min p m), b t (m - j)) * P t -
          b t m * (P t * ((∑ r ∈ Finset.range (p - 1), b t (m + r + 1)) -
            ∑ r ∈ Finset.range (p - 1), if p ≤ m + r then b t (m + r - p) else 0))) / P t ^ 2 =
          b t m / P t * (b t (i + 1) - if p ≤ i then b t (i - p) else 0)
        rw [← hmp, ← hite]
        field_simp [hP_ne]
        linear_combination b t m * hpos - b t m * hneg
      rw [hfn]
      rwa [hval] at hdiv

/-- Left-inverse recovery: any nowhere-vanishing solution `a` of the semi-infinite multiplicative
Bogoyavlensky lattice on a convex interval `s` containing `0` is recovered from its forward Miura
image `b t := miuraForward p (a t)` and initial values `a 0` via `miuraInverse`. -/
theorem miuraInverse_miuraForward {p : ℕ} (hp : 1 ≤ p) {a : ℝ → ℕ → ℂ} {s : Set ℝ}
    (hs : Convex ℝ s) (h0 : (0 : ℝ) ∈ s) (ha_ne : ∀ t ∈ s, ∀ i, a t i ≠ 0)
    (ha_deriv : ∀ t ∈ s, ∀ i, HasDerivWithinAt (fun τ ↦ a τ i) (probRhs p (a t) i) s t) :
    ∀ t ∈ s, ∀ i, miuraInverse p (fun τ ↦ miuraForward p (a τ)) (a 0) t i = a t i := by
  let b : ℝ → ℕ → ℂ := fun τ ↦ miuraForward p (a τ)
  have hb_cont : ∀ k, ContinuousOn (fun τ ↦ b τ k) s := fun k t ht ↦
    (hasDerivWithinAt_miuraForward (ha_deriv t ht) k).continuousWithinAt
  intro t ht i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    by_cases hi : i < p - 1
    · rw [miuraInverse_of_lt b (a 0) t hi]
      let g : ℝ → ℂ := fun τ ↦ a τ i * Complex.exp (-(∫ u in (0 : ℝ)..τ, b u (i + 1)))
      have hg_deriv : ∀ τ ∈ s, HasDerivWithinAt g 0 s τ := fun τ hτ ↦ by
        have ha' : HasDerivWithinAt (fun u ↦ a u i) (a τ i * b τ (i + 1)) s τ := by
          have h := ha_deriv τ hτ i
          rwa [probRhs_eq_miuraForward, ite_eq_right_iff.mpr (by omega), sub_zero] at h
        have he' : HasDerivWithinAt (fun u ↦ Complex.exp (-(∫ v in (0 : ℝ)..u, b v (i + 1))))
            (Complex.exp (-(∫ v in (0 : ℝ)..τ, b v (i + 1))) * (-b τ (i + 1))) s τ :=
          (hasDerivWithinAt_intervalIntegral hs h0 (hb_cont (i + 1)) hτ).neg.cexp
        have hm := ha'.mul he'
        have hz : a τ i * b τ (i + 1) * Complex.exp (-(∫ v in (0 : ℝ)..τ, b v (i + 1))) +
            a τ i * (Complex.exp (-(∫ v in (0 : ℝ)..τ, b v (i + 1))) * (-b τ (i + 1))) = 0 := by
          ring
        rwa [hz] at hm
      have hconst : g t = g 0 := is_const_of_hasDerivWithinAt_zero hs hg_deriv ht h0
      simp only [g, intervalIntegral.integral_same, neg_zero, Complex.exp_zero, mul_one] at hconst
      calc a 0 i * Complex.exp (∫ u in (0 : ℝ)..t, b u (i + 1))
          = (a t i * Complex.exp (-(∫ u in (0 : ℝ)..t, b u (i + 1)))) *
              Complex.exp (∫ u in (0 : ℝ)..t, b u (i + 1)) := by rw [hconst]
        _ = a t i := by rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    · rw [miuraInverse_of_ge b (a 0) t (not_lt.mp hi)]
      have hprod : ∏ r ∈ Finset.range (p - 1), miuraInverse p b (a 0) t (i - (p - 1) + r) =
          ∏ r ∈ Finset.range (p - 1), a t (i - (p - 1) + r) :=
        Finset.prod_congr rfl fun r hr ↦ by rw [Finset.mem_range] at hr; exact ih _ (by omega)
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
      have hb_eq : b t (i - m) = (∏ r ∈ Finset.range m, a t (i - m + r)) * a t i := by
        rw [show b t (i - m) = ∏ r ∈ Finset.range (m + 1), a t (i - m + r) from rfl,
          Finset.prod_range_succ, show i - m + m = i by omega]
      have hne : ∏ r ∈ Finset.range m, a t (i - m + r) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun r _ ↦ ha_ne t ht _
      simp only [Nat.succ_sub_one] at hprod ⊢
      rw [hprod, hb_eq, mul_div_cancel_left₀ _ hne]

end SemiInfiniteInverse

/-! ### Bi-Infinite Inverse Miura Transformation and Semi-Infinite Equivalence -/

section BiInfiniteInverse

private def intDist (p : ℕ) (I i : ℤ) : ℕ :=
  if i < I then (I - i).toNat
  else if i < I + ↑(p - 1) then 0
  else (i - I).toNat

/-- Bi-infinite inverse Miura transformation of order `p` anchored at base index `I : ℤ`, using
exponential integrals on `I ≤ i < I + (p - 1)`, forward recursion for `I + (p - 1) ≤ i`, and
backward recursion for `i < I`. -/
def miuraInverseInt (p : ℕ) (I : ℤ) (b : ℝ → ℤ → ℂ) (a₀ : ℤ → ℂ) (t : ℝ) (i : ℤ) : ℂ :=
  if i < I then
    b t i / ∏ s : Fin (p - 1), miuraInverseInt p I b a₀ t (i + 1 + s.1)
  else if i < I + ↑(p - 1) then
    a₀ i * Complex.exp (∫ τ in (0 : ℝ)..t, (b τ (i + 1) - b τ (i - p)))
  else
    b t (i - ↑(p - 1)) / ∏ s : Fin (p - 1), miuraInverseInt p I b a₀ t (i - ↑(p - 1) + s.1)
termination_by intDist p I i
decreasing_by
  · have := s.isLt
    simp only [intDist]; split_ifs <;> omega
  · have := s.isLt
    simp only [intDist]; split_ifs <;> omega

/-- Value of `miuraInverseInt` on the anchor block `I ≤ i < I + (p - 1)`. -/
theorem miuraInverseInt_of_mem {p : ℕ} {I : ℤ} (b : ℝ → ℤ → ℂ) (a₀ : ℤ → ℂ) (t : ℝ) {i : ℤ}
    (h1 : I ≤ i) (h2 : i < I + ↑(p - 1)) :
    miuraInverseInt p I b a₀ t i =
      a₀ i * Complex.exp (∫ τ in (0 : ℝ)..t, (b τ (i + 1) - b τ (i - p))) := by
  rw [miuraInverseInt, ite_eq_right_iff.mpr (by omega),
    ite_eq_left_iff.mpr (fun h ↦ absurd h2 h)]

/-- Forward recurrence of `miuraInverseInt` for `I + (p - 1) ≤ i`. -/
theorem miuraInverseInt_of_ge {p : ℕ} {I : ℤ} (b : ℝ → ℤ → ℂ) (a₀ : ℤ → ℂ) (t : ℝ) {i : ℤ}
    (hi : I + ↑(p - 1) ≤ i) :
    miuraInverseInt p I b a₀ t i = b t (i - ↑(p - 1)) /
      ∏ s ∈ Finset.range (p - 1), miuraInverseInt p I b a₀ t (i - ↑(p - 1) + s) := by
  rw [miuraInverseInt, ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
    Fin.prod_univ_eq_prod_range (fun s ↦ miuraInverseInt p I b a₀ t (i - ↑(p - 1) + s)) (p - 1)]

/-- Backward recurrence of `miuraInverseInt` for `i < I`. -/
theorem miuraInverseInt_of_lt {p : ℕ} {I : ℤ} (b : ℝ → ℤ → ℂ) (a₀ : ℤ → ℂ) (t : ℝ) {i : ℤ}
    (hi : i < I) :
    miuraInverseInt p I b a₀ t i = b t i /
      ∏ s ∈ Finset.range (p - 1), miuraInverseInt p I b a₀ t (i + 1 + s) := by
  rw [miuraInverseInt, ite_eq_left_iff.mpr (fun h ↦ absurd hi h),
    Fin.prod_univ_eq_prod_range (fun s ↦ miuraInverseInt p I b a₀ t (i + 1 + s)) (p - 1)]

private lemma miuraInverseInt_ne_zero_of_upward {p : ℕ} {I : ℤ} {b : ℝ → ℤ → ℂ} {a₀ : ℤ → ℂ}
    {t : ℝ} {P : ℤ → Prop} (hP : ∀ {x y : ℤ}, P x → x ≤ y → P y) (hPI : P I)
    (ha₀ : ∀ j, I ≤ j → j < I + ↑(p - 1) → a₀ j ≠ 0) (hb : ∀ k, P k → b t k ≠ 0) :
    ∀ i, P i → miuraInverseInt p I b a₀ t i ≠ 0 := by
  suffices h : ∀ n : ℕ, ∀ i : ℤ, intDist p I i = n → P i → miuraInverseInt p I b a₀ t i ≠ 0 from
    fun i hi ↦ h (intDist p I i) i rfl hi
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i hn hPi
    by_cases h1 : i < I
    · rw [miuraInverseInt_of_lt b a₀ t h1]
      refine div_ne_zero (hb i hPi) (Finset.prod_ne_zero_iff.mpr fun r hr ↦ ?_)
      rw [Finset.mem_range] at hr
      refine ih (intDist p I (i + 1 + r)) ?_ (i + 1 + r) rfl (hP hPi (by omega))
      simp only [intDist] at hn ⊢; split_ifs at hn ⊢ <;> omega
    · by_cases h2 : i < I + ↑(p - 1)
      · rw [miuraInverseInt_of_mem b a₀ t (not_lt.mp h1) h2]
        exact mul_ne_zero (ha₀ i (not_lt.mp h1) h2) (Complex.exp_ne_zero _)
      · rw [miuraInverseInt_of_ge b a₀ t (not_lt.mp h2)]
        refine div_ne_zero (hb _ (hP hPI (by omega))) (Finset.prod_ne_zero_iff.mpr fun r hr ↦ ?_)
        rw [Finset.mem_range] at hr
        refine ih (intDist p I (i - ↑(p - 1) + r)) ?_ (i - ↑(p - 1) + r) rfl (hP hPI (by omega))
        simp only [intDist] at hn ⊢; split_ifs at hn ⊢ <;> omega

/-- Nowhere-vanishing of `miuraInverseInt` on `ℤ` whenever `a₀` is nonzero on the anchor block and
`b t` is nowhere-vanishing on `ℤ`. -/
theorem miuraInverseInt_ne_zero {p : ℕ} {I : ℤ} {b : ℝ → ℤ → ℂ} {a₀ : ℤ → ℂ} {t : ℝ}
    (ha₀ : ∀ j, I ≤ j → j < I + ↑(p - 1) → a₀ j ≠ 0) (hb : ∀ k : ℤ, b t k ≠ 0) (i : ℤ) :
    miuraInverseInt p I b a₀ t i ≠ 0 :=
  miuraInverseInt_ne_zero_of_upward (P := fun _ ↦ True) (fun _ _ ↦ trivial) trivial ha₀
    (fun k _ ↦ hb k) i trivial

private lemma miuraForwardInt_miuraInverseInt_of_upward {p : ℕ} (hp : 1 ≤ p) {I : ℤ}
    {b : ℝ → ℤ → ℂ} {a₀ : ℤ → ℂ} {t : ℝ} {P : ℤ → Prop}
    (hP : ∀ {x y : ℤ}, P x → x ≤ y → P y) (hPI : P I)
    (ha₀ : ∀ j, I ≤ j → j < I + ↑(p - 1) → a₀ j ≠ 0) (hb : ∀ k, P k → b t k ≠ 0)
    {i : ℤ} (hPi : P i) :
    miuraForwardInt p (miuraInverseInt p I b a₀ t) i = b t i := by
  have hne_all := miuraInverseInt_ne_zero_of_upward hP hPI ha₀ hb
  have hp1 : (p - 1) + 1 = p := by omega
  rw [miuraForwardInt_apply]
  by_cases hi : i < I
  · have hsplit := Finset.prod_range_succ' (fun r ↦ miuraInverseInt p I b a₀ t (i + ↑r)) (p - 1)
    rw [hp1] at hsplit
    rw [hsplit, Nat.cast_zero, add_zero, miuraInverseInt_of_lt b a₀ t hi]
    have hprod_eq : ∏ r ∈ Finset.range (p - 1), miuraInverseInt p I b a₀ t (i + ↑(r + 1)) =
        ∏ r ∈ Finset.range (p - 1), miuraInverseInt p I b a₀ t (i + 1 + r) :=
      Finset.prod_congr rfl fun r _ ↦ by congr 1; push_cast; ring
    have hne : ∏ r ∈ Finset.range (p - 1), miuraInverseInt p I b a₀ t (i + 1 + r) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun r _ ↦ hne_all _ (hP hPi (by omega))
    rw [hprod_eq, mul_div_cancel₀ _ hne]
  · have hsplit := Finset.prod_range_succ (fun r ↦ miuraInverseInt p I b a₀ t (i + ↑r)) (p - 1)
    rw [hp1] at hsplit
    rw [hsplit,
      miuraInverseInt_of_ge b a₀ t (by omega : I + ↑(p - 1) ≤ i + ↑(p - 1)),
      show i + ↑(p - 1) - ↑(p - 1) = i by ring]
    have hne : ∏ r ∈ Finset.range (p - 1), miuraInverseInt p I b a₀ t (i + r) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun r _ ↦ hne_all _ (hP hPi (by omega))
    exact mul_div_cancel₀ (b t i) hne

/-- Right-inverse property on `ℤ`: applying `miuraForwardInt` after `miuraInverseInt` recovers
`b t`. -/
theorem miuraForwardInt_miuraInverseInt {p : ℕ} (hp : 1 ≤ p) {I : ℤ} {b : ℝ → ℤ → ℂ} {a₀ : ℤ → ℂ}
    {t : ℝ} (ha₀ : ∀ j, I ≤ j → j < I + ↑(p - 1) → a₀ j ≠ 0) (hb : ∀ k : ℤ, b t k ≠ 0) (i : ℤ) :
    miuraForwardInt p (miuraInverseInt p I b a₀ t) i = b t i :=
  miuraForwardInt_miuraInverseInt_of_upward hp (P := fun _ ↦ True) (fun _ _ ↦ trivial) trivial
    ha₀ (fun k _ ↦ hb k) trivial

private lemma sum_Icc_int_fwd_pos {p : ℕ} (hp : 2 ≤ p) (f : ℤ → ℂ) (m : ℤ) :
    (∑ j ∈ Finset.Icc 1 p, f (m + j)) - ∑ r ∈ Finset.range (p - 1), f (m + r + 1) = f (m + p) := by
  have hr : ∑ r ∈ Finset.range (p - 1), f (m + r + 1) = ∑ j ∈ Finset.Icc 1 (p - 1), f (m + j) :=
    Finset.sum_nbij' (fun r ↦ r + 1) (fun j ↦ j - 1)
      (fun r hr ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_range] at hr; omega))
      (fun j hj ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hj; omega))
      (fun _ _ ↦ by omega)
      (fun j hj ↦ by rw [Finset.mem_Icc] at hj; omega)
      (fun _ _ ↦ by congr 1; push_cast; ring)
  have hIcc : Finset.Icc 1 p = insert p (Finset.Icc 1 (p - 1)) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hr, hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
  ring

private lemma sum_Icc_int_fwd_neg {p : ℕ} (hp : 2 ≤ p) (f : ℤ → ℂ) (m : ℤ) :
    (∑ j ∈ Finset.Icc 1 p, f (m - j)) - ∑ r ∈ Finset.range (p - 1), f (m + r - p) = f (m - 1) := by
  have hr : ∑ r ∈ Finset.range (p - 1), f (m + r - p) = ∑ j ∈ Finset.Icc 2 p, f (m - j) :=
    Finset.sum_nbij' (fun r ↦ p - r) (fun j ↦ p - j)
      (fun r hr ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_range] at hr; omega))
      (fun j hj ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hj; omega))
      (fun r hr ↦ by rw [Finset.mem_range] at hr; omega)
      (fun j hj ↦ by rw [Finset.mem_Icc] at hj; omega)
      (fun r hr ↦ by rw [Finset.mem_range] at hr; congr 1; omega)
  have hIcc : Finset.Icc 1 p = insert 1 (Finset.Icc 2 p) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hr, hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
  push_cast
  ring

private lemma sum_Icc_int_bwd_pos {p : ℕ} (hp : 2 ≤ p) (f : ℤ → ℂ) (i : ℤ) :
    (∑ j ∈ Finset.Icc 1 p, f (i + j)) - ∑ r ∈ Finset.range (p - 1), f (i + 1 + r + 1) =
      f (i + 1) := by
  have hr : ∑ r ∈ Finset.range (p - 1), f (i + 1 + r + 1) = ∑ j ∈ Finset.Icc 2 p, f (i + j) :=
    Finset.sum_nbij' (fun r ↦ r + 2) (fun j ↦ j - 2)
      (fun r hr ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_range] at hr; omega))
      (fun j hj ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hj; omega))
      (fun _ _ ↦ by omega)
      (fun j hj ↦ by rw [Finset.mem_Icc] at hj; omega)
      (fun _ _ ↦ by congr 1; push_cast; ring)
  have hIcc : Finset.Icc 1 p = insert 1 (Finset.Icc 2 p) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hr, hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
  push_cast
  ring

private lemma sum_Icc_int_bwd_neg {p : ℕ} (hp : 2 ≤ p) (f : ℤ → ℂ) (i : ℤ) :
    (∑ j ∈ Finset.Icc 1 p, f (i - j)) - ∑ r ∈ Finset.range (p - 1), f (i + 1 + r - p) =
      f (i - p) := by
  have hr : ∑ r ∈ Finset.range (p - 1), f (i + 1 + r - p) =
      ∑ j ∈ Finset.Icc 1 (p - 1), f (i - j) :=
    Finset.sum_nbij' (fun r ↦ p - 1 - r) (fun j ↦ p - 1 - j)
      (fun r hr ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_range] at hr; omega))
      (fun j hj ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hj; omega))
      (fun r hr ↦ by rw [Finset.mem_range] at hr; omega)
      (fun j hj ↦ by rw [Finset.mem_Icc] at hj; omega)
      (fun r hr ↦ by rw [Finset.mem_range] at hr; congr 1; omega)
  have hIcc : Finset.Icc 1 p = insert p (Finset.Icc 1 (p - 1)) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hr, hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
  ring

private lemma hasDerivWithinAt_miuraInverseInt_of_upward {p : ℕ} (hp : 2 ≤ p) {I : ℤ}
    {b : ℝ → ℤ → ℂ} {a₀ : ℤ → ℂ} {s : Set ℝ} (hs : Convex ℝ s) (h0 : (0 : ℝ) ∈ s)
    {P : ℤ → Prop} (hP : ∀ {x y : ℤ}, P x → x ≤ y → P y) (hPI : P I)
    (hb_ne : ∀ t ∈ s, ∀ k, P k → b t k ≠ 0)
    (hb_deriv : ∀ t ∈ s, ∀ k : ℤ, HasDerivWithinAt (fun τ ↦ b τ k) (sumbRhsInt p (b t) k) s t)
    (ha₀ : ∀ j, I ≤ j → j < I + ↑(p - 1) → a₀ j ≠ 0) :
    ∀ i, P i → ∀ t ∈ s, HasDerivWithinAt (fun τ ↦ miuraInverseInt p I b a₀ τ i)
      (miuraInverseInt p I b a₀ t i * (b t (i + 1) - b t (i - p))) s t := by
  have hb_cont : ∀ k : ℤ, ContinuousOn (fun τ ↦ b τ k) s := fun k t ht ↦
    (hb_deriv t ht k).continuousWithinAt
  suffices h : ∀ n : ℕ, ∀ i : ℤ, intDist p I i = n → P i → ∀ t ∈ s,
      HasDerivWithinAt (fun τ ↦ miuraInverseInt p I b a₀ τ i)
        (miuraInverseInt p I b a₀ t i * (b t (i + 1) - b t (i - p))) s t from
    fun i hPi t ht ↦ h (intDist p I i) i rfl hPi t ht
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i hn hPi t ht
    have hne_all := miuraInverseInt_ne_zero_of_upward hP hPI ha₀ (hb_ne t ht)
    by_cases h1 : i < I
    · have hfn : (fun τ ↦ miuraInverseInt p I b a₀ τ i) =
          fun τ ↦ b τ i / ∏ r ∈ Finset.range (p - 1), miuraInverseInt p I b a₀ τ (i + 1 + r) :=
        funext fun τ ↦ miuraInverseInt_of_lt b a₀ τ h1
      let Q : ℝ → ℂ := fun τ ↦ ∏ r ∈ Finset.range (p - 1), miuraInverseInt p I b a₀ τ (i + 1 + r)
      have hQ_ne : Q t ≠ 0 := Finset.prod_ne_zero_iff.mpr fun r _ ↦ hne_all _ (hP hPi (by omega))
      have hQ_deriv : HasDerivWithinAt Q
          (Q t * ∑ r ∈ Finset.range (p - 1), (b t (i + 1 + r + 1) - b t (i + 1 + r - p))) s t := by
        have hraw := HasDerivWithinAt.fun_finsetProd (u := Finset.range (p - 1))
          (f := fun r τ ↦ miuraInverseInt p I b a₀ τ (i + 1 + r))
          (f' := fun r ↦ miuraInverseInt p I b a₀ t (i + 1 + r) *
            (b t (i + 1 + r + 1) - b t (i + 1 + r - p)))
          fun r hr ↦ by
            rw [Finset.mem_range] at hr
            refine ih (intDist p I (i + 1 + r)) ?_ (i + 1 + r) rfl (hP hPi (by omega)) t ht
            simp only [intDist] at hn ⊢; split_ifs at hn ⊢ <;> omega
        have heq : (∑ r ∈ Finset.range (p - 1),
            (∏ v ∈ (Finset.range (p - 1)).erase r, miuraInverseInt p I b a₀ t (i + 1 + v)) •
              (miuraInverseInt p I b a₀ t (i + 1 + r) *
                (b t (i + 1 + r + 1) - b t (i + 1 + r - p)))) =
            Q t * ∑ r ∈ Finset.range (p - 1), (b t (i + 1 + r + 1) - b t (i + 1 + r - p)) := by
          have hterm : ∀ r ∈ Finset.range (p - 1),
              (∏ v ∈ (Finset.range (p - 1)).erase r, miuraInverseInt p I b a₀ t (i + 1 + v)) •
                (miuraInverseInt p I b a₀ t (i + 1 + r) *
                  (b t (i + 1 + r + 1) - b t (i + 1 + r - p))) =
                Q t * (b t (i + 1 + r + 1) - b t (i + 1 + r - p)) := fun r hr ↦ by
            rw [smul_eq_mul, ← mul_assoc, mul_comm _ (miuraInverseInt p I b a₀ t (i + 1 + r)),
              Finset.mul_prod_erase (Finset.range (p - 1))
                (fun v : ℕ ↦ miuraInverseInt p I b a₀ t (i + 1 + (v : ℤ))) hr]
          rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
        rwa [heq] at hraw
      have hdiv := (hb_deriv t ht i).div hQ_deriv hQ_ne
      have hval : (sumbRhsInt p (b t) i * Q t -
          b t i * (Q t * ∑ r ∈ Finset.range (p - 1),
            (b t (i + 1 + r + 1) - b t (i + 1 + r - p)))) / Q t ^ 2 =
          miuraInverseInt p I b a₀ t i * (b t (i + 1) - b t (i - p)) := by
        rw [miuraInverseInt_of_lt b a₀ t h1, sumbRhsInt_apply, Finset.sum_sub_distrib]
        have hpos := sum_Icc_int_bwd_pos hp (b t) i
        have hneg := sum_Icc_int_bwd_neg hp (b t) i
        change (b t i * ((∑ j ∈ Finset.Icc 1 p, b t (i + j)) -
            ∑ j ∈ Finset.Icc 1 p, b t (i - j)) * Q t -
          b t i * (Q t * ((∑ r ∈ Finset.range (p - 1), b t (i + 1 + r + 1)) -
            ∑ r ∈ Finset.range (p - 1), b t (i + 1 + r - p)))) / Q t ^ 2 =
          b t i / Q t * (b t (i + 1) - b t (i - p))
        field_simp [hQ_ne]
        linear_combination b t i * hpos - b t i * hneg
      rw [hfn]
      rwa [hval] at hdiv
    · by_cases h2 : i < I + ↑(p - 1)
      · have hfn : (fun τ ↦ miuraInverseInt p I b a₀ τ i) =
            fun τ ↦ a₀ i * Complex.exp (∫ u in (0 : ℝ)..τ, (b u (i + 1) - b u (i - p))) :=
          funext fun τ ↦ miuraInverseInt_of_mem b a₀ τ (not_lt.mp h1) h2
        rw [hfn, miuraInverseInt_of_mem b a₀ t (not_lt.mp h1) h2]
        have hcont_sub : ContinuousOn (fun x ↦ b x (i + 1) - b x (i - p)) s :=
          (hb_cont (i + 1)).sub (hb_cont (i - p))
        have hd := ((hasDerivWithinAt_intervalIntegral hs h0 hcont_sub ht).cexp).const_mul (a₀ i)
        simpa only [mul_assoc] using hd
      · set m := i - ↑(p - 1)
        have hfn : (fun τ ↦ miuraInverseInt p I b a₀ τ i) =
            fun τ ↦ b τ m / ∏ r ∈ Finset.range (p - 1), miuraInverseInt p I b a₀ τ (m + r) :=
          funext fun τ ↦ miuraInverseInt_of_ge b a₀ τ (not_lt.mp h2)
        let Q : ℝ → ℂ := fun τ ↦ ∏ r ∈ Finset.range (p - 1), miuraInverseInt p I b a₀ τ (m + r)
        have hQ_ne : Q t ≠ 0 := Finset.prod_ne_zero_iff.mpr fun r _ ↦ hne_all _ (hP hPI (by omega))
        have hQ_deriv : HasDerivWithinAt Q
            (Q t * ∑ r ∈ Finset.range (p - 1), (b t (m + r + 1) - b t (m + r - p))) s t := by
          have hraw := HasDerivWithinAt.fun_finsetProd (u := Finset.range (p - 1))
            (f := fun r τ ↦ miuraInverseInt p I b a₀ τ (m + r))
            (f' := fun r ↦ miuraInverseInt p I b a₀ t (m + r) *
              (b t (m + r + 1) - b t (m + r - p)))
            fun r hr ↦ by
              rw [Finset.mem_range] at hr
              refine ih (intDist p I (m + r)) ?_ (m + r) rfl (hP hPI (by omega)) t ht
              simp only [intDist] at hn ⊢; split_ifs at hn ⊢ <;> omega
          have heq : (∑ r ∈ Finset.range (p - 1),
              (∏ v ∈ (Finset.range (p - 1)).erase r, miuraInverseInt p I b a₀ t (m + v)) •
                (miuraInverseInt p I b a₀ t (m + r) *
                  (b t (m + r + 1) - b t (m + r - p)))) =
              Q t * ∑ r ∈ Finset.range (p - 1), (b t (m + r + 1) - b t (m + r - p)) := by
            have hterm : ∀ r ∈ Finset.range (p - 1),
                (∏ v ∈ (Finset.range (p - 1)).erase r, miuraInverseInt p I b a₀ t (m + v)) •
                  (miuraInverseInt p I b a₀ t (m + r) *
                    (b t (m + r + 1) - b t (m + r - p))) =
                  Q t * (b t (m + r + 1) - b t (m + r - p)) := fun r hr ↦ by
              rw [smul_eq_mul, ← mul_assoc, mul_comm _ (miuraInverseInt p I b a₀ t (m + r)),
                Finset.mul_prod_erase (Finset.range (p - 1))
                  (fun v : ℕ ↦ miuraInverseInt p I b a₀ t (m + (v : ℤ))) hr]
            rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
          rwa [heq] at hraw
        have hdiv := (hb_deriv t ht m).div hQ_deriv hQ_ne
        have hval : (sumbRhsInt p (b t) m * Q t -
            b t m * (Q t * ∑ r ∈ Finset.range (p - 1),
              (b t (m + r + 1) - b t (m + r - p)))) / Q t ^ 2 =
            miuraInverseInt p I b a₀ t i * (b t (i + 1) - b t (i - p)) := by
          rw [miuraInverseInt_of_ge b a₀ t (not_lt.mp h2), sumbRhsInt_apply,
            Finset.sum_sub_distrib]
          have hpos := sum_Icc_int_fwd_pos hp (b t) m
          have hneg := sum_Icc_int_fwd_neg hp (b t) m
          have hmp : m + p = i + 1 := by omega
          have hm1 : m - 1 = i - p := by omega
          change (b t m * ((∑ j ∈ Finset.Icc 1 p, b t (m + j)) -
              ∑ j ∈ Finset.Icc 1 p, b t (m - j)) * Q t -
            b t m * (Q t * ((∑ r ∈ Finset.range (p - 1), b t (m + r + 1)) -
              ∑ r ∈ Finset.range (p - 1), b t (m + r - p)))) / Q t ^ 2 =
            b t m / Q t * (b t (i + 1) - b t (i - p))
          rw [← hmp, ← hm1]
          field_simp [hQ_ne]
          linear_combination b t m * hpos - b t m * hneg
        rw [hfn]
        rwa [hval] at hdiv

/-- For `2 ≤ p`, the bi-infinite inverse Miura transformation maps a nowhere-vanishing solution of
`sumbRhsInt p` on `ℤ` over a convex interval `s` containing `0` to a solution of `probRhsInt p` on
`ℤ`. -/
theorem hasDerivWithinAt_miuraInverseInt {p : ℕ} (hp : 2 ≤ p) {I : ℤ} {b : ℝ → ℤ → ℂ}
    {a₀ : ℤ → ℂ} {s : Set ℝ} (hs : Convex ℝ s) (h0 : (0 : ℝ) ∈ s)
    (hb_ne : ∀ t ∈ s, ∀ k : ℤ, b t k ≠ 0)
    (hb_deriv : ∀ t ∈ s, ∀ k : ℤ, HasDerivWithinAt (fun τ ↦ b τ k) (sumbRhsInt p (b t) k) s t)
    (ha₀ : ∀ j, I ≤ j → j < I + ↑(p - 1) → a₀ j ≠ 0) (t : ℝ) (ht : t ∈ s) (i : ℤ) :
    HasDerivWithinAt (fun τ ↦ miuraInverseInt p I b a₀ τ i)
      (probRhsInt p (miuraInverseInt p I b a₀ t) i) s t := by
  have hd := hasDerivWithinAt_miuraInverseInt_of_upward hp hs h0 (P := fun _ ↦ True)
    (fun _ _ ↦ trivial) trivial (fun τ hτ k _ ↦ hb_ne τ hτ k) hb_deriv ha₀ i trivial t ht
  rw [probRhsInt_eq_miuraForwardInt,
    miuraForwardInt_miuraInverseInt (by omega) ha₀ (hb_ne t ht),
    miuraForwardInt_miuraInverseInt (by omega) ha₀ (hb_ne t ht)]
  exact hd

/-- Extension of a semi-infinite sequence `b : ℝ → ℕ → ℂ` to `ℤ` by `0` on negative indices. -/
def extendZero (b : ℝ → ℕ → ℂ) (t : ℝ) (k : ℤ) : ℂ :=
  if 0 ≤ k then b t k.toNat else 0

theorem extendZero_def (b : ℝ → ℕ → ℂ) (t : ℝ) (k : ℤ) :
    extendZero b t k = if 0 ≤ k then b t k.toNat else 0 := by rfl

@[simp, grind =] theorem extendZero_apply (b : ℝ → ℕ → ℂ) (t : ℝ) (k : ℤ) :
    extendZero b t k = if 0 ≤ k then b t k.toNat else 0 := by rfl

theorem extendZero_natCast (b : ℝ → ℕ → ℂ) (t : ℝ) (n : ℕ) :
    extendZero b t n = b t n := by simp [extendZero_apply]

/-- Zero-extending a semi-infinite solution of `sumbRhs p` to `ℤ` yields a solution of
`sumbRhsInt p` at every site `k : ℤ`. -/
theorem hasDerivWithinAt_extendZero {p : ℕ} {b : ℝ → ℕ → ℂ} {s : Set ℝ} {t : ℝ}
    (hb : ∀ n : ℕ, HasDerivWithinAt (fun τ ↦ b τ n) (sumbRhs p (b t) n) s t) (k : ℤ) :
    HasDerivWithinAt (fun τ ↦ extendZero b τ k) (sumbRhsInt p (extendZero b t) k) s t := by
  by_cases hk : 0 ≤ k
  · lift k to ℕ using hk
    have hfn : (fun τ ↦ extendZero b τ k) = fun τ ↦ b τ k := funext fun τ ↦ extendZero_natCast b τ k
    have hrhs : sumbRhsInt p (extendZero b t) k = sumbRhs p (b t) k := by
      rw [sumbRhsInt_apply, sumbRhs_apply, extendZero_natCast]
      have hsum1 : ∑ j ∈ Finset.Icc 1 p, extendZero b t (↑k + ↑j) =
          ∑ j ∈ Finset.Icc 1 p, b t (k + j) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [← Nat.cast_add, extendZero_natCast]
      have hsub : Finset.Icc 1 (min p k) ⊆ Finset.Icc 1 p :=
        Finset.Icc_subset_Icc_right (min_le_left p k)
      have hzero : ∀ j ∈ Finset.Icc 1 p, j ∉ Finset.Icc 1 (min p k) →
          extendZero b t ((k : ℤ) - (j : ℤ)) = 0 := fun j hj hnot ↦ by
        rw [Finset.mem_Icc] at hj hnot
        rw [extendZero_apply, ite_eq_right_iff.mpr (by omega)]
      have hsum2 : ∑ j ∈ Finset.Icc 1 p, extendZero b t (↑k - ↑j) =
          ∑ j ∈ Finset.Icc 1 (min p k), b t (k - j) := by
        rw [← Finset.sum_subset hsub hzero]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_Icc] at hj
        rw [show (k : ℤ) - (j : ℤ) = ((k - j : ℕ) : ℤ) by omega, extendZero_natCast]
      rw [hsum1, hsum2]
    rw [hfn, hrhs]
    exact hb k
  · have hfn : (fun τ ↦ extendZero b τ k) = fun _ ↦ 0 :=
      funext fun τ ↦ by rw [extendZero_apply, ite_eq_right_iff.mpr (by omega)]
    have hrhs : sumbRhsInt p (extendZero b t) k = 0 := by
      rw [sumbRhsInt_apply, extendZero_apply, ite_eq_right_iff.mpr (by omega), zero_mul]
    rw [hfn, hrhs]
    exact hasDerivWithinAt_const t s 0

/-- Equivalence of anchored bi-infinite and semi-infinite inverse Miura procedures: for a
semi-infinite solution `b` extended by `0` on negative indices and any anchor `I : ℕ`, running
`miuraInverseInt` from `I` yields the exact same semi-infinite trajectory as running `miuraInverse`
with the induced initial data at `t = 0`. -/
theorem miuraInverseInt_extendZero_eq_miuraInverse {p : ℕ} (hp : 2 ≤ p) (I : ℕ)
    {b : ℝ → ℕ → ℂ} {a₀ : ℤ → ℂ} {s : Set ℝ} (hs : Convex ℝ s) (h0 : (0 : ℝ) ∈ s)
    (hb_ne : ∀ t ∈ s, ∀ k : ℕ, b t k ≠ 0)
    (hb_deriv : ∀ t ∈ s, ∀ k : ℕ, HasDerivWithinAt (fun τ ↦ b τ k) (sumbRhs p (b t) k) s t)
    (ha₀ : ∀ j : ℤ, (I : ℤ) ≤ j → j < (I : ℤ) + ↑(p - 1) → a₀ j ≠ 0) :
    ∀ t ∈ s, ∀ n : ℕ,
      miuraInverseInt p (I : ℤ) (extendZero b) a₀ t n =
        miuraInverse p b (fun k ↦ miuraInverseInt p (I : ℤ) (extendZero b) a₀ 0 k) t n := by
  let a : ℝ → ℕ → ℂ := fun τ n ↦ miuraInverseInt p (I : ℤ) (extendZero b) a₀ τ n
  have hne : ∀ t ∈ s, ∀ n : ℕ, a t n ≠ 0 := fun t ht n ↦
    miuraInverseInt_ne_zero_of_upward (P := fun k : ℤ ↦ 0 ≤ k) (fun hx hxy ↦ hx.trans hxy)
      (Int.natCast_nonneg I) ha₀ (fun k hk ↦ by
        lift k to ℕ using hk
        exact (extendZero_natCast b t k).symm ▸ hb_ne t ht k) n (Int.natCast_nonneg n)
  have hfwd : ∀ t ∈ s, ∀ n : ℕ, miuraForward p (a t) n = b t n := fun t ht n ↦ by
    have h := miuraForwardInt_miuraInverseInt_of_upward (by omega : 1 ≤ p)
      (P := fun k : ℤ ↦ 0 ≤ k) (fun hx hxy ↦ hx.trans hxy) (Int.natCast_nonneg I) ha₀
      (fun k hk ↦ by lift k to ℕ using hk; exact (extendZero_natCast b t k).symm ▸ hb_ne t ht k)
      (Int.natCast_nonneg n)
    rw [extendZero_natCast] at h
    rw [← h, miuraForward_apply, miuraForwardInt_apply]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    simp only [a, Nat.cast_add]
  have hderiv : ∀ t ∈ s, ∀ n : ℕ, HasDerivWithinAt (fun τ ↦ a τ n) (probRhs p (a t) n) s t :=
    fun t ht n ↦ by
      have hd := hasDerivWithinAt_miuraInverseInt_of_upward hp hs h0
        (P := fun k : ℤ ↦ 0 ≤ k) (fun hx hxy ↦ hx.trans hxy) (Int.natCast_nonneg I)
        (fun τ hτ k hk ↦ by
          lift k to ℕ using hk
          exact (extendZero_natCast b τ k).symm ▸ hb_ne τ hτ k)
        (fun τ hτ k ↦ hasDerivWithinAt_extendZero (hb_deriv τ hτ) k) ha₀ n
        (Int.natCast_nonneg n) t ht
      have hprob : probRhs p (a t) n =
          a t n * (extendZero b t ((n : ℤ) + 1) - extendZero b t ((n : ℤ) - p)) := by
        rw [probRhs_eq_miuraForward, hfwd t ht (n + 1),
          show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by omega, extendZero_natCast]
        congr 2
        by_cases hpn : p ≤ n
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hpn h, hfwd t ht (n - p),
            show (n : ℤ) - p = ((n - p : ℕ) : ℤ) by omega, extendZero_natCast]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpn, extendZero_apply,
            ite_eq_right_iff.mpr (by omega)]
      rwa [hprob]
  have hrec := miuraInverse_miuraForward (by omega : 1 ≤ p) hs h0 hne hderiv
  have hcongr : ∀ t ∈ s, ∀ n : ℕ,
      miuraInverse p (fun τ ↦ miuraForward p (a τ)) (a 0) t n = miuraInverse p b (a 0) t n := by
    intro t ht n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < p - 1
      · rw [miuraInverse_of_lt _ _ t hn, miuraInverse_of_lt _ _ t hn]
        congr 2
        refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
        exact hfwd τ (hs.ordConnected.uIcc_subset h0 ht hτ) (n + 1)
      · rw [miuraInverse_of_ge _ _ t (not_lt.mp hn), miuraInverse_of_ge _ _ t (not_lt.mp hn),
          hfwd t ht (n - (p - 1))]
        congr 1
        refine Finset.prod_congr rfl fun r hr ↦ ?_
        rw [Finset.mem_range] at hr
        exact ih _ (by omega)
  intro t ht n
  exact (hrec t ht n).symm.trans (hcongr t ht n)

end BiInfiniteInverse

/-! ### Diagonal-Transpose Similarity, Moment Transformations, and Hankel Determinants -/

section MomentAndDeterminantTransformations

private lemma matL1_mul_prod_eq_prod_mul_matL2 (p : ℕ) (a : ℕ → ℂ) (i j : ℕ) :
    matL1 p a i j * (∏ s ∈ Finset.range j, a s) =
      (∏ s ∈ Finset.range i, a s) * matL2 p (miuraForward p a) j i := by
  rw [matL1_apply, matL2_apply]
  by_cases h1 : j = i + p
  · subst h1
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      ite_eq_right_iff.mpr (by omega : i = i + p + 1 → (1 : ℂ) = miuraForward p a i),
      one_mul, miuraForward_apply, Finset.prod_range_add]
  · simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h h1)]
    by_cases h2 : i = j + 1
    · subst h2
      simp only [↓reduceIte, mul_one, Finset.prod_range_succ, mul_comm]
    · simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h h2), zero_mul, mul_zero]

/-- Infinite diagonal-transpose similarity between all powers of the Lax matrices `cfL1 p a` and
`cfL2 p (miuraForward p a)`:
`(cfL1 p a ^ k) i j * (∏ s ∈ range j, a s) = (∏ s ∈ range i, a s) * (cfL2 p b ^ k) j i`. -/
theorem cfL1_pow_eq_prod_mul_cfL2_pow (p : ℕ) (a : ℕ → ℂ) (k i j : ℕ) :
    (cfL1 p a ^ k) i j * (∏ s ∈ Finset.range j, a s) =
      (∏ s ∈ Finset.range i, a s) * (cfL2 p (miuraForward p a) ^ k) j i := by
  have hL1 : BandOperator.IsBanded p 1 (cfL1 p a).toMatrix := by
    simpa [cfL1_def] using isBanded_matL1 p a
  have hL2 : BandOperator.IsBanded 1 p (cfL2 p (miuraForward p a)).toMatrix := by
    simpa [cfL2_def] using isBanded_matL2 p (miuraForward p a)
  induction k generalizing j with
  | zero =>
    rw [pow_zero, pow_zero]
    by_cases hij : i = j
    · subst hij; simp
    · rw [Matrix.ColFinite.one_apply_ne hij, Matrix.ColFinite.one_apply_ne (Ne.symm hij),
        zero_mul, mul_zero]
  | succ k ih =>
    rw [pow_succ, pow_succ',
      BandOperator.mul_apply_eq_sum_Icc_right (cfL1 p a ^ k) (cfL1 p a) hL1 i j,
      BandOperator.mul_apply_eq_sum_Icc (cfL2 p (miuraForward p a))
        (cfL2 p (miuraForward p a) ^ k) hL2 j i,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    calc (cfL1 p a ^ k) i r * cfL1 p a r j * (∏ s ∈ Finset.range j, a s)
        = (cfL1 p a ^ k) i r * (cfL1 p a r j * ∏ s ∈ Finset.range j, a s) := by ring
      _ = (cfL1 p a ^ k) i r *
            ((∏ s ∈ Finset.range r, a s) * cfL2 p (miuraForward p a) j r) := by
          rw [cfL1_apply, cfL2_apply, matL1_mul_prod_eq_prod_mul_matL2]
      _ = ((cfL1 p a ^ k) i r * ∏ s ∈ Finset.range r, a s) * cfL2 p (miuraForward p a) j r := by
          ring
      _ = ((∏ s ∈ Finset.range i, a s) * (cfL2 p (miuraForward p a) ^ k) r i) *
            cfL2 p (miuraForward p a) j r := by rw [ih r]
      _ = (∏ s ∈ Finset.range i, a s) *
            (cfL2 p (miuraForward p a) j r * (cfL2 p (miuraForward p a) ^ k) r i) := by ring

/-- Multiplicative moment identity relating `L1` and `L2` under the direct Miura transformation:
`momentL1 p a k l = momentL1 p a l l * momentL2 p (miuraForward p a) k l`. -/
theorem momentL1_eq_momentL1_self_mul_momentL2 (p : ℕ) (a : ℕ → ℂ) (k l : ℕ) :
    momentL1 p a k l = momentL1 p a l l * momentL2 p (miuraForward p a) k l := by
  have h := cfL1_pow_eq_prod_mul_cfL2_pow p a k l 0
  rw [Finset.range_zero, Finset.prod_empty, mul_one, ← momentL1_apply, ← momentL2_apply,
    ← momentL1_self p a l] at h
  exact h

/-- Nonvanishing of the leading diagonal moment `momentL1 p a l l` for nowhere-vanishing `a`. -/
theorem momentL1_self_ne_zero (p : ℕ) {a : ℕ → ℂ} (ha : ∀ i, a i ≠ 0) (l : ℕ) :
    momentL1 p a l l ≠ 0 := by
  rw [momentL1_self, Finset.prod_ne_zero_iff]
  exact fun s _ ↦ ha s

/-- Direct moment transformation under the Miura mapping `b = miuraForward p a`:
`momentL1 p a k l / momentL1 p a l l = momentL2 p (miuraForward p a) k l`. -/
theorem theorem3_miura_direct (p : ℕ) {a : ℕ → ℂ} (ha : ∀ i, a i ≠ 0) (k l : ℕ) :
    momentL1 p a k l / momentL1 p a l l = momentL2 p (miuraForward p a) k l := by
  rw [momentL1_eq_momentL1_self_mul_momentL2,
    mul_div_cancel_left₀ _ (momentL1_self_ne_zero p ha l)]

/-- Time-dependent direct moment transformation along any semi-infinite solution `IsProbSol p a s`.
-/
theorem theorem3_miura_direct_sol {p : ℕ} {a : ℝ → ℕ → ℂ} {s : Set ℝ} (ha : IsProbSol p a s)
    {t : ℝ} (ht : t ∈ s) (k l : ℕ) :
    momentL1 p (a t) k l / momentL1 p (a t) l l = momentL2 p (miuraForward p (a t)) k l :=
  theorem3_miura_direct p (ha.ne_zero ht) k l

/-- Converse moment transformation at index `l = 0` (`S_k^1 = \tilde S_k^1`). -/
theorem theorem3_miura_converse_zero {p : ℕ} (hp : 1 ≤ p) {b : ℝ → ℕ → ℂ} {a₀ : ℕ → ℂ} {t : ℝ}
    (ha₀ : ∀ j < p - 1, a₀ j ≠ 0) (hb : ∀ i, b t i ≠ 0) (k : ℕ) :
    momentL1 p (miuraInverse p b a₀ t) k 0 = momentL2 p (b t) k 0 := by
  rw [momentL1_eq_momentL1_self_mul_momentL2, momentL1_zero_zero, one_mul]
  congr 1
  funext i
  exact miuraForward_miuraInverse hp ha₀ hb i

/-- Converse moment transformation expressing `momentL1` of `miuraInverse p b a₀ t` in terms of
`momentL2` of `b` and the exponential integral of `momentL2 p (b τ) (l + p + 1) l -
momentL2 p (b τ) (p + 1) 0` for `l < p`. -/
theorem theorem3_miura_converse {p : ℕ} (hp : 2 ≤ p) {b : ℝ → ℕ → ℂ} {a₀ : ℕ → ℂ} {s : Set ℝ}
    (hs : Convex ℝ s) (h0 : (0 : ℝ) ∈ s) (hb_cont : ∀ i, ContinuousOn (fun τ ↦ b τ i) s)
    (hb_ne : ∀ t ∈ s, ∀ i, b t i ≠ 0) (ha₀ : ∀ j < p - 1, a₀ j ≠ 0) {t : ℝ} (ht : t ∈ s)
    {l : ℕ} (hl : l < p) (k : ℕ) :
    momentL1 p (miuraInverse p b a₀ t) k l =
      (∏ j ∈ Finset.range l, a₀ j) *
        Complex.exp (∫ τ in (0 : ℝ)..t,
          (momentL2 p (b τ) (l + p + 1) l - momentL2 p (b τ) (p + 1) 0)) *
        momentL2 p (b t) k l := by
  have hfwd : miuraForward p (miuraInverse p b a₀ t) = b t :=
    funext fun i ↦ miuraForward_miuraInverse (by omega) ha₀ (hb_ne t ht) i
  rw [momentL1_eq_momentL1_self_mul_momentL2, hfwd, momentL1_self]
  congr 1
  have hprod : ∏ j ∈ Finset.range l, miuraInverse p b a₀ t j =
      ∏ j ∈ Finset.range l, (a₀ j * Complex.exp (∫ τ in (0 : ℝ)..t, b τ (j + 1))) :=
    Finset.prod_congr rfl fun j hj ↦ by
      rw [Finset.mem_range] at hj
      exact miuraInverse_of_lt b a₀ t (by omega)
  have hint : ∀ j ∈ Finset.range l, IntervalIntegrable (fun τ ↦ b τ (j + 1))
      MeasureTheory.volume 0 t := fun j _ ↦
    ((hb_cont (j + 1)).mono (hs.ordConnected.uIcc_subset h0 ht)).intervalIntegrable
  have hsum : ∀ τ : ℝ, (∑ j ∈ Finset.range l, b τ (j + 1)) =
      momentL2 p (b τ) (l + p + 1) l - momentL2 p (b τ) (p + 1) 0 := fun τ ↦ by
    rw [momentL2_add_q_add_one p (b τ) l,
      show p + 1 = 0 + p + 1 by omega, momentL2_add_q_add_one p (b τ) 0,
      Finset.sum_range_succ', Finset.range_one, Finset.sum_singleton, add_sub_cancel_right]
  rw [hprod, Finset.prod_mul_distrib, ← Complex.exp_sum,
    ← intervalIntegral.integral_finsetSum hint]
  simp_rw [hsum]

/-- Time-dependent converse moment transformation along any semi-infinite solution `IsSumbSol p b s`
on a convex interval `s` containing `0`. -/
theorem theorem3_miura_converse_sol {p : ℕ} (hp : 2 ≤ p) {b : ℝ → ℕ → ℂ} {a₀ : ℕ → ℂ} {s : Set ℝ}
    (hs : Convex ℝ s) (h0 : (0 : ℝ) ∈ s) (hb : IsSumbSol p b s) (ha₀ : ∀ j < p - 1, a₀ j ≠ 0)
    {t : ℝ} (ht : t ∈ s) {l : ℕ} (hl : l < p) (k : ℕ) :
    momentL1 p (miuraInverse p b a₀ t) k l =
      (∏ j ∈ Finset.range l, a₀ j) *
        Complex.exp (∫ τ in (0 : ℝ)..t,
          (momentL2 p (b τ) (l + p + 1) l - momentL2 p (b τ) (p + 1) 0)) *
        momentL2 p (b t) k l :=
  theorem3_miura_converse hp hs h0
    (fun i _τ hτ ↦ (hb.hasDerivWithinAt hτ i).continuousWithinAt)
    (fun _τ hτ i ↦ hb.ne_zero hτ i) ha₀ ht hl k

/-- Multiplicative generalized Hankel determinant transformation between `L1` and `L2`:
`Δ_k(L1) = (∏ i ∈ range (k + 1), momentL1 p a (i % p) (i % p)) * Δ_k(L2)`. -/
theorem hankelDet_momentL1_eq_prod_mul_hankelDet_momentL2 (p : ℕ) (a : ℕ → ℂ) (k : ℕ) :
    BandOperator.hankelDet p 1 (fun l m _ ↦ momentL1 p a l m) k =
      (∏ i ∈ Finset.range (k + 1), momentL1 p a (i % p) (i % p)) *
        BandOperator.hankelDet 1 p (fun l _ n ↦ momentL2 p (miuraForward p a) l n) k := by
  let c : Fin (k + 1) → ℂ := fun i ↦ momentL1 p a (i.1 % p) (i.1 % p)
  have hmat : BandOperator.hankelSubmatrix p 1 (fun l m _ ↦ momentL1 p a l m) k =
      Matrix.diagonal c *
        Matrix.transpose
          (BandOperator.hankelSubmatrix 1 p (fun l _ n ↦ momentL2 p (miuraForward p a) l n) k) := by
    ext i j
    simp only [BandOperator.hankelSubmatrix_apply, BandOperator.hankelEntry_def, Nat.div_one,
      Matrix.diagonal_mul, Matrix.transpose_apply, c]
    rw [add_comm (j.1) (i.1 / p), momentL1_eq_momentL1_self_mul_momentL2]
  rw [BandOperator.hankelDet_def, BandOperator.hankelDet_def, hmat, Matrix.det_mul,
    Matrix.det_diagonal, Matrix.det_transpose,
    Fin.prod_univ_eq_prod_range (fun i ↦ momentL1 p a (i % p) (i % p)) (k + 1)]

/-- Quotient generalized Hankel determinant transformation between `L1` and `L2` for all `k : ℕ`. -/
theorem hankelDet_momentL2_eq_div_hankelDet_momentL1 (p : ℕ) {a : ℕ → ℂ} (ha : ∀ i, a i ≠ 0)
    (k : ℕ) :
    BandOperator.hankelDet 1 p (fun l _ n ↦ momentL2 p (miuraForward p a) l n) k =
      BandOperator.hankelDet p 1 (fun l m _ ↦ momentL1 p a l m) k /
        ∏ i ∈ Finset.range (k + 1), momentL1 p a (i % p) (i % p) := by
  rw [hankelDet_momentL1_eq_prod_mul_hankelDet_momentL2]
  have hne : ∏ i ∈ Finset.range (k + 1), momentL1 p a (i % p) (i % p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ momentL1_self_ne_zero p ha (i % p)
  exact (mul_div_cancel_left₀ _ hne).symm

/-- Leading generalized Hankel determinant transformation for `k < p`:
`Δ_k(L2) = Δ_k(L1) / ∏ i ∈ range (k + 1), momentL1 p a i i`. -/
theorem hankelDet_momentL2_eq_div_of_lt {p : ℕ} {a : ℕ → ℂ} (ha : ∀ i, a i ≠ 0) {k : ℕ}
    (hk : k < p) :
    BandOperator.hankelDet 1 p (fun l _ n ↦ momentL2 p (miuraForward p a) l n) k =
      BandOperator.hankelDet p 1 (fun l m _ ↦ momentL1 p a l m) k /
        ∏ i ∈ Finset.range (k + 1), momentL1 p a i i := by
  rw [hankelDet_momentL2_eq_div_hankelDet_momentL1 p ha k]
  congr 1
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  rw [Nat.mod_eq_of_lt (by omega)]

/-- For `1 ≤ p` and `k < p`, the normalized leading Hankel determinant ratio
`Δ_k(L1) / ∏ i ∈ range (k + 1), momentL1 p a i i` equals `1`. -/
theorem hankelDet_momentL1_div_prod_eq_one_of_lt {p : ℕ} (hp : 1 ≤ p) {a : ℕ → ℂ}
    (ha : ∀ i, a i ≠ 0) {k : ℕ} (hk : k < p) :
    BandOperator.hankelDet p 1 (fun l m _ ↦ momentL1 p a l m) k /
      (∏ i ∈ Finset.range (k + 1), momentL1 p a i i) = 1 := by
  have hb : ∀ i, miuraForward p a i ≠ 0 := fun i ↦
    Finset.prod_ne_zero_iff.mpr fun s _ ↦ ha (i + s)
  rw [← hankelDet_momentL2_eq_div_of_lt ha hk, hankelDet_momentL2_lt_q hp hb hk]

private lemma prod_range_mod_eq_pow_mul {p : ℕ} (hp : 0 < p) (f : ℕ → ℂ) (k : ℕ) :
    ∏ i ∈ Finset.range (k + 1), f (i % p) =
      (∏ r ∈ Finset.range p, f r) ^ (k / p) * ∏ r ∈ Finset.range (k % p + 1), f r := by
  have hdiv : k + 1 = (k / p) * p + (k % p + 1) := by
    have hdm := Nat.div_add_mod k p
    rw [Nat.mul_comm p (k / p)] at hdm
    omega
  have hmul : ∀ h : ℕ, ∏ i ∈ Finset.range (h * p), f (i % p) =
      (∏ r ∈ Finset.range p, f r) ^ h := fun h ↦ by
    induction h with
    | zero => simp
    | succ h ih =>
      rw [Nat.succ_mul, Finset.prod_range_add, ih, pow_succ]
      congr 1
      refine Finset.prod_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_range] at hr
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr]
  rw [hdiv, Finset.prod_range_add, hmul (k / p)]
  congr 1
  refine Finset.prod_congr rfl fun r hr ↦ ?_
  rw [Finset.mem_range] at hr
  have hlt : r < p := lt_of_lt_of_le hr (Nat.succ_le_of_lt (Nat.mod_lt k hp))
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt]

/-- Quotient generalized Hankel determinant formula grouped by Euclidean division `k = (k / p) * p
+ (k % p)`. -/
theorem hankelDet_momentL2_eq_div_pow_mul {p : ℕ} (hp : 1 ≤ p) {a : ℕ → ℂ} (ha : ∀ i, a i ≠ 0)
    (k : ℕ) :
    BandOperator.hankelDet 1 p (fun l _ n ↦ momentL2 p (miuraForward p a) l n) k =
      BandOperator.hankelDet p 1 (fun l m _ ↦ momentL1 p a l m) k /
        ((∏ r ∈ Finset.range p, momentL1 p a r r) ^ (k / p) *
          ∏ r ∈ Finset.range (k % p + 1), momentL1 p a r r) := by
  rw [hankelDet_momentL2_eq_div_hankelDet_momentL1 p ha k,
    prod_range_mod_eq_pow_mul (by omega : 0 < p) (fun r ↦ momentL1 p a r r) k]

/-- Block-grouped product formula for the generalized Hankel determinant `Δ_{i + p}(L2)` of the
direct Miura image `b = miuraForward p a`. -/
theorem hankelDet_momentL2_miuraForward_eq_block_prod {p : ℕ} (hp : 1 ≤ p) {a : ℕ → ℂ}
    (ha : ∀ i, a i ≠ 0) (i : ℕ) :
    let b := miuraForward p a
    let h := (i + p) / p
    BandOperator.hankelDet 1 p (fun l _ n ↦ momentL2 p b l n) (i + p) =
      (∏ t ∈ Finset.Ico 1 h,
        (∏ s ∈ Finset.Icc (i + 1 - t * p) (i - (t - 1) * p), b s) ^ t) *
        (∏ s ∈ Finset.range (i + 1 - (h - 1) * p), b s) ^ h := by
  intro b h
  have hb : ∀ k, b k ≠ 0 := fun k ↦ Finset.prod_ne_zero_iff.mpr fun s _ ↦ ha (k + s)
  have hM := isBandMatrix_matL2 hp hb
  have hcf : BandOperator.toColFinite (matL2 p b) hM.isBanded = cfL2 p b := by
    ext r c; rw [BandOperator.toColFinite_apply, cfL2_apply]
  have hdet_eq : BandOperator.hankelDet 1 p (fun l _ n ↦ momentL2 p b l n) (i + p) =
      BandOperator.hankelDet 1 p
        (BandOperator.moment (BandOperator.toColFinite (matL2 p b) hM.isBanded)) (i + p) := by
    rw [BandOperator.hankelDet_def, BandOperator.hankelDet_def]
    congr 1; ext r c
    simp only [BandOperator.hankelSubmatrix_apply, BandOperator.hankelEntry_def, Nat.mod_one,
      momentL2_def, hcf]
  rw [hdet_eq, lemma1_hankelDet_add_q hM i]
  have hsub : ∀ s, matL2 p b (s + p) s = b s := fun s ↦ by
    rw [matL2_apply]; split_ifs <;> first | omega | rfl
  simp_rw [hsub]; rfl

end MomentAndDeterminantTransformations

end Papers.arxiv_2307_00288

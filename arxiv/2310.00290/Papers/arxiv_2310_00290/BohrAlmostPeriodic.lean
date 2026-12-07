module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chikara Nakayama, Tsuyoshi Yoneda,
   "Universality of almost periodic orbits in certain composite functions", arXiv:2310.00290
   (v7), https://arxiv.org/abs/2310.00290. Original paper copyright (c) 2025 the author(s),
   licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Bohr Almost Periodic Functions, Fejér Interpolation, and Asymptotic Uniqueness

This module formalizes Bohr almost periodic functions `ℝ → ℝ`, vector-valued almost periodic
functions `ℝ → EuclideanSpace ℝ (Fin d)`, and discrete almost periodic orbits
`ℕ → EuclideanSpace ℝ (Fin d)`, together with their algebraic and uniform-limit closure properties,
the discrete Fejér trigonometric interpolation kernel for periodic sequences, and Bohr's asymptotic
uniqueness theorem on `ℕ`.

## Main declarations

- `Papers.arxiv_2310_00290.trigPolyEval`, `Papers.arxiv_2310_00290.trigPolyEval_def`,
  `Papers.arxiv_2310_00290.trigPolyEval_zero`,
  `Papers.arxiv_2310_00290.trigPolyEval_add_shift`: complex trigonometric polynomial evaluator
  and shift rules.
- `Papers.arxiv_2310_00290.IsAlmostPeriodic`, `Papers.arxiv_2310_00290.isAlmostPeriodic_def`,
  `Papers.arxiv_2310_00290.isAlmostPeriodic_iff`,
  `Papers.arxiv_2310_00290.isAlmostPeriodic_iff_forall_le`,
  `Papers.arxiv_2310_00290.isAlmostPeriodic_iff_sSup`: Bohr almost periodic real-valued functions
  and equivalent bounded/supremum formulations.
- `Papers.arxiv_2310_00290.IsAlmostPeriodicVec`,
  `Papers.arxiv_2310_00290.IsAlmostPeriodicOrbit`: vector-valued Bohr almost periodic functions
  and discrete almost periodic orbits in `EuclideanSpace ℝ (Fin d)`.
- `Papers.arxiv_2310_00290.isAlmostPeriodic_const`,
  `Papers.arxiv_2310_00290.isAlmostPeriodic_zero`,
  `Papers.arxiv_2310_00290.isAlmostPeriodic_re_trigPolyEval`,
  `Papers.arxiv_2310_00290.isAlmostPeriodic_cos`,
  `Papers.arxiv_2310_00290.isAlmostPeriodic_sin`,
  `Papers.arxiv_2310_00290.IsAlmostPeriodic.add`,
  `Papers.arxiv_2310_00290.IsAlmostPeriodic.sub`,
  `Papers.arxiv_2310_00290.IsAlmostPeriodic.neg`,
  `Papers.arxiv_2310_00290.IsAlmostPeriodic.const_mul`,
  `Papers.arxiv_2310_00290.IsAlmostPeriodic.sum`,
  `Papers.arxiv_2310_00290.IsAlmostPeriodic.comp_add_right`,
  `Papers.arxiv_2310_00290.IsAlmostPeriodic.comp_sub_right`,
  `Papers.arxiv_2310_00290.IsAlmostPeriodicVec.of_uniform_approx`: algebraic and uniform-limit
  closure for scalar and vector-valued Bohr almost periodic functions.
- `Papers.arxiv_2310_00290.fejerInterpKernel`,
  `Papers.arxiv_2310_00290.isAlmostPeriodic_fejerInterpKernel`,
  `Papers.arxiv_2310_00290.fejerInterpKernel_int`,
  `Papers.arxiv_2310_00290.sum_fejerInterpKernel_eq_one`,
  `Papers.arxiv_2310_00290.fejerInterpVec`, `Papers.arxiv_2310_00290.fejerInterpVec_nat`,
  `Papers.arxiv_2310_00290.norm_fejerInterpVec_le`: discrete Fejér trigonometric interpolation
  for periodic sequences in `EuclideanSpace ℝ (Fin d)`.
- `Papers.arxiv_2310_00290.exists_arbitrarily_large_almost_period_trigPolyEval`,
  `Papers.arxiv_2310_00290.eq_zero_of_isAlmostPeriodic_of_tendsto_zero`,
  `Papers.arxiv_2310_00290.eq_on_nat_of_isAlmostPeriodicVec_of_tendsto`,
  `Papers.arxiv_2310_00290.eq_of_isAlmostPeriodicOrbit_of_tendsto`: arbitrarily large almost
  periods for trigonometric polynomials and Bohr's asymptotic uniqueness theorem on `ℕ`.

## Source correspondence

`arXiv:2310.00290v7` (`main.tex`):

- Lines 174–190: `Papers.arxiv_2310_00290.trigPolyEval`,
  `Papers.arxiv_2310_00290.IsAlmostPeriodic`,
  `Papers.arxiv_2310_00290.isAlmostPeriodic_iff_sSup`,
  `Papers.arxiv_2310_00290.IsAlmostPeriodicVec`,
  `Papers.arxiv_2310_00290.IsAlmostPeriodicOrbit`.
- Supporting results for periodic-sequence trigonometric interpolation and asymptotic uniqueness:
  `Papers.arxiv_2310_00290.fejerInterpKernel`, `Papers.arxiv_2310_00290.fejerInterpVec`, and
  `Papers.arxiv_2310_00290.eq_of_isAlmostPeriodicOrbit_of_tendsto`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_00290

open Finset

/-! ### 1. Bohr Almost Periodic Functions and Orbits -/

section Definitions

/-- Evaluates the complex trigonometric polynomial `∑ k : Fin M, c k * exp (i * lam k * x)`
at `x : ℝ`. -/
noncomputable def trigPolyEval {M : ℕ} (c : Fin M → ℂ) (lam : Fin M → ℝ) (x : ℝ) : ℂ :=
  ∑ k : Fin M, c k * Complex.exp (Complex.I * (lam k : ℂ) * (x : ℂ))

theorem trigPolyEval_def {M : ℕ} (c : Fin M → ℂ) (lam : Fin M → ℝ) (x : ℝ) :
    trigPolyEval c lam x =
      ∑ k : Fin M, c k * Complex.exp (Complex.I * (lam k : ℂ) * (x : ℂ)) := by
  rfl

@[simp]
theorem trigPolyEval_zero {M : ℕ} (lam : Fin M → ℝ) (x : ℝ) :
    trigPolyEval (0 : Fin M → ℂ) lam x = 0 := by
  simp [trigPolyEval]

@[simp]
theorem trigPolyEval_add_shift {M : ℕ} (c : Fin M → ℂ) (lam : Fin M → ℝ) (x τ : ℝ) :
    trigPolyEval c lam (x + τ) =
      trigPolyEval (fun k ↦ c k * Complex.exp (Complex.I * (lam k : ℂ) * (τ : ℂ))) lam x := by
  simp only [trigPolyEval]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Complex.ofReal_add, mul_add, Complex.exp_add]
  ring

private theorem trigPolyEval_zero_len (c : Fin 0 → ℂ) (lam : Fin 0 → ℝ) (x : ℝ) :
    trigPolyEval c lam x = 0 := by
  simp [trigPolyEval]

private theorem trigPolyEval_addCases {M₁ M₂ : ℕ} (c₁ : Fin M₁ → ℂ) (lam₁ : Fin M₁ → ℝ)
    (c₂ : Fin M₂ → ℂ) (lam₂ : Fin M₂ → ℝ) (x : ℝ) :
    trigPolyEval (Fin.addCases c₁ c₂) (Fin.addCases lam₁ lam₂) x =
      trigPolyEval c₁ lam₁ x + trigPolyEval c₂ lam₂ x := by
  simp only [trigPolyEval, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right]

/-- A function `f : ℝ → ℝ` is Bohr almost periodic if for every `ε > 0` there exist a positive
number of frequencies `M > 0`, frequencies `lam : Fin M → ℝ`, and coefficients `c : Fin M → ℂ`
such that `‖(f x : ℂ) - trigPolyEval c lam x‖ < ε` uniformly for all `x : ℝ`. -/
def IsAlmostPeriodic (f : ℝ → ℝ) : Prop :=
  ∀ ε > 0, ∃ (M : ℕ) (lam : Fin M → ℝ) (c : Fin M → ℂ),
    0 < M ∧ ∀ x : ℝ, ‖(f x : ℂ) - trigPolyEval c lam x‖ < ε

theorem isAlmostPeriodic_def (f : ℝ → ℝ) :
    IsAlmostPeriodic f =
      (∀ ε > 0, ∃ (M : ℕ) (lam : Fin M → ℝ) (c : Fin M → ℂ),
        0 < M ∧ ∀ x : ℝ, ‖(f x : ℂ) - trigPolyEval c lam x‖ < ε) := by
  rfl

@[simp, grind =]
theorem isAlmostPeriodic_iff {f : ℝ → ℝ} :
    IsAlmostPeriodic f ↔
      ∀ ε > 0, ∃ (M : ℕ) (lam : Fin M → ℝ) (c : Fin M → ℂ),
        0 < M ∧ ∀ x : ℝ, ‖(f x : ℂ) - trigPolyEval c lam x‖ < ε :=
  Iff.rfl

/-- `IsAlmostPeriodic f` is equivalent to uniform approximation up to `≤ ε` without requiring
`0 < M`. -/
theorem isAlmostPeriodic_iff_forall_le {f : ℝ → ℝ} :
    IsAlmostPeriodic f ↔
      ∀ ε > 0, ∃ (M : ℕ) (lam : Fin M → ℝ) (c : Fin M → ℂ),
        ∀ x : ℝ, ‖(f x : ℂ) - trigPolyEval c lam x‖ ≤ ε := by
  constructor
  · intro hf ε hε
    obtain ⟨M, lam, c, _, hbound⟩ := hf ε hε
    exact ⟨M, lam, c, fun x ↦ (hbound x).le⟩
  · intro hf ε hε
    obtain ⟨M, lam, c, hbound⟩ := hf (ε / 2) (half_pos hε)
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · refine ⟨1, 0, 0, Nat.one_pos, fun x ↦ ?_⟩
      have hx := hbound x
      rw [trigPolyEval_zero_len] at hx
      rw [trigPolyEval_zero]
      exact hx.trans_lt (half_lt_self hε)
    · exact ⟨M, lam, c, hM, fun x ↦ (hbound x).trans_lt (half_lt_self hε)⟩

/-- `IsAlmostPeriodic f` is equivalent to the supremum formulation
`sSup (Set.range fun x ↦ ‖(f x : ℂ) - trigPolyEval c lam x‖) < ε` with `BddAbove`. -/
theorem isAlmostPeriodic_iff_sSup {f : ℝ → ℝ} :
    IsAlmostPeriodic f ↔
      ∀ ε > 0, ∃ (M : ℕ) (lam : Fin M → ℝ) (c : Fin M → ℂ),
        0 < M ∧
        BddAbove (Set.range fun x : ℝ ↦ ‖(f x : ℂ) - trigPolyEval c lam x‖) ∧
        sSup (Set.range fun x : ℝ ↦ ‖(f x : ℂ) - trigPolyEval c lam x‖) < ε := by
  constructor
  · intro hf ε hε
    obtain ⟨M, lam, c, hM, hbound⟩ := hf (ε / 2) (half_pos hε)
    have hbdd : BddAbove (Set.range fun x : ℝ ↦ ‖(f x : ℂ) - trigPolyEval c lam x‖) :=
      ⟨ε / 2, Set.forall_mem_range.mpr fun x ↦ (hbound x).le⟩
    refine ⟨M, lam, c, hM, hbdd, ?_⟩
    have hsup : sSup (Set.range fun x : ℝ ↦ ‖(f x : ℂ) - trigPolyEval c lam x‖) ≤ ε / 2 :=
      csSup_le (Set.range_nonempty _) (Set.forall_mem_range.mpr fun x ↦ (hbound x).le)
    exact hsup.trans_lt (half_lt_self hε)
  · intro hf ε hε
    obtain ⟨M, lam, c, hM, hbdd, hsup⟩ := hf ε hε
    refine ⟨M, lam, c, hM, fun x ↦ ?_⟩
    exact (le_csSup hbdd (Set.mem_range_self x)).trans_lt hsup

/-- A vector-valued function `f : ℝ → EuclideanSpace ℝ (Fin d)` is almost periodic if each of its
coordinate functions is Bohr almost periodic. -/
def IsAlmostPeriodicVec {d : ℕ} (f : ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ i : Fin d, IsAlmostPeriodic (fun x ↦ f x i)

theorem isAlmostPeriodicVec_def {d : ℕ} (f : ℝ → EuclideanSpace ℝ (Fin d)) :
    IsAlmostPeriodicVec f = ∀ i : Fin d, IsAlmostPeriodic (fun x ↦ f x i) := by
  rfl

@[simp, grind =]
theorem isAlmostPeriodicVec_iff {d : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d)} :
    IsAlmostPeriodicVec f ↔ ∀ i : Fin d, IsAlmostPeriodic (fun x ↦ f x i) :=
  Iff.rfl

/-- A discrete sequence `ap : ℕ → EuclideanSpace ℝ (Fin d)` is an almost periodic orbit if it is
the restriction to `ℕ` of a vector-valued Bohr almost periodic function `f`. -/
def IsAlmostPeriodicOrbit {d : ℕ} (ap : ℕ → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ f : ℝ → EuclideanSpace ℝ (Fin d), IsAlmostPeriodicVec f ∧ ∀ t : ℕ, ap t = f t

theorem isAlmostPeriodicOrbit_def {d : ℕ} (ap : ℕ → EuclideanSpace ℝ (Fin d)) :
    IsAlmostPeriodicOrbit ap =
      ∃ f : ℝ → EuclideanSpace ℝ (Fin d), IsAlmostPeriodicVec f ∧ ∀ t : ℕ, ap t = f t := by
  rfl

@[simp, grind =]
theorem isAlmostPeriodicOrbit_iff {d : ℕ} {ap : ℕ → EuclideanSpace ℝ (Fin d)} :
    IsAlmostPeriodicOrbit ap ↔
      ∃ f : ℝ → EuclideanSpace ℝ (Fin d), IsAlmostPeriodicVec f ∧ ∀ t : ℕ, ap t = f t :=
  Iff.rfl

/-- Restricting a vector-valued Bohr almost periodic function to `ℕ` yields an almost periodic
orbit. -/
theorem IsAlmostPeriodicVec.isAlmostPeriodicOrbit {d : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d)}
    (hf : IsAlmostPeriodicVec f) :
    IsAlmostPeriodicOrbit (fun t : ℕ ↦ f (t : ℝ)) :=
  ⟨f, hf, fun _ ↦ rfl⟩

end Definitions

/-! ### 2. Algebraic and Uniform Closure -/

section Closure

/-- Every constant function `ℝ → ℝ` is Bohr almost periodic. -/
theorem isAlmostPeriodic_const (a : ℝ) : IsAlmostPeriodic (fun _ : ℝ ↦ a) := by
  intro ε hε
  refine ⟨1, fun _ ↦ 0, fun _ ↦ (a : ℂ), Nat.one_pos, fun x ↦ ?_⟩
  simp [trigPolyEval, hε]

/-- The zero function `ℝ → ℝ` is Bohr almost periodic. -/
theorem isAlmostPeriodic_zero : IsAlmostPeriodic (fun _ : ℝ ↦ (0 : ℝ)) :=
  isAlmostPeriodic_const 0

/-- The real part of any complex trigonometric polynomial is Bohr almost periodic. -/
theorem isAlmostPeriodic_re_trigPolyEval {M : ℕ} (c : Fin M → ℂ) (lam : Fin M → ℝ) :
    IsAlmostPeriodic (fun x ↦ (trigPolyEval c lam x).re) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simpa [trigPolyEval_zero_len] using isAlmostPeriodic_zero
  · intro ε hε
    let c' : Fin (M + M) → ℂ :=
      Fin.addCases (fun k ↦ c k / 2) (fun k ↦ starRingEnd ℂ (c k) / 2)
    let lam' : Fin (M + M) → ℝ := Fin.addCases lam (fun k ↦ -lam k)
    refine ⟨M + M, lam', c', Nat.add_pos_left hM M, fun x ↦ ?_⟩
    have hre : ((trigPolyEval c lam x).re : ℂ) = trigPolyEval c' lam' x := by
      have hconj : starRingEnd ℂ (trigPolyEval c lam x) =
          trigPolyEval (fun k ↦ starRingEnd ℂ (c k)) (fun k ↦ -lam k) x := by
        simp only [trigPolyEval, map_sum, map_mul, ← Complex.exp_conj]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        congr 1
        simp [mul_assoc]
      have h2re : (((trigPolyEval c lam x).re : ℝ) : ℂ) =
          (trigPolyEval c lam x + starRingEnd ℂ (trigPolyEval c lam x)) / 2 := by
        have hadd := Complex.add_conj (trigPolyEval c lam x)
        have h2 : (2 : ℂ) ≠ 0 := by norm_num
        rw [Complex.ofReal_mul, Complex.ofReal_ofNat] at hadd
        exact eq_div_of_mul_eq h2 (by linear_combination -hadd)
      rw [h2re, hconj]
      dsimp only [c', lam']
      rw [trigPolyEval_addCases]
      simp only [trigPolyEval, add_div, Finset.sum_div]
      congr 1 <;>
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
    rw [hre, sub_self, norm_zero]
    exact hε

/-- Every cosine function `fun x ↦ Real.cos (ω * x)` is Bohr almost periodic. -/
theorem isAlmostPeriodic_cos (ω : ℝ) : IsAlmostPeriodic (fun x ↦ Real.cos (ω * x)) := by
  have hcos : (fun x ↦ Real.cos (ω * x)) =
      fun x ↦ (trigPolyEval (M := 1) (fun _ ↦ 1) (fun _ ↦ ω) x).re := by
    ext x
    simp only [trigPolyEval, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      one_mul]
    have hexp : Complex.I * (ω : ℂ) * (x : ℂ) = ((ω * x : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hexp, Complex.exp_ofReal_mul_I_re]
  rw [hcos]
  exact isAlmostPeriodic_re_trigPolyEval (fun _ ↦ 1) (fun _ ↦ ω)

/-- Every sine function `fun x ↦ Real.sin (ω * x)` is Bohr almost periodic. -/
theorem isAlmostPeriodic_sin (ω : ℝ) : IsAlmostPeriodic (fun x ↦ Real.sin (ω * x)) := by
  have hsin : (fun x ↦ Real.sin (ω * x)) =
      fun x ↦ (trigPolyEval (M := 1) (fun _ ↦ -Complex.I) (fun _ ↦ ω) x).re := by
    ext x
    simp only [trigPolyEval, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    have hexp : Complex.I * (ω : ℂ) * (x : ℂ) = ((ω * x : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hexp, Complex.exp_ofReal_mul_I]
    simp only [Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.add_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hsin]
  exact isAlmostPeriodic_re_trigPolyEval (fun _ ↦ -Complex.I) (fun _ ↦ ω)

/-- The pointwise sum of two Bohr almost periodic functions is Bohr almost periodic. -/
theorem IsAlmostPeriodic.add {f g : ℝ → ℝ} (hf : IsAlmostPeriodic f)
    (hg : IsAlmostPeriodic g) :
    IsAlmostPeriodic (fun x ↦ f x + g x) := by
  intro ε hε
  obtain ⟨M₁, lam₁, c₁, hM₁, hf₁⟩ := hf (ε / 2) (half_pos hε)
  obtain ⟨M₂, lam₂, c₂, _, hg₁⟩ := hg (ε / 2) (half_pos hε)
  refine ⟨M₁ + M₂, Fin.addCases lam₁ lam₂, Fin.addCases c₁ c₂,
    Nat.add_pos_left hM₁ M₂, fun x ↦ ?_⟩
  rw [trigPolyEval_addCases, Complex.ofReal_add]
  have hsplit : ((f x : ℂ) + (g x : ℂ)) - (trigPolyEval c₁ lam₁ x + trigPolyEval c₂ lam₂ x) =
      ((f x : ℂ) - trigPolyEval c₁ lam₁ x) + ((g x : ℂ) - trigPolyEval c₂ lam₂ x) := by ring
  rw [hsplit]
  exact (norm_add_le _ _).trans_lt ((add_lt_add (hf₁ x) (hg₁ x)).trans_eq (add_halves ε))

/-- The pointwise negation of a Bohr almost periodic function is Bohr almost periodic. -/
theorem IsAlmostPeriodic.neg {f : ℝ → ℝ} (hf : IsAlmostPeriodic f) :
    IsAlmostPeriodic (fun x ↦ -f x) := by
  intro ε hε
  obtain ⟨M, lam, c, hM, hf₁⟩ := hf ε hε
  refine ⟨M, lam, -c, hM, fun x ↦ ?_⟩
  have hneg : trigPolyEval (-c) lam x = -trigPolyEval c lam x := by
    simp [trigPolyEval, Finset.sum_neg_distrib]
  rw [Complex.ofReal_neg, hneg]
  have hsub : -(f x : ℂ) - -trigPolyEval c lam x = -((f x : ℂ) - trigPolyEval c lam x) := by ring
  rw [hsub, norm_neg]
  exact hf₁ x

/-- The pointwise difference of two Bohr almost periodic functions is Bohr almost periodic. -/
theorem IsAlmostPeriodic.sub {f g : ℝ → ℝ} (hf : IsAlmostPeriodic f)
    (hg : IsAlmostPeriodic g) :
    IsAlmostPeriodic (fun x ↦ f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Scaling a Bohr almost periodic function by a real constant preserves almost periodicity. -/
theorem IsAlmostPeriodic.const_mul {f : ℝ → ℝ} (hf : IsAlmostPeriodic f) (a : ℝ) :
    IsAlmostPeriodic (fun x ↦ a * f x) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simpa only [zero_mul] using isAlmostPeriodic_zero
  · have ha_pos : 0 < |a| := abs_pos.mpr ha
    intro ε hε
    obtain ⟨M, lam, c, hM, hf₁⟩ := hf (ε / |a|) (div_pos hε ha_pos)
    refine ⟨M, lam, fun k ↦ (a : ℂ) * c k, hM, fun x ↦ ?_⟩
    have hsmul : trigPolyEval (fun k ↦ (a : ℂ) * c k) lam x =
        (a : ℂ) * trigPolyEval c lam x := by
      simp [trigPolyEval, Finset.mul_sum, mul_assoc]
    rw [Complex.ofReal_mul, hsmul, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc
      |a| * ‖(f x : ℂ) - trigPolyEval c lam x‖ < |a| * (ε / |a|) :=
        mul_lt_mul_of_pos_left (hf₁ x) ha_pos
      _ = ε := mul_div_cancel₀ ε ha_pos.ne'

/-- A finite sum of Bohr almost periodic functions is Bohr almost periodic. -/
theorem IsAlmostPeriodic.sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, IsAlmostPeriodic (f i)) :
    IsAlmostPeriodic (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using isAlmostPeriodic_zero
  | @insert a s ha ih =>
    have hfa : IsAlmostPeriodic (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : IsAlmostPeriodic (fun x ↦ ∑ i ∈ s, f i x) :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa only [Finset.sum_insert ha] using hfa.add hfs

/-- Right translation preserves Bohr almost periodicity. -/
theorem IsAlmostPeriodic.comp_add_right {f : ℝ → ℝ} (hf : IsAlmostPeriodic f) (τ : ℝ) :
    IsAlmostPeriodic (fun x ↦ f (x + τ)) := by
  intro ε hε
  obtain ⟨M, lam, c, hM, hf₁⟩ := hf ε hε
  refine ⟨M, lam, fun k ↦ c k * Complex.exp (Complex.I * (lam k : ℂ) * (τ : ℂ)), hM, fun x ↦ ?_⟩
  rw [← trigPolyEval_add_shift]
  exact hf₁ (x + τ)

/-- Right subtraction-translation preserves Bohr almost periodicity. -/
theorem IsAlmostPeriodic.comp_sub_right {f : ℝ → ℝ} (hf : IsAlmostPeriodic f) (τ : ℝ) :
    IsAlmostPeriodic (fun x ↦ f (x - τ)) := by
  simpa only [sub_eq_add_neg] using hf.comp_add_right (-τ)

/-- Uniform limits of Bohr almost periodic functions are Bohr almost periodic. -/
theorem IsAlmostPeriodic.of_uniform_approx {f : ℝ → ℝ}
    (h : ∀ ε > 0, ∃ g : ℝ → ℝ, IsAlmostPeriodic g ∧ ∀ x : ℝ, |f x - g x| < ε) :
    IsAlmostPeriodic f := by
  intro ε hε
  obtain ⟨g, hg, hfg⟩ := h (ε / 2) (half_pos hε)
  obtain ⟨M, lam, c, hM, hg₁⟩ := hg (ε / 2) (half_pos hε)
  refine ⟨M, lam, c, hM, fun x ↦ ?_⟩
  have htri : ‖(f x : ℂ) - trigPolyEval c lam x‖ ≤
      ‖(f x : ℂ) - (g x : ℂ)‖ + ‖(g x : ℂ) - trigPolyEval c lam x‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ _ _
  have hreal : ‖(f x : ℂ) - (g x : ℂ)‖ = |f x - g x| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [hreal] at htri
  exact htri.trans_lt ((add_lt_add (hfg x) (hg₁ x)).trans_eq (add_halves ε))

/-- Every constant vector-valued function `ℝ → EuclideanSpace ℝ (Fin d)` is Bohr almost
periodic. -/
theorem isAlmostPeriodicVec_const {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    IsAlmostPeriodicVec (fun _ : ℝ ↦ v) :=
  fun i ↦ isAlmostPeriodic_const (v i)

/-- The zero vector-valued function is Bohr almost periodic. -/
theorem isAlmostPeriodicVec_zero {d : ℕ} :
    IsAlmostPeriodicVec (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin d))) :=
  fun _ ↦ isAlmostPeriodic_zero

/-- The pointwise sum of two vector-valued almost periodic functions is almost periodic. -/
theorem IsAlmostPeriodicVec.add {d : ℕ} {f g : ℝ → EuclideanSpace ℝ (Fin d)}
    (hf : IsAlmostPeriodicVec f) (hg : IsAlmostPeriodicVec g) :
    IsAlmostPeriodicVec (fun x ↦ f x + g x) :=
  fun i ↦ by simpa only [PiLp.add_apply] using (hf i).add (hg i)

/-- The pointwise negation of a vector-valued almost periodic function is almost periodic. -/
theorem IsAlmostPeriodicVec.neg {d : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d)}
    (hf : IsAlmostPeriodicVec f) :
    IsAlmostPeriodicVec (fun x ↦ -f x) :=
  fun i ↦ by simpa only [PiLp.neg_apply] using (hf i).neg

/-- The pointwise difference of two vector-valued almost periodic functions is almost periodic. -/
theorem IsAlmostPeriodicVec.sub {d : ℕ} {f g : ℝ → EuclideanSpace ℝ (Fin d)}
    (hf : IsAlmostPeriodicVec f) (hg : IsAlmostPeriodicVec g) :
    IsAlmostPeriodicVec (fun x ↦ f x - g x) :=
  fun i ↦ by simpa only [PiLp.sub_apply] using (hf i).sub (hg i)

/-- Scaling a vector-valued almost periodic function by a real constant preserves almost
periodicity. -/
theorem IsAlmostPeriodicVec.smul {d : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d)}
    (hf : IsAlmostPeriodicVec f) (a : ℝ) :
    IsAlmostPeriodicVec (fun x ↦ a • f x) :=
  fun i ↦ by simpa only [PiLp.smul_apply, smul_eq_mul] using (hf i).const_mul a

/-- A finite sum of vector-valued almost periodic functions is almost periodic. -/
theorem IsAlmostPeriodicVec.sum {d : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → EuclideanSpace ℝ (Fin d)} (hf : ∀ i ∈ s, IsAlmostPeriodicVec (f i)) :
    IsAlmostPeriodicVec (fun x ↦ ∑ i ∈ s, f i x) := by
  intro j
  have hsum : (fun x ↦ (∑ i ∈ s, f i x) j) = fun x ↦ ∑ i ∈ s, f i x j := by
    ext x
    change (WithLp.ofLp (∑ i ∈ s, f i x)) j = _
    rw [WithLp.ofLp_sum, Finset.sum_apply]
  rw [hsum]
  exact IsAlmostPeriodic.sum s fun i hi ↦ hf i hi j

/-- Right translation preserves vector-valued Bohr almost periodicity. -/
theorem IsAlmostPeriodicVec.comp_add_right {d : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d)}
    (hf : IsAlmostPeriodicVec f) (τ : ℝ) :
    IsAlmostPeriodicVec (fun x ↦ f (x + τ)) :=
  fun i ↦ (hf i).comp_add_right τ

/-- Right subtraction-translation preserves vector-valued Bohr almost periodicity. -/
theorem IsAlmostPeriodicVec.comp_sub_right {d : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d)}
    (hf : IsAlmostPeriodicVec f) (τ : ℝ) :
    IsAlmostPeriodicVec (fun x ↦ f (x - τ)) :=
  fun i ↦ (hf i).comp_sub_right τ

/-- Uniform limits of vector-valued almost periodic functions in `EuclideanSpace ℝ (Fin d)`
are almost periodic. -/
theorem IsAlmostPeriodicVec.of_uniform_approx {d : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d)}
    (h : ∀ ε > 0, ∃ g : ℝ → EuclideanSpace ℝ (Fin d),
      IsAlmostPeriodicVec g ∧ ∀ x : ℝ, ‖f x - g x‖ < ε) :
    IsAlmostPeriodicVec f := by
  intro i
  refine IsAlmostPeriodic.of_uniform_approx fun ε hε ↦ ?_
  obtain ⟨g, hg, hfg⟩ := h ε hε
  refine ⟨fun x ↦ g x i, hg i, fun x ↦ ?_⟩
  have hcoord : |f x i - g x i| ≤ ‖f x - g x‖ := by
    simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (f x - g x) i
  exact hcoord.trans_lt (hfg x)

end Closure

/-! ### 3. Fejér Trigonometric Interpolation Kernel for Periodic Sequences -/

section FejerKernel

/-- Discrete Fejér trigonometric interpolation kernel of order `L` at `x : ℝ`. -/
noncomputable def fejerInterpKernel (L : ℕ) (x : ℝ) : ℝ :=
  if L = 0 then 0 else
    (1 / (L : ℝ) ^ 2) * ‖∑ m ∈ Finset.range L,
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ) / (L : ℂ))‖ ^ 2

theorem fejerInterpKernel_def (L : ℕ) (x : ℝ) :
    fejerInterpKernel L x =
      if L = 0 then 0 else
        (1 / (L : ℝ) ^ 2) * ‖∑ m ∈ Finset.range L,
          Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ) / (L : ℂ))‖ ^ 2 := by
  rfl

@[simp]
theorem fejerInterpKernel_zero (x : ℝ) : fejerInterpKernel 0 x = 0 :=
  ite_eq_left rfl

/-- The discrete Fejér kernel is everywhere nonnegative. -/
theorem fejerInterpKernel_nonneg (L : ℕ) (x : ℝ) : 0 ≤ fejerInterpKernel L x := by
  rw [fejerInterpKernel_def]
  split_ifs <;> positivity

private theorem fejerInterpKernel_eq_double_sum {L : ℕ} (hL : 0 < L) (x : ℝ) :
    fejerInterpKernel L x =
      (1 / (L : ℝ) ^ 2) * ∑ m ∈ Finset.range L, ∑ n ∈ Finset.range L,
        (Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) - (n : ℂ)) * (x : ℂ) / (L : ℂ))).re := by
  rw [fejerInterpKernel_def, ite_eq_right hL.ne']
  congr 1
  set z : ℕ → ℂ := fun m ↦
    Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ) / (L : ℂ))
  have hre_mul :
      ((∑ m ∈ Finset.range L, z m) * starRingEnd ℂ (∑ n ∈ Finset.range L, z n)).re =
        Complex.normSq (∑ m ∈ Finset.range L, z m) := by
    rw [Complex.mul_conj, Complex.ofReal_re]
  have hnormSq : ‖∑ m ∈ Finset.range L, z m‖ ^ 2 =
      ((∑ m ∈ Finset.range L, z m) * starRingEnd ℂ (∑ n ∈ Finset.range L, z n)).re := by
    rw [← Complex.normSq_eq_norm_sq, hre_mul]
  rw [hnormSq, map_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  have hconj : starRingEnd ℂ (z n) =
      Complex.exp (-(2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ) / (L : ℂ))) := by
    dsimp only [z]
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_div₀, map_mul, map_ofNat, map_natCast, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [hconj]
  dsimp only [z]
  rw [← Complex.exp_add]
  congr 2
  ring

private theorem sum_exp_two_pi_int_div {L : ℕ} (hL : 0 < L) (t : ℤ) :
    ∑ m ∈ Finset.range L,
      Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (m : ℂ) / (L : ℂ)) =
      if (L : ℤ) ∣ t then (L : ℂ) else 0 := by
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) / (L : ℂ))
  have hpow : ∀ m : ℕ,
      Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (m : ℂ) / (L : ℂ)) = ζ ^ m := by
    intro m
    dsimp only [ζ]
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  simp_rw [hpow]
  have hL0 : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  split_ifs with hdiv
  · obtain ⟨q, rfl⟩ := hdiv
    have hζ : ζ = 1 := by
      dsimp only [ζ]
      have harg : 2 * (Real.pi : ℂ) * Complex.I * (((L : ℤ) * q : ℤ) : ℂ) / (L : ℂ) =
          (q : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp [hL0]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    simp [hζ]
  · have hζ_ne : ζ ≠ 1 := by
      intro hζ1
      obtain ⟨q, hq⟩ := Complex.exp_eq_one_iff.mp hζ1
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hcancel : (t : ℂ) / (L : ℂ) = (q : ℂ) := by
        apply mul_left_cancel₀ h2piI
        calc
          2 * (Real.pi : ℂ) * Complex.I * ((t : ℂ) / (L : ℂ))
              = 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) / (L : ℂ) := by ring
          _ = (q : ℂ) * (2 * Real.pi * Complex.I) := hq
          _ = 2 * (Real.pi : ℂ) * Complex.I * (q : ℂ) := by ring
      have ht_eq : (t : ℂ) = ((L : ℤ) * q : ℤ) := by
        push_cast
        exact (div_eq_iff hL0).mp hcancel |>.trans (mul_comm _ _)
      have ht_int : t = (L : ℤ) * q := Int.cast_injective ht_eq
      exact hdiv ⟨q, ht_int⟩
    have hζ_pow : ζ ^ L = 1 := by
      dsimp only [ζ]
      rw [← Complex.exp_nat_mul]
      have harg : (L : ℂ) * (2 * Real.pi * Complex.I * (t : ℂ) / (L : ℂ)) =
          (t : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hL0]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    rw [geom_sum_eq hζ_ne L, hζ_pow, sub_self, zero_div]

/-- Shifted discrete Fejér kernels `x ↦ fejerInterpKernel L (x - s)` are Bohr almost
periodic. -/
theorem isAlmostPeriodic_fejerInterpKernel (L : ℕ) (s : ℝ) :
    IsAlmostPeriodic (fun x ↦ fejerInterpKernel L (x - s)) := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simpa only [fejerInterpKernel_zero] using isAlmostPeriodic_zero
  · have hcos : (fun x ↦ fejerInterpKernel L (x - s)) =
        fun x ↦ (1 / (L : ℝ) ^ 2) * ∑ m ∈ Finset.range L, ∑ n ∈ Finset.range L,
          Real.cos ((2 * Real.pi * ((m : ℝ) - (n : ℝ)) / (L : ℝ)) * (x - s)) := by
      ext x
      rw [fejerInterpKernel_eq_double_sum hL (x - s)]
      congr 1
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
      have hexp : 2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) - (n : ℂ)) * ((x - s : ℝ) : ℂ) /
          (L : ℂ) =
          (((2 * Real.pi * ((m : ℝ) - (n : ℝ)) / (L : ℝ) * (x - s) : ℝ) : ℂ) * Complex.I) := by
        push_cast
        ring
      rw [hexp, Complex.exp_ofReal_mul_I_re]
    rw [hcos]
    refine IsAlmostPeriodic.const_mul ?_ (1 / (L : ℝ) ^ 2)
    refine IsAlmostPeriodic.sum (Finset.range L) fun m _ ↦
      IsAlmostPeriodic.sum (Finset.range L) fun n _ ↦ ?_
    exact (isAlmostPeriodic_cos (2 * Real.pi * ((m : ℝ) - (n : ℝ)) / (L : ℝ))).comp_sub_right s

private theorem eq_of_sub_eq_mul_of_lt {L a b : ℕ} (hL : 0 < L) (ha : a < L) (hb : b < L)
    {q : ℤ} (hq : (a : ℤ) - (b : ℤ) = (L : ℤ) * q) : a = b := by
  have hL_pos : (0 : ℤ) < L := Int.natCast_pos.mpr hL
  have hq_lt : q < 1 := by
    by_contra h1
    have hge : 1 ≤ q := by omega
    have hmul : (L : ℤ) ≤ (L : ℤ) * q := le_mul_of_one_le_right hL_pos.le hge
    omega
  have hq_gt : -1 < q := by
    by_contra h1
    have hle : q ≤ -1 := by omega
    have hmul : (L : ℤ) * q ≤ -(L : ℤ) := by nlinarith
    omega
  have hq0 : q = 0 := by omega
  rw [hq0, mul_zero] at hq
  omega

/-- At integer points `t : ℤ`, the discrete Fejér kernel of positive order `L` evaluates to the
indicator `1` if `L ∣ t` and `0` otherwise. -/
theorem fejerInterpKernel_int {L : ℕ} (hL : 0 < L) (t : ℤ) :
    fejerInterpKernel L (t : ℝ) = if (L : ℤ) ∣ t then 1 else 0 := by
  rw [fejerInterpKernel_def, ite_eq_right hL.ne']
  have hsum : ∑ m ∈ Finset.range L,
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * ((t : ℝ) : ℂ) / (L : ℂ)) =
      if (L : ℤ) ∣ t then (L : ℂ) else 0 := by
    have hcomm : ∀ m : ℕ,
        2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * ((t : ℝ) : ℂ) / (L : ℂ) =
        2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * (m : ℂ) / (L : ℂ) := by
      intro m
      rw [Complex.ofReal_intCast]
      ring
    simp_rw [hcomm]
    exact sum_exp_two_pi_int_div hL t
  rw [hsum]
  split_ifs
  · have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
    simp [hL0]
  · simp

/-- The shifted discrete Fejér kernels form a partition of unity over `s ∈ Finset.range L`. -/
theorem sum_fejerInterpKernel_eq_one {L : ℕ} (hL : 0 < L) (x : ℝ) :
    ∑ s ∈ Finset.range L, fejerInterpKernel L (x - (s : ℝ)) = 1 := by
  simp_rw [fejerInterpKernel_eq_double_sum hL]
  rw [← Finset.mul_sum]
  have hswap : ∑ s ∈ Finset.range L, ∑ m ∈ Finset.range L, ∑ n ∈ Finset.range L,
      (Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) - (n : ℂ)) *
        ((x - (s : ℝ) : ℝ) : ℂ) / (L : ℂ))).re =
      ∑ m ∈ Finset.range L, ∑ n ∈ Finset.range L,
        (Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) - (n : ℂ)) * (x : ℂ) / (L : ℂ)) *
          ∑ s ∈ Finset.range L,
            Complex.exp (2 * Real.pi * Complex.I * (((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (s : ℂ) /
              (L : ℂ))).re := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    congr 1
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hswap]
  have hdiag : ∀ m ∈ Finset.range L, ∀ n ∈ Finset.range L,
      (Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) - (n : ℂ)) * (x : ℂ) / (L : ℂ)) *
        ∑ s ∈ Finset.range L,
          Complex.exp (2 * Real.pi * Complex.I * (((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (s : ℂ) /
            (L : ℂ))).re =
      if m = n then (L : ℝ) else 0 := by
    intro m hm n hn
    rw [sum_exp_two_pi_int_div hL ((n : ℤ) - (m : ℤ))]
    have hmL : m < L := Finset.mem_range.mp hm
    have hnL : n < L := Finset.mem_range.mp hn
    have hdvd : (L : ℤ) ∣ ((n : ℤ) - (m : ℤ)) ↔ m = n := by
      constructor
      · intro ⟨q, hq⟩
        exact (eq_of_sub_eq_mul_of_lt hL hnL hmL hq).symm
      · rintro rfl
        simp
    rw [if_congr hdvd rfl rfl]
    split_ifs with hmn
    · subst hmn
      simp
    · simp
  calc
    (1 / (L : ℝ) ^ 2) * ∑ m ∈ Finset.range L, ∑ n ∈ Finset.range L,
        (Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) - (n : ℂ)) * (x : ℂ) / (L : ℂ)) *
          ∑ s ∈ Finset.range L,
            Complex.exp (2 * Real.pi * Complex.I * (((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (s : ℂ) /
              (L : ℂ))).re
        = (1 / (L : ℝ) ^ 2) * ∑ m ∈ Finset.range L, ∑ n ∈ Finset.range L,
            if m = n then (L : ℝ) else 0 := by
      congr 1
      refine Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun n hn ↦ hdiag m hm n hn
    _ = (1 / (L : ℝ) ^ 2) * (L : ℝ) ^ 2 := by
      simp only [Finset.sum_ite_eq, Finset.mem_range]
      have hsum : ∑ m ∈ Finset.range L, (if m < L then (L : ℝ) else 0) = (L : ℝ) ^ 2 := by
        calc
          ∑ m ∈ Finset.range L, (if m < L then (L : ℝ) else 0)
              = ∑ _m ∈ Finset.range L, (L : ℝ) :=
            Finset.sum_congr rfl fun m hm ↦ ite_eq_left (Finset.mem_range.mp hm)
          _ = (L : ℝ) ^ 2 := by simp [sq]
      rw [hsum]
    _ = 1 := by
      have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
      field_simp [hL0]

/-- Continuous Fejér trigonometric interpolant of a sequence `g : ℕ → EuclideanSpace ℝ (Fin d)`
of period `L`. -/
noncomputable def fejerInterpVec {d : ℕ} (L : ℕ) (g : ℕ → EuclideanSpace ℝ (Fin d)) (x : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  ∑ s ∈ Finset.range L, fejerInterpKernel L (x - (s : ℝ)) • g s

theorem fejerInterpVec_def {d : ℕ} (L : ℕ) (g : ℕ → EuclideanSpace ℝ (Fin d)) (x : ℝ) :
    fejerInterpVec L g x = ∑ s ∈ Finset.range L, fejerInterpKernel L (x - (s : ℝ)) • g s := by
  rfl

@[simp]
theorem fejerInterpVec_zero {d : ℕ} (g : ℕ → EuclideanSpace ℝ (Fin d)) (x : ℝ) :
    fejerInterpVec 0 g x = 0 := by
  simp [fejerInterpVec]

/-- For every `L : ℕ` and `g : ℕ → EuclideanSpace ℝ (Fin d)`, `fejerInterpVec L g` is
vector-valued Bohr almost periodic. -/
theorem isAlmostPeriodicVec_fejerInterpVec {d : ℕ} (L : ℕ)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) :
    IsAlmostPeriodicVec (fejerInterpVec L g) := by
  intro i
  have hcoord : (fun x ↦ fejerInterpVec L g x i) =
      fun x ↦ ∑ s ∈ Finset.range L, g s i * fejerInterpKernel L (x - (s : ℝ)) := by
    ext x
    change (WithLp.ofLp (∑ s ∈ Finset.range L, fejerInterpKernel L (x - (s : ℝ)) • g s)) i = _
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [PiLp.smul_apply, smul_eq_mul, mul_comm]
  rw [hcoord]
  exact IsAlmostPeriodic.sum (Finset.range L) fun s _ ↦
    (isAlmostPeriodic_fejerInterpKernel L (s : ℝ)).const_mul (g s i)

private theorem periodic_nat_mod_eq {α : Type*} {L : ℕ} {g : ℕ → α}
    (hper : ∀ t : ℕ, g (t + L) = g t) (t : ℕ) :
    g (t % L) = g t := by
  have hadd : ∀ q r : ℕ, g (r + L * q) = g r := by
    intro q
    induction q with
    | zero => intro r; simp
    | succ q ih =>
      intro r
      rw [Nat.mul_succ, ← Nat.add_assoc, hper, ih r]
  simpa only [Nat.mod_add_div t L] using (hadd (t / L) (t % L)).symm

/-- On `ℕ`, the Fejér trigonometric interpolant of an `L`-periodic sequence `g` (`L > 0`)
reproduces `g` exactly. -/
theorem fejerInterpVec_nat {d L : ℕ} (hL : 0 < L) {g : ℕ → EuclideanSpace ℝ (Fin d)}
    (hper : ∀ t : ℕ, g (t + L) = g t) (t : ℕ) :
    fejerInterpVec L g (t : ℝ) = g t := by
  rw [fejerInterpVec_def]
  have hterm : ∀ s ∈ Finset.range L,
      fejerInterpKernel L ((t : ℝ) - (s : ℝ)) • g s =
        if s = t % L then g s else 0 := by
    intro s hs
    have hsL : s < L := Finset.mem_range.mp hs
    have hdiff : ((t : ℝ) - (s : ℝ)) = (((t : ℤ) - (s : ℤ) : ℤ) : ℝ) := by
      push_cast
      ring
    rw [hdiff, fejerInterpKernel_int hL ((t : ℤ) - (s : ℤ))]
    have hdvd : (L : ℤ) ∣ ((t : ℤ) - (s : ℤ)) ↔ s = t % L := by
      have hdiv_mod : (t : ℤ) = (L : ℤ) * (t / L : ℕ) + (t % L : ℕ) := by
        exact_mod_cast (Nat.div_add_mod t L).symm
      have hmod_lt : t % L < L := Nat.mod_lt t hL
      constructor
      · rintro ⟨q, hq⟩
        have hrem : ((t % L : ℕ) : ℤ) - (s : ℤ) = (L : ℤ) * (q - (t / L : ℕ)) := by
          linarith
        exact (eq_of_sub_eq_mul_of_lt hL hmod_lt hsL hrem).symm
      · rintro rfl
        refine ⟨(t / L : ℕ), ?_⟩
        linarith
    rw [if_congr hdvd rfl rfl]
    split_ifs <;> simp
  calc
    ∑ s ∈ Finset.range L, fejerInterpKernel L ((t : ℝ) - (s : ℝ)) • g s
        = ∑ s ∈ Finset.range L, (if s = t % L then g s else 0) :=
      Finset.sum_congr rfl hterm
    _ = g (t % L) := by
      simp [Finset.mem_range.mpr (Nat.mod_lt t hL)]
    _ = g t := periodic_nat_mod_eq hper t

/-- Any uniform bound `B` on `‖g s‖` for `s ≤ L` transfers to the continuous Fejér interpolant
`fejerInterpVec L g x` for all `x : ℝ`. -/
theorem norm_fejerInterpVec_le {d L : ℕ} (hL : 0 < L) (g : ℕ → EuclideanSpace ℝ (Fin d))
    {B : ℝ} (hg : ∀ s ≤ L, ‖g s‖ ≤ B) (x : ℝ) :
    ‖fejerInterpVec L g x‖ ≤ B := by
  rw [fejerInterpVec_def]
  calc
    ‖∑ s ∈ Finset.range L, fejerInterpKernel L (x - (s : ℝ)) • g s‖
        ≤ ∑ s ∈ Finset.range L, ‖fejerInterpKernel L (x - (s : ℝ)) • g s‖ :=
      norm_sum_le _ _
    _ = ∑ s ∈ Finset.range L, fejerInterpKernel L (x - (s : ℝ)) * ‖g s‖ := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [norm_smul, Real.norm_of_nonneg (fejerInterpKernel_nonneg L _)]
    _ ≤ ∑ s ∈ Finset.range L, fejerInterpKernel L (x - (s : ℝ)) * B := by
      refine Finset.sum_le_sum fun s hs ↦ ?_
      exact mul_le_mul_of_nonneg_left (hg s (Finset.mem_range.mp hs).le)
        (fejerInterpKernel_nonneg L _)
    _ = (∑ s ∈ Finset.range L, fejerInterpKernel L (x - (s : ℝ))) * B :=
      (Finset.sum_mul _ _ _).symm
    _ = 1 * B := by rw [sum_fejerInterpKernel_eq_one hL x]
    _ = B := one_mul B

end FejerKernel

/-! ### 4. Bohr's Asymptotic Uniqueness Theorem on `ℕ` -/

section AsymptoticUniqueness

private theorem strictMono_add_le_nat {φ : ℕ → ℕ} (hφ : StrictMono φ) (m₁ N₀ : ℕ) :
    φ m₁ + N₀ ≤ φ (m₁ + N₀) := by
  induction N₀ with
  | zero => simp
  | succ n ih =>
    have hlt : φ (m₁ + n) < φ (m₁ + (n + 1)) := hφ (by omega)
    omega

/-- Every complex trigonometric polynomial admits arbitrarily large integer almost periods `τ : ℕ`
with `N₀ ≤ τ`. -/
theorem exists_arbitrarily_large_almost_period_trigPolyEval (M : ℕ) (c : Fin M → ℂ)
    (lam : Fin M → ℝ) {ε : ℝ} (hε : 0 < ε) (N₀ : ℕ) :
    ∃ τ : ℕ, N₀ ≤ τ ∧
      ∀ x : ℝ, ‖trigPolyEval c lam (x + (τ : ℝ)) - trigPolyEval c lam x‖ < ε := by
  let u : ℕ → (Fin M → ℂ) := fun n k ↦ Complex.exp (Complex.I * (lam k : ℂ) * (n : ℂ))
  let K : Set (Fin M → ℂ) := Set.pi Set.univ (fun _ : Fin M ↦ Metric.closedBall (0 : ℂ) 1)
  have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_closedBall (0 : ℂ) 1
  have hu : ∀ n : ℕ, u n ∈ K := by
    intro n k _
    rw [Metric.mem_closedBall, dist_zero_right]
    have harg : Complex.I * (lam k : ℂ) * (n : ℂ) = ((lam k * (n : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    dsimp only [u]
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  obtain ⟨L, _, φ, hφ, hlim⟩ := hK.tendsto_subseq hu
  set S : ℝ := ∑ k : Fin M, ‖c k‖
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun k _ ↦ norm_nonneg (c k)
  set δ : ℝ := ε / (1 + S)
  have hδ : 0 < δ := div_pos hε (by linarith)
  have hlim_coord : ∀ k : Fin M,
      ∃ m_k : ℕ, ∀ m ≥ m_k, ‖u (φ m) k - L k‖ < δ / 2 := by
    intro k
    have hlimk := (tendsto_pi_nhds.mp hlim) k
    simpa only [dist_eq_norm, Function.comp_apply] using
      Metric.tendsto_atTop.mp hlimk (δ / 2) (half_pos hδ)
  choose m_coord hm_coord using hlim_coord
  let m₁ : ℕ := Finset.univ.sup m_coord
  let m₂ : ℕ := m₁ + N₀
  let τ : ℕ := φ m₂ - φ m₁
  have hφ_le : φ m₁ + N₀ ≤ φ m₂ := strictMono_add_le_nat hφ m₁ N₀
  have hN₀τ : N₀ ≤ τ := by omega
  have hφ_mono : φ m₁ ≤ φ m₂ := by omega
  refine ⟨τ, hN₀τ, fun x ↦ ?_⟩
  have hτ_diff : (τ : ℂ) = (φ m₂ : ℂ) - (φ m₁ : ℂ) := by
    have hnat : (τ : ℝ) = (φ m₂ : ℝ) - (φ m₁ : ℝ) := by
      have : τ + φ m₁ = φ m₂ := Nat.sub_add_cancel hφ_mono
      have : (τ : ℝ) + (φ m₁ : ℝ) = (φ m₂ : ℝ) := by exact_mod_cast this
      linarith
    exact_mod_cast hnat
  have hterm : ∀ k : Fin M, ‖Complex.exp (Complex.I * (lam k : ℂ) * (τ : ℂ)) - 1‖ < δ := by
    intro k
    have h1 : Complex.exp (Complex.I * (lam k : ℂ) * (τ : ℂ)) =
        u (φ m₂) k * (u (φ m₁) k)⁻¹ := by
      dsimp only [u]
      rw [hτ_diff, mul_sub, Complex.exp_sub, div_eq_mul_inv]
    have hnorm_u : ‖u (φ m₁) k‖ = 1 := by
      have harg : Complex.I * (lam k : ℂ) * (φ m₁ : ℂ) =
          ((lam k * (φ m₁ : ℝ) : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      dsimp only [u]
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    have hne : u (φ m₁) k ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hnorm_u
      norm_num at hnorm_u
    rw [h1]
    have hrewrite : u (φ m₂) k * (u (φ m₁) k)⁻¹ - 1 =
        (u (φ m₂) k - u (φ m₁) k) * (u (φ m₁) k)⁻¹ := by
      field_simp [hne]
    rw [hrewrite, norm_mul, norm_inv, hnorm_u, inv_one, mul_one]
    have hm₁_ge : m_coord k ≤ m₁ := Finset.le_sup (Finset.mem_univ k)
    have hm₂_ge : m_coord k ≤ m₂ := hm₁_ge.trans (Nat.le_add_right m₁ N₀)
    have hd1 : ‖u (φ m₁) k - L k‖ < δ / 2 := hm_coord k m₁ hm₁_ge
    have hd2 : ‖u (φ m₂) k - L k‖ < δ / 2 := hm_coord k m₂ hm₂_ge
    calc
      ‖u (φ m₂) k - u (φ m₁) k‖
          ≤ ‖u (φ m₂) k - L k‖ + ‖L k - u (φ m₁) k‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = ‖u (φ m₂) k - L k‖ + ‖u (φ m₁) k - L k‖ := by rw [norm_sub_rev (L k)]
      _ < δ / 2 + δ / 2 := add_lt_add hd2 hd1
      _ = δ := add_halves δ
  have hdiff_eq : trigPolyEval c lam (x + (τ : ℝ)) - trigPolyEval c lam x =
      ∑ k : Fin M, c k * Complex.exp (Complex.I * (lam k : ℂ) * (x : ℂ)) *
        (Complex.exp (Complex.I * (lam k : ℂ) * (τ : ℂ)) - 1) := by
    rw [trigPolyEval_add_shift, trigPolyEval_def, trigPolyEval_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Complex.ofReal_natCast]
    ring
  rw [hdiff_eq]
  calc
    ‖∑ k : Fin M, c k * Complex.exp (Complex.I * (lam k : ℂ) * (x : ℂ)) *
        (Complex.exp (Complex.I * (lam k : ℂ) * (τ : ℂ)) - 1)‖
        ≤ ∑ k : Fin M, ‖c k * Complex.exp (Complex.I * (lam k : ℂ) * (x : ℂ)) *
            (Complex.exp (Complex.I * (lam k : ℂ) * (τ : ℂ)) - 1)‖ := norm_sum_le _ _
    _ = ∑ k : Fin M, ‖c k‖ * ‖Complex.exp (Complex.I * (lam k : ℂ) * (τ : ℂ)) - 1‖ := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hexp : Complex.I * (lam k : ℂ) * (x : ℂ) = ((lam k * x : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [norm_mul, norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, mul_one]
    _ ≤ ∑ k : Fin M, ‖c k‖ * δ := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      exact mul_le_mul_of_nonneg_left (hterm k).le (norm_nonneg (c k))
    _ = S * δ := (Finset.sum_mul _ _ _).symm
    _ < (1 + S) * δ := mul_lt_mul_of_pos_right (by linarith) hδ
    _ = ε := mul_div_cancel₀ ε (by linarith)

/-- A Bohr almost periodic function `f : ℝ → ℝ` satisfying `f (t : ℝ) → 0` along `t : ℕ`
vanishes identically on `ℕ`. -/
theorem eq_zero_of_isAlmostPeriodic_of_tendsto_zero {f : ℝ → ℝ} (hf : IsAlmostPeriodic f)
    (htend : Filter.Tendsto (fun t : ℕ ↦ f (t : ℝ)) Filter.atTop (nhds 0)) :
    ∀ t : ℕ, f (t : ℝ) = 0 := by
  intro t
  have hlt : ∀ ε > 0, |f (t : ℝ)| < ε := by
    intro ε hε
    obtain ⟨M, lam, c, _, happrox⟩ := hf (ε / 4) (by positivity)
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp htend (ε / 4) (by positivity)
    obtain ⟨τ, hτ, hper⟩ :=
      exists_arbitrarily_large_almost_period_trigPolyEval M c lam (ε := ε / 4) (by positivity) N₀
    have hshift : |f ((t + τ : ℕ) : ℝ)| < ε / 4 := by
      have hge : N₀ ≤ t + τ := by omega
      simpa only [Real.dist_eq, sub_zero] using hN₀ (t + τ) hge
    have hshift' : ‖(f ((t : ℝ) + (τ : ℝ)) : ℂ)‖ < ε / 4 := by
      simpa only [Nat.cast_add, Complex.norm_real, Real.norm_eq_abs] using hshift
    have h1 : ‖(f (t : ℝ) : ℂ) - trigPolyEval c lam (t : ℝ)‖ < ε / 4 := happrox (t : ℝ)
    have h2 : ‖trigPolyEval c lam (t : ℝ) - trigPolyEval c lam ((t : ℝ) + (τ : ℝ))‖ < ε / 4 := by
      rw [norm_sub_rev]
      exact hper (t : ℝ)
    have h3 : ‖trigPolyEval c lam ((t : ℝ) + (τ : ℝ)) - (f ((t : ℝ) + (τ : ℝ)) : ℂ)‖ <
        ε / 4 := by
      rw [norm_sub_rev]
      exact happrox ((t : ℝ) + (τ : ℝ))
    have hnorm : ‖(f (t : ℝ) : ℂ)‖ < ε := by
      have htri1 : ‖(f (t : ℝ) : ℂ)‖ ≤
          ‖(f (t : ℝ) : ℂ) - trigPolyEval c lam (t : ℝ)‖ +
          (‖trigPolyEval c lam (t : ℝ) - (f ((t : ℝ) + (τ : ℝ)) : ℂ)‖ +
            ‖(f ((t : ℝ) + (τ : ℝ)) : ℂ)‖) := by
        simpa only [sub_zero] using
          (norm_sub_le_norm_sub_add_norm_sub (f (t : ℝ) : ℂ) (trigPolyEval c lam (t : ℝ)) 0).trans
            (add_le_add_right
              (norm_sub_le_norm_sub_add_norm_sub _ (f ((t : ℝ) + (τ : ℝ)) : ℂ) 0) _)
      have htri2 : ‖trigPolyEval c lam (t : ℝ) - (f ((t : ℝ) + (τ : ℝ)) : ℂ)‖ ≤
          ‖trigPolyEval c lam (t : ℝ) - trigPolyEval c lam ((t : ℝ) + (τ : ℝ))‖ +
          ‖trigPolyEval c lam ((t : ℝ) + (τ : ℝ)) - (f ((t : ℝ) + (τ : ℝ)) : ℂ)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      linarith
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hnorm
  have habs_le : |f (t : ℝ)| ≤ 0 := by
    by_contra hpos
    push Not at hpos
    exact (hlt |f (t : ℝ)| hpos).false
  exact abs_eq_zero.mp (le_antisymm habs_le (abs_nonneg _))

/-- Two vector-valued Bohr almost periodic functions that both approach `y : ℕ → ...` along `ℕ`
agree at every natural number `t : ℕ`. -/
theorem eq_on_nat_of_isAlmostPeriodicVec_of_tendsto {d : ℕ}
    {f₁ f₂ : ℝ → EuclideanSpace ℝ (Fin d)} {y : ℕ → EuclideanSpace ℝ (Fin d)}
    (hf₁ : IsAlmostPeriodicVec f₁) (hf₂ : IsAlmostPeriodicVec f₂)
    (htend₁ : Filter.Tendsto (fun t : ℕ ↦ y t - f₁ (t : ℝ)) Filter.atTop (nhds 0))
    (htend₂ : Filter.Tendsto (fun t : ℕ ↦ y t - f₂ (t : ℝ)) Filter.atTop (nhds 0)) :
    ∀ t : ℕ, f₁ (t : ℝ) = f₂ (t : ℝ) := by
  have hdiff_tend : Filter.Tendsto (fun t : ℕ ↦ f₁ (t : ℝ) - f₂ (t : ℝ)) Filter.atTop (nhds 0) := by
    have hsub := htend₂.sub htend₁
    simpa only [sub_zero, sub_sub_sub_cancel_left] using hsub
  have hdiff_ap : IsAlmostPeriodicVec (fun x ↦ f₁ x - f₂ x) := hf₁.sub hf₂
  have hcoord : ∀ i : Fin d, ∀ t : ℕ, (f₁ (t : ℝ) - f₂ (t : ℝ)) i = 0 := by
    intro i
    have hi_tend : Filter.Tendsto (fun t : ℕ ↦ (f₁ (t : ℝ) - f₂ (t : ℝ)) i)
        Filter.atTop (nhds 0) := by
      have hproj : Continuous (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) :=
        (EuclideanSpace.proj i).continuous
      simpa only [Function.comp_def, PiLp.zero_apply] using (hproj.tendsto 0).comp hdiff_tend
    exact eq_zero_of_isAlmostPeriodic_of_tendsto_zero (hdiff_ap i) hi_tend
  intro t
  ext i
  exact sub_eq_zero.mp (hcoord i t)

/-- Two discrete almost periodic orbits that both approach the same sequence `y` along `ℕ`
must be equal. -/
theorem eq_of_isAlmostPeriodicOrbit_of_tendsto {d : ℕ}
    {ap₁ ap₂ y : ℕ → EuclideanSpace ℝ (Fin d)}
    (hap₁ : IsAlmostPeriodicOrbit ap₁) (hap₂ : IsAlmostPeriodicOrbit ap₂)
    (htend₁ : Filter.Tendsto (fun t : ℕ ↦ y t - ap₁ t) Filter.atTop (nhds 0))
    (htend₂ : Filter.Tendsto (fun t : ℕ ↦ y t - ap₂ t) Filter.atTop (nhds 0)) :
    ap₁ = ap₂ := by
  obtain ⟨f₁, hf₁, h₁⟩ := hap₁
  obtain ⟨f₂, hf₂, h₂⟩ := hap₂
  have htend₁' : Filter.Tendsto (fun t : ℕ ↦ y t - f₁ (t : ℝ)) Filter.atTop (nhds 0) := by
    simpa only [h₁] using htend₁
  have htend₂' : Filter.Tendsto (fun t : ℕ ↦ y t - f₂ (t : ℝ)) Filter.atTop (nhds 0) := by
    simpa only [h₂] using htend₂
  have heq := eq_on_nat_of_isAlmostPeriodicVec_of_tendsto hf₁ hf₂ htend₁' htend₂'
  ext t i
  rw [h₁ t, h₂ t, heq t]

end AsymptoticUniqueness

end Papers.arxiv_2310_00290

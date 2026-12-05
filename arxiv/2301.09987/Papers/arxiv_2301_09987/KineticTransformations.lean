module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Su Hyeong Lee, "Chemical Integration of
   ODEs using Idealized Abstract Solutions", arXiv:2301.09987 (v1),
   https://arxiv.org/abs/2301.09987v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_09987.ReactionNetworks

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Quasi-Steady State and Kowalski Kinetic Transformations

Formalizes the algebraic and dynamical structure of the Quasi-Steady State Transformation
(`Ψ_QSST`) and the Kowalski Transformation (`Ψ_Kow`) from Chapter 2 (`sections QSSA` and
`ForcedVariable`), Chapter 5 (`chapter6.tex`), Appendix B (`section ProofImportant`), and
Appendix D (§D.4) of Su Hyeong Lee, *Chemical Integration of ODEs using Idealized Abstract
Solutions* (`arXiv:2301.09987v1`).

## Main declarations

- `liftLeft`, `eval_liftLeft`, `coeff_liftLeft_of_inr_eq_zero`, `coeff_liftLeft_of_inr_ne_zero`.
- `qsstPolyField`, `isKineticPolyField_qsstPolyField`, `qsstEquilibrium`,
  `qsstFastDrift_eq_zero_iff`, `qsstSlowDrift_eval_equilibrium`,
  `qsstFrozenFastSol`, `qsstFrozenFastSol_hasDerivAt`, `qsstFrozenFastSol_nonneg_and_tendsto`,
  `qsst_fast_blowup_at_extinction`.
- `kowalskiPolyField`, `isKineticPolyField_kowalskiPolyField`,
  `kowalskiSlowDrift_eval_reciprocal`, `kowalski_lift_hasDerivAt`,
  `kowalski_invariant_product`, `kowalski_extinction_invariant`, `qsst_fastDrift_pos_at_zero`.

## Source correspondence

- `chapter2.tex`:
  - , ,
    (lines 145–175, 181) and `appendix2.tex`  (lines 48–124):
    `qsstPolyField`, `isKineticPolyField_qsstPolyField`, `qsstEquilibrium`,
    `qsstFastDrift_eq_zero_iff`, `qsstSlowDrift_eval_equilibrium`, `qsstFrozenFastSol`,
    `qsstFrozenFastSol_hasDerivAt`, `qsstFrozenFastSol_nonneg_and_tendsto`,
    `qsst_fast_blowup_at_extinction`.
  - , ,
    (lines 188–215): `kowalskiPolyField`, `isKineticPolyField_kowalskiPolyField`,
    `kowalskiSlowDrift_eval_reciprocal`, `kowalski_lift_hasDerivAt`,
    `kowalski_invariant_product`.
- `chapter6.tex` (line 131) and
  `appendix4.tex` (line 59):
  `kowalski_extinction_invariant`, `qsst_fastDrift_pos_at_zero`.

## Formalization Notes

None.
-/

public section

open Filter Finset MvPolynomial ODE Set
open scoped Topology

namespace Papers.arxiv_2301_09987

/-! ## 1. Polynomial Embedding into Augmented Variable Spaces -/

section LiftLeft

variable {σ τ : Type*}

/-- Lift a multivariate polynomial in `σ` to `σ ⊕ τ` via `Sum.inl`. -/
noncomputable def liftLeft (p : MvPolynomial σ ℝ) : MvPolynomial (σ ⊕ τ) ℝ :=
  MvPolynomial.rename Sum.inl p

/-- Unfolding lemma for `liftLeft`. -/
theorem liftLeft_def (p : MvPolynomial σ ℝ) :
    (liftLeft p : MvPolynomial (σ ⊕ τ) ℝ) = MvPolynomial.rename Sum.inl p := by rfl

@[simp]
theorem liftLeft_C (c : ℝ) :
    (liftLeft (MvPolynomial.C c : MvPolynomial σ ℝ) : MvPolynomial (σ ⊕ τ) ℝ) =
      MvPolynomial.C c := by
  simp [liftLeft]

@[simp]
theorem liftLeft_X (s : σ) :
    (liftLeft (MvPolynomial.X s : MvPolynomial σ ℝ) : MvPolynomial (σ ⊕ τ) ℝ) =
      MvPolynomial.X (Sum.inl s) := by
  simp [liftLeft]

@[simp]
theorem liftLeft_add (p q : MvPolynomial σ ℝ) :
    (liftLeft (p + q) : MvPolynomial (σ ⊕ τ) ℝ) = liftLeft p + liftLeft q := by
  simp [liftLeft]

@[simp]
theorem liftLeft_sub (p q : MvPolynomial σ ℝ) :
    (liftLeft (p - q) : MvPolynomial (σ ⊕ τ) ℝ) = liftLeft p - liftLeft q := by
  simp [liftLeft]

@[simp]
theorem liftLeft_neg (p : MvPolynomial σ ℝ) :
    (liftLeft (-p) : MvPolynomial (σ ⊕ τ) ℝ) = -liftLeft p := by
  simp [liftLeft]

@[simp]
theorem liftLeft_mul (p q : MvPolynomial σ ℝ) :
    (liftLeft (p * q) : MvPolynomial (σ ⊕ τ) ℝ) = liftLeft p * liftLeft q := by
  simp [liftLeft]

@[simp]
theorem liftLeft_pow (p : MvPolynomial σ ℝ) (n : ℕ) :
    (liftLeft (p ^ n) : MvPolynomial (σ ⊕ τ) ℝ) = (liftLeft p) ^ n := by
  simp [liftLeft]

/-- Evaluating `liftLeft p` at `Sum.elim x y` agrees with evaluating `p` at `x`. -/
@[simp]
theorem eval_liftLeft (x : σ → ℝ) (y : τ → ℝ) (p : MvPolynomial σ ℝ) :
    MvPolynomial.eval (Sum.elim x y) (liftLeft p) = MvPolynomial.eval x p := by
  simp [liftLeft, MvPolynomial.eval_rename]

/-- Coefficient formula for `liftLeft p` at a monomial `β` with zero `Sum.inr` exponents. -/
theorem coeff_liftLeft_of_inr_eq_zero (p : MvPolynomial σ ℝ) {β : (σ ⊕ τ) →₀ ℕ}
    (hβ : ∀ t : τ, β (Sum.inr t) = 0) :
    (liftLeft p).coeff β = p.coeff (β.comapDomain Sum.inl Sum.inl_injective.injOn) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add q₁ q₂ h₁ h₂ =>
    have hadd : (liftLeft (q₁ + q₂) : MvPolynomial (σ ⊕ τ) ℝ) = liftLeft q₁ + liftLeft q₂ :=
      map_add (MvPolynomial.rename Sum.inl) q₁ q₂
    rw [hadd, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, Finsupp.add_apply, h₁, h₂]
  | monomial α c =>
    have hmon : (liftLeft (MvPolynomial.monomial α c) : MvPolynomial (σ ⊕ τ) ℝ) =
        MvPolynomial.monomial (α.mapDomain Sum.inl) c :=
      MvPolynomial.rename_monomial Sum.inl α c
    rw [hmon, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    have heq :
        α.mapDomain Sum.inl = β ↔ α = β.comapDomain Sum.inl Sum.inl_injective.injOn := by
      constructor
      · rintro rfl
        exact (Finsupp.comapDomain_mapDomain Sum.inl Sum.inl_injective α).symm
      · rintro rfl
        ext u
        cases u with
        | inl s =>
          simp [Finsupp.comapDomain_apply, Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
        | inr t => simp [Finsupp.mapDomain_of_notMem_range, hβ t]
    by_cases h1 : α.mapDomain Sum.inl = β
    · rw [ite_eq_left h1, ite_eq_left (heq.mp h1)]
    · rw [ite_eq_right h1, ite_eq_right (fun h ↦ h1 (heq.mpr h))]

/-- Coefficient formula for `liftLeft p` at a monomial `β` having a nonzero `Sum.inr` exponent. -/
theorem coeff_liftLeft_of_inr_ne_zero (p : MvPolynomial σ ℝ) {β : (σ ⊕ τ) →₀ ℕ} {t : τ}
    (hβ : β (Sum.inr t) ≠ 0) :
    (liftLeft p).coeff β = 0 := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add q₁ q₂ h₁ h₂ =>
    have hadd : (liftLeft (q₁ + q₂) : MvPolynomial (σ ⊕ τ) ℝ) = liftLeft q₁ + liftLeft q₂ :=
      map_add (MvPolynomial.rename Sum.inl) q₁ q₂
    rw [hadd, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h₁, h₂, add_zero]
  | monomial α c =>
    have hmon : (liftLeft (MvPolynomial.monomial α c) : MvPolynomial (σ ⊕ τ) ℝ) =
        MvPolynomial.monomial (α.mapDomain Sum.inl) c :=
      MvPolynomial.rename_monomial Sum.inl α c
    rw [hmon, MvPolynomial.coeff_monomial, ite_eq_right_iff]
    intro heq
    apply absurd (DFunLike.congr_fun heq (Sum.inr t))
    simp [Finsupp.mapDomain_of_notMem_range, Ne.symm hβ]

end LiftLeft

/-! ## 2. Quasi-Steady State Transformation (QSST) -/

section QSST

variable {σ : Type*}

/-- The general polynomial vector field `Ψ_QSST(P)` on `σ ⊕ S₂` induced by partitioning the
species into kinetic species `σ \ S₂` and non-kinetic species `S₂ : Finset σ`, with timescale
parameter `μ > 0`, scale weights `ω : S₂ → ℝ`, and positive polynomials
`p : S₂ → MvPolynomial σ ℝ`. -/
noncomputable def qsstPolyField (P : PolyVectorField σ ℝ) (S₂ : Finset σ)
    (μ : ℝ) (ω : S₂ → ℝ) (p : S₂ → MvPolynomial σ ℝ) : PolyVectorField (σ ⊕ S₂) ℝ
  | Sum.inl s => by
      classical
      exact if hs : s ∈ S₂ then
        liftLeft (kineticPart P s) -
          MvPolynomial.C ((ω ⟨s, hs⟩)⁻¹) * MvPolynomial.X (Sum.inl s) *
            MvPolynomial.X (Sum.inr ⟨s, hs⟩) * liftLeft (p ⟨s, hs⟩) *
            liftLeft (crossNegativePart P s)
      else liftLeft (P s)
  | Sum.inr s =>
    MvPolynomial.C (μ⁻¹) *
      (MvPolynomial.C (ω s) -
        MvPolynomial.X (Sum.inl s.1) * MvPolynomial.X (Sum.inr s) * liftLeft (p s))

@[simp]
theorem qsstPolyField_inl_of_mem (P : PolyVectorField σ ℝ) (S₂ : Finset σ)
    (μ : ℝ) (ω : S₂ → ℝ) (p : S₂ → MvPolynomial σ ℝ) {s : σ} (hs : s ∈ S₂) :
    qsstPolyField P S₂ μ ω p (Sum.inl s) =
      liftLeft (kineticPart P s) -
        MvPolynomial.C ((ω ⟨s, hs⟩)⁻¹) * MvPolynomial.X (Sum.inl s) *
          MvPolynomial.X (Sum.inr ⟨s, hs⟩) * liftLeft (p ⟨s, hs⟩) *
          liftLeft (crossNegativePart P s) := by
  classical
  simp [qsstPolyField, hs]

@[simp]
theorem qsstPolyField_inl_of_notMem (P : PolyVectorField σ ℝ) (S₂ : Finset σ)
    (μ : ℝ) (ω : S₂ → ℝ) (p : S₂ → MvPolynomial σ ℝ) {s : σ} (hs : s ∉ S₂) :
    qsstPolyField P S₂ μ ω p (Sum.inl s) = liftLeft (P s) := by
  classical
  simp [qsstPolyField, hs]

@[simp]
theorem qsstPolyField_inr (P : PolyVectorField σ ℝ) (S₂ : Finset σ)
    (μ : ℝ) (ω : S₂ → ℝ) (p : S₂ → MvPolynomial σ ℝ) (s : S₂) :
    qsstPolyField P S₂ μ ω p (Sum.inr s) =
      MvPolynomial.C (μ⁻¹) *
        (MvPolynomial.C (ω s) -
          MvPolynomial.X (Sum.inl s.1) * MvPolynomial.X (Sum.inr s) * liftLeft (p s)) := by rfl

theorem eval_qsstPolyField_inl_of_mem (P : PolyVectorField σ ℝ) (S₂ : Finset σ)
    (μ : ℝ) (ω : S₂ → ℝ) (p : S₂ → MvPolynomial σ ℝ) (x : σ → ℝ) (y : S₂ → ℝ)
    {s : σ} (hs : s ∈ S₂) :
    MvPolynomial.eval (Sum.elim x y) (qsstPolyField P S₂ μ ω p (Sum.inl s)) =
      MvPolynomial.eval x (kineticPart P s) -
        (ω ⟨s, hs⟩)⁻¹ * x s * y ⟨s, hs⟩ * MvPolynomial.eval x (p ⟨s, hs⟩) *
          MvPolynomial.eval x (crossNegativePart P s) := by
  simp [qsstPolyField_inl_of_mem P S₂ μ ω p hs]

theorem eval_qsstPolyField_inl_of_notMem (P : PolyVectorField σ ℝ) (S₂ : Finset σ)
    (μ : ℝ) (ω : S₂ → ℝ) (p : S₂ → MvPolynomial σ ℝ) (x : σ → ℝ) (y : S₂ → ℝ)
    {s : σ} (hs : s ∉ S₂) :
    MvPolynomial.eval (Sum.elim x y) (qsstPolyField P S₂ μ ω p (Sum.inl s)) =
      MvPolynomial.eval x (P s) := by
  simp [qsstPolyField_inl_of_notMem P S₂ μ ω p hs]

theorem eval_qsstPolyField_inr (P : PolyVectorField σ ℝ) (S₂ : Finset σ)
    (μ : ℝ) (ω : S₂ → ℝ) (p : S₂ → MvPolynomial σ ℝ) (x : σ → ℝ) (y : S₂ → ℝ) (s : S₂) :
    MvPolynomial.eval (Sum.elim x y) (qsstPolyField P S₂ μ ω p (Sum.inr s)) =
      μ⁻¹ * (ω s - x s.1 * y s * MvPolynomial.eval x (p s)) := by
  simp [qsstPolyField_inr]

private lemma coeff_X_mul_eq_zero_of_apply_eq_zero {ι : Type*} (u : ι)
    (f : MvPolynomial ι ℝ) {β : ι →₀ ℕ} (hβu : β u = 0) :
    (MvPolynomial.X u * f).coeff β = 0 := by
  classical
  simp [MvPolynomial.coeff_X_mul', Finsupp.mem_support_iff, hβu]

/-- The general system `Ψ_QSST(P)` is always a kinetic polynomial vector field (has zero
cross-negative terms) whenever `S₂` covers all species with cross-negative terms, `0 < μ`, and
`0 ≤ ω s` for all `s : S₂`. -/
theorem isKineticPolyField_qsstPolyField (P : PolyVectorField σ ℝ) (S₂ : Finset σ)
    (hS₂ : ∀ s ∉ S₂, ∀ α : σ →₀ ℕ, α s = 0 → 0 ≤ (P s).coeff α)
    {μ : ℝ} (hμ : 0 < μ) {ω : S₂ → ℝ} (hω : ∀ s : S₂, 0 ≤ ω s)
    (p : S₂ → MvPolynomial σ ℝ) :
    IsKineticPolyField (qsstPolyField P S₂ μ ω p) := by
  classical
  rw [isKineticPolyField_def]
  intro u β hβu
  cases u with
  | inl s =>
    by_cases hs : s ∈ S₂
    · simp only [qsstPolyField_inl_of_mem P S₂ μ ω p hs, AddMonoidAlgebra.coeff_sub,
        Finsupp.sub_apply]
      let s' : S₂ := ⟨s, hs⟩
      have hsub0 :
          (MvPolynomial.C ((ω s')⁻¹) * MvPolynomial.X (Sum.inl s) *
            MvPolynomial.X (Sum.inr s') * liftLeft (p s') *
            liftLeft (crossNegativePart P s)).coeff β = 0 := by
        have hassoc :
            MvPolynomial.C ((ω s')⁻¹) * MvPolynomial.X (Sum.inl s) *
              MvPolynomial.X (Sum.inr s') * liftLeft (p s') *
              liftLeft (crossNegativePart P s) =
            MvPolynomial.X (Sum.inl s) *
              (MvPolynomial.C ((ω s')⁻¹) * MvPolynomial.X (Sum.inr s') *
                liftLeft (p s') * liftLeft (crossNegativePart P s)) := by ring
        rw [hassoc]
        exact coeff_X_mul_eq_zero_of_apply_eq_zero (Sum.inl s) _ hβu
      rw [hsub0, sub_zero]
      by_cases hright : ∀ t : S₂, β (Sum.inr t) = 0
      · rw [coeff_liftLeft_of_inr_eq_zero _ hright]
        exact ((isKineticPolyField_def _).mp (isKineticPolyField_kineticPart P)) s _
          (by simp [Finsupp.comapDomain_apply, hβu])
      · push Not at hright
        obtain ⟨t, ht⟩ := hright
        rw [coeff_liftLeft_of_inr_ne_zero _ ht]
    · simp only [qsstPolyField_inl_of_notMem P S₂ μ ω p hs]
      by_cases hright : ∀ t : S₂, β (Sum.inr t) = 0
      · rw [coeff_liftLeft_of_inr_eq_zero _ hright]
        exact hS₂ s hs _ (by simp [Finsupp.comapDomain_apply, hβu])
      · push Not at hright
        obtain ⟨t, ht⟩ := hright
        rw [coeff_liftLeft_of_inr_ne_zero _ ht]
  | inr s =>
    rw [qsstPolyField_inr]
    have hexpand :
        MvPolynomial.C (μ⁻¹) *
            (MvPolynomial.C (ω s) -
              MvPolynomial.X (Sum.inl s.1) * MvPolynomial.X (Sum.inr s) * liftLeft (p s)) =
          MvPolynomial.C (μ⁻¹ * ω s) -
            MvPolynomial.X (Sum.inr s) *
              (MvPolynomial.C (μ⁻¹) * MvPolynomial.X (Sum.inl s.1) * liftLeft (p s)) := by
      rw [mul_sub, ← map_mul]
      ring
    rw [hexpand, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
      coeff_X_mul_eq_zero_of_apply_eq_zero (Sum.inr s) _ hβu, sub_zero, MvPolynomial.coeff_C]
    split_ifs
    · exact mul_nonneg (inv_nonneg.mpr hμ.le) (hω s)
    · exact le_rfl

/-- Quasi-steady-state equilibrium manifold `φ_s(x) = ω_s / (x_s p_s(x))` for `s : S₂`. -/
noncomputable def qsstEquilibrium {S₂ : Finset σ} (ω : S₂ → ℝ) (p : S₂ → MvPolynomial σ ℝ)
    (x : σ → ℝ) (s : S₂) : ℝ :=
  ω s / (x s.1 * MvPolynomial.eval x (p s))

@[simp]
theorem qsstEquilibrium_apply {S₂ : Finset σ} (ω : S₂ → ℝ) (p : S₂ → MvPolynomial σ ℝ)
    (x : σ → ℝ) (s : S₂) :
    qsstEquilibrium ω p x s = ω s / (x s.1 * MvPolynomial.eval x (p s)) := by rfl

/-- On `x_s ≠ 0` and `p_s(x) ≠ 0`, `y_s = qsstEquilibrium ω p x s` is the unique root of the
adjoined fast equation `ω_s - x_s p_s(x) y_s = 0`. -/
theorem qsstFastDrift_eq_zero_iff (P : PolyVectorField σ ℝ) (S₂ : Finset σ)
    {μ : ℝ} (hμ : μ ≠ 0) (ω : S₂ → ℝ) (p : S₂ → MvPolynomial σ ℝ)
    {x : σ → ℝ} (y : S₂ → ℝ) (s : S₂)
    (hxs : x s.1 ≠ 0) (hps : MvPolynomial.eval x (p s) ≠ 0) :
    MvPolynomial.eval (Sum.elim x y) (qsstPolyField P S₂ μ ω p (Sum.inr s)) = 0 ↔
      y s = qsstEquilibrium ω p x s := by
  dsimp only [qsstPolyField]
  simp only [map_mul, map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X, Sum.elim_inl,
    Sum.elim_inr, eval_liftLeft]
  have hprod : x s.1 * MvPolynomial.eval x (p s) ≠ 0 := mul_ne_zero hxs hps
  rw [mul_eq_zero, or_iff_right (inv_ne_zero hμ), sub_eq_zero, qsstEquilibrium, eq_div_iff hprod]
  constructor
  · intro h
    linarith [show x s.1 * y s * MvPolynomial.eval x (p s) =
      y s * (x s.1 * MvPolynomial.eval x (p s)) by ring]
  · intro h
    rw [← h]
    ring

/-- Substituting the quasi-steady-state manifold `y = qsstEquilibrium ω p x` into the slow
equations of `Ψ_QSST(P)` identically recovers the original vector field `P`. -/
theorem qsstSlowDrift_eval_equilibrium (P : PolyVectorField σ ℝ) (S₂ : Finset σ)
    (ω : S₂ → ℝ) (p : S₂ → MvPolynomial σ ℝ) (μ : ℝ)
    {x : σ → ℝ} (hx : ∀ s : S₂, x s.1 ≠ 0) (hp : ∀ s : S₂, MvPolynomial.eval x (p s) ≠ 0)
    (hω : ∀ s : S₂, ω s ≠ 0) (s : σ) :
    MvPolynomial.eval (Sum.elim x (qsstEquilibrium ω p x))
        (qsstPolyField P S₂ μ ω p (Sum.inl s)) =
      MvPolynomial.eval x (P s) := by
  dsimp only [qsstPolyField]
  by_cases hs : s ∈ S₂
  · simp only [hs, ↓reduceDIte, map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Sum.elim_inl, Sum.elim_inr, eval_liftLeft]
    set s' : S₂ := ⟨s, hs⟩
    have hcancel :
        (ω s')⁻¹ * x s * qsstEquilibrium ω p x s' * MvPolynomial.eval x (p s') = 1 := by
      change (ω s')⁻¹ * x s'.1 * qsstEquilibrium ω p x s' * MvPolynomial.eval x (p s') = 1
      rw [qsstEquilibrium]
      field_simp [hω s', hx s', hp s']
    rw [hcancel, one_mul]
    have hsplit : kineticPart P s - crossNegativePart P s = P s :=
      kineticPart_sub_crossNegativePart P s
    rw [← hsplit, map_sub]
  · simp only [hs, ↓reduceDIte, eval_liftLeft]

/-- Closed-form solution of the frozen adjoined fast ODE `μ y' = ω_s - x_s p_s(x) y` with
initial value `y₀` at `t₀`. -/
noncomputable def qsstFrozenFastSol {S₂ : Finset σ} (μ : ℝ) (ω : S₂ → ℝ)
    (p : S₂ → MvPolynomial σ ℝ) (x : σ → ℝ) (s : S₂) (y₀ t₀ t : ℝ) : ℝ :=
  qsstEquilibrium ω p x s +
    (y₀ - qsstEquilibrium ω p x s) *
      Real.exp (-(x s.1 * MvPolynomial.eval x (p s) / μ) * (t - t₀))

/-- `qsstFrozenFastSol` solves the fast adjoined ODE `μ y'(t) = ω_s - x_s p_s(x) y(t)` for every
`t : ℝ`. -/
theorem qsstFrozenFastSol_hasDerivAt {S₂ : Finset σ} {μ : ℝ} (hμ : μ ≠ 0) (ω : S₂ → ℝ)
    (p : S₂ → MvPolynomial σ ℝ) {x : σ → ℝ} (s : S₂)
    (hx : x s.1 ≠ 0) (hp : MvPolynomial.eval x (p s) ≠ 0) (y₀ t₀ t : ℝ) :
    HasDerivAt (qsstFrozenFastSol μ ω p x s y₀ t₀)
      (μ⁻¹ * (ω s - x s.1 * MvPolynomial.eval x (p s) *
        qsstFrozenFastSol μ ω p x s y₀ t₀ t)) t := by
  set a := x s.1 * MvPolynomial.eval x (p s)
  have ha_ne : a ≠ 0 := mul_ne_zero hx hp
  set ystar := qsstEquilibrium ω p x s
  have hexp :
      HasDerivAt (fun τ ↦ Real.exp (-(a / μ) * (τ - t₀)))
        (Real.exp (-(a / μ) * (t - t₀)) * (-(a / μ) * 1)) t := by
    have hlin : HasDerivAt (fun τ ↦ -(a / μ) * (τ - t₀)) (-(a / μ) * 1) t :=
      ((hasDerivAt_id t).sub_const t₀).const_mul (-(a / μ))
    exact Real.hasDerivAt_exp (-(a / μ) * (t - t₀)) |>.comp t hlin
  have hfull :
      HasDerivAt (qsstFrozenFastSol μ ω p x s y₀ t₀)
        (0 + (y₀ - ystar) * (Real.exp (-(a / μ) * (t - t₀)) * (-(a / μ) * 1))) t :=
    (hasDerivAt_const t ystar).add (hexp.const_mul (y₀ - ystar))
  convert hfull using 1
  dsimp only [qsstFrozenFastSol, ystar, qsstEquilibrium, a]
  field_simp [hμ, ha_ne]
  ring

/-- For `x_s > 0`, `p_s(x) > 0`, `ω_s > 0`, `μ > 0`, and `y₀ ≥ 0`, `qsstFrozenFastSol` remains
nonnegative for all `t ≥ t₀` and converges exponentially to `qsstEquilibrium ω p x s` both as
`t → ∞` and as `μ ↓ 0` (for `t > t₀`). -/
theorem qsstFrozenFastSol_nonneg_and_tendsto {S₂ : Finset σ} {μ : ℝ} (hμ : 0 < μ)
    {ω : S₂ → ℝ} (hω : ∀ s, 0 < ω s) (p : S₂ → MvPolynomial σ ℝ)
    {x : σ → ℝ} (hx : ∀ s : S₂, 0 < x s.1) (hp : ∀ s : S₂, 0 < MvPolynomial.eval x (p s))
    (s : S₂) {y₀ : ℝ} (hy₀ : 0 ≤ y₀) (t₀ : ℝ) :
    (∀ t ≥ t₀, 0 ≤ qsstFrozenFastSol μ ω p x s y₀ t₀ t) ∧
      Tendsto (qsstFrozenFastSol μ ω p x s y₀ t₀) atTop (𝓝 (qsstEquilibrium ω p x s)) ∧
      ∀ t > t₀, Tendsto (fun m ↦ qsstFrozenFastSol m ω p x s y₀ t₀ t)
        (𝓝[>] 0) (𝓝 (qsstEquilibrium ω p x s)) := by
  set a := x s.1 * MvPolynomial.eval x (p s)
  have ha : 0 < a := mul_pos (hx s) (hp s)
  set ystar := qsstEquilibrium ω p x s
  have hystar : 0 < ystar := div_pos (hω s) ha
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    dsimp only [qsstFrozenFastSol]
    have hexp_le : Real.exp (-(a / μ) * (t - t₀)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_nonneg ha.le hμ.le))
        (sub_nonneg.mpr ht)
    have hexp_nonneg : 0 ≤ Real.exp (-(a / μ) * (t - t₀)) := (Real.exp_pos _).le
    nlinarith
  · have hlim : Tendsto (fun t ↦ -(a / μ) * (t - t₀)) atTop atBot := by
      have hsub : Tendsto (fun t : ℝ ↦ t - t₀) atTop atTop :=
        tendsto_atTop_add_const_right atTop (-t₀) tendsto_id
      exact Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr (div_pos ha hμ)) hsub
    have hexp0 : Tendsto (fun t ↦ Real.exp (-(a / μ) * (t - t₀))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hlim
    change Tendsto (fun t ↦ ystar + (y₀ - ystar) * Real.exp (-(a / μ) * (t - t₀)))
      atTop (𝓝 ystar)
    simpa only [mul_zero, add_zero] using
      (tendsto_const_nhds (x := ystar)).add (hexp0.const_mul (y₀ - ystar))
  · intro t ht
    have hdt : 0 < t - t₀ := sub_pos.mpr ht
    have hinv : Tendsto (fun m : ℝ ↦ m⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
    have hdiv : Tendsto (fun m : ℝ ↦ -(a * (t - t₀)) * m⁻¹) (𝓝[>] 0) atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr (mul_pos ha hdt)) hinv
    have heq : ∀ m : ℝ, -(a / m) * (t - t₀) = -(a * (t - t₀)) * m⁻¹ := fun m ↦ by ring
    have hexp0 : Tendsto (fun m ↦ Real.exp (-(a / m) * (t - t₀))) (𝓝[>] 0) (𝓝 0) :=
      (Real.tendsto_exp_atBot.comp hdiv).congr (fun m ↦ by simp [heq])
    change Tendsto (fun m ↦ ystar + (y₀ - ystar) * Real.exp (-(a / m) * (t - t₀)))
      (𝓝[>] 0) (𝓝 ystar)
    simpa only [mul_zero, add_zero] using
      (tendsto_const_nhds (x := ystar)).add (hexp0.const_mul (y₀ - ystar))

/-- When a slow non-kinetic species `x_s` is at extinction (`x_s = 0`), the adjoined fast equation
becomes `y'_s = ω_s / μ`, whose solution `y₀ + (ω_s / μ) (t - t₀)` diverges to `+∞` as `μ ↓ 0` for
every `t > t₀`. -/
theorem qsst_fast_blowup_at_extinction (P : PolyVectorField σ ℝ) (S₂ : Finset σ)
    {ω : S₂ → ℝ} (hω : ∀ s, 0 < ω s) (p : S₂ → MvPolynomial σ ℝ)
    (s : S₂) (y₀ t₀ : ℝ) :
    (∀ (μ : ℝ) (x : ℝ → σ → ℝ), μ ≠ 0 →
      (∀ t, x t s.1 = 0) →
      ∀ t, HasDerivAt (fun τ ↦ y₀ + (ω s / μ) * (τ - t₀))
        (MvPolynomial.eval (Sum.elim (x t) (fun _ ↦ y₀ + (ω s / μ) * (t - t₀)))
          (qsstPolyField P S₂ μ ω p (Sum.inr s))) t) ∧
      ∀ t > t₀, Tendsto (fun μ : ℝ ↦ y₀ + (ω s / μ) * (t - t₀)) (𝓝[>] 0) atTop := by
  refine ⟨?_, ?_⟩
  · intro μ x _ hx0 t
    rw [eval_qsstPolyField_inr, hx0 t, zero_mul, zero_mul, sub_zero]
    have hd : HasDerivAt (fun τ ↦ y₀ + (ω s / μ) * (τ - t₀)) (0 + (ω s / μ) * 1) t :=
      (hasDerivAt_const t y₀).add (((hasDerivAt_id t).sub_const t₀).const_mul (ω s / μ))
    convert hd using 1
    ring
  · intro t ht
    have hc : 0 < ω s * (t - t₀) := mul_pos (hω s) (sub_pos.mpr ht)
    have hdiv : Tendsto (fun μ : ℝ ↦ (ω s * (t - t₀)) * μ⁻¹) (𝓝[>] 0) atTop :=
      Tendsto.const_mul_atTop hc tendsto_inv_nhdsGT_zero
    have heq : ∀ μ : ℝ, y₀ + (ω s / μ) * (t - t₀) = y₀ + (ω s * (t - t₀)) * μ⁻¹ := fun μ ↦ by
      ring
    exact (tendsto_atTop_add_const_left (𝓝[>] 0) y₀ hdiv).congr fun μ ↦ (heq μ).symm

end QSST

/-! ## 3. Kowalski Transformation -/

section Kowalski

variable {σ : Type*}

/-- The general polynomial vector field `Ψ_Kow(P)` on `σ ⊕ S₂` induced by replacing cross-negative
terms in `s ∈ S₂` with `- x_s y_s P_s⁻(x)` and adjoining `ẏ_s = - y_s² P_s(x)`. -/
noncomputable def kowalskiPolyField (P : PolyVectorField σ ℝ) (S₂ : Finset σ) :
    PolyVectorField (σ ⊕ S₂) ℝ
  | Sum.inl s => by
      classical
      exact if hs : s ∈ S₂ then
        liftLeft (kineticPart P s) -
          MvPolynomial.X (Sum.inl s) * MvPolynomial.X (Sum.inr ⟨s, hs⟩) *
            liftLeft (crossNegativePart P s)
      else liftLeft (P s)
  | Sum.inr s =>
    -(MvPolynomial.X (Sum.inr s) ^ 2 * liftLeft (P s.1))

@[simp]
theorem kowalskiPolyField_inl_of_mem (P : PolyVectorField σ ℝ) (S₂ : Finset σ)
    {s : σ} (hs : s ∈ S₂) :
    kowalskiPolyField P S₂ (Sum.inl s) =
      liftLeft (kineticPart P s) -
        MvPolynomial.X (Sum.inl s) * MvPolynomial.X (Sum.inr ⟨s, hs⟩) *
          liftLeft (crossNegativePart P s) := by
  classical
  simp [kowalskiPolyField, hs]

@[simp]
theorem kowalskiPolyField_inl_of_notMem (P : PolyVectorField σ ℝ) (S₂ : Finset σ)
    {s : σ} (hs : s ∉ S₂) :
    kowalskiPolyField P S₂ (Sum.inl s) = liftLeft (P s) := by
  classical
  simp [kowalskiPolyField, hs]

@[simp]
theorem kowalskiPolyField_inr (P : PolyVectorField σ ℝ) (S₂ : Finset σ) (s : S₂) :
    kowalskiPolyField P S₂ (Sum.inr s) =
      -(MvPolynomial.X (Sum.inr s) ^ 2 * liftLeft (P s.1)) := by rfl

theorem eval_kowalskiPolyField_inl_of_mem (P : PolyVectorField σ ℝ) (S₂ : Finset σ)
    (x : σ → ℝ) (y : S₂ → ℝ) {s : σ} (hs : s ∈ S₂) :
    MvPolynomial.eval (Sum.elim x y) (kowalskiPolyField P S₂ (Sum.inl s)) =
      MvPolynomial.eval x (kineticPart P s) -
        x s * y ⟨s, hs⟩ * MvPolynomial.eval x (crossNegativePart P s) := by
  simp [kowalskiPolyField_inl_of_mem P S₂ hs]

theorem eval_kowalskiPolyField_inl_of_notMem (P : PolyVectorField σ ℝ) (S₂ : Finset σ)
    (x : σ → ℝ) (y : S₂ → ℝ) {s : σ} (hs : s ∉ S₂) :
    MvPolynomial.eval (Sum.elim x y) (kowalskiPolyField P S₂ (Sum.inl s)) =
      MvPolynomial.eval x (P s) := by
  simp [kowalskiPolyField_inl_of_notMem P S₂ hs]

theorem eval_kowalskiPolyField_inr (P : PolyVectorField σ ℝ) (S₂ : Finset σ)
    (x : σ → ℝ) (y : S₂ → ℝ) (s : S₂) :
    MvPolynomial.eval (Sum.elim x y) (kowalskiPolyField P S₂ (Sum.inr s)) =
      -(y s ^ 2 * MvPolynomial.eval x (P s.1)) := by
  simp [kowalskiPolyField_inr]

/-- The general system `Ψ_Kow(P)` is always a kinetic polynomial vector field. -/
theorem isKineticPolyField_kowalskiPolyField (P : PolyVectorField σ ℝ) (S₂ : Finset σ)
    (hS₂ : ∀ s ∉ S₂, ∀ α : σ →₀ ℕ, α s = 0 → 0 ≤ (P s).coeff α) :
    IsKineticPolyField (kowalskiPolyField P S₂) := by
  classical
  rw [isKineticPolyField_def]
  intro u β hβu
  cases u with
  | inl s =>
    by_cases hs : s ∈ S₂
    · simp only [kowalskiPolyField_inl_of_mem P S₂ hs, AddMonoidAlgebra.coeff_sub,
        Finsupp.sub_apply]
      let s' : S₂ := ⟨s, hs⟩
      have hsub0 :
          (MvPolynomial.X (Sum.inl s) * MvPolynomial.X (Sum.inr s') *
            liftLeft (crossNegativePart P s)).coeff β = 0 := by
        rw [mul_assoc]
        exact coeff_X_mul_eq_zero_of_apply_eq_zero (Sum.inl s) _ hβu
      rw [hsub0, sub_zero]
      by_cases hright : ∀ t : S₂, β (Sum.inr t) = 0
      · rw [coeff_liftLeft_of_inr_eq_zero _ hright]
        exact ((isKineticPolyField_def _).mp (isKineticPolyField_kineticPart P)) s _
          (by simp [Finsupp.comapDomain_apply, hβu])
      · push Not at hright
        obtain ⟨t, ht⟩ := hright
        rw [coeff_liftLeft_of_inr_ne_zero _ ht]
    · simp only [kowalskiPolyField_inl_of_notMem P S₂ hs]
      by_cases hright : ∀ t : S₂, β (Sum.inr t) = 0
      · rw [coeff_liftLeft_of_inr_eq_zero _ hright]
        exact hS₂ s hs _ (by simp [Finsupp.comapDomain_apply, hβu])
      · push Not at hright
        obtain ⟨t, ht⟩ := hright
        rw [coeff_liftLeft_of_inr_ne_zero _ ht]
  | inr s =>
    rw [kowalskiPolyField_inr, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, sq, mul_assoc,
      coeff_X_mul_eq_zero_of_apply_eq_zero (Sum.inr s) _ hβu, neg_zero]

/-- Forward trajectory lift for `Ψ_Kow(P)`: any differentiable trajectory `x(t)` of `P` with
`x_r(t) ≠ 0` for `r ∈ S₂` lifts via `y_r(t) = (x_r(t))⁻¹` to an exact trajectory of
`kowalskiPolyField P S₂`. -/
theorem kowalski_lift_hasDerivAt (P : PolyVectorField σ ℝ) (S₂ : Finset σ)
    {x : ℝ → σ → ℝ} {t : ℝ}
    (hx_deriv : ∀ s : σ, HasDerivAt (fun τ ↦ x τ s) (MvPolynomial.eval (x t) (P s)) t)
    (hx_ne : ∀ r : S₂, x t r.1 ≠ 0) :
    (∀ s : σ, HasDerivAt (fun τ ↦ x τ s)
      (MvPolynomial.eval (Sum.elim (x t) (fun r : S₂ ↦ (x t r.1)⁻¹))
        (kowalskiPolyField P S₂ (Sum.inl s))) t) ∧
    (∀ r : S₂, HasDerivAt (fun τ ↦ (x τ r.1)⁻¹)
      (MvPolynomial.eval (Sum.elim (x t) (fun r : S₂ ↦ (x t r.1)⁻¹))
        (kowalskiPolyField P S₂ (Sum.inr r))) t) := by
  refine ⟨?_, ?_⟩
  · intro s
    by_cases hs : s ∈ S₂
    · rw [eval_kowalskiPolyField_inl_of_mem P S₂ _ _ hs, mul_inv_cancel₀ (hx_ne ⟨s, hs⟩), one_mul]
      have hsplit : kineticPart P s - crossNegativePart P s = P s :=
        kineticPart_sub_crossNegativePart P s
      rw [← map_sub, hsplit]
      exact hx_deriv s
    · rw [eval_kowalskiPolyField_inl_of_notMem P S₂ _ _ hs]
      exact hx_deriv s
  · intro r
    rw [eval_kowalskiPolyField_inr]
    convert (hx_deriv r.1).inv (hx_ne r) using 1
    field_simp [hx_ne r]

/-- On the invariant manifold `y_s = x_s⁻¹` (`x_s ≠ 0`), the slow equations of `Ψ_Kow(P)`
identically recover `P`. -/
theorem kowalskiSlowDrift_eval_reciprocal (P : PolyVectorField σ ℝ) (S₂ : Finset σ)
    {x : σ → ℝ} (hx : ∀ s : S₂, x s.1 ≠ 0) (s : σ) :
    MvPolynomial.eval (Sum.elim x (fun r : S₂ ↦ (x r.1)⁻¹))
        (kowalskiPolyField P S₂ (Sum.inl s)) =
      MvPolynomial.eval x (P s) := by
  dsimp only [kowalskiPolyField]
  by_cases hs : s ∈ S₂
  · simp only [hs, ↓reduceDIte, map_sub, map_mul, MvPolynomial.eval_X,
      Sum.elim_inl, Sum.elim_inr, eval_liftLeft]
    rw [mul_inv_cancel₀ (hx ⟨s, hs⟩), one_mul]
    have hsplit : kineticPart P s - crossNegativePart P s = P s :=
      kineticPart_sub_crossNegativePart P s
    rw [← hsplit, map_sub]
  · simp only [hs, ↓reduceDIte, eval_liftLeft]

/-- Invariant manifold theorem for `Ψ_Kow(P)`: along any solution `(x(t), y(t))` of the Kowalski
general system on `[t₀, T]` with `y_r(t₀) = (x_r(t₀))⁻¹` and bounded kinetic factor,
`x_r(t) y_r(t) = 1` holds for all `t ∈ [t₀, T]`. -/
theorem kowalski_invariant_product (P : PolyVectorField σ ℝ) (S₂ : Finset σ)
    {t₀ T M : ℝ}
    {x : ℝ → σ → ℝ} {y : ℝ → S₂ → ℝ} (r : S₂)
    (hx_cont : ContinuousOn (fun τ ↦ x τ r.1) (Icc t₀ T))
    (hy_cont : ContinuousOn (fun τ ↦ y τ r) (Icc t₀ T))
    (hx_sol : ∀ t ∈ Ioo t₀ T, HasDerivAt (fun τ ↦ x τ r.1)
      (MvPolynomial.eval (Sum.elim (x t) (y t)) (kowalskiPolyField P S₂ (Sum.inl r.1))) t)
    (hy_sol : ∀ t ∈ Ioo t₀ T, HasDerivAt (fun τ ↦ y τ r)
      (MvPolynomial.eval (Sum.elim (x t) (y t)) (kowalskiPolyField P S₂ (Sum.inr r))) t)
    (hbound : ∀ t ∈ Ioo t₀ T, -(MvPolynomial.eval (x t) (kineticPart P r.1) * y t r) ≤ M)
    (hinit : x t₀ r.1 * y t₀ r = 1) :
    ∀ t ∈ Icc t₀ T, x t r.1 * y t r = 1 := by
  let w : ℝ → ℝ := fun t ↦ x t r.1 * y t r - 1
  let E : ℝ → ℝ := fun t ↦ (w t) ^ 2
  have hw_cont : ContinuousOn w (Icc t₀ T) := (hx_cont.mul hy_cont).sub continuousOn_const
  have hw_deriv : ∀ t ∈ Ioo t₀ T,
      HasDerivAt w (-(MvPolynomial.eval (x t) (kineticPart P r.1) * y t r) * w t) t := by
    intro t ht
    have hmul : HasDerivAt (fun τ ↦ x τ r.1 * y τ r)
        (MvPolynomial.eval (Sum.elim (x t) (y t)) (kowalskiPolyField P S₂ (Sum.inl r.1)) * y t r +
          x t r.1 *
            MvPolynomial.eval (Sum.elim (x t) (y t)) (kowalskiPolyField P S₂ (Sum.inr r))) t :=
      (hx_sol t ht).mul (hy_sol t ht)
    convert hmul.sub_const (1 : ℝ) using 1
    dsimp only [kowalskiPolyField, w]
    simp only [r.2, ↓reduceDIte, map_sub, map_neg, map_mul, map_pow, MvPolynomial.eval_X,
      Sum.elim_inl, Sum.elim_inr, eval_liftLeft]
    have hsplit : kineticPart P r.1 - crossNegativePart P r.1 = P r.1 :=
      kineticPart_sub_crossNegativePart P r.1
    have heval_split :
        MvPolynomial.eval (x t) (kineticPart P r.1) -
          MvPolynomial.eval (x t) (crossNegativePart P r.1) =
        MvPolynomial.eval (x t) (P r.1) := by
      rw [← map_sub, hsplit]
    rw [← heval_split]
    ring
  have hE_deriv : ∀ t ∈ Ioo t₀ T,
      HasDerivAt E (2 * (-(MvPolynomial.eval (x t) (kineticPart P r.1) * y t r)) * E t) t := by
    intro t ht
    have hpow : HasDerivAt (fun τ ↦ (w τ) ^ 2)
        (2 * w t ^ (2 - 1) * (-(MvPolynomial.eval (x t) (kineticPart P r.1) * y t r) * w t)) t :=
      (hw_deriv t ht).pow 2
    convert hpow using 1
    dsimp only [E]
    ring
  have hzero := TauCeti.eq_zero_on_interval_of_deriv_le_mul (a := t₀) (b := T) (C := 2 * M)
    (hw_cont.pow 2) (fun t ht ↦ (hE_deriv t ht).differentiableAt)
    (by simp [w, hinit]) (fun t _ ↦ sq_nonneg _)
    (fun t ht ↦ by
      change deriv E t ≤ 2 * M * E t
      rw [(hE_deriv t ht).deriv]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hbound t ht) zero_le_two)
        (sq_nonneg _))
  intro t ht
  have hEt : E t = 0 := hzero ht
  have hwt : w t = 0 := sq_eq_zero_iff.mp hEt
  exact sub_eq_zero.mp hwt

/-- Irreversible extinction under `Ψ_Kow(P)`: if `y_r(t₁) = 0`, then `y_r(t) = 0` for all
`t ∈ [t₁, T]` along any solution of `Ψ_Kow(P)` on `[t₁, T]`. -/
theorem kowalski_extinction_invariant (P : PolyVectorField σ ℝ) (S₂ : Finset σ)
    {t₁ T M : ℝ} {x : ℝ → σ → ℝ} {y : ℝ → S₂ → ℝ} (r : S₂)
    (hy_cont : ContinuousOn (fun τ ↦ y τ r) (Icc t₁ T))
    (hy_sol : ∀ t ∈ Ioo t₁ T, HasDerivAt (fun τ ↦ y τ r)
      (MvPolynomial.eval (Sum.elim (x t) (y t)) (kowalskiPolyField P S₂ (Sum.inr r))) t)
    (hbound : ∀ t ∈ Ioo t₁ T, -(y t r * MvPolynomial.eval (x t) (P r.1)) ≤ M)
    (hy_zero : y t₁ r = 0) :
    ∀ t ∈ Icc t₁ T, y t r = 0 := by
  let E : ℝ → ℝ := fun t ↦ (y t r) ^ 2
  have hE_deriv : ∀ t ∈ Ioo t₁ T,
      HasDerivAt E (2 * (-(y t r * MvPolynomial.eval (x t) (P r.1))) * E t) t := by
    intro t ht
    have hpow : HasDerivAt (fun τ ↦ (y τ r) ^ 2)
        (2 * y t r ^ (2 - 1) *
          MvPolynomial.eval (Sum.elim (x t) (y t)) (kowalskiPolyField P S₂ (Sum.inr r))) t :=
      (hy_sol t ht).pow 2
    convert hpow using 1
    dsimp only [E, kowalskiPolyField]
    simp only [map_neg, map_mul, map_pow, MvPolynomial.eval_X, Sum.elim_inr, eval_liftLeft]
    ring
  have hzero := TauCeti.eq_zero_on_interval_of_deriv_le_mul (a := t₁) (b := T) (C := 2 * M)
    (hy_cont.pow 2) (fun t ht ↦ (hE_deriv t ht).differentiableAt)
    (by simp [hy_zero]) (fun t _ ↦ sq_nonneg _)
    (fun t ht ↦ by
      change deriv E t ≤ 2 * M * E t
      rw [(hE_deriv t ht).deriv]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hbound t ht) zero_le_two)
        (sq_nonneg _))
  intro t ht
  exact sq_eq_zero_iff.mp (hzero ht)

/-- Under `Ψ_QSST(P)` with `μ > 0` and `ω_r > 0`, when `y_r = 0` the adjoined drift is strictly
positive (`ω_r / μ > 0`), regenerating `y_r`. -/
theorem qsst_fastDrift_pos_at_zero (P : PolyVectorField σ ℝ) (S₂ : Finset σ)
    {μ : ℝ} (hμ : 0 < μ) {ω : S₂ → ℝ} (hω : ∀ s, 0 < ω s)
    (p : S₂ → MvPolynomial σ ℝ) (x : σ → ℝ) (y : S₂ → ℝ) (r : S₂) (hyr : y r = 0) :
    0 < MvPolynomial.eval (Sum.elim x y) (qsstPolyField P S₂ μ ω p (Sum.inr r)) := by
  dsimp only [qsstPolyField]
  simp only [map_mul, map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X, Sum.elim_inl,
    Sum.elim_inr, hyr, mul_zero, zero_mul, sub_zero]
  exact mul_pos (inv_pos.mpr hμ) (hω r)

end Kowalski

end Papers.arxiv_2301_09987

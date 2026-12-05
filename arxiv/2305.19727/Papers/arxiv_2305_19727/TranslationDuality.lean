module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meyer Scetbon, Michal Klein, Giovanni
   Palla, Marco Cuturi, "Unbalanced Low-rank Optimal Transport Solvers", arXiv:2305.19727 (v1),
   https://arxiv.org/abs/2305.19727v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_19727.TranslationInvariant

/-!
# Dual Equivalence and Counterexample for Translation-Invariant ULOT

This module completes Section 3.2 of *Unbalanced Low-rank Optimal Transport Solvers*
(`arXiv:2305.19727v1`): closed-form evaluation and shift equivariance of the optimal translation
scalars `(tiLambda1Opt, tiLambda2Opt)`, equivalence between the standard and translation-invariant
dual problems, standing-hypothesis non-vacuity on
`Fin 2 × Fin 1`, and a concrete counterexample documenting the printed `c₂` marginal typo.

## Source correspondence

- `sections/contrib.tex`:
  - Section 3.2 `\label{sec:ulot-dyk}`, `\label{eq-dual-reformulated}` (lines 116–130):
    `barycenterDualObj_le_tiBarycenterDualObj`, `barycenterDualObj_eq_tiBarycenterDualObj_iff`,
    `tiBarycenterDualObj_eq_barycenterDualObj_shiftVec_tiLambdaOpt`,
    `bddAbove_tiBarycenterDualObj`, `sSup_tiBarycenterDualObj_eq_sSup_barycenterDualObj`,
    `isMaximizer_tiBarycenterDualObj_iff_shiftVec_tiLambdaOpt`, `exists_tiDual_standing_witness`.
  - Proposition 2 `\label{prop-TI}` (lines 130–142):
    `tiBarycenterDualObj_eq_translatedDualObj_tiLambdaOpt`, `tiLambdaOpt_shiftVec`,
    `tiLambda1Opt_shiftVec`, `tiLambda2Opt_shiftVec`.

## Formalization Notes

- In `sections/contrib.tex` (Proposition 2, line 140) and
  `sections/appendix.tex` (Appendix C.3, line 354), $c_2$ prints
  $a$ instead of $b$ in the numerator $\langle \exp(-\tilde f_2 / \tau_2), a \rangle$, whereas
  Appendix C.3 (lines 333, 339, 344) and Algorithm 2 (line 153) use $b$. `tiC2` uses $b$, and
  `exists_counterexample_tiC2_with_a_instead_of_b` refutes the $a$-formula on `Fin 2`.
-/

public section

noncomputable section

open Real Set
open scoped BigOperators Matrix

namespace Papers.arxiv_2305_19727

/-! ### 1. Closed-Form Evaluation and Shift Equivariance of Optimal Multipliers -/

section InnerMaximizer

variable {ι κ ρ : Type*} [Fintype ι] [Fintype κ] [Fintype ρ]

/-- Closed-form evaluation of `tiBarycenterDualObj` at `(tiLambda1Opt, tiLambda2Opt)`. -/
theorem tiBarycenterDualObj_eq_translatedDualObj_tiLambdaOpt
    [Nonempty ι] [Nonempty κ] [Nonempty ρ]
    {γ τ₁ τ₂ : ℝ} (hγ : 0 < γ) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) {a : ι → ℝ} {b : κ → ℝ}
    {ξ₃ : ρ → ℝ} (ha : IsPosVec a) (hb : IsPosVec b) (hξ₃ : IsPosVec ξ₃)
    (Ξ₁ : Matrix ι ρ ℝ) (Ξ₂ : Matrix κ ρ ℝ) (f₁ : ι → ℝ) (h₁ : ρ → ℝ) (f₂ : κ → ℝ) (h₂ : ρ → ℝ) :
    tiBarycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁ h₁ f₂ h₂ =
      translatedDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁ h₁ f₂ h₂
        (tiLambda1Opt γ τ₁ τ₂ a b ξ₃ f₁ h₁ f₂ h₂) (tiLambda2Opt γ τ₁ τ₂ a b ξ₃ f₁ h₁ f₂ h₂) := by
  rw [tiBarycenterDualObj_def]
  exact (isGreatest_translatedDualObj hγ hτ₁ hτ₂ ha hb hξ₃ Ξ₁ Ξ₂ f₁ h₁ f₂ h₂).csSup_eq

/-- Shift equivariance of `(tiLambda1Opt, tiLambda2Opt)` under potential translation. -/
theorem tiLambdaOpt_shiftVec [Nonempty ι] [Nonempty κ] [Nonempty ρ]
    {γ τ₁ τ₂ : ℝ} (hγ : 0 < γ) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) {a : ι → ℝ} {b : κ → ℝ}
    {ξ₃ : ρ → ℝ} (ha : IsPosVec a) (hb : IsPosVec b) (hξ₃ : IsPosVec ξ₃)
    (f₁ : ι → ℝ) (h₁ : ρ → ℝ) (f₂ : κ → ℝ) (h₂ : ρ → ℝ) (s₁ s₂ : ℝ) :
    tiLambda1Opt γ τ₁ τ₂ a b ξ₃
        (shiftVec f₁ s₁) (shiftVec h₁ (-s₁)) (shiftVec f₂ s₂) (shiftVec h₂ (-s₂)) =
      tiLambda1Opt γ τ₁ τ₂ a b ξ₃ f₁ h₁ f₂ h₂ - s₁ ∧
    tiLambda2Opt γ τ₁ τ₂ a b ξ₃
        (shiftVec f₁ s₁) (shiftVec h₁ (-s₁)) (shiftVec f₂ s₂) (shiftVec h₂ (-s₂)) =
      tiLambda2Opt γ τ₁ τ₂ a b ξ₃ f₁ h₁ f₂ h₂ - s₂ := by
  let Ξ₁ : Matrix ι ρ ℝ := Matrix.of fun _ _ ↦ 1; let Ξ₂ : Matrix κ ρ ℝ := Matrix.of fun _ _ ↦ 1
  set f₁' := shiftVec f₁ s₁; set h₁' := shiftVec h₁ (-s₁)
  set f₂' := shiftVec f₂ s₂; set h₂' := shiftVec h₂ (-s₂)
  set s₁Star := tiLambda1Opt γ τ₁ τ₂ a b ξ₃ f₁ h₁ f₂ h₂
  set s₂Star := tiLambda2Opt γ τ₁ τ₂ a b ξ₃ f₁ h₁ f₂ h₂
  have heq : translatedDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁' h₁' f₂' h₂' (s₁Star - s₁) (s₂Star - s₂) =
      translatedDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁' h₁' f₂' h₂'
        (tiLambda1Opt γ τ₁ τ₂ a b ξ₃ f₁' h₁' f₂' h₂')
        (tiLambda2Opt γ τ₁ τ₂ a b ξ₃ f₁' h₁' f₂' h₂') := by
    rw [translatedDualObj_shiftVec, add_sub_cancel, add_sub_cancel,
      ← tiBarycenterDualObj_eq_translatedDualObj_tiLambdaOpt hγ hτ₁ hτ₂ ha hb hξ₃ Ξ₁ Ξ₂
        f₁ h₁ f₂ h₂,
      ← tiBarycenterDualObj_shiftVec γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁ h₁ f₂ h₂ s₁ s₂,
      tiBarycenterDualObj_eq_translatedDualObj_tiLambdaOpt hγ hτ₁ hτ₂ ha hb hξ₃ Ξ₁ Ξ₂
        f₁' h₁' f₂' h₂']
  have huniq := (translatedDualObj_eq_tiLambdaOpt_iff hγ hτ₁ hτ₂ ha hb hξ₃ Ξ₁ Ξ₂ f₁' h₁' f₂' h₂'
    (s₁Star - s₁) (s₂Star - s₂)).mp heq
  exact ⟨huniq.1.symm, huniq.2.symm⟩

/-- Shifting `(f₁, h₁, f₂, h₂)` by `(s₁, -s₁, s₂, -s₂)` shifts `tiLambda1Opt` by `-s₁`. -/
theorem tiLambda1Opt_shiftVec [Nonempty ι] [Nonempty κ] [Nonempty ρ]
    {γ τ₁ τ₂ : ℝ} (hγ : 0 < γ) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) {a : ι → ℝ} {b : κ → ℝ}
    {ξ₃ : ρ → ℝ} (ha : IsPosVec a) (hb : IsPosVec b) (hξ₃ : IsPosVec ξ₃)
    (f₁ : ι → ℝ) (h₁ : ρ → ℝ) (f₂ : κ → ℝ) (h₂ : ρ → ℝ) (s₁ s₂ : ℝ) :
    tiLambda1Opt γ τ₁ τ₂ a b ξ₃
        (shiftVec f₁ s₁) (shiftVec h₁ (-s₁)) (shiftVec f₂ s₂) (shiftVec h₂ (-s₂)) =
      tiLambda1Opt γ τ₁ τ₂ a b ξ₃ f₁ h₁ f₂ h₂ - s₁ :=
  (tiLambdaOpt_shiftVec hγ hτ₁ hτ₂ ha hb hξ₃ f₁ h₁ f₂ h₂ s₁ s₂).1

/-- Shifting `(f₁, h₁, f₂, h₂)` by `(s₁, -s₁, s₂, -s₂)` shifts `tiLambda2Opt` by `-s₂`. -/
theorem tiLambda2Opt_shiftVec [Nonempty ι] [Nonempty κ] [Nonempty ρ]
    {γ τ₁ τ₂ : ℝ} (hγ : 0 < γ) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) {a : ι → ℝ} {b : κ → ℝ}
    {ξ₃ : ρ → ℝ} (ha : IsPosVec a) (hb : IsPosVec b) (hξ₃ : IsPosVec ξ₃)
    (f₁ : ι → ℝ) (h₁ : ρ → ℝ) (f₂ : κ → ℝ) (h₂ : ρ → ℝ) (s₁ s₂ : ℝ) :
    tiLambda2Opt γ τ₁ τ₂ a b ξ₃
        (shiftVec f₁ s₁) (shiftVec h₁ (-s₁)) (shiftVec f₂ s₂) (shiftVec h₂ (-s₂)) =
      tiLambda2Opt γ τ₁ τ₂ a b ξ₃ f₁ h₁ f₂ h₂ - s₂ :=
  (tiLambdaOpt_shiftVec hγ hτ₁ hτ₂ ha hb hξ₃ f₁ h₁ f₂ h₂ s₁ s₂).2

end InnerMaximizer

/-! ### 2. Equivalence of Standard and Translation-Invariant Dual Problems -/

section DualEquivalence

variable {ι κ ρ : Type*} [Fintype ι] [Fintype κ] [Fintype ρ]

/-- The translation-invariant dual objective `𝒟_TI` dominates `𝒟` at every `(f₁, h₁, f₂, h₂)`. -/
theorem barycenterDualObj_le_tiBarycenterDualObj [Nonempty ι] [Nonempty κ] [Nonempty ρ]
    {γ τ₁ τ₂ : ℝ} (hγ : 0 < γ) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) {a : ι → ℝ} {b : κ → ℝ}
    {ξ₃ : ρ → ℝ} (ha : IsPosVec a) (hb : IsPosVec b) (hξ₃ : IsPosVec ξ₃)
    (Ξ₁ : Matrix ι ρ ℝ) (Ξ₂ : Matrix κ ρ ℝ) (f₁ : ι → ℝ) (h₁ : ρ → ℝ) (f₂ : κ → ℝ) (h₂ : ρ → ℝ) :
    barycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁ h₁ f₂ h₂ ≤
      tiBarycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁ h₁ f₂ h₂ := by
  rw [← translatedDualObj_zero_zero,
    tiBarycenterDualObj_eq_translatedDualObj_tiLambdaOpt hγ hτ₁ hτ₂ ha hb hξ₃ Ξ₁ Ξ₂ f₁ h₁ f₂ h₂]
  exact translatedDualObj_le_tiLambdaOpt hγ hτ₁ hτ₂ ha hb hξ₃ Ξ₁ Ξ₂ f₁ h₁ f₂ h₂ 0 0

/-- `barycenterDualObj` equals `tiBarycenterDualObj` at `(f₁, h₁, f₂, h₂)` if and only if the
optimal translations `(tiLambda1Opt, tiLambda2Opt)` both vanish. -/
theorem barycenterDualObj_eq_tiBarycenterDualObj_iff [Nonempty ι] [Nonempty κ] [Nonempty ρ]
    {γ τ₁ τ₂ : ℝ} (hγ : 0 < γ) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) {a : ι → ℝ} {b : κ → ℝ}
    {ξ₃ : ρ → ℝ} (ha : IsPosVec a) (hb : IsPosVec b) (hξ₃ : IsPosVec ξ₃)
    (Ξ₁ : Matrix ι ρ ℝ) (Ξ₂ : Matrix κ ρ ℝ) (f₁ : ι → ℝ) (h₁ : ρ → ℝ) (f₂ : κ → ℝ) (h₂ : ρ → ℝ) :
    barycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁ h₁ f₂ h₂ =
      tiBarycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁ h₁ f₂ h₂ ↔
      tiLambda1Opt γ τ₁ τ₂ a b ξ₃ f₁ h₁ f₂ h₂ = 0 ∧
        tiLambda2Opt γ τ₁ τ₂ a b ξ₃ f₁ h₁ f₂ h₂ = 0 := by
  rw [← translatedDualObj_zero_zero,
    tiBarycenterDualObj_eq_translatedDualObj_tiLambdaOpt hγ hτ₁ hτ₂ ha hb hξ₃ Ξ₁ Ξ₂ f₁ h₁ f₂ h₂,
    translatedDualObj_eq_tiLambdaOpt_iff hγ hτ₁ hτ₂ ha hb hξ₃ Ξ₁ Ξ₂ f₁ h₁ f₂ h₂ 0 0,
    eq_comm (a := (0 : ℝ)), eq_comm (a := (0 : ℝ))]

/-- `tiBarycenterDualObj` at `(f₁, h₁, f₂, h₂)` equals `barycenterDualObj` at the optimally
shifted potentials `(f₁ + λ₁⋆, h₁ - λ₁⋆, f₂ + λ₂⋆, h₂ - λ₂⋆)`. -/
theorem tiBarycenterDualObj_eq_barycenterDualObj_shiftVec_tiLambdaOpt
    [Nonempty ι] [Nonempty κ] [Nonempty ρ]
    {γ τ₁ τ₂ : ℝ} (hγ : 0 < γ) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂)
    {a : ι → ℝ} {b : κ → ℝ} {ξ₃ : ρ → ℝ} (ha : IsPosVec a) (hb : IsPosVec b) (hξ₃ : IsPosVec ξ₃)
    (Ξ₁ : Matrix ι ρ ℝ) (Ξ₂ : Matrix κ ρ ℝ) (f₁ : ι → ℝ) (h₁ : ρ → ℝ) (f₂ : κ → ℝ) (h₂ : ρ → ℝ) :
    tiBarycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁ h₁ f₂ h₂ =
      barycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃
        (shiftVec f₁ (tiLambda1Opt γ τ₁ τ₂ a b ξ₃ f₁ h₁ f₂ h₂))
        (shiftVec h₁ (-tiLambda1Opt γ τ₁ τ₂ a b ξ₃ f₁ h₁ f₂ h₂))
        (shiftVec f₂ (tiLambda2Opt γ τ₁ τ₂ a b ξ₃ f₁ h₁ f₂ h₂))
        (shiftVec h₂ (-tiLambda2Opt γ τ₁ τ₂ a b ξ₃ f₁ h₁ f₂ h₂)) :=
  (tiBarycenterDualObj_eq_translatedDualObj_tiLambdaOpt
    hγ hτ₁ hτ₂ ha hb hξ₃ Ξ₁ Ξ₂ f₁ h₁ f₂ h₂).trans (translatedDualObj_def ..)

/-- Bounded-above guard for `tiBarycenterDualObj` over all dual potentials. -/
theorem bddAbove_tiBarycenterDualObj [Nonempty ι] [Nonempty κ] [Nonempty ρ]
    {γ τ₁ τ₂ : ℝ} (hγ : 0 < γ) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂)
    {a : ι → ℝ} (ha : IsPosVec a) {b : κ → ℝ} (hb : IsPosVec b)
    {Ξ₁ : Matrix ι ρ ℝ} (hΞ₁ : IsPosMat Ξ₁) {Ξ₂ : Matrix κ ρ ℝ} (hΞ₂ : IsPosMat Ξ₂)
    {ξ₃ : ρ → ℝ} (hξ₃ : IsPosVec ξ₃) :
    BddAbove (Set.range fun p : (ι → ℝ) × (ρ → ℝ) × (κ → ℝ) × (ρ → ℝ) ↦
      tiBarycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  obtain ⟨M, hM⟩ := bddAbove_barycenterDualObj hγ hτ₁ hτ₂ ha hb hΞ₁ hΞ₂ hξ₃
  refine ⟨M, ?_⟩
  rintro _ ⟨⟨f₁, h₁, f₂, h₂⟩, rfl⟩
  dsimp only
  rw [tiBarycenterDualObj_eq_barycenterDualObj_shiftVec_tiLambdaOpt
    hγ hτ₁ hτ₂ ha hb hξ₃ Ξ₁ Ξ₂ f₁ h₁ f₂ h₂]
  exact hM ⟨(_, _, _, _), rfl⟩

/-- The global supremum of `tiBarycenterDualObj` equals the global supremum of
`barycenterDualObj`. -/
theorem sSup_tiBarycenterDualObj_eq_sSup_barycenterDualObj [Nonempty ι] [Nonempty κ] [Nonempty ρ]
    {γ τ₁ τ₂ : ℝ} (hγ : 0 < γ) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) {a : ι → ℝ} {b : κ → ℝ}
    {ξ₃ : ρ → ℝ} (ha : IsPosVec a) (hb : IsPosVec b) (hξ₃ : IsPosVec ξ₃)
    (Ξ₁ : Matrix ι ρ ℝ) (Ξ₂ : Matrix κ ρ ℝ) :
    sSup (Set.range fun p : (ι → ℝ) × (ρ → ℝ) × (κ → ℝ) × (ρ → ℝ) ↦
      tiBarycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ p.1 p.2.1 p.2.2.1 p.2.2.2) =
    sSup (Set.range fun p : (ι → ℝ) × (ρ → ℝ) × (κ → ℝ) × (ρ → ℝ) ↦
      barycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  set S_TI := Set.range fun p : (ι → ℝ) × (ρ → ℝ) × (κ → ℝ) × (ρ → ℝ) ↦
    tiBarycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ p.1 p.2.1 p.2.2.1 p.2.2.2
  set S := Set.range fun p : (ι → ℝ) × (ρ → ℝ) × (κ → ℝ) × (ρ → ℝ) ↦
    barycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ p.1 p.2.1 p.2.2.1 p.2.2.2
  have hsub : S_TI ⊆ S := by
    rintro _ ⟨⟨f₁, h₁, f₂, h₂⟩, rfl⟩
    exact ⟨(_, _, _, _), (tiBarycenterDualObj_eq_barycenterDualObj_shiftVec_tiLambdaOpt
      hγ hτ₁ hτ₂ ha hb hξ₃ Ξ₁ Ξ₂ f₁ h₁ f₂ h₂).symm⟩
  by_cases hbdd : BddAbove S
  · have hbdd_TI : BddAbove S_TI := hbdd.mono hsub
    refine le_antisymm (csSup_le_csSup hbdd (Set.range_nonempty _) hsub)
      (csSup_le (Set.range_nonempty _) fun _ ⟨⟨f₁, h₁, f₂, h₂⟩, h⟩ ↦ h ▸
        (barycenterDualObj_le_tiBarycenterDualObj hγ hτ₁ hτ₂ ha hb hξ₃ Ξ₁ Ξ₂ f₁ h₁ f₂ h₂).trans
          (le_csSup hbdd_TI ⟨(f₁, h₁, f₂, h₂), rfl⟩))
  · have hbdd_TI : ¬ BddAbove S_TI := fun ⟨M, hM⟩ ↦ hbdd ⟨M, fun _ ⟨⟨f₁, h₁, f₂, h₂⟩, h⟩ ↦ h ▸
      (barycenterDualObj_le_tiBarycenterDualObj hγ hτ₁ hτ₂ ha hb hξ₃ Ξ₁ Ξ₂ f₁ h₁ f₂ h₂).trans
        (hM ⟨(f₁, h₁, f₂, h₂), rfl⟩)⟩
    rw [csSup_of_not_bddAbove hbdd_TI, csSup_of_not_bddAbove hbdd]

/-- A potential tuple `(f₁, h₁, f₂, h₂)` maximizes `tiBarycenterDualObj` iff its optimally shifted
tuple `(f₁ + λ₁⋆, h₁ - λ₁⋆, f₂ + λ₂⋆, h₂ - λ₂⋆)` maximizes `barycenterDualObj`. -/
theorem isMaximizer_tiBarycenterDualObj_iff_shiftVec_tiLambdaOpt
    [Nonempty ι] [Nonempty κ] [Nonempty ρ]
    {γ τ₁ τ₂ : ℝ} (hγ : 0 < γ) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂)
    {a : ι → ℝ} {b : κ → ℝ} {ξ₃ : ρ → ℝ} (ha : IsPosVec a) (hb : IsPosVec b) (hξ₃ : IsPosVec ξ₃)
    (Ξ₁ : Matrix ι ρ ℝ) (Ξ₂ : Matrix κ ρ ℝ) (f₁ : ι → ℝ) (h₁ : ρ → ℝ) (f₂ : κ → ℝ) (h₂ : ρ → ℝ) :
    (∀ (f₁' : ι → ℝ) (h₁' : ρ → ℝ) (f₂' : κ → ℝ) (h₂' : ρ → ℝ),
      tiBarycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁' h₁' f₂' h₂' ≤
        tiBarycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁ h₁ f₂ h₂) ↔
    (∀ (f₁' : ι → ℝ) (h₁' : ρ → ℝ) (f₂' : κ → ℝ) (h₂' : ρ → ℝ),
      barycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁' h₁' f₂' h₂' ≤
        barycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃
          (shiftVec f₁ (tiLambda1Opt γ τ₁ τ₂ a b ξ₃ f₁ h₁ f₂ h₂))
          (shiftVec h₁ (-tiLambda1Opt γ τ₁ τ₂ a b ξ₃ f₁ h₁ f₂ h₂))
          (shiftVec f₂ (tiLambda2Opt γ τ₁ τ₂ a b ξ₃ f₁ h₁ f₂ h₂))
          (shiftVec h₂ (-tiLambda2Opt γ τ₁ τ₂ a b ξ₃ f₁ h₁ f₂ h₂))) := by
  rw [← tiBarycenterDualObj_eq_barycenterDualObj_shiftVec_tiLambdaOpt
    hγ hτ₁ hτ₂ ha hb hξ₃ Ξ₁ Ξ₂ f₁ h₁ f₂ h₂]
  exact ⟨fun hmax f₁' h₁' f₂' h₂' ↦ (barycenterDualObj_le_tiBarycenterDualObj
    hγ hτ₁ hτ₂ ha hb hξ₃ Ξ₁ Ξ₂ f₁' h₁' f₂' h₂').trans (hmax f₁' h₁' f₂' h₂'),
    fun hmax f₁' h₁' f₂' h₂' ↦ (tiBarycenterDualObj_eq_barycenterDualObj_shiftVec_tiLambdaOpt
      hγ hτ₁ hτ₂ ha hb hξ₃ Ξ₁ Ξ₂ f₁' h₁' f₂' h₂').trans_le (hmax _ _ _ _)⟩

private lemma fin2_standing_instance :
    let a : Fin 2 → ℝ := fun i ↦ if i = 0 then (1 : ℝ) / 3 else (2 : ℝ) / 3
    let b : Fin 2 → ℝ := fun j ↦ if j = 0 then (2 : ℝ) / 3 else (1 : ℝ) / 3
    let Ξ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ) / 2
    let ξ₃ : Fin 1 → ℝ := fun _ ↦ 1
    IsPosSimplexVec a ∧ IsPosSimplexVec b ∧ a ≠ b ∧ IsPosSimplexVec ξ₃ ∧ IsPosMat Ξ := by
  refine ⟨isPosSimplexVec_iff.mpr ⟨isPosVec_iff.mpr fun i ↦ by fin_cases i <;> norm_num,
      by simp [Fin.sum_univ_two]; norm_num⟩,
    isPosSimplexVec_iff.mpr ⟨isPosVec_iff.mpr fun j ↦ by fin_cases j <;> norm_num,
      by simp [Fin.sum_univ_two]; norm_num⟩,
    fun heq ↦ by have h0 := congr_fun heq 0; norm_num at h0,
    isPosSimplexVec_iff.mpr ⟨isPosVec_iff.mpr fun _ ↦ by norm_num, by simp⟩,
    isPosMat_iff.mpr fun _ _ ↦ by norm_num⟩

/-- Standing-hypothesis non-vacuity witness on `Fin 2 × Fin 1`: `γ, τ₁, τ₂ > 0`, `a ≠ b ∈ Δ₂⁺`,
`ξ₃ ∈ Δ₁⁺`, `Ξ₁, Ξ₂ > 0`, with `barycenterDualObj < tiBarycenterDualObj` and `IsGreatest`
attained at `(tiLambda1Opt, tiLambda2Opt)`. -/
theorem exists_tiDual_standing_witness :
    ∃ (γ τ₁ τ₂ : ℝ) (a b : Fin 2 → ℝ) (Ξ₁ Ξ₂ : Matrix (Fin 2) (Fin 1) ℝ) (ξ₃ : Fin 1 → ℝ)
      (f₁ f₂ : Fin 2 → ℝ) (h₁ h₂ : Fin 1 → ℝ),
      0 < γ ∧ 0 < τ₁ ∧ 0 < τ₂ ∧ IsPosSimplexVec a ∧ IsPosSimplexVec b ∧ a ≠ b ∧
      IsPosSimplexVec ξ₃ ∧ IsPosMat Ξ₁ ∧ IsPosMat Ξ₂ ∧
      barycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁ h₁ f₂ h₂ <
        tiBarycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁ h₁ f₂ h₂ ∧
      IsGreatest (Set.range fun p : ℝ × ℝ ↦
          translatedDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁ h₁ f₂ h₂ p.1 p.2)
        (tiBarycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁ h₁ f₂ h₂) := by
  let a : Fin 2 → ℝ := fun i ↦ if i = 0 then (1 : ℝ) / 3 else (2 : ℝ) / 3
  let b : Fin 2 → ℝ := fun j ↦ if j = 0 then (2 : ℝ) / 3 else (1 : ℝ) / 3
  let Ξ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ) / 2
  let ξ₃ : Fin 1 → ℝ := fun _ ↦ 1
  let f₁ : Fin 2 → ℝ := fun _ ↦ 1; let f₂ : Fin 2 → ℝ := fun _ ↦ 0; let h : Fin 1 → ℝ := fun _ ↦ 0
  obtain ⟨ha, hb, hab, hξ₃, hΞ⟩ := fin2_standing_instance
  refine ⟨1, 1, 1, a, b, Ξ, Ξ, ξ₃, f₁, f₂, h, h, zero_lt_one, zero_lt_one, zero_lt_one,
    ha, hb, hab, hξ₃, hΞ, hΞ, ?_, ?_⟩
  · refine lt_of_le_of_ne (barycenterDualObj_le_tiBarycenterDualObj zero_lt_one zero_lt_one
      zero_lt_one ha.isPosVec hb.isPosVec hξ₃.isPosVec Ξ Ξ f₁ h f₂ h) fun heq ↦ ?_
    have ⟨hs1, hs2⟩ := (barycenterDualObj_eq_tiBarycenterDualObj_iff zero_lt_one zero_lt_one
      zero_lt_one ha.isPosVec hb.isPosVec hξ₃.isPosVec Ξ Ξ f₁ h f₂ h).mp heq
    have hsys := (tiLambda_linear_system zero_lt_one zero_lt_one zero_lt_one
      (tiC1 1 1 a ξ₃ f₁ h h) (tiC2 1 1 b ξ₃ f₂ h h)
      (tiLambda1Opt 1 1 1 a b ξ₃ f₁ h f₂ h) (tiLambda2Opt 1 1 1 a b ξ₃ f₁ h f₂ h)).mpr
      ⟨tiLambda1Opt_def .., tiLambda2Opt_def ..⟩
    rw [hs1, hs2] at hsys
    have hc1_zero : tiC1 1 1 a ξ₃ f₁ h h = 0 := by linarith [hsys.1]
    have hnum : (fun i : Fin 2 ↦ Real.exp (-f₁ i / 1)) ⬝ᵥ a = Real.exp (-1) := by
      simp [dotProduct, f₁, a]; ring
    have hden : (fun l : Fin 1 ↦ Real.exp (-1 * (h l + h l))) ⬝ᵥ ξ₃ = 1 := by
      simp [dotProduct, h, ξ₃]
    rw [tiC1_def, hnum, hden, div_one, Real.log_exp] at hc1_zero
    norm_num at hc1_zero
  · rw [tiBarycenterDualObj_eq_translatedDualObj_tiLambdaOpt zero_lt_one zero_lt_one zero_lt_one
      ha.isPosVec hb.isPosVec hξ₃.isPosVec Ξ Ξ f₁ h f₂ h]
    exact isGreatest_translatedDualObj zero_lt_one zero_lt_one zero_lt_one
      ha.isPosVec hb.isPosVec hξ₃.isPosVec Ξ Ξ f₁ h f₂ h

end DualEquivalence

/-! ### 3. Source Erratum Counterexample for the `c₂` Formula Typo -/

section SourceErratum

/-- Concrete `Fin 2` counterexample showing that substituting `a` for `b` in the numerator of `c₂`
yields a strictly suboptimal pair `(s₁, s₂)` for `translatedDualObj`. -/
theorem exists_counterexample_tiC2_with_a_instead_of_b :
    ∃ (γ τ₁ τ₂ : ℝ) (a b : Fin 2 → ℝ) (Ξ₁ Ξ₂ : Matrix (Fin 2) (Fin 1) ℝ) (ξ₃ : Fin 1 → ℝ)
      (f₁ f₂ : Fin 2 → ℝ) (h₁ h₂ : Fin 1 → ℝ),
      0 < γ ∧ 0 < τ₁ ∧ 0 < τ₂ ∧ IsPosSimplexVec a ∧ IsPosSimplexVec b ∧ IsPosSimplexVec ξ₃ ∧
      IsPosMat Ξ₁ ∧ IsPosMat Ξ₂ ∧
      let c₁ := tiC1 γ τ₁ a ξ₃ f₁ h₁ h₂
      let c₂Typo := tiC1 γ τ₂ a ξ₃ f₂ h₁ h₂
      let s₁Typo := tiLambda1 γ τ₁ τ₂ c₁ c₂Typo
      let s₂Typo := tiLambda2 γ τ₁ τ₂ c₁ c₂Typo
      translatedDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁ h₁ f₂ h₂ s₁Typo s₂Typo <
        translatedDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁ h₁ f₂ h₂
          (tiLambda1Opt γ τ₁ τ₂ a b ξ₃ f₁ h₁ f₂ h₂)
          (tiLambda2Opt γ τ₁ τ₂ a b ξ₃ f₁ h₁ f₂ h₂) := by
  let a : Fin 2 → ℝ := fun i ↦ if i = 0 then (1 : ℝ) / 3 else (2 : ℝ) / 3
  let b : Fin 2 → ℝ := fun j ↦ if j = 0 then (2 : ℝ) / 3 else (1 : ℝ) / 3
  let Ξ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ) / 2
  let ξ₃ : Fin 1 → ℝ := fun _ ↦ 1
  let f₁ : Fin 2 → ℝ := fun _ ↦ 0; let h : Fin 1 → ℝ := fun _ ↦ 0
  let f₂ : Fin 2 → ℝ := fun j ↦ if j = 0 then 0 else -Real.log 2
  obtain ⟨ha, hb, -, hξ₃, hΞ⟩ := fin2_standing_instance
  refine ⟨1, 1, 1, a, b, Ξ, Ξ, ξ₃, f₁, f₂, h, h, zero_lt_one, zero_lt_one, zero_lt_one,
    ha, hb, hξ₃, hΞ, hΞ, ?_⟩
  dsimp only
  set c₁ := tiC1 1 1 a ξ₃ f₁ h h; set c₂Typo := tiC1 1 1 a ξ₃ f₂ h h
  set c₂True := tiC2 1 1 b ξ₃ f₂ h h
  set s₁Typo := tiLambda1 1 1 1 c₁ c₂Typo; set s₂Typo := tiLambda2 1 1 1 c₁ c₂Typo
  refine lt_of_le_of_ne (translatedDualObj_le_tiLambdaOpt zero_lt_one zero_lt_one zero_lt_one
    ha.isPosVec hb.isPosVec hξ₃.isPosVec Ξ Ξ f₁ h f₂ h s₁Typo s₂Typo) fun heq ↦ ?_
  have ⟨hs1, hs2⟩ := (translatedDualObj_eq_tiLambdaOpt_iff zero_lt_one zero_lt_one zero_lt_one
    ha.isPosVec hb.isPosVec hξ₃.isPosVec Ξ Ξ f₁ h f₂ h s₁Typo s₂Typo).mp heq
  have hsys_typo :=
    (tiLambda_linear_system zero_lt_one zero_lt_one zero_lt_one c₁ c₂Typo s₁Typo s₂Typo).mpr
      ⟨rfl, rfl⟩
  have hsys_true := (tiLambda_linear_system zero_lt_one zero_lt_one zero_lt_one c₁ c₂True
    (tiLambda1Opt 1 1 1 a b ξ₃ f₁ h f₂ h) (tiLambda2Opt 1 1 1 a b ξ₃ f₁ h f₂ h)).mpr
    ⟨tiLambda1Opt_def .., tiLambda2Opt_def ..⟩
  have hc2_eq : c₂Typo = c₂True := by
    have h2 := hsys_typo.2; rw [hs1, hs2] at h2; linarith [hsys_true.2]
  have hden : (fun l : Fin 1 ↦ Real.exp (-1 * (h l + h l))) ⬝ᵥ ξ₃ = 1 := by
    simp [dotProduct, h, ξ₃]
  have hnum_a : (fun j : Fin 2 ↦ Real.exp (-f₂ j / 1)) ⬝ᵥ a = (5 : ℝ) / 3 := by
    simp [dotProduct, Fin.sum_univ_two, f₂, a, Real.exp_log (by norm_num : (0 : ℝ) < 2)]; norm_num
  have hnum_b : (fun j : Fin 2 ↦ Real.exp (-f₂ j / 1)) ⬝ᵥ b = (4 : ℝ) / 3 := by
    simp [dotProduct, Fin.sum_univ_two, f₂, b, Real.exp_log (by norm_num : (0 : ℝ) < 2)]; norm_num
  have hc2_log : Real.log ((5 : ℝ) / 3) = Real.log ((4 : ℝ) / 3) := by
    rw [← div_one ((5 : ℝ) / 3), ← hden, ← hnum_a, ← tiC1_def,
      show tiC1 1 1 a ξ₃ f₂ h h = c₂Typo from rfl, hc2_eq,
      show c₂True = tiC2 1 1 b ξ₃ f₂ h h from rfl, tiC2_def, hnum_b, hden, div_one]
  have hexp_eq := congr_arg Real.exp hc2_log
  rw [Real.exp_log (by norm_num), Real.exp_log (by norm_num)] at hexp_eq
  norm_num at hexp_eq

end SourceErratum

end Papers.arxiv_2305_19727

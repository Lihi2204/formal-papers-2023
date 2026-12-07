module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Meljanac, S. Mignemi, "Realizations of
   the Yang-Poisson model on canonical phase space", arXiv:2307.09828 (v2),
   https://arxiv.org/abs/2307.09828. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_09828.RadialAnsatz

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Symmetric and One-Parameter Asymmetric Phase-Space Realizations

Formalization of the exact Born-symmetric and one-parameter asymmetric canonical phase-space
realizations of the classical Yang-Poisson model in `n`-dimensional Minkowski spacetime
(`(-1, 1, ..., 1)`) with parameters `α, β : ℝ`, Born duality symmetries, the universal
square-root Casimir formula `h = √(1 - α² xHat² - β² pHat² - (α² β² / 2) M²)`, and explicit 4D
non-degeneracy witnesses.

## Main declarations

- `symPhi`, `symF`, `symG`, `xHatSym`, `pHatSym`, `hSym`, `symmetricDomain`, `xHatSymSmooth`,
  `pHatSymSmooth`, `hSymSmooth`, `isYangPoissonRealization_symmetric`: Born-symmetric exact
  realization of the Yang-Poisson algebra.
- `bornSwap`, `bornExchange`, `canonicalBracketAt_bornSwap`, `canonicalBracketAt_bornExchange`,
  `isYangPoissonRealization_symmetric_bornDuality`: canonical Born duality transformation
  `(x, p) ↦ (-p, x)` and coordinate exchange `(x, p) ↦ (p, x)` under `α ↔ β`.
- `familyPsi`, `familyPhi`, `familyPhi_nonneg`, `xHatFamily`, `pHatFamily`, `hFamily`,
  `familyDomain`, `xHatFamilySmooth`, `pHatFamilySmooth`, `hFamilySmooth`,
  `isYangPoissonRealization_family`, `symmetricDomain_eq_familyDomain_half`, `hFamily_eq_sym`:
  one-parameter asymmetric family parametrized by `c₁ + c₂ = 1`.
- `hFamily_eq_sqrt_casimir`, `yangPoissonCasimir_family_eq_one`, `witness4D`,
  `witness4D_mem_familyDomain`, `witness4D_nondegenerate`: universal square-root Casimir identity
  and 4D non-degeneracy witnesses.

## Source correspondence

From `main.tex` (Section 2, eqs. (12)-(20)):
- Born-symmetric realization (eqs. (12)-(13)): `symPhi`, `symF`, `symG`,
  `isYangPoissonRealization_symmetric`, `isYangPoissonRealization_symmetric_bornDuality`.
- One-parameter asymmetric family (eqs. (14)-(19)): `familyPsi`, `familyPhi`,
  `isYangPoissonRealization_family`.
- Universal Casimir formula for `h` (eq. (20)): `hFamily_eq_sqrt_casimir` and
  `yangPoissonCasimir_family_eq_one`.
-/

@[expose] public section

open scoped BigOperators Manifold ContDiff Topology

namespace Papers.arxiv_2307_09828

/-! ### 1. Symmetric Solution and Born Duality -/

section SymmetricRealization

/-- Symmetric radial auxiliary function `φ(z) = √(1 + z²) - 1`. -/
noncomputable def symPhi (z : ℝ) : ℝ := √(1 + z ^ 2) - 1

/-- Definitional unfolding of `symPhi`. -/
@[simp, grind =] theorem symPhi_def (z : ℝ) : symPhi z = √(1 + z ^ 2) - 1 := rfl

/-- Functional equation `φ(z)² + 2 φ(z) = z²` satisfied by `symPhi`. -/
theorem symPhi_mul_add (z : ℝ) : symPhi z * symPhi z + symPhi z + symPhi z = z ^ 2 := by
  rw [symPhi_def]
  have hsq : √(1 + z ^ 2) ^ 2 = 1 + z ^ 2 := Real.sq_sqrt (by positivity)
  linear_combination hsq

/-- Nonnegativity `0 ≤ symPhi z` for all `z : ℝ`. -/
theorem symPhi_nonneg (z : ℝ) : 0 ≤ symPhi z := by
  rw [symPhi_def, sub_nonneg]
  calc (1 : ℝ) = √1 := Real.sqrt_one.symm
    _ ≤ √(1 + z ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg z])

/-- Even parity `symPhi (-z) = symPhi z`. -/
theorem symPhi_neg (z : ℝ) : symPhi (-z) = symPhi z := by
  simp only [symPhi_def, neg_sq]

/-- Smoothness of `symPhi` on all of `ℝ`. -/
theorem contDiff_symPhi : ContDiff ℝ ∞ symPhi :=
  ((contDiff_const.add (contDiff_id.pow 2)).sqrt fun z ↦ by positivity).sub contDiff_const

/-- Symmetric radial position factor `f(v, z) = √(√(1 + z²) - β² v)`. -/
noncomputable def symF (β v z : ℝ) : ℝ := √(√(1 + z ^ 2) - β ^ 2 * v)

/-- Definitional unfolding of `symF`. -/
@[simp, grind =] theorem symF_def (β v z : ℝ) : symF β v z = √(√(1 + z ^ 2) - β ^ 2 * v) := rfl

/-- Symmetric radial momentum factor `g(u, z) = √(√(1 + z²) - α² u)`. -/
noncomputable def symG (α u z : ℝ) : ℝ := √(√(1 + z ^ 2) - α ^ 2 * u)

/-- Definitional unfolding of `symG`. -/
@[simp, grind =] theorem symG_def (α u z : ℝ) : symG α u z = √(√(1 + z ^ 2) - α ^ 2 * u) := rfl

/-- Identity `1 - β² v + symPhi z = √(1 + z²) - β² v`. -/
theorem one_sub_sq_add_symPhi (β v z : ℝ) :
    1 - β ^ 2 * v + symPhi z = √(1 + z ^ 2) - β ^ 2 * v := by
  rw [symPhi_def]
  ring

/-- Born-symmetric position generator `xHat_μ(x, p) = symF β p² z · x_μ`. -/
noncomputable def xHatSym (n : ℕ) (α β : ℝ) (μ : Fin n) (w : PhaseSpace n) : ℝ :=
  symF β (momSq n w) (ypZ n α β w) * w.1 μ

/-- Definitional unfolding of `xHatSym`. -/
@[simp, grind =] theorem xHatSym_def (n : ℕ) (α β : ℝ) (μ : Fin n) (w : PhaseSpace n) :
    xHatSym n α β μ w = symF β (momSq n w) (ypZ n α β w) * w.1 μ := rfl

/-- Born-symmetric momentum generator `pHat_μ(x, p) = symG α x² z · p_μ`. -/
noncomputable def pHatSym (n : ℕ) (α β : ℝ) (μ : Fin n) (w : PhaseSpace n) : ℝ :=
  symG α (posSq n w) (ypZ n α β w) * w.2 μ

/-- Definitional unfolding of `pHatSym`. -/
@[simp, grind =] theorem pHatSym_def (n : ℕ) (α β : ℝ) (μ : Fin n) (w : PhaseSpace n) :
    pHatSym n α β μ w = symG α (posSq n w) (ypZ n α β w) * w.2 μ := rfl

/-- Born-symmetric scalar generator `h(x, p) = symF β p² z · symG α x² z`. -/
noncomputable def hSym (n : ℕ) (α β : ℝ) (w : PhaseSpace n) : ℝ :=
  symF β (momSq n w) (ypZ n α β w) * symG α (posSq n w) (ypZ n α β w)

/-- Definitional unfolding of `hSym`. -/
@[simp, grind =] theorem hSym_def (n : ℕ) (α β : ℝ) (w : PhaseSpace n) :
    hSym n α β w = symF β (momSq n w) (ypZ n α β w) * symG α (posSq n w) (ypZ n α β w) := rfl

/-- Open positivity domain `symmetricDomain n α β` on which `√(1 + z²) - β² p² > 0` and
`√(1 + z²) - α² x² > 0`. -/
noncomputable def symmetricDomain (n : ℕ) (α β : ℝ) : TopologicalSpace.Opens (PhaseSpace n) where
  carrier := {w : PhaseSpace n |
    0 < √(1 + ypZ n α β w ^ 2) - β ^ 2 * momSq n w ∧
    0 < √(1 + ypZ n α β w ^ 2) - α ^ 2 * posSq n w}
  is_open' := by
    have hZ : Continuous (fun w : PhaseSpace n ↦ √(1 + ypZ n α β w ^ 2)) :=
      (continuous_const.add ((contDiff_ypZ n α β).continuous.pow 2)).sqrt
    exact (isOpen_lt continuous_const (hZ.sub (continuous_const.mul
      (contDiff_momSq n).continuous))).inter (isOpen_lt continuous_const
      (hZ.sub (continuous_const.mul (contDiff_posSq n).continuous)))

/-- Membership criterion for `symmetricDomain n α β`. -/
@[simp, grind =] theorem mem_symmetricDomain_iff (n : ℕ) (α β : ℝ) (w : PhaseSpace n) :
    w ∈ symmetricDomain n α β ↔ 0 < √(1 + ypZ n α β w ^ 2) - β ^ 2 * momSq n w ∧
      0 < √(1 + ypZ n α β w ^ 2) - α ^ 2 * posSq n w := Iff.rfl

/-- The origin `(0, 0) ∈ PhaseSpace n` belongs to `symmetricDomain n α β` for all `n, α, β`. -/
theorem zero_mem_symmetricDomain (n : ℕ) (α β : ℝ) :
    (0 : PhaseSpace n) ∈ symmetricDomain n α β := by simp [mem_symmetricDomain_iff]

/-- Smoothness of `w ↦ symF β (momSq n w) (ypZ n α β w)` on `symmetricDomain n α β`. -/
theorem contDiffOn_symF_comp (n : ℕ) (α β : ℝ) :
    ContDiffOn ℝ ∞ (fun w ↦ symF β (momSq n w) (ypZ n α β w)) (symmetricDomain n α β) := by
  have h : (fun w ↦ symF β (momSq n w) (ypZ n α β w)) =
      fun w ↦ √(1 - β ^ 2 * momSq n w + symPhi (ypZ n α β w)) := by
    ext w
    simp only [symF_def, one_sub_sq_add_symPhi]
  rw [h]
  exact contDiffOn_sqrt_mom α β (symmetricDomain n α β) symPhi
    (fun _ _ ↦ contDiff_symPhi.contDiffAt) (fun w hw ↦ by simpa [one_sub_sq_add_symPhi] using hw.1)

/-- Smoothness of `w ↦ symG α (posSq n w) (ypZ n α β w)` on `symmetricDomain n α β`. -/
theorem contDiffOn_symG_comp (n : ℕ) (α β : ℝ) :
    ContDiffOn ℝ ∞ (fun w ↦ symG α (posSq n w) (ypZ n α β w)) (symmetricDomain n α β) := by
  have h : (fun w ↦ symG α (posSq n w) (ypZ n α β w)) =
      fun w ↦ √(1 - α ^ 2 * posSq n w + symPhi (ypZ n α β w)) := by
    ext w
    simp only [symG_def, one_sub_sq_add_symPhi]
  rw [h]
  exact contDiffOn_sqrt_pos α β (symmetricDomain n α β) symPhi
    (fun _ _ ↦ contDiff_symPhi.contDiffAt) (fun w hw ↦ by simpa [one_sub_sq_add_symPhi] using hw.2)

/-- Smooth Born-symmetric position generator `xHatSym` on `↥(symmetricDomain n α β)`. -/
noncomputable def xHatSymSmooth (n : ℕ) (α β : ℝ) (μ : Fin n) :
    C^∞⟮𝓘(ℝ, PhaseSpace n), ↥(symmetricDomain n α β); ℝ⟯ :=
  smoothOnOpensMk (xHatSym n α β μ)
    (by exact (contDiffOn_symF_comp n α β).mul (contDiff_posCoord n μ).contDiffOn)

/-- Pointwise evaluation of `xHatSymSmooth`. -/
@[simp] theorem xHatSymSmooth_apply (n : ℕ) (α β : ℝ) (μ : Fin n)
    (w : ↥(symmetricDomain n α β)) : xHatSymSmooth n α β μ w = xHatSym n α β μ w.1 := rfl

/-- Smooth Born-symmetric momentum generator `pHatSym` on `↥(symmetricDomain n α β)`. -/
noncomputable def pHatSymSmooth (n : ℕ) (α β : ℝ) (μ : Fin n) :
    C^∞⟮𝓘(ℝ, PhaseSpace n), ↥(symmetricDomain n α β); ℝ⟯ :=
  smoothOnOpensMk (pHatSym n α β μ)
    (by exact (contDiffOn_symG_comp n α β).mul (contDiff_momCoord n μ).contDiffOn)

/-- Pointwise evaluation of `pHatSymSmooth`. -/
@[simp] theorem pHatSymSmooth_apply (n : ℕ) (α β : ℝ) (μ : Fin n)
    (w : ↥(symmetricDomain n α β)) : pHatSymSmooth n α β μ w = pHatSym n α β μ w.1 := rfl

/-- Smooth Born-symmetric scalar generator `hSym` on `↥(symmetricDomain n α β)`. -/
noncomputable def hSymSmooth (n : ℕ) (α β : ℝ) :
    C^∞⟮𝓘(ℝ, PhaseSpace n), ↥(symmetricDomain n α β); ℝ⟯ :=
  smoothOnOpensMk (hSym n α β)
    (by exact (contDiffOn_symF_comp n α β).mul (contDiffOn_symG_comp n α β))

/-- Pointwise evaluation of `hSymSmooth`. -/
@[simp] theorem hSymSmooth_apply (n : ℕ) (α β : ℝ) (w : ↥(symmetricDomain n α β)) :
    hSymSmooth n α β w = hSym n α β w.1 := rfl

/-- **Exact Born-symmetric phase-space realization**: on the smooth algebra
`C^∞⟮𝓘(ℝ, PhaseSpace n), ↥(symmetricDomain n α β); ℝ⟯` equipped with `canonicalPoissonBracket`,
the generators `(phaseLorentzGenSmooth, xHatSymSmooth, pHatSymSmooth, hSymSmooth)` satisfy all
Yang-Poisson bracket relations. -/
theorem isYangPoissonRealization_symmetric (n : ℕ) (α β : ℝ) :
    IsYangPoissonRealization (canonicalPoissonBracket n (symmetricDomain n α β)) n α β
      (phaseLorentzGenSmooth n (symmetricDomain n α β))
      (xHatSymSmooth n α β) (pHatSymSmooth n α β) (hSymSmooth n α β) :=
  isYangPoissonRealization_congr
    (isYangPoissonRealization_of_pdeSolution α β (symmetricDomain n α β) symPhi symPhi
      (fun _ _ ↦ contDiff_symPhi.contDiffAt) (fun _ _ ↦ contDiff_symPhi.contDiffAt)
      (fun w hw ↦ by
        rw [one_sub_sq_add_symPhi]
        exact hw.1)
      (fun w hw ↦ by
        rw [one_sub_sq_add_symPhi]
        exact hw.2)
      (fun w _ ↦ symPhi_mul_add (ypZ n α β w)))
    rfl
    (funext fun μ ↦ smoothOnOpensMk_congr fun w _ ↦ by
      simp only [xHatAnsatz_def, xHatSym_def, symF_def, one_sub_sq_add_symPhi])
    (funext fun μ ↦ smoothOnOpensMk_congr fun w _ ↦ by
      simp only [pHatAnsatz_def, pHatSym_def, symG_def, one_sub_sq_add_symPhi])
    (smoothOnOpensMk_congr fun w _ ↦ by
      simp only [hSym_def, symF_def, symG_def, one_sub_sq_add_symPhi])

/-- Canonical Born duality transformation `(x, p) ↦ (-p, x)` on `PhaseSpace n`. -/
def bornSwap (n : ℕ) (w : PhaseSpace n) : PhaseSpace n := (-w.2, w.1)

/-- Definitional unfolding of `bornSwap`. -/
@[simp, grind =] theorem bornSwap_def (n : ℕ) (w : PhaseSpace n) :
    bornSwap n w = (-w.2, w.1) := rfl

/-- Double application of `bornSwap` acts as `-id` on `PhaseSpace n`. -/
@[simp] theorem bornSwap_bornSwap (n : ℕ) (w : PhaseSpace n) :
    bornSwap n (bornSwap n w) = (-w.1, -w.2) := by
  ext i <;> simp [bornSwap_def]

/-- Phase-space coordinate exchange `(x, p) ↦ (p, x)` on `PhaseSpace n`. -/
def bornExchange (n : ℕ) (w : PhaseSpace n) : PhaseSpace n := (w.2, w.1)

/-- Definitional unfolding of `bornExchange`. -/
@[simp, grind =] theorem bornExchange_def (n : ℕ) (w : PhaseSpace n) :
    bornExchange n w = (w.2, w.1) := rfl

/-- `bornExchange` is an involution on `PhaseSpace n`. -/
theorem bornExchange_bornExchange (n : ℕ) (w : PhaseSpace n) :
    bornExchange n (bornExchange n w) = w := by
  ext i <;> simp [bornExchange_def]

/-- Action of `bornSwap` on `posSq`: `x²(-p, x) = p²(x, p)`. -/
theorem posSq_bornSwap (n : ℕ) (w : PhaseSpace n) :
    posSq n (bornSwap n w) = momSq n w := by simp [bornSwap, posSq_apply, momSq_apply]

/-- Action of `bornSwap` on `momSq`: `p²(-p, x) = x²(x, p)`. -/
theorem momSq_bornSwap (n : ℕ) (w : PhaseSpace n) :
    momSq n (bornSwap n w) = posSq n w := by simp [bornSwap, posSq_apply, momSq_apply]

/-- Action of `bornSwap` with `α ↔ β` on `ypZ`: `z_{β, α}(-p, x) = -z_{α, β}(x, p)`. -/
theorem ypZ_bornSwap (n : ℕ) (α β : ℝ) (w : PhaseSpace n) :
    ypZ n β α (bornSwap n w) = -ypZ n α β w := by
  simp only [bornSwap, ypZ_def, posMomInner_apply, Pi.neg_apply]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  ring

/-- Action of `bornExchange` on `posSq`: `x²(p, x) = p²(x, p)`. -/
theorem posSq_bornExchange (n : ℕ) (w : PhaseSpace n) :
    posSq n (bornExchange n w) = momSq n w := rfl

/-- Action of `bornExchange` on `momSq`: `p²(p, x) = x²(x, p)`. -/
theorem momSq_bornExchange (n : ℕ) (w : PhaseSpace n) :
    momSq n (bornExchange n w) = posSq n w := rfl

/-- Invariance of `ypZ` under `bornExchange` and `α ↔ β`: `z_{β, α}(p, x) = z_{α, β}(x, p)`. -/
theorem ypZ_bornExchange (n : ℕ) (α β : ℝ) (w : PhaseSpace n) :
    ypZ n β α (bornExchange n w) = ypZ n α β w := by
  simp only [bornExchange, ypZ_def, posMomInner_apply]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  ring

/-- Invariance of `symmetricDomain` under `(x, p) ↦ (-p, x)` and `α ↔ β`. -/
theorem mem_symmetricDomain_bornSwap (n : ℕ) (α β : ℝ) (w : PhaseSpace n) :
    bornSwap n w ∈ symmetricDomain n β α ↔ w ∈ symmetricDomain n α β := by
  simp only [mem_symmetricDomain_iff, momSq_bornSwap, posSq_bornSwap, ypZ_bornSwap, neg_sq]
  exact and_comm

/-- Invariance of `symmetricDomain` under `x ↔ p` and `α ↔ β`. -/
theorem mem_symmetricDomain_bornExchange (n : ℕ) (α β : ℝ) (w : PhaseSpace n) :
    bornExchange n w ∈ symmetricDomain n β α ↔ w ∈ symmetricDomain n α β := by
  simp only [mem_symmetricDomain_iff, momSq_bornExchange, posSq_bornExchange, ypZ_bornExchange]
  exact and_comm

/-- Under `(x, p) ↦ (-p, x)` and `α ↔ β`, `xHatSym` maps to `-pHatSym`. -/
theorem xHatSym_bornSwap (n : ℕ) (α β : ℝ) (μ : Fin n) (w : PhaseSpace n) :
    xHatSym n β α μ (bornSwap n w) = -pHatSym n α β μ w := by
  rw [xHatSym_def, pHatSym_def, symF_def, symG_def, momSq_bornSwap, ypZ_bornSwap, neg_sq]
  simp [bornSwap]

/-- Under `(x, p) ↦ (-p, x)` and `α ↔ β`, `pHatSym` maps to `xHatSym`. -/
theorem pHatSym_bornSwap (n : ℕ) (α β : ℝ) (μ : Fin n) (w : PhaseSpace n) :
    pHatSym n β α μ (bornSwap n w) = xHatSym n α β μ w := by
  rw [xHatSym_def, pHatSym_def, symF_def, symG_def, posSq_bornSwap, ypZ_bornSwap, neg_sq]
  rfl

/-- Under `(x, p) ↦ (-p, x)`, `phaseLorentzGen` is invariant. -/
theorem phaseLorentzGen_bornSwap (n : ℕ) (μ ν : Fin n) (w : PhaseSpace n) :
    phaseLorentzGen n μ ν (bornSwap n w) = phaseLorentzGen n μ ν w := by
  simp only [phaseLorentzGen_def, bornSwap, Pi.neg_apply]
  ring

/-- Under `(x, p) ↦ (-p, x)` and `α ↔ β`, `hSym` is invariant. -/
theorem hSym_bornSwap (n : ℕ) (α β : ℝ) (w : PhaseSpace n) :
    hSym n β α (bornSwap n w) = hSym n α β w := by
  simp only [hSym_def, symF_def, symG_def, momSq_bornSwap, posSq_bornSwap, ypZ_bornSwap, neg_sq]
  rw [mul_comm]

/-- Under `x ↔ p` and `α ↔ β`, `xHatSym` and `pHatSym` swap. -/
theorem xHatSym_bornExchange (n : ℕ) (α β : ℝ) (μ : Fin n) (w : PhaseSpace n) :
    xHatSym n β α μ (bornExchange n w) = pHatSym n α β μ w := by
  rw [xHatSym_def, pHatSym_def, symF_def, symG_def, momSq_bornExchange, ypZ_bornExchange]
  rfl

/-- Under `x ↔ p` and `α ↔ β`, `pHatSym` and `xHatSym` swap. -/
theorem pHatSym_bornExchange (n : ℕ) (α β : ℝ) (μ : Fin n) (w : PhaseSpace n) :
    pHatSym n β α μ (bornExchange n w) = xHatSym n α β μ w := by
  rw [xHatSym_def, pHatSym_def, symF_def, symG_def, posSq_bornExchange, ypZ_bornExchange]
  rfl

/-- Under `x ↔ p` and `α ↔ β`, `hSym` is invariant. -/
theorem hSym_bornExchange (n : ℕ) (α β : ℝ) (w : PhaseSpace n) :
    hSym n β α (bornExchange n w) = hSym n α β w := by
  simp only [hSym_def, symF_def, symG_def, momSq_bornExchange, posSq_bornExchange, ypZ_bornExchange]
  rw [mul_comm]

private noncomputable def bornSwapCLE (n : ℕ) : PhaseSpace n ≃L[ℝ] PhaseSpace n where
  toFun := bornSwap n
  invFun w := (w.2, -w.1)
  left_inv w := by ext i <;> simp [bornSwap]
  right_inv w := by ext i <;> simp [bornSwap]
  map_add' w₁ w₂ := by ext i <;> simp [bornSwap, add_comm]
  map_smul' c w := by ext i <;> simp [bornSwap]
  continuous_toFun := continuous_snd.neg.prodMk continuous_fst
  continuous_invFun := continuous_snd.prodMk continuous_fst.neg

/-- Canonical transformation property of `bornSwap`: `(x, p) ↦ (-p, x)` preserves the Minkowski
canonical Poisson bracket. -/
theorem canonicalBracketAt_bornSwap (n : ℕ) (F G : PhaseSpace n → ℝ) (w : PhaseSpace n) :
    canonicalBracketAt n (fun y ↦ F (bornSwap n y)) (fun y ↦ G (bornSwap n y)) w =
      canonicalBracketAt n F G (bornSwap n w) := by
  have hcomp : ∀ Φ : PhaseSpace n → ℝ, fderiv ℝ (fun y ↦ Φ (bornSwap n y)) w =
      (fderiv ℝ Φ (bornSwap n w)).comp (bornSwapCLE n).toContinuousLinearMap :=
    fun Φ ↦ (bornSwapCLE n).comp_right_fderiv
  have hbx : ∀ k : Fin n, (bornSwapCLE n).toContinuousLinearMap (Pi.single k 1, 0) =
      (0, Pi.single k 1) := fun _ ↦ Prod.ext neg_zero rfl
  have hbp : ∀ k : Fin n, (bornSwapCLE n).toContinuousLinearMap (0, Pi.single k 1) =
      -(Pi.single k 1, (0 : Fin n → ℝ)) := fun _ ↦ Prod.ext rfl neg_zero.symm
  simp only [canonicalBracketAt_def, hcomp, ContinuousLinearMap.comp_apply, hbx, hbp, map_neg]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private noncomputable def bornExchangeCLE (n : ℕ) : PhaseSpace n ≃L[ℝ] PhaseSpace n where
  toFun := bornExchange n
  invFun := bornExchange n
  left_inv := bornExchange_bornExchange n
  right_inv := bornExchange_bornExchange n
  map_add' w₁ w₂ := by ext i <;> simp [bornExchange_def]
  map_smul' c w := by ext i <;> simp [bornExchange_def]
  continuous_toFun := continuous_snd.prodMk continuous_fst
  continuous_invFun := continuous_snd.prodMk continuous_fst

/-- Anti-canonical transformation property of `bornExchange`: `(x, p) ↦ (p, x)` negates the
Minkowski canonical Poisson bracket. -/
theorem canonicalBracketAt_bornExchange (n : ℕ) (F G : PhaseSpace n → ℝ) (w : PhaseSpace n) :
    canonicalBracketAt n (fun y ↦ F (bornExchange n y)) (fun y ↦ G (bornExchange n y)) w =
      -canonicalBracketAt n F G (bornExchange n w) := by
  have hcomp : ∀ Φ : PhaseSpace n → ℝ, fderiv ℝ (fun y ↦ Φ (bornExchange n y)) w =
      (fderiv ℝ Φ (bornExchange n w)).comp (bornExchangeCLE n).toContinuousLinearMap :=
    fun Φ ↦ (bornExchangeCLE n).comp_right_fderiv
  have hbx : ∀ k : Fin n, (bornExchangeCLE n).toContinuousLinearMap (Pi.single k 1, 0) =
      (0, Pi.single k 1) := fun _ ↦ rfl
  have hbp : ∀ k : Fin n, (bornExchangeCLE n).toContinuousLinearMap (0, Pi.single k 1) =
      (Pi.single k 1, 0) := fun _ ↦ rfl
  simp only [canonicalBracketAt_def, hcomp, ContinuousLinearMap.comp_apply, hbx, hbp,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- **Algebraic Born duality for the symmetric realization**: `(phaseLorentzGenSmooth,
-pHatSymSmooth, xHatSymSmooth, hSymSmooth)` is a Yang-Poisson realization with swapped parameters
`(β, α)`. -/
theorem isYangPoissonRealization_symmetric_bornDuality (n : ℕ) (α β : ℝ) :
    IsYangPoissonRealization (canonicalPoissonBracket n (symmetricDomain n α β)) n β α
      (phaseLorentzGenSmooth n (symmetricDomain n α β))
      (-pHatSymSmooth n α β) (xHatSymSmooth n α β) (hSymSmooth n α β) :=
  (isYangPoissonRealization_symmetric n α β).bornDuality

end SymmetricRealization

/-! ### 2. General One-Parameter Asymmetric Family and Universal Casimir Formula -/

section AsymmetricFamily

/-- Auxiliary root `ψ(c₁, c₂, z) = (√(1 + 4 c₁ c₂ z²) - 1) / (2 c₁ c₂)` of the quadratic
equation `c₁ c₂ ψ² + ψ - z² = 0`. -/
noncomputable def familyPsi (c₁ c₂ z : ℝ) : ℝ := (√(1 + 4 * c₁ * c₂ * z ^ 2) - 1) / (2 * c₁ * c₂)

/-- Definitional unfolding of `familyPsi`. -/
theorem familyPsi_def (c₁ c₂ z : ℝ) :
    familyPsi c₁ c₂ z = (√(1 + 4 * c₁ * c₂ * z ^ 2) - 1) / (2 * c₁ * c₂) := rfl

/-- Quadratic identity `c₁ c₂ ψ² + ψ - z² = 0` for `familyPsi` whenever `c₁ * c₂ ≠ 0` and
`0 ≤ 1 + 4 * c₁ * c₂ * z ^ 2`. -/
theorem familyPsi_eq (c₁ c₂ z : ℝ) (hc : c₁ * c₂ ≠ 0) (hz : 0 ≤ 1 + 4 * c₁ * c₂ * z ^ 2) :
    c₁ * c₂ * familyPsi c₁ c₂ z ^ 2 + familyPsi c₁ c₂ z - z ^ 2 = 0 := by
  rw [familyPsi_def]
  set R := √(1 + 4 * c₁ * c₂ * z ^ 2)
  have hc₁ : c₁ ≠ 0 := left_ne_zero_of_mul hc
  have hc₂ : c₂ ≠ 0 := right_ne_zero_of_mul hc
  have hsq : R ^ 2 = 1 + 4 * c₁ * c₂ * z ^ 2 := Real.sq_sqrt hz
  field_simp [hc₁, hc₂]
  ring_nf
  rw [hsq]
  ring

/-- Rationalized one-parameter family auxiliary function
`φ(c, z) = 2 c z² / (√(1 + 4 c (1 - c) z²) + 1)`. -/
noncomputable def familyPhi (c z : ℝ) : ℝ := 2 * c * z ^ 2 / (√(1 + 4 * c * (1 - c) * z ^ 2) + 1)

/-- Definitional unfolding of `familyPhi`. -/
theorem familyPhi_def (c z : ℝ) :
    familyPhi c z = 2 * c * z ^ 2 / (√(1 + 4 * c * (1 - c) * z ^ 2) + 1) := rfl

private lemma familyPhi_denom_pos (c z : ℝ) : 0 < √(1 + 4 * c * (1 - c) * z ^ 2) + 1 := by
  linarith [Real.sqrt_nonneg (1 + 4 * c * (1 - c) * z ^ 2)]

/-- Nonnegativity `0 ≤ familyPhi c z` whenever `0 ≤ c`. -/
theorem familyPhi_nonneg {c z : ℝ} (hc : 0 ≤ c) : 0 ≤ familyPhi c z := by
  rw [familyPhi_def]
  exact div_nonneg (by positivity) (familyPhi_denom_pos c z).le

/-- Relation `familyPhi c₁ z = c₁ * familyPsi c₁ c₂ z` for `c₁ + c₂ = 1` and `c₁ ≠ 0, c₂ ≠ 0`. -/
theorem familyPhi_eq_mul_familyPsi_left {c₁ c₂ z : ℝ} (h12 : c₁ + c₂ = 1)
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hz : 0 ≤ 1 + 4 * c₁ * c₂ * z ^ 2) :
    familyPhi c₁ z = c₁ * familyPsi c₁ c₂ z := by
  rw [familyPhi_def, familyPsi_def, show 1 - c₁ = c₂ by linarith]
  set R := √(1 + 4 * c₁ * c₂ * z ^ 2)
  have hden1 : R + 1 ≠ 0 := by linarith [Real.sqrt_nonneg (1 + 4 * c₁ * c₂ * z ^ 2)]
  have hsq : R ^ 2 = 1 + 4 * c₁ * c₂ * z ^ 2 := Real.sq_sqrt hz
  field_simp [hden1, hc₁, hc₂]
  ring_nf
  rw [hsq]
  ring

/-- Relation `familyPhi c₂ z = c₂ * familyPsi c₁ c₂ z` for `c₁ + c₂ = 1` and `c₁ ≠ 0, c₂ ≠ 0`. -/
theorem familyPhi_eq_mul_familyPsi_right {c₁ c₂ z : ℝ} (h12 : c₁ + c₂ = 1)
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hz : 0 ≤ 1 + 4 * c₁ * c₂ * z ^ 2) :
    familyPhi c₂ z = c₂ * familyPsi c₁ c₂ z := by
  have hz' : 0 ≤ 1 + 4 * c₂ * c₁ * z ^ 2 := by
    convert hz using 2
    ring
  rw [familyPhi_eq_mul_familyPsi_left (by linarith) hc₂ hc₁ hz', familyPsi_def, familyPsi_def,
    show 4 * c₂ * c₁ = 4 * c₁ * c₂ by ring, show 2 * c₂ * c₁ = 2 * c₁ * c₂ by ring]

/-- Equivalent form `familyPhi c z = (√(1 + 4 c (1 - c) z²) - 1) / (2 (1 - c))` for `c ≠ 1`. -/
theorem familyPhi_eq_sub_div {c z : ℝ} (hc : c ≠ 1) (hz : 0 ≤ 1 + 4 * c * (1 - c) * z ^ 2) :
    familyPhi c z = (√(1 + 4 * c * (1 - c) * z ^ 2) - 1) / (2 * (1 - c)) := by
  rw [familyPhi_def]
  set R := √(1 + 4 * c * (1 - c) * z ^ 2)
  have hden1 : R + 1 ≠ 0 := (familyPhi_denom_pos c z).ne'
  have hden2 : 1 - c ≠ 0 := sub_ne_zero.mpr hc.symm
  have hsq : R ^ 2 = 1 + 4 * c * (1 - c) * z ^ 2 := Real.sq_sqrt hz
  field_simp [hden1, hden2]
  ring_nf
  rw [hsq]
  ring

/-- Exact functional equation `φ₁(z) φ₂(z) + φ₁(z) + φ₂(z) = z²` for `familyPhi c₁ z` and
`familyPhi c₂ z` for ALL `c₁ + c₂ = 1` (including the endpoint cases `c₁ = 0` and `c₁ = 1`). -/
theorem familyPhi_mul_add {c₁ c₂ z : ℝ} (h12 : c₁ + c₂ = 1) (hz : 0 ≤ 1 + 4 * c₁ * c₂ * z ^ 2) :
    familyPhi c₁ z * familyPhi c₂ z + familyPhi c₁ z + familyPhi c₂ z = z ^ 2 := by
  have hc₂ : c₂ = 1 - c₁ := by linarith
  subst hc₂
  have hrad : 1 + 4 * (1 - c₁) * (1 - (1 - c₁)) * z ^ 2 = 1 + 4 * c₁ * (1 - c₁) * z ^ 2 := by ring
  rw [familyPhi_def, familyPhi_def, hrad]
  have hden : √(1 + 4 * c₁ * (1 - c₁) * z ^ 2) + 1 ≠ 0 := (familyPhi_denom_pos c₁ z).ne'
  have hsq : √(1 + 4 * c₁ * (1 - c₁) * z ^ 2) ^ 2 = 1 + 4 * c₁ * (1 - c₁) * z ^ 2 :=
    Real.sq_sqrt hz
  generalize √(1 + 4 * c₁ * (1 - c₁) * z ^ 2) = R at hden hsq ⊢
  field_simp [hden]
  linear_combination -z ^ 2 * hsq

/-- Reduction of `familyPhi` at `c = 1 / 2` to the symmetric function `symPhi z`. -/
theorem familyPhi_half (z : ℝ) : familyPhi (1 / 2) z = symPhi z := by
  rw [familyPhi_def, symPhi_def,
    show 1 + 4 * (1 / 2 : ℝ) * (1 - 1 / 2) * z ^ 2 = 1 + z ^ 2 by ring]
  set R := √(1 + z ^ 2)
  have hden : R + 1 ≠ 0 := by linarith [Real.sqrt_nonneg (1 + z ^ 2)]
  have hsq : R ^ 2 = 1 + z ^ 2 := Real.sq_sqrt (by positivity)
  field_simp [hden]
  ring_nf
  rw [hsq]
  ring

/-- Boundary value `familyPhi 0 z = 0`. -/
@[simp] theorem familyPhi_zero (z : ℝ) : familyPhi 0 z = 0 := by simp [familyPhi_def]

/-- Boundary value `familyPhi 1 z = z²`. -/
@[simp] theorem familyPhi_one (z : ℝ) : familyPhi 1 z = z ^ 2 := by
  simp [familyPhi_def]
  ring

/-- Value `familyPhi c 0 = 0` at `z = 0`. -/
@[simp] theorem familyPhi_zero_right (c : ℝ) : familyPhi c 0 = 0 := by simp [familyPhi_def]

/-- Smoothness of `familyPhi c` at any `z : ℝ` where `1 + 4 c (1 - c) z² > 0`. -/
theorem contDiffAt_familyPhi {c z : ℝ} (hz : 0 < 1 + 4 * c * (1 - c) * z ^ 2) :
    ContDiffAt ℝ ∞ (familyPhi c) z := by
  have hnum : ContDiffAt ℝ ∞ (fun y : ℝ ↦ 2 * c * y ^ 2) z :=
    contDiffAt_const.mul (contDiffAt_id.pow 2)
  have hden : ContDiffAt ℝ ∞ (fun y : ℝ ↦ √(1 + 4 * c * (1 - c) * y ^ 2) + 1) z :=
    ((contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_id.pow 2))).sqrt hz.ne').add
      contDiffAt_const
  exact hnum.div hden (familyPhi_denom_pos c z).ne'

/-- One-parameter asymmetric position generator
`xHat_μ(c₁) = √(1 - β² p² + familyPhi c₁ z) x_μ`. -/
noncomputable def xHatFamily (n : ℕ) (α β c₁ : ℝ) (μ : Fin n) (w : PhaseSpace n) : ℝ :=
  √(1 - β ^ 2 * momSq n w + familyPhi c₁ (ypZ n α β w)) * w.1 μ

/-- Definitional unfolding of `xHatFamily`. -/
@[simp, grind =] theorem xHatFamily_def (n : ℕ) (α β c₁ : ℝ) (μ : Fin n) (w : PhaseSpace n) :
    xHatFamily n α β c₁ μ w = √(1 - β ^ 2 * momSq n w + familyPhi c₁ (ypZ n α β w)) * w.1 μ := rfl

/-- One-parameter asymmetric momentum generator
`pHat_μ(c₂) = √(1 - α² x² + familyPhi c₂ z) p_μ`. -/
noncomputable def pHatFamily (n : ℕ) (α β c₂ : ℝ) (μ : Fin n) (w : PhaseSpace n) : ℝ :=
  √(1 - α ^ 2 * posSq n w + familyPhi c₂ (ypZ n α β w)) * w.2 μ

/-- Definitional unfolding of `pHatFamily`. -/
@[simp, grind =] theorem pHatFamily_def (n : ℕ) (α β c₂ : ℝ) (μ : Fin n) (w : PhaseSpace n) :
    pHatFamily n α β c₂ μ w = √(1 - α ^ 2 * posSq n w + familyPhi c₂ (ypZ n α β w)) * w.2 μ := rfl

/-- One-parameter asymmetric scalar generator
`h(c₁) = √((1 - β² p² + familyPhi c₁ z) (1 - α² x² + familyPhi (1 - c₁) z))`. -/
noncomputable def hFamily (n : ℕ) (α β c₁ : ℝ) (w : PhaseSpace n) : ℝ :=
  √((1 - β ^ 2 * momSq n w + familyPhi c₁ (ypZ n α β w)) *
    (1 - α ^ 2 * posSq n w + familyPhi (1 - c₁) (ypZ n α β w)))

/-- Definitional unfolding of `hFamily`. -/
@[simp, grind =] theorem hFamily_def (n : ℕ) (α β c₁ : ℝ) (w : PhaseSpace n) :
    hFamily n α β c₁ w =
      √((1 - β ^ 2 * momSq n w + familyPhi c₁ (ypZ n α β w)) *
        (1 - α ^ 2 * posSq n w + familyPhi (1 - c₁) (ypZ n α β w))) := rfl

/-- Open positivity domain `familyDomain n α β c₁` on which `1 + 4 c₁ (1 - c₁) z² > 0`,
`1 - β² p² + familyPhi c₁ z > 0`, and `1 - α² x² + familyPhi (1 - c₁) z > 0`. -/
noncomputable def familyDomain (n : ℕ) (α β c₁ : ℝ) : TopologicalSpace.Opens (PhaseSpace n) where
  carrier := {w : PhaseSpace n |
    0 < 1 + 4 * c₁ * (1 - c₁) * ypZ n α β w ^ 2 ∧
    0 < 1 - β ^ 2 * momSq n w + familyPhi c₁ (ypZ n α β w) ∧
    0 < 1 - α ^ 2 * posSq n w + familyPhi (1 - c₁) (ypZ n α β w)}
  is_open' := by
    have hZ : Continuous (ypZ n α β) := (contDiff_ypZ n α β).continuous
    have hPhi : ∀ c : ℝ, Continuous (familyPhi c) := fun c ↦
      (continuous_const.mul (continuous_pow 2)).div
        (((continuous_const.add (continuous_const.mul (continuous_pow 2))).sqrt).add
          continuous_const) fun y ↦ (familyPhi_denom_pos c y).ne'
    exact (isOpen_lt continuous_const (continuous_const.add
      (continuous_const.mul (hZ.pow 2)))).inter ((isOpen_lt continuous_const
      ((continuous_const.sub (continuous_const.mul (contDiff_momSq n).continuous)).add
        ((hPhi c₁).comp hZ))).inter (isOpen_lt continuous_const
      ((continuous_const.sub (continuous_const.mul (contDiff_posSq n).continuous)).add
        ((hPhi (1 - c₁)).comp hZ))))

/-- Membership criterion for `familyDomain n α β c₁`. -/
@[simp, grind =] theorem mem_familyDomain_iff (n : ℕ) (α β c₁ : ℝ) (w : PhaseSpace n) :
    w ∈ familyDomain n α β c₁ ↔ 0 < 1 + 4 * c₁ * (1 - c₁) * ypZ n α β w ^ 2 ∧
      0 < 1 - β ^ 2 * momSq n w + familyPhi c₁ (ypZ n α β w) ∧
      0 < 1 - α ^ 2 * posSq n w + familyPhi (1 - c₁) (ypZ n α β w) := Iff.rfl

/-- The origin `(0, 0) ∈ PhaseSpace n` belongs to `familyDomain n α β c₁` for all `n, α, β, c₁`. -/
theorem zero_mem_familyDomain (n : ℕ) (α β c₁ : ℝ) :
    (0 : PhaseSpace n) ∈ familyDomain n α β c₁ := by simp [mem_familyDomain_iff]

/-- Factorization `hFamily n α β c₁ w = √(...) * √(...)` on `familyDomain n α β c₁`. -/
theorem hFamily_eq_mul {n : ℕ} {α β c₁ : ℝ} {w : PhaseSpace n} (hw : w ∈ familyDomain n α β c₁) :
    hFamily n α β c₁ w = √(1 - β ^ 2 * momSq n w + familyPhi c₁ (ypZ n α β w)) *
      √(1 - α ^ 2 * posSq n w + familyPhi (1 - c₁) (ypZ n α β w)) := by
  rw [hFamily_def]
  exact Real.sqrt_mul hw.2.1.le _

/-- Smoothness of `w ↦ √(1 - β² p² + familyPhi c₁ z)` on `familyDomain n α β c₁`. -/
theorem contDiffOn_familyF_comp (n : ℕ) (α β c₁ : ℝ) :
    ContDiffOn ℝ ∞ (fun w ↦ √(1 - β ^ 2 * momSq n w + familyPhi c₁ (ypZ n α β w)))
      (familyDomain n α β c₁) :=
  contDiffOn_sqrt_mom α β (familyDomain n α β c₁) (familyPhi c₁)
    (fun _ hw ↦ contDiffAt_familyPhi hw.1) (fun _ hw ↦ hw.2.1)

/-- Smoothness of `w ↦ √(1 - α² x² + familyPhi (1 - c₁) z)` on `familyDomain n α β c₁`. -/
theorem contDiffOn_familyG_comp (n : ℕ) (α β c₁ : ℝ) :
    ContDiffOn ℝ ∞ (fun w ↦ √(1 - α ^ 2 * posSq n w + familyPhi (1 - c₁) (ypZ n α β w)))
      (familyDomain n α β c₁) :=
  contDiffOn_sqrt_pos α β (familyDomain n α β c₁) (familyPhi (1 - c₁))
    (fun _ hw ↦ contDiffAt_familyPhi (by convert hw.1 using 2; ring)) (fun _ hw ↦ hw.2.2)

/-- Smoothness of `hFamily n α β c₁` on `familyDomain n α β c₁`. -/
theorem contDiffOn_hFamily (n : ℕ) (α β c₁ : ℝ) :
    ContDiffOn ℝ ∞ (hFamily n α β c₁) (familyDomain n α β c₁) := by
  rw [(familyDomain n α β c₁).isOpen.contDiffOn_iff]
  intro w hw
  have h1 : 0 < 1 + 4 * (1 - c₁) * (1 - (1 - c₁)) * ypZ n α β w ^ 2 := by
    convert hw.1 using 2
    ring
  have hrad1 : ContDiffAt ℝ ∞
      (fun w' ↦ 1 - β ^ 2 * momSq n w' + familyPhi c₁ (ypZ n α β w')) w :=
    (contDiffAt_const.sub (contDiffAt_const.mul (contDiff_momSq n).contDiffAt)).add
      ((contDiffAt_familyPhi hw.1).comp w (contDiff_ypZ n α β).contDiffAt)
  have hrad2 : ContDiffAt ℝ ∞
      (fun w' ↦ 1 - α ^ 2 * posSq n w' + familyPhi (1 - c₁) (ypZ n α β w')) w :=
    (contDiffAt_const.sub (contDiffAt_const.mul (contDiff_posSq n).contDiffAt)).add
      ((contDiffAt_familyPhi h1).comp w (contDiff_ypZ n α β).contDiffAt)
  exact (hrad1.mul hrad2).sqrt (mul_pos hw.2.1 hw.2.2).ne'

/-- Smooth one-parameter asymmetric position generator on `↥(familyDomain n α β c₁)`. -/
noncomputable def xHatFamilySmooth (n : ℕ) (α β c₁ : ℝ) (μ : Fin n) :
    C^∞⟮𝓘(ℝ, PhaseSpace n), ↥(familyDomain n α β c₁); ℝ⟯ :=
  smoothOnOpensMk (xHatFamily n α β c₁ μ)
    (by exact (contDiffOn_familyF_comp n α β c₁).mul (contDiff_posCoord n μ).contDiffOn)

/-- Pointwise evaluation of `xHatFamilySmooth`. -/
@[simp] theorem xHatFamilySmooth_apply (n : ℕ) (α β c₁ : ℝ) (μ : Fin n)
    (w : ↥(familyDomain n α β c₁)) :
    xHatFamilySmooth n α β c₁ μ w = xHatFamily n α β c₁ μ w.1 := rfl

/-- Smooth one-parameter asymmetric momentum generator on `↥(familyDomain n α β c₁)`. -/
noncomputable def pHatFamilySmooth (n : ℕ) (α β c₁ : ℝ) (μ : Fin n) :
    C^∞⟮𝓘(ℝ, PhaseSpace n), ↥(familyDomain n α β c₁); ℝ⟯ :=
  smoothOnOpensMk (pHatFamily n α β (1 - c₁) μ)
    (by exact (contDiffOn_familyG_comp n α β c₁).mul (contDiff_momCoord n μ).contDiffOn)

/-- Pointwise evaluation of `pHatFamilySmooth`. -/
@[simp] theorem pHatFamilySmooth_apply (n : ℕ) (α β c₁ : ℝ) (μ : Fin n)
    (w : ↥(familyDomain n α β c₁)) :
    pHatFamilySmooth n α β c₁ μ w = pHatFamily n α β (1 - c₁) μ w.1 := rfl

/-- Smooth one-parameter asymmetric scalar generator on `↥(familyDomain n α β c₁)`. -/
noncomputable def hFamilySmooth (n : ℕ) (α β c₁ : ℝ) :
    C^∞⟮𝓘(ℝ, PhaseSpace n), ↥(familyDomain n α β c₁); ℝ⟯ :=
  smoothOnOpensMk (hFamily n α β c₁) (by exact contDiffOn_hFamily n α β c₁)

/-- Pointwise evaluation of `hFamilySmooth`. -/
@[simp] theorem hFamilySmooth_apply (n : ℕ) (α β c₁ : ℝ)
    (w : ↥(familyDomain n α β c₁)) : hFamilySmooth n α β c₁ w = hFamily n α β c₁ w.1 := rfl

/-- **General one-parameter asymmetric phase-space realization**: for every `n : ℕ` and all
`α, β, c₁ : ℝ`, `(phaseLorentzGenSmooth, xHatFamilySmooth, pHatFamilySmooth, hFamilySmooth)` is a
smooth Yang-Poisson realization on `C^∞⟮𝓘(ℝ, PhaseSpace n), ↥(familyDomain n α β c₁); ℝ⟯`. -/
theorem isYangPoissonRealization_family (n : ℕ) (α β c₁ : ℝ) :
    IsYangPoissonRealization (canonicalPoissonBracket n (familyDomain n α β c₁)) n α β
      (phaseLorentzGenSmooth n (familyDomain n α β c₁))
      (xHatFamilySmooth n α β c₁) (pHatFamilySmooth n α β c₁) (hFamilySmooth n α β c₁) :=
  isYangPoissonRealization_congr
    (isYangPoissonRealization_of_pdeSolution α β (familyDomain n α β c₁)
      (familyPhi c₁) (familyPhi (1 - c₁))
      (fun _ hw ↦ contDiffAt_familyPhi hw.1)
      (fun _ hw ↦ contDiffAt_familyPhi (by convert hw.1 using 2; ring))
      (fun _ hw ↦ hw.2.1) (fun _ hw ↦ hw.2.2)
      (fun _ hw ↦ familyPhi_mul_add (add_sub_cancel c₁ 1) hw.1.le))
    rfl rfl rfl (smoothOnOpensMk_congr fun _ hw ↦ (hFamily_eq_mul hw).symm)

/-- Coincidence of `symmetricDomain n α β` and `familyDomain n α β (1 / 2)`. -/
theorem symmetricDomain_eq_familyDomain_half (n : ℕ) (α β : ℝ) :
    symmetricDomain n α β = familyDomain n α β (1 / 2) := by
  ext w
  change (0 < √(1 + ypZ n α β w ^ 2) - β ^ 2 * momSq n w ∧
      0 < √(1 + ypZ n α β w ^ 2) - α ^ 2 * posSq n w) ↔
    0 < 1 + 4 * (1 / 2 : ℝ) * (1 - 1 / 2) * ypZ n α β w ^ 2 ∧
    0 < 1 - β ^ 2 * momSq n w + familyPhi (1 / 2) (ypZ n α β w) ∧
    0 < 1 - α ^ 2 * posSq n w + familyPhi (1 - 1 / 2) (ypZ n α β w)
  have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [hhalf, familyPhi_half, one_sub_sq_add_symPhi, one_sub_sq_add_symPhi]
  have h1 : 0 < 1 + 4 * (1 / 2 : ℝ) * (1 / 2) * ypZ n α β w ^ 2 := by positivity
  exact ⟨fun h ↦ ⟨h1, h.1, h.2⟩, fun h ↦ h.2⟩

/-- Reduction of `hFamily` at `c₁ = 1 / 2` to `hSym` on `symmetricDomain n α β`. -/
theorem hFamily_eq_sym (n : ℕ) (α β : ℝ) (w : PhaseSpace n) (hw : w ∈ symmetricDomain n α β) :
    hFamily n α β (1 / 2) w = hSym n α β w := by
  have hwf : w ∈ familyDomain n α β (1 / 2) := (symmetricDomain_eq_familyDomain_half n α β) ▸ hw
  have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [hFamily_eq_mul hwf, hSym_def, symF_def, symG_def, hhalf, familyPhi_half,
    one_sub_sq_add_symPhi, one_sub_sq_add_symPhi]

/-- **Universal square-root Casimir formula for `h`**: on `familyDomain n α β c₁`,
`hFamily n α β c₁ w = √(1 - α² xHat² - β² pHat² - (α² β² / 2) M²)`. -/
theorem hFamily_eq_sqrt_casimir (n : ℕ) (α β c₁ : ℝ) (w : PhaseSpace n)
    (hw : w ∈ familyDomain n α β c₁) :
    hFamily n α β c₁ w =
      √(1 - α ^ 2 * minkowskiInner n (fun μ ↦ xHatFamily n α β c₁ μ w)
            (fun μ ↦ xHatFamily n α β c₁ μ w) -
          β ^ 2 * minkowskiInner n (fun μ ↦ pHatFamily n α β (1 - c₁) μ w)
            (fun μ ↦ pHatFamily n α β (1 - c₁) μ w) -
          (α ^ 2 * β ^ 2 / 2) * ∑ μ : Fin n, ∑ ν : Fin n,
            minkowskiSign n μ * minkowskiSign n ν * phaseLorentzGen n μ ν w ^ 2) := by
  rw [hFamily_def]
  congr 1
  set z := ypZ n α β w
  set φ₁ := familyPhi c₁ z
  set φ₂ := familyPhi (1 - c₁) z
  set A := 1 - β ^ 2 * momSq n w + φ₁
  set B := 1 - α ^ 2 * posSq n w + φ₂
  have hxsq : minkowskiInner n (fun μ ↦ xHatFamily n α β c₁ μ w)
      (fun μ ↦ xHatFamily n α β c₁ μ w) = A * posSq n w := by
    rw [minkowskiInner_apply]
    calc (∑ μ : Fin n, minkowskiSign n μ * xHatFamily n α β c₁ μ w * xHatFamily n α β c₁ μ w)
        = ∑ μ : Fin n, (√A * √A) * (minkowskiSign n μ * w.1 μ * w.1 μ) :=
          Finset.sum_congr rfl fun μ _ ↦ by
            rw [xHatFamily_def]
            ring
      _ = A * posSq n w := by rw [← Finset.mul_sum, Real.mul_self_sqrt hw.2.1.le, ← posSq_apply]
  have hpsq : minkowskiInner n (fun μ ↦ pHatFamily n α β (1 - c₁) μ w)
      (fun μ ↦ pHatFamily n α β (1 - c₁) μ w) = B * momSq n w := by
    rw [minkowskiInner_apply]
    calc (∑ μ : Fin n,
          minkowskiSign n μ * pHatFamily n α β (1 - c₁) μ w * pHatFamily n α β (1 - c₁) μ w)
        = ∑ μ : Fin n, (√B * √B) * (minkowskiSign n μ * w.2 μ * w.2 μ) :=
          Finset.sum_congr rfl fun μ _ ↦ by
            rw [pHatFamily_def]
            ring
      _ = B * momSq n w := by rw [← Finset.mul_sum, Real.mul_self_sqrt hw.2.2.le, ← momSq_apply]
  have hrel : φ₁ * φ₂ + φ₁ + φ₂ = z ^ 2 := familyPhi_mul_add (add_sub_cancel c₁ 1) hw.1.le
  rw [hxsq, hpsq, sum_minkowski_phaseLorentzGen_sq]
  have hz2 : α ^ 2 * β ^ 2 * posMomInner n w ^ 2 = z ^ 2 := by
    dsimp [z]
    ring
  linear_combination hrel - hz2

private lemma contMDiffMap_sum_apply {n : ℕ} {U : TopologicalSpace.Opens (PhaseSpace n)}
    {ι : Type*} (s : Finset ι) (F : ι → C^∞⟮𝓘(ℝ, PhaseSpace n), ↥U; ℝ⟯) (w : ↥U) :
    (∑ i ∈ s, F i) w = ∑ i ∈ s, F i w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- The universal quadratic Casimir `yangPoissonCasimir` evaluates to the constant function `1`
on `C^∞⟮𝓘(ℝ, PhaseSpace n), ↥(familyDomain n α β c₁); ℝ⟯`. -/
theorem yangPoissonCasimir_family_eq_one (n : ℕ) (α β c₁ : ℝ) : yangPoissonCasimir n α β
      (phaseLorentzGenSmooth n (familyDomain n α β c₁))
      (xHatFamilySmooth n α β c₁) (pHatFamilySmooth n α β c₁) (hFamilySmooth n α β c₁) = 1 := by
  ext w
  simp only [yangPoissonCasimir_def, ContMDiffMap.coe_add, ContMDiffMap.coe_smul,
    ContMDiffMap.coe_pow, ContMDiffMap.coe_one, Pi.add_apply, Pi.smul_apply, Pi.pow_apply,
    Pi.one_apply, smul_eq_mul, hFamilySmooth_apply, contMDiffMap_sum_apply]
  have hcas := hFamily_eq_sqrt_casimir n α β c₁ w.1 w.2
  have hinner : 0 ≤ 1 - α ^ 2 * minkowskiInner n (fun μ ↦ xHatFamily n α β c₁ μ w.1)
        (fun μ ↦ xHatFamily n α β c₁ μ w.1) -
      β ^ 2 * minkowskiInner n (fun μ ↦ pHatFamily n α β (1 - c₁) μ w.1)
        (fun μ ↦ pHatFamily n α β (1 - c₁) μ w.1) -
      (α ^ 2 * β ^ 2 / 2) * ∑ μ : Fin n, ∑ ν : Fin n,
        minkowskiSign n μ * minkowskiSign n ν * phaseLorentzGen n μ ν w.1 ^ 2 := by
    by_contra hneg
    push Not at hneg
    have h1 := hcas
    rw [Real.sqrt_eq_zero_of_nonpos hneg.le, hFamily_def] at h1
    linarith [Real.sqrt_pos.mpr (mul_pos w.2.2.1 w.2.2.2)]
  have hsq : hFamily n α β c₁ w.1 ^ 2 =
      1 - α ^ 2 * minkowskiInner n (fun μ ↦ xHatFamily n α β c₁ μ w.1)
            (fun μ ↦ xHatFamily n α β c₁ μ w.1) -
        β ^ 2 * minkowskiInner n (fun μ ↦ pHatFamily n α β (1 - c₁) μ w.1)
          (fun μ ↦ pHatFamily n α β (1 - c₁) μ w.1) -
        (α ^ 2 * β ^ 2 / 2) * ∑ μ : Fin n, ∑ ν : Fin n,
          minkowskiSign n μ * minkowskiSign n ν * phaseLorentzGen n μ ν w.1 ^ 2 := by
    rw [hcas, Real.sq_sqrt hinner]
  simp only [minkowskiInner_apply, xHatFamilySmooth_apply, pHatFamilySmooth_apply,
    phaseLorentzGenSmooth_apply, sq, mul_assoc] at hsq ⊢
  linarith

/-- Non-degenerate 4D spacetime phase-space witness `(x, p)` with `x = (0, 1/2, 0, 0)` and
`p = (0, 1/2, 1/2, 0)` for verifying non-vacuity and non-degeneracy of the domains and
generators. -/
noncomputable def witness4D : PhaseSpace 4 := (![0, 1 / 2, 0, 0], ![0, 1 / 2, 1 / 2, 0])

/-- Definitional unfolding of `witness4D`. -/
theorem witness4D_def :
    witness4D = ((![0, 1 / 2, 0, 0], ![0, 1 / 2, 1 / 2, 0]) : PhaseSpace 4) := rfl

@[simp] theorem witness4D_fst_one : witness4D.1 1 = 1 / 2 := rfl

@[simp] theorem witness4D_snd_two : witness4D.2 2 = 1 / 2 := rfl

/-- Evaluation `M_{12}(witness4D) = 1 / 4`. -/
theorem phaseLorentzGen_witness4D_one_two :
    phaseLorentzGen 4 1 2 witness4D = 1 / 4 := by
  simp [phaseLorentzGen_def, witness4D_def]
  norm_num

/-- Evaluation `x²(witness4D) = 1 / 4`. -/
theorem posSq_witness4D : posSq 4 witness4D = 1 / 4 := by
  rw [posSq_apply, Fin.sum_univ_four]
  simp only [witness4D, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, minkowskiSign_def]
  norm_num

/-- Evaluation `p²(witness4D) = 1 / 2`. -/
theorem momSq_witness4D : momSq 4 witness4D = 1 / 2 := by
  rw [momSq_apply, Fin.sum_univ_four]
  simp only [witness4D, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, minkowskiSign_def]
  norm_num

/-- Evaluation `(x · p)(witness4D) = 1 / 4`. -/
theorem posMomInner_witness4D : posMomInner 4 witness4D = 1 / 4 := by
  rw [posMomInner_apply, Fin.sum_univ_four]
  simp only [witness4D, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, minkowskiSign_def]
  norm_num

/-- Evaluation `z(witness4D) = α β / 4`. -/
theorem ypZ_witness4D (α β : ℝ) : ypZ 4 α β witness4D = α * β * (1 / 4) := by
  rw [ypZ_def, posMomInner_witness4D]

/-- `witness4D` lies in `familyDomain 4 1 1 (1 / 3)` (an asymmetric parameter choice `c₁ ≠ 1/2`). -/
theorem witness4D_mem_familyDomain : witness4D ∈ familyDomain 4 1 1 (1 / 3) := by
  rw [mem_familyDomain_iff, posSq_witness4D, momSq_witness4D, ypZ_witness4D]
  norm_num
  have hphi1 : 0 ≤ familyPhi (1 / 3) (1 / 4) := by
    rw [familyPhi_def]
    exact div_nonneg (by positivity) (familyPhi_denom_pos _ _).le
  have hphi2 : 0 ≤ familyPhi (2 / 3) (1 / 4) := by
    rw [familyPhi_def]
    exact div_nonneg (by norm_num) (familyPhi_denom_pos _ _).le
  exact ⟨by linarith, by linarith⟩

/-- Non-degeneracy of `phaseLorentzGen`, `xHatFamily`, `pHatFamily`, and `hFamily` at
`witness4D`. -/
theorem witness4D_nondegenerate : phaseLorentzGen 4 1 2 witness4D ≠ 0 ∧
    xHatFamily 4 1 1 (1 / 3) 1 witness4D ≠ 0 ∧
    pHatFamily 4 1 1 (2 / 3) 2 witness4D ≠ 0 ∧
    hFamily 4 1 1 (1 / 3) witness4D ≠ 0 := by
  have hw := witness4D_mem_familyDomain
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [phaseLorentzGen_def, witness4D]
  · rw [xHatFamily_def]
    exact mul_ne_zero (Real.sqrt_pos.mpr hw.2.1).ne' (by simp [witness4D])
  · rw [pHatFamily_def]
    have hrad :
        0 < 1 - 1 ^ 2 * posSq 4 witness4D + familyPhi (2 / 3) (ypZ 4 1 1 witness4D) := by
      have h := hw.2.2
      rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num] at h
      exact h
    exact mul_ne_zero (Real.sqrt_pos.mpr hrad).ne' (by simp [witness4D])
  · rw [hFamily_def]
    exact (Real.sqrt_pos.mpr (mul_pos hw.2.1 hw.2.2)).ne'

end AsymmetricFamily

end Papers.arxiv_2307_09828

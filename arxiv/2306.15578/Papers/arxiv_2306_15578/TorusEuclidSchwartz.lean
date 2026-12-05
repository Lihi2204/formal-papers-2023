module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: André Pedroso Kowacs, "Fourier Analysis on
   $\mathbb{T}^m\times\mathbb{R}^n$ and Applications to Global Hypoellipticity",
   arXiv:2306.15578, https://arxiv.org/abs/2306.15578. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import PaperLib.Analysis.LocallyConvex.Completion
public import Papers.arxiv_2306_15578.PartialFourier

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.ContDiff.FTaylorSeries
import TauCeti.Analysis.LocallyConvex.WithSeminorms

/-!
# Mixed Torus–Euclidean Schwartz Space $\mathcal{S}(\mathbb{T}^m \times \mathbb{R}^n)$

This module constructs the mixed torus–Euclidean Schwartz space
$\mathcal{S}(\mathbb{T}^m \times \mathbb{R}^n)$ (`TorusEuclidSchwartz m n`), its family of
individual and graded seminorms, and its locally convex Fréchet topology (`CompleteSpace`,
`IsFrechetSpace ℂ`).

## Main declarations

* `Papers.«arxiv-2306.15578».TorusEuclidSchwartz`
* `Papers.«arxiv-2306.15578».schwartzTorusSeminorm`
* `Papers.«arxiv-2306.15578».gradedSeminorm`
* `Papers.«arxiv-2306.15578».TorusEuclidSchwartz.withSeminorms_graded`
* `Papers.«arxiv-2306.15578».TorusEuclidSchwartz.instCompleteSpace`
* `Papers.«arxiv-2306.15578».TorusEuclidSchwartz.isFrechetSpace`

## Source correspondence

* Section 2, lines 132–141 of `main_atual.tex`:
  test space $\mathcal{S}(\mathbb{T}^m \times \mathbb{R}^n)$, graded seminorms, and Fréchet
  structure.
-/

public section

namespace Papers.arxiv_2306_15578

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators ComplexConjugate ContDiff ENNReal Manifold NNReal Real Uniformity
open scoped Papers.arxiv_2306_15578

/-- Space $\mathcal{S}(\mathbb{T}^m \times \mathbb{R}^n)$ of smooth functions on
`Torus m × Euclid n` rapidly decreasing in `x` uniformly in `t` together with all partial
derivatives. -/
structure TorusEuclidSchwartz (m n : ℕ) where
  /-- Underlying function `Torus m × Euclid n → ℂ`. -/
  toFun : Torus m × Euclid n → ℂ
  /-- Smoothness on `Torus m × Euclid n`. -/
  smooth' : IsSmoothTorusEuclid toFun
  /-- Uniform rapid decay $|x^\gamma \partial_t^\alpha \partial_x^\beta f(t, x)| \le C$. -/
  decay' : ∀ (α : Fin m → ℕ) (β γ : Fin n → ℕ),
    ∃ C : ℝ, ∀ (t : Torus m) (x : Euclid n),
      |euclidMonomial γ x| * ‖partialDerivTorusEuclid α β toFun (t, x)‖ ≤ C

namespace TorusEuclidSchwartz

variable {m n : ℕ}

instance instFunLike : FunLike (TorusEuclidSchwartz m n) (Torus m × Euclid n) ℂ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

@[ext]
theorem ext {f g : TorusEuclidSchwartz m n} (h : ∀ p, f p = g p) : f = g := DFunLike.ext f g h

@[simp]
theorem coe_mk (f : Torus m × Euclid n → ℂ) (hs : IsSmoothTorusEuclid f)
    (hd : ∀ α β γ, ∃ C : ℝ,
      ∀ t x, |euclidMonomial γ x| * ‖partialDerivTorusEuclid α β f (t, x)‖ ≤ C) :
    ((⟨f, hs, hd⟩ : TorusEuclidSchwartz m n) : Torus m × Euclid n → ℂ) = f := rfl

theorem smooth (f : TorusEuclidSchwartz m n) : IsSmoothTorusEuclid f := f.smooth'

@[continuity, fun_prop]
protected theorem continuous (f : TorusEuclidSchwartz m n) : Continuous f := f.smooth.continuous

theorem decay (f : TorusEuclidSchwartz m n) (α : Fin m → ℕ) (β γ : Fin n → ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : Torus m) (x : Euclid n),
      |euclidMonomial γ x| * ‖partialDerivTorusEuclid α β f (t, x)‖ ≤ C := by
  obtain ⟨C, hC⟩ := f.decay' α β γ
  exact ⟨max C 0, le_max_right C 0, fun t x ↦ (hC t x).trans (le_max_left C 0)⟩

instance instZero : Zero (TorusEuclidSchwartz m n) where
  zero := ⟨0, IsSmoothTorusEuclid.zero, fun _ _ _ ↦ ⟨0, fun _ _ ↦ by simp⟩⟩

instance : IsZeroApply (TorusEuclidSchwartz m n) where

@[simp] theorem zero_apply (p : Torus m × Euclid n) : (0 : TorusEuclidSchwartz m n) p = 0 := rfl
@[simp] theorem coe_zero : ((0 : TorusEuclidSchwartz m n) : Torus m × Euclid n → ℂ) = 0 := rfl

instance instAdd : Add (TorusEuclidSchwartz m n) where
  add f g :=
    { toFun := f + g
      smooth' := f.smooth.add g.smooth
      decay' := fun α β γ ↦ by
        obtain ⟨Cf, _, hCf⟩ := f.decay α β γ
        obtain ⟨Cg, _, hCg⟩ := g.decay α β γ
        refine ⟨Cf + Cg, fun t x ↦ ?_⟩
        rw [partialDerivTorusEuclid_add f.smooth g.smooth]
        calc |euclidMonomial γ x| *
              ‖partialDerivTorusEuclid α β f (t, x) + partialDerivTorusEuclid α β g (t, x)‖
            ≤ |euclidMonomial γ x| *
              (‖partialDerivTorusEuclid α β f (t, x)‖ + ‖partialDerivTorusEuclid α β g (t, x)‖) :=
              mul_le_mul_of_nonneg_left (norm_add_le _ _) (abs_nonneg _)
          _ = |euclidMonomial γ x| * ‖partialDerivTorusEuclid α β f (t, x)‖ +
              |euclidMonomial γ x| * ‖partialDerivTorusEuclid α β g (t, x)‖ := by ring
          _ ≤ Cf + Cg := add_le_add (hCf t x) (hCg t x) }

instance : IsAddApply (TorusEuclidSchwartz m n) where

@[simp]
theorem add_apply (f g : TorusEuclidSchwartz m n) (p : Torus m × Euclid n) :
    (f + g) p = f p + g p := rfl

@[simp]
theorem coe_add (f g : TorusEuclidSchwartz m n) :
    ((f + g : TorusEuclidSchwartz m n) : Torus m × Euclid n → ℂ) = f + g := rfl

instance instNeg : Neg (TorusEuclidSchwartz m n) where
  neg f :=
    { toFun := -f
      smooth' := f.smooth.neg
      decay' := fun α β γ ↦ by
        obtain ⟨C, _, hC⟩ := f.decay α β γ
        refine ⟨C, fun t x ↦ ?_⟩
        rw [partialDerivTorusEuclid_neg, Pi.neg_apply, norm_neg]; exact hC t x }

instance : IsNegApply (TorusEuclidSchwartz m n) where

@[simp]
theorem neg_apply (f : TorusEuclidSchwartz m n) (p : Torus m × Euclid n) : (-f) p = -f p := rfl

@[simp]
theorem coe_neg (f : TorusEuclidSchwartz m n) :
    ((-f : TorusEuclidSchwartz m n) : Torus m × Euclid n → ℂ) = -f := rfl

instance instSub : Sub (TorusEuclidSchwartz m n) where
  sub f g :=
    { toFun := f - g
      smooth' := f.smooth.sub g.smooth
      decay' := fun α β γ ↦ by
        obtain ⟨Cf, _, hCf⟩ := f.decay α β γ
        obtain ⟨Cg, _, hCg⟩ := g.decay α β γ
        refine ⟨Cf + Cg, fun t x ↦ ?_⟩
        rw [partialDerivTorusEuclid_sub f.smooth g.smooth]
        calc |euclidMonomial γ x| *
              ‖partialDerivTorusEuclid α β f (t, x) - partialDerivTorusEuclid α β g (t, x)‖
            ≤ |euclidMonomial γ x| *
              (‖partialDerivTorusEuclid α β f (t, x)‖ + ‖partialDerivTorusEuclid α β g (t, x)‖) :=
              mul_le_mul_of_nonneg_left (norm_sub_le _ _) (abs_nonneg _)
          _ = |euclidMonomial γ x| * ‖partialDerivTorusEuclid α β f (t, x)‖ +
              |euclidMonomial γ x| * ‖partialDerivTorusEuclid α β g (t, x)‖ := by ring
          _ ≤ Cf + Cg := add_le_add (hCf t x) (hCg t x) }

instance : IsSubApply (TorusEuclidSchwartz m n) where

@[simp]
theorem sub_apply (f g : TorusEuclidSchwartz m n) (p : Torus m × Euclid n) :
    (f - g) p = f p - g p := rfl

@[simp]
theorem coe_sub (f g : TorusEuclidSchwartz m n) :
    ((f - g : TorusEuclidSchwartz m n) : Torus m × Euclid n → ℂ) = f - g := rfl

instance instSMulComplex : SMul ℂ (TorusEuclidSchwartz m n) where
  smul c f :=
    { toFun := c • (f : Torus m × Euclid n → ℂ)
      smooth' := f.smooth.smul c
      decay' := fun α β γ ↦ by
        obtain ⟨C, _, hC⟩ := f.decay α β γ
        refine ⟨‖c‖ * C, fun t x ↦ ?_⟩
        rw [partialDerivTorusEuclid_smul f.smooth c, Pi.smul_apply, norm_smul,
          ← mul_assoc, mul_comm |euclidMonomial γ x| ‖c‖, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hC t x) (norm_nonneg c) }

instance : IsSMulApply ℂ (TorusEuclidSchwartz m n) where

@[simp]
theorem smul_apply (c : ℂ) (f : TorusEuclidSchwartz m n) (p : Torus m × Euclid n) :
    (c • f) p = c • f p := rfl

@[simp]
theorem coe_smul (c : ℂ) (f : TorusEuclidSchwartz m n) :
    ((c • f : TorusEuclidSchwartz m n) : Torus m × Euclid n → ℂ) = c • f := rfl

instance instNSMul : SMul ℕ (TorusEuclidSchwartz m n) where
  smul c f :=
    { toFun := c • (f : Torus m × Euclid n → ℂ)
      smooth' := ContDiff.const_smul c f.smooth
      decay' := fun α β γ ↦ by
        obtain ⟨C, _, hC⟩ := f.decay α β γ
        refine ⟨(c : ℝ) * C, fun t x ↦ ?_⟩
        have h1 : (c • (f : Torus m × Euclid n → ℂ)) = ((c : ℂ) • (f : Torus m × Euclid n → ℂ)) :=
          funext fun p ↦ (Nat.cast_smul_eq_nsmul ℂ c (f p)).symm
        rw [h1, partialDerivTorusEuclid_smul f.smooth (c : ℂ), Pi.smul_apply, norm_smul,
          Complex.norm_natCast, ← mul_assoc, mul_comm |euclidMonomial γ x| (c : ℝ), mul_assoc]
        exact mul_le_mul_of_nonneg_left (hC t x) (Nat.cast_nonneg c) }

instance : IsSMulApply ℕ (TorusEuclidSchwartz m n) where

instance instZSMul : SMul ℤ (TorusEuclidSchwartz m n) where
  smul c f :=
    { toFun := c • (f : Torus m × Euclid n → ℂ)
      smooth' := ContDiff.const_smul c f.smooth
      decay' := fun α β γ ↦ by
        obtain ⟨C, _, hC⟩ := f.decay α β γ
        refine ⟨|(c : ℝ)| * C, fun t x ↦ ?_⟩
        have h1 : (c • (f : Torus m × Euclid n → ℂ)) = ((c : ℂ) • (f : Torus m × Euclid n → ℂ)) :=
          funext fun p ↦ (Int.cast_smul_eq_zsmul ℂ c (f p)).symm
        rw [h1, partialDerivTorusEuclid_smul f.smooth (c : ℂ), Pi.smul_apply, norm_smul,
          Complex.norm_intCast, ← mul_assoc, mul_comm |euclidMonomial γ x| |(c : ℝ)|, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hC t x) (abs_nonneg _) }

instance : IsSMulApply ℤ (TorusEuclidSchwartz m n) where

instance instAddCommGroup : AddCommGroup (TorusEuclidSchwartz m n) :=
  fast_instance% FunLike.addCommGroup

instance instModuleComplex : Module ℂ (TorusEuclidSchwartz m n) :=
  fast_instance% FunLike.module

instance instSMulReal : SMul ℝ (TorusEuclidSchwartz m n) where
  smul r f :=
    { toFun := r • (f : Torus m × Euclid n → ℂ)
      smooth' := ContDiff.const_smul r f.smooth
      decay' := fun α β γ ↦ by
        obtain ⟨C, _, hC⟩ := f.decay α β γ
        refine ⟨‖r‖ * C, fun t x ↦ ?_⟩
        have h1 : (r • (f : Torus m × Euclid n → ℂ)) = ((r : ℂ) • (f : Torus m × Euclid n → ℂ)) :=
          funext fun _ ↦ Complex.real_smul.symm
        rw [h1, partialDerivTorusEuclid_smul f.smooth (r : ℂ), Pi.smul_apply, norm_smul,
          Complex.norm_real, ← mul_assoc, mul_comm |euclidMonomial γ x| ‖r‖, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hC t x) (norm_nonneg r) }

instance : IsSMulApply ℝ (TorusEuclidSchwartz m n) where

@[simp]
theorem smul_real_apply (r : ℝ) (f : TorusEuclidSchwartz m n) (p : Torus m × Euclid n) :
    (r • f) p = r • f p := rfl

instance instIsScalarTower : IsScalarTower ℝ ℂ (TorusEuclidSchwartz m n) :=
  FunLike.isScalarTower

instance instSMulCommClass : SMulCommClass ℝ ℂ (TorusEuclidSchwartz m n) :=
  FunLike.smulCommClass

instance instModuleReal : Module ℝ (TorusEuclidSchwartz m n) :=
  Module.compHom (TorusEuclidSchwartz m n) (algebraMap ℝ ℂ)

end TorusEuclidSchwartz

/-! ### Individual and graded seminorms on `TorusEuclidSchwartz m n` -/

private def seminormAux (m n : ℕ) (α : Fin m → ℕ) (β γ : Fin n → ℕ)
    (f : TorusEuclidSchwartz m n) : ℝ :=
  sInf {c : ℝ | 0 ≤ c ∧ ∀ (t : Torus m) (x : Euclid n),
    |euclidMonomial γ x| * ‖partialDerivTorusEuclid α β f (t, x)‖ ≤ c}

private theorem seminormAux_bounds_nonempty {m n : ℕ} (α : Fin m → ℕ) (β γ : Fin n → ℕ)
    (f : TorusEuclidSchwartz m n) :
    {c : ℝ | 0 ≤ c ∧ ∀ (t : Torus m) (x : Euclid n),
      |euclidMonomial γ x| * ‖partialDerivTorusEuclid α β f (t, x)‖ ≤ c}.Nonempty := by
  obtain ⟨C, hC0, hC⟩ := f.decay α β γ; exact ⟨C, hC0, hC⟩

private theorem seminormAux_bddBelow {m n : ℕ} (α : Fin m → ℕ) (β γ : Fin n → ℕ)
    (f : TorusEuclidSchwartz m n) :
    BddBelow {c : ℝ | 0 ≤ c ∧ ∀ (t : Torus m) (x : Euclid n),
      |euclidMonomial γ x| * ‖partialDerivTorusEuclid α β f (t, x)‖ ≤ c} := ⟨0, fun _ hc ↦ hc.1⟩

private theorem seminormAux_nonneg {m n : ℕ} (α : Fin m → ℕ) (β γ : Fin n → ℕ)
    (f : TorusEuclidSchwartz m n) : 0 ≤ seminormAux m n α β γ f :=
  le_csInf (seminormAux_bounds_nonempty α β γ f) fun _ hc ↦ hc.1

private theorem le_seminormAux {m n : ℕ} (α : Fin m → ℕ) (β γ : Fin n → ℕ)
    (f : TorusEuclidSchwartz m n) (t : Torus m) (x : Euclid n) :
    |euclidMonomial γ x| * ‖partialDerivTorusEuclid α β f (t, x)‖ ≤ seminormAux m n α β γ f :=
  le_csInf (seminormAux_bounds_nonempty α β γ f) fun _ hc ↦ hc.2 t x

private theorem seminormAux_le_bound {m n : ℕ} (α : Fin m → ℕ) (β γ : Fin n → ℕ)
    (f : TorusEuclidSchwartz m n) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ t x, |euclidMonomial γ x| * ‖partialDerivTorusEuclid α β f (t, x)‖ ≤ M) :
    seminormAux m n α β γ f ≤ M :=
  csInf_le (seminormAux_bddBelow α β γ f) ⟨hM0, hM⟩

/-- Individual Schwartz seminorm
$\|f\|_{\alpha, \beta, \gamma} = \sup_{(t, x) \in \mathbb{T}^m \times \mathbb{R}^n}
|x^\gamma \partial_t^\alpha \partial_x^\beta f(t, x)|$
on `TorusEuclidSchwartz m n`. -/
def schwartzTorusSeminorm (m n : ℕ) (α : Fin m → ℕ) (β γ : Fin n → ℕ) :
    Seminorm ℂ (TorusEuclidSchwartz m n) :=
  Seminorm.ofSMulLE (seminormAux m n α β γ)
    (le_antisymm (seminormAux_le_bound α β γ 0 le_rfl fun _ _ ↦ by simp)
      (seminormAux_nonneg α β γ 0))
    (fun f g ↦ seminormAux_le_bound α β γ (f + g)
      (add_nonneg (seminormAux_nonneg α β γ f) (seminormAux_nonneg α β γ g)) fun t x ↦ by
        rw [TorusEuclidSchwartz.coe_add, partialDerivTorusEuclid_add f.smooth g.smooth]
        calc |euclidMonomial γ x| *
              ‖partialDerivTorusEuclid α β f (t, x) + partialDerivTorusEuclid α β g (t, x)‖
            ≤ |euclidMonomial γ x| *
              (‖partialDerivTorusEuclid α β f (t, x)‖ + ‖partialDerivTorusEuclid α β g (t, x)‖) :=
              mul_le_mul_of_nonneg_left (norm_add_le _ _) (abs_nonneg _)
          _ = |euclidMonomial γ x| * ‖partialDerivTorusEuclid α β f (t, x)‖ +
              |euclidMonomial γ x| * ‖partialDerivTorusEuclid α β g (t, x)‖ := by ring
          _ ≤ seminormAux m n α β γ f + seminormAux m n α β γ g :=
              add_le_add (le_seminormAux α β γ f t x) (le_seminormAux α β γ g t x))
    (fun c f ↦ seminormAux_le_bound α β γ (c • f)
      (mul_nonneg (norm_nonneg c) (seminormAux_nonneg α β γ f)) fun t x ↦ by
        rw [TorusEuclidSchwartz.coe_smul, partialDerivTorusEuclid_smul f.smooth c, Pi.smul_apply,
          norm_smul, ← mul_assoc, mul_comm |euclidMonomial γ x| ‖c‖, mul_assoc]
        exact mul_le_mul_of_nonneg_left (le_seminormAux α β γ f t x) (norm_nonneg c))

theorem schwartzTorusSeminorm_le_bound {m n : ℕ} (α : Fin m → ℕ) (β γ : Fin n → ℕ)
    (f : TorusEuclidSchwartz m n) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ t x, |euclidMonomial γ x| * ‖partialDerivTorusEuclid α β f (t, x)‖ ≤ M) :
    schwartzTorusSeminorm m n α β γ f ≤ M :=
  seminormAux_le_bound α β γ f hM0 hM

theorem le_schwartzTorusSeminorm {m n : ℕ} (α : Fin m → ℕ) (β γ : Fin n → ℕ)
    (f : TorusEuclidSchwartz m n) (t : Torus m) (x : Euclid n) :
    |euclidMonomial γ x| * ‖partialDerivTorusEuclid α β f (t, x)‖ ≤
      schwartzTorusSeminorm m n α β γ f :=
  le_seminormAux α β γ f t x

theorem norm_partialDerivTorusEuclid_le_schwartzTorusSeminorm {m n : ℕ}
    (α : Fin m → ℕ) (β : Fin n → ℕ) (f : TorusEuclidSchwartz m n)
    (t : Torus m) (x : Euclid n) :
    ‖partialDerivTorusEuclid α β f (t, x)‖ ≤ schwartzTorusSeminorm m n α β 0 f := by
  simpa using le_schwartzTorusSeminorm α β 0 f t x

theorem norm_apply_le_schwartzTorusSeminorm {m n : ℕ} (f : TorusEuclidSchwartz m n)
    (t : Torus m) (x : Euclid n) :
    ‖f (t, x)‖ ≤ schwartzTorusSeminorm m n 0 0 0 f := by
  simpa using norm_partialDerivTorusEuclid_le_schwartzTorusSeminorm 0 0 f t x

theorem schwartzTorusSeminorm_eq_iSup {m n : ℕ} (α : Fin m → ℕ) (β γ : Fin n → ℕ)
    (f : TorusEuclidSchwartz m n) :
    schwartzTorusSeminorm m n α β γ f =
      ⨆ p : Torus m × Euclid n,
        |euclidMonomial γ p.2| * ‖partialDerivTorusEuclid α β f p‖ := by
  have hbdd : BddAbove (Set.range fun p : Torus m × Euclid n ↦
      |euclidMonomial γ p.2| * ‖partialDerivTorusEuclid α β f p‖) :=
    ⟨schwartzTorusSeminorm m n α β γ f, by
      rintro _ ⟨⟨t, x⟩, rfl⟩; exact le_schwartzTorusSeminorm α β γ f t x⟩
  apply le_antisymm
  · exact schwartzTorusSeminorm_le_bound α β γ f
      (le_trans (by positivity) (le_ciSup hbdd (0, 0))) fun t x ↦ le_ciSup hbdd (t, x)
  · exact ciSup_le fun ⟨t, x⟩ ↦ le_schwartzTorusSeminorm α β γ f t x

/-- Finite set of multi-index triples $(\alpha, \beta, \gamma)$ with
$|\alpha| + |\beta| + |\gamma| \le N$. -/
def multiIndexTriplesLE (m n N : ℕ) :
    Finset ((Fin m → ℕ) × (Fin n → ℕ) × (Fin n → ℕ)) :=
  let boxA : Finset (Fin m → ℕ) := Fintype.piFinset fun _ ↦ Finset.range (N + 1)
  let boxB : Finset (Fin n → ℕ) := Fintype.piFinset fun _ ↦ Finset.range (N + 1)
  (boxA ×ˢ (boxB ×ˢ boxB)).filter fun q ↦
    multiIndexLen q.1 + multiIndexLen q.2.1 + multiIndexLen q.2.2 ≤ N

@[simp, grind =]
theorem mem_multiIndexTriplesLE {m n N : ℕ}
    {q : (Fin m → ℕ) × (Fin n → ℕ) × (Fin n → ℕ)} :
    q ∈ multiIndexTriplesLE m n N ↔
      multiIndexLen q.1 + multiIndexLen q.2.1 + multiIndexLen q.2.2 ≤ N := by
  unfold multiIndexTriplesLE
  simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_range]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨⟨fun i ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩, h⟩⟩
  · have hi := Finset.single_le_sum (f := q.1) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    simp only [multiIndexLen_def] at h; omega
  · have hj := Finset.single_le_sum (f := q.2.1) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    simp only [multiIndexLen_def] at h; omega
  · have hj := Finset.single_le_sum (f := q.2.2) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    simp only [multiIndexLen_def] at h; omega

theorem multiIndexTriplesLE_mono {m n : ℕ} {N₁ N₂ : ℕ} (h : N₁ ≤ N₂) :
    multiIndexTriplesLE m n N₁ ⊆ multiIndexTriplesLE m n N₂ := by
  intro q hq; rw [mem_multiIndexTriplesLE] at hq ⊢; omega

/-- Graded Schwartz seminorm
$p_N(f) = \sum_{|\alpha| + |\beta| + |\gamma| \le N} \|f\|_{\alpha, \beta, \gamma}$
inducing the Fréchet topology on `TorusEuclidSchwartz m n`. -/
def gradedSeminorm (m n : ℕ) (N : ℕ) : Seminorm ℂ (TorusEuclidSchwartz m n) :=
  ∑ q ∈ multiIndexTriplesLE m n N, schwartzTorusSeminorm m n q.1 q.2.1 q.2.2

private lemma finset_sum_seminorm_apply {ι E : Type*} [AddCommGroup E] [Module ℂ E]
    (s : Finset ι) (p : ι → Seminorm ℂ E) (x : E) :
    (∑ i ∈ s, p i) x = ∑ i ∈ s, p i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, add_apply, Finset.sum_insert ha, ih]

@[simp, grind =]
theorem gradedSeminorm_apply {m n : ℕ} (N : ℕ) (f : TorusEuclidSchwartz m n) :
    gradedSeminorm m n N f =
      ∑ q ∈ multiIndexTriplesLE m n N, schwartzTorusSeminorm m n q.1 q.2.1 q.2.2 f :=
  finset_sum_seminorm_apply _ _ f

theorem schwartzTorusSeminorm_le_gradedSeminorm {m n : ℕ}
    {α : Fin m → ℕ} {β γ : Fin n → ℕ} {N : ℕ}
    (hN : multiIndexLen α + multiIndexLen β + multiIndexLen γ ≤ N)
    (f : TorusEuclidSchwartz m n) :
    schwartzTorusSeminorm m n α β γ f ≤ gradedSeminorm m n N f := by
  rw [gradedSeminorm_apply]
  have hmem : (α, β, γ) ∈ multiIndexTriplesLE m n N := mem_multiIndexTriplesLE.mpr hN
  change (fun q : (Fin m → ℕ) × (Fin n → ℕ) × (Fin n → ℕ) ↦
    schwartzTorusSeminorm m n q.1 q.2.1 q.2.2 f) (α, β, γ) ≤ _
  exact Finset.single_le_sum (fun q _ ↦ apply_nonneg (schwartzTorusSeminorm m n q.1 q.2.1 q.2.2) f)
    hmem

theorem gradedSeminorm_mono {m n : ℕ} {N₁ N₂ : ℕ} (h : N₁ ≤ N₂) :
    gradedSeminorm m n N₁ ≤ gradedSeminorm m n N₂ := fun f ↦ by
  rw [gradedSeminorm_apply, gradedSeminorm_apply]
  exact Finset.sum_le_sum_of_subset_of_nonneg (multiIndexTriplesLE_mono h)
    fun _ _ _ ↦ apply_nonneg _ _

/-- The countable family `gradedSeminorm m n : SeminormFamily ℂ (TorusEuclidSchwartz m n) ℕ`. -/
@[expose] def gradedSeminormFamily (m n : ℕ) :
    SeminormFamily ℂ (TorusEuclidSchwartz m n) ℕ :=
  gradedSeminorm m n

@[simp]
theorem gradedSeminormFamily_apply {m n : ℕ} (N : ℕ) :
    gradedSeminormFamily m n N = gradedSeminorm m n N := rfl

namespace TorusEuclidSchwartz

variable {m n : ℕ}

instance instTopologicalSpace : TopologicalSpace (TorusEuclidSchwartz m n) :=
  (gradedSeminormFamily m n).moduleFilterBasis.topology

theorem withSeminorms_graded : WithSeminorms (gradedSeminormFamily m n) := ⟨rfl⟩

theorem withSeminorms_individual :
    WithSeminorms (fun q : (Fin m → ℕ) × (Fin n → ℕ) × (Fin n → ℕ) ↦
      schwartzTorusSeminorm m n q.1 q.2.1 q.2.2) := by
  classical
  refine withSeminorms_graded.congr ?_ ?_
  · rintro ⟨α, β, γ⟩
    refine ⟨{multiIndexLen α + multiIndexLen β + multiIndexLen γ}, 1,
      Seminorm.le_def.mpr fun f ↦ ?_⟩
    simp only [Seminorm.comp_id, Finset.sup_singleton, one_smul, gradedSeminormFamily_apply]
    exact schwartzTorusSeminorm_le_gradedSeminorm le_rfl f
  · intro N
    refine ⟨multiIndexTriplesLE m n N, ((multiIndexTriplesLE m n N).card : ℝ≥0),
      Seminorm.le_def.mpr fun f ↦ ?_⟩
    simp only [Seminorm.comp_id, gradedSeminormFamily_apply, gradedSeminorm_apply]
    calc ∑ q ∈ multiIndexTriplesLE m n N, schwartzTorusSeminorm m n q.1 q.2.1 q.2.2 f
        ≤ ∑ _q ∈ multiIndexTriplesLE m n N,
            ((multiIndexTriplesLE m n N).sup fun r ↦
              schwartzTorusSeminorm m n r.1 r.2.1 r.2.2) f :=
          Finset.sum_le_sum fun q hq ↦ Seminorm.le_def.mp
            (Finset.le_sup (f := fun r : (Fin m → ℕ) × (Fin n → ℕ) × (Fin n → ℕ) ↦
              schwartzTorusSeminorm m n r.1 r.2.1 r.2.2) hq) f
      _ = (((multiIndexTriplesLE m n N).card : ℝ≥0) •
            (multiIndexTriplesLE m n N).sup fun r ↦
              schwartzTorusSeminorm m n r.1 r.2.1 r.2.2) f := by
          simp [Finset.sum_const, nsmul_eq_mul, NNReal.smul_def]

instance instIsTopologicalAddGroup : IsTopologicalAddGroup (TorusEuclidSchwartz m n) :=
  withSeminorms_graded.isTopologicalAddGroup

instance instUniformSpace : UniformSpace (TorusEuclidSchwartz m n) :=
  IsTopologicalAddGroup.rightUniformSpace (TorusEuclidSchwartz m n)

instance instIsUniformAddGroup : IsUniformAddGroup (TorusEuclidSchwartz m n) :=
  isUniformAddGroup_of_addCommGroup

instance instContinuousSMulComplex : ContinuousSMul ℂ (TorusEuclidSchwartz m n) :=
  withSeminorms_graded.continuousSMul

instance instContinuousSMulReal : ContinuousSMul ℝ (TorusEuclidSchwartz m n) :=
  IsScalarTower.continuousSMul ℂ

instance instLocallyConvexSpace : LocallyConvexSpace ℝ (TorusEuclidSchwartz m n) :=
  withSeminorms_graded.toLocallyConvexSpace

instance instFirstCountableTopology : FirstCountableTopology (TorusEuclidSchwartz m n) :=
  withSeminorms_graded.firstCountableTopology

instance instT2Space : T2Space (TorusEuclidSchwartz m n) := by
  rw [t2Space_iff_disjoint_nhds]
  intro f g hne
  have hex : ∃ p : Torus m × Euclid n, f p ≠ g p := by
    by_contra hall; push Not at hall; exact hne (ext hall)
  obtain ⟨⟨t, x⟩, hfg⟩ := hex
  let r : ℝ := ‖f (t, x) - g (t, x)‖ / 2
  have hr : 0 < r := half_pos (norm_sub_pos_iff.mpr hfg)
  let p := gradedSeminorm m n 0
  have hp_cont : Continuous p := withSeminorms_graded.continuous_seminorm 0
  refine Filter.disjoint_iff.mpr ⟨{h | p (h - f) < r}, ?_, {h | p (h - g) < r}, ?_, ?_⟩
  · exact (hp_cont.comp (continuous_sub_right f)).tendsto f
      (by simpa [sub_self] using Iio_mem_nhds hr)
  · exact (hp_cont.comp (continuous_sub_right g)).tendsto g
      (by simpa [sub_self] using Iio_mem_nhds hr)
  · rw [Set.disjoint_iff]
    rintro h ⟨hf_lt, hg_lt⟩
    change p (h - f) < r at hf_lt; change p (h - g) < r at hg_lt
    have hpt : ‖f (t, x) - g (t, x)‖ ≤ p (f - g) :=
      (norm_apply_le_schwartzTorusSeminorm (f - g) t x).trans
        (schwartzTorusSeminorm_le_gradedSeminorm (by simp) (f - g))
    have htri : p (f - g) ≤ p (h - f) + p (h - g) := by
      rw [show f - g = -(h - f) + (h - g) by abel]
      exact (map_add_le_add p _ _).trans (by rw [map_neg_eq_map])
    have : ‖f (t, x) - g (t, x)‖ < 2 * r := by linarith
    dsimp only [r] at this; linarith

end TorusEuclidSchwartz

/-! ### Completeness, Fréchet structure, slice Schwartz, integrability, and dual -/

private def dirOfSum {m n : ℕ} : Fin m ⊕ Fin n → (Fin m → ℝ) × Euclid n
  | Sum.inl i => torusCoverBasis i
  | Sum.inr j => euclidCoverBasis j

private def coordOfSum {m n : ℕ} : Fin m ⊕ Fin n → (Fin m → ℝ) × Euclid n → ℝ
  | Sum.inl i => fun v ↦ v.1 i
  | Sum.inr j => fun v ↦ v.2 j

private lemma cover_vec_decomp {m n : ℕ} (v : (Fin m → ℝ) × Euclid n) :
    v = ∑ s : Fin m ⊕ Fin n, coordOfSum s v • dirOfSum s := by
  rw [Fintype.sum_sum_type]
  have h1 : ∑ i : Fin m, v.1 i • (Pi.single i (1 : ℝ) : Fin m → ℝ) = v.1 := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  have h2 : ∑ j : Fin n, v.2 j • EuclideanSpace.single j (1 : ℝ) = v.2 := by
    simpa [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v.2
  have hs1 : ∑ i : Fin m, coordOfSum (Sum.inl i) v • dirOfSum (m := m) (n := n) (Sum.inl i) =
      (v.1, 0) := by
    refine Prod.ext ?_ ?_
    · simpa [coordOfSum, dirOfSum, torusCoverBasis_def, Prod.fst_sum] using h1
    · simp [coordOfSum, dirOfSum, torusCoverBasis_def, Prod.snd_sum]
  have hs2 : ∑ j : Fin n, coordOfSum (Sum.inr j) v • dirOfSum (m := m) (n := n) (Sum.inr j) =
      (0, v.2) := by
    refine Prod.ext ?_ ?_
    · simp [coordOfSum, dirOfSum, euclidCoverBasis_def, Prod.fst_sum]
    · simpa [coordOfSum, dirOfSum, euclidCoverBasis_def, Prod.snd_sum] using h2
  rw [hs1, hs2, Prod.mk_add_mk, add_zero, zero_add]

private lemma abs_coordOfSum_le_norm {m n : ℕ} (s : Fin m ⊕ Fin n)
    (v : (Fin m → ℝ) × Euclid n) : |coordOfSum s v| ≤ ‖v‖ := by
  cases s with
  | inl i =>
    calc |v.1 i| = ‖v.1 i‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖v.1‖ := norm_le_pi_norm v.1 i
      _ ≤ ‖v‖ := norm_fst_le v
  | inr j =>
    calc |v.2 j| = ‖v.2 j‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖v.2‖ := PiLp.norm_apply_le v.2 j
      _ ≤ ‖v‖ := norm_snd_le v

private lemma dirTuple_perm_coverDirList {m n d : ℕ} (r : Fin d → Fin m ⊕ Fin n) :
    let α : Fin m → ℕ := fun i ↦ (Finset.univ.filter fun u ↦ r u = Sum.inl i).card
    let β : Fin n → ℕ := fun j ↦ (Finset.univ.filter fun u ↦ r u = Sum.inr j).card
    (List.ofFn fun u ↦ dirOfSum (r u)).Perm (coverDirList α β) := by
  classical
  intro α β
  refine List.perm_iff_count.mpr fun w ↦ ?_
  rw [List.count_ofFn, coverDirList_count]
  let S := Finset.univ.filter fun u : Fin d ↦ dirOfSum (r u) = w
  have hbij : S.card = ∑ s : Fin m ⊕ Fin n, (S.filter fun u ↦ r u = s).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext u; simp [S]
    · intro s₁ _ s₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro u hu₁ hu₂
      exact hne ((Finset.mem_filter.mp hu₁).2.symm.trans (Finset.mem_filter.mp hu₂).2)
  have hpart : S.card =
      (∑ i : Fin m, if torusCoverBasis (n := n) i = w then α i else 0) +
      (∑ j : Fin n, if euclidCoverBasis (m := m) j = w then β j else 0) := by
    rw [hbij, Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : torusCoverBasis (n := n) i = w
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hi).elim]
        congr 1; ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨by simp only [dirOfSum, h]; exact hi, h⟩⟩
      · rw [ite_eq_right_iff.mpr fun h ↦ (hi h).elim, Finset.card_eq_zero,
          Finset.filter_eq_empty_iff]
        intro u hu hru
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hu
        rw [hru] at hu; exact hi hu
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : euclidCoverBasis (m := m) j = w
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hj).elim]
        congr 1; ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨by simp only [dirOfSum, h]; exact hj, h⟩⟩
      · rw [ite_eq_right_iff.mpr fun h ↦ (hj h).elim, Finset.card_eq_zero,
          Finset.filter_eq_empty_iff]
        intro u hu hru
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hu
        rw [hru] at hu; exact hj hu
  simpa [S, beq_iff_eq] using hpart

/-- Reverse multilinear bound: `‖iteratedFDeriv ℝ d (liftTorusEuclid g) (τ, x)‖` is bounded by
`(m + n) ^ d * gradedSeminorm m n d g` for every `g : TorusEuclidSchwartz m n`. -/
theorem norm_iteratedFDeriv_liftTorusEuclid_le {m n : ℕ} (d : ℕ)
    (g : TorusEuclidSchwartz m n) (τ : Fin m → ℝ) (x : Euclid n) :
    ‖iteratedFDeriv ℝ d (liftTorusEuclid g) (τ, x)‖ ≤
      ((m + n : ℝ) ^ d) * gradedSeminorm m n d g := by
  let M := iteratedFDeriv ℝ d (liftTorusEuclid g) (τ, x)
  refine M.opNorm_le_bound (by positivity) fun v ↦ ?_
  have hv : v = fun u : Fin d ↦ ∑ s : Fin m ⊕ Fin n, coordOfSum s (v u) • dirOfSum s :=
    funext fun u ↦ cover_vec_decomp (v u)
  conv_lhs => rw [hv, M.map_sum]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ r : Fin d → Fin m ⊕ Fin n,
      ‖M (fun u ↦ coordOfSum (r u) (v u) • dirOfSum (r u))‖ ≤
        gradedSeminorm m n d g * ∏ u : Fin d, ‖v u‖ := fun r ↦ by
    rw [M.map_smul_univ, norm_smul, Real.norm_eq_abs, Finset.abs_prod]
    let α : Fin m → ℕ := fun i ↦ (Finset.univ.filter fun u ↦ r u = Sum.inl i).card
    let β : Fin n → ℕ := fun j ↦ (Finset.univ.filter fun u ↦ r u = Sum.inr j).card
    have hperm := dirTuple_perm_coverDirList r
    have hlen : multiIndexLen α + multiIndexLen β = d := by
      have hl := hperm.length_eq
      rw [List.length_ofFn, coverDirList_length] at hl
      exact hl.symm
    have hm_val : M (fun u ↦ dirOfSum (r u)) =
        partialDerivTorusEuclid α β g (torusMk τ, x) := by
      have h1 := (TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv
        (ContDiff.of_le g.smooth (by simp)) (fun u ↦ dirOfSum (r u)) (τ, x)).symm
      have h2 := congr_fun (hperm.iteratedFDerivAlong_eq (ContDiff.of_le g.smooth le_rfl)
        (by simp)) (τ, x)
      have h3 := congr_fun (liftTorusEuclid_partialDerivTorusEuclid g.smooth α β) (τ, x)
      rw [liftTorusEuclid_apply] at h3
      exact h1.trans (h2.trans h3.symm)
    rw [hm_val, mul_comm]
    have hsem : ‖partialDerivTorusEuclid α β g (torusMk τ, x)‖ ≤ gradedSeminorm m n d g :=
      (norm_partialDerivTorusEuclid_le_schwartzTorusSeminorm α β g (torusMk τ) x).trans
        (schwartzTorusSeminorm_le_gradedSeminorm (by rw [multiIndexLen_zero, add_zero, hlen]) g)
    have hprod_coord : ∏ u : Fin d, |coordOfSum (r u) (v u)| ≤ ∏ u : Fin d, ‖v u‖ := by
      gcongr with u _; exact abs_coordOfSum_le_norm (r u) (v u)
    exact mul_le_mul hsem hprod_coord (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
      (apply_nonneg _ _)
  calc ∑ r : Fin d → Fin m ⊕ Fin n, ‖M (fun u ↦ coordOfSum (r u) (v u) • dirOfSum (r u))‖
      ≤ ∑ _r : Fin d → Fin m ⊕ Fin n, gradedSeminorm m n d g * ∏ u : Fin d, ‖v u‖ :=
        Finset.sum_le_sum fun r _ ↦ hterm r
    _ = ((m + n : ℝ) ^ d) * gradedSeminorm m n d g * ∏ u : Fin d, ‖v u‖ := by
        simp [Finset.sum_const, Fintype.card_sum, nsmul_eq_mul, mul_assoc]

private lemma norm_pow_two_le_sum_monomial {n : ℕ} (k : ℕ) (x : Euclid n) :
    ‖x‖ ^ (2 * k) ≤
      (n : ℝ) ^ k * ∑ γ ∈ Fintype.piFinset (fun _ : Fin n ↦ Finset.range (2 * k + 1)),
        |euclidMonomial γ x| := by
  by_cases hk : k = 0
  · subst hk
    have hmem : (0 : Fin n → ℕ) ∈ Fintype.piFinset (fun _ : Fin n ↦ Finset.range 1) := by
      rw [Fintype.mem_piFinset]; intro i; simp
    have hle := Finset.single_le_sum (f := fun γ : Fin n → ℕ ↦ |euclidMonomial γ x|)
      (fun γ _ ↦ abs_nonneg (euclidMonomial γ x)) hmem
    simpa using hle
  · have hn_or : n = 0 ∨ 0 < n := Nat.eq_zero_or_pos n
    rcases hn_or with rfl | hn_pos
    · have hx0 : x = 0 := Subsingleton.elim x 0
      rw [hx0, norm_zero, zero_pow (by omega)]; positivity
    · have hsq : ‖x‖ ^ 2 = ∑ j : Fin n, |x j| ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [sq_abs]
      have hmax : ∃ j₀ : Fin n, ∀ j : Fin n, |x j| ≤ |x j₀| := by
        let f : Fin n → ℝ := fun j ↦ |x j|
        obtain ⟨j₀, _, hj₀⟩ := Finset.exists_max_image Finset.univ f
          ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩
        exact ⟨j₀, fun j ↦ hj₀ j (Finset.mem_univ j)⟩
      obtain ⟨j₀, hj₀⟩ := hmax
      have hnorm_sq_le : ‖x‖ ^ 2 ≤ (n : ℝ) * |x j₀| ^ 2 := by
        rw [hsq]
        calc ∑ j : Fin n, |x j| ^ 2 ≤ ∑ _j : Fin n, |x j₀| ^ 2 := by
              refine Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (abs_nonneg _) (hj₀ j) 2
          _ = (n : ℝ) * |x j₀| ^ 2 := by simp [nsmul_eq_mul]
      have hpow : ‖x‖ ^ (2 * k) ≤ (n : ℝ) ^ k * |x j₀| ^ (2 * k) := by
        rw [pow_mul, pow_mul, ← mul_pow]
        exact pow_le_pow_left₀ (by positivity) hnorm_sq_le k
      refine hpow.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      let γ₀ : Fin n → ℕ := Pi.single j₀ (2 * k)
      have hmem : γ₀ ∈ Fintype.piFinset (fun _ : Fin n ↦ Finset.range (2 * k + 1)) := by
        rw [Fintype.mem_piFinset]
        intro j; rw [Finset.mem_range]
        by_cases hj : j = j₀
        · subst hj; simp [γ₀]
        · simp [γ₀, Pi.single_eq_of_ne hj]
      have hmon : |euclidMonomial γ₀ x| = |x j₀| ^ (2 * k) := by
        rw [euclidMonomial_def, Finset.prod_eq_single j₀]
        · simp [γ₀, abs_pow]
        · intro j _ hj; simp [γ₀, Pi.single_eq_of_ne hj]
        · intro h; exact (h (Finset.mem_univ j₀)).elim
      rw [← hmon]
      exact Finset.single_le_sum (fun γ _ ↦ abs_nonneg (euclidMonomial γ x)) hmem

/-- General norm-power bound on Euclidean space: for every $k \in \mathbb{N}$ and
$x \in \mathbb{R}^n$, $\|x\|^k \le 1 + \|x\|^{2k}$ is controlled by finite sums of $|x^\gamma|$. -/
theorem norm_pow_le_one_add_sum_monomial {n : ℕ} (k : ℕ) (x : Euclid n) :
    ‖x‖ ^ k ≤
      (1 + (n : ℝ) ^ k) *
        ∑ γ ∈ Fintype.piFinset (fun _ : Fin n ↦ Finset.range (2 * k + 1)),
          |euclidMonomial γ x| := by
  have h1 : ‖x‖ ^ k ≤ 1 + ‖x‖ ^ (2 * k) := by
    by_cases hx : ‖x‖ ≤ 1
    · calc ‖x‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg x) hx
        _ ≤ 1 + ‖x‖ ^ (2 * k) := le_add_of_nonneg_right (by positivity)
    · push Not at hx
      have : ‖x‖ ^ k ≤ ‖x‖ ^ (2 * k) := pow_le_pow_right₀ hx.le (by omega)
      linarith
  have hzero : (1 : ℝ) ≤ ∑ γ ∈ Fintype.piFinset (fun _ : Fin n ↦ Finset.range (2 * k + 1)),
      |euclidMonomial γ x| := by
    have hmem : (0 : Fin n → ℕ) ∈ Fintype.piFinset (fun _ : Fin n ↦ Finset.range (2 * k + 1)) := by
      rw [Fintype.mem_piFinset]; intro i; simp
    simpa using Finset.single_le_sum (f := fun γ : Fin n → ℕ ↦ |euclidMonomial γ x|)
      (fun γ _ ↦ abs_nonneg (euclidMonomial γ x)) hmem
  have h2 := norm_pow_two_le_sum_monomial k x
  have hS_nonneg : 0 ≤ ∑ γ ∈ Fintype.piFinset (fun _ : Fin n ↦ Finset.range (2 * k + 1)),
      |euclidMonomial γ x| := Finset.sum_nonneg fun γ _ ↦ abs_nonneg (euclidMonomial γ x)
  linarith

namespace TorusEuclidSchwartz

variable {m n : ℕ}

/-- Completeness of `TorusEuclidSchwartz m n` under its Fréchet uniformity. -/
instance instCompleteSpace : CompleteSpace (TorusEuclidSchwartz m n) := by
  have : IsUniformAddGroup (TorusEuclidSchwartz m n) := instIsUniformAddGroup
  have : (uniformity (TorusEuclidSchwartz m n)).IsCountablyGenerated :=
    IsUniformAddGroup.uniformity_countably_generated
  refine UniformSpace.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hu_sem : ∀ N : ℕ, ∀ ε > 0, ∃ K : ℕ, ∀ j ≥ K, ∀ k ≥ K,
      gradedSeminorm m n N (u j - u k) < ε := fun N ε hε ↦ by
    have hball : (gradedSeminormFamily m n N).ball 0 ε ∈ 𝓝 (0 : TorusEuclidSchwartz m n) :=
      Seminorm.ball_mem_nhds (withSeminorms_graded.continuous_seminorm N) hε
    have hent : {p : TorusEuclidSchwartz m n × TorusEuclidSchwartz m n |
        p.2 - p.1 ∈ (gradedSeminormFamily m n N).ball 0 ε} ∈ 𝓤 (TorusEuclidSchwartz m n) := by
      rw [uniformity_eq_comap_nhds_zero]
      exact Filter.mem_comap.mpr ⟨_, hball, fun _ h ↦ h⟩
    obtain ⟨K, hK⟩ := cauchySeq_iff.mp hu _ hent
    refine ⟨K, fun j hj k hk ↦ ?_⟩
    simpa [Seminorm.mem_ball_zero] using hK k hk j hj
  -- Uniform Cauchy of each `d`-th Fréchet derivative of `liftTorusEuclid (u j)`
  have hderiv_cauchy : ∀ d : ℕ, ∀ p : (Fin m → ℝ) × Euclid n,
      CauchySeq (fun j ↦ iteratedFDeriv ℝ d (liftTorusEuclid (u j)) p) := fun d ⟨τ, x⟩ ↦ by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    let C : ℝ := (m + n : ℝ) ^ d + 1
    have hC : 0 < C := by positivity
    obtain ⟨K, hK⟩ := hu_sem d (ε / C) (div_pos hε hC)
    refine ⟨K, fun j hj k hk ↦ ?_⟩
    rw [dist_eq_norm]
    have hsub : iteratedFDeriv ℝ d (liftTorusEuclid (u j)) (τ, x) -
        iteratedFDeriv ℝ d (liftTorusEuclid (u k)) (τ, x) =
        iteratedFDeriv ℝ d (liftTorusEuclid (u j - u k)) (τ, x) := by
      have hrew : liftTorusEuclid (u j - u k) =
          liftTorusEuclid (u j) - liftTorusEuclid (u k) := rfl
      rw [hrew, iteratedFDeriv_sub_apply ((u j).smooth.contDiffAt.of_le (by simp))
        ((u k).smooth.contDiffAt.of_le (by simp))]
    rw [hsub]
    calc ‖iteratedFDeriv ℝ d (liftTorusEuclid (u j - u k)) (τ, x)‖
        ≤ ((m + n : ℝ) ^ d) * gradedSeminorm m n d (u j - u k) :=
          norm_iteratedFDeriv_liftTorusEuclid_le d (u j - u k) τ x
      _ ≤ C * gradedSeminorm m n d (u j - u k) := by gcongr; linarith
      _ < C * (ε / C) := mul_lt_mul_of_pos_left (hK j hj k hk) hC
      _ = ε := mul_div_cancel₀ ε hC.ne'
  choose Q hQ using fun d p ↦ cauchySeq_tendsto_of_complete (hderiv_cauchy d p)
  have hunif_Q : ∀ d : ℕ,
      TendstoUniformly (fun j p ↦ iteratedFDeriv ℝ d (liftTorusEuclid (u j)) p) (Q d) atTop := by
    intro d
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    let C : ℝ := (m + n : ℝ) ^ d + 1
    have hC : 0 < C := by positivity
    obtain ⟨K, hK⟩ := hu_sem d (ε / (2 * C)) (div_pos hε (by positivity))
    refine Filter.eventually_atTop.mpr ⟨K, fun j hj ⟨τ, x⟩ ↦ ?_⟩
    rw [dist_eq_norm]
    have hlim_dist : Tendsto (fun k ↦
        ‖iteratedFDeriv ℝ d (liftTorusEuclid (u k)) (τ, x) -
          iteratedFDeriv ℝ d (liftTorusEuclid (u j)) (τ, x)‖) atTop
        (𝓝 ‖Q d (τ, x) - iteratedFDeriv ℝ d (liftTorusEuclid (u j)) (τ, x)‖) :=
      ((hQ d (τ, x)).sub tendsto_const_nhds).norm
    have hle : ‖Q d (τ, x) - iteratedFDeriv ℝ d (liftTorusEuclid (u j)) (τ, x)‖ ≤ ε / 2 := by
      refine le_of_tendsto hlim_dist (Filter.eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩)
      have hsub : iteratedFDeriv ℝ d (liftTorusEuclid (u k)) (τ, x) -
          iteratedFDeriv ℝ d (liftTorusEuclid (u j)) (τ, x) =
          iteratedFDeriv ℝ d (liftTorusEuclid (u k - u j)) (τ, x) := by
        have hrew : liftTorusEuclid (u k - u j) =
            liftTorusEuclid (u k) - liftTorusEuclid (u j) := rfl
        rw [hrew, iteratedFDeriv_sub_apply ((u k).smooth.contDiffAt.of_le (by simp))
          ((u j).smooth.contDiffAt.of_le (by simp))]
      rw [hsub]
      calc ‖iteratedFDeriv ℝ d (liftTorusEuclid (u k - u j)) (τ, x)‖
          ≤ C * gradedSeminorm m n d (u k - u j) :=
            (norm_iteratedFDeriv_liftTorusEuclid_le d (u k - u j) τ x).trans
              (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (apply_nonneg _ _))
        _ ≤ C * (ε / (2 * C)) := mul_le_mul_of_nonneg_left (hK k hk j hj).le hC.le
        _ = ε / 2 := by field_simp [hC.ne']
    linarith
  have hpt_cauchy : ∀ q : Torus m × Euclid n, CauchySeq (fun j ↦ u j q) := fun ⟨t, x⟩ ↦ by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨K, hK⟩ := hu_sem 0 ε hε
    refine ⟨K, fun j hj k hk ↦ ?_⟩
    rw [dist_eq_norm]
    exact ((norm_apply_le_schwartzTorusSeminorm (u j - u k) t x).trans
      (schwartzTorusSeminorm_le_gradedSeminorm (by simp) (u j - u k))).trans_lt (hK j hj k hk)
  choose f₀ hf₀ using fun q ↦ cauchySeq_tendsto_of_complete (hpt_cauchy q)
  have hlift_lim : ∀ p : (Fin m → ℝ) × Euclid n,
      Tendsto (fun j ↦ liftTorusEuclid (u j) p) atTop (𝓝 (liftTorusEuclid f₀ p)) :=
    fun ⟨τ, x⟩ ↦ hf₀ (torusMk τ, x)
  have hft : HasFTaylorSeriesUpTo (⊤ : ℕ∞) (liftTorusEuclid f₀) (fun p d ↦ Q d p) :=
    HasFTaylorSeriesUpTo.of_tendstoLocallyUniformly
      (fun j ↦ ((u j).smooth.of_le (by simp)).ftaylorSeries)
      (fun d _ ↦ (hunif_Q d).tendstoLocallyUniformly) hlift_lim
  have hf₀_smooth : IsSmoothTorusEuclid f₀ := by
    rw [isSmoothTorusEuclid_def]
    exact contDiff_infty.mpr fun d ↦ (hft.contDiff.of_le (mod_cast le_top))
  have hpderiv_lim : ∀ (α : Fin m → ℕ) (β : Fin n → ℕ) (t : Torus m) (x : Euclid n),
      Tendsto (fun j ↦ partialDerivTorusEuclid α β (u j) (t, x)) atTop
        (𝓝 (partialDerivTorusEuclid α β f₀ (t, x))) := fun α β t x ↦ by
    obtain ⟨τ, rfl⟩ := surjective_torusMk t
    set L := coverDirList (m := m) (n := n) α β
    have hval_eq : ∀ (g : Torus m × Euclid n → ℂ), IsSmoothTorusEuclid g →
        partialDerivTorusEuclid α β g (torusMk τ, x) =
          iteratedFDeriv ℝ L.length (liftTorusEuclid g) (τ, x) (fun r ↦ L.get r) := fun g hg ↦ by
      have h1 := congr_fun (liftTorusEuclid_partialDerivTorusEuclid hg α β) (τ, x)
      rw [liftTorusEuclid_apply] at h1; rw [h1]
      change TauCeti.iteratedFDerivAlong ℝ L (liftTorusEuclid g) (τ, x) = _
      conv_lhs => rw [(List.ofFn_get L).symm]
      exact TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv (ContDiff.of_le hg (by simp))
        (fun r ↦ L.get r) (τ, x)
    simp_rw [hval_eq _ (u _).smooth, hval_eq f₀ hf₀_smooth]
    have hQ_eq : Q L.length (τ, x) = iteratedFDeriv ℝ L.length (liftTorusEuclid f₀) (τ, x) :=
      hft.eq_iteratedFDeriv (m := L.length) (by exact_mod_cast le_top) (τ, x)
    have heval : Continuous (fun M : ((Fin m → ℝ) × Euclid n) [×L.length]→L[ℝ] ℂ ↦
        M (fun r ↦ L.get r)) := continuous_eval_const _
    rw [← hQ_eq]
    exact (heval.tendsto _).comp (hQ L.length (τ, x))
  have hdecay : ∀ (α : Fin m → ℕ) (β γ : Fin n → ℕ),
      ∃ C : ℝ, ∀ (t : Torus m) (x : Euclid n),
        |euclidMonomial γ x| * ‖partialDerivTorusEuclid α β f₀ (t, x)‖ ≤ C := fun α β γ ↦ by
    let N := multiIndexLen α + multiIndexLen β + multiIndexLen γ
    obtain ⟨K, hK⟩ := hu_sem N 1 zero_lt_one
    refine ⟨gradedSeminorm m n N (u K) + 1, fun t x ↦ ?_⟩
    have hlim_w : Tendsto (fun j ↦
        |euclidMonomial γ x| * ‖partialDerivTorusEuclid α β (u j) (t, x)‖) atTop
        (𝓝 (|euclidMonomial γ x| * ‖partialDerivTorusEuclid α β f₀ (t, x)‖)) :=
      ((hpderiv_lim α β t x).norm).const_mul _
    refine le_of_tendsto hlim_w (Filter.eventually_atTop.mpr ⟨K, fun j hj ↦ ?_⟩)
    have htri : |euclidMonomial γ x| * ‖partialDerivTorusEuclid α β (u j) (t, x)‖ ≤
        gradedSeminorm m n N (u K) + gradedSeminorm m n N (u j - u K) := by
      have hrew : (u j : TorusEuclidSchwartz m n) = u K + (u j - u K) := by abel
      calc |euclidMonomial γ x| * ‖partialDerivTorusEuclid α β (u j) (t, x)‖
          ≤ schwartzTorusSeminorm m n α β γ (u j) := le_schwartzTorusSeminorm α β γ (u j) t x
        _ ≤ gradedSeminorm m n N (u j) := schwartzTorusSeminorm_le_gradedSeminorm le_rfl (u j)
        _ = gradedSeminorm m n N (u K + (u j - u K)) := by rw [← hrew]
        _ ≤ gradedSeminorm m n N (u K) + gradedSeminorm m n N (u j - u K) :=
            map_add_le_add _ _ _
    linarith [hK j hj K le_rfl]
  let F₀ : TorusEuclidSchwartz m n := ⟨f₀, hf₀_smooth, hdecay⟩
  refine ⟨F₀, (withSeminorms_individual.tendsto_nhds u F₀).mpr fun ⟨α, β, γ⟩ ε hε ↦ ?_⟩
  let N := multiIndexLen α + multiIndexLen β + multiIndexLen γ
  obtain ⟨K, hK⟩ := hu_sem N (ε / 2) (half_pos hε)
  refine Filter.eventually_atTop.mpr ⟨K, fun j hj ↦ ?_⟩
  have hle : schwartzTorusSeminorm m n α β γ (u j - F₀) ≤ ε / 2 := by
    refine schwartzTorusSeminorm_le_bound α β γ (u j - F₀) (half_pos hε).le fun t x ↦ ?_
    have hlim_sub : Tendsto (fun k ↦
        |euclidMonomial γ x| * ‖partialDerivTorusEuclid α β (u j - u k) (t, x)‖) atTop
        (𝓝 (|euclidMonomial γ x| * ‖partialDerivTorusEuclid α β (u j - F₀) (t, x)‖)) := by
      have h1 : ∀ k, partialDerivTorusEuclid α β (u j - u k) (t, x) =
          partialDerivTorusEuclid α β (u j) (t, x) - partialDerivTorusEuclid α β (u k) (t, x) :=
        fun k ↦ congr_fun (partialDerivTorusEuclid_sub (u j).smooth (u k).smooth α β) (t, x)
      have h2 : partialDerivTorusEuclid α β (u j - F₀) (t, x) =
          partialDerivTorusEuclid α β (u j) (t, x) - partialDerivTorusEuclid α β F₀ (t, x) :=
        congr_fun (partialDerivTorusEuclid_sub (u j).smooth F₀.smooth α β) (t, x)
      simp_rw [h1, h2]
      exact ((tendsto_const_nhds.sub (hpderiv_lim α β t x)).norm).const_mul _
    refine le_of_tendsto hlim_sub (Filter.eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩)
    exact ((le_schwartzTorusSeminorm α β γ (u j - u k) t x).trans
      (schwartzTorusSeminorm_le_gradedSeminorm le_rfl (u j - u k))).trans (hK j hj k hk).le
  linarith

/-- `TorusEuclidSchwartz m n` is a complex Fréchet space. -/
instance instIsFrechetSpace : IsFrechetSpace ℂ (TorusEuclidSchwartz m n) :=
  IsFrechetSpace.of_withSeminorms (withSeminorms_graded (m := m) (n := n))

theorem isFrechetSpace : IsFrechetSpace ℂ (TorusEuclidSchwartz m n) := inferInstance

end TorusEuclidSchwartz


end

end Papers.arxiv_2306_15578

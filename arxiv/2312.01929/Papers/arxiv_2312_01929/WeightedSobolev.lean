module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pritpal Matharu, Bartosz Protas,
   "Adjoint-Based Enforcement of State Constraints in PDE Optimization Problems",
   arXiv:2312.01929 (v2), https://arxiv.org/abs/2312.01929v2, DOI:
   https://doi.org/10.1016/j.jcp.2024.113298. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Analysis.Sobolev.Wkp.Classical

/-!
# Time-Average Functional and Length-Scale Weighted Sobolev Spaces

This module formalizes the one-dimensional time-average functional and length-scale weighted
Sobolev Hilbert spaces $H^p(a, b; \ell)$ used in PDE-constrained optimization
(`arXiv:2312.01929v2`, Section 2.1):

1. **Time-average functional** (`timeAvg`):
   $[f]_T = T^{-1} \int_0^T f(t)\,dt$ with linearity, normalization on constants, positivity,
   and strict positivity on continuous nonnegative profiles.
2. **Scalar 1D weak derivatives** (`evalOneIteratedGradientL`, `wkpScalarDerivL`): isometric
   scalar evaluation of 1D iterated gradients and continuous linear extraction of the $q$-th
   scalar weak derivative ($0 \le q \le p$) in $L^2(a, b)$.
3. **Length-scale weighted Sobolev spaces** (`WeightedHp`): wrapped `TauCeti.Wkp` Hilbert space
   with inner product $\sum_{q=0}^p \ell_q^{2q} \langle D^q z_1, D^q z_2 \rangle_{L^2(a, b)}$ for
   positive length scales $\ell_q > 0$, completeness, positive length-scale norm equivalence
   (`weightedHpChangeScaleCLE`, `norm_weightedHpChangeScaleCLE_bounds`), and smooth embeddings
   (`ofContDiffOnWeightedHp`, `ofContDiffWeightedHp`).

## Main declarations

* `timeAvg`, `timeAvg_const`, `timeAvg_add`, `timeAvg_nonneg`, `timeAvg_pos`: time-average
  functional on $[0, T]$.
* `evalOneIteratedGradientL`, `wkpScalarDerivL`, `sum_norm_wkpScalarDerivL_sq`: 1D weak scalar
  derivatives in $L^2(a, b)$.
* `WeightedHp`, `weightedHpToWkpCLE`, `weightedHpChangeScaleCLE`,
  `norm_weightedHpChangeScaleCLE_bounds`, `ofContDiffOnWeightedHp`, `ofContDiffWeightedHp`:
  length-scale weighted Sobolev spaces $H^p(a, b; \ell)$ under standard Lean axioms.

## Source correspondence

* `mp23a_v14x.tex` (`arXiv:2312.01929v2`):
  Section 2.1.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2312_01929

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal InnerProductSpace Matrix Topology

/-! ### Section 1: Time-Average Functional $[f]_T$ -/

section TimeAvg

/-- Time average $[f]_T := T^{-1} \int_0^T f(t)\,dt$ of a scalar profile $f : \mathbb{R} \to
\mathbb{R}$ over $[0, T]$. -/
def timeAvg (T : ℝ) (f : ℝ → ℝ) : ℝ := T⁻¹ * ∫ t in (0 : ℝ)..T, f t

theorem timeAvg_def (T : ℝ) (f : ℝ → ℝ) : timeAvg T f = T⁻¹ * ∫ t in (0 : ℝ)..T, f t := by rfl

@[simp, grind =]
theorem timeAvg_zero_fun (T : ℝ) : timeAvg T (fun _ ↦ 0) = 0 := by simp [timeAvg_def]

/-- The time average of a constant function $c$ over $[0, T]$ ($T > 0$) equals $c$. -/
@[simp]
theorem timeAvg_const {T : ℝ} (hT : 0 < T) (c : ℝ) : timeAvg T (fun _ ↦ c) = c := by
  rw [timeAvg_def, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    inv_mul_cancel_left₀ hT.ne']

/-- Linearity of `timeAvg` over addition of interval-integrable functions on $[0, T]$. -/
theorem timeAvg_add {T : ℝ} {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 T) (hg : IntervalIntegrable g volume 0 T) :
    timeAvg T (fun t ↦ f t + g t) = timeAvg T f + timeAvg T g := by
  rw [timeAvg_def, timeAvg_def, timeAvg_def, intervalIntegral.integral_add hf hg, mul_add]

@[simp]
theorem timeAvg_smul (T c : ℝ) (f : ℝ → ℝ) :
    timeAvg T (fun t ↦ c * f t) = c * timeAvg T f := by
  rw [timeAvg_def, timeAvg_def, intervalIntegral.integral_const_mul, mul_left_comm]

@[simp]
theorem timeAvg_neg (T : ℝ) (f : ℝ → ℝ) : timeAvg T (fun t ↦ -f t) = -timeAvg T f := by
  rw [timeAvg_def, timeAvg_def, intervalIntegral.integral_neg, mul_neg]

/-- Linearity of `timeAvg` over subtraction of interval-integrable functions on $[0, T]$. -/
theorem timeAvg_sub {T : ℝ} {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 T) (hg : IntervalIntegrable g volume 0 T) :
    timeAvg T (fun t ↦ f t - g t) = timeAvg T f - timeAvg T g := by
  rw [timeAvg_def, timeAvg_def, timeAvg_def, intervalIntegral.integral_sub hf hg, mul_sub]

/-- Nonnegativity of `timeAvg` for $T \ge 0$ and a function nonnegative on $[0, T]$. -/
theorem timeAvg_nonneg {T : ℝ} (hT : 0 ≤ T) {f : ℝ → ℝ}
    (hf : ∀ t ∈ Icc 0 T, 0 ≤ f t) : 0 ≤ timeAvg T f :=
  (timeAvg_def T f).symm ▸ mul_nonneg (inv_nonneg.2 hT) (intervalIntegral.integral_nonneg hT hf)

/-- Strict positivity of `timeAvg` on $[0, T]$ ($T > 0$) for a continuous nonnegative function
that is strictly positive at some point of $[0, T]$. -/
theorem timeAvg_pos {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hfc : ContinuousOn f (Icc 0 T)) (hf0 : ∀ t ∈ Icc 0 T, 0 ≤ f t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 T) (hft₀ : 0 < f t₀) : 0 < timeAvg T f := by
  rw [timeAvg_def]
  refine mul_pos (inv_pos.2 hT) ?_
  simpa using intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hT
    continuousOn_const hfc (fun t ht ↦ hf0 t (Ioc_subset_Icc_self ht)) ⟨t₀, ht₀, hft₀⟩

end TimeAvg

/-! ### Section 2: 1D Weak Scalar Derivatives and Length-Scale Weighted Sobolev Spaces -/

section WeightedSobolev

/-- Continuous linear evaluation of a 1D iterated gradient `TauCeti.IteratedGradient ℝ j` along
the unit direction `1 : ℝ` in every slot. -/
def evalOneIteratedGradientL : (j : ℕ) → TauCeti.IteratedGradient ℝ j →L[ℝ] ℝ
  | 0 => ContinuousLinearMap.id ℝ ℝ
  | j + 1 => (evalOneIteratedGradientL j).comp
      (ContinuousLinearMap.apply ℝ (TauCeti.IteratedGradient ℝ j) 1)

theorem evalOneIteratedGradientL_zero (x : TauCeti.IteratedGradient ℝ 0) :
    evalOneIteratedGradientL 0 x = x := by rfl

theorem evalOneIteratedGradientL_succ (j : ℕ) (A : TauCeti.IteratedGradient ℝ (j + 1)) :
    evalOneIteratedGradientL (j + 1) A = evalOneIteratedGradientL j (A 1) := by rfl

private theorem norm_clm_real_apply_one {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : ℝ →L[ℝ] F) : ‖A 1‖ = ‖A‖ := by
  refine le_antisymm (by simpa using A.le_opNorm 1) ?_
  refine ContinuousLinearMap.opNorm_le_bound A (norm_nonneg (A 1)) fun x ↦ ?_
  have hx : A x = x • A 1 := by simpa using A.map_smul x (1 : ℝ)
  rw [hx, norm_smul, mul_comm]

/-- On $\mathbb{R}$, evaluating a `TauCeti.IteratedGradient ℝ j` iteratively at `1` preserves the
operator norm isometrically. -/
theorem norm_evalOneIteratedGradientL (j : ℕ) (A : TauCeti.IteratedGradient ℝ j) :
    ‖evalOneIteratedGradientL j A‖ = ‖A‖ := by
  induction j with
  | zero => rfl
  | succ j ih => rw [evalOneIteratedGradientL_succ, ih]; exact norm_clm_real_apply_one A

private theorem norm_compLpL_evalOneIteratedGradientL {μ : Measure ℝ} (j : ℕ)
    (F : Lp (TauCeti.IteratedGradient ℝ j) 2 μ) :
    ‖(evalOneIteratedGradientL j).compLpL 2 μ F‖ = ‖F‖ := by
  rw [Lp.norm_def, Lp.norm_def]; congr 1
  refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
  filter_upwards [(evalOneIteratedGradientL j).coeFn_compLpL F] with x hx
  rw [hx, norm_evalOneIteratedGradientL]

private theorem evalOneIteratedGradientL_iteratedGradientChain :
    ∀ (j : ℕ) {f : ℝ → ℝ} {x : ℝ}, ContDiffAt ℝ (j + 1 : ℕ) f x →
      evalOneIteratedGradientL j (TauCeti.iteratedGradientChain f j x) =
        iteratedDeriv (j + 1) f x
  | 0, f, x, _ => by
    rw [TauCeti.iteratedGradientChain_zero, evalOneIteratedGradientL_zero, iteratedDeriv_one]
    have h1 : ⟪_root_.gradient f x, (1 : ℝ)⟫_ℝ = fderiv ℝ f x 1 := by
      rw [gradient, InnerProductSpace.toDual_symm_apply]
    have h2 : ⟪_root_.gradient f x, (1 : ℝ)⟫_ℝ = _root_.gradient f x := by simp
    rw [← h2, h1, ← deriv]
  | j + 1, f, x, hf => by
    rw [TauCeti.iteratedGradientChain_succ, evalOneIteratedGradientL_succ, iteratedDeriv_succ]
    have hchain : DifferentiableAt ℝ (TauCeti.iteratedGradientChain f j) x :=
      (TauCeti.contDiffAt_iteratedGradientChain hf j (m := 1)
        (by exact_mod_cast (by omega : 1 + j + 1 ≤ j + 2))).differentiableAt (by simp)
    have hcomp : HasDerivAt
        (fun y ↦ evalOneIteratedGradientL j (TauCeti.iteratedGradientChain f j y))
        (evalOneIteratedGradientL j (fderiv ℝ (TauCeti.iteratedGradientChain f j) x 1)) x :=
      ((evalOneIteratedGradientL j).hasFDerivAt.comp x hchain.hasFDerivAt).hasDerivAt
    have hev : (fun y ↦ evalOneIteratedGradientL j (TauCeti.iteratedGradientChain f j y))
        =ᶠ[𝓝 x] iteratedDeriv (j + 1) f := by
      filter_upwards [hf.eventually (by simp)] with y hy
      exact evalOneIteratedGradientL_iteratedGradientChain j
        (hy.of_le (by exact_mod_cast (by omega : j + 1 ≤ j + 2)))
    exact (hcomp.congr_of_eventuallyEq hev.symm).deriv.symm

/-- Continuous linear extraction of the $q$-th scalar weak derivative ($0 \le q \le p$) of an
element of `TauCeti.Wkp volume ⟨Set.Ioo a b, isOpen_Ioo⟩ 2 p` into $L^2(a, b)$. -/
def wkpScalarDerivL (a b : ℝ) : (p : ℕ) → Fin (p + 1) →
    TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 p →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo a b))
  | 0 => fun _ ↦ TauCeti.Wkp.valueL 0
  | p + 1 => Fin.lastCases
      (((evalOneIteratedGradientL p).compLpL 2 (volume.restrict (Ioo a b))).comp
        (TauCeti.Wkp.iteratedGradientL p))
      (fun i ↦ (wkpScalarDerivL a b p i).comp (TauCeti.Wkp.lowerOrderL p))

theorem wkpScalarDerivL_zero_zero (a b : ℝ) :
    wkpScalarDerivL a b 0 0 = TauCeti.Wkp.valueL 0 := by rfl

theorem wkpScalarDerivL_succ_last (a b : ℝ) (p : ℕ)
    (u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 (p + 1)) :
    wkpScalarDerivL a b (p + 1) (Fin.last (p + 1)) u =
      (evalOneIteratedGradientL p).compLpL 2 (volume.restrict (Ioo a b))
        (TauCeti.Wkp.iteratedGradient p u) := by
  simp only [wkpScalarDerivL, Fin.lastCases_last, ContinuousLinearMap.coe_comp, Function.comp_apply]
  rw [TauCeti.Wkp.iteratedGradientL_apply]

theorem wkpScalarDerivL_succ_castSucc (a b : ℝ) (p : ℕ) (i : Fin (p + 1))
    (u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 (p + 1)) :
    wkpScalarDerivL a b (p + 1) i.castSucc u =
      wkpScalarDerivL a b p i (TauCeti.Wkp.lowerOrder p u) := by
  simp only [wkpScalarDerivL, Fin.lastCases_castSucc, ContinuousLinearMap.coe_comp,
    Function.comp_apply]
  rw [TauCeti.Wkp.lowerOrderL_apply]

/-- At derivative index $q = 0$, `wkpScalarDerivL` extracts the $L^2(a, b)$ value component
`TauCeti.Wkp.value p u`. -/
@[simp, grind =]
theorem wkpScalarDerivL_zero_apply (a b : ℝ) :
    ∀ (p : ℕ) (u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 p),
      wkpScalarDerivL a b p 0 u = TauCeti.Wkp.value p u
  | 0, u => by rw [wkpScalarDerivL_zero_zero, TauCeti.Wkp.valueL_apply]
  | p + 1, u => by
    rw [show (0 : Fin (p + 2)) = (0 : Fin (p + 1)).castSucc from rfl,
      wkpScalarDerivL_succ_castSucc, wkpScalarDerivL_zero_apply a b p, TauCeti.Wkp.value_succ]

/-- At order $p = 1$ and derivative index $q = 1$, `wkpScalarDerivL` extracts the weak gradient
`TauCeti.W1p.gradient u`. -/
theorem wkpScalarDerivL_one_one_apply (a b : ℝ)
    (u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 1) :
    wkpScalarDerivL a b 1 1 u =
      TauCeti.W1p.gradient (u : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) := by
  let u₁ : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 := u
  have h1 : (1 : Fin 2) = Fin.last 1 := rfl
  rw [h1, wkpScalarDerivL_succ_last, TauCeti.Wkp.iteratedGradient_zero]
  change (evalOneIteratedGradientL 0).compLpL 2 (volume.restrict (Ioo a b))
      (TauCeti.W1p.gradient u₁) = TauCeti.W1p.gradient u₁
  apply Lp.ext
  filter_upwards [(evalOneIteratedGradientL 0).coeFn_compLpL (μ := volume.restrict (Ioo a b))
    (TauCeti.W1p.gradient u₁)] with x hx
  rw [hx, evalOneIteratedGradientL_zero]

/-- On an open interval $(a, b) \subset \mathbb{R}$, the squared `TauCeti.Wkp` norm at exponent $2$
equals the sum of the squared $L^2(a, b)$ norms of all scalar weak derivatives up to order $p$. -/
theorem sum_norm_wkpScalarDerivL_sq (a b : ℝ) :
    ∀ (p : ℕ) (u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 p),
      ∑ q : Fin (p + 1), ‖wkpScalarDerivL a b p q u‖ ^ 2 = ‖u‖ ^ 2
  | 0, u => by rw [Fin.sum_univ_one, wkpScalarDerivL_zero_apply, TauCeti.Wkp.value_zero]
  | p + 1, u => by
    rw [Fin.sum_univ_castSucc, wkpScalarDerivL_succ_last, norm_compLpL_evalOneIteratedGradientL]
    have hsum : ∑ i : Fin (p + 1), ‖wkpScalarDerivL a b (p + 1) i.castSucc u‖ ^ 2 =
        ∑ i : Fin (p + 1), ‖wkpScalarDerivL a b p i (TauCeti.Wkp.lowerOrder p u)‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [wkpScalarDerivL_succ_castSucc]
    rw [hsum, sum_norm_wkpScalarDerivL_sq a b p (TauCeti.Wkp.lowerOrder p u),
      TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq p u]

/-- The one-dimensional length-scale weighted Sobolev space $H^p(a, b; \ell)$ wrapping
`TauCeti.Wkp volume ⟨Set.Ioo a b, isOpen_Ioo⟩ 2 p` with length-scale parameters
$\ell : \mathrm{Fin}(p + 1) \to \mathbb{R}$. -/
@[ext]
structure WeightedHp (a b : ℝ) (p : ℕ) (ℓ : Fin (p + 1) → ℝ) where
  /-- Underlying `TauCeti.Wkp` Sobolev element on $(a, b)$. -/
  toWkp : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 p

namespace WeightedHp

section Algebraic

variable {a b : ℝ} {p : ℕ} {ℓ : Fin (p + 1) → ℝ}

/-- Wrap an element of `TauCeti.Wkp volume ⟨Set.Ioo a b, isOpen_Ioo⟩ 2 p` into
`WeightedHp a b p ℓ`. -/
@[expose] def ofWkp (u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 p) : WeightedHp a b p ℓ := ⟨u⟩

@[simp, grind =]
theorem toWkp_ofWkp (u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 p) :
    (ofWkp (ℓ := ℓ) u).toWkp = u := rfl

@[simp, grind =]
theorem ofWkp_toWkp (z : WeightedHp a b p ℓ) : ofWkp z.toWkp = z := rfl

theorem toWkp_injective :
    Function.Injective (toWkp : WeightedHp a b p ℓ →
      TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 p) :=
  fun _ _ ↦ WeightedHp.ext

instance : Zero (WeightedHp a b p ℓ) := ⟨⟨0⟩⟩
instance : Add (WeightedHp a b p ℓ) := ⟨fun z₁ z₂ ↦ ⟨z₁.toWkp + z₂.toWkp⟩⟩
instance : Neg (WeightedHp a b p ℓ) := ⟨fun z ↦ ⟨-z.toWkp⟩⟩
instance : Sub (WeightedHp a b p ℓ) := ⟨fun z₁ z₂ ↦ ⟨z₁.toWkp - z₂.toWkp⟩⟩
instance : SMul ℝ (WeightedHp a b p ℓ) := ⟨fun c z ↦ ⟨c • z.toWkp⟩⟩
instance : SMul ℕ (WeightedHp a b p ℓ) := ⟨fun n z ↦ ⟨n • z.toWkp⟩⟩
instance : SMul ℤ (WeightedHp a b p ℓ) := ⟨fun n z ↦ ⟨n • z.toWkp⟩⟩

@[simp, grind =] theorem toWkp_zero : (0 : WeightedHp a b p ℓ).toWkp = 0 := rfl
@[simp, grind =] theorem toWkp_add (z₁ z₂ : WeightedHp a b p ℓ) :
    (z₁ + z₂).toWkp = z₁.toWkp + z₂.toWkp := rfl
@[simp, grind =] theorem toWkp_neg (z : WeightedHp a b p ℓ) : (-z).toWkp = -z.toWkp := rfl
@[simp, grind =] theorem toWkp_sub (z₁ z₂ : WeightedHp a b p ℓ) :
    (z₁ - z₂).toWkp = z₁.toWkp - z₂.toWkp := rfl
@[simp, grind =] theorem toWkp_smul (c : ℝ) (z : WeightedHp a b p ℓ) :
    (c • z).toWkp = c • z.toWkp := rfl
@[simp, grind =] theorem ofWkp_zero : (ofWkp (a := a) (b := b) (p := p) (ℓ := ℓ) 0) = 0 := rfl
@[simp, grind =] theorem ofWkp_add (u v : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 p) :
    ofWkp (ℓ := ℓ) (u + v) = ofWkp u + ofWkp v := rfl
@[simp, grind =] theorem ofWkp_neg (u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 p) :
    ofWkp (ℓ := ℓ) (-u) = -ofWkp u := rfl
@[simp, grind =] theorem ofWkp_sub (u v : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 p) :
    ofWkp (ℓ := ℓ) (u - v) = ofWkp u - ofWkp v := rfl
@[simp, grind =] theorem ofWkp_smul (c : ℝ) (u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 p) :
    ofWkp (ℓ := ℓ) (c • u) = c • ofWkp u := rfl

instance : AddCommGroup (WeightedHp a b p ℓ) :=
  toWkp_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance : Module ℝ (WeightedHp a b p ℓ) :=
  toWkp_injective.module ℝ ⟨⟨toWkp, rfl⟩, fun _ _ ↦ rfl⟩ fun _ _ ↦ rfl

/-- Canonical linear equivalence between `WeightedHp a b p ℓ` and
`TauCeti.Wkp volume ⟨Set.Ioo a b, isOpen_Ioo⟩ 2 p`. -/
@[expose] def toWkpLinearEquiv (a b : ℝ) (p : ℕ) (ℓ : Fin (p + 1) → ℝ) :
    WeightedHp a b p ℓ ≃ₗ[ℝ] TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 p where
  toFun := toWkp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun := ofWkp
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem toWkpLinearEquiv_apply (z : WeightedHp a b p ℓ) :
    toWkpLinearEquiv a b p ℓ z = z.toWkp := by rfl

@[simp, grind =]
theorem toWkpLinearEquiv_symm_apply (u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 p) :
    (toWkpLinearEquiv a b p ℓ).symm u = ofWkp u := by rfl

/-- Linear embedding of `WeightedHp a b p ℓ` into the $\ell^2$-product of $L^2(a, b)$ spaces
sending $z$ to $(\ell_q^q D^q z)_{0 \le q \le p}$. -/
@[expose] def jetLinearMap (a b : ℝ) (p : ℕ) (ℓ : Fin (p + 1) → ℝ) :
    WeightedHp a b p ℓ →ₗ[ℝ] PiLp 2 (fun _ : Fin (p + 1) ↦ Lp ℝ 2 (volume.restrict (Ioo a b))) where
  toFun z := WithLp.toLp 2 fun q ↦ (ℓ q) ^ (q : ℕ) • wkpScalarDerivL a b p q z.toWkp
  map_add' _ _ := by ext q; simp [map_add, smul_add]
  map_smul' c _ := by ext q; simp [map_smul, smul_comm ((ℓ q) ^ (q : ℕ)) c]

theorem jetLinearMap_injective : Function.Injective (jetLinearMap a b p ℓ) := by
  intro z₁ z₂ h
  have h0 : (jetLinearMap a b p ℓ z₁).ofLp 0 = (jetLinearMap a b p ℓ z₂).ofLp 0 := by rw [h]
  simp only [jetLinearMap, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, Fin.val_zero,
    pow_zero, one_smul, wkpScalarDerivL_zero_apply] at h0
  exact WeightedHp.ext (TauCeti.Wkp.ext p h0)

end Algebraic

section Hilbert

variable {a b : ℝ} {p : ℕ} {ℓ : Fin (p + 1) → ℝ}

@[instance_reducible] instance instNormedAddCommGroup :
    NormedAddCommGroup (WeightedHp a b p ℓ) :=
  NormedAddCommGroup.induced _ _ (jetLinearMap a b p ℓ) jetLinearMap_injective

@[instance_reducible] instance instNormedSpace :
    NormedSpace ℝ (WeightedHp a b p ℓ) :=
  NormedSpace.induced ℝ _ _ (jetLinearMap a b p ℓ)

@[instance_reducible] instance instInnerProductSpace :
    InnerProductSpace ℝ (WeightedHp a b p ℓ) :=
  InnerProductSpace.induced (jetLinearMap a b p ℓ)

/-- Explicit formula for the length-scale weighted Sobolev inner product on $H^p(a, b; \ell)$. -/
theorem inner_eq (z₁ z₂ : WeightedHp a b p ℓ) :
    ⟪z₁, z₂⟫_ℝ = ∑ q : Fin (p + 1),
      (ℓ q) ^ (2 * (q : ℕ)) *
        ⟪wkpScalarDerivL a b p q z₁.toWkp, wkpScalarDerivL a b p q z₂.toWkp⟫_ℝ := by
  change ⟪jetLinearMap a b p ℓ z₁, jetLinearMap a b p ℓ z₂⟫_ℝ = _
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [jetLinearMap, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp,
    inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  rw [← mul_assoc, ← sq, ← pow_mul, mul_comm (q : ℕ) 2]

/-- Squared norm identity on $H^p(a, b; \ell)$. -/
theorem norm_sq_eq (z : WeightedHp a b p ℓ) :
    ‖z‖ ^ 2 = ∑ q : Fin (p + 1),
      (ℓ q) ^ (2 * (q : ℕ)) * ‖wkpScalarDerivL a b p q z.toWkp‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [real_inner_self_eq_norm_sq]

/-- Minimum length-scale weight $\min_{0 \le q \le p} \ell_q^q$. -/
def minScalePow (p : ℕ) (ℓ : Fin (p + 1) → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun q : Fin (p + 1) ↦ (ℓ q) ^ (q : ℕ)

/-- Maximum length-scale weight $\max_{0 \le q \le p} \ell_q^q$. -/
def maxScalePow (p : ℕ) (ℓ : Fin (p + 1) → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun q : Fin (p + 1) ↦ (ℓ q) ^ (q : ℕ)

theorem minScalePow_pos (p : ℕ) (ℓ : Fin (p + 1) → ℝ)
    [hℓ : Fact (∀ q : Fin (p + 1), 0 < ℓ q)] : 0 < minScalePow p ℓ :=
  (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun q _ ↦ pow_pos (hℓ.out q) (q : ℕ)

theorem maxScalePow_pos (p : ℕ) (ℓ : Fin (p + 1) → ℝ)
    [Fact (∀ q : Fin (p + 1), 0 < ℓ q)] : 0 < maxScalePow p ℓ :=
  (minScalePow_pos p ℓ).trans_le <|
    (Finset.inf'_le (fun q : Fin (p + 1) ↦ (ℓ q) ^ (q : ℕ)) (Finset.mem_univ 0)).trans
      (Finset.le_sup' (fun q : Fin (p + 1) ↦ (ℓ q) ^ (q : ℕ)) (Finset.mem_univ 0))

/-- Lower norm comparison between `WeightedHp a b p ℓ` and `TauCeti.Wkp`. -/
theorem minScalePow_mul_norm_toWkp_le {a b : ℝ} (p : ℕ) (ℓ : Fin (p + 1) → ℝ)
    [Fact (∀ q : Fin (p + 1), 0 < ℓ q)] (z : WeightedHp a b p ℓ) :
    minScalePow p ℓ * ‖z.toWkp‖ ≤ ‖z‖ := by
  have hm0 : 0 ≤ minScalePow p ℓ := (minScalePow_pos p ℓ).le
  refine nonneg_le_nonneg_of_sq_le_sq (norm_nonneg z) ?_
  rw [← sq, ← sq, mul_pow, ← sum_norm_wkpScalarDerivL_sq a b p z.toWkp, Finset.mul_sum, norm_sq_eq]
  refine Finset.sum_le_sum fun q _ ↦ ?_
  have hq : minScalePow p ℓ ≤ (ℓ q) ^ (q : ℕ) :=
    Finset.inf'_le (fun i : Fin (p + 1) ↦ (ℓ i) ^ (i : ℕ)) (Finset.mem_univ q)
  have hpow : (minScalePow p ℓ) ^ 2 ≤ (ℓ q) ^ (2 * (q : ℕ)) := by
    rw [mul_comm, pow_mul]; exact pow_le_pow_left₀ hm0 hq 2
  exact mul_le_mul_of_nonneg_right hpow (sq_nonneg _)

/-- Upper norm comparison between `WeightedHp a b p ℓ` and `TauCeti.Wkp`. -/
theorem norm_le_maxScalePow_mul_norm_toWkp {a b : ℝ} (p : ℕ) (ℓ : Fin (p + 1) → ℝ)
    [hℓ : Fact (∀ q : Fin (p + 1), 0 < ℓ q)] (z : WeightedHp a b p ℓ) :
    ‖z‖ ≤ maxScalePow p ℓ * ‖z.toWkp‖ := by
  have hM0 : 0 ≤ maxScalePow p ℓ := (maxScalePow_pos p ℓ).le
  refine nonneg_le_nonneg_of_sq_le_sq (mul_nonneg hM0 (norm_nonneg _)) ?_
  rw [← sq, ← sq, mul_pow, ← sum_norm_wkpScalarDerivL_sq a b p z.toWkp, Finset.mul_sum, norm_sq_eq]
  refine Finset.sum_le_sum fun q _ ↦ ?_
  have hq : (ℓ q) ^ (q : ℕ) ≤ maxScalePow p ℓ :=
    Finset.le_sup' (fun i : Fin (p + 1) ↦ (ℓ i) ^ (i : ℕ)) (Finset.mem_univ q)
  have hpow : (ℓ q) ^ (2 * (q : ℕ)) ≤ (maxScalePow p ℓ) ^ 2 := by
    rw [mul_comm, pow_mul]; exact pow_le_pow_left₀ (pow_nonneg (hℓ.out q).le _) hq 2
  exact mul_le_mul_of_nonneg_right hpow (sq_nonneg _)

theorem norm_toWkp_le_inv_minScalePow_mul_norm {a b : ℝ} (p : ℕ) (ℓ : Fin (p + 1) → ℝ)
    [Fact (∀ q : Fin (p + 1), 0 < ℓ q)] (z : WeightedHp a b p ℓ) :
    ‖z.toWkp‖ ≤ (minScalePow p ℓ)⁻¹ * ‖z‖ :=
  (le_inv_mul_iff₀ (minScalePow_pos p ℓ)).2 (minScalePow_mul_norm_toWkp_le p ℓ z)

end Hilbert

end WeightedHp

/-- Continuous linear equivalence between $H^p(a, b; \ell)$ and
`TauCeti.Wkp volume ⟨Set.Ioo a b, isOpen_Ioo⟩ 2 p` for positive length-scale parameters. -/
@[expose] def weightedHpToWkpCLE (a b : ℝ) (p : ℕ) (ℓ : Fin (p + 1) → ℝ)
    [Fact (∀ q : Fin (p + 1), 0 < ℓ q)] :
    WeightedHp a b p ℓ ≃L[ℝ] TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 p :=
  LinearEquiv.toContinuousLinearEquivOfBounds (WeightedHp.toWkpLinearEquiv a b p ℓ)
    (WeightedHp.minScalePow p ℓ)⁻¹ (WeightedHp.maxScalePow p ℓ)
    (fun z ↦ WeightedHp.norm_toWkp_le_inv_minScalePow_mul_norm p ℓ z)
    (fun u ↦ WeightedHp.norm_le_maxScalePow_mul_norm_toWkp p ℓ (WeightedHp.ofWkp u))

@[simp, grind =]
theorem weightedHpToWkpCLE_apply (a b : ℝ) (p : ℕ) (ℓ : Fin (p + 1) → ℝ)
    [Fact (∀ q : Fin (p + 1), 0 < ℓ q)] (z : WeightedHp a b p ℓ) :
    weightedHpToWkpCLE a b p ℓ z = z.toWkp := by rfl

@[simp, grind =]
theorem weightedHpToWkpCLE_symm_apply (a b : ℝ) (p : ℕ) (ℓ : Fin (p + 1) → ℝ)
    [Fact (∀ q : Fin (p + 1), 0 < ℓ q)]
    (u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 p) :
    (weightedHpToWkpCLE a b p ℓ).symm u = WeightedHp.ofWkp u := by rfl

/-- Completeness of the length-scale weighted Sobolev Hilbert space $H^p(a, b; \ell)$ for positive
length-scale parameters. -/
instance WeightedHp.instCompleteSpace (a b : ℝ) (p : ℕ) (ℓ : Fin (p + 1) → ℝ)
    [Fact (∀ q : Fin (p + 1), 0 < ℓ q)] : CompleteSpace (WeightedHp a b p ℓ) :=
  ({ toEquiv := (weightedHpToWkpCLE a b p ℓ).toEquiv
     uniformContinuous_toFun :=
       (weightedHpToWkpCLE a b p ℓ).toContinuousLinearMap.uniformContinuous
     uniformContinuous_invFun :=
       (weightedHpToWkpCLE a b p ℓ).symm.toContinuousLinearMap.uniformContinuous } :
    WeightedHp a b p ℓ ≃ᵤ TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 p).completeSpace_iff.2
    inferInstance

/-- Continuous linear equivalence changing positive length-scale parameters from $\ell_1$ to
$\ell_2$ on $H^p(a, b; \ell)$. -/
def weightedHpChangeScaleCLE (a b : ℝ) (p : ℕ) (ℓ₁ ℓ₂ : Fin (p + 1) → ℝ)
    [Fact (∀ q : Fin (p + 1), 0 < ℓ₁ q)] [Fact (∀ q : Fin (p + 1), 0 < ℓ₂ q)] :
    WeightedHp a b p ℓ₁ ≃L[ℝ] WeightedHp a b p ℓ₂ :=
  (weightedHpToWkpCLE a b p ℓ₁).trans (weightedHpToWkpCLE a b p ℓ₂).symm

@[simp, grind =]
theorem toWkp_weightedHpChangeScaleCLE (a b : ℝ) (p : ℕ) (ℓ₁ ℓ₂ : Fin (p + 1) → ℝ)
    [Fact (∀ q : Fin (p + 1), 0 < ℓ₁ q)] [Fact (∀ q : Fin (p + 1), 0 < ℓ₂ q)]
    (z : WeightedHp a b p ℓ₁) :
    (weightedHpChangeScaleCLE a b p ℓ₁ ℓ₂ z).toWkp = z.toWkp := by rfl

@[simp, grind =]
theorem weightedHpChangeScaleCLE_symm (a b : ℝ) (p : ℕ) (ℓ₁ ℓ₂ : Fin (p + 1) → ℝ)
    [Fact (∀ q : Fin (p + 1), 0 < ℓ₁ q)] [Fact (∀ q : Fin (p + 1), 0 < ℓ₂ q)] :
    (weightedHpChangeScaleCLE a b p ℓ₁ ℓ₂).symm = weightedHpChangeScaleCLE a b p ℓ₂ ℓ₁ := by rfl

/-- Explicit positive norm-equivalence bounds between $H^p(a, b; \ell_1)$ and $H^p(a, b; \ell_2)$
for any two positive length-scale tuples $\ell_1, \ell_2$. -/
theorem norm_weightedHpChangeScaleCLE_bounds (a b : ℝ) (p : ℕ) (ℓ₁ ℓ₂ : Fin (p + 1) → ℝ)
    [hℓ₁ : Fact (∀ q : Fin (p + 1), 0 < ℓ₁ q)] [hℓ₂ : Fact (∀ q : Fin (p + 1), 0 < ℓ₂ q)] :
    let c₁ := Finset.univ.inf' Finset.univ_nonempty fun q : Fin (p + 1) ↦ (ℓ₂ q / ℓ₁ q) ^ (q : ℕ)
    let c₂ := Finset.univ.sup' Finset.univ_nonempty fun q : Fin (p + 1) ↦ (ℓ₂ q / ℓ₁ q) ^ (q : ℕ)
    0 < c₁ ∧ 0 < c₂ ∧ ∀ z : WeightedHp a b p ℓ₁,
      c₁ * ‖z‖ ≤ ‖weightedHpChangeScaleCLE a b p ℓ₁ ℓ₂ z‖ ∧
        ‖weightedHpChangeScaleCLE a b p ℓ₁ ℓ₂ z‖ ≤ c₂ * ‖z‖ := by
  intro c₁ c₂
  have hc₁ : 0 < c₁ := (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun q _ ↦
    pow_pos (div_pos (hℓ₂.out q) (hℓ₁.out q)) (q : ℕ)
  have hc₂ : 0 < c₂ := hc₁.trans_le <|
    (Finset.inf'_le (fun q : Fin (p + 1) ↦ (ℓ₂ q / ℓ₁ q) ^ (q : ℕ)) (Finset.mem_univ 0)).trans
      (Finset.le_sup' (fun q : Fin (p + 1) ↦ (ℓ₂ q / ℓ₁ q) ^ (q : ℕ)) (Finset.mem_univ 0))
  refine ⟨hc₁, hc₂, fun z ↦ ⟨?_, ?_⟩⟩
  · refine nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) ?_
    rw [← sq, ← sq, mul_pow, WeightedHp.norm_sq_eq, WeightedHp.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun q _ ↦ ?_
    simp only [toWkp_weightedHpChangeScaleCLE]
    have hq : c₁ ≤ (ℓ₂ q / ℓ₁ q) ^ (q : ℕ) :=
      Finset.inf'_le (fun i : Fin (p + 1) ↦ (ℓ₂ i / ℓ₁ i) ^ (i : ℕ)) (Finset.mem_univ q)
    have hpow : c₁ ^ 2 * (ℓ₁ q) ^ (2 * (q : ℕ)) ≤ (ℓ₂ q) ^ (2 * (q : ℕ)) := by
      have hle : c₁ ^ 2 ≤ ((ℓ₂ q / ℓ₁ q) ^ (q : ℕ)) ^ 2 := pow_le_pow_left₀ hc₁.le hq 2
      refine (mul_le_mul_of_nonneg_right hle (pow_nonneg (hℓ₁.out q).le (2 * (q : ℕ)))).trans_eq ?_
      rw [← pow_mul, mul_comm (q : ℕ) 2, div_pow,
        div_mul_cancel₀ _ (pow_ne_zero _ (hℓ₁.out q).ne')]
    simpa [mul_assoc] using mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
  · refine nonneg_le_nonneg_of_sq_le_sq (mul_nonneg hc₂.le (norm_nonneg _)) ?_
    rw [← sq, ← sq, mul_pow, WeightedHp.norm_sq_eq, WeightedHp.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun q _ ↦ ?_
    simp only [toWkp_weightedHpChangeScaleCLE]
    have hq : (ℓ₂ q / ℓ₁ q) ^ (q : ℕ) ≤ c₂ :=
      Finset.le_sup' (fun i : Fin (p + 1) ↦ (ℓ₂ i / ℓ₁ i) ^ (i : ℕ)) (Finset.mem_univ q)
    have hpow : (ℓ₂ q) ^ (2 * (q : ℕ)) ≤ c₂ ^ 2 * (ℓ₁ q) ^ (2 * (q : ℕ)) := by
      have h0 : 0 ≤ (ℓ₂ q / ℓ₁ q) ^ (q : ℕ) := pow_nonneg (div_pos (hℓ₂.out q) (hℓ₁.out q)).le _
      have hle : ((ℓ₂ q / ℓ₁ q) ^ (q : ℕ)) ^ 2 ≤ c₂ ^ 2 := pow_le_pow_left₀ h0 hq 2
      refine (Eq.le ?_).trans
        (mul_le_mul_of_nonneg_right hle (pow_nonneg (hℓ₁.out q).le (2 * (q : ℕ))))
      rw [← pow_mul, mul_comm (q : ℕ) 2, div_pow,
        div_mul_cancel₀ _ (pow_ne_zero _ (hℓ₁.out q).ne')]
    simpa [mul_assoc] using mul_le_mul_of_nonneg_right hpow (sq_nonneg _)

/-! #### Smooth Embeddings into `WeightedHp` -/

private theorem wkpScalarDerivL_ae_eq_iteratedDeriv {a b : ℝ} :
    ∀ (p : ℕ) (u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 p) {f : ℝ → ℝ},
      ContDiffOn ℝ p f (Ioo a b) →
      (TauCeti.Wkp.value p u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] f →
      ∀ q : Fin (p + 1),
        (wkpScalarDerivL a b p q u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
          iteratedDeriv (q : ℕ) f
  | 0, u, f, _, hu, q => by
    have hq : q = 0 := Fin.eq_zero q
    subst hq; rw [wkpScalarDerivL_zero_apply, Fin.val_zero, iteratedDeriv_zero]; exact hu
  | p + 1, u, f, hf, hu, q => by
    refine Fin.lastCases ?_ ?_ q
    · rw [wkpScalarDerivL_succ_last, Fin.val_last]
      have hc := (evalOneIteratedGradientL p).coeFn_compLpL (TauCeti.Wkp.iteratedGradient p u)
      simp only [Opens.coe_mk] at hc
      filter_upwards [hc, TauCeti.Wkp.iteratedGradient_ae_eq_of_contDiffOn p u hf hu,
        ae_restrict_mem measurableSet_Ioo] with x hx1 hx2 hxI
      rw [hx1, hx2]
      exact evalOneIteratedGradientL_iteratedGradientChain p
        (hf.contDiffAt (isOpen_Ioo.mem_nhds hxI))
    · intro i
      rw [wkpScalarDerivL_succ_castSucc, Fin.val_castSucc]
      exact wkpScalarDerivL_ae_eq_iteratedDeriv p (TauCeti.Wkp.lowerOrder p u)
        (hf.of_le (by exact_mod_cast (by omega : p ≤ p + 1)))
        (by simpa only [TauCeti.Wkp.value_succ] using hu) i

/-- Every continuous function on $[a, b]$ defines an $L^2(a, b)$ (`MemLp · 2`) function. -/
theorem memLp_two_of_continuousOn_Icc {a b : ℝ} {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} (hg : ContinuousOn g (Icc a b)) :
    MemLp g 2 (volume.restrict (Ioo a b)) := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.2 (measure_lt_top_of_subset Ioo_subset_Icc_self
      isCompact_Icc.measure_lt_top.ne).ne
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  exact MemLp.of_bound
    (hg.aestronglyMeasurable_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self) C
    ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun x hx ↦ hC x (Ioo_subset_Icc_self hx)))

private theorem exists_wkp_of_contDiffOn_Icc {a b : ℝ} {p : ℕ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ p f (Icc a b)) :
    ∃ u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 p,
      (TauCeti.Wkp.value p u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] f := by
  refine TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn p (hf.mono Ioo_subset_Icc_self) fun i hi ↦ ?_
  have hc : ContinuousOn (iteratedFDerivWithin ℝ i f (Icc a b)) (Icc a b) :=
    hf.continuousOn_iteratedFDerivWithin (by exact_mod_cast hi) (uniqueDiffOn_Icc hab)
  refine (memLp_two_of_continuousOn_Icc hc).ae_eq ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hset : Icc a b =ᶠ[𝓝 x] Ioo a b := by
    rw [← nhdsWithin_eq_iff_eventuallyEqSet,
      nhdsWithin_eq_nhds.2 (Icc_mem_nhds hx.1 hx.2),
      nhdsWithin_eq_nhds.2 (isOpen_Ioo.mem_nhds hx)]
  rw [← iteratedFDerivWithin_of_isOpen i isOpen_Ioo hx]
  exact iteratedFDerivWithin_congr_set (𝕜 := ℝ) (f := f) hset i

/-- Canonical embedding of a $C^p([a, b])$ function (`ContDiffOn ℝ p f (Set.Icc a b)`) on a bounded
interval $a < b$ into `WeightedHp a b p ℓ`. -/
def ofContDiffOnWeightedHp {a b : ℝ} {p : ℕ} (hab : a < b) (ℓ : Fin (p + 1) → ℝ)
    (f : ℝ → ℝ) (hf : ContDiffOn ℝ p f (Icc a b)) : WeightedHp a b p ℓ :=
  WeightedHp.ofWkp (exists_wkp_of_contDiffOn_Icc hab hf).choose

/-- Canonical embedding of a globally $C^p(\mathbb{R})$ function (`ContDiff ℝ p f`) on a bounded
interval $a < b$ into `WeightedHp a b p ℓ`. -/
def ofContDiffWeightedHp {a b : ℝ} {p : ℕ} (hab : a < b) (ℓ : Fin (p + 1) → ℝ)
    (f : ℝ → ℝ) (hf : ContDiff ℝ p f) : WeightedHp a b p ℓ :=
  ofContDiffOnWeightedHp hab ℓ f hf.contDiffOn

theorem ofContDiffWeightedHp_def {a b : ℝ} {p : ℕ} (hab : a < b) (ℓ : Fin (p + 1) → ℝ)
    (f : ℝ → ℝ) (hf : ContDiff ℝ p f) :
    ofContDiffWeightedHp hab ℓ f hf = ofContDiffOnWeightedHp hab ℓ f hf.contDiffOn := by rfl

theorem value_ofContDiffOnWeightedHp_ae {a b : ℝ} {p : ℕ} (hab : a < b) (ℓ : Fin (p + 1) → ℝ)
    (f : ℝ → ℝ) (hf : ContDiffOn ℝ p f (Icc a b)) :
    (TauCeti.Wkp.value p (ofContDiffOnWeightedHp hab ℓ f hf).toWkp : ℝ → ℝ)
      =ᵐ[volume.restrict (Ioo a b)] f :=
  (exists_wkp_of_contDiffOn_Icc hab hf).choose_spec

theorem value_ofContDiffWeightedHp_ae {a b : ℝ} {p : ℕ} (hab : a < b) (ℓ : Fin (p + 1) → ℝ)
    (f : ℝ → ℝ) (hf : ContDiff ℝ p f) :
    (TauCeti.Wkp.value p (ofContDiffWeightedHp hab ℓ f hf).toWkp : ℝ → ℝ)
      =ᵐ[volume.restrict (Ioo a b)] f :=
  value_ofContDiffOnWeightedHp_ae hab ℓ f hf.contDiffOn

/-- For $f \in C^p([a, b])$, the $q$-th weak scalar derivative of `ofContDiffOnWeightedHp` agrees
almost everywhere on $(a, b)$ with `iteratedDerivWithin q f (Set.Icc a b)`. -/
theorem wkpScalarDerivL_ofContDiffOnWeightedHp_ae {a b : ℝ} {p : ℕ} (hab : a < b)
    (ℓ : Fin (p + 1) → ℝ) (f : ℝ → ℝ) (hf : ContDiffOn ℝ p f (Icc a b)) (q : Fin (p + 1)) :
    (wkpScalarDerivL a b p q (ofContDiffOnWeightedHp hab ℓ f hf).toWkp : ℝ → ℝ)
      =ᵐ[volume.restrict (Ioo a b)] iteratedDerivWithin (q : ℕ) f (Icc a b) := by
  have hae := wkpScalarDerivL_ae_eq_iteratedDeriv p (ofContDiffOnWeightedHp hab ℓ f hf).toWkp
    (hf.mono Ioo_subset_Icc_self) (value_ofContDiffOnWeightedHp_ae hab ℓ f hf) q
  filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with x hx hxI
  rw [hx]
  have hc : ContDiffAt ℝ p f x := hf.contDiffAt (Icc_mem_nhds hxI.1 hxI.2)
  exact (iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab)
    (hc.of_le (by exact_mod_cast Nat.le_of_lt_succ q.2)) (Ioo_subset_Icc_self hxI)).symm

/-- For $f \in C^p(\mathbb{R})$, the $q$-th weak scalar derivative of `ofContDiffWeightedHp` agrees
almost everywhere on $(a, b)$ with the classical derivative `iteratedDeriv q f`. -/
theorem wkpScalarDerivL_ofContDiffWeightedHp_ae {a b : ℝ} {p : ℕ} (hab : a < b)
    (ℓ : Fin (p + 1) → ℝ) (f : ℝ → ℝ) (hf : ContDiff ℝ p f) (q : Fin (p + 1)) :
    (wkpScalarDerivL a b p q (ofContDiffWeightedHp hab ℓ f hf).toWkp : ℝ → ℝ)
      =ᵐ[volume.restrict (Ioo a b)] iteratedDeriv (q : ℕ) f :=
  wkpScalarDerivL_ae_eq_iteratedDeriv p (ofContDiffWeightedHp hab ℓ f hf).toWkp
    hf.contDiffOn (value_ofContDiffWeightedHp_ae hab ℓ f hf) q

/-- For $f, g \in C^p([a, b])$ ($a < b$), the weighted Sobolev inner product on $H^p(a, b; \ell)$
equals the classical integral $\sum_{q=0}^p \ell_q^{2q} \int_a^b D^q f(x)\, D^q g(x)\,dx$. -/
theorem inner_ofContDiffOnWeightedHp {a b : ℝ} {p : ℕ} (hab : a < b) (ℓ : Fin (p + 1) → ℝ)
    (f g : ℝ → ℝ)
    (hf : ContDiffOn ℝ p f (Icc a b)) (hg : ContDiffOn ℝ p g (Icc a b)) :
    ⟪ofContDiffOnWeightedHp hab ℓ f hf, ofContDiffOnWeightedHp hab ℓ g hg⟫_ℝ =
      ∑ q : Fin (p + 1), (ℓ q) ^ (2 * (q : ℕ)) *
        ∫ x in a..b, iteratedDerivWithin (q : ℕ) f (Icc a b) x *
          iteratedDerivWithin (q : ℕ) g (Icc a b) x := by
  rw [WeightedHp.inner_eq]
  refine Finset.sum_congr rfl fun q _ ↦ congrArg ((ℓ q) ^ (2 * (q : ℕ)) * ·) ?_
  rw [L2.inner_def, intervalIntegral.integral_of_le hab.le,
    MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [wkpScalarDerivL_ofContDiffOnWeightedHp_ae hab ℓ f hf q,
    wkpScalarDerivL_ofContDiffOnWeightedHp_ae hab ℓ g hg q] with x hfx hgx
  simp [RCLike.inner_apply, hfx, hgx, mul_comm]

/-- For $f, g \in C^p(\mathbb{R})$ ($a < b$), the weighted Sobolev inner product on
$H^p(a, b; \ell)$ equals $\sum_{q=0}^p \ell_q^{2q} \int_a^b f^{(q)}(x)\, g^{(q)}(x)\,dx$. -/
theorem inner_ofContDiffWeightedHp {a b : ℝ} {p : ℕ} (hab : a < b) (ℓ : Fin (p + 1) → ℝ)
    (f g : ℝ → ℝ)
    (hf : ContDiff ℝ p f) (hg : ContDiff ℝ p g) :
    ⟪ofContDiffWeightedHp hab ℓ f hf, ofContDiffWeightedHp hab ℓ g hg⟫_ℝ =
      ∑ q : Fin (p + 1), (ℓ q) ^ (2 * (q : ℕ)) *
        ∫ x in a..b, iteratedDeriv (q : ℕ) f x * iteratedDeriv (q : ℕ) g x := by
  rw [WeightedHp.inner_eq]
  refine Finset.sum_congr rfl fun q _ ↦ congrArg ((ℓ q) ^ (2 * (q : ℕ)) * ·) ?_
  rw [L2.inner_def, intervalIntegral.integral_of_le hab.le,
    MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [wkpScalarDerivL_ofContDiffWeightedHp_ae hab ℓ f hf q,
    wkpScalarDerivL_ofContDiffWeightedHp_ae hab ℓ g hg q] with x hfx hgx
  simp [RCLike.inner_apply, hfx, hgx, mul_comm]

end WeightedSobolev

end Papers.arxiv_2312_01929

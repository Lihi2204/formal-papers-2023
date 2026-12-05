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

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Papers.arxiv_2306_15578.MixedSchwartzProps

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.AddCircleMulti
import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.Analysis.Calculus.CoordinateDeriv
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Torus.Decay
import TauCeti.Analysis.Fourier.Torus.Smooth
import TauCeti.Analysis.LocallyConvex.WithSeminorms

/-!
# Decay Characterizations and Inversion of Partial Fourier Transforms

This module characterizes membership in $\mathcal{S}(\mathbb{T}^m \times \mathbb{R}^n)$ via rapid
decay of the torus, Euclidean, and mixed partial Fourier transforms, constructs the inverse partial
Fourier transforms, proves pointwise and Fréchet-space Fourier inversion, establishes the
continuous linear equivalence `partialFourierRnCLE`, and proves mixed Fourier synthesis.

## Main declarations

* `MemTorusEuclidSchwartz`, `euclidPartialDeriv`, `intNormSq`
* `memTorusEuclidSchwartz_iff_partialFourierTorus_decay`, `invPartialFourierTorus`,
  `invPartialFourierTorusSchwartz`, `invPartialFourierTorus_partialFourierTorus`,
  `partialFourierTorusSchwartzSlice`, `hasSum_charTensorSchwartz_partialFourierTorus`
* `invPartialFourierRn`, `memTorusEuclidSchwartz_iff_partialFourierRn_decay`,
  `memTorusEuclidSchwartz_iff_partialFourierRn_mem`, `partialFourierRnCLM`,
  `invPartialFourierRnCLM`, `partialFourierRnCLE`
* `memTorusEuclidSchwartz_iff_mixedPartialFourier_decay`,
  `memTorusEuclidSchwartz_iff_mixedPartialFourier_decay_no_monomial`,
  `invMixedPartialFourier`, `invMixedPartialFourierSchwartz`

## Source correspondence

* Section 2, lines 164–268 of `main_atual.tex`:
  torus decay and series inversion (lines 165–198), Euclidean decay and integral inversion (lines
  199–235), and mixed decay and synthesis (lines 236–267).

### Notes on source conventions

* In `arXiv:2306.15578` (`main_atual.tex`, line 233), the displayed formula defining
  $\mathcal{F}_{\mathbb{R}^n}^{-1}(g)(t, x)$ omits the factor $(2\pi)^{-n}$ present on lines 220,
  261, 361, and 641 and required for $\mathcal{F}_{\mathbb{R}^n}^{-1}(\mathcal{F}_{\mathbb{R}^n} f)
  = f$ on line 235; see `unnormalizedInvPartialFourierRn_partialFourierRn_eq_two_pi_pow_mul` and
  `unnormalizedInvPartialFourierRn_gaussian_zero_ne`.
-/

public section

namespace Papers.arxiv_2306_15578

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators ComplexConjugate ContDiff ENNReal FourierTransform LineDeriv Manifold
  NNReal Real RealInnerProductSpace SchwartzMap Uniformity
open scoped Papers.arxiv_2306_15578

/-! ### Section 0: Membership predicate, Euclidean partial derivatives, and lattice norm -/

/-- Predicate characterizing functions $f : \mathbb{T}^m \times \mathbb{R}^n \to \mathbb{C}$ in
$\mathcal{S}(\mathbb{T}^m \times \mathbb{R}^n)$. -/
@[expose] def MemTorusEuclidSchwartz {m n : ℕ} (f : Torus m × Euclid n → ℂ) : Prop :=
  ∃ F : TorusEuclidSchwartz m n, (F : Torus m × Euclid n → ℂ) = f
theorem memTorusEuclidSchwartz_def {m n : ℕ} (f : Torus m × Euclid n → ℂ) :
    MemTorusEuclidSchwartz f ↔ ∃ F : TorusEuclidSchwartz m n, (F : Torus m × Euclid n → ℂ) = f :=
  Iff.rfl
theorem TorusEuclidSchwartz.memTorusEuclidSchwartz {m n : ℕ} (F : TorusEuclidSchwartz m n) :
    MemTorusEuclidSchwartz (F : Torus m × Euclid n → ℂ) := ⟨F, rfl⟩
@[simp, grind =] theorem memTorusEuclidSchwartz_iff {m n : ℕ} {f : Torus m × Euclid n → ℂ} :
    MemTorusEuclidSchwartz f ↔ IsSmoothTorusEuclid f ∧
      ∀ (α : Fin m → ℕ) (β γ : Fin n → ℕ), ∃ C : ℝ, ∀ (t : Torus m) (x : Euclid n),
        |euclidMonomial γ x| * ‖partialDerivTorusEuclid α β f (t, x)‖ ≤ C := by
  refine ⟨fun ⟨F, hF⟩ ↦ ?_, fun ⟨hs, hd⟩ ↦ ⟨⟨f, hs, hd⟩, rfl⟩⟩; subst hF; exact ⟨F.smooth, F.decay'⟩
theorem MemTorusEuclidSchwartz.isSmoothTorusEuclid {m n : ℕ} {f : Torus m × Euclid n → ℂ}
    (hf : MemTorusEuclidSchwartz f) : IsSmoothTorusEuclid f := (memTorusEuclidSchwartz_iff.mp hf).1
theorem MemTorusEuclidSchwartz.integrable {m n : ℕ} {f : Torus m × Euclid n → ℂ}
    (hf : MemTorusEuclidSchwartz f) : Integrable f := by
  obtain ⟨F, rfl⟩ := hf; exact integrable_torusEuclidSchwartz F
private lemma foldr_iterate_zero {ι α : Type*} (op : ι → α → α) (l : List ι) (x : α) :
    l.foldr (fun i q ↦ (op i)^[(0 : ι → ℕ) i] q) x = x := by
  induction l with
  | nil => rfl
  | cons _ _ ih => rw [List.foldr_cons, Pi.zero_apply, Function.iterate_zero_apply, ih]

/-- Coordinate partial derivative $\partial_{x_j} g$ of $g : \mathbb{R}^n \to \mathbb{C}$. -/
@[expose] def pderivRn {n : ℕ} (j : Fin n) (g : Euclid n → ℂ) (x : Euclid n) : ℂ :=
  deriv (fun s : ℝ ↦ g (x + s • EuclideanSpace.single j 1)) 0
theorem pderivRn_def {n : ℕ} (j : Fin n) (g : Euclid n → ℂ) (x : Euclid n) :
    pderivRn j g x = deriv (fun s : ℝ ↦ g (x + s • EuclideanSpace.single j 1)) 0 := rfl

/-- Multi-index partial derivative $\partial_x^\beta g$ of $g : \mathbb{R}^n \to \mathbb{C}$. -/
@[expose] def euclidPartialDeriv {n : ℕ} (β : Fin n → ℕ) (g : Euclid n → ℂ) : Euclid n → ℂ :=
  (List.finRange n).foldr (fun j h ↦ (pderivRn j)^[β j] h) g
theorem euclidPartialDeriv_def {n : ℕ} (β : Fin n → ℕ) (g : Euclid n → ℂ) :
    euclidPartialDeriv β g = (List.finRange n).foldr (fun j h ↦ (pderivRn j)^[β j] h) g := rfl
@[simp, grind =] theorem euclidPartialDeriv_zero {n : ℕ} (g : Euclid n → ℂ) :
    euclidPartialDeriv (0 : Fin n → ℕ) g = g := foldr_iterate_zero pderivRn (List.finRange n) g
theorem euclidPartialDeriv_slice {m n : ℕ} (β : Fin n → ℕ) (f : Torus m × Euclid n → ℂ)
    (t : Torus m) (x : Euclid n) :
    euclidPartialDeriv β (fun y ↦ f (t, y)) x = partialDerivTorusEuclid 0 β f (t, x) := by
  have hiter : ∀ (j : Fin n) (r : ℕ) (g : Torus m × Euclid n → ℂ) (y : Euclid n),
      (pderivRn j)^[r] (fun z ↦ g (t, z)) y = (pderivX j)^[r] g (t, y) := fun j r ↦ by
    induction r with
    | zero => intro _ _; rfl
    | succ r ih =>
      intro g y; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pderivRn_def,
        pderivX_def]; congr 1; ext s; exact ih g _
  have hfold : ∀ (l : List (Fin n)) (g : Torus m × Euclid n → ℂ) (y : Euclid n),
      l.foldr (fun j h ↦ (pderivRn j)^[β j] h) (fun z ↦ g (t, z)) y =
        l.foldr (fun j h ↦ (pderivX j)^[β j] h) g (t, y) := fun l ↦ by
    induction l with
    | nil => intro _ _; rfl
    | cons j ls ih =>
      intro g y; rw [List.foldr_cons, List.foldr_cons, ← hiter j (β j)]
      exact congr_fun (congr_arg (pderivRn j)^[β j] (funext fun z ↦ ih g z)) y
  change (List.finRange n).foldr _ (fun y ↦ f (t, y)) x =
    (List.finRange m).foldr _ ((List.finRange n).foldr _ f) (t, x)
  rw [foldr_iterate_zero pderivT (List.finRange m), hfold]
private def euclidWord {n : ℕ} (β : Fin n → ℕ) : List (Fin n) :=
  (List.finRange n).flatMap fun j ↦ List.replicate (β j) j
private lemma euclidDirTuple_perm_coverDirList {n d : ℕ} (r : Fin d → Fin n) :
    (List.ofFn fun u ↦ euclidCoverBasis (m := 0) (r u)).Perm
      (coverDirList 0 fun j ↦ (Finset.univ.filter fun u ↦ r u = j).card) := by
  let β : Fin n → ℕ := fun j ↦ (Finset.univ.filter fun u ↦ r u = j).card
  have hperm : (List.ofFn r).Perm (euclidWord β) := by
    refine List.perm_iff_count.mpr fun j ↦ ?_
    have hcnt : ∀ l : List (Fin n), (l.flatMap fun i ↦ List.replicate (β i) i).count j =
        (l.map fun i ↦ if i = j then β i else 0).sum := fun l ↦ by
      induction l with
      | nil => simp
      | cons i ls ih =>
        rw [List.flatMap_cons, List.count_append, List.map_cons, List.sum_cons, ih]
        by_cases h : i = j <;> simp [h, List.count_replicate]
    have hsum : ((List.finRange n).map fun i ↦ if i = j then β i else 0).sum =
        ∑ i : Fin n, if i = j then β i else 0 := by
      rw [← Fin.sum_ofFn]; congr 1; exact List.ext_get (by simp) fun i _ _ ↦ by simp
    rw [euclidWord, hcnt, hsum, Finset.sum_ite_eq' Finset.univ j β,
      ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_univ j)).elim, List.count_ofFn]
  have hmap := hperm.map (euclidCoverBasis (m := 0))
  have hlhs : (List.ofFn r).map (euclidCoverBasis (m := 0)) =
      List.ofFn fun u ↦ euclidCoverBasis (m := 0) (r u) := by simp [Function.comp_def]
  have hrhs : (euclidWord β).map (euclidCoverBasis (m := 0)) = coverDirList 0 β := by
    simp [euclidWord, coverDirList_def, coverDirListT_def, coverDirListX_def, List.map_flatMap]
  rwa [hlhs, hrhs] at hmap
private lemma multiIndexLen_fiberCard {n d : ℕ} (w : Fin d → Fin n) :
    multiIndexLen (fun j ↦ (Finset.univ.filter fun u ↦ w u = j).card) = d := by
  have hl := (euclidDirTuple_perm_coverDirList w).length_eq
  rw [List.length_ofFn, coverDirList_length, multiIndexLen_zero, zero_add] at hl; exact hl.symm
private lemma norm_iteratedFDeriv_le_sum_euclidPartialDeriv {n d : ℕ} {g : Euclid n → ℂ}
    (hg : ContDiff ℝ ∞ g) (x : Euclid n) :
    ‖iteratedFDeriv ℝ d g x‖ ≤ ∑ r : Fin d → Fin n,
      ‖euclidPartialDeriv (fun j ↦ (Finset.univ.filter fun u ↦ r u = j).card) g x‖ := by
  let f₀ : Torus 0 × Euclid n → ℂ := fun p ↦ g p.2
  have hf₀ : IsSmoothTorusEuclid f₀ := hg.comp contDiff_snd
  refine (TauCeti.norm_iteratedFDeriv_le_sum_coordinateDeriv (hg.of_le (by simp)) x).trans
    (Finset.sum_le_sum fun r _ ↦ le_of_eq ?_)
  let β : Fin n → ℕ := fun j ↦ (Finset.univ.filter fun u ↦ r u = j).card
  rw [TauCeti.coordinateDeriv_ofFn_eq_iteratedFDeriv r (hg.of_le (by simp)) x,
    euclidPartialDeriv_slice β f₀ 0 x, Subsingleton.elim (0 : Torus 0) (torusMk 0)]
  have h3 := congr_fun (liftTorusEuclid_partialDerivTorusEuclid hf₀ 0 β) (0, x)
  rw [liftTorusEuclid_apply] at h3
  have h2 := congr_fun ((euclidDirTuple_perm_coverDirList r).iteratedFDerivAlong_eq
    (ContDiff.of_le hf₀ le_rfl) (by simp)) (0, x)
  have h1 := (TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv
    (ContDiff.of_le hf₀ (by simp)) (fun u ↦ euclidCoverBasis (m := 0) (r u)) (0, x)).symm
  let inrCLM : Euclid n →L[ℝ] (Fin 0 → ℝ) × Euclid n := ContinuousLinearMap.inr ℝ _ _
  have hinr : iteratedFDeriv ℝ d (liftTorusEuclid f₀) (0, x)
      (fun u ↦ euclidCoverBasis (m := 0) (r u)) =
      iteratedFDeriv ℝ d g x (fun u ↦ EuclideanSpace.single (r u) 1) := by
    have hcomp : g = liftTorusEuclid f₀ ∘ inrCLM := rfl
    conv_rhs => rw [hcomp, inrCLM.iteratedFDeriv_comp_right hf₀ x (by simp)]
    simp [inrCLM, euclidCoverBasis_def]
  rw [← hinr, h1, h2, ← h3]
private lemma weighted_iteratedFDeriv_le_of_euclidPartialDeriv {n r d : ℕ} {g : Euclid n → ℂ}
    (hg : ContDiff ℝ ∞ g) (B : ℝ)
    (h : ∀ β : Fin n → ℕ, multiIndexLen β = d → ∀ x, ‖x‖ ^ r * ‖euclidPartialDeriv β g x‖ ≤ B)
    (x : Euclid n) : ‖x‖ ^ r * ‖iteratedFDeriv ℝ d g x‖ ≤ (n : ℝ) ^ d * B :=
  calc ‖x‖ ^ r * ‖iteratedFDeriv ℝ d g x‖
      ≤ ‖x‖ ^ r * ∑ w : Fin d → Fin n,
          ‖euclidPartialDeriv (fun j ↦ (Finset.univ.filter fun u ↦ w u = j).card) g x‖ :=
        mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_le_sum_euclidPartialDeriv hg x)
          (by positivity)
    _ = ∑ w : Fin d → Fin n,
          ‖x‖ ^ r * ‖euclidPartialDeriv (fun j ↦ (Finset.univ.filter fun u ↦ w u = j).card) g x‖ :=
        Finset.mul_sum _ _ _
    _ ≤ ∑ _w : Fin d → Fin n, B := Finset.sum_le_sum fun w _ ↦ h _ (multiIndexLen_fiberCard w) x
    _ = (n : ℝ) ^ d * B := by simp [Finset.sum_const, nsmul_eq_mul]

/-- Squared Euclidean norm $|k|^2 = \sum_{i=1}^m k_i^2$ of $k \in \mathbb{Z}^m$. -/
@[expose] def intNormSq {m : ℕ} (k : Fin m → ℤ) : ℝ := ∑ i : Fin m, (k i : ℝ) ^ 2
theorem intNormSq_def {m : ℕ} (k : Fin m → ℤ) : intNormSq k = ∑ i : Fin m, (k i : ℝ) ^ 2 := rfl
@[simp] theorem intNormSq_zero (m : ℕ) : intNormSq (0 : Fin m → ℤ) = 0 := by simp [intNormSq]
@[simp] theorem intNormSq_neg {m : ℕ} (k : Fin m → ℤ) : intNormSq (-k) = intNormSq k := by
  simp [intNormSq]
theorem intNormSq_nonneg {m : ℕ} (k : Fin m → ℤ) : 0 ≤ intNormSq k :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
theorem one_le_one_add_intNormSq {m : ℕ} (k : Fin m → ℤ) : 1 ≤ 1 + intNormSq k :=
  le_add_of_nonneg_right (intNormSq_nonneg k)
theorem one_add_intNormSq_pos {m : ℕ} (k : Fin m → ℤ) : 0 < 1 + intNormSq k :=
  lt_of_lt_of_le zero_lt_one (one_le_one_add_intNormSq k)
private lemma rpow_mul_rpow_neg_cancel {a s : ℝ} (ha : 0 < a) : a ^ s * a ^ (-s) = 1 := by
  rw [← Real.rpow_add ha, add_neg_cancel, Real.rpow_zero]
private lemma le_mul_one_add_intNormSq_rpow_neg {m : ℕ} {a B : ℝ} (k : Fin m → ℤ) (M : ℕ) :
    a ≤ B * (1 + intNormSq k) ^ (-(M : ℝ)) ↔ (1 + intNormSq k) ^ M * a ≤ B := by
  have hk_pos : 0 < (1 + intNormSq k) ^ M := pow_pos (one_add_intNormSq_pos k) M
  rw [Real.rpow_neg (one_add_intNormSq_pos k).le, Real.rpow_natCast, ← div_eq_mul_inv,
    le_div_iff₀ hk_pos, mul_comm]
private lemma prod_norm_pow_le_one_add_intNormSq {m : ℕ} (k : Fin m → ℤ) (α : Fin m → ℕ) :
    ∏ i : Fin m, ‖(k i : ℂ)‖ ^ (α i) ≤ (1 + intNormSq k) ^ (multiIndexLen α) := by
  have hcoord : ∀ i : Fin m, ‖(k i : ℂ)‖ ≤ 1 + intNormSq k := fun i ↦ by
    rw [Complex.norm_intCast]
    have hi : (k i : ℝ) ^ 2 ≤ intNormSq k :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg (k j : ℝ)) (Finset.mem_univ i)
    nlinarith [sq_abs (k i : ℝ), sq_nonneg (|(k i : ℝ)| - 1)]
  calc ∏ i : Fin m, ‖(k i : ℂ)‖ ^ (α i)
      ≤ ∏ i : Fin m, (1 + intNormSq k) ^ (α i) := by gcongr with i _; exact hcoord i
    _ = (1 + intNormSq k) ^ (multiIndexLen α) := by
        rw [multiIndexLen_def, Finset.prod_pow_eq_pow_sum]
private lemma summable_one_add_intNormSq_pow_neg {m : ℕ} :
    Summable (fun k : Fin m → ℤ ↦ (1 + intNormSq k) ^ (-(m + 1 : ℝ))) := by
  have hdom := (TauCeti.summable_pi_int_inv_one_add_norm_pow (d := Fin m)).mul_left
    ((2 : ℝ) ^ (m + 1))
  rw [Fintype.card_fin] at hdom
  refine Summable.of_nonneg_of_le (fun k ↦ Real.rpow_nonneg (one_add_intNormSq_pos k).le _)
    (fun k ↦ ?_) hdom
  have hsq : ‖k‖ ^ 2 ≤ intNormSq k := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [Subsingleton.elim k 0, norm_zero, intNormSq_zero]; simp
    · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨⟨0, hm⟩, Finset.mem_univ _⟩
        fun j : Fin m ↦ ‖k j‖₊
      have hki : ‖k‖ = |(k i : ℝ)| := by
        rw [← coe_nnNorm, Pi.nnNorm_def, hi, coe_nnNorm, Int.norm_eq_abs]
      rw [hki, sq_abs, intNormSq_def]
      exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (k j : ℝ)) (Finset.mem_univ i)
  have hpow : (1 + ‖k‖) ^ (m + 1) ≤ (2 : ℝ) ^ (m + 1) * (1 + intNormSq k) ^ (m + 1) :=
    (pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg k, sq_nonneg (‖k‖ - 1)])
      (m + 1)).trans_eq (mul_pow _ _ _)
  rw [show (-(m + 1 : ℝ)) = -((m + 1 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_neg (one_add_intNormSq_pos k).le, Real.rpow_natCast,
    inv_le_iff_one_le_mul₀ (pow_pos (one_add_intNormSq_pos k) _)]
  have h1pos : 0 < (1 + ‖k‖) ^ (m + 1) := by positivity
  calc (1 : ℝ) = ((1 + ‖k‖) ^ (m + 1))⁻¹ * (1 + ‖k‖) ^ (m + 1) := (inv_mul_cancel₀ h1pos.ne').symm
    _ ≤ ((1 + ‖k‖) ^ (m + 1))⁻¹ * ((2 : ℝ) ^ (m + 1) * (1 + intNormSq k) ^ (m + 1)) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = (2 : ℝ) ^ (m + 1) * ((1 + ‖k‖) ^ (m + 1))⁻¹ * (1 + intNormSq k) ^ (m + 1) := by ring

/-! ### Section 1: Torus partial Fourier decay, inversion, and Fréchet series convergence -/

private def unitToTorus {m : ℕ} (z : UnitAddTorus (Fin m)) : Torus m :=
  fun i ↦ AddCircle.equivAddCircle (1 : ℝ) (2 * Real.pi) one_ne_zero Real.two_pi_pos.ne' (z i)
private def torusToUnit {m : ℕ} (t : Torus m) : UnitAddTorus (Fin m) :=
  fun i ↦ (AddCircle.equivAddCircle (1 : ℝ) (2 * Real.pi) one_ne_zero Real.two_pi_pos.ne').symm
    (t i)
private lemma unitToTorus_torusToUnit {m : ℕ} (t : Torus m) : unitToTorus (torusToUnit t) = t :=
  funext fun i ↦ (AddCircle.equivAddCircle (1 : ℝ) (2 * Real.pi) one_ne_zero
    Real.two_pi_pos.ne').apply_symm_apply (t i)
private lemma surjective_unitTorusMk {m : ℕ} (z : UnitAddTorus (Fin m)) :
    ∃ u : Fin m → ℝ, (fun i ↦ (u i : UnitAddCircle)) = z := by
  choose u hu using fun i ↦ QuotientAddGroup.mk_surjective (z i); exact ⟨u, funext hu⟩
private lemma continuous_unitToTorus {m : ℕ} : Continuous (unitToTorus (m := m)) :=
  continuous_pi fun i ↦ Continuous.comp
    (AddCircle.continuous_equivAddCircle (1 : ℝ) (2 * Real.pi) one_ne_zero Real.two_pi_pos.ne')
    (continuous_apply i)
private lemma unitToTorus_coe {m : ℕ} (u : Fin m → ℝ) :
    unitToTorus (fun i ↦ (u i : UnitAddCircle)) = torusMk ((2 * Real.pi) • u) := by
  ext i; simp [unitToTorus, torusMk_apply, mul_comm]
private lemma torusChar_unitToTorus {m : ℕ} (k : Fin m → ℤ) (z : UnitAddTorus (Fin m)) :
    torusChar k (unitToTorus z) = UnitAddTorus.mFourier k z := by
  obtain ⟨u, rfl⟩ := surjective_unitTorusMk z; rw [unitToTorus_coe, torusChar_torusMk]
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, fourier_coe_apply, Complex.ofReal_one,
    div_one, ← Complex.exp_sum, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
private lemma partialFourierTorus_eq_mFourierCoeff {m n : ℕ} (f : Torus m × Euclid n → ℂ)
    (k : Fin m → ℤ) (x : Euclid n) : partialFourierTorus f k x =
      UnitAddTorus.mFourierCoeff (fun z : UnitAddTorus (Fin m) ↦ f (unitToTorus z, x)) k := by
  rw [UnitAddTorus.mFourierCoeff_eq_integral _ k 0]; simp only [Pi.zero_apply, zero_add]
  let U₀ : Set (Fin m → ℝ) := Set.pi Set.univ fun _ ↦ Set.Ioc (0 : ℝ) 1
  let U : Set (Fin m → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1
  have hU₀_eq : {u : Fin m → ℝ | ∀ i : Fin m, u i ∈ Set.Ioc 0 1} = U₀ := by ext u; simp [U₀]
  have hae : U₀ =ᵐ[volume] U := by
    have hsub : U₀ ⊆ U := fun u hu i hi ↦ Set.Ioc_subset_Icc_self (hu i hi)
    have hv₀ : volume U₀ = 1 := by dsimp only [U₀]; rw [volume_pi_pi]; simp [Real.volume_Ioc]
    have hv₁ : volume U = 1 := by dsimp only [U]; rw [volume_pi_pi]; simp [Real.volume_Icc]
    exact MeasureTheory.ae_eq_of_subset_of_measure_ge hsub (by rw [hv₀, hv₁])
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc).nullMeasurableSet (by simp [hv₁])
  rw [hU₀_eq, setIntegral_congr_set hae]
  let H : (Fin m → ℝ) → ℂ :=
    Set.indicator (torusCube m) (fun s ↦ f (torusMk s, x) * torusChar (-k) (torusMk s))
  have hcomp : ∀ u : Fin m → ℝ,
      Set.indicator U (fun u ↦ UnitAddTorus.mFourier (-k) (fun i ↦ (u i : UnitAddCircle)) •
        f (unitToTorus (fun i ↦ (u i : UnitAddCircle)), x)) u = H ((2 * Real.pi) • u) := fun u ↦ by
    have hmem_iff : u ∈ U ↔ (2 * Real.pi) • u ∈ torusCube m := by
      simp only [U, torusCube_def, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Icc,
        Pi.smul_apply, smul_eq_mul]
      exact ⟨fun h i ↦ ⟨mul_nonneg Real.two_pi_pos.le (h i).1,
          by nlinarith [(h i).2, Real.two_pi_pos]⟩,
        fun h i ↦ ⟨nonneg_of_mul_nonneg_right (h i).1 Real.two_pi_pos,
          by nlinarith [(h i).2, Real.two_pi_pos]⟩⟩
    by_cases hu : u ∈ U
    · rw [Set.indicator_of_mem hu]; dsimp only [H]
      rw [Set.indicator_of_mem (hmem_iff.mp hu), ← torusChar_unitToTorus (-k), unitToTorus_coe,
        smul_eq_mul, mul_comm]
    · rw [Set.indicator_of_notMem hu]; dsimp only [H]
      rw [Set.indicator_of_notMem (mt hmem_iff.mpr hu)]
  have hmeasT := (isCompact_torusCube m).measurableSet
  rw [← integral_indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc), funext hcomp,
    Measure.integral_comp_smul volume H (2 * Real.pi), Module.finrank_fin_fun, abs_inv,
    abs_of_pos (pow_pos Real.two_pi_pos m), integral_indicator hmeasT,
    ← integral_torus_eq_setIntegral_torusCube (fun t ↦ f (t, x) * torusChar (-k) t),
    partialFourierTorus_def, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
/-- Integration by parts on $\mathbb{T}^m$: differentiating along $t_j$ multiplies the $k$-th
torus partial Fourier coefficient by $i k_j$. -/
theorem partialFourierTorus_pderivT {m n : ℕ} {f : Torus m × Euclid n → ℂ}
    (hf : IsSmoothTorusEuclid f) (j : Fin m) (k : Fin m → ℤ) (x : Euclid n) :
    partialFourierTorus (pderivT j f) k x =
      (Complex.I * (k j : ℂ)) * partialFourierTorus f k x := by
  let φ : UnitAddTorus (Fin m) → ℂ := fun z ↦ f (unitToTorus z, x)
  let ψ : UnitAddTorus (Fin m) → ℂ := fun z ↦ pderivT j f (unitToTorus z, x)
  let w : Fin m → ℝ := Pi.single j (2 * Real.pi)⁻¹
  have hφ_cont : Continuous φ := hf.continuous.comp (continuous_unitToTorus.prodMk continuous_const)
  have hψ_cont : Continuous ψ :=
    (hf.pderivT j).continuous.comp (continuous_unitToTorus.prodMk continuous_const)
  have hfg : ∀ z : UnitAddTorus (Fin m),
      HasDerivAt (fun s : ℝ ↦ φ (z + fun i ↦ ((s * w i : ℝ) : UnitAddCircle))) (ψ z) 0 := fun z ↦ by
    obtain ⟨u, rfl⟩ := surjective_unitTorusMk z
    have hcurve : (fun s : ℝ ↦
        φ ((fun i ↦ (u i : UnitAddCircle)) + fun i ↦ ((s * w i : ℝ) : UnitAddCircle))) =
        fun s : ℝ ↦ liftTorusEuclid f (((2 * Real.pi) • u, x) + s • torusCoverBasis j) := by
      ext s; dsimp only [φ]
      have harg : unitToTorus
          ((fun i ↦ (u i : UnitAddCircle)) + fun i ↦ ((s * w i : ℝ) : UnitAddCircle)) =
          torusMk ((2 * Real.pi) • u + s • Pi.single j 1) := by
        ext i; simp only [unitToTorus, torusMk_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          ← QuotientAddGroup.mk_add, AddCircle.equivAddCircle_apply_mk]
        by_cases hi : i = j
        · subst hi; simp only [w, Pi.single_eq_same]; congr 1; field_simp [Real.two_pi_pos.ne']
        · simp only [w, Pi.single_eq_of_ne hi]; congr 1; ring
      rw [harg]; simp [torusCoverBasis_def, liftTorusEuclid_apply]
    rw [hcurve]
    have h1 : HasFDerivAt (liftTorusEuclid f) (fderiv ℝ (liftTorusEuclid f) ((2 * Real.pi) • u, x))
        (((2 * Real.pi) • u, x) + (0 : ℝ) • torusCoverBasis j) := by
      simpa using ((hf.differentiable (by simp)) _).hasFDerivAt
    have h2 : HasDerivAt (fun s : ℝ ↦ ((2 * Real.pi) • u, x) + s • torusCoverBasis (n := n) j)
        (torusCoverBasis j) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (torusCoverBasis (n := n) j)).const_add
        ((2 * Real.pi) • u, x)
    have hval : fderiv ℝ (liftTorusEuclid f) ((2 * Real.pi) • u, x) (torusCoverBasis j) =
        ψ (fun i ↦ (u i : UnitAddCircle)) := by
      dsimp only [ψ]; rw [unitToTorus_coe]
      exact (liftTorusEuclid_pderivT_eq_fderiv hf j ((2 * Real.pi) • u, x)).symm
    rw [← hval]; exact h1.comp_hasDerivAt (0 : ℝ) h2
  rw [partialFourierTorus_eq_mFourierCoeff (pderivT j f),
    TauCeti.UnitAddTorus.mFourierCoeff_eq_smul_of_hasDerivAt hφ_cont hψ_cont hfg k,
    ← partialFourierTorus_eq_mFourierCoeff f k x, smul_eq_mul]; congr 1
  have hsum : ∑ i : Fin m, (k i : ℂ) * (w i : ℂ) = (k j : ℂ) * ((2 * Real.pi)⁻¹ : ℝ) := by
    rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [w, Pi.single_eq_of_ne hij])
      (fun h ↦ (h (Finset.mem_univ j)).elim)]; simp [w]
  rw [hsum, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
  have h2pi : (2 : ℂ) * (Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
  field_simp [h2pi]
/-- Smoothness of each torus Fourier mode $x \mapsto \widehat{f}(k, x)$ on $\mathbb{R}^n$. -/
theorem contDiff_partialFourierTorus {m n : ℕ} {f : Torus m × Euclid n → ℂ}
    (hf : IsSmoothTorusEuclid f) (k : Fin m → ℤ) : ContDiff ℝ ∞ (partialFourierTorus f k) := by
  rw [funext (partialFourierTorus_eq_setIntegral_torusCube f k)]
  refine contDiff_const.mul (ContDiff.parametric_integral (n := (⊤ : ℕ∞)) (isCompact_torusCube m)
    Subset.rfl (isCompact_torusCube m).measure_lt_top.ne ?_)
  refine (hf.comp (contDiff_snd.prodMk contDiff_fst)).mul (Complex.contDiff_exp.comp ?_)
  exact contDiff_const.mul (ContDiff.sum fun j _ ↦ contDiff_const.mul
    (Complex.ofRealCLM.contDiff.comp ((contDiff_apply ℝ (fun _ ↦ ℝ) j).comp contDiff_snd)))
private lemma pderivRn_partialFourierTorus {m n : ℕ} {f : Torus m × Euclid n → ℂ}
    (hf : IsSmoothTorusEuclid f) (j : Fin n) (k : Fin m → ℤ) (x : Euclid n) :
    pderivRn j (partialFourierTorus f k) x = partialFourierTorus (pderivX j f) k x := by
  rw [pderivRn_def, partialFourierTorus_def]
  let K : Set (Torus m × Euclid n) := (Set.univ : Set (Torus m)) ×ˢ Metric.closedBall x 1
  obtain ⟨B, hB⟩ := ((isCompact_univ.prod (isCompact_closedBall x 1)).image
    (hf.pderivX j).continuous.norm).bddAbove
  have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (volume : Measure (Torus m)))
    (F := fun (s : ℝ) (t : Torus m) ↦
      f (t, x + s • EuclideanSpace.single j (1 : ℝ)) * torusChar (-k) t)
    (F' := fun (s : ℝ) (t : Torus m) ↦
      pderivX j f (t, x + s • EuclideanSpace.single j (1 : ℝ)) * torusChar (-k) t)
    (bound := fun _ ↦ max B 0) (s := Metric.ball (0 : ℝ) 1) (x₀ := 0)
    (Metric.ball_mem_nhds 0 one_pos)
    (Eventually.of_forall fun _ ↦ ((hf.continuous.comp (continuous_id.prodMk continuous_const)).mul
      (continuous_torusChar (-k))).aestronglyMeasurable)
    (((hf.continuous.comp (continuous_id.prodMk continuous_const)).mul
      (continuous_torusChar (-k))).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((((hf.pderivX j).continuous.comp (continuous_id.prodMk continuous_const)).mul
      (continuous_torusChar (-k))).aestronglyMeasurable)
    (ae_of_all _ fun t s hs ↦ by
      rw [norm_mul, norm_torusChar, mul_one]
      exact (hB ⟨_, ⟨trivial, by simpa [Metric.mem_closedBall, dist_eq_norm, norm_smul] using
        (Metric.mem_ball.mp hs).le⟩, rfl⟩).trans (le_max_left _ _))
    (integrable_const (max B 0))
    (ae_of_all _ fun t s _ ↦ by
      obtain ⟨τ, rfl⟩ := surjective_torusMk t
      have hcurve : (fun r : ℝ ↦
          f (torusMk τ, x + r • EuclideanSpace.single j (1 : ℝ)) * torusChar (-k) (torusMk τ)) =
          fun r : ℝ ↦ liftTorusEuclid f ((τ, x) + r • euclidCoverBasis j) *
            torusChar (-k) (torusMk τ) := by ext r; simp [euclidCoverBasis_def]
      rw [hcurve]
      have h1 := ((hf.differentiable (by simp)) ((τ, x) + s • euclidCoverBasis j)).hasFDerivAt
      have h2 : HasDerivAt (fun r : ℝ ↦ (τ, x) + r • euclidCoverBasis (m := m) j)
          (euclidCoverBasis j) s := by
        simpa using ((hasDerivAt_id s).smul_const (euclidCoverBasis (m := m) j)).const_add (τ, x)
      have hval : fderiv ℝ (liftTorusEuclid f) ((τ, x) + s • euclidCoverBasis j)
          (euclidCoverBasis j) = pderivX j f (torusMk τ, x + s • EuclideanSpace.single j 1) := by
        simpa [euclidCoverBasis_def] using (liftTorusEuclid_pderivX_eq_fderiv hf j
          (τ, x + s • EuclideanSpace.single j (1 : ℝ))).symm
      rw [← hval]; exact (h1.comp_hasDerivAt s h2).mul_const _)
  simpa [partialFourierTorus_def] using (hderiv.2.const_mul (((2 * Real.pi : ℂ) ^ m)⁻¹)).deriv

/-- Differentiation under the compact torus integral: $\partial_x^\beta \widehat{f}(k, x) =
\mathcal{F}_{\mathbb{T}^m}(\partial_x^\beta f)(k, x)$. -/
theorem euclidPartialDeriv_partialFourierTorus {m n : ℕ} {f : Torus m × Euclid n → ℂ}
    (hf : IsSmoothTorusEuclid f) (β : Fin n → ℕ) (k : Fin m → ℤ) (x : Euclid n) :
    euclidPartialDeriv β (partialFourierTorus f k) x =
      partialFourierTorus (partialDerivTorusEuclid 0 β f) k x := by
  have hiter : ∀ (j : Fin n) (r : ℕ) (g : Torus m × Euclid n → ℂ), IsSmoothTorusEuclid g →
      IsSmoothTorusEuclid ((pderivX j)^[r] g) ∧
        (pderivRn j)^[r] (partialFourierTorus g k) = partialFourierTorus ((pderivX j)^[r] g) k :=
    fun j r ↦ by
      induction r with
      | zero => intro g hg; exact ⟨hg, rfl⟩
      | succ r ih =>
        intro g hg; obtain ⟨hsm, heq⟩ := ih g hg
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', heq]
        exact ⟨hsm.pderivX j, funext fun y ↦ pderivRn_partialFourierTorus hsm j k y⟩
  have hfold : ∀ l : List (Fin n),
      IsSmoothTorusEuclid (l.foldr (fun j h ↦ (pderivX j)^[β j] h) f) ∧
        l.foldr (fun j h ↦ (pderivRn j)^[β j] h) (partialFourierTorus f k) =
          partialFourierTorus (l.foldr (fun j h ↦ (pderivX j)^[β j] h) f) k := fun l ↦ by
    induction l with
    | nil => exact ⟨hf, rfl⟩
    | cons j ls ih =>
      obtain ⟨hsm, heq⟩ := hiter j (β j) _ ih.1
      exact ⟨by simpa using hsm, by rw [List.foldr_cons, List.foldr_cons, ih.2, heq]⟩
  have hf_eq : partialDerivTorusEuclid 0 β f =
      (List.finRange n).foldr (fun j h ↦ (pderivX j)^[β j] h) f :=
    foldr_iterate_zero pderivT (List.finRange m) _
  rw [euclidPartialDeriv_def, hf_eq, (hfold (List.finRange n)).2]
private lemma partialFourierTorus_partialDerivTorus {m n : ℕ} {f : Torus m × Euclid n → ℂ}
    (hf : IsSmoothTorusEuclid f) (α : Fin m → ℕ) (k : Fin m → ℤ) (x : Euclid n) :
    partialFourierTorus (partialDerivTorusEuclid α 0 f) k x =
      (∏ j : Fin m, (Complex.I * (k j : ℂ)) ^ (α j)) * partialFourierTorus f k x := by
  have hiter : ∀ (j : Fin m) (r : ℕ) (g : Torus m × Euclid n → ℂ), IsSmoothTorusEuclid g →
      IsSmoothTorusEuclid ((pderivT j)^[r] g) ∧ partialFourierTorus ((pderivT j)^[r] g) k x =
        (Complex.I * (k j : ℂ)) ^ r * partialFourierTorus g k x := fun j r ↦ by
    induction r with
    | zero => intro g hg; exact ⟨hg, by simp⟩
    | succ r ih =>
      intro g hg; obtain ⟨hsm, heq⟩ := ih g hg; rw [Function.iterate_succ_apply']
      exact ⟨hsm.pderivT j, by rw [partialFourierTorus_pderivT hsm j k x, heq, pow_succ]; ring⟩
  have hfold : ∀ l : List (Fin m),
      IsSmoothTorusEuclid (l.foldr (fun j h ↦ (pderivT j)^[α j] h) f) ∧
        partialFourierTorus (l.foldr (fun j h ↦ (pderivT j)^[α j] h) f) k x =
          (l.map fun j ↦ (Complex.I * (k j : ℂ)) ^ (α j)).prod * partialFourierTorus f k x :=
    fun l ↦ by
      induction l with
      | nil => exact ⟨hf, by simp⟩
      | cons j ls ih =>
        rw [List.foldr_cons, List.map_cons, List.prod_cons]
        obtain ⟨hsm, heq⟩ := hiter j (α j) _ ih.1; exact ⟨hsm, by rw [heq, ih.2, mul_assoc]⟩
  have hf_eq : partialDerivTorusEuclid α 0 f =
      (List.finRange m).foldr (fun j h ↦ (pderivT j)^[α j] h) f := by
    change (List.finRange m).foldr _ ((List.finRange n).foldr _ f) = _
    rw [foldr_iterate_zero pderivX (List.finRange n)]
  have hprod : ((List.finRange m).map fun j ↦ (Complex.I * (k j : ℂ)) ^ (α j)).prod =
      ∏ j : Fin m, (Complex.I * (k j : ℂ)) ^ (α j) := by
    rw [← Fin.prod_ofFn]; congr 1; exact List.ext_get (by simp) fun i _ _ ↦ by simp
  rw [hf_eq, (hfold (List.finRange m)).2, hprod]
private def derivTES {m n : ℕ} (α : Fin m → ℕ) (β : Fin n → ℕ)
    (F : TorusEuclidSchwartz m n) : TorusEuclidSchwartz m n where
  toFun := partialDerivTorusEuclid α β F
  smooth' := F.smooth.partialDerivTorusEuclid α β
  decay' α' β' γ' := by
    obtain ⟨C, hC⟩ := F.decay' (α' + α) (β' + β) γ'
    exact ⟨C, fun t x ↦ by rw [partialDerivTorusEuclid_comp F.smooth α' α β' β]; exact hC t x⟩
private lemma gradedSeminorm_derivTES_le {m n : ℕ} (α : Fin m → ℕ) (β : Fin n → ℕ) (N : ℕ)
    (F : TorusEuclidSchwartz m n) : gradedSeminorm m n N (derivTES α β F) ≤
      gradedSeminorm m n (N + multiIndexLen α + multiIndexLen β) F := by
  classical
  rw [gradedSeminorm_apply]
  let shift (q : (Fin m → ℕ) × (Fin n → ℕ) × (Fin n → ℕ)) := (q.1 + α, q.2.1 + β, q.2.2)
  have hinj : Set.InjOn shift (multiIndexTriplesLE m n N) := fun q₁ _ q₂ _ h ↦ by
    simp only [shift, Prod.mk.injEq] at h
    exact Prod.ext (add_right_cancel h.1) (Prod.ext (add_right_cancel h.2.1) h.2.2)
  have hterm : ∀ q, schwartzTorusSeminorm m n q.1 q.2.1 q.2.2 (derivTES α β F) ≤
      schwartzTorusSeminorm m n (shift q).1 (shift q).2.1 (shift q).2.2 F := fun q ↦ by
    refine schwartzTorusSeminorm_le_bound q.1 q.2.1 q.2.2 _ (apply_nonneg _ _) fun t x ↦ ?_
    change |euclidMonomial q.2.2 x| *
      ‖partialDerivTorusEuclid q.1 q.2.1 (partialDerivTorusEuclid α β F) (t, x)‖ ≤ _
    rw [partialDerivTorusEuclid_comp F.smooth q.1 α q.2.1 β]
    exact le_schwartzTorusSeminorm (q.1 + α) (q.2.1 + β) q.2.2 F t x
  refine (Finset.sum_le_sum fun q _ ↦ hterm q).trans ?_
  rw [← Finset.sum_image (f := fun r : (Fin m → ℕ) × (Fin n → ℕ) × (Fin n → ℕ) ↦
    schwartzTorusSeminorm m n r.1 r.2.1 r.2.2 F) hinj, gradedSeminorm_apply]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun r hr ↦ ?_) fun _ _ _ ↦ apply_nonneg _ _
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hr
  rw [mem_multiIndexTriplesLE] at hq ⊢; simp only [shift, multiIndexLen_add]; omega
private lemma norm_partialFourierTorus_le_sup {m n : ℕ} (f : Torus m × Euclid n → ℂ)
    (k : Fin m → ℤ) (x : Euclid n) {B : ℝ} (hB : ∀ t, ‖f (t, x)‖ ≤ B) :
    ‖partialFourierTorus f k x‖ ≤ B := by
  have hnorm_pre : ‖(((2 * Real.pi : ℂ) ^ m)⁻¹)‖ = ((2 * Real.pi) ^ m)⁻¹ := by
    rw [norm_inv, norm_pow, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
  rw [partialFourierTorus_def, norm_mul, hnorm_pre]
  have hint : ‖∫ t : Torus m, f (t, x) * torusChar (-k) t‖ ≤ (2 * Real.pi) ^ m * B :=
    (norm_integral_le_of_norm_le_const (C := B) (ae_of_all _ fun t : Torus m ↦ by
      rw [norm_mul, norm_torusChar, mul_one]; exact hB t)).trans_eq
      (by rw [volume_real_torus_univ, mul_comm])
  exact (mul_le_mul_of_nonneg_left hint (by positivity)).trans_eq
    (by rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero m Real.two_pi_pos.ne'), one_mul])
private lemma one_add_intNormSq_pow_mul_norm_partialFourierTorus_le {m n : ℕ}
    (M : ℕ) (g : TorusEuclidSchwartz m n) (k : Fin m → ℤ) (x : Euclid n) :
    (1 + intNormSq k) ^ M * (1 + ‖x‖ ^ 2) ^ (M : ℝ) * ‖partialFourierTorus g k x‖ ≤
      (2 : ℝ) ^ M * (1 + (m : ℝ) ^ M) *
        ((2 : ℝ) ^ (M + 1) * (1 + (n : ℝ) ^ (2 * M)) *
          ((Fintype.piFinset (fun _ : Fin n ↦ Finset.range (4 * M + 1))).card : ℝ)) *
        gradedSeminorm m n (4 * M * n + 2 * M) g := by
  let Cx : ℝ := (2 : ℝ) ^ (M + 1) * (1 + (n : ℝ) ^ (2 * M)) *
    ((Fintype.piFinset (fun _ : Fin n ↦ Finset.range (4 * M + 1))).card : ℝ)
  have hCx : 0 ≤ Cx := by positivity
  have hg00 : (derivTES 0 0 g : Torus m × Euclid n → ℂ) = g := partialDerivTorusEuclid_zero_zero g
  have hslice_bd : ∀ α : Fin m → ℕ, multiIndexLen α ≤ 2 * M →
      (1 + ‖x‖ ^ 2) ^ (M : ℝ) * ‖partialFourierTorus (derivTES α 0 g) k x‖ ≤
        Cx * gradedSeminorm m n (4 * M * n + 2 * M) g := fun α hα ↦ by
    have hwx_pos : 0 < (1 + ‖x‖ ^ 2) ^ (M : ℝ) := by positivity
    rw [← le_div_iff₀' hwx_pos]
    refine norm_partialFourierTorus_le_sup _ k x fun t ↦ (le_div_iff₀' hwx_pos).mpr <|
      (norm_le_one_add_norm_sq_pow_mul_gradedSeminorm M (derivTES α 0 g) t x).trans
        (mul_le_mul_of_nonneg_left ((gradedSeminorm_derivTES_le α 0 (4 * M * n) g).trans
          (gradedSeminorm_mono (by rw [multiIndexLen_zero, add_zero]; omega) g)) hCx)
  have h0_bd : (1 + ‖x‖ ^ 2) ^ (M : ℝ) * ‖partialFourierTorus g k x‖ ≤
      Cx * gradedSeminorm m n (4 * M * n + 2 * M) g := by rw [← hg00]; exact hslice_bd 0 (by simp)
  have h1k : (1 + intNormSq k) ^ M ≤ (2 : ℝ) ^ M * (1 + (intNormSq k) ^ M) := by
    by_cases hk : intNormSq k ≤ 1
    · exact (pow_le_pow_left₀ (by linarith [intNormSq_nonneg k]) (by linarith) M).trans
        (le_mul_of_one_le_right (by positivity)
          (le_add_of_nonneg_right (pow_nonneg (intNormSq_nonneg k) M)))
    · push Not at hk
      exact (pow_le_pow_left₀ (by positivity) (by linarith : 1 + intNormSq k ≤ 2 * intNormSq k)
        M).trans ((mul_pow 2 (intNormSq k) M).le.trans (by gcongr; linarith))
  have hk_pow : (intNormSq k) ^ M * (1 + ‖x‖ ^ 2) ^ (M : ℝ) * ‖partialFourierTorus g k x‖ ≤
      (m : ℝ) ^ M * (Cx * gradedSeminorm m n (4 * M * n + 2 * M) g) := by
    by_cases hM : M = 0
    · subst hM; simpa using h0_bd
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp [zero_pow hM, intNormSq]
      · obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i : Fin m ↦ |(k i : ℝ)|)
          ⟨⟨0, hm⟩, Finset.mem_univ _⟩
        have hsq_le : intNormSq k ≤ (m : ℝ) * |(k i₀ : ℝ)| ^ 2 := by
          rw [intNormSq_def]
          exact (Finset.sum_le_sum (g := fun _ : Fin m ↦ |(k i₀ : ℝ)| ^ 2) fun i hi ↦ by
            rw [← sq_abs (k i : ℝ)]; exact pow_le_pow_left₀ (abs_nonneg _) (hi₀ i hi) 2).trans_eq
            (by simp)
        have hpow_le : (intNormSq k) ^ M ≤ (m : ℝ) ^ M * |(k i₀ : ℝ)| ^ (2 * M) :=
          (pow_le_pow_left₀ (intNormSq_nonneg k) hsq_le M).trans_eq (by rw [mul_pow, ← pow_mul])
        let α₀ : Fin m → ℕ := Pi.single i₀ (2 * M)
        have hlen₀ : multiIndexLen α₀ ≤ 2 * M := by
          rw [multiIndexLen_def, Finset.sum_eq_single i₀
            (fun i _ hi ↦ by simp [α₀, Pi.single_eq_of_ne hi])
            (fun h ↦ (h (Finset.mem_univ i₀)).elim)]; simp [α₀]
        have hibp : |(k i₀ : ℝ)| ^ (2 * M) * ‖partialFourierTorus g k x‖ =
            ‖partialFourierTorus (derivTES α₀ 0 g) k x‖ := by
          change _ = ‖partialFourierTorus (partialDerivTorusEuclid α₀ 0 g) k x‖
          rw [partialFourierTorus_partialDerivTorus g.smooth α₀ k x, norm_mul, norm_prod,
            Finset.prod_eq_single i₀ (fun i _ hi ↦ by simp [α₀, Pi.single_eq_of_ne hi])
              (fun h ↦ (h (Finset.mem_univ i₀)).elim)]; simp [α₀, norm_pow]
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow_le (by positivity))
          (norm_nonneg _)).trans ((by rw [← hibp]; ring : _ = (m : ℝ) ^ M *
            ((1 + ‖x‖ ^ 2) ^ (M : ℝ) * ‖partialFourierTorus (derivTES α₀ 0 g) k x‖)).le.trans
            (mul_le_mul_of_nonneg_left (hslice_bd α₀ hlen₀) (by positivity)))
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1k (by positivity))
    (norm_nonneg _)).trans ((by ring : _ = (2 : ℝ) ^ M * (((1 + ‖x‖ ^ 2) ^ (M : ℝ) *
      ‖partialFourierTorus g k x‖) + ((intNormSq k) ^ M * (1 + ‖x‖ ^ 2) ^ (M : ℝ) *
      ‖partialFourierTorus g k x‖))).le.trans
    ((mul_le_mul_of_nonneg_left (add_le_add h0_bd hk_pow) (by positivity)).trans_eq (by ring)))
private lemma pointwise_partialFourierTorus_iteratedFDeriv_le {m n : ℕ} (r s M : ℕ) :
    ∃ (K : ℕ) (C : ℝ), 0 < C ∧ ∀ (f : TorusEuclidSchwartz m n) (k : Fin m → ℤ) (x : Euclid n),
      (1 + intNormSq k) ^ M * (‖x‖ ^ r * ‖iteratedFDeriv ℝ s (partialFourierTorus f k) x‖) ≤
        C * gradedSeminorm m n K f := by
  let Q : ℕ := M + r
  let C_Q : ℝ := (2 : ℝ) ^ Q * (1 + (m : ℝ) ^ Q) * ((2 : ℝ) ^ (Q + 1) * (1 + (n : ℝ) ^ (2 * Q)) *
    ((Fintype.piFinset (fun _ : Fin n ↦ Finset.range (4 * Q + 1))).card : ℝ))
  let K : ℕ := 4 * Q * n + 2 * Q + s
  refine ⟨K, (n : ℝ) ^ s * C_Q + 1, by positivity, fun f k x ↦ ?_⟩
  have hkM : 0 < (1 + intNormSq k) ^ M := pow_pos (one_add_intNormSq_pos k) M
  have hkQ : 0 ≤ (1 + intNormSq k) ^ Q := pow_nonneg (one_add_intNormSq_pos k).le Q
  have h1k : (1 + intNormSq k) ^ M ≤ (1 + intNormSq k) ^ Q :=
    pow_le_pow_right₀ (one_le_one_add_intNormSq k) (Nat.le_add_right M r)
  have hbd := weighted_iteratedFDeriv_le_of_euclidPartialDeriv
    (contDiff_partialFourierTorus f.smooth k)
    ((C_Q * gradedSeminorm m n K f) / (1 + intNormSq k) ^ M)
    (fun β hlen y ↦ (le_div_iff₀' hkM).mpr <| by
      have hyr : ‖y‖ ^ r ≤ (1 + ‖y‖ ^ 2) ^ (Q : ℝ) := by
        rw [Real.rpow_natCast]
        exact (pow_le_pow_left₀ (norm_nonneg y) (by nlinarith [sq_nonneg (‖y‖ - 1)]) r).trans
          (pow_le_pow_right₀ (by nlinarith [norm_nonneg y]) (Nat.le_add_left r M))
      rw [euclidPartialDeriv_partialFourierTorus f.smooth β k y, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul h1k hyr (by positivity) hkQ)
        (norm_nonneg _)).trans
        ((one_add_intNormSq_pow_mul_norm_partialFourierTorus_le Q (derivTES 0 β f) k y).trans
          (mul_le_mul_of_nonneg_left ((gradedSeminorm_derivTES_le 0 β (4 * Q * n + 2 * Q) f).trans
            (gradedSeminorm_mono (by rw [multiIndexLen_zero, add_zero, hlen]) f))
            (by positivity)))) x
  have hrhs : (1 + intNormSq k) ^ M *
      ((n : ℝ) ^ s * ((C_Q * gradedSeminorm m n K f) / (1 + intNormSq k) ^ M)) =
      (n : ℝ) ^ s * C_Q * gradedSeminorm m n K f := by field_simp [hkM.ne']
  exact ((mul_le_mul_of_nonneg_left hbd hkM.le).trans_eq hrhs).trans
    (mul_le_mul_of_nonneg_right (by linarith) (apply_nonneg _ _))

/-- For $f \in \mathcal{S}(\mathbb{T}^m \times \mathbb{R}^n)$ and $k \in \mathbb{Z}^m$, the $k$-th
torus Fourier mode $x \mapsto \widehat{f}(k, x)$ as an element of $\mathcal{S}(\mathbb{R}^n)$. -/
@[expose] def partialFourierTorusSchwartzSlice {m n : ℕ} (f : TorusEuclidSchwartz m n)
    (k : Fin m → ℤ) : 𝓢(Euclid n, ℂ) where
  toFun := partialFourierTorus f k
  smooth' := by exact contDiff_partialFourierTorus f.smooth k
  decay' r s := by
    obtain ⟨K, C, _, hC⟩ := pointwise_partialFourierTorus_iteratedFDeriv_le (m := m) (n := n) r s 0
    exact ⟨C * gradedSeminorm m n K f, fun x ↦ by simpa using hC f k x⟩
@[simp, grind =] theorem partialFourierTorusSchwartzSlice_apply {m n : ℕ}
    (f : TorusEuclidSchwartz m n) (k : Fin m → ℤ) (x : Euclid n) :
    partialFourierTorusSchwartzSlice f k x = partialFourierTorus f k x := rfl

/-- Uniform rapid decay in $k \in \mathbb{Z}^m$ of every Schwartz seminorm of
`partialFourierTorusSchwartzSlice f k`, controlled by a single graded seminorm of $f$. -/
theorem one_add_intNormSq_pow_mul_seminorm_partialFourierTorusSchwartzSlice_le {m n : ℕ}
    (r s M : ℕ) : ∃ (K : ℕ) (C : ℝ), 0 < C ∧ ∀ (f : TorusEuclidSchwartz m n) (k : Fin m → ℤ),
      (1 + intNormSq k) ^ M * SchwartzMap.seminorm ℝ r s (partialFourierTorusSchwartzSlice f k) ≤
        C * gradedSeminorm m n K f := by
  obtain ⟨K, C, hCpos, hC⟩ :=
    pointwise_partialFourierTorus_iteratedFDeriv_le (m := m) (n := n) r s M
  refine ⟨K, C, hCpos, fun f k ↦ ?_⟩
  have hk_pos : 0 < (1 + intNormSq k) ^ M := pow_pos (one_add_intNormSq_pos k) M
  rw [← le_div_iff₀' hk_pos]
  exact SchwartzMap.seminorm_le_bound ℝ r s _ (by positivity) fun x ↦
    (le_div_iff₀' hk_pos).mpr (hC f k x)
private def evalTorusEuclidCLM {m n : ℕ} (p : Torus m × Euclid n) :
    TorusEuclidSchwartz m n →L[ℂ] ℂ :=
  let L : TorusEuclidSchwartz m n →ₗ[ℂ] ℂ :=
    { toFun := fun f ↦ f p, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  ⟨L, (continuous_linearMap_torusEuclidSchwartz_iff L).mpr ⟨0, 1, zero_le_one, fun f ↦ by
    rw [one_mul]; exact (norm_apply_le_schwartzTorusSeminorm f p.1 p.2).trans
      (schwartzTorusSeminorm_le_gradedSeminorm (by simp) f)⟩⟩

/-- Inverse partial Fourier transform in the torus variable:
$\mathcal{F}_{\mathbb{T}^m}^{-1}(g)(t, x) = \sum_{k \in \mathbb{Z}^m} g(k, x) e^{i k \cdot t}$. -/
@[expose] def invPartialFourierTorus {m n : ℕ} (g : (Fin m → ℤ) → Euclid n → ℂ)
    (p : Torus m × Euclid n) : ℂ := ∑' k : Fin m → ℤ, g k p.2 * torusChar k p.1
theorem invPartialFourierTorus_def {m n : ℕ} (g : (Fin m → ℤ) → Euclid n → ℂ)
    (p : Torus m × Euclid n) :
    invPartialFourierTorus g p = ∑' k : Fin m → ℤ, g k p.2 * torusChar k p.1 := rfl
@[simp, grind =] theorem invPartialFourierTorus_apply {m n : ℕ} (g : (Fin m → ℤ) → Euclid n → ℂ)
    (t : Torus m) (x : Euclid n) :
    invPartialFourierTorus g (t, x) = ∑' k : Fin m → ℤ, g k x * torusChar k t := rfl
private abbrev TorusSliceDecay {m n : ℕ} (g : (Fin m → ℤ) → Euclid n → ℂ) : Prop :=
  ∀ (β : Fin n → ℕ) (N : ℝ), 0 < N → ∃ C > 0, ∀ (k : Fin m → ℤ) (x : Euclid n),
    ‖euclidPartialDeriv β (g k) x‖ ≤ C * (1 + intNormSq k) ^ (-N / 2) * (1 + ‖x‖ ^ 2) ^ (-N / 2)
private lemma weighted_euclidPartialDeriv_of_torusDecay {m n : ℕ} {g : (Fin m → ℤ) → Euclid n → ℂ}
    (hg_decay : TorusSliceDecay g) (β : Fin n → ℕ) (r M : ℕ) :
    ∃ C > 0, ∀ (k : Fin m → ℤ) (x : Euclid n),
      ‖x‖ ^ r * ‖euclidPartialDeriv β (g k) x‖ ≤ C * (1 + intNormSq k) ^ (-(M : ℝ)) := by
  let N : ℝ := 2 * (r : ℝ) + 2 * (M : ℝ) + 2
  obtain ⟨C, hCpos, hC⟩ := hg_decay β N (by positivity)
  refine ⟨C, hCpos, fun k x ↦ ?_⟩
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have hxr : ‖x‖ ^ r ≤ (1 + ‖x‖ ^ 2) ^ (N / 2) := by
    have h1 : ‖x‖ ^ r ≤ (1 + ‖x‖ ^ 2) ^ r :=
      pow_le_pow_left₀ (norm_nonneg x) (by nlinarith [sq_nonneg (‖x‖ - 1)]) r
    rw [← Real.rpow_natCast (1 + ‖x‖ ^ 2) r] at h1
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le (by nlinarith [norm_nonneg x])
      (by dsimp only [N]; linarith))
  have hk_le : (1 + intNormSq k) ^ (-N / 2) ≤ (1 + intNormSq k) ^ (-(M : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (one_le_one_add_intNormSq k) (by dsimp only [N]; linarith)
  have hkN : 0 ≤ (1 + intNormSq k) ^ (-N / 2) := Real.rpow_nonneg (one_add_intNormSq_pos k).le _
  calc ‖x‖ ^ r * ‖euclidPartialDeriv β (g k) x‖
      ≤ (1 + ‖x‖ ^ 2) ^ (N / 2) * (C * (1 + intNormSq k) ^ (-N / 2) * (1 + ‖x‖ ^ 2) ^ (-N / 2)) :=
        mul_le_mul hxr (hC k x) (norm_nonneg _) (by positivity)
    _ = C * (1 + intNormSq k) ^ (-N / 2) *
          ((1 + ‖x‖ ^ 2) ^ (N / 2) * (1 + ‖x‖ ^ 2) ^ (-(N / 2))) := by
        rw [show -N / 2 = -(N / 2) by ring]; ring
    _ = C * (1 + intNormSq k) ^ (-N / 2) := by
        rw [rpow_mul_rpow_neg_cancel (by positivity), mul_one]
    _ ≤ C * (1 + intNormSq k) ^ (-(M : ℝ)) := mul_le_mul_of_nonneg_left hk_le hCpos.le
private lemma summable_norm_of_torusDecay {m n : ℕ} {g : (Fin m → ℤ) → Euclid n → ℂ}
    (hg_decay : TorusSliceDecay g) (x : Euclid n) : Summable (fun k : Fin m → ℤ ↦ ‖g k x‖) := by
  obtain ⟨C, _, hC⟩ := weighted_euclidPartialDeriv_of_torusDecay hg_decay 0 0 (m + 1)
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun k ↦ by simpa [euclidPartialDeriv_zero, Nat.cast_add, Nat.cast_one] using hC k x)
    (summable_one_add_intNormSq_pow_neg.mul_left C)
private lemma schwartzSliceOfTorusDecay {m n : ℕ} (g : (Fin m → ℤ) → Euclid n → ℂ)
    (hg_smooth : ∀ k : Fin m → ℤ, ContDiff ℝ ∞ (g k)) (hg_decay : TorusSliceDecay g) :
    ∃ G : (Fin m → ℤ) → 𝓢(Euclid n, ℂ), (∀ k x, G k x = g k x) ∧
      ∀ (r s M : ℕ), ∃ C > 0, ∀ k : Fin m → ℤ,
        SchwartzMap.seminorm ℝ r s (G k) ≤ C * (1 + intNormSq k) ^ (-(M : ℝ)) := by
  have hpt : ∀ (r s M : ℕ), ∃ C > 0, ∀ (k : Fin m → ℤ) (x : Euclid n),
      ‖x‖ ^ r * ‖iteratedFDeriv ℝ s (g k) x‖ ≤ C * (1 + intNormSq k) ^ (-(M : ℝ)) := fun r s M ↦ by
    classical
    let boxB := Fintype.piFinset fun _ : Fin n ↦ Finset.range (s + 1)
    choose Cβ hCβ_pos hCβ using fun β : Fin n → ℕ ↦
      weighted_euclidPartialDeriv_of_torusDecay hg_decay β r M
    let Csum : ℝ := ∑ β ∈ boxB, Cβ β + 1
    have hCsum : 0 < Csum := add_pos_of_nonneg_of_pos
      (Finset.sum_nonneg fun β _ ↦ (hCβ_pos β).le) zero_lt_one
    refine ⟨(n : ℝ) ^ s * Csum + 1, by positivity, fun k x ↦ ?_⟩
    refine (weighted_iteratedFDeriv_le_of_euclidPartialDeriv (hg_smooth k)
      (Csum * (1 + intNormSq k) ^ (-(M : ℝ))) (fun β hlen y ↦ ?_) x).trans ?_
    · have hmem : β ∈ boxB := Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_range.mpr <| by
        have := Finset.single_le_sum (f := β) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
        rw [← multiIndexLen_def, hlen] at this; omega
      have hle : Cβ β ≤ Csum :=
        (Finset.single_le_sum (fun γ _ ↦ (hCβ_pos γ).le) hmem).trans (by dsimp [Csum]; linarith)
      exact (hCβ β k y).trans (mul_le_mul_of_nonneg_right hle
        (Real.rpow_nonneg (one_add_intNormSq_pos k).le _))
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith)
        (Real.rpow_nonneg (one_add_intNormSq_pos k).le _)
  let G : (Fin m → ℤ) → 𝓢(Euclid n, ℂ) := fun k ↦
    { toFun := g k, smooth' := hg_smooth k
      decay' := fun r s ↦
        ⟨(hpt r s 0).choose, fun x ↦ by simpa using (hpt r s 0).choose_spec.2 k x⟩ }
  refine ⟨G, fun _ _ ↦ rfl, fun r s M ↦ ?_⟩
  obtain ⟨C, hCpos, hC⟩ := hpt r s M
  exact ⟨C, hCpos, fun k ↦ SchwartzMap.seminorm_le_bound ℝ r s (G k)
    (mul_nonneg hCpos.le (Real.rpow_nonneg (one_add_intNormSq_pos k).le _)) (hC k)⟩

/-- Rapidly decaying smooth slices $g : \mathbb{Z}^m \to C^\infty(\mathbb{R}^n)$ synthesize via
`invPartialFourierTorus` to a mixed Schwartz function in $\mathcal{S}(\mathbb{T}^m \times
\mathbb{R}^n)$. -/
def invPartialFourierTorusSchwartz {m n : ℕ} (g : (Fin m → ℤ) → Euclid n → ℂ)
    (hg_smooth : ∀ k : Fin m → ℤ, ContDiff ℝ ∞ (g k))
    (hg_decay : ∀ (β : Fin n → ℕ) (N : ℝ), 0 < N → ∃ C > 0, ∀ (k : Fin m → ℤ) (x : Euclid n),
      ‖euclidPartialDeriv β (g k) x‖ ≤
        C * (1 + intNormSq k) ^ (-N / 2) * (1 + ‖x‖ ^ 2) ^ (-N / 2)) :
    TorusEuclidSchwartz m n :=
  ∑' k : Fin m → ℤ,
    charTensorSchwartz k ((schwartzSliceOfTorusDecay g hg_smooth hg_decay).choose k)
private lemma schwartzTorusSeminorm_charTensor_le_of_seminorm_le {m n : ℕ}
    (α : Fin m → ℕ) (β γ : Fin n → ℕ) (k : Fin m → ℤ) (ψ : 𝓢(Euclid n, ℂ)) {B : ℝ}
    (hψ : SchwartzMap.seminorm ℝ (multiIndexLen γ) (multiIndexLen β) ψ ≤
      B * (1 + intNormSq k) ^ (-((multiIndexLen α + m + 1 : ℕ) : ℝ))) :
    schwartzTorusSeminorm m n α β γ (charTensorSchwartz k ψ) ≤
      B * (1 + intNormSq k) ^ (-(m + 1 : ℝ)) := by
  calc schwartzTorusSeminorm m n α β γ (charTensorSchwartz k ψ)
      ≤ (∏ i : Fin m, ‖(k i : ℂ)‖ ^ (α i)) *
          SchwartzMap.seminorm ℝ (multiIndexLen γ) (multiIndexLen β) ψ :=
        schwartzTorusSeminorm_charTensorSchwartz_le k ψ α β γ
    _ ≤ (1 + intNormSq k) ^ (multiIndexLen α) *
          (B * (1 + intNormSq k) ^ (-((multiIndexLen α + m + 1 : ℕ) : ℝ))) :=
        mul_le_mul (prod_norm_pow_le_one_add_intNormSq k α) hψ (apply_nonneg _ _)
          (pow_nonneg (one_add_intNormSq_pos k).le _)
    _ = B * ((1 + intNormSq k) ^ (multiIndexLen α : ℝ) *
          (1 + intNormSq k) ^ (-((multiIndexLen α + m + 1 : ℕ) : ℝ))) := by
        rw [Real.rpow_natCast]; ring
    _ = B * (1 + intNormSq k) ^ (-(m + 1 : ℝ)) := by
        congr 1; rw [← Real.rpow_add (one_add_intNormSq_pos k)]; congr 1; push_cast; ring
private lemma summable_charTensorSchwartz_of_slice_decay {m n : ℕ}
    (G : (Fin m → ℤ) → 𝓢(Euclid n, ℂ))
    (hG_bd : ∀ (r s M : ℕ), ∃ C > 0, ∀ k : Fin m → ℤ,
      SchwartzMap.seminorm ℝ r s (G k) ≤ C * (1 + intNormSq k) ^ (-(M : ℝ))) :
    Summable (fun k : Fin m → ℤ ↦ charTensorSchwartz k (G k)) := by
  refine TorusEuclidSchwartz.withSeminorms_individual.summable_of_summable_seminorm
    fun ⟨α, β, γ⟩ ↦ ?_
  obtain ⟨C, _, hC⟩ := hG_bd (multiIndexLen γ) (multiIndexLen β) (multiIndexLen α + m + 1)
  exact Summable.of_nonneg_of_le (fun _ ↦ apply_nonneg _ _)
    (fun k ↦ schwartzTorusSeminorm_charTensor_le_of_seminorm_le α β γ k (G k) (hC k))
    (summable_one_add_intNormSq_pow_neg.mul_left C)
@[simp, grind =] theorem coe_invPartialFourierTorusSchwartz {m n : ℕ}
    (g : (Fin m → ℤ) → Euclid n → ℂ) (hg_smooth : ∀ k : Fin m → ℤ, ContDiff ℝ ∞ (g k))
    (hg_decay : ∀ (β : Fin n → ℕ) (N : ℝ), 0 < N → ∃ C > 0, ∀ (k : Fin m → ℤ) (x : Euclid n),
      ‖euclidPartialDeriv β (g k) x‖ ≤
        C * (1 + intNormSq k) ^ (-N / 2) * (1 + ‖x‖ ^ 2) ^ (-N / 2)) :
    ((invPartialFourierTorusSchwartz g hg_smooth hg_decay : TorusEuclidSchwartz m n) :
      Torus m × Euclid n → ℂ) = invPartialFourierTorus g := by
  let hG := schwartzSliceOfTorusDecay g hg_smooth hg_decay
  ext p; change evalTorusEuclidCLM p (∑' k : Fin m → ℤ, charTensorSchwartz k (hG.choose k)) = _
  rw [(evalTorusEuclidCLM p).map_tsum
    (summable_charTensorSchwartz_of_slice_decay hG.choose hG.choose_spec.2),
    invPartialFourierTorus_def]
  refine tsum_congr fun k ↦ ?_
  change torusChar k p.1 * hG.choose k p.2 = g k p.2 * torusChar k p.1
  rw [hG.choose_spec.1 k p.2, mul_comm]
theorem memTorusEuclidSchwartz_invPartialFourierTorus {m n : ℕ}
    (g : (Fin m → ℤ) → Euclid n → ℂ) (hg_smooth : ∀ k : Fin m → ℤ, ContDiff ℝ ∞ (g k))
    (hg_decay : ∀ (β : Fin n → ℕ) (N : ℝ), 0 < N → ∃ C > 0, ∀ (k : Fin m → ℤ) (x : Euclid n),
      ‖euclidPartialDeriv β (g k) x‖ ≤
        C * (1 + intNormSq k) ^ (-N / 2) * (1 + ‖x‖ ^ 2) ^ (-N / 2)) :
    MemTorusEuclidSchwartz (invPartialFourierTorus g) :=
  ⟨invPartialFourierTorusSchwartz g hg_smooth hg_decay,
    coe_invPartialFourierTorusSchwartz g hg_smooth hg_decay⟩
/-- The torus partial Fourier transform is a left inverse to `invPartialFourierTorus` on rapidly
decaying families. -/
theorem partialFourierTorus_invPartialFourierTorus {m n : ℕ} (g : (Fin m → ℤ) → Euclid n → ℂ)
    (hg_decay : ∀ (β : Fin n → ℕ) (N : ℝ), 0 < N → ∃ C > 0, ∀ (k : Fin m → ℤ) (x : Euclid n),
      ‖euclidPartialDeriv β (g k) x‖ ≤
        C * (1 + intNormSq k) ^ (-N / 2) * (1 + ‖x‖ ^ 2) ^ (-N / 2)) :
    partialFourierTorus (invPartialFourierTorus g) = g := by
  ext k x; rw [partialFourierTorus_eq_mFourierCoeff]
  have hfn : (fun z : UnitAddTorus (Fin m) ↦ invPartialFourierTorus g (unitToTorus z, x)) =
      fun z ↦ ∑' l : Fin m → ℤ, g l x • UnitAddTorus.mFourier l z := funext fun z ↦ by
    rw [invPartialFourierTorus_apply]; exact tsum_congr fun l ↦ by
      rw [torusChar_unitToTorus, smul_eq_mul]
  rw [hfn, TauCeti.UnitAddTorus.mFourierCoeff_tsum_smul_mFourier
    (summable_norm_of_torusDecay hg_decay x) k]
theorem partialFourierTorus_invPartialFourierTorusSchwartz {m n : ℕ}
    (g : (Fin m → ℤ) → Euclid n → ℂ) (hg_smooth : ∀ k : Fin m → ℤ, ContDiff ℝ ∞ (g k))
    (hg_decay : ∀ (β : Fin n → ℕ) (N : ℝ), 0 < N → ∃ C > 0, ∀ (k : Fin m → ℤ) (x : Euclid n),
      ‖euclidPartialDeriv β (g k) x‖ ≤
        C * (1 + intNormSq k) ^ (-N / 2) * (1 + ‖x‖ ^ 2) ^ (-N / 2)) :
    partialFourierTorus (invPartialFourierTorusSchwartz g hg_smooth hg_decay) = g := by
  rw [coe_invPartialFourierTorusSchwartz]; exact partialFourierTorus_invPartialFourierTorus g
    hg_decay
private lemma invPartialFourierTorus_partialFourierTorus_of_summable {m n : ℕ}
    {f : Torus m × Euclid n → ℂ} (hf_smooth : IsSmoothTorusEuclid f) (x : Euclid n)
    (hsum : Summable (fun k : Fin m → ℤ ↦ partialFourierTorus f k x)) (t : Torus m) :
    invPartialFourierTorus (partialFourierTorus f) (t, x) = f (t, x) := by
  let φ : C(UnitAddTorus (Fin m), ℂ) := ⟨fun z ↦ f (unitToTorus z, x),
    hf_smooth.continuous.comp (continuous_unitToTorus.prodMk continuous_const)⟩
  have hcoeff : UnitAddTorus.mFourierCoeff φ = fun k ↦ partialFourierTorus f k x :=
    funext fun k ↦ (partialFourierTorus_eq_mFourierCoeff f k x).symm
  have hhas := UnitAddTorus.hasSum_mFourier_series_apply_of_summable (hcoeff.symm ▸ hsum)
    (torusToUnit t)
  have hval : φ (torusToUnit t) = f (t, x) := by
    dsimp only [φ, ContinuousMap.coe_mk]; rw [unitToTorus_torusToUnit]
  rw [hval] at hhas; rw [invPartialFourierTorus_apply]
  refine (hhas.congr_fun fun k ↦ ?_).tsum_eq
  rw [hcoeff, smul_eq_mul, ← torusChar_unitToTorus, unitToTorus_torusToUnit]
/-- Characterization of $\mathcal{S}(\mathbb{T}^m \times \mathbb{R}^n)$ by rapid decay of the
torus partial Fourier transform $\widehat{f}(k, x)$ and its Euclidean partial derivatives. -/
theorem memTorusEuclidSchwartz_iff_partialFourierTorus_decay {m n : ℕ}
    {f : Torus m × Euclid n → ℂ} (hf_smooth : IsSmoothTorusEuclid f) :
    MemTorusEuclidSchwartz f ↔ ∀ (β : Fin n → ℕ) (N : ℝ), 0 < N →
      ∃ C > 0, ∀ (k : Fin m → ℤ) (x : Euclid n),
        ‖euclidPartialDeriv β (partialFourierTorus f k) x‖ ≤
          C * (1 + intNormSq k) ^ (-N / 2) * (1 + ‖x‖ ^ 2) ^ (-N / 2) := by
  constructor
  · rintro ⟨F, rfl⟩ β N hN
    let M : ℕ := ⌈N / 2⌉₊
    let g := derivTES 0 β F
    let C₀ : ℝ := (2 : ℝ) ^ M * (1 + (m : ℝ) ^ M) * ((2 : ℝ) ^ (M + 1) * (1 + (n : ℝ) ^ (2 * M)) *
      ((Fintype.piFinset (fun _ : Fin n ↦ Finset.range (4 * M + 1))).card : ℝ)) *
      gradedSeminorm m n (4 * M * n + 2 * M) g + 1
    have hC₀ : 0 < C₀ := by positivity
    refine ⟨C₀, hC₀, fun k x ↦ ?_⟩
    rw [euclidPartialDeriv_partialFourierTorus F.smooth β k x]
    have hM : N / 2 ≤ (M : ℝ) := Nat.le_ceil (N / 2)
    have hk_pos : 0 < (1 + intNormSq k) ^ M := pow_pos (one_add_intNormSq_pos k) M
    have hx_pos : 0 < (1 + ‖x‖ ^ 2) ^ (M : ℝ) := by positivity
    have hbd := (one_add_intNormSq_pow_mul_norm_partialFourierTorus_le M g k x).trans
      (by dsimp only [C₀]; linarith : _ ≤ C₀)
    have hdiv : ‖partialFourierTorus g k x‖ ≤
        C₀ * (1 + intNormSq k) ^ (-(M : ℝ)) * (1 + ‖x‖ ^ 2) ^ (-(M : ℝ)) := by
      rw [Real.rpow_neg (one_add_intNormSq_pos k).le, Real.rpow_natCast,
        Real.rpow_neg (by positivity), mul_assoc, ← mul_inv, ← div_eq_mul_inv,
        le_div_iff₀ (mul_pos hk_pos hx_pos)]; linarith
    exact hdiv.trans (mul_le_mul
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (one_le_one_add_intNormSq k) (by linarith)) hC₀.le)
      (Real.rpow_le_rpow_of_exponent_le (by nlinarith [norm_nonneg x]) (by linarith))
      (Real.rpow_nonneg (by positivity) _)
      (mul_nonneg hC₀.le (Real.rpow_nonneg (one_add_intNormSq_pos k).le _)))
  · intro hdecay
    have hmem := memTorusEuclidSchwartz_invPartialFourierTorus (partialFourierTorus f)
      (contDiff_partialFourierTorus hf_smooth) hdecay
    have heq : invPartialFourierTorus (partialFourierTorus f) = f := funext fun ⟨t, x⟩ ↦
      invPartialFourierTorus_partialFourierTorus_of_summable hf_smooth x
        (summable_norm_of_torusDecay hdecay x).of_norm t
    rwa [heq] at hmem
/-- Pointwise Fourier series inversion
$\mathcal{F}_{\mathbb{T}^m}^{-1}(\mathcal{F}_{\mathbb{T}^m}(f)) = f$ on
$\mathcal{S}(\mathbb{T}^m \times \mathbb{R}^n)$. -/
theorem invPartialFourierTorus_partialFourierTorus {m n : ℕ} (f : TorusEuclidSchwartz m n)
    (t : Torus m) (x : Euclid n) :
    invPartialFourierTorus (partialFourierTorus f) (t, x) = f (t, x) :=
  invPartialFourierTorus_partialFourierTorus_of_summable f.smooth x
    (summable_norm_of_torusDecay ((memTorusEuclidSchwartz_iff_partialFourierTorus_decay f.smooth).mp
      f.memTorusEuclidSchwartz) x).of_norm t
/-- Unconditional Fréchet convergence of the torus Fourier series of
$f \in \mathcal{S}(\mathbb{T}^m \times \mathbb{R}^n)$. -/
theorem hasSum_charTensorSchwartz_partialFourierTorus {m n : ℕ} (f : TorusEuclidSchwartz m n) :
    HasSum (fun k : Fin m → ℤ ↦ charTensorSchwartz k (partialFourierTorusSchwartzSlice f k)) f := by
  have hsum : Summable (fun k : Fin m → ℤ ↦
      charTensorSchwartz k (partialFourierTorusSchwartzSlice f k)) :=
    summable_charTensorSchwartz_of_slice_decay (partialFourierTorusSchwartzSlice f) fun r s M ↦ by
      obtain ⟨K, C, hCpos, hC⟩ :=
        one_add_intNormSq_pow_mul_seminorm_partialFourierTorusSchwartzSlice_le (m := m) (n := n)
          r s M
      exact ⟨C * gradedSeminorm m n K f + 1, by positivity, fun k ↦
        (le_mul_one_add_intNormSq_rpow_neg k M).mpr ((hC f k).trans (by linarith))⟩
  have heq : (∑' k : Fin m → ℤ,
      charTensorSchwartz k (partialFourierTorusSchwartzSlice f k)) = f := by
    ext ⟨t, x⟩
    change evalTorusEuclidCLM (t, x) (∑' k : Fin m → ℤ,
      charTensorSchwartz k (partialFourierTorusSchwartzSlice f k)) = f (t, x)
    rw [(evalTorusEuclidCLM (t, x)).map_tsum hsum, ← invPartialFourierTorus_partialFourierTorus f t
      x, invPartialFourierTorus_apply]
    refine tsum_congr fun k ↦ ?_
    change torusChar k t * (partialFourierTorusSchwartzSlice f k x) =
      partialFourierTorus f k x * torusChar k t
    rw [partialFourierTorusSchwartzSlice_apply, mul_comm]
  have hh := hsum.hasSum; rwa [heq] at hh

/-! ### Section 2: Euclidean partial Fourier decay, inversion, and `partialFourierRnCLE` -/

/-- The Euclidean partial Fourier transform equals the Fourier transform at $(2\pi)^{-1}\xi$. -/
theorem partialFourierRn_eq_fourier {m n : ℕ} (f : Torus m × Euclid n → ℂ)
    (t : Torus m) (ξ : Euclid n) :
    partialFourierRn f t ξ = 𝓕 (fun x ↦ f (t, x)) ((2 * Real.pi)⁻¹ • ξ) := by
  rw [partialFourierRn_def, Real.fourier_eq]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only
  have hchar : (𝐞 (-⟪x, (2 * Real.pi)⁻¹ • ξ⟫) : ℂ) = euclidChar (-ξ) x := by
    have h1 := (TauCeti.exp_inner_mul_I_eq_fourierChar x (-ξ)).symm
    rw [smul_neg, inner_neg_right] at h1; rw [h1, euclidChar_def, mul_comm]
  rw [Circle.smul_def, smul_eq_mul, hchar, mul_comm]
/-- Inverse partial Fourier transform in the Euclidean variable:
$\mathcal{F}_{\mathbb{R}^n}^{-1}(g)(t, x) =
(2\pi)^{-n} \int_{\mathbb{R}^n} g(t, \xi) e^{i x \cdot \xi}\,d\xi$. -/
@[expose] def invPartialFourierRn {m n : ℕ} (g : Torus m × Euclid n → ℂ)
    (t : Torus m) (x : Euclid n) : ℂ :=
  ((2 * Real.pi : ℂ) ^ n)⁻¹ * ∫ ξ : Euclid n, g (t, ξ) * euclidChar x ξ
theorem invPartialFourierRn_def {m n : ℕ} (g : Torus m × Euclid n → ℂ)
    (t : Torus m) (x : Euclid n) : invPartialFourierRn g t x =
      ((2 * Real.pi : ℂ) ^ n)⁻¹ * ∫ ξ : Euclid n, g (t, ξ) * euclidChar x ξ := rfl
/-- `invPartialFourierRn` equals the inverse Fourier transform of $\eta \mapsto g(t, 2\pi\eta)$. -/
theorem invPartialFourierRn_eq_fourierInv {m n : ℕ} (g : Torus m × Euclid n → ℂ)
    (t : Torus m) (x : Euclid n) :
    invPartialFourierRn g t x = 𝓕⁻ (fun η ↦ g (t, (2 * Real.pi) • η)) x := by
  rw [TauCeti.fourierInv_comp_smul (fun ξ ↦ g (t, ξ)) (2 * Real.pi) x,
    finrank_euclideanSpace_fin, abs_of_pos (pow_pos Real.two_pi_pos n), Real.fourierInv_eq,
    invPartialFourierRn_def, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  congr 1; refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_); dsimp only
  have hchar : (𝐞 ⟪ξ, (2 * Real.pi)⁻¹ • x⟫ : ℂ) = euclidChar x ξ := by
    rw [← TauCeti.exp_inner_mul_I_eq_fourierChar ξ x, euclidChar_def, real_inner_comm, mul_comm]
  rw [Circle.smul_def, smul_eq_mul, hchar, mul_comm]
private def sliceSchwartzCLM {m n : ℕ} (t : Torus m) :
    TorusEuclidSchwartz m n →L[ℂ] 𝓢(Euclid n, ℂ) :=
  let L : TorusEuclidSchwartz m n →ₗ[ℂ] 𝓢(Euclid n, ℂ) :=
    { toFun := fun f ↦ sliceSchwartz f t, map_add' := fun _ _ ↦ by ext; rfl
      map_smul' := fun _ _ ↦ by ext; rfl }
  ⟨L, WithSeminorms.continuous_of_isBounded TorusEuclidSchwartz.withSeminorms_graded
    (schwartz_withSeminorms ℂ (Euclid n) ℂ) L fun ⟨r, d⟩ ↦ by
      let Cx : ℝ := (2 : ℝ) ^ (r + 1) * (1 + (n : ℝ) ^ (2 * r)) *
        ((Fintype.piFinset (fun _ : Fin n ↦ Finset.range (4 * r + 1))).card : ℝ)
      let K : ℕ := 4 * r * n + d
      let C_val : ℝ := (n : ℝ) ^ d * Cx
      refine ⟨{K}, ⟨C_val, by positivity⟩, Seminorm.le_def.mpr fun f ↦ ?_⟩
      simp only [Seminorm.comp_apply, Finset.sup_singleton, schwartzSeminormFamily,
        gradedSeminormFamily_apply]
      change SchwartzMap.seminorm ℂ r d (sliceSchwartz f t) ≤ C_val * gradedSeminorm m n K f
      refine SchwartzMap.seminorm_le_bound ℂ r d _ (by positivity) fun x ↦ ?_
      exact (weighted_iteratedFDeriv_le_of_euclidPartialDeriv ((sliceSchwartz f t).smooth ⊤)
        (Cx * gradedSeminorm m n K f) (fun β hlen y ↦ by
          have hyr : ‖y‖ ^ r ≤ (1 + ‖y‖ ^ 2) ^ (r : ℝ) := by
            rw [Real.rpow_natCast]
            exact pow_le_pow_left₀ (norm_nonneg y) (by nlinarith [sq_nonneg (‖y‖ - 1)]) r
          change ‖y‖ ^ r * ‖euclidPartialDeriv β (fun z ↦ f (t, z)) y‖ ≤ _
          rw [euclidPartialDeriv_slice β f t y]
          exact (mul_le_mul_of_nonneg_right hyr (norm_nonneg _)).trans
            ((norm_le_one_add_norm_sq_pow_mul_gradedSeminorm r (derivTES 0 β f) t y).trans
              (mul_le_mul_of_nonneg_left ((gradedSeminorm_derivTES_le 0 β (4 * r * n) f).trans
                (gradedSeminorm_mono (by rw [multiIndexLen_zero, add_zero, hlen]) f))
                (by positivity)))) x).trans_eq (by dsimp [C_val]; ring)⟩
private def evalEuclidCLM {n : ℕ} (ξ : Euclid n) : 𝓢(Euclid n, ℂ) →L[ℂ] ℂ :=
  let L : 𝓢(Euclid n, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun φ ↦ φ ξ, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  ⟨L, WithSeminorms.continuous_normedSpace_rng ℂ (schwartz_withSeminorms ℂ (Euclid n) ℂ) L
    ⟨{(0, 0)}, 1, Seminorm.le_def.mpr fun φ ↦ by
      simp only [Seminorm.comp_apply, one_smul, Finset.sup_singleton, coe_normSeminorm,
        schwartzSeminormFamily]
      exact SchwartzMap.norm_le_seminorm ℂ φ ξ⟩⟩
private lemma seminorm_comp_partialFourierTorusSchwartzSlice_le {m n : ℕ}
    (T : 𝓢(Euclid n, ℂ) →L[ℂ] 𝓢(Euclid n, ℂ)) (r s M : ℕ) :
    ∃ (K : ℕ) (C : ℝ), 0 < C ∧ ∀ (f : TorusEuclidSchwartz m n) (k : Fin m → ℤ),
      (1 + intNormSq k) ^ M *
          SchwartzMap.seminorm ℝ r s (T (partialFourierTorusSchwartzSlice f k)) ≤
        C * gradedSeminorm m n K f := by
  have hq : Continuous ((SchwartzMap.seminorm ℝ r s).comp (T.restrictScalars ℝ).toLinearMap) :=
    ((schwartz_withSeminorms ℝ (Euclid n) ℂ).continuous_seminorm (r, s)).comp T.continuous
  obtain ⟨S, c, -, hc⟩ :=
    Seminorm.bound_sum_of_continuous (schwartz_withSeminorms ℝ (Euclid n) ℂ) _ hq
  choose Ki Ci hCi_pos hCi using fun i : ℕ × ℕ ↦
    one_add_intNormSq_pow_mul_seminorm_partialFourierTorusSchwartzSlice_le (m := m) (n := n)
      i.1 i.2 M
  let K : ℕ := S.sup Ki
  have hsum_nonneg : 0 ≤ ∑ i ∈ S, Ci i := Finset.sum_nonneg fun i _ ↦ (hCi_pos i).le
  refine ⟨K, (c : ℝ) * (∑ i ∈ S, Ci i) + 1, by positivity, fun f k ↦ ?_⟩
  have hT : SchwartzMap.seminorm ℝ r s (T (partialFourierTorusSchwartzSlice f k)) ≤
      (c : ℝ) * ∑ i ∈ S, SchwartzMap.seminorm ℝ i.1 i.2 (partialFourierTorusSchwartzSlice f k) := by
    simpa [schwartzSeminormFamily, NNReal.smul_def] using hc (partialFourierTorusSchwartzSlice f k)
  have hkM : 0 ≤ (1 + intNormSq k) ^ M := pow_nonneg (one_add_intNormSq_pos k).le M
  calc (1 + intNormSq k) ^ M * SchwartzMap.seminorm ℝ r s (T (partialFourierTorusSchwartzSlice f k))
      ≤ (1 + intNormSq k) ^ M * ((c : ℝ) *
          ∑ i ∈ S, SchwartzMap.seminorm ℝ i.1 i.2 (partialFourierTorusSchwartzSlice f k)) :=
        mul_le_mul_of_nonneg_left hT hkM
    _ = (c : ℝ) * ∑ i ∈ S, (1 + intNormSq k) ^ M *
          SchwartzMap.seminorm ℝ i.1 i.2 (partialFourierTorusSchwartzSlice f k) := by
        rw [← mul_assoc, mul_comm _ (c : ℝ), mul_assoc, Finset.mul_sum]
    _ ≤ (c : ℝ) * ∑ i ∈ S, Ci i * gradedSeminorm m n K f :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦ (hCi i f k).trans
          (mul_le_mul_of_nonneg_left (gradedSeminorm_mono (Finset.le_sup hi) f) (hCi_pos i).le)) c.2
    _ ≤ ((c : ℝ) * (∑ i ∈ S, Ci i) + 1) * gradedSeminorm m n K f := by
        rw [← Finset.sum_mul, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by linarith) (apply_nonneg _ _)
private lemma summable_charTensor_comp {m n : ℕ} (T : 𝓢(Euclid n, ℂ) →L[ℂ] 𝓢(Euclid n, ℂ))
    (f : TorusEuclidSchwartz m n) : Summable (fun k : Fin m → ℤ ↦
      charTensorSchwartz k (T (partialFourierTorusSchwartzSlice f k))) := by
  refine summable_charTensorSchwartz_of_slice_decay
    (fun k ↦ T (partialFourierTorusSchwartzSlice f k)) fun r s M ↦ ?_
  obtain ⟨K, C, hCpos, hC⟩ := seminorm_comp_partialFourierTorusSchwartzSlice_le T r s M
  exact ⟨C * gradedSeminorm m n K f + 1, by positivity, fun k ↦
    (le_mul_one_add_intNormSq_rpow_neg k M).mpr ((hC f k).trans (by linarith))⟩
private lemma tsum_charTensor_comp_apply {m n : ℕ} (T : 𝓢(Euclid n, ℂ) →L[ℂ] 𝓢(Euclid n, ℂ))
    (f : TorusEuclidSchwartz m n) (t : Torus m) (ξ : Euclid n) :
    (∑' k : Fin m → ℤ, charTensorSchwartz k (T (partialFourierTorusSchwartzSlice f k))) (t, ξ) =
      T (sliceSchwartz f t) ξ := by
  change evalTorusEuclidCLM (t, ξ)
    (∑' k : Fin m → ℤ, charTensorSchwartz k (T (partialFourierTorusSchwartzSlice f k))) = _
  rw [(evalTorusEuclidCLM (t, ξ)).map_tsum (summable_charTensor_comp T f)]
  let L : TorusEuclidSchwartz m n →L[ℂ] ℂ := (evalEuclidCLM ξ).comp (T.comp (sliceSchwartzCLM t))
  have hhas := L.hasSum (hasSum_charTensorSchwartz_partialFourierTorus f)
  refine (tsum_congr fun k ↦ ?_).trans hhas.tsum_eq
  have hslice : sliceSchwartzCLM t (charTensorSchwartz k (partialFourierTorusSchwartzSlice f k)) =
      (torusChar k t) • partialFourierTorusSchwartzSlice f k := by ext y; rfl
  change torusChar k t * T (partialFourierTorusSchwartzSlice f k) ξ =
    (T (sliceSchwartzCLM t (charTensorSchwartz k (partialFourierTorusSchwartzSlice f k)))) ξ
  rw [hslice, map_smul, smul_apply, smul_eq_mul]
private def liftEuclidCLM {m n : ℕ} (T : 𝓢(Euclid n, ℂ) →L[ℂ] 𝓢(Euclid n, ℂ)) :
    TorusEuclidSchwartz m n →L[ℂ] TorusEuclidSchwartz m n :=
  let L : TorusEuclidSchwartz m n →ₗ[ℂ] TorusEuclidSchwartz m n :=
    { toFun := fun f ↦
        ∑' k : Fin m → ℤ, charTensorSchwartz k (T (partialFourierTorusSchwartzSlice f k))
      map_add' := fun f g ↦ by
        ext ⟨t, ξ⟩; simp only [TorusEuclidSchwartz.add_apply, tsum_charTensor_comp_apply]
        change (T (sliceSchwartzCLM t (f + g))) ξ =
          (T (sliceSchwartzCLM t f)) ξ + (T (sliceSchwartzCLM t g)) ξ
        rw [map_add, map_add, add_apply]
      map_smul' := fun c f ↦ by
        ext ⟨t, ξ⟩
        simp only [RingHom.id_apply, TorusEuclidSchwartz.smul_apply, tsum_charTensor_comp_apply]
        change (T (sliceSchwartzCLM t (c • f))) ξ = c • (T (sliceSchwartzCLM t f)) ξ
        rw [map_smul, map_smul, smul_apply] }
  ⟨L, WithSeminorms.continuous_of_isBounded TorusEuclidSchwartz.withSeminorms_graded
    TorusEuclidSchwartz.withSeminorms_individual L fun ⟨α, β, γ⟩ ↦ by
      obtain ⟨K, C, hCpos, hC⟩ := seminorm_comp_partialFourierTorusSchwartzSlice_le
        (m := m) T (multiIndexLen γ) (multiIndexLen β) (multiIndexLen α + m + 1)
      let S_lat : ℝ := ∑' k : Fin m → ℤ, (1 + intNormSq k) ^ (-(m + 1 : ℝ))
      have hS_nonneg : 0 ≤ S_lat :=
        tsum_nonneg fun k ↦ Real.rpow_nonneg (one_add_intNormSq_pos k).le _
      refine ⟨{K}, ⟨C * S_lat, mul_nonneg hCpos.le hS_nonneg⟩, Seminorm.le_def.mpr fun f ↦ ?_⟩
      simp only [Seminorm.comp_apply, Finset.sup_singleton, gradedSeminormFamily_apply]
      change schwartzTorusSeminorm m n α β γ (L f) ≤ (C * S_lat) * gradedSeminorm m n K f
      have hq_cont := TorusEuclidSchwartz.withSeminorms_individual.continuous_seminorm (α, β, γ)
      have hterm_bd : ∀ k : Fin m → ℤ, schwartzTorusSeminorm m n α β γ
          (charTensorSchwartz k (T (partialFourierTorusSchwartzSlice f k))) ≤
          (C * gradedSeminorm m n K f) * (1 + intNormSq k) ^ (-(m + 1 : ℝ)) := fun k ↦
        schwartzTorusSeminorm_charTensor_le_of_seminorm_le α β γ k _
          ((le_mul_one_add_intNormSq_rpow_neg k _).mpr (hC f k))
      have hq_sum : Summable (fun k : Fin m → ℤ ↦ schwartzTorusSeminorm m n α β γ
          (charTensorSchwartz k (T (partialFourierTorusSchwartzSlice f k)))) :=
        Summable.of_nonneg_of_le (fun _ ↦ apply_nonneg _ _) hterm_bd
          (summable_one_add_intNormSq_pow_neg.mul_left _)
      exact (Seminorm.map_tsum_le hq_cont hq_sum).trans
        ((hq_sum.tsum_le_tsum hterm_bd (summable_one_add_intNormSq_pow_neg.mul_left _)).trans_eq
          (by rw [tsum_mul_left]; ring))⟩
private lemma liftEuclidCLM_apply {m n : ℕ} (T : 𝓢(Euclid n, ℂ) →L[ℂ] 𝓢(Euclid n, ℂ))
    (f : TorusEuclidSchwartz m n) (t : Torus m) (ξ : Euclid n) :
    liftEuclidCLM T f (t, ξ) = T (sliceSchwartz f t) ξ := tsum_charTensor_comp_apply T f t ξ
private def euclidScaledFourierCLM (n : ℕ) : 𝓢(Euclid n, ℂ) →L[ℂ] 𝓢(Euclid n, ℂ) :=
  (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.smulLeft
    (Units.mk0 (2 * Real.pi)⁻¹ (inv_ne_zero Real.two_pi_pos.ne')) : Euclid n ≃L[ℝ] Euclid n)).comp
    (SchwartzMap.fourierTransformCLM ℂ)
private def euclidScaledFourierInvCLM (n : ℕ) : 𝓢(Euclid n, ℂ) →L[ℂ] 𝓢(Euclid n, ℂ) :=
  (((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (LinearIsometryEquiv.neg ℝ (E := Euclid n)).toContinuousLinearEquiv).comp
    (SchwartzMap.fourierTransformCLM ℂ)).comp
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.smulLeft
      (Units.mk0 (2 * Real.pi) Real.two_pi_pos.ne') : Euclid n ≃L[ℝ] Euclid n)))
/-- Continuous linear map $\mathcal{F}_{\mathbb{R}^n}$ on $\mathcal{S}(\mathbb{T}^m \times
\mathbb{R}^n)$. -/
def partialFourierRnCLM (m n : ℕ) : TorusEuclidSchwartz m n →L[ℂ] TorusEuclidSchwartz m n :=
  liftEuclidCLM (euclidScaledFourierCLM n)
@[simp, grind =] theorem partialFourierRnCLM_apply {m n : ℕ} (f : TorusEuclidSchwartz m n)
    (t : Torus m) (ξ : Euclid n) : partialFourierRnCLM m n f (t, ξ) = partialFourierRn f t ξ := by
  rw [partialFourierRnCLM, liftEuclidCLM_apply, partialFourierRn_eq_fourier]; rfl
/-- Continuous linear map $\mathcal{F}_{\mathbb{R}^n}^{-1}$ on $\mathcal{S}(\mathbb{T}^m \times
\mathbb{R}^n)$. -/
def invPartialFourierRnCLM (m n : ℕ) : TorusEuclidSchwartz m n →L[ℂ] TorusEuclidSchwartz m n :=
  liftEuclidCLM (euclidScaledFourierInvCLM n)
@[simp, grind =] theorem invPartialFourierRnCLM_apply {m n : ℕ} (f : TorusEuclidSchwartz m n)
    (t : Torus m) (x : Euclid n) :
    invPartialFourierRnCLM m n f (t, x) = invPartialFourierRn f t x := by
  rw [invPartialFourierRnCLM, liftEuclidCLM_apply, invPartialFourierRn_eq_fourierInv]
  let ψ : 𝓢(Euclid n, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * Real.pi) Real.two_pi_pos.ne') :
      Euclid n ≃L[ℝ] Euclid n) (sliceSchwartz f t)
  change (𝓕⁻ ψ) x = _; rw [SchwartzMap.fourierInv_coe]; rfl
private lemma euclidScaledFourier_left_inv {n : ℕ} (φ : 𝓢(Euclid n, ℂ)) :
    euclidScaledFourierInvCLM n (euclidScaledFourierCLM n φ) = φ := by
  let ψf := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.smulLeft
    (Units.mk0 (2 * Real.pi) Real.two_pi_pos.ne') : Euclid n ≃L[ℝ] Euclid n)
    (euclidScaledFourierCLM n φ)
  have h : ψf = 𝓕 φ := by
    ext η; change (𝓕 φ) ((2 * Real.pi)⁻¹ • ((2 * Real.pi) • η)) = (𝓕 φ) η
    rw [smul_smul, inv_mul_cancel₀ Real.two_pi_pos.ne', one_smul]
  change 𝓕⁻ ψf = φ; rw [h, FourierPair.fourierInv_fourier_eq]
private lemma euclidScaledFourier_right_inv {n : ℕ} (ψ : 𝓢(Euclid n, ℂ)) :
    euclidScaledFourierCLM n (euclidScaledFourierInvCLM n ψ) = ψ := by
  let ψs := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.smulLeft
    (Units.mk0 (2 * Real.pi) Real.two_pi_pos.ne') : Euclid n ≃L[ℝ] Euclid n) ψ
  have h : euclidScaledFourierInvCLM n ψ = 𝓕⁻ ψs := rfl
  ext ξ; rw [h]; change (𝓕 (𝓕⁻ ψs)) ((2 * Real.pi)⁻¹ • ξ) = ψ ξ
  rw [FourierInvPair.fourier_fourierInv_eq]
  change ψ ((2 * Real.pi) • ((2 * Real.pi)⁻¹ • ξ)) = ψ ξ
  rw [smul_smul, mul_inv_cancel₀ Real.two_pi_pos.ne', one_smul]
/-- Continuous linear equivalence $\mathcal{F}_{\mathbb{R}^n}$ on $\mathcal{S}(\mathbb{T}^m \times
\mathbb{R}^n)$ with inverse `invPartialFourierRnCLM`. -/
def partialFourierRnCLE (m n : ℕ) : TorusEuclidSchwartz m n ≃L[ℂ] TorusEuclidSchwartz m n :=
  ContinuousLinearEquiv.equivOfInverse (partialFourierRnCLM m n) (invPartialFourierRnCLM m n)
    (fun f ↦ by
      ext ⟨t, x⟩; rw [invPartialFourierRnCLM, partialFourierRnCLM, liftEuclidCLM_apply]
      have hs : sliceSchwartz (liftEuclidCLM (euclidScaledFourierCLM n) f) t =
          euclidScaledFourierCLM n (sliceSchwartz f t) :=
        SchwartzMap.ext fun y ↦ liftEuclidCLM_apply _ f t y
      rw [hs, euclidScaledFourier_left_inv]; rfl)
    (fun f ↦ by
      ext ⟨t, ξ⟩; rw [partialFourierRnCLM, invPartialFourierRnCLM, liftEuclidCLM_apply]
      have hs : sliceSchwartz (liftEuclidCLM (euclidScaledFourierInvCLM n) f) t =
          euclidScaledFourierInvCLM n (sliceSchwartz f t) :=
        SchwartzMap.ext fun y ↦ liftEuclidCLM_apply _ f t y
      rw [hs, euclidScaledFourier_right_inv]; rfl)
@[simp] theorem partialFourierRnCLE_apply {m n : ℕ} (f : TorusEuclidSchwartz m n) :
    partialFourierRnCLE m n f = partialFourierRnCLM m n f := by rfl
@[simp] theorem partialFourierRnCLE_symm_apply {m n : ℕ} (f : TorusEuclidSchwartz m n) :
    (partialFourierRnCLE m n).symm f = invPartialFourierRnCLM m n f := by rfl
/-- Pointwise Fourier inversion $\mathcal{F}_{\mathbb{R}^n}^{-1}(\mathcal{F}_{\mathbb{R}^n}(f)) = f$
on $\mathcal{S}(\mathbb{T}^m \times \mathbb{R}^n)$. -/
theorem invPartialFourierRn_partialFourierRn {m n : ℕ} (f : TorusEuclidSchwartz m n)
    (t : Torus m) (x : Euclid n) :
    invPartialFourierRn (fun p ↦ partialFourierRn f p.1 p.2) t x = f (t, x) := by
  have hfn : (fun p : Torus m × Euclid n ↦ partialFourierRn f p.1 p.2) =
      partialFourierRnCLM m n f := funext fun ⟨_, _⟩ ↦ (partialFourierRnCLM_apply f _ _).symm
  rw [hfn, ← invPartialFourierRnCLM_apply]
  exact congr_arg (fun F : TorusEuclidSchwartz m n ↦ F (t, x))
    ((partialFourierRnCLE m n).symm_apply_apply f)
/-- Pointwise Fourier inversion $\mathcal{F}_{\mathbb{R}^n}(\mathcal{F}_{\mathbb{R}^n}^{-1}(f)) = f$
on $\mathcal{S}(\mathbb{T}^m \times \mathbb{R}^n)$. -/
theorem partialFourierRn_invPartialFourierRn {m n : ℕ} (f : TorusEuclidSchwartz m n)
    (t : Torus m) (ξ : Euclid n) :
    partialFourierRn (fun p ↦ invPartialFourierRn f p.1 p.2) t ξ = f (t, ξ) := by
  have hfn : (fun p : Torus m × Euclid n ↦ invPartialFourierRn f p.1 p.2) =
      invPartialFourierRnCLM m n f := funext fun ⟨_, _⟩ ↦ (invPartialFourierRnCLM_apply f _ _).symm
  rw [hfn, ← partialFourierRnCLM_apply]
  exact congr_arg (fun F : TorusEuclidSchwartz m n ↦ F (t, ξ))
    ((partialFourierRnCLE m n).apply_symm_apply f)
/-- Without the $(2\pi)^{-n}$ factor, the inverse Euclidean Fourier integral of
$\mathcal{F}_{\mathbb{R}^n}(f)$ equals $(2\pi)^n f$. -/
theorem unnormalizedInvPartialFourierRn_partialFourierRn_eq_two_pi_pow_mul {m n : ℕ}
    (f : TorusEuclidSchwartz m n) (p : Torus m × Euclid n) :
    ∫ ξ : Euclid n, partialFourierRn f p.1 ξ * euclidChar p.2 ξ =
      (2 * Real.pi : ℂ) ^ n * f p := by
  have hinv := invPartialFourierRn_partialFourierRn f p.1 p.2; rw [invPartialFourierRn_def] at hinv
  have h2pi : ((2 * Real.pi : ℂ) ^ n) ≠ 0 :=
    pow_ne_zero n (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
  exact (inv_mul_eq_iff_eq_mul₀ h2pi).mp hinv
theorem unnormalizedInvPartialFourierRn_partialFourierRn_ne {m n : ℕ} (hn : 1 ≤ n)
    (f : TorusEuclidSchwartz m n) (p : Torus m × Euclid n) (hfp : f p ≠ 0) :
    (∫ ξ : Euclid n, partialFourierRn f p.1 ξ * euclidChar p.2 ξ) ≠ f p := by
  rw [unnormalizedInvPartialFourierRn_partialFourierRn_eq_two_pi_pow_mul]; intro heq
  have hgt : (1 : ℝ) < (2 * Real.pi) ^ n :=
    one_lt_pow₀ (by linarith [Real.two_le_pi]) (Nat.one_le_iff_ne_zero.mp hn)
  have h1 : ((2 * Real.pi : ℂ) ^ n - 1) * f p = 0 := by linear_combination heq
  rcases mul_eq_zero.mp h1 with hpow | hf0
  · have hre : (((2 * Real.pi) ^ n : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
      push_cast; exact sub_eq_zero.mp hpow
    exact hgt.ne' (Complex.ofReal_injective hre)
  · exact hfp hf0
/-- Concrete Gaussian witness $(t, x) \mapsto e^{-\|x\|^2}$ in
$\mathcal{S}(\mathbb{T}^1 \times \mathbb{R}^1)$. -/
def gaussianTorusEuclidSchwartz : TorusEuclidSchwartz 1 1 :=
  charTensorSchwartz 0 (SchwartzMap.gaussian (V := Euclid 1) (b := (1 : ℂ)) (by simp))
@[simp] theorem gaussianTorusEuclidSchwartz_zero : gaussianTorusEuclidSchwartz (0, 0) = 1 := by
  simp [gaussianTorusEuclidSchwartz, charTensorSchwartz_apply, SchwartzMap.gaussian_apply]
theorem unnormalizedInvPartialFourierRn_gaussian_zero_ne :
    (∫ ξ : Euclid 1, partialFourierRn gaussianTorusEuclidSchwartz 0 ξ * euclidChar 0 ξ) ≠
      gaussianTorusEuclidSchwartz (0, 0) :=
  unnormalizedInvPartialFourierRn_partialFourierRn_ne le_rfl gaussianTorusEuclidSchwartz (0, 0)
    (by simp)
private lemma eq_of_partialFourierTorus_eq {m n : ℕ} {f₁ f₂ : Torus m × Euclid n → ℂ}
    (hf₁ : IsSmoothTorusEuclid f₁) (hf₂ : IsSmoothTorusEuclid f₂)
    (h : partialFourierTorus f₁ = partialFourierTorus f₂) : f₁ = f₂ := by
  ext ⟨t, x⟩
  have hsm : ∀ {g : Torus m × Euclid n → ℂ}, IsSmoothTorusEuclid g →
      (fun z : UnitAddTorus (Fin m) ↦ g (unitToTorus z, x)) ∈
        TauCeti.UnitAddTorus.smoothFunctions (Fin m) := fun {g} hg ↦ by
    rw [TauCeti.UnitAddTorus.mem_smoothFunctions]
    have hfn : (fun u : Fin m → ℝ ↦ g (unitToTorus (fun i ↦ (u i : UnitAddCircle)), x)) =
        fun u ↦ liftTorusEuclid g ((2 * Real.pi) • u, x) := by ext u; simp [unitToTorus_coe]
    rw [hfn]; exact hg.comp ((contDiff_const_smul (2 * Real.pi)).prodMk contDiff_const)
  have heq := TauCeti.UnitAddTorus.eq_of_mFourierCoeff_eq (hsm hf₁) (hsm hf₂) fun k ↦ by
    rw [← partialFourierTorus_eq_mFourierCoeff, ← partialFourierTorus_eq_mFourierCoeff, h]
  simpa [unitToTorus_torusToUnit] using congr_fun heq (torusToUnit t)
private lemma deriv_decay_of_schwartz {m n : ℕ} (G : TorusEuclidSchwartz m n)
    (α : Fin m → ℕ) (β : Fin n → ℕ) (N : ℝ) (_hN : 0 < N) :
    ∃ C > 0, ∀ (t : Torus m) (ξ : Euclid n),
      ‖partialDerivTorusEuclid α β G (t, ξ)‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ (-N / 2) := by
  let M : ℕ := ⌈N / 2⌉₊
  let H := derivTES α β G
  let C₀ : ℝ := (2 : ℝ) ^ (M + 1) * (1 + (n : ℝ) ^ (2 * M)) *
    ((Fintype.piFinset (fun _ : Fin n ↦ Finset.range (4 * M + 1))).card : ℝ) *
    gradedSeminorm m n (4 * M * n) H + 1
  have hC₀ : 0 < C₀ := by positivity
  refine ⟨C₀, hC₀, fun t ξ ↦ ?_⟩
  have hM : N / 2 ≤ (M : ℝ) := Nat.le_ceil (N / 2)
  have hξ_pos : 0 < (1 + ‖ξ‖ ^ 2) ^ (M : ℝ) := by positivity
  have hbd : (1 + ‖ξ‖ ^ 2) ^ (M : ℝ) * ‖H (t, ξ)‖ ≤ C₀ :=
    (norm_le_one_add_norm_sq_pow_mul_gradedSeminorm M H t ξ).trans (by dsimp only [C₀]; linarith)
  have hdiv : ‖H (t, ξ)‖ ≤ C₀ * (1 + ‖ξ‖ ^ 2) ^ (-(M : ℝ)) := by
    rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, le_div_iff₀' hξ_pos]; exact hbd
  exact hdiv.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by nlinarith [norm_nonneg ξ]) (by linarith)) hC₀.le)
private lemma abs_euclidMonomial_le_rpow {n : ℕ} (γ : Fin n → ℕ) (ξ : Euclid n) :
    |euclidMonomial γ ξ| ≤ (1 + ‖ξ‖ ^ 2) ^ (multiIndexLen γ : ℝ) := by
  rw [Real.rpow_natCast]
  exact (abs_euclidMonomial_le_norm_pow γ ξ).trans
    (pow_le_pow_left₀ (norm_nonneg ξ) (by nlinarith [sq_nonneg (‖ξ‖ - 1)]) _)
/-- Characterization of $\mathcal{S}(\mathbb{T}^m \times \mathbb{R}^n)$ by smoothness and rapid
decay of $\widehat{f}(t, \xi)$ and its mixed partial derivatives. -/
theorem memTorusEuclidSchwartz_iff_partialFourierRn_decay {m n : ℕ}
    {f : Torus m × Euclid n → ℂ} (hf_smooth : IsSmoothTorusEuclid f) (hf_int : Integrable f) :
    MemTorusEuclidSchwartz f ↔ IsSmoothTorusEuclid (fun p ↦ partialFourierRn f p.1 p.2) ∧
      ∀ (α : Fin m → ℕ) (β : Fin n → ℕ) (N : ℝ), 0 < N →
        ∃ C > 0, ∀ (t : Torus m) (ξ : Euclid n),
          ‖partialDerivTorusEuclid α β (fun p ↦ partialFourierRn f p.1 p.2) (t, ξ)‖ ≤
            C * (1 + ‖ξ‖ ^ 2) ^ (-N / 2) := by
  constructor
  · rintro ⟨F, rfl⟩
    have hG_eq : (fun p : Torus m × Euclid n ↦ partialFourierRn F p.1 p.2) =
        partialFourierRnCLM m n F := funext fun ⟨t, ξ⟩ ↦ (partialFourierRnCLM_apply F t ξ).symm
    rw [hG_eq]
    exact ⟨(partialFourierRnCLM m n F).smooth, deriv_decay_of_schwartz (partialFourierRnCLM m n F)⟩
  · rintro ⟨hhat_smooth, hhat_decay⟩
    let g₀ : Torus m × Euclid n → ℂ := fun p ↦ partialFourierRn f p.1 p.2
    have hg₀_mem : MemTorusEuclidSchwartz g₀ := by
      rw [memTorusEuclidSchwartz_iff]; refine ⟨hhat_smooth, fun α β γ ↦ ?_⟩
      let N : ℝ := 2 * (multiIndexLen γ : ℝ) + 2
      obtain ⟨C, hCpos, hC⟩ := hhat_decay α β N (by positivity)
      refine ⟨C, fun t ξ ↦ ?_⟩
      have hmon := (abs_euclidMonomial_le_rpow γ ξ).trans
        (Real.rpow_le_rpow_of_exponent_le (by nlinarith [norm_nonneg ξ])
          (by dsimp only [N]; linarith [Nat.cast_nonneg (α := ℝ) (multiIndexLen γ)] :
            (multiIndexLen γ : ℝ) ≤ N / 2))
      exact (mul_le_mul hmon (hC t ξ) (norm_nonneg _) (by positivity)).trans_eq <| by
        rw [show -N / 2 = -(N / 2) by ring, show (1 + ‖ξ‖ ^ 2) ^ (N / 2) *
          (C * (1 + ‖ξ‖ ^ 2) ^ (-(N / 2))) =
          C * ((1 + ‖ξ‖ ^ 2) ^ (N / 2) * (1 + ‖ξ‖ ^ 2) ^ (-(N / 2))) by ring,
          rpow_mul_rpow_neg_cancel (by positivity), mul_one]
    obtain ⟨G, hG⟩ := hg₀_mem
    let H := invPartialFourierRnCLM m n G
    have hae : ∀ᵐ t : Torus m, Integrable (fun x : Euclid n ↦ f (t, x)) := by
      rw [Measure.volume_eq_prod (Torus m) (Euclid n)] at hf_int; exact hf_int.prod_right_ae
    have hH_ae : ∀ x : Euclid n, (fun t : Torus m ↦ H (t, x)) =ᵐ[volume] fun t ↦ f (t, x) :=
      fun x ↦ hae.mono fun t ht_int ↦ by
        dsimp only [H]; rw [invPartialFourierRnCLM_apply, hG, invPartialFourierRn_eq_fourierInv]
        have hfour : (fun η : Euclid n ↦ g₀ (t, (2 * Real.pi) • η)) = 𝓕 (fun y ↦ f (t, y)) :=
          funext fun η ↦ by
            dsimp only [g₀]
            rw [partialFourierRn_eq_fourier, smul_smul, inv_mul_cancel₀ Real.two_pi_pos.ne',
              one_smul]
        have hfour_int : Integrable (𝓕 (fun y ↦ f (t, y))) := by
          rw [← hfour, ← hG]
          exact (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
            (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * Real.pi) Real.two_pi_pos.ne') :
              Euclid n ≃L[ℝ] Euclid n) (sliceSchwartz G t)).integrable
        rw [hfour]
        exact congr_fun
          ((hf_smooth.continuous.comp (continuous_const.prodMk continuous_id)).fourierInv_fourier_eq
            ht_int hfour_int) x
    exact ⟨H, eq_of_partialFourierTorus_eq H.smooth hf_smooth <| by
      ext k x; rw [partialFourierTorus_def, partialFourierTorus_def]; congr 1
      exact integral_congr_ae ((hH_ae x).mono fun t ht ↦ by dsimp only at ht ⊢; rw [ht])⟩
/-- Invariance of $\mathcal{S}(\mathbb{T}^m \times \mathbb{R}^n)$ under the Euclidean partial
Fourier transform for smooth integrable functions. -/
theorem memTorusEuclidSchwartz_iff_partialFourierRn_mem {m n : ℕ}
    {f : Torus m × Euclid n → ℂ} (hf_smooth : IsSmoothTorusEuclid f) (hf_int : Integrable f) :
    MemTorusEuclidSchwartz f ↔ MemTorusEuclidSchwartz (fun p ↦ partialFourierRn f p.1 p.2) := by
  refine ⟨fun ⟨F, hF⟩ ↦ ?_, fun ⟨G, hG⟩ ↦ ?_⟩
  · subst hF; exact ⟨partialFourierRnCLM m n F, funext fun ⟨t, ξ⟩ ↦ partialFourierRnCLM_apply F t ξ⟩
  · rw [memTorusEuclidSchwartz_iff_partialFourierRn_decay hf_smooth hf_int, ← hG]
    exact ⟨G.smooth, deriv_decay_of_schwartz G⟩

/-! ### Section 3: Mixed partial Fourier decay characterization and synthesis -/

/-- Inverse mixed partial Fourier transform:
$\mathcal{F}^{-1}(g)(t, x) = \sum_{k \in \mathbb{Z}^m}
\left((2\pi)^{-n} \int_{\mathbb{R}^n} g(k, \xi) e^{i x \cdot \xi}\,d\xi\right) e^{i k \cdot t}$. -/
@[expose] def invMixedPartialFourier {m n : ℕ} (g : (Fin m → ℤ) → Euclid n → ℂ)
    (p : Torus m × Euclid n) : ℂ :=
  ∑' k : Fin m → ℤ,
    (((2 * Real.pi : ℂ) ^ n)⁻¹ * ∫ ξ : Euclid n, g k ξ * euclidChar p.2 ξ) * torusChar k p.1
theorem invMixedPartialFourier_def {m n : ℕ} (g : (Fin m → ℤ) → Euclid n → ℂ)
    (p : Torus m × Euclid n) : invMixedPartialFourier g p = ∑' k : Fin m → ℤ,
      (((2 * Real.pi : ℂ) ^ n)⁻¹ * ∫ ξ : Euclid n, g k ξ * euclidChar p.2 ξ) * torusChar k p.1 :=
  rfl
@[simp, grind =] theorem invMixedPartialFourier_apply {m n : ℕ} (g : (Fin m → ℤ) → Euclid n → ℂ)
    (t : Torus m) (x : Euclid n) : invMixedPartialFourier g (t, x) = ∑' k : Fin m → ℤ,
      (((2 * Real.pi : ℂ) ^ n)⁻¹ * ∫ ξ : Euclid n, g k ξ * euclidChar x ξ) * torusChar k t := rfl
/-- Mixed Fourier synthesis of rapidly decaying smooth slices into
$\mathcal{S}(\mathbb{T}^m \times \mathbb{R}^n)$. -/
def invMixedPartialFourierSchwartz {m n : ℕ} (g : (Fin m → ℤ) → Euclid n → ℂ)
    (hg_smooth : ∀ k : Fin m → ℤ, ContDiff ℝ ∞ (g k))
    (hg_decay : ∀ (β : Fin n → ℕ) (N : ℝ), 0 < N → ∃ C > 0, ∀ (k : Fin m → ℤ) (ξ : Euclid n),
      ‖euclidPartialDeriv β (g k) ξ‖ ≤
        C * (1 + intNormSq k) ^ (-N / 2) * (1 + ‖ξ‖ ^ 2) ^ (-N / 2)) :
    TorusEuclidSchwartz m n :=
  invPartialFourierRnCLM m n (invPartialFourierTorusSchwartz g hg_smooth hg_decay)
@[simp, grind =] theorem coe_invMixedPartialFourierSchwartz {m n : ℕ}
    (g : (Fin m → ℤ) → Euclid n → ℂ) (hg_smooth : ∀ k : Fin m → ℤ, ContDiff ℝ ∞ (g k))
    (hg_decay : ∀ (β : Fin n → ℕ) (N : ℝ), 0 < N → ∃ C > 0, ∀ (k : Fin m → ℤ) (ξ : Euclid n),
      ‖euclidPartialDeriv β (g k) ξ‖ ≤
        C * (1 + intNormSq k) ^ (-N / 2) * (1 + ‖ξ‖ ^ 2) ^ (-N / 2)) :
    ((invMixedPartialFourierSchwartz g hg_smooth hg_decay : TorusEuclidSchwartz m n) :
      Torus m × Euclid n → ℂ) = invMixedPartialFourier g := by
  let Ψ := invPartialFourierTorusSchwartz g hg_smooth hg_decay
  ext ⟨t, x⟩
  let L : TorusEuclidSchwartz m n →L[ℂ] ℂ :=
    (evalTorusEuclidCLM (t, x)).comp (invPartialFourierRnCLM m n)
  have hhas := L.hasSum (hasSum_charTensorSchwartz_partialFourierTorus Ψ)
  change L Ψ = _; rw [← hhas.tsum_eq, invMixedPartialFourier_apply]; refine tsum_congr fun k ↦ ?_
  change invPartialFourierRnCLM m n
      (charTensorSchwartz k (partialFourierTorusSchwartzSlice Ψ k)) (t, x) = _
  rw [invPartialFourierRnCLM_apply, invPartialFourierRn_def]
  have hpt : (fun ξ : Euclid n ↦
      charTensorSchwartz k (partialFourierTorusSchwartzSlice Ψ k) (t, ξ) * euclidChar x ξ) =
      fun ξ ↦ torusChar k t * (g k ξ * euclidChar x ξ) := funext fun ξ ↦ by
    rw [charTensorSchwartz_apply, partialFourierTorusSchwartzSlice_apply,
      partialFourierTorus_invPartialFourierTorusSchwartz g hg_smooth hg_decay]; ring
  rw [hpt, integral_const_mul]; ring
theorem memTorusEuclidSchwartz_invMixedPartialFourier {m n : ℕ}
    (g : (Fin m → ℤ) → Euclid n → ℂ) (hg_smooth : ∀ k : Fin m → ℤ, ContDiff ℝ ∞ (g k))
    (hg_decay : ∀ (β : Fin n → ℕ) (N : ℝ), 0 < N → ∃ C > 0, ∀ (k : Fin m → ℤ) (ξ : Euclid n),
      ‖euclidPartialDeriv β (g k) ξ‖ ≤
        C * (1 + intNormSq k) ^ (-N / 2) * (1 + ‖ξ‖ ^ 2) ^ (-N / 2)) :
    MemTorusEuclidSchwartz (invMixedPartialFourier g) :=
  ⟨invMixedPartialFourierSchwartz g hg_smooth hg_decay,
    coe_invMixedPartialFourierSchwartz g hg_smooth hg_decay⟩
theorem mixedPartialFourier_invMixedPartialFourierSchwartz {m n : ℕ}
    (g : (Fin m → ℤ) → Euclid n → ℂ) (hg_smooth : ∀ k : Fin m → ℤ, ContDiff ℝ ∞ (g k))
    (hg_decay : ∀ (β : Fin n → ℕ) (N : ℝ), 0 < N → ∃ C > 0, ∀ (k : Fin m → ℤ) (ξ : Euclid n),
      ‖euclidPartialDeriv β (g k) ξ‖ ≤
        C * (1 + intNormSq k) ^ (-N / 2) * (1 + ‖ξ‖ ^ 2) ^ (-N / 2)) :
    mixedPartialFourier (invMixedPartialFourierSchwartz g hg_smooth hg_decay) = g := by
  ext k ξ; rw [mixedPartialFourier_eq_partialFourierTorus_partialFourierRn]
  have hfn : (fun p : Torus m × Euclid n ↦
      partialFourierRn (invMixedPartialFourierSchwartz g hg_smooth hg_decay) p.1 p.2) =
      invPartialFourierTorusSchwartz g hg_smooth hg_decay := funext fun ⟨t, η⟩ ↦ by
    change partialFourierRn (invPartialFourierRnCLM m n
      (invPartialFourierTorusSchwartz g hg_smooth hg_decay)) t η = _
    rw [← partialFourierRnCLM_apply]
    exact congr_arg (fun F : TorusEuclidSchwartz m n ↦ F (t, η))
      ((partialFourierRnCLE m n).apply_symm_apply _)
  rw [hfn, partialFourierTorus_invPartialFourierTorusSchwartz]
theorem mixedPartialFourier_invMixedPartialFourier {m n : ℕ}
    (g : (Fin m → ℤ) → Euclid n → ℂ) (hg_smooth : ∀ k : Fin m → ℤ, ContDiff ℝ ∞ (g k))
    (hg_decay : ∀ (β : Fin n → ℕ) (N : ℝ), 0 < N → ∃ C > 0, ∀ (k : Fin m → ℤ) (ξ : Euclid n),
      ‖euclidPartialDeriv β (g k) ξ‖ ≤
        C * (1 + intNormSq k) ^ (-N / 2) * (1 + ‖ξ‖ ^ 2) ^ (-N / 2)) :
    mixedPartialFourier (invMixedPartialFourier g) = g := by
  rw [← coe_invMixedPartialFourierSchwartz g hg_smooth hg_decay]
  exact mixedPartialFourier_invMixedPartialFourierSchwartz g hg_smooth hg_decay
private lemma mixedPartialFourier_eq_partialFourierTorus_clm {m n : ℕ}
    (F : TorusEuclidSchwartz m n) :
    mixedPartialFourier F = partialFourierTorus (partialFourierRnCLM m n F) :=
  funext fun _ ↦ funext fun _ ↦ by
    rw [mixedPartialFourier_eq_partialFourierTorus_partialFourierRn]
    congr 1; exact funext fun ⟨_, _⟩ ↦ (partialFourierRnCLM_apply F _ _).symm
private lemma fourier_partialFourierTorus_eq {m n : ℕ} {h : Torus m × Euclid n → ℂ}
    (hh_int : Integrable h) (k : Fin m → ℤ) :
    (fun η : Euclid n ↦ mixedPartialFourier h k ((2 * Real.pi) • η)) =
      𝓕 (partialFourierTorus h k) := funext fun η ↦ by
  rw [mixedPartialFourier_eq_integral_partialFourierTorus hh_int k, Real.fourier_eq]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_); dsimp only
  have hchar : (𝐞 (-⟪y, η⟫) : ℂ) = euclidChar (-((2 * Real.pi) • η)) y := by
    have h1 := (TauCeti.exp_inner_mul_I_eq_fourierChar y (-((2 * Real.pi) • η))).symm
    rw [smul_neg, inner_neg_right, smul_smul, inv_mul_cancel₀ Real.two_pi_pos.ne', one_smul] at h1
    rw [h1, euclidChar_def, mul_comm]
  rw [Circle.smul_def, smul_eq_mul, hchar, mul_comm]
/-- Characterization of $\mathcal{S}(\mathbb{T}^m \times \mathbb{R}^n)$ by smoothness and rapid
decay of $\widehat{\widehat{f}}(k, \xi)$ and its Euclidean partial derivatives. -/
theorem memTorusEuclidSchwartz_iff_mixedPartialFourier_decay_no_monomial {m n : ℕ}
    {f : Torus m × Euclid n → ℂ} (hf_smooth : IsSmoothTorusEuclid f) (hf_int : Integrable f) :
    MemTorusEuclidSchwartz f ↔ (∀ k : Fin m → ℤ, ContDiff ℝ ∞ (mixedPartialFourier f k)) ∧
      ∀ (β : Fin n → ℕ) (N : ℝ), 0 < N → ∃ C > 0, ∀ (k : Fin m → ℤ) (ξ : Euclid n),
        ‖euclidPartialDeriv β (mixedPartialFourier f k) ξ‖ ≤
          C * (1 + intNormSq k) ^ (-N / 2) * (1 + ‖ξ‖ ^ 2) ^ (-N / 2) := by
  constructor
  · rintro ⟨F, rfl⟩; rw [mixedPartialFourier_eq_partialFourierTorus_clm]
    exact ⟨contDiff_partialFourierTorus (partialFourierRnCLM m n F).smooth,
      (memTorusEuclidSchwartz_iff_partialFourierTorus_decay (partialFourierRnCLM m n F).smooth).mp
        (partialFourierRnCLM m n F).memTorusEuclidSchwartz⟩
  · rintro ⟨hg_smooth, hg_decay⟩
    let F := invMixedPartialFourierSchwartz (mixedPartialFourier f) hg_smooth hg_decay
    have hF_mixed := mixedPartialFourier_invMixedPartialFourierSchwartz _ hg_smooth hg_decay
    have htorus_eq : partialFourierTorus f = partialFourierTorus F := funext fun k ↦ funext fun x ↦
      by
        have hf_eq := fourier_partialFourierTorus_eq hf_int k
        have hF_eq := fourier_partialFourierTorus_eq (integrable_torusEuclidSchwartz F) k
        have hF_int : Integrable (𝓕 (partialFourierTorus F k)) :=
          (𝓕 (partialFourierTorusSchwartzSlice F k)).integrable
        have hf_int_four : Integrable (𝓕 (partialFourierTorus f k)) := by
          rw [← hf_eq, ← hF_mixed, hF_eq]; exact hF_int
        have h1 := congr_fun
          ((contDiff_partialFourierTorus hf_smooth k).continuous.fourierInv_fourier_eq
            (integrable_partialFourierTorus_euclid hf_int k) hf_int_four) x
        have h2 := congr_fun
          ((contDiff_partialFourierTorus F.smooth k).continuous.fourierInv_fourier_eq
            (integrable_partialFourierTorus_euclid (integrable_torusEuclidSchwartz F) k) hF_int) x
        rw [← h1, ← h2, ← hf_eq, ← hF_eq, hF_mixed]
    exact ⟨F, eq_of_partialFourierTorus_eq F.smooth hf_smooth htorus_eq.symm⟩
/-- Characterization of $\mathcal{S}(\mathbb{T}^m \times \mathbb{R}^n)$ by smoothness and
monomial-weighted rapid decay of $\widehat{\widehat{f}}(k, \xi)$. -/
theorem memTorusEuclidSchwartz_iff_mixedPartialFourier_decay {m n : ℕ}
    {f : Torus m × Euclid n → ℂ} (hf_smooth : IsSmoothTorusEuclid f) (hf_int : Integrable f) :
    MemTorusEuclidSchwartz f ↔ (∀ k : Fin m → ℤ, ContDiff ℝ ∞ (mixedPartialFourier f k)) ∧
      ∀ (β γ : Fin n → ℕ) (N : ℝ), 0 < N → ∃ C > 0, ∀ (k : Fin m → ℤ) (ξ : Euclid n),
        |euclidMonomial γ ξ| * ‖euclidPartialDeriv β (mixedPartialFourier f k) ξ‖ ≤
          C * (1 + intNormSq k) ^ (-N / 2) * (1 + ‖ξ‖ ^ 2) ^ (-N / 2) := by
  rw [memTorusEuclidSchwartz_iff_mixedPartialFourier_decay_no_monomial hf_smooth hf_int]
  refine and_congr_right fun _ ↦ ⟨fun h β γ N hN ↦ ?_, fun h β N hN ↦ ?_⟩
  · let N' : ℝ := N + 2 * (multiIndexLen γ : ℝ)
    obtain ⟨C, hCpos, hC⟩ := h β N' (by positivity)
    refine ⟨C, hCpos, fun k ξ ↦ ?_⟩
    have hk_le : (1 + intNormSq k) ^ (-N' / 2) ≤ (1 + intNormSq k) ^ (-N / 2) :=
      Real.rpow_le_rpow_of_exponent_le (one_le_one_add_intNormSq k)
        (by dsimp only [N']; linarith [Nat.cast_nonneg (α := ℝ) (multiIndexLen γ)])
    have hξ_eq : (1 + ‖ξ‖ ^ 2) ^ (multiIndexLen γ : ℝ) * (1 + ‖ξ‖ ^ 2) ^ (-N' / 2) =
        (1 + ‖ξ‖ ^ 2) ^ (-N / 2) := by
      rw [← Real.rpow_add (by positivity)]; congr 1; dsimp only [N']; ring
    exact (mul_le_mul (abs_euclidMonomial_le_rpow γ ξ) (hC k ξ) (norm_nonneg _)
      (by positivity)).trans ((by rw [← hξ_eq]; ring : _ = C * (1 + intNormSq k) ^ (-N' / 2) *
        (1 + ‖ξ‖ ^ 2) ^ (-N / 2)).le.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk_le hCpos.le) (by positivity)))
  · obtain ⟨C, hCpos, hC⟩ := h β 0 N hN
    exact ⟨C, hCpos, fun k ξ ↦ by simpa [euclidMonomial_zero] using hC k ξ⟩
/-- Pointwise mixed Fourier inversion $\mathcal{F}^{-1}(\mathcal{F}(f)) = f$ on
$\mathcal{S}(\mathbb{T}^m \times \mathbb{R}^n)$. -/
theorem invMixedPartialFourier_mixedPartialFourier {m n : ℕ}
    (f : TorusEuclidSchwartz m n) (t : Torus m) (x : Euclid n) :
    invMixedPartialFourier (mixedPartialFourier f) (t, x) = f (t, x) := by
  obtain ⟨hg_smooth, hg_decay⟩ :=
    (memTorusEuclidSchwartz_iff_mixedPartialFourier_decay_no_monomial
      f.smooth (integrable_torusEuclidSchwartz f)).mp f.memTorusEuclidSchwartz
  rw [← coe_invMixedPartialFourierSchwartz _ hg_smooth hg_decay]
  have hΨ : invPartialFourierTorusSchwartz (mixedPartialFourier f) hg_smooth hg_decay =
      partialFourierRnCLM m n f := by
    ext ⟨s, ξ⟩; rw [coe_invPartialFourierTorusSchwartz, partialFourierRnCLM_apply,
      mixedPartialFourier_eq_partialFourierTorus_clm, invPartialFourierTorus_partialFourierTorus,
      partialFourierRnCLM_apply]
  change invPartialFourierRnCLM m n
      (invPartialFourierTorusSchwartz (mixedPartialFourier f) hg_smooth hg_decay) (t, x) = f (t, x)
  rw [hΨ]
  exact congr_arg (fun F : TorusEuclidSchwartz m n ↦ F (t, x))
    ((partialFourierRnCLE m n).symm_apply_apply f)

end

end Papers.arxiv_2306_15578

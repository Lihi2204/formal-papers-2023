module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: István Blahota, "Approximation by a special
   de la Vallée Poussin type matrix transform mean of Walsh-Fourier series", arXiv:2304.06003
   (v1), https://arxiv.org/abs/2304.06003v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.CantorDyadicGroup.Walsh
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Definitions and Convolution API for Walsh–Fourier Matrix Means (`arXiv:2304.06003v1`)

This module formalizes Section 2 of István Blahota, *"Approximation by a special de la Vallée
Poussin type matrix transform mean of Walsh-Fourier series"* (`arXiv:2304.06003v1`), on the
canonical Cantor dyadic group `CantorDyadicGroup` equipped with its normalized Haar probability
measure `CantorDyadicGroup.haar` and Paley–Walsh character system `CantorDyadicGroup.walsh`.

## Main declarations

* `walshFourierCoeff`, `walshPartialSum`, `IsWalshPolynomial`: complex-valued Walsh–Fourier
  coefficients, partial sums, and Walsh polynomials of order `< n`, together with coset constancy,
  continuity, integrability, and real coset-constant polynomial realization.
* `IsLpFunc`, `lpNorm`: unified $L_p(G)$ ($1 \le p < \infty$) and $L_\infty(G) = C(G)$
  membership predicates and norms, with subadditivity, scaling, translation invariance, and
  integrability for $1 \le p$.
* `modulusOfContinuity`, `InWalshLipschitz`: the $L_p$-modulus of continuity $\omega_p(f, \delta)$
  and Lipschitz classes $\mathrm{Lip}(\alpha, p, G)$.
* `IsLowerTriangularMatrix`, `matrixValleePoussinMean`, `matrixValleePoussinKernel`, `rowDiff`:
  matrix transform de la Vallée Poussin means $\sigma_{m,n}^T(f)$, kernels $K_{m,n}^T$, row
  differences $\Delta t_{k,n}$, kernel mass normalization, and Haar convolution identities.

## Source correspondence

* `B_dLVP2n_2023.06.13_arxiv.tex` (`arXiv:2304.06003v1`), Section 2
  ("Definitions and notation"): complex Walsh–Fourier coefficients, partial sums $S_n(f)$,
  Walsh polynomials $\mathcal{P}_n$, $L_p(G)$ and $C(G)$ norms, modulus of continuity
  $\omega_p(f, \delta)$, Lipschitz class $\mathrm{Lip}(\alpha, p, G)$, matrix means
  $\sigma_{m,n}^T(f)$, kernels $K_{m,n}^T$, differences $\Delta t_{k,n}$, and the convolution
  formula $\sigma_{m,n}^T(f; x) = \int_G f(u) K_{m,n}^T(u + x) \, d\mu(u)$.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2304_06003

private theorem continuous_finset_sum_of_mem {ι X M : Type*} [TopologicalSpace X]
    [AddCommMonoid M] [TopologicalSpace M] [ContinuousAdd M]
    (s : Finset ι) {f : ι → X → M} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem integrable_finset_sum_of_mem {ι α E : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup E]
    (s : Finset ι) {f : ι → α → E} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### 1. Complex Walsh–Fourier Coefficients, Partial Sums, and Walsh Polynomials -/

/-- The `k`-th complex Walsh–Fourier coefficient
`∫ x, f x * (CantorDyadicGroup.walsh k x : ℂ) ∂CantorDyadicGroup.haar`. -/
noncomputable def walshFourierCoeff (f : CantorDyadicGroup → ℂ) (k : ℕ) : ℂ :=
  ∫ x, f x * (CantorDyadicGroup.walsh k x : ℂ) ∂CantorDyadicGroup.haar

theorem walshFourierCoeff_def (f : CantorDyadicGroup → ℂ) (k : ℕ) :
    walshFourierCoeff f k =
      ∫ x, f x * (CantorDyadicGroup.walsh k x : ℂ) ∂CantorDyadicGroup.haar := by rfl

theorem walshFourierCoeff_congr_ae {f g : CantorDyadicGroup → ℂ}
    (h : f =ᵐ[CantorDyadicGroup.haar] g) (k : ℕ) :
    walshFourierCoeff f k = walshFourierCoeff g k :=
  integral_congr_ae (h.mono fun _ hx ↦ by dsimp only; rw [hx])

@[simp]
theorem walshFourierCoeff_zero (k : ℕ) : walshFourierCoeff 0 k = 0 := by
  simp [walshFourierCoeff_def]

private theorem integrable_mul_walsh_complex {f : CantorDyadicGroup → ℂ}
    (hf : Integrable f CantorDyadicGroup.haar) (k : ℕ) :
    Integrable (fun x ↦ f x * (CantorDyadicGroup.walsh k x : ℂ)) CantorDyadicGroup.haar := by
  have hmeas : AEStronglyMeasurable (fun x ↦ (CantorDyadicGroup.walsh k x : ℂ))
      CantorDyadicGroup.haar :=
    (Complex.continuous_ofReal.comp (CantorDyadicGroup.continuous_walsh k)).aestronglyMeasurable
  simpa [mul_comm] using hf.bdd_mul (c := 1) hmeas
    (Filter.Eventually.of_forall fun x ↦ by simp [CantorDyadicGroup.abs_walsh])

theorem walshFourierCoeff_add {f g : CantorDyadicGroup → ℂ}
    (hf : Integrable f CantorDyadicGroup.haar) (hg : Integrable g CantorDyadicGroup.haar) (k : ℕ) :
    walshFourierCoeff (fun x ↦ f x + g x) k = walshFourierCoeff f k + walshFourierCoeff g k := by
  simp_rw [walshFourierCoeff_def, add_mul]
  exact integral_add (integrable_mul_walsh_complex hf k) (integrable_mul_walsh_complex hg k)

theorem walshFourierCoeff_sub {f g : CantorDyadicGroup → ℂ}
    (hf : Integrable f CantorDyadicGroup.haar) (hg : Integrable g CantorDyadicGroup.haar) (k : ℕ) :
    walshFourierCoeff (fun x ↦ f x - g x) k = walshFourierCoeff f k - walshFourierCoeff g k := by
  simp_rw [walshFourierCoeff_def, sub_mul]
  exact integral_sub (integrable_mul_walsh_complex hf k) (integrable_mul_walsh_complex hg k)

theorem walshFourierCoeff_const_mul (c : ℂ) (f : CantorDyadicGroup → ℂ) (k : ℕ) :
    walshFourierCoeff (fun x ↦ c * f x) k = c * walshFourierCoeff f k := by
  simp_rw [walshFourierCoeff_def, mul_assoc, integral_const_mul]

/-- Complex Walsh–Fourier coefficients of a real-valued function coerce from
`CantorDyadicGroup.walshCoeff`. -/
theorem walshFourierCoeff_ofReal (g : CantorDyadicGroup → ℝ) (k : ℕ) :
    walshFourierCoeff (fun x ↦ (g x : ℂ)) k = (CantorDyadicGroup.walshCoeff g k : ℂ) := by
  simp_rw [walshFourierCoeff_def, CantorDyadicGroup.walshCoeff_def, ← Complex.ofReal_mul]
  exact integral_ofReal

/-- The `n`-th complex Walsh–Fourier partial sum
`∑ k ∈ Finset.range n, walshFourierCoeff f k * (CantorDyadicGroup.walsh k x : ℂ)`. -/
noncomputable def walshPartialSum (n : ℕ) (f : CantorDyadicGroup → ℂ)
    (x : CantorDyadicGroup) : ℂ :=
  ∑ k ∈ Finset.range n, walshFourierCoeff f k * (CantorDyadicGroup.walsh k x : ℂ)

theorem walshPartialSum_def (n : ℕ) (f : CantorDyadicGroup → ℂ) (x : CantorDyadicGroup) :
    walshPartialSum n f x =
      ∑ k ∈ Finset.range n, walshFourierCoeff f k * (CantorDyadicGroup.walsh k x : ℂ) := by rfl

@[simp]
theorem walshPartialSum_zero_order (f : CantorDyadicGroup → ℂ) (x : CantorDyadicGroup) :
    walshPartialSum 0 f x = 0 := by simp [walshPartialSum_def]

@[simp]
theorem walshPartialSum_zero_func (n : ℕ) (x : CantorDyadicGroup) :
    walshPartialSum n 0 x = 0 := by simp [walshPartialSum_def]

theorem walshPartialSum_add (n : ℕ) {f g : CantorDyadicGroup → ℂ}
    (hf : Integrable f CantorDyadicGroup.haar) (hg : Integrable g CantorDyadicGroup.haar)
    (x : CantorDyadicGroup) :
    walshPartialSum n (fun y ↦ f y + g y) x = walshPartialSum n f x + walshPartialSum n g x := by
  simp_rw [walshPartialSum_def, walshFourierCoeff_add hf hg, add_mul, Finset.sum_add_distrib]

theorem walshPartialSum_sub (n : ℕ) {f g : CantorDyadicGroup → ℂ}
    (hf : Integrable f CantorDyadicGroup.haar) (hg : Integrable g CantorDyadicGroup.haar)
    (x : CantorDyadicGroup) :
    walshPartialSum n (fun y ↦ f y - g y) x = walshPartialSum n f x - walshPartialSum n g x := by
  simp_rw [walshPartialSum_def, walshFourierCoeff_sub hf hg, sub_mul, Finset.sum_sub_distrib]

theorem walshPartialSum_const_mul (n : ℕ) (c : ℂ) (f : CantorDyadicGroup → ℂ)
    (x : CantorDyadicGroup) :
    walshPartialSum n (fun y ↦ c * f y) x = c * walshPartialSum n f x := by
  simp_rw [walshPartialSum_def, walshFourierCoeff_const_mul, mul_assoc, Finset.mul_sum]

/-- Predicate `IsWalshPolynomial n g` expressing that `g : CantorDyadicGroup → ℂ` belongs to the
space `\mathcal{P}_n` of Walsh polynomials of order strictly less than `n`. -/
def IsWalshPolynomial (n : ℕ) (g : CantorDyadicGroup → ℂ) : Prop :=
  ∃ a : ℕ → ℂ, ∀ x, g x = ∑ k ∈ Finset.range n, a k * (CantorDyadicGroup.walsh k x : ℂ)

theorem isWalshPolynomial_def (n : ℕ) (g : CantorDyadicGroup → ℂ) :
    IsWalshPolynomial n g =
      ∃ a : ℕ → ℂ, ∀ x, g x = ∑ k ∈ Finset.range n, a k * (CantorDyadicGroup.walsh k x : ℂ) := by
  rfl

theorem isWalshPolynomial_walshPartialSum (n : ℕ) (f : CantorDyadicGroup → ℂ) :
    IsWalshPolynomial n (walshPartialSum n f) :=
  ⟨walshFourierCoeff f, fun x ↦ walshPartialSum_def n f x⟩

/-- Monotonicity of `IsWalshPolynomial` with respect to order `m ≤ n`. -/
theorem IsWalshPolynomial.mono {m n : ℕ} {g : CantorDyadicGroup → ℂ}
    (hg : IsWalshPolynomial m g) (hmn : m ≤ n) : IsWalshPolynomial n g := by
  obtain ⟨a, ha⟩ := hg
  refine ⟨fun k ↦ if k < m then a k else 0, fun x ↦ ?_⟩
  rw [ha x, ← Finset.sum_subset (Finset.range_mono hmn)]
  · exact Finset.sum_congr rfl fun k hk ↦ by simp [Finset.mem_range.mp hk]
  · intro k _ hk; simp [Finset.mem_range.not.mp hk]

/-- Any Walsh polynomial of order `< n` (`n ≤ 2 ^ m`) is constant on level-`m` dyadic cosets. -/
theorem IsWalshPolynomial.eq_of_mem_dyadicCoset {n m : ℕ} {g : CantorDyadicGroup → ℂ}
    (hg : IsWalshPolynomial n g) (hnm : n ≤ 2 ^ m)
    {x y : CantorDyadicGroup} (hy : y ∈ CantorDyadicGroup.dyadicCoset m x) :
    g y = g x := by
  obtain ⟨a, ha⟩ := hg
  rw [ha y, ha x]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [CantorDyadicGroup.isCosetConst_walsh ((Finset.mem_range.mp hk).trans_le hnm) hy]

/-- The real part of any Walsh polynomial of order `< n` (`n ≤ 2 ^ m`) is `m`-coset-constant. -/
theorem IsWalshPolynomial.isCosetConst_re {n m : ℕ} {g : CantorDyadicGroup → ℂ}
    (hg : IsWalshPolynomial n g) (hnm : n ≤ 2 ^ m) :
    CantorDyadicGroup.IsCosetConst m (fun x ↦ (g x).re) :=
  fun _ _ hy ↦ congrArg Complex.re (hg.eq_of_mem_dyadicCoset hnm hy)

/-- Every Walsh polynomial on `CantorDyadicGroup` is continuous. -/
theorem IsWalshPolynomial.continuous {n : ℕ} {g : CantorDyadicGroup → ℂ}
    (hg : IsWalshPolynomial n g) : Continuous g := by
  obtain ⟨a, ha⟩ := hg
  rw [show g = fun x ↦ ∑ k ∈ Finset.range n, a k * (CantorDyadicGroup.walsh k x : ℂ) from
    funext ha]
  exact continuous_finset_sum_of_mem _ fun k _ ↦
    continuous_const.mul (Complex.continuous_ofReal.comp (CantorDyadicGroup.continuous_walsh k))

/-- Every Walsh polynomial on `CantorDyadicGroup` is `haar`-integrable. -/
theorem IsWalshPolynomial.integrable {n : ℕ} {g : CantorDyadicGroup → ℂ}
    (hg : IsWalshPolynomial n g) : Integrable g CantorDyadicGroup.haar :=
  hg.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)

/-- Any real-valued `m`-coset-constant function embedded into `ℂ` is a Walsh polynomial of order
`< 2 ^ m`. -/
theorem isWalshPolynomial_of_real_cosetConst {m : ℕ} {g_re : CantorDyadicGroup → ℝ}
    (hg : CantorDyadicGroup.IsCosetConst m g_re) :
    IsWalshPolynomial (2 ^ m) (fun x ↦ (g_re x : ℂ)) := by
  refine ⟨fun k ↦ (CantorDyadicGroup.walshCoeff g_re k : ℂ), fun x ↦ ?_⟩
  dsimp only
  rw [hg.eq_sum_walshCoeff_mul_walsh x]
  push_cast
  rfl

/-! ### 2. $L_p(G)$ ($1 \le p < \infty$) and $L_\infty(G) = C(G)$ Spaces and Norms -/

/-- Membership of `f : CantorDyadicGroup → ℂ` in $L_p(G)$ for `p < ⊤`, and in $C(G)$ when
`p = ⊤` (matching the paper's convention $L_\infty(G) = C(G)$). -/
def IsLpFunc (p : ℝ≥0∞) (f : CantorDyadicGroup → ℂ) : Prop :=
  if p = ⊤ then Continuous f else MemLp f p CantorDyadicGroup.haar

theorem isLpFunc_def (p : ℝ≥0∞) (f : CantorDyadicGroup → ℂ) :
    IsLpFunc p f =
      if p = ⊤ then Continuous f else MemLp f p CantorDyadicGroup.haar := by rfl

/-- The norm `‖f‖_p` on $L_p(G)$ (`p < ⊤`) and the supremum norm `⨆ x, ‖f x‖` on
$L_\infty(G) = C(G)$ (`p = ⊤`). -/
noncomputable def lpNorm (p : ℝ≥0∞) (f : CantorDyadicGroup → ℂ) : ℝ :=
  if p = ⊤ then ⨆ x : CantorDyadicGroup, ‖f x‖
  else (eLpNorm f p CantorDyadicGroup.haar).toReal

theorem lpNorm_def (p : ℝ≥0∞) (f : CantorDyadicGroup → ℂ) :
    lpNorm p f =
      if p = ⊤ then ⨆ x : CantorDyadicGroup, ‖f x‖
      else (eLpNorm f p CantorDyadicGroup.haar).toReal := by rfl

@[simp]
theorem isLpFunc_top_iff {f : CantorDyadicGroup → ℂ} :
    IsLpFunc ⊤ f ↔ Continuous f := by simp [isLpFunc_def]

theorem isLpFunc_of_ne_top_iff {p : ℝ≥0∞} (hp : p ≠ ⊤) {f : CantorDyadicGroup → ℂ} :
    IsLpFunc p f ↔ MemLp f p CantorDyadicGroup.haar := by simp [isLpFunc_def, hp]

@[simp]
theorem lpNorm_top (f : CantorDyadicGroup → ℂ) :
    lpNorm ⊤ f = ⨆ x : CantorDyadicGroup, ‖f x‖ := by simp [lpNorm_def]

theorem lpNorm_of_ne_top {p : ℝ≥0∞} (hp : p ≠ ⊤) (f : CantorDyadicGroup → ℂ) :
    lpNorm p f = (eLpNorm f p CantorDyadicGroup.haar).toReal := by simp [lpNorm_def, hp]

/-- Nonnegativity of `lpNorm p f` for all `p : ℝ≥0∞` and `f : CantorDyadicGroup → ℂ`. -/
theorem lpNorm_nonneg (p : ℝ≥0∞) (f : CantorDyadicGroup → ℂ) : 0 ≤ lpNorm p f := by
  rw [lpNorm_def]; split_ifs
  · exact Real.iSup_nonneg fun _ ↦ norm_nonneg _
  · exact ENNReal.toReal_nonneg

@[simp]
theorem lpNorm_zero (p : ℝ≥0∞) : lpNorm p 0 = 0 := by rw [lpNorm_def]; split_ifs <;> simp

@[simp]
theorem lpNorm_neg (p : ℝ≥0∞) (f : CantorDyadicGroup → ℂ) :
    lpNorm p (fun x ↦ -f x) = lpNorm p f := by
  rw [lpNorm_def, lpNorm_def]; split_ifs
  · simp
  · exact congrArg ENNReal.toReal (eLpNorm_neg f p CantorDyadicGroup.haar)

/-- Scalar homogeneity `lpNorm p (fun x ↦ c • f x) = ‖c‖ * lpNorm p f` for any normed field `𝕜`
acting norm-multiplicatively on `ℂ` (including `ℝ` and `ℂ`). -/
theorem lpNorm_const_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 ℂ]
    (p : ℝ≥0∞) (c : 𝕜) (f : CantorDyadicGroup → ℂ) :
    lpNorm p (fun x ↦ c • f x) = ‖c‖ * lpNorm p f := by
  rw [lpNorm_def, lpNorm_def]; split_ifs
  · simp_rw [norm_smul]
    exact (Real.mul_iSup_of_nonneg (norm_nonneg c) (fun x ↦ ‖f x‖)).symm
  · have h : eLpNorm (fun x ↦ c • f x) p CantorDyadicGroup.haar =
        ‖c‖ₑ * eLpNorm f p CantorDyadicGroup.haar := eLpNorm_const_smul c f p CantorDyadicGroup.haar
    rw [h, ENNReal.toReal_mul, ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg c)]

theorem IsLpFunc.neg {p : ℝ≥0∞} {f : CantorDyadicGroup → ℂ} (hf : IsLpFunc p f) :
    IsLpFunc p (fun x ↦ -f x) := by
  rcases eq_or_ne p ⊤ with rfl | hp
  · exact (isLpFunc_top_iff.mp hf).neg
  · exact (isLpFunc_of_ne_top_iff hp).mpr ((isLpFunc_of_ne_top_iff hp).mp hf).neg

theorem IsLpFunc.add {p : ℝ≥0∞} {f g : CantorDyadicGroup → ℂ}
    (hf : IsLpFunc p f) (hg : IsLpFunc p g) : IsLpFunc p (fun x ↦ f x + g x) := by
  rcases eq_or_ne p ⊤ with rfl | hp
  · exact (isLpFunc_top_iff.mp hf).add (isLpFunc_top_iff.mp hg)
  · exact (isLpFunc_of_ne_top_iff hp).mpr
      (((isLpFunc_of_ne_top_iff hp).mp hf).add ((isLpFunc_of_ne_top_iff hp).mp hg))

theorem IsLpFunc.sub {p : ℝ≥0∞} {f g : CantorDyadicGroup → ℂ}
    (hf : IsLpFunc p f) (hg : IsLpFunc p g) : IsLpFunc p (fun x ↦ f x - g x) := by
  rcases eq_or_ne p ⊤ with rfl | hp
  · exact (isLpFunc_top_iff.mp hf).sub (isLpFunc_top_iff.mp hg)
  · exact (isLpFunc_of_ne_top_iff hp).mpr
      (((isLpFunc_of_ne_top_iff hp).mp hf).sub ((isLpFunc_of_ne_top_iff hp).mp hg))

/-- Minkowski triangle inequality `lpNorm p (f + g) ≤ lpNorm p f + lpNorm p g` for `1 ≤ p`. -/
theorem lpNorm_add_le {p : ℝ≥0∞} (hp : 1 ≤ p) {f g : CantorDyadicGroup → ℂ}
    (hf : IsLpFunc p f) (hg : IsLpFunc p g) :
    lpNorm p (fun x ↦ f x + g x) ≤ lpNorm p f + lpNorm p g := by
  rcases eq_or_ne p ⊤ with rfl | htop
  · simp only [lpNorm_top]
    have hbf : BddAbove (Set.range fun x ↦ ‖f x‖) :=
      (isCompact_range (isLpFunc_top_iff.mp hf).norm).bddAbove
    have hbg : BddAbove (Set.range fun x ↦ ‖g x‖) :=
      (isCompact_range (isLpFunc_top_iff.mp hg).norm).bddAbove
    exact ciSup_le fun x ↦
      (norm_add_le (f x) (g x)).trans (add_le_add (le_ciSup hbf x) (le_ciSup hbg x))
  · simp only [lpNorm_of_ne_top htop]
    have hmf : MemLp f p CantorDyadicGroup.haar := (isLpFunc_of_ne_top_iff htop).mp hf
    have hmg : MemLp g p CantorDyadicGroup.haar := (isLpFunc_of_ne_top_iff htop).mp hg
    have hle : eLpNorm (fun x ↦ f x + g x) p CantorDyadicGroup.haar ≤
        eLpNorm f p CantorDyadicGroup.haar + eLpNorm g p CantorDyadicGroup.haar :=
      eLpNorm_add_le hp
    exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hmf.eLpNorm_ne_top, hmg.eLpNorm_ne_top⟩)
      hle).trans_eq (ENNReal.toReal_add hmf.eLpNorm_ne_top hmg.eLpNorm_ne_top)

/-- Triangle inequality `lpNorm p (f - g) ≤ lpNorm p f + lpNorm p g` for `1 ≤ p`. -/
theorem lpNorm_sub_le {p : ℝ≥0∞} (hp : 1 ≤ p) {f g : CantorDyadicGroup → ℂ}
    (hf : IsLpFunc p f) (hg : IsLpFunc p g) :
    lpNorm p (fun x ↦ f x - g x) ≤ lpNorm p f + lpNorm p g := by
  have hsub : (fun x ↦ f x - g x) = fun x ↦ f x + (-g x) := funext fun x ↦ sub_eq_add_neg _ _
  rw [hsub]
  exact (lpNorm_add_le hp hf hg.neg).trans_eq (by rw [lpNorm_neg])

/-- Right translation by `t : CantorDyadicGroup` preserves `IsLpFunc p`. -/
theorem isLpFunc_comp_add_right {p : ℝ≥0∞} {f : CantorDyadicGroup → ℂ}
    (hf : IsLpFunc p f) (t : CantorDyadicGroup) : IsLpFunc p (fun x ↦ f (x + t)) := by
  rcases eq_or_ne p ⊤ with rfl | hp
  · exact (isLpFunc_top_iff.mp hf).comp (continuous_add_const t)
  · exact (isLpFunc_of_ne_top_iff hp).mpr
      (((isLpFunc_of_ne_top_iff hp).mp hf).comp_measurePreserving
        (measurePreserving_add_right CantorDyadicGroup.haar t))

/-- Right translation invariance of `lpNorm p` on `CantorDyadicGroup`. -/
theorem lpNorm_comp_add_right {p : ℝ≥0∞} {f : CantorDyadicGroup → ℂ}
    (hf : IsLpFunc p f) (t : CantorDyadicGroup) :
    lpNorm p (fun x ↦ f (x + t)) = lpNorm p f := by
  rcases eq_or_ne p ⊤ with rfl | hp
  · simp only [lpNorm_top]
    exact (Equiv.addRight t).iSup_comp (g := fun x ↦ ‖f x‖)
  · simp only [lpNorm_of_ne_top hp]
    have hmeas : AEStronglyMeasurable f CantorDyadicGroup.haar :=
      ((isLpFunc_of_ne_top_iff hp).mp hf).aestronglyMeasurable
    exact congrArg ENNReal.toReal
      (eLpNorm_comp_measurePreserving hmeas (measurePreserving_add_right CantorDyadicGroup.haar t))

/-- Every `IsLpFunc p f` with `1 ≤ p` is integrable with respect to `CantorDyadicGroup.haar`. -/
theorem isLpFunc_integrable {p : ℝ≥0∞} (hp : 1 ≤ p) {f : CantorDyadicGroup → ℂ}
    (hf : IsLpFunc p f) : Integrable f CantorDyadicGroup.haar := by
  rcases eq_or_ne p ⊤ with rfl | htop
  · exact (isLpFunc_top_iff.mp hf).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace f)
  · exact ((isLpFunc_of_ne_top_iff htop).mp hf).integrable hp

/-- For any `haar`-integrable `g : CantorDyadicGroup → ℂ`, `lpNorm 1 g` equals the Bochner
integral `∫ t, ‖g t‖ ∂CantorDyadicGroup.haar`. -/
theorem lpNorm_one_eq_integral_norm {g : CantorDyadicGroup → ℂ}
    (hg : Integrable g CantorDyadicGroup.haar) :
    lpNorm 1 g = ∫ t, ‖g t‖ ∂CantorDyadicGroup.haar := by
  rw [lpNorm_of_ne_top ENNReal.one_ne_top,
    eLpNorm_one_eq_lintegral_eNorm hg.aestronglyMeasurable,
    integral_norm_eq_lintegral_eNorm hg.aestronglyMeasurable]

/-! ### 3. Modulus of Continuity and Lipschitz Classes -/

/-- The `L_p`-modulus of continuity
`\omega_p(f, \delta) = \sup_{|t| < \delta} \|f(\cdot + t) - f(\cdot)\|_p` on
`CantorDyadicGroup`. -/
noncomputable def modulusOfContinuity (p : ℝ≥0∞) (f : CantorDyadicGroup → ℂ) (δ : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ t : CantorDyadicGroup, dist t 0 < δ ∧ r = lpNorm p (fun x ↦ f (x + t) - f x)}

theorem modulusOfContinuity_def (p : ℝ≥0∞) (f : CantorDyadicGroup → ℂ) (δ : ℝ) :
    modulusOfContinuity p f δ =
      sSup {r : ℝ | ∃ t : CantorDyadicGroup,
        dist t 0 < δ ∧ r = lpNorm p (fun x ↦ f (x + t) - f x)} := by rfl

private theorem bddAbove_modulusOfContinuity_set {p : ℝ≥0∞} {f : CantorDyadicGroup → ℂ}
    (hf : IsLpFunc p f) (δ : ℝ) :
    BddAbove {r : ℝ | ∃ t : CantorDyadicGroup,
      dist t 0 < δ ∧ r = lpNorm p (fun x ↦ f (x + t) - f x)} := by
  rcases eq_or_ne p ⊤ with rfl | htop
  · have hbf : BddAbove (Set.range fun x ↦ ‖f x‖) :=
      (isCompact_range (isLpFunc_top_iff.mp hf).norm).bddAbove
    refine ⟨(⨆ x, ‖f x‖) + (⨆ x, ‖f x‖), ?_⟩
    rintro r ⟨t, _, rfl⟩
    simp only [lpNorm_top]
    exact ciSup_le fun x ↦
      (norm_sub_le (f (x + t)) (f x)).trans (add_le_add (le_ciSup hbf (x + t)) (le_ciSup hbf x))
  · have hmf : MemLp f p CantorDyadicGroup.haar := (isLpFunc_of_ne_top_iff htop).mp hf
    refine ⟨p.LpAddConst.toReal * (lpNorm p f + lpNorm p f), ?_⟩
    rintro r ⟨t, _, rfl⟩
    have hmt : MemLp (fun x ↦ f (x + t)) p CantorDyadicGroup.haar :=
      (isLpFunc_of_ne_top_iff htop).mp (isLpFunc_comp_add_right hf t)
    have hle : eLpNorm (fun x ↦ f (x + t) - f x) p CantorDyadicGroup.haar ≤
        p.LpAddConst *
          (eLpNorm (fun x ↦ f (x + t)) p CantorDyadicGroup.haar +
            eLpNorm f p CantorDyadicGroup.haar) := eLpNorm_sub_le' p
    have hc_ne : p.LpAddConst ≠ ⊤ := by unfold ENNReal.LpAddConst; split_ifs <;> simp
    have hfin : p.LpAddConst *
        (eLpNorm (fun x ↦ f (x + t)) p CantorDyadicGroup.haar +
          eLpNorm f p CantorDyadicGroup.haar) ≠ ⊤ :=
      ENNReal.mul_ne_top hc_ne (ENNReal.add_ne_top.mpr ⟨hmt.eLpNorm_ne_top, hmf.eLpNorm_ne_top⟩)
    rw [lpNorm_of_ne_top htop]
    calc
      (eLpNorm (fun x ↦ f (x + t) - f x) p CantorDyadicGroup.haar).toReal
          ≤ (p.LpAddConst *
              (eLpNorm (fun x ↦ f (x + t)) p CantorDyadicGroup.haar +
                eLpNorm f p CantorDyadicGroup.haar)).toReal := ENNReal.toReal_mono hfin hle
      _ = p.LpAddConst.toReal * (lpNorm p (fun x ↦ f (x + t)) + lpNorm p f) := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_add hmt.eLpNorm_ne_top hmf.eLpNorm_ne_top,
            lpNorm_of_ne_top htop, lpNorm_of_ne_top htop]
      _ = p.LpAddConst.toReal * (lpNorm p f + lpNorm p f) := by rw [lpNorm_comp_add_right hf t]

/-- Nonnegativity of `modulusOfContinuity p f δ`. -/
theorem modulusOfContinuity_nonneg (p : ℝ≥0∞) (f : CantorDyadicGroup → ℂ) (δ : ℝ) :
    0 ≤ modulusOfContinuity p f δ :=
  Real.sSup_nonneg fun _ ⟨t, _, hr⟩ ↦ hr ▸ lpNorm_nonneg p (fun x ↦ f (x + t) - f x)

/-- Any translation increment with `dist t 0 < δ` is bounded by `modulusOfContinuity p f δ`. -/
theorem lpNorm_translate_sub_le_modulusOfContinuity {p : ℝ≥0∞} {f : CantorDyadicGroup → ℂ}
    (hf : IsLpFunc p f) {t : CantorDyadicGroup} {δ : ℝ} (ht : dist t 0 < δ) :
    lpNorm p (fun x ↦ f (x + t) - f x) ≤ modulusOfContinuity p f δ :=
  le_csSup (bddAbove_modulusOfContinuity_set hf δ) ⟨t, ht, rfl⟩

/-- Monotonicity of `modulusOfContinuity p f` in `δ > 0`. -/
theorem modulusOfContinuity_mono {p : ℝ≥0∞} {f : CantorDyadicGroup → ℂ}
    (hf : IsLpFunc p f) {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ : δ₁ ≤ δ₂) :
    modulusOfContinuity p f δ₁ ≤ modulusOfContinuity p f δ₂ := by
  refine csSup_le_csSup (bddAbove_modulusOfContinuity_set hf δ₂)
    ⟨0, ⟨0, by simpa using hδ₁, ?_⟩⟩ ?_
  · simp [show (fun _ : CantorDyadicGroup ↦ (0 : ℂ)) = 0 from rfl]
  · rintro r ⟨t, ht, rfl⟩; exact ⟨t, ht.trans_le hδ, rfl⟩

/-- The Walsh–Lipschitz class `\mathrm{Lip}(\alpha, p, G)` (`\alpha > 0`) of functions `f ∈ L_p(G)`
whose modulus of continuity satisfies `\omega_p(f, \delta) = O(\delta^\alpha)` as
`\delta \to 0^+`. -/
def InWalshLipschitz (α : ℝ) (p : ℝ≥0∞) (f : CantorDyadicGroup → ℂ) : Prop :=
  0 < α ∧ IsLpFunc p f ∧
    Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
      (fun δ ↦ modulusOfContinuity p f δ) (fun δ ↦ δ ^ α)

theorem inWalshLipschitz_iff {α : ℝ} {p : ℝ≥0∞} {f : CantorDyadicGroup → ℂ} :
    InWalshLipschitz α p f ↔
      0 < α ∧ IsLpFunc p f ∧
        Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
          (fun δ ↦ modulusOfContinuity p f δ) (fun δ ↦ δ ^ α) := by exact Iff.rfl

/-! ### 4. Matrix Transform de la Vallée Poussin Means, Kernels, and Convolution Identity -/

/-- Predicate expressing that a doubly infinite real matrix `T : ℕ → ℕ → ℝ` is lower triangular
(`T i j = 0` whenever `j < i`). -/
def IsLowerTriangularMatrix (T : ℕ → ℕ → ℝ) : Prop :=
  ∀ i j : ℕ, j < i → T i j = 0

theorem isLowerTriangularMatrix_def (T : ℕ → ℕ → ℝ) :
    IsLowerTriangularMatrix T = ∀ i j : ℕ, j < i → T i j = 0 := by rfl

/-- The `(m, n)`-th matrix transform de la Vallée Poussin mean
`\sigma_{m,n}^T(f; x) = \sum_{k=m}^n t_{k,n} S_k(f; x)`. -/
noncomputable def matrixValleePoussinMean (T : ℕ → ℕ → ℝ) (m n : ℕ)
    (f : CantorDyadicGroup → ℂ) (x : CantorDyadicGroup) : ℂ :=
  ∑ k ∈ Finset.Icc m n, (T k n : ℂ) * walshPartialSum k f x

theorem matrixValleePoussinMean_def (T : ℕ → ℕ → ℝ) (m n : ℕ)
    (f : CantorDyadicGroup → ℂ) (x : CantorDyadicGroup) :
    matrixValleePoussinMean T m n f x =
      ∑ k ∈ Finset.Icc m n, (T k n : ℂ) * walshPartialSum k f x := by rfl

/-- The `(m, n)`-th matrix transform de la Vallée Poussin kernel
`K_{m,n}^T(x) = \sum_{k=m}^n t_{k,n} D_k(x)`. -/
def matrixValleePoussinKernel (T : ℕ → ℕ → ℝ) (m n : ℕ) (x : CantorDyadicGroup) : ℝ :=
  ∑ k ∈ Finset.Icc m n, T k n * (∑ j ∈ Finset.range k, CantorDyadicGroup.walsh j x)

theorem matrixValleePoussinKernel_def (T : ℕ → ℕ → ℝ) (m n : ℕ) (x : CantorDyadicGroup) :
    matrixValleePoussinKernel T m n x =
      ∑ k ∈ Finset.Icc m n, T k n * (∑ j ∈ Finset.range k, CantorDyadicGroup.walsh j x) := by rfl

/-- Row forward difference `\Delta t_{k,n} = t_{k,n} - t_{k+1,n}` of a matrix `T`. -/
def rowDiff (T : ℕ → ℕ → ℝ) (k n : ℕ) : ℝ := T k n - T (k + 1) n

theorem rowDiff_def (T : ℕ → ℕ → ℝ) (k n : ℕ) : rowDiff T k n = T k n - T (k + 1) n := by rfl

/-- For a lower triangular matrix `T`, the diagonal row forward difference `\Delta t_{n,n}`
equals `t_{n,n}` since `t_{n+1,n} = 0`. -/
theorem rowDiff_self_of_isLowerTriangularMatrix {T : ℕ → ℕ → ℝ}
    (hT : IsLowerTriangularMatrix T) (n : ℕ) :
    rowDiff T n n = T n n := by
  rw [rowDiff_def, hT (n + 1) n (Nat.lt_succ_self n), sub_zero]

/-- Whenever `n ≤ 2 ^ N`, `matrixValleePoussinKernel T m n` is constant on level-`N` cosets. -/
theorem isCosetConst_matrixValleePoussinKernel (T : ℕ → ℕ → ℝ) (m n N : ℕ) (hn : n ≤ 2 ^ N) :
    CantorDyadicGroup.IsCosetConst N (matrixValleePoussinKernel T m n) := by
  refine CantorDyadicGroup.IsCosetConst.finset_sum _ fun k hk ↦ ?_
  refine (CantorDyadicGroup.IsCosetConst.finset_sum _ fun j hj ↦ ?_).smul (T k n)
  exact CantorDyadicGroup.isCosetConst_walsh
    (((Finset.mem_range.mp hj).trans_le (Finset.mem_Icc.mp hk).2).trans_le hn)

/-- Continuity of `matrixValleePoussinKernel T m n`. -/
theorem continuous_matrixValleePoussinKernel (T : ℕ → ℕ → ℝ) (m n : ℕ) :
    Continuous (matrixValleePoussinKernel T m n) :=
  continuous_finset_sum_of_mem _ fun _ _ ↦ continuous_const.mul
    (continuous_finset_sum_of_mem _ fun j _ ↦ CantorDyadicGroup.continuous_walsh j)

/-- Haar integrability of `matrixValleePoussinKernel T m n`. -/
theorem integrable_matrixValleePoussinKernel (T : ℕ → ℕ → ℝ) (m n : ℕ) :
    Integrable (matrixValleePoussinKernel T m n) CantorDyadicGroup.haar :=
  (continuous_matrixValleePoussinKernel T m n).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Convolution representation `\sigma_{m,n}^T(f; x) = \int_G f(u) K_{m,n}^T(u + x) \, d\mu(u)`. -/
theorem matrixValleePoussinMean_eq_integral (T : ℕ → ℕ → ℝ) (m n : ℕ)
    {f : CantorDyadicGroup → ℂ} (hf : Integrable f CantorDyadicGroup.haar)
    (x : CantorDyadicGroup) :
    ∫ u, f u * (matrixValleePoussinKernel T m n (u + x) : ℂ) ∂CantorDyadicGroup.haar =
      matrixValleePoussinMean T m n f x := by
  have hexp : (fun u ↦ f u * (matrixValleePoussinKernel T m n (u + x) : ℂ)) =
      fun u ↦ ∑ k ∈ Finset.Icc m n, ∑ j ∈ Finset.range k,
        ((T k n : ℂ) * (CantorDyadicGroup.walsh j x : ℂ)) *
          (f u * (CantorDyadicGroup.walsh j u : ℂ)) := by
    funext u
    simp only [matrixValleePoussinKernel_def, Complex.ofReal_sum, Complex.ofReal_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [CantorDyadicGroup.walsh_add, Complex.ofReal_mul]
    ring
  rw [hexp, integral_finsetSum _ fun k _ ↦ integrable_finset_sum_of_mem _ fun j _ ↦
    (integrable_mul_walsh_complex hf j).const_mul _, matrixValleePoussinMean_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ (integrable_mul_walsh_complex hf j).const_mul _,
    walshPartialSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, ← walshFourierCoeff_def]
  ring

/-- Shifted convolution representation
`\sigma_{m,n}^T(f; x) = \int_G K_{m,n}^T(u) f(x + u) \, d\mu(u)`. -/
theorem matrixValleePoussinMean_eq_integral_shift (T : ℕ → ℕ → ℝ) (m n : ℕ)
    {f : CantorDyadicGroup → ℂ} (hf : Integrable f CantorDyadicGroup.haar)
    (x : CantorDyadicGroup) :
    matrixValleePoussinMean T m n f x =
      ∫ u, (matrixValleePoussinKernel T m n u : ℂ) * f (x + u) ∂CantorDyadicGroup.haar := by
  rw [← integral_add_right_eq_self
    (fun u ↦ (matrixValleePoussinKernel T m n u : ℂ) * f (x + u)) x]
  have hshift : (fun u ↦ (matrixValleePoussinKernel T m n (u + x) : ℂ) * f (x + (u + x))) =
      fun u ↦ f u * (matrixValleePoussinKernel T m n (u + x) : ℂ) := by
    funext u
    have hxu : x + (u + x) = u := by rw [add_left_comm, CantorDyadicGroup.add_self, add_zero]
    rw [hxu, mul_comm]
  rw [hshift]
  exact (matrixValleePoussinMean_eq_integral T m n hf x).symm

/-- Total Haar integral of `matrixValleePoussinKernel T m n` equals `1` when `1 ≤ m` and the
weights sum to `1`. -/
theorem integral_matrixValleePoussinKernel (T : ℕ → ℕ → ℝ) {m n : ℕ}
    (hm : 1 ≤ m) (hsum : ∑ k ∈ Finset.Icc m n, T k n = 1) :
    ∫ u, matrixValleePoussinKernel T m n u ∂CantorDyadicGroup.haar = 1 := by
  simp_rw [matrixValleePoussinKernel_def]
  rw [integral_finsetSum _ fun k _ ↦
    (integrable_finset_sum_of_mem _ fun j _ ↦ CantorDyadicGroup.integrable_walsh j).const_mul _]
  have hterm : ∀ k ∈ Finset.Icc m n,
      (∫ u, T k n * (∑ j ∈ Finset.range k, CantorDyadicGroup.walsh j u)
        ∂CantorDyadicGroup.haar) = T k n := by
    intro k hk
    rw [integral_const_mul,
      integral_finsetSum _ fun j _ ↦ CantorDyadicGroup.integrable_walsh j]
    simp_rw [CantorDyadicGroup.integral_walsh]
    have h0 : 0 ∈ Finset.range k := Finset.mem_range.mpr (lt_of_lt_of_le Nat.zero_lt_one
      (hm.trans (Finset.mem_Icc.mp hk).1))
    simp [h0]
  rw [Finset.sum_congr rfl hterm]
  exact hsum

/-- Approximation error representation
`\sigma_{m,n}^T(f; x) - f(x) = \int_G K_{m,n}^T(u) (f(x + u) - f(x)) \, d\mu(u)`. -/
theorem matrixValleePoussinMean_sub_eq_integral (T : ℕ → ℕ → ℝ) {m n : ℕ}
    (hm : 1 ≤ m) (hsum : ∑ k ∈ Finset.Icc m n, T k n = 1)
    {f : CantorDyadicGroup → ℂ} (hf : Integrable f CantorDyadicGroup.haar)
    (x : CantorDyadicGroup) :
    matrixValleePoussinMean T m n f x - f x =
      ∫ u, (matrixValleePoussinKernel T m n u : ℂ) * (f (x + u) - f x)
        ∂CantorDyadicGroup.haar := by
  rw [matrixValleePoussinMean_eq_integral_shift T m n hf x]
  have hk_int : Integrable (fun u ↦ (matrixValleePoussinKernel T m n u : ℂ))
      CantorDyadicGroup.haar :=
    (Complex.continuous_ofReal.comp
      (continuous_matrixValleePoussinKernel T m n)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h1 : Integrable (fun u ↦ (matrixValleePoussinKernel T m n u : ℂ) * f (x + u))
      CantorDyadicGroup.haar := by
    have hfx : Integrable (fun u ↦ f (x + u)) CantorDyadicGroup.haar :=
      ((measurePreserving_add_left CantorDyadicGroup.haar x).integrable_comp_emb
        (Homeomorph.addLeft x).measurableEmbedding).mpr hf
    have hbdd : ∀ u, ‖(matrixValleePoussinKernel T m n u : ℂ)‖ ≤
        ∑ k ∈ Finset.Icc m n, |T k n| * (k : ℝ) := by
      intro u
      rw [Complex.norm_real, Real.norm_eq_abs, matrixValleePoussinKernel_def]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      calc
        |∑ j ∈ Finset.range k, CantorDyadicGroup.walsh j u|
            ≤ ∑ j ∈ Finset.range k, |CantorDyadicGroup.walsh j u| := Finset.abs_sum_le_sum_abs _ _
        _ = (k : ℝ) := by simp [CantorDyadicGroup.abs_walsh]
    simpa [mul_comm] using hfx.bdd_mul hk_int.aestronglyMeasurable
      (Filter.Eventually.of_forall hbdd)
  have h2 : Integrable (fun u ↦ (matrixValleePoussinKernel T m n u : ℂ) * f x)
      CantorDyadicGroup.haar := hk_int.mul_const (f x)
  have hconst :
      ∫ u, (matrixValleePoussinKernel T m n u : ℂ) * f x ∂CantorDyadicGroup.haar = f x := by
    rw [integral_mul_const]
    simp_rw [← Complex.ofRealCLM_apply]
    rw [Complex.ofRealCLM.integral_comp_comm (integrable_matrixValleePoussinKernel T m n),
      Complex.ofRealCLM_apply, integral_matrixValleePoussinKernel T hm hsum,
      Complex.ofReal_one, one_mul]
  calc
    (∫ u, (matrixValleePoussinKernel T m n u : ℂ) * f (x + u) ∂CantorDyadicGroup.haar) - f x
        = (∫ u, (matrixValleePoussinKernel T m n u : ℂ) * f (x + u) ∂CantorDyadicGroup.haar) -
            ∫ u, (matrixValleePoussinKernel T m n u : ℂ) * f x ∂CantorDyadicGroup.haar := by
          rw [hconst]
    _ = ∫ u, ((matrixValleePoussinKernel T m n u : ℂ) * f (x + u) -
          (matrixValleePoussinKernel T m n u : ℂ) * f x) ∂CantorDyadicGroup.haar :=
          (integral_sub h1 h2).symm
    _ = ∫ u, (matrixValleePoussinKernel T m n u : ℂ) * (f (x + u) - f x)
          ∂CantorDyadicGroup.haar :=
          integral_congr_ae (Filter.Eventually.of_forall fun u ↦ by ring)

end Papers.arxiv_2304_06003

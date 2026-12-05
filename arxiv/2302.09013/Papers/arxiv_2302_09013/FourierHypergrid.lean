module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Chen, Cassandra Marcussen, "Uniformity
   Testing over Hypergrids with Subcube Conditioning", arXiv:2302.09013 (v1),
   https://arxiv.org/abs/2302.09013. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.CyclicPlancherel
public import Papers.arxiv_2302_09013.QueryModel

import Mathlib.Analysis.MeanInequalities

/-!
# Fourier Analysis, Coordinate Laplacians, and Noise Operators over Hypergrids

Harmonic analysis over the finite hypergrid $\mathbb{Z}_M = \prod_{i \in \iota} \mathbb{Z}_{m_i}$
for Xi Chen and Cassandra Marcussen, *"Uniformity Testing over Hypergrids with Subcube
Conditioning"* (`arXiv:2302.09013v1`), Section 1.1 (`main.tex:153-161`) and Section 3–3.1
(`main.tex:548-617, 690-699, 726-728`):

- **Uniform complex expectations, inner product, and $L^s$ norms**: `expectPMFC`,
  `expectUniformC`, `innerUniform`, and `lpNormUniform`, with Minkowski's inequality, Jensen's
  inequality, Hölder's inequality, and $L^s$ norming duality under standard Lean axioms.
- **Hypergrid Fourier basis**: product characters `hypergridChar`
  ($\prod_i \omega_i^{u_i x_i}$), character orthogonality, Fourier coefficients
  `fourierCoeffHypergrid` ($\hat{f}(u)$), Fourier inversion, and the Parseval–Plancherel identity.
- **Coordinate Laplacians**: `coordLaplacian` ($L_i f$), directional Laplacians
  `coordLaplacianDir` ($L_i^a f$) and real-valued `coordLaplacianReal` / `coordLaplacianDirReal`,
  directional sum decomposition, edge skew-symmetry, and high-frequency Fourier representation.
- **Noise, interpolation, and degree operators**: `freqSupport` ($\mathrm{supp}(u)$),
  `freqWeight` ($\# u$), product noise kernel `noisePMF` ($N_\rho(x)$) and `noiseOp` ($T_\rho$),
  its Fourier multiplier expansion, elementary reverse $L^s$ contraction for $\rho \in [1/2, 1]$,
  coupled interpolation kernel `interpPMF` ($N_{t, 1-t}(x, y)$) and `interpOp` ($g_{t, 1-t}$),
  $L^\infty$ and $L^q$ contractions of `interpOp`, and degree operator `degreeOp` ($\Delta^\gamma$).

## Main declarations

- `Papers.arxiv_2302_09013.expectPMFC`, `Papers.arxiv_2302_09013.expectUniformC`,
  `Papers.arxiv_2302_09013.innerUniform`, `Papers.arxiv_2302_09013.lpNormUniform`
- `Papers.arxiv_2302_09013.hypergridChar`, `Papers.arxiv_2302_09013.fourierCoeffHypergrid`,
  `Papers.arxiv_2302_09013.fourier_inversion_hypergrid`,
  `Papers.arxiv_2302_09013.innerUniform_eq_sum_fourierCoeffHypergrid`
- `Papers.arxiv_2302_09013.coordLaplacian`, `Papers.arxiv_2302_09013.coordLaplacianDir`,
  `Papers.arxiv_2302_09013.coordLaplacianReal`,
  `Papers.arxiv_2302_09013.coordLaplacianDirReal`,
  `Papers.arxiv_2302_09013.coordLaplacian_eq_fourier`
- `Papers.arxiv_2302_09013.freqSupport`, `Papers.arxiv_2302_09013.freqWeight`,
  `Papers.arxiv_2302_09013.noisePMF`, `Papers.arxiv_2302_09013.noiseOp`,
  `Papers.arxiv_2302_09013.noiseOp_eq_fourier`,
  `Papers.arxiv_2302_09013.lpNormUniform_le_noiseOp`,
  `Papers.arxiv_2302_09013.interpPMF`, `Papers.arxiv_2302_09013.interpOp`,
  `Papers.arxiv_2302_09013.interpOp_eq_fourier`, `Papers.arxiv_2302_09013.degreeOp`

## Source correspondence

- Section 1.1 (`main.tex:153-161`) and Section 3 (`main.tex:548-555, 726-728`):
  `coordLaplacian`, `coordLaplacianDir`, `coordLaplacian_eq_sum_coordLaplacianDir`,
  `coordLaplacianDir_skew`
- Section 3.1 (`main.tex:570-617`, Proposition `\label{hehe1}`, eqs. `\label{hehe5}`):
  `hypergridChar`, `fourierCoeffHypergrid`,
  `coordLaplacian_eq_fourier`, `noisePMF`, `noiseOp`, `noiseOp_eq_fourier`, `interpPMF`,
  `interpOp`, `interpOp_eq_fourier`, `degreeOp`
- Section 3.2 (`main.tex:690-699`): `innerUniform`, `lpNormUniform`, `lpNormUniform_le_noiseOp`

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2302_09013

open Finset ProbabilityTheory
open scoped BigOperators

/-! ### 1. Complex expectations, uniform inner product, and uniform $L^s$ norms -/

section UniformNormsAndExpectations

/-- Complex-valued expectation $\mathbb{E}_{x \sim p}[f(x)] = \sum_x p(x)\,f(x)$ over a `PMF` on
a finite type. -/
noncomputable def expectPMFC {α : Type*} [Fintype α] (p : PMF α) (f : α → ℂ) : ℂ :=
  ∑ x : α, (p.toProbDist x : ℂ) * f x

lemma expectPMFC_def {α : Type*} [Fintype α] (p : PMF α) (f : α → ℂ) :
    expectPMFC p f = ∑ x : α, (p.toProbDist x : ℂ) * f x := by rfl

@[simp]
lemma expectPMFC_const {α : Type*} [Fintype α] (p : PMF α) (c : ℂ) :
    expectPMFC p (fun _ ↦ c) = c := by
  rw [expectPMFC_def, ← Finset.sum_mul, ← Complex.ofReal_sum,
    p.isProbDist_toProbDist.sum_eq_one, Complex.ofReal_one, one_mul]

lemma expectPMFC_add {α : Type*} [Fintype α] (p : PMF α) (f g : α → ℂ) :
    expectPMFC p (fun x ↦ f x + g x) = expectPMFC p f + expectPMFC p g := by
  simp only [expectPMFC_def, mul_add, Finset.sum_add_distrib]

lemma expectPMFC_sub {α : Type*} [Fintype α] (p : PMF α) (f g : α → ℂ) :
    expectPMFC p (fun x ↦ f x - g x) = expectPMFC p f - expectPMFC p g := by
  simp only [expectPMFC_def, mul_sub, Finset.sum_sub_distrib]

lemma expectPMFC_const_mul {α : Type*} [Fintype α] (p : PMF α) (c : ℂ) (f : α → ℂ) :
    expectPMFC p (fun x ↦ c * f x) = c * expectPMFC p f := by
  rw [expectPMFC_def, expectPMFC_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

lemma expectPMFC_sum {α ι : Type*} [Fintype α] (p : PMF α) (s : Finset ι) (f : ι → α → ℂ) :
    expectPMFC p (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, expectPMFC p (f i) := by
  simp only [expectPMFC_def, Finset.mul_sum]
  exact Finset.sum_comm

lemma star_expectPMFC {α : Type*} [Fintype α] (p : PMF α) (f : α → ℂ) :
    starRingEnd ℂ (expectPMFC p f) = expectPMFC p (fun x ↦ starRingEnd ℂ (f x)) := by
  simp [expectPMFC_def]

lemma norm_expectPMFC_le {α : Type*} [Fintype α] (p : PMF α) (f : α → ℂ) :
    ‖expectPMFC p f‖ ≤ expectPMF p (fun x ↦ ‖f x‖) := by
  rw [expectPMFC_def, expectPMF_def]
  refine (norm_sum_le univ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (p.toProbDist_nonneg x)]

/-- Jensen's inequality $\|\mathbb{E}_{x \sim p}[f(x)]\|^s \le \mathbb{E}_{x \sim p}[\|f(x)\|^s]$
for $s \ge 1$ on any finite `PMF`. -/
lemma rpow_norm_expectPMFC_le {α : Type*} [Fintype α] {s : ℝ} (hs : 1 ≤ s)
    (p : PMF α) (f : α → ℂ) :
    ‖expectPMFC p f‖ ^ s ≤ expectPMF p (fun x ↦ ‖f x‖ ^ s) := by
  have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs
  have h1 : ‖expectPMFC p f‖ ≤ (expectPMF p (fun x ↦ ‖f x‖ ^ s)) ^ s⁻¹ := by
    refine (norm_expectPMFC_le p f).trans ?_
    have hj := Real.inner_le_weight_mul_Lp_of_nonneg univ hs p.toProbDist (fun x ↦ ‖f x‖)
      p.toProbDist_nonneg (fun x ↦ norm_nonneg (f x))
    rw [p.isProbDist_toProbDist.sum_eq_one, Real.one_rpow, one_mul] at hj
    simpa only [expectPMF_def] using hj
  calc
    ‖expectPMFC p f‖ ^ s
      ≤ ((expectPMF p (fun x ↦ ‖f x‖ ^ s)) ^ s⁻¹) ^ s :=
        Real.rpow_le_rpow (norm_nonneg _) h1 hs0.le
    _ = expectPMF p (fun x ↦ ‖f x‖ ^ s) := by
        rw [← Real.rpow_mul (expectPMF_nonneg p fun x ↦ Real.rpow_nonneg (norm_nonneg _) _),
          inv_mul_cancel₀ hs0.ne', Real.rpow_one]

/-- Uniform complex expectation $\mathbb{E}_{x \sim \mathcal{U}}[f(x)] = |\alpha|^{-1}\sum_x f(x)$
on a finite nonempty type `α`. -/
noncomputable def expectUniformC {α : Type*} [Fintype α] [Nonempty α] (f : α → ℂ) : ℂ :=
  expectPMFC (uniformPMF α) f

lemma expectUniformC_def {α : Type*} [Fintype α] [Nonempty α] (f : α → ℂ) :
    expectUniformC f = (Fintype.card α : ℂ)⁻¹ * ∑ x : α, f x := by
  change expectPMFC (uniformPMF α) f = _
  rw [expectPMFC_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [toProbDist_uniformPMF, Complex.ofReal_inv, Complex.ofReal_natCast]

lemma expectUniformC_eq_expectPMFC {α : Type*} [Fintype α] [Nonempty α] (f : α → ℂ) :
    expectUniformC f = expectPMFC (uniformPMF α) f := by rfl

@[simp]
lemma expectUniformC_const {α : Type*} [Fintype α] [Nonempty α] (c : ℂ) :
    expectUniformC (fun _ : α ↦ c) = c := by
  rw [expectUniformC_eq_expectPMFC, expectPMFC_const]

lemma expectUniformC_add {α : Type*} [Fintype α] [Nonempty α] (f g : α → ℂ) :
    expectUniformC (fun x ↦ f x + g x) = expectUniformC f + expectUniformC g := by
  simp only [expectUniformC_eq_expectPMFC, expectPMFC_add]

lemma expectUniformC_sub {α : Type*} [Fintype α] [Nonempty α] (f g : α → ℂ) :
    expectUniformC (fun x ↦ f x - g x) = expectUniformC f - expectUniformC g := by
  simp only [expectUniformC_eq_expectPMFC, expectPMFC_sub]

lemma expectUniformC_const_mul {α : Type*} [Fintype α] [Nonempty α] (c : ℂ) (f : α → ℂ) :
    expectUniformC (fun x ↦ c * f x) = c * expectUniformC f := by
  simp only [expectUniformC_eq_expectPMFC, expectPMFC_const_mul]

lemma expectUniformC_mul_const {α : Type*} [Fintype α] [Nonempty α] (f : α → ℂ) (c : ℂ) :
    expectUniformC (fun x ↦ f x * c) = expectUniformC f * c := by
  rw [expectUniformC_def, expectUniformC_def, ← Finset.sum_mul, mul_assoc]

lemma expectUniformC_sum {α ι : Type*} [Fintype α] [Nonempty α]
    (s : Finset ι) (f : ι → α → ℂ) :
    expectUniformC (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, expectUniformC (f i) := by
  simp only [expectUniformC_eq_expectPMFC, expectPMFC_sum]

lemma star_expectUniformC {α : Type*} [Fintype α] [Nonempty α] (f : α → ℂ) :
    starRingEnd ℂ (expectUniformC f) = expectUniformC (fun x ↦ starRingEnd ℂ (f x)) := by
  simp only [expectUniformC_eq_expectPMFC, star_expectPMFC]

lemma expectUniformC_ofReal {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    expectUniformC (fun x ↦ (f x : ℂ)) = (expectPMF (uniformPMF α) f : ℂ) := by
  rw [expectUniformC_eq_expectPMFC, expectPMFC_def, expectPMF_def, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun x _ ↦ (Complex.ofReal_mul _ _).symm

lemma norm_expectUniformC_le {α : Type*} [Fintype α] [Nonempty α] (f : α → ℂ) :
    ‖expectUniformC f‖ ≤ expectPMF (uniformPMF α) (fun x ↦ ‖f x‖) := by
  rw [expectUniformC_eq_expectPMFC]
  exact norm_expectPMFC_le (uniformPMF α) f

lemma expectUniformC_equiv {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (e : α ≃ β) (f : β → ℂ) :
    expectUniformC (fun x ↦ f (e x)) = expectUniformC f := by
  rw [expectUniformC_def, expectUniformC_def, Fintype.card_congr e, Fintype.sum_equiv e _ f]
  intro _; rfl

lemma expectUniformC_prod {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (f : α × β → ℂ) :
    expectUniformC f = expectUniformC (fun x : α ↦ expectUniformC (fun y : β ↦ f (x, y))) := by
  simp only [expectUniformC_def, Fintype.card_prod, Nat.cast_mul, mul_inv_rev,
    Fintype.sum_prod_type, ← Finset.mul_sum]
  ring

/-- Uniform inner product
$\langle f, g \rangle = \mathbb{E}_{x \sim \mathcal{U}}[f(x)\overline{g(x)}]$
on a finite nonempty type (`main.tex:692`). -/
noncomputable def innerUniform {α : Type*} [Fintype α] [Nonempty α] (f g : α → ℂ) : ℂ :=
  expectUniformC (fun x ↦ f x * starRingEnd ℂ (g x))

lemma innerUniform_def {α : Type*} [Fintype α] [Nonempty α] (f g : α → ℂ) :
    innerUniform f g = expectUniformC (fun x ↦ f x * starRingEnd ℂ (g x)) := by rfl

/-- Uniform $L^s$ norm $\|f\|_s = (\mathbb{E}_{x \sim \mathcal{U}}[\|f(x)\|^s])^{1/s}$
(`main.tex:692`). -/
noncomputable def lpNormUniform {α : Type*} [Fintype α] [Nonempty α]
    (s : ℝ) (f : α → ℂ) : ℝ :=
  (expectPMF (uniformPMF α) (fun x ↦ ‖f x‖ ^ s)) ^ (1 / s)

lemma lpNormUniform_def {α : Type*} [Fintype α] [Nonempty α] (s : ℝ) (f : α → ℂ) :
    lpNormUniform s f = (expectPMF (uniformPMF α) (fun x ↦ ‖f x‖ ^ s)) ^ (1 / s) := by rfl

lemma lpNormUniform_eq_card_sum {α : Type*} [Fintype α] [Nonempty α] (s : ℝ) (f : α → ℂ) :
    lpNormUniform s f =
      ((Fintype.card α : ℝ)⁻¹ * ∑ x : α, ‖f x‖ ^ s) ^ (1 / s) := by
  rw [lpNormUniform_def, expectPMF_def, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [toProbDist_uniformPMF]

lemma lpNormUniform_nonneg {α : Type*} [Fintype α] [Nonempty α] (s : ℝ) (f : α → ℂ) :
    0 ≤ lpNormUniform s f :=
  Real.rpow_nonneg (expectPMF_nonneg _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _

@[simp]
lemma lpNormUniform_one {α : Type*} [Fintype α] [Nonempty α] (f : α → ℂ) :
    lpNormUniform 1 f = expectPMF (uniformPMF α) (fun x ↦ ‖f x‖) := by
  rw [lpNormUniform_def, div_one, Real.rpow_one]
  congr 1
  ext x
  exact Real.rpow_one ‖f x‖

lemma lpNormUniform_zero_fun {α : Type*} [Fintype α] [Nonempty α] {s : ℝ} (hs : 0 < s) :
    lpNormUniform s (0 : α → ℂ) = 0 := by
  have h1s : 1 / s ≠ 0 := one_div_ne_zero hs.ne'
  rw [lpNormUniform_def]
  have hexp : expectPMF (uniformPMF α) (fun x : α ↦ ‖(0 : α → ℂ) x‖ ^ s) = 0 := by
    simp [Real.zero_rpow hs.ne', expectPMF_def]
  rw [hexp, Real.zero_rpow h1s]

lemma lpNormUniform_const_mul {α : Type*} [Fintype α] [Nonempty α] {s : ℝ} (hs : 0 < s)
    (c : ℂ) (f : α → ℂ) :
    lpNormUniform s (fun x ↦ c * f x) = ‖c‖ * lpNormUniform s f := by
  rw [lpNormUniform_def, lpNormUniform_def]
  have hmul : (fun x : α ↦ ‖c * f x‖ ^ s) = fun x ↦ ‖c‖ ^ s * ‖f x‖ ^ s := by
    ext x
    rw [norm_mul, Real.mul_rpow (norm_nonneg c) (norm_nonneg (f x))]
  rw [hmul, expectPMF_const_mul,
    Real.mul_rpow (Real.rpow_nonneg (norm_nonneg c) s)
      (expectPMF_nonneg _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
    ← Real.rpow_mul (norm_nonneg c), mul_one_div_cancel hs.ne', Real.rpow_one]

lemma lpNormUniform_conj {α : Type*} [Fintype α] [Nonempty α] (s : ℝ) (f : α → ℂ) :
    lpNormUniform s (fun x ↦ starRingEnd ℂ (f x)) = lpNormUniform s f := by
  simp [lpNormUniform_def]

lemma lpNormUniform_equiv {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (s : ℝ) (e : α ≃ β) (f : β → ℂ) :
    lpNormUniform s (fun x ↦ f (e x)) = lpNormUniform s f := by
  rw [lpNormUniform_eq_card_sum, lpNormUniform_eq_card_sum, Fintype.card_congr e]
  congr 2
  exact Fintype.sum_equiv e _ (fun y ↦ ‖f y‖ ^ s) fun _ ↦ rfl

lemma rpow_lpNormUniform {α : Type*} [Fintype α] [Nonempty α] {s : ℝ} (hs : 0 < s)
    (f : α → ℂ) :
    (lpNormUniform s f) ^ s = expectPMF (uniformPMF α) (fun x ↦ ‖f x‖ ^ s) := by
  rw [lpNormUniform_def,
    ← Real.rpow_mul (expectPMF_nonneg _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
    one_div_mul_cancel hs.ne', Real.rpow_one]

/-- Minkowski's triangle inequality for `lpNormUniform` when $s \ge 1$. -/
lemma lpNormUniform_add_le {α : Type*} [Fintype α] [Nonempty α] {s : ℝ} (hs : 1 ≤ s)
    (f g : α → ℂ) :
    lpNormUniform s (fun x ↦ f x + g x) ≤ lpNormUniform s f + lpNormUniform s g := by
  have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs
  have h1s : 0 ≤ 1 / s := by positivity
  have hc : 0 ≤ (Fintype.card α : ℝ)⁻¹ := by positivity
  have hsplit (h : α → ℂ) :
      lpNormUniform s h = ((Fintype.card α : ℝ)⁻¹) ^ (1 / s) * (∑ x : α, ‖h x‖ ^ s) ^ (1 / s) := by
    rw [lpNormUniform_eq_card_sum,
      Real.mul_rpow hc (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
  rw [hsplit, hsplit, hsplit, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hc _)
  have htri : ∑ x : α, ‖f x + g x‖ ^ s ≤ ∑ x : α, (‖f x‖ + ‖g x‖) ^ s :=
    Finset.sum_le_sum fun x _ ↦
      Real.rpow_le_rpow (norm_nonneg _) (norm_add_le (f x) (g x)) hs0.le
  refine (Real.rpow_le_rpow
    (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) htri h1s).trans ?_
  exact Real.Lp_add_le_of_nonneg (s := univ) hs (fun x _ ↦ norm_nonneg (f x))
    (fun x _ ↦ norm_nonneg (g x))

/-- Finite-sum Minkowski inequality for `lpNormUniform` when $s \ge 1$. -/
lemma lpNormUniform_sum_le {α κ : Type*} [Fintype α] [Nonempty α] {s : ℝ} (hs : 1 ≤ s)
    (S : Finset κ) (f : κ → α → ℂ) :
    lpNormUniform s (fun x ↦ ∑ k ∈ S, f k x) ≤ ∑ k ∈ S, lpNormUniform s (f k) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs
    simpa [Pi.zero_def] using (lpNormUniform_zero_fun (α := α) hs0).le
  | insert k S hk ih =>
    simp only [Finset.sum_insert hk]
    exact (lpNormUniform_add_le hs (f k) (fun x ↦ ∑ j ∈ S, f j x)).trans (by linarith)

/-- Hölder's inequality for `expectUniformC` with conjugate exponents $p, q$. -/
lemma norm_expectUniformC_mul_le {α : Type*} [Fintype α] [Nonempty α] {p q : ℝ}
    (hpq : p.HolderConjugate q) (f g : α → ℂ) :
    ‖expectUniformC (fun x ↦ f x * g x)‖ ≤ lpNormUniform p f * lpNormUniform q g := by
  have hc : 0 < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcinv : 0 ≤ (Fintype.card α : ℝ)⁻¹ := inv_nonneg.mpr hc.le
  calc
    ‖expectUniformC (fun x ↦ f x * g x)‖
      ≤ expectPMF (uniformPMF α) (fun x ↦ ‖f x * g x‖) := norm_expectUniformC_le _
    _ = (Fintype.card α : ℝ)⁻¹ * ∑ x : α, ‖f x‖ * ‖g x‖ := by
        rw [expectPMF_def, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ ↦ by rw [toProbDist_uniformPMF, norm_mul]
    _ ≤ (Fintype.card α : ℝ)⁻¹ *
          ((∑ x : α, ‖f x‖ ^ p) ^ (1 / p) * (∑ x : α, ‖g x‖ ^ q) ^ (1 / q)) :=
        mul_le_mul_of_nonneg_left
          (Real.inner_le_Lp_mul_Lq_of_nonneg (s := univ) hpq (fun _ _ ↦ norm_nonneg _)
            (fun _ _ ↦ norm_nonneg _)) hcinv
    _ = (((Fintype.card α : ℝ)⁻¹) ^ (1 / p) * (∑ x : α, ‖f x‖ ^ p) ^ (1 / p)) *
          (((Fintype.card α : ℝ)⁻¹) ^ (1 / q) * (∑ x : α, ‖g x‖ ^ q) ^ (1 / q)) := by
        have hpow : (Fintype.card α : ℝ)⁻¹ =
            ((Fintype.card α : ℝ)⁻¹) ^ (1 / p) * ((Fintype.card α : ℝ)⁻¹) ^ (1 / q) := by
          rw [← Real.rpow_add (inv_pos.mpr hc)]
          simp only [one_div]
          rw [hpq.inv_add_inv_eq_one, Real.rpow_one]
        conv_lhs => rw [hpow]
        ring
    _ = lpNormUniform p f * lpNormUniform q g := by
        rw [lpNormUniform_eq_card_sum, lpNormUniform_eq_card_sum,
          Real.mul_rpow hcinv (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
          Real.mul_rpow hcinv (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]

/-- $L^1$–$L^\infty$ norming witness: for every $h : \alpha \to \mathbb{C}$ there exists
$g : \alpha \to \mathbb{C}$ with $\forall x, \|g(x)\| \le 1$ and
$\langle h, g \rangle = \|h\|_1$. -/
lemma exists_norm_le_one_innerUniform_eq_lpNormUniform_one {α : Type*} [Fintype α] [Nonempty α]
    (h : α → ℂ) :
    ∃ g : α → ℂ, (∀ x, ‖g x‖ ≤ 1) ∧ innerUniform h g = (lpNormUniform 1 h : ℂ) := by
  classical
  refine ⟨fun x ↦ if h x = 0 then 0 else h x / (‖h x‖ : ℂ), ?_, ?_⟩
  · intro x
    dsimp only
    split_ifs with hx
    · simp
    · have hpos : 0 < ‖h x‖ := norm_pos_iff.mpr hx
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos, div_self hpos.ne']
  · rw [innerUniform_def, lpNormUniform_one, ← expectUniformC_ofReal]
    congr 1
    ext x
    split_ifs with hx
    · simp [hx]
    · have hne : (‖h x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx)
      rw [map_div₀, Complex.conj_ofReal, mul_div_assoc', Complex.mul_conj,
        Complex.normSq_eq_norm_sq, Complex.ofReal_pow, sq, mul_div_cancel_right₀ _ hne]

/-- $L^s$–$L^q$ norming witness ($s > 1$): when $\|h\|_s > 0$ and $s, q$ are Hölder conjugates,
there exists $g : \alpha \to \mathbb{C}$ with $\|g\|_q = 1$ and
$\langle h, g \rangle = \|h\|_s$ (`main.tex:697-698`). -/
lemma exists_lpNormUniform_eq_one_innerUniform_eq {α : Type*} [Fintype α] [Nonempty α]
    {s q : ℝ} (hpq : s.HolderConjugate q) {h : α → ℂ} (hh : 0 < lpNormUniform s h) :
    ∃ g : α → ℂ, lpNormUniform q g = 1 ∧ innerUniform h g = (lpNormUniform s h : ℂ) := by
  classical
  set L := lpNormUniform s h
  have hs1 : 0 < s - 1 := sub_pos.mpr hpq.lt
  have hq0 : 0 < q := hpq.symm.pos
  have hsq : (s - 1) * q = s := by
    have h1 := hpq.inv_add_inv_eq_one
    have hs_ne : s ≠ 0 := hpq.pos.ne'
    have hq_ne : q ≠ 0 := hq0.ne'
    field_simp at h1 ⊢
    linarith
  let g : α → ℂ := fun x ↦
    if h x = 0 then 0
    else (((‖h x‖ / L) ^ (s - 1) : ℝ) : ℂ) * (h x / (‖h x‖ : ℂ))
  have hgnorm (x : α) : ‖g x‖ ^ q = ‖h x‖ ^ s / L ^ s := by
    dsimp only [g]
    split_ifs with hx
    · simp [hx, Real.zero_rpow hq0.ne', Real.zero_rpow hpq.pos.ne']
    · have hpos : 0 < ‖h x‖ := norm_pos_iff.mpr hx
      have hunit : ‖h x / (‖h x‖ : ℂ)‖ = 1 := by
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos, div_self hpos.ne']
      rw [norm_mul, hunit, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (div_nonneg hpos.le hh.le) _),
        ← Real.rpow_mul (div_nonneg hpos.le hh.le), hsq,
        Real.div_rpow hpos.le hh.le]
  refine ⟨g, ?_, ?_⟩
  · rw [lpNormUniform_def]
    have hexp : expectPMF (uniformPMF α) (fun x ↦ ‖g x‖ ^ q) = 1 := by
      simp_rw [hgnorm, div_eq_inv_mul]
      rw [expectPMF_const_mul, ← rpow_lpNormUniform hpq.pos h]
      exact inv_mul_cancel₀ (Real.rpow_pos_of_pos hh s).ne'
    rw [hexp, Real.one_rpow]
  · have hterm (x : α) :
        h x * starRingEnd ℂ (g x) = ((‖h x‖ ^ s / L ^ (s - 1) : ℝ) : ℂ) := by
      dsimp only [g]
      split_ifs with hx
      · simp [hx, Real.zero_rpow hpq.pos.ne']
      · have hpos : 0 < ‖h x‖ := norm_pos_iff.mpr hx
        have hne : (‖h x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
        have hphase : h x * starRingEnd ℂ (h x / (‖h x‖ : ℂ)) = (‖h x‖ : ℂ) := by
          rw [map_div₀, Complex.conj_ofReal, mul_div_assoc', Complex.mul_conj,
            Complex.normSq_eq_norm_sq, Complex.ofReal_pow, sq, mul_div_cancel_right₀ _ hne]
        rw [map_mul, Complex.conj_ofReal, mul_left_comm, hphase, ← Complex.ofReal_mul,
          Real.div_rpow hpos.le hh.le, div_mul_eq_mul_div, ← Real.rpow_add_one hpos.ne',
          sub_add_cancel]
    rw [innerUniform_def]
    simp_rw [hterm]
    rw [expectUniformC_ofReal]
    congr 1
    simp_rw [div_eq_inv_mul]
    rw [expectPMF_const_mul, ← rpow_lpNormUniform hpq.pos h, ← div_eq_inv_mul,
      ← Real.rpow_sub hh, sub_sub_cancel, Real.rpow_one]

end UniformNormsAndExpectations

/-! ### 2. Hypergrid characters, Fourier expansion, and Plancherel identity -/

section HypergridFourier

/-- Product additive character $\chi_u(x) = \prod_{i \in \iota} \omega_i^{u_i x_i}$ on
`Hypergrid m` (`main.tex:573`). -/
noncomputable def hypergridChar {ι : Type*} [Fintype ι] {m : ι → ℕ} [∀ i, NeZero (m i)]
    (u x : Hypergrid m) : ℂ :=
  ∏ i : ι, ZMod.stdAddChar (u i * x i)

lemma hypergridChar_def {ι : Type*} [Fintype ι] {m : ι → ℕ} [∀ i, NeZero (m i)]
    (u x : Hypergrid m) :
    hypergridChar u x = ∏ i : ι, ZMod.stdAddChar (u i * x i) := by rfl

@[simp]
lemma hypergridChar_zero_left {ι : Type*} [Fintype ι] {m : ι → ℕ} [∀ i, NeZero (m i)]
    (x : Hypergrid m) :
    hypergridChar 0 x = 1 := by
  simp [hypergridChar_def]

@[simp]
lemma hypergridChar_zero_right {ι : Type*} [Fintype ι] {m : ι → ℕ} [∀ i, NeZero (m i)]
    (u : Hypergrid m) :
    hypergridChar u 0 = 1 := by
  simp [hypergridChar_def]

lemma hypergridChar_comm {ι : Type*} [Fintype ι] {m : ι → ℕ} [∀ i, NeZero (m i)]
    (u x : Hypergrid m) :
    hypergridChar u x = hypergridChar x u := by
  simp only [hypergridChar_def]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [mul_comm]

lemma hypergridChar_add_left {ι : Type*} [Fintype ι] {m : ι → ℕ} [∀ i, NeZero (m i)]
    (u v x : Hypergrid m) :
    hypergridChar (u + v) x = hypergridChar u x * hypergridChar v x := by
  rw [hypergridChar_def, hypergridChar_def, hypergridChar_def, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Pi.add_apply, add_mul, AddChar.map_add_eq_mul]

lemma hypergridChar_add_right {ι : Type*} [Fintype ι] {m : ι → ℕ} [∀ i, NeZero (m i)]
    (u x y : Hypergrid m) :
    hypergridChar u (x + y) = hypergridChar u x * hypergridChar u y := by
  rw [hypergridChar_comm, hypergridChar_add_left, hypergridChar_comm x u, hypergridChar_comm y u]

lemma conj_stdAddChar {L : ℕ} [NeZero L] (z : ZMod L) :
    starRingEnd ℂ (ZMod.stdAddChar z) = ZMod.stdAddChar (-z) := by
  have h1 : ZMod.stdAddChar z * ZMod.stdAddChar (-z) = 1 := by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  have hnorm : ‖ZMod.stdAddChar z‖ = 1 := by
    rw [ZMod.stdAddChar_apply]
    exact Circle.norm_coe (ZMod.toCircle z)
  have hconj : ZMod.stdAddChar z * starRingEnd ℂ (ZMod.stdAddChar z) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm, one_pow, Complex.ofReal_one]
  have hne : ZMod.stdAddChar z ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  exact mul_left_cancel₀ hne (hconj.trans h1.symm)

lemma conj_hypergridChar {ι : Type*} [Fintype ι] {m : ι → ℕ} [∀ i, NeZero (m i)]
    (u x : Hypergrid m) :
    starRingEnd ℂ (hypergridChar u x) = hypergridChar (-u) x := by
  rw [hypergridChar_def, hypergridChar_def, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [conj_stdAddChar, Pi.neg_apply, neg_mul]

lemma hypergridChar_sub_left {ι : Type*} [Fintype ι] {m : ι → ℕ} [∀ i, NeZero (m i)]
    (u v x : Hypergrid m) :
    hypergridChar (u - v) x = hypergridChar u x * starRingEnd ℂ (hypergridChar v x) := by
  rw [sub_eq_add_neg, hypergridChar_add_left, conj_hypergridChar]

/-- Cyclic character orthogonality
$\sum_{a \in \mathbb{Z}_L} \omega_L^{k a} = L \mathbf{1}_{k=0}$. -/
lemma sum_stdAddChar_mul {L : ℕ} [NeZero L] (k : ZMod L) :
    ∑ a : ZMod L, ZMod.stdAddChar (k * a) = if k = 0 then (L : ℂ) else 0 := by
  have hhom : (fun a : ZMod L ↦ ZMod.stdAddChar (k * a)) = ZMod.stdAddCharHom k := by
    ext a
    rw [ZMod.stdAddCharHom_apply, mul_comm]
  rw [hhom, AddChar.sum_eq_ite, ZMod.card]
  have hinj : ZMod.stdAddCharHom k = 0 ↔ k = 0 := by
    rw [← ZMod.stdAddCharHom_zero]
    exact ZMod.stdAddCharHom_injective.eq_iff
  simp [hinj]

/-- Orthogonality of hypergrid characters:
$\sum_{x \in \mathbb{Z}_M} \chi_u(x) = |\mathbb{Z}_M| \mathbf{1}_{u = 0}$. -/
lemma sum_hypergridChar {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (u : Hypergrid m) :
    ∑ x : Hypergrid m, hypergridChar u x =
      if u = 0 then (Fintype.card (Hypergrid m) : ℂ) else 0 := by
  have hprod : ∑ x : Hypergrid m, hypergridChar u x =
      ∏ i : ι, ∑ a : ZMod (m i), ZMod.stdAddChar (u i * a) := by
    simp only [hypergridChar_def]
    exact (Fintype.prod_sum fun i a ↦ ZMod.stdAddChar (u i * a)).symm
  rw [hprod]
  simp_rw [sum_stdAddChar_mul]
  split_ifs with hu
  · subst hu
    simp
  · obtain ⟨i, hi⟩ : ∃ i : ι, u i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hu (funext hall)
    exact Finset.prod_eq_zero (mem_univ i) (by simp [hi])

lemma expectUniformC_hypergridChar {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (u : Hypergrid m) :
    expectUniformC (hypergridChar u) = if u = 0 then 1 else 0 := by
  have hcard : (Fintype.card (Hypergrid m) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [expectUniformC_def, sum_hypergridChar]
  split_ifs with hu
  · exact inv_mul_cancel₀ hcard
  · simp

/-- Fourier coefficient $\hat{f}(u) = \mathbb{E}_{x \sim \mathbb{Z}_M}[f(x)\overline{\chi_u(x)}]$
on `Hypergrid m` (`main.tex:576-578`). -/
noncomputable def fourierCoeffHypergrid {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (f : Hypergrid m → ℂ) (u : Hypergrid m) : ℂ :=
  expectUniformC (fun x ↦ f x * starRingEnd ℂ (hypergridChar u x))

lemma fourierCoeffHypergrid_def {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (f : Hypergrid m → ℂ) (u : Hypergrid m) :
    fourierCoeffHypergrid f u =
      expectUniformC (fun x ↦ f x * starRingEnd ℂ (hypergridChar u x)) := by rfl

@[simp]
lemma fourierCoeffHypergrid_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (f : Hypergrid m → ℂ) :
    fourierCoeffHypergrid f 0 = expectUniformC f := by
  simp [fourierCoeffHypergrid_def]

lemma fourierCoeffHypergrid_add {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (f g : Hypergrid m → ℂ) (u : Hypergrid m) :
    fourierCoeffHypergrid (fun x ↦ f x + g x) u =
      fourierCoeffHypergrid f u + fourierCoeffHypergrid g u := by
  simp only [fourierCoeffHypergrid_def, add_mul, expectUniformC_add]

lemma fourierCoeffHypergrid_const_mul {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (c : ℂ) (f : Hypergrid m → ℂ) (u : Hypergrid m) :
    fourierCoeffHypergrid (fun x ↦ c * f x) u = c * fourierCoeffHypergrid f u := by
  simp only [fourierCoeffHypergrid_def, mul_assoc, expectUniformC_const_mul]

lemma fourierCoeffHypergrid_sum {ι κ : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (S : Finset κ) (f : κ → Hypergrid m → ℂ) (u : Hypergrid m) :
    fourierCoeffHypergrid (fun x ↦ ∑ k ∈ S, f k x) u =
      ∑ k ∈ S, fourierCoeffHypergrid (f k) u := by
  simp only [fourierCoeffHypergrid_def, Finset.sum_mul, expectUniformC_sum]

lemma fourierCoeffHypergrid_hypergridChar {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (v u : Hypergrid m) :
    fourierCoeffHypergrid (hypergridChar v) u = if u = v then 1 else 0 := by
  rw [fourierCoeffHypergrid_def]
  have hsub : (fun x : Hypergrid m ↦ hypergridChar v x * starRingEnd ℂ (hypergridChar u x)) =
      hypergridChar (v - u) := by
    ext x
    exact (hypergridChar_sub_left v u x).symm
  rw [hsub, expectUniformC_hypergridChar]
  by_cases h : u = v
  · simp [h]
  · have hvu : v - u ≠ 0 := mt sub_eq_zero.mp (Ne.symm h)
    simp [h, hvu]

/-- Fourier inversion over hypergrids (`main.tex:573`):
$f(x) = \sum_{u \in \mathbb{Z}_M} \hat{f}(u)\,\chi_u(x)$. -/
theorem fourier_inversion_hypergrid {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (f : Hypergrid m → ℂ) (x : Hypergrid m) :
    f x = ∑ u : Hypergrid m, fourierCoeffHypergrid f u * hypergridChar u x := by
  simp only [fourierCoeffHypergrid_def, expectUniformC_def]
  have hswap : ∑ u : Hypergrid m,
      ((Fintype.card (Hypergrid m) : ℂ)⁻¹ *
        ∑ y : Hypergrid m, f y * starRingEnd ℂ (hypergridChar u y)) * hypergridChar u x =
      (Fintype.card (Hypergrid m) : ℂ)⁻¹ *
        ∑ y : Hypergrid m, f y * ∑ u : Hypergrid m, hypergridChar (x - y) u := by
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [hypergridChar_comm u x, hypergridChar_comm u y]
    calc
      (Fintype.card (Hypergrid m) : ℂ)⁻¹ *
          (f y * ((starRingEnd ℂ) (hypergridChar y u) * hypergridChar x u))
        = (Fintype.card (Hypergrid m) : ℂ)⁻¹ *
            (f y * (hypergridChar x u * (starRingEnd ℂ) (hypergridChar y u))) := by ring
      _ = (Fintype.card (Hypergrid m) : ℂ)⁻¹ * (f y * hypergridChar (x - y) u) := by
            rw [← hypergridChar_sub_left x y u]
  rw [hswap]
  have hcard : (Fintype.card (Hypergrid m) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Finset.sum_eq_single x]
  · rw [sub_self, sum_hypergridChar, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      ← mul_assoc, mul_comm (Fintype.card (Hypergrid m) : ℂ)⁻¹ (f x), mul_assoc,
      inv_mul_cancel₀ hcard, mul_one]
  · intro y _ hy
    have hxy : x - y ≠ 0 := sub_ne_zero.mpr hy.symm
    rw [sum_hypergridChar (x - y), ite_eq_right_iff.mpr fun h ↦ absurd h hxy, mul_zero]
  · intro hx
    exact absurd (mem_univ x) hx

/-- Parseval–Plancherel identity over hypergrids (`main.tex:698`):
$\langle f, g \rangle = \sum_{u \in \mathbb{Z}_M} \hat{f}(u)\overline{\hat{g}(u)}$. -/
theorem innerUniform_eq_sum_fourierCoeffHypergrid {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ι → ℕ} [∀ i, NeZero (m i)] (f g : Hypergrid m → ℂ) :
    innerUniform f g =
      ∑ u : Hypergrid m, fourierCoeffHypergrid f u * starRingEnd ℂ (fourierCoeffHypergrid g u) := by
  rw [innerUniform_def]
  conv_lhs =>
    arg 1; ext x
    rw [fourier_inversion_hypergrid f x, Finset.sum_mul]
  rw [expectUniformC_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  simp_rw [mul_assoc]
  rw [expectUniformC_const_mul]
  congr 1
  rw [fourierCoeffHypergrid_def, star_expectUniformC]
  congr 1
  ext x
  simp [mul_comm]

end HypergridFourier

/-! ### 3. Coordinate Laplacians and directional Laplacians -/

section CoordinateLaplacians

/-- The $i$-th coordinate Laplacian $L_i f(x) = f(x) - \mathbb{E}_{a \sim \mathbb{Z}_{m_i}}
[f(x^{(i) \to a})]$ (`Definition 4`, `main.tex:550`). -/
noncomputable def coordLaplacian {ι : Type*} [DecidableEq ι] {m : ι → ℕ} [∀ i, NeZero (m i)]
    (i : ι) (f : Hypergrid m → ℂ) (x : Hypergrid m) : ℂ :=
  f x - (m i : ℂ)⁻¹ * ∑ a : ZMod (m i), f (coordUpdate x i a)

lemma coordLaplacian_def {ι : Type*} [DecidableEq ι] {m : ι → ℕ} [∀ i, NeZero (m i)]
    (i : ι) (f : Hypergrid m → ℂ) (x : Hypergrid m) :
    coordLaplacian i f x =
      f x - (m i : ℂ)⁻¹ * ∑ a : ZMod (m i), f (coordUpdate x i a) := by rfl

/-- Real-valued $i$-th coordinate Laplacian $L_i f(x)$ on `Hypergrid m → ℝ` (`main.tex:158`). -/
noncomputable def coordLaplacianReal {ι : Type*} [DecidableEq ι] {m : ι → ℕ} [∀ i, NeZero (m i)]
    (i : ι) (f : Hypergrid m → ℝ) (x : Hypergrid m) : ℝ :=
  f x - (m i : ℝ)⁻¹ * ∑ a : ZMod (m i), f (coordUpdate x i a)

lemma coordLaplacianReal_def {ι : Type*} [DecidableEq ι] {m : ι → ℕ} [∀ i, NeZero (m i)]
    (i : ι) (f : Hypergrid m → ℝ) (x : Hypergrid m) :
    coordLaplacianReal i f x =
      f x - (m i : ℝ)⁻¹ * ∑ a : ZMod (m i), f (coordUpdate x i a) := by rfl

lemma ofReal_coordLaplacianReal {ι : Type*} [DecidableEq ι] {m : ι → ℕ} [∀ i, NeZero (m i)]
    (i : ι) (f : Hypergrid m → ℝ) (x : Hypergrid m) :
    ((coordLaplacianReal i f x : ℝ) : ℂ) = coordLaplacian i (fun y ↦ (f y : ℂ)) x := by
  simp [coordLaplacianReal_def, coordLaplacian_def]

/-- Directional coordinate Laplacian $L_i^a f(x) = (f(x) - f(x^{(i) \to a})) / m_i$
(`Definition 4`, `main.tex:553`). -/
noncomputable def coordLaplacianDir {ι : Type*} [DecidableEq ι] {m : ι → ℕ}
    (i : ι) (a : ZMod (m i)) (f : Hypergrid m → ℂ) (x : Hypergrid m) : ℂ :=
  (f x - f (coordUpdate x i a)) / (m i : ℂ)

lemma coordLaplacianDir_def {ι : Type*} [DecidableEq ι] {m : ι → ℕ}
    (i : ι) (a : ZMod (m i)) (f : Hypergrid m → ℂ) (x : Hypergrid m) :
    coordLaplacianDir i a f x = (f x - f (coordUpdate x i a)) / (m i : ℂ) := by rfl

/-- Real-valued directional coordinate Laplacian $L_i^a f(x) = (f(x) - f(x^{(i) \to a})) / m_i$
for Section 4.1 (`main.tex:553, 867`). -/
noncomputable def coordLaplacianDirReal {ι : Type*} [DecidableEq ι] {m : ι → ℕ}
    (i : ι) (a : ZMod (m i)) (f : Hypergrid m → ℝ) (x : Hypergrid m) : ℝ :=
  (f x - f (coordUpdate x i a)) / (m i : ℝ)

lemma coordLaplacianDirReal_def {ι : Type*} [DecidableEq ι] {m : ι → ℕ}
    (i : ι) (a : ZMod (m i)) (f : Hypergrid m → ℝ) (x : Hypergrid m) :
    coordLaplacianDirReal i a f x = (f x - f (coordUpdate x i a)) / (m i : ℝ) := by rfl

lemma ofReal_coordLaplacianDirReal {ι : Type*} [DecidableEq ι] {m : ι → ℕ}
    (i : ι) (a : ZMod (m i)) (f : Hypergrid m → ℝ) (x : Hypergrid m) :
    ((coordLaplacianDirReal i a f x : ℝ) : ℂ) = coordLaplacianDir i a (fun y ↦ (f y : ℂ)) x := by
  simp [coordLaplacianDirReal_def, coordLaplacianDir_def]

@[simp]
lemma coordLaplacianDir_self {ι : Type*} [DecidableEq ι] {m : ι → ℕ}
    (i : ι) (f : Hypergrid m → ℂ) (x : Hypergrid m) :
    coordLaplacianDir i (x i) f x = 0 := by
  simp [coordLaplacianDir_def]

@[simp]
lemma coordLaplacianDirReal_self {ι : Type*} [DecidableEq ι] {m : ι → ℕ}
    (i : ι) (f : Hypergrid m → ℝ) (x : Hypergrid m) :
    coordLaplacianDirReal i (x i) f x = 0 := by
  simp [coordLaplacianDirReal_def]

/-- Directional decomposition $L_i f(x) = \sum_{a \in \mathbb{Z}_{m_i}} L_i^a f(x)$
(`main.tex:554`). -/
lemma coordLaplacian_eq_sum_coordLaplacianDir {ι : Type*} [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (i : ι) (f : Hypergrid m → ℂ) (x : Hypergrid m) :
    coordLaplacian i f x = ∑ a : ZMod (m i), coordLaplacianDir i a f x := by
  have hmi : (m i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (m i))
  simp only [coordLaplacianDir_def, div_eq_inv_mul, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  rw [coordLaplacian_def, mul_sub, inv_mul_cancel_left₀ hmi]

/-- Edge skew-symmetry $L_i^{x_i} h(x^{(i) \to b}) = - L_i^b h(x)$ (`main.tex:726-728`). -/
lemma coordLaplacianDir_skew {ι : Type*} [DecidableEq ι] {m : ι → ℕ}
    (i : ι) (b : ZMod (m i)) (h : Hypergrid m → ℂ) (x : Hypergrid m) :
    coordLaplacianDir i (x i) h (coordUpdate x i b) = - coordLaplacianDir i b h x := by
  rw [coordLaplacianDir_def, coordLaplacianDir_def, coordUpdate_idem, coordUpdate_eq_self]
  ring

lemma coordLaplacianDir_coordUpdate_skew {ι : Type*} [DecidableEq ι] {m : ι → ℕ}
    (i : ι) (a d : ZMod (m i)) (h : Hypergrid m → ℂ) (x : Hypergrid m) :
    coordLaplacianDir i a h (coordUpdate x i (a + d)) =
      - coordLaplacianDir i (a + d) h (coordUpdate x i a) := by
  simp only [coordLaplacianDir_def, coordUpdate_idem]
  ring

private lemma coordLaplacian_hypergridChar {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (i : ι) (u x : Hypergrid m) :
    coordLaplacian i (hypergridChar u) x = if u i ≠ 0 then hypergridChar u x else 0 := by
  have hmi : (m i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (m i))
  have hchar (a : ZMod (m i)) :
      hypergridChar u (coordUpdate x i a) =
        (∏ j ∈ univ.erase i, ZMod.stdAddChar (u j * x j)) * ZMod.stdAddChar (u i * a) := by
    rw [hypergridChar_def, ← Finset.mul_prod_erase univ _ (mem_univ i), mul_comm]
    congr 1
    · exact Finset.prod_congr rfl fun j hj ↦ by
        rw [coordUpdate_of_ne x a (Finset.ne_of_mem_erase hj)]
    · rw [coordUpdate_same]
  rw [coordLaplacian_def]
  simp_rw [hchar]
  rw [← Finset.mul_sum, sum_stdAddChar_mul]
  by_cases hui : u i = 0
  · simp only [hui, ne_eq, not_true_eq_false, ↓reduceIte]
    have hx : hypergridChar u x = ∏ j ∈ univ.erase i, ZMod.stdAddChar (u j * x j) := by
      rw [hypergridChar_def, ← Finset.mul_prod_erase univ _ (mem_univ i), hui, zero_mul,
        AddChar.map_zero_eq_one, one_mul]
    rw [hx, mul_comm (∏ j ∈ univ.erase i, _), ← mul_assoc, inv_mul_cancel₀ hmi, one_mul, sub_self]
  · simp [hui]

/-- Fourier expansion of the $i$-th coordinate Laplacian (`\label{hehe5}`, `main.tex:581`):
$L_i f(x) = \sum_{u : u_i \ne 0} \hat{f}(u)\,\chi_u(x)$. -/
theorem coordLaplacian_eq_fourier {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (i : ι) (f : Hypergrid m → ℂ) (x : Hypergrid m) :
    coordLaplacian i f x =
      ∑ u ∈ univ.filter (fun u : Hypergrid m ↦ u i ≠ 0),
        fourierCoeffHypergrid f u * hypergridChar u x := by
  have hlin : coordLaplacian i f x =
      ∑ u : Hypergrid m, fourierCoeffHypergrid f u * coordLaplacian i (hypergridChar u) x := by
    rw [coordLaplacian_def]
    conv_lhs =>
      rw [fourier_inversion_hypergrid f x]
      arg 2; arg 2; arg 2; ext a
      rw [fourier_inversion_hypergrid f (coordUpdate x i a)]
    rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [coordLaplacian_def, mul_sub, ← Finset.mul_sum, ← mul_assoc,
      mul_comm (m i : ℂ)⁻¹ (fourierCoeffHypergrid f u), mul_assoc]
  rw [hlin, Finset.sum_filter]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [coordLaplacian_hypergridChar]
  split_ifs <;> ring

end CoordinateLaplacians

/-! ### 4. Noise operator $T_\rho$, reverse contraction, interpolation $g_{t, 1-t}$, and
$\Delta^\gamma$ -/

section NoiseAndDegreeOperators

/-- Frequency support $\mathrm{supp}(u) = \{i \in \iota : u_i \ne 0\}$ (`main.tex:591`). -/
def freqSupport {ι : Type*} [Fintype ι] {m : ι → ℕ} (u : Hypergrid m) : Finset ι :=
  univ.filter (fun i ↦ u i ≠ 0)

lemma freqSupport_def {ι : Type*} [Fintype ι] {m : ι → ℕ} (u : Hypergrid m) :
    freqSupport u = univ.filter (fun i ↦ u i ≠ 0) := by rfl

@[simp, grind =]
lemma mem_freqSupport_iff {ι : Type*} [Fintype ι] {m : ι → ℕ} {u : Hypergrid m} {i : ι} :
    i ∈ freqSupport u ↔ u i ≠ 0 := by
  simp [freqSupport_def]

@[simp]
lemma freqSupport_zero {ι : Type*} [Fintype ι] {m : ι → ℕ} :
    freqSupport (0 : Hypergrid m) = ∅ := by
  ext i
  simp

/-- Frequency Hamming weight $\# u = |\mathrm{supp}(u)|$ (`main.tex:591`). -/
def freqWeight {ι : Type*} [Fintype ι] {m : ι → ℕ} (u : Hypergrid m) : ℕ :=
  (freqSupport u).card

lemma freqWeight_def {ι : Type*} [Fintype ι] {m : ι → ℕ} (u : Hypergrid m) :
    freqWeight u = (freqSupport u).card := by rfl

@[simp]
lemma freqWeight_zero {ι : Type*} [Fintype ι] {m : ι → ℕ} :
    freqWeight (0 : Hypergrid m) = 0 := by
  simp [freqWeight_def]

lemma freqWeight_pos_iff {ι : Type*} [Fintype ι] {m : ι → ℕ} {u : Hypergrid m} :
    0 < freqWeight u ↔ u ≠ 0 := by
  rw [freqWeight_def, Finset.card_pos, Finset.Nonempty]
  constructor
  · rintro ⟨i, hi⟩ h0
    rw [mem_freqSupport_iff, h0] at hi
    exact hi rfl
  · intro hu
    by_contra hall
    push Not at hall
    apply hu
    ext i
    by_contra hne
    exact hall i (mem_freqSupport_iff.mpr hne)

/-- Coordinate weight of the 1D $\rho$-noise kernel on `ZMod L`. -/
noncomputable def noiseCoordWeight {L : ℕ} (ρ : ℝ) (a b : ZMod L) : ℝ :=
  (if b = a then ρ else 0) + (1 - ρ) * (L : ℝ)⁻¹

/-- Product probability weight of $N_\rho(x)$ on `Hypergrid m` (`main.tex:584`). -/
noncomputable def noiseWeight {ι : Type*} [Fintype ι] {m : ι → ℕ}
    (ρ : ℝ) (x y : Hypergrid m) : ℝ :=
  ∏ i : ι, noiseCoordWeight ρ (x i) (y i)

lemma isProbDist_noiseWeight {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (x : Hypergrid m) :
    IsProbDist (noiseWeight ρ x) := by
  refine ⟨fun y ↦ Finset.prod_nonneg fun i _ ↦ ?_, ?_⟩
  · dsimp only [noiseCoordWeight]
    have h1 : 0 ≤ if y i = x i then ρ else 0 := by split_ifs <;> linarith
    have h2 : 0 ≤ (1 - ρ) * (m i : ℝ)⁻¹ := mul_nonneg (sub_nonneg.mpr hρ1) (by positivity)
    linarith
  · have hprod : ∑ y : Hypergrid m, noiseWeight ρ x y =
        ∏ i : ι, ∑ b : ZMod (m i), noiseCoordWeight ρ (x i) b := by
      simp only [noiseWeight]
      exact (Fintype.prod_sum fun i b ↦ noiseCoordWeight ρ (x i) b).symm
    rw [hprod]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    have hmi : (m i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (m i))
    simp only [noiseCoordWeight, Finset.sum_add_distrib, Finset.sum_ite_eq', mem_univ, ↓reduceIte,
      Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    rw [← mul_assoc, mul_comm (m i : ℝ) (1 - ρ), mul_assoc, mul_inv_cancel₀ hmi, mul_one]
    ring

/-- Product noise distribution $N_\rho(x)$ on `Hypergrid m` (`main.tex:584`). -/
noncomputable def noisePMF {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (x : Hypergrid m) :
    PMF (Hypergrid m) :=
  (isProbDist_noiseWeight hρ0 hρ1 x).toPMF

lemma toProbDist_noisePMF {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (x y : Hypergrid m) :
    (noisePMF ρ hρ0 hρ1 x).toProbDist y = noiseWeight ρ x y :=
  (isProbDist_noiseWeight hρ0 hρ1 x).toReal_toPMF_apply y

/-- Hypergrid noise operator $T_\rho f(x) = \mathbb{E}_{y \sim N_\rho(x)}[f(y)]$
(`Definition 5`, `main.tex:586-588`). -/
noncomputable def noiseOp {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (f : Hypergrid m → ℂ) (x : Hypergrid m) : ℂ :=
  expectPMFC (noisePMF ρ hρ0 hρ1 x) f

lemma noiseOp_def {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (f : Hypergrid m → ℂ) (x : Hypergrid m) :
    noiseOp ρ hρ0 hρ1 f x = expectPMFC (noisePMF ρ hρ0 hρ1 x) f := by rfl

/-- Fourier expansion of the noise operator (`Proposition \label{hehe1}`, `main.tex:595-605`):
$T_\rho f(x) = \sum_{u \in \mathbb{Z}_M} \rho^{\# u}\,\hat{f}(u)\,\chi_u(x)$. -/
theorem noiseOp_eq_fourier {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (f : Hypergrid m → ℂ) (x : Hypergrid m) :
    noiseOp ρ hρ0 hρ1 f x =
      ∑ u : Hypergrid m, (ρ : ℂ) ^ (freqWeight u) * fourierCoeffHypergrid f u *
        hypergridChar u x := by
  have hchar (u : Hypergrid m) :
      expectPMFC (noisePMF ρ hρ0 hρ1 x) (hypergridChar u) =
        (ρ : ℂ) ^ (freqWeight u) * hypergridChar u x := by
    rw [expectPMFC_def]
    simp_rw [toProbDist_noisePMF, noiseWeight, Complex.ofReal_prod, hypergridChar_def,
      ← Finset.prod_mul_distrib]
    rw [(Fintype.prod_sum fun i b ↦
      (noiseCoordWeight ρ (x i) b : ℂ) * ZMod.stdAddChar (u i * b)).symm]
    have hcoord (i : ι) :
        (∑ b : ZMod (m i), (noiseCoordWeight ρ (x i) b : ℂ) * ZMod.stdAddChar (u i * b)) =
          (if i ∈ freqSupport u then (ρ : ℂ) else 1) * ZMod.stdAddChar (u i * x i) := by
      have hmi : (m i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (m i))
      simp only [noiseCoordWeight, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub,
        Complex.ofReal_one, Complex.ofReal_inv, Complex.ofReal_natCast, add_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum, sum_stdAddChar_mul]
      have hite : (∑ b : ZMod (m i),
          ((if b = x i then ρ else 0 : ℝ) : ℂ) * ZMod.stdAddChar (u i * b)) =
            (ρ : ℂ) * ZMod.stdAddChar (u i * x i) := by
        rw [Finset.sum_eq_single (x i)]
        · simp
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (mem_univ (x i)) h
      rw [hite]
      by_cases hui : u i = 0
      · have hni : i ∉ freqSupport u := by simp [hui]
        simp only [hui, ↓reduceIte, zero_mul, AddChar.map_zero_eq_one, mul_one, hni]
        rw [mul_assoc, inv_mul_cancel₀ hmi, mul_one]
        ring
      · have hi : i ∈ freqSupport u := mem_freqSupport_iff.mpr hui
        simp [hui, hi]
    simp_rw [hcoord, Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    have hfilt : univ.filter (fun i ↦ i ∈ freqSupport u) = freqSupport u := by
      ext i; simp
    rw [hfilt, freqWeight_def]
  rw [noiseOp_def]
  conv_lhs =>
    arg 2; ext y
    rw [fourier_inversion_hypergrid f y]
  rw [expectPMFC_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [expectPMFC_const_mul, hchar]
  ring

lemma fourierCoeffHypergrid_noiseOp {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (f : Hypergrid m → ℂ) (u : Hypergrid m) :
    fourierCoeffHypergrid (noiseOp ρ hρ0 hρ1 f) u =
      (ρ : ℂ) ^ (freqWeight u) * fourierCoeffHypergrid f u := by
  have hfun : noiseOp ρ hρ0 hρ1 f =
      fun x ↦ ∑ v : Hypergrid m,
        ((ρ : ℂ) ^ (freqWeight v) * fourierCoeffHypergrid f v) * hypergridChar v x := by
    ext x
    exact noiseOp_eq_fourier ρ hρ0 hρ1 f x
  rw [hfun, fourierCoeffHypergrid_sum]
  simp_rw [fourierCoeffHypergrid_const_mul, fourierCoeffHypergrid_hypergridChar]
  rw [Finset.sum_eq_single u]
  · simp
  · intro v _ hvu; simp [hvu.symm]
  · intro hu; exact absurd (mem_univ u) hu

private noncomputable def coordNoiseOp {ι : Type*} [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (ρ : ℝ) (i : ι) (g : Hypergrid m → ℂ) (x : Hypergrid m) : ℂ :=
  (ρ : ℂ) * g x + ((1 - ρ : ℝ) : ℂ) * (m i : ℂ)⁻¹ * ∑ a : ZMod (m i), g (coordUpdate x i a)

private noncomputable def partialNoiseOp {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (ρ : ℝ) (S : Finset ι) (f : Hypergrid m → ℂ) (x : Hypergrid m) : ℂ :=
  ∑ u : Hypergrid m, (ρ : ℂ) ^ (S ∩ freqSupport u).card * fourierCoeffHypergrid f u *
    hypergridChar u x

private lemma partialNoiseOp_empty {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (ρ : ℝ) (f : Hypergrid m → ℂ) :
    partialNoiseOp ρ ∅ f = f := by
  ext x
  simpa [partialNoiseOp] using (fourier_inversion_hypergrid f x).symm

private lemma partialNoiseOp_univ {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (f : Hypergrid m → ℂ) :
    partialNoiseOp ρ univ f = noiseOp ρ hρ0 hρ1 f := by
  ext x
  simpa [partialNoiseOp, freqWeight_def] using (noiseOp_eq_fourier ρ hρ0 hρ1 f x).symm

private lemma partialNoiseOp_insert {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (ρ : ℝ) {i : ι} {S : Finset ι} (hi : i ∉ S) (f : Hypergrid m → ℂ) :
    partialNoiseOp ρ (insert i S) f = coordNoiseOp ρ i (partialNoiseOp ρ S f) := by
  ext x
  have hchar (u : Hypergrid m) :
      coordNoiseOp ρ i (hypergridChar u) x =
        (if i ∈ freqSupport u then (ρ : ℂ) else 1) * hypergridChar u x := by
    have hlap := coordLaplacian_hypergridChar i u x
    rw [coordLaplacian_def] at hlap
    have havg : (m i : ℂ)⁻¹ * ∑ a : ZMod (m i), hypergridChar u (coordUpdate x i a) =
        hypergridChar u x - (if u i ≠ 0 then hypergridChar u x else 0) := by
      rw [← hlap]; ring
    rw [coordNoiseOp, mul_assoc ((1 - ρ : ℝ) : ℂ), havg]
    by_cases hui : u i = 0
    · have hni : i ∉ freqSupport u := by simp [hui]
      simp only [hui, hni, ne_eq, not_true_eq_false, ↓reduceIte, sub_zero, one_mul]
      push_cast; ring
    · have hi : i ∈ freqSupport u := mem_freqSupport_iff.mpr hui
      simp only [hui, hi, ↓reduceIte, ne_eq, not_false_eq_true, sub_self, mul_zero, add_zero]
  dsimp only [partialNoiseOp, coordNoiseOp]
  rw [Finset.mul_sum]
  have hsum : ∑ a : ZMod (m i),
      ∑ u : Hypergrid m, (ρ : ℂ) ^ (S ∩ freqSupport u).card * fourierCoeffHypergrid f u *
        hypergridChar u (coordUpdate x i a) =
      ∑ u : Hypergrid m, ((ρ : ℂ) ^ (S ∩ freqSupport u).card * fourierCoeffHypergrid f u) *
        ∑ a : ZMod (m i), hypergridChar u (coordUpdate x i a) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hsum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hterm : (ρ : ℂ) * ((ρ : ℂ) ^ (S ∩ freqSupport u).card * fourierCoeffHypergrid f u *
      hypergridChar u x) +
      ((1 - ρ : ℝ) : ℂ) * (m i : ℂ)⁻¹ *
        (((ρ : ℂ) ^ (S ∩ freqSupport u).card * fourierCoeffHypergrid f u) *
          ∑ a : ZMod (m i), hypergridChar u (coordUpdate x i a)) =
      ((ρ : ℂ) ^ (S ∩ freqSupport u).card * fourierCoeffHypergrid f u) *
        coordNoiseOp ρ i (hypergridChar u) x := by
    dsimp only [coordNoiseOp]
    ring
  rw [hterm, hchar]
  by_cases hiu : i ∈ freqSupport u
  · have hins : insert i S ∩ freqSupport u = insert i (S ∩ freqSupport u) := by
      ext j; simp only [Finset.mem_inter, Finset.mem_insert]
      exact ⟨fun ⟨hj, hju⟩ ↦ hj.elim (fun h ↦ .inl h) (fun h ↦ .inr ⟨h, hju⟩),
        fun h ↦ h.elim (fun h ↦ ⟨.inl h, h ▸ hiu⟩) (fun ⟨hj, hju⟩ ↦ ⟨.inr hj, hju⟩)⟩
    have hni : i ∉ S ∩ freqSupport u := fun h ↦ hi (Finset.mem_of_mem_inter_left h)
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hiu h), hins, Finset.card_insert_of_notMem hni,
      pow_succ]
    ring
  · have hins : insert i S ∩ freqSupport u = S ∩ freqSupport u := by
      ext j; simp only [Finset.mem_inter, Finset.mem_insert]
      exact ⟨fun ⟨hj, hju⟩ ↦ ⟨hj.resolve_left (fun hjeq ↦ hiu (hjeq ▸ hju)), hju⟩,
        fun ⟨hj, hju⟩ ↦ ⟨Or.inr hj, hju⟩⟩
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hiu), hins]
    ring

/-- Coordinate-shift permutation $x \mapsto x^{(i) \to x_i + d}$ on `Hypergrid m`. -/
def coordShiftEquiv {ι : Type*} [DecidableEq ι] {m : ι → ℕ}
    (i : ι) (d : ZMod (m i)) : Hypergrid m ≃ Hypergrid m where
  toFun x := coordUpdate x i (x i + d)
  invFun x := coordUpdate x i (x i - d)
  left_inv x := by simp
  right_inv x := by simp

private lemma lpNormUniform_le_coordNoiseOp {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] {ρ s : ℝ} (hρ_half : 1 / 2 ≤ ρ) (hρ1 : ρ ≤ 1) (hs : 1 ≤ s)
    (i : ι) (g : Hypergrid m → ℂ) :
    (2 * ρ - 1) * lpNormUniform s g ≤ lpNormUniform s (coordNoiseOp ρ i g) := by
  have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs
  have hρ_pos : 0 < ρ := lt_of_lt_of_le (by norm_num) hρ_half
  have hmi : (m i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (m i))
  set h := coordNoiseOp ρ i g
  let avg : (Hypergrid m → ℂ) → Hypergrid m → ℂ :=
    fun k x ↦ (m i : ℂ)⁻¹ * ∑ a : ZMod (m i), k (coordUpdate x i a)
  have havg_eq (x : Hypergrid m) : avg h x = avg g x := by
    dsimp only [avg, h, coordNoiseOp]
    simp only [coordUpdate_idem, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, ZMod.card, nsmul_eq_mul]
    rw [mul_assoc ((1 - ρ : ℝ) : ℂ) (m i : ℂ)⁻¹, inv_mul_cancel_left₀ hmi]
    push_cast
    ring
  have hrec : (fun x ↦ (ρ : ℂ) * g x) = fun x ↦ h x + ((ρ - 1 : ℝ) : ℂ) * avg h x := by
    ext x
    rw [havg_eq x]
    dsimp only [h, coordNoiseOp, avg]
    push_cast
    ring
  have havg_shift : avg h =
      fun x ↦ ∑ d : ZMod (m i), (m i : ℂ)⁻¹ * h (coordShiftEquiv i d x) := by
    ext x
    dsimp only [avg, coordShiftEquiv, Equiv.coe_fn_mk]
    rw [← Finset.mul_sum]
    congr 1
    exact (Fintype.sum_equiv (Equiv.addLeft (x i)) _ _ fun d ↦ rfl).symm
  have havg_norm : lpNormUniform s (avg h) ≤ lpNormUniform s h := by
    rw [havg_shift]
    refine (lpNormUniform_sum_le hs univ _).trans ?_
    have hmi_pos : 0 < (m i : ℝ) := Nat.cast_pos.mpr (NeZero.pos (m i))
    have hterm (d : ZMod (m i)) :
        lpNormUniform s (fun x ↦ (m i : ℂ)⁻¹ * h (coordShiftEquiv i d x)) =
          (m i : ℝ)⁻¹ * lpNormUniform s h := by
      rw [lpNormUniform_const_mul hs0, lpNormUniform_equiv s (coordShiftEquiv i d) h, norm_inv,
        Complex.norm_natCast]
    simp_rw [hterm]
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hmi_pos.ne', one_mul]
  have hstep1 : ρ * lpNormUniform s g ≤ (2 - ρ) * lpNormUniform s h := by
    have hL : lpNormUniform s (fun x ↦ (ρ : ℂ) * g x) = ρ * lpNormUniform s g := by
      rw [lpNormUniform_const_mul hs0, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ_pos]
    rw [← hL, hrec]
    calc
      lpNormUniform s (fun x ↦ h x + ((ρ - 1 : ℝ) : ℂ) * avg h x)
        ≤ lpNormUniform s h + lpNormUniform s (fun x ↦ ((ρ - 1 : ℝ) : ℂ) * avg h x) :=
          lpNormUniform_add_le hs _ _
      _ = lpNormUniform s h + (1 - ρ) * lpNormUniform s (avg h) := by
          rw [lpNormUniform_const_mul hs0, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonpos (sub_nonpos.mpr hρ1), neg_sub]
      _ ≤ lpNormUniform s h + (1 - ρ) * lpNormUniform s h :=
          add_le_add_right (mul_le_mul_of_nonneg_left havg_norm (sub_nonneg.mpr hρ1)) _
      _ = (2 - ρ) * lpNormUniform s h := by ring
  have hquad : (2 * ρ - 1) * (2 - ρ) ≤ ρ := by
    have hsq : 0 ≤ 2 * (ρ - 1) ^ 2 := by positivity
    nlinarith
  have h2ρ_pos : 0 < 2 - ρ := by linarith
  have hmul : (2 - ρ) * ((2 * ρ - 1) * lpNormUniform s g) ≤ (2 - ρ) * lpNormUniform s h := by
    calc
      (2 - ρ) * ((2 * ρ - 1) * lpNormUniform s g)
        = ((2 * ρ - 1) * (2 - ρ)) * lpNormUniform s g := by ring
      _ ≤ ρ * lpNormUniform s g :=
          mul_le_mul_of_nonneg_right hquad (lpNormUniform_nonneg s g)
      _ ≤ (2 - ρ) * lpNormUniform s h := hstep1
  exact le_of_mul_le_mul_left hmul h2ρ_pos

/-- Reverse $L^s$ contraction of the hypergrid noise operator (`main.tex:698`):
for $\rho \in [1/2, 1]$ and $s \ge 1$, $(2\rho - 1)^{|\iota|} \|f\|_s \le \|T_\rho f\|_s$. -/
theorem lpNormUniform_le_noiseOp {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] {ρ s : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hρ_half : 1 / 2 ≤ ρ)
    (hs : 1 ≤ s) (f : Hypergrid m → ℂ) :
    (2 * ρ - 1) ^ (Fintype.card ι) * lpNormUniform s f ≤
      lpNormUniform s (noiseOp ρ hρ0 hρ1 f) := by
  have hind : ∀ S : Finset ι,
      (2 * ρ - 1) ^ S.card * lpNormUniform s f ≤ lpNormUniform s (partialNoiseOp ρ S f) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp [partialNoiseOp_empty]
    | insert i S hi ih =>
      rw [Finset.card_insert_of_notMem hi, pow_succ', mul_assoc, partialNoiseOp_insert ρ hi f]
      exact (mul_le_mul_of_nonneg_left ih (by linarith)).trans
        (lpNormUniform_le_coordNoiseOp hρ_half hρ1 hs i _)
  simpa [partialNoiseOp_univ ρ hρ0 hρ1 f] using hind univ

/-- Coordinate weight of the coupled interpolation distribution $N_{t, 1-t}(x, y)$. -/
def interpCoordWeight {L : ℕ} (t : ℝ) (a b c : ZMod L) : ℝ :=
  (if c = a then t else 0) + (if c = b then 1 - t else 0)

/-- Product probability weight of $N_{t, 1-t}(x, y)$ on `Hypergrid m` (`main.tex:607`). -/
def interpWeight {ι : Type*} [Fintype ι] {m : ι → ℕ}
    (t : ℝ) (x y z : Hypergrid m) : ℝ :=
  ∏ i : ι, interpCoordWeight t (x i) (y i) (z i)

lemma isProbDist_interpWeight {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (x y : Hypergrid m) :
    IsProbDist (interpWeight t x y) := by
  refine ⟨fun z ↦ Finset.prod_nonneg fun i _ ↦ ?_, ?_⟩
  · dsimp only [interpCoordWeight]
    have h1 : 0 ≤ if z i = x i then t else 0 := by split_ifs <;> linarith
    have h2 : 0 ≤ if z i = y i then 1 - t else 0 := by split_ifs <;> linarith
    linarith
  · have hprod : ∑ z : Hypergrid m, interpWeight t x y z =
        ∏ i : ι, ∑ c : ZMod (m i), interpCoordWeight t (x i) (y i) c := by
      simp only [interpWeight]
      exact (Fintype.prod_sum fun i c ↦ interpCoordWeight t (x i) (y i) c).symm
    rw [hprod]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    simp [interpCoordWeight, Finset.sum_add_distrib]

/-- Coupled interpolation distribution $N_{t, 1-t}(x, y)$ on `Hypergrid m` (`main.tex:607`). -/
noncomputable def interpPMF {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (x y : Hypergrid m) : PMF (Hypergrid m) :=
  (isProbDist_interpWeight ht0 ht1 x y).toPMF

lemma toProbDist_interpPMF {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (x y z : Hypergrid m) :
    (interpPMF t ht0 ht1 x y).toProbDist z = interpWeight t x y z :=
  (isProbDist_interpWeight ht0 ht1 x y).toReal_toPMF_apply z

/-- Coupled interpolation operator $g_{t, 1-t}(x, y) = \mathbb{E}_{z \sim N_{t, 1-t}(x, y)}[g(z)]$
(`main.tex:608-610`). -/
noncomputable def interpOp {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (g : Hypergrid m → ℂ) (x y : Hypergrid m) : ℂ :=
  expectPMFC (interpPMF t ht0 ht1 x y) g

lemma interpOp_def {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (g : Hypergrid m → ℂ) (x y : Hypergrid m) :
    interpOp t ht0 ht1 g x y = expectPMFC (interpPMF t ht0 ht1 x y) g := by rfl

/-- Fourier expansion of $g_{t, 1-t}(x, y)$ (`\label{hehe2}`, `main.tex:608-610`). -/
theorem interpOp_eq_fourier {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (g : Hypergrid m → ℂ) (x y : Hypergrid m) :
    interpOp t ht0 ht1 g x y =
      ∑ u : Hypergrid m, fourierCoeffHypergrid g u *
        ∏ i : ι, ((t : ℂ) * ZMod.stdAddChar (u i * x i) +
          ((1 - t : ℝ) : ℂ) * ZMod.stdAddChar (u i * y i)) := by
  have hchar (u : Hypergrid m) :
      expectPMFC (interpPMF t ht0 ht1 x y) (hypergridChar u) =
        ∏ i : ι, ((t : ℂ) * ZMod.stdAddChar (u i * x i) +
          ((1 - t : ℝ) : ℂ) * ZMod.stdAddChar (u i * y i)) := by
    rw [expectPMFC_def]
    simp_rw [toProbDist_interpPMF, interpWeight, Complex.ofReal_prod, hypergridChar_def,
      ← Finset.prod_mul_distrib]
    rw [(Fintype.prod_sum fun i c ↦
      (interpCoordWeight t (x i) (y i) c : ℂ) * ZMod.stdAddChar (u i * c)).symm]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [interpCoordWeight, Complex.ofReal_add, add_mul, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single (x i)]
      · simp
      · intro c _ hc; simp [hc]
      · intro h; exact absurd (mem_univ (x i)) h
    · rw [Finset.sum_eq_single (y i)]
      · simp
      · intro c _ hc; simp [hc]
      · intro h; exact absurd (mem_univ (y i)) h
  rw [interpOp_def]
  conv_lhs =>
    arg 2; ext z
    rw [fourier_inversion_hypergrid g z]
  rw [expectPMFC_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [expectPMFC_const_mul, hchar]

/-- Pointwise $L^\infty$ contraction of `interpOp`. -/
lemma norm_interpOp_le {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {g : Hypergrid m → ℂ} {B : ℝ}
    (hB : ∀ z, ‖g z‖ ≤ B) (x y : Hypergrid m) :
    ‖interpOp t ht0 ht1 g x y‖ ≤ B :=
  (norm_expectPMFC_le _ g).trans (expectPMF_le_of_le _ hB)

private lemma expectPMF_uniform_interpPMF {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (φ : Hypergrid m → ℝ) :
    expectPMF (uniformPMF (Hypergrid m × Hypergrid m))
        (fun p ↦ expectPMF (interpPMF t ht0 ht1 p.1 p.2) φ) =
      expectPMF (uniformPMF (Hypergrid m)) φ := by
  have hsum_pair (z : Hypergrid m) :
      ∑ p : Hypergrid m × Hypergrid m, interpWeight t p.1 p.2 z =
        (Fintype.card (Hypergrid m) : ℝ) := by
    let e : (∀ i : ι, ZMod (m i) × ZMod (m i)) ≃ Hypergrid m × Hypergrid m :=
      { toFun := fun r ↦ (fun i ↦ (r i).1, fun i ↦ (r i).2)
        invFun := fun p i ↦ (p.1 i, p.2 i)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl)]
    simp only [e, Equiv.coe_fn_mk, interpWeight]
    rw [(Fintype.prod_sum fun i (pair : ZMod (m i) × ZMod (m i)) ↦
      interpCoordWeight t pair.1 pair.2 (z i)).symm, card_hypergrid, Nat.cast_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [interpCoordWeight, Fintype.sum_prod_type, Finset.sum_add_distrib]
    have h1 : (∑ a : ZMod (m i), ∑ _b : ZMod (m i), if z i = a then t else 0) =
        (m i : ℝ) * t := by
      rw [Finset.sum_eq_single (z i)]
      · simp [ZMod.card]
      · intro a _ ha; simp [ha.symm]
      · intro h; exact absurd (mem_univ (z i)) h
    have h2 : (∑ _a : ZMod (m i), ∑ b : ZMod (m i), if z i = b then 1 - t else 0) =
        (m i : ℝ) * (1 - t) := by
      have hinner : (∑ b : ZMod (m i), if z i = b then 1 - t else 0) = 1 - t := by
        rw [Finset.sum_eq_single (z i)]
        · simp
        · intro b _ hb; simp [hb.symm]
        · intro h; exact absurd (mem_univ (z i)) h
      simp_rw [hinner]
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    linarith
  have hcard : (Fintype.card (Hypergrid m) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [expectPMF_def, toProbDist_uniformPMF, toProbDist_interpPMF, Fintype.card_prod,
    Nat.cast_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have hpull : (∑ p : Hypergrid m × Hypergrid m,
      ((Fintype.card (Hypergrid m) : ℝ) * (Fintype.card (Hypergrid m) : ℝ))⁻¹ *
        (interpWeight t p.1 p.2 z * φ z)) =
      ((Fintype.card (Hypergrid m) : ℝ) * (Fintype.card (Hypergrid m) : ℝ))⁻¹ *
        (∑ p : Hypergrid m × Hypergrid m, interpWeight t p.1 p.2 z) * φ z := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hpull, hsum_pair, mul_inv, mul_assoc ((Fintype.card (Hypergrid m) : ℝ)⁻¹),
    inv_mul_cancel₀ hcard, mul_one]

/-- Uniform $L^q$ contraction $\|g_{t, 1-t}\|_q \le \|g\|_q$ for $q \ge 1$ (`main.tex:763`). -/
theorem lpNormUniform_interpOp_le {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] {t q : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hq : 1 ≤ q)
    (g : Hypergrid m → ℂ) :
    lpNormUniform q (fun p : Hypergrid m × Hypergrid m ↦ interpOp t ht0 ht1 g p.1 p.2) ≤
      lpNormUniform q g := by
  have h1q : 0 ≤ 1 / q := by positivity
  rw [lpNormUniform_def, lpNormUniform_def]
  refine Real.rpow_le_rpow
    (expectPMF_nonneg _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) ?_ h1q
  refine (expectPMF_mono _ fun p ↦ rpow_norm_expectPMFC_le hq _ g).trans_eq ?_
  exact expectPMF_uniform_interpPMF ht0 ht1 (fun z ↦ ‖g z‖ ^ q)

/-- Fourier degree operator
$\Delta^\gamma f(x) = \sum_{u \in \mathbb{Z}_M} \hat{f}(u)\,(\# u)^\gamma\,\chi_u(x)$
(`eq. \label{hehe4}`, `main.tex:615`). -/
noncomputable def degreeOp {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (γ : ℝ) (f : Hypergrid m → ℂ) (x : Hypergrid m) : ℂ :=
  ∑ u : Hypergrid m, fourierCoeffHypergrid f u * (((freqWeight u : ℝ) ^ γ : ℝ) : ℂ) *
    hypergridChar u x

lemma degreeOp_def {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (γ : ℝ) (f : Hypergrid m → ℂ) (x : Hypergrid m) :
    degreeOp γ f x =
      ∑ u : Hypergrid m, fourierCoeffHypergrid f u * (((freqWeight u : ℝ) ^ γ : ℝ) : ℂ) *
        hypergridChar u x := by rfl

@[simp]
lemma degreeOp_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (f : Hypergrid m → ℂ) :
    degreeOp 0 f = f := by
  ext x
  rw [degreeOp_def]
  simp_rw [Real.rpow_zero, Complex.ofReal_one, mul_one]
  exact (fourier_inversion_hypergrid f x).symm

lemma fourierCoeffHypergrid_degreeOp {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (γ : ℝ) (f : Hypergrid m → ℂ) (u : Hypergrid m) :
    fourierCoeffHypergrid (degreeOp γ f) u =
      fourierCoeffHypergrid f u * (((freqWeight u : ℝ) ^ γ : ℝ) : ℂ) := by
  have hfun : degreeOp γ f =
      fun x ↦ ∑ v : Hypergrid m,
        (fourierCoeffHypergrid f v * (((freqWeight v : ℝ) ^ γ : ℝ) : ℂ)) * hypergridChar v x := by
    ext x
    exact degreeOp_def γ f x
  rw [hfun, fourierCoeffHypergrid_sum]
  simp_rw [fourierCoeffHypergrid_const_mul, fourierCoeffHypergrid_hypergridChar]
  rw [Finset.sum_eq_single u]
  · simp
  · intro v _ hvu; simp [hvu.symm]
  · intro hu; exact absurd (mem_univ u) hu

end NoiseAndDegreeOperators

end Papers.arxiv_2302_09013

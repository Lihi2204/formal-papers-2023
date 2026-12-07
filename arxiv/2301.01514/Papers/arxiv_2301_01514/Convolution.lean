module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Zheng, Emilie Chouzenoux, Laurent
   Duval, "PENDANTSS: PEnalized Norm-ratios Disentangling Additive Noise, Trend and Sparse
   Spikes", arXiv:2301.01514 (v2), https://arxiv.org/abs/2301.01514v2, DOI:
   https://doi.org/10.1109/LSP.2023.3251891. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.VariationalAnalysis.SemialgebraicKL
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# PENDANTSS Observation Model, Zero-Padded Convolution, Data Fidelity, and SNR Metrics

Formalization of the discrete additive-convolutive observation model, zero-padded 1D discrete
convolution, BEADS high-pass filter and trend estimator, quadratic data-fidelity functional
$\rho(\mathbf{s}, \boldsymbol{\pi})$, partial gradients $\nabla_1 \rho, \nabla_2 \rho$,
safeguarded Lipschitz constants $\Lambda_1(\boldsymbol{\pi}), \Lambda_2(\mathbf{s})$, polynomial
definability, and SNR/TSNR evaluation metrics from Paul Zheng, Emilie Chouzenoux, and Laurent
Duval, *PENDANTSS: PEnalized Norm-ratios Disentangling Additive Noise, Trend and Sparse Spikes*
(`arXiv:2301.01514v2`).

## Main declarations

* `Papers.arxiv_2301_01514.zeroPadSignal`, `Papers.arxiv_2301_01514.convZeroPad`,
  `Papers.arxiv_2301_01514.convSignalOp`, `Papers.arxiv_2301_01514.convKernelOp`,
  `Papers.arxiv_2301_01514.convSignalCLM`, `Papers.arxiv_2301_01514.convKernelCLM`,
  `Papers.arxiv_2301_01514.norm_convZeroPad_le`: zero-padded 1D discrete convolution on
  `EuclideanSpace ℝ (Fin N)` and `EuclideanSpace ℝ (Fin L)`, bilinearity, commutativity when
  `N = L`, unit-impulse identity, continuous linear operators, and $\ell^2$ norm bound.
* `Papers.arxiv_2301_01514.observedSignal`, `Papers.arxiv_2301_01514.beadsHighPass`,
  `Papers.arxiv_2301_01514.estimateTrend`, `Papers.arxiv_2301_01514.dataFidelity`,
  `Papers.arxiv_2301_01514.dataFidelity_beadsHighPass_eq`: observation model, BEADS high-pass
  filter $\mathbf{H} = \mathbf{Id}_N - \mathbf{L}$, trend estimator $\widehat{\mathbf{t}}$, and
  quadratic data-fidelity term $\rho(\mathbf{s}, \boldsymbol{\pi})$.
* `Papers.arxiv_2301_01514.grad1DataFidelity`, `Papers.arxiv_2301_01514.grad2DataFidelity`,
  `Papers.arxiv_2301_01514.hasGradientAt_dataFidelity_fst`,
  `Papers.arxiv_2301_01514.hasGradientAt_dataFidelity_snd`,
  `Papers.arxiv_2301_01514.hasFDerivAt_dataFidelity`,
  `Papers.arxiv_2301_01514.contDiff_dataFidelity`,
  `Papers.arxiv_2301_01514.lipConst1`, `Papers.arxiv_2301_01514.lipConst2`,
  `Papers.arxiv_2301_01514.lipschitzWith_grad1DataFidelity`,
  `Papers.arxiv_2301_01514.lipschitzWith_grad2DataFidelity`,
  `Papers.arxiv_2301_01514.dataFidelity_le_quadratic_fst`,
  `Papers.arxiv_2301_01514.dataFidelity_le_quadratic_snd`,
  `Papers.arxiv_2301_01514.exists_lipConst1_le_of_bdd`,
  `Papers.arxiv_2301_01514.exists_lipConst2_le_of_bdd`,
  `Papers.arxiv_2301_01514.exists_grad_lipschitzOn_of_bdd`: adjoint partial gradients,
  joint smoothness, safeguarded Lipschitz constants, descent majorants, and bounded-set bounds.
* `Papers.arxiv_2301_01514.dataFidelityPoly`, `Papers.arxiv_2301_01514.prodLpEquiv`,
  `Papers.arxiv_2301_01514.isSemialgebraicEReal_dataFidelity`,
  `Papers.arxiv_2301_01514.isSubdiffKLFun_dataFidelity`: multivariate polynomial
  representation of $\rho$ and its semialgebraic Kurdyka–Łojasiewicz property.
* `Papers.arxiv_2301_01514.snrDb`, `Papers.arxiv_2301_01514.restrictSupport`,
  `Papers.arxiv_2301_01514.signalSupport`, `Papers.arxiv_2301_01514.tsnrDb`,
  `Papers.arxiv_2301_01514.exists_nontrivial_convolution_and_snr_witness`: decibel SNR/TSNR
  metrics and benchmark witness.

## Source correspondence

From `main.tex` (`arXiv:2301.01514v2`) and
`supplementary_final.tex`:

* `main.tex`, Section I & Section IV-A, Eq. (1) (`main.tex:136–141`): `zeroPadSignal`,
  `convZeroPad`, `observedSignal`.
* `main.tex`, Section II-A, Eqs. (3)–(4) (`main.tex:186–199`): `beadsHighPass`, `estimateTrend`,
  `dataFidelity`, `dataFidelity_beadsHighPass_eq`, `dataFidelity_nonneg`.
* `main.tex`, Section III-A (`main.tex:246`) & `supplementary_final.tex`, Lemma 1
  (`supplementary_final.tex:131–143`): `grad1DataFidelity`, `grad2DataFidelity`, `lipConst1`,
  `lipConst2`, `hasGradientAt_dataFidelity_fst`, `hasGradientAt_dataFidelity_snd`,
  `lipschitzWith_grad1DataFidelity`, `lipschitzWith_grad2DataFidelity`,
  `dataFidelity_le_quadratic_fst`, `dataFidelity_le_quadratic_snd`,
  `exists_lipConst1_le_of_bdd`, `exists_lipConst2_le_of_bdd`.
* `main.tex`, Section IV-C (`main.tex:397–399`): `snrDb`, `restrictSupport`, `signalSupport`,
  `tsnrDb`.

## Formalization Notes

* Positive lower safeguard $\Lambda_{\min} > 0$ in `lipConst1` and `lipConst2` (see
  `README.md#formalization-notes`).
-/

public section

noncomputable section

open Filter Set Topology MvPolynomial
open scoped NNReal RealInnerProductSpace

namespace Papers.arxiv_2301_01514

/-! ### Zero-Padded 1D Discrete Convolution -/

section ZeroPaddedConvolution

/-- Zero-padded extension of a finite 1D signal `s : EuclideanSpace ℝ (Fin N)` to `ℤ`,
returning `s m` when `0 ≤ m < N` and `0` otherwise. -/
def zeroPadSignal {N : ℕ} (s : EuclideanSpace ℝ (Fin N)) (m : ℤ) : ℝ :=
  if h : 0 ≤ m ∧ m < (N : ℤ) then s ⟨m.toNat, by omega⟩ else 0

theorem zeroPadSignal_def {N : ℕ} (s : EuclideanSpace ℝ (Fin N)) (m : ℤ) :
    zeroPadSignal s m = if h : 0 ≤ m ∧ m < (N : ℤ) then s ⟨m.toNat, by omega⟩ else 0 := by rfl

@[simp, grind =]
theorem zeroPadSignal_of_mem {N : ℕ} (s : EuclideanSpace ℝ (Fin N)) {m : ℤ}
    (hm0 : 0 ≤ m) (hmN : m < (N : ℤ)) : zeroPadSignal s m = s ⟨m.toNat, by omega⟩ :=
  dite_eq_left ⟨hm0, hmN⟩

@[simp, grind =]
theorem zeroPadSignal_of_lt_zero {N : ℕ} (s : EuclideanSpace ℝ (Fin N)) {m : ℤ} (hm : m < 0) :
    zeroPadSignal s m = 0 := dite_eq_right (by omega)

@[simp, grind =]
theorem zeroPadSignal_of_ge {N : ℕ} (s : EuclideanSpace ℝ (Fin N)) {m : ℤ} (hm : (N : ℤ) ≤ m) :
    zeroPadSignal s m = 0 := dite_eq_right (by omega)

@[grind =]
theorem zeroPadSignal_natCast {N : ℕ} (s : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    zeroPadSignal s (i : ℤ) = s i := by
  rw [zeroPadSignal_of_mem s (Nat.cast_nonneg i.1) (Nat.cast_lt.2 i.2)]
  exact congrArg s.ofLp (Fin.ext (by simp))

@[simp, grind =]
theorem zeroPadSignal_zero {N : ℕ} (m : ℤ) :
    zeroPadSignal (0 : EuclideanSpace ℝ (Fin N)) m = 0 := by
  rw [zeroPadSignal_def]; split_ifs <;> rfl

/-- Pointwise additivity of `zeroPadSignal`. -/
theorem zeroPadSignal_add {N : ℕ} (s₁ s₂ : EuclideanSpace ℝ (Fin N)) (m : ℤ) :
    zeroPadSignal (s₁ + s₂) m = zeroPadSignal s₁ m + zeroPadSignal s₂ m := by
  rw [zeroPadSignal_def, zeroPadSignal_def, zeroPadSignal_def]; split_ifs <;> simp

/-- Pointwise subtraction of `zeroPadSignal`. -/
theorem zeroPadSignal_sub {N : ℕ} (s₁ s₂ : EuclideanSpace ℝ (Fin N)) (m : ℤ) :
    zeroPadSignal (s₁ - s₂) m = zeroPadSignal s₁ m - zeroPadSignal s₂ m := by
  rw [zeroPadSignal_def, zeroPadSignal_def, zeroPadSignal_def]; split_ifs <;> simp

/-- Pointwise negation of `zeroPadSignal`. -/
theorem zeroPadSignal_neg {N : ℕ} (s : EuclideanSpace ℝ (Fin N)) (m : ℤ) :
    zeroPadSignal (-s) m = -zeroPadSignal s m := by
  rw [zeroPadSignal_def, zeroPadSignal_def]; split_ifs <;> simp

/-- Pointwise scalar multiplication of `zeroPadSignal`. -/
theorem zeroPadSignal_smul {N : ℕ} (c : ℝ) (s : EuclideanSpace ℝ (Fin N)) (m : ℤ) :
    zeroPadSignal (c • s) m = c * zeroPadSignal s m := by
  rw [zeroPadSignal_def, zeroPadSignal_def]; split_ifs <;> simp

/-- Zero-padded 1D discrete convolution `π * s` of a kernel `π : EuclideanSpace ℝ (Fin L)` with
a signal `s : EuclideanSpace ℝ (Fin N)`, returning a signal in `EuclideanSpace ℝ (Fin N)` whose
`n`-th entry is `∑ l : Fin L, π l * zeroPadSignal s ((n : ℤ) - (l : ℤ))`. -/
def convZeroPad {N L : ℕ} (π : EuclideanSpace ℝ (Fin L)) (s : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun n : Fin N ↦ ∑ l : Fin L, π l * zeroPadSignal s ((n : ℤ) - (l : ℤ))

theorem convZeroPad_def {N L : ℕ} (π : EuclideanSpace ℝ (Fin L)) (s : EuclideanSpace ℝ (Fin N)) :
    convZeroPad π s =
      WithLp.toLp 2 fun n : Fin N ↦ ∑ l : Fin L, π l * zeroPadSignal s ((n : ℤ) - (l : ℤ)) := by
  rfl

@[simp, grind =]
theorem convZeroPad_apply {N L : ℕ} (π : EuclideanSpace ℝ (Fin L))
    (s : EuclideanSpace ℝ (Fin N)) (n : Fin N) :
    convZeroPad π s n = ∑ l : Fin L, π l * zeroPadSignal s ((n : ℤ) - (l : ℤ)) := by rfl

/-- Coordinate expression of `convZeroPad` using `ℕ`-indexed causal bounds `l.1 ≤ n.1`. -/
theorem convZeroPad_apply_eq_sum_ite {N L : ℕ} (π : EuclideanSpace ℝ (Fin L))
    (s : EuclideanSpace ℝ (Fin N)) (n : Fin N) :
    convZeroPad π s n =
      ∑ l : Fin L, if h : l.1 ≤ n.1 then π l * s ⟨n.1 - l.1, by omega⟩ else 0 := by
  rw [convZeroPad_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  split_ifs with h
  · rw [zeroPadSignal_of_mem s (by omega) (by omega)]
    exact congrArg (π l * s.ofLp ·) (Fin.ext (by simp))
  · rw [zeroPadSignal_of_lt_zero s (by omega), mul_zero]

/-- Left additivity of `convZeroPad` in the kernel argument. -/
theorem convZeroPad_add_left {N L : ℕ} (π₁ π₂ : EuclideanSpace ℝ (Fin L))
    (s : EuclideanSpace ℝ (Fin N)) :
    convZeroPad (π₁ + π₂) s = convZeroPad π₁ s + convZeroPad π₂ s := by
  ext n; simp [convZeroPad_apply, add_mul, Finset.sum_add_distrib]

/-- Right additivity of `convZeroPad` in the signal argument. -/
theorem convZeroPad_add_right {N L : ℕ} (π : EuclideanSpace ℝ (Fin L))
    (s₁ s₂ : EuclideanSpace ℝ (Fin N)) :
    convZeroPad π (s₁ + s₂) = convZeroPad π s₁ + convZeroPad π s₂ := by
  ext n; simp [convZeroPad_apply, zeroPadSignal_add, mul_add, Finset.sum_add_distrib]

/-- Left subtraction of `convZeroPad` in the kernel argument. -/
theorem convZeroPad_sub_left {N L : ℕ} (π₁ π₂ : EuclideanSpace ℝ (Fin L))
    (s : EuclideanSpace ℝ (Fin N)) :
    convZeroPad (π₁ - π₂) s = convZeroPad π₁ s - convZeroPad π₂ s := by
  ext n; simp [convZeroPad_apply, sub_mul, Finset.sum_sub_distrib]

/-- Right subtraction of `convZeroPad` in the signal argument. -/
theorem convZeroPad_sub_right {N L : ℕ} (π : EuclideanSpace ℝ (Fin L))
    (s₁ s₂ : EuclideanSpace ℝ (Fin N)) :
    convZeroPad π (s₁ - s₂) = convZeroPad π s₁ - convZeroPad π s₂ := by
  ext n; simp [convZeroPad_apply, zeroPadSignal_sub, mul_sub, Finset.sum_sub_distrib]

/-- Left negation of `convZeroPad` in the kernel argument. -/
theorem convZeroPad_neg_left {N L : ℕ} (π : EuclideanSpace ℝ (Fin L))
    (s : EuclideanSpace ℝ (Fin N)) : convZeroPad (-π) s = -convZeroPad π s := by
  ext n; simp [convZeroPad_apply, Finset.sum_neg_distrib]

/-- Right negation of `convZeroPad` in the signal argument. -/
theorem convZeroPad_neg_right {N L : ℕ} (π : EuclideanSpace ℝ (Fin L))
    (s : EuclideanSpace ℝ (Fin N)) : convZeroPad π (-s) = -convZeroPad π s := by
  ext n; simp [convZeroPad_apply, zeroPadSignal_neg, Finset.sum_neg_distrib]

/-- Left scalar multiplication of `convZeroPad` in the kernel argument. -/
theorem convZeroPad_smul_left {N L : ℕ} (c : ℝ) (π : EuclideanSpace ℝ (Fin L))
    (s : EuclideanSpace ℝ (Fin N)) : convZeroPad (c • π) s = c • convZeroPad π s := by
  ext n; simp [convZeroPad_apply, mul_assoc, Finset.mul_sum]

/-- Right scalar multiplication of `convZeroPad` in the signal argument. -/
theorem convZeroPad_smul_right {N L : ℕ} (c : ℝ) (π : EuclideanSpace ℝ (Fin L))
    (s : EuclideanSpace ℝ (Fin N)) : convZeroPad π (c • s) = c • convZeroPad π s := by
  ext n
  simp only [convZeroPad_apply, PiLp.smul_apply, smul_eq_mul, zeroPadSignal_smul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by ring

@[simp, grind =]
theorem convZeroPad_zero_left {N L : ℕ} (s : EuclideanSpace ℝ (Fin N)) :
    convZeroPad (0 : EuclideanSpace ℝ (Fin L)) s = 0 := by ext n; simp [convZeroPad_apply]

@[simp, grind =]
theorem convZeroPad_zero_right {N L : ℕ} (π : EuclideanSpace ℝ (Fin L)) :
    convZeroPad π (0 : EuclideanSpace ℝ (Fin N)) = 0 := by ext n; simp [convZeroPad_apply]

private lemma sum_dite_eq_filter {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P]
    (f : (a : α) → P a → ℝ) :
    (∑ a : α, if h : P a then f a h else 0) =
      ∑ a ∈ (Finset.univ.filter P).attach, f a.1 (Finset.mem_filter.1 a.2).2 := by
  rw [← Finset.sum_subset (Finset.filter_subset P Finset.univ)]
  · rw [← Finset.sum_attach (Finset.univ.filter P) (fun a ↦ if h : P a then f a h else 0)]
    exact Finset.sum_congr rfl fun ⟨a, ha⟩ _ ↦ dite_eq_left (Finset.mem_filter.1 ha).2
  · exact fun a _ ha ↦ dite_eq_right fun h ↦ ha (Finset.mem_filter.2 ⟨Finset.mem_univ a, h⟩)

/-- Commutativity of equal-length zero-padded discrete convolution (`N = L`). -/
theorem convZeroPad_comm {N : ℕ} (π s : EuclideanSpace ℝ (Fin N)) :
    convZeroPad π s = convZeroPad s π := by
  ext n
  rw [convZeroPad_apply_eq_sum_ite, convZeroPad_apply_eq_sum_ite,
    sum_dite_eq_filter (fun l : Fin N ↦ l.1 ≤ n.1)
      (fun l _ ↦ π.ofLp l * s.ofLp ⟨n.1 - l.1, by omega⟩),
    sum_dite_eq_filter (fun l : Fin N ↦ l.1 ≤ n.1)
      (fun l _ ↦ s.ofLp l * π.ofLp ⟨n.1 - l.1, by omega⟩)]
  refine Finset.sum_bij
    (fun l _ ↦ ⟨⟨n.1 - l.1.1, by omega⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, by
        have := (Finset.mem_filter.1 l.2).2; simp only; omega⟩⟩)
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro l₁ _ l₂ _ heq
    have h1 := (Finset.mem_filter.1 l₁.2).2
    have h2 := (Finset.mem_filter.1 l₂.2).2
    have hval : n.1 - l₁.1.1 = n.1 - l₂.1.1 := Fin.mk.inj (Subtype.ext_iff.1 heq)
    exact Subtype.ext (Fin.ext (by omega))
  · intro m _
    have hm := (Finset.mem_filter.1 m.2).2
    refine ⟨⟨⟨n.1 - m.1.1, by omega⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp only; omega⟩⟩,
      Finset.mem_univ _, Subtype.ext (Fin.ext (by simp only; omega))⟩
  · intro l _
    have hl := (Finset.mem_filter.1 l.2).2
    have hidx : (⟨n.1 - (n.1 - l.1.1), by omega⟩ : Fin N) = l.1 := Fin.ext (by simp only; omega)
    dsimp only; rw [hidx, mul_comm]

/-- Convolution with the unit impulse `EuclideanSpace.single ⟨0, hL⟩ 1` is the identity on
signals. -/
theorem convZeroPad_single_zero {N L : ℕ} (hL : 0 < L) (s : EuclideanSpace ℝ (Fin N)) :
    convZeroPad (EuclideanSpace.single ⟨0, hL⟩ (1 : ℝ)) s = s := by
  ext n
  rw [convZeroPad_apply, Finset.sum_eq_single ⟨0, hL⟩]
  · simp
  · intro l _ hl; simp [hl]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private def shiftZeroPad {N L : ℕ} (l : Fin L) (s : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun n : Fin N ↦ zeroPadSignal s ((n : ℤ) - (l : ℤ))

private lemma convZeroPad_eq_sum_shiftZeroPad {N L : ℕ} (π : EuclideanSpace ℝ (Fin L))
    (s : EuclideanSpace ℝ (Fin N)) : convZeroPad π s = ∑ l : Fin L, π l • shiftZeroPad l s := by
  ext n; simp [convZeroPad_apply, shiftZeroPad, Finset.sum_apply]

private lemma norm_shiftZeroPad_le {N L : ℕ} (l : Fin L) (s : EuclideanSpace ℝ (Fin N)) :
    ‖shiftZeroPad l s‖ ≤ ‖s‖ := by
  have hsq : ‖shiftZeroPad l s‖ ^ 2 ≤ ‖s‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hterm : ∀ n : Fin N,
        ‖shiftZeroPad l s n‖ ^ 2 =
          if h : l.1 ≤ n.1 then ‖s ⟨n.1 - l.1, by omega⟩‖ ^ 2 else 0 := fun n ↦ by
      dsimp only [shiftZeroPad]
      split_ifs with h
      · rw [zeroPadSignal_of_mem s (by omega) (by omega)]
        exact congrArg (fun idx : Fin N ↦ ‖s.ofLp idx‖ ^ 2) (Fin.ext (by simp))
      · rw [zeroPadSignal_of_lt_zero s (by omega)]; simp
    simp_rw [hterm]
    rw [sum_dite_eq_filter (fun n : Fin N ↦ l.1 ≤ n.1) (fun n _ ↦ ‖s ⟨n.1 - l.1, by omega⟩‖ ^ 2)]
    have hbij :
        (∑ n ∈ (Finset.univ.filter (fun n : Fin N ↦ l.1 ≤ n.1)).attach,
          ‖s.ofLp ⟨n.1.1 - l.1, by omega⟩‖ ^ 2) =
        ∑ m ∈ Finset.univ.filter (fun m : Fin N ↦ m.1 + l.1 < N), ‖s.ofLp m‖ ^ 2 := by
      refine Finset.sum_bij (fun n _ ↦ (⟨n.1.1 - l.1, by omega⟩ : Fin N))
        (fun n _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, by
          have := (Finset.mem_filter.1 n.2).2; simp only; omega⟩) ?_ ?_ (fun _ _ ↦ rfl)
      · intro n₁ _ n₂ _ heq
        have h1 := (Finset.mem_filter.1 n₁.2).2
        have h2 := (Finset.mem_filter.1 n₂.2).2
        have hval : n₁.1.1 - l.1 = n₂.1.1 - l.1 := Fin.mk.inj heq
        exact Subtype.ext (Fin.ext (by omega))
      · intro m hm
        have hm' := (Finset.mem_filter.1 hm).2
        refine ⟨⟨⟨m.1 + l.1, by omega⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp only; omega⟩⟩,
          Finset.mem_univ _, Fin.ext (by simp only; omega)⟩
    rw [hbij]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ Finset.univ)
      (fun _ _ _ ↦ sq_nonneg _)
  exact le_of_sq_le_sq hsq (norm_nonneg s)

private lemma sum_abs_le_sqrt_mul_norm {L : ℕ} (π : EuclideanSpace ℝ (Fin L)) :
    (∑ l : Fin L, |π l|) ≤ Real.sqrt L * ‖π‖ := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin L))
    (fun l ↦ |π l|) (fun _ ↦ (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, sq_abs] at hcs
  have hnorm : ∑ l : Fin L, π l ^ 2 = ‖π‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  rw [hnorm] at hcs
  have hsq : (∑ l : Fin L, |π l|) ^ 2 ≤ (Real.sqrt L * ‖π‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg L)]; linarith
  exact le_of_sq_le_sq hsq (by positivity)

/-- Euclidean norm bound `‖convZeroPad π s‖ ≤ √L * ‖π‖ * ‖s‖` for zero-padded 1D discrete
convolution. -/
theorem norm_convZeroPad_le {N L : ℕ} (π : EuclideanSpace ℝ (Fin L))
    (s : EuclideanSpace ℝ (Fin N)) : ‖convZeroPad π s‖ ≤ Real.sqrt L * ‖π‖ * ‖s‖ := by
  rw [convZeroPad_eq_sum_shiftZeroPad]
  calc ‖∑ l : Fin L, π l • shiftZeroPad l s‖
      ≤ ∑ l : Fin L, ‖π l • shiftZeroPad l s‖ := norm_sum_le _ _
    _ = ∑ l : Fin L, |π l| * ‖shiftZeroPad l s‖ :=
        Finset.sum_congr rfl fun l _ ↦ by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ l : Fin L, |π l| * ‖s‖ :=
        Finset.sum_le_sum fun l _ ↦
          mul_le_mul_of_nonneg_left (norm_shiftZeroPad_le l s) (abs_nonneg _)
    _ = (∑ l : Fin L, |π l|) * ‖s‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ (Real.sqrt L * ‖π‖) * ‖s‖ :=
        mul_le_mul_of_nonneg_right (sum_abs_le_sqrt_mul_norm π) (norm_nonneg s)
    _ = Real.sqrt L * ‖π‖ * ‖s‖ := by ring

/-- For a fixed kernel `π : EuclideanSpace ℝ (Fin L)`, the continuous linear convolution operator
`s ↦ convZeroPad π s` on `EuclideanSpace ℝ (Fin N)`. -/
def convSignalOp {N L : ℕ} (π : EuclideanSpace ℝ (Fin L)) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  LinearMap.mkContinuous
    { toFun := convZeroPad π, map_add' := convZeroPad_add_right π,
      map_smul' := fun c s ↦ by simpa using convZeroPad_smul_right c π s }
    (Real.sqrt L * ‖π‖) (fun s ↦ by simpa [mul_assoc] using norm_convZeroPad_le π s)

@[simp, grind =]
theorem convSignalOp_apply {N L : ℕ} (π : EuclideanSpace ℝ (Fin L))
    (s : EuclideanSpace ℝ (Fin N)) : convSignalOp π s = convZeroPad π s := by rfl

/-- Operator norm bound `‖convSignalOp π‖ ≤ √L * ‖π‖`. -/
theorem norm_convSignalOp_le {N L : ℕ} (π : EuclideanSpace ℝ (Fin L)) :
    ‖convSignalOp (N := N) π‖ ≤ Real.sqrt L * ‖π‖ :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- Additivity of `convSignalOp` in the kernel argument. -/
theorem convSignalOp_add {N L : ℕ} (π₁ π₂ : EuclideanSpace ℝ (Fin L)) :
    convSignalOp (N := N) (π₁ + π₂) = convSignalOp π₁ + convSignalOp π₂ :=
  ContinuousLinearMap.ext fun s ↦ convZeroPad_add_left π₁ π₂ s

/-- Subtraction of `convSignalOp` in the kernel argument. -/
theorem convSignalOp_sub {N L : ℕ} (π₁ π₂ : EuclideanSpace ℝ (Fin L)) :
    convSignalOp (N := N) (π₁ - π₂) = convSignalOp π₁ - convSignalOp π₂ :=
  ContinuousLinearMap.ext fun s ↦ convZeroPad_sub_left π₁ π₂ s

/-- Negation of `convSignalOp` in the kernel argument. -/
theorem convSignalOp_neg {N L : ℕ} (π : EuclideanSpace ℝ (Fin L)) :
    convSignalOp (N := N) (-π) = -convSignalOp π :=
  ContinuousLinearMap.ext fun s ↦ convZeroPad_neg_left π s

/-- Scalar multiplication of `convSignalOp` in the kernel argument. -/
theorem convSignalOp_smul {N L : ℕ} (c : ℝ) (π : EuclideanSpace ℝ (Fin L)) :
    convSignalOp (N := N) (c • π) = c • convSignalOp π :=
  ContinuousLinearMap.ext fun s ↦ convZeroPad_smul_left c π s

@[simp, grind =]
theorem convSignalOp_zero {N L : ℕ} :
    convSignalOp (N := N) (0 : EuclideanSpace ℝ (Fin L)) = 0 :=
  ContinuousLinearMap.ext fun s ↦ convZeroPad_zero_left s

/-- The continuous linear map `π ↦ convSignalOp π`. -/
def convSignalCLM (N L : ℕ) :
    EuclideanSpace ℝ (Fin L) →L[ℝ]
      (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) :=
  LinearMap.mkContinuous
    { toFun := convSignalOp, map_add' := convSignalOp_add,
      map_smul' := fun c π ↦ by simpa using convSignalOp_smul c π }
    (Real.sqrt L) (fun π ↦ norm_convSignalOp_le π)

@[simp, grind =]
theorem convSignalCLM_apply {N L : ℕ} (π : EuclideanSpace ℝ (Fin L)) :
    convSignalCLM N L π = convSignalOp π := by rfl

/-- Continuity of `π ↦ convSignalOp π` in operator norm. -/
theorem continuous_convSignalOp {N L : ℕ} :
    Continuous (convSignalOp (N := N) (L := L)) := (convSignalCLM N L).continuous

/-- For a fixed signal `s : EuclideanSpace ℝ (Fin N)`, the continuous linear convolution operator
`π ↦ convZeroPad π s` from `EuclideanSpace ℝ (Fin L)` to `EuclideanSpace ℝ (Fin N)`. -/
def convKernelOp {N L : ℕ} (s : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin L) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  LinearMap.mkContinuous
    { toFun := fun π ↦ convZeroPad π s,
      map_add' := fun π₁ π₂ ↦ convZeroPad_add_left π₁ π₂ s,
      map_smul' := fun c π ↦ by simpa using convZeroPad_smul_left c π s }
    (Real.sqrt L * ‖s‖)
    (fun π ↦ (norm_convZeroPad_le π s).trans_eq (by ring))

@[simp, grind =]
theorem convKernelOp_apply {N L : ℕ} (s : EuclideanSpace ℝ (Fin N))
    (π : EuclideanSpace ℝ (Fin L)) : convKernelOp s π = convZeroPad π s := by rfl

/-- Operator norm bound `‖convKernelOp s‖ ≤ √L * ‖s‖`. -/
theorem norm_convKernelOp_le {N L : ℕ} (s : EuclideanSpace ℝ (Fin N)) :
    ‖convKernelOp (L := L) s‖ ≤ Real.sqrt L * ‖s‖ :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- Additivity of `convKernelOp` in the signal argument. -/
theorem convKernelOp_add {N L : ℕ} (s₁ s₂ : EuclideanSpace ℝ (Fin N)) :
    convKernelOp (L := L) (s₁ + s₂) = convKernelOp s₁ + convKernelOp s₂ :=
  ContinuousLinearMap.ext fun π ↦ convZeroPad_add_right π s₁ s₂

/-- Subtraction of `convKernelOp` in the signal argument. -/
theorem convKernelOp_sub {N L : ℕ} (s₁ s₂ : EuclideanSpace ℝ (Fin N)) :
    convKernelOp (L := L) (s₁ - s₂) = convKernelOp s₁ - convKernelOp s₂ :=
  ContinuousLinearMap.ext fun π ↦ convZeroPad_sub_right π s₁ s₂

/-- Negation of `convKernelOp` in the signal argument. -/
theorem convKernelOp_neg {N L : ℕ} (s : EuclideanSpace ℝ (Fin N)) :
    convKernelOp (L := L) (-s) = -convKernelOp s :=
  ContinuousLinearMap.ext fun π ↦ convZeroPad_neg_right π s

/-- Scalar multiplication of `convKernelOp` in the signal argument. -/
theorem convKernelOp_smul {N L : ℕ} (c : ℝ) (s : EuclideanSpace ℝ (Fin N)) :
    convKernelOp (L := L) (c • s) = c • convKernelOp s :=
  ContinuousLinearMap.ext fun π ↦ convZeroPad_smul_right c π s

@[simp, grind =]
theorem convKernelOp_zero {N L : ℕ} :
    convKernelOp (L := L) (0 : EuclideanSpace ℝ (Fin N)) = 0 :=
  ContinuousLinearMap.ext fun π ↦ convZeroPad_zero_right π

/-- The continuous bilinear map `(s, π) ↦ convZeroPad π s` viewed as a continuous linear map
into bounded operators. -/
def convKernelCLM (N L : ℕ) :
    EuclideanSpace ℝ (Fin N) →L[ℝ]
      (EuclideanSpace ℝ (Fin L) →L[ℝ] EuclideanSpace ℝ (Fin N)) :=
  LinearMap.mkContinuous
    { toFun := convKernelOp, map_add' := convKernelOp_add,
      map_smul' := fun c s ↦ by simpa using convKernelOp_smul c s }
    (Real.sqrt L) (fun s ↦ norm_convKernelOp_le s)

@[simp, grind =]
theorem convKernelCLM_apply {N L : ℕ} (s : EuclideanSpace ℝ (Fin N)) :
    convKernelCLM N L s = convKernelOp s := by rfl

/-- Continuity of `s ↦ convKernelOp s` in operator norm. -/
theorem continuous_convKernelOp {N L : ℕ} :
    Continuous (convKernelOp (N := N) (L := L)) := (convKernelCLM N L).continuous

/-- Joint `C^∞` smoothness of `(s, π) ↦ convZeroPad π s` on the product space. -/
theorem contDiff_convZeroPad {N L : ℕ} (n : WithTop ℕ∞) :
    ContDiff ℝ n
      (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin L) ↦ convZeroPad p.2 p.1) :=
  (convKernelCLM N L).isBoundedBilinearMap.contDiff

end ZeroPaddedConvolution

/-! ### Observation Model, BEADS High-Pass Filter, and Data Fidelity -/

section ObservationAndDataFidelity

/-- Discrete additive-convolutive observation model `y = piBar * sBar + tBar + n`
(with zero-padded convolution). -/
def observedSignal {N L : ℕ} (sBar tBar n : EuclideanSpace ℝ (Fin N))
    (piBar : EuclideanSpace ℝ (Fin L)) : EuclideanSpace ℝ (Fin N) :=
  convZeroPad piBar sBar + tBar + n

theorem observedSignal_def {N L : ℕ} (sBar tBar n : EuclideanSpace ℝ (Fin N))
    (piBar : EuclideanSpace ℝ (Fin L)) :
    observedSignal sBar tBar n piBar = convZeroPad piBar sBar + tBar + n := by rfl

/-- BEADS high-pass filter `H = Id_N - L_op` associated with a low-pass filter `L_op`. -/
def beadsHighPass {N : ℕ} (L_op : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) - L_op

theorem beadsHighPass_def {N : ℕ} (L_op : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) :
    beadsHighPass L_op = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) - L_op := by rfl

@[simp, grind =]
theorem beadsHighPass_apply {N : ℕ} (L_op : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) : beadsHighPass L_op x = x - L_op x := by rfl

/-- Complementary decomposition `beadsHighPass L_op x + L_op x = x`. -/
theorem beadsHighPass_add_lowPass {N : ℕ}
    (L_op : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) : beadsHighPass L_op x + L_op x = x := by
  simp [beadsHighPass_apply]

/-- BEADS low-pass trend estimator `tHat = L_op (y - piHat * sHat)`. -/
def estimateTrend {N L : ℕ} (L_op : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (y : EuclideanSpace ℝ (Fin N)) (piHat : EuclideanSpace ℝ (Fin L))
    (sHat : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  L_op (y - convZeroPad piHat sHat)

theorem estimateTrend_def {N L : ℕ} (L_op : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (y : EuclideanSpace ℝ (Fin N)) (piHat : EuclideanSpace ℝ (Fin L))
    (sHat : EuclideanSpace ℝ (Fin N)) :
    estimateTrend L_op y piHat sHat = L_op (y - convZeroPad piHat sHat) := by rfl

/-- Residual identity `y - piHat * sHat - estimateTrend L_op y piHat sHat = H (y - piHat * sHat)`
for `H = beadsHighPass L_op`. -/
theorem sub_estimateTrend_eq_beadsHighPass {N L : ℕ}
    (L_op : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (y sHat : EuclideanSpace ℝ (Fin N)) (piHat : EuclideanSpace ℝ (Fin L)) :
    y - convZeroPad piHat sHat - estimateTrend L_op y piHat sHat =
      beadsHighPass L_op (y - convZeroPad piHat sHat) := by
  rw [estimateTrend_def, beadsHighPass_apply]

/-- High-pass filtered least-squares data-fidelity term
`ρ(s, π) = (1 / 2) * ‖H (y - convZeroPad π s)‖ ^ 2`. -/
def dataFidelity {N L : ℕ} (H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (y s : EuclideanSpace ℝ (Fin N)) (π : EuclideanSpace ℝ (Fin L)) : ℝ :=
  (1 / 2 : ℝ) * ‖H (y - convZeroPad π s)‖ ^ 2

theorem dataFidelity_def {N L : ℕ} (H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (y s : EuclideanSpace ℝ (Fin N)) (π : EuclideanSpace ℝ (Fin L)) :
    dataFidelity H y s π = (1 / 2 : ℝ) * ‖H (y - convZeroPad π s)‖ ^ 2 := by rfl

/-- Nonnegativity of `dataFidelity`. -/
theorem dataFidelity_nonneg {N L : ℕ} (H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (y s : EuclideanSpace ℝ (Fin N)) (π : EuclideanSpace ℝ (Fin L)) :
    0 ≤ dataFidelity H y s π := by rw [dataFidelity_def]; positivity

/-- Equivalence between `(1 / 2) * ‖y - L_op y - H (π * s)‖ ^ 2` and
`(1 / 2) * ‖H (y - π * s)‖ ^ 2` for `H = beadsHighPass L_op`. -/
theorem dataFidelity_beadsHighPass_eq {N L : ℕ}
    (L_op : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (y s : EuclideanSpace ℝ (Fin N)) (π : EuclideanSpace ℝ (Fin L)) :
    dataFidelity (beadsHighPass L_op) y s π =
      (1 / 2 : ℝ) * ‖y - L_op y - beadsHighPass L_op (convZeroPad π s)‖ ^ 2 := by
  rw [dataFidelity_def]; congr 2; rw [map_sub, beadsHighPass_apply]

/-- Eliminating `t = estimateTrend L_op y π s` from `(1 / 2) * ‖y - π * s - t‖ ^ 2` yields
`dataFidelity (beadsHighPass L_op) y s π`. -/
theorem dataFidelity_beadsHighPass_eq_half_norm_sub_estimateTrend {N L : ℕ}
    (L_op : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (y s : EuclideanSpace ℝ (Fin N)) (π : EuclideanSpace ℝ (Fin L)) :
    dataFidelity (beadsHighPass L_op) y s π =
      (1 / 2 : ℝ) * ‖y - convZeroPad π s - estimateTrend L_op y π s‖ ^ 2 := by
  rw [dataFidelity_def, sub_estimateTrend_eq_beadsHighPass]

end ObservationAndDataFidelity

/-! ### Partial Gradients, Smoothness, and Safeguarded Lipschitz Constants -/

section GradientsAndSmoothness

/-- Partial gradient `∇_1 ρ(s, π) = (H ∘ convSignalOp π)^* (H (π * s - y))` of `dataFidelity`
with respect to the signal `s`. -/
def grad1DataFidelity {N L : ℕ}
    (H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (y s : EuclideanSpace ℝ (Fin N)) (π : EuclideanSpace ℝ (Fin L)) :
    EuclideanSpace ℝ (Fin N) :=
  (H.comp (convSignalOp π)).adjoint (H (convZeroPad π s - y))

theorem grad1DataFidelity_def {N L : ℕ}
    (H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (y s : EuclideanSpace ℝ (Fin N)) (π : EuclideanSpace ℝ (Fin L)) :
    grad1DataFidelity H y s π =
      (H.comp (convSignalOp π)).adjoint (H (convZeroPad π s - y)) := by rfl

/-- Partial gradient `∇_2 ρ(s, π) = (H ∘ convKernelOp s)^* (H (π * s - y))` of `dataFidelity`
with respect to the kernel `π`. -/
def grad2DataFidelity {N L : ℕ}
    (H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (y s : EuclideanSpace ℝ (Fin N)) (π : EuclideanSpace ℝ (Fin L)) :
    EuclideanSpace ℝ (Fin L) :=
  (H.comp (convKernelOp s)).adjoint (H (convZeroPad π s - y))

theorem grad2DataFidelity_def {N L : ℕ}
    (H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (y s : EuclideanSpace ℝ (Fin N)) (π : EuclideanSpace ℝ (Fin L)) :
    grad2DataFidelity H y s π =
      (H.comp (convKernelOp s)).adjoint (H (convZeroPad π s - y)) := by rfl

private lemma hasFDerivAt_half_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (v : E) :
    HasFDerivAt (fun x : E ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) (innerSL ℝ v) v := by
  have h1 : HasFDerivAt (fun x : E ↦ inner ℝ x x) (2 • innerSL ℝ v) v := by
    refine (HasFDerivAt.inner ℝ (hasFDerivAt_id v) (hasFDerivAt_id v)).congr_fderiv
      (ContinuousLinearMap.ext fun w ↦ ?_)
    simp [two_mul, real_inner_comm]
  have hsq : (fun x : E ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) = fun x : E ↦ (1 / 2 : ℝ) * inner ℝ x x := by
    ext x; rw [real_inner_self_eq_norm_sq]
  rw [hsq]
  refine (h1.const_mul (1 / 2 : ℝ)).congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
  simp [two_mul]; ring

private lemma dataFidelity_eq_half_norm_sub_sq {N L : ℕ}
    (H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (y s : EuclideanSpace ℝ (Fin N)) (π : EuclideanSpace ℝ (Fin L)) :
    dataFidelity H y s π = (1 / 2 : ℝ) * ‖H (convZeroPad π s - y)‖ ^ 2 := by
  rw [dataFidelity_def]; congr 2; rw [← norm_neg, ← map_neg, neg_sub]

/-- Fréchet derivative of `s ↦ dataFidelity H y s π` at `s`. -/
theorem hasFDerivAt_dataFidelity_fst {N L : ℕ}
    (H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (y s : EuclideanSpace ℝ (Fin N)) (π : EuclideanSpace ℝ (Fin L)) :
    HasFDerivAt (fun u ↦ dataFidelity H y u π) (innerSL ℝ (grad1DataFidelity H y s π)) s := by
  have heq : (fun u ↦ dataFidelity H y u π) =
      (fun v : EuclideanSpace ℝ (Fin N) ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2) ∘
        (fun u ↦ H (convSignalOp π u) - H y) := by
    ext u; rw [dataFidelity_eq_half_norm_sub_sq, map_sub]; rfl
  rw [heq]
  have hlin : HasFDerivAt (fun u ↦ H (convSignalOp π u) - H y) (H.comp (convSignalOp π)) s := by
    simpa using ((H.comp (convSignalOp π)).hasFDerivAt).sub_const (H y)
  refine ((hasFDerivAt_half_norm_sq (H (convSignalOp π s) - H y)).comp s hlin).congr_fderiv
    (ContinuousLinearMap.ext fun h ↦ ?_)
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, grad1DataFidelity_def,
    convSignalOp_apply]
  rw [← map_sub H (convZeroPad π s) y]
  exact (ContinuousLinearMap.adjoint_inner_left (H.comp (convSignalOp π)) h
    (H (convZeroPad π s - y))).symm

/-- Partial gradient `HasGradientAt` of `s ↦ dataFidelity H y s π` at `s`. -/
theorem hasGradientAt_dataFidelity_fst {N L : ℕ}
    (H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (y s : EuclideanSpace ℝ (Fin N)) (π : EuclideanSpace ℝ (Fin L)) :
    HasGradientAt (fun u ↦ dataFidelity H y u π) (grad1DataFidelity H y s π) s :=
  hasGradientAt_iff_hasFDerivAt.2 (hasFDerivAt_dataFidelity_fst H y s π)

/-- Fréchet derivative of `π ↦ dataFidelity H y s π` at `π`. -/
theorem hasFDerivAt_dataFidelity_snd {N L : ℕ}
    (H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (y s : EuclideanSpace ℝ (Fin N)) (π : EuclideanSpace ℝ (Fin L)) :
    HasFDerivAt (fun ω : EuclideanSpace ℝ (Fin L) ↦ dataFidelity H y s ω)
      (innerSL ℝ (grad2DataFidelity H y s π)) π := by
  have heq : (fun ω : EuclideanSpace ℝ (Fin L) ↦ dataFidelity H y s ω) =
      (fun v : EuclideanSpace ℝ (Fin N) ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2) ∘
        (fun ω ↦ H (convKernelOp s ω) - H y) := by
    ext ω; rw [dataFidelity_eq_half_norm_sub_sq, map_sub]; rfl
  rw [heq]
  have hlin : HasFDerivAt (fun ω ↦ H (convKernelOp s ω) - H y) (H.comp (convKernelOp s)) π := by
    simpa using ((H.comp (convKernelOp s)).hasFDerivAt).sub_const (H y)
  refine ((hasFDerivAt_half_norm_sq (H (convKernelOp s π) - H y)).comp π hlin).congr_fderiv
    (ContinuousLinearMap.ext fun k ↦ ?_)
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, grad2DataFidelity_def,
    convKernelOp_apply]
  rw [← map_sub H (convZeroPad π s) y]
  exact (ContinuousLinearMap.adjoint_inner_left (H.comp (convKernelOp s)) k
    (H (convZeroPad π s - y))).symm

/-- Partial gradient `HasGradientAt` of `π ↦ dataFidelity H y s π` at `π`. -/
theorem hasGradientAt_dataFidelity_snd {N L : ℕ}
    (H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (y s : EuclideanSpace ℝ (Fin N)) (π : EuclideanSpace ℝ (Fin L)) :
    HasGradientAt (fun ω ↦ dataFidelity H y s ω) (grad2DataFidelity H y s π) π :=
  hasGradientAt_iff_hasFDerivAt.2 (hasFDerivAt_dataFidelity_snd H y s π)

/-- Joint Fréchet derivative of `(s, π) ↦ dataFidelity H y s π` on
`EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin L)`. -/
theorem hasFDerivAt_dataFidelity {N L : ℕ}
    (H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (y : EuclideanSpace ℝ (Fin N))
    (p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin L)) :
    HasFDerivAt
      (fun q : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin L) ↦ dataFidelity H y q.1 q.2)
      ((innerSL ℝ (grad1DataFidelity H y p.1 p.2)).comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin L))) +
        (innerSL ℝ (grad2DataFidelity H y p.1 p.2)).comp
          (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin L))))
      p := by
  have heq :
      (fun q : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin L) ↦ dataFidelity H y q.1 q.2) =
      (fun v : EuclideanSpace ℝ (Fin N) ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2) ∘
        (fun q : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin L) ↦
          H (convKernelCLM N L q.1 q.2) - H y) := by
    ext q; rw [dataFidelity_eq_half_norm_sub_sq, map_sub]; rfl
  rw [heq]
  have hbilin := (convKernelCLM N L).isBoundedBilinearMap.hasFDerivAt p
  have hinner : HasFDerivAt
      (fun q : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin L) ↦
        H (convKernelCLM N L q.1 q.2) - H y)
      (H.comp ((convKernelCLM N L).isBoundedBilinearMap.deriv p)) p := by
    simpa using (H.hasFDerivAt.comp p hbilin).sub_const (H y)
  refine ((hasFDerivAt_half_norm_sq (H (convKernelCLM N L p.1 p.2) - H y)).comp p
    hinner).congr_fderiv (ContinuousLinearMap.ext fun ⟨ds, dπ⟩ ↦ ?_)
  have hderiv :
      (convKernelCLM N L).isBoundedBilinearMap.deriv p (ds, dπ) =
        convSignalOp p.2 ds + convKernelOp p.1 dπ := by
    simp [IsBoundedBilinearMap.deriv_apply, add_comm]
  change ⟪H (convZeroPad p.2 p.1) - H y,
      H ((convKernelCLM N L).isBoundedBilinearMap.deriv p (ds, dπ))⟫ =
    ⟪grad1DataFidelity H y p.1 p.2, ds⟫ + ⟪grad2DataFidelity H y p.1 p.2, dπ⟫
  rw [hderiv, map_add, inner_add_right, ← map_sub H (convZeroPad p.2 p.1) y,
    grad1DataFidelity_def, grad2DataFidelity_def]
  exact congrArg₂ (· + ·)
    (ContinuousLinearMap.adjoint_inner_left (H.comp (convSignalOp p.2)) ds
      (H (convZeroPad p.2 p.1 - y))).symm
    (ContinuousLinearMap.adjoint_inner_left (H.comp (convKernelOp p.1)) dπ
      (H (convZeroPad p.2 p.1 - y))).symm

/-- Joint `C^n` smoothness (in particular `C^2` and `C^∞`) of `(s, π) ↦ dataFidelity H y s π` on
`EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin L)`. -/
theorem contDiff_dataFidelity {N L : ℕ}
    (H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (y : EuclideanSpace ℝ (Fin N)) (n : WithTop ℕ∞) :
    ContDiff ℝ n
      (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin L) ↦ dataFidelity H y p.1 p.2) := by
  have heq :
      (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin L) ↦ dataFidelity H y p.1 p.2) =
      (fun v : EuclideanSpace ℝ (Fin N) ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2) ∘
        (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin L) ↦
          H (y - convZeroPad p.2 p.1)) := rfl
  rw [heq]
  have hnorm : ContDiff ℝ n (fun v : EuclideanSpace ℝ (Fin N) ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2) := by
    have hsq : (fun v : EuclideanSpace ℝ (Fin N) ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2) =
        (fun v : EuclideanSpace ℝ (Fin N) ↦ (1 / 2 : ℝ) * inner ℝ v v) := by
      ext v; rw [real_inner_self_eq_norm_sq]
    rw [hsq]; exact contDiff_const.mul (ContDiff.inner ℝ contDiff_id contDiff_id)
  exact hnorm.comp (H.contDiff.comp (contDiff_const.sub (contDiff_convZeroPad n)))

/-- Joint `C^2` smoothness of `(s, π) ↦ dataFidelity H y s π`. -/
theorem contDiff_two_dataFidelity {N L : ℕ}
    (H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (y : EuclideanSpace ℝ (Fin N)) :
    ContDiff ℝ 2
      (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin L) ↦ dataFidelity H y p.1 p.2) :=
  contDiff_dataFidelity H y 2

/-- Safeguarded Lipschitz constant `Λ_1(π) = max Λ_min ‖H ∘ convSignalOp π‖^2` for
`s ↦ grad1DataFidelity H y s π`. -/
def lipConst1 {N L : ℕ} (Λ_min : ℝ)
    (H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (π : EuclideanSpace ℝ (Fin L)) : ℝ :=
  max Λ_min (‖H.comp (convSignalOp π)‖ ^ 2)

theorem lipConst1_def {N L : ℕ} (Λ_min : ℝ)
    (H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (π : EuclideanSpace ℝ (Fin L)) :
    lipConst1 Λ_min H π = max Λ_min (‖H.comp (convSignalOp π)‖ ^ 2) := by rfl

/-- Safeguarded Lipschitz constant `Λ_2(s) = max Λ_min ‖H ∘ convKernelOp s‖^2` for
`π ↦ grad2DataFidelity H y s π` over kernels of length `L`. -/
def lipConst2 {N : ℕ} (L : ℕ) (Λ_min : ℝ)
    (H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (s : EuclideanSpace ℝ (Fin N)) : ℝ :=
  max Λ_min (‖H.comp (convKernelOp (L := L) s)‖ ^ 2)

theorem lipConst2_def {N : ℕ} (L : ℕ) (Λ_min : ℝ)
    (H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (s : EuclideanSpace ℝ (Fin N)) :
    lipConst2 L Λ_min H s = max Λ_min (‖H.comp (convKernelOp (L := L) s)‖ ^ 2) := by rfl

/-- Unconditional nonnegativity of `lipConst1`. -/
theorem lipConst1_nonneg {N L : ℕ} (Λ_min : ℝ)
    (H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (π : EuclideanSpace ℝ (Fin L)) : 0 ≤ lipConst1 Λ_min H π := le_max_of_le_right (sq_nonneg _)

/-- Unconditional nonnegativity of `lipConst2`. -/
theorem lipConst2_nonneg {N : ℕ} (L : ℕ) (Λ_min : ℝ)
    (H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (s : EuclideanSpace ℝ (Fin N)) : 0 ≤ lipConst2 L Λ_min H s := le_max_of_le_right (sq_nonneg _)

/-- Strict positivity of `lipConst1` when `0 < Λ_min`. -/
theorem lipConst1_pos {N L : ℕ} {Λ_min : ℝ} (hΛ : 0 < Λ_min)
    (H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (π : EuclideanSpace ℝ (Fin L)) : 0 < lipConst1 Λ_min H π := lt_of_lt_of_le hΛ (le_max_left _ _)

/-- Strict positivity of `lipConst2` when `0 < Λ_min`. -/
theorem lipConst2_pos {N : ℕ} (L : ℕ) {Λ_min : ℝ} (hΛ : 0 < Λ_min)
    (H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (s : EuclideanSpace ℝ (Fin N)) :
    0 < lipConst2 L Λ_min H s := lt_of_lt_of_le hΛ (le_max_left _ _)

/-- Lower bound `Λ_min ≤ lipConst1 Λ_min H π`. -/
theorem le_lipConst1 {N L : ℕ} (Λ_min : ℝ)
    (H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (π : EuclideanSpace ℝ (Fin L)) : Λ_min ≤ lipConst1 Λ_min H π := le_max_left _ _

/-- Lower bound `Λ_min ≤ lipConst2 L Λ_min H s`. -/
theorem le_lipConst2 {N : ℕ} (L : ℕ) (Λ_min : ℝ)
    (H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (s : EuclideanSpace ℝ (Fin N)) : Λ_min ≤ lipConst2 L Λ_min H s := le_max_left _ _

/-- Norm-Lipschitz bound for `grad1DataFidelity` with constant `lipConst1 Λ_min H π`. -/
theorem norm_grad1DataFidelity_sub_le {N L : ℕ}
    (H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (y s₁ s₂ : EuclideanSpace ℝ (Fin N)) (π : EuclideanSpace ℝ (Fin L)) (Λ_min : ℝ) :
    ‖grad1DataFidelity H y s₁ π - grad1DataFidelity H y s₂ π‖ ≤
      lipConst1 Λ_min H π * ‖s₁ - s₂‖ := by
  set A := H.comp (convSignalOp π)
  have hdiff :
      grad1DataFidelity H y s₁ π - grad1DataFidelity H y s₂ π = A.adjoint (A (s₁ - s₂)) := by
    rw [grad1DataFidelity_def, grad1DataFidelity_def, ← map_sub]
    congr 1; rw [← map_sub, sub_sub_sub_cancel_right, ← convZeroPad_sub_right]; rfl
  rw [hdiff]
  refine ((A.adjoint.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _))).trans ?_
  rw [LinearIsometryEquiv.norm_map, ← mul_assoc, ← sq]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

/-- Norm-Lipschitz bound for `grad2DataFidelity` with constant `lipConst2 L Λ_min H s`. -/
theorem norm_grad2DataFidelity_sub_le {N L : ℕ}
    (H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (y s : EuclideanSpace ℝ (Fin N)) (π₁ π₂ : EuclideanSpace ℝ (Fin L)) (Λ_min : ℝ) :
    ‖grad2DataFidelity H y s π₁ - grad2DataFidelity H y s π₂‖ ≤
      lipConst2 L Λ_min H s * ‖π₁ - π₂‖ := by
  set B := H.comp (convKernelOp (L := L) s)
  have hdiff :
      grad2DataFidelity H y s π₁ - grad2DataFidelity H y s π₂ = B.adjoint (B (π₁ - π₂)) := by
    rw [grad2DataFidelity_def, grad2DataFidelity_def, ← map_sub]
    congr 1; rw [← map_sub, sub_sub_sub_cancel_right, ← convZeroPad_sub_left]; rfl
  rw [hdiff]
  refine ((B.adjoint.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (B.le_opNorm _) (norm_nonneg _))).trans ?_
  rw [LinearIsometryEquiv.norm_map, ← mul_assoc, ← sq]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

/-- Global Lipschitz continuity of `s ↦ grad1DataFidelity H y s π` with constant
`Real.toNNReal (lipConst1 Λ_min H π)`. -/
theorem lipschitzWith_grad1DataFidelity {N L : ℕ}
    (H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (y : EuclideanSpace ℝ (Fin N)) (π : EuclideanSpace ℝ (Fin L)) (Λ_min : ℝ) :
    LipschitzWith (Real.toNNReal (lipConst1 Λ_min H π))
      (fun s ↦ grad1DataFidelity H y s π) :=
  LipschitzWith.of_dist_le_mul fun s₁ s₂ ↦ by
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (lipConst1_nonneg Λ_min H π)]
    exact norm_grad1DataFidelity_sub_le H y s₁ s₂ π Λ_min

/-- Global Lipschitz continuity of `π ↦ grad2DataFidelity H y s π` with constant
`Real.toNNReal (lipConst2 L Λ_min H s)`. -/
theorem lipschitzWith_grad2DataFidelity {N L : ℕ}
    (H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (y s : EuclideanSpace ℝ (Fin N)) (Λ_min : ℝ) :
    LipschitzWith (Real.toNNReal (lipConst2 L Λ_min H s))
      (fun π : EuclideanSpace ℝ (Fin L) ↦ grad2DataFidelity H y s π) :=
  LipschitzWith.of_dist_le_mul fun π₁ π₂ ↦ by
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (lipConst2_nonneg L Λ_min H s)]
    exact norm_grad2DataFidelity_sub_le H y s π₁ π₂ Λ_min

/-- Coordinate-free `L`-smoothness (`TauCeti.HasLipschitzGrad`) of `s ↦ dataFidelity H y s π`
with constant `lipConst1 Λ_min H π`. -/
theorem hasLipschitzGrad_dataFidelity_fst {N L : ℕ}
    (H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (y : EuclideanSpace ℝ (Fin N)) (π : EuclideanSpace ℝ (Fin L)) (Λ_min : ℝ) :
    TauCeti.HasLipschitzGrad (lipConst1 Λ_min H π)
      (fun s ↦ dataFidelity H y s π) (fun s ↦ grad1DataFidelity H y s π) :=
  ⟨lipConst1_nonneg Λ_min H π, fun s ↦ hasFDerivAt_dataFidelity_fst H y s π,
    fun s₁ s₂ ↦ norm_grad1DataFidelity_sub_le H y s₁ s₂ π Λ_min⟩

/-- Coordinate-free `L`-smoothness (`TauCeti.HasLipschitzGrad`) of `π ↦ dataFidelity H y s π`
with constant `lipConst2 L Λ_min H s`. -/
theorem hasLipschitzGrad_dataFidelity_snd {N L : ℕ}
    (H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (y s : EuclideanSpace ℝ (Fin N)) (Λ_min : ℝ) :
    TauCeti.HasLipschitzGrad (lipConst2 L Λ_min H s)
      (fun π : EuclideanSpace ℝ (Fin L) ↦ dataFidelity H y s π)
      (fun π : EuclideanSpace ℝ (Fin L) ↦ grad2DataFidelity H y s π) :=
  ⟨lipConst2_nonneg L Λ_min H s, fun π ↦ hasFDerivAt_dataFidelity_snd H y s π,
    fun π₁ π₂ ↦ norm_grad2DataFidelity_sub_le H y s π₁ π₂ Λ_min⟩

/-- Quadratic majorization (descent lemma) in the signal variable `s`. -/
theorem dataFidelity_le_quadratic_fst {N L : ℕ}
    (H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (y s s' : EuclideanSpace ℝ (Fin N)) (π : EuclideanSpace ℝ (Fin L)) (Λ_min : ℝ) :
    dataFidelity H y s' π ≤
      dataFidelity H y s π + ⟪grad1DataFidelity H y s π, s' - s⟫ +
        (lipConst1 Λ_min H π / 2) * ‖s' - s‖ ^ 2 :=
  TauCeti.HasLipschitzGrad.apply_le_add_inner_add_div_norm_sq
    (hasLipschitzGrad_dataFidelity_fst H y π Λ_min) s s'

/-- Quadratic majorization (descent lemma) in the kernel variable `π`. -/
theorem dataFidelity_le_quadratic_snd {N L : ℕ}
    (H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (y s : EuclideanSpace ℝ (Fin N)) (π π' : EuclideanSpace ℝ (Fin L)) (Λ_min : ℝ) :
    dataFidelity H y s π' ≤
      dataFidelity H y s π + ⟪grad2DataFidelity H y s π, π' - π⟫ +
        (lipConst2 L Λ_min H s / 2) * ‖π' - π‖ ^ 2 :=
  TauCeti.HasLipschitzGrad.apply_le_add_inner_add_div_norm_sq
    (hasLipschitzGrad_dataFidelity_snd H y s Λ_min) π π'

/-- Continuity of `π ↦ lipConst1 Λ_min H π`. -/
theorem continuous_lipConst1 {N L : ℕ} (Λ_min : ℝ)
    (H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) :
    Continuous (lipConst1 (L := L) Λ_min H) :=
  continuous_const.max ((continuous_norm.comp
    (((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin N))
      (EuclideanSpace ℝ (Fin N))) H).continuous.comp continuous_convSignalOp)).pow 2)

/-- Continuity of `s ↦ lipConst2 L Λ_min H s`. -/
theorem continuous_lipConst2 {N : ℕ} (L : ℕ) (Λ_min : ℝ)
    (H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) :
    Continuous (lipConst2 L Λ_min H) :=
  continuous_const.max ((continuous_norm.comp
    (((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin L)) (EuclideanSpace ℝ (Fin N))
      (EuclideanSpace ℝ (Fin N))) H).continuous.comp continuous_convKernelOp)).pow 2)

/-- Explicit upper bound on `lipConst1 Λ_min H π` when `‖π‖ ≤ R`. -/
theorem lipConst1_le_of_norm_le {N L : ℕ}
    (H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (Λ_min R : ℝ) {π : EuclideanSpace ℝ (Fin L)} (hπ : ‖π‖ ≤ R) :
    lipConst1 Λ_min H π ≤ max Λ_min ((‖H‖ * Real.sqrt L * R) ^ 2) := by
  rw [lipConst1_def]
  refine max_le_max_left Λ_min (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
  exact ((H.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left
    ((norm_convSignalOp_le π).trans (mul_le_mul_of_nonneg_left hπ (Real.sqrt_nonneg L)))
    (norm_nonneg H))).trans_eq (by ring)

/-- Explicit upper bound on `lipConst2 L Λ_min H s` when `‖s‖ ≤ R`. -/
theorem lipConst2_le_of_norm_le {N : ℕ} (L : ℕ)
    (H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (Λ_min R : ℝ) {s : EuclideanSpace ℝ (Fin N)} (hs : ‖s‖ ≤ R) :
    lipConst2 L Λ_min H s ≤ max Λ_min ((‖H‖ * Real.sqrt L * R) ^ 2) := by
  rw [lipConst2_def]
  refine max_le_max_left Λ_min (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
  exact ((H.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left
    ((norm_convKernelOp_le s).trans (mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg L)))
    (norm_nonneg H))).trans_eq (by ring)

/-- Uniform positive upper bound on `lipConst1 Λ_min H` over any bounded set of kernels. -/
theorem exists_lipConst1_le_of_bdd {N L : ℕ}
    (H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (Λ_min : ℝ) {S : Set (EuclideanSpace ℝ (Fin L))} (hS : Bornology.IsBounded S) :
    ∃ Λ_max : ℝ, 0 < Λ_max ∧ ∀ π ∈ S, lipConst1 Λ_min H π ≤ Λ_max := by
  obtain ⟨R, hR⟩ := hS.subset_closedBall (0 : EuclideanSpace ℝ (Fin L))
  refine ⟨max 1 (max Λ_min ((‖H‖ * Real.sqrt L * R) ^ 2)),
    lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun π hπ ↦
      (lipConst1_le_of_norm_le H Λ_min R
        (by simpa [Metric.mem_closedBall, dist_zero_right] using hR hπ)).trans (le_max_right _ _)⟩

/-- Uniform positive upper bound on `lipConst2 L Λ_min H` over any bounded set of signals. -/
theorem exists_lipConst2_le_of_bdd {N : ℕ} (L : ℕ)
    (H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (Λ_min : ℝ) {S : Set (EuclideanSpace ℝ (Fin N))} (hS : Bornology.IsBounded S) :
    ∃ Λ_max : ℝ, 0 < Λ_max ∧ ∀ s ∈ S, lipConst2 L Λ_min H s ≤ Λ_max := by
  obtain ⟨R, hR⟩ := hS.subset_closedBall (0 : EuclideanSpace ℝ (Fin N))
  refine ⟨max 1 (max Λ_min ((‖H‖ * Real.sqrt L * R) ^ 2)),
    lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun s hs ↦
      (lipConst2_le_of_norm_le L H Λ_min R
        (by simpa [Metric.mem_closedBall, dist_zero_right] using hR hs)).trans (le_max_right _ _)⟩

private lemma grad_component_lip_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {N : ℕ} (B₁ B₂ B_diff : EuclideanSpace ℝ (Fin N) →L[ℝ] F)
    (w₁ w₂ : EuclideanSpace ℝ (Fin N)) (C R d hr_bound : ℝ)
    (hB : B₁ - B₂ = B_diff) (hB₁ : ‖B₁‖ ≤ C * R) (hBd : ‖B_diff‖ ≤ C * d)
    (hw_diff : ‖w₁ - w₂‖ ≤ 2 * C * R * d) (hw₂ : ‖w₂‖ ≤ hr_bound)
    (hC_nn : 0 ≤ C) (hR_nn : 0 ≤ R) (hd_nn : 0 ≤ d) :
    ‖B₁ w₁ - B₂ w₂‖ ≤ (2 * C ^ 2 * R ^ 2 + C * hr_bound) * d := by
  have hsplit : B₁ w₁ - B₂ w₂ = B₁ (w₁ - w₂) + B_diff w₂ := by
    rw [← hB, map_sub, sub_apply]; abel
  rw [hsplit]
  calc ‖B₁ (w₁ - w₂) + B_diff w₂‖
      ≤ ‖B₁‖ * ‖w₁ - w₂‖ + ‖B_diff‖ * ‖w₂‖ :=
        (norm_add_le _ _).trans (add_le_add (B₁.le_opNorm _) (B_diff.le_opNorm _))
    _ ≤ (C * R) * (2 * C * R * d) + (C * d) * hr_bound :=
        add_le_add
          (mul_le_mul hB₁ hw_diff (norm_nonneg _) (mul_nonneg hC_nn hR_nn))
          (mul_le_mul hBd hw₂ (norm_nonneg _) (mul_nonneg hC_nn hd_nn))
    _ = (2 * C ^ 2 * R ^ 2 + C * hr_bound) * d := by ring

/-- Joint local Lipschitz continuity of `(grad1DataFidelity, grad2DataFidelity)` on any
bounded subset of `EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin L)`. -/
theorem exists_grad_lipschitzOn_of_bdd {N L : ℕ}
    (H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (y : EuclideanSpace ℝ (Fin N))
    (S : Set (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin L)))
    (hS : Bornology.IsBounded S) :
    ∃ M ≥ (0 : ℝ), ∀ p ∈ S, ∀ q ∈ S,
      ‖grad1DataFidelity H y p.1 p.2 - grad1DataFidelity H y q.1 q.2‖ ≤ M * ‖p - q‖ ∧
        ‖grad2DataFidelity H y p.1 p.2 - grad2DataFidelity H y q.1 q.2‖ ≤ M * ‖p - q‖ := by
  obtain ⟨R₀, hR₀⟩ := hS.subset_closedBall
    (0 : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin L))
  set R : ℝ := max R₀ 0
  have hR_nn : 0 ≤ R := le_max_right _ _
  have hnorm_p : ∀ p ∈ S, ‖p.1‖ ≤ R ∧ ‖p.2‖ ≤ R := fun p hp ↦ by
    have hball : ‖p‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hR₀ hp
    exact ⟨(norm_fst_le p).trans (hball.trans (le_max_left _ _)),
      (norm_snd_le p).trans (hball.trans (le_max_left _ _))⟩
  set C : ℝ := ‖H‖ * Real.sqrt L
  have hC_nn : 0 ≤ C := by positivity
  refine ⟨2 * C ^ 2 * R ^ 2 + C * (‖H‖ * (Real.sqrt L * R ^ 2 + ‖y‖)), by positivity,
    fun p hp q hq ↦ ?_⟩
  obtain ⟨hp1, hp2⟩ := hnorm_p p hp
  obtain ⟨hq1, hq2⟩ := hnorm_p q hq
  have hd1 : ‖p.1 - q.1‖ ≤ ‖p - q‖ := norm_fst_le (p - q)
  have hd2 : ‖p.2 - q.2‖ ≤ ‖p - q‖ := norm_snd_le (p - q)
  have hr_diff : ‖H (convZeroPad p.2 p.1 - y) - H (convZeroPad q.2 q.1 - y)‖ ≤
      2 * C * R * ‖p - q‖ := by
    have heq : H (convZeroPad p.2 p.1 - y) - H (convZeroPad q.2 q.1 - y) =
        H (convZeroPad p.2 (p.1 - q.1) + convZeroPad (p.2 - q.2) q.1) := by
      rw [← map_sub]; congr 1; rw [convZeroPad_sub_right, convZeroPad_sub_left]; abel
    rw [heq]
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hp2 (Real.sqrt_nonneg L)) hd1
      (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg L) hR_nn)
    have h2 := mul_le_mul (mul_le_mul_of_nonneg_left hd2 (Real.sqrt_nonneg L)) hq1
      (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg L) (norm_nonneg _))
    have hc1 := norm_convZeroPad_le p.2 (p.1 - q.1)
    have hc2 := norm_convZeroPad_le (p.2 - q.2) q.1
    calc ‖H (convZeroPad p.2 (p.1 - q.1) + convZeroPad (p.2 - q.2) q.1)‖
        ≤ ‖H‖ * ‖convZeroPad p.2 (p.1 - q.1) + convZeroPad (p.2 - q.2) q.1‖ := H.le_opNorm _
      _ ≤ ‖H‖ * (Real.sqrt L * R * ‖p - q‖ + Real.sqrt L * ‖p - q‖ * R) :=
          mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (by linarith)) (norm_nonneg H)
      _ = 2 * C * R * ‖p - q‖ := by dsimp only [C]; ring
  have hr_bound : ‖H (convZeroPad q.2 q.1 - y)‖ ≤ ‖H‖ * (Real.sqrt L * R ^ 2 + ‖y‖) := by
    have hq_prod := mul_le_mul (mul_le_mul_of_nonneg_left hq2 (Real.sqrt_nonneg L)) hq1
      (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg L) hR_nn)
    have hcq := norm_convZeroPad_le q.2 q.1
    calc ‖H (convZeroPad q.2 q.1 - y)‖
        ≤ ‖H‖ * ‖convZeroPad q.2 q.1 - y‖ := H.le_opNorm _
      _ ≤ ‖H‖ * (Real.sqrt L * R * R + ‖y‖) :=
          mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by linarith)) (norm_nonneg H)
      _ = ‖H‖ * (Real.sqrt L * R ^ 2 + ‖y‖) := by ring
  have hOp_sig : ∀ ω : EuclideanSpace ℝ (Fin L),
      ‖(H.comp (convSignalOp ω)).adjoint‖ ≤ C * ‖ω‖ := fun ω ↦ by
    rw [LinearIsometryEquiv.norm_map]
    exact (H.opNorm_comp_le _).trans
      ((mul_le_mul_of_nonneg_left (norm_convSignalOp_le ω) (norm_nonneg H)).trans_eq
        (by dsimp only [C]; ring))
  have hOp_ker : ∀ u : EuclideanSpace ℝ (Fin N),
      ‖(H.comp (convKernelOp (L := L) u)).adjoint‖ ≤ C * ‖u‖ := fun u ↦ by
    rw [LinearIsometryEquiv.norm_map]
    exact (H.opNorm_comp_le _).trans
      ((mul_le_mul_of_nonneg_left (norm_convKernelOp_le u) (norm_nonneg H)).trans_eq
        (by dsimp only [C]; ring))
  refine ⟨grad_component_lip_bound _ _ (H.comp (convSignalOp (p.2 - q.2))).adjoint _ _
      C R ‖p - q‖ _ (by rw [← map_sub, ← ContinuousLinearMap.comp_sub, ← convSignalOp_sub])
      ((hOp_sig p.2).trans (mul_le_mul_of_nonneg_left hp2 hC_nn))
      ((hOp_sig (p.2 - q.2)).trans (mul_le_mul_of_nonneg_left hd2 hC_nn))
      hr_diff hr_bound hC_nn hR_nn (norm_nonneg _),
    grad_component_lip_bound _ _ (H.comp (convKernelOp (L := L) (p.1 - q.1))).adjoint _ _
      C R ‖p - q‖ _ (by rw [← map_sub, ← ContinuousLinearMap.comp_sub, ← convKernelOp_sub])
      ((hOp_ker p.1).trans (mul_le_mul_of_nonneg_left hp1 hC_nn))
      ((hOp_ker (p.1 - q.1)).trans (mul_le_mul_of_nonneg_left hd1 hC_nn))
      hr_diff hr_bound hC_nn hR_nn (norm_nonneg _)⟩

end GradientsAndSmoothness

/-! ### Polynomial Definability and Semialgebraic KL Property -/

section PolynomialDefinability

/-- Multivariate polynomial representing the `n`-th coordinate of zero-padded convolution
`π * s` on `Fin (N + L) → ℝ`. -/
def convCoordPoly (N L : ℕ) (n : Fin N) : MvPolynomial (Fin (N + L)) ℝ :=
  ∑ l : Fin L,
    if h : l.1 ≤ n.1 then
      X (Fin.natAdd N l) * X (Fin.castAdd L ⟨n.1 - l.1, by omega⟩)
    else
      0

private lemma eval_convCoordPoly {N L : ℕ} (z : Fin (N + L) → ℝ) (n : Fin N) :
    MvPolynomial.eval z (convCoordPoly N L n) =
      convZeroPad
        ((WithLp.equiv 2 (Fin L → ℝ)).symm (fun j ↦ z (Fin.natAdd N j)))
        ((WithLp.equiv 2 (Fin N → ℝ)).symm (fun i ↦ z (Fin.castAdd L i))) n := by
  rw [convCoordPoly, map_sum, convZeroPad_apply_eq_sum_ite]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  split_ifs with h
  · rw [map_mul, eval_X, eval_X]; rfl
  · rw [map_zero]

/-- Multivariate polynomial representing the `m`-th coordinate of the filtered residual
`H (y - π * s)` on `Fin (N + L) → ℝ`. -/
def residualCoordPoly {N L : ℕ}
    (H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (y : EuclideanSpace ℝ (Fin N)) (m : Fin N) : MvPolynomial (Fin (N + L)) ℝ :=
  C (H y m) -
    ∑ n : Fin N, C (H (EuclideanSpace.single n (1 : ℝ)) m) * convCoordPoly N L n

private lemma ofLp_sum {ι : Type*} (s : Finset ι) {N : ℕ}
    (f : ι → EuclideanSpace ℝ (Fin N)) (m : Fin N) :
    (∑ i ∈ s, f i).ofLp m = ∑ i ∈ s, (f i).ofLp m := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma eval_residualCoordPoly {N L : ℕ}
    (H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (y : EuclideanSpace ℝ (Fin N)) (z : Fin (N + L) → ℝ) (m : Fin N) :
    MvPolynomial.eval z (residualCoordPoly H y m) =
      H (y - convZeroPad
        ((WithLp.equiv 2 (Fin L → ℝ)).symm (fun j ↦ z (Fin.natAdd N j)))
        ((WithLp.equiv 2 (Fin N → ℝ)).symm (fun i ↦ z (Fin.castAdd L i)))) m := by
  set s := (WithLp.equiv 2 (Fin N → ℝ)).symm (fun i ↦ z (Fin.castAdd L i))
  set π := (WithLp.equiv 2 (Fin L → ℝ)).symm (fun j ↦ z (Fin.natAdd N j))
  have hdecomp : convZeroPad π s =
      ∑ n : Fin N, (convZeroPad π s n) • EuclideanSpace.single n 1 := by
    ext k; rw [ofLp_sum, Finset.sum_eq_single k]
    · simp
    · intro n _ hn; simp [hn.symm]
    · intro hmem; exact absurd (Finset.mem_univ k) hmem
  have hH_conv : (H (convZeroPad π s)).ofLp m =
      ∑ n : Fin N, (H (EuclideanSpace.single n 1)).ofLp m * (convZeroPad π s).ofLp n := by
    conv_lhs => rw [hdecomp, map_sum]
    rw [ofLp_sum]; exact Finset.sum_congr rfl fun n _ ↦ by simp [mul_comm]
  rw [residualCoordPoly, map_sub, eval_C, map_sum, map_sub, PiLp.sub_apply, hH_conv]
  congr 1; exact Finset.sum_congr rfl fun n _ ↦ by rw [map_mul, eval_C, eval_convCoordPoly]

/-- Explicit multivariate polynomial in `N + L` real variables representing
`dataFidelity H y s π` on `ℝ^N × ℝ^L`. -/
def dataFidelityPoly {N L : ℕ}
    (H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (y : EuclideanSpace ℝ (Fin N)) : MvPolynomial (Fin (N + L)) ℝ :=
  C (1 / 2 : ℝ) * ∑ m : Fin N, (residualCoordPoly H y m) ^ 2

/-- Evaluation of `dataFidelityPoly H y` at `z : Fin (N + L) → ℝ` recovers
`dataFidelity H y s π` via `WithLp.equiv`. -/
theorem eval_dataFidelityPoly {N L : ℕ}
    (H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (y : EuclideanSpace ℝ (Fin N)) (z : Fin (N + L) → ℝ) :
    MvPolynomial.eval z (dataFidelityPoly H y) =
      dataFidelity H y
        ((WithLp.equiv 2 (Fin N → ℝ)).symm (fun i ↦ z (Fin.castAdd L i)))
        ((WithLp.equiv 2 (Fin L → ℝ)).symm (fun j ↦ z (Fin.natAdd N j))) := by
  rw [dataFidelityPoly, map_mul, eval_C, map_sum, dataFidelity_def, EuclideanSpace.norm_sq_eq]
  congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_pow, eval_residualCoordPoly, Real.norm_eq_abs, sq_abs]

/-- `dataFidelity H y s π` equals the evaluation of `dataFidelityPoly H y` at the concatenated
coordinate vector `Fin.append ((WithLp.equiv 2 _) s) ((WithLp.equiv 2 _) π)`. -/
theorem dataFidelity_eq_eval_dataFidelityPoly {N L : ℕ}
    (H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (y s : EuclideanSpace ℝ (Fin N)) (π : EuclideanSpace ℝ (Fin L)) :
    dataFidelity H y s π =
      MvPolynomial.eval
        (Fin.append ((WithLp.equiv 2 (Fin N → ℝ)) s) ((WithLp.equiv 2 (Fin L → ℝ)) π))
        (dataFidelityPoly H y) := by
  rw [eval_dataFidelityPoly]
  have hs : (WithLp.equiv 2 (Fin N → ℝ)).symm
      (fun i ↦ Fin.append ((WithLp.equiv 2 (Fin N → ℝ)) s)
        ((WithLp.equiv 2 (Fin L → ℝ)) π) (Fin.castAdd L i)) = s := by
    ext i; change Fin.append _ _ (Fin.castAdd L i) = s.ofLp i; rw [Fin.append_left]; rfl
  have hπ : (WithLp.equiv 2 (Fin L → ℝ)).symm
      (fun j ↦ Fin.append ((WithLp.equiv 2 (Fin N → ℝ)) s)
        ((WithLp.equiv 2 (Fin L → ℝ)) π) (Fin.natAdd N j)) = π := by
    ext j; change Fin.append _ _ (Fin.natAdd N j) = π.ofLp j; rw [Fin.append_right]; rfl
  rw [hs, hπ]

/-- Continuous linear equivalence identifying `Fin (N + L) → ℝ` with
`EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin L)`. -/
def prodLpEquiv (N L : ℕ) :
    (Fin (N + L) → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin L) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z ↦
        ((WithLp.equiv 2 (Fin N → ℝ)).symm (fun i ↦ z (Fin.castAdd L i)),
         (WithLp.equiv 2 (Fin L → ℝ)).symm (fun j ↦ z (Fin.natAdd N j)))
      invFun := fun p ↦
        Fin.append ((WithLp.equiv 2 (Fin N → ℝ)) p.1) ((WithLp.equiv 2 (Fin L → ℝ)) p.2)
      map_add' := fun _ _ ↦ by ext i <;> rfl
      map_smul' := fun _ _ ↦ by ext i <;> rfl
      left_inv := fun z ↦ by
        ext k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
        · change Fin.append _ _ (Fin.castAdd L i) = z (Fin.castAdd L i); rw [Fin.append_left]; rfl
        · change Fin.append _ _ (Fin.natAdd N j) = z (Fin.natAdd N j); rw [Fin.append_right]; rfl
      right_inv := fun ⟨s, π⟩ ↦ by
        ext i
        · change Fin.append _ _ (Fin.castAdd L i) = s.ofLp i; rw [Fin.append_left]; rfl
        · change Fin.append _ _ (Fin.natAdd N i) = π.ofLp i; rw [Fin.append_right]; rfl }

/-- First component of `prodLpEquiv N L z` extracts the initial `N` coordinates. -/
theorem prodLpEquiv_fst (N L : ℕ) (z : Fin (N + L) → ℝ) :
    (prodLpEquiv N L z).1 =
      (WithLp.equiv 2 (Fin N → ℝ)).symm (fun i ↦ z (Fin.castAdd L i)) := by rfl

/-- Second component of `prodLpEquiv N L z` extracts the trailing `L` coordinates. -/
theorem prodLpEquiv_snd (N L : ℕ) (z : Fin (N + L) → ℝ) :
    (prodLpEquiv N L z).2 =
      (WithLp.equiv 2 (Fin L → ℝ)).symm (fun j ↦ z (Fin.natAdd N j)) := by rfl

/-- Composing `dataFidelity H y` with `prodLpEquiv N L` yields
`MvPolynomial.eval · (dataFidelityPoly H y)`. -/
theorem dataFidelity_comp_prodLpEquiv {N L : ℕ}
    (H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (y : EuclideanSpace ℝ (Fin N)) (z : Fin (N + L) → ℝ) :
    dataFidelity H y (prodLpEquiv N L z).1 (prodLpEquiv N L z).2 =
      MvPolynomial.eval z (dataFidelityPoly H y) := (eval_dataFidelityPoly H y z).symm

/-- `dataFidelity H y` pulled back to `Fin (N + L) → ℝ` is a semialgebraic extended-real
function (`VariationalAnalysis.IsSemialgebraicEReal`). -/
theorem isSemialgebraicEReal_dataFidelity {N L : ℕ}
    (H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (y : EuclideanSpace ℝ (Fin N)) :
    VariationalAnalysis.IsSemialgebraicEReal
      (fun z : Fin (N + L) → ℝ ↦
        (dataFidelity H y (prodLpEquiv N L z).1 (prodLpEquiv N L z).2 : EReal)) := by
  convert VariationalAnalysis.isSemialgebraicEReal_mvPolynomial (dataFidelityPoly H y) using 1
  ext z; rw [dataFidelity_comp_prodLpEquiv]

/-- `dataFidelity H y` satisfies the nonsmooth subdifferential Kurdyka–Łojasiewicz property
(`VariationalAnalysis.IsSubdiffKLFun`) on `EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin L)`. -/
theorem isSubdiffKLFun_dataFidelity {N L : ℕ}
    (H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (y : EuclideanSpace ℝ (Fin N)) :
    VariationalAnalysis.IsSubdiffKLFun
      (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin L) ↦
        (dataFidelity H y p.1 p.2 : EReal)) :=
  VariationalAnalysis.isSubdiffKLFun_of_isSemialgebraicEReal_comp
    (prodLpEquiv N L) (isSemialgebraicEReal_dataFidelity H y)

end PolynomialDefinability

/-! ### Signal-to-Noise Ratio (SNR) and Target SNR (TSNR) Metrics -/

section SnrMetrics

/-- Signal-to-noise ratio in decibels (`dB`):
`SNR(xRef, xEst) = 20 * log_10 (‖xRef‖_2 / ‖xRef - xEst‖_2)`. -/
def snrDb {N : ℕ} (xRef xEst : EuclideanSpace ℝ (Fin N)) : ℝ :=
  20 * Real.logb 10 (‖xRef‖ / ‖xRef - xEst‖)

theorem snrDb_def {N : ℕ} (xRef xEst : EuclideanSpace ℝ (Fin N)) :
    snrDb xRef xEst = 20 * Real.logb 10 (‖xRef‖ / ‖xRef - xEst‖) := by rfl

/-- For a nonzero reference `xRef`, the zero estimate has `0 dB` SNR (`20 * log_10 1 = 0`). -/
theorem snrDb_zero_right {N : ℕ} {xRef : EuclideanSpace ℝ (Fin N)} (href : xRef ≠ 0) :
    snrDb xRef (0 : EuclideanSpace ℝ (Fin N)) = 0 := by
  simp [snrDb_def, href, div_self]

/-- Energy-ratio form `snrDb xRef xEst = 10 * log_10 ((‖xRef‖ / ‖xRef - xEst‖) ^ 2)`. -/
theorem snrDb_eq_ten_mul_logb_sq {N : ℕ} (xRef xEst : EuclideanSpace ℝ (Fin N)) :
    snrDb xRef xEst = 10 * Real.logb 10 ((‖xRef‖ / ‖xRef - xEst‖) ^ 2) := by
  rw [snrDb_def, Real.logb_pow]; push_cast; ring

/-- Positivity characterization of `snrDb` for a nonzero reference `xRef` and distinct estimate
`xEst ≠ xRef`: `0 < snrDb xRef xEst ↔ ‖xRef - xEst‖ < ‖xRef‖`. -/
theorem snrDb_pos_iff {N : ℕ} {xRef xEst : EuclideanSpace ℝ (Fin N)}
    (href : xRef ≠ 0) (hest : xEst ≠ xRef) :
    0 < snrDb xRef xEst ↔ ‖xRef - xEst‖ < ‖xRef‖ := by
  have herr_pos : 0 < ‖xRef - xEst‖ := norm_pos_iff.2 (sub_ne_zero.2 hest.symm)
  rw [snrDb_def, mul_pos_iff_of_pos_left (by norm_num : (0 : ℝ) < 20),
    Real.logb_pos_iff (by norm_num : (1 : ℝ) < 10) (div_pos (norm_pos_iff.2 href) herr_pos),
    one_lt_div herr_pos]

/-- Strict positivity of `snrDb` when `xEst ≠ xRef` and `‖xRef - xEst‖ < ‖xRef‖`. -/
theorem snrDb_pos_of_norm_sub_lt {N : ℕ} {xRef xEst : EuclideanSpace ℝ (Fin N)}
    (hest : xEst ≠ xRef) (hlt : ‖xRef - xEst‖ < ‖xRef‖) : 0 < snrDb xRef xEst :=
  (snrDb_pos_iff (norm_pos_iff.1 ((norm_nonneg _).trans_lt hlt)) hest).2 hlt

/-- Nonnegativity of `snrDb` when `xEst ≠ xRef` and `‖xRef - xEst‖ ≤ ‖xRef‖`. -/
theorem snrDb_nonneg_of_norm_sub_le {N : ℕ} {xRef xEst : EuclideanSpace ℝ (Fin N)}
    (hest : xEst ≠ xRef) (hle : ‖xRef - xEst‖ ≤ ‖xRef‖) : 0 ≤ snrDb xRef xEst := by
  have herr_pos : 0 < ‖xRef - xEst‖ := norm_pos_iff.2 (sub_ne_zero.2 hest.symm)
  rw [snrDb_def]
  exact mul_nonneg (by norm_num)
    (Real.logb_nonneg (by norm_num : (1 : ℝ) < 10) ((one_le_div herr_pos).2 hle))

/-- Antitonicity of `snrDb` in the reconstruction error norm `‖xRef - xEst‖`. -/
theorem snrDb_le_of_norm_sub_le {N : ℕ} {xRef xEst₁ xEst₂ : EuclideanSpace ℝ (Fin N)}
    (href : xRef ≠ 0) (hest₁ : xEst₁ ≠ xRef) (hest₂ : xEst₂ ≠ xRef)
    (hle : ‖xRef - xEst₁‖ ≤ ‖xRef - xEst₂‖) : snrDb xRef xEst₂ ≤ snrDb xRef xEst₁ := by
  have href_pos : 0 < ‖xRef‖ := norm_pos_iff.2 href
  have he1_pos : 0 < ‖xRef - xEst₁‖ := norm_pos_iff.2 (sub_ne_zero.2 hest₁.symm)
  rw [snrDb_def, snrDb_def]
  exact mul_le_mul_of_nonneg_left
    (Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 10)
      (div_pos href_pos (norm_pos_iff.2 (sub_ne_zero.2 hest₂.symm)))
      (div_le_div_of_nonneg_left href_pos.le he1_pos hle)) (by norm_num)

/-- Scale invariance of `snrDb` under nonzero scalar multiplication. -/
theorem snrDb_smul {N : ℕ} {c : ℝ} (hc : c ≠ 0) (xRef xEst : EuclideanSpace ℝ (Fin N)) :
    snrDb (c • xRef) (c • xEst) = snrDb xRef xEst := by
  rw [snrDb_def, snrDb_def, ← smul_sub, norm_smul, norm_smul, Real.norm_eq_abs,
    mul_div_mul_left _ _ (abs_ne_zero.2 hc)]

/-- Restriction (zero-masking) of a signal `s : EuclideanSpace ℝ (Fin N)` to a coordinate subset
`supp : Finset (Fin N)`. -/
def restrictSupport {N : ℕ} (supp : Finset (Fin N)) (s : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun n : Fin N ↦ if n ∈ supp then s n else 0

theorem restrictSupport_def {N : ℕ} (supp : Finset (Fin N)) (s : EuclideanSpace ℝ (Fin N)) :
    restrictSupport supp s = WithLp.toLp 2 fun n : Fin N ↦ if n ∈ supp then s n else 0 := by rfl

@[simp, grind =]
theorem restrictSupport_apply {N : ℕ} (supp : Finset (Fin N)) (s : EuclideanSpace ℝ (Fin N))
    (n : Fin N) : restrictSupport supp s n = if n ∈ supp then s n else 0 := by rfl

/-- Squared Euclidean norm of `restrictSupport supp s` equals `∑ n ∈ supp, (s n) ^ 2`. -/
theorem norm_restrictSupport_sq {N : ℕ} (supp : Finset (Fin N)) (s : EuclideanSpace ℝ (Fin N)) :
    ‖restrictSupport supp s‖ ^ 2 = ∑ n ∈ supp, s n ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  have hterm : ∀ n : Fin N, ‖restrictSupport supp s n‖ ^ 2 = if n ∈ supp then s n ^ 2 else 0 :=
    fun n ↦ by rw [restrictSupport_apply]; split_ifs <;> simp [Real.norm_eq_abs, sq_abs]
  simp_rw [hterm]
  rw [← Finset.sum_filter]; congr 1; ext n; simp

/-- Linearity of `restrictSupport` with respect to subtraction. -/
theorem restrictSupport_sub {N : ℕ} (supp : Finset (Fin N))
    (s₁ s₂ : EuclideanSpace ℝ (Fin N)) :
    restrictSupport supp (s₁ - s₂) = restrictSupport supp s₁ - restrictSupport supp s₂ := by
  ext n; simp only [restrictSupport_apply, PiLp.sub_apply]; split_ifs <;> ring

@[simp, grind =]
theorem restrictSupport_univ {N : ℕ} (s : EuclideanSpace ℝ (Fin N)) :
    restrictSupport Finset.univ s = s := by ext n; simp [restrictSupport_apply]

@[simp, grind =]
theorem restrictSupport_empty {N : ℕ} (s : EuclideanSpace ℝ (Fin N)) :
    restrictSupport ∅ s = 0 := by ext n; simp [restrictSupport_apply]

@[simp, grind =]
theorem restrictSupport_zero {N : ℕ} (supp : Finset (Fin N)) :
    restrictSupport supp (0 : EuclideanSpace ℝ (Fin N)) = 0 := by
  ext n; simp [restrictSupport_apply]

/-- Coordinate support `{n : Fin N | s n ≠ 0}` of a signal `s : EuclideanSpace ℝ (Fin N)`. -/
def signalSupport {N : ℕ} (s : EuclideanSpace ℝ (Fin N)) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter fun n ↦ s n ≠ 0

@[simp, grind =]
theorem mem_signalSupport_iff {N : ℕ} {s : EuclideanSpace ℝ (Fin N)} {n : Fin N} :
    n ∈ signalSupport s ↔ s n ≠ 0 := by
  classical
  simp [signalSupport]

@[simp, grind =]
theorem restrictSupport_signalSupport {N : ℕ} (s : EuclideanSpace ℝ (Fin N)) :
    restrictSupport (signalSupport s) s = s := by
  ext n; simp only [restrictSupport_apply, mem_signalSupport_iff]
  split_ifs with h <;> [rfl; exact (not_not.1 h).symm]

/-- Target signal-to-noise ratio (`TSNR`) in decibels, evaluating `snrDb` restricted to the
target support `supp : Finset (Fin N)`. -/
def tsnrDb {N : ℕ} (supp : Finset (Fin N)) (sRef sEst : EuclideanSpace ℝ (Fin N)) : ℝ :=
  snrDb (restrictSupport supp sRef) (restrictSupport supp sEst)

theorem tsnrDb_def {N : ℕ} (supp : Finset (Fin N)) (sRef sEst : EuclideanSpace ℝ (Fin N)) :
    tsnrDb supp sRef sEst = snrDb (restrictSupport supp sRef) (restrictSupport supp sEst) := by rfl

/-- Coordinate-sum formula for `tsnrDb` on `supp`. -/
theorem tsnrDb_eq_twenty_mul_logb {N : ℕ} (supp : Finset (Fin N))
    (sRef sEst : EuclideanSpace ℝ (Fin N)) :
    tsnrDb supp sRef sEst =
      20 * Real.logb 10
        (Real.sqrt (∑ n ∈ supp, sRef n ^ 2) / Real.sqrt (∑ n ∈ supp, (sRef n - sEst n) ^ 2)) := by
  rw [tsnrDb_def, snrDb_def, ← restrictSupport_sub, ← Real.sqrt_sq (norm_nonneg _),
    norm_restrictSupport_sq, ← Real.sqrt_sq (norm_nonneg _), norm_restrictSupport_sq]; rfl

/-- For a reference `sRef` nonzero on `supp`, the zero estimate has `0 dB` TSNR. -/
theorem tsnrDb_zero_right {N : ℕ} {supp : Finset (Fin N)} {sRef : EuclideanSpace ℝ (Fin N)}
    (href : restrictSupport supp sRef ≠ 0) :
    tsnrDb supp sRef (0 : EuclideanSpace ℝ (Fin N)) = 0 := by
  rw [tsnrDb_def, restrictSupport_zero, snrDb_zero_right href]

@[simp, grind =]
theorem tsnrDb_univ {N : ℕ} (sRef sEst : EuclideanSpace ℝ (Fin N)) :
    tsnrDb Finset.univ sRef sEst = snrDb sRef sEst := by
  rw [tsnrDb_def, restrictSupport_univ, restrictSupport_univ]

/-- Positivity characterization of `tsnrDb` when `sRef` is nonzero on `supp` and `sEst` differs
from `sRef` on `supp`. -/
theorem tsnrDb_pos_iff {N : ℕ} {supp : Finset (Fin N)}
    {sRef sEst : EuclideanSpace ℝ (Fin N)}
    (href : restrictSupport supp sRef ≠ 0)
    (hest : restrictSupport supp sEst ≠ restrictSupport supp sRef) :
    0 < tsnrDb supp sRef sEst ↔
      ‖restrictSupport supp (sRef - sEst)‖ < ‖restrictSupport supp sRef‖ := by
  rw [tsnrDb_def, snrDb_pos_iff href hest, ← restrictSupport_sub]

/-- Strict positivity of `tsnrDb` when `sEst` differs from `sRef` on `supp` and has smaller
on-support error norm than the on-support reference norm. -/
theorem tsnrDb_pos_of_norm_sub_lt {N : ℕ} {supp : Finset (Fin N)}
    {sRef sEst : EuclideanSpace ℝ (Fin N)}
    (hest : restrictSupport supp sEst ≠ restrictSupport supp sRef)
    (hlt : ‖restrictSupport supp (sRef - sEst)‖ < ‖restrictSupport supp sRef‖) :
    0 < tsnrDb supp sRef sEst := by
  rw [tsnrDb_def]; exact snrDb_pos_of_norm_sub_lt hest (by rwa [← restrictSupport_sub])

/-- Nonnegativity of `tsnrDb` when `sEst` differs from `sRef` on `supp` and
`‖restrictSupport supp (sRef - sEst)‖ ≤ ‖restrictSupport supp sRef‖`. -/
theorem tsnrDb_nonneg_of_norm_sub_le {N : ℕ} {supp : Finset (Fin N)}
    {sRef sEst : EuclideanSpace ℝ (Fin N)}
    (hest : restrictSupport supp sEst ≠ restrictSupport supp sRef)
    (hle : ‖restrictSupport supp (sRef - sEst)‖ ≤ ‖restrictSupport supp sRef‖) :
    0 ≤ tsnrDb supp sRef sEst := by
  rw [tsnrDb_def]; exact snrDb_nonneg_of_norm_sub_le hest (by rwa [← restrictSupport_sub])

/-- Scale invariance of `tsnrDb` under nonzero scalar multiplication. -/
theorem tsnrDb_smul {N : ℕ} (supp : Finset (Fin N)) {c : ℝ} (hc : c ≠ 0)
    (sRef sEst : EuclideanSpace ℝ (Fin N)) :
    tsnrDb supp (c • sRef) (c • sEst) = tsnrDb supp sRef sEst := by
  have hsmul : ∀ s : EuclideanSpace ℝ (Fin N),
      restrictSupport supp (c • s) = c • restrictSupport supp s := fun s ↦ by
    ext n; simp only [restrictSupport_apply, PiLp.smul_apply, smul_eq_mul]; split_ifs <;> ring
  rw [tsnrDb_def, hsmul sRef, hsmul sEst, snrDb_smul hc, ← tsnrDb_def]

end SnrMetrics

/-! ### Benchmark and Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete `Fin 2` non-vacuity and benchmark witness verifying exact zero-padded convolution,
data-fidelity evaluation, strict positivity of safeguarded Lipschitz constants, and positive
SNR/TSNR on a sparse spike signal. -/
theorem exists_nontrivial_convolution_and_snr_witness :
    let s : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 2
    let π : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, (1 / 2 : ℝ)]
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
    let H : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      beadsHighPass (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    let sEst : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    convZeroPad π s = y ∧
      dataFidelity H y s π = 0 ∧
      0 < lipConst1 1 H π ∧
      0 < lipConst2 2 1 H s ∧
      0 < snrDb s sEst ∧
      0 < tsnrDb (signalSupport s) s sEst := by
  dsimp only
  set s : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 2
  set π : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, (1 / 2 : ℝ)]
  set y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
  set H : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    beadsHighPass (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
  set sEst : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hconv : convZeroPad π s = y := by
    ext i; fin_cases i <;> simp [convZeroPad_apply, Fin.sum_univ_two, π, s, y]
  have hfid : dataFidelity H y s π = 0 := by
    rw [dataFidelity_def, hconv, sub_self, map_zero, norm_zero]; norm_num
  have hsub : s - sEst = EuclideanSpace.single 0 1 := by
    ext i; (fin_cases i <;> simp [s, sEst]); norm_num
  have hne : sEst ≠ s := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [s, sEst] at h0
  have hlt : ‖s - sEst‖ < ‖s‖ := by rw [hsub]; simp [s, PiLp.norm_single]
  have hsnr : 0 < snrDb s sEst := snrDb_pos_of_norm_sub_lt hne hlt
  have hsupp : signalSupport s = {0} := by ext i; fin_cases i <;> simp [s]
  have htsnr : 0 < tsnrDb (signalSupport s) s sEst := by
    rw [tsnrDb_def, restrictSupport_signalSupport]
    have hest_supp : restrictSupport (signalSupport s) sEst = sEst := by
      ext i; rw [restrictSupport_apply, hsupp]; fin_cases i <;> simp [sEst]
    rw [hest_supp]; exact hsnr
  exact ⟨hconv, hfid, lipConst1_pos zero_lt_one H π, lipConst2_pos 2 zero_lt_one H s, hsnr, htsnr⟩

end Witnesses

end Papers.arxiv_2301_01514

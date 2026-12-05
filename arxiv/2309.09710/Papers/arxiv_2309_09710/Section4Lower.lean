module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Y. V. Semenova, S. G. Solodky, "About
   optimization of methods for mixed derivatives of bivariate functions", arXiv:2309.09710,
   https://arxiv.org/abs/2309.09710v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2309_09710/README.md.
-/

public import Papers.arxiv_2309_09710.Operators

import Mathlib.Analysis.PSeries

/-!
# Lower Bounds for the Minimal Radius of Galerkin Information

Formalizes Section 4 of Y. V. Semenova and S. G. Solodky,
*About optimization of methods for mixed derivatives of bivariate functions*
(`main.tex`, `arXiv:2309.09710v1`), establishing sharp power-scale
lower bounds for the minimal radius of Galerkin information
$R^{(r_1, r_2)}_{N, \delta}(L^\mu_{s, 2}, C, \ell_p)$ and
$R^{(r_1, r_2)}_{N, \delta}(L^\mu_{s, 2}, L_2, \ell_p)$.

## Main declarations

* **Lower-bound constants**: `tildeC`, `overC`, `doubleOverC`.
* **Theorem 4.1**: `theorem_th5_1`, proving
  $R^{(r_1, r_2)}_{N, \delta}(L^\mu_{s, 2}, C, \ell_p) \ge
  \frac{\overline{c}}{2} N^{-\mu + 2r_1 - 1/s + 3/2}$ for $N \ge \max\{r_1, (r_2^\mu \delta /
  \widetilde{c})^{-1/(\mu + 1/s - 1/p)}\}$.
* **Theorem 4.3**: `theorem_th5_4`, proving
  $R^{(r_1, r_2)}_{N, \delta}(L^\mu_{s, 2}, L_2, \ell_p) \ge
  \overline{\overline{c}}\, N^{-\mu + 2r_1 - 1/s + 1/2}$ for $N \ge \max\{r_1, (r_2^\mu \delta /
  \widetilde{c})^{-1/(\mu + 1/s - 1/p)}\}$.
* **Printed $N$-threshold counterexample**: `th5_1_th5_4_printed_n_ge_counterexample`, showing
  that both lower bounds fail when $1 \le N < r_1$ even if the printed threshold
  $N \ge (r_2^\mu \delta / \widetilde{c})^{-1/(\mu + 1/s - 1/p)}$ holds.

## Source correspondence

* `main.tex`, Section 4 (lines 1187–1566):
  - Auxiliary normalization constant $\widetilde{c} = (1 + 4^{s\mu})^{-1/s}$ (line 1215): `tildeC`.
  - Uniform-metric lower-bound constant $\overline{c}$ (line 1251) and Theorem 4.1 `\label{Th5.1}`
    (lines 1297–1304): `overC`, `theorem_th5_1`.
  - Integral-metric lower-bound constant $\overline{\overline{c}}$ (line 1468) and Theorem 4.3
    `\label{Th5.4}` (lines 1462–1469): `doubleOverC`, `theorem_th5_4`.
  - Counterexample to the printed $N$-threshold omitting $N \ge r_1$ in `\label{Th5.1}` and
    `\label{Th5.4}`: `th5_1_th5_4_printed_n_ge_counterexample`.

## Formalization notes

* In `main.tex`, Theorems 4.1 (`\label{Th5.1}`, lines 1297–1304) and
  4.3 (`\label{Th5.4}`, lines 1462–1469) state the sample-size condition
  $N \ge (r_2^\mu \delta / \widetilde{c})^{-1/(\mu + 1/s - 1/p)}$ without requiring $N \ge r_1$
  (used in the proofs so that $\{N + r_1, \dots, 3N + r_1\} \subseteq [1, 4N]$ and low-degree
  Legendre derivatives do not vanish). When $1 \le N < r_1$ (for instance $r_1 = 5$, $r_2 = 1$,
  $N = 1$, $s = 2$, $p = 2$, $\delta = 1/2$, and large $\mu \in \mathbb{N}$), the printed
  threshold holds while both minimal Galerkin radii are $O(5^{-\mu})$ (via $\Omega = \emptyset$,
  $\psi = 0$) and strictly below the printed lower bounds, which are $\Omega(4^{-\mu})$
  (`th5_1_th5_4_printed_n_ge_counterexample`). Both `theorem_th5_1` and `theorem_th5_4` incorporate
  the sharp repair $N \ge r_1$.
-/

public section

noncomputable section

open Finset MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2309_09710

/-! ### 1. Lower-Bound Constants -/

/-- Auxiliary normalization constant $\widetilde{c} = (1 + 4^{s\mu})^{-1/s}$ used in the
extremal test functions $f_1, f_2$ of Section 4. -/
def tildeC (_r₂ : ℕ) (s μ : ℝ) : ℝ :=
  (1 + (4 : ℝ) ^ (s * μ)) ^ (-(1 / s))

theorem tildeC_def (r₂ : ℕ) (s μ : ℝ) :
    tildeC r₂ s μ = (1 + (4 : ℝ) ^ (s * μ)) ^ (-(1 / s)) := by
  rfl

/-- Uniform-metric lower-bound constant
$\overline{c} = \frac{\widetilde{c}\sqrt{r_2 + 1/2}}{2^{r_1 + r_2} r_2^\mu}
\frac{(2r_2)!}{r_1! r_2!}$ in Theorem 4.1. -/
def overC (r₁ r₂ : ℕ) (s μ : ℝ) : ℝ :=
  tildeC r₂ s μ * Real.sqrt ((r₂ : ℝ) + 1 / 2) / ((2 : ℝ) ^ (r₁ + r₂) * (r₂ : ℝ) ^ μ) *
    (((2 * r₂).factorial : ℝ) / ((r₁.factorial : ℝ) * (r₂.factorial : ℝ)))

theorem overC_def (r₁ r₂ : ℕ) (s μ : ℝ) :
    overC r₁ r₂ s μ =
      tildeC r₂ s μ * Real.sqrt ((r₂ : ℝ) + 1 / 2) / ((2 : ℝ) ^ (r₁ + r₂) * (r₂ : ℝ) ^ μ) *
        (((2 * r₂).factorial : ℝ) / ((r₁.factorial : ℝ) * (r₂.factorial : ℝ))) := by
  rfl

/-- Integral-metric lower-bound constant
$\overline{\overline{c}} = \frac{\widetilde{c}\sqrt{r_2 + 1/2}}{2^{3r_1 + r_2 - 3/2} r_2^\mu}
\frac{(2r_2)!}{(r_1 - 1)! r_2!}$ in Theorem 4.3. -/
def doubleOverC (r₁ r₂ : ℕ) (s μ : ℝ) : ℝ :=
  tildeC r₂ s μ * Real.sqrt ((r₂ : ℝ) + 1 / 2) /
      ((2 : ℝ) ^ (3 * r₁ + r₂) * (2 : ℝ) ^ (-(3 / 2 : ℝ)) * (r₂ : ℝ) ^ μ) *
    (((2 * r₂).factorial : ℝ) / (((r₁ - 1).factorial : ℝ) * (r₂.factorial : ℝ)))

theorem doubleOverC_def (r₁ r₂ : ℕ) (s μ : ℝ) :
    doubleOverC r₁ r₂ s μ =
      tildeC r₂ s μ * Real.sqrt ((r₂ : ℝ) + 1 / 2) /
          ((2 : ℝ) ^ (3 * r₁ + r₂) * (2 : ℝ) ^ (-(3 / 2 : ℝ)) * (r₂ : ℝ) ^ μ) *
        (((2 * r₂).factorial : ℝ) / (((r₁ - 1).factorial : ℝ) * (r₂.factorial : ℝ))) := by
  rfl

private lemma tildeC_pos (r₂ : ℕ) (s μ : ℝ) : 0 < tildeC r₂ s μ := by
  rw [tildeC_def]
  exact Real.rpow_pos_of_pos (by positivity) _

private lemma tildeC_le_one {s : ℝ} (hs : 0 < s) (μ : ℝ) : tildeC 0 s μ ≤ 1 := by
  rw [tildeC_def]
  have hbase : (1 : ℝ) ≤ 1 + (4 : ℝ) ^ (s * μ) := by
    linarith [show (0 : ℝ) ≤ (4 : ℝ) ^ (s * μ) by positivity]
  have hexp : -(1 / s) ≤ 0 := neg_nonpos.mpr (one_div_nonneg.mpr hs.le)
  exact (Real.rpow_le_rpow_of_nonpos zero_lt_one hbase hexp).trans_eq (Real.one_rpow _)

/-! ### 2. Extremal Test Functions and Shared Perturbation/Information Properties -/

private lemma exists_avoiding_finset {r₁ r₂ N : ℕ} {Ω : Finset (ℕ × ℕ)} (hcard : Ω.card ≤ N) :
    ∃ S' : Finset ℕ, S'.card = N ∧
      ∀ k ∈ S', N + r₁ ≤ k ∧ k ≤ 3 * N + r₁ ∧ (k, r₂) ∉ Ω := by
  let I : Finset ℕ := Finset.Icc (N + r₁) (3 * N + r₁)
  let bad : Finset ℕ := Ω.image Prod.fst
  have hbad : bad.card ≤ N := (Finset.card_image_le).trans hcard
  have hI : I.card = 2 * N + 1 := by
    simp only [I, Nat.card_Icc]
    omega
  have havail : N ≤ (I \ bad).card := by
    have hdiff := Finset.le_card_sdiff bad I
    omega
  obtain ⟨S', hsub, hScard⟩ := Finset.exists_subset_card_eq havail
  refine ⟨S', hScard, fun k hk ↦ ?_⟩
  have hmem := Finset.mem_sdiff.mp (hsub hk)
  have hIcc := Finset.mem_Icc.mp hmem.1
  refine ⟨hIcc.1, hIcc.2, fun hΩ ↦ hmem.2 ?_⟩
  exact Finset.mem_image.mpr ⟨(k, r₂), hΩ, rfl⟩

private def lowerTestS1 (r₂ : ℕ) (S' : Finset ℕ) : Finset (ℕ × ℕ) :=
  insert (0, 0) (S'.image (fun k ↦ (k, r₂)))

private def lowerTestCoeff1 (r₂ N : ℕ) (s μ : ℝ) (ij : ℕ × ℕ) : ℝ :=
  if ij = (0, 0) then tildeC r₂ s μ
  else tildeC r₂ s μ * (N : ℝ) ^ (-μ - 1 / s) * (r₂ : ℝ) ^ (-μ)

private def lowerTestF2 (r₂ : ℕ) (s μ : ℝ) : L2Square :=
  ofFinsetCoeffs {(0, 0)} (fun _ ↦ tildeC r₂ s μ)

private def lowerTestF1 (r₂ N : ℕ) (s μ : ℝ) (S' : Finset ℕ) : L2Square :=
  ofFinsetCoeffs (lowerTestS1 r₂ S') (lowerTestCoeff1 r₂ N s μ)

private lemma zero_zero_not_mem_image_r₂ {r₂ : ℕ} (hr₂ : 1 ≤ r₂) (S' : Finset ℕ) :
    (0, 0) ∉ S'.image (fun k ↦ (k, r₂)) := by
  simp only [Finset.mem_image, Prod.mk.injEq, not_exists, not_and]
  intro _ _ h0
  omega

private lemma inMixedSmoothBall_lowerTestF2 {r₂ : ℕ} {s μ : ℝ} (hs : 1 ≤ s) :
    InMixedSmoothBall s μ (lowerTestF2 r₂ s μ) := by
  have hs_pos : 0 < s := by linarith
  rw [inMixedSmoothBall_def]
  refine ⟨memMixedSmoothSpace_ofFinsetCoeffs hs_pos μ _ _, ?_⟩
  have hpow : (mixedSmoothNorm s μ (lowerTestF2 r₂ s μ)) ^ s = (tildeC r₂ s μ) ^ s := by
    rw [lowerTestF2, mixedSmoothNorm_ofFinsetCoeffs_rpow hs_pos, Finset.sum_singleton,
      mixedWeight_zero_zero, Real.one_rpow, one_mul, abs_of_pos (tildeC_pos r₂ s μ)]
  have hle1 : (mixedSmoothNorm s μ (lowerTestF2 r₂ s μ)) ^ s ≤ 1 := by
    rw [hpow]
    calc (tildeC r₂ s μ) ^ s ≤ (1 : ℝ) ^ s :=
          Real.rpow_le_rpow (tildeC_pos r₂ s μ).le (tildeC_le_one hs_pos μ) hs_pos.le
      _ = 1 := Real.one_rpow s
  calc mixedSmoothNorm s μ (lowerTestF2 r₂ s μ)
      = ((mixedSmoothNorm s μ (lowerTestF2 r₂ s μ)) ^ s) ^ (1 / s) := by
        rw [← Real.rpow_mul (mixedSmoothNorm_nonneg s μ _), mul_one_div_cancel hs_pos.ne',
          Real.rpow_one]
    _ ≤ (1 : ℝ) ^ (1 / s) :=
        Real.rpow_le_rpow (Real.rpow_nonneg (mixedSmoothNorm_nonneg s μ _) _) hle1
          (one_div_nonneg.mpr hs_pos.le)
    _ = 1 := Real.one_rpow _

private lemma inMixedSmoothBall_lowerTestF1 {r₁ r₂ N : ℕ} {s μ : ℝ} (hs : 1 ≤ s)
    (hμ : 0 < μ) (hr₂ : 1 ≤ r₂) (hr : r₂ ≤ r₁) (hNr₁ : r₁ ≤ N) {S' : Finset ℕ}
    (hScard : S'.card = N) (hS : ∀ k ∈ S', N + r₁ ≤ k ∧ k ≤ 3 * N + r₁) :
    InMixedSmoothBall s μ (lowerTestF1 r₂ N s μ S') := by
  have hs_pos : 0 < s := by linarith
  have hr₂_pos : (0 : ℝ) < r₂ := Nat.cast_pos.mpr hr₂
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have htc_pos : 0 < tildeC r₂ s μ := tildeC_pos r₂ s μ
  rw [inMixedSmoothBall_def]
  refine ⟨memMixedSmoothSpace_ofFinsetCoeffs hs_pos μ _ _, ?_⟩
  have hpow_le : (mixedSmoothNorm s μ (lowerTestF1 r₂ N s μ S')) ^ s ≤ 1 := by
    rw [lowerTestF1, mixedSmoothNorm_ofFinsetCoeffs_rpow hs_pos, lowerTestS1,
      Finset.sum_insert (zero_zero_not_mem_image_r₂ hr₂ S'),
      Finset.sum_image (fun a _ b _ hab ↦ (Prod.mk.inj hab).1)]
    have h0 : (mixedWeight (0, 0).1 (0, 0).2) ^ (s * μ) *
        |lowerTestCoeff1 r₂ N s μ (0, 0)| ^ s = (tildeC r₂ s μ) ^ s := by
      simp [lowerTestCoeff1, abs_of_pos htc_pos]
    rw [h0]
    have hterm_le : ∀ k ∈ S',
        (mixedWeight (k, r₂).1 (k, r₂).2) ^ (s * μ) *
            |lowerTestCoeff1 r₂ N s μ (k, r₂)| ^ s ≤
          (tildeC r₂ s μ) ^ s * (4 : ℝ) ^ (s * μ) * (N : ℝ) ^ (-1 : ℝ) := by
      intro k hk
      obtain ⟨hk_lo, hk_hi⟩ := hS k hk
      have hk1 : 1 ≤ k := by omega
      have hne : (k, r₂) ≠ (0, 0) := by simp [show r₂ ≠ 0 by omega]
      dsimp only [lowerTestCoeff1]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, mixedWeight_eq_mul hk1 hr₂,
        abs_of_pos (by positivity),
        Real.mul_rpow (Nat.cast_nonneg k) hr₂_pos.le,
        Real.mul_rpow (mul_nonneg htc_pos.le (Real.rpow_nonneg hN_pos.le _))
          (Real.rpow_nonneg hr₂_pos.le _),
        Real.mul_rpow htc_pos.le (Real.rpow_nonneg hN_pos.le _),
        ← Real.rpow_mul hr₂_pos.le, ← Real.rpow_mul hN_pos.le]
      have hr₂_cancel : (r₂ : ℝ) ^ (s * μ) * (r₂ : ℝ) ^ (-μ * s) = 1 := by
        rw [← Real.rpow_add hr₂_pos, show s * μ + -μ * s = 0 by ring, Real.rpow_zero]
      have hk_le : (k : ℝ) ^ (s * μ) ≤ (4 : ℝ) ^ (s * μ) * (N : ℝ) ^ (s * μ) := by
        have hk4 : (k : ℝ) ≤ 4 * (N : ℝ) := by
          exact_mod_cast (by omega : k ≤ 4 * N)
        calc (k : ℝ) ^ (s * μ)
            ≤ (4 * (N : ℝ)) ^ (s * μ) :=
              Real.rpow_le_rpow (Nat.cast_nonneg k) hk4 (mul_nonneg hs_pos.le hμ.le)
          _ = (4 : ℝ) ^ (s * μ) * (N : ℝ) ^ (s * μ) :=
              Real.mul_rpow (by positivity) hN_pos.le
      have hN_exp : (N : ℝ) ^ (s * μ) * (N : ℝ) ^ ((-μ - 1 / s) * s) = (N : ℝ) ^ (-1 : ℝ) := by
        rw [← Real.rpow_add hN_pos]
        congr 1
        field_simp [hs_pos.ne']
        ring
      calc (k : ℝ) ^ (s * μ) * (r₂ : ℝ) ^ (s * μ) *
            ((tildeC r₂ s μ) ^ s * (N : ℝ) ^ ((-μ - 1 / s) * s) * (r₂ : ℝ) ^ (-μ * s))
          = (tildeC r₂ s μ) ^ s * ((k : ℝ) ^ (s * μ) * (N : ℝ) ^ ((-μ - 1 / s) * s)) *
              ((r₂ : ℝ) ^ (s * μ) * (r₂ : ℝ) ^ (-μ * s)) := by ring
        _ = (tildeC r₂ s μ) ^ s * ((k : ℝ) ^ (s * μ) * (N : ℝ) ^ ((-μ - 1 / s) * s)) := by
            rw [hr₂_cancel, mul_one]
        _ ≤ (tildeC r₂ s μ) ^ s *
              (((4 : ℝ) ^ (s * μ) * (N : ℝ) ^ (s * μ)) * (N : ℝ) ^ ((-μ - 1 / s) * s)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hk_le (Real.rpow_nonneg hN_pos.le _)) (by positivity)
        _ = (tildeC r₂ s μ) ^ s * (4 : ℝ) ^ (s * μ) *
              ((N : ℝ) ^ (s * μ) * (N : ℝ) ^ ((-μ - 1 / s) * s)) := by ring
        _ = (tildeC r₂ s μ) ^ s * (4 : ℝ) ^ (s * μ) * (N : ℝ) ^ (-1 : ℝ) := by rw [hN_exp]
    have hsum_le :
        (∑ k ∈ S', (mixedWeight (k, r₂).1 (k, r₂).2) ^ (s * μ) *
            |lowerTestCoeff1 r₂ N s μ (k, r₂)| ^ s) ≤
          (tildeC r₂ s μ) ^ s * (4 : ℝ) ^ (s * μ) := by
      calc (∑ k ∈ S', (mixedWeight (k, r₂).1 (k, r₂).2) ^ (s * μ) *
              |lowerTestCoeff1 r₂ N s μ (k, r₂)| ^ s)
          ≤ ∑ _k ∈ S', (tildeC r₂ s μ) ^ s * (4 : ℝ) ^ (s * μ) * (N : ℝ) ^ (-1 : ℝ) :=
            Finset.sum_le_sum hterm_le
        _ = (N : ℝ) * ((tildeC r₂ s μ) ^ s * (4 : ℝ) ^ (s * μ) * (N : ℝ) ^ (-1 : ℝ)) := by
            rw [Finset.sum_const, hScard, nsmul_eq_mul]
        _ = (tildeC r₂ s μ) ^ s * (4 : ℝ) ^ (s * μ) * ((N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-1 : ℝ)) := by
            rw [Real.rpow_one]; ring
        _ = (tildeC r₂ s μ) ^ s * (4 : ℝ) ^ (s * μ) := by
            rw [← Real.rpow_add hN_pos, add_neg_cancel, Real.rpow_zero, mul_one]
    have htotal : (tildeC r₂ s μ) ^ s * (1 + (4 : ℝ) ^ (s * μ)) = 1 := by
      rw [tildeC_def, ← Real.rpow_mul (by positivity)]
      have h1 : (1 + (4 : ℝ) ^ (s * μ)) ^ (-(1 / s) * s) * (1 + (4 : ℝ) ^ (s * μ)) =
          (1 + (4 : ℝ) ^ (s * μ)) ^ (-(1 / s) * s + 1) := by
        nth_rw 2 [← Real.rpow_one (1 + (4 : ℝ) ^ (s * μ))]
        rw [← Real.rpow_add (by positivity)]
      rw [h1]
      have hexp : -(1 / s) * s + 1 = 0 := by field_simp [hs_pos.ne']; ring
      rw [hexp, Real.rpow_zero]
    linarith
  calc mixedSmoothNorm s μ (lowerTestF1 r₂ N s μ S')
      = ((mixedSmoothNorm s μ (lowerTestF1 r₂ N s μ S')) ^ s) ^ (1 / s) := by
        rw [← Real.rpow_mul (mixedSmoothNorm_nonneg s μ _), mul_one_div_cancel hs_pos.ne',
          Real.rpow_one]
    _ ≤ (1 : ℝ) ^ (1 / s) :=
        Real.rpow_le_rpow (Real.rpow_nonneg (mixedSmoothNorm_nonneg s μ _) _) hpow_le
          (one_div_nonneg.mpr hs_pos.le)
    _ = 1 := Real.one_rpow _

private lemma isPerturbedData_lowerTest {r₁ r₂ N : ℕ} {s μ δ : ℝ} {p : ENNReal}
    (hr₂ : 1 ≤ r₂) (hr : r₂ ≤ r₁) (hμ : 2 * (r₁ : ℝ) - 1 / s + 1 / 2 < μ)
    (hp : 1 ≤ p) (hδ : 0 < δ) (hNr₁ : r₁ ≤ N)
    (hN_thresh : (((r₂ : ℝ) ^ μ * δ / tildeC r₂ s μ) ^
      (-(1 / (μ + 1 / s - (p⁻¹).toReal)))) ≤ (N : ℝ))
    {S' : Finset ℕ} (hScard : S'.card = N) :
    IsPerturbedData p δ (lowerTestF1 r₂ N s μ S')
      (fun ij ↦ fourierLegendreCoeff (lowerTestF2 r₂ s μ) ij.1 ij.2) := by
  rw [isPerturbedData_def]
  have hr₁ : 1 ≤ r₁ := hr₂.trans hr
  have hr₂_pos : (0 : ℝ) < r₂ := Nat.cast_pos.mpr hr₂
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have htc_pos : 0 < tildeC r₂ s μ := tildeC_pos r₂ s μ
  let T : Finset (ℕ × ℕ) := S'.image (fun k ↦ (k, r₂))
  have hT_card : T.card = N := by
    rw [Finset.card_image_of_injective _ (fun a b hab ↦ (Prod.mk.inj hab).1), hScard]
  have hT_ne : T.Nonempty := Finset.card_pos.mp (by omega)
  let c : ℝ := tildeC r₂ s μ * (N : ℝ) ^ (-μ - 1 / s) * (r₂ : ℝ) ^ (-μ)
  have hc_pos : 0 < c := by positivity
  have hdiff : (fun ij : ℕ × ℕ ↦
      fourierLegendreCoeff (lowerTestF1 r₂ N s μ S') ij.1 ij.2 -
        fourierLegendreCoeff (lowerTestF2 r₂ s μ) ij.1 ij.2) =
      fun ij ↦ if ij ∈ T then c else 0 := by
    ext ij
    rw [lowerTestF1, lowerTestF2, fourierLegendreCoeff_ofFinsetCoeffs,
      fourierLegendreCoeff_ofFinsetCoeffs]
    by_cases hij0 : ij = (0, 0)
    · subst hij0
      have hnotT : (0, 0) ∉ T := zero_zero_not_mem_image_r₂ hr₂ S'
      simp [lowerTestS1, lowerTestCoeff1, hnotT]
    · have hnot0 : ij ∉ ({(0, 0)} : Finset (ℕ × ℕ)) := Finset.notMem_singleton.mpr hij0
      simp only [lowerTestS1, Finset.mem_insert, hij0, false_or, hnot0, ↓reduceIte, sub_zero]
      split_ifs with hmem
      · dsimp only [lowerTestCoeff1, c]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hij0
      · rfl
  rw [hdiff, seqLpNorm_finset_indicator hp hT_ne c hc_pos.le, hT_card]
  refine ENNReal.ofReal_le_ofReal ?_
  have hp_inv_le : (p⁻¹).toReal ≤ 1 := by
    have h1 : p⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr hp
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top h1
  have hα_pos : 0 < μ + 1 / s - (p⁻¹).toReal := by
    have hr₁_ge : (1 : ℝ) ≤ r₁ := Nat.one_le_cast.mpr hr₁
    linarith
  let A : ℝ := (r₂ : ℝ) ^ μ * δ / tildeC r₂ s μ
  have hA_pos : 0 < A := by positivity
  have hpow_α : A⁻¹ ≤ (N : ℝ) ^ (μ + 1 / s - (p⁻¹).toReal) := by
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hA_pos.le _) hN_thresh hα_pos.le
    rw [← Real.rpow_mul hA_pos.le, neg_mul, one_div_mul_cancel hα_pos.ne',
      Real.rpow_neg_one] at h1
    exact h1
  have hN_inv : (N : ℝ) ^ (-μ - 1 / s) * (N : ℝ) ^ (p⁻¹).toReal ≤ A := by
    have hprod : (N : ℝ) ^ (-μ - 1 / s) * (N : ℝ) ^ (p⁻¹).toReal =
        ((N : ℝ) ^ (μ + 1 / s - (p⁻¹).toReal))⁻¹ := by
      rw [← Real.rpow_add hN_pos, ← Real.rpow_neg hN_pos.le]
      congr 1; ring
    rw [hprod]
    calc ((N : ℝ) ^ (μ + 1 / s - (p⁻¹).toReal))⁻¹
        ≤ (A⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr hA_pos) hpow_α
      _ = A := inv_inv A
  calc c * (N : ℝ) ^ (p⁻¹).toReal
      = (tildeC r₂ s μ * (r₂ : ℝ) ^ (-μ)) * ((N : ℝ) ^ (-μ - 1 / s) * (N : ℝ) ^ (p⁻¹).toReal) := by
        dsimp only [c]; ring
    _ ≤ (tildeC r₂ s μ * (r₂ : ℝ) ^ (-μ)) * A :=
        mul_le_mul_of_nonneg_left hN_inv (by positivity)
    _ = δ * ((r₂ : ℝ) ^ (-μ) * (r₂ : ℝ) ^ μ) := by
        dsimp only [A]
        field_simp [htc_pos.ne']
    _ = δ := by
        rw [← Real.rpow_add hr₂_pos, neg_add_cancel, Real.rpow_zero, mul_one]

private lemma infoVec_lowerTest_eq {r₁ r₂ N : ℕ} {s μ : ℝ} (hr₁ : 1 ≤ r₁)
    {Ω : Finset (ℕ × ℕ)} (hΩ : IsAdmissibleDomain r₁ r₂ Ω)
    {S' : Finset ℕ} (hS : ∀ k ∈ S', (k, r₂) ∉ Ω) :
    infoVec Ω (fun ij ↦ fourierLegendreCoeff (lowerTestF2 r₂ s μ) ij.1 ij.2) =
      infoVec Ω (fun ij ↦ fourierLegendreCoeff (lowerTestF1 r₂ N s μ S') ij.1 ij.2) := by
  rw [isAdmissibleDomain_def] at hΩ
  ext ⟨ij, hij⟩
  have hij1 : r₁ ≤ ij.1 := (hΩ ij hij).1
  have hij0 : ij ≠ (0, 0) := by
    intro h0
    rw [h0] at hij1
    omega
  have hnotS : ij ∉ S'.image (fun k ↦ (k, r₂)) := by
    simp only [Finset.mem_image, not_exists, not_and]
    intro k hk heq
    exact hS k hk (heq ▸ hij)
  have hnot1 : ij ∉ lowerTestS1 r₂ S' := by
    rw [lowerTestS1, Finset.mem_insert]
    exact not_or.mpr ⟨hij0, hnotS⟩
  rw [infoVec_apply, infoVec_apply, lowerTestF2, lowerTestF1,
    fourierLegendreCoeff_ofFinsetCoeffs, fourierLegendreCoeff_ofFinsetCoeffs,
    ite_eq_right_iff.mpr (fun h ↦ absurd (Finset.mem_singleton.mp h) hij0),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hnot1)]

private lemma mixedDerivC_lowerTestF2 {r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁) (s μ : ℝ) :
    mixedDerivC r₁ r₂ (lowerTestF2 r₂ s μ) = 0 := by
  rw [lowerTestF2, mixedDerivC_ofFinsetCoeffs, Finset.sum_singleton,
    basisDerivC_eq_zero_of_lt (Or.inl (by omega : 0 < r₁)), smul_zero]

private lemma mixedDerivL2_lowerTestF2 {r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁) (s μ : ℝ) :
    mixedDerivL2 r₁ r₂ (lowerTestF2 r₂ s μ) = 0 := by
  rw [lowerTestF2, mixedDerivL2_ofFinsetCoeffs, Finset.sum_singleton,
    basisDerivL2_eq_zero_of_lt (Or.inl (by omega : 0 < r₁)), smul_zero]

private lemma mixedDerivC_lowerTestF1 {r₁ r₂ N : ℕ} (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    (s μ : ℝ) (S' : Finset ℕ) :
    mixedDerivC r₁ r₂ (lowerTestF1 r₂ N s μ S') =
      (tildeC r₂ s μ * (N : ℝ) ^ (-μ - 1 / s) * (r₂ : ℝ) ^ (-μ)) •
        ∑ k ∈ S', basisDerivC r₁ r₂ k r₂ := by
  rw [lowerTestF1, mixedDerivC_ofFinsetCoeffs, lowerTestS1,
    Finset.sum_insert (zero_zero_not_mem_image_r₂ hr₂ S'),
    basisDerivC_eq_zero_of_lt (Or.inl (by omega : 0 < r₁)), smul_zero, zero_add,
    Finset.sum_image (fun a _ b _ hab ↦ (Prod.mk.inj hab).1), Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hne : (k, r₂) ≠ (0, 0) := by simp [show r₂ ≠ 0 by omega]
  dsimp only [lowerTestCoeff1]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]

private lemma mixedDerivL2_lowerTestF1 {r₁ r₂ N : ℕ} (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    (s μ : ℝ) (S' : Finset ℕ) :
    mixedDerivL2 r₁ r₂ (lowerTestF1 r₂ N s μ S') =
      (tildeC r₂ s μ * (N : ℝ) ^ (-μ - 1 / s) * (r₂ : ℝ) ^ (-μ)) •
        ∑ k ∈ S', basisDerivL2 r₁ r₂ k r₂ := by
  rw [lowerTestF1, mixedDerivL2_ofFinsetCoeffs, lowerTestS1,
    Finset.sum_insert (zero_zero_not_mem_image_r₂ hr₂ S'),
    basisDerivL2_eq_zero_of_lt (Or.inl (by omega : 0 < r₁)), smul_zero, zero_add,
    Finset.sum_image (fun a _ b _ hab ↦ (Prod.mk.inj hab).1), Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hne : (k, r₂) ≠ (0, 0) := by simp [show r₂ ≠ 0 by omega]
  dsimp only [lowerTestCoeff1]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]

/-! ### 3. Theorem 4.1: Uniform-Metric Lower Bound -/

private lemma nat_pow_mul_factorial_le_add_factorial (a m : ℕ) :
    a ^ m * a.factorial ≤ (a + m).factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc a ^ (m + 1) * a.factorial
        = a * (a ^ m * a.factorial) := by rw [pow_succ']; ring
      _ ≤ (a + (m + 1)) * (a + m).factorial :=
          Nat.mul_le_mul (by omega) ih
      _ = (a + (m + 1)).factorial := by
          rw [← Nat.add_assoc, Nat.factorial_succ]

private lemma eval_one_iterate_derivative_ge_pow {r₁ N k : ℕ} (hk : N + r₁ ≤ k) :
    Real.sqrt (N : ℝ) * (N : ℝ) ^ (2 * r₁) / ((2 : ℝ) ^ r₁ * (r₁.factorial : ℝ)) ≤
      (Polynomial.derivative^[r₁] (Polynomial.orthonormalLegendre k)).eval 1 := by
  rw [Polynomial.iterate_derivative_orthonormalLegendre_eval_one (by omega : r₁ ≤ k)]
  have hsqrt : Real.sqrt (N : ℝ) ≤ Real.sqrt ((k : ℝ) + 1 / 2) := by
    refine Real.sqrt_le_sqrt ?_
    have hkN : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : N ≤ k)
    linarith
  have hfac_nat : N ^ (2 * r₁) * (k - r₁).factorial ≤ (k + r₁).factorial := by
    have h1 : N ^ (2 * r₁) * (k - r₁).factorial ≤ (k - r₁) ^ (2 * r₁) * (k - r₁).factorial :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
    have h2 : (k - r₁) ^ (2 * r₁) * (k - r₁).factorial ≤ (k - r₁ + 2 * r₁).factorial :=
      nat_pow_mul_factorial_le_add_factorial (k - r₁) (2 * r₁)
    have hsub : k - r₁ + 2 * r₁ = k + r₁ := by omega
    rw [hsub] at h2
    exact h1.trans h2
  have hfac : (N : ℝ) ^ (2 * r₁) ≤ ((k + r₁).factorial : ℝ) / ((k - r₁).factorial : ℝ) := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast hfac_nat
  calc Real.sqrt (N : ℝ) * (N : ℝ) ^ (2 * r₁) / ((2 : ℝ) ^ r₁ * (r₁.factorial : ℝ))
      ≤ Real.sqrt ((k : ℝ) + 1 / 2) * (((k + r₁).factorial : ℝ) / ((k - r₁).factorial : ℝ)) /
          ((2 : ℝ) ^ r₁ * (r₁.factorial : ℝ)) := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul hsqrt hfac (by positivity) (by positivity)
    _ = Real.sqrt ((k : ℝ) + 1 / 2) * ((k + r₁).factorial : ℝ) /
          ((2 : ℝ) ^ r₁ * (r₁.factorial : ℝ) * ((k - r₁).factorial : ℝ)) := by
        ring

private lemma norm_mixedDerivC_lowerTest_sub_ge {r₁ r₂ N : ℕ} {s μ : ℝ}
    (hr₂ : 1 ≤ r₂) (hr : r₂ ≤ r₁) (hNr₁ : r₁ ≤ N) {S' : Finset ℕ} (hScard : S'.card = N)
    (hS : ∀ k ∈ S', N + r₁ ≤ k ∧ k ≤ 3 * N + r₁) :
    overC r₁ r₂ s μ * (N : ℝ) ^ (-μ + 2 * (r₁ : ℝ) - 1 / s + 3 / 2) ≤
      ‖mixedDerivC r₁ r₂ (lowerTestF1 r₂ N s μ S') -
        mixedDerivC r₁ r₂ (lowerTestF2 r₂ s μ)‖ := by
  have hr₁ : 1 ≤ r₁ := hr₂.trans hr
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hr₂_pos : (0 : ℝ) < r₂ := Nat.cast_pos.mpr hr₂
  have htc_pos : 0 < tildeC r₂ s μ := tildeC_pos r₂ s μ
  rw [mixedDerivC_lowerTestF2 hr₁, sub_zero, mixedDerivC_lowerTestF1 hr₁ hr₂]
  let onePt : UnitSquare := ⟨(1, 1), ⟨by norm_num, by norm_num⟩⟩
  have hterm_ge : ∀ k ∈ S',
      (Real.sqrt ((r₂ : ℝ) + 1 / 2) / (2 : ℝ) ^ (r₁ + r₂) *
          (((2 * r₂).factorial : ℝ) / ((r₁.factorial : ℝ) * (r₂.factorial : ℝ)))) *
        (Real.sqrt (N : ℝ) * (N : ℝ) ^ (2 * r₁)) ≤
      basisDerivC r₁ r₂ k r₂ onePt := by
    intro k hk
    rw [basisDerivC_apply, Polynomial.eval_iterate_derivative_orthonormalLegendre_self r₂ 1]
    have hk1 := eval_one_iterate_derivative_ge_pow (hS k hk).1
    calc (Real.sqrt ((r₂ : ℝ) + 1 / 2) / (2 : ℝ) ^ (r₁ + r₂) *
            (((2 * r₂).factorial : ℝ) / ((r₁.factorial : ℝ) * (r₂.factorial : ℝ)))) *
          (Real.sqrt (N : ℝ) * (N : ℝ) ^ (2 * r₁))
        = (Real.sqrt (N : ℝ) * (N : ℝ) ^ (2 * r₁) / ((2 : ℝ) ^ r₁ * (r₁.factorial : ℝ))) *
            (Real.sqrt ((r₂ : ℝ) + 1 / 2) / (2 : ℝ) ^ r₂ *
              ((2 * r₂).factorial : ℝ) / (r₂.factorial : ℝ)) := by
          rw [pow_add]; ring
      _ ≤ (Polynomial.derivative^[r₁] (Polynomial.orthonormalLegendre k)).eval 1 *
            (Real.sqrt ((r₂ : ℝ) + 1 / 2) / (2 : ℝ) ^ r₂ *
              ((2 * r₂).factorial : ℝ) / (r₂.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_right hk1 (by positivity)
  have hsum_ge :
      (N : ℝ) * (Real.sqrt ((r₂ : ℝ) + 1 / 2) / (2 : ℝ) ^ (r₁ + r₂) *
          (((2 * r₂).factorial : ℝ) / ((r₁.factorial : ℝ) * (r₂.factorial : ℝ)))) *
        (Real.sqrt (N : ℝ) * (N : ℝ) ^ (2 * r₁)) ≤
      (∑ k ∈ S', basisDerivC r₁ r₂ k r₂) onePt := by
    rw [ContinuousMap.coe_sum, Finset.sum_apply]
    calc (N : ℝ) * (Real.sqrt ((r₂ : ℝ) + 1 / 2) / (2 : ℝ) ^ (r₁ + r₂) *
            (((2 * r₂).factorial : ℝ) / ((r₁.factorial : ℝ) * (r₂.factorial : ℝ)))) *
          (Real.sqrt (N : ℝ) * (N : ℝ) ^ (2 * r₁))
        = ∑ _k ∈ S',
            (Real.sqrt ((r₂ : ℝ) + 1 / 2) / (2 : ℝ) ^ (r₁ + r₂) *
              (((2 * r₂).factorial : ℝ) / ((r₁.factorial : ℝ) * (r₂.factorial : ℝ)))) *
            (Real.sqrt (N : ℝ) * (N : ℝ) ^ (2 * r₁)) := by
          rw [Finset.sum_const, hScard, nsmul_eq_mul]; ring
      _ ≤ ∑ k ∈ S', basisDerivC r₁ r₂ k r₂ onePt := Finset.sum_le_sum hterm_ge
  have hN_pow :
      (N : ℝ) ^ (-μ - 1 / s) * ((N : ℝ) * (Real.sqrt (N : ℝ) * (N : ℝ) ^ (2 * r₁))) =
        (N : ℝ) ^ (-μ + 2 * (r₁ : ℝ) - 1 / s + 3 / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (N : ℝ) (2 * r₁), Nat.cast_mul, Nat.cast_ofNat]
    nth_rw 2 [← Real.rpow_one (N : ℝ)]
    rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
    congr 1; ring
  have hpt_le :
      overC r₁ r₂ s μ * (N : ℝ) ^ (-μ + 2 * (r₁ : ℝ) - 1 / s + 3 / 2) ≤
        ((tildeC r₂ s μ * (N : ℝ) ^ (-μ - 1 / s) * (r₂ : ℝ) ^ (-μ)) •
          ∑ k ∈ S', basisDerivC r₁ r₂ k r₂) onePt := by
    rw [ContinuousMap.smul_apply, smul_eq_mul]
    calc overC r₁ r₂ s μ * (N : ℝ) ^ (-μ + 2 * (r₁ : ℝ) - 1 / s + 3 / 2)
        = (tildeC r₂ s μ * (N : ℝ) ^ (-μ - 1 / s) * (r₂ : ℝ) ^ (-μ)) *
            ((N : ℝ) * (Real.sqrt ((r₂ : ℝ) + 1 / 2) / (2 : ℝ) ^ (r₁ + r₂) *
              (((2 * r₂).factorial : ℝ) / ((r₁.factorial : ℝ) * (r₂.factorial : ℝ)))) *
              (Real.sqrt (N : ℝ) * (N : ℝ) ^ (2 * r₁))) := by
          rw [overC_def, ← hN_pow, Real.rpow_neg hr₂_pos.le]
          ring
      _ ≤ (tildeC r₂ s μ * (N : ℝ) ^ (-μ - 1 / s) * (r₂ : ℝ) ^ (-μ)) *
            (∑ k ∈ S', basisDerivC r₁ r₂ k r₂) onePt :=
          mul_le_mul_of_nonneg_left hsum_ge (by positivity)
  refine hpt_le.trans ((le_abs_self _).trans ?_)
  rw [← Real.norm_eq_abs]
  exact ContinuousMap.norm_coe_le_norm _ onePt

/-- **Theorem 4.1**: Lower bound for the minimal radius of Galerkin information
$R^{(r_1, r_2)}_{N, \delta}(L^\mu_{s, 2}, C, \ell_p)$ in the uniform metric $C(Q)$: for
$1 \le s < \infty$, $1 \le r_2 \le r_1$, $\mu > 2r_1 - 1/s + 3/2$, $1 \le p \le \infty$, and
$N \ge \max\{r_1, (r_2^\mu \delta / \widetilde{c})^{-1/(\mu + 1/s - 1/p)}\}$,
$$R^{(r_1, r_2)}_{N, \delta}(L^\mu_{s, 2}, C, \ell_p) \ge
\frac{\overline{c}}{2} N^{-\mu + 2r_1 - 1/s + 3/2}.$$ -/
theorem theorem_th5_1 {r₁ r₂ N : ℕ} {s μ δ : ℝ} {p : ENNReal}
    (hs : 1 ≤ s) (hr₂ : 1 ≤ r₂) (hr : r₂ ≤ r₁)
    (hμ : 2 * (r₁ : ℝ) - 1 / s + 3 / 2 < μ) (hp : 1 ≤ p) (hδ : 0 < δ)
    (hNr₁ : r₁ ≤ N)
    (hN_thresh : (((r₂ : ℝ) ^ μ * δ / tildeC r₂ s μ) ^
      (-(1 / (μ + 1 / s - (p⁻¹).toReal)))) ≤ (N : ℝ)) :
    ENNReal.ofReal ((overC r₁ r₂ s μ / 2) * (N : ℝ) ^ (-μ + 2 * (r₁ : ℝ) - 1 / s + 3 / 2)) ≤
      minimalGalerkinRadiusC r₁ r₂ N s μ p δ := by
  have hr₁ : 1 ≤ r₁ := hr₂.trans hr
  have hμ_pos : 0 < μ := by
    have hr₁_ge : (1 : ℝ) ≤ r₁ := Nat.one_le_cast.mpr hr₁
    have hs_inv : 1 / s ≤ 1 := div_le_one_of_le₀ hs (by linarith)
    linarith
  have hμ_l2 : 2 * (r₁ : ℝ) - 1 / s + 1 / 2 < μ := by linarith
  rw [minimalGalerkinRadiusC_def]
  refine le_iInf fun Ω ↦ le_iInf fun hΩ ↦ le_iInf fun hcard ↦ le_iInf fun ψ ↦ ?_
  obtain ⟨S', hScard, hS⟩ := exists_avoiding_finset (r₁ := r₁) (r₂ := r₂) hcard
  have hf₁ := inMixedSmoothBall_lowerTestF1 hs hμ_pos hr₂ hr hNr₁ hScard
    (fun k hk ↦ ⟨(hS k hk).1, (hS k hk).2.1⟩)
  have hf₂ := inMixedSmoothBall_lowerTestF2 (r₂ := r₂) (μ := μ) hs
  have hp₁ := isPerturbedData_lowerTest hr₂ hr hμ_l2 hp hδ hNr₁ hN_thresh hScard
  have hp₂ := isPerturbedData_symm hp₁
  have hinfo := infoVec_lowerTest_eq (N := N) (s := s) (μ := μ) hr₁ hΩ (fun k hk ↦ (hS k hk).2.2)
  have hdiam := norm_mixedDerivC_lowerTest_sub_ge (s := s) (μ := μ) hr₂ hr hNr₁ hScard
    (fun k hk ↦ ⟨(hS k hk).1, (hS k hk).2.1⟩)
  have hhalf : (overC r₁ r₂ s μ / 2) * (N : ℝ) ^ (-μ + 2 * (r₁ : ℝ) - 1 / s + 3 / 2) ≤
      ‖mixedDerivC r₁ r₂ (lowerTestF1 r₂ N s μ S') -
        mixedDerivC r₁ r₂ (lowerTestF2 r₂ s μ)‖ / 2 := by
    linarith
  exact (ENNReal.ofReal_le_ofReal hhalf).trans
    (half_norm_sub_le_algorithmErrorC ψ hf₁ hf₂ hp₁ hp₂ hinfo)

/-! ### 4. Theorem 4.3: Integral-Metric Lower Bound -/

private lemma exists_parity_subset {S' : Finset ℕ} {N : ℕ} (hScard : S'.card = N) :
    ∃ (b : ℕ) (S_par : Finset ℕ), S_par ⊆ S' ∧ N ≤ 2 * S_par.card ∧
      ∀ k ∈ S_par, k % 2 = b := by
  let S_even := S'.filter (fun k ↦ k % 2 = 0)
  let S_odd := S'.filter (fun k ↦ ¬k % 2 = 0)
  have hsum : S_even.card + S_odd.card = N := by
    rw [← hScard]
    exact Finset.card_filter_add_card_filter_not (fun k ↦ k % 2 = 0)
  by_cases he : N ≤ 2 * S_even.card
  · refine ⟨0, S_even, Finset.filter_subset _ _, he, fun k hk ↦ ?_⟩
    exact (Finset.mem_filter.mp hk).2
  · refine ⟨1, S_odd, Finset.filter_subset _ _, by omega, fun k hk ↦ ?_⟩
    have hne := (Finset.mem_filter.mp hk).2
    omega

private lemma sum_range_two_mul_add_half (K : ℕ) :
    (∑ j ∈ Finset.range K, (2 * (j : ℝ) + 1 / 2)) = (K : ℝ) ^ 2 - (K : ℝ) / 2 := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    ring

private lemma sum_range_two_mul_add_three_halves (K : ℕ) :
    (∑ j ∈ Finset.range K, (2 * (j : ℝ) + 3 / 2)) = (K : ℝ) ^ 2 + (K : ℝ) / 2 := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    ring

private lemma sum_filtered_half_ge (M p₀ : ℕ) :
    (M : ℝ) ^ 2 / 4 ≤
      ∑ l ∈ (Finset.range (M + 1)).filter (fun l ↦ l % 2 = p₀ % 2), ((l : ℝ) + 1 / 2) := by
  let L := (Finset.range (M + 1)).filter (fun l ↦ l % 2 = p₀ % 2)
  rcases Nat.mod_two_eq_zero_or_one p₀ with hp | hp
  · let K := M / 2 + 1
    have hsub : (Finset.range K).image (fun j : ℕ ↦ 2 * j) ⊆ L := by
      intro l hl
      rcases Finset.mem_image.mp hl with ⟨j, hj, rfl⟩
      have hjK : j < K := Finset.mem_range.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
    have himg : (∑ l ∈ (Finset.range K).image (fun j : ℕ ↦ 2 * j), ((l : ℝ) + 1 / 2)) =
        ∑ j ∈ Finset.range K, (2 * (j : ℝ) + 1 / 2) := by
      rw [Finset.sum_image (fun a _ b _ hab ↦ by omega)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      push_cast; ring
    have hle : (∑ j ∈ Finset.range K, (2 * (j : ℝ) + 1 / 2)) ≤ ∑ l ∈ L, ((l : ℝ) + 1 / 2) := by
      rw [← himg]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)
    rw [sum_range_two_mul_add_half] at hle
    have hMK : (M : ℝ) ≤ 2 * (K : ℝ) - 1 := by
      have hcast : (M : ℝ) + 1 ≤ 2 * (K : ℝ) := by exact_mod_cast (by omega : M + 1 ≤ 2 * K)
      linarith
    have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
    have hM_nn : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    have hsqM : (M : ℝ) ^ 2 / 4 ≤ (2 * (K : ℝ) - 1) ^ 2 / 4 :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hM_nn hMK 2) (by norm_num)
    nlinarith
  · let K := (M + 1) / 2
    have hsub : (Finset.range K).image (fun j : ℕ ↦ 2 * j + 1) ⊆ L := by
      intro l hl
      rcases Finset.mem_image.mp hl with ⟨j, hj, rfl⟩
      have hjK : j < K := Finset.mem_range.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
    have himg : (∑ l ∈ (Finset.range K).image (fun j : ℕ ↦ 2 * j + 1), ((l : ℝ) + 1 / 2)) =
        ∑ j ∈ Finset.range K, (2 * (j : ℝ) + 3 / 2) := by
      rw [Finset.sum_image (fun a _ b _ hab ↦ by omega)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      push_cast; ring
    have hle : (∑ j ∈ Finset.range K, (2 * (j : ℝ) + 3 / 2)) ≤ ∑ l ∈ L, ((l : ℝ) + 1 / 2) := by
      rw [← himg]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)
    rw [sum_range_two_mul_add_three_halves] at hle
    have hMK : (M : ℝ) ≤ 2 * (K : ℝ) := by exact_mod_cast (by omega : M ≤ 2 * K)
    have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
    have hM_nn : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    have hsqM : (M : ℝ) ^ 2 / 4 ≤ (2 * (K : ℝ)) ^ 2 / 4 :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hM_nn hMK 2) (by norm_num)
    nlinarith

private lemma legendreDerivCoeff_r₂_self_eq {r₂ : ℕ} (hr₂ : 1 ≤ r₂) :
    (2 : ℝ) ^ r₂ * Real.sqrt ((r₂ : ℝ) + 1 / 2) * Real.sqrt ((0 : ℝ) + 1 / 2) *
        Polynomial.legendreDerivCoeff r₂ r₂ 0 =
      Real.sqrt 2 * Real.sqrt ((r₂ : ℝ) + 1 / 2) / (2 : ℝ) ^ r₂ *
        ((2 * r₂).factorial : ℝ) / (r₂.factorial : ℝ) := by
  have hev := Polynomial.eval_iterate_derivative_orthonormalLegendre_eq_sum hr₂ r₂ 1
  rw [Polynomial.eval_iterate_derivative_orthonormalLegendre_self r₂ 1,
    show r₂ + 1 - r₂ = 1 by omega, Finset.range_one, Finset.sum_singleton,
    Polynomial.eval_one_orthonormalLegendre, Nat.cast_zero,
    show (2 * (0 : ℝ) + 1) / 2 = (0 : ℝ) + 1 / 2 by ring] at hev
  have hsqrt2 : Real.sqrt ((0 : ℝ) + 1 / 2) = Real.sqrt 2 * (1 / 2) := by
    have h1 : (0 : ℝ) + 1 / 2 = 2 * ((1 / 2 : ℝ) ^ 2) := by norm_num
    rw [h1, Real.sqrt_mul zero_le_two, Real.sqrt_sq (by norm_num)]
  calc (2 : ℝ) ^ r₂ * Real.sqrt ((r₂ : ℝ) + 1 / 2) * Real.sqrt ((0 : ℝ) + 1 / 2) *
        Polynomial.legendreDerivCoeff r₂ r₂ 0
      = (2 : ℝ) ^ r₂ * Real.sqrt ((r₂ : ℝ) + 1 / 2) * Real.sqrt ((0 : ℝ) + 1 / 2) *
          Polynomial.legendreDerivCoeff r₂ r₂ 0 * (2 * (1 / 2)) := by ring
    _ = Real.sqrt 2 * ((2 : ℝ) ^ r₂ * Real.sqrt ((r₂ : ℝ) + 1 / 2) *
          (Real.sqrt ((0 : ℝ) + 1 / 2) * Polynomial.legendreDerivCoeff r₂ r₂ 0 *
            Real.sqrt ((0 : ℝ) + 1 / 2))) := by
        have h2 : (2 : ℝ) * (1 / 2) = Real.sqrt 2 * Real.sqrt ((0 : ℝ) + 1 / 2) := by
          rw [hsqrt2]; ring_nf; rw [Real.sq_sqrt zero_le_two]; ring
        rw [h2]; ring
    _ = Real.sqrt 2 * (Real.sqrt ((r₂ : ℝ) + 1 / 2) / (2 : ℝ) ^ r₂ *
          ((2 * r₂).factorial : ℝ) / (r₂.factorial : ℝ)) := by rw [← hev]
    _ = Real.sqrt 2 * Real.sqrt ((r₂ : ℝ) + 1 / 2) / (2 : ℝ) ^ r₂ *
          ((2 * r₂).factorial : ℝ) / (r₂.factorial : ℝ) := by ring

private lemma doubleOverC_two_pow_ident {r₁ : ℕ} (hr₁ : 1 ≤ r₁) (r₂ : ℕ) :
    (1 / 4 : ℝ) *
        (((1 / 2 : ℝ) * (1 / 16 : ℝ) ^ (r₁ - 1) *
          ((2 : ℝ) ^ r₁ * Real.sqrt 2 / (2 : ℝ) ^ r₂)) ^ 2) =
      (2 : ℝ) ^ 2 / (((2 : ℝ) ^ (3 * r₁ + r₂) * (2 : ℝ) ^ (-(3 / 2 : ℝ))) ^ 2) := by
  have h16 : ((1 / 16 : ℝ) ^ (r₁ - 1)) ^ 2 = ((2 : ℝ) ^ (8 * (r₁ - 1)))⁻¹ := by
    have h116 : (1 / 16 : ℝ) = ((2 : ℝ) ^ 4)⁻¹ := by norm_num
    rw [h116, inv_pow, ← pow_mul, inv_pow, ← pow_mul]
    congr 2; omega
  have h1_4_a : (1 / 4 : ℝ) = ((2 : ℝ) ^ 2)⁻¹ := by norm_num
  have h1_4_b : (1 / 2 : ℝ) ^ 2 = ((2 : ℝ) ^ 2)⁻¹ := by norm_num
  have h2sq : ((2 : ℝ) ^ r₁ * Real.sqrt 2 / (2 : ℝ) ^ r₂) ^ 2 =
      (2 : ℝ) ^ (2 * r₁ + 1) / (2 : ℝ) ^ (2 * r₂) := by
    rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two, ← pow_mul, ← pow_mul, mul_comm r₁ 2,
      mul_comm r₂ 2, ← pow_succ]
  have h2neg : ((2 : ℝ) ^ (-(3 / 2 : ℝ))) ^ 2 = ((2 : ℝ) ^ 3)⁻¹ := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul zero_le_two]
    have hexp : -(3 / 2 : ℝ) * (2 : ℕ) = -(3 : ℝ) := by norm_num
    rw [hexp, Real.rpow_neg zero_le_two, ← Real.rpow_natCast, Nat.cast_ofNat]
  have hrhs_den : ((2 : ℝ) ^ (3 * r₁ + r₂) * (2 : ℝ) ^ (-(3 / 2 : ℝ))) ^ 2 =
      (2 : ℝ) ^ (6 * r₁ + 2 * r₂ - 3) := by
    rw [mul_pow, h2neg, ← pow_mul]
    have hsplit : (3 * r₁ + r₂) * 2 = (6 * r₁ + 2 * r₂ - 3) + 3 := by omega
    rw [hsplit, pow_add]
    field_simp [show (2 : ℝ) ^ 3 ≠ 0 by positivity]
  rw [mul_pow, mul_pow, h1_4_a, h1_4_b, h16, h2sq, hrhs_den]
  have hlhs_den :
      (2 : ℝ) ^ 2 * (2 : ℝ) ^ 2 * (2 : ℝ) ^ (8 * (r₁ - 1)) * (2 : ℝ) ^ (2 * r₂) =
        (2 : ℝ) ^ (8 * r₁ + 2 * r₂ - 4) := by
    rw [← pow_add, ← pow_add, ← pow_add]
    congr 1; omega
  have hnz1 : (2 : ℝ) ^ (8 * r₁ + 2 * r₂ - 4) ≠ 0 := by positivity
  have hnz2 : (2 : ℝ) ^ (6 * r₁ + 2 * r₂ - 3) ≠ 0 := by positivity
  calc ((2 : ℝ) ^ 2)⁻¹ *
          (((2 : ℝ) ^ 2)⁻¹ * ((2 : ℝ) ^ (8 * (r₁ - 1)))⁻¹ *
            ((2 : ℝ) ^ (2 * r₁ + 1) / (2 : ℝ) ^ (2 * r₂)))
      = (2 : ℝ) ^ (2 * r₁ + 1) /
          ((2 : ℝ) ^ 2 * (2 : ℝ) ^ 2 * (2 : ℝ) ^ (8 * (r₁ - 1)) * (2 : ℝ) ^ (2 * r₂)) := by ring
    _ = (2 : ℝ) ^ (2 * r₁ + 1) / (2 : ℝ) ^ (8 * r₁ + 2 * r₂ - 4) := by rw [hlhs_den]
    _ = (2 : ℝ) ^ 2 / (2 : ℝ) ^ (6 * r₁ + 2 * r₂ - 3) := by
        rw [div_eq_div_iff hnz1 hnz2, ← pow_add, ← pow_add]
        congr 1; omega

private lemma doubleOverC_n_sq_ident {r₁ N : ℕ} (hr₁ : 1 ≤ r₁) (hN_pos : (0 : ℝ) < N)
    (s μ : ℝ) :
    ((N : ℝ) * (N : ℝ) ^ (-μ - 1 / s) * Real.sqrt (N : ℝ) * ((N : ℝ) ^ 2) ^ (r₁ - 1)) ^ 2 *
        (N : ℝ) ^ 2 =
      ((N : ℝ) ^ (-μ + 2 * (r₁ : ℝ) - 1 / s + 1 / 2)) ^ 2 := by
  have hr1_cast : ((r₁ - 1 : ℕ) : ℝ) = (r₁ : ℝ) - 1 := by rw [Nat.cast_sub hr₁, Nat.cast_one]
  conv_lhs => lhs; lhs; lhs; lhs; rw [← Real.rpow_one (N : ℝ)]
  simp only [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le,
    ← Real.rpow_add hN_pos, hr1_cast]
  congr 1; push_cast; ring

private lemma norm_mixedDerivL2_lowerTest_sub_ge {r₁ r₂ N : ℕ} {s μ : ℝ}
    (hr₂ : 1 ≤ r₂) (hr : r₂ ≤ r₁) (hNr₁ : r₁ ≤ N) {S' : Finset ℕ} (hScard : S'.card = N)
    (hS : ∀ k ∈ S', N + r₁ ≤ k ∧ k ≤ 3 * N + r₁) :
    2 * doubleOverC r₁ r₂ s μ * (N : ℝ) ^ (-μ + 2 * (r₁ : ℝ) - 1 / s + 1 / 2) ≤
      ‖mixedDerivL2 r₁ r₂ (lowerTestF1 r₂ N s μ S') -
        mixedDerivL2 r₁ r₂ (lowerTestF2 r₂ s μ)‖ := by
  have hr₁ : 1 ≤ r₁ := hr₂.trans hr
  have hN1 : 1 ≤ N := hr₁.trans hNr₁
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hr₂_pos : (0 : ℝ) < r₂ := Nat.cast_pos.mpr hr₂
  have htc_pos : 0 < tildeC r₂ s μ := tildeC_pos r₂ s μ
  rw [mixedDerivL2_lowerTestF2 hr₁, sub_zero, mixedDerivL2_lowerTestF1 hr₁ hr₂]
  obtain ⟨b, S_par, hSpar_sub, hSpar_card, hSpar_mod⟩ := exists_parity_subset hScard
  let c₀ : ℝ := tildeC r₂ s μ * (N : ℝ) ^ (-μ - 1 / s) * (r₂ : ℝ) ^ (-μ)
  have hc₀_pos : 0 < c₀ := by positivity
  let M : ℕ := if r₁ = 1 then N else N / 2 + 1
  let L : Finset ℕ := (Finset.range (M + 1)).filter (fun l ↦ l % 2 = (b + r₁) % 2)
  have hcoeff_ge : ∀ l ∈ L,
      (c₀ * ((N : ℝ) / 2) * Real.sqrt (N : ℝ) *
        (((N : ℝ) ^ 2 / 8) ^ (r₁ - 1) / ((r₁ - 1).factorial : ℝ)) *
        ((2 : ℝ) ^ r₁ * Real.sqrt 2 * Real.sqrt ((r₂ : ℝ) + 1 / 2) / (2 : ℝ) ^ r₂ *
          ((2 * r₂).factorial : ℝ) / (r₂.factorial : ℝ))) ^ 2 *
        ((l : ℝ) + 1 / 2) ≤
      (fourierLegendreCoeff (c₀ • ∑ k ∈ S', basisDerivL2 r₁ r₂ k r₂) l 0) ^ 2 := by
    intro l hl
    rcases Finset.mem_filter.mp hl with ⟨hl_rng, hl_mod⟩
    have hl_le_M : l ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl_rng)
    have hleg_ge : ∀ k ∈ S_par,
        ((N : ℝ) ^ 2 / 8) ^ (r₁ - 1) / ((r₁ - 1).factorial : ℝ) ≤
          Polynomial.legendreDerivCoeff r₁ k l := by
      intro k hk
      have hk_lo : N + r₁ ≤ k := (hS k (hSpar_sub hk)).1
      have hk_mod : k % 2 = b := hSpar_mod k hk
      by_cases hr1_eq : r₁ = 1
      · have hlN : l ≤ N := by
          dsimp only [M] at hl_le_M
          rwa [ite_eq_left_iff.mpr (fun h ↦ absurd hr1_eq h)] at hl_le_M
        have he : Even (k - l - 1) := Nat.even_iff.mpr (by omega)
        rw [hr1_eq, Polynomial.legendreDerivCoeff_one (by omega : l + 1 ≤ k) he]
        simp
      · have hlM : l ≤ N / 2 + 1 := by
          dsimp only [M] at hl_le_M
          rwa [ite_eq_right_iff.mpr (fun h ↦ absurd h hr1_eq)] at hl_le_M
        have he : Even (k - l - r₁) := Nat.even_iff.mpr (by omega)
        exact Polynomial.legendreDerivCoeff_ge_of_le_half hr₁ hN1 hk_lo (by omega) he
    have hsum_k_ge :
        ((N : ℝ) / 2) * (Real.sqrt (N : ℝ) *
          (((N : ℝ) ^ 2 / 8) ^ (r₁ - 1) / ((r₁ - 1).factorial : ℝ))) ≤
        ∑ k ∈ S', Real.sqrt ((k : ℝ) + 1 / 2) * Polynomial.legendreDerivCoeff r₁ k l := by
      have hsub_sum :
          ∑ k ∈ S_par, Real.sqrt ((k : ℝ) + 1 / 2) * Polynomial.legendreDerivCoeff r₁ k l ≤
            ∑ k ∈ S', Real.sqrt ((k : ℝ) + 1 / 2) * Polynomial.legendreDerivCoeff r₁ k l :=
        Finset.sum_le_sum_of_subset_of_nonneg hSpar_sub
          (fun k _ _ ↦ mul_nonneg (Real.sqrt_nonneg _)
            (Polynomial.legendreDerivCoeff_nonneg r₁ k l))
      have hterm_par : ∀ k ∈ S_par,
          Real.sqrt (N : ℝ) * (((N : ℝ) ^ 2 / 8) ^ (r₁ - 1) / ((r₁ - 1).factorial : ℝ)) ≤
            Real.sqrt ((k : ℝ) + 1 / 2) * Polynomial.legendreDerivCoeff r₁ k l := by
        intro k hk
        have hk_lo := (hS k (hSpar_sub hk)).1
        have hsq_k : Real.sqrt (N : ℝ) ≤ Real.sqrt ((k : ℝ) + 1 / 2) := by
          refine Real.sqrt_le_sqrt ?_
          have hkN : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : N ≤ k)
          linarith
        exact mul_le_mul hsq_k (hleg_ge k hk) (by positivity) (by positivity)
      have hcard_ge : (N : ℝ) / 2 ≤ (S_par.card : ℝ) := by
        have hcast : (N : ℝ) ≤ 2 * (S_par.card : ℝ) := by exact_mod_cast hSpar_card
        linarith
      calc ((N : ℝ) / 2) * (Real.sqrt (N : ℝ) *
              (((N : ℝ) ^ 2 / 8) ^ (r₁ - 1) / ((r₁ - 1).factorial : ℝ)))
          ≤ (S_par.card : ℝ) * (Real.sqrt (N : ℝ) *
              (((N : ℝ) ^ 2 / 8) ^ (r₁ - 1) / ((r₁ - 1).factorial : ℝ))) :=
            mul_le_mul_of_nonneg_right hcard_ge (by positivity)
        _ = ∑ _k ∈ S_par, Real.sqrt (N : ℝ) *
              (((N : ℝ) ^ 2 / 8) ^ (r₁ - 1) / ((r₁ - 1).factorial : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ k ∈ S_par, Real.sqrt ((k : ℝ) + 1 / 2) * Polynomial.legendreDerivCoeff r₁ k l :=
            Finset.sum_le_sum hterm_par
        _ ≤ ∑ k ∈ S', Real.sqrt ((k : ℝ) + 1 / 2) * Polynomial.legendreDerivCoeff r₁ k l :=
            hsub_sum
    have hcoeff_eq :
        fourierLegendreCoeff (c₀ • ∑ k ∈ S', basisDerivL2 r₁ r₂ k r₂) l 0 =
          Real.sqrt ((l : ℝ) + 1 / 2) *
            (c₀ * ((2 : ℝ) ^ r₁ * Real.sqrt 2 * Real.sqrt ((r₂ : ℝ) + 1 / 2) / (2 : ℝ) ^ r₂ *
              ((2 * r₂).factorial : ℝ) / (r₂.factorial : ℝ)) *
              ∑ k ∈ S', Real.sqrt ((k : ℝ) + 1 / 2) * Polynomial.legendreDerivCoeff r₁ k l) := by
      rw [fourierLegendreCoeff_smul, fourierLegendreCoeff_sum]
      have hterm_eq : ∀ k ∈ S',
          fourierLegendreCoeff (basisDerivL2 r₁ r₂ k r₂) l 0 =
            Real.sqrt ((l : ℝ) + 1 / 2) *
              ((2 : ℝ) ^ r₁ * Real.sqrt 2 * Real.sqrt ((r₂ : ℝ) + 1 / 2) / (2 : ℝ) ^ r₂ *
                ((2 * r₂).factorial : ℝ) / (r₂.factorial : ℝ)) *
              (Real.sqrt ((k : ℝ) + 1 / 2) * Polynomial.legendreDerivCoeff r₁ k l) := by
        intro k _
        rw [fourierLegendreCoeff_basisDerivL2 hr₁ hr₂ k r₂ l 0, pow_add, Nat.cast_zero]
        have hr2 := legendreDerivCoeff_r₂_self_eq hr₂
        calc (2 : ℝ) ^ r₁ * (2 : ℝ) ^ r₂ * Real.sqrt ((k : ℝ) + 1 / 2) *
              Real.sqrt ((r₂ : ℝ) + 1 / 2) * Real.sqrt ((l : ℝ) + 1 / 2) *
              Real.sqrt ((0 : ℝ) + 1 / 2) * Polynomial.legendreDerivCoeff r₁ k l *
              Polynomial.legendreDerivCoeff r₂ r₂ 0
            = (2 : ℝ) ^ r₁ * Real.sqrt ((l : ℝ) + 1 / 2) *
                (Real.sqrt ((k : ℝ) + 1 / 2) * Polynomial.legendreDerivCoeff r₁ k l) *
                ((2 : ℝ) ^ r₂ * Real.sqrt ((r₂ : ℝ) + 1 / 2) * Real.sqrt ((0 : ℝ) + 1 / 2) *
                  Polynomial.legendreDerivCoeff r₂ r₂ 0) := by ring
          _ = (2 : ℝ) ^ r₁ * Real.sqrt ((l : ℝ) + 1 / 2) *
                (Real.sqrt ((k : ℝ) + 1 / 2) * Polynomial.legendreDerivCoeff r₁ k l) *
                (Real.sqrt 2 * Real.sqrt ((r₂ : ℝ) + 1 / 2) / (2 : ℝ) ^ r₂ *
                  ((2 * r₂).factorial : ℝ) / (r₂.factorial : ℝ)) := by rw [hr2]
          _ = Real.sqrt ((l : ℝ) + 1 / 2) *
                ((2 : ℝ) ^ r₁ * Real.sqrt 2 * Real.sqrt ((r₂ : ℝ) + 1 / 2) / (2 : ℝ) ^ r₂ *
                  ((2 * r₂).factorial : ℝ) / (r₂.factorial : ℝ)) *
                (Real.sqrt ((k : ℝ) + 1 / 2) * Polynomial.legendreDerivCoeff r₁ k l) := by ring
      rw [Finset.sum_congr rfl hterm_eq, ← Finset.mul_sum]
      ring
    have hlin_le :
        Real.sqrt ((l : ℝ) + 1 / 2) *
            (c₀ * ((N : ℝ) / 2) * Real.sqrt (N : ℝ) *
              (((N : ℝ) ^ 2 / 8) ^ (r₁ - 1) / ((r₁ - 1).factorial : ℝ)) *
              ((2 : ℝ) ^ r₁ * Real.sqrt 2 * Real.sqrt ((r₂ : ℝ) + 1 / 2) / (2 : ℝ) ^ r₂ *
                ((2 * r₂).factorial : ℝ) / (r₂.factorial : ℝ))) ≤
          fourierLegendreCoeff (c₀ • ∑ k ∈ S', basisDerivL2 r₁ r₂ k r₂) l 0 := by
      rw [hcoeff_eq]
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
      calc c₀ * ((N : ℝ) / 2) * Real.sqrt (N : ℝ) *
              (((N : ℝ) ^ 2 / 8) ^ (r₁ - 1) / ((r₁ - 1).factorial : ℝ)) *
              ((2 : ℝ) ^ r₁ * Real.sqrt 2 * Real.sqrt ((r₂ : ℝ) + 1 / 2) / (2 : ℝ) ^ r₂ *
                ((2 * r₂).factorial : ℝ) / (r₂.factorial : ℝ))
          = (c₀ * ((2 : ℝ) ^ r₁ * Real.sqrt 2 * Real.sqrt ((r₂ : ℝ) + 1 / 2) / (2 : ℝ) ^ r₂ *
                ((2 * r₂).factorial : ℝ) / (r₂.factorial : ℝ))) *
              (((N : ℝ) / 2) * (Real.sqrt (N : ℝ) *
                (((N : ℝ) ^ 2 / 8) ^ (r₁ - 1) / ((r₁ - 1).factorial : ℝ)))) := by ring
        _ ≤ (c₀ * ((2 : ℝ) ^ r₁ * Real.sqrt 2 * Real.sqrt ((r₂ : ℝ) + 1 / 2) / (2 : ℝ) ^ r₂ *
                ((2 * r₂).factorial : ℝ) / (r₂.factorial : ℝ))) *
              ∑ k ∈ S', Real.sqrt ((k : ℝ) + 1 / 2) * Polynomial.legendreDerivCoeff r₁ k l :=
            mul_le_mul_of_nonneg_left hsum_k_ge (by positivity)
    calc (c₀ * ((N : ℝ) / 2) * Real.sqrt (N : ℝ) *
            (((N : ℝ) ^ 2 / 8) ^ (r₁ - 1) / ((r₁ - 1).factorial : ℝ)) *
            ((2 : ℝ) ^ r₁ * Real.sqrt 2 * Real.sqrt ((r₂ : ℝ) + 1 / 2) / (2 : ℝ) ^ r₂ *
              ((2 * r₂).factorial : ℝ) / (r₂.factorial : ℝ))) ^ 2 *
          ((l : ℝ) + 1 / 2)
        = (Real.sqrt ((l : ℝ) + 1 / 2) *
            (c₀ * ((N : ℝ) / 2) * Real.sqrt (N : ℝ) *
              (((N : ℝ) ^ 2 / 8) ^ (r₁ - 1) / ((r₁ - 1).factorial : ℝ)) *
              ((2 : ℝ) ^ r₁ * Real.sqrt 2 * Real.sqrt ((r₂ : ℝ) + 1 / 2) / (2 : ℝ) ^ r₂ *
                ((2 * r₂).factorial : ℝ) / (r₂.factorial : ℝ)))) ^ 2 := by
          conv_rhs => rw [mul_pow, Real.sq_sqrt (by positivity)]
          ring
      _ ≤ (fourierLegendreCoeff (c₀ • ∑ k ∈ S', basisDerivL2 r₁ r₂ k r₂) l 0) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hlin_le 2
  have hparseval :
      ∑ l ∈ L, (fourierLegendreCoeff (c₀ • ∑ k ∈ S', basisDerivL2 r₁ r₂ k r₂) l 0) ^ 2 ≤
        ‖c₀ • ∑ k ∈ S', basisDerivL2 r₁ r₂ k r₂‖ ^ 2 := by
    rw [← tsum_sq_fourierLegendreCoeff]
    calc ∑ l ∈ L, (fourierLegendreCoeff (c₀ • ∑ k ∈ S', basisDerivL2 r₁ r₂ k r₂) l 0) ^ 2
        = ∑ lm ∈ L.image (fun l ↦ (l, 0)),
            (fourierLegendreCoeff (c₀ • ∑ k ∈ S', basisDerivL2 r₁ r₂ k r₂) lm.1 lm.2) ^ 2 := by
          rw [Finset.sum_image (fun a _ b _ hab ↦ (Prod.mk.inj hab).1)]
      _ ≤ ∑' lm : ℕ × ℕ,
            (fourierLegendreCoeff (c₀ • ∑ k ∈ S', basisDerivL2 r₁ r₂ k r₂) lm.1 lm.2) ^ 2 :=
          (summable_sq_fourierLegendreCoeff _).sum_le_tsum _ (fun _ _ ↦ sq_nonneg _)
  have hL_ge : (N : ℝ) ^ 2 / 4 ≤ (2 : ℝ) ^ (2 * (r₁ - 1)) * ∑ l ∈ L, ((l : ℝ) + 1 / 2) := by
    by_cases hr1_eq : r₁ = 1
    · have hMN : M = N := ite_eq_left_iff.mpr (fun h ↦ absurd hr1_eq h)
      have hM_bound : (N : ℝ) ^ 2 / 4 ≤ ∑ l ∈ L, ((l : ℝ) + 1 / 2) := by
        simpa [L, hMN] using sum_filtered_half_ge N (b + r₁)
      rw [hr1_eq, Nat.sub_self, mul_zero, pow_zero, one_mul]
      exact hM_bound
    · have hMN : M = N / 2 + 1 := ite_eq_right_iff.mpr (fun h ↦ absurd h hr1_eq)
      have hM_bound : ((N / 2 + 1 : ℕ) : ℝ) ^ 2 / 4 ≤ ∑ l ∈ L, ((l : ℝ) + 1 / 2) := by
        simpa [L, hMN] using sum_filtered_half_ge (N / 2 + 1) (b + r₁)
      have hNM : (N : ℝ) ≤ 2 * ((N / 2 + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : N ≤ 2 * (N / 2 + 1))
      have h2pow : (4 : ℝ) ≤ (2 : ℝ) ^ (2 * (r₁ - 1)) := by
        have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        rw [h4]
        exact pow_le_pow_right₀ one_le_two (by omega : 2 ≤ 2 * (r₁ - 1))
      have hS_nn : 0 ≤ ∑ l ∈ L, ((l : ℝ) + 1 / 2) :=
        Finset.sum_nonneg (fun _ _ ↦ by positivity)
      have hN_nn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      nlinarith
  let A_fac : ℝ :=
    tildeC r₂ s μ * Real.sqrt ((r₂ : ℝ) + 1 / 2) / (r₂ : ℝ) ^ μ *
      (((2 * r₂).factorial : ℝ) / (((r₁ - 1).factorial : ℝ) * (r₂.factorial : ℝ)))
  let P_two16 : ℝ :=
    (1 / 2 : ℝ) * (1 / 16 : ℝ) ^ (r₁ - 1) * ((2 : ℝ) ^ r₁ * Real.sqrt 2 / (2 : ℝ) ^ r₂)
  let P_N : ℝ :=
    (N : ℝ) * (N : ℝ) ^ (-μ - 1 / s) * Real.sqrt (N : ℝ) * ((N : ℝ) ^ 2) ^ (r₁ - 1)
  have h8_eq_16 : (1 / 8 : ℝ) ^ (r₁ - 1) = (2 : ℝ) ^ (r₁ - 1) * (1 / 16 : ℝ) ^ (r₁ - 1) := by
    rw [← mul_pow]; congr 1; norm_num
  have hB_decomp :
      c₀ * ((N : ℝ) / 2) * Real.sqrt (N : ℝ) *
          (((N : ℝ) ^ 2 / 8) ^ (r₁ - 1) / ((r₁ - 1).factorial : ℝ)) *
          ((2 : ℝ) ^ r₁ * Real.sqrt 2 * Real.sqrt ((r₂ : ℝ) + 1 / 2) / (2 : ℝ) ^ r₂ *
            ((2 * r₂).factorial : ℝ) / (r₂.factorial : ℝ)) =
        (2 : ℝ) ^ (r₁ - 1) * (A_fac * P_two16 * P_N) := by
    dsimp only [c₀, A_fac, P_two16, P_N]
    have hdiv8 : ((N : ℝ) ^ 2 / 8) ^ (r₁ - 1) =
        ((N : ℝ) ^ 2) ^ (r₁ - 1) * (1 / 8 : ℝ) ^ (r₁ - 1) := by
      rw [div_eq_mul_one_div, mul_pow]
    rw [hdiv8, h8_eq_16, Real.rpow_neg hr₂_pos.le]
    ring
  have hPN_sq : P_N ^ 2 * (N : ℝ) ^ 2 =
      ((N : ℝ) ^ (-μ + 2 * (r₁ : ℝ) - 1 / s + 1 / 2)) ^ 2 := by
    dsimp only [P_N]
    exact doubleOverC_n_sq_ident hr₁ hN_pos s μ
  have hsq_le :
      (2 * doubleOverC r₁ r₂ s μ * (N : ℝ) ^ (-μ + 2 * (r₁ : ℝ) - 1 / s + 1 / 2)) ^ 2 ≤
        ‖c₀ • ∑ k ∈ S', basisDerivL2 r₁ r₂ k r₂‖ ^ 2 := by
    have hlhs_eq :
        (2 * doubleOverC r₁ r₂ s μ * (N : ℝ) ^ (-μ + 2 * (r₁ : ℝ) - 1 / s + 1 / 2)) ^ 2 =
          (A_fac * P_two16 * P_N) ^ 2 * ((N : ℝ) ^ 2 / 4) := by
      rw [doubleOverC_def]
      calc (2 * (tildeC r₂ s μ * Real.sqrt ((r₂ : ℝ) + 1 / 2) /
              ((2 : ℝ) ^ (3 * r₁ + r₂) * (2 : ℝ) ^ (-(3 / 2 : ℝ)) * (r₂ : ℝ) ^ μ) *
              (((2 * r₂).factorial : ℝ) / (((r₁ - 1).factorial : ℝ) * (r₂.factorial : ℝ)))) *
            (N : ℝ) ^ (-μ + 2 * (r₁ : ℝ) - 1 / s + 1 / 2)) ^ 2
          = A_fac ^ 2 *
              ((2 : ℝ) ^ 2 / (((2 : ℝ) ^ (3 * r₁ + r₂) * (2 : ℝ) ^ (-(3 / 2 : ℝ))) ^ 2)) *
              ((N : ℝ) ^ (-μ + 2 * (r₁ : ℝ) - 1 / s + 1 / 2)) ^ 2 := by
            dsimp only [A_fac]; ring
        _ = A_fac ^ 2 * ((1 / 4 : ℝ) * P_two16 ^ 2) * (P_N ^ 2 * (N : ℝ) ^ 2) := by
            dsimp only [P_two16]
            rw [doubleOverC_two_pow_ident hr₁ r₂, hPN_sq]
        _ = (A_fac * P_two16 * P_N) ^ 2 * ((N : ℝ) ^ 2 / 4) := by ring
    have h2pow_sq : ((2 : ℝ) ^ (r₁ - 1)) ^ 2 = (2 : ℝ) ^ (2 * (r₁ - 1)) := by
      rw [← pow_mul, mul_comm]
    calc (2 * doubleOverC r₁ r₂ s μ * (N : ℝ) ^ (-μ + 2 * (r₁ : ℝ) - 1 / s + 1 / 2)) ^ 2
        = (A_fac * P_two16 * P_N) ^ 2 * ((N : ℝ) ^ 2 / 4) := hlhs_eq
      _ ≤ (A_fac * P_two16 * P_N) ^ 2 *
            ((2 : ℝ) ^ (2 * (r₁ - 1)) * ∑ l ∈ L, ((l : ℝ) + 1 / 2)) :=
          mul_le_mul_of_nonneg_left hL_ge (sq_nonneg _)
      _ = ((2 : ℝ) ^ (r₁ - 1) * (A_fac * P_two16 * P_N)) ^ 2 * ∑ l ∈ L, ((l : ℝ) + 1 / 2) := by
          conv_rhs => rw [mul_pow, h2pow_sq]
          ring
      _ = ∑ l ∈ L, ((2 : ℝ) ^ (r₁ - 1) * (A_fac * P_two16 * P_N)) ^ 2 * ((l : ℝ) + 1 / 2) := by
          rw [← Finset.mul_sum]
      _ = ∑ l ∈ L,
            (c₀ * ((N : ℝ) / 2) * Real.sqrt (N : ℝ) *
              (((N : ℝ) ^ 2 / 8) ^ (r₁ - 1) / ((r₁ - 1).factorial : ℝ)) *
              ((2 : ℝ) ^ r₁ * Real.sqrt 2 * Real.sqrt ((r₂ : ℝ) + 1 / 2) / (2 : ℝ) ^ r₂ *
                ((2 * r₂).factorial : ℝ) / (r₂.factorial : ℝ))) ^ 2 *
              ((l : ℝ) + 1 / 2) := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [hB_decomp]
      _ ≤ ∑ l ∈ L,
            (fourierLegendreCoeff (c₀ • ∑ k ∈ S', basisDerivL2 r₁ r₂ k r₂) l 0) ^ 2 :=
          Finset.sum_le_sum hcoeff_ge
      _ ≤ ‖c₀ • ∑ k ∈ S', basisDerivL2 r₁ r₂ k r₂‖ ^ 2 := hparseval
  exact (abs_le_of_sq_le_sq' hsq_le (norm_nonneg _)).2

/-- **Theorem 4.3**: Lower bound for the minimal radius of Galerkin information
$R^{(r_1, r_2)}_{N, \delta}(L^\mu_{s, 2}, L_2, \ell_p)$ in the integral metric $L_2(Q)$: for
$1 \le s < \infty$, $1 \le r_2 \le r_1$, $\mu > 2r_1 - 1/s + 1/2$, $1 \le p \le \infty$, and
$N \ge \max\{r_1, (r_2^\mu \delta / \widetilde{c})^{-1/(\mu + 1/s - 1/p)}\}$,
$$R^{(r_1, r_2)}_{N, \delta}(L^\mu_{s, 2}, L_2, \ell_p) \ge
\overline{\overline{c}}\, N^{-\mu + 2r_1 - 1/s + 1/2}.$$ -/
theorem theorem_th5_4 {r₁ r₂ N : ℕ} {s μ δ : ℝ} {p : ENNReal}
    (hs : 1 ≤ s) (hr₂ : 1 ≤ r₂) (hr : r₂ ≤ r₁)
    (hμ : 2 * (r₁ : ℝ) - 1 / s + 1 / 2 < μ) (hp : 1 ≤ p) (hδ : 0 < δ)
    (hNr₁ : r₁ ≤ N)
    (hN_thresh : (((r₂ : ℝ) ^ μ * δ / tildeC r₂ s μ) ^
      (-(1 / (μ + 1 / s - (p⁻¹).toReal)))) ≤ (N : ℝ)) :
    ENNReal.ofReal (doubleOverC r₁ r₂ s μ * (N : ℝ) ^ (-μ + 2 * (r₁ : ℝ) - 1 / s + 1 / 2)) ≤
      minimalGalerkinRadiusL2 r₁ r₂ N s μ p δ := by
  have hr₁ : 1 ≤ r₁ := hr₂.trans hr
  have hμ_pos : 0 < μ := by
    have hr₁_ge : (1 : ℝ) ≤ r₁ := Nat.one_le_cast.mpr hr₁
    have hs_inv : 1 / s ≤ 1 := div_le_one_of_le₀ hs (by linarith)
    linarith
  rw [minimalGalerkinRadiusL2_def]
  refine le_iInf fun Ω ↦ le_iInf fun hΩ ↦ le_iInf fun hcard ↦ le_iInf fun ψ ↦ ?_
  obtain ⟨S', hScard, hS⟩ := exists_avoiding_finset (r₁ := r₁) (r₂ := r₂) hcard
  have hf₁ := inMixedSmoothBall_lowerTestF1 hs hμ_pos hr₂ hr hNr₁ hScard
    (fun k hk ↦ ⟨(hS k hk).1, (hS k hk).2.1⟩)
  have hf₂ := inMixedSmoothBall_lowerTestF2 (r₂ := r₂) (μ := μ) hs
  have hp₁ := isPerturbedData_lowerTest hr₂ hr hμ hp hδ hNr₁ hN_thresh hScard
  have hp₂ := isPerturbedData_symm hp₁
  have hinfo := infoVec_lowerTest_eq (N := N) (s := s) (μ := μ) hr₁ hΩ (fun k hk ↦ (hS k hk).2.2)
  have hdiam := norm_mixedDerivL2_lowerTest_sub_ge (s := s) (μ := μ) hr₂ hr hNr₁ hScard
    (fun k hk ↦ ⟨(hS k hk).1, (hS k hk).2.1⟩)
  have hhalf : doubleOverC r₁ r₂ s μ * (N : ℝ) ^ (-μ + 2 * (r₁ : ℝ) - 1 / s + 1 / 2) ≤
      ‖mixedDerivL2 r₁ r₂ (lowerTestF1 r₂ N s μ S') -
        mixedDerivL2 r₁ r₂ (lowerTestF2 r₂ s μ)‖ / 2 := by
    linarith
  exact (ENNReal.ofReal_le_ofReal hhalf).trans
    (half_norm_sub_le_algorithmErrorL2 ψ hf₁ hf₂ hp₁ hp₂ hinfo)

/-! ### 5. Counterexample to the Printed $N$-Threshold in Theorems 4.1 and 4.3 -/

private lemma abs_fourierLegendreCoeff_le_of_inMixedSmoothBall_two {m k j : ℕ}
    (hk : 1 ≤ k) (hj : 1 ≤ j) {f : L2Square} (hf : InMixedSmoothBall 2 (m : ℝ) f) :
    |fourierLegendreCoeff f k j| ≤ (k : ℝ) ^ (-(m : ℝ)) * (j : ℝ) ^ (-(m : ℝ)) := by
  obtain ⟨hf_mem, hf_norm⟩ := (inMixedSmoothBall_def 2 (m : ℝ) f).mp hf
  rw [memMixedSmoothSpace_def] at hf_mem
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj
  have hw_pos : 0 < mixedWeight k j := mixedWeight_pos k j
  have hsq_le : (mixedWeight k j) ^ ((2 : ℝ) * (m : ℝ)) *
      |fourierLegendreCoeff f k j| ^ (2 : ℝ) ≤ 1 := by
    have hterm := hf_mem.le_tsum (k, j) (fun _ _ ↦
      mul_nonneg (Real.rpow_nonneg (mixedWeight_pos _ _).le _)
        (Real.rpow_nonneg (abs_nonneg _) _))
    have hnorm : (mixedSmoothNorm 2 (m : ℝ) f) ^ (2 : ℝ) ≤ 1 := by
      calc (mixedSmoothNorm 2 (m : ℝ) f) ^ (2 : ℝ)
          ≤ (1 : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow (mixedSmoothNorm_nonneg 2 (m : ℝ) f) hf_norm (by norm_num)
        _ = 1 := Real.one_rpow 2
    rw [mixedSmoothNorm_rpow_eq_tsum (by norm_num : (0 : ℝ) < 2)] at hnorm
    exact hterm.trans hnorm
  have hprod_sq : ((mixedWeight k j) ^ (m : ℝ) * |fourierLegendreCoeff f k j|) ^ 2 ≤ 1 ^ 2 := by
    have heq : ((mixedWeight k j) ^ (m : ℝ) * |fourierLegendreCoeff f k j|) ^ 2 =
        (mixedWeight k j) ^ ((2 : ℝ) * (m : ℝ)) * |fourierLegendreCoeff f k j| ^ (2 : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_natCast _ 2,
        ← Real.rpow_mul hw_pos.le, mul_comm (m : ℝ) ((2 : ℕ) : ℝ), Nat.cast_ofNat]
    rw [heq, one_pow]
    exact hsq_le
  have hprod_le : (mixedWeight k j) ^ (m : ℝ) * |fourierLegendreCoeff f k j| ≤ 1 :=
    (abs_le_of_sq_le_sq' hprod_sq (by positivity)).2
  have hwm_pos : 0 < (mixedWeight k j) ^ (m : ℝ) := Real.rpow_pos_of_pos hw_pos _
  calc |fourierLegendreCoeff f k j|
      ≤ 1 / (mixedWeight k j) ^ (m : ℝ) := (le_div_iff₀' hwm_pos).mpr hprod_le
    _ = (mixedWeight k j) ^ (-(m : ℝ)) := by rw [one_div, ← Real.rpow_neg hw_pos.le]
    _ = ((k : ℝ) * (j : ℝ)) ^ (-(m : ℝ)) := by rw [mixedWeight_eq_mul hk hj]
    _ = (k : ℝ) ^ (-(m : ℝ)) * (j : ℝ) ^ (-(m : ℝ)) := Real.mul_rpow hk_pos.le hj_pos.le

private lemma tsum_abs_coeff_mul_le_of_five_one {α₁ α₂ C_b : ℝ}
    (hα₁ : α₁ - 20 < -1) (hα₂ : α₂ - 20 < -1) (hCb : 0 ≤ C_b)
    {g : ℕ × ℕ → ℝ} (hg_nn : ∀ ij, 0 ≤ g ij)
    (hg0 : ∀ ij, ij.1 < 5 ∨ ij.2 < 1 → g ij = 0)
    (hg_bd : ∀ k j : ℕ, 5 ≤ k → 1 ≤ j → g (k, j) ≤ C_b * (k : ℝ) ^ α₁ * (j : ℝ) ^ α₂) :
    ∃ K > 0, ∀ m : ℕ, 20 ≤ m → ∀ f : L2Square, InMixedSmoothBall 2 (m : ℝ) f →
      ∑' ij : ℕ × ℕ, |fourierLegendreCoeff f ij.1 ij.2| * g ij ≤ K * (5 : ℝ) ^ (-(m : ℝ)) := by
  have hs₁ : Summable (fun k : ℕ ↦ (k : ℝ) ^ (α₁ - 20)) := Real.summable_nat_rpow.mpr hα₁
  have hs₂ : Summable (fun j : ℕ ↦ (j : ℝ) ^ (α₂ - 20)) := Real.summable_nat_rpow.mpr hα₂
  have hs_prod : Summable (fun ij : ℕ × ℕ ↦
      (ij.1 : ℝ) ^ (α₁ - 20) * (ij.2 : ℝ) ^ (α₂ - 20)) :=
    hs₁.mul_of_nonneg hs₂ (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  set S_ab : ℝ := ∑' ij : ℕ × ℕ, (ij.1 : ℝ) ^ (α₁ - 20) * (ij.2 : ℝ) ^ (α₂ - 20)
  have hS_nn : 0 ≤ S_ab := tsum_nonneg fun _ ↦ by positivity
  refine ⟨C_b * (5 : ℝ) ^ (20 : ℝ) * S_ab + 1, by positivity, fun m hm f hf ↦ ?_⟩
  have hpoint : ∀ ij : ℕ × ℕ,
      |fourierLegendreCoeff f ij.1 ij.2| * g ij ≤
        (C_b * (5 : ℝ) ^ (20 : ℝ) * (5 : ℝ) ^ (-(m : ℝ))) *
          ((ij.1 : ℝ) ^ (α₁ - 20) * (ij.2 : ℝ) ^ (α₂ - 20)) := by
    rintro ⟨k, j⟩
    by_cases hkj : 5 ≤ k ∧ 1 ≤ j
    · rcases hkj with ⟨hk5, hj1⟩
      have hk1 : 1 ≤ k := by omega
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
      have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj1
      have hc_le := abs_fourierLegendreCoeff_le_of_inMixedSmoothBall_two hk1 hj1 hf
      have hk_m : (k : ℝ) ^ (-(m : ℝ)) ≤
          (5 : ℝ) ^ (20 : ℝ) * (5 : ℝ) ^ (-(m : ℝ)) * (k : ℝ) ^ (-20 : ℝ) := by
        have hsub : ((m - 20 : ℕ) : ℝ) = (m : ℝ) - 20 := by
          rw [Nat.cast_sub hm, Nat.cast_ofNat]
        have hm_eq : -(m : ℝ) = -(((m - 20 : ℕ) : ℝ)) + (-20 : ℝ) := by linarith
        have h5_20 : (5 : ℝ) ^ (-(((m - 20 : ℕ) : ℝ))) =
            (5 : ℝ) ^ (20 : ℝ) * (5 : ℝ) ^ (-(m : ℝ)) := by
          rw [show -(((m - 20 : ℕ) : ℝ)) = (20 : ℝ) + -(m : ℝ) by linarith,
            Real.rpow_add (by norm_num)]
        have hle5 : (k : ℝ) ^ (-(((m - 20 : ℕ) : ℝ))) ≤
            (5 : ℝ) ^ (-(((m - 20 : ℕ) : ℝ))) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast hk5)
            (neg_nonpos.mpr (Nat.cast_nonneg _))
        calc (k : ℝ) ^ (-(m : ℝ))
            = (k : ℝ) ^ (-(((m - 20 : ℕ) : ℝ)) + (-20 : ℝ)) := by rw [hm_eq]
          _ = (k : ℝ) ^ (-(((m - 20 : ℕ) : ℝ))) * (k : ℝ) ^ (-20 : ℝ) :=
              Real.rpow_add hk_pos _ _
          _ ≤ (5 : ℝ) ^ (-(((m - 20 : ℕ) : ℝ))) * (k : ℝ) ^ (-20 : ℝ) :=
              mul_le_mul_of_nonneg_right hle5 (by positivity)
          _ = (5 : ℝ) ^ (20 : ℝ) * (5 : ℝ) ^ (-(m : ℝ)) * (k : ℝ) ^ (-20 : ℝ) := by
              rw [h5_20]
      have hj_m : (j : ℝ) ^ (-(m : ℝ)) ≤ (j : ℝ) ^ (-20 : ℝ) := by
        refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hj1) ?_
        have hm20 : (20 : ℝ) ≤ m := by exact_mod_cast hm
        linarith
      have hkj_m : (k : ℝ) ^ (-(m : ℝ)) * (j : ℝ) ^ (-(m : ℝ)) ≤
          ((5 : ℝ) ^ (20 : ℝ) * (5 : ℝ) ^ (-(m : ℝ)) * (k : ℝ) ^ (-20 : ℝ)) *
            (j : ℝ) ^ (-20 : ℝ) :=
        mul_le_mul hk_m hj_m (by positivity) (by positivity)
      have hcb_le := hg_bd k j hk5 hj1
      calc |fourierLegendreCoeff f k j| * g (k, j)
          ≤ ((5 : ℝ) ^ (20 : ℝ) * (5 : ℝ) ^ (-(m : ℝ)) * (k : ℝ) ^ (-20 : ℝ) *
              (j : ℝ) ^ (-20 : ℝ)) * (C_b * (k : ℝ) ^ α₁ * (j : ℝ) ^ α₂) :=
            mul_le_mul (hc_le.trans hkj_m) hcb_le (hg_nn (k, j)) (by positivity)
        _ = (C_b * (5 : ℝ) ^ (20 : ℝ) * (5 : ℝ) ^ (-(m : ℝ))) *
              (((k : ℝ) ^ (-20 : ℝ) * (k : ℝ) ^ α₁) *
                ((j : ℝ) ^ (-20 : ℝ) * (j : ℝ) ^ α₂)) := by ring
        _ = (C_b * (5 : ℝ) ^ (20 : ℝ) * (5 : ℝ) ^ (-(m : ℝ))) *
              ((k : ℝ) ^ (α₁ - 20) * (j : ℝ) ^ (α₂ - 20)) := by
            rw [← Real.rpow_add hk_pos, ← Real.rpow_add hj_pos,
              show (-20 : ℝ) + α₁ = α₁ - 20 by ring,
              show (-20 : ℝ) + α₂ = α₂ - 20 by ring]
    · have hlt : k < 5 ∨ j < 1 := by omega
      rw [hg0 (k, j) hlt, mul_zero]
      positivity
  have hmaj := hs_prod.mul_left (C_b * (5 : ℝ) ^ (20 : ℝ) * (5 : ℝ) ^ (-(m : ℝ)))
  have hsumm : Summable (fun ij : ℕ × ℕ ↦ |fourierLegendreCoeff f ij.1 ij.2| * g ij) :=
    Summable.of_nonneg_of_le (fun ij ↦ mul_nonneg (abs_nonneg _) (hg_nn ij)) hpoint hmaj
  have htsum_le := hsumm.tsum_le_tsum hpoint hmaj
  rw [tsum_mul_left] at htsum_le
  have hadd : C_b * (5 : ℝ) ^ (20 : ℝ) * (5 : ℝ) ^ (-(m : ℝ)) * S_ab ≤
      (C_b * (5 : ℝ) ^ (20 : ℝ) * S_ab + 1) * (5 : ℝ) ^ (-(m : ℝ)) := by
    have h5_nn : (0 : ℝ) ≤ (5 : ℝ) ^ (-(m : ℝ)) := by positivity
    nlinarith
  exact htsum_le.trans hadd

private lemma half_four_rpow_neg_le_tildeC (m : ℕ) :
    (1 / 2 : ℝ) * (4 : ℝ) ^ (-(m : ℝ)) ≤ tildeC 1 2 (m : ℝ) := by
  rw [tildeC_def]
  have h4_ge1 : (1 : ℝ) ≤ (4 : ℝ) ^ ((2 : ℝ) * (m : ℝ)) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  have hsum_le : 1 + (4 : ℝ) ^ ((2 : ℝ) * (m : ℝ)) ≤ ((2 : ℝ) * (4 : ℝ) ^ (m : ℝ)) ^ 2 := by
    have hsq : ((2 : ℝ) * (4 : ℝ) ^ (m : ℝ)) ^ 2 = 4 * (4 : ℝ) ^ ((2 : ℝ) * (m : ℝ)) := by
      rw [mul_pow, ← Real.rpow_natCast ((4 : ℝ) ^ (m : ℝ)) 2,
        ← Real.rpow_mul (by norm_num), mul_comm (m : ℝ) ((2 : ℕ) : ℝ), Nat.cast_ofNat]
      norm_num
    linarith
  have hbase_pos : 0 < (2 : ℝ) * (4 : ℝ) ^ (m : ℝ) := by positivity
  have hrpow := Real.rpow_le_rpow_of_nonpos (by positivity) hsum_le (by norm_num : -(1 / 2 : ℝ) ≤ 0)
  have hlhs : (((2 : ℝ) * (4 : ℝ) ^ (m : ℝ)) ^ 2) ^ (-(1 / 2 : ℝ)) =
      (1 / 2 : ℝ) * (4 : ℝ) ^ (-(m : ℝ)) := by
    rw [← Real.rpow_natCast ((2 : ℝ) * (4 : ℝ) ^ (m : ℝ)) 2,
      ← Real.rpow_mul hbase_pos.le,
      show ((2 : ℕ) : ℝ) * -(1 / 2 : ℝ) = -1 by norm_num,
      Real.rpow_neg_one, mul_inv, Real.rpow_neg (by norm_num)]
    norm_num
  rw [hlhs] at hrpow
  exact hrpow

/-- **Counterexample to the printed $N$-threshold in Theorems 4.1 and 4.3**: when $1 \le N <
r_1$ (specifically $r_1 = 5$, $r_2 = 1$, $N = 1$, $s = 2$,
$p = 2$, $\delta = 1/2$, and large $\mu \in \mathbb{N}$), the printed threshold
$N \ge (r_2^\mu \delta / \widetilde{c})^{-1/(\mu + 1/s - 1/p)}$ holds while both
$R^{(r_1, r_2)}_{N, \delta}(L^\mu_{s, 2}, C, \ell_p)$ and
$R^{(r_1, r_2)}_{N, \delta}(L^\mu_{s, 2}, L_2, \ell_p)$ are strictly smaller than the
printed lower bounds (decaying as $O(5^{-\mu})$ via $\Omega = \emptyset$, $\psi = 0$, whereas the
printed lower bounds are $\Omega(4^{-\mu})$). -/
theorem th5_1_th5_4_printed_n_ge_counterexample :
    ∃ (r₁ r₂ N : ℕ) (s μ δ : ℝ) (p : ENNReal),
      1 ≤ s ∧ 1 ≤ r₂ ∧ r₂ ≤ r₁ ∧ 2 * (r₁ : ℝ) - 1 / s + 3 / 2 < μ ∧
      1 ≤ p ∧ 0 < δ ∧ δ < 1 ∧ 1 ≤ N ∧ N < r₁ ∧
      (((r₂ : ℝ) ^ μ * δ / tildeC r₂ s μ) ^
        (-(1 / (μ + 1 / s - (p⁻¹).toReal)))) ≤ (N : ℝ) ∧
      minimalGalerkinRadiusC r₁ r₂ N s μ p δ <
        ENNReal.ofReal
          ((overC r₁ r₂ s μ / 2) * (N : ℝ) ^ (-μ + 2 * (r₁ : ℝ) - 1 / s + 3 / 2)) ∧
      minimalGalerkinRadiusL2 r₁ r₂ N s μ p δ <
        ENNReal.ofReal
          (doubleOverC r₁ r₂ s μ * (N : ℝ) ^ (-μ + 2 * (r₁ : ℝ) - 1 / s + 1 / 2)) := by
  obtain ⟨C_C, hC_C, hbd_C⟩ := norm_basisDerivC_le (by norm_num : 1 ≤ 5) (le_rfl : 1 ≤ 1)
  obtain ⟨K_C, hK_C, hKC_sum⟩ := tsum_abs_coeff_mul_le_of_five_one
    (α₁ := 2 * (5 : ℝ) + 1 / 2) (α₂ := 2 * (1 : ℝ) + 1 / 2) (C_b := C_C)
    (by norm_num) (by norm_num) hC_C.le
    (g := fun ij ↦ ‖basisDerivC 5 1 ij.1 ij.2‖) (fun _ ↦ norm_nonneg _)
    (fun ij hij ↦ by simp [basisDerivC_eq_zero_of_lt hij])
    (fun k j hk hj ↦ by simpa using hbd_C k j hk hj)
  obtain ⟨C_L2, hC_L2, hbd_L2⟩ := norm_basisDerivL2_le (by norm_num : 1 ≤ 5) (le_rfl : 1 ≤ 1)
  obtain ⟨K_L2, hK_L2, hKL2_sum⟩ := tsum_abs_coeff_mul_le_of_five_one
    (α₁ := 2 * (5 : ℝ) - 1 / 2) (α₂ := 2 * (1 : ℝ) - 1 / 2) (C_b := C_L2)
    (by norm_num) (by norm_num) hC_L2.le
    (g := fun ij ↦ ‖basisDerivL2 5 1 ij.1 ij.2‖) (fun _ ↦ norm_nonneg _)
    (fun ij hij ↦ by simp [basisDerivL2_eq_zero_of_lt hij])
    (fun k j hk hj ↦ by simpa using hbd_L2 k j hk hj)
  let c₀ : ℝ :=
    ((1 / 2 : ℝ) * Real.sqrt ((1 : ℝ) + 1 / 2) / (2 : ℝ) ^ (5 + 1) *
      (((2 * 1).factorial : ℝ) / (((5 : ℕ).factorial : ℝ) * ((1 : ℕ).factorial : ℝ)))) / 2
  have hc₀ : 0 < c₀ := by positivity
  have hover_ge : ∀ m : ℕ, c₀ * (4 : ℝ) ^ (-(m : ℝ)) ≤ overC 5 1 2 (m : ℝ) / 2 := by
    intro m
    have htc := half_four_rpow_neg_le_tildeC m
    have h1 : (1 / 2 : ℝ) * (4 : ℝ) ^ (-(m : ℝ)) * Real.sqrt ((1 : ℝ) + 1 / 2) /
          (2 : ℝ) ^ (5 + 1) *
        (((2 * 1).factorial : ℝ) / (((5 : ℕ).factorial : ℝ) * ((1 : ℕ).factorial : ℝ))) ≤
        tildeC 1 2 (m : ℝ) * Real.sqrt ((1 : ℝ) + 1 / 2) / (2 : ℝ) ^ (5 + 1) *
          (((2 * 1).factorial : ℝ) / (((5 : ℕ).factorial : ℝ) * ((1 : ℕ).factorial : ℝ))) := by
      gcongr
    calc c₀ * (4 : ℝ) ^ (-(m : ℝ))
        = ((1 / 2 : ℝ) * (4 : ℝ) ^ (-(m : ℝ)) * Real.sqrt ((1 : ℝ) + 1 / 2) /
            (2 : ℝ) ^ (5 + 1) *
          (((2 * 1).factorial : ℝ) /
            (((5 : ℕ).factorial : ℝ) * ((1 : ℕ).factorial : ℝ)))) / 2 := by
            dsimp only [c₀]; ring
      _ ≤ (tildeC 1 2 (m : ℝ) * Real.sqrt ((1 : ℝ) + 1 / 2) / (2 : ℝ) ^ (5 + 1) *
            (((2 * 1).factorial : ℝ) /
              (((5 : ℕ).factorial : ℝ) * ((1 : ℕ).factorial : ℝ)))) / 2 :=
            div_le_div_of_nonneg_right h1 (by norm_num)
      _ = overC 5 1 2 (m : ℝ) / 2 := by
            rw [overC_def]
            simp only [Nat.cast_one, Real.one_rpow, mul_one]
  let d₀ : ℝ :=
    (1 / 2 : ℝ) * Real.sqrt ((1 : ℝ) + 1 / 2) /
        ((2 : ℝ) ^ (3 * 5 + 1) * (2 : ℝ) ^ (-(3 / 2 : ℝ))) *
      (((2 * 1).factorial : ℝ) / (((5 - 1 : ℕ).factorial : ℝ) * ((1 : ℕ).factorial : ℝ)))
  have hd₀ : 0 < d₀ := by positivity
  have hdouble_ge : ∀ m : ℕ, d₀ * (4 : ℝ) ^ (-(m : ℝ)) ≤ doubleOverC 5 1 2 (m : ℝ) := by
    intro m
    have htc := half_four_rpow_neg_le_tildeC m
    have h1 : (1 / 2 : ℝ) * (4 : ℝ) ^ (-(m : ℝ)) * Real.sqrt ((1 : ℝ) + 1 / 2) /
          ((2 : ℝ) ^ (3 * 5 + 1) * (2 : ℝ) ^ (-(3 / 2 : ℝ))) *
        (((2 * 1).factorial : ℝ) / (((5 - 1 : ℕ).factorial : ℝ) * ((1 : ℕ).factorial : ℝ))) ≤
        tildeC 1 2 (m : ℝ) * Real.sqrt ((1 : ℝ) + 1 / 2) /
          ((2 : ℝ) ^ (3 * 5 + 1) * (2 : ℝ) ^ (-(3 / 2 : ℝ))) *
        (((2 * 1).factorial : ℝ) / (((5 - 1 : ℕ).factorial : ℝ) * ((1 : ℕ).factorial : ℝ))) := by
      gcongr
    calc d₀ * (4 : ℝ) ^ (-(m : ℝ))
        = (1 / 2 : ℝ) * (4 : ℝ) ^ (-(m : ℝ)) * Real.sqrt ((1 : ℝ) + 1 / 2) /
            ((2 : ℝ) ^ (3 * 5 + 1) * (2 : ℝ) ^ (-(3 / 2 : ℝ))) *
          (((2 * 1).factorial : ℝ) /
            (((5 - 1 : ℕ).factorial : ℝ) * ((1 : ℕ).factorial : ℝ))) := by
            dsimp only [d₀]; ring
      _ ≤ tildeC 1 2 (m : ℝ) * Real.sqrt ((1 : ℝ) + 1 / 2) /
            ((2 : ℝ) ^ (3 * 5 + 1) * (2 : ℝ) ^ (-(3 / 2 : ℝ))) *
          (((2 * 1).factorial : ℝ) /
            (((5 - 1 : ℕ).factorial : ℝ) * ((1 : ℕ).factorial : ℝ))) := h1
      _ = doubleOverC 5 1 2 (m : ℝ) := by
          rw [doubleOverC_def]
          simp only [Nat.cast_one, Real.one_rpow, mul_one]
  have htend := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 4 / 5) (by norm_num : (4 / 5 : ℝ) < 1)
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp
    (htend.eventually (gt_mem_nhds (by positivity : 0 < min (c₀ / K_C) (d₀ / K_L2))))
  set m : ℕ := max m₀ 20
  have hm20 : 20 ≤ m := le_max_right m₀ 20
  have hm11 : (11 : ℝ) < m := by exact_mod_cast (by omega : 11 < m)
  have hm10 : (10 : ℝ) < m := by exact_mod_cast (by omega : 10 < m)
  have hμ_C : 2 * ((5 : ℕ) : ℝ) - 1 / 2 + 3 / 2 < (m : ℝ) := by
    calc 2 * ((5 : ℕ) : ℝ) - 1 / 2 + 3 / 2 = 11 := by norm_num
      _ < (m : ℝ) := hm11
  have hμ_L2 : 2 * ((5 : ℕ) : ℝ) - 1 / 2 + 1 / 2 < (m : ℝ) := by
    calc 2 * ((5 : ℕ) : ℝ) - 1 / 2 + 1 / 2 = 10 := by norm_num
      _ < (m : ℝ) := hm10
  have hpow_lt : (4 / 5 : ℝ) ^ m < min (c₀ / K_C) (d₀ / K_L2) := hm₀ m (le_max_left m₀ 20)
  have h4_pos : (0 : ℝ) < (4 : ℝ) ^ (-(m : ℝ)) := by positivity
  have h5_eq_4 : (5 : ℝ) ^ (-(m : ℝ)) = (4 / 5 : ℝ) ^ m * (4 : ℝ) ^ (-(m : ℝ)) := by
    rw [← Real.rpow_natCast (4 / 5 : ℝ) m, Real.div_rpow (by norm_num) (by norm_num),
      Real.rpow_neg (by norm_num), Real.rpow_neg (by norm_num)]
    have hnz : (4 : ℝ) ^ (m : ℝ) ≠ 0 := by positivity
    field_simp [hnz]
  have hKC_lt : K_C * (5 : ℝ) ^ (-(m : ℝ)) < overC 5 1 2 (m : ℝ) / 2 := by
    have hlt : K_C * (4 / 5 : ℝ) ^ m < c₀ :=
      (lt_div_iff₀' hK_C).mp (hpow_lt.trans_le (min_le_left _ _))
    calc K_C * (5 : ℝ) ^ (-(m : ℝ))
        = (K_C * (4 / 5 : ℝ) ^ m) * (4 : ℝ) ^ (-(m : ℝ)) := by rw [h5_eq_4]; ring
      _ < c₀ * (4 : ℝ) ^ (-(m : ℝ)) := mul_lt_mul_of_pos_right hlt h4_pos
      _ ≤ overC 5 1 2 (m : ℝ) / 2 := hover_ge m
  have hKL2_lt : K_L2 * (5 : ℝ) ^ (-(m : ℝ)) < doubleOverC 5 1 2 (m : ℝ) := by
    have hlt : K_L2 * (4 / 5 : ℝ) ^ m < d₀ :=
      (lt_div_iff₀' hK_L2).mp (hpow_lt.trans_le (min_le_right _ _))
    calc K_L2 * (5 : ℝ) ^ (-(m : ℝ))
        = (K_L2 * (4 / 5 : ℝ) ^ m) * (4 : ℝ) ^ (-(m : ℝ)) := by rw [h5_eq_4]; ring
      _ < d₀ * (4 : ℝ) ^ (-(m : ℝ)) := mul_lt_mul_of_pos_right hlt h4_pos
      _ ≤ doubleOverC 5 1 2 (m : ℝ) := hdouble_ge m
  have hradC_le :
      minimalGalerkinRadiusC 5 1 1 2 (m : ℝ) 2 (1 / 2) ≤
        ENNReal.ofReal (K_C * (5 : ℝ) ^ (-(m : ℝ))) := by
    refine (minimalGalerkinRadiusC_le_algorithmErrorC
      ((isAdmissibleDomain_def 5 1 ∅).mpr (fun _ h ↦ absurd h (Finset.notMem_empty _)))
      (by simp) (fun _ ↦ 0)).trans ?_
    refine algorithmErrorC_le_of_forall fun f hf _ _ ↦ ?_
    rw [sub_zero, mixedDerivC_def]
    have hf_mem := ((inMixedSmoothBall_def 2 (m : ℝ) f).mp hf).1
    have hsum_C := summable_norm_mixedDerivC (by norm_num : (1 : ℝ) ≤ 2) le_rfl
      (by norm_num : 1 ≤ 5) hμ_C hf_mem
    calc ‖∑' ij : ℕ × ℕ, fourierLegendreCoeff f ij.1 ij.2 • basisDerivC 5 1 ij.1 ij.2‖
        ≤ ∑' ij : ℕ × ℕ, ‖fourierLegendreCoeff f ij.1 ij.2 • basisDerivC 5 1 ij.1 ij.2‖ :=
          norm_tsum_le_tsum_norm hsum_C
      _ = ∑' ij : ℕ × ℕ, |fourierLegendreCoeff f ij.1 ij.2| * ‖basisDerivC 5 1 ij.1 ij.2‖ := by
          simp_rw [norm_smul, Real.norm_eq_abs]
      _ ≤ K_C * (5 : ℝ) ^ (-(m : ℝ)) := hKC_sum m hm20 f hf
  have hradL2_le :
      minimalGalerkinRadiusL2 5 1 1 2 (m : ℝ) 2 (1 / 2) ≤
        ENNReal.ofReal (K_L2 * (5 : ℝ) ^ (-(m : ℝ))) := by
    refine (minimalGalerkinRadiusL2_le_algorithmErrorL2
      ((isAdmissibleDomain_def 5 1 ∅).mpr (fun _ h ↦ absurd h (Finset.notMem_empty _)))
      (by simp) (fun _ ↦ 0)).trans ?_
    refine algorithmErrorL2_le_of_forall fun f hf _ _ ↦ ?_
    rw [sub_zero, mixedDerivL2_def]
    have hf_mem := ((inMixedSmoothBall_def 2 (m : ℝ) f).mp hf).1
    have hsum_L2 := summable_norm_mixedDerivL2 (by norm_num : (1 : ℝ) ≤ 2) le_rfl
      (by norm_num : 1 ≤ 5) hμ_L2 hf_mem
    calc ‖∑' ij : ℕ × ℕ, fourierLegendreCoeff f ij.1 ij.2 • basisDerivL2 5 1 ij.1 ij.2‖
        ≤ ∑' ij : ℕ × ℕ, ‖fourierLegendreCoeff f ij.1 ij.2 • basisDerivL2 5 1 ij.1 ij.2‖ :=
          norm_tsum_le_tsum_norm hsum_L2
      _ = ∑' ij : ℕ × ℕ, |fourierLegendreCoeff f ij.1 ij.2| * ‖basisDerivL2 5 1 ij.1 ij.2‖ := by
          simp_rw [norm_smul, Real.norm_eq_abs]
      _ ≤ K_L2 * (5 : ℝ) ^ (-(m : ℝ)) := hKL2_sum m hm20 f hf
  refine ⟨5, 1, 1, 2, (m : ℝ), 1 / 2, 2, by norm_num, le_rfl, by norm_num,
    hμ_C, by norm_num, by norm_num, by norm_num,
    le_rfl, by norm_num, ?_, ?_, ?_⟩
  · have htc_le : tildeC 1 2 (m : ℝ) ≤ 1 / 2 := by
      rw [tildeC_def]
      have h4_ge4 : (4 : ℝ) ≤ 1 + (4 : ℝ) ^ ((2 : ℝ) * (m : ℝ)) := by
        have h1 : (4 : ℝ) ^ (2 : ℝ) ≤ (4 : ℝ) ^ ((2 : ℝ) * (m : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast (by omega : 2 ≤ 2 * m))
        linarith [show (4 : ℝ) ^ (2 : ℝ) = 16 by norm_num]
      have hrp := Real.rpow_le_rpow_of_nonpos (by norm_num) h4_ge4 (by norm_num : -(1 / 2 : ℝ) ≤ 0)
      have h4_half : (4 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← Real.rpow_natCast (2 : ℝ) 2,
          ← Real.rpow_mul (by norm_num), show ((2 : ℕ) : ℝ) * -(1 / 2 : ℝ) = -1 by norm_num,
          Real.rpow_neg_one]
        norm_num
      linarith
    have htc_pos : 0 < tildeC 1 2 (m : ℝ) := tildeC_pos 1 2 (m : ℝ)
    have hbase_ge1 : 1 ≤ ((1 : ℕ) : ℝ) ^ (m : ℝ) * (1 / 2) / tildeC 1 2 (m : ℝ) := by
      rw [Nat.cast_one, Real.one_rpow, one_mul, le_div_iff₀ htc_pos, one_mul]
      exact htc_le
    have hexp_np : -(1 / ((m : ℝ) + 1 / 2 - ((2 : ENNReal)⁻¹).toReal)) ≤ 0 := by
      have hp2 : ((2 : ENNReal)⁻¹).toReal = 1 / 2 := by norm_num
      rw [hp2, add_sub_cancel_right]
      exact neg_nonpos.mpr (one_div_nonneg.mpr (Nat.cast_nonneg m))
    calc (((1 : ℕ) : ℝ) ^ (m : ℝ) * (1 / 2) / tildeC 1 2 (m : ℝ)) ^
          (-(1 / ((m : ℝ) + 1 / 2 - ((2 : ENNReal)⁻¹).toReal)))
        ≤ (1 : ℝ) ^ (-(1 / ((m : ℝ) + 1 / 2 - ((2 : ENNReal)⁻¹).toReal))) :=
          Real.rpow_le_rpow_of_nonpos zero_lt_one hbase_ge1 hexp_np
      _ = ((1 : ℕ) : ℝ) := by rw [Real.one_rpow, Nat.cast_one]
  · have hover_pos : 0 < overC 5 1 2 (m : ℝ) / 2 :=
      lt_of_le_of_lt (by positivity) hKC_lt
    calc minimalGalerkinRadiusC 5 1 1 2 (m : ℝ) 2 (1 / 2)
        ≤ ENNReal.ofReal (K_C * (5 : ℝ) ^ (-(m : ℝ))) := hradC_le
      _ < ENNReal.ofReal (overC 5 1 2 (m : ℝ) / 2) :=
          (ENNReal.ofReal_lt_ofReal_iff hover_pos).mpr hKC_lt
      _ = ENNReal.ofReal
            ((overC 5 1 2 (m : ℝ) / 2) *
              ((1 : ℕ) : ℝ) ^ (-(m : ℝ) + 2 * ((5 : ℕ) : ℝ) - 1 / 2 + 3 / 2)) := by
          rw [Nat.cast_one, Real.one_rpow, mul_one]
  · have hdouble_pos : 0 < doubleOverC 5 1 2 (m : ℝ) :=
      lt_of_le_of_lt (by positivity) hKL2_lt
    calc minimalGalerkinRadiusL2 5 1 1 2 (m : ℝ) 2 (1 / 2)
        ≤ ENNReal.ofReal (K_L2 * (5 : ℝ) ^ (-(m : ℝ))) := hradL2_le
      _ < ENNReal.ofReal (doubleOverC 5 1 2 (m : ℝ)) :=
          (ENNReal.ofReal_lt_ofReal_iff hdouble_pos).mpr hKL2_lt
      _ = ENNReal.ofReal
            (doubleOverC 5 1 2 (m : ℝ) *
              ((1 : ℕ) : ℝ) ^ (-(m : ℝ) + 2 * ((5 : ℕ) : ℝ) - 1 / 2 + 1 / 2)) := by
          rw [Nat.cast_one, Real.one_rpow, mul_one]

end Papers.arxiv_2309_09710

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "Functional
   Donoho-Stark-Elad-Bruckstein-Ricaud-Torrésani Uncertainty Principle", arXiv:2304.03324 (v2),
   https://arxiv.org/abs/2304.03324v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.CyclicPlancherel
public import Mathlib.Analysis.MeanInequalities
public import Papers.arxiv_2304_03324.Characterization

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Functional Donoho-Stark-Elad-Bruckstein-Ricaud-Torrésani Uncertainty Principle

Formalizes the main theorem and full classical hierarchy of `arXiv:2304.03324v2`
(*Functional Donoho-Stark-Elad-Bruckstein-Ricaud-Torrésani Uncertainty Principle*,
K. Mahesh Krishna), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Theorem `\label{FDS}`** (`functional_donoho_stark`, `functional_donoho_stark_fin`, and
   `functional_donoho_stark_conjExponent`): for two `p`-Schauder frames `(f, τ)` and `(g, ω)`
   (`1 < p`, Hölder conjugate exponent `q = p / (p - 1)`) on a normed space `X` over `𝕜`
   (`[RCLike 𝕜]`) and any `x ≠ 0`,
   `1 / crossCoherence f ω ≤ ‖θ_f x‖₀^(1/p) * ‖θ_g x‖₀^(1/q)` and
   `1 / crossCoherence g τ ≤ ‖θ_g x‖₀^(1/p) * ‖θ_f x‖₀^(1/q)`.
2. **Corollary & Theorem `\label{RT}`** (`ricaud_torresani_uncertainty` and
   `ricaud_torresani_uncertainty_same_index`): Ricaud–Torrésani uncertainty principle for pairs
   of finite Parseval frames on a Hilbert space `H`, deduced from Theorem `\label{FDS}` at `p = 2`.
3. **Theorem `\label{EB}`** (`elad_bruckstein_uncertainty`, `elad_bruckstein_uncertainty_fin`,
   and `elad_bruckstein_uncertainty_same_index`): Elad–Bruckstein uncertainty principle for pairs
   of orthonormal bases on a Hilbert space `H`, deduced from Theorem `\label{RT}`.
4. **Theorem `\label{DS}`** (`donoho_stark_uncertainty_zmod`, `donoho_stark_uncertainty`, and
   `donoho_stark_uncertainty_dft`): Donoho–Stark uncertainty principle on `ℂ^d` for every `d : ℕ`,
   deduced from Theorem `\label{EB}` via the discrete Fourier orthonormal basis.

## Main declarations

* `Papers.arxiv_2304_03324.functional_donoho_stark`: main theorem (`DONOHO-STARK.tex`,
  Theorem `\label{FDS}`, Equation `\label{FDSUNCE}`).
* `Papers.arxiv_2304_03324.functional_donoho_stark_fin`: specialization to `Fin n` and `Fin m`
  matching Theorem `\label{FDS}` verbatim.
* `Papers.arxiv_2304_03324.functional_donoho_stark_conjExponent`: form parameterized directly by
  `1 < p` with explicit conjugate exponent `q = p / (p - 1)`.
* `Papers.arxiv_2304_03324.ricaud_torresani_uncertainty`: Ricaud–Torrésani uncertainty principle
  for Parseval frames (`DONOHO-STARK.tex`, Theorem `\label{RT}` and Corollary, lines 224–236).
* `Papers.arxiv_2304_03324.elad_bruckstein_uncertainty`: Elad–Bruckstein uncertainty principle
  for orthonormal bases (`DONOHO-STARK.tex`, Theorem `\label{EB}`).
* `Papers.arxiv_2304_03324.elad_bruckstein_uncertainty_fin`: `Fin n` specialization of
  `elad_bruckstein_uncertainty` for all `n : ℕ`.
* `Papers.arxiv_2304_03324.fourierOrthonormalBasisZMod`: unitary DFT orthonormal basis of
  `EuclideanSpace ℂ (ZMod d)`.
* `Papers.arxiv_2304_03324.fourierOrthonormalBasisFin`: unitary DFT orthonormal basis of
  `EuclideanSpace ℂ (Fin d)` for every `d : ℕ`.
* `Papers.arxiv_2304_03324.donoho_stark_uncertainty`: Donoho–Stark uncertainty principle on
  `EuclideanSpace ℂ (Fin d)` for every `d : ℕ` (`DONOHO-STARK.tex`, Theorem `\label{DS}`,
  Equation `\label{DSE}`).
* `Papers.arxiv_2304_03324.dftFin`: explicit discrete Fourier transform on `Fin d → ℂ` for every
  `d : ℕ`.
* `Papers.arxiv_2304_03324.donoho_stark_uncertainty_dft`: Donoho–Stark uncertainty principle
  stated for `dftFin` on `Fin d → ℂ` for every `d : ℕ`.

## Source correspondence

* `DONOHO-STARK.tex`, Section 1, Theorems `\label{DS}` (lines 103–108), `\label{EB}`
  (lines 113–118), `\label{RT}` (lines 120–125), and Section 2, Theorem `\label{FDS}`
  (lines 183–223) and Corollary (lines 224–236).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2304_03324

section FunctionalDonohoStark

variable {𝕜 X ι κ : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [Fintype ι] [Fintype κ]

/-- One-sided inequality of Theorem `\label{FDS}`: for two `p`-Schauder frames `(f, τ)` and
`(g, ω)` (`1 < p`, conjugate exponent `q`) and any nonzero `x : X`,
`1 / crossCoherence f ω ≤ (supportCard f x : ℝ) ^ (1 / p) * (supportCard g x : ℝ) ^ (1 / q)`. -/
private theorem functional_donoho_stark_one_side {p q : ℝ} (hpq : p.HolderConjugate q)
    {f : ι → StrongDual 𝕜 X} {τ : ι → X} {g : κ → StrongDual 𝕜 X} {ω : κ → X}
    (hf : IsPSchauderFrame 𝕜 p f τ) (hg : IsPSchauderFrame 𝕜 p g ω)
    {x : X} (hx : x ≠ 0) :
    1 / crossCoherence f ω ≤
      (supportCard f x : ℝ) ^ (1 / p) * (supportCard g x : ℝ) ^ (1 / q) := by
  classical
  have hp_pos : 0 < p := hpq.pos
  let sf : Finset ι := Finset.univ.filter fun j : ι ↦ f j x ≠ 0
  let sg : Finset κ := Finset.univ.filter fun k : κ ↦ g k x ≠ 0
  have hsf_card : (sf.card : ℝ) = (supportCard f x : ℝ) := by
    rw [supportCard_eq_card_filter]
  have hsg_card : (sg.card : ℝ) = (supportCard g x : ℝ) := by
    rw [supportCard_eq_card_filter]
  let C : ℝ := crossCoherence f ω
  have hC_nonneg : 0 ≤ C := crossCoherence_nonneg f ω
  have hC_pos : 0 < C := hf.crossCoherence_pos hg hx
  have hS_nonneg : 0 ≤ ∑ k ∈ sg, ‖g k x‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  -- Step 1: Bound `‖x‖ ^ p` via expansion in `(g, ω)` and triangle/coherence estimates.
  have hstep1 : ‖x‖ ^ p ≤ C ^ p * (supportCard f x : ℝ) * (∑ k ∈ sg, ‖g k x‖) ^ p := by
    have hnorm_sum : ‖x‖ ^ p = ∑ j ∈ sf, ‖f j x‖ ^ p := by
      rw [hf.norm_rpow_eq_sum x, sum_norm_rpow_eq_sum_support hp_pos f x]
    have hterm : ∀ j ∈ sf, ‖f j x‖ ^ p ≤ C ^ p * (∑ k ∈ sg, ‖g k x‖) ^ p := by
      intro j _
      have hfj_eq : f j x = ∑ k ∈ sg, g k x * f j (ω k) := by
        calc
          f j x = f j (∑ k : κ, g k x • ω k) := by rw [← hg.reconstruct x]
          _ = ∑ k : κ, g k x * f j (ω k) := by
            rw [map_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [map_smul, smul_eq_mul]
          _ = ∑ k ∈ sg, g k x * f j (ω k) := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk ↦ ?_
            have hgk : g k x = 0 := by
              by_contra hne
              exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩)
            simp [hgk]
      have hfj_le : ‖f j x‖ ≤ C * ∑ k ∈ sg, ‖g k x‖ := by
        rw [hfj_eq]
        calc
          ‖∑ k ∈ sg, g k x * f j (ω k)‖ ≤ ∑ k ∈ sg, ‖g k x * f j (ω k)‖ := norm_sum_le _ _
          _ ≤ ∑ k ∈ sg, ‖g k x‖ * C := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (norm_apply_le_crossCoherence f ω j k) (norm_nonneg _)
          _ = C * ∑ k ∈ sg, ‖g k x‖ := by rw [← Finset.sum_mul, mul_comm]
      calc
        ‖f j x‖ ^ p ≤ (C * ∑ k ∈ sg, ‖g k x‖) ^ p :=
          Real.rpow_le_rpow (norm_nonneg _) hfj_le hp_pos.le
        _ = C ^ p * (∑ k ∈ sg, ‖g k x‖) ^ p := Real.mul_rpow hC_nonneg hS_nonneg
    calc
      ‖x‖ ^ p = ∑ j ∈ sf, ‖f j x‖ ^ p := hnorm_sum
      _ ≤ ∑ _j ∈ sf, C ^ p * (∑ k ∈ sg, ‖g k x‖) ^ p := Finset.sum_le_sum hterm
      _ = (sf.card : ℝ) * (C ^ p * (∑ k ∈ sg, ‖g k x‖) ^ p) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ = C ^ p * (supportCard f x : ℝ) * (∑ k ∈ sg, ‖g k x‖) ^ p := by
        rw [hsf_card]
        ring
  -- Step 2: Apply Hölder's inequality on `sg` to bound `(∑ k ∈ sg, ‖g k x‖) ^ p`.
  have hholder : ∑ k ∈ sg, ‖g k x‖ ≤ (‖x‖ ^ p) ^ (1 / p) * (supportCard g x : ℝ) ^ (1 / q) := by
    have hraw := Real.inner_le_Lp_mul_Lq sg (fun k ↦ ‖g k x‖) (fun _ ↦ (1 : ℝ)) hpq
    simp only [mul_one, abs_norm, abs_one, Real.one_rpow, Finset.sum_const, nsmul_eq_mul] at hraw
    have hg_sum : ∑ k ∈ sg, ‖g k x‖ ^ p = ‖x‖ ^ p := by
      rw [hg.norm_rpow_eq_sum x, sum_norm_rpow_eq_sum_support hp_pos g x]
    rw [hg_sum, hsg_card] at hraw
    exact hraw
  have hholder_rpow : (∑ k ∈ sg, ‖g k x‖) ^ p ≤ ‖x‖ ^ p * (supportCard g x : ℝ) ^ (p / q) := by
    calc
      (∑ k ∈ sg, ‖g k x‖) ^ p ≤
          ((‖x‖ ^ p) ^ (1 / p) * (supportCard g x : ℝ) ^ (1 / q)) ^ p :=
        Real.rpow_le_rpow hS_nonneg hholder hp_pos.le
      _ = ((‖x‖ ^ p) ^ (1 / p)) ^ p * ((supportCard g x : ℝ) ^ (1 / q)) ^ p :=
        Real.mul_rpow (Real.rpow_nonneg (Real.rpow_nonneg (norm_nonneg _) _) _)
          (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ = ‖x‖ ^ p * (supportCard g x : ℝ) ^ (p / q) := by
        rw [← Real.rpow_mul (Real.rpow_nonneg (norm_nonneg _) _), one_div_mul_cancel hp_pos.ne',
          Real.rpow_one, ← Real.rpow_mul (Nat.cast_nonneg _), one_div_mul_eq_div]
  -- Step 3: Combine, cancel `‖x‖ ^ p > 0`, and take `(1 / p)`-th powers.
  have hxp_pos : 0 < ‖x‖ ^ p := Real.rpow_pos_of_pos (norm_pos_iff.mpr hx) p
  have hcomb :
      ‖x‖ ^ p ≤ ‖x‖ ^ p * (C ^ p * (supportCard f x : ℝ) * (supportCard g x : ℝ) ^ (p / q)) := by
    have hcoeff_nonneg : 0 ≤ C ^ p * (supportCard f x : ℝ) :=
      mul_nonneg (Real.rpow_nonneg hC_nonneg _) (Nat.cast_nonneg _)
    calc
      ‖x‖ ^ p ≤ C ^ p * (supportCard f x : ℝ) * (∑ k ∈ sg, ‖g k x‖) ^ p := hstep1
      _ ≤ C ^ p * (supportCard f x : ℝ) * (‖x‖ ^ p * (supportCard g x : ℝ) ^ (p / q)) :=
        mul_le_mul_of_nonneg_left hholder_rpow hcoeff_nonneg
      _ = ‖x‖ ^ p * (C ^ p * (supportCard f x : ℝ) * (supportCard g x : ℝ) ^ (p / q)) := by ring
  have hunit : 1 ≤ C ^ p * (supportCard f x : ℝ) * (supportCard g x : ℝ) ^ (p / q) := by
    have hmul : ‖x‖ ^ p * 1 ≤
        ‖x‖ ^ p * (C ^ p * (supportCard f x : ℝ) * (supportCard g x : ℝ) ^ (p / q)) := by
      simpa using hcomb
    exact le_of_mul_le_mul_left hmul hxp_pos
  have hroot :
      1 ≤ C * ((supportCard f x : ℝ) ^ (1 / p) * (supportCard g x : ℝ) ^ (1 / q)) := by
    have hr := Real.rpow_le_rpow zero_le_one hunit (one_div_nonneg.mpr hp_pos.le)
    rw [Real.one_rpow,
      Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hC_nonneg _) (Nat.cast_nonneg _))
        (Real.rpow_nonneg (Nat.cast_nonneg _) _),
      Real.mul_rpow (Real.rpow_nonneg hC_nonneg _) (Nat.cast_nonneg _),
      ← Real.rpow_mul hC_nonneg, mul_one_div_cancel hp_pos.ne', Real.rpow_one,
      ← Real.rpow_mul (Nat.cast_nonneg _), div_mul_eq_mul_div,
      mul_one_div_cancel hp_pos.ne', one_div] at hr
    simpa [mul_assoc] using hr
  exact (div_le_iff₀ hC_pos).mpr (by simpa [mul_comm] using hroot)

/-- **Functional Donoho–Stark–Elad–Bruckstein–Ricaud–Torrésani Uncertainty Principle**
(`DONOHO-STARK.tex`, Theorem `\label{FDS}`, Equation `\label{FDSUNCE}`):
for any two `p`-Schauder frames `(f, τ)` and `(g, ω)` (`1 < p`, Hölder conjugate exponent `q`) on a
normed space `X` over `𝕜` (`[RCLike 𝕜]`) and any nonzero `x : X`,
`1 / crossCoherence f ω ≤ ‖θ_f x‖₀^(1/p) * ‖θ_g x‖₀^(1/q)` and
`1 / crossCoherence g τ ≤ ‖θ_g x‖₀^(1/p) * ‖θ_f x‖₀^(1/q)`. -/
theorem functional_donoho_stark {p q : ℝ} (hpq : p.HolderConjugate q)
    {f : ι → StrongDual 𝕜 X} {τ : ι → X} {g : κ → StrongDual 𝕜 X} {ω : κ → X}
    (hf : IsPSchauderFrame 𝕜 p f τ) (hg : IsPSchauderFrame 𝕜 p g ω)
    {x : X} (hx : x ≠ 0) :
    (1 / crossCoherence f ω ≤
      (supportCard f x : ℝ) ^ (1 / p) * (supportCard g x : ℝ) ^ (1 / q)) ∧
    (1 / crossCoherence g τ ≤
      (supportCard g x : ℝ) ^ (1 / p) * (supportCard f x : ℝ) ^ (1 / q)) :=
  ⟨functional_donoho_stark_one_side hpq hf hg hx,
    functional_donoho_stark_one_side hpq hg hf hx⟩

/-- Specialization of `functional_donoho_stark` to `Fin n` and `Fin m` matching Theorem
`\label{FDS}` (`DONOHO-STARK.tex`, lines 183–187) verbatim. -/
theorem functional_donoho_stark_fin {n m : ℕ} {p q : ℝ}
    (hpq : p.HolderConjugate q)
    {f : Fin n → StrongDual 𝕜 X} {τ : Fin n → X}
    {g : Fin m → StrongDual 𝕜 X} {ω : Fin m → X}
    (hf : IsPSchauderFrame 𝕜 p f τ) (hg : IsPSchauderFrame 𝕜 p g ω)
    {x : X} (hx : x ≠ 0) :
    (1 / crossCoherence f ω ≤
      (supportCard f x : ℝ) ^ (1 / p) * (supportCard g x : ℝ) ^ (1 / q)) ∧
    (1 / crossCoherence g τ ≤
      (supportCard g x : ℝ) ^ (1 / p) * (supportCard f x : ℝ) ^ (1 / q)) :=
  functional_donoho_stark hpq hf hg hx

/-- Form of `functional_donoho_stark` parameterized solely by `{p : ℝ} (hp : 1 < p)` with explicit
conjugate index `q := p / (p - 1)` (`DONOHO-STARK.tex`, line 156 and Theorem `\label{FDS}`). -/
theorem functional_donoho_stark_conjExponent {p : ℝ} (hp : 1 < p)
    {f : ι → StrongDual 𝕜 X} {τ : ι → X} {g : κ → StrongDual 𝕜 X} {ω : κ → X}
    (hf : IsPSchauderFrame 𝕜 p f τ) (hg : IsPSchauderFrame 𝕜 p g ω)
    {x : X} (hx : x ≠ 0) :
    (1 / crossCoherence f ω ≤
      (supportCard f x : ℝ) ^ (1 / p) * (supportCard g x : ℝ) ^ (1 / (p / (p - 1)))) ∧
    (1 / crossCoherence g τ ≤
      (supportCard g x : ℝ) ^ (1 / p) * (supportCard f x : ℝ) ^ (1 / (p / (p - 1)))) :=
  functional_donoho_stark (Real.HolderConjugate.conjExponent hp) hf hg hx

end FunctionalDonohoStark

section RicaudTorresaniAndEladBruckstein

open scoped InnerProductSpace

variable {𝕜 H ι κ : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [Fintype ι] [Fintype κ]

/-- **Ricaud–Torrésani Uncertainty Principle** (`DONOHO-STARK.tex`, Theorem `\label{RT}` and
Corollary, lines 224–236), deduced directly from `functional_donoho_stark` at `p = q = 2`:
for any two finite Parseval frames `τ : ι → H` and `ω : κ → H` on a Hilbert space `H` and any
nonzero `h : H`,
`1 / (frameMutualCoherence 𝕜 τ ω) ^ 2 ≤ ‖θ_τ h‖₀ * ‖θ_ω h‖₀ ≤ ((‖θ_τ h‖₀ + ‖θ_ω h‖₀) / 2) ^ 2`. -/
theorem ricaud_torresani_uncertainty {τ : ι → H} {ω : κ → H}
    (hτ : FiniteFrame.IsParseval 𝕜 τ) (hω : FiniteFrame.IsParseval 𝕜 ω)
    {h : H} (hh : h ≠ 0) :
    1 / (frameMutualCoherence 𝕜 τ ω) ^ 2 ≤
      (frameSupportCard 𝕜 τ h : ℝ) * (frameSupportCard 𝕜 ω h : ℝ) ∧
    (frameSupportCard 𝕜 τ h : ℝ) * (frameSupportCard 𝕜 ω h : ℝ) ≤
      (((frameSupportCard 𝕜 τ h : ℝ) + (frameSupportCard 𝕜 ω h : ℝ)) / 2) ^ 2 := by
  have hf := isPSchauderFrame_of_isParseval hτ
  have hg := isPSchauderFrame_of_isParseval hω
  have hconj22 : (2 : ℝ).HolderConjugate 2 := ⟨by norm_num, by norm_num, by norm_num⟩
  have hmain := (functional_donoho_stark hconj22 hf hg hh).1
  rw [supportCard_parsevalDualFrame, supportCard_parsevalDualFrame, ← frameMutualCoherence_def]
    at hmain
  have hleft_nonneg : 0 ≤ 1 / frameMutualCoherence 𝕜 τ ω :=
    one_div_nonneg.mpr (frameMutualCoherence_nonneg τ ω)
  have hsq :
      (1 / frameMutualCoherence 𝕜 τ ω) ^ 2 ≤
        ((frameSupportCard 𝕜 τ h : ℝ) ^ ((1 : ℝ) / 2) *
          (frameSupportCard 𝕜 ω h : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 :=
    sq_le_sq.mpr (by
      rw [abs_of_nonneg hleft_nonneg,
        abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          (Real.rpow_nonneg (Nat.cast_nonneg _) _))]
      exact hmain)
  have hprod_eq :
      ((frameSupportCard 𝕜 τ h : ℝ) ^ ((1 : ℝ) / 2) *
        (frameSupportCard 𝕜 ω h : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 =
      (frameSupportCard 𝕜 τ h : ℝ) * (frameSupportCard 𝕜 ω h : ℝ) := by
    rw [mul_pow, ← Real.rpow_natCast ((frameSupportCard 𝕜 τ h : ℝ) ^ _),
      ← Real.rpow_natCast ((frameSupportCard 𝕜 ω h : ℝ) ^ _),
      ← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  rw [hprod_eq] at hsq
  refine ⟨?_, ?_⟩
  · simpa [one_div_pow] using hsq
  · nlinarith [sq_nonneg ((frameSupportCard 𝕜 τ h : ℝ) - (frameSupportCard 𝕜 ω h : ℝ))]

/-- Same-index specialization of `ricaud_torresani_uncertainty` for two Parseval frames
`τ ω : Fin n → H`, matching Theorem `\label{RT}` (`DONOHO-STARK.tex`, lines 120–125) verbatim. -/
theorem ricaud_torresani_uncertainty_same_index {n : ℕ}
    {τ ω : Fin n → H} (hτ : FiniteFrame.IsParseval 𝕜 τ) (hω : FiniteFrame.IsParseval 𝕜 ω)
    {h : H} (hh : h ≠ 0) :
    1 / (frameMutualCoherence 𝕜 τ ω) ^ 2 ≤
      (frameSupportCard 𝕜 τ h : ℝ) * (frameSupportCard 𝕜 ω h : ℝ) ∧
    (frameSupportCard 𝕜 τ h : ℝ) * (frameSupportCard 𝕜 ω h : ℝ) ≤
      (((frameSupportCard 𝕜 τ h : ℝ) + (frameSupportCard 𝕜 ω h : ℝ)) / 2) ^ 2 :=
  ricaud_torresani_uncertainty hτ hω hh

/-- **Elad–Bruckstein Uncertainty Principle** (`DONOHO-STARK.tex`, Theorem `\label{EB}`,
lines 113–118), deduced from `ricaud_torresani_uncertainty` since every orthonormal basis is a
Parseval frame: for any two finite orthonormal bases `b₁ : OrthonormalBasis ι 𝕜 H` and
`b₂ : OrthonormalBasis κ 𝕜 H` and any nonzero `h : H`,
`1 / (frameMutualCoherence 𝕜 b₁ b₂) ^ 2 ≤ b₁.supportCard h * b₂.supportCard h` and
`b₁.supportCard h * b₂.supportCard h ≤ ((b₁.supportCard h + b₂.supportCard h) / 2) ^ 2`. -/
theorem elad_bruckstein_uncertainty (b₁ : OrthonormalBasis ι 𝕜 H) (b₂ : OrthonormalBasis κ 𝕜 H)
    {h : H} (hh : h ≠ 0) :
    1 / (frameMutualCoherence 𝕜 b₁ b₂) ^ 2 ≤
      (b₁.supportCard h : ℝ) * (b₂.supportCard h : ℝ) ∧
    (b₁.supportCard h : ℝ) * (b₂.supportCard h : ℝ) ≤
      (((b₁.supportCard h : ℝ) + (b₂.supportCard h : ℝ)) / 2) ^ 2 := by
  have hrt := ricaud_torresani_uncertainty
    (FiniteFrame.isParseval_orthonormalBasis b₁) (FiniteFrame.isParseval_orthonormalBasis b₂) hh
  simpa [frameSupportCard_orthonormalBasis] using hrt

/-- `Fin n` specialization of `elad_bruckstein_uncertainty` for all `n : ℕ` (without `[NeZero n]`),
using `frameMutualCoherence 𝕜 b₁ b₂`. -/
theorem elad_bruckstein_uncertainty_fin {n : ℕ}
    (b₁ b₂ : OrthonormalBasis (Fin n) 𝕜 H) {h : H} (hh : h ≠ 0) :
    1 / (frameMutualCoherence 𝕜 b₁ b₂) ^ 2 ≤
      (b₁.supportCard h : ℝ) * (b₂.supportCard h : ℝ) ∧
    (b₁.supportCard h : ℝ) * (b₂.supportCard h : ℝ) ≤
      (((b₁.supportCard h : ℝ) + (b₂.supportCard h : ℝ)) / 2) ^ 2 :=
  elad_bruckstein_uncertainty b₁ b₂ hh

/-- Same-index specialization of `elad_bruckstein_uncertainty` for two orthonormal bases
`b₁ b₂ : OrthonormalBasis (Fin n) 𝕜 H` (`[NeZero n]`) written directly with
`OrthonormalBasis.mutualCoherence`, matching Theorem `\label{EB}` (`DONOHO-STARK.tex`,
lines 113–118) verbatim. -/
theorem elad_bruckstein_uncertainty_same_index {n : ℕ} [NeZero n]
    (b₁ b₂ : OrthonormalBasis (Fin n) 𝕜 H) {h : H} (hh : h ≠ 0) :
    1 / (b₁.mutualCoherence b₂) ^ 2 ≤
      (b₁.supportCard h : ℝ) * (b₂.supportCard h : ℝ) ∧
    (b₁.supportCard h : ℝ) * (b₂.supportCard h : ℝ) ≤
      (((b₁.supportCard h : ℝ) + (b₂.supportCard h : ℝ)) / 2) ^ 2 := by
  have heb := elad_bruckstein_uncertainty b₁ b₂ hh
  simpa [frameMutualCoherence_orthonormalBasis] using heb

end RicaudTorresaniAndEladBruckstein

section DonohoStark

open scoped InnerProductSpace

private lemma norm_stdAddChar_eq_one (d : ℕ) [NeZero d] (x : ZMod d) :
    ‖ZMod.stdAddChar x‖ = 1 := by
  have hx : x = ((x.val : ℤ) : ZMod d) := by simp
  rw [hx, ZMod.stdAddChar_coe,
    show 2 * Real.pi * Complex.I * ((x.val : ℤ) : ℂ) / (d : ℂ) =
      ((2 * Real.pi * (x.val : ℝ) / (d : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- The unitary discrete Fourier orthonormal basis of `EuclideanSpace ℂ (ZMod d)` (`[NeZero d]`),
obtained by pulling back the standard basis along `ZMod.unitaryDFT d`. -/
noncomputable def fourierOrthonormalBasisZMod (d : ℕ) [NeZero d] :
    OrthonormalBasis (ZMod d) ℂ (EuclideanSpace ℂ (ZMod d)) :=
  (EuclideanSpace.basisFun (ZMod d) ℂ).map (ZMod.unitaryDFT d).symm

/-- Definitional equation for `fourierOrthonormalBasisZMod`. -/
theorem fourierOrthonormalBasisZMod_def (d : ℕ) [NeZero d] :
    fourierOrthonormalBasisZMod d =
      (EuclideanSpace.basisFun (ZMod d) ℂ).map (ZMod.unitaryDFT d).symm := by rfl

/-- Representation coordinates in `fourierOrthonormalBasisZMod d` equal `ZMod.unitaryDFT d h`. -/
@[simp]
theorem fourierOrthonormalBasisZMod_repr (d : ℕ) [NeZero d] (h : EuclideanSpace ℂ (ZMod d)) :
    (fourierOrthonormalBasisZMod d).repr h = ZMod.unitaryDFT d h := by
  ext k
  rw [(fourierOrthonormalBasisZMod d).repr_apply_apply, fourierOrthonormalBasisZMod_def,
    OrthonormalBasis.map_apply, (ZMod.unitaryDFT d).symm.inner_map_eq_flip,
    EuclideanSpace.basisFun_inner]
  simp

private lemma norm_inner_basisFun_fourierOrthonormalBasisZMod (d : ℕ) [NeZero d] (j k : ZMod d) :
    ‖⟪EuclideanSpace.basisFun (ZMod d) ℂ j, fourierOrthonormalBasisZMod d k⟫_ℂ‖ =
      1 / Real.sqrt d := by
  have hd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d))
  have h1 :
      ⟪EuclideanSpace.basisFun (ZMod d) ℂ j,
        (ZMod.unitaryDFT d).symm (EuclideanSpace.basisFun (ZMod d) ℂ k)⟫_ℂ =
      ⟪ZMod.unitaryDFT d (EuclideanSpace.basisFun (ZMod d) ℂ j),
        EuclideanSpace.basisFun (ZMod d) ℂ k⟫_ℂ :=
    ((ZMod.unitaryDFT d).inner_map_eq_flip _ _).symm
  rw [fourierOrthonormalBasisZMod_def, OrthonormalBasis.map_apply, h1, norm_inner_symm,
    EuclideanSpace.basisFun_inner, ZMod.unitaryDFT_apply]
  have hbasis : WithLp.ofLp (EuclideanSpace.basisFun (ZMod d) ℂ j) =
      Pi.single j (1 : ℂ) := by
    ext t
    simp [EuclideanSpace.basisFun_apply, Pi.single_apply]
  rw [hbasis, ZMod.dft_delta, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg hd_pos.le, norm_stdAddChar_eq_one, mul_one, one_div]

/-- The mutual coherence between the canonical basis and `fourierOrthonormalBasisZMod d` is
`1 / Real.sqrt d`. -/
theorem mutualCoherence_basisFun_fourierOrthonormalBasisZMod (d : ℕ) [NeZero d] :
    (EuclideanSpace.basisFun (ZMod d) ℂ).mutualCoherence (fourierOrthonormalBasisZMod d) =
      1 / Real.sqrt d := by
  refine le_antisymm
    ((OrthonormalBasis.mutualCoherence_le_iff _ _).mpr fun j k ↦
      (norm_inner_basisFun_fourierOrthonormalBasisZMod d j k).le) ?_
  calc
    1 / Real.sqrt d =
        ‖⟪EuclideanSpace.basisFun (ZMod d) ℂ 0, fourierOrthonormalBasisZMod d 0⟫_ℂ‖ :=
      (norm_inner_basisFun_fourierOrthonormalBasisZMod d 0 0).symm
    _ ≤ (EuclideanSpace.basisFun (ZMod d) ℂ).mutualCoherence (fourierOrthonormalBasisZMod d) :=
      (EuclideanSpace.basisFun (ZMod d) ℂ).norm_inner_le_mutualCoherence _ 0 0

/-- Support cardinality of `h` in `fourierOrthonormalBasisZMod d` equals
`(Function.support (ZMod.dft (WithLp.ofLp h))).ncard`. -/
theorem fourierOrthonormalBasisZMod_supportCard_eq_ncard_dft (d : ℕ) [NeZero d]
    (h : EuclideanSpace ℂ (ZMod d)) :
    (fourierOrthonormalBasisZMod d).supportCard h =
      (Function.support (ZMod.dft (WithLp.ofLp h))).ncard := by
  have hsqrt_ne : ((Real.sqrt d : ℂ)⁻¹) ≠ 0 := by
    apply inv_ne_zero
    exact Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d))).ne'
  rw [OrthonormalBasis.supportCard_eq_ncard_support]
  congr 1
  ext k
  simp [ZMod.unitaryDFT_apply, hsqrt_ne]

/-- **Donoho–Stark Uncertainty Principle on `ZMod d`** (`DONOHO-STARK.tex`, Theorem `\label{DS}`),
deduced from `elad_bruckstein_uncertainty` applied to the standard and Fourier orthonormal bases
of `EuclideanSpace ℂ (ZMod d)` (`[NeZero d]`). -/
theorem donoho_stark_uncertainty_zmod (d : ℕ) [NeZero d]
    (h : EuclideanSpace ℂ (ZMod d)) (hh : h ≠ 0) :
    (d : ℝ) ≤
      ((Function.support (WithLp.ofLp h)).ncard : ℝ) *
        ((Function.support (ZMod.dft (WithLp.ofLp h))).ncard : ℝ) ∧
    ((Function.support (WithLp.ofLp h)).ncard : ℝ) *
        ((Function.support (ZMod.dft (WithLp.ofLp h))).ncard : ℝ) ≤
      ((((Function.support (WithLp.ofLp h)).ncard : ℝ) +
        ((Function.support (ZMod.dft (WithLp.ofLp h))).ncard : ℝ)) / 2) ^ 2 := by
  have heb := elad_bruckstein_uncertainty
    (EuclideanSpace.basisFun (ZMod d) ℂ) (fourierOrthonormalBasisZMod d) hh
  rw [frameMutualCoherence_orthonormalBasis, mutualCoherence_basisFun_fourierOrthonormalBasisZMod,
    one_div_pow, one_div_one_div, Real.sq_sqrt (Nat.cast_nonneg d),
    OrthonormalBasis.supportCard_eq_ncard_support (EuclideanSpace.basisFun (ZMod d) ℂ),
    fourierOrthonormalBasisZMod_supportCard_eq_ncard_dft] at heb
  exact heb

/-- The unitary discrete Fourier orthonormal basis of `EuclideanSpace ℂ (Fin d)` for every `d : ℕ`,
defined trivially for `d = 0` and transported from `fourierOrthonormalBasisZMod d` along
`(ZMod.finEquiv d).symm` for `d ≠ 0`. -/
noncomputable def fourierOrthonormalBasisFin (d : ℕ) :
    OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)) :=
  if h0 : d = 0 then
    h0 ▸ EuclideanSpace.basisFun (Fin 0) ℂ
  else
    let _ : NeZero d := ⟨h0⟩
    ((fourierOrthonormalBasisZMod d).reindex (ZMod.finEquiv d).symm.toEquiv).map
      (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (ZMod.finEquiv d).symm.toEquiv)

/-- Definitional equation for `fourierOrthonormalBasisFin`. -/
theorem fourierOrthonormalBasisFin_def (d : ℕ) :
    fourierOrthonormalBasisFin d =
      if h0 : d = 0 then
        h0 ▸ EuclideanSpace.basisFun (Fin 0) ℂ
      else
        let _ : NeZero d := ⟨h0⟩
        ((fourierOrthonormalBasisZMod d).reindex (ZMod.finEquiv d).symm.toEquiv).map
          (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (ZMod.finEquiv d).symm.toEquiv) := by
  unfold fourierOrthonormalBasisFin
  split_ifs with h0
  · subst h0
    rfl
  · rfl

private theorem fourierOrthonormalBasisFin_eq_of_neZero (d : ℕ) [NeZero d] :
    fourierOrthonormalBasisFin d =
      ((fourierOrthonormalBasisZMod d).reindex (ZMod.finEquiv d).symm.toEquiv).map
        (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (ZMod.finEquiv d).symm.toEquiv) := by
  rw [fourierOrthonormalBasisFin_def, dite_eq_right]
  intro h0
  exact False.elim (NeZero.ne d h0)

/-- Every entry of the transition matrix between `EuclideanSpace.basisFun (Fin d) ℂ` and
`fourierOrthonormalBasisFin d` has modulus `1 / Real.sqrt d`. -/
theorem norm_inner_basisFun_fourierOrthonormalBasisFin (d : ℕ) (i j : Fin d) :
    ‖⟪EuclideanSpace.basisFun (Fin d) ℂ i, fourierOrthonormalBasisFin d j⟫_ℂ‖ =
      1 / Real.sqrt d := by
  let _ : NeZero d := ⟨Nat.ne_of_gt (Fin.pos i)⟩
  let e : Fin d ≃ ZMod d := (ZMod.finEquiv d).toEquiv
  let U := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e.symm
  have hbasis_i : EuclideanSpace.basisFun (Fin d) ℂ i =
      U (EuclideanSpace.basisFun (ZMod d) ℂ (e i)) := by
    ext k
    simp [U, e, EuclideanSpace.basisFun_apply]
  have hbasis_j : fourierOrthonormalBasisFin d j =
      U (fourierOrthonormalBasisZMod d (e j)) := by
    rw [fourierOrthonormalBasisFin_eq_of_neZero, OrthonormalBasis.map_apply,
      OrthonormalBasis.reindex_apply]
    rfl
  rw [hbasis_i, hbasis_j, U.inner_map_map]
  exact norm_inner_basisFun_fourierOrthonormalBasisZMod d (e i) (e j)

/-- The mutual coherence between `EuclideanSpace.basisFun (Fin d) ℂ` and
`fourierOrthonormalBasisFin d` is `1 / Real.sqrt d`. -/
theorem mutualCoherence_basisFun_fourierOrthonormalBasisFin (d : ℕ) [NeZero d] :
    (EuclideanSpace.basisFun (Fin d) ℂ).mutualCoherence (fourierOrthonormalBasisFin d) =
      1 / Real.sqrt d := by
  refine le_antisymm
    ((OrthonormalBasis.mutualCoherence_le_iff _ _).mpr fun i j ↦
      (norm_inner_basisFun_fourierOrthonormalBasisFin d i j).le) ?_
  calc
    1 / Real.sqrt d =
        ‖⟪EuclideanSpace.basisFun (Fin d) ℂ ⟨0, NeZero.pos d⟩,
          fourierOrthonormalBasisFin d ⟨0, NeZero.pos d⟩⟫_ℂ‖ :=
      (norm_inner_basisFun_fourierOrthonormalBasisFin d _ _).symm
    _ ≤ (EuclideanSpace.basisFun (Fin d) ℂ).mutualCoherence (fourierOrthonormalBasisFin d) :=
      (EuclideanSpace.basisFun (Fin d) ℂ).norm_inner_le_mutualCoherence _ _ _

/-- **Donoho–Stark Uncertainty Principle** (`DONOHO-STARK.tex`, Theorem `\label{DS}`, Equation
`\label{DSE}`, lines 103–108), deduced from `elad_bruckstein_uncertainty`: for every `d : ℕ`
and every `h ∈ ℂ^d \ {0}`, `d ≤ ‖h‖₀ * ‖ĥ‖₀ ≤ ((‖h‖₀ + ‖ĥ‖₀) / 2) ^ 2`. -/
theorem donoho_stark_uncertainty (d : ℕ) (h : EuclideanSpace ℂ (Fin d)) (hh : h ≠ 0) :
    (d : ℝ) ≤
      ((EuclideanSpace.basisFun (Fin d) ℂ).supportCard h : ℝ) *
        ((fourierOrthonormalBasisFin d).supportCard h : ℝ) ∧
    ((EuclideanSpace.basisFun (Fin d) ℂ).supportCard h : ℝ) *
        ((fourierOrthonormalBasisFin d).supportCard h : ℝ) ≤
      ((((EuclideanSpace.basisFun (Fin d) ℂ).supportCard h : ℝ) +
        ((fourierOrthonormalBasisFin d).supportCard h : ℝ)) / 2) ^ 2 := by
  by_cases h0 : d = 0
  · subst h0
    exact False.elim (hh (Subsingleton.elim h 0))
  · let _ : NeZero d := ⟨h0⟩
    have heb := elad_bruckstein_uncertainty_same_index
      (EuclideanSpace.basisFun (Fin d) ℂ) (fourierOrthonormalBasisFin d) hh
    rw [mutualCoherence_basisFun_fourierOrthonormalBasisFin, one_div_pow, one_div_one_div,
      Real.sq_sqrt (Nat.cast_nonneg d)] at heb
    exact heb

/-- Explicit discrete Fourier transform `ĥ(k) = ∑_{j=0}^{d-1} h(j) e^{-2π i j k / d}` on
`Fin d → ℂ` for every `d : ℕ`. -/
noncomputable def dftFin {d : ℕ} (h : Fin d → ℂ) (k : Fin d) : ℂ :=
  ∑ j : Fin d, h j * Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (k : ℂ) / (d : ℂ))

/-- Definitional equation for `dftFin`. -/
theorem dftFin_def {d : ℕ} (h : Fin d → ℂ) (k : Fin d) :
    dftFin h k =
      ∑ j : Fin d,
        h j * Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (k : ℂ) / (d : ℂ)) := by rfl

/-- Identification of `dftFin` with `ZMod.dft` along `ZMod.finEquiv d` when `[NeZero d]`. -/
theorem dftFin_eq_zmod_dft {d : ℕ} [NeZero d] (h : Fin d → ℂ) (k : Fin d) :
    dftFin h k =
      ZMod.dft (fun j : ZMod d ↦ h ((ZMod.finEquiv d).symm j)) (ZMod.finEquiv d k) := by
  let e : Fin d ≃ ZMod d := (ZMod.finEquiv d).toEquiv
  rw [dftFin_def, ZMod.dft_apply, ← e.sum_comp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hval_j : (e j).val = j.val := by
    rcases d with _ | n
    · exact False.elim (NeZero.ne 0 rfl)
    · rfl
  have hval_k : (e k).val = k.val := by
    rcases d with _ | n
    · exact False.elim (NeZero.ne 0 rfl)
    · rfl
  have hneg : -(e j * e k) = ((-((j.val : ℤ) * (k.val : ℤ)) : ℤ) : ZMod d) := by
    rw [← ZMod.natCast_zmod_val (e j), ← ZMod.natCast_zmod_val (e k), hval_j, hval_k]
    push_cast
    ring
  have hchar : ZMod.stdAddChar (-(e j * e k)) =
      Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (k : ℂ) / (d : ℂ)) := by
    rw [hneg, ZMod.stdAddChar_coe]
    congr 1
    push_cast
    ring
  change h j * Complex.exp _ = ZMod.stdAddChar (-(e j * e k)) • h (e.symm (e j))
  rw [e.symm_apply_apply, hchar, smul_eq_mul, mul_comm]

/-- Support cardinality of `h` in `fourierOrthonormalBasisFin d` equals
`(Function.support (dftFin (WithLp.ofLp h))).ncard` for every `d : ℕ`. -/
theorem fourierOrthonormalBasisFin_supportCard_eq_ncard_dftFin (d : ℕ)
    (h : EuclideanSpace ℂ (Fin d)) :
    (fourierOrthonormalBasisFin d).supportCard h =
      (Function.support (dftFin (WithLp.ofLp h))).ncard := by
  by_cases h0 : d = 0
  · subst h0
    rw [OrthonormalBasis.supportCard_eq_ncard_support]
    have hs1 : Function.support ((fourierOrthonormalBasisFin 0).repr h) = ∅ :=
      Set.eq_empty_of_isEmpty _
    have hs2 : Function.support (dftFin (WithLp.ofLp h)) = ∅ :=
      Set.eq_empty_of_isEmpty _
    rw [hs1, hs2]
  · let _ : NeZero d := ⟨h0⟩
    let e : Fin d ≃ ZMod d := (ZMod.finEquiv d).toEquiv
    let U := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e.symm
    let hZ : EuclideanSpace ℂ (ZMod d) := WithLp.toLp 2 (fun j : ZMod d ↦ h (e.symm j))
    have hUhZ : U hZ = h := by
      ext i
      simp [U, hZ, e]
    have hrepr (k : Fin d) :
        (fourierOrthonormalBasisFin d).repr h k =
          (fourierOrthonormalBasisZMod d).repr hZ (e k) := by
      rw [(fourierOrthonormalBasisFin d).repr_apply_apply,
        (fourierOrthonormalBasisZMod d).repr_apply_apply,
        fourierOrthonormalBasisFin_eq_of_neZero, OrthonormalBasis.map_apply,
        OrthonormalBasis.reindex_apply, ← hUhZ]
      exact U.inner_map_map _ _
    have hsupp1 :
        (fourierOrthonormalBasisFin d).supportCard h =
          (fourierOrthonormalBasisZMod d).supportCard hZ := by
      rw [OrthonormalBasis.supportCard_eq_ncard_support,
        OrthonormalBasis.supportCard_eq_ncard_support]
      have hset :
          Function.support ((fourierOrthonormalBasisZMod d).repr hZ) =
            e '' Function.support ((fourierOrthonormalBasisFin d).repr h) := by
        ext j
        refine ⟨fun hj ↦ ⟨e.symm j, ?_, e.apply_symm_apply j⟩, ?_⟩
        · simp only [Function.mem_support, hrepr, e.apply_symm_apply]
          exact hj
        · rintro ⟨k, hk, rfl⟩
          simpa [hrepr] using hk
      rw [hset, Set.ncard_image_of_injective _ e.injective]
    have hZ_ofLp :
        WithLp.ofLp hZ = fun j : ZMod d ↦ WithLp.ofLp h ((ZMod.finEquiv d).symm j) := rfl
    have hsupp2 :
        (Function.support (ZMod.dft (WithLp.ofLp hZ))).ncard =
          (Function.support (dftFin (WithLp.ofLp h))).ncard := by
      rw [hZ_ofLp]
      have hset :
          Function.support (ZMod.dft (fun j : ZMod d ↦ WithLp.ofLp h ((ZMod.finEquiv d).symm j))) =
            e '' Function.support (dftFin (WithLp.ofLp h)) := by
        ext j
        refine ⟨fun hj ↦ ⟨e.symm j, ?_, e.apply_symm_apply j⟩, ?_⟩
        · simp only [Function.mem_support, dftFin_eq_zmod_dft] at hj ⊢
          simpa [e] using hj
        · rintro ⟨k, hk, rfl⟩
          simp only [Function.mem_support, dftFin_eq_zmod_dft] at hk ⊢
          simpa [e] using hk
      rw [hset, Set.ncard_image_of_injective _ e.injective]
    rw [hsupp1, fourierOrthonormalBasisZMod_supportCard_eq_ncard_dft, hsupp2]

/-- **Donoho–Stark Uncertainty Principle in explicit coordinate form** (`DONOHO-STARK.tex`,
Theorem `\label{DS}`, Equation `\label{DSE}`): for every `d : ℕ` and every `h : Fin d → ℂ` with
`h ≠ 0`, `d ≤ ‖h‖₀ * ‖dftFin h‖₀ ≤ ((‖h‖₀ + ‖dftFin h‖₀) / 2) ^ 2`. -/
theorem donoho_stark_uncertainty_dft (d : ℕ) (h : Fin d → ℂ) (hh : h ≠ 0) :
    (d : ℝ) ≤
      ((Function.support h).ncard : ℝ) * ((Function.support (dftFin h)).ncard : ℝ) ∧
    ((Function.support h).ncard : ℝ) * ((Function.support (dftFin h)).ncard : ℝ) ≤
      ((((Function.support h).ncard : ℝ) + ((Function.support (dftFin h)).ncard : ℝ)) / 2) ^ 2 := by
  let hLp : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 h
  have hhLp : hLp ≠ 0 := by
    intro h0
    apply hh
    exact congr_arg WithLp.ofLp h0
  have hds := donoho_stark_uncertainty d hLp hhLp
  rw [OrthonormalBasis.supportCard_eq_ncard_support (EuclideanSpace.basisFun (Fin d) ℂ),
    fourierOrthonormalBasisFin_supportCard_eq_ncard_dftFin] at hds
  exact hds

end DonohoStark

end Papers.arxiv_2304_03324

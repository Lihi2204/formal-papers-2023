module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingtian Liu, Élie Awwad, Yves Jaouën,
   "Multi-dimensional Energy Limitation in Sphere Shaping for Nonlinear Interference Noise
   Mitigation", arXiv:2311.17726 (v1), https://arxiv.org/abs/2311.17726v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.SphereShaping.Basic
public import PaperLib.InformationTheory.Coding.SphereShaping.Dispersion
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Complex.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# PDM-$M$-QAM Constellations, Multi-Dimensional ESS Mapping, and PAS Link Rates

Formalization of PDM-$M$-QAM constellations, $1\mathrm{D}$/$2\mathrm{D}$/$4\mathrm{D}$ enumerative
sphere shaping (ESS) mapping architectures, peak $4\mathrm{D}$ energy reduction, and probabilistic
amplitude shaping (PAS) link rates from Jingtian Liu, Élie Awwad, and Yves Jaouën,
*Multi-dimensional Energy Limitation in Sphere Shaping for Nonlinear Interference Noise Mitigation*
(`arXiv:2311.17726v1`, Sections I–II and III):

1. **PDM-$M$-QAM constellations (`EuclideanSpace ℂ (Fin 2)`)**: $64$-QAM unipolar alphabet
   `qam64Alphabet = {1, 3, 5, 7}`, bipolar sign factor `signReal`, $2\mathrm{D}$ QAM symbols
   `qam2DSymbol`, $4\mathrm{D}$ dual-polarization symbols `pdm4DSymbol` over polarizations $X, Y$,
   sign-invariance (`normSq_qam2DSymbol`, `normSq_pdm4DSymbol`), and $m$-slot block mapping
   `pdm4DSymbolBlock` with total energy `sum_normSq_pdm4DSymbolBlock`.
2. **$1\mathrm{D}$, $2\mathrm{D}$, and $4\mathrm{D}$ ESS mapping (Section II)**: length-`(4 * m)`
   codebooks `ess1DMapCodebook` (four length-`m` $1\mathrm{D}$ blocks across $X_I, X_Q, Y_I, Y_Q$),
   `ess2DMapCodebook` (two length-`(2 * m)` $2\mathrm{D}$ blocks across $X, Y$), and
   `ess4DMapCodebook` (single length-`(4 * m)` $4\mathrm{D}$ block), inclusions, and peak
   $4\mathrm{D}$ slot energy reduction (`peak_slot_energy_ess4DMap_le` vs.
   `exists_peak_slot_energy_ess1DMap`).
3. **PAS bit rates and Section III link rates**: `pasNetBitRate4D`, `pasRawBitRateGbps`,
   `pasNetBitRateGbps`, $64$-QAM $8\text{ bits/4D}$ rate (`pasNetBitRate4D_qam64_paper`),
   $205\text{-km}$ $50\text{-GBaud}$ single-span link (`pasRates_singleSpan205km_paper`), and
   $5\times 80\text{-km}$ $110\text{-GBaud}$ multi-span link (`pasRates_multiSpan400km_paper`).

## Main declarations

* `qam64Alphabet`, `qam64Alphabet_eq`, `card_qam64Alphabet`, `signReal`, `signReal_sq`,
  `qam2DSymbol`, `pdm4DSymbol`, `normSq_qam2DSymbol`, `normSq_pdm4DSymbol`,
  `pdm4DSymbolBlock`, `sum_normSq_pdm4DSymbolBlock`.
* `dim1DSubseq`, `pol2DSubseq`, `ess1DMapCodebook`, `ess2DMapCodebook`, `ess4DMapCodebook`,
  `ess4DMapCodebook_subset_ess1DMapCodebook`, `ess2DMapCodebook_subset_ess1DMapCodebook`,
  `ess4DMapCodebook_subset_ess2DMapCodebook`, `peak_slot_energy_ess4DMap_le`,
  `normSq_pdm4DSymbolBlock_ess4DMap_le`, `peakSlotSeq`, `exists_peak_slot_energy_ess1DMap`,
  `qam64_ess4D_vs_ess1D_peak_witness`.
* `pasNetBitRate4D`, `pasRawBitRateGbps`, `pasNetBitRateGbps`, `pasNetBitRate4D_qam64_paper`,
  `pasRates_singleSpan205km_paper`, `pasRates_multiSpan400km_paper`.

## Source correspondence

* `arXiv:2311.17726v1`, Sections I–II: `qam64Alphabet`, `pdm4DSymbol`, `pdm4DSymbolBlock`,
  `ess1DMapCodebook`, `ess2DMapCodebook`, `ess4DMapCodebook`, `peak_slot_energy_ess4DMap_le`,
  `exists_peak_slot_energy_ess1DMap`.
* `arXiv:2311.17726v1`, Sections II–III: `pasNetBitRate4D`, `pasRawBitRateGbps`,
  `pasNetBitRateGbps`, `pasNetBitRate4D_qam64_paper`, `pasRates_singleSpan205km_paper`,
  `pasRates_multiSpan400km_paper`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_17726

open PaperLib.InformationTheory

/-! ### 1. PDM-$M$-QAM Constellations on `EuclideanSpace ℂ (Fin 2)` -/

section Constellation

/-- Unipolar $4$-amplitude alphabet `{1, 3, 5, 7}` of $64$-QAM (`oddAmplitudeAlphabet 4`). -/
def qam64Alphabet : Finset ℕ := SphereShaping.oddAmplitudeAlphabet 4

/-- Definitional unfolding of `qam64Alphabet`. -/
theorem qam64Alphabet_def : qam64Alphabet = SphereShaping.oddAmplitudeAlphabet 4 := rfl

/-- Concrete enumeration `qam64Alphabet = {1, 3, 5, 7}` of the $64$-QAM unipolar amplitudes. -/
theorem qam64Alphabet_eq : qam64Alphabet = {1, 3, 5, 7} := by
  rw [qam64Alphabet_def, SphereShaping.oddAmplitudeAlphabet_four]

/-- Cardinality of `qam64Alphabet` is `4`. -/
@[simp, grind =]
theorem card_qam64Alphabet : qam64Alphabet.card = 4 := by
  rw [qam64Alphabet_def, SphereShaping.card_oddAmplitudeAlphabet]

/-- Membership characterization of `qam64Alphabet`. -/
@[simp, grind =]
theorem mem_qam64Alphabet_iff {a : ℕ} :
    a ∈ qam64Alphabet ↔ a = 1 ∨ a = 3 ∨ a = 5 ∨ a = 7 := by
  rw [qam64Alphabet_eq]; simp

/-- Every amplitude in `qam64Alphabet` is strictly positive. -/
theorem pos_of_mem_qam64Alphabet {a : ℕ} (ha : a ∈ qam64Alphabet) : 0 < a := by
  rw [qam64Alphabet_def] at ha
  exact SphereShaping.pos_of_mem_oddAmplitudeAlphabet ha

/-- Bipolar sign factor `±1` associated with a sign bit `b : Bool`. -/
def signReal (b : Bool) : ℝ := if b then 1 else -1

/-- Definitional unfolding of `signReal`. -/
theorem signReal_def (b : Bool) : signReal b = if b then 1 else -1 := rfl

/-- Evaluation of `signReal` on `true`. -/
@[simp, grind =]
theorem signReal_true : signReal true = 1 := rfl

/-- Evaluation of `signReal` on `false`. -/
@[simp, grind =]
theorem signReal_false : signReal false = -1 := rfl

/-- Squaring `signReal b` always yields `1`. -/
@[simp, grind =]
theorem signReal_sq (b : Bool) : signReal b ^ 2 = 1 := by cases b <;> norm_num

/-- `signReal b` is always nonzero. -/
@[simp]
theorem signReal_ne_zero (b : Bool) : signReal b ≠ 0 := by cases b <;> norm_num

/-- Single-polarization $2\mathrm{D}$ square $M$-QAM symbol `(±a_I) + i (±a_Q) : ℂ`. -/
def qam2DSymbol (bI bQ : Bool) (aI aQ : ℕ) : ℂ :=
  ⟨signReal bI * (aI : ℝ), signReal bQ * (aQ : ℝ)⟩

/-- Definitional unfolding of `qam2DSymbol`. -/
theorem qam2DSymbol_def (bI bQ : Bool) (aI aQ : ℕ) :
    qam2DSymbol bI bQ aI aQ = ⟨signReal bI * (aI : ℝ), signReal bQ * (aQ : ℝ)⟩ := rfl

/-- In-phase (real) component of `qam2DSymbol`. -/
@[simp, grind =]
theorem qam2DSymbol_re (bI bQ : Bool) (aI aQ : ℕ) :
    (qam2DSymbol bI bQ aI aQ).re = signReal bI * (aI : ℝ) := rfl

/-- Quadrature (imaginary) component of `qam2DSymbol`. -/
@[simp, grind =]
theorem qam2DSymbol_im (bI bQ : Bool) (aI aQ : ℕ) :
    (qam2DSymbol bI bQ aI aQ).im = signReal bQ * (aQ : ℝ) := rfl

/-- Sign-invariance of $2\mathrm{D}$ QAM symbol energy:
`‖qam2DSymbol bI bQ aI aQ‖ ^ 2 = aI ^ 2 + aQ ^ 2`. -/
@[simp, grind =]
theorem normSq_qam2DSymbol (bI bQ : Bool) (aI aQ : ℕ) :
    ‖qam2DSymbol bI bQ aI aQ‖ ^ 2 = (aI : ℝ) ^ 2 + (aQ : ℝ) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, qam2DSymbol_re, qam2DSymbol_im]
  have h1 : signReal bI ^ 2 = 1 := signReal_sq bI
  have h2 : signReal bQ ^ 2 = 1 := signReal_sq bQ
  linear_combination (aI : ℝ) ^ 2 * h1 + (aQ : ℝ) ^ 2 * h2

private lemma signReal_mul_nat_inj {b₁ b₂ : Bool} {a₁ a₂ : ℕ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (h : signReal b₁ * (a₁ : ℝ) = signReal b₂ * (a₂ : ℝ)) : b₁ = b₂ ∧ a₁ = a₂ := by
  have ha₁_pos : (0 : ℝ) < a₁ := Nat.cast_pos.mpr ha₁
  have ha₂_pos : (0 : ℝ) < a₂ := Nat.cast_pos.mpr ha₂
  have hb : b₁ = b₂ := by
    cases b₁ <;> cases b₂ <;> simp only [signReal_true, signReal_false] at h <;>
      first | rfl | linarith
  subst hb
  exact ⟨rfl, Nat.cast_injective (mul_left_cancel₀ (signReal_ne_zero b₁) h)⟩

/-- Injectivity of `qam2DSymbol` on positive unipolar amplitudes. -/
theorem qam2DSymbol_inj_of_pos {bI₁ bQ₁ bI₂ bQ₂ : Bool} {aI₁ aQ₁ aI₂ aQ₂ : ℕ}
    (haI₁ : 0 < aI₁) (haQ₁ : 0 < aQ₁) (haI₂ : 0 < aI₂) (haQ₂ : 0 < aQ₂)
    (h : qam2DSymbol bI₁ bQ₁ aI₁ aQ₁ = qam2DSymbol bI₂ bQ₂ aI₂ aQ₂) :
    bI₁ = bI₂ ∧ bQ₁ = bQ₂ ∧ aI₁ = aI₂ ∧ aQ₁ = aQ₂ := by
  obtain ⟨hbI, haI⟩ := signReal_mul_nat_inj haI₁ haI₂
    (by simpa [qam2DSymbol_re] using congrArg Complex.re h)
  obtain ⟨hbQ, haQ⟩ := signReal_mul_nat_inj haQ₁ haQ₂
    (by simpa [qam2DSymbol_im] using congrArg Complex.im h)
  exact ⟨hbI, hbQ, haI, haQ⟩

/-- Four-dimensional dual-polarization PDM-$M$-QAM symbol in `EuclideanSpace ℂ (Fin 2)` sending
`0 ↦ qam2DSymbol (σ 0) (σ 1) (a 0) (a 1)` (polarization $X$) and
`1 ↦ qam2DSymbol (σ 2) (σ 3) (a 2) (a 3)` (polarization $Y$). -/
def pdm4DSymbol (σ : Fin 4 → Bool) (a : Fin 4 → ℕ) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![qam2DSymbol (σ 0) (σ 1) (a 0) (a 1), qam2DSymbol (σ 2) (σ 3) (a 2) (a 3)]

/-- Definitional unfolding of `pdm4DSymbol`. -/
theorem pdm4DSymbol_def (σ : Fin 4 → Bool) (a : Fin 4 → ℕ) :
    pdm4DSymbol σ a =
      WithLp.toLp 2
        ![qam2DSymbol (σ 0) (σ 1) (a 0) (a 1), qam2DSymbol (σ 2) (σ 3) (a 2) (a 3)] := rfl

/-- Polarization $X$ component (`index 0`) of `pdm4DSymbol σ a`. -/
@[simp, grind =]
theorem pdm4DSymbol_zero (σ : Fin 4 → Bool) (a : Fin 4 → ℕ) :
    pdm4DSymbol σ a 0 = qam2DSymbol (σ 0) (σ 1) (a 0) (a 1) := rfl

/-- Polarization $Y$ component (`index 1`) of `pdm4DSymbol σ a`. -/
@[simp, grind =]
theorem pdm4DSymbol_one (σ : Fin 4 → Bool) (a : Fin 4 → ℕ) :
    pdm4DSymbol σ a 1 = qam2DSymbol (σ 2) (σ 3) (a 2) (a 3) := rfl

/-- Polarization decomposition of $4\mathrm{D}$ PDM symbol energy into $X$ and $Y$. -/
theorem normSq_pdm4DSymbol_eq_polarizations (σ : Fin 4 → Bool) (a : Fin 4 → ℕ) :
    ‖pdm4DSymbol σ a‖ ^ 2 = ‖pdm4DSymbol σ a 0‖ ^ 2 + ‖pdm4DSymbol σ a 1‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

/-- Sign-invariance and $4\mathrm{D}$ Euclidean norm-squared decomposition of `pdm4DSymbol`:
`‖pdm4DSymbol σ a‖ ^ 2 = ∑ r : Fin 4, (a r : ℝ) ^ 2`. -/
@[simp, grind =]
theorem normSq_pdm4DSymbol (σ : Fin 4 → Bool) (a : Fin 4 → ℕ) :
    ‖pdm4DSymbol σ a‖ ^ 2 = ∑ r : Fin 4, (a r : ℝ) ^ 2 := by
  rw [normSq_pdm4DSymbol_eq_polarizations, pdm4DSymbol_zero, pdm4DSymbol_one,
    normSq_qam2DSymbol, normSq_qam2DSymbol, Fin.sum_univ_four]
  ring

/-- The `j`-th $4\mathrm{D}$ PDM symbol (`j : Fin m`) formed from a length-`(4 * m)` sign vector
`σ : Fin (4 * m) → Bool` and amplitude vector `a : Fin (4 * m) → ℕ`. -/
def pdm4DSymbolBlock {m : ℕ} (σ : Fin (4 * m) → Bool) (a : Fin (4 * m) → ℕ)
    (j : Fin m) : EuclideanSpace ℂ (Fin 2) :=
  pdm4DSymbol
    (fun r : Fin 4 ↦ σ ⟨4 * (j : ℕ) + (r : ℕ), by have hj := j.isLt; have hr := r.isLt; omega⟩)
    (fun r : Fin 4 ↦ a ⟨4 * (j : ℕ) + (r : ℕ), by have hj := j.isLt; have hr := r.isLt; omega⟩)

/-- Definitional unfolding of `pdm4DSymbolBlock`. -/
theorem pdm4DSymbolBlock_def {m : ℕ} (σ : Fin (4 * m) → Bool) (a : Fin (4 * m) → ℕ)
    (j : Fin m) :
    pdm4DSymbolBlock σ a j =
      pdm4DSymbol
        (fun r : Fin 4 ↦
          σ ⟨4 * (j : ℕ) + (r : ℕ), by have hj := j.isLt; have hr := r.isLt; omega⟩)
        (fun r : Fin 4 ↦
          a ⟨4 * (j : ℕ) + (r : ℕ), by have hj := j.isLt; have hr := r.isLt; omega⟩) := rfl

/-- Euclidean norm-squared of the `j`-th $4\mathrm{D}$ PDM symbol block. -/
@[simp, grind =]
theorem normSq_pdm4DSymbolBlock {m : ℕ} (σ : Fin (4 * m) → Bool) (a : Fin (4 * m) → ℕ)
    (j : Fin m) :
    ‖pdm4DSymbolBlock σ a j‖ ^ 2 =
      ∑ r : Fin 4,
        (a ⟨4 * (j : ℕ) + (r : ℕ), by have hj := j.isLt; have hr := r.isLt; omega⟩ : ℝ) ^ 2 := by
  rw [pdm4DSymbolBlock_def, normSq_pdm4DSymbol]

/-- Identification of `‖pdm4DSymbolBlock σ a j‖ ^ 2` with
`SphereShaping.finSlotEnergy (d := 4) a j`. -/
theorem normSq_pdm4DSymbolBlock_eq_finSlotEnergy {m : ℕ} (σ : Fin (4 * m) → Bool)
    (a : Fin (4 * m) → ℕ) (j : Fin m) :
    ‖pdm4DSymbolBlock σ a j‖ ^ 2 =
      (SphereShaping.finSlotEnergy (d := 4) a j : ℝ) := by
  rw [normSq_pdm4DSymbolBlock, SphereShaping.finSlotEnergy_def]
  push_cast
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hidx :
      (⟨4 * (j : ℕ) + (r : ℕ), by have hj := j.isLt; have hr := r.isLt; omega⟩ :
          Fin (4 * m)) =
        ⟨(j : ℕ) * 4 + (r : ℕ), by
          calc (j : ℕ) * 4 + (r : ℕ) < (j : ℕ) * 4 + 4 := Nat.add_lt_add_left r.isLt _
            _ = ((j : ℕ) + 1) * 4 := by ring
            _ ≤ m * 4 := Nat.mul_le_mul_right 4 j.isLt
            _ = 4 * m := Nat.mul_comm m 4⟩ := Fin.ext (by dsimp; ring)
  rw [hidx]

private def slotProdEquiv (m : ℕ) : Fin m × Fin 4 ≃ Fin (4 * m) where
  toFun := fun ⟨j, r⟩ ↦
    ⟨4 * (j : ℕ) + (r : ℕ), by have hj := j.isLt; have hr := r.isLt; omega⟩
  invFun := fun k ↦ ⟨⟨(k : ℕ) / 4, by have hk := k.isLt; omega⟩, ⟨(k : ℕ) % 4, by omega⟩⟩
  left_inv := fun ⟨j, r⟩ ↦
    Prod.ext (Fin.ext (by have hr := r.isLt; dsimp; omega))
      (Fin.ext (by have hr := r.isLt; dsimp; omega))
  right_inv := fun k ↦ Fin.ext (by dsimp; omega)

/-- Total energy across all `m` $4\mathrm{D}$ PDM time slots equals the accumulated
$1\mathrm{D}$ amplitude energy `SphereShaping.finPartialEnergy a (4 * m)`. -/
theorem sum_normSq_pdm4DSymbolBlock {m : ℕ} (σ : Fin (4 * m) → Bool)
    (a : Fin (4 * m) → ℕ) :
    ∑ j : Fin m, ‖pdm4DSymbolBlock σ a j‖ ^ 2 =
      (SphereShaping.finPartialEnergy a (4 * m) : ℝ) := by
  rw [SphereShaping.finPartialEnergy_self]
  simp_rw [normSq_pdm4DSymbolBlock]
  push_cast
  have hprod :
      (∑ x : Fin m × Fin 4, (a (slotProdEquiv m x) : ℝ) ^ 2) =
        ∑ j : Fin m, ∑ r : Fin 4,
          (a ⟨4 * (j : ℕ) + (r : ℕ), by have hj := j.isLt; have hr := r.isLt; omega⟩ : ℝ) ^ 2 :=
    Fintype.sum_prod_type _
  rw [← hprod]
  exact Fintype.sum_equiv (slotProdEquiv m) _ _ fun ⟨j, r⟩ ↦ rfl

end Constellation

/-! ### 2. 1D, 2D, and 4D ESS Symbol Mapping Architectures (Section II) -/

section EssMapping

/-- Extract the `r`-th $1\mathrm{D}$ real dimension subsequence (`r : Fin 4` indexing
$X_I, X_Q, Y_I, Y_Q$) of length `m` from a length-`(4 * m)` amplitude sequence `a`. -/
def dim1DSubseq {m : ℕ} (a : Fin (4 * m) → ℕ) (r : Fin 4) : Fin m → ℕ :=
  fun j : Fin m ↦ a ⟨4 * (j : ℕ) + (r : ℕ), by have hj := j.isLt; have hr := r.isLt; omega⟩

/-- Definitional unfolding of `dim1DSubseq`. -/
theorem dim1DSubseq_def {m : ℕ} (a : Fin (4 * m) → ℕ) (r : Fin 4) :
    dim1DSubseq a r =
      fun j : Fin m ↦
        a ⟨4 * (j : ℕ) + (r : ℕ), by have hj := j.isLt; have hr := r.isLt; omega⟩ := rfl

/-- Pointwise evaluation of `dim1DSubseq`. -/
@[simp, grind =]
theorem dim1DSubseq_apply {m : ℕ} (a : Fin (4 * m) → ℕ) (r : Fin 4) (j : Fin m) :
    dim1DSubseq a r j =
      a ⟨4 * (j : ℕ) + (r : ℕ), by have hj := j.isLt; have hr := r.isLt; omega⟩ := rfl

/-- Extract the `p`-th polarization $2\mathrm{D}$ amplitude subsequence (`p : Fin 2` indexing
polarizations $X$ and $Y$) of length `2 * m` from a length-`(4 * m)` amplitude sequence `a`. -/
def pol2DSubseq {m : ℕ} (a : Fin (4 * m) → ℕ) (p : Fin 2) : Fin (2 * m) → ℕ :=
  fun k : Fin (2 * m) ↦
    a ⟨4 * ((k : ℕ) / 2) + (2 * (p : ℕ) + (k : ℕ) % 2),
      by have hk := k.isLt; have hp := p.isLt; omega⟩

/-- Definitional unfolding of `pol2DSubseq`. -/
theorem pol2DSubseq_def {m : ℕ} (a : Fin (4 * m) → ℕ) (p : Fin 2) :
    pol2DSubseq a p =
      fun k : Fin (2 * m) ↦
        a ⟨4 * ((k : ℕ) / 2) + (2 * (p : ℕ) + (k : ℕ) % 2),
          by have hk := k.isLt; have hp := p.isLt; omega⟩ := rfl

/-- Pointwise evaluation of `pol2DSubseq`. -/
@[simp, grind =]
theorem pol2DSubseq_apply {m : ℕ} (a : Fin (4 * m) → ℕ) (p : Fin 2) (k : Fin (2 * m)) :
    pol2DSubseq a p k =
      a ⟨4 * ((k : ℕ) / 2) + (2 * (p : ℕ) + (k : ℕ) % 2),
        by have hk := k.isLt; have hp := p.isLt; omega⟩ := rfl

/-- Total energy of `a : Fin (4 * m) → ℕ` decomposes as the sum of the four $1\mathrm{D}$
dimension energies `SphereShaping.finPartialEnergy (dim1DSubseq a r) m`. -/
theorem finPartialEnergy_eq_sum_dim1DSubseq {m : ℕ} (a : Fin (4 * m) → ℕ) :
    SphereShaping.finPartialEnergy a (4 * m) =
      ∑ r : Fin 4, SphereShaping.finPartialEnergy (dim1DSubseq a r) m := by
  rw [SphereShaping.finPartialEnergy_self]
  simp_rw [SphereShaping.finPartialEnergy_self, dim1DSubseq_def]
  have hprod :
      (∑ x : Fin m × Fin 4, (a (slotProdEquiv m x)) ^ 2) =
        ∑ j : Fin m, ∑ r : Fin 4,
          (a ⟨4 * (j : ℕ) + (r : ℕ), by have hj := j.isLt; have hr := r.isLt; omega⟩) ^ 2 :=
    Fintype.sum_prod_type _
  rw [Finset.sum_comm, ← hprod]
  exact (Fintype.sum_equiv (slotProdEquiv m) _ _ fun ⟨j, r⟩ ↦ rfl).symm

/-- Energy of the `p`-th polarization $2\mathrm{D}$ block `pol2DSubseq a p` equals the sum of its
in-phase and quadrature $1\mathrm{D}$ dimension block energies. -/
theorem finPartialEnergy_pol2DSubseq_eq {m : ℕ} (a : Fin (4 * m) → ℕ) (p : Fin 2) :
    SphereShaping.finPartialEnergy (pol2DSubseq a p) (2 * m) =
      SphereShaping.finPartialEnergy
          (dim1DSubseq a ⟨2 * (p : ℕ), by have hp := p.isLt; omega⟩) m +
        SphereShaping.finPartialEnergy
          (dim1DSubseq a ⟨2 * (p : ℕ) + 1, by have hp := p.isLt; omega⟩) m := by
  rw [SphereShaping.finPartialEnergy_self, SphereShaping.finPartialEnergy_self,
    SphereShaping.finPartialEnergy_self]
  let e₂ : Fin m × Fin 2 ≃ Fin (2 * m) :=
    { toFun := fun ⟨j, q⟩ ↦ ⟨2 * (j : ℕ) + (q : ℕ), by have hj := j.isLt; have hq := q.isLt; omega⟩
      invFun := fun k ↦ ⟨⟨(k : ℕ) / 2, by have hk := k.isLt; omega⟩, ⟨(k : ℕ) % 2, by omega⟩⟩
      left_inv := fun ⟨j, q⟩ ↦ Prod.ext (Fin.ext (by have hq := q.isLt; dsimp; omega))
        (Fin.ext (by have hq := q.isLt; dsimp; omega))
      right_inv := fun k ↦ Fin.ext (by dsimp; omega) }
  rw [← Fintype.sum_equiv e₂ _ _ fun _ ↦ rfl, Fintype.sum_prod_type]
  simp_rw [Fin.sum_univ_two, pol2DSubseq_apply, dim1DSubseq_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp [e₂]
  have h0 :
      (⟨4 * (2 * (j : ℕ) / 2) + (2 * (p : ℕ) + 2 * (j : ℕ) % 2),
        by have hj := j.isLt; have hp := p.isLt; omega⟩ : Fin (4 * m)) =
      ⟨4 * (j : ℕ) + ((⟨2 * (p : ℕ), by have hp := p.isLt; omega⟩ : Fin 4) : ℕ),
        by have hj := j.isLt; have hp := p.isLt; omega⟩ := Fin.ext (by dsimp; omega)
  have h1 :
      (⟨4 * ((2 * (j : ℕ) + 1) / 2) + (2 * (p : ℕ) + (2 * (j : ℕ) + 1) % 2),
        by have hj := j.isLt; have hp := p.isLt; omega⟩ : Fin (4 * m)) =
      ⟨4 * (j : ℕ) + ((⟨2 * (p : ℕ) + 1, by have hp := p.isLt; omega⟩ : Fin 4) : ℕ),
        by have hj := j.isLt; have hp := p.isLt; omega⟩ := Fin.ext (by dsimp; omega)
  rw [h0, h1]

/-- Total energy of `a : Fin (4 * m) → ℕ` decomposes as the sum of the two polarization
$2\mathrm{D}$ energies. -/
theorem finPartialEnergy_eq_sum_pol2DSubseq {m : ℕ} (a : Fin (4 * m) → ℕ) :
    SphereShaping.finPartialEnergy a (4 * m) =
      SphereShaping.finPartialEnergy (pol2DSubseq a 0) (2 * m) +
        SphereShaping.finPartialEnergy (pol2DSubseq a 1) (2 * m) := by
  rw [finPartialEnergy_eq_sum_dim1DSubseq, Fin.sum_univ_four,
    finPartialEnergy_pol2DSubseq_eq a 0, finPartialEnergy_pol2DSubseq_eq a 1]
  have h01 : (⟨2 * ((0 : Fin 2) : ℕ), by omega⟩ : Fin 4) = 0 ∧
      (⟨2 * ((0 : Fin 2) : ℕ) + 1, by omega⟩ : Fin 4) = 1 := ⟨rfl, rfl⟩
  have h23 : (⟨2 * ((1 : Fin 2) : ℕ), by omega⟩ : Fin 4) = 2 ∧
      (⟨2 * ((1 : Fin 2) : ℕ) + 1, by omega⟩ : Fin 4) = 3 := ⟨rfl, rfl⟩
  rw [h01.1, h01.2, h23.1, h23.2]; ring

/-- $1\mathrm{D}$ ESS symbol mapping codebook of `m` $4\mathrm{D}$ slots (total length `4 * m`)
over alphabet `A`: four independent length-`m` $1\mathrm{D}$ ESS blocks (one per dimension
$X_I, X_Q, Y_I, Y_Q$), each with energy at most `Emax1D`. -/
def ess1DMapCodebook (A : Finset ℕ) (m Emax1D : ℕ) : Finset (Fin (4 * m) → ℕ) :=
  (Fintype.piFinset fun _ : Fin (4 * m) ↦ A).filter fun a ↦
    ∀ r : Fin 4, SphereShaping.finPartialEnergy (dim1DSubseq a r) m ≤ Emax1D

/-- Definitional unfolding of `ess1DMapCodebook`. -/
theorem ess1DMapCodebook_def (A : Finset ℕ) (m Emax1D : ℕ) :
    ess1DMapCodebook A m Emax1D =
      (Fintype.piFinset fun _ : Fin (4 * m) ↦ A).filter fun a ↦
        ∀ r : Fin 4, SphereShaping.finPartialEnergy (dim1DSubseq a r) m ≤ Emax1D := rfl

/-- Membership characterization of `ess1DMapCodebook`. -/
@[simp, grind =]
theorem mem_ess1DMapCodebook_iff {A : Finset ℕ} {m Emax1D : ℕ} {a : Fin (4 * m) → ℕ} :
    a ∈ ess1DMapCodebook A m Emax1D ↔
      (∀ k, a k ∈ A) ∧
        ∀ r : Fin 4, SphereShaping.finPartialEnergy (dim1DSubseq a r) m ≤ Emax1D := by
  simp [ess1DMapCodebook_def]

/-- Characterization of `ess1DMapCodebook` via membership of all four $1\mathrm{D}$ dimension
subsequences in `SphereShaping.essCodebook A m Emax1D`. -/
theorem mem_ess1DMapCodebook_iff_essCodebook {A : Finset ℕ} {m Emax1D : ℕ}
    {a : Fin (4 * m) → ℕ} :
    a ∈ ess1DMapCodebook A m Emax1D ↔
      ∀ r : Fin 4, dim1DSubseq a r ∈ SphereShaping.essCodebook A m Emax1D := by
  rw [mem_ess1DMapCodebook_iff]
  simp_rw [SphereShaping.mem_essCodebook_iff]
  refine ⟨fun ⟨ha, hE⟩ r ↦ ⟨fun j ↦ ha _, hE r⟩, fun h ↦ ⟨fun k ↦ ?_, fun r ↦ (h r).2⟩⟩
  have hk := (h ⟨(k : ℕ) % 4, by omega⟩).1 ⟨(k : ℕ) / 4, by have hk := k.isLt; omega⟩
  have hidx :
      (⟨4 * ((k : ℕ) / 4) + ((⟨(k : ℕ) % 4, by omega⟩ : Fin 4) : ℕ),
        by have hk := k.isLt; omega⟩ : Fin (4 * m)) = k := Fin.ext (by dsimp; omega)
  simpa [dim1DSubseq_apply, hidx] using hk

/-- $2\mathrm{D}$ ESS symbol mapping codebook of `m` $4\mathrm{D}$ slots (total length `4 * m`)
over alphabet `A`: two independent length-`(2 * m)` $2\mathrm{D}$ ESS blocks (one per polarization
$X$ and $Y$), each with energy at most `Emax2D`. -/
def ess2DMapCodebook (A : Finset ℕ) (m Emax2D : ℕ) : Finset (Fin (4 * m) → ℕ) :=
  (Fintype.piFinset fun _ : Fin (4 * m) ↦ A).filter fun a ↦
    ∀ p : Fin 2, SphereShaping.finPartialEnergy (pol2DSubseq a p) (2 * m) ≤ Emax2D

/-- Definitional unfolding of `ess2DMapCodebook`. -/
theorem ess2DMapCodebook_def (A : Finset ℕ) (m Emax2D : ℕ) :
    ess2DMapCodebook A m Emax2D =
      (Fintype.piFinset fun _ : Fin (4 * m) ↦ A).filter fun a ↦
        ∀ p : Fin 2, SphereShaping.finPartialEnergy (pol2DSubseq a p) (2 * m) ≤ Emax2D := rfl

/-- Membership characterization of `ess2DMapCodebook`. -/
@[simp, grind =]
theorem mem_ess2DMapCodebook_iff {A : Finset ℕ} {m Emax2D : ℕ} {a : Fin (4 * m) → ℕ} :
    a ∈ ess2DMapCodebook A m Emax2D ↔
      (∀ k, a k ∈ A) ∧
        ∀ p : Fin 2, SphereShaping.finPartialEnergy (pol2DSubseq a p) (2 * m) ≤ Emax2D := by
  simp [ess2DMapCodebook_def]

/-- Characterization of `ess2DMapCodebook` via membership of both polarization $2\mathrm{D}$
subsequences in `SphereShaping.essCodebook A (2 * m) Emax2D`. -/
theorem mem_ess2DMapCodebook_iff_essCodebook {A : Finset ℕ} {m Emax2D : ℕ}
    {a : Fin (4 * m) → ℕ} :
    a ∈ ess2DMapCodebook A m Emax2D ↔
      ∀ p : Fin 2, pol2DSubseq a p ∈ SphereShaping.essCodebook A (2 * m) Emax2D := by
  rw [mem_ess2DMapCodebook_iff]
  simp_rw [SphereShaping.mem_essCodebook_iff]
  refine ⟨fun ⟨ha, hE⟩ p ↦ ⟨fun k ↦ ha _, hE p⟩, fun h ↦ ⟨fun k ↦ ?_, fun p ↦ (h p).2⟩⟩
  have hk := (h ⟨((k : ℕ) % 4) / 2, by omega⟩).1
    ⟨2 * ((k : ℕ) / 4) + (k : ℕ) % 2, by have hk := k.isLt; omega⟩
  have hidx :
      (⟨4 * ((2 * ((k : ℕ) / 4) + (k : ℕ) % 2) / 2) +
          (2 * ((⟨((k : ℕ) % 4) / 2, by omega⟩ : Fin 2) : ℕ) +
            (2 * ((k : ℕ) / 4) + (k : ℕ) % 2) % 2),
        by have hk := k.isLt; omega⟩ : Fin (4 * m)) = k := Fin.ext (by dsimp; omega)
  rw [pol2DSubseq_apply] at hk
  rwa [hidx] at hk

/-- $4\mathrm{D}$ ESS symbol mapping codebook of `m` $4\mathrm{D}$ slots (total length `4 * m`)
over alphabet `A` with global energy limit `Emax4D`:
`SphereShaping.essCodebook A (4 * m) Emax4D`. -/
def ess4DMapCodebook (A : Finset ℕ) (m Emax4D : ℕ) : Finset (Fin (4 * m) → ℕ) :=
  SphereShaping.essCodebook A (4 * m) Emax4D

/-- Definitional unfolding of `ess4DMapCodebook`. -/
theorem ess4DMapCodebook_def (A : Finset ℕ) (m Emax4D : ℕ) :
    ess4DMapCodebook A m Emax4D = SphereShaping.essCodebook A (4 * m) Emax4D := rfl

/-- Membership characterization of `ess4DMapCodebook`. -/
@[simp, grind =]
theorem mem_ess4DMapCodebook_iff {A : Finset ℕ} {m Emax4D : ℕ} {a : Fin (4 * m) → ℕ} :
    a ∈ ess4DMapCodebook A m Emax4D ↔
      (∀ k, a k ∈ A) ∧ SphereShaping.finPartialEnergy a (4 * m) ≤ Emax4D := by
  rw [ess4DMapCodebook_def, SphereShaping.mem_essCodebook_iff]

/-- Whenever `Emax4D ≤ Emax1D`, every $4\mathrm{D}$ ESS codeword belongs to the $1\mathrm{D}$
ESS mapping codebook `ess1DMapCodebook A m Emax1D`. -/
theorem ess4DMapCodebook_subset_ess1DMapCodebook {A : Finset ℕ} {m Emax4D Emax1D : ℕ}
    (hE : Emax4D ≤ Emax1D) :
    ess4DMapCodebook A m Emax4D ⊆ ess1DMapCodebook A m Emax1D := by
  intro a ha
  rw [mem_ess4DMapCodebook_iff] at ha; rw [mem_ess1DMapCodebook_iff]
  refine ⟨ha.1, fun r ↦ ?_⟩
  calc
    SphereShaping.finPartialEnergy (dim1DSubseq a r) m ≤
        ∑ r' : Fin 4, SphereShaping.finPartialEnergy (dim1DSubseq a r') m :=
      Finset.single_le_sum (f := fun r' ↦ SphereShaping.finPartialEnergy (dim1DSubseq a r') m)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)
    _ = SphereShaping.finPartialEnergy a (4 * m) :=
      (finPartialEnergy_eq_sum_dim1DSubseq a).symm
    _ ≤ Emax1D := ha.2.trans hE

/-- Whenever `Emax2D ≤ Emax1D`, every $2\mathrm{D}$ polarization ESS codeword belongs to the
$1\mathrm{D}$ ESS mapping codebook `ess1DMapCodebook A m Emax1D`. -/
theorem ess2DMapCodebook_subset_ess1DMapCodebook {A : Finset ℕ} {m Emax2D Emax1D : ℕ}
    (hE : Emax2D ≤ Emax1D) :
    ess2DMapCodebook A m Emax2D ⊆ ess1DMapCodebook A m Emax1D := by
  intro a ha
  rw [mem_ess2DMapCodebook_iff] at ha; rw [mem_ess1DMapCodebook_iff]
  refine ⟨ha.1, fun r ↦ ?_⟩
  let p : Fin 2 := ⟨(r : ℕ) / 2, by have hr := r.isLt; omega⟩
  have hpol := finPartialEnergy_pol2DSubseq_eq a p
  have hle :
      SphereShaping.finPartialEnergy (dim1DSubseq a r) m ≤
        SphereShaping.finPartialEnergy (pol2DSubseq a p) (2 * m) := by
    rcases Nat.even_or_odd (r : ℕ) with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hr0 : (⟨2 * (p : ℕ), by have hp := p.isLt; omega⟩ : Fin 4) = r :=
        Fin.ext (by dsimp [p]; omega)
      rw [hr0] at hpol; omega
    · have hr1 : (⟨2 * (p : ℕ) + 1, by have hp := p.isLt; omega⟩ : Fin 4) = r :=
        Fin.ext (by dsimp [p]; omega)
      rw [hr1] at hpol; omega
  exact hle.trans ((ha.2 p).trans hE)

/-- Whenever `Emax4D ≤ Emax2D`, every $4\mathrm{D}$ ESS codeword belongs to the $2\mathrm{D}$
polarization ESS mapping codebook `ess2DMapCodebook A m Emax2D`. -/
theorem ess4DMapCodebook_subset_ess2DMapCodebook {A : Finset ℕ} {m Emax4D Emax2D : ℕ}
    (hE : Emax4D ≤ Emax2D) :
    ess4DMapCodebook A m Emax4D ⊆ ess2DMapCodebook A m Emax2D := by
  intro a ha
  rw [mem_ess4DMapCodebook_iff] at ha; rw [mem_ess2DMapCodebook_iff]
  refine ⟨ha.1, fun p ↦ ?_⟩
  have hsum := finPartialEnergy_eq_sum_pol2DSubseq a
  have hle :
      SphereShaping.finPartialEnergy (pol2DSubseq a p) (2 * m) ≤
        SphereShaping.finPartialEnergy a (4 * m) := by
    rcases Fin.exists_fin_two.mp ⟨p, rfl⟩ with rfl | rfl <;> omega
  exact hle.trans (ha.2.trans hE)

/-- **Peak $4\mathrm{D}$ slot energy bound under $4\mathrm{D}$ ESS**: for any sequence
`a ∈ ess4DMapCodebook A m Emax4D` with positive amplitudes `∀ k, 1 ≤ a k`, every $4\mathrm{D}$
time slot `j : Fin m` has slot energy at most `Emax4D - 4 * (m - 1)`. -/
theorem peak_slot_energy_ess4DMap_le {A : Finset ℕ} {m Emax4D : ℕ}
    {a : Fin (4 * m) → ℕ} (ha : a ∈ ess4DMapCodebook A m Emax4D)
    (ha_pos : ∀ k, 1 ≤ a k) (j : Fin m) :
    SphereShaping.finSlotEnergy (d := 4) a j ≤ Emax4D - 4 * (m - 1) := by
  classical
  have hE : SphereShaping.finPartialEnergy a (4 * m) ≤ Emax4D :=
    (mem_ess4DMapCodebook_iff.mp ha).2
  let sIn : Finset (Fin (4 * m)) :=
    Finset.univ.filter fun k : Fin (4 * m) ↦ (k : ℕ) / 4 = (j : ℕ)
  let sOut : Finset (Fin (4 * m)) :=
    Finset.univ.filter fun k : Fin (4 * m) ↦ ¬ ((k : ℕ) / 4 = (j : ℕ))
  have hsplit : (∑ k ∈ sIn, (a k) ^ 2) + (∑ k ∈ sOut, (a k) ^ 2) = ∑ k : Fin (4 * m), (a k) ^ 2 :=
    Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun k : Fin (4 * m) ↦ (k : ℕ) / 4 = (j : ℕ)) (fun k ↦ (a k) ^ 2)
  let eIn : Fin 4 ≃ sIn :=
    { toFun := fun r ↦
        ⟨⟨4 * (j : ℕ) + (r : ℕ), by have hj := j.isLt; have hr := r.isLt; omega⟩,
          by simp only [sIn, Finset.mem_filter, Finset.mem_univ, true_and]; omega⟩
      invFun := fun ⟨k, _⟩ ↦ ⟨(k : ℕ) % 4, by omega⟩
      left_inv := fun r ↦ Fin.ext (by have hr := r.isLt; dsimp; omega)
      right_inv := fun ⟨k, hk⟩ ↦ by
        simp only [sIn, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact Subtype.ext (Fin.ext (by dsimp; omega)) }
  have hsIn_sum : ∑ k ∈ sIn, (a k) ^ 2 = SphereShaping.finSlotEnergy (d := 4) a j := by
    rw [← Finset.sum_coe_sort sIn (fun k ↦ (a k) ^ 2),
      ← Fintype.sum_equiv eIn _ _ fun _ ↦ rfl, SphereShaping.finSlotEnergy_def]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hidx : (eIn r : Fin (4 * m)) = ⟨(j : ℕ) * 4 + (r : ℕ), by
        calc (j : ℕ) * 4 + (r : ℕ) < (j : ℕ) * 4 + 4 := Nat.add_lt_add_left r.isLt _
          _ = ((j : ℕ) + 1) * 4 := by ring
          _ ≤ m * 4 := Nat.mul_le_mul_right 4 j.isLt
          _ = 4 * m := Nat.mul_comm m 4⟩ := Fin.ext (by dsimp [eIn]; ring)
    rw [hidx]
  have hsIn_card : sIn.card = 4 := by
    rw [← Fintype.card_coe, ← Fintype.card_congr eIn, Fintype.card_fin]
  have hcard_split : sIn.card + sOut.card = 4 * m := by
    have h := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (4 * m)))
      (fun k : Fin (4 * m) ↦ (k : ℕ) / 4 = (j : ℕ)) (fun _ ↦ 1)
    simpa [sIn, sOut] using h
  have hj := j.isLt
  have hsOut_card : sOut.card = 4 * (m - 1) := by omega
  have hsOut_lb : 4 * (m - 1) ≤ ∑ k ∈ sOut, (a k) ^ 2 := by
    rw [← hsOut_card, Finset.card_eq_sum_ones sOut]
    exact Finset.sum_le_sum fun k _ ↦ by have hk : 1 ≤ a k := ha_pos k; nlinarith
  have htot : ∑ k : Fin (4 * m), (a k) ^ 2 ≤ Emax4D := by
    rwa [← SphereShaping.finPartialEnergy_self a]
  omega

/-- Euclidean norm-squared version of `peak_slot_energy_ess4DMap_le` for $4\mathrm{D}$ PDM
symbols `pdm4DSymbolBlock σ a j`. -/
theorem normSq_pdm4DSymbolBlock_ess4DMap_le {A : Finset ℕ} {m Emax4D : ℕ}
    (σ : Fin (4 * m) → Bool) {a : Fin (4 * m) → ℕ}
    (ha : a ∈ ess4DMapCodebook A m Emax4D) (ha_pos : ∀ k, 1 ≤ a k) (j : Fin m) :
    ‖pdm4DSymbolBlock σ a j‖ ^ 2 ≤ (Emax4D : ℝ) - 4 * ((m - 1 : ℕ) : ℝ) := by
  have hslot := peak_slot_energy_ess4DMap_le ha ha_pos j
  have hE : SphereShaping.finPartialEnergy a (4 * m) ≤ Emax4D :=
    (mem_ess4DMapCodebook_iff.mp ha).2
  have h4m : 4 * (m - 1) ≤ Emax4D := by
    have hlb : 4 * m ≤ SphereShaping.finPartialEnergy a (4 * m) := by
      rw [SphereShaping.finPartialEnergy_self]
      calc 4 * m = (Finset.univ : Finset (Fin (4 * m))).card := by simp
        _ = ∑ _k : Fin (4 * m), 1 := Finset.card_eq_sum_ones _
        _ ≤ ∑ k : Fin (4 * m), (a k) ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ by have hk : 1 ≤ a k := ha_pos k; nlinarith
    omega
  rw [normSq_pdm4DSymbolBlock_eq_finSlotEnergy]
  have hreal : (SphereShaping.finSlotEnergy (d := 4) a j : ℝ) ≤
      ((Emax4D - 4 * (m - 1) : ℕ) : ℝ) := by exact_mod_cast hslot
  rwa [Nat.cast_sub h4m, Nat.cast_mul, Nat.cast_ofNat] at hreal

/-- Constant-peak-slot amplitude sequence of length `4 * m` placing amplitude `aPeak` across all
four dimensions at $4\mathrm{D}$ slot `j₀ : Fin m` and unit amplitude `1` in all other slots. -/
def peakSlotSeq (aPeak m : ℕ) (j₀ : Fin m) : Fin (4 * m) → ℕ :=
  fun k : Fin (4 * m) ↦ if (k : ℕ) / 4 = (j₀ : ℕ) then aPeak else 1

/-- Definitional unfolding of `peakSlotSeq`. -/
theorem peakSlotSeq_def (aPeak m : ℕ) (j₀ : Fin m) :
    peakSlotSeq aPeak m j₀ =
      fun k : Fin (4 * m) ↦ if (k : ℕ) / 4 = (j₀ : ℕ) then aPeak else 1 := rfl

/-- Pointwise evaluation of `peakSlotSeq`. -/
@[simp, grind =]
theorem peakSlotSeq_apply (aPeak m : ℕ) (j₀ : Fin m) (k : Fin (4 * m)) :
    peakSlotSeq aPeak m j₀ k = if (k : ℕ) / 4 = (j₀ : ℕ) then aPeak else 1 := rfl

/-- Under `1 ∈ A`, `aPeak ∈ A`, and `aPeak ^ 2 + (m - 1) ≤ Emax1D`, the constant-peak-slot
sequence `peakSlotSeq aPeak m j₀` belongs to `ess1DMapCodebook A m Emax1D`. -/
theorem peakSlotSeq_mem_ess1DMapCodebook {A : Finset ℕ} {m Emax1D aPeak : ℕ}
    (h1 : 1 ∈ A) (haPeak : aPeak ∈ A) (hE : aPeak ^ 2 + (m - 1) ≤ Emax1D) (j₀ : Fin m) :
    peakSlotSeq aPeak m j₀ ∈ ess1DMapCodebook A m Emax1D := by
  rw [mem_ess1DMapCodebook_iff]
  refine ⟨fun k ↦ ?_, fun r ↦ ?_⟩
  · rw [peakSlotSeq_apply]; split_ifs; exacts [haPeak, h1]
  · rw [SphereShaping.finPartialEnergy_self]
    simp_rw [dim1DSubseq_apply, peakSlotSeq_apply]
    have hdiv : ∀ j : Fin m, (4 * (j : ℕ) + (r : ℕ)) / 4 = (j : ℕ) := fun j ↦ by
      have hr := r.isLt; omega
    simp_rw [hdiv]
    rw [← Finset.add_sum_erase Finset.univ
      (fun j : Fin m ↦ (if (j : ℕ) = (j₀ : ℕ) then aPeak else 1) ^ 2) (Finset.mem_univ j₀)]
    have herase :
        (∑ j ∈ Finset.univ.erase j₀,
            (if (j : ℕ) = (j₀ : ℕ) then aPeak else 1) ^ 2) = m - 1 := by
      calc (∑ j ∈ Finset.univ.erase j₀, (if (j : ℕ) = (j₀ : ℕ) then aPeak else 1) ^ 2)
          = ∑ _j ∈ Finset.univ.erase j₀, 1 := Finset.sum_congr rfl fun j hj ↦ by
            have hne : (j : ℕ) ≠ (j₀ : ℕ) := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
            simp [hne]
        _ = m - 1 := by
            rw [← Finset.card_eq_sum_ones, Finset.card_erase_of_mem (Finset.mem_univ j₀),
              Finset.card_univ, Fintype.card_fin]
    simp only [↓reduceIte]; omega

/-- At its peak slot `j₀`, `peakSlotSeq aPeak m j₀` achieves $4\mathrm{D}$ slot energy
`4 * aPeak ^ 2`. -/
@[simp, grind =]
theorem finSlotEnergy_peakSlotSeq (aPeak m : ℕ) (j₀ : Fin m) :
    SphereShaping.finSlotEnergy (d := 4) (peakSlotSeq aPeak m j₀) j₀ = 4 * aPeak ^ 2 := by
  rw [SphereShaping.finSlotEnergy_def]
  have hterm : ∀ r : Fin 4,
      (peakSlotSeq aPeak m j₀ ⟨(j₀ : ℕ) * 4 + (r : ℕ), by
        have hj := j₀.isLt; have hr := r.isLt; omega⟩) ^ 2 = aPeak ^ 2 := fun r ↦ by
    rw [peakSlotSeq_apply]
    have hr := r.isLt
    have hdiv : ((j₀ : ℕ) * 4 + (r : ℕ)) / 4 = (j₀ : ℕ) := by omega
    simp [hdiv]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- Euclidean norm-squared of the $4\mathrm{D}$ PDM symbol block `pdm4DSymbolBlock` at the peak
slot `j₀` of `peakSlotSeq aPeak m j₀` equals `4 * (aPeak : ℝ) ^ 2`. -/
@[grind =]
theorem normSq_pdm4DSymbolBlock_peakSlotSeq {m : ℕ} (σ : Fin (4 * m) → Bool)
    (aPeak : ℕ) (j₀ : Fin m) :
    ‖pdm4DSymbolBlock σ (peakSlotSeq aPeak m j₀) j₀‖ ^ 2 = 4 * (aPeak : ℝ) ^ 2 := by
  rw [normSq_pdm4DSymbolBlock_eq_finSlotEnergy, finSlotEnergy_peakSlotSeq]; push_cast; ring

/-- **Peak $4\mathrm{D}$ slot energy under $1\mathrm{D}$ ESS**: whenever `0 < m`, `1 ∈ A`,
`aPeak ∈ A`, and `aPeak ^ 2 + (m - 1) ≤ Emax1D`, `ess1DMapCodebook A m Emax1D` contains a
sequence whose $4\mathrm{D}$ slot energy reaches `4 * aPeak ^ 2` (simultaneous peak amplitudes in
all four dimensions). -/
theorem exists_peak_slot_energy_ess1DMap {A : Finset ℕ} {m Emax1D aPeak : ℕ}
    (hm : 0 < m) (h1 : 1 ∈ A) (haPeak : aPeak ∈ A)
    (hE : aPeak ^ 2 + (m - 1) ≤ Emax1D) :
    ∃ a ∈ ess1DMapCodebook A m Emax1D,
      SphereShaping.finSlotEnergy (d := 4) a ⟨0, hm⟩ = 4 * aPeak ^ 2 ∧
      ∀ σ : Fin (4 * m) → Bool,
        ‖pdm4DSymbolBlock σ a ⟨0, hm⟩‖ ^ 2 = 4 * (aPeak : ℝ) ^ 2 :=
  ⟨peakSlotSeq aPeak m ⟨0, hm⟩, peakSlotSeq_mem_ess1DMapCodebook h1 haPeak hE ⟨0, hm⟩,
    finSlotEnergy_peakSlotSeq aPeak m ⟨0, hm⟩,
    fun σ ↦ normSq_pdm4DSymbolBlock_peakSlotSeq σ aPeak ⟨0, hm⟩⟩

/-- **Concrete $64$-QAM $4\mathrm{D}$ vs. $1\mathrm{D}$ ESS peak slot energy separation**:
for $m = 2$ $4\mathrm{D}$ slots (length $8$) over `qam64Alphabet = {1, 3, 5, 7}` with energy limit
`50`, every sequence in `ess4DMapCodebook qam64Alphabet 2 50` has every $4\mathrm{D}$ slot energy
bounded above by `46`, whereas `ess1DMapCodebook qam64Alphabet 2 50` contains a sequence
achieving $4\mathrm{D}$ slot energy `196` (from `(7, 7, 7, 7)` in slot `0`). -/
theorem qam64_ess4D_vs_ess1D_peak_witness :
    ess4DMapCodebook qam64Alphabet 2 50 ⊆ ess1DMapCodebook qam64Alphabet 2 50 ∧
    (∀ a ∈ ess4DMapCodebook qam64Alphabet 2 50, ∀ j : Fin 2,
      SphereShaping.finSlotEnergy (d := 4) a j ≤ 46) ∧
    (∃ a ∈ ess1DMapCodebook qam64Alphabet 2 50,
      SphereShaping.finSlotEnergy (d := 4) a ⟨0, by norm_num⟩ = 196 ∧
      ∀ σ : Fin 8 → Bool,
        ‖pdm4DSymbolBlock σ a ⟨0, by norm_num⟩‖ ^ 2 = 196) := by
  refine ⟨ess4DMapCodebook_subset_ess1DMapCodebook le_rfl, fun a ha j ↦ ?_, ?_⟩
  · have hpos : ∀ k : Fin 8, 1 ≤ a k := fun k ↦
      pos_of_mem_qam64Alphabet ((mem_ess4DMapCodebook_iff.mp ha).1 k)
    have hle := peak_slot_energy_ess4DMap_le ha hpos j
    omega
  · obtain ⟨a, ha, hslot, hnorm⟩ := exists_peak_slot_energy_ess1DMap
      (A := qam64Alphabet) (m := 2) (Emax1D := 50) (aPeak := 7) (by norm_num)
      (by rw [qam64Alphabet_eq]; decide) (by rw [qam64Alphabet_eq]; decide) (by norm_num)
    exact ⟨a, ha, hslot, fun σ ↦ by rw [hnorm σ]; norm_num⟩

end EssMapping

/-! ### 3. PAS Net Bit Rate, LDPC Overhead, and Section III Link Rates -/

section PasBitRates

/-- Net information bit rate per $4\mathrm{D}$ symbol (bits/$4\mathrm{D}$-symbol) of a PAS scheme
with `m₁` bits per $1\mathrm{D}$ dimension ($M = 2^{2 m_1}$-QAM), shaping rate `Rs`
(bits/$1\mathrm{D}$ amplitude), and FEC code rate `rc`: `4 * (Rs + 1 - m₁ * (1 - rc))`. -/
def pasNetBitRate4D (m₁ : ℕ) (Rs rc : ℝ) : ℝ := 4 * (Rs + 1 - (m₁ : ℝ) * (1 - rc))

/-- Definitional unfolding of `pasNetBitRate4D`. -/
theorem pasNetBitRate4D_def (m₁ : ℕ) (Rs rc : ℝ) :
    pasNetBitRate4D m₁ Rs rc = 4 * (Rs + 1 - (m₁ : ℝ) * (1 - rc)) := rfl

/-- Expanded parity-overhead form of `pasNetBitRate4D`. -/
theorem pasNetBitRate4D_eq_alt (m₁ : ℕ) (Rs rc : ℝ) :
    pasNetBitRate4D m₁ Rs rc = 4 * Rs + 4 * (m₁ : ℝ) * rc - 4 * ((m₁ : ℝ) - 1) := by
  rw [pasNetBitRate4D_def]; ring

/-- Raw coded bit rate (Gbit/s) of dual-polarization $2^{2 m_1}$-QAM at symbol rate `baudGHz`. -/
def pasRawBitRateGbps (baudGHz : ℝ) (m₁ : ℕ) : ℝ := baudGHz * (4 * m₁ : ℝ)

/-- Definitional unfolding of `pasRawBitRateGbps`. -/
theorem pasRawBitRateGbps_def (baudGHz : ℝ) (m₁ : ℕ) :
    pasRawBitRateGbps baudGHz m₁ = baudGHz * (4 * m₁ : ℝ) := rfl

/-- Pilot-adjusted net information bit rate per WDM channel (Gbit/s) at symbol rate `baudGHz`
with fractional pilot overhead `pilotOverhead`. -/
noncomputable def pasNetBitRateGbps (baudGHz : ℝ) (m₁ : ℕ) (Rs rc pilotOverhead : ℝ) : ℝ :=
  (baudGHz * pasNetBitRate4D m₁ Rs rc) / (1 + pilotOverhead)

/-- Definitional unfolding of `pasNetBitRateGbps`. -/
theorem pasNetBitRateGbps_def (baudGHz : ℝ) (m₁ : ℕ) (Rs rc pilotOverhead : ℝ) :
    pasNetBitRateGbps baudGHz m₁ Rs rc pilotOverhead =
      (baudGHz * pasNetBitRate4D m₁ Rs rc) / (1 + pilotOverhead) := rfl

/-- With zero pilot overhead, `pasNetBitRateGbps` equals `baudGHz * pasNetBitRate4D m₁ Rs rc`. -/
@[simp, grind =]
theorem pasNetBitRateGbps_zero_pilot (baudGHz : ℝ) (m₁ : ℕ) (Rs rc : ℝ) :
    pasNetBitRateGbps baudGHz m₁ Rs rc 0 = baudGHz * pasNetBitRate4D m₁ Rs rc := by
  rw [pasNetBitRateGbps_def, add_zero, div_one]

/-- **Section II $64$-QAM PAS net rate**: for `m₁ = 3`, `Rs = 3 / 2`, and `rc = 5 / 6`, the net
information bit rate is `8` bits per $4\mathrm{D}$ symbol. -/
theorem pasNetBitRate4D_qam64_paper : pasNetBitRate4D 3 (3 / 2) (5 / 6) = 8 := by
  rw [pasNetBitRate4D_def]; norm_num

/-- **Section III-A single-span $205\text{-km}$ $50\text{-GBaud}$ link parameters**:
raw bit rate `600` Gbit/s, net bit rate `400` Gbit/s per channel, and length-`64800` rate-`5/6`
DVB-S2 LDPC payload `54000` information bits. -/
theorem pasRates_singleSpan205km_paper :
    pasRawBitRateGbps 50 3 = 600 ∧
    pasNetBitRateGbps 50 3 (3 / 2) (5 / 6) 0 = 400 ∧
    (64800 : ℝ) * (5 / 6) = 54000 := by
  refine ⟨?_, ?_, by norm_num⟩
  · rw [pasRawBitRateGbps_def]; norm_num
  · rw [pasNetBitRateGbps_zero_pilot, pasNetBitRate4D_qam64_paper]; norm_num

/-- **Section III-B multi-span $5 \times 80\text{-km}$ $110\text{-GBaud}$ link parameters**:
pre-pilot net bit rate `880` Gbit/s, and with $5\%$ (`1 / 20`) pilot overhead exact net bit rate
`17600 / 21` Gbit/s (`838 < 17600 / 21 < 838.1`, reported as `838` Gbit/s). -/
theorem pasRates_multiSpan400km_paper :
    pasNetBitRateGbps 110 3 (3 / 2) (5 / 6) 0 = 880 ∧
    pasNetBitRateGbps 110 3 (3 / 2) (5 / 6) (1 / 20) = 17600 / 21 ∧
    838 < pasNetBitRateGbps 110 3 (3 / 2) (5 / 6) (1 / 20) ∧
    pasNetBitRateGbps 110 3 (3 / 2) (5 / 6) (1 / 20) < 838.1 := by
  have h880 : pasNetBitRateGbps 110 3 (3 / 2) (5 / 6) 0 = 880 := by
    rw [pasNetBitRateGbps_zero_pilot, pasNetBitRate4D_qam64_paper]; norm_num
  have hexact : pasNetBitRateGbps 110 3 (3 / 2) (5 / 6) (1 / 20) = 17600 / 21 := by
    rw [pasNetBitRateGbps_def, pasNetBitRate4D_qam64_paper]; norm_num
  refine ⟨h880, hexact, ?_, ?_⟩ <;> rw [hexact] <;> norm_num

end PasBitRates

end Papers.arxiv_2311_17726

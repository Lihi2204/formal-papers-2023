module

/-
Source paper attribution (adapted work):
- Authors: Maouche Youcef
- Title: Linear codes with arbitrary dimensional hull and pure LCD code
- Source: arXiv:2306.00285 (v1), https://arxiv.org/abs/2306.00285v1
- Copyright: Copyright © 2023 Maouche Youcef. Retained under the license below.
- License: Creative Commons Attribution 4.0 International (CC BY 4.0)
  https://creativecommons.org/licenses/by/4.0/
  https://creativecommons.org/licenses/by/4.0/legalcode
- Disclaimer of warranties: Provided "as-is" without representations or warranties of any kind
  (see Section 5 of the CC BY 4.0 legalcode).
- Modification notice: This Lean 4 module is an AI-generated formalization adapted from the
  mathematical content of the source preprint.
- Non-endorsement notice: Adaptation does not imply endorsement by the original author(s) or
  attribution parties.
-/

public import PaperLib.InformationTheory.Coding.Hull
public import PaperLib.InformationTheory.Coding.PlessPierceBound
public import Mathlib.Data.ZMod.Basic

import Papers.arxiv_2306_00285.GramRankAndLCD
import Papers.arxiv_2306_00285.ArbitraryHull
import PaperLib.InformationTheory.Coding.SpherePacking

/-!
# Gilbert–Varshamov Bounds for Self-Dual and $h$-Hull Codes (`arXiv:2306.00285v1`, Theorems 3.5–3.6)

Formalization of **Theorem 3.5** (`main.tex:263–265`) and **Theorem 3.6**
(`main.tex:269–271`) of Maouche Youcef's paper *Linear codes with arbitrary dimensional hull and
pure LCD code* (`arXiv:2306.00285v1`), backed by the Pless–Pierce (1973) Gilbert–Varshamov bounds
in `PaperLib.InformationTheory.Coding.PlessPierceBound` and Corollary 3.4 in
`Papers.arxiv_2306_00285.ArbitraryHull`.

## Source correspondence (`main.tex`, Section 3)

* Theorem 3.5 (lines 263–265):
  `theorem35_finite_selfDual_gilbertVarshamov_of_odd_card`,
  `theorem35_finite_selfDual_gilbertVarshamov`,
  `theorem35_asymptotic_selfDual_gilbertVarshamov`,
  `theorem35_asymptotic_selfDual_gilbertVarshamov_odd_card`,
  `theorem35_exists_pos_relDist_selfDual`.
* Theorem 3.6 (lines 269–271) and Gilbert–Varshamov hull/LCD consequences:
  `exists_unitDiagScale_hullDim_eq_meeting_varshamov_gilbert_of_isSelfDual`,
  `theorem36_finite_hullDim_eq_gilbertVarshamov`,
  `theorem36_asymptotic_hullDim_eq_gilbertVarshamov`,
  `theorem36_long_pos_hullDim_gilbertVarshamov`,
  `exists_isLCD_varshamov_gilbert`.
* Unconditional non-vacuity witness over `ZMod 5`:
  `gilbertVarshamov_witness_zmod_five`.

## Formalization Notes

* Theorem 3.6 (`main.tex:267, 269–271`) combines Theorem 3.5 and Corollary 3.4, and therefore
  inherits `3 < Fintype.card F` (`q > 3`) from Corollary 3.4 (while `theorem35_*` in
  `PlessPierceBound` holds over every finite field, odd or even characteristic).
-/

public section

noncomputable section

namespace Papers.arxiv_2306_00285

/-! ### 1. Theorem 3.5 (Pless–Pierce Gilbert–Varshamov Bounds for Self-Dual Codes) -/

section Theorem35

private lemma hammingBallVolume_mono_radius {q n r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    TauCeti.hammingBallVolume q n r₁ ≤ TauCeti.hammingBallVolume q n r₂ := by
  rw [TauCeti.hammingBallVolume_def, TauCeti.hammingBallVolume_def]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hr))

private lemma le_four_mul_of_hammingBallVolume_lt {q m d : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m)
    (hvol : TauCeti.hammingBallVolume q (4 * m) (d - 1) - 1 <
      (q - 1) * (q ^ (2 * m - 1) + 1)) :
    d ≤ 4 * m := by
  by_contra hlt
  have hd_gt : 4 * m ≤ d - 1 := by omega
  have hball_ge : q ^ (4 * m) ≤ TauCeti.hammingBallVolume q (4 * m) (d - 1) := by
    calc
      q ^ (4 * m) = TauCeti.hammingBallVolume q (4 * m) (4 * m) :=
        (TauCeti.hammingBallVolume_self (by omega : 1 ≤ q) (4 * m)).symm
      _ ≤ TauCeti.hammingBallVolume q (4 * m) (d - 1) := hammingBallVolume_mono_radius hd_gt
  have hpow2m : q ^ (2 * m) = q * q ^ (2 * m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ 2 * m), pow_succ']
  have hpow_ge1 : 1 ≤ q ^ (2 * m - 1) := Nat.one_le_pow _ _ (by omega)
  have hrhs_le : (q - 1) * (q ^ (2 * m - 1) + 1) ≤ 2 * q ^ (2 * m) := by
    calc
      (q - 1) * (q ^ (2 * m - 1) + 1) ≤ q * (2 * q ^ (2 * m - 1)) :=
        Nat.mul_le_mul (Nat.sub_le q 1) (by omega)
      _ = 2 * q ^ (2 * m) := by rw [hpow2m]; ring
  have hq2_ge : 4 ≤ q ^ 2 := by nlinarith
  have hpow_ge4 : 4 ≤ q ^ (2 * m) :=
    calc
      4 ≤ q ^ 2 := hq2_ge
      _ ≤ q ^ (2 * m) := Nat.pow_le_pow_right (by omega) (by omega)
  have h4m_ge : 4 * q ^ (2 * m) ≤ q ^ (4 * m) := by
    calc
      4 * q ^ (2 * m) ≤ q ^ 2 * q ^ (2 * m) := Nat.mul_le_mul_right _ hq2_ge
      _ = q ^ (2 + 2 * m) := (pow_add q 2 (2 * m)).symm
      _ ≤ q ^ (4 * m) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- Finite-length Pless–Pierce Gilbert–Varshamov bound for self-dual codes over finite fields of
odd cardinality (**Theorem 3.5**, `main.tex:263–265`). -/
theorem theorem35_finite_selfDual_gilbertVarshamov_of_odd_card
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] (hodd : Odd (Fintype.card F))
    {m d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d)
    (hvol : TauCeti.hammingBallVolume (Fintype.card F) (4 * m) (d - 1) - 1 <
      (Fintype.card F - 1) * (Fintype.card F ^ (2 * m - 1) + 1)) :
    ∃ C : TauCeti.LinearCode F (Fin (4 * m)),
      C.IsSelfDual ∧ Module.finrank F C = 2 * m ∧
      d ≤ (C : Set (Fin (4 * m) → F)).hammingMinDist :=
  InformationTheory.exists_isSelfDual_le_hammingMinDist_of_odd_card hodd hm hd hvol

/-- Unified finite-length Pless–Pierce Gilbert–Varshamov bound for self-dual codes over any finite
field (**Theorem 3.5**, `main.tex:263–265`). -/
theorem theorem35_finite_selfDual_gilbertVarshamov
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d)
    (hvol : TauCeti.hammingBallVolume (Fintype.card F) (4 * m) (d - 1) - 1 <
      (Fintype.card F - 1) * (Fintype.card F ^ (2 * m - 1) + 1)) :
    ∃ C : TauCeti.LinearCode F (Fin (4 * m)),
      C.IsSelfDual ∧ Module.finrank F C = 2 * m ∧
      d ≤ (C : Set (Fin (4 * m) → F)).hammingMinDist :=
  InformationTheory.exists_isSelfDual_le_hammingMinDist hm hd
    (le_four_mul_of_hammingBallVolume_lt Fintype.one_lt_card hm hvol) hvol

/-- **Theorem 3.5** (`main.tex:263–265`): over any finite field `F`, there
exists a sequence `C m` of self-dual linear codes of block length `4 * (m + 1) → ∞` and dimension
`2 * (m + 1)` whose relative minimum Hamming distance eventually exceeds every `δ ∈ (0, 1 - 1 / q)`
with `Real.qaryEntropy q δ / Real.log q < 1 / 2`. -/
theorem theorem35_asymptotic_selfDual_gilbertVarshamov
    (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    ∃ C : (m : ℕ) → TauCeti.LinearCode F (Fin (4 * (m + 1))),
      (∀ m, (C m).IsSelfDual) ∧
      (∀ m, Module.finrank F (C m) = 2 * (m + 1)) ∧
      (∀ δ : ℝ, 0 < δ → δ < 1 - 1 / (Fintype.card F : ℝ) →
        Real.qaryEntropy (Fintype.card F) δ / Real.log (Fintype.card F) < 1 / 2 →
        ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
          δ ≤ ((C m : Set (Fin (4 * (m + 1)) → F)).hammingMinDist : ℝ) / (4 * (m + 1) : ℝ)) :=
  InformationTheory.exists_selfDual_code_seq_gilbertVarshamov F

private lemma exists_isSelfDual_relDist_ge_of_odd_card
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] (hodd : Odd (Fintype.card F))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 - 1 / (Fintype.card F : ℝ))
    (hH : Real.qaryEntropy (Fintype.card F) δ / Real.log (Fintype.card F) < 1 / 2) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → 1 ≤ m →
      ∃ C : TauCeti.LinearCode F (Fin (4 * m)),
        C.IsSelfDual ∧ Module.finrank F C = 2 * m ∧
        δ ≤ ((C : Set (Fin (4 * m) → F)).hammingMinDist : ℝ) / (4 * m : ℝ) := by
  set q := Fintype.card F
  have hq_ge : 2 ≤ q := Fintype.one_lt_card
  have hq_real : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_ge
  have hlog_pos : 0 < Real.log (q : ℝ) := Real.log_pos (by linarith)
  have hH' : Real.qaryEntropy q δ < (1 / 2 : ℝ) * Real.log (q : ℝ) := by
    rwa [div_lt_iff₀ hlog_pos] at hH
  set α : ℝ := (1 / 2 : ℝ) * Real.log (q : ℝ) - Real.qaryEntropy q δ
  have hα_pos : 0 < α := sub_pos.mpr hH'
  refine ⟨Nat.ceil (Real.log 2 / (4 * α)) + 1, fun m hmM hm1 ↦ ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  set d : ℕ := Nat.ceil (δ * (4 * (m : ℝ)))
  have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
    have hle : δ * (4 * (m : ℝ)) ≤ 0 := by simpa [d, h0] using Nat.le_ceil (δ * (4 * (m : ℝ)))
    linarith [mul_pos hδ0 (mul_pos (by norm_num : (0 : ℝ) < 4) hm_pos)]
  have hd_sub_lt : ((d - 1 : ℕ) : ℝ) ≤ δ * ((4 * m : ℕ) : ℝ) := by
    have hceil := Nat.ceil_lt_add_one (a := δ * (4 * (m : ℝ))) (by positivity)
    rw [Nat.cast_sub hd1, Nat.cast_one]; push_cast; linarith
  have hball :=
    InformationTheory.hammingBallVolume_le_exp_mul_qaryEntropy hq_ge hδ0 hδ1.le hd_sub_lt
  have hlog2_le : Real.log 2 ≤ ((4 * m : ℕ) : ℝ) * α := by
    have hceil_le : Real.log 2 / (4 * α) ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (Real.log 2 / (4 * α)) ≤ m))
    have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * α)).mp hceil_le
    push_cast; linarith
  have hexp_bound : Real.exp (((4 * m : ℕ) : ℝ) * Real.qaryEntropy q δ) ≤
      (1 / 2 : ℝ) * Real.exp (((4 * m : ℕ) : ℝ) * ((1 / 2 : ℝ) * Real.log (q : ℝ))) := by
    have hsub : ((4 * m : ℕ) : ℝ) * Real.qaryEntropy q δ + Real.log 2 ≤
        ((4 * m : ℕ) : ℝ) * ((1 / 2 : ℝ) * Real.log (q : ℝ)) := by
      have : ((4 * m : ℕ) : ℝ) * α = ((4 * m : ℕ) : ℝ) * ((1 / 2 : ℝ) * Real.log (q : ℝ)) -
          ((4 * m : ℕ) : ℝ) * Real.qaryEntropy q δ := by ring
      linarith
    have hexp := Real.exp_le_exp.mpr hsub
    rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hexp; linarith
  have hrhs_gt : (1 / 2 : ℝ) * Real.exp (((4 * m : ℕ) : ℝ) * ((1 / 2 : ℝ) * Real.log (q : ℝ))) <
      (((q - 1) * (q ^ (2 * m - 1) + 1) : ℕ) : ℝ) := by
    have hpow_exp : Real.exp (((4 * m : ℕ) : ℝ) * ((1 / 2 : ℝ) * Real.log (q : ℝ))) =
        (q : ℝ) ^ (2 * m) := by
      rw [← Real.exp_log (pow_pos (by linarith : (0 : ℝ) < q) (2 * m)), Real.log_pow]
      congr 1; push_cast; ring
    have hq_sub : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
    have h2m_pow : (q : ℝ) ^ (2 * m) = (q : ℝ) * (q : ℝ) ^ (2 * m - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ 2 * m), pow_succ']
    have hpow_pos : (0 : ℝ) < (q : ℝ) ^ (2 * m - 1) := by positivity
    rw [hpow_exp]; push_cast; rw [hq_sub, h2m_pow]; nlinarith
  have hvol_real : ((TauCeti.hammingBallVolume q (4 * m) (d - 1) - 1 : ℕ) : ℝ) <
      (((q - 1) * (q ^ (2 * m - 1) + 1) : ℕ) : ℝ) := by
    rw [Nat.cast_sub (TauCeti.hammingBallVolume_pos q (4 * m) (d - 1)), Nat.cast_one]; linarith
  obtain ⟨C, hCsd, hCdim, hCdist⟩ := theorem35_finite_selfDual_gilbertVarshamov_of_odd_card
    hodd hm1 hd1 (by exact_mod_cast hvol_real)
  exact ⟨C, hCsd, hCdim, (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (m : ℝ))).mpr
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr hCdist))⟩

/-- **Theorem 3.5 (odd-cardinality form)** (`main.tex:263–265`): for any
finite field `F` of odd cardinality `q`, there exists a sequence of self-dual linear codes of length
`4 * (m + 1)` and dimension `2 * (m + 1)` asymptotically meeting the Gilbert–Varshamov bound. -/
theorem theorem35_asymptotic_selfDual_gilbertVarshamov_odd_card
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] (hodd : Odd (Fintype.card F)) :
    ∃ C : (m : ℕ) → TauCeti.LinearCode F (Fin (4 * (m + 1))),
      (∀ m, (C m).IsSelfDual) ∧
      (∀ m, Module.finrank F (C m) = 2 * (m + 1)) ∧
      (∀ δ : ℝ, 0 < δ → δ < 1 - 1 / (Fintype.card F : ℝ) →
        Real.qaryEntropy (Fintype.card F) δ / Real.log (Fintype.card F) < 1 / 2 →
        ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
          δ ≤ ((C m : Set (Fin (4 * (m + 1)) → F)).hammingMinDist : ℝ) / (4 * (m + 1) : ℝ)) := by
  classical
  set q := Fintype.card F
  have hq_ge : 2 ≤ q := Fintype.one_lt_card
  have hbest : ∀ m : ℕ, ∃ C : TauCeti.LinearCode F (Fin (4 * (m + 1))),
      C.IsSelfDual ∧ Module.finrank F C = 2 * (m + 1) ∧
      ∀ C' : TauCeti.LinearCode F (Fin (4 * (m + 1))), C'.IsSelfDual →
        (C' : Set (Fin (4 * (m + 1)) → F)).hammingMinDist ≤
          (C : Set (Fin (4 * (m + 1)) → F)).hammingMinDist := fun m ↦ by
    let SD : Finset (TauCeti.LinearCode F (Fin (4 * (m + 1)))) :=
      Finset.univ.filter fun C ↦ C.IsSelfDual
    have hSD_ne : SD.Nonempty := by
      have hvol : TauCeti.hammingBallVolume q (4 * (m + 1)) (1 - 1) - 1 <
          (q - 1) * (q ^ (2 * (m + 1) - 1) + 1) := by
        simp only [Nat.sub_self, TauCeti.hammingBallVolume_zero_right]
        exact Nat.mul_pos (by omega) (Nat.succ_pos _)
      obtain ⟨C₀, hC₀sd, -, -⟩ := theorem35_finite_selfDual_gilbertVarshamov_of_odd_card
        hodd (Nat.succ_pos m) le_rfl hvol
      exact ⟨C₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC₀sd⟩⟩
    obtain ⟨C, hCSD, hmax⟩ := Finset.exists_max_image SD
      (fun D ↦ (D : Set (Fin (4 * (m + 1)) → F)).hammingMinDist) hSD_ne
    have hCsd : C.IsSelfDual := (Finset.mem_filter.mp hCSD).2
    have hCdim : Module.finrank F C = 2 * (m + 1) := by
      have := hCsd.two_mul_finrank_eq_card; rw [Fintype.card_fin] at this; omega
    exact ⟨C, hCsd, hCdim, fun C' hC'sd ↦
      hmax C' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC'sd⟩)⟩
  choose C hCsd hCdim hCmax using hbest
  refine ⟨C, hCsd, hCdim, fun δ hδ0 hδ1 hH ↦ ?_⟩
  obtain ⟨M₀, hM₀⟩ := exists_isSelfDual_relDist_ge_of_odd_card hodd hδ0 hδ1 hH
  refine ⟨M₀, fun m hm ↦ ?_⟩
  obtain ⟨C', hC'sd, -, hC'dist⟩ := hM₀ (m + 1) (by omega) (Nat.succ_pos m)
  have hle : ((C' : Set (Fin (4 * (m + 1)) → F)).hammingMinDist : ℝ) ≤
      ((C m : Set (Fin (4 * (m + 1)) → F)).hammingMinDist : ℝ) := by
    exact_mod_cast hCmax m C' hC'sd
  have hC'dist' : δ ≤ ((C' : Set (Fin (4 * (m + 1)) → F)).hammingMinDist : ℝ) /
      (4 * ((m : ℝ) + 1)) := by simpa [Nat.cast_add, Nat.cast_one] using hC'dist
  exact hC'dist'.trans (div_le_div_of_nonneg_right hle (by positivity))

/-- Positive-relative-distance witness for **Theorem 3.5**: over any finite field `F` of odd
cardinality `q`, there exists `δ > 0` (`δ < 1 - 1 / q`, `h_q(δ) / log q < 1 / 2`) asymptotically
achieved by a sequence of self-dual linear codes of block length `4 * (m + 1)`. -/
theorem theorem35_exists_pos_relDist_selfDual
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] (hodd : Odd (Fintype.card F)) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 - 1 / (Fintype.card F : ℝ) ∧
      Real.qaryEntropy (Fintype.card F) δ / Real.log (Fintype.card F) < 1 / 2 ∧
      ∃ C : (m : ℕ) → TauCeti.LinearCode F (Fin (4 * (m + 1))),
        (∀ m, (C m).IsSelfDual) ∧
        (∀ m, Module.finrank F (C m) = 2 * (m + 1)) ∧
        ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
          δ ≤ ((C m : Set (Fin (4 * (m + 1)) → F)).hammingMinDist : ℝ) / (4 * (m + 1) : ℝ) := by
  obtain ⟨δ, hδ0, hδ1, hH⟩ :=
    InformationTheory.exists_pos_qaryEntropy_div_log_lt_half (Fintype.one_lt_card (α := F))
  obtain ⟨C, hCsd, hCdim, hGV⟩ := theorem35_asymptotic_selfDual_gilbertVarshamov_odd_card hodd
  exact ⟨δ, hδ0, hδ1, hH, C, hCsd, hCdim, hGV δ hδ0 hδ1 hH⟩

end Theorem35

/-! ### 2. Theorem 3.6 ($h$-Hull Codes Meeting the Gilbert–Varshamov Bound and LCD GV) -/

section Theorem36

/-- General self-dual-to-$h$-hull distance transfer via Corollary 3.4 (`main.tex:257–259, 267–271`):
over any finite field `F` with `3 < Fintype.card F`, any self-dual code `C` of dimension `≥ h` and
minimum distance `≥ d` admits a diagonal unit scaling `C.unitDiagScale a` of hull dimension `h`,
the same dimension, and minimum distance `≥ d`. -/
theorem exists_unitDiagScale_hullDim_eq_meeting_varshamov_gilbert_of_isSelfDual
    {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]
    (hF : 3 < Fintype.card F) {C : TauCeti.LinearCode F ι} (hC : C.IsSelfDual)
    {h d : ℕ} (hh : h ≤ Module.finrank F C) (hd : d ≤ (C : Set (ι → F)).hammingMinDist) :
    ∃ a : ι → Fˣ,
      (C.unitDiagScale a).hullDim = h ∧
        Module.finrank F (C.unitDiagScale a) = Module.finrank F C ∧
        d ≤ ((C.unitDiagScale a : Set (ι → F))).hammingMinDist := by
  obtain ⟨a, hhull, hdim, hdist⟩ := exists_unitDiagScale_hullDim_eq_of_isSelfDual hF hC hh
  exact ⟨a, hhull, hdim, hdist ▸ hd⟩

/-- Finite-length Pless–Pierce Gilbert–Varshamov existence of $h$-hull linear codes
(**Theorem 3.6**, `main.tex:269–271`): for `q > 3`, `1 ≤ m`, `1 ≤ d`, `h ≤ 2 * m`, and
`V_q(4m, d - 1) - 1 < (q - 1) * (q^(2m - 1) + 1)`, there exists a `[4m, 2m]` code of hull
dimension `h` and minimum distance `≥ d`. -/
theorem theorem36_finite_hullDim_eq_gilbertVarshamov
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : 3 < Fintype.card F) {m d h : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) (hh : h ≤ 2 * m)
    (hvol : TauCeti.hammingBallVolume (Fintype.card F) (4 * m) (d - 1) - 1 <
      (Fintype.card F - 1) * (Fintype.card F ^ (2 * m - 1) + 1)) :
    ∃ C : TauCeti.LinearCode F (Fin (4 * m)),
      C.hullDim = h ∧ Module.finrank F C = 2 * m ∧
      d ≤ (C : Set (Fin (4 * m) → F)).hammingMinDist := by
  obtain ⟨C₀, hC₀sd, hC₀dim, hC₀dist⟩ := theorem35_finite_selfDual_gilbertVarshamov hm hd hvol
  obtain ⟨a, hhull, hdim, hdist⟩ := exists_unitDiagScale_hullDim_eq_of_isSelfDual
    hF hC₀sd (by omega : h ≤ Module.finrank F C₀)
  exact ⟨C₀.unitDiagScale a, hhull, hdim.trans hC₀dim, hdist ▸ hC₀dist⟩

/-- **Theorem 3.6** (`main.tex:269–271`): over any finite field `F` with `3 < Fintype.card F` and
any fixed `h : ℕ`, there exists a sequence `C m` of linear codes of block length
`4 * (m + h + 1) → ∞`, dimension `2 * (m + h + 1)` (rate `1 / 2`), and exact hull dimension
`(C m).hullDim = h` whose relative minimum distance eventually exceeds every `δ ∈ (0, 1 - 1 / q)`
with `Real.qaryEntropy q δ / Real.log q < 1 / 2`. -/
theorem theorem36_asymptotic_hullDim_eq_gilbertVarshamov
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : 3 < Fintype.card F) (h : ℕ) :
    ∃ C : (m : ℕ) → TauCeti.LinearCode F (Fin (4 * (m + h + 1))),
      (∀ m, (C m).hullDim = h) ∧
      (∀ m, Module.finrank F (C m) = 2 * (m + h + 1)) ∧
      (∀ δ : ℝ, 0 < δ → δ < 1 - 1 / (Fintype.card F : ℝ) →
        Real.qaryEntropy (Fintype.card F) δ / Real.log (Fintype.card F) < 1 / 2 →
        ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
          δ ≤ ((C m : Set (Fin (4 * (m + h + 1)) → F)).hammingMinDist : ℝ) /
            (4 * (m + h + 1) : ℝ)) := by
  classical
  obtain ⟨C₀, hC₀sd, hC₀dim, hC₀gv⟩ := theorem35_asymptotic_selfDual_gilbertVarshamov F
  have hscale : ∀ m : ℕ, ∃ a : Fin (4 * (m + h + 1)) → Fˣ,
      ((C₀ (m + h)).unitDiagScale a).hullDim = h ∧
      Module.finrank F ((C₀ (m + h)).unitDiagScale a) = 2 * (m + h + 1) ∧
      (((C₀ (m + h)).unitDiagScale a : Set (Fin (4 * (m + h + 1)) → F))).hammingMinDist =
        (C₀ (m + h) : Set (Fin (4 * (m + h + 1)) → F)).hammingMinDist := fun m ↦ by
    have hdim_m := hC₀dim (m + h)
    obtain ⟨a, hhull, hdim, hdist⟩ := exists_unitDiagScale_hullDim_eq_of_isSelfDual
      hF (hC₀sd (m + h)) (by omega : h ≤ Module.finrank F (C₀ (m + h)))
    exact ⟨a, hhull, hdim.trans (by omega), hdist⟩
  choose a ha_hull ha_dim ha_dist using hscale
  refine ⟨fun m ↦ (C₀ (m + h)).unitDiagScale (a m), ha_hull, ha_dim, fun δ hδ0 hδ1 hH ↦ ?_⟩
  obtain ⟨M₀, hM₀⟩ := hC₀gv δ hδ0 hδ1 hH
  refine ⟨M₀, fun m hm ↦ ?_⟩
  have hle := hM₀ (m + h) (by omega)
  have hlen : (4 * ((m + h : ℕ) + 1) : ℝ) = (4 * (m + h + 1) : ℝ) := by push_cast; ring
  rw [ha_dist m]
  simpa only [hlen] using hle

/-- **Theorem 3.6 (positive integer `1 ≤ h` form)** (`main.tex:270`): for any fixed `1 ≤ h` over
`F` with `3 < Fintype.card F`, there exists a sequence of `h`-hull linear codes of block length
`4 * (m + h + 1)` and rate `1 / 2` meeting the Gilbert–Varshamov bound. -/
theorem theorem36_long_pos_hullDim_gilbertVarshamov
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : 3 < Fintype.card F) {h : ℕ} (hh : 1 ≤ h) :
    ∃ C : (m : ℕ) → TauCeti.LinearCode F (Fin (4 * (m + h + 1))),
      (∀ m, (C m).hullDim = h) ∧
      (∀ m, Module.finrank F (C m) = 2 * (m + h + 1)) ∧
      (∀ δ : ℝ, 0 < δ → δ < 1 - 1 / (Fintype.card F : ℝ) →
        Real.qaryEntropy (Fintype.card F) δ / Real.log (Fintype.card F) < 1 / 2 →
        ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
          δ ≤ ((C m : Set (Fin (4 * (m + h + 1)) → F)).hammingMinDist : ℝ) /
            (4 * (m + h + 1) : ℝ)) := by
  rcases h with _ | k
  · exact absurd hh (by decide)
  · exact theorem36_asymptotic_hullDim_eq_gilbertVarshamov hF (k + 1)

/-- Linear Varshamov–Gilbert existence of LCD codes over any finite field `F` with
`3 < Fintype.card F`. -/
theorem exists_isLCD_varshamov_gilbert
    {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]
    (hF : 3 < Fintype.card F) {k d : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card ι) (hd1 : 1 ≤ d)
    (hvg : d = 1 ∨ TauCeti.hammingBallVolume (Fintype.card F) (Fintype.card ι - 1) (d - 2) <
      Fintype.card F ^ (Fintype.card ι - k)) :
    ∃ C : TauCeti.LinearCode F ι,
      C.IsLCD ∧ Module.finrank F C = k ∧ d ≤ (C : Set (ι → F)).hammingMinDist := by
  obtain ⟨C, hdim, hdist⟩ :=
    TauCeti.LinearCode.exists_linearCode_hammingMinDist_varshamov_gilbert hk1 hk hd1 hvg
  obtain ⟨a, ha_lcd⟩ := exists_unitDiagScale_isLCD hF C
  exact ⟨C.unitDiagScale a, ha_lcd, (C.finrank_unitDiagScale a).trans hdim,
    (C.hammingMinDist_unitDiagScale a).symm ▸ hdist⟩

end Theorem36

/-! ### 3. Unconditional Non-Vacuity Witness over `ZMod 5` -/

section NonVacuityWitness

local instance instFactPrimeFiveGV : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Unconditional non-degenerate witness over `ZMod 5` instantiating the finite-length Pless–Pierce
self-dual Gilbert–Varshamov bound (`[4, 2, ≥ 2]`), the `h`-hull transfer for `h = 0, 1, 2`, and
LCD Gilbert–Varshamov existence (`[6, 3, ≥ 3]`). -/
theorem gilbertVarshamov_witness_zmod_five :
    (∃ C : TauCeti.LinearCode (ZMod 5) (Fin 4),
      C.IsSelfDual ∧ Module.finrank (ZMod 5) C = 2 ∧
      2 ≤ (C : Set (Fin 4 → ZMod 5)).hammingMinDist ∧
      (∀ h ≤ 2, ∃ a : Fin 4 → (ZMod 5)ˣ,
        (C.unitDiagScale a).hullDim = h ∧
        Module.finrank (ZMod 5) (C.unitDiagScale a) = 2 ∧
        2 ≤ ((C.unitDiagScale a : Set (Fin 4 → ZMod 5))).hammingMinDist)) ∧
    (∃ C : TauCeti.LinearCode (ZMod 5) (Fin 6),
      C.IsLCD ∧ Module.finrank (ZMod 5) C = 3 ∧
      3 ≤ (C : Set (Fin 6 → ZMod 5)).hammingMinDist) := by
  have hF : 3 < Fintype.card (ZMod 5) := by rw [ZMod.card]; decide
  have hvol_sd : TauCeti.hammingBallVolume (Fintype.card (ZMod 5)) (4 * 1) (2 - 1) - 1 <
      (Fintype.card (ZMod 5) - 1) * (Fintype.card (ZMod 5) ^ (2 * 1 - 1) + 1) := by
    rw [ZMod.card]
    simp [TauCeti.hammingBallVolume_def, TauCeti.hammingSphereVolume_def]
  obtain ⟨C, hCsd, hCdim, hCdist⟩ :=
    theorem35_finite_selfDual_gilbertVarshamov (F := ZMod 5) (m := 1) (d := 2)
      le_rfl (by decide) hvol_sd
  have hvol_lcd : TauCeti.hammingBallVolume (Fintype.card (ZMod 5))
      (Fintype.card (Fin 6) - 1) (3 - 2) <
      Fintype.card (ZMod 5) ^ (Fintype.card (Fin 6) - 3) := by
    rw [ZMod.card, Fintype.card_fin]
    simp [TauCeti.hammingBallVolume_def, TauCeti.hammingSphereVolume_def]
  obtain ⟨C_lcd, hC_lcd, hC_lcd_dim, hC_lcd_dist⟩ :=
    exists_isLCD_varshamov_gilbert (F := ZMod 5) (ι := Fin 6) hF (k := 3) (d := 3)
      (by decide) (by decide) (by decide) (Or.inr hvol_lcd)
  refine ⟨⟨C, hCsd, hCdim, hCdist, fun h hh ↦ ?_⟩, ⟨C_lcd, hC_lcd, hC_lcd_dim, hC_lcd_dist⟩⟩
  obtain ⟨a, hhull, hdim, hdist⟩ :=
    exists_unitDiagScale_hullDim_eq_meeting_varshamov_gilbert_of_isSelfDual
      hF hCsd (by omega : h ≤ Module.finrank (ZMod 5) C) hCdist
  exact ⟨a, hhull, hdim.trans hCdim, hdist⟩

end NonVacuityWitness

end Papers.arxiv_2306_00285

end

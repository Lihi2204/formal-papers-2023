module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Liehr, "Arithmetic progressions and
   holomorphic phase retrieval", arXiv:2308.05722 (v2), https://arxiv.org/abs/2308.05722 (DOI:
   https://doi.org/10.1112/blms.13134). Original paper copyright (c) 2023-2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.LaplaceTransform.PaleyWiener.Basic
public import Mathlib.Analysis.Meromorphic.Divisor
public import Papers.arxiv_2308_05722.Basic

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Convex.Contractible
import TauCeti.Analysis.Complex.DivisorFactorization

/-!
# Holomorphic Phase Retrieval on Rotated Line Families (`arxiv-2308.05722`)

Characterization of rotated parallel-line uniqueness sets $e^{i\theta}(\mathbb{R} + i\Lambda)$
and accumulation-point line subsets $e^{i\theta}(\Gamma + i\Lambda)$ for holomorphic phase
retrieval in spaces of entire functions, following Lukas Liehr,
*Arithmetic progressions and holomorphic phase retrieval*:

1. Rotated parallel line families `rotatedLineSet` ($e^{i\theta}(\Gamma + i\Lambda)$) and
   `rotatedLines` ($e^{i\theta}(\mathbb{R} + i\Lambda)$) with complete membership, rotation-image,
   and monotonicity APIs.
2. Holomorphic zero multiplicity `zeroMult` ($m_F(z)$ via `analyticOrderNatAt`), iterated
   derivative characterization, multiplicativity, translation invariance, Schwarz-reflection
   symmetry, and divisor bridge `divisor_univ_eq_zeroMult`.
3. Standard Lean axioms zero-free exponential factorization `exists_entire_mul_exp_of_zeroMult_eq`
   via
   `TauCeti.exists_differentiableOn_eqOn_mul_exp_of_divisor_eq`, together with Lemma 2.2
   (`periodicity_of_norm_exp_eq_one` and `zeroMult_sub_periodic_of_norm_eq`).
4. Necessity (`not_isPhaseRetrievalSet_rotatedLines_of_isInArithProg`), general sufficiency for
   arbitrary sets of entire functions (`isPhaseRetrievalSet_rotatedLines_of_not_isInArithProg`),
   and Theorem 1.1 (`isPhaseRetrievalSet_rotatedLines_iff`,
   `isPhaseRetrievalSet_submodule_rotatedLines_iff`, `isPhaseRetrievalSet_entire_rotatedLines_iff`)
   with active positive and negative witnesses.
5. Accumulation-point modulus extension (`norm_eqOn_rotatedLines_of_accPt`) and partial-line
   phase retrieval theorems (`isPhaseRetrievalSet_rotatedLineSet_of_accPt`,
   `isPhaseRetrievalSet_rotatedLineSet_of_infinite_isBounded`).

## Main declarations

- Rotated line families (`Papers.arxiv_2308_05722`): `rotatedLineSet`, `rotatedLineSet_def`,
  `mem_rotatedLineSet_iff`, `rotatedLines`, `rotatedLines_def`, `mem_rotatedLines_iff`,
  `rotatedLineSet_univ_eq_rotatedLines`, `rotatedLines_zero_eq`, `rotatedLines_eq_image`,
  `rotatedLineSet_zero_eq`, `rotatedLineSet_eq_image`, `rotatedLineSet_mono`,
  `rotatedLines_mono`, `rotatedLineSet_subset_rotatedLines`, and membership witnesses.
- Zero multiplicity (`Papers.arxiv_2308_05722`): `zeroMult`, `zeroMult_def`,
  `zeroMult_eq_zero_of_ne_zero`, `apply_eq_zero_of_zeroMult_ne_zero`, `zeroMult_zero`,
  `zeroMult_eq_zero_of_eq_zero`, `zeroMult_eq_zero_iff`, `zeroMult_pos_iff`,
  `zeroMult_eq_iff_iteratedDeriv`, `zeroMult_mul`, `zeroMult_comp_add`, `zeroMult_schwarzReflect`,
  `divisor_univ_eq_zeroMult`, and witnesses.
- Exponential quotient & periodicity (`Papers.arxiv_2308_05722`):
  `exists_entire_mul_exp_of_zeroMult_eq`, `periodicity_of_norm_exp_eq_one`,
  `periodicity_of_norm_exp_eq_one_on`, `zeroMult_sub_periodic_of_norm_eq`,
  `zeroMult_sub_periodic_of_norm_eq_on`.
- Theorem 1.1 (`Papers.arxiv_2308_05722`): `not_isPhaseRetrievalSet_rotatedLines_of_isInArithProg`,
  `isPhaseRetrievalSet_rotatedLines_of_not_isInArithProg`, `isPhaseRetrievalSet_rotatedLines_iff`,
  `isPhaseRetrievalSet_submodule_rotatedLines_iff`, `isPhaseRetrievalSet_entire_rotatedLines_iff`,
  and witnesses on `{0, 1, √2}` and `{0, 1, 2}`.
- Remarks 2.3 & 2.4 (`Papers.arxiv_2308_05722`): `norm_eqOn_rotatedLines_of_accPt`,
  `isPhaseRetrievalSet_rotatedLineSet_of_accPt`,
  `isPhaseRetrievalSet_rotatedLineSet_of_infinite_isBounded`,
  `isPhaseRetrievalSet_rotatedLineSet_Iic_zero`,
  `isPhaseRetrievalSet_rotatedLineSet_Icc_zero_one`.

## Source correspondence

From `main.tex`:
- Section 2 (`main.tex:251-257`): `zeroMult` and API.
- Lemma `\ref{lma:periodicity}` (`main.tex:266-272`): `periodicity_of_norm_exp_eq_one`,
  `zeroMult_sub_periodic_of_norm_eq` (generalized by omitting `x ≠ y`).
- Theorem `\ref{thm:main}` (`main.tex:108-110`, proof `main.tex:293-375`):
  `not_isPhaseRetrievalSet_rotatedLines_of_isInArithProg`,
  `isPhaseRetrievalSet_rotatedLines_of_not_isInArithProg`, `isPhaseRetrievalSet_rotatedLines_iff`,
  `isPhaseRetrievalSet_submodule_rotatedLines_iff`, `isPhaseRetrievalSet_entire_rotatedLines_iff`.
- Remark `\ref{rem:acc_point}` (`main.tex:377-391`): `norm_eqOn_rotatedLines_of_accPt`,
  `isPhaseRetrievalSet_rotatedLineSet_of_accPt`,
  `isPhaseRetrievalSet_rotatedLineSet_of_infinite_isBounded`.
- Remark (`main.tex:393-395`): `isPhaseRetrievalSet_rotatedLines_of_not_isInArithProg`.
-/

@[expose] public section
noncomputable section

open Filter Set Topology

namespace Papers.arxiv_2308_05722

/-! ### 1. Line families and rotated products -/

/-- The rotated Cartesian line subset `e^{iθ}(Γ + iΛ)` in `ℂ`. -/
def rotatedLineSet (θ : ℝ) (Γ Λ : Set ℝ) : Set ℂ :=
  {z : ℂ | ∃ x ∈ Γ, ∃ y ∈ Λ, z = Complex.exp (Complex.I * (θ : ℂ)) * ((x : ℂ) + Complex.I * y)}

/-- Definitional equation for `rotatedLineSet`. -/
theorem rotatedLineSet_def (θ : ℝ) (Γ Λ : Set ℝ) :
    rotatedLineSet θ Γ Λ =
      {z : ℂ | ∃ x ∈ Γ, ∃ y ∈ Λ,
        z = Complex.exp (Complex.I * (θ : ℂ)) * ((x : ℂ) + Complex.I * y)} := by
  rfl

/-- Membership characterization for `rotatedLineSet`. -/
@[simp, grind =]
theorem mem_rotatedLineSet_iff {θ : ℝ} {Γ Λ : Set ℝ} {z : ℂ} :
    z ∈ rotatedLineSet θ Γ Λ ↔
      ∃ x ∈ Γ, ∃ y ∈ Λ, z = Complex.exp (Complex.I * (θ : ℂ)) * ((x : ℂ) + Complex.I * y) :=
  Iff.rfl

/-- The rotated parallel line family `e^{iθ}(ℝ + iΛ)` in `ℂ`. -/
def rotatedLines (θ : ℝ) (Λ : Set ℝ) : Set ℂ :=
  rotatedLineSet θ Set.univ Λ

/-- Definitional equation for `rotatedLines`. -/
theorem rotatedLines_def (θ : ℝ) (Λ : Set ℝ) :
    rotatedLines θ Λ = rotatedLineSet θ Set.univ Λ := by
  rfl

/-- Membership characterization for `rotatedLines`. -/
@[simp, grind =]
theorem mem_rotatedLines_iff {θ : ℝ} {Λ : Set ℝ} {z : ℂ} :
    z ∈ rotatedLines θ Λ ↔
      ∃ x : ℝ, ∃ y ∈ Λ, z = Complex.exp (Complex.I * (θ : ℂ)) * ((x : ℂ) + Complex.I * y) := by
  simp [rotatedLines_def, mem_rotatedLineSet_iff]

/-- Identification of `rotatedLineSet θ Set.univ Λ` with `rotatedLines θ Λ`. -/
theorem rotatedLineSet_univ_eq_rotatedLines (θ : ℝ) (Λ : Set ℝ) :
    rotatedLineSet θ Set.univ Λ = rotatedLines θ Λ :=
  rfl

/-- Every `rotatedLineSet θ Γ Λ` is contained in `rotatedLines θ Λ`. -/
theorem rotatedLineSet_subset_rotatedLines (θ : ℝ) (Γ Λ : Set ℝ) :
    rotatedLineSet θ Γ Λ ⊆ rotatedLines θ Λ :=
  fun _ ⟨x, _, y, hy, hz⟩ ↦ ⟨x, Set.mem_univ x, y, hy, hz⟩

/-- Image representation of `rotatedLineSet θ Γ Λ` as rotation of
`{z : ℂ | z.re ∈ Γ ∧ z.im ∈ Λ}`. -/
theorem rotatedLineSet_eq_image (θ : ℝ) (Γ Λ : Set ℝ) :
    rotatedLineSet θ Γ Λ =
      (Complex.exp (Complex.I * (θ : ℂ)) * ·) '' {z : ℂ | z.re ∈ Γ ∧ z.im ∈ Λ} := by
  ext z
  simp only [mem_rotatedLineSet_iff, mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    refine ⟨(x : ℂ) + Complex.I * (y : ℂ), ?_, rfl⟩
    simp [hx, hy]
  · rintro ⟨w, ⟨hre, him⟩, rfl⟩
    refine ⟨w.re, hre, w.im, him, ?_⟩
    rw [mul_comm Complex.I (w.im : ℂ), Complex.re_add_im]

/-- At rotation angle `θ = 0`, `rotatedLineSet 0 Γ Λ` is `{z : ℂ | z.re ∈ Γ ∧ z.im ∈ Λ}`. -/
theorem rotatedLineSet_zero_eq (Γ Λ : Set ℝ) :
    rotatedLineSet 0 Γ Λ = {z : ℂ | z.re ∈ Γ ∧ z.im ∈ Λ} := by
  rw [rotatedLineSet_eq_image]
  simp

/-- Image representation of `rotatedLines θ Λ` as rotation of `{z : ℂ | z.im ∈ Λ}`. -/
theorem rotatedLines_eq_image (θ : ℝ) (Λ : Set ℝ) :
    rotatedLines θ Λ = (Complex.exp (Complex.I * (θ : ℂ)) * ·) '' {z : ℂ | z.im ∈ Λ} := by
  rw [← rotatedLineSet_univ_eq_rotatedLines, rotatedLineSet_eq_image]
  simp

/-- At rotation angle `θ = 0`, `rotatedLines 0 Λ` is `{z : ℂ | z.im ∈ Λ}`. -/
theorem rotatedLines_zero_eq (Λ : Set ℝ) : rotatedLines 0 Λ = {z : ℂ | z.im ∈ Λ} := by
  rw [rotatedLines_eq_image]
  simp

/-- Monotonicity of `rotatedLineSet` in both factor sets. -/
theorem rotatedLineSet_mono {θ : ℝ} {Γ₁ Γ₂ Λ₁ Λ₂ : Set ℝ} (hΓ : Γ₁ ⊆ Γ₂) (hΛ : Λ₁ ⊆ Λ₂) :
    rotatedLineSet θ Γ₁ Λ₁ ⊆ rotatedLineSet θ Γ₂ Λ₂ := by
  intro z hz
  rw [mem_rotatedLineSet_iff] at hz ⊢
  obtain ⟨x, hx, y, hy, rfl⟩ := hz
  exact ⟨x, hΓ hx, y, hΛ hy, rfl⟩

/-- Monotonicity of `rotatedLines` with respect to subset inclusion. -/
theorem rotatedLines_mono {θ : ℝ} {Λ₁ Λ₂ : Set ℝ} (hΛ : Λ₁ ⊆ Λ₂) :
    rotatedLines θ Λ₁ ⊆ rotatedLines θ Λ₂ :=
  rotatedLineSet_mono Subset.rfl hΛ

/-- Positive membership witness for `rotatedLineSet` and `rotatedLines`: `1 + I` lies in
`rotatedLineSet 0 (Set.Icc 0 2) {1}` and `rotatedLines 0 {1}`. -/
theorem one_add_I_mem_rotatedLineSet_and_rotatedLines :
    (1 : ℂ) + Complex.I ∈ rotatedLineSet 0 (Set.Icc (0 : ℝ) 2) ({1} : Set ℝ) ∧
      (1 : ℂ) + Complex.I ∈ rotatedLines 0 ({1} : Set ℝ) := by
  rw [rotatedLineSet_zero_eq, rotatedLines_zero_eq]
  simp [mem_Icc]

/-- Negative membership witness for `rotatedLines` and `rotatedLineSet`: `0` does not belong to
`rotatedLines θ {1}` (hence nor to `rotatedLineSet θ Γ {1}`) for any angle `θ`. -/
theorem zero_notMem_rotatedLines_singleton_one (θ : ℝ) (Γ : Set ℝ) :
    (0 : ℂ) ∉ rotatedLines θ ({1} : Set ℝ) ∧ (0 : ℂ) ∉ rotatedLineSet θ Γ ({1} : Set ℝ) := by
  have hnot : (0 : ℂ) ∉ rotatedLines θ ({1} : Set ℝ) := by
    rw [mem_rotatedLines_iff]
    rintro ⟨x, y, hy, h0⟩
    rw [mem_singleton_iff] at hy
    subst hy
    have hmul : (x : ℂ) + Complex.I * (1 : ℂ) = 0 :=
      (mul_eq_zero.mp h0.symm).resolve_left (Complex.exp_ne_zero _)
    have him := congrArg Complex.im hmul
    simp at him
  exact ⟨hnot, fun h ↦ hnot (rotatedLineSet_subset_rotatedLines θ Γ {1} h)⟩

/-! ### 2. Holomorphic zero multiplicity -/

/-- Zero multiplicity `m_F(z)` of a function `F : ℂ → ℂ` at `z`, defined as
`analyticOrderNatAt F z`. -/
def zeroMult (F : ℂ → ℂ) (z : ℂ) : ℕ :=
  analyticOrderNatAt F z

/-- Definitional equation for `zeroMult`. -/
theorem zeroMult_def (F : ℂ → ℂ) (z : ℂ) : zeroMult F z = analyticOrderNatAt F z := by
  rfl

/-- A nonvanishing point has zero multiplicity `0`. -/
theorem zeroMult_eq_zero_of_ne_zero {F : ℂ → ℂ} {z : ℂ} (hz : F z ≠ 0) : zeroMult F z = 0 := by
  rw [zeroMult_def, analyticOrderNatAt]
  by_cases hA : AnalyticAt ℂ F z
  · rw [hA.analyticOrderAt_eq_zero.mpr hz, ENat.toNat_zero]
  · rw [analyticOrderAt_of_not_analyticAt hA, ENat.toNat_zero]

/-- If `zeroMult F z ≠ 0`, then `F` vanishes at `z`. -/
theorem apply_eq_zero_of_zeroMult_ne_zero {F : ℂ → ℂ} {z : ℂ} (hz : zeroMult F z ≠ 0) :
    F z = 0 :=
  apply_eq_zero_of_analyticOrderNatAt_ne_zero hz

/-- The identically zero function has `zeroMult 0 z = 0` everywhere. -/
@[simp]
theorem zeroMult_zero (z : ℂ) : zeroMult 0 z = 0 := by
  simp [zeroMult_def, analyticOrderNatAt]

/-- Any function equal to `0` has `zeroMult F z = 0` everywhere. -/
theorem zeroMult_eq_zero_of_eq_zero {F : ℂ → ℂ} (hF : F = 0) (z : ℂ) : zeroMult F z = 0 := by
  subst hF
  exact zeroMult_zero z

private lemma analyticOrderAt_ne_top_of_differentiable {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hFne : F ≠ 0) (z : ℂ) : analyticOrderAt F z ≠ ⊤ := by
  have hA := Complex.analyticOnNhd_univ_iff_differentiable.mpr hF
  exact (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero z fun w ↦ hA w trivial).not.mpr hFne

/-- For an entire non-identically-zero function `F`, `zeroMult F z = 0` iff `F z ≠ 0`. -/
theorem zeroMult_eq_zero_iff {F : ℂ → ℂ} (hF : Differentiable ℂ F) (hFne : F ≠ 0) {z : ℂ} :
    zeroMult F z = 0 ↔ F z ≠ 0 := by
  have hA := Complex.analyticOnNhd_univ_iff_differentiable.mpr hF
  have hne : analyticOrderAt F z ≠ ⊤ := analyticOrderAt_ne_top_of_differentiable hF hFne z
  rw [zeroMult_def, ← Nat.cast_inj (R := ℕ∞), Nat.cast_analyticOrderNatAt hne, Nat.cast_zero]
  exact (hA z trivial).analyticOrderAt_eq_zero

/-- For an entire non-identically-zero function `F`, `0 < zeroMult F z` iff `F z = 0`. -/
theorem zeroMult_pos_iff {F : ℂ → ℂ} (hF : Differentiable ℂ F) (hFne : F ≠ 0) {z : ℂ} :
    0 < zeroMult F z ↔ F z = 0 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, zeroMult_eq_zero_iff hF hFne, not_not]

/-- Iterated-derivative characterization of `zeroMult F z = n` for entire `F ≠ 0`. -/
theorem zeroMult_eq_iff_iteratedDeriv {F : ℂ → ℂ} (hF : Differentiable ℂ F) (hFne : F ≠ 0)
    {z : ℂ} {n : ℕ} :
    zeroMult F z = n ↔ (∀ k < n, iteratedDeriv k F z = 0) ∧ iteratedDeriv n F z ≠ 0 := by
  have hA := Complex.analyticOnNhd_univ_iff_differentiable.mpr hF
  have hne : analyticOrderAt F z ≠ ⊤ := analyticOrderAt_ne_top_of_differentiable hF hFne z
  rw [zeroMult_def, ← Nat.cast_inj (R := ℕ∞), Nat.cast_analyticOrderNatAt hne]
  exact analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (hA z trivial)

/-- Additivity of `zeroMult` under multiplication of nonzero entire functions. -/
theorem zeroMult_mul {F H : ℂ → ℂ} (hF : Differentiable ℂ F) (hH : Differentiable ℂ H)
    (hFne : F ≠ 0) (hHne : H ≠ 0) (z : ℂ) :
    zeroMult (F * H) z = zeroMult F z + zeroMult H z := by
  have hAF := Complex.analyticOnNhd_univ_iff_differentiable.mpr hF
  have hAH := Complex.analyticOnNhd_univ_iff_differentiable.mpr hH
  exact analyticOrderNatAt_mul (hAF z trivial) (hAH z trivial)
    (analyticOrderAt_ne_top_of_differentiable hF hFne z)
    (analyticOrderAt_ne_top_of_differentiable hH hHne z)

/-- Translation invariance of `zeroMult` under `w ↦ w + c`. -/
theorem zeroMult_comp_add {F : ℂ → ℂ} (c z : ℂ) :
    zeroMult (fun w ↦ F (w + c)) z = zeroMult F (z + c) := by
  have hg : AnalyticAt ℂ (fun w : ℂ ↦ w + c) z := by fun_prop
  have hderiv : deriv (fun w : ℂ ↦ w + c) z ≠ 0 := by simp
  have hord := analyticOrderAt_comp_of_deriv_ne_zero (f := F) hg hderiv
  simpa [zeroMult_def, analyticOrderNatAt, Function.comp_def] using congrArg ENat.toNat hord

private lemma deriv_schwarzReflect_of_differentiable {F : ℂ → ℂ} (hF : Differentiable ℂ F) :
    deriv (PaleyWiener.schwarzReflect F) = PaleyWiener.schwarzReflect (deriv F) := by
  ext z
  have hd : HasDerivAt (PaleyWiener.schwarzReflect F) (star (deriv F (star z))) z :=
    PaleyWiener.hasDerivAt_schwarzReflect (hF (star z)).hasDerivAt
  rw [hd.deriv, PaleyWiener.schwarzReflect_apply]

private lemma iteratedDeriv_schwarzReflect {F : ℂ → ℂ} (hF : Differentiable ℂ F) (n : ℕ) (z : ℂ) :
    iteratedDeriv n (PaleyWiener.schwarzReflect F) z = star (iteratedDeriv n F (star z)) := by
  induction n generalizing F with
  | zero => simp [PaleyWiener.schwarzReflect_apply]
  | succ n ih =>
    have hA := Complex.analyticOnNhd_univ_iff_differentiable.mpr hF
    have hFd : Differentiable ℂ (deriv F) := fun w ↦ (hA w trivial).deriv.differentiableAt
    rw [iteratedDeriv_succ', deriv_schwarzReflect_of_differentiable hF, ih hFd,
      ← iteratedDeriv_succ']

/-- Zero multiplicity of the Schwarz reflection `PaleyWiener.schwarzReflect F` at `z` equals the
zero multiplicity of `F` at `star z`. -/
theorem zeroMult_schwarzReflect {F : ℂ → ℂ} (hF : Differentiable ℂ F) (z : ℂ) :
    zeroMult (PaleyWiener.schwarzReflect F) z = zeroMult F (star z) := by
  by_cases hFne : F = 0
  · subst hFne
    have h0 : PaleyWiener.schwarzReflect (0 : ℂ → ℂ) = 0 := by
      ext w
      simp [PaleyWiener.schwarzReflect_apply]
    rw [h0, zeroMult_zero, zeroMult_zero]
  · have hS_diff : Differentiable ℂ (PaleyWiener.schwarzReflect F) :=
      PaleyWiener.differentiable_schwarzReflect hF
    have hS_ne : PaleyWiener.schwarzReflect F ≠ 0 := by
      intro h0
      apply hFne
      rw [← PaleyWiener.schwarzReflect_schwarzReflect F, h0]
      ext w
      simp [PaleyWiener.schwarzReflect_apply]
    set n : ℕ := zeroMult F (star z)
    refine (zeroMult_eq_iff_iteratedDeriv hS_diff hS_ne).mpr ?_
    obtain ⟨hk, hn⟩ := (zeroMult_eq_iff_iteratedDeriv hF hFne (z := star z)).mp rfl
    refine ⟨fun k hk_lt ↦ ?_, ?_⟩
    · rw [iteratedDeriv_schwarzReflect hF k z, hk k hk_lt, star_zero]
    · rw [iteratedDeriv_schwarzReflect hF n z]
      exact star_ne_zero.mpr hn

/-- Bridge between `MeromorphicOn.divisor` on `Set.univ` and `zeroMult` for entire functions. -/
theorem divisor_univ_eq_zeroMult {F : ℂ → ℂ} (hF : Differentiable ℂ F) (z : ℂ) :
    MeromorphicOn.divisor F Set.univ z = (zeroMult F z : ℤ) := by
  have hA := Complex.analyticOnNhd_univ_iff_differentiable.mpr hF
  rw [hA.meromorphicOn.divisor_eq_analyticOrderNatAt (hA z trivial) (Set.mem_univ z),
    zeroMult_def]

/-- Positive witness for `zeroMult`: `z ↦ z ^ 2` has zero multiplicity `2` at `0`. -/
theorem zeroMult_sq_zero : zeroMult (fun z : ℂ ↦ z ^ 2) 0 = 2 := by
  have hfn : (fun z : ℂ ↦ z ^ 2) = (· - (0 : ℂ)) ^ 2 := funext fun z ↦ by simp
  rw [zeroMult_def, analyticOrderNatAt, hfn, analyticOrderAt_centeredMonomial]
  rfl

/-- Negative witness for `zeroMult`: `Complex.exp` has zero multiplicity `0` everywhere. -/
theorem zeroMult_exp (z : ℂ) : zeroMult Complex.exp z = 0 :=
  zeroMult_eq_zero_of_ne_zero (Complex.exp_ne_zero z)

/-! ### 3. Exponential quotient and periodicity lemmas (`lma:periodicity`) -/

private lemma eq_of_differentiable_of_accPt {F H : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hH : Differentiable ℂ H) {Γ : Set ℝ} {a : ℝ} (ha : AccPt a (𝓟 Γ))
    (hEq : ∀ t ∈ Γ, F (t : ℂ) = H (t : ℂ)) : F = H := by
  have hAF := Complex.analyticOnNhd_univ_iff_differentiable.mpr hF
  have hAH := Complex.analyticOnNhd_univ_iff_differentiable.mpr hH
  refine hAF.eq_of_frequently_eq hAH (z₀ := (a : ℂ)) ?_
  rw [Filter.frequently_iff]
  intro U hU
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp hU
  obtain ⟨y, ⟨hy_ball, hyΓ⟩, hya⟩ :=
    accPt_iff_nhds.mp ha (Metric.ball a r) (Metric.ball_mem_nhds a hr)
  refine ⟨(y : ℂ), hball ⟨?_, ?_⟩, hEq y hyΓ⟩
  · simpa [Metric.mem_ball, Complex.dist_eq, Real.dist_eq, ← Complex.ofReal_sub] using hy_ball
  · exact Complex.ofReal_inj.ne.mpr hya

private lemma accPt_zero_univ : AccPt (0 : ℝ) (𝓟 Set.univ) := by
  rw [accPt_iff_nhds]
  intro U hU
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨r / 2, ⟨hball ?_, trivial⟩, (half_pos hr).ne'⟩
  rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (half_pos hr).le]
  linarith

private lemma eq_zero_of_differentiable_line {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (u : ℝ) (h0 : ∀ t : ℝ, F ((t : ℂ) + Complex.I * (u : ℂ)) = 0) : F = 0 := by
  have hshift : (fun w : ℂ ↦ F (w + Complex.I * (u : ℂ))) = 0 :=
    eq_of_differentiable_of_accPt
      (hF.comp (differentiable_id.add (differentiable_const _)))
      (differentiable_const 0) accPt_zero_univ fun t _ ↦ h0 t
  ext z
  have hz := congrFun hshift (z - Complex.I * (u : ℂ))
  simpa [sub_add_cancel] using hz

/-- Two nonzero entire functions with identical zero multiplicities everywhere differ by an entire
exponential factor `F = H * exp A`. -/
theorem exists_entire_mul_exp_of_zeroMult_eq {F H : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hH : Differentiable ℂ H) (hFne : F ≠ 0) (hHne : H ≠ 0)
    (hmult : ∀ z : ℂ, zeroMult F z = zeroMult H z) :
    ∃ A : ℂ → ℂ, Differentiable ℂ A ∧ ∀ z : ℂ, F z = H z * Complex.exp (A z) := by
  have hAF := Complex.analyticOnNhd_univ_iff_differentiable.mpr hF
  have hAH := Complex.analyticOnNhd_univ_iff_differentiable.mpr hH
  obtain ⟨zF, hzF⟩ := Function.ne_iff.mp hFne
  obtain ⟨zH, hzH⟩ := Function.ne_iff.mp hHne
  have hU : IsSimplyConnected (Set.univ : Set ℂ) :=
    have : ContractibleSpace (Set.univ : Set ℂ) :=
      Convex.contractibleSpace convex_univ Set.univ_nonempty
    SimplyConnectedSpace.ofContractible _
  have hdiv : MeromorphicOn.divisor F Set.univ = MeromorphicOn.divisor H Set.univ := by
    ext z
    rw [divisor_univ_eq_zeroMult hF z, divisor_univ_eq_zeroMult hH z, hmult z]
  obtain ⟨A, hA_diff, hA_eq⟩ := TauCeti.exists_differentiableOn_eqOn_mul_exp_of_divisor_eq
    hU isOpen_univ hAF hAH ⟨zF, trivial, hzF⟩ ⟨zH, trivial, hzH⟩ hdiv
  exact ⟨A, differentiableOn_univ.mp hA_diff, fun z ↦ hA_eq trivial⟩

private lemma schwarzReflect_shift_of_norm_exp_eq_one {A : ℂ → ℂ} (hA : Differentiable ℂ A)
    {u : ℝ} (hu : ∀ t : ℝ, ‖Complex.exp (A ((t : ℂ) + Complex.I * (u : ℂ)))‖ = 1) (w : ℂ) :
    A (w + Complex.I * (u : ℂ)) = -star (A (star w + Complex.I * (u : ℂ))) := by
  let g : ℂ → ℂ := fun s ↦ Complex.I * A (s + Complex.I * (u : ℂ))
  have hg_diff : Differentiable ℂ g :=
    (hA.comp (differentiable_id.add (differentiable_const _))).const_mul Complex.I
  have hrefl : PaleyWiener.schwarzReflect g = g := by
    refine eq_of_differentiable_of_accPt (PaleyWiener.differentiable_schwarzReflect hg_diff)
      hg_diff accPt_zero_univ fun t _ ↦ ?_
    have hre : (A ((t : ℂ) + Complex.I * (u : ℂ))).re = 0 := by
      have h1 := hu t
      rw [Complex.norm_exp, Real.exp_eq_one_iff] at h1
      exact h1
    have him : (g (t : ℂ)).im = 0 := by
      simp [g, Complex.mul_im, hre]
    rw [PaleyWiener.schwarzReflect_apply, Complex.star_def, Complex.conj_ofReal]
    exact Complex.ext (by simp) (by simp [him])
  have hgw := congrFun hrefl w
  rw [PaleyWiener.schwarzReflect_apply] at hgw
  have hI : (-Complex.I) * (Complex.I * A (w + Complex.I * (u : ℂ))) =
      (-Complex.I) * star (Complex.I * A (star w + Complex.I * (u : ℂ))) :=
    congrArg (-Complex.I * ·) hgw.symm
  have hlhs : (-Complex.I) * (Complex.I * A (w + Complex.I * (u : ℂ))) =
      A (w + Complex.I * (u : ℂ)) := by
    calc (-Complex.I) * (Complex.I * A (w + Complex.I * (u : ℂ)))
        = (-(Complex.I * Complex.I)) * A (w + Complex.I * (u : ℂ)) := by ring
      _ = A (w + Complex.I * (u : ℂ)) := by simp
  have hrhs : (-Complex.I) * star (Complex.I * A (star w + Complex.I * (u : ℂ))) =
      -star (A (star w + Complex.I * (u : ℂ))) := by
    rw [star_mul', Complex.star_def, Complex.conj_I]
    calc (-Complex.I) * (-Complex.I * starRingEnd ℂ (A (star w + Complex.I * (u : ℂ))))
        = (Complex.I * Complex.I) * star (A (star w + Complex.I * (u : ℂ))) := by
            rw [Complex.star_def]; ring
      _ = -star (A (star w + Complex.I * (u : ℂ))) := by simp
  rw [← hlhs, ← hrhs]
  exact hI

/-- Periodicity of an entire exponent `A` when `|exp (A z)| = 1` along two horizontal lines
`ℝ + i x` and `ℝ + i y`. -/
theorem periodicity_of_norm_exp_eq_one {A : ℂ → ℂ} (hA : Differentiable ℂ A) (x y : ℝ)
    (hnorm : ∀ t : ℝ, ∀ u ∈ ({x, y} : Set ℝ),
      ‖Complex.exp (A ((t : ℂ) + Complex.I * (u : ℂ)))‖ = 1) :
    ∀ z : ℂ, A (z + 2 * Complex.I * ((x : ℂ) - (y : ℂ))) = A z := by
  have hx : ∀ w : ℂ, A (w + Complex.I * (x : ℂ)) = -star (A (star w + Complex.I * (x : ℂ))) :=
    schwarzReflect_shift_of_norm_exp_eq_one hA fun t ↦ hnorm t x (Or.inl rfl)
  have hy : ∀ w : ℂ, A (w + Complex.I * (y : ℂ)) = -star (A (star w + Complex.I * (y : ℂ))) :=
    schwarzReflect_shift_of_norm_exp_eq_one hA fun t ↦ hnorm t y (Or.inr rfl)
  intro z
  have h1 := hx (z + Complex.I * (x : ℂ) - 2 * Complex.I * (y : ℂ))
  have h1_lhs : z + Complex.I * (x : ℂ) - 2 * Complex.I * (y : ℂ) + Complex.I * (x : ℂ) =
      z + 2 * Complex.I * ((x : ℂ) - (y : ℂ)) := by ring
  have h1_rhs : star (z + Complex.I * (x : ℂ) - 2 * Complex.I * (y : ℂ)) + Complex.I * (x : ℂ) =
      (star z + Complex.I * (y : ℂ)) + Complex.I * (y : ℂ) := by
    simp only [star_sub, star_add, star_mul', Complex.star_def, Complex.conj_ofReal,
      Complex.conj_I, map_ofNat]
    ring
  rw [h1_lhs, h1_rhs] at h1
  have h2 := hy (star z + Complex.I * (y : ℂ))
  have h2_rhs : star (star z + Complex.I * (y : ℂ)) + Complex.I * (y : ℂ) = z := by
    simp only [star_add, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I,
      Complex.conj_conj]
    ring
  rw [h2_rhs] at h2
  rw [h1, h2]
  simp

/-- Set-hypothesis variant of `periodicity_of_norm_exp_eq_one` on `rotatedLines 0 {x, y}`. -/
theorem periodicity_of_norm_exp_eq_one_on {A : ℂ → ℂ} (hA : Differentiable ℂ A) (x y : ℝ)
    (hnorm : ∀ z ∈ rotatedLines 0 ({x, y} : Set ℝ), ‖Complex.exp (A z)‖ = 1) :
    ∀ z : ℂ, A (z + 2 * Complex.I * ((x : ℂ) - (y : ℂ))) = A z := by
  refine periodicity_of_norm_exp_eq_one hA x y fun t u hu ↦ hnorm _ ?_
  exact mem_rotatedLines_iff.mpr ⟨t, u, hu, by simp⟩

private lemma prod_schwarzReflect_eq_of_norm_eq {F H : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hH : Differentiable ℂ H) {Γ : Set ℝ} {a : ℝ} (ha : AccPt a (𝓟 Γ)) (u : ℝ)
    (hnorm : ∀ t ∈ Γ, ‖F ((t : ℂ) + Complex.I * (u : ℂ))‖ = ‖H ((t : ℂ) + Complex.I * (u : ℂ))‖)
    (w : ℂ) :
    F (w + Complex.I * (u : ℂ)) *
        PaleyWiener.schwarzReflect (fun s ↦ F (s + Complex.I * (u : ℂ))) w =
      H (w + Complex.I * (u : ℂ)) *
        PaleyWiener.schwarzReflect (fun s ↦ H (s + Complex.I * (u : ℂ))) w := by
  let Fu : ℂ → ℂ := fun s ↦ F (s + Complex.I * (u : ℂ))
  let Hu : ℂ → ℂ := fun s ↦ H (s + Complex.I * (u : ℂ))
  have hFu_diff : Differentiable ℂ Fu := hF.comp (differentiable_id.add (differentiable_const _))
  have hHu_diff : Differentiable ℂ Hu := hH.comp (differentiable_id.add (differentiable_const _))
  have heq : (fun s ↦ Fu s * PaleyWiener.schwarzReflect Fu s) =
      (fun s ↦ Hu s * PaleyWiener.schwarzReflect Hu s) := by
    refine eq_of_differentiable_of_accPt
      (hFu_diff.mul (PaleyWiener.differentiable_schwarzReflect hFu_diff))
      (hHu_diff.mul (PaleyWiener.differentiable_schwarzReflect hHu_diff)) ha fun t ht ↦ ?_
    rw [PaleyWiener.schwarzReflect_apply, PaleyWiener.schwarzReflect_apply, Complex.star_def,
      Complex.conj_ofReal, Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq, hnorm t ht]
  exact congrFun heq w

private lemma shift_ne_zero {F : ℂ → ℂ} (hFne : F ≠ 0) (c : ℂ) :
    (fun s : ℂ ↦ F (s + c)) ≠ 0 := by
  intro h0
  apply hFne
  ext z
  simpa [sub_add_cancel] using congrFun h0 (z - c)

private lemma schwarzReflect_ne_zero {F : ℂ → ℂ} (hFne : F ≠ 0) :
    PaleyWiener.schwarzReflect F ≠ 0 := by
  intro h0
  apply hFne
  rw [← PaleyWiener.schwarzReflect_schwarzReflect F, h0]
  ext z
  simp [PaleyWiener.schwarzReflect_apply]

/-- Periodicity of the zero-multiplicity difference `zeroMult F - zeroMult H` when `|F| = |H|`
along two horizontal lines `ℝ + i x` and `ℝ + i y`. -/
theorem zeroMult_sub_periodic_of_norm_eq {F H : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hH : Differentiable ℂ H) (hFne : F ≠ 0) (hHne : H ≠ 0) (x y : ℝ)
    (hnorm : ∀ t : ℝ, ∀ u ∈ ({x, y} : Set ℝ),
      ‖F ((t : ℂ) + Complex.I * (u : ℂ))‖ = ‖H ((t : ℂ) + Complex.I * (u : ℂ))‖) :
    ∀ z : ℂ,
      (zeroMult F (z + 2 * Complex.I * ((x : ℂ) - (y : ℂ))) : ℤ) -
          (zeroMult H (z + 2 * Complex.I * ((x : ℂ) - (y : ℂ))) : ℤ) =
        (zeroMult F z : ℤ) - (zeroMult H z : ℤ) := by
  have hrefl : ∀ u ∈ ({x, y} : Set ℝ), ∀ z : ℂ,
      (zeroMult F (star z + 2 * Complex.I * (u : ℂ)) : ℤ) -
          (zeroMult H (star z + 2 * Complex.I * (u : ℂ)) : ℤ) =
        -((zeroMult F z : ℤ) - (zeroMult H z : ℤ)) := by
    intro u hu z
    let Fu : ℂ → ℂ := fun s ↦ F (s + Complex.I * (u : ℂ))
    let Hu : ℂ → ℂ := fun s ↦ H (s + Complex.I * (u : ℂ))
    have hFu_diff : Differentiable ℂ Fu := hF.comp (differentiable_id.add (differentiable_const _))
    have hHu_diff : Differentiable ℂ Hu := hH.comp (differentiable_id.add (differentiable_const _))
    have hFu_ne : Fu ≠ 0 := shift_ne_zero hFne _
    have hHu_ne : Hu ≠ 0 := shift_ne_zero hHne _
    have hprod_eq := congrArg (fun G ↦ zeroMult G (z - Complex.I * (u : ℂ)))
      (funext fun w ↦ prod_schwarzReflect_eq_of_norm_eq hF hH accPt_zero_univ u
        (fun t _ ↦ hnorm t u hu) w)
    change zeroMult (Fu * PaleyWiener.schwarzReflect Fu) (z - Complex.I * (u : ℂ)) =
        zeroMult (Hu * PaleyWiener.schwarzReflect Hu) (z - Complex.I * (u : ℂ)) at hprod_eq
    rw [zeroMult_mul hFu_diff (PaleyWiener.differentiable_schwarzReflect hFu_diff) hFu_ne
        (schwarzReflect_ne_zero hFu_ne),
      zeroMult_mul hHu_diff (PaleyWiener.differentiable_schwarzReflect hHu_diff) hHu_ne
        (schwarzReflect_ne_zero hHu_ne),
      zeroMult_schwarzReflect hFu_diff, zeroMult_schwarzReflect hHu_diff] at hprod_eq
    have hF1 : zeroMult Fu (z - Complex.I * (u : ℂ)) = zeroMult F z := by
      simpa [Fu, sub_add_cancel] using zeroMult_comp_add (F := F) (Complex.I * (u : ℂ))
        (z - Complex.I * (u : ℂ))
    have hH1 : zeroMult Hu (z - Complex.I * (u : ℂ)) = zeroMult H z := by
      simpa [Hu, sub_add_cancel] using zeroMult_comp_add (F := H) (Complex.I * (u : ℂ))
        (z - Complex.I * (u : ℂ))
    have harg : star (z - Complex.I * (u : ℂ)) + Complex.I * (u : ℂ) =
        star z + 2 * Complex.I * (u : ℂ) := by
      simp only [star_sub, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
      ring
    have hF2 : zeroMult Fu (star (z - Complex.I * (u : ℂ))) =
        zeroMult F (star z + 2 * Complex.I * (u : ℂ)) := by
      rw [zeroMult_comp_add (F := F) (Complex.I * (u : ℂ)) (star (z - Complex.I * (u : ℂ))), harg]
    have hH2 : zeroMult Hu (star (z - Complex.I * (u : ℂ))) =
        zeroMult H (star z + 2 * Complex.I * (u : ℂ)) := by
      rw [zeroMult_comp_add (F := H) (Complex.I * (u : ℂ)) (star (z - Complex.I * (u : ℂ))), harg]
    rw [hF1, hF2, hH1, hH2] at hprod_eq
    omega
  intro z
  have hy := hrefl y (Or.inr rfl) z
  have hx := hrefl x (Or.inl rfl) (star z + 2 * Complex.I * (y : ℂ))
  have harg : star (star z + 2 * Complex.I * (y : ℂ)) + 2 * Complex.I * (x : ℂ) =
      z + 2 * Complex.I * ((x : ℂ) - (y : ℂ)) := by
    simp only [star_add, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I,
      Complex.conj_conj, map_ofNat]
    ring
  rw [harg] at hx
  linarith

/-- Set-hypothesis variant of `zeroMult_sub_periodic_of_norm_eq` on `rotatedLines 0 {x, y}`. -/
theorem zeroMult_sub_periodic_of_norm_eq_on {F H : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hH : Differentiable ℂ H) (hFne : F ≠ 0) (hHne : H ≠ 0) (x y : ℝ)
    (hnorm : ∀ z ∈ rotatedLines 0 ({x, y} : Set ℝ), ‖F z‖ = ‖H z‖) :
    ∀ z : ℂ,
      (zeroMult F (z + 2 * Complex.I * ((x : ℂ) - (y : ℂ))) : ℤ) -
          (zeroMult H (z + 2 * Complex.I * ((x : ℂ) - (y : ℂ))) : ℤ) =
        (zeroMult F z : ℤ) - (zeroMult H z : ℤ) := by
  refine zeroMult_sub_periodic_of_norm_eq hF hH hFne hHne x y fun t u hu ↦ hnorm _ ?_
  exact mem_rotatedLines_iff.mpr ⟨t, u, hu, by simp⟩

/-! ### 4. Necessity, sufficiency, and Main Theorem (`thm:main`) -/

/-- If `Λ` is contained in an arithmetic progression and `ℱ` is closed under addition and scalar
multiplication and contains `expSystem ({0}ᶜ)`, then `rotatedLines θ Λ` is not a phase retrieval
uniqueness set for `ℱ`. -/
theorem not_isPhaseRetrievalSet_rotatedLines_of_isInArithProg {ℱ : Set (ℂ → ℂ)}
    (hadd : ∀ F ∈ ℱ, ∀ H ∈ ℱ, F + H ∈ ℱ) (hsmul : ∀ c : ℂ, ∀ F ∈ ℱ, c • F ∈ ℱ)
    (hexp : expSystem ({(0 : ℂ)}ᶜ) ⊆ ℱ) (θ : ℝ) {Λ : Set ℝ} (hΛ : IsInArithProg Λ) :
    ¬ IsPhaseRetrievalSet ℱ (rotatedLines θ Λ) := by
  obtain ⟨a, ha, b, hab⟩ := isInArithProg_iff_exists_pos.mp hΛ
  let ξ : ℂ := (Real.pi : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)) / (a : ℂ)
  have hξ_ne : ξ ≠ 0 := by
    refine div_ne_zero (mul_ne_zero ?_ (Complex.exp_ne_zero _)) ?_
    · exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    · exact Complex.ofReal_ne_zero.mpr ha.ne'
  have hneg_ξ_ne : -ξ ≠ 0 := neg_ne_zero.mpr hξ_ne
  let eNeg : ℂ → ℂ := fun z ↦ Complex.exp ((-ξ) * z)
  let ePos : ℂ → ℂ := fun z ↦ Complex.exp (ξ * z)
  have heNeg_mem : eNeg ∈ ℱ := hexp (mem_expSystem_iff.mpr ⟨-ξ, hneg_ξ_ne, rfl⟩)
  have hePos_mem : ePos ∈ ℱ := hexp (mem_expSystem_iff.mpr ⟨ξ, hξ_ne, rfl⟩)
  let α : ℂ := Complex.exp (Complex.I * (((Real.pi * b / a : ℝ) : ℂ)))
  let β : ℂ := Complex.exp (-Complex.I * (((Real.pi * b / a : ℝ) : ℂ)))
  let F : ℂ → ℂ := α • eNeg + (Complex.I * β) • ePos
  let H : ℂ → ℂ := α • eNeg + ((-Complex.I) * β) • ePos
  have hF_mem : F ∈ ℱ := hadd _ (hsmul α eNeg heNeg_mem) _ (hsmul (Complex.I * β) ePos hePos_mem)
  have hH_mem : H ∈ ℱ :=
    hadd _ (hsmul α eNeg heNeg_mem) _ (hsmul ((-Complex.I) * β) ePos hePos_mem)
  intro hPR
  have hnorm : ∀ z ∈ rotatedLines θ Λ, ‖F z‖ = ‖H z‖ := by
    intro z hz
    rw [mem_rotatedLines_iff] at hz
    obtain ⟨x, y, hy, rfl⟩ := hz
    obtain ⟨n, rfl⟩ := hab y hy
    have hξz : ξ * (Complex.exp (Complex.I * (θ : ℂ)) *
          ((x : ℂ) + Complex.I * ((a * (n : ℝ) + b : ℝ) : ℂ))) =
        ((Real.pi * x / a : ℝ) : ℂ) + Complex.I * ((Real.pi * b / a : ℝ) : ℂ) +
          Complex.I * ((n : ℂ) * (Real.pi : ℂ)) := by
      have hexp_mul :
          Complex.exp (-Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * (θ : ℂ)) = 1 := by
        rw [← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero]
      have ha_c : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
      calc ξ * (Complex.exp (Complex.I * (θ : ℂ)) *
            ((x : ℂ) + Complex.I * ((a * (n : ℝ) + b : ℝ) : ℂ)))
          = ((Real.pi : ℂ) / (a : ℂ)) *
              (Complex.exp (-Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * (θ : ℂ))) *
              ((x : ℂ) + Complex.I * ((a * (n : ℝ) + b : ℝ) : ℂ)) := by dsimp [ξ]; ring
        _ = ((Real.pi : ℂ) / (a : ℂ)) * ((x : ℂ) + Complex.I * ((a * (n : ℝ) + b : ℝ) : ℂ)) := by
              rw [hexp_mul, mul_one]
        _ = ((Real.pi * x / a : ℝ) : ℂ) + Complex.I * ((Real.pi * b / a : ℝ) : ℂ) +
              Complex.I * ((n : ℂ) * (Real.pi : ℂ)) := by
              push_cast
              field_simp [ha_c]
              ring
    have hcos_real : Complex.exp (Complex.I * ((n : ℂ) * (Real.pi : ℂ))) =
        ((Real.cos ((n : ℝ) * Real.pi) : ℝ) : ℂ) := by
      have harg : Complex.I * ((n : ℂ) * (Real.pi : ℂ)) =
          (((n : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      have hsin : Real.sin ((n : ℝ) * Real.pi) = 0 := Real.sin_int_mul_pi n
      simp [hsin]
    have hcos_neg_real : Complex.exp (-(Complex.I * ((n : ℂ) * (Real.pi : ℂ)))) =
        ((Real.cos ((n : ℝ) * Real.pi) : ℝ) : ℂ) := by
      have harg : -(Complex.I * ((n : ℂ) * (Real.pi : ℂ))) =
          (((-(n : ℝ) * Real.pi) : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      have hsin : Real.sin (-(n : ℝ) * Real.pi) = 0 := by
        rw [neg_mul, Real.sin_neg, Real.sin_int_mul_pi, neg_zero]
      rw [hsin]
      simp [neg_mul]
    have hterm1 : α * eNeg (Complex.exp (Complex.I * (θ : ℂ)) *
          ((x : ℂ) + Complex.I * ((a * (n : ℝ) + b : ℝ) : ℂ))) =
        ((Real.exp (-(Real.pi * x / a)) * Real.cos ((n : ℝ) * Real.pi) : ℝ) : ℂ) := by
      dsimp only [α, eNeg]
      rw [← Complex.exp_add, neg_mul, hξz]
      have hexp_eq : Complex.I * ((Real.pi * b / a : ℝ) : ℂ) +
          -(((Real.pi * x / a : ℝ) : ℂ) + Complex.I * ((Real.pi * b / a : ℝ) : ℂ) +
            Complex.I * ((n : ℂ) * (Real.pi : ℂ))) =
          ((-(Real.pi * x / a) : ℝ) : ℂ) + -(Complex.I * ((n : ℂ) * (Real.pi : ℂ))) := by
        push_cast
        ring
      rw [hexp_eq, Complex.exp_add, ← Complex.ofReal_exp, hcos_neg_real, Complex.ofReal_mul]
    have hterm2 : β * ePos (Complex.exp (Complex.I * (θ : ℂ)) *
          ((x : ℂ) + Complex.I * ((a * (n : ℝ) + b : ℝ) : ℂ))) =
        ((Real.exp (Real.pi * x / a) * Real.cos ((n : ℝ) * Real.pi) : ℝ) : ℂ) := by
      dsimp only [β, ePos]
      rw [← Complex.exp_add, hξz]
      have hexp_eq : -Complex.I * ((Real.pi * b / a : ℝ) : ℂ) +
          (((Real.pi * x / a : ℝ) : ℂ) + Complex.I * ((Real.pi * b / a : ℝ) : ℂ) +
            Complex.I * ((n : ℂ) * (Real.pi : ℂ))) =
          ((Real.pi * x / a : ℝ) : ℂ) + Complex.I * ((n : ℂ) * (Real.pi : ℂ)) := by
        ring
      rw [hexp_eq, Complex.exp_add, ← Complex.ofReal_exp, hcos_real, Complex.ofReal_mul]
    have hconj : H (Complex.exp (Complex.I * (θ : ℂ)) *
          ((x : ℂ) + Complex.I * ((a * (n : ℝ) + b : ℝ) : ℂ))) =
        star (F (Complex.exp (Complex.I * (θ : ℂ)) *
          ((x : ℂ) + Complex.I * ((a * (n : ℝ) + b : ℝ) : ℂ)))) := by
      let r₁ : ℝ := Real.exp (-(Real.pi * x / a)) * Real.cos ((n : ℝ) * Real.pi)
      let r₂ : ℝ := Real.exp (Real.pi * x / a) * Real.cos ((n : ℝ) * Real.pi)
      calc H (Complex.exp (Complex.I * (θ : ℂ)) *
              ((x : ℂ) + Complex.I * ((a * (n : ℝ) + b : ℝ) : ℂ)))
          = (r₁ : ℂ) + (-Complex.I) * (r₂ : ℂ) := by
            simp only [H, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]
            rw [hterm1, hterm2]
        _ = star ((r₁ : ℂ) + Complex.I * (r₂ : ℂ)) := by
            simp [star_add, star_mul']
        _ = star (F (Complex.exp (Complex.I * (θ : ℂ)) *
              ((x : ℂ) + Complex.I * ((a * (n : ℝ) + b : ℝ) : ℂ)))) := by
            simp only [F, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]
            rw [hterm1, hterm2]
    rw [hconj, norm_star]
  have hpe := (isPhaseRetrievalSet_iff.mp hPR) F hF_mem H hH_mem hnorm
  obtain ⟨τ, -, hτ⟩ := phaseEquiv_iff_exists_unit.mp hpe
  have hlin : (α - τ * α) • eNeg + (Complex.I * β + τ * Complex.I * β) • ePos = 0 := by
    ext z
    have hz := hτ z
    simp only [F, H, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hz
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
    linear_combination hz
  let l : ℂ →₀ ℂ :=
    Finsupp.single (-ξ) (α - τ * α) + Finsupp.single ξ (Complex.I * β + τ * Complex.I * β)
  have hcomb : Finsupp.linearCombination ℂ (fun ζ : ℂ ↦ fun z : ℂ ↦ Complex.exp (ζ * z)) l = 0 := by
    simp only [l, map_add, Finsupp.linearCombination_single]
    exact hlin
  have hl0 : l = 0 := linearIndependent_iff.mp linearIndependent_exp_mul l hcomb
  have hne_neg : -ξ ≠ ξ := by
    intro heq
    have h2 : (2 : ℂ) * ξ = 0 := by linear_combination -heq
    exact hξ_ne ((mul_eq_zero.mp h2).resolve_left two_ne_zero)
  have hc1 : α - τ * α = 0 := by
    have := DFunLike.congr_fun hl0 (-ξ)
    simpa [l, hne_neg] using this
  have hc2 : Complex.I * β + τ * Complex.I * β = 0 := by
    have := DFunLike.congr_fun hl0 ξ
    simpa [l, hne_neg.symm] using this
  have hτ1 : τ = 1 := by
    have hfac : (1 - τ) * α = 0 := by linear_combination hc1
    have h1 : 1 - τ = 0 := (mul_eq_zero.mp hfac).resolve_right (Complex.exp_ne_zero _)
    exact (sub_eq_zero.mp h1).symm
  have hτ_neg1 : τ = -1 := by
    have hfac : (1 + τ) * (Complex.I * β) = 0 := by linear_combination hc2
    have h1 : 1 + τ = 0 :=
      (mul_eq_zero.mp hfac).resolve_right (mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _))
    exact eq_neg_of_add_eq_zero_right h1
  rw [hτ1] at hτ_neg1
  norm_num at hτ_neg1

private lemma add_int_mul_eq_of_periodic {α : Type*} {φ : ℂ → α} {p : ℂ}
    (hp : ∀ z : ℂ, φ (z + p) = φ z) (z : ℂ) (k : ℤ) :
    φ (z + (k : ℂ) * p) = φ z := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have heq : z + (((k + 1 : ℤ) : ℂ)) * p = (z + ((k : ℤ) : ℂ) * p) + p := by
      simp only [Int.cast_add, Int.cast_one]
      ring
    rw [heq, hp, ih]
  | pred k ih =>
    have heq : z + (((-(k : ℤ) - 1 : ℤ) : ℂ)) * p = (z + ((-(k : ℤ) : ℤ) : ℂ) * p) - p := by
      simp only [Int.cast_sub, Int.cast_neg, Int.cast_natCast, Int.cast_one]
      ring
    rw [heq]
    calc φ ((z + ((-(k : ℤ) : ℤ) : ℂ) * p) - p)
        = φ (((z + ((-(k : ℤ) : ℤ) : ℂ) * p) - p) + p) := (hp _).symm
      _ = φ (z + ((-(k : ℤ) : ℤ) : ℂ) * p) := by simp
      _ = φ z := ih

private lemma exists_accPt_S_and_decomp {Λ : Set ℝ} (hΛ : ¬ IsInArithProg Λ)
    {u₀ d' : ℝ} (hd'_ne : d' ≠ 0) (x₀ : ℝ) :
    let D : Set ℝ := (fun u ↦ u₀ - u) '' Λ
    let S : Set ℝ := ⋃ d ∈ D, Set.range fun n : ℤ ↦ fracMod (x₀ + (2 * d) * n) (2 * d')
    (∃ a : ℝ, AccPt a (𝓟 S)) ∧
      ∀ s ∈ S, ∃ d ∈ D, ∃ n m : ℤ, s = x₀ + n * (2 * d) + m * (2 * d') := by
  intro D S
  have h2d'_ne : 2 * d' ≠ 0 := mul_ne_zero two_ne_zero hd'_ne
  have hS_inf : S.Infinite := by
    intro hS_fin
    have hS_eq : S = ⋃ e ∈ (2 * ·) '' D, Set.range fun n : ℤ ↦ fracMod (x₀ + e * n) (2 * d') := by
      simp [S]
    rw [hS_eq] at hS_fin
    obtain ⟨a, ha⟩ := lemma_lattice h2d'_ne hS_fin
    apply hΛ
    rw [isInArithProg_iff]
    refine ⟨-a / 2, u₀, fun u hu ↦ ?_⟩
    have hmem : 2 * (u₀ - u) ∈ (2 * ·) '' D := ⟨u₀ - u, ⟨u, hu, rfl⟩, rfl⟩
    obtain ⟨k, hk⟩ := ha _ hmem
    refine ⟨k, ?_⟩
    linarith
  have hS_sub : S ⊆ Set.Icc 0 (2 * |d'|) := by
    intro s hs
    simp only [S, mem_iUnion, mem_range, exists_prop] at hs
    obtain ⟨d, _, n, rfl⟩ := hs
    refine ⟨fracMod_nonneg _ _, ?_⟩
    have hlt := fracMod_lt_abs (x := x₀ + (2 * d) * n) h2d'_ne
    have habs : |2 * d'| = 2 * |d'| := by rw [abs_mul, abs_of_pos two_pos]
    exact (hlt.le).trans_eq habs
  have hacc : ∃ a : ℝ, AccPt a (𝓟 S) := by
    obtain ⟨a, -, ha⟩ := hS_inf.exists_accPt_of_subset_isCompact isCompact_Icc hS_sub
    exact ⟨a, ha⟩
  refine ⟨hacc, fun s hs ↦ ?_⟩
  simp only [S, mem_iUnion, mem_range, exists_prop] at hs
  obtain ⟨d, hd, n, rfl⟩ := hs
  obtain ⟨k, hk⟩ := exists_int_fracMod_eq (x := x₀ + (2 * d) * n) h2d'_ne
  rcases le_total 0 d' with hd'0 | hd'0
  · refine ⟨d, hd, n, -k, ?_⟩
    have habs : |2 * d'| = 2 * d' := abs_of_nonneg (by positivity)
    rw [hk, habs]
    push_cast
    ring
  · refine ⟨d, hd, n, k, ?_⟩
    have habs : |2 * d'| = -(2 * d') := abs_of_nonpos (by linarith)
    rw [hk, habs]
    ring

private lemma false_of_zeroMult_lt {F H : ℂ → ℂ} (hF : Differentiable ℂ F) (hH : Differentiable ℂ H)
    (hFne : F ≠ 0) (hHne : H ≠ 0) {Λ : Set ℝ} (hΛ : ¬ IsInArithProg Λ)
    (hnorm : ∀ t : ℝ, ∀ u ∈ Λ,
      ‖F ((t : ℂ) + Complex.I * (u : ℂ))‖ = ‖H ((t : ℂ) + Complex.I * (u : ℂ))‖)
    {u₀ u₁ : ℝ} (hu₀ : u₀ ∈ Λ) (hu₁ : u₁ ∈ Λ) (h01 : u₀ ≠ u₁) {z₀ : ℂ}
    (hlt : zeroMult H z₀ < zeroMult F z₀) : False := by
  let d' : ℝ := u₀ - u₁
  have hd'_ne : d' ≠ 0 := sub_ne_zero.mpr h01
  let D : Set ℝ := (fun u ↦ u₀ - u) '' Λ
  let S : Set ℝ := ⋃ d ∈ D, Set.range fun n : ℤ ↦ fracMod (z₀.im + (2 * d) * n) (2 * d')
  obtain ⟨⟨a, ha⟩, hdecomp⟩ := exists_accPt_S_and_decomp hΛ hd'_ne z₀.im
  have hper_D : ∀ d ∈ D, ∀ z : ℂ,
      (zeroMult F (z + 2 * Complex.I * (d : ℂ)) : ℤ) -
          (zeroMult H (z + 2 * Complex.I * (d : ℂ)) : ℤ) =
        (zeroMult F z : ℤ) - (zeroMult H z : ℤ) := by
    rintro d ⟨u, hu, rfl⟩ z
    simpa [Complex.ofReal_sub] using zeroMult_sub_periodic_of_norm_eq hF hH hFne hHne u₀ u
      (fun t v hv ↦ by
        rcases hv with hv0 | hvu
        · rw [hv0]
          exact hnorm t u₀ hu₀
        · rw [hvu]
          exact hnorm t u hu) z
  have hd'_mem : d' ∈ D := ⟨u₁, hu₁, rfl⟩
  have hvanish : ∀ s ∈ S, F ((z₀.re : ℂ) + Complex.I * (s : ℂ)) = 0 := by
    intro s hs
    obtain ⟨d, hd, n, m, rfl⟩ := hdecomp s hs
    have hshift1 := add_int_mul_eq_of_periodic
      (φ := fun z : ℂ ↦ (zeroMult F z : ℤ) - (zeroMult H z : ℤ)) (hper_D d hd) z₀ n
    have hshift2 := add_int_mul_eq_of_periodic
      (φ := fun z : ℂ ↦ (zeroMult F z : ℤ) - (zeroMult H z : ℤ)) (hper_D d' hd'_mem)
      (z₀ + (n : ℂ) * (2 * Complex.I * (d : ℂ))) m
    have harg : (z₀.re : ℂ) +
          Complex.I * ((z₀.im + (n : ℝ) * (2 * d) + (m : ℝ) * (2 * d') : ℝ) : ℂ) =
        z₀ + (n : ℂ) * (2 * Complex.I * (d : ℂ)) + (m : ℂ) * (2 * Complex.I * (d' : ℂ)) := by
      have hz₀ : (z₀.re : ℂ) + Complex.I * (z₀.im : ℂ) = z₀ := by
        rw [mul_comm Complex.I (z₀.im : ℂ), Complex.re_add_im]
      push_cast
      linear_combination hz₀
    have hdiff : 0 < (zeroMult F ((z₀.re : ℂ) + Complex.I *
          ((z₀.im + (n : ℝ) * (2 * d) + (m : ℝ) * (2 * d') : ℝ) : ℂ)) : ℤ) -
        (zeroMult H ((z₀.re : ℂ) + Complex.I *
          ((z₀.im + (n : ℝ) * (2 * d) + (m : ℝ) * (2 * d') : ℝ) : ℂ)) : ℤ) := by
      rw [harg, hshift2, hshift1]
      omega
    have hpos : zeroMult F ((z₀.re : ℂ) + Complex.I *
          ((z₀.im + (n : ℝ) * (2 * d) + (m : ℝ) * (2 * d') : ℝ) : ℂ)) ≠ 0 := by
      omega
    exact apply_eq_zero_of_zeroMult_ne_zero hpos
  have hline : (fun w : ℂ ↦ F ((z₀.re : ℂ) + Complex.I * w)) = 0 :=
    eq_of_differentiable_of_accPt
      (hF.comp (differentiable_const _ |>.add (differentiable_id.const_mul Complex.I)))
      (differentiable_const 0) ha hvanish
  apply hFne
  ext z
  have hz := congrFun hline (-Complex.I * (z - (z₀.re : ℂ)))
  have harg : (z₀.re : ℂ) + Complex.I * (-Complex.I * (z - (z₀.re : ℂ))) = z := by
    calc (z₀.re : ℂ) + Complex.I * (-Complex.I * (z - (z₀.re : ℂ)))
        = (z₀.re : ℂ) + (-(Complex.I * Complex.I)) * (z - (z₀.re : ℂ)) := by ring
      _ = z := by simp
  rw [harg] at hz
  exact hz

private lemma phaseEquiv_of_norm_eq_lines_zero {F H : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hH : Differentiable ℂ H) {Λ : Set ℝ} (hΛ : ¬ IsInArithProg Λ)
    (hnorm : ∀ t : ℝ, ∀ u ∈ Λ,
      ‖F ((t : ℂ) + Complex.I * (u : ℂ))‖ = ‖H ((t : ℂ) + Complex.I * (u : ℂ))‖) :
    Gabor.PhaseEquiv F H := by
  obtain ⟨u₀, hu₀, u₁, hu₁, _, _, h01, _, _⟩ := exists_three_distinct_of_not_isInArithProg hΛ
  by_cases hF0 : F = 0
  · have hH0 : H = 0 := eq_zero_of_differentiable_line hH u₀ fun t ↦ by
      have hn := hnorm t u₀ hu₀
      rw [hF0, Pi.zero_apply, norm_zero, eq_comm, norm_eq_zero] at hn
      exact hn
    rw [hF0, hH0]
    exact Gabor.phaseEquiv_refl 0
  by_cases hH0 : H = 0
  · have hF0' : F = 0 := eq_zero_of_differentiable_line hF u₀ fun t ↦ by
      have hn := hnorm t u₀ hu₀
      rw [hH0, Pi.zero_apply, norm_zero, norm_eq_zero] at hn
      exact hn
    rw [hF0', hH0]
    exact Gabor.phaseEquiv_refl 0
  have hmult_eq : ∀ z : ℂ, zeroMult F z = zeroMult H z := by
    intro z₀
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact false_of_zeroMult_lt hH hF hH0 hF0 hΛ (fun t u hu ↦ (hnorm t u hu).symm)
        hu₀ hu₁ h01 hlt
    · exact false_of_zeroMult_lt hF hH hF0 hH0 hΛ hnorm hu₀ hu₁ h01 hgt
  obtain ⟨A, hA_diff, hF_eq⟩ := exists_entire_mul_exp_of_zeroMult_eq hF hH hF0 hH0 hmult_eq
  have hA_norm : ∀ t : ℝ, ∀ u ∈ Λ,
      ‖Complex.exp (A ((t : ℂ) + Complex.I * (u : ℂ)))‖ = 1 := by
    intro t u hu
    let U : Set ℝ := {s : ℝ | H ((s : ℂ) + Complex.I * (u : ℂ)) ≠ 0}
    have ht_mem : t ∈ closure U := by
      rw [mem_closure_iff_nhds]
      intro V hV
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hV
      by_contra hno
      have hvan : ∀ s ∈ Metric.ball t r, H ((s : ℂ) + Complex.I * (u : ℂ)) = 0 := by
        intro s hs
        by_contra hne
        exact hno ⟨s, hball hs, hne⟩
      have hacc_ball : AccPt t (𝓟 (Metric.ball t r)) := by
        rw [accPt_iff_nhds]
        intro W hW
        obtain ⟨δ, hδ, hWball⟩ := Metric.mem_nhds_iff.mp hW
        let s : ℝ := t + min (r / 2) (δ / 2)
        have hs_pos : 0 < min (r / 2) (δ / 2) := lt_min (half_pos hr) (half_pos hδ)
        refine ⟨s, ⟨hWball ?_, ?_⟩, ?_⟩
        · rw [Metric.mem_ball, Real.dist_eq]
          dsimp only [s]
          rw [add_sub_cancel_left, abs_of_pos hs_pos]
          exact (min_le_right _ _).trans_lt (half_lt_self hδ)
        · rw [Metric.mem_ball, Real.dist_eq]
          dsimp only [s]
          rw [add_sub_cancel_left, abs_of_pos hs_pos]
          exact (min_le_left _ _).trans_lt (half_lt_self hr)
        · dsimp only [s]
          linarith
      have hHu0 : (fun w : ℂ ↦ H (w + Complex.I * (u : ℂ))) = 0 :=
        eq_of_differentiable_of_accPt
          (hH.comp (differentiable_id.add (differentiable_const _)))
          (differentiable_const 0) hacc_ball hvan
      exact hH0 (shift_ne_zero hH0 (Complex.I * (u : ℂ)) hHu0 |>.elim)
    have hU_sub : U ⊆ {s : ℝ | ‖Complex.exp (A ((s : ℂ) + Complex.I * (u : ℂ)))‖ = 1} := by
      intro s hs
      have hH_ne : ‖H ((s : ℂ) + Complex.I * (u : ℂ))‖ ≠ 0 := norm_ne_zero_iff.mpr hs
      have hn := hnorm s u hu
      rw [hF_eq, norm_mul] at hn
      exact (mul_right_eq_self₀.mp hn).resolve_right hH_ne
    have hcont : Continuous (fun s : ℝ ↦ ‖Complex.exp (A ((s : ℂ) + Complex.I * (u : ℂ)))‖) :=
      (Complex.continuous_exp.comp
        (hA_diff.continuous.comp (Complex.continuous_ofReal.add continuous_const))).norm
    exact closure_minimal hU_sub (isClosed_eq hcont continuous_const) ht_mem
  let d' : ℝ := u₀ - u₁
  have hd'_ne : d' ≠ 0 := sub_ne_zero.mpr h01
  let D : Set ℝ := (fun u ↦ u₀ - u) '' Λ
  let S : Set ℝ := ⋃ d ∈ D, Set.range fun n : ℤ ↦ fracMod ((2 * d) * n) (2 * d')
  have hS_eq : S = ⋃ d ∈ D, Set.range fun n : ℤ ↦ fracMod (0 + (2 * d) * n) (2 * d') := by
    simp [S]
  obtain ⟨⟨a, ha⟩, hdecomp⟩ := exists_accPt_S_and_decomp hΛ hd'_ne 0
  rw [← hS_eq] at ha hdecomp
  have hper_D : ∀ d ∈ D, ∀ z : ℂ, A (z + 2 * Complex.I * (d : ℂ)) = A z := by
    rintro d ⟨u, hu, rfl⟩ z
    simpa [Complex.ofReal_sub] using periodicity_of_norm_exp_eq_one hA_diff u₀ u
      (fun t v hv ↦ by
        rcases hv with hv0 | hvu
        · rw [hv0]
          exact hA_norm t u₀ hu₀
        · rw [hvu]
          exact hA_norm t u hu) z
  have hd'_mem : d' ∈ D := ⟨u₁, hu₁, rfl⟩
  have hA_S : ∀ s ∈ S, A (Complex.I * (s : ℂ)) = A 0 := by
    intro s hs
    obtain ⟨d, hd, n, m, hs_eq⟩ := hdecomp s hs
    have harg : Complex.I * (s : ℂ) =
        0 + (n : ℂ) * (2 * Complex.I * (d : ℂ)) + (m : ℂ) * (2 * Complex.I * (d' : ℂ)) := by
      rw [hs_eq]
      push_cast
      ring
    rw [harg, add_int_mul_eq_of_periodic (hper_D d' hd'_mem),
      add_int_mul_eq_of_periodic (hper_D d hd)]
  have hA_I : (fun w : ℂ ↦ A (Complex.I * w)) = fun _ ↦ A 0 :=
    eq_of_differentiable_of_accPt (hA_diff.comp (differentiable_id.const_mul Complex.I))
      (differentiable_const (A 0)) ha hA_S
  have hA_const : ∀ z : ℂ, A z = A 0 := fun z ↦ by
    have hz := congrFun hA_I (-Complex.I * z)
    have harg : Complex.I * (-Complex.I * z) = z := by
      calc Complex.I * (-Complex.I * z) = (-(Complex.I * Complex.I)) * z := by ring
        _ = z := by simp
    rw [harg] at hz
    exact hz
  have htau : ‖Complex.exp (A 0)‖ = 1 := by
    have hn0 := hA_norm 0 u₀ hu₀
    rw [hA_const _] at hn0
    exact hn0
  refine phaseEquiv_iff_exists_unit.mpr ⟨Complex.exp (A 0), htau, fun z ↦ ?_⟩
  rw [hF_eq z, hA_const z, mul_comm]

/-- **General sufficiency**: for any family `ℱ` of entire functions, any angle `θ : ℝ`, and any
`Λ : Set ℝ` not contained in an arithmetic progression, `rotatedLines θ Λ` is a phase retrieval
uniqueness set for `ℱ`. -/
theorem isPhaseRetrievalSet_rotatedLines_of_not_isInArithProg {ℱ : Set (ℂ → ℂ)}
    (hℱ : ∀ F ∈ ℱ, Differentiable ℂ F) (θ : ℝ) {Λ : Set ℝ} (hΛ : ¬ IsInArithProg Λ) :
    IsPhaseRetrievalSet ℱ (rotatedLines θ Λ) := by
  rw [isPhaseRetrievalSet_iff]
  intro F hF H hH hnorm
  let rot : ℂ → ℂ := fun z ↦ Complex.exp (Complex.I * (θ : ℂ)) * z
  have hrot_diff : Differentiable ℂ rot := differentiable_id.const_mul _
  have hrot_surj : Function.Surjective rot := fun w ↦
    ⟨Complex.exp (-Complex.I * (θ : ℂ)) * w, by
      dsimp only [rot]
      rw [← mul_assoc, ← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero, one_mul]⟩
  refine (phaseEquiv_comp_of_surjective hrot_surj).mp ?_
  refine phaseEquiv_of_norm_eq_lines_zero ((hℱ F hF).comp hrot_diff) ((hℱ H hH).comp hrot_diff)
    hΛ fun t u hu ↦ ?_
  exact hnorm _ (mem_rotatedLines_iff.mpr ⟨t, u, hu, rfl⟩)

/-- Characterization of phase retrieval uniqueness sets along rotated parallel lines
`rotatedLines θ Λ` in any family `ℱ` of entire functions closed under addition and scalar
multiplication and containing `expSystem ({0}ᶜ)`. -/
theorem isPhaseRetrievalSet_rotatedLines_iff {ℱ : Set (ℂ → ℂ)}
    (hℱ : ∀ F ∈ ℱ, Differentiable ℂ F) (hadd : ∀ F ∈ ℱ, ∀ H ∈ ℱ, F + H ∈ ℱ)
    (hsmul : ∀ c : ℂ, ∀ F ∈ ℱ, c • F ∈ ℱ) (hexp : expSystem ({(0 : ℂ)}ᶜ) ⊆ ℱ)
    (θ : ℝ) (Λ : Set ℝ) :
    IsPhaseRetrievalSet ℱ (rotatedLines θ Λ) ↔ ¬ IsInArithProg Λ :=
  ⟨fun hPR hΛ ↦ not_isPhaseRetrievalSet_rotatedLines_of_isInArithProg hadd hsmul hexp θ hΛ hPR,
   fun hΛ ↦ isPhaseRetrievalSet_rotatedLines_of_not_isInArithProg hℱ θ hΛ⟩

/-- Vector-space (`Submodule ℂ (ℂ → ℂ)`) characterization of phase retrieval uniqueness sets along
rotated parallel lines `rotatedLines θ Λ`. -/
theorem isPhaseRetrievalSet_submodule_rotatedLines_iff {ℱ : Submodule ℂ (ℂ → ℂ)}
    (hℱ : ∀ F ∈ ℱ, Differentiable ℂ F) (hexp : expSystem ({(0 : ℂ)}ᶜ) ⊆ (ℱ : Set (ℂ → ℂ)))
    (θ : ℝ) (Λ : Set ℝ) :
    IsPhaseRetrievalSet (ℱ : Set (ℂ → ℂ)) (rotatedLines θ Λ) ↔ ¬ IsInArithProg Λ :=
  isPhaseRetrievalSet_rotatedLines_iff (ℱ := (ℱ : Set (ℂ → ℂ))) hℱ
    (fun _ hF _ hH ↦ ℱ.add_mem hF hH) (fun c _ hF ↦ ℱ.smul_mem c hF) hexp θ Λ

/-- Characterization of phase retrieval uniqueness sets along rotated parallel lines
`rotatedLines θ Λ` in the space of all entire functions. -/
theorem isPhaseRetrievalSet_entire_rotatedLines_iff (θ : ℝ) (Λ : Set ℝ) :
    IsPhaseRetrievalSet {F : ℂ → ℂ | Differentiable ℂ F} (rotatedLines θ Λ) ↔
      ¬ IsInArithProg Λ := by
  refine isPhaseRetrievalSet_rotatedLines_iff (ℱ := {F : ℂ → ℂ | Differentiable ℂ F})
    (fun _ hF ↦ hF) (fun _ hF _ hH ↦ hF.add hH) (fun c _ hF ↦ hF.const_smul c) ?_ θ Λ
  rintro _ ⟨ξ, -, rfl⟩
  exact Complex.differentiable_exp.comp (differentiable_id.const_mul ξ)

/-- Active positive witness: `{0, 1, √2}` gives a uniqueness set `rotatedLines θ {0, 1, √2}`
for the phase retrieval problem on all entire functions. -/
theorem isPhaseRetrievalSet_entire_rotatedLines_zero_one_sqrt_two (θ : ℝ) :
    IsPhaseRetrievalSet {F : ℂ → ℂ | Differentiable ℂ F}
      (rotatedLines θ ({0, 1, Real.sqrt 2} : Set ℝ)) :=
  (isPhaseRetrievalSet_entire_rotatedLines_iff θ _).mpr not_isInArithProg_zero_one_sqrt_two

/-- Negative witness: `{0, 1, 2}` does not give a uniqueness set `rotatedLines θ {0, 1, 2}`
for the phase retrieval problem on entire functions. -/
theorem not_isPhaseRetrievalSet_entire_rotatedLines_zero_one_two (θ : ℝ) :
    ¬ IsPhaseRetrievalSet {F : ℂ → ℂ | Differentiable ℂ F}
      (rotatedLines θ ({0, 1, 2} : Set ℝ)) :=
  (isPhaseRetrievalSet_entire_rotatedLines_iff θ _).not.mpr (not_not.mpr isInArithProg_zero_one_two)

/-! ### 5. Accumulation-point uniqueness -/

/-- If two entire functions have equal modulus on `rotatedLineSet θ Γ Λ` where `Γ` has an
accumulation point in `ℝ`, then they have equal modulus on all of `rotatedLines θ Λ`. -/
theorem norm_eqOn_rotatedLines_of_accPt {F H : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hH : Differentiable ℂ H) {θ : ℝ} {Γ Λ : Set ℝ} (hΓ : ∃ a : ℝ, AccPt a (𝓟 Γ))
    (hnorm : ∀ z ∈ rotatedLineSet θ Γ Λ, ‖F z‖ = ‖H z‖) :
    ∀ z ∈ rotatedLines θ Λ, ‖F z‖ = ‖H z‖ := by
  obtain ⟨a, ha⟩ := hΓ
  let rot : ℂ → ℂ := fun w ↦ Complex.exp (Complex.I * (θ : ℂ)) * w
  have hrot_diff : Differentiable ℂ rot := differentiable_id.const_mul _
  let F' : ℂ → ℂ := F ∘ rot
  let H' : ℂ → ℂ := H ∘ rot
  have hF'_diff : Differentiable ℂ F' := hF.comp hrot_diff
  have hH'_diff : Differentiable ℂ H' := hH.comp hrot_diff
  intro z hz
  rw [mem_rotatedLines_iff] at hz
  obtain ⟨t, u, hu, rfl⟩ := hz
  have hprod := prod_schwarzReflect_eq_of_norm_eq hF'_diff hH'_diff ha u
    (fun x hx ↦ hnorm _ (mem_rotatedLineSet_iff.mpr ⟨x, hx, u, hu, rfl⟩)) (t : ℂ)
  rw [PaleyWiener.schwarzReflect_apply, PaleyWiener.schwarzReflect_apply, Complex.star_def,
    Complex.conj_ofReal, Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq] at hprod
  have hsq : ‖F' ((t : ℂ) + Complex.I * (u : ℂ))‖ ^ 2 =
      ‖H' ((t : ℂ) + Complex.I * (u : ℂ))‖ ^ 2 := by
    exact_mod_cast hprod
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- If `Γ ⊆ ℝ` has an accumulation point and `Λ ⊆ ℝ` is not contained in an arithmetic progression,
then `rotatedLineSet θ Γ Λ` is a uniqueness set for phase retrieval in any family of entire
functions. -/
theorem isPhaseRetrievalSet_rotatedLineSet_of_accPt {ℱ : Set (ℂ → ℂ)}
    (hℱ : ∀ F ∈ ℱ, Differentiable ℂ F) (θ : ℝ) {Γ Λ : Set ℝ} (hΓ : ∃ a : ℝ, AccPt a (𝓟 Γ))
    (hΛ : ¬ IsInArithProg Λ) :
    IsPhaseRetrievalSet ℱ (rotatedLineSet θ Γ Λ) := by
  rw [isPhaseRetrievalSet_iff]
  intro F hF H hH hnorm
  have hlines := norm_eqOn_rotatedLines_of_accPt (hℱ F hF) (hℱ H hH) hΓ hnorm
  exact (isPhaseRetrievalSet_iff.mp
    (isPhaseRetrievalSet_rotatedLines_of_not_isInArithProg hℱ θ hΛ)) F hF H hH hlines

/-- If `Γ ⊆ ℝ` is infinite and bounded and `Λ ⊆ ℝ` is not contained in an arithmetic progression,
then `rotatedLineSet θ Γ Λ` is a uniqueness set for phase retrieval in any family of entire
functions. -/
theorem isPhaseRetrievalSet_rotatedLineSet_of_infinite_isBounded {ℱ : Set (ℂ → ℂ)}
    (hℱ : ∀ F ∈ ℱ, Differentiable ℂ F) (θ : ℝ) {Γ Λ : Set ℝ} (hΓ_inf : Γ.Infinite)
    (hΓ_bd : Bornology.IsBounded Γ) (hΛ : ¬ IsInArithProg Λ) :
    IsPhaseRetrievalSet ℱ (rotatedLineSet θ Γ Λ) := by
  obtain ⟨a, -, ha⟩ :=
    hΓ_inf.exists_accPt_of_subset_isCompact hΓ_bd.isCompact_closure subset_closure
  exact isPhaseRetrievalSet_rotatedLineSet_of_accPt hℱ θ ⟨a, ha⟩ hΛ

/-- Positive witness for `isPhaseRetrievalSet_rotatedLineSet_of_accPt`: the half-lines
`e^{iθ}((-∞, 0] + i{0, 1, √2})` form a uniqueness set for any family of entire functions. -/
theorem isPhaseRetrievalSet_rotatedLineSet_Iic_zero {ℱ : Set (ℂ → ℂ)}
    (hℱ : ∀ F ∈ ℱ, Differentiable ℂ F) (θ : ℝ) :
    IsPhaseRetrievalSet ℱ
      (rotatedLineSet θ (Set.Iic (0 : ℝ)) ({0, 1, Real.sqrt 2} : Set ℝ)) := by
  have hacc : AccPt (0 : ℝ) (𝓟 (Set.Iic (0 : ℝ))) := by
    rw [accPt_iff_nhds]
    intro U hU
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
    refine ⟨-(r / 2), ⟨hball ?_, ?_⟩, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, norm_neg, Real.norm_of_nonneg (half_pos hr).le]
      linarith
    · change -(r / 2) ≤ 0
      linarith
    · linarith
  exact isPhaseRetrievalSet_rotatedLineSet_of_accPt hℱ θ ⟨0, hacc⟩
    not_isInArithProg_zero_one_sqrt_two

/-- Positive witness for `isPhaseRetrievalSet_rotatedLineSet_of_infinite_isBounded`: the bounded
segments `e^{iθ}([0, 1] + i{0, 1, √2})` form a uniqueness set for any family of entire
functions. -/
theorem isPhaseRetrievalSet_rotatedLineSet_Icc_zero_one {ℱ : Set (ℂ → ℂ)}
    (hℱ : ∀ F ∈ ℱ, Differentiable ℂ F) (θ : ℝ) :
    IsPhaseRetrievalSet ℱ
      (rotatedLineSet θ (Set.Icc (0 : ℝ) 1) ({0, 1, Real.sqrt 2} : Set ℝ)) :=
  isPhaseRetrievalSet_rotatedLineSet_of_infinite_isBounded hℱ θ
    (Set.Icc_infinite zero_lt_one) (Metric.isBounded_Icc (0 : ℝ) 1)
    not_isInArithProg_zero_one_sqrt_two

end Papers.arxiv_2308_05722

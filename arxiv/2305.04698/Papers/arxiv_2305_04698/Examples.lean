module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhishek Roy, Sudhan Majhi, "Direct
   Constructions of Multiple Shift Complementary Sets of Flexible Lengths", arXiv:2305.04698
   (v1), https://arxiv.org/abs/2305.04698. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.ComplementarySeq.Pmepr
public import Papers.arxiv_2305_04698.MultiPrimeMscs
import Mathlib.Tactic.FinCases

/-!
# Worked Examples and IAPR Evaluation

Formalization of the worked examples and instantaneous-to-average power ratio (IAPR) analysis
from Section III (`Construction`) of `arXiv:2305.04698v1` ("Direct Constructions of Multiple Shift
Complementary Sets of Flexible Lengths" by Abhishek Roy and Sudhan Majhi):

1. **Single-prime $(3, 27, 3)$-MSCS construction**: defines the base function
   `Papers.arxiv_2305_04698.eg1BaseFun`, the $\gamma$-indexed phase function
   `Papers.arxiv_2305_04698.eg1PhaseFun`, and the length-$27$ sequence family
   `Papers.arxiv_2305_04698.eg1Seq` for parameters $p = 3, m = 3, s = 2, \lambda = 6,
   \pi = \mathrm{id}, g = 0, g_0 = 5, h = 0$, establishes explicit polynomial evaluation formulas
   (`Papers.arxiv_2305_04698.eg1BaseFun_apply`, `Papers.arxiv_2305_04698.eg1PhaseFun_apply`),
   pairwise distinctness (`Papers.arxiv_2305_04698.injective_eg1Seq`), the $(3, 27, 3)$-MSCS
   property (`Papers.arxiv_2305_04698.eg1Seq_isMscs`), the PMEPR upper bound $\le 9$
   (`Papers.arxiv_2305_04698.pmepr_eg1Seq_le`), and the $\omega_3$-phase-coded form
   `Papers.arxiv_2305_04698.eg1Omega3Seq` via subgroup character reduction and complex
   conjugation (`Papers.arxiv_2305_04698.eg1Omega3Seq_eq_star`,
   `Papers.arxiv_2305_04698.eg1Omega3Seq_isMscs`).
2. **Extended multi-prime $(3, 54, 2)$-MSCS construction and IAPR evaluation**: defines the
   parameters `Papers.arxiv_2305_04698.eg2Perm`, `Papers.arxiv_2305_04698.eg2G`,
   `Papers.arxiv_2305_04698.eg2G0`, `Papers.arxiv_2305_04698.eg2GExt1`,
   `Papers.arxiv_2305_04698.eg2GExt0`, the phase function
   `Papers.arxiv_2305_04698.eg2PhaseFun`, and the length-$54$ sequence family
   `Papers.arxiv_2305_04698.eg2Seq` for $k = 1$, $p_1 = 3, m_1 = 3$, $p_{\mathrm{ext}} = 2$,
   $\lambda = 6$, establishes explicit evaluation formulas
   (`Papers.arxiv_2305_04698.eg2PhaseFun_apply`, `Papers.arxiv_2305_04698.eg2Seq_apply`),
   pairwise distinctness (`Papers.arxiv_2305_04698.injective_eg2Seq`), the $(3, 54, 2)$-MSCS
   property (`Papers.arxiv_2305_04698.eg2Seq_isMscs`), single-sequence and family PMEPR upper
   bounds $\le 6$ (`Papers.arxiv_2305_04698.pmepr_eg2Seq_le`,
   `Papers.arxiv_2305_04698.setPmepr_eg2Seq_le`), and an exact closed-form IAPR evaluation
   $\mathrm{IAPR}(\mathbf{b}^0, f, \Delta f, 1/(6\,\Delta f)) = 8/3$
   (`Papers.arxiv_2305_04698.iapr_eg2Seq_zero_one_sixth`) yielding non-trivial PMEPR lower
   bounds (`Papers.arxiv_2305_04698.eight_thirds_le_pmepr_eg2Seq_zero`,
   `Papers.arxiv_2305_04698.two_lt_setPmepr_eg2Seq`).

## Main declarations

* `Papers.arxiv_2305_04698.eg1BaseFun`, `Papers.arxiv_2305_04698.eg1BaseFun_def`,
  `Papers.arxiv_2305_04698.eg1BaseFun_apply`, `Papers.arxiv_2305_04698.eg1PhaseFun`,
  `Papers.arxiv_2305_04698.eg1PhaseFun_def`, `Papers.arxiv_2305_04698.eg1PhaseFun_apply`,
  `Papers.arxiv_2305_04698.eg1Seq`, `Papers.arxiv_2305_04698.eg1Seq_def`,
  `Papers.arxiv_2305_04698.eg1Seq_apply`, `Papers.arxiv_2305_04698.injective_eg1Seq`,
  `Papers.arxiv_2305_04698.eg1Seq_isMscs`, `Papers.arxiv_2305_04698.pmepr_eg1Seq_le`:
  single-prime $(3, 27, 3)$-MSCS construction and PMEPR bound.
* `Papers.arxiv_2305_04698.eg1Omega3Seq`, `Papers.arxiv_2305_04698.eg1Omega3Seq_def`,
  `Papers.arxiv_2305_04698.eg1Omega3Seq_apply`,
  `Papers.arxiv_2305_04698.eg1Omega3Seq_eq_star`,
  `Papers.arxiv_2305_04698.eg1Omega3Seq_isMscs`: $\omega_3$-phase-coded representation of the
  $(3, 27, 3)$-MSCS family.
* `Papers.arxiv_2305_04698.eg2Perm`, `Papers.arxiv_2305_04698.eg2G`,
  `Papers.arxiv_2305_04698.eg2G0`, `Papers.arxiv_2305_04698.eg2GExt1`,
  `Papers.arxiv_2305_04698.eg2GExt0`, `Papers.arxiv_2305_04698.eg2PhaseFun`,
  `Papers.arxiv_2305_04698.eg2PhaseFun_def`, `Papers.arxiv_2305_04698.eg2PhaseFun_apply`,
  `Papers.arxiv_2305_04698.eg2Seq`, `Papers.arxiv_2305_04698.eg2Seq_def`,
  `Papers.arxiv_2305_04698.eg2Seq_apply`, `Papers.arxiv_2305_04698.injective_eg2Seq`,
  `Papers.arxiv_2305_04698.eg2Seq_isMscs`, `Papers.arxiv_2305_04698.pmepr_eg2Seq_le`,
  `Papers.arxiv_2305_04698.setPmepr_eg2Seq_le`: extended multi-prime $(3, 54, 2)$-MSCS
  construction and PMEPR bounds.
* `Papers.arxiv_2305_04698.iapr_eg2Seq_zero_one_sixth`,
  `Papers.arxiv_2305_04698.eight_thirds_le_pmepr_eg2Seq_zero`,
  `Papers.arxiv_2305_04698.two_lt_setPmepr_eg2Seq`: exact closed-form IAPR value at
  $\Delta f \cdot t = 1/6$ and resulting PMEPR lower bounds.

## Source correspondence

Corresponds to `Abhishek_MSCS_v7.tex` (Section III):
* `\label{eg_thm_main}`: `Papers.arxiv_2305_04698.eg1BaseFun`,
  `Papers.arxiv_2305_04698.eg1PhaseFun`, `Papers.arxiv_2305_04698.eg1Seq`,
  `Papers.arxiv_2305_04698.eg1Seq_isMscs`, `Papers.arxiv_2305_04698.eg1Omega3Seq`, and
  `Papers.arxiv_2305_04698.eg1Omega3Seq_isMscs`.
* `\label{eg_pmepr}` and `\label{fig_pmepr}`: `Papers.arxiv_2305_04698.eg2PhaseFun`,
  `Papers.arxiv_2305_04698.eg2Seq`, `Papers.arxiv_2305_04698.eg2Seq_isMscs`,
  `Papers.arxiv_2305_04698.pmepr_eg2Seq_le`, `Papers.arxiv_2305_04698.setPmepr_eg2Seq_le`,
  `Papers.arxiv_2305_04698.iapr_eg2Seq_zero_one_sixth`,
  `Papers.arxiv_2305_04698.eight_thirds_le_pmepr_eg2Seq_zero`, and
  `Papers.arxiv_2305_04698.two_lt_setPmepr_eg2Seq`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2305_04698

open PaperLib.InformationTheory

/-! ### Private Character and Cyclotomic Basis Helpers -/

section PrivateHelpers

private lemma star_stdAddChar {N : ℕ} [NeZero N] (a : ZMod N) :
    star (ZMod.stdAddChar a) = ZMod.stdAddChar (-a) := by
  have hnorm : ‖ZMod.stdAddChar a‖ = 1 := (ZMod.stdAddChar (N := N)).norm_apply a
  have hne : ZMod.stdAddChar a ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  apply mul_left_cancel₀ hne
  have hmul : ZMod.stdAddChar a * star (ZMod.stdAddChar a) = 1 := by
    change ZMod.stdAddChar a * starRingEnd ℂ (ZMod.stdAddChar a) = 1
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
    norm_num
  rw [hmul, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]

private noncomputable def zmod6Gen : ℂ :=
  ZMod.stdAddChar (1 : ZMod 6)

private lemma stdAddChar_zmod6_eq_pow (n : ℕ) :
    ZMod.stdAddChar ((n : ℕ) : ZMod 6) = zmod6Gen ^ n := by
  have hn : ((n : ℕ) : ZMod 6) = n • (1 : ZMod 6) := by
    rw [nsmul_eq_mul, mul_one]
  rw [hn, AddChar.map_nsmul_eq_pow]
  rfl

private lemma zmod6Gen_cube : zmod6Gen ^ 3 = -1 := by
  rw [← stdAddChar_zmod6_eq_pow 3]
  have h3 : ((3 : ℕ) : ZMod 6) = ((3 : ℤ) : ZMod 6) := rfl
  rw [h3, ZMod.stdAddChar_coe]
  have harg : 2 * Real.pi * Complex.I * ((3 : ℤ) : ℂ) / (6 : ℕ) = Real.pi * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_pi_mul_I]

private lemma zmod6Gen_even_sum : 1 + zmod6Gen ^ 2 + zmod6Gen ^ 4 = 0 := by
  have hprim : ∑ x : ZMod 3, ZMod.stdAddChar (N := 3) ((1 : ZMod 3) * x) = 0 :=
    AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar 3 (by decide : (1 : ZMod 3) ≠ 0))
  let e : Fin 3 ≃ ZMod 3 :=
    ⟨fun i ↦ (i.val : ZMod 3), fun x ↦ ⟨x.val, x.val_lt⟩,
      fun i ↦ Fin.ext (ZMod.val_natCast_of_lt i.isLt), fun x ↦ ZMod.natCast_zmod_val x⟩
  have hsum :
      (∑ x : ZMod 3, ZMod.stdAddChar (N := 3) ((1 : ZMod 3) * x)) =
        ∑ i : Fin 3, ZMod.stdAddChar (N := 3) ((i.val : ℤ) : ZMod 3) := by
    refine (Fintype.sum_equiv e _ _ fun i ↦ ?_).symm
    dsimp [e]
    push_cast
    rw [one_mul]
  rw [hsum, Fin.sum_univ_three] at hprim
  have h0 : ZMod.stdAddChar (N := 3) ((((0 : Fin 3).val : ℤ) : ZMod 3)) = 1 := by
    simp
  have h1 : ZMod.stdAddChar (N := 3) ((((1 : Fin 3).val : ℤ) : ZMod 3)) = zmod6Gen ^ 2 := by
    have hv : (((1 : Fin 3).val : ℤ) : ZMod 3) = ((1 : ℤ) : ZMod 3) := rfl
    rw [hv, ← ComplementarySeq.stdAddChar_natCast_div_mul (by decide : 3 ∣ 6) 1]
    have h2 : (((6 / 3 : ℕ) * (1 : ℤ) : ℤ) : ZMod 6) = ((2 : ℕ) : ZMod 6) := by decide
    rw [h2, stdAddChar_zmod6_eq_pow 2]
  have h2 : ZMod.stdAddChar (N := 3) ((((2 : Fin 3).val : ℤ) : ZMod 3)) = zmod6Gen ^ 4 := by
    have hv : (((2 : Fin 3).val : ℤ) : ZMod 3) = ((2 : ℤ) : ZMod 3) := rfl
    rw [hv, ← ComplementarySeq.stdAddChar_natCast_div_mul (by decide : 3 ∣ 6) 2]
    have h4 : (((6 / 3 : ℕ) * (2 : ℤ) : ℤ) : ZMod 6) = ((4 : ℕ) : ZMod 6) := by decide
    rw [h4, stdAddChar_zmod6_eq_pow 4]
  rw [h0, h1, h2] at hprim
  exact hprim

private def zmod6RePart (r : ZMod 6) : ℤ :=
  match r.val with
  | 0 => 1
  | 1 => 0
  | 2 => -1
  | 3 => -1
  | 4 => 0
  | _ => 1

private def zmod6OmegaPart (r : ZMod 6) : ℤ :=
  match r.val with
  | 0 => 0
  | 1 => -1
  | 2 => -1
  | 3 => 0
  | 4 => 1
  | _ => 1

private lemma stdAddChar_zmod6_eq_basis_nat (k : Fin 6) :
    ZMod.stdAddChar ((k.val : ℕ) : ZMod 6) =
      (zmod6RePart ((k.val : ℕ) : ZMod 6) : ℂ) +
        (zmod6OmegaPart ((k.val : ℕ) : ZMod 6) : ℂ) * zmod6Gen ^ 4 := by
  fin_cases k
  · simp [zmod6RePart, zmod6OmegaPart]
  · rw [stdAddChar_zmod6_eq_pow 1,
      show zmod6RePart ((1 : ℕ) : ZMod 6) = 0 from by decide,
      show zmod6OmegaPart ((1 : ℕ) : ZMod 6) = -1 from by decide]
    calc
      zmod6Gen ^ 1 = -((-1 : ℂ) * zmod6Gen) := by ring
      _ = -(zmod6Gen ^ 3 * zmod6Gen) := by rw [zmod6Gen_cube]
      _ = ((0 : ℤ) : ℂ) + ((-1 : ℤ) : ℂ) * zmod6Gen ^ 4 := by push_cast; ring
  · rw [stdAddChar_zmod6_eq_pow 2,
      show zmod6RePart ((2 : ℕ) : ZMod 6) = -1 from by decide,
      show zmod6OmegaPart ((2 : ℕ) : ZMod 6) = -1 from by decide]
    push_cast
    linear_combination zmod6Gen_even_sum
  · rw [stdAddChar_zmod6_eq_pow 3,
      show zmod6RePart ((3 : ℕ) : ZMod 6) = -1 from by decide,
      show zmod6OmegaPart ((3 : ℕ) : ZMod 6) = 0 from by decide]
    push_cast
    linear_combination zmod6Gen_cube
  · rw [stdAddChar_zmod6_eq_pow 4,
      show zmod6RePart ((4 : ℕ) : ZMod 6) = 0 from by decide,
      show zmod6OmegaPart ((4 : ℕ) : ZMod 6) = 1 from by decide]
    push_cast
    ring
  · rw [stdAddChar_zmod6_eq_pow 5,
      show zmod6RePart ((5 : ℕ) : ZMod 6) = 1 from by decide,
      show zmod6OmegaPart ((5 : ℕ) : ZMod 6) = 1 from by decide]
    push_cast
    linear_combination zmod6Gen ^ 2 * zmod6Gen_cube - zmod6Gen_even_sum

private lemma stdAddChar_zmod6_eq_basis (r : ZMod 6) :
    ZMod.stdAddChar r = (zmod6RePart r : ℂ) + (zmod6OmegaPart r : ℂ) * zmod6Gen ^ 4 := by
  have h := stdAddChar_zmod6_eq_basis_nat ⟨r.val, r.val_lt⟩
  have hr : (((⟨r.val, r.val_lt⟩ : Fin 6).val : ℕ) : ZMod 6) = r := ZMod.natCast_zmod_val r
  rw [hr] at h
  exact h

end PrivateHelpers

/-! ### Single-Prime $(3, 27, 3)$-MSCS Example -/

section SinglePrimeExample

/-- Base multivariable function $f : \mathbb{Z}_3^3 \to \mathbb{Z}_6$ defined by
$f(v_1, v_2, v_3) = 2 v_2 v_3 + 5$. -/
@[expose] def eg1BaseFun : (Fin 3 → Fin 3) → ZMod 6 :=
  singlePrimeBaseFun 3 3 2 6 (by omega) (by omega) (Equiv.refl _) 0 5 0

/-- Definitional unfolding equation for `Papers.arxiv_2305_04698.eg1BaseFun`. -/
theorem eg1BaseFun_def :
    eg1BaseFun = singlePrimeBaseFun 3 3 2 6 (by omega) (by omega) (Equiv.refl _) 0 5 0 :=
  rfl

/-- Pointwise evaluation formula $f(v_1, v_2, v_3) = 2 v_2 v_3 + 5$ in $\mathbb{Z}_6$ for
`Papers.arxiv_2305_04698.eg1BaseFun`. -/
@[simp, grind =]
theorem eg1BaseFun_apply (v : Fin 3 → Fin 3) :
    eg1BaseFun v = 2 * ((v 1 : ℕ) : ZMod 6) * ((v 2 : ℕ) : ZMod 6) + 5 := by
  rw [eg1BaseFun_def, singlePrimeBaseFun_apply]
  simp [liftTailCoord_def]
  ring

/-- Phase-indexed multivariable function $a^\gamma : \mathbb{Z}_3^3 \to \mathbb{Z}_6$ defined by
$a^\gamma(v_1, v_2, v_3) = 2 v_2 v_3 + 5 + 2 v_2 \gamma$. -/
@[expose] def eg1PhaseFun : Fin 3 → (Fin 3 → Fin 3) → ZMod 6 :=
  singlePrimePhaseFun 3 3 2 6 (by omega) (by omega) (Equiv.refl _) 0 5 0

/-- Definitional unfolding equation for `Papers.arxiv_2305_04698.eg1PhaseFun`. -/
theorem eg1PhaseFun_def :
    eg1PhaseFun = singlePrimePhaseFun 3 3 2 6 (by omega) (by omega) (Equiv.refl _) 0 5 0 :=
  rfl

/-- Pointwise evaluation formula $a^\gamma(v_1, v_2, v_3) = 2 v_2 v_3 + 5 + 2 v_2 \gamma$ in
$\mathbb{Z}_6$ for `Papers.arxiv_2305_04698.eg1PhaseFun`. -/
@[grind =]
theorem eg1PhaseFun_apply (γ : Fin 3) (v : Fin 3 → Fin 3) :
    eg1PhaseFun γ v =
      2 * ((v 1 : ℕ) : ZMod 6) * ((v 2 : ℕ) : ZMod 6) + 5 +
        2 * ((v 1 : ℕ) : ZMod 6) * ((γ : ℕ) : ZMod 6) := by
  rw [eg1PhaseFun_def, singlePrimePhaseFun_apply, ← eg1BaseFun_def, eg1BaseFun_apply]
  simp [liftTailCoord_def]

/-- Complex $\mathbb{Z}_6$-phase-coded sequence family $\omega_6^{a^\gamma}$ of length $27$ and
set size $3$. -/
@[expose] noncomputable def eg1Seq : Fin 3 → Fin 27 → ℂ :=
  singlePrimePhaseSeq 3 3 2 6 (by omega) (by omega) (Equiv.refl _) 0 5 0

/-- Definitional unfolding equation for `Papers.arxiv_2305_04698.eg1Seq`. -/
theorem eg1Seq_def :
    eg1Seq = singlePrimePhaseSeq 3 3 2 6 (by omega) (by omega) (Equiv.refl _) 0 5 0 :=
  rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2305_04698.eg1Seq`. -/
@[simp, grind =]
theorem eg1Seq_apply (γ : Fin 3) (i : Fin 27) :
    eg1Seq γ i = ZMod.stdAddChar (N := 6) (eg1PhaseFun γ (radixVecEquiv 3 3 i)) := by
  rw [eg1Seq_def, singlePrimePhaseSeq_apply, eg1PhaseFun_def]

/-- The three sequences in `Papers.arxiv_2305_04698.eg1Seq` are pairwise distinct. -/
theorem injective_eg1Seq : Function.Injective eg1Seq :=
  injective_singlePrimePhaseSeq 3 3 2 6 (by decide) (by decide) (by omega) (by omega)
    (Equiv.refl _) 0 5 0

/-- `Papers.arxiv_2305_04698.eg1Seq` forms a $(3, 27, 3)$-multiple shift complementary set. -/
theorem eg1Seq_isMscs :
    ComplementarySeq.IsMultipleShiftComplementarySet 3 27 3 eg1Seq :=
  thm_main 3 3 2 6 (by decide) (by decide) (by omega) (by omega) (Equiv.refl _) 0 5 0

/-- Every sequence in `Papers.arxiv_2305_04698.eg1Seq` has PMEPR at most $9$. -/
theorem pmepr_eg1Seq_le (γ : Fin 3) (f df : ℝ) :
    ComplementarySeq.pmepr (eg1Seq γ) f df ≤ 9 := by
  have hca : ∀ γ' : Fin 3, ∀ j : Fin 27, ‖eg1Seq γ' j‖ = 1 := fun γ' j ↦ by
    rw [eg1Seq_apply]
    exact (ZMod.stdAddChar (N := 6)).norm_apply _
  have hle := ComplementarySeq.pmepr_le_of_isMultipleShiftComplementarySet
    (by decide : 0 < 27) eg1Seq_isMscs hca f df γ
  norm_num at hle
  exact hle

/-- Ternary-root phase-coded sequence family $\omega_3^{a^\gamma}$ obtained by reducing
`Papers.arxiv_2305_04698.eg1PhaseFun` modulo $3$. -/
@[expose] noncomputable def eg1Omega3Seq : Fin 3 → Fin 27 → ℂ :=
  fun γ i ↦
    ComplementarySeq.phaseCode 3 (fun j ↦ ((eg1PhaseFun γ (radixVecEquiv 3 3 j)).val : ZMod 3)) i

/-- Definitional unfolding equation for `Papers.arxiv_2305_04698.eg1Omega3Seq`. -/
theorem eg1Omega3Seq_def :
    eg1Omega3Seq = fun γ i ↦
      ComplementarySeq.phaseCode 3
        (fun j ↦ ((eg1PhaseFun γ (radixVecEquiv 3 3 j)).val : ZMod 3)) i :=
  rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2305_04698.eg1Omega3Seq`. -/
@[simp, grind =]
theorem eg1Omega3Seq_apply (γ : Fin 3) (i : Fin 27) :
    eg1Omega3Seq γ i =
      ZMod.stdAddChar (N := 3) ((eg1PhaseFun γ (radixVecEquiv 3 3 i)).val : ZMod 3) := by
  rw [eg1Omega3Seq_def]
  exact ComplementarySeq.phaseCode_apply 3 _ i

/-- Identification of `Papers.arxiv_2305_04698.eg1Omega3Seq` with the complex conjugate of
`Papers.arxiv_2305_04698.singlePrimePhaseSeq` for parameters `(3, 3, 2, 6)` with zero linear
form and constant term `2`, via subgroup character reduction `3 ∣ 6`. -/
theorem eg1Omega3Seq_eq_star (γ : Fin 3) (i : Fin 27) :
    eg1Omega3Seq γ i =
      star (singlePrimePhaseSeq 3 3 2 6 (by omega) (by omega) (Equiv.refl _) 0 2 0 γ i) := by
  rw [eg1Omega3Seq_apply, singlePrimePhaseSeq_apply, star_stdAddChar]
  set v : Fin 3 → Fin 3 := radixVecEquiv 3 3 i
  have hval :
      (((eg1PhaseFun γ v).val : ZMod 3)) = (((eg1PhaseFun γ v).val : ℤ) : ZMod 3) := by
    norm_cast
  rw [hval, ← ComplementarySeq.stdAddChar_natCast_div_mul (by decide : 3 ∣ 6)]
  congr 1
  have hdiv : ((((6 / 3 : ℕ) * ((eg1PhaseFun γ v).val : ℤ) : ℤ) : ZMod 6)) =
      2 * eg1PhaseFun γ v := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [hdiv, eg1PhaseFun_apply, singlePrimePhaseFun_apply, singlePrimeBaseFun_apply]
  simp [liftTailCoord_def]
  have h4 : (4 : ZMod 6) = -2 := by decide
  have h10 : (10 : ZMod 6) = -2 := by decide
  ring_nf
  rw [h4, h10]
  ring

/-- The $\omega_3$-phase-coded sequence family `Papers.arxiv_2305_04698.eg1Omega3Seq` forms a
$(3, 27, 3)$-multiple shift complementary set. -/
theorem eg1Omega3Seq_isMscs :
    ComplementarySeq.IsMultipleShiftComplementarySet 3 27 3 eg1Omega3Seq := by
  have hbase :
      ComplementarySeq.IsMultipleShiftComplementarySet 3 27 3
        (singlePrimePhaseSeq 3 3 2 6 (by omega) (by omega) (Equiv.refl _) 0 2 0) :=
    thm_main 3 3 2 6 (by decide) (by decide) (by omega) (by omega) (Equiv.refl _) 0 2 0
  have hstar := hbase.star
  have hEq :
      (fun γ : Fin 3 ↦ fun i : Fin 27 ↦
        star (singlePrimePhaseSeq 3 3 2 6 (by omega) (by omega) (Equiv.refl _) 0 2 0 γ i)) =
      eg1Omega3Seq := by
    ext γ i
    exact (eg1Omega3Seq_eq_star γ i).symm
  rw [hEq] at hstar
  exact hstar

end SinglePrimeExample

/-! ### Extended Multi-Prime $(3, 54, 2)$-MSCS Example and IAPR Bounds -/

section ExtendedMultiPrimeExample

/-- Tail permutation on $\mathrm{Fin}\,3$ swapping coordinates `1` and `2`. -/
@[expose] def eg2Perm : Equiv.Perm (Fin 3) :=
  Equiv.swap 1 2

/-- Linear coefficient vector $(2, 5, 1) \in \mathbb{Z}_6^3$ for the inner block. -/
@[expose] def eg2G : Fin 3 → ZMod 6 :=
  ![2, 5, 1]

/-- Constant term $0 \in \mathbb{Z}_6$ for the inner block. -/
@[expose] def eg2G0 : Fin 1 → ZMod 6 :=
  fun _ ↦ 0

/-- Linear coefficient $3 \in \mathbb{Z}_6$ for the binary extension block. -/
@[expose] def eg2GExt1 : ZMod 6 :=
  3

/-- Constant term $0 \in \mathbb{Z}_6$ for the binary extension block. -/
@[expose] def eg2GExt0 : ZMod 6 :=
  0

/-- Extended multi-prime phase function
$b^{\bm{\gamma}}(v_3, v_2) = 2(v_{3,2} v_{3,3} + v_{3,3} v_{3,1}) + 2 v_{3,1} + 5 v_{3,2} +
v_{3,3} + 3 v_{2,1} + 2 v_{3,1} \gamma$ in $\mathbb{Z}_6$. -/
@[expose] def eg2PhaseFun :
    (Fin 1 → Fin 3) → MultivarDom 1 (fun _ ↦ 3) (fun _ ↦ 3) → Fin 2 → ZMod 6 :=
  extendedMultiPrimePhaseFun (fun _ ↦ 3) (fun _ ↦ 3) 2 6 (fun _ ↦ by omega)
    (fun _ ↦ eg2Perm) (fun _ ↦ eg2G) eg2G0 eg2GExt1 eg2GExt0

/-- Definitional unfolding equation for `Papers.arxiv_2305_04698.eg2PhaseFun`. -/
theorem eg2PhaseFun_def :
    eg2PhaseFun =
      extendedMultiPrimePhaseFun (fun _ ↦ 3) (fun _ ↦ 3) 2 6 (fun _ ↦ by omega)
        (fun _ ↦ eg2Perm) (fun _ ↦ eg2G) eg2G0 eg2GExt1 eg2GExt0 :=
  rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2305_04698.eg2PhaseFun` matching
$2(v_{3,2} v_{3,3} + v_{3,3} v_{3,1}) + 2 v_{3,1} + 5 v_{3,2} + v_{3,3} + 3 v_{2,1} +
2 v_{3,1} \gamma$ in $\mathbb{Z}_6$. -/
@[grind =]
theorem eg2PhaseFun_apply (γ : Fin 1 → Fin 3)
    (v : MultivarDom 1 (fun _ ↦ 3) (fun _ ↦ 3)) (v_ext : Fin 2) :
    eg2PhaseFun γ v v_ext =
      2 * (((v 0 1 : ℕ) : ZMod 6) * ((v 0 2 : ℕ) : ZMod 6) +
        ((v 0 2 : ℕ) : ZMod 6) * ((v 0 0 : ℕ) : ZMod 6)) +
        2 * ((v 0 0 : ℕ) : ZMod 6) + 5 * ((v 0 1 : ℕ) : ZMod 6) +
        ((v 0 2 : ℕ) : ZMod 6) + 3 * ((v_ext : ℕ) : ZMod 6) +
        2 * ((v 0 0 : ℕ) : ZMod 6) * ((γ 0 : ℕ) : ZMod 6) := by
  rw [eg2PhaseFun_def, extendedMultiPrimePhaseFun_eq_sum]
  simp only [Fin.sum_univ_one, Fin.sum_univ_three]
  have hquad :
      (∑ i : Fin (3 - 1),
        ((v 0 (eg2Perm ⟨i.val, by omega⟩) : ℕ) : ZMod 6) *
          ((v 0 (eg2Perm ⟨i.val + 1, by omega⟩) : ℕ) : ZMod 6)) =
        ((v 0 1 : ℕ) : ZMod 6) * ((v 0 2 : ℕ) : ZMod 6) +
          ((v 0 2 : ℕ) : ZMod 6) * ((v 0 0 : ℕ) : ZMod 6) := by
    have h0 : eg2Perm 0 = 0 := rfl
    have h1 : eg2Perm 1 = 2 := rfl
    have h2 : eg2Perm 2 = 1 := rfl
    change (∑ i : Fin 2,
      ((v 0 (eg2Perm ⟨i.val, by omega⟩) : ℕ) : ZMod 6) *
        ((v 0 (eg2Perm ⟨i.val + 1, by omega⟩) : ℕ) : ZMod 6)) = _
    rw [Fin.sum_univ_two]
    dsimp
    rw [h0, h1, h2]
    ring
  have hp0 : eg2Perm ⟨0, by omega⟩ = 0 := rfl
  rw [hquad, hp0]
  simp only [eg2G, eg2G0, eg2GExt1, eg2GExt0, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  norm_num
  ring

/-- Extended multi-prime phase-coded sequence family $\omega_6^{b^{\bm{\gamma}}}$ of length $54$
and set size $3$. -/
@[expose] noncomputable def eg2Seq : Fin 3 → Fin 54 → ℂ :=
  extendedMultiPrimePhaseSeq (fun _ ↦ 3) (fun _ ↦ 3) 2 6 (fun _ ↦ by omega)
    (fun _ ↦ eg2Perm) (fun _ ↦ eg2G) eg2G0 eg2GExt1 eg2GExt0

/-- Definitional unfolding equation for `Papers.arxiv_2305_04698.eg2Seq`. -/
theorem eg2Seq_def :
    eg2Seq =
      extendedMultiPrimePhaseSeq (fun _ ↦ 3) (fun _ ↦ 3) 2 6 (fun _ ↦ by omega)
        (fun _ ↦ eg2Perm) (fun _ ↦ eg2G) eg2G0 eg2GExt1 eg2GExt0 :=
  rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2305_04698.eg2Seq` at index `j : Fin 54`. -/
@[simp, grind =]
theorem eg2Seq_apply (γ : Fin 3) (j : Fin 54) :
    eg2Seq γ j =
      ZMod.stdAddChar (N := 6)
        (2 * ((((j.val / 3) % 3 : ℕ) : ZMod 6) * (((j.val / 9) % 3 : ℕ) : ZMod 6) +
          (((j.val / 9) % 3 : ℕ) : ZMod 6) * ((j.val % 3 : ℕ) : ZMod 6)) +
          2 * ((j.val % 3 : ℕ) : ZMod 6) + 5 * (((j.val / 3) % 3 : ℕ) : ZMod 6) +
          (((j.val / 9) % 3 : ℕ) : ZMod 6) + 3 * ((j.val / 27 : ℕ) : ZMod 6) +
          2 * ((j.val % 3 : ℕ) : ZMod 6) * ((γ : ℕ) : ZMod 6)) := by
  have hM : (∏ _ : Fin 1, (3 : ℕ)) = 3 := rfl
  have hL : (∏ _ : Fin 1, (3 : ℕ) ^ (3 : ℕ)) = 27 := rfl
  have hTotal : 2 * ∏ _ : Fin 1, (3 : ℕ) ^ (3 : ℕ) = 54 := rfl
  have hL_pos : 0 < ∏ _ : Fin 1, (3 : ℕ) ^ (3 : ℕ) := by decide
  change extendedMultiPrimePhaseSeq (fun _ ↦ 3) (fun _ ↦ 3) 2 6 (fun _ ↦ by omega)
      (fun _ ↦ eg2Perm) (fun _ ↦ eg2G) eg2G0 eg2GExt1 eg2GExt0
      (γ.cast hM.symm) (j.cast hTotal.symm) = _
  rw [extendedMultiPrimePhaseSeq_apply, ComplementarySeq.kroneckerProd_apply hL_pos,
    ComplementarySeq.phaseCode_apply, multiPrimePhaseSeq_apply, ← AddChar.map_add_eq_mul,
    add_comm]
  congr 1
  rw [multiPrimePhaseFun_apply, Fin.sum_univ_one, singlePrimePhaseFun_apply,
    singlePrimeBaseFun_apply, multiGammaEquiv_one, multiBlockEquiv_one]
  set j' : Fin (2 * ∏ _ : Fin 1, (3 : ℕ) ^ (3 : ℕ)) := j.cast hTotal.symm
  set idx : Fin (∏ _ : Fin 1, (3 : ℕ) ^ (3 : ℕ)) :=
    ⟨j'.val % (∏ _ : Fin 1, (3 : ℕ) ^ (3 : ℕ)), Nat.mod_lt _ hL_pos⟩
  have hj'_val : j'.val = j.val := rfl
  have hidx_val : (idx.cast (Fin.prod_univ_one (fun _ : Fin 1 ↦ (3 : ℕ) ^ (3 : ℕ)))).val =
      j.val % 27 := by
    change j'.val % (∏ _ : Fin 1, (3 : ℕ) ^ (3 : ℕ)) = j.val % 27
    rw [hj'_val, hL]
  have hv0 :
      ((radixVecEquiv 3 3 (idx.cast (Fin.prod_univ_one _)) 0 : Fin 3) : ℕ) = j.val % 3 := by
    rw [val_radixVecEquiv_apply, hidx_val]
    simp only [Fin.val_zero, pow_zero, Nat.div_one]
    omega
  have hv1 :
      ((radixVecEquiv 3 3 (idx.cast (Fin.prod_univ_one _)) 1 : Fin 3) : ℕ) =
        (j.val / 3) % 3 := by
    rw [val_radixVecEquiv_apply, hidx_val]
    simp only [Fin.val_one, pow_one]
    omega
  have hv2 :
      ((radixVecEquiv 3 3 (idx.cast (Fin.prod_univ_one _)) 2 : Fin 3) : ℕ) =
        (j.val / 9) % 3 := by
    rw [val_radixVecEquiv_apply, hidx_val]
    simp only [Fin.val_two]
    omega
  have hve :
      ((⟨j'.val / (∏ _ : Fin 1, (3 : ℕ) ^ (3 : ℕ)),
        Nat.div_lt_of_lt_mul (mul_comm 2 _ ▸ j'.isLt)⟩ : Fin 2) : ℕ) = j.val / 27 := by
    change j'.val / (∏ _ : Fin 1, (3 : ℕ) ^ (3 : ℕ)) = j.val / 27
    rw [hj'_val, hL]
  have hγ :
      (((γ.cast hM.symm).cast (Fin.prod_univ_one (fun _ : Fin 1 ↦ (3 : ℕ))) : Fin 3) : ℕ) =
        γ.val := rfl
  have hquad :
      (∑ i : Fin (3 - 1),
        ((radixVecEquiv 3 3 (idx.cast (Fin.prod_univ_one _))
          (liftTailCoord 3 1 le_rfl (by omega)
            (Equiv.permCongr (finCongr rfl) eg2Perm i.castSucc)) : ℕ) : ZMod 6) *
        ((radixVecEquiv 3 3 (idx.cast (Fin.prod_univ_one _))
          (liftTailCoord 3 1 le_rfl (by omega)
            (Equiv.permCongr (finCongr rfl) eg2Perm i.succ)) : ℕ) : ZMod 6)) =
        (((j.val / 3) % 3 : ℕ) : ZMod 6) * (((j.val / 9) % 3 : ℕ) : ZMod 6) +
          (((j.val / 9) % 3 : ℕ) : ZMod 6) * ((j.val % 3 : ℕ) : ZMod 6) := by
    change (∑ i : Fin 2, _) = _
    rw [Fin.sum_univ_two]
    have h0 : liftTailCoord 3 1 le_rfl (by omega)
        (Equiv.permCongr (finCongr rfl) eg2Perm (0 : Fin 2).castSucc) = 0 := rfl
    have h1 : liftTailCoord 3 1 le_rfl (by omega)
        (Equiv.permCongr (finCongr rfl) eg2Perm (0 : Fin 2).succ) = 2 := rfl
    have h2 : liftTailCoord 3 1 le_rfl (by omega)
        (Equiv.permCongr (finCongr rfl) eg2Perm (1 : Fin 2).castSucc) = 2 := rfl
    have h3 : liftTailCoord 3 1 le_rfl (by omega)
        (Equiv.permCongr (finCongr rfl) eg2Perm (1 : Fin 2).succ) = 1 := rfl
    rw [h0, h1, h2, h3, hv0, hv1, hv2]
    ring
  have hp0 :
      liftTailCoord 3 1 le_rfl (by omega)
        (Equiv.permCongr (finCongr rfl) eg2Perm ⟨0, by omega⟩) = 0 := rfl
  have hlin :
      (∑ i : Fin 3,
        (if 1 - 1 ≤ i.val then eg2G i else 0) *
          ((radixVecEquiv 3 3 (idx.cast (Fin.prod_univ_one _)) i : ℕ) : ZMod 6)) =
        2 * ((j.val % 3 : ℕ) : ZMod 6) + 5 * (((j.val / 3) % 3 : ℕ) : ZMod 6) +
          (((j.val / 9) % 3 : ℕ) : ZMod 6) := by
    rw [Fin.sum_univ_three]
    simp only [Nat.sub_self, Nat.zero_le, ↓reduceIte, eg2G, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [hv0, hv1, hv2]
    ring
  rw [hquad, hlin, hp0, hv0, hve, hγ]
  simp [eg2G0, eg2GExt1, eg2GExt0]
  ring

/-- The three sequences in `Papers.arxiv_2305_04698.eg2Seq` are pairwise distinct. -/
theorem injective_eg2Seq : Function.Injective eg2Seq :=
  injective_extendedMultiPrimePhaseSeq (fun _ ↦ 3) (fun _ ↦ 3) 2 6
    (fun _ ↦ by decide) (fun _ ↦ by decide) (fun _ ↦ by omega)
    (fun _ ↦ eg2Perm) (fun _ ↦ eg2G) eg2G0 eg2GExt1 eg2GExt0

/-- `Papers.arxiv_2305_04698.eg2Seq` forms a $(3, 54, 2)$-multiple shift complementary set. -/
theorem eg2Seq_isMscs :
    ComplementarySeq.IsMultipleShiftComplementarySet 3 54 2 eg2Seq :=
  thm_gen_2 (fun _ ↦ 3) (fun _ ↦ 3) 2 6 (by omega)
    (fun _ ↦ by decide) (by decide) (fun _ ↦ by decide)
    (fun _ ↦ by decide) (fun _ ↦ by omega)
    (fun _ ↦ eg2Perm) (fun _ ↦ eg2G) eg2G0 eg2GExt1 eg2GExt0

/-- Every constituent sequence in `Papers.arxiv_2305_04698.eg2Seq` has PMEPR at most $6$. -/
theorem pmepr_eg2Seq_le (γ : Fin 3) (f df : ℝ) :
    ComplementarySeq.pmepr (eg2Seq γ) f df ≤ 6 := by
  have hca : ∀ γ' : Fin 3, ∀ j : Fin 54, ‖eg2Seq γ' j‖ = 1 := fun γ' j ↦ by
    rw [eg2Seq_apply]
    exact (ZMod.stdAddChar (N := 6)).norm_apply _
  have hle := ComplementarySeq.pmepr_le_of_isMultipleShiftComplementarySet
    (by decide : 0 < 54) eg2Seq_isMscs hca f df γ
  norm_num at hle
  exact hle

/-- The family PMEPR of `Papers.arxiv_2305_04698.eg2Seq` is at most $6$. -/
theorem setPmepr_eg2Seq_le (f df : ℝ) :
    ComplementarySeq.setPmepr eg2Seq f df ≤ 6 := by
  have hca : ∀ γ' : Fin 3, ∀ j : Fin 54, ‖eg2Seq γ' j‖ = 1 := fun γ' j ↦ by
    rw [eg2Seq_apply]
    exact (ZMod.stdAddChar (N := 6)).norm_apply _
  have hle := ComplementarySeq.setPmepr_le_of_isMultipleShiftComplementarySet
    (by decide : 0 < 3) (by decide : 0 < 54) eg2Seq_isMscs hca f df
  norm_num at hle
  exact hle

private def eg2ZeroModPhase (j : Fin 54) : ZMod 6 :=
  2 * ((((j.val / 3) % 3 : ℕ) : ZMod 6) * (((j.val / 9) % 3 : ℕ) : ZMod 6) +
    (((j.val / 9) % 3 : ℕ) : ZMod 6) * ((j.val % 3 : ℕ) : ZMod 6)) +
    2 * ((j.val % 3 : ℕ) : ZMod 6) + 5 * (((j.val / 3) % 3 : ℕ) : ZMod 6) +
    (((j.val / 9) % 3 : ℕ) : ZMod 6) + 3 * ((j.val / 27 : ℕ) : ZMod 6) +
    ((j.val : ℕ) : ZMod 6)

/-- Exact closed-form IAPR evaluation at $\Delta f \cdot t = 1/6$ for the $\gamma = 0$ sequence of
`Papers.arxiv_2305_04698.eg2Seq`, yielding $\mathrm{IAPR}(\mathbf{b}^0, f, \Delta f,
1 / (6\,\Delta f)) = 8 / 3$. -/
theorem iapr_eg2Seq_zero_one_sixth (f df : ℝ) (hdf : df ≠ 0) :
    ComplementarySeq.iapr (eg2Seq 0) f df (1 / (6 * df)) = 8 / 3 := by
  rw [ComplementarySeq.iapr_apply]
  let t : ℝ := 1 / (6 * df)
  have hterm :
      ∀ j : Fin 54,
        eg2Seq 0 j *
            Complex.exp (2 * Real.pi * Complex.I * (((f + (j : ℝ) * df) * t : ℝ) : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I * ((f / (6 * df) : ℝ) : ℂ)) *
            ZMod.stdAddChar (N := 6) (eg2ZeroModPhase j) := by
    intro j
    rw [eg2Seq_apply]
    simp only [Fin.val_zero, Nat.cast_zero, mul_zero, add_zero]
    have hr : (f + (j : ℝ) * df) * t = f / (6 * df) + (j : ℝ) / 6 := by
      dsimp [t]
      field_simp
    have harg :
        2 * Real.pi * Complex.I * (((f + (j : ℝ) * df) * t : ℝ) : ℂ) =
          2 * Real.pi * Complex.I * ((f / (6 * df) : ℝ) : ℂ) +
            2 * Real.pi * Complex.I * ((j.val : ℤ) : ℂ) / (6 : ℕ) := by
      rw [hr]
      push_cast
      ring
    rw [harg, Complex.exp_add, ← ZMod.stdAddChar_coe (N := 6) (j.val : ℤ)]
    have hj_cast : (((j.val : ℤ) : ZMod 6)) = ((j.val : ℕ) : ZMod 6) := rfl
    rw [hj_cast, mul_left_comm, ← AddChar.map_add_eq_mul]
    rfl
  have henv :
      ComplementarySeq.ofdmEnvelope (eg2Seq 0) f df t =
        Complex.exp (2 * Real.pi * Complex.I * ((f / (6 * df) : ℝ) : ℂ)) *
          ∑ j : Fin 54, ZMod.stdAddChar (N := 6) (eg2ZeroModPhase j) := by
    rw [ComplementarySeq.ofdmEnvelope_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hexp :
        Complex.exp (2 * Real.pi * Complex.I * ((f + (j : ℝ) * df) * t)) =
          Complex.exp (2 * Real.pi * Complex.I * (((f + (j : ℝ) * df) * t : ℝ) : ℂ)) := by
      push_cast
      rfl
    rw [hexp]
    exact hterm j
  have hsum_val :
      (∑ j : Fin 54, ZMod.stdAddChar (N := 6) (eg2ZeroModPhase j)) = (-12 : ℂ) := by
    have hdecomp :
        (∑ j : Fin 54, ZMod.stdAddChar (N := 6) (eg2ZeroModPhase j)) =
          ((∑ j : Fin 54, zmod6RePart (eg2ZeroModPhase j) : ℤ) : ℂ) +
            ((∑ j : Fin 54, zmod6OmegaPart (eg2ZeroModPhase j) : ℤ) : ℂ) * zmod6Gen ^ 4 := by
      simp_rw [stdAddChar_zmod6_eq_basis, Finset.sum_add_distrib, ← Finset.sum_mul, Int.cast_sum]
    have hre : (∑ j : Fin 54, zmod6RePart (eg2ZeroModPhase j)) = -12 := by decide
    have him : (∑ j : Fin 54, zmod6OmegaPart (eg2ZeroModPhase j)) = 0 := by decide
    rw [hdecomp, hre, him]
    norm_num
  have hnorm_exp :
      ‖Complex.exp (2 * Real.pi * Complex.I * ((f / (6 * df) : ℝ) : ℂ))‖ = 1 := by
    have hexp :
        2 * Real.pi * Complex.I * ((f / (6 * df) : ℝ) : ℂ) =
          ((2 * Real.pi * (f / (6 * df)) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hexp, Complex.norm_exp_ofReal_mul_I]
  change ‖ComplementarySeq.ofdmEnvelope (eg2Seq 0) f df t‖ ^ 2 / ((54 : ℕ) : ℝ) = 8 / 3
  rw [henv, hsum_val, norm_mul, hnorm_exp, one_mul]
  have hnorm12 : ‖(-12 : ℂ)‖ = 12 := by norm_num
  rw [hnorm12]
  norm_num

/-- Non-trivial PMEPR lower bound $8/3 \le \mathrm{PMEPR}(\mathbf{b}^0, f, \Delta f)$ for
non-zero subcarrier spacing $\Delta f \ne 0$. -/
theorem eight_thirds_le_pmepr_eg2Seq_zero (f df : ℝ) (hdf : df ≠ 0) :
    (8 / 3 : ℝ) ≤ ComplementarySeq.pmepr (eg2Seq 0) f df := by
  have hprod : df * (1 / (6 * df)) = 1 / 6 := by
    field_simp
  have ht0 : 0 ≤ df * (1 / (6 * df)) := by
    rw [hprod]
    norm_num
  have ht1 : df * (1 / (6 * df)) ≤ 1 := by
    rw [hprod]
    norm_num
  rw [← iapr_eg2Seq_zero_one_sixth f df hdf]
  exact ComplementarySeq.iapr_le_pmepr (eg2Seq 0) f df (1 / (6 * df)) ht0 ht1

/-- Strict lower bound $2 < \mathrm{PMEPR}(\mathcal{B}, f, \Delta f)$ on the family PMEPR of
`Papers.arxiv_2305_04698.eg2Seq` for non-zero subcarrier spacing $\Delta f \ne 0$. -/
theorem two_lt_setPmepr_eg2Seq (f df : ℝ) (hdf : df ≠ 0) :
    (2 : ℝ) < ComplementarySeq.setPmepr eg2Seq f df := by
  calc
    (2 : ℝ) < 8 / 3 := by norm_num
    _ ≤ ComplementarySeq.pmepr (eg2Seq 0) f df :=
      eight_thirds_le_pmepr_eg2Seq_zero f df hdf
    _ ≤ ComplementarySeq.setPmepr eg2Seq f df :=
      ComplementarySeq.pmepr_le_setPmepr eg2Seq f df 0

end ExtendedMultiPrimeExample

end Papers.arxiv_2305_04698

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiraku Kawanoue, "On a conjecture of
   Feigin, Wang and Yoshinaga", arXiv:2311.09045, https://arxiv.org/abs/2311.09045. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.HyperplaneArrangement.Multiarrangement
public import Mathlib.Algebra.MvPolynomial.Basic
public import Papers.arxiv_2311_09045.IntegralExpansion
public import Papers.arxiv_2311_09045.MainTheorem

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extended Catalan Arrangement $\mathrm{Cat}(B_2, m)$ and Saito Basis

This module formalizes the geometric hyperplane-arrangement consequences in Kawanoue's note
`arXiv:2311.09045` (lines 39–125):

1. The extended Catalan affine arrangement `catB2 m` of type $B_2$ on `Fin 2 → ℚ` (consisting of
   the $8m + 4$ affine hyperplanes $x = c$, $y = c$, $x + y = c$, and $x - y = c$ for integer
   shifts $c \in \{-m, \dots, m\}$), its defining polynomial
   $\varphi = (x + m)_{2m+1} (y + m)_{2m+1} (x + y + m)_{2m+1} (x - y + m)_{2m+1}$
   (`catB2DefiningPoly`), and identification with `HyperplaneArrangement.affineMultiDefiningPoly`.
2. Homogeneous top-degree identification $\deg \widetilde{f_i^m} = 4m + 2i + 1$ with leading
   homogeneous component $f_i^m(x, y)$ (`homogeneousComponent_fTilde_top`,
   `totalDegree_fTilde_eq`).
3. Explicit Saito determinant formula (`det_saitoMatrix_etaTilde_of_mem` and unconditional
   `det_saitoMatrix_etaTilde`):
   $|\mathrm{M}(\widetilde{\eta_0^m}, \widetilde{\eta_1^m})| = C \varphi$ with
   $C = -c_{m,0,m} c_{m,1,0} \ne 0$.
4. Logarithmic tangency $\widetilde{\eta_i^m} \in D(\mathrm{Cat}(B_2, m))$
   (`etaTilde_mem_logDerAffineSubmodule`) deduced from the Main Theorem, together with both the
   conditional (`catB2BasisOfMem`, lines 70–93) and unconditional (`catB2Basis`, lines 116–120)
   Saito-criterion `Module.Basis` theorems for $D(\mathrm{Cat}(B_2, m))$, under standard Lean
   axioms.
5. Repaired parity lemmas (`swapXY_fTilde_neg_X`, `swapXY_fTilde_neg_Y`) and explicit counterexample
   (`swapXY_fTilde_not_odd_in_X`) documenting the variable-swap slip in prose at `main.tex`
   line 108, plus an intended-domain non-vacuity sanity check at $m = 1$ ($12$ non-central affine
   hyperplanes).

## Main declarations

* `Papers.arxiv_2311_09045.catB2`, `Papers.arxiv_2311_09045.catB2DefiningPoly`,
  `Papers.arxiv_2311_09045.affineMultiDefiningPoly_catB2_eq`.
* `Papers.arxiv_2311_09045.homogeneousComponent_fTilde_top`,
  `Papers.arxiv_2311_09045.totalDegree_fTilde_eq`.
* `Papers.arxiv_2311_09045.det_saitoMatrix_etaTilde_of_mem`,
  `Papers.arxiv_2311_09045.det_saitoMatrix_etaTilde`.
* `Papers.arxiv_2311_09045.etaTilde_mem_logDerAffineSubmodule`,
  `Papers.arxiv_2311_09045.catB2BasisOfMem`, `Papers.arxiv_2311_09045.catB2Basis`,
  `Papers.arxiv_2311_09045.span_etaTilde_eq_logDerAffineSubmodule`.
* `Papers.arxiv_2311_09045.swapXY_fTilde_neg_X`, `Papers.arxiv_2311_09045.swapXY_fTilde_neg_Y`,
  `Papers.arxiv_2311_09045.swapXY_fTilde_not_odd_in_X`.

## Source correspondence

* `main.tex` (`arXiv:2311.09045`, lines 39–125).

## Formalization Notes

* Line 108 states in prose that $\widetilde{f_i^m}(y, x)$ is odd in $x$ and even in $y$; in fact
  $\widetilde{f_i^m}(x, y)$ is odd in $x$ and even in $y$, so $\widetilde{f_i^m}(y, x)$ is even in
  $x$ (`swapXY_fTilde_neg_X`) and odd in $y$ (`swapXY_fTilde_neg_Y`), refuted as written at
  $(i, m) = (0, 0)$ by `swapXY_fTilde_not_odd_in_X`.
-/

public section

namespace Papers.arxiv_2311_09045

noncomputable section

open MvPolynomial
open Module (Dual)

/-! ### 1. Extended Catalan arrangement $\mathrm{Cat}(B_2, m)$ and defining polynomial -/

/-- The four positive root directions of type $B_2$ on `Fin 2 → ℚ`:
$x$, $y$, $x + y$, and $x - y$. -/
def catB2Form : Fin 4 → Dual ℚ (Fin 2 → ℚ)
  | 0 => LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 => ℚ) 0
  | 1 => LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 => ℚ) 1
  | 2 => LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 => ℚ) 0 +
      LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 => ℚ) 1
  | 3 => LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 => ℚ) 0 -
      LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 => ℚ) 1

/-- The extended Catalan affine hyperplane arrangement $\mathrm{Cat}(B_2, m)$ in
`Fin 2 → ℚ`, indexed by `Fin 4 × Fin (2 * m + 1)`, with affine equations
$\alpha_r(v) - (-m + j) = 0$ (i.e., $\alpha_r(v) + m - j = 0$ for $0 \le j \le 2m$). -/
def catB2 (m : ℕ) : Fin 4 × Fin (2 * m + 1) → Dual ℚ (Fin 2 → ℚ) × ℚ :=
  fun p => (catB2Form p.1, -(m : ℚ) + (p.2.1 : ℚ))

lemma catB2_def (m : ℕ) (p : Fin 4 × Fin (2 * m + 1)) :
    catB2 m p = (catB2Form p.1, -(m : ℚ) + (p.2.1 : ℚ)) := by
  rfl

/-- The defining polynomial $\varphi = (x + m)_{2m+1} (y + m)_{2m+1} (x + y + m)_{2m+1}
(x - y + m)_{2m+1}$ of $\mathrm{Cat}(B_2, m)$. -/
def catB2DefiningPoly (m : ℕ) : MvPolynomial (Fin 2) ℚ :=
  descPoch (MvPolynomial.X 0 + MvPolynomial.C (m : ℚ)) (2 * m + 1) *
    descPoch (MvPolynomial.X 1 + MvPolynomial.C (m : ℚ)) (2 * m + 1) *
    descPoch (MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.C (m : ℚ)) (2 * m + 1) *
    descPoch (MvPolynomial.X 0 - MvPolynomial.X 1 + MvPolynomial.C (m : ℚ)) (2 * m + 1)

lemma catB2DefiningPoly_def (m : ℕ) :
    catB2DefiningPoly m =
      descPoch (MvPolynomial.X 0 + MvPolynomial.C (m : ℚ)) (2 * m + 1) *
        descPoch (MvPolynomial.X 1 + MvPolynomial.C (m : ℚ)) (2 * m + 1) *
        descPoch (MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.C (m : ℚ)) (2 * m + 1) *
        descPoch (MvPolynomial.X 0 - MvPolynomial.X 1 + MvPolynomial.C (m : ℚ)) (2 * m + 1) := by
  rfl

@[simp]
theorem linearPoly_catB2Form_zero :
    HyperplaneArrangement.linearPoly (catB2Form 0) = MvPolynomial.X 0 := by
  simp [catB2Form]

@[simp]
theorem linearPoly_catB2Form_one :
    HyperplaneArrangement.linearPoly (catB2Form 1) = MvPolynomial.X 1 := by
  simp [catB2Form]

@[simp]
theorem linearPoly_catB2Form_two :
    HyperplaneArrangement.linearPoly (catB2Form 2) = MvPolynomial.X 0 + MvPolynomial.X 1 := by
  simp [catB2Form]

@[simp]
theorem linearPoly_catB2Form_three :
    HyperplaneArrangement.linearPoly (catB2Form 3) = MvPolynomial.X 0 - MvPolynomial.X 1 := by
  simp [catB2Form]

private lemma catB2Form_eval_basis (r : Fin 4) :
    (catB2Form r ![1, 0], catB2Form r ![0, 1]) =
      match r with
      | 0 => (1, 0)
      | 1 => (0, 1)
      | 2 => (1, 1)
      | 3 => (1, -1) := by
  fin_cases r <;> simp [catB2Form]

/-- Every hyperplane in `catB2 m` has a nonzero linear functional. -/
theorem isNonzeroAffine_catB2 (m : ℕ) : HyperplaneArrangement.IsNonzeroAffine (catB2 m) := by
  rw [HyperplaneArrangement.isNonzeroAffine_def]
  rintro ⟨r, _j⟩ h0
  change catB2Form r = 0 at h0
  have hb := catB2Form_eval_basis r
  rw [h0] at hb
  fin_cases r <;> simp at hb

/-- Distinct indices in `catB2 m` define pairwise non-associated affine polynomials. -/
theorem pairwiseNonAssocAffine_catB2 (m : ℕ) :
    HyperplaneArrangement.PairwiseNonAssocAffine (catB2 m) := by
  rw [HyperplaneArrangement.pairwiseNonAssocAffine_def]
  rintro ⟨r₁, j₁⟩ ⟨r₂, j₂⟩ hne hassoc
  rw [HyperplaneArrangement.associated_affinePoly_iff] at hassoc
  obtain ⟨c, hc⟩ := hassoc
  injection hc with hlin hshift
  change catB2Form r₂ = c • catB2Form r₁ at hlin
  change -(m : ℚ) + (j₂.1 : ℚ) = (c : ℚ) * (-(m : ℚ) + (j₁.1 : ℚ)) at hshift
  have he1 := congrArg (fun f : Dual ℚ (Fin 2 → ℚ) => f ![1, 0]) hlin
  have he2 := congrArg (fun f : Dual ℚ (Fin 2 → ℚ) => f ![0, 1]) hlin
  simp only [LinearMap.smul_apply, Units.smul_def, smul_eq_mul] at he1 he2
  have hr_eq : r₁ = r₂ := by
    fin_cases r₁ <;> fin_cases r₂ <;> simp [catB2Form] at he1 he2 ⊢ <;> linarith
  subst hr_eq
  have hc1 : (c : ℚ) = 1 := by
    fin_cases r₁ <;> simp [catB2Form] at he1 he2 <;> linarith
  rw [hc1, one_mul] at hshift
  have hj : (j₂.1 : ℚ) = (j₁.1 : ℚ) := by linarith
  have hjeq : j₁ = j₂ := Fin.ext (Nat.cast_injective hj.symm)
  exact hne (Prod.ext rfl hjeq)

private lemma prod_affinePoly_catB2_row (m : ℕ) (r : Fin 4) :
    (∏ j : Fin (2 * m + 1), HyperplaneArrangement.affinePoly (catB2 m (r, j))) =
      descPoch (HyperplaneArrangement.linearPoly (catB2Form r) + MvPolynomial.C (m : ℚ))
        (2 * m + 1) := by
  rw [descPoch_eq_prod_range, ← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [HyperplaneArrangement.affinePoly_def, catB2_def]
  simp only [← map_natCast (MvPolynomial.C : ℚ →+* MvPolynomial (Fin 2) ℚ),
    sub_eq_add_neg, add_assoc, ← map_neg, ← map_add]
  exact congrArg (HyperplaneArrangement.linearPoly (catB2Form r) + MvPolynomial.C ·) (by ring)

/-- The canonical `affineMultiDefiningPoly` of `catB2 m` (with unit multiplicities `1`) coincides
with $\varphi = (x + m)_{2m+1} (y + m)_{2m+1} (x + y + m)_{2m+1} (x - y + m)_{2m+1}$. -/
theorem affineMultiDefiningPoly_catB2_eq (m : ℕ) :
    HyperplaneArrangement.affineMultiDefiningPoly (catB2 m) 1 = catB2DefiningPoly m := by
  rw [HyperplaneArrangement.affineMultiDefiningPoly_def, Fintype.prod_prod_type]
  simp only [Pi.one_apply, pow_one, prod_affinePoly_catB2_row]
  rw [Fin.prod_univ_four]
  simp [linearPoly_catB2Form_zero, linearPoly_catB2Form_one, linearPoly_catB2Form_two,
    linearPoly_catB2Form_three, catB2DefiningPoly_def, mul_assoc]

/-- `catB2DefiningPoly m` has total degree $8m + 4$. -/
theorem totalDegree_catB2DefiningPoly (m : ℕ) :
    (catB2DefiningPoly m).totalDegree = 8 * m + 4 := by
  rw [← affineMultiDefiningPoly_catB2_eq,
    HyperplaneArrangement.totalDegree_affineMultiDefiningPoly (isNonzeroAffine_catB2 m) 1]
  simp only [Pi.one_apply, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, smul_eq_mul, mul_one]
  omega

/-! ### 2. Top homogeneous part and exact total degree of $\widetilde{f_i^m}$ -/

private lemma homogeneousComponent_mul_of_totalDegree_le {a b : MvPolynomial (Fin 2) ℚ} {d₁ d₂ : ℕ}
    (ha : a.totalDegree ≤ d₁) (hb : b.totalDegree ≤ d₂) :
    (a * b).totalDegree ≤ d₁ + d₂ ∧
      homogeneousComponent (d₁ + d₂) (a * b) =
        homogeneousComponent d₁ a * homogeneousComponent d₂ b := by
  have hsum : ∀ (f : MvPolynomial (Fin 2) ℚ) (d : ℕ), f.totalDegree ≤ d →
      f = ∑ r ∈ Finset.range (d + 1), homogeneousComponent r f := by
    intro f d hf
    rw [← Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hf 1))]
    · exact (MvPolynomial.sum_homogeneousComponent (φ := f)).symm
    · intro r _ hr
      rw [Finset.mem_range] at hr
      exact MvPolynomial.homogeneousComponent_eq_zero r f (by omega)
  refine ⟨(MvPolynomial.totalDegree_mul a b).trans (Nat.add_le_add ha hb), ?_⟩
  conv_lhs =>
    rw [hsum a d₁ ha, hsum b d₂ hb, Finset.sum_mul]
  simp_rw [Finset.mul_sum, map_sum]
  rw [Finset.sum_eq_single d₁]
  · rw [Finset.sum_eq_single d₂]
    · exact (MvPolynomial.homogeneousComponent_of_mem
        ((MvPolynomial.homogeneousComponent_isHomogeneous d₁ a).mul
          (MvPolynomial.homogeneousComponent_isHomogeneous d₂ b))).trans
        (ite_eq_left_iff.mpr fun h => absurd rfl h)
    · intro s hs hsn
      rw [Finset.mem_range] at hs
      rw [MvPolynomial.homogeneousComponent_of_mem
        ((MvPolynomial.homogeneousComponent_isHomogeneous d₁ a).mul
          (MvPolynomial.homogeneousComponent_isHomogeneous s b))]
      exact ite_eq_right_iff.mpr fun h => absurd (by omega : s = d₂) hsn
    · intro hd₂
      exact (hd₂ (Finset.mem_range.mpr (Nat.lt_succ_self d₂))).elim
  · intro r hr hrd₁
    rw [Finset.mem_range] at hr
    refine Finset.sum_eq_zero fun s hs => ?_
    rw [Finset.mem_range] at hs
    rw [MvPolynomial.homogeneousComponent_of_mem
      ((MvPolynomial.homogeneousComponent_isHomogeneous r a).mul
        (MvPolynomial.homogeneousComponent_isHomogeneous s b))]
    exact ite_eq_right_iff.mpr fun h => absurd (by omega : r = d₁) hrd₁
  · intro hd₁
    exact (hd₁ (Finset.mem_range.mpr (Nat.lt_succ_self d₁))).elim

private lemma homogeneousComponent_C_eq (c : ℚ) (d : ℕ) :
    homogeneousComponent d (MvPolynomial.C c : MvPolynomial (Fin 2) ℚ) =
      if d = 0 then MvPolynomial.C c else 0 :=
  MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_C (Fin 2) c)

private lemma deg_and_homog_descPoch_X_add_C (j : Fin 2) (a : ℚ) (n : ℕ) :
    (descPoch (MvPolynomial.X j + MvPolynomial.C a) n).totalDegree ≤ n ∧
      homogeneousComponent n (descPoch (MvPolynomial.X j + MvPolynomial.C a) n) =
        MvPolynomial.X j ^ n := by
  induction n with
  | zero =>
    simp only [descPoch_zero, MvPolynomial.totalDegree_one, le_refl, pow_zero, true_and]
    change homogeneousComponent 0 (MvPolynomial.C 1) = 1
    rw [homogeneousComponent_C_eq]
    simp
  | succ n ih =>
    rw [descPoch_succ_right]
    have hlin_eq : MvPolynomial.X j + MvPolynomial.C a - (n : MvPolynomial (Fin 2) ℚ) =
        MvPolynomial.X j + MvPolynomial.C (a - n) := by
      simp only [← map_natCast (MvPolynomial.C : ℚ →+* MvPolynomial (Fin 2) ℚ),
        sub_eq_add_neg, add_assoc, ← map_neg, ← map_add]
    rw [hlin_eq]
    have hlin_deg : (MvPolynomial.X j + MvPolynomial.C (a - (n : ℚ))).totalDegree ≤ 1 := by
      refine (MvPolynomial.totalDegree_add _ _).trans ?_
      rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C]
      omega
    have hlin_hom :
        homogeneousComponent 1 (MvPolynomial.X j + MvPolynomial.C (a - (n : ℚ))) =
          MvPolynomial.X j := by
      rw [map_add, MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_X ℚ j),
        homogeneousComponent_C_eq]
      simp
    obtain ⟨hd, hh⟩ := homogeneousComponent_mul_of_totalDegree_le ih.1 hlin_deg
    refine ⟨hd, ?_⟩
    rw [hh, ih.2, hlin_hom, pow_succ]

/-- The top homogeneous component of $\widetilde{f_i^m}(x, y)$ of degree $4m + 2i + 1$ is
$f_i^m(x, y)$. -/
theorem homogeneousComponent_fTilde_top (i m : ℕ) :
    homogeneousComponent (4 * m + 2 * i + 1) (fTilde i m) = fPoly i m := by
  rw [fTilde_def, fPoly_def, map_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  set p : ℕ := 2 * m + i
  obtain ⟨hd1, hh1⟩ := deg_and_homog_descPoch_X_add_C 0 (((p : ℕ) - k : ℤ) : ℚ) (2 * p - 2 * k + 1)
  obtain ⟨hd2, hh2⟩ := deg_and_homog_descPoch_X_add_C 1 (((p : ℕ) - m : ℤ) : ℚ) k
  obtain ⟨hd3, hh3⟩ := deg_and_homog_descPoch_X_add_C 1 (((m : ℤ) - (p : ℕ) + k - 1 : ℤ) : ℚ) k
  have hdc : (MvPolynomial.C (coeffC m i k) : MvPolynomial (Fin 2) ℚ).totalDegree ≤ 0 := by
    rw [MvPolynomial.totalDegree_C]
  have hhc :
      homogeneousComponent 0 (MvPolynomial.C (coeffC m i k) : MvPolynomial (Fin 2) ℚ) =
        MvPolynomial.C (coeffC m i k) := by
    rw [homogeneousComponent_C_eq]
    simp
  obtain ⟨hdegA, hhomA⟩ := homogeneousComponent_mul_of_totalDegree_le hdc hd1
  obtain ⟨hdegB, hhomB⟩ := homogeneousComponent_mul_of_totalDegree_le hdegA hd2
  obtain ⟨_, hhomC⟩ := homogeneousComponent_mul_of_totalDegree_le hdegB hd3
  have hd_eq : 0 + (2 * p - 2 * k + 1) + k + k = 4 * m + 2 * i + 1 := by omega
  rw [← hd_eq, hhomC, hhomB, hhomA, hhc, hh1, hh2, hh3]
  rw [mul_assoc, ← pow_add, ← two_mul]

/-- `fPoly i m` is homogeneous of degree $4m + 2i + 1$. -/
theorem isHomogeneous_fPoly (i m : ℕ) :
    (fPoly i m).IsHomogeneous (4 * m + 2 * i + 1) := by
  rw [← homogeneousComponent_fTilde_top]
  exact MvPolynomial.homogeneousComponent_isHomogeneous _ _

/-- Bivariate monomial exponent `(a, b) : Fin 2 →₀ ℕ` representing $x^a y^b$. -/
def expPair (a b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![a, b]

@[simp]
theorem expPair_apply_zero (a b : ℕ) : expPair a b 0 = a := by rfl

@[simp]
theorem expPair_apply_one (a b : ℕ) : expPair a b 1 = b := by rfl

private lemma expPair_inj {a₁ b₁ a₂ b₂ : ℕ} (h : expPair a₁ b₁ = expPair a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  refine ⟨?_, ?_⟩
  · have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
    simpa only [expPair_apply_zero] using h0
  · have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h
    simpa only [expPair_apply_one] using h1

private lemma C_mul_X_pow_mul_X_pow_eq_monomial (c : ℚ) (a b : ℕ) :
    MvPolynomial.C c * MvPolynomial.X (0 : Fin 2) ^ a * MvPolynomial.X (1 : Fin 2) ^ b =
      MvPolynomial.monomial (expPair a b) c := by
  rw [mul_assoc, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.C_mul_monomial, mul_one]
  refine congrArg (fun s => MvPolynomial.monomial s c) ?_
  ext j
  fin_cases j <;> simp [expPair]

/-- Coefficient of $x^{2(2m+i)-2k+1} y^{2k}$ in `fPoly i m` for $k \le m$. -/
theorem coeff_fPoly_term {i m k : ℕ} (hk : k ≤ m) :
    (fPoly i m).coeff (expPair (2 * (2 * m + i) - 2 * k + 1) (2 * k)) =
      coeffC m i k := by
  rw [fPoly_def, MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single k]
  · rw [C_mul_X_pow_mul_X_pow_eq_monomial, MvPolynomial.coeff_monomial]
    simp
  · intro j hj hjk
    rw [C_mul_X_pow_mul_X_pow_eq_monomial, MvPolynomial.coeff_monomial]
    rw [ite_eq_right_iff]
    intro heq
    have h2 : 2 * j = 2 * k := (expPair_inj heq).2
    exact absurd (by omega : j = k) hjk
  · intro hnot
    exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).elim

/-- `fPoly i m` is nonzero for all `i, m : ℕ`. -/
theorem fPoly_ne_zero (i m : ℕ) : fPoly i m ≠ 0 := by
  intro h0
  have hc := coeff_fPoly_term (i := i) (le_refl m)
  have hz : (fPoly i m).coeff (expPair (2 * (2 * m + i) - 2 * m + 1) (2 * m)) = 0 := by
    simp [h0]
  rw [hz] at hc
  exact (coeffC_m_pos m i).ne' hc.symm

/-- Exact total degree of $\widetilde{f_i^m}(x, y)$:
$\deg \widetilde{f_i^m} = 4m + 2i + 1$. -/
theorem totalDegree_fTilde_eq (i m : ℕ) :
    (fTilde i m).totalDegree = 4 * m + 2 * i + 1 := by
  apply le_antisymm (totalDegree_fTilde_le i m)
  by_contra hlt
  have h0 := MvPolynomial.homogeneousComponent_eq_zero (4 * m + 2 * i + 1) (fTilde i m)
    (Nat.lt_of_not_ge hlt)
  rw [homogeneousComponent_fTilde_top] at h0
  exact fPoly_ne_zero i m h0

/-! ### 3. Saito determinant of $(\widetilde{\eta_0^m}, \widetilde{\eta_1^m})$ -/

/-- Candidate pair of derivations $(\widetilde{\eta_0^m}, \widetilde{\eta_1^m})$. -/
def etaTildePair (m : ℕ) :
    Fin 2 → Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ) :=
  ![etaTilde 0 m, etaTilde 1 m]

@[simp]
theorem etaTildePair_zero (m : ℕ) : etaTildePair m 0 = etaTilde 0 m := by rfl

@[simp]
theorem etaTildePair_one (m : ℕ) : etaTildePair m 1 = etaTilde 1 m := by rfl

/-- Explicit $2 \times 2$ Saito determinant formula:
$|\mathrm{M}(\widetilde{\eta_0^m}, \widetilde{\eta_1^m})| =
\widetilde{f_0^m}(x, y) \widetilde{f_1^m}(y, x) -
\widetilde{f_0^m}(y, x) \widetilde{f_1^m}(x, y)$. -/
theorem det_saitoMatrix_etaTildePair_eq_sub (m : ℕ) :
    (HyperplaneArrangement.saitoMatrix (etaTildePair m)).det =
      fTilde 0 m * swapXY (fTilde 1 m) - swapXY (fTilde 0 m) * fTilde 1 m := by
  rw [Matrix.det_fin_two]
  simp only [HyperplaneArrangement.saitoMatrix_apply, etaTildePair_zero, etaTildePair_one,
    etaTilde_X_zero, etaTilde_X_one]
  ring

private lemma swapXY_isHomogeneous {p : MvPolynomial (Fin 2) ℚ} {n : ℕ}
    (hp : p.IsHomogeneous n) : (swapXY p).IsHomogeneous n := by
  rw [swapXY_def]
  exact hp.rename_isHomogeneous

private lemma totalDegree_swapXY_le {p : MvPolynomial (Fin 2) ℚ} {d : ℕ}
    (hp : p.totalDegree ≤ d) : (swapXY p).totalDegree ≤ d := by
  rw [swapXY_def]
  exact MvPolynomial.totalDegree_rename_le _ _ |>.trans hp

private lemma homogeneousComponent_swapXY (d : ℕ) (p : MvPolynomial (Fin 2) ℚ) :
    homogeneousComponent d (swapXY p) = swapXY (homogeneousComponent d p) := by
  conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent (φ := p)]
  rw [map_sum, map_sum, Finset.sum_eq_single d]
  · exact MvPolynomial.homogeneousComponent_of_mem
      (swapXY_isHomogeneous (MvPolynomial.homogeneousComponent_isHomogeneous d p)) |>.trans
      (by simp)
  · intro k _ hkd
    rw [MvPolynomial.homogeneousComponent_of_mem
      (swapXY_isHomogeneous (MvPolynomial.homogeneousComponent_isHomogeneous k p))]
    exact ite_eq_right_iff.mpr fun h => absurd h.symm hkd
  · intro hd
    rw [MvPolynomial.homogeneousComponent_eq_zero d p (by
      by_contra hle
      exact hd (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_not_lt hle))))]
    simp

private lemma homogeneousComponent_det_etaTildePair (m : ℕ) :
    (HyperplaneArrangement.saitoMatrix (etaTildePair m)).det.totalDegree ≤ 8 * m + 4 ∧
      homogeneousComponent (8 * m + 4)
        (HyperplaneArrangement.saitoMatrix (etaTildePair m)).det =
        fPoly 0 m * swapXY (fPoly 1 m) - swapXY (fPoly 0 m) * fPoly 1 m := by
  rw [det_saitoMatrix_etaTildePair_eq_sub]
  have hd0 : (fTilde 0 m).totalDegree ≤ 4 * m + 1 := by
    simpa using totalDegree_fTilde_le 0 m
  have hd1 : (fTilde 1 m).totalDegree ≤ 4 * m + 3 := by
    simpa [ show 4 * m + 2 * 1 + 1 = 4 * m + 3 by omega ] using totalDegree_fTilde_le 1 m
  have hds0 : (swapXY (fTilde 0 m)).totalDegree ≤ 4 * m + 1 := totalDegree_swapXY_le hd0
  have hds1 : (swapXY (fTilde 1 m)).totalDegree ≤ 4 * m + 3 := totalDegree_swapXY_le hd1
  obtain ⟨hm1_deg, hm1_hom⟩ := homogeneousComponent_mul_of_totalDegree_le hd0 hds1
  obtain ⟨hm2_deg, hm2_hom⟩ := homogeneousComponent_mul_of_totalDegree_le hds0 hd1
  have hsum : (4 * m + 1) + (4 * m + 3) = 8 * m + 4 := by omega
  rw [hsum] at hm1_deg hm1_hom hm2_deg hm2_hom
  refine ⟨(MvPolynomial.totalDegree_sub _ _).trans (max_le hm1_deg hm2_deg), ?_⟩
  rw [map_sub, hm1_hom, hm2_hom, homogeneousComponent_swapXY, homogeneousComponent_swapXY]
  have hh0 : homogeneousComponent (4 * m + 1) (fTilde 0 m) = fPoly 0 m := by
    simpa using homogeneousComponent_fTilde_top 0 m
  have hh1 : homogeneousComponent (4 * m + 3) (fTilde 1 m) = fPoly 1 m := by
    simpa [show 4 * m + 2 * 1 + 1 = 4 * m + 3 by omega] using homogeneousComponent_fTilde_top 1 m
  rw [hh0, hh1]

/-- Coefficient of $x^{6m+3} y^{2m+1}$ in the leading Saito determinant
$f_0^m(x,y) f_1^m(y,x) - f_0^m(y,x) f_1^m(x,y)$ equals $-c_{m,0,m} c_{m,1,0}$. -/
theorem coeff_leading_saitoDet_catB2 (m : ℕ) :
    (fPoly 0 m * swapXY (fPoly 1 m) - swapXY (fPoly 0 m) * fPoly 1 m).coeff
        (expPair (6 * m + 3) (2 * m + 1)) =
      -coeffC m 0 m * coeffC m 1 0 := by
  rw [MvPolynomial.coeff_sub]
  -- First product: `fPoly 0 m * swapXY (fPoly 1 m)` has x-exponents `≤ (4m+1) + 2m = 6m+1 < 6m+3`
  have hfirst :
      (fPoly 0 m * swapXY (fPoly 1 m)).coeff (expPair (6 * m + 3) (2 * m + 1)) = 0 := by
    rw [fPoly_def, fPoly_def, map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun k₁ hk₁ => Finset.sum_eq_zero fun k₂ hk₂ => ?_
    have hk₁_le : k₁ ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₁)
    have hk₂_le : k₂ ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₂)
    have hsw : swapXY (MvPolynomial.C (coeffC m 1 k₂) *
          MvPolynomial.X 0 ^ (2 * (2 * m + 1) - 2 * k₂ + 1) *
          MvPolynomial.X 1 ^ (2 * k₂)) =
        MvPolynomial.C (coeffC m 1 k₂) * MvPolynomial.X 0 ^ (2 * k₂) *
          MvPolynomial.X 1 ^ (2 * (2 * m + 1) - 2 * k₂ + 1) := by
      simp only [map_mul, map_pow, swapXY_C, swapXY_X_zero, swapXY_X_one]
      ring
    rw [hsw]
    have hprod :
        (MvPolynomial.C (coeffC m 0 k₁) *
            MvPolynomial.X (0 : Fin 2) ^ (2 * (2 * m + 0) - 2 * k₁ + 1) *
            MvPolynomial.X 1 ^ (2 * k₁)) *
          (MvPolynomial.C (coeffC m 1 k₂) * MvPolynomial.X 0 ^ (2 * k₂) *
            MvPolynomial.X 1 ^ (2 * (2 * m + 1) - 2 * k₂ + 1)) =
        MvPolynomial.C (coeffC m 0 k₁ * coeffC m 1 k₂) *
          MvPolynomial.X 0 ^ ((2 * (2 * m + 0) - 2 * k₁ + 1) + 2 * k₂) *
          MvPolynomial.X 1 ^ (2 * k₁ + (2 * (2 * m + 1) - 2 * k₂ + 1)) := by
      rw [map_mul, pow_add, pow_add]
      ring
    rw [hprod, C_mul_X_pow_mul_X_pow_eq_monomial, MvPolynomial.coeff_monomial]
    rw [ite_eq_right_iff]
    intro heq
    have hx := (expPair_inj heq).1
    omega
  -- Second product: `swapXY (fPoly 0 m) * fPoly 1 m` hits `(6m+3, 2m+1)` iff `k₁ = m` and `k₂ = 0`
  have hsecond :
      (swapXY (fPoly 0 m) * fPoly 1 m).coeff (expPair (6 * m + 3) (2 * m + 1)) =
        coeffC m 0 m * coeffC m 1 0 := by
    rw [fPoly_def, fPoly_def, map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, MvPolynomial.coeff_sum]
    rw [Finset.sum_eq_single m]
    · rw [Finset.sum_eq_single 0]
      · have hsw : swapXY (MvPolynomial.C (coeffC m 0 m) *
              MvPolynomial.X 0 ^ (2 * (2 * m + 0) - 2 * m + 1) *
              MvPolynomial.X 1 ^ (2 * m)) =
            MvPolynomial.C (coeffC m 0 m) * MvPolynomial.X 0 ^ (2 * m) *
              MvPolynomial.X 1 ^ (2 * m + 1) := by
          have he : 2 * (2 * m + 0) - 2 * m + 1 = 2 * m + 1 := by omega
          rw [he]
          simp only [map_mul, map_pow, swapXY_C, swapXY_X_zero, swapXY_X_one]
          ring
        rw [hsw]
        have he2 : 2 * (2 * m + 1) - 2 * 0 + 1 = 4 * m + 3 := by omega
        rw [he2, mul_zero, pow_zero, mul_one]
        have hprod :
            (MvPolynomial.C (coeffC m 0 m) * MvPolynomial.X (0 : Fin 2) ^ (2 * m) *
                MvPolynomial.X 1 ^ (2 * m + 1)) *
              (MvPolynomial.C (coeffC m 1 0) * MvPolynomial.X 0 ^ (4 * m + 3)) =
            MvPolynomial.C (coeffC m 0 m * coeffC m 1 0) *
              MvPolynomial.X 0 ^ (6 * m + 3) * MvPolynomial.X 1 ^ (2 * m + 1) := by
          have hx : 6 * m + 3 = 2 * m + (4 * m + 3) := by omega
          rw [map_mul, hx, pow_add]
          ring
        rw [hprod, C_mul_X_pow_mul_X_pow_eq_monomial, MvPolynomial.coeff_monomial]
        simp
      · intro k₂ hk₂ hk₂0
        have hk₂_le : k₂ ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₂)
        have hsw : swapXY (MvPolynomial.C (coeffC m 0 m) *
              MvPolynomial.X 0 ^ (2 * (2 * m + 0) - 2 * m + 1) *
              MvPolynomial.X 1 ^ (2 * m)) =
            MvPolynomial.C (coeffC m 0 m) * MvPolynomial.X 0 ^ (2 * m) *
              MvPolynomial.X 1 ^ (2 * m + 1) := by
          have he : 2 * (2 * m + 0) - 2 * m + 1 = 2 * m + 1 := by omega
          rw [he]
          simp only [map_mul, map_pow, swapXY_C, swapXY_X_zero, swapXY_X_one]
          ring
        rw [hsw]
        have hprod :
            (MvPolynomial.C (coeffC m 0 m) * MvPolynomial.X (0 : Fin 2) ^ (2 * m) *
                MvPolynomial.X 1 ^ (2 * m + 1)) *
              (MvPolynomial.C (coeffC m 1 k₂) *
                MvPolynomial.X 0 ^ (2 * (2 * m + 1) - 2 * k₂ + 1) *
                MvPolynomial.X 1 ^ (2 * k₂)) =
            MvPolynomial.C (coeffC m 0 m * coeffC m 1 k₂) *
              MvPolynomial.X 0 ^ (2 * m + (2 * (2 * m + 1) - 2 * k₂ + 1)) *
              MvPolynomial.X 1 ^ ((2 * m + 1) + 2 * k₂) := by
          rw [map_mul, pow_add, pow_add]
          ring
        rw [hprod, C_mul_X_pow_mul_X_pow_eq_monomial, MvPolynomial.coeff_monomial,
          ite_eq_right_iff]
        intro heq
        have hy := (expPair_inj heq).2
        exact absurd (by omega : k₂ = 0) hk₂0
      · intro hnot
        exact (hnot (Finset.mem_range.mpr (Nat.zero_lt_succ m))).elim
    · intro k₁ hk₁ hk₁m
      have hk₁_le : k₁ ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₁)
      refine Finset.sum_eq_zero fun k₂ hk₂ => ?_
      have hk₂_le : k₂ ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₂)
      have hsw : swapXY (MvPolynomial.C (coeffC m 0 k₁) *
            MvPolynomial.X 0 ^ (2 * (2 * m + 0) - 2 * k₁ + 1) *
            MvPolynomial.X 1 ^ (2 * k₁)) =
          MvPolynomial.C (coeffC m 0 k₁) * MvPolynomial.X 0 ^ (2 * k₁) *
            MvPolynomial.X 1 ^ (2 * (2 * m + 0) - 2 * k₁ + 1) := by
        simp only [map_mul, map_pow, swapXY_C, swapXY_X_zero, swapXY_X_one]
        ring
      rw [hsw]
      have hprod :
          (MvPolynomial.C (coeffC m 0 k₁) * MvPolynomial.X (0 : Fin 2) ^ (2 * k₁) *
              MvPolynomial.X 1 ^ (2 * (2 * m + 0) - 2 * k₁ + 1)) *
            (MvPolynomial.C (coeffC m 1 k₂) *
              MvPolynomial.X 0 ^ (2 * (2 * m + 1) - 2 * k₂ + 1) *
              MvPolynomial.X 1 ^ (2 * k₂)) =
          MvPolynomial.C (coeffC m 0 k₁ * coeffC m 1 k₂) *
            MvPolynomial.X 0 ^ (2 * k₁ + (2 * (2 * m + 1) - 2 * k₂ + 1)) *
            MvPolynomial.X 1 ^ ((2 * (2 * m + 0) - 2 * k₁ + 1) + 2 * k₂) := by
        rw [map_mul, pow_add, pow_add]
        ring
      rw [hprod, C_mul_X_pow_mul_X_pow_eq_monomial, MvPolynomial.coeff_monomial,
        ite_eq_right_iff]
      intro heq
      have hx := (expPair_inj heq).1
      exact absurd (by omega : k₁ = m) hk₁m
    · intro hnot
      exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_self m))).elim
  rw [hfirst, hsecond]
  ring

private lemma deg_and_homog_descPoch_linear (α : Dual ℚ (Fin 2 → ℚ)) (a : ℚ) (n : ℕ) :
    (descPoch (HyperplaneArrangement.linearPoly α + MvPolynomial.C a) n).totalDegree ≤ n ∧
      homogeneousComponent n
        (descPoch (HyperplaneArrangement.linearPoly α + MvPolynomial.C a) n) =
        HyperplaneArrangement.linearPoly α ^ n := by
  induction n with
  | zero =>
    simp only [descPoch_zero, MvPolynomial.totalDegree_one, le_refl, pow_zero, true_and]
    change homogeneousComponent 0 (MvPolynomial.C 1) = 1
    rw [homogeneousComponent_C_eq]
    simp
  | succ n ih =>
    rw [descPoch_succ_right]
    have hlin_eq :
        HyperplaneArrangement.linearPoly α + MvPolynomial.C a -
            (n : MvPolynomial (Fin 2) ℚ) =
          HyperplaneArrangement.linearPoly α + MvPolynomial.C (a - n) := by
      simp only [← map_natCast (MvPolynomial.C : ℚ →+* MvPolynomial (Fin 2) ℚ),
        sub_eq_add_neg, add_assoc, ← map_neg, ← map_add]
    rw [hlin_eq]
    have hlin_deg :
        (HyperplaneArrangement.linearPoly α + MvPolynomial.C (a - (n : ℚ))).totalDegree ≤ 1 := by
      refine (MvPolynomial.totalDegree_add _ _).trans ?_
      refine max_le ?_ (by rw [MvPolynomial.totalDegree_C]; omega)
      by_cases hα : α = 0
      · simp [hα]
      · rw [HyperplaneArrangement.totalDegree_linearPoly_of_ne_zero hα]
    have hlin_hom :
        homogeneousComponent 1
          (HyperplaneArrangement.linearPoly α + MvPolynomial.C (a - (n : ℚ))) =
          HyperplaneArrangement.linearPoly α := by
      rw [map_add,
        MvPolynomial.homogeneousComponent_of_mem (HyperplaneArrangement.isHomogeneous_linearPoly α),
        homogeneousComponent_C_eq]
      simp
    obtain ⟨hd, hh⟩ := homogeneousComponent_mul_of_totalDegree_le ih.1 hlin_deg
    refine ⟨hd, ?_⟩
    rw [hh, ih.2, hlin_hom, pow_succ]

/-- Top homogeneous component of `catB2DefiningPoly m`:
$x^{2m+1} y^{2m+1} (x + y)^{2m+1} (x - y)^{2m+1}$. -/
theorem homogeneousComponent_catB2DefiningPoly (m : ℕ) :
    homogeneousComponent (8 * m + 4) (catB2DefiningPoly m) =
      MvPolynomial.X 0 ^ (2 * m + 1) * MvPolynomial.X 1 ^ (2 * m + 1) *
        (MvPolynomial.X 0 + MvPolynomial.X 1) ^ (2 * m + 1) *
        (MvPolynomial.X 0 - MvPolynomial.X 1) ^ (2 * m + 1) := by
  rw [catB2DefiningPoly_def]
  obtain ⟨hd0, hh0⟩ := deg_and_homog_descPoch_linear (catB2Form 0) (m : ℚ) (2 * m + 1)
  obtain ⟨hd1, hh1⟩ := deg_and_homog_descPoch_linear (catB2Form 1) (m : ℚ) (2 * m + 1)
  obtain ⟨hd2, hh2⟩ := deg_and_homog_descPoch_linear (catB2Form 2) (m : ℚ) (2 * m + 1)
  obtain ⟨hd3, hh3⟩ := deg_and_homog_descPoch_linear (catB2Form 3) (m : ℚ) (2 * m + 1)
  simp only [linearPoly_catB2Form_zero] at hd0 hh0
  simp only [linearPoly_catB2Form_one] at hd1 hh1
  simp only [linearPoly_catB2Form_two] at hd2 hh2
  simp only [linearPoly_catB2Form_three] at hd3 hh3
  obtain ⟨hdA, hhA⟩ := homogeneousComponent_mul_of_totalDegree_le hd0 hd1
  obtain ⟨hdB, hhB⟩ := homogeneousComponent_mul_of_totalDegree_le hdA hd2
  obtain ⟨_, hhC⟩ := homogeneousComponent_mul_of_totalDegree_le hdB hd3
  have hsum : (2 * m + 1) + (2 * m + 1) + (2 * m + 1) + (2 * m + 1) = 8 * m + 4 := by omega
  rw [← hsum, hhC, hhB, hhA, hh0, hh1, hh2, hh3]

/-- Coefficient of $x^{6m+3} y^{2m+1}$ in $\varphi = \mathrm{catB2DefiningPoly}\ m$ is $1$. -/
theorem coeff_catB2DefiningPoly_top (m : ℕ) :
    (catB2DefiningPoly m).coeff (expPair (6 * m + 3) (2 * m + 1)) = 1 := by
  have hdeg : (expPair (6 * m + 3) (2 * m + 1)).degree = 8 * m + 4 := by
    rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Finsupp.sum_fintype]
    · simp [Fin.sum_univ_two, expPair_apply_zero, expPair_apply_one]; omega
    · simp
  have hhom_coeff :
      (catB2DefiningPoly m).coeff (expPair (6 * m + 3) (2 * m + 1)) =
        (homogeneousComponent (8 * m + 4) (catB2DefiningPoly m)).coeff
          (expPair (6 * m + 3) (2 * m + 1)) := by
    simp [MvPolynomial.coeff_homogeneousComponent, hdeg]
  rw [hhom_coeff, homogeneousComponent_catB2DefiningPoly]
  have hdiff_sq :
      (MvPolynomial.X (R := ℚ) (0 : Fin 2)) ^ (2 * m + 1) * MvPolynomial.X 1 ^ (2 * m + 1) *
          (MvPolynomial.X 0 + MvPolynomial.X 1) ^ (2 * m + 1) *
          (MvPolynomial.X 0 - MvPolynomial.X 1) ^ (2 * m + 1) =
        MvPolynomial.X 0 ^ (2 * m + 1) * MvPolynomial.X 1 ^ (2 * m + 1) *
          (MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2) ^ (2 * m + 1) := by
    have hsq : ((MvPolynomial.X (R := ℚ) (0 : Fin 2) + MvPolynomial.X 1) *
        (MvPolynomial.X 0 - MvPolynomial.X 1)) = MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2 := by
      ring
    rw [mul_assoc (_ * _),
      ← mul_pow (MvPolynomial.X 0 + MvPolynomial.X 1) (MvPolynomial.X 0 - MvPolynomial.X 1), hsq]
  rw [hdiff_sq, sub_eq_add_neg, add_pow, Finset.mul_sum, MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single (2 * m + 1)]
  · simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one]
    have h1 :
        (MvPolynomial.X (R := ℚ) (0 : Fin 2)) ^ (2 * m + 1) * MvPolynomial.X 1 ^ (2 * m + 1) *
            ((MvPolynomial.X 0 ^ 2) ^ (2 * m + 1)) =
          MvPolynomial.C (1 : ℚ) * MvPolynomial.X 0 ^ (6 * m + 3) *
            MvPolynomial.X 1 ^ (2 * m + 1) := by
      have hx : 6 * m + 3 = (2 * m + 1) + 2 * (2 * m + 1) := by omega
      rw [map_one, one_mul, ← pow_mul, hx, pow_add]
      ring
    rw [h1, C_mul_X_pow_mul_X_pow_eq_monomial, MvPolynomial.coeff_monomial]
    simp
  · intro k hk hkne
    have hkle : k ≤ 2 * m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hterm :
        MvPolynomial.X (0 : Fin 2) ^ (2 * m + 1) * MvPolynomial.X 1 ^ (2 * m + 1) *
          ((MvPolynomial.X 0 ^ 2) ^ k * (-MvPolynomial.X 1 ^ 2) ^ (2 * m + 1 - k) *
            ((2 * m + 1).choose k : MvPolynomial (Fin 2) ℚ)) =
          MvPolynomial.C ((-1 : ℚ) ^ (2 * m + 1 - k) * ((2 * m + 1).choose k : ℚ)) *
            MvPolynomial.X 0 ^ ((2 * m + 1) + 2 * k) *
            MvPolynomial.X 1 ^ ((2 * m + 1) + 2 * (2 * m + 1 - k)) := by
      have hneg : (-MvPolynomial.X (1 : Fin 2) ^ 2) ^ (2 * m + 1 - k) =
          MvPolynomial.C ((-1 : ℚ) ^ (2 * m + 1 - k)) *
            MvPolynomial.X 1 ^ (2 * (2 * m + 1 - k)) := by
        rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul, map_pow, map_neg, map_one]
      rw [hneg, ← pow_mul, ← map_natCast (MvPolynomial.C : ℚ →+* MvPolynomial (Fin 2) ℚ), map_mul,
        pow_add, pow_add]
      ring
    rw [hterm, C_mul_X_pow_mul_X_pow_eq_monomial, MvPolynomial.coeff_monomial, ite_eq_right_iff]
    intro heq
    have hx := (expPair_inj heq).1
    exact absurd (by omega : k = 2 * m + 1) hkne
  · intro hnot
    exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_self (2 * m + 1)))).elim

/-- Conditional Saito determinant formula:
if $\widetilde{\eta_0^m}, \widetilde{\eta_1^m} \in D(\mathrm{Cat}(B_2, m))$, then
$|\mathrm{M}(\widetilde{\eta_0^m}, \widetilde{\eta_1^m})| = C \varphi$ with
$C = -c_{m,0,m} c_{m,1,0} \ne 0$. -/
theorem det_saitoMatrix_etaTilde_of_mem {m : ℕ}
    (h0 : etaTilde 0 m ∈ HyperplaneArrangement.logDerAffineSubmodule (catB2 m))
    (h1 : etaTilde 1 m ∈ HyperplaneArrangement.logDerAffineSubmodule (catB2 m)) :
    (HyperplaneArrangement.saitoMatrix (etaTildePair m)).det =
      MvPolynomial.C (-coeffC m 0 m * coeffC m 1 0) * catB2DefiningPoly m := by
  have hθ : ∀ j : Fin 2,
      etaTildePair m j ∈ HyperplaneArrangement.logDerAffineMultiSubmodule (catB2 m) 1 := by
    intro j
    rw [← HyperplaneArrangement.logDerAffineSubmodule_def]
    fin_cases j
    · change etaTildePair m 0 ∈ HyperplaneArrangement.logDerAffineSubmodule (catB2 m)
      rwa [etaTildePair_zero]
    · change etaTildePair m 1 ∈ HyperplaneArrangement.logDerAffineSubmodule (catB2 m)
      rwa [etaTildePair_one]
  obtain ⟨q, hq⟩ := HyperplaneArrangement.affineMultiDefiningPoly_dvd_det_saitoMatrix
    (isNonzeroAffine_catB2 m) (pairwiseNonAssocAffine_catB2 m) hθ
  rw [affineMultiDefiningPoly_catB2_eq] at hq
  obtain ⟨hdet_deg, hdet_hom⟩ := homogeneousComponent_det_etaTildePair m
  have hlead_ne : fPoly 0 m * swapXY (fPoly 1 m) - swapXY (fPoly 0 m) * fPoly 1 m ≠ 0 := by
    intro hz
    have hc := coeff_leading_saitoDet_catB2 m
    have hz_coeff :
        (fPoly 0 m * swapXY (fPoly 1 m) - swapXY (fPoly 0 m) * fPoly 1 m).coeff
          (expPair (6 * m + 3) (2 * m + 1)) = 0 := by
      simp [hz]
    rw [hz_coeff] at hc
    exact coeffC_0_m_mul_coeffC_1_0_ne_zero m (by linarith)
  have hdet_ne : (HyperplaneArrangement.saitoMatrix (etaTildePair m)).det ≠ 0 := by
    intro hz
    rw [hz, map_zero] at hdet_hom
    exact hlead_ne hdet_hom.symm
  have hq_ne : q ≠ 0 := fun hz => hdet_ne (by simp [hq, hz])
  have hφ_ne : catB2DefiningPoly m ≠ 0 := by
    rw [← affineMultiDefiningPoly_catB2_eq]
    exact HyperplaneArrangement.affineMultiDefiningPoly_ne_zero (isNonzeroAffine_catB2 m) 1
  have hdeg_mul := MvPolynomial.totalDegree_mul_of_isDomain hφ_ne hq_ne
  rw [← hq, totalDegree_catB2DefiningPoly] at hdeg_mul
  have hq_deg : q.totalDegree = 0 := by omega
  have hq_C : q = MvPolynomial.C (q.coeff 0) :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hq_deg
  rw [hq_C, mul_comm] at hq
  have hhom_eq := congrArg (homogeneousComponent (8 * m + 4)) hq
  rw [hdet_hom] at hhom_eq
  have hC_deg : (MvPolynomial.C (q.coeff 0) : MvPolynomial (Fin 2) ℚ).totalDegree ≤ 0 := by
    rw [MvPolynomial.totalDegree_C]
  have hφ_deg : (catB2DefiningPoly m).totalDegree ≤ 8 * m + 4 :=
    (totalDegree_catB2DefiningPoly m).le
  obtain ⟨_, hmul_hom⟩ := homogeneousComponent_mul_of_totalDegree_le hC_deg hφ_deg
  simp only [zero_add] at hmul_hom
  have hC_hom :
      homogeneousComponent 0 (MvPolynomial.C (q.coeff 0) : MvPolynomial (Fin 2) ℚ) =
        MvPolynomial.C (q.coeff 0) := by
    rw [homogeneousComponent_C_eq]
    simp
  rw [hmul_hom, hC_hom] at hhom_eq
  have hcoeff :
      (fPoly 0 m * swapXY (fPoly 1 m) - swapXY (fPoly 0 m) * fPoly 1 m).coeff
          (expPair (6 * m + 3) (2 * m + 1)) =
        (MvPolynomial.C (q.coeff 0) *
          homogeneousComponent (8 * m + 4) (catB2DefiningPoly m)).coeff
          (expPair (6 * m + 3) (2 * m + 1)) :=
    congrArg (fun p : MvPolynomial (Fin 2) ℚ => p.coeff (expPair (6 * m + 3) (2 * m + 1))) hhom_eq
  have hdeg_exp : (expPair (6 * m + 3) (2 * m + 1)).degree = 8 * m + 4 := by
    rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Finsupp.sum_fintype]
    · simp [Fin.sum_univ_two, expPair_apply_zero, expPair_apply_one]; omega
    · simp
  have hhom_top :
      (homogeneousComponent (8 * m + 4) (catB2DefiningPoly m)).coeff
          (expPair (6 * m + 3) (2 * m + 1)) = 1 := by
    rw [MvPolynomial.coeff_homogeneousComponent]
    simp [hdeg_exp, coeff_catB2DefiningPoly_top]
  rw [coeff_leading_saitoDet_catB2, MvPolynomial.coeff_C_mul, hhom_top, mul_one] at hcoeff
  rw [hq, ← hcoeff]

/-- Conditional Saito basis construction:
if $\widetilde{\eta_0^m}, \widetilde{\eta_1^m} \in D(\mathrm{Cat}(B_2, m))$, then
$\widetilde{\eta_0^m}$ and $\widetilde{\eta_1^m}$ form a $\mathbb{Q}[x, y]$-basis for
$D(\mathrm{Cat}(B_2, m))$. -/
def catB2BasisOfMem {m : ℕ}
    (h0 : etaTilde 0 m ∈ HyperplaneArrangement.logDerAffineSubmodule (catB2 m))
    (h1 : etaTilde 1 m ∈ HyperplaneArrangement.logDerAffineSubmodule (catB2 m)) :
    Module.Basis (Fin 2) (MvPolynomial (Fin 2) ℚ)
      (HyperplaneArrangement.logDerAffineSubmodule (catB2 m)) :=
  (HyperplaneArrangement.affineMultiSaitoBasis (isNonzeroAffine_catB2 m)
    (pairwiseNonAssocAffine_catB2 m)
    (θ := etaTildePair m)
    (fun j => by
      rw [← HyperplaneArrangement.logDerAffineSubmodule_def]
      fin_cases j
      · change etaTildePair m 0 ∈ HyperplaneArrangement.logDerAffineSubmodule (catB2 m)
        rwa [etaTildePair_zero]
      · change etaTildePair m 1 ∈ HyperplaneArrangement.logDerAffineSubmodule (catB2 m)
        rwa [etaTildePair_one])
    (by
      have hne : -coeffC m 0 m * coeffC m 1 0 ≠ 0 := by
        have h := coeffC_0_m_mul_coeffC_1_0_ne_zero m
        intro hz
        exact h (by linarith)
      refine ⟨Units.map (MvPolynomial.C : ℚ →+* MvPolynomial (Fin 2) ℚ).toMonoidHom
        (Units.mk0 _ hne)⁻¹, ?_⟩
      rw [det_saitoMatrix_etaTilde_of_mem h0 h1, affineMultiDefiningPoly_catB2_eq]
      change MvPolynomial.C (-coeffC m 0 m * coeffC m 1 0) * catB2DefiningPoly m *
          MvPolynomial.C (-coeffC m 0 m * coeffC m 1 0)⁻¹ = catB2DefiningPoly m
      calc
        MvPolynomial.C (-coeffC m 0 m * coeffC m 1 0) * catB2DefiningPoly m *
            MvPolynomial.C (-coeffC m 0 m * coeffC m 1 0)⁻¹
          = (MvPolynomial.C (-coeffC m 0 m * coeffC m 1 0) *
              MvPolynomial.C (-coeffC m 0 m * coeffC m 1 0)⁻¹) * catB2DefiningPoly m := by ring
        _ = MvPolynomial.C ((-coeffC m 0 m * coeffC m 1 0) *
              (-coeffC m 0 m * coeffC m 1 0)⁻¹) * catB2DefiningPoly m := by rw [← map_mul]
        _ = catB2DefiningPoly m := by rw [mul_inv_cancel₀ hne, map_one, one_mul])).map
    (LinearEquiv.ofEq _ _ (HyperplaneArrangement.logDerAffineSubmodule_def (catB2 m)).symm)

@[simp]
theorem catB2BasisOfMem_apply {m : ℕ}
    (h0 : etaTilde 0 m ∈ HyperplaneArrangement.logDerAffineSubmodule (catB2 m))
    (h1 : etaTilde 1 m ∈ HyperplaneArrangement.logDerAffineSubmodule (catB2 m)) (j : Fin 2) :
    ((catB2BasisOfMem h0 h1 j : HyperplaneArrangement.logDerAffineSubmodule (catB2 m)) :
      Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ)) = etaTildePair m j := by
  rw [catB2BasisOfMem, Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply]
  exact HyperplaneArrangement.affineMultiSaitoBasis_apply _ _ _ _ j

/-! ### 4. Repaired parity of $\widetilde{f_i^m}(y, x)$ and erratum counterexample -/

/-- Parity of $\widetilde{f_i^m}(y, x)$ in $x$:
$\widetilde{f_i^m}(y, x)$ is even in $x$ (since $\widetilde{f_i^m}(x, y)$ is even in its
second argument). -/
theorem swapXY_fTilde_neg_X (i m : ℕ) :
    MvPolynomial.aeval ![-MvPolynomial.X 0, MvPolynomial.X 1] (swapXY (fTilde i m)) =
      swapXY (fTilde i m) := by
  have halg :
      (MvPolynomial.aeval ![-MvPolynomial.X 0, MvPolynomial.X 1]).comp swapXY.toAlgHom =
        swapXY.toAlgHom.comp (MvPolynomial.aeval ![MvPolynomial.X 0, -MvPolynomial.X 1]) := by
    apply MvPolynomial.algHom_ext
    intro j
    fin_cases j <;> simp
  have happ :
      MvPolynomial.aeval ![-MvPolynomial.X 0, MvPolynomial.X 1] (swapXY (fTilde i m)) =
        swapXY (MvPolynomial.aeval ![MvPolynomial.X 0, -MvPolynomial.X 1] (fTilde i m)) :=
    AlgHom.congr_fun halg (fTilde i m)
  rw [happ, fTilde_neg_Y]

/-- Parity of $\widetilde{f_i^m}(y, x)$ in $y$:
$\widetilde{f_i^m}(y, x)$ is odd in $y$ (since $\widetilde{f_i^m}(x, y)$ is odd in its
first argument). -/
theorem swapXY_fTilde_neg_Y (i m : ℕ) :
    MvPolynomial.aeval ![MvPolynomial.X 0, -MvPolynomial.X 1] (swapXY (fTilde i m)) =
      -swapXY (fTilde i m) := by
  have halg :
      (MvPolynomial.aeval ![MvPolynomial.X 0, -MvPolynomial.X 1]).comp swapXY.toAlgHom =
        swapXY.toAlgHom.comp (MvPolynomial.aeval ![-MvPolynomial.X 0, MvPolynomial.X 1]) := by
    apply MvPolynomial.algHom_ext
    intro j
    fin_cases j <;> simp
  have happ :
      MvPolynomial.aeval ![MvPolynomial.X 0, -MvPolynomial.X 1] (swapXY (fTilde i m)) =
        swapXY (MvPolynomial.aeval ![-MvPolynomial.X 0, MvPolynomial.X 1] (fTilde i m)) :=
    AlgHom.congr_fun halg (fTilde i m)
  rw [happ, fTilde_neg_X, map_neg]

/-- Explicit counterexample showing that $\widetilde{f_i^m}(y, x)$ is not odd in $x$ in general:
at $(i, m) = (0, 0)$ and $(x, y) = (1, 1)$, $\widetilde{f_0^0}(y, x) = y$ evaluates to $1 \ne -1$
under $x \mapsto -x$. -/
theorem swapXY_fTilde_not_odd_in_X :
    MvPolynomial.eval ![1, 1]
      (MvPolynomial.aeval ![-MvPolynomial.X 0, MvPolynomial.X 1] (swapXY (fTilde 0 0))) ≠
      -MvPolynomial.eval ![1, 1] (swapXY (fTilde 0 0)) := by
  have hf00 : fTilde 0 0 = MvPolynomial.X 0 := by
    rw [fTilde_def, Finset.sum_range_one]
    have hc00 : coeffC 0 0 0 = 1 := by
      rw [coeffC_def]
      norm_num [descPoch_one]
    simp [hc00]
  rw [hf00, swapXY_X_zero]
  norm_num

/-! ### 5. Unconditional membership $\widetilde{\eta_i^m} \in D(\mathrm{Cat}(B_2, m))$ and
Saito basis -/

private lemma descPoch_Y_add_m_dvd_swapXY_fTilde (i m : ℕ) :
    descPoch (MvPolynomial.X (1 : Fin 2) + MvPolynomial.C (m : ℚ)) (2 * m + 1) ∣
      swapXY (fTilde i m) := by
  have hdvd := map_dvd swapXY (descPoch_X_add_m_dvd_fTilde i m)
  have hmap :
      swapXY (descPoch (MvPolynomial.X (0 : Fin 2) + MvPolynomial.C (m : ℚ)) (2 * m + 1)) =
        descPoch (MvPolynomial.X (1 : Fin 2) + MvPolynomial.C (m : ℚ)) (2 * m + 1) := by
    change swapXY.toAlgHom.toRingHom _ = _
    rw [descPoch_map]
    simp
  rwa [hmap] at hdvd

private lemma affinePoly_catB2_dvd_descPoch (m : ℕ) (r : Fin 4) (j : Fin (2 * m + 1)) :
    HyperplaneArrangement.affinePoly (catB2 m (r, j)) ∣
      descPoch (HyperplaneArrangement.linearPoly (catB2Form r) + MvPolynomial.C (m : ℚ))
        (2 * m + 1) := by
  rw [← prod_affinePoly_catB2_row]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_univ j)

/-- Logarithmic tangency of $\widetilde{\eta_i^m}$ along $\mathrm{Cat}(B_2, m)$:
for all $i, m \in \mathbb{N}$, $\widetilde{\eta_i^m} \in D(\mathrm{Cat}(B_2, m))$. -/
theorem etaTilde_mem_logDerAffineSubmodule (i m : ℕ) :
    etaTilde i m ∈ HyperplaneArrangement.logDerAffineSubmodule (catB2 m) := by
  rw [HyperplaneArrangement.mem_logDerAffineSubmodule_iff]
  rintro ⟨r, j⟩
  rw [HyperplaneArrangement.deriv_apply_affinePoly, catB2_def]
  dsimp only
  fin_cases r
  · have hfactor := affinePoly_catB2_dvd_descPoch m 0 j
    rw [linearPoly_catB2Form_zero] at hfactor
    change HyperplaneArrangement.affinePoly (catB2 m (0, j)) ∣
      etaTilde i m (HyperplaneArrangement.linearPoly (catB2Form 0))
    rw [linearPoly_catB2Form_zero, etaTilde_X_zero]
    exact hfactor.trans (descPoch_X_add_m_dvd_fTilde i m)
  · have hfactor := affinePoly_catB2_dvd_descPoch m 1 j
    rw [linearPoly_catB2Form_one] at hfactor
    change HyperplaneArrangement.affinePoly (catB2 m (1, j)) ∣
      etaTilde i m (HyperplaneArrangement.linearPoly (catB2Form 1))
    rw [linearPoly_catB2Form_one, etaTilde_X_one]
    exact hfactor.trans (descPoch_Y_add_m_dvd_swapXY_fTilde i m)
  · have hfactor := affinePoly_catB2_dvd_descPoch m 2 j
    rw [linearPoly_catB2Form_two] at hfactor
    change HyperplaneArrangement.affinePoly (catB2 m (2, j)) ∣
      etaTilde i m (HyperplaneArrangement.linearPoly (catB2Form 2))
    rw [linearPoly_catB2Form_two, map_add, etaTilde_X_zero, etaTilde_X_one]
    exact hfactor.trans (descPoch_add_dvd_fTilde_add_swapXY i m)
  · have hfactor := affinePoly_catB2_dvd_descPoch m 3 j
    rw [linearPoly_catB2Form_three] at hfactor
    change HyperplaneArrangement.affinePoly (catB2 m (3, j)) ∣
      etaTilde i m (HyperplaneArrangement.linearPoly (catB2Form 3))
    rw [linearPoly_catB2Form_three, map_sub, etaTilde_X_zero, etaTilde_X_one]
    exact hfactor.trans (descPoch_sub_dvd_fTilde_sub_swapXY i m)

/-- Unconditional Saito determinant formula for $\mathrm{Cat}(B_2, m)$:
$|\mathrm{M}(\widetilde{\eta_0^m}, \widetilde{\eta_1^m})| =
(-c_{m,0,m} c_{m,1,0}) \varphi$. -/
theorem det_saitoMatrix_etaTilde (m : ℕ) :
    (HyperplaneArrangement.saitoMatrix (etaTildePair m)).det =
      MvPolynomial.C (-coeffC m 0 m * coeffC m 1 0) * catB2DefiningPoly m :=
  det_saitoMatrix_etaTilde_of_mem (etaTilde_mem_logDerAffineSubmodule 0 m)
    (etaTilde_mem_logDerAffineSubmodule 1 m)

/-- Saito basis for $\mathrm{Cat}(B_2, m)$:
for every $m \in \mathbb{N}$, $\widetilde{\eta_0^m}$ and $\widetilde{\eta_1^m}$ form a
$\mathbb{Q}[x, y]$-module basis for $D(\mathrm{Cat}(B_2, m))$. -/
def catB2Basis (m : ℕ) :
    Module.Basis (Fin 2) (MvPolynomial (Fin 2) ℚ)
      (HyperplaneArrangement.logDerAffineSubmodule (catB2 m)) :=
  catB2BasisOfMem (etaTilde_mem_logDerAffineSubmodule 0 m)
    (etaTilde_mem_logDerAffineSubmodule 1 m)

@[simp]
theorem catB2Basis_apply (m : ℕ) (j : Fin 2) :
    ((catB2Basis m j : HyperplaneArrangement.logDerAffineSubmodule (catB2 m)) :
      Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ)) = etaTildePair m j := by
  simp [catB2Basis]

/-- First basis element of `catB2Basis m` equals $\widetilde{\eta_0^m}$. -/
theorem catB2Basis_zero (m : ℕ) :
    ((catB2Basis m 0 : HyperplaneArrangement.logDerAffineSubmodule (catB2 m)) :
      Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ)) = etaTilde 0 m := by
  simp

/-- Second basis element of `catB2Basis m` equals $\widetilde{\eta_1^m}$. -/
theorem catB2Basis_one (m : ℕ) :
    ((catB2Basis m 1 : HyperplaneArrangement.logDerAffineSubmodule (catB2 m)) :
      Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ)) = etaTilde 1 m := by
  simp

/-- Span formulation of the Saito basis for $\mathrm{Cat}(B_2, m)$:
$D(\mathrm{Cat}(B_2, m)) = \mathbb{Q}[x, y] \widetilde{\eta_0^m} +
\mathbb{Q}[x, y] \widetilde{\eta_1^m}$. -/
theorem span_etaTilde_eq_logDerAffineSubmodule (m : ℕ) :
    Submodule.span (MvPolynomial (Fin 2) ℚ) (Set.range (etaTildePair m)) =
      HyperplaneArrangement.logDerAffineSubmodule (catB2 m) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    fin_cases j
    · exact etaTilde_mem_logDerAffineSubmodule 0 m
    · exact etaTilde_mem_logDerAffineSubmodule 1 m
  · intro η hη
    have hmem : (⟨η, hη⟩ : HyperplaneArrangement.logDerAffineSubmodule (catB2 m)) ∈
        Submodule.span (MvPolynomial (Fin 2) ℚ) (Set.range (catB2Basis m)) := by
      rw [(catB2Basis m).span_eq]
      trivial
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (MvPolynomial (Fin 2) ℚ)).mp hmem
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨c, ?_⟩
    have hval := congrArg Subtype.val hc
    simpa [Submodule.coe_sum] using hval

/-! ### 6. Intended-domain non-vacuity sanity check ($m = 1$: $12$ non-central hyperplanes) -/

/-- Explicit intended-domain sanity witness at $m = 1$: $\mathrm{Cat}(B_2, 1)$ consists of
$12$ pairwise non-associated affine hyperplanes, is genuinely non-central (e.g., $(0, 0)$ does not
lie on $x + 1 = 0$), and admits $(\widetilde{\eta_0^1}, \widetilde{\eta_1^1})$ as a free
$\mathbb{Q}[x, y]$-basis of $D(\mathrm{Cat}(B_2, 1))$ with nonzero Saito determinant of
degree $12$. -/
theorem nonvacuity_catB2_one :
    Fintype.card (Fin 4 × Fin (2 * 1 + 1)) = 12 ∧
      MvPolynomial.eval ![0, 0] (HyperplaneArrangement.affinePoly (catB2 1 (0, 0))) ≠ 0 ∧
      (catB2DefiningPoly 1).totalDegree = 12 ∧
      (HyperplaneArrangement.saitoMatrix (etaTildePair 1)).det ≠ 0 ∧
      Submodule.span (MvPolynomial (Fin 2) ℚ) (Set.range (etaTildePair 1)) =
        HyperplaneArrangement.logDerAffineSubmodule (catB2 1) := by
  refine ⟨by decide, ?_, totalDegree_catB2DefiningPoly 1, ?_,
    span_etaTilde_eq_logDerAffineSubmodule 1⟩
  · rw [HyperplaneArrangement.eval_affinePoly, catB2_def]
    simp [catB2Form]
  · rw [det_saitoMatrix_etaTilde 1]
    have hne1 : MvPolynomial.C (-coeffC 1 0 1 * coeffC 1 1 0) ≠
        (0 : MvPolynomial (Fin 2) ℚ) := by
      rw [Ne, MvPolynomial.C_eq_zero]
      have h := coeffC_0_m_mul_coeffC_1_0_ne_zero 1
      intro hz
      exact h (by linarith)
    have hne2 : catB2DefiningPoly 1 ≠ 0 := by
      rw [← affineMultiDefiningPoly_catB2_eq]
      exact HyperplaneArrangement.affineMultiDefiningPoly_ne_zero (isNonzeroAffine_catB2 1) 1
    exact mul_ne_zero hne1 hne2

end

end Papers.arxiv_2311_09045

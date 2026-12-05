module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitrios Chatzakos, Gergely Harcos, Ikuya
   Kaneko, "The Prime Geodesic Theorem in Arithmetic Progressions", arXiv:2309.04186 (v1),
   https://arxiv.org/abs/2309.04186v1 (DOI: https://doi.org/10.1093/imrn/rnae198). Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import PaperLib.NumberTheory.QuadraticOrder.RealClassNumber
public import Mathlib.Algebra.Group.Conj
public import Mathlib.Data.Int.ModEq
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
public import TauCeti.NumberTheory.BinaryQuadraticForm.OfMatrix
public import TauCeti.NumberTheory.BinaryQuadraticForm.Stabilizer

import PaperLib.NumberTheory.QuadraticOrder.PellUnits.OrderUnits
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.GroupAction.OrbitRelQuotient
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ConjAct
import TauCeti.NumberTheory.BinaryQuadraticForm.FiniteClasses

/-!
# Hyperbolic Conjugacy Classes of `PSL(2, ℤ)` and Sarnak's Bijection

This module formalizes the hyperbolic conjugacy classes of `PSL(2, ℤ)`, primitive hyperbolic
roots, the von Mangoldt geodesic weight `Λ_Γ(P) = log N(P₀)`, Sarnak's bijection between
hyperbolic conjugacy classes of positive trace `t ≥ 3` and `SL(2, ℤ)`-proper equivalence classes of
primitive indefinite binary quadratic forms of discriminants `d > 0` satisfying `t² - d u² = 4`,
and the resulting analytic class number identity for `Ψ_Γ(x; p, a)`.

## Main declarations

- `PSL2Z`, `posTrace`, `IsHyperbolic`,
  `Papers.arxiv_2309_04186.geodesicNorm`, `Papers.arxiv_2309_04186.posTraceClass`,
  `Papers.arxiv_2309_04186.IsHyperbolicClass`, `Papers.arxiv_2309_04186.geodesicNormClass`.
- `IsPrimitiveHyperbolic`, `existsUnique_primitiveRoot`,
  `Papers.arxiv_2309_04186.primitiveRoot`, `Papers.arxiv_2309_04186.primitiveExponent`,
  `geodesicNorm_pow`, `geodesicNorm_primitiveRoot_eq`,
  `Papers.arxiv_2309_04186.vonMangoldt`, `Papers.arxiv_2309_04186.vonMangoldtClass`.
- `pellDiscriminants`, `hyperbolicClassesOfTraceEquiv`,
  `Papers.arxiv_2309_04186.geodesicNorm_le_iff_trace_le`, `Papers.arxiv_2309_04186.psiGamma`,
  `Papers.arxiv_2309_04186.psiGamma_eq_sum_narrowClassNumber_mul_log`,
  `Papers.arxiv_2309_04186.psiGamma_eq_sum_LFunction_one`.

## Source correspondence

- arXiv:2309.04186v1: Section 1.2 and Section 2 (Eq. (2.1)).
-/

public section

namespace Papers.arxiv_2309_04186

open Matrix MulAction
open scoped MatrixGroups

/-! ### Section 1: `PSL(2, ℤ)`, Positive Trace, Hyperbolic Elements, and Geodesic Norm -/

/-- The modular group `PSL(2, ℤ) = SL(2, ℤ) / {±I}`. -/
abbrev PSL2Z : Type := Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℤ

private lemma mk_neg_eq_mk (M : SL(2, ℤ)) :
    (QuotientGroup.mk (-M) : PSL2Z) = QuotientGroup.mk M := by
  symm; rw [QuotientGroup.eq, SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one]
  right; rw [mul_neg, inv_mul_cancel]

private lemma eq_or_eq_neg_of_mk_eq {M N : SL(2, ℤ)}
    (h : (QuotientGroup.mk M : PSL2Z) = QuotientGroup.mk N) : N = M ∨ N = -M := by
  rw [QuotientGroup.eq, SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one] at h
  rcases h with h | h
  · left; calc N = M * (M⁻¹ * N) := by rw [← mul_assoc, mul_inv_cancel, one_mul]
      _ = M := by rw [h, mul_one]
  · right; calc N = M * (M⁻¹ * N) := by rw [← mul_assoc, mul_inv_cancel, one_mul]
      _ = -M := by rw [h, mul_neg, mul_one]

/-- The positive trace `|tr(M)| ∈ ℕ` of an element `P ∈ PSL(2, ℤ)`. -/
@[expose] def posTrace (P : PSL2Z) : ℕ :=
  Quotient.liftOn P (fun M : SL(2, ℤ) ↦ (M : Matrix (Fin 2) (Fin 2) ℤ).trace.natAbs) <| by
    intro M N hMN
    rcases eq_or_eq_neg_of_mk_eq (Quotient.sound hMN) with rfl | rfl
    · rfl
    · simp [SpecialLinearGroup.coe_neg]

/-- Evaluation of `posTrace` on a quotient representative `QuotientGroup.mk M`. -/
@[simp]
lemma posTrace_mk (M : SL(2, ℤ)) :
    posTrace (QuotientGroup.mk M) = (M : Matrix (Fin 2) (Fin 2) ℤ).trace.natAbs := rfl

/-- Positive trace is invariant under inversion in `PSL(2, ℤ)`. -/
@[simp]
lemma posTrace_inv (P : PSL2Z) : posTrace P⁻¹ = posTrace P := by
  obtain ⟨M, rfl⟩ := QuotientGroup.mk_surjective P
  change posTrace (QuotientGroup.mk M⁻¹) = posTrace (QuotientGroup.mk M)
  simp only [posTrace_mk, SpecialLinearGroup.coe_inv]
  rw [Matrix.adjugate_fin_two, Matrix.trace_fin_two_of, Matrix.trace_fin_two, add_comm]

/-- Positive trace is invariant under conjugation in `PSL(2, ℤ)`. -/
@[simp]
lemma posTrace_conj (g P : PSL2Z) : posTrace (g * P * g⁻¹) = posTrace P := by
  obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective g
  obtain ⟨M, rfl⟩ := QuotientGroup.mk_surjective P
  change posTrace (QuotientGroup.mk (γ * M * γ⁻¹)) = posTrace (QuotientGroup.mk M)
  simp only [posTrace_mk, SpecialLinearGroup.trace_mul_mul_inv]

/-- Every `P ∈ PSL(2, ℤ)` lifts to an `M ∈ SL(2, ℤ)` whose matrix trace equals `posTrace P`. -/
lemma exists_lift_trace_eq_posTrace (P : PSL2Z) :
    ∃ M : SL(2, ℤ), QuotientGroup.mk M = P ∧
      (M : Matrix (Fin 2) (Fin 2) ℤ).trace = (posTrace P : ℤ) := by
  obtain ⟨M, rfl⟩ := QuotientGroup.mk_surjective P
  by_cases htr : 0 ≤ (M : Matrix (Fin 2) (Fin 2) ℤ).trace
  · exact ⟨M, rfl, (Int.natAbs_of_nonneg htr).symm⟩
  · refine ⟨-M, mk_neg_eq_mk M, ?_⟩
    rw [SpecialLinearGroup.coe_neg, Matrix.trace_neg, posTrace_mk]; omega

/-- An element `P ∈ PSL(2, ℤ)` with `0 < posTrace P` has a unique positive-trace lift. -/
lemma eq_of_mk_eq_of_trace_pos {M N : SL(2, ℤ)}
    (hmk : (QuotientGroup.mk M : PSL2Z) = QuotientGroup.mk N)
    (hM : 0 < (M : Matrix (Fin 2) (Fin 2) ℤ).trace)
    (hN : 0 < (N : Matrix (Fin 2) (Fin 2) ℤ).trace) : M = N := by
  rcases eq_or_eq_neg_of_mk_eq hmk with rfl | rfl
  · rfl
  · rw [SpecialLinearGroup.coe_neg, Matrix.trace_neg] at hN; omega

/-- An element `P ∈ PSL(2, ℤ)` is hyperbolic if its positive trace strictly exceeds `2`. -/
@[expose] def IsHyperbolic (P : PSL2Z) : Prop := 2 < posTrace P

/-- Decidability of `IsHyperbolic`. -/
instance instDecidableIsHyperbolic (P : PSL2Z) : Decidable (IsHyperbolic P) :=
  inferInstanceAs (Decidable (2 < posTrace P))

/-- Definitional characterization of `IsHyperbolic`. -/
@[simp, grind =]
lemma isHyperbolic_iff {P : PSL2Z} : IsHyperbolic P ↔ 2 < posTrace P := Iff.rfl

/-- Conjugation preserves hyperbolicity in `PSL(2, ℤ)`. -/
lemma isHyperbolic_conj (g : PSL2Z) {P : PSL2Z} (h : IsHyperbolic P) :
    IsHyperbolic (g * P * g⁻¹) := by simpa [isHyperbolic_iff, posTrace_conj] using h

/-- Inversion preserves hyperbolicity in `PSL(2, ℤ)`. -/
lemma isHyperbolic_inv {P : PSL2Z} (h : IsHyperbolic P) : IsHyperbolic P⁻¹ := by
  simpa [isHyperbolic_iff, posTrace_inv] using h

/-- Negative witness for `IsHyperbolic`: the identity `1 ∈ PSL(2, ℤ)` has trace `2`. -/
lemma not_isHyperbolic_one : ¬ IsHyperbolic (1 : PSL2Z) := by
  change ¬ IsHyperbolic (QuotientGroup.mk (1 : SL(2, ℤ)))
  rw [isHyperbolic_iff, posTrace_mk, SpecialLinearGroup.coe_one, Matrix.trace_one,
    Fintype.card_fin]
  decide

/-- The hyperbolic norm `N(P) = ((t + √(t² - 4)) / 2)²` of `P ∈ PSL(2, ℤ)`. -/
@[expose] noncomputable def geodesicNorm (P : PSL2Z) : ℝ :=
  (((posTrace P : ℝ) + Real.sqrt ((posTrace P : ℝ) ^ 2 - 4)) / 2) ^ 2

/-- Definitional unfolding of `geodesicNorm`. -/
lemma geodesicNorm_def (P : PSL2Z) :
    geodesicNorm P = (((posTrace P : ℝ) + Real.sqrt ((posTrace P : ℝ) ^ 2 - 4)) / 2) ^ 2 := rfl

/-- The geodesic norm is invariant under conjugation in `PSL(2, ℤ)`. -/
@[simp]
lemma geodesicNorm_conj (g P : PSL2Z) : geodesicNorm (g * P * g⁻¹) = geodesicNorm P := by
  simp [geodesicNorm_def]

/-- Every hyperbolic element `P ∈ PSL(2, ℤ)` satisfies `1 < geodesicNorm P`. -/
theorem one_lt_geodesicNorm {P : PSL2Z} (h : IsHyperbolic P) : 1 < geodesicNorm P := by
  rw [geodesicNorm_def]
  have ht : (3 : ℝ) ≤ posTrace P := by exact_mod_cast (isHyperbolic_iff.mp h)
  have hsq : 1 < Real.sqrt ((posTrace P : ℝ) ^ 2 - 4) := by
    rw [Real.lt_sqrt (by norm_num)]; nlinarith
  exact one_lt_pow₀ (by linarith) (by decide)

/-- Norm-to-trace equivalence: for `1 ≤ x` and `3 ≤ t`,
`((t + √(t² - 4)) / 2)² ≤ x ↔ t ≤ √x + 1 / √x`. -/
theorem geodesicNorm_le_iff_trace_le {x : ℝ} (hx : 1 ≤ x) {t : ℕ} (ht : 3 ≤ t) :
    (((t : ℝ) + Real.sqrt ((t : ℝ) ^ 2 - 4)) / 2) ^ 2 ≤ x ↔
      (t : ℝ) ≤ Real.sqrt x + 1 / Real.sqrt x := by
  set tR : ℝ := (t : ℝ)
  have ht3 : (3 : ℝ) ≤ tR := by dsimp [tR]; exact_mod_cast ht
  have hsq_t : Real.sqrt (tR ^ 2 - 4) ^ 2 = tR ^ 2 - 4 := Real.sq_sqrt (by nlinarith)
  set lam : ℝ := (tR + Real.sqrt (tR ^ 2 - 4)) / 2
  have hsq_gt1 : 1 < Real.sqrt (tR ^ 2 - 4) := by rw [Real.lt_sqrt (by norm_num)]; nlinarith
  have hlam_gt1 : 1 < lam := by dsimp [lam]; linarith
  have hlam_inv : lam⁻¹ = (tR - Real.sqrt (tR ^ 2 - 4)) / 2 := by
    apply inv_eq_of_mul_eq_one_right; dsimp [lam]; linear_combination -hsq_t / 4
  have hlam_sum : lam + lam⁻¹ = tR := by rw [hlam_inv]; dsimp [lam]; ring
  have hsx_ge1 : 1 ≤ Real.sqrt x := Real.one_le_sqrt.mpr hx
  have hsq_le : lam ^ 2 ≤ x ↔ lam ≤ Real.sqrt x := by
    refine ⟨fun h ↦ Real.le_sqrt_of_sq_le h, fun h ↦ ?_⟩
    have hxsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt (le_trans zero_le_one hx); nlinarith
  rw [hsq_le, ← hlam_sum]
  have hid : (lam + lam⁻¹) - (Real.sqrt x + 1 / Real.sqrt x) =
      (lam - Real.sqrt x) * (1 - 1 / (lam * Real.sqrt x)) := by
    field_simp [(lt_trans zero_lt_one hlam_gt1).ne', (lt_of_lt_of_le zero_lt_one hsx_ge1).ne']
    ring
  have hfac : 0 < 1 - 1 / (lam * Real.sqrt x) := by
    have hprod : 1 < lam * Real.sqrt x := by nlinarith
    rw [sub_pos, div_lt_one (lt_trans zero_lt_one hprod)]; exact hprod
  constructor
  · intro h; linarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hfac.le]
  · intro h; by_contra hlt; push Not at hlt; linarith [mul_pos (sub_pos.mpr hlt) hfac]

/-- Positive trace lifted to conjugacy classes of `PSL(2, ℤ)`. -/
@[expose] def posTraceClass (c : ConjClasses PSL2Z) : ℕ :=
  Quotient.liftOn c posTrace fun P _ hPQ ↦ by
    obtain ⟨g, rfl⟩ := isConj_iff.mp hPQ; exact (posTrace_conj g P).symm

/-- Evaluation of `posTraceClass` on `ConjClasses.mk P`. -/
@[simp] lemma posTraceClass_mk (P : PSL2Z) : posTraceClass (ConjClasses.mk P) = posTrace P := rfl

/-- A conjugacy class in `PSL(2, ℤ)` is hyperbolic if its positive trace exceeds `2`. -/
@[expose] def IsHyperbolicClass (c : ConjClasses PSL2Z) : Prop := 2 < posTraceClass c

/-- Definitional characterization of `IsHyperbolicClass`. -/
@[simp, grind =] lemma isHyperbolicClass_iff {c : ConjClasses PSL2Z} :
    IsHyperbolicClass c ↔ 2 < posTraceClass c := Iff.rfl

/-- `IsHyperbolicClass` on `ConjClasses.mk P` coincides with `IsHyperbolic P`. -/
lemma isHyperbolicClass_mk {P : PSL2Z} :
    IsHyperbolicClass (ConjClasses.mk P) ↔ IsHyperbolic P := Iff.rfl

/-- Geodesic norm lifted to conjugacy classes of `PSL(2, ℤ)`. -/
@[expose] noncomputable def geodesicNormClass (c : ConjClasses PSL2Z) : ℝ :=
  (((posTraceClass c : ℝ) + Real.sqrt ((posTraceClass c : ℝ) ^ 2 - 4)) / 2) ^ 2

/-- Definitional unfolding of `geodesicNormClass`. -/
lemma geodesicNormClass_def (c : ConjClasses PSL2Z) :
    geodesicNormClass c =
      (((posTraceClass c : ℝ) + Real.sqrt ((posTraceClass c : ℝ) ^ 2 - 4)) / 2) ^ 2 := rfl

/-- Evaluation of `geodesicNormClass` on `ConjClasses.mk P`. -/
@[simp] lemma geodesicNormClass_mk (P : PSL2Z) :
    geodesicNormClass (ConjClasses.mk P) = geodesicNorm P := rfl

/-! ### Section 2: Primitive Hyperbolic Elements, Primitive Roots, and Von Mangoldt Weight -/

/-- A hyperbolic element `P ∈ PSL(2, ℤ)` is primitive if it is not a nontrivial positive power
`Q ^ k` (`k ≥ 2`) in `PSL(2, ℤ)`. -/
@[expose] def IsPrimitiveHyperbolic (P : PSL2Z) : Prop :=
  IsHyperbolic P ∧ ∀ (Q : PSL2Z) (k : ℕ), 0 < k → Q ^ k = P → k = 1

/-- Definitional characterization of `IsPrimitiveHyperbolic`. -/
lemma isPrimitiveHyperbolic_iff {P : PSL2Z} :
    IsPrimitiveHyperbolic P ↔
      IsHyperbolic P ∧ ∀ (Q : PSL2Z) (k : ℕ), 0 < k → Q ^ k = P → k = 1 := Iff.rfl

/-- Conjugation preserves primitive hyperbolicity in `PSL(2, ℤ)`. -/
lemma isPrimitiveHyperbolic_conj (g : PSL2Z) {P : PSL2Z} (h : IsPrimitiveHyperbolic P) :
    IsPrimitiveHyperbolic (g * P * g⁻¹) := by
  refine ⟨isHyperbolic_conj g h.1, fun Q k hk hpow ↦ h.2 (g⁻¹ * Q * g) k hk ?_⟩
  have hconj : (g⁻¹ * Q * g) ^ k = g⁻¹ * Q ^ k * g := by
    simpa only [inv_inv] using (conj_pow (i := k) (a := g⁻¹) (b := Q))
  rw [hconj, hpow]; group

section PrimitiveRootInfra

private noncomputable def pellRealVal (d : ℤ) (p : Pell.PosPellFourGroup d) : ℝ :=
  ((p.1.1 : ℝ) + (p.1.2 : ℝ) * Real.sqrt (d : ℝ)) / 2

private lemma pellRealVal_one (d : ℤ) : pellRealVal d 1 = 1 := by simp [pellRealVal]

private lemma pellRealVal_mul {d : ℤ} (hd0 : 0 ≤ d) (p q : Pell.PosPellFourGroup d) :
    pellRealVal d (p * q) = pellRealVal d p * pellRealVal d q := by
  obtain ⟨hU, hV⟩ := p.2.isSignedPellFourSol.brahmagupta_dvd q.2.isSignedPellFourSol
  have eU : 2 * (((p.1.1 * q.1.1 + d * p.1.2 * q.1.2) / 2 : ℤ) : ℝ) =
      (p.1.1 : ℝ) * (q.1.1 : ℝ) + (d : ℝ) * (p.1.2 : ℝ) * (q.1.2 : ℝ) := by
    exact_mod_cast Int.mul_ediv_cancel' hU
  have eV : 2 * (((p.1.1 * q.1.2 + q.1.1 * p.1.2) / 2 : ℤ) : ℝ) =
      (p.1.1 : ℝ) * (q.1.2 : ℝ) + (q.1.1 : ℝ) * (p.1.2 : ℝ) := by
    exact_mod_cast Int.mul_ediv_cancel' hV
  have hsq : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt (by exact_mod_cast hd0)
  simp only [pellRealVal, Pell.PosPellFourGroup.fst_mul, Pell.PosPellFourGroup.snd_mul]
  linear_combination (eU + eV * Real.sqrt (d : ℝ) - (p.1.2 : ℝ) * (q.1.2 : ℝ) * hsq) / 4

private lemma pellRealVal_inv {d : ℤ} (hd0 : 0 ≤ d) (p : Pell.PosPellFourGroup d) :
    pellRealVal d p⁻¹ = (pellRealVal d p)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← pellRealVal_mul hd0, inv_mul_cancel, pellRealVal_one])

private lemma pellRealVal_pow {d : ℤ} (hd0 : 0 ≤ d) (p : Pell.PosPellFourGroup d) (n : ℕ) :
    pellRealVal d (p ^ n) = pellRealVal d p ^ n := by
  induction n with
  | zero => simp [pellRealVal_one]
  | succ n ih => rw [pow_succ, pow_succ, pellRealVal_mul hd0, ih]

private lemma pellRealVal_zpow {d : ℤ} (hd0 : 0 ≤ d) (p : Pell.PosPellFourGroup d) (n : ℤ) :
    pellRealVal d (p ^ n) = pellRealVal d p ^ n := by
  cases n with
  | ofNat k => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using pellRealVal_pow hd0 p k
  | negSucc k => rw [zpow_negSucc, zpow_negSucc, pellRealVal_inv hd0, pellRealVal_pow hd0]

private lemma pellRealVal_negOne (d : ℤ) :
    pellRealVal d (TauCeti.QuadraticOrder.negOnePosPellFour d) = -1 := by
  have hx : (TauCeti.QuadraticOrder.negOnePosPellFour d).1.1 = -2 := rfl
  have hy : (TauCeti.QuadraticOrder.negOnePosPellFour d).1.2 = 0 := rfl
  simp [pellRealVal, hx, hy]

private lemma pellRealVal_fundamentalPellFourElem {d : ℤ} (hpos : 0 < d) (hns : ¬ IsSquare d) :
    pellRealVal d (TauCeti.QuadraticOrder.fundamentalPellFourElem hpos hns) =
      TauCeti.QuadraticOrder.fundamentalPellUnit d := rfl

private lemma pos_coords_of_one_lt_pellRealVal {d : ℤ} (hpos : 0 < d)
    {p : Pell.PosPellFourGroup d} (hgt : 1 < pellRealVal d p) : 0 < p.1.1 ∧ 0 < p.1.2 := by
  have hinv : pellRealVal d p⁻¹ < 1 := by
    rw [pellRealVal_inv hpos.le]; exact inv_lt_one_of_one_lt₀ hgt
  have hinv_pos : 0 < pellRealVal d p⁻¹ := by
    rw [pellRealVal_inv hpos.le]; exact inv_pos.mpr (lt_trans zero_lt_one hgt)
  have hsum : (p.1.1 : ℝ) = pellRealVal d p + pellRealVal d p⁻¹ := by simp [pellRealVal]; ring
  have hdiff : (p.1.2 : ℝ) * Real.sqrt (d : ℝ) = pellRealVal d p - pellRealVal d p⁻¹ := by
    simp [pellRealVal]; ring
  have hu : 0 < (p.1.2 : ℝ) := pos_of_mul_pos_left (by linarith) (Real.sqrt_nonneg _)
  exact ⟨by exact_mod_cast (by linarith : (0 : ℝ) < p.1.1), by exact_mod_cast hu⟩

private lemma one_lt_zpow_iff_pos_of_one_lt {a : ℝ} (ha : 1 < a) {n : ℤ} :
    1 < a ^ n ↔ 0 < n := by
  cases n with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, Nat.cast_pos]
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · exact iff_of_true (one_lt_pow₀ ha hk) (Nat.pos_of_ne_zero hk)
  | negSucc k =>
    rw [zpow_negSucc]
    have hlt : (a ^ (k + 1))⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ ha (Nat.succ_ne_zero k))
    exact ⟨fun h ↦ absurd h (not_lt_of_ge hlt.le), fun h ↦ absurd h (by omega)⟩

private lemma not_isSquare_sq_sub_four {t : ℕ} (ht : 3 ≤ t) : ¬ IsSquare ((t : ℤ) ^ 2 - 4) := by
  rintro ⟨k, hk⟩
  have hkn : |k| ^ 2 = (t : ℤ) ^ 2 - 4 := by rw [sq_abs, sq, ← hk]
  have hle : k.natAbs ≤ t := by
    by_contra hlt; rw [not_le] at hlt
    have hltz : (t : ℤ) < k.natAbs := by exact_mod_cast hlt
    have hsq : (t : ℤ) ^ 2 < |k| ^ 2 := by rw [← Int.natAbs_sq]; nlinarith
    linarith
  have hmul : (t - k.natAbs) * (t + k.natAbs) = 4 := by zify [hle]; linear_combination -hkn
  have hpos : 0 < t - k.natAbs := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hmul
  have hle4 : t + k.natAbs ≤ 4 := by nlinarith
  have h34 : t + k.natAbs = 3 ∨ t + k.natAbs = 4 := by omega
  rcases h34 with h3 | h4 <;> [ (rw [h3] at hmul; omega) ; (rw [h4] at hmul; omega) ]

private lemma not_isSquare_of_sq_sub_mul_sq {t u : ℕ} {d : ℤ} (ht : 3 ≤ t)
    (hsol : (t : ℤ) ^ 2 - d * (u : ℤ) ^ 2 = 4) : ¬ IsSquare d := by
  rintro ⟨k, rfl⟩
  exact not_isSquare_sq_sub_four ht ⟨k * (u : ℤ), by linear_combination hsol⟩

private lemma ofMatrix_stabilizer_self (M : SL(2, ℤ)) :
    M ∈ MulAction.stabilizer SL(2, ℤ)
      (TauCeti.BinaryQuadraticForm.ofMatrix (M : Matrix (Fin 2) (Fin 2) ℤ)) := by
  rw [MulAction.mem_stabilizer_iff, ← TauCeti.BinaryQuadraticForm.ofMatrix_conj]
  have hinv : (M : Matrix (Fin 2) (Fin 2) ℤ) * ((M⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      1 := by rw [← SpecialLinearGroup.coe_mul, mul_inv_cancel, SpecialLinearGroup.coe_one]
  rw [Matrix.mul_assoc, hinv, Matrix.mul_one]

private noncomputable def stabPellEquiv {f₀ : TauCeti.BinaryQuadraticForm ℤ}
    (hf₀ : f₀.IsPrimitive) :
    MulAction.stabilizer SL(2, ℤ) f₀ ≃* Pell.PosPellFourGroup f₀.discrim :=
  (TauCeti.BinaryQuadraticForm.stabilizerEquivNormOneUnits hf₀ rfl).trans
    (TauCeti.QuadraticOrder.posPellFourMulEquivNormOneUnits f₀.discrim
      f₀.discrim_emod_four_eq_zero_or_one).symm

private lemma coe_stabPellEquiv_symm {f₀ : TauCeti.BinaryQuadraticForm ℤ}
    (hf₀ : f₀.IsPrimitive) (p : Pell.PosPellFourGroup f₀.discrim) :
    (((stabPellEquiv hf₀).symm p : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℚ) =
      let x := (p.1.1 : ℚ) / 2; let y := (p.1.2 : ℚ) / 2
      !![x - f₀.b * y, -2 * f₀.c * y; 2 * f₀.a * y, x + f₀.b * y] := by
  rw [stabPellEquiv, MulEquiv.symm_trans_apply, MulEquiv.symm_symm]
  have hmap := TauCeti.BinaryQuadraticForm.map_stabilizerEquivNormOneUnits_symm_apply hf₀ rfl
    (TauCeti.QuadraticOrder.posPellFourMulEquivNormOneUnits f₀.discrim
      f₀.discrim_emod_four_eq_zero_or_one p)
  rw [TauCeti.QuadraticOrder.coe_posPellFourMulEquivNormOneUnits_apply] at hmap
  simpa using hmap

private lemma trace_stabPellEquiv_symm {f₀ : TauCeti.BinaryQuadraticForm ℤ}
    (hf₀ : f₀.IsPrimitive) (p : Pell.PosPellFourGroup f₀.discrim) :
    (((stabPellEquiv hf₀).symm p : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace = p.1.1 := by
  apply Int.cast_injective (α := ℚ)
  have htr := congrArg Matrix.trace (coe_stabPellEquiv_symm hf₀ p)
  rw [Matrix.trace_fin_two, Matrix.trace_fin_two_of] at htr
  simp only [Matrix.map_apply] at htr
  rw [Matrix.trace_fin_two]; push_cast; linarith

private lemma ofMatrix_stabPellEquiv_symm {f₀ : TauCeti.BinaryQuadraticForm ℤ}
    (hf₀ : f₀.IsPrimitive) (p : Pell.PosPellFourGroup f₀.discrim) :
    TauCeti.BinaryQuadraticForm.ofMatrix
        (((stabPellEquiv hf₀).symm p : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      p.1.2 • f₀ := by
  have hmat := coe_stabPellEquiv_symm hf₀ p
  have h00 := congrFun₂ hmat 0 0; have h01 := congrFun₂ hmat 0 1
  have h10 := congrFun₂ hmat 1 0; have h11 := congrFun₂ hmat 1 1
  simp only [Matrix.map_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one] at h00 h01 h10 h11
  ext <;> apply Int.cast_injective (α := ℚ)
  · simp only [TauCeti.BinaryQuadraticForm.ofMatrix_a, TauCeti.BinaryQuadraticForm.smul_a',
      smul_eq_mul, Int.cast_mul]; linarith
  · simp only [TauCeti.BinaryQuadraticForm.ofMatrix_b, TauCeti.BinaryQuadraticForm.smul_b',
      smul_eq_mul, Int.cast_sub, Int.cast_mul]; linarith
  · simp only [TauCeti.BinaryQuadraticForm.ofMatrix_c, TauCeti.BinaryQuadraticForm.smul_c',
      smul_eq_mul, Int.cast_neg, Int.cast_mul]; linarith

private lemma stabPellEquiv_symm_negOne {f₀ : TauCeti.BinaryQuadraticForm ℤ}
    (hf₀ : f₀.IsPrimitive) :
    ((stabPellEquiv hf₀).symm (TauCeti.QuadraticOrder.negOnePosPellFour f₀.discrim) :
        SL(2, ℤ)) = -1 := by
  ext i j; apply Int.cast_injective (α := ℚ)
  have hmat := coe_stabPellEquiv_symm hf₀ (TauCeti.QuadraticOrder.negOnePosPellFour f₀.discrim)
  have hij := congrFun₂ hmat i j
  have hx : (TauCeti.QuadraticOrder.negOnePosPellFour f₀.discrim).1.1 = -2 := rfl
  have hy : (TauCeti.QuadraticOrder.negOnePosPellFour f₀.discrim).1.2 = 0 := rfl
  rw [hx, hy, Matrix.map_apply] at hij; norm_num at hij
  rw [hij, SpecialLinearGroup.coe_neg, SpecialLinearGroup.coe_one]
  fin_cases i <;> fin_cases j <;> simp

private lemma primPart_ofMatrix_facts {M : SL(2, ℤ)}
    (ht : 2 < (M : Matrix (Fin 2) (Fin 2) ℤ).trace) :
    let f := TauCeti.BinaryQuadraticForm.ofMatrix (M : Matrix (Fin 2) (Fin 2) ℤ)
    f ≠ 0 ∧ 0 < f.content ∧ f.primPart.IsPrimitive ∧ 0 < f.primPart.discrim ∧
      ¬ IsSquare f.primPart.discrim ∧
      (M : Matrix (Fin 2) (Fin 2) ℤ).trace ^ 2 - f.primPart.discrim * (f.content : ℤ) ^ 2 = 4 := by
  intro f
  have htr_n : 3 ≤ (M : Matrix (Fin 2) (Fin 2) ℤ).trace.toNat := by omega
  have htr_cast : ((M : Matrix (Fin 2) (Fin 2) ℤ).trace.toNat : ℤ) =
      (M : Matrix (Fin 2) (Fin 2) ℤ).trace := Int.toNat_of_nonneg (by omega)
  have hdisc : f.discrim = (M : Matrix (Fin 2) (Fin 2) ℤ).trace ^ 2 - 4 := by
    simp [f, TauCeti.BinaryQuadraticForm.discrim_ofMatrix]
  have hdisc_pos : 0 < f.discrim := by rw [hdisc]; nlinarith
  have hf_ne : f ≠ 0 := by
    intro h0; rw [h0, TauCeti.BinaryQuadraticForm.discrim_def] at hdisc_pos
    simp [discrim] at hdisc_pos
  have hc_pos : 0 < f.content := f.content_pos_iff.mpr hf_ne
  have hrel : (M : Matrix (Fin 2) (Fin 2) ℤ).trace ^ 2 -
      f.primPart.discrim * (f.content : ℤ) ^ 2 = 4 := by
    have h1 := f.discrim_eq_content_sq_mul; rw [hdisc] at h1; linarith
  have hd_pos : 0 < f.primPart.discrim := by
    have hc2 : (0 : ℤ) < (f.content : ℤ) ^ 2 := pow_pos (by exact_mod_cast hc_pos) 2; nlinarith
  exact ⟨hf_ne, hc_pos, f.isPrimitive_primPart hf_ne, hd_pos,
    not_isSquare_of_sq_sub_mul_sq htr_n (htr_cast ▸ hrel), hrel⟩

private lemma stabPellEquiv_ofMatrix_coords {M : SL(2, ℤ)}
    {f₀ : TauCeti.BinaryQuadraticForm ℤ} (hf₀ : f₀.IsPrimitive)
    (hstab : M ∈ MulAction.stabilizer SL(2, ℤ) f₀)
    (hprim : (TauCeti.BinaryQuadraticForm.ofMatrix (M : Matrix (Fin 2) (Fin 2) ℤ)).primPart = f₀) :
    (stabPellEquiv hf₀ ⟨M, hstab⟩).1.1 = (M : Matrix (Fin 2) (Fin 2) ℤ).trace ∧
      (stabPellEquiv hf₀ ⟨M, hstab⟩).1.2 =
        ((TauCeti.BinaryQuadraticForm.ofMatrix (M : Matrix (Fin 2) (Fin 2) ℤ)).content : ℤ) := by
  let p := stabPellEquiv hf₀ ⟨M, hstab⟩
  have h2 : ((stabPellEquiv hf₀).symm p : SL(2, ℤ)) = M := by
    dsimp [p]; rw [MulEquiv.symm_apply_apply]
  have hp_fst : p.1.1 = (M : Matrix (Fin 2) (Fin 2) ℤ).trace := by
    have h1 := trace_stabPellEquiv_symm hf₀ p; rw [h2] at h1; exact h1.symm
  have hp_snd : p.1.2 =
      ((TauCeti.BinaryQuadraticForm.ofMatrix (M : Matrix (Fin 2) (Fin 2) ℤ)).content : ℤ) := by
    have h1 := ofMatrix_stabPellEquiv_symm hf₀ p; rw [h2] at h1
    have h3 := (TauCeti.BinaryQuadraticForm.ofMatrix
      (M : Matrix (Fin 2) (Fin 2) ℤ)).content_smul_primPart
    rw [hprim, ← natCast_zsmul] at h3; rw [← h3] at h1
    exact smul_left_injective ℤ hf₀.ne_zero h1.symm
  exact ⟨hp_fst, hp_snd⟩

private lemma one_lt_pellRealVal_ofMatrix {M : SL(2, ℤ)}
    (ht : 2 < (M : Matrix (Fin 2) (Fin 2) ℤ).trace) :
    let f := TauCeti.BinaryQuadraticForm.ofMatrix (M : Matrix (Fin 2) (Fin 2) ℤ)
    let hprim := (primPart_ofMatrix_facts ht).2.2.1
    let hstab : M ∈ MulAction.stabilizer SL(2, ℤ) f.primPart :=
      (TauCeti.BinaryQuadraticForm.stabilizer_primPart f).symm ▸ ofMatrix_stabilizer_self M
    1 < pellRealVal f.primPart.discrim (stabPellEquiv hprim ⟨M, hstab⟩) := by
  intro f hprim hstab
  obtain ⟨_, hc_pos, _, hd_pos, _, _⟩ := primPart_ofMatrix_facts ht
  have hcoords := stabPellEquiv_ofMatrix_coords hprim hstab rfl
  have htR : (2 : ℝ) < (stabPellEquiv hprim ⟨M, hstab⟩).1.1 := by
    rw [hcoords.1]; exact_mod_cast ht
  have huR : (0 : ℝ) < (stabPellEquiv hprim ⟨M, hstab⟩).1.2 := by
    rw [hcoords.2]; exact_mod_cast hc_pos
  have hsq : 0 < Real.sqrt (f.primPart.discrim : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hd_pos)
  dsimp [pellRealVal]; nlinarith

private lemma exists_pow_fundamentalPellFourElem_of_one_lt {d : ℤ} (hd_pos : 0 < d)
    (hd_ns : ¬ IsSquare d) {p : Pell.PosPellFourGroup d} (hp : 1 < pellRealVal d p) :
    ∃ k : ℕ, 1 ≤ k ∧ p = TauCeti.QuadraticOrder.fundamentalPellFourElem hd_pos hd_ns ^ k := by
  have hε := TauCeti.QuadraticOrder.one_lt_fundamentalPellUnit hd_pos hd_ns
  obtain ⟨n, hn | hn⟩ := TauCeti.QuadraticOrder.posPellFourGroup_eq_zpow_or_neg_zpow hd_pos hd_ns p
  · have hval : TauCeti.QuadraticOrder.fundamentalPellUnit d ^ n = pellRealVal d p := by
      rw [← pellRealVal_fundamentalPellFourElem hd_pos hd_ns, ← pellRealVal_zpow hd_pos.le, hn]
    have hn_pos : 0 < n := (one_lt_zpow_iff_pos_of_one_lt hε).mp (hval.symm ▸ hp)
    exact ⟨n.toNat, by omega, by rw [hn, ← zpow_natCast, Int.toNat_of_nonneg hn_pos.le]⟩
  · exfalso
    have hval : pellRealVal d p = -(TauCeti.QuadraticOrder.fundamentalPellUnit d ^ n) := by
      rw [hn, pellRealVal_mul hd_pos.le, pellRealVal_negOne, pellRealVal_zpow hd_pos.le,
        pellRealVal_fundamentalPellFourElem, neg_one_mul]
    linarith [zpow_pos (lt_trans zero_lt_one hε) n]

private lemma geodesicNorm_mk_of_stabPellEquiv {f₀ : TauCeti.BinaryQuadraticForm ℤ}
    (hf₀ : f₀.IsPrimitive) (hd_pos : 0 < f₀.discrim) (p : Pell.PosPellFourGroup f₀.discrim)
    (hp : 1 < pellRealVal f₀.discrim p) :
    let M : SL(2, ℤ) := ((stabPellEquiv hf₀).symm p : SL(2, ℤ))
    2 < (M : Matrix (Fin 2) (Fin 2) ℤ).trace ∧ IsHyperbolic (QuotientGroup.mk M) ∧
      geodesicNorm (QuotientGroup.mk M) = pellRealVal f₀.discrim p ^ 2 := by
  intro M
  have hcoords := pos_coords_of_one_lt_pellRealVal hd_pos hp
  have htr : (M : Matrix (Fin 2) (Fin 2) ℤ).trace = p.1.1 := trace_stabPellEquiv_symm hf₀ p
  have hsol : p.1.1 ^ 2 - f₀.discrim * p.1.2 ^ 2 = 4 := Pell.isPosSignedPellFourSol_iff.mp p.2
  have hgt2 : 2 < (M : Matrix (Fin 2) (Fin 2) ℤ).trace := by
    have h1 : (1 : ℤ) ≤ p.1.2 ^ 2 := by nlinarith
    have h4 : 4 < p.1.1 ^ 2 := by nlinarith
    have h3 : 2 < p.1.1 := by nlinarith
    rwa [htr]
  have hpos_tr : (posTrace (QuotientGroup.mk M) : ℤ) = p.1.1 := by
    rw [posTrace_mk, htr, Int.natAbs_of_nonneg hcoords.1.le]
  have hpos_tr_r : (posTrace (QuotientGroup.mk M) : ℝ) = (p.1.1 : ℝ) := by exact_mod_cast hpos_tr
  have hsqrt : Real.sqrt ((posTrace (QuotientGroup.mk M) : ℝ) ^ 2 - 4) =
      (p.1.2 : ℝ) * Real.sqrt (f₀.discrim : ℝ) := by
    have hid : (posTrace (QuotientGroup.mk M) : ℝ) ^ 2 - 4 =
        ((p.1.2 : ℝ) * Real.sqrt (f₀.discrim : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by exact_mod_cast hd_pos.le), hpos_tr_r]
      have hsol_r : (p.1.1 : ℝ) ^ 2 - (f₀.discrim : ℝ) * (p.1.2 : ℝ) ^ 2 = 4 := by
        exact_mod_cast hsol
      linarith
    rw [hid, Real.sqrt_sq (mul_nonneg (by exact_mod_cast hcoords.2.le) (Real.sqrt_nonneg _))]
  refine ⟨hgt2, by rw [isHyperbolic_iff]; omega, ?_⟩
  rw [geodesicNorm_def, hsqrt, hpos_tr_r, pellRealVal]

private lemma primitiveRoot_ofMatrix_spec {M : SL(2, ℤ)}
    (hM_gt2 : 2 < (M : Matrix (Fin 2) (Fin 2) ℤ).trace) :
    ∃ (P₀ : PSL2Z) (k : ℕ), IsPrimitiveHyperbolic P₀ ∧ 1 ≤ k ∧ P₀ ^ k = QuotientGroup.mk M ∧
      geodesicNorm P₀ = TauCeti.QuadraticOrder.fundamentalPellUnit
        (TauCeti.BinaryQuadraticForm.ofMatrix
          (M : Matrix (Fin 2) (Fin 2) ℤ)).primPart.discrim ^ 2 ∧
      (∀ (Q : PSL2Z) (m : ℕ), 0 < m → Q ^ m = QuotientGroup.mk M → ∃ r : ℤ, Q = P₀ ^ r) ∧
      (∀ r : ℤ, P₀ ^ r = 1 → r = 0) := by
  set f := TauCeti.BinaryQuadraticForm.ofMatrix (M : Matrix (Fin 2) (Fin 2) ℤ)
  obtain ⟨_, _, hprim, hd_pos, hd_ns, _⟩ := primPart_ofMatrix_facts hM_gt2
  set f₀ := f.primPart
  have hM_stab : M ∈ MulAction.stabilizer SL(2, ℤ) f₀ := by
    rw [TauCeti.BinaryQuadraticForm.stabilizer_primPart]; exact ofMatrix_stabilizer_self M
  let p : Pell.PosPellFourGroup f₀.discrim := stabPellEquiv hprim ⟨M, hM_stab⟩
  obtain ⟨k, hk1, hp_pow⟩ := exists_pow_fundamentalPellFourElem_of_one_lt hd_pos hd_ns
    (one_lt_pellRealVal_ofMatrix hM_gt2)
  let p₀ := TauCeti.QuadraticOrder.fundamentalPellFourElem hd_pos hd_ns
  have hε := TauCeti.QuadraticOrder.one_lt_fundamentalPellUnit hd_pos hd_ns
  let M₀ : SL(2, ℤ) := ((stabPellEquiv hprim).symm p₀ : SL(2, ℤ))
  let P₀ : PSL2Z := QuotientGroup.mk M₀
  have hM₀_pow : M₀ ^ k = M := by
    simpa [p, M₀, map_pow] using
      (congrArg (fun x ↦ ((stabPellEquiv hprim).symm x : SL(2, ℤ))) hp_pow).symm
  have hP₀_pow : P₀ ^ k = QuotientGroup.mk M := by dsimp [P₀]; rw [← QuotientGroup.mk_pow, hM₀_pow]
  have hP₀_info := geodesicNorm_mk_of_stabPellEquiv hprim hd_pos p₀
    (by rw [pellRealVal_fundamentalPellFourElem]; exact hε)
  have hpow_inj : ∀ r : ℤ, P₀ ^ r = 1 → r = 0 := by
    intro r hr
    have hmk : (QuotientGroup.mk (M₀ ^ r) : PSL2Z) = QuotientGroup.mk 1 := by
      simpa [P₀, QuotientGroup.mk_zpow] using hr
    have h_eq1 : ((stabPellEquiv hprim).symm (p₀ ^ r) : SL(2, ℤ)) = M₀ ^ r := by simp [M₀, map_zpow]
    rcases eq_or_eq_neg_of_mk_eq hmk.symm with h1 | h1
    · have hp1 : p₀ ^ r = 1 := (stabPellEquiv hprim).symm.injective
        (Subtype.ext (by rw [h_eq1, h1, map_one, OneMemClass.coe_one]))
      have hval : TauCeti.QuadraticOrder.fundamentalPellUnit f₀.discrim ^ r = 1 := by
        rw [← pellRealVal_fundamentalPellFourElem hd_pos hd_ns, ← pellRealVal_zpow hd_pos.le, hp1,
          pellRealVal_one]
      by_contra hr0
      rcases lt_or_gt_of_ne hr0 with hr_neg | hr_pos
      · have := (one_lt_zpow_iff_pos_of_one_lt hε).mpr (neg_pos.mpr hr_neg)
        rw [_root_.zpow_neg, hval, inv_one] at this; linarith
      · exact absurd hval ((one_lt_zpow_iff_pos_of_one_lt hε).mpr hr_pos).ne'
    · have hpn : p₀ ^ r = TauCeti.QuadraticOrder.negOnePosPellFour f₀.discrim :=
        (stabPellEquiv hprim).symm.injective
          (Subtype.ext (by rw [h_eq1, h1, stabPellEquiv_symm_negOne]))
      have hval : TauCeti.QuadraticOrder.fundamentalPellUnit f₀.discrim ^ r = -1 := by
        rw [← pellRealVal_fundamentalPellFourElem hd_pos hd_ns, ← pellRealVal_zpow hd_pos.le, hpn,
          pellRealVal_negOne]
      linarith [zpow_pos (lt_trans zero_lt_one hε) r]
  have hQ_pow : ∀ (Q : PSL2Z) (m : ℕ), 0 < m → Q ^ m = QuotientGroup.mk M →
      ∃ r : ℤ, Q = P₀ ^ r := by
    intro Q m _ hQm
    obtain ⟨N, rfl⟩ := QuotientGroup.mk_surjective Q
    have hN_pow : (QuotientGroup.mk (N ^ m) : PSL2Z) = QuotientGroup.mk M := by
      simpa [QuotientGroup.mk_pow] using hQm
    have hN_comm : N * M * N⁻¹ = M := by
      rcases eq_or_eq_neg_of_mk_eq hN_pow with h1 | h1
      · rw [h1, (Commute.self_pow N m).eq, mul_assoc, mul_inv_cancel, mul_one]
      · rw [h1, mul_neg, neg_mul, (Commute.self_pow N m).eq, mul_assoc, mul_inv_cancel, mul_one]
    have hN_stab : N ∈ MulAction.stabilizer SL(2, ℤ) f₀ := by
      rw [TauCeti.BinaryQuadraticForm.stabilizer_primPart, MulAction.mem_stabilizer_iff,
        ← TauCeti.BinaryQuadraticForm.ofMatrix_conj]
      have hcoe : (N : Matrix (Fin 2) (Fin 2) ℤ) * (M : Matrix (Fin 2) (Fin 2) ℤ) *
          ((N⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = (M : Matrix (Fin 2) (Fin 2) ℤ) := by
        simpa only [SpecialLinearGroup.coe_mul] using
          congrArg (fun g : SL(2, ℤ) ↦ (g : Matrix (Fin 2) (Fin 2) ℤ)) hN_comm
      rw [hcoe]
    obtain ⟨r, hr | hr⟩ := TauCeti.QuadraticOrder.posPellFourGroup_eq_zpow_or_neg_zpow
      hd_pos hd_ns (stabPellEquiv hprim ⟨N, hN_stab⟩)
    · have hNq : N = M₀ ^ r := by
        simpa [M₀, map_zpow] using congrArg (fun x ↦ ((stabPellEquiv hprim).symm x : SL(2, ℤ))) hr
      exact ⟨r, by rw [hNq, QuotientGroup.mk_zpow]⟩
    · have hNq : N = -1 * M₀ ^ r := by
        simpa [M₀, map_mul, map_zpow, stabPellEquiv_symm_negOne] using
          congrArg (fun x ↦ ((stabPellEquiv hprim).symm x : SL(2, ℤ))) hr
      exact ⟨r, by rw [hNq, neg_one_mul, mk_neg_eq_mk, QuotientGroup.mk_zpow]⟩
  have hP₀_prim : IsPrimitiveHyperbolic P₀ := by
    refine ⟨hP₀_info.2.1, fun Q m hm hQm ↦ ?_⟩
    obtain ⟨r, hr⟩ := hQ_pow Q (m * k) (Nat.mul_pos hm hk1) (by rw [pow_mul, hQm, hP₀_pow])
    have heq : P₀ ^ (r * (m : ℤ) - 1) = 1 := by
      have h1 : P₀ ^ (r * (m : ℤ)) = P₀ ^ (1 : ℤ) := by
        rw [_root_.zpow_mul, ← hr, zpow_natCast, hQm, zpow_one]
      rw [_root_.zpow_sub, h1, mul_inv_cancel]
    have hrm : r * (m : ℤ) = 1 := sub_eq_zero.mp (hpow_inj _ heq)
    exact Int.ofNat.inj (Int.eq_one_of_dvd_one (Int.natCast_nonneg m)
      ⟨r, by rw [Int.ofNat_eq_natCast, mul_comm, hrm]⟩)
  refine ⟨P₀, k, hP₀_prim, hk1, hP₀_pow, ?_, hQ_pow, hpow_inj⟩
  simpa [P₀, M₀, p₀, pellRealVal_fundamentalPellFourElem] using hP₀_info.2.2

end PrimitiveRootInfra

/-- **Unique primitive hyperbolic root decomposition.** Every hyperbolic element `P ∈ PSL(2, ℤ)`
can be written uniquely as `P₀ ^ k` with `P₀ ∈ PSL(2, ℤ)` primitive hyperbolic and `k ≥ 1`. -/
theorem existsUnique_primitiveRoot {P : PSL2Z} (h : IsHyperbolic P) :
    ∃! pk : PSL2Z × ℕ, IsPrimitiveHyperbolic pk.1 ∧ 1 ≤ pk.2 ∧ pk.1 ^ pk.2 = P := by
  obtain ⟨M, rfl, hM_tr⟩ := exists_lift_trace_eq_posTrace P
  have hM_gt2 : 2 < (M : Matrix (Fin 2) (Fin 2) ℤ).trace := by
    rw [hM_tr]; exact_mod_cast isHyperbolic_iff.mp h
  obtain ⟨P₀, k, hP₀, hk1, hP₀_pow, _, hQ_pow, hpow_inj⟩ := primitiveRoot_ofMatrix_spec hM_gt2
  refine ⟨⟨P₀, k⟩, ⟨hP₀, hk1, hP₀_pow⟩, ?_⟩
  rintro ⟨Q, m⟩ ⟨hQ, hm, hQm⟩
  obtain ⟨r, rfl⟩ := hQ_pow Q m hm hQm
  have heq : P₀ ^ (r * (m : ℤ) - (k : ℤ)) = 1 := by
    have h1 : P₀ ^ (r * (m : ℤ)) = P₀ ^ (k : ℤ) := by
      rw [_root_.zpow_mul, zpow_natCast, hQm, ← hP₀_pow, zpow_natCast]
    rw [_root_.zpow_sub, h1, mul_inv_cancel]
  have hrmk : r * (m : ℤ) = (k : ℤ) := sub_eq_zero.mp (hpow_inj _ heq)
  have hr_pos : 0 < r := by
    have hm_pos : (0 : ℤ) < m := by exact_mod_cast hm
    have hk_pos : (0 : ℤ) < k := by exact_mod_cast hk1
    nlinarith
  have ha_eq : r.toNat = 1 :=
    hQ.2 P₀ r.toNat (by omega) (by rw [← zpow_natCast, Int.toNat_of_nonneg hr_pos.le])
  have hr1 : r = 1 := by omega
  have hm_eq : m = k := by rw [hr1, one_mul] at hrmk; exact_mod_cast hrmk
  ext <;> simp [hr1, hm_eq]

/-- The unique primitive hyperbolic root `P₀ ∈ PSL(2, ℤ)` of a hyperbolic element `P`. -/
@[expose] noncomputable def primitiveRoot (P : PSL2Z) (h : IsHyperbolic P) : PSL2Z :=
  (existsUnique_primitiveRoot h).choose.1

/-- The unique positive exponent `k ≥ 1` such that `primitiveRoot P h ^ k = P`. -/
@[expose] noncomputable def primitiveExponent (P : PSL2Z) (h : IsHyperbolic P) : ℕ :=
  (existsUnique_primitiveRoot h).choose.2

/-- `primitiveRoot P h` is primitive hyperbolic. -/
theorem isPrimitiveHyperbolic_primitiveRoot {P : PSL2Z} (h : IsHyperbolic P) :
    IsPrimitiveHyperbolic (primitiveRoot P h) := (existsUnique_primitiveRoot h).choose_spec.1.1

/-- `1 ≤ primitiveExponent P h`. -/
theorem one_le_primitiveExponent {P : PSL2Z} (h : IsHyperbolic P) :
    1 ≤ primitiveExponent P h := (existsUnique_primitiveRoot h).choose_spec.1.2.1

/-- `primitiveRoot P h ^ primitiveExponent P h = P`. -/
theorem primitiveRoot_pow_primitiveExponent {P : PSL2Z} (h : IsHyperbolic P) :
    primitiveRoot P h ^ primitiveExponent P h = P :=
  (existsUnique_primitiveRoot h).choose_spec.1.2.2

/-- Characterization of `primitiveRoot P h` by any primitive hyperbolic power `Q ^ k = P`. -/
theorem primitiveRoot_eq_of_pow_eq {P Q : PSL2Z} (h : IsHyperbolic P)
    (hQ : IsPrimitiveHyperbolic Q) {k : ℕ} (hk : 1 ≤ k) (hpow : Q ^ k = P) :
    primitiveRoot P h = Q :=
  congrArg Prod.fst ((existsUnique_primitiveRoot h).choose_spec.2 ⟨Q, k⟩ ⟨hQ, hk, hpow⟩).symm

/-- `primitiveRoot` commutes with conjugation in `PSL(2, ℤ)`. -/
theorem primitiveRoot_conj (g : PSL2Z) {P : PSL2Z} (h : IsHyperbolic P) :
    primitiveRoot (g * P * g⁻¹) (isHyperbolic_conj g h) = g * primitiveRoot P h * g⁻¹ := by
  refine primitiveRoot_eq_of_pow_eq (isHyperbolic_conj g h)
    (isPrimitiveHyperbolic_conj g (isPrimitiveHyperbolic_primitiveRoot h))
    (one_le_primitiveExponent h) ?_
  rw [conj_pow, primitiveRoot_pow_primitiveExponent]

/-- The geodesic norm satisfies `N(P ^ k) = N(P) ^ k` for every hyperbolic `P` and `k ≥ 1`. -/
theorem geodesicNorm_pow {P : PSL2Z} (h : IsHyperbolic P) {k : ℕ} (hk : 1 ≤ k) :
    geodesicNorm (P ^ k) = geodesicNorm P ^ k := by
  obtain ⟨M, rfl, hM_tr⟩ := exists_lift_trace_eq_posTrace P
  have hM_gt2 : 2 < (M : Matrix (Fin 2) (Fin 2) ℤ).trace := by
    rw [hM_tr]; exact_mod_cast isHyperbolic_iff.mp h
  set f₀ := (TauCeti.BinaryQuadraticForm.ofMatrix (M : Matrix (Fin 2) (Fin 2) ℤ)).primPart
  have hprim := (primPart_ofMatrix_facts hM_gt2).2.2.1
  have hd_pos := (primPart_ofMatrix_facts hM_gt2).2.2.2.1
  have hM_stab : M ∈ MulAction.stabilizer SL(2, ℤ) f₀ := by
    rw [TauCeti.BinaryQuadraticForm.stabilizer_primPart]; exact ofMatrix_stabilizer_self M
  let p := stabPellEquiv hprim ⟨M, hM_stab⟩
  have hp_gt1 := one_lt_pellRealVal_ofMatrix hM_gt2
  have hpow_gt1 : 1 < pellRealVal f₀.discrim (p ^ k) := by
    rw [pellRealVal_pow hd_pos.le]; exact one_lt_pow₀ hp_gt1 (by omega)
  have h1 := (geodesicNorm_mk_of_stabPellEquiv hprim hd_pos p hp_gt1).2.2
  have h2 := (geodesicNorm_mk_of_stabPellEquiv hprim hd_pos (p ^ k) hpow_gt1).2.2
  have hp_symm : ((stabPellEquiv hprim).symm p : SL(2, ℤ)) = M := by
    dsimp [p]; rw [MulEquiv.symm_apply_apply]
  have hpk_symm : ((stabPellEquiv hprim).symm (p ^ k) : SL(2, ℤ)) = M ^ k := by
    dsimp [p]; rw [map_pow, MulEquiv.symm_apply_apply]; simp
  rw [hp_symm] at h1; rw [hpk_symm, QuotientGroup.mk_pow] at h2
  rw [h2, h1, pellRealVal_pow hd_pos.le, pow_right_comm]

/-- For any hyperbolic `P` with positive-trace lift `M`, `primitiveRoot P h` has the same
primitive discriminant `d` as `M`, so
`geodesicNorm (primitiveRoot P h) = (fundamentalPellUnit d) ^ 2`. -/
theorem geodesicNorm_primitiveRoot_eq {P : PSL2Z} (h : IsHyperbolic P) {M : SL(2, ℤ)}
    (hmk : QuotientGroup.mk M = P) (hM : (M : Matrix (Fin 2) (Fin 2) ℤ).trace = posTrace P) :
    geodesicNorm (primitiveRoot P h) =
      TauCeti.QuadraticOrder.fundamentalPellUnit
        (TauCeti.BinaryQuadraticForm.ofMatrix
          (M : Matrix (Fin 2) (Fin 2) ℤ)).primPart.discrim ^ 2 := by
  have hM_gt2 : 2 < (M : Matrix (Fin 2) (Fin 2) ℤ).trace := by
    rw [hM]; exact_mod_cast isHyperbolic_iff.mp h
  obtain ⟨P₀, k, hP₀, hk1, hP₀_pow, hnorm, _, _⟩ := primitiveRoot_ofMatrix_spec hM_gt2
  rw [primitiveRoot_eq_of_pow_eq h hP₀ hk1 (hP₀_pow.trans hmk)]
  exact hnorm

/-- For a primitive hyperbolic element `P₀` with positive-trace lift `M₀`,
`geodesicNorm P₀ = (fundamentalPellUnit d) ^ 2`. -/
theorem geodesicNorm_eq_fundamentalPellUnit_sq_of_isPrimitiveHyperbolic {P₀ : PSL2Z}
    (hP₀ : IsPrimitiveHyperbolic P₀) {M₀ : SL(2, ℤ)}
    (hmk : QuotientGroup.mk M₀ = P₀) (hM₀ : (M₀ : Matrix (Fin 2) (Fin 2) ℤ).trace = posTrace P₀) :
    geodesicNorm P₀ =
      TauCeti.QuadraticOrder.fundamentalPellUnit
        (TauCeti.BinaryQuadraticForm.ofMatrix
          (M₀ : Matrix (Fin 2) (Fin 2) ℤ)).primPart.discrim ^ 2 := by
  rw [← primitiveRoot_eq_of_pow_eq hP₀.1 hP₀ le_rfl (pow_one P₀)]
  exact geodesicNorm_primitiveRoot_eq hP₀.1 hmk hM₀

/-- The von Mangoldt geodesic weight `Λ_Γ(P) = log N(P₀)` for hyperbolic `P ∈ PSL(2, ℤ)`. -/
@[expose] noncomputable def vonMangoldt (P : PSL2Z) : ℝ :=
  if h : IsHyperbolic P then Real.log (geodesicNorm (primitiveRoot P h)) else 0

/-- Evaluation of `vonMangoldt` on a hyperbolic element `P`. -/
lemma vonMangoldt_of_isHyperbolic {P : PSL2Z} (h : IsHyperbolic P) :
    vonMangoldt P = Real.log (geodesicNorm (primitiveRoot P h)) := by
  dsimp [vonMangoldt]; split_ifs; rfl

/-- `vonMangoldt` is invariant under conjugation in `PSL(2, ℤ)`. -/
@[simp] lemma vonMangoldt_conj (g P : PSL2Z) : vonMangoldt (g * P * g⁻¹) = vonMangoldt P := by
  by_cases h : IsHyperbolic P
  · have h' := isHyperbolic_conj g h
    rw [vonMangoldt_of_isHyperbolic h, vonMangoldt_of_isHyperbolic h', primitiveRoot_conj g h,
      geodesicNorm_conj]
  · have h' : ¬ IsHyperbolic (g * P * g⁻¹) := by simpa [isHyperbolic_iff, posTrace_conj] using h
    dsimp [vonMangoldt]; split_ifs; tauto

/-- For hyperbolic `P` with positive-trace lift `M`, `Λ_Γ(P) = 2 * log ε_d`. -/
theorem vonMangoldt_eq_two_mul_log_fundamentalPellUnit {P : PSL2Z} (h : IsHyperbolic P)
    {M : SL(2, ℤ)} (hmk : QuotientGroup.mk M = P)
    (hM : (M : Matrix (Fin 2) (Fin 2) ℤ).trace = posTrace P) :
    vonMangoldt P =
      2 * Real.log (TauCeti.QuadraticOrder.fundamentalPellUnit
        (TauCeti.BinaryQuadraticForm.ofMatrix
          (M : Matrix (Fin 2) (Fin 2) ℤ)).primPart.discrim) := by
  rw [vonMangoldt_of_isHyperbolic h, geodesicNorm_primitiveRoot_eq h hmk hM, Real.log_pow]
  norm_num

/-- The von Mangoldt geodesic weight lifted to conjugacy classes of `PSL(2, ℤ)`. -/
@[expose] noncomputable def vonMangoldtClass (c : ConjClasses PSL2Z) : ℝ :=
  Quotient.liftOn c vonMangoldt fun P _ hPQ ↦ by
    obtain ⟨g, rfl⟩ := isConj_iff.mp hPQ; exact (vonMangoldt_conj g P).symm

/-- Evaluation of `vonMangoldtClass` on `ConjClasses.mk P`. -/
@[simp] lemma vonMangoldtClass_mk (P : PSL2Z) :
    vonMangoldtClass (ConjClasses.mk P) = vonMangoldt P := rfl

/-- Witness of a primitive hyperbolic element `!![2, 1; 1, 1] ∈ PSL(2, ℤ)` of trace `3` and
geodesic norm `ε_5²`. -/
theorem isPrimitiveHyperbolic_witness :
    ∃ P : PSL2Z, IsPrimitiveHyperbolic P ∧ posTrace P = 3 ∧
      geodesicNorm P = TauCeti.QuadraticOrder.fundamentalPellUnit 5 ^ 2 := by
  let M : SL(2, ℤ) := ⟨Matrix.of ![![2, 1], ![1, 1]], by rw [Matrix.det_fin_two]; decide⟩
  let P : PSL2Z := QuotientGroup.mk M
  have hM_tr : (M : Matrix (Fin 2) (Fin 2) ℤ).trace = 3 := by simp [M, Matrix.trace_fin_two]
  have htr : posTrace P = 3 := by
    rw [show P = QuotientGroup.mk M from rfl, posTrace_mk, hM_tr]; decide
  have htr_r : (posTrace P : ℝ) = 3 := by exact_mod_cast htr
  have hhyp : IsHyperbolic P := by rw [isHyperbolic_iff, htr]; decide
  set P₀ := primitiveRoot P hhyp; set m := primitiveExponent P hhyp
  have hP₀ : IsPrimitiveHyperbolic P₀ := isPrimitiveHyperbolic_primitiveRoot hhyp
  have hnorm_P : geodesicNorm P = geodesicNorm P₀ ^ m := by
    rw [← primitiveRoot_pow_primitiveExponent hhyp]
    exact geodesicNorm_pow hP₀.1 (one_le_primitiveExponent hhyp)
  have htr_r₀ : (3 : ℝ) ≤ posTrace P₀ := by exact_mod_cast (isHyperbolic_iff.mp hP₀.1)
  have hnorm_le : geodesicNorm P ≤ geodesicNorm P₀ := by
    rw [geodesicNorm_def, geodesicNorm_def, htr_r]
    have hsq_le : Real.sqrt ((3 : ℝ) ^ 2 - 4) ≤ Real.sqrt ((posTrace P₀ : ℝ) ^ 2 - 4) :=
      Real.sqrt_le_sqrt (by nlinarith)
    exact pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right (add_le_add htr_r₀ hsq_le) (by norm_num)) 2
  have hm_eq : m = 1 := by
    by_contra hne
    have hm2 : 2 ≤ m := by have := one_le_primitiveExponent hhyp; omega
    have hlt : geodesicNorm P₀ < geodesicNorm P₀ ^ m := by
      calc geodesicNorm P₀ = geodesicNorm P₀ ^ 1 := (pow_one _).symm
        _ < geodesicNorm P₀ ^ m := pow_lt_pow_right₀ (one_lt_geodesicNorm hP₀.1) hm2
    linarith
  have hP_eq : P = P₀ := by
    have hp : P₀ ^ m = P := primitiveRoot_pow_primitiveExponent hhyp
    rw [hm_eq, pow_one] at hp; exact hp.symm
  refine ⟨P, hP_eq ▸ hP₀, htr, ?_⟩
  rw [geodesicNorm_def, htr_r, TauCeti.QuadraticOrder.fundamentalPellUnit_five]; norm_num

/-! ### Section 3: Pell Discriminants, Sarnak's Bijection, and `Ψ_Γ(x; p, a)` -/

/-- The finite set of positive discriminants `d ≡ 0, 1 (mod 4)` admitting a positive integer
solution `u ≥ 1` to `t² - d u² = 4`. -/
@[expose] noncomputable def pellDiscriminants (t : ℕ) : Finset ℤ := by
  classical
  exact (Finset.Icc (1 : ℤ) ((t : ℤ) ^ 2)).filter fun d : ℤ ↦
    (d % 4 = 0 ∨ d % 4 = 1) ∧ ∃ u ∈ Finset.Icc (1 : ℕ) t, (t : ℤ) ^ 2 - d * (u : ℤ) ^ 2 = 4

/-- Characterization of membership in `pellDiscriminants t`. -/
@[simp]
lemma mem_pellDiscriminants {t : ℕ} {d : ℤ} :
    d ∈ pellDiscriminants t ↔
      0 < d ∧ (d % 4 = 0 ∨ d % 4 = 1) ∧ ∃ u : ℕ, 0 < u ∧ (t : ℤ) ^ 2 - d * (u : ℤ) ^ 2 = 4 := by
  classical
  simp only [pellDiscriminants, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hd1, _⟩, hd4, u, ⟨hu1, _⟩, hsol⟩; exact ⟨hd1, hd4, u, hu1, hsol⟩
  · rintro ⟨hd0, hd4, u, hu0, hsol⟩
    have hu_le : u ≤ t := by
      have hdu : (u : ℤ) ^ 2 ≤ d * (u : ℤ) ^ 2 := by nlinarith
      have hut : (u : ℤ) ^ 2 < (t : ℤ) ^ 2 := by linarith
      nlinarith
    have hd_le : d ≤ (t : ℤ) ^ 2 := by
      have h1 : (1 : ℤ) ≤ (u : ℤ) ^ 2 := by nlinarith
      nlinarith
    exact ⟨⟨hd0, hd_le⟩, hd4, u, ⟨hu0, hu_le⟩, hsol⟩

/-- Any `d ∈ pellDiscriminants t` is positive. -/
lemma pos_of_mem_pellDiscriminants {t : ℕ} {d : ℤ} (hd : d ∈ pellDiscriminants t) : 0 < d :=
  (mem_pellDiscriminants.mp hd).1

/-- Any `d ∈ pellDiscriminants t` satisfies `d % 4 = 0 ∨ d % 4 = 1`. -/
lemma mod_four_of_mem_pellDiscriminants {t : ℕ} {d : ℤ} (hd : d ∈ pellDiscriminants t) :
    d % 4 = 0 ∨ d % 4 = 1 :=
  (mem_pellDiscriminants.mp hd).2.1

/-- Any `d ∈ pellDiscriminants t` implies `3 ≤ t`. -/
lemma three_le_of_mem_pellDiscriminants {t : ℕ} {d : ℤ} (hd : d ∈ pellDiscriminants t) :
    3 ≤ t := by
  obtain ⟨hd0, _, u, hu0, hsol⟩ := mem_pellDiscriminants.mp hd
  have h4 : 4 < (t : ℤ) ^ 2 := by nlinarith
  by_contra hlt; have hle : (t : ℤ) ≤ 2 := by exact_mod_cast (by omega : t ≤ 2)
  nlinarith

/-- Any `d ∈ pellDiscriminants t` is nonsquare. -/
lemma not_isSquare_of_mem_pellDiscriminants {t : ℕ} {d : ℤ} (hd : d ∈ pellDiscriminants t) :
    ¬ IsSquare d := by
  obtain ⟨_, _, u, _, hsol⟩ := mem_pellDiscriminants.mp hd
  exact not_isSquare_of_sq_sub_mul_sq (three_le_of_mem_pellDiscriminants hd) hsol

/-- Positive witness for `pellDiscriminants`: `5 ∈ pellDiscriminants 3`. -/
lemma five_mem_pellDiscriminants_three : (5 : ℤ) ∈ pellDiscriminants 3 :=
  mem_pellDiscriminants.mpr ⟨by decide, Or.inr (by decide), 1, by decide, by decide⟩

/-- Empty witness for `pellDiscriminants`: `pellDiscriminants 2 = ∅`. -/
lemma pellDiscriminants_two : pellDiscriminants 2 = ∅ := by
  ext d; simp only [Finset.notMem_empty, iff_false]
  intro hd; have := three_le_of_mem_pellDiscriminants hd; omega

section SarnakBijectionInfra

private def formsOfDiscrim (D : ℤ) :
    SubMulAction SL(2, ℤ) (TauCeti.BinaryQuadraticForm ℤ) where
  carrier := {f | f.discrim = D}
  smul_mem' γ f hf := (TauCeti.BinaryQuadraticForm.discrim_smul γ f).trans hf

private noncomputable def traceDetFiberEquivForms (t : ℕ) :
    TauCeti.traceDetFiber (Fin 2) (t : ℤ) 1 ≃ formsOfDiscrim ((t : ℤ) ^ 2 - 4) where
  toFun M := ⟨TauCeti.BinaryQuadraticForm.ofMatrix M.1, by
    have hM := TauCeti.mem_traceDetFiber.mp M.2
    change (TauCeti.BinaryQuadraticForm.ofMatrix M.1).discrim = (t : ℤ) ^ 2 - 4
    rw [TauCeti.BinaryQuadraticForm.discrim_ofMatrix, hM.1, hM.2]; ring⟩
  invFun f := ⟨((TauCeti.BinaryQuadraticForm.ofMatrixEquiv (t : ℤ) 1).symm
      ⟨f.1, by have hf : f.1.discrim = (t : ℤ) ^ 2 - 4 := f.2; linarith⟩).1,
    TauCeti.mem_traceDetFiber.mpr ((TauCeti.BinaryQuadraticForm.ofMatrixEquiv (t : ℤ) 1).symm
      ⟨f.1, by have hf : f.1.discrim = (t : ℤ) ^ 2 - 4 := f.2; linarith⟩).2⟩
  left_inv M := by
    apply Subtype.ext
    have hM := TauCeti.mem_traceDetFiber.mp M.2
    have hN := ((TauCeti.BinaryQuadraticForm.ofMatrixEquiv (t : ℤ) 1).symm
      ⟨TauCeti.BinaryQuadraticForm.ofMatrix M.1, by
        rw [TauCeti.BinaryQuadraticForm.discrim_ofMatrix, hM.1, hM.2]⟩).2
    refine (TauCeti.BinaryQuadraticForm.ofMatrix_inj_of_trace_eq
      (IsRegular.of_ne_zero two_ne_zero).left (hN.1.trans hM.1.symm)).mp ?_
    rw [← TauCeti.BinaryQuadraticForm.coe_ofMatrixEquiv_apply, Equiv.apply_symm_apply]
  right_inv f := by
    apply Subtype.ext; have hf : f.1.discrim = (t : ℤ) ^ 2 - 4 := f.2
    change TauCeti.BinaryQuadraticForm.ofMatrix _ = f.1
    rw [← TauCeti.BinaryQuadraticForm.coe_ofMatrixEquiv_apply, Equiv.apply_symm_apply]

private lemma traceDetFiberEquivForms_smul (t : ℕ) (γ : ConjAct SL(2, ℤ))
    (M : TauCeti.traceDetFiber (Fin 2) (t : ℤ) 1) :
    traceDetFiberEquivForms t (γ • M) = ConjAct.ofConjAct γ • traceDetFiberEquivForms t M := by
  ext1; exact TauCeti.BinaryQuadraticForm.ofMatrix_conj (ConjAct.ofConjAct γ) M.1

private noncomputable def pellUOfDiscrim (t : ℕ) (d : ℤ) : ℕ :=
  if h : d ∈ pellDiscriminants t then (mem_pellDiscriminants.mp h).2.2.choose else 0

private lemma pellUOfDiscrim_spec {t : ℕ} {d : ℤ} (hd : d ∈ pellDiscriminants t) :
    0 < pellUOfDiscrim t d ∧ (t : ℤ) ^ 2 - d * (pellUOfDiscrim t d : ℤ) ^ 2 = 4 := by
  dsimp [pellUOfDiscrim]; split_ifs; exact (mem_pellDiscriminants.mp hd).2.2.choose_spec

private lemma pellUOfDiscrim_unique {t : ℕ} {d : ℤ} (hd : d ∈ pellDiscriminants t) {u : ℕ}
    (hu : 0 < u) (hsol : (t : ℤ) ^ 2 - d * (u : ℤ) ^ 2 = 4) : pellUOfDiscrim t d = u := by
  obtain ⟨hu0, hsol0⟩ := pellUOfDiscrim_spec hd
  have hsq : (pellUOfDiscrim t d : ℤ) ^ 2 = (u : ℤ) ^ 2 :=
    mul_left_cancel₀ (pos_of_mem_pellDiscriminants hd).ne' (by linarith)
  have hnat : pellUOfDiscrim t d ^ 2 = u ^ 2 := by exact_mod_cast hsq
  nlinarith

private lemma form_primPart_facts {t : ℕ} (ht : 3 ≤ t) {f : TauCeti.BinaryQuadraticForm ℤ}
    (hf : f.discrim = (t : ℤ) ^ 2 - 4) :
    f ≠ 0 ∧ 0 < f.content ∧ f.primPart.IsPrimitive ∧ f.primPart.discrim ∈ pellDiscriminants t := by
  have hdisc_pos : 0 < f.discrim := by rw [hf]; nlinarith
  have hf_ne : f ≠ 0 := by
    intro h0; rw [h0, TauCeti.BinaryQuadraticForm.discrim_def] at hdisc_pos
    simp [discrim] at hdisc_pos
  have hc_pos : 0 < f.content := f.content_pos_iff.mpr hf_ne
  have hrel : (t : ℤ) ^ 2 - f.primPart.discrim * (f.content : ℤ) ^ 2 = 4 := by
    have h1 := f.discrim_eq_content_sq_mul; rw [hf] at h1; linarith
  have hd_pos : 0 < f.primPart.discrim := by
    have hc2 : (0 : ℤ) < (f.content : ℤ) ^ 2 := pow_pos (by exact_mod_cast hc_pos) 2; nlinarith
  exact ⟨hf_ne, hc_pos, f.isPrimitive_primPart hf_ne, mem_pellDiscriminants.mpr
    ⟨hd_pos, f.primPart.discrim_emod_four_eq_zero_or_one, f.content, hc_pos, hrel⟩⟩

private noncomputable def formToSigma {t : ℕ} (ht : 3 ≤ t)
    (f : formsOfDiscrim ((t : ℤ) ^ 2 - 4)) :
    Σ d : pellDiscriminants t, TauCeti.BinaryQuadraticForm.primitiveForms d.1 :=
  let h := form_primPart_facts ht f.2
  ⟨⟨f.1.primPart.discrim, h.2.2.2⟩,
    ⟨f.1.primPart, (TauCeti.BinaryQuadraticForm.mem_primitiveForms _ _).mpr ⟨rfl, h.2.2.1⟩⟩⟩

private noncomputable def sigmaToForm {t : ℕ}
    (x : Σ d : pellDiscriminants t, TauCeti.BinaryQuadraticForm.primitiveForms d.1) :
    formsOfDiscrim ((t : ℤ) ^ 2 - 4) :=
  let u := pellUOfDiscrim t x.1.1
  have hu := pellUOfDiscrim_spec x.1.2
  have hx := (TauCeti.BinaryQuadraticForm.mem_primitiveForms _ _).mp x.2.2
  ⟨(u : ℤ) • x.2.1, by
    change ((u : ℤ) • x.2.1).discrim = (t : ℤ) ^ 2 - 4
    rw [TauCeti.BinaryQuadraticForm.discrim_smul', hx.1]; linarith [hu.2]⟩

private noncomputable def formsEquivSigma {t : ℕ} (ht : 3 ≤ t) :
    formsOfDiscrim ((t : ℤ) ^ 2 - 4) ≃
      Σ d : pellDiscriminants t, TauCeti.BinaryQuadraticForm.primitiveForms d.1 where
  toFun := formToSigma ht
  invFun := sigmaToForm
  left_inv f := by
    apply Subtype.ext; dsimp only [formToSigma, sigmaToForm]
    have h := form_primPart_facts ht f.2
    have hrel : (t : ℤ) ^ 2 - f.1.primPart.discrim * (f.1.content : ℤ) ^ 2 = 4 := by
      have h1 := f.1.discrim_eq_content_sq_mul; have hf : f.1.discrim = (t : ℤ) ^ 2 - 4 := f.2
      rw [hf] at h1; linarith
    rw [pellUOfDiscrim_unique h.2.2.2 h.2.1 hrel, natCast_zsmul, f.1.content_smul_primPart]
  right_inv x := by
    obtain ⟨⟨d, hd⟩, ⟨f₀, hf₀⟩⟩ := x
    have hf₀' := (TauCeti.BinaryQuadraticForm.mem_primitiveForms d f₀).mp hf₀
    have hu := pellUOfDiscrim_spec hd
    have heq := (TauCeti.BinaryQuadraticForm.eq_smul_iff_of_isPrimitive _ f₀ hu.1 hf₀'.2).mp rfl
    have hdisc_eq : ((pellUOfDiscrim t d : ℤ) • f₀).primPart.discrim = d := by rw [heq.2, hf₀'.1]
    dsimp only [formToSigma, sigmaToForm]
    refine Sigma.ext (Subtype.ext hdisc_eq) ?_
    rw [Subtype.heq_iff_coe_eq]
    · exact heq.2
    · intro g; dsimp only; rw [hdisc_eq]

private lemma formsEquivSigma_smul {t : ℕ} (ht : 3 ≤ t) (γ : SL(2, ℤ))
    (f : formsOfDiscrim ((t : ℤ) ^ 2 - 4)) :
    formsEquivSigma ht (γ • f) = γ • formsEquivSigma ht f := by
  have heq := TauCeti.BinaryQuadraticForm.primPart_smul f.1 γ
  have hdisc := TauCeti.BinaryQuadraticForm.discrim_primPart_smul f.1 γ
  change formToSigma ht (γ • f) = γ • formToSigma ht f; dsimp only [formToSigma]
  refine Sigma.ext (Subtype.ext hdisc) ?_
  rw [Subtype.heq_iff_coe_eq]
  · exact heq
  · intro g; change g ∈ TauCeti.BinaryQuadraticForm.primitiveForms (γ • f.1).primPart.discrim ↔ _
    rw [hdisc]; rfl

private noncomputable def conjClassesOfTraceEquivTraceDetFiber {t : ℕ} (_ht : 3 ≤ t) :
    {c : ConjClasses PSL2Z | posTraceClass c = t} ≃
      MulAction.orbitRel.Quotient (ConjAct SL(2, ℤ)) (TauCeti.traceDetFiber (Fin 2) (t : ℤ) 1) where
  toFun c :=
    let P : PSL2Z := Quotient.out c.1
    have hP_tr : posTrace P = t := by
      have h1 := congrArg posTraceClass (Quotient.out_eq c.1)
      change posTraceClass (ConjClasses.mk P) = posTraceClass c.1 at h1
      rw [posTraceClass_mk, c.2] at h1; exact h1
    let M := (exists_lift_trace_eq_posTrace P).choose
    Quotient.mk'' ⟨M, TauCeti.mem_traceDetFiber.mpr
      ⟨by rw [(exists_lift_trace_eq_posTrace P).choose_spec.2, hP_tr], M.det_coe⟩⟩
  invFun q :=
    let M := Quotient.out q; let M' : SL(2, ℤ) := ⟨M.1, (TauCeti.mem_traceDetFiber.mp M.2).2⟩
    ⟨ConjClasses.mk (QuotientGroup.mk M'), by
      change posTraceClass (ConjClasses.mk (QuotientGroup.mk M')) = t
      rw [posTraceClass_mk, posTrace_mk, (TauCeti.mem_traceDetFiber.mp M.2).1, Int.natAbs_natCast]⟩
  left_inv c := by
    dsimp only; set P : PSL2Z := Quotient.out c.1
    have hP_mk : ConjClasses.mk P = c.1 := Quotient.out_eq c.1
    have hP_tr : posTrace P = t := by
      have hc : posTraceClass c.1 = t := c.2; rwa [← hP_mk, posTraceClass_mk] at hc
    set M : SL(2, ℤ) := (exists_lift_trace_eq_posTrace P).choose
    have hM_mk : QuotientGroup.mk M = P := (exists_lift_trace_eq_posTrace P).choose_spec.1
    have hM_tr : (M : Matrix (Fin 2) (Fin 2) ℤ).trace = (posTrace P : ℤ) :=
      (exists_lift_trace_eq_posTrace P).choose_spec.2
    let q : MulAction.orbitRel.Quotient (ConjAct SL(2, ℤ))
        (TauCeti.traceDetFiber (Fin 2) (t : ℤ) 1) :=
      Quotient.mk'' ⟨M, TauCeti.mem_traceDetFiber.mpr ⟨by rw [hM_tr, hP_tr], M.det_coe⟩⟩
    obtain ⟨g, hg⟩ := Quotient.exact' (Quotient.out_eq q)
    have hM_conj : g • (M : Matrix (Fin 2) (Fin 2) ℤ) = (Quotient.out q).1 :=
      congrArg Subtype.val hg
    let γ : SL(2, ℤ) := ConjAct.ofConjAct g
    let M' : SL(2, ℤ) := ⟨(Quotient.out q).1, (TauCeti.mem_traceDetFiber.mp (Quotient.out q).2).2⟩
    have hγM : γ * M * γ⁻¹ = M' := by ext i j; exact congrFun₂ hM_conj i j
    have hconj : IsConj (QuotientGroup.mk M' : PSL2Z) P := by
      rw [isConj_iff]; refine ⟨QuotientGroup.mk γ⁻¹, ?_⟩
      rw [← hM_mk]; simp only [← QuotientGroup.mk_mul, ← QuotientGroup.mk_inv]
      congr 1; rw [← hγM]; group
    exact Subtype.ext ((ConjClasses.mk_eq_mk_iff_isConj.mpr hconj).trans hP_mk)
  right_inv q := by
    dsimp only; set M := Quotient.out q
    let M' : SL(2, ℤ) := ⟨M.1, (TauCeti.mem_traceDetFiber.mp M.2).2⟩
    let P : PSL2Z := Quotient.out (ConjClasses.mk (QuotientGroup.mk M'))
    have hP_mk : ConjClasses.mk P = ConjClasses.mk (QuotientGroup.mk M') := Quotient.out_eq _
    have hP_tr : posTrace P = t := by
      have h1 := congrArg posTraceClass hP_mk
      rw [posTraceClass_mk, posTraceClass_mk, posTrace_mk] at h1
      rw [h1, show (M' : Matrix (Fin 2) (Fin 2) ℤ).trace = (t : ℤ) from
        (TauCeti.mem_traceDetFiber.mp M.2).1, Int.natAbs_natCast]
    let N := (exists_lift_trace_eq_posTrace P).choose
    have hN := (exists_lift_trace_eq_posTrace P).choose_spec
    have hconj : IsConj (QuotientGroup.mk M' : PSL2Z) (QuotientGroup.mk N) := by
      rw [hN.1, ← ConjClasses.mk_eq_mk_iff_isConj]; exact hP_mk.symm
    obtain ⟨g, hg⟩ := isConj_iff.mp hconj; obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective g
    have hmk_eq : (QuotientGroup.mk (γ * M' * γ⁻¹) : PSL2Z) = QuotientGroup.mk N := by
      simpa [← QuotientGroup.mk_mul, ← QuotientGroup.mk_inv] using hg
    have hγM_tr : 0 < ((γ * M' * γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace := by
      rw [SpecialLinearGroup.trace_mul_mul_inv]
      have : (M' : Matrix (Fin 2) (Fin 2) ℤ).trace = (t : ℤ) :=
        (TauCeti.mem_traceDetFiber.mp M.2).1
      omega
    have hSL_eq := eq_of_mk_eq_of_trace_pos hmk_eq hγM_tr (by rw [hN.2, hP_tr]; omega)
    rw [← Quotient.out_eq q]
    exact Quotient.sound' ⟨ConjAct.toConjAct γ,
      Subtype.ext (congrArg (fun x : SL(2, ℤ) ↦ (x : Matrix (Fin 2) (Fin 2) ℤ)) hSL_eq)⟩

end SarnakBijectionInfra

/-- **Sarnak's bijection.** For every `t ≥ 3`, `{c : ConjClasses PSL2Z | posTraceClass c = t}` is
in bijection with `Σ d : pellDiscriminants t, orbitRel.Quotient SL(2, ℤ) (primitiveForms d)`. -/
noncomputable def hyperbolicClassesOfTraceEquiv (t : ℕ) (ht : 3 ≤ t) :
    {c : ConjClasses PSL2Z | posTraceClass c = t} ≃
      Σ d : pellDiscriminants t,
        MulAction.orbitRel.Quotient SL(2, ℤ) (TauCeti.BinaryQuadraticForm.primitiveForms d.1) :=
  ((conjClassesOfTraceEquivTraceDetFiber ht).trans
    (TauCeti.MulAction.orbitRelQuotientCongr
      { toFun := ConjAct.ofConjAct, invFun := ConjAct.toConjAct,
        left_inv := ConjAct.toConjAct_ofConjAct, right_inv := ConjAct.ofConjAct_toConjAct,
        map_mul' := fun _ _ ↦ rfl }
      (traceDetFiberEquivForms t) (traceDetFiberEquivForms_smul t))).trans
    ((TauCeti.MulAction.orbitRelQuotientCongr (MulEquiv.refl SL(2, ℤ))
      (formsEquivSigma ht) (formsEquivSigma_smul ht)).trans
      TauCeti.MulAction.orbitRelQuotientSigmaEquiv)

/-- For every `t ≥ 3`, there are only finitely many conjugacy classes of positive trace `t`. -/
theorem finite_hyperbolicClassesOfTrace (t : ℕ) (ht : 3 ≤ t) :
    {c : ConjClasses PSL2Z | posTraceClass c = t}.Finite :=
  @Set.toFinite _ _ (Finite.of_equiv _ (hyperbolicClassesOfTraceEquiv t ht).symm)

/-- Every conjugacy class corresponding via `hyperbolicClassesOfTraceEquiv` to a proper equivalence
class of discriminant `d ∈ pellDiscriminants t` has von Mangoldt weight `2 * log ε_d`. -/
theorem vonMangoldtClass_hyperbolicClassesOfTraceEquiv_symm {t : ℕ} (ht : 3 ≤ t)
    (d : pellDiscriminants t)
    (q : MulAction.orbitRel.Quotient SL(2, ℤ) (TauCeti.BinaryQuadraticForm.primitiveForms d.1)) :
    vonMangoldtClass ((hyperbolicClassesOfTraceEquiv t ht).symm ⟨d, q⟩).1 =
      2 * Real.log (TauCeti.QuadraticOrder.fundamentalPellUnit d.1) := by
  induction q using Quotient.inductionOn' with
  | h f₀ =>
    set M₀ := (traceDetFiberEquivForms t).symm ((formsEquivSigma ht).symm ⟨d, f₀⟩)
    set q0 : MulAction.orbitRel.Quotient (ConjAct SL(2, ℤ))
        (TauCeti.traceDetFiber (Fin 2) (t : ℤ) 1) := Quotient.mk'' M₀
    have hstep : ((hyperbolicClassesOfTraceEquiv t ht).symm ⟨d, Quotient.mk'' f₀⟩) =
        (conjClassesOfTraceEquivTraceDetFiber ht).symm q0 := by
      rw [Equiv.symm_apply_eq]
      simp only [hyperbolicClassesOfTraceEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]
      dsimp only [q0]; rw [TauCeti.MulAction.orbitRelQuotientCongr_mk]
      dsimp only [M₀]; rw [Equiv.apply_symm_apply]
      erw [TauCeti.MulAction.orbitRelQuotientCongr_mk]
      rw [Equiv.apply_symm_apply, TauCeti.MulAction.orbitRelQuotientSigmaEquiv_mk]
    rw [hstep]
    set M := Quotient.out q0
    obtain ⟨g, hg⟩ := Quotient.exact' (Quotient.out_eq q0)
    have hM_conj : g • M₀.1 = M.1 := congrArg Subtype.val hg
    let M' : SL(2, ℤ) := ⟨M.1, (TauCeti.mem_traceDetFiber.mp M.2).2⟩
    let P : PSL2Z := QuotientGroup.mk M'
    have hM'_tr_val : (M' : Matrix (Fin 2) (Fin 2) ℤ).trace = (t : ℤ) :=
      (TauCeti.mem_traceDetFiber.mp M.2).1
    have hP_tr : posTrace P = t := by
      rw [show P = QuotientGroup.mk M' from rfl, posTrace_mk, hM'_tr_val, Int.natAbs_natCast]
    have hval := vonMangoldt_eq_two_mul_log_fundamentalPellUnit
      (by rw [isHyperbolic_iff, hP_tr]; exact ht) (rfl : QuotientGroup.mk M' = P)
      (by rw [hP_tr]; exact hM'_tr_val)
    have hof_conj : (TauCeti.BinaryQuadraticForm.ofMatrix
        (M' : Matrix (Fin 2) (Fin 2) ℤ)).primPart.discrim =
        (TauCeti.BinaryQuadraticForm.ofMatrix M₀.1).primPart.discrim := by
      have h1 : TauCeti.BinaryQuadraticForm.ofMatrix (M' : Matrix (Fin 2) (Fin 2) ℤ) =
          ConjAct.ofConjAct g • TauCeti.BinaryQuadraticForm.ofMatrix M₀.1 := by
        change TauCeti.BinaryQuadraticForm.ofMatrix M.1 = _
        rw [← hM_conj, ← TauCeti.BinaryQuadraticForm.ofMatrix_conj]; rfl
      rw [h1, TauCeti.BinaryQuadraticForm.discrim_primPart_smul]
    have hM₀_disc : (TauCeti.BinaryQuadraticForm.ofMatrix M₀.1).primPart.discrim = d.1 := by
      have h_of : TauCeti.BinaryQuadraticForm.ofMatrix M₀.1 =
          (traceDetFiberEquivForms t M₀).1 := rfl
      rw [h_of, show traceDetFiberEquivForms t M₀ = (formsEquivSigma ht).symm ⟨d, f₀⟩ from
        Equiv.apply_symm_apply _ _]
      dsimp [formsEquivSigma, sigmaToForm]
      have hu := pellUOfDiscrim_spec d.2
      have hf₀' := (TauCeti.BinaryQuadraticForm.mem_primitiveForms d.1 f₀.1).mp f₀.2
      have hprim := ((TauCeti.BinaryQuadraticForm.eq_smul_iff_of_isPrimitive _ f₀.1 hu.1
        hf₀'.2).mp rfl).2
      rw [hprim, hf₀'.1]
    change vonMangoldtClass (ConjClasses.mk P) = _
    rw [vonMangoldtClass_mk, hval, hof_conj, hM₀_disc]

/-- For every `x : ℝ`, `p : ℕ`, and `a : ℤ`, only finitely many hyperbolic conjugacy classes in
`PSL(2, ℤ)` satisfy `N(P) ≤ x` and `tr(P) ≡ a (mod p)`. -/
theorem finite_hyperbolicClasses_norm_le (x : ℝ) (p : ℕ) (a : ℤ) :
    {c : ConjClasses PSL2Z | IsHyperbolicClass c ∧ geodesicNormClass c ≤ x ∧
      (posTraceClass c : ℤ) ≡ a [ZMOD (p : ℤ)]}.Finite := by
  by_cases hx : 1 ≤ x
  · set X : ℝ := Real.sqrt x + 1 / Real.sqrt x
    have hsub : {c : ConjClasses PSL2Z | IsHyperbolicClass c ∧ geodesicNormClass c ≤ x ∧
        (posTraceClass c : ℤ) ≡ a [ZMOD (p : ℤ)]} ⊆
        ⋃ t ∈ Finset.Icc 3 ⌊X⌋₊, {c : ConjClasses PSL2Z | posTraceClass c = t} := by
      intro c ⟨hc_hyp, hc_norm, _⟩
      have ht3 : 3 ≤ posTraceClass c := isHyperbolicClass_iff.mp hc_hyp
      exact Set.mem_biUnion (Finset.mem_Icc.mpr
        ⟨ht3, Nat.le_floor ((geodesicNorm_le_iff_trace_le hx ht3).mp hc_norm)⟩) rfl
    exact ((Finset.Icc 3 ⌊X⌋₊).finite_toSet.biUnion fun t ht ↦
      finite_hyperbolicClassesOfTrace t (Finset.mem_Icc.mp ht).1).subset hsub
  · have hempty : {c : ConjClasses PSL2Z | IsHyperbolicClass c ∧ geodesicNormClass c ≤ x ∧
        (posTraceClass c : ℤ) ≡ a [ZMOD (p : ℤ)]} = ∅ := by
      ext c; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hc_hyp hc_norm _; obtain ⟨P, rfl⟩ := ConjClasses.mk_surjective c
      have h1 := one_lt_geodesicNorm (isHyperbolicClass_mk.mp hc_hyp)
      rw [geodesicNormClass_mk] at hc_norm; linarith
    rw [hempty]; exact Set.finite_empty

/-- The Chebyshev hyperbolic geodesic counting function in arithmetic progressions modulo `p`:
`Ψ_Γ(x; p, a) = ∑_{N(P) ≤ x, tr(P) ≡ a (mod p)} Λ_Γ(P)`. -/
@[expose] noncomputable def psiGamma (x : ℝ) (p : ℕ) (a : ℤ) : ℝ :=
  ∑ c ∈ (finite_hyperbolicClasses_norm_le x p a).toFinset, vonMangoldtClass c

/-- Definitional unfolding of `psiGamma`. -/
lemma psiGamma_def (x : ℝ) (p : ℕ) (a : ℤ) :
    psiGamma x p a = ∑ c ∈ (finite_hyperbolicClasses_norm_le x p a).toFinset, vonMangoldtClass c :=
  rfl

/-- For `x < 1`, `Ψ_Γ(x; p, a) = 0`. -/
theorem psiGamma_eq_zero_of_lt_one {x : ℝ} (hx : x < 1) (p : ℕ) (a : ℤ) :
    psiGamma x p a = 0 := by
  rw [psiGamma_def]
  have hempty : (finite_hyperbolicClasses_norm_le x p a).toFinset = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro c hc; rw [Set.Finite.mem_toFinset] at hc
    obtain ⟨P, rfl⟩ := ConjClasses.mk_surjective c
    have h1 := one_lt_geodesicNorm (isHyperbolicClass_mk.mp hc.1)
    have hc_norm : geodesicNormClass (ConjClasses.mk P) ≤ x := hc.2.1
    rw [geodesicNormClass_mk] at hc_norm; linarith
  rw [hempty, Finset.sum_empty]

/-- **Sarnak's bijection identity for `Ψ_Γ(x; p, a)`.** For every `x ≥ 1`, `p : ℕ`, and `a : ℤ`,
with `X = √x + 1 / √x`,
`Ψ_Γ(x; p, a) = 2 ∑_{3 ≤ t ≤ X, t ≡ a (mod p)} ∑_{t² - d u² = 4} h⁺(d) log ε_d`. -/
theorem psiGamma_eq_sum_narrowClassNumber_mul_log {x : ℝ} (hx : 1 ≤ x) (p : ℕ) (a : ℤ) :
    let X := Real.sqrt x + 1 / Real.sqrt x
    psiGamma x p a =
      2 * ∑ t ∈ (Finset.Icc 3 ⌊X⌋₊).filter (fun t : ℕ ↦ (t : ℤ) ≡ a [ZMOD (p : ℤ)]),
        ∑ d ∈ pellDiscriminants t,
          (Nat.card (MulAction.orbitRel.Quotient SL(2, ℤ)
            (TauCeti.BinaryQuadraticForm.primitiveForms d)) : ℝ) *
          Real.log (TauCeti.QuadraticOrder.fundamentalPellUnit d) := by
  classical
  intro X; rw [psiGamma_def]
  let S : Finset ℕ := (Finset.Icc 3 ⌊X⌋₊).filter (fun t : ℕ ↦ (t : ℤ) ≡ a [ZMOD (p : ℤ)])
  have hmaps : ∀ c ∈ (finite_hyperbolicClasses_norm_le x p a).toFinset, posTraceClass c ∈ S := by
    intro c hc; rw [Set.Finite.mem_toFinset] at hc
    have ht3 : 3 ≤ posTraceClass c := isHyperbolicClass_iff.mp hc.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨ht3, Nat.le_floor ((geodesicNorm_le_iff_trace_le hx ht3).mp hc.2.1)⟩, hc.2.2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have ht3 : 3 ≤ t := (Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1).1
  have ht_mod : (t : ℤ) ≡ a [ZMOD (p : ℤ)] := (Finset.mem_filter.mp ht).2
  have ht_le : t ≤ ⌊X⌋₊ := (Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1).2
  have hfib_eq : (finite_hyperbolicClasses_norm_le x p a).toFinset.filter
      (fun c ↦ posTraceClass c = t) = (finite_hyperbolicClassesOfTrace t ht3).toFinset := by
    ext c; simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    refine ⟨fun h ↦ h.2, fun h ↦ ⟨⟨by rw [isHyperbolicClass_iff, h]; exact ht3, ?_,
      by rw [h]; exact ht_mod⟩, h⟩⟩
    rw [geodesicNormClass_def, h, geodesicNorm_le_iff_trace_le hx ht3]
    exact (Nat.le_floor_iff (by positivity)).mp ht_le
  rw [hfib_eq]
  have : Finite {c : ConjClasses PSL2Z | posTraceClass c = t} :=
    Finite.of_equiv _ (hyperbolicClassesOfTraceEquiv t ht3).symm
  have : Fintype {c : ConjClasses PSL2Z | posTraceClass c = t} := Fintype.ofFinite _
  have : ∀ d : pellDiscriminants t, Fintype (MulAction.orbitRel.Quotient SL(2, ℤ)
      (TauCeti.BinaryQuadraticForm.primitiveForms d.1)) := fun _ ↦ Fintype.ofFinite _
  have hequiv : ∑ c ∈ (finite_hyperbolicClassesOfTrace t ht3).toFinset, vonMangoldtClass c =
      ∑ c : {c : ConjClasses PSL2Z | posTraceClass c = t}, vonMangoldtClass c.1 := by
    rw [← Finset.sum_coe_sort ((finite_hyperbolicClassesOfTrace t ht3).toFinset)]
    refine Finset.sum_bij (fun c _ ↦ ⟨c.1, (Set.Finite.mem_toFinset _).mp c.2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun z :
        {c : ConjClasses PSL2Z | posTraceClass c = t} ↦ z.1) h))
      (fun c _ ↦ ⟨⟨c.1, (Set.Finite.mem_toFinset _).mpr c.2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hequiv, ← Fintype.sum_equiv (hyperbolicClassesOfTraceEquiv t ht3).symm _
    (fun c ↦ vonMangoldtClass c.1) (fun _ ↦ rfl),
    Fintype.sum_sigma, ← Finset.sum_coe_sort (pellDiscriminants t), Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  simp_rw [vonMangoldtClass_hyperbolicClassesOfTraceEquiv_symm ht3 d, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
  ring

/-- **Class number formula expansion of `Ψ_Γ(x; p, a)`** (`\label{eq1}`). -/
theorem psiGamma_eq_sum_LFunction_one {x : ℝ} (hx : 1 ≤ x) (p : ℕ) (a : ℤ) :
    let X := Real.sqrt x + 1 / Real.sqrt x
    (psiGamma x p a : ℂ) =
      2 * ∑ t ∈ (Finset.Icc 3 ⌊X⌋₊).filter (fun t : ℕ ↦ (t : ℤ) ≡ a [ZMOD (p : ℤ)]),
        ∑ d ∈ (pellDiscriminants t).attach,
          have : NeZero d.1.natAbs :=
            ⟨Int.natAbs_ne_zero.mpr (pos_of_mem_pellDiscriminants d.2).ne'⟩
          (Real.sqrt (d.1 : ℝ) : ℂ) *
            DirichletCharacter.LFunction
              (TauCeti.kroneckerChar ℂ d.1
                (by simpa [Int.ModEq] using mod_four_of_mem_pellDiscriminants d.2)
                (pos_of_mem_pellDiscriminants d.2).ne') 1 := by
  intro X
  rw [congrArg ((↑) : ℝ → ℂ) (psiGamma_eq_sum_narrowClassNumber_mul_log hx p a)]
  push_cast; congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← Finset.sum_attach (pellDiscriminants t)]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hpos := pos_of_mem_pellDiscriminants d.2
  have : NeZero d.1.natAbs := ⟨Int.natAbs_ne_zero.mpr hpos.ne'⟩
  exact TauCeti.QuadraticOrder.narrowClassNumber_mul_log_fundamentalPellUnit_eq_kroneckerChar
    hpos (mod_four_of_mem_pellDiscriminants d.2) (not_isSquare_of_mem_pellDiscriminants d.2)

end Papers.arxiv_2309_04186

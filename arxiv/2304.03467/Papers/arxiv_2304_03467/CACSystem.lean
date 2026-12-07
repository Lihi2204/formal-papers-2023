module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nobutaka Nakazono, "Higher-order
   generalizations of the $A_6^{(1)}$- and $A_4^{(1)}$-surface type $q$-Painlev\'e equations",
   arXiv:2304.03467 (v5), https://arxiv.org/abs/2304.03467v5. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Opposite
public import Papers.arxiv_2304_03467.LatticeSymmetry

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# $(n + 1)$-Dimensional CAC System, Gauge Equivalence, Weyl Symmetry, and Periodic Reduction

Formalizes Section 2 (`main.tex:644-938`) and the periodic-reduction $\omega$-variable bridge of
Section 3 (`main.tex:1032-1182`, `1235-1366`, `1455-1625`) of Nakazono (`arXiv:2304.03467v5`),
reusing `Papers.arxiv_2304_03467.LatticeSymmetry`.
-/

public section

namespace Papers.arxiv_2304_03467

private lemma perm_apply_inv {α : Type*} (g : Equiv.Perm α) (x : α) : g (g⁻¹ x) = x :=
  g.apply_symm_apply x
private lemma perm_inv_apply {α : Type*} (g : Equiv.Perm α) (x : α) : g⁻¹ (g x) = x :=
  g.symm_apply_apply x
private lemma zpow_unit_mul {K : Type*} [Field K] (a : K) (e₁ e₂ : ℤˣ) :
    (a ^ (e₁ : ℤ)) ^ (e₂ : ℤ) = a ^ ((e₁ * e₂ : ℤˣ) : ℤ) := by
  rcases Int.units_eq_one_or e₁ with rfl | rfl <;>
    rcases Int.units_eq_one_or e₂ with rfl | rfl <;> simp

section AlternatingLambda
variable {K : Type*} [Field K]

/-- Alternating parameter $\lambda(l)$: $\lambda(0)$ for even $l$, $\lambda(0)^{-1}$ for odd $l$. -/
def altLambda (lam0 : K) (l : ℤ) : K := if Even l then lam0 else lam0⁻¹
theorem altLambda_def (lam0 : K) (l : ℤ) :
    altLambda lam0 l = if Even l then lam0 else lam0⁻¹ := by rfl
theorem altLambda_zero (lam0 : K) : altLambda lam0 0 = lam0 := by simp [altLambda_def]
theorem altLambda_one (lam0 : K) : altLambda lam0 1 = lam0⁻¹ := by simp [altLambda_def]
@[simp] theorem altLambda_of_even (lam0 : K) {l : ℤ} (hl : Even l) : altLambda lam0 l = lam0 := by
  rw [altLambda_def, ite_eq_left hl]
@[simp] theorem altLambda_of_odd (lam0 : K) {l : ℤ} (hl : Odd l) : altLambda lam0 l = lam0⁻¹ := by
  rw [altLambda_def, ite_eq_right (Int.not_even_iff_odd.mpr hl)]
@[simp] theorem altLambda_inv (lam0 : K) (l : ℤ) : (altLambda lam0 l)⁻¹ = altLambda lam0⁻¹ l := by
  unfold altLambda; split_ifs <;> simp
@[simp] theorem altLambda_add_one (lam0 : K) (l : ℤ) :
    altLambda lam0 (l + 1) = (altLambda lam0 l)⁻¹ := by
  unfold altLambda; by_cases hl : Even l <;> simp [hl]
@[simp] theorem altLambda_sub_one (lam0 : K) (l : ℤ) :
    altLambda lam0 (l - 1) = (altLambda lam0 l)⁻¹ := by
  have h := altLambda_add_one lam0 (l - 1); rw [sub_add_cancel] at h; rw [h, inv_inv]
@[simp] theorem altLambda_neg (lam0 : K) (l : ℤ) : altLambda lam0 (-l) = altLambda lam0 l := by
  simp [altLambda_def]
@[simp] theorem altLambda_add_two (lam0 : K) (l : ℤ) :
    altLambda lam0 (l + 2) = altLambda lam0 l := by
  rw [show l + 2 = (l + 1) + 1 by ring, altLambda_add_one, altLambda_add_one, inv_inv]
@[simp] theorem altLambda_sub_two (lam0 : K) (l : ℤ) :
    altLambda lam0 (l - 2) = altLambda lam0 l := by
  rw [show l - 2 = (l - 1) - 1 by ring, altLambda_sub_one, altLambda_sub_one, inv_inv]
@[simp] theorem altLambda_one_left (l : ℤ) : altLambda (1 : K) l = 1 := by
  unfold altLambda; split_ifs <;> simp
theorem altLambda_ne_zero {lam0 : K} (hlam : lam0 ≠ 0) (l : ℤ) : altLambda lam0 l ≠ 0 := by
  unfold altLambda; split_ifs <;> simp [hlam]

end AlternatingLambda

section CACSystemDefinitions

/-- State carrier for the $(n + 1)$-dimensional CAC system `\eqref{eqns:ABS_U}`. -/
@[ext]
structure ABSState (K : Type*) (n : ℕ) where
  /-- Spatial parameters $\alpha^{(i)}(l)$ for $i \in \{1, \dots, n\}, l \in \mathbb{Z}$. -/
  alpha : Fin n → ℤ → K
  /-- Zeroth-direction parameter $\kappa(l)$ for $l \in \mathbb{Z}$. -/
  kappa : ℤ → K
  /-- Base alternating parameter $\lambda(0)$. -/
  lam0 : K
  /-- Dependent variable $U(l_1, \dots, l_n, l_0)$ on $\mathbb{Z}^{n+1}$. -/
  U : LatticeCoord n → K

variable {K : Type*} [Field K] {n : ℕ}

/-- Alternating parameter $\lambda(l)$ associated with `S : ABSState K n`. -/
def ABSState.lam (S : ABSState K n) (l : ℤ) : K := altLambda S.lam0 l
theorem ABSState.lam_def (S : ABSState K n) (l : ℤ) : S.lam l = altLambda S.lam0 l := by rfl
@[simp] theorem ABSState.lam_zero (S : ABSState K n) : S.lam 0 = S.lam0 := altLambda_zero S.lam0
@[simp] theorem ABSState.lam_add_one (S : ABSState K n) (l : ℤ) :
    S.lam (l + 1) = (S.lam l)⁻¹ := altLambda_add_one S.lam0 l
@[simp] theorem ABSState.lam_sub_one (S : ABSState K n) (l : ℤ) :
    S.lam (l - 1) = (S.lam l)⁻¹ := altLambda_sub_one S.lam0 l
@[simp] theorem ABSState.lam_neg (S : ABSState K n) (l : ℤ) :
    S.lam (-l) = S.lam l := altLambda_neg S.lam0 l
theorem ABSState.lam_ne_zero {S : ABSState K n} (hlam : S.lam0 ≠ 0) (l : ℤ) :
    S.lam l ≠ 0 := altLambda_ne_zero hlam l

/-- Non-degeneracy: non-vanishing $\lambda(0)$, $\alpha^{(i)}(l)$, $U(x)$, and $H3$ denoms. -/
def ABSState.IsNonDegenerate (S : ABSState K n) : Prop :=
  S.lam0 ≠ 0 ∧ (∀ i l, S.alpha i l ≠ 0) ∧ (∀ x, S.U x ≠ 0) ∧
    ∀ (x : LatticeCoord n) (i j : Fin n), i < j →
      S.alpha j (x.1 j) * S.U (shiftSpatial i x) - S.alpha i (x.1 i) * S.U (shiftSpatial j x) ≠ 0
theorem ABSState.isNonDegenerate_iff (S : ABSState K n) :
    S.IsNonDegenerate ↔ S.lam0 ≠ 0 ∧ (∀ i l, S.alpha i l ≠ 0) ∧ (∀ x, S.U x ≠ 0) ∧
      ∀ (x : LatticeCoord n) (i j : Fin n), i < j →
        S.alpha j (x.1 j) * S.U (shiftSpatial i x) -
          S.alpha i (x.1 i) * S.U (shiftSpatial j x) ≠ 0 := by rfl
theorem ABSState.IsNonDegenerate.lam0_ne_zero {S : ABSState K n} (h : S.IsNonDegenerate) :
    S.lam0 ≠ 0 := h.1
theorem ABSState.IsNonDegenerate.alpha_ne_zero {S : ABSState K n} (h : S.IsNonDegenerate)
    (i : Fin n) (l : ℤ) : S.alpha i l ≠ 0 := h.2.1 i l
theorem ABSState.IsNonDegenerate.U_ne_zero {S : ABSState K n} (h : S.IsNonDegenerate)
    (x : LatticeCoord n) : S.U x ≠ 0 := h.2.2.1 x
theorem ABSState.IsNonDegenerate.denom_ne_zero {S : ABSState K n} (h : S.IsNonDegenerate)
    (x : LatticeCoord n) {i j : Fin n} (hij : i ≠ j) :
    S.alpha j (x.1 j) * S.U (shiftSpatial i x) - S.alpha i (x.1 i) * S.U (shiftSpatial j x) ≠ 0 :=
  (lt_or_gt_of_ne hij).elim (h.2.2.2 x i j) fun hgt heq ↦
    h.2.2.2 x j i hgt (by linear_combination -heq)

/-- Spatial $H3$-type equation of `\eqref{eqns:ABS_U}` at `(i, j, x)`. -/
def absSpatialEq (S : ABSState K n) (i j : Fin n) (x : LatticeCoord n) : Prop :=
  S.lam (coordSum x) ^ 2 * (S.U (shiftSpatial i (shiftSpatial j x)) / S.U x) =
    (S.alpha i (x.1 i) * S.U (shiftSpatial i x) - S.alpha j (x.1 j) * S.U (shiftSpatial j x)) /
    (S.alpha j (x.1 j) * S.U (shiftSpatial i x) - S.alpha i (x.1 i) * S.U (shiftSpatial j x))
theorem absSpatialEq_iff (S : ABSState K n) (i j : Fin n) (x : LatticeCoord n) :
    absSpatialEq S i j x ↔ S.lam (coordSum x) ^ 2 * (S.U (shiftSpatial i (shiftSpatial j x)) /
      S.U x) = (S.alpha i (x.1 i) * S.U (shiftSpatial i x) - S.alpha j (x.1 j) *
        S.U (shiftSpatial j x)) / (S.alpha j (x.1 j) * S.U (shiftSpatial i x) -
          S.alpha i (x.1 i) * S.U (shiftSpatial j x)) := by rfl

/-- Zeroth-direction $D4$-type equation of `\eqref{eqns:ABS_U}` at `(k, x)`. -/
def absZeroEq (S : ABSState K n) (k : Fin n) (x : LatticeCoord n) : Prop :=
  S.U (shiftZero (shiftSpatial k x)) / S.U x + S.lam (coordSum x) ^ 4 *
    (S.U (shiftZero x) / S.U (shiftSpatial k x)) +
    S.alpha k (x.1 k) * S.kappa x.2 * S.lam (coordSum x) = 0
theorem absZeroEq_iff (S : ABSState K n) (k : Fin n) (x : LatticeCoord n) :
    absZeroEq S k x ↔ S.U (shiftZero (shiftSpatial k x)) / S.U x + S.lam (coordSum x) ^ 4 *
      (S.U (shiftZero x) / S.U (shiftSpatial k x)) +
      S.alpha k (x.1 k) * S.kappa x.2 * S.lam (coordSum x) = 0 := by rfl

/-- The $(n + 1)$-dimensional CAC system `\eqref{eqns:ABS_U}` (`main.tex:647-654`). -/
def IsABSSolution (S : ABSState K n) : Prop :=
  (∀ (i j : Fin n), i < j → ∀ x : LatticeCoord n, absSpatialEq S i j x) ∧
  (∀ (k : Fin n) (x : LatticeCoord n), absZeroEq S k x)
theorem isABSSolution_iff (S : ABSState K n) :
    IsABSSolution S ↔ (∀ (i j : Fin n), i < j → ∀ x : LatticeCoord n, absSpatialEq S i j x) ∧
      (∀ (k : Fin n) (x : LatticeCoord n), absZeroEq S k x) := by rfl
theorem IsABSSolution.spatial_eq_of_ne {S : ABSState K n} (hS : IsABSSolution S)
    {i j : Fin n} (hij : i ≠ j) (x : LatticeCoord n) : absSpatialEq S i j x :=
  (lt_or_gt_of_ne hij).elim (fun hlt ↦ hS.1 i j hlt x) fun hgt ↦ by
    rw [absSpatialEq_iff, shiftSpatial_comm, hS.1 j i hgt x, ← neg_div_neg_eq]; congr 1 <;> ring
private lemma isABSSolution_iff_ne (S : ABSState K n) :
    IsABSSolution S ↔ (∀ (i j : Fin n), i ≠ j → ∀ x : LatticeCoord n, absSpatialEq S i j x) ∧
      (∀ (k : Fin n) (x : LatticeCoord n), absZeroEq S k x) :=
  ⟨fun h ↦ ⟨fun _ _ hij x ↦ h.spatial_eq_of_ne hij x, h.2⟩,
   fun ⟨h1, h2⟩ ↦ ⟨fun i j hij ↦ h1 i j (ne_of_lt hij), h2⟩⟩

end CACSystemDefinitions

section GaugeAndConsistency
variable {K : Type*} [Field K] {n : ℕ}

/-- Gauge factor condition on $H(l, l_0)$ relating `\eqref{eqns:ABS_U}` and `\eqref{eqns:ABS_u}`. -/
def IsGaugeH (lam0 : K) (H : ℤ → ℤ → K) : Prop :=
  (∀ l l0, H l l0 ≠ 0) ∧ (∀ l l0, H (l + 1) l0 = (altLambda lam0 (l + l0) * H l l0)⁻¹) ∧
  (∀ l l0, H l (l0 + 1) = altLambda lam0 (l + l0) ^ 2 / H l l0)
theorem isGaugeH_iff (lam0 : K) (H : ℤ → ℤ → K) :
    IsGaugeH lam0 H ↔ (∀ l l0, H l l0 ≠ 0) ∧
      (∀ l l0, H (l + 1) l0 = (altLambda lam0 (l + l0) * H l l0)⁻¹) ∧
      (∀ l l0, H l (l0 + 1) = altLambda lam0 (l + l0) ^ 2 / H l l0) := by rfl

/-- Explicit canonical gauge factor $H(l, l_0) = \lambda(0)^{(-1)^{l + l_0} (l - 2 l_0)}$. -/
def canonicalGaugeH (lam0 : K) (l l0 : ℤ) : K :=
  if Even (l + l0) then lam0 ^ (l - 2 * l0) else lam0 ^ (2 * l0 - l)
theorem canonicalGaugeH_def (lam0 : K) (l l0 : ℤ) :
    canonicalGaugeH lam0 l l0 =
      if Even (l + l0) then lam0 ^ (l - 2 * l0) else lam0 ^ (2 * l0 - l) := by rfl
theorem isGaugeH_canonicalGaugeH {lam0 : K} (hlam : lam0 ≠ 0) :
    IsGaugeH lam0 (canonicalGaugeH lam0) := by
  refine ⟨fun l l0 ↦ by unfold canonicalGaugeH; split_ifs <;> exact zpow_ne_zero _ hlam,
    fun l l0 ↦ ?_, fun l l0 ↦ ?_⟩ <;> unfold canonicalGaugeH altLambda
  · have he : Even (l + 1 + l0) ↔ ¬ Even (l + l0) := by
      rw [show l + 1 + l0 = (l + l0) + 1 by ring, Int.even_add_one]
    by_cases h : Even (l + l0)
    · rw [ite_eq_right (he.not.mpr (not_not.mpr h)), ite_eq_left h, ite_eq_left h,
        ← zpow_one_add₀ hlam, ← zpow_neg]; congr 1; ring
    · rw [ite_eq_left (he.mpr h), ite_eq_right h, ite_eq_right h, ← zpow_neg_one lam0,
        ← zpow_add₀ hlam, ← zpow_neg]; congr 1; ring
  · have he : Even (l + (l0 + 1)) ↔ ¬ Even (l + l0) := by
      rw [show l + (l0 + 1) = (l + l0) + 1 by ring, Int.even_add_one]
    by_cases h : Even (l + l0)
    · rw [ite_eq_right (he.not.mpr (not_not.mpr h)), ite_eq_left h, ite_eq_left h,
        ← zpow_ofNat, ← zpow_sub₀ hlam]; congr 1; ring
    · rw [ite_eq_left (he.mpr h), ite_eq_right h, ite_eq_right h, inv_pow, ← zpow_ofNat,
        ← zpow_neg, ← zpow_sub₀ hlam]; congr 1; ring
theorem exists_isGaugeH {lam0 : K} (hlam : lam0 ≠ 0) : ∃ H : ℤ → ℤ → K, IsGaugeH lam0 H :=
  ⟨canonicalGaugeH lam0, isGaugeH_canonicalGaugeH hlam⟩

/-- The $H3$/$D4$-type partial difference system `\eqref{eqns:ABS_u}` (`main.tex:683-690`). -/
def IsH3D4Solution (alpha : Fin n → ℤ → K) (kappa : ℤ → K) (u : LatticeCoord n → K) : Prop :=
  (∀ (i j : Fin n), i < j → ∀ x : LatticeCoord n, u (shiftSpatial i (shiftSpatial j x)) / u x =
    (alpha i (x.1 i) * u (shiftSpatial i x) - alpha j (x.1 j) * u (shiftSpatial j x)) /
    (alpha j (x.1 j) * u (shiftSpatial i x) - alpha i (x.1 i) * u (shiftSpatial j x))) ∧
  (∀ (k : Fin n) (x : LatticeCoord n), u (shiftZero (shiftSpatial k x)) / u x +
    u (shiftZero x) / u (shiftSpatial k x) + alpha k (x.1 k) * kappa x.2 = 0)
theorem isH3D4Solution_iff (alpha : Fin n → ℤ → K) (kappa : ℤ → K) (u : LatticeCoord n → K) :
    IsH3D4Solution alpha kappa u ↔ (∀ (i j : Fin n), i < j → ∀ x : LatticeCoord n,
      u (shiftSpatial i (shiftSpatial j x)) / u x = (alpha i (x.1 i) * u (shiftSpatial i x) -
        alpha j (x.1 j) * u (shiftSpatial j x)) / (alpha j (x.1 j) * u (shiftSpatial i x) -
        alpha i (x.1 i) * u (shiftSpatial j x))) ∧ (∀ (k : Fin n) (x : LatticeCoord n),
      u (shiftZero (shiftSpatial k x)) / u x + u (shiftZero x) / u (shiftSpatial k x) +
        alpha k (x.1 k) * kappa x.2 = 0) := by rfl

/-- Gauge equivalence between `\eqref{eqns:ABS_u}` and `\eqref{eqns:ABS_U}` (`main.tex:672-690`). -/
theorem isH3D4Solution_iff_isABSSolution (S : ABSState K n) {H : ℤ → ℤ → K}
    (hH : IsGaugeH S.lam0 H) (hlam : S.lam0 ≠ 0) :
    IsH3D4Solution S.alpha S.kappa (fun x ↦ H (spatialSum x) x.2 * S.U x) ↔ IsABSSolution S := by
  obtain ⟨hHne, hH1, hH0⟩ := hH
  have hsum (x : LatticeCoord n) : spatialSum x + x.2 = coordSum x := by rw [coordSum_def, add_comm]
  have hH2 (x : LatticeCoord n) :
      H (spatialSum x + 2) x.2 = S.lam (coordSum x) ^ 2 * H (spatialSum x) x.2 := by
    have hl := S.lam_ne_zero hlam (coordSum x); have h0 := hHne (spatialSum x) x.2
    rw [show spatialSum x + 2 = (spatialSum x + 1) + 1 by ring, hH1, hH1,
      show spatialSum x + 1 + x.2 = coordSum x + 1 by linarith [hsum x], hsum x,
      ← ABSState.lam_def, ← ABSState.lam_def, ABSState.lam_add_one]; field_simp
  have hH11 (x : LatticeCoord n) :
      H (spatialSum x + 1) (x.2 + 1) = (S.lam (coordSum x))⁻¹ * H (spatialSum x) x.2 := by
    have hl := S.lam_ne_zero hlam (coordSum x); have h0 := hHne (spatialSum x) x.2
    rw [hH0, hH1, show spatialSum x + 1 + x.2 = coordSum x + 1 by linarith [hsum x], hsum x,
      ← ABSState.lam_def, ← ABSState.lam_def, ABSState.lam_add_one]; field_simp
  refine and_congr (forall_congr' fun i ↦ forall_congr' fun j ↦ forall_congr' fun _ ↦
      forall_congr' fun x ↦ ?_) (forall_congr' fun k ↦ forall_congr' fun x ↦ ?_)
  · simp only [spatialSum_shiftSpatial, shiftSpatial_snd, absSpatialEq_iff]
    rw [show spatialSum x + 1 + 1 = spatialSum x + 2 by ring, hH2 x,
      mul_assoc (S.lam (coordSum x) ^ 2), mul_div_assoc, mul_div_mul_left _ _ (hHne _ _),
      mul_left_comm (S.alpha i _), mul_left_comm (S.alpha j _), ← mul_sub,
      mul_left_comm (S.alpha j _), mul_left_comm (S.alpha i _), ← mul_sub,
      mul_div_mul_left _ _ (hHne _ _)]
  · simp only [spatialSum_shiftZero, spatialSum_shiftSpatial, shiftZero_snd, shiftSpatial_snd,
      absZeroEq_iff]
    have hl := S.lam_ne_zero hlam (coordSum x); have h0 := hHne (spatialSum x) x.2
    rw [hH11 x, hH0, hH1, hsum x, ← ABSState.lam_def, ← mul_eq_zero_iff_left hl]
    field_simp

/-- Explicit non-degenerate witness state over any characteristic-zero field. -/
def absWitnessState (n : ℕ) : ABSState K n where
  alpha i _ := (((i.1 + 2 : ℕ) : K) ^ 2 + 1) / ((i.1 + 2 : ℕ) : K)
  kappa _ := -1
  lam0 := 1
  U x := ∏ i : Fin n, ((i.1 + 2 : ℕ) : K) ^ x.1 i

/-- Non-vacuity: `absWitnessState n` is a non-degenerate solution of `\eqref{eqns:ABS_U}`. -/
theorem absWitnessState_isNonDegenerate_and_solution [CharZero K] (n : ℕ) :
    (absWitnessState (K := K) n).IsNonDegenerate ∧ IsABSSolution (absWitnessState (K := K) n) := by
  let r (i : Fin n) : K := ((i.1 + 2 : ℕ) : K)
  have hr (i : Fin n) : r i ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hα (i : Fin n) (l : ℤ) : (absWitnessState (K := K) n).alpha i l = (r i ^ 2 + 1) / r i := rfl
  have hU (x : LatticeCoord n) : (absWitnessState (K := K) n).U x ≠ 0 := by
    dsimp only [absWitnessState]; exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ zpow_ne_zero _ (hr i)
  have hsh (m : Fin n) (x : LatticeCoord n) :
      (absWitnessState (K := K) n).U (shiftSpatial m x) =
        r m * (absWitnessState (K := K) n).U x := by
    dsimp only [absWitnessState]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m),
      ← Finset.mul_prod_erase Finset.univ (fun k : Fin n ↦ r k ^ x.1 k) (Finset.mem_univ m),
      shiftSpatial_fst, ite_eq_left rfl, zpow_add_one₀ (hr m),
      Finset.prod_congr rfl fun k hk ↦ by
        rw [shiftSpatial_fst, ite_eq_right (Finset.mem_erase.mp hk).1]]; ring
  have hden (x : LatticeCoord n) {i j : Fin n} (hij : i < j) :
      (absWitnessState (K := K) n).alpha j (x.1 j) *
          (absWitnessState (K := K) n).U (shiftSpatial i x) -
        (absWitnessState (K := K) n).alpha i (x.1 i) *
          (absWitnessState (K := K) n).U (shiftSpatial j x) ≠ 0 := by
    have hi := hr i; have hj := hr j
    have hsq : r i ^ 2 - r j ^ 2 ≠ 0 := sub_ne_zero.mpr (by
      simpa [r, Nat.cast_pow] using (Nat.cast_injective (R := K)).ne
        (Nat.ne_of_lt (Nat.pow_lt_pow_left (by omega : i.1 + 2 < j.1 + 2) (by norm_num : 2 ≠ 0))))
    rw [hα, hα, hsh, hsh, show (r j ^ 2 + 1) / r j * (r i * (absWitnessState n).U x) -
        (r i ^ 2 + 1) / r i * (r j * (absWitnessState n).U x) =
      (absWitnessState n).U x * ((r i ^ 2 - r j ^ 2) / (r i * r j)) by field_simp; ring]
    exact mul_ne_zero (hU x) (div_ne_zero hsq (mul_ne_zero hi hj))
  refine ⟨⟨one_ne_zero, fun i _ ↦ div_ne_zero
      (by exact_mod_cast (show (i.1 + 2) ^ 2 + 1 ≠ 0 by positivity)) (hr i), hU, hden⟩,
    fun i j hij x ↦ ?_, fun k x ↦ ?_⟩
  · have hi := hr i; have hj := hr j; have hux := hU x
    rw [absSpatialEq_iff, show (absWitnessState (K := K) n).lam (coordSum x) = 1 from
      altLambda_one_left _, one_pow, one_mul, div_eq_div_iff hux (hden x hij),
      hα, hα, hsh, hsh, hsh]
    field_simp; ring
  · have hk := hr k; have hux := hU x
    rw [absZeroEq_iff, show (absWitnessState (K := K) n).lam (coordSum x) = 1 from
      altLambda_one_left _, show (absWitnessState (K := K) n).kappa x.2 = -1 from rfl,
      show (absWitnessState (K := K) n).U (shiftZero (shiftSpatial k x)) =
        (absWitnessState (K := K) n).U (shiftSpatial k x) from rfl,
      show (absWitnessState (K := K) n).U (shiftZero x) = (absWitnessState (K := K) n).U x from rfl,
      hα, hsh]; field_simp; ring
theorem exists_nonDegenerate_isABSSolution [CharZero K] (n : ℕ) :
    ∃ S : ABSState K n, S.IsNonDegenerate ∧ IsABSSolution S :=
  ⟨absWitnessState n, absWitnessState_isNonDegenerate_and_solution n⟩

/-- 3D consistency (CAC property) of `\eqref{eqn:ABS_u_H3}` around an $H3$/$H3$/$H3$ cube. -/
theorem cac_h3_cube {u u₁ u₂ u₃ a b c : K}
    (hu : u ≠ 0) (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0) (hu₃ : u₃ ≠ 0)
    (h12 : b * u₁ - a * u₂ ≠ 0) (h13 : c * u₁ - a * u₃ ≠ 0) (h23 : c * u₂ - b * u₃ ≠ 0)
    (hΔ : a * (b ^ 2 - c ^ 2) * u₁ + b * (c ^ 2 - a ^ 2) * u₂ +
      c * (a ^ 2 - b ^ 2) * u₃ ≠ 0) :
    let u₁₂ := u * (a * u₁ - b * u₂) / (b * u₁ - a * u₂)
    let u₁₃ := u * (a * u₁ - c * u₃) / (c * u₁ - a * u₃)
    let u₂₃ := u * (b * u₂ - c * u₃) / (c * u₂ - b * u₃)
    let u₁₂₃ := -(a * (b ^ 2 - c ^ 2) * u₂ * u₃ + b * (c ^ 2 - a ^ 2) * u₃ * u₁ +
        c * (a ^ 2 - b ^ 2) * u₁ * u₂) /
      (a * (b ^ 2 - c ^ 2) * u₁ + b * (c ^ 2 - a ^ 2) * u₂ + c * (a ^ 2 - b ^ 2) * u₃)
    (c * u₁₂ - b * u₁₃ ≠ 0 ∧ c * u₁₂ - a * u₂₃ ≠ 0 ∧ b * u₁₃ - a * u₂₃ ≠ 0) ∧
    u₁ * (b * u₁₂ - c * u₁₃) / (c * u₁₂ - b * u₁₃) = u₁₂₃ ∧
    u₂ * (a * u₁₂ - c * u₂₃) / (c * u₁₂ - a * u₂₃) = u₁₂₃ ∧
    u₃ * (a * u₁₃ - b * u₂₃) / (b * u₁₃ - a * u₂₃) = u₁₂₃ := by
  dsimp only
  have hface (v₁ v₂ v₃ p q r : K) (hv₁ : v₁ ≠ 0) (hpq : q * v₁ - p * v₂ ≠ 0)
      (hpr : r * v₁ - p * v₃ ≠ 0)
      (hΔ' : p * (q ^ 2 - r ^ 2) * v₁ + q * (r ^ 2 - p ^ 2) * v₂ +
        r * (p ^ 2 - q ^ 2) * v₃ ≠ 0) :
      r * (u * (p * v₁ - q * v₂) / (q * v₁ - p * v₂)) -
          q * (u * (p * v₁ - r * v₃) / (r * v₁ - p * v₃)) ≠ 0 ∧
      v₁ * (q * (u * (p * v₁ - q * v₂) / (q * v₁ - p * v₂)) -
          r * (u * (p * v₁ - r * v₃) / (r * v₁ - p * v₃))) /
        (r * (u * (p * v₁ - q * v₂) / (q * v₁ - p * v₂)) -
          q * (u * (p * v₁ - r * v₃) / (r * v₁ - p * v₃))) =
      -(p * (q ^ 2 - r ^ 2) * v₂ * v₃ + q * (r ^ 2 - p ^ 2) * v₃ * v₁ +
        r * (p ^ 2 - q ^ 2) * v₁ * v₂) /
      (p * (q ^ 2 - r ^ 2) * v₁ + q * (r ^ 2 - p ^ 2) * v₂ + r * (p ^ 2 - q ^ 2) * v₃) := by
    have hsub (s t x₁ y₁ x₂ y₂ : K) (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0) :
        s * (x₁ / y₁) - t * (x₂ / y₂) = (s * x₁ * y₂ - y₁ * (t * x₂)) / (y₁ * y₂) := by
      rw [mul_div_assoc', mul_div_assoc', div_sub_div _ _ hy₁ hy₂]
    have hden_eq : r * (u * (p * v₁ - q * v₂) / (q * v₁ - p * v₂)) -
        q * (u * (p * v₁ - r * v₃) / (r * v₁ - p * v₃)) =
        -(u * v₁) * (p * (q ^ 2 - r ^ 2) * v₁ + q * (r ^ 2 - p ^ 2) * v₂ +
          r * (p ^ 2 - q ^ 2) * v₃) / ((q * v₁ - p * v₂) * (r * v₁ - p * v₃)) := by
      rw [hsub r q _ _ _ _ hpq hpr]; congr 1; ring
    refine ⟨?_, ?_⟩
    · rw [hden_eq]
      exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero hu hv₁)) hΔ')
        (mul_ne_zero hpq hpr)
    · rw [hden_eq, hsub q r _ _ _ _ hpq hpr, mul_div_assoc',
        div_div_div_cancel_right₀ (mul_ne_zero hpq hpr),
        show v₁ * (q * (u * (p * v₁ - q * v₂)) * (r * v₁ - p * v₃) - (q * v₁ - p * v₂) *
            (r * (u * (p * v₁ - r * v₃)))) = -(u * v₁) * -(p * (q ^ 2 - r ^ 2) * v₂ * v₃ +
            q * (r ^ 2 - p ^ 2) * v₃ * v₁ + r * (p ^ 2 - q ^ 2) * v₁ * v₂) by ring,
        mul_div_mul_left _ _ (neg_ne_zero.mpr (mul_ne_zero hu hv₁))]
  have hsym (p q x y : K) : u * (p * x - q * y) / (q * x - p * y) =
      u * (q * y - p * x) / (p * y - q * x) := by rw [← neg_div_neg_eq]; congr 1 <;> ring
  have hf1 := hface u₁ u₂ u₃ a b c hu₁ h12 h13 hΔ
  have hf2 := hface u₂ u₁ u₃ b a c hu₂ (fun h ↦ h12 (by linear_combination -h)) h23
    (fun h ↦ hΔ (by linear_combination -h))
  have hf3 := hface u₃ u₁ u₂ c a b hu₃ (fun h ↦ h13 (by linear_combination -h))
    (fun h ↦ h23 (by linear_combination -h)) (fun h ↦ hΔ (by linear_combination h))
  rw [← hsym a b u₁ u₂] at hf2
  rw [← hsym a c u₁ u₃, ← hsym b c u₂ u₃] at hf3
  refine ⟨⟨hf1.1, hf2.1, hf3.1⟩, hf1.2, ?_, ?_⟩
  · rw [hf2.2, ← neg_div_neg_eq]; congr 1 <;> ring
  · rw [hf3.2]; congr 1 <;> ring

/-- Non-vacuity witness over `ℚ` jointly satisfying all hypotheses of `cac_h3_cube`. -/
theorem cac_h3_cube_nonvacuous :
    ∃ u u₁ u₂ u₃ a b c : ℚ,
      u ≠ 0 ∧ u₁ ≠ 0 ∧ u₂ ≠ 0 ∧ u₃ ≠ 0 ∧
      b * u₁ - a * u₂ ≠ 0 ∧ c * u₁ - a * u₃ ≠ 0 ∧ c * u₂ - b * u₃ ≠ 0 ∧
      a * (b ^ 2 - c ^ 2) * u₁ + b * (c ^ 2 - a ^ 2) * u₂ +
        c * (a ^ 2 - b ^ 2) * u₃ ≠ 0 := by
  refine ⟨1, 1, 1, 2, 1, 2, 3, ?_⟩; norm_num

/-- 3D consistency (CAC property) of `\eqref{eqns:ABS_u}` around a mixed $H3$/$D4$/$D4$ cube. -/
theorem cac_h3_d4_cube {u u₁ u₂ u₀ a b k : K}
    (hu : u ≠ 0) (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0) (hu₀ : u₀ ≠ 0)
    (h12num : a * u₁ - b * u₂ ≠ 0) (h12den : b * u₁ - a * u₂ ≠ 0) :
    let u₁₂ := u * (a * u₁ - b * u₂) / (b * u₁ - a * u₂)
    let u₀₁ := -u * (u₀ / u₁ + a * k)
    let u₀₂ := -u * (u₀ / u₂ + b * k)
    (u₁₂ ≠ 0 ∧ b * u₀₁ - a * u₀₂ ≠ 0) ∧
    u₀ * (a * u₀₁ - b * u₀₂) / (b * u₀₁ - a * u₀₂) = -u₁ * (u₀₁ / u₁₂ + b * k) ∧
    -u₁ * (u₀₁ / u₁₂ + b * k) = -u₂ * (u₀₂ / u₁₂ + a * k) := by
  dsimp only
  have hu₁₂ : u * (a * u₁ - b * u₂) / (b * u₁ - a * u₂) ≠ 0 :=
    div_ne_zero (mul_ne_zero hu h12num) h12den
  have hd0_eq : b * (-u * (u₀ / u₁ + a * k)) - a * (-u * (u₀ / u₂ + b * k)) =
      u * u₀ * (a * u₁ - b * u₂) / (u₁ * u₂) := by field_simp; ring
  have hd0 : b * (-u * (u₀ / u₁ + a * k)) - a * (-u * (u₀ / u₂ + b * k)) ≠ 0 := by
    rw [hd0_eq]; exact div_ne_zero (mul_ne_zero (mul_ne_zero hu hu₀) h12num) (mul_ne_zero hu₁ hu₂)
  have hface (x p q : K) (hx : x ≠ 0) :
      -x * (-u * (u₀ / x + p * k) / (u * (a * u₁ - b * u₂) / (b * u₁ - a * u₂)) + q * k) =
      ((u₀ + p * k * x) * (b * u₁ - a * u₂) - x * q * k * (a * u₁ - b * u₂)) /
        (a * u₁ - b * u₂) := by
    field_simp; ring
  have hr1 := hface u₁ a b hu₁; have hr2 := hface u₂ b a hu₂
  exact ⟨⟨hu₁₂, hd0⟩,
    by rw [hr1, div_eq_div_iff hd0 h12num, hd0_eq]; field_simp [hu₁, hu₂]; ring,
    by rw [hr1, hr2]; congr 1; ring⟩

/-- Non-vacuity witness over `ℚ` jointly satisfying all hypotheses and non-zero denominator
conditions of `cac_h3_d4_cube`. -/
theorem cac_h3_d4_cube_nonvacuous :
    ∃ u u₁ u₂ u₀ a b k : ℚ,
      u ≠ 0 ∧ u₁ ≠ 0 ∧ u₂ ≠ 0 ∧ u₀ ≠ 0 ∧ a * u₁ - b * u₂ ≠ 0 ∧ b * u₁ - a * u₂ ≠ 0 ∧
      (u * (a * u₁ - b * u₂) / (b * u₁ - a * u₂) ≠ 0 ∧
        b * (-u * (u₀ / u₁ + a * k)) - a * (-u * (u₀ / u₂ + b * k)) ≠ 0) := by
  refine ⟨1, 1, 1, 1, 2, 1, 1, ?_⟩; norm_num

end GaugeAndConsistency

section LiftedWeylAction

/-- Cyclic permutation $j \mapsto (j + 1) \bmod n$ on `Fin n`. -/
def cycFin {n : ℕ} (hn : 2 ≤ n) : Equiv.Perm (Fin n) where
  toFun j := if hj : j.1 + 1 < n then ⟨j.1 + 1, hj⟩ else ⟨0, by omega⟩
  invFun j := if j.1 = 0 then ⟨n - 1, by omega⟩ else ⟨j.1 - 1, by omega⟩
  left_inv j := by
    have := j.2; dsimp only; by_cases hj : j.1 + 1 < n
    · rw [dite_eq_left hj, ite_eq_right (by dsimp only; omega)]
      exact Fin.ext (by dsimp only; omega)
    · rw [dite_eq_right hj, ite_eq_left rfl]; exact Fin.ext (by dsimp only; omega)
  right_inv j := by
    have := j.2; dsimp only; by_cases hj0 : j.1 = 0
    · rw [ite_eq_left hj0, dite_eq_right (by dsimp only; omega)]
      exact Fin.ext (by dsimp only; omega)
    · rw [ite_eq_right hj0, dite_eq_left (by dsimp only; omega)]
      exact Fin.ext (by dsimp only; omega)
theorem cycFin_eq_of_lt {n : ℕ} (hn : 2 ≤ n) {j : Fin n} (hj : j.1 + 1 < n) :
    cycFin hn j = ⟨j.1 + 1, hj⟩ := dite_eq_left hj
theorem cycFin_last {n : ℕ} (hn : 2 ≤ n) {j : Fin n} (hj : ¬ j.1 + 1 < n) :
    cycFin hn j = ⟨0, by omega⟩ := dite_eq_right hj

/-- Index permutation $(j, l) \mapsto (j + 1, l)$ (wrapping $(n - 1, l) \mapsto (0, l + 1)$). -/
def piAlphaEquiv {n : ℕ} (hn : 2 ≤ n) : Equiv.Perm (Fin n × ℤ) where
  toFun p := if hj : p.1.1 + 1 < n then (⟨p.1.1 + 1, hj⟩, p.2) else (⟨0, by omega⟩, p.2 + 1)
  invFun p := if p.1.1 = 0 then (⟨n - 1, by omega⟩, p.2 - 1) else (⟨p.1.1 - 1, by omega⟩, p.2)
  left_inv := fun ⟨j, l⟩ ↦ by
    have := j.2; dsimp only; by_cases hj : j.1 + 1 < n
    · rw [dite_eq_left hj, ite_eq_right (by dsimp only; omega)]
      exact Prod.ext (Fin.ext (by dsimp only; omega)) rfl
    · rw [dite_eq_right hj, ite_eq_left rfl, add_sub_cancel_right]
      exact Prod.ext (Fin.ext (by dsimp only; omega)) rfl
  right_inv := fun ⟨j, l⟩ ↦ by
    have := j.2; dsimp only; by_cases hj0 : j.1 = 0
    · rw [ite_eq_left hj0, dite_eq_right (by dsimp only; omega), sub_add_cancel]
      exact Prod.ext (Fin.ext hj0.symm) rfl
    · rw [ite_eq_right hj0, dite_eq_left (by dsimp only; omega)]
      exact Prod.ext (Fin.ext (by dsimp only; omega)) rfl
theorem piAlphaEquiv_apply {n : ℕ} (hn : 2 ≤ n) (p : Fin n × ℤ) : piAlphaEquiv hn p =
    if hj : p.1.1 + 1 < n then (⟨p.1.1 + 1, hj⟩, p.2) else (⟨0, by omega⟩, p.2 + 1) := by rfl
theorem piAlphaEquiv_symm_apply {n : ℕ} (hn : 2 ≤ n) (p : Fin n × ℤ) :
    (piAlphaEquiv hn).symm p =
      if p.1.1 = 0 then (⟨n - 1, by omega⟩, p.2 - 1) else (⟨p.1.1 - 1, by omega⟩, p.2) := by rfl

theorem latticeS_shiftSpatial {n : ℕ} (hn : 2 ≤ n) (k : Fin (n - 1)) (i : Fin n)
    (x : LatticeCoord n) : latticeS hn k (shiftSpatial i x) =
      shiftSpatial (Equiv.swap ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ i) (latticeS hn k x) := by
  ext j
  · simp only [latticeS_apply_fst, shiftSpatial_fst]
    by_cases hj : Equiv.swap (⟨k.1, by omega⟩ : Fin n) ⟨k.1 + 1, by omega⟩ j = i
    · rw [ite_eq_left hj, ite_eq_left (by rw [← hj, Equiv.swap_apply_self])]
    · rw [ite_eq_right hj, ite_eq_right fun h ↦ hj (by rw [h, Equiv.swap_apply_self])]
  · rfl
theorem latticeS_shiftZero {n : ℕ} (hn : 2 ≤ n) (k : Fin (n - 1)) (x : LatticeCoord n) :
    latticeS hn k (shiftZero x) = shiftZero (latticeS hn k x) := rfl
theorem latticePi_shiftSpatial {n : ℕ} (hn : 2 ≤ n) (i : Fin n) (x : LatticeCoord n) :
    latticePi hn (shiftSpatial i x) = shiftSpatial (cycFin hn i) (latticePi hn x) := by
  have hi := i.2; ext j
  · have hj := j.2; simp only [latticePi_apply_fst, shiftSpatial_fst]
    by_cases hi1 : i.1 + 1 < n
    · rw [cycFin_eq_of_lt hn hi1]; simp only [Fin.ext_iff]; split_ifs <;> omega
    · rw [cycFin_last hn hi1]; simp only [Fin.ext_iff]; split_ifs <;> omega
  · rfl
theorem latticePi_shiftZero {n : ℕ} (hn : 2 ≤ n) (x : LatticeCoord n) :
    latticePi hn (shiftZero x) = shiftZero (latticePi hn x) := rfl
theorem latticeW1_shiftSpatial_rev {n : ℕ} (hn : 2 ≤ n) (i : Fin n) (x : LatticeCoord n) :
    shiftSpatial (Fin.rev i) (latticeW1 hn (shiftSpatial i x)) = latticeW1 hn x := by
  have hi := i.2; ext j
  · have hj := j.2; simp only [shiftSpatial_fst, latticeW1_apply_fst, Fin.ext_iff, Fin.val_rev]
    split_ifs <;> omega
  · rfl
theorem latticeW1_shiftZero {n : ℕ} (hn : 2 ≤ n) (x : LatticeCoord n) :
    shiftZero (latticeW1 hn (shiftZero x)) = latticeW1 hn x :=
  Prod.ext rfl (by simp only [shiftZero_snd, latticeW1_apply_snd]; ring)

/-- Lifted reflection $s_{k+1}$ (`k : Fin (n - 1)`) on `ABSState K n`. -/
def stateActS {K : Type*} {n : ℕ} (hn : 2 ≤ n) (k : Fin (n - 1)) : Equiv.Perm (ABSState K n) :=
  Function.Involutive.toPerm
    (fun S ↦ { alpha := fun j l ↦ S.alpha (Equiv.swap ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ j) l
               kappa := S.kappa, lam0 := S.lam0, U := fun x ↦ S.U (latticeS hn k x) })
    (fun S ↦ ABSState.ext (funext fun _ ↦ funext fun _ ↦ by simp) rfl rfl (funext fun x ↦ by
      change S.U ((latticeS hn k * latticeS hn k) x) = S.U x; rw [latticeS_mul_self]; rfl))
@[simp] theorem stateActS_alpha {K : Type*} {n : ℕ} (hn : 2 ≤ n) (k : Fin (n - 1))
    (S : ABSState K n) (j : Fin n) (l : ℤ) : (stateActS hn k S).alpha j l =
      S.alpha (Equiv.swap ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ j) l := by rfl
@[simp] theorem stateActS_kappa {K : Type*} {n : ℕ} (hn : 2 ≤ n) (k : Fin (n - 1))
    (S : ABSState K n) (l : ℤ) : (stateActS hn k S).kappa l = S.kappa l := by rfl
@[simp] theorem stateActS_lam0 {K : Type*} {n : ℕ} (hn : 2 ≤ n) (k : Fin (n - 1))
    (S : ABSState K n) : (stateActS hn k S).lam0 = S.lam0 := by rfl
@[simp] theorem stateActS_lam {K : Type*} [Field K] {n : ℕ} (hn : 2 ≤ n) (k : Fin (n - 1))
    (S : ABSState K n) (l : ℤ) : (stateActS hn k S).lam l = S.lam l := by rfl
@[simp] theorem stateActS_U {K : Type*} {n : ℕ} (hn : 2 ≤ n) (k : Fin (n - 1))
    (S : ABSState K n) (x : LatticeCoord n) : (stateActS hn k S).U x = S.U (latticeS hn k x) := by
  rfl
@[simp] theorem stateActS_mul_self {K : Type*} {n : ℕ} (hn : 2 ≤ n) (k : Fin (n - 1)) :
    stateActS (K := K) hn k * stateActS hn k = 1 := Equiv.ext fun S ↦ (stateActS hn k).left_inv S
@[simp] theorem stateActS_inv {K : Type*} {n : ℕ} (hn : 2 ≤ n) (k : Fin (n - 1)) :
    (stateActS (K := K) hn k)⁻¹ = stateActS hn k := by rfl

variable {K : Type*} [Field K] {n : ℕ}

/-- Lifted cyclic shift $\pi$ on `ABSState K n` (`\eqref{eqns:trans_general_U}`). -/
def stateActPi (hn : 2 ≤ n) : Equiv.Perm (ABSState K n) where
  toFun S := { alpha := fun j l ↦ S.alpha (piAlphaEquiv hn (j, l)).1 (piAlphaEquiv hn (j, l)).2
               kappa := S.kappa, lam0 := S.lam0⁻¹, U := fun x ↦ S.U (latticePi hn x) }
  invFun S := { alpha := fun j l ↦
                  S.alpha ((piAlphaEquiv hn).symm (j, l)).1 ((piAlphaEquiv hn).symm (j, l)).2
                kappa := S.kappa, lam0 := S.lam0⁻¹, U := fun x ↦ S.U ((latticePi hn)⁻¹ x) }
  left_inv S := ABSState.ext (funext fun j ↦ funext fun l ↦ by
      change S.alpha (piAlphaEquiv hn ((piAlphaEquiv hn).symm (j, l))).1 _ = _; simp)
    rfl (inv_inv S.lam0) (funext fun x ↦ congrArg S.U (perm_apply_inv (latticePi hn) x))
  right_inv S := ABSState.ext (funext fun j ↦ funext fun l ↦ by
      change S.alpha ((piAlphaEquiv hn).symm (piAlphaEquiv hn (j, l))).1 _ = _; simp)
    rfl (inv_inv S.lam0) (funext fun x ↦ congrArg S.U (perm_inv_apply (latticePi hn) x))
@[simp] theorem stateActPi_alpha (hn : 2 ≤ n) (S : ABSState K n) (j : Fin n) (l : ℤ) :
    (stateActPi hn S).alpha j l =
      if hj : j.1 + 1 < n then S.alpha ⟨j.1 + 1, hj⟩ l else S.alpha ⟨0, by omega⟩ (l + 1) := by
  change S.alpha (piAlphaEquiv hn (j, l)).1 (piAlphaEquiv hn (j, l)).2 = _
  rw [piAlphaEquiv_apply]; split_ifs <;> rfl
@[simp] theorem stateActPi_kappa (hn : 2 ≤ n) (S : ABSState K n) (l : ℤ) :
    (stateActPi hn S).kappa l = S.kappa l := by rfl
@[simp] theorem stateActPi_lam0 (hn : 2 ≤ n) (S : ABSState K n) :
    (stateActPi hn S).lam0 = S.lam0⁻¹ := by rfl
@[simp] theorem stateActPi_lam (hn : 2 ≤ n) (S : ABSState K n) (l : ℤ) :
    (stateActPi hn S).lam l = (S.lam l)⁻¹ := by simp [ABSState.lam_def]
@[simp] theorem stateActPi_U (hn : 2 ≤ n) (S : ABSState K n) (x : LatticeCoord n) :
    (stateActPi hn S).U x = S.U (latticePi hn x) := by rfl
@[simp] theorem stateActPi_symm_alpha (hn : 2 ≤ n) (S : ABSState K n) (j : Fin n) (l : ℤ) :
    ((stateActPi hn).symm S).alpha j l =
      if j.1 = 0 then S.alpha ⟨n - 1, by omega⟩ (l - 1) else S.alpha ⟨j.1 - 1, by omega⟩ l := by
  change S.alpha ((piAlphaEquiv hn).symm (j, l)).1 ((piAlphaEquiv hn).symm (j, l)).2 = _
  rw [piAlphaEquiv_symm_apply]; split_ifs <;> rfl
@[simp] theorem stateActPi_symm_lam0 (hn : 2 ≤ n) (S : ABSState K n) :
    ((stateActPi hn).symm S).lam0 = S.lam0⁻¹ := by rfl
@[simp] theorem stateActPi_symm_U (hn : 2 ≤ n) (S : ABSState K n) (x : LatticeCoord n) :
    ((stateActPi hn).symm S).U x = S.U ((latticePi hn)⁻¹ x) := by rfl
theorem stateActPi_alpha_coord (hn : 2 ≤ n) (S : ABSState K n) (i : Fin n) (x : LatticeCoord n) :
    (stateActPi hn S).alpha i (x.1 i) =
      S.alpha (cycFin hn i) ((latticePi hn x).1 (cycFin hn i)) := by
  have hi := i.2; simp only [stateActPi_alpha]
  by_cases hi1 : i.1 + 1 < n
  · rw [dite_eq_left hi1, cycFin_eq_of_lt hn hi1, latticePi_apply_fst,
      ite_eq_right (by dsimp only; omega)]
    exact congrArg (S.alpha ⟨i.1 + 1, hi1⟩) (congrArg x.1 (Fin.ext (by dsimp only; omega)))
  · rw [dite_eq_right hi1, cycFin_last hn hi1, latticePi_apply_fst, ite_eq_left rfl]
    exact congrArg (S.alpha ⟨0, by omega⟩)
      (congrArg (· + 1) (congrArg x.1 (Fin.ext (by dsimp only; omega))))

/-- Lifted involution $w_1$ on `ABSState K n` (`\eqref{eqns:trans_general_U}`). -/
def stateActW1 (hn : 2 ≤ n) : Equiv.Perm (ABSState K n) :=
  Function.Involutive.toPerm
    (fun S ↦ { alpha := fun j l ↦ S.alpha (Fin.rev j) (-l - 1), kappa := fun l ↦ S.kappa (-l - 2)
               lam0 := S.lam0⁻¹, U := fun x ↦ (S.U (latticeW1 hn x))⁻¹ })
    (fun S ↦ ABSState.ext (funext fun _ ↦ funext fun _ ↦ by dsimp only; simp [Fin.rev_rev])
      (funext fun _ ↦ by dsimp only; congr 1; ring) (inv_inv S.lam0) (funext fun x ↦ by
        dsimp only; rw [inv_inv]
        change S.U ((latticeW1 hn * latticeW1 hn) x) = S.U x; rw [latticeW1_mul_self]; rfl))
@[simp] theorem stateActW1_alpha (hn : 2 ≤ n) (S : ABSState K n) (j : Fin n) (l : ℤ) :
    (stateActW1 hn S).alpha j l = S.alpha (Fin.rev j) (-l - 1) := by rfl
@[simp] theorem stateActW1_kappa (hn : 2 ≤ n) (S : ABSState K n) (l : ℤ) :
    (stateActW1 hn S).kappa l = S.kappa (-l - 2) := by rfl
@[simp] theorem stateActW1_lam0 (hn : 2 ≤ n) (S : ABSState K n) :
    (stateActW1 hn S).lam0 = S.lam0⁻¹ := by rfl
@[simp] theorem stateActW1_lam (hn : 2 ≤ n) (S : ABSState K n) (l : ℤ) :
    (stateActW1 hn S).lam l = (S.lam l)⁻¹ := by simp [ABSState.lam_def]
@[simp] theorem stateActW1_U (hn : 2 ≤ n) (S : ABSState K n) (x : LatticeCoord n) :
    (stateActW1 hn S).U x = (S.U (latticeW1 hn x))⁻¹ := by rfl
@[simp] theorem stateActW1_mul_self (hn : 2 ≤ n) :
    stateActW1 (K := K) hn * stateActW1 hn = 1 := Equiv.ext fun S ↦ (stateActW1 hn).left_inv S
@[simp] theorem stateActW1_inv (hn : 2 ≤ n) :
    (stateActW1 (K := K) hn)⁻¹ = stateActW1 hn := by rfl

omit [Field K] in
/-- Coxeter $A_{n-1}$-liftability of the opposite reflections `stateActS`. -/
theorem stateActS_op_isLiftable (hn : 2 ≤ n) :
    CoxeterMatrix.IsLiftable (CoxeterMatrix.A (n - 1))
      (fun k ↦ MulOpposite.op (stateActS (K := K) hn k)) := by
  let sw (k : Fin (n - 1)) : Equiv.Perm (Fin n) := Equiv.swap ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩
  have hS_pow (k k' : Fin (n - 1)) (m : ℕ) (S : ABSState K n) :
      (((stateActS (K := K) hn k' * stateActS hn k) ^ m : Equiv.Perm _) S) =
        { alpha := fun j l ↦ S.alpha (((sw k * sw k') ^ m) j) l, kappa := S.kappa, lam0 := S.lam0
          U := fun x ↦ S.U (((latticeS hn k * latticeS hn k') ^ m) x) } := by
    induction m generalizing S with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply, ih]
      exact ABSState.ext (funext fun _ ↦ funext fun _ ↦ by simp [pow_succ, sw]) rfl rfl
        (funext fun _ ↦ by simp [pow_succ])
  intro k k'; rw [← MulOpposite.op_mul, ← MulOpposite.op_pow]
  refine congrArg MulOpposite.op (Equiv.ext fun S ↦ ?_)
  rw [hS_pow]; have hl := (latticeS_isLiftable hn) k k'
  have hact (m : ℕ) (x : LatticeCoord n) (j : Fin n) :
      (((latticeS hn k * latticeS hn k') ^ m) x).1 j = x.1 (((sw k' * sw k) ^ m) j) := by
    induction m generalizing j with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', pow_succ, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.Perm.coe_mul,
        Function.comp_apply, latticeS_apply_fst, latticeS_apply_fst, ih]; rfl
  have hsw1 : (sw k' * sw k) ^ CoxeterMatrix.A (n - 1) k k' = 1 := Equiv.ext fun j ↦ by
    have hx := hact (CoxeterMatrix.A (n - 1) k k') (fun i : Fin n ↦ if i = j then 1 else 0, 0) j
    rw [hl, Equiv.Perm.coe_one, id] at hx; dsimp only [Equiv.Perm.coe_one, id] at hx ⊢
    rw [ite_eq_left rfl] at hx; by_contra hne; rw [ite_eq_right hne] at hx; exact one_ne_zero hx
  have hsw : (sw k * sw k') ^ CoxeterMatrix.A (n - 1) k k' = 1 := by
    rw [show sw k * sw k' = (sw k' * sw k)⁻¹ by rw [mul_inv_rev]; simp [sw], inv_pow, hsw1, inv_one]
  exact ABSState.ext (funext fun _ ↦ funext fun _ ↦ by rw [hsw]; rfl) rfl rfl
    (funext fun _ ↦ by rw [hl]; rfl)

theorem stateActW1_mul_stateActS (hn : 2 ≤ n) (k : Fin (n - 1)) :
    stateActW1 (K := K) hn * stateActS hn k = stateActS hn (Fin.rev k) * stateActW1 hn := by
  have hk := k.2
  refine Equiv.ext fun S ↦
    ABSState.ext (funext fun j ↦ funext fun l ↦ ?_) rfl rfl (funext fun x ↦ ?_)
  · have hj := j.2
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, stateActW1_alpha, stateActS_alpha,
      Equiv.swap_apply_def, Fin.ext_iff, Fin.val_rev]
    split_ifs <;> first | rfl |
      exact congrArg (fun m ↦ S.alpha m (-l - 1)) (Fin.ext (by simp only [Fin.val_rev]; omega))
  · simp only [Equiv.Perm.coe_mul, Function.comp_apply, stateActW1_U, stateActS_U]
    have h := latticeW1_mul_latticeS hn (Fin.rev k)
    rw [show (⟨n - 2 - (Fin.rev k).1, by omega⟩ : Fin (n - 1)) = k from
      Fin.ext (by simp only [Fin.val_rev]; omega)] at h
    exact congrArg (fun y ↦ (S.U y)⁻¹) (DFunLike.congr_fun h.symm x)

theorem stateActS_mul_stateActPi (hn : 2 ≤ n) (k : Fin (n - 1)) (hk : k.1 + 1 < n - 1) :
    stateActS (K := K) hn k * stateActPi hn = stateActPi hn * stateActS hn ⟨k.1 + 1, hk⟩ := by
  have hkl := k.2
  refine Equiv.ext fun S ↦ ABSState.ext (funext fun j ↦ funext fun l ↦ ?_) rfl rfl
    (funext fun x ↦ congrArg S.U (DFunLike.congr_fun (latticePi_mul_latticeS hn k hk) x))
  have hj := j.2
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, stateActS_alpha, stateActPi_alpha]
  by_cases h1 : j = ⟨k.1, by omega⟩
  · rw [h1, Equiv.swap_apply_left, dite_eq_left (by dsimp only; omega),
      dite_eq_left (by dsimp only; omega), Equiv.swap_apply_left]
  · by_cases h2 : j = ⟨k.1 + 1, by omega⟩
    · rw [h2, Equiv.swap_apply_right, dite_eq_left (by dsimp only; omega),
        dite_eq_left (by dsimp only; omega), Equiv.swap_apply_right]
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; by_cases h3 : j.1 + 1 < n
      · rw [dite_eq_left h3, dite_eq_left h3, Equiv.swap_apply_of_ne_of_ne
          (fun h ↦ h1 (Fin.ext (by have := congrArg Fin.val h; dsimp only at this ⊢; omega)))
          (fun h ↦ h2 (Fin.ext (by have := congrArg Fin.val h; dsimp only at this ⊢; omega)))]
      · rw [dite_eq_right h3, dite_eq_right h3, Equiv.swap_apply_of_ne_of_ne
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])]

theorem stateActS_last_mul_stateActPi_sq (hn : 2 ≤ n) :
    stateActS (K := K) hn ⟨n - 2, by omega⟩ * stateActPi hn ^ 2 =
      stateActPi hn ^ 2 * stateActS hn ⟨0, by omega⟩ := by
  refine Equiv.ext fun S ↦ ABSState.ext (funext fun j ↦ funext fun l ↦ ?_) rfl rfl
    (funext fun x ↦ by
      have h := latticePi_sq_mul_latticeS_last hn; rw [sq] at h
      simpa [sq] using congrArg S.U (DFunLike.congr_fun h x))
  have hj := j.2
  simp only [sq, Equiv.Perm.coe_mul, Function.comp_apply, stateActS_alpha, stateActPi_alpha]
  by_cases h1 : j = ⟨n - 2, by omega⟩
  · rw [h1, Equiv.swap_apply_left, dite_eq_right (by dsimp only; omega), dite_eq_left (by omega),
      dite_eq_left (by dsimp only; omega), dite_eq_right (by dsimp only; omega),
      Equiv.swap_apply_left]
  · by_cases h2 : j = ⟨n - 2 + 1, by omega⟩
    · rw [h2, Equiv.swap_apply_right, dite_eq_left (by dsimp only; omega),
        dite_eq_right (by dsimp only; omega), dite_eq_right (by dsimp only; omega),
        dite_eq_left (by omega), Equiv.swap_apply_right]
    · have hj1 : j.1 + 1 < n := by by_contra hc; exact h2 (Fin.ext (by dsimp only; omega))
      have hj2 : j.1 + 1 + 1 < n := by by_contra hc; exact h1 (Fin.ext (by dsimp only; omega))
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2, dite_eq_left hj1, dite_eq_left hj2, dite_eq_left hj1,
        dite_eq_left hj2, Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff])]

theorem stateActW1_mul_stateActPi_sq (hn : 2 ≤ n) :
    (stateActW1 (K := K) hn * stateActPi hn) ^ 2 = 1 := by
  refine Equiv.ext fun S ↦ ABSState.ext (funext fun j ↦ funext fun l ↦ ?_)
    (funext fun _ ↦ by simp [sq]) (by simp [sq]) (funext fun x ↦ by
      simp only [sq, Equiv.Perm.coe_mul, Function.comp_apply, stateActW1_U, stateActPi_U,
        Equiv.Perm.coe_one, id, inv_inv]
      change S.U ((latticeR hn * latticeR hn) x) = S.U x; rw [latticeR_mul_self]; rfl)
  have hj := j.2
  simp only [sq, Equiv.Perm.coe_mul, Function.comp_apply, stateActW1_alpha, stateActPi_alpha,
    Equiv.Perm.coe_one, id]
  by_cases hj0 : j.1 = 0
  · rw [dite_eq_right (by simp only [Fin.val_rev]; omega),
      dite_eq_right (by simp only [Fin.val_rev]; omega)]
    congr 1; · exact Fin.ext hj0.symm
    · ring
  · rw [dite_eq_left (by simp only [Fin.val_rev]; omega),
      dite_eq_left (by simp only [Fin.val_rev]; omega)]
    congr 1; · exact Fin.ext (by simp only [Fin.val_rev]; omega)
    · ring

/-- Contravariant homomorphism $\widetilde{W}((A_{n-1} \rtimes A_1)^{(1)}) \to^*
(\mathrm{Perm}(\mathrm{ABSState}\, K\, n))^{\mathrm{op}}$ realizing `\eqref{eqns:trans_general_U}`.
-/
def stateExtHom (hn : 2 ≤ n) :
    ExtendedAffineAnSemidirectA1Group n →* (Equiv.Perm (ABSState K n))ᵐᵒᵖ :=
  liftFromReducedGens hn
    (fun k ↦ MulOpposite.op (stateActS hn k)) (MulOpposite.op (stateActW1 hn))
    (MulOpposite.op (stateActPi hn)) (stateActS_op_isLiftable hn)
    (by rw [sq, ← MulOpposite.op_mul, stateActW1_mul_self]; rfl)
    (fun k ↦ by
      rw [← MulOpposite.op_inv, ← MulOpposite.op_mul, ← MulOpposite.op_mul, stateActW1_inv,
        ← mul_assoc, stateActW1_mul_stateActS hn k, mul_assoc, stateActW1_mul_self, mul_one])
    ⟨fun k hk ↦ by
      rw [← MulOpposite.op_inv, ← MulOpposite.op_mul, ← MulOpposite.op_mul,
        stateActS_mul_stateActPi hn k hk, inv_mul_cancel_left],
     by
      rw [← MulOpposite.op_pow, ← MulOpposite.op_inv, ← MulOpposite.op_mul, ← MulOpposite.op_mul,
        stateActS_last_mul_stateActPi_sq hn, inv_mul_cancel_left]⟩
    (by rw [← MulOpposite.op_mul, ← MulOpposite.op_pow, stateActW1_mul_stateActPi_sq hn]; rfl)

/-- Action of $g \in \widetilde{W}((A_{n-1} \rtimes A_1)^{(1)})$ on `S : ABSState K n`. -/
def stateAct (hn : 2 ≤ n) (g : ExtendedAffineAnSemidirectA1Group n) (S : ABSState K n) :
    ABSState K n := (stateExtHom hn g).unop S
theorem stateAct_def (hn : 2 ≤ n) (g : ExtendedAffineAnSemidirectA1Group n) (S : ABSState K n) :
    stateAct hn g S = (stateExtHom hn g).unop S := by rfl
@[simp] theorem stateAct_one (hn : 2 ≤ n) (S : ABSState K n) : stateAct hn 1 S = S := by
  simp [stateAct_def]
@[simp] theorem stateAct_mul (hn : 2 ≤ n) (g₁ g₂ : ExtendedAffineAnSemidirectA1Group n)
    (S : ABSState K n) : stateAct hn (g₁ * g₂) S = stateAct hn g₂ (stateAct hn g₁ S) := by
  simp [stateAct_def, map_mul]
@[simp] theorem stateAct_sGen_succ (hn : 2 ≤ n) (k : Fin (n - 1)) (hk : k.1 + 1 < n)
    (S : ABSState K n) : stateAct hn (sGen ⟨k.1 + 1, hk⟩) S = stateActS hn k S := by
  rw [stateAct_def, stateExtHom, liftFromReducedGens_sGen_succ]; rfl
@[simp] theorem stateAct_wGen_one (hn : 2 ≤ n) (S : ABSState K n) :
    stateAct hn (wGen 1) S = stateActW1 hn S := by
  rw [stateAct_def, stateExtHom, liftFromReducedGens_wGen_one]; rfl
@[simp] theorem stateAct_piGen (hn : 2 ≤ n) (S : ABSState K n) :
    stateAct hn (piGen n) S = stateActPi hn S := by
  rw [stateAct_def, stateExtHom, liftFromReducedGens_piGen]; rfl
@[simp] theorem stateAct_sGen_zero (hn : 2 ≤ n) (h0 : 0 < n) (S : ABSState K n) :
    stateAct hn (sGen ⟨0, h0⟩) S =
      stateActPi hn (stateActS hn ⟨0, by omega⟩ ((stateActPi hn)⁻¹ S)) := by
  rw [stateAct_def, stateExtHom, liftFromReducedGens_sGen_zero]; rfl
@[simp] theorem stateAct_wGen_zero (hn : 2 ≤ n) (S : ABSState K n) :
    stateAct hn (wGen 0) S = stateActW1 hn (stateActPi hn (stateActPi hn S)) := by
  rw [stateAct_def, stateExtHom, liftFromReducedGens_wGen_zero, sq]; rfl
@[simp] theorem stateAct_rGen (hn : 2 ≤ n) (S : ABSState K n) :
    stateAct hn (rGen n) S = stateActW1 hn (stateActPi hn S) := by
  rw [stateAct_def, stateExtHom, liftFromReducedGens_rGen]; rfl

/-- Sign character sending $w_1 \mapsto -1$ and $s_k, \pi \mapsto 1$ in `ℤˣ`. -/
def stateW1Sign (hn : 2 ≤ n) : ExtendedAffineAnSemidirectA1Group n →* ℤˣ :=
  liftFromReducedGens hn (fun _ ↦ 1) (-1) 1 (fun _ _ ↦ by simp) (by decide)
    (fun _ ↦ by simp) ⟨fun _ _ ↦ by simp, by simp⟩ (by decide)
@[simp] theorem stateW1Sign_sGen_succ (hn : 2 ≤ n) (k : Fin (n - 1)) (hk : k.1 + 1 < n) :
    stateW1Sign hn (sGen ⟨k.1 + 1, hk⟩) = 1 := liftFromReducedGens_sGen_succ hn _ _ _ _ _ _ _ _ k hk
@[simp] theorem stateW1Sign_piGen (hn : 2 ≤ n) : stateW1Sign hn (piGen n) = 1 :=
  liftFromReducedGens_piGen hn _ _ _ _ _ _ _ _
@[simp] theorem stateW1Sign_wGen_one (hn : 2 ≤ n) : stateW1Sign hn (wGen 1) = -1 :=
  liftFromReducedGens_wGen_one hn _ _ _ _ _ _ _ _

/-- Exact formula for `(stateAct hn g S).U` and `(stateAct hn g S).kappa`. -/
theorem stateAct_U_and_kappa (hn : 2 ≤ n) (g : ExtendedAffineAnSemidirectA1Group n) :
    (∀ (S : ABSState K n) (x : LatticeCoord n),
      (stateAct hn g S).U x = S.U (latticeExtHom hn g x) ^ (stateW1Sign hn g : ℤ)) ∧
    (∀ (S : ABSState K n) (l : ℤ),
      (stateAct hn g S).kappa l = S.kappa ((stateW1Sign hn g : ℤ) * (l + 1) - 1)) := by
  have hmem : g ∈ Subgroup.closure
      (Set.range (fun k : Fin (n - 1) ↦ sGen (n := n) ⟨k.1 + 1, by omega⟩) ∪
        {wGen 1, piGen n}) := by rw [closure_reduced_gens hn]; trivial
  induction hmem using Subgroup.closure_induction with
  | mem y hy =>
    rcases hy with ⟨k, rfl⟩ | rfl | rfl
    · exact ⟨fun S x ↦ by simp [latticeExtHom_sGen, latticeSAll_succ], fun S l ↦ by simp⟩
    · exact ⟨fun S x ↦ by simp, fun S l ↦ by simp; congr 1; ring⟩
    · exact ⟨fun S x ↦ by simp, fun S l ↦ by simp⟩
  | one => exact ⟨fun S x ↦ by simp, fun S l ↦ by simp⟩
  | mul g₁ g₂ _ _ ih₁ ih₂ =>
    exact ⟨fun S x ↦ by
        rw [stateAct_mul, ih₂.1, ih₁.1, zpow_unit_mul, map_mul, map_mul,
          mul_comm (stateW1Sign hn g₁)]; rfl,
      fun S l ↦ by rw [stateAct_mul, ih₂.2, ih₁.2, map_mul, Units.val_mul]; congr 1; ring⟩
  | inv g₁ _ ih =>
    have hinv (S : ABSState K n) : stateAct hn g₁ (stateAct hn g₁⁻¹ S) = S := by
      rw [← stateAct_mul, inv_mul_cancel, stateAct_one]
    have he : stateW1Sign hn g₁⁻¹ = stateW1Sign hn g₁ := by
      rw [map_inv]; rcases Int.units_eq_one_or (stateW1Sign hn g₁) with h | h <;> simp [h]
    have he2 : stateW1Sign hn g₁ * stateW1Sign hn g₁ = 1 := by
      rcases Int.units_eq_one_or (stateW1Sign hn g₁) with h | h <;> simp [h]
    have he2z : (stateW1Sign hn g₁ : ℤ) * (stateW1Sign hn g₁ : ℤ) = 1 := by
      rcases Int.units_eq_one_or (stateW1Sign hn g₁) with h | h <;> simp [h]
    refine ⟨fun S x ↦ ?_, fun S l ↦ ?_⟩
    · have h := congrArg (· ^ (stateW1Sign hn g₁ : ℤ))
        (ih.1 (stateAct hn g₁⁻¹ S) ((latticeExtHom hn g₁)⁻¹ x))
      rw [hinv, perm_apply_inv, zpow_unit_mul, he2, Units.val_one, zpow_one] at h
      simpa [map_inv, he] using h.symm
    · have h := ih.2 (stateAct hn g₁⁻¹ S) ((stateW1Sign hn g₁ : ℤ) * (l + 1) - 1)
      rw [hinv, show (stateW1Sign hn g₁ : ℤ) * ((stateW1Sign hn g₁ : ℤ) * (l + 1) - 1 + 1) - 1 =
          l by linear_combination (l + 1) * he2z] at h
      simpa [he] using h.symm

/-- Invariance of `\eqref{eqns:ABS_U}` under $s_k$ (`\label{lemma:lattice_Weyl}` (i)). -/
theorem isABSSolution_stateActS_iff (hn : 2 ≤ n) (k : Fin (n - 1)) (S : ABSState K n) :
    IsABSSolution (stateActS hn k S) ↔ IsABSSolution S := by
  let σ : Equiv.Perm (Fin n) := Equiv.swap ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩
  rw [isABSSolution_iff_ne, isABSSolution_iff_ne]
  refine and_congr (Equiv.forall_congr σ fun i ↦ Equiv.forall_congr σ fun j ↦
      imp_congr σ.injective.ne_iff.symm (Equiv.forall_congr (latticeS hn k) fun x ↦ ?_))
    (Equiv.forall_congr σ fun m ↦ Equiv.forall_congr (latticeS hn k) fun x ↦ ?_)
  · have hc (a : Fin n) : x.1 a = (latticeS hn k x).1 (σ a) := by simp [latticeS_apply_fst, σ]
    simp only [absSpatialEq_iff, stateActS_lam, stateActS_U, stateActS_alpha, latticeS_shiftSpatial,
      ← coordSum_latticeS hn k x, hc i, hc j]; rfl
  · have hzs : latticeS hn k (shiftZero (shiftSpatial m x)) =
        shiftZero (shiftSpatial (σ m) (latticeS hn k x)) := by
      rw [← shiftSpatial_shiftZero, latticeS_shiftSpatial, latticeS_shiftZero,
        shiftSpatial_shiftZero]
    have hc : x.1 m = (latticeS hn k x).1 (σ m) := by simp [latticeS_apply_fst, σ]
    simp only [absZeroEq_iff, stateActS_lam, stateActS_U, stateActS_alpha, stateActS_kappa, hzs,
      latticeS_shiftZero, latticeS_shiftSpatial, ← coordSum_latticeS hn k x, hc,
      ← latticeS_apply_snd hn k x]; rfl

/-- Invariance of `\eqref{eqns:ABS_U}` under $\pi$ (`\label{lemma:lattice_Weyl}` (i)). -/
theorem isABSSolution_stateActPi_iff (hn : 2 ≤ n) (S : ABSState K n) :
    IsABSSolution (stateActPi hn S) ↔ IsABSSolution S := by
  have hlam (x : LatticeCoord n) : (stateActPi hn S).lam (coordSum x) =
      S.lam (coordSum (latticePi hn x)) := by
    rw [stateActPi_lam, coordSum_latticePi, ABSState.lam_add_one]
  rw [isABSSolution_iff_ne, isABSSolution_iff_ne]
  refine and_congr (Equiv.forall_congr (cycFin hn) fun i ↦ Equiv.forall_congr (cycFin hn) fun j ↦
      imp_congr (cycFin hn).injective.ne_iff.symm (Equiv.forall_congr (latticePi hn) fun x ↦ ?_))
    (Equiv.forall_congr (cycFin hn) fun m ↦ Equiv.forall_congr (latticePi hn) fun x ↦ ?_)
  · simp only [absSpatialEq_iff, hlam, stateActPi_U, stateActPi_alpha_coord, latticePi_shiftSpatial]
  · have hzs : latticePi hn (shiftZero (shiftSpatial m x)) =
        shiftZero (shiftSpatial (cycFin hn m) (latticePi hn x)) := by
      rw [← shiftSpatial_shiftZero, latticePi_shiftSpatial, latticePi_shiftZero,
        shiftSpatial_shiftZero]
    simp only [absZeroEq_iff, hlam, stateActPi_U, stateActPi_alpha_coord, stateActPi_kappa, hzs,
      latticePi_shiftZero, latticePi_shiftSpatial, ← latticePi_apply_snd hn x]

/-- Invariance of `\eqref{eqns:ABS_U}` under $w_1$ (`\label{lemma:lattice_Weyl}` (i)). -/
theorem isABSSolution_stateActW1_iff (hn : 2 ≤ n) {S : ABSState K n} (hU : ∀ x, S.U x ≠ 0) :
    IsABSSolution (stateActW1 hn S) ↔ IsABSSolution S := by
  have himp (T : ABSState K n) (hTU : ∀ x, T.U x ≠ 0) (hT : IsABSSolution T) :
      IsABSSolution (stateActW1 hn T) := by
    have hlam_w1 (y x : LatticeCoord n) (hcs : coordSum y = -coordSum x - 3) :
        (stateActW1 hn T).lam (coordSum x) = T.lam (coordSum y) := by
      rw [stateActW1_lam, hcs, show -coordSum x - 3 = (-coordSum x - 2) - 1 by ring,
        ABSState.lam_sub_one]; simp only [ABSState.lam_def, altLambda_sub_two, altLambda_neg]
    have hrev (m : Fin n) : (⟨n - 1 - (n - (m.1 + 1)), by omega⟩ : Fin n) = m :=
      Fin.ext (by dsimp only; omega)
    refine ⟨fun i j hij x ↦ ?_, fun k x ↦ ?_⟩
    · set y := latticeW1 hn (shiftSpatial i (shiftSpatial j x))
      have hi := i.2; have hj := j.2; have hne := Fin.val_ne_of_ne (ne_of_lt hij)
      have hyi := latticeW1_shiftSpatial_rev hn i (shiftSpatial j x)
      have hyj : shiftSpatial (Fin.rev j) y = latticeW1 hn (shiftSpatial i x) := by
        rw [show y = latticeW1 hn (shiftSpatial j (shiftSpatial i x)) by rw [shiftSpatial_comm]]
        exact latticeW1_shiftSpatial_rev hn j (shiftSpatial i x)
      have hyij : shiftSpatial (Fin.rev i) (shiftSpatial (Fin.rev j) y) = latticeW1 hn x := by
        rw [hyj]; exact latticeW1_shiftSpatial_rev hn i x
      have hy_c (m : Fin n) (hm : m = i ∨ m = j) : y.1 (Fin.rev m) = -x.1 m - 1 := by
        have hmv := m.2
        simp only [y, latticeW1_apply_fst, shiftSpatial_fst, Fin.ext_iff, Fin.val_rev]
        rcases hm with rfl | rfl <;> split_ifs <;> first | omega | (rw [hrev]; ring)
      rw [absSpatialEq_iff]; simp only [stateActW1_alpha, stateActW1_U]
      rw [hlam_w1 y x (by simp only [y, coordSum_latticeW1, coordSum_shiftSpatial]; ring),
        ← hyi, ← hyj, ← hyij, ← hy_c i (.inl rfl), ← hy_c j (.inr rfl), inv_div_inv]
      have hui := hTU (shiftSpatial (Fin.rev i) y); have huj := hTU (shiftSpatial (Fin.rev j) y)
      rw [show (T.alpha (Fin.rev i) (y.1 (Fin.rev i)) * (T.U (shiftSpatial (Fin.rev j) y))⁻¹ -
            T.alpha (Fin.rev j) (y.1 (Fin.rev j)) * (T.U (shiftSpatial (Fin.rev i) y))⁻¹) /
          (T.alpha (Fin.rev j) (y.1 (Fin.rev j)) * (T.U (shiftSpatial (Fin.rev j) y))⁻¹ -
            T.alpha (Fin.rev i) (y.1 (Fin.rev i)) * (T.U (shiftSpatial (Fin.rev i) y))⁻¹) =
          (T.alpha (Fin.rev i) (y.1 (Fin.rev i)) * T.U (shiftSpatial (Fin.rev i) y) -
            T.alpha (Fin.rev j) (y.1 (Fin.rev j)) * T.U (shiftSpatial (Fin.rev j) y)) /
          (T.alpha (Fin.rev j) (y.1 (Fin.rev j)) * T.U (shiftSpatial (Fin.rev i) y) -
            T.alpha (Fin.rev i) (y.1 (Fin.rev i)) * T.U (shiftSpatial (Fin.rev j) y)) by
        rw [← mul_div_mul_right _ _ (mul_ne_zero hui huj)]; congr 1 <;> field_simp]
      exact hT.spatial_eq_of_ne (Fin.rev_injective.ne (ne_of_lt hij)) y
    · let y := latticeW1 hn (shiftZero (shiftSpatial k x))
      have hy0 := latticeW1_shiftZero hn (shiftSpatial k x)
      have hyk : shiftSpatial (Fin.rev k) y = latticeW1 hn (shiftZero x) := by
        rw [show y = latticeW1 hn (shiftSpatial k (shiftZero x)) by rw [shiftSpatial_shiftZero]]
        exact latticeW1_shiftSpatial_rev hn k (shiftZero x)
      have hy0k : shiftZero (shiftSpatial (Fin.rev k) y) = latticeW1 hn x := by
        rw [hyk]; exact latticeW1_shiftZero hn x
      have hy_ck : y.1 (Fin.rev k) = -x.1 k - 1 := by
        have hk := k.2
        simp only [y, latticeW1_apply_fst, shiftZero_fst, shiftSpatial_fst, Fin.ext_iff,
          Fin.val_rev]
        rw [ite_eq_left (by omega : n - 1 - (n - (k.1 + 1)) = k.1), hrev k]; ring
      have hy_c0 : y.2 = -x.2 - 2 := by
        simp only [y, latticeW1_apply_snd, shiftZero_snd, shiftSpatial_snd]; ring
      rw [absZeroEq_iff]; simp only [stateActW1_alpha, stateActW1_kappa, stateActW1_U]
      rw [hlam_w1 y x (by
          simp only [y, coordSum_latticeW1, coordSum_shiftZero, coordSum_shiftSpatial]; ring),
        ← hy0, ← hyk, ← hy0k, ← hy_ck, ← hy_c0, inv_div_inv, inv_div_inv]
      exact hT.2 (Fin.rev k) y
  exact ⟨fun h ↦ (stateActW1 hn).left_inv S ▸ himp _ (fun _ ↦ inv_ne_zero (hU _)) h, himp S hU⟩

/-- Full invariance of `\eqref{eqns:ABS_U}` under $\widetilde{W}((A_{n-1} \rtimes A_1)^{(1)})$
(`\label{lemma:lattice_Weyl}` (i), `\label{lemma:lattice_Weyl_2}` (iii)). -/
theorem isABSSolution_stateAct_iff (hn : 2 ≤ n) (g : ExtendedAffineAnSemidirectA1Group n)
    {S : ABSState K n} (hU : ∀ x, S.U x ≠ 0) :
    IsABSSolution (stateAct hn g S) ↔ IsABSSolution S := by
  have hmem : g ∈ Subgroup.closure
      (Set.range (fun k : Fin (n - 1) ↦ sGen (n := n) ⟨k.1 + 1, by omega⟩) ∪
        {wGen 1, piGen n}) := by rw [closure_reduced_gens hn]; trivial
  have hU_pres (g' : ExtendedAffineAnSemidirectA1Group n) {T : ABSState K n}
      (hTU : ∀ x, T.U x ≠ 0) (x : LatticeCoord n) : (stateAct hn g' T).U x ≠ 0 := by
    rw [(stateAct_U_and_kappa hn g').1]; exact zpow_ne_zero _ (hTU _)
  induction hmem using Subgroup.closure_induction generalizing S with
  | mem y hy =>
    rcases hy with ⟨k, rfl⟩ | rfl | rfl
    · simpa using isABSSolution_stateActS_iff hn k S
    · simpa using isABSSolution_stateActW1_iff hn hU
    · simpa using isABSSolution_stateActPi_iff hn S
  | one => simp
  | mul g₁ g₂ _ _ ih₁ ih₂ => rw [stateAct_mul]; exact (ih₂ (hU_pres g₁ hU)).trans (ih₁ hU)
  | inv g₁ _ ih =>
    have h := ih (hU_pres g₁⁻¹ hU)
    rw [← stateAct_mul, inv_mul_cancel, stateAct_one] at h; exact h.symm

end LiftedWeylAction

section ShiftOperators
variable {K : Type*} [Field K] {n : ℕ}

/-- Lifted lattice shift operators $T_0, \dots, T_n$ on `ABSState K n`. -/
def stateShiftT (i : Fin (n + 1)) : Equiv.Perm (ABSState K n) where
  toFun S :=
    { alpha := Fin.cases S.alpha (fun k j l ↦ if j = k then S.alpha j (l + 1) else S.alpha j l) i
      kappa := Fin.cases (fun l ↦ S.kappa (l + 1)) (fun _ ↦ S.kappa) i
      lam0 := S.lam0⁻¹, U := fun x ↦ S.U (latticeT i x) }
  invFun S :=
    { alpha := Fin.cases S.alpha (fun k j l ↦ if j = k then S.alpha j (l - 1) else S.alpha j l) i
      kappa := Fin.cases (fun l ↦ S.kappa (l - 1)) (fun _ ↦ S.kappa) i
      lam0 := S.lam0⁻¹, U := fun x ↦ S.U ((latticeT i)⁻¹ x) }
  left_inv S := Fin.cases
    (ABSState.ext rfl (funext fun _ ↦ by simp) (inv_inv S.lam0)
      (funext fun x ↦ congrArg S.U (perm_apply_inv (latticeT 0) x)))
    (fun k ↦ ABSState.ext (funext fun _ ↦ funext fun _ ↦ by
        simp only [Fin.cases_succ]; split_ifs <;> simp) rfl (inv_inv S.lam0)
      (funext fun x ↦ congrArg S.U (perm_apply_inv (latticeT k.succ) x))) i
  right_inv S := Fin.cases
    (ABSState.ext rfl (funext fun _ ↦ by simp) (inv_inv S.lam0)
      (funext fun x ↦ congrArg S.U (perm_inv_apply (latticeT 0) x)))
    (fun k ↦ ABSState.ext (funext fun _ ↦ funext fun _ ↦ by
        simp only [Fin.cases_succ]; split_ifs <;> simp) rfl (inv_inv S.lam0)
      (funext fun x ↦ congrArg S.U (perm_inv_apply (latticeT k.succ) x))) i
@[simp] theorem stateShiftT_zero_alpha (S : ABSState K n) (j : Fin n) (l : ℤ) :
    (stateShiftT (0 : Fin (n + 1)) S).alpha j l = S.alpha j l := by rfl
@[simp] theorem stateShiftT_zero_kappa (S : ABSState K n) (l : ℤ) :
    (stateShiftT (0 : Fin (n + 1)) S).kappa l = S.kappa (l + 1) := by rfl
@[simp] theorem stateShiftT_zero_lam0 (S : ABSState K n) :
    (stateShiftT (0 : Fin (n + 1)) S).lam0 = S.lam0⁻¹ := by rfl
@[simp] theorem stateShiftT_zero_U (S : ABSState K n) (x : LatticeCoord n) :
    (stateShiftT (0 : Fin (n + 1)) S).U x = S.U (shiftZero x) := by rfl
@[simp] theorem stateShiftT_succ_alpha (k : Fin n) (S : ABSState K n) (j : Fin n) (l : ℤ) :
    (stateShiftT k.succ S).alpha j l = if j = k then S.alpha j (l + 1) else S.alpha j l := by rfl
@[simp] theorem stateShiftT_succ_kappa (k : Fin n) (S : ABSState K n) (l : ℤ) :
    (stateShiftT k.succ S).kappa l = S.kappa l := by rfl
@[simp] theorem stateShiftT_succ_lam0 (k : Fin n) (S : ABSState K n) :
    (stateShiftT k.succ S).lam0 = S.lam0⁻¹ := by rfl
@[simp] theorem stateShiftT_succ_U (k : Fin n) (S : ABSState K n) (x : LatticeCoord n) :
    (stateShiftT k.succ S).U x = S.U (shiftSpatial k x) := by rfl
@[simp] theorem stateShiftT_lam (i : Fin (n + 1)) (S : ABSState K n) (l : ℤ) :
    (stateShiftT i S).lam l = (S.lam l)⁻¹ := by simp [ABSState.lam_def, stateShiftT]

/-- Invariance of `\eqref{eqns:ABS_U}` under every shift operator $T_0, \dots, T_n$. -/
theorem isABSSolution_stateShiftT_iff (i : Fin (n + 1)) (S : ABSState K n) :
    IsABSSolution (stateShiftT i S) ↔ IsABSSolution S := by
  rw [isABSSolution_iff, isABSSolution_iff]
  refine Fin.cases ?_ (fun m ↦ ?_) i
  · have hlam (x : LatticeCoord n) : (stateShiftT 0 S).lam (coordSum x) =
        S.lam (coordSum (shiftZero x)) := by
      rw [stateShiftT_lam, coordSum_shiftZero, ABSState.lam_add_one]
    refine and_congr (forall_congr' fun a ↦ forall_congr' fun b ↦ forall_congr' fun _ ↦
        Equiv.forall_congr (latticeT 0) fun x ↦ by
          simp only [absSpatialEq_iff, latticeT_zero_apply, hlam, stateShiftT_zero_U,
            stateShiftT_zero_alpha, ← shiftSpatial_shiftZero, shiftZero_fst])
      (forall_congr' fun k ↦ Equiv.forall_congr (latticeT 0) fun x ↦ by
        simp only [absZeroEq_iff, latticeT_zero_apply, hlam, stateShiftT_zero_U,
          stateShiftT_zero_alpha, stateShiftT_zero_kappa, ← shiftSpatial_shiftZero, shiftZero_fst,
          shiftZero_snd])
  · have hlam (x : LatticeCoord n) : (stateShiftT m.succ S).lam (coordSum x) =
        S.lam (coordSum (shiftSpatial m x)) := by
      rw [stateShiftT_lam, coordSum_shiftSpatial, ABSState.lam_add_one]
    have halp (a : Fin n) (x : LatticeCoord n) :
        (stateShiftT m.succ S).alpha a (x.1 a) = S.alpha a ((shiftSpatial m x).1 a) := by
      simp only [stateShiftT_succ_alpha, shiftSpatial_fst]; split_ifs <;> rfl
    refine and_congr (forall_congr' fun a ↦ forall_congr' fun b ↦ forall_congr' fun _ ↦
        Equiv.forall_congr (latticeT m.succ) fun x ↦ by
          simp only [absSpatialEq_iff, latticeT_succ_apply, hlam, halp, stateShiftT_succ_U,
            shiftSpatial_comm m])
      (forall_congr' fun k ↦ Equiv.forall_congr (latticeT m.succ) fun x ↦ by
        simp only [absZeroEq_iff, latticeT_succ_apply, hlam, halp, stateShiftT_succ_U,
          stateShiftT_succ_kappa, shiftSpatial_shiftZero, shiftSpatial_comm m, shiftSpatial_snd])

theorem stateW1Sign_tGen (hn : 2 ≤ n) (i : Fin n) : stateW1Sign hn (tGen hn i) = 1 := by
  rcases i with ⟨k, hk⟩; induction k with
  | zero =>
    rw [tGen_zero, map_mul, stateW1Sign_piGen, one_mul, map_list_prod]
    refine List.prod_eq_one fun x hx ↦ ?_
    rw [List.mem_map] at hx; obtain ⟨g, hg, rfl⟩ := hx
    rw [List.mem_map] at hg; obtain ⟨r, hr, rfl⟩ := hg; rw [List.mem_range] at hr
    rw [show (⟨n - 1 - r, by omega⟩ : Fin n) = ⟨(n - 2 - r) + 1, by omega⟩ from
      Fin.ext (by dsimp only; omega)]
    exact stateW1Sign_sGen_succ hn ⟨n - 2 - r, by omega⟩ (by omega)
  | succ k ih =>
    rw [tGen_succ hn k hk, map_mul, map_mul, map_inv, stateW1Sign_piGen, ih (by omega)]; simp

/-- Remark `\label{remark:Ti_U}` (`\eqref{eqn:Ti_Weyl}`): $T_1, \dots, T_n$ in
$\widetilde{W}((A_{n-1} \rtimes A_1)^{(1)})$ agree with `stateShiftT i.succ` on `ABSState K n`. -/
theorem stateAct_tGen_eq_stateShiftT (hn : 2 ≤ n) (i : Fin n) (S : ABSState K n) :
    stateAct hn (tGen hn i) S = stateShiftT i.succ S := by
  have hchain (m : ℕ) (hm : m ≤ n - 1) (T : ABSState K n) :
      (∀ j l, (stateAct hn (((List.range m).map
          fun r ↦ sGen (n := n) ⟨m - r, by omega⟩).prod) T).alpha j l =
        if j.1 = 0 then T.alpha ⟨m, by omega⟩ l
        else if j.1 ≤ m then T.alpha ⟨j.1 - 1, by omega⟩ l else T.alpha j l) ∧
      (stateAct hn (((List.range m).map
          fun r ↦ sGen (n := n) ⟨m - r, by omega⟩).prod) T).lam0 = T.lam0 := by
    induction m generalizing T with
    | zero =>
      refine ⟨fun j l ↦ ?_, by simp⟩
      simp only [List.range_zero, List.map_nil, List.prod_nil, stateAct_one]
      split_ifs <;> first | rfl | omega | exact congrArg (fun p ↦ T.alpha p l) (Fin.ext (by omega))
    | succ m ih =>
      have hsplit : (List.range (m + 1)).map (fun r ↦ sGen (n := n) ⟨m + 1 - r, by omega⟩) =
          sGen ⟨m + 1, by omega⟩ ::
            (List.range m).map (fun r ↦ sGen (n := n) ⟨m - r, by omega⟩) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]; congr 1
        refine List.map_congr_left fun r _ ↦ congrArg sGen (Fin.ext (by dsimp only; omega))
      rw [hsplit, List.prod_cons, stateAct_mul, stateAct_sGen_succ hn ⟨m, by omega⟩ (by omega)]
      obtain ⟨ihA, ihL⟩ := ih (by omega) (stateActS hn ⟨m, by omega⟩ T)
      refine ⟨fun j l ↦ ?_, by rw [ihL, stateActS_lam0]⟩
      rw [ihA]; have hj := j.2; simp only [stateActS_alpha, Equiv.swap_apply_def, Fin.ext_iff]
      split_ifs <;> first | rfl |
        exact congrArg (fun p ↦ T.alpha p l) (Fin.ext (by dsimp only; omega))
  have hUK (j : Fin n) (T : ABSState K n) :
      (stateAct hn (tGen hn j) T).kappa = (stateShiftT j.succ T).kappa ∧
      (stateAct hn (tGen hn j) T).U = (stateShiftT j.succ T).U :=
    ⟨funext fun _ ↦ by rw [(stateAct_U_and_kappa hn _).2, stateW1Sign_tGen]; simp,
     funext fun _ ↦ by
       rw [(stateAct_U_and_kappa hn _).1, stateW1Sign_tGen, latticeExtHom_tGen]; simp⟩
  rcases i with ⟨k, hk⟩; induction k generalizing S with
  | zero =>
    obtain ⟨hA, hL⟩ := hchain (n - 1) le_rfl (stateActPi hn S)
    refine ABSState.ext (funext fun j ↦ funext fun l ↦ ?_) (hUK ⟨0, hk⟩ S).1
      (by rw [tGen_zero, stateAct_mul, stateAct_piGen, hL, stateActPi_lam0]; rfl) (hUK ⟨0, hk⟩ S).2
    rw [tGen_zero, stateAct_mul, stateAct_piGen, hA]; have hj := j.2
    simp only [stateActPi_alpha, stateShiftT_succ_alpha, Fin.ext_iff]
    by_cases hj0 : j.1 = 0
    · rw [ite_eq_left hj0, ite_eq_left hj0, dite_eq_right (by omega : ¬ (n - 1 + 1 < n))]
      exact congrArg (fun p ↦ S.alpha p (l + 1)) (Fin.ext hj0.symm)
    · rw [ite_eq_right hj0, ite_eq_left (by omega : j.1 ≤ n - 1), ite_eq_right hj0,
        dite_eq_left (by omega : j.1 - 1 + 1 < n)]
      exact congrArg (fun p ↦ S.alpha p l) (Fin.ext (by dsimp only; omega))
  | succ k ih =>
    have hinv : stateAct (K := K) hn (piGen n)⁻¹ = (stateActPi hn).symm := funext fun T ↦
      (stateActPi hn).injective (by
        rw [Equiv.apply_symm_apply, ← stateAct_piGen hn, ← stateAct_mul, inv_mul_cancel,
          stateAct_one])
    refine ABSState.ext (funext fun j ↦ funext fun l ↦ ?_) (hUK ⟨k + 1, hk⟩ S).1
      (by rw [tGen_succ hn k hk, stateAct_mul, stateAct_mul, stateAct_piGen,
          ih (stateActPi hn S) (by omega), hinv]
          simp only [stateActPi_symm_lam0, stateShiftT_succ_lam0, stateActPi_lam0, inv_inv])
      (hUK ⟨k + 1, hk⟩ S).2
    rw [tGen_succ hn k hk, stateAct_mul, stateAct_mul, stateAct_piGen,
      ih (stateActPi hn S) (by omega), hinv]; have hj := j.2
    simp only [stateActPi_symm_alpha, stateShiftT_succ_alpha, stateActPi_alpha, Fin.ext_iff]
    by_cases hj0 : j.1 = 0
    · rw [ite_eq_left hj0, ite_eq_right (by omega : n - 1 ≠ k),
        dite_eq_right (by omega : ¬ (n - 1 + 1 < n)), sub_add_cancel,
        ite_eq_right (by omega : j.1 ≠ k + 1)]
      exact congrArg (fun p ↦ S.alpha p l) (Fin.ext hj0.symm)
    · rw [ite_eq_right hj0]; by_cases hjk : j.1 = k + 1
      · rw [ite_eq_left (by omega : j.1 - 1 = k), ite_eq_left hjk,
          dite_eq_left (by omega : j.1 - 1 + 1 < n)]
        exact congrArg (fun p ↦ S.alpha p (l + 1)) (Fin.ext (by dsimp only; omega))
      · rw [ite_eq_right (by omega : j.1 - 1 ≠ k), ite_eq_right hjk,
          dite_eq_left (by omega : j.1 - 1 + 1 < n)]
        exact congrArg (fun p ↦ S.alpha p l) (Fin.ext (by dsimp only; omega))

/-- Remark `\label{remark:Ti_U}` (`main.tex:934-935`): $T_0$ is not in the image of
`stateExtHom`. -/
theorem stateShiftT_zero_not_in_range (hn : 2 ≤ n) (g : ExtendedAffineAnSemidirectA1Group n) :
    (stateExtHom (K := K) hn g).unop ≠ stateShiftT 0 := by
  intro h
  let S₀ : ABSState K n :=
    { alpha := fun _ _ ↦ 1, kappa := fun l ↦ if l = 1 then 1 else 0, lam0 := 1, U := fun _ ↦ 1 }
  have hk := congrArg (fun p : Equiv.Perm (ABSState K n) ↦ (p S₀).kappa 0) h
  change (stateAct hn g S₀).kappa 0 = (stateShiftT 0 S₀).kappa 0 at hk
  rw [(stateAct_U_and_kappa hn g).2, stateShiftT_zero_kappa] at hk
  rcases Int.units_eq_one_or (stateW1Sign hn g) with he | he <;> simp [he, S₀] at hk

end ShiftOperators

section PeriodicReductionBridge

/-- Diagonal shift $(l_1, \dots, l_n, l_0) \mapsto (l_1 + 1, \dots, l_n + 1, l_0 + 1)$. -/
def shiftAll {n : ℕ} (x : LatticeCoord n) : LatticeCoord n := (fun j ↦ x.1 j + 1, x.2 + 1)
theorem shiftAll_def {n : ℕ} (x : LatticeCoord n) :
    shiftAll x = (fun j ↦ x.1 j + 1, x.2 + 1) := by rfl
@[simp] theorem shiftAll_fst {n : ℕ} (x : LatticeCoord n) (j : Fin n) :
    (shiftAll x).1 j = x.1 j + 1 := by rfl
@[simp] theorem shiftAll_snd {n : ℕ} (x : LatticeCoord n) : (shiftAll x).2 = x.2 + 1 := by rfl

/-- $(1, \dots, 1)$-periodic condition $U(l_1+1, \dots, l_n+1, l_0+1) = U(l_1, \dots, l_n, l_0)$. -/
def IsPeriodicABS {K : Type*} {n : ℕ} (S : ABSState K n) : Prop :=
  ∀ x : LatticeCoord n, S.U (shiftAll x) = S.U x
theorem isPeriodicABS_iff {K : Type*} {n : ℕ} (S : ABSState K n) :
    IsPeriodicABS S ↔ ∀ x : LatticeCoord n, S.U (shiftAll x) = S.U x := by rfl

/-- Staircase lattice vertex $(1, \dots, 1, 0, \dots, 0, 0)$ with `r` leading ones. -/
def staircaseCoord {n : ℕ} (r : Fin (n + 1)) : LatticeCoord n :=
  (fun j ↦ if j.1 < r.1 then 1 else 0, 0)
theorem staircaseCoord_def {n : ℕ} (r : Fin (n + 1)) :
    staircaseCoord r = (fun j ↦ if j.1 < r.1 then 1 else 0, 0) := by rfl
@[simp] theorem staircaseCoord_fst {n : ℕ} (r : Fin (n + 1)) (j : Fin n) :
    (staircaseCoord r).1 j = if j.1 < r.1 then 1 else 0 := by rfl
@[simp] theorem staircaseCoord_snd {n : ℕ} (r : Fin (n + 1)) : (staircaseCoord r).2 = 0 := by rfl

/-- Staircase variables $\omega_0, \dots, \omega_n$ (`\eqref{eqn:def_omega_2}`,
`\eqref{eqn:def_omega_even}`, `\eqref{eqn:def_omega_odd}`). -/
def absOmega {K : Type*} {n : ℕ} (S : ABSState K n) (r : Fin (n + 1)) : K := S.U (staircaseCoord r)
theorem absOmega_def {K : Type*} {n : ℕ} (S : ABSState K n) (r : Fin (n + 1)) :
    absOmega S r = S.U (staircaseCoord r) := by rfl

/-- Action of $s_{k+1}$ on staircase variables $\omega_r$ for $r \neq k + 1$. -/
theorem absOmega_stateActS_ne {K : Type*} {n : ℕ} (hn : 2 ≤ n) (k : Fin (n - 1)) (S : ABSState K n)
    {r : Fin (n + 1)} (hr : r.1 ≠ k.1 + 1) : absOmega (stateActS hn k S) r = absOmega S r := by
  simp only [absOmega_def, stateActS_U]
  refine congrArg S.U (Prod.ext (funext fun j ↦ ?_) rfl)
  simp only [latticeS_apply_fst, staircaseCoord_fst, Equiv.swap_apply_def]
  split_ifs <;> first | rfl | (simp only [Fin.ext_iff] at *; omega)

private lemma coordSum_staircaseCoord {n : ℕ} (r : Fin (n + 1)) :
    coordSum (staircaseCoord r) = (r.1 : ℤ) := by
  have haux (m : ℕ) (hm : m ≤ n) : (∑ j : Fin n, if j.1 < m then (1 : ℤ) else 0) = (m : ℤ) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_congr rfl fun j _ ↦ show (if j.1 < m + 1 then (1 : ℤ) else 0) =
            (if j.1 < m then 1 else 0) + (if j = ⟨m, by omega⟩ then 1 else 0) by
              simp only [Fin.ext_iff]; split_ifs <;> omega,
        Finset.sum_add_distrib, ih (by omega)]; simp
  simpa only [coordSum_def, spatialSum_def, staircaseCoord_snd, staircaseCoord_fst, zero_add] using
    haux r.1 (by omega)

/-- On `LatticeCoord n`, $\pi^n$ shifts every spatial coordinate by $+1$ and fixes $l_0$. -/
theorem latticePi_pow_n_apply {n : ℕ} (hn : 2 ≤ n) (x : LatticeCoord n) :
    (latticePi hn ^ n) x = (fun j ↦ x.1 j + 1, x.2) := by
  have hpow (m : ℕ) (hm : m ≤ n) : ((latticePi hn ^ m) x).2 = x.2 ∧ ∀ j : Fin n,
      ((latticePi hn ^ m) x).1 j =
        if hjm : j.1 < m then x.1 ⟨j.1 + n - m, by omega⟩ + 1 else x.1 ⟨j.1 - m, by omega⟩ := by
    induction m with
    | zero => exact ⟨rfl, fun j ↦ by simp⟩
    | succ m ih =>
      obtain ⟨ihS, ihF⟩ := ih (by omega)
      refine ⟨by rw [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply, latticePi_apply_snd, ihS],
        fun j ↦ ?_⟩
      rw [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply, latticePi_apply_fst]; have hj := j.2
      by_cases hj0 : j.1 = 0
      · rw [ite_eq_left hj0, dite_eq_left (by omega), ihF, dite_eq_right (by dsimp only; omega)]
        exact congrArg (· + 1) (congrArg x.1 (Fin.ext (by dsimp only; omega)))
      · rw [ite_eq_right hj0, ihF]
        by_cases hjm : j.1 - 1 < m
        · rw [dite_eq_left hjm, dite_eq_left (by omega)]
          exact congrArg (· + 1) (congrArg x.1 (Fin.ext (by dsimp only; omega)))
        · rw [dite_eq_right hjm, dite_eq_right (by omega)]
          exact congrArg x.1 (Fin.ext (by dsimp only; omega))
  obtain ⟨hS, hF⟩ := hpow n le_rfl
  exact Prod.ext (funext fun j ↦ by
    rw [hF j, dite_eq_left j.2]
    exact congrArg (· + 1) (congrArg x.1 (Fin.ext (by dsimp only; omega)))) hS

variable {K : Type*} [Field K] {n : ℕ}

/-- Under $(1, \dots, 1)$-periodicity, $\hat{T}_0 = \pi^{-n}$ agrees with $T_0$ on $U$
(`main.tex:1180`, `1365`, `1624`). -/
theorem stateAct_tHat0Gen_U_eq_stateShiftT_zero (hn : 2 ≤ n) {S : ABSState K n}
    (hP : IsPeriodicABS S) (x : LatticeCoord n) :
    (stateAct hn (tHat0Gen n) S).U x = (stateShiftT (0 : Fin (n + 1)) S).U x := by
  have hpar : stateW1Sign hn (tHat0Gen n) = 1 := by simp [tHat0Gen_def, map_inv, map_pow]
  rw [(stateAct_U_and_kappa hn _).1, hpar, Units.val_one, zpow_one, stateShiftT_zero_U,
    tHat0Gen_def, map_inv, map_pow, latticeExtHom_piGen]
  have hinv : ((latticePi hn ^ n)⁻¹ x) = (fun j ↦ x.1 j - 1, x.2) :=
    (latticePi hn ^ n).injective (by
      rw [perm_apply_inv, latticePi_pow_n_apply]
      exact Prod.ext (funext fun j ↦ (sub_add_cancel _ 1).symm) rfl)
  rw [hinv]; have hp := hP (fun j ↦ x.1 j - 1, x.2)
  rw [show shiftAll (fun j ↦ x.1 j - 1, x.2) = shiftZero x from
    Prod.ext (funext fun j ↦ sub_add_cancel _ 1) rfl] at hp
  exact hp.symm

/-- Action of $s_{k+1}$ on $\omega_{k+1}$ for a non-degenerate solution of `\eqref{eqns:ABS_U}`. -/
theorem absOmega_stateActS_eq (hn : 2 ≤ n) (k : Fin (n - 1)) {S : ABSState K n}
    (hS : IsABSSolution S) (hND : S.IsNonDegenerate)
    (hden : S.lam k.1 ^ 2 * absOmega S ⟨k.1 + 2, by omega⟩ -
      (S.alpha ⟨k.1 + 1, by omega⟩ 0 / S.alpha ⟨k.1, by omega⟩ 0) *
        absOmega S ⟨k.1, by omega⟩ ≠ 0) :
    absOmega (stateActS hn k S) ⟨k.1 + 1, by omega⟩ =
      absOmega S ⟨k.1 + 1, by omega⟩ *
        ((S.alpha ⟨k.1 + 1, by omega⟩ 0 / S.alpha ⟨k.1, by omega⟩ 0) *
            S.lam k.1 ^ 2 * absOmega S ⟨k.1 + 2, by omega⟩ - absOmega S ⟨k.1, by omega⟩) /
        (S.lam k.1 ^ 2 * absOmega S ⟨k.1 + 2, by omega⟩ -
          (S.alpha ⟨k.1 + 1, by omega⟩ 0 / S.alpha ⟨k.1, by omega⟩ 0) *
            absOmega S ⟨k.1, by omega⟩) := by
  let x := staircaseCoord (n := n) ⟨k.1, by omega⟩
  have heq := hS.1 ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ (by simp [Fin.lt_def]) x
  have hH3 := hND.2.2.2 x ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ (by simp [Fin.lt_def])
  have hsh1 : shiftSpatial ⟨k.1, by omega⟩ x = staircaseCoord ⟨k.1 + 1, by omega⟩ :=
    Prod.ext (funext fun j ↦ by
      simp only [x, shiftSpatial_fst, staircaseCoord_fst, Fin.ext_iff]; split_ifs <;> omega) rfl
  have hsh2 : shiftSpatial ⟨k.1 + 1, by omega⟩ x =
      latticeS hn k (staircaseCoord ⟨k.1 + 1, by omega⟩) :=
    Prod.ext (funext fun j ↦ by
      simp only [x, shiftSpatial_fst, latticeS_apply_fst, staircaseCoord_fst, Equiv.swap_apply_def]
      split_ifs <;> first | rfl | (simp only [Fin.ext_iff] at *; omega)) rfl
  have hsh12 : shiftSpatial ⟨k.1, by omega⟩ (shiftSpatial ⟨k.1 + 1, by omega⟩ x) =
      staircaseCoord ⟨k.1 + 2, by omega⟩ :=
    Prod.ext (funext fun j ↦ by
      simp only [x, shiftSpatial_fst, staircaseCoord_fst, Fin.ext_iff]; split_ifs <;> omega) rfl
  have hx0 : x.1 ⟨k.1, by omega⟩ = 0 := by simp [x]
  have hx1 : x.1 ⟨k.1 + 1, by omega⟩ = 0 := by simp [x]
  rw [absSpatialEq_iff, hx0, hx1, coordSum_staircaseCoord ⟨k.1, by omega⟩, hsh12, hsh1, hsh2] at heq
  rw [hx0, hx1, hsh1, hsh2] at hH3
  have hUx : absOmega S ⟨k.1, by omega⟩ ≠ 0 := hND.2.2.1 x
  change S.lam k.1 ^ 2 * (absOmega S ⟨k.1 + 2, by omega⟩ / absOmega S ⟨k.1, by omega⟩) =
    (S.alpha ⟨k.1, by omega⟩ 0 * absOmega S ⟨k.1 + 1, by omega⟩ -
      S.alpha ⟨k.1 + 1, by omega⟩ 0 * absOmega (stateActS hn k S) ⟨k.1 + 1, by omega⟩) /
    (S.alpha ⟨k.1 + 1, by omega⟩ 0 * absOmega S ⟨k.1 + 1, by omega⟩ -
      S.alpha ⟨k.1, by omega⟩ 0 * absOmega (stateActS hn k S) ⟨k.1 + 1, by omega⟩) at heq
  change S.alpha ⟨k.1 + 1, by omega⟩ 0 * absOmega S ⟨k.1 + 1, by omega⟩ -
    S.alpha ⟨k.1, by omega⟩ 0 * absOmega (stateActS hn k S) ⟨k.1 + 1, by omega⟩ ≠ 0 at hH3
  rw [mul_div_assoc', div_eq_div_iff hUx hH3] at heq
  rw [eq_div_iff hden]; have hα0 := hND.2.1 ⟨k.1, by omega⟩ 0
  exact mul_left_cancel₀ hα0 (by field_simp [hα0]; linear_combination -heq)

/-- Action of $\pi$ on staircase variables $\omega_r$ for $r < n$. -/
theorem absOmega_stateActPi_lt (hn : 2 ≤ n) (S : ABSState K n) {r : Fin (n + 1)} (hr : r.1 < n) :
    absOmega (stateActPi hn S) r = absOmega S ⟨r.1 + 1, by omega⟩ := by
  simp only [absOmega_def, stateActPi_U]
  refine congrArg S.U (Prod.ext (funext fun j ↦ ?_) rfl)
  have hj := j.2; simp only [latticePi_apply_fst, staircaseCoord_fst]; split_ifs <;> omega

/-- Action of $\pi$ on $\omega_n$ under `IsABSSolution`, `IsNonDegenerate`, and `IsPeriodicABS`. -/
theorem absOmega_stateActPi_last (hn : 2 ≤ n) {S : ABSState K n} (hS : IsABSSolution S)
    (hND : S.IsNonDegenerate) (hP : IsPeriodicABS S)
    (hden : S.alpha ⟨0, by omega⟩ 1 * S.kappa 0 * S.lam n * absOmega S ⟨n, by omega⟩ +
      absOmega S ⟨1, by omega⟩ ≠ 0) :
    absOmega (stateActPi hn S) ⟨n, by omega⟩ =
      -(S.lam n ^ 4 * absOmega S ⟨0, by omega⟩ * absOmega S ⟨n, by omega⟩) /
        (S.alpha ⟨0, by omega⟩ 1 * S.kappa 0 * S.lam n * absOmega S ⟨n, by omega⟩ +
          absOmega S ⟨1, by omega⟩) := by
  let x := staircaseCoord (n := n) ⟨n, by omega⟩
  have heq := hS.2 ⟨0, by omega⟩ x
  have hshk : shiftSpatial ⟨0, by omega⟩ x = latticePi hn x :=
    Prod.ext (funext fun j ↦ by
      have hj := j.2; simp only [x, shiftSpatial_fst, latticePi_apply_fst, staircaseCoord_fst,
        Fin.ext_iff]; split_ifs <;> omega) rfl
  have hsh0 : shiftZero x = shiftAll (staircaseCoord ⟨0, by omega⟩) :=
    Prod.ext (funext fun j ↦ by simp [x, j.2]) rfl
  have hsh0k : shiftZero (shiftSpatial ⟨0, by omega⟩ x) =
      shiftAll (staircaseCoord ⟨1, by omega⟩) :=
    Prod.ext (funext fun j ↦ by
      have hj := j.2; simp only [x, shiftZero_fst, shiftSpatial_fst, shiftAll_fst,
        staircaseCoord_fst, Fin.ext_iff]; split_ifs <;> omega) rfl
  rw [absZeroEq_iff, coordSum_staircaseCoord ⟨n, by omega⟩,
    show x.1 ⟨0, by omega⟩ = 1 by simp [x, show 0 < n by omega], hsh0k, hsh0, hshk, hP, hP] at heq
  have hUn : absOmega S ⟨n, by omega⟩ ≠ 0 := hND.2.2.1 _
  have hUp : absOmega (stateActPi hn S) ⟨n, by omega⟩ ≠ 0 := hND.2.2.1 _
  change absOmega S ⟨1, by omega⟩ / absOmega S ⟨n, by omega⟩ + S.lam n ^ 4 *
    (absOmega S ⟨0, by omega⟩ / absOmega (stateActPi hn S) ⟨n, by omega⟩) +
    S.alpha ⟨0, by omega⟩ 1 * S.kappa 0 * S.lam n = 0 at heq
  have hmul := congrArg (· * (absOmega S ⟨n, by omega⟩ *
    absOmega (stateActPi hn S) ⟨n, by omega⟩)) heq
  simp only [zero_mul] at hmul; field_simp [hUn, hUp] at hmul
  rw [eq_div_iff hden]; linear_combination hmul

/-- Action of $w_1$ on staircase variables $\omega_r$ under `IsPeriodicABS`. -/
theorem absOmega_stateActW1 (hn : 2 ≤ n) {S : ABSState K n} (hP : IsPeriodicABS S)
    (r : Fin (n + 1)) : absOmega (stateActW1 hn S) r = (absOmega S ⟨n - r.1, by omega⟩)⁻¹ := by
  simp only [absOmega_def, stateActW1_U]
  have hsh : shiftAll (latticeW1 hn (staircaseCoord r)) = staircaseCoord ⟨n - r.1, by omega⟩ :=
    Prod.ext (funext fun j ↦ by
      have hj := j.2; have hr := r.2
      simp only [shiftAll_fst, latticeW1_apply_fst, staircaseCoord_fst]; split_ifs <;> omega)
      (by simp [shiftAll_snd, latticeW1_apply_snd])
  rw [← hP (latticeW1 hn (staircaseCoord r)), hsh]

/-- Weighted parameter product $\prod_{k=1}^{n-2} a_k^{n - 1 - k}$ (`main.tex:1351`, `1580`). -/
def periodicWeightProd {M : Type*} [CommMonoid M] {n : ℕ} (a : Fin n → M) : M :=
  ∏ k : Fin (n - 2), a ⟨k.1 + 1, by omega⟩ ^ (n - 2 - k.1)
theorem periodicWeightProd_def {M : Type*} [CommMonoid M] {n : ℕ} (a : Fin n → M) :
    periodicWeightProd a = ∏ k : Fin (n - 2), a ⟨k.1 + 1, by omega⟩ ^ (n - 2 - k.1) := by rfl

private lemma prod_ratio_telescope (m : ℕ) (hm : m < n) (r : Fin n → K) (hr : ∀ j, r j ≠ 0) :
    (∏ k : Fin m, r ⟨k.1 + 1, by omega⟩ / r ⟨k.1, by omega⟩) = r ⟨m, hm⟩ / r ⟨0, by omega⟩ := by
  induction m with
  | zero => simp [div_self (hr ⟨0, by omega⟩)]
  | succ m ih =>
    rw [Fin.prod_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih (by omega)]; have h0 := hr ⟨0, by omega⟩; have hm' := hr ⟨m, by omega⟩; field_simp

private lemma prod_weighted_ratio (m : ℕ) (hm : m + 1 < n) (r : Fin n → K) (hr : ∀ j, r j ≠ 0) :
    r ⟨0, by omega⟩ ^ (m + 2) *
        (∏ k : Fin m, (r ⟨k.1 + 1, by omega⟩ / r ⟨k.1, by omega⟩) ^ (m - k.1)) =
      r ⟨0, by omega⟩ * ∏ j : Fin (m + 1), r ⟨j.1, by omega⟩ := by
  induction m with
  | zero => simp [sq]
  | succ m ih =>
    have hsplit : (∏ k : Fin (m + 1),
          (r ⟨k.1 + 1, by omega⟩ / r ⟨k.1, by omega⟩) ^ (m + 1 - k.1)) =
        (∏ k : Fin m, (r ⟨k.1 + 1, by omega⟩ / r ⟨k.1, by omega⟩) ^ (m - k.1)) *
          (∏ k : Fin (m + 1), r ⟨k.1 + 1, by omega⟩ / r ⟨k.1, by omega⟩) := by
      rw [Fin.prod_univ_castSucc (n := m), Fin.prod_univ_castSucc (n := m)]
      simp only [Fin.val_castSucc, Fin.val_last, Nat.add_sub_cancel_left, pow_one]
      rw [← mul_assoc, ← Finset.prod_mul_distrib]; congr 1
      exact Finset.prod_congr rfl fun k _ ↦ by
        rw [show m + 1 - k.1 = (m - k.1) + 1 by omega, pow_succ]
    rw [hsplit, prod_ratio_telescope (m + 1) (by omega) r hr]; have h0 := hr ⟨0, by omega⟩
    rw [show r ⟨0, by omega⟩ ^ (m + 3) * ((∏ k : Fin m,
          (r ⟨k.1 + 1, by omega⟩ / r ⟨k.1, by omega⟩) ^ (m - k.1)) *
          (r ⟨m + 1, by omega⟩ / r ⟨0, by omega⟩)) = (r ⟨0, by omega⟩ ^ (m + 2) * ∏ k : Fin m,
          (r ⟨k.1 + 1, by omega⟩ / r ⟨k.1, by omega⟩) ^ (m - k.1)) * r ⟨m + 1, by omega⟩ by
        rw [pow_succ]; field_simp, ih (by omega),
      Fin.prod_univ_castSucc (n := m + 1) (fun j : Fin (m + 2) ↦ r ⟨j.1, by omega⟩)]
    simp only [Fin.val_castSucc, Fin.val_last, mul_assoc]

/-- Periodic-parameter specialization (`\eqref{eqn:period_para_2}`, `\eqref{eqn:period_para_even}`,
`\eqref{eqns:def_para_f_even}`, `\eqref{eqn:period_para_odd}`, `\eqref{eqns:def_para_f_odd}`). -/
def IsPeriodicParam (hn : 2 ≤ n) (S : ABSState K n) (q κ₀ : K) (r a : Fin n → K) : Prop :=
  (∀ j, r j ≠ 0) ∧ (∀ j l, S.alpha j l = q ^ ((n : ℤ) * l) * r j ^ n) ∧
  (∀ l, S.kappa l = q ^ (-((n : ℤ) * l)) * κ₀) ∧
  a ⟨0, by omega⟩ = q * r ⟨0, by omega⟩ / r ⟨n - 1, by omega⟩ ∧
  ∀ k : Fin (n - 1), a ⟨k.1 + 1, by omega⟩ = r ⟨k.1 + 1, by omega⟩ / r ⟨k.1, by omega⟩
theorem isPeriodicParam_iff (hn : 2 ≤ n) (S : ABSState K n) (q κ₀ : K) (r a : Fin n → K) :
    IsPeriodicParam hn S q κ₀ r a ↔
      (∀ j, r j ≠ 0) ∧ (∀ j l, S.alpha j l = q ^ ((n : ℤ) * l) * r j ^ n) ∧
      (∀ l, S.kappa l = q ^ (-((n : ℤ) * l)) * κ₀) ∧
      a ⟨0, by omega⟩ = q * r ⟨0, by omega⟩ / r ⟨n - 1, by omega⟩ ∧
      ∀ k : Fin (n - 1), a ⟨k.1 + 1, by omega⟩ = r ⟨k.1 + 1, by omega⟩ / r ⟨k.1, by omega⟩ := by rfl

/-- Unified periodic-parameter identity connecting $\alpha^{(1)}(1) \kappa(0)$ to
$\{a_0, \dots, a_{n-1}, b, q\}$ (`main.tex:1262-1278`, `1480-1501`). -/
theorem periodic_param_alpha0_kappa0 (hn : 2 ≤ n) (q κ₀ : K) {r a : Fin n → K} (hr : ∀ j, r j ≠ 0)
    (ha0 : a ⟨0, by omega⟩ = q * r ⟨0, by omega⟩ / r ⟨n - 1, by omega⟩)
    (hai : ∀ k : Fin (n - 1), a ⟨k.1 + 1, by omega⟩ = r ⟨k.1 + 1, by omega⟩ / r ⟨k.1, by omega⟩) :
    (∏ i : Fin n, a i) = q ∧
    (q ^ n * r ⟨0, by omega⟩ ^ n) * κ₀ * periodicWeightProd a =
      q ^ (n - 1) * a ⟨0, by omega⟩ * ((∏ j : Fin n, r j) * κ₀) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h0 := hr ⟨0, by omega⟩; have hlast := hr ⟨m + 1, by omega⟩
  have ha0' : a ⟨0, by omega⟩ = q * r ⟨0, by omega⟩ / r ⟨m + 1, by omega⟩ := ha0
  refine ⟨?_, ?_⟩
  · have hstep : (∏ k : Fin (m + 1), a k.succ) =
        ∏ k : Fin (m + 1), r ⟨k.1 + 1, by omega⟩ / r ⟨k.1, by omega⟩ :=
      Finset.prod_congr rfl fun k _ ↦ hai k
    rw [Fin.prod_univ_succ, hstep, prod_ratio_telescope (m + 1) (by omega) r hr,
      show (0 : Fin (m + 2)) = ⟨0, by omega⟩ from rfl, ha0']; field_simp
  · rw [periodicWeightProd_def]
    have hprod_eq : (∏ k : Fin m, a ⟨k.1 + 1, by omega⟩ ^ (m - k.1)) =
        ∏ k : Fin m, (r ⟨k.1 + 1, by omega⟩ / r ⟨k.1, by omega⟩) ^ (m - k.1) :=
      Finset.prod_congr rfl fun k _ ↦ by rw [hai ⟨k.1, by omega⟩]
    have hfin : (∏ j : Fin (m + 2), r j) =
        (∏ j : Fin (m + 1), r ⟨j.1, by omega⟩) * r ⟨m + 1, by omega⟩ := Fin.prod_univ_castSucc r
    have hw := prod_weighted_ratio m (by omega) r hr
    change q ^ (m + 2) * r ⟨0, by omega⟩ ^ (m + 2) * κ₀ *
        (∏ k : Fin m, a ⟨k.1 + 1, by omega⟩ ^ (m - k.1)) =
      q ^ (m + 1) * a ⟨0, by omega⟩ * ((∏ j : Fin (m + 2), r j) * κ₀)
    rw [hprod_eq, ha0', hfin, pow_succ q (m + 1),
      show q ^ (m + 1) * q * r ⟨0, by omega⟩ ^ (m + 2) * κ₀ *
          ∏ k : Fin m, (r ⟨k.1 + 1, by omega⟩ / r ⟨k.1, by omega⟩) ^ (m - k.1) =
        q ^ (m + 1) * q * κ₀ * (r ⟨0, by omega⟩ ^ (m + 2) *
          ∏ k : Fin m, (r ⟨k.1 + 1, by omega⟩ / r ⟨k.1, by omega⟩) ^ (m - k.1)) by ring, hw]
    field_simp

/-- Unified periodic $\pi$-action on $\omega_n$ for any $n \ge 2$ and $\lambda(0) = c \neq 0$. -/
theorem absOmega_periodic_stateActPi_last (hn : 2 ≤ n) {S : ABSState K n}
    (hS : IsABSSolution S) (hND : S.IsNonDegenerate) (hP : IsPeriodicABS S)
    {q κ₀ c : K} {r a : Fin n → K} (hp : IsPeriodicParam hn S q κ₀ r a) (hlam0 : S.lam0 = c)
    (hden : q ^ (n - 1) * a ⟨0, by omega⟩ * ((∏ j : Fin n, r j) * κ₀) * absOmega S ⟨n, by omega⟩ +
      periodicWeightProd a * (altLambda c n)⁻¹ * absOmega S ⟨1, by omega⟩ ≠ 0) :
    let b := (∏ j : Fin n, r j) * κ₀
    let P := periodicWeightProd a
    let μ := (altLambda c n)⁻¹
    absOmega (stateActPi hn S) ⟨n, by omega⟩ =
      -(P * absOmega S ⟨0, by omega⟩ * absOmega S ⟨n, by omega⟩) /
        (μ ^ 3 * (q ^ (n - 1) * a ⟨0, by omega⟩ * b * absOmega S ⟨n, by omega⟩ +
          P * μ * absOmega S ⟨1, by omega⟩)) := by
  dsimp only
  have hc : c ≠ 0 := hlam0 ▸ hND.1
  have hrel := (periodic_param_alpha0_kappa0 hn q κ₀ hp.1 hp.2.2.2.1 hp.2.2.2.2).2
  have hα : S.alpha ⟨0, by omega⟩ 1 = q ^ n * r ⟨0, by omega⟩ ^ n := by
    have h := hp.2.1 ⟨0, by omega⟩ 1; rwa [mul_one, zpow_natCast] at h
  have hκ : S.kappa 0 = κ₀ := by simp [hp.2.2.1 0]
  have hlam : S.lam (n : ℤ) = altLambda c n := by simp [ABSState.lam_def, hlam0]
  have hln : altLambda c n ≠ 0 := altLambda_ne_zero hc _
  have hden0 : S.alpha ⟨0, by omega⟩ 1 * S.kappa 0 * S.lam n * absOmega S ⟨n, by omega⟩ +
      absOmega S ⟨1, by omega⟩ ≠ 0 := by
    intro h0; apply hden
    have h1 := congrArg (· * ((altLambda c n)⁻¹ * periodicWeightProd a)) h0
    rw [hα, hκ, hlam, zero_mul] at h1
    linear_combination h1 - absOmega S ⟨n, by omega⟩ * hrel -
      (q ^ n * r ⟨0, by omega⟩ ^ n * κ₀ * periodicWeightProd a * absOmega S ⟨n, by omega⟩) *
        mul_inv_cancel₀ hln
  have hden0' : q ^ n * r ⟨0, by omega⟩ ^ n * κ₀ * altLambda c n * absOmega S ⟨n, by omega⟩ +
      absOmega S ⟨1, by omega⟩ ≠ 0 := by rwa [hα, hκ, hlam] at hden0
  rw [absOmega_stateActPi_last hn hS hND hP hden0, hlam, hα, hκ,
    div_eq_div_iff hden0' (mul_ne_zero (pow_ne_zero 3 (inv_ne_zero hln)) hden)]
  field_simp [hln]
  linear_combination
    (absOmega S ⟨0, by omega⟩ * altLambda c n * absOmega S ⟨n, by omega⟩ ^ 2) * hrel

/-- Even periodic reduction (`n = 2 * N`): exact $s_i$-action on $\omega_i$ (`main.tex:1342`). -/
theorem absOmega_even_stateActS {N : ℕ} (hN : 1 ≤ N) {S : ABSState K (2 * N)}
    (hS : IsABSSolution S) (hND : S.IsNonDegenerate) {q κ₀ : K} {r a : Fin (2 * N) → K}
    (hp : IsPeriodicParam (by omega) S q κ₀ r a) (hlam0 : S.lam0 = 1) (k : Fin (2 * N - 1))
    (hden : absOmega S ⟨k.1 + 2, by omega⟩ -
      a ⟨k.1 + 1, by omega⟩ ^ (2 * N) * absOmega S ⟨k.1, by omega⟩ ≠ 0) :
    absOmega (stateActS (by omega) k S) ⟨k.1 + 1, by omega⟩ = absOmega S ⟨k.1 + 1, by omega⟩ *
      (a ⟨k.1 + 1, by omega⟩ ^ (2 * N) * absOmega S ⟨k.1 + 2, by omega⟩ -
        absOmega S ⟨k.1, by omega⟩) /
      (absOmega S ⟨k.1 + 2, by omega⟩ - a ⟨k.1 + 1, by omega⟩ ^ (2 * N) *
        absOmega S ⟨k.1, by omega⟩) := by
  have hlam : S.lam k.1 = 1 := by simp [ABSState.lam_def, hlam0]
  have hrat : S.alpha ⟨k.1 + 1, by omega⟩ 0 / S.alpha ⟨k.1, by omega⟩ 0 =
      a ⟨k.1 + 1, by omega⟩ ^ (2 * N) := by simp [hp.2.1 _ 0, hp.2.2.2.2, div_pow]
  simpa [hlam, hrat] using
    absOmega_stateActS_eq (by omega) k hS hND (by simpa [hlam, hrat] using hden)

/-- Even periodic reduction (`n = 2 * N`): exact $\pi$-action on $\omega_{2N}$
(`main.tex:1110`, `1351`). -/
theorem absOmega_even_stateActPi_last {N : ℕ} (hN : 1 ≤ N) {S : ABSState K (2 * N)}
    (hS : IsABSSolution S) (hND : S.IsNonDegenerate) (hP : IsPeriodicABS S)
    {q κ₀ : K} {r a : Fin (2 * N) → K}
    (hp : IsPeriodicParam (by omega) S q κ₀ r a) (hlam0 : S.lam0 = 1)
    (hden : q ^ (2 * N - 1) * a ⟨0, by omega⟩ * ((∏ j : Fin (2 * N), r j) * κ₀) *
        absOmega S ⟨2 * N, by omega⟩ + periodicWeightProd a * absOmega S ⟨1, by omega⟩ ≠ 0) :
    let b := (∏ j : Fin (2 * N), r j) * κ₀
    absOmega (stateActPi (by omega) S) ⟨2 * N, by omega⟩ =
      -(periodicWeightProd a * absOmega S ⟨0, by omega⟩ * absOmega S ⟨2 * N, by omega⟩) /
        (q ^ (2 * N - 1) * a ⟨0, by omega⟩ * b * absOmega S ⟨2 * N, by omega⟩ +
          periodicWeightProd a * absOmega S ⟨1, by omega⟩) := by
  simpa using absOmega_periodic_stateActPi_last (by omega) hS hND hP hp hlam0 (by simpa using hden)

/-- Odd periodic reduction (`n = 2 * N + 1`): exact $s_i$-action on $\omega_i$ (`main.tex:1570`). -/
theorem absOmega_odd_stateActS {N : ℕ} (hN : 1 ≤ N) {S : ABSState K (2 * N + 1)}
    (hS : IsABSSolution S) (hND : S.IsNonDegenerate) {q κ₀ c : K} {r a : Fin (2 * N + 1) → K}
    (hp : IsPeriodicParam (by omega) S q κ₀ r a) (hlam0 : S.lam0 = c) (k : Fin (2 * N))
    (hden : altLambda c k.1 ^ 2 * absOmega S ⟨k.1 + 2, by omega⟩ -
      a ⟨k.1 + 1, by omega⟩ ^ (2 * N + 1) * absOmega S ⟨k.1, by omega⟩ ≠ 0) :
    absOmega (stateActS (by omega) k S) ⟨k.1 + 1, by omega⟩ = absOmega S ⟨k.1 + 1, by omega⟩ *
      (a ⟨k.1 + 1, by omega⟩ ^ (2 * N + 1) * altLambda c k.1 ^ 2 *
        absOmega S ⟨k.1 + 2, by omega⟩ - absOmega S ⟨k.1, by omega⟩) /
      (altLambda c k.1 ^ 2 * absOmega S ⟨k.1 + 2, by omega⟩ -
        a ⟨k.1 + 1, by omega⟩ ^ (2 * N + 1) * absOmega S ⟨k.1, by omega⟩) := by
  have hlam : S.lam k.1 = altLambda c k.1 := by simp [ABSState.lam_def, hlam0]
  have hrat : S.alpha ⟨k.1 + 1, by omega⟩ 0 / S.alpha ⟨k.1, by omega⟩ 0 =
      a ⟨k.1 + 1, by omega⟩ ^ (2 * N + 1) := by simp [hp.2.1 _ 0, hp.2.2.2.2, div_pow]
  simpa [hlam, hrat] using
    absOmega_stateActS_eq (by omega) k hS hND (by simpa [hlam, hrat] using hden)

/-- Odd periodic reduction (`n = 2 * N + 1`): exact $\pi$-action on $\omega_{2N+1}$
(`main.tex:1580`). -/
theorem absOmega_odd_stateActPi_last {N : ℕ} (hN : 1 ≤ N) {S : ABSState K (2 * N + 1)}
    (hS : IsABSSolution S) (hND : S.IsNonDegenerate) (hP : IsPeriodicABS S)
    {q κ₀ c : K} {r a : Fin (2 * N + 1) → K}
    (hp : IsPeriodicParam (by omega) S q κ₀ r a) (hlam0 : S.lam0 = c)
    (hden : q ^ (2 * N) * a ⟨0, by omega⟩ * ((∏ j : Fin (2 * N + 1), r j) * κ₀) *
        absOmega S ⟨2 * N + 1, by omega⟩ +
      periodicWeightProd a * c * absOmega S ⟨1, by omega⟩ ≠ 0) :
    let b := (∏ j : Fin (2 * N + 1), r j) * κ₀
    absOmega (stateActPi (by omega) S) ⟨2 * N + 1, by omega⟩ =
      -(periodicWeightProd a * absOmega S ⟨0, by omega⟩ * absOmega S ⟨2 * N + 1, by omega⟩) /
        (c ^ 3 * (q ^ (2 * N) * a ⟨0, by omega⟩ * b * absOmega S ⟨2 * N + 1, by omega⟩ +
          periodicWeightProd a * c * absOmega S ⟨1, by omega⟩)) := by
  have hodd : altLambda c ((2 * N + 1 : ℕ) : ℤ) = c⁻¹ :=
    altLambda_of_odd c ⟨(N : ℤ), by push_cast; ring⟩
  simpa [hodd] using
    absOmega_periodic_stateActPi_last (by omega : 2 ≤ 2 * N + 1) hS hND hP hp hlam0
      (by simpa [hodd] using hden)

end PeriodicReductionBridge

end Papers.arxiv_2304_03467

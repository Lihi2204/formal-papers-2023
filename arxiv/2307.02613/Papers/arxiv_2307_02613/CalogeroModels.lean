module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Correa, Andreas Fring, Octavio
   Quintana, "Infinite affine, hyperbolic and Lorentzian Weyl groups with their associated
   Calogero models", arXiv:2307.02613, https://arxiv.org/abs/2307.02613, DOI:
   https://doi.org/10.1088/1751-8121/ad1d8f. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_02613.HyperbolicOrbits
public import Papers.arxiv_2307_02613.LorentzianOrbits
public import Papers.arxiv_2307_02613.CalogeroAffine
public import PaperLib.Analysis.SpecialFunctions.Polygamma

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Hyperbolic, Lorentzian, and Partial-Sum `(A₂)_{-2}` Calogero Models (§§4.1.2–4.1.4)

This module formalizes Subsections 4.1.2, 4.1.3, and 4.1.4 of Correa–Fring–Quintana
(`arXiv:2307.02613`):

1. **Hyperbolic orbit–Diophantine correspondence (§4.1.2, Eqs. (805–855))**: the 32
   representatives `hypReps` (`γ₁..γ₃₂`, proved pairwise non-proportional), the `q = 0` level-5
   correspondence (`hyp_level5_q0_correspondence`, 30 terms), the `1 ≤ q ≤ 5` level-5
   correspondence (`hyp_level5_qpos_correspondence`, 54 terms), completeness of the Diophantine
   list (`hyp_level5_diophantine_complete`), and Case-1 counterexamples for Eqs. (820) and (822).
2. **Lorentzian orbit–Diophantine correspondence (§4.1.3, Eqs. (860–895))**: the 39
   representatives `lorReps` (`γ₁..γ₃₉`, proved pairwise non-proportional), the level-3
   correspondence (`lor_level3_correspondence`, all 77 terms), and completeness of the Diophantine
   list (`lor_level3_diophantine_complete`).
3. **Partial sums and Euler reflection formula (§4.1.4, Eqs. (903–938))**: exact `HasSum`
   evaluations via `Real.polygamma 1` for the four Diophantine families, the reflection combination
   `hasSum_partialSum_V1_add_V2`, and Case-1 counterexamples for Eqs. (914) and (919–938).

## Source correspondence

* `LorentzianWeyl.tex` §§4.1.2–4.1.4 (Eqs. (805–938)).

## Formalization Notes

* Eq. (820) (`v_{0233}`): prints `v_{235}^-(2) = γ_4^{-3}`; `γ_4^{-3}` equals `v_{0233}`, whereas
  its rational form is `v_{135}^-(2)`.
* Eq. (822) (`v_{0334}`): prints `v_{0334} = v_{235}^-(3) = γ_1^{-3}`; the correct Coxeter orbit
  term is `γ_2^{-3}`.
* Prose after Eq. (855): states "35 up to level 5", whereas Eqs. (816–853) list 32 orbit
  representatives `γ_1..γ_{32}` (`hypReps_pairwise_distinct_up_to_neg`).
* Eq. (914): prints `Ψ((q_2 - q_1) / (q_4 + q_5 + q_6 - q_7))` instead of
  `Ψ((q_3 - q_1) / (q_4 + q_5 + q_6 - q_7))`.
* Eqs. (919–938): omit the coupling constant `g` throughout and print `(-q_1 + q_3 - 7 q_5) q_7`
  in the denominator instead of `(-q_1 + q_3 - q_5) q_7` (which equals
  `(q_1 - q_3 + q_5)(q_1 - q_3 + 2 q_4 + q_5 + q_6 - q_7)`).
-/

public section

namespace Papers.arxiv_2307_02613

open LinearMap Filter Real Topology
open scoped Matrix

/-! ### Fast explicit unit-power helpers for `sigmaHUnit` and `sigmaLUnit` -/

private def sigmaHMat0 : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.of fun i j : Fin 5 ↦
    match i.val, j.val with
    | 0, 0 => 1
    | 1, 0 => 1 | 1, 2 => 2 | 1, 3 => 1 | 1, 4 => -2
    | 2, 1 => 1 | 2, 2 => 2 | 2, 3 => 1 | 2, 4 => -2
    | 3, 2 => 2 | 3, 4 => -1
    | 4, 2 => 1 | 4, 3 => 1 | 4, 4 => -1
    | _, _ => 0

private def sigmaHMatInv0 : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.of fun i j : Fin 5 ↦
    match i.val, j.val with
    | 0, 0 => 1
    | 1, 0 => 1 | 1, 1 => -1 | 1, 2 => 1
    | 2, 0 => 1 | 2, 1 => -1 | 2, 3 => 1 | 2, 4 => 1
    | 3, 0 => 1 | 3, 1 => -1 | 3, 4 => 2
    | 4, 0 => 2 | 4, 1 => -2 | 4, 3 => 1 | 4, 4 => 2
    | _, _ => 0

private def sigmaLMat0 : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.of fun i j : Fin 5 ↦
    match i.val, j.val with
    | 0, 2 => 2 | 0, 3 => 1 | 0, 4 => -2
    | 1, 0 => 1 | 1, 2 => 2 | 1, 3 => 1 | 1, 4 => -2
    | 2, 1 => 1 | 2, 2 => 2 | 2, 3 => 1 | 2, 4 => -2
    | 3, 2 => 2 | 3, 4 => -1
    | 4, 2 => 1 | 4, 3 => 1 | 4, 4 => -1
    | _, _ => 0

private def sigmaLMatInv0 : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.of fun i j : Fin 5 ↦
    match i.val, j.val with
    | 0, 0 => -1 | 0, 1 => 1
    | 1, 0 => -1 | 1, 2 => 1
    | 2, 0 => -1 | 2, 3 => 1 | 2, 4 => 1
    | 3, 0 => -1 | 3, 4 => 2
    | 4, 0 => -2 | 4, 3 => 1 | 4, 4 => 2
    | _, _ => 0

private lemma sigmaHMat_eq0 : sigmaHMat = sigmaHMat0 := by
  rw [sigmaHMat_eq]; ext i j; fin_cases i <;> fin_cases j <;> decide

private lemma sigmaHMatInv_eq0 : sigmaHMatInv = sigmaHMatInv0 := by
  have h0 : sigmaHMatInv0 * sigmaHMat0 = 1 := by decide
  calc
    sigmaHMatInv = (sigmaHMatInv0 * sigmaHMat0) * sigmaHMatInv := by rw [h0, one_mul]
    _ = sigmaHMatInv0 * (sigmaHMat * sigmaHMatInv) := by rw [← sigmaHMat_eq0, mul_assoc]
    _ = sigmaHMatInv0 := by
        rw [← sigmaHUnit_val, ← sigmaHUnit_inv_val, Units.mul_inv, mul_one]

private lemma sigmaLMat_eq0 : sigmaLMat = sigmaLMat0 := by
  rw [sigmaLMat_eq]; ext i j; fin_cases i <;> fin_cases j <;> decide

private lemma sigmaLMatInv_eq0 : sigmaLMatInv = sigmaLMatInv0 := by
  have h0 : sigmaLMatInv0 * sigmaLMat0 = 1 := by decide
  calc
    sigmaLMatInv = (sigmaLMatInv0 * sigmaLMat0) * sigmaLMatInv := by rw [h0, one_mul]
    _ = sigmaLMatInv0 * (sigmaLMat * sigmaLMatInv) := by rw [← sigmaLMat_eq0, mul_assoc]
    _ = sigmaLMatInv0 := by
        rw [← sigmaLUnit_val, ← sigmaLUnit_inv_val, Units.mul_inv, mul_one]

private lemma sigmaHUnit_zpow_nat (n : ℕ) : (sigmaHUnit ^ (n : ℤ)).val = sigmaHMat0 ^ n := by
  rw [zpow_natCast, Units.val_pow_eq_pow_val, sigmaHUnit_val, sigmaHMat_eq0]

private lemma sigmaHUnit_zpow_neg (n : ℕ) :
    (sigmaHUnit ^ (-(n : ℤ))).val = sigmaHMatInv0 ^ n := by
  rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val, sigmaHUnit_inv_val,
    sigmaHMatInv_eq0]

private lemma sigmaLUnit_zpow_nat (n : ℕ) : (sigmaLUnit ^ (n : ℤ)).val = sigmaLMat0 ^ n := by
  rw [zpow_natCast, Units.val_pow_eq_pow_val, sigmaLUnit_val, sigmaLMat_eq0]

private lemma sigmaLUnit_zpow_neg (n : ℕ) :
    (sigmaLUnit ^ (-(n : ℤ))).val = sigmaLMatInv0 ^ n := by
  rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val, sigmaLUnit_inv_val,
    sigmaLMatInv_eq0]

/-! ### Hyperbolic level-5 orbit–Diophantine correspondence (§4.1.2, Eqs. (805–855)) -/

/-- The 32 hyperbolic Coxeter orbit representatives `γ₁, …, γ₃₂` (indexed `0..31 : Fin 32`)
appearing in Eqs. (816–853). -/
def hypReps (i : Fin 32) : Fin 5 → ℤ :=
  match i.val with
  | 0 => ![0, 0, 0, 0, 1]
  | 1 => ![0, 0, 0, 1, 0]
  | 2 => ![0, 0, 0, 1, 1]
  | 3 => ![0, 0, 1, 0, 0]
  | 4 => ![0, 0, 1, 1, 2]
  | 5 => ![0, 0, 1, 2, 1]
  | 6 => ![0, 0, 2, 1, 1]
  | 7 => ![0, 0, 2, 1, 2]
  | 8 => ![0, 0, 2, 2, 1]
  | 9 => ![0, 0, 2, 3, 2]
  | 10 => ![0, 0, 3, 2, 2]
  | 11 => ![0, 0, 3, 2, 3]
  | 12 => ![0, 0, 3, 3, 2]
  | 13 => ![0, 0, 3, 4, 3]
  | 14 => ![0, 0, 4, 3, 3]
  | 15 => ![0, 0, 4, 3, 4]
  | 16 => ![0, 0, 4, 4, 3]
  | 17 => ![0, 0, 4, 4, 5]
  | 18 => ![0, 0, 4, 5, 4]
  | 19 => ![0, 0, 4, 5, 5]
  | 20 => ![0, 0, 5, 4, 4]
  | 21 => ![0, 0, 5, 4, 5]
  | 22 => ![0, 0, 5, 5, 4]
  | 23 => ![0, 1, 3, 4, 2]
  | 24 => ![0, 1, 3, 5, 4]
  | 25 => ![0, 1, 4, 2, 4]
  | 26 => ![0, 1, 4, 4, 2]
  | 27 => ![0, 2, 3, 5, 4]
  | 28 => ![0, 2, 5, 2, 3]
  | 29 => ![0, 2, 5, 2, 4]
  | 30 => ![0, 4, 4, 4, 5]
  | 31 => ![0, 4, 4, 5, 5]
  | _ => 0

theorem hypReps_def (i : Fin 32) :
    hypReps i = match i.val with
      | 0 => ![0, 0, 0, 0, 1] | 1 => ![0, 0, 0, 1, 0]
      | 2 => ![0, 0, 0, 1, 1] | 3 => ![0, 0, 1, 0, 0]
      | 4 => ![0, 0, 1, 1, 2] | 5 => ![0, 0, 1, 2, 1]
      | 6 => ![0, 0, 2, 1, 1] | 7 => ![0, 0, 2, 1, 2]
      | 8 => ![0, 0, 2, 2, 1] | 9 => ![0, 0, 2, 3, 2]
      | 10 => ![0, 0, 3, 2, 2] | 11 => ![0, 0, 3, 2, 3]
      | 12 => ![0, 0, 3, 3, 2] | 13 => ![0, 0, 3, 4, 3]
      | 14 => ![0, 0, 4, 3, 3] | 15 => ![0, 0, 4, 3, 4]
      | 16 => ![0, 0, 4, 4, 3] | 17 => ![0, 0, 4, 4, 5]
      | 18 => ![0, 0, 4, 5, 4] | 19 => ![0, 0, 4, 5, 5]
      | 20 => ![0, 0, 5, 4, 4] | 21 => ![0, 0, 5, 4, 5]
      | 22 => ![0, 0, 5, 5, 4] | 23 => ![0, 1, 3, 4, 2]
      | 24 => ![0, 1, 3, 5, 4] | 25 => ![0, 1, 4, 2, 4]
      | 26 => ![0, 1, 4, 4, 2] | 27 => ![0, 2, 3, 5, 4]
      | 28 => ![0, 2, 5, 2, 3] | 29 => ![0, 2, 5, 2, 4]
      | 30 => ![0, 4, 4, 4, 5] | 31 => ![0, 4, 4, 5, 5]
      | _ => 0
  := by fin_cases i <;> rfl

/-- The 32 representatives `γ₁..γ₃₂` in Eqs. (816–853) are pairwise distinct even up to sign. -/
theorem hypReps_pairwise_distinct_up_to_neg (i j : Fin 32) (hij : i ≠ j) :
    hypReps i ≠ hypReps j ∧ hypReps i ≠ -hypReps j := by
  revert i j hij; decide

/-- Diophantine term `v_{qlmn}` for `p = 0` (Eq. (805)). -/
noncomputable def hypVD (q l m n : ℤ) (x : Fin 7 → ℝ) : ℝ :=
  ((lorentzianBilin7 (a2ExtRootVec ![0, q, l, m, n]) x) ^ 2)⁻¹

theorem hypVD_def (q l m n : ℤ) (x : Fin 7 → ℝ) :
    hypVD q l m n x = ((lorentzianBilin7 (a2ExtRootVec ![0, q, l, m, n]) x) ^ 2)⁻¹ := (rfl)

theorem hypVD_zero_left (l m n : ℤ) (x : Fin 7 → ℝ) :
    hypVD 0 l m n x = affVD l m n x := by
  rw [hypVD_def, affVD_def]

/-- Hyperbolic Coxeter-orbit term `γ_i^k = [σ_h^k(γ_i) · q]^{-2}` (Eq. (810)). -/
noncomputable def hypGamma (i : Fin 32) (k : ℤ) (x : Fin 7 → ℝ) : ℝ :=
  ((lorentzianBilin7 (a2ExtWeylRep (sigmaH ^ k) (a2ExtRootVec (hypReps i))) x) ^ 2)⁻¹

theorem hypGamma_def (i : Fin 32) (k : ℤ) (x : Fin 7 → ℝ) :
    hypGamma i k x =
      ((lorentzianBilin7 (a2ExtWeylRep (sigmaH ^ k) (a2ExtRootVec (hypReps i))) x) ^ 2)⁻¹ :=
  (rfl)

/-- Five-coordinate linear denominator term `w_{r,s,t,u,v}` (Eq. (810)). -/
noncomputable def calW5 (r s t u v : ℤ) (x : Fin 7 → ℝ) : ℝ :=
  (((r : ℝ) * x 0 + (s : ℝ) * x 1 + (t : ℝ) * x 2 + (u : ℝ) * x 3 + (v : ℝ) * x 4) ^ 2)⁻¹

theorem calW5_def (r s t u v : ℤ) (x : Fin 7 → ℝ) :
    calW5 r s t u v x =
      (((r : ℝ) * x 0 + (s : ℝ) * x 1 + (t : ℝ) * x 2 + (u : ℝ) * x 3 +
        (v : ℝ) * x 4) ^ 2)⁻¹ := (rfl)

private lemma hypGamma_eq_hypVD_step (i : Fin 32) (k : ℤ) (q l m n : ℤ)
    (h : (sigmaHUnit ^ k).val *ᵥ hypReps i = ![0, q, l, m, n] ∨
      (sigmaHUnit ^ k).val *ᵥ hypReps i = -![0, q, l, m, n]) (x : Fin 7 → ℝ) :
    hypVD q l m n x = hypGamma i k x := by
  rw [hypGamma_def, a2ExtWeylRep_sigmaH_zpow, hypVD_def]
  rcases h with hpos | hneg
  · rw [hpos]
  · rw [hneg, map_neg, map_neg, LinearMap.neg_apply, neg_sq]

private lemma hypVD_eq_calW5_step (q l m n r s t u v : ℤ)
    (h : ![m - l, n - m, l - n, -q, q - l] = ![r, s, t, u, v] ∨
      ![m - l, n - m, l - n, -q, q - l] = -![r, s, t, u, v]) (x : Fin 7 → ℝ) :
    hypVD q l m n x = calW5 r s t u v x := by
  rw [hypVD_def, calW5_def, a2ExtRootVec_apply_coords, lorentzianBilin7_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Int.cast_zero,
    Int.cast_neg]
  have hr : (m - l : ℤ) = r ∧ (n - m : ℤ) = s ∧ (l - n : ℤ) = t ∧ (-q : ℤ) = u ∧
      (q - l : ℤ) = v ∨
      (m - l : ℤ) = -r ∧ (n - m : ℤ) = -s ∧ (l - n : ℤ) = -t ∧ (-q : ℤ) = -u ∧
      (q - l : ℤ) = -v := by
    rcases h with hp | hn
    · left
      exact ⟨congrFun hp 0, congrFun hp 1, congrFun hp 2, congrFun hp 3, congrFun hp 4⟩
    · right
      exact ⟨congrFun hn 0, congrFun hn 1, congrFun hn 2, congrFun hn 3, congrFun hn 4⟩
  rcases hr with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨h0, h1, h2, h3, h4⟩
  · congr 2; push_cast; ring
  · rw [← neg_sq
        ((r : ℝ) * x 0 + (s : ℝ) * x 1 + (t : ℝ) * x 2 + (u : ℝ) * x 3 + (v : ℝ) * x 4)]
    congr 2
    push_cast
    linear_combination (x 0) * (by exact_mod_cast h0 : (m : ℝ) - l = -r) +
      (x 1) * (by exact_mod_cast h1 : (n : ℝ) - m = -s) +
      (x 2) * (by exact_mod_cast h2 : (l : ℝ) - n = -t) +
      (x 3) * (by exact_mod_cast h3 : -(q : ℝ) = -u) +
      (x 4) * (by exact_mod_cast h4 : (q : ℝ) - l = -v)

private lemma hyp_q0_pos (i : Fin 32) (n : ℕ) {l m n' : ℤ} {x : Fin 7 → ℝ} {g t : ℝ}
    (ha : affVD l m n' x = g ∧ g = t)
    (h : sigmaHMat0 ^ n *ᵥ hypReps i = ![0, 0, l, m, n']) :
    hypVD 0 l m n' x = hypGamma i (n : ℤ) x ∧ hypGamma i (n : ℤ) x = t := by
  have hg : hypVD 0 l m n' x = hypGamma i (n : ℤ) x :=
    hypGamma_eq_hypVD_step i (n : ℤ) 0 l m n' (Or.inl (by rw [sigmaHUnit_zpow_nat]; exact h)) x
  exact ⟨hg, hg.symm.trans ((hypVD_zero_left l m n' x).trans (ha.1.trans ha.2))⟩

private lemma hyp_q0_neg (i : Fin 32) (n : ℕ) {l m n' : ℤ} {x : Fin 7 → ℝ} {g t : ℝ}
    (ha : affVD l m n' x = g ∧ g = t)
    (h : sigmaHMatInv0 ^ n *ᵥ hypReps i = ![0, 0, l, m, n'] ∨
      sigmaHMatInv0 ^ n *ᵥ hypReps i = -![0, 0, l, m, n']) :
    hypVD 0 l m n' x = hypGamma i (-(n : ℤ)) x ∧ hypGamma i (-(n : ℤ)) x = t := by
  have hg : hypVD 0 l m n' x = hypGamma i (-(n : ℤ)) x :=
    hypGamma_eq_hypVD_step i (-(n : ℤ)) 0 l m n' (by rw [sigmaHUnit_zpow_neg]; exact h) x
  exact ⟨hg, hg.symm.trans ((hypVD_zero_left l m n' x).trans (ha.1.trans ha.2))⟩

private lemma hyp_qpos_nat_step (q l m n' r s t u v : ℤ) (i : Fin 32) (k : ℕ)
    (hsig : sigmaHMat0 ^ k *ᵥ hypReps i = ![0, q, l, m, n'] ∨
      sigmaHMat0 ^ k *ᵥ hypReps i = -![0, q, l, m, n'])
    (hw : ![m - l, n' - m, l - n', -q, q - l] = ![r, s, t, u, v] ∨
      ![m - l, n' - m, l - n', -q, q - l] = -![r, s, t, u, v])
    (x : Fin 7 → ℝ) :
    hypVD q l m n' x = hypGamma i (k : ℤ) x ∧ hypGamma i (k : ℤ) x = calW5 r s t u v x := by
  have hg : hypVD q l m n' x = hypGamma i (k : ℤ) x :=
    hypGamma_eq_hypVD_step i (k : ℤ) q l m n' (by rw [sigmaHUnit_zpow_nat]; exact hsig) x
  exact ⟨hg, hg.symm.trans (hypVD_eq_calW5_step q l m n' r s t u v hw x)⟩

private lemma hyp_qpos_neg_step (q l m n' r s t u v : ℤ) (i : Fin 32) (k : ℕ)
    (hsig : sigmaHMatInv0 ^ k *ᵥ hypReps i = ![0, q, l, m, n'] ∨
      sigmaHMatInv0 ^ k *ᵥ hypReps i = -![0, q, l, m, n'])
    (hw : ![m - l, n' - m, l - n', -q, q - l] = ![r, s, t, u, v] ∨
      ![m - l, n' - m, l - n', -q, q - l] = -![r, s, t, u, v])
    (x : Fin 7 → ℝ) :
    hypVD q l m n' x = hypGamma i (-(k : ℤ)) x ∧
      hypGamma i (-(k : ℤ)) x = calW5 r s t u v x := by
  have hg : hypVD q l m n' x = hypGamma i (-(k : ℤ)) x :=
    hypGamma_eq_hypVD_step i (-(k : ℤ)) q l m n' (by rw [sigmaHUnit_zpow_neg]; exact hsig) x
  exact ⟨hg, hg.symm.trans (hypVD_eq_calW5_step q l m n' r s t u v hw x)⟩

/-- Exact hyperbolic level-5 Diophantine–orbit correspondence for `q = 0` (all 30 solutions
of Eqs. (816–825), repairing `v_{0233} = v_{135}^-(2) = γ_4^{-3}` and
`v_{0334} = v_{235}^-(3) = γ_2^{-3}`). -/
theorem hyp_level5_q0_correspondence (x : Fin 7 → ℝ) :
    (hypVD 0 0 0 1 x = hypGamma 0 0 x ∧ hypGamma 0 0 x = affRatV2 x 1 2) ∧
    (hypVD 0 0 1 0 x = hypGamma 1 0 x ∧ hypGamma 1 0 x = affRatV2 x 0 1) ∧
    (hypVD 0 0 1 1 x = hypGamma 2 0 x ∧ hypGamma 2 0 x = affRatV2 x 0 2) ∧
    (hypVD 0 1 0 0 x = hypGamma 3 0 x ∧ hypGamma 3 0 x = affRatV3 1 x 0 2 4 1) ∧
    (hypVD 0 1 0 1 x = hypGamma 1 (-1) x ∧ hypGamma 1 (-1) x = affRatV3 1 x 0 1 4 1) ∧
    (hypVD 0 1 1 0 x = hypGamma 1 2 x ∧ hypGamma 1 2 x = affRatV3 1 x 1 2 4 1) ∧
    (hypVD 0 1 1 2 x = hypGamma 4 0 x ∧ hypGamma 4 0 x = affRatV3 (-1) x 1 2 4 1) ∧
    (hypVD 0 1 2 1 x = hypGamma 5 0 x ∧ hypGamma 5 0 x = affRatV3 (-1) x 0 1 4 1) ∧
    (hypVD 0 1 2 2 x = hypGamma 0 (-1) x ∧ hypGamma 0 (-1) x = affRatV3 (-1) x 0 2 4 1) ∧
    (hypVD 0 2 1 1 x = hypGamma 6 0 x ∧ hypGamma 6 0 x = affRatV3 1 x 0 2 4 2) ∧
    (hypVD 0 2 1 2 x = hypGamma 7 0 x ∧ hypGamma 7 0 x = affRatV3 1 x 0 1 4 2) ∧
    (hypVD 0 2 2 1 x = hypGamma 8 0 x ∧ hypGamma 8 0 x = affRatV3 1 x 1 2 4 2) ∧
    (hypVD 0 2 2 3 x = hypGamma 2 (-1) x ∧ hypGamma 2 (-1) x = affRatV3 (-1) x 1 2 4 2) ∧
    (hypVD 0 2 3 2 x = hypGamma 9 0 x ∧ hypGamma 9 0 x = affRatV3 (-1) x 0 1 4 2) ∧
    (hypVD 0 2 3 3 x = hypGamma 3 (-3) x ∧ hypGamma 3 (-3) x = affRatV3 (-1) x 0 2 4 2) ∧
    (hypVD 0 3 2 2 x = hypGamma 10 0 x ∧ hypGamma 10 0 x = affRatV3 1 x 0 2 4 3) ∧
    (hypVD 0 3 2 3 x = hypGamma 11 0 x ∧ hypGamma 11 0 x = affRatV3 1 x 0 1 4 3) ∧
    (hypVD 0 3 3 2 x = hypGamma 12 0 x ∧ hypGamma 12 0 x = affRatV3 1 x 1 2 4 3) ∧
    (hypVD 0 3 3 4 x = hypGamma 1 (-3) x ∧ hypGamma 1 (-3) x = affRatV3 (-1) x 1 2 4 3) ∧
    (hypVD 0 3 4 3 x = hypGamma 13 0 x ∧ hypGamma 13 0 x = affRatV3 (-1) x 0 1 4 3) ∧
    (hypVD 0 3 4 4 x = hypGamma 6 (-2) x ∧ hypGamma 6 (-2) x = affRatV3 (-1) x 0 2 4 3) ∧
    (hypVD 0 4 3 3 x = hypGamma 14 0 x ∧ hypGamma 14 0 x = affRatV3 1 x 0 2 4 4) ∧
    (hypVD 0 4 3 4 x = hypGamma 15 0 x ∧ hypGamma 15 0 x = affRatV3 1 x 0 1 4 4) ∧
    (hypVD 0 4 4 3 x = hypGamma 16 0 x ∧ hypGamma 16 0 x = affRatV3 1 x 1 2 4 4) ∧
    (hypVD 0 4 4 5 x = hypGamma 17 0 x ∧ hypGamma 17 0 x = affRatV3 (-1) x 1 2 4 4) ∧
    (hypVD 0 4 5 4 x = hypGamma 18 0 x ∧ hypGamma 18 0 x = affRatV3 (-1) x 0 1 4 4) ∧
    (hypVD 0 4 5 5 x = hypGamma 19 0 x ∧ hypGamma 19 0 x = affRatV3 (-1) x 0 2 4 4) ∧
    (hypVD 0 5 4 4 x = hypGamma 20 0 x ∧ hypGamma 20 0 x = affRatV3 1 x 0 2 4 5) ∧
    (hypVD 0 5 4 5 x = hypGamma 21 0 x ∧ hypGamma 21 0 x = affRatV3 1 x 0 1 4 5) ∧
    (hypVD 0 5 5 4 x = hypGamma 22 0 x ∧ hypGamma 22 0 x = affRatV3 1 x 1 2 4 5) := by
  have haff := aff_level5_correspondence x
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hyp_q0_pos 0 0 haff.1 (by decide)
  · exact hyp_q0_pos 1 0 haff.2.1 (by decide)
  · exact hyp_q0_pos 2 0 haff.2.2.1 (by decide)
  · exact hyp_q0_pos 3 0 haff.2.2.2.1 (by decide)
  · exact hyp_q0_neg 1 1 haff.2.2.2.2.1 (by decide)
  · exact hyp_q0_pos 1 2 haff.2.2.2.2.2.1 (by decide)
  · exact hyp_q0_pos 4 0 haff.2.2.2.2.2.2.1 (by decide)
  · exact hyp_q0_pos 5 0 haff.2.2.2.2.2.2.2.1 (by decide)
  · exact hyp_q0_neg 0 1 haff.2.2.2.2.2.2.2.2.1 (by decide)
  · exact hyp_q0_pos 6 0 haff.2.2.2.2.2.2.2.2.2.1 (by decide)
  · exact hyp_q0_pos 7 0 haff.2.2.2.2.2.2.2.2.2.2.1 (by decide)
  · exact hyp_q0_pos 8 0 haff.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)
  · exact hyp_q0_neg 2 1 haff.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)
  · exact hyp_q0_pos 9 0 haff.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)
  · exact hyp_q0_neg 3 3 haff.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)
  · exact hyp_q0_pos 10 0 haff.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)
  · exact hyp_q0_pos 11 0 haff.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)
  · exact hyp_q0_pos 12 0 haff.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)
  · exact hyp_q0_neg 1 3 haff.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)
  · exact hyp_q0_pos 13 0 haff.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)
  · exact hyp_q0_neg 6 2 haff.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)
  · exact hyp_q0_pos 14 0 haff.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)
  · exact hyp_q0_pos 15 0 haff.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)
  · exact hyp_q0_pos 16 0 haff.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)
  · exact hyp_q0_pos 17 0 haff.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)
  · exact hyp_q0_pos 18 0 haff.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)
  · exact hyp_q0_pos 19 0 haff.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)
  · exact hyp_q0_pos 20 0 haff.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)
  · exact hyp_q0_pos 21 0 haff.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)
  · exact hyp_q0_pos 22 0 haff.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by decide)

/-- Exact hyperbolic level-5 Diophantine–orbit correspondence for `1 ≤ q ≤ 5` (all 54 solutions
of Eq. (126) with `p = 0`, `1 ≤ q ≤ 5`, `0 ≤ l, m, n ≤ 5` from Eqs. (831–852)). -/
theorem hyp_level5_qpos_correspondence (x : Fin 7 → ℝ) :
    (hypVD 1 0 0 0 x = hypGamma 3 (-1) x ∧ hypGamma 3 (-1) x = calW5 0 0 0 1 (-1) x) ∧
    (hypVD 1 1 0 0 x = hypGamma 4 1 x ∧ hypGamma 4 1 x = calW5 1 0 (-1) 1 0 x) ∧
    (hypVD 1 1 0 1 x = hypGamma 1 1 x ∧ hypGamma 1 1 x = calW5 1 (-1) 0 1 0 x) ∧
    (hypVD 1 1 1 0 x = hypGamma 2 1 x ∧ hypGamma 2 1 x = calW5 0 1 (-1) 1 0 x) ∧
    (hypVD 1 1 1 2 x = hypGamma 3 (-2) x ∧ hypGamma 3 (-2) x = calW5 0 1 (-1) (-1) 0 x) ∧
    (hypVD 1 1 2 1 x = hypGamma 7 1 x ∧ hypGamma 7 1 x = calW5 1 (-1) 0 (-1) 0 x) ∧
    (hypVD 1 1 2 2 x = hypGamma 1 (-2) x ∧ hypGamma 1 (-2) x = calW5 1 0 (-1) (-1) 0 x) ∧
    (hypVD 1 3 1 2 x = hypGamma 17 2 x ∧ hypGamma 17 2 x = calW5 2 (-1) (-1) 1 2 x) ∧
    (hypVD 1 3 2 1 x = hypGamma 5 2 x ∧ hypGamma 5 2 x = calW5 1 1 (-2) 1 2 x) ∧
    (hypVD 1 3 2 4 x = hypGamma 5 (-1) x ∧ hypGamma 5 (-1) x = calW5 1 (-2) 1 1 2 x) ∧
    (hypVD 1 3 4 2 x = hypGamma 23 0 x ∧ hypGamma 23 0 x = calW5 1 (-2) 1 (-1) (-2) x) ∧
    (hypVD 1 3 4 5 x = hypGamma 4 (-1) x ∧ hypGamma 4 (-1) x = calW5 1 1 (-2) (-1) (-2) x) ∧
    (hypVD 1 3 5 4 x = hypGamma 24 0 x ∧ hypGamma 24 0 x = calW5 2 (-1) (-1) (-1) (-2) x) ∧
    (hypVD 1 4 2 2 x = hypGamma 19 2 x ∧ hypGamma 19 2 x = calW5 2 0 (-2) 1 3 x) ∧
    (hypVD 1 4 2 4 x = hypGamma 25 0 x ∧ hypGamma 25 0 x = calW5 2 (-2) 0 1 3 x) ∧
    (hypVD 1 4 4 2 x = hypGamma 26 0 x ∧ hypGamma 26 0 x = calW5 0 2 (-2) 1 3 x) ∧
    (hypVD 2 2 1 1 x = hypGamma 0 1 x ∧ hypGamma 0 1 x = calW5 1 0 (-1) 2 0 x) ∧
    (hypVD 2 2 1 2 x = hypGamma 5 1 x ∧ hypGamma 5 1 x = calW5 1 (-1) 0 2 0 x) ∧
    (hypVD 2 2 2 1 x = hypGamma 3 1 x ∧ hypGamma 3 1 x = calW5 0 1 (-1) 2 0 x) ∧
    (hypVD 2 2 2 3 x = hypGamma 6 (-1) x ∧ hypGamma 6 (-1) x = calW5 0 1 (-1) (-2) 0 x) ∧
    (hypVD 2 2 3 2 x = hypGamma 11 1 x ∧ hypGamma 11 1 x = calW5 1 (-1) 0 (-2) 0 x) ∧
    (hypVD 2 2 3 3 x = hypGamma 17 1 x ∧ hypGamma 17 1 x = calW5 1 0 (-1) (-2) 0 x) ∧
    (hypVD 2 3 1 2 x = hypGamma 7 2 x ∧ hypGamma 7 2 x = calW5 2 (-1) (-1) 2 1 x) ∧
    (hypVD 2 3 2 1 x = hypGamma 4 2 x ∧ hypGamma 4 2 x = calW5 1 1 (-2) 2 1 x) ∧
    (hypVD 2 3 2 4 x = hypGamma 8 (-1) x ∧ hypGamma 8 (-1) x = calW5 1 (-2) 1 2 1 x) ∧
    (hypVD 2 3 4 2 x = hypGamma 25 1 x ∧ hypGamma 25 1 x = calW5 1 (-2) 1 (-2) (-1) x) ∧
    (hypVD 2 3 4 5 x = hypGamma 7 (-1) x ∧ hypGamma 7 (-1) x = calW5 1 1 (-2) (-2) (-1) x) ∧
    (hypVD 2 3 5 4 x = hypGamma 27 0 x ∧ hypGamma 27 0 x = calW5 2 (-1) (-1) (-2) (-1) x) ∧
    (hypVD 2 5 2 3 x = hypGamma 28 0 x ∧ hypGamma 28 0 x = calW5 3 (-1) (-2) 2 3 x) ∧
    (hypVD 2 5 2 4 x = hypGamma 29 0 x ∧ hypGamma 29 0 x = calW5 3 (-2) (-1) 2 3 x) ∧
    (hypVD 2 5 3 2 x = hypGamma 9 2 x ∧ hypGamma 9 2 x = calW5 2 1 (-3) 2 3 x) ∧
    (hypVD 2 5 4 2 x = hypGamma 24 2 x ∧ hypGamma 24 2 x = calW5 1 2 (-3) 2 3 x) ∧
    (hypVD 3 3 2 2 x = hypGamma 1 3 x ∧ hypGamma 1 3 x = calW5 1 0 (-1) 3 0 x) ∧
    (hypVD 3 3 2 3 x = hypGamma 9 1 x ∧ hypGamma 9 1 x = calW5 1 (-1) 0 3 0 x) ∧
    (hypVD 3 3 3 2 x = hypGamma 6 1 x ∧ hypGamma 6 1 x = calW5 0 1 (-1) 3 0 x) ∧
    (hypVD 3 3 3 4 x = hypGamma 19 1 x ∧ hypGamma 19 1 x = calW5 0 1 (-1) (-3) 0 x) ∧
    (hypVD 3 3 4 3 x = hypGamma 15 1 x ∧ hypGamma 15 1 x = calW5 1 (-1) 0 (-3) 0 x) ∧
    (hypVD 3 3 4 4 x = hypGamma 28 (-1) x ∧ hypGamma 28 (-1) x = calW5 1 0 (-1) (-3) 0 x) ∧
    (hypVD 3 4 2 2 x = hypGamma 2 2 x ∧ hypGamma 2 2 x = calW5 2 0 (-2) 3 1 x) ∧
    (hypVD 3 4 2 4 x = hypGamma 24 1 x ∧ hypGamma 24 1 x = calW5 2 (-2) 0 3 1 x) ∧
    (hypVD 3 4 4 2 x = hypGamma 17 3 x ∧ hypGamma 17 3 x = calW5 0 2 (-2) 3 1 x) ∧
    (hypVD 3 5 2 3 x = hypGamma 11 2 x ∧ hypGamma 11 2 x = calW5 3 (-1) (-2) 3 2 x) ∧
    (hypVD 3 5 2 4 x = hypGamma 27 1 x ∧ hypGamma 27 1 x = calW5 3 (-2) (-1) 3 2 x) ∧
    (hypVD 3 5 3 2 x = hypGamma 0 2 x ∧ hypGamma 0 2 x = calW5 2 1 (-3) 3 2 x) ∧
    (hypVD 3 5 4 2 x = hypGamma 7 3 x ∧ hypGamma 7 3 x = calW5 1 2 (-3) 3 2 x) ∧
    (hypVD 4 4 3 3 x = hypGamma 8 1 x ∧ hypGamma 8 1 x = calW5 1 0 (-1) 4 0 x) ∧
    (hypVD 4 4 3 4 x = hypGamma 13 1 x ∧ hypGamma 13 1 x = calW5 1 (-1) 0 4 0 x) ∧
    (hypVD 4 4 4 3 x = hypGamma 10 1 x ∧ hypGamma 10 1 x = calW5 0 1 (-1) 4 0 x) ∧
    (hypVD 4 4 4 5 x = hypGamma 30 0 x ∧ hypGamma 30 0 x = calW5 0 1 (-1) (-4) 0 x) ∧
    (hypVD 4 4 5 4 x = hypGamma 21 1 x ∧ hypGamma 21 1 x = calW5 1 (-1) 0 (-4) 0 x) ∧
    (hypVD 4 4 5 5 x = hypGamma 31 0 x ∧ hypGamma 31 0 x = calW5 1 0 (-1) (-4) 0 x) ∧
    (hypVD 5 5 4 4 x = hypGamma 12 1 x ∧ hypGamma 12 1 x = calW5 1 0 (-1) 5 0 x) ∧
    (hypVD 5 5 4 5 x = hypGamma 18 1 x ∧ hypGamma 18 1 x = calW5 1 (-1) 0 5 0 x) ∧
    (hypVD 5 5 5 4 x = hypGamma 14 1 x ∧ hypGamma 14 1 x = calW5 0 1 (-1) 5 0 x) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hyp_qpos_neg_step 1 0 0 0 0 0 0 1 (-1) 3 1 (by decide) (by decide) x
  · exact hyp_qpos_nat_step 1 1 0 0 1 0 (-1) 1 0 4 1 (by decide) (by decide) x
  · exact hyp_qpos_nat_step 1 1 0 1 1 (-1) 0 1 0 1 1 (by decide) (by decide) x
  · exact hyp_qpos_nat_step 1 1 1 0 0 1 (-1) 1 0 2 1 (by decide) (by decide) x
  · exact hyp_qpos_neg_step 1 1 1 2 0 1 (-1) (-1) 0 3 2 (by decide) (by decide) x
  · exact hyp_qpos_nat_step 1 1 2 1 1 (-1) 0 (-1) 0 7 1 (by decide) (by decide) x
  · exact hyp_qpos_neg_step 1 1 2 2 1 0 (-1) (-1) 0 1 2 (by decide) (by decide) x
  · exact hyp_qpos_nat_step 1 3 1 2 2 (-1) (-1) 1 2 17 2 (by decide) (by decide) x
  · exact hyp_qpos_nat_step 1 3 2 1 1 1 (-2) 1 2 5 2 (by decide) (by decide) x
  · exact hyp_qpos_neg_step 1 3 2 4 1 (-2) 1 1 2 5 1 (by decide) (by decide) x
  · exact hyp_qpos_nat_step 1 3 4 2 1 (-2) 1 (-1) (-2) 23 0 (by decide) (by decide) x
  · exact hyp_qpos_neg_step 1 3 4 5 1 1 (-2) (-1) (-2) 4 1 (by decide) (by decide) x
  · exact hyp_qpos_nat_step 1 3 5 4 2 (-1) (-1) (-1) (-2) 24 0 (by decide) (by decide) x
  · exact hyp_qpos_nat_step 1 4 2 2 2 0 (-2) 1 3 19 2 (by decide) (by decide) x
  · exact hyp_qpos_nat_step 1 4 2 4 2 (-2) 0 1 3 25 0 (by decide) (by decide) x
  · exact hyp_qpos_nat_step 1 4 4 2 0 2 (-2) 1 3 26 0 (by decide) (by decide) x
  · exact hyp_qpos_nat_step 2 2 1 1 1 0 (-1) 2 0 0 1 (by decide) (by decide) x
  · exact hyp_qpos_nat_step 2 2 1 2 1 (-1) 0 2 0 5 1 (by decide) (by decide) x
  · exact hyp_qpos_nat_step 2 2 2 1 0 1 (-1) 2 0 3 1 (by decide) (by decide) x
  · exact hyp_qpos_neg_step 2 2 2 3 0 1 (-1) (-2) 0 6 1 (by decide) (by decide) x
  · exact hyp_qpos_nat_step 2 2 3 2 1 (-1) 0 (-2) 0 11 1 (by decide) (by decide) x
  · exact hyp_qpos_nat_step 2 2 3 3 1 0 (-1) (-2) 0 17 1 (by decide) (by decide) x
  · exact hyp_qpos_nat_step 2 3 1 2 2 (-1) (-1) 2 1 7 2 (by decide) (by decide) x
  · exact hyp_qpos_nat_step 2 3 2 1 1 1 (-2) 2 1 4 2 (by decide) (by decide) x
  · exact hyp_qpos_neg_step 2 3 2 4 1 (-2) 1 2 1 8 1 (by decide) (by decide) x
  · exact hyp_qpos_nat_step 2 3 4 2 1 (-2) 1 (-2) (-1) 25 1 (by decide) (by decide) x
  · exact hyp_qpos_neg_step 2 3 4 5 1 1 (-2) (-2) (-1) 7 1 (by decide) (by decide) x
  · exact hyp_qpos_nat_step 2 3 5 4 2 (-1) (-1) (-2) (-1) 27 0 (by decide) (by decide) x
  · exact hyp_qpos_nat_step 2 5 2 3 3 (-1) (-2) 2 3 28 0 (by decide) (by decide) x
  · exact hyp_qpos_nat_step 2 5 2 4 3 (-2) (-1) 2 3 29 0 (by decide) (by decide) x
  · exact hyp_qpos_nat_step 2 5 3 2 2 1 (-3) 2 3 9 2 (by decide) (by decide) x
  · exact hyp_qpos_nat_step 2 5 4 2 1 2 (-3) 2 3 24 2 (by decide) (by decide) x
  · exact hyp_qpos_nat_step 3 3 2 2 1 0 (-1) 3 0 1 3 (by decide) (by decide) x
  · exact hyp_qpos_nat_step 3 3 2 3 1 (-1) 0 3 0 9 1 (by decide) (by decide) x
  · exact hyp_qpos_nat_step 3 3 3 2 0 1 (-1) 3 0 6 1 (by decide) (by decide) x
  · exact hyp_qpos_nat_step 3 3 3 4 0 1 (-1) (-3) 0 19 1 (by decide) (by decide) x
  · exact hyp_qpos_nat_step 3 3 4 3 1 (-1) 0 (-3) 0 15 1 (by decide) (by decide) x
  · exact hyp_qpos_neg_step 3 3 4 4 1 0 (-1) (-3) 0 28 1 (by decide) (by decide) x
  · exact hyp_qpos_nat_step 3 4 2 2 2 0 (-2) 3 1 2 2 (by decide) (by decide) x
  · exact hyp_qpos_nat_step 3 4 2 4 2 (-2) 0 3 1 24 1 (by decide) (by decide) x
  · exact hyp_qpos_nat_step 3 4 4 2 0 2 (-2) 3 1 17 3 (by decide) (by decide) x
  · exact hyp_qpos_nat_step 3 5 2 3 3 (-1) (-2) 3 2 11 2 (by decide) (by decide) x
  · exact hyp_qpos_nat_step 3 5 2 4 3 (-2) (-1) 3 2 27 1 (by decide) (by decide) x
  · exact hyp_qpos_nat_step 3 5 3 2 2 1 (-3) 3 2 0 2 (by decide) (by decide) x
  · exact hyp_qpos_nat_step 3 5 4 2 1 2 (-3) 3 2 7 3 (by decide) (by decide) x
  · exact hyp_qpos_nat_step 4 4 3 3 1 0 (-1) 4 0 8 1 (by decide) (by decide) x
  · exact hyp_qpos_nat_step 4 4 3 4 1 (-1) 0 4 0 13 1 (by decide) (by decide) x
  · exact hyp_qpos_nat_step 4 4 4 3 0 1 (-1) 4 0 10 1 (by decide) (by decide) x
  · exact hyp_qpos_nat_step 4 4 4 5 0 1 (-1) (-4) 0 30 0 (by decide) (by decide) x
  · exact hyp_qpos_nat_step 4 4 5 4 1 (-1) 0 (-4) 0 21 1 (by decide) (by decide) x
  · exact hyp_qpos_nat_step 4 4 5 5 1 0 (-1) (-4) 0 31 0 (by decide) (by decide) x
  · exact hyp_qpos_nat_step 5 5 4 4 1 0 (-1) 5 0 12 1 (by decide) (by decide) x
  · exact hyp_qpos_nat_step 5 5 4 5 1 (-1) 0 5 0 18 1 (by decide) (by decide) x
  · exact hyp_qpos_nat_step 5 5 5 4 0 1 (-1) 5 0 14 1 (by decide) (by decide) x

/-- Exhaustive completeness of the 54 `1 ≤ q ≤ 5` hyperbolic level-5 solutions of Eq. (126). -/
theorem hyp_level5_diophantine_complete (q l m n : Fin 6) (hq : 1 ≤ q.val) :
    lorentzianBilin7 (a2ExtRootVec ![0, (q.val : ℤ), (l.val : ℤ), (m.val : ℤ), (n.val : ℤ)])
        (a2ExtRootVec ![0, (q.val : ℤ), (l.val : ℤ), (m.val : ℤ), (n.val : ℤ)]) = 2 ↔
      (q.val, l.val, m.val, n.val) ∈
        (
        [(1, 0, 0, 0), (1, 1, 0, 0), (1, 1, 0, 1), (1, 1, 1, 0), (1, 1, 1, 2), (1, 1, 2, 1),
          (1, 1, 2, 2), (1, 3, 1, 2), (1, 3, 2, 1), (1, 3, 2, 4), (1, 3, 4, 2), (1, 3, 4, 5),
          (1, 3, 5, 4), (1, 4, 2, 2), (1, 4, 2, 4), (1, 4, 4, 2), (2, 2, 1, 1), (2, 2, 1, 2),
          (2, 2, 2, 1), (2, 2, 2, 3), (2, 2, 3, 2), (2, 2, 3, 3), (2, 3, 1, 2), (2, 3, 2, 1),
          (2, 3, 2, 4), (2, 3, 4, 2), (2, 3, 4, 5), (2, 3, 5, 4), (2, 5, 2, 3), (2, 5, 2, 4),
          (2, 5, 3, 2), (2, 5, 4, 2), (3, 3, 2, 2), (3, 3, 2, 3), (3, 3, 3, 2), (3, 3, 3, 4),
          (3, 3, 4, 3), (3, 3, 4, 4), (3, 4, 2, 2), (3, 4, 2, 4), (3, 4, 4, 2), (3, 5, 2, 3),
          (3, 5, 2, 4), (3, 5, 3, 2), (3, 5, 4, 2), (4, 4, 3, 3), (4, 4, 3, 4), (4, 4, 4, 3),
          (4, 4, 4, 5), (4, 4, 5, 4), (4, 4, 5, 5), (5, 5, 4, 4), (5, 5, 4, 5), (5, 5, 5, 4)] :
          List (ℕ × ℕ × ℕ × ℕ)) := by
  rw [show lorentzianBilin7
        (a2ExtRootVec ![0, (q.val : ℤ), (l.val : ℤ), (m.val : ℤ), (n.val : ℤ)])
        (a2ExtRootVec ![0, (q.val : ℤ), (l.val : ℤ), (m.val : ℤ), (n.val : ℤ)]) = 2 ↔
      (l.val : ℤ) ^ 2 - (l.val : ℤ) * ((m.val : ℤ) + (n.val : ℤ) + (q.val : ℤ)) +
        (m.val : ℤ) ^ 2 - (m.val : ℤ) * (n.val : ℤ) + (n.val : ℤ) ^ 2 +
        (0 : ℤ) ^ 2 - 0 * (q.val : ℤ) + (q.val : ℤ) ^ 2 = 1
    from a2ExtDiophantine_iff 0 q.val l.val m.val n.val]
  revert q l m n hq
  decide

/-- Case-1 counterexample to Eq. (820): `v_{0233} = γ_4^{-3}` equals `v_{135}^-(2)`, whereas
printed `v_{235}^-(2)` disagrees at `x = ![1, 2, 0, 0, 0, 0, 0]` (`1` vs `1/4`). -/
theorem eq820_v0233_printed_counterexample :
    let x : Fin 7 → ℝ := ![1, 2, 0, 0, 0, 0, 0]
    hypVD 0 2 3 3 x = hypGamma 3 (-3) x ∧
      hypVD 0 2 3 3 x = affRatV3 (-1) x 0 2 4 2 ∧
      hypVD 0 2 3 3 x = (1 : ℝ) ∧
      affRatV3 (-1) x 1 2 4 2 = (1 / 4 : ℝ) ∧
      hypVD 0 2 3 3 x ≠ affRatV3 (-1) x 1 2 4 2 := by
  intro x
  have hc := (hyp_level5_q0_correspondence x).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hv : hypVD 0 2 3 3 x = 1 := by
    rw [hc.1, hc.2, affRatV3_def]
    norm_num [x]
  have hp : affRatV3 (-1) x 1 2 4 2 = (1 / 4 : ℝ) := by
    rw [affRatV3_def]
    norm_num [x]
  refine ⟨hc.1, hc.1.trans hc.2, hv, hp, ?_⟩
  rw [hv, hp]
  norm_num

/-- Case-1 counterexample to Eq. (822): `v_{0334} = γ_2^{-3}` (`1/4` at
`x = ![1, 2, 0, 0, 0, 0, 0]`), whereas printed `γ_1^{-3}` equals `1/64`. -/
theorem eq822_v0334_printed_counterexample :
    let x : Fin 7 → ℝ := ![1, 2, 0, 0, 0, 0, 0]
    hypVD 0 3 3 4 x = hypGamma 1 (-3) x ∧
      hypVD 0 3 3 4 x = (1 / 4 : ℝ) ∧
      hypGamma 0 (-3) x = (1 / 64 : ℝ) ∧
      hypVD 0 3 3 4 x ≠ hypGamma 0 (-3) x := by
  intro x
  have hc := (hyp_level5_q0_correspondence x).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hv : hypVD 0 3 3 4 x = (1 / 4 : ℝ) := by
    rw [hc.1, hc.2, affRatV3_def]
    norm_num [x]
  have h1vec : (sigmaHUnit ^ (-3 : ℤ)).val *ᵥ hypReps 0 = ![0, 3, 9, 11, 14] := by
    rw [show (-3 : ℤ) = -(3 : ℕ) from rfl, sigmaHUnit_zpow_neg]
    decide
  have hp : hypGamma 0 (-3) x = (1 / 64 : ℝ) := by
    rw [hypGamma_def, a2ExtWeylRep_sigmaH_zpow, h1vec, a2ExtRootVec_apply_coords,
      lorentzianBilin7_apply]
    norm_num [x]
  refine ⟨hc.1, hv, hp, ?_⟩
  rw [hv, hp]
  norm_num

/-! ### Lorentzian level-3 orbit–Diophantine correspondence (§4.1.3, Eqs. (860–895)) -/

/-- The 39 Lorentzian Coxeter orbit representatives `γ₁, …, γ₃₉` (indexed `0..38 : Fin 39`)
appearing in Eqs. (865–894). -/
def lorReps (i : Fin 39) : Fin 5 → ℤ :=
  match i.val with
  | 0 => ![0, 0, 0, 0, 1]
  | 1 => ![0, 0, 0, 1, 0]
  | 2 => ![0, 0, 0, 1, 1]
  | 3 => ![0, 0, 1, 0, 0]
  | 4 => ![0, 0, 1, 1, 0]
  | 5 => ![0, 0, 1, 1, 2]
  | 6 => ![0, 0, 1, 2, 1]
  | 7 => ![0, 0, 2, 1, 1]
  | 8 => ![0, 0, 2, 1, 2]
  | 9 => ![0, 0, 2, 2, 1]
  | 10 => ![0, 0, 2, 3, 2]
  | 11 => ![0, 0, 3, 2, 2]
  | 12 => ![0, 0, 3, 2, 3]
  | 13 => ![0, 0, 3, 3, 2]
  | 14 => ![0, 1, 1, 0, 0]
  | 15 => ![0, 1, 1, 2, 1]
  | 16 => ![0, 1, 3, 1, 2]
  | 17 => ![0, 1, 3, 2, 1]
  | 18 => ![0, 2, 2, 1, 1]
  | 19 => ![0, 2, 2, 1, 2]
  | 20 => ![0, 2, 2, 2, 1]
  | 21 => ![0, 2, 2, 3, 2]
  | 22 => ![0, 2, 2, 3, 3]
  | 23 => ![0, 2, 3, 1, 2]
  | 24 => ![0, 2, 3, 2, 1]
  | 25 => ![0, 3, 3, 2, 2]
  | 26 => ![0, 3, 3, 2, 3]
  | 27 => ![0, 3, 3, 3, 2]
  | 28 => ![1, 0, 1, 1, 1]
  | 29 => ![1, 0, 2, 2, 2]
  | 30 => ![1, 0, 3, 3, 3]
  | 31 => ![1, 2, 3, 1, 3]
  | 32 => ![1, 3, 2, 2, 2]
  | 33 => ![1, 3, 3, 1, 2]
  | 34 => ![2, 1, 2, 2, 2]
  | 35 => ![2, 1, 3, 2, 2]
  | 36 => ![2, 1, 3, 2, 3]
  | 37 => ![2, 1, 3, 3, 2]
  | 38 => ![3, 2, 3, 3, 3]
  | _ => 0

theorem lorReps_def (i : Fin 39) :
    lorReps i = match i.val with
      | 0 => ![0, 0, 0, 0, 1] | 1 => ![0, 0, 0, 1, 0]
      | 2 => ![0, 0, 0, 1, 1] | 3 => ![0, 0, 1, 0, 0]
      | 4 => ![0, 0, 1, 1, 0] | 5 => ![0, 0, 1, 1, 2]
      | 6 => ![0, 0, 1, 2, 1] | 7 => ![0, 0, 2, 1, 1]
      | 8 => ![0, 0, 2, 1, 2] | 9 => ![0, 0, 2, 2, 1]
      | 10 => ![0, 0, 2, 3, 2] | 11 => ![0, 0, 3, 2, 2]
      | 12 => ![0, 0, 3, 2, 3] | 13 => ![0, 0, 3, 3, 2]
      | 14 => ![0, 1, 1, 0, 0] | 15 => ![0, 1, 1, 2, 1]
      | 16 => ![0, 1, 3, 1, 2] | 17 => ![0, 1, 3, 2, 1]
      | 18 => ![0, 2, 2, 1, 1] | 19 => ![0, 2, 2, 1, 2]
      | 20 => ![0, 2, 2, 2, 1] | 21 => ![0, 2, 2, 3, 2]
      | 22 => ![0, 2, 2, 3, 3] | 23 => ![0, 2, 3, 1, 2]
      | 24 => ![0, 2, 3, 2, 1] | 25 => ![0, 3, 3, 2, 2]
      | 26 => ![0, 3, 3, 2, 3] | 27 => ![0, 3, 3, 3, 2]
      | 28 => ![1, 0, 1, 1, 1] | 29 => ![1, 0, 2, 2, 2]
      | 30 => ![1, 0, 3, 3, 3] | 31 => ![1, 2, 3, 1, 3]
      | 32 => ![1, 3, 2, 2, 2] | 33 => ![1, 3, 3, 1, 2]
      | 34 => ![2, 1, 2, 2, 2] | 35 => ![2, 1, 3, 2, 2]
      | 36 => ![2, 1, 3, 2, 3] | 37 => ![2, 1, 3, 3, 2]
      | 38 => ![3, 2, 3, 3, 3]
      | _ => 0
  := by fin_cases i <;> rfl

/-- The 39 representatives `γ₁..γ₃₉` in Eqs. (865–894) are pairwise distinct even up to sign. -/
theorem lorReps_pairwise_distinct_up_to_neg (i j : Fin 39) (hij : i ≠ j) :
    lorReps i ≠ lorReps j ∧ lorReps i ≠ -lorReps j := by
  revert i j hij; decide

/-- Diophantine term `v_{pqlmn}` of the full Lorentzian potential `V_D(q)` (Eq. (858)). -/
noncomputable def lorVD (p q l m n : ℤ) (x : Fin 7 → ℝ) : ℝ :=
  ((lorentzianBilin7 (a2ExtRootVec ![p, q, l, m, n]) x) ^ 2)⁻¹

theorem lorVD_def (p q l m n : ℤ) (x : Fin 7 → ℝ) :
    lorVD p q l m n x = ((lorentzianBilin7 (a2ExtRootVec ![p, q, l, m, n]) x) ^ 2)⁻¹ := (rfl)

/-- Lorentzian Coxeter-orbit term `γ_i^k = [σ_L^k(γ_i) · q]^{-2}` (Eq. (860)). -/
noncomputable def lorGamma (i : Fin 39) (k : ℤ) (x : Fin 7 → ℝ) : ℝ :=
  ((lorentzianBilin7 (a2ExtWeylRep (sigmaL ^ k) (a2ExtRootVec (lorReps i))) x) ^ 2)⁻¹

theorem lorGamma_def (i : Fin 39) (k : ℤ) (x : Fin 7 → ℝ) :
    lorGamma i k x =
      ((lorentzianBilin7 (a2ExtWeylRep (sigmaL ^ k) (a2ExtRootVec (lorReps i))) x) ^ 2)⁻¹ :=
  (rfl)

/-- Seven-coordinate linear denominator term `w_{r,s,t,u,v,a,b}` (Eq. (860)). -/
noncomputable def calW7 (r s t u v a b : ℤ) (x : Fin 7 → ℝ) : ℝ :=
  (((r : ℝ) * x 0 + (s : ℝ) * x 1 + (t : ℝ) * x 2 + (u : ℝ) * x 3 +
    (v : ℝ) * x 4 + (a : ℝ) * x 5 + (b : ℝ) * x 6) ^ 2)⁻¹

theorem calW7_def (r s t u v a b : ℤ) (x : Fin 7 → ℝ) :
    calW7 r s t u v a b x =
      (((r : ℝ) * x 0 + (s : ℝ) * x 1 + (t : ℝ) * x 2 + (u : ℝ) * x 3 +
        (v : ℝ) * x 4 + (a : ℝ) * x 5 + (b : ℝ) * x 6) ^ 2)⁻¹ := (rfl)

private lemma lorGamma_eq_lorVD_step (i : Fin 39) (k : ℤ) (p q l m n : ℤ)
    (h : (sigmaLUnit ^ k).val *ᵥ lorReps i = ![p, q, l, m, n] ∨
      (sigmaLUnit ^ k).val *ᵥ lorReps i = -![p, q, l, m, n]) (x : Fin 7 → ℝ) :
    lorVD p q l m n x = lorGamma i k x := by
  rw [lorGamma_def, a2ExtWeylRep_sigmaL_zpow, lorVD_def]
  rcases h with hpos | hneg
  · rw [hpos]
  · rw [hneg, map_neg, map_neg, LinearMap.neg_apply, neg_sq]

private lemma lorVD_eq_calW7_step (p q l m n r s t u v a b : ℤ)
    (h : ![m - l, n - m, l - n, -q, q - p - l, -p, p] = ![r, s, t, u, v, a, b] ∨
      ![m - l, n - m, l - n, -q, q - p - l, -p, p] = -![r, s, t, u, v, a, b])
    (x : Fin 7 → ℝ) :
    lorVD p q l m n x = calW7 r s t u v a b x := by
  rw [lorVD_def, calW7_def, a2ExtRootVec_apply_coords, lorentzianBilin7_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Int.cast_neg]
  have hr : (m - l : ℤ) = r ∧ (n - m : ℤ) = s ∧ (l - n : ℤ) = t ∧ (-q : ℤ) = u ∧
      (q - p - l : ℤ) = v ∧ (-p : ℤ) = a ∧ p = b ∨
      (m - l : ℤ) = -r ∧ (n - m : ℤ) = -s ∧ (l - n : ℤ) = -t ∧ (-q : ℤ) = -u ∧
      (q - p - l : ℤ) = -v ∧ (-p : ℤ) = -a ∧ p = -b := by
    rcases h with hp | hn
    · left
      exact ⟨congrFun hp 0, congrFun hp 1, congrFun hp 2, congrFun hp 3,
        congrFun hp 4, congrFun hp 5, congrFun hp 6⟩
    · right
      exact ⟨congrFun hn 0, congrFun hn 1, congrFun hn 2, congrFun hn 3,
        congrFun hn 4, congrFun hn 5, congrFun hn 6⟩
  rcases hr with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨h0, h1, h2, h3, h4, h5, h6⟩
  · congr 2; push_cast; ring
  · have hlin : ((m - l : ℤ) : ℝ) * x 0 + ((n - m : ℤ) : ℝ) * x 1 +
        ((l - n : ℤ) : ℝ) * x 2 + ((-q : ℤ) : ℝ) * x 3 + ((q - p - l : ℤ) : ℝ) * x 4 +
        ((-p : ℤ) : ℝ) * x 5 + (p : ℝ) * x 6 =
        ((m - l : ℤ) : ℝ) * x 0 + ((n - m : ℤ) : ℝ) * x 1 + ((l - n : ℤ) : ℝ) * x 2 -
          ((p - q + l : ℤ) : ℝ) * x 4 - (q : ℝ) * x 3 - -((p : ℤ) : ℝ) * x 6 -
          ((p : ℤ) : ℝ) * x 5 := by
      push_cast; ring
    rw [← hlin, h0, h1, h2, h3, h4, h5, h6]
    push_cast
    rw [show (-(r : ℝ)) * x 0 + (-(s : ℝ)) * x 1 + (-(t : ℝ)) * x 2 +
        (-(u : ℝ)) * x 3 + (-(v : ℝ)) * x 4 + (-(a : ℝ)) * x 5 + (-(b : ℝ)) * x 6 =
        -((r : ℝ) * x 0 + (s : ℝ) * x 1 + (t : ℝ) * x 2 + (u : ℝ) * x 3 +
          (v : ℝ) * x 4 + (a : ℝ) * x 5 + (b : ℝ) * x 6) by ring, neg_sq]

private lemma lor_nat_step (p q l m n' r s t u v a b : ℤ) (i : Fin 39) (k : ℕ)
    (hsig : sigmaLMat0 ^ k *ᵥ lorReps i = ![p, q, l, m, n'] ∨
      sigmaLMat0 ^ k *ᵥ lorReps i = -![p, q, l, m, n'])
    (hw : ![m - l, n' - m, l - n', -q, q - p - l, -p, p] = ![r, s, t, u, v, a, b] ∨
      ![m - l, n' - m, l - n', -q, q - p - l, -p, p] = -![r, s, t, u, v, a, b])
    (x : Fin 7 → ℝ) :
    lorVD p q l m n' x = lorGamma i (k : ℤ) x ∧
      lorGamma i (k : ℤ) x = calW7 r s t u v a b x := by
  have hg : lorVD p q l m n' x = lorGamma i (k : ℤ) x :=
    lorGamma_eq_lorVD_step i (k : ℤ) p q l m n' (by rw [sigmaLUnit_zpow_nat]; exact hsig) x
  exact ⟨hg, hg.symm.trans (lorVD_eq_calW7_step p q l m n' r s t u v a b hw x)⟩

private lemma lor_neg_step (p q l m n' r s t u v a b : ℤ) (i : Fin 39) (k : ℕ)
    (hsig : sigmaLMatInv0 ^ k *ᵥ lorReps i = ![p, q, l, m, n'] ∨
      sigmaLMatInv0 ^ k *ᵥ lorReps i = -![p, q, l, m, n'])
    (hw : ![m - l, n' - m, l - n', -q, q - p - l, -p, p] = ![r, s, t, u, v, a, b] ∨
      ![m - l, n' - m, l - n', -q, q - p - l, -p, p] = -![r, s, t, u, v, a, b])
    (x : Fin 7 → ℝ) :
    lorVD p q l m n' x = lorGamma i (-(k : ℤ)) x ∧
      lorGamma i (-(k : ℤ)) x = calW7 r s t u v a b x := by
  have hg : lorVD p q l m n' x = lorGamma i (-(k : ℤ)) x :=
    lorGamma_eq_lorVD_step i (-(k : ℤ)) p q l m n' (by rw [sigmaLUnit_zpow_neg]; exact hsig) x
  exact ⟨hg, hg.symm.trans (lorVD_eq_calW7_step p q l m n' r s t u v a b hw x)⟩

/-- Exact Lorentzian level-3 Diophantine–orbit correspondence (all 77 solutions of Eq. (126)
with `0 ≤ p, q, l, m, n ≤ 3` from Eqs. (865–894)). -/
theorem lor_level3_correspondence (x : Fin 7 → ℝ) :
    (lorVD 0 0 0 0 1 x = lorGamma 0 0 x ∧ lorGamma 0 0 x = calW7 0 1 (-1) 0 0 0 0 x) ∧
    (lorVD 0 0 0 1 0 x = lorGamma 1 0 x ∧ lorGamma 1 0 x = calW7 1 (-1) 0 0 0 0 0 x) ∧
    (lorVD 0 0 0 1 1 x = lorGamma 2 0 x ∧ lorGamma 2 0 x = calW7 1 0 (-1) 0 0 0 0 x) ∧
    (lorVD 0 0 1 0 0 x = lorGamma 3 0 x ∧ lorGamma 3 0 x = calW7 1 0 (-1) 0 1 0 0 x) ∧
    (lorVD 0 0 1 0 1 x = lorGamma 1 (-1) x ∧ lorGamma 1 (-1) x = calW7 1 (-1) 0 0 1 0 0 x) ∧
    (lorVD 0 0 1 1 0 x = lorGamma 4 0 x ∧ lorGamma 4 0 x = calW7 0 1 (-1) 0 1 0 0 x) ∧
    (lorVD 0 0 1 1 2 x = lorGamma 5 0 x ∧ lorGamma 5 0 x = calW7 0 1 (-1) 0 (-1) 0 0 x) ∧
    (lorVD 0 0 1 2 1 x = lorGamma 6 0 x ∧ lorGamma 6 0 x = calW7 1 (-1) 0 0 (-1) 0 0 x) ∧
    (lorVD 0 0 1 2 2 x = lorGamma 0 (-1) x ∧ lorGamma 0 (-1) x = calW7 1 0 (-1) 0 (-1) 0 0 x) ∧
    (lorVD 0 0 2 1 1 x = lorGamma 7 0 x ∧ lorGamma 7 0 x = calW7 1 0 (-1) 0 2 0 0 x) ∧
    (lorVD 0 0 2 1 2 x = lorGamma 8 0 x ∧ lorGamma 8 0 x = calW7 1 (-1) 0 0 2 0 0 x) ∧
    (lorVD 0 0 2 2 1 x = lorGamma 9 0 x ∧ lorGamma 9 0 x = calW7 0 1 (-1) 0 2 0 0 x) ∧
    (lorVD 0 0 2 2 3 x = lorGamma 2 (-1) x ∧ lorGamma 2 (-1) x = calW7 0 1 (-1) 0 (-2) 0 0 x) ∧
    (lorVD 0 0 2 3 2 x = lorGamma 10 0 x ∧ lorGamma 10 0 x = calW7 1 (-1) 0 0 (-2) 0 0 x) ∧
    (lorVD 0 0 2 3 3 x = lorGamma 3 (-4) x ∧ lorGamma 3 (-4) x = calW7 1 0 (-1) 0 (-2) 0 0 x) ∧
    (lorVD 0 0 3 2 2 x = lorGamma 11 0 x ∧ lorGamma 11 0 x = calW7 1 0 (-1) 0 3 0 0 x) ∧
    (lorVD 0 0 3 2 3 x = lorGamma 12 0 x ∧ lorGamma 12 0 x = calW7 1 (-1) 0 0 3 0 0 x) ∧
    (lorVD 0 0 3 3 2 x = lorGamma 13 0 x ∧ lorGamma 13 0 x = calW7 0 1 (-1) 0 3 0 0 x) ∧
    (lorVD 0 1 0 0 0 x = lorGamma 3 (-1) x ∧ lorGamma 3 (-1) x = calW7 0 0 0 1 (-1) 0 0 x) ∧
    (lorVD 0 1 1 0 0 x = lorGamma 14 0 x ∧ lorGamma 14 0 x = calW7 1 0 (-1) 1 0 0 0 x) ∧
    (lorVD 0 1 1 0 1 x = lorGamma 4 (-1) x ∧ lorGamma 4 (-1) x = calW7 1 (-1) 0 1 0 0 0 x) ∧
    (lorVD 0 1 1 1 0 x = lorGamma 1 2 x ∧ lorGamma 1 2 x = calW7 0 1 (-1) 1 0 0 0 x) ∧
    (lorVD 0 1 1 1 2 x = lorGamma 14 (-2) x ∧ lorGamma 14 (-2) x = calW7 0 1 (-1) (-1) 0 0 0 x) ∧
    (lorVD 0 1 1 2 1 x = lorGamma 15 0 x ∧ lorGamma 15 0 x = calW7 1 (-1) 0 (-1) 0 0 0 x) ∧
    (lorVD 0 1 1 2 2 x = lorGamma 1 (-2) x ∧ lorGamma 1 (-2) x = calW7 1 0 (-1) (-1) 0 0 0 x) ∧
    (lorVD 0 1 3 1 2 x = lorGamma 16 0 x ∧ lorGamma 16 0 x = calW7 2 (-1) (-1) 1 2 0 0 x) ∧
    (lorVD 0 1 3 2 1 x = lorGamma 17 0 x ∧ lorGamma 17 0 x = calW7 1 1 (-2) 1 2 0 0 x) ∧
    (lorVD 0 2 2 1 1 x = lorGamma 18 0 x ∧ lorGamma 18 0 x = calW7 1 0 (-1) 2 0 0 0 x) ∧
    (lorVD 0 2 2 1 2 x = lorGamma 19 0 x ∧ lorGamma 19 0 x = calW7 1 (-1) 0 2 0 0 0 x) ∧
    (lorVD 0 2 2 2 1 x = lorGamma 20 0 x ∧ lorGamma 20 0 x = calW7 0 1 (-1) 2 0 0 0 x) ∧
    (lorVD 0 2 2 2 3 x = lorGamma 7 (-1) x ∧ lorGamma 7 (-1) x = calW7 0 1 (-1) (-2) 0 0 0 x) ∧
    (lorVD 0 2 2 3 2 x = lorGamma 21 0 x ∧ lorGamma 21 0 x = calW7 1 (-1) 0 (-2) 0 0 0 x) ∧
    (lorVD 0 2 2 3 3 x = lorGamma 22 0 x ∧ lorGamma 22 0 x = calW7 1 0 (-1) (-2) 0 0 0 x) ∧
    (lorVD 0 2 3 1 2 x = lorGamma 23 0 x ∧ lorGamma 23 0 x = calW7 2 (-1) (-1) 2 1 0 0 x) ∧
    (lorVD 0 2 3 2 1 x = lorGamma 24 0 x ∧ lorGamma 24 0 x = calW7 1 1 (-2) 2 1 0 0 x) ∧
    (lorVD 0 3 3 2 2 x = lorGamma 25 0 x ∧ lorGamma 25 0 x = calW7 1 0 (-1) 3 0 0 0 x) ∧
    (lorVD 0 3 3 2 3 x = lorGamma 26 0 x ∧ lorGamma 26 0 x = calW7 1 (-1) 0 3 0 0 0 x) ∧
    (lorVD 0 3 3 3 2 x = lorGamma 27 0 x ∧ lorGamma 27 0 x = calW7 0 1 (-1) 3 0 0 0 x) ∧
    (lorVD 1 0 0 0 0 x = lorGamma 3 (-2) x ∧ lorGamma 3 (-2) x = calW7 0 0 0 0 1 1 (-1) x) ∧
    (lorVD 1 0 1 1 1 x = lorGamma 28 0 x ∧ lorGamma 28 0 x = calW7 0 0 0 0 2 1 (-1) x) ∧
    (lorVD 1 0 2 2 2 x = lorGamma 29 0 x ∧ lorGamma 29 0 x = calW7 0 0 0 0 3 1 (-1) x) ∧
    (lorVD 1 0 3 3 3 x = lorGamma 30 0 x ∧ lorGamma 30 0 x = calW7 0 0 0 0 4 1 (-1) x) ∧
    (lorVD 1 1 0 0 0 x = lorGamma 14 (-1) x ∧ lorGamma 14 (-1) x = calW7 0 0 0 1 0 1 (-1) x) ∧
    (lorVD 1 1 1 0 0 x = lorGamma 5 1 x ∧ lorGamma 5 1 x = calW7 1 0 (-1) 1 1 1 (-1) x) ∧
    (lorVD 1 1 1 0 1 x = lorGamma 1 1 x ∧ lorGamma 1 1 x = calW7 1 (-1) 0 1 1 1 (-1) x) ∧
    (lorVD 1 1 1 1 0 x = lorGamma 2 1 x ∧ lorGamma 2 1 x = calW7 0 1 (-1) 1 1 1 (-1) x) ∧
    (lorVD 1 1 1 1 2 x = lorGamma 3 (-3) x ∧ lorGamma 3 (-3) x = calW7 0 (-1) 1 1 1 1 (-1) x) ∧
    (lorVD 1 1 1 2 1 x = lorGamma 8 1 x ∧ lorGamma 8 1 x = calW7 (-1) 1 0 1 1 1 (-1) x) ∧
    (lorVD 1 1 1 2 2 x = lorGamma 4 (-2) x ∧ lorGamma 4 (-2) x = calW7 (-1) 0 1 1 1 1 (-1) x) ∧
    (lorVD 1 1 3 1 2 x = lorGamma 22 1 x ∧ lorGamma 22 1 x = calW7 2 (-1) (-1) 1 3 1 (-1) x) ∧
    (lorVD 1 1 3 2 1 x = lorGamma 19 1 x ∧ lorGamma 19 1 x = calW7 1 1 (-2) 1 3 1 (-1) x) ∧
    (lorVD 1 2 1 1 1 x = lorGamma 28 1 x ∧ lorGamma 28 1 x = calW7 0 0 0 2 0 1 (-1) x) ∧
    (lorVD 1 2 3 1 1 x = lorGamma 28 2 x ∧ lorGamma 28 2 x = calW7 2 0 (-2) 2 2 1 (-1) x) ∧
    (lorVD 1 2 3 1 3 x = lorGamma 31 0 x ∧ lorGamma 31 0 x = calW7 2 (-2) 0 2 2 1 (-1) x) ∧
    (lorVD 1 2 3 3 1 x = lorGamma 31 1 x ∧ lorGamma 31 1 x = calW7 0 2 (-2) 2 2 1 (-1) x) ∧
    (lorVD 1 3 2 2 2 x = lorGamma 32 0 x ∧ lorGamma 32 0 x = calW7 0 0 0 3 0 1 (-1) x) ∧
    (lorVD 1 3 3 1 2 x = lorGamma 33 0 x ∧ lorGamma 33 0 x = calW7 2 (-1) (-1) 3 1 1 (-1) x) ∧
    (lorVD 1 3 3 2 1 x = lorGamma 6 2 x ∧ lorGamma 6 2 x = calW7 1 1 (-2) 3 1 1 (-1) x) ∧
    (lorVD 2 1 2 2 2 x = lorGamma 34 0 x ∧ lorGamma 34 0 x = calW7 0 0 0 1 3 2 (-2) x) ∧
    (lorVD 2 1 3 2 2 x = lorGamma 35 0 x ∧ lorGamma 35 0 x = calW7 1 0 (-1) 1 4 2 (-2) x) ∧
    (lorVD 2 1 3 2 3 x = lorGamma 36 0 x ∧ lorGamma 36 0 x = calW7 1 (-1) 0 1 4 2 (-2) x) ∧
    (lorVD 2 1 3 3 2 x = lorGamma 37 0 x ∧ lorGamma 37 0 x = calW7 0 1 (-1) 1 4 2 (-2) x) ∧
    (lorVD 2 2 2 1 1 x = lorGamma 0 1 x ∧ lorGamma 0 1 x = calW7 1 0 (-1) 2 2 2 (-2) x) ∧
    (lorVD 2 2 2 1 2 x = lorGamma 6 1 x ∧ lorGamma 6 1 x = calW7 1 (-1) 0 2 2 2 (-2) x) ∧
    (lorVD 2 2 2 2 1 x = lorGamma 3 1 x ∧ lorGamma 3 1 x = calW7 0 1 (-1) 2 2 2 (-2) x) ∧
    (lorVD 2 2 2 2 3 x = lorGamma 18 (-1) x ∧ lorGamma 18 (-1) x = calW7 0 (-1) 1 2 2 2 (-2) x) ∧
    (lorVD 2 2 2 3 2 x = lorGamma 12 1 x ∧ lorGamma 12 1 x = calW7 (-1) 1 0 2 2 2 (-2) x) ∧
    (lorVD 2 2 2 3 3 x = lorGamma 33 (-1) x ∧ lorGamma 33 (-1) x = calW7 (-1) 0 1 2 2 2 (-2) x) ∧
    (lorVD 2 2 3 1 2 x = lorGamma 15 1 x ∧ lorGamma 15 1 x = calW7 2 (-1) (-1) 2 3 2 (-2) x) ∧
    (lorVD 2 2 3 2 1 x = lorGamma 14 1 x ∧ lorGamma 14 1 x = calW7 1 1 (-2) 2 3 2 (-2) x) ∧
    (lorVD 2 3 2 2 2 x = lorGamma 29 1 x ∧ lorGamma 29 1 x = calW7 0 0 0 3 1 2 (-2) x) ∧
    (lorVD 2 3 3 1 2 x = lorGamma 8 2 x ∧ lorGamma 8 2 x = calW7 2 (-1) (-1) 3 2 2 (-2) x) ∧
    (lorVD 2 3 3 2 1 x = lorGamma 5 2 x ∧ lorGamma 5 2 x = calW7 1 1 (-2) 3 2 2 (-2) x) ∧
    (lorVD 3 2 3 3 3 x = lorGamma 38 0 x ∧ lorGamma 38 0 x = calW7 0 0 0 2 4 3 (-3) x) ∧
    (lorVD 3 3 3 2 2 x = lorGamma 4 1 x ∧ lorGamma 4 1 x = calW7 1 0 (-1) 3 3 3 (-3) x) ∧
    (lorVD 3 3 3 2 3 x = lorGamma 10 1 x ∧ lorGamma 10 1 x = calW7 1 (-1) 0 3 3 3 (-3) x) ∧
    (lorVD 3 3 3 3 2 x = lorGamma 7 1 x ∧ lorGamma 7 1 x = calW7 0 1 (-1) 3 3 3 (-3) x) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact lor_nat_step 0 0 0 0 1 0 1 (-1) 0 0 0 0 0 0 (by decide) (by decide) x
  · exact lor_nat_step 0 0 0 1 0 1 (-1) 0 0 0 0 0 1 0 (by decide) (by decide) x
  · exact lor_nat_step 0 0 0 1 1 1 0 (-1) 0 0 0 0 2 0 (by decide) (by decide) x
  · exact lor_nat_step 0 0 1 0 0 1 0 (-1) 0 1 0 0 3 0 (by decide) (by decide) x
  · exact lor_neg_step 0 0 1 0 1 1 (-1) 0 0 1 0 0 1 1 (by decide) (by decide) x
  · exact lor_nat_step 0 0 1 1 0 0 1 (-1) 0 1 0 0 4 0 (by decide) (by decide) x
  · exact lor_nat_step 0 0 1 1 2 0 1 (-1) 0 (-1) 0 0 5 0 (by decide) (by decide) x
  · exact lor_nat_step 0 0 1 2 1 1 (-1) 0 0 (-1) 0 0 6 0 (by decide) (by decide) x
  · exact lor_neg_step 0 0 1 2 2 1 0 (-1) 0 (-1) 0 0 0 1 (by decide) (by decide) x
  · exact lor_nat_step 0 0 2 1 1 1 0 (-1) 0 2 0 0 7 0 (by decide) (by decide) x
  · exact lor_nat_step 0 0 2 1 2 1 (-1) 0 0 2 0 0 8 0 (by decide) (by decide) x
  · exact lor_nat_step 0 0 2 2 1 0 1 (-1) 0 2 0 0 9 0 (by decide) (by decide) x
  · exact lor_neg_step 0 0 2 2 3 0 1 (-1) 0 (-2) 0 0 2 1 (by decide) (by decide) x
  · exact lor_nat_step 0 0 2 3 2 1 (-1) 0 0 (-2) 0 0 10 0 (by decide) (by decide) x
  · exact lor_neg_step 0 0 2 3 3 1 0 (-1) 0 (-2) 0 0 3 4 (by decide) (by decide) x
  · exact lor_nat_step 0 0 3 2 2 1 0 (-1) 0 3 0 0 11 0 (by decide) (by decide) x
  · exact lor_nat_step 0 0 3 2 3 1 (-1) 0 0 3 0 0 12 0 (by decide) (by decide) x
  · exact lor_nat_step 0 0 3 3 2 0 1 (-1) 0 3 0 0 13 0 (by decide) (by decide) x
  · exact lor_neg_step 0 1 0 0 0 0 0 0 1 (-1) 0 0 3 1 (by decide) (by decide) x
  · exact lor_nat_step 0 1 1 0 0 1 0 (-1) 1 0 0 0 14 0 (by decide) (by decide) x
  · exact lor_neg_step 0 1 1 0 1 1 (-1) 0 1 0 0 0 4 1 (by decide) (by decide) x
  · exact lor_nat_step 0 1 1 1 0 0 1 (-1) 1 0 0 0 1 2 (by decide) (by decide) x
  · exact lor_neg_step 0 1 1 1 2 0 1 (-1) (-1) 0 0 0 14 2 (by decide) (by decide) x
  · exact lor_nat_step 0 1 1 2 1 1 (-1) 0 (-1) 0 0 0 15 0 (by decide) (by decide) x
  · exact lor_neg_step 0 1 1 2 2 1 0 (-1) (-1) 0 0 0 1 2 (by decide) (by decide) x
  · exact lor_nat_step 0 1 3 1 2 2 (-1) (-1) 1 2 0 0 16 0 (by decide) (by decide) x
  · exact lor_nat_step 0 1 3 2 1 1 1 (-2) 1 2 0 0 17 0 (by decide) (by decide) x
  · exact lor_nat_step 0 2 2 1 1 1 0 (-1) 2 0 0 0 18 0 (by decide) (by decide) x
  · exact lor_nat_step 0 2 2 1 2 1 (-1) 0 2 0 0 0 19 0 (by decide) (by decide) x
  · exact lor_nat_step 0 2 2 2 1 0 1 (-1) 2 0 0 0 20 0 (by decide) (by decide) x
  · exact lor_neg_step 0 2 2 2 3 0 1 (-1) (-2) 0 0 0 7 1 (by decide) (by decide) x
  · exact lor_nat_step 0 2 2 3 2 1 (-1) 0 (-2) 0 0 0 21 0 (by decide) (by decide) x
  · exact lor_nat_step 0 2 2 3 3 1 0 (-1) (-2) 0 0 0 22 0 (by decide) (by decide) x
  · exact lor_nat_step 0 2 3 1 2 2 (-1) (-1) 2 1 0 0 23 0 (by decide) (by decide) x
  · exact lor_nat_step 0 2 3 2 1 1 1 (-2) 2 1 0 0 24 0 (by decide) (by decide) x
  · exact lor_nat_step 0 3 3 2 2 1 0 (-1) 3 0 0 0 25 0 (by decide) (by decide) x
  · exact lor_nat_step 0 3 3 2 3 1 (-1) 0 3 0 0 0 26 0 (by decide) (by decide) x
  · exact lor_nat_step 0 3 3 3 2 0 1 (-1) 3 0 0 0 27 0 (by decide) (by decide) x
  · exact lor_neg_step 1 0 0 0 0 0 0 0 0 1 1 (-1) 3 2 (by decide) (by decide) x
  · exact lor_nat_step 1 0 1 1 1 0 0 0 0 2 1 (-1) 28 0 (by decide) (by decide) x
  · exact lor_nat_step 1 0 2 2 2 0 0 0 0 3 1 (-1) 29 0 (by decide) (by decide) x
  · exact lor_nat_step 1 0 3 3 3 0 0 0 0 4 1 (-1) 30 0 (by decide) (by decide) x
  · exact lor_neg_step 1 1 0 0 0 0 0 0 1 0 1 (-1) 14 1 (by decide) (by decide) x
  · exact lor_nat_step 1 1 1 0 0 1 0 (-1) 1 1 1 (-1) 5 1 (by decide) (by decide) x
  · exact lor_nat_step 1 1 1 0 1 1 (-1) 0 1 1 1 (-1) 1 1 (by decide) (by decide) x
  · exact lor_nat_step 1 1 1 1 0 0 1 (-1) 1 1 1 (-1) 2 1 (by decide) (by decide) x
  · exact lor_neg_step 1 1 1 1 2 0 (-1) 1 1 1 1 (-1) 3 3 (by decide) (by decide) x
  · exact lor_nat_step 1 1 1 2 1 (-1) 1 0 1 1 1 (-1) 8 1 (by decide) (by decide) x
  · exact lor_neg_step 1 1 1 2 2 (-1) 0 1 1 1 1 (-1) 4 2 (by decide) (by decide) x
  · exact lor_nat_step 1 1 3 1 2 2 (-1) (-1) 1 3 1 (-1) 22 1 (by decide) (by decide) x
  · exact lor_nat_step 1 1 3 2 1 1 1 (-2) 1 3 1 (-1) 19 1 (by decide) (by decide) x
  · exact lor_nat_step 1 2 1 1 1 0 0 0 2 0 1 (-1) 28 1 (by decide) (by decide) x
  · exact lor_nat_step 1 2 3 1 1 2 0 (-2) 2 2 1 (-1) 28 2 (by decide) (by decide) x
  · exact lor_nat_step 1 2 3 1 3 2 (-2) 0 2 2 1 (-1) 31 0 (by decide) (by decide) x
  · exact lor_nat_step 1 2 3 3 1 0 2 (-2) 2 2 1 (-1) 31 1 (by decide) (by decide) x
  · exact lor_nat_step 1 3 2 2 2 0 0 0 3 0 1 (-1) 32 0 (by decide) (by decide) x
  · exact lor_nat_step 1 3 3 1 2 2 (-1) (-1) 3 1 1 (-1) 33 0 (by decide) (by decide) x
  · exact lor_nat_step 1 3 3 2 1 1 1 (-2) 3 1 1 (-1) 6 2 (by decide) (by decide) x
  · exact lor_nat_step 2 1 2 2 2 0 0 0 1 3 2 (-2) 34 0 (by decide) (by decide) x
  · exact lor_nat_step 2 1 3 2 2 1 0 (-1) 1 4 2 (-2) 35 0 (by decide) (by decide) x
  · exact lor_nat_step 2 1 3 2 3 1 (-1) 0 1 4 2 (-2) 36 0 (by decide) (by decide) x
  · exact lor_nat_step 2 1 3 3 2 0 1 (-1) 1 4 2 (-2) 37 0 (by decide) (by decide) x
  · exact lor_nat_step 2 2 2 1 1 1 0 (-1) 2 2 2 (-2) 0 1 (by decide) (by decide) x
  · exact lor_nat_step 2 2 2 1 2 1 (-1) 0 2 2 2 (-2) 6 1 (by decide) (by decide) x
  · exact lor_nat_step 2 2 2 2 1 0 1 (-1) 2 2 2 (-2) 3 1 (by decide) (by decide) x
  · exact lor_neg_step 2 2 2 2 3 0 (-1) 1 2 2 2 (-2) 18 1 (by decide) (by decide) x
  · exact lor_nat_step 2 2 2 3 2 (-1) 1 0 2 2 2 (-2) 12 1 (by decide) (by decide) x
  · exact lor_neg_step 2 2 2 3 3 (-1) 0 1 2 2 2 (-2) 33 1 (by decide) (by decide) x
  · exact lor_nat_step 2 2 3 1 2 2 (-1) (-1) 2 3 2 (-2) 15 1 (by decide) (by decide) x
  · exact lor_nat_step 2 2 3 2 1 1 1 (-2) 2 3 2 (-2) 14 1 (by decide) (by decide) x
  · exact lor_nat_step 2 3 2 2 2 0 0 0 3 1 2 (-2) 29 1 (by decide) (by decide) x
  · exact lor_nat_step 2 3 3 1 2 2 (-1) (-1) 3 2 2 (-2) 8 2 (by decide) (by decide) x
  · exact lor_nat_step 2 3 3 2 1 1 1 (-2) 3 2 2 (-2) 5 2 (by decide) (by decide) x
  · exact lor_nat_step 3 2 3 3 3 0 0 0 2 4 3 (-3) 38 0 (by decide) (by decide) x
  · exact lor_nat_step 3 3 3 2 2 1 0 (-1) 3 3 3 (-3) 4 1 (by decide) (by decide) x
  · exact lor_nat_step 3 3 3 2 3 1 (-1) 0 3 3 3 (-3) 10 1 (by decide) (by decide) x
  · exact lor_nat_step 3 3 3 3 2 0 1 (-1) 3 3 3 (-3) 7 1 (by decide) (by decide) x

/-- Exhaustive completeness of the 77 Lorentzian level-3 solutions of Eq. (126). -/
theorem lor_level3_diophantine_complete (p q l m n : Fin 4) :
    lorentzianBilin7
        (a2ExtRootVec ![(p.val : ℤ), (q.val : ℤ), (l.val : ℤ), (m.val : ℤ), (n.val : ℤ)])
        (a2ExtRootVec ![(p.val : ℤ), (q.val : ℤ), (l.val : ℤ), (m.val : ℤ), (n.val : ℤ)]) =
      2 ↔ (p.val, q.val, l.val, m.val, n.val) ∈
        (
        [(0, 0, 0, 0, 1), (0, 0, 0, 1, 0), (0, 0, 0, 1, 1), (0, 0, 1, 0, 0), (0, 0, 1, 0, 1),
          (0, 0, 1, 1, 0), (0, 0, 1, 1, 2), (0, 0, 1, 2, 1), (0, 0, 1, 2, 2), (0, 0, 2, 1, 1),
          (0, 0, 2, 1, 2), (0, 0, 2, 2, 1), (0, 0, 2, 2, 3), (0, 0, 2, 3, 2), (0, 0, 2, 3, 3),
          (0, 0, 3, 2, 2), (0, 0, 3, 2, 3), (0, 0, 3, 3, 2), (0, 1, 0, 0, 0), (0, 1, 1, 0, 0),
          (0, 1, 1, 0, 1), (0, 1, 1, 1, 0), (0, 1, 1, 1, 2), (0, 1, 1, 2, 1), (0, 1, 1, 2, 2),
          (0, 1, 3, 1, 2), (0, 1, 3, 2, 1), (0, 2, 2, 1, 1), (0, 2, 2, 1, 2), (0, 2, 2, 2, 1),
          (0, 2, 2, 2, 3), (0, 2, 2, 3, 2), (0, 2, 2, 3, 3), (0, 2, 3, 1, 2), (0, 2, 3, 2, 1),
          (0, 3, 3, 2, 2), (0, 3, 3, 2, 3), (0, 3, 3, 3, 2), (1, 0, 0, 0, 0), (1, 0, 1, 1, 1),
          (1, 0, 2, 2, 2), (1, 0, 3, 3, 3), (1, 1, 0, 0, 0), (1, 1, 1, 0, 0), (1, 1, 1, 0, 1),
          (1, 1, 1, 1, 0), (1, 1, 1, 1, 2), (1, 1, 1, 2, 1), (1, 1, 1, 2, 2), (1, 1, 3, 1, 2),
          (1, 1, 3, 2, 1), (1, 2, 1, 1, 1), (1, 2, 3, 1, 1), (1, 2, 3, 1, 3), (1, 2, 3, 3, 1),
          (1, 3, 2, 2, 2), (1, 3, 3, 1, 2), (1, 3, 3, 2, 1), (2, 1, 2, 2, 2), (2, 1, 3, 2, 2),
          (2, 1, 3, 2, 3), (2, 1, 3, 3, 2), (2, 2, 2, 1, 1), (2, 2, 2, 1, 2), (2, 2, 2, 2, 1),
          (2, 2, 2, 2, 3), (2, 2, 2, 3, 2), (2, 2, 2, 3, 3), (2, 2, 3, 1, 2), (2, 2, 3, 2, 1),
          (2, 3, 2, 2, 2), (2, 3, 3, 1, 2), (2, 3, 3, 2, 1), (3, 2, 3, 3, 3), (3, 3, 3, 2, 2),
          (3, 3, 3, 2, 3), (3, 3, 3, 3, 2)] :
          List (ℕ × ℕ × ℕ × ℕ × ℕ)) := by
  rw [show lorentzianBilin7
        (a2ExtRootVec ![(p.val : ℤ), (q.val : ℤ), (l.val : ℤ), (m.val : ℤ), (n.val : ℤ)])
        (a2ExtRootVec ![(p.val : ℤ), (q.val : ℤ), (l.val : ℤ), (m.val : ℤ), (n.val : ℤ)]) = 2 ↔
      (l.val : ℤ) ^ 2 - (l.val : ℤ) * ((m.val : ℤ) + (n.val : ℤ) + (q.val : ℤ)) +
        (m.val : ℤ) ^ 2 - (m.val : ℤ) * (n.val : ℤ) + (n.val : ℤ) ^ 2 +
        (p.val : ℤ) ^ 2 - (p.val : ℤ) * (q.val : ℤ) + (q.val : ℤ) ^ 2 = 1
    from a2ExtDiophantine_iff p.val q.val l.val m.val n.val]
  revert p q l m n
  decide

/-! ### Partial sums and Euler reflection formula (§4.1.4, Eqs. (903–938)) -/

/-- Family 1 (`p = k, q = 1 + k, l = k, m = k, n = k`) satisfies Eq. (126). -/
theorem partialSum1_diophantine (k : ℤ) :
    lorentzianBilin7 (a2ExtRootVec ![k, 1 + k, k, k, k])
      (a2ExtRootVec ![k, 1 + k, k, k, k]) = 2 :=
  (a2ExtDiophantine_iff k (1 + k) k k k).mpr (by ring)

/-- Family 2 (`p = k, q = k, l = k, m = 1 + k, n = 1 + k`) satisfies Eq. (126). -/
theorem partialSum2_diophantine (k : ℤ) :
    lorentzianBilin7 (a2ExtRootVec ![k, k, k, 1 + k, 1 + k])
      (a2ExtRootVec ![k, k, k, 1 + k, 1 + k]) = 2 :=
  (a2ExtDiophantine_iff k k k (1 + k) (1 + k)).mpr (by ring)

/-- Family 3 (`p = k, q = 2 k, l = 2 k + 1, m = k, n = k`) satisfies Eq. (126). -/
theorem partialSum3_diophantine (k : ℤ) :
    lorentzianBilin7 (a2ExtRootVec ![k, 2 * k, 2 * k + 1, k, k])
      (a2ExtRootVec ![k, 2 * k, 2 * k + 1, k, k]) = 2 :=
  (a2ExtDiophantine_iff k (2 * k) (2 * k + 1) k k).mpr (by ring)

/-- Family 4 (`p = -1 - k, q = -2 - 2 k, l = -2 k - 1, m = -1 - k, n = -1 - k`) satisfies
Eq. (126). -/
theorem partialSum4_diophantine (k : ℤ) :
    lorentzianBilin7 (a2ExtRootVec ![-1 - k, -2 - 2 * k, -2 * k - 1, -1 - k, -1 - k])
      (a2ExtRootVec ![-1 - k, -2 - 2 * k, -2 * k - 1, -1 - k, -1 - k]) = 2 :=
  (a2ExtDiophantine_iff (-1 - k) (-2 - 2 * k) (-2 * k - 1) (-1 - k) (-1 - k)).mpr (by ring)

private lemma partialSum1_dot (k : ℕ) (x : Fin 7 → ℝ) :
    lorentzianBilin7 (a2ExtRootVec ![(k : ℤ), 1 + (k : ℤ), (k : ℤ), (k : ℤ), (k : ℤ)]) x =
      -((x 3 - x 4) + (k : ℝ) * (x 3 + x 4 + x 5 - x 6)) := by
  rw [a2ExtRootVec_apply_coords, lorentzianBilin7_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  push_cast; ring

/-- Quadratic polynomial denominator form `A + B k + (B^2 / (4 A)) k^2` of Eq. (905). -/
theorem partialSum1_poly_eq (k : ℕ) {x : Fin 7 → ℝ} (hx34 : x 3 - x 4 ≠ 0) :
    let A : ℝ := x 3 ^ 2 - 2 * x 4 * x 3 + x 4 ^ 2
    let B : ℝ := 2 * x 3 ^ 2 + 2 * x 5 * x 3 - 2 * x 6 * x 3 -
      2 * x 4 ^ 2 - 2 * x 4 * x 5 + 2 * x 4 * x 6
    (lorentzianBilin7 (a2ExtRootVec ![(k : ℤ), 1 + (k : ℤ), (k : ℤ), (k : ℤ), (k : ℤ)]) x) ^ 2 =
      A + B * (k : ℝ) + B ^ 2 / (4 * A) * (k : ℝ) ^ 2 := by
  intro A B
  rw [partialSum1_dot]
  have hA : A = (x 3 - x 4) ^ 2 := by dsimp [A]; ring
  have hA0 : A ≠ 0 := by rw [hA]; exact pow_ne_zero 2 hx34
  field_simp [hA0]
  dsimp [A, B]; ring

/-- Closed-form trigamma evaluation of the first partial sum (Eqs. (905, 909)). -/
theorem hasSum_partialSum1 (g : ℝ) {x : Fin 7 → ℝ} (hD0 : x 3 + x 4 + x 5 - x 6 ≠ 0)
    (hx : ∀ k : ℕ, (x 3 - x 4) / (x 3 + x 4 + x 5 - x 6) + k ≠ 0) :
    HasSum (fun k : ℕ ↦
        g * ((lorentzianBilin7
          (a2ExtRootVec ![(k : ℤ), 1 + (k : ℤ), (k : ℤ), (k : ℤ), (k : ℤ)]) x) ^ 2)⁻¹)
      ((g / (x 3 + x 4 + x 5 - x 6) ^ 2) *
        Real.polygamma 1 ((x 3 - x 4) / (x 3 + x 4 + x 5 - x 6))) := by
  have hs := (Real.hasSum_polygamma (le_refl 1) hx).mul_left (g / (x 3 + x 4 + x 5 - x 6) ^ 2)
  refine hs.congr_fun fun k ↦ ?_
  have hnum : (-1 : ℝ) ^ (1 + 1) * ((1 : ℕ).factorial : ℝ) = 1 := by norm_num
  have hden : (x 3 + x 4 + x 5 - x 6) * ((x 3 - x 4) / (x 3 + x 4 + x 5 - x 6) + k) =
      (x 3 - x 4) + (k : ℝ) * (x 3 + x 4 + x 5 - x 6) := by field_simp [hD0]
  rw [partialSum1_dot, neg_sq, hnum, show (1 + 1 : ℕ) = 2 by rfl, ← hden, mul_pow]
  simp only [one_div, mul_inv]
  ring

/-- Non-vacuity and Basel specialization of `hasSum_partialSum1` at `x = ![0, 0, 0, 1, 0, 0, 0]`. -/
theorem hasSum_partialSum1_witness :
    HasSum (fun k : ℕ ↦
        ((lorentzianBilin7
          (a2ExtRootVec ![(k : ℤ), 1 + (k : ℤ), (k : ℤ), (k : ℤ), (k : ℤ)])
          ![0, 0, 0, 1, 0, 0, 0]) ^ 2)⁻¹)
      (Real.pi ^ 2 / 6) := by
  have hs := hasSum_partialSum1 1 (x := ![0, 0, 0, 1, 0, 0, 0]) (by norm_num) fun k ↦ by
    norm_num; positivity
  simpa [Real.polygamma_one_one] using hs

private lemma partialSum2_dot (k : ℕ) (x : Fin 7 → ℝ) :
    lorentzianBilin7 (a2ExtRootVec ![(k : ℤ), (k : ℤ), (k : ℤ), 1 + (k : ℤ), 1 + (k : ℤ)]) x =
      -((x 2 - x 0) + (k : ℝ) * (x 3 + x 4 + x 5 - x 6)) := by
  rw [a2ExtRootVec_apply_coords, lorentzianBilin7_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  push_cast; ring

/-- Closed-form trigamma evaluation of the second partial sum (repaired Eq. (914), correcting
numerator `q_2 - q_1` to `q_3 - q_1`). -/
theorem hasSum_partialSum2 (g : ℝ) {x : Fin 7 → ℝ} (hD0 : x 3 + x 4 + x 5 - x 6 ≠ 0)
    (hx : ∀ k : ℕ, (x 2 - x 0) / (x 3 + x 4 + x 5 - x 6) + k ≠ 0) :
    HasSum (fun k : ℕ ↦
        g * ((lorentzianBilin7
          (a2ExtRootVec ![(k : ℤ), (k : ℤ), (k : ℤ), 1 + (k : ℤ), 1 + (k : ℤ)]) x) ^ 2)⁻¹)
      ((g / (x 3 + x 4 + x 5 - x 6) ^ 2) *
        Real.polygamma 1 ((x 2 - x 0) / (x 3 + x 4 + x 5 - x 6))) := by
  have hs := (Real.hasSum_polygamma (le_refl 1) hx).mul_left (g / (x 3 + x 4 + x 5 - x 6) ^ 2)
  refine hs.congr_fun fun k ↦ ?_
  have hnum : (-1 : ℝ) ^ (1 + 1) * ((1 : ℕ).factorial : ℝ) = 1 := by norm_num
  have hden : (x 3 + x 4 + x 5 - x 6) * ((x 2 - x 0) / (x 3 + x 4 + x 5 - x 6) + k) =
      (x 2 - x 0) + (k : ℝ) * (x 3 + x 4 + x 5 - x 6) := by field_simp [hD0]
  rw [partialSum2_dot, neg_sq, hnum, show (1 + 1 : ℕ) = 2 by rfl, ← hden, mul_pow]
  simp only [one_div, mul_inv]
  ring

/-- Case-1 counterexample to Eq. (914): at `g = 1`, `x = ![0, 2, 1, 1, 0, 0, 0]`, the true
series sums to `π² / 6`, whereas printed Eq. (914) uses `(q_2 - q_1)/D₀ = 2` giving `π² / 6 - 1`. -/
theorem eq914_printed_counterexample :
    let x : Fin 7 → ℝ := ![0, 2, 1, 1, 0, 0, 0]
    HasSum (fun k : ℕ ↦
        ((lorentzianBilin7
          (a2ExtRootVec ![(k : ℤ), (k : ℤ), (k : ℤ), 1 + (k : ℤ), 1 + (k : ℤ)]) x) ^ 2)⁻¹)
      (Real.pi ^ 2 / 6) ∧
      (1 / (x 3 + x 4 + x 5 - x 6) ^ 2) *
        Real.polygamma 1 ((x 1 - x 0) / (x 3 + x 4 + x 5 - x 6)) = Real.pi ^ 2 / 6 - 1 ∧
      (1 / (x 3 + x 4 + x 5 - x 6) ^ 2) *
        Real.polygamma 1 ((x 1 - x 0) / (x 3 + x 4 + x 5 - x 6)) ≠ Real.pi ^ 2 / 6 := by
  intro x
  have hD0 : x 3 + x 4 + x 5 - x 6 ≠ 0 := by norm_num [x]
  have hx : ∀ k : ℕ, (x 2 - x 0) / (x 3 + x 4 + x 5 - x 6) + k ≠ 0 := fun k ↦ by
    norm_num [x]; positivity
  have hs := hasSum_partialSum2 1 hD0 hx
  have htrue : (1 / (x 3 + x 4 + x 5 - x 6) ^ 2) *
      Real.polygamma 1 ((x 2 - x 0) / (x 3 + x 4 + x 5 - x 6)) = Real.pi ^ 2 / 6 := by
    norm_num [x, Real.polygamma_one_one]
  have h1 : Real.polygamma 1 (1 + 1 : ℝ) = Real.pi ^ 2 / 6 - 1 := by
    rw [Real.polygamma_add_one (le_refl 1) (fun k ↦ by positivity), Real.polygamma_one_one]
    norm_num; ring
  have hpr : (1 / (x 3 + x 4 + x 5 - x 6) ^ 2) *
      Real.polygamma 1 ((x 1 - x 0) / (x 3 + x 4 + x 5 - x 6)) = Real.pi ^ 2 / 6 - 1 := by
    norm_num [x]; simpa [show (2 : ℝ) = 1 + 1 by norm_num] using h1
  refine ⟨?_, hpr, ?_⟩
  · rw [htrue] at hs; simpa only [one_mul] using hs
  · rw [hpr]; linarith

private lemma partialSum3_dot (k : ℕ) (x : Fin 7 → ℝ) :
    lorentzianBilin7
        (a2ExtRootVec ![(k : ℤ), 2 * (k : ℤ), 2 * (k : ℤ) + 1, (k : ℤ), (k : ℤ)]) x =
      -((x 0 - x 2 + x 4) + (k : ℝ) * (x 0 - x 2 + 2 * x 3 + x 4 + x 5 - x 6)) := by
  rw [a2ExtRootVec_apply_coords, lorentzianBilin7_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  push_cast; ring

private lemma partialSum4_dot (k : ℕ) (x : Fin 7 → ℝ) :
    lorentzianBilin7
        (a2ExtRootVec ![-1 - (k : ℤ), -2 - 2 * (k : ℤ), -2 * (k : ℤ) - 1,
          -1 - (k : ℤ), -1 - (k : ℤ)]) x =
      ((1 - (x 0 - x 2 + x 4) / (x 0 - x 2 + 2 * x 3 + x 4 + x 5 - x 6)) + (k : ℝ)) *
        (x 0 - x 2 + 2 * x 3 + x 4 + x 5 - x 6) ∨
      x 0 - x 2 + 2 * x 3 + x 4 + x 5 - x 6 = 0 := by
  by_cases hD : x 0 - x 2 + 2 * x 3 + x 4 + x 5 - x 6 = 0
  · exact Or.inr hD
  · left
    rw [a2ExtRootVec_apply_coords, lorentzianBilin7_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    push_cast
    field_simp [hD]
    ring

private lemma add_natCast_ne_zero_of_not_int {r : ℝ} (hr : ∀ m : ℤ, r ≠ m) (k : ℕ) :
    r + k ≠ 0 :=
  fun h ↦ hr (-k) (by push_cast; linarith)

private lemma one_sub_add_natCast_ne_zero_of_not_int {r : ℝ} (hr : ∀ m : ℤ, r ≠ m) (k : ℕ) :
    1 - r + k ≠ 0 :=
  fun h ↦ hr (1 + k) (by push_cast; linarith)

/-- Closed-form trigamma evaluation of `V₁(q)` (repaired Eqs. (917–922)). -/
theorem hasSum_partialSum_V1 (g : ℝ) {x : Fin 7 → ℝ}
    (hD : x 0 - x 2 + 2 * x 3 + x 4 + x 5 - x 6 ≠ 0)
    (hx : ∀ k : ℕ, (x 0 - x 2 + x 4) / (x 0 - x 2 + 2 * x 3 + x 4 + x 5 - x 6) + k ≠ 0) :
    HasSum (fun k : ℕ ↦
        g * ((lorentzianBilin7 (a2ExtRootVec ![(k : ℤ), 2 * (k : ℤ), 2 * (k : ℤ) + 1,
          (k : ℤ), (k : ℤ)]) x) ^ 2)⁻¹)
      ((g / (x 0 - x 2 + 2 * x 3 + x 4 + x 5 - x 6) ^ 2) *
        Real.polygamma 1
          ((x 0 - x 2 + x 4) / (x 0 - x 2 + 2 * x 3 + x 4 + x 5 - x 6))) := by
  have hs := (Real.hasSum_polygamma (le_refl 1) hx).mul_left
    (g / (x 0 - x 2 + 2 * x 3 + x 4 + x 5 - x 6) ^ 2)
  refine hs.congr_fun fun k ↦ ?_
  have hnum : (-1 : ℝ) ^ (1 + 1) * ((1 : ℕ).factorial : ℝ) = 1 := by norm_num
  have hden : (x 0 - x 2 + 2 * x 3 + x 4 + x 5 - x 6) *
      ((x 0 - x 2 + x 4) / (x 0 - x 2 + 2 * x 3 + x 4 + x 5 - x 6) + k) =
      (x 0 - x 2 + x 4) + (k : ℝ) * (x 0 - x 2 + 2 * x 3 + x 4 + x 5 - x 6) := by
    field_simp [hD]
  rw [partialSum3_dot, neg_sq, hnum, show (1 + 1 : ℕ) = 2 by rfl, ← hden, mul_pow]
  simp only [one_div, mul_inv]
  ring

/-- Factored numerator-denominator form of `hasSum_partialSum_V1` matching the structure of
repaired Eqs. (919–922) when `q₁ - q₃ + q₅ ≠ 0`. -/
theorem hasSum_partialSum_V1_factored (g : ℝ) {x : Fin 7 → ℝ}
    (hN : x 0 - x 2 + x 4 ≠ 0)
    (hD : x 0 - x 2 + 2 * x 3 + x 4 + x 5 - x 6 ≠ 0)
    (hx : ∀ k : ℕ, (x 0 - x 2 + x 4) / (x 0 - x 2 + 2 * x 3 + x 4 + x 5 - x 6) + k ≠ 0) :
    let N : ℝ := x 0 - x 2 + x 4
    let P : ℝ := N * (x 0 - x 2 + 2 * x 3 + x 4 + x 5) + (-x 0 + x 2 - x 4) * x 6
    HasSum (fun k : ℕ ↦
        g * ((lorentzianBilin7 (a2ExtRootVec ![(k : ℤ), 2 * (k : ℤ), 2 * (k : ℤ) + 1,
          (k : ℤ), (k : ℤ)]) x) ^ 2)⁻¹)
      ((g * N ^ 2 / P ^ 2) * Real.polygamma 1 (N ^ 2 / P)) := by
  intro N P
  let D : ℝ := x 0 - x 2 + 2 * x 3 + x 4 + x 5 - x 6
  have hP : P = N * D := by dsimp [N, D, P]; ring
  have h1 : N ^ 2 / P = N / D := by rw [hP]; field_simp [hN, hD]
  have h2 : g * N ^ 2 / P ^ 2 = g / D ^ 2 := by
    rw [hP, mul_pow, mul_comm (N ^ 2) (D ^ 2), mul_div_mul_right _ _ (pow_ne_zero 2 hN)]
  rw [h1, h2]
  exact hasSum_partialSum_V1 g hD hx

/-- Closed-form trigamma evaluation of `V₂(q)` (repaired Eqs. (925–930)). -/
theorem hasSum_partialSum_V2 (g : ℝ) {x : Fin 7 → ℝ}
    (hD : x 0 - x 2 + 2 * x 3 + x 4 + x 5 - x 6 ≠ 0)
    (hx : ∀ k : ℕ,
      1 - (x 0 - x 2 + x 4) / (x 0 - x 2 + 2 * x 3 + x 4 + x 5 - x 6) + k ≠ 0) :
    HasSum (fun k : ℕ ↦
        g * ((lorentzianBilin7 (a2ExtRootVec ![-1 - (k : ℤ), -2 - 2 * (k : ℤ),
          -2 * (k : ℤ) - 1, -1 - (k : ℤ), -1 - (k : ℤ)]) x) ^ 2)⁻¹)
      ((g / (x 0 - x 2 + 2 * x 3 + x 4 + x 5 - x 6) ^ 2) *
        Real.polygamma 1
          (1 - (x 0 - x 2 + x 4) / (x 0 - x 2 + 2 * x 3 + x 4 + x 5 - x 6))) := by
  have hs := (Real.hasSum_polygamma (le_refl 1) hx).mul_left
    (g / (x 0 - x 2 + 2 * x 3 + x 4 + x 5 - x 6) ^ 2)
  refine hs.congr_fun fun k ↦ ?_
  have hdot := (partialSum4_dot k x).resolve_right hD
  have hnum : (-1 : ℝ) ^ (1 + 1) * ((1 : ℕ).factorial : ℝ) = 1 := by norm_num
  rw [hdot, hnum, show (1 + 1 : ℕ) = 2 by rfl, mul_pow]
  simp only [one_div, mul_inv]
  ring

/-- Combined partial sum `V₁(q) + V₂(q)` evaluated via Euler's trigamma reflection formula
(repaired Eqs. (932–938)). -/
theorem hasSum_partialSum_V1_add_V2 (g : ℝ) {x : Fin 7 → ℝ}
    (hD : x 0 - x 2 + 2 * x 3 + x 4 + x 5 - x 6 ≠ 0)
    (hx : ∀ m : ℤ, (x 0 - x 2 + x 4) / (x 0 - x 2 + 2 * x 3 + x 4 + x 5 - x 6) ≠ m) :
    let r : ℝ := (x 0 - x 2 + x 4) / (x 0 - x 2 + 2 * x 3 + x 4 + x 5 - x 6)
    HasSum (fun k : ℕ ↦
        g * ((lorentzianBilin7 (a2ExtRootVec ![(k : ℤ), 2 * (k : ℤ), 2 * (k : ℤ) + 1,
          (k : ℤ), (k : ℤ)]) x) ^ 2)⁻¹ +
        g * ((lorentzianBilin7 (a2ExtRootVec ![-1 - (k : ℤ), -2 - 2 * (k : ℤ),
          -2 * (k : ℤ) - 1, -1 - (k : ℤ), -1 - (k : ℤ)]) x) ^ 2)⁻¹)
      ((g * Real.pi ^ 2 / (x 0 - x 2 + 2 * x 3 + x 4 + x 5 - x 6) ^ 2) *
        ((Real.sin (Real.pi * r)) ^ 2)⁻¹) := by
  intro r
  have hs1 := hasSum_partialSum_V1 g hD (add_natCast_ne_zero_of_not_int hx)
  have hs2 := hasSum_partialSum_V2 g hD (one_sub_add_natCast_ne_zero_of_not_int hx)
  have hadd := hs1.add hs2
  have href := Real.polygamma_one_one_sub_add hx
  convert hadd using 1
  rw [← mul_add, add_comm (Real.polygamma 1 r) (Real.polygamma 1 (1 - r)), href, div_pow]
  ring

/-- Case-1 counterexample to Eqs. (919–938):
1. Even at `g = 1` and `x = ![0, 0, 0, 2, 1, 0, 1]`, every denominator is nonzero and `V₁ + V₂`
   sums to `π² / 8`, whereas the printed polynomial `(q₁-q₃+q₅)(q₁-q₃+2q₄+q₅+q₆) + (-q₁+q₃-7q₅)q₇`
   evaluates to `-2` giving `π² / 4 ≠ π² / 8`.
2. At `g = 2` and `x = ![0, 0, 0, 1, 1, 0, 0]`, `V₁ + V₂` sums to `8 π² / 27`, whereas printed
   Eqs. (934–937) omit `g` and yield `4 π² / 27 ≠ 8 π² / 27`. -/
theorem eq919_938_printed_counterexample :
    let x1 : Fin 7 → ℝ := ![0, 0, 0, 2, 1, 0, 1]
    let p1 : ℝ := (x1 0 - x1 2 + x1 4) * (x1 0 - x1 2 + 2 * x1 3 + x1 4 + x1 5) +
      (-x1 0 + x1 2 - 7 * x1 4) * x1 6
    let x2 : Fin 7 → ℝ := ![0, 0, 0, 1, 1, 0, 0]
    let p2 : ℝ := (x2 0 - x2 2 + x2 4) * (x2 0 - x2 2 + 2 * x2 3 + x2 4 + x2 5) +
      (-x2 0 + x2 2 - 7 * x2 4) * x2 6
    (HasSum (fun k : ℕ ↦
        ((lorentzianBilin7 (a2ExtRootVec ![(k : ℤ), 2 * (k : ℤ), 2 * (k : ℤ) + 1,
          (k : ℤ), (k : ℤ)]) x1) ^ 2)⁻¹ +
        ((lorentzianBilin7 (a2ExtRootVec ![-1 - (k : ℤ), -2 - 2 * (k : ℤ),
          -2 * (k : ℤ) - 1, -1 - (k : ℤ), -1 - (k : ℤ)]) x1) ^ 2)⁻¹)
      (Real.pi ^ 2 / 8) ∧
      (Real.pi ^ 2 * (x1 0 - x1 2 + x1 4) ^ 2 / p1 ^ 2) *
        ((Real.sin (Real.pi * ((x1 0 - x1 2 + x1 4) ^ 2 / p1))) ^ 2)⁻¹ = Real.pi ^ 2 / 4 ∧
      Real.pi ^ 2 / 4 ≠ Real.pi ^ 2 / 8) ∧
    (HasSum (fun k : ℕ ↦
        2 * ((lorentzianBilin7 (a2ExtRootVec ![(k : ℤ), 2 * (k : ℤ), 2 * (k : ℤ) + 1,
          (k : ℤ), (k : ℤ)]) x2) ^ 2)⁻¹ +
        2 * ((lorentzianBilin7 (a2ExtRootVec ![-1 - (k : ℤ), -2 - 2 * (k : ℤ),
          -2 * (k : ℤ) - 1, -1 - (k : ℤ), -1 - (k : ℤ)]) x2) ^ 2)⁻¹)
      (8 * Real.pi ^ 2 / 27) ∧
      (Real.pi ^ 2 * (x2 0 - x2 2 + x2 4) ^ 2 / p2 ^ 2) *
        ((Real.sin (Real.pi * ((x2 0 - x2 2 + x2 4) ^ 2 / p2))) ^ 2)⁻¹ =
        4 * Real.pi ^ 2 / 27 ∧
      4 * Real.pi ^ 2 / 27 ≠ 8 * Real.pi ^ 2 / 27) := by
  intro x1 p1 x2 p2
  constructor
  · have hD1 : x1 0 - x1 2 + 2 * x1 3 + x1 4 + x1 5 - x1 6 ≠ 0 := by norm_num [x1]
    have hx1 : ∀ m : ℤ,
        (x1 0 - x1 2 + x1 4) / (x1 0 - x1 2 + 2 * x1 3 + x1 4 + x1 5 - x1 6) ≠ m := by
      intro m hm
      have h14 : (1 / 4 : ℝ) = (m : ℝ) := by norm_num [x1] at hm; exact hm
      have h4m : (1 : ℤ) = 4 * m := by
        exact_mod_cast (by linarith : (1 : ℝ) = 4 * (m : ℝ))
      omega
    have hs1 := hasSum_partialSum_V1_add_V2 1 hD1 hx1
    have hval1 : (1 * Real.pi ^ 2 / (x1 0 - x1 2 + 2 * x1 3 + x1 4 + x1 5 - x1 6) ^ 2) *
        ((Real.sin (Real.pi * ((x1 0 - x1 2 + x1 4) /
          (x1 0 - x1 2 + 2 * x1 3 + x1 4 + x1 5 - x1 6)))) ^ 2)⁻¹ = Real.pi ^ 2 / 8 := by
      have harg : Real.pi * ((x1 0 - x1 2 + x1 4) /
          (x1 0 - x1 2 + 2 * x1 3 + x1 4 + x1 5 - x1 6)) = Real.pi / 4 := by
        norm_num [x1]; ring
      have hd : x1 0 - x1 2 + 2 * x1 3 + x1 4 + x1 5 - x1 6 = 4 := by norm_num [x1]
      rw [harg, hd, Real.sin_pi_div_four]
      have hsq : (Real.sqrt 2 / 2) ^ 2 = (1 / 2 : ℝ) := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      rw [hsq]
      ring
    have hp1 : (Real.pi ^ 2 * (x1 0 - x1 2 + x1 4) ^ 2 / p1 ^ 2) *
        ((Real.sin (Real.pi * ((x1 0 - x1 2 + x1 4) ^ 2 / p1))) ^ 2)⁻¹ = Real.pi ^ 2 / 4 := by
      have hp1v : p1 = -2 := by norm_num [p1, x1]
      have hnum1 : x1 0 - x1 2 + x1 4 = 1 := by norm_num [x1]
      rw [hp1v, hnum1]
      rw [show Real.pi * ((1 : ℝ) ^ 2 / (-2 : ℝ)) = -(Real.pi / 2) by ring, Real.sin_neg,
        Real.sin_pi_div_two]
      ring
    refine ⟨?_, hp1, ?_⟩
    · dsimp only at hs1; rw [hval1] at hs1; simpa only [one_mul] using hs1
    · nlinarith [Real.pi_pos]
  · have hD2 : x2 0 - x2 2 + 2 * x2 3 + x2 4 + x2 5 - x2 6 ≠ 0 := by norm_num [x2]
    have hx2 : ∀ m : ℤ,
        (x2 0 - x2 2 + x2 4) / (x2 0 - x2 2 + 2 * x2 3 + x2 4 + x2 5 - x2 6) ≠ m := by
      intro m hm
      have h13 : (1 / 3 : ℝ) = (m : ℝ) := by norm_num [x2] at hm; exact hm
      have h3m : (1 : ℤ) = 3 * m := by
        exact_mod_cast (by linarith : (1 : ℝ) = 3 * (m : ℝ))
      omega
    have hs2 := hasSum_partialSum_V1_add_V2 2 hD2 hx2
    have hval2 : (2 * Real.pi ^ 2 / (x2 0 - x2 2 + 2 * x2 3 + x2 4 + x2 5 - x2 6) ^ 2) *
        ((Real.sin (Real.pi * ((x2 0 - x2 2 + x2 4) /
          (x2 0 - x2 2 + 2 * x2 3 + x2 4 + x2 5 - x2 6)))) ^ 2)⁻¹ =
        8 * Real.pi ^ 2 / 27 := by
      have harg : Real.pi * ((x2 0 - x2 2 + x2 4) /
          (x2 0 - x2 2 + 2 * x2 3 + x2 4 + x2 5 - x2 6)) = Real.pi / 3 := by
        norm_num [x2]; ring
      have hd : x2 0 - x2 2 + 2 * x2 3 + x2 4 + x2 5 - x2 6 = 3 := by norm_num [x2]
      rw [harg, hd, Real.sin_pi_div_three]
      have hsq : (Real.sqrt 3 / 2) ^ 2 = (3 / 4 : ℝ) := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      rw [hsq]
      ring
    have hp2 : (Real.pi ^ 2 * (x2 0 - x2 2 + x2 4) ^ 2 / p2 ^ 2) *
        ((Real.sin (Real.pi * ((x2 0 - x2 2 + x2 4) ^ 2 / p2))) ^ 2)⁻¹ =
        4 * Real.pi ^ 2 / 27 := by
      have hp2v : p2 = 3 := by norm_num [p2, x2]
      have hnum2 : x2 0 - x2 2 + x2 4 = 1 := by norm_num [x2]
      rw [hp2v, hnum2]
      rw [show Real.pi * ((1 : ℝ) ^ 2 / (3 : ℝ)) = Real.pi / 3 by ring, Real.sin_pi_div_three]
      have hsq : (Real.sqrt 3 / 2) ^ 2 = (3 / 4 : ℝ) := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      rw [hsq]
      ring
    refine ⟨?_, hp2, ?_⟩
    · dsimp only at hs2; rw [hval2] at hs2; exact hs2
    · nlinarith [Real.pi_pos]

end Papers.arxiv_2307_02613

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Danai Deligeorgaki, Daniel McGinnis, Andrés
   R. Vindas-Meléndez, "Ehrhart Bounds for Panhandle and Paving Matroids through Enumeration of
   Chain Forests", arXiv:2311.01640, https://arxiv.org/abs/2311.01640, DOI:
   https://doi.org/10.1137/25m1738103. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.Binomial

import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Ehrhart Factor Polynomials and Telescoping Binomial Identities

Definitions of the Ehrhart factor polynomials `varphiPoly` ($\varphi_{r,s,n}(t)$) and `psiPoly`
($\psi_{r,s,n}(t)$), their degree bounds, and the telescoping Chu–Vandermonde identities relating
lattice-slice alternating sums to `(varphiPoly r s n).eval t` and `(psiPoly r s n).eval t`, for
Danai Deligeorgaki, Daniel McGinnis, and Andrés R. Vindas-Meléndez, *"Ehrhart Bounds for Panhandle
and Paving Matroids through Enumeration of Chain Forests"* (`arXiv:2311.01640v3`), proved under
standard Lean axioms.

## Main declarations

- `varphiPoly`, `varphiPoly_def`, `eval_varphiPoly`, `varphiPoly_natDegree_le`.
- `psiPoly`, `psiPoly_def`, `eval_psiPoly`, `psiPoly_natDegree_le`.
- `mul_ringChoose_succ`, `ringChoose_succ_left_mul`, `sum_choose_mul_ringChoose_eq`.
- `sum_panhandle_eq_eval_varphiPoly`, `sum_excess_eq_eval_psiPoly`.

## Source correspondence

Anchored to `SecondArxivSubmission.tex` (`arXiv:2311.01640v3`):

- `\label{formula for positivity}`, `\label{phisrlt}` (lines 202–212):
  `varphiPoly`, `eval_varphiPoly`, `sum_panhandle_eq_eval_varphiPoly`.
- `\label{thm:Ehrhart-paving-improved-formula}` (lines 1370–1379):
  `psiPoly`, `eval_psiPoly`, `sum_excess_eq_eval_psiPoly`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_01640

/-- The polynomial factor `\varphi_{r,s,n}(t)` appearing in the Ehrhart polynomial of the
panhandle matroid `\Pan_{r,s,n}`. -/
noncomputable def varphiPoly (r s n : ℕ) : Polynomial ℝ :=
  ∑ i ∈ Finset.range (s - r + 1),
    (-1 : Polynomial ℝ) ^ i * Polynomial.C ((Nat.choose s i : ℕ) : ℝ) *
      ∑ l ∈ Finset.range s,
        Polynomial.C (((n - 2 - l).factorial * l.factorial : ℕ) : ℝ) *
          Ring.choose
            (Polynomial.C ((s : ℝ) - 1 - (l : ℝ) - (i : ℝ)) +
              Polynomial.C ((s : ℝ) - (r : ℝ) - (i : ℝ) + 1) * Polynomial.X)
            (s - 1 - l) *
          Ring.choose
            (Polynomial.C ((s : ℝ) - 1 - (i : ℝ)) +
              Polynomial.C ((s : ℝ) - (r : ℝ) - (i : ℝ)) * Polynomial.X)
            l

/-- Definitional unfolding of `varphiPoly`. -/
theorem varphiPoly_def (r s n : ℕ) :
    varphiPoly r s n =
      ∑ i ∈ Finset.range (s - r + 1),
        (-1 : Polynomial ℝ) ^ i * Polynomial.C ((Nat.choose s i : ℕ) : ℝ) *
          ∑ l ∈ Finset.range s,
            Polynomial.C (((n - 2 - l).factorial * l.factorial : ℕ) : ℝ) *
              Ring.choose
                (Polynomial.C ((s : ℝ) - 1 - (l : ℝ) - (i : ℝ)) +
                  Polynomial.C ((s : ℝ) - (r : ℝ) - (i : ℝ) + 1) * Polynomial.X)
                (s - 1 - l) *
              Ring.choose
                (Polynomial.C ((s : ℝ) - 1 - (i : ℝ)) +
                  Polynomial.C ((s : ℝ) - (r : ℝ) - (i : ℝ)) * Polynomial.X)
                l := by
  rfl

/-- The polynomial factor `\psi_{r,s,n}(t)` appearing in the stressed-hyperplane relaxation
Ehrhart formula. -/
noncomputable def psiPoly (r s n : ℕ) : Polynomial ℝ :=
  ∑ i ∈ Finset.range (s - r + 1),
    (-1 : Polynomial ℝ) ^ i * Polynomial.C ((Nat.choose s i : ℕ) : ℝ) *
      ∑ l ∈ Finset.range s,
        Polynomial.C (((n - 2 - l).factorial * l.factorial : ℕ) : ℝ) *
          Ring.choose
            (Polynomial.C ((s : ℝ) - 2 - (l : ℝ) - (i : ℝ)) +
              Polynomial.C ((s : ℝ) - (r : ℝ) - (i : ℝ) + 1) * Polynomial.X)
            (s - 1 - l) *
          Ring.choose
            (Polynomial.C ((s : ℝ) - 1 - (i : ℝ)) +
              Polynomial.C ((s : ℝ) - (r : ℝ) - (i : ℝ)) * Polynomial.X)
            l

/-- Definitional unfolding of `psiPoly`. -/
theorem psiPoly_def (r s n : ℕ) :
    psiPoly r s n =
      ∑ i ∈ Finset.range (s - r + 1),
        (-1 : Polynomial ℝ) ^ i * Polynomial.C ((Nat.choose s i : ℕ) : ℝ) *
          ∑ l ∈ Finset.range s,
            Polynomial.C (((n - 2 - l).factorial * l.factorial : ℕ) : ℝ) *
              Ring.choose
                (Polynomial.C ((s : ℝ) - 2 - (l : ℝ) - (i : ℝ)) +
                  Polynomial.C ((s : ℝ) - (r : ℝ) - (i : ℝ) + 1) * Polynomial.X)
                (s - 1 - l) *
              Ring.choose
                (Polynomial.C ((s : ℝ) - 1 - (i : ℝ)) +
                  Polynomial.C ((s : ℝ) - (r : ℝ) - (i : ℝ)) * Polynomial.X)
                l := by
  rfl

/-- Evaluation of `varphiPoly r s n` at `t : ℝ`. -/
theorem eval_varphiPoly (r s n : ℕ) (t : ℝ) :
    (varphiPoly r s n).eval t =
      ∑ i ∈ Finset.range (s - r + 1),
        (-1 : ℝ) ^ i * ((Nat.choose s i : ℕ) : ℝ) *
          ∑ l ∈ Finset.range s,
            (((n - 2 - l).factorial * l.factorial : ℕ) : ℝ) *
              Ring.choose
                ((s : ℝ) - 1 - (l : ℝ) - (i : ℝ) +
                  ((s : ℝ) - (r : ℝ) - (i : ℝ) + 1) * t)
                (s - 1 - l) *
              Ring.choose
                ((s : ℝ) - 1 - (i : ℝ) +
                  ((s : ℝ) - (r : ℝ) - (i : ℝ)) * t)
                l := by
  rw [varphiPoly_def]
  change (Polynomial.evalRingHom t) _ = _
  simp only [map_sum, map_mul, map_pow, map_neg, map_one, map_add, Ring.map_choose,
    Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X]

/-- Evaluation of `psiPoly r s n` at `t : ℝ`. -/
theorem eval_psiPoly (r s n : ℕ) (t : ℝ) :
    (psiPoly r s n).eval t =
      ∑ i ∈ Finset.range (s - r + 1),
        (-1 : ℝ) ^ i * ((Nat.choose s i : ℕ) : ℝ) *
          ∑ l ∈ Finset.range s,
            (((n - 2 - l).factorial * l.factorial : ℕ) : ℝ) *
              Ring.choose
                ((s : ℝ) - 2 - (l : ℝ) - (i : ℝ) +
                  ((s : ℝ) - (r : ℝ) - (i : ℝ) + 1) * t)
                (s - 1 - l) *
              Ring.choose
                ((s : ℝ) - 1 - (i : ℝ) +
                  ((s : ℝ) - (r : ℝ) - (i : ℝ)) * t)
                l := by
  rw [psiPoly_def]
  change (Polynomial.evalRingHom t) _ = _
  simp only [map_sum, map_mul, map_pow, map_neg, map_one, map_add, Ring.map_choose,
    Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X]

private lemma natDegree_descPochhammer_smeval_le {q : Polynomial ℝ} (hq : q.natDegree ≤ 1) :
    ∀ d : ℕ, ((_root_.descPochhammer ℤ d).smeval q).natDegree ≤ d
  | 0 => by simp
  | d + 1 => by
    rw [_root_.descPochhammer_succ_right, Polynomial.smeval_mul]
    have hlin : ((Polynomial.X - (d : Polynomial ℤ)).smeval q).natDegree ≤ 1 := by
      simp only [Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast,
        pow_one, pow_zero, nsmul_one]
      exact (Polynomial.natDegree_sub_le _ _).trans (max_le hq (by simp))
    exact Polynomial.natDegree_mul_le.trans
      (Nat.add_le_add (natDegree_descPochhammer_smeval_le hq d) hlin)

private lemma natDegree_ringChoose_linear_le (a b : ℝ) (d : ℕ) :
    (Ring.choose (Polynomial.C a + Polynomial.C b * Polynomial.X) d).natDegree ≤ d := by
  let q : Polynomial ℝ := Polynomial.C a + Polynomial.C b * Polynomial.X
  have hq : q.natDegree ≤ 1 := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
  have hne : ((d.factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  have hsmul : Polynomial.C ((d.factorial : ℕ) : ℝ) * Ring.choose q d =
      (_root_.descPochhammer ℤ d).smeval q := by
    rw [Polynomial.C_eq_natCast, ← nsmul_eq_mul, ← Ring.descPochhammer_eq_factorial_smul_choose]
  rw [← Polynomial.natDegree_C_mul hne, hsmul]
  exact natDegree_descPochhammer_smeval_le hq d

private lemma natDegree_weighted_ringChoose_sum_le (s n : ℕ) (a₁ b₁ a₂ b₂ : ℕ → ℝ) (i : ℕ) :
    ((-1 : Polynomial ℝ) ^ i * Polynomial.C ((Nat.choose s i : ℕ) : ℝ) *
      ∑ l ∈ Finset.range s,
        Polynomial.C (((n - 2 - l).factorial * l.factorial : ℕ) : ℝ) *
          Ring.choose (Polynomial.C (a₁ l) + Polynomial.C (b₁ l) * Polynomial.X) (s - 1 - l) *
          Ring.choose (Polynomial.C (a₂ l) + Polynomial.C (b₂ l) * Polynomial.X) l).natDegree ≤
      s - 1 := by
  have h1 : ((-1 : Polynomial ℝ) ^ i * Polynomial.C ((Nat.choose s i : ℕ) : ℝ)).natDegree = 0 := by
    have hpow : ((-1 : Polynomial ℝ) ^ i).natDegree = 0 := by
      rw [← Polynomial.C_1, ← Polynomial.C_neg, ← Polynomial.C_pow, Polynomial.natDegree_C]
    exact Nat.le_zero.mp (Polynomial.natDegree_mul_le.trans (by simp [hpow]))
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [h1, zero_add]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun l hl ↦ ?_
  rw [Finset.mem_range] at hl
  refine Polynomial.natDegree_mul_le.trans ?_
  exact (Nat.add_le_add ((Polynomial.natDegree_C_mul_le _ _).trans
    (natDegree_ringChoose_linear_le _ _ _)) (natDegree_ringChoose_linear_le _ _ _)).trans (by omega)

/-- The polynomial `varphiPoly r s n` has `natDegree` at most `s - 1`. -/
theorem varphiPoly_natDegree_le (r s n : ℕ) : (varphiPoly r s n).natDegree ≤ s - 1 := by
  rw [varphiPoly_def]
  exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦
    natDegree_weighted_ringChoose_sum_le s n
      (fun l ↦ (s : ℝ) - 1 - (l : ℝ) - (i : ℝ)) (fun _ ↦ (s : ℝ) - (r : ℝ) - (i : ℝ) + 1)
      (fun _ ↦ (s : ℝ) - 1 - (i : ℝ)) (fun _ ↦ (s : ℝ) - (r : ℝ) - (i : ℝ)) i

/-- The polynomial `psiPoly r s n` has `natDegree` at most `s - 1`. -/
theorem psiPoly_natDegree_le (r s n : ℕ) : (psiPoly r s n).natDegree ≤ s - 1 := by
  rw [psiPoly_def]
  exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦
    natDegree_weighted_ringChoose_sum_le s n
      (fun l ↦ (s : ℝ) - 2 - (l : ℝ) - (i : ℝ)) (fun _ ↦ (s : ℝ) - (r : ℝ) - (i : ℝ) + 1)
      (fun _ ↦ (s : ℝ) - 1 - (i : ℝ)) (fun _ ↦ (s : ℝ) - (r : ℝ) - (i : ℝ)) i

/-! ### Lattice-sum to `varphiPoly` / `psiPoly` identities -/

attribute [local instance] BinomialRing.toHasUniqueDiv in
/-- Absorption step `(k + 1) * Ring.choose x (k + 1) = (x - k) * Ring.choose x k`. -/
theorem mul_ringChoose_succ {R : Type*} [CommRing R] [BinomialRing R] (x : R) (k : ℕ) :
    ((k + 1 : ℕ) : R) * Ring.choose x (k + 1) = (x - (k : R)) * Ring.choose x k := by
  apply nsmul_right_injective (Nat.factorial_ne_zero k)
  calc
    k.factorial • (((k + 1 : ℕ) : R) * Ring.choose x (k + 1))
        = (k + 1).factorial • Ring.choose x (k + 1) := by
          rw [Nat.factorial_succ, mul_comm (k + 1) k.factorial, mul_smul, nsmul_eq_mul,
            nsmul_eq_mul, nsmul_eq_mul]
    _ = (_root_.descPochhammer ℤ (k + 1)).smeval x :=
          (Ring.descPochhammer_eq_factorial_smul_choose x (k + 1)).symm
    _ = (_root_.descPochhammer ℤ k).smeval x * (x - (k : R)) := by
          rw [_root_.descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
            Polynomial.smeval_X, Polynomial.smeval_natCast, pow_one, pow_zero, nsmul_one]
    _ = (k.factorial • Ring.choose x k) * (x - (k : R)) := by
          rw [Ring.descPochhammer_eq_factorial_smul_choose]
    _ = k.factorial • ((x - (k : R)) * Ring.choose x k) := by
          rw [nsmul_eq_mul, nsmul_eq_mul]; ring

attribute [local instance] BinomialRing.toHasUniqueDiv in
/-- Shifted absorption step `(k + 1) * Ring.choose (x + 1) (k + 1) = (x + 1) * Ring.choose x k`. -/
theorem ringChoose_succ_left_mul {R : Type*} [CommRing R] [BinomialRing R] (x : R) (k : ℕ) :
    ((k + 1 : ℕ) : R) * Ring.choose (x + 1) (k + 1) = (x + 1) * Ring.choose x k := by
  apply nsmul_right_injective (Nat.factorial_ne_zero k)
  have hstep : (_root_.descPochhammer ℤ (k + 1)).smeval (x + 1) =
      (x + 1) * (_root_.descPochhammer ℤ k).smeval x := by
    rw [_root_.descPochhammer_succ_left, Polynomial.X_mul, Polynomial.smeval_mul_X,
      Polynomial.smeval_comp, Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_one,
      pow_one, pow_zero, one_smul, add_sub_cancel_right, mul_comm]
  calc
    k.factorial • (((k + 1 : ℕ) : R) * Ring.choose (x + 1) (k + 1))
        = (k + 1).factorial • Ring.choose (x + 1) (k + 1) := by
          rw [Nat.factorial_succ, mul_comm (k + 1) k.factorial, mul_smul, nsmul_eq_mul,
            nsmul_eq_mul, nsmul_eq_mul]
    _ = (_root_.descPochhammer ℤ (k + 1)).smeval (x + 1) :=
          (Ring.descPochhammer_eq_factorial_smul_choose (x + 1) (k + 1)).symm
    _ = (x + 1) * (_root_.descPochhammer ℤ k).smeval x := hstep
    _ = (x + 1) * (k.factorial • Ring.choose x k) := by
          rw [Ring.descPochhammer_eq_factorial_smul_choose]
    _ = k.factorial • ((x + 1) * Ring.choose x k) := by
          rw [nsmul_eq_mul, nsmul_eq_mul]; ring

private lemma sum_telescoping_ringChoose {a : ℕ} (ha : 1 ≤ a) (b : ℕ) (t A : ℝ) :
    ∑ l ∈ Finset.range (b + 1),
      (((a + b - 1 - l).factorial * l.factorial : ℕ) : ℝ) *
        ((t + (a : ℝ)) * Ring.choose (A + t - (l : ℝ)) (b - l) -
          t * Ring.choose (A + t - 1 - (l : ℝ)) (b - l)) * Ring.choose A l =
      (((a + b).factorial : ℕ) : ℝ) * Ring.choose (A + t) b := by
  let G : ℕ → ℝ := fun l ↦
    if l ≤ b then
      (((a + b - l).factorial * l.factorial : ℕ) : ℝ) *
        Ring.choose (A + t - (l : ℝ)) (b - l) * Ring.choose A l
    else 0
  have hG0 : G 0 = (((a + b).factorial : ℕ) : ℝ) * Ring.choose (A + t) b := by simp [G]
  have hGb1 : G (b + 1) = 0 := by simp [G]
  have hstep : ∀ l ∈ Finset.range (b + 1),
      (((a + b - 1 - l).factorial * l.factorial : ℕ) : ℝ) *
          ((t + (a : ℝ)) * Ring.choose (A + t - (l : ℝ)) (b - l) -
            t * Ring.choose (A + t - 1 - (l : ℝ)) (b - l)) * Ring.choose A l =
        G l - G (l + 1) := by
    intro l hl
    have hlb : l ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have hGl : G l = (((a + b - l).factorial * l.factorial : ℕ) : ℝ) *
        Ring.choose (A + t - (l : ℝ)) (b - l) * Ring.choose A l := by simp [G, hlb]
    have hfac_ab : ((a + b - l).factorial : ℝ) =
        ((a + b - l : ℕ) : ℝ) * (((a + b - 1 - l).factorial : ℕ) : ℝ) := by
      have h1 := Nat.mul_factorial_pred (n := a + b - l) (by omega)
      rw [show a + b - l - 1 = a + b - 1 - l by omega] at h1
      exact_mod_cast h1.symm
    have hcast_abl : ((a + b - l : ℕ) : ℝ) = (a : ℝ) + (b : ℝ) - (l : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add]
    rcases eq_or_lt_of_le hlb with rfl | hlt
    · have hGsucc : G (l + 1) = 0 := by simp [G]
      have ha_fac : ((a.factorial : ℕ) : ℝ) = (a : ℝ) * (((a - 1).factorial : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mul_factorial_pred (by omega)).symm
      rw [hGl, hGsucc, sub_zero, Nat.sub_self, Ring.choose_zero_right, Ring.choose_zero_right,
        show a + l - 1 - l = a - 1 by omega, show a + l - l = a by omega,
        Nat.cast_mul, Nat.cast_mul, ha_fac]
      ring
    · have hGsucc : G (l + 1) = (((a + b - (l + 1)).factorial * (l + 1).factorial : ℕ) : ℝ) *
          Ring.choose (A + t - ((l + 1 : ℕ) : ℝ)) (b - (l + 1)) * Ring.choose A (l + 1) := by
        simp [G, show l + 1 ≤ b from hlt]
      rw [hGl, hGsucc, show a + b - (l + 1) = a + b - 1 - l by omega,
        show b - l = (b - 1 - l) + 1 by omega, show b - (l + 1) = b - 1 - l by omega]
      let k : ℕ := b - 1 - l
      have hk_cast : ((k + 1 : ℕ) : ℝ) = (b : ℝ) - (l : ℝ) := by
        rw [show k + 1 = b - l by omega, Nat.cast_sub hlb]
      have hl1_fac : (((l + 1).factorial : ℕ) : ℝ) =
          (((l.factorial : ℕ) : ℝ) * ((l + 1 : ℕ) : ℝ)) := by
        rw [Nat.factorial_succ, Nat.cast_mul, mul_comm]
      have hA_succ := mul_ringChoose_succ A l
      have hshift : A + t - (l : ℝ) = (A + t - 1 - (l : ℝ)) + 1 := by ring
      rw [show A + t - ((l + 1 : ℕ) : ℝ) = A + t - 1 - (l : ℝ) by
        rw [Nat.cast_add, Nat.cast_one]; ring]
      have hpascal : Ring.choose (A + t - (l : ℝ)) (k + 1) =
          Ring.choose (A + t - 1 - (l : ℝ)) k + Ring.choose (A + t - 1 - (l : ℝ)) (k + 1) := by
        rw [hshift, Ring.choose_succ_succ]
      have habsorb : ((k + 1 : ℕ) : ℝ) * Ring.choose (A + t - (l : ℝ)) (k + 1) =
          (A + t - (l : ℝ)) * Ring.choose (A + t - 1 - (l : ℝ)) k := by
        have h := ringChoose_succ_left_mul (A + t - 1 - (l : ℝ)) k
        rwa [← hshift] at h
      have hkey : (a : ℝ) * Ring.choose (A + t - (l : ℝ)) (k + 1) +
            t * Ring.choose (A + t - 1 - (l : ℝ)) k =
          ((a : ℝ) + ((k + 1 : ℕ) : ℝ)) * Ring.choose (A + t - (l : ℝ)) (k + 1) -
            (A - (l : ℝ)) * Ring.choose (A + t - 1 - (l : ℝ)) k := by linarith [habsorb]
      have hterm2 : (((a + b - 1 - l).factorial : ℕ) : ℝ) * (((l.factorial : ℕ) : ℝ) *
            ((l + 1 : ℕ) : ℝ)) * Ring.choose (A + t - 1 - (l : ℝ)) k * Ring.choose A (l + 1) =
          (((a + b - 1 - l).factorial : ℕ) : ℝ) * ((l.factorial : ℕ) : ℝ) *
            ((A - (l : ℝ)) * Ring.choose (A + t - 1 - (l : ℝ)) k) * Ring.choose A l := by
        calc
          (((a + b - 1 - l).factorial : ℕ) : ℝ) * (((l.factorial : ℕ) : ℝ) *
              ((l + 1 : ℕ) : ℝ)) * Ring.choose (A + t - 1 - (l : ℝ)) k * Ring.choose A (l + 1)
              = (((a + b - 1 - l).factorial : ℕ) : ℝ) * ((l.factorial : ℕ) : ℝ) *
                  Ring.choose (A + t - 1 - (l : ℝ)) k *
                  (((l + 1 : ℕ) : ℝ) * Ring.choose A (l + 1)) := by ring
          _ = (((a + b - 1 - l).factorial : ℕ) : ℝ) * ((l.factorial : ℕ) : ℝ) *
                ((A - (l : ℝ)) * Ring.choose (A + t - 1 - (l : ℝ)) k) * Ring.choose A l := by
                rw [hA_succ]; ring
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, hfac_ab, hcast_abl, hl1_fac, hterm2,
        show (a : ℝ) + (b : ℝ) - (l : ℝ) = (a : ℝ) + ((k + 1 : ℕ) : ℝ) by rw [hk_cast]; ring]
      calc
        (((a + b - 1 - l).factorial : ℕ) : ℝ) * ((l.factorial : ℕ) : ℝ) *
            ((t + (a : ℝ)) * Ring.choose (A + t - (l : ℝ)) (k + 1) -
              t * Ring.choose (A + t - 1 - (l : ℝ)) (k + 1)) * Ring.choose A l
            = (((a + b - 1 - l).factorial : ℕ) : ℝ) * ((l.factorial : ℕ) : ℝ) *
                ((a : ℝ) * Ring.choose (A + t - (l : ℝ)) (k + 1) +
                  t * Ring.choose (A + t - 1 - (l : ℝ)) k) * Ring.choose A l := by
              rw [hpascal]; ring
        _ = _ := by rw [hkey]; ring
  rw [Finset.sum_congr rfl hstep, Finset.sum_range_sub' G (b + 1), hG0, hGb1, sub_zero]

/-- Universal Chu–Vandermonde / hockey-stick binomial identity transforming weighted lattice-sum
evaluations into the factored polynomial form of `varphiPoly` and `psiPoly`. -/
theorem sum_choose_mul_ringChoose_eq {a : ℕ} (ha : 1 ≤ a) (b t : ℕ) (A : ℝ) :
    ∑ m ∈ Finset.range (t + 1),
        ((Nat.choose (m + a - 1) (a - 1) : ℕ) : ℝ) * Ring.choose (A + (m : ℝ)) b =
      ((a : ℝ) / ((a + b).factorial : ℝ)) * Ring.choose ((t : ℝ) + (a : ℝ)) a *
        ∑ l ∈ Finset.range (b + 1),
          (((a + b - 1 - l).factorial * l.factorial : ℕ) : ℝ) *
            Ring.choose (A + (t : ℝ) - (l : ℝ)) (b - l) * Ring.choose A l := by
  have hab_ne : (((a + b).factorial : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (a + b))
  induction t with
  | zero =>
    rw [Finset.range_one, Finset.sum_singleton]
    have h0a : Nat.choose (0 + a - 1) (a - 1) = 1 := by rw [zero_add, Nat.choose_self]
    have hrc_a : Ring.choose ((0 : ℝ) + (a : ℝ)) a = 1 := by
      rw [zero_add, Ring.choose_natCast, Nat.choose_self, Nat.cast_one]
    have htel0 := sum_telescoping_ringChoose ha b 0 A
    simp only [zero_add, zero_mul, sub_zero, add_zero] at htel0
    have hsum0 : (a : ℝ) * ∑ l ∈ Finset.range (b + 1),
          (((a + b - 1 - l).factorial * l.factorial : ℕ) : ℝ) *
            Ring.choose (A - (l : ℝ)) (b - l) * Ring.choose A l =
        (((a + b).factorial : ℕ) : ℝ) * Ring.choose A b := by
      rw [Finset.mul_sum]
      exact (Finset.sum_congr rfl fun _ _ ↦ by ring).trans htel0
    rw [h0a, Nat.cast_one, one_mul, Nat.cast_zero, add_zero, hrc_a, mul_one,
      div_mul_eq_mul_div, hsum0, mul_div_cancel_left₀ _ hab_ne]
  | succ t ih =>
    rw [Finset.sum_range_succ, ih]
    let S : ℕ → ℝ := fun u ↦ ∑ l ∈ Finset.range (b + 1),
      (((a + b - 1 - l).factorial * l.factorial : ℕ) : ℝ) *
        Ring.choose (A + (u : ℝ) - (l : ℝ)) (b - l) * Ring.choose A l
    change (a : ℝ) / (((a + b).factorial : ℕ) : ℝ) * Ring.choose ((t : ℝ) + (a : ℝ)) a * S t +
        ((Nat.choose (t + 1 + a - 1) (a - 1) : ℕ) : ℝ) * Ring.choose (A + ((t + 1 : ℕ) : ℝ)) b =
      (a : ℝ) / (((a + b).factorial : ℕ) : ℝ) * Ring.choose (((t + 1 : ℕ) : ℝ) + (a : ℝ)) a *
        S (t + 1)
    rw [← Nat.cast_add, Ring.choose_natCast, ← Nat.cast_add, Ring.choose_natCast,
      show t + 1 + a - 1 = t + a by omega]
    have hch1 : (a : ℝ) * ((Nat.choose (t + a) a : ℕ) : ℝ) =
        ((t + 1 : ℕ) : ℝ) * ((Nat.choose (t + a) (a - 1) : ℕ) : ℝ) := by
      have hn := Nat.choose_succ_right_eq (t + a) (a - 1)
      rw [Nat.sub_add_cancel ha, show t + a - (a - 1) = t + 1 by omega] at hn
      have hnR : ((Nat.choose (t + a) a * a : ℕ) : ℝ) =
          ((Nat.choose (t + a) (a - 1) * (t + 1) : ℕ) : ℝ) := by exact_mod_cast hn
      simpa [Nat.cast_mul, mul_comm] using hnR
    have hch2 : (a : ℝ) * ((Nat.choose (t + 1 + a) a : ℕ) : ℝ) =
        ((t + 1 + a : ℕ) : ℝ) * ((Nat.choose (t + a) (a - 1) : ℕ) : ℝ) := by
      have hn := Nat.add_one_mul_choose_eq (t + a) (a - 1)
      rw [Nat.sub_add_cancel ha, show t + a + 1 = t + 1 + a by omega] at hn
      have hnR : (((t + 1 + a) * Nat.choose (t + a) (a - 1) : ℕ) : ℝ) =
          ((Nat.choose (t + 1 + a) a * a : ℕ) : ℝ) := by exact_mod_cast hn
      simpa [Nat.cast_mul, mul_comm] using hnR.symm
    have hdiff : (((t + 1 + a : ℕ) : ℝ) * S (t + 1) - ((t + 1 : ℕ) : ℝ) * S t) =
        (((a + b).factorial : ℕ) : ℝ) * Ring.choose (A + ((t + 1 : ℕ) : ℝ)) b := by
      rw [← sum_telescoping_ringChoose ha b ((t + 1 : ℕ) : ℝ) A]
      dsimp only [S]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [show A + ((t + 1 : ℕ) : ℝ) - 1 - (l : ℝ) = A + (t : ℝ) - (l : ℝ) by
        rw [Nat.cast_add, Nat.cast_one]; ring, Nat.cast_add ((t + 1 : ℕ))]
      ring
    have h1 : (a : ℝ) / (((a + b).factorial : ℕ) : ℝ) * ((Nat.choose (t + a) a : ℕ) : ℝ) =
        (((Nat.choose (t + a) (a - 1) : ℕ) : ℝ) / (((a + b).factorial : ℕ) : ℝ)) *
          ((t + 1 : ℕ) : ℝ) := by rw [div_mul_eq_mul_div, hch1]; ring
    have h2 : (a : ℝ) / (((a + b).factorial : ℕ) : ℝ) * ((Nat.choose (t + 1 + a) a : ℕ) : ℝ) =
        (((Nat.choose (t + a) (a - 1) : ℕ) : ℝ) / (((a + b).factorial : ℕ) : ℝ)) *
          ((t + 1 + a : ℕ) : ℝ) := by rw [div_mul_eq_mul_div, hch2]; ring
    rw [h1, h2]
    calc
      (((Nat.choose (t + a) (a - 1) : ℕ) : ℝ) / (((a + b).factorial : ℕ) : ℝ)) *
          ((t + 1 : ℕ) : ℝ) * S t +
        ((Nat.choose (t + a) (a - 1) : ℕ) : ℝ) * Ring.choose (A + ((t + 1 : ℕ) : ℝ)) b
          = (((Nat.choose (t + a) (a - 1) : ℕ) : ℝ) / (((a + b).factorial : ℕ) : ℝ)) *
              (((t + 1 : ℕ) : ℝ) * S t +
                (((a + b).factorial : ℕ) : ℝ) * Ring.choose (A + ((t + 1 : ℕ) : ℝ)) b) := by
            field_simp [hab_ne]
      _ = (((Nat.choose (t + a) (a - 1) : ℕ) : ℝ) / (((a + b).factorial : ℕ) : ℝ)) *
            ((t + 1 + a : ℕ) : ℝ) * S (t + 1) := by
            rw [← hdiff]; ring

private lemma sum_lattice_eq_factored {r s n : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s) (hsn : s < n)
    (t u : ℕ) (b₁R : ℕ → ℕ → ℝ)
    (hb₁R : ∀ i l : ℕ, (s : ℝ) - 1 - (i : ℝ) + ((s : ℝ) - (r : ℝ) - (i : ℝ)) * (t : ℝ) +
        (u : ℝ) - (l : ℝ) = b₁R i l + ((s : ℝ) - (r : ℝ) - (i : ℝ) + 1) * (t : ℝ)) :
    ∑ m ∈ Finset.range (u + 1),
        ((Nat.choose (m + n - s - 1) (n - s - 1) : ℕ) : ℝ) *
          ∑ i ∈ Finset.range (s - r + 1),
            (-1 : ℝ) ^ i * ((Nat.choose s i : ℕ) : ℝ) *
              Ring.choose ((t * (s - r) + m - i * (t + 1) + s - 1 : ℤ) : ℝ) (s - 1) =
      ((n - s : ℝ) / ((n - 1).factorial : ℝ)) *
        Ring.choose ((u : ℝ) + ((n - s : ℕ) : ℝ)) (n - s) *
        ∑ i ∈ Finset.range (s - r + 1),
          (-1 : ℝ) ^ i * ((Nat.choose s i : ℕ) : ℝ) *
            ∑ l ∈ Finset.range s,
              (((n - 2 - l).factorial * l.factorial : ℕ) : ℝ) *
                Ring.choose (b₁R i l + ((s : ℝ) - (r : ℝ) - (i : ℝ) + 1) * (t : ℝ))
                  (s - 1 - l) *
                Ring.choose ((s : ℝ) - 1 - (i : ℝ) +
                  ((s : ℝ) - (r : ℝ) - (i : ℝ)) * (t : ℝ)) l := by
  have hs : 1 ≤ s := hr.trans hrs
  have ha : 1 ≤ n - s := Nat.sub_pos_of_lt hsn
  trans ∑ i ∈ Finset.range (s - r + 1),
      (-1 : ℝ) ^ i * ((Nat.choose s i : ℕ) : ℝ) *
        ∑ m ∈ Finset.range (u + 1),
          ((Nat.choose (m + (n - s) - 1) (n - s - 1) : ℕ) : ℝ) *
            Ring.choose
              (((s : ℝ) - 1 - (i : ℝ) + ((s : ℝ) - (r : ℝ) - (i : ℝ)) * (t : ℝ)) + (m : ℝ))
              (s - 1)
  · trans ∑ m ∈ Finset.range (u + 1), ∑ i ∈ Finset.range (s - r + 1),
        (-1 : ℝ) ^ i * ((Nat.choose s i : ℕ) : ℝ) *
          (((Nat.choose (m + (n - s) - 1) (n - s - 1) : ℕ) : ℝ) *
            Ring.choose
              (((s : ℝ) - 1 - (i : ℝ) + ((s : ℝ) - (r : ℝ) - (i : ℝ)) * (t : ℝ)) + (m : ℝ))
              (s - 1))
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show m + n - s - 1 = m + (n - s) - 1 by omega,
        show ((t * (s - r) + m - i * (t + 1) + s - 1 : ℤ) : ℝ) =
          ((s : ℝ) - 1 - (i : ℝ) + ((s : ℝ) - (r : ℝ) - (i : ℝ)) * (t : ℝ)) + (m : ℝ) by
            push_cast; ring]
      ring
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sum_choose_mul_ringChoose_eq ha (s - 1) u
      ((s : ℝ) - 1 - (i : ℝ) + ((s : ℝ) - (r : ℝ) - (i : ℝ)) * (t : ℝ)),
      show n - s + (s - 1) = n - 1 by omega, Nat.sub_add_cancel hs, Nat.cast_sub hsn.le]
    have hsum_eq :
        (∑ l ∈ Finset.range s,
          (((n - 1 - 1 - l).factorial * l.factorial : ℕ) : ℝ) *
            Ring.choose
              ((s : ℝ) - 1 - (i : ℝ) + ((s : ℝ) - (r : ℝ) - (i : ℝ)) * (t : ℝ) +
                (u : ℝ) - (l : ℝ)) (s - 1 - l) *
            Ring.choose ((s : ℝ) - 1 - (i : ℝ) + ((s : ℝ) - (r : ℝ) - (i : ℝ)) * (t : ℝ)) l) =
        ∑ l ∈ Finset.range s,
          (((n - 2 - l).factorial * l.factorial : ℕ) : ℝ) *
            Ring.choose (b₁R i l + ((s : ℝ) - (r : ℝ) - (i : ℝ) + 1) * (t : ℝ)) (s - 1 - l) *
            Ring.choose ((s : ℝ) - 1 - (i : ℝ) + ((s : ℝ) - (r : ℝ) - (i : ℝ)) * (t : ℝ)) l := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [show n - 1 - 1 - l = n - 2 - l by omega, hb₁R i l]
    rw [hsum_eq]
    ring

/-- Evaluation identity equating the panhandle lattice-sum formula at `t : ℕ` to the factored
expression involving `(varphiPoly r s n).eval (t : ℝ)`. -/
theorem sum_panhandle_eq_eval_varphiPoly {r s n : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s) (hsn : s < n)
    (t : ℕ) :
    ∑ m ∈ Finset.range (t + 1),
        ((Nat.choose (m + n - s - 1) (n - s - 1) : ℕ) : ℝ) *
          ∑ i ∈ Finset.range (s - r + 1),
            (-1 : ℝ) ^ i * ((Nat.choose s i : ℕ) : ℝ) *
              Ring.choose ((t * (s - r) + m - i * (t + 1) + s - 1 : ℤ) : ℝ) (s - 1) =
      ((n - s : ℝ) / ((n - 1).factorial : ℝ)) *
        Ring.choose ((t : ℝ) + ((n - s : ℕ) : ℝ)) (n - s) *
        (varphiPoly r s n).eval (t : ℝ) := by
  rw [eval_varphiPoly]
  exact sum_lattice_eq_factored hr hrs hsn t t
    (fun i l ↦ (s : ℝ) - 1 - (l : ℝ) - (i : ℝ)) (fun _ _ ↦ by ring)

/-- Evaluation identity equating the stressed-hyperplane excess lattice-sum at `t : ℕ` to the
factored expression involving `(psiPoly r s n).eval (t : ℝ)`. -/
theorem sum_excess_eq_eval_psiPoly {r s n : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s) (hsn : s < n)
    (t : ℕ) :
    ∑ m ∈ Finset.range t,
        ((Nat.choose (m + n - s - 1) (n - s - 1) : ℕ) : ℝ) *
          ∑ i ∈ Finset.range (s - r + 1),
            (-1 : ℝ) ^ i * ((Nat.choose s i : ℕ) : ℝ) *
              Ring.choose ((t * (s - r) + m - i * (t + 1) + s - 1 : ℤ) : ℝ) (s - 1) =
      ((n - s : ℝ) / ((n - 1).factorial : ℝ)) *
        Ring.choose ((t : ℝ) - 1 + ((n - s : ℕ) : ℝ)) (n - s) *
        (psiPoly r s n).eval (t : ℝ) := by
  cases t with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty]
    have ha : 1 ≤ n - s := Nat.sub_pos_of_lt hsn
    have harg0 : ((0 : ℕ) : ℝ) - 1 + ((n - s : ℕ) : ℝ) = ((n - s - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_zero, Nat.cast_sub ha, Nat.cast_one]; ring
    rw [harg0, Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero,
      mul_zero, zero_mul]
  | succ u =>
    have hu_cast : (((u + 1 : ℕ) : ℝ) - 1) = (u : ℝ) := by rw [Nat.cast_add, Nat.cast_one]; ring
    rw [hu_cast, eval_psiPoly]
    exact sum_lattice_eq_factored hr hrs hsn (u + 1) u
      (fun i l ↦ (s : ℝ) - 2 - (l : ℝ) - (i : ℝ))
      (fun _ _ ↦ by rw [Nat.cast_add, Nat.cast_one]; ring)

end Papers.arxiv_2311_01640

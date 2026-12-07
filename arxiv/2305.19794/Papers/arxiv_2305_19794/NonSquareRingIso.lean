module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daizhan Cheng, "From DK-STP to Non-square
   General Linear Algebras and General Linear Groups", arXiv:2305.19794 (v2),
   https://arxiv.org/abs/2305.19794. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Opposite
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2305_19794.NonSquareRingDefs

/-!
# Automorphisms, Anti-Isomorphisms, and Transpose Non-Isomorphism of DK-STP Rings

Formalizes Section 4.5 of Daizhan Cheng, *From DK-STP to Non-square General Linear Algebras and
General Linear Groups*, `arXiv:2305.19794v2` (`DKSTP-2.tex`,
lines 1016–1122), under standard Lean axioms.

## Main declarations

* `conj_weightedBridgeLeft`, `conj_bridgeLeft`, `conj_weightedBridgeRight`,
  `conj_bridgeRight` (and orthogonal counterparts): Kronecker bridge conjugation identities.
* `leftUnitaryAutMul`, `weightedLeftUnitaryAutMul`, `rightUnitaryAutMul`,
  `weightedRightUnitaryAutMul`, `leftUnitaryAut`, `weightedLeftUnitaryAut`, `rightUnitaryAut`,
  `weightedRightUnitaryAut`, `leftOrthogonalAut`, `leftOrthogonalAutGcd`,
  `weightedLeftOrthogonalAut`, `rightOrthogonalAut`, `rightOrthogonalAutGcd`,
  `weightedRightOrthogonalAut`, `leftUnitaryAutGcd`, `leftOrthogonalAut_square_apply`,
  `equivSquareMatrix_leftOrthogonalAut`: Kronecker unitary and orthogonal ring automorphisms.
* `transposeAntiEquiv`, `rightTransposeAntiEquiv`, `weightedTransposeAntiEquiv`,
  `weightedRightTransposeAntiEquiv`, `conjTransposeAntiEquiv`, `rightConjTransposeAntiEquiv`,
  `weightedConjTransposeAntiEquiv`, `weightedRightConjTransposeAntiEquiv`: transpose and
  conjugate-transpose ring anti-isomorphisms into the multiplicative opposite.
* `exists_transpose_dkStp_ne`, `exists_conjTranspose_dkStp_ne`, `exists_transpose_dkStp_ne_square`,
  `exists_transpose_rightDkStp_ne`, `exists_transpose_weightedDkStp_ne`,
  `exists_transpose_weightedRightDkStp_ne`, `isEmpty_ringEquiv_transpose`,
  `isEmpty_ringEquiv_transpose_real`, `isEmpty_ringEquiv_transpose_complex`,
  `isEmpty_weightedRingEquiv_transpose`, `isEmpty_rightRingEquiv_transpose_one`: erratum
  counterexamples and non-isomorphism theorems refuting `\label{p4.11}` and `\label{r4.12}`.

## Formalization Notes

* In `DKSTP-2.tex` lines 1105–1121 (`\label{p4.11}`, eqs.
  `(4.8)`–`(4.9)`, and `\label{r4.12}`), transpose `A ↦ A^T` over `ℝ` and conjugate transpose
  `A ↦ A^H` over `ℂ` are claimed to be ring isomorphisms `R(m×n, F) ≅ R(n×m, F)` (and likewise
  for the right and weighted variants). Because `(A ⋉ B)^T = B^T ⋉ A^T`, these maps are ring
  anti-isomorphisms into the opposite ring rather than homomorphisms (even when `m = n = 2`,
  `exists_transpose_dkStp_ne_square`), and for `1 ≤ m`, `1 ≤ n`, `m ≠ n` over any
  characteristic-zero field `F` (`isEmpty_ringEquiv_transpose`) no ring isomorphism
  `R(m×n, F) ≃+* R(n×m, F)` exists at all. Moreover, for weighted conjugate transpose over `ℂ`,
  anti-multiplicativity requires star-invariant weights (`∀ k i, star (w.vec k i) = w.vec k i`).
-/

public section

namespace Papers.arxiv_2305_19794

open Matrix
open PaperLib.Matrix

/-! ### 1. Bridge scaling and unitary conjugation identities -/

section BridgeConjugation

private lemma val_finProdFinEquiv {m n : ℕ} (a : Fin m) (b : Fin n) :
    (finProdFinEquiv (a, b) : ℕ) = a.1 * n + b.1 := by simp [finProdFinEquiv]; ring

private lemma weightedBridgeLeft_scale {R : Type*} [Semiring R] (w : WeightFamily R)
    (s n p : ℕ) :
    weightedBridgeLeft w (s * n) (s * p) =
      kroneckerReindex (1 : Matrix (Fin s) (Fin s) R) (weightedBridgeLeft w n p) := by
  by_cases hs0 : s = 0
  · subst hs0; ext i; exact Fin.elim0 (Fin.cast (zero_mul n) i)
  have hs : 0 < s := Nat.pos_of_ne_zero hs0
  have hlcm : Nat.lcm (s * n) (s * p) = s * Nat.lcm n p := Nat.lcm_mul_left s n p
  have ha : Nat.lcm (s * n) (s * p) / (s * n) = Nat.lcm n p / n := by
    rw [hlcm, Nat.mul_div_mul_left _ _ hs]
  have hb : Nat.lcm (s * n) (s * p) / (s * p) = Nat.lcm n p / p := by
    rw [hlcm, Nat.mul_div_mul_left _ _ hs]
  have hdim : s * n * (Nat.lcm (s * n) (s * p) / (s * n)) = s * (n * (Nat.lcm n p / n)) := by
    rw [ha, mul_assoc]
  ext i j
  obtain ⟨⟨u₁, i₁⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨u₂, j₁⟩, rfl⟩ := finProdFinEquiv.surjective j
  rw [kroneckerReindex_apply_finProdFinEquiv, Matrix.one_apply, weightedBridgeLeft_apply,
    ← (finCongr hdim.symm).sum_comp, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  have hterm : ∀ (u : Fin s) (r : Fin (n * (Nat.lcm n p / n))),
      (if (finCongr hdim.symm (finProdFinEquiv (u, r))).divNat = finProdFinEquiv (u₁, i₁) then
        w.vec (Nat.lcm (s * n) (s * p) / (s * n))
          (finCongr hdim.symm (finProdFinEquiv (u, r))).modNat else 0) *
      (if (Fin.cast (lcm_mul_div_eq (s * n) (s * p))
          (finCongr hdim.symm (finProdFinEquiv (u, r)))).divNat = finProdFinEquiv (u₂, j₁) then
        w.vec (Nat.lcm (s * n) (s * p) / (s * p))
          (Fin.cast (lcm_mul_div_eq (s * n) (s * p))
            (finCongr hdim.symm (finProdFinEquiv (u, r)))).modNat else 0) =
      (if u = u₁ ∧ r.divNat = i₁ then w.vec (Nat.lcm n p / n) r.modNat else 0) *
      (if u = u₂ ∧ (Fin.cast (lcm_mul_div_eq n p) r).divNat = j₁ then
        w.vec (Nat.lcm n p / p) (Fin.cast (lcm_mul_div_eq n p) r).modNat else 0) := by
    intro u r
    have hr := r.isLt; have hlt : r.1 < p * (Nat.lcm n p / p) := (lcm_mul_div_eq n p) ▸ hr
    have hpa : 0 < Nat.lcm n p / n := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hr
    have hpb : 0 < Nat.lcm n p / p := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hlt
    have hv : (finProdFinEquiv (u, r) : ℕ) = u.1 * (n * (Nat.lcm n p / n)) + r.1 :=
      val_finProdFinEquiv u r
    have hv' : (finProdFinEquiv (u, r) : ℕ) = u.1 * (p * (Nat.lcm n p / p)) + r.1 :=
      hv.trans (congrArg (fun t ↦ u.1 * t + r.1) (lcm_mul_div_eq n p))
    have hd1 : (finCongr hdim.symm (finProdFinEquiv (u, r))).divNat =
        finProdFinEquiv (u, r.divNat) := by
      ext; simp only [Fin.divNat, finCongr_apply, Fin.val_cast, ha, hv, val_finProdFinEquiv]
      rw [show u.1 * (n * (Nat.lcm n p / n)) + r.1 = r.1 + Nat.lcm n p / n * (u.1 * n) by ring,
        Nat.add_mul_div_left _ _ hpa]; ring
    have hd2 : (Fin.cast (lcm_mul_div_eq (s * n) (s * p))
        (finCongr hdim.symm (finProdFinEquiv (u, r)))).divNat =
        finProdFinEquiv (u, (Fin.cast (lcm_mul_div_eq n p) r).divNat) := by
      ext; simp only [Fin.divNat, finCongr_apply, Fin.val_cast, hb, hv', val_finProdFinEquiv]
      rw [show u.1 * (p * (Nat.lcm n p / p)) + r.1 = r.1 + Nat.lcm n p / p * (u.1 * p) by ring,
        Nat.add_mul_div_left _ _ hpb]; ring
    have hm1 : Fin.cast ha (finCongr hdim.symm (finProdFinEquiv (u, r))).modNat = r.modNat := by
      ext; simp only [Fin.modNat, finCongr_apply, Fin.val_cast, ha, hv]
      rw [show u.1 * (n * (Nat.lcm n p / n)) + r.1 = r.1 + Nat.lcm n p / n * (u.1 * n) by ring,
        Nat.add_mul_mod_self_left]
    have hm2 : Fin.cast hb (Fin.cast (lcm_mul_div_eq (s * n) (s * p))
        (finCongr hdim.symm (finProdFinEquiv (u, r)))).modNat =
        (Fin.cast (lcm_mul_div_eq n p) r).modNat := by
      ext; simp only [Fin.modNat, finCongr_apply, Fin.val_cast, hb, hv']
      rw [show u.1 * (p * (Nat.lcm n p / p)) + r.1 = r.1 + Nat.lcm n p / p * (u.1 * p) by ring,
        Nat.add_mul_mod_self_left]
    rw [hd1, hd2, ← hm1, ← hm2, w.vec_cast ha, w.vec_cast hb]
    simp only [Equiv.apply_eq_iff_eq, Prod.mk.injEq]
  simp_rw [hterm]; by_cases hu : u₁ = u₂
  · subst hu; rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, one_mul, weightedBridgeLeft_apply]
    rw [Finset.sum_eq_single u₁]
    · simp
    · intro u _ hu'; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hu']
    · intro h; exact (h (Finset.mem_univ _)).elim
  · rw [ite_eq_right_iff.mpr fun h ↦ (hu h).elim, zero_mul]
    refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun r _ ↦ ?_
    by_cases h1 : u = u₁
    · subst h1; simp [hu]
    · simp [h1]

private lemma weightedBridgeRight_scale {R : Type*} [Semiring R] (w : WeightFamily R)
    (s n p : ℕ) :
    weightedBridgeRight w (n * s) (p * s) =
      kroneckerReindex (weightedBridgeRight w n p) (1 : Matrix (Fin s) (Fin s) R) := by
  by_cases hs0 : s = 0
  · subst hs0; ext i; exact Fin.elim0 (Fin.cast (mul_zero n) i)
  have hs : 0 < s := Nat.pos_of_ne_zero hs0
  have hlcm : Nat.lcm (n * s) (p * s) = Nat.lcm n p * s := Nat.lcm_mul_right n s p
  have ha : Nat.lcm (n * s) (p * s) / (n * s) = Nat.lcm n p / n := by
    rw [hlcm, Nat.mul_div_mul_right _ _ hs]
  have hb : Nat.lcm (n * s) (p * s) / (p * s) = Nat.lcm n p / p := by
    rw [hlcm, Nat.mul_div_mul_right _ _ hs]
  have hdim : Nat.lcm (n * s) (p * s) / (n * s) * (n * s) = Nat.lcm n p / n * n * s := by
    rw [ha, mul_assoc]
  ext i j
  obtain ⟨⟨i₁, u₁⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨j₁, u₂⟩, rfl⟩ := finProdFinEquiv.surjective j
  rw [kroneckerReindex_apply_finProdFinEquiv, Matrix.one_apply, weightedBridgeRight_apply,
    ← (finCongr hdim.symm).sum_comp, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  have hterm : ∀ (r : Fin (Nat.lcm n p / n * n)) (u : Fin s),
      (if (finCongr hdim.symm (finProdFinEquiv (r, u))).modNat = finProdFinEquiv (i₁, u₁) then
        w.vec (Nat.lcm (n * s) (p * s) / (n * s))
          (finCongr hdim.symm (finProdFinEquiv (r, u))).divNat else 0) *
      (if (Fin.cast (lcm_div_mul_eq (n * s) (p * s))
          (finCongr hdim.symm (finProdFinEquiv (r, u)))).modNat = finProdFinEquiv (j₁, u₂) then
        w.vec (Nat.lcm (n * s) (p * s) / (p * s))
          (Fin.cast (lcm_div_mul_eq (n * s) (p * s))
            (finCongr hdim.symm (finProdFinEquiv (r, u)))).divNat else 0) =
      (if r.modNat = i₁ ∧ u = u₁ then w.vec (Nat.lcm n p / n) r.divNat else 0) *
      (if (Fin.cast (lcm_div_mul_eq n p) r).modNat = j₁ ∧ u = u₂ then
        w.vec (Nat.lcm n p / p) (Fin.cast (lcm_div_mul_eq n p) r).divNat else 0) := by
    intro r u
    have hr := r.isLt; have hlt : r.1 < Nat.lcm n p / p * p := (lcm_div_mul_eq n p) ▸ hr
    have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hr
    have hp : 0 < p := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hlt
    have hv : (finProdFinEquiv (r, u) : ℕ) = r.1 * s + u.1 := val_finProdFinEquiv r u
    have hm1 : (finCongr hdim.symm (finProdFinEquiv (r, u))).modNat =
        finProdFinEquiv (r.modNat, u) := by
      ext; simp only [Fin.modNat, finCongr_apply, Fin.val_cast, hv, val_finProdFinEquiv]
      rw [show r.1 * s + u.1 = (r.1 % n * s + u.1) + n * s * (r.1 / n) by
        calc r.1 * s + u.1 = (n * (r.1 / n) + r.1 % n) * s + u.1 := by rw [Nat.div_add_mod]
          _ = _ := by ring,
        Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by have := Nat.mod_lt r.1 hn; nlinarith [u.isLt])]
    have hm2 : (Fin.cast (lcm_div_mul_eq (n * s) (p * s))
        (finCongr hdim.symm (finProdFinEquiv (r, u)))).modNat =
        finProdFinEquiv ((Fin.cast (lcm_div_mul_eq n p) r).modNat, u) := by
      ext; simp only [Fin.modNat, finCongr_apply, Fin.val_cast, hv, val_finProdFinEquiv]
      rw [show r.1 * s + u.1 = (r.1 % p * s + u.1) + p * s * (r.1 / p) by
        calc r.1 * s + u.1 = (p * (r.1 / p) + r.1 % p) * s + u.1 := by rw [Nat.div_add_mod]
          _ = _ := by ring,
        Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by have := Nat.mod_lt r.1 hp; nlinarith [u.isLt])]
    have hd1 : Fin.cast ha (finCongr hdim.symm (finProdFinEquiv (r, u))).divNat = r.divNat := by
      ext; simp only [Fin.divNat, finCongr_apply, Fin.val_cast, hv]
      rw [mul_comm n s, ← Nat.div_div_eq_div_mul, Nat.add_comm,
        Nat.add_mul_div_right _ _ hs, Nat.div_eq_of_lt u.isLt, zero_add]
    have hd2 : Fin.cast hb (Fin.cast (lcm_div_mul_eq (n * s) (p * s))
        (finCongr hdim.symm (finProdFinEquiv (r, u)))).divNat =
        (Fin.cast (lcm_div_mul_eq n p) r).divNat := by
      ext; simp only [Fin.divNat, finCongr_apply, Fin.val_cast, hv]
      rw [mul_comm p s, ← Nat.div_div_eq_div_mul, Nat.add_comm,
        Nat.add_mul_div_right _ _ hs, Nat.div_eq_of_lt u.isLt, zero_add]
    rw [hm1, hm2, ← hd1, ← hd2, w.vec_cast ha, w.vec_cast hb]
    simp only [Equiv.apply_eq_iff_eq, Prod.mk.injEq]
  simp_rw [hterm]; by_cases hu : u₁ = u₂
  · subst hu; rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, mul_one, weightedBridgeRight_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [Finset.sum_eq_single u₁]
    · simp
    · intro u _ hu'; simp [hu']
    · intro h; exact (h (Finset.mem_univ _)).elim
  · rw [ite_eq_right_iff.mpr fun h ↦ (hu h).elim, mul_zero]
    refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun u _ ↦ ?_
    by_cases h1 : u = u₁
    · subst h1; simp [hu]
    · simp [h1]

section ConjugationIdentities
variable {R : Type*} [CommRing R] [StarRing R] (w : WeightFamily R)

/-- Unitary conjugation identity for the weighted left bridge matrix. -/
theorem conj_weightedBridgeLeft (s a b : ℕ) (U : Matrix.unitaryGroup (Fin s) R) :
    kroneckerReindex (U : Matrix (Fin s) (Fin s) R)ᴴ (1 : Matrix (Fin b) (Fin b) R) *
      weightedBridgeLeft w (s * b) (s * a) *
      kroneckerReindex (U : Matrix (Fin s) (Fin s) R) (1 : Matrix (Fin a) (Fin a) R) =
      weightedBridgeLeft w (s * b) (s * a) := by
  rw [weightedBridgeLeft_scale, ← kroneckerReindex_mul, Matrix.one_mul, ← kroneckerReindex_mul,
    Matrix.mul_one, Matrix.mul_one, ← star_eq_conjTranspose, U.2.1]

/-- Unitary conjugation identity for the unweighted left bridge matrix. -/
theorem conj_bridgeLeft (s a b : ℕ) (U : Matrix.unitaryGroup (Fin s) R) :
    kroneckerReindex (U : Matrix (Fin s) (Fin s) R)ᴴ (1 : Matrix (Fin b) (Fin b) R) *
      bridgeLeft (s * b) (s * a) R *
      kroneckerReindex (U : Matrix (Fin s) (Fin s) R) (1 : Matrix (Fin a) (Fin a) R) =
      bridgeLeft (s * b) (s * a) R := by
  rw [bridgeLeft_def]; exact conj_weightedBridgeLeft (onesWeightFamily R) s a b U

/-- Unitary conjugation identity for the weighted right bridge matrix. -/
theorem conj_weightedBridgeRight (s a b : ℕ) (U : Matrix.unitaryGroup (Fin s) R) :
    kroneckerReindex (1 : Matrix (Fin b) (Fin b) R) (U : Matrix (Fin s) (Fin s) R)ᴴ *
      weightedBridgeRight w (b * s) (a * s) *
      kroneckerReindex (1 : Matrix (Fin a) (Fin a) R) (U : Matrix (Fin s) (Fin s) R) =
      weightedBridgeRight w (b * s) (a * s) := by
  rw [weightedBridgeRight_scale, ← kroneckerReindex_mul, Matrix.one_mul, ← kroneckerReindex_mul,
    Matrix.mul_one, Matrix.mul_one, ← star_eq_conjTranspose, U.2.1]

/-- Unitary conjugation identity for the unweighted right bridge matrix. -/
theorem conj_bridgeRight (s a b : ℕ) (U : Matrix.unitaryGroup (Fin s) R) :
    kroneckerReindex (1 : Matrix (Fin b) (Fin b) R) (U : Matrix (Fin s) (Fin s) R)ᴴ *
      bridgeRight (b * s) (a * s) R *
      kroneckerReindex (1 : Matrix (Fin a) (Fin a) R) (U : Matrix (Fin s) (Fin s) R) =
      bridgeRight (b * s) (a * s) R := by
  rw [bridgeRight_def]; exact conj_weightedBridgeRight (onesWeightFamily R) s a b U

end ConjugationIdentities

section OrthogonalConjugation

/-- Real orthogonal conjugation identity for the weighted left bridge matrix. -/
theorem conj_weightedBridgeLeft_orthogonal (w : WeightFamily ℝ) (s a b : ℕ)
    (M : Matrix.orthogonalGroup (Fin s) ℝ) :
    kroneckerReindex (M : Matrix (Fin s) (Fin s) ℝ)ᵀ (1 : Matrix (Fin b) (Fin b) ℝ) *
      weightedBridgeLeft w (s * b) (s * a) *
      kroneckerReindex (M : Matrix (Fin s) (Fin s) ℝ) (1 : Matrix (Fin a) (Fin a) ℝ) =
      weightedBridgeLeft w (s * b) (s * a) := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using conj_weightedBridgeLeft w s a b M

/-- Real orthogonal conjugation identity for the unweighted left bridge matrix. -/
theorem conj_bridgeLeft_orthogonal (s a b : ℕ) (M : Matrix.orthogonalGroup (Fin s) ℝ) :
    kroneckerReindex (M : Matrix (Fin s) (Fin s) ℝ)ᵀ (1 : Matrix (Fin b) (Fin b) ℝ) *
      bridgeLeft (s * b) (s * a) ℝ *
      kroneckerReindex (M : Matrix (Fin s) (Fin s) ℝ) (1 : Matrix (Fin a) (Fin a) ℝ) =
      bridgeLeft (s * b) (s * a) ℝ := by
  rw [bridgeLeft_def]; exact conj_weightedBridgeLeft_orthogonal (onesWeightFamily ℝ) s a b M

/-- Real orthogonal conjugation identity for the weighted right bridge matrix. -/
theorem conj_weightedBridgeRight_orthogonal (w : WeightFamily ℝ) (s a b : ℕ)
    (M : Matrix.orthogonalGroup (Fin s) ℝ) :
    kroneckerReindex (1 : Matrix (Fin b) (Fin b) ℝ) (M : Matrix (Fin s) (Fin s) ℝ)ᵀ *
      weightedBridgeRight w (b * s) (a * s) *
      kroneckerReindex (1 : Matrix (Fin a) (Fin a) ℝ) (M : Matrix (Fin s) (Fin s) ℝ) =
      weightedBridgeRight w (b * s) (a * s) := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using conj_weightedBridgeRight w s a b M

/-- Real orthogonal conjugation identity for the unweighted right bridge matrix. -/
theorem conj_bridgeRight_orthogonal (s a b : ℕ) (M : Matrix.orthogonalGroup (Fin s) ℝ) :
    kroneckerReindex (1 : Matrix (Fin b) (Fin b) ℝ) (M : Matrix (Fin s) (Fin s) ℝ)ᵀ *
      bridgeRight (b * s) (a * s) ℝ *
      kroneckerReindex (1 : Matrix (Fin a) (Fin a) ℝ) (M : Matrix (Fin s) (Fin s) ℝ) =
      bridgeRight (b * s) (a * s) ℝ := by
  rw [bridgeRight_def]; exact conj_weightedBridgeRight_orthogonal (onesWeightFamily ℝ) s a b M

end OrthogonalConjugation

end BridgeConjugation

/-! ### 2. Kronecker unitary and orthogonal ring automorphisms -/

section UnitaryAutomorphisms

variable {R : Type*} [CommRing R] [StarRing R]

private def mkMatrixConjEquiv {S : Type*} [Add S] [Mul S] {m n : ℕ}
    (toM : S → Matrix (Fin m) (Fin n) R) (mk : Matrix (Fin m) (Fin n) R → S)
    (ext_fn : ∀ {A B : S}, toM A = toM B → A = B) (toM_mk : ∀ M, toM (mk M) = M)
    (toM_add : ∀ A B : S, toM (A + B) = toM A + toM B) (Ψ : Matrix (Fin n) (Fin m) R)
    (toM_mul : ∀ A B : S, toM (A * B) = toM A * Ψ * toM B)
    (L L' : Matrix (Fin m) (Fin m) R) (K K' : Matrix (Fin n) (Fin n) R)
    (hL₁ : L' * L = 1) (hL₂ : L * L' = 1) (hK₁ : K * K' = 1) (hK₂ : K' * K = 1)
    (hΨ : K' * Ψ * L = Ψ) : S ≃+* S where
  toFun A := mk (L * toM A * K')
  invFun A := mk (L' * toM A * K)
  left_inv A := ext_fn <| by
    simp only [toM_mk, Matrix.mul_assoc]; rw [hK₂, Matrix.mul_one, ← Matrix.mul_assoc, hL₁,
      Matrix.one_mul]
  right_inv A := ext_fn <| by
    simp only [toM_mk, Matrix.mul_assoc]; rw [hK₁, Matrix.mul_one, ← Matrix.mul_assoc, hL₂,
      Matrix.one_mul]
  map_add' A B := ext_fn <| by simp only [toM_add, toM_mk, Matrix.mul_add, Matrix.add_mul]
  map_mul' A B := ext_fn <| by
    simp only [toM_mul, toM_mk]
    calc L * (toM A * Ψ * toM B) * K'
        = L * toM A * (K' * Ψ * L) * toM B * K' := by rw [hΨ]; simp only [Matrix.mul_assoc]
      _ = (L * toM A * K') * Ψ * (L * toM B * K') := by simp only [Matrix.mul_assoc]

omit [StarRing R] in
private lemma kron_mul_left {s k : ℕ} {A B : Matrix (Fin s) (Fin s) R} (hAB : A * B = 1) :
    kroneckerReindex A (1 : Matrix (Fin k) (Fin k) R) * kroneckerReindex B 1 = 1 := by
  rw [← kroneckerReindex_mul, Matrix.mul_one, hAB, kroneckerReindex_one_one]

omit [StarRing R] in
private lemma kron_mul_right {s k : ℕ} {A B : Matrix (Fin s) (Fin s) R} (hAB : A * B = 1) :
    kroneckerReindex (1 : Matrix (Fin k) (Fin k) R) A * kroneckerReindex 1 B = 1 := by
  rw [← kroneckerReindex_mul, Matrix.mul_one, hAB, kroneckerReindex_one_one]

omit [StarRing R] in
private lemma reindex_kron_mul_left {m s : ℕ} (hm : s * (m / s) = m)
    {A B : Matrix (Fin s) (Fin s) R} (hAB : A * B = 1) :
    reindex (finCongr hm) (finCongr hm) (kroneckerReindex A (1 : Matrix (Fin (m / s)) _ R)) *
      reindex (finCongr hm) (finCongr hm) (kroneckerReindex B 1) = 1 := by
  generalize m / s = a at hm; subst hm; exact kron_mul_left hAB

omit [StarRing R] in
private lemma reindex_kron_mul_right {m s : ℕ} (hm : m / s * s = m)
    {A B : Matrix (Fin s) (Fin s) R} (hAB : A * B = 1) :
    reindex (finCongr hm) (finCongr hm) (kroneckerReindex (1 : Matrix (Fin (m / s)) _ R) A) *
      reindex (finCongr hm) (finCongr hm) (kroneckerReindex 1 B) = 1 := by
  generalize m / s = a at hm; subst hm; exact kron_mul_right hAB

private lemma unitary_left_inv {s : ℕ} (U : Matrix.unitaryGroup (Fin s) R) :
    (U : Matrix (Fin s) (Fin s) R)ᴴ * U.1 = 1 := by rw [← star_eq_conjTranspose, U.2.1]

private lemma unitary_right_inv {s : ℕ} (U : Matrix.unitaryGroup (Fin s) R) :
    (U : Matrix (Fin s) (Fin s) R) * U.1ᴴ = 1 := by rw [← star_eq_conjTranspose, U.2.2]

private def mkLeftUnitaryAutMul {S : Type*} [Add S] [Mul S] {s a b : ℕ}
    (toM : S → Matrix (Fin (s * a)) (Fin (s * b)) R)
    (mk : Matrix (Fin (s * a)) (Fin (s * b)) R → S)
    (ext_fn : ∀ {A B : S}, toM A = toM B → A = B) (toM_mk : ∀ M, toM (mk M) = M)
    (toM_add : ∀ A B : S, toM (A + B) = toM A + toM B) (Ψ : Matrix (Fin (s * b)) (Fin (s * a)) R)
    (toM_mul : ∀ A B : S, toM (A * B) = toM A * Ψ * toM B) (w : WeightFamily R)
    (hΨ : Ψ = weightedBridgeLeft w (s * b) (s * a))
    (U : Matrix.unitaryGroup (Fin s) R) : S ≃+* S :=
  mkMatrixConjEquiv toM mk ext_fn toM_mk toM_add Ψ toM_mul (kroneckerReindex U.1 1)
    (kroneckerReindex U.1ᴴ 1) (kroneckerReindex U.1 1) (kroneckerReindex U.1ᴴ 1)
    (kron_mul_left (unitary_left_inv U)) (kron_mul_left (unitary_right_inv U))
    (kron_mul_left (unitary_right_inv U)) (kron_mul_left (unitary_left_inv U))
    (by subst hΨ; exact conj_weightedBridgeLeft w s a b U)

private def mkRightUnitaryAutMul {S : Type*} [Add S] [Mul S] {s a b : ℕ}
    (toM : S → Matrix (Fin (a * s)) (Fin (b * s)) R)
    (mk : Matrix (Fin (a * s)) (Fin (b * s)) R → S)
    (ext_fn : ∀ {A B : S}, toM A = toM B → A = B) (toM_mk : ∀ M, toM (mk M) = M)
    (toM_add : ∀ A B : S, toM (A + B) = toM A + toM B) (Ψ : Matrix (Fin (b * s)) (Fin (a * s)) R)
    (toM_mul : ∀ A B : S, toM (A * B) = toM A * Ψ * toM B) (w : WeightFamily R)
    (hΨ : Ψ = weightedBridgeRight w (b * s) (a * s))
    (U : Matrix.unitaryGroup (Fin s) R) : S ≃+* S :=
  mkMatrixConjEquiv toM mk ext_fn toM_mk toM_add Ψ toM_mul (kroneckerReindex 1 U.1)
    (kroneckerReindex 1 U.1ᴴ) (kroneckerReindex 1 U.1) (kroneckerReindex 1 U.1ᴴ)
    (kron_mul_right (unitary_left_inv U)) (kron_mul_right (unitary_right_inv U))
    (kron_mul_right (unitary_right_inv U)) (kron_mul_right (unitary_left_inv U))
    (by subst hΨ; exact conj_weightedBridgeRight w s a b U)

private lemma reindex_conj_weightedBridgeLeft' (w : WeightFamily R) {m n s : ℕ}
    (hm : s * (m / s) = m) (hn : s * (n / s) = n) {Ψ : Matrix (Fin n) (Fin m) R}
    (hΨ : Ψ = weightedBridgeLeft w n m) (U : Matrix.unitaryGroup (Fin s) R) :
    reindex (finCongr hn) (finCongr hn)
        (kroneckerReindex (U : Matrix (Fin s) (Fin s) R)ᴴ (1 : Matrix (Fin (n / s)) _ R)) *
      Ψ * reindex (finCongr hm) (finCongr hm)
        (kroneckerReindex (U : Matrix (Fin s) (Fin s) R) (1 : Matrix (Fin (m / s)) _ R)) = Ψ := by
  subst hΨ; generalize m / s = a at hm; generalize n / s = b at hn; subst hm hn
  exact conj_weightedBridgeLeft w s a b U

private lemma reindex_conj_weightedBridgeRight' (w : WeightFamily R) {m n s : ℕ}
    (hm : m / s * s = m) (hn : n / s * s = n) {Ψ : Matrix (Fin n) (Fin m) R}
    (hΨ : Ψ = weightedBridgeRight w n m) (U : Matrix.unitaryGroup (Fin s) R) :
    reindex (finCongr hn) (finCongr hn)
        (kroneckerReindex (1 : Matrix (Fin (n / s)) _ R) (U : Matrix (Fin s) (Fin s) R)ᴴ) *
      Ψ * reindex (finCongr hm) (finCongr hm)
        (kroneckerReindex (1 : Matrix (Fin (m / s)) _ R) (U : Matrix (Fin s) (Fin s) R)) = Ψ := by
  subst hΨ; generalize m / s = a at hm; generalize n / s = b at hn; subst hm hn
  exact conj_weightedBridgeRight w s a b U

private def mkLeftUnitaryAut {S : Type*} [Add S] [Mul S] {m n s : ℕ} (hm : s ∣ m) (hn : s ∣ n)
    (toM : S → Matrix (Fin m) (Fin n) R) (mk : Matrix (Fin m) (Fin n) R → S)
    (ext_fn : ∀ {A B : S}, toM A = toM B → A = B) (toM_mk : ∀ M, toM (mk M) = M)
    (toM_add : ∀ A B : S, toM (A + B) = toM A + toM B) (Ψ : Matrix (Fin n) (Fin m) R)
    (toM_mul : ∀ A B : S, toM (A * B) = toM A * Ψ * toM B) (w : WeightFamily R)
    (hΨ : Ψ = weightedBridgeLeft w n m) (U : Matrix.unitaryGroup (Fin s) R) : S ≃+* S :=
  let cm := finCongr (Nat.mul_div_cancel' hm); let cn := finCongr (Nat.mul_div_cancel' hn)
  mkMatrixConjEquiv toM mk ext_fn toM_mk toM_add Ψ toM_mul
    (reindex cm cm (kroneckerReindex U.1 1)) (reindex cm cm (kroneckerReindex U.1ᴴ 1))
    (reindex cn cn (kroneckerReindex U.1 1)) (reindex cn cn (kroneckerReindex U.1ᴴ 1))
    (reindex_kron_mul_left (Nat.mul_div_cancel' hm) (unitary_left_inv U))
    (reindex_kron_mul_left (Nat.mul_div_cancel' hm) (unitary_right_inv U))
    (reindex_kron_mul_left (Nat.mul_div_cancel' hn) (unitary_right_inv U))
    (reindex_kron_mul_left (Nat.mul_div_cancel' hn) (unitary_left_inv U))
    (reindex_conj_weightedBridgeLeft' w (Nat.mul_div_cancel' hm) (Nat.mul_div_cancel' hn) hΨ U)

private def mkRightUnitaryAut {S : Type*} [Add S] [Mul S] {m n s : ℕ} (hm : s ∣ m) (hn : s ∣ n)
    (toM : S → Matrix (Fin m) (Fin n) R) (mk : Matrix (Fin m) (Fin n) R → S)
    (ext_fn : ∀ {A B : S}, toM A = toM B → A = B) (toM_mk : ∀ M, toM (mk M) = M)
    (toM_add : ∀ A B : S, toM (A + B) = toM A + toM B) (Ψ : Matrix (Fin n) (Fin m) R)
    (toM_mul : ∀ A B : S, toM (A * B) = toM A * Ψ * toM B) (w : WeightFamily R)
    (hΨ : Ψ = weightedBridgeRight w n m) (U : Matrix.unitaryGroup (Fin s) R) : S ≃+* S :=
  let cm := finCongr (Nat.div_mul_cancel hm); let cn := finCongr (Nat.div_mul_cancel hn)
  mkMatrixConjEquiv toM mk ext_fn toM_mk toM_add Ψ toM_mul
    (reindex cm cm (kroneckerReindex 1 U.1)) (reindex cm cm (kroneckerReindex 1 U.1ᴴ))
    (reindex cn cn (kroneckerReindex 1 U.1)) (reindex cn cn (kroneckerReindex 1 U.1ᴴ))
    (reindex_kron_mul_right (Nat.div_mul_cancel hm) (unitary_left_inv U))
    (reindex_kron_mul_right (Nat.div_mul_cancel hm) (unitary_right_inv U))
    (reindex_kron_mul_right (Nat.div_mul_cancel hn) (unitary_right_inv U))
    (reindex_kron_mul_right (Nat.div_mul_cancel hn) (unitary_left_inv U))
    (reindex_conj_weightedBridgeRight' w (Nat.div_mul_cancel hm) (Nat.div_mul_cancel hn) hΨ U)

/-- Multiplicativity of left Kronecker unitary conjugation under `weightedDkStp`. -/
theorem weightedDkStp_conj_left (w : WeightFamily R) {s a b : ℕ}
    (U : Matrix.unitaryGroup (Fin s) R) (A B : Matrix (Fin (s * a)) (Fin (s * b)) R) :
    weightedDkStp w
      (kroneckerReindex (U : Matrix (Fin s) (Fin s) R) (1 : Matrix (Fin a) (Fin a) R) * A *
        kroneckerReindex (U : Matrix (Fin s) (Fin s) R)ᴴ (1 : Matrix (Fin b) (Fin b) R))
      (kroneckerReindex (U : Matrix (Fin s) (Fin s) R) (1 : Matrix (Fin a) (Fin a) R) * B *
        kroneckerReindex (U : Matrix (Fin s) (Fin s) R)ᴴ (1 : Matrix (Fin b) (Fin b) R)) =
      kroneckerReindex (U : Matrix (Fin s) (Fin s) R) (1 : Matrix (Fin a) (Fin a) R) *
        weightedDkStp w A B *
        kroneckerReindex (U : Matrix (Fin s) (Fin s) R)ᴴ (1 : Matrix (Fin b) (Fin b) R) := by
  rw [weightedDkStp_eq_mul_weightedBridgeLeft_mul, weightedDkStp_eq_mul_weightedBridgeLeft_mul]
  calc _ = kroneckerReindex (U : Matrix (Fin s) (Fin s) R) 1 * A *
          (kroneckerReindex (U : Matrix (Fin s) (Fin s) R)ᴴ 1 *
            weightedBridgeLeft w (s * b) (s * a) *
            kroneckerReindex (U : Matrix (Fin s) (Fin s) R) 1) * B *
          kroneckerReindex (U : Matrix (Fin s) (Fin s) R)ᴴ 1 := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [conj_weightedBridgeLeft]; simp only [Matrix.mul_assoc]

/-- Multiplicativity of left Kronecker unitary conjugation under `dkStp`. -/
theorem dkStp_conj_left {s a b : ℕ} (U : Matrix.unitaryGroup (Fin s) R)
    (A B : Matrix (Fin (s * a)) (Fin (s * b)) R) :
    dkStp
      (kroneckerReindex (U : Matrix (Fin s) (Fin s) R) (1 : Matrix (Fin a) (Fin a) R) * A *
        kroneckerReindex (U : Matrix (Fin s) (Fin s) R)ᴴ (1 : Matrix (Fin b) (Fin b) R))
      (kroneckerReindex (U : Matrix (Fin s) (Fin s) R) (1 : Matrix (Fin a) (Fin a) R) * B *
        kroneckerReindex (U : Matrix (Fin s) (Fin s) R)ᴴ (1 : Matrix (Fin b) (Fin b) R)) =
      kroneckerReindex (U : Matrix (Fin s) (Fin s) R) (1 : Matrix (Fin a) (Fin a) R) *
        dkStp A B *
        kroneckerReindex (U : Matrix (Fin s) (Fin s) R)ᴴ (1 : Matrix (Fin b) (Fin b) R) := by
  simp only [dkStp_def]; exact weightedDkStp_conj_left (onesWeightFamily R) U A B

/-- Multiplicativity of right Kronecker unitary conjugation under `weightedRightDkStp`. -/
theorem weightedRightDkStp_conj_right (w : WeightFamily R) {s a b : ℕ}
    (U : Matrix.unitaryGroup (Fin s) R) (A B : Matrix (Fin (a * s)) (Fin (b * s)) R) :
    weightedRightDkStp w
      (kroneckerReindex (1 : Matrix (Fin a) (Fin a) R) (U : Matrix (Fin s) (Fin s) R) * A *
        kroneckerReindex (1 : Matrix (Fin b) (Fin b) R) (U : Matrix (Fin s) (Fin s) R)ᴴ)
      (kroneckerReindex (1 : Matrix (Fin a) (Fin a) R) (U : Matrix (Fin s) (Fin s) R) * B *
        kroneckerReindex (1 : Matrix (Fin b) (Fin b) R) (U : Matrix (Fin s) (Fin s) R)ᴴ) =
      kroneckerReindex (1 : Matrix (Fin a) (Fin a) R) (U : Matrix (Fin s) (Fin s) R) *
        weightedRightDkStp w A B *
        kroneckerReindex (1 : Matrix (Fin b) (Fin b) R) (U : Matrix (Fin s) (Fin s) R)ᴴ := by
  rw [weightedRightDkStp_eq_mul_weightedBridgeRight_mul,
    weightedRightDkStp_eq_mul_weightedBridgeRight_mul]
  calc _ = kroneckerReindex 1 (U : Matrix (Fin s) (Fin s) R) * A *
          (kroneckerReindex 1 (U : Matrix (Fin s) (Fin s) R)ᴴ *
            weightedBridgeRight w (b * s) (a * s) *
            kroneckerReindex 1 (U : Matrix (Fin s) (Fin s) R)) * B *
          kroneckerReindex 1 (U : Matrix (Fin s) (Fin s) R)ᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [conj_weightedBridgeRight]; simp only [Matrix.mul_assoc]

/-- Multiplicativity of right Kronecker unitary conjugation under `rightDkStp`. -/
theorem rightDkStp_conj_right {s a b : ℕ} (U : Matrix.unitaryGroup (Fin s) R)
    (A B : Matrix (Fin (a * s)) (Fin (b * s)) R) :
    rightDkStp
      (kroneckerReindex (1 : Matrix (Fin a) (Fin a) R) (U : Matrix (Fin s) (Fin s) R) * A *
        kroneckerReindex (1 : Matrix (Fin b) (Fin b) R) (U : Matrix (Fin s) (Fin s) R)ᴴ)
      (kroneckerReindex (1 : Matrix (Fin a) (Fin a) R) (U : Matrix (Fin s) (Fin s) R) * B *
        kroneckerReindex (1 : Matrix (Fin b) (Fin b) R) (U : Matrix (Fin s) (Fin s) R)ᴴ) =
      kroneckerReindex (1 : Matrix (Fin a) (Fin a) R) (U : Matrix (Fin s) (Fin s) R) *
        rightDkStp A B *
        kroneckerReindex (1 : Matrix (Fin b) (Fin b) R) (U : Matrix (Fin s) (Fin s) R)ᴴ := by
  simp only [rightDkStp_def]; exact weightedRightDkStp_conj_right (onesWeightFamily R) U A B

/-- Left Kronecker unitary ring automorphism on `NonSquareRing (s * a) (s * b) R`. -/
def leftUnitaryAutMul {s : ℕ} (a b : ℕ) (U : Matrix.unitaryGroup (Fin s) R) :
    NonSquareRing (s * a) (s * b) R ≃+* NonSquareRing (s * a) (s * b) R :=
  mkLeftUnitaryAutMul NonSquareRing.toMatrix NonSquareRing.mk (fun h ↦ NonSquareRing.ext h)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (bridgeLeft (s * b) (s * a) R)
    (fun A B ↦ dkStp_eq_mul_bridgeLeft_mul A.toMatrix B.toMatrix) (onesWeightFamily R)
    (bridgeLeft_def _ _ _) U
@[simp, grind =] theorem leftUnitaryAutMul_apply {s : ℕ} (a b : ℕ)
    (U : Matrix.unitaryGroup (Fin s) R) (A : NonSquareRing (s * a) (s * b) R) :
    (leftUnitaryAutMul a b U A).toMatrix =
      kroneckerReindex (U : Matrix (Fin s) (Fin s) R) (1 : Matrix (Fin a) (Fin a) R) *
        A.toMatrix *
        kroneckerReindex (U : Matrix (Fin s) (Fin s) R)ᴴ (1 : Matrix (Fin b) (Fin b) R) := by rfl
@[simp, grind =] theorem leftUnitaryAutMul_symm_apply {s : ℕ} (a b : ℕ)
    (U : Matrix.unitaryGroup (Fin s) R) (A : NonSquareRing (s * a) (s * b) R) :
    ((leftUnitaryAutMul a b U).symm A).toMatrix =
      kroneckerReindex (U : Matrix (Fin s) (Fin s) R)ᴴ (1 : Matrix (Fin a) (Fin a) R) *
        A.toMatrix *
        kroneckerReindex (U : Matrix (Fin s) (Fin s) R) (1 : Matrix (Fin b) (Fin b) R) := by rfl
theorem leftUnitaryAutMul_symm {s : ℕ} (a b : ℕ) (U : Matrix.unitaryGroup (Fin s) R) :
    (leftUnitaryAutMul a b U).symm = leftUnitaryAutMul a b U⁻¹ := by
  ext A i j
  have h1 : ((U⁻¹ : Matrix.unitaryGroup (Fin s) R) : Matrix (Fin s) (Fin s) R) = U.1ᴴ := by rfl
  simp [h1]
theorem leftUnitaryAutMul_one {s : ℕ} (a b : ℕ) :
    leftUnitaryAutMul a b (1 : Matrix.unitaryGroup (Fin s) R) = RingEquiv.refl _ := by
  ext A i j; simp
theorem leftUnitaryAutMul_mul {s : ℕ} (a b : ℕ) (U V : Matrix.unitaryGroup (Fin s) R) :
    leftUnitaryAutMul a b (U * V) = (leftUnitaryAutMul a b V).trans (leftUnitaryAutMul a b U) := by
  ext A i j
  simp only [RingEquiv.trans_apply, leftUnitaryAutMul_apply, UnitaryGroup.mul_val,
    conjTranspose_mul]
  have hL : kroneckerReindex (U.1 * V.1) (1 : Matrix (Fin a) (Fin a) R) =
      kroneckerReindex U.1 1 * kroneckerReindex V.1 1 := by
    rw [← kroneckerReindex_mul, Matrix.mul_one]
  have hR : kroneckerReindex (V.1ᴴ * U.1ᴴ) (1 : Matrix (Fin b) (Fin b) R) =
      kroneckerReindex V.1ᴴ 1 * kroneckerReindex U.1ᴴ 1 := by
    rw [← kroneckerReindex_mul, Matrix.mul_one]
  rw [hL, hR]; simp only [Matrix.mul_assoc]

/-- Left Kronecker unitary ring automorphism on `WeightedNonSquareRing w (s * a) (s * b)`. -/
def weightedLeftUnitaryAutMul (w : WeightFamily R) {s : ℕ} (a b : ℕ)
    (U : Matrix.unitaryGroup (Fin s) R) :
    WeightedNonSquareRing w (s * a) (s * b) ≃+* WeightedNonSquareRing w (s * a) (s * b) :=
  mkLeftUnitaryAutMul WeightedNonSquareRing.toMatrix WeightedNonSquareRing.mk
    (fun h ↦ WeightedNonSquareRing.ext h) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (weightedBridgeLeft w (s * b) (s * a))
    (fun A B ↦ weightedDkStp_eq_mul_weightedBridgeLeft_mul w A.toMatrix B.toMatrix) w rfl U
@[simp, grind =] theorem weightedLeftUnitaryAutMul_apply (w : WeightFamily R) {s : ℕ} (a b : ℕ)
    (U : Matrix.unitaryGroup (Fin s) R) (A : WeightedNonSquareRing w (s * a) (s * b)) :
    (weightedLeftUnitaryAutMul w a b U A).toMatrix =
      kroneckerReindex (U : Matrix (Fin s) (Fin s) R) (1 : Matrix (Fin a) (Fin a) R) *
        A.toMatrix *
        kroneckerReindex (U : Matrix (Fin s) (Fin s) R)ᴴ (1 : Matrix (Fin b) (Fin b) R) := by rfl
@[simp, grind =] theorem weightedLeftUnitaryAutMul_symm_apply (w : WeightFamily R) {s : ℕ}
    (a b : ℕ) (U : Matrix.unitaryGroup (Fin s) R) (A : WeightedNonSquareRing w (s * a) (s * b)) :
    ((weightedLeftUnitaryAutMul w a b U).symm A).toMatrix =
      kroneckerReindex (U : Matrix (Fin s) (Fin s) R)ᴴ (1 : Matrix (Fin a) (Fin a) R) *
        A.toMatrix *
        kroneckerReindex (U : Matrix (Fin s) (Fin s) R) (1 : Matrix (Fin b) (Fin b) R) := by rfl

/-- Right Kronecker unitary ring automorphism on `RightNonSquareRing (a * s) (b * s) R`. -/
def rightUnitaryAutMul {s : ℕ} (a b : ℕ) (U : Matrix.unitaryGroup (Fin s) R) :
    RightNonSquareRing (a * s) (b * s) R ≃+* RightNonSquareRing (a * s) (b * s) R :=
  mkRightUnitaryAutMul RightNonSquareRing.toMatrix RightNonSquareRing.mk
    (fun h ↦ RightNonSquareRing.ext h) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (bridgeRight (b * s) (a * s) R)
    (fun A B ↦ rightDkStp_eq_mul_bridgeRight_mul A.toMatrix B.toMatrix) (onesWeightFamily R)
    (bridgeRight_def _ _ _) U
@[simp, grind =] theorem rightUnitaryAutMul_apply {s : ℕ} (a b : ℕ)
    (U : Matrix.unitaryGroup (Fin s) R) (A : RightNonSquareRing (a * s) (b * s) R) :
    (rightUnitaryAutMul a b U A).toMatrix =
      kroneckerReindex (1 : Matrix (Fin a) (Fin a) R) (U : Matrix (Fin s) (Fin s) R) *
        A.toMatrix *
        kroneckerReindex (1 : Matrix (Fin b) (Fin b) R) (U : Matrix (Fin s) (Fin s) R)ᴴ := by rfl
@[simp, grind =] theorem rightUnitaryAutMul_symm_apply {s : ℕ} (a b : ℕ)
    (U : Matrix.unitaryGroup (Fin s) R) (A : RightNonSquareRing (a * s) (b * s) R) :
    ((rightUnitaryAutMul a b U).symm A).toMatrix =
      kroneckerReindex (1 : Matrix (Fin a) (Fin a) R) (U : Matrix (Fin s) (Fin s) R)ᴴ *
        A.toMatrix *
        kroneckerReindex (1 : Matrix (Fin b) (Fin b) R) (U : Matrix (Fin s) (Fin s) R) := by rfl

/-- Right Kronecker unitary ring automorphism on
`WeightedRightNonSquareRing w (a * s) (b * s)`. -/
def weightedRightUnitaryAutMul (w : WeightFamily R) {s : ℕ} (a b : ℕ)
    (U : Matrix.unitaryGroup (Fin s) R) :
    WeightedRightNonSquareRing w (a * s) (b * s) ≃+*
      WeightedRightNonSquareRing w (a * s) (b * s) :=
  mkRightUnitaryAutMul WeightedRightNonSquareRing.toMatrix WeightedRightNonSquareRing.mk
    (fun h ↦ WeightedRightNonSquareRing.ext h) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (weightedBridgeRight w (b * s) (a * s))
    (fun A B ↦ weightedRightDkStp_eq_mul_weightedBridgeRight_mul w A.toMatrix B.toMatrix) w rfl U
@[simp, grind =] theorem weightedRightUnitaryAutMul_apply (w : WeightFamily R) {s : ℕ} (a b : ℕ)
    (U : Matrix.unitaryGroup (Fin s) R) (A : WeightedRightNonSquareRing w (a * s) (b * s)) :
    (weightedRightUnitaryAutMul w a b U A).toMatrix =
      kroneckerReindex (1 : Matrix (Fin a) (Fin a) R) (U : Matrix (Fin s) (Fin s) R) *
        A.toMatrix *
        kroneckerReindex (1 : Matrix (Fin b) (Fin b) R) (U : Matrix (Fin s) (Fin s) R)ᴴ := by rfl
@[simp, grind =] theorem weightedRightUnitaryAutMul_symm_apply (w : WeightFamily R) {s : ℕ}
    (a b : ℕ) (U : Matrix.unitaryGroup (Fin s) R)
    (A : WeightedRightNonSquareRing w (a * s) (b * s)) :
    ((weightedRightUnitaryAutMul w a b U).symm A).toMatrix =
      kroneckerReindex (1 : Matrix (Fin a) (Fin a) R) (U : Matrix (Fin s) (Fin s) R)ᴴ *
        A.toMatrix *
        kroneckerReindex (1 : Matrix (Fin b) (Fin b) R) (U : Matrix (Fin s) (Fin s) R) := by rfl

/-- Left Kronecker unitary ring automorphism on `NonSquareRing m n R` for `s ∣ m`, `s ∣ n`. -/
def leftUnitaryAut {m n s : ℕ} (hm : s ∣ m) (hn : s ∣ n) (U : Matrix.unitaryGroup (Fin s) R) :
    NonSquareRing m n R ≃+* NonSquareRing m n R :=
  mkLeftUnitaryAut hm hn NonSquareRing.toMatrix NonSquareRing.mk (fun h ↦ NonSquareRing.ext h)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (bridgeLeft n m R)
    (fun A B ↦ dkStp_eq_mul_bridgeLeft_mul A.toMatrix B.toMatrix) (onesWeightFamily R)
    (bridgeLeft_def n m R) U
@[simp, grind =] theorem leftUnitaryAut_apply {m n s : ℕ} (hm : s ∣ m) (hn : s ∣ n)
    (U : Matrix.unitaryGroup (Fin s) R) (A : NonSquareRing m n R) :
    (leftUnitaryAut hm hn U A).toMatrix =
      reindex (finCongr (Nat.mul_div_cancel' hm)) (finCongr (Nat.mul_div_cancel' hm))
        (kroneckerReindex (U : Matrix (Fin s) (Fin s) R) (1 : Matrix (Fin (m / s)) _ R)) *
        A.toMatrix *
      reindex (finCongr (Nat.mul_div_cancel' hn)) (finCongr (Nat.mul_div_cancel' hn))
        (kroneckerReindex (U : Matrix (Fin s) (Fin s) R)ᴴ (1 : Matrix (Fin (n / s)) _ R)) := by
  rfl
@[simp, grind =] theorem leftUnitaryAut_symm_apply {m n s : ℕ} (hm : s ∣ m) (hn : s ∣ n)
    (U : Matrix.unitaryGroup (Fin s) R) (A : NonSquareRing m n R) :
    ((leftUnitaryAut hm hn U).symm A).toMatrix =
      reindex (finCongr (Nat.mul_div_cancel' hm)) (finCongr (Nat.mul_div_cancel' hm))
        (kroneckerReindex (U : Matrix (Fin s) (Fin s) R)ᴴ (1 : Matrix (Fin (m / s)) _ R)) *
        A.toMatrix *
      reindex (finCongr (Nat.mul_div_cancel' hn)) (finCongr (Nat.mul_div_cancel' hn))
        (kroneckerReindex (U : Matrix (Fin s) (Fin s) R) (1 : Matrix (Fin (n / s)) _ R)) := by
  rfl

/-- Left Kronecker unitary ring automorphism on `WeightedNonSquareRing w m n` for `s ∣ m`,
`s ∣ n`. -/
def weightedLeftUnitaryAut (w : WeightFamily R) {m n s : ℕ} (hm : s ∣ m) (hn : s ∣ n)
    (U : Matrix.unitaryGroup (Fin s) R) :
    WeightedNonSquareRing w m n ≃+* WeightedNonSquareRing w m n :=
  mkLeftUnitaryAut hm hn WeightedNonSquareRing.toMatrix WeightedNonSquareRing.mk
    (fun h ↦ WeightedNonSquareRing.ext h) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (weightedBridgeLeft w n m)
    (fun A B ↦ weightedDkStp_eq_mul_weightedBridgeLeft_mul w A.toMatrix B.toMatrix) w rfl U
@[simp, grind =] theorem weightedLeftUnitaryAut_apply (w : WeightFamily R) {m n s : ℕ}
    (hm : s ∣ m) (hn : s ∣ n) (U : Matrix.unitaryGroup (Fin s) R)
    (A : WeightedNonSquareRing w m n) :
    (weightedLeftUnitaryAut w hm hn U A).toMatrix =
      reindex (finCongr (Nat.mul_div_cancel' hm)) (finCongr (Nat.mul_div_cancel' hm))
        (kroneckerReindex (U : Matrix (Fin s) (Fin s) R) (1 : Matrix (Fin (m / s)) _ R)) *
        A.toMatrix *
      reindex (finCongr (Nat.mul_div_cancel' hn)) (finCongr (Nat.mul_div_cancel' hn))
        (kroneckerReindex (U : Matrix (Fin s) (Fin s) R)ᴴ (1 : Matrix (Fin (n / s)) _ R)) := by
  rfl
@[simp, grind =] theorem weightedLeftUnitaryAut_symm_apply (w : WeightFamily R) {m n s : ℕ}
    (hm : s ∣ m) (hn : s ∣ n) (U : Matrix.unitaryGroup (Fin s) R)
    (A : WeightedNonSquareRing w m n) :
    ((weightedLeftUnitaryAut w hm hn U).symm A).toMatrix =
      reindex (finCongr (Nat.mul_div_cancel' hm)) (finCongr (Nat.mul_div_cancel' hm))
        (kroneckerReindex (U : Matrix (Fin s) (Fin s) R)ᴴ (1 : Matrix (Fin (m / s)) _ R)) *
        A.toMatrix *
      reindex (finCongr (Nat.mul_div_cancel' hn)) (finCongr (Nat.mul_div_cancel' hn))
        (kroneckerReindex (U : Matrix (Fin s) (Fin s) R) (1 : Matrix (Fin (n / s)) _ R)) := by
  rfl

/-- Right Kronecker unitary ring automorphism on `RightNonSquareRing m n R` for `s ∣ m`,
`s ∣ n`. -/
def rightUnitaryAut {m n s : ℕ} (hm : s ∣ m) (hn : s ∣ n) (U : Matrix.unitaryGroup (Fin s) R) :
    RightNonSquareRing m n R ≃+* RightNonSquareRing m n R :=
  mkRightUnitaryAut hm hn RightNonSquareRing.toMatrix RightNonSquareRing.mk
    (fun h ↦ RightNonSquareRing.ext h) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (bridgeRight n m R)
    (fun A B ↦ rightDkStp_eq_mul_bridgeRight_mul A.toMatrix B.toMatrix) (onesWeightFamily R)
    (bridgeRight_def n m R) U
@[simp, grind =] theorem rightUnitaryAut_apply {m n s : ℕ} (hm : s ∣ m) (hn : s ∣ n)
    (U : Matrix.unitaryGroup (Fin s) R) (A : RightNonSquareRing m n R) :
    (rightUnitaryAut hm hn U A).toMatrix =
      reindex (finCongr (Nat.div_mul_cancel hm)) (finCongr (Nat.div_mul_cancel hm))
        (kroneckerReindex (1 : Matrix (Fin (m / s)) _ R) (U : Matrix (Fin s) (Fin s) R)) *
        A.toMatrix *
      reindex (finCongr (Nat.div_mul_cancel hn)) (finCongr (Nat.div_mul_cancel hn))
        (kroneckerReindex (1 : Matrix (Fin (n / s)) _ R) (U : Matrix (Fin s) (Fin s) R)ᴴ) := by
  rfl
@[simp, grind =] theorem rightUnitaryAut_symm_apply {m n s : ℕ} (hm : s ∣ m) (hn : s ∣ n)
    (U : Matrix.unitaryGroup (Fin s) R) (A : RightNonSquareRing m n R) :
    ((rightUnitaryAut hm hn U).symm A).toMatrix =
      reindex (finCongr (Nat.div_mul_cancel hm)) (finCongr (Nat.div_mul_cancel hm))
        (kroneckerReindex (1 : Matrix (Fin (m / s)) _ R) (U : Matrix (Fin s) (Fin s) R)ᴴ) *
        A.toMatrix *
      reindex (finCongr (Nat.div_mul_cancel hn)) (finCongr (Nat.div_mul_cancel hn))
        (kroneckerReindex (1 : Matrix (Fin (n / s)) _ R) (U : Matrix (Fin s) (Fin s) R)) := by
  rfl

/-- Right Kronecker unitary ring automorphism on `WeightedRightNonSquareRing w m n` for
`s ∣ m`, `s ∣ n`. -/
def weightedRightUnitaryAut (w : WeightFamily R) {m n s : ℕ} (hm : s ∣ m) (hn : s ∣ n)
    (U : Matrix.unitaryGroup (Fin s) R) :
    WeightedRightNonSquareRing w m n ≃+* WeightedRightNonSquareRing w m n :=
  mkRightUnitaryAut hm hn WeightedRightNonSquareRing.toMatrix WeightedRightNonSquareRing.mk
    (fun h ↦ WeightedRightNonSquareRing.ext h) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (weightedBridgeRight w n m)
    (fun A B ↦ weightedRightDkStp_eq_mul_weightedBridgeRight_mul w A.toMatrix B.toMatrix) w rfl U
@[simp, grind =] theorem weightedRightUnitaryAut_apply (w : WeightFamily R) {m n s : ℕ}
    (hm : s ∣ m) (hn : s ∣ n) (U : Matrix.unitaryGroup (Fin s) R)
    (A : WeightedRightNonSquareRing w m n) :
    (weightedRightUnitaryAut w hm hn U A).toMatrix =
      reindex (finCongr (Nat.div_mul_cancel hm)) (finCongr (Nat.div_mul_cancel hm))
        (kroneckerReindex (1 : Matrix (Fin (m / s)) _ R) (U : Matrix (Fin s) (Fin s) R)) *
        A.toMatrix *
      reindex (finCongr (Nat.div_mul_cancel hn)) (finCongr (Nat.div_mul_cancel hn))
        (kroneckerReindex (1 : Matrix (Fin (n / s)) _ R) (U : Matrix (Fin s) (Fin s) R)ᴴ) := by
  rfl
@[simp, grind =] theorem weightedRightUnitaryAut_symm_apply (w : WeightFamily R) {m n s : ℕ}
    (hm : s ∣ m) (hn : s ∣ n) (U : Matrix.unitaryGroup (Fin s) R)
    (A : WeightedRightNonSquareRing w m n) :
    ((weightedRightUnitaryAut w hm hn U).symm A).toMatrix =
      reindex (finCongr (Nat.div_mul_cancel hm)) (finCongr (Nat.div_mul_cancel hm))
        (kroneckerReindex (1 : Matrix (Fin (m / s)) _ R) (U : Matrix (Fin s) (Fin s) R)ᴴ) *
        A.toMatrix *
      reindex (finCongr (Nat.div_mul_cancel hn)) (finCongr (Nat.div_mul_cancel hn))
        (kroneckerReindex (1 : Matrix (Fin (n / s)) _ R) (U : Matrix (Fin s) (Fin s) R)) := by
  rfl

end UnitaryAutomorphisms

section OrthogonalAndSquareSpecializations

/-- Left Kronecker orthogonal ring automorphism on `NonSquareRing m n ℝ`. -/
def leftOrthogonalAut {m n s : ℕ} (hm : s ∣ m) (hn : s ∣ n)
    (M : Matrix.orthogonalGroup (Fin s) ℝ) : NonSquareRing m n ℝ ≃+* NonSquareRing m n ℝ :=
  leftUnitaryAut hm hn M
@[simp, grind =] theorem leftOrthogonalAut_apply {m n s : ℕ} (hm : s ∣ m) (hn : s ∣ n)
    (M : Matrix.orthogonalGroup (Fin s) ℝ) (A : NonSquareRing m n ℝ) :
    (leftOrthogonalAut hm hn M A).toMatrix =
      reindex (finCongr (Nat.mul_div_cancel' hm)) (finCongr (Nat.mul_div_cancel' hm))
        (kroneckerReindex (M : Matrix (Fin s) (Fin s) ℝ) (1 : Matrix (Fin (m / s)) _ ℝ)) *
        A.toMatrix *
      reindex (finCongr (Nat.mul_div_cancel' hn)) (finCongr (Nat.mul_div_cancel' hn))
        (kroneckerReindex (M : Matrix (Fin s) (Fin s) ℝ)ᵀ (1 : Matrix (Fin (n / s)) _ ℝ)) := by
  simp [leftOrthogonalAut, conjTranspose_eq_transpose_of_trivial]

/-- Left Kronecker orthogonal ring automorphism for `r = Nat.gcd m n` on `NonSquareRing m n ℝ`. -/
def leftOrthogonalAutGcd (m n : ℕ) (M : Matrix.orthogonalGroup (Fin (Nat.gcd m n)) ℝ) :
    NonSquareRing m n ℝ ≃+* NonSquareRing m n ℝ :=
  leftOrthogonalAut (Nat.gcd_dvd_left m n) (Nat.gcd_dvd_right m n) M

/-- Left Kronecker orthogonal ring automorphism on `WeightedNonSquareRing w m n`. -/
def weightedLeftOrthogonalAut (w : WeightFamily ℝ) {m n s : ℕ} (hm : s ∣ m) (hn : s ∣ n)
    (M : Matrix.orthogonalGroup (Fin s) ℝ) :
    WeightedNonSquareRing w m n ≃+* WeightedNonSquareRing w m n :=
  weightedLeftUnitaryAut w hm hn M
@[simp, grind =] theorem weightedLeftOrthogonalAut_apply (w : WeightFamily ℝ) {m n s : ℕ}
    (hm : s ∣ m) (hn : s ∣ n) (M : Matrix.orthogonalGroup (Fin s) ℝ)
    (A : WeightedNonSquareRing w m n) :
    (weightedLeftOrthogonalAut w hm hn M A).toMatrix =
      reindex (finCongr (Nat.mul_div_cancel' hm)) (finCongr (Nat.mul_div_cancel' hm))
        (kroneckerReindex (M : Matrix (Fin s) (Fin s) ℝ) (1 : Matrix (Fin (m / s)) _ ℝ)) *
        A.toMatrix *
      reindex (finCongr (Nat.mul_div_cancel' hn)) (finCongr (Nat.mul_div_cancel' hn))
        (kroneckerReindex (M : Matrix (Fin s) (Fin s) ℝ)ᵀ (1 : Matrix (Fin (n / s)) _ ℝ)) := by
  simp [weightedLeftOrthogonalAut, conjTranspose_eq_transpose_of_trivial]

/-- Right Kronecker orthogonal ring automorphism on `RightNonSquareRing m n ℝ`. -/
def rightOrthogonalAut {m n s : ℕ} (hm : s ∣ m) (hn : s ∣ n)
    (M : Matrix.orthogonalGroup (Fin s) ℝ) :
    RightNonSquareRing m n ℝ ≃+* RightNonSquareRing m n ℝ :=
  rightUnitaryAut hm hn M
@[simp, grind =] theorem rightOrthogonalAut_apply {m n s : ℕ} (hm : s ∣ m) (hn : s ∣ n)
    (M : Matrix.orthogonalGroup (Fin s) ℝ) (A : RightNonSquareRing m n ℝ) :
    (rightOrthogonalAut hm hn M A).toMatrix =
      reindex (finCongr (Nat.div_mul_cancel hm)) (finCongr (Nat.div_mul_cancel hm))
        (kroneckerReindex (1 : Matrix (Fin (m / s)) _ ℝ) (M : Matrix (Fin s) (Fin s) ℝ)) *
        A.toMatrix *
      reindex (finCongr (Nat.div_mul_cancel hn)) (finCongr (Nat.div_mul_cancel hn))
        (kroneckerReindex (1 : Matrix (Fin (n / s)) _ ℝ) (M : Matrix (Fin s) (Fin s) ℝ)ᵀ) := by
  simp [rightOrthogonalAut, conjTranspose_eq_transpose_of_trivial]

/-- Right Kronecker orthogonal ring automorphism for `r = Nat.gcd m n` on
`RightNonSquareRing m n ℝ`. -/
def rightOrthogonalAutGcd (m n : ℕ) (M : Matrix.orthogonalGroup (Fin (Nat.gcd m n)) ℝ) :
    RightNonSquareRing m n ℝ ≃+* RightNonSquareRing m n ℝ :=
  rightOrthogonalAut (Nat.gcd_dvd_left m n) (Nat.gcd_dvd_right m n) M

/-- Right Kronecker orthogonal ring automorphism on `WeightedRightNonSquareRing w m n`. -/
def weightedRightOrthogonalAut (w : WeightFamily ℝ) {m n s : ℕ} (hm : s ∣ m) (hn : s ∣ n)
    (M : Matrix.orthogonalGroup (Fin s) ℝ) :
    WeightedRightNonSquareRing w m n ≃+* WeightedRightNonSquareRing w m n :=
  weightedRightUnitaryAut w hm hn M
@[simp, grind =] theorem weightedRightOrthogonalAut_apply (w : WeightFamily ℝ) {m n s : ℕ}
    (hm : s ∣ m) (hn : s ∣ n) (M : Matrix.orthogonalGroup (Fin s) ℝ)
    (A : WeightedRightNonSquareRing w m n) :
    (weightedRightOrthogonalAut w hm hn M A).toMatrix =
      reindex (finCongr (Nat.div_mul_cancel hm)) (finCongr (Nat.div_mul_cancel hm))
        (kroneckerReindex (1 : Matrix (Fin (m / s)) _ ℝ) (M : Matrix (Fin s) (Fin s) ℝ)) *
        A.toMatrix *
      reindex (finCongr (Nat.div_mul_cancel hn)) (finCongr (Nat.div_mul_cancel hn))
        (kroneckerReindex (1 : Matrix (Fin (n / s)) _ ℝ) (M : Matrix (Fin s) (Fin s) ℝ)ᵀ) := by
  simp [weightedRightOrthogonalAut, conjTranspose_eq_transpose_of_trivial]

private lemma reindex_kroneckerReindex_one_fin_one {n : ℕ} [NeZero n] {R' : Type*} [Semiring R']
    (M : Matrix (Fin n) (Fin n) R') (h : n * (n / n) = n) :
    reindex (finCongr h) (finCongr h) (kroneckerReindex M (1 : Matrix (Fin (n / n)) _ R')) = M := by
  have hn1 : n / n = 1 := Nat.div_self (Nat.pos_of_ne_zero (NeZero.ne n))
  ext i j
  have hi : (Fin.cast h.symm i).divNat = i := by ext; simp [Fin.divNat, hn1]
  have hj : (Fin.cast h.symm j).divNat = j := by ext; simp [Fin.divNat, hn1]
  have hm : (Fin.cast h.symm i).modNat = (Fin.cast h.symm j).modNat := by
    ext; simp [Fin.modNat, hn1, Nat.mod_one]
  rw [reindex_apply, submatrix_apply, finCongr_symm_apply, finCongr_symm_apply,
    kroneckerReindex_apply, hi, hj, hm, Matrix.one_apply_eq, mul_one]

/-- Square-case specialization: orthogonal conjugation `A ↦ M * A * Mᵀ` on square matrices. -/
theorem leftOrthogonalAut_square_apply {n : ℕ} [NeZero n]
    (M : Matrix.orthogonalGroup (Fin n) ℝ) (A : NonSquareRing n n ℝ) :
    (leftOrthogonalAut (dvd_refl n) (dvd_refl n) M A).toMatrix =
      (M : Matrix (Fin n) (Fin n) ℝ) * A.toMatrix * (M : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
  rw [leftOrthogonalAut_apply, reindex_kroneckerReindex_one_fin_one,
    reindex_kroneckerReindex_one_fin_one]

/-- Transport of `leftOrthogonalAut` along `NonSquareRing.equivSquareMatrix` recovers
`A ↦ M * A * Mᵀ`. -/
theorem equivSquareMatrix_leftOrthogonalAut {n : ℕ} [NeZero n]
    (M : Matrix.orthogonalGroup (Fin n) ℝ) (A : NonSquareRing n n ℝ) :
    NonSquareRing.equivSquareMatrix (leftOrthogonalAut (dvd_refl n) (dvd_refl n) M A) =
      (M : Matrix (Fin n) (Fin n) ℝ) * NonSquareRing.equivSquareMatrix A *
        (M : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
  simp only [NonSquareRing.equivSquareMatrix_apply]; exact leftOrthogonalAut_square_apply M A

/-- Complex unitary automorphism for `r = Nat.gcd m n` on `NonSquareRing m n ℂ`. -/
def leftUnitaryAutGcd (m n : ℕ) (U : Matrix.unitaryGroup (Fin (Nat.gcd m n)) ℂ) :
    NonSquareRing m n ℂ ≃+* NonSquareRing m n ℂ :=
  leftUnitaryAut (Nat.gcd_dvd_left m n) (Nat.gcd_dvd_right m n) U

end OrthogonalAndSquareSpecializations

/-! ### 3. Transpose and conjugate-transpose ring anti-isomorphisms -/

section AntiIsomorphisms

section ConjTransposeBridge
variable {R : Type*} [CommRing R] [StarRing R]

private lemma star_weightedBridgeLeft_of_invariant {w : WeightFamily R}
    (hw : ∀ k i, star (w.vec k i) = w.vec k i) (α β : ℕ) (i : Fin α) (j : Fin β) :
    star (weightedBridgeLeft w α β i j) = weightedBridgeLeft w α β i j := by
  rw [weightedBridgeLeft_apply, star_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [star_mul, mul_comm]; congr 1 <;> split_ifs <;> simp [hw]

private lemma star_weightedBridgeRight_of_invariant {w : WeightFamily R}
    (hw : ∀ k i, star (w.vec k i) = w.vec k i) (α β : ℕ) (i : Fin α) (j : Fin β) :
    star (weightedBridgeRight w α β i j) = weightedBridgeRight w α β i j := by
  rw [weightedBridgeRight_apply, star_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [star_mul, mul_comm]; congr 1 <;> split_ifs <;> simp [hw]

/-- Conjugate-transpose symmetry of `weightedBridgeLeft` for star-invariant weights. -/
@[simp, grind =] theorem conjTranspose_weightedBridgeLeft {w : WeightFamily R}
    (hw : ∀ k i, star (w.vec k i) = w.vec k i) (α β : ℕ) :
    (weightedBridgeLeft w α β)ᴴ = weightedBridgeLeft w β α := by
  ext i j
  rw [conjTranspose_apply, ← Matrix.transpose_apply (weightedBridgeLeft w α β) i j,
    transpose_weightedBridgeLeft, star_weightedBridgeLeft_of_invariant hw]

/-- Conjugate-transpose symmetry `(bridgeLeft α β R)ᴴ = bridgeLeft β α R`. -/
@[simp, grind =] theorem conjTranspose_bridgeLeft (α β : ℕ) :
    (bridgeLeft α β R)ᴴ = bridgeLeft β α R := by
  rw [bridgeLeft_def, bridgeLeft_def]
  exact conjTranspose_weightedBridgeLeft (fun k i ↦ by simp) α β

/-- Conjugate-transpose symmetry of `weightedBridgeRight` for star-invariant weights. -/
@[simp, grind =] theorem conjTranspose_weightedBridgeRight {w : WeightFamily R}
    (hw : ∀ k i, star (w.vec k i) = w.vec k i) (α β : ℕ) :
    (weightedBridgeRight w α β)ᴴ = weightedBridgeRight w β α := by
  ext i j
  rw [conjTranspose_apply, ← Matrix.transpose_apply (weightedBridgeRight w α β) i j,
    transpose_weightedBridgeRight, star_weightedBridgeRight_of_invariant hw]

/-- Conjugate-transpose symmetry `(bridgeRight α β R)ᴴ = bridgeRight β α R`. -/
@[simp, grind =] theorem conjTranspose_bridgeRight (α β : ℕ) :
    (bridgeRight α β R)ᴴ = bridgeRight β α R := by
  rw [bridgeRight_def, bridgeRight_def]
  exact conjTranspose_weightedBridgeRight (fun k i ↦ by simp) α β

/-- Conjugate-transpose reversal `(weightedDkStp w A B)ᴴ = weightedDkStp w Bᴴ Aᴴ` for
star-invariant weights. -/
@[simp, grind =] theorem conjTranspose_weightedDkStp {w : WeightFamily R}
    (hw : ∀ k i, star (w.vec k i) = w.vec k i) {m n p q : ℕ}
    (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin p) (Fin q) R) :
    (weightedDkStp w A B)ᴴ = weightedDkStp w Bᴴ Aᴴ := by
  rw [weightedDkStp_eq_mul_weightedBridgeLeft_mul, weightedDkStp_eq_mul_weightedBridgeLeft_mul,
    conjTranspose_mul, conjTranspose_mul, conjTranspose_weightedBridgeLeft hw, Matrix.mul_assoc]

/-- Conjugate-transpose reversal `(dkStp A B)ᴴ = dkStp Bᴴ Aᴴ`. -/
@[simp, grind =] theorem conjTranspose_dkStp {m n p q : ℕ}
    (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin p) (Fin q) R) :
    (dkStp A B)ᴴ = dkStp Bᴴ Aᴴ := by
  simp only [dkStp_def]; exact conjTranspose_weightedDkStp (fun k i ↦ by simp) A B

/-- Conjugate-transpose reversal `(weightedRightDkStp w A B)ᴴ = weightedRightDkStp w Bᴴ Aᴴ`
for star-invariant weights. -/
@[simp, grind =] theorem conjTranspose_weightedRightDkStp {w : WeightFamily R}
    (hw : ∀ k i, star (w.vec k i) = w.vec k i) {m n p q : ℕ}
    (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin p) (Fin q) R) :
    (weightedRightDkStp w A B)ᴴ = weightedRightDkStp w Bᴴ Aᴴ := by
  rw [weightedRightDkStp_eq_mul_weightedBridgeRight_mul,
    weightedRightDkStp_eq_mul_weightedBridgeRight_mul, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_weightedBridgeRight hw, Matrix.mul_assoc]

/-- Conjugate-transpose reversal `(rightDkStp A B)ᴴ = rightDkStp Bᴴ Aᴴ`. -/
@[simp, grind =] theorem conjTranspose_rightDkStp {m n p q : ℕ}
    (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin p) (Fin q) R) :
    (rightDkStp A B)ᴴ = rightDkStp Bᴴ Aᴴ := by
  simp only [rightDkStp_def]; exact conjTranspose_weightedRightDkStp (fun k i ↦ by simp) A B

end ConjTransposeBridge

private def mkMatrixAntiEquiv {S : ℕ → ℕ → Type*} [∀ a b, Add (S a b)] [∀ a b, Mul (S a b)]
    {m n : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    (toM : ∀ {a b}, S a b → Matrix (Fin a) (Fin b) R)
    (mk : ∀ {a b}, Matrix (Fin a) (Fin b) R → S a b)
    (ext_fn : ∀ {a b} {A B : S a b}, toM A = toM B → A = B)
    (toM_mk : ∀ {a b} (M : Matrix (Fin a) (Fin b) R), toM (mk M) = M)
    (toM_add : ∀ {a b} (A B : S a b), toM (A + B) = toM A + toM B)
    (op : ∀ {a b}, Matrix (Fin a) (Fin b) R → Matrix (Fin b) (Fin a) R)
    (hop_inv : ∀ {a b} (M : Matrix (Fin a) (Fin b) R), op (op M) = M)
    (hop_add : ∀ {a b} (A B : Matrix (Fin a) (Fin b) R), op (A + B) = op A + op B)
    (Ψ : Matrix (Fin m) (Fin n) R)
    (hop_mul : ∀ A B : S m n, op (toM (A * B)) = op (toM B) * Ψ * op (toM A))
    (toM_mul : ∀ X Y : S n m, toM (X * Y) = toM X * Ψ * toM Y) : S m n ≃+* (S n m)ᵐᵒᵖ where
  toFun A := MulOpposite.op (mk (op (toM A)))
  invFun B := mk (op (toM B.unop))
  left_inv A := ext_fn (by dsimp only; rw [toM_mk, MulOpposite.unop_op, toM_mk, hop_inv])
  right_inv B := MulOpposite.unop_injective (ext_fn (by
    dsimp only; rw [MulOpposite.unop_op, toM_mk, toM_mk, hop_inv]))
  map_add' A B := MulOpposite.unop_injective (ext_fn (by
    simp only [MulOpposite.unop_op, MulOpposite.unop_add, toM_add, toM_mk, hop_add]))
  map_mul' A B := MulOpposite.unop_injective (ext_fn (by
    simp only [MulOpposite.unop_op, MulOpposite.unop_mul, toM_mul, toM_mk, hop_mul]))

section TransposeAntiEquivs
variable {m n : ℕ} {R : Type*} [CommRing R]

/-- Transpose anti-isomorphism `NonSquareRing m n R ≃+* (NonSquareRing n m R)ᵐᵒᵖ`. -/
def transposeAntiEquiv : NonSquareRing m n R ≃+* (NonSquareRing n m R)ᵐᵒᵖ :=
  mkMatrixAntiEquiv NonSquareRing.toMatrix NonSquareRing.mk (fun h ↦ NonSquareRing.ext h)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) Matrix.transpose transpose_transpose transpose_add
    (bridgeLeft m n R)
    (fun A B ↦ by rw [NonSquareRing.toMatrix_mul, transpose_dkStp, dkStp_eq_mul_bridgeLeft_mul])
    (fun X Y ↦ dkStp_eq_mul_bridgeLeft_mul X.toMatrix Y.toMatrix)
@[simp, grind =] theorem transposeAntiEquiv_apply (A : NonSquareRing m n R) :
    transposeAntiEquiv A = MulOpposite.op ⟨A.toMatrixᵀ⟩ := by rfl
@[simp, grind =] theorem transposeAntiEquiv_symm_apply (B : (NonSquareRing n m R)ᵐᵒᵖ) :
    (transposeAntiEquiv.symm B).toMatrix = B.unop.toMatrixᵀ := by rfl

/-- Transpose anti-isomorphism `RightNonSquareRing m n R ≃+* (RightNonSquareRing n m R)ᵐᵒᵖ`. -/
def rightTransposeAntiEquiv : RightNonSquareRing m n R ≃+* (RightNonSquareRing n m R)ᵐᵒᵖ :=
  mkMatrixAntiEquiv RightNonSquareRing.toMatrix RightNonSquareRing.mk
    (fun h ↦ RightNonSquareRing.ext h) (fun _ ↦ rfl) (fun _ _ ↦ rfl) Matrix.transpose
    transpose_transpose transpose_add (bridgeRight m n R)
    (fun A B ↦ by
      rw [RightNonSquareRing.toMatrix_mul, transpose_rightDkStp, rightDkStp_eq_mul_bridgeRight_mul])
    (fun X Y ↦ rightDkStp_eq_mul_bridgeRight_mul X.toMatrix Y.toMatrix)
@[simp, grind =] theorem rightTransposeAntiEquiv_apply (A : RightNonSquareRing m n R) :
    rightTransposeAntiEquiv A = MulOpposite.op ⟨A.toMatrixᵀ⟩ := by rfl
@[simp, grind =] theorem rightTransposeAntiEquiv_symm_apply (B : (RightNonSquareRing n m R)ᵐᵒᵖ) :
    (rightTransposeAntiEquiv.symm B).toMatrix = B.unop.toMatrixᵀ := by rfl

/-- Transpose anti-isomorphism
`WeightedNonSquareRing w m n ≃+* (WeightedNonSquareRing w n m)ᵐᵒᵖ`. -/
def weightedTransposeAntiEquiv (w : WeightFamily R) :
    WeightedNonSquareRing w m n ≃+* (WeightedNonSquareRing w n m)ᵐᵒᵖ :=
  mkMatrixAntiEquiv WeightedNonSquareRing.toMatrix WeightedNonSquareRing.mk
    (fun h ↦ WeightedNonSquareRing.ext h) (fun _ ↦ rfl) (fun _ _ ↦ rfl) Matrix.transpose
    transpose_transpose transpose_add (weightedBridgeLeft w m n)
    (fun A B ↦ by
      rw [WeightedNonSquareRing.toMatrix_mul, transpose_weightedDkStp,
        weightedDkStp_eq_mul_weightedBridgeLeft_mul])
    (fun X Y ↦ weightedDkStp_eq_mul_weightedBridgeLeft_mul w X.toMatrix Y.toMatrix)
@[simp, grind =] theorem weightedTransposeAntiEquiv_apply (w : WeightFamily R)
    (A : WeightedNonSquareRing w m n) :
    weightedTransposeAntiEquiv w A = MulOpposite.op ⟨A.toMatrixᵀ⟩ := by rfl
@[simp, grind =] theorem weightedTransposeAntiEquiv_symm_apply (w : WeightFamily R)
    (B : (WeightedNonSquareRing w n m)ᵐᵒᵖ) :
    ((weightedTransposeAntiEquiv w).symm B).toMatrix = B.unop.toMatrixᵀ := by rfl

/-- Transpose anti-isomorphism
`WeightedRightNonSquareRing w m n ≃+* (WeightedRightNonSquareRing w n m)ᵐᵒᵖ`. -/
def weightedRightTransposeAntiEquiv (w : WeightFamily R) :
    WeightedRightNonSquareRing w m n ≃+* (WeightedRightNonSquareRing w n m)ᵐᵒᵖ :=
  mkMatrixAntiEquiv WeightedRightNonSquareRing.toMatrix WeightedRightNonSquareRing.mk
    (fun h ↦ WeightedRightNonSquareRing.ext h) (fun _ ↦ rfl) (fun _ _ ↦ rfl) Matrix.transpose
    transpose_transpose transpose_add (weightedBridgeRight w m n)
    (fun A B ↦ by
      rw [WeightedRightNonSquareRing.toMatrix_mul, transpose_weightedRightDkStp,
        weightedRightDkStp_eq_mul_weightedBridgeRight_mul])
    (fun X Y ↦ weightedRightDkStp_eq_mul_weightedBridgeRight_mul w X.toMatrix Y.toMatrix)
@[simp, grind =] theorem weightedRightTransposeAntiEquiv_apply (w : WeightFamily R)
    (A : WeightedRightNonSquareRing w m n) :
    weightedRightTransposeAntiEquiv w A = MulOpposite.op ⟨A.toMatrixᵀ⟩ := by rfl
@[simp, grind =] theorem weightedRightTransposeAntiEquiv_symm_apply (w : WeightFamily R)
    (B : (WeightedRightNonSquareRing w n m)ᵐᵒᵖ) :
    ((weightedRightTransposeAntiEquiv w).symm B).toMatrix = B.unop.toMatrixᵀ := by rfl

end TransposeAntiEquivs

section ConjTransposeAntiEquivs
variable {m n : ℕ} {R : Type*} [CommRing R] [StarRing R]

/-- Conjugate-transpose anti-isomorphism
`NonSquareRing m n R ≃+* (NonSquareRing n m R)ᵐᵒᵖ` (in particular over `ℂ`). -/
def conjTransposeAntiEquiv : NonSquareRing m n R ≃+* (NonSquareRing n m R)ᵐᵒᵖ :=
  mkMatrixAntiEquiv NonSquareRing.toMatrix NonSquareRing.mk (fun h ↦ NonSquareRing.ext h)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) Matrix.conjTranspose conjTranspose_conjTranspose
    conjTranspose_add (bridgeLeft m n R)
    (fun A B ↦ by
      rw [NonSquareRing.toMatrix_mul, conjTranspose_dkStp, dkStp_eq_mul_bridgeLeft_mul])
    (fun X Y ↦ dkStp_eq_mul_bridgeLeft_mul X.toMatrix Y.toMatrix)
@[simp, grind =] theorem conjTransposeAntiEquiv_apply (A : NonSquareRing m n R) :
    conjTransposeAntiEquiv A = MulOpposite.op ⟨A.toMatrixᴴ⟩ := by rfl
@[simp, grind =] theorem conjTransposeAntiEquiv_symm_apply (B : (NonSquareRing n m R)ᵐᵒᵖ) :
    (conjTransposeAntiEquiv.symm B).toMatrix = B.unop.toMatrixᴴ := by rfl

/-- Conjugate-transpose anti-isomorphism
`RightNonSquareRing m n R ≃+* (RightNonSquareRing n m R)ᵐᵒᵖ`. -/
def rightConjTransposeAntiEquiv :
    RightNonSquareRing m n R ≃+* (RightNonSquareRing n m R)ᵐᵒᵖ :=
  mkMatrixAntiEquiv RightNonSquareRing.toMatrix RightNonSquareRing.mk
    (fun h ↦ RightNonSquareRing.ext h) (fun _ ↦ rfl) (fun _ _ ↦ rfl) Matrix.conjTranspose
    conjTranspose_conjTranspose conjTranspose_add (bridgeRight m n R)
    (fun A B ↦ by
      rw [RightNonSquareRing.toMatrix_mul, conjTranspose_rightDkStp,
        rightDkStp_eq_mul_bridgeRight_mul])
    (fun X Y ↦ rightDkStp_eq_mul_bridgeRight_mul X.toMatrix Y.toMatrix)
@[simp, grind =] theorem rightConjTransposeAntiEquiv_apply (A : RightNonSquareRing m n R) :
    rightConjTransposeAntiEquiv A = MulOpposite.op ⟨A.toMatrixᴴ⟩ := by rfl
@[simp, grind =] theorem rightConjTransposeAntiEquiv_symm_apply
    (B : (RightNonSquareRing n m R)ᵐᵒᵖ) :
    (rightConjTransposeAntiEquiv.symm B).toMatrix = B.unop.toMatrixᴴ := by rfl

/-- Conjugate-transpose anti-isomorphism on `WeightedNonSquareRing w m n` for star-invariant
weights. -/
def weightedConjTransposeAntiEquiv {w : WeightFamily R}
    (hw : ∀ k i, star (w.vec k i) = w.vec k i) :
    WeightedNonSquareRing w m n ≃+* (WeightedNonSquareRing w n m)ᵐᵒᵖ :=
  mkMatrixAntiEquiv WeightedNonSquareRing.toMatrix WeightedNonSquareRing.mk
    (fun h ↦ WeightedNonSquareRing.ext h) (fun _ ↦ rfl) (fun _ _ ↦ rfl) Matrix.conjTranspose
    conjTranspose_conjTranspose conjTranspose_add (weightedBridgeLeft w m n)
    (fun A B ↦ by
      rw [WeightedNonSquareRing.toMatrix_mul, conjTranspose_weightedDkStp hw,
        weightedDkStp_eq_mul_weightedBridgeLeft_mul])
    (fun X Y ↦ weightedDkStp_eq_mul_weightedBridgeLeft_mul w X.toMatrix Y.toMatrix)
@[simp, grind =] theorem weightedConjTransposeAntiEquiv_apply {w : WeightFamily R}
    (hw : ∀ k i, star (w.vec k i) = w.vec k i) (A : WeightedNonSquareRing w m n) :
    weightedConjTransposeAntiEquiv hw A = MulOpposite.op ⟨A.toMatrixᴴ⟩ := by rfl
@[simp, grind =] theorem weightedConjTransposeAntiEquiv_symm_apply {w : WeightFamily R}
    (hw : ∀ k i, star (w.vec k i) = w.vec k i) (B : (WeightedNonSquareRing w n m)ᵐᵒᵖ) :
    ((weightedConjTransposeAntiEquiv hw).symm B).toMatrix = B.unop.toMatrixᴴ := by rfl

/-- Conjugate-transpose anti-isomorphism on `WeightedRightNonSquareRing w m n` for star-invariant
weights. -/
def weightedRightConjTransposeAntiEquiv {w : WeightFamily R}
    (hw : ∀ k i, star (w.vec k i) = w.vec k i) :
    WeightedRightNonSquareRing w m n ≃+* (WeightedRightNonSquareRing w n m)ᵐᵒᵖ :=
  mkMatrixAntiEquiv WeightedRightNonSquareRing.toMatrix WeightedRightNonSquareRing.mk
    (fun h ↦ WeightedRightNonSquareRing.ext h) (fun _ ↦ rfl) (fun _ _ ↦ rfl) Matrix.conjTranspose
    conjTranspose_conjTranspose conjTranspose_add (weightedBridgeRight w m n)
    (fun A B ↦ by
      rw [WeightedRightNonSquareRing.toMatrix_mul, conjTranspose_weightedRightDkStp hw,
        weightedRightDkStp_eq_mul_weightedBridgeRight_mul])
    (fun X Y ↦ weightedRightDkStp_eq_mul_weightedBridgeRight_mul w X.toMatrix Y.toMatrix)
@[simp, grind =] theorem weightedRightConjTransposeAntiEquiv_apply {w : WeightFamily R}
    (hw : ∀ k i, star (w.vec k i) = w.vec k i) (A : WeightedRightNonSquareRing w m n) :
    weightedRightConjTransposeAntiEquiv hw A = MulOpposite.op ⟨A.toMatrixᴴ⟩ := by rfl
@[simp, grind =] theorem weightedRightConjTransposeAntiEquiv_symm_apply {w : WeightFamily R}
    (hw : ∀ k i, star (w.vec k i) = w.vec k i) (B : (WeightedRightNonSquareRing w n m)ᵐᵒᵖ) :
    ((weightedRightConjTransposeAntiEquiv hw).symm B).toMatrix = B.unop.toMatrixᴴ := by rfl

end ConjTransposeAntiEquivs

end AntiIsomorphisms

/-! ### 4. Erratum disproofs for transpose and conjugate-transpose claims -/

section ErrataDisproofs

private lemma bridgeLeft_two_one_apply {R : Type*} [Semiring R] (i : Fin 2) :
    bridgeLeft 2 1 R i 0 = 1 := by
  rw [bridgeLeft_apply_eq_card]
  have hcard : (Finset.univ.filter fun r : Fin (Nat.lcm 2 1) ↦
      r.1 / (Nat.lcm 2 1 / 2) = i.1 ∧ r.1 / (Nat.lcm 2 1 / 1) = (0 : Fin 1).1).card = 1 := by
    fin_cases i <;> decide
  rw [hcard, Nat.cast_one]

private lemma bridgeLeft_one_two_apply {R : Type*} [CommSemiring R] (j : Fin 2) :
    bridgeLeft 1 2 R 0 j = 1 := by
  rw [← transpose_bridgeLeft (R := R) 2 1, transpose_apply, bridgeLeft_two_one_apply]

/-- Counterexample showing `A ↦ Aᵀ` is not a ring homomorphism
`NonSquareRing 1 2 ℝ → NonSquareRing 2 1 ℝ`. -/
theorem exists_transpose_dkStp_ne :
    ∃ A B : NonSquareRing 1 2 ℝ,
      (A * B).toMatrixᵀ ≠ (⟨A.toMatrixᵀ⟩ * ⟨B.toMatrixᵀ⟩ : NonSquareRing 2 1 ℝ).toMatrix := by
  refine ⟨⟨!![1, 0]⟩, ⟨!![0, 1]⟩, fun h ↦ ?_⟩
  have h00 := congrFun (congrFun h 0) 0
  simp only [NonSquareRing.toMatrix_mul, dkStp_eq_mul_bridgeLeft_mul, transpose_apply,
    Matrix.mul_apply, Fin.sum_univ_one, Fin.sum_univ_two, bridgeLeft_two_one_apply,
    bridgeLeft_one_two_apply] at h00
  norm_num at h00

/-- Counterexample showing `A ↦ Aᴴ` is not a ring homomorphism
`NonSquareRing 1 2 ℂ → NonSquareRing 2 1 ℂ`. -/
theorem exists_conjTranspose_dkStp_ne :
    ∃ A B : NonSquareRing 1 2 ℂ,
      (A * B).toMatrixᴴ ≠ (⟨A.toMatrixᴴ⟩ * ⟨B.toMatrixᴴ⟩ : NonSquareRing 2 1 ℂ).toMatrix := by
  refine ⟨⟨!![1, 0]⟩, ⟨!![0, 1]⟩, fun h ↦ ?_⟩
  have h00 := congrFun (congrFun h 0) 0
  simp only [NonSquareRing.toMatrix_mul, dkStp_eq_mul_bridgeLeft_mul, conjTranspose_apply,
    Matrix.mul_apply, Fin.sum_univ_one, Fin.sum_univ_two, bridgeLeft_two_one_apply,
    bridgeLeft_one_two_apply] at h00
  norm_num at h00

/-- Counterexample showing `A ↦ Aᵀ` is not a ring homomorphism even in the square case `m = n = 2`.
-/
theorem exists_transpose_dkStp_ne_square :
    ∃ A B : NonSquareRing 2 2 ℝ,
      (A * B).toMatrixᵀ ≠ (⟨A.toMatrixᵀ⟩ * ⟨B.toMatrixᵀ⟩ : NonSquareRing 2 2 ℝ).toMatrix := by
  refine ⟨⟨!![0, 1; 0, 0]⟩, ⟨!![0, 0; 0, 1]⟩, fun h ↦ ?_⟩
  have h10 := congrFun (congrFun h 1) 0
  simp only [NonSquareRing.toMatrix_mul, dkStp_eq_mul_bridgeLeft_mul, bridgeLeft_self,
    Matrix.mul_one, transpose_apply, Matrix.mul_apply, Fin.sum_univ_two] at h10
  norm_num at h10

private lemma bridgeRight_two_one_apply {R : Type*} [Semiring R] (i : Fin 2) :
    bridgeRight 2 1 R i 0 = 1 := by
  rw [bridgeRight_def, weightedBridgeRight_apply]
  let r₀ : Fin (Nat.lcm 2 1 / 2 * 2) := ⟨i.1, by fin_cases i <;> decide⟩
  rw [Finset.sum_eq_single r₀]
  · have h1 : r₀.modNat = i := by fin_cases i <;> ext <;> decide
    have h2 : (Fin.cast (lcm_div_mul_eq 2 1) r₀).modNat = (0 : Fin 1) := by
      fin_cases i <;> ext <;> decide
    simp [h1, h2]
  · intro r _ hr
    have hne : r.modNat ≠ i := fun h ↦ hr (by
      ext; have hv : (r.modNat : ℕ) = i.1 := congrArg Fin.val h
      have hlt : r.1 < 2 := by simpa using r.isLt
      simpa [r₀, Fin.modNat, Nat.mod_eq_of_lt hlt] using hv)
    simp [hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma bridgeRight_one_two_apply {R : Type*} [CommSemiring R] (j : Fin 2) :
    bridgeRight 1 2 R 0 j = 1 := by
  rw [← transpose_bridgeRight (R := R) 2 1, transpose_apply, bridgeRight_two_one_apply]

/-- Counterexample showing `A ↦ Aᵀ` is not a ring homomorphism
`RightNonSquareRing 1 2 ℝ → RightNonSquareRing 2 1 ℝ`. -/
theorem exists_transpose_rightDkStp_ne :
    ∃ A B : RightNonSquareRing 1 2 ℝ,
      (A * B).toMatrixᵀ ≠
        (⟨A.toMatrixᵀ⟩ * ⟨B.toMatrixᵀ⟩ : RightNonSquareRing 2 1 ℝ).toMatrix := by
  refine ⟨⟨!![1, 0]⟩, ⟨!![0, 1]⟩, fun h ↦ ?_⟩
  have h00 := congrFun (congrFun h 0) 0
  simp only [RightNonSquareRing.toMatrix_mul, rightDkStp_eq_mul_bridgeRight_mul, transpose_apply,
    Matrix.mul_apply, Fin.sum_univ_one, Fin.sum_univ_two, bridgeRight_two_one_apply,
    bridgeRight_one_two_apply] at h00
  norm_num at h00

/-- Counterexample showing `A ↦ Aᵀ` is not a ring homomorphism on
`WeightedNonSquareRing w 1 2` for any positive real weight family. -/
theorem exists_transpose_weightedDkStp_ne {w : WeightFamily ℝ} (hw : IsPositiveWeightFamily w) :
    ∃ A B : WeightedNonSquareRing w 1 2,
      (A * B).toMatrixᵀ ≠
        (⟨A.toMatrixᵀ⟩ * ⟨B.toMatrixᵀ⟩ : WeightedNonSquareRing w 2 1).toMatrix := by
  refine ⟨⟨!![1, 0]⟩, ⟨!![0, 1]⟩, fun h ↦ ?_⟩
  have h00 := congrFun (congrFun h 0) 0
  simp only [WeightedNonSquareRing.toMatrix_mul, weightedDkStp_eq_mul_weightedBridgeLeft_mul,
    transpose_apply, Matrix.mul_apply, Fin.sum_univ_one, Fin.sum_univ_two] at h00
  rw [← transpose_weightedBridgeLeft w 2 1] at h00
  simp only [transpose_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    one_mul, mul_one, zero_mul, add_zero, zero_add, mul_zero] at h00
  have hpos : 0 < weightedBridgeLeft w 2 1 1 0 := by
    rw [weightedBridgeLeft_apply]
    let r₀ : Fin (2 * (Nat.lcm 2 1 / 2)) := ⟨1, by decide⟩
    refine Finset.sum_pos' (fun _ _ ↦ ?_) ⟨r₀, Finset.mem_univ r₀, ?_⟩
    · split_ifs <;> first | exact mul_nonneg (hw.pos _).le (hw.pos _).le | simp
    · have h1 : r₀.divNat = (1 : Fin 2) := by ext; decide
      have h2 : (Fin.cast (lcm_mul_div_eq 2 1) r₀).divNat = (0 : Fin 1) := by ext; decide
      rw [ite_eq_left_iff.mpr fun h ↦ (h h1).elim, ite_eq_left_iff.mpr fun h ↦ (h h2).elim]
      exact mul_pos (hw.pos _) (hw.pos _)
  exact hpos.ne' h00.symm

/-- Counterexample showing `A ↦ Aᵀ` is not a ring homomorphism on
`WeightedRightNonSquareRing w 1 2` for any positive real weight family. -/
theorem exists_transpose_weightedRightDkStp_ne {w : WeightFamily ℝ}
    (hw : IsPositiveWeightFamily w) :
    ∃ A B : WeightedRightNonSquareRing w 1 2,
      (A * B).toMatrixᵀ ≠
        (⟨A.toMatrixᵀ⟩ * ⟨B.toMatrixᵀ⟩ : WeightedRightNonSquareRing w 2 1).toMatrix := by
  refine ⟨⟨!![1, 0]⟩, ⟨!![0, 1]⟩, fun h ↦ ?_⟩
  have h00 := congrFun (congrFun h 0) 0
  simp only [WeightedRightNonSquareRing.toMatrix_mul,
    weightedRightDkStp_eq_mul_weightedBridgeRight_mul, transpose_apply, Matrix.mul_apply,
    Fin.sum_univ_one, Fin.sum_univ_two] at h00
  rw [← transpose_weightedBridgeRight w 2 1] at h00
  simp only [transpose_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    one_mul, mul_one, zero_mul, add_zero, zero_add, mul_zero] at h00
  have hpos : 0 < weightedBridgeRight w 2 1 1 0 := by
    rw [weightedBridgeRight_apply]
    let r₀ : Fin (Nat.lcm 2 1 / 2 * 2) := ⟨1, by decide⟩
    refine Finset.sum_pos' (fun _ _ ↦ ?_) ⟨r₀, Finset.mem_univ r₀, ?_⟩
    · split_ifs <;> first | exact mul_nonneg (hw.pos _).le (hw.pos _).le | simp
    · have h1 : r₀.modNat = (1 : Fin 2) := by ext; decide
      have h2 : (Fin.cast (lcm_div_mul_eq 2 1) r₀).modNat = (0 : Fin 1) := by ext; decide
      rw [ite_eq_left_iff.mpr fun h ↦ (h h1).elim, ite_eq_left_iff.mpr fun h ↦ (h h2).elim]
      exact mul_pos (hw.pos _) (hw.pos _)
  exact hpos.ne' h00.symm

private lemma exists_left_annihilator_of_lt {F : Type*} [Field F] {m n : ℕ} (hm : 1 ≤ m)
    (hmn : m < n) (Ψ : Matrix (Fin n) (Fin m) F) :
    ∃ A : Matrix (Fin m) (Fin n) F, A ≠ 0 ∧ ∀ B : Matrix (Fin m) (Fin n) F, A * Ψ * B = 0 := by
  have hlt : Module.finrank F (Fin m → F) < Module.finrank F (Fin n → F) := by
    simpa [Module.finrank_fin_fun] using hmn
  obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := Matrix.mulVecLin Ψᵀ) hlt)
  have hv_mul : v ᵥ* Ψ = 0 := by rw [← mulVec_transpose]; exact LinearMap.mem_ker.mp hv_ker
  let A : Matrix (Fin m) (Fin n) F := Matrix.of fun i j ↦ if i = ⟨0, hm⟩ then v j else 0
  refine ⟨A, ?_, fun B ↦ ?_⟩
  · intro hA; apply hv_ne; ext j; simpa [A] using congrFun (congrFun hA ⟨0, hm⟩) j
  · have hAΨ : A * Ψ = 0 := by
      ext i k; rw [Matrix.mul_apply, Matrix.zero_apply]
      by_cases hi : i = ⟨0, hm⟩
      · simpa [A, hi, vecMul, dotProduct] using congrFun hv_mul k
      · simp [A, hi]
    rw [hAΨ, Matrix.zero_mul]

private lemma isEmpty_bridge_equiv_of_lt {F : Type*} [Field F] {m n : ℕ} (hm : 1 ≤ m)
    (hmn : m < n) {S₁ S₂ : Type*} [NonUnitalRing S₁] [NonUnitalRing S₂]
    (toM₁ : S₁ → Matrix (Fin m) (Fin n) F) (mk₁ : Matrix (Fin m) (Fin n) F → S₁)
    (toM₂ : S₂ → Matrix (Fin n) (Fin m) F) (mk₂ : Matrix (Fin n) (Fin m) F → S₂)
    (ext₁ : ∀ {A B : S₁}, toM₁ A = toM₁ B → A = B)
    (ext₂ : ∀ {C D : S₂}, toM₂ C = toM₂ D → C = D)
    (hmk₁ : ∀ M, toM₁ (mk₁ M) = M) (hmk₂ : ∀ M, toM₂ (mk₂ M) = M)
    (hzero₁ : toM₁ 0 = 0) (hzero₂ : toM₂ 0 = 0)
    (Ψ : Matrix (Fin n) (Fin m) F) (hmul₁ : ∀ A B : S₁, toM₁ (A * B) = toM₁ A * Ψ * toM₁ B)
    (hmul₂ : ∀ C D : S₂, toM₂ (C * D) = toM₂ C * Ψᵀ * toM₂ D) (hΨ : IsUnit (Ψᵀ * Ψ)) :
    IsEmpty (S₁ ≃+* S₂) := by
  refine ⟨fun φ ↦ ?_⟩
  obtain ⟨A, hAne, hAann⟩ := exists_left_annihilator_of_lt hm hmn Ψ
  have hC : ∀ D : S₂, φ (mk₁ A) * D = 0 := fun D ↦ by
    have h0 : mk₁ A * φ.symm D = 0 := ext₁ (by rw [hmul₁, hmk₁, hzero₁]; exact hAann _)
    calc φ (mk₁ A) * D = φ (mk₁ A * φ.symm D) := by rw [map_mul, φ.apply_symm_apply]
      _ = 0 := by rw [h0, map_zero]
  obtain ⟨u, hu⟩ := hΨ
  have h1 : toM₂ (φ (mk₁ A)) * u.val = 0 := by
    have hmul := congrArg toM₂ (hC (mk₂ Ψ))
    rwa [hmul₂, hmk₂, hzero₂, Matrix.mul_assoc, ← hu] at hmul
  have hzero : toM₂ (φ (mk₁ A)) = 0 := by
    calc toM₂ (φ (mk₁ A))
        = toM₂ (φ (mk₁ A)) * (u.val * (u⁻¹).val) := by
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
      _ = (toM₂ (φ (mk₁ A)) * u.val) * (u⁻¹).val := (Matrix.mul_assoc _ _ _).symm
      _ = 0 := by rw [h1, Matrix.zero_mul]
  have hA0 : mk₁ A = 0 := φ.injective ((ext₂ (hzero.trans hzero₂.symm)).trans (map_zero φ).symm)
  exact hAne (by rw [← hmk₁ A, hA0, hzero₁])

private lemma isEmpty_bridgeLeft_equiv_of_lt {F : Type*} [Field F] [CharZero F] {m n : ℕ}
    (hm : 1 ≤ m) (hmn : m < n) : IsEmpty (NonSquareRing m n F ≃+* NonSquareRing n m F) := by
  have : NeZero m := ⟨by omega⟩; have : NeZero n := ⟨by omega⟩
  exact isEmpty_bridge_equiv_of_lt hm hmn NonSquareRing.toMatrix NonSquareRing.mk
    NonSquareRing.toMatrix NonSquareRing.mk (fun h ↦ NonSquareRing.ext h)
    (fun h ↦ NonSquareRing.ext h) (fun _ ↦ rfl) (fun _ ↦ rfl) rfl rfl (bridgeLeft n m F)
    (fun A B ↦ dkStp_eq_mul_bridgeLeft_mul A.toMatrix B.toMatrix)
    (fun C D ↦ by rw [NonSquareRing.toMatrix_mul, dkStp_eq_mul_bridgeLeft_mul,
      transpose_bridgeLeft])
    (by rw [transpose_bridgeLeft]; exact isUnit_bridgeLeft_mul_self_of_le (F := F) hmn.le)

/-- Non-existence of a ring isomorphism `NonSquareRing m n F ≃+* NonSquareRing n m F` whenever
`1 ≤ m`, `1 ≤ n`, `m ≠ n` over a characteristic-zero field `F`. -/
theorem isEmpty_ringEquiv_transpose {F : Type*} [Field F] [CharZero F] {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hne : m ≠ n) :
    IsEmpty (NonSquareRing m n F ≃+* NonSquareRing n m F) := by
  rcases lt_or_gt_of_ne hne with hmn | hnm
  · exact isEmpty_bridgeLeft_equiv_of_lt hm hmn
  · exact ⟨fun φ ↦ (isEmpty_bridgeLeft_equiv_of_lt hn hnm).false φ.symm⟩

/-- Real specialization of `isEmpty_ringEquiv_transpose`. -/
theorem isEmpty_ringEquiv_transpose_real {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hne : m ≠ n) :
    IsEmpty (NonSquareRing m n ℝ ≃+* NonSquareRing n m ℝ) :=
  isEmpty_ringEquiv_transpose hm hn hne

/-- Complex specialization of `isEmpty_ringEquiv_transpose`. -/
theorem isEmpty_ringEquiv_transpose_complex {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hne : m ≠ n) :
    IsEmpty (NonSquareRing m n ℂ ≃+* NonSquareRing n m ℂ) :=
  isEmpty_ringEquiv_transpose hm hn hne

private lemma isEmpty_weightedBridgeLeft_equiv_of_lt {w : WeightFamily ℝ}
    (hw : IsPositiveWeightFamily w) {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    IsEmpty (WeightedNonSquareRing w m n ≃+* WeightedNonSquareRing w n m) := by
  have : NeZero m := ⟨by omega⟩; have : NeZero n := ⟨by omega⟩
  exact isEmpty_bridge_equiv_of_lt hm hmn WeightedNonSquareRing.toMatrix WeightedNonSquareRing.mk
    WeightedNonSquareRing.toMatrix WeightedNonSquareRing.mk
    (fun h ↦ WeightedNonSquareRing.ext h) (fun h ↦ WeightedNonSquareRing.ext h)
    (fun _ ↦ rfl) (fun _ ↦ rfl) rfl rfl (weightedBridgeLeft w n m)
    (fun A B ↦ weightedDkStp_eq_mul_weightedBridgeLeft_mul w A.toMatrix B.toMatrix)
    (fun C D ↦ by rw [WeightedNonSquareRing.toMatrix_mul,
      weightedDkStp_eq_mul_weightedBridgeLeft_mul, transpose_weightedBridgeLeft])
    (by rw [transpose_weightedBridgeLeft]; exact isUnit_weightedBridgeLeft_mul_self_of_le hw hmn.le)

/-- Non-existence of a ring isomorphism
`WeightedNonSquareRing w m n ≃+* WeightedNonSquareRing w n m` for positive real weights whenever
`1 ≤ m`, `1 ≤ n`, `m ≠ n`. -/
theorem isEmpty_weightedRingEquiv_transpose {w : WeightFamily ℝ} (hw : IsPositiveWeightFamily w)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hne : m ≠ n) :
    IsEmpty (WeightedNonSquareRing w m n ≃+* WeightedNonSquareRing w n m) := by
  rcases lt_or_gt_of_ne hne with hmn | hnm
  · exact isEmpty_weightedBridgeLeft_equiv_of_lt hw hm hmn
  · exact ⟨fun φ ↦ (isEmpty_weightedBridgeLeft_equiv_of_lt hw hn hnm).false φ.symm⟩

/-- Non-existence of a ring isomorphism `RightNonSquareRing 1 n F ≃+* RightNonSquareRing n 1 F`
for `1 < n` over any characteristic-zero field `F`. -/
theorem isEmpty_rightRingEquiv_transpose_one {F : Type*} [Field F] [CharZero F] {n : ℕ}
    (hn : 1 < n) : IsEmpty (RightNonSquareRing 1 n F ≃+* RightNonSquareRing n 1 F) := by
  have hbr1n : bridgeRight 1 n F = onesMat 1 n F := by
    ext i j
    rw [Fin.eq_zero i, bridgeRight_def, weightedBridgeRight_apply, onesMat_apply]
    have h1 : Nat.lcm 1 n / 1 * 1 = n := by simp
    rw [← (finCongr h1.symm).sum_comp, Finset.sum_eq_single j]
    · simp [Fin.modNat, Nat.mod_eq_of_lt j.isLt, Nat.mod_one]
    · intro r _ hr
      have hrc : (Fin.cast (lcm_div_mul_eq 1 n) (finCongr h1.symm r)).modNat = r := by
        ext; simp [Fin.modNat, Nat.mod_eq_of_lt r.isLt]
      have hrj : (Fin.cast (lcm_div_mul_eq 1 n) (finCongr h1.symm r)).modNat ≠ j := by
        rw [hrc]; exact hr
      rw [ite_eq_right_iff.mpr fun h ↦ (hrj h).elim, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hbrn1 : bridgeRight n 1 F = onesMat n 1 F := by
    rw [← transpose_bridgeRight (R := F) 1 n, hbr1n, transpose_onesMat]
  have h11 : onesMat 1 1 F = 1 := by
    ext i j; simp [Fin.eq_zero i, Fin.eq_zero j, Matrix.one_apply]
  have hunit : IsUnit ((bridgeRight n 1 F)ᵀ * bridgeRight n 1 F) := by
    rw [transpose_bridgeRight, hbr1n, hbrn1, onesMat_mul_onesMat, h11]
    have hne : (n : F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    refine ⟨⟨(n : F) • 1, (n : F)⁻¹ • 1, ?_, ?_⟩, rfl⟩ <;>
      · ext i j; simp [Fin.eq_zero i, Fin.eq_zero j, Matrix.mul_apply, Matrix.one_apply, hne]
  exact isEmpty_bridge_equiv_of_lt le_rfl hn RightNonSquareRing.toMatrix RightNonSquareRing.mk
    RightNonSquareRing.toMatrix RightNonSquareRing.mk (fun h ↦ RightNonSquareRing.ext h)
    (fun h ↦ RightNonSquareRing.ext h) (fun _ ↦ rfl) (fun _ ↦ rfl) rfl rfl (bridgeRight n 1 F)
    (fun A B ↦ rightDkStp_eq_mul_bridgeRight_mul A.toMatrix B.toMatrix)
    (fun C D ↦ by rw [RightNonSquareRing.toMatrix_mul, rightDkStp_eq_mul_bridgeRight_mul,
      transpose_bridgeRight]) hunit

end ErrataDisproofs

end Papers.arxiv_2305_19794

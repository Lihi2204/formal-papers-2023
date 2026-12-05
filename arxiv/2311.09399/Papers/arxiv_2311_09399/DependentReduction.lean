module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Dmitry Krachun and Fedor Petrov,
"Tight lower bound on |A+\lambda A| for algebraic integer \lambda",
arXiv:2311.09399 (v1), https://arxiv.org/abs/2311.09399.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2311_09399/README.md.
-/

public import Papers.arxiv_2311_09399.LinearReductions
public import Papers.arxiv_2311_09399.DenseBox
public import PaperLib.Combinatorics.Additive.GeneralizedProgression.Basic
public import PaperLib.Combinatorics.Additive.SumOfDilates.Conjectures

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Charpoly.Quotient

/-!
# Special Case `det (1 + T) = 0` and Case 1 Dependent Krylov Orbit Reduction

Formalization of two components in the induction step of Theorem 1 of Krachun and Petrov
(`arXiv:2311.09399v1`): the torsion-free Cauchy–Davenport lower bound when `det (1 + T) = 0`,
companion operators and finite sets of proper monic integer divisors of `T.charpoly`, and the
Case 1 reduction when the Krylov orbit of a long progression step is linearly dependent over `ℚ`.
All results are proved under standard Lean axioms.

## Main declarations

* `lower_bound_of_det_one_add_eq_zero`: asymptotic lower bound when `det (intEndToReal T_ℤ) ≠ 0`
  and `det (intEndToReal (1 + T_ℤ)) = 0`.
* `companionPolyEnd`, `companionPolyEnd_def`, `companionPolyEnd_apply`,
  `companionPolyEnd_single_of_lt`, `companionPolyEnd_single_last`, `charpoly_companionPolyEnd`,
  `circDilateExpansion_le_companionPolyEnd`: companion integer operator of a monic integer
  polynomial and its characteristic polynomial and expansion bound.
* `monicIntDivisors`, `monicIntDivisors_def`, `mem_monicIntDivisors_of_dvd`,
  `mem_monicIntDivisors_spec`: finite set of proper monic integer divisors of a monic integer
  polynomial.
* `case1_dependent_krylov_lower_bound`: inductive lower bound when a proper centered progression
  containing a dense subset `A'` has a long step whose Krylov orbit is linearly dependent over `ℚ`.

## Source correspondence

`arXiv:2311.09399v1`: Section 3.3, Case `det (1 + T) = 0` and Case 1 (linearly dependent Krylov
orbit).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_09399

open AddCommGroup Polynomial
open scoped Pointwise nonZeroDivisors

/-! ### 1. Special Case `det (1 + T_ℝ) = 0` -/

section DetOneAddZero

private lemma injective_of_det_ne_zero {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {T : Module.End K V} (hdet : LinearMap.det T ≠ 0) :
    Function.Injective T := by
  obtain ⟨u, rfl⟩ := (LinearMap.isUnit_iff_isUnit_det T).mpr (Ne.isUnit hdet)
  intro x y h
  have := congrArg (↑u⁻¹ : Module.End K V) h
  simpa [← mul_apply_eq_comp, one_apply_eq_self] using this

private lemma X_add_one_dvd_charpoly_of_det_one_add_eq_zero {d : ℕ}
    (T_ℤ : Module.End ℤ (Fin d → ℤ))
    (hdet1 : LinearMap.det (intEndToReal (1 + T_ℤ)) = 0) :
    (Polynomial.X + 1 : ℤ[X]) ∣ T_ℤ.charpoly := by
  have hdet1Z : LinearMap.det (1 + T_ℤ) = 0 :=
    Int.cast_injective (α := ℝ) (by simpa [det_intEndToReal] using hdet1)
  let b := Pi.basisFun ℤ (Fin d)
  let M : Matrix (Fin d) (Fin d) ℤ := LinearMap.toMatrix b b T_ℤ
  have heval : M.charpoly.eval (-1) = 0 := by
    change (Polynomial.evalRingHom (-1)) M.charmatrix.det = 0
    rw [RingHom.map_det]
    have hmap : (Polynomial.evalRingHom (-1)).mapMatrix M.charmatrix = -(1 + M) := by
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.charmatrix_apply,
        Matrix.neg_apply, Matrix.add_apply, Matrix.one_apply, Polynomial.coe_evalRingHom]
      by_cases hij : i = j
      · simp [hij]; ring
      · simp [hij]
    rw [hmap, Matrix.det_neg,
      show (1 + M) = LinearMap.toMatrix b b (1 + T_ℤ) by rw [map_add, LinearMap.toMatrix_one],
      LinearMap.det_toMatrix b (1 + T_ℤ), hdet1Z, mul_zero]
  have hdvd : (Polynomial.X - Polynomial.C (-1 : ℤ)) ∣ T_ℤ.charpoly :=
    Polynomial.dvd_iff_isRoot.mpr
      (by rw [Polynomial.IsRoot, ← LinearMap.charpoly_toMatrix T_ℤ b]; exact heval)
  simpa [sub_neg_eq_add] using hdvd

/-- When `det (intEndToReal T_ℤ) ≠ 0` and `det (intEndToReal (1 + T_ℤ)) = 0`, `-1` is an
eigenvalue of `T_ℤ`, so `H^∘(T_ℤ) ≤ 2`, while injectivity of `T_ℤ` and torsion-free
Cauchy–Davenport give `|A + T_ℤ A| ≥ 2 |A| - 1`. -/
theorem lower_bound_of_det_one_add_eq_zero {d : ℕ}
    (T_ℤ : Module.End ℤ (Fin d → ℤ))
    (hdet : LinearMap.det (intEndToReal T_ℤ) ≠ 0)
    (hdet1 : LinearMap.det (intEndToReal (1 + T_ℤ)) = 0)
    {h_circ : ℝ} (hh : (h_circ : WithTop ℝ) = (intEndToReal T_ℤ).circDilateExpansion) :
    ∀ η > 0, ∃ N₀ : ℕ, ∀ A : Finset (Fin d → ℤ), N₀ ≤ A.card →
      (h_circ - η) * (A.card : ℝ) ≤ ((Finset.sumDilate T_ℤ A).card : ℝ) := by
  have hle2 : h_circ ≤ 2 := by
    have hdvdC : (Polynomial.X + 1 : ℤ[X]).map (algebraMap ℤ ℂ) ∣
        (intEndToReal T_ℤ).charpoly.map (algebraMap ℝ ℂ) := by
      rw [LinearMap.charpoly_real_eq_map_int T_ℤ (intEndToReal T_ℤ) (intEndToReal_apply_int T_ℤ),
        Polynomial.map_map, show (algebraMap ℝ ℂ).comp (algebraMap ℤ ℝ) = algebraMap ℤ ℂ from
          RingHom.ext_int _ _]
      exact Polynomial.map_dvd (algebraMap ℤ ℂ)
        (X_add_one_dvd_charpoly_of_det_one_add_eq_zero T_ℤ hdet1)
    have hdeg1 : 1 ≤ (Polynomial.X + 1 : ℤ[X]).natDegree := by
      rw [show (Polynomial.X + 1 : ℤ[X]) = Polynomial.X + Polynomial.C 1 from rfl,
        Polynomial.natDegree_X_add_C]
    have hfac : (Polynomial.X + 1 : ℤ[X]).intDilateFactor = 2 := by
      rw [Polynomial.intDilateFactor_eq_dilateFactor_map, Polynomial.map_add, Polynomial.map_X,
        Polynomial.map_one, show (1 : ℂ[X]) = Polynomial.C (1 : ℂ) from rfl,
        Polynomial.dilateFactor_X_add_C, norm_one]
      norm_num
    exact WithTop.coe_le_coe.mp (by
      rw [hh, LinearMap.circDilateExpansion_def, ← hfac]
      exact Polynomial.dilateFactorMin_le_of_int_dvd hdeg1 hdvdC)
  have hinj : Function.Injective T_ℤ := fun x y hxy ↦ funext fun i ↦ by
    have hreal : intEndToReal T_ℤ (fun j ↦ (x j : ℝ)) = intEndToReal T_ℤ (fun j ↦ (y j : ℝ)) := by
      rw [intEndToReal_apply_int, intEndToReal_apply_int, hxy]
    exact Int.cast_injective (congrFun (injective_of_det_ne_zero hdet hreal) i)
  intro η hη
  refine ⟨max 1 (Nat.ceil (1 / η)), fun A hA ↦ ?_⟩
  have hA1 : 1 ≤ A.card := le_trans (le_max_left _ _) hA
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hcd := cauchy_davenport_of_isAddTorsionFree hAne (hAne.image T_ℤ)
  rw [← Finset.sumDilate_eq_add_image T_ℤ A, Finset.card_image_of_injective A hinj] at hcd
  have hcd_real : 2 * (A.card : ℝ) - 1 ≤ ((Finset.sumDilate T_ℤ A).card : ℝ) := by
    have hcast : ((2 * A.card - 1 : ℕ) : ℝ) ≤ ((Finset.sumDilate T_ℤ A).card : ℝ) := by
      exact_mod_cast (by omega : 2 * A.card - 1 ≤ (Finset.sumDilate T_ℤ A).card)
    rwa [Nat.cast_sub (by omega : 1 ≤ 2 * A.card), Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_one] at hcast
  have h1le : 1 ≤ η * (A.card : ℝ) := by
    have hceil : 1 / η ≤ (A.card : ℝ) :=
      (Nat.le_ceil (1 / η)).trans (by exact_mod_cast le_trans (le_max_right _ _) hA)
    have := mul_le_mul_of_nonneg_left hceil (le_of_lt hη)
    rwa [mul_one_div_cancel (ne_of_gt hη)] at this
  nlinarith

end DetOneAddZero

/-! ### 2. Companion Integer Operator and Finite Monic Integer Divisors -/

section CompanionAndDivisors

/-- Companion integer endomorphism on `Fin g.natDegree → ℤ` associated to an integer polynomial
`g : ℤ[X]`. It sends `e_j ↦ e_{j+1}` for `j + 1 < g.natDegree` and
`e_{g.natDegree - 1} ↦ ∑ i, (-g.coeff i) • e_i`. -/
noncomputable def companionPolyEnd (g : ℤ[X]) : Module.End ℤ (Fin g.natDegree → ℤ) where
  toFun x i :=
    (if h : 0 < i.1 then x ⟨i.1 - 1, by omega⟩ else 0) -
      g.coeff i.1 * x ⟨g.natDegree - 1, Nat.sub_lt (Nat.zero_lt_of_lt i.isLt) Nat.one_pos⟩
  map_add' x₁ x₂ := by ext i; dsimp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' c x := by
    ext i; dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

/-- Definitional expansion of `companionPolyEnd`. -/
theorem companionPolyEnd_def (g : ℤ[X]) :
    companionPolyEnd g =
      { toFun := fun x i ↦
          (if h : 0 < i.1 then x ⟨i.1 - 1, by omega⟩ else 0) -
            g.coeff i.1 * x ⟨g.natDegree - 1, Nat.sub_lt (Nat.zero_lt_of_lt i.isLt) Nat.one_pos⟩
        map_add' := fun x₁ x₂ ↦ by ext i; dsimp only [Pi.add_apply]; split_ifs <;> ring
        map_smul' := fun c x ↦ by
          ext i; dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring } :=
  by rfl

/-- Coordinate formula for `companionPolyEnd g x i`. -/
@[simp, grind =]
theorem companionPolyEnd_apply (g : ℤ[X]) (x : Fin g.natDegree → ℤ) (i : Fin g.natDegree) :
    companionPolyEnd g x i =
      (if h : 0 < i.1 then x ⟨i.1 - 1, by omega⟩ else 0) -
        g.coeff i.1 * x ⟨g.natDegree - 1, Nat.sub_lt (Nat.zero_lt_of_lt i.isLt) Nat.one_pos⟩ := by
  rfl

/-- Action of `companionPolyEnd g` on non-terminal standard basis vectors `Pi.single j 1`. -/
theorem companionPolyEnd_single_of_lt (g : ℤ[X]) (j : Fin g.natDegree)
    (hj : j.1 + 1 < g.natDegree) :
    companionPolyEnd g (Pi.single j (1 : ℤ)) = Pi.single ⟨j.1 + 1, hj⟩ (1 : ℤ) := by
  ext i
  rw [companionPolyEnd_apply,
    Pi.single_eq_of_ne (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega),
    mul_zero, sub_zero, Pi.single_apply]
  split_ifs with hpos heq heq
  · have : (⟨i.1 - 1, by omega⟩ : Fin g.natDegree) = j := Fin.ext (by subst heq; simp)
    rw [this, Pi.single_eq_same]
  · simp only [Pi.single_apply]
    split_ifs with h'
    · exfalso; apply heq; ext; have := congrArg Fin.val h'; dsimp at this ⊢; omega
    · rfl
  · exact absurd (congrArg Fin.val heq) (by dsimp; omega)
  · rfl

/-- Action of `companionPolyEnd g` on the last standard basis vector. -/
theorem companionPolyEnd_single_last {g : ℤ[X]} (hd : 1 ≤ g.natDegree) :
    companionPolyEnd g (Pi.single ⟨g.natDegree - 1, by omega⟩ (1 : ℤ)) =
      fun i : Fin g.natDegree ↦ -g.coeff i.1 := by
  ext i
  rw [companionPolyEnd_apply, Pi.single_eq_same, mul_one]
  split_ifs with hpos
  · rw [Pi.single_eq_of_ne (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega), zero_sub]
  · rw [zero_sub]

private lemma rat_companion_pow_single_zero {g : ℤ[X]} (hd : 1 ≤ g.natDegree) :
    ∀ (k : ℕ) (hk : k < g.natDegree),
      (intEndToRat (companionPolyEnd g) ^ k) (Pi.single ⟨0, by omega⟩ (1 : ℚ)) =
        Pi.single ⟨k, hk⟩ (1 : ℚ)
  | 0, _ => by simp
  | k + 1, hk => by
    have hk' : k < g.natDegree := by omega
    rw [pow_succ', mul_apply_eq_comp, rat_companion_pow_single_zero hd k hk']
    have hcast : Pi.single ⟨k, hk'⟩ (1 : ℚ) =
        fun i : Fin g.natDegree ↦
          (((Pi.single ⟨k, hk'⟩ (1 : ℤ) : Fin g.natDegree → ℤ) i : ℤ) : ℚ) := by
      ext i; by_cases hi : i = ⟨k, hk'⟩ <;> simp [hi]
    rw [hcast, intEndToRat_apply_int, companionPolyEnd_single_of_lt g ⟨k, hk'⟩ hk]
    ext i; by_cases hi : i = ⟨k + 1, hk⟩ <;> simp [hi]

private lemma eq_of_monic_dvd_natDegree_eq {K : Type*} [Field K] {p q : K[X]}
    (hp : p.Monic) (hq : q.Monic) (hdvd : p ∣ q) (hdeg : p.natDegree = q.natDegree) :
    p = q := by
  obtain ⟨r, hr⟩ := hdvd
  have hr_ne : r ≠ 0 := fun h0 ↦ hq.ne_zero (by rw [hr, h0, mul_zero])
  have hr_deg : r.natDegree = 0 := by
    have hadd := Polynomial.natDegree_mul hp.ne_zero hr_ne; rw [← hr, hdeg] at hadd; omega
  have hr_monic : r.Monic := by
    have hlc := Polynomial.leadingCoeff_mul p r
    rw [← hr, hq.leadingCoeff, hp.leadingCoeff, one_mul] at hlc; exact hlc.symm
  rw [hr, Polynomial.eq_one_of_monic_natDegree_zero hr_monic hr_deg, mul_one]

private lemma charpoly_eq_of_cyclic_aeval_zero {V : Type*} [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] {r : ℕ} (hr : 1 ≤ r) (b : Module.Basis (Fin r) ℚ V)
    (T : Module.End ℚ V) (p : ℚ[X]) (hp_monic : p.Monic) (hp_deg : p.natDegree = r)
    (hpow : ∀ (k : ℕ) (hk : k < r), (T ^ k) (b ⟨0, by omega⟩) = b ⟨k, hk⟩)
    (haeval0 : Polynomial.aeval T p (b ⟨0, by omega⟩) = 0) :
    T.charpoly = p := by
  have haeval : Polynomial.aeval T p = 0 := b.ext fun j ↦ by
    rw [← hpow j.1 j.isLt, LinearMap.zero_apply]
    have hcomm : Polynomial.aeval T p * T ^ j.1 = T ^ j.1 * Polynomial.aeval T p := by
      have h1 : T ^ j.1 = Polynomial.aeval T ((Polynomial.X : ℚ[X]) ^ j.1) := by simp
      rw [h1, ← map_mul, ← map_mul, mul_comm]
    calc Polynomial.aeval T p ((T ^ j.1) (b ⟨0, by omega⟩))
        = (Polynomial.aeval T p * T ^ j.1) (b ⟨0, by omega⟩) := rfl
      _ = (T ^ j.1) (Polynomial.aeval T p (b ⟨0, by omega⟩)) := by rw [hcomm]; rfl
      _ = 0 := by rw [haeval0, map_zero]
  have hmin_dvd_p : minpoly ℚ T ∣ p := minpoly.dvd ℚ T haeval
  have hmin_monic : (minpoly ℚ T).Monic := minpoly.monic ⟨p, hp_monic, haeval⟩
  have hmin_deg_ge : r ≤ (minpoly ℚ T).natDegree := by
    by_contra hlt; push Not at hlt
    set m := minpoly ℚ T
    have hm0 : ∑ k ∈ Finset.range (m.natDegree + 1), m.coeff k • (T ^ k) (b ⟨0, by omega⟩) = 0 := by
      have h0 : Polynomial.aeval T m (b ⟨0, by omega⟩) = 0 := by rw [minpoly.aeval ℚ T]; rfl
      conv_lhs at h0 => rw [Polynomial.as_sum_range_C_mul_X_pow m]
      simpa [map_sum, LinearMap.sum_apply, Polynomial.aeval_C, Polynomial.aeval_X] using h0
    have hcoord := congrArg (fun v ↦ b.equivFun v ⟨m.natDegree, hlt⟩) hm0
    simp only [map_sum, map_smul, map_zero, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] at hcoord
    rw [Finset.sum_eq_single m.natDegree] at hcoord
    · rw [hpow m.natDegree hlt] at hcoord
      simp only [Module.Basis.equivFun_self, ↓reduceIte, mul_one] at hcoord
      linarith [hmin_monic.coeff_natDegree]
    · intro k hk hne
      have hklt : k < r := by have := Finset.mem_range.mp hk; omega
      rw [hpow k hklt, Module.Basis.equivFun_self]
      simp [hne]
    · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hmem
  have hmin_deg_le : (minpoly ℚ T).natDegree ≤ r :=
    hp_deg ▸ Polynomial.natDegree_le_of_dvd hmin_dvd_p hp_monic.ne_zero
  have hmin_eq_p : minpoly ℚ T = p :=
    eq_of_monic_dvd_natDegree_eq hmin_monic hp_monic hmin_dvd_p
      ((le_antisymm hmin_deg_le hmin_deg_ge).trans hp_deg.symm)
  have hchar_deg : T.charpoly.natDegree = r := by
    rw [LinearMap.charpoly_natDegree, Module.finrank_eq_card_basis b, Fintype.card_fin]
  exact (eq_of_monic_dvd_natDegree_eq hp_monic T.charpoly_monic
    (hmin_eq_p ▸ LinearMap.minpoly_dvd_charpoly T) (hp_deg.trans hchar_deg.symm)).symm

/-- For any monic integer polynomial `g` of degree `≥ 1`, the characteristic polynomial of
`companionPolyEnd g` is `g`. -/
theorem charpoly_companionPolyEnd {g : ℤ[X]} (hg : g.Monic) (hd : 1 ≤ g.natDegree) :
    (companionPolyEnd g).charpoly = g := by
  apply Polynomial.map_injective (algebraMap ℤ ℚ) (RingHom.injective_int (algebraMap ℤ ℚ))
  rw [← LinearMap.charpoly_rat_eq_map_int (companionPolyEnd g) (intEndToRat (companionPolyEnd g))
    (intEndToRat_apply_int _)]
  let b := Pi.basisFun ℚ (Fin g.natDegree)
  let C : Module.End ℚ (Fin g.natDegree → ℚ) := intEndToRat (companionPolyEnd g)
  have hgQ_deg : (g.map (algebraMap ℤ ℚ)).natDegree = g.natDegree :=
    hg.natDegree_map (algebraMap ℤ ℚ)
  have hpow : ∀ (k : ℕ) (hk : k < g.natDegree), (C ^ k) (b ⟨0, by omega⟩) = b ⟨k, hk⟩ :=
    fun k hk ↦ by simpa [b, C, Pi.basisFun_apply] using rat_companion_pow_single_zero hd k hk
  have hpow_succ : ∀ n : ℕ, 1 ≤ n → C ^ n = C * C ^ (n - 1) := fun n hn ↦ by
    conv_lhs => rw [← Nat.sub_add_cancel hn]
    exact pow_succ' C (n - 1)
  have haeval0 : Polynomial.aeval C (g.map (algebraMap ℤ ℚ)) (b ⟨0, by omega⟩) = 0 := by
    have hdecomp : g.map (algebraMap ℤ ℚ) =
        Polynomial.X ^ g.natDegree +
          ∑ i : Fin g.natDegree, Polynomial.C (g.coeff i.1 : ℚ) * Polynomial.X ^ (i : ℕ) := by
      conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow (g.map (algebraMap ℤ ℚ)), hgQ_deg,
        Finset.sum_range_succ, add_comm]
      simp [hg.coeff_natDegree, ← Fin.sum_univ_eq_sum_range]
    rw [hdecomp]
    simp only [map_add, map_pow, map_sum, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
      LinearMap.add_apply, LinearMap.sum_apply, mul_apply_eq_comp]
    have hpow_last : (C ^ g.natDegree) (b ⟨0, by omega⟩) =
        fun i : Fin g.natDegree ↦ -(g.coeff i.1 : ℚ) := by
      rw [hpow_succ g.natDegree hd, mul_apply_eq_comp, hpow (g.natDegree - 1) (by omega)]
      have hcast : b ⟨g.natDegree - 1, by omega⟩ = fun i : Fin g.natDegree ↦
          (((Pi.single ⟨g.natDegree - 1, by omega⟩ (1 : ℤ) : Fin g.natDegree → ℤ) i : ℤ) : ℚ) := by
        ext i; simp only [b, Pi.basisFun_apply]
        by_cases hi : i = ⟨g.natDegree - 1, by omega⟩ <;> simp [hi]
      rw [hcast]; change intEndToRat (companionPolyEnd g) _ = _
      rw [intEndToRat_apply_int, companionPolyEnd_single_last hd]; ext i; simp
    rw [hpow_last]; ext i
    simp only [Pi.add_apply, Finset.sum_apply, Pi.zero_apply]
    have hterm : ∀ j : Fin g.natDegree,
        ((algebraMap ℚ (Module.End ℚ (Fin g.natDegree → ℚ))) (g.coeff j.1 : ℚ))
          ((C ^ (j : ℕ)) (b ⟨0, by omega⟩)) i = (g.coeff j.1 : ℚ) * (b j i) := fun j ↦ by
      rw [hpow j.1 j.isLt, Module.algebraMap_end_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [hterm]
    rw [Finset.sum_eq_single i]
    · simp [b, Pi.basisFun_apply]
    · intro j _ hji; simp [b, Pi.basisFun_apply, Pi.single_eq_of_ne (Ne.symm hji)]
    · intro hmem; exact absurd (Finset.mem_univ i) hmem
  exact charpoly_eq_of_cyclic_aeval_zero hd b C (g.map (algebraMap ℤ ℚ))
    (hg.map _) hgQ_deg hpow haeval0

/-- If a monic integer polynomial `g` of degree `≥ 1` divides `T_ℤ.charpoly`, then
`(intEndToReal T_ℤ).circDilateExpansion ≤ (intEndToReal (companionPolyEnd g)).circDilateExpansion`.
-/
theorem circDilateExpansion_le_companionPolyEnd {d : ℕ} (T_ℤ : Module.End ℤ (Fin d → ℤ))
    {g : ℤ[X]} (hg : g.Monic) (hg_deg : 1 ≤ g.natDegree) (hg_dvd : g ∣ T_ℤ.charpoly) :
    (intEndToReal T_ℤ).circDilateExpansion ≤
      (intEndToReal (companionPolyEnd g)).circDilateExpansion := by
  rw [LinearMap.circDilateExpansion_def, LinearMap.circDilateExpansion_def,
    LinearMap.charpoly_real_eq_map_int T_ℤ (intEndToReal T_ℤ) (intEndToReal_apply_int _),
    LinearMap.charpoly_real_eq_map_int (companionPolyEnd g)
      (intEndToReal (companionPolyEnd g)) (intEndToReal_apply_int _),
    charpoly_companionPolyEnd hg hg_deg, Polynomial.map_map, Polynomial.map_map,
    show (algebraMap ℝ ℂ).comp (algebraMap ℤ ℝ) = algebraMap ℤ ℂ from RingHom.ext_int _ _]
  exact Polynomial.dilateFactorMin_le_of_dvd (Polynomial.map_dvd (algebraMap ℤ ℂ) hg_dvd)

private lemma exists_monic_int_map_eq_of_dvd {f : ℤ[X]} (hf : f.Monic) {gQ : ℚ[X]}
    (hgQ : gQ.Monic) (hdvd : gQ ∣ f.map (algebraMap ℤ ℚ)) :
    ∃ g : ℤ[X], g.Monic ∧ g ∣ f ∧ g.map (algebraMap ℤ ℚ) = gQ := by
  let qZ : ℤ[X] := IsLocalization.integerNormalization ℤ⁰ gQ
  obtain ⟨b, hb_mem, hb_eq⟩ := IsLocalization.integerNormalization_spec ℤ⁰ gQ
  have hb_ne : (b : ℤ) ≠ 0 := nonZeroDivisors.ne_zero hb_mem
  have hqZ_map : qZ.map (algebraMap ℤ ℚ) = Polynomial.C (b : ℚ) * gQ := by
    simpa [Algebra.smul_def, Polynomial.smul_eq_C_mul] using hb_eq
  have hqZ_ne : qZ ≠ 0 := fun h0 ↦ by
    have h1 : qZ.map (algebraMap ℤ ℚ) = 0 := by rw [h0, Polynomial.map_zero]
    rw [hqZ_map, mul_eq_zero, Polynomial.C_eq_zero] at h1
    exact h1.elim (fun hb0 ↦ hb_ne (by exact_mod_cast hb0)) hgQ.ne_zero
  have hcontent_ne : qZ.content ≠ 0 := Polynomial.content_eq_zero_iff.not.mpr hqZ_ne
  let q : ℤ[X] := qZ.primPart
  have hq_map_eq : q.map (algebraMap ℤ ℚ) = Polynomial.C ((b : ℚ) / (qZ.content : ℚ)) * gQ := by
    have h1 : qZ.map (algebraMap ℤ ℚ) =
        Polynomial.C (qZ.content : ℚ) * q.map (algebraMap ℤ ℚ) := by
      conv_lhs => rw [qZ.eq_C_content_mul_primPart, Polynomial.map_mul, Polynomial.map_C]
      rfl
    apply mul_left_cancel₀ (Polynomial.C_ne_zero.mpr (by exact_mod_cast hcontent_ne) :
      (Polynomial.C (qZ.content : ℚ) : ℚ[X]) ≠ 0)
    rw [← h1, hqZ_map, ← mul_assoc, ← Polynomial.C_mul,
      mul_div_cancel₀ _ (by exact_mod_cast hcontent_ne)]
  have hq_dvd_f : q ∣ f := by
    refine (Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast q f
      (Polynomial.isPrimitive_primPart qZ)).mpr ?_
    change q.map (algebraMap ℤ ℚ) ∣ f.map (algebraMap ℤ ℚ)
    rw [hq_map_eq]
    exact (associated_unit_mul_left gQ _ (Polynomial.isUnit_C.mpr (Ne.isUnit
      (div_ne_zero (by exact_mod_cast hb_ne) (by exact_mod_cast hcontent_ne))))).dvd.trans hdvd
  obtain ⟨h, hh⟩ := hq_dvd_f
  have hlc_unit : q.leadingCoeff = 1 ∨ q.leadingCoeff = -1 :=
    Int.eq_one_or_neg_one_of_mul_eq_one (by
      have := congrArg Polynomial.leadingCoeff hh
      rw [hf.leadingCoeff, Polynomial.leadingCoeff_mul] at this; exact this.symm)
  let u : ℤ := q.leadingCoeff
  have hu_sq : u * u = 1 := by rcases hlc_unit with h1 | h1 <;> simp [u, h1]
  let g : ℤ[X] := Polynomial.C u * q
  have hg_monic : g.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]; exact hu_sq
  refine ⟨g, hg_monic, ⟨Polynomial.C u * h, by
    calc f = Polynomial.C (u * u) * (q * h) := by rw [hu_sq, map_one, one_mul, hh]
      _ = g * (Polynomial.C u * h) := by rw [map_mul]; ring⟩, ?_⟩
  have hassoc : Associated (g.map (algebraMap ℤ ℚ)) gQ := by
    rw [show g.map (algebraMap ℤ ℚ) =
        Polynomial.C ((u : ℚ) * ((b : ℚ) / (qZ.content : ℚ))) * gQ by
      simp only [g, Polynomial.map_mul, Polynomial.map_C, hq_map_eq, ← mul_assoc,
        ← Polynomial.C_mul]; rfl]
    have huQ : (u : ℚ) ≠ 0 := by rcases hlc_unit with h1 | h1 <;> simp [u, h1]
    exact associated_unit_mul_left gQ _ (Polynomial.isUnit_C.mpr (Ne.isUnit (mul_ne_zero huQ
      (div_ne_zero (by exact_mod_cast hb_ne) (by exact_mod_cast hcontent_ne)))))
  exact eq_of_monic_dvd_natDegree_eq (hg_monic.map _) hgQ hassoc.dvd
    (le_antisymm (Polynomial.natDegree_le_of_dvd hassoc.dvd hgQ.ne_zero)
      (Polynomial.natDegree_le_of_dvd hassoc.symm.dvd (hg_monic.map _).ne_zero))

/-- The finite set of proper monic integer polynomial divisors of `f : ℤ[X]` with degree in
`[1, f.natDegree)`. -/
noncomputable def monicIntDivisors (f : ℤ[X]) : Finset ℤ[X] :=
  @Finset.filter ℤ[X]
    (fun g ↦ g.Monic ∧ 1 ≤ g.natDegree ∧ g.natDegree < f.natDegree ∧ g ∣ f)
    (Classical.decPred _)
    (@Finset.image (Multiset ℚ[X]) ℤ[X] (Classical.decEq _)
      (fun s ↦
        @dite ℤ[X] (∃ g : ℤ[X], g.Monic ∧ g.map (algebraMap ℤ ℚ) = s.prod)
          (Classical.propDecidable _)
          (fun h ↦ Classical.choose h) (fun _ ↦ 0))
      (@Multiset.toFinset (Multiset ℚ[X]) (Classical.decEq _)
        (UniqueFactorizationMonoid.normalizedFactors (f.map (algebraMap ℤ ℚ))).powerset))

/-- Definitional expansion of `monicIntDivisors`. -/
theorem monicIntDivisors_def (f : ℤ[X]) :
    monicIntDivisors f =
      @Finset.filter ℤ[X]
        (fun g ↦ g.Monic ∧ 1 ≤ g.natDegree ∧ g.natDegree < f.natDegree ∧ g ∣ f)
        (Classical.decPred _)
        (@Finset.image (Multiset ℚ[X]) ℤ[X] (Classical.decEq _)
          (fun s ↦
            @dite ℤ[X] (∃ g : ℤ[X], g.Monic ∧ g.map (algebraMap ℤ ℚ) = s.prod)
              (Classical.propDecidable _)
              (fun h ↦ Classical.choose h) (fun _ ↦ 0))
          (@Multiset.toFinset (Multiset ℚ[X]) (Classical.decEq _)
            (UniqueFactorizationMonoid.normalizedFactors (f.map (algebraMap ℤ ℚ))).powerset)) := by
  rfl

/-- Every element of `monicIntDivisors f` is a monic proper divisor of `f` of degree at least `1`.
-/
theorem mem_monicIntDivisors_spec {f g : ℤ[X]} (hg : g ∈ monicIntDivisors f) :
    g.Monic ∧ 1 ≤ g.natDegree ∧ g.natDegree < f.natDegree ∧ g ∣ f := by
  rw [monicIntDivisors_def] at hg
  exact ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hg).2

/-- Every monic integer polynomial `g` with `1 ≤ g.natDegree < f.natDegree` whose rational image
divides `f.map (algebraMap ℤ ℚ)` belongs to `monicIntDivisors f`. -/
theorem mem_monicIntDivisors_of_dvd {f g : ℤ[X]} (hf : f.Monic) (hg : g.Monic)
    (hg_deg : 1 ≤ g.natDegree) (hg_lt : g.natDegree < f.natDegree)
    (hdvd : g.map (algebraMap ℤ ℚ) ∣ f.map (algebraMap ℤ ℚ)) :
    g ∈ monicIntDivisors f := by
  have hg_dvd_f : g ∣ f :=
    (Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast g f hg.isPrimitive).mpr hdvd
  let gQ := g.map (algebraMap ℤ ℚ)
  let s : Multiset ℚ[X] := UniqueFactorizationMonoid.normalizedFactors gQ
  have hs_mem : s ∈ @Multiset.toFinset (Multiset ℚ[X]) (Classical.decEq _)
      (UniqueFactorizationMonoid.normalizedFactors (f.map (algebraMap ℤ ℚ))).powerset := by
    rw [@Multiset.mem_toFinset _ (Classical.decEq _), Multiset.mem_powerset]
    exact (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
      (hg.map _).ne_zero (hf.map _).ne_zero).mp hdvd
  have hs_monic : s.prod.Monic := by
    simpa using Polynomial.monic_multiset_prod_of_monic s id fun p hp ↦ by
      rw [← UniqueFactorizationMonoid.normalize_normalized_factor p hp]
      exact Polynomial.monic_normalize
        (UniqueFactorizationMonoid.ne_zero_of_mem_normalizedFactors hp)
  have hs_assoc : Associated s.prod gQ :=
    UniqueFactorizationMonoid.prod_normalizedFactors (hg.map _).ne_zero
  have hs_prod_eq : s.prod = gQ :=
    eq_of_monic_dvd_natDegree_eq hs_monic (hg.map _) hs_assoc.dvd
      (le_antisymm (Polynomial.natDegree_le_of_dvd hs_assoc.dvd (hg.map _).ne_zero)
        (Polynomial.natDegree_le_of_dvd hs_assoc.symm.dvd hs_monic.ne_zero))
  rw [monicIntDivisors_def]
  refine (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
    ⟨(@Finset.mem_image _ _ (Classical.decEq _) _ _ _).mpr ⟨s, hs_mem, ?_⟩,
      hg, hg_deg, hg_lt, hg_dvd_f⟩
  have hex : ∃ g' : ℤ[X], g'.Monic ∧ g'.map (algebraMap ℤ ℚ) = s.prod := ⟨g, hg, hs_prod_eq.symm⟩
  have hcho :
      @dite ℤ[X] (∃ g' : ℤ[X], g'.Monic ∧ g'.map (algebraMap ℤ ℚ) = s.prod)
        (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ 0) =
        Classical.choose hex := by
    split_ifs
    rfl
  rw [hcho]
  exact Polynomial.map_injective (algebraMap ℤ ℚ) (RingHom.injective_int (algebraMap ℤ ℚ))
    ((Classical.choose_spec hex).2.trans hs_prod_eq)

end CompanionAndDivisors

/-! ### 3. Case 1: Linearly Dependent Krylov Orbit Lower Bound -/

section DependentKrylov

private lemma step_ne_zero_of_proper {G : Type*} [AddCommGroup G]
    (P : CenteredProgression G) (hP : P.IsProper) (j₀ : Fin P.dim) (hL : 1 ≤ P.length j₀) :
    P.step j₀ ≠ 0 := fun h0 ↦ by
  have hP_inj : Set.InjOn P.eval (P.box : Set (Fin P.dim → ℤ)) := by
    rwa [← CenteredProgression.isProper_def]
  have hmem : (Pi.single j₀ (1 : ℤ) : Fin P.dim → ℤ) ∈ P.box :=
    CenteredProgression.mem_box.mpr fun j ↦ by
      by_cases hj : j = j₀
      · subst hj; simp only [Pi.single_eq_same, abs_one]; exact_mod_cast hL
      · simp [Pi.single_eq_of_ne hj]
  have heq : P.eval (Pi.single j₀ (1 : ℤ)) = P.eval 0 := by
    rw [CenteredProgression.eval_def, CenteredProgression.eval_zero, Finset.sum_eq_single j₀]
    · simp [h0]
    · intro j _ hne; simp [Pi.single_eq_of_ne hne]
    · intro h; exact absurd (Finset.mem_univ j₀) h
  have := congrFun (hP_inj hmem P.zero_mem_box heq) j₀
  simp at this

private lemma exists_krylov_minimal_deg {d : ℕ} (wQ : ℕ → (Fin d → ℚ)) (hw0 : wQ 0 ≠ 0)
    (hDep : ¬ LinearIndependent ℚ (fun j : Fin d ↦ wQ j.1)) :
    ∃ r : ℕ, 1 ≤ r ∧ r < d ∧ LinearIndependent ℚ (fun j : Fin r ↦ wQ j.1) ∧
      wQ r ∈ Submodule.span ℚ (Set.range fun j : Fin r ↦ wQ j.1) := by
  classical
  have hex : ∃ k : ℕ, ¬ LinearIndependent ℚ (fun j : Fin k ↦ wQ j.1) := ⟨d, hDep⟩
  let k₀ := Nat.find hex
  have hk₀_dep : ¬ LinearIndependent ℚ (fun j : Fin k₀ ↦ wQ j.1) := Nat.find_spec hex
  have hk₀_le : k₀ ≤ d := Nat.find_min' hex hDep
  have hk₀_ne0 : k₀ ≠ 0 := fun h0 ↦ (h0 ▸ hk₀_dep) linearIndependent_empty_type
  have hk₀_ne1 : k₀ ≠ 1 := fun h1 ↦ (h1 ▸ hk₀_dep) <|
    Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
      have hi : i = 0 := Subsingleton.elim i 0; subst hi
      rw [Fin.sum_univ_one] at hc; exact (smul_eq_zero.mp hc).resolve_right hw0
  let r := k₀ - 1
  have hr_ind : LinearIndependent ℚ (fun j : Fin r ↦ wQ j.1) :=
    by_contra fun hnot ↦ Nat.find_min hex (by omega : r < k₀) hnot
  refine ⟨r, by omega, by omega, hr_ind, by_contra fun hnotmem ↦ ?_⟩
  refine (show ¬ LinearIndependent ℚ (fun j : Fin (r + 1) ↦ wQ j.1) by
    rw [show r + 1 = k₀ by omega]; exact hk₀_dep) ?_
  rw [Fintype.linearIndependent_iff]; intro c hc; rw [Fin.sum_univ_castSucc] at hc
  have hlast0 : c (Fin.last r) = 0 := by_contra fun hne ↦ hnotmem <| by
    have h1 : c (Fin.last r) • wQ r = -∑ j : Fin r, c j.castSucc • wQ j.1 := by
      simpa using eq_neg_of_add_eq_zero_right hc
    rw [show wQ r = (c (Fin.last r))⁻¹ • -(∑ j : Fin r, c j.castSucc • wQ j.1) by
      rw [← h1, inv_smul_smul₀ hne]]
    exact Submodule.smul_mem _ _ (Submodule.neg_mem _ (Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)))
  rw [hlast0, zero_smul, add_zero] at hc
  exact Fin.lastCases (motive := fun i ↦ c i = 0) hlast0
    (Fintype.linearIndependent_iff.mp hr_ind (fun j ↦ c j.castSucc) hc)

private lemma krylov_pow_rat {d : ℕ} (T_ℤ : Module.End ℤ (Fin d → ℤ)) (v : Fin d → ℤ) :
    ∀ k : ℕ, (fun i : Fin d ↦ (((T_ℤ ^ k) v i : ℤ) : ℚ)) =
      (intEndToRat T_ℤ ^ k) (fun i ↦ (v i : ℚ))
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
      ← krylov_pow_rat T_ℤ v k, intEndToRat_apply_int]

private lemma coset_count_bound {d : ℕ} (P : CenteredProgression (Fin d → ℤ)) (hP : P.IsProper)
    (A' : Finset (Fin d → ℤ)) (hA'P : A' ⊆ P.toFinset) (j₀ : Fin P.dim)
    (α : Submodule ℚ (Fin d → ℚ)) (hstep : (fun i : Fin d ↦ (P.step j₀ i : ℚ)) ∈ α)
    [DecidableEq ((Fin d → ℚ) ⧸ α)] :
    (A'.image (fun a : Fin d → ℤ ↦ α.mkQ (fun i ↦ (a i : ℚ)))).card * (2 * P.length j₀ + 1) ≤
      P.toFinset.card := by
  classical
  have hP_inj : Set.InjOn P.eval (P.box : Set (Fin P.dim → ℤ)) := by
    rwa [← CenteredProgression.isProper_def]
  let π : (Fin d → ℤ) → ((Fin d → ℚ) ⧸ α) := fun a ↦ α.mkQ (fun i ↦ (a i : ℚ))
  let S : Finset ((Fin d → ℚ) ⧸ α) := A'.image π
  let I : Finset ℤ := Finset.Icc (-(P.length j₀ : ℤ)) (P.length j₀ : ℤ)
  have hchoose : ∀ c ∈ S, ∃ ℓ ∈ P.box, π (P.eval ℓ) = c := fun c hc ↦ by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨ℓ, hℓ, rfl⟩ := CenteredProgression.mem_toFinset.mp (hA'P ha)
    exact ⟨ℓ, CenteredProgression.mem_box.mpr hℓ, rfl⟩
  let rep : ((Fin d → ℚ) ⧸ α) → (Fin P.dim → ℤ) :=
    fun c ↦ if h : c ∈ S then Classical.choose (hchoose c h) else 0
  let ψ : ((Fin d → ℚ) ⧸ α) × ℤ → (Fin d → ℤ) :=
    fun p ↦ P.eval (Function.update (rep p.1) j₀ p.2)
  have hupdate_box : ∀ p ∈ S ×ˢ I, Function.update (rep p.1) j₀ p.2 ∈ P.box := fun p hp ↦ by
    obtain ⟨hc, ht⟩ := Finset.mem_product.mp hp
    refine CenteredProgression.mem_box.mpr fun s ↦ ?_
    by_cases hs : s = j₀
    · subst hs; rw [Function.update_self]; exact abs_le.mpr (Finset.mem_Icc.mp ht)
    · rw [Function.update_of_ne hs]
      have hrb : rep p.1 ∈ P.box := by
        simp only [rep, hc, ↓reduceDIte]; exact (Classical.choose_spec (hchoose p.1 hc)).1
      exact (CenteredProgression.mem_box.mp hrb) s
  have hπ_ψ : ∀ p ∈ S ×ˢ I, π (ψ p) = p.1 := fun p hp ↦ by
    obtain ⟨hc, _⟩ := Finset.mem_product.mp hp
    have hdiff : P.eval (Function.update (rep p.1) j₀ p.2) - P.eval (rep p.1) =
        (p.2 - rep p.1 j₀) • P.step j₀ := by
      rw [CenteredProgression.eval_def, CenteredProgression.eval_def, ← Finset.sum_sub_distrib,
        Finset.sum_eq_single j₀]
      · rw [Function.update_self, sub_smul]
      · intro s _ hs; rw [Function.update_of_ne hs, sub_self]
      · intro h; exact absurd (Finset.mem_univ j₀) h
    have hdiffQ :
        (fun i : Fin d ↦ (ψ p i : ℚ)) - (fun i : Fin d ↦ (P.eval (rep p.1) i : ℚ)) ∈ α := by
      rw [show (fun i : Fin d ↦ (ψ p i : ℚ)) - (fun i : Fin d ↦ (P.eval (rep p.1) i : ℚ)) =
          ((p.2 - rep p.1 j₀ : ℤ) : ℚ) • (fun i : Fin d ↦ (P.step j₀ i : ℚ)) by
        ext i; have hi := congrFun hdiff i
        simp only [ψ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢; exact_mod_cast hi]
      exact Submodule.smul_mem α _ hstep
    have hmk : π (ψ p) = π (P.eval (rep p.1)) := by
      change α.mkQ _ = α.mkQ _
      rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hdiffQ
    rw [hmk]; simp only [rep, hc, ↓reduceDIte]
    exact (Classical.choose_spec (hchoose p.1 hc)).2
  have hψ_inj : Set.InjOn ψ ((S ×ˢ I : Finset _) : Set _) := fun p₁ hp₁ p₂ hp₂ heq ↦ by
    have hp₁' := Finset.mem_coe.mp hp₁; have hp₂' := Finset.mem_coe.mp hp₂
    have hℓ := hP_inj (hupdate_box p₁ hp₁') (hupdate_box p₂ hp₂') heq
    exact Prod.ext (by rw [← hπ_ψ p₁ hp₁', ← hπ_ψ p₂ hp₂', heq])
      (by simpa [Function.update_self] using congrFun hℓ j₀)
  calc S.card * (2 * P.length j₀ + 1)
      = (S ×ˢ I).card := by
        rw [Finset.card_product]
        congr 1
        simp only [I, Int.card_Icc]
        omega
    _ = ((S ×ˢ I).image ψ).card := (Finset.card_image_of_injOn hψ_inj).symm
    _ ≤ P.toFinset.card := Finset.card_le_card fun x hx ↦ by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
        exact CenteredProgression.mem_toFinset.mpr
          ⟨_, CenteredProgression.mem_box.mp (hupdate_box p hp), rfl⟩

private lemma coset_sumDilate_pairwiseDisjoint {d : ℕ} (T_ℤ : Module.End ℤ (Fin d → ℤ))
    (hdet1 : LinearMap.det (intEndToReal (1 + T_ℤ)) ≠ 0)
    (α : Submodule ℚ (Fin d → ℚ)) (hα_inv : ∀ x ∈ α, intEndToRat T_ℤ x ∈ α)
    (A' : Finset (Fin d → ℤ)) [DecidableEq ((Fin d → ℚ) ⧸ α)] :
    Set.PairwiseDisjoint
      ((A'.image (fun a : Fin d → ℤ ↦ α.mkQ (fun i ↦ (a i : ℚ))) : Finset _) : Set _)
      (fun c ↦ Finset.sumDilate T_ℤ (A'.filter (fun a ↦ α.mkQ (fun i ↦ (a i : ℚ)) = c))) := by
  classical
  let U : Module.End ℚ (Fin d → ℚ) := 1 + intEndToRat T_ℤ
  have hU_eq : U = intEndToRat (1 + T_ℤ) := (Pi.basisFun ℚ (Fin d)).ext fun j ↦ by
    have hcast : Pi.basisFun ℚ (Fin d) j =
        fun i : Fin d ↦ (((Pi.single j (1 : ℤ) : Fin d → ℤ) i : ℤ) : ℚ) := by
      ext i; simp only [Pi.basisFun_apply]; by_cases hi : i = j <;> simp [hi]
    rw [hcast]; ext i
    simp [U, one_apply_eq_self, intEndToRat_apply_int]
  have hU_inj : Function.Injective U := by
    have hdet1Z : LinearMap.det (1 + T_ℤ) ≠ 0 := fun h0 ↦ hdet1 (by simp [det_intEndToReal, h0])
    let bZ := Pi.basisFun ℤ (Fin d); let bQ := Pi.basisFun ℚ (Fin d)
    have hmat : LinearMap.toMatrix bQ bQ (intEndToRat (1 + T_ℤ)) =
        (algebraMap ℤ ℚ).mapMatrix (LinearMap.toMatrix bZ bZ (1 + T_ℤ)) := by
      ext i j
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, LinearMap.toMatrix_apply,
        LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_repr]
      have hbj : bQ j = fun k ↦ ((bZ j k : ℤ) : ℚ) := by
        ext k; simp only [bQ, bZ, Pi.basisFun_apply]; by_cases hkj : k = j <;> simp [hkj]
      rw [hbj, intEndToRat_apply_int]; simp
    refine injective_of_det_ne_zero ?_
    rw [hU_eq, ← LinearMap.det_toMatrix bQ, hmat, ← RingHom.map_det (algebraMap ℤ ℚ),
      LinearMap.det_toMatrix bZ]
    exact (map_ne_zero_iff (algebraMap ℤ ℚ) (RingHom.injective_int (algebraMap ℤ ℚ))).mpr hdet1Z
  have hU_inv : ∀ x ∈ α, U x ∈ α := fun x hx ↦ α.add_mem hx (hα_inv x hx)
  have hU_res_surj : Function.Surjective (U.restrict hU_inv) :=
    LinearMap.injective_iff_surjective.mp fun ⟨_, _⟩ ⟨_, _⟩ h ↦
      Subtype.ext (hU_inj (congrArg Subtype.val h))
  intro c₁ _ c₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
  intro z hz₁ hz₂
  obtain ⟨a₁, ha₁, b₁, hb₁, hz₁_eq⟩ := (Finset.mem_sumDilate T_ℤ _ z).mp hz₁
  obtain ⟨a₂, ha₂, b₂, hb₂, hz₂_eq⟩ := (Finset.mem_sumDilate T_ℤ _ z).mp hz₂
  let q : (Fin d → ℤ) → (Fin d → ℚ) := fun x i ↦ (x i : ℚ)
  have hba₁ : q b₁ - q a₁ ∈ α := by
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, sub_eq_zero]
    exact (Finset.mem_filter.mp hb₁).2.trans (Finset.mem_filter.mp ha₁).2.symm
  have hba₂ : q b₂ - q a₂ ∈ α := by
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, sub_eq_zero]
    exact (Finset.mem_filter.mp hb₂).2.trans (Finset.mem_filter.mp ha₂).2.symm
  have hq_eq : q a₁ + intEndToRat T_ℤ (q b₁) = q a₂ + intEndToRat T_ℤ (q b₂) := by
    ext i; have hi := congrFun (hz₁_eq.trans hz₂_eq.symm) i
    simp only [q, intEndToRat_apply_int, Pi.add_apply] at hi ⊢; exact_mod_cast hi
  have hU_mem : U (q b₁ - q b₂) ∈ α := by
    rw [show U (q b₁ - q b₂) = (q b₁ - q a₁) - (q b₂ - q a₂) by
      ext i; have hi := congrFun hq_eq i
      simp only [U, LinearMap.add_apply, one_apply_eq_self, map_sub, Pi.add_apply,
        Pi.sub_apply] at hi ⊢; linarith]
    exact α.sub_mem hba₁ hba₂
  obtain ⟨⟨u, hu⟩, hUu⟩ := hU_res_surj ⟨U (q b₁ - q b₂), hU_mem⟩
  have hbb : q b₁ - q b₂ ∈ α := hU_inj (congrArg Subtype.val hUu) ▸ hu
  refine hne ((Finset.mem_filter.mp hb₁).2.symm.trans (Eq.trans ?_ (Finset.mem_filter.mp hb₂).2))
  change α.mkQ (q b₁) = α.mkQ (q b₂)
  rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact hbb

private lemma coset_slice_reduction {d : ℕ} (T_ℤ : Module.End ℤ (Fin d → ℤ))
    (α : Submodule ℚ (Fin d → ℚ)) (hα_inv : ∀ x ∈ α, intEndToRat T_ℤ x ∈ α)
    (g : ℤ[X]) (e : α ≃ₗ[ℚ] (Fin g.natDegree → ℚ))
    (hinter : ∀ x : α, e ((intEndToRat T_ℤ).restrict hα_inv x) =
      intEndToRat (companionPolyEnd g) (e x))
    (Ac : Finset (Fin d → ℤ)) (hAc_ne : Ac.Nonempty)
    (hAc_coset : ∀ a ∈ Ac, ∀ b ∈ Ac, (fun i ↦ (a i : ℚ)) - (fun i ↦ (b i : ℚ)) ∈ α) :
    ∃ B : Finset (Fin g.natDegree → ℤ),
      B.card = Ac.card ∧
        (Finset.sumDilate (companionPolyEnd g) B).card = (Finset.sumDilate T_ℤ Ac).card := by
  classical
  obtain ⟨x₀, hx₀⟩ := hAc_ne
  let q : (Fin d → ℤ) → (Fin d → ℚ) := fun x i ↦ (x i : ℚ)
  have hq_add : ∀ x y, q (x + y) = q x + q y := fun x y ↦ funext fun i ↦ by simp [q]
  have hq_sub : ∀ x y, q (x - y) = q x - q y := fun x y ↦ funext fun i ↦ by simp [q]
  have hq_T : ∀ x, q (T_ℤ x) = intEndToRat T_ℤ (q x) := fun x ↦ (intEndToRat_apply_int T_ℤ x).symm
  have hq_inj : Function.Injective q := fun x y h ↦ funext fun i ↦ Int.cast_injective (congrFun h i)
  let emb : (Fin d → ℤ) → (Fin g.natDegree → ℚ) :=
    fun a ↦ if h : q (a - x₀) ∈ α then e ⟨q (a - x₀), h⟩ else 0
  let embS : (Fin d → ℤ) → (Fin g.natDegree → ℚ) :=
    fun z ↦ if h : q (z - (x₀ + T_ℤ x₀)) ∈ α then e ⟨q (z - (x₀ + T_ℤ x₀)), h⟩ else 0
  have hAc_mem : ∀ a ∈ Ac, q (a - x₀) ∈ α := fun a ha ↦ hq_sub a x₀ ▸ hAc_coset a ha x₀ hx₀
  have hsum_mem : ∀ z ∈ Finset.sumDilate T_ℤ Ac, q (z - (x₀ + T_ℤ x₀)) ∈ α := fun z hz ↦ by
    obtain ⟨a, ha, b, hb, rfl⟩ := (Finset.mem_sumDilate T_ℤ Ac z).mp hz
    rw [show (a + T_ℤ b) - (x₀ + T_ℤ x₀) = (a - x₀) + T_ℤ (b - x₀) by rw [map_sub]; abel,
      hq_add, hq_T]
    exact α.add_mem (hAc_mem a ha) (hα_inv _ (hAc_mem b hb))
  have hemb_inj : Set.InjOn emb (Ac : Set _) := fun a ha b hb hab ↦ by
    simp only [emb, hAc_mem a ha, hAc_mem b hb, ↓reduceDIte] at hab
    exact sub_left_injective (hq_inj (congrArg Subtype.val (e.injective hab)))
  have hembS_inj : Set.InjOn embS (Finset.sumDilate T_ℤ Ac : Set _) := fun z₁ hz₁ z₂ hz₂ h12 ↦ by
    simp only [embS, hsum_mem z₁ hz₁, hsum_mem z₂ hz₂, ↓reduceDIte] at h12
    exact sub_left_injective (hq_inj (congrArg Subtype.val (e.injective h12)))
  have hstep : ∀ a ∈ Ac, ∀ b ∈ Ac,
      embS (a + T_ℤ b) = emb a + intEndToRat (companionPolyEnd g) (emb b) := fun a ha b hb ↦ by
    have hmab := hsum_mem (a + T_ℤ b) ((Finset.mem_sumDilate T_ℤ Ac _).mpr ⟨a, ha, b, hb, rfl⟩)
    simp only [emb, embS, hAc_mem a ha, hAc_mem b hb, hmab, ↓reduceDIte]
    rw [← hinter ⟨q (b - x₀), hAc_mem b hb⟩, ← map_add]
    congr 1; apply Subtype.ext
    change q ((a + T_ℤ b) - (x₀ + T_ℤ x₀)) = q (a - x₀) + intEndToRat T_ℤ (q (b - x₀))
    rw [show (a + T_ℤ b) - (x₀ + T_ℤ x₀) = (a - x₀) + T_ℤ (b - x₀) by rw [map_sub]; abel,
      hq_add, hq_T]
  let AQ : Finset (Fin g.natDegree → ℚ) := Ac.image emb
  have hAQ_sum : Finset.sumDilate (intEndToRat (companionPolyEnd g)) AQ =
      (Finset.sumDilate T_ℤ Ac).image embS := by
    ext w; simp only [AQ, Finset.mem_sumDilate, Finset.mem_image]; constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a + T_ℤ b, ⟨a, ha, b, hb, rfl⟩, hstep a ha b hb⟩
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨emb a, ⟨a, ha, rfl⟩, emb b, ⟨b, hb, rfl⟩, (hstep a ha b hb).symm⟩
  obtain ⟨B, hB_card, hB_sum⟩ :=
    rat_to_int_sumDilate_reduction (companionPolyEnd g) (intEndToRat (companionPolyEnd g))
      (intEndToRat_apply_int _) AQ
  exact ⟨B, hB_card.trans (Finset.card_image_of_injOn hemb_inj),
    hB_sum.trans (hAQ_sum ▸ Finset.card_image_of_injOn hembS_inj)⟩

private lemma krylov_submodule_companion {d : ℕ} (T_ℤ : Module.End ℤ (Fin d → ℤ))
    (v : Fin d → ℤ) {r : ℕ} (hr1 : 1 ≤ r) (hrd : r < d)
    (hr_ind : LinearIndependent ℚ (fun j : Fin r ↦ fun i : Fin d ↦ (((T_ℤ ^ j.1) v i : ℤ) : ℚ)))
    (hr_mem : (fun i : Fin d ↦ (((T_ℤ ^ r) v i : ℤ) : ℚ)) ∈
      Submodule.span ℚ (Set.range fun j : Fin r ↦ fun i : Fin d ↦ (((T_ℤ ^ j.1) v i : ℤ) : ℚ))) :
    let α := Submodule.span ℚ
      (Set.range fun j : Fin r ↦ fun i : Fin d ↦ (((T_ℤ ^ j.1) v i : ℤ) : ℚ))
    ∃ (hα_inv : ∀ x ∈ α, intEndToRat T_ℤ x ∈ α) (g : ℤ[X])
      (_ : g ∈ monicIntDivisors T_ℤ.charpoly) (e : α ≃ₗ[ℚ] (Fin g.natDegree → ℚ)),
      ∀ x : α, e ((intEndToRat T_ℤ).restrict hα_inv x) =
        intEndToRat (companionPolyEnd g) (e x) := by
  let wQ : ℕ → (Fin d → ℚ) := fun k i ↦ (((T_ℤ ^ k) v i : ℤ) : ℚ)
  let α : Submodule ℚ (Fin d → ℚ) := Submodule.span ℚ (Set.range fun j : Fin r ↦ wQ j.1)
  have hstep_w : ∀ m, intEndToRat T_ℤ (wQ m) = wQ (m + 1) := fun m ↦ by
    rw [show wQ m = (intEndToRat T_ℤ ^ m) (fun i ↦ (v i : ℚ)) from krylov_pow_rat T_ℤ v m,
      show wQ (m + 1) = (intEndToRat T_ℤ ^ (m + 1)) (fun i ↦ (v i : ℚ)) from
        krylov_pow_rat T_ℤ v (m + 1), pow_succ', mul_apply_eq_comp]
  have hα_inv : ∀ x ∈ α, intEndToRat T_ℤ x ∈ α := fun x hx ↦
    Submodule.span_induction (by
      rintro _ ⟨j, rfl⟩; rw [hstep_w]
      by_cases hlt : j.1 + 1 < r
      · exact Submodule.subset_span ⟨⟨j.1 + 1, hlt⟩, rfl⟩
      · rw [show j.1 + 1 = r by omega]; exact hr_mem)
      (by simp) (fun _ _ _ _ hu hv ↦ by rw [map_add]; exact α.add_mem hu hv)
      (fun c _ _ hu ↦ by rw [map_smul]; exact α.smul_mem c hu) hx
  let bα : Module.Basis (Fin r) ℚ α := Module.Basis.span hr_ind
  have hbα_val : ∀ j : Fin r, (bα j : Fin d → ℚ) = wQ j.1 := fun j ↦ by
    change ((Module.Basis.span hr_ind j : α) : Fin d → ℚ) = wQ j.1
    rw [Module.Basis.span_apply]
  let Tα : Module.End ℚ α := (intEndToRat T_ℤ).restrict hα_inv
  have hTα_val : ∀ m : ℕ, ((Tα ^ m) (bα ⟨0, by omega⟩) : Fin d → ℚ) = wQ m := fun m ↦ by
    induction m with
    | zero => simpa using hbα_val ⟨0, by omega⟩
    | succ m ihm =>
      rw [pow_succ', mul_apply_eq_comp]
      change intEndToRat T_ℤ ((Tα ^ m) (bα ⟨0, by omega⟩) : Fin d → ℚ) = wQ (m + 1)
      rw [ihm, hstep_w]
  have hTα_pow : ∀ (k : ℕ) (hk : k < r), (Tα ^ k) (bα ⟨0, by omega⟩) = bα ⟨k, hk⟩ := fun k hk ↦
    Subtype.ext ((hTα_val k).trans (hbα_val ⟨k, hk⟩).symm)
  let c : Fin r → ℚ := fun j ↦ bα.repr ⟨wQ r, hr_mem⟩ j
  have hwQ_r_eq : (⟨wQ r, hr_mem⟩ : α) = ∑ j : Fin r, c j • bα j :=
    (bα.sum_repr ⟨wQ r, hr_mem⟩).symm
  let gQ : ℚ[X] := Polynomial.X ^ r - ∑ j : Fin r, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)
  have hsum_deg_lt : (∑ j : Fin r, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)).degree <
      (Polynomial.X ^ r : ℚ[X]).degree := by
    rw [Polynomial.degree_X_pow]
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _)
      ((Finset.sup_lt_iff (WithBot.bot_lt_coe r)).mpr fun j _ ↦ ?_)
    calc (Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)).degree
        ≤ (Polynomial.C (c j)).degree + (Polynomial.X ^ (j : ℕ)).degree :=
          Polynomial.degree_mul_le _ _
      _ ≤ 0 + (j : ℕ) := by
          gcongr
          · exact Polynomial.degree_C_le
          · rw [Polynomial.degree_X_pow]
      _ < (r : WithBot ℕ) := by rw [zero_add]; exact WithBot.coe_lt_coe.mpr j.isLt
  have hgQ_monic : gQ.Monic := (Polynomial.monic_X_pow r).sub_of_left hsum_deg_lt
  have hgQ_deg : gQ.natDegree = r := by
    have hdeg := Polynomial.degree_sub_eq_left_of_degree_lt hsum_deg_lt
    rw [Polynomial.degree_X_pow] at hdeg
    exact Polynomial.natDegree_eq_of_degree_eq_some hdeg
  have hTα_pow_r : (Tα ^ r) (bα ⟨0, by omega⟩) = ⟨wQ r, hr_mem⟩ := Subtype.ext (hTα_val r)
  have haeval_Tα : Polynomial.aeval Tα gQ (bα ⟨0, by omega⟩) = 0 := by
    simp only [gQ, map_sub, map_pow, map_sum, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
      LinearMap.sub_apply, LinearMap.sum_apply, mul_apply_eq_comp]
    rw [hTα_pow_r, hwQ_r_eq, show ∑ j : Fin r,
        ((algebraMap ℚ (Module.End ℚ α)) (c j)) ((Tα ^ (j : ℕ)) (bα ⟨0, by omega⟩)) =
        ∑ j : Fin r, c j • bα j from
      Finset.sum_congr rfl fun j _ ↦ by rw [hTα_pow j.1 j.isLt, Module.algebraMap_end_apply],
      sub_self]
  have hgQ_dvd : gQ ∣ T_ℤ.charpoly.map (algebraMap ℤ ℚ) := by
    rw [← LinearMap.charpoly_rat_eq_map_int T_ℤ (intEndToRat T_ℤ) (intEndToRat_apply_int _),
      ← charpoly_eq_of_cyclic_aeval_zero hr1 bα Tα gQ hgQ_monic hgQ_deg hTα_pow haeval_Tα]
    exact ⟨(α.mapQ α (intEndToRat T_ℤ) hα_inv).charpoly,
      LinearMap.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ α (intEndToRat T_ℤ) hα_inv⟩
  obtain ⟨g, hg_monic, _, hg_map⟩ :=
    exists_monic_int_map_eq_of_dvd T_ℤ.charpoly_monic hgQ_monic hgQ_dvd
  have hg_deg : g.natDegree = r := by
    rw [← hg_monic.natDegree_map (algebraMap ℤ ℚ), hg_map, hgQ_deg]
  have hg_deg1 : 1 ≤ g.natDegree := by omega
  have hchar_deg : T_ℤ.charpoly.natDegree = d := by
    rw [LinearMap.charpoly_natDegree, Module.finrank_fin_fun]
  have hg_mem : g ∈ monicIntDivisors T_ℤ.charpoly :=
    mem_monicIntDivisors_of_dvd T_ℤ.charpoly_monic hg_monic hg_deg1 (by omega) (hg_map ▸ hgQ_dvd)
  have hg_coeff : ∀ j : Fin r, (g.coeff j.1 : ℚ) = -c j := fun j ↦ by
    have h1 := congrArg (fun p : ℚ[X] ↦ p.coeff j.1) hg_map
    rw [Polynomial.coeff_map] at h1
    change (g.coeff j.1 : ℚ) = gQ.coeff j.1 at h1
    rw [h1, show gQ = Polynomial.X ^ r - ∑ k : Fin r, Polynomial.C (c k) * Polynomial.X ^ (k : ℕ)
      from rfl, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_lt j.isLt), zero_sub]
    congr 1
    change (Polynomial.lcoeff ℚ j.1) (∑ k : Fin r, Polynomial.C (c k) * Polynomial.X ^ (k : ℕ)) =
      c j
    rw [map_sum, Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      change (Polynomial.C (c k) * Polynomial.X ^ (k : ℕ)).coeff j.1 = 0
      rw [Polynomial.coeff_C_mul_X_pow,
        ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h).symm hkj]
    · intro h; exact absurd (Finset.mem_univ j) h
  let bα' : Module.Basis (Fin g.natDegree) ℚ α := bα.reindex (finCongr hg_deg.symm)
  have hbα'_eq : ∀ k : Fin g.natDegree, bα' k = bα ⟨k.1, by omega⟩ := fun k ↦ by
    simp only [bα', Module.Basis.reindex_apply, finCongr_symm, finCongr_apply]
    rfl
  let e : α ≃ₗ[ℚ] (Fin g.natDegree → ℚ) := bα'.equivFun
  have hlin : e.toLinearMap.comp Tα = (intEndToRat (companionPolyEnd g)).comp e.toLinearMap := by
    refine bα'.ext fun j ↦ ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    have hej : e (bα' j) = Pi.single j (1 : ℚ) := funext fun i ↦ by
      rw [show e (bα' j) i = if j = i then 1 else 0 from bα'.equivFun_self j i, Pi.single_apply]
      by_cases h : i = j
      · simp [h]
      · simp [h, Ne.symm h]
    rw [hej, show Pi.single j (1 : ℚ) = fun i : Fin g.natDegree ↦
        (((Pi.single j (1 : ℤ) : Fin g.natDegree → ℤ) i : ℤ) : ℚ) by
      ext i; by_cases h : i = j <;> simp [h], intEndToRat_apply_int]
    by_cases hlt : j.1 + 1 < g.natDegree
    · rw [companionPolyEnd_single_of_lt g j hlt,
        show Tα (bα' j) = bα' ⟨j.1 + 1, hlt⟩ by
          rw [hbα'_eq j, hbα'_eq ⟨j.1 + 1, hlt⟩, ← hTα_pow j.1 (by omega),
            ← mul_apply_eq_comp, ← pow_succ', hTα_pow (j.1 + 1) (by omega)]]
      ext i; simp only [e, Module.Basis.equivFun_self, Pi.single_apply]
      by_cases h : i = ⟨j.1 + 1, hlt⟩
      · simp [h]
      · simp [h, Ne.symm h]
    · have hj_eq : j = ⟨g.natDegree - 1, by omega⟩ := Fin.ext (by dsimp; have := j.isLt; omega)
      rw [hj_eq, companionPolyEnd_single_last hg_deg1,
        show Tα (bα' ⟨g.natDegree - 1, by omega⟩) = ⟨wQ r, hr_mem⟩ by
          rw [hbα'_eq, ← hTα_pow (g.natDegree - 1) (by omega), ← mul_apply_eq_comp, ← pow_succ',
            show g.natDegree - 1 + 1 = r by omega, hTα_pow_r], hwQ_r_eq]
      have hsum_b : ∑ k : Fin r, c k • bα k =
          ∑ k : Fin g.natDegree, c ⟨k.1, by omega⟩ • bα' k :=
        Fintype.sum_equiv (finCongr hg_deg.symm) _ _ fun k ↦ by rw [hbα'_eq]; rfl
      rw [hsum_b]; ext i
      simp only [e, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Module.Basis.equivFun_self]
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte, mul_one, Int.cast_neg]; linarith [hg_coeff ⟨i.1, by omega⟩]
      · intro k _ hki; simp [hki]
      · intro h; exact absurd (Finset.mem_univ i) h
  exact ⟨hα_inv, g, hg_mem, e, fun x ↦ LinearMap.congr_fun hlin x⟩

/-- Case 1 (dependent Krylov orbit) inductive lower bound: given the inductive hypothesis for all
strictly smaller dimensions `1 ≤ r < d`, whenever a proper centered progression `P` contains a
dense subset `A'` and has a sufficiently long step `j₀` whose Krylov orbit under `T_ℤ` is linearly
dependent over `ℚ`, we have `|A' + T_ℤ A'| ≥ (H^∘(T_ℤ) - η) |A'|`. -/
theorem case1_dependent_krylov_lower_bound {d : ℕ}
    (T_ℤ : Module.End ℤ (Fin d → ℤ))
    (hdet1 : LinearMap.det (intEndToReal (1 + T_ℤ)) ≠ 0)
    {h_circ : ℝ} (hh : (h_circ : WithTop ℝ) = (intEndToReal T_ℤ).circDilateExpansion)
    (ih : ∀ {r : ℕ}, 1 ≤ r → r < d → ∀ (S_ℤ : Module.End ℤ (Fin r → ℤ)) {hS : ℝ},
      (hS : WithTop ℝ) = (intEndToReal S_ℤ).circDilateExpansion →
      ∀ η > 0, ∃ M₀ : ℕ, ∀ B : Finset (Fin r → ℤ), M₀ ≤ B.card →
        (hS - η) * (B.card : ℝ) ≤ ((Finset.sumDilate S_ℤ B).card : ℝ))
    (F : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ L_min : ℕ, 1 ≤ L_min ∧
      ∀ (P : CenteredProgression (Fin d → ℤ)), P.IsProper →
      ∀ (A' : Finset (Fin d → ℤ)), A'.Nonempty → A' ⊆ P.toFinset →
      (P.toFinset.card : ℝ) ≤ F * (A'.card : ℝ) →
      ∀ (j₀ : Fin P.dim), L_min ≤ P.length j₀ →
      ¬ LinearIndependent ℚ
        (fun j : Fin d ↦ fun i : Fin d ↦ (((T_ℤ ^ (j : ℕ)) (P.step j₀) i : ℤ) : ℚ)) →
      (h_circ - η) * (A'.card : ℝ) ≤ ((Finset.sumDilate T_ℤ A').card : ℝ) := by
  classical
  have hchar_deg : T_ℤ.charpoly.natDegree = d := by
    rw [LinearMap.charpoly_natDegree, Module.finrank_fin_fun]
  have hh_pos : 0 < h_circ := lt_of_lt_of_le zero_lt_one (WithTop.coe_le_coe.mp (by
    rw [hh]; exact LinearMap.one_le_circDilateExpansion (intEndToReal T_ℤ)))
  let divs : Finset ℤ[X] := monicIntDivisors T_ℤ.charpoly
  have hdiv_bound : ∀ g ∈ divs,
      ∃ M_g : ℕ, ∀ B : Finset (Fin g.natDegree → ℤ), M_g ≤ B.card →
        (h_circ - η / 2) * (B.card : ℝ) ≤ ((Finset.sumDilate (companionPolyEnd g) B).card : ℝ) := by
    intro g hg
    obtain ⟨hg_monic, hg_deg1, hg_lt, hg_dvd⟩ := mem_monicIntDivisors_spec hg
    rw [hchar_deg] at hg_lt
    obtain ⟨h_g, hh_g⟩ := WithTop.ne_top_iff_exists.mp
      (LinearMap.circDilateExpansion_ne_top_of_extends hg_deg1 (companionPolyEnd g)
        (intEndToReal (companionPolyEnd g)) (intEndToReal_apply_int _))
    have hh_le_hg : h_circ ≤ h_g := WithTop.coe_le_coe.mp (by
      rw [hh, hh_g]; exact circDilateExpansion_le_companionPolyEnd T_ℤ hg_monic hg_deg1 hg_dvd)
    obtain ⟨M_g, hM_g⟩ := ih hg_deg1 hg_lt (companionPolyEnd g) hh_g (η / 2) (half_pos hη)
    refine ⟨M_g, fun B hB ↦ le_trans ?_ (hM_g B hB)⟩
    have : (0 : ℝ) ≤ (B.card : ℝ) := Nat.cast_nonneg _; nlinarith
  let M_fn : ℤ[X] → ℕ := fun g ↦ if h : g ∈ divs then Classical.choose (hdiv_bound g h) else 0
  let M_max : ℕ := divs.sup M_fn
  let L_min : ℕ := max 1 (Nat.ceil (F * (M_max : ℝ) * h_circ / η))
  refine ⟨L_min, le_max_left _ _, fun P hP A' _hA'_ne hA'P hPcard j₀ hLj₀ hDep ↦ ?_⟩
  have hstep_ne := step_ne_zero_of_proper P hP j₀ (le_trans (le_max_left _ _) hLj₀)
  let wQ : ℕ → (Fin d → ℚ) := fun k i ↦ (((T_ℤ ^ k) (P.step j₀) i : ℤ) : ℚ)
  have hw0_ne : wQ 0 ≠ 0 := fun h0 ↦ hstep_ne (funext fun i ↦ by
    have hi := congrFun h0 i
    simpa [wQ, one_apply_eq_self] using hi)
  obtain ⟨r, hr1, hrd, hr_ind, hr_mem⟩ := exists_krylov_minimal_deg wQ hw0_ne hDep
  let α : Submodule ℚ (Fin d → ℚ) := Submodule.span ℚ (Set.range fun j : Fin r ↦ wQ j.1)
  obtain ⟨hα_inv, g, hg_mem_divs, e, hinter⟩ :=
    krylov_submodule_companion T_ℤ (P.step j₀) hr1 hrd hr_ind hr_mem
  let π : (Fin d → ℤ) → ((Fin d → ℚ) ⧸ α) := fun a ↦ α.mkQ (fun i ↦ (a i : ℚ))
  let cosets : Finset ((Fin d → ℚ) ⧸ α) := A'.image π
  let slice : ((Fin d → ℚ) ⧸ α) → Finset (Fin d → ℤ) := fun c ↦ A'.filter (fun a ↦ π a = c)
  have hcoset_cnt : cosets.card * (2 * P.length j₀ + 1) ≤ P.toFinset.card :=
    coset_count_bound P hP A' hA'P j₀ α (Submodule.subset_span ⟨⟨0, by omega⟩, by simp [wQ]⟩)
  have hdisj := coset_sumDilate_pairwiseDisjoint T_ℤ hdet1 α hα_inv A'
  let S_large := cosets.filter (fun c ↦ M_max ≤ (slice c).card)
  let S_small := cosets.filter (fun c ↦ (slice c).card < M_max)
  have hpart_A' : ∑ c ∈ cosets, (slice c).card = A'.card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext a
      simp only [Finset.mem_biUnion, cosets, slice, Finset.mem_image, Finset.mem_filter]
      exact ⟨fun ⟨_, _, ha, _⟩ ↦ ha, fun ha ↦ ⟨π a, ⟨a, ha, rfl⟩, ha, rfl⟩⟩
    · intro c₁ _ c₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
      exact fun a ha₁ ha₂ ↦
        hne ((Finset.mem_filter.mp ha₁).2.symm.trans (Finset.mem_filter.mp ha₂).2)
  have hsplit_sum : ∑ c ∈ S_large, (slice c).card + ∑ c ∈ S_small, (slice c).card = A'.card := by
    rw [← Finset.sum_union (Finset.disjoint_left.mpr fun c h1 h2 ↦ by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega),
      show S_large ∪ S_small = cosets by
        ext c; simp only [S_large, S_small, Finset.mem_union, Finset.mem_filter]
        exact ⟨fun h ↦ h.elim And.left And.left, fun h ↦ by
          by_cases hle : M_max ≤ (slice c).card
          · exact Or.inl ⟨h, hle⟩
          · exact Or.inr ⟨h, by omega⟩⟩, hpart_A']
  have hlarge_bound : ∀ c ∈ S_large,
      (h_circ - η / 2) * ((slice c).card : ℝ) ≤ ((Finset.sumDilate T_ℤ (slice c)).card : ℝ) := by
    intro c hc
    obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hc).1
    obtain ⟨B, hB_card, hB_sum⟩ := coset_slice_reduction T_ℤ α hα_inv g e hinter (slice (π a₀))
      ⟨a₀, Finset.mem_filter.mpr ⟨ha₀, rfl⟩⟩ fun a ha b hb ↦ by
        rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, sub_eq_zero]
        exact (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm
    have hMg_le : Classical.choose (hdiv_bound g hg_mem_divs) ≤ B.card := by
      have hle_sup : M_fn g ≤ M_max := Finset.le_sup hg_mem_divs
      have hfn_eq : M_fn g = Classical.choose (hdiv_bound g hg_mem_divs) := by
        dsimp only [M_fn]
        split_ifs with h
        · rfl
        · exact absurd hg_mem_divs h
      have hc_size : M_max ≤ (slice (π a₀)).card := (Finset.mem_filter.mp hc).2
      omega
    have hB_lb := Classical.choose_spec (hdiv_bound g hg_mem_divs) B hMg_le
    rwa [hB_card, hB_sum] at hB_lb
  have hlarge_sum :
      (h_circ - η / 2) * ((∑ c ∈ S_large, (slice c).card : ℕ) : ℝ) ≤
        ((Finset.sumDilate T_ℤ A').card : ℝ) := by
    have hcard_biU : ∑ c ∈ S_large, (Finset.sumDilate T_ℤ (slice c)).card ≤
      (Finset.sumDilate T_ℤ A').card := by
      rw [← Finset.card_biUnion (hdisj.subset (Finset.filter_subset _ _))]
      refine Finset.card_le_card fun z hz ↦ ?_
      obtain ⟨c, _, hzc⟩ := Finset.mem_biUnion.mp hz
      obtain ⟨a, ha, b, hb, rfl⟩ := (Finset.mem_sumDilate T_ℤ (slice c) z).mp hzc
      exact (Finset.mem_sumDilate T_ℤ A' _).mpr ⟨a, (Finset.mem_filter.mp ha).1, b,
        (Finset.mem_filter.mp hb).1, rfl⟩
    calc (h_circ - η / 2) * ((∑ c ∈ S_large, (slice c).card : ℕ) : ℝ)
        = ∑ c ∈ S_large, (h_circ - η / 2) * ((slice c).card : ℝ) := by
          rw [Nat.cast_sum, Finset.mul_sum]
      _ ≤ ∑ c ∈ S_large, ((Finset.sumDilate T_ℤ (slice c)).card : ℝ) :=
        Finset.sum_le_sum hlarge_bound
      _ ≤ ((Finset.sumDilate T_ℤ A').card : ℝ) := by rw [← Nat.cast_sum]; exact_mod_cast hcard_biU
  have hsmall_nat : ∑ c ∈ S_small, (slice c).card ≤ cosets.card * M_max :=
    (Finset.sum_le_sum fun c hc ↦ le_of_lt (Finset.mem_filter.mp hc).2).trans
      (by
        rw [Finset.sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (Finset.card_filter_le _ _))
  have hcoset_real : (cosets.card : ℝ) * (2 * (L_min : ℝ) + 1) ≤ F * (A'.card : ℝ) := by
    have h2 : ((cosets.card * (2 * L_min + 1) : ℕ) : ℝ) ≤ (P.toFinset.card : ℝ) := by
      have hmul : cosets.card * (2 * L_min + 1) ≤ cosets.card * (2 * P.length j₀ + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      exact_mod_cast le_trans hmul hcoset_cnt
    push_cast at h2; exact le_trans h2 hPcard
  have hsmall_bound :
      ((∑ c ∈ S_small, (slice c).card : ℕ) : ℝ) * h_circ ≤ (η / 2) * (A'.card : ℝ) := by
    have hpos_den : (0 : ℝ) < 2 * (L_min : ℝ) + 1 := by positivity
    have h1 : ((∑ c ∈ S_small, (slice c).card : ℕ) : ℝ) ≤ (cosets.card : ℝ) * (M_max : ℝ) := by
      exact_mod_cast hsmall_nat
    have h2 : (cosets.card : ℝ) ≤ F * (A'.card : ℝ) / (2 * (L_min : ℝ) + 1) :=
      (le_div_iff₀ hpos_den).mpr hcoset_real
    have hL_ceil : F * (M_max : ℝ) * h_circ / η ≤ (L_min : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
    have h4 : F * (M_max : ℝ) * h_circ / (2 * (L_min : ℝ) + 1) ≤ η / 2 := by
      rw [div_le_iff₀ hpos_den]
      have := mul_le_mul_of_nonneg_left hL_ceil (le_of_lt hη)
      rw [mul_div_cancel₀ _ (ne_of_gt hη)] at this; linarith
    have hMh : 0 ≤ (M_max : ℝ) * h_circ := by positivity
    calc ((∑ c ∈ S_small, (slice c).card : ℕ) : ℝ) * h_circ
        ≤ (cosets.card : ℝ) * ((M_max : ℝ) * h_circ) := by nlinarith
      _ ≤ (F * (A'.card : ℝ) / (2 * (L_min : ℝ) + 1)) * ((M_max : ℝ) * h_circ) :=
          mul_le_mul_of_nonneg_right h2 hMh
      _ = (F * (M_max : ℝ) * h_circ / (2 * (L_min : ℝ) + 1)) * (A'.card : ℝ) := by ring
      _ ≤ (η / 2) * (A'.card : ℝ) := mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg _)
  have hsplit_real :
      ((∑ c ∈ S_large, (slice c).card : ℕ) : ℝ) + ((∑ c ∈ S_small, (slice c).card : ℕ) : ℝ) =
        (A'.card : ℝ) := by exact_mod_cast hsplit_sum
  have hsmall_nonneg : (0 : ℝ) ≤ ((∑ c ∈ S_small, (slice c).card : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith

end DependentKrylov

end Papers.arxiv_2311_09399

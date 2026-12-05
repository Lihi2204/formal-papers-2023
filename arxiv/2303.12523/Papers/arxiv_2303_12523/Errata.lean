module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Labib Haddad, Charles Helou, "Variations on
   a result of Granville about polynomial invariance", arXiv:2303.12523 (v1),
   https://arxiv.org/abs/2303.12523v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Papers.arxiv_2303_12523.AffineCyclicInvariants
public import Papers.arxiv_2303_12523.CauchyPolynomials
public import Papers.arxiv_2303_12523.MultivariateVariation

import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Tactic.NormNum.Prime

/-!
# Source Discrepancy Counterexamples and Non-Vacuity Witnesses (`arXiv:2303.12523v1`)

This module formalizes concrete counterexamples on genuine polynomial domains for the statement
discrepancies documented in `README.md#formalization-notes`, together with joint
satisfiability witnesses on non-degenerate intended-domain objects.

## Main declarations

* `Papers.arxiv_2303_12523.charPCounterPoly_not_isAdequate` and
  `Papers.arxiv_2303_12523.algClosureCharTwo_not_isAdequate`: counterexamples over `𝔽_ℓ` and
  `AlgebraicClosure (ZMod 2)` showing that `C ≠ ∅` and `T^ℓ = id` do not imply adequacy in
  positive characteristic (Lemma 3 and Complement (i)→(iii), (ii)→(iii), `main.tex:275–327`).
* `Papers.arxiv_2303_12523.charTwo_alaGranville_not_twoAdequate`: counterexample over `𝔽_2`
  showing that `p = -z + 1` is *à la Granville* without being `2`-adequate (`main.tex:192`).
* `Papers.arxiv_2303_12523.eqNine_missing_leadingCoeff_counterexample`: counterexample over
  `ℚ[z]` showing that `q^{m-1}(mr + v) ≠ v` when `u ≠ 1`, while `q^{m-1}(u m r + v) = v` holds
  (`main.tex:323`).
* `Papers.arxiv_2303_12523.cauchyK_five_eval_one_ne_zero`: verification that `K_5(1) = 30 ≠ 0`
  (`main.tex:48`).
* `Papers.arxiv_2303_12523.complexCubicAdequate_joint_witness` and
  `Papers.arxiv_2303_12523.cauchyFive_joint_witness`: joint satisfiability checks on concrete
  non-trivial `3`-adequate and Granville-invariant systems.
-/

public section

namespace Papers.arxiv_2303_12523

section PositiveCharacteristicCounterexamples

/-- The additive translation `p(z) = z + 1` in `(ZMod ℓ)[z]`. -/
noncomputable def charPCounterPoly (ℓ : ℕ) : Polynomial (ZMod ℓ) :=
  Polynomial.X + 1

/-- The invariant polynomial `F(z) = z^ℓ - z` in `(ZMod ℓ)[z]`. -/
noncomputable def charPCounterInvariant (ℓ : ℕ) : Polynomial (ZMod ℓ) :=
  Polynomial.X ^ ℓ - Polynomial.X

/-- Over any prime field `𝔽_ℓ`, `p(z) = z + 1` satisfies `T^ℓ = id`, `z^ℓ - z ∈ C` (hence
`C ≠ ∅`), and yet `p` is not adequate (refuting Lemma 3 and Complement (i)→(iii), (ii)→(iii)
when `char(K) > 0`). -/
theorem charPCounterPoly_not_isAdequate (ℓ : ℕ) [Fact ℓ.Prime] :
    1 ≤ ℓ ∧
      (varTransform (charPCounterPoly ℓ))^[ℓ] = id ∧
      charPCounterInvariant ℓ ∈ properInvariants (charPCounterPoly ℓ) ∧
      (properInvariants (charPCounterPoly ℓ)).Nonempty ∧
      ¬ IsAdequate (charPCounterPoly ℓ) := by
  have hp : ℓ.Prime := Fact.out
  have h1 : 1 ≤ ℓ := hp.one_lt.le
  have hp_lin :
      charPCounterPoly ℓ = Polynomial.C (1 : ZMod ℓ) * Polynomial.X + Polynomial.C 1 := by
    simp [charPCounterPoly]
  have hT : (varTransform (charPCounterPoly ℓ))^[ℓ] = id := by
    rw [varTransform_iterate_eq_id_iff, hp_lin, iterPoly_eq_of_linear]
    have hsum : (∑ _i ∈ Finset.range ℓ, (1 : ZMod ℓ)) = (ℓ : ZMod ℓ) := by simp
    simp [hsum, CharP.cast_eq_zero]
  have hF_fix :
      (charPCounterInvariant ℓ).comp (charPCounterPoly ℓ) = charPCounterInvariant ℓ := by
    simp only [charPCounterInvariant, charPCounterPoly, Polynomial.sub_comp, Polynomial.pow_comp,
      Polynomial.X_comp]
    rw [add_pow_char]
    ring
  have hF_deg : (charPCounterInvariant ℓ).natDegree = ℓ := by
    have hlt : (Polynomial.X : Polynomial (ZMod ℓ)).natDegree <
        (Polynomial.X ^ ℓ : Polynomial (ZMod ℓ)).natDegree := by
      simp [hp.one_lt]
    rw [charPCounterInvariant, Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt,
      Polynomial.natDegree_X_pow]
  have hF_notC : charPCounterInvariant ℓ ∉ Set.range Polynomial.C := by
    rintro ⟨c, hc⟩
    have := congrArg Polynomial.natDegree hc
    rw [Polynomial.natDegree_C, hF_deg] at this
    exact hp.ne_zero this.symm
  have hF_mem : charPCounterInvariant ℓ ∈ properInvariants (charPCounterPoly ℓ) :=
    (mem_properInvariants_iff _ _).mpr ⟨hF_fix, hF_notC⟩
  have hnot_adq : ¬ IsAdequate (charPCounterPoly ℓ) := by
    rw [isAdequate_def]
    rintro ⟨m, _, hord⟩
    rcases (isAdequateOfOrder_def _ m).mp hord with ⟨rfl, hpx⟩ | ⟨hm, q, r, hq, hpq⟩
    · have hc0 := congrArg (fun f : Polynomial (ZMod ℓ) ↦ f.coeff 0) hpx
      simp [charPCounterPoly] at hc0
    · have hc1 := congrArg (fun f : Polynomial (ZMod ℓ) ↦ f.coeff 1) hpq
      simp [charPCounterPoly, Polynomial.coeff_one] at hc1
      have hq1 : q = 1 := hc1.symm
      subst hq1
      exact hm.ne' (Nat.dvd_one.mp (hq.dvd_of_pow_eq_one 1 (pow_one 1)))
  exact ⟨h1, hT, hF_mem, ⟨charPCounterInvariant ℓ, hF_mem⟩, hnot_adq⟩

/-- Even over the algebraically closed field `AlgebraicClosure (ZMod 2)` (which contains all odd
roots of unity), `p(z) = z + 1` has `T^2 = id` and `z^2 - z ∈ C`, yet `p` is not adequate. -/
theorem algClosureCharTwo_not_isAdequate :
    let p : Polynomial (AlgebraicClosure (ZMod 2)) := Polynomial.X + 1
    let F : Polynomial (AlgebraicClosure (ZMod 2)) := Polynomial.X ^ 2 - Polynomial.X
    (varTransform p)^[2] = id ∧
      F ∈ properInvariants p ∧
      ¬ IsAdequate p := by
  intro p F
  have hp_lin :
      p = Polynomial.C (1 : AlgebraicClosure (ZMod 2)) * Polynomial.X + Polynomial.C 1 := by
    simp [p]
  have hT : (varTransform p)^[2] = id := by
    rw [varTransform_iterate_eq_id_iff, hp_lin, iterPoly_eq_of_linear]
    have h2 : (2 : AlgebraicClosure (ZMod 2)) = 0 :=
      CharP.cast_eq_zero (AlgebraicClosure (ZMod 2)) 2
    have hsum : (∑ _i ∈ Finset.range 2, (1 : AlgebraicClosure (ZMod 2))) = 0 := by
      have : (∑ _i ∈ Finset.range 2, (1 : AlgebraicClosure (ZMod 2))) =
          (2 : AlgebraicClosure (ZMod 2)) := by simp
      rw [this, h2]
    simp [hsum]
  have hF_fix : F.comp p = F := by
    simp only [F, p, Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.X_comp]
    rw [add_pow_char]
    ring
  have hF_deg : F.natDegree = 2 := by
    have hlt : (Polynomial.X : Polynomial (AlgebraicClosure (ZMod 2))).natDegree <
        (Polynomial.X ^ 2 : Polynomial (AlgebraicClosure (ZMod 2))).natDegree := by
      simp
    rw [show F = Polynomial.X ^ 2 - Polynomial.X from rfl,
      Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  have hF_notC : F ∉ Set.range Polynomial.C := by
    rintro ⟨c, hc⟩
    have := congrArg Polynomial.natDegree hc
    rw [Polynomial.natDegree_C, hF_deg] at this
    omega
  have hnot_adq : ¬ IsAdequate p := by
    rw [isAdequate_def]
    rintro ⟨m, _, hord⟩
    rcases (isAdequateOfOrder_def _ m).mp hord with ⟨rfl, hpx⟩ | ⟨hm, q, r, hq, hpq⟩
    · have hc0 := congrArg (fun f : Polynomial (AlgebraicClosure (ZMod 2)) ↦ f.coeff 0) hpx
      simp [p] at hc0
    · have hc1 := congrArg (fun f : Polynomial (AlgebraicClosure (ZMod 2)) ↦ f.coeff 1) hpq
      simp [p, Polynomial.coeff_one] at hc1
      have hq1 : q = 1 := hc1.symm
      subst hq1
      exact hm.ne' (Nat.dvd_one.mp (hq.dvd_of_pow_eq_one 1 (pow_one 1)))
  exact ⟨hT, (mem_properInvariants_iff _ _).mpr ⟨hF_fix, hF_notC⟩, hnot_adq⟩

/-- Multivariate positive-characteristic counterexample in `𝔽_ℓ[x₁, z]` (`n = 1`):
`p(x₁, z) = z + 1` has `T^ℓ = id` and `z^ℓ - z ∈ C`, yet `¬ MvIsAdequate p`. -/
theorem mvCharPCounterPoly_not_mvIsAdequate (ℓ : ℕ) [Fact ℓ.Prime] :
    let p : MvPolynomial (Fin 2) (ZMod ℓ) := MvPolynomial.X 1 + 1
    (mvVarTransform p)^[ℓ] = id ∧
      (mvProperInvariants p).Nonempty ∧
      ¬ MvIsAdequate p := by
  intro p
  have hp : ℓ.Prime := Fact.out
  set p1 : Polynomial (MvPolynomial (Fin 1) (ZMod ℓ)) := Polynomial.X + 1
  set F1 : Polynomial (MvPolynomial (Fin 1) (ZMod ℓ)) := Polynomial.X ^ ℓ - Polynomial.X
  have heq : mvEquiv (ZMod ℓ) 1 p = p1 := by
    have hx1 : (mvEquiv (ZMod ℓ) 1) (MvPolynomial.X (Fin.last 1)) = Polynomial.X :=
      mvEquiv_X_last (ZMod ℓ) 1
    have hlast : (Fin.last 1 : Fin 2) = 1 := rfl
    rw [hlast] at hx1
    simp [p, p1, hx1]
  have hp1_lin : p1 = Polynomial.C 1 * Polynomial.X + Polynomial.C 1 := by
    simp [p1]
  have hT1 : (varTransform p1)^[ℓ] = id := by
    rw [varTransform_iterate_eq_id_iff, hp1_lin, iterPoly_eq_of_linear]
    have hsum : (∑ _i ∈ Finset.range ℓ, (1 : MvPolynomial (Fin 1) (ZMod ℓ))) =
        (ℓ : MvPolynomial (Fin 1) (ZMod ℓ)) := by simp
    simp [hsum, CharP.cast_eq_zero]
  have hT : (mvVarTransform p)^[ℓ] = id := by
    ext G : 1
    apply (mvEquiv (ZMod ℓ) 1).injective
    rw [mvEquiv_mvVarTransform_iterate, heq, hT1, id_eq, id_eq]
  have hF1_fix : F1.comp p1 = F1 := by
    simp only [F1, p1, Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.X_comp]
    rw [add_pow_char]
    ring
  have hF1_deg : F1.natDegree = ℓ := by
    have hlt : (Polynomial.X : Polynomial (MvPolynomial (Fin 1) (ZMod ℓ))).natDegree <
        (Polynomial.X ^ ℓ : Polynomial (MvPolynomial (Fin 1) (ZMod ℓ))).natDegree := by
      simp [hp.one_lt]
    rw [show F1 = Polynomial.X ^ ℓ - Polynomial.X from rfl,
      Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  have hF1_notC : F1 ∉ Set.range Polynomial.C := by
    rintro ⟨c, hc⟩
    have := congrArg Polynomial.natDegree hc
    rw [Polynomial.natDegree_C, hF1_deg] at this
    exact hp.ne_zero this.symm
  have hC : (mvProperInvariants p).Nonempty := by
    refine ⟨(mvEquiv (ZMod ℓ) 1).symm F1, ?_⟩
    rw [← mvEquiv_mem_properInvariants_iff, AlgEquiv.apply_symm_apply, heq]
    exact (mem_properInvariants_iff _ _).mpr ⟨hF1_fix, hF1_notC⟩
  have hnot : ¬ MvIsAdequate p := by
    intro hadq
    have hadq1 : IsAdequate p1 := by
      rw [← heq]
      exact (mvIsAdequate_iff_isAdequate p).mp hadq
    rw [isAdequate_def] at hadq1
    rcases hadq1 with ⟨m, _, hord⟩
    rcases (isAdequateOfOrder_def _ m).mp hord with ⟨rfl, hpx⟩ | ⟨hm, q, r, hq, hpq⟩
    · have hc0 := congrArg (fun f : Polynomial (MvPolynomial (Fin 1) (ZMod ℓ)) ↦ f.coeff 0) hpx
      simp [p1] at hc0
    · have hc1 := congrArg (fun f : Polynomial (MvPolynomial (Fin 1) (ZMod ℓ)) ↦ f.coeff 1) hpq
      simp [p1, Polynomial.coeff_one] at hc1
      have hq1 : q = 1 := hc1.symm
      subst hq1
      exact hm.ne' (Nat.dvd_one.mp (hq.dvd_of_pow_eq_one 1 (pow_one 1)))
  exact ⟨hT, hC, hnot⟩

end PositiveCharacteristicCounterexamples

section CharacteristicTwoGranvilleCounterexample

/-- Over `𝔽_2` (`ZMod 2`), `p(z) = -z + 1` is *à la Granville* (and `T^2 = id`), yet `p` is not
`2`-adequate because `𝔽_2` has no primitive `2`-nd root of unity (`main.tex:192`). -/
theorem charTwo_alaGranville_not_twoAdequate :
    let p : Polynomial (ZMod 2) := -Polynomial.X + Polynomial.C 1
    IsAlaGranville p ∧ ¬ IsAdequateOfOrder p 2 := by
  intro p
  refine ⟨(isAlaGranville_def p).mpr ⟨1, rfl⟩, ?_⟩
  intro hord
  rcases (isAdequateOfOrder_def p 2).mp hord with ⟨h1, _⟩ | ⟨_, q, r, hq, hpq⟩
  · omega
  · have hc1 := congrArg (fun f : Polynomial (ZMod 2) ↦ f.coeff 1) hpq
    simp only [p, Polynomial.coeff_add, Polynomial.coeff_neg, Polynomial.coeff_X,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C, one_ne_zero, ↓reduceIte, add_zero] at hc1
    have hq1 : q = 1 := by
      have : (-1 : ZMod 2) = 1 := rfl
      rw [this] at hc1
      exact hc1.symm
    subst hq1
    have h21 : (2 : ℕ) = 1 := Nat.dvd_one.mp (hq.dvd_of_pow_eq_one 1 (pow_one 1))
    omega

end CharacteristicTwoGranvilleCounterexample

section EquationNineAndRootTypo

/-- Counterexample to the printed Eq. (9) (`q^{m-1}(mr + v) = v`, `main.tex:323`) over `ℚ[z]`:
with `p(z) = -z + 1` (`q = -1`, `r = 1`) and `F(z) = 2 z (-z + 1) = -2 z^2 + 2 z ∈ C` (`m = 2`,
`u = -2`, `v = 2`), the printed Eq. (9) gives `-4 = 2` (false), while the repaired Eq. (9)
`q^{m-1}(u m r + v) = v` gives `2 = 2`. -/
theorem eqNine_missing_leadingCoeff_counterexample :
    let p : Polynomial ℚ := -Polynomial.X + Polynomial.C 1
    let F : Polynomial ℚ := Polynomial.C (-2) * Polynomial.X ^ 2 + Polynomial.C 2 * Polynomial.X
    let q : ℚ := -1
    let r : ℚ := 1
    let m : ℕ := F.natDegree
    let u : ℚ := F.leadingCoeff
    let v : ℚ := F.coeff (m - 1)
    F ∈ properInvariants p ∧
      m = 2 ∧
      q ^ (m - 1) * ((m : ℚ) * r + v) ≠ v ∧
      q ^ (m - 1) * (u * (m : ℚ) * r + v) = v := by
  intro p F q r m u v
  have hF_fix : F.comp p = F := by
    simp only [F, p, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp]
    have hc2 : Polynomial.C (-2 : ℚ) * (-Polynomial.X + Polynomial.C 1) ^ 2 +
        Polynomial.C 2 * (-Polynomial.X + Polynomial.C 1) =
        Polynomial.C (-2 : ℚ) * Polynomial.X ^ 2 + Polynomial.C 2 * Polynomial.X := by
      simp only [map_neg, map_ofNat, map_one]
      ring
    exact hc2
  have hm : m = 2 := by
    have hlt : (Polynomial.C (2 : ℚ) * Polynomial.X).natDegree <
        (Polynomial.C (-2 : ℚ) * Polynomial.X ^ 2).natDegree := by
      rw [Polynomial.natDegree_C_mul_X _ (by norm_num),
        Polynomial.natDegree_C_mul_X_pow 2 (-2) (by norm_num)]
      omega
    rw [show m = F.natDegree from rfl,
      Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt,
      Polynomial.natDegree_C_mul_X_pow 2 (-2) (by norm_num)]
  have hF_notC : F ∉ Set.range Polynomial.C := by
    rintro ⟨c, hc⟩
    have := congrArg Polynomial.natDegree hc
    rw [Polynomial.natDegree_C, ← show m = F.natDegree from rfl, hm] at this
    omega
  have hu : u = -2 := by
    rw [show u = F.leadingCoeff from rfl, Polynomial.leadingCoeff,
      ← show m = F.natDegree from rfl, hm]
    simp [F]
  have hv : v = 2 := by
    rw [show v = F.coeff (m - 1) from rfl, hm]
    simp [F]
  refine ⟨(mem_properInvariants_iff _ _).mpr ⟨hF_fix, hF_notC⟩, hm, ?_, ?_⟩
  · rw [hm, hv]
    norm_num [q, r]
  · rw [hm, hu, hv]
    norm_num [q, r]

/-- Counterexample to the prose slip *"so `0` and `1` are simple roots of `K_p`"* (`main.tex:48`):
for `p = 5`, `K_5(0) = K_5(-1) = 0`, whereas `K_5(1) = 30 ≠ 0`. -/
theorem cauchyK_five_eval_one_ne_zero :
    (cauchyK ℤ 5).eval 0 = 0 ∧
      (cauchyK ℤ 5).eval (-1) = 0 ∧
      (cauchyK ℤ 5).eval 1 = 30 ∧
      (cauchyK ℤ 5).eval 1 ≠ 0 := by
  refine ⟨cauchyK_eval_zero ℤ (by decide), cauchyK_eval_neg_one ℤ (by decide), ?_, ?_⟩
  · rw [cauchyK_def]
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one]
    norm_num
  · rw [cauchyK_def]
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one]
    norm_num

end EquationNineAndRootTypo

section JointNonVacuityWitnesses

/-- Non-degenerate intended-domain witness for `m = 3` in characteristic `0`: in `ℂ[x, z]`,
`p(x, z) = ζ_3 z + x` with `ζ_3 = exp(2πi/3)` is `3`-adequate (`r = x ≠ 0`), its invariant
generator `b = z (ζ_3 z + x) (ζ_3^2 z + (ζ_3 + 1) x)` has `z`-degree `3`, lies in `C`, and
generates the invariant subalgebra `B = ℂ[x][b]`. -/
theorem complexCubicAdequate_joint_witness :
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
    let r : MvPolynomial (Fin 1) ℂ := MvPolynomial.X 0
    let p : MvPolynomial (Fin 2) ℂ :=
      MvPolynomial.C ζ * MvPolynomial.X 1 + MvPolynomial.rename (Fin.last 1).succAbove r
    MvIsAdequateOfOrder p 3 ∧
      (mvVarTransform p)^[3] = id ∧
      mvInvariantGenerator p 3 ∈ mvProperInvariants p ∧
      mvDegZ (mvInvariantGenerator p 3) = 3 ∧
      mvInvariantSubalgebra p =
        Algebra.adjoin ℂ
          (Set.range (fun i : Fin 1 ↦ MvPolynomial.X i.castSucc) ∪
            {mvInvariantGenerator p 3}) := by
  intro ζ r p
  have hζ : IsPrimitiveRoot ζ 3 := Complex.isPrimitiveRoot_exp 3 (by decide)
  have hp : MvIsAdequateOfOrder p 3 :=
    (mvIsAdequateOfOrder_def p 3).mpr (Or.inr ⟨by decide, ζ, hζ, r, rfl⟩)
  have hT := mvVarTransform_iterate_eq_id_of_mvIsAdequateOfOrder hp
  obtain ⟨_, _, hbC⟩ := mvInvariantGenerator_mem_mvProperInvariants_of_iterate_eq_id (by decide) hT
  have hdeg : mvDegZ (mvInvariantGenerator p 3) = 3 := by
    rw [mvDegZ_apply, mvEquiv_mvInvariantGenerator]
    exact natDegree_invariantGenerator_of_isAdequateOfOrder
      ((mvIsAdequateOfOrder_iff_isAdequateOfOrder p 3).mp hp)
  exact ⟨hp, hT, hbC, hdeg, mvInvariantSubalgebra_eq_adjoin hp⟩

/-- Non-degenerate witness for `p = 5` in `ℤ[x, y, z]`: `C_5 = 1`, `E_{2,5} = x^2 + xy + y^2`,
`E_{3,5} = b + E_{2,5}` where `b = z(x + y + z)` (`a_0 = 1`, `a_1 = E_{2,5}`), and
`a_1 + x y a_0 = (x + y)^2`. -/
theorem cauchyFive_joint_witness :
    cauchyPoly 5 = 1 ∧
      cauchyE2 5 = MvPolynomial.X 0 ^ 2 + MvPolynomial.X 0 * MvPolynomial.X 1 +
        MvPolynomial.X 1 ^ 2 ∧
      cauchyE3 5 = granvilleGenerator ℤ + MvPolynomial.rename Fin.castSucc (cauchyE2 5) ∧
      cauchyE3_bCoeff 5 0 = 1 ∧
      cauchyE3_bCoeff 5 1 = cauchyE2 5 ∧
      cauchyE3_bCoeff 5 1 + (MvPolynomial.X 0 * MvPolynomial.X 1) * cauchyE3_bCoeff 5 0 =
        (MvPolynomial.X 0 + MvPolynomial.X 1) ^ 2 := by
  have hp5 : Nat.Prime 5 := by decide
  have hexp : cauchyExp 5 = 1 := by
    rw [cauchyExp_def]
    decide
  have hC5 : cauchyPoly 5 = 1 := by
    have hfac := cauchyK_eq_factorization hp5 (by decide)
    have hmon : Polynomial.C (5 : ℤ) * Polynomial.X * (Polynomial.X + 1) *
        (Polynomial.X ^ 2 + Polynomial.X + 1) ^ cauchyExp 5 ≠ 0 := by
      rw [hexp, pow_one]
      intro h0
      have h1 := congrArg (Polynomial.eval (1 : ℤ)) h0
      simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_zero] at h1
      norm_num at h1
    have hK5 : cauchyK ℤ 5 = Polynomial.C (5 : ℤ) * Polynomial.X * (Polynomial.X + 1) *
        (Polynomial.X ^ 2 + Polynomial.X + 1) ^ cauchyExp 5 * 1 := by
      rw [hexp, pow_one, cauchyK_def]
      simp only [map_ofNat]
      ring
    exact mul_left_cancel₀ hmon (hfac.symm.trans hK5)
  have hE2 : cauchyE2 5 =
      MvPolynomial.X 0 ^ 2 + MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 1 ^ 2 := by
    have hfac := cauchyE2_eq_factorization hp5 (by decide)
    rw [hfac, hexp, pow_one, cauchyPoly₂_def, hC5, hexp, Polynomial.homogenize_one, pow_zero,
      mul_one]
  have ha0 : cauchyE3_bCoeff 5 0 = 1 := cauchyE3_bCoeff_zero hp5 (by decide)
  have ha1 : cauchyE3_bCoeff 5 1 = cauchyE2 5 := cauchyE3_bCoeff_last hp5 (by decide)
  have hadd : cauchyE3_bCoeff 5 1 + (MvPolynomial.X 0 * MvPolynomial.X 1) * cauchyE3_bCoeff 5 0 =
      (MvPolynomial.X 0 + MvPolynomial.X 1) ^ 2 := by
    rw [ha1, ha0, hE2]
    ring
  have hE3 : cauchyE3 5 = granvilleGenerator ℤ + MvPolynomial.rename Fin.castSucc (cauchyE2 5) := by
    have hH := cauchyH3_eq_mul_cauchyE3 hp5 (by decide)
    have hmul : ((5 : ℕ) : MvPolynomial (Fin 3) ℤ) * catalanPairProd ℤ * cauchyE3 5 =
        ((5 : ℕ) : MvPolynomial (Fin 3) ℤ) * catalanPairProd ℤ *
          (granvilleGenerator ℤ + MvPolynomial.rename Fin.castSucc (cauchyE2 5)) := by
      rw [← hH, cauchyH3_def, catalanPowerDiff_def, catalanPairProd_def,
        granvilleGenerator_def, hE2]
      simp only [Nat.cast_ofNat, map_add, map_pow, map_mul, MvPolynomial.rename_X,
        Fin.castSucc_zero, Fin.castSucc_one]
      ring
    have hne : ((5 : ℕ) : MvPolynomial (Fin 3) ℤ) * catalanPairProd ℤ ≠ 0 :=
      mul_ne_zero (by norm_num) (catalanPairProd_ne_zero ℤ)
    exact mul_left_cancel₀ hne hmul
  exact ⟨hC5, hE2, hE3, ha0, ha1, hadd⟩

end JointNonVacuityWitnesses

end Papers.arxiv_2303_12523

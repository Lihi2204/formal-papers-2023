module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Buratti, Anamari Nakic, "Additivity
   of symmetric and subspace designs", arXiv:2307.08134, https://arxiv.org/abs/2307.08134.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_08134.CyclicDesigns
public import Mathlib.RingTheory.AdjoinRoot

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Cyclic Design Applications and Example 3.3 (`arxiv-2307.08134`, Section 3)

Section 3 applications and Example 3.3 of Buratti and Nakić (`arXiv:2307.08134`):
- Gordon's open parameters `(465, 145, 45)` (`orderOf (2 : ZMod 465) = 20`) and
  `(910, 405, 180)` (`orderOf (3 : ZMod 910) = 12`), where `gcd(k - l, v) ≠ 1`.
- Example 3.3: Singer `(13, 4, 1)` difference set `D = {0, 1, 3, 9}` for `PG(2, 3)` in
  `F₂₇ = GF(3)[X] / (X^3 + 2X^2 + 1)`, sums `σ₁ = (0, 0, 2)` and `σ₋₁ = 0`, smooth embedding
  `f₋₁ : x ↦ g ^ (-x)` into `Fin 3 → ZMod 3`, and explicit `V` and `13` zero-sum blocks `B`.

## Source correspondence
- `main.tex` (`arXiv:2307.08134`, Section 3): L361–L369 (Gordon)
  and L384–L405 (Example 3.3). All results hold under standard Lean axioms.
-/

namespace Papers.arxiv_2307_08134

public section

section GordonParameters

private lemma zmod_pow_eq {v a k b : ℕ} (h : a ^ k ≡ b [MOD v]) :
    (a : ZMod v) ^ k = (b : ZMod v) := by
  simpa only [Nat.cast_pow] using (ZMod.natCast_eq_natCast_iff (a ^ k) b v).mpr h

private lemma zmod_ne_one {v a : ℕ} (hne : ¬ a ≡ 1 [MOD v]) : (a : ZMod v) ≠ 1 :=
  fun heq ↦ hne ((ZMod.natCast_eq_natCast_iff a 1 v).mp (by simpa using heq))

private lemma orderOf_zmod_eq_of_div {v t d₁ d₂ : ℕ} (ht : 0 < t) {x : ZMod v}
    (hpow : x ^ t = 1) (hd₁ : x ^ d₁ ≠ 1) (hd₂ : x ^ d₂ ≠ 1)
    (hdiv : ∀ d : ℕ, d < t → d ∣ t → d ∣ d₁ ∨ d ∣ d₂) : orderOf x = t := by
  have hdvd : orderOf x ∣ t := orderOf_dvd_iff_pow_eq_one.mpr hpow
  refine le_antisymm (Nat.le_of_dvd ht hdvd) ?_; by_contra! hlt
  rcases hdiv (orderOf x) hlt hdvd with h | h
  · exact hd₁ (orderOf_dvd_iff_pow_eq_one.mp h)
  · exact hd₂ (orderOf_dvd_iff_pow_eq_one.mp h)

/-- In `ZMod 465`, `2` has multiplicative order `20` (`2^10 = 94`, `94^2 = 1`, `2^4 = 16 ≠ 1`). -/
theorem orderOf_two_zmod_465 : orderOf (2 : ZMod 465) = 20 := by
  have h10 : (2 : ZMod 465) ^ 10 = (94 : ZMod 465) := by
    simpa only [Nat.cast_ofNat] using
      zmod_pow_eq (v := 465) (a := 2) (k := 10) (b := 94) (by norm_num [Nat.ModEq])
  have h20 : (2 : ZMod 465) ^ 20 = 1 := by
    rw [show (20 : ℕ) = 10 * 2 by norm_num, pow_mul, h10]
    simpa only [Nat.cast_ofNat, Nat.cast_one] using
      zmod_pow_eq (v := 465) (a := 94) (k := 2) (b := 1) (by norm_num [Nat.ModEq])
  exact orderOf_zmod_eq_of_div (by norm_num) h20
    (by rw [h10]; exact zmod_ne_one (v := 465) (by norm_num [Nat.ModEq]))
    (by rw [show (2 : ZMod 465) ^ 4 = ((16 : ℕ) : ZMod 465) by norm_cast]
        exact zmod_ne_one (v := 465) (by norm_num [Nat.ModEq])) (by decide)

/-- Any cyclic symmetric `(465, 145, 45)` design is additive under `Fin 20 → ZMod 2`. -/
theorem gordon_465_cyclic_symmetric_additive {V : Type*} [Fintype V]
    {B : Finset (Finset V)} (hB : B.IsSymmetricBIBD 465 145 45) (hcyc : IsCyclicDesign B) :
    IsAdditiveUnder (Fin 20 → ZMod 2) B := by
  have _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hadd := theorem_cyclic_symmetric_additive hB (by omega) hcyc
    (by decide : 2 ∣ 145 - 45) (by decide : ¬ 2 ∣ 465)
  rwa [show ((2 : ℕ) : ZMod 465) = 2 from rfl, orderOf_two_zmod_465] at hadd

/-- Any `(465, 145, 45)` difference set in `ZMod 465` has `(Fin 20 → ZMod 2)`-additive
development. -/
theorem gordon_465_differenceSet_additive {D : Finset (ZMod 465)}
    (hD : D.IsDifferenceSet 465 145 45) :
    IsAdditiveUnder (Fin 20 → ZMod 2) D.differenceSetDevelopment :=
  gordon_465_cyclic_symmetric_additive
    (hD.isSymmetricBIBD_differenceSetDevelopment (by omega) (by omega))
    (isCyclicDesign_differenceSetDevelopment D)

/-- In `ZMod 910`, `3` has multiplicative order `12` (`3^6 = 729`, `729^2 = 1`,
`3^4 = 81 ≠ 1`). -/
theorem orderOf_three_zmod_910 : orderOf (3 : ZMod 910) = 12 := by
  have h6 : (3 : ZMod 910) ^ 6 = (729 : ZMod 910) := by norm_cast
  have h12 : (3 : ZMod 910) ^ 12 = 1 := by
    rw [show (12 : ℕ) = 6 * 2 by norm_num, pow_mul, h6]
    simpa only [Nat.cast_ofNat, Nat.cast_one] using
      zmod_pow_eq (v := 910) (a := 729) (k := 2) (b := 1) (by norm_num [Nat.ModEq])
  exact orderOf_zmod_eq_of_div (by norm_num) h12
    (by rw [h6]; exact zmod_ne_one (v := 910) (by norm_num [Nat.ModEq]))
    (by rw [show (3 : ZMod 910) ^ 4 = ((81 : ℕ) : ZMod 910) by norm_cast]
        exact zmod_ne_one (v := 910) (by norm_num [Nat.ModEq])) (by decide)

/-- Any cyclic symmetric `(910, 405, 180)` design is additive under `Fin 12 → ZMod 3`. -/
theorem gordon_910_cyclic_symmetric_additive {V : Type*} [Fintype V]
    {B : Finset (Finset V)} (hB : B.IsSymmetricBIBD 910 405 180) (hcyc : IsCyclicDesign B) :
    IsAdditiveUnder (Fin 12 → ZMod 3) B := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hadd := theorem_cyclic_symmetric_additive hB (by omega) hcyc
    (by decide : 3 ∣ 405 - 180) (by decide : ¬ 3 ∣ 910)
  rwa [show ((3 : ℕ) : ZMod 910) = 3 from rfl, orderOf_three_zmod_910] at hadd

/-- Any `(910, 405, 180)` difference set in `ZMod 910` has `(Fin 12 → ZMod 3)`-additive
development. -/
theorem gordon_910_differenceSet_additive {D : Finset (ZMod 910)}
    (hD : D.IsDifferenceSet 910 405 180) :
    IsAdditiveUnder (Fin 12 → ZMod 3) D.differenceSetDevelopment :=
  gordon_910_cyclic_symmetric_additive
    (hD.isSymmetricBIBD_differenceSetDevelopment (by omega) (by omega))
    (isCyclicDesign_differenceSetDevelopment D)

end GordonParameters

section SingerExample33

open Polynomial

/-- Primitive polynomial `X ^ 3 + 2 * X ^ 2 + 1` over `GF(3)`. -/
noncomputable def singerPoly : (ZMod 3)[X] := X ^ 3 + 2 * X ^ 2 + 1

/-- Definitional unfolding of `singerPoly`. -/
lemma singerPoly_def : singerPoly = (X ^ 3 + 2 * X ^ 2 + 1 : (ZMod 3)[X]) := by rfl

/-- `singerPoly` is monic. -/
lemma singerPoly_monic : singerPoly.Monic := by rw [singerPoly_def]; monicity!

/-- `singerPoly` has degree `3`. -/
lemma singerPoly_natDegree : singerPoly.natDegree = 3 := by rw [singerPoly_def]; compute_degree!

/-- `singerPoly` is irreducible over `ZMod 3`. -/
theorem singerPoly_irreducible : Irreducible singerPoly := by
  have hne0 : singerPoly ≠ 0 := singerPoly_monic.ne_zero
  rw [Polynomial.irreducible_iff_lt_natDegree_lt hne0 (fun hu ↦ by
    have := Polynomial.natDegree_eq_zero_of_isUnit hu; rw [singerPoly_natDegree] at this; omega)]
  intro q hq hqdeg ⟨r, hr⟩; rw [singerPoly_natDegree] at hqdeg
  have h1 : q.natDegree = 1 := by rcases Finset.mem_Ioc.mp hqdeg with ⟨_, _⟩; omega
  have hqX : q = X + C (q.coeff 0) := by
    rw [q.as_sum_range_C_mul_X_pow, h1, Finset.sum_range_succ, Finset.sum_range_one]
    simp [h1 ▸ hq.coeff_natDegree, add_comm]
  have heval : singerPoly.eval (-q.coeff 0) = 0 := by rw [hr, eval_mul, hqX]; simp
  rw [singerPoly_def] at heval
  simp only [eval_add, eval_pow, eval_mul, eval_X, eval_ofNat, eval_one] at heval
  exact (by decide : ∀ y : ZMod 3, (-y) ^ 3 + 2 * (-y) ^ 2 + 1 ≠ 0) (q.coeff 0) heval

/-- Field instance witness for `AdjoinRoot singerPoly`. -/
instance instFactIrreducibleSingerPoly : Fact (Irreducible singerPoly) := ⟨singerPoly_irreducible⟩

/-- Finite-dimensionality witness for `AdjoinRoot singerPoly` over `ZMod 3`. -/
instance instModuleFiniteSinger : Module.Finite (ZMod 3) (AdjoinRoot singerPoly) :=
  singerPoly_monic.finite_adjoinRoot

/-- Primitive root `r = AdjoinRoot.root singerPoly` of `GF(3^3)`. -/
noncomputable def singerRoot : AdjoinRoot singerPoly := AdjoinRoot.root singerPoly

/-- Definitional unfolding of `singerRoot`. -/
lemma singerRoot_def : singerRoot = AdjoinRoot.root singerPoly := by rfl

/-- Element `g = r ^ 2` generating the order-`13` subgroup of `GF(3^3)*`. -/
noncomputable def singerGen : AdjoinRoot singerPoly := singerRoot ^ 2

/-- Definitional unfolding of `singerGen`. -/
lemma singerGen_def : singerGen = singerRoot ^ 2 := by rfl

private lemma singerRoot_pow_three : singerRoot ^ 3 = singerRoot ^ 2 + 2 := by
  have h0 : AdjoinRoot.mk singerPoly (X ^ 3 + 2 * X ^ 2 + 1) = 0 := AdjoinRoot.mk_self
  rw [map_add, map_add, map_mul, map_pow, map_pow, AdjoinRoot.mk_X, map_ofNat, map_one,
    ← singerRoot_def] at h0
  have h3 : (3 : AdjoinRoot singerPoly) = 0 := by
    rw [← map_ofNat (algebraMap (ZMod 3) (AdjoinRoot singerPoly)) 3,
      (by decide : (3 : ZMod 3) = 0), map_zero]
  linear_combination h0 - h3 * singerRoot ^ 2 - h3

private abbrev SingerTuple := ZMod 3 × ZMod 3 × ZMod 3
private def singerStepT (s : SingerTuple) : SingerTuple := (s.2.1 + s.1, s.2.2, 2 * s.1)
private def singerTupleToVec (s : SingerTuple) : Fin 3 → ZMod 3 := ![s.1, s.2.1, s.2.2]
private def singerStepVec (v : Fin 3 → ZMod 3) : Fin 3 → ZMod 3 := ![v 1 + v 0, v 2, 2 * v 0]

private lemma singerStepVec_iter (k : ℕ) :
    singerStepVec^[k] ![0, 0, 1] = singerTupleToVec (singerStepT^[k] (0, 0, 1)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    ext i; fin_cases i <;> rfl

/-- Linear equivalence mapping `AdjoinRoot singerPoly` to descending vectors
`(c₂, c₁, c₀) : Fin 3 → ZMod 3` representing `c₂ r^2 + c₁ r + c₀`. -/
noncomputable def singerToVec : AdjoinRoot singerPoly ≃ₗ[ZMod 3] (Fin 3 → ZMod 3) :=
  ((AdjoinRoot.powerBasis' singerPoly_monic).basis.reindex
    ((finCongr ((AdjoinRoot.powerBasis'_dim singerPoly_monic).trans
      singerPoly_natDegree)).trans Fin.revPerm)).equivFun

/-- Definitional unfolding of `singerToVec`. -/
lemma singerToVec_def :
    singerToVec = ((AdjoinRoot.powerBasis' singerPoly_monic).basis.reindex
      ((finCongr ((AdjoinRoot.powerBasis'_dim singerPoly_monic).trans
        singerPoly_natDegree)).trans Fin.revPerm)).equivFun := by rfl

private lemma singerToVec_symm_apply (v : Fin 3 → ZMod 3) :
    singerToVec.symm v = v 0 • singerRoot ^ 2 + v 1 • singerRoot + v 2 • 1 := by
  rw [singerToVec_def, Module.Basis.equivFun_symm_apply, Fin.sum_univ_three]
  have hb : ∀ i : Fin 3, ((AdjoinRoot.powerBasis' singerPoly_monic).basis.reindex
      ((finCongr ((AdjoinRoot.powerBasis'_dim singerPoly_monic).trans
        singerPoly_natDegree)).trans Fin.revPerm)) i = singerRoot ^ (Fin.rev i).1 := fun i ↦ by
    rw [Module.Basis.reindex_apply, (AdjoinRoot.powerBasis' singerPoly_monic).basis_eq_pow]; rfl
  simp [hb, Fin.rev]

private lemma singerToVec_one : singerToVec 1 = ![0, 0, 1] := by
  apply singerToVec.symm.injective
  rw [singerToVec.symm_apply_apply, singerToVec_symm_apply]; simp

private lemma singerToVec_two : singerToVec (2 : AdjoinRoot singerPoly) = ![0, 0, 2] := by
  rw [show (2 : AdjoinRoot singerPoly) = (2 : ZMod 3) • (1 : AdjoinRoot singerPoly) by
    rw [Algebra.smul_def, mul_one, map_ofNat], map_smul, singerToVec_one]; decide

private lemma singerToVec_mul_root (x : AdjoinRoot singerPoly) :
    singerToVec (singerRoot * x) = singerStepVec (singerToVec x) := by
  apply singerToVec.symm.injective
  rw [singerToVec.symm_apply_apply, singerToVec_symm_apply]
  conv_lhs => rw [← singerToVec.symm_apply_apply x, singerToVec_symm_apply]
  set v := singerToVec x
  rw [show singerRoot * (v 0 • singerRoot ^ 2 + v 1 • singerRoot + v 2 • 1) =
      v 0 • singerRoot ^ 3 + v 1 • singerRoot ^ 2 + v 2 • singerRoot by
      simp only [Algebra.smul_def, mul_add, mul_one]; ring, singerRoot_pow_three]
  simp only [singerStepVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Algebra.smul_def, map_add, map_mul, map_ofNat]; ring

private lemma singerToVec_pow_root (k : ℕ) :
    singerToVec (singerRoot ^ k) = singerTupleToVec (singerStepT^[k] (0, 0, 1)) := by
  rw [← singerStepVec_iter]; induction k with | zero => simp [singerToVec_one] | succ k ih =>
    rw [pow_succ', singerToVec_mul_root, ih, Function.iterate_succ_apply']

/-- `singerRoot` is nonzero. -/
theorem singerRoot_ne_zero : singerRoot ≠ 0 := fun h ↦ by
  have := congrArg singerToVec h
  rw [← pow_one singerRoot, singerToVec_pow_root, map_zero] at this; exact absurd this (by decide)

/-- `singerGen = singerRoot ^ 2` is nonzero. -/
theorem singerGen_ne_zero : singerGen ≠ 0 :=
  singerGen_def ▸ pow_ne_zero 2 singerRoot_ne_zero

/-- `singerRoot` is a primitive element of `GF(3^3)*` (multiplicative order `26`). -/
theorem singerRoot_orderOf : orderOf (Units.mk0 singerRoot singerRoot_ne_zero) = 26 := by
  let u := Units.mk0 singerRoot singerRoot_ne_zero
  have hdvd : orderOf u ∣ 26 :=
    orderOf_dvd_iff_pow_eq_one.mpr (Units.ext (singerToVec.injective (by
      rw [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one, singerToVec_pow_root,
        singerToVec_one, (by decide : singerStepT^[26] (0, 0, 1) = (0, 0, 1))]; rfl)))
  refine le_antisymm (Nat.le_of_dvd (by decide) hdvd) ?_; by_contra! hlt
  rcases (by decide : ∀ d : ℕ, d < 26 → d ∣ 26 → d ∣ 13 ∨ d ∣ 2) (orderOf u) hlt hdvd
    with h | h <;>
  · have hv := congrArg (singerToVec ∘ Units.val) (orderOf_dvd_iff_pow_eq_one.mp h)
    rw [Function.comp_apply, Function.comp_apply, Units.val_pow_eq_pow_val, Units.val_mk0,
      Units.val_one, singerToVec_pow_root, singerToVec_one] at hv; exact absurd hv (by decide)

/-- `singerGen = singerRoot ^ 2` generates the subgroup of `GF(3^3)*` of order `13`. -/
theorem singerGen_orderOf : orderOf (Units.mk0 singerGen singerGen_ne_zero) = 13 := by
  let _ : Finite (AdjoinRoot singerPoly) := Module.finite_of_finite (ZMod 3)
  have hu : Units.mk0 singerGen singerGen_ne_zero =
      (Units.mk0 singerRoot singerRoot_ne_zero) ^ 2 := Units.ext (by simp [singerGen_def])
  rw [hu, orderOf_pow, singerRoot_orderOf]; decide

private lemma singerGen_pow_13 : singerGen ^ 13 = 1 :=
  Units.ext_iff.mp (orderOf_dvd_iff_pow_eq_one.mp (by rw [singerGen_orderOf]))

/-- The Singer `(13, 4, 1)` difference set `D = {0, 1, 3, 9}` in `ZMod 13`. -/
def singerD : Finset (ZMod 13) := {0, 1, 3, 9}

/-- Definitional unfolding of `singerD`. -/
lemma singerD_def : singerD = ({0, 1, 3, 9} : Finset (ZMod 13)) := by rfl

/-- `singerD = {0, 1, 3, 9}` is a `(13, 4, 1)` difference set in `ZMod 13`. -/
theorem singerD_isDifferenceSet : singerD.IsDifferenceSet 13 4 1 := by
  rw [Finset.isDifferenceSet_iff, singerD_def]; exact ⟨ZMod.card 13, by decide, by decide⟩

/-- Coordinate positive map `x ↦ toVec(g ^ x)` into `Fin 3 → ZMod 3`. -/
noncomputable def singerEmbPos (x : ZMod 13) : Fin 3 → ZMod 3 :=
  singerToVec (singerGen ^ x.val)

/-- Definitional unfolding of `singerEmbPos`. -/
lemma singerEmbPos_def (x : ZMod 13) : singerEmbPos x = singerToVec (singerGen ^ x.val) := by rfl

/-- Field-valued smooth embedding `f₋₁(x) = g ^ (-x)` into `AdjoinRoot singerPoly`. -/
noncomputable def singerFieldEmbNeg (x : ZMod 13) : AdjoinRoot singerPoly :=
  (((Units.mk0 singerGen singerGen_ne_zero)⁻¹ ^ x.val : (AdjoinRoot singerPoly)ˣ) :
    AdjoinRoot singerPoly)

/-- Definitional unfolding of `singerFieldEmbNeg`. -/
lemma singerFieldEmbNeg_def (x : ZMod 13) :
    singerFieldEmbNeg x = (((Units.mk0 singerGen singerGen_ne_zero)⁻¹ ^ x.val :
      (AdjoinRoot singerPoly)ˣ) : AdjoinRoot singerPoly) := by rfl

/-- Coordinate smooth embedding `f₋₁(x) = toVec(g ^ (-x))` into `Fin 3 → ZMod 3`. -/
noncomputable def singerEmbNeg (x : ZMod 13) : Fin 3 → ZMod 3 :=
  singerToVec (singerFieldEmbNeg x)

/-- Definitional unfolding of `singerEmbNeg`. -/
lemma singerEmbNeg_def (x : ZMod 13) :
    singerEmbNeg x = singerToVec (singerFieldEmbNeg x) := by rfl

private lemma singerFieldEmbNeg_eq_pos_neg (x : ZMod 13) :
    singerFieldEmbNeg x = singerGen ^ (-x).val := by
  let u := Units.mk0 singerGen singerGen_ne_zero
  rcases (show 13 ∣ (-x).val + x.val by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
      neg_add_cancel]) with ⟨q, hq⟩
  have hinv : u⁻¹ ^ x.val = u ^ (-x).val := mul_right_cancel (b := u ^ x.val) (by
    rw [← mul_pow, inv_mul_cancel, one_pow, ← pow_add, hq, pow_mul,
      show u ^ 13 = 1 from Units.ext singerGen_pow_13, one_pow])
  rw [singerFieldEmbNeg_def]; exact congrArg Units.val hinv

private lemma singerEmbPos_eq_step (x : ZMod 13) :
    singerEmbPos x = singerTupleToVec (singerStepT^[2 * x.val] (0, 0, 1)) := by
  rw [singerEmbPos_def, singerGen_def, ← pow_mul, singerToVec_pow_root]

private lemma singerEmbNeg_eq_step (x : ZMod 13) :
    singerEmbNeg x = singerTupleToVec (singerStepT^[2 * (-x).val] (0, 0, 1)) := by
  rw [singerEmbNeg_def, singerFieldEmbNeg_eq_pos_neg, singerGen_def, ← pow_mul,
    singerToVec_pow_root]

/-- Computation of `σ₁ = ∑ d ∈ D, g^d` for the Singer `(13, 4, 1)` difference set `D` over
`GF(3^3)`. -/
theorem singer_sigma_pos_eq :
    singerEmbPos 0 = ![0, 0, 1] ∧ singerEmbPos 1 = ![1, 0, 0] ∧
      singerEmbPos 3 = ![2, 2, 0] ∧ singerEmbPos 9 = ![0, 1, 1] ∧
      ∑ d ∈ singerD, singerEmbPos d = ![0, 0, 2] ∧
      ∑ d ∈ singerD, singerGen ^ d.val = (2 : AdjoinRoot singerPoly) := by
  have hsum : ∑ d ∈ singerD, singerEmbPos d = ![0, 0, 2] := by
    rw [singerD_def, Finset.sum_congr rfl fun d _ ↦ singerEmbPos_eq_step d]; decide
  have hfsum : ∑ d ∈ singerD, singerGen ^ d.val = (2 : AdjoinRoot singerPoly) :=
    singerToVec.injective (by rw [map_sum, singerToVec_two]; simpa [singerEmbPos_def] using hsum)
  refine ⟨?_, ?_, ?_, ?_, hsum, hfsum⟩ <;> · rw [singerEmbPos_eq_step]; decide

/-- Computation of `σ₋₁ = ∑ d ∈ D, g^(-d)` for the Singer `(13, 4, 1)` difference set `D` over
`GF(3^3)`. -/
theorem singer_sigma_neg_eq :
    singerEmbNeg 0 = ![0, 0, 1] ∧ singerEmbNeg 1 = ![0, 2, 1] ∧
      singerEmbNeg 3 = ![2, 0, 2] ∧ singerEmbNeg 9 = ![1, 1, 2] ∧
      ∑ d ∈ singerD, singerEmbNeg d = 0 ∧ ∑ d ∈ singerD, singerFieldEmbNeg d = 0 := by
  have hsum : ∑ d ∈ singerD, singerEmbNeg d = 0 := by
    rw [singerD_def, Finset.sum_congr rfl fun d _ ↦ singerEmbNeg_eq_step d]
    ext i; fin_cases i <;> decide
  have hfsum : ∑ d ∈ singerD, singerFieldEmbNeg d = 0 := singerToVec.injective (by
    rw [map_sum, map_zero]; simpa only [singerEmbNeg_def] using hsum)
  refine ⟨?_, ?_, ?_, ?_, hsum, hfsum⟩ <;> · rw [singerEmbNeg_eq_step]; decide

private lemma singerFieldEmbNeg_add (a b : ZMod 13) :
    singerFieldEmbNeg (a + b) = singerFieldEmbNeg a * singerFieldEmbNeg b := by
  let u := (Units.mk0 singerGen singerGen_ne_zero)⁻¹
  have hu : orderOf u = 13 := by rw [orderOf_inv, singerGen_orderOf]
  have hmod : u ^ ((a.val + b.val) % 13) = u ^ (a.val + b.val) := by
    have h := pow_mod_orderOf u (a.val + b.val); rwa [hu] at h
  simp only [singerFieldEmbNeg_def]; rw [← Units.val_mul]
  exact congrArg Units.val (by rw [ZMod.val_add, hmod, pow_add] : u ^ (a + b).val = _)

/-- `singerEmbNeg` is injective on `ZMod 13`. -/
theorem singer_embNeg_injective : Function.Injective singerEmbNeg := by
  refine singerToVec.injective.comp fun x y hxy ↦ ?_
  rw [singerFieldEmbNeg_eq_pos_neg, singerFieldEmbNeg_eq_pos_neg] at hxy
  have hmod : (-x).val ≡ (-y).val [MOD orderOf (Units.mk0 singerGen singerGen_ne_zero)] :=
    pow_eq_pow_iff_modEq.mp (Units.ext hxy)
  rw [singerGen_orderOf] at hmod
  exact neg_injective (ZMod.val_injective 13
    (by simpa [Nat.ModEq, Nat.mod_eq_of_lt (ZMod.val_lt _)] using hmod))

/-- `singerEmbNeg` is an additive embedding of `singerD.differenceSetDevelopment` into
`Fin 3 → ZMod 3`. -/
theorem singer_embNeg_isEmbedding :
    IsEmbedding (Fin 3 → ZMod 3) singerD.differenceSetDevelopment singerEmbNeg := by
  rw [isEmbedding_iff]; refine ⟨singer_embNeg_injective, fun β hβ ↦ ?_⟩
  rcases Finset.mem_differenceSetDevelopment_iff.mp hβ with ⟨g, rfl⟩
  simp only [singerEmbNeg_def, ← map_sum]
  rw [Finset.sum_image (fun _ _ _ _ h ↦ add_left_injective g h),
    Finset.sum_congr rfl fun d _ ↦ singerFieldEmbNeg_add d g, ← Finset.sum_mul,
    singer_sigma_neg_eq.2.2.2.2.2, zero_mul, map_zero]

/-- Explicit non-block zero-sum `4`-subset `{0, 7, 9, 12}` of `ZMod 13`, mapped under
`singerEmbNeg` to `{001, 120, 112, 100}`. -/
theorem singer_smooth_witness :
    ({0, 7, 9, 12} : Finset (ZMod 13)).card = 4 ∧
      ({0, 7, 9, 12} : Finset (ZMod 13)) ∉ singerD.differenceSetDevelopment ∧
      ∑ x ∈ ({0, 7, 9, 12} : Finset (ZMod 13)), singerEmbNeg x = 0 := by
  refine ⟨by decide, by rw [Finset.differenceSetDevelopment_def, singerD_def]; decide, ?_⟩
  rw [Finset.sum_congr rfl fun x _ ↦ singerEmbNeg_eq_step x]; ext i; fin_cases i <;> decide

/-- `singerEmbNeg` is a smooth embedding of `singerD.differenceSetDevelopment` into
`Fin 3 → ZMod 3`. -/
theorem singer_embNeg_isSmoothEmbedding :
    IsSmoothEmbedding (Fin 3 → ZMod 3) 4 singerD.differenceSetDevelopment singerEmbNeg := by
  rw [isSmoothEmbedding_def]; refine ⟨singer_embNeg_isEmbedding, fun hstrong ↦ ?_⟩
  rw [isStrongEmbedding_iff] at hstrong
  exact singer_smooth_witness.2.1
    ((hstrong.2 _).mpr ⟨singer_smooth_witness.1, singer_smooth_witness.2.2⟩)

/-- Explicit 13-point ground set `V ⊆ Fin 3 → ZMod 3` for the Singer `(13, 4, 1)` design. -/
def singerPointSet : Finset (Fin 3 → ZMod 3) :=
  { ![0, 0, 1], ![1, 0, 0], ![1, 2, 2], ![2, 2, 0], ![1, 1, 2], ![1, 2, 1], ![1, 2, 0],
    ![0, 2, 0], ![2, 0, 1], ![0, 1, 1], ![2, 0, 2], ![1, 1, 1], ![0, 2, 1] }

/-- Definitional unfolding of `singerPointSet`. -/
lemma singerPointSet_def :
    singerPointSet = ({ ![0, 0, 1], ![1, 0, 0], ![1, 2, 2], ![2, 2, 0], ![1, 1, 2], ![1, 2, 1],
      ![1, 2, 0], ![0, 2, 0], ![2, 0, 1], ![0, 1, 1], ![2, 0, 2], ![1, 1, 1], ![0, 2, 1] } :
      Finset (Fin 3 → ZMod 3)) := by rfl

/-- Explicit 13 zero-sum 4-element blocks `B` for the Singer `(13, 4, 1)` design. -/
def singerBlockSet : Finset (Finset (Fin 3 → ZMod 3)) :=
  { {![0,0,1], ![0,2,1], ![2,0,2], ![1,1,2]}, {![0,2,1], ![1,1,1], ![0,1,1], ![2,2,0]},
    {![1,1,1], ![2,0,2], ![2,0,1], ![1,2,2]}, {![2,0,2], ![0,1,1], ![0,2,0], ![1,0,0]},
    {![0,1,1], ![2,0,1], ![1,2,0], ![0,0,1]}, {![2,0,1], ![0,2,0], ![1,2,1], ![0,2,1]},
    {![0,2,0], ![1,2,0], ![1,1,2], ![1,1,1]}, {![1,2,0], ![1,2,1], ![2,2,0], ![2,0,2]},
    {![1,2,1], ![1,1,2], ![1,2,2], ![0,1,1]}, {![1,1,2], ![2,2,0], ![1,0,0], ![2,0,1]},
    {![2,2,0], ![1,2,2], ![0,0,1], ![0,2,0]}, {![1,2,2], ![1,0,0], ![0,2,1], ![1,2,0]},
    {![1,0,0], ![0,0,1], ![1,1,1], ![1,2,1]} }

/-- Definitional unfolding of `singerBlockSet`. -/
lemma singerBlockSet_def :
    singerBlockSet =
      ({ {![0,0,1], ![0,2,1], ![2,0,2], ![1,1,2]}, {![0,2,1], ![1,1,1], ![0,1,1], ![2,2,0]},
         {![1,1,1], ![2,0,2], ![2,0,1], ![1,2,2]}, {![2,0,2], ![0,1,1], ![0,2,0], ![1,0,0]},
         {![0,1,1], ![2,0,1], ![1,2,0], ![0,0,1]}, {![2,0,1], ![0,2,0], ![1,2,1], ![0,2,1]},
         {![0,2,0], ![1,2,0], ![1,1,2], ![1,1,1]}, {![1,2,0], ![1,2,1], ![2,2,0], ![2,0,2]},
         {![1,2,1], ![1,1,2], ![1,2,2], ![0,1,1]}, {![1,1,2], ![2,2,0], ![1,0,0], ![2,0,1]},
         {![2,2,0], ![1,2,2], ![0,0,1], ![0,2,0]}, {![1,2,2], ![1,0,0], ![0,2,1], ![1,2,0]},
         {![1,0,0], ![0,0,1], ![1,1,1], ![1,2,1]} } :
        Finset (Finset (Fin 3 → ZMod 3))) := by rfl

/-- Exact equality of `V` and the 13 zero-sum 4-blocks `B` with the image of
`singerD.differenceSetDevelopment` under `singerEmbNeg`, together with `IsSmoothEmbedding` and
`IsSmoothlyAdditiveUnder`. -/
theorem example_singer_pg_two_three :
    IsSmoothEmbedding (Fin 3 → ZMod 3) 4 singerD.differenceSetDevelopment singerEmbNeg ∧
      IsSmoothlyAdditiveUnder (Fin 3 → ZMod 3) 4 singerD.differenceSetDevelopment ∧
      (Finset.univ : Finset (ZMod 13)).image singerEmbNeg = singerPointSet ∧
      singerD.differenceSetDevelopment.image (Finset.image singerEmbNeg) = singerBlockSet ∧
      singerBlockSet.IsZeroSumBlocks ∧
      (∀ β ∈ singerBlockSet, β ⊆ singerPointSet ∧ β.card = 4) := by
  have hvals : singerEmbNeg 0 = ![0, 0, 1] ∧ singerEmbNeg 1 = ![0, 2, 1] ∧
      singerEmbNeg 2 = ![1, 1, 1] ∧ singerEmbNeg 3 = ![2, 0, 2] ∧
      singerEmbNeg 4 = ![0, 1, 1] ∧ singerEmbNeg 5 = ![2, 0, 1] ∧
      singerEmbNeg 6 = ![0, 2, 0] ∧ singerEmbNeg 7 = ![1, 2, 0] ∧
      singerEmbNeg 8 = ![1, 2, 1] ∧ singerEmbNeg 9 = ![1, 1, 2] ∧
      singerEmbNeg 10 = ![2, 2, 0] ∧ singerEmbNeg 11 = ![1, 2, 2] ∧
      singerEmbNeg 12 = ![1, 0, 0] := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      · rw [singerEmbNeg_eq_step]; decide
  rcases hvals with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  have hrev : (Finset.univ : Finset (ZMod 13)) = {0, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1} := by
    decide
  have hfwd : (Finset.univ : Finset (ZMod 13)) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12} := by
    decide
  have himgV : (Finset.univ : Finset (ZMod 13)).image singerEmbNeg = singerPointSet := by
    rw [hrev, singerPointSet_def]
    simp only [Finset.image_insert, Finset.image_singleton,
      h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
  have hsh :
      singerD.image (· + 0) = {0, 1, 3, 9} ∧ singerD.image (· + 1) = {1, 2, 4, 10} ∧
      singerD.image (· + 2) = {2, 3, 5, 11} ∧ singerD.image (· + 3) = {3, 4, 6, 12} ∧
      singerD.image (· + 4) = {4, 5, 7, 0} ∧ singerD.image (· + 5) = {5, 6, 8, 1} ∧
      singerD.image (· + 6) = {6, 7, 9, 2} ∧ singerD.image (· + 7) = {7, 8, 10, 3} ∧
      singerD.image (· + 8) = {8, 9, 11, 4} ∧ singerD.image (· + 9) = {9, 10, 12, 5} ∧
      singerD.image (· + 10) = {10, 11, 0, 6} ∧ singerD.image (· + 11) = {11, 12, 1, 7} ∧
      singerD.image (· + 12) = {12, 0, 2, 8} := by rw [singerD_def]; decide
  rcases hsh with ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12⟩
  have himgB :
      singerD.differenceSetDevelopment.image (Finset.image singerEmbNeg) = singerBlockSet := by
    rw [Finset.differenceSetDevelopment_def, Finset.image_image, hfwd, singerBlockSet_def]
    simp only [Function.comp_apply, Finset.image_insert, Finset.image_singleton,
      s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12,
      h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
  have hzero : singerBlockSet.IsZeroSumBlocks := by
    rw [← himgB, Finset.isZeroSumBlocks_iff]; rintro _ hγ
    rcases Finset.mem_image.mp hγ with ⟨β, hβ, rfl⟩
    rw [Finset.sum_image (fun _ _ _ _ h ↦ singer_embNeg_injective h)]
    exact ((isEmbedding_iff (Fin 3 → ZMod 3)).mp singer_embNeg_isEmbedding).2 β hβ
  have hsub : ∀ γ ∈ singerBlockSet, γ ⊆ singerPointSet ∧ γ.card = 4 := by
    rw [← himgB, ← himgV]; rintro _ hγ
    rcases Finset.mem_image.mp hγ with ⟨β, hβ, rfl⟩
    exact ⟨Finset.image_subset_image (Finset.subset_univ β), by
      rw [Finset.card_image_of_injective _ singer_embNeg_injective,
        singerD_isDifferenceSet.card_mem_differenceSetDevelopment hβ]⟩
  exact ⟨singer_embNeg_isSmoothEmbedding,
    (isSmoothlyAdditiveUnder_def _ _ _).mpr ⟨singerEmbNeg, singer_embNeg_isSmoothEmbedding⟩,
    himgV, himgB, hzero, hsub⟩

end SingerExample33

end

end Papers.arxiv_2307_08134
